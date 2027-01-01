/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clhalf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)

section Plane

/-- `2 cos(π/m)`. -/
noncomputable def cc (m : ℕ) : ℝ := 2 * Real.cos (Real.pi / m)

/-- `e^(iπ/m)` -/
noncomputable def eta (m : ℕ) : ℂ := Complex.exp ((Real.pi / m : ℝ) * Complex.I)

/-- `H × H`, `H = {z ≠ 0, 0 ≤ arg z < π}`. -/
def HH2 : Set (ℂ × ℂ) := {u | u.1 ∈ Hhalf ∧ u.2 ∈ Hhalf}

/-- the flip at the first coordinate on complex coordinates (real and imaginary part separately) -/
noncomputable def flc (c : ℝ) (u : ℂ × ℂ) : ℂ × ℂ := (u.2 + (c : ℂ) * (((min u.1.re 0 : ℝ) : ℂ) + ((min u.1.im 0 : ℝ) : ℂ) * Complex.I), -u.1)

/-- the linear map `K(a, b) = (b + c a, -a)` -/
noncomputable def Keq (c : ℂ) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun u := (u.2 + c * u.1, -u.1)
  invFun u := (-u.2, u.1 + c * u.2)
  map_add' u v := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' l v := Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv u := Prod.ext (by simp) (by simp)
  right_inv u := Prod.ext (by simp) (by simp)

/-- the linear map `Σ(a, b) = (-b, a)` -/
noncomputable def Seq : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun u := (-u.2, u.1)
  invFun u := (u.2, -u.1)
  map_add' u v := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add])
  map_smul' l v := Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply])
  left_inv u := Prod.ext (by simp) (by simp)
  right_inv u := Prod.ext (by simp) (by simp)

/-- the area form `da ∧ db` -/
noncomputable def om (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1

/-- `Im(b conj a)` for `u = (a, b)`: it has the sign of the imaginary part of the ratio `b/a`. -/
noncomputable def J (u : ℂ × ℂ) : ℝ := u.2.im * u.1.re - u.2.re * u.1.im

/-- the step of the label: `+1` for `Im u < 0`, `-1` for `Im u > 0`, `-2` for `u > 0` -/
noncomputable def dS (j : ℝ) : ℤ := if j < 0 then 1 else if 0 < j then -1 else -2

/-- the matrix of the step: `K` for `Im u < 0`, `Σ` for `Im u > 0`, `-1` for `u > 0` -/
noncomputable def mS (m : ℕ) (j : ℝ) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) := if j < 0 then Keq (cc m) else if 0 < j then Seq else LinearEquiv.neg ℂ

/-- The chart rules of the space `S` in rank two: a space with the maps `W t = (w_t, w_(t+1))`, `t ∈ ℤ/(m+2)`, and an action `act` of `ℂ`. Each point has exactly one chart `t` with both coordinates in `H`
(`ex`, `uniq`); `W t` is injective, has all of `H × H` in its image, and gives the topology of the space; the flip rule; `act` is a continuous action; `act(iθ)` multiplies by `e^(iθ)` for `0 ≤ θ ≤ π/2` in the chart with both coordinates
in `H`; `act(iπ)` moves the charts by `2`; `act(ρ)` multiplies by `e^ρ` for real `ρ`. -/
structure ChartRules (S : Type) [TopologicalSpace S] (m : ℕ) (W : ZMod (m + 2) → S → ℂ × ℂ) (act : ℂ → S → S) : Prop where
  hm : 3 ≤ m
  ex : ∀ p, ∃ t, W t p ∈ HH2
  uniq : ∀ s t p, W s p ∈ HH2 → W t p ∈ HH2 → s = t
  inj : ∀ t p p', W t p = W t p' → p = p'
  surj : ∀ t, ∀ u ∈ HH2, ∃ p, W t p = u
  ind : ∀ t, Topology.IsInducing (W t)
  flip : ∀ t p, W (t + 1) p = flc (cc m) (W t p)
  zero : ∀ p, act 0 p = p
  add : ∀ s t p, act (s + t) p = act s (act t p)
  cont : Continuous fun z : ℂ × S => act z.1 z.2
  quarter : ∀ t p, W t p ∈ HH2 → ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), W t (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • W t p
  half : ∀ t p, W t (act ((Real.pi : ℂ) * Complex.I) p) = W (t + 2) p
  real : ∀ t p (ρ : ℝ), W t (act (ρ : ℂ) p) = Complex.exp (ρ : ℂ) • W t p

/-- the part `{|w_(t+1)| > R |w_t|}` of the chart `t` -/
def endSet {S : Type} {m : ℕ} (W : ZMod (m + 2) → S → ℂ × ℂ) (t : ZMod (m + 2)) (R : ℝ) : Set S := {p | W t p ∈ HH2 ∧ R * ‖(W t p).1‖ < ‖(W t p).2‖}

/-- the end `t` with its ray: ratio `|u| > R` in the chart `t`, or `|u| < 1/R` in the chart `t - 1` -/
def endAll {S : Type} {m : ℕ} (W : ZMod (m + 2) → S → ℂ × ℂ) (t : ZMod (m + 2)) (R : ℝ) : Set S :=
  {p | (W t p ∈ HH2 ∧ R * ‖(W t p).1‖ < ‖(W t p).2‖) ∨ (W (t - 1) p ∈ HH2 ∧ R * ‖(W (t - 1) p).2‖ < ‖(W (t - 1) p).1‖)}

/-- the function `exp(2πi w_(t+1)/(c w_t))` of the claim that is false -/
noncomputable def expF {S : Type} {m : ℕ} (W : ZMod (m + 2) → S → ℂ × ℂ) (t : ZMod (m + 2)) (p : S) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((W t p).2 / ((cc m : ℂ) * (W t p).1)))

/-- the invariants `q = z_+ z_-` and `p = (z_+^m + z_-^m)/2` as a map of `ℂ²` -/
noncomputable def Fi (m : ℕ) (z : ℂ × ℂ) : ℂ × ℂ := (z.1 * z.2, (z.1 ^ m + z.2 ^ m) / 2)

/-- the invariants as polynomials of the coordinates `(E_w, E_b)` -/
noncomputable def Pol (m : ℕ) (u : ℂ × ℂ) : ℂ × ℂ := Fi m (Complex.I * (u.1 - eta m * u.2), -Complex.I * (u.1 - (eta m)⁻¹ * u.2))

/-- The complex bilinear form of `V_ℂ` in the coordinates `v = v₁ α_w + v₂ α_b`: `B(α_i, α_i) = 1`, `B(α_w, α_b) = -c/2`, `c = 2cos(π/m)`. -/
noncomputable def Bc (m : ℕ) (u v : ℂ × ℂ) : ℂ := u.1 * v.1 + u.2 * v.2 - (cc m : ℂ) / 2 * (u.1 * v.2 + u.2 * v.1)

end Plane

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The label number `n`: level `n` is `R^(n/2)` of the label of level `n % 2`. -/
noncomputable def x (χ : Bicolouring cs) (w b : B) (n : ℕ) : B →₀ ℝ := (Rphi χ)^[n / 2] (if n % 2 = 0 then -simpleRoot w else simpleRoot b)

/-- the label number `t`, `t` modulo `h + 2` -/
noncomputable def X (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) : B →₀ ℝ := x χ w b t.val

/-- the cluster `C_t = {x_t, x_(t+1)}` as a list: `x_t` at the white node and `x_(t+1)` at the black node -/
noncomputable def cl (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) : B → B →₀ ℝ := fun i => if i = w then X χ w b t else X χ w b (t + 1)

/-- the chart of the cluster `C_t` as a pair of real coordinates at `x_t`, `x_(t+1)` -/
noncomputable def qt (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) (φ : Lbl cs → ℝ) : ℝ × ℝ := (q χ (cl χ w b t) φ w, q χ (cl χ w b t) φ b)

/-- The pair of complex coordinates `(w_t, w_(t+1))` of a point `(x, y)` of `X × X` in the chart of the cluster `C_t`. -/
noncomputable def Wt (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) (z : TT χ × TT χ) : ℂ × ℂ :=
  (((qt χ w b t z.1.1).1 : ℂ) + ((qt χ w b t z.2.1).1 : ℂ) * Complex.I, ((qt χ w b t z.1.1).2 : ℂ) + ((qt χ w b t z.2.1).2 : ℂ) * Complex.I)

/-- the complex coordinate of a point of `V_ℂ` at the node `i` (basis: the simple roots) -/
noncomputable def co (cs : CoxeterSystem M W) (e : VC cs) (i : B) : ℂ := (((toVC cs).symm e).1 i : ℂ) + (((toVC cs).symm e).2 i : ℂ) * Complex.I

/-- multiplication by a complex number on `V_ℂ` -/
noncomputable def smC (cs : CoxeterSystem M W) (l : ℂ) (e : VC cs) : VC cs :=
  toVC cs (l.re • ((toVC cs).symm e).1 - l.im • ((toVC cs).symm e).2, l.re • ((toVC cs).symm e).2 + l.im • ((toVC cs).symm e).1)

/-- the coordinate `z_+` (the eigencoordinate of the rotation) for the nodes `w`, `b` -/
noncomputable def zp (cs : CoxeterSystem M W) (w b : B) (m : ℕ) (e : VC cs) : ℂ := Complex.I * (co cs e w - eta m * co cs e b)

/-- the coordinate `z_-` -/
noncomputable def zm (cs : CoxeterSystem M W) (w b : B) (m : ℕ) (e : VC cs) : ℂ := -Complex.I * (co cs e w - (eta m)⁻¹ * co cs e b)

/-- the invariant map `V_ℂ → ℂ²` -/
noncomputable def QP (cs : CoxeterSystem M W) (w b : B) (m : ℕ) (e : VC cs) : ℂ × ℂ := Fi m (zp cs w b m e, zm cs w b m e)

/-- the label number `n`, as a vector of `V_ℂ` -/
noncomputable def rt (χ : Bicolouring cs) (w b : B) (n : ℕ) : ℂ × ℂ := ((x χ w b n w : ℂ), (x χ w b n b : ℂ))

/-- `∂_ξ ∂_η f = ν ∑_H α_H(ξ) α_H(η)/α_H(z) ∂_(α_H) f`, `(α_H, α_H) = 2`.
The sum is over the positive roots `β_n`, `n = 1, …, m`, of norm `1`; as `α_H = √2 β_H`, the factor is `2ν`. -/
def Period (χ : Bicolouring cs) (w b : B) (ν : ℂ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : Prop :=
  ∀ ξ η : ℂ × ℂ, fderiv ℂ (fun y => fderiv ℂ f y η) z ξ =
    2 * ν * ∑ n ∈ Finset.range χ.order, Bc χ.order (rt χ w b (n + 1)) ξ * Bc χ.order (rt χ w b (n + 1)) η / Bc χ.order (rt χ w b (n + 1)) z * fderiv ℂ f z (rt χ w b (n + 1))

/-- The connection form of the system of the twisted periods, without the factor `2ν`: `A_z(ξ) v = ∑_H (β_H(ξ)/β_H(z)) B(β_H, v) β_H`. -/
noncomputable def Cn (χ : Bicolouring cs) (w b : B) (z ξ v : ℂ × ℂ) : ℂ × ℂ :=
  ∑ n ∈ Finset.range χ.order, (Bc χ.order (rt χ w b (n + 1)) ξ / Bc χ.order (rt χ w b (n + 1)) z) • Bc χ.order (rt χ w b (n + 1)) v • rt χ w b (n + 1)

/-- The coordinates `(w_t, w_(t+1))` of a point of `S` in the chart of the cluster `C_t`. -/
noncomputable def Wc (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) (p : CS χ) : ℂ × ℂ := Wt χ w b t p.1

/-- `m = χ.order`, `L = m + 2`, `c = 2cos(π/m)`, `η = e^(iπ/m)`, `w` is the white node and `b` is the black node.
(L) The labels are `x_t`, `t ∈ ℤ/L`; the clusters are `C_t = {x_t, x_(t+1)}`. The orbit of `p` meets `{[t'; ·]}` if and only if `t' = t + k d` for an integer `k`, and then the coordinates are the multiples of `M^k w`, with
`(d, M) = (1, K)` for `Im u < 0`, `(-1, Σ)` for `Im u > 0`, `(-2, -1)` for `u > 0`. it is `iπ(L/m)ℤ` for `u = -η = e^(-i(π - π/m))`, and `iπ(L/2)ℤ` for `u = i`. The points of ratio `-η` in all charts are one orbit, and
`act(iπ/m)[t; w] = [t + 1; w]` for them; the points of ratio `i` in all charts are one orbit, and `act(iπ/2)[t; w] = [t - 1; w]` for them. `A` fixes the point, and it multiplies the linear form `η w_t + w_(t+1)`, which is zero at the point
(so it is the coordinate transversal to the orbit), by `e^(4πi/m)`. Near a point of ratio `i` the time `iπL/2` multiplies the form `w_t + i w_(t+1)` by `(-1)^m`. It is connected; for each compact set `Q ⊆ S` there is an `R` such that no orbit of a point of `E_t(R)` meets `Q`; `act(iπq)` carries `E_(t+2q)(R)` to `E_t(R)`.
`Ē_t(R)` (`endAll`) is `E_t(R)` with the points of the chart `t - 1` with `|u| < 1/R`. For one `R > 0` an orbit of `Ē_t(R)` meets `Ē_t'(R)` only if `t' - t` is a multiple of `2` in `ℤ/L`. For each `R > 0` there is a compact set `Q ⊆ S` such that each orbit meets `Q` or some `Ē_t(R)`. For each `t` there are `R > 0` and a function `τ` on `S` such that on `Ē_t(R)`: `τ` is not `0`; `τ(p) = τ(p')` if and only if `p` and `p'` are on one orbit; `τ → 0` on `Ē_t(R')` for `R' → ∞`; for each `R' ≥ R` each `z ≠ 0` of small absolute value
is `τ(p)` for a `p ∈ Ē_t(R')`; on `E_t(R)` the ratio is `u = 1/τ + κ log τ`, `κ = ic/(2π)`, for a value of `log τ`; near each point with both coordinates in the open upper half plane, `τ` is a holomorphic function of the ratio with a derivative that is not zero. for each `R > 0` it takes a value of absolute value at most `e^(-2πR/c)` (at `u = i(R + 1)`) and a value of absolute value at least `e^(2πR/c)` (at `u = -i(R + 1)`). So `f` and `1/f` are unbounded on each `E_t(R)`, and
neither `f` nor `1/f` has a limit at the end `t`, in `ℂ` or at infinity. V_ℂ → ℂ²`, `q = z₊ z₋`, `p = (z₊^m + z₋^m)/2`, is surjective, its fibres are the `W`-orbits, `z` is on no reflection hyperplane if and only if `p² ≠ q^m`, multiplication by `λ` is `(λ² q, λ^m p)`, and at the regular points
the map is a polynomial map of `ℂ²` with an invertible derivative. So `V_ℂ^reg/W` is `ℂ² - {p² = q^m}`. `e^(2s/L) z ∈ W z` if and only if `s` is in `iπ(L/N)ℤ` (for `q p ≠ 0`), in `iπ(L/m)ℤ` (for `q = 0`), in `iπ(L/2)ℤ` (for `p = 0`); the times `iπL/m` and `iπL/2` are the maps
`(e^(4πi/m) q, p)` and `(q, (-1)^m p)`; the regular points with `q = 0` are one orbit of `ℂ` in `V_ℂ^reg/W`, and so are the regular points with `p = 0`. `∑_H B(β_H, η) β_H = (m/2) η`; the system is `∂_ξ ∂_η f = 2ν (df)(A_z(ξ) η)` with the connection form `A` (`Cn`), and the endomorphisms `A_z(ξ)`, `A_z(η)`
commute; at a point on no mirror the first derivatives of a solution satisfy the Euler equation of the degree `ν m` (so a homogeneous solution has the degree
`1 + ν m`, which is `L/2` for `ν = 1/2`: the degree of the coordinates of `S` under `act(s) = e^(2s/L)`); the logarithmic derivative of the Jacobian of two solutions is `2ν ∑_H d log β_H`. On the side of `S`: `K^m = -1`, `Σ² = -1`, all matrices `M^k` keep the form
`da ∧ db`, and one turn around an end is `ΣK(a, b) = (a, b + c a)`, that is `u ↦ u + c`. -/
def UNIT_CLRANK2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 → ∀ χ : Bicolouring cs,
    ∃ w b : B, χ.colour w = false ∧ χ.colour b = true ∧ (∀ i, i = w ∨ i = b) ∧ 3 ≤ χ.order ∧ χ.order = M w b ∧
    -- (L)
    ((∀ a, a ∈ aPos cs ↔ ∃ t, a = X χ w b t) ∧ Function.Injective (X χ w b) ∧ X χ w b 0 = -simpleRoot w ∧ X χ w b 1 = simpleRoot b ∧ (∀ t, X χ w b (t + 2) = Rphi χ (X χ w b t)) ∧
      (∀ t, Lists χ (cl χ w b t)) ∧ ∀ C : B → B →₀ ℝ, Lists χ C → ∃ t, (C w = X χ w b t ∧ C b = X χ w b (t + 1)) ∨ (C b = X χ w b t ∧ C w = X χ w b (t + 1))) ∧
    ∃ act : ℂ → CS χ → CS χ, IsFlow (Ut χ) (wm χ) (CS χ) act ∧ (∀ act', IsFlow (Ut χ) (wm χ) (CS χ) act' → act' = act) ∧

      ChartRules (CS χ) χ.order (Wc χ w b) act ∧

      (∀ (t t' : ZMod (χ.order + 2)) (p p' : CS χ), Wc χ w b t p ∈ HH2 → Wc χ w b t' p' ∈ HH2 →
        ((∃ s, act s p = p') ↔ ∃ (k : ℤ) (l : ℂ), t' = t + ((k * dS (J (Wc χ w b t p)) : ℤ) : ZMod (χ.order + 2)) ∧ Wc χ w b t' p' = l • (mS χ.order (J (Wc χ w b t p)) ^ k) (Wc χ w b t p))) ∧

      (∀ (t : ZMod (χ.order + 2)) (p : CS χ), Wc χ w b t p ∈ HH2 → ∀ s : ℂ,
        ((Wc χ w b t p).2 ≠ -eta χ.order * (Wc χ w b t p).1 → (Wc χ w b t p).2 ≠ Complex.I * (Wc χ w b t p).1 →
          (act s p = p ↔ ∃ n : ℤ, s = ((Real.pi * ((χ.order : ℝ) + 2) / (Nat.gcd 2 χ.order : ℝ) * n : ℝ) : ℂ) * Complex.I)) ∧
        ((Wc χ w b t p).2 = -eta χ.order * (Wc χ w b t p).1 → (act s p = p ↔ ∃ n : ℤ, s = ((Real.pi * ((χ.order : ℝ) + 2) / χ.order * n : ℝ) : ℂ) * Complex.I)) ∧
        ((Wc χ w b t p).2 = Complex.I * (Wc χ w b t p).1 → (act s p = p ↔ ∃ n : ℤ, s = ((Real.pi * ((χ.order : ℝ) + 2) / 2 * n : ℝ) : ℂ) * Complex.I))) ∧
      (∀ κ : ℂ, (κ = -eta χ.order ∨ κ = Complex.I) → ∀ (t t' : ZMod (χ.order + 2)) (p p' : CS χ), Wc χ w b t p ∈ HH2 → Wc χ w b t' p' ∈ HH2 →
        (Wc χ w b t p).2 = κ * (Wc χ w b t p).1 → (Wc χ w b t' p').2 = κ * (Wc χ w b t' p').1 → ∃ s, act s p = p') ∧
      (∀ (t : ZMod (χ.order + 2)) (p : CS χ), Wc χ w b t p ∈ HH2 →
        ((Wc χ w b t p).2 = -eta χ.order * (Wc χ w b t p).1 → Wc χ w b (t + 1) (act (((Real.pi / χ.order : ℝ) : ℂ) * Complex.I) p) = Wc χ w b t p) ∧
        ((Wc χ w b t p).2 = Complex.I * (Wc χ w b t p).1 → Wc χ w b (t - 1) (act (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) p) = Wc χ w b t p)) ∧

      (∀ (t : ZMod (χ.order + 2)) (p₀ : CS χ), 0 < (Wc χ w b t p₀).1.im → 0 < (Wc χ w b t p₀).2.im →
        ((Wc χ w b t p₀).2 = -eta χ.order * (Wc χ w b t p₀).1 → ∃ A : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ),
          (∀ᶠ p in nhds p₀, Wc χ w b t (act (((Real.pi * ((χ.order : ℝ) + 2) / χ.order : ℝ) : ℂ) * Complex.I) p) = A (Wc χ w b t p)) ∧ A (Wc χ w b t p₀) = Wc χ w b t p₀ ∧
          ∀ v, eta χ.order * (A v).1 + (A v).2 = Complex.exp (((4 * Real.pi / χ.order : ℝ) : ℂ) * Complex.I) * (eta χ.order * v.1 + v.2)) ∧
        ((Wc χ w b t p₀).2 = Complex.I * (Wc χ w b t p₀).1 → ∃ A : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ),
          (∀ᶠ p in nhds p₀, Wc χ w b t (act (((Real.pi * ((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I) p) = A (Wc χ w b t p)) ∧ A (Wc χ w b t p₀) = Wc χ w b t p₀ ∧
          ∀ v, (A v).1 + Complex.I * (A v).2 = (-1) ^ χ.order * (v.1 + Complex.I * v.2))) ∧

      ((∀ t, ∀ R > 0, IsConnected (endSet (Wc χ w b) t R)) ∧ (∀ t, ∀ Q : Set (CS χ), IsCompact Q → ∃ R > 0, ∀ p ∈ endSet (Wc χ w b) t R, ∀ s, act s p ∉ Q) ∧
        (∀ (q : ℤ) t R p, act (((q * Real.pi : ℝ) : ℂ) * Complex.I) p ∈ endSet (Wc χ w b) t R ↔ p ∈ endSet (Wc χ w b) (t + ((2 * q : ℤ) : ZMod (χ.order + 2))) R) ∧
        (∃ R > 0, ∀ t t', (∃ p ∈ endAll (Wc χ w b) t R, ∃ s, act s p ∈ endAll (Wc χ w b) t' R) → ∃ n : ℤ, t' = t + ((2 * n : ℤ) : ZMod (χ.order + 2))) ∧
        ∀ R > 0, ∃ Q : Set (CS χ), IsCompact Q ∧ ∀ p, ∃ s, act s p ∈ Q ∨ ∃ t, act s p ∈ endAll (Wc χ w b) t R) ∧

      (∀ t, ∃ R > 0, ∃ τ : CS χ → ℂ, (∀ p ∈ endAll (Wc χ w b) t R, τ p ≠ 0) ∧
        (∀ p ∈ endAll (Wc χ w b) t R, ∀ p' ∈ endAll (Wc χ w b) t R, τ p = τ p' ↔ ∃ s, act s p = p') ∧
        (∀ ε > 0, ∃ R' ≥ R, ∀ p ∈ endAll (Wc χ w b) t R', ‖τ p‖ < ε) ∧
        (∀ R' ≥ R, ∃ ε > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ε → ∃ p ∈ endAll (Wc χ w b) t R', τ p = z) ∧
        (∀ p, Wc χ w b t p ∈ HH2 → R * ‖(Wc χ w b t p).1‖ < ‖(Wc χ w b t p).2‖ →
          ∃ σ : ℂ, τ p = Complex.exp (-σ) ∧ (Wc χ w b t p).2 / (Wc χ w b t p).1 = Complex.exp σ - ((cc χ.order / (2 * Real.pi) : ℝ) : ℂ) * Complex.I * σ) ∧
        (∀ p₀, 0 < (Wc χ w b t p₀).1.im → 0 < (Wc χ w b t p₀).2.im → R * ‖(Wc χ w b t p₀).1‖ < ‖(Wc χ w b t p₀).2‖ →
          ∃ (h : ℂ → ℂ) (d : ℂ), d ≠ 0 ∧ HasDerivAt h d ((Wc χ w b t p₀).2 / (Wc χ w b t p₀).1) ∧ ∀ᶠ p in nhds p₀, τ p = h ((Wc χ w b t p).2 / (Wc χ w b t p).1)) ∧
        ∀ p₀, 0 < (Wc χ w b (t - 1) p₀).1.im → 0 < (Wc χ w b (t - 1) p₀).2.im → R * ‖(Wc χ w b (t - 1) p₀).2‖ < ‖(Wc χ w b (t - 1) p₀).1‖ →
          ∃ (h : ℂ → ℂ) (d : ℂ), d ≠ 0 ∧ HasDerivAt h d ((Wc χ w b (t - 1) p₀).2 / (Wc χ w b (t - 1) p₀).1) ∧ ∀ᶠ p in nhds p₀, τ p = h ((Wc χ w b (t - 1) p).2 / (Wc χ w b (t - 1) p).1)) ∧

      ((∀ t, ∀ R > 0, (∃ p ∈ endSet (Wc χ w b) t R, ‖expF (Wc χ w b) t p‖ ≤ Real.exp (-(2 * Real.pi * R / cc χ.order))) ∧
          ∃ p ∈ endSet (Wc χ w b) t R, Real.exp (2 * Real.pi * R / cc χ.order) ≤ ‖expF (Wc χ w b) t p‖) ∧
        ∀ t, ∀ g : CS χ → ℂ, (g = expF (Wc χ w b) t ∨ g = fun p => (expF (Wc χ w b) t p)⁻¹) →
          (¬ ∃ y : ℂ, ∀ ε > 0, ∃ R > 0, ∀ p ∈ endSet (Wc χ w b) t R, ‖g p - y‖ < ε) ∧ ¬ ∀ C : ℝ, ∃ R > 0, ∀ p ∈ endSet (Wc χ w b) t R, C < ‖g p‖) ∧

      (Function.Surjective (QP cs w b χ.order) ∧ (∀ e e' : VC cs, QP cs w b χ.order e = QP cs w b χ.order e' ↔ ∃ g : W, g • e = e') ∧
        (∀ e, e ∈ Reg cs ↔ (QP cs w b χ.order e).2 ^ 2 ≠ (QP cs w b χ.order e).1 ^ χ.order) ∧
        (∀ l e, QP cs w b χ.order (smC cs l e) = (l ^ 2 * (QP cs w b χ.order e).1, l ^ χ.order * (QP cs w b χ.order e).2)) ∧
        (∀ e, QP cs w b χ.order e = Pol χ.order (co cs e w, co cs e b)) ∧
        ∀ e ∈ Reg cs, ∃ A : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasStrictFDerivAt (Pol χ.order) (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (co cs e w, co cs e b)) ∧

      ((∀ e ∈ Reg cs, ∀ s : ℂ,
          ((QP cs w b χ.order e).1 ≠ 0 → (QP cs w b χ.order e).2 ≠ 0 →
            ((∃ g : W, g • e = smC cs (Complex.exp (2 * s / ((χ.order : ℂ) + 2))) e) ↔ ∃ n : ℤ, s = ((Real.pi * ((χ.order : ℝ) + 2) / (Nat.gcd 2 χ.order : ℝ) * n : ℝ) : ℂ) * Complex.I)) ∧
          ((QP cs w b χ.order e).1 = 0 →
            ((∃ g : W, g • e = smC cs (Complex.exp (2 * s / ((χ.order : ℂ) + 2))) e) ↔ ∃ n : ℤ, s = ((Real.pi * ((χ.order : ℝ) + 2) / χ.order * n : ℝ) : ℂ) * Complex.I)) ∧
          ((QP cs w b χ.order e).2 = 0 →
            ((∃ g : W, g • e = smC cs (Complex.exp (2 * s / ((χ.order : ℂ) + 2))) e) ↔ ∃ n : ℤ, s = ((Real.pi * ((χ.order : ℝ) + 2) / 2 * n : ℝ) : ℂ) * Complex.I))) ∧
        (∀ e, QP cs w b χ.order (smC cs (Complex.exp (2 * (((Real.pi * ((χ.order : ℝ) + 2) / χ.order : ℝ) : ℂ) * Complex.I) / ((χ.order : ℂ) + 2))) e) =
            (Complex.exp (((4 * Real.pi / χ.order : ℝ) : ℂ) * Complex.I) * (QP cs w b χ.order e).1, (QP cs w b χ.order e).2)) ∧
        (∀ e, QP cs w b χ.order (smC cs (Complex.exp (2 * (((Real.pi * ((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I) / ((χ.order : ℂ) + 2))) e) = ((QP cs w b χ.order e).1, (-1) ^ χ.order * (QP cs w b χ.order e).2)) ∧
        ∀ e ∈ Reg cs, ∀ e' ∈ Reg cs, ((QP cs w b χ.order e).1 = 0 ∧ (QP cs w b χ.order e').1 = 0 ∨ (QP cs w b χ.order e).2 = 0 ∧ (QP cs w b χ.order e').2 = 0) →
          ∃ (s : ℂ) (g : W), g • e' = smC cs (Complex.exp (2 * s / ((χ.order : ℂ) + 2))) e) ∧

      ((∀ a, a ∈ positiveRoots cs ↔ ∃ n < χ.order, a = x χ w b (n + 1)) ∧
        (∀ n < χ.order, Bc χ.order (rt χ w b (n + 1)) (rt χ w b (n + 1)) = 1) ∧
        (∀ η : ℂ × ℂ, ∑ n ∈ Finset.range χ.order, Bc χ.order (rt χ w b (n + 1)) η • rt χ w b (n + 1) = ((χ.order : ℂ) / 2) • η) ∧
        (∀ (ν : ℂ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ), Period χ w b ν f z ↔ ∀ ξ η : ℂ × ℂ, fderiv ℂ (fun y => fderiv ℂ f y η) z ξ = 2 * ν * fderiv ℂ f z (Cn χ w b z ξ η)) ∧
        (∀ z : ℂ × ℂ, (∀ n < χ.order, Bc χ.order (rt χ w b (n + 1)) z ≠ 0) → ∀ ξ η v, Cn χ w b z ξ (Cn χ w b z η v) = Cn χ w b z η (Cn χ w b z ξ v)) ∧
        (∀ (ν : ℂ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ), (∀ n < χ.order, Bc χ.order (rt χ w b (n + 1)) z ≠ 0) → Period χ w b ν f z → ∀ η, fderiv ℂ (fun y => fderiv ℂ f y η) z z = ν * χ.order * fderiv ℂ f z η) ∧
        (∀ (ν : ℂ) (f g : ℂ × ℂ → ℂ) (z : ℂ × ℂ), Period χ w b ν f z → Period χ w b ν g z → (∀ η, DifferentiableAt ℂ (fun y => fderiv ℂ f y η) z) → (∀ η, DifferentiableAt ℂ (fun y => fderiv ℂ g y η) z) →
          ∀ ξ, fderiv ℂ (fun y => fderiv ℂ f y (1, 0) * fderiv ℂ g y (0, 1) - fderiv ℂ f y (0, 1) * fderiv ℂ g y (1, 0)) z ξ =
            2 * ν * (∑ n ∈ Finset.range χ.order, Bc χ.order (rt χ w b (n + 1)) ξ / Bc χ.order (rt χ w b (n + 1)) z) * (fderiv ℂ f z (1, 0) * fderiv ℂ g z (0, 1) - fderiv ℂ f z (0, 1) * fderiv ℂ g z (1, 0))) ∧
        (∀ u, (Keq (cc χ.order) ^ χ.order) u = -u ∧ Seq (Seq u) = -u ∧ Seq (Keq (cc χ.order) u) = (u.1, u.2 + (cc χ.order : ℂ) * u.1)) ∧
        ∀ (j : ℝ) (k : ℤ) (u v : ℂ × ℂ), om ((mS χ.order j ^ k) u) ((mS χ.order j ^ k) v) = om u v)

end Defs

end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)
open Topology Filter

theorem eta_ne (m : ℕ) : eta m ≠ 0 := Complex.exp_ne_zero _

theorem eta_cc (m : ℕ) : (cc m : ℂ) = eta m + (eta m)⁻¹ := by
  unfold cc eta
  rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast; rw [neg_mul]; ring

theorem eta_prim {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (eta m ^ 2) m := by
  have h := Complex.isPrimitiveRoot_exp m hm
  have e : eta m ^ 2 = Complex.exp (2 * Real.pi * Complex.I / m) := by
    unfold eta; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]; exact h

theorem le_one (u : ℂ × ℂ) : (1 : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) u = u := rfl
theorem Keq_apply (c : ℂ) (u : ℂ × ℂ) : Keq c u = (u.2 + c * u.1, -u.1) := rfl
theorem Keq_symm (c : ℂ) (u : ℂ × ℂ) : (Keq c)⁻¹ u = (-u.2, u.1 + c * u.2) := rfl
theorem Seq_apply (u : ℂ × ℂ) : Seq u = (-u.2, u.1) := rfl
theorem Seq_symm (u : ℂ × ℂ) : Seq⁻¹ u = (u.2, -u.1) := rfl

/-! ### polar coordinates -/

theorem mem_H {z : ℂ} : z ∈ Hhalf ↔ 0 < z.im ∨ z.im = 0 ∧ 0 < z.re := by
  have := mem_Hhalf z.re z.im
  rwa [Complex.re_add_im] at this

/-- `ρ e^(iα)` -/
noncomputable def pl (ρ α : ℝ) : ℂ := (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)

theorem pl_re (ρ α : ℝ) : (pl ρ α).re = ρ * Real.cos α := by
  unfold pl; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
theorem pl_im (ρ α : ℝ) : (pl ρ α).im = ρ * Real.sin α := by
  unfold pl; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
theorem pl_rot (ρ α θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) * pl ρ α = pl ρ (α + θ) := by
  unfold pl; push_cast; rw [add_mul, Complex.exp_add]; ring
theorem pl_zero (ρ : ℝ) : pl ρ 0 = ρ := by unfold pl; simp
theorem pl_pi (ρ : ℝ) : pl ρ Real.pi = -ρ := by unfold pl; rw [Complex.exp_pi_mul_I]; ring
theorem pl_add_pi (ρ α : ℝ) : pl ρ (α + Real.pi) = -pl ρ α := by unfold pl; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem pl_mem {ρ α : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ α) (h1 : α < Real.pi) : pl ρ α ∈ Hhalf := by
  rw [mem_H, pl_re, pl_im]
  rcases h0.eq_or_lt with h | h
  · right; rw [← h]; simp [hρ]
  · left; exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi h h1)

theorem exists_pl {z : ℂ} (h : z ∈ Hhalf) : ∃ ρ α : ℝ, 0 < ρ ∧ 0 ≤ α ∧ α < Real.pi ∧ z = pl ρ α :=
  ⟨‖z‖, z.arg, norm_pos_iff.2 h.1, h.2.1, h.2.2, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem J_pl (ρ σ α β : ℝ) : J (pl ρ α, pl σ β) = ρ * σ * Real.sin (β - α) := by
  unfold J; dsimp only; rw [pl_re, pl_re, pl_im, pl_im, Real.sin_sub]; ring

theorem J_pos {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (h1 : α < β) (h2 : β - α < Real.pi) : 0 < J (pl ρ α, pl σ β) := by
  rw [J_pl]; exact mul_pos (mul_pos hρ hσ) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h2)
theorem J_neg {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (h1 : β < α) (h2 : α - β < Real.pi) : J (pl ρ α, pl σ β) < 0 := by
  rw [J_pl, show β - α = -(α - β) by ring, Real.sin_neg]
  have := mul_pos (mul_pos hρ hσ) (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α - β) h2)
  linarith
theorem J_eq (ρ σ α : ℝ) : J (pl ρ α, pl σ α) = 0 := by rw [J_pl, sub_self, Real.sin_zero, mul_zero]

/-! ### the regimes -/

theorem J_smul (θ : ℝ) (u : ℂ × ℂ) : J (Complex.exp ((θ : ℂ) * Complex.I) • u) = J u := by
  unfold J
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (u.2.im * u.1.re - u.2.re * u.1.im) * Real.cos_sq_add_sin_sq θ

theorem J_real (ρ : ℝ) (u : ℂ × ℂ) : J (Complex.exp (ρ : ℂ) • u) = Real.exp ρ ^ 2 * J u := by
  unfold J
  rw [← Complex.ofReal_exp]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

theorem J_mS (m : ℕ) (j : ℝ) (u : ℂ × ℂ) : J (mS m j u) = J u := by
  unfold mS
  split_ifs
  · rw [Keq_apply]; unfold J; simp [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
  · rw [Seq_apply]; unfold J; simp; ring
  · rw [LinearEquiv.neg_apply]; unfold J; simp

theorem J_zpow (m : ℕ) (j : ℝ) (k : ℤ) (u : ℂ × ℂ) : J ((mS m j ^ k) u) = J u := by
  induction k generalizing u with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply, ih, J_mS]
  | pred n ih =>
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih]
    have h := J_mS m j ((mS m j)⁻¹ u)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, le_one] at h
    exact h.symm

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

/-- the coordinates of one chart rotate until one of them reaches the negative real axis -/
theorem rot2 {t : ZMod (m + 2)} {p : S} {ρ σ α β θ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : α < Real.pi) (hβ' : β < Real.pi)
    (hp : W t p = (pl ρ α, pl σ β)) (hθ : 0 ≤ θ) (h1 : α + θ ≤ Real.pi) (h2 : β + θ ≤ Real.pi) :
    W t (act ((θ : ℂ) * Complex.I) p) = (pl ρ (α + θ), pl σ (β + θ)) := by
  have hpi := Real.pi_pos
  have h3 : θ / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h4 := H.quarter t p (by rw [hp]; exact ⟨pl_mem hρ hα hα', pl_mem hσ hβ hβ'⟩) _ h3
  have e4 : W t (act (((θ / 2 : ℝ) : ℂ) * Complex.I) p) = (pl ρ (α + θ / 2), pl σ (β + θ / 2)) := by
    rw [h4, hp]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)
  have h5 := H.quarter t (act (((θ / 2 : ℝ) : ℂ) * Complex.I) p) (by rw [e4]; exact ⟨pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩) _ h3
  rw [← H.add, e4] at h5
  rw [show (θ : ℂ) * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, h5]
  refine Prod.ext ((pl_rot _ _ _).trans ?_) ((pl_rot _ _ _).trans ?_) <;> dsimp only <;> congr 1 <;> ring

/-- the crossing for `Im u < 0` -/
theorem cross_c {t : ZMod (m + 2)} {p : S} {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hβ : 0 ≤ β) (h : β < α) (hα' : α < Real.pi)
    (hp : W t p = (pl ρ α, pl σ β)) : W (t + 1) (act (((Real.pi - α : ℝ) : ℂ) * Complex.I) p) = Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) • Keq (cc m) (W t p) := by
  rw [H.flip, rot2 H hρ hσ (hβ.trans h.le) hβ hα' (h.trans hα') hp (by linarith) (by linarith) (by linarith), hp, Keq_apply]
  unfold flc
  have e1 : pl ρ (α + (Real.pi - α)) = ((-ρ : ℝ) : ℂ) := by rw [show α + (Real.pi - α) = Real.pi by ring, pl_pi]; push_cast; rfl
  have e2 : Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) * pl ρ α = ((-ρ : ℝ) : ℂ) := by rw [pl_rot, e1]
  have e3 : Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) * pl σ β = pl σ (β + (Real.pi - α)) := pl_rot _ _ _
  dsimp only
  rw [e1, Complex.ofReal_re, Complex.ofReal_im, min_eq_left (by linarith : -ρ ≤ 0), min_self]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [← e3]; push_cast at e2 ⊢; linear_combination -(cc m : ℂ) * e2
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination e2

/-- the crossing for `Im u > 0` -/
theorem cross_b {t : ZMod (m + 2)} {p : S} {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hα : 0 ≤ α) (h : α < β) (hβ' : β < Real.pi)
    (hp : W t p = (pl ρ α, pl σ β)) : W (t - 1) (act (((Real.pi - β : ℝ) : ℂ) * Complex.I) p) = Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) • Seq (W t p) := by
  have h1 := rot2 H hρ hσ hα (hα.trans h.le) (h.trans hβ') hβ' hp (θ := Real.pi - β) (by linarith) (by linarith) (by linarith)
  have h2 := H.flip (t - 1) (act (((Real.pi - β : ℝ) : ℂ) * Complex.I) p)
  rw [sub_add_cancel, h1] at h2
  set u := W (t - 1) (act (((Real.pi - β : ℝ) : ℂ) * Complex.I) p) with hu
  have e1 : pl σ (β + (Real.pi - β)) = ((-σ : ℝ) : ℂ) := by rw [show β + (Real.pi - β) = Real.pi by ring, pl_pi]; push_cast; rfl
  have e2 : Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) * pl σ β = ((-σ : ℝ) : ℂ) := by rw [pl_rot, e1]
  have e3 : Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) * pl ρ α = pl ρ (α + (Real.pi - β)) := pl_rot _ _ _
  have h3 : pl σ (β + (Real.pi - β)) = -u.1 := congrArg Prod.snd h2
  have h4 : pl ρ (α + (Real.pi - β)) = u.2 + ((cc m : ℝ) : ℂ) * (((min u.1.re 0 : ℝ) : ℂ) + ((min u.1.im 0 : ℝ) : ℂ) * Complex.I) := congrArg Prod.fst h2
  have h5 : u.1 = (σ : ℂ) := by rw [e1] at h3; push_cast at h3; linear_combination h3
  rw [h5, Complex.ofReal_re, Complex.ofReal_im, min_eq_right hσ.le, min_self] at h4
  rw [hp, Seq_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [h5]; push_cast at e2 ⊢; linear_combination e2
  · simp only [Prod.smul_snd, smul_eq_mul]
    rw [e3, h4]; push_cast; ring

/-- the crossing for `u > 0` -/
theorem cross_d {t : ZMod (m + 2)} {p : S} {ρ σ α : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hα : 0 ≤ α) (hα' : α < Real.pi)
    (hp : W t p = (pl ρ α, pl σ α)) : W (t - 2) (act (((Real.pi - α : ℝ) : ℂ) * Complex.I) p) = -(Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) • W t p) := by
  have hpi := Real.pi_pos
  obtain ⟨p0, h0⟩ := H.surj t (pl ρ 0, pl σ 0) ⟨pl_mem hρ le_rfl hpi, pl_mem hσ le_rfl hpi⟩
  have h1 := rot2 H hρ hσ le_rfl le_rfl hpi hpi h0 hα (by linarith) (by linarith)
  rw [zero_add] at h1
  have h2 : act ((α : ℂ) * Complex.I) p0 = p := H.inj t _ _ (h1.trans hp.symm)
  rw [← h2, ← H.add, show ((Real.pi - α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by push_cast; ring, H.half, sub_add_cancel, h2, h0, hp]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_neg, Prod.smul_fst, smul_eq_mul]
    rw [pl_rot, show α + (Real.pi - α) = 0 + Real.pi by ring, pl_add_pi, neg_neg]
  · simp only [Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
    rw [pl_rot, show α + (Real.pi - α) = 0 + Real.pi by ring, pl_add_pi, neg_neg]

theorem act_back {p q : S} {s : ℂ} (h : act s q = p) : act (-s) p = q := by rw [← h, ← H.add, neg_add_cancel, H.zero]

/-- near each time the orbit is described by one step at most -/
theorem loc_step (t : ZMod (m + 2)) (p : S) (hp : W t p ∈ HH2) : ∃ ε > 0, ∀ δ : ℝ, |δ| < ε → ∃ k : ℤ,
    W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((δ : ℂ) * Complex.I) p) = Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2 := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl hp.1
  obtain ⟨σ, β, hσ, hβ, hβ', e2⟩ := exists_pl hp.2
  have e : W t p = (pl ρ α, pl σ β) := Prod.ext e1 e2
  -- the forward direction
  have fw : ∀ δ : ℝ, 0 ≤ δ → δ < Real.pi - max α β → W (t + (((0 : ℤ) * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((δ : ℂ) * Complex.I) p) = Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (0 : ℤ)) (W t p) ∧
      Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (0 : ℤ)) (W t p) ∈ HH2 := fun δ h0 h1 => by
    have l1 := le_max_left α β
    have l2 := le_max_right α β
    have e3 : Complex.exp ((δ : ℂ) * Complex.I) • W t p = (pl ρ (α + δ), pl σ (β + δ)) := by rw [e]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)
    rw [zero_mul, Int.cast_zero, add_zero, zpow_zero, le_one, e3]
    exact ⟨rot2 H hρ hσ hα hβ hα' hβ' e h0 (by linarith) (by linarith), pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩
  have hmax : 0 < Real.pi - max α β := by rw [sub_pos]; exact max_lt hα' hβ'
  -- it is enough to treat small negative times
  suffices hb : ∃ ε > 0, ∀ η : ℝ, 0 < η → η < ε → ∃ k : ℤ, ∃ p', W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) p' = Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2 ∧ act ((η : ℂ) * Complex.I) p' = p by
    obtain ⟨ε, hε, hb⟩ := hb
    refine ⟨min ε (Real.pi - max α β), lt_min hε hmax, fun δ hδ => ?_⟩
    rcases le_or_gt 0 δ with h | h
    · exact ⟨0, fw δ h (by rw [abs_of_nonneg h] at hδ; exact hδ.trans_le (min_le_right _ _))⟩
    · rw [abs_of_neg h] at hδ
      obtain ⟨k, p', h1, h2, h3⟩ := hb (-δ) (by linarith) (hδ.trans_le (min_le_left _ _))
      rw [neg_neg] at h1 h2
      refine ⟨k, ?_, h2⟩
      have := act_back H h3
      rw [show -(((-δ : ℝ) : ℂ) * Complex.I) = (δ : ℂ) * Complex.I by push_cast; ring] at this
      rw [this, h1]
  rcases hα.eq_or_lt with h0 | h0 <;> rcases hβ.eq_or_lt with h1 | h1
  · -- both coordinates are real
    subst h0; subst h1
    have hJ : J (W t p) = 0 := by rw [e]; exact J_eq _ _ _
    have hd : dS (J (W t p)) = -2 := by rw [hJ]; simp [dS]
    have hM : mS m (J (W t p)) = LinearEquiv.neg ℂ := by rw [hJ]; simp [mS]
    refine ⟨Real.pi, hpi, fun η h2 h3 => ⟨-1, ?_⟩⟩
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (-1 : ℤ)) (W t p) = (pl ρ (Real.pi - η), pl σ (Real.pi - η)) := by
      rw [hM, zpow_neg_one, e]
      have : ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))⁻¹) (pl ρ 0, pl σ 0) = -(pl ρ 0, pl σ 0) := rfl
      rw [this]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul, mul_neg] <;>
        rw [pl_rot, ← pl_add_pi] <;> congr 1 <;> ring
    have h4 : (pl ρ (Real.pi - η), pl σ (Real.pi - η)) ∈ HH2 := ⟨pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + ((-1 * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, ?_⟩
    have h5 := cross_d H hρ hσ (by linarith) (by linarith) hp'
    rw [hp', hd, show Real.pi - (Real.pi - η) = η by ring] at h5
    refine H.inj t _ _ ?_
    rw [show t + ((-1 * -2 : ℤ) : ZMod (m + 2)) - 2 = t by push_cast; ring] at h5
    rw [h5, e]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;>
      rw [pl_rot, show Real.pi - η + η = 0 + Real.pi by ring, pl_add_pi, neg_neg]
  · -- the first coordinate is real
    subst h0
    have hJ : 0 < J (W t p) := by rw [e]; exact J_pos hρ hσ h1 (by linarith)
    have hd : dS (J (W t p)) = -1 := by unfold dS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
    have hM : mS m (J (W t p)) = Seq := by unfold mS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
    refine ⟨β, h1, fun η h2 h3 => ⟨-1, ?_⟩⟩
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (-1 : ℤ)) (W t p) = (pl σ (β - η), pl ρ (Real.pi - η)) := by
      rw [hM, zpow_neg_one, e, Seq_symm]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg] <;> rw [pl_rot]
      · rfl
      · rw [← pl_add_pi]; congr 1; ring
    have h4 : (pl σ (β - η), pl ρ (Real.pi - η)) ∈ HH2 := ⟨pl_mem hσ (by linarith) (by linarith), pl_mem hρ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + ((-1 * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, ?_⟩
    have h5 := cross_b H hσ hρ (by linarith) (by linarith) (by linarith) hp'
    rw [hp', hd, show Real.pi - (Real.pi - η) = η by ring, Seq_apply] at h5
    refine H.inj t _ _ ?_
    rw [show t + ((-1 * -1 : ℤ) : ZMod (m + 2)) - 1 = t by push_cast; ring] at h5
    rw [h5, e]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg] <;> rw [pl_rot]
    · rw [show Real.pi - η + η = 0 + Real.pi by ring, pl_add_pi, neg_neg]
    · congr 1; ring
  · -- the second coordinate is real
    subst h1
    have hJ : J (W t p) < 0 := by rw [e]; exact J_neg hρ hσ h0 (by linarith)
    have hd : dS (J (W t p)) = 1 := by unfold dS; rw [if_pos hJ]
    have hM : mS m (J (W t p)) = Keq (cc m) := by unfold mS; rw [if_pos hJ]
    have him : 0 < (pl ρ α + (cc m : ℂ) * pl σ 0).im := by
      rw [pl_zero, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero, pl_im]; exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi h0 hα')
    obtain ⟨τ, κ, hτ, hκ, hκ', e4⟩ := exists_pl (mem_H.2 (Or.inl him))
    have hκ0 : 0 < κ := by
      rcases hκ.eq_or_lt with h | h
      · rw [e4, ← h, pl_im, Real.sin_zero, mul_zero] at him; exact absurd him (lt_irrefl _)
      · exact h
    refine ⟨κ, hκ0, fun η h2 h3 => ⟨-1, ?_⟩⟩
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (-1 : ℤ)) (W t p) = (pl σ (Real.pi - η), pl τ (κ - η)) := by
      rw [hM, zpow_neg_one, e, Keq_symm]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [mul_neg, pl_rot, ← pl_add_pi]; congr 1; ring
      · rw [e4, pl_rot]; rfl
    have h4 : (pl σ (Real.pi - η), pl τ (κ - η)) ∈ HH2 := ⟨pl_mem hσ (by linarith) (by linarith), pl_mem hτ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + ((-1 * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, ?_⟩
    have h5 := cross_c H hσ hτ (by linarith) (by linarith) (by linarith) hp'
    rw [hp', hd, show Real.pi - (Real.pi - η) = η by ring, Keq_apply] at h5
    refine H.inj t _ _ ?_
    rw [show t + ((-1 * 1 : ℤ) : ZMod (m + 2)) + 1 = t by push_cast; ring] at h5
    rw [h5, e]
    have e5 : Complex.exp ((η : ℂ) * Complex.I) * pl σ (Real.pi - η) = -pl σ 0 := by
      rw [pl_rot, show Real.pi - η + η = 0 + Real.pi by ring, pl_add_pi]
    have e6 : Complex.exp ((η : ℂ) * Complex.I) * pl τ (κ - η) = pl ρ α + (cc m : ℂ) * pl σ 0 := by
      rw [pl_rot, show κ - η + η = κ by ring, e4]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination e6 + (cc m : ℂ) * e5
    · linear_combination -e5
  · -- no coordinate is real
    refine ⟨min α β, lt_min h0 h1, fun η h2 h3 => ⟨0, ?_⟩⟩
    have l1 := min_le_left α β
    have l2 := min_le_right α β
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (0 : ℤ)) (W t p) = (pl ρ (α - η), pl σ (β - η)) := by
      rw [zpow_zero, le_one, e]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)
    have h4 : (pl ρ (α - η), pl σ (β - η)) ∈ HH2 := ⟨pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + (((0 : ℤ) * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, H.inj t _ _ ?_⟩
    rw [zero_mul, Int.cast_zero, add_zero] at hp'
    rw [rot2 H hρ hσ (by linarith) (by linarith) (by linarith) (by linarith) hp' h2.le (by linarith) (by linarith), e]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> ring

/-- the orbit of a point under the rotations: at each time the point is `[t + k d; e^(iθ) M^k w]` for an integer `k` -/
theorem orbit_all (t : ZMod (m + 2)) (p : S) (hp : W t p ∈ HH2) (θ : ℝ) : ∃ k : ℤ,
    W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2 := by
  set A : Set ℝ := {θ | ∃ k : ℤ, W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2} with hA
  have hadd : ∀ a b : ℝ, act (((b - a : ℝ) : ℂ) * Complex.I) (act ((a : ℂ) * Complex.I) p) = act ((b : ℂ) * Complex.I) p := fun a b => by
    rw [← H.add]; congr 1; push_cast; ring
  have hexp : ∀ a b : ℝ, Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) * Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := fun a b => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hopen : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro θ ⟨k, h1, h2⟩
    have h3 := loc_step H _ _ (by rw [h1]; exact h2)
    rw [h1, J_smul, J_zpow] at h3
    obtain ⟨ε, hε, h4⟩ := h3
    refine ⟨ε, hε, fun θ' hθ' => ?_⟩
    obtain ⟨k', h5, h6⟩ := h4 (θ' - θ) (by rw [← Real.dist_eq]; exact hθ')
    have e : Complex.exp (((θ' - θ : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k') (Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p)) =
        Complex.exp ((θ' : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (k' + k)) (W t p) := by
      rw [map_smul, smul_smul, hexp, zpow_add, LinearEquiv.mul_apply]
    rw [e] at h5 h6
    rw [hadd, add_assoc, ← Int.cast_add, ← add_mul, add_comm k k'] at h5
    exact ⟨k' + k, h5, h6⟩
  have hclosed : IsClosed A := by
    refine isClosed_of_closure_subset fun θ hθ => ?_
    obtain ⟨t', ht'⟩ := H.ex (act ((θ : ℂ) * Complex.I) p)
    obtain ⟨ε, hε, h4⟩ := loc_step H t' _ ht'
    obtain ⟨θ1, ⟨k, h1, h2⟩, hd⟩ := Metric.mem_closure_iff.1 hθ ε hε
    obtain ⟨k', h5, h6⟩ := h4 (θ1 - θ) (by rw [← Real.dist_eq, dist_comm]; exact hd)
    rw [hadd] at h5
    have h7 := H.uniq _ _ _ (by rw [h1]; exact h2) (by rw [h5]; exact h6)
    rw [h7, h5] at h1
    have h8 := congrArg J h1
    rw [J_smul, J_zpow, J_smul, J_zpow] at h8
    rw [h8] at h1 h7
    refine ⟨k - k', ?_⟩
    have h9 : (mS m (J (W t p)) ^ k') (W t' (act ((θ : ℂ) * Complex.I) p)) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) := by
      have := congrArg (fun v => Complex.exp (((θ - θ1 : ℝ) : ℂ) * Complex.I) • v) h1
      simp only [smul_smul] at this
      rw [hexp θ1 θ] at this
      rw [← this, ← Complex.exp_add, show ((θ - θ1 : ℝ) : ℂ) * Complex.I + ((θ1 - θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul]
    have h10 : W t' (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (k - k')) (W t p) := by
      rw [sub_eq_neg_add, zpow_add, LinearEquiv.mul_apply, ← map_smul, ← h9, ← LinearEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, le_one]
    have h11 : t + (((k - k') * dS (J (W t p)) : ℤ) : ZMod (m + 2)) = t' := by
      rw [sub_mul, Int.cast_sub]; linear_combination h7
    rw [h11, ← h10]
    exact ⟨rfl, ht'⟩
  have h0 : (0 : ℝ) ∈ A := ⟨0, by
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, H.zero, Int.cast_zero, add_zero, zpow_zero, le_one]
    exact ⟨trivial, hp⟩⟩
  have : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have h1 : θ ∈ A := by rw [this]; trivial
  exact h1

end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)

section Rank
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The two nodes: `w` is white, `b` is black, and there is no other node. -/
structure R2 (χ : Bicolouring cs) (w b : B) : Prop where
  irr : IsIrreducible M
  hw : χ.colour w = false
  hb : χ.colour b = true
  all : ∀ i, i = w ∨ i = b

theorem x_add_two (χ : Bicolouring cs) (w b : B) (n : ℕ) : x χ w b (n + 2) = Rphi χ (x χ w b n) := by
  unfold x
  rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega, Function.iterate_succ_apply']

theorem x_zero (χ : Bicolouring cs) (w b : B) : x χ w b 0 = -simpleRoot w := rfl
theorem x_one (χ : Bicolouring cs) (w b : B) : x χ w b 1 = simpleRoot b := rfl

variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)
include r

theorem R2.ne : w ≠ b := fun h => by have := r.hw; rw [h, r.hb] at this; exact Bool.noConfusion this

theorem R2.w_of {j : B} (h : χ.colour j = false) : j = w := (r.all j).resolve_right fun e => by rw [e, r.hb] at h; exact Bool.noConfusion h
theorem R2.b_of {j : B} (h : χ.colour j = true) : j = b := (r.all j).resolve_left fun e => by rw [e, r.hw] at h; exact Bool.noConfusion h

theorem x_lev (n : ℕ) : x χ w b n ∈ lev χ n := by
  unfold x lev
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos h]; exact ⟨_, ⟨w, r.hw, rfl⟩, rfl⟩
  · rw [if_neg h, if_neg h]; exact ⟨_, ⟨b, r.hb, rfl⟩, rfl⟩

theorem lev_x {n : ℕ} {a : B →₀ ℝ} (h : a ∈ lev χ n) : a = x χ w b n := by
  unfold lev at h; unfold x
  by_cases h0 : n % 2 = 0
  · rw [if_pos h0] at h; rw [if_pos h0]
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := h; rw [r.w_of hj]
  · rw [if_neg h0] at h; rw [if_neg h0]
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := h; rw [r.b_of hj]

theorem levIdx_x {n : ℕ} (hn : n ≤ χ.order + 1) : levIdx χ (x χ w b n) = n := HXT41.levIdx_eq cs r.irr χ hn (x_lev r n)

theorem x_ap {n : ℕ} (hn : n ≤ χ.order + 1) : x χ w b n ∈ aPos cs := (F44.OptApi.levelsL1_at cs r.irr χ).1 n hn (x_lev r n)

theorem x_top : x χ w b χ.order = simpleRoot w ∧ x χ w b (χ.order + 1) = -simpleRoot b := by
  have h := F44.top_levels cs χ (F44.OptApi.levelsL1_at cs r.irr χ)
  constructor
  · have h1 := x_lev r χ.order; rw [h.1] at h1
    obtain ⟨j, hj, e⟩ := h1; rw [e, r.w_of hj]
  · have h1 := x_lev r (χ.order + 1); rw [h.2] at h1
    obtain ⟨j, hj, e⟩ := h1; rw [e, r.b_of hj]

theorem x_per : Function.Periodic (x χ w b) (χ.order + 2) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [zero_add, x_add_two, (x_top r).1, F44.Vert.rphi_white χ r.hw, x_zero]
  | one => rw [show 1 + (χ.order + 2) = (χ.order + 1) + 2 by ring, x_add_two, (x_top r).2, F44.Vert.rphi_black χ r.hb, x_one]
  | more n h1 h2 => rw [show n + 2 + (χ.order + 2) = (n + (χ.order + 2)) + 2 by ring, x_add_two, h1, x_add_two]

theorem prod_w : χ.prod false = cs.simple w := by
  refine (F16.RkModel.bic_prod_eq' χ false {w} (by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨r.w_of, fun h => h ▸ r.hw⟩) (by simp)).trans (Finset.noncommProd_singleton _ _)

theorem prod_b : χ.prod true = cs.simple b := by
  refine (F16.RkModel.bic_prod_eq' χ true {b} (by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨r.b_of, fun h => h ▸ r.hb⟩) (by simp)).trans (Finset.noncommProd_singleton _ _)

theorem order_eq : χ.order = M.M w b := by
  unfold Bicolouring.order
  rw [prod_w r, prod_b r, F16.Glue.orderOf_simple_mul_simple, M.symmetric]

theorem order_ge : 3 ≤ χ.order := by
  have h0 : 0 < χ.order := orderOf_pos _
  have h1 : χ.order ≠ 1 := by rw [order_eq r]; exact M.off_diagonal w b r.ne
  have h2 : χ.order ≠ 2 := by
    rw [order_eq r]
    intro h
    obtain ⟨p⟩ := r.irr.2.preconnected w b
    cases p with
    | nil => exact r.ne rfl
    | cons ha q =>
      rename_i v
      have hv : v = b := (r.all v).resolve_left fun e => ha.ne e.symm
      subst hv
      have := (SimpleGraph.fromRel_adj _ _ _).1 ha
      rcases this.2 with h3 | h3
      · exact h3 h
      · exact h3 (by rw [M.symmetric]; exact h)
  omega

/-! ### the reflections on the simple roots -/

theorem act_b_w : CoxeterSystem.geometricRepresentation cs (cs.simple b) (simpleRoot w) = simpleRoot w + cc χ.order • simpleRoot b := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, order_eq r, M.symmetric b w]
  unfold cc; module

theorem act_w_b : CoxeterSystem.geometricRepresentation cs (cs.simple w) (simpleRoot b) = simpleRoot b + cc χ.order • simpleRoot w := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, order_eq r]
  unfold cc; module

local notation "γ" => CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
local notation "γ'" => CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹

theorem gam_w : γ (simpleRoot w) = -(simpleRoot w + cc χ.order • simpleRoot b) := by
  rw [prod_w r, prod_b r, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg, act_b_w r]

theorem gam_b : γ (simpleRoot b) = -simpleRoot b + cc χ.order • (simpleRoot w + cc χ.order • simpleRoot b) := by
  rw [prod_w r, prod_b r, F16.Glue.geometricRepresentation_mul_apply, act_w_b r, map_add, map_smul, act_b_w r, F16.Glue.geometricRepresentation_simple_simpleRoot]

theorem gami_b : γ' (simpleRoot b) = -(simpleRoot b + cc χ.order • simpleRoot w) := by
  rw [prod_w r, prod_b r, mul_inv_rev, cs.inv_simple, cs.inv_simple, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg, act_w_b r]

theorem gami_w : γ' (simpleRoot w) = -simpleRoot w + cc χ.order • (simpleRoot b + cc χ.order • simpleRoot w) := by
  rw [prod_w r, prod_b r, mul_inv_rev, cs.inv_simple, cs.inv_simple, F16.Glue.geometricRepresentation_mul_apply, act_b_w r, map_add, map_smul, act_w_b r, F16.Glue.geometricRepresentation_simple_simpleRoot]

theorem x_gam {n : ℕ} (hn : n < χ.order) : x χ w b (n + 2) = γ (x χ w b n) := by
  rw [x_add_two]
  obtain ⟨_, ⟨_, _, h⟩ | ⟨h, _, _⟩⟩ := FANDET.lev_R cs χ r.irr (x_ap r (by omega : n ≤ χ.order + 1))
  · exact h
  · rw [levIdx_x r (by omega)] at h; omega

/-- the mesh relation below the top level -/
theorem mesh {n : ℕ} (hn : n + 1 ≤ χ.order) : x χ w b (n + 2) = -x χ w b n + cc χ.order • x χ w b (n + 1) := by
  have h3 := order_ge r
  induction n using Nat.twoStepInduction with
  | zero => rw [x_gam r (by omega), x_zero, x_one, map_neg, gam_w r]; module
  | one => rw [x_gam r (by omega), x_one, gam_b r, show 1 + 1 = 0 + 2 by rfl, x_gam r (by omega), x_zero, map_neg, gam_w r]; module
  | more n h1 h2 =>
    rw [x_gam r (by omega : n + 2 < χ.order), h1 (by omega), map_add, map_neg, map_smul, ← x_gam r (by omega), ← x_gam r (by omega : n + 1 < χ.order), ← h1 (by omega)]

/-! ### the labels as a cyclic sequence -/

theorem X_cast (n : ℕ) : X χ w b (n : ZMod (χ.order + 2)) = x χ w b n := by
  unfold X; rw [ZMod.val_natCast]; exact (x_per r).map_mod_nat n

theorem cast_surj (t : ZMod (χ.order + 2)) : ∃ n : ℕ, n ≤ χ.order + 1 ∧ (n : ZMod (χ.order + 2)) = t :=
  ⟨t.val, by have := ZMod.val_lt t; omega, ZMod.natCast_zmod_val t⟩

theorem X_add_two (t : ZMod (χ.order + 2)) : X χ w b (t + 2) = Rphi χ (X χ w b t) := by
  obtain ⟨n, -, rfl⟩ := cast_surj r t
  rw [show ((n : ZMod (χ.order + 2)) + 2) = ((n + 2 : ℕ) : ZMod (χ.order + 2)) by push_cast; rfl, X_cast r, X_cast r, x_add_two]

theorem X_ap (t : ZMod (χ.order + 2)) : X χ w b t ∈ aPos cs := x_ap r (by have := ZMod.val_lt t; omega)

theorem X_inj : Function.Injective (X χ w b) := fun s t h => by
  have h1 := congrArg (levIdx χ) h
  unfold X at h1
  rw [levIdx_x r (by have := ZMod.val_lt s; omega), levIdx_x r (by have := ZMod.val_lt t; omega)] at h1
  exact ZMod.val_injective _ h1

theorem X_surj {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ t, a = X χ w b t := by
  obtain ⟨-, h2⟩ := HXT41.levIdx_spec cs r.irr χ ha
  exact ⟨(levIdx χ a : ZMod (χ.order + 2)), by rw [X_cast r]; exact lev_x r h2⟩

theorem X0 : X χ w b 0 = -simpleRoot w := by have := X_cast r 0; rwa [Nat.cast_zero, x_zero] at this
theorem X1 : X χ w b 1 = simpleRoot b := by have := X_cast r 1; rwa [Nat.cast_one, x_one] at this
theorem Xm1 : X χ w b (-1) = -simpleRoot b := by
  have e : (-1 : ZMod (χ.order + 2)) = ((χ.order + 1 : ℕ) : ZMod (χ.order + 2)) := by
    have h : ((χ.order + 2 : ℕ) : ZMod (χ.order + 2)) = 0 := ZMod.natCast_self _
    have h' : ((χ.order : ZMod (χ.order + 2)) + 2) = 0 := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one]; linear_combination -h'
  rw [e, X_cast r, (x_top r).2]
theorem Xm2 : X χ w b (-2) = simpleRoot w := by
  have e : (-2 : ZMod (χ.order + 2)) = ((χ.order : ℕ) : ZMod (χ.order + 2)) := by
    have h : ((χ.order + 2 : ℕ) : ZMod (χ.order + 2)) = 0 := ZMod.natCast_self _
    have h' : ((χ.order : ZMod (χ.order + 2)) + 2) = 0 := by exact_mod_cast h
    linear_combination -h'
  rw [e, X_cast r, (x_top r).1]

theorem X_iter (k : ℕ) (t : ZMod (χ.order + 2)) : (Rphi χ)^[k] (X χ w b t) = X χ w b (t + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← X_add_two r]; congr 1; push_cast; ring

end Rank
end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)

section Clus
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)
include r

local notation "L" => ZMod (χ.order + 2)

theorem root_eq {i j : B} (h : ∀ k, k = i ∨ k = j) (hij : i ≠ j) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (h0 : a i = 0) : a = simpleRoot j ∨ a = -simpleRoot j := by
  obtain ⟨g, k, hk⟩ := F44.Vert.mem_roots_of_mem_aPos cs ha
  have e : a = a j • simpleRoot j := by
    ext l
    rcases h l with rfl | rfl
    · rw [h0, Finsupp.smul_apply]; simp [simpleRoot, Finsupp.single_apply, hij.symm]
    · rw [Finsupp.smul_apply]; simp [simpleRoot]
  have n1 : ∀ l : B, F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot l) = 1 := fun l => by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal]; simp
  have h1 : F16.CoxeterMatrix.geometricForm M a a = 1 := by
    rw [← hk, F16.Glue.geometricForm_geometricRepresentation, n1]
  replace h1 : F16.CoxeterMatrix.geometricForm M (a j • simpleRoot j) (a j • simpleRoot j) = 1 := by rw [← e]; exact h1
  rw [map_smul, map_smul, LinearMap.smul_apply, n1, smul_eq_mul, smul_eq_mul, mul_one] at h1
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · left; rw [e, h2, one_smul]
  · right; rw [e, h2, neg_one_smul]

theorem compat_succ (n : ℕ) : Compat χ (x χ w b n) (x χ w b (n + 1)) := by
  have key : ∀ n, Compat χ (x χ w b n) (x χ w b (n + 1)) → Compat χ (x χ w b (n + 2)) (x χ w b (n + 1 + 2)) := fun n h => by
    have h1 : x χ w b n ∈ aPos cs := by rw [← X_cast r]; exact X_ap r _
    have h2 : x χ w b (n + 1) ∈ aPos cs := by rw [← X_cast r]; exact X_ap r _
    rw [x_add_two, x_add_two]
    by_cases e : x χ w b n = x χ w b (n + 1)
    · rw [← e] at h ⊢
      obtain ⟨k, i, h3, h4⟩ := h
      rw [h3] at h4; simp [simpleRoot] at h4
    · exact (F44.Bridge.compat_rphi cs r.irr χ h1 h2 e).2 h
  have h0 : Compat χ (x χ w b 0) (x χ w b 1) := ⟨0, w, rfl, by
    rw [Function.iterate_zero, id, x_one]; simp [simpleRoot, Finsupp.single_apply, r.ne.symm]⟩
  have h1 : Compat χ (x χ w b 1) (x χ w b 2) := by
    have h2 : Compat χ (x χ w b (χ.order + 1)) (x χ w b (χ.order + 1 + 1)) := ⟨0, b, (x_top r).2, by
      rw [Function.iterate_zero, id, show χ.order + 1 + 1 = 0 + (χ.order + 2) by ring, x_per r, x_zero]; simp [simpleRoot, Finsupp.single_apply, r.ne]⟩
    have h3 := key _ h2
    rwa [show χ.order + 1 + 2 = 1 + (χ.order + 2) by ring, show χ.order + 1 + 1 + 2 = 2 + (χ.order + 2) by ring, x_per r, x_per r] at h3
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n h _ => exact key n h

theorem compat_X (t : L) : Compat χ (X χ w b t) (X χ w b (t + 1)) := by
  obtain ⟨n, -, rfl⟩ := cast_surj r t
  rw [show ((n : L) + 1) = ((n + 1 : ℕ) : L) by push_cast; rfl, X_cast r, X_cast r]
  exact compat_succ r n

/-- two compatible labels are neighbours -/
theorem compat_adj {s t : L} (h : Compat χ (X χ w b s) (X χ w b t)) : t = s + 1 ∨ s = t + 1 := by
  obtain ⟨k, i, h1, h2⟩ := h
  rw [X_iter r] at h1 h2
  rcases r.all i with rfl | rfl
  · rw [← X0 r] at h1
    have e1 := X_inj r h1
    rcases root_eq r r.all r.ne (X_ap r _) h2 with h3 | h3
    · rw [← X1 r] at h3; left; linear_combination X_inj r h3 - e1
    · rw [← Xm1 r] at h3; right; linear_combination e1 - X_inj r h3
  · rw [← Xm1 r] at h1
    have e1 := X_inj r h1
    rcases root_eq r (fun k => (r.all k).symm) r.ne.symm (X_ap r _) h2 with h3 | h3
    · rw [← Xm2 r] at h3; right; linear_combination e1 - X_inj r h3
    · rw [← X0 r] at h3; left; linear_combination X_inj r h3 - e1

/-! ### the clusters -/

theorem cl_w (t : L) : cl χ w b t w = X χ w b t := if_pos rfl
theorem cl_b (t : L) : cl χ w b t b = X χ w b (t + 1) := if_neg r.ne.symm

theorem one_ne : (1 : L) ≠ 0 := by
  have h3 := order_ge r
  intro h
  have : ((1 : ℕ) : L) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this; omega

theorem two_ne : (2 : L) ≠ 0 := by
  have h3 := order_ge r
  intro h
  have : ((2 : ℕ) : L) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd two_pos this; omega

theorem univ_eq : (Finset.univ : Finset B) = {w, b} := by
  ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact r.all i

theorem card_two : Fintype.card B = 2 := by rw [← Finset.card_univ, univ_eq r, Finset.card_pair r.ne]

theorem lists_cl (t : L) : Lists χ (cl χ w b t) := by
  have hne : X χ w b t ≠ X χ w b (t + 1) := fun h => one_ne r (by linear_combination -(X_inj r h))
  have hinj : Function.Injective (cl χ w b t) := fun i j h => by
    rcases r.all i with rfl | rfl <;> rcases r.all j with rfl | rfl
    · rfl
    · rw [cl_w r, cl_b r] at h; exact absurd h hne
    · rw [cl_w r, cl_b r] at h; exact absurd h.symm hne
    · rfl
  refine ⟨hinj, (F76.OneSheet.isCluster_iff cs χ _).2 ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩⟩
  rw [F44.Bridge.mem_gammaC_iff]
  constructor
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rcases r.all i with rfl | rfl
    · rw [cl_w r]; exact X_ap r _
    · rw [cl_b r]; exact X_ap r _
  · intro a ha a' ha' hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha'
    rcases r.all i with rfl | rfl <;> rcases r.all j with rfl | rfl
    · exact absurd rfl hn
    · rw [cl_w r, cl_b r]; exact compat_X r t
    · rw [cl_w r, cl_b r]; exact (F44.Bridge.compat_symm cs r.irr χ (X_ap r _) (X_ap r _) hne).1 (compat_X r t)
    · exact absurd rfl hn

theorem lists_cases {c : B → B →₀ ℝ} (hc : Lists χ c) : ∃ t : L, (c w = X χ w b t ∧ c b = X χ w b (t + 1)) ∨ (c b = X χ w b t ∧ c w = X χ w b (t + 1)) := by
  obtain ⟨s, hs⟩ := X_surj r (mem_ap cs χ hc w)
  obtain ⟨t, ht⟩ := X_surj r (mem_ap cs χ hc b)
  have h1 := (F44.Bridge.mem_gammaC_iff χ _).1 hc.2.1
  have h2 := h1.2 _ (Finset.mem_image_of_mem c (Finset.mem_univ w)) _ (Finset.mem_image_of_mem c (Finset.mem_univ b)) (hc.1.ne r.ne)
  rw [hs, ht] at h2
  rcases compat_adj r h2 with e | e
  · exact ⟨s, Or.inl ⟨hs, by rw [ht, e]⟩⟩
  · exact ⟨t, Or.inr ⟨ht, by rw [hs, e]⟩⟩

/-- each list of a cluster is one of the lists `C_t`, up to the exchange of the two positions -/
theorem lists_swap {c : B → B →₀ ℝ} (hc : Lists χ c) : ∃ t : L, c = cl χ w b t ∨ c = cl χ w b t ∘ Equiv.swap w b := by
  obtain ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := lists_cases r hc
  · refine ⟨t, Or.inl (funext fun i => ?_)⟩
    rcases r.all i with rfl | rfl
    · rw [h1, cl_w r]
    · rw [h2, cl_b r]
  · refine ⟨t, Or.inr (funext fun i => ?_)⟩
    rcases r.all i with rfl | rfl
    · rw [Function.comp_apply, Equiv.swap_apply_left, h2, cl_b r]
    · rw [Function.comp_apply, Equiv.swap_apply_right, h1, cl_w r]

/-! ### the coordinates of the next label -/

theorem col_next (t : L) (i : B) : col cs χ (cl χ w b t) (X χ w b (t + 2)) i = if i = w then -1 else cc χ.order := by
  have h3 := order_ge r
  refine (congrFun (col_unique cs χ r.irr (lists_cl r t) (g := fun i => if i = w then -1 else cc χ.order) ?_) i).symm
  rw [univ_eq r, Finset.sum_pair r.ne, if_pos rfl, if_neg r.ne.symm, cl_w r, cl_b r]
  obtain ⟨n, hn, rfl⟩ := cast_surj r t
  rw [show ((n : L) + 2) = ((n + 2 : ℕ) : L) by push_cast; rfl, show ((n : L) + 1) = ((n + 1 : ℕ) : L) by push_cast; rfl, X_cast r, X_cast r, X_cast r]
  unfold F79.winLift
  rcases (by omega : n + 1 ≤ χ.order ∨ n = χ.order ∨ n = χ.order + 1) with h | h | h
  · by_cases h' : n + 1 = χ.order
    · rw [levIdx_x r (by omega : n + 2 ≤ χ.order + 1), levIdx_x r (by omega : n ≤ χ.order + 1), levIdx_x r (by omega : n + 1 ≤ χ.order + 1), if_pos (by omega), if_pos (by omega), mesh r h, neg_one_smul]
    · rw [levIdx_x r (by omega : n + 2 ≤ χ.order + 1), levIdx_x r (by omega : n ≤ χ.order + 1), levIdx_x r (by omega : n + 1 ≤ χ.order + 1), if_pos (by omega), if_pos (by omega), mesh r h, neg_one_smul]
  · subst h
    have e : x χ w b (χ.order + 2) = x χ w b 0 := by have := x_per r 0; rwa [zero_add] at this
    rw [e, levIdx_x r (by omega : 0 ≤ χ.order + 1), levIdx_x r (by omega : χ.order ≤ χ.order + 1), levIdx_x r le_rfl, if_neg (by omega), if_neg (by omega), (x_top r).1, (x_top r).2, x_zero, map_neg, gami_w r, gami_b r]
    module
  · subst h
    have e : x χ w b (χ.order + 1 + 2) = x χ w b 1 := by have := x_per r 1; rwa [show 1 + (χ.order + 2) = χ.order + 1 + 2 by ring] at this
    have e' : x χ w b (χ.order + 1 + 1) = x χ w b 0 := by have := x_per r 0; rwa [zero_add] at this
    rw [e, e', levIdx_x r (by omega : 1 ≤ χ.order + 1), levIdx_x r (by omega : 0 ≤ χ.order + 1), levIdx_x r le_rfl, if_neg (by omega), if_pos (by omega), (x_top r).2, x_zero, x_one, map_neg, gami_b r]
    module

theorem col_prev (t : L) (i : B) : col cs χ (cl χ w b (t + 1)) (X χ w b t) i = if i = b then -1 else 0 :=
  col_pre cs χ r.irr (lists_cl r _) (X_ap r t) (by rw [cl_b r, ← X_add_two r]; congr 1; ring) i

/-! ### the flip rule -/

theorem mulVec_two (G : Matrix B B ℝ) (y : B → ℝ) (i : B) : G.mulVec y i = G i w * y w + G i b * y b := by
  rw [Matrix.mulVec, dotProduct, univ_eq r, Finset.sum_pair r.ne]

theorem flip_neg {t : L} {φ : TT χ} (h : q χ (cl χ w b t) φ.1 w ≤ 0) :
    q χ (cl χ w b (t + 1)) φ.1 w = q χ (cl χ w b t) φ.1 b + cc χ.order * q χ (cl χ w b t) φ.1 w ∧ q χ (cl χ w b (t + 1)) φ.1 b = -q χ (cl χ w b t) φ.1 w := by
  have hc : ∀ i j, Gm cs χ (cl χ w b t) (cl χ w b (t + 1)) i j = col cs χ (cl χ w b t) (cl χ w b (t + 1) j) i := fun i j => rfl
  have g1 : ∀ i, Gm cs χ (cl χ w b t) (cl χ w b (t + 1)) i w = if i = b then 1 else 0 := fun i => by
    rw [hc, cl_w r, ← cl_b r t, col_self cs χ r.irr (lists_cl r t)]
  have g2 : ∀ i, Gm cs χ (cl χ w b t) (cl χ w b (t + 1)) i b = if i = w then -1 else cc χ.order := fun i => by
    rw [hc, cl_b r, show t + 1 + 1 = t + 2 by ring, col_next r]
  set u := q χ (cl χ w b t) φ.1 with hu
  have h1 := lem4 cs χ r.irr (lists_cl r t) (lists_cl r (t + 1)) (φ := φ)
    (y := fun i => if i = w then max (u b + cc χ.order * u w) 0 else -u w) (v := fun i => if i = w then 0 else max (u b + cc χ.order * u w) 0 - (u b + cc χ.order * u w))
    (fun i => by split_ifs; exacts [le_max_right _ _, by linarith])
    (fun i => by split_ifs; exacts [le_rfl, by linarith [le_max_left (u b + cc χ.order * u w) 0]])
    (by
      funext i
      rw [Pi.sub_apply, mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm]
      rcases r.all i with rfl | rfl
      · rw [if_neg r.ne, if_pos rfl, if_pos rfl, ← hu]; ring
      · rw [if_pos rfl, if_neg r.ne.symm, if_neg r.ne.symm, ← hu]; ring)
  have hw := congrFun h1 w
  have hb := congrFun h1 b
  rw [mulVec_two r, g1, g2, if_neg r.ne, if_pos rfl, ← hu] at hw
  rw [mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm, ← hu] at hb
  constructor
  · linear_combination hb + cc χ.order * hw
  · linear_combination -hw

theorem flip_pos_aux {t : L} {φ : TT χ} (h : q χ (cl χ w b (t + 1)) φ.1 b ≤ 0) :
    q χ (cl χ w b (t + 1)) φ.1 w = q χ (cl χ w b t) φ.1 b ∧ q χ (cl χ w b (t + 1)) φ.1 b = -q χ (cl χ w b t) φ.1 w := by
  have hc : ∀ i j, Gm cs χ (cl χ w b (t + 1)) (cl χ w b t) i j = col cs χ (cl χ w b (t + 1)) (cl χ w b t j) i := fun i j => rfl
  have g1 : ∀ i, Gm cs χ (cl χ w b (t + 1)) (cl χ w b t) i w = if i = b then -1 else 0 := fun i => by
    rw [hc, cl_w r, col_prev r]
  have g2 : ∀ i, Gm cs χ (cl χ w b (t + 1)) (cl χ w b t) i b = if i = w then 1 else 0 := fun i => by
    rw [hc, cl_b r, ← cl_w r (t + 1), col_self cs χ r.irr (lists_cl r (t + 1))]
  set u := q χ (cl χ w b (t + 1)) φ.1 with hu
  have h1 := lem4 cs χ r.irr (lists_cl r (t + 1)) (lists_cl r t) (φ := φ)
    (y := fun i => if i = w then -u b else max (u w) 0) (v := fun i => if i = w then max (u w) 0 - u w else 0)
    (fun i => by split_ifs; exacts [by linarith, le_max_right _ _])
    (fun i => by split_ifs; exacts [by linarith [le_max_left (u w) 0], le_rfl])
    (by
      funext i
      rw [Pi.sub_apply, mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm]
      rcases r.all i with rfl | rfl
      · rw [if_neg r.ne, if_pos rfl, if_pos rfl, ← hu]; ring
      · rw [if_pos rfl, if_neg r.ne.symm, if_neg r.ne.symm, ← hu]; ring)
  have hw := congrFun h1 w
  have hb := congrFun h1 b
  rw [mulVec_two r, g1, g2, if_neg r.ne, if_pos rfl, ← hu] at hw
  rw [mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm, ← hu] at hb
  constructor
  · linear_combination -hw
  · linear_combination -hb

omit r in
/-- the flip rule at `x_t`: `(a, b) ↦ (b + c min(a, 0), -a)` -/
noncomputable def flp (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (u.2 + c * min u.1 0, -u.1)

theorem flip (t : L) (φ : TT χ) : qt χ w b (t + 1) φ.1 = flp (cc χ.order) (qt χ w b t φ.1) := by
  unfold qt flp
  dsimp only
  rcases le_total (q χ (cl χ w b t) φ.1 w) 0 with h | h
  · obtain ⟨h1, h2⟩ := flip_neg r h
    rw [min_eq_left h, h1, h2]
  · rw [min_eq_right h, mul_zero, add_zero]
    rcases le_or_gt (q χ (cl χ w b (t + 1)) φ.1 b) 0 with h1 | h1
    · obtain ⟨h2, h3⟩ := flip_pos_aux r h1
      rw [h2, h3]
    · exfalso
      obtain ⟨ψ, hψ⟩ := (hq cs χ r.irr (lists_cl r t)).surjective fun i =>
        if i = w then -q χ (cl χ w b (t + 1)) φ.1 b else q χ (cl χ w b (t + 1)) φ.1 w + cc χ.order * q χ (cl χ w b (t + 1)) φ.1 b
      rw [hq_apply] at hψ
      have hw := congrFun hψ w
      have hb := congrFun hψ b
      simp only [if_true] at hw
      simp only [if_neg r.ne.symm] at hb
      obtain ⟨h2, h3⟩ := flip_neg r (φ := ψ) (t := t) (by rw [hw]; linarith)
      have h4 : ψ = φ := q_inj cs χ r.irr (lists_cl r (t + 1)) (by
        funext i
        rcases r.all i with rfl | rfl
        · rw [h2, hw, hb]; ring
        · rw [h3, hw]; ring)
      rw [h4] at hw
      linarith

end Clus
end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)
open Topology Filter

section Chart
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)
include r

local notation "L" => ZMod (χ.order + 2)

omit r in
theorem Wt_re (t : L) (z : TT χ × TT χ) : (Wt χ w b t z).1.re = (qt χ w b t z.1.1).1 ∧ (Wt χ w b t z).1.im = (qt χ w b t z.2.1).1 ∧
    (Wt χ w b t z).2.re = (qt χ w b t z.1.1).2 ∧ (Wt χ w b t z).2.im = (qt χ w b t z.2.1).2 := by
  unfold Wt; simp

theorem qt_inj {t : L} {φ ψ : TT χ} (h : qt χ w b t φ.1 = qt χ w b t ψ.1) : φ = ψ := by
  refine q_inj cs χ r.irr (lists_cl r t) (funext fun i => ?_)
  rcases r.all i with rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem qt_surj (t : L) (u : ℝ × ℝ) : ∃ φ : TT χ, qt χ w b t φ.1 = u := by
  obtain ⟨φ, hφ⟩ := (hq cs χ r.irr (lists_cl r t)).surjective fun i => if i = w then u.1 else u.2
  rw [hq_apply] at hφ
  exact ⟨φ, Prod.ext ((congrFun hφ w).trans (if_pos rfl)) ((congrFun hφ b).trans (if_neg r.ne.symm))⟩

theorem Wt_inj {t : L} {z z' : TT χ × TT χ} (h : Wt χ w b t z = Wt χ w b t z') : z = z' := by
  obtain ⟨a1, a2, a3, a4⟩ := Wt_re (w := w) (b := b) t z
  obtain ⟨b1, b2, b3, b4⟩ := Wt_re (w := w) (b := b) t z'
  rw [h] at a1 a2 a3 a4
  exact Prod.ext (qt_inj r (Prod.ext (a1.symm.trans b1) (a3.symm.trans b3))) (qt_inj r (Prod.ext (a2.symm.trans b2) (a4.symm.trans b4)))

theorem Wt_surj (t : L) (u : ℂ × ℂ) : ∃ z, Wt χ w b t z = u := by
  obtain ⟨φ, h1⟩ := qt_surj r t (u.1.re, u.2.re)
  obtain ⟨ψ, h2⟩ := qt_surj r t (u.1.im, u.2.im)
  refine ⟨(φ, ψ), ?_⟩
  unfold Wt
  rw [h1, h2]
  exact Prod.ext (Complex.re_add_im _) (Complex.re_add_im _)

theorem Wt_cont (t : L) : Continuous (Wt χ w b t) := by
  have h : ∀ i, Continuous fun φ : TT χ => q χ (cl χ w b t) φ.1 i := fun i => (continuous_apply i).comp (q_cont cs χ χ _)
  have h1 := fun i => Complex.continuous_ofReal.comp ((h i).comp (continuous_fst (X := TT χ) (Y := TT χ)))
  have h2 := fun i => Complex.continuous_ofReal.comp ((h i).comp (continuous_snd (X := TT χ) (Y := TT χ)))
  exact ((h1 w).add ((h2 w).mul continuous_const)).prodMk ((h1 b).add ((h2 b).mul continuous_const))

/-- the flip rule on the complex coordinates -/
theorem Wt_flip (t : L) (z : TT χ × TT χ) : Wt χ w b (t + 1) z = flc (cc χ.order) (Wt χ w b t z) := by
  obtain ⟨a1, a2, a3, a4⟩ := Wt_re (w := w) (b := b) t z
  unfold flc
  rw [a1, a2]
  unfold Wt
  rw [flip r, flip r]
  unfold flp
  refine Prod.ext ?_ ?_ <;> dsimp only <;> push_cast <;> ring

/-- `S` is the union of the sets `{w_t ∈ H, w_(t+1) ∈ H}` -/
theorem CS_Wt (z : TT χ × TT χ) : z ∈ CS χ ↔ ∃ t : L, Wt χ w b t z ∈ HH2 := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨t, rfl | rfl⟩ := lists_swap r hc
    · exact ⟨t, h w, h b⟩
    · refine ⟨t, ?_, ?_⟩
      · have := h b
        rw [q_perm cs χ r.irr (lists_cl r t), q_perm cs χ r.irr (lists_cl r t), Equiv.swap_apply_right] at this; exact this
      · have := h w
        rw [q_perm cs χ r.irr (lists_cl r t), q_perm cs χ r.irr (lists_cl r t), Equiv.swap_apply_left] at this; exact this
  · rintro ⟨t, h1, h2⟩
    refine ⟨cl χ w b t, lists_cl r t, fun i => ?_⟩
    rcases r.all i with rfl | rfl
    · exact h1
    · exact h2

/-- a point with coordinates `≥ 0` in the chart `t` has its support in `C_t` -/
theorem cone_supp {t : L} {φ : TT χ} (h1 : 0 ≤ (qt χ w b t φ.1).1) (h2 : 0 ≤ (qt χ w b t φ.1).2) :
    (∀ y : Lbl cs, φ.1 y ≠ 0 → y.1 = X χ w b t ∨ y.1 = X χ w b (t + 1)) ∧ (qt χ w b t φ.1).1 = φ.1 ⟨X χ w b t, X_ap r t⟩ ∧ (qt χ w b t φ.1).2 = φ.1 ⟨X χ w b (t + 1), X_ap r _⟩ := by
  have hc : φ.1 ∈ TTD χ (cl χ w b t) := cone_of_nonneg cs χ r.irr (lists_cl r t) fun i => by
    rcases r.all i with rfl | rfl
    · exact h1
    · exact h2
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hc.2 y hy
    rcases r.all j with rfl | rfl
    · left; rw [← hj, cl_w r]
    · right; rw [← hj, cl_b r]
  · show q χ (cl χ w b t) φ.1 w = _
    rw [q_own cs χ r.irr (lists_cl r t) hc]
    exact congrArg φ.1 (Subtype.ext (cl_w r t))
  · show q χ (cl χ w b t) φ.1 b = _
    rw [q_own cs χ r.irr (lists_cl r t) hc]
    exact congrArg φ.1 (Subtype.ext (cl_b r t))

/-- the chart of a point of `S` with both coordinates in `H` is unique -/
theorem Wt_uniq {s t : L} {z : TT χ × TT χ} (hs : Wt χ w b s z ∈ HH2) (ht : Wt χ w b t z ∈ HH2) : s = t := by
  -- neighbours
  have nb : ∀ s : L, Wt χ w b s z ∈ HH2 → Wt χ w b (s + 1) z ∈ HH2 → False := fun s h1 h2 => by
    rw [Wt_flip r] at h2
    have h3 := mem_H.1 h1.1
    have h4 := mem_H.1 h2.2
    unfold flc at h4; simp only [Complex.neg_im, Complex.neg_re] at h4
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith [h3, h4]
  by_contra hne
  obtain ⟨a1, a2, a3, a4⟩ := Wt_re (w := w) (b := b) s z
  obtain ⟨b1, b2, b3, b4⟩ := Wt_re (w := w) (b := b) t z
  have im0 : ∀ {u : ℂ}, u ∈ Hhalf → 0 ≤ u.im := fun h => (mem_H.1 h).elim le_of_lt fun h => h.1.ge
  obtain ⟨c1, c2, c3⟩ := cone_supp r (t := s) (φ := z.2) (by rw [← a2]; exact im0 hs.1) (by rw [← a4]; exact im0 hs.2)
  obtain ⟨d1, d2, d3⟩ := cone_supp r (t := t) (φ := z.2) (by rw [← b2]; exact im0 ht.1) (by rw [← b4]; exact im0 ht.2)
  by_cases hy : ∃ y, z.2.1 y ≠ 0
  · obtain ⟨y, hy⟩ := hy
    have h1 := c1 y hy
    have h2 := d1 y hy
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h3 := X_inj r (h1.symm.trans h2)
    · exact hne h3
    · subst h3; exact nb t ht hs
    · subst h3; exact nb s hs ht
    · exact hne (add_right_cancel h3)
  · push Not at hy
    rw [hy] at c2 c3 d2 d3
    rw [c2] at a2; rw [c3] at a4; rw [d2] at b2; rw [d3] at b4
    have e1 : 0 < (Wt χ w b s z).1.re := ((mem_H.1 hs.1).resolve_left (by rw [a2]; exact lt_irrefl _)).2
    have e2 : 0 < (Wt χ w b s z).2.re := ((mem_H.1 hs.2).resolve_left (by rw [a4]; exact lt_irrefl _)).2
    have e3 : 0 < (Wt χ w b t z).1.re := ((mem_H.1 ht.1).resolve_left (by rw [b2]; exact lt_irrefl _)).2
    have e4 : 0 < (Wt χ w b t z).2.re := ((mem_H.1 ht.2).resolve_left (by rw [b4]; exact lt_irrefl _)).2
    obtain ⟨-, f2, f3⟩ := cone_supp r (t := s) (φ := z.1) (by rw [← a1]; exact e1.le) (by rw [← a3]; exact e2.le)
    obtain ⟨g1, -, -⟩ := cone_supp r (t := t) (φ := z.1) (by rw [← b1]; exact e3.le) (by rw [← b3]; exact e4.le)
    have h1 := g1 _ (by rw [← f2, ← a1]; exact e1.ne')
    have h2 := g1 _ (by rw [← f3, ← a3]; exact e2.ne')
    rcases h1 with h1 | h1
    · exact hne (X_inj r h1)
    · have h3 := X_inj r h1
      rcases h2 with h2 | h2
      · have h4 := X_inj r h2; exact two_ne r (by linear_combination h4 - h3)
      · have h4 := X_inj r h2; exact one_ne r (by linear_combination h4 - h3)

/-! ### the shift -/

theorem qt_shift (t : L) (φ : TT χ) : qt χ w b t (Tf χ φ.1) = qt χ w b (t + 2) φ.1 := by
  obtain ⟨d, hd, hφ⟩ := TT_list cs χ φ.2
  obtain ⟨s, hs⟩ : ∃ s : L, ∀ y : Lbl cs, φ.1 y ≠ 0 → y.1 = X χ w b s ∨ y.1 = X χ w b (s + 1) := by
    obtain ⟨s, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := lists_cases r hd
    · refine ⟨s, fun y hy => ?_⟩
      obtain ⟨j, hj⟩ := hφ.2 y hy
      rcases r.all j with rfl | rfl
      · left; rw [← hj, h1]
      · right; rw [← hj, h2]
    · refine ⟨s, fun y hy => ?_⟩
      obtain ⟨j, hj⟩ := hφ.2 y hy
      rcases r.all j with rfl | rfl
      · right; rw [← hj, h2]
      · left; rw [← hj, h1]
  have hT : Tf χ φ.1 ∈ TT χ := (Tf_iff cs χ r.irr _).2 φ.2
  have h1 : ∀ i, q χ (cl χ w b s) φ.1 i = φ.1 ⟨cl χ w b s i, mem_ap cs χ (lists_cl r s) i⟩ := q_self cs χ r.irr (lists_cl r s) fun y hy => by
    rcases hs y hy with e | e
    · exact ⟨w, by rw [cl_w r, e]⟩
    · exact ⟨b, by rw [cl_b r, e]⟩
  have h2 : ∀ i, q χ (cl χ w b (s - 2)) (Tf χ φ.1) i = Tf χ φ.1 ⟨cl χ w b (s - 2) i, mem_ap cs χ (lists_cl r _) i⟩ := q_self cs χ r.irr (lists_cl r _) fun y hy => by
    have e2 : ∀ u : L, X χ w b u = Rphi χ y.1 → X χ w b (u - 2) = y.1 := fun u hu => by
      apply (F47.Shared.rphi_bijOn cs χ).injOn (X_ap r _) y.2
      rw [← X_add_two r, sub_add_cancel, hu]
    rcases hs (up χ y) hy with e | e
    · exact ⟨w, by rw [cl_w r]; exact e2 s e.symm⟩
    · exact ⟨b, by rw [cl_b r, ← e2 (s + 1) e.symm]; congr 1; ring⟩
  have h3 : qt χ w b (s - 2) (Tf χ φ.1) = qt χ w b s φ.1 := by
    unfold qt
    rw [h1, h1, h2, h2]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · refine congrArg φ.1 (Subtype.ext ?_)
      show Rphi χ (cl χ w b (s - 2) w) = cl χ w b s w
      rw [cl_w r, cl_w r, ← X_add_two r, sub_add_cancel]
    · refine congrArg φ.1 (Subtype.ext ?_)
      show Rphi χ (cl χ w b (s - 2) b) = cl χ w b s b
      rw [cl_b r, cl_b r, ← X_add_two r]; congr 1; ring
  have h4 : ∀ k : ℕ, qt χ w b (s - 2 + k) (Tf χ φ.1) = qt χ w b (s + k) φ.1 := fun k => by
    induction k with
    | zero => simpa using h3
    | succ k ih =>
      have e1 := flip r (s - 2 + k) ⟨Tf χ φ.1, hT⟩
      have e2 := flip r (s + k) φ
      rw [show s - 2 + ((k + 1 : ℕ) : L) = s - 2 + k + 1 by push_cast; ring, show s + ((k + 1 : ℕ) : L) = s + k + 1 by push_cast; ring]
      rw [e2, ← ih]; exact e1
  obtain ⟨k, -, hk⟩ := cast_surj r (t + 2 - s)
  have h5 := h4 k
  rw [hk] at h5
  rwa [show s - 2 + (t + 2 - s) = t by ring, show s + (t + 2 - s) = t + 2 by ring] at h5

theorem Wt_shift (t : L) (x y : TT χ) (x' y' : TT χ) (hx : x'.1 = Tf χ x.1) (hy : y'.1 = Tf χ y.1) : Wt χ w b t (x', y') = Wt χ w b (t + 2) (x, y) := by
  unfold Wt
  dsimp only
  rw [hx, hy, qt_shift r, qt_shift r]

omit r in
/-- The four rules of the flow of the Euler field in the charts `C_t` of the rank two space. -/
structure Rules (χ : Bicolouring cs) (w b : B) (act : ℂ → CS χ → CS χ) : Prop where
  zero : ∀ p, act 0 p = p
  add : ∀ s t p, act (s + t) p = act s (act t p)
  cont : Continuous fun z : ℂ × CS χ => act z.1 z.2
  quarter : ∀ (t : ZMod (χ.order + 2)) (p : CS χ), Wt χ w b t p.1 ∈ HH2 → ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
    Wt χ w b t (act ((θ : ℂ) * Complex.I) p).1 = Complex.exp ((θ : ℂ) * Complex.I) • Wt χ w b t p.1
  half : ∀ (t : ZMod (χ.order + 2)) (p : CS χ), Wt χ w b t (act ((Real.pi : ℂ) * Complex.I) p).1 = Wt χ w b (t + 2) p.1
  real : ∀ (t : ZMod (χ.order + 2)) (p : CS χ) (ρ : ℝ), Wt χ w b t (act (ρ : ℂ) p).1 = Complex.exp (ρ : ℂ) • Wt χ w b t p.1

theorem rules {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) : Rules χ w b act := by
  obtain ⟨T, J, hT, -, -, -, -, -, -, -, -, -, act0, h0, h1, -, h3, -, h5, -⟩ := unitProof_CLHALF B W M cs r.irr χ
  obtain rfl := h1 act hF
  refine ⟨hF.zero, hF.add, hF.cont, fun t p hp θ hθ => ?_, fun t p => ?_, fun t p ρ => ?_⟩
  · have h6 := h3 p (cl χ w b t) (lists_cl r t) (fun i => by
      rcases r.all i with rfl | rfl
      · exact hp.1
      · exact hp.2) θ hθ
    exact Prod.ext (congrFun h6 w) (congrFun h6 b)
  · rw [h5 p]
    exact Wt_shift r t _ _ _ _ (funext fun y => hT _ y) (funext fun y => hT _ y)
  · have hS : ∀ s : ℝ, (sc cs χ s p.1.1, sc cs χ s p.1.2) ∈ CS χ := fun s => by
      obtain ⟨α, hα⟩ := (CS_iff cs χ r.irr _).1 p.2
      exact (CS_iff cs χ r.irr _).2 ⟨α, Ut_sc cs χ s α p.1 hα⟩
    have hsc : ∀ φ : TT χ, Continuous fun s : ℝ => sc cs χ s φ := fun φ => Continuous.subtype_mk (continuous_pi fun y => (Real.continuous_exp).mul continuous_const) _
    have h7 := flow_curve (w := wH cs χ r.irr) (Ut_open cs χ) (trans_eq cs χ r.irr) (CS_iff cs χ r.irr) hF (lam := 1)
      (c := fun s : ℝ => (⟨(sc cs χ s p.1.1, sc cs χ s p.1.2), hS s⟩ : CS χ)) (Continuous.subtype_mk ((hsc _).prodMk (hsc _)) _) (fun s a _ => by
        have e : ∀ s : ℝ, wH cs χ r.irr a (sc cs χ s p.1.1, sc cs χ s p.1.2) = Complex.exp (s : ℂ) • wm χ a p.1 := fun s => wm_sc cs χ s a p.1
        simp only [e, one_smul]
        have h8 : HasDerivAt (fun s : ℝ => Complex.exp (s : ℂ)) (Complex.exp (s : ℂ)) s := by
          have := (Complex.hasDerivAt_exp (s : ℂ)).comp_ofReal; exact this
        exact h8.smul_const _) ρ
    have e0 : (⟨(sc cs χ 0 p.1.1, sc cs χ 0 p.1.2), hS 0⟩ : CS χ) = p := by
      refine Subtype.ext (Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_))) <;>
      · show Real.exp 0 * _ = _
        rw [Real.exp_zero, one_mul]
    rw [e0, one_mul] at h7
    rw [← h7]
    have e3 : ∀ (φ : TT χ), qt χ w b t (sc cs χ ρ φ).1 = Real.exp ρ • qt χ w b t φ.1 := fun φ => by
      have := q_sc cs χ χ (cl χ w b t) ρ φ
      exact Prod.ext (congrFun this w) (congrFun this b)
    unfold Wt
    dsimp only
    rw [e3, e3]
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast; ring

end Chart
end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF

section Quot
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem co_smC (l : ℂ) (e : VC cs) (i : B) : co cs (smC cs l e) i = l * co cs e i := by
  unfold co smC
  rw [LinearEquiv.symm_apply_apply]
  apply Complex.ext <;> simp

theorem co_ext {e e' : VC cs} (h : ∀ i, co cs e i = co cs e' i) : e = e' := by
  apply (toVC cs).symm.injective
  have h1 : ∀ i, ((toVC cs).symm e).1 i = ((toVC cs).symm e').1 i ∧ ((toVC cs).symm e).2 i = ((toVC cs).symm e').2 i := fun i => by
    have h2 := h i; unfold co at h2
    have h3 := congrArg Complex.re h2; have h4 := congrArg Complex.im h2
    simp at h3 h4; exact ⟨h3, h4⟩
  exact Prod.ext (Finsupp.ext fun i => (h1 i).1) (Finsupp.ext fun i => (h1 i).2)

theorem co_surj (u : B → ℂ) : ∃ e : VC cs, ∀ i, co cs e i = u i := by
  refine ⟨toVC cs (Finsupp.equivFunOnFinite.symm fun i => (u i).re, Finsupp.equivFunOnFinite.symm fun i => (u i).im), fun i => ?_⟩
  unfold co
  rw [LinearEquiv.symm_apply_apply]
  exact Complex.re_add_im (u i)

theorem Fi_disc (m : ℕ) (z : ℂ × ℂ) : (Fi m z).2 ^ 2 - (Fi m z).1 ^ m = ((z.1 ^ m - z.2 ^ m) / 2) ^ 2 := by
  unfold Fi; dsimp only; rw [mul_pow]; ring

theorem Fi_reg (m : ℕ) (z : ℂ × ℂ) : (Fi m z).2 ^ 2 = (Fi m z).1 ^ m ↔ z.1 ^ m = z.2 ^ m := by
  rw [← sub_eq_zero, Fi_disc, sq_eq_zero_iff, div_eq_zero_iff, sub_eq_zero]; simp

theorem Fi_surj {m : ℕ} (hm : m ≠ 0) (y : ℂ × ℂ) : ∃ z, Fi m z = y := by
  obtain ⟨q, p⟩ := y
  obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (p ^ 2 - q ^ m)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p + d) (Nat.pos_of_ne_zero hm)
  obtain ⟨a', ha'⟩ := IsAlgClosed.exists_pow_nat_eq (p - d) (Nat.pos_of_ne_zero hm)
  by_cases h : a = 0
  · have h1 : p + d = 0 := by rw [← ha, h, zero_pow hm]
    have h2 : q = 0 := by
      have : q ^ m = 0 := by linear_combination (p - d) * h1 - hd
      exact pow_eq_zero_iff hm |>.1 this
    refine ⟨(0, a'), ?_⟩
    unfold Fi; dsimp only
    rw [zero_pow hm, ha', zero_mul, h2]
    refine Prod.ext rfl ?_
    dsimp only; linear_combination (-1 / 2 : ℂ) * h1
  · refine ⟨(a, q / a), ?_⟩
    unfold Fi; dsimp only
    refine Prod.ext (by dsimp only; field_simp) ?_
    dsimp only
    have h1 : a ^ m ≠ 0 := pow_ne_zero _ h
    have h2 : (q / a) ^ m = p - d := by
      rw [div_pow, div_eq_iff h1, ha]; linear_combination -hd
    rw [h2, ha]; ring

/-- two points with the same invariants differ by a root of unity and possibly the exchange -/
theorem Fi_fibre {m : ℕ} (hm : m ≠ 0) {z z' : ℂ × ℂ} (h : Fi m z = Fi m z') :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ (z' = (ζ * z.1, ζ⁻¹ * z.2) ∨ z' = (ζ * z.2, ζ⁻¹ * z.1)) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨a', b'⟩ := z'
  have h1 : a * b = a' * b' := congrArg Prod.fst h
  have h2 : a ^ m + b ^ m = a' ^ m + b' ^ m := by have := congrArg Prod.snd h; unfold Fi at this; dsimp only at this; linear_combination 2 * this
  have h3 : a ^ m * b ^ m = a' ^ m * b' ^ m := by rw [← mul_pow, ← mul_pow, h1]
  have key : ∀ a b a' b' : ℂ, a * b = a' * b' → a ^ m = a' ^ m → b ^ m = b' ^ m → ∃ ζ : ℂ, ζ ^ m = 1 ∧ a' = ζ * a ∧ b' = ζ⁻¹ * b := by
    intro a b a' b' h1 h2 h3
    by_cases ha : a = 0
    · have ha' : a' = 0 := (pow_eq_zero_iff hm).1 (by rw [← h2, ha, zero_pow hm])
      by_cases hb : b = 0
      · have hb' : b' = 0 := (pow_eq_zero_iff hm).1 (by rw [← h3, hb, zero_pow hm])
        exact ⟨1, one_pow _, by rw [ha, ha', mul_zero], by rw [hb, hb', mul_zero]⟩
      · have hb' : b' ≠ 0 := fun h => hb ((pow_eq_zero_iff hm).1 (by rw [h3, h, zero_pow hm]))
        exact ⟨b / b', by rw [div_pow, h3, div_self (pow_ne_zero _ hb')], by rw [ha, ha', mul_zero], by field_simp⟩
    · have ha' : a' ≠ 0 := fun h => ha ((pow_eq_zero_iff hm).1 (by rw [h2, h, zero_pow hm]))
      refine ⟨a' / a, by rw [div_pow, h2, div_self (pow_ne_zero _ ha')], by field_simp, ?_⟩
      field_simp; linear_combination -h1
  have h4 : (a ^ m - a' ^ m) * (a ^ m - b' ^ m) = 0 := by linear_combination a ^ m * h2 - h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · have e1 : a ^ m = a' ^ m := sub_eq_zero.1 h5
    obtain ⟨ζ, h6, h7, h8⟩ := key a b a' b' h1 e1 (by linear_combination h2 - e1)
    exact ⟨ζ, h6, Or.inl (Prod.ext h7 h8)⟩
  · have e1 : a ^ m = b' ^ m := sub_eq_zero.1 h5
    obtain ⟨ζ, h6, h7, h8⟩ := key b a a' b' (by linear_combination h1) (by linear_combination h2 - e1) e1
    exact ⟨ζ, h6, Or.inr (Prod.ext h7 h8)⟩

theorem Fi_root {m : ℕ} {ζ : ℂ} (h : ζ ^ m = 1) (a b : ℂ) (hm : m ≠ 0) : Fi m (ζ * a, ζ⁻¹ * b) = Fi m (a, b) ∧ Fi m (ζ * b, ζ⁻¹ * a) = Fi m (a, b) := by
  have h0 : ζ ≠ 0 := fun e => by rw [e, zero_pow hm] at h; exact zero_ne_one h
  unfold Fi; dsimp only
  constructor
  · refine Prod.ext (by dsimp only; field_simp) ?_
    dsimp only; rw [mul_pow, mul_pow, inv_pow, h]; ring
  · refine Prod.ext (by dsimp only; field_simp) ?_
    dsimp only; rw [mul_pow, mul_pow, inv_pow, h]; ring

/-- where `z_+^m ≠ z_-^m` the invariant map is a local biholomorphism -/
theorem Fi_deriv {m : ℕ} (hm : m ≠ 0) {z : ℂ × ℂ} (hz : z.1 ^ m ≠ z.2 ^ m) : ∃ A : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasStrictFDerivAt (Fi m) (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h1 : HasStrictFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasStrictFDerivAt_snd
  have h3 := (h1.mul h2).prodMk (((h1.pow (n + 1)).add (h2.pow (n + 1))).const_mul (1 / 2 : ℂ))
  set D := ContinuousLinearMap.prod (z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)
    ((1 / 2 : ℂ) • (((n + 1 : ℕ) • z.1 ^ (n + 1 - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ + ((n + 1 : ℕ) • z.2 ^ (n + 1 - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ)) with hD
  have h4 : HasStrictFDerivAt (Fi (n + 1)) D z := by
    refine h3.congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
    · exact Filter.Eventually.of_forall fun y => by unfold Fi; refine Prod.ext rfl ?_; simp only [Pi.add_apply]; ring
    · rw [hD]
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have e1 : z.1 * v.2 + z.2 * v.1 = 0 := by
      have := congrArg Prod.fst hv; simpa [hD] using this
    have e2 : z.1 ^ n * v.1 + z.2 ^ n * v.2 = 0 := by
      have := congrArg Prod.snd hv
      simp [hD] at this
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h5 : ((n : ℂ) + 1) * (z.1 ^ n * v.1 + z.2 ^ n * v.2) = 0 := by linear_combination 2 * this
      exact (mul_eq_zero.1 h5).resolve_left hn
    have hd : z.1 ^ (n + 1) - z.2 ^ (n + 1) ≠ 0 := sub_ne_zero.2 hz
    have f1 : (z.1 ^ (n + 1) - z.2 ^ (n + 1)) * v.1 = 0 := by rw [pow_succ, pow_succ]; linear_combination z.1 * e2 - z.2 ^ n * e1
    have f2 : (z.1 ^ (n + 1) - z.2 ^ (n + 1)) * v.2 = 0 := by rw [pow_succ, pow_succ]; linear_combination z.1 ^ n * e1 - z.2 * e2
    exact Prod.ext ((mul_eq_zero.1 f1).resolve_left hd) ((mul_eq_zero.1 f2).resolve_left hd)
  refine ⟨(LinearEquiv.ofInjectiveEndo (D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) hinj).toContinuousLinearEquiv, ?_⟩
  convert h4 using 1
  exact ContinuousLinearMap.ext fun v => rfl

end Quot

section Group
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)
include r

local notation "h" => χ.order

theorem form_w (v : B →₀ ℝ) : 2 * CoxeterMatrix.geometricForm M (simpleRoot w) v = 2 * v w - cc h * v b := by
  rw [form_coord, show (Finset.univ : Finset B) = {w, b} by ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact r.all i, Finset.sum_pair r.ne,
    M.diagonal, order_eq r]
  unfold cc; simp; ring

theorem form_b (v : B →₀ ℝ) : 2 * CoxeterMatrix.geometricForm M (simpleRoot b) v = 2 * v b - cc h * v w := by
  rw [form_coord, show (Finset.univ : Finset B) = {w, b} by ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact r.all i, Finset.sum_pair r.ne,
    M.diagonal, order_eq r, M.symmetric b w]
  unfold cc; simp; ring

theorem co_w (e : VC cs) : co cs (cs.simple w • e) w = -co cs e w + cc h * co cs e b ∧ co cs (cs.simple w • e) b = co cs e b := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [smul_toVC]
  unfold co
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  unfold CLSTAB.act
  simp only [LinearMap.prodMap_apply, F16.Glue.geometricRepresentation_simple_apply, form_w r, Finsupp.sub_apply, Finsupp.smul_apply]
  constructor
  · simp [simpleRoot]; ring
  · simp [simpleRoot, Finsupp.single_apply, r.ne]

theorem co_b (e : VC cs) : co cs (cs.simple b • e) b = -co cs e b + cc h * co cs e w ∧ co cs (cs.simple b • e) w = co cs e w := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [smul_toVC]
  unfold co
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  unfold CLSTAB.act
  simp only [LinearMap.prodMap_apply, F16.Glue.geometricRepresentation_simple_apply, form_b r, Finsupp.sub_apply, Finsupp.smul_apply]
  constructor
  · simp [simpleRoot]; ring
  · simp [simpleRoot, Finsupp.single_apply, r.ne.symm]

theorem zz_w (e : VC cs) : zp cs w b h (cs.simple w • e) = zm cs w b h e ∧ zm cs w b h (cs.simple w • e) = zp cs w b h e := by
  have h0 := eta_ne h
  unfold zp zm
  rw [(co_w r e).1, (co_w r e).2, eta_cc]
  constructor <;> field_simp <;> ring

theorem zz_b (e : VC cs) : zp cs w b h (cs.simple b • e) = eta h ^ 2 * zm cs w b h e ∧ zm cs w b h (cs.simple b • e) = (eta h ^ 2)⁻¹ * zp cs w b h e := by
  have h0 := eta_ne h
  unfold zp zm
  rw [(co_b r e).1, (co_b r e).2, eta_cc]
  constructor <;> field_simp <;> ring

theorem h_ne : h ≠ 0 := by have := order_ge r; omega

/-- the group acts by the monomial matrices with `m`-th roots of unity -/
theorem zz_group (g : W) (e : VC cs) : QP cs w b h (g • e) = QP cs w b h e := by
  induction g using cs.simple_induction_left generalizing e with
  | one => rw [one_smul]
  | mul_simple_left g i ih =>
    rw [mul_smul]
    have h1 : ∀ e, QP cs w b h (cs.simple i • e) = QP cs w b h e := fun e => by
      unfold QP
      rcases r.all i with rfl | rfl
      · rw [(zz_w r e).1, (zz_w r e).2]
        have := (Fi_root (m := h) (one_pow _) (zp cs i b h e) (zm cs i b h e) (h_ne r)).2
        rwa [inv_one, one_mul, one_mul] at this
      · rw [(zz_b r e).1, (zz_b r e).2]
        exact (Fi_root (eta_prim (h_ne r)).pow_eq_one _ _ (h_ne r)).2
    rw [h1, ih]

theorem zz_rot (k : ℕ) (e : VC cs) : zp cs w b h ((cs.simple b * cs.simple w) ^ k • e) = (eta h ^ 2) ^ k * zp cs w b h e ∧
    zm cs w b h ((cs.simple b * cs.simple w) ^ k • e) = ((eta h ^ 2) ^ k)⁻¹ * zm cs w b h e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, mul_smul, (zz_b r _).1, (zz_b r _).2, (zz_w r _).1, (zz_w r _).2, ih.1, ih.2, pow_succ' (eta h ^ 2), mul_inv]
    constructor <;> ring

theorem zz_ext {e e' : VC cs} (h1 : zp cs w b h e = zp cs w b h e') (h2 : zm cs w b h e = zm cs w b h e') : e = e' := by
  have h3 := order_ge r
  have h0 := eta_ne h
  have h4 : eta h ^ 2 ≠ 1 := (eta_prim (h_ne r)).ne_one (by omega)
  unfold zp at h1; unfold zm at h2
  have hI := Complex.I_mul_I
  have e1 : co cs e w - eta h * co cs e b = co cs e' w - eta h * co cs e' b := mul_left_cancel₀ Complex.I_ne_zero h1
  have e2 : co cs e w - (eta h)⁻¹ * co cs e b = co cs e' w - (eta h)⁻¹ * co cs e' b := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h2
  have e3 : (eta h ^ 2 - 1) * (co cs e b - co cs e' b) = 0 := by
    field_simp at e2; linear_combination e2 - eta h * e1
  have e4 : co cs e b = co cs e' b := sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 h4))
  refine co_ext fun i => ?_
  rcases r.all i with rfl | rfl
  · rw [e4] at e1; exact sub_left_inj.1 e1
  · exact e4

theorem zz_surj (z : ℂ × ℂ) : ∃ e : VC cs, (zp cs w b h e, zm cs w b h e) = z := by
  have h3 := order_ge r
  have h0 := eta_ne h
  have h4 : eta h ^ 2 - 1 ≠ 0 := sub_ne_zero.2 ((eta_prim (h_ne r)).ne_one (by omega))
  obtain ⟨e, he⟩ := co_surj (cs := cs) fun i => if i = w then -Complex.I * z.1 + eta h * (Complex.I * (z.1 + z.2) * eta h / (eta h ^ 2 - 1)) else Complex.I * (z.1 + z.2) * eta h / (eta h ^ 2 - 1)
  refine ⟨e, ?_⟩
  unfold zp zm
  rw [he, he, if_pos rfl, if_neg r.ne.symm]
  have hI := Complex.I_sq
  refine Prod.ext ?_ ?_
  · dsimp only; linear_combination -z.1 * hI
  · dsimp only; field_simp; linear_combination (-(eta h ^ 2 - 1) * z.2) * hI

/-- the fibres of the invariant map are the orbits of `W` -/
theorem QP_fibre (e e' : VC cs) : QP cs w b h e = QP cs w b h e' ↔ ∃ g : W, g • e = e' := by
  constructor
  · intro h1
    have : NeZero h := ⟨h_ne r⟩
    obtain ⟨ζ, h2, h3⟩ := Fi_fibre (h_ne r) h1
    obtain ⟨k, -, rfl⟩ := (eta_prim (h_ne r)).eq_pow_of_pow_eq_one h2
    rcases h3 with h3 | h3
    · refine ⟨(cs.simple b * cs.simple w) ^ k, zz_ext r ?_ ?_⟩
      · rw [(zz_rot r k e).1]; exact (congrArg Prod.fst h3).symm
      · rw [(zz_rot r k e).2]; exact (congrArg Prod.snd h3).symm
    · refine ⟨(cs.simple b * cs.simple w) ^ k * cs.simple w, zz_ext r ?_ ?_⟩
      · rw [mul_smul, (zz_rot r k _).1, (zz_w r e).1]; exact (congrArg Prod.fst h3).symm
      · rw [mul_smul, (zz_rot r k _).2, (zz_w r e).2]; exact (congrArg Prod.snd h3).symm
  · rintro ⟨g, rfl⟩; exact (zz_group r g e).symm

theorem refl_rot (k : ℕ) : cs.IsReflection ((cs.simple b * cs.simple w) ^ k * cs.simple w) := by
  have hw := cs.simple_mul_simple_self w
  have hb := cs.simple_mul_simple_self b
  set ρ := cs.simple b * cs.simple w with hρ
  have e0 : ρ⁻¹ = cs.simple w * cs.simple b := by rw [hρ, mul_inv_rev, cs.inv_simple, cs.inv_simple]
  have c1 : SemiconjBy (cs.simple w) ρ ρ⁻¹ := by unfold SemiconjBy; rw [e0, hρ, mul_assoc]
  have c2 : SemiconjBy (cs.simple b) ρ ρ⁻¹ := by
    unfold SemiconjBy; rw [e0, hρ, ← mul_assoc, hb, one_mul, mul_assoc, hb, mul_one]
  have key : ∀ s, SemiconjBy s ρ ρ⁻¹ → ∀ j : ℕ, ρ ^ j * s * (ρ ^ j)⁻¹ = ρ ^ (2 * j) * s := fun s hs j => by
    have h1 := (hs.inv_right.pow_right j).eq
    rw [inv_inv, inv_pow] at h1
    rw [mul_assoc, h1, ← mul_assoc, ← pow_add, two_mul]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact ⟨ρ ^ j, w, (key _ c1 j).symm⟩
  · refine ⟨ρ ^ j, b, ?_⟩
    rw [key _ c2 j, pow_succ, mul_assoc]
    congr 1
    rw [hρ, mul_assoc, hw, mul_one]

/-- the regular points are the points off the curve `p² = q^m` -/
theorem QP_reg (e : VC cs) : e ∈ Reg cs ↔ (QP cs w b h e).2 ^ 2 ≠ (QP cs w b h e).1 ^ h := by
  unfold Reg
  rw [Set.mem_setOf_eq]
  constructor
  · intro h1 h2
    have h3 := (Fi_reg _ _).1 h2
    dsimp only at h3
    by_cases h4 : zm cs w b h e = 0
    · have h5 : zp cs w b h e = 0 := (pow_eq_zero_iff (h_ne r)).1 (by rw [h3, h4, zero_pow (h_ne r)])
      refine h1 (cs.simple w) (cs.isReflection_simple w) (zz_ext r ?_ ?_)
      · rw [(zz_w r e).1, h4, h5]
      · rw [(zz_w r e).2, h4, h5]
    · have : NeZero h := ⟨h_ne r⟩
      obtain ⟨k, -, hk⟩ := (eta_prim (h_ne r)).eq_pow_of_pow_eq_one (ξ := zp cs w b h e / zm cs w b h e) (by rw [div_pow, h3, div_self (pow_ne_zero _ h4)])
      have h5 : zp cs w b h e = (eta h ^ 2) ^ k * zm cs w b h e := by rw [hk, div_mul_cancel₀ _ h4]
      have h6 : (eta h ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (eta_ne h))
      refine h1 _ (refl_rot r k) (zz_ext r ?_ ?_)
      · rw [mul_smul, (zz_rot r k _).1, (zz_w r e).1, ← h5]
      · rw [mul_smul, (zz_rot r k _).2, (zz_w r e).2, h5, inv_mul_cancel_left₀ h6]
  · rintro h1 t ⟨g, i, rfl⟩ h2
    apply h1
    rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h2
    have h3 : QP cs w b h e = QP cs w b h (g⁻¹ • e) := (zz_group r _ e).symm
    rw [h3]
    refine (Fi_reg _ _).2 ?_
    dsimp only
    rcases r.all i with rfl | rfl
    · have := (zz_w r (g⁻¹ • e)).1; rw [h2] at this; rw [this]
    · have := (zz_b r (g⁻¹ • e)).1; rw [h2] at this; rw [this, mul_pow, (eta_prim (h_ne r)).pow_eq_one, one_mul]

theorem QP_surj (y : ℂ × ℂ) : ∃ e : VC cs, QP cs w b h e = y := by
  obtain ⟨z, rfl⟩ := Fi_surj (h_ne r) y
  obtain ⟨e, he⟩ := zz_surj r z
  exact ⟨e, by unfold QP; rw [he]⟩

omit r in
theorem QP_smul (l : ℂ) (m : ℕ) (e : VC cs) : QP cs w b m (smC cs l e) = (l ^ 2 * (QP cs w b m e).1, l ^ m * (QP cs w b m e).2) := by
  unfold QP Fi zp zm
  rw [co_smC, co_smC]
  refine Prod.ext ?_ ?_
  · dsimp only; ring
  · dsimp only
    rw [show Complex.I * (l * co cs e w - eta m * (l * co cs e b)) = l * (Complex.I * (co cs e w - eta m * co cs e b)) by ring,
      show -Complex.I * (l * co cs e w - (eta m)⁻¹ * (l * co cs e b)) = l * (-Complex.I * (co cs e w - (eta m)⁻¹ * co cs e b)) by ring, mul_pow l, mul_pow l]
    ring

end Group
end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)
open Topology Filter

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

theorem act_pi (q : ℤ) (t : ZMod (m + 2)) (p : S) : W t (act (((q * Real.pi : ℝ) : ℂ) * Complex.I) p) = W (t + ((2 * q : ℤ) : ZMod (m + 2))) p := by
  induction q generalizing t with
  | zero => simp [H.zero]
  | succ n ih =>
    rw [show ((((n : ℤ) + 1 : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I + (((n : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring, H.add, H.half, ih]
    congr 1; push_cast; ring
  | pred n ih =>
    have h1 := H.half (t - 2) (act ((((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi : ℝ) * Complex.I) p)
    rw [← H.add, sub_add_cancel, show (Real.pi : ℂ) * Complex.I + ((((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = (((-(n : ℤ) : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring, ih] at h1
    rw [← h1]
    congr 1; push_cast; ring

theorem fix_pi {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) (q : ℤ) : act (((q * Real.pi : ℝ) : ℂ) * Complex.I) p = p ↔ ((2 * q : ℤ) : ZMod (m + 2)) = 0 := by
  constructor
  · intro h
    have h1 := act_pi H q t p
    rw [h] at h1
    have h2 := H.uniq _ _ _ hp (by rw [← h1]; exact hp)
    exact (add_eq_left (a := t)).1 h2.symm
  · intro h
    refine H.inj t _ _ ?_
    rw [act_pi H, h, add_zero]

omit H in
theorem HH2_real {ρ : ℝ} {u : ℂ × ℂ} (h : u ∈ HH2) : Complex.exp (ρ : ℂ) • u ∈ HH2 := by
  have h0 := Real.exp_pos ρ
  have key : ∀ z ∈ Hhalf, Complex.exp (ρ : ℂ) * z ∈ Hhalf := fun z hz => by
    rw [mem_H] at hz ⊢
    rw [← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases hz with h | ⟨h, h'⟩
    · exact Or.inl (mul_pos h0 h)
    · exact Or.inr ⟨by rw [h, mul_zero], mul_pos h0 h'⟩
  exact ⟨key _ h.1, key _ h.2⟩

omit H in
theorem HH2_ne {u : ℂ × ℂ} (h : u ∈ HH2) : u.1 ≠ 0 ∧ u.2 ≠ 0 := ⟨h.1.1, h.2.1⟩

/-- a time that fixes a point: one step count `k` with `e^s M^k w = w` and `k d = 0` -/
theorem fix_step {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) {ρ θ : ℝ} {p' : S} (h : act (ρ : ℂ) (act ((θ : ℂ) * Complex.I) p) = p') {t' : ZMod (m + 2)} (hp' : W t' p' ∈ HH2) :
    ∃ k : ℤ, t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2)) = t' ∧ Complex.exp (ρ : ℂ) • Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) = W t' p' := by
  obtain ⟨k, h1, h2⟩ := orbit_all H t p hp θ
  have h3 := H.real (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((θ : ℂ) * Complex.I) p) ρ
  rw [h, h1] at h3
  have h4 := H.uniq _ _ _ (by rw [h3]; exact HH2_real h2) hp'
  exact ⟨k, h4, by rw [← h3, h4]⟩

omit H in
theorem neg_zpow_apply (k : ℤ) (u : ℂ × ℂ) : ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ^ k) u = u ∨ ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ^ k) u = -u := by
  induction k generalizing u with
  | zero => left; rfl
  | succ n ih =>
    rw [zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.neg_apply]
    rcases ih (-u) with h | h
    · right; exact h
    · left; rw [h, neg_neg]
  | pred n ih =>
    have e : ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))⁻¹) u = -u := rfl
    rw [zpow_sub_one, LinearEquiv.mul_apply, e]
    rcases ih (-u) with h | h
    · right; exact h
    · left; rw [h, neg_neg]

/-- a time that fixes a point is purely imaginary -/
theorem fix_re {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) {s : ℂ} (h : act s p = p) : s.re = 0 := by
  have e : act (s.re : ℂ) (act ((s.im : ℂ) * Complex.I) p) = p := by rw [← H.add, Complex.re_add_im, h]
  obtain ⟨k, -, h2⟩ := fix_step H hp e hp
  have h0 := Real.exp_pos s.re
  by_cases hJ : J (W t p) = 0
  · have hM : mS m (J (W t p)) = LinearEquiv.neg ℂ := by rw [hJ]; simp [mS]
    rw [hM] at h2
    have h3 := congrArg (fun u : ℂ × ℂ => ‖u.1‖) h2
    have h4 : ‖((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ^ k) (W t p) |>.1‖ = ‖(W t p).1‖ := by
      rcases neg_zpow_apply k (W t p) with h | h <;> rw [h]
      rw [Prod.fst_neg, norm_neg]
    simp only [Prod.smul_fst, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, h4] at h3
    have h5 : ‖(W t p).1‖ ≠ 0 := norm_ne_zero_iff.2 (HH2_ne hp).1
    have h6 := mul_right_cancel₀ h5 (h3.trans (one_mul _).symm)
    rw [Complex.norm_exp, Complex.ofReal_re, Real.exp_eq_one_iff] at h6
    exact h6
  · have h3 := congrArg J h2
    rw [J_real, J_smul, J_zpow] at h3
    have h4 : Real.exp s.re ^ 2 = 1 := mul_right_cancel₀ hJ (h3.trans (one_mul _).symm)
    have h5 : Real.exp s.re = 1 := (pow_eq_one_iff_of_nonneg h0.le two_ne_zero).1 h4
    exact Real.exp_eq_one_iff _ |>.1 h5

/-! ### the eigenforms -/

omit H in
theorem K_form {κ c : ℂ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) (k : ℤ) (u : ℂ × ℂ) : κ * ((Keq c ^ k) u).1 + ((Keq c ^ k) u).2 = κ ^ k * (κ * u.1 + u.2) := by
  have h1 : ∀ u : ℂ × ℂ, κ * (Keq c u).1 + (Keq c u).2 = κ * (κ * u.1 + u.2) := fun u => by
    rw [Keq_apply, hc]; dsimp only; field_simp; ring
  induction k generalizing u with
  | zero => rw [zpow_zero, zpow_zero, le_one, one_mul]
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply, ih, h1, zpow_add_one₀ hκ]; ring
  | pred n ih =>
    have h2 := h1 ((Keq c)⁻¹ u)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, le_one] at h2
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih, h2, zpow_sub_one₀ hκ]; field_simp

omit H in
theorem S_form {κ : ℂ} (hκ : κ * κ = -1) (k : ℤ) (u : ℂ × ℂ) : ((Seq ^ k) u).1 + κ * ((Seq ^ k) u).2 = κ ^ k * (u.1 + κ * u.2) := by
  have h0 : κ ≠ 0 := fun h => by rw [h, mul_zero] at hκ; norm_num at hκ
  have h1 : ∀ u : ℂ × ℂ, (Seq u).1 + κ * (Seq u).2 = κ * (u.1 + κ * u.2) := fun u => by
    rw [Seq_apply]; dsimp only; linear_combination -u.2 * hκ
  induction k generalizing u with
  | zero => rw [zpow_zero, zpow_zero, le_one, one_mul]
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply, ih, h1, zpow_add_one₀ h0]; ring
  | pred n ih =>
    have h2 := h1 (Seq⁻¹ u)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, le_one] at h2
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih, h2, zpow_sub_one₀ h0]; field_simp

omit H in
theorem sq_exp {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < Real.pi) (h : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) = 1) : φ = 0 := by
  rw [← Complex.exp_add, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (φ : ℂ) = ((n * Real.pi : ℝ) : ℂ) := by
    have : (2 * Complex.I) * (φ : ℂ) = (2 * Complex.I) * ((n * Real.pi : ℝ) : ℂ) := by push_cast; linear_combination hn
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) this
  have h3 : φ = n * Real.pi := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have h4 : (0 : ℝ) ≤ n := by by_contra hc; push Not at hc; nlinarith
  have h5 : (n : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
  have h6 : n = 0 := by
    have a1 : (0 : ℤ) ≤ n := by exact_mod_cast h4
    have a2 : n < 1 := by exact_mod_cast h5
    omega
  rw [h3, h6]; simp

omit H in
theorem J_ratio (a κ : ℂ) : J (a, κ * a) = Complex.normSq a * κ.im := by
  unfold J; simp only [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]; ring

omit H in
theorem eta_im {m : ℕ} (hm : 3 ≤ m) : 0 < (eta m).im := by
  unfold eta
  rw [Complex.exp_ofReal_mul_I_im]
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))

omit H in
theorem eta_inv_im {m : ℕ} (hm : 3 ≤ m) : ((eta m)⁻¹).im < 0 := by
  rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.2 (eta_im hm)) (Complex.normSq_pos.2 (eta_ne m))

/-- the stabilizer in `ℂ` is `iπ (L/N) ℤ`, `L = m + 2`, `N = gcd(2, m)` -/
theorem stab_gen {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) (h1 : (W t p).2 ≠ -eta m * (W t p).1) (h2 : (W t p).2 ≠ Complex.I * (W t p).1) (s : ℂ) :
    act s p = p ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / (Nat.gcd 2 m : ℝ) * n : ℝ) : ℂ) * Complex.I := by
  have hm := H.hm
  have hpi := Real.pi_pos
  have hN : Nat.gcd 2 m = 1 ∧ m % 2 = 1 ∨ Nat.gcd 2 m = 2 ∧ m % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · right; exact ⟨Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h), h⟩
    · left; refine ⟨?_, h⟩; exact (Nat.coprime_two_left).2 (Nat.odd_iff.2 h)
  have cast0 : ∀ q : ℤ, ((2 * q : ℤ) : ZMod (m + 2)) = 0 ↔ ((m : ℤ) + 2) ∣ 2 * q := fun q => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  constructor
  · intro h
    have hre := fix_re H hp h
    set θ := s.im with hθ
    have hs : s = (θ : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre, hθ]
    set q : ℤ := ⌊θ / Real.pi⌋ with hq
    set φ : ℝ := θ - q * Real.pi with hφ
    have b0 : 0 ≤ φ := by have := (le_div_iff₀ hpi).1 (Int.floor_le (θ / Real.pi)); linarith
    have b1 : φ < Real.pi := by have := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (θ / Real.pi)); linarith
    set p' := act (((q * Real.pi : ℝ) : ℂ) * Complex.I) p with hp'
    have e1 : W (t - ((2 * q : ℤ) : ZMod (m + 2))) p' = W t p := by rw [hp', act_pi H, sub_add_cancel]
    have e2 : act ((0 : ℝ) : ℂ) (act ((φ : ℂ) * Complex.I) p') = p := by
      rw [Complex.ofReal_zero, H.zero, hp', ← H.add, hφ]
      rw [hs] at h
      convert h using 2; push_cast; ring
    obtain ⟨k, h3, h4⟩ := fix_step H (by rw [e1]; exact hp) e2 hp
    rw [e1, Complex.ofReal_zero, Complex.exp_zero, one_smul] at h4
    obtain ⟨a1, a2⟩ := HH2_ne hp
    have key : φ = 0 := by
      refine sq_exp b0 b1 ?_
      set E := Complex.exp ((φ : ℂ) * Complex.I) with hE
      set u := W t p with hu
      have g1 := congrArg Prod.fst h4
      have g2 := congrArg Prod.snd h4
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at g1 g2
      rcases lt_trichotomy (J u) 0 with hJ | hJ | hJ
      · have hM : mS m (J u) = Keq (cc m) := by unfold mS; rw [if_pos hJ]
        rw [hM] at g1 g2
        have h0 := eta_ne m
        have f1 := K_form h0 (eta_cc m) k u
        have f2 := K_form (inv_ne_zero h0) (c := (cc m : ℂ)) (by rw [eta_cc, inv_inv, add_comm]) k u
        have n1 : eta m * u.1 + u.2 ≠ 0 := fun h => h1 (by linear_combination h)
        have n2 : (eta m)⁻¹ * u.1 + u.2 ≠ 0 := fun h => by
          have : J u = Complex.normSq u.1 * (-(eta m)⁻¹).im := by
            rw [← J_ratio]; exact congrArg J (Prod.ext rfl (by linear_combination h))
          rw [Complex.neg_im] at this
          have h5 := Complex.normSq_pos.2 a1
          have h6 := eta_inv_im hm
          nlinarith
        have c1 : E * eta m ^ k = 1 := mul_right_cancel₀ n1 (by linear_combination -E * f1 + eta m * g1 + g2)
        have c2 : E * (eta m)⁻¹ ^ k = 1 := mul_right_cancel₀ n2 (by linear_combination -E * f2 + (eta m)⁻¹ * g1 + g2)
        have c3 : eta m ^ k * (eta m)⁻¹ ^ k = 1 := by rw [← mul_zpow, mul_inv_cancel₀ h0, one_zpow]
        linear_combination (E * (eta m)⁻¹ ^ k) * c1 + c2 - E * E * c3
      · have hM : mS m (J u) = LinearEquiv.neg ℂ := by rw [hJ]; simp [mS]
        rw [hM] at g1
        rcases neg_zpow_apply k u with h | h
        · rw [h] at g1
          have : E = 1 := mul_right_cancel₀ a1 (g1.trans (one_mul _).symm)
          rw [this, one_mul]
        · rw [h] at g1
          have : E = -1 := mul_right_cancel₀ a1 (by rw [Prod.fst_neg] at g1; linear_combination -g1)
          rw [this]; norm_num
      · have hM : mS m (J u) = Seq := by unfold mS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
        rw [hM] at g1 g2
        have f1 := S_form Complex.I_mul_I k u
        have f2 := S_form (κ := -Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I]) k u
        have n1 : u.1 + Complex.I * u.2 ≠ 0 := fun h => h2 (by linear_combination -Complex.I * h + u.2 * Complex.I_mul_I)
        have n2 : u.1 + -Complex.I * u.2 ≠ 0 := fun h => by
          have : J u = Complex.normSq u.1 * (-Complex.I).im := by
            rw [← J_ratio]; exact congrArg J (Prod.ext rfl (by linear_combination Complex.I * h + u.2 * Complex.I_mul_I))
          rw [Complex.neg_im, Complex.I_im] at this
          have h5 := Complex.normSq_pos.2 a1
          linarith
        have c1 : E * Complex.I ^ k = 1 := mul_right_cancel₀ n1 (by linear_combination -E * f1 + g1 + Complex.I * g2)
        have c2 : E * (-Complex.I) ^ k = 1 := mul_right_cancel₀ n2 (by linear_combination -E * f2 + g1 - Complex.I * g2)
        have c3 : Complex.I ^ k * (-Complex.I) ^ k = 1 := by rw [← mul_zpow, mul_neg, Complex.I_mul_I, neg_neg, one_zpow]
        linear_combination (E * (-Complex.I) ^ k) * c1 + c2 - E * E * c3
    have h5 : act (((q * Real.pi : ℝ) : ℂ) * Complex.I) p = p := by
      rw [key, Complex.ofReal_zero, zero_mul, H.zero, H.zero] at e2; exact e2
    obtain ⟨n, hn⟩ := (cast0 q).1 ((fix_pi H hp q).1 h5)
    have hθq : θ = q * Real.pi := by linarith
    have hnR : (2 : ℝ) * q = ((m : ℝ) + 2) * n := by exact_mod_cast hn
    rcases hN with ⟨e, h6⟩ | ⟨e, h6⟩
    · obtain ⟨n', hn'⟩ : ∃ n', n = 2 * n' := by
        have h7 : (2 : ℤ) ∣ ((m : ℤ) + 2) * n := ⟨q, hn.symm⟩
        have h8 : IsCoprime (2 : ℤ) ((m : ℤ) + 2) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have : ((m : ℤ) + 2) % 2 = 1 := by omega
          exact Int.isCoprime_iff_gcd_eq_one.1 ((Int.isCoprime_iff_gcd_eq_one).2 (by rw [Int.gcd_comm]; exact Int.odd_iff.2 this |> fun h => Int.isCoprime_iff_gcd_eq_one.1 (Int.isCoprime_two_right.2 h)))
        exact h8.dvd_of_dvd_mul_left h7
      refine ⟨n', ?_⟩
      rw [hs, e, hθq]
      congr 2
      rw [hn'] at hnR; push_cast at hnR ⊢
      have : (q : ℝ) = ((m : ℝ) + 2) * n' := by linarith
      rw [this]; ring
    · refine ⟨n, ?_⟩
      rw [hs, e, hθq]
      congr 2
      push_cast
      have : (q : ℝ) = ((m : ℝ) + 2) * n / 2 := by linarith
      rw [this]; ring
  · rintro ⟨n, rfl⟩
    rcases hN with ⟨e, h6⟩ | ⟨e, h6⟩
    · have h7 := (fix_pi H hp (((m : ℤ) + 2) * n)).2 ((cast0 _).2 ⟨2 * n, by ring⟩)
      rw [e]; convert h7 using 3; push_cast; ring
    · obtain ⟨m', hm'⟩ : ∃ m' : ℤ, (m : ℤ) = 2 * m' := ⟨(m / 2 : ℕ), by omega⟩
      have h7 := (fix_pi H hp ((m' + 1) * n)).2 ((cast0 _).2 ⟨n, by rw [hm']; ring⟩)
      have hR : (m : ℝ) = 2 * m' := by exact_mod_cast hm'
      have hRC : (m : ℂ) = 2 * m' := by exact_mod_cast hR
      rw [e]; convert h7 using 3; push_cast; rw [hRC]; ring

/-- a point that comes back to its coordinates after the time `iπ/n₀`, one step of the label further -/
theorem stab_spec {n₀ : ℕ} (hn₀ : 0 < n₀) {d : ℤ} (hd : d = 1 ∨ d = -1) {u : ℂ × ℂ} (hu : u ∈ HH2) (hdu : dS (J u) = d)
    (hstep : ∀ t p, W t p = u → W (t + (d : ZMod (m + 2))) (act (((Real.pi / n₀ : ℝ) : ℂ) * Complex.I) p) = u)
    (hM : mS m (J u) u = Complex.exp (((-(Real.pi / n₀) : ℝ) : ℂ) * Complex.I) • u) {t : ZMod (m + 2)} {p : S} (hp : W t p = u) (s : ℂ) :
    act s p = p ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / n₀ * n : ℝ) : ℂ) * Complex.I := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hP : 0 < Real.pi / n₀ := div_pos hpi hn
  have steps : ∀ (j : ℤ) t p, W t p = u → W (t + ((j * d : ℤ) : ZMod (m + 2))) (act (((j * (Real.pi / n₀) : ℝ) : ℂ) * Complex.I) p) = u := fun j => by
    induction j with
    | zero => intro t p h; simp [H.zero, h]
    | succ j ih =>
      intro t p h
      have h1 := hstep _ _ (ih t p h)
      rw [← H.add] at h1
      convert h1 using 2
      · push_cast; ring
      · congr 1; push_cast; ring
    | pred j ih =>
      intro t p h
      obtain ⟨p', hp'⟩ := H.surj (t - (d : ZMod (m + 2))) u hu
      have h1 := hstep _ _ hp'
      rw [sub_add_cancel] at h1
      have h2 : act (((Real.pi / n₀ : ℝ) : ℂ) * Complex.I) p' = p := H.inj t _ _ (h1.trans h.symm)
      have h3 := ih _ _ hp'
      rw [← act_back H h2] at h3
      rw [← H.add] at h3
      convert h3 using 2
      · push_cast; ring
      · congr 1; push_cast; ring
  have hMk : ∀ k : ℤ, (mS m (J u) ^ k) u = Complex.exp (((-(k * (Real.pi / n₀)) : ℝ) : ℂ) * Complex.I) • u := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [zpow_add_one, LinearEquiv.mul_apply, hM, map_smul, ih, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
    | pred k ih =>
      have e : (mS m (J u))⁻¹ u = Complex.exp (((Real.pi / n₀ : ℝ) : ℂ) * Complex.I) • u := by
        apply (mS m (J u)).injective
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, le_one, map_smul, hM, smul_smul, ← Complex.exp_add]
        rw [show ((Real.pi / n₀ : ℝ) : ℂ) * Complex.I + ((-(Real.pi / n₀) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul]
      rw [zpow_sub_one, LinearEquiv.mul_apply, e, map_smul, ih, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have cast0 : ∀ j : ℤ, ((j * d : ℤ) : ZMod (m + 2)) = 0 ↔ ((m : ℤ) + 2) ∣ j := fun j => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rcases hd with rfl | rfl
    · rw [mul_one]
    · rw [mul_neg_one, dvd_neg]
  have hfix : ∀ j : ℤ, act (((j * (Real.pi / n₀) : ℝ) : ℂ) * Complex.I) p = p ↔ ((m : ℤ) + 2) ∣ j := fun j => by
    rw [← cast0]
    constructor
    · intro h
      have h1 := steps j t p hp
      rw [h] at h1
      exact (add_eq_left (a := t)).1 (H.uniq _ _ _ (by rw [h1]; exact hu) (by rw [hp]; exact hu))
    · intro h
      have h1 := steps j t p hp
      rw [h, add_zero] at h1
      exact H.inj t _ _ (h1.trans hp.symm)
  constructor
  · intro h
    have hre := fix_re H (by rw [hp]; exact hu) h
    set θ := s.im with hθ
    have hs : s = (θ : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre, hθ]
    set j : ℤ := ⌊θ / (Real.pi / n₀)⌋ with hj
    set φ : ℝ := θ - j * (Real.pi / n₀) with hφ
    have b0 : 0 ≤ φ := by have := (le_div_iff₀ hP).1 (Int.floor_le (θ / (Real.pi / n₀))); rw [← hj] at this; linarith
    have b1 : φ < Real.pi / n₀ := by have := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (θ / (Real.pi / n₀))); rw [← hj] at this; linarith
    have e1 := steps j t p hp
    have e2 : act ((0 : ℝ) : ℂ) (act ((φ : ℂ) * Complex.I) (act (((j * (Real.pi / n₀) : ℝ) : ℂ) * Complex.I) p)) = p := by
      rw [Complex.ofReal_zero, H.zero, ← H.add, hφ]
      rw [hs] at h
      convert h using 2; push_cast; ring
    obtain ⟨k, -, h4⟩ := fix_step H (by rw [e1]; exact hu) e2 (by rw [hp]; exact hu)
    rw [e1, hp, Complex.ofReal_zero, Complex.exp_zero, one_smul, hMk, smul_smul, ← Complex.exp_add] at h4
    have h5 : Complex.exp ((φ : ℂ) * Complex.I + ((-(k * (Real.pi / n₀)) : ℝ) : ℂ) * Complex.I) = 1 := by
      have := congrArg Prod.fst h4
      simp only [Prod.smul_fst, smul_eq_mul] at this
      exact mul_right_cancel₀ (HH2_ne hu).1 (this.trans (one_mul _).symm)
    obtain ⟨n, h6⟩ := Complex.exp_eq_one_iff.1 h5
    have h7 : φ = ((k + 2 * n₀ * n : ℤ) : ℝ) * (Real.pi / n₀) := by
      have h8 : Complex.I * (φ : ℂ) = Complex.I * ((((k + 2 * n₀ * n : ℤ) : ℝ) * (Real.pi / n₀) : ℝ) : ℂ) := by
        have hnC : (n₀ : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
        push_cast at h6 ⊢
        field_simp at h6 ⊢
        linear_combination h6
      exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h8
    have h8 : k + 2 * n₀ * n = 0 := by
      have a1 : (-1 : ℝ) < ((k + 2 * n₀ * n : ℤ) : ℝ) := by by_contra hc; push Not at hc; nlinarith
      have a2 : ((k + 2 * n₀ * n : ℤ) : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
      have a3 : -1 < k + 2 * n₀ * n := by exact_mod_cast a1
      have a4 : k + 2 * n₀ * n < 1 := by exact_mod_cast a2
      omega
    rw [h8, Int.cast_zero, zero_mul] at h7
    have h9 : θ = j * (Real.pi / n₀) := by linarith
    rw [hs, h9] at h
    obtain ⟨n', hn'⟩ := (hfix j).1 h
    refine ⟨n', ?_⟩
    rw [hs, h9, hn']; congr 2; push_cast; ring
  · rintro ⟨n, rfl⟩
    have := (hfix (((m : ℤ) + 2) * n)).2 ⟨n, rfl⟩
    convert this using 3; push_cast; ring

end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)
open Topology Filter

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

/-! ### the two special ratios -/

omit H in
theorem pl_arg {ρ σ α β : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ β) (h1 : β < Real.pi) (h2 : α < Real.pi) (h3 : -Real.pi < α) (h : pl ρ α ∈ Hhalf) : 0 ≤ α := by
  rw [mem_H, pl_im, pl_re] at h
  by_contra hc
  push Not at hc
  have h4 := Real.sin_neg_of_neg_of_neg_pi_lt hc h3
  rcases h with h | ⟨h, -⟩ <;> nlinarith

omit H in
theorem eta_pl (m : ℕ) (ρ α : ℝ) : eta m * pl ρ α = pl ρ (α + Real.pi / m) := pl_rot _ _ _

omit H in
theorem I_pl (ρ α : ℝ) : Complex.I * pl ρ α = pl ρ (α + Real.pi / 2) := by
  rw [← pl_rot]; congr 1; push_cast; rw [Complex.exp_pi_div_two_mul_I]

omit H in
theorem spec_K {m : ℕ} (hm : 3 ≤ m) {u : ℂ × ℂ} (hu : u ∈ HH2) (h : u.2 = -eta m * u.1) :
    ∃ ρ α : ℝ, 0 < ρ ∧ α < Real.pi ∧ 0 ≤ α + Real.pi / m - Real.pi ∧ 0 < Real.pi / m ∧ Real.pi / m < Real.pi ∧ u = (pl ρ α, pl ρ (α + Real.pi / m - Real.pi)) := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : 0 < Real.pi / m := by positivity
  have h5 : Real.pi / m < Real.pi := div_lt_self hpi (by linarith)
  obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl hu.1
  have e2 : u.2 = pl ρ (α + Real.pi / m - Real.pi) := by
    have := pl_add_pi ρ (α + Real.pi / m - Real.pi)
    rw [sub_add_cancel] at this
    rw [h, e1, neg_mul, eta_pl, this, neg_neg]
  refine ⟨ρ, α, hρ, hα', ?_, h4, h5, Prod.ext e1 e2⟩
  have h6 := hu.2
  rw [e2] at h6
  exact pl_arg (σ := 1) (β := 0) hρ le_rfl hpi (by linarith) (by linarith) h6

omit H in
theorem spec_S {u : ℂ × ℂ} (hu : u ∈ HH2) (h : u.2 = Complex.I * u.1) :
    ∃ ρ α : ℝ, 0 < ρ ∧ 0 ≤ α ∧ α + Real.pi / 2 < Real.pi ∧ u = (pl ρ α, pl ρ (α + Real.pi / 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl hu.1
  have e2 : u.2 = pl ρ (α + Real.pi / 2) := by rw [h, e1, I_pl]
  refine ⟨ρ, α, hρ, hα, ?_, Prod.ext e1 e2⟩
  have h6 := hu.2
  have h7 : pl ρ (α + Real.pi / 2) = -pl ρ (α - Real.pi / 2) := by rw [← pl_add_pi]; congr 1; ring
  rw [e2, h7, mem_H, Complex.neg_im, Complex.neg_re, pl_im, pl_re] at h6
  by_contra hc
  push Not at hc
  rcases h6 with h6 | ⟨-, h6⟩
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α - Real.pi / 2) (by linarith)
    nlinarith
  · have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(Real.pi / 2) ≤ α - Real.pi / 2) (by linarith)
    nlinarith

omit H in
theorem K_eig (m : ℕ) (u : ℂ × ℂ) (h : u.2 = -eta m * u.1) : Keq (cc m) u = Complex.exp (((-(Real.pi / m) : ℝ) : ℂ) * Complex.I) • u := by
  have e : Complex.exp (((-(Real.pi / m) : ℝ) : ℂ) * Complex.I) = (eta m)⁻¹ := by unfold eta; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have h0 := eta_ne m
  rw [e, Keq_apply]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · rw [h, eta_cc]; ring
  · rw [h]; field_simp

omit H in
theorem S_eig (u : ℂ × ℂ) (h : u.2 = Complex.I * u.1) : Seq u = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) • u := by
  have e : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [e, Seq_apply]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · rw [h]; ring
  · rw [h]; linear_combination u.1 * Complex.I_mul_I

omit H in
theorem J_K {m : ℕ} (hm : 3 ≤ m) {u : ℂ × ℂ} (hu : u.1 ≠ 0) (h : u.2 = -eta m * u.1) : J u < 0 := by
  have : J u = Complex.normSq u.1 * (-eta m).im := by rw [← J_ratio]; exact congrArg J (Prod.ext rfl h)
  rw [this, Complex.neg_im]
  have h5 := Complex.normSq_pos.2 hu
  have h6 := eta_im hm
  nlinarith

omit H in
theorem J_I {u : ℂ × ℂ} (hu : u.1 ≠ 0) (h : u.2 = Complex.I * u.1) : 0 < J u := by
  have : J u = Complex.normSq u.1 * Complex.I.im := by rw [← J_ratio]; exact congrArg J (Prod.ext rfl h)
  rw [this, Complex.I_im, mul_one]
  exact Complex.normSq_pos.2 hu

/-- the point `[t; w]` of ratio `u_-` comes to `[t + 1; w]` after the time `iπ/m` -/
theorem step_K {u : ℂ × ℂ} (hu : u ∈ HH2) (h : u.2 = -eta m * u.1) {t : ZMod (m + 2)} {p : S} (hp : W t p = u) : W (t + 1) (act (((Real.pi / m : ℝ) : ℂ) * Complex.I) p) = u := by
  obtain ⟨ρ, α, hρ, h1, h2, h3, h4, e⟩ := spec_K H.hm hu h
  have h5 := cross_c H hρ hρ h2 (by linarith) h1 (hp.trans e)
  rw [hp, K_eig m u h, smul_smul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, e] at h5
  have h6 : W (t + 1) (act (((Real.pi - α : ℝ) : ℂ) * Complex.I) p) = (pl ρ (Real.pi - Real.pi / m), pl ρ 0) := by
    rw [h5]; refine Prod.ext ((pl_rot _ _ _).trans ?_) ((pl_rot _ _ _).trans ?_) <;> dsimp only <;> congr 1 <;> ring
  have h7 := rot2 H hρ hρ (by linarith) le_rfl (by linarith) (by linarith) h6 h2 (by linarith) (by linarith)
  rw [← H.add, ← add_mul, ← Complex.ofReal_add, show α + Real.pi / m - Real.pi + (Real.pi - α) = Real.pi / m by ring] at h7
  rw [h7, e]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> ring

/-- the point `[t; w]` of ratio `i` comes to `[t - 1; w]` after the time `iπ/2` -/
theorem step_S {u : ℂ × ℂ} (hu : u ∈ HH2) (h : u.2 = Complex.I * u.1) {t : ZMod (m + 2)} {p : S} (hp : W t p = u) : W (t - 1) (act (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) p) = u := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, α, hρ, h1, h2, e⟩ := spec_S hu h
  have h5 := cross_b H hρ hρ h1 (by linarith) h2 (hp.trans e)
  rw [hp, S_eig u h, smul_smul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, e] at h5
  have h6 : W (t - 1) (act (((Real.pi - (α + Real.pi / 2) : ℝ) : ℂ) * Complex.I) p) = (pl ρ 0, pl ρ (Real.pi / 2)) := by
    rw [h5]; refine Prod.ext ((pl_rot _ _ _).trans ?_) ((pl_rot _ _ _).trans ?_) <;> dsimp only <;> congr 1 <;> ring
  have h7 := rot2 H hρ hρ le_rfl (by linarith) (by linarith) (by linarith) h6 h1 (by linarith) (by linarith)
  rw [← H.add, ← add_mul, ← Complex.ofReal_add, show α + (Real.pi - (α + Real.pi / 2)) = Real.pi / 2 by ring] at h7
  rw [h7, e]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> ring

/-- the stabilizer is `iπ (L/m) ℤ` -/
theorem stab_K {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) (h : (W t p).2 = -eta m * (W t p).1) (s : ℂ) :
    act s p = p ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / m * n : ℝ) : ℂ) * Complex.I := by
  have hJ := J_K H.hm (HH2_ne hp).1 h
  refine stab_spec H (by have := H.hm; omega) (d := 1) (Or.inl rfl) hp (by unfold dS; rw [if_pos hJ]) (fun t' p' h' => ?_) (by unfold mS; rw [if_pos hJ]; exact K_eig m _ h) rfl s
  rw [Int.cast_one]; exact step_K H hp h h'

/-- the stabilizer is `iπ (L/2) ℤ` -/
theorem stab_S {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) (h : (W t p).2 = Complex.I * (W t p).1) (s : ℂ) :
    act s p = p ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / 2 * n : ℝ) : ℂ) * Complex.I := by
  have hJ := J_I (HH2_ne hp).1 h
  have := stab_spec H (n₀ := 2) (by norm_num) (d := -1) (Or.inr rfl) hp (by unfold dS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]) (fun t' p' h' => by
    rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
    have := step_S H hp h h'
    push_cast at this ⊢; exact this) (by unfold mS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]; have := S_eig _ h; push_cast at this ⊢; exact this) (t := t) rfl s
  push_cast at this ⊢; exact this

/-! ### the characters -/

omit H in
theorem K_ext {m : ℕ} (hm : 3 ≤ m) {u v : ℂ × ℂ} (h1 : eta m * u.1 + u.2 = eta m * v.1 + v.2) (h2 : (eta m)⁻¹ * u.1 + u.2 = (eta m)⁻¹ * v.1 + v.2) : u = v := by
  have h3 : eta m - (eta m)⁻¹ ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [Complex.sub_im, Complex.zero_im] at this
    have a := eta_im hm; have b := eta_inv_im hm; linarith
  have h4 : u.1 = v.1 := mul_left_cancel₀ h3 (by linear_combination h1 - h2)
  exact Prod.ext h4 (by rw [h4] at h1; exact add_left_cancel h1)

omit H in
theorem S_ext {u v : ℂ × ℂ} (h1 : u.1 + Complex.I * u.2 = v.1 + Complex.I * v.2) (h2 : u.1 + -Complex.I * u.2 = v.1 + -Complex.I * v.2) : u = v := by
  have h4 : u.1 = v.1 := mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by linear_combination h1 + h2)
  exact Prod.ext h4 (mul_left_cancel₀ Complex.I_ne_zero (by rw [h4] at h1; exact add_left_cancel h1))

omit H in
/-- a root of unity near `1` is `1` -/
theorem root_near {n : ℕ} (hn : n ≠ 0) {X : Type*} {l : Filter X} {f : X → ℂ} (hf : Tendsto f l (𝓝 1)) (h : ∀ᶠ x in l, f x ^ n = 1) : ∀ᶠ x in l, f x = 1 := by
  have h1 : Tendsto (fun x => ∑ i ∈ Finset.range n, f x ^ i) l (𝓝 (∑ i ∈ Finset.range n, (1 : ℂ) ^ i)) := tendsto_finsetSum _ fun i _ => hf.pow i
  have h2 : (∑ i ∈ Finset.range n, (1 : ℂ) ^ i) ≠ 0 := by simp [hn]
  filter_upwards [h1.eventually_ne h2, h] with x h3 h4
  have h5 := geom_sum_mul (f x) n
  rw [h4, sub_self] at h5
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h3)

theorem cont_W (t : ZMod (m + 2)) (s : ℂ) : Continuous fun p => W t (act s p) := (H.ind t).continuous.comp (H.cont.comp (continuous_const.prodMk continuous_id))

/-- the local form of a time that fixes a point -/
theorem char_gen {t : ZMod (m + 2)} {p₀ : S} (h1 : 0 < (W t p₀).1.im) (h2 : 0 < (W t p₀).2.im) {M : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)} {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hM : ∀ᶠ p in 𝓝 p₀, mS m (J (W t p)) = M ∧ dS (J (W t p)) = d) {θ : ℝ} (hfix : act ((θ : ℂ) * Complex.I) p₀ = p₀) {κ : ℂ} (hκ : κ ≠ 0) {n : ℕ} (hn : n ≠ 0) (hκn : κ ^ n = 1)
    (hE : Complex.exp ((θ : ℂ) * Complex.I) = κ ^ (m + 2)) {l1 l2 : ℂ × ℂ → ℂ} (hc : Continuous l2) (hs : ∀ (c : ℂ) u, l2 (c • u) = c * l2 u)
    (f1 : ∀ (k : ℤ) u, l1 ((M ^ k) u) = κ ^ k * l1 u) (f2 : ∀ (k : ℤ) u, l2 ((M ^ k) u) = (κ⁻¹) ^ k * l2 u) (hinj : ∀ u v, l1 u = l1 v → l2 u = l2 v → u = v) (h0 : l2 (W t p₀) ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, W t (act ((θ : ℂ) * Complex.I) p) = κ ^ (m + 2) • (M ^ (m + 2)) (W t p) := by
  have cW : Tendsto (W t) (𝓝 p₀) (𝓝 (W t p₀)) := (H.ind t).continuous.continuousAt
  have cA : Tendsto (fun p => W t (act ((θ : ℂ) * Complex.I) p)) (𝓝 p₀) (𝓝 (W t p₀)) := by
    have := (cont_W H t ((θ : ℂ) * Complex.I)).continuousAt (x := p₀)
    unfold ContinuousAt at this; dsimp only at this; rwa [hfix] at this
  have hint : {u : ℂ × ℂ | 0 < u.1.im ∧ 0 < u.2.im} ∈ 𝓝 (W t p₀) := by
    refine IsOpen.mem_nhds ?_ ⟨h1, h2⟩
    exact (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have hin : ∀ u : ℂ × ℂ, 0 < u.1.im ∧ 0 < u.2.im → u ∈ HH2 := fun u h => ⟨mem_H.2 (Or.inl h.1), mem_H.2 (Or.inl h.2)⟩
  have l2W : Tendsto (fun p => l2 (W t p)) (𝓝 p₀) (𝓝 (l2 (W t p₀))) := (hc.tendsto _).comp cW
  have l2A : Tendsto (fun p => l2 (W t (act ((θ : ℂ) * Complex.I) p))) (𝓝 p₀) (𝓝 (l2 (W t p₀))) := (hc.tendsto _).comp cA
  have hf := l2A.div l2W h0
  rw [div_self h0] at hf
  -- the exponent
  have key : ∀ᶠ p in 𝓝 p₀, l2 (W t p) ≠ 0 ∧ ∃ k : ℤ, W t (act ((θ : ℂ) * Complex.I) p) = κ ^ (m + 2) • (M ^ k) (W t p) := by
    filter_upwards [cW hint, cA hint, hM, l2W.eventually_ne h0] with p a1 a2 a3 a4
    refine ⟨a4, ?_⟩
    obtain ⟨k, b1, b2⟩ := orbit_all H t p (hin _ a1) θ
    rw [a3.1, hE] at b1 b2
    rw [a3.2] at b1
    have b3 := H.uniq _ _ _ (by rw [b1]; exact b2) (hin _ a2)
    exact ⟨k, by rw [← b1, b3]⟩
  have key2 : ∀ᶠ p in 𝓝 p₀, l2 (W t (act ((θ : ℂ) * Complex.I) p)) / l2 (W t p) = 1 := by
    refine root_near hn hf ?_
    filter_upwards [key] with p ⟨a1, k, a2⟩
    rw [a2, hs, f2, ← mul_assoc, mul_div_assoc, div_self a1, mul_one, mul_pow, ← pow_mul, mul_comm (m + 2), pow_mul, hκn, one_pow, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, inv_pow, hκn, inv_one, one_zpow]
  filter_upwards [key, key2] with p ⟨a1, k, a2⟩ a3
  rw [a2, hs, f2, ← mul_assoc, mul_div_assoc, div_self a1, mul_one] at a3
  rw [a2]
  congr 1
  have a4 : κ ^ k = κ ^ (m + 2) := by
    rw [inv_zpow] at a3
    exact (eq_of_mul_inv_eq_one a3).symm
  have a5 : ∀ u, (M ^ (m + 2)) u = (M ^ ((m + 2 : ℕ) : ℤ)) u := fun u => by rw [zpow_natCast]
  rw [a5]
  refine hinj _ _ ?_ ?_
  · rw [f1, f1, a4, zpow_natCast]
  · rw [f2, f2, inv_zpow, a4, inv_zpow, zpow_natCast]

omit H in
theorem J_cont : Continuous J := by unfold J; fun_prop

/-- the generator `iπL/m` of the stabilizer is, near the point, the linear map `(η K)^L` in the chart; it fixes the point and multiplies the
linear form `η w_t + w_(t+1)`, which vanishes at the point, by `e^(4πi/m)` -/
theorem char_K {t : ZMod (m + 2)} {p₀ : S} (h1 : 0 < (W t p₀).1.im) (h2 : 0 < (W t p₀).2.im) (h : (W t p₀).2 = -eta m * (W t p₀).1) :
    ∃ A : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ), (∀ᶠ p in 𝓝 p₀, W t (act (((Real.pi * ((m : ℝ) + 2) / m : ℝ) : ℂ) * Complex.I) p) = A (W t p)) ∧ A (W t p₀) = W t p₀ ∧
      ∀ v, eta m * (A v).1 + (A v).2 = Complex.exp (((4 * Real.pi / m : ℝ) : ℂ) * Complex.I) * (eta m * v.1 + v.2) := by
  have hm := H.hm
  have hm0 : (m : ℝ) ≠ 0 := by have : (3 : ℝ) ≤ m := by exact_mod_cast hm
                               linarith
  have hu : W t p₀ ∈ HH2 := ⟨mem_H.2 (Or.inl h1), mem_H.2 (Or.inl h2)⟩
  have hJ := J_K hm (HH2_ne hu).1 h
  have h0 := eta_ne m
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have hfix := (stab_K H hu h (((Real.pi * ((m : ℝ) + 2) / m : ℝ) : ℂ) * Complex.I)).2 ⟨1, by rw [Int.cast_one, mul_one]⟩
  have hE : Complex.exp (((Real.pi * ((m : ℝ) + 2) / m : ℝ) : ℂ) * Complex.I) = eta m ^ (m + 2) := by
    unfold eta; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hκn : eta m ^ (2 * m) = 1 := by
    unfold eta; rw [← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]; congr 1; push_cast; field_simp
  have key := char_gen H h1 h2 (M := Keq (cc m)) (d := 1) (Or.inl rfl) (by
      filter_upwards [((J_cont.comp (H.ind t).continuous).continuousAt (x := p₀)).eventually_lt continuousAt_const hJ] with p hp
      exact ⟨if_pos hp, if_pos hp⟩) hfix h0 (n := 2 * m) (by omega) hκn hE
    (l1 := fun u => eta m * u.1 + u.2) (l2 := fun u => (eta m)⁻¹ * u.1 + u.2) (by fun_prop) (fun c u => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun k u => K_form h0 (eta_cc m) k u) (fun k u => K_form (inv_ne_zero h0) (by rw [eta_cc, inv_inv, add_comm]) k u) (fun u v => K_ext hm) (fun h' => by
      have := J_ratio (W t p₀).1 (-(eta m)⁻¹)
      rw [show ((W t p₀).1, -(eta m)⁻¹ * (W t p₀).1) = W t p₀ from Prod.ext rfl (by linear_combination -h'), Complex.neg_im] at this
      have h5 := Complex.normSq_pos.2 (HH2_ne hu).1
      have h6 := eta_inv_im hm
      nlinarith)
  refine ⟨eta m ^ (m + 2) • ((Keq (cc m) ^ (m + 2) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)), key, ?_, fun v => ?_⟩
  · have := key.self_of_nhds
    rw [hfix] at this; exact this.symm
  · have h3 := K_form h0 (eta_cc m) ((m + 2 : ℕ) : ℤ) v
    rw [zpow_natCast, zpow_natCast] at h3
    have h4 : Complex.exp (((4 * Real.pi / m : ℝ) : ℂ) * Complex.I) = eta m ^ (m + 2) * eta m ^ (m + 2) := by
      rw [← pow_add, show m + 2 + (m + 2) = 2 * m + 4 by ring, pow_add, hκn, one_mul]
      unfold eta; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h4]
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination eta m ^ (m + 2) * h3

/-- the time `iπL/2` is, near the point, the linear map `(i Σ)^L` in the chart; it fixes the point and multiplies the
linear form `w_t + i w_(t+1)`, which vanishes at the point, by `(-1)^L = (-1)^m` -/
theorem char_S {t : ZMod (m + 2)} {p₀ : S} (h1 : 0 < (W t p₀).1.im) (h2 : 0 < (W t p₀).2.im) (h : (W t p₀).2 = Complex.I * (W t p₀).1) :
    ∃ A : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ), (∀ᶠ p in 𝓝 p₀, W t (act (((Real.pi * ((m : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I) p) = A (W t p)) ∧ A (W t p₀) = W t p₀ ∧
      ∀ v, (A v).1 + Complex.I * (A v).2 = (-1) ^ m * (v.1 + Complex.I * v.2) := by
  have hu : W t p₀ ∈ HH2 := ⟨mem_H.2 (Or.inl h1), mem_H.2 (Or.inl h2)⟩
  have hJ := J_I (HH2_ne hu).1 h
  have hfix := (stab_S H hu h (((Real.pi * ((m : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I)).2 ⟨1, by rw [Int.cast_one, mul_one]⟩
  have hE : Complex.exp (((Real.pi * ((m : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I) = Complex.I ^ (m + 2) := by
    conv_rhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have key := char_gen H h1 h2 (M := Seq) (d := -1) (Or.inr rfl) (by
      filter_upwards [continuousAt_const.eventually_lt ((J_cont.comp (H.ind t).continuous).continuousAt (x := p₀)) hJ] with p hp
      have hp' : 0 < J (W t p) := hp
      exact ⟨by unfold mS; rw [if_neg (not_lt.2 hp'.le), if_pos hp'], by unfold dS; rw [if_neg (not_lt.2 hp'.le), if_pos hp']⟩) hfix Complex.I_ne_zero (n := 4) (by norm_num) Complex.I_pow_four hE
    (l1 := fun u => u.1 + Complex.I * u.2) (l2 := fun u => u.1 + -Complex.I * u.2) (by fun_prop) (fun c u => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun k u => S_form Complex.I_mul_I k u) (fun k u => by rw [Complex.inv_I]; exact S_form (by rw [neg_mul_neg, Complex.I_mul_I]) k u) (fun u v => S_ext) (fun h' => by
      have h3 : 2 * (W t p₀).1 = 0 := by linear_combination h' + Complex.I * h + (W t p₀).1 * Complex.I_mul_I
      exact (HH2_ne hu).1 ((mul_eq_zero.1 h3).resolve_left two_ne_zero))
  refine ⟨Complex.I ^ (m + 2) • ((Seq ^ (m + 2) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)), key, ?_, fun v => ?_⟩
  · have := key.self_of_nhds
    rw [hfix] at this; exact this.symm
  · have h3 := S_form Complex.I_mul_I ((m + 2 : ℕ) : ℤ) v
    rw [zpow_natCast, zpow_natCast] at h3
    have h4 : ((-1 : ℂ)) ^ m = Complex.I ^ (m + 2) * Complex.I ^ (m + 2) := by
      rw [← mul_pow, Complex.I_mul_I, pow_add]; norm_num
    rw [h4]
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination Complex.I ^ (m + 2) * h3

/-- the points of the chart `t` with a given ratio -/
theorem pt_ratio (t : ZMod (m + 2)) (R : ℝ) (hR : 0 < R) : (∃ p, W t p = (1, (R : ℂ) * Complex.I) ∧ W t p ∈ HH2) ∧ ∃ p, W t p = (Complex.I, (R : ℂ)) ∧ W t p ∈ HH2 := by
  have h1 : ((1 : ℂ), (R : ℂ) * Complex.I) ∈ HH2 := ⟨mem_H.2 (Or.inr ⟨by simp, by simp⟩), mem_H.2 (Or.inl (by simpa using hR))⟩
  have h2 : ((Complex.I : ℂ), (R : ℂ)) ∈ HH2 := ⟨mem_H.2 (Or.inl (by simp)), mem_H.2 (Or.inr ⟨by simp, by simpa using hR⟩)⟩
  obtain ⟨p, hp⟩ := H.surj t _ h1
  obtain ⟨q, hq⟩ := H.surj t _ h2
  exact ⟨⟨p, hp, by rw [hp]; exact h1⟩, q, hq, by rw [hq]; exact h2⟩

end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)
open Topology Filter

/-! ### the powers of the matrices -/

theorem K_pow_mem {m : ℕ} (hm : 3 ≤ m) (j : ℤ) (u : ℂ × ℂ) : ((Real.sin (Real.pi / m) : ℝ) : ℂ) • (Keq (cc m) ^ j) u =
    (((Real.sin ((j + 1) * (Real.pi / m)) : ℝ) : ℂ) * u.1 + ((Real.sin (j * (Real.pi / m)) : ℝ) : ℂ) * u.2,
      -(((Real.sin (j * (Real.pi / m)) : ℝ) : ℂ) * u.1) - ((Real.sin ((j - 1) * (Real.pi / m)) : ℝ) : ℂ) * u.2) := by
  set x := Real.pi / m with hx
  have rec1 : ∀ y : ℝ, Real.sin (y + x) + Real.sin (y - x) = cc m * Real.sin y := fun y => by
    unfold cc; rw [← hx, Real.sin_add, Real.sin_sub]; ring
  have rc : ∀ y : ℝ, ((Real.sin (y + x) : ℝ) : ℂ) + ((Real.sin (y - x) : ℝ) : ℂ) = (cc m : ℂ) * ((Real.sin y : ℝ) : ℂ) := fun y => by exact_mod_cast rec1 y
  induction j generalizing u with
  | zero =>
    rw [zpow_zero, le_one]
    refine Prod.ext ?_ ?_ <;> simp
  | succ n ih =>
    have h1 := rc (((n : ℤ) : ℝ) * x)
    have h2 := rc ((((n : ℤ) : ℝ) + 1) * x)
    rw [zpow_add_one, LinearEquiv.mul_apply, ih, Keq_apply]
    rw [show ((n : ℤ) : ℝ) * x + x = (((n : ℤ) : ℝ) + 1) * x by ring, show ((n : ℤ) : ℝ) * x - x = (((n : ℤ) : ℝ) - 1) * x by ring] at h1
    rw [show (((n : ℤ) : ℝ) + 1) * x + x = (((n : ℤ) : ℝ) + 1 + 1) * x by ring, show (((n : ℤ) : ℝ) + 1) * x - x = ((n : ℤ) : ℝ) * x by ring] at h2
    rw [show ((((n : ℤ) + 1 : ℤ) : ℝ) - 1) * x = ((n : ℤ) : ℝ) * x by push_cast; ring, Int.cast_add, Int.cast_one]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination -u.1 * h2
    · linear_combination u.1 * h1
  | pred n ih =>
    have h1 := rc (((-(n : ℤ) : ℤ) : ℝ) * x)
    have h2 := rc ((((-(n : ℤ) : ℤ) : ℝ) - 1) * x)
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih, Keq_symm]
    rw [show ((-(n : ℤ) : ℤ) : ℝ) * x + x = (((-(n : ℤ) : ℤ) : ℝ) + 1) * x by ring, show ((-(n : ℤ) : ℤ) : ℝ) * x - x = (((-(n : ℤ) : ℤ) : ℝ) - 1) * x by ring] at h1
    rw [show (((-(n : ℤ) : ℤ) : ℝ) - 1) * x + x = ((-(n : ℤ) : ℤ) : ℝ) * x by ring, show (((-(n : ℤ) : ℤ) : ℝ) - 1) * x - x = (((-(n : ℤ) : ℤ) : ℝ) - 1 - 1) * x by ring] at h2
    rw [show (((-(n : ℤ) - 1 : ℤ) : ℝ) + 1) * x = ((-(n : ℤ) : ℤ) : ℝ) * x by push_cast; ring, show ((-(n : ℤ) - 1 : ℤ) : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) - 1 by push_cast; ring]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination -u.2 * h1
    · linear_combination u.2 * h2

theorem sin_step {m : ℕ} (hm : 3 ≤ m) (j : ℤ) : 0 ≤ Real.sin (j * (Real.pi / m)) * Real.sin ((j + 1) * (Real.pi / m)) ∧ (Real.sin (j * (Real.pi / m)) = 0 → Real.sin ((j + 1) * (Real.pi / m)) ≠ 0) := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < Real.pi / m := by positivity
  have hx' : Real.pi / m < Real.pi := div_lt_self hpi (by linarith)
  have hmx : (m : ℝ) * (Real.pi / m) = Real.pi := by field_simp
  constructor
  · set q := j / (m : ℤ) with hq
    set r := j % (m : ℤ) with hr
    have e : j = q * m + r := by rw [hq, hr]; have := Int.mul_ediv_add_emod j m; linarith
    have r0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have r1 : r < m := Int.emod_lt_of_pos _ (by omega)
    have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
    have r1' : (r : ℝ) + 1 ≤ m := by exact_mod_cast r1
    have e1 : (j : ℝ) * (Real.pi / m) = r * (Real.pi / m) + q * Real.pi := by rw [e]; push_cast; linear_combination (q : ℝ) * hmx
    have e2 : ((j : ℝ) + 1) * (Real.pi / m) = (r + 1) * (Real.pi / m) + q * Real.pi := by linear_combination e1
    rw [e1, e2, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi]
    have a1 : 0 ≤ Real.sin (r * (Real.pi / m)) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have a2 : 0 ≤ Real.sin ((r + 1) * (Real.pi / m)) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have a3 : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_zpow]; norm_num
    calc (0 : ℝ) ≤ Real.sin (r * (Real.pi / m)) * Real.sin ((r + 1) * (Real.pi / m)) := mul_nonneg a1 a2
      _ = _ := by linear_combination -(Real.sin (r * (Real.pi / m)) * Real.sin ((r + 1) * (Real.pi / m))) * a3
  · intro h h'
    rw [add_mul, one_mul, Real.sin_add, h, zero_mul, zero_add] at h'
    have h1 := Real.sin_pos_of_pos_of_lt_pi hx hx'
    have h2 : Real.cos (j * (Real.pi / m)) = 0 := (mul_eq_zero.1 h').resolve_right h1.ne'
    have h3 := Real.sin_sq_add_cos_sq (j * (Real.pi / m))
    rw [h, h2] at h3; norm_num at h3

theorem H_comb {a b : ℂ} (ha : a ∈ Hhalf) (hb : b ∈ Hhalf) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x = 0 → y ≠ 0) : (x : ℂ) * a + (y : ℂ) * b ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at h1
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.zero_im] at h2
  have ia : 0 ≤ a.im := (mem_H.1 ha).elim le_of_lt fun h => h.1.ge
  have ib : 0 ≤ b.im := (mem_H.1 hb).elim le_of_lt fun h => h.1.ge
  have pa := mul_nonneg hx ia
  have pb := mul_nonneg hy ib
  have za : x * a.im = 0 := by linarith
  have zb : y * b.im = 0 := by linarith
  have ka : 0 < x → 0 < x * a.re := fun h => mul_pos h (((mem_H.1 ha).resolve_left (by rw [(mul_eq_zero.1 za).resolve_left h.ne']; exact lt_irrefl _)).2)
  have kb : 0 < y → 0 < y * b.re := fun h => mul_pos h (((mem_H.1 hb).resolve_left (by rw [(mul_eq_zero.1 zb).resolve_left h.ne']; exact lt_irrefl _)).2)
  rcases hx.eq_or_lt with h3 | h3
  · have := kb (lt_of_le_of_ne hy (Ne.symm (h h3.symm))); rw [← h3] at h1; linarith
  · have h4 := ka h3
    rcases hy.eq_or_lt with h5 | h5
    · rw [← h5] at h1; linarith
    · have := kb h5; linarith

theorem Seq_pow (j : ℤ) (u : ℂ × ℂ) : ((Seq ^ j) u).1 = u.1 ∨ ((Seq ^ j) u).1 = -u.1 ∨ ((Seq ^ j) u).1 = u.2 ∨ ((Seq ^ j) u).1 = -u.2 := by
  induction j generalizing u with
  | zero => left; rfl
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply]; rcases ih (Seq u) with h | h | h | h <;> rw [h, Seq_apply] <;> simp
  | pred n ih => rw [zpow_sub_one, LinearEquiv.mul_apply]; rcases ih (Seq⁻¹ u) with h | h | h | h <;> rw [h, Seq_symm] <;> simp

theorem mS_ne {m : ℕ} (hm : 3 ≤ m) (j : ℝ) (k : ℤ) {u : ℂ × ℂ} (hu : u ∈ HH2) : ((mS m j ^ k) u).1 ≠ 0 := by
  obtain ⟨a1, a2⟩ := HH2_ne hu
  unfold mS
  split_ifs
  · intro h
    have h1 := congrArg Prod.fst (K_pow_mem hm k u)
    simp only [Prod.smul_fst, smul_eq_mul, h, mul_zero] at h1
    obtain ⟨h2, h3⟩ := sin_step hm k
    rcases le_or_gt 0 (Real.sin (k * (Real.pi / m))) with h4 | h4
    · rcases le_or_gt 0 (Real.sin ((k + 1) * (Real.pi / m))) with h5 | h5
      · exact H_comb hu.1 hu.2 h5 h4 (fun h6 h7 => h3 h7 h6) h1.symm
      · have h6 : Real.sin (k * (Real.pi / m)) = 0 := by nlinarith
        refine H_comb hu.1 hu.2 (x := -Real.sin ((k + 1) * (Real.pi / m))) (y := 0) (by linarith) le_rfl (fun h => absurd h (by linarith)) ?_
        rw [h6] at h1; push_cast at h1 ⊢; linear_combination h1
    · have h5 : Real.sin ((k + 1) * (Real.pi / m)) ≤ 0 := by nlinarith
      refine H_comb hu.1 hu.2 (x := -Real.sin ((k + 1) * (Real.pi / m))) (y := -Real.sin (k * (Real.pi / m))) (by linarith) (by linarith) (fun _ => by linarith) ?_
      push_cast at h1 ⊢; linear_combination h1
  · rcases Seq_pow k u with h | h | h | h <;> rw [h]
    · exact a1
    · exact neg_ne_zero.2 a1
    · exact a2
    · exact neg_ne_zero.2 a2
  · rcases neg_zpow_apply k u with h | h <;> rw [h]
    · exact a1
    · rw [Prod.fst_neg]; exact neg_ne_zero.2 a1

theorem eta_pow (m : ℕ) (hm : m ≠ 0) : eta m ^ (2 * m) = 1 := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  unfold eta; rw [← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]; congr 1; push_cast; field_simp

theorem mS_per {m : ℕ} (hm : 3 ≤ m) (j : ℝ) : mS m j ^ (4 * m) = 1 := by
  have h0 := eta_ne m
  have h1 := eta_pow m (by omega)
  unfold mS
  split_ifs
  · refine LinearEquiv.ext fun u => K_ext hm ?_ ?_
    · have := K_form h0 (eta_cc m) ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, show 4 * m = 2 * m * 2 by ring, pow_mul (eta m), h1, one_pow, one_mul] at this
      rw [show 4 * m = 2 * m * 2 by ring]; exact this
    · have := K_form (inv_ne_zero h0) (c := (cc m : ℂ)) (by rw [eta_cc, inv_inv, add_comm]) ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, show 4 * m = 2 * m * 2 by ring, pow_mul (eta m)⁻¹, inv_pow, h1, inv_one, one_pow, one_mul] at this
      rw [show 4 * m = 2 * m * 2 by ring]; exact this
  · refine LinearEquiv.ext fun u => S_ext ?_ ?_
    · have := S_form Complex.I_mul_I ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, pow_mul Complex.I, Complex.I_pow_four, one_pow, one_mul] at this
      exact this
    · have := S_form (κ := -Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I]) ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, pow_mul (-Complex.I), Even.neg_pow (by decide), Complex.I_pow_four, one_pow, one_mul] at this
      exact this
  · refine LinearEquiv.ext fun u => ?_
    have e : (LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ^ 2 = 1 := LinearEquiv.ext fun u => by rw [pow_two, LinearEquiv.mul_apply, LinearEquiv.neg_apply, LinearEquiv.neg_apply, neg_neg, le_one]
    rw [show 4 * m = 2 * (2 * m) by ring, pow_mul, e, one_pow]

theorem mS_mod {m : ℕ} (hm : 3 ≤ m) (j : ℝ) (k : ℤ) {N : ℕ} (hN : 4 * m ∣ N) (hN0 : N ≠ 0) : mS m j ^ k = mS m j ^ (k % N).toNat := by
  obtain ⟨l, rfl⟩ := hN
  have h1 : ((k % ((4 * m * l : ℕ) : ℤ)).toNat : ℤ) = k % ((4 * m * l : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN0))
  rw [← zpow_natCast, h1]
  conv_lhs => rw [← Int.mul_ediv_add_emod k ((4 * m * l : ℕ) : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_mul, mS_per hm, one_pow, one_zpow, one_mul]

/-- the coordinates of the images of the points near a point of `H × H` are bounded from below -/
theorem mS_low {m : ℕ} (hm : 3 ≤ m) {v : ℂ × ℂ} (hv : v ∈ HH2) : ∃ δ > 0, ∀ᶠ u in 𝓝 v, ∀ k : ℤ, δ ≤ ‖((mS m (J u) ^ k) u).1‖ := by
  have one : ∀ j : ℝ, ∃ δ > 0, ∀ᶠ u in 𝓝 v, ∀ k : ℤ, δ ≤ ‖((mS m j ^ k) u).1‖ := fun j => by
    have hc : ∀ n : ℕ, Continuous fun u : ℂ × ℂ => ‖((mS m j ^ n) u).1‖ := fun n =>
      (continuous_fst.comp ((mS m j ^ n : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)).continuous_of_finiteDimensional).norm
    have hpos : ∀ n : ℕ, 0 < ‖((mS m j ^ n) v).1‖ := fun n => norm_pos_iff.2 (by have := mS_ne hm j (n : ℤ) hv; rwa [zpow_natCast] at this)
    have hne : (Finset.range (4 * m)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
    obtain ⟨n0, -, hn0⟩ := Finset.exists_min_image (Finset.range (4 * m)) (fun n => ‖((mS m j ^ n) v).1‖) hne
    refine ⟨‖((mS m j ^ n0) v).1‖ / 2, half_pos (hpos n0), ?_⟩
    have h1 : ∀ᶠ u in 𝓝 v, ∀ n ∈ Finset.range (4 * m), ‖((mS m j ^ n0) v).1‖ / 2 < ‖((mS m j ^ n) u).1‖ := by
      rw [Filter.eventually_all_finset]
      intro n hn
      exact (hc n).continuousAt.eventually_const_lt ((half_lt_self (hpos n0)).trans_le (hn0 n hn))
    filter_upwards [h1] with u hu k
    rw [mS_mod hm j k (N := 4 * m) dvd_rfl (by omega)]
    refine (hu _ (Finset.mem_range.2 ?_)).le
    have := Int.emod_lt_of_pos k (b := ((4 * m : ℕ) : ℤ)) (by omega)
    have h2 := Int.emod_nonneg k (b := ((4 * m : ℕ) : ℤ)) (by omega)
    omega
  obtain ⟨d1, h1, e1⟩ := one (-1)
  obtain ⟨d2, h2, e2⟩ := one 0
  obtain ⟨d3, h3, e3⟩ := one 1
  refine ⟨min d1 (min d2 d3), lt_min h1 (lt_min h2 h3), ?_⟩
  filter_upwards [e1, e2, e3] with u a1 a2 a3 k
  rcases lt_trichotomy (J u) 0 with h | h | h
  · have : mS m (J u) = mS m (-1) := by unfold mS; rw [if_pos h, if_pos (by norm_num)]
    rw [this]; exact (min_le_left _ _).trans (a1 k)
  · rw [h]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (a2 k))
  · have : mS m (J u) = mS m 1 := by unfold mS; rw [if_neg (not_lt.2 h.le), if_pos h, if_neg (by norm_num), if_pos (by norm_num)]
    rw [this]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (a3 k))

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

theorem quarterE {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) {ρ σ α β : ℝ} (e : W t p = (pl ρ α, pl σ β)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    W t (act ((θ : ℂ) * Complex.I) p) = (pl ρ (α + θ), pl σ (β + θ)) := by
  rw [H.quarter t p hp θ ⟨h0, h1⟩, e]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)

/-- near each point of `S` the first coordinates in the charts are bounded from below -/
theorem low (p₀ : S) : ∃ δ > 0, ∀ᶠ p in 𝓝 p₀, ∀ t, W t p ∈ HH2 → δ ≤ ‖(W t p).1‖ := by
  have hpi := Real.pi_pos
  obtain ⟨t', ht⟩ := H.ex p₀
  obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl ht.1
  obtain ⟨σ, β, hσ, hβ, hβ', e2⟩ := exists_pl ht.2
  have e : W t' p₀ = (pl ρ α, pl σ β) := Prod.ext e1 e2
  set θ := (Real.pi - max α β) / 2 with hθ
  have l1 := le_max_left α β
  have l2 := le_max_right α β
  have l3 : max α β < Real.pi := max_lt hα' hβ'
  have hθ0 : 0 < θ := by linarith
  have e3 := quarterE H ht e hθ0.le (by linarith)
  have hin : 0 < (W t' (act ((θ : ℂ) * Complex.I) p₀)).1.im ∧ 0 < (W t' (act ((θ : ℂ) * Complex.I) p₀)).2.im := by
    rw [e3, pl_im, pl_im]
    exact ⟨mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)), mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  have hv : W t' (act ((θ : ℂ) * Complex.I) p₀) ∈ HH2 := ⟨mem_H.2 (Or.inl hin.1), mem_H.2 (Or.inl hin.2)⟩
  obtain ⟨δ, hδ, h1⟩ := mS_low H.hm hv
  have cA := (cont_W H t' ((θ : ℂ) * Complex.I)).continuousAt (x := p₀)
  have h2 : {u : ℂ × ℂ | 0 < u.1.im ∧ 0 < u.2.im} ∈ 𝓝 (W t' (act ((θ : ℂ) * Complex.I) p₀)) :=
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))).mem_nhds hin
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [cA.eventually h1, cA h2] with p a1 a2 t hp
  obtain ⟨k, b1, b2⟩ := orbit_all H t p hp θ
  have b3 := H.uniq _ _ _ (by rw [b1]; exact b2) (show W t' _ ∈ HH2 from ⟨mem_H.2 (Or.inl a2.1), mem_H.2 (Or.inl a2.2)⟩)
  rw [b3] at b1
  have a3 := a1 (-k)
  rw [b1, J_smul, J_zpow, map_smul, ← LinearEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, le_one, Prod.smul_fst, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at a3
  exact a3

theorem ratio_loc (t : ZMod (m + 2)) (p₀ : S) : ∃ R : ℝ, ∀ᶠ p in 𝓝 p₀, W t p ∈ HH2 → ‖(W t p).2‖ ≤ R * ‖(W t p).1‖ := by
  obtain ⟨δ, hδ, h1⟩ := low H p₀
  have h2 : ∀ᶠ p in 𝓝 p₀, ‖(W t p).2‖ < ‖(W t p₀).2‖ + 1 := ((continuous_snd.comp (H.ind t).continuous).norm.continuousAt).eventually_lt_const (lt_add_one _)
  refine ⟨(‖(W t p₀).2‖ + 1) / δ, ?_⟩
  filter_upwards [h1, h2] with p a1 a2 hp
  have h3 := a1 t hp
  have h4 := norm_nonneg (W t p₀).2
  calc ‖(W t p).2‖ ≤ (‖(W t p₀).2‖ + 1) / δ * δ := by rw [div_mul_cancel₀ _ hδ.ne']; exact a2.le
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- the ratio is bounded on the orbits of a compact set -/
theorem ratio_cpt (t : ZMod (m + 2)) {K : Set S} (hK : IsCompact K) : ∃ R : ℝ, ∀ p ∈ K, ∀ s : ℂ, W t (act s p) ∈ HH2 → ‖(W t (act s p)).2‖ ≤ R * ‖(W t (act s p)).1‖ := by
  have hpi := Real.pi_pos
  have hL : (0 : ℝ) < Real.pi * ((m : ℝ) + 2) := by positivity
  set K' : Set S := (fun z : ℝ × S => act ((z.1 : ℂ) * Complex.I) z.2) '' (Set.Icc 0 (Real.pi * ((m : ℝ) + 2)) ×ˢ K) with hK'
  have cK' : IsCompact K' := (isCompact_Icc.prod hK).image (H.cont.comp (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).prodMk continuous_snd))
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ p ∈ K', W t p ∈ HH2 → ‖(W t p).2‖ ≤ R * ‖(W t p).1‖ := by
    refine cK'.induction_on (p := fun A => ∃ R : ℝ, ∀ p ∈ A, W t p ∈ HH2 → ‖(W t p).2‖ ≤ R * ‖(W t p).1‖) ⟨0, by simp⟩ (fun A B hAB ⟨R, hR⟩ => ⟨R, fun p hp => hR p (hAB hp)⟩) ?_ ?_
    · rintro A B ⟨R1, h1⟩ ⟨R2, h2⟩
      refine ⟨max R1 R2, fun p hp hw => ?_⟩
      rcases hp with hp | hp
      · exact (h1 p hp hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · exact (h2 p hp hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · intro p _
      obtain ⟨R, hR⟩ := ratio_loc H t p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hR, R, fun q hq => hq⟩
  refine ⟨R, fun p hp s hs => ?_⟩
  set θ := toIcoMod hL 0 s.im with hθ
  have h1 := toIcoMod_mem_Ico hL 0 s.im
  have h2 : s.im = θ + (toIcoDiv hL 0 s.im) * (Real.pi * ((m : ℝ) + 2)) := by
    have := toIcoMod_add_toIcoDiv_zsmul hL 0 s.im
    rw [zsmul_eq_mul] at this; exact this.symm
  set n := toIcoDiv hL 0 s.im
  have h3 : act s p = act ((s.re : ℝ) : ℂ) (act ((θ : ℂ) * Complex.I) p) := by
    obtain ⟨t0, ht0⟩ := H.ex p
    have h4 := (fix_pi H ht0 (((m : ℤ) + 2) * n)).2 (by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨2 * n, by push_cast; ring⟩)
    conv_rhs => rw [← h4]
    rw [← H.add, ← H.add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im s, h2]
    push_cast; ring
  have h4 : act ((θ : ℂ) * Complex.I) p ∈ K' := ⟨(θ, p), ⟨⟨h1.1, by have := h1.2; rw [zero_add] at this; exact this.le⟩, hp⟩, rfl⟩
  rw [h3, H.real] at hs ⊢
  have h5 : W t (act ((θ : ℂ) * Complex.I) p) ∈ HH2 := by
    have := HH2_real (ρ := -s.re) hs
    rwa [smul_smul, ← Complex.exp_add, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, Complex.exp_zero, one_smul] at this
  have h6 := hR _ h4 h5
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul]
  calc _ ≤ ‖Complex.exp (s.re : ℂ)‖ * (R * ‖(W t (act ((θ : ℂ) * Complex.I) p)).1‖) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
    _ = _ := by ring

theorem end_conn (t : ZMod (m + 2)) {R : ℝ} (hR : 0 < R) : IsConnected (endSet W t R) := by
  have hpi := Real.pi_pos
  constructor
  · obtain ⟨⟨p, hp, hp'⟩, -⟩ := pt_ratio H t (R + 1) (by linarith)
    refine ⟨p, hp', ?_⟩
    rw [hp]; simp only [norm_one, mul_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]; linarith
  · rw [← (H.ind t).isPreconnected_image]
    set A : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | (0 < z.1.1 ∧ 0 ≤ z.1.2 ∧ z.1.2 < Real.pi) ∧ (0 ≤ z.2.2 ∧ z.2.2 < Real.pi ∧ R * z.1.1 < z.2.1)} with hA
    have hconv : Convex ℝ A := by
      intro x hx y hy a b ha hb hab
      obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := hx
      obtain ⟨⟨y1, y2, y3⟩, y4, y5, y6⟩ := hy
      have hpos : ∀ X Y : ℝ, 0 < X → 0 < Y → 0 < a * X + b * Y := fun X Y hX hY => by
        rcases ha.eq_or_lt with h | h
        · have : b = 1 := by linarith
          rw [← h, this]; linarith
        · have := mul_pos h hX; have := mul_nonneg hb hY.le; linarith
      simp only [hA, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine ⟨⟨hpos _ _ x1 y1, by positivity, ?_⟩, by positivity, ?_, ?_⟩
      · have := hpos _ _ (sub_pos.2 x3) (sub_pos.2 y3); nlinarith
      · have := hpos _ _ (sub_pos.2 x5) (sub_pos.2 y5); nlinarith
      · have := hpos _ _ (sub_pos.2 x6) (sub_pos.2 y6); nlinarith
    have hcont : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => (pl z.1.1 z.1.2, pl z.2.1 z.2.2) := by unfold pl; fun_prop
    have himg : W t '' endSet W t R = (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (pl z.1.1 z.1.2, pl z.2.1 z.2.2)) '' A := by
      have hn : ∀ ρ α : ℝ, 0 < ρ → ‖pl ρ α‖ = ρ := fun ρ α h => by unfold pl; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
      ext u; constructor
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl h1.1
        obtain ⟨σ, β, hσ, hβ, hβ', e2⟩ := exists_pl h1.2
        rw [e1, e2, hn _ _ hρ, hn _ _ hσ] at h2
        exact ⟨((ρ, α), (σ, β)), ⟨⟨hρ, hα, hα'⟩, hβ, hβ', h2⟩, (Prod.ext e1 e2).symm⟩
      · rintro ⟨⟨⟨ρ, α⟩, ⟨σ, β⟩⟩, ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl⟩
        dsimp only at h1 h2 h3 h4 h5 h6 ⊢
        have hσ : 0 < σ := (mul_pos hR h1).trans h6
        have h7 : (pl ρ α, pl σ β) ∈ HH2 := ⟨pl_mem h1 h2 h3, pl_mem hσ h4 h5⟩
        obtain ⟨p, hp⟩ := H.surj t _ h7
        exact ⟨p, ⟨by rw [hp]; exact h7, by rw [hp]; dsimp only; rw [hn _ _ h1, hn _ _ hσ]; exact h6⟩, hp⟩
    rw [himg]
    exact hconv.isPreconnected.image _ hcont.continuousOn

omit H in
theorem cc_pos {m : ℕ} (hm : 3 ≤ m) : 0 < cc m := by
  unfold cc
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have h1 : 0 < Real.pi / m := by positivity
  have h2 : Real.pi / m < Real.pi / 2 := by rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
  have h4 : 0 < Real.cos (Real.pi / m) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  linarith

/-- the values of the function near the end `t`, for the ratios `iR` and `-iR` -/
theorem cc8 (t : ZMod (m + 2)) (R : ℝ) (hR : 0 < R) : (∃ p ∈ endSet W t R, ‖expF W t p‖ ≤ Real.exp (-(2 * Real.pi * R / cc m))) ∧ ∃ p ∈ endSet W t R, Real.exp (2 * Real.pi * R / cc m) ≤ ‖expF W t p‖ := by
  have hc := cc_pos H.hm
  have hcc : (cc m : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hpi := Real.pi_pos
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := pt_ratio H t (R + 1) (by linarith)
  have hmono : 2 * Real.pi * R / cc m ≤ 2 * Real.pi * (R + 1) / cc m := by gcongr; linarith
  refine ⟨⟨p, ⟨hp', ?_⟩, ?_⟩, q, ⟨hq', ?_⟩, ?_⟩
  · rw [hp]; simp only [norm_one, mul_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]; linarith
  · unfold expF
    rw [hp, Complex.norm_exp, Real.exp_le_exp]
    have : 2 * (Real.pi : ℂ) * Complex.I * (((R + 1 : ℝ) : ℂ) * Complex.I / ((cc m : ℂ) * 1)) = ((-(2 * Real.pi * (R + 1) / cc m) : ℝ) : ℂ) := by
      push_cast; field_simp; linear_combination (R + 1 : ℂ) * Complex.I_sq
    dsimp only
    rw [this, Complex.ofReal_re]; linarith
  · rw [hq]; simp only [Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]; linarith
  · unfold expF
    rw [hq, Complex.norm_exp, Real.exp_le_exp]
    have : 2 * (Real.pi : ℂ) * Complex.I * (((R + 1 : ℝ) : ℂ) / ((cc m : ℂ) * Complex.I)) = ((2 * Real.pi * (R + 1) / cc m : ℝ) : ℂ) := by
      have := Complex.I_ne_zero
      push_cast; field_simp
    dsimp only
    rw [this, Complex.ofReal_re]; exact hmono

/-- so neither the function nor its inverse is small near the end -/
theorem cc8_lim (t : ZMod (m + 2)) : (∀ R > 0, ¬ ∃ C : ℝ, ∀ p ∈ endSet W t R, ‖expF W t p‖ ≤ C) ∧ ∀ R > 0, ¬ ∃ C : ℝ, ∀ p ∈ endSet W t R, ‖(expF W t p)⁻¹‖ ≤ C := by
  have hc := cc_pos H.hm
  have hpi := Real.pi_pos
  have big : ∀ C R : ℝ, ∃ R' ≥ R, 0 < R' ∧ C < Real.exp (2 * Real.pi * R' / cc m) := fun C R => by
    refine ⟨max (max R 1) (C * cc m), (le_max_left _ _).trans (le_max_left _ _), lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
    have h1 := Real.add_one_le_exp (2 * Real.pi * max (max R 1) (C * cc m) / cc m)
    have h2 := le_max_right (max R 1) (C * cc m)
    have h3 : (1 : ℝ) ≤ max (max R 1) (C * cc m) := (le_max_right _ _).trans (le_max_left _ _)
    have h4 : C ≤ 2 * Real.pi * max (max R 1) (C * cc m) / cc m := by
      rw [le_div_iff₀ hc]; have := Real.pi_gt_three; nlinarith
    linarith
  have mono : ∀ R R' : ℝ, R ≤ R' → endSet W t R' ⊆ endSet W t R := fun R R' h p hp => ⟨hp.1, (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt hp.2⟩
  constructor
  · rintro R hR ⟨C, hC⟩
    obtain ⟨R', h1, h2, h3⟩ := big C R
    obtain ⟨-, p, hp, h4⟩ := cc8 H t R' h2
    linarith [hC p (mono _ _ h1 hp)]
  · rintro R hR ⟨C, hC⟩
    obtain ⟨R', h1, h2, h3⟩ := big C R
    obtain ⟨⟨p, hp, h4⟩, -⟩ := cc8 H t R' h2
    have h5 := hC p (mono _ _ h1 hp)
    rw [norm_inv] at h5
    have h6 : 0 < ‖expF W t p‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
    rw [Real.exp_neg] at h4
    have h7 := (le_inv_comm₀ h6 (Real.exp_pos _)).1 h4
    linarith

/-! ### the list of the orbits -/

/-- one step forward -/
theorem step_fwd {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) : ∃ θ : ℝ, W (t + ((dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • mS m (J (W t p)) (W t p) ∧
    Complex.exp ((θ : ℂ) * Complex.I) • mS m (J (W t p)) (W t p) ∈ HH2 := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl hp.1
  obtain ⟨σ, β, hσ, hβ, hβ', e2⟩ := exists_pl hp.2
  have e : W t p = (pl ρ α, pl σ β) := Prod.ext e1 e2
  rcases lt_trichotomy α β with h | h | h
  · have hJ : 0 < J (W t p) := by rw [e]; exact J_pos hρ hσ h (by linarith)
    have hd : dS (J (W t p)) = -1 := by unfold dS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
    have hM : mS m (J (W t p)) = Seq := by unfold mS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
    refine ⟨Real.pi - β, ?_⟩
    rw [hd, hM]
    refine ⟨by have := cross_b H hρ hσ hα h hβ' e; rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]; exact this, ?_⟩
    have : Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) • Seq (W t p) = (pl σ 0, pl ρ (α + (Real.pi - β))) := by
      rw [e, Seq_apply]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg] <;> rw [pl_rot]
      rw [show β + (Real.pi - β) = 0 + Real.pi by ring, pl_add_pi, neg_neg]
    rw [this]; exact ⟨pl_mem hσ le_rfl hpi, pl_mem hρ (by linarith) (by linarith)⟩
  · subst h
    have hJ : J (W t p) = 0 := by rw [e]; exact J_eq _ _ _
    have hd : dS (J (W t p)) = -2 := by rw [hJ]; simp [dS]
    have hM : mS m (J (W t p)) = LinearEquiv.neg ℂ := by rw [hJ]; simp [mS]
    refine ⟨Real.pi - α, ?_⟩
    rw [hd, hM, LinearEquiv.neg_apply, smul_neg]
    refine ⟨by have := cross_d H hρ hσ hα hα' e; rw [Int.cast_neg, ← sub_eq_add_neg]; exact_mod_cast this, ?_⟩
    have : -(Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) • W t p) = (pl ρ 0, pl σ 0) := by
      rw [e]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;>
        rw [pl_rot, show α + (Real.pi - α) = 0 + Real.pi by ring, pl_add_pi, neg_neg]
    rw [this]; exact ⟨pl_mem hρ le_rfl hpi, pl_mem hσ le_rfl hpi⟩
  · have hJ : J (W t p) < 0 := by rw [e]; exact J_neg hρ hσ h (by linarith)
    have hd : dS (J (W t p)) = 1 := by unfold dS; rw [if_pos hJ]
    have hM : mS m (J (W t p)) = Keq (cc m) := by unfold mS; rw [if_pos hJ]
    refine ⟨Real.pi - α, ?_⟩
    rw [hd, hM]
    refine ⟨by have := cross_c H hρ hσ hβ h hα' e; rw [Int.cast_one]; exact this, ?_⟩
    have e3 : Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) • Keq (cc m) (W t p) = (pl σ (β + (Real.pi - α)) + (cc m : ℂ) * ((-ρ : ℝ) : ℂ), (ρ : ℂ)) := by
      have e4 : pl ρ (α + (Real.pi - α)) = ((-ρ : ℝ) : ℂ) := by rw [show α + (Real.pi - α) = Real.pi by ring, pl_pi]; push_cast; rfl
      rw [e, Keq_apply]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [mul_add, pl_rot, mul_left_comm, pl_rot, e4]
      · rw [mul_neg, pl_rot, e4]; push_cast; ring
    rw [e3]
    refine ⟨mem_H.2 (Or.inl ?_), mem_H.2 (Or.inr ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hρ⟩)⟩
    rw [← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero, pl_im]
    exact mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem steps_fwd {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) (n : ℕ) : ∃ θ : ℝ, W (t + ((n * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ n) (W t p) ∧
    Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ n) (W t p) ∈ HH2 := by
  induction n with
  | zero => refine ⟨0, ?_⟩; simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, H.zero, Nat.cast_zero, Int.cast_zero, add_zero, pow_zero, le_one]; exact ⟨trivial, hp⟩
  | succ n ih =>
    obtain ⟨θ, h1, h2⟩ := ih
    obtain ⟨θ', h3, h4⟩ := step_fwd H (by rw [h1]; exact h2)
    have hJ : J ((mS m (J (W t p)) ^ n) (W t p)) = J (W t p) := by rw [← zpow_natCast]; exact J_zpow _ _ _ _
    rw [h1, J_smul, hJ, map_smul, smul_smul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← LinearEquiv.mul_apply, ← pow_succ', ] at h3 h4
    refine ⟨θ' + θ, ?_, h4⟩
    rw [← h3, ← H.add, ← add_mul, ← Complex.ofReal_add, add_assoc, ← Int.cast_add]
    congr 3; push_cast; ring

/-- two points with the same chart and proportional coordinates are on one orbit -/
theorem same_orbit {t : ZMod (m + 2)} {p q : S} (hp : W t p ∈ HH2) (hq : W t q ∈ HH2) {l : ℂ} (h : W t q = l • W t p) : ∃ s, act s p = q := by
  have hpi := Real.pi_pos
  -- the case of a larger angle
  have key : ∀ p q : S, W t p ∈ HH2 → W t q ∈ HH2 → ∀ l : ℂ, W t q = l • W t p → (W t p).1.arg ≤ (W t q).1.arg → ∃ s, act s p = q := fun p q hp hq l h hle => by
    obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl hp.1
    obtain ⟨σ, β, hσ, hβ, hβ', e2⟩ := exists_pl hp.2
    obtain ⟨ρ', α', hρ', hα1, hα1', e1'⟩ := exists_pl hq.1
    have ha : ∀ r a : ℝ, 0 < r → 0 ≤ a → a < Real.pi → (pl r a).arg = a := fun r a h1 h2 h3 => Complex.arg_mul_cos_add_sin_mul_I h1 ⟨by linarith, h3.le⟩ |> fun h => by
      unfold pl; rw [Complex.exp_mul_I]; exact h
    rw [e1, e1', ha _ _ hρ hα hα', ha _ _ hρ' hα1 hα1'] at hle
    have hl : l = Complex.exp ((Real.log (ρ' / ρ) : ℝ) : ℂ) * Complex.exp (((α' - α : ℝ) : ℂ) * Complex.I) := by
      have h1 := congrArg Prod.fst h
      rw [Prod.smul_fst, smul_eq_mul, e1, e1'] at h1
      have h2 : pl ρ α ≠ 0 := (pl_mem hρ hα hα').1
      apply mul_right_cancel₀ h2
      rw [← h1, mul_assoc, pl_rot, ← Complex.ofReal_exp, Real.exp_log (by positivity), show α + (α' - α) = α' by ring]
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      unfold pl; push_cast; field_simp
    have h2 := congrArg Prod.snd h
    rw [Prod.smul_snd, smul_eq_mul, e2, hl, mul_assoc, pl_rot, ← Complex.ofReal_exp, Real.exp_log (by positivity)] at h2
    have hβ2 : β + (α' - α) < Real.pi := by
      by_contra hc
      push Not at hc
      have h3 := hq.2
      rw [h2, mem_H, Complex.im_ofReal_mul, Complex.re_ofReal_mul, pl_im, pl_re, show β + (α' - α) = β + (α' - α) - Real.pi + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi] at h3
      have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ β + (α' - α) - Real.pi) (by linarith)
      have h5 : 0 < ρ' / ρ := by positivity
      rcases h3 with h3 | ⟨h3, h3'⟩
      · have := mul_nonneg h5.le (mul_nonneg hσ.le h4); nlinarith
      · have h6 : Real.sin (β + (α' - α) - Real.pi) = 0 := by
          have : ρ' / ρ * σ * Real.sin (β + (α' - α) - Real.pi) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        have h7 : β + (α' - α) - Real.pi = 0 := by
          by_contra h8
          exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (by linarith) (Ne.symm h8)) (by linarith)).ne' h6
        rw [h7, Real.cos_zero] at h3'
        have : 0 < ρ' / ρ * σ := by positivity
        linarith
    have h3 := rot2 H hρ hσ hα hβ hα' hβ' (Prod.ext e1 e2) (sub_nonneg.2 hle) (by linarith) hβ2.le
    refine ⟨((Real.log (ρ' / ρ) : ℝ) : ℂ) + ((α' - α : ℝ) : ℂ) * Complex.I, H.inj t _ _ ?_⟩
    rw [H.add, H.real, h3, h, hl]
    have h4 : W t p = (pl ρ α, pl σ β) := Prod.ext e1 e2
    rw [h4]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [mul_assoc, pl_rot]
  rcases le_total (W t p).1.arg (W t q).1.arg with h1 | h1
  · exact key p q hp hq l h h1
  · have hl : l ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at h; exact (HH2_ne hq).1 (by rw [h]; rfl)
    obtain ⟨s, hs⟩ := key q p hq hp l⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ hl, one_smul]) h1
    exact ⟨-s, act_back H hs⟩

/-- the list of the charts and the coordinates of an orbit -/
theorem orbit_iff {t t' : ZMod (m + 2)} {p p' : S} (hp : W t p ∈ HH2) (hp' : W t' p' ∈ HH2) :
    (∃ s, act s p = p') ↔ ∃ (k : ℤ) (l : ℂ), t' = t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2)) ∧ W t' p' = l • (mS m (J (W t p)) ^ k) (W t p) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, h1, h2⟩ := fix_step H hp (ρ := s.re) (θ := s.im) (p' := p') (by rw [← H.add, Complex.re_add_im, hs]) hp'
    exact ⟨k, _, h1.symm, by rw [smul_smul] at h2; exact h2.symm⟩
  · rintro ⟨k, l, h1, h2⟩
    have hm := H.hm
    have hN0 : 4 * m * (m + 2) ≠ 0 := by positivity
    rw [mS_mod hm _ k (N := 4 * m * (m + 2)) ⟨m + 2, rfl⟩ hN0] at h2
    set n := (k % ((4 * m * (m + 2) : ℕ) : ℤ)).toNat with hn
    have hn' : (n : ℤ) = k % ((4 * m * (m + 2) : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN0))
    have h3 : t' = t + (((n : ℤ) * dS (J (W t p)) : ℤ) : ZMod (m + 2)) := by
      rw [h1]; congr 1
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      have h4 := Int.mul_ediv_add_emod k ((4 * m * (m + 2) : ℕ) : ℤ)
      refine ⟨-(4 * m * (k / ((4 * m * (m + 2) : ℕ) : ℤ))) * dS (J (W t p)), ?_⟩
      rw [hn']
      push_cast at h4 ⊢
      linear_combination dS (J (W t p)) * h4
    obtain ⟨θ, h5, h6⟩ := steps_fwd H hp n
    rw [← h3] at h5
    have h7 : W t' p' = (l * Complex.exp (-((θ : ℂ) * Complex.I))) • W t' (act ((θ : ℂ) * Complex.I) p) := by
      rw [h5, smul_smul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, h2]
    obtain ⟨s, hs⟩ := same_orbit H (by rw [h5]; exact h6) hp' h7
    exact ⟨s + (θ : ℂ) * Complex.I, by rw [H.add, hs]⟩

end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)
open Topology Filter

section Special
variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

/-- all points of ratio `u_-`, in all charts, are on one orbit -/
theorem one_K {t t' : ZMod (m + 2)} {p p' : S} (hp : W t p ∈ HH2) (hp' : W t' p' ∈ HH2) (h : (W t p).2 = -eta m * (W t p).1) (h' : (W t' p').2 = -eta m * (W t' p').1) : ∃ s, act s p = p' := by
  have hJ := J_K H.hm (HH2_ne hp).1 h
  obtain ⟨θ, h1, h2⟩ := steps_fwd H hp (t' - t).val
  have hd : dS (J (W t p)) = 1 := if_pos hJ
  have hM : mS m (J (W t p)) = Keq (cc m) := if_pos hJ
  rw [hd, hM, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel] at h1
  rw [hM] at h2
  have h3 := K_form (eta_ne m) (eta_cc m) (((t' - t).val : ℕ) : ℤ) (W t p)
  rw [show eta m * (W t p).1 + (W t p).2 = 0 by linear_combination h, mul_zero, zpow_natCast] at h3
  have h4 : (W t' (act ((θ : ℂ) * Complex.I) p)).2 = -eta m * (W t' (act ((θ : ℂ) * Complex.I) p)).1 := by
    rw [h1]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination Complex.exp ((θ : ℂ) * Complex.I) * h3
  have h5 : W t' (act ((θ : ℂ) * Complex.I) p) ∈ HH2 := by rw [h1]; exact h2
  have h6 := (HH2_ne h5).1
  obtain ⟨s, hs⟩ := same_orbit H h5 hp' (l := (W t' p').1 / (W t' (act ((θ : ℂ) * Complex.I) p)).1) (by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [div_mul_cancel₀ _ h6]
    · rw [h', h4, mul_left_comm, div_mul_cancel₀ _ h6])
  exact ⟨s + (θ : ℂ) * Complex.I, by rw [H.add, hs]⟩

/-- all points of ratio `i`, in all charts, are on one orbit -/
theorem one_S {t t' : ZMod (m + 2)} {p p' : S} (hp : W t p ∈ HH2) (hp' : W t' p' ∈ HH2) (h : (W t p).2 = Complex.I * (W t p).1) (h' : (W t' p').2 = Complex.I * (W t' p').1) : ∃ s, act s p = p' := by
  have hJ := J_I (HH2_ne hp).1 h
  obtain ⟨θ, h1, h2⟩ := steps_fwd H hp (t - t').val
  have hd : dS (J (W t p)) = -1 := by unfold dS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
  have hM : mS m (J (W t p)) = Seq := by unfold mS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
  rw [hd, hM, mul_neg_one, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, show t + -(t - t') = t' by ring] at h1
  rw [hM] at h2
  have h3 := S_form Complex.I_mul_I (((t - t').val : ℕ) : ℤ) (W t p)
  rw [show (W t p).1 + Complex.I * (W t p).2 = 0 by linear_combination Complex.I * h + (W t p).1 * Complex.I_mul_I, mul_zero, zpow_natCast] at h3
  have h4 : (W t' (act ((θ : ℂ) * Complex.I) p)).2 = Complex.I * (W t' (act ((θ : ℂ) * Complex.I) p)).1 := by
    rw [h1]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (-Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) * h3 + Complex.exp ((θ : ℂ) * Complex.I) * ((Seq ^ (t - t').val) (W t p)).2 * Complex.I_mul_I
  have h5 : W t' (act ((θ : ℂ) * Complex.I) p) ∈ HH2 := by rw [h1]; exact h2
  have h6 := (HH2_ne h5).1
  obtain ⟨s, hs⟩ := same_orbit H h5 hp' (l := (W t' p').1 / (W t' (act ((θ : ℂ) * Complex.I) p)).1) (by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [div_mul_cancel₀ _ h6]
    · rw [h', h4, mul_left_comm, div_mul_cancel₀ _ h6])
  exact ⟨s + (θ : ℂ) * Complex.I, by rw [H.add, hs]⟩

end Special

section Times

theorem root_time (m : ℕ) {k : ℕ} (hk : k ≠ 0) (s : ℂ) : Complex.exp (2 * s / ((m : ℂ) + 2)) ^ k = 1 ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / k * n : ℝ) : ℂ) * Complex.I := by
  have hL : (m : ℂ) + 2 ≠ 0 := by have : ((m : ℝ) + 2 : ℝ) ≠ 0 := by positivity
                                  exact_mod_cast this
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    push_cast
    field_simp at h ⊢
    linear_combination h
  · rintro rfl
    push_cast
    field_simp

/-- the stabilizers of the action `(q, p) ↦ (e^(4s/L) q, e^(2ms/L) p)` -/
theorem stab_qp {m : ℕ} (hm : m ≠ 0) (y : ℂ × ℂ) (s : ℂ) :
    (y.1 ≠ 0 → y.2 ≠ 0 → (((Complex.exp (2 * s / ((m : ℂ) + 2)) ^ 2 * y.1, Complex.exp (2 * s / ((m : ℂ) + 2)) ^ m * y.2) = y) ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / (Nat.gcd 2 m : ℝ) * n : ℝ) : ℂ) * Complex.I)) ∧
    (y.1 = 0 → y.2 ≠ 0 → (((Complex.exp (2 * s / ((m : ℂ) + 2)) ^ 2 * y.1, Complex.exp (2 * s / ((m : ℂ) + 2)) ^ m * y.2) = y) ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / m * n : ℝ) : ℂ) * Complex.I)) ∧
    (y.1 ≠ 0 → y.2 = 0 → (((Complex.exp (2 * s / ((m : ℂ) + 2)) ^ 2 * y.1, Complex.exp (2 * s / ((m : ℂ) + 2)) ^ m * y.2) = y) ↔ ∃ n : ℤ, s = ((Real.pi * ((m : ℝ) + 2) / 2 * n : ℝ) : ℂ) * Complex.I)) := by
  set l := Complex.exp (2 * s / ((m : ℂ) + 2)) with hl
  have e1 : y.1 ≠ 0 → (l ^ 2 * y.1 = y.1 ↔ l ^ 2 = 1) := fun h => mul_eq_right₀ h
  have e2 : y.2 ≠ 0 → (l ^ m * y.2 = y.2 ↔ l ^ m = 1) := fun h => mul_eq_right₀ h
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [Prod.ext_iff, e1 h1, e2 h2, ← root_time m (Nat.gcd_pos_of_pos_left m two_pos).ne' s, ← hl]
    exact pow_gcd_eq_one.symm
  · rw [Prod.ext_iff, e2 h2, ← root_time m hm s, ← hl]
    rw [h1, mul_zero]; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · have := root_time m (k := 2) two_ne_zero s
    push_cast at this
    rw [Prod.ext_iff, e1 h1]
    push_cast
    rw [← this, ← hl]
    rw [h2, mul_zero]; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

theorem char_qp {m : ℕ} (hm : m ≠ 0) :
    Complex.exp (2 * (((Real.pi * ((m : ℝ) + 2) / m : ℝ) : ℂ) * Complex.I) / ((m : ℂ) + 2)) ^ 2 = Complex.exp (((4 * Real.pi / m : ℝ) : ℂ) * Complex.I) ∧
    Complex.exp (2 * (((Real.pi * ((m : ℝ) + 2) / m : ℝ) : ℂ) * Complex.I) / ((m : ℂ) + 2)) ^ m = 1 ∧
    Complex.exp (2 * (((Real.pi * ((m : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I) / ((m : ℂ) + 2)) ^ 2 = 1 ∧
    Complex.exp (2 * (((Real.pi * ((m : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I) / ((m : ℂ) + 2)) ^ m = (-1) ^ m := by
  have hL : (m : ℂ) + 2 ≠ 0 := by have : ((m : ℝ) + 2 : ℝ) ≠ 0 := by positivity
                                  exact_mod_cast this
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e : Complex.exp (2 * (((Real.pi * ((m : ℝ) + 2) / 2 : ℝ) : ℂ) * Complex.I) / ((m : ℂ) + 2)) = -1 := by
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; field_simp
  refine ⟨?_, (root_time m hm _).2 ⟨1, by rw [Int.cast_one, mul_one]⟩, by rw [e]; norm_num, by rw [e]⟩
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp; ring

end Times

section Final
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem R2.exists (hM : IsIrreducible M) (h2 : Fintype.card B = 2) (χ : Bicolouring cs) : ∃ w b, R2 χ w b := by
  obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h2)
  have hall : ∀ k : B, k = i ∨ k = j := fun k => by
    have := Finset.mem_univ k; rw [hu] at this; simpa using this
  have hadj : (coxeterGraph M).Adj i j := by
    have : Nontrivial B := ⟨i, j, hij⟩
    obtain ⟨k, hk⟩ := SimpleGraph.Preconnected.exists_adj_of_nontrivial hM.2.preconnected i
    rcases hall k with rfl | rfl
    · exact absurd hk (SimpleGraph.irrefl _)
    · exact hk
  have hc := F16.Glue.colour_ne_of_adj χ hadj
  cases hi : χ.colour i with
  | false =>
    refine ⟨i, j, hM, hi, ?_, hall⟩
    cases hj : χ.colour j with
    | false => exact absurd (hi.trans hj.symm) hc
    | true => rfl
  | true =>
    refine ⟨j, i, hM, ?_, hi, fun k => (hall k).symm⟩
    cases hj : χ.colour j with
    | false => rfl
    | true => exact absurd (hi.trans hj.symm) hc

variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)
include r

theorem Wt_ind (t : ZMod (χ.order + 2)) : IsInducing (Wt χ w b t) := by
  let g : ℂ × ℂ → TT χ × TT χ := fun u => ((hq cs χ r.irr (lists_cl r t)).symm (fun i => if i = w then u.1.re else u.2.re), (hq cs χ r.irr (lists_cl r t)).symm (fun i => if i = w then u.1.im else u.2.im))
  have hg : Continuous g := by
    refine ((Homeomorph.continuous _).comp (continuous_pi fun i => ?_)).prodMk ((Homeomorph.continuous _).comp (continuous_pi fun i => ?_)) <;> split_ifs <;> fun_prop
  have h : Function.LeftInverse g (Wt χ w b t) := fun z => by
    obtain ⟨a1, a2, a3, a4⟩ := Wt_re (w := w) (b := b) t z
    refine Prod.ext ?_ ?_
    · refine (Homeomorph.symm_apply_eq _).2 (funext fun i => ?_)
      rw [hq_apply]
      rcases r.all i with rfl | rfl
      · rw [if_pos rfl]; exact a1
      · rw [if_neg r.ne.symm]; exact a3
    · refine (Homeomorph.symm_apply_eq _).2 (funext fun i => ?_)
      rw [hq_apply]
      rcases r.all i with rfl | rfl
      · rw [if_pos rfl]; exact a2
      · rw [if_neg r.ne.symm]; exact a4
  exact (h.isEmbedding hg (Wt_cont r t)).isInducing

theorem model {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) : ChartRules (CS χ) χ.order (fun t p => Wt χ w b t p.1) act := by
  have hr := rules r hF
  refine ⟨order_ge r, fun p => (CS_Wt r p.1).1 p.2, fun s t p hs ht => Wt_uniq r hs ht, fun t p p' h => Subtype.ext (Wt_inj r h), fun t u hu => ?_, fun t => (Wt_ind r t).comp IsInducing.subtypeVal,
    fun t p => Wt_flip r t p.1, hr.zero, hr.add, hr.cont, hr.quarter, hr.half, hr.real⟩
  obtain ⟨z, hz⟩ := Wt_surj r t u
  exact ⟨⟨z, (CS_Wt r z).2 ⟨t, by rw [hz]; exact hu⟩⟩, hz⟩

omit r in
theorem Pol_deriv {m : ℕ} (hm : 3 ≤ m) {u : ℂ × ℂ} (hu : (Pol m u).2 ^ 2 ≠ (Pol m u).1 ^ m) :
    ∃ A : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasStrictFDerivAt (Pol m) (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) u := by
  have h0 := eta_ne m
  let Λ : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun u => (Complex.I * (u.1 - eta m * u.2), -Complex.I * (u.1 - (eta m)⁻¹ * u.2))
      map_add' := fun u v => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' := fun l v => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
  have hinj : Function.Injective Λ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : Complex.I * (v.1 - eta m * v.2) = 0 := congrArg Prod.fst hv
    have h2 : -Complex.I * (v.1 - (eta m)⁻¹ * v.2) = 0 := congrArg Prod.snd hv
    have h3 := (mul_eq_zero.1 h1).resolve_left Complex.I_ne_zero
    have h4 := (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 Complex.I_ne_zero)
    have h5 : eta m - (eta m)⁻¹ ≠ 0 := fun h => by
      have := congrArg Complex.im h
      rw [Complex.sub_im, Complex.zero_im] at this
      have a := eta_im hm; have b := eta_inv_im hm; linarith
    have h6 : v.2 = 0 := (mul_eq_zero.1 (show (eta m - (eta m)⁻¹) * v.2 = 0 by linear_combination h4 - h3)).resolve_left h5
    exact Prod.ext (by rw [h6] at h3; simpa using h3) h6
  let Λ' : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := (LinearEquiv.ofInjectiveEndo Λ hinj).toContinuousLinearEquiv
  have hΛ : ∀ v, Λ' v = (Complex.I * (v.1 - eta m * v.2), -Complex.I * (v.1 - (eta m)⁻¹ * v.2)) := fun v => rfl
  obtain ⟨A, hA⟩ := Fi_deriv (m := m) (by omega) (z := Λ' u) (fun h => hu ((Fi_reg m _).2 h))
  refine ⟨Λ'.trans A, ?_⟩
  have h7 : HasStrictFDerivAt (fun v => Λ' v) (Λ' : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) u := Λ'.hasStrictFDerivAt
  exact hA.comp u h7

end Final
end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)

section Period
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)
include r

local notation "h" => χ.order

theorem sin_h : 0 < Real.sin (Real.pi / h) := by
  have h3 : (3 : ℝ) ≤ h := by exact_mod_cast order_ge r
  have hpi := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith))

/-- the labels are `β_n = (sin((n-1)π/m) α_w + sin(nπ/m) α_b)/sin(π/m)` -/
theorem x_coord {n : ℕ} (hn : n ≤ h + 1) : Real.sin (Real.pi / h) * x χ w b n w = Real.sin (((n : ℝ) - 1) * (Real.pi / h)) ∧ Real.sin (Real.pi / h) * x χ w b n b = Real.sin ((n : ℝ) * (Real.pi / h)) := by
  have hne := r.ne
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [x_zero]
    constructor
    · rw [Finsupp.neg_apply, simpleRoot, Finsupp.single_eq_same, Nat.cast_zero, zero_sub, neg_one_mul, Real.sin_neg]; ring
    · rw [Finsupp.neg_apply, simpleRoot, Finsupp.single_eq_of_ne hne.symm]; simp
  | one =>
    rw [x_one]
    constructor
    · rw [simpleRoot, Finsupp.single_eq_of_ne hne]; simp
    · rw [simpleRoot, Finsupp.single_eq_same]; simp
  | more n h1 h2 =>
    obtain ⟨a1, a2⟩ := h1 (by omega)
    obtain ⟨b1, b2⟩ := h2 (by omega)
    have rec1 : ∀ y : ℝ, Real.sin (y + Real.pi / h) = cc h * Real.sin y - Real.sin (y - Real.pi / h) := fun y => by
      unfold cc; rw [Real.sin_add, Real.sin_sub]; ring
    rw [mesh r (by omega)]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
    push_cast at b1 b2 ⊢
    constructor
    · have := rec1 ((n : ℝ) * (Real.pi / h))
      rw [show ((n : ℝ) + 2 - 1) * (Real.pi / h) = n * (Real.pi / h) + Real.pi / h by ring, this, show (n : ℝ) * (Real.pi / h) - Real.pi / h = (n - 1) * (Real.pi / h) by ring, ← a1]
      rw [show ((n : ℝ) + 1 - 1) * (Real.pi / h) = n * (Real.pi / h) by ring] at b1
      linear_combination cc h * b1
    · have := rec1 (((n : ℝ) + 1) * (Real.pi / h))
      rw [show ((n : ℝ) + 2) * (Real.pi / h) = (n + 1) * (Real.pi / h) + Real.pi / h by ring, this, show ((n : ℝ) + 1) * (Real.pi / h) - Real.pi / h = n * (Real.pi / h) by ring, ← a2]
      linear_combination cc h * b2

/-- the positive roots are the labels number `1, …, m` -/
theorem pos_roots (a : B →₀ ℝ) : a ∈ positiveRoots cs ↔ ∃ n < h, a = x χ w b (n + 1) := by
  have h3 := order_ge r
  constructor
  · intro ha
    obtain ⟨t, rfl⟩ := X_surj r ((F16.CpfApi.mem_aPos cs a).2 (Or.inl ha))
    have ht := ZMod.val_lt t
    have hn : ∀ i : B, ¬ IsNonneg (-simpleRoot i : B →₀ ℝ) := fun i h' => by
      have := h' i; rw [Finsupp.neg_apply, simpleRoot, Finsupp.single_eq_same] at this; linarith
    have h0 : t.val ≠ 0 := fun h0 => hn w (by have := ha.2; unfold X at this; rwa [h0, x_zero] at this)
    have h1 : t.val ≠ h + 1 := fun h0 => hn b (by have := ha.2; unfold X at this; rwa [h0, (x_top r).2] at this)
    exact ⟨t.val - 1, by omega, by unfold X; congr 1; omega⟩
  · rintro ⟨n, hn, rfl⟩
    have h1 := x_ap r (n := n + 1) (by omega)
    rcases (F16.CpfApi.mem_aPos cs _).1 h1 with h1 | ⟨i, h1⟩
    · exact h1
    · exfalso
      rcases r.all i with rfl | rfl
      · have h2 := congrArg (levIdx χ) h1
        have h4 : -simpleRoot i = x χ i b 0 := rfl
        rw [levIdx_x r (by omega), h4, levIdx_x r (by omega)] at h2; omega
      · have h2 := congrArg (levIdx χ) h1
        have h4 : -simpleRoot i = x χ w i (h + 1) := (x_top r).2.symm
        rw [levIdx_x r (by omega), h4, levIdx_x r (by omega)] at h2; omega

theorem cos_sum (φ : ℝ) : ∑ n ∈ Finset.range h, Real.cos (φ + 2 * n * (Real.pi / h)) = 0 := by
  have h3 := order_ge r
  have h1 := (eta_prim (h_ne r)).geom_sum_eq_zero (by omega)
  have h2 : ∀ n : ℕ, Real.cos (φ + 2 * n * (Real.pi / h)) = (Complex.exp ((φ : ℂ) * Complex.I) * (eta h ^ 2) ^ n).re := fun n => by
    rw [← Complex.exp_ofReal_mul_I_re]; congr 1
    unfold eta; rw [← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun n _ => h2 n, ← Complex.re_sum, ← Finset.mul_sum, h1, mul_zero, Complex.zero_re]

theorem sums : (∑ n ∈ Finset.range h, Real.sin ((n : ℝ) * (Real.pi / h)) ^ 2 = h / 2) ∧ (∑ n ∈ Finset.range h, Real.sin (((n : ℝ) + 1) * (Real.pi / h)) ^ 2 = h / 2) ∧
    ∑ n ∈ Finset.range h, Real.sin ((n : ℝ) * (Real.pi / h)) * Real.sin (((n : ℝ) + 1) * (Real.pi / h)) = h / 2 * Real.cos (Real.pi / h) := by
  have key : ∀ y z : ℝ, Real.sin y * Real.sin z = (Real.cos (y - z) - Real.cos (y + z)) / 2 := fun y z => by rw [Real.cos_sub, Real.cos_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ n ∈ Finset.range h, Real.sin ((n : ℝ) * (Real.pi / h)) ^ 2 = 1 / 2 - 1 / 2 * Real.cos (0 + 2 * n * (Real.pi / h)) := fun n _ => by
      rw [pow_two, key, sub_self, Real.cos_zero, show (n : ℝ) * (Real.pi / h) + n * (Real.pi / h) = 0 + 2 * n * (Real.pi / h) by ring]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, cos_sum r, Finset.card_range, nsmul_eq_mul]; ring
  · have e : ∀ n ∈ Finset.range h, Real.sin (((n : ℝ) + 1) * (Real.pi / h)) ^ 2 = 1 / 2 - 1 / 2 * Real.cos (2 * (Real.pi / h) + 2 * n * (Real.pi / h)) := fun n _ => by
      rw [pow_two, key, sub_self, Real.cos_zero, show ((n : ℝ) + 1) * (Real.pi / h) + (n + 1) * (Real.pi / h) = 2 * (Real.pi / h) + 2 * n * (Real.pi / h) by ring]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, cos_sum r, Finset.card_range, nsmul_eq_mul]; ring
  · have e : ∀ n ∈ Finset.range h, Real.sin ((n : ℝ) * (Real.pi / h)) * Real.sin (((n : ℝ) + 1) * (Real.pi / h)) = 1 / 2 * Real.cos (Real.pi / h) - 1 / 2 * Real.cos (Real.pi / h + 2 * n * (Real.pi / h)) := fun n _ => by
      rw [key, show (n : ℝ) * (Real.pi / h) - (n + 1) * (Real.pi / h) = -(Real.pi / h) by ring, Real.cos_neg, show (n : ℝ) * (Real.pi / h) + (n + 1) * (Real.pi / h) = Real.pi / h + 2 * n * (Real.pi / h) by ring]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, cos_sum r, Finset.card_range, nsmul_eq_mul]; ring

theorem rt_coord {n : ℕ} (hn : n < h) : ((Real.sin (Real.pi / h) : ℝ) : ℂ) * (rt χ w b (n + 1)).1 = ((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) ∧
    ((Real.sin (Real.pi / h) : ℝ) : ℂ) * (rt χ w b (n + 1)).2 = ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := x_coord r (n := n + 1) (by omega)
  push_cast at h1 h2
  rw [add_sub_cancel_right] at h1
  exact ⟨by unfold rt; dsimp only; exact_mod_cast h1, by unfold rt; dsimp only; exact_mod_cast h2⟩

/-- the positive roots have the norm `1` -/
theorem rt_norm {n : ℕ} (hn : n < h) : Bc h (rt χ w b (n + 1)) (rt χ w b (n + 1)) = 1 := by
  obtain ⟨h1, h2⟩ := rt_coord r hn
  have hs : ((Real.sin (Real.pi / h) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sin_h r).ne'
  have key : ∀ y x : ℝ, Real.sin y ^ 2 + Real.sin (y + x) ^ 2 - 2 * Real.cos x * (Real.sin y * Real.sin (y + x)) = Real.sin x ^ 2 := fun y x => by
    rw [Real.sin_add]
    linear_combination -(Real.sin y ^ 2) * Real.sin_sq_add_cos_sq x + Real.sin x ^ 2 * Real.sin_sq_add_cos_sq y
  have k1 := key ((n : ℝ) * (Real.pi / h)) (Real.pi / h)
  rw [show (n : ℝ) * (Real.pi / h) + Real.pi / h = (n + 1) * (Real.pi / h) by ring] at k1
  have k2 : ((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) ^ 2 + ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ) ^ 2 - (cc h : ℂ) * (((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) * ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ)) =
      ((Real.sin (Real.pi / h) : ℝ) : ℂ) ^ 2 := by unfold cc; exact_mod_cast k1
  rw [← h1, ← h2] at k2
  refine mul_left_cancel₀ (pow_ne_zero 2 hs) ?_
  unfold Bc
  linear_combination k2

/-- `∑_H B(β_H, η) β_H = (m/2) η` -/
theorem sum_roots (η : ℂ × ℂ) : ∑ n ∈ Finset.range h, Bc h (rt χ w b (n + 1)) η • rt χ w b (n + 1) = ((h : ℂ) / 2) • η := by
  set s : ℂ := ((Real.sin (Real.pi / h) : ℝ) : ℂ) with hsdef
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.2 (sin_h r).ne'
  obtain ⟨a1, a2, a3⟩ := sums r
  have c1 : ∑ n ∈ Finset.range h, ((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) ^ 2 = (h : ℂ) / 2 := by have := congrArg ((↑) : ℝ → ℂ) a1; push_cast at this ⊢; exact this
  have c2 : ∑ n ∈ Finset.range h, ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ) ^ 2 = (h : ℂ) / 2 := by have := congrArg ((↑) : ℝ → ℂ) a2; push_cast at this ⊢; exact this
  have c3 : ∑ n ∈ Finset.range h, ((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) * ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ) = (h : ℂ) / 2 * ((Real.cos (Real.pi / h) : ℝ) : ℂ) := by
    have := congrArg ((↑) : ℝ → ℂ) a3; push_cast at this ⊢; exact this
  have hcc : (cc h : ℂ) = 2 * ((Real.cos (Real.pi / h) : ℝ) : ℂ) := by unfold cc; push_cast; ring
  have hsc : s ^ 2 + ((Real.cos (Real.pi / h) : ℝ) : ℂ) ^ 2 = 1 := by rw [hsdef]; exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi / h)
  set C : ℂ := ((Real.cos (Real.pi / h) : ℝ) : ℂ)
  have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine mul_left_cancel₀ h0 ?_
    rw [Finset.mul_sum]
    have e : ∀ n ∈ Finset.range h, s ^ 2 * (Bc h (rt χ w b (n + 1)) η • rt χ w b (n + 1)).1 = (η.1 - C * η.2) * ((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) ^ 2 +
        (η.2 - C * η.1) * (((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) * ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ)) := fun n hn => by
      obtain ⟨h1, h2⟩ := rt_coord r (Finset.mem_range.1 hn)
      rw [← h1, ← h2, Prod.smul_fst, smul_eq_mul]; unfold Bc; rw [hcc]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c1, c3, Prod.smul_fst, smul_eq_mul]
    linear_combination -((h : ℂ) / 2 * η.1) * hsc
  · rw [Prod.snd_sum]
    refine mul_left_cancel₀ h0 ?_
    rw [Finset.mul_sum]
    have e : ∀ n ∈ Finset.range h, s ^ 2 * (Bc h (rt χ w b (n + 1)) η • rt χ w b (n + 1)).2 = (η.2 - C * η.1) * ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ) ^ 2 +
        (η.1 - C * η.2) * (((Real.sin ((n : ℝ) * (Real.pi / h)) : ℝ) : ℂ) * ((Real.sin (((n : ℝ) + 1) * (Real.pi / h)) : ℝ) : ℂ)) := fun n hn => by
      obtain ⟨h1, h2⟩ := rt_coord r (Finset.mem_range.1 hn)
      rw [← h1, ← h2, Prod.smul_snd, smul_eq_mul]; unfold Bc; rw [hcc]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c2, c3, Prod.smul_snd, smul_eq_mul]
    linear_combination -((h : ℂ) / 2 * η.2) * hsc

/-- the first derivatives of a solution satisfy the Euler equation of the degree `ν m` -/
theorem period_deg {ν : ℂ} {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hz : ∀ n < h, Bc h (rt χ w b (n + 1)) z ≠ 0) (hf : Period χ w b ν f z) (η : ℂ × ℂ) :
    fderiv ℂ (fun y => fderiv ℂ f y η) z z = ν * h * fderiv ℂ f z η := by
  rw [hf z η]
  have e : ∀ n ∈ Finset.range h, Bc h (rt χ w b (n + 1)) z * Bc h (rt χ w b (n + 1)) η / Bc h (rt χ w b (n + 1)) z * fderiv ℂ f z (rt χ w b (n + 1)) =
      fderiv ℂ f z (Bc h (rt χ w b (n + 1)) η • rt χ w b (n + 1)) := fun n hn => by
    rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (hz n (Finset.mem_range.1 hn))]
  rw [Finset.sum_congr rfl e, ← map_sum, sum_roots r, map_smul, smul_eq_mul]
  ring

/-- the logarithmic derivative of the Jacobian of two solutions is `2ν` times the logarithmic derivative of the product of the roots -/
theorem period_jac {ν : ℂ} {f g : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : Period χ w b ν f z) (hg : Period χ w b ν g z)
    (df : ∀ η, DifferentiableAt ℂ (fun y => fderiv ℂ f y η) z) (dg : ∀ η, DifferentiableAt ℂ (fun y => fderiv ℂ g y η) z) (ξ : ℂ × ℂ) :
    fderiv ℂ (fun y => fderiv ℂ f y (1, 0) * fderiv ℂ g y (0, 1) - fderiv ℂ f y (0, 1) * fderiv ℂ g y (1, 0)) z ξ =
      2 * ν * (∑ n ∈ Finset.range h, Bc h (rt χ w b (n + 1)) ξ / Bc h (rt χ w b (n + 1)) z) * (fderiv ℂ f z (1, 0) * fderiv ℂ g z (0, 1) - fderiv ℂ f z (0, 1) * fderiv ℂ g z (1, 0)) := by
  have h1 := (((df (1, 0)).hasFDerivAt.mul (dg (0, 1)).hasFDerivAt).sub ((df (0, 1)).hasFDerivAt.mul (dg (1, 0)).hasFDerivAt)).fderiv
  have h2 : fderiv ℂ (fun y => fderiv ℂ f y (1, 0) * fderiv ℂ g y (0, 1) - fderiv ℂ f y (0, 1) * fderiv ℂ g y (1, 0)) z ξ =
      fderiv ℂ f z (1, 0) * fderiv ℂ (fun y => fderiv ℂ g y (0, 1)) z ξ + fderiv ℂ g z (0, 1) * fderiv ℂ (fun y => fderiv ℂ f y (1, 0)) z ξ -
        (fderiv ℂ f z (0, 1) * fderiv ℂ (fun y => fderiv ℂ g y (1, 0)) z ξ + fderiv ℂ g z (1, 0) * fderiv ℂ (fun y => fderiv ℂ f y (0, 1)) z ξ) := by
    have := congrArg (fun A : (ℂ × ℂ) →L[ℂ] ℂ => A ξ) h1
    exact this
  rw [h2, hf ξ (1, 0), hf ξ (0, 1), hg ξ (1, 0), hg ξ (0, 1)]
  have hsplit : ∀ (k : ℂ × ℂ → ℂ) (v : ℂ × ℂ), fderiv ℂ k z v = v.1 * fderiv ℂ k z (1, 0) + v.2 * fderiv ℂ k z (0, 1) := fun k v => by
    conv_lhs => rw [show v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) from Prod.ext (by simp) (by simp)]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e : ∀ n ∈ Finset.range h, Bc h (rt χ w b (n + 1)) ξ / Bc h (rt χ w b (n + 1)) z = Bc h (rt χ w b (n + 1)) ξ / Bc h (rt χ w b (n + 1)) z *
      Bc h (rt χ w b (n + 1)) (rt χ w b (n + 1)) := fun n hn => by rw [rt_norm r (Finset.mem_range.1 hn), mul_one]
  rw [Finset.sum_congr rfl e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hsplit f (rt χ w b (n + 1)), hsplit g (rt χ w b (n + 1))]
  unfold Bc
  ring

/-- the system says `∂_ξ ∂_η f = 2ν (df)(A_z(ξ) η)` -/
theorem period_iff (ν : ℂ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : Period χ w b ν f z ↔ ∀ ξ η : ℂ × ℂ, fderiv ℂ (fun y => fderiv ℂ f y η) z ξ = 2 * ν * fderiv ℂ f z (Cn χ w b z ξ η) := by
  unfold Period
  refine forall_congr' fun ξ => forall_congr' fun η => ?_
  have e : fderiv ℂ f z (Cn χ w b z ξ η) = ∑ n ∈ Finset.range χ.order, Bc χ.order (rt χ w b (n + 1)) ξ * Bc χ.order (rt χ w b (n + 1)) η / Bc χ.order (rt χ w b (n + 1)) z * fderiv ℂ f z (rt χ w b (n + 1)) := by
    unfold Cn
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [e]

/-- the connection is flat: the endomorphisms `A_z(ξ)` and `A_z(η)` commute -/
theorem flat {z : ℂ × ℂ} (hz : ∀ n < h, Bc h (rt χ w b (n + 1)) z ≠ 0) (ξ η v : ℂ × ℂ) : Cn χ w b z ξ (Cn χ w b z η v) = Cn χ w b z η (Cn χ w b z ξ v) := by
  have lin1 : ∀ (s t : ℂ) (a b' c : ℂ × ℂ), Cn χ w b z (s • a + t • b') c = s • Cn χ w b z a c + t • Cn χ w b z b' c := fun s t a b' c => by
    unfold Cn
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul s, smul_smul t, ← add_smul]; congr 1
    unfold Bc; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have lin2 : ∀ (s t : ℂ) (a b' c : ℂ × ℂ), Cn χ w b z c (s • a + t • b') = s • Cn χ w b z c a + t • Cn χ w b z c b' := fun s t a b' c => by
    unfold Cn
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_comm s, smul_comm t, ← smul_add, smul_smul s, smul_smul t, ← add_smul]; congr 2
    unfold Bc; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hz1 : ∀ c, Cn χ w b z z c = ((h : ℂ) / 2) • c := fun c => by
    rw [← sum_roots r c]; unfold Cn
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [div_self (hz n (Finset.mem_range.1 hn)), one_smul]
  have hzz : ∀ a, Cn χ w b z a (Cn χ w b z z v) = Cn χ w b z z (Cn χ w b z a v) := fun a => by
    rw [hz1, hz1]
    have := lin2 ((h : ℂ) / 2) 0 v 0 a
    rwa [zero_smul, zero_smul, add_zero, add_zero] at this
  by_cases h0 : ξ.1 * z.2 - ξ.2 * z.1 = 0
  · -- `ξ` is a multiple of `z`
    have hz0 : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      have h3 := order_ge r
      exact hz 0 (by omega) (by unfold Bc; rw [hc.1, hc.2]; ring)
    obtain ⟨s, hs⟩ : ∃ s : ℂ, ξ = s • z + (0 : ℂ) • z := by
      rcases hz0 with h1 | h1
      · exact ⟨ξ.1 / z.1, by rw [zero_smul, add_zero]; refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp; linear_combination -h0⟩
      · exact ⟨ξ.2 / z.2, by rw [zero_smul, add_zero]; refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp; linear_combination h0⟩
    rw [hs, lin1, lin1, lin2, hzz]
  · obtain ⟨s, t, hs⟩ : ∃ s t : ℂ, η = s • z + t • ξ := by
      refine ⟨(ξ.1 * η.2 - ξ.2 * η.1) / (ξ.1 * z.2 - ξ.2 * z.1), (η.1 * z.2 - η.2 * z.1) / (ξ.1 * z.2 - ξ.2 * z.1), Prod.ext ?_ ?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
    rw [hs, lin1, lin1, lin2, hzz]

end Period
end CLRANK2

namespace CLRANK2

open Topology Filter

/-! ### the matrices -/

theorem om_K (c : ℂ) (u v : ℂ × ℂ) : om (Keq c u) (Keq c v) = om u v := by rw [Keq_apply, Keq_apply]; unfold om; ring
theorem om_S (u v : ℂ × ℂ) : om (Seq u) (Seq v) = om u v := by rw [Seq_apply, Seq_apply]; unfold om; ring

theorem om_mS (m : ℕ) (j : ℝ) (k : ℤ) (u v : ℂ × ℂ) : om ((mS m j ^ k) u) ((mS m j ^ k) v) = om u v := by
  have h1 : ∀ u v, om (mS m j u) (mS m j v) = om u v := fun u v => by
    unfold mS; split_ifs
    · exact om_K _ _ _
    · exact om_S _ _
    · rw [LinearEquiv.neg_apply, LinearEquiv.neg_apply]; unfold om; simp
  induction k generalizing u v with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, h1]
  | pred n ih =>
    rw [zpow_sub_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
    have h := h1 ((mS m j)⁻¹ u) ((mS m j)⁻¹ v)
    rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel, le_one, le_one] at h
    exact h.symm

theorem Seq_sq (u : ℂ × ℂ) : Seq (Seq u) = -u := by rw [Seq_apply, Seq_apply]; rfl

/-- one turn around an end: `(a, b) ↦ (a, b + c a)`, so the ratio `u` goes to `u + c` -/
theorem Seq_K (c : ℂ) (u : ℂ × ℂ) : Seq (Keq c u) = (u.1, u.2 + c * u.1) := by rw [Keq_apply, Seq_apply]; dsimp only; rw [neg_neg]

theorem K_pow_m {m : ℕ} (hm : 3 ≤ m) (u : ℂ × ℂ) : (Keq (cc m) ^ m) u = -u := by
  have h0 := eta_ne m
  have hmc : (m : ℂ) ≠ 0 := by have : m ≠ 0 := by omega
                               exact_mod_cast this
  have h1 : eta m ^ m = -1 := by
    unfold eta; rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1; push_cast; field_simp
  refine K_ext hm ?_ ?_
  · have := K_form h0 (eta_cc m) (m : ℤ) u
    rw [zpow_natCast, zpow_natCast, h1] at this
    rw [this, Prod.fst_neg, Prod.snd_neg]; ring
  · have := K_form (inv_ne_zero h0) (c := (cc m : ℂ)) (by rw [eta_cc, inv_inv, add_comm]) (m : ℤ) u
    rw [zpow_natCast, zpow_natCast, inv_pow, h1] at this
    rw [this, Prod.fst_neg, Prod.snd_neg]; norm_num; ring

/-! ### the number of the ends -/

theorem sin_low {m : ℕ} (hm : 3 ≤ m) {k : ℤ} (hk : ¬ (m : ℤ) ∣ k) : Real.sin (Real.pi / m) ≤ |Real.sin (k * (Real.pi / m))| := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < Real.pi / m := by positivity
  have hmx : (m : ℝ) * (Real.pi / m) = Real.pi := by field_simp
  set q := k / (m : ℤ) with hq
  set r := k % (m : ℤ) with hr
  have e : k = q * m + r := by have := Int.mul_ediv_add_emod k m; rw [hq, hr]; linarith
  have r0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have r1 : r < m := Int.emod_lt_of_pos _ (by omega)
  have r2 : r ≠ 0 := fun h => hk (Int.dvd_of_emod_eq_zero h)
  have r3 : (1 : ℝ) ≤ r := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
  have r4 : (r : ℝ) + 1 ≤ m := by exact_mod_cast r1
  have e1 : (k : ℝ) * (Real.pi / m) = r * (Real.pi / m) + q * Real.pi := by rw [e]; push_cast; linear_combination (q : ℝ) * hmx
  rw [e1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  refine le_trans ?_ (le_abs_self _)
  rw [← sub_nonneg, Real.sin_sub_sin]
  have a1 : 0 ≤ Real.sin ((r * (Real.pi / m) - Real.pi / m) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have a2 : 0 ≤ Real.cos ((r * (Real.pi / m) + Real.pi / m) / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  positivity

theorem Seq_zpow (k : ℤ) (u : ℂ × ℂ) (hk : k % 2 = 1) : ‖((Seq ^ k) u).1‖ = ‖u.2‖ ∧ ‖((Seq ^ k) u).2‖ = ‖u.1‖ := by
  have h2 : ∀ (n : ℤ) (u : ℂ × ℂ), (Seq ^ (2 * n)) u = u ∨ (Seq ^ (2 * n)) u = -u := fun n u => by
    have e : Seq ^ (2 : ℤ) = LinearEquiv.neg ℂ := LinearEquiv.ext fun u => by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two, LinearEquiv.mul_apply, Seq_sq]; rfl
    rw [zpow_mul, e]; exact neg_zpow_apply n u
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
  rw [zpow_add_one, LinearEquiv.mul_apply]
  rcases h2 n (Seq u) with h | h <;> rw [h, Seq_apply] <;> simp

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

/-- the time `iπq` carries the end `t + 2q` to the end `t` -/
theorem end_shift (q : ℤ) (t : ZMod (m + 2)) (R : ℝ) (p : S) : act (((q * Real.pi : ℝ) : ℂ) * Complex.I) p ∈ endSet W t R ↔ p ∈ endSet W (t + ((2 * q : ℤ) : ZMod (m + 2))) R := by
  unfold endSet; simp only [Set.mem_setOf_eq, act_pi H]

/-- the ends `t` and `t'` are different if `t' - t` is not a multiple of `2` modulo `m + 2` -/
theorem end_disj : ∃ R > 0, ∀ t t' : ZMod (m + 2), (∃ p ∈ endSet W t R, ∃ s, act s p ∈ endSet W t' R) → ∃ n : ℤ, t' = t + ((2 * n : ℤ) : ZMod (m + 2)) := by
  have hm := H.hm
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set s1 := Real.sin (Real.pi / m) with hs1
  have hs : 0 < s1 := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith))
  have hs' : s1 ≤ 1 := Real.sin_le_one _
  refine ⟨3 / s1, by positivity, fun t t' ⟨p, ⟨hp, h1⟩, s, hp', h2⟩ => ?_⟩
  obtain ⟨k, l, h4, h5⟩ := (orbit_iff H hp hp').1 ⟨s, rfl⟩
  have hR : 3 ≤ 3 / s1 := by rw [le_div_iff₀ hs]; nlinarith
  have hRs : 3 / s1 * s1 = 3 := div_mul_cancel₀ _ hs.ne'
  set R := 3 / s1
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
    exact ⟨n * dS (J (W t p)), by rw [h4]; congr 2; ring⟩
  set u := W t p with hu
  have hl : 0 < ‖l‖ := by
    rw [norm_pos_iff]; rintro rfl
    rw [zero_smul] at h5; exact (HH2_ne hp').1 (by rw [h5]; rfl)
  rw [h5] at h2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul] at h2
  have h6 : R * ‖((mS m (J u) ^ k) u).1‖ < ‖((mS m (J u) ^ k) u).2‖ := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hl.le
    linarith
  have ha := norm_nonneg u.1
  have hb := norm_nonneg u.2
  rcases lt_trichotomy (J u) 0 with hJ | hJ | hJ
  · have hd : dS (J u) = 1 := if_pos hJ
    have hM : mS m (J u) = Keq (cc m) := if_pos hJ
    rw [hd, mul_one] at h4
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · exfalso
      rw [hM] at h6
      have hdv : ¬ (m : ℤ) ∣ k := fun ⟨c, hc⟩ => by
        have : k % 2 = 0 := by rw [hc, Int.mul_emod, show (m : ℤ) % 2 = 0 by omega]; simp
        omega
      have h7 := sin_low hm hdv
      have h8 := K_pow_mem hm k u
      have h9 := congrArg (fun v : ℂ × ℂ => ‖v.1‖) h8
      have h10 := congrArg (fun v : ℂ × ℂ => ‖v.2‖) h8
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h9 h10
      rw [← hs1, abs_of_pos hs] at h9 h10
      have b1 : s1 * ‖u.2‖ - ‖u.1‖ ≤ s1 * ‖((Keq (cc m) ^ k) u).1‖ := by
        rw [h9]
        have c1 := norm_sub_le_norm_add (((Real.sin (k * (Real.pi / m)) : ℝ) : ℂ) * u.2) (((Real.sin ((k + 1) * (Real.pi / m)) : ℝ) : ℂ) * u.1)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_comm (((Real.sin (k * (Real.pi / m)) : ℝ) : ℂ) * u.2)] at c1
        have c2 := mul_le_mul_of_nonneg_right h7 hb
        have c3 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ((k + 1) * (Real.pi / m))) ha
        linarith
      have b2 : s1 * ‖((Keq (cc m) ^ k) u).2‖ ≤ ‖u.1‖ + ‖u.2‖ := by
        rw [h10]
        have c1 := norm_sub_le (-(((Real.sin (k * (Real.pi / m)) : ℝ) : ℂ) * u.1)) (((Real.sin ((k - 1) * (Real.pi / m)) : ℝ) : ℂ) * u.2)
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at c1
        have c2 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (k * (Real.pi / m))) ha
        have c3 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ((k - 1) * (Real.pi / m))) hb
        linarith
      have b3 := mul_lt_mul_of_pos_left h6 hs
      have b4 : R * (s1 * ‖u.2‖ - ‖u.1‖) ≤ R * (s1 * ‖((Keq (cc m) ^ k) u).1‖) := mul_le_mul_of_nonneg_left b1 (by linarith)
      have b5 : R * (s1 * ‖u.2‖ - ‖u.1‖) = 3 * ‖u.2‖ - R * ‖u.1‖ := by linear_combination ‖u.2‖ * hRs
      have b6 : 3 * ‖u.1‖ ≤ R * ‖u.1‖ := mul_le_mul_of_nonneg_right hR ha
      nlinarith
    · obtain ⟨n, hn⟩ : ∃ n, k + ((m : ℤ) + 2) = 2 * n := ⟨(k + (m + 2)) / 2, by omega⟩
      refine ⟨n, ?_⟩
      rw [h4, ← hn, Int.cast_add k, show (((m : ℤ) + 2 : ℤ) : ZMod (m + 2)) = 0 by have := ZMod.natCast_self (m + 2); push_cast at this ⊢; exact this, add_zero]
  · refine ⟨-k, ?_⟩
    rw [h4, hJ]; congr 2; simp [dS]; ring
  · exfalso
    have hM : mS m (J u) = Seq := by unfold mS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
    rw [hM, (Seq_zpow k u hk).1, (Seq_zpow k u hk).2] at h6
    have b6 : 3 * ‖u.1‖ ≤ R * ‖u.1‖ := mul_le_mul_of_nonneg_right hR ha
    have b7 : 3 * ‖u.2‖ ≤ R * ‖u.2‖ := mul_le_mul_of_nonneg_right hR hb
    linarith

end CLRANK2

namespace CLRANK2

open CLCHART
open Topology Filter

/-! ### the orbits outside the ends -/

theorem eta_zpow (m : ℕ) (k : ℤ) : eta m ^ k = Complex.exp (((k * (Real.pi / m) : ℝ) : ℂ) * Complex.I) := by
  unfold eta; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem eta_norm (m : ℕ) : ‖eta m‖ = 1 := by unfold eta; rw [Complex.norm_exp_ofReal_mul_I]

theorem pl_norm (ρ α : ℝ) : ‖pl ρ α‖ = |ρ| := by unfold pl; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- For `Im u < 0` one of the iterates `K^k w` has the angle between the coordinates at most `π - π/m`. -/
theorem turn {m : ℕ} (hm : 3 ≤ m) {u : ℂ × ℂ} (hu : J u < 0) : ∃ k : ℤ, ∃ v, v = (Keq (cc m) ^ k) u ∧
    0 ≤ Real.sin (Real.pi / m) * (v.2.re * v.1.re + v.2.im * v.1.im) - Real.cos (Real.pi / m) * J v := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < Real.pi / m := by positivity
  have hx' : Real.pi / m ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) h3
  set S := Real.sin (Real.pi / m) with hS
  set C := Real.cos (Real.pi / m) with hC
  have hS0 : 0 < S := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hC0 : 0 ≤ C := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set P0 := eta m * u.1 + u.2 with hP0
  set M0 := (eta m)⁻¹ * u.1 + u.2 with hM0
  set z := M0 * (starRingEnd ℂ) P0 with hz
  set k : ℤ := ⌈z.arg * m / (2 * Real.pi)⌉ with hk
  refine ⟨k, _, rfl, ?_⟩
  set v := (Keq (cc m) ^ k) u with hv
  have hJ : J v < 0 := by
    have h1 := J_zpow m (-1) k u
    have h2 : mS m (-1) = Keq (cc m) := by unfold mS; rw [if_pos (by norm_num)]
    rw [h2] at h1; rw [hv, h1]; exact hu
  have e1 : eta m * v.1 + v.2 = eta m ^ k * P0 := K_form (eta_ne m) (eta_cc m) k u
  have e2 : (eta m)⁻¹ * v.1 + v.2 = (eta m)⁻¹ ^ k * M0 := K_form (inv_ne_zero (eta_ne m)) (by rw [inv_inv, add_comm]; exact eta_cc m) k u
  set y := z.arg + (1 - 2 * k) * (Real.pi / m) with hy
  have hy1 : |y| ≤ Real.pi / m := by
    have g1 := Int.le_ceil (z.arg * m / (2 * Real.pi))
    have g2 := Int.ceil_lt_add_one (z.arg * m / (2 * Real.pi))
    rw [← hk] at g1 g2
    have g3 : z.arg * m / (2 * Real.pi) * (2 * (Real.pi / m)) = z.arg := by field_simp
    have g4 := mul_le_mul_of_nonneg_right g1 (by positivity : (0 : ℝ) ≤ 2 * (Real.pi / m))
    have g5 := mul_lt_mul_of_pos_right g2 (by positivity : (0 : ℝ) < 2 * (Real.pi / m))
    rw [g3] at g4; rw [add_mul, g3] at g5
    rw [abs_le]; constructor <;> rw [hy] <;> linarith
  have hy2 : C ≤ Real.cos y := by
    rw [hC, ← Real.cos_abs y]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hy1
  have e3 : eta m * ((eta m)⁻¹ * v.1 + v.2) * (starRingEnd ℂ) (eta m * v.1 + v.2) = pl ‖z‖ y := by
    rw [e1, e2, map_mul, eta_zpow, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inv_zpow, eta_zpow, ← Complex.exp_neg]
    have h1 : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
    have h2 : eta m = Complex.exp (((Real.pi / m : ℝ) : ℂ) * Complex.I) := rfl
    calc _ = z * (eta m * Complex.exp (-(((k * (Real.pi / m) : ℝ) : ℂ) * Complex.I)) * Complex.exp (((k * (Real.pi / m) : ℝ) : ℂ) * -Complex.I)) := by rw [hz]; ring
      _ = _ := by
        rw [h1, h2, ← Complex.exp_add, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
        rw [← h1]; unfold pl; congr 2; rw [hy]; push_cast; ring
  have e4 : ‖z‖ = ‖(eta m)⁻¹ * v.1 + v.2‖ * ‖eta m * v.1 + v.2‖ := by
    have h1 := congrArg norm e3
    rw [norm_mul, norm_mul, RCLike.norm_conj, eta_norm, one_mul] at h1
    rw [h1, pl_norm, abs_norm]
  have er : (eta m).re = C := by unfold eta; rw [Complex.exp_ofReal_mul_I_re]
  have ei : (eta m).im = S := by unfold eta; rw [Complex.exp_ofReal_mul_I_im]
  have ir : ((eta m)⁻¹).re = C := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq, eta_norm, er]; norm_num
  have ii : ((eta m)⁻¹).im = -S := by rw [Complex.inv_im, Complex.normSq_eq_norm_sq, eta_norm, ei]; norm_num
  set p := ‖eta m * v.1 + v.2‖ with hp
  set q := ‖(eta m)⁻¹ * v.1 + v.2‖ with hq
  set D := v.2.re * v.1.re + v.2.im * v.1.im with hD
  set n := v.1.re ^ 2 + v.1.im ^ 2 + v.2.re ^ 2 + v.2.im ^ 2 with hn
  have f1 : p ^ 2 = n + 2 * (C * D + S * J v) := by
    rw [hp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, er, ei]
    rw [hn, hD]; unfold J; linear_combination (v.1.re ^ 2 + v.1.im ^ 2) * hSC
  have f2 : q ^ 2 = n + 2 * (C * D - S * J v) := by
    rw [hq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ir, ii]
    rw [hn, hD]; unfold J; linear_combination (v.1.re ^ 2 + v.1.im ^ 2) * hSC
  have f3 : C * n + 2 * D = q * p * Real.cos y := by
    have h1 := congrArg Complex.re e3
    rw [pl_re, e4] at h1
    rw [← h1]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, er, ei, ir, ii]
    rw [hn, hD]; linear_combination (-(C * (v.1.re ^ 2 + v.1.im ^ 2)) - 2 * (v.2.re * v.1.re + v.2.im * v.1.im)) * hSC
  have p0 : 0 ≤ p := norm_nonneg _
  have q0 : 0 ≤ q := norm_nonneg _
  have pq : p ≤ q := by
    have : p ^ 2 ≤ q ^ 2 := by nlinarith [mul_neg_of_pos_of_neg hS0 hJ]
    exact (sq_le_sq₀ p0 q0).1 this
  have f4 : C * (q * p) ≤ C * n + 2 * D := by rw [f3, mul_comm C]; exact mul_le_mul_of_nonneg_left hy2 (mul_nonneg q0 p0)
  have f5 : 0 ≤ S * (S * D - C * J v) := by
    have g1 : 0 ≤ C * (p * (q - p)) := mul_nonneg hC0 (mul_nonneg p0 (sub_nonneg.2 pq))
    have g2 : 2 * (S * (S * D - C * J v)) = 2 * D * (S ^ 2 + C ^ 2) - 2 * C ^ 2 * D - 2 * C * S * J v := by ring
    rw [hSC] at g2
    have g3 : C * p ^ 2 = C * (n + 2 * (C * D + S * J v)) := by rw [f1]
    have g5 : 2 * (S * (S * D - C * J v)) - C * (p * (q - p)) = (C * n + 2 * D - C * (q * p)) := by rw [g2]; linear_combination g3
    linarith
  exact (mul_nonneg_iff_of_pos_left hS0).1 f5

/-- the normal form for `Im u < 0` -/
theorem nrm_neg {m : ℕ} (hm : 3 ≤ m) {v : ℂ × ℂ} (hJ : J v < 0) (h : 0 ≤ Real.sin (Real.pi / m) * (v.2.re * v.1.re + v.2.im * v.1.im) - Real.cos (Real.pi / m) * J v) :
    ∃ l : ℂ, ∃ r : ℝ, 0 < r ∧ ∃ ψ ∈ Set.Icc 0 (Real.pi - Real.pi / m), l • v = (pl 1 ψ, (r : ℂ)) := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < Real.pi / m := by positivity
  have hx' : Real.pi / m < Real.pi := div_lt_self hpi (by linarith)
  have h1 : v.1 ≠ 0 := fun h => by unfold J at hJ; rw [h] at hJ; simp at hJ
  have h2 : v.2 ≠ 0 := fun h => by unfold J at hJ; rw [h] at hJ; simp at hJ
  set x := v.1 / v.2 with hx0
  have x0 : x ≠ 0 := div_ne_zero h1 h2
  have n0 : 0 < Complex.normSq v.2 := Complex.normSq_pos.2 h2
  have xr : x.re = (v.2.re * v.1.re + v.2.im * v.1.im) / Complex.normSq v.2 := by rw [hx0, Complex.div_re]; ring
  have xi : x.im = -J v / Complex.normSq v.2 := by rw [hx0, Complex.div_im]; unfold J; ring
  have x1 : 0 < x.im := by rw [xi]; exact div_pos (neg_pos.2 hJ) n0
  have a0 : 0 < x.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 x1.le) fun h => by
    have := (Complex.arg_eq_zero_iff.1 h.symm).2; exact x1.ne' this
  have a1 : x.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun h => x1.ne' (Complex.arg_eq_pi_iff.1 h).2
  have x2 : x = pl ‖x‖ x.arg := (Complex.norm_mul_exp_arg_mul_I x).symm
  have xn : 0 < ‖x‖ := norm_pos_iff.2 x0
  have hs : 0 ≤ Real.sin (x.arg + Real.pi / m) := by
    have g1 : ‖x‖ * Real.sin (x.arg + Real.pi / m) = (Real.sin (Real.pi / m) * (v.2.re * v.1.re + v.2.im * v.1.im) - Real.cos (Real.pi / m) * J v) / Complex.normSq v.2 := by
      have g2 := congrArg Complex.re x2
      have g3 := congrArg Complex.im x2
      rw [pl_re, xr] at g2; rw [pl_im, xi] at g3
      rw [Real.sin_add, mul_add, ← mul_assoc, ← mul_assoc, ← g2, ← g3]; ring
    exact (mul_nonneg_iff_of_pos_left xn).1 (g1 ▸ div_nonneg h n0.le)
  refine ⟨(‖x‖⁻¹ : ℝ) / v.2, ‖x‖⁻¹, inv_pos.2 xn, x.arg, ⟨a0.le, ?_⟩, ?_⟩
  · by_contra hc
    push Not at hc
    have : Real.sin (x.arg + Real.pi / m) < 0 := by
      rw [← Real.sin_sub_two_pi]; exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    linarith
  · refine Prod.ext ?_ ?_
    · show ((‖x‖⁻¹ : ℝ) : ℂ) / v.2 * v.1 = _
      have : ((‖x‖⁻¹ : ℝ) : ℂ) / v.2 * v.1 = ((‖x‖⁻¹ : ℝ) : ℂ) * x := by rw [hx0]; ring
      rw [this]; nth_rw 2 [x2]; unfold pl; rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ xn.ne']
    · show ((‖x‖⁻¹ : ℝ) : ℂ) / v.2 * v.2 = _
      exact div_mul_cancel₀ _ h2

/-- the normal form for `Im u > 0` and `u > 0` -/
theorem norm_pos' {v : ℂ × ℂ} (h1 : v.1 ≠ 0) (h2 : v.2 ≠ 0) : v.1⁻¹ • v = (1, pl ‖v.2 / v.1‖ (v.2 / v.1).arg) := by
  refine Prod.ext (inv_mul_cancel₀ h1) ?_
  show v.1⁻¹ * v.2 = _
  unfold pl; rw [Complex.norm_mul_exp_arg_mul_I]; ring

/-- the compact set of coordinates -/
noncomputable def Cp (m : ℕ) (R : ℝ) : Set (ℂ × ℂ) :=
  ((fun z : ℝ × ℝ => ((1 : ℂ), pl z.1 z.2)) '' (Set.Icc R⁻¹ R ×ˢ Set.Icc 0 (Real.pi - Real.pi / m))) ∪ ((fun z : ℝ × ℝ => (pl 1 z.2, (z.1 : ℂ))) '' (Set.Icc R⁻¹ R ×ˢ Set.Icc 0 (Real.pi - Real.pi / m)))

theorem Cp_cpt (m : ℕ) (R : ℝ) : IsCompact (Cp m R) := by
  refine ((isCompact_Icc.prod isCompact_Icc).image ?_).union ((isCompact_Icc.prod isCompact_Icc).image ?_) <;> unfold pl <;> fun_prop

theorem Cp_sub {m : ℕ} (hm : 3 ≤ m) {R : ℝ} (hR : 0 < R) : Cp m R ⊆ HH2 := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < Real.pi / m := by positivity
  have hR' := inv_pos.2 hR
  have o1 : (1 : ℂ) ∈ Hhalf := mem_H.2 (Or.inr ⟨by simp, by simp⟩)
  rintro _ (⟨⟨r, φ⟩, ⟨a, b⟩, rfl⟩ | ⟨⟨r, φ⟩, ⟨a, b⟩, rfl⟩)
  · exact ⟨o1, pl_mem (hR'.trans_le a.1) b.1 (by linarith [b.2])⟩
  · refine ⟨pl_mem one_pos b.1 (by linarith [b.2]), ?_⟩
    have := pl_mem (hR'.trans_le a.1) le_rfl hpi
    rwa [pl_zero] at this

section Core
variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

theorem reach {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) (k : ℤ) (l : ℂ) (h : l • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2) :
    ∃ s, W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act s p) = l • (mS m (J (W t p)) ^ k) (W t p) := by
  obtain ⟨p', hp'⟩ := H.surj (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h
  obtain ⟨s, hs⟩ := (orbit_iff H hp (p' := p') (by rw [hp']; exact h)).2 ⟨k, l, rfl, hp'⟩
  exact ⟨s, by rw [hs, hp']⟩

/-- each orbit without a point of ratio `|u| > R` or `|u| < 1/R` meets one compact set. -/
theorem core_cpt (R : ℝ) (hR : 0 < R) : ∃ Q : Set S, IsCompact Q ∧ ∀ p, ∃ s, act s p ∈ Q ∨ ∃ t, W t (act s p) ∈ HH2 ∧ (R * ‖(W t (act s p)).1‖ < ‖(W t (act s p)).2‖ ∨ R * ‖(W t (act s p)).2‖ < ‖(W t (act s p)).1‖) := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast H.hm
  have hx : 0 < Real.pi / m := by positivity
  have hx' : Real.pi / m ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) h3
  refine ⟨⋃ t, W t ⁻¹' Cp m R, isCompact_iUnion fun t => ((H.ind t).isCompact_preimage_iff fun u hu => ?_).2 (Cp_cpt m R), fun p => ?_⟩
  · obtain ⟨p, hp⟩ := H.surj t u (Cp_sub H.hm hR hu); exact ⟨p, hp⟩
  -- the end of the proof: a point with normal coordinates on the orbit
  have fin1 : ∀ s t (r φ : ℝ), 0 < r → φ ∈ Set.Icc 0 (Real.pi - Real.pi / m) → W t (act s p) = (1, pl r φ) →
      ∃ s, act s p ∈ ⋃ t, W t ⁻¹' Cp m R ∨ ∃ t, W t (act s p) ∈ HH2 ∧ (R * ‖(W t (act s p)).1‖ < ‖(W t (act s p)).2‖ ∨ R * ‖(W t (act s p)).2‖ < ‖(W t (act s p)).1‖) := fun s t (r : ℝ) (φ : ℝ) hr hφ e => by
    have n2 : ‖pl r φ‖ = r := by unfold pl; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hh : W t (act s p) ∈ HH2 := by rw [e]; exact ⟨mem_H.2 (Or.inr ⟨by simp, by simp⟩), pl_mem hr hφ.1 (by linarith [hφ.2])⟩
    refine ⟨s, ?_⟩
    by_cases c1 : R < r
    · exact Or.inr ⟨t, hh, Or.inl (by rw [e]; dsimp only; rw [n2, norm_one, mul_one]; exact c1)⟩
    by_cases c2 : r < R⁻¹
    · refine Or.inr ⟨t, hh, Or.inr ?_⟩
      rw [e]; dsimp only; rw [n2, norm_one]
      have := mul_lt_mul_of_pos_left c2 hR; rwa [mul_inv_cancel₀ hR.ne'] at this
    push Not at c1 c2
    exact Or.inl (Set.mem_iUnion.2 ⟨t, by rw [Set.mem_preimage, e]; exact Or.inl ⟨(r, φ), ⟨⟨c2, c1⟩, hφ⟩, rfl⟩⟩)
  have fin2 : ∀ s t (r φ : ℝ), 0 < r → φ ∈ Set.Icc 0 (Real.pi - Real.pi / m) → W t (act s p) = (pl 1 φ, (r : ℂ)) →
      ∃ s, act s p ∈ ⋃ t, W t ⁻¹' Cp m R ∨ ∃ t, W t (act s p) ∈ HH2 ∧ (R * ‖(W t (act s p)).1‖ < ‖(W t (act s p)).2‖ ∨ R * ‖(W t (act s p)).2‖ < ‖(W t (act s p)).1‖) := fun s t (r : ℝ) (φ : ℝ) hr hφ e => by
    have n1 : ‖pl 1 φ‖ = 1 := by unfold pl; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_one]
    have n2 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hh : W t (act s p) ∈ HH2 := by rw [e]; exact ⟨pl_mem one_pos hφ.1 (by linarith [hφ.2]), mem_H.2 (Or.inr ⟨by simp, by simpa using hr⟩)⟩
    refine ⟨s, ?_⟩
    by_cases c1 : R < r
    · exact Or.inr ⟨t, hh, Or.inl (by rw [e]; dsimp only; rw [n2, n1, mul_one]; exact c1)⟩
    by_cases c2 : r < R⁻¹
    · refine Or.inr ⟨t, hh, Or.inr ?_⟩
      rw [e]; dsimp only; rw [n2, n1]
      have := mul_lt_mul_of_pos_left c2 hR; rwa [mul_inv_cancel₀ hR.ne'] at this
    push Not at c1 c2
    exact Or.inl (Set.mem_iUnion.2 ⟨t, by rw [Set.mem_preimage, e]; exact Or.inr ⟨(r, φ), ⟨⟨c2, c1⟩, hφ⟩, rfl⟩⟩)
  have o1 : (1 : ℂ) ∈ Hhalf := mem_H.2 (Or.inr ⟨by simp, by simp⟩)
  obtain ⟨t, hp⟩ := H.ex p
  obtain ⟨z1, z2⟩ := HH2_ne hp
  rcases lt_or_ge (J (W t p)) 0 with hJ | hJ
  · -- `Im u < 0`
    obtain ⟨k, v, hv, h⟩ := turn H.hm hJ
    have hm' : mS m (J (W t p)) = Keq (cc m) := by unfold mS; rw [if_pos hJ]
    have hJv : J v < 0 := by rw [hv, ← hm', J_zpow]; exact hJ
    obtain ⟨l, r, hr, ψ, hψ, e⟩ := nrm_neg H.hm hJv h
    rw [hv, ← hm'] at e
    obtain ⟨s, hs⟩ := reach H hp k l (by rw [e]; exact ⟨pl_mem one_pos hψ.1 (by linarith [hψ.2]), mem_H.2 (Or.inr ⟨by simp, by simpa using hr⟩)⟩)
    exact fin2 s _ r ψ hr hψ (by rw [hs, e])
  · -- `Im u ≥ 0`
    set x := (W t p).2 / (W t p).1 with hx0
    have x0 : x ≠ 0 := div_ne_zero z2 z1
    have xn : 0 < ‖x‖ := norm_pos_iff.2 x0
    have n0 : 0 < Complex.normSq (W t p).1 := Complex.normSq_pos.2 z1
    have xi : x.im = J (W t p) / Complex.normSq (W t p).1 := by rw [hx0, Complex.div_im]; unfold J; ring
    have a0 : 0 ≤ x.arg := Complex.arg_nonneg_iff.2 (by rw [xi]; exact div_nonneg hJ n0.le)
    have e := norm_pos' z1 z2
    by_cases c : x.arg ≤ Real.pi - Real.pi / m
    · obtain ⟨s, hs⟩ := reach H hp 0 (W t p).1⁻¹ (by rw [zpow_zero, le_one, e]; exact ⟨o1, pl_mem xn a0 (by linarith)⟩)
      exact fin1 s _ ‖x‖ x.arg xn ⟨a0, c⟩ (by rw [hs, zpow_zero, le_one, e])
    · push Not at c
      have a1 : x.arg ≠ Real.pi := fun h => by
        -- `u < 0` is not possible in `H × H`
        obtain ⟨b1, b2⟩ := Complex.arg_eq_pi_iff.1 h
        have b3 : (W t p).2 = (x.re : ℂ) * (W t p).1 := by
          rw [show (x.re : ℂ) = x from Complex.ext rfl b2.symm, hx0, div_mul_cancel₀ _ z1]
        have b4 := mem_H.1 hp.1
        have b5 := mem_H.1 hp.2
        rw [b3, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at b5
        rcases b4 with b4 | ⟨b4, b4'⟩ <;> rcases b5 with b5 | ⟨b5, b5'⟩
        · nlinarith
        · rcases mul_eq_zero.1 b5 with b | b <;> linarith
        · rw [b4, mul_zero] at b5; exact lt_irrefl _ b5
        · nlinarith
      have a2 : x.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) a1
      have hJ' : 0 < J (W t p) := lt_of_le_of_ne hJ fun h => by
        have b1 : x.im = 0 := by rw [xi, ← h, zero_div]
        have b2 := Complex.norm_mul_sin_arg x
        rw [b1] at b2
        exact (mul_pos xn (Real.sin_pos_of_pos_of_lt_pi (by linarith) a2)).ne' b2
      have hm' : mS m (J (W t p)) = Seq := by unfold mS; rw [if_neg (not_lt.2 hJ), if_pos hJ']
      have e2 : (-(W t p).2)⁻¹ • (mS m (J (W t p)) ^ (1 : ℤ)) (W t p) = (1, pl ‖x‖⁻¹ (Real.pi - x.arg)) := by
        rw [zpow_one, hm', Seq_apply]
        refine Prod.ext (inv_mul_cancel₀ (neg_ne_zero.2 z2)) ?_
        show (-(W t p).2)⁻¹ * (W t p).1 = _
        have b1 : (-(W t p).2)⁻¹ * (W t p).1 = -x⁻¹ := by rw [hx0, inv_div, inv_neg]; ring
        have b2 : x = (‖x‖ : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I x).symm
        rw [b1, show Real.pi - x.arg = -x.arg + Real.pi by ring, pl_add_pi]
        congr 1; nth_rw 1 [b2]; unfold pl; rw [mul_inv, ← Complex.exp_neg]; push_cast; ring_nf
      have g : Real.pi - x.arg ∈ Set.Icc 0 (Real.pi - Real.pi / m) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs⟩ := reach H hp 1 _ (by rw [e2]; exact ⟨o1, pl_mem (inv_pos.2 xn) g.1 (by linarith)⟩)
      exact fin1 s _ _ _ (inv_pos.2 xn) g (by rw [hs, e2])

/-- a small ratio that is not real is in the end set of the chart before -/
theorem small_end (t : ZMod (m + 2)) (R : ℝ) (p : S) (hp : W t p ∈ HH2) (hJ : J (W t p) ≠ 0) (h : (R + cc m) * ‖(W t p).2‖ < ‖(W t p).1‖) : ∃ s, act s p ∈ endSet W (t - 1) R := by
  obtain ⟨z1, z2⟩ := HH2_ne hp
  have hc := cc_pos H.hm
  have o1 : (1 : ℂ) ∈ Hhalf := mem_H.2 (Or.inr ⟨by simp, by simp⟩)
  have nb : 0 < ‖(W t p).2‖ := norm_pos_iff.2 z2
  -- a multiple in `H × H`
  have key : ∀ v : ℂ × ℂ, v.1 ≠ 0 → v.2 ≠ 0 → J v ≠ 0 → ∃ l : ℂ, l ≠ 0 ∧ l • v ∈ HH2 := fun v h1 h2 h3 => by
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · refine ⟨v.2⁻¹, inv_ne_zero h2, mem_H.2 (Or.inl ?_), ?_⟩
      · show 0 < (v.2⁻¹ * v.1).im
        have : (v.2⁻¹ * v.1).im = -J v / Complex.normSq v.2 := by rw [mul_comm, ← div_eq_mul_inv, Complex.div_im]; unfold J; ring
        rw [this]; exact div_pos (neg_pos.2 h3) (Complex.normSq_pos.2 h2)
      · show v.2⁻¹ * v.2 ∈ Hhalf; rw [inv_mul_cancel₀ h2]; exact o1
    · refine ⟨v.1⁻¹, inv_ne_zero h1, ?_, mem_H.2 (Or.inl ?_)⟩
      · show v.1⁻¹ * v.1 ∈ Hhalf; rw [inv_mul_cancel₀ h1]; exact o1
      · show 0 < (v.1⁻¹ * v.2).im
        have : (v.1⁻¹ * v.2).im = J v / Complex.normSq v.1 := by rw [mul_comm, ← div_eq_mul_inv, Complex.div_im]; unfold J; ring
        rw [this]; exact div_pos h3 (Complex.normSq_pos.2 h1)
  have fin : ∀ k : ℤ, k * dS (J (W t p)) = -1 → ∀ v, (mS m (J (W t p)) ^ k) (W t p) = v → v.1 ≠ 0 → v.2 ≠ 0 → R * ‖v.1‖ < ‖v.2‖ → ∃ s, act s p ∈ endSet W (t - 1) R := fun k hk v hv h1 h2 h4 => by
    obtain ⟨l, l0, hl⟩ := key v h1 h2 (by rw [← hv, J_zpow]; exact hJ)
    obtain ⟨s, hs⟩ := reach H hp k l (by rw [hv]; exact hl)
    rw [hk, hv, show t + ((-1 : ℤ) : ZMod (m + 2)) = t - 1 by push_cast; ring] at hs
    refine ⟨s, by rw [hs]; exact hl, ?_⟩
    rw [hs, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, mul_left_comm]
    exact mul_lt_mul_of_pos_left h4 (norm_pos_iff.2 l0)
  rcases lt_or_gt_of_ne hJ with h1 | h1
  · have hd : dS (J (W t p)) = 1 := by unfold dS; rw [if_pos h1]
    have hm' : mS m (J (W t p)) = Keq (cc m) := by unfold mS; rw [if_pos h1]
    have e : (mS m (J (W t p)) ^ (-1 : ℤ)) (W t p) = (-(W t p).2, (W t p).1 + cc m * (W t p).2) := by
      rw [zpow_neg, zpow_one, hm']; rfl
    have g1 : R * ‖(W t p).2‖ < ‖(W t p).1 + cc m * (W t p).2‖ := by
      have g2 := norm_sub_norm_le (W t p).1 (-((cc m : ℂ) * (W t p).2))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at g2
      linarith
    have g3 : (W t p).1 + cc m * (W t p).2 ≠ 0 := fun h0 => by
      have g4 := J_zpow m (J (W t p)) (-1) (W t p)
      rw [e, h0] at g4; unfold J at g4 h1; simp only [Complex.zero_im, Complex.zero_re, zero_mul, sub_self] at g4; linarith
    exact fin (-1) (by rw [hd]; norm_num) _ e (neg_ne_zero.2 z2) g3 (by dsimp only; rw [norm_neg]; exact g1)
  · have hd : dS (J (W t p)) = -1 := by unfold dS; rw [if_neg (not_lt.2 h1.le), if_pos h1]
    have hm' : mS m (J (W t p)) = Seq := by unfold mS; rw [if_neg (not_lt.2 h1.le), if_pos h1]
    have e : (mS m (J (W t p)) ^ (1 : ℤ)) (W t p) = (-(W t p).2, (W t p).1) := by rw [zpow_one, hm']; rfl
    refine fin 1 (by rw [hd]; norm_num) _ e (neg_ne_zero.2 z2) z1 ?_
    dsimp only; rw [norm_neg]; nlinarith [mul_pos hc nb]

end Core

end CLRANK2

namespace CLRANK2

open CLCHART
open Topology Filter

/-! ### the coordinate at the end: the inverse of `σ ↦ e^σ - κ σ` -/

/-- `F(σ) = e^σ - κσ`: with `τ = e^(-σ)` this is `1/τ + κ log τ` -/
noncomputable def Fe (κ σ : ℂ) : ℂ := Complex.exp σ - κ * σ

theorem Fe_deriv (κ σ : ℂ) : HasDerivAt (Fe κ) (Complex.exp σ - κ) σ := by
  have := (Complex.hasDerivAt_exp σ).sub ((hasDerivAt_id σ).const_mul κ)
  rw [mul_one] at this; exact this

theorem Fe_inj {κ : ℂ} (hκ : ‖κ‖ ≤ 1) {σ σ' : ℂ} (h : 8 ≤ σ.re) (hd : ‖σ' - σ‖ ≤ 1 / 2) : ‖σ' - σ‖ ≤ ‖Fe κ σ' - Fe κ σ‖ := by
  set d := σ' - σ with hd0
  have e : Fe κ σ' - Fe κ σ = Complex.exp σ * (Complex.exp d - 1) - κ * d := by
    unfold Fe; rw [mul_sub, ← Complex.exp_add, hd0]; ring_nf
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := d) (by linarith)
  have h2 : ‖d‖ / 2 ≤ ‖Complex.exp d - 1‖ := by
    have h3 := norm_sub_norm_le d (-(Complex.exp d - 1 - d))
    rw [show d - -(Complex.exp d - 1 - d) = Complex.exp d - 1 by ring, norm_neg] at h3
    nlinarith [norm_nonneg d]
  have h4 : 8 ≤ ‖Complex.exp σ‖ := by rw [Complex.norm_exp]; linarith [Real.add_one_le_exp σ.re]
  have h5 := norm_sub_norm_le (Complex.exp σ * (Complex.exp d - 1)) (κ * d)
  rw [← e, norm_mul, norm_mul] at h5
  have h6 : 8 * (‖d‖ / 2) ≤ ‖Complex.exp σ‖ * ‖Complex.exp d - 1‖ := mul_le_mul h4 h2 (by positivity) (norm_nonneg _)
  have h7 : ‖κ‖ * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
  linarith [norm_nonneg d]

theorem Fe_ex {κ : ℂ} (hκ : ‖κ‖ ≤ 1) {l : ℂ} (h0 : 200 ≤ l.re) (h1 : |l.im| ≤ 2 * Real.pi) : ∃ σ, ‖σ - l‖ ≤ 1 / 8 ∧ Fe κ σ = Complex.exp l := by
  have hpi := Real.pi_lt_d2
  set q := κ * Complex.exp (-l) with hq
  have hE : 32 * (‖l‖ + 1) ≤ Real.exp l.re := by
    have a1 : ‖l‖ ≤ l.re + 7 := (Complex.norm_le_abs_re_add_abs_im l).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
    have a2 := Real.add_one_le_exp (l.re / 2)
    have a3 : Real.exp l.re = Real.exp (l.re / 2) * Real.exp (l.re / 2) := by rw [← Real.exp_add]; ring_nf
    rw [a3]; nlinarith
  have hq1 : ‖q‖ * (‖l‖ + 1) ≤ 1 / 32 := by
    rw [hq, norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    have a1 : (Real.exp l.re)⁻¹ * (‖l‖ + 1) ≤ 1 / 32 := by
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    have a2 : 0 ≤ (Real.exp l.re)⁻¹ * (‖l‖ + 1) := by positivity
    calc _ = ‖κ‖ * ((Real.exp l.re)⁻¹ * (‖l‖ + 1)) := by ring
      _ ≤ 1 * ((Real.exp l.re)⁻¹ * (‖l‖ + 1)) := mul_le_mul_of_nonneg_right hκ a2
      _ ≤ _ := by linarith
  have hq2 : ‖q‖ ≤ 1 / 32 := by nlinarith [norm_nonneg q, norm_nonneg l]
  let G : ℂ → ℂ := fun d => d - (Complex.exp d - 1) + q * (l + d)
  have small : ∀ d ∈ Metric.closedBall (0 : ℂ) (1 / 8), ‖d‖ ≤ 1 / 8 := fun d hd => by simpa using hd
  have maps : Set.MapsTo G (Metric.closedBall 0 (1 / 8)) (Metric.closedBall 0 (1 / 8)) := fun d hd => by
    have hd := small d hd
    have b1 := Complex.norm_exp_sub_one_sub_id_le (x := d) (by linarith)
    have b2 : ‖q * (l + d)‖ ≤ 1 / 32 := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg q)).trans hq1
    rw [mem_closedBall_zero_iff]
    have b3 : G d = -(Complex.exp d - 1 - d) + q * (l + d) := by simp only [G]; ring
    rw [b3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]; nlinarith [norm_nonneg d]
  have lip : ∀ d ∈ Metric.closedBall (0 : ℂ) (1 / 8), ∀ d' ∈ Metric.closedBall (0 : ℂ) (1 / 8), ‖G d - G d'‖ ≤ 1 / 2 * ‖d - d'‖ := fun d hd d' hd' => by
    have hd := small d hd
    have hd' := small d' hd'
    have hz : ‖d - d'‖ ≤ 1 / 4 := (norm_sub_le _ _).trans (by linarith)
    have b1 := Complex.norm_exp_sub_one_sub_id_le (x := d - d') (by linarith)
    have b2 := Complex.norm_exp_sub_one_sub_id_le (x := d') (by linarith)
    have b3 : ‖Complex.exp d' - 1‖ ≤ 5 / 32 := by
      have := norm_add_le (Complex.exp d' - 1 - d') d'
      rw [sub_add_cancel] at this; nlinarith [norm_nonneg d']
    have b4 : ‖Complex.exp d'‖ ≤ 37 / 32 := by
      have := norm_add_le (Complex.exp d' - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have e : G d - G d' = -(Complex.exp d' * (Complex.exp (d - d') - 1 - (d - d'))) - (Complex.exp d' - 1) * (d - d') + q * (d - d') := by
      have : Complex.exp d' * Complex.exp (d - d') = Complex.exp d := by rw [← Complex.exp_add]; ring_nf
      simp only [G]; linear_combination this
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have c1 := norm_sub_le (-(Complex.exp d' * (Complex.exp (d - d') - 1 - (d - d')))) ((Complex.exp d' - 1) * (d - d'))
    rw [norm_neg, norm_mul, norm_mul] at c1
    rw [norm_mul]
    have n0 := norm_nonneg (d - d')
    have c2 : ‖Complex.exp d'‖ * ‖Complex.exp (d - d') - 1 - (d - d')‖ ≤ 37 / 32 * (‖d - d'‖ * (1 / 4)) :=
      mul_le_mul b4 (b1.trans (by nlinarith)) (norm_nonneg _) (by norm_num)
    have c3 := mul_le_mul_of_nonneg_right b3 n0
    have c4 := mul_le_mul_of_nonneg_right hq2 n0
    linarith
  have ctr : ContractingWith (1 / 2 : NNReal) (maps.restrict G _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have := lip a a.2 b b.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨d, hd, hfix, -⟩ := ctr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) maps (x := 0) (by simp) (edist_ne_top _ _)
  refine ⟨l + d, by rw [add_sub_cancel_left]; exact small d hd, ?_⟩
  have h2 : d - (Complex.exp d - 1) + q * (l + d) = d := hfix
  have h3 : Complex.exp l * Complex.exp (-l) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold Fe; rw [Complex.exp_add]
  rw [hq] at h2
  linear_combination (-Complex.exp l) * h2 + κ * (l + d) * h3

/-- the solution near `l` of `F(σ) = e^l` -/
noncomputable def Se (κ l : ℂ) : ℂ := open Classical in if h : ∃ σ, ‖σ - l‖ ≤ 1 / 8 ∧ Fe κ σ = Complex.exp l then h.choose else 0

theorem Se_spec {κ : ℂ} (hκ : ‖κ‖ ≤ 1) {l : ℂ} (h0 : 200 ≤ l.re) (h1 : |l.im| ≤ 2 * Real.pi) : ‖Se κ l - l‖ ≤ 1 / 8 ∧ Fe κ (Se κ l) = Complex.exp l := by
  have h := Fe_ex hκ h0 h1
  unfold Se; rw [dif_pos h]; exact h.choose_spec

theorem Se_uniq {κ : ℂ} (hκ : ‖κ‖ ≤ 1) {l σ : ℂ} (h0 : 200 ≤ l.re) (h1 : |l.im| ≤ 2 * Real.pi) (h2 : ‖σ - l‖ ≤ 3 / 8) (h3 : Fe κ σ = Complex.exp l) : Se κ l = σ := by
  obtain ⟨a1, a2⟩ := Se_spec hκ h0 h1
  have a3 : 8 ≤ (Se κ l).re := by
    have := (Complex.abs_re_le_norm (Se κ l - l)).trans a1
    rw [Complex.sub_re, abs_le] at this; linarith [this.1]
  have a4 : ‖σ - Se κ l‖ ≤ 1 / 2 := by
    have := norm_sub_le (σ - l) (Se κ l - l)
    rw [sub_sub_sub_cancel_right] at this; linarith
  have a5 := Fe_inj hκ a3 a4
  rw [h3, a2, sub_self, norm_zero] at a5
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 a5)).symm

/-- the coordinate `τ = e^(-σ)` as a function of `y`, with the branch `log y + β` -/
noncomputable def Te (κ β y : ℂ) : ℂ := Complex.exp (-Se κ (Complex.log y + β))

theorem log_ok {β y : ℂ} (hβ0 : β.re = 0) (hβ : |β.im| ≤ Real.pi) (hy : Real.exp 200 ≤ ‖y‖) : 200 ≤ (Complex.log y + β).re ∧ |(Complex.log y + β).im| ≤ 2 * Real.pi := by
  constructor
  · rw [Complex.add_re, hβ0, add_zero, Complex.log_re]; exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hy)).2 hy
  · rw [Complex.add_im, Complex.log_im]; exact (abs_add_le _ _).trans (by linarith [Complex.abs_arg_le_pi y])

theorem Te_ne (κ β y : ℂ) : Te κ β y ≠ 0 := Complex.exp_ne_zero _

theorem Te_deriv {κ β : ℂ} (hκ : ‖κ‖ ≤ 1) (hβ0 : β.re = 0) (hβ : |β.im| ≤ Real.pi) {y : ℂ} (hs : y ∈ Complex.slitPlane) (hy : Real.exp 200 < ‖y‖) : ∃ d ≠ 0, HasDerivAt (Te κ β) d y := by
  set g : ℂ → ℂ := fun y => Se κ (Complex.log y + β) with hg
  have near : ∀ᶠ z in 𝓝 y, Real.exp 200 ≤ ‖z‖ := (continuous_norm.continuousAt.eventually_const_lt hy).mono fun _ h => h.le
  have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hs
  have sp : ∀ z, Real.exp 200 ≤ ‖z‖ → ‖g z - (Complex.log z + β)‖ ≤ 1 / 8 ∧ Fe κ (g z) = z * Complex.exp β := fun z hz => by
    obtain ⟨a1, a2⟩ := log_ok hβ0 hβ hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) hz)
    have := Se_spec hκ a1 a2
    rw [Complex.exp_add, Complex.exp_log hz0] at this; exact this
  obtain ⟨s1, s2⟩ := sp y hy.le
  have re8 : 8 ≤ (g y).re := by
    have a1 := (log_ok hβ0 hβ hy.le).1
    have := (Complex.abs_re_le_norm _).trans s1
    rw [Complex.sub_re, abs_le] at this; linarith [this.1]
  have cont : ContinuousAt g y := by
    have cl := (continuousAt_clog hs)
    have c1 : ∀ᶠ z in 𝓝 y, ‖Complex.log z - Complex.log y‖ ≤ 1 / 4 := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 cl).eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)
      exact this.mono fun _ h => h.le
    have c2 : ∀ᶠ z in 𝓝 y, ‖g z - g y‖ ≤ ‖z * Complex.exp β - y * Complex.exp β‖ := by
      filter_upwards [c1, near] with z h1 h2
      obtain ⟨t1, t2⟩ := sp z h2
      have h3 : ‖g z - g y‖ ≤ 1 / 2 := by
        have e : g z - g y = (g z - (Complex.log z + β)) + (Complex.log z - Complex.log y) - (g y - (Complex.log y + β)) := by ring
        rw [e]; have := norm_sub_le ((g z - (Complex.log z + β)) + (Complex.log z - Complex.log y)) (g y - (Complex.log y + β))
        have := norm_add_le (g z - (Complex.log z + β)) (Complex.log z - Complex.log y)
        linarith
      have := Fe_inj hκ re8 h3
      rwa [t2, s2] at this
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) c2 ?_
    have : Continuous fun z : ℂ => ‖z * Complex.exp β - y * Complex.exp β‖ := by fun_prop
    have h := this.tendsto y
    rwa [sub_self, norm_zero] at h
  have d1 := (Fe_deriv κ (g y)).div_const (Complex.exp β)
  have hE : 8 ≤ ‖Complex.exp (g y)‖ := by rw [Complex.norm_exp]; linarith [Real.add_one_le_exp (g y).re]
  have n1 : Complex.exp (g y) - κ ≠ 0 := fun h => by
    have : ‖Complex.exp (g y)‖ = ‖κ‖ := by rw [sub_eq_zero.1 h]
    linarith
  have n2 : (Complex.exp (g y) - κ) / Complex.exp β ≠ 0 := div_ne_zero n1 (Complex.exp_ne_zero _)
  have d2 := HasDerivAt.of_local_left_inverse cont d1 n2 (near.mono fun z hz => by
    show Fe κ (g z) / Complex.exp β = z
    rw [(sp z hz).2, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)])
  exact ⟨_, mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.2 (inv_ne_zero n2)), d2.neg.cexp⟩

theorem Te_norm {κ β : ℂ} (hκ : ‖κ‖ ≤ 1) (hβ0 : β.re = 0) (hβ : |β.im| ≤ Real.pi) {y : ℂ} (hy : Real.exp 200 ≤ ‖y‖) : ‖Te κ β y‖ ≤ 2 / ‖y‖ := by
  obtain ⟨a1, a2⟩ := log_ok hβ0 hβ hy
  have y0 : 0 < ‖y‖ := lt_of_lt_of_le (Real.exp_pos _) hy
  have h1 := (Complex.abs_re_le_norm _).trans (Se_spec hκ a1 a2).1
  rw [Complex.sub_re, Complex.add_re, hβ0, Complex.log_re, add_zero, abs_le] at h1
  unfold Te; rw [Complex.norm_exp, Complex.neg_re]
  have h2 : -(Se κ (Complex.log y + β)).re ≤ 1 / 8 + -Real.log ‖y‖ := by linarith [h1.1]
  refine (Real.exp_le_exp.2 h2).trans ?_
  rw [Real.exp_add, Real.exp_neg, Real.exp_log y0, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 y0.le)
  have := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 1 / 8 by norm_num) (show (1 : ℝ) / 8 < 1 by norm_num)
  linarith

end CLRANK2

namespace CLRANK2

open CLCHART
open Topology Filter

/-- the constant `κ = i c/(2π)` -/
noncomputable def ke (m : ℕ) : ℂ := ((cc m / (2 * Real.pi) : ℝ) : ℂ) * Complex.I

theorem cc_le (m : ℕ) : cc m ≤ 2 := by unfold cc; linarith [Real.cos_le_one (Real.pi / m)]

theorem ke_norm {m : ℕ} (hm : 3 ≤ m) : ‖ke m‖ ≤ 1 := by
  have hc := cc_pos hm
  have hpi := Real.pi_gt_three
  unfold ke; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith [cc_le m]

theorem Fe_turn (m : ℕ) (σ : ℂ) (n : ℤ) : Fe (ke m) (σ + n * (2 * Real.pi * Complex.I)) = Fe (ke m) σ + n * (cc m : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold Fe; rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h : ke m * (2 * Real.pi * Complex.I) = -(cc m : ℂ) := by
    unfold ke; push_cast; field_simp; rw [Complex.I_sq]; ring
  linear_combination (-(n : ℂ)) * h

theorem piI_re : ((Real.pi : ℂ) * Complex.I).re = 0 := by simp
theorem piI_im : ((Real.pi : ℂ) * Complex.I).im = Real.pi := by simp

/-- the data of the value of `Te` -/
theorem Te_dat {m : ℕ} (hm : 3 ≤ m) {β y : ℂ} (hβ0 : β.re = 0) (hβ : |β.im| ≤ Real.pi) (hy : Real.exp 200 ≤ ‖y‖) :
    |(Se (ke m) (Complex.log y + β)).im - y.arg - β.im| ≤ 1 / 8 ∧ Fe (ke m) (Se (ke m) (Complex.log y + β)) = y * Complex.exp β := by
  obtain ⟨a1, a2⟩ := log_ok hβ0 hβ hy
  obtain ⟨b1, b2⟩ := Se_spec (ke_norm hm) a1 a2
  have y0 : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) hy)
  rw [Complex.exp_add, Complex.exp_log y0] at b2
  refine ⟨?_, b2⟩
  have := (Complex.abs_im_le_norm _).trans b1
  rwa [Complex.sub_im, Complex.add_im, Complex.log_im, ← sub_sub] at this

theorem Te_eq {m : ℕ} {β β' y y' : ℂ} (h : Te (ke m) β y = Te (ke m) β' y') :
    ∃ n : ℤ, Se (ke m) (Complex.log y' + β') = Se (ke m) (Complex.log y + β) + n * (2 * Real.pi * Complex.I) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by linear_combination hn⟩

theorem im_turn (σ : ℂ) (n : ℤ) : (σ + n * (2 * Real.pi * Complex.I)).im = σ.im + 2 * Real.pi * n := by
  simp [mul_comm]

theorem arg_lt {y : ℂ} (h : y ∈ Complex.slitPlane) : y.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi y) (Complex.mem_slitPlane_iff_arg.1 h).1

/-- two values with the same branch are different -/
theorem Te_inj {m : ℕ} (hm : 3 ≤ m) {β y y' : ℂ} (hβ0 : β.re = 0) (hβ : |β.im| ≤ Real.pi) (hr : (Complex.exp β).im = 0) (hr1 : (Complex.exp β) * (Complex.exp β) = 1)
    (hy : Real.exp 200 ≤ ‖y‖) (hy' : Real.exp 200 ≤ ‖y'‖) (hs : y ∈ Complex.slitPlane) (hs' : y' ∈ Complex.slitPlane) (h : Te (ke m) β y = Te (ke m) β y') : y = y' := by
  have hpi := Real.pi_gt_three
  obtain ⟨n, hn⟩ := Te_eq h
  obtain ⟨a1, a2⟩ := Te_dat hm hβ0 hβ hy
  obtain ⟨b1, b2⟩ := Te_dat hm hβ0 hβ hy'
  rw [hn, Fe_turn, a2] at b2
  rw [hn, im_turn] at b1
  rw [abs_le] at a1 b1
  have c1 := arg_lt hs
  have c2 := arg_lt hs'
  have c3 := Complex.neg_pi_lt_arg y
  have c4 := Complex.neg_pi_lt_arg y'
  have im0 : ∀ z : ℂ, (z * Complex.exp β).im = z.im * (Complex.exp β).re := fun z => by rw [Complex.mul_im, hr]; ring
  have re0 : (Complex.exp β).re ≠ 0 := fun h0 => by
    have : Complex.exp β = 0 := Complex.ext h0 hr
    exact Complex.exp_ne_zero _ this
  have imE : y'.im = y.im := by
    have := congrArg Complex.im b2
    rw [im0, Complex.add_im, im0] at this
    have e : ((n : ℂ) * (cc m : ℂ)).im = 0 := by rw [show ((n : ℂ) * (cc m : ℂ)) = ((n * cc m : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    rw [e, add_zero] at this
    exact (mul_right_cancel₀ re0 this).symm
  have hn2 : -2 < n := by
    by_contra hc; push Not at hc
    have : (n : ℝ) ≤ -2 := by exact_mod_cast hc
    nlinarith [a1.1, a1.2, b1.1, b1.2]
  have hn3 : n < 2 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ≤ n := by exact_mod_cast hc
    nlinarith [a1.1, a1.2, b1.1, b1.2]
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · exfalso; push_cast at b1
    have d1 : 0 ≤ y.arg := by linarith [a1.1, a1.2, b1.1, b1.2]
    have d2 : y'.arg < 0 := by linarith [a1.1, a1.2, b1.1, b1.2]
    have := Complex.arg_nonneg_iff.1 d1
    have := Complex.arg_neg_iff.1 d2
    linarith
  · rw [Int.cast_zero, zero_mul, add_zero] at b2
    exact mul_right_cancel₀ (Complex.exp_ne_zero β) b2
  · exfalso; push_cast at b1
    have d1 : y.arg < 0 := by linarith [a1.1, a1.2, b1.1, b1.2]
    have d2 : 0 ≤ y'.arg := by linarith [a1.1, a1.2, b1.1, b1.2]
    have := Complex.arg_neg_iff.1 d1
    have := Complex.arg_nonneg_iff.1 d2
    linarith

/-- the two branches: equal values -/
theorem Te_AB {m : ℕ} (hm : 3 ≤ m) {y y' : ℂ} (hy : Real.exp 200 ≤ ‖y‖) (hy' : Real.exp 200 ≤ ‖y'‖) (hs : y ∈ Complex.slitPlane) (hs' : y' ∈ Complex.slitPlane)
    (h : Te (ke m) 0 y = Te (ke m) (Real.pi * Complex.I) y') : (0 < y.im ∧ y' = -y) ∨ (y.im < 0 ∧ y' = -(y + cc m)) := by
  have hpi := Real.pi_gt_three
  have hc := cc_pos hm
  obtain ⟨n, hn⟩ := Te_eq h
  obtain ⟨a1, a2⟩ := Te_dat hm (β := 0) (y := y) rfl (by simp [Real.pi_pos.le]) hy
  obtain ⟨b1, b2⟩ := Te_dat hm (y := y') piI_re (by rw [piI_im, abs_of_pos Real.pi_pos]) hy'
  rw [hn, Fe_turn, a2, Complex.exp_zero, mul_one, Complex.exp_pi_mul_I] at b2
  rw [hn, im_turn, piI_im] at b1
  rw [Complex.zero_im, sub_zero] at a1
  rw [abs_le] at a1 b1
  have c1 := arg_lt hs
  have c2 := arg_lt hs'
  have c3 := Complex.neg_pi_lt_arg y
  have c4 := Complex.neg_pi_lt_arg y'
  have hn2 : -1 < n := by
    by_contra hc; push Not at hc
    have : (n : ℝ) ≤ -1 := by exact_mod_cast hc
    nlinarith [a1.1, a1.2, b1.1, b1.2]
  have hn3 : n < 2 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ≤ n := by exact_mod_cast hc
    nlinarith [a1.1, a1.2, b1.1, b1.2]
  have rl := Complex.mem_slitPlane_iff.1 hs
  have rl' := Complex.mem_slitPlane_iff.1 hs'
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have e : y' = -y := by push_cast at b2; linear_combination b2
    have e1 : y'.im = -y.im := by rw [e, Complex.neg_im]
    have e2 : y'.re = -y.re := by rw [e, Complex.neg_re]
    push_cast at b1
    rcases lt_trichotomy y.im 0 with g | g | g
    · exfalso
      have g1 := Complex.arg_neg_iff.2 g
      have g2 := Complex.arg_nonneg_iff.2 (show 0 ≤ y'.im by linarith)
      linarith [a1.1, a1.2, b1.1, b1.2]
    · exfalso
      rcases rl with r | r
      · rcases rl' with r' | r'
        · linarith
        · exact r' (by rw [e1, g, neg_zero])
      · exact r g
    · exact Or.inl ⟨g, e⟩
  · have e : y' = -(y + cc m) := by push_cast at b2; linear_combination b2
    have e1 : y'.im = -y.im := by rw [e, Complex.neg_im, Complex.add_im, Complex.ofReal_im, add_zero]
    have e2 : y'.re = -(y.re + cc m) := by rw [e, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    push_cast at b1
    rcases lt_trichotomy y.im 0 with g | g | g
    · exact Or.inr ⟨g, e⟩
    · exfalso
      rcases rl with r | r
      · rcases rl' with r' | r'
        · linarith
        · exact r' (by rw [e1, g, neg_zero])
      · exact r g
    · exfalso
      have g1 := Complex.arg_nonneg_iff.2 g.le
      have g2 := Complex.arg_neg_iff.2 (show y'.im < 0 by linarith)
      linarith [a1.1, a1.2, b1.1, b1.2]

theorem Te_BA1 {m : ℕ} {y : ℂ} (h : 0 < y.im) : Te (ke m) 0 y = Te (ke m) (Real.pi * Complex.I) (-y) := by
  unfold Te; congr 3
  apply Complex.ext
  · rw [Complex.add_re, Complex.add_re, piI_re, Complex.log_re, Complex.log_re, norm_neg]; rfl
  · rw [Complex.add_im, Complex.add_im, piI_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]; simp

theorem log_close {m : ℕ} (hm : 3 ≤ m) {y : ℂ} (h : y.im < 0) (hy : 100 ≤ ‖y‖) : ‖Complex.log (y + cc m) - Complex.log y‖ ≤ 1 / 4 := by
  have hc := cc_pos hm
  have y0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hi : (y + cc m).im = y.im := by rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have y1 : y + cc m ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hi; linarith
  have a1 := Complex.arg_neg_iff.2 h
  have a2 := Complex.arg_neg_iff.2 (hi ▸ h)
  have a3 := Complex.neg_pi_lt_arg y
  have a4 := Complex.neg_pi_lt_arg (y + cc m)
  set d := Complex.log (y + cc m) - Complex.log y with hd
  have e : Complex.exp d = 1 + (cc m : ℂ) / y := by rw [hd, Complex.exp_sub, Complex.exp_log y1, Complex.exp_log y0]; field_simp
  have di : d.im = (y + cc m).arg - y.arg := by rw [hd, Complex.sub_im, Complex.log_im, Complex.log_im]
  have e2 : d = Complex.log (1 + (cc m : ℂ) / y) := by rw [← e, Complex.log_exp (by rw [di]; linarith) (by rw [di]; linarith)]
  have n1 : ‖(cc m : ℂ) / y‖ ≤ 1 / 50 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_iff₀ (by linarith)]; linarith [cc_le m]
  rw [e2]; exact (Complex.norm_log_one_add_half_le_self (by linarith)).trans (by linarith)

theorem Te_BA2 {m : ℕ} (hm : 3 ≤ m) {y : ℂ} (h : y.im < 0) (hy : Real.exp 200 ≤ ‖y‖) (hy' : Real.exp 200 ≤ ‖y + cc m‖) : Te (ke m) 0 y = Te (ke m) (Real.pi * Complex.I) (-(y + cc m)) := by
  have hE : (100 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
  have hi : (y + cc m).im = y.im := by rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have hl : Complex.log (-(y + cc m)) + Real.pi * Complex.I = Complex.log (y + cc m) + 2 * Real.pi * Complex.I := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.add_re, piI_re, Complex.log_re, Complex.log_re, norm_neg]; simp
    · rw [Complex.add_im, Complex.add_im, piI_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg (hi ▸ h)]; simp; ring
  obtain ⟨a1, a2⟩ := log_ok (β := 0) (y := y) rfl (by simp [Real.pi_pos.le]) hy
  obtain ⟨b1, b2⟩ := log_ok (y := -(y + cc m)) piI_re (by rw [piI_im, abs_of_pos Real.pi_pos]) (by rwa [norm_neg])
  obtain ⟨c1, c2⟩ := Se_spec (ke_norm hm) a1 a2
  have y0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have y1 : -(y + cc m) ≠ 0 := norm_pos_iff.1 (by rw [norm_neg]; linarith)
  have key := Se_uniq (ke_norm hm) (σ := Se (ke m) (Complex.log y + 0) + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) b1 b2 (by
    rw [hl]
    have e : Se (ke m) (Complex.log y + 0) + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) - (Complex.log (y + cc m) + 2 * Real.pi * Complex.I) =
      (Se (ke m) (Complex.log y + 0) - (Complex.log y + 0)) - (Complex.log (y + cc m) - Complex.log y) := by push_cast; ring
    rw [e]; exact (norm_sub_le _ _).trans (by linarith [log_close hm h (hE.trans hy)])) (by
    rw [Fe_turn, c2, Complex.exp_add, Complex.exp_add, Complex.exp_log y0, Complex.exp_log y1, Complex.exp_zero, Complex.exp_pi_mul_I]; push_cast; ring)
  unfold Te; rw [key, neg_add, Complex.exp_add]
  have : Complex.exp (-(((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = 1 := by
    rw [← neg_mul, ← Int.cast_neg]; exact Complex.exp_int_mul_two_pi_mul_I _
  rw [this, mul_one]

/-- each small value is taken -/
theorem Te_onto {m : ℕ} (hm : 3 ≤ m) {β σ : ℂ} (hβ0 : β.re = 0) (hβ : |β.im| ≤ Real.pi) (h0 : 201 ≤ σ.re) (h1 : |σ.im - β.im| ≤ Real.pi / 2) :
    ∃ y ∈ Complex.slitPlane, Real.exp σ.re / 2 ≤ ‖y‖ ∧ Te (ke m) β y = Complex.exp (-σ) := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  rw [abs_le] at h1 hβ
  set w := -(ke m * σ * Complex.exp (-σ)) with hw
  have hw1 : ‖w‖ ≤ 1 / 32 := by
    have a1 : ‖σ‖ ≤ σ.re + 7 := (Complex.norm_le_abs_re_add_abs_im σ).trans (by
      have : |σ.im| ≤ 7 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, hβ.1, hβ.2]
      rw [abs_of_nonneg (by linarith)]; linarith)
    have a2 := Real.add_one_le_exp (σ.re / 2)
    have a3 : Real.exp σ.re = Real.exp (σ.re / 2) * Real.exp (σ.re / 2) := by rw [← Real.exp_add]; ring_nf
    have a4 : 32 * ‖σ‖ ≤ Real.exp σ.re := by rw [a3]; nlinarith
    rw [hw, norm_neg, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    have a5 : ‖σ‖ * (Real.exp σ.re)⁻¹ ≤ 1 / 32 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    calc _ = ‖ke m‖ * (‖σ‖ * (Real.exp σ.re)⁻¹) := by ring
      _ ≤ 1 * (‖σ‖ * (Real.exp σ.re)⁻¹) := mul_le_mul_of_nonneg_right (ke_norm hm) (by positivity)
      _ ≤ _ := by linarith
  set d := Complex.log (1 + w) with hd
  have hd1 : ‖d‖ ≤ 1 / 8 := (Complex.norm_log_one_add_half_le_self (by linarith)).trans (by linarith)
  have w1 : 1 + w ≠ 0 := fun h => by
    have : w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hw1; norm_num at hw1
  have hF : Fe (ke m) σ = Complex.exp (σ + d) := by
    rw [Complex.exp_add, hd, Complex.exp_log w1, hw]
    have : Complex.exp σ * Complex.exp (-σ) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    unfold Fe; linear_combination (ke m * σ) * this
  have dr := (Complex.abs_re_le_norm d).trans hd1
  have di := (Complex.abs_im_le_norm d).trans hd1
  rw [abs_le] at dr di
  set y := Complex.exp (σ + d - β) with hy
  have hi : (σ + d - β).im = σ.im + d.im - β.im := by rw [Complex.sub_im, Complex.add_im]
  have hl : Complex.log y = σ + d - β := Complex.log_exp (by rw [hi]; linarith [h1.1]) (by rw [hi]; linarith [h1.2])
  have hl2 : Complex.log y + β = σ + d := by rw [hl]; ring
  have key : Se (ke m) (Complex.log y + β) = σ := Se_uniq (ke_norm hm) (by rw [hl2, Complex.add_re]; linarith [dr.1])
    (by rw [hl2, Complex.add_im, abs_le]; constructor <;> linarith [h1.1, h1.2, hβ.1, hβ.2, di.1, di.2]) (by rw [hl2, sub_add_cancel_left, norm_neg]; linarith) (by rw [hl2, hF])
  refine ⟨y, Complex.mem_slitPlane_iff_arg.2 ⟨?_, Complex.exp_ne_zero _⟩, ?_, by unfold Te; rw [key]⟩
  · rw [← Complex.log_im, hl, hi]; linarith [h1.2]
  · rw [hy, Complex.norm_exp, Complex.sub_re, Complex.add_re, hβ0, sub_zero, Real.exp_add]
    have : 1 / 2 ≤ Real.exp d.re := by linarith [Real.add_one_le_exp d.re, dr.1]
    nlinarith [Real.exp_pos σ.re]

end CLRANK2

namespace CLRANK2

open CLCHART
open Topology Filter

/-! ### the transfer to `S` -/

theorem J_smulC (l : ℂ) (u : ℂ × ℂ) : J (l • u) = Complex.normSq l * J u := by
  unfold J; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

theorem slit_of {a b : ℂ} (ha : a ∈ Hhalf) (hb : b ∈ Hhalf) : b / a ∈ Complex.slitPlane := by
  have a0 : a ≠ 0 := ha.1
  rw [Complex.mem_slitPlane_iff]
  by_contra hc; push Not at hc
  obtain ⟨h1, h2⟩ := hc
  set x := b / a with hx
  have b3 : b = (x.re : ℂ) * a := by
    rw [show (x.re : ℂ) = x from Complex.ext rfl h2.symm, hx, div_mul_cancel₀ _ a0]
  have b4 := mem_H.1 ha
  have b5 := mem_H.1 hb
  rw [b3, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at b5
  rcases b4 with b4 | ⟨b4, b4'⟩ <;> rcases b5 with b5 | ⟨b5, b5'⟩
  · nlinarith
  · rcases mul_eq_zero.1 b5 with b | b
    · rw [b, zero_mul] at b5'; exact lt_irrefl _ b5'
    · linarith
  · rw [b4, mul_zero] at b5; exact lt_irrefl _ b5
  · nlinarith

/-- a multiple in `H × H` -/
theorem hh_mul {a b : ℂ} (ha : a ≠ 0) (h : b / a ∈ Complex.slitPlane) : ∃ l : ℂ, l ≠ 0 ∧ l • (a, b) ∈ HH2 := by
  have o1 : (1 : ℂ) ∈ Hhalf := mem_H.2 (Or.inr ⟨by simp, by simp⟩)
  have hb : b ≠ 0 := fun h0 => by rw [h0, zero_div] at h; exact Complex.slitPlane_ne_zero h rfl
  rcases lt_or_ge (b / a).im 0 with g | g
  · refine ⟨b⁻¹, inv_ne_zero hb, mem_H.2 (Or.inl ?_), ?_⟩
    · show 0 < (b⁻¹ * a).im
      rw [show b⁻¹ * a = (b / a)⁻¹ by rw [inv_div]; ring, Complex.inv_im]
      exact div_pos (neg_pos.2 g) (Complex.normSq_pos.2 (div_ne_zero hb ha))
    · show b⁻¹ * b ∈ Hhalf; rw [inv_mul_cancel₀ hb]; exact o1
  · refine ⟨a⁻¹, inv_ne_zero ha, ?_, ?_⟩
    · show a⁻¹ * a ∈ Hhalf; rw [inv_mul_cancel₀ ha]; exact o1
    · show a⁻¹ * b ∈ Hhalf
      rw [show a⁻¹ * b = b / a by ring, mem_H]
      rcases g.lt_or_eq with g | g
      · exact Or.inl g
      · exact Or.inr ⟨g.symm, (Complex.mem_slitPlane_iff.1 h).resolve_right fun h => h g.symm⟩

theorem pow_pm (e : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (q : ℤ) (he : e ^ q = LinearEquiv.neg ℂ) (n : ℤ) (u : ℂ × ℂ) : ∃ x : ℂ, x ≠ 0 ∧ (e ^ (q * n)) u = x • u := by
  rw [zpow_mul, he]
  rcases neg_zpow_apply n u with h | h
  · exact ⟨1, one_ne_zero, by rw [h, one_smul]⟩
  · exact ⟨-1, by norm_num, by rw [h, neg_one_smul]⟩

/-- if `m ∤ k`, the ratios of `u` and `K^k u` are not both large -/
theorem K_big {m : ℕ} (hm : 3 ≤ m) {k : ℤ} (hdv : ¬ (m : ℤ) ∣ k) {R : ℝ} (hR0 : 3 / Real.sin (Real.pi / m) ≤ R) (u : ℂ × ℂ) (h1 : R * ‖u.1‖ < ‖u.2‖) :
    ¬ R * ‖((Keq (cc m) ^ k) u).1‖ < ‖((Keq (cc m) ^ k) u).2‖ := by
  intro h6
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set s1 := Real.sin (Real.pi / m) with hs1
  have hs : 0 < s1 := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith))
  have hs' : s1 ≤ 1 := Real.sin_le_one _
  have hRs : 3 ≤ R * s1 := (div_le_iff₀ hs).1 hR0
  have hRp : 0 < R := lt_of_lt_of_le (by positivity) hR0
  have ha := norm_nonneg u.1
  have hb := norm_nonneg u.2
  have h7 := sin_low hm hdv
  have h8 := K_pow_mem hm k u
  have h9 := congrArg (fun v : ℂ × ℂ => ‖v.1‖) h8
  have h10 := congrArg (fun v : ℂ × ℂ => ‖v.2‖) h8
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h9 h10
  rw [← hs1, abs_of_pos hs] at h9 h10
  have b1 : s1 * ‖u.2‖ - ‖u.1‖ ≤ s1 * ‖((Keq (cc m) ^ k) u).1‖ := by
    rw [h9]
    have c1 := norm_sub_le_norm_add (((Real.sin (k * (Real.pi / m)) : ℝ) : ℂ) * u.2) (((Real.sin ((k + 1) * (Real.pi / m)) : ℝ) : ℂ) * u.1)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_comm (((Real.sin (k * (Real.pi / m)) : ℝ) : ℂ) * u.2)] at c1
    have c2 := mul_le_mul_of_nonneg_right h7 hb
    have c3 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ((k + 1) * (Real.pi / m))) ha
    linarith
  have b2 : s1 * ‖((Keq (cc m) ^ k) u).2‖ ≤ ‖u.1‖ + ‖u.2‖ := by
    rw [h10]
    have c1 := norm_sub_le (-(((Real.sin (k * (Real.pi / m)) : ℝ) : ℂ) * u.1)) (((Real.sin ((k - 1) * (Real.pi / m)) : ℝ) : ℂ) * u.2)
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at c1
    have c2 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (k * (Real.pi / m))) ha
    have c3 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ((k - 1) * (Real.pi / m))) hb
    linarith
  have b3 := mul_lt_mul_of_pos_left h6 hs
  have b4 : R * (s1 * ‖u.2‖ - ‖u.1‖) ≤ R * (s1 * ‖((Keq (cc m) ^ k) u).1‖) := mul_le_mul_of_nonneg_left b1 hRp.le
  have b5 := mul_le_mul_of_nonneg_right hRs hb
  have b6 : 3 ≤ R := by nlinarith
  have b7 := mul_le_mul_of_nonneg_right b6 ha
  nlinarith

section End
variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

theorem orb_symm {p p' : S} (h : ∃ s, act s p = p') : ∃ s, act s p' = p := by
  obtain ⟨s, rfl⟩ := h; exact ⟨-s, by rw [← H.add, neg_add_cancel, H.zero]⟩

theorem orb_trans {p p' p'' : S} (h : ∃ s, act s p = p') (h' : ∃ s, act s p' = p'') : ∃ s, act s p = p'' := by
  obtain ⟨s, rfl⟩ := h; obtain ⟨s', rfl⟩ := h'; exact ⟨s' + s, H.add _ _ _⟩

theorem orb_same {t : ZMod (m + 2)} {p p' : S} (hp : W t p ∈ HH2) (hp' : W t p' ∈ HH2) (l : ℂ) (h : W t p' = l • W t p) : ∃ s, act s p = p' :=
  (orbit_iff H hp hp').2 ⟨0, l, by simp, by rw [zpow_zero, le_one]; exact h⟩

/-- on one orbit: positive real ratio -/
theorem orb_zero {t t' : ZMod (m + 2)} {p p' : S} (hp : W t p ∈ HH2) (hp' : W t' p' ∈ HH2) (h : ∃ s, act s p = p') (hJ : J (W t p) = 0) : ∃ l : ℂ, l ≠ 0 ∧ W t' p' = l • W t p := by
  obtain ⟨k, l, -, h2⟩ := (orbit_iff H hp hp').1 h
  have hM : mS m (J (W t p)) = LinearEquiv.neg ℂ := by unfold mS; rw [hJ]; simp
  obtain ⟨x, hx, e⟩ := pow_pm (LinearEquiv.neg ℂ) 1 (zpow_one _) k (W t p)
  rw [one_mul] at e
  rw [hM, e, smul_smul] at h2
  exact ⟨l * x, fun h0 => (HH2_ne hp').1 (by rw [h2, h0, zero_smul]; rfl), h2⟩

theorem orb_J {t t' : ZMod (m + 2)} {p p' : S} (hp : W t p ∈ HH2) (hp' : W t' p' ∈ HH2) (h : ∃ s, act s p = p') : ∃ x > 0, J (W t' p') = x * J (W t p) := by
  obtain ⟨k, l, -, h2⟩ := (orbit_iff H hp hp').1 h
  exact ⟨Complex.normSq l, Complex.normSq_pos.2 fun h0 => (HH2_ne hp').1 (by rw [h2, h0, zero_smul]; rfl), by rw [h2, J_smulC, J_zpow]⟩

/-- on one orbit: two large ratios in one chart are equal -/
theorem orb_big {t : ZMod (m + 2)} {R : ℝ} (hR0 : 3 / Real.sin (Real.pi / m) ≤ R) {p p' : S} (hp : W t p ∈ HH2) (hp' : W t p' ∈ HH2) (h : ∃ s, act s p = p')
    (h1 : R * ‖(W t p).1‖ < ‖(W t p).2‖) (h2 : R * ‖(W t p').1‖ < ‖(W t p').2‖) : ∃ l : ℂ, l ≠ 0 ∧ W t p' = l • W t p := by
  have hm := H.hm
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < Real.sin (Real.pi / m) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith))
  have hR3 : 3 ≤ R := le_trans (by rw [le_div_iff₀ hs]; linarith [Real.sin_le_one (Real.pi / m)]) hR0
  rcases eq_or_ne (J (W t p)) 0 with hJ | hJ
  · exact orb_zero H hp hp' h hJ
  obtain ⟨k, l, -, h5⟩ := (orbit_iff H hp hp').1 h
  have hl0 : l ≠ 0 := fun h0 => (HH2_ne hp').1 (by rw [h5, h0, zero_smul]; rfl)
  have hl := norm_pos_iff.2 hl0
  suffices hx : ∃ x : ℂ, x ≠ 0 ∧ (mS m (J (W t p)) ^ k) (W t p) = x • W t p by
    obtain ⟨x, x0, e⟩ := hx
    exact ⟨l * x, mul_ne_zero hl0 x0, by rw [h5, e, smul_smul]⟩
  have h6 : R * ‖((mS m (J (W t p)) ^ k) (W t p)).1‖ < ‖((mS m (J (W t p)) ^ k) (W t p)).2‖ := by
    rw [h5] at h2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul] at h2
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hl.le
    linarith
  rcases lt_or_gt_of_ne hJ with g | g
  · have hM : mS m (J (W t p)) = Keq (cc m) := if_pos g
    rw [hM] at h6 ⊢
    obtain ⟨n, rfl⟩ : (m : ℤ) ∣ k := by by_contra hc; exact K_big hm hc hR0 _ h1 h6
    exact pow_pm _ _ (LinearEquiv.ext fun u => by rw [zpow_natCast, K_pow_m hm]; rfl) n _
  · have hM : mS m (J (W t p)) = Seq := by unfold mS; rw [if_neg (not_lt.2 g.le), if_pos g]
    rw [hM] at h6 ⊢
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
      exact pow_pm _ _ (LinearEquiv.ext fun u => by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two, LinearEquiv.mul_apply, Seq_sq]; rfl) n _
    · exfalso
      rw [(Seq_zpow k _ hk).1, (Seq_zpow k _ hk).2] at h6
      nlinarith [norm_nonneg (W t p).1, norm_nonneg (W t p).2]

/-- from the chart `t - 1` to the chart `t`, for a ratio that is not real -/
theorem conv {t : ZMod (m + 2)} {p : S} (hp : W (t - 1) p ∈ HH2) :
    (0 < J (W (t - 1) p) → ∃ p', (∃ s, act s p = p') ∧ W t p' ∈ HH2 ∧ ∃ l : ℂ, l ≠ 0 ∧ W t p' = l • (-(W (t - 1) p).2, (W (t - 1) p).1)) ∧
    (J (W (t - 1) p) < 0 → ∃ p', (∃ s, act s p = p') ∧ W t p' ∈ HH2 ∧ ∃ l : ℂ, l ≠ 0 ∧ W t p' = l • (-(W (t - 1) p).2, (W (t - 1) p).1 + cc m * (W (t - 1) p).2)) := by
  set u := W (t - 1) p with hu
  obtain ⟨z1, z2⟩ := HH2_ne hp
  have shift : ∀ q : S, W t (act ((((-1 : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I) q) = W (t - 1 - 1) q := fun q => by
    rw [act_pi H]; congr 1; push_cast; ring
  have fin : ∀ k : ℤ, k * dS (J u) = -1 → ∀ v, (mS m (J u) ^ k) u = v → v.1 ≠ 0 → v.2 / v.1 ∈ Complex.slitPlane →
      ∃ p', (∃ s, act s p = p') ∧ W t p' ∈ HH2 ∧ ∃ l : ℂ, l ≠ 0 ∧ W t p' = l • v := fun k hk v hv h1 h2 => by
    obtain ⟨l, l0, hl⟩ := hh_mul h1 h2
    obtain ⟨s, hs⟩ := reach H hp k l (by rw [← hu, hv]; exact hl)
    rw [← hu, hk, hv, show t - 1 + ((-1 : ℤ) : ZMod (m + 2)) = t - 1 - 1 by push_cast; ring] at hs
    refine ⟨_, ⟨_, H.add ((((-1 : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I) s p⟩, ?_, l, l0, ?_⟩
    · rw [shift, hs]; exact hl
    · rw [shift, hs]
  have sl : ∀ v : ℂ × ℂ, v.1 ≠ 0 → J v ≠ 0 → v.2 / v.1 ∈ Complex.slitPlane := fun v h1 h2 => by
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    have : (v.2 / v.1).im = J v / Complex.normSq v.1 := by rw [Complex.div_im]; unfold J; ring
    rw [this]; exact div_ne_zero h2 (Complex.normSq_pos.2 h1).ne'
  constructor
  · intro h1
    have hd : dS (J u) = -1 := by unfold dS; rw [if_neg (not_lt.2 h1.le), if_pos h1]
    have hm' : mS m (J u) = Seq := by unfold mS; rw [if_neg (not_lt.2 h1.le), if_pos h1]
    have e : (mS m (J u) ^ (1 : ℤ)) u = (-u.2, u.1) := by rw [zpow_one, hm']; rfl
    exact fin 1 (by rw [hd]; norm_num) _ e (neg_ne_zero.2 z2) (sl _ (neg_ne_zero.2 z2) (by rw [← e, J_zpow]; exact h1.ne'))
  · intro h1
    have hd : dS (J u) = 1 := by unfold dS; rw [if_pos h1]
    have hm' : mS m (J u) = Keq (cc m) := by unfold mS; rw [if_pos h1]
    have e : (mS m (J u) ^ (-1 : ℤ)) u = (-u.2, u.1 + cc m * u.2) := by rw [zpow_neg, zpow_one, hm']; rfl
    exact fin (-1) (by rw [hd]; norm_num) _ e (neg_ne_zero.2 z2) (sl _ (neg_ne_zero.2 z2) (by rw [← e, J_zpow]; exact h1.ne))

end End

end CLRANK2

namespace CLRANK2

open CLCHART
open Topology Filter

/-- the coordinate at the end `t`: `τ(p)` is the solution of `u = 1/τ + κ log τ`, `κ = i c/(2π)`, near `1/u`; on the chart `t - 1` the ratio is `-1/u` -/
noncomputable def tauE {S : Type} {m : ℕ} (W : ZMod (m + 2) → S → ℂ × ℂ) (t : ZMod (m + 2)) (p : S) : ℂ :=
  open Classical in if W t p ∈ HH2 then Te (ke m) 0 ((W t p).2 / (W t p).1) else Te (ke m) (Real.pi * Complex.I) ((W (t - 1) p).1 / (W (t - 1) p).2)

theorem slit_inv {y : ℂ} (hy : y ∈ Complex.slitPlane) : y⁻¹ ∈ Complex.slitPlane := by
  have n := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero hy)
  rw [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im]
  rcases Complex.mem_slitPlane_iff.1 hy with h | h
  · exact Or.inl (div_pos h n)
  · exact Or.inr (div_ne_zero (neg_ne_zero.2 h) n.ne')

section End
variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

theorem tau_A {t : ZMod (m + 2)} {p : S} (h : W t p ∈ HH2) : tauE W t p = Te (ke m) 0 ((W t p).2 / (W t p).1) := by unfold tauE; rw [if_pos h]

theorem tau_B {t : ZMod (m + 2)} {p : S} (h : W (t - 1) p ∈ HH2) : tauE W t p = Te (ke m) (Real.pi * Complex.I) ((W (t - 1) p).1 / (W (t - 1) p).2) := by
  unfold tauE; rw [if_neg]
  intro h'
  have h1 := H.uniq _ _ _ h h'
  have h2 : ((1 : ℕ) : ZMod (m + 2)) = 0 := by push_cast; linear_combination -h1
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  omega

/-- a point with a given ratio -/
theorem pt_of (t : ZMod (m + 2)) {a b : ℂ} (ha : a ≠ 0) (h : b / a ∈ Complex.slitPlane) : ∃ p, W t p ∈ HH2 ∧ ∃ l : ℂ, l ≠ 0 ∧ W t p = l • (a, b) := by
  obtain ⟨l, l0, hl⟩ := hh_mul ha h
  obtain ⟨p, hp⟩ := H.surj t _ hl
  exact ⟨p, by rw [hp]; exact hl, l, l0, hp⟩

/-- from a small ratio in the chart `t - 1` to a large ratio in the chart `t` -/
theorem conv_big {t : ZMod (m + 2)} {R : ℝ} (hR : 0 < R) {p : S} (hp : W (t - 1) p ∈ HH2) (hJ : J (W (t - 1) p) ≠ 0) (h : (R + 2) * ‖(W (t - 1) p).2‖ < ‖(W (t - 1) p).1‖) :
    ∃ q, (∃ s, act s p = q) ∧ W t q ∈ HH2 ∧ R * ‖(W t q).1‖ < ‖(W t q).2‖ ∧ (W t q).2 / (W t q).1 = -((W (t - 1) p).1 / (W (t - 1) p).2) - (if J (W (t - 1) p) < 0 then (cc m : ℂ) else 0) := by
  have hc := cc_pos H.hm
  obtain ⟨c1, c2⟩ := conv H hp
  obtain ⟨b1, b2⟩ := HH2_ne hp
  set u := W (t - 1) p with hu
  have n2 := norm_pos_iff.2 b2
  rcases lt_or_gt_of_ne hJ with g | g
  · obtain ⟨q, hq, q1, l, l0, q2⟩ := c2 g
    refine ⟨q, hq, q1, ?_, ?_⟩
    · rw [q2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_neg, mul_left_comm]
      refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.2 l0)
      have g2 := norm_sub_norm_le u.1 (-((cc m : ℂ) * u.2))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at g2
      nlinarith [cc_le m]
    · rw [q2, if_pos g]; show l * (u.1 + cc m * u.2) / (l * -u.2) = _
      rw [mul_div_mul_left _ _ l0]; field_simp; ring
  · obtain ⟨q, hq, q1, l, l0, q2⟩ := c1 g
    refine ⟨q, hq, q1, ?_, ?_⟩
    · rw [q2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_neg, mul_left_comm]
      exact mul_lt_mul_of_pos_left (by nlinarith) (norm_pos_iff.2 l0)
    · rw [q2, if_neg (not_lt.2 g.le)]; show l * u.1 / (l * -u.2) = _
      rw [mul_div_mul_left _ _ l0, div_neg, sub_zero]

/-- mixed case: equal values if and only if one orbit -/
theorem tau_AB {t : ZMod (m + 2)} {R : ℝ} (hR0 : 3 / Real.sin (Real.pi / m) ≤ R) (hR1 : Real.exp 200 ≤ R) {p p' : S} (hp : W t p ∈ HH2) (hp' : W (t - 1) p' ∈ HH2)
    (h1 : (R + 2) * ‖(W t p).1‖ < ‖(W t p).2‖) (h2 : (R + 2) * ‖(W (t - 1) p').2‖ < ‖(W (t - 1) p').1‖) : tauE W t p = tauE W t p' ↔ ∃ s, act s p = p' := by
  have hm := H.hm
  have hc := cc_pos hm
  obtain ⟨a1, a2⟩ := HH2_ne hp
  obtain ⟨b1, b2⟩ := HH2_ne hp'
  rw [tau_A H hp, tau_B H hp']
  set u := W t p with hu
  set u' := W (t - 1) p' with hu'
  have n1 := norm_pos_iff.2 a1
  have n2 := norm_pos_iff.2 b2
  have R0 : 0 < R := lt_of_lt_of_le (Real.exp_pos _) hR1
  have hs : u.2 / u.1 ∈ Complex.slitPlane := slit_of hp.1 hp.2
  have hs' : u'.1 / u'.2 ∈ Complex.slitPlane := slit_of hp'.2 hp'.1
  have y1 : R + 2 < ‖u.2 / u.1‖ := by rw [norm_div, lt_div_iff₀ n1]; exact h1
  have y2 : R + 2 < ‖u'.1 / u'.2‖ := by rw [norm_div, lt_div_iff₀ n2]; exact h2
  have big1 : R * ‖u.1‖ < ‖u.2‖ := by nlinarith
  have Jy : J u' = -(u'.1 / u'.2).im * Complex.normSq u'.2 := by
    have : (u'.1 / u'.2).im = -J u' / Complex.normSq u'.2 := by rw [Complex.div_im]; unfold J; ring
    rw [this]; have := (Complex.normSq_pos.2 b2).ne'; field_simp
  have N2 := Complex.normSq_pos.2 b2
  obtain ⟨c1, c2⟩ := conv H hp'
  rw [← hu'] at c1 c2
  constructor
  · intro h
    rcases Te_AB hm (by linarith) (by linarith) hs hs' h with ⟨g, e⟩ | ⟨g, e⟩
    · have hJ : 0 < J u' := by rw [Jy, e, Complex.neg_im, neg_neg]; exact mul_pos g N2
      obtain ⟨q, hq, q1, l, l0, q2⟩ := c1 hJ
      refine orb_trans H ?_ (orb_symm H hq)
      refine orb_same H hp q1 (l * -u'.2 / u.1) ?_
      rw [q2, ← hu]
      have e2 : u'.1 = -(u.2 / u.1) * u'.2 := by rw [← e, div_mul_cancel₀ _ b2]
      refine Prod.ext ?_ ?_
      · show l * -u'.2 = l * -u'.2 / u.1 * u.1; field_simp
      · show l * u'.1 = l * -u'.2 / u.1 * u.2; rw [e2]; ring
    · have hJ : J u' < 0 := by
        rw [Jy, e, Complex.neg_im, neg_neg, Complex.add_im, Complex.ofReal_im, add_zero]; exact mul_neg_of_neg_of_pos g N2
      obtain ⟨q, hq, q1, l, l0, q2⟩ := c2 hJ
      refine orb_trans H ?_ (orb_symm H hq)
      refine orb_same H hp q1 (l * -u'.2 / u.1) ?_
      rw [q2, ← hu]
      have e2 : u'.1 = -(u.2 / u.1 + cc m) * u'.2 := by rw [← e, div_mul_cancel₀ _ b2]
      refine Prod.ext ?_ ?_
      · show l * -u'.2 = l * -u'.2 / u.1 * u.1; field_simp
      · show l * (u'.1 + cc m * u'.2) = l * -u'.2 / u.1 * u.2; rw [e2]; ring
  · intro h
    rcases lt_trichotomy (J u') 0 with g | g | g
    · obtain ⟨q, hq, q1, l, l0, q2⟩ := c2 g
      have nl := norm_pos_iff.2 l0
      have big2 : R * ‖(W t q).1‖ < ‖(W t q).2‖ := by
        rw [q2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_neg, mul_left_comm]
        refine mul_lt_mul_of_pos_left ?_ nl
        have g2 := norm_sub_norm_le u'.1 (-((cc m : ℂ) * u'.2))
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at g2
        nlinarith [cc_le m]
      obtain ⟨x, x0, e⟩ := orb_big H hR0 hp q1 (orb_trans H h hq) big1 big2
      have e1 : u.2 / u.1 = -(u'.1 / u'.2) - cc m := by
        have f1 : l * -u'.2 = x * u.1 := by have := congrArg Prod.fst (q2.symm.trans e); exact this
        have f2 : l * (u'.1 + cc m * u'.2) = x * u.2 := by have := congrArg Prod.snd (q2.symm.trans e); exact this
        have f3 : u.2 / u.1 = (x * u.2) / (x * u.1) := by rw [mul_div_mul_left _ _ x0]
        rw [f3, ← f1, ← f2, mul_div_mul_left _ _ l0]; field_simp; ring
      have e2 : u'.1 / u'.2 = -(u.2 / u.1 + cc m) := by rw [e1]; ring
      have im1 : (u.2 / u.1).im < 0 := by
        have h3 : (u'.1 / u'.2).im = -(u.2 / u.1).im := by rw [e2, Complex.neg_im, Complex.add_im, Complex.ofReal_im, add_zero]
        rw [Jy, h3, neg_neg] at g
        by_contra hc'; push Not at hc'
        linarith [mul_nonneg hc' N2.le]
      rw [e2]; exact Te_BA2 hm im1 (by linarith) (by rw [← norm_neg, ← e2]; linarith)
    · exfalso
      obtain ⟨x, x0, e⟩ := orb_zero H hp' hp (orb_symm H h) g
      rw [← hu, ← hu'] at e
      have nx := norm_pos_iff.2 x0
      rw [e, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul] at h1
      have : (R + 2) * ‖u'.1‖ < ‖u'.2‖ := by by_contra hc'; push Not at hc'; nlinarith
      nlinarith [norm_nonneg u'.1, norm_nonneg u'.2]
    · obtain ⟨q, hq, q1, l, l0, q2⟩ := c1 g
      have nl := norm_pos_iff.2 l0
      have big2 : R * ‖(W t q).1‖ < ‖(W t q).2‖ := by
        rw [q2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_neg, mul_left_comm]
        exact mul_lt_mul_of_pos_left (by nlinarith) nl
      obtain ⟨x, x0, e⟩ := orb_big H hR0 hp q1 (orb_trans H h hq) big1 big2
      have e1 : u.2 / u.1 = -(u'.1 / u'.2) := by
        have f1 : l * -u'.2 = x * u.1 := by have := congrArg Prod.fst (q2.symm.trans e); exact this
        have f2 : l * u'.1 = x * u.2 := by have := congrArg Prod.snd (q2.symm.trans e); exact this
        have f3 : u.2 / u.1 = (x * u.2) / (x * u.1) := by rw [mul_div_mul_left _ _ x0]
        rw [f3, ← f1, ← f2, mul_div_mul_left _ _ l0, div_neg]
      have e2 : u'.1 / u'.2 = -(u.2 / u.1) := by rw [e1, neg_neg]
      have im1 : 0 < (u.2 / u.1).im := by
        rw [Jy, e2, Complex.neg_im, neg_neg] at g
        by_contra hc'; push Not at hc'
        linarith [mul_nonpos_of_nonpos_of_nonneg hc' N2.le]
      rw [e2]; exact Te_BA1 im1

/-- The function `τ` on the end `t` is constant on the orbits, separates the orbits, tends to `0` exactly at the end, takes each small value that is not `0`, and is holomorphic with a derivative that is not zero in the ratio. -/
theorem end_punct (t : ZMod (m + 2)) : ∃ R > 0, ∃ τ : S → ℂ, (∀ p ∈ endAll W t R, τ p ≠ 0) ∧
    (∀ p ∈ endAll W t R, ∀ p' ∈ endAll W t R, τ p = τ p' ↔ ∃ s, act s p = p') ∧
    (∀ ε > 0, ∃ R' ≥ R, ∀ p ∈ endAll W t R', ‖τ p‖ < ε) ∧
    (∀ R' ≥ R, ∃ ε > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ε → ∃ p ∈ endAll W t R', τ p = z) ∧
    (∀ p, W t p ∈ HH2 → R * ‖(W t p).1‖ < ‖(W t p).2‖ → ∃ σ : ℂ, τ p = Complex.exp (-σ) ∧ (W t p).2 / (W t p).1 = Complex.exp σ - ((cc m / (2 * Real.pi) : ℝ) : ℂ) * Complex.I * σ) ∧
    (∀ p₀, 0 < (W t p₀).1.im → 0 < (W t p₀).2.im → R * ‖(W t p₀).1‖ < ‖(W t p₀).2‖ →
      ∃ (h : ℂ → ℂ) (d : ℂ), d ≠ 0 ∧ HasDerivAt h d ((W t p₀).2 / (W t p₀).1) ∧ ∀ᶠ p in 𝓝 p₀, τ p = h ((W t p).2 / (W t p).1)) ∧
    (∀ p₀, 0 < (W (t - 1) p₀).1.im → 0 < (W (t - 1) p₀).2.im → R * ‖(W (t - 1) p₀).2‖ < ‖(W (t - 1) p₀).1‖ →
      ∃ (h : ℂ → ℂ) (d : ℂ), d ≠ 0 ∧ HasDerivAt h d ((W (t - 1) p₀).2 / (W (t - 1) p₀).1) ∧ ∀ᶠ p in 𝓝 p₀, τ p = h ((W (t - 1) p).2 / (W (t - 1) p).1)) := by
  have hm := H.hm
  have hk := ke_norm hm
  have hpi := Real.pi_gt_three
  have z0 : |(0 : ℂ).im| ≤ Real.pi := by simp [Real.pi_pos.le]
  have p0 : |((Real.pi : ℂ) * Complex.I).im| ≤ Real.pi := by rw [piI_im, abs_of_pos Real.pi_pos]
  set R0 := max (3 / Real.sin (Real.pi / m)) (Real.exp 200) with hR0
  have r1 : 3 / Real.sin (Real.pi / m) ≤ R0 := le_max_left _ _
  have r2 : Real.exp 200 ≤ R0 := le_max_right _ _
  have r3 : 0 < R0 := lt_of_lt_of_le (Real.exp_pos _) r2
  -- the size of the ratios
  have szA : ∀ {R' : ℝ} {q : S}, W t q ∈ HH2 → R' * ‖(W t q).1‖ < ‖(W t q).2‖ → R' < ‖(W t q).2 / (W t q).1‖ := fun h1 h2 => by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 (HH2_ne h1).1)]; exact h2
  have szB : ∀ {R' : ℝ} {q : S}, W (t - 1) q ∈ HH2 → R' * ‖(W (t - 1) q).2‖ < ‖(W (t - 1) q).1‖ → R' < ‖(W (t - 1) q).1 / (W (t - 1) q).2‖ := fun h1 h2 => by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 (HH2_ne h1).2)]; exact h2
  refine ⟨R0 + 2, by linarith, tauE W t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p (⟨h1, -⟩ | ⟨h1, -⟩)
    · rw [tau_A H h1]; exact Te_ne _ _ _
    · rw [tau_B H h1]; exact Te_ne _ _ _
  · rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩) p' (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
    · obtain ⟨a1, a2⟩ := HH2_ne h1
      obtain ⟨b1, b2⟩ := HH2_ne h1'
      have s1 := szA h1 h2
      have s2 := szA h1' h2'
      rw [tau_A H h1, tau_A H h1']
      constructor
      · intro h
        have e := Te_inj hm (β := 0) rfl z0 (by simp) (by simp) (by linarith) (by linarith) (slit_of h1.1 h1.2) (slit_of h1'.1 h1'.2) h
        refine orb_same H h1 h1' ((W t p').1 / (W t p).1) (Prod.ext ?_ ?_)
        · show (W t p').1 = (W t p').1 / (W t p).1 * (W t p).1; field_simp
        · show (W t p').2 = (W t p').1 / (W t p).1 * (W t p).2
          rw [div_eq_div_iff a1 b1] at e; rw [div_mul_eq_mul_div, eq_div_iff a1]; linear_combination -e
      · intro h
        obtain ⟨x, x0, e⟩ := orb_big H r1 h1 h1' h (by nlinarith [norm_nonneg (W t p).1]) (by nlinarith [norm_nonneg (W t p').1])
        rw [e]; congr 1; exact (mul_div_mul_left _ _ x0).symm
    · exact tau_AB H r1 r2 h1 h1' h2 h2'
    · rw [eq_comm, tau_AB H r1 r2 h1' h1 h2' h2]; exact ⟨orb_symm H, orb_symm H⟩
    · obtain ⟨a1, a2⟩ := HH2_ne h1
      obtain ⟨b1, b2⟩ := HH2_ne h1'
      have s1 := szB h1 h2
      have s2 := szB h1' h2'
      constructor
      · intro h
        rw [tau_B H h1, tau_B H h1'] at h
        have e := Te_inj hm piI_re p0 (by rw [Complex.exp_pi_mul_I]; simp) (by rw [Complex.exp_pi_mul_I]; norm_num) (by linarith) (by linarith) (slit_of h1.2 h1.1) (slit_of h1'.2 h1'.1) h
        refine orb_same H h1 h1' ((W (t - 1) p').1 / (W (t - 1) p).1) (Prod.ext ?_ ?_)
        · show (W (t - 1) p').1 = (W (t - 1) p').1 / (W (t - 1) p).1 * (W (t - 1) p).1; field_simp
        · show (W (t - 1) p').2 = (W (t - 1) p').1 / (W (t - 1) p).1 * (W (t - 1) p).2
          rw [div_eq_div_iff a2 b2] at e; rw [div_mul_eq_mul_div, eq_div_iff a1]; linear_combination e
      · intro h
        rcases eq_or_ne (J (W (t - 1) p)) 0 with hJ | hJ
        · obtain ⟨x, x0, e⟩ := orb_zero H h1 h1' h hJ
          rw [tau_B H h1, tau_B H h1', e]; congr 1; exact (mul_div_mul_left _ _ x0).symm
        · obtain ⟨x, x0, ex⟩ := orb_J H h1 h1' h
          have hJ' : J (W (t - 1) p') ≠ 0 := by rw [ex]; exact mul_ne_zero x0.ne' hJ
          have sg : J (W (t - 1) p') < 0 ↔ J (W (t - 1) p) < 0 := by rw [ex]; constructor <;> intro g <;> nlinarith
          obtain ⟨q, k1, k2, k3, k4⟩ := conv_big H r3 h1 hJ h2
          obtain ⟨q', k1', k2', k3', k4'⟩ := conv_big H r3 h1' hJ' h2'
          obtain ⟨y, y0, ey⟩ := orb_big H r1 k2 k2' (orb_trans H (orb_symm H k1) (orb_trans H h k1')) k3 k3'
          have e1 : (W t q').2 / (W t q').1 = (W t q).2 / (W t q).1 := by rw [ey]; exact mul_div_mul_left _ _ y0
          rw [k4, k4'] at e1; simp only [sg] at e1
          have e2 : (W (t - 1) p).1 / (W (t - 1) p).2 = (W (t - 1) p').1 / (W (t - 1) p').2 := by linear_combination e1
          rw [tau_B H h1, tau_B H h1', e2]
  · intro ε hε
    refine ⟨max (R0 + 2) (2 / ε), le_max_left _ _, ?_⟩
    have fin : ∀ β y : ℂ, β.re = 0 → |β.im| ≤ Real.pi → max (R0 + 2) (2 / ε) < ‖y‖ → ‖Te (ke m) β y‖ < ε := fun β y g1 g2 g3 => by
      have g4 := (max_lt_iff.1 g3).1
      have g5 := (max_lt_iff.1 g3).2
      have g6 : 0 < ‖y‖ := by linarith
      refine (Te_norm hk g1 g2 (by linarith)).trans_lt ?_
      rw [div_lt_iff₀ g6]; rw [div_lt_iff₀ hε] at g5; linarith
    rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [tau_A H h1]; exact fin _ _ rfl z0 (szA h1 h2)
    · rw [tau_B H h1]; exact fin _ _ piI_re p0 (szB h1 h2)
  · intro R' hR'
    have R'0 : 0 < R' := by linarith
    set X := max 201 (Real.log (2 * R')) with hX
    refine ⟨Real.exp (-X), Real.exp_pos _, fun z hz hz1 => ?_⟩
    have zn := norm_pos_iff.2 hz
    have hre : X < (-Complex.log z).re := by
      rw [Complex.neg_re, Complex.log_re]
      have := (Real.log_lt_iff_lt_exp zn).2 hz1; linarith
    have hre1 : 201 ≤ (-Complex.log z).re := (le_max_left _ _).trans hre.le
    have hre2 : R' < Real.exp (-Complex.log z).re / 2 := by
      have := (Real.log_lt_iff_lt_exp (by linarith : (0 : ℝ) < 2 * R')).1 (lt_of_le_of_lt (le_max_right _ _) hre); linarith
    have him : (-Complex.log z).im = -z.arg := by rw [Complex.neg_im, Complex.log_im]
    have i1 := Complex.neg_pi_lt_arg z
    have i2 := Complex.arg_le_pi z
    have ptA : ∀ y ∈ Complex.slitPlane, R' < ‖y‖ → ∃ p ∈ endAll W t R', tauE W t p = Te (ke m) 0 y := fun y hy g => by
      obtain ⟨p, h1, l, l0, h2⟩ := pt_of H t one_ne_zero (b := y) (by rwa [div_one])
      have nl := norm_pos_iff.2 l0
      refine ⟨p, Or.inl ⟨h1, ?_⟩, ?_⟩
      · rw [h2]; show R' * ‖l * 1‖ < ‖l * y‖; rw [norm_mul, norm_mul, norm_one, mul_one, mul_comm]; exact mul_lt_mul_of_pos_left g nl
      · rw [tau_A H h1, h2]; congr 1; show l * y / (l * 1) = y; field_simp
    have ptB : ∀ y ∈ Complex.slitPlane, R' < ‖y‖ → ∃ p ∈ endAll W t R', tauE W t p = Te (ke m) (Real.pi * Complex.I) y := fun y hy g => by
      have y0 := Complex.slitPlane_ne_zero hy
      obtain ⟨p, h1, l, l0, h2⟩ := pt_of H (t - 1) y0 (b := 1) (by rw [one_div]; exact slit_inv hy)
      have nl := norm_pos_iff.2 l0
      refine ⟨p, Or.inr ⟨h1, ?_⟩, ?_⟩
      · rw [h2]; show R' * ‖l * 1‖ < ‖l * y‖; rw [norm_mul, norm_mul, norm_one, mul_one, mul_comm]; exact mul_lt_mul_of_pos_left g nl
      · rw [tau_B H h1, h2]; congr 1; show l * y / (l * 1) = y; field_simp
    have ez : Complex.exp (Complex.log z) = z := Complex.exp_log hz
    by_cases c1 : |z.arg| ≤ Real.pi / 2
    · obtain ⟨y, y1, y2, y3⟩ := Te_onto hm (β := 0) (σ := -Complex.log z) rfl z0 hre1 (by rw [him, Complex.zero_im, sub_zero, abs_neg]; exact c1)
      obtain ⟨p, q1, q2⟩ := ptA y y1 (by linarith)
      exact ⟨p, q1, by rw [q2, y3, neg_neg, ez]⟩
    · rcases le_or_gt z.arg 0 with c2 | c2
      · rw [abs_of_nonpos c2] at c1; push Not at c1
        obtain ⟨y, y1, y2, y3⟩ := Te_onto hm (σ := -Complex.log z) piI_re p0 hre1 (by rw [him, piI_im, abs_le]; constructor <;> linarith)
        obtain ⟨p, q1, q2⟩ := ptB y y1 (by linarith)
        exact ⟨p, q1, by rw [q2, y3, neg_neg, ez]⟩
      · rw [abs_of_pos c2] at c1; push Not at c1
        have sre : (-Complex.log z + 2 * Real.pi * Complex.I).re = (-Complex.log z).re := by simp
        have sim : (-Complex.log z + 2 * Real.pi * Complex.I).im = -z.arg + 2 * Real.pi := by rw [Complex.add_im, him]; simp
        obtain ⟨y, y1, y2, y3⟩ := Te_onto hm (σ := -Complex.log z + 2 * Real.pi * Complex.I) piI_re p0 (by rw [sre]; exact hre1) (by rw [sim, piI_im, abs_le]; constructor <;> linarith)
        rw [sre] at y2
        obtain ⟨p, q1, q2⟩ := ptB y y1 (by linarith)
        exact ⟨p, q1, by rw [q2, y3, neg_add, neg_neg, Complex.exp_add, ez, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp⟩
  · intro p h1 h2
    have e := (Te_dat hm (β := 0) (y := (W t p).2 / (W t p).1) rfl z0 (show Real.exp 200 ≤ _ by linarith [szA h1 h2])).2
    rw [Complex.exp_zero, mul_one] at e
    exact ⟨_, tau_A H h1, e.symm⟩
  · intro p₀ i1 i2 h2
    have h1 : W t p₀ ∈ HH2 := ⟨mem_H.2 (Or.inl i1), mem_H.2 (Or.inl i2)⟩
    obtain ⟨d, d0, hd⟩ := Te_deriv hk (β := 0) rfl z0 (slit_of h1.1 h1.2) (show Real.exp 200 < _ by linarith [szA h1 h2])
    refine ⟨_, d, d0, hd, ?_⟩
    have c1 : Continuous fun p => W t p := (H.ind t).continuous
    filter_upwards [(isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_fst.comp c1))).mem_nhds i1, (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_snd.comp c1))).mem_nhds i2] with p e1 e2
    exact tau_A H ⟨mem_H.2 (Or.inl e1), mem_H.2 (Or.inl e2)⟩
  · intro p₀ i1 i2 h2
    have h1 : W (t - 1) p₀ ∈ HH2 := ⟨mem_H.2 (Or.inl i1), mem_H.2 (Or.inl i2)⟩
    obtain ⟨a1, a2⟩ := HH2_ne h1
    obtain ⟨d, d0, hd⟩ := Te_deriv hk piI_re p0 (slit_of h1.2 h1.1) (show Real.exp 200 < _ by linarith [szB h1 h2])
    have x0 : (W (t - 1) p₀).2 / (W (t - 1) p₀).1 ≠ 0 := div_ne_zero a2 a1
    have hd' := HasDerivAt.comp ((W (t - 1) p₀).2 / (W (t - 1) p₀).1) (h := fun x : ℂ => x⁻¹) (by rw [inv_div]; exact hd) (hasDerivAt_inv x0)
    refine ⟨_, _, mul_ne_zero d0 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 x0))), hd', ?_⟩
    have c1 : Continuous fun p => W (t - 1) p := (H.ind (t - 1)).continuous
    filter_upwards [(isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_fst.comp c1))).mem_nhds i1, (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_snd.comp c1))).mem_nhds i2] with p e1 e2
    rw [tau_B H ⟨mem_H.2 (Or.inl e1), mem_H.2 (Or.inl e2)⟩, Function.comp_apply, inv_div]

/-- the ends with their rays: different classes modulo `2` have no common orbit -/
theorem endAll_disj : ∃ R > 0, ∀ t t' : ZMod (m + 2), (∃ p ∈ endAll W t R, ∃ s, act s p ∈ endAll W t' R) → ∃ n : ℤ, t' = t + ((2 * n : ℤ) : ZMod (m + 2)) := by
  obtain ⟨R1, hR1, hd⟩ := end_disj H
  set R := max R1 1 with hR
  have R0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have R3 : 1 ≤ R := le_max_right _ _
  have up : ∀ {t : ZMod (m + 2)} {q : S}, q ∈ endSet W t R → q ∈ endSet W t R1 := fun h => ⟨h.1, (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_lt h.2⟩
  have red : ∀ (t : ZMod (m + 2)) (p : S), p ∈ endAll W t (R + 2) → (∃ q, (∃ s, act s p = q) ∧ q ∈ endSet W t R) ∨
      (W (t - 1) p ∈ HH2 ∧ (R + 2) * ‖(W (t - 1) p).2‖ < ‖(W (t - 1) p).1‖ ∧ J (W (t - 1) p) = 0) := fun t p hp => by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨p, ⟨0, H.zero p⟩, h1, by nlinarith [norm_nonneg (W t p).1]⟩
    · rcases eq_or_ne (J (W (t - 1) p)) 0 with g | g
      · exact Or.inr ⟨h1, h2, g⟩
      · obtain ⟨q, k1, k2, k3, -⟩ := conv_big H R0 h1 g h2
        exact Or.inl ⟨q, k1, k2, k3⟩
  -- a positive real ratio is constant on the orbit
  have no : ∀ {t t' : ZMod (m + 2)} {p q : S}, W (t' - 1) p ∈ HH2 → (R + 2) * ‖(W (t' - 1) p).2‖ < ‖(W (t' - 1) p).1‖ → J (W (t' - 1) p) = 0 → q ∈ endSet W t R → (∃ s, act s p = q) → False := fun {t t' p q} h1 h2 h3 h4 h5 => by
    obtain ⟨l, l0, e⟩ := orb_zero H h1 h4.1 h5 h3
    have h6 := h4.2
    rw [e, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, mul_left_comm] at h6
    have h7 := lt_of_mul_lt_mul_left h6 (norm_nonneg l)
    nlinarith [norm_nonneg (W (t' - 1) p).1, norm_nonneg (W (t' - 1) p).2]
  refine ⟨R + 2, by linarith, fun t t' ⟨p, hp, s, hs⟩ => ?_⟩
  rcases red t p hp with ⟨q, k1, k2⟩ | ⟨k1, k2, k3⟩ <;> rcases red t' _ hs with ⟨q', k1', k2'⟩ | ⟨k1', k2', k3'⟩
  · obtain ⟨s', e⟩ := orb_trans H (orb_symm H k1) (orb_trans H ⟨s, rfl⟩ k1')
    exact hd t t' ⟨q, up k2, s', by rw [e]; exact up k2'⟩
  · exact (no k1' k2' k3' k2 (orb_trans H (orb_symm H ⟨s, rfl⟩) k1)).elim
  · exact (no k1 k2 k3 k2' (orb_trans H ⟨s, rfl⟩ k1')).elim
  · obtain ⟨k, l, h4, -⟩ := (orbit_iff H k1 k1').1 ⟨s, rfl⟩
    refine ⟨-k, ?_⟩
    rw [k3] at h4
    have h5 : dS 0 = -2 := by simp [dS]
    rw [h5] at h4
    have h6 : t' = t + ((k * -2 : ℤ) : ZMod (m + 2)) := by linear_combination h4
    rw [h6]; congr 2; ring

/-- all orbits outside the ends meet one compact set -/
theorem core_all (R : ℝ) (hR : 0 < R) : ∃ Q : Set S, IsCompact Q ∧ ∀ p, ∃ s, act s p ∈ Q ∨ ∃ t, act s p ∈ endAll W t R := by
  obtain ⟨Q, hQ, h⟩ := core_cpt H R hR
  refine ⟨Q, hQ, fun p => ?_⟩
  obtain ⟨s, h1 | ⟨t, h1, h2 | h2⟩⟩ := h p
  · exact ⟨s, Or.inl h1⟩
  · exact ⟨s, Or.inr ⟨t, Or.inl ⟨h1, h2⟩⟩⟩
  · exact ⟨s, Or.inr ⟨t + 1, Or.inr (by rw [add_sub_cancel_right]; exact ⟨h1, h2⟩)⟩⟩

end End

end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)
open Topology Filter

theorem exp_root {m k : ℕ} (hk : k ≠ 0) {c : ℂ} (hc : c ≠ 0) : ∃ s : ℂ, Complex.exp (2 * s / ((m : ℂ) + 2)) ^ k = c := by
  have hL : (m : ℂ) + 2 ≠ 0 := by have : ((m : ℝ) + 2 : ℝ) ≠ 0 := by positivity
                                  exact_mod_cast this
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  refine ⟨((m : ℂ) + 2) * Complex.log c / (2 * k), ?_⟩
  rw [← Complex.exp_nat_mul]
  conv_rhs => rw [← Complex.exp_log hc]
  congr 1; field_simp

section Lim
variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)
include H

theorem end_mono {t : ZMod (m + 2)} {R R' : ℝ} (h : R ≤ R') : endSet W t R' ⊆ endSet W t R := fun _ hp => ⟨hp.1, (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt hp.2⟩

theorem cc8_no (t : ZMod (m + 2)) (g : S → ℂ) (hg : g = expF W t ∨ g = fun p => (expF W t p)⁻¹) :
    (¬ ∃ y : ℂ, ∀ ε > 0, ∃ R > 0, ∀ p ∈ endSet W t R, ‖g p - y‖ < ε) ∧ ¬ ∀ C : ℝ, ∃ R > 0, ∀ p ∈ endSet W t R, C < ‖g p‖ := by
  obtain ⟨h1, h2⟩ := cc8_lim H t
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨R, hR, h⟩ := hy 1 one_pos
    have h3 : ∀ p ∈ endSet W t R, ‖g p‖ ≤ 1 + ‖y‖ := fun p hp => by
      have := norm_add_le (g p - y) y
      rw [sub_add_cancel] at this; linarith [h p hp]
    rcases hg with rfl | rfl
    · exact h1 R hR ⟨_, h3⟩
    · exact h2 R hR ⟨_, h3⟩
  · intro h
    obtain ⟨R, hR, h3⟩ := h 1
    have h4 : ∀ p ∈ endSet W t R, ‖(g p)⁻¹‖ ≤ 1 := fun p hp => by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (h3 p hp).le
    rcases hg with rfl | rfl
    · exact h2 R hR ⟨_, h4⟩
    · exact h1 R hR ⟨1, fun p hp => by have := h4 p hp; rwa [inv_inv] at this⟩

theorem end_cpt (t : ZMod (m + 2)) (Q : Set S) (hQ : IsCompact Q) : ∃ R > 0, ∀ p ∈ endSet W t R, ∀ s, act s p ∉ Q := by
  obtain ⟨R, hR⟩ := ratio_cpt H t hQ
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun p hp s hs => ?_⟩
  have h1 := hR _ hs (-s) (by rw [← H.add, neg_add_cancel, H.zero]; exact hp.1)
  rw [← H.add, neg_add_cancel, H.zero] at h1
  have h2 := hp.2
  have h3 := mul_le_mul_of_nonneg_right (le_max_left R 1) (norm_nonneg (W t p).1)
  linarith

end Lim

theorem unitProof_CLRANK2 : UNIT_CLRANK2 := by
  intro B W _ _ M _ _ cs hM h2 χ
  obtain ⟨w, b, r⟩ := R2.exists (cs := cs) hM h2 χ
  have hm := order_ge r
  have hm0 : χ.order ≠ 0 := by omega
  obtain ⟨T, J', -, -, -, -, -, -, -, -, -, -, act, h0, h1, -⟩ := unitProof_CLHALF B W M cs hM χ
  have H : ChartRules (CS χ) χ.order (Wc χ w b) act := model r h0
  have hreg : ∀ e ∈ Reg cs, ((QP cs w b χ.order e).1 = 0 → (QP cs w b χ.order e).2 ≠ 0) ∧ ((QP cs w b χ.order e).2 = 0 → (QP cs w b χ.order e).1 ≠ 0) := fun e he => by
    have h := (QP_reg r e).1 he
    exact ⟨fun a a' => h (by rw [a, a', zero_pow hm0, zero_pow two_ne_zero]), fun a a' => h (by rw [a, a', zero_pow hm0, zero_pow two_ne_zero])⟩
  have hst : ∀ (e : VC cs) (l : ℂ), (∃ g : W, g • e = smC cs l e) ↔ (l ^ 2 * (QP cs w b χ.order e).1, l ^ χ.order * (QP cs w b χ.order e).2) = QP cs w b χ.order e := fun e l => by
    rw [← QP_fibre r, QP_smul]; exact eq_comm
  obtain ⟨c1, c2, c3, c4⟩ := char_qp hm0
  refine ⟨w, b, r.hw, r.hb, r.all, hm, order_eq r, ⟨fun a => ⟨fun h => X_surj r h, fun ⟨t, h⟩ => h ▸ X_ap r t⟩, X_inj r, X0 r, X1 r, X_add_two r, lists_cl r, fun C hC => lists_cases r hC⟩,
    act, h0, h1, H, fun t t' p p' hp hp' => orbit_iff H hp hp', fun t p hp s => ⟨fun a1 a2 => stab_gen H hp a1 a2 s, fun a => stab_K H hp a s, fun a => stab_S H hp a s⟩, ?_,
    fun t p hp => ⟨fun a => step_K H hp a rfl, fun a => step_S H hp a rfl⟩, fun t p₀ a1 a2 => ⟨char_K H a1 a2, char_S H a1 a2⟩,
    ⟨fun t R hR => end_conn H t hR, end_cpt H, end_shift H, endAll_disj H, core_all H⟩, end_punct H, ⟨fun t R hR => cc8 H t R hR, cc8_no H⟩,
    ⟨QP_surj r, QP_fibre r, QP_reg r, fun l e => QP_smul l _ e, fun e => rfl, fun e he => Pol_deriv hm ((QP_reg r e).1 he)⟩, ⟨?_, ?_, ?_, ?_⟩,
    pos_roots r, fun n hn => rt_norm r hn, sum_roots r, period_iff r, fun z hz ξ η v => flat r hz ξ η v, fun ν f z hz hf η => period_deg r hz hf η, fun ν f g z hf hg df dg ξ => period_jac r hf hg df dg ξ,
    fun u => ⟨K_pow_m hm u, Seq_sq u, Seq_K _ u⟩, fun j k u v => om_mS _ j k u v⟩
  · rintro κ (rfl | rfl) t t' p p' hp hp' e e'
    · exact one_K H hp hp' e e'
    · exact one_S H hp hp' e e'
  · intro e he s
    obtain ⟨d1, d2, d3⟩ := stab_qp hm0 (QP cs w b χ.order e) s
    rw [hst]
    exact ⟨d1, fun a => d2 a ((hreg e he).1 a), fun a => d3 ((hreg e he).2 a) a⟩
  · intro e; rw [QP_smul, c1, c2, one_mul]
  · intro e; rw [QP_smul, c3, c4, one_mul]
  · rintro e he e' he' (⟨a, a'⟩ | ⟨a, a'⟩)
    · have b1 := (hreg e he).1 a
      obtain ⟨s, hs⟩ := exp_root (m := χ.order) hm0 (div_ne_zero ((hreg e' he').1 a') b1)
      refine ⟨s, (QP_fibre r _ _).1 ?_⟩
      rw [QP_smul, hs, a, mul_zero, div_mul_cancel₀ _ b1]; exact Prod.ext a' rfl
    · have b1 := (hreg e he).2 a
      obtain ⟨s, hs⟩ := exp_root (m := χ.order) two_ne_zero (div_ne_zero ((hreg e' he').2 a') b1)
      refine ⟨s, (QP_fibre r _ _).1 ?_⟩
      rw [QP_smul, hs, a, mul_zero, div_mul_cancel₀ _ b1]; exact Prod.ext rfl a'

end CLRANK2
