# Definitions, part 6: the definitions that are new in cluster-fan-v1.3

This file belongs to `VERIFY.md`. It has 31 definitions, which only the 11 theorems that were new in that release use. 20 of them repeat a definition of `Library/Steps/` in the namespace `UniformBC`, and each of these names the original; a script found the two texts equal, apart from the name of the namespace. The text is what Lean prints for the compiled definition; the sentences before it are the comment in the source, and for a repeated definition the sentences are those of the original. Definitions of Mathlib are not listed.

## File `Library/Uniform/Distance.lean`

<a id="def-uniformbc-distance-isdist"></a>
**`UniformBC.Distance.IsDist`** (line 259). `d` is the distance of `k` and `l` modulo `2 L`, with `0 ≤ d ≤ L`.

```lean
def UniformBC.Distance.IsDist : ℤ → ℤ → ℤ → ℤ → Prop :=
fun (L k l d : ℤ) ↦ 0 ≤ d ∧ d ≤ L ∧ (2 * L ∣ l - k - d ∨ 2 * L ∣ l - k + d)
```

<a id="def-uniformbc-distance-vs"></a>
**`UniformBC.Distance.vS`** (line 801). `v_S = ∑_(j ∈ S) e_j - (|S| / h) ∑_j e_j`, `h = n + 1`, written in the simple roots `α_i = e_i - e_(i+1)`: the coefficient of `α_i` is the sum of the first `i` coordinates. The indices are `0, …, n` here, and `1, …, h` in the paper.

```lean
def UniformBC.Distance.vS : {n : ℕ} → Finset (Fin (n + 1)) → Fin n →₀ ℝ :=
fun {n : ℕ} (S : Finset (Fin (n + 1))) ↦
  Finsupp.equivFunOnFinite.symm fun (i : Fin n) ↦ ↑{j ∈ S | ↑j ≤ ↑i}.card - (↑↑i + 1) * ↑S.card / (↑n + 1)
```

<a id="def-uniformbc-distance-zs"></a>
**`UniformBC.Distance.zS`** (line 806). `ζ ^ k v_S` in `V ⊗ ℂ = V × V`, where `ζ = exp (π i / L)` and `L = m h + 2`.

```lean
def UniformBC.Distance.zS : {n : ℕ} → ℕ → ℤ → Finset (Fin (n + 1)) → (Fin n →₀ ℝ) × (Fin n →₀ ℝ) :=
fun {n : ℕ} (m : ℕ) (k : ℤ) (S : Finset (Fin (n + 1))) ↦
  (ROTCM.rotL (Fin n) (↑k * (Real.pi / (↑m * (↑n + 1) + 2)))) (UniformBC.Distance.vS S, 0)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`UniformBC.Distance.vS`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-vs).

<a id="def-uniformbc-distance-bounded"></a>
**`UniformBC.Distance.Bounded`** (line 937). `lam` is at most `H |S|` at all the vectors `ζ ^ k v_S`.

```lean
def UniformBC.Distance.Bounded : (n : ℕ) → ℕ → (ℕ → ℝ) → ((Fin n →₀ ℝ) × (Fin n →₀ ℝ) →ₗ[ℝ] ℝ) → Prop :=
fun (n m : ℕ) (H : ℕ → ℝ) (lam : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) →ₗ[ℝ] ℝ) ↦
  ∀ (S : Finset (Fin (n + 1))), S.Nonempty → S ≠ Finset.univ → ∀ (k : ℤ), lam (UniformBC.Distance.zS m k S) ≤ H S.card
```

Uses: [`UniformBC.Distance.zS`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-zs).

<a id="def-uniformbc-distance-tight"></a>
**`UniformBC.Distance.Tight`** (line 941). `(S, k)` is a tight pair of `lam`: `0 < |S| < h`, and `lam` has the prescribed height at `ζ ^ k v_S`.

```lean
def UniformBC.Distance.Tight : (n : ℕ) →
  ℕ → (ℕ → ℝ) → ((Fin n →₀ ℝ) × (Fin n →₀ ℝ) →ₗ[ℝ] ℝ) → Finset (Fin (n + 1)) → ℤ → Prop :=
fun (n m : ℕ) (H : ℕ → ℝ) (lam : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) →ₗ[ℝ] ℝ) (S : Finset (Fin (n + 1))) (k : ℤ) ↦
  0 < S.card ∧ S.card < n + 1 ∧ lam (UniformBC.Distance.zS m k S) = H S.card
```

Uses: [`UniformBC.Distance.zS`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-zs).

<a id="def-uniformbc-distance-distancerule"></a>
**`UniformBC.Distance.DistanceRule`** (line 945). The condition on the distances of tight pairs, for all bounded linear functions: with `z = |S ∆ T|`, `u = ||S| - |T||`, `v = min (|S| + |T|) (2 h - |S| - |T|)` and `d` the distance of `k` and `l` modulo `2 L`, `z > u` implies `d ≥ m z + 1`, and `z < v` implies `d ≤ m z + 1`.

```lean
def UniformBC.Distance.DistanceRule : ℕ → ℕ → (ℕ → ℝ) → Prop :=
fun (n m : ℕ) (H : ℕ → ℝ) ↦
  ∀ (lam : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) →ₗ[ℝ] ℝ),
    UniformBC.Distance.Bounded n m H lam →
      ∀ (S T : Finset (Fin (n + 1))) (k l : ℤ),
        UniformBC.Distance.Tight n m H lam S k →
          UniformBC.Distance.Tight n m H lam T l →
            UniformBC.Distance.zS m k S ≠ UniformBC.Distance.zS m l T →
              ∀ (d : ℤ),
                UniformBC.Distance.IsDist (↑m * (↑n + 1) + 2) k l d →
                  (↑(symmDiff S T).card > |↑S.card - ↑T.card| → d ≥ ↑m * ↑(symmDiff S T).card + 1) ∧
                    (↑(symmDiff S T).card < min (↑S.card + ↑T.card) (2 * (↑n + 1) - ↑S.card - ↑T.card) →
                      d ≤ ↑m * ↑(symmDiff S T).card + 1)
```

Uses: [`UniformBC.Distance.zS`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-zs), [`UniformBC.Distance.IsDist`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-isdist), [`UniformBC.Distance.Tight`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-tight), [`UniformBC.Distance.Bounded`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-bounded).

## File `Library/Uniform/Higher.lean`

<a id="def-uniformbc-fussnp-tu"></a>
**`UniformBC.FUSSNP.tu`** (line 2016). The angle `τ_x = (t - time of x) μ + φ`. The same text as [`FUSSNP.tu`](VERIFY-DEFINITIONS.md#def-fussnp-tu).

```lean
def UniformBC.FUSSNP.tu : {B : Type} → ℝ → ℝ → ℕ → ℕ × B → ℝ :=
fun {B : Type} (μ φ : ℝ) (t : ℕ) (x : ℕ × B) ↦ (↑t - ↑x.1) * μ + φ
```

<a id="def-uniformbc-fussnp-entm"></a>
**`UniformBC.FUSSNP.entM`** (line 2019). The entry `N_ij` for the angles `μ`, `φ`, from the carrier `X`, `b` of the node `i` at the time `t`: `[j joined to i] (cos μ Γ_ij - sin μ ∑_(x in X) b_x cot(τ_x) ⟨d_(t,j), l_x⟩) + ∑_(x in X, x = (., j)) sin μ b_x / sin(τ_x)`, with `Γ_ij = -2 ⟪simpleRoot i, simpleRoot j⟫`. The same text as [`FUSSNP.entM`](VERIFY-DEFINITIONS.md#def-fussnp-entm).

```lean
def UniformBC.FUSSNP.entM : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℝ → ℝ → (B → B →₀ ℝ) → ℕ → Finset (ℕ × B) → (ℕ × B → ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (μ φ : ℝ) (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) ↦
  (if i ≠ j ∧ M.M i j ≠ 2 then
      Real.cos μ * -(2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) -
        Real.sin μ *
          ∑ x ∈ X,
            b x * Real.cot (UniformBC.FUSSNP.tu μ φ t x) *
              ((F16.CoxeterMatrix.geometricForm M) (FANRHO.rt cs χ (t, j))) (FANRHO.lv cs χ ω x)
    else 0) +
    ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (UniformBC.FUSSNP.tu μ φ t x)
```

Uses: [`FANRHO.lv`](VERIFY-DEFINITIONS.md#def-fanrho-lv), [`UniformBC.FUSSNP.tu`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-tu), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANRHO.rt`](VERIFY-DEFINITIONS.md#def-fanrho-rt).

<a id="def-uniformbc-fussnp-isanglematrix"></a>
**`UniformBC.FUSSNP.IsAngleMatrix`** (line 2027). `N` is the matrix `N(μ, φ)`: The same text as [`FUSSNP.IsAngleMatrix`](VERIFY-DEFINITIONS.md#def-fussnp-isanglematrix).

```lean
def UniformBC.FUSSNP.IsAngleMatrix : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℝ → ℝ → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (μ φ : ℝ) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) ↦
  ∀ (i : B) (t : ℕ),
    χ.order ≤ t →
      FANPOLY.bit χ i ≠ t % 2 →
        ∃ (X : Finset (ℕ × B)) (b : ℕ × B → ℝ),
          FANRHO.CarrierAt cs χ ω t i X b ∧ ∀ (j : B), N i j = UniformBC.FUSSNP.entM cs χ μ φ ω t X b i j
```

Uses: [`FANRHO.CarrierAt`](VERIFY-DEFINITIONS.md#def-fanrho-carrierat), [`FANPOLY.bit`](VERIFY-DEFINITIONS.md#def-fanpoly-bit), [`UniformBC.FUSSNP.entM`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-entm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-uniformbc-fussarm-gam"></a>
**`UniformBC.FUSSARM.Gam`** (line 3269). `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j`, and `Γ_ii = 0`. The same text as [`FUSSARM.Gam`](VERIFY-DEFINITIONS-2.md#def-fussarm-gam).

```lean
def UniformBC.FUSSARM.Gam : {B : Type} → [DecidableEq B] → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i j : B) ↦
  if i = j then 0 else -FANTRUNC.ip M (F16.simpleRoot i) (F16.simpleRoot j)
```

Uses: [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-uniformbc-fussarm-ph"></a>
**`UniformBC.FUSSARM.ph`** (line 3274). `φ = π / (mh + 2)` (the angle of `ζ`). The same text as [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph).

```lean
def UniformBC.FUSSARM.ph : ℕ → ℕ → ℝ :=
fun (h m : ℕ) ↦ Real.pi / (↑m * ↑h + 2)
```

<a id="def-uniformbc-fussarm-th"></a>
**`UniformBC.FUSSARM.th`** (line 3276). `θ = m φ = mπ / (mh + 2)`. The same text as [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

```lean
def UniformBC.FUSSARM.th : ℕ → ℕ → ℝ :=
fun (h m : ℕ) ↦ ↑m * Real.pi / (↑m * ↑h + 2)
```

<a id="def-uniformbc-fussarm-car"></a>
**`UniformBC.FUSSARM.Car`** (line 3284). The set `X` with the numbers `b_x` for the time `t` and the node `i`: the elements of `X` are places at times in `[t - h, t + 1]`; they are lifts of different and pairwise compatible labels, that is, `⟨d_x, l_y⟩ = 0` for all different `x, y ∈ X` with `t_x ≤ t_y` (two different places in a window of `h + 2` consecutive times are lifts of different labels); `b_x > 0`; and `l_(t-1,i) - l_(t+1,i) = ∑_(x ∈ X) b_x l_x`. The same text as [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car).

```lean
structure UniformBC.FUSSARM.Car {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (t : ℤ) (i : B) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) : Prop
number of parameters: 11
fields:
  UniformBC.FUSSARM.Car.plc : ∀ x ∈ X, FUSSPL.IsPl χ x
  UniformBC.FUSSARM.Car.win : ∀ x ∈ X, t - ↑χ.order ≤ x.1 ∧ x.1 ≤ t + 1
  UniformBC.FUSSARM.Car.cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → FANTRUNC.ip M (FUSSPL.dv χ x) (FUSSPL.lv χ y) = 0
  UniformBC.FUSSARM.Car.pos : ∀ x ∈ X, 0 < b x
  UniformBC.FUSSARM.Car.eq : FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i) = ∑ x ∈ X, b x • FUSSPL.lv χ x
constructor:
  UniformBC.FUSSARM.Car.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {t : ℤ} {i : B} {X : Finset (ℤ × B)} {b : ℤ × B → ℝ} (plc : ∀ x ∈ X, FUSSPL.IsPl χ x)
    (win : ∀ x ∈ X, t - ↑χ.order ≤ x.1 ∧ x.1 ≤ t + 1)
    (cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → FANTRUNC.ip M (FUSSPL.dv χ x) (FUSSPL.lv χ y) = 0)
    (pos : ∀ x ∈ X, 0 < b x) (eq : FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i) = ∑ x ∈ X, b x • FUSSPL.lv χ x) :
    UniformBC.FUSSARM.Car χ t i X b
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-uniformbc-fussarm-tx"></a>
**`UniformBC.FUSSARM.tx`** (line 3294). `θ_x = k_x θ + φ`, `k_x = t - t_x`. The same text as [`FUSSARM.tx`](VERIFY-DEFINITIONS-2.md#def-fussarm-tx).

```lean
def UniformBC.FUSSARM.tx : {B : Type} → ℕ → ℕ → ℤ → ℤ × B → ℝ :=
fun {B : Type} (h m : ℕ) (t : ℤ) (x : ℤ × B) ↦ ↑(t - x.1) * UniformBC.FUSSARM.th h m + UniformBC.FUSSARM.ph h m
```

Uses: [`UniformBC.FUSSARM.ph`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-ph), [`UniformBC.FUSSARM.th`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-th).

<a id="def-uniformbc-fussarm-qx"></a>
**`UniformBC.FUSSARM.qx`** (line 3297). `q_x = (sin θ / sin θ_x) b_x`. The same text as [`FUSSARM.qx`](VERIFY-DEFINITIONS-2.md#def-fussarm-qx).

```lean
def UniformBC.FUSSARM.qx : {B : Type} → ℕ → ℕ → ℤ → (ℤ × B → ℝ) → ℤ × B → ℝ :=
fun {B : Type} (h m : ℕ) (t : ℤ) (b : ℤ × B → ℝ) (x : ℤ × B) ↦
  Real.sin (UniformBC.FUSSARM.th h m) / Real.sin (UniformBC.FUSSARM.tx h m t x) * b x
```

Uses: [`UniformBC.FUSSARM.tx`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-tx), [`UniformBC.FUSSARM.th`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-th).

<a id="def-uniformbc-fussarm-pij"></a>
**`UniformBC.FUSSARM.pij`** (line 3300). `p_ij = cos θ Γ_ij - sin θ ∑_(x ∈ X) b_x cot θ_x ⟨d_(t,j), l_x⟩` (used for `j ∈ I_t`). The same text as [`FUSSARM.pij`](VERIFY-DEFINITIONS-2.md#def-fussarm-pij).

```lean
def UniformBC.FUSSARM.pij : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → Finset (ℤ × B) → (ℤ × B → ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) ↦
  Real.cos (UniformBC.FUSSARM.th χ.order m) * UniformBC.FUSSARM.Gam M i j -
    Real.sin (UniformBC.FUSSARM.th χ.order m) *
      ∑ x ∈ X, b x * Real.cot (UniformBC.FUSSARM.tx χ.order m t x) * FANTRUNC.ip M (FUSSPL.dv χ (t, j)) (FUSSPL.lv χ x)
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`UniformBC.FUSSARM.Gam`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-gam), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`UniformBC.FUSSARM.tx`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-tx), [`UniformBC.FUSSARM.th`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-th), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-uniformbc-fussarm-nent"></a>
**`UniformBC.FUSSARM.Nent`** (line 3305). `N_ij = p_ij + ∑ q_x`, the sum over the `x ∈ X` with the node `j`; here `p_ij` counts as `0` for `j ∉ I_t`. The same text as [`FUSSARM.Nent`](VERIFY-DEFINITIONS-2.md#def-fussarm-nent).

```lean
def UniformBC.FUSSARM.Nent : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → Finset (ℤ × B) → (ℤ × B → ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) ↦
  (if FUSSPL.IsPl χ (t, j) then UniformBC.FUSSARM.pij χ m t X b i j else 0) +
    ∑ x ∈ X with x.2 = j, UniformBC.FUSSARM.qx χ.order m t b x
```

Uses: [`UniformBC.FUSSARM.pij`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-pij), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`UniformBC.FUSSARM.qx`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-qx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-uniformbc-fussarm-isnm"></a>
**`UniformBC.FUSSARM.IsNM`** (line 3309). `N` is the matrix `(N_ij)`: for each node `i` and each `t` with `i ∈ I_(t-1)` the row `i` of `N` is given by the set `X` and the numbers `b_x` for `t` and `i`. The same text as [`FUSSARM.IsNM`](VERIFY-DEFINITIONS-2.md#def-fussarm-isnm).

```lean
def UniformBC.FUSSARM.IsNM : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (N : Matrix B B ℝ) ↦
  ∀ (t : ℤ) (i : B),
    FUSSPL.IsPl χ (t - 1, i) →
      ∃ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
        UniformBC.FUSSARM.Car χ t i X b ∧ ∀ (j : B), N i j = UniformBC.FUSSARM.Nent χ m t X b i j
```

Uses: [`UniformBC.FUSSARM.Nent`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-nent), [`UniformBC.FUSSARM.Car`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-car), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl).

<a id="def-uniformbc-fussnp-linearonfan"></a>
**`UniformBC.FUSSNP.LinearOnFan`** (line 3804). `f` is linear on each cone of the fan with the rays `r a` and the ray sets `c ∈ Φ`. The same text as [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan).

```lean
def UniformBC.FUSSNP.LinearOnFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset (Finset ι) → (U → ℝ) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) ↦
  ∀ c ∈ Φ, ∃ (L : U →ₗ[ℝ] ℝ), ∀ z ∈ F74.coneOf r c, f z = L z
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof).

<a id="def-uniformbc-fussnp-strictlyconvexonfan"></a>
**`UniformBC.FUSSNP.StrictlyConvexOnFan`** (line 3808). `f` is strictly convex on the fan: `f (z + z') ≤ f z + f z'`, with equality only if `z` and `z'` lie in a common cone of the fan. The same text as [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan).

```lean
def UniformBC.FUSSNP.StrictlyConvexOnFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset (Finset ι) → (U → ℝ) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) ↦
  (∀ (z z' : U), f (z + z') ≤ f z + f z') ∧
    ∀ (z z' : U), f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ F74.coneOf r c ∧ z' ∈ F74.coneOf r c
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof).

<a id="def-uniformbc-fussnp-isfacefan"></a>
**`UniformBC.FUSSNP.IsFaceFan`** (line 3812). The maximal cones of the fan are the cones over the faces of `P`: for each maximal cone there is a linear function `L` with `L ≤ 1` on `P` such that the cone consists of the nonnegative multiples of the points `p` of `P` with `L p = 1`. The same text as [`FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS.md#def-fussnp-isfacefan).

```lean
def UniformBC.FUSSNP.IsFaceFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] → {ι : Type u_2} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Set U → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (r : ι → U)
    (Φ : Finset (Finset ι)) (P : Set U) ↦
  ∀ c ∈ F1.facets Φ,
    ∃ (L : U →ₗ[ℝ] ℝ), (∀ p ∈ P, L p ≤ 1) ∧ F74.coneOf r c = {z : U | ∃ (t : ℝ), 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-uniformbc-fussnp-isnormalfan"></a>
**`UniformBC.FUSSNP.IsNormalFan`** (line 3817). The fan is the normal fan of the set `P` of linear functions: each maximal cone is the set of the vectors `z` at which some `p ∈ P` has the largest value of all elements of `P`. The same text as [`FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS.md#def-fussnp-isnormalfan).

```lean
def UniformBC.FUSSNP.IsNormalFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Set (U →ₗ[ℝ] ℝ) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (r : ι → U)
    (Φ : Finset (Finset ι)) (P : Set (U →ₗ[ℝ] ℝ)) ↦
  ∀ c ∈ F1.facets Φ, ∃ p ∈ P, F74.coneOf r c = {z : U | ∀ q ∈ P, q z ≤ p z}
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-uniformbc-fussnp-notpolytopal"></a>
**`UniformBC.FUSSNP.NotPolytopal`** (line 3822). The fan with the rays `r a` and the ray sets `Φ` is rigid and not polytopal: each convex function on the space that is linear on each cone of the fan is linear; no strictly convex function is linear on the cones; the fan is not the fan of the faces of a set `P`, and it is not the normal fan of a set `P` of linear functions. The same text as [`FUSSNP.NotPolytopal`](VERIFY-DEFINITIONS.md#def-fussnp-notpolytopal).

```lean
def UniformBC.FUSSNP.NotPolytopal.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] → {ι : Type u_2} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (r : ι → U)
    (Φ : Finset (Finset ι)) ↦
  (∀ (f : U → ℝ),
      UniformBC.FUSSNP.LinearOnFan r Φ f → ConvexOn ℝ Set.univ f → ∃ (L : U →ₗ[ℝ] ℝ), ∀ (z : U), f z = L z) ∧
    (¬∃ (f : U → ℝ), UniformBC.FUSSNP.LinearOnFan r Φ f ∧ UniformBC.FUSSNP.StrictlyConvexOnFan r Φ f) ∧
      (¬∃ (P : Set U), UniformBC.FUSSNP.IsFaceFan r Φ P) ∧ ¬∃ (P : Set (U →ₗ[ℝ] ℝ)), UniformBC.FUSSNP.IsNormalFan r Φ P
```

Uses: [`UniformBC.FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-linearonfan), [`UniformBC.FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isfacefan), [`UniformBC.FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isnormalfan), [`UniformBC.FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-strictlyconvexonfan).

<a id="def-uniformbc-fussnp-rays"></a>
**`UniformBC.FUSSNP.rays`** (line 3832). The vector on the ray of a vertex: `a.cp` is the copy, `a.vx` is the vertex of `CPF^(m)(W)`, and the value is the printed vector `ρ_1` or `ρ_2` of this vertex, as a pair (real part, imaginary part). The same text as [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays).

```lean
def UniformBC.FUSSNP.rays : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦
  FUSSRAY.ray χ m a.cp a.vx
```

Uses: [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-uniformbc-fussnp-isclusterfan"></a>
**`UniformBC.FUSSNP.IsClusterFan`** (line 3836). `Φ` is the fan of level `m` that is made from the linked pairs of facets, given as the set of the ray sets of its cones. `vt` is a choice of coordinates for the vertices; `Φ` does not depend on it. The same text as [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan).

```lean
def UniformBC.FUSSNP.IsClusterFan : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  ∃ (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), FUSSFAN.Mdl cs χ m vt ∧ Φ = FUSSFAN.Xi cs χ m vt
```

Uses: [`FUSSFAN.Xi`](VERIFY-DEFINITIONS.md#def-fussfan-xi), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSFAN.Mdl`](VERIFY-DEFINITIONS.md#def-fussfan-mdl).

<a id="def-uniformbc-pathrealization-hgt"></a>
**`UniformBC.PathRealization.hgt`** (line 5159). the height `b` for the middle node and `1` for the two end nodes.

```lean
def UniformBC.PathRealization.hgt : ℝ → Fin 3 → ℝ :=
fun (b : ℝ) (i : Fin 3) ↦ if i = 1 then b else 1
```

<a id="def-uniformbc-pathrealization-zv"></a>
**`UniformBC.PathRealization.zv`** (line 5162). the vector `ζ^k g ω_i` of `V ⊗ ℂ = V × V`, `ζ = exp(πi/(4m+2))`, `ω_i` the fundamental weights of type `A_3`.

```lean
def UniformBC.PathRealization.zv : {W : Type} →
  [inst : Group W] → CoxeterSystem (CoxeterMatrix.A 3) W → ℕ → ℤ → W → Fin 3 → (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) :=
fun {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (m : ℕ) (k : ℤ) (g : W) (i : Fin 3) ↦
  (ROTCM.rotL (Fin 3) (↑k * (Real.pi / (4 * ↑m + 2))))
    (((F16.CoxeterSystem.geometricRepresentation cs) g) (TWM.fundW (CoxeterMatrix.A 3) i), 0)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

<a id="def-uniformbc-fanone-isfan"></a>
**`UniformBC.FANONE.IsFan`** (line 6770). `Φ` is a complete simplicial fan on the ray vectors of the two copies of the vertices of `CPF^(m)(W)`, and a set of vertices of one copy spans a cone of `Φ` if and only if it is a face of `CPF^(m)(W)`. No symmetry of `Φ` is asked. The same text as [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan).

```lean
def UniformBC.FANONE.IsFan : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ ∧
    ∀ (b : Bool) (s : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk b) s ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-uniformbc-geometry-ispolytope0"></a>
**`UniformBC.Geometry.IsPolytope0`** (line 7251). `P` is a convex polytope with `0` in its interior: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`.

```lean
def UniformBC.Geometry.IsPolytope0 : {U : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → Set U → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (P : Set U) ↦
  (∃ (S : Set U), S.Finite ∧ P = (convexHull ℝ) S) ∧ ∀ (z : U), ∃ (t : ℝ), 0 < t ∧ t • z ∈ P
```

<a id="def-uniformbc-geometry-polytopal"></a>
**`UniformBC.Geometry.Polytopal`** (line 7254). the fan with the rays `r a` and the ray sets `Φ` is polytopal: there is a function that is linear on each cone, convex, and strictly convex on the fan; the fan is the fan of the faces of a convex polytope `P` with `0` inside (`IsPolytope0`: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`); and it is the normal fan of the convex hull of a finite set of linear functions.

```lean
def UniformBC.Geometry.Polytopal : {U : Type} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type} [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) ↦
  (∃ (f : U → ℝ),
      UniformBC.FUSSNP.LinearOnFan r Φ f ∧ ConvexOn ℝ Set.univ f ∧ UniformBC.FUSSNP.StrictlyConvexOnFan r Φ f) ∧
    (∃ (P : Set U), UniformBC.Geometry.IsPolytope0 P ∧ UniformBC.FUSSNP.IsFaceFan r Φ P) ∧
      ∃ (S : Set (U →ₗ[ℝ] ℝ)), S.Finite ∧ UniformBC.FUSSNP.IsNormalFan r Φ ((convexHull ℝ) S)
```

Uses: [`UniformBC.FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-linearonfan), [`UniformBC.FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isfacefan), [`UniformBC.Geometry.IsPolytope0`](VERIFY-DEFINITIONS-6.md#def-uniformbc-geometry-ispolytope0), [`UniformBC.FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isnormalfan), [`UniformBC.FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-strictlyconvexonfan).

## File `Library/Uniform/Shape.lean`

<a id="def-uniformfan-isendpath"></a>
**`UniformFan.IsEndPath`** (line 28). The diagram is a path on `r + 2` nodes, numbered by `e 1, ..., e (r + 2)`; its first `r` edges have the label `3`, and the last edge has the label `3 + d`.

```lean
def UniformFan.IsEndPath : {B : Type} → [Fintype B] → CoxeterMatrix B → ℕ → ℕ → (ℕ → B) → Prop :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (r d : ℕ) (e : ℕ → B) ↦
  1 ≤ r ∧
    Fintype.card B = r + 2 ∧
      Set.BijOn e (Set.Icc 1 (r + 2)) Set.univ ∧
        ∀ (k l : ℕ),
          1 ≤ k → k < l → l ≤ r + 2 → M.M (e k) (e l) = if l = k + 1 then 3 + if k = r + 1 then d else 0 else 2
```
