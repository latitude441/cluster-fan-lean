# Definitions, part 7: the definitions that are new in this release

This file belongs to `VERIFY.md`. It has 35 definitions, which only the theorems that are new in this release use: 23 for the theorems of `ClusterFan/PrintedProofs.lean` and 12 for the new theorems on the fan paper in `ClusterFan/Separate.lean`. `FLISO3.bar`, `FUSSP1.InFac`, `FUSSP1.Lkd` and `P1BLK.actVtx` are not new definitions, but no earlier statement used them. The 16 definitions of the namespace `PERIODCITE` repeat definitions of the repository of the paper on Milnor fibres (<https://github.com/latitude441/milnor-fibres-lean>), so that the cited Proposition A.13 is stated in the words of that repository. The text is what Lean prints for the compiled definition; the sentences before it are the comment in the source.

## File `Library/Steps/Flatcharts.lean`

<a id="def-appb-st"></a>
**`APPB.St`** (line 28). `St(P)` for the facet `P = [C, g]_0`: the union of the maximal cones `τ(C, D, g)` over all clusters `D`. The list `c` is `C`, the list `b` is `D`; the point has the coefficients `y` on the first copy and `x` on the second copy.

```lean
def APPB.St : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (B → B →₀ ℝ) → W → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : B → B →₀ ℝ) (g : W) =>
  {u : CLCHART.VC cs |
    ∃ (b : B → B →₀ ℝ) (r : W) (y : B → ℝ) (x : B → ℝ),
      FANCHAR.Lists χ b ∧
        CLJUMP.IsTrans χ c b r ∧
          (∀ (i : B), 0 ≤ y i) ∧
            (∀ (j : B), 0 ≤ x j) ∧ u = (CLCHART.toVC cs) ((CLSTAB.act cs g) (CLSTAB.pt cs χ k c b r y x))}
```

<a id="def-appb-qp"></a>
**`APPB.QP`** (line 34). formula (B.1): `Q^P(z) = ψ|_C + i q_C(φ)`, `(φ, ψ) = Π(z)`, for a facet `P` over the cluster `C` with the list `c`

```lean
def APPB.QP : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {χ : F16.Bicolouring cs} →
                (CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) →
                  {c : B → B →₀ ℝ} → FANCHAR.Lists χ c → CLCHART.VC cs → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} (P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) {c : B → B →₀ ℝ}
    (hc : FANCHAR.Lists χ c) (u : CLCHART.VC cs) (i : B) =>
  ↑(↑(P u).2 (CLHALF.lab hc i)) + Complex.I * ↑(CLHALF.q χ c (↑(P u).1) i)
```

<a id="def-appb-isflatchart"></a>
**`APPB.IsFlatChart`** (line 38). `Q` is a flat chart at `u₀` that belongs to the facet `P_* = [C, g]_0`: near `u₀` it is continuous, `Q = Q^(P_*)` on `St(P_*)`, and for each facet `P` at `u₀` there is a real invertible matrix `T_P` with `Q = T_P Q^P` on `St(P)`.

```lean
def APPB.IsFlatChart : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {χ : F16.Bicolouring cs} →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
                  (CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) →
                    CLCHART.VC cs → {c : B → B →₀ ℝ} → FANCHAR.Lists χ c → W → (CLCHART.VC cs → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) (u₀ : CLCHART.VC cs) {c : B → B →₀ ℝ}
    (hc : FANCHAR.Lists χ c) (g : W) (Q : CLCHART.VC cs → B → ℂ) =>
  (∀ᶠ (u : CLCHART.VC cs) in nhds u₀, ContinuousAt Q u) ∧
    (∀ᶠ (u : CLCHART.VC cs) in nhds u₀, u ∈ APPB.St cs χ k c g → Q u = APPB.QP P hc u) ∧
      ∀ (c' : B → B →₀ ℝ) (hc' : FANCHAR.Lists χ c') (g' : W),
        u₀ ∈ APPB.St cs χ k c' g' →
          ∃ (T : Matrix B B ℝ),
            IsUnit T ∧
              ∀ᶠ (u : CLCHART.VC cs) in nhds u₀,
                u ∈ APPB.St cs χ k c' g' → Q u = (T.map Complex.ofReal).mulVec (APPB.QP P hc' u)
```

Uses: [`APPB.St`](VERIFY-DEFINITIONS-7.md#def-appb-st), [`APPB.QP`](VERIFY-DEFINITIONS-7.md#def-appb-qp).

## File `Library/Steps/Flatconj.lean`

<a id="def-appb6-ipb"></a>
**`APPB6.ipB`** (line 26). the complex bilinear scalar product `⟨z, w⟩` on `V_ℂ`, in the coordinates of the simple roots; `⟨α, α⟩ = 2` for each root

```lean
def APPB6.ipB : {B : Type} → [Fintype B] → CoxeterMatrix B → (B → ℂ) → (B → ℂ) → ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (z w : B → ℂ) => ∑ i : B, z i * FLISO3.ipC M (F16.simpleRoot i) w
```

<a id="def-appb6-isflatvector"></a>
**`APPB6.IsFlatVector`** (line 29). `F` is a flat vector near `x`: a holomorphic map with values in `V_ℂ` such that near `x`, for all `ξ`, `∂_ξ F (z) = 1/2 ∑_{b > 0} (b(ξ) / b(z)) ⟨b, F(z)⟩ b`. The positive roots are the labels with nonnegative coordinates.

```lean
def APPB6.IsFlatVector : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → ((B → ℂ) → B → ℂ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (F : (B → ℂ) → B → ℂ)
    (x : B → ℂ) =>
  AnalyticAt ℂ F x ∧
    ∀ᶠ (z : B → ℂ) in nhds x,
      ∀ (ξ : B → ℂ),
        (fderiv ℂ F z) ξ =
          (1 / 2) •
            ∑ u : VIII10A.Lbl cs,
              if F16.IsNonneg ↑u then
                (FLISO3.ipC M (↑u) ξ / FLISO3.ipC M (↑u) z * FLISO3.ipC M (↑u) (F z)) • CLFOLDOPP.cv ↑u
              else 0
```

<a id="def-appb6-isflatfunction"></a>
**`APPB6.IsFlatFunction`** (line 34). `f` is a flat function near `x`: `f(z) = 2/(h+2) ⟨z, F(z)⟩` near `x`, for a flat vector `F` near `x`

```lean
def APPB6.IsFlatFunction : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B → ℂ) → ℂ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (f : (B → ℂ) → ℂ) (x : B → ℂ) =>
  ∃ (F : (B → ℂ) → B → ℂ),
    APPB6.IsFlatVector cs F x ∧ ∀ᶠ (z : B → ℂ) in nhds x, f z = 2 / (↑χ.order + 2) * APPB6.ipB M z (F z)
```

Uses: [`APPB6.ipB`](VERIFY-DEFINITIONS-7.md#def-appb6-ipb), [`APPB6.IsFlatVector`](VERIFY-DEFINITIONS-7.md#def-appb6-isflatvector).

## File `Library/Steps/Periodcite.lean`

<a id="def-periodcite-vtop"></a>
**`PERIODCITE.vtop`** (line 37). the usual topology of the real space with the basis `B`

```lean
def PERIODCITE.vtop : (B : Type) → TopologicalSpace (B →₀ ℝ) :=
fun (B : Type) => TopologicalSpace.induced (fun (v : B →₀ ℝ) => ⇑v) inferInstance
```

<a id="def-periodcite-iscf"></a>
**`PERIODCITE.IsCf`** (line 40). `r` is the coefficient of `d_a` in the expansion of `d_b` by the lifts of the vertices of the facet `A` with `t_b + δ ≤ t ≤ t_b + δ + L - 1`

```lean
def PERIODCITE.IsCf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) (r : ℝ) =>
  ∃ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W),
    VIII11M.Fct χ st m C y f A ∧
      ∃ x ∈ C,
        ∃ (z : ℤ × B) (y' : B →₀ ℝ),
          FUSSPL.IsPl χ z ∧
            a = VIII11M.cl χ st m x (y x) ∧
              b = VIII11M.cl χ st m z y' ∧
                z.1 + δ ≤ x.1 ∧
                  x.1 ≤ z.1 + δ + VIII11M.Lp χ m - 1 ∧
                    ∃ (G : ℤ × B → ℝ), FUSSPL.dv χ z = ∑ e ∈ VIII11M.Wn χ m C (z.1 + δ), G e • FUSSPL.dv χ e ∧ r = G x
```

<a id="def-periodcite-cf"></a>
**`PERIODCITE.cf`** (line 46). the coefficient of `IsCf`

```lean
def PERIODCITE.cf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) =>
  if h : ∃ (r : ℝ), PERIODCITE.IsCf χ st m δ A a b r then h.choose else 0
```

Uses: [`PERIODCITE.IsCf`](VERIFY-DEFINITIONS-7.md#def-periodcite-iscf).

<a id="def-periodcite-gv"></a>
**`PERIODCITE.gV`** (line 50). the entry `G^(A,A')_ab`, `a` a vertex of the facet `A`, `b` a vertex of `A'`: the coefficient of `d_a` in the expansion `d_b = ∑ G_eb d_e`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`

```lean
def PERIODCITE.gV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) =>
  PERIODCITE.cf χ st m (1 - VIII11M.Lp χ m) A a b
```

Uses: [`PERIODCITE.cf`](VERIFY-DEFINITIONS-7.md#def-periodcite-cf).

<a id="def-periodcite-lk"></a>
**`PERIODCITE.LK`** (line 53). `(A, A')` is a linked pair of facets

```lean
def PERIODCITE.LK : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) =>
  ↑A ∈ VIII11M.Fcs χ st m ∧ ↑A' ∈ VIII11M.Fcs χ st m ∧ VIII11M.Linked χ st m ↑A ↑A'
```

<a id="def-periodcite-iscrd"></a>
**`PERIODCITE.IsCrd`** (line 57). `z = ∑ p_a r_1(a) + ∑ q_b r_2(b)` with `p, q ≥ 0`, `p` zero off `A` and `q` zero off `A'`, for a linked pair `(A, A')` of facets

```lean
def PERIODCITE.IsCrd : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) (p q : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) =>
  ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
    PERIODCITE.LK χ st m A A' ∧
      (∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), 0 ≤ p v) ∧
        (∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), 0 ≤ q v) ∧
          (∀ v ∉ A, p v = 0) ∧
            (∀ v ∉ A', q v = 0) ∧ z = ∑ a ∈ A, p a • VIII11M.rv χ m false a + ∑ b ∈ A', q b • VIII11M.rv χ m true b
```

Uses: [`PERIODCITE.LK`](VERIFY-DEFINITIONS-7.md#def-periodcite-lk).

<a id="def-periodcite-psiv"></a>
**`PERIODCITE.psiV`** (line 63). `ψ(z)`, the first coordinate vector of `z`

```lean
def PERIODCITE.psiV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) =>
  if h : ∃ (p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ)), PERIODCITE.IsCrd χ st m z p.1 p.2 then
    h.choose.1
  else 0
```

Uses: [`PERIODCITE.IsCrd`](VERIFY-DEFINITIONS-7.md#def-periodcite-iscrd).

<a id="def-periodcite-phiv"></a>
**`PERIODCITE.phiV`** (line 68). `φ(z)`, the second coordinate vector of `z`

```lean
def PERIODCITE.phiV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) =>
  if h : ∃ (p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ)), PERIODCITE.IsCrd χ st m z p.1 p.2 then
    h.choose.2
  else 0
```

Uses: [`PERIODCITE.IsCrd`](VERIFY-DEFINITIONS-7.md#def-periodcite-iscrd).

<a id="def-periodcite-stc"></a>
**`PERIODCITE.Stc`** (line 72). `St(A)`: the union of the cones `cone(A, A')` over the facets `A'` linked with `A`

```lean
def PERIODCITE.Stc : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) =>
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), PERIODCITE.LK χ st m A A' ∧ z ∈ VIII11M.tau χ m ↑A ↑A'}
```

Uses: [`PERIODCITE.LK`](VERIFY-DEFINITIONS-7.md#def-periodcite-lk).

<a id="def-periodcite-qu"></a>
**`PERIODCITE.QU`** (line 76). `Q^A(z)_a = ψ_a(z) + i ∑_b G_ab φ_b(z)`; the sum is over all vertices `b`, and `φ(z)` has a finite support

```lean
def PERIODCITE.QU : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B →₀ ℝ) × (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ))
    (a : Set ((ℤ × B) × (B →₀ ℝ))) =>
  ↑(PERIODCITE.psiV χ st m z a) +
    Complex.I * ↑(∑ᶠ (b : Set ((ℤ × B) × (B →₀ ℝ))), PERIODCITE.gV χ st m (↑A) a b * PERIODCITE.phiV χ st m z b)
```

Uses: [`PERIODCITE.gV`](VERIFY-DEFINITIONS-7.md#def-periodcite-gv), [`PERIODCITE.psiV`](VERIFY-DEFINITIONS-7.md#def-periodcite-psiv), [`PERIODCITE.phiV`](VERIFY-DEFINITIONS-7.md#def-periodcite-phiv).

<a id="def-periodcite-fch"></a>
**`PERIODCITE.FCh`** (line 82). `c` is a flat chart at `z₀`: on each star `St(A)` the coordinates of `c` and the `Q^A_a` are linear in each other, with real matrices

```lean
structure FCh (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) : Prop where
  src : z₀ ∈ c.source
  dn : ∃ T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → B → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, ∀ z ∈ c.source, ∀ A, z ∈ Stc χ st m A → ∀ i, c z i = ∑ a ∈ A, (T A i a : ℂ) * QU χ st m A z a
  up : ∃ S : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → B → ℝ, ∀ z ∈ c.source, ∀ A, z ∈ Stc χ st m A → ∀ a ∈ A, QU χ st m A z a = ∑ i, (S A a i : ℂ) * c z i
```

Uses: [`PERIODCITE.Stc`](VERIFY-DEFINITIONS-7.md#def-periodcite-stc), [`PERIODCITE.QU`](VERIFY-DEFINITIONS-7.md#def-periodcite-qu).

<a id="def-periodcite-isrf"></a>
**`PERIODCITE.IsRf`** (line 88). `w` is a conjugate of a simple reflection

```lean
def PERIODCITE.IsRf : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) =>
  ∃ (u : W) (i : B), w = u * cs.simple i * u⁻¹
```

<a id="def-periodcite-onmir"></a>
**`PERIODCITE.OnMir`** (line 91). `z` is on a mirror: a reflection of `W` fixes `z`

```lean
def PERIODCITE.OnMir : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) =>
  ∃ (w : W),
    PERIODCITE.IsRf cs w ∧
      ((F16.CoxeterSystem.geometricRepresentation cs) w) z.1 = z.1 ∧
        ((F16.CoxeterSystem.geometricRepresentation cs) w) z.2 = z.2
```

Uses: [`PERIODCITE.IsRf`](VERIFY-DEFINITIONS-7.md#def-periodcite-isrf).

<a id="def-periodcite-flatch"></a>
**`PERIODCITE.FlatCh`** (line 95). the flat charts of the regular part

```lean
def PERIODCITE.FlatCh : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → (B → B) → ℕ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) =>
  (∀ z ∈ c.source, ¬PERIODCITE.OnMir cs z) ∧ ∃ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)), PERIODCITE.FCh χ st m z₀ c
```

Uses: [`PERIODCITE.FCh`](VERIFY-DEFINITIONS-7.md#def-periodcite-fch), [`PERIODCITE.OnMir`](VERIFY-DEFINITIONS-7.md#def-periodcite-onmir).

<a id="def-periodcite-issolm"></a>
**`PERIODCITE.IsSolm`** (line 662). `f` is a flat function of level `m` near `z₀`

```lean
def PERIODCITE.IsSolm : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ((B → ℂ) → ℂ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) =>
  AnalyticAt ℂ f z₀ ∧
    ∀ᶠ (z : B → ℂ) in nhds z₀,
      (∀ (ξ η : B → ℂ),
          (fderiv ℂ (fun (w : B → ℂ) => (fderiv ℂ f w) η) z) ξ =
            ∑ u : VIII10A.Lbl cs,
              if F16.IsNonneg ↑u then
                ↑m *
                  ((CLFOLDOPP.pr M ↑u) ξ * (CLFOLDOPP.pr M ↑u) η / (CLFOLDOPP.pr M ↑u) z *
                    (fderiv ℂ f z) (CLFOLDOPP.cv ↑u))
              else 0) ∧
        (fderiv ℂ f z) z = (↑m * ↑χ.order + 2) / 2 * f z
```

<a id="def-periodcite-fullperiod"></a>
**`PERIODCITE.FullPeriod`** (line 671). **The part of Proposition A.13 of the paper on Milnor fibres that the present text cites**, for the level `m`, in the words of the repository of that paper. There is a homeomorphism `Ψ : V × V → V × V` that commutes with `W`; it carries the complement of the mirrors onto the regular points; each point outside the mirrors has a flat chart; and in each flat chart `c` the map `f ↦ f ∘ Ψ` carries the flat functions onto the complex linear combinations of the components of `c`. FIDELITY. The clauses are taken without a change from the theorem `RealForms.full_period_map_real` of that repository, which has a formal proof for each `m ≥ 1` and no cited hypothesis; the clauses of that theorem that are not used here (the conjugation, the rotation, the scaling rules, the loops, the real flat functions) are left out. The involution `st` is determined by its equation.

```lean
def PERIODCITE.FullPeriod : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) =>
  ∀ (st : B → B),
    (∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) →
      ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
        (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), Ψ ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) (Ψ z)) ∧
          (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), ¬PERIODCITE.OnMir cs z ↔ (CLCHART.toVC cs) (Ψ z) ∈ CLCHART.Reg cs) ∧
            (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                ¬PERIODCITE.OnMir cs z →
                  ∃ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                    PERIODCITE.FlatCh cs χ st m c ∧ z ∈ c.source) ∧
              ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                PERIODCITE.FlatCh cs χ st m c →
                  ∀ z ∈ c.source,
                    ∃ (e : ↑(CLCHART.Reg cs)),
                      ↑e = (CLCHART.toVC cs) (Ψ z) ∧
                        ∀ (f : (B → ℂ) → ℂ),
                          PERIODCITE.IsSolm cs χ m f (CLFOLDOPP.vc cs ↑e) ↔
                            ∃ (d : B → ℂ),
                              ∀ᶠ (z' : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z,
                                f (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z'))) = ∑ i : B, d i * ↑c z' i
```

Uses: [`PERIODCITE.OnMir`](VERIFY-DEFINITIONS-7.md#def-periodcite-onmir), [`PERIODCITE.FlatCh`](VERIFY-DEFINITIONS-7.md#def-periodcite-flatch), [`PERIODCITE.IsSolm`](VERIFY-DEFINITIONS-7.md#def-periodcite-issolm).

## File `Library/Steps/Fliso3.lean`

<a id="def-fliso3-bar"></a>
**`FLISO3.bar`** (line 870). complex conjugation in the coordinates

```lean
def FLISO3.bar : {B : Type} → (B → ℂ) → B → ℂ :=
fun {B : Type} (z : B → ℂ) (i : B) => (starRingEnd ℂ) (z i)
```

## File `Library/Steps/PrintCmp.lean`

<a id="def-printcmp-rotd"></a>
**`PRINTCMP.rotD`** (line 32). Definition 2.14: the rotation of the coloured almost positive roots, `c = c_• c_◦`. `(α, i) ↦ (α, i + 1)` for a positive root and `i < m`; `(α, i) ↦ (-α, 1)` if `α ∈ -Π_•`, or if `α ∈ Π_◦` and `i = m`; `(α, i) ↦ (c α, 1)` in all other cases.

```lean
def PRINTCMP.rotD {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
  (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) =>
  if a.1 ∈ F16.positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1)
  else
    if
        (∃ (i : B), χ.colour i = false ∧ a.1 = -F16.simpleRoot i) ∨
          ∃ (j : B), χ.colour j = true ∧ a.1 = F16.simpleRoot j then
      (-a.1, 1)
    else (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true)) a.1, 1)
```

<a id="def-printcmp-iscomp"></a>
**`PRINTCMP.IsComp`** (line 38). Definition 2.15: the two properties of the relation `∥` on the coloured almost positive roots `labelsM cs m`.

```lean
def PRINTCMP.IsComp {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (m : ℕ) (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) : Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) =>
  (∀ (i : B), ∀ b ∈ FUSS.labelsM cs m, C (-F16.simpleRoot i, 1) b ↔ b.1 i = 0) ∧
    ∀ a ∈ FUSS.labelsM cs m, ∀ b ∈ FUSS.labelsM cs m, C a b ↔ C (PRINTCMP.rotD χ m a) (PRINTCMP.rotD χ m b)
```

Uses: [`PRINTCMP.rotD`](VERIFY-DEFINITIONS-7.md#def-printcmp-rotd).

<a id="def-printcmp-isdel"></a>
**`PRINTCMP.IsDel`** (line 42). Definition 2.15: the faces of `Δ^(m)`, the flag complex of the relation.

```lean
def PRINTCMP.IsDel {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (m : ℕ)
  (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) (f : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (m : ℕ)
    (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) (f : Finset ((B →₀ ℝ) × ℕ)) =>
  f ⊆ FUSS.labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → C a b
```

<a id="def-printcmp-ispi"></a>
**`PRINTCMP.IsPi`** (line 47). Proposition 2.17: `p` is a product, in some order, of the reflections in the roots of `f`, it is noncrossing (`p ≤ c` in the absolute order), and the factorization is reduced.

```lean
def PRINTCMP.IsPi {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
  (f : Finset ((B →₀ ℝ) × ℕ)) (p : W) : Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (p : W) =>
  P1SEC2.InNC cs χ p ∧
    ∃ (l : List ((B →₀ ℝ) × ℕ)),
      l.Nodup ∧
        (∀ (a : (B →₀ ℝ) × ℕ), a ∈ l ↔ a ∈ f) ∧
          p = (List.map (fun (a : (B →₀ ℝ) × ℕ) => F16.rootRefl cs a.1) l).prod ∧ F9.reflLength cs p = l.length
```

<a id="def-printcmp-wbar"></a>
**`PRINTCMP.Wbar`** (line 51). `W_π̄` for `π̄ = c_• π c_◦` (Definition 2.18): the elements of `W` that fix the fixed space of `π̄` pointwise.

```lean
def PRINTCMP.Wbar {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
  (p : W) : Set W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : W) =>
  {w : W |
    ∀ x ∈ PRINTBR.fixSp cs (χ.prod false * p * χ.prod true), ((F16.CoxeterSystem.geometricRepresentation cs) w) x = x}
```

<a id="def-printcmp-facesd"></a>
**`PRINTCMP.FacesD`** (line 55). Definition 3.1: the elements `(w W_f̄, f)` of the poset of `m`-cluster parking functions.

```lean
def PRINTCMP.FacesD {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (m : ℕ) (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) : Set (Set W × Finset ((B →₀ ℝ) × ℕ)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) =>
  {x : Set W × Finset ((B →₀ ℝ) × ℕ) |
    PRINTCMP.IsDel cs m C x.2 ∧
      ∃ (p : W), PRINTCMP.IsPi χ x.2 p ∧ ∃ (w : W), x.1 = (fun (g : W) => w * g) '' PRINTCMP.Wbar χ p}
```

Uses: [`PRINTCMP.IsDel`](VERIFY-DEFINITIONS-7.md#def-printcmp-isdel), [`PRINTCMP.IsPi`](VERIFY-DEFINITIONS-7.md#def-printcmp-ispi), [`PRINTCMP.Wbar`](VERIFY-DEFINITIONS-7.md#def-printcmp-wbar).

<a id="def-printcmp-led"></a>
**`PRINTCMP.LeD`** (line 59). Definition 3.1: the order, `f' ⊆ f` and `w W_f̄ ⊆ w' W_f̄'`.

```lean
def PRINTCMP.LeD {B W : Type} (x' x : Set W × Finset ((B →₀ ℝ) × ℕ)) : Prop :=
fun {B W : Type} (x' x : Set W × Finset ((B →₀ ℝ) × ℕ)) => x'.2 ⊆ x.2 ∧ x.1 ⊆ x'.1
```

<a id="def-printcmp-actd"></a>
**`PRINTCMP.actD`** (line 62). Definition 3.1: the left action of `W`.

```lean
def PRINTCMP.actD {B W : Type} [Group W] (u : W) (x : Set W × Finset ((B →₀ ℝ) × ℕ)) : Set W × Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Group W] (u : W) (x : Set W × Finset ((B →₀ ℝ) × ℕ)) => ((fun (g : W) => u * g) '' x.1, x.2)
```

## File `Library/Steps/P1blk.lean`

<a id="def-p1blk-actvtx"></a>
**`P1BLK.actVtx`** (line 17). The left action of `w ∈ W` on vertices: `(a, y) ↦ (a, w y)`.

```lean
def P1BLK.actVtx {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (x : FUSS.FussVtx B) :
  FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (x : FUSS.FussVtx B) =>
  { root := x.root, colour := x.colour, pt := ((F16.CoxeterSystem.geometricRepresentation cs) w) x.pt }
```

## File `Library/Steps/PrintTrn.lean`

<a id="def-printtrn-yc"></a>
**`PRINTTRN.yC`** (line 26). The vector `y^s_C(b) = ∑_{t_a ≥ s} G_ab l_a + ∑_{t_a < s} G_ab γ l_a`; `a` runs over the lifts of `C` with `0 ≤ t_b - t_a ≤ L - 1 = h + 1`.

```lean
def PRINTTRN.yC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [DecidableEq B] [Finite W]
  (χ : F16.Bicolouring cs) (C : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) (b : ℤ × B) : B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [DecidableEq B] [Finite W]
    (χ : F16.Bicolouring cs) (C : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) (b : ℤ × B) =>
  ∑ a ∈ VIII11M.Wn χ 1 C (b.1 - VIII11M.Lp χ 1 + 1),
    G a b •
      if s ≤ a.1 then FUSSPL.lv χ a
      else ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true)) (FUSSPL.lv χ a)
```

## File `Library/Steps/Fussp1.lean`

<a id="def-fussp1-infac"></a>
**`FUSSP1.InFac`** (line 46). `p` is a vertex of the facet `[C, u] = {[a; u l_a] : a in C}`, `C` listed by `x`.

```lean
def FUSSP1.InFac {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
  (m : ℕ) (x : B → ℤ × (B →₀ ℝ)) (u : W) (p : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) : Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (x : B → ℤ × (B →₀ ℝ)) (u : W) (p : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) =>
  ∃ (i : B), FUSSP1.SameV cs χ m p (x i, ((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (x i)))
```

<a id="def-fussp1-lkd"></a>
**`FUSSP1.Lkd`** (line 51). The linking rule: (a) equal vertices or an edge of `K`; or (b) lifts `y`, `y'` with `0 ≤ t_y' - t_y ≤ h` and one `w` in `W` with `p = [y; w l_y]`, `q = [y'; w l_y']`.

```lean
def FUSSP1.Lkd {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
  (m : ℕ) (p q : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) : Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (p q : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) =>
  (FUSSP1.SameV cs χ m p q ∨
      ∃ (e : B → ℤ × (B →₀ ℝ)) (w : W), FUSSP1.Lst cs χ m e ∧ FUSSP1.InFac cs χ m e w p ∧ FUSSP1.InFac cs χ m e w q) ∨
    ∃ (y : ℤ × (B →₀ ℝ)) (y' : ℤ × (B →₀ ℝ)) (w : W),
      FUSSP1.IsPl cs χ y ∧
        FUSSP1.IsPl cs χ y' ∧
          0 ≤ y'.1 - y.1 ∧
            y'.1 - y.1 ≤ ↑χ.order ∧
              FUSSP1.SameV cs χ m p (y, ((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSP1.lw χ y)) ∧
                FUSSP1.SameV cs χ m q (y', ((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSP1.lw χ y'))
```

Uses: [`FUSSP1.InFac`](VERIFY-DEFINITIONS-7.md#def-fussp1-infac).
