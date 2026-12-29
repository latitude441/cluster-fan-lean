# Definitions that the main theorems use

This file belongs to `VERIFY.md`. It has 443 definitions, directly or indirectly used by the statements, in the order of their files. The text is what Lean prints for the compiled definition. The sentence is, with a few exceptions, the first sentence of the comment in the source; where the source has no comment that can stand alone, there is no sentence. Definitions of Mathlib are not listed.

## File `Library/Base001/Basic.lean`

<a id="def-f1-iscomplex"></a>
**`F1.IsComplex`** (line 22). `Δ` is a finite abstract simplicial complex on `V`: it contains the empty face and every subset of a face is a face.

```lean
def F1.IsComplex.{u_1} : {V : Type u_1} → Finset (Finset V) → Prop :=
fun {V : Type u_1} (Δ : Finset (Finset V)) ↦ ∅ ∈ Δ ∧ ∀ s ∈ Δ, ∀ t ⊆ s, t ∈ Δ
```

<a id="def-f1-dim"></a>
**`F1.dim`** (line 27). The dimension: one less than the largest number of vertices of a face; `dim {∅} = -1`.

```lean
def F1.dim.{u_1} : {V : Type u_1} → Finset (Finset V) → ℤ :=
fun {V : Type u_1} (Δ : Finset (Finset V)) ↦ ↑(Δ.sup Finset.card) - 1
```

<a id="def-f1-facets"></a>
**`F1.facets`** (line 31). The facets: the faces contained in no other face.

```lean
def F1.facets.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Finset (Finset V) :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) ↦ {s ∈ Δ | ∀ t ∈ Δ, s ⊆ t → s = t}
```

<a id="def-f1-ispure"></a>
**`F1.IsPure`** (line 35). `Δ` is pure: every facet has dimension `dim Δ`.

```lean
def F1.IsPure.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Prop :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) ↦ ∀ s ∈ F1.facets Δ, ↑s.card - 1 = F1.dim Δ
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-f1-induced"></a>
**`F1.induced`** (line 39). The induced (full) subcomplex `Δ[A] = {s ∈ Δ : s ⊆ A}`.

```lean
def F1.induced.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Finset V → Finset (Finset V) :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (A : Finset V) ↦ {s ∈ Δ | s ⊆ A}
```

<a id="def-f1-link"></a>
**`F1.link`** (line 43). The link `lk_Δ(s) = {t : t ∩ s = ∅, t ∪ s ∈ Δ}`.

```lean
def F1.link.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Finset V → Finset (Finset V) :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (s : Finset V) ↦ {t ∈ Δ | Disjoint t s ∧ t ∪ s ∈ Δ}
```

<a id="def-f1-faces"></a>
**`F1.faces`** (line 49). The faces of dimension `n` (with `n + 1` vertices).

```lean
def F1.faces.{u_1} : {V : Type u_1} → Finset (Finset V) → ℤ → Finset (Finset V) :=
fun {V : Type u_1} (Δ : Finset (Finset V)) (n : ℤ) ↦ {s ∈ Δ | ↑s.card = n + 1}
```

<a id="def-f1-chains"></a>
**`F1.Chains`** (line 53). The chain group `C~_n(Δ; ℤ)`: integer coefficients on the `n`-faces (free with basis the faces).

```lean
@[reducible] def F1.Chains.{u_1} : {V : Type u_1} → Finset (Finset V) → ℤ → Type u_1 :=
fun {V : Type u_1} (Δ : Finset (Finset V)) (n : ℤ) ↦ ↥(F1.faces Δ n) → ℤ
```

Uses: [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-f1-sign"></a>
**`F1.sign`** (line 57). The orientation sign of `v` in `s`: `(-1)^j` where `j` is the position of `v` in `s` listed in increasing order (counted from `0`), i.e. the number of elements of `s` below `v`.

```lean
def F1.sign.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset V → V → ℤ :=
fun {V : Type u_1} [LinearOrder V] (s : Finset V) (v : V) ↦ (-1) ^ {u ∈ s | u < v}.card
```

<a id="def-f1-bdmatrix"></a>
**`F1.bdMatrix`** (line 62). The boundary matrix from dimension `m` to dimension `n` (used with `m = n + 1`): the entry at `(t, s)` is the coefficient of `[t]` in `∂[s] = ∑_{v ∈ s} sign s v · [s \ {v}]`.

```lean
def F1.bdMatrix.{u_1} : {V : Type u_1} →
  [LinearOrder V] → (Δ : Finset (Finset V)) → (m n : ℤ) → Matrix ↥(F1.faces Δ n) ↥(F1.faces Δ m) ℤ :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) (t : ↥(F1.faces Δ n)) (s : ↥(F1.faces Δ m)) ↦
  ∑ v ∈ ↑s, if (↑s).erase v = ↑t then F1.sign (↑s) v else 0
```

Uses: [`F1.sign`](VERIFY-DEFINITIONS.md#def-f1-sign), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-f1-bd"></a>
**`F1.bd`** (line 67). The boundary map `C~_m(Δ; ℤ) → C~_n(Δ; ℤ)` (used with `m = n + 1`).

```lean
def F1.bd.{u_1} : {V : Type u_1} →
  [LinearOrder V] → (Δ : Finset (Finset V)) → (m n : ℤ) → F1.Chains Δ m →ₗ[ℤ] F1.Chains Δ n :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) ↦ (F1.bdMatrix Δ m n).mulVecLin
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.bdMatrix`](VERIFY-DEFINITIONS.md#def-f1-bdmatrix), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-f1-homology"></a>
**`F1.homology`** (line 71). Reduced simplicial homology `H~_n(Δ; ℤ)`: the `n`-cycles modulo the `n`-boundaries (written as cycles modulo (boundaries ∩ cycles), which is the same for a complex).

```lean
@[reducible] def F1.homology.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → ℤ → Type u_1 :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (n : ℤ) ↦
  ↥(F1.bd Δ n (n - 1)).ker ⧸ Submodule.comap (F1.bd Δ n (n - 1)).ker.subtype (F1.bd Δ (n + 1) n).range
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-f1-cochains"></a>
**`F1.Cochains`** (line 79). The cochain group `C~^n(Δ; ℤ) = Hom_ℤ(C~_n(Δ; ℤ), ℤ)`.

```lean
@[reducible] def F1.Cochains.{u_1} : {V : Type u_1} → Finset (Finset V) → ℤ → Type u_1 :=
fun {V : Type u_1} (Δ : Finset (Finset V)) (n : ℤ) ↦ Module.Dual ℤ (F1.Chains Δ n)
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-f1-cobd"></a>
**`F1.cobd`** (line 83). The coboundary `C~^n → C~^m` (used with `m = n + 1`): the transpose `φ ↦ φ ∘ ∂` of the boundary `C~_m → C~_n`.

```lean
def F1.cobd.{u_1} : {V : Type u_1} →
  [LinearOrder V] → (Δ : Finset (Finset V)) → (n m : ℤ) → F1.Cochains Δ n →ₗ[ℤ] F1.Cochains Δ m :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (n m : ℤ) ↦ (F1.bd Δ m n).dualMap
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-f1-cohomology"></a>
**`F1.cohomology`** (line 88). Reduced simplicial cohomology `H~^n(Δ; ℤ)`: the `n`-cocycles modulo the `n`-coboundaries.

```lean
@[reducible] def F1.cohomology.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → ℤ → Type u_1 :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (n : ℤ) ↦
  ↥(F1.cobd Δ n (n + 1)).ker ⧸ Submodule.comap (F1.cobd Δ n (n + 1)).ker.subtype (F1.cobd Δ (n - 1) n).range
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd).

<a id="def-f1-iscm"></a>
**`F1.IsCM`** (line 95). Cohen–Macaulay over `ℤ` (Reisner's condition with integer coefficients): `Δ` is a complex and for every face `s` of `Δ`, the empty face included, `H~_i(lk s; ℤ) = 0` for every `i < dim lk s`.

```lean
def F1.IsCM.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Prop :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) ↦
  F1.IsComplex Δ ∧ ∀ s ∈ Δ, ∀ i < F1.dim (F1.link Δ s), Subsingleton (F1.homology (F1.link Δ s) i)
```

Uses: [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

## File `Library/Base016/Basic.lean`

<a id="def-f16-coxetermatrix-geometricform"></a>
**`F16.CoxeterMatrix.geometricForm`** (line 45). The canonical bilinear form of a Coxeter matrix on the free real vector space on the index set: the symmetric form whose Gram matrix in the basis of simple roots has entries `-cos (π / M i i')`.

```lean
def F16.CoxeterMatrix.geometricForm.{u_1} : {B : Type u_1} → CoxeterMatrix B → LinearMap.BilinForm ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦
  Finsupp.linearCombination ℝ fun (i : B) ↦ Finsupp.linearCombination ℝ fun (i' : B) ↦ -Real.cos (Real.pi / ↑(M.M i i'))
```

<a id="def-f16-coxetermatrix-geometricreflection"></a>
**`F16.CoxeterMatrix.geometricReflection`** (line 55). The simple reflection of the geometric representation attached to an index `i`: the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`.

```lean
def F16.CoxeterMatrix.geometricReflection.{u_1} : {B : Type u_1} → CoxeterMatrix B → B → Module.End ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) (i : B) ↦
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) fun₀ | i => 1) ∘ₗ (2 • (F16.CoxeterMatrix.geometricForm M) fun₀ | i => 1)
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-f16-coxetersystem-geometricrepresentation"></a>
**`F16.CoxeterSystem.geometricRepresentation`** (line 73). The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.

```lean
def F16.CoxeterSystem.geometricRepresentation.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Representation ℝ W (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  cs.lift ⟨F16.CoxeterMatrix.geometricReflection M, ⋯⟩
```

Uses: [`F16.CoxeterMatrix.geometricReflection`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricreflection).

<a id="def-f16-bicolouring"></a>
**`F16.Bicolouring`** (line 113). A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.

```lean
structure F16.Bicolouring.{u_1, u_2} {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) : Type u_1
number of parameters: 5
fields:
  F16.Bicolouring.colour : B → Bool
  F16.Bicolouring.comm : ∀ (i j : B), self.colour i = self.colour j → Commute (cs.simple i) (cs.simple j)
constructor:
  F16.Bicolouring.mk.{u_1, u_2} {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (colour : B → Bool) (comm : ∀ (i j : B), colour i = colour j → Commute (cs.simple i) (cs.simple j)) :
    F16.Bicolouring cs
```

<a id="def-f16-bicolouring-prod"></a>
**`F16.Bicolouring.prod`** (line 121). The product of the simple reflections of colour `b` (in any order: they commute): `c_b = χ.prod true`, `c_w = χ.prod false`.

```lean
def F16.Bicolouring.prod.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} →
    [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Bool → W :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (b : Bool) ↦
  {i : B | χ.colour i = b}.noncommProd cs.simple ⋯
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-f16-bicolouring-order"></a>
**`F16.Bicolouring.order`** (line 129). `h = orderOf (c_b * c_w)`, the order of the bipartite product.

```lean
def F16.Bicolouring.order.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} →
    [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  orderOf (χ.prod true * χ.prod false)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-f16-altprod"></a>
**`F16.altProd`** (line 135). The alternating product `x * y * x * y * ⋯` with `k` factors, starting with `x` (`altProd x y 0 = 1`).

```lean
def F16.altProd.{u_1} : {G : Type u_1} → [Monoid G] → G → G → ℕ → G :=
fun {G : Type u_1} [Monoid G] (x y : G) (x_1 : ℕ) ↦
  Nat.brecOn (motive := fun (x : ℕ) ↦ G → G → G) x_1 F16.altProd._f x y
```

<a id="def-f16-coxetergraph"></a>
**`F16.coxeterGraph`** (line 149). 

```lean
def F16.coxeterGraph.{u_1} : {B : Type u_1} → CoxeterMatrix B → SimpleGraph B :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦ SimpleGraph.fromRel fun (i j : B) ↦ M.M i j ≠ 2
```

<a id="def-f16-simpleroot"></a>
**`F16.simpleRoot`** (line 160). The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.

```lean
def F16.simpleRoot.{u_1} : {B : Type u_1} → B → B →₀ ℝ :=
fun {B : Type u_1} (i : B) ↦ fun₀ | i => 1
```

<a id="def-f16-roots"></a>
**`F16.roots`** (line 164). The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`.

```lean
def F16.roots.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  {β : B →₀ ℝ | ∃ (w : W) (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i) = β}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-f16-isnonneg"></a>
**`F16.IsNonneg`** (line 168). `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`.

```lean
def F16.IsNonneg.{u_1} : {B : Type u_1} → (B →₀ ℝ) → Prop :=
fun {B : Type u_1} (v : B →₀ ℝ) ↦ ∀ (i : B), 0 ≤ v i
```

<a id="def-f16-positiveroots"></a>
**`F16.positiveRoots`** (line 172). The positive roots `Φ⁺`: the roots with all coefficients `≥ 0`.

```lean
def F16.positiveRoots.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  {β : B →₀ ℝ | β ∈ F16.roots cs ∧ F16.IsNonneg β}
```

Uses: [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg).

<a id="def-f16-isrootreflection"></a>
**`F16.IsRootReflection`** (line 176). `t` is a reflection attached to the vector `β`: `β = σ(w) α_i` and `t = w s_i w⁻¹` for some `w ∈ W`, `i ∈ B` (for a root `β` this is `s_β`).

```lean
def F16.IsRootReflection.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → W → Prop :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) ↦
  ∃ (w : W) (i : B),
    ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i) = β ∧ t = w * cs.simple i * w⁻¹
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-f16-isirreducible"></a>
**`F16.IsIrreducible`** (line 188). `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.

```lean
def F16.IsIrreducible.{u_1} : {B : Type u_1} → CoxeterMatrix B → Prop :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦ Nonempty B ∧ (F16.coxeterGraph M).Connected
```

Uses: [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-f16-verts"></a>
**`F16.verts`** (line 238). The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.

```lean
def F16.verts.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Finset V :=
fun {V : Type u_1} [LinearOrder V] (X : Finset (Finset V)) ↦ {v ∈ X.biUnion id | {v} ∈ X}
```

<a id="def-f16-issimpisomap"></a>
**`F16.IsSimpIsoMap`** (line 243). `e` is a simplicial isomorphism from `X` (on `V`) to `Y` (on `W`):

```lean
def F16.IsSimpIsoMap.{u_1, u_2} : {V : Type u_1} →
  [inst : LinearOrder V] →
    {W : Type u_2} →
      [inst_1 : LinearOrder W] →
        (X : Finset (Finset V)) → (Y : Finset (Finset W)) → ↥(F16.verts X) ≃ ↥(F16.verts Y) → Prop :=
fun {V : Type u_1} [LinearOrder V] {W : Type u_2} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : ↥(F16.verts X) ≃ ↥(F16.verts Y)) ↦
  (∀ s ∈ X, s ⊆ F16.verts X) ∧
    (∀ t ∈ Y, t ⊆ F16.verts Y) ∧
      ∀ (s : Finset ↥(F16.verts X)),
        Finset.map (Function.Embedding.subtype fun (x : V) ↦ x ∈ F16.verts X) s ∈ X ↔
          Finset.map (Function.Embedding.subtype fun (x : W) ↦ x ∈ F16.verts Y) (Finset.map e.toEmbedding s) ∈ Y
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-f16-simpiso"></a>
**`F16.SimpIso`** (line 250). `X ≅ Y`: there is a simplicial isomorphism from `X` to `Y` (the vertex types may differ).

```lean
def F16.SimpIso.{u_1, u_2} : {V : Type u_1} →
  [LinearOrder V] → {W : Type u_2} → [LinearOrder W] → Finset (Finset V) → Finset (Finset W) → Prop :=
fun {V : Type u_1} [LinearOrder V] {W : Type u_2} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) ↦
  ∃ (e : ↥(F16.verts X) ≃ ↥(F16.verts Y)), F16.IsSimpIsoMap X Y e
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.IsSimpIsoMap`](VERIFY-DEFINITIONS.md#def-f16-issimpisomap).

<a id="def-f16-cpfvtx"></a>
**`F16.CPFVtx`** (line 318). a root `a = p(a, y)` and a point `y` (for a vertex, `y ∈ W x_a`).

```lean
structure F16.CPFVtx (B : Type) : Type
number of parameters: 1
fields:
  F16.CPFVtx.root : B →₀ ℝ
  F16.CPFVtx.pt : B →₀ ℝ
constructor:
  F16.CPFVtx.mk {B : Type} (root pt : B →₀ ℝ) : F16.CPFVtx B
```

<a id="def-f16-cpfvtx-linearorder"></a>
**`F16.CPFVtx.linearOrder`** (line 327). A linear order on the vertices of `CPF(W)`; the definition of homology needs an order.

```lean
@[instance_reducible] def F16.CPFVtx.linearOrder : (B : Type) → LinearOrder (F16.CPFVtx B) :=
fun (B : Type) ↦ IsWellOrder.linearOrder WellOrderingRel
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

<a id="def-f16-atomof"></a>
**`F16.AtomOf`** (line 335). One vertex of an orbit complex: an orbit, given as the finite set `val` of its elements.

```lean
structure F16.AtomOf.{u_1} (V : Type u_1) : Type u_1
number of parameters: 1
fields:
  F16.AtomOf.val : Finset V
constructor:
  F16.AtomOf.mk.{u_1} {V : Type u_1} (val : Finset V) : F16.AtomOf V
```

<a id="def-f16-atomof-emb"></a>
**`F16.AtomOf.emb`** (line 342). The embedding `Finset V ↪ AtomOf V`, `s ↦ ⟨s⟩`.

```lean
def F16.AtomOf.emb.{u_1} : (V : Type u_1) → Finset V ↪ F16.AtomOf V :=
fun (V : Type u_1) ↦ { toFun := F16.AtomOf.mk, inj' := ⋯ }
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof).

<a id="def-f16-atomof-linearorder"></a>
**`F16.AtomOf.linearOrder`** (line 346). A linear order on the vertices of an orbit complex; the definition of homology needs an order.

```lean
@[instance_reducible] def F16.AtomOf.linearOrder.{u_1} : (V : Type u_1) → LinearOrder (F16.AtomOf V) :=
fun (V : Type u_1) ↦ IsWellOrder.linearOrder WellOrderingRel
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof).

<a id="def-f16-apos"></a>
**`F16.aPos`** (line 357). the positive roots `σ(u) α_i` (`u ∈ W`, `i ∈ B`) with every coefficient `≥ 0`, as a `Finset`: the image of the finite set `W × B`, filtered, union the image of `B`.

```lean
def F16.aPos : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → [Finite W] → CoxeterSystem M W → Finset (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) ↦
  Finset.filter F16.IsNonneg
      (Finset.image (fun (p : W × B) ↦ ((F16.CoxeterSystem.geometricRepresentation cs) p.1) (F16.simpleRoot p.2))
        Finset.univ) ∪
    Finset.image (fun (i : B) ↦ -F16.simpleRoot i) Finset.univ
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-f16-rphi"></a>
**`F16.Rphi`** (line 366). JV (7): `R(α) = -α` for `α ∈ Π_w`; `R(-β) = β` for `β ∈ Π_b`; `R(α) = c(α)` otherwise, `c = c_b c_w`.

```lean
def F16.Rphi : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) ↦
  if ∃ (i : B), χ.colour i = false ∧ a = F16.simpleRoot i then -a
  else
    if ∃ (i : B), χ.colour i = true ∧ a = -F16.simpleRoot i then -a
    else ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true * χ.prod false)) a
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-f16-sphi"></a>
**`F16.Sphi`** (line 375). JV (9): `S` fixes `-Π_w`; `S(±β) = ∓β` for `β ∈ Π_b`; `S(α) = c_b(α)` for `α ∈ Φ⁺ \ Π_b`.

```lean
def F16.Sphi : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) ↦
  if ∃ (i : B), χ.colour i = false ∧ a = -F16.simpleRoot i then a
  else
    if ∃ (i : B), χ.colour i = true ∧ (a = F16.simpleRoot i ∨ a = -F16.simpleRoot i) then -a
    else ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) a
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-f16-compat"></a>
**`F16.Compat`** (line 383). DJ Def. 2.15: "`(-α_i) ∥ β` iff the `α_i`-coefficient of `β` is `0`; `∥` is `R`-invariant".

```lean
def F16.Compat : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a b : B →₀ ℝ) ↦
  ∃ (k : ℕ) (i : B), (F16.Rphi χ)^[k] a = -F16.simpleRoot i ∧ ((F16.Rphi χ)^[k] b) i = 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-f16-gammac"></a>
**`F16.gammaC`** (line 391). the subsets `f` of `Φ_{≥-1}` whose elements are pairwise compatible (`Compat a b` for all `a ≠ b` in `f`, both orders) -- the flag complex of `∥`.

```lean
def F16.gammaC : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (Finset (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  {f ∈ (F16.aPos cs).powerset | ∀ a ∈ f, ∀ b ∈ f, a ≠ b → F16.Compat χ a b}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat).

<a id="def-f16-lev"></a>
**`F16.lev`** (line 397). JV (4)-(8): `Π^(0) = -Π_w`, `Π^(1) = Π_b` and `R(Π^(i)) = Π^(i+2)`, so `Π^(2k) = R^k(-Π_w)` and `Π^(2k+1) = R^k(Π_b)`; used for `0 ≤ i ≤ h`.

```lean
def F16.lev : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : ℕ) ↦
  if i % 2 = 0 then (F16.Rphi χ)^[i / 2] '' {a : B →₀ ℝ | ∃ (j : B), χ.colour j = false ∧ a = -F16.simpleRoot j}
  else (F16.Rphi χ)^[i / 2] '' {a : B →₀ ℝ | ∃ (j : B), χ.colour j = true ∧ a = F16.simpleRoot j}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-f16-xv"></a>
**`F16.xv`** (line 404). a solution `x` of `x - c x = a`, chosen by `Classical.epsilon`.

```lean
def F16.xv : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) ↦
  Classical.epsilon fun (x : B →₀ ℝ) ↦
    x - ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true * χ.prod false)) x = a
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-f16-cpf"></a>
**`F16.cpf`** (line 411). vertices `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`; faces `{(a, σ(u) x_a) : a ∈ f}` for `f ∈ Γ` and `u ∈ W` ("compatible root sets with ONE `u`"; `f = ∅` gives the empty face).

```lean
def F16.cpf : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (Finset (F16.CPFVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  Finset.image
    (fun (p : Finset (B →₀ ℝ) × W) ↦
      Finset.image
        (fun (a : B →₀ ℝ) ↦ { root := a, pt := ((F16.CoxeterSystem.geometricRepresentation cs) p.2) (F16.xv χ a) }) p.1)
    (F16.gammaC χ ×ˢ Finset.univ)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-f16-rootrefl"></a>
**`F16.rootRefl`** (line 420). 

```lean
def F16.rootRefl : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (β : B →₀ ℝ) ↦
  Classical.epsilon (F16.IsRootReflection cs β)
```

Uses: [`F16.IsRootReflection`](VERIFY-DEFINITIONS.md#def-f16-isrootreflection).

<a id="def-f16-lvlfactor"></a>
**`F16.lvlFactor`** (line 424). 

```lean
def F16.lvlFactor : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℕ → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) (i : ℕ) ↦
  if a ∈ F16.lev χ i then F16.rootRefl cs a else 1
```

Uses: [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.lev`](VERIFY-DEFINITIONS.md#def-f16-lev).

<a id="def-f16-kappa"></a>
**`F16.kappa`** (line 429). 

```lean
def F16.kappa : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) ↦
  (List.map (F16.lvlFactor χ a) (List.range χ.order)).prod
```

Uses: [`F16.lvlFactor`](VERIFY-DEFINITIONS.md#def-f16-lvlfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f16-lam"></a>
**`F16.lam`** (line 432). 

```lean
def F16.lam : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) ↦
  F16.lvlFactor χ a 0 * χ.prod false
```

Uses: [`F16.lvlFactor`](VERIFY-DEFINITIONS.md#def-f16-lvlfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-f16-chooseu"></a>
**`F16.chooseU`** (line 435). some `u` with `σ(u) x_a = y` (`Classical.epsilon`; any value when there is none).

```lean
def F16.chooseU : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → (B →₀ ℝ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a y : B →₀ ℝ) ↦
  Classical.epsilon fun (u : W) ↦ ((F16.CoxeterSystem.geometricRepresentation cs) u) (F16.xv χ a) = y
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-f16-rx"></a>
**`F16.Rx`** (line 440). `R(f, wW_f) = (Rf, wW_f κ_f)`; on the vertex `(a, σ(u) x_a)` (the face `f = {a}`, `u` chosen): `(R a, σ(u κ_{a}) x_{R a})`.

```lean
def F16.Rx : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : F16.CPFVtx B) ↦
  { root := F16.Rphi χ v.root,
    pt :=
      ((F16.CoxeterSystem.geometricRepresentation cs) (F16.chooseU χ v.root v.pt * F16.kappa χ v.root))
        (F16.xv χ (F16.Rphi χ v.root)) }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.kappa`](VERIFY-DEFINITIONS.md#def-f16-kappa), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.chooseU`](VERIFY-DEFINITIONS.md#def-f16-chooseu), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-f16-sx"></a>
**`F16.Sx`** (line 446). 6.1: `S(f, wW_f) = (Sf, wW_f λ_f)`; on the vertex `(a, σ(u) x_a)`: `(S a, σ(u λ_{a}) x_{S a})`.

```lean
def F16.Sx : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : F16.CPFVtx B) ↦
  { root := F16.Sphi χ v.root,
    pt :=
      ((F16.CoxeterSystem.geometricRepresentation cs) (F16.chooseU χ v.root v.pt * F16.lam χ v.root))
        (F16.xv χ (F16.Sphi χ v.root)) }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.lam`](VERIFY-DEFINITIONS.md#def-f16-lam), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Sphi`](VERIFY-DEFINITIONS.md#def-f16-sphi), [`F16.chooseU`](VERIFY-DEFINITIONS.md#def-f16-chooseu), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-f16-srx"></a>
**`F16.SRx`** (line 452). JV (32): `SR(f, wW_f) = (SRf, wW_f μ_f)`, `μ_f = κ_f λ_{Rf}`.

```lean
def F16.SRx : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : F16.CPFVtx B) ↦
  F16.Sx χ (F16.Rx χ v)
```

Uses: [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-f16-act"></a>
**`F16.act`** (line 456). `u'.(a, y) = (a, σ(u') y)`.

```lean
def F16.act : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (v : F16.CPFVtx B) ↦
  { root := v.root, pt := ((F16.CoxeterSystem.geometricRepresentation cs) u) v.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-f16-refl"></a>
**`F16.Refl`** (line 462). 

```lean
inductive F16.Refl : Type
number of parameters: 0
constructors:
F16.Refl.S : F16.Refl
F16.Refl.SR : F16.Refl
```

<a id="def-f16-fx"></a>
**`F16.Fx`** (line 470). 

```lean
def F16.Fx : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.Refl → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : F16.Refl) ↦
  match (motive := F16.Refl → F16.CPFVtx B → F16.CPFVtx B) x with
  | F16.Refl.S => F16.Sx χ
  | F16.Refl.SR => F16.SRx χ
```

Uses: [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-f16-tmap"></a>
**`F16.Tmap`** (line 474). `g = F ∘ w`: `T(v) = F(w . v)`.

```lean
def F16.Tmap : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.Refl → W → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (F : F16.Refl) (w : W) (v : F16.CPFVtx B) ↦
  F16.Fx χ F (F16.act cs w v)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Fx`](VERIFY-DEFINITIONS.md#def-f16-fx), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-f16-atoms"></a>
**`F16.atoms`** (line 485). 

```lean
def F16.atoms.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → (V → V) → Finset (Finset V) :=
fun {V : Type u_1} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) ↦
  {s ∈ Y | s.Nonempty ∧ Finset.image T s = s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → Finset.image T t = t → t = s}
```

<a id="def-f16-orbitc"></a>
**`F16.orbitC`** (line 489). 

```lean
def F16.orbitC.{u_1} : {V : Type u_1} →
  [LinearOrder V] → Finset (Finset V) → (V → V) → Finset (Finset (F16.AtomOf V)) :=
fun {V : Type u_1} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) ↦
  {A ∈ (Finset.map (F16.AtomOf.emb V) (F16.atoms Y T)).powerset | A.biUnion F16.AtomOf.val ∈ Y}
```

Uses: [`F16.atoms`](VERIFY-DEFINITIONS.md#def-f16-atoms), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.AtomOf.emb`](VERIFY-DEFINITIONS.md#def-f16-atomof-emb).

<a id="def-f16-kfw"></a>
**`F16.Kfw`** (line 498). 

```lean
def F16.Kfw : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → F16.Refl → W → Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (w : W) ↦
  F16.orbitC (F16.cpf cs χ) (F16.Tmap χ F w)
```

Uses: [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

## File `Library/Base018/Basic.lean`

<a id="def-f18-coxfactor"></a>
**`F18.CoxFactor`** (line 45). Fields: the index type `B` with its `Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`, the bicolouring `chi`, and `IsIrreducible M`.

```lean
structure F18.CoxFactor : Type 1
number of parameters: 0
fields:
  F18.CoxFactor.B : Type
  F18.CoxFactor.instFintype : Fintype self.B
  F18.CoxFactor.instDecEq : DecidableEq self.B
  F18.CoxFactor.M : CoxeterMatrix self.B
  F18.CoxFactor.G : Type
  F18.CoxFactor.instGroup : Group self.G
  F18.CoxFactor.instFinite : Finite self.G
  F18.CoxFactor.cs : CoxeterSystem self.M self.G
  F18.CoxFactor.chi : F16.Bicolouring self.cs
  F18.CoxFactor.irr : F16.IsIrreducible self.M
constructor:
  F18.CoxFactor.mk (B : Type) [instFintype : Fintype B] [instDecEq : DecidableEq B] (M : CoxeterMatrix B) (G : Type)
    [instGroup : Group G] [instFinite : Finite G] (cs : CoxeterSystem M G) (chi : F16.Bicolouring cs)
    (irr : F16.IsIrreducible M) : F18.CoxFactor
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Base074/Basic.lean`

<a id="def-f74-coneof"></a>
**`F74.coneOf`** (line 17). The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations.

```lean
def F74.coneOf.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset ι → Set U :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (ρ : ι → U) (c : Finset ι) ↦
  {x : U | ∃ (l : ι → ℝ), (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}
```

<a id="def-f74-iscompletefan"></a>
**`F74.IsCompleteFan`** (line 21). every ray of a cone lies in `E`; the rays of a cone are linearly independent; two cones meet in the cone over their common generators; every point of `E` lies in a cone.

```lean
def F74.IsCompleteFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} → [LinearOrder ι] → Submodule ℝ U → (ι → U) → Finset (Finset ι) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) ↦
  F1.IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
      (∀ c ∈ Φ, LinearIndependent ℝ fun (a : ↥c) ↦ ρ ↑a) ∧
        (∀ c ∈ Φ, ∀ c' ∈ Φ, F74.coneOf ρ c ∩ F74.coneOf ρ c' = F74.coneOf ρ (c ∩ c')) ∧
          ∀ x ∈ E, ∃ c ∈ Φ, x ∈ F74.coneOf ρ c
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex).

<a id="def-f74-isfundamentalweights"></a>
**`F74.IsFundamentalWeights`** (line 73). `ω` is the family of the fundamental weights: `ω i` has the product 1 with the simple root `α_i` and the product 0 with the other simple roots, for the form with `⟨α_i, α_i⟩ = 1`.

```lean
def F74.IsFundamentalWeights : {B : Type} → [DecidableEq B] → CoxeterMatrix B → (B → B →₀ ℝ) → Prop :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) ↦
  ∀ (i j : B), ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) (ω i) = if j = i then 1 else 0
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-f74-twist"></a>
**`F74.Twist`** (line 77). `Twist m y' y k' k` says `ζ^(k') y' = ζ^k y` in `V ⊗ ℂ` for `ζ = exp(iπ/m)` and `y' = ± y` (the sign `s_F(a)` absorbed as a half turn `+ m`): either `y' = y` and `k' = k`, or `y' = -y` and `k' = k + m`.

```lean
def F74.Twist : {B : Type} → {n : ℕ} → ℕ → (B →₀ ℝ) → (B →₀ ℝ) → ZMod n → ZMod n → Prop :=
fun {B : Type} {n : ℕ} (m : ℕ) (y' y : B →₀ ℝ) (k' k : ZMod n) ↦ y' = y ∧ k' = k ∨ y' = -y ∧ k' = k + ↑m
```

<a id="def-f74-isdecoration"></a>
**`F74.IsDecoration`** (line 83). `k a` gives the angle `π k_a/(h+2)` of the ray of the almost positive root `a`. The conditions fix `k` at the start (`0` at `-α_i` for a node `i` of the first colour, `1` at `α_j` for a node `j` of the second colour) and say how `k` changes under the rotation `R` (`k + 2`) and under the reflection `S` (`-k`), with a half turn when the vector changes its sign. The values at other vectors are not used.

```lean
def F74.IsDecoration : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) → (χ : F16.Bicolouring cs) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  (∀ (i : B), χ.colour i = false → k (-F16.simpleRoot i) = 0) ∧
    (∀ (j : B), χ.colour j = true → k (F16.simpleRoot j) = 1) ∧
      (∀ a ∈ F16.aPos cs,
          F74.Twist (χ.order + 2) (F16.Rx χ { root := a, pt := F16.xv χ a }).pt (F16.xv χ a) (k (F16.Rphi χ a))
            (k a + 2)) ∧
        ∀ a ∈ F16.aPos cs,
          F74.Twist (χ.order + 2) (F16.Sx χ { root := a, pt := F16.xv χ a }).pt (F16.xv χ a) (k (F16.Sphi χ a)) (-k a)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Twist`](VERIFY-DEFINITIONS.md#def-f74-twist), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.Sphi`](VERIFY-DEFINITIONS.md#def-f16-sphi), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-f74-xivtx"></a>
**`F74.XiVtx`** (line 110). a vertex `vtx` of `X = CPF(W)` in the copy `X+` (`half = false`, placed at `Φ(v) = ζ(a) y`) or `X-` (`half = true`, placed at `ν Φ(v)`, one half step on).

```lean
structure F74.XiVtx (B : Type) : Type
number of parameters: 1
fields:
  F74.XiVtx.half : Bool
  F74.XiVtx.vtx : F16.CPFVtx B
constructor:
  F74.XiVtx.mk {B : Type} (half : Bool) (vtx : F16.CPFVtx B) : F74.XiVtx B
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

<a id="def-f74-xivtx-linearorder"></a>
**`F74.XiVtx.linearOrder`** (line 118). A linear order on `XiVtx B` (any would do).

```lean
@[instance_reducible] def F74.XiVtx.linearOrder : (B : Type) → LinearOrder (F74.XiVtx B) :=
fun (B : Type) ↦ IsWellOrder.linearOrder WellOrderingRel
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx).

<a id="def-f74-xiangle"></a>
**`F74.xiAngle`** (line 129). `π (k_a + half) / (h + 2)` (`k_a` read in `0 ..< 2(h+2)`).

```lean
def F74.xiAngle : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Fintype B] →
        {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → F74.XiVtx B → ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : F74.XiVtx B) ↦
  Real.pi * (↑(k v.vtx.root).val + if v.half = true then 1 else 0) / (↑χ.order + 2)
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f74-xiray"></a>
**`F74.xiRay`** (line 134). `V ⊗ ℂ = V × V` (real part, imaginary part); the vertex `(half, (a, y))` goes to `exp(iθ) y = (cos θ • y, sin θ • y)`, `θ = xiAngle`.

```lean
def F74.xiRay : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Fintype B] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → F74.XiVtx B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : F74.XiVtx B) ↦
  (Real.cos (F74.xiAngle χ k v) • v.vtx.pt, Real.sin (F74.xiAngle χ k v) • v.vtx.pt)
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.xiAngle`](VERIFY-DEFINITIONS.md#def-f74-xiangle), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f74-absdk"></a>
**`F74.absDk`** (line 140). 

```lean
def F74.absDk : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Fintype B] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → F16.CPFVtx B → F16.CPFVtx B → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : F16.CPFVtx B) ↦
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f74-mixedadj"></a>
**`F74.mixedAdj`** (line 147). the vertex `v = (a, y)` of `X+` and the vertex `w = (b, y')` of `X-` are adjacent iff the pair of rays `(y, y')` is `W`-conjugate to `(ω_i, u ω_j)`, `u = t_e t_{-e} t_e ⋯` with `max(|dk| - 2, 0)` factors (`ℕ` subtraction), `e` the colour of `i` (`t_e = χ.prod e`).

```lean
def F74.mixedAdj : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Fintype B] →
        (cs : CoxeterSystem M W) →
          (χ : F16.Bicolouring cs) →
            (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → F16.CPFVtx B → F16.CPFVtx B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : F16.CPFVtx B) ↦
  ∃ (g : W) (i : B) (j : B) (t : ℝ) (s : ℝ),
    0 < t ∧
      0 < s ∧
        ((F16.CoxeterSystem.geometricRepresentation cs) g) v.pt = t • ω i ∧
          ((F16.CoxeterSystem.geometricRepresentation cs) g) w.pt =
            s •
              ((F16.CoxeterSystem.geometricRepresentation cs)
                  (F16.altProd (χ.prod (χ.colour i)) (χ.prod !χ.colour i) (F74.absDk χ k v w - 2)))
                (ω j)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.altProd`](VERIFY-DEFINITIONS.md#def-f16-altprod), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F74.absDk`](VERIFY-DEFINITIONS.md#def-f74-absdk), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f74-xifacets"></a>
**`F74.xiFacets`** (line 161). `s+ ∪ s-` with `s+` a facet of `X = CPF(W)` in the copy `X+`, `s-` a facet of `X` in the copy `X-`, and every vertex of `s+` `mixedAdj` to every vertex of `s-`.

```lean
def F74.xiFacets : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Finset (Finset (F74.XiVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  Finset.image
    (fun (p : Finset (F16.CPFVtx B) × Finset (F16.CPFVtx B)) ↦
      Finset.image (F74.XiVtx.mk false) p.1 ∪ Finset.image (F74.XiVtx.mk true) p.2)
    ({p ∈ F1.facets (F16.cpf cs χ) ×ˢ F1.facets (F16.cpf cs χ) | ∀ v ∈ p.1, ∀ w ∈ p.2, F74.mixedAdj cs χ ω k v w})
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F74.mixedAdj`](VERIFY-DEFINITIONS.md#def-f74-mixedadj), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f74-xi"></a>
**`F74.Xi`** (line 169). The simplicial complex of the doubled cluster fan `Fan(W)`: its facets are the unions of a facet of the first copy of `CPF(W)` and a facet of the second copy, such that each vertex of the one is joined to each vertex of the other (`mixedAdj`); its faces are all subsets of these facets.

```lean
def F74.Xi : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Finset (Finset (F74.XiVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  (F74.xiFacets cs χ ω k).biUnion Finset.powerset
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F74.xiFacets`](VERIFY-DEFINITIONS.md#def-f74-xifacets), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f74-iscluster"></a>
**`F74.IsCluster`** (line 185). A cluster:

```lean
def F74.IsCluster : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (C : Finset (B →₀ ℝ)) ↦
  C ∈ F16.gammaC χ ∧ ∀ D ∈ F16.gammaC χ, C ⊆ D → C = D
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac).

## File `Library/Base075/Basic.lean`

<a id="def-f75-coneof"></a>
**`F75.coneOf`** (line 23). The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations.

```lean
def F75.coneOf.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset ι → Set U :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (ρ : ι → U) (c : Finset ι) ↦
  {x : U | ∃ (l : ι → ℝ), (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}
```

<a id="def-f75-iscompletefan"></a>
**`F75.IsCompleteFan`** (line 28). every ray of a cone lies in `E`; the rays of a cone are linearly independent; two cones meet in the cone over their common generators; every point of `E` lies in a cone.

```lean
def F75.IsCompleteFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} → [LinearOrder ι] → Submodule ℝ U → (ι → U) → Finset (Finset ι) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) ↦
  F1.IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
      (∀ c ∈ Φ, LinearIndependent ℝ fun (a : ↥c) ↦ ρ ↑a) ∧
        (∀ c ∈ Φ, ∀ c' ∈ Φ, F75.coneOf ρ c ∩ F75.coneOf ρ c' = F75.coneOf ρ (c ∩ c')) ∧
          ∀ x ∈ E, ∃ c ∈ Φ, x ∈ F75.coneOf ρ c
```

Uses: [`F75.coneOf`](VERIFY-DEFINITIONS.md#def-f75-coneof), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex).

## File `Library/Base079/Basic.lean`

<a id="def-f79-winlift"></a>
**`F79.winLift`** (line 25). `a^`: `a` itself if its level is `≤ θ` ("in the window"), else its deck lift `-c⁻¹ a` (the deck transformation `T⁻¹`).

```lean
def F79.winLift : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (θ : ℕ)
    (a : B →₀ ℝ) ↦
  if HXT41.levIdx χ a ≤ θ then a else -((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true * χ.prod false)⁻¹) a
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-f79-elapsed"></a>
**`F79.elapsed`** (line 36). `E(a, b)`. `κ(a)` is the level `k_a` in the window and `k_a - (h + 2)` for a lifted root (an integer: no natural subtraction).

```lean
def F79.elapsed : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (θ : ℕ)
    (a : B →₀ ℝ) ↦
  ↑θ - if HXT41.levIdx χ a ≤ θ then ↑(HXT41.levIdx χ a) else ↑(HXT41.levIdx χ a) - (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Brchart.lean`

<a id="def-brchart-sig"></a>
**`BRCHART.sig`** (line 20). Formula (17): the maximal tropical cone `σ^a = φ(a)⁻¹(ℝ_(≥0)^(I(a)))`.

```lean
def BRCHART.sig : (A : CLCHART.TropAtlas) → A.V → Set A.X :=
fun (A : CLCHART.TropAtlas) (a : A.V) ↦ {x : A.X | ∀ (i : A.I a), 0 ≤ ↑x a i}
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-brchart-inch"></a>
**`BRCHART.inCh`** (line 23). Formula (18): the set `τ(s) = φ(s)(τ) ⊆ ℝ^(I(s))`.

```lean
def BRCHART.inCh : (A : CLCHART.TropAtlas) → (s : A.V) → Set A.X → Set (A.I s → ℝ) :=
fun (A : CLCHART.TropAtlas) (s : A.V) (τ : Set A.X) ↦ (fun (x : A.X) ↦ ↑x s) '' τ
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-brchart-isface"></a>
**`BRCHART.IsFace`** (line 26). `F` is a face of the convex cone `K` in a real vector space: `F = K ∩ {l = 0}` for a linear form `l` that is `≥ 0` on `K` (the definition of toric geometry, which the source uses).

```lean
def BRCHART.IsFace : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set E → Set E → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F K : Set E) ↦
  ∃ (l : E →ₗ[ℝ] ℝ), (∀ v ∈ K, 0 ≤ l v) ∧ F = {v : E | v ∈ K ∧ l v = 0}
```

<a id="def-brchart-istface"></a>
**`BRCHART.IsTFace`** (line 29). Section 4.3: a subset `τ ⊆ σ` is a face of the maximal tropical cone `σ` if for some vertex `s` the set `τ(s)` is a face of the cone `σ(s)`.

```lean
def BRCHART.IsTFace : (A : CLCHART.TropAtlas) → Set A.X → Set A.X → Prop :=
fun (A : CLCHART.TropAtlas) (τ σ : Set A.X) ↦
  τ ⊆ σ ∧ ∃ (s : A.V), BRCHART.IsFace (BRCHART.inCh A s τ) (BRCHART.inCh A s σ)
```

Uses: [`BRCHART.IsFace`](VERIFY-DEFINITIONS.md#def-brchart-isface), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.inCh`](VERIFY-DEFINITIONS.md#def-brchart-inch).

<a id="def-brchart-sig-2"></a>
**`BRCHART.Sig`** (line 32). Section 4.3: the tropical fan `Σ`, the set of the tropical cones; a tropical cone is a face of a maximal tropical cone.

```lean
def BRCHART.Sig : (A : CLCHART.TropAtlas) → Set (Set A.X) :=
fun (A : CLCHART.TropAtlas) ↦ {τ : Set A.X | ∃ (a : A.V), BRCHART.IsTFace A τ (BRCHART.sig A a)}
```

Uses: [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.IsTFace`](VERIFY-DEFINITIONS.md#def-brchart-istface).

<a id="def-brchart-rint"></a>
**`BRCHART.rint`** (line 35). Section 8.1: the relative interior `int(τ) = τ ∖ ⋃_(τ' ⊊ τ) τ'`, the union over the cones `τ' ∈ Σ`.

```lean
def BRCHART.rint : (A : CLCHART.TropAtlas) → Set A.X → Set A.X :=
fun (A : CLCHART.TropAtlas) (τ : Set A.X) ↦ {x : A.X | x ∈ τ ∧ ∀ τ' ∈ BRCHART.Sig A, τ' ⊂ τ → x ∉ τ'}
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.Sig`](VERIFY-DEFINITIONS.md#def-brchart-sig-2).

<a id="def-brchart-star0"></a>
**`BRCHART.star0`** (line 38). Section 8.1: the open star `star⁰(τ) = ⋃_(τ ⊆ τ') int(τ')`, the union over the cones `τ' ∈ Σ`.

```lean
def BRCHART.star0 : (A : CLCHART.TropAtlas) → Set A.X → Set A.X :=
fun (A : CLCHART.TropAtlas) (τ : Set A.X) ↦ {x : A.X | ∃ τ' ∈ BRCHART.Sig A, τ ⊆ τ' ∧ x ∈ BRCHART.rint A τ'}
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.rint`](VERIFY-DEFINITIONS.md#def-brchart-rint), [`BRCHART.Sig`](VERIFY-DEFINITIONS.md#def-brchart-sig-2).

<a id="def-brchart-spn"></a>
**`BRCHART.spn`** (line 41). Section 7.1: the subspace `⟨τ(s)⟩ ⊆ ℝ^(I(s))` spanned by `τ(s)`.

```lean
def BRCHART.spn : (A : CLCHART.TropAtlas) → (s : A.V) → Set A.X → Submodule ℝ (A.I s → ℝ) :=
fun (A : CLCHART.TropAtlas) (s : A.V) (τ : Set A.X) ↦ Submodule.span ℝ (BRCHART.inCh A s τ)
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.inCh`](VERIFY-DEFINITIONS.md#def-brchart-inch).

<a id="def-brchart-glue"></a>
**`BRCHART.glue`** (line 44). Section 7.1, diagrams (38), (39): the space `X/⟨τ⟩`, glued from the quotients `ℝ^(I(s)) / ⟨τ(s)⟩` for the vertices `s` with `τ ⊆ σ^s`.

```lean
def BRCHART.glue : (A : CLCHART.TropAtlas) → Set A.X → Setoid A.X :=
fun (A : CLCHART.TropAtlas) (τ : Set A.X) ↦
  { r := fun (x x' : A.X) ↦ ∀ (s : A.V), τ ⊆ BRCHART.sig A s → ↑x s - ↑x' s ∈ BRCHART.spn A s τ, iseqv := ⋯ }
```

Uses: [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig), [`BRCHART.spn`](VERIFY-DEFINITIONS.md#def-brchart-spn), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-brchart-qt"></a>
**`BRCHART.qt`** (line 50). Diagram (39): the map `q_τ : X → X/⟨τ⟩`.

```lean
def BRCHART.qt : (A : CLCHART.TropAtlas) → (τ : Set A.X) → A.X → Quotient (BRCHART.glue A τ) :=
fun (A : CLCHART.TropAtlas) (τ : Set A.X) ↦ Quotient.mk (BRCHART.glue A τ)
```

Uses: [`BRCHART.glue`](VERIFY-DEFINITIONS.md#def-brchart-glue), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-brchart-u"></a>
**`BRCHART.U`** (line 53). Section 8.1: `U(σ, τ) = {(x, y) : q_τ(x) ∈ int(q_τ(σ)) and y ∈ star⁰(τ)}`.

```lean
def BRCHART.U : (A : CLCHART.TropAtlas) → Set A.X → Set A.X → Set (A.X × A.X) :=
fun (A : CLCHART.TropAtlas) (σ τ : Set A.X) ↦
  {p : A.X × A.X | BRCHART.qt A τ p.1 ∈ interior (BRCHART.qt A τ '' σ) ∧ p.2 ∈ BRCHART.star0 A τ}
```

Uses: [`BRCHART.glue`](VERIFY-DEFINITIONS.md#def-brchart-glue), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`BRCHART.qt`](VERIFY-DEFINITIONS.md#def-brchart-qt), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.star0`](VERIFY-DEFINITIONS.md#def-brchart-star0).

<a id="def-brchart-phs"></a>
**`BRCHART.phS`** (line 56). Formula (40): `φ_S(a)(x, y) = φ(a)(x) + i φ(a)(y)`.

```lean
def BRCHART.phS : (A : CLCHART.TropAtlas) → (a : A.V) → A.X × A.X → A.I a → ℂ :=
fun (A : CLCHART.TropAtlas) (a : A.V) (p : A.X × A.X) (i : A.I a) ↦ ↑(↑p.1 a i) + ↑(↑p.2 a i) * Complex.I
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-brchart-ismu"></a>
**`BRCHART.IsMu`** (line 59). Formula (19), Section 5.1: `μ` is the linear map `μ_σ(s₁, s₂) : ℝ^(I(s₁)) → ℝ^(I(s₂))` that extends `φ(s₁, s₂) : σ(s₁) → σ(s₂)`.

```lean
def BRCHART.IsMu : (A : CLCHART.TropAtlas) → Set A.X → (s₁ s₂ : A.V) → ((A.I s₁ → ℝ) →ₗ[ℝ] A.I s₂ → ℝ) → Prop :=
fun (A : CLCHART.TropAtlas) (σ : Set A.X) (s₁ s₂ : A.V) (μ : (A.I s₁ → ℝ) →ₗ[ℝ] A.I s₂ → ℝ) ↦
  ∀ w ∈ BRCHART.inCh A s₁ σ, μ w = A.φ s₁ s₂ w
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.inCh`](VERIFY-DEFINITIONS.md#def-brchart-inch).

<a id="def-brchart-muc"></a>
**`BRCHART.muC`** (line 62). Formula (22): the map on complex vectors that `μ` induces, `μ(u + iv) = μ(u) + i μ(v)`.

```lean
def BRCHART.muC : {I J : Type} → ((I → ℝ) →ₗ[ℝ] J → ℝ) → (I → ℂ) → J → ℂ :=
fun {I J : Type} (μ : (I → ℝ) →ₗ[ℝ] J → ℝ) (w : I → ℂ) (j : J) ↦
  ↑(μ (fun (i : I) ↦ (w i).re) j) + ↑(μ (fun (i : I) ↦ (w i).im) j) * Complex.I
```

<a id="def-brchart-isvarpi"></a>
**`BRCHART.IsVarpi`** (line 65). Lemma 8.3 and formula (41): `w` is the map `ϖ(σ, τ) : U(σ, τ) → ℂ^(I(s))` for `σ = σ^s`: (The values of `w` outside `U(σ, τ)` have no meaning.).

```lean
def BRCHART.IsVarpi : (A : CLCHART.TropAtlas) → (s : A.V) → Set A.X → (A.X × A.X → A.I s → ℂ) → Prop :=
fun (A : CLCHART.TropAtlas) (s : A.V) (τ : Set A.X) (w : A.X × A.X → A.I s → ℂ) ↦
  ContinuousOn w (BRCHART.U A (BRCHART.sig A s) τ) ∧
    ∀ (a : A.V),
      τ ⊆ BRCHART.sig A a →
        ∀ (μ : (A.I a → ℝ) →ₗ[ℝ] A.I s → ℝ),
          BRCHART.IsMu A (BRCHART.sig A s) a s μ →
            ∀ p ∈ BRCHART.U A (BRCHART.sig A s) τ, p.2 ∈ BRCHART.sig A a → w p = BRCHART.muC μ (BRCHART.phS A a p)
```

Uses: [`BRCHART.U`](VERIFY-DEFINITIONS.md#def-brchart-u), [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`BRCHART.phS`](VERIFY-DEFINITIONS.md#def-brchart-phs), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.muC`](VERIFY-DEFINITIONS.md#def-brchart-muc), [`BRCHART.IsMu`](VERIFY-DEFINITIONS.md#def-brchart-ismu).

<a id="def-brchart-ischart"></a>
**`BRCHART.IsChart`** (line 69). Section 8.3: `e` is a chart `ϖ(σ, τ)` on the subset `U(σ, τ)` of `𝒮`, for cones `τ ⊆ σ` in `Σ` with `σ = σ^s` maximal.

```lean
def BRCHART.IsChart : (A : CLCHART.TropAtlas) → {B : Type} → OpenPartialHomeomorph (↑A.S) (B → ℂ) → Prop :=
fun (A : CLCHART.TropAtlas) {B : Type} (e : OpenPartialHomeomorph (↑A.S) (B → ℂ)) ↦
  ∃ (s : A.V) (τ : Set A.X) (o : B ≃ A.I s) (w : A.X × A.X → A.I s → ℂ),
    τ ∈ BRCHART.Sig A ∧
      τ ⊆ BRCHART.sig A s ∧
        BRCHART.IsVarpi A s τ w ∧
          e.source = {p : ↑A.S | ↑p ∈ BRCHART.U A (BRCHART.sig A s) τ} ∧
            ∀ p ∈ e.source, ∀ (i : B), ↑e p i = w (↑p) (o i)
```

Uses: [`BRCHART.U`](VERIFY-DEFINITIONS.md#def-brchart-u), [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`BRCHART.IsVarpi`](VERIFY-DEFINITIONS.md#def-brchart-isvarpi), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`BRCHART.Sig`](VERIFY-DEFINITIONS.md#def-brchart-sig-2).

<a id="def-brchart-isatlas"></a>
**`BRCHART.IsAtlas`** (line 74). The structure of a space with charts on `𝒮` whose atlas is the set of the charts of the source, Section 8.3 (with all numberings of the coordinates).

```lean
def BRCHART.IsAtlas : (A : CLCHART.TropAtlas) → {B : Type} → ChartedSpace (B → ℂ) ↑A.S → Prop :=
fun (A : CLCHART.TropAtlas) {B : Type} (c : ChartedSpace (B → ℂ) ↑A.S) ↦
  ChartedSpace.atlas = {e : OpenPartialHomeomorph (↑A.S) (B → ℂ) | BRCHART.IsChart A e}
```

Uses: [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`BRCHART.IsChart`](VERIFY-DEFINITIONS.md#def-brchart-ischart).

## File `Library/Steps/Clbelt.lean`

<a id="def-clbelt-halfnum"></a>
**`CLBELT.HalfNum`** (line 51). the half turn of `p_k` through `D_j^±` is `p_k ± i d_jk p_j`.

```lean
def CLBELT.HalfNum : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) ↦
  (∀ (j : B), d j j = 0) ∧
    ∀ (s : ℝ),
      s = 1 ∨ s = -1 →
        ∀ (j k : B), CLHREAL.IsTurn cs χ s j (p k) fun (z : B → ℂ) ↦ p k z + ↑s * Complex.I * ↑(d j k) * p j z
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHREAL.IsTurn`](VERIFY-DEFINITIONS.md#def-clhreal-isturn).

## File `Library/Steps/Clbound.lean`

<a id="def-clbound-bv"></a>
**`CLBOUND.BV`** (line 47). `F` gives the boundary values of the solution `f` on `R`: `F` is continuous on the closure of `R` and equal to `f` on `R`.

```lean
def CLBOUND.BV : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Set (B → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (R : Set (B → ℂ)) (F : (B → ℂ) → ℂ) ↦
  (∀ z ∈ R, CLFOLDOPP.IsSol cs χ F z) ∧ ContinuousOn F (closure R)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

## File `Library/Steps/Clchart.lean`

<a id="def-clchart-mutm"></a>
**`CLCHART.mutM`** (line 14). 

```lean
def CLCHART.mutM : {I : Type} → [DecidableEq I] → Matrix I I ℝ → I → Matrix I I ℝ :=
fun {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k i j : I) ↦
  if i = k ∨ j = k then -v i j
  else
    if 0 ≤ v i k ∧ 0 ≤ v k j then v i j + v i k * v k j
    else if v i k ≤ 0 ∧ v k j ≤ 0 then v i j - v i k * v k j else v i j
```

<a id="def-clchart-mutt"></a>
**`CLCHART.mutT`** (line 20). Tropical mutation at `k` (Bridgeland-Ruddat, Section 3.3, the limit formula for `φ_{ℝ^t}(s₁, s₂)`).

```lean
def CLCHART.mutT : {I : Type} → [DecidableEq I] → Matrix I I ℝ → I → (I → ℝ) → I → ℝ :=
fun {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k : I) (w : I → ℝ) (j : I) ↦
  if j = k then -w k else if 0 ≤ v k j then w j + v k j * max 0 (w k) else w j + v k j * max 0 (-w k)
```

<a id="def-clchart-hhalf"></a>
**`CLCHART.Hhalf`** (line 26). The semi-closed upper half-plane `{0 ≤ arg z < π}` without 0 (Bridgeland-Ruddat, Section 8.1).

```lean
def CLCHART.Hhalf : Set ℂ :=
{z : ℂ | z ≠ 0 ∧ 0 ≤ z.arg ∧ z.arg < Real.pi}
```

<a id="def-clchart-tropatlas"></a>
**`CLCHART.TropAtlas`** (line 29). The tropical data of an exchange graph (Bridgeland-Ruddat, Definition 2.1 and Section 3.3): vertices `V`, the edges `I s` at the vertex `s`, exchange matrices `v`, end points `tgt`, edge bijections `ρ`, and the transition maps `φ s t = φ_{ℝ^t}(s, t)` with the cocycle rule; mutation rules on each edge; the graph is connected.

```lean
structure CLCHART.TropAtlas : Type 1
number of parameters: 0
fields:
  CLCHART.TropAtlas.V : Type
  CLCHART.TropAtlas.I : self.V → Type
  CLCHART.TropAtlas.dec : (s : self.V) → DecidableEq (self.I s)
  CLCHART.TropAtlas.v : (s : self.V) → Matrix (self.I s) (self.I s) ℝ
  CLCHART.TropAtlas.tgt : (s : self.V) → self.I s → self.V
  CLCHART.TropAtlas.ρ : (s : self.V) → (i : self.I s) → self.I s ≃ self.I (self.tgt s i)
  CLCHART.TropAtlas.φ : (s t : self.V) → (self.I s → ℝ) → self.I t → ℝ
  CLCHART.TropAtlas.φ_self : ∀ (s : self.V) (w : self.I s → ℝ), self.φ s s w = w
  CLCHART.TropAtlas.φ_comp : ∀ (s t u : self.V) (w : self.I s → ℝ), self.φ t u (self.φ s t w) = self.φ s u w
  CLCHART.TropAtlas.mut_v : ∀ (s : self.V) (i j k : self.I s),
      self.v (self.tgt s i) ((self.ρ s i) j) ((self.ρ s i) k) = CLCHART.mutM (self.v s) i j k
  CLCHART.TropAtlas.mut_φ : ∀ (s : self.V) (i : self.I s) (w : self.I s → ℝ) (j : self.I s),
      self.φ s (self.tgt s i) w ((self.ρ s i) j) = CLCHART.mutT (self.v s) i w j
  CLCHART.TropAtlas.conn : ∀ (s t : self.V),
      Relation.ReflTransGen (fun (a b : self.V) ↦ ∃ (i : self.I a), self.tgt a i = b) s t
constructor:
  CLCHART.TropAtlas.mk (V : Type) (I : V → Type) (dec : (s : V) → DecidableEq (I s))
    (v : (s : V) → Matrix (I s) (I s) ℝ) (tgt : (s : V) → I s → V) (ρ : (s : V) → (i : I s) → I s ≃ I (tgt s i))
    (φ : (s t : V) → (I s → ℝ) → I t → ℝ) (φ_self : ∀ (s : V) (w : I s → ℝ), φ s s w = w)
    (φ_comp : ∀ (s t u : V) (w : I s → ℝ), φ t u (φ s t w) = φ s u w)
    (mut_v : ∀ (s : V) (i j k : I s), v (tgt s i) ((ρ s i) j) ((ρ s i) k) = CLCHART.mutM (v s) i j k)
    (mut_φ : ∀ (s : V) (i : I s) (w : I s → ℝ) (j : I s), φ s (tgt s i) w ((ρ s i) j) = CLCHART.mutT (v s) i w j)
    (conn : ∀ (s t : V), Relation.ReflTransGen (fun (a b : V) ↦ ∃ (i : I a), tgt a i = b) s t) : CLCHART.TropAtlas
```

Uses: [`CLCHART.mutM`](VERIFY-DEFINITIONS.md#def-clchart-mutm), [`CLCHART.mutT`](VERIFY-DEFINITIONS.md#def-clchart-mutt).

<a id="def-clchart-tropatlas-x"></a>
**`CLCHART.TropAtlas.X`** (line 45). The tropical cluster space: the copies of `ℝ^{I(s)}` glued by the transition maps; a point is the family of its coordinates in all charts.

```lean
def CLCHART.TropAtlas.X : CLCHART.TropAtlas → Type :=
fun (A : CLCHART.TropAtlas) ↦ { w : (s : A.V) → A.I s → ℝ // ∀ (s t : A.V), w t = A.φ s t (w s) }
```

Uses: [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-clchart-tropatlas-s"></a>
**`CLCHART.TropAtlas.S`** (line 48). The cluster stability space (Bridgeland-Ruddat, Definition 8.1): the points `(x, y)` of `X × X` such that at some vertex `a` all coordinates of `φ(a)(x) + i φ(a)(y)` lie in the semi-closed half-plane.

```lean
def CLCHART.TropAtlas.S : (A : CLCHART.TropAtlas) → Set (A.X × A.X) :=
fun (A : CLCHART.TropAtlas) ↦
  {p : A.X × A.X | ∃ (a : A.V), ∀ (i : A.I a), ↑(↑p.1 a i) + ↑(↑p.2 a i) * Complex.I ∈ CLCHART.Hhalf}
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.Hhalf`](VERIFY-DEFINITIONS.md#def-clchart-hhalf), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-clchart-v0"></a>
**`CLCHART.v0`** (line 65). The bipartite matrix of the colouring: `2 cos(π/m_ij)` from white (`false`) to black (`true`), the negative from black to white.

```lean
def CLCHART.v0 : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Matrix B B ℝ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i j : B) ↦
  if χ.colour i = false ∧ χ.colour j = true then 2 * Real.cos (Real.pi / ↑(M.M i j))
  else if χ.colour i = true ∧ χ.colour j = false then -(2 * Real.cos (Real.pi / ↑(M.M i j))) else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clchart-vc"></a>
**`CLCHART.VC`** (line 71). `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.

```lean
def CLCHART.VC : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (x : CoxeterSystem M W) ↦ (B → ℝ) × (B → ℝ)
```

<a id="def-clchart-insttopologicalspacevc"></a>
**`CLCHART.instTopologicalSpaceVC`** (line 75). 

```lean
@[instance_reducible] def CLCHART.instTopologicalSpaceVC : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → TopologicalSpace (CLCHART.VC cs) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦ CLCHART.instTopologicalSpaceVC._aux_1 cs
```

Uses: [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-clchart-instaddcommgroupvc"></a>
**`CLCHART.instAddCommGroupVC`** (line 76). 

```lean
@[instance_reducible] def CLCHART.instAddCommGroupVC : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → AddCommGroup (CLCHART.VC cs) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  { zero := CLCHART.instAddCommGroupVC._aux_1 cs, add := CLCHART.instAddCommGroupVC._aux_3 cs, add_assoc := ⋯,
    zero_add := ⋯, add_zero := ⋯, nsmul := CLCHART.instAddCommGroupVC._aux_8 cs, nsmul_zero := ⋯, nsmul_succ := ⋯,
    neg := CLCHART.instAddCommGroupVC._aux_12 cs, sub := CLCHART.instAddCommGroupVC._aux_14 cs,
    zsmul := CLCHART.instAddCommGroupVC._aux_16 cs, sub_eq_add_neg := ⋯, zsmul_zero' := ⋯, zsmul_succ' := ⋯,
    zsmul_neg' := ⋯, neg_add_cancel := ⋯, add_comm := ⋯ }
```

Uses: [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-clchart-instmodulerealvc"></a>
**`CLCHART.instModuleRealVC`** (line 77). 

```lean
@[instance_reducible] def CLCHART.instModuleRealVC : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → _root_.Module ℝ (CLCHART.VC cs) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  { smul := CLCHART.instModuleRealVC._aux_1 cs, mul_smul := ⋯, one_smul := ⋯, smul_zero := ⋯, smul_add := ⋯,
    add_smul := ⋯, zero_smul := ⋯ }
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-clchart-tovc"></a>
**`CLCHART.toVC`** (line 79). the pair of coordinate vectors of a pair of vectors.

```lean
def CLCHART.toVC : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).prodCongr (Finsupp.linearEquivFunOnFinite ℝ ℝ B)
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc).

<a id="def-clchart-instmulactionvc"></a>
**`CLCHART.instMulActionVC`** (line 83). `W` acts on `V_ℂ` by the reflection representation on both parts.

```lean
@[instance_reducible] def CLCHART.instMulActionVC : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → MulAction W (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  { smul := fun (g : W) (e : CLCHART.VC cs) ↦ (CLCHART.toVC cs) ((CLSTAB.act cs g) ((CLCHART.toVC cs).symm e)),
    mul_smul := ⋯, one_smul := ⋯ }
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLSTAB.act`](VERIFY-DEFINITIONS.md#def-clstab-act), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc).

<a id="def-clchart-reg"></a>
**`CLCHART.Reg`** (line 94). The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.

```lean
def CLCHART.Reg : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  {e : CLCHART.VC cs | ∀ (t : W), cs.IsReflection t → t • e ≠ e}
```

Uses: [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc).

<a id="def-clchart-instmulactionelemvcreg"></a>
**`CLCHART.instMulActionElemVCReg`** (line 100). 

```lean
@[instance_reducible] def CLCHART.instMulActionElemVCReg : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [inst_3 : Finite W] → (cs : CoxeterSystem M W) → MulAction W ↑(CLCHART.Reg cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  { smul := fun (g : W) (e : ↑(CLCHART.Reg cs)) ↦ ⟨g • ↑e, ⋯⟩, mul_smul := ⋯, one_smul := ⋯ }
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc).

<a id="def-clchart-o"></a>
**`CLCHART.O`** (line 248). the first cluster: the negative simple roots.

```lean
def CLCHART.O : {B : Type} → B → B →₀ ℝ :=
fun {B : Type} (i : B) ↦ -F16.simpleRoot i
```

Uses: [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Clfoldopp.lean`

<a id="def-clfoldopp-pr"></a>
**`CLFOLDOPP.pr`** (line 25). The linear form `z ↦ (u, z)` on `V_ℂ` for a real vector `u`; `z` has its coordinates in the basis of the simple roots, and `( , )` is the complex bilinear extension of the reflection form (the roots have length 1).

```lean
def CLFOLDOPP.pr : {B : Type} → [Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → (B → ℂ) →L[ℂ] ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) ↦
  ∑ i : B, ↑(((F16.CoxeterMatrix.geometricForm M) u) (F16.simpleRoot i)) • ContinuousLinearMap.proj i
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-clfoldopp-cv"></a>
**`CLFOLDOPP.cv`** (line 29). A real vector as a point of `V_ℂ`.

```lean
def CLFOLDOPP.cv : {B : Type} → (B →₀ ℝ) → B → ℂ :=
fun {B : Type} (u : B →₀ ℝ) (i : B) ↦ ↑(u i)
```

<a id="def-clfoldopp-vc"></a>
**`CLFOLDOPP.vc`** (line 32). A point of `V_ℂ`, given as a pair (real part, imaginary part), as a complex coordinate vector.

```lean
def CLFOLDOPP.vc : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → CLCHART.VC cs → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (e : CLCHART.VC cs) ↦ CLHALF.cx e.1 e.2
```

Uses: [`CLHALF.cx`](VERIFY-DEFINITIONS.md#def-clhalf-cx), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-clfoldopp-issol"></a>
**`CLFOLDOPP.IsSol`** (line 35). `f ∈ Sol(W)` near `z₀`: `f` is holomorphic near `z₀`, and near `z₀` `d_ξ d_η f = ∑_u ((u, ξ) (u, η) / (u, z)) d_u f` (sum over the positive roots `u`, of length 1) and `d_z f = ((h + 2) / 2) f`.

```lean
def CLFOLDOPP.IsSol : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B → ℂ) → ℂ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) ↦
  AnalyticAt ℂ f z₀ ∧
    ∀ᶠ (z : B → ℂ) in nhds z₀,
      (∀ (ξ η : B → ℂ),
          (fderiv ℂ (fun (w : B → ℂ) ↦ (fderiv ℂ f w) η) z) ξ =
            ∑ u : VIII10A.Lbl cs,
              if F16.IsNonneg ↑u then
                (CLFOLDOPP.pr M ↑u) ξ * (CLFOLDOPP.pr M ↑u) η / (CLFOLDOPP.pr M ↑u) z * (fderiv ℂ f z) (CLFOLDOPP.cv ↑u)
              else 0) ∧
        (fderiv ℂ f z) z = (↑χ.order + 2) / 2 * f z
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-clfoldopp-orb"></a>
**`CLFOLDOPP.Orb`** (line 42). The orbit space `V_ℂ^reg / W`.

```lean
@[reducible] def CLFOLDOPP.Orb : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  MulAction.orbitRel.Quotient W ↑(CLCHART.Reg cs)
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-clfoldopp-oc"></a>
**`CLFOLDOPP.oc`** (line 45). The orbit of a regular point.

```lean
def CLFOLDOPP.oc : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [inst_3 : Finite W] → (cs : CoxeterSystem M W) → ↑(CLCHART.Reg cs) → CLFOLDOPP.Orb cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (e : ↑(CLCHART.Reg cs)) ↦
  Quotient.mk'' e
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-clfoldopp-isper"></a>
**`CLFOLDOPP.IsPer`** (line 48). The homeomorphism `Φ : V_ℂ^reg / W → S` is a period map: near each regular point `e`, for each flat chart `w_α` at `Φ[e]`, the map `w_α ∘ Φ` is a map `G` of `z` that is holomorphic with an invertible derivative, and the elements of `Sol(W)` near `e` are exactly the linear combinations of the coordinates of `G`.

```lean
def CLFOLDOPP.IsPer : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → (χ : F16.Bicolouring cs) → CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (Φ : CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ)) ↦
  ∀ (e : ↑(CLCHART.Reg cs)) (α : CLHALF.Idx χ),
    ↑(Φ (CLFOLDOPP.oc cs e)) ∈ CLHALF.Ut χ α →
      ∃ (G : (B → ℂ) → B → ℂ),
        (∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e, CLHALF.wm χ α ↑(Φ (CLFOLDOPP.oc cs e')) = G (CLFOLDOPP.vc cs ↑e')) ∧
          (∀ (i : B), CLFOLDOPP.IsSol cs χ (fun (z : B → ℂ) ↦ G z i) (CLFOLDOPP.vc cs ↑e)) ∧
            (fderiv ℂ G (CLFOLDOPP.vc cs ↑e)).IsInvertible ∧
              ∀ (f : (B → ℂ) → ℂ),
                CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑e) →
                  ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e), f z = ∑ i : B, c i * G z i
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-clfoldopp-holform"></a>
**`CLFOLDOPP.HolForm`** (line 55). `(I)_W`: some biholomorphic map `Φ : V_ℂ^reg / W → S` has the functions of `Sol(W)` as the pullbacks of the flat functions.

```lean
def CLFOLDOPP.HolForm : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∃ (Φ : CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ)), CLFOLDOPP.IsPer cs χ Φ
```

Uses: [`CLFOLDOPP.IsPer`](VERIFY-DEFINITIONS.md#def-clfoldopp-isper), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-clfoldopp-vch"></a>
**`CLFOLDOPP.vcH`** (line 775). the coordinates as a homeomorphism.

```lean
def CLFOLDOPP.vcH : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → CLCHART.VC cs ≃ₜ (B → ℂ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦ CLHALF.cxH
```

Uses: [`CLHALF.cxH`](VERIFY-DEFINITIONS.md#def-clhalf-cxh), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc).

## File `Library/Steps/Clhalf.lean`

<a id="def-clhalf-q"></a>
**`CLHALF.q`** (line 37). The chart `q_c` of the cluster with the list `c`:

```lean
def CLHALF.q : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (VIII10A.Lbl cs → ℝ) → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (c : B → B →₀ ℝ) (φ : VIII10A.Lbl cs → ℝ) ↦
  VIII10A.qC (VIII10A.GG cs χ c) φ
```

Uses: [`VIII10A.GG`](VERIFY-DEFINITIONS.md#def-viii10a-gg), [`VIII10A.qC`](VERIFY-DEFINITIONS.md#def-viii10a-qc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-clhalf-cs"></a>
**`CLHALF.CS`** (line 40). The cluster stability space `S` in the space `X × X`: some cluster has all its coordinates `q_c(x)_i + i q_c(y)_i` in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`.

```lean
def CLHALF.CS : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → Set (↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  {z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ) |
    ∃ (c : B → B →₀ ℝ),
      FANCHAR.Lists χ c ∧ ∀ (i : B), ↑(CLHALF.q χ c (↑z.1) i) + ↑(CLHALF.q χ c (↑z.2) i) * Complex.I ∈ CLCHART.Hhalf}
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`CLCHART.Hhalf`](VERIFY-DEFINITIONS.md#def-clchart-hhalf), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-clhalf-lab"></a>
**`CLHALF.lab`** (line 47). The label number `i` of the cluster with the list `c`.

```lean
def CLHALF.lab : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {χ : F16.Bicolouring cs} → {c : B → B →₀ ℝ} → FANCHAR.Lists χ c → B → VIII10A.Lbl cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) (i : B) ↦
  ⟨c i, ⋯⟩
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-clhalf-idx"></a>
**`CLHALF.Idx`** (line 50). The names of the charts: a cluster `C` with a list `c`, and a set `β` of positions (the subset `{c i : i ∈ β}` of `C`).

```lean
@[reducible] def CLHALF.Idx : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  { c : B → B →₀ ℝ // FANCHAR.Lists χ c } × Finset B
```

Uses: [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clhalf-ut"></a>
**`CLHALF.Ut`** (line 53). The open set `U(C, B)`: `B ⊆ supp y`, and `q_C(x)_a > 0` for all `a ∈ C - B`.

```lean
def CLHALF.Ut : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) → CLHALF.Idx χ → Set (↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (α : CLHALF.Idx χ) ↦
  {z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ) |
    (∀ i ∈ α.2, 0 < ↑z.2 (CLHALF.lab ⋯ i)) ∧ ∀ i ∉ α.2, 0 < CLHALF.q χ (↑α.1) (↑z.1) i}
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-clhalf-cx"></a>
**`CLHALF.cx`** (line 57). The vector `u + i v`.

```lean
def CLHALF.cx : {B : Type} → (B → ℝ) → (B → ℝ) → B → ℂ :=
fun {B : Type} (u v : B → ℝ) (i : B) ↦ ↑(u i) + ↑(v i) * Complex.I
```

<a id="def-clhalf-wm"></a>
**`CLHALF.wm`** (line 60). The chart `w_C(x, y) = q_C(x) + i q̄_C(y)`; `q̄_C` is the chart of `C` for the opposite colouring.

```lean
def CLHALF.wm : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) → CLHALF.Idx χ → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (α : CLHALF.Idx χ) (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) ↦
  CLHALF.cx (CLHALF.q χ ↑α.1 ↑z.1) (CLHALF.q (QGFan.op χ) ↑α.1 ↑z.2)
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`QGFan.op`](VERIFY-DEFINITIONS.md#def-qgfan-op), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHALF.cx`](VERIFY-DEFINITIONS.md#def-clhalf-cx), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx).

<a id="def-clhalf-gm"></a>
**`CLHALF.Gm`** (line 63). The matrix `G(A, C)`: column `j` is the vector of the coordinates of the label `c j` at the cluster `A`.

```lean
def CLHALF.Gm : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (a c : B → B →₀ ℝ) ↦
  Matrix.of fun (i j : B) ↦ CLSTAB.col cs χ a (c j) i
```

Uses: [`CLSTAB.col`](VERIFY-DEFINITIONS.md#def-clstab-col), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clhalf-cxh"></a>
**`CLHALF.cxH`** (line 1350). `(u, v) ↦ u + i v`.

```lean
def CLHALF.cxH : {B : Type} → (B → ℝ) × (B → ℝ) ≃ₜ (B → ℂ) :=
fun {B : Type} ↦
  { toFun := fun (p : (B → ℝ) × (B → ℝ)) ↦ CLHALF.cx p.1 p.2,
    invFun := fun (w : B → ℂ) ↦ (fun (i : B) ↦ (w i).re, fun (i : B) ↦ (w i).im), left_inv := ⋯, right_inv := ⋯,
    continuous_toFun := ⋯, continuous_invFun := ⋯ }
```

Uses: [`CLHALF.cx`](VERIFY-DEFINITIONS.md#def-clhalf-cx).

## File `Library/Steps/Clhreal.lean`

<a id="def-clhreal-dj"></a>
**`CLHREAL.Dj`** (line 22). The convex set `D_j^±` (`s = 1` or `s = -1`): `Re (b, z) > 0` for each positive root `b` that is not `α_j`, and `s Im (α_j, z) > 0`.

```lean
def CLHREAL.Dj : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → ℝ → B → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (s : ℝ) (j : B) ↦
  {z : B → ℂ |
    (∀ (u : VIII10A.Lbl cs), F16.IsNonneg ↑u → ↑u ≠ F16.simpleRoot j → 0 < ((CLFOLDOPP.pr M ↑u) z).re) ∧
      0 < s * ((CLFOLDOPP.pr M (F16.simpleRoot j)) z).im}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-clhreal-wa"></a>
**`CLHREAL.wa`** (line 26). The action of `g ∈ W` on `V_ℂ`, in the complex coordinates.

```lean
def CLHREAL.wa : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → W → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (g : W)
    (z : B → ℂ) ↦
  CLFOLDOPP.vc cs (g • (CLFOLDOPP.vcH cs).symm z)
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLFOLDOPP.vcH`](VERIFY-DEFINITIONS.md#def-clfoldopp-vch), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc).

<a id="def-clhreal-isturn"></a>
**`CLHREAL.IsTurn`** (line 29). `g` is the half turn of `f` through `D_j^±`: the function `f` on the tube `C + iV` has the continuation `F` through `D_j^±` to the tube `s_j(C + iV)`, and `g(z) = F(s_j z)`.

```lean
def CLHREAL.IsTurn : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℝ → B → ((B → ℂ) → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (s : ℝ) (j : B) (f g : (B → ℂ) → ℂ) ↦
  ∃ (F : (B → ℂ) → ℂ),
    (∀ z ∈ CLHREAL.Dj cs s j, CLFOLDOPP.IsSol cs χ F z) ∧
      (∀ z ∈ OBEDGE.tube M, z ∈ CLHREAL.Dj cs s j → F z = f z) ∧
        ∀ z ∈ OBEDGE.tube M, CLHREAL.wa cs (cs.simple j) z ∈ CLHREAL.Dj cs s j → g z = F (CLHREAL.wa cs (cs.simple j) z)
```

Uses: [`CLHREAL.wa`](VERIFY-DEFINITIONS.md#def-clhreal-wa), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHREAL.Dj`](VERIFY-DEFINITIONS.md#def-clhreal-dj), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-clhreal-qq"></a>
**`CLHREAL.qq`** (line 33). `q_j = p_j` for the black nodes (colour `true`) and `q_j = i p_j` for the white nodes (colour `false`).

```lean
def CLHREAL.qq : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → B → (B → ℂ) → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ)
    (j : B) (z : B → ℂ) ↦
  (if χ.colour j = true then 1 else Complex.I) * p j z
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clhreal-wc"></a>
**`CLHREAL.wC`** (line 1142). the action of `g` on `V_ℂ` as a linear map.

```lean
def CLHREAL.wC : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B → ℂ) →L[ℂ] B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) ↦
  ∑ k : B,
    (ContinuousLinearMap.proj k).smulRight
      (CLFOLDOPP.cv (((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.simpleRoot k)))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-clhreal-rc"></a>
**`CLHREAL.rc`** (line 2391). the real combination of the `q_i`.

```lean
def CLHREAL.rc : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℝ) → (B → ℂ) → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : B → (B → ℂ) → ℂ) (c : B → ℝ) (z : B → ℂ) ↦
  ∑ i : B, ↑(c i) * CLHREAL.qq χ p i z
```

Uses: [`CLHREAL.qq`](VERIFY-DEFINITIONS.md#def-clhreal-qq), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clhreal-rf"></a>
**`CLHREAL.RF`** (line 2651). the real form at the regular point `e`: the solutions `f` near `e` that are, on the part near `e` of one tube `g⁻¹(C + iV)` that comes near `e`, a real combination of the `q_i ∘ g`.

```lean
def CLHREAL.RF : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (e : ↑(CLCHART.Reg cs)) ↦
  {f : (B → ℂ) → ℂ |
    CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑e) ∧
      ∃ (g : W),
        (∃ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e), (CLHREAL.wC cs g) z ∈ OBEDGE.tube M) ∧
          ∃ (c : B → ℝ),
            ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e),
              (CLHREAL.wC cs g) z ∈ OBEDGE.tube M → f z = CLHREAL.rc χ p c ((CLHREAL.wC cs g) z)}
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHREAL.rc`](VERIFY-DEFINITIONS.md#def-clhreal-rc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

## File `Library/Steps/Cljump.lean`

<a id="def-cljump-istrans"></a>
**`CLJUMP.IsTrans`** (line 20). `r` is the transition element `r_0(C, D)` of the clusters `C`, `D` with the lists `a`, `b` (cut at the time 0): for each lift of a label of `D` with its time `T` in `[0, h+1]`, and for the expansion `d_b = ∑ g_i d_i` of its root in the lifts of the labels of `C` with times in `[T-h, T+1]`, `r` sends its weight to `∑ g_i l_i` over the lifts with a time `≥ 0` plus `∑ g_i γ l_i` over the lifts with a time `< 0`.

```lean
def CLJUMP.IsTrans : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → W → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a b : B → B →₀ ℝ) (r : W) ↦
  ∀ (j : B) (m' : ℤ) (m : B → ℤ) (g : B → ℝ),
    0 ≤ FANCHAR.time χ (b j) m' →
      FANCHAR.time χ (b j) m' ≤ ↑χ.order + 1 →
        (∀ (i : B),
            FANCHAR.time χ (b j) m' - ↑χ.order ≤ FANCHAR.time χ (a i) (m i) ∧
              FANCHAR.time χ (a i) (m i) ≤ FANCHAR.time χ (b j) m' + 1) →
          FANCHAR.lft χ m' (b j) = ∑ i : B, g i • FANCHAR.lft χ (m i) (a i) →
            ((F16.CoxeterSystem.geometricRepresentation cs) r) (FANCHAR.lft χ m' (F16.xv χ (b j))) =
              ∑ i : B,
                g i •
                  if 0 ≤ FANCHAR.time χ (a i) (m i) then FANCHAR.lft χ (m i) (F16.xv χ (a i))
                  else
                    ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true * χ.prod false))
                      (FANCHAR.lft χ (m i) (F16.xv χ (a i)))
```

Uses: [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-cljump-isflipat"></a>
**`CLJUMP.IsFlipAt`** (line 42). `b` is obtained from `a` by a flip at the index `k`: two lists of clusters that differ exactly at `k`.

```lean
def CLJUMP.IsFlipAt : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → B → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ) (k : B) ↦
  FANCHAR.Lists χ a ∧ FANCHAR.Lists χ a' ∧ (∀ (i : B), i ≠ k → a' i = a i) ∧ a' k ≠ a k
```

Uses: [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Clmaxi.lean`

<a id="def-clmaxi-isframe"></a>
**`CLMAXI.IsFrame`** (line 18). A frame at the regular point `e`: `n` solutions `g = (g_i)` of the system `Sol(W)` near `e` whose gradients at `e` are independent.

```lean
def CLMAXI.IsFrame : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B → ℂ) → B → ℂ) → ↑(CLCHART.Reg cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (g : (B → ℂ) → B → ℂ) (e : ↑(CLCHART.Reg cs)) ↦
  (∀ (i : B), CLFOLDOPP.IsSol cs χ (fun (z : B → ℂ) ↦ g z i) (CLFOLDOPP.vc cs ↑e)) ∧
    (fderiv ℂ g (CLFOLDOPP.vc cs ↑e)).IsInvertible
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

<a id="def-clmaxi-isrealform"></a>
**`CLMAXI.IsRealForm`** (line 30). A real form `R` of the solutions: `R e` is a set of functions near the regular point `e`.

```lean
def CLMAXI.IsRealForm : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) ↦
  (∀ (e : ↑(CLCHART.Reg cs)),
      ∃ (q : (B → ℂ) → B → ℂ),
        CLMAXI.IsFrame cs χ q e ∧
          ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e,
            ∀ (f : (B → ℂ) → ℂ),
              f ∈ R e' ↔ ∃ (c : B → ℝ), ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e'), f z = ∑ i : B, ↑(c i) * q z i) ∧
    ∀ (w : W) (e : ↑(CLCHART.Reg cs)) (f f' : (B → ℂ) → ℂ),
      f ∈ R (w • e) →
        (∀ᶠ (e' : CLCHART.VC cs) in nhds ↑e, f' (CLFOLDOPP.vc cs e') = f (CLFOLDOPP.vc cs (w • e'))) → f' ∈ R e
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-clmaxi-rv"></a>
**`CLMAXI.rv`** (line 475). the coordinates of a regular point.

```lean
def CLMAXI.rv : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [inst_3 : Finite W] → (cs : CoxeterSystem M W) → ↑(CLCHART.Reg cs) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (e : ↑(CLCHART.Reg cs)) ↦
  CLFOLDOPP.vc cs ↑e
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

## File `Library/Steps/Clmfd.lean`

<a id="def-clmfd-instchartedspaceforallcomplexelemvcreg"></a>
**`CLMFD.instChartedSpaceForallComplexElemVCReg`** (line 125). the complex structure of `V_ℂ^reg`: one chart, the coordinates `vc` of a vector of `V_ℂ` in the basis of the simple roots.

```lean
@[instance_reducible] def CLMFD.instChartedSpaceForallComplexElemVCReg : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [inst_3 : Finite W] → (cs : CoxeterSystem M W) → ChartedSpace (B → ℂ) ↑(CLCHART.Reg cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ⋯.singletonChartedSpace
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLMAXI.rv`](VERIFY-DEFINITIONS.md#def-clmaxi-rv).

<a id="def-clmfd-sch"></a>
**`CLMFD.sCh`** (line 133). the flat chart `(U_α, w_α)` of `S`.

```lean
def CLMFD.sCh : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                F16.IsIrreducible M → CLHALF.Idx χ → OpenPartialHomeomorph (↑(CLHALF.CS χ)) (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (hM : F16.IsIrreducible M) (α : CLHALF.Idx χ) ↦
  (Topology.IsOpenEmbedding.toOpenPartialHomeomorph (fun (s : ↑(CLHALF.CS χ)) ↦ CLHALF.wm χ α ↑s) ⋯).restrOpen
    {s : ↑(CLHALF.CS χ) | ↑s ∈ CLHALF.Ut χ α} ⋯
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx).

<a id="def-clmfd-scharted"></a>
**`CLMFD.sCharted`** (line 138). the complex structure of `S`: the atlas is the set of the flat charts `(U_α, w_α)`.

```lean
@[reducible] def CLMFD.sCharted : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) → F16.IsIrreducible M → ChartedSpace (B → ℂ) ↑(CLHALF.CS χ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (hM : F16.IsIrreducible M) ↦
  { atlas := Set.range (CLMFD.sCh χ hM), chartAt := fun (s : ↑(CLHALF.CS χ)) ↦ CLMFD.sCh χ hM ⋯.choose,
    mem_chart_source := ⋯, chart_mem_atlas := ⋯ }
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLMFD.sCh`](VERIFY-DEFINITIONS.md#def-clmfd-sch), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx).

<a id="def-clmfd-solcoord"></a>
**`CLMFD.SolCoord`** (line 147). the chart coordinates of the map `Ψ : V_ℂ^reg / W → S` are period functions: near each regular point `e`, for each flat chart `w_α` at `Ψ[e]`, each coordinate of `w_α(Ψ[z])` is an element of `Sol(W)` near `e`.

```lean
def CLMFD.SolCoord : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → (χ : F16.Bicolouring cs) → (CLFOLDOPP.Orb cs → ↑(CLHALF.CS χ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (Ψ : CLFOLDOPP.Orb cs → ↑(CLHALF.CS χ)) ↦
  ∀ (e : ↑(CLCHART.Reg cs)) (α : CLHALF.Idx χ),
    ↑(Ψ (CLFOLDOPP.oc cs e)) ∈ CLHALF.Ut χ α →
      ∀ (i : B),
        ∃ (f : (B → ℂ) → ℂ),
          CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑e) ∧
            ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e, CLHALF.wm χ α (↑(Ψ (CLFOLDOPP.oc cs e'))) i = f (CLFOLDOPP.vc cs ↑e')
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

## File `Library/Steps/Clorth.lean`

<a id="def-clorth-isedgebasis"></a>
**`CLORTH.IsEdgeBasis`** (line 22). solutions `p_j` on the tube `C + iV`, continuous on its closure, with `p_j(ω_i) = δ_ij`.

```lean
def CLORTH.IsEdgeBasis : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) ↦
  (∀ (j : B), CLBOUND.BV cs χ (OBEDGE.tube M) (p j)) ∧ ∀ (i j : B), p j (CLFOLDOPP.cv (ω i)) = if i = j then 1 else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLBOUND.BV`](VERIFY-DEFINITIONS.md#def-clbound-bv), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

## File `Library/Steps/Clsheet.lean`

<a id="def-clsheet-isch"></a>
**`CLSHEET.IsCh`** (line 17). The real vector `x` is in the open fundamental chamber: `(a_i, x) > 0` for each simple root `a_i`.

```lean
def CLSHEET.IsCh : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (x : B →₀ ℝ) ↦
  ∀ (i : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) x
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-clsheet-ro"></a>
**`CLSHEET.ro`** (line 59). the real part of the root form `u`.

```lean
def CLSHEET.ro : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → (B →₀ ℝ) → CLCHART.VC cs →ₗ[ℝ] ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (u : B →₀ ℝ) ↦
  (F16.CoxeterMatrix.geometricForm M) u ∘ₗ LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ) ∘ₗ ↑(CLCHART.toVC cs).symm
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc).

<a id="def-clsheet-io"></a>
**`CLSHEET.io`** (line 61). the imaginary part of the root form `u`.

```lean
def CLSHEET.io : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → (B →₀ ℝ) → CLCHART.VC cs →ₗ[ℝ] ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (u : B →₀ ℝ) ↦
  (F16.CoxeterMatrix.geometricForm M) u ∘ₗ LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ) ∘ₗ ↑(CLCHART.toVC cs).symm
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc).

## File `Library/Steps/Clsol.lean`

<a id="def-clsol-nomirror"></a>
**`CLSOL.NoMirror`** (line 21). `U` has no mirror points: no form of a positive root vanishes at a point of `U`.

```lean
def CLSOL.NoMirror : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (U : Set (B → ℂ)) ↦
  ∀ z ∈ U, ∀ (u : VIII10A.Lbl cs), F16.IsNonneg ↑u → (CLFOLDOPP.pr M ↑u) z ≠ 0
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg).

<a id="def-clsol-solset"></a>
**`CLSOL.SolSet`** (line 24). 

```lean
def CLSOL.SolSet : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Set (B → ℂ) → Set ((B → ℂ) → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (U : Set (B → ℂ)) ↦
  {f : (B → ℂ) → ℂ | (∀ z ∈ U, CLFOLDOPP.IsSol cs χ f z) ∧ ∀ z ∉ U, f z = 0}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

## File `Library/Steps/Clspace.lean`

<a id="def-clchart-insttopologicalspacex"></a>
**`CLCHART.instTopologicalSpaceX`** (line 12). the topology of the tropical cluster space: a point is the family of its coordinates in all charts, with the topology of the product.

```lean
@[instance_reducible] def CLCHART.instTopologicalSpaceX : (A : CLCHART.TropAtlas) → TopologicalSpace A.X :=
fun (A : CLCHART.TropAtlas) ↦
  { IsOpen := CLCHART.instTopologicalSpaceX._aux_1 A, isOpen_univ := ⋯, isOpen_inter := ⋯, isOpen_sUnion := ⋯ }
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

## File `Library/Steps/Clstab.lean`

<a id="def-clstab-act"></a>
**`CLSTAB.act`** (line 18). the diagonal action of the group on the pairs of vectors.

```lean
def CLSTAB.act : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) g).prodMap ((F16.CoxeterSystem.geometricRepresentation cs) g)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-clstab-pt"></a>
**`CLSTAB.pt`** (line 22). the point with the coefficients `y` on the first cluster and `x` on the second cluster of the chamber `(a, b, r)`.

```lean
def CLSTAB.pt : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        (cs : CoxeterSystem M W) →
          (χ : F16.Bicolouring cs) →
            ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
              (B → B →₀ ℝ) → (B → B →₀ ℝ) → W → (B → ℝ) → (B → ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ) ↦
  ∑ i : B, y i • F74.xiRay χ k { half := false, vtx := { root := a i, pt := F16.xv χ (a i) } } +
    ∑ j : B,
      x j •
        F74.xiRay χ k
          { half := true,
            vtx := { root := b j, pt := ((F16.CoxeterSystem.geometricRepresentation cs) r) (F16.xv χ (b j)) } }
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-clstab-col"></a>
**`CLSTAB.col`** (line 330). the expansion of the label `y` in the window lifts of the list `a`.

```lean
def CLSTAB.col : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B →₀ ℝ) → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (y : B →₀ ℝ) ↦
  if h : ∃ (g : B → ℝ), y = ∑ i : B, g i • F79.winLift χ (HXT41.levIdx χ y + 1) (a i) then h.choose else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F79.winLift`](VERIFY-DEFINITIONS.md#def-f79-winlift).

## File `Library/Steps/Edge.lean`

<a id="def-obedge-prr"></a>
**`OBEDGE.prR`** (line 22). The linear form `x ↦ (u, x)` on the real space `V`; `x` has its coordinates in the basis of the simple roots, and `( , )` is the reflection form (the roots have length 1).

```lean
def OBEDGE.prR : {B : Type} → [Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → (B → ℝ) →L[ℝ] ℝ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) ↦
  ∑ i : B, ((F16.CoxeterMatrix.geometricForm M) u) (F16.simpleRoot i) • ContinuousLinearMap.proj i
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-obedge-och"></a>
**`OBEDGE.oCh`** (line 26). The open chamber `C`: `(α_j, x) > 0` for each simple root `α_j`.

```lean
def OBEDGE.oCh : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B → ℝ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦ {x : B → ℝ | ∀ (j : B), 0 < (OBEDGE.prR M (F16.simpleRoot j)) x}
```

Uses: [`OBEDGE.prR`](VERIFY-DEFINITIONS.md#def-obedge-prr), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-obedge-re2c"></a>
**`OBEDGE.re2c`** (line 32). A real point as a point of `V_ℂ`.

```lean
def OBEDGE.re2c : {B : Type} → (B → ℝ) → B → ℂ :=
fun {B : Type} (x : B → ℝ) (i : B) ↦ ↑(x i)
```

## File `Library/Steps/Edgesol.lean`

<a id="def-obedge-tube"></a>
**`OBEDGE.tube`** (line 19). The tube `C + iV` over the open chamber: `Re (α_j, z) > 0` for each simple root `α_j`.

```lean
def OBEDGE.tube : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → Set (B → ℂ) :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) ↦
  {z : B → ℂ | ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) z).re}
```

Uses: [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Fanatypea.lean`

<a id="def-fanatypea-ispolytope0"></a>
**`FANATYPEA.IsPolytope0`** (line 16). `P` is a convex polytope with `0` in its interior: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`.

```lean
def FANATYPEA.IsPolytope0 : {U : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → Set U → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (P : Set U) ↦
  (∃ (S : Set U), S.Finite ∧ P = (convexHull ℝ) S) ∧ ∀ (z : U), ∃ (t : ℝ), 0 < t ∧ t • z ∈ P
```

## File `Library/Steps/Fanchar.lean`

<a id="def-fanchar-lists"></a>
**`FANCHAR.Lists`** (line 19). `a` lists a cluster (each label once), with the nodes as index set.

```lean
def FANCHAR.Lists : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) ↦
  Function.Injective a ∧ F74.IsCluster χ (Finset.image a Finset.univ)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster).

<a id="def-fanchar-lft"></a>
**`FANCHAR.lft`** (line 22). The root of the lift number `m` of the label `v`: `(-γ)^m v`, with the Coxeter element `γ` of the bipartite sequence.

```lean
def FANCHAR.lft : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℤ)
    (v : B →₀ ℝ) ↦
  (-1) ^ m • ((F16.CoxeterSystem.geometricRepresentation cs) ((χ.prod true * χ.prod false) ^ m)) v
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fanchar-time"></a>
**`FANCHAR.time`** (line 26). The time of the lift number `m` of the label `v`: the level of `v` plus `m (h + 2)`.

```lean
def FANCHAR.time : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ → ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : B →₀ ℝ) (m : ℤ) ↦
  ↑(HXT41.levIdx χ v) + m * (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fancount.lean`

<a id="def-fancount-cat"></a>
**`FANCOUNT.Cat`** (line 15). `Cat(W)`: the number of clusters.

```lean
def FANCOUNT.Cat : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → [Finite W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  Nat.card { C : Finset (B →₀ ℝ) // F74.IsCluster χ C }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster).

## File `Library/Steps/Fandet.lean`

<a id="def-fandet-lists"></a>
**`FANDET.Lists`** (line 18). `a` lists a cluster (each label once), with the nodes as index set: every cluster has as many labels as there are nodes.

```lean
def FANDET.Lists : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) ↦
  Function.Injective a ∧ F74.IsCluster χ (Finset.image a Finset.univ)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster).

<a id="def-fandet-iswindow"></a>
**`FANDET.IsWindow`** (line 21). `G` is the window matrix of the pair of clusters listed by `a` (rows) and `a'` (columns): the root `a' j` is the combination, with the coefficients `G i j`, of the lifts of the labels `a i` in the window that ends one step after `a' j`.

```lean
def FANDET.IsWindow : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  ∀ (j : B), a' j = ∑ i : B, G i j • F79.winLift χ (HXT41.levIdx χ (a' j) + 1) (a i)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F79.winLift`](VERIFY-DEFINITIONS.md#def-f79-winlift).

<a id="def-fandet-e"></a>
**`FANDET.E`** (line 26). The time difference `E i j` of the printed text.

```lean
def FANDET.E : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → B → B → ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (i j : B) ↦
  F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i)
```

Uses: [`F79.elapsed`](VERIFY-DEFINITIONS.md#def-f79-elapsed), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx).

<a id="def-fandet-sinm"></a>
**`FANDET.sinM`** (line 29). The matrix `(sin(θ E i j) G i j)`.

```lean
def FANDET.sinM : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℝ → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (θ : ℝ) ↦
  Matrix.of fun (i j : B) ↦ Real.sin (θ * ↑(FANDET.E χ a a' i j)) * G i j
```

Uses: [`FANDET.E`](VERIFY-DEFINITIONS.md#def-fandet-e), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fandet-ori"></a>
**`FANDET.ori`** (line 33). The orientation of a listed cluster: the sign of the determinant of its roots in the basis of the simple roots.

```lean
def FANDET.ori : {B : Type} → [Fintype B] → [DecidableEq B] → (B → B →₀ ℝ) → SignType :=
fun {B : Type} [Fintype B] [DecidableEq B] (a : B → B →₀ ℝ) ↦ SignType.sign (Finsupp.basisSingleOne.det a)
```

## File `Library/Steps/Fanend.lean`

<a id="def-fanend-smalltype"></a>
**`FANEND.SmallType`** (line 74). `n ≤ 2`, or `W` is of type `A_3`, `A_4` or `B_3`: a numbering of the nodes carries `M` to the Coxeter matrix `A 3`, `A 4` or `B 3` of Mathlib.

```lean
def FANEND.SmallType : {B : Type} → [Fintype B] → CoxeterMatrix B → Prop :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦
  Fintype.card B ≤ 2 ∨
    (∃ (e : B ≃ Fin 3), ∀ (i j : B), M.M i j = (CoxeterMatrix.A 3).M (e i) (e j)) ∨
      (∃ (e : B ≃ Fin 4), ∀ (i j : B), M.M i j = (CoxeterMatrix.A 4).M (e i) (e j)) ∨
        ∃ (e : B ≃ Fin 3), ∀ (i j : B), M.M i j = (CoxeterMatrix.B 3).M (e i) (e j)
```

## File `Library/Steps/Faneqv.lean`

<a id="def-faneqv-isg"></a>
**`FANEQV.isg`** (line 11). The sign of a map `f` of ordered vertices on a finite set `s`: one factor `-1` for each pair `x < y` of `s` with `f y < f x`.

```lean
def FANEQV.isg : {V V' : Type} → [LinearOrder V] → [LinearOrder V'] → (V → V') → Finset V → ℤ :=
fun {V V' : Type} [LinearOrder V] [LinearOrder V'] (f : V → V') (s : Finset V) ↦
  ∏ x ∈ s, ∏ y ∈ s, if x < y ∧ f y < f x then -1 else 1
```

<a id="def-faneqv-push"></a>
**`FANEQV.push`** (line 14). The chain map of a map `f` of the vertices in dimension `n`: `[s] ↦ isg f s · [f s]`.

```lean
def FANEQV.push : {V : Type} →
  [LinearOrder V] → (K : Finset (Finset V)) → (n : ℤ) → (V → V) → F1.Chains K n →ₗ[ℤ] F1.Chains K n :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℤ) (f : V → V) ↦
  Matrix.mulVecLin fun (t s : ↥(F1.faces K n)) ↦ if Finset.image f ↑s = ↑t then FANEQV.isg f ↑s else 0
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`FANEQV.isg`](VERIFY-DEFINITIONS.md#def-faneqv-isg), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

## File `Library/Steps/Fangapb.lean`

<a id="def-fangapb-rowz"></a>
**`FANGAPB.rowZ`** (line 22). The map `R^j ∘ w` on the vertices of `CPF(W)`, for `p = (j, w)` with `j ∈ ℤ`; `R` is the printed rotation (`Rx χ`).

```lean
def FANGAPB.rowZ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × W → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℤ × W) ↦
  ROTCM.rowT χ ((p.1 % (↑χ.order + 2)).toNat, p.2)
```

Uses: [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapb-mu"></a>
**`FANGAPB.mu`** (line 26). `exp(-2πi j/(h + 2))`.

```lean
def FANGAPB.mu : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (j : ℤ) ↦
  Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑j) / (↑χ.order + 2))
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapb-eig"></a>
**`FANGAPB.Eig`** (line 29). `{ z ∈ V_ℂ : w z = exp(-2πi j/(h + 2)) z }`, for `p = (j, w)`.

```lean
def FANGAPB.Eig : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × W → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℤ × W) ↦
  Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2)) (FANGAPB.mu χ p.1)
```

Uses: [`FANGAPB.mu`](VERIFY-DEFINITIONS.md#def-fangapb-mu), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fangapb-eh"></a>
**`FANGAPB.EH`** (line 33). `E = { z ∈ V_ℂ : w z = exp(-2πi j/(h + 2)) z for all (j, w) ∈ H }`.

```lean
def FANGAPB.EH : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (ℤ × W) → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (H : Set (ℤ × W)) ↦
  ⨅ p ∈ H, FANGAPB.Eig χ p
```

Uses: [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fangapb-th"></a>
**`FANGAPB.Th`** (line 43). The group `Θ_H` of the maps generated by the `R^j ∘ w`, `(j, w) ∈ H`: the maps of the elements of the subgroup of `ℤ × W` that `H` generates.

```lean
def FANGAPB.Th : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (ℤ × W) → Set (F16.CPFVtx B → F16.CPFVtx B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (H : Set (ℤ × W)) ↦
  {T : F16.CPFVtx B → F16.CPFVtx B |
    ∃ q ∈ Subgroup.closure {q : Multiplicative ℤ × W | (Multiplicative.toAdd q.1, q.2) ∈ H},
      T = FANGAPB.rowZ χ (Multiplicative.toAdd q.1, q.2)}
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz).

<a id="def-fangapb-kz"></a>
**`FANGAPB.KZ`** (line 55). `Orb_T(CPF(W))` for `T = R^j ∘ w`, `p = (j, w)`.

```lean
def FANGAPB.KZ : (Q : F18.CoxFactor) → ℤ × Q.G → Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B))) :=
fun (Q : F18.CoxFactor) (p : ℤ × Q.G) ↦ F16.orbitC (F16.cpf Q.cs Q.chi) (FANGAPB.rowZ Q.chi p)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz).

<a id="def-fangapb-nrmz"></a>
**`FANGAPB.NrmZ`** (line 61). The condition on `g = R^k ∘ u` in part (3): for each `(j, w) ∈ H` there is `(j', w') ∈ H` with `(R^j ∘ w) ∘ g = g ∘ (R^(j') ∘ w')` on `CPF(W)`.

```lean
def FANGAPB.NrmZ : (Q : F18.CoxFactor) → Set (ℤ × Q.G) → ℤ × Q.G → Prop :=
fun (Q : F18.CoxFactor) (H : Set (ℤ × Q.G)) (g : ℤ × Q.G) ↦
  ∀ p ∈ H,
    ∃ p' ∈ H,
      ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
        FANGAPB.rowZ Q.chi p (FANGAPB.rowZ Q.chi g v) = FANGAPB.rowZ Q.chi g (FANGAPB.rowZ Q.chi p' v)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz).

<a id="def-fangapb-posetiso"></a>
**`FANGAPB.PosetIso`** (line 82). The union of the atoms is an isomorphism from the face poset of `K` onto the poset of the faces `τ` of `X` with `T(τ) = τ` for all `T ∈ 𝒯`.

```lean
def FANGAPB.PosetIso : {V : Type} →
  [LinearOrder V] → Finset (Finset V) → Set (V → V) → Finset (Finset (F16.AtomOf V)) → Prop :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (𝒯 : Set (V → V)) (K : Finset (Finset (F16.AtomOf V))) ↦
  Set.BijOn (fun (A : Finset (F16.AtomOf V)) ↦ A.biUnion F16.AtomOf.val) ↑K
      {τ : Finset V | τ ∈ X ∧ ∀ T ∈ 𝒯, Finset.image T τ = τ} ∧
    ∀ A ∈ K, ∀ A' ∈ K, A ⊆ A' ↔ A.biUnion F16.AtomOf.val ⊆ A'.biUnion F16.AtomOf.val
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof).

## File `Library/Steps/Fangapc.lean`

<a id="def-fangapc-p12"></a>
**`FANGAPC.P12`** (line 105). A cone is given by the set of its rays; the index `⟨ν, v⟩` stands for the vector `ρ_1(v)` (`ν = false`) or `ρ_2(v)` (`ν = true`).

```lean
def FANGAPC.P12 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  have ρ := fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx;
  F75.IsCompleteFan ⊤ ρ Φ ∧
    ((∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)), {a} ∈ Φ ↔ a.vx ∈ F16.verts (P1OF.cpfL cs χ m)) ∧
        ∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
          a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
            ρ a ≠ 0 ∧
              ∀ (a' : FUSSRED.Cop Bool (FUSS.FussVtx B)),
                a'.vx ∈ F16.verts (P1OF.cpfL cs χ m) → ∀ (t : ℝ), 0 < t → ρ a = t • ρ a' → a = a') ∧
      ∀ (ν : Bool),
        ∀ A ⊆ F16.verts (P1OF.cpfL cs χ m),
          (∃ c ∈ Φ, F75.coneOf ρ (Finset.image (FUSSRED.Cop.mk ν) A) = F75.coneOf ρ c) ↔ A ∈ P1OF.cpfL cs χ m
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F75.coneOf`](VERIFY-DEFINITIONS.md#def-f75-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F75.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f75-iscompletefan), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-fangapc-p3"></a>
**`FANGAPC.P3`** (line 115). The property (3) of Theorem 9.4: `W`, the multiplication by `ζ = exp(πi/(mh + 2))` and the complex conjugation map cones of `Φ` to cones of `Φ`.

```lean
def FANGAPC.P3 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  have ρ := fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx;
  (∀ (w : W), ∀ c ∈ Φ, ∃ c' ∈ Φ, ⇑(FUSSRAY.wL cs w) '' F75.coneOf ρ c = F75.coneOf ρ c') ∧
    (∀ c ∈ Φ, ∃ c' ∈ Φ, ⇑(ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) '' F75.coneOf ρ c = F75.coneOf ρ c') ∧
      ∀ c ∈ Φ, ∃ c' ∈ Φ, FUSSRAY.cj '' F75.coneOf ρ c = F75.coneOf ρ c'
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`F75.coneOf`](VERIFY-DEFINITIONS.md#def-f75-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSSRAY.wL`](VERIFY-DEFINITIONS.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapc-p4"></a>
**`FANGAPC.P4`** (line 121). The property (4) of Theorem 9.4: the number of the maximal cones.

```lean
def FANGAPC.P4 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  (Fintype.card B = 1 → (F1.facets Φ).card = 4 * m + 4) ∧
    (Fintype.card B = 2 → (F1.facets Φ).card = 2 * χ.order * (m * χ.order + 2) * (2 * m + χ.order))
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapc-conesof"></a>
**`FANGAPC.conesOf`** (line 125). The set of the cones of `Φ`, as sets of points of `V_ℂ`.

```lean
def FANGAPC.conesOf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
    ∃ c ∈ Φ, σ = F75.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c}
```

Uses: [`F75.coneOf`](VERIFY-DEFINITIONS.md#def-f75-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

## File `Library/Steps/Fanlink.lean`

<a id="def-fanlink-lft"></a>
**`FANLINK.lft`** (line 16). The lift number `m` of a vector `v`: `(-γ)^m v`, with the Coxeter element `γ` of the bipartite sequence.

```lean
def FANLINK.lft : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℤ)
    (v : B →₀ ℝ) ↦
  (-1) ^ m • ((F16.CoxeterSystem.geometricRepresentation cs) ((χ.prod true * χ.prod false) ^ m)) v
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fanlink-time"></a>
**`FANLINK.time`** (line 20). The time of the lift number `m` of the label `a`: the level of `a` plus `m (h + 2)`.

```lean
def FANLINK.time : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ → ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) (m : ℤ) ↦
  ↑(HXT41.levIdx χ a) + m * (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanone.lean`

<a id="def-fanone-isfan"></a>
**`FANONE.IsFan`** (line 19). `Φ` is a complete simplicial fan on the ray vectors of the two copies of the vertices of `CPF^(m)(W)`, and a set of vertices of one copy spans a cone of `Φ` if and only if it is a face of `CPF^(m)(W)`. No symmetry of `Φ` is asked.

```lean
def FANONE.IsFan : {B W : Type} →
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

<a id="def-fanone-one"></a>
**`FANONE.one`** (line 45). The vertex `(a, y)` of the copy `b` of `CPF(W)` as the vertex with the label `a` of colour 1 and the point `y` of the copy `b` of `CPF^(1)(W)`.

```lean
def FANONE.one : {B : Type} → F74.XiVtx B → FUSSRED.Cop Bool (FUSS.FussVtx B) :=
fun {B : Type} (v : F74.XiVtx B) ↦ { cp := v.half, vx := { root := v.vtx.root, colour := 1, pt := v.vtx.pt } }
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

## File `Library/Steps/Fanpairs.lean`

<a id="def-fanpairs-cls"></a>
**`FANPAIRS.cls`** (line 20). The class `[x; y]` of a place `x` over the label `b` with the lift number `m` and a vector `y`: the pair (label, `(-1)^m y`).

```lean
def FANPAIRS.cls : {B : Type} → (B →₀ ℝ) → ℤ → (B →₀ ℝ) → F16.CPFVtx B :=
fun {B : Type} (b : B →₀ ℝ) (m : ℤ) (y : B →₀ ℝ) ↦ { root := b, pt := (-1) ^ m • y }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

<a id="def-fanpairs-vset"></a>
**`FANPAIRS.vset`** (line 23). The set `[C, g]_s` of the classes `[a; g l_a]` for the lifts `a` of the cluster `C` (listed by `a`) with times in `[s, s+h+1]`.

```lean
def FANPAIRS.vset : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → W → ℤ → Set (F16.CPFVtx B) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (g : W) (s : ℤ) ↦
  {v : F16.CPFVtx B |
    ∃ (i : B) (m : ℤ),
      s ≤ FANCHAR.time χ (a i) m ∧
        FANCHAR.time χ (a i) m ≤ s + ↑χ.order + 1 ∧
          v =
            FANPAIRS.cls (a i) m
              (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANCHAR.lft χ m (F16.xv χ (a i))))}
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`FANPAIRS.cls`](VERIFY-DEFINITIONS.md#def-fanpairs-cls), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanplace.lean`

<a id="def-fanplace-ip"></a>
**`FANPLACE.ip`** (line 16). The inner product of the printed text, `⟨α, α⟩ = 2` for the roots.

```lean
def FANPLACE.ip : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → (B →₀ ℝ) → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (u v : B →₀ ℝ) ↦ 2 * ((F16.CoxeterMatrix.geometricForm M) u) v
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-fanplace-fs"></a>
**`FANPLACE.Fs`** (line 19). `F_t` of the printed text.

```lean
def FANPLACE.Fs : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) ↦
  χ.prod false * HXT190.gT χ t
```

Uses: [`HXT190.gT`](VERIFY-DEFINITIONS.md#def-hxt190-gt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fanplace-pl"></a>
**`FANPLACE.Pl`** (line 25). A place `x = (t, i)`: the node `i` is in the class `I_t`.

```lean
def FANPLACE.Pl : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : ℤ × B) ↦
  χ.colour x.2 = decide (x.1 % 2 = 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanplace-dd"></a>
**`FANPLACE.dd`** (line 28). The root `d_x = F_t α_i`.

```lean
def FANPLACE.dd : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ x.1)) (F16.simpleRoot x.2)
```

Uses: [`FANPLACE.Fs`](VERIFY-DEFINITIONS.md#def-fanplace-fs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanplace-ll"></a>
**`FANPLACE.ll`** (line 31). The vector `l_x = F_t ω_i`.

```lean
def FANPLACE.ll : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ x.1)) ((1 / 2) • ω x.2)
```

Uses: [`FANPLACE.Fs`](VERIFY-DEFINITIONS.md#def-fanplace-fs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanplace-gm"></a>
**`FANPLACE.Gm`** (line 35). The numbers `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j` and `Γ_ii = 0`.

```lean
def FANPLACE.Gm : {B : Type} → [DecidableEq B] → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i j : B) ↦
  if i = j then 0 else -FANPLACE.ip M (F16.simpleRoot i) (F16.simpleRoot j)
```

Uses: [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanplace-fam"></a>
**`FANPLACE.Fam`** (line 42). `Z` is a set of lifts of pairwise compatible labels, one for each label, in the window `[s, s + h + 1]` of `h + 2` consecutive times.

```lean
def FANPLACE.Fam : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → Finset (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (s : ℤ) (Z : Finset (ℤ × B)) ↦
  (∀ x ∈ Z, FANPLACE.Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + ↑χ.order + 1) ∧
    ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → y.1 ≤ x.1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanpoly.lean`

<a id="def-fanpoly-linearoncones"></a>
**`FANPOLY.LinearOnCones`** (line 19). `f` is linear on each cone of the doubled cluster fan.

```lean
def FANPOLY.LinearOnCones : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → ((B →₀ ℝ) × (B →₀ ℝ) → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) ↦
  ∀ K ∈ FANZETA.cones cs χ ω k, ∃ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), ∀ z ∈ K, f z = L z
```

Uses: [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanpoly-subadd"></a>
**`FANPOLY.Subadd`** (line 24). `f` is convex, in the form for functions that are linear on cones: `f (z + z') ≤ f z + f z'`.

```lean
def FANPOLY.Subadd : {B : Type} → ((B →₀ ℝ) × (B →₀ ℝ) → ℝ) → Prop :=
fun {B : Type} (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) ↦ ∀ (z z' : (B →₀ ℝ) × (B →₀ ℝ)), f (z + z') ≤ f z + f z'
```

<a id="def-fanpoly-strictlyconvex"></a>
**`FANPOLY.StrictlyConvex`** (line 27). `f` is strictly convex on the fan: `f (z + z') ≤ f z + f z'`, with equality only if `z` and `z'` lie in a common cone of the fan.

```lean
def FANPOLY.StrictlyConvex : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → ((B →₀ ℝ) × (B →₀ ℝ) → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) ↦
  FANPOLY.Subadd f ∧
    ∀ (z z' : (B →₀ ℝ) × (B →₀ ℝ)), f (z + z') = f z + f z' → ∃ K ∈ FANZETA.cones cs χ ω k, z ∈ K ∧ z' ∈ K
```

Uses: [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPOLY.Subadd`](VERIFY-DEFINITIONS.md#def-fanpoly-subadd), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanpoly-isfacefanof"></a>
**`FANPOLY.IsFaceFanOf`** (line 32). `P` has the cones of the fan as the cones over its faces: for each maximal cone there is a linear function `L` with `L ≤ 1` on `P` such that the cone consists of the nonnegative multiples of the points `p` of `P` with `L p = 1`.

```lean
def FANPOLY.IsFaceFanOf : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Set ((B →₀ ℝ) × (B →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (P : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦
  ∀ c ∈ F1.facets (F74.Xi cs χ ω k),
    ∃ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
      (∀ p ∈ P, L p ≤ 1) ∧
        F74.coneOf (F74.xiRay χ k) c = {z : (B →₀ ℝ) × (B →₀ ℝ) | ∃ (t : ℝ), 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanpoly-isnormalfanof"></a>
**`FANPOLY.IsNormalFanOf`** (line 39). The set `P` of linear functions has the fan as its normal fan: each maximal cone is the set of the vectors `z` at which some `p` in `P` has the largest value of all elements of `P`.

```lean
def FANPOLY.IsNormalFanOf : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)) ↦
  ∀ c ∈ F1.facets (F74.Xi cs χ ω k),
    ∃ p ∈ P, F74.coneOf (F74.xiRay χ k) c = {z : (B →₀ ℝ) × (B →₀ ℝ) | ∀ q ∈ P, q z ≤ p z}
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanpoly-bit"></a>
**`FANPOLY.bit`** (line 239). the first level of the node `i`: `0` for a white node and `1` for a black node.

```lean
def FANPOLY.bit : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → B → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) ↦
  if χ.colour i = true then 1 else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fanrho.lean`

<a id="def-fanrho-lv"></a>
**`FANRHO.lv`** (line 21). The vector `l_x` of the place `x = (q, j)`: `x_q ω_j`, where `x_0 = c_false`, `x_1 = 1`, `x_(q+1) = x_q c_(q mod 2)` are the alternating products of the two colour products.

```lean
def FANRHO.lv : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (x : ℕ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (VIII93U.xw cs χ x.1)) (ω x.2)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII93U.xw`](VERIFY-DEFINITIONS.md#def-viii93u-xw).

<a id="def-fanrho-rt"></a>
**`FANRHO.rt`** (line 25). Half of the root `d_x` of the place `x = (q, j)`: `d_x = x_q α_j` with `α_j = 2 simpleRoot j`.

```lean
def FANRHO.rt : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (x : ℕ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (VIII93U.xw cs χ x.1)) (F16.simpleRoot x.2)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII93U.xw`](VERIFY-DEFINITIONS.md#def-viii93u-xw), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanrho-carrierat"></a>
**`FANRHO.CarrierAt`** (line 28). `X`, with the coefficients `b`, is the carrier of the node `i` at the time `t`: the elements of `X` are places in the window `[t - h, t + 1]`, they are pairwise compatible (`⟨d_x, l_y⟩ = 0` for `x ≠ y` and time of `x` ≤ time of `y`), the coefficients are positive, and `l_(t-1,i) - l_(t+1,i) = ∑ b_x l_x`.

```lean
structure FANRHO.CarrierAt {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (t : ℕ) (i : B) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) : Prop
number of parameters: 12
fields:
  FANRHO.CarrierAt.win : ∀ x ∈ X, t ≤ x.1 + χ.order ∧ x.1 ≤ t + 1
  FANRHO.CarrierAt.plc : ∀ x ∈ X, FANPOLY.bit χ x.2 = x.1 % 2
  FANRHO.CarrierAt.cmp : ∀ x ∈ X,
      ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → ((F16.CoxeterMatrix.geometricForm M) (FANRHO.rt cs χ x)) (FANRHO.lv cs χ ω y) = 0
  FANRHO.CarrierAt.pos : ∀ x ∈ X, 0 < b x
  FANRHO.CarrierAt.eq : FANRHO.lv cs χ ω (t - 1, i) - FANRHO.lv cs χ ω (t + 1, i) = ∑ x ∈ X, b x • FANRHO.lv cs χ ω x
constructor:
  FANRHO.CarrierAt.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {ω : B → B →₀ ℝ} {t : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ}
    (win : ∀ x ∈ X, t ≤ x.1 + χ.order ∧ x.1 ≤ t + 1) (plc : ∀ x ∈ X, FANPOLY.bit χ x.2 = x.1 % 2)
    (cmp :
      ∀ x ∈ X,
        ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → ((F16.CoxeterMatrix.geometricForm M) (FANRHO.rt cs χ x)) (FANRHO.lv cs χ ω y) = 0)
    (pos : ∀ x ∈ X, 0 < b x)
    (eq : FANRHO.lv cs χ ω (t - 1, i) - FANRHO.lv cs χ ω (t + 1, i) = ∑ x ∈ X, b x • FANRHO.lv cs χ ω x) :
    FANRHO.CarrierAt cs χ ω t i X b
```

Uses: [`FANRHO.lv`](VERIFY-DEFINITIONS.md#def-fanrho-lv), [`FANPOLY.bit`](VERIFY-DEFINITIONS.md#def-fanpoly-bit), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FANRHO.rt`](VERIFY-DEFINITIONS.md#def-fanrho-rt), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fantrunc.lean`

<a id="def-fantrunc-ip"></a>
**`FANTRUNC.ip`** (line 15). The form with `⟨α, α⟩ = 2` for the roots.

```lean
def FANTRUNC.ip : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → (B →₀ ℝ) → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (u v : B →₀ ℝ) ↦ 2 * ((F16.CoxeterMatrix.geometricForm M) u) v
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-fantrunc-cr"></a>
**`FANTRUNC.CR`** (line 18). `C_p`: the product of the reflections in the roots of the lifts of the cluster listed by `a` at the time `p` (these roots are pairwise orthogonal).

```lean
def FANTRUNC.CR : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (p : ℤ) (v : B →₀ ℝ) ↦
  v -
    ∑ i : B,
      if ↑χ.order + 2 ∣ p - ↑(HXT41.levIdx χ (a i)) then
        FANTRUNC.ip M (FANCHAR.lft χ ((p - ↑(HXT41.levIdx χ (a i))) / (↑χ.order + 2)) (a i)) v •
          FANCHAR.lft χ ((p - ↑(HXT41.levIdx χ (a i))) / (↑χ.order + 2)) (a i)
      else 0
```

Uses: [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanzeta.lean`

<a id="def-fanzeta-zmul"></a>
**`FANZETA.zmul`** (line 17). Multiplication by `ζ = exp(iπ/(h+2))` on `V ⊕ iV` (pairs of a real and an imaginary part).

```lean
def FANZETA.zmul : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (Real.cos (Real.pi / (↑χ.order + 2)) • z.1 - Real.sin (Real.pi / (↑χ.order + 2)) • z.2,
    Real.sin (Real.pi / (↑χ.order + 2)) • z.1 + Real.cos (Real.pi / (↑χ.order + 2)) • z.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanzeta-conj"></a>
**`FANZETA.conj`** (line 22). Complex conjugation on `V ⊕ iV`.

```lean
def FANZETA.conj : {B : Type} → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ (z.1, -z.2)
```

<a id="def-fanzeta-wmul"></a>
**`FANZETA.wmul`** (line 25). An element `w` of the group on `V ⊕ iV`.

```lean
def FANZETA.wmul : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (((F16.CoxeterSystem.geometricRepresentation cs) w) z.1, ((F16.CoxeterSystem.geometricRepresentation cs) w) z.2)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fanzeta-cones"></a>
**`FANZETA.cones`** (line 29). The set of the cones of the doubled cluster fan.

```lean
def FANZETA.cones : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ F74.Xi cs χ ω k, K = F74.coneOf (F74.xiRay χ k) c}
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fcjoinf.lean`

<a id="def-fcjoinf-linc"></a>
**`FCJOINF.LinC`** (line 22). `f` is linear on each cone of the fan `𝒞`.

```lean
def FCJOINF.LinC : {U : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → Set (Set U) → (U → ℝ) → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (𝒞 : Set (Set U)) (f : U → ℝ) ↦
  ∀ σ ∈ 𝒞, ∃ (L : U →ₗ[ℝ] ℝ), ∀ z ∈ σ, f z = L z
```

<a id="def-fcjoinf-strc"></a>
**`FCJOINF.StrC`** (line 25). `f` is strictly convex on the fan `𝒞`: `f(z + z') ≤ f(z) + f(z')`, with equality only if `z` and `z'` are in one cone of `𝒞`.

```lean
def FCJOINF.StrC : {U : Type} → [AddCommGroup U] → Set (Set U) → (U → ℝ) → Prop :=
fun {U : Type} [AddCommGroup U] (𝒞 : Set (Set U)) (f : U → ℝ) ↦
  (∀ (z z' : U), f (z + z') ≤ f z + f z') ∧ ∀ (z z' : U), f (z + z') = f z + f z' → ∃ σ ∈ 𝒞, z ∈ σ ∧ z' ∈ σ
```

<a id="def-fcjoinf-maxc"></a>
**`FCJOINF.MaxC`** (line 28). `σ` is a maximal cone of `𝒞`.

```lean
def FCJOINF.MaxC : {U : Type} → Set (Set U) → Set U → Prop :=
fun {U : Type} (𝒞 : Set (Set U)) (σ : Set U) ↦ σ ∈ 𝒞 ∧ ∀ σ' ∈ 𝒞, σ ⊆ σ' → σ = σ'
```

<a id="def-fcjoinf-facec"></a>
**`FCJOINF.FaceC`** (line 31). `𝒞` is the fan of the faces of `P`: each maximal cone is the cone over the face `{p ∈ P : L(p) = 1}` for a linear function `L` with `L ≤ 1` on `P`.

```lean
def FCJOINF.FaceC : {U : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → Set (Set U) → Set U → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (𝒞 : Set (Set U)) (P : Set U) ↦
  ∀ (σ : Set U),
    FCJOINF.MaxC 𝒞 σ →
      ∃ (L : U →ₗ[ℝ] ℝ), (∀ p ∈ P, L p ≤ 1) ∧ σ = {z : U | ∃ (t : ℝ), 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}
```

Uses: [`FCJOINF.MaxC`](VERIFY-DEFINITIONS.md#def-fcjoinf-maxc).

<a id="def-fcjoinf-normc"></a>
**`FCJOINF.NormC`** (line 34). `𝒞` is the normal fan of the set `P` of linear functions: each maximal cone is the set of the vectors at which one `p ∈ P` has the largest value of all elements of `P`.

```lean
def FCJOINF.NormC : {U : Type} →
  [inst : AddCommGroup U] → [inst_1 : _root_.Module ℝ U] → Set (Set U) → Set (U →ₗ[ℝ] ℝ) → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (𝒞 : Set (Set U)) (P : Set (U →ₗ[ℝ] ℝ)) ↦
  ∀ (σ : Set U), FCJOINF.MaxC 𝒞 σ → ∃ p ∈ P, σ = {z : U | ∀ q ∈ P, q z ≤ p z}
```

Uses: [`FCJOINF.MaxC`](VERIFY-DEFINITIONS.md#def-fcjoinf-maxc).

<a id="def-fcjoinf-isfans"></a>
**`FCJOINF.IsFanS`** (line 38). `Σ` is a complete simplicial fan in `V ⊗ ℂ`, its rays are the rays of the vectors `ρ_1(v)` and `ρ_2(v)`, `v` a vertex of `CPF^(m)(W)`, and for each copy the vectors `ρ_ν(v)`, `v ∈ A`, span a cone of `Σ` if and only if `A` is a face: the cones of `Σ` are the cones over the sets of an index set `Φ` with these properties.

```lean
def FCJOINF.IsFanS : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (S : Set (Set ((B →₀ ℝ) × (B →₀ ℝ)))) ↦
  ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
    S =
        {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
          ∃ c ∈ Φ, σ = F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c} ∧
      F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ ∧
        (∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)), {a} ∈ Φ ↔ a.vx ∈ F16.verts (P1OF.cpfL cs χ m)) ∧
          ∀ (ν : Bool) (A : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk ν) A ∈ Φ ↔ A ∈ P1OF.cpfL cs χ m
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

## File `Library/Steps/Fliso3.lean`

<a id="def-fliso3-isk"></a>
**`FLISO3.IsK`** (line 24). The defining property of the numbers `K_ab` of formula (10.9): for each label `b` and each lift of `b` at a time `t`, `d_b = ∑_a K_ab d_a`, where `a` runs over the lifts of the labels of the cluster `C` (the list `c`) in the window `[t - 1, t + h]`.

```lean
def FLISO3.IsK : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → VIII10A.Lbl cs → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (c : B → B →₀ ℝ) (K : B → VIII10A.Lbl cs → ℝ) ↦
  ∀ (b : VIII10A.Lbl cs) (m : ℤ) (n : B → ℤ),
    (∀ (i : B),
        FANCHAR.time χ (↑b) m - 1 ≤ FANCHAR.time χ (c i) (n i) ∧
          FANCHAR.time χ (c i) (n i) ≤ FANCHAR.time χ (↑b) m + ↑χ.order) →
      FANCHAR.lft χ m ↑b = ∑ i : B, K i b • FANCHAR.lft χ (n i) (c i)
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso3-qbar"></a>
**`FLISO3.qbar`** (line 29). formula (10.10): `q̄_C(ψ)_a = ∑_b K_ab ψ(b)`.

```lean
def FLISO3.qbar : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → (B → VIII10A.Lbl cs → ℝ) → (VIII10A.Lbl cs → ℝ) → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (K : B → VIII10A.Lbl cs → ℝ) (ψ : VIII10A.Lbl cs → ℝ) (i : B) ↦
  ∑ b : VIII10A.Lbl cs, K i b * ψ b
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-fliso3-wc"></a>
**`FLISO3.wC`** (line 32). formula (10.12): `w_C(φ, ψ) = q_C(φ) + i q̄_C(ψ)`.

```lean
def FLISO3.wC : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → (B → VIII10A.Lbl cs → ℝ) → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ) → B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (c : B → B →₀ ℝ) (K : B → VIII10A.Lbl cs → ℝ) (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ))
    (i : B) ↦
  ↑(CLHALF.q χ c (↑z.1) i) + ↑(FLISO3.qbar K (↑z.2) i) * Complex.I
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.qbar`](VERIFY-DEFINITIONS.md#def-fliso3-qbar).

<a id="def-fliso3-ua"></a>
**`FLISO3.UA`** (line 36). formula (10.11): `U(C, A)`, the subset `A` of `C` is given by the set `β` of its indices.

```lean
def FLISO3.UA : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                {c : B → B →₀ ℝ} → FANCHAR.Lists χ c → Finset B → Set (↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) (β : Finset B) ↦
  {z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ) | (∀ i ∈ β, 0 < ↑z.2 (CLHALF.lab hc i)) ∧ ∀ i ∉ β, 0 < CLHALF.q χ c (↑z.1) i}
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso3-exb"></a>
**`FLISO3.exB`** (line 40). the exchange matrix `B^C` in the names of the list: `exB c x e = B^C_xe`.

```lean
def FLISO3.exB : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (c : B → B →₀ ℝ) (x e : B) ↦
  L73W.clExch cs χ c e x
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`L73W.clExch`](VERIFY-DEFINITIONS.md#def-l73w-clexch).

<a id="def-fliso3-ip"></a>
**`FLISO3.ip`** (line 43). the scalar product of the print: `⟨α, α⟩ = 2` for each root, `⟨α_i, α_j⟩ = -2 cos(π / m_ij)`.

```lean
def FLISO3.ip : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → (B →₀ ℝ) → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (u v : B →₀ ℝ) ↦ 2 * ((F16.CoxeterMatrix.geometricForm M) u) v
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-fliso3-ipc"></a>
**`FLISO3.ipC`** (line 46). the scalar product with a point of `V_ℂ` in the coordinates of the simple roots.

```lean
def FLISO3.ipC : {B : Type} → [Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → (B → ℂ) → ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) (z : B → ℂ) ↦
  ∑ i : B, ↑(FLISO3.ip M u (F16.simpleRoot i)) * z i
```

Uses: [`FLISO3.ip`](VERIFY-DEFINITIONS.md#def-fliso3-ip), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fliso3-issolp"></a>
**`FLISO3.IsSolP`** (line 49). `f` is holomorphic near `x` and solves the system formula (10.14) near `x`, for all real `ξ, η`: `∂_ξ ∂_η f = 1/2 ∑_{β > 0} ⟨β,ξ⟩⟨β,η⟩/⟨β,x⟩ ∂_β f`, `∂_x f = (h+2)/2 f`.

```lean
def FLISO3.IsSolP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B → ℂ) → ℂ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (f : (B → ℂ) → ℂ) (x : B → ℂ) ↦
  AnalyticAt ℂ f x ∧
    ∀ᶠ (z : B → ℂ) in nhds x,
      (∀ (ξ η : B →₀ ℝ),
          (fderiv ℂ (fun (w : B → ℂ) ↦ (fderiv ℂ f w) (CLFOLDOPP.cv η)) z) (CLFOLDOPP.cv ξ) =
            1 / 2 *
              ∑ u : VIII10A.Lbl cs,
                if F16.IsNonneg ↑u then
                  ↑(FLISO3.ip M (↑u) ξ) * ↑(FLISO3.ip M (↑u) η) / FLISO3.ipC M (↑u) z * (fderiv ℂ f z) (CLFOLDOPP.cv ↑u)
                else 0) ∧
        (fderiv ℂ f z) z = (↑χ.order + 2) / 2 * f z
```

Uses: [`FLISO3.ipC`](VERIFY-DEFINITIONS.md#def-fliso3-ipc), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.ip`](VERIFY-DEFINITIONS.md#def-fliso3-ip), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso3-solgerms"></a>
**`FLISO3.SolGerms`** (line 56). the space of the germs at `x` of the holomorphic solutions of formula (10.14).

```lean
def FLISO3.SolGerms : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (x : B → ℂ) → Set ((nhds x).Germ ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (x : B → ℂ) ↦
  {g : (nhds x).Germ ℂ | ∃ (f : (B → ℂ) → ℂ), FLISO3.IsSolP cs χ f x ∧ g = ↑f}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO3.IsSolP`](VERIFY-DEFINITIONS.md#def-fliso3-issolp).

<a id="def-fliso3-xf"></a>
**`FLISO3.XF`** (line 65). `𝒳_{s,J}`: the points of `𝒳_s` with `φ(s)(u)_i = 0` for all `i ∉ J`.

```lean
def FLISO3.XF : (A : CLCHART.TropAtlas) → (s : A.V) → Set (A.I s) → Set A.X :=
fun (A : CLCHART.TropAtlas) (s : A.V) (J : Set (A.I s)) ↦ {x : A.X | x ∈ BRCHART.sig A s ∧ ∀ i ∉ J, ↑x s i = 0}
```

Uses: [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-fliso3-xi"></a>
**`FLISO3.XI`** (line 68). the relative interior of the face `𝒳_{s,J}`.

```lean
def FLISO3.XI : (A : CLCHART.TropAtlas) → (s : A.V) → Set (A.I s) → Set A.X :=
fun (A : CLCHART.TropAtlas) (s : A.V) (J : Set (A.I s)) ↦ {x : A.X | (∀ i ∈ J, 0 < ↑x s i) ∧ ∀ i ∉ J, ↑x s i = 0}
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

<a id="def-fliso3-ostar"></a>
**`FLISO3.ostar`** (line 71). the open star of a set `τ` (a face): the union of the relative interiors of all faces of maximal tropical cones that contain `τ`.

```lean
def FLISO3.ostar : (A : CLCHART.TropAtlas) → Set A.X → Set A.X :=
fun (A : CLCHART.TropAtlas) (τ : Set A.X) ↦
  {x : A.X | ∃ (s : A.V) (J : Set (A.I s)), τ ⊆ FLISO3.XF A s J ∧ x ∈ FLISO3.XI A s J}
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`FLISO3.XF`](VERIFY-DEFINITIONS.md#def-fliso3-xf), [`FLISO3.XI`](VERIFY-DEFINITIONS.md#def-fliso3-xi).

<a id="def-fliso3-uj"></a>
**`FLISO3.UJ`** (line 74). 

```lean
def FLISO3.UJ : (A : CLCHART.TropAtlas) → (s : A.V) → Set (A.I s) → Set (A.X × A.X) :=
fun (A : CLCHART.TropAtlas) (s : A.V) (J : Set (A.I s)) ↦
  {p : A.X × A.X | (∀ i ∉ J, 0 < ↑p.1 s i) ∧ p.2 ∈ FLISO3.ostar A (FLISO3.XF A s J)}
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`FLISO3.XF`](VERIFY-DEFINITIONS.md#def-fliso3-xf), [`FLISO3.ostar`](VERIFY-DEFINITIONS.md#def-fliso3-ostar).

<a id="def-fliso3-iswj"></a>
**`FLISO3.IsWJ`** (line 76). formula (10.15): `w(u, u') = μ(a, s)(φ(a)(u) + i φ(a)(u'))` for each vertex `a` with `𝒳_{s,J} ⊆ 𝒳_a` and `u' ∈ 𝒳_a`, and for the linear map `μ(a, s)` that is equal to `φ(a, s)` on the cone `φ(a)(𝒳_s)`.

```lean
def FLISO3.IsWJ : (A : CLCHART.TropAtlas) → (s : A.V) → Set (A.I s) → (A.X × A.X → A.I s → ℂ) → Prop :=
fun (A : CLCHART.TropAtlas) (s : A.V) (J : Set (A.I s)) (w : A.X × A.X → A.I s → ℂ) ↦
  ∀ (a : A.V),
    FLISO3.XF A s J ⊆ BRCHART.sig A a →
      ∀ (μ : (A.I a → ℝ) →ₗ[ℝ] A.I s → ℝ),
        BRCHART.IsMu A (BRCHART.sig A s) a s μ →
          ∀ p ∈ FLISO3.UJ A s J, p.2 ∈ BRCHART.sig A a → w p = BRCHART.muC μ (BRCHART.phS A a p)
```

Uses: [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig), [`BRCHART.phS`](VERIFY-DEFINITIONS.md#def-brchart-phs), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`FLISO3.UJ`](VERIFY-DEFINITIONS.md#def-fliso3-uj), [`FLISO3.XF`](VERIFY-DEFINITIONS.md#def-fliso3-xf), [`BRCHART.muC`](VERIFY-DEFINITIONS.md#def-brchart-muc), [`BRCHART.IsMu`](VERIFY-DEFINITIONS.md#def-brchart-ismu).

<a id="def-fliso3-ischartj"></a>
**`FLISO3.IsChartJ`** (line 80). `e` is a chart `w_{s,J}` on the subset `U(s, J)` of `𝒮`; the bijection `o` numbers the coordinates.

```lean
def FLISO3.IsChartJ : (A : CLCHART.TropAtlas) → {B : Type} → OpenPartialHomeomorph (↑A.S) (B → ℂ) → Prop :=
fun (A : CLCHART.TropAtlas) {B : Type} (e : OpenPartialHomeomorph (↑A.S) (B → ℂ)) ↦
  ∃ (s : A.V) (J : Set (A.I s)) (o : B ≃ A.I s) (w : A.X × A.X → A.I s → ℂ),
    FLISO3.IsWJ A s J w ∧
      e.source = {p : ↑A.S | ↑p ∈ FLISO3.UJ A s J} ∧ ∀ p ∈ e.source, ∀ (i : B), ↑e p i = w (↑p) (o i)
```

Uses: [`FLISO3.IsWJ`](VERIFY-DEFINITIONS.md#def-fliso3-iswj), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`FLISO3.UJ`](VERIFY-DEFINITIONS.md#def-fliso3-uj).

<a id="def-fliso3-fr"></a>
**`FLISO3.Fr`** (line 101). `f` is a frame at the point `e` over `G(s)`, and the coordinates `c` are `f ∘ G` near `s`, where `G` is lifted near `s` to the regular points near `e`.

```lean
def FLISO3.Fr : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {S : Type} →
              [TopologicalSpace S] →
                (cs : CoxeterSystem M W) →
                  F16.Bicolouring cs →
                    (S → B → ℂ) → (S → CLFOLDOPP.Orb cs) → S → ↑(CLCHART.Reg cs) → ((B → ℂ) → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {S : Type} [TopologicalSpace S]
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (c : S → B → ℂ) (G : S → CLFOLDOPP.Orb cs) (s : S)
    (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ) ↦
  G s = CLFOLDOPP.oc cs e ∧
    CLMAXI.IsFrame cs χ f e ∧
      ∀ᶠ (p : S × ↑(CLCHART.Reg cs)) in nhds (s, e), G p.1 = CLFOLDOPP.oc cs p.2 → c p.1 = f (CLFOLDOPP.vc cs ↑p.2)
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc).

<a id="def-fliso3-mv"></a>
**`FLISO3.mv`** (line 105). a complex matrix acts on the coordinates and on the frame.

```lean
def FLISO3.mv : {B : Type} → [Fintype B] → {S : Type} → Matrix B B ℂ → (S → B → ℂ) → S → B → ℂ :=
fun {B : Type} [Fintype B] {S : Type} (L : Matrix B B ℂ) (g : S → B → ℂ) (s : S) ↦ L.mulVec (g s)
```

<a id="def-fliso3-zs"></a>
**`FLISO3.zS`** (line 112). the print's coordinates `z_C(φ, ψ) = q̄_C(ψ) + i q_C(φ)` of the chart `α = (C, A)`, on the cluster stability space.

```lean
def FLISO3.zS : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → CLHALF.Idx χ → ↑(CLHALF.CS χ) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (α : CLHALF.Idx χ) (s : ↑(CLHALF.CS χ)) (i : B) ↦
  ↑(CLHALF.q (QGFan.op χ) (↑α.1) (↑(↑s).2) i) + ↑(CLHALF.q χ (↑α.1) (↑(↑s).1) i) * Complex.I
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`QGFan.op`](VERIFY-DEFINITIONS.md#def-qgfan-op), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx).

<a id="def-fliso3-cm"></a>
**`FLISO3.cM`** (line 115). a real matrix as a complex matrix.

```lean
def FLISO3.cM : {B : Type} → Matrix B B ℝ → Matrix B B ℂ :=
fun {B : Type} (N : Matrix B B ℝ) ↦ N.map Complex.ofReal
```

<a id="def-fliso3-flatz"></a>
**`FLISO3.FlatZ`** (line 118). a flat map with real frames on the open set `P` of the cluster stability space, for the real form `R`: it is continuous, and near each point `s` of `P`, for each chart `U(C, A) ∋ s`, the coordinates `z_C` are `f ∘ G` with a real frame `f` at a point `e` over `G(s)`, where `G` is lifted near `s` to the regular points near `e`.

```lean
def FLISO3.FlatZ : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) →
                  Set ↑(CLHALF.CS χ) → (↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (P : Set ↑(CLHALF.CS χ))
    (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs) ↦
  IsOpen P ∧
    ContinuousOn G P ∧
      ∀ s ∈ P,
        ∀ (α : CLHALF.Idx χ),
          ↑s ∈ CLHALF.Ut χ α →
            ∃ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
              FLISO3.Fr cs χ (FLISO3.zS χ α) G s e f ∧ ∀ (i : B), (fun (z : B → ℂ) ↦ f z i) ∈ R e
```

Uses: [`FLISO3.Fr`](VERIFY-DEFINITIONS.md#def-fliso3-fr), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso3-contz"></a>
**`FLISO3.ContZ`** (line 122). `z r`, `0 ≤ r ≤ 1`, is a continuation of germs of coordinates along the path `m`: near each `r`, for each chart `U(C, A) ∋ m(r)`, the germ `z r'` at `m(r')` is `L z_C` with one invertible real matrix `L` that does not depend on `r'`.

```lean
def FLISO3.ContZ : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                (↑unitInterval → ↑(CLHALF.CS χ)) → (↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ↑unitInterval → ↑(CLHALF.CS χ)) (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ) ↦
  ∀ (r : ↑unitInterval) (α : CLHALF.Idx χ),
    ↑(m r) ∈ CLHALF.Ut χ α →
      ∃ (L : Matrix B B ℝ),
        IsUnit L ∧ ∀ᶠ (r' : ↑unitInterval) in nhds r, z r' =ᶠ[nhds (m r')] FLISO3.mv (FLISO3.cM L) (FLISO3.zS χ α)
```

Uses: [`FLISO3.mv`](VERIFY-DEFINITIONS.md#def-fliso3-mv), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`FLISO3.cM`](VERIFY-DEFINITIONS.md#def-fliso3-cm).

<a id="def-fliso3-contf"></a>
**`FLISO3.ContF`** (line 126). `F r`, `0 ≤ r ≤ 1`, is an analytic continuation along the path `X` of regular points.

```lean
def FLISO3.ContF : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → (↑unitInterval → ↑(CLCHART.Reg cs)) → (↑unitInterval → (B → ℂ) → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (X : ↑unitInterval → ↑(CLCHART.Reg cs)) (F : ↑unitInterval → (B → ℂ) → B → ℂ) ↦
  ∀ (r : ↑unitInterval),
    AnalyticAt ℂ (F r) (CLFOLDOPP.vc cs ↑(X r)) ∧
      ∀ᶠ (r' : ↑unitInterval) in nhds r, F r' =ᶠ[nhds (CLFOLDOPP.vc cs ↑(X r'))] F r
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-fliso3-cont3"></a>
**`FLISO3.Cont3`** (line 130). the data of Lemma VI.38 (3): the lift `X` of the path `G ∘ m` that starts at `x₀`, the continuation `z` of the germ of `z_C` along `m`, and the continuation `F` of the frame `f₀` along `X`.

```lean
structure FLISO3.Cont3 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs)
  (m : ↑unitInterval → ↑(CLHALF.CS χ)) (α : CLHALF.Idx χ) (x₀ : ↑(CLCHART.Reg cs)) (f₀ : (B → ℂ) → B → ℂ)
  (X : ↑unitInterval → ↑(CLCHART.Reg cs)) (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ)
  (F : ↑unitInterval → (B → ℂ) → B → ℂ) : Prop
number of parameters: 17
fields:
  FLISO3.Cont3.lift_cont : Continuous X
  FLISO3.Cont3.lift_start : X 0 = x₀
  FLISO3.Cont3.lift_over : ∀ (r : ↑unitInterval), G (m r) = CLFOLDOPP.oc cs (X r)
  FLISO3.Cont3.germ : FLISO3.ContZ χ m z
  FLISO3.Cont3.germ_start : z 0 =ᶠ[nhds (m 0)] FLISO3.zS χ α
  FLISO3.Cont3.frame : FLISO3.ContF cs X F
  FLISO3.Cont3.frame_start : F 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑x₀)] f₀
constructor:
  FLISO3.Cont3.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs}
    {m : ↑unitInterval → ↑(CLHALF.CS χ)} {α : CLHALF.Idx χ} {x₀ : ↑(CLCHART.Reg cs)} {f₀ : (B → ℂ) → B → ℂ}
    {X : ↑unitInterval → ↑(CLCHART.Reg cs)} {z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ}
    {F : ↑unitInterval → (B → ℂ) → B → ℂ} (lift_cont : Continuous X) (lift_start : X 0 = x₀)
    (lift_over : ∀ (r : ↑unitInterval), G (m r) = CLFOLDOPP.oc cs (X r)) (germ : FLISO3.ContZ χ m z)
    (germ_start : z 0 =ᶠ[nhds (m 0)] FLISO3.zS χ α) (frame : FLISO3.ContF cs X F)
    (frame_start : F 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑x₀)] f₀) : FLISO3.Cont3 cs χ G m α x₀ f₀ X z F
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO3.ContF`](VERIFY-DEFINITIONS.md#def-fliso3-contf), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`FLISO3.ContZ`](VERIFY-DEFINITIONS.md#def-fliso3-contz).

<a id="def-fliso3-rt"></a>
**`FLISO3.RT`** (line 141). the product of the right half planes, `ℂ^C_→`.

```lean
def FLISO3.RT : (B : Type) → Set (B → ℂ) :=
fun (B : Type) ↦ {z : B → ℂ | ∀ (i : B), 0 < (z i).re}
```

<a id="def-fliso3-tubes"></a>
**`FLISO3.Tubes`** (line 144). the maps `G_C` of the print on the tubes `ℂ^C_→`, one for each cluster list `c`: `V c z` is the place of the framed point `G_C(z)`.

```lean
structure FLISO3.Tubes {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ))
  (V : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs) : Prop
number of parameters: 11
fields:
  FLISO3.Tubes.cont : ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ContinuousOn (V c) (FLISO3.RT B)
  FLISO3.Tubes.flat : ∀ (c : B → B →₀ ℝ),
      FANCHAR.Lists χ c →
        ∀ z ∈ FLISO3.RT B,
          ∃ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
            FLISO3.Fr cs χ id (V c) z e f ∧ ∀ (i : B), (fun (y : B → ℂ) ↦ f y i) ∈ R e
  FLISO3.Tubes.wall : ∀ (c c' : B → B →₀ ℝ) (x : B),
      CLJUMP.IsFlipAt χ c c' x →
        ∀ (z : B → ℂ),
          (z x).re = 0 →
            0 < (z x).im →
              (∀ (e : B), e ≠ x → 0 < (z e).re) →
                ∃ (o : CLFOLDOPP.Orb cs),
                  Filter.Tendsto (V c) (nhdsWithin z (FLISO3.RT B)) (nhds o) ∧
                    Filter.Tendsto (V c') (nhdsWithin ((FLISO3.cM (CLHALF.Gm cs χ c' c)).mulVec z) (FLISO3.RT B))
                      (nhds o)
  FLISO3.Tubes.perm : ∀ (c : B → B →₀ ℝ),
      FANCHAR.Lists χ c → ∀ (e : Equiv.Perm B), ∀ z ∈ FLISO3.RT B, V (c ∘ ⇑e) (z ∘ ⇑e) = V c z
constructor:
  FLISO3.Tubes.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)}
    {V : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs}
    (cont : ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ContinuousOn (V c) (FLISO3.RT B))
    (flat :
      ∀ (c : B → B →₀ ℝ),
        FANCHAR.Lists χ c →
          ∀ z ∈ FLISO3.RT B,
            ∃ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
              FLISO3.Fr cs χ id (V c) z e f ∧ ∀ (i : B), (fun (y : B → ℂ) ↦ f y i) ∈ R e)
    (wall :
      ∀ (c c' : B → B →₀ ℝ) (x : B),
        CLJUMP.IsFlipAt χ c c' x →
          ∀ (z : B → ℂ),
            (z x).re = 0 →
              0 < (z x).im →
                (∀ (e : B), e ≠ x → 0 < (z e).re) →
                  ∃ (o : CLFOLDOPP.Orb cs),
                    Filter.Tendsto (V c) (nhdsWithin z (FLISO3.RT B)) (nhds o) ∧
                      Filter.Tendsto (V c') (nhdsWithin ((FLISO3.cM (CLHALF.Gm cs χ c' c)).mulVec z) (FLISO3.RT B))
                        (nhds o))
    (perm :
      ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ∀ (e : Equiv.Perm B), ∀ z ∈ FLISO3.RT B, V (c ∘ ⇑e) (z ∘ ⇑e) = V c z) :
    FLISO3.Tubes cs χ R V
```

Uses: [`FLISO3.RT`](VERIFY-DEFINITIONS.md#def-fliso3-rt), [`FLISO3.Fr`](VERIFY-DEFINITIONS.md#def-fliso3-fr), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLHALF.Gm`](VERIFY-DEFINITIONS.md#def-clhalf-gm), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`FLISO3.cM`](VERIFY-DEFINITIONS.md#def-fliso3-cm).

<a id="def-fliso3-vals"></a>
**`FLISO3.Vals`** (line 156). `G` has the values of the maps `G_C` on the sets `U(C, C)`.

```lean
def FLISO3.Vals : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                ((B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs) → (↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (V : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs) (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs) ↦
  ∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (s : ↑(CLHALF.CS χ)),
    ↑s ∈ CLHALF.Ut χ (⟨c, hc⟩, Finset.univ) → G s = V c (FLISO3.zS χ (⟨c, hc⟩, Finset.univ) s)
```

Uses: [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-fliso3-po"></a>
**`FLISO3.pO`** (line 160). the functions `p^O_j` of the print, for `p_j = s_j p j`: `p^O_i = p_i` for `i ∈ I_0` (colour `false`) and `p^O_k = i p_k` for `k ∈ I_1` (colour `true`).

```lean
def FLISO3.pO : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → (B → (B → ℂ) → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (s : B → ℝ)
    (p : B → (B → ℂ) → ℂ) (z : B → ℂ) (j : B) ↦
  (if χ.colour j = true then Complex.I else 1) * (↑(s j) * p j z)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fliso3-start"></a>
**`FLISO3.Start`** (line 163). the start value of the print: `G_O(p^O(e^{-iε} x)) = [e^{-iε} x, p^O]` for `x` in the open chamber `V_+` and `0 < ε < π/(h+2)`.

```lean
def FLISO3.Start : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℝ) → ((B → ℂ) → CLFOLDOPP.Orb cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (s : B → ℝ) (V₀ : (B → ℂ) → CLFOLDOPP.Orb cs) ↦
  ∀ x ∈ OBEDGE.oCh M,
    ∀ ε ∈ Set.Ioo 0 (Real.pi / (↑χ.order + 2)),
      ∀ (e : ↑(CLCHART.Reg cs)),
        CLFOLDOPP.vc cs ↑e = Complex.exp (-(↑ε * Complex.I)) • OBEDGE.re2c x →
          FLISO3.Fr cs χ id V₀ (FLISO3.pO χ s p (CLFOLDOPP.vc cs ↑e)) e (FLISO3.pO χ s p)
```

Uses: [`FLISO3.Fr`](VERIFY-DEFINITIONS.md#def-fliso3-fr), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO3.pO`](VERIFY-DEFINITIONS.md#def-fliso3-po), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso3-mr"></a>
**`FLISO3.MR`** (line 167). the real form of the print: `M_R(x)` is the real span of the `p^O_j` on the tube `V_+ + iV`, and it is continued to all regular points.

```lean
def FLISO3.MR : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) ↦
  CLHREAL.RF cs (QGFan.op χ) p
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`QGFan.op`](VERIFY-DEFINITIONS.md#def-qgfan-op), [`CLHREAL.RF`](VERIFY-DEFINITIONS.md#def-clhreal-rf), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-fliso3-norm"></a>
**`FLISO3.Norm`** (line 170). the printed normalisation of the `p_j` (Proposition VI.13): with `p_j = s_j p j` the half turn at the wall `j` adds `i Γ_jk p_j` to `p_k`, `Γ_jk = 2 cos(π/m_jk)`.

```lean
def FLISO3.Norm : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (s : B → ℝ) ↦
  (∀ (j : B), 0 < s j) ∧
    ∃ (d : B → B → ℝ),
      CLBELT.HalfNum cs χ p d ∧ ∀ (j k : B), j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / ↑(M.M j k)) * s j
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLBELT.HalfNum`](VERIFY-DEFINITIONS.md#def-clbelt-halfnum).

<a id="def-fliso3-qk"></a>
**`FLISO3.Qk`** (line 179). 

```lean
def FLISO3.Qk : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → B → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (k : B) ↦
  {y : CLCHART.VC cs |
    (∀ b ∈ F16.positiveRoots cs, b ≠ F16.simpleRoot k → 0 < (CLSHEET.ro cs b) y) ∧
      ∀ (r : ℝ),
        0 ≤ r →
          ↑((CLSHEET.ro cs (F16.simpleRoot k)) y) + ↑((CLSHEET.io cs (F16.simpleRoot k)) y) * Complex.I ≠
            -(Complex.I * ↑r)}
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLSHEET.ro`](VERIFY-DEFINITIONS.md#def-clsheet-ro), [`CLSHEET.io`](VERIFY-DEFINITIONS.md#def-clsheet-io), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-fliso3-hc"></a>
**`FLISO3.hc`** (line 185). the class in the fundamental group of the orbit space of a path from `e` to `g e`.

```lean
def FLISO3.hc : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (e : ↑(CLCHART.Reg cs)) →
                (g : W) → Path e (g • e) → FundamentalGroup (CLFOLDOPP.Orb cs) (CLFOLDOPP.oc cs e) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (e : ↑(CLCHART.Reg cs)) (g : W) (γ : Path e (g • e)) ↦
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.map ⋯).cast ⋯ ⋯))
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso3-s-dict"></a>
**`FLISO3.S_dict`** (line 195). (a) `z_C = q̄_C(ψ) + i q_C(φ) = i conj w_C`; (b) `Gm c' c` is the matrix `G^{C'C}`; (c) the numbers `exB c x e = B^C_xe` are those of formula (10.3); (d) a frame is a family of germs of solutions of formula (10.14) that is a basis of the space of these germs; (e) `q̄_C` is the map `q_C` of the other colouring, and the numbers `K` are the numbers `G` of the other colouring.

```lean
def FLISO3.S_dict : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (β : Finset B) (K : B → VIII10A.Lbl cs → ℝ),
      FLISO3.IsK χ c K →
        ∀ (s : ↑(CLHALF.CS χ)) (i : B),
          FLISO3.zS χ (⟨c, hc⟩, β) s i = ↑(FLISO3.qbar K (↑(↑s).2) i) + ↑(CLHALF.q χ c (↑(↑s).1) i) * Complex.I ∧
            FLISO3.zS χ (⟨c, hc⟩, β) s i = Complex.I * (starRingEnd ℂ) (FLISO3.wC χ c K (↑s) i)) ∧
    (∀ (c c' : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c),
        FANCHAR.Lists χ c' →
          ∀ (G : B → VIII10A.Lbl cs → ℝ),
            VIII10A.IsG χ c' G → ∀ (i j : B), CLHALF.Gm cs χ c' c i j = G i (CLHALF.lab hc j)) ∧
      (∀ (c c' : B → B →₀ ℝ) (x : B),
          CLJUMP.IsFlipAt χ c c' x →
            ∀ (φ : ↑(VIII10A.TT χ)),
              CLHALF.q χ c' (↑φ) x = -CLHALF.q χ c (↑φ) x ∧
                ∀ (e : B),
                  e ≠ x →
                    (0 ≤ CLHALF.q χ c (↑φ) x →
                        CLHALF.q χ c' (↑φ) e = CLHALF.q χ c (↑φ) e + max (FLISO3.exB χ c x e) 0 * CLHALF.q χ c (↑φ) x) ∧
                      (CLHALF.q χ c (↑φ) x ≤ 0 →
                        CLHALF.q χ c' (↑φ) e =
                          CLHALF.q χ c (↑φ) e + max (-FLISO3.exB χ c x e) 0 * CLHALF.q χ c (↑φ) x)) ∧
        (∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
            CLMAXI.IsFrame cs χ f e ↔
              (∀ (i : B), FLISO3.IsSolP cs χ (fun (z : B → ℂ) ↦ f z i) (CLFOLDOPP.vc cs ↑e)) ∧
                (LinearIndependent ℂ fun (i : B) ↦ ↑fun (z : B → ℂ) ↦ f z i) ∧
                  ↑(Submodule.span ℂ (Set.range fun (i : B) ↦ ↑fun (z : B → ℂ) ↦ f z i)) =
                    FLISO3.SolGerms cs χ (CLFOLDOPP.vc cs ↑e)) ∧
          ∀ (c : B → B →₀ ℝ),
            FANCHAR.Lists χ c →
              ∀ (K : B → VIII10A.Lbl cs → ℝ),
                (FLISO3.IsK χ c K ↔ VIII10A.IsG (QGFan.op χ) c K) ∧
                  (FLISO3.IsK χ c K →
                    ∀ (ψ : VIII10A.Lbl cs → ℝ) (i : B), FLISO3.qbar K ψ i = CLHALF.q (QGFan.op χ) c ψ i)
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`FLISO3.SolGerms`](VERIFY-DEFINITIONS.md#def-fliso3-solgerms), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`FLISO3.exB`](VERIFY-DEFINITIONS.md#def-fliso3-exb), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`QGFan.op`](VERIFY-DEFINITIONS.md#def-qgfan-op), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO3.IsSolP`](VERIFY-DEFINITIONS.md#def-fliso3-issolp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Gm`](VERIFY-DEFINITIONS.md#def-clhalf-gm), [`FLISO3.qbar`](VERIFY-DEFINITIONS.md#def-fliso3-qbar), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso3-s-charts"></a>
**`FLISO3.S_charts`** (line 208). Lemma 10.8. First line: the numbers `K_ab` are well defined.

```lean
def FLISO3.S_charts : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ((∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ∃! K : B → VIII10A.Lbl cs → ℝ, FLISO3.IsK χ c K) ∧
      ∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (K : B → VIII10A.Lbl cs → ℝ),
        FLISO3.IsK χ c K →
          ((IsHomeomorph fun (ψ : ↑(VIII10A.TT χ)) ↦ FLISO3.qbar K ↑ψ) ∧
              IsHomeomorph (FLISO3.wC χ c K) ∧ ∀ (β : Finset B), IsOpen (FLISO3.UA χ hc β)) ∧
            (∀ (β : Finset B),
                ∀ z ∈ FLISO3.UA χ hc β,
                  ∀ (d : B → B →₀ ℝ) (hd : FANCHAR.Lists χ d),
                    (∀ (b : VIII10A.Lbl cs), ↑z.2 b ≠ 0 → ∃ (j : B), d j = ↑b) →
                      ∀ (G : B → VIII10A.Lbl cs → ℝ),
                        VIII10A.IsG χ d G →
                          (∀ (j : B),
                              ↑(CLHALF.q χ d (↑z.1) j) + ↑(CLHALF.q χ d (↑z.2) j) * Complex.I =
                                ∑ i : B, ↑(G j (CLHALF.lab hc i)) * FLISO3.wC χ c K z i) ∧
                            (∀ (j : B), CLHALF.q χ d (↑z.2) j = ↑z.2 (CLHALF.lab hd j)) ∧
                              IsUnit (Matrix.of fun (j i : B) ↦ G j (CLHALF.lab hc i))) ∧
              (∀ (β : Finset B) (c' : B → B →₀ ℝ) (hc' : FANCHAR.Lists χ c') (β' : Finset B)
                  (K' : B → VIII10A.Lbl cs → ℝ),
                  FLISO3.IsK χ c' K' →
                    ∀ z ∈ FLISO3.UA χ hc β ∩ FLISO3.UA χ hc' β',
                      ∃ (N : Matrix B B ℝ),
                        IsUnit N ∧
                          ∀ᶠ (z' : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) in nhds z,
                            FLISO3.wC χ c' K' z' = (N.map Complex.ofReal).mulVec (FLISO3.wC χ c K z')) ∧
                ∀ (ψ : ↑(VIII10A.TT χ)),
                  (∀ (b : VIII10A.Lbl cs), ↑ψ b ≠ 0 → ∃ (i : B), c i = ↑b) →
                    ∀ (i : B),
                      FLISO3.qbar K (↑ψ) i = ↑ψ (CLHALF.lab hc i) ∧ CLHALF.q χ c (↑ψ) i = ↑ψ (CLHALF.lab hc i)) ∧
    ∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
      z ∈ CLHALF.CS χ ↔ ∃ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (β : Finset B), z ∈ FLISO3.UA χ hc β
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua), [`FLISO3.qbar`](VERIFY-DEFINITIONS.md#def-fliso3-qbar), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso3-s-br"></a>
**`FLISO3.S_BR`** (line 221). Proposition 10.10, for each exchange graph `A` that belongs to `W`.

```lean
def FLISO3.S_BR : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.IsIrreducible M → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) ↦
  ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀),
    (∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j) →
      (∃ (T : ↑(VIII10A.TT χ) ≃ₜ A.X),
          JOIN68.IsTheta cs χ A s₀ o₀ T ∧
            (∀ (T' : ↑(VIII10A.TT χ) ≃ₜ A.X), JOIN68.IsTheta cs χ A s₀ o₀ T' → T' = T) ∧
              (∀ (s : A.V),
                  ∃ (c : B → B →₀ ℝ) (o : B ≃ A.I s),
                    FANCHAR.Lists χ c ∧ ∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s (o i) = CLHALF.q χ c (↑φ) i) ∧
                (∀ (c : B → B →₀ ℝ),
                    FANCHAR.Lists χ c →
                      ∃ (s : A.V) (o : B ≃ A.I s),
                        ∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s (o i) = CLHALF.q χ c (↑φ) i) ∧
                  (∀ (s : A.V) (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (o : B ≃ A.I s),
                      (∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s (o i) = CLHALF.q χ c (↑φ) i) →
                        ∀ (β : Finset B),
                          (fun (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) ↦ (T z.1, T z.2)) '' FLISO3.UA χ hc β =
                              FLISO3.UJ A s (⇑o '' ↑β) ∧
                            (∃ (w : A.X × A.X → A.I s → ℂ), FLISO3.IsWJ A s (⇑o '' ↑β) w) ∧
                              ∀ (w : A.X × A.X → A.I s → ℂ),
                                FLISO3.IsWJ A s (⇑o '' ↑β) w →
                                  (∀ (w' : A.X × A.X → A.I s → ℂ),
                                      FLISO3.IsWJ A s (⇑o '' ↑β) w' → Set.EqOn w w' (FLISO3.UJ A s (⇑o '' ↑β))) ∧
                                    ContinuousOn w (FLISO3.UJ A s (⇑o '' ↑β)) ∧
                                      ∀ (K : B → VIII10A.Lbl cs → ℝ),
                                        FLISO3.IsK χ c K →
                                          ∀ z ∈ FLISO3.UA χ hc β,
                                            ∀ (i : B), w (T z.1, T z.2) (o i) = FLISO3.wC χ c K z i) ∧
                    (∀ (s : A.V) (J : Set (A.I s)) (o : B ≃ A.I s),
                        ∃ (e : OpenPartialHomeomorph (↑A.S) (B → ℂ)),
                          FLISO3.IsChartJ A e ∧
                            Subtype.val '' e.source = FLISO3.UJ A s J ∧
                              ∀ (w : A.X × A.X → A.I s → ℂ),
                                FLISO3.IsWJ A s J w → ∀ p ∈ e.source, ∀ (i : B), ↑e p i = w (↑p) (o i)) ∧
                      (∃ (c : ChartedSpace (B → ℂ) ↑A.S),
                          ChartedSpace.atlas = {e : OpenPartialHomeomorph (↑A.S) (B → ℂ) | FLISO3.IsChartJ A e}) ∧
                        ∀ (c : ChartedSpace (B → ℂ) ↑A.S),
                          ChartedSpace.atlas = {e : OpenPartialHomeomorph (↑A.S) (B → ℂ) | FLISO3.IsChartJ A e} →
                            IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ↑A.S ∧
                              ∃ (Θ :
                                Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ))
                                  ↑(CLHALF.CS χ) ↑A.S ⊤),
                                ∀ (z : ↑(CLHALF.CS χ)), ↑(Θ z) = (T (↑z).1, T (↑z).2)) ∧
        ∀ (e : OpenPartialHomeomorph (↑A.S) (B → ℂ)), FLISO3.IsChartJ A e ↔ BRCHART.IsChart A e
```

Uses: [`JOIN68.IsTheta`](VERIFY-DEFINITIONS.md#def-join68-istheta), [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`FLISO3.IsWJ`](VERIFY-DEFINITIONS.md#def-fliso3-iswj), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLMFD.sCharted`](VERIFY-DEFINITIONS.md#def-clmfd-scharted), [`FLISO3.IsChartJ`](VERIFY-DEFINITIONS.md#def-fliso3-ischartj), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`BRCHART.IsChart`](VERIFY-DEFINITIONS.md#def-brchart-ischart), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO3.UJ`](VERIFY-DEFINITIONS.md#def-fliso3-uj), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua).

<a id="def-fliso3-s-hol"></a>
**`FLISO3.S_hol`** (line 240). Theorem 10.9.

```lean
def FLISO3.S_hol : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.IsIrreducible M → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) ↦
  (IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ↑(CLHALF.CS χ) ∧
      T2Space ↑(CLHALF.CS χ) ∧
        SecondCountableTopology ↑(CLHALF.CS χ) ∧
          Module.finrank ℂ (B → ℂ) = Fintype.card B ∧
            (∀ e ∈ atlas (B → ℂ) ↑(CLHALF.CS χ),
                ∃ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (β : Finset B),
                  e.source = {s : ↑(CLHALF.CS χ) | ↑s ∈ FLISO3.UA χ hc β} ∧
                    ∀ (K : B → VIII10A.Lbl cs → ℝ),
                      FLISO3.IsK χ c K → ∀ (s : ↑(CLHALF.CS χ)), ↑e s = FLISO3.wC χ c K ↑s) ∧
              ∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (β : Finset B),
                ∃ e ∈ atlas (B → ℂ) ↑(CLHALF.CS χ),
                  e.source = {s : ↑(CLHALF.CS χ) | ↑s ∈ FLISO3.UA χ hc β} ∧
                    ∀ (K : B → VIII10A.Lbl cs → ℝ),
                      FLISO3.IsK χ c K → ∀ (s : ↑(CLHALF.CS χ)), ↑e s = FLISO3.wC χ c K ↑s) ∧
    ∃ (Ψ :
      Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) (CLFOLDOPP.Orb cs) ↑(CLHALF.CS χ)
        ⊤),
      ((IsLocalDiffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤
            fun (e : ↑(CLCHART.Reg cs)) ↦ Ψ (CLFOLDOPP.oc cs e)) ∧
          (∀ (e : ↑(CLCHART.Reg cs)) (g : W), g • e = e → g = 1) ∧
            IsQuotientCoveringMap (fun (e : ↑(CLCHART.Reg cs)) ↦ Ψ (CLFOLDOPP.oc cs e)) W ∧
              ∀ (y : CLFOLDOPP.Orb cs),
                Function.Bijective ⇑(FundamentalGroup.map { toFun := ⇑Ψ, continuous_toFun := ⋯ } y)) ∧
        (∀ (x : ↑(CLCHART.Reg cs)) (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (β : Finset B)
            (K : B → VIII10A.Lbl cs → ℝ),
            FLISO3.IsK χ c K →
              ↑(Ψ (CLFOLDOPP.oc cs x)) ∈ FLISO3.UA χ hc β →
                ∃ (p : B → (B → ℂ) → ℂ),
                  (∀ᶠ (x' : ↑(CLCHART.Reg cs)) in nhds x,
                      ∀ (i : B), FLISO3.wC χ c K (↑(Ψ (CLFOLDOPP.oc cs x'))) i = p i (CLFOLDOPP.vc cs ↑x')) ∧
                    (LinearIndependent ℂ fun (i : B) ↦ ↑(p i)) ∧
                      ↑(Submodule.span ℂ (Set.range fun (i : B) ↦ ↑(p i))) =
                        FLISO3.SolGerms cs χ (CLFOLDOPP.vc cs ↑x)) ∧
          ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀),
            (∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j) →
              ∀ (T : ↑(VIII10A.TT χ) ≃ₜ A.X),
                JOIN68.IsTheta cs χ A s₀ o₀ T →
                  ∀ (c : ChartedSpace (B → ℂ) ↑A.S),
                    ChartedSpace.atlas = {e : OpenPartialHomeomorph (↑A.S) (B → ℂ) | FLISO3.IsChartJ A e} →
                      ∃ (Ω :
                        Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) (CLFOLDOPP.Orb cs)
                          ↑A.S ⊤),
                        ∀ (x : CLFOLDOPP.Orb cs), ↑(Ω x) = (T (↑(Ψ x)).1, T (↑(Ψ x)).2)
```

Uses: [`JOIN68.IsTheta`](VERIFY-DEFINITIONS.md#def-join68-istheta), [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`FLISO3.SolGerms`](VERIFY-DEFINITIONS.md#def-fliso3-solgerms), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLMFD.sCharted`](VERIFY-DEFINITIONS.md#def-clmfd-scharted), [`FLISO3.IsChartJ`](VERIFY-DEFINITIONS.md#def-fliso3-ischartj), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso3-s-gen"></a>
**`FLISO3.S_gen`** (line 257). Proposition VI.14.

```lean
def FLISO3.S_gen : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (x : B →₀ ℝ),
    CLSHEET.IsCh M x →
      ∀ (e : ↑(CLCHART.Reg cs)),
        ↑e = (CLCHART.toVC cs) (x, 0) →
          (∀ (k : B),
              (∃ (γ : Path e (cs.simple k • e)), ∀ (t : ↑unitInterval), ↑(γ t) ∈ FLISO3.Qk cs k) ∧
                ∀ (γ γ' : Path e (cs.simple k • e)),
                  (∀ (t : ↑unitInterval), ↑(γ t) ∈ FLISO3.Qk cs k) →
                    (∀ (t : ↑unitInterval), ↑(γ' t) ∈ FLISO3.Qk cs k) →
                      FLISO3.hc cs e (cs.simple k) γ = FLISO3.hc cs e (cs.simple k) γ') ∧
            ∀ (γ : (k : B) → Path e (cs.simple k • e)),
              (∀ (k : B) (t : ↑unitInterval), ↑((γ k) t) ∈ FLISO3.Qk cs k) →
                Subgroup.closure (Set.range fun (k : B) ↦ FLISO3.hc cs e (cs.simple k) (γ k)) = ⊤
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLSHEET.IsCh`](VERIFY-DEFINITIONS.md#def-clsheet-isch), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc), [`FLISO3.hc`](VERIFY-DEFINITIONS.md#def-fliso3-hc), [`FLISO3.Qk`](VERIFY-DEFINITIONS.md#def-fliso3-qk), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso3-s-rows"></a>
**`FLISO3.S_rows`** (line 264). Lemma VI.40; the entry `B^C_xx` is `0` in the print, so `e ≠ x`.

```lean
def FLISO3.S_rows : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  2 ≤ Fintype.card B → ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ∀ (x : B), ∃ (e : B), e ≠ x ∧ FLISO3.exB χ c x e ≠ 0
```

Uses: [`FLISO3.exB`](VERIFY-DEFINITIONS.md#def-fliso3-exb), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fliso3-s-flat"></a>
**`FLISO3.S_flat`** (line 268). Lemma VI.38, parts (1), (2), (3), (4), for each real form `R`.

```lean
def FLISO3.S_flat : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
    CLMAXI.IsRealForm cs χ R →
      (∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (N : Set (B → ℂ)),
          IsOpen N →
            ∀ (Γ : (B → ℂ) → CLFOLDOPP.Orb cs),
              ContinuousOn Γ N →
                (∀ w ∈ N,
                    ∃ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
                      FLISO3.Fr cs χ id Γ w e f ∧ ∀ (i : B), (fun (z : B → ℂ) ↦ f z i) ∈ R e) →
                  FLISO3.FlatZ cs χ R
                    {s : ↑(CLHALF.CS χ) |
                      (∃ (β : Finset B), ↑s ∈ CLHALF.Ut χ (⟨c, hc⟩, β)) ∧ FLISO3.zS χ (⟨c, hc⟩, ∅) s ∈ N}
                    fun (s : ↑(CLHALF.CS χ)) ↦ Γ (FLISO3.zS χ (⟨c, hc⟩, ∅) s)) ∧
        ∀ (P : Set ↑(CLHALF.CS χ)) (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
          FLISO3.FlatZ cs χ R P G →
            (∀ (G' : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
                FLISO3.FlatZ cs χ R P G' →
                  IsPreconnected P →
                    ∀ (V : Set ↑(CLHALF.CS χ)), IsOpen V → V ⊆ P → V.Nonempty → Set.EqOn G G' V → Set.EqOn G G' P) ∧
              ∀ (m : ↑unitInterval → ↑(CLHALF.CS χ)),
                Continuous m →
                  (∀ (r : ↑unitInterval), m r ∈ P) →
                    (∀ (α : CLHALF.Idx χ),
                        ↑(m 0) ∈ CLHALF.Ut χ α →
                          ∀ (x₀ : ↑(CLCHART.Reg cs)) (f₀ : (B → ℂ) → B → ℂ),
                            FLISO3.Fr cs χ (FLISO3.zS χ α) G (m 0) x₀ f₀ →
                              (∃ (X : ↑unitInterval → ↑(CLCHART.Reg cs)) (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ) (F
                                  : ↑unitInterval → (B → ℂ) → B → ℂ), FLISO3.Cont3 cs χ G m α x₀ f₀ X z F) ∧
                                ∀ (X : ↑unitInterval → ↑(CLCHART.Reg cs)) (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ)
                                  (F : ↑unitInterval → (B → ℂ) → B → ℂ),
                                  FLISO3.Cont3 cs χ G m α x₀ f₀ X z F →
                                    ∀ (r : ↑unitInterval),
                                      FLISO3.Fr cs χ (z r) G (m r) (X r) (F r) ∧
                                        (∀ (i : B), (fun (y : B → ℂ) ↦ F r y i) ∈ R (X r)) ∧
                                          F r (CLFOLDOPP.vc cs ↑(X r)) = z r (m r)) ∧
                      ∀ (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ),
                        FLISO3.ContZ χ m z →
                          ∀ (U : Set (CLFOLDOPP.Orb cs)),
                            IsOpen U →
                              ∀ (q : CLFOLDOPP.Orb cs → B → ℂ),
                                Set.InjOn q U →
                                  (∀ u ∈ U,
                                      ∃ (e : ↑(CLCHART.Reg cs)) (g : (B → ℂ) → B → ℂ),
                                        CLFOLDOPP.oc cs e = u ∧
                                          CLMAXI.IsFrame cs χ g e ∧
                                            ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e,
                                              q (CLFOLDOPP.oc cs e') = g (CLFOLDOPP.vc cs ↑e')) →
                                    ∀ (Λ : Matrix B B ℂ),
                                      IsUnit Λ →
                                        G (m 0) ∈ U →
                                          (fun (s : ↑(CLHALF.CS χ)) ↦ q (G s)) =ᶠ[nhds (m 0)] FLISO3.mv Λ (z 0) →
                                            (∀ (r : ↑unitInterval), Λ.mulVec (z r (m r)) ∈ q '' U) →
                                              ∀ (r : ↑unitInterval),
                                                G (m r) ∈ U ∧
                                                  (fun (s : ↑(CLHALF.CS χ)) ↦ q (G s)) =ᶠ[nhds (m r)] FLISO3.mv Λ (z r)
```

Uses: [`FLISO3.mv`](VERIFY-DEFINITIONS.md#def-fliso3-mv), [`FLISO3.Fr`](VERIFY-DEFINITIONS.md#def-fliso3-fr), [`FLISO3.FlatZ`](VERIFY-DEFINITIONS.md#def-fliso3-flatz), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.Cont3`](VERIFY-DEFINITIONS.md#def-fliso3-cont3), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLMAXI.IsRealForm`](VERIFY-DEFINITIONS.md#def-clmaxi-isrealform), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`FLISO3.ContZ`](VERIFY-DEFINITIONS.md#def-fliso3-contz), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso3-s-glue"></a>
**`FLISO3.S_glue`** (line 284). Proposition VI.39, for the maps `G_C` (the family `V`).

```lean
def FLISO3.S_glue : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
    CLMAXI.IsRealForm cs χ R →
      ∀ (V : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs),
        FLISO3.Tubes cs χ R V →
          ∃! G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs, FLISO3.FlatZ cs χ R Set.univ G ∧ FLISO3.Vals χ V G
```

Uses: [`FLISO3.FlatZ`](VERIFY-DEFINITIONS.md#def-fliso3-flatz), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO3.Tubes`](VERIFY-DEFINITIONS.md#def-fliso3-tubes), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO3.Vals`](VERIFY-DEFINITIONS.md#def-fliso3-vals), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLMAXI.IsRealForm`](VERIFY-DEFINITIONS.md#def-clmaxi-isrealform).

<a id="def-fliso3-s-loop"></a>
**`FLISO3.S_loop`** (line 288). Lemma VI.41: the path, the continued germ on it (it exists, and each continued germ has the printed values and the printed end), and the second part for `n ≥ 2`.

```lean
def FLISO3.S_loop : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (c c' : B → B →₀ ℝ) (x : B) (hf : CLJUMP.IsFlipAt χ c c' x) (s₀ : ↑(CLHALF.CS χ)),
    ↑s₀ ∈ CLHALF.Ut χ (⟨c, ⋯⟩, Finset.univ) →
      ∀ (r ς : ℝ),
        0 < r →
          ς ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
            FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) s₀ x = ↑r * Complex.exp (↑ς * Complex.I) →
              (∀ (e : B), e ≠ x → r * (1 + |FLISO3.exB χ c x e|) < (FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) s₀ e).re) →
                ∃ (ℓ : ↑unitInterval → ↑(CLHALF.CS χ)),
                  Continuous ℓ ∧
                    ℓ 0 = s₀ ∧
                      ℓ 1 = s₀ ∧
                        (∀ (t : ↑unitInterval),
                            ↑(ℓ t) ∈ CLHALF.Ut χ (⟨c, ⋯⟩, Finset.univ) ∨
                              ↑(ℓ t) ∈ CLHALF.Ut χ (⟨c', ⋯⟩, Finset.univ) ∨
                                ∀ (b : VIII10A.Lbl cs), ↑(↑(ℓ t)).2 b ≠ 0 ↔ ∃ (e : B), e ≠ x ∧ c e = ↑b) ∧
                          (∃ (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ),
                              FLISO3.ContZ χ ℓ z ∧ z 0 =ᶠ[nhds s₀] FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ)) ∧
                            (∀ (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ),
                                FLISO3.ContZ χ ℓ z →
                                  z 0 =ᶠ[nhds s₀] FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) →
                                    (∃ r₁ ∈ Set.Ioo 0 1,
                                        (∀ (t : ↑unitInterval),
                                            ↑t ≤ r₁ →
                                              z t (ℓ t) x =
                                                  ↑r * Complex.exp (↑(ς + 2 * Real.pi * (↑t / r₁)) * Complex.I) ∧
                                                ∀ (e : B),
                                                  e ≠ x → z t (ℓ t) e = FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) s₀ e) ∧
                                          ∀ (t : ↑unitInterval),
                                            r₁ ≤ ↑t →
                                              z t (ℓ t) x = ↑r * Complex.exp (↑ς * Complex.I) ∧
                                                ∀ (e : B),
                                                  e ≠ x →
                                                    ‖z t (ℓ t) e - FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) s₀ e‖ ≤
                                                      |FLISO3.exB χ c x e| * r) ∧
                                      ∀ᶠ (s : ↑(CLHALF.CS χ)) in nhds s₀,
                                        z 1 s x = FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) s x ∧
                                          ∀ (e : B),
                                            e ≠ x →
                                              z 1 s e =
                                                FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) s e -
                                                  ↑(FLISO3.exB χ c x e) * FLISO3.zS χ (⟨c, ⋯⟩, Finset.univ) s x) ∧
                              (2 ≤ Fintype.card B →
                                ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (P : Set ↑(CLHALF.CS χ))
                                  (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
                                  FLISO3.FlatZ cs χ R P G →
                                    (∀ (t : ↑unitInterval), ℓ t ∈ P) →
                                      ¬∃ (U : Set (CLFOLDOPP.Orb cs)) (q : CLFOLDOPP.Orb cs → B → ℂ),
                                          IsOpen U ∧
                                            Set.InjOn q U ∧
                                              (∀ u ∈ U,
                                                  ∃ (e : ↑(CLCHART.Reg cs)) (g : (B → ℂ) → B → ℂ),
                                                    CLFOLDOPP.oc cs e = u ∧
                                                      CLMAXI.IsFrame cs χ g e ∧
                                                        ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e,
                                                          q (CLFOLDOPP.oc cs e') = g (CLFOLDOPP.vc cs ↑e')) ∧
                                                ∀ (t : ↑unitInterval), G (ℓ t) ∈ U)
```

Uses: [`FLISO3.FlatZ`](VERIFY-DEFINITIONS.md#def-fliso3-flatz), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`FLISO3.exB`](VERIFY-DEFINITIONS.md#def-fliso3-exb), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO3.ContZ`](VERIFY-DEFINITIONS.md#def-fliso3-contz), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso3-s-sheet"></a>
**`FLISO3.S_sheet`** (line 303). Theorem VI.43, with the data of the print: `p` = the edge functions `p_j` before the choice of the positive factors `s_j`, `Norm` = the printed choice of the factors, `MR` = the printed real form, `V` = the maps `G_C`.

```lean
def FLISO3.S_sheet : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  2 ≤ Fintype.card B →
    (∃ (ϖ : B → B →₀ ℝ), F74.IsFundamentalWeights M ϖ) ∧
      ∀ (ϖ : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ϖ →
          (∃ (p : B → (B → ℂ) → ℂ), CLORTH.IsEdgeBasis cs χ ϖ p) ∧
            ∀ (p : B → (B → ℂ) → ℂ),
              CLORTH.IsEdgeBasis cs χ ϖ p →
                (CLMAXI.IsRealForm cs χ (FLISO3.MR cs χ p) ∧
                    ∀ (e : ↑(CLCHART.Reg cs)),
                      CLFOLDOPP.vc cs ↑e ∈ OBEDGE.tube M →
                        ∀ (f : (B → ℂ) → ℂ),
                          f ∈ FLISO3.MR cs χ p e ↔
                            ∃ (c : B → ℝ),
                              ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e),
                                f z = ∑ i : B, ↑(c i) * ((if χ.colour i = true then Complex.I else 1) * p i z)) ∧
                  (∃ (s : B → ℝ), FLISO3.Norm cs χ p s) ∧
                    (∀ (s : B → ℝ),
                        FLISO3.Norm cs χ p s →
                          ∃ (V : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs),
                            FLISO3.Tubes cs χ (FLISO3.MR cs χ p) V ∧ FLISO3.Start cs χ p s (V CLCHART.O)) ∧
                      (∀ (s : B → ℝ),
                          (∀ (j : B), 0 < s j) →
                            ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                              CLMAXI.IsRealForm cs χ R →
                                ∀ (V V' : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs),
                                  FLISO3.Tubes cs χ R V →
                                    FLISO3.Tubes cs χ R V' →
                                      FLISO3.Start cs χ p s (V CLCHART.O) →
                                        FLISO3.Start cs χ p s (V' CLCHART.O) →
                                          ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ∀ z ∈ FLISO3.RT B, V c z = V' c z) ∧
                        ∀ (s : B → ℝ),
                          (∀ (j : B), 0 < s j) →
                            ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                              CLMAXI.IsRealForm cs χ R →
                                ∀ (V : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs),
                                  FLISO3.Tubes cs χ R V →
                                    FLISO3.Start cs χ p s (V CLCHART.O) →
                                      ∀ (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
                                        FLISO3.FlatZ cs χ R Set.univ G → FLISO3.Vals χ V G → IsHomeomorph G
```

Uses: [`FLISO3.Norm`](VERIFY-DEFINITIONS.md#def-fliso3-norm), [`FLISO3.RT`](VERIFY-DEFINITIONS.md#def-fliso3-rt), [`FLISO3.FlatZ`](VERIFY-DEFINITIONS.md#def-fliso3-flatz), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`CLORTH.IsEdgeBasis`](VERIFY-DEFINITIONS.md#def-clorth-isedgebasis), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO3.Tubes`](VERIFY-DEFINITIONS.md#def-fliso3-tubes), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`FLISO3.Start`](VERIFY-DEFINITIONS.md#def-fliso3-start), [`FLISO3.MR`](VERIFY-DEFINITIONS.md#def-fliso3-mr), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`FLISO3.Vals`](VERIFY-DEFINITIONS.md#def-fliso3-vals), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLMAXI.IsRealForm`](VERIFY-DEFINITIONS.md#def-clmaxi-isrealform), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.O`](VERIFY-DEFINITIONS.md#def-clchart-o), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso3-s-brstep"></a>
**`FLISO3.S_BRstep`** (line 315). the step of Remark 10.12: let `z = p''` be a point of `U(C, A)`, let the cluster `D` contain `supp ψ'` for `z' = p'`, and let `q_D(φ') + i ψ'|_D = G^{DC} w_C(p'')`; then `p' = p''`.

```lean
def FLISO3.S_BRstep : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (K : B → VIII10A.Lbl cs → ℝ),
    FLISO3.IsK χ c K →
      ∀ (β : Finset B),
        ∀ z ∈ FLISO3.UA χ hc β,
          ∀ (z' : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) (d : B → B →₀ ℝ) (hd : FANCHAR.Lists χ d),
            (∀ (b : VIII10A.Lbl cs), ↑z'.2 b ≠ 0 → ∃ (j : B), d j = ↑b) →
              ∀ (G : B → VIII10A.Lbl cs → ℝ),
                VIII10A.IsG χ d G →
                  (∀ (j : B),
                      ↑(CLHALF.q χ d (↑z'.1) j) + ↑(↑z'.2 (CLHALF.lab hd j)) * Complex.I =
                        ∑ i : B, ↑(G j (CLHALF.lab hc i)) * FLISO3.wC χ c K z i) →
                    z' = z
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso3-s-orbit"></a>
**`FLISO3.S_orbit`** (line 321). the sentence of the text before Lemma 10.8 on `V_ℂ^reg / W`: the structure is a complex manifold, the quotient map is locally biholomorphic, and each other structure (carried by a homeomorphism `σ`) with this property is the same one.

```lean
def FLISO3.S_orbit : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ (CLFOLDOPP.Orb cs) ∧
    IsLocalDiffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤ (CLFOLDOPP.oc cs) ∧
      ∀ (N : Type) [inst_4 : TopologicalSpace N] [inst_5 : ChartedSpace (B → ℂ) N] (σ : CLFOLDOPP.Orb cs ≃ₜ N),
        (IsLocalDiffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤
            fun (e : ↑(CLCHART.Reg cs)) ↦ σ (CLFOLDOPP.oc cs e)) →
          ∃ (D : Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) (CLFOLDOPP.Orb cs) N ⊤),
            ∀ (x : CLFOLDOPP.Orb cs), D x = σ x
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

## File `Library/Steps/Fussa1.lean`

<a id="def-fussa1-zt"></a>
**`FUSSA1.zt`** (line 15). The vertex map of multiplication by `ζ = exp(πi/L)`, `L = mh + 2`: `(1, v) ↦ (2, v)` and `(2, v) ↦ (1, R^(L-1) v)`.

```lean
def FUSSA1.zt : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → FUSSRED.Cop Bool (FUSS.FussVtx B) → FUSSRED.Cop Bool (FUSS.FussVtx B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (x : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦
  match x with
  | { cp := false, vx := v } => { cp := true, vx := v }
  | { cp := true, vx := v } => { cp := false, vx := (R3EVEN.fuR χ m)^[m * χ.order + 1] v }
```

Uses: [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fussclass.lean`

<a id="def-fussclass-oftype"></a>
**`FUSSCLASS.OfType`** (line 21). the diagram `M` is, up to the names of the nodes, the diagram `N` with the nodes `0, …, n - 1`.

```lean
def FUSSCLASS.OfType : {B : Type} → CoxeterMatrix B → {n : ℕ} → CoxeterMatrix (Fin n) → Prop :=
fun {B : Type} (M : CoxeterMatrix B) {n : ℕ} (N : CoxeterMatrix (Fin n)) ↦
  ∃ (e : B ≃ Fin n), ∀ (i j : B), M.M i j = N.M (e i) (e j)
```

<a id="def-fussclass-listed"></a>
**`FUSSCLASS.Listed`** (line 24). the list: the rank is at most two, or the type is `A_3`, or `m = 1` and the type is `A_4` or `B_3`.

```lean
def FUSSCLASS.Listed : {B : Type} → [Fintype B] → CoxeterMatrix B → ℕ → Prop :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (m : ℕ) ↦
  Fintype.card B ≤ 2 ∨
    FUSSCLASS.OfType M (CoxeterMatrix.A 3) ∨
      m = 1 ∧ (FUSSCLASS.OfType M (CoxeterMatrix.A 4) ∨ FUSSCLASS.OfType M (CoxeterMatrix.B 3))
```

Uses: [`FUSSCLASS.OfType`](VERIFY-DEFINITIONS.md#def-fussclass-oftype).

## File `Library/Steps/Fusscltool.lean`

<a id="def-fussclass-polytopal"></a>
**`FUSSCLASS.Polytopal`** (line 22). the fan with the rays `r a` and the ray sets `Φ` is polytopal: there is a function that is linear on each cone, convex, and strictly convex on the fan; the fan is the fan of the faces of a convex polytope `P` with `0` inside (`FANATYPEA.IsPolytope0`: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`); and it is the normal fan of the convex hull of a finite set of linear functions.

```lean
def FUSSCLASS.Polytopal : {U : Type} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type} [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) ↦
  (∃ (f : U → ℝ), FUSSNP.LinearOnFan r Φ f ∧ ConvexOn ℝ Set.univ f ∧ FUSSNP.StrictlyConvexOnFan r Φ f) ∧
    (∃ (P : Set U), FANATYPEA.IsPolytope0 P ∧ FUSSNP.IsFaceFan r Φ P) ∧
      ∃ (S : Set (U →ₗ[ℝ] ℝ)), S.Finite ∧ FUSSNP.IsNormalFan r Φ ((convexHull ℝ) S)
```

Uses: [`FANATYPEA.IsPolytope0`](VERIFY-DEFINITIONS.md#def-fanatypea-ispolytope0), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan), [`FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS.md#def-fussnp-isfacefan), [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan), [`FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS.md#def-fussnp-isnormalfan).

## File `Library/Steps/Fussfan.lean`

<a id="def-fussfan-cnj"></a>
**`FUSSFAN.cnj`** (line 133). the reflection of the places: the time `-t`, and `l` moved by `c_K c_J c_K`.

```lean
def FUSSFAN.cnj : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℤ × (B →₀ ℝ) → ℤ × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (x : ℤ × (B →₀ ℝ)) ↦
  (-x.1,
    ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true * χ.prod false)) (FUSSP1.lw χ x) -
      ((F16.CoxeterSystem.geometricRepresentation cs) (SGINST.cox cs χ))
        (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true * χ.prod false)) (FUSSP1.lw χ x)))
```

Uses: [`FUSSP1.lw`](VERIFY-DEFINITIONS.md#def-fussp1-lw), [`SGINST.cox`](VERIFY-DEFINITIONS.md#def-sginst-cox), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fussfan-mdl"></a>
**`FUSSFAN.Mdl`** (line 137). `vt` is a model of the vertices of `CPF^(m)(W)` by the classes `[x; y]`, `x` a place and `y ∈ W l_x`.

```lean
structure FUSSFAN.Mdl {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) : Prop
number of parameters: 10
fields:
  FUSSFAN.Mdl.ray : ∀ (x : ℤ × (B →₀ ℝ)),
      FUSSP1.IsPl cs χ x →
        ∀ (g : W) (b : Bool),
          FUSSRAY.ray χ m b (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
            (ROTCM.rotL B (Real.pi * (↑m * ↑x.1 + if b = true then 1 else 0) / (↑m * ↑χ.order + 2)))
              (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x), 0)
  FUSSFAN.Mdl.vert : ∀ (v : FUSS.FussVtx B),
      v ∈ F16.verts (P1OF.cpfL cs χ m) ↔
        ∃ (x : ℤ × (B →₀ ℝ)) (g : W),
          FUSSP1.IsLbl cs χ m x ∧ v = vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))
  FUSSFAN.Mdl.eqv : ∀ (x x' : ℤ × (B →₀ ℝ)),
      FUSSP1.IsPl cs χ x →
        FUSSP1.IsPl cs χ x' →
          ∀ (g g' : W),
            vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x)) =
                vt x' (((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSP1.lw χ x')) ↔
              FUSSP1.SameV cs χ m (x, ((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))
                (x', ((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSP1.lw χ x'))
  FUSSFAN.Mdl.act : ∀ (x : ℤ × (B →₀ ℝ)),
      FUSSP1.IsPl cs χ x →
        ∀ (g w : W),
          R3EVEN.fuAct cs w (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
            vt x (((F16.CoxeterSystem.geometricRepresentation cs) (w * g)) (FUSSP1.lw χ x))
  FUSSFAN.Mdl.rot : ∀ (x : ℤ × (B →₀ ℝ)),
      FUSSP1.IsPl cs χ x →
        ∀ (g : W),
          R3EVEN.fuR χ m (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
            vt (x.1 + ↑χ.order, -x.2)
              (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ (x.1 + ↑χ.order, -x.2)))
  FUSSFAN.Mdl.con : ∀ (x : ℤ × (B →₀ ℝ)),
      FUSSP1.IsPl cs χ x →
        ∀ (g : W),
          FUSSRED.S12 χ m false (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
            vt (FUSSFAN.cnj cs χ x) (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))
  FUSSFAN.Mdl.cpl : ∀ (x : ℤ × (B →₀ ℝ)),
      FUSSP1.IsPl cs χ x →
        FUSSP1.IsPl cs χ (FUSSFAN.cnj cs χ x) ∧
          FUSSP1.lw χ (FUSSFAN.cnj cs χ x) =
            ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true * χ.prod false)) (FUSSP1.lw χ x)
  FUSSFAN.Mdl.full : ∀ (f : Finset (FUSS.FussVtx B)),
      f ∈ P1OF.cpfL cs χ m ∧ f.card = Fintype.card B ↔
        ∃ (x : B → ℤ × (B →₀ ℝ)) (u : W),
          FUSSP1.Lst cs χ m x ∧
            f =
              Finset.image
                (fun (i : B) ↦ vt (x i) (((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (x i))))
                Finset.univ
  FUSSFAN.Mdl.win : ∀ (C : Finset (ℤ × (B →₀ ℝ))) (s : ℤ) (g : W),
      (∀ x ∈ C, FUSSP1.IsPl cs χ x ∧ s ≤ x.1 ∧ x.1 < s + FUSSP1.per χ m) →
        (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → x.1 ≤ x'.1 → ((F16.CoxeterMatrix.geometricForm M) x.2) (FUSSP1.lw χ x') = 0) →
          Finset.image
              (fun (x : ℤ × (B →₀ ℝ)) ↦ vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) C ∈
            P1OF.cpfL cs χ m
  FUSSFAN.Mdl.pure : ∀ f ∈ P1OF.cpfL cs χ m, ∃ f' ∈ P1OF.cpfL cs χ m, f ⊆ f' ∧ f'.card = Fintype.card B
constructor:
  FUSSFAN.Mdl.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}
    (ray :
      ∀ (x : ℤ × (B →₀ ℝ)),
        FUSSP1.IsPl cs χ x →
          ∀ (g : W) (b : Bool),
            FUSSRAY.ray χ m b (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
              (ROTCM.rotL B (Real.pi * (↑m * ↑x.1 + if b = true then 1 else 0) / (↑m * ↑χ.order + 2)))
                (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x), 0))
    (vert :
      ∀ (v : FUSS.FussVtx B),
        v ∈ F16.verts (P1OF.cpfL cs χ m) ↔
          ∃ (x : ℤ × (B →₀ ℝ)) (g : W),
            FUSSP1.IsLbl cs χ m x ∧ v = vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x)))
    (eqv :
      ∀ (x x' : ℤ × (B →₀ ℝ)),
        FUSSP1.IsPl cs χ x →
          FUSSP1.IsPl cs χ x' →
            ∀ (g g' : W),
              vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x)) =
                  vt x' (((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSP1.lw χ x')) ↔
                FUSSP1.SameV cs χ m (x, ((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))
                  (x', ((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSP1.lw χ x')))
    (act :
      ∀ (x : ℤ × (B →₀ ℝ)),
        FUSSP1.IsPl cs χ x →
          ∀ (g w : W),
            R3EVEN.fuAct cs w (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
              vt x (((F16.CoxeterSystem.geometricRepresentation cs) (w * g)) (FUSSP1.lw χ x)))
    (rot :
      ∀ (x : ℤ × (B →₀ ℝ)),
        FUSSP1.IsPl cs χ x →
          ∀ (g : W),
            R3EVEN.fuR χ m (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
              vt (x.1 + ↑χ.order, -x.2)
                (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ (x.1 + ↑χ.order, -x.2))))
    (con :
      ∀ (x : ℤ × (B →₀ ℝ)),
        FUSSP1.IsPl cs χ x →
          ∀ (g : W),
            FUSSRED.S12 χ m false (vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) =
              vt (FUSSFAN.cnj cs χ x) (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x)))
    (cpl :
      ∀ (x : ℤ × (B →₀ ℝ)),
        FUSSP1.IsPl cs χ x →
          FUSSP1.IsPl cs χ (FUSSFAN.cnj cs χ x) ∧
            FUSSP1.lw χ (FUSSFAN.cnj cs χ x) =
              ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true * χ.prod false))
                (FUSSP1.lw χ x))
    (full :
      ∀ (f : Finset (FUSS.FussVtx B)),
        f ∈ P1OF.cpfL cs χ m ∧ f.card = Fintype.card B ↔
          ∃ (x : B → ℤ × (B →₀ ℝ)) (u : W),
            FUSSP1.Lst cs χ m x ∧
              f =
                Finset.image
                  (fun (i : B) ↦ vt (x i) (((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (x i))))
                  Finset.univ)
    (win :
      ∀ (C : Finset (ℤ × (B →₀ ℝ))) (s : ℤ) (g : W),
        (∀ x ∈ C, FUSSP1.IsPl cs χ x ∧ s ≤ x.1 ∧ x.1 < s + FUSSP1.per χ m) →
          (∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → x.1 ≤ x'.1 → ((F16.CoxeterMatrix.geometricForm M) x.2) (FUSSP1.lw χ x') = 0) →
            Finset.image
                (fun (x : ℤ × (B →₀ ℝ)) ↦ vt x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSP1.lw χ x))) C ∈
              P1OF.cpfL cs χ m)
    (pure : ∀ f ∈ P1OF.cpfL cs χ m, ∃ f' ∈ P1OF.cpfL cs χ m, f ⊆ f' ∧ f'.card = Fintype.card B) : FUSSFAN.Mdl cs χ m vt
```

Uses: [`FUSSP1.lw`](VERIFY-DEFINITIONS.md#def-fussp1-lw), [`FUSSFAN.cnj`](VERIFY-DEFINITIONS.md#def-fussfan-cnj), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSP1.IsLbl`](VERIFY-DEFINITIONS.md#def-fussp1-islbl), [`FUSSRED.S12`](VERIFY-DEFINITIONS.md#def-fussred-s12), [`FUSSP1.SameV`](VERIFY-DEFINITIONS.md#def-fussp1-samev), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FUSSP1.IsPl`](VERIFY-DEFINITIONS.md#def-fussp1-ispl), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FUSSP1.Lst`](VERIFY-DEFINITIONS.md#def-fussp1-lst), [`FUSSP1.per`](VERIFY-DEFINITIONS.md#def-fussp1-per), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussfan-lk"></a>
**`FUSSFAN.LK`** (line 548). The linking relation: lifts `x`, `x'` with `0 ≤ t' - t ≤ mh + 1` and one `w ∈ W` with `v = [x; w l_x]`, `v' = [x'; w l_x']`, and `t' - t ≤ h` or `⟨d_x, l_x'⟩ = 0`.

```lean
def FUSSFAN.LK : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs →
            ℕ → (ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) → FUSS.FussVtx B → FUSS.FussVtx B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (v v' : FUSS.FussVtx B) ↦
  ∃ (x : ℤ × (B →₀ ℝ)) (x' : ℤ × (B →₀ ℝ)) (w : W),
    FUSSP1.IsPl cs χ x ∧
      FUSSP1.IsPl cs χ x' ∧
        0 ≤ x'.1 - x.1 ∧
          x'.1 - x.1 < FUSSP1.per χ m ∧
            (x'.1 - x.1 ≤ ↑χ.order ∨ ((F16.CoxeterMatrix.geometricForm M) x.2) (FUSSP1.lw χ x') = 0) ∧
              v = vt x (((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSP1.lw χ x)) ∧
                v' = vt x' (((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSP1.lw χ x'))
```

Uses: [`FUSSP1.lw`](VERIFY-DEFINITIONS.md#def-fussp1-lw), [`FUSSP1.IsPl`](VERIFY-DEFINITIONS.md#def-fussp1-ispl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSP1.per`](VERIFY-DEFINITIONS.md#def-fussp1-per), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussfan-fa"></a>
**`FUSSFAN.Fa`** (line 966). a maximal face of `CPF^(m)(W)`.

```lean
def FUSSFAN.Fa : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Finset (FUSS.FussVtx B) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (A : Finset (FUSS.FussVtx B)) ↦
  A ∈ P1OF.cpfL cs χ m ∧ A.card = Fintype.card B
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fussfan-cc"></a>
**`FUSSFAN.cc`** (line 969). the vertex set of a pair of faces, one in each copy.

```lean
def FUSSFAN.cc : {B : Type} →
  Finset (FUSS.FussVtx B) → Finset (FUSS.FussVtx B) → Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)) :=
fun {B : Type} (A A' : Finset (FUSS.FussVtx B)) ↦
  Finset.image (FUSSRED.Cop.mk false) A ∪ Finset.image (FUSSRED.Cop.mk true) A'
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fussfan-pr"></a>
**`FUSSFAN.Pr`** (line 972). a linked pair of maximal faces.

```lean
def FUSSFAN.Pr : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              ℕ →
                (ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) → Finset (FUSS.FussVtx B) → Finset (FUSS.FussVtx B) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (A A' : Finset (FUSS.FussVtx B)) ↦
  FUSSFAN.Fa cs χ m A ∧ FUSSFAN.Fa cs χ m A' ∧ ∀ v ∈ A, ∀ v' ∈ A', FUSSFAN.LK cs χ m vt v v'
```

Uses: [`FUSSFAN.LK`](VERIFY-DEFINITIONS.md#def-fussfan-lk), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSFAN.Fa`](VERIFY-DEFINITIONS.md#def-fussfan-fa).

<a id="def-fussfan-xi"></a>
**`FUSSFAN.Xi`** (line 977). the complex: all subsets of the vertex sets of the linked pairs.

```lean
def FUSSFAN.Xi : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              ℕ → (ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) ↦
  {p ∈ P1OF.cpfL cs χ m ×ˢ P1OF.cpfL cs χ m | FUSSFAN.Pr cs χ m vt p.1 p.2}.biUnion
    fun (p : Finset (FUSS.FussVtx B) × Finset (FUSS.FussVtx B)) ↦ (FUSSFAN.cc p.1 p.2).powerset
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSFAN.Pr`](VERIFY-DEFINITIONS.md#def-fussfan-pr), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSFAN.cc`](VERIFY-DEFINITIONS.md#def-fussfan-cc), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

## File `Library/Steps/Fusslem.lean`

<a id="def-fusslem-isstar"></a>
**`FUSSLEM.IsStar`** (line 53). `i ↦ i*`: the map of the nodes with `F_h α_i = -α_(i*)`.

```lean
def FUSSLEM.IsStar : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) ↦
  ∀ (i : B),
    ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)
```

Uses: [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fussnp.lean`

<a id="def-fussnp-linearonfan"></a>
**`FUSSNP.LinearOnFan`** (line 23). `f` is linear on each cone of the fan with the rays `r a` and the ray sets `c ∈ Φ`.

```lean
def FUSSNP.LinearOnFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset (Finset ι) → (U → ℝ) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) ↦
  ∀ c ∈ Φ, ∃ (L : U →ₗ[ℝ] ℝ), ∀ z ∈ F74.coneOf r c, f z = L z
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof).

<a id="def-fussnp-strictlyconvexonfan"></a>
**`FUSSNP.StrictlyConvexOnFan`** (line 27). `f` is strictly convex on the fan: `f (z + z') ≤ f z + f z'`, with equality only if `z` and `z'` lie in a common cone of the fan.

```lean
def FUSSNP.StrictlyConvexOnFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset (Finset ι) → (U → ℝ) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) ↦
  (∀ (z z' : U), f (z + z') ≤ f z + f z') ∧
    ∀ (z z' : U), f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ F74.coneOf r c ∧ z' ∈ F74.coneOf r c
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof).

<a id="def-fussnp-isfacefan"></a>
**`FUSSNP.IsFaceFan`** (line 31). The maximal cones of the fan are the cones over the faces of `P`: for each maximal cone there is a linear function `L` with `L ≤ 1` on `P` such that the cone consists of the nonnegative multiples of the points `p` of `P` with `L p = 1`.

```lean
def FUSSNP.IsFaceFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] → {ι : Type u_2} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Set U → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (r : ι → U)
    (Φ : Finset (Finset ι)) (P : Set U) ↦
  ∀ c ∈ F1.facets Φ,
    ∃ (L : U →ₗ[ℝ] ℝ), (∀ p ∈ P, L p ≤ 1) ∧ F74.coneOf r c = {z : U | ∃ (t : ℝ), 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-fussnp-isnormalfan"></a>
**`FUSSNP.IsNormalFan`** (line 36). The fan is the normal fan of the set `P` of linear functions: each maximal cone is the set of the vectors `z` at which some `p ∈ P` has the largest value of all elements of `P`.

```lean
def FUSSNP.IsNormalFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Set (U →ₗ[ℝ] ℝ) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (r : ι → U)
    (Φ : Finset (Finset ι)) (P : Set (U →ₗ[ℝ] ℝ)) ↦
  ∀ c ∈ F1.facets Φ, ∃ p ∈ P, F74.coneOf r c = {z : U | ∀ q ∈ P, q z ≤ p z}
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-fussnp-notpolytopal"></a>
**`FUSSNP.NotPolytopal`** (line 41). The fan with the rays `r a` and the ray sets `Φ` is rigid and not polytopal: each convex function on the space that is linear on each cone of the fan is linear; no strictly convex function is linear on the cones; the fan is not the fan of the faces of a set `P`, and it is not the normal fan of a set `P` of linear functions.

```lean
def FUSSNP.NotPolytopal.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] → {ι : Type u_2} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (r : ι → U)
    (Φ : Finset (Finset ι)) ↦
  (∀ (f : U → ℝ), FUSSNP.LinearOnFan r Φ f → ConvexOn ℝ Set.univ f → ∃ (L : U →ₗ[ℝ] ℝ), ∀ (z : U), f z = L z) ∧
    (¬∃ (f : U → ℝ), FUSSNP.LinearOnFan r Φ f ∧ FUSSNP.StrictlyConvexOnFan r Φ f) ∧
      (¬∃ (P : Set U), FUSSNP.IsFaceFan r Φ P) ∧ ¬∃ (P : Set (U →ₗ[ℝ] ℝ)), FUSSNP.IsNormalFan r Φ P
```

Uses: [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan), [`FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS.md#def-fussnp-isfacefan), [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan), [`FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS.md#def-fussnp-isnormalfan).

<a id="def-fussnp-rays"></a>
**`FUSSNP.rays`** (line 51). The vector on the ray of a vertex: `a.cp` is the copy, `a.vx` is the vertex of `CPF^(m)(W)`, and the value is the printed vector `ρ_1` or `ρ_2` of this vertex, as a pair (real part, imaginary part).

```lean
def FUSSNP.rays : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦
  FUSSRAY.ray χ m a.cp a.vx
```

Uses: [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-fussnp-isclusterfan"></a>
**`FUSSNP.IsClusterFan`** (line 55). `Φ` is the fan of level `m` that is made from the linked pairs of facets, given as the set of the ray sets of its cones. `vt` is a choice of coordinates for the vertices; `Φ` does not depend on it.

```lean
def FUSSNP.IsClusterFan : {B W : Type} →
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

<a id="def-fussnp-tu"></a>
**`FUSSNP.tu`** (line 67). The angle `τ_x = (t - time of x) μ + φ`.

```lean
def FUSSNP.tu : {B : Type} → ℝ → ℝ → ℕ → ℕ × B → ℝ :=
fun {B : Type} (μ φ : ℝ) (t : ℕ) (x : ℕ × B) ↦ (↑t - ↑x.1) * μ + φ
```

<a id="def-fussnp-entm"></a>
**`FUSSNP.entM`** (line 70). The entry `N_ij` for the angles `μ`, `φ`, from the carrier `X`, `b` of the node `i` at the time `t`: `[j joined to i] (cos μ Γ_ij - sin μ ∑_(x in X) b_x cot(τ_x) ⟨d_(t,j), l_x⟩) + ∑_(x in X, x = (., j)) sin μ b_x / sin(τ_x)`, with `Γ_ij = -2 ⟪simpleRoot i, simpleRoot j⟫`.

```lean
def FUSSNP.entM : {B W : Type} →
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
            b x * Real.cot (FUSSNP.tu μ φ t x) *
              ((F16.CoxeterMatrix.geometricForm M) (FANRHO.rt cs χ (t, j))) (FANRHO.lv cs χ ω x)
    else 0) +
    ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (FUSSNP.tu μ φ t x)
```

Uses: [`FUSSNP.tu`](VERIFY-DEFINITIONS.md#def-fussnp-tu), [`FANRHO.lv`](VERIFY-DEFINITIONS.md#def-fanrho-lv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANRHO.rt`](VERIFY-DEFINITIONS.md#def-fanrho-rt).

<a id="def-fussnp-isanglematrix"></a>
**`FUSSNP.IsAngleMatrix`** (line 78). `N` is the matrix `N(μ, φ)`:

```lean
def FUSSNP.IsAngleMatrix : {B W : Type} →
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
          FANRHO.CarrierAt cs χ ω t i X b ∧ ∀ (j : B), N i j = FUSSNP.entM cs χ μ φ ω t X b i j
```

Uses: [`FUSSNP.entM`](VERIFY-DEFINITIONS.md#def-fussnp-entm), [`FANRHO.CarrierAt`](VERIFY-DEFINITIONS.md#def-fanrho-carrierat), [`FANPOLY.bit`](VERIFY-DEFINITIONS.md#def-fanpoly-bit), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fussp1.lean`

<a id="def-fussp1-per"></a>
**`FUSSP1.per`** (line 14). The period `L = mh + 2` of the m-clusters; `h` is the order of the bipartite Coxeter element.

```lean
def FUSSP1.per : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↑m * ↑χ.order + 2
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussp1-ispl"></a>
**`FUSSP1.IsPl`** (line 17). A place, given as a pair (time `t`, root `d`): `d = F_t α_i` for a node `i` of the colour of `t`.

```lean
def FUSSP1.IsPl : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℤ × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (x : ℤ × (B →₀ ℝ)) ↦
  ∃ (i : B), χ.colour i = SGINST.tc x.1 ∧ x.2 = SGINST.rt cs χ x.1 i
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`SGINST.rt`](VERIFY-DEFINITIONS.md#def-sginst-rt), [`SGINST.tc`](VERIFY-DEFINITIONS.md#def-sginst-tc).

<a id="def-fussp1-sh"></a>
**`FUSSP1.sh`** (line 21). The `k`-th power of the shift: `(t, d) ↦ (t + k L, ((-1)^m g)^k d)`, `g` the Coxeter element.

```lean
def FUSSP1.sh : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ℤ → ℤ × (B →₀ ℝ) → ℤ × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (k : ℤ) (x : ℤ × (B →₀ ℝ)) ↦
  (x.1 + k * FUSSP1.per χ m,
    ((-1) ^ m) ^ k • ((F16.CoxeterSystem.geometricRepresentation cs) (SGINST.cox cs χ ^ k)) x.2)
```

Uses: [`SGINST.cox`](VERIFY-DEFINITIONS.md#def-sginst-cox), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSP1.per`](VERIFY-DEFINITIONS.md#def-fussp1-per).

<a id="def-fussp1-lw"></a>
**`FUSSP1.lw`** (line 25). The weight `l_x` of a place: the vector with `d_x = l_x - g l_x`.

```lean
def FUSSP1.lw : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × (B →₀ ℝ)) ↦
  F16.xv χ x.2
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-fussp1-islbl"></a>
**`FUSSP1.IsLbl`** (line 28). A label is given by its place in the window `0 ≤ t ≤ mh + 1`.

```lean
def FUSSP1.IsLbl : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ℤ × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (x : ℤ × (B →₀ ℝ)) ↦
  FUSSP1.IsPl cs χ x ∧ 0 ≤ x.1 ∧ x.1 < FUSSP1.per χ m
```

Uses: [`FUSSP1.IsPl`](VERIFY-DEFINITIONS.md#def-fussp1-ispl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSP1.per`](VERIFY-DEFINITIONS.md#def-fussp1-per).

<a id="def-fussp1-cpt"></a>
**`FUSSP1.Cpt`** (line 31). Compatible labels: `⟨d_y, l_x'⟩ = 0` for each lift `x'` of `x` with `0 ≤ t_x' - t_y ≤ mh + 1`.

```lean
def FUSSP1.Cpt : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ℤ × (B →₀ ℝ) → ℤ × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (x y : ℤ × (B →₀ ℝ)) ↦
  ∀ (k : ℤ),
    0 ≤ (FUSSP1.sh cs χ m k x).1 - y.1 →
      (FUSSP1.sh cs χ m k x).1 - y.1 < FUSSP1.per χ m →
        ((F16.CoxeterMatrix.geometricForm M) y.2) (FUSSP1.lw χ (FUSSP1.sh cs χ m k x)) = 0
```

Uses: [`FUSSP1.lw`](VERIFY-DEFINITIONS.md#def-fussp1-lw), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSP1.sh`](VERIFY-DEFINITIONS.md#def-fussp1-sh), [`FUSSP1.per`](VERIFY-DEFINITIONS.md#def-fussp1-per).

<a id="def-fussp1-lst"></a>
**`FUSSP1.Lst`** (line 35). `x` lists the labels of an m-cluster: as many different labels as there are nodes, pairwise compatible.

```lean
structure FUSSP1.Lst {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (m : ℕ) (x : B → ℤ × (B →₀ ℝ)) : Prop
number of parameters: 9
fields:
  FUSSP1.Lst.lbl : ∀ (i : B), FUSSP1.IsLbl cs χ m (x i)
  FUSSP1.Lst.inj : Function.Injective x
  FUSSP1.Lst.cpt : ∀ (i j : B), i ≠ j → FUSSP1.Cpt cs χ m (x i) (x j)
constructor:
  FUSSP1.Lst.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {x : B → ℤ × (B →₀ ℝ)} (lbl : ∀ (i : B), FUSSP1.IsLbl cs χ m (x i))
    (inj : Function.Injective x) (cpt : ∀ (i j : B), i ≠ j → FUSSP1.Cpt cs χ m (x i) (x j)) : FUSSP1.Lst cs χ m x
```

Uses: [`FUSSP1.IsLbl`](VERIFY-DEFINITIONS.md#def-fussp1-islbl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSP1.Cpt`](VERIFY-DEFINITIONS.md#def-fussp1-cpt).

<a id="def-fussp1-samev"></a>
**`FUSSP1.SameV`** (line 41). Equality of the vertex classes `[x; y] = [sh x; (-1)^m y]` of `K(W, m)`.

```lean
def FUSSP1.SameV : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → ℕ → (ℤ × (B →₀ ℝ)) × (B →₀ ℝ) → (ℤ × (B →₀ ℝ)) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (p q : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)) ↦
  ∃ (k : ℤ), q.1 = FUSSP1.sh cs χ m k p.1 ∧ q.2 = ((-1) ^ m) ^ k • p.2
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSP1.sh`](VERIFY-DEFINITIONS.md#def-fussp1-sh).

## File `Library/Steps/Fusspl.lean`

<a id="def-fusspl-fw"></a>
**`FUSSPL.Fw`** (line 16). `F_t ∈ W`, `t ∈ ℤ`: `F_0 = 1`, `F_(t+1) = F_t c_t`, with `c_t = c_K` for even `t` and `c_t = c_J` for odd `t` (`K` colour `false`, `J` colour `true`).

```lean
def FUSSPL.Fw : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) ↦
  (χ.prod false * χ.prod true) ^ (t / 2) * if t % 2 = 0 then 1 else χ.prod false
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fusspl-ispl"></a>
**`FUSSPL.IsPl`** (line 21). a time `t ∈ ℤ` and a node `i`, in `K` for even `t` and in `J` for odd `t`.

```lean
def FUSSPL.IsPl : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : ℤ × B) ↦
  χ.colour x.2 = decide (x.1 % 2 = 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fusspl-dv"></a>
**`FUSSPL.dv`** (line 24). `d_x = F_t α_i`.

```lean
def FUSSPL.dv : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ x.1)) (F16.simpleRoot x.2)
```

Uses: [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fusspl-lv"></a>
**`FUSSPL.lv`** (line 28). `l_x = F_t ω_i`, `ω_i` the fundamental weight.

```lean
def FUSSPL.lv : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ x.1)) (TWM.fundW M x.2)
```

Uses: [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

<a id="def-fusspl-sgv"></a>
**`FUSSPL.sgv`** (line 34). 

```lean
def FUSSPL.sgv : {B : Type} → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B : Type} (n : ℤ) (y : B →₀ ℝ) ↦ if Even n then y else -y
```

<a id="def-fusspl-shk"></a>
**`FUSSPL.shk`** (line 40). `sh_m^k (t, i) = (t + k(mh + 2), i with mk stars)`.

```lean
def FUSSPL.shk : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (k : ℤ) (x : ℤ × B) ↦
  (x.1 + k * (↑m * ↑χ.order + 2), if Even (↑m * k) then x.2 else st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fussray.lean`

<a id="def-fussray-turns"></a>
**`FUSSRAY.turns`** (line 18). The number of half turns of a point vertex `(a, p)`: `k - 1` for a label `b^k` or `-α_i` (colour 1), `i ∈ K`, and `m - 1` for `-α_j`, `j ∈ J`.

```lean
def FUSSRAY.turns : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  if ∃ (j : B), χ.colour j = true ∧ v.root = -F16.simpleRoot j then m - 1 else v.colour - 1
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fussray-phase"></a>
**`FUSSRAY.phase`** (line 22). 

```lean
def FUSSRAY.phase : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  ↑m * ↑(P1OF.pos χ m (v.root, v.colour)) - (↑m * ↑χ.order + 2) * ↑(FUSSRAY.turns χ m v)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.turns`](VERIFY-DEFINITIONS.md#def-fussray-turns), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussray-ray"></a>
**`FUSSRAY.ray`** (line 25). The rays of the two copies, in `V ⊗ ℂ = V × V` (real part, imaginary part): with `ζ = exp(πi/(mh + 2))` and the phase number `n` of `v = (a, p)`, the vector `ρ₁(v) = ζ^n p` (`b = false`) and `ρ₂(v) = ζ^(n+1) p` (`b = true`).

```lean
def FUSSRAY.ray : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → FUSS.FussVtx B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (b : Bool) (v : FUSS.FussVtx B) ↦
  (ROTCM.rotL B (Real.pi * (↑(FUSSRAY.phase χ m v) + if b = true then 1 else 0) / (↑m * ↑χ.order + 2))) (v.pt, 0)
```

Uses: [`FUSSRAY.phase`](VERIFY-DEFINITIONS.md#def-fussray-phase), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussray-cj"></a>
**`FUSSRAY.cj`** (line 30). Complex conjugation on `V ⊗ ℂ`.

```lean
def FUSSRAY.cj : {B : Type} → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ (z.1, -z.2)
```

<a id="def-fussray-wl"></a>
**`FUSSRAY.wL`** (line 33). `w ∈ W` on `V ⊗ ℂ`.

```lean
def FUSSRAY.wL : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) w).prodMap ((F16.CoxeterSystem.geometricRepresentation cs) w)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/Steps/Fussred.lean`

<a id="def-fussred-cop"></a>
**`FUSSRED.Cop`** (line 12). A vertex `vx` of `V` in the copy `cp`.

```lean
structure FUSSRED.Cop (κ V : Type) : Type
number of parameters: 2
fields:
  FUSSRED.Cop.cp : κ
  FUSSRED.Cop.vx : V
constructor:
  FUSSRED.Cop.mk {κ V : Type} (cp : κ) (vx : V) : FUSSRED.Cop κ V
```

<a id="def-fussred-cop-linearorder"></a>
**`FUSSRED.Cop.linearOrder`** (line 19). A linear order on `Cop κ V` (any order would do); a local instance.

```lean
@[instance_reducible] def FUSSRED.Cop.linearOrder : (κ V : Type) → LinearOrder (FUSSRED.Cop κ V) :=
fun (κ V : Type) ↦ IsWellOrder.linearOrder WellOrderingRel
```

Uses: [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop).

<a id="def-fussred-lft"></a>
**`FUSSRED.lft`** (line 25). The vertex map that acts by `T r` on the copy `r`.

```lean
def FUSSRED.lft : {κ V : Type} → (κ → V → V) → FUSSRED.Cop κ V → FUSSRED.Cop κ V :=
fun {κ V : Type} (T : κ → V → V) (a : FUSSRED.Cop κ V) ↦ { cp := a.cp, vx := T a.cp a.vx }
```

Uses: [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop).

<a id="def-fussred-s12"></a>
**`FUSSRED.S12`** (line 31). The reflections of the two copies: `S₁ = R^(L-m) S` on the first copy and `S₂ = R S₁` on the second copy, `L = mh + 2`.

```lean
def FUSSRED.S12 : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (x : Bool) ↦
  match (motive := Bool → FUSS.FussVtx B → FUSS.FussVtx B) x with
  | false => fun (v : FUSS.FussVtx B) ↦ (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)
  | true => fun (v : FUSS.FussVtx B) ↦ (R3EVEN.fuR χ m)^[m * χ.order + 2 - m + 1] (R3EVEN.fuS χ m v)
```

Uses: [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussred-isfussfan"></a>
**`FUSSRED.IsFussFan`** (line 36). 

```lean
def FUSSRED.IsFussFan : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ ∧
    (∀ (b : Bool) (s : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk b) s ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m) ∧
      (∀ (w : W), ∀ c ∈ Φ, Finset.image (FUSSRED.lft fun (x : Bool) ↦ R3EVEN.fuAct cs w) c ∈ Φ) ∧
        ∀ c ∈ Φ, Finset.image (FUSSRED.lft fun (x : Bool) ↦ R3EVEN.fuR χ m) c ∈ Φ
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSRED.lft`](VERIFY-DEFINITIONS.md#def-fussred-lft), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-fussred-conjinv"></a>
**`FUSSRED.ConjInv`** (line 42). `Φ` is invariant under complex conjugation: the vertex map `S₁` on the first copy and `S₂` on the second copy maps faces to faces.

```lean
def FUSSRED.ConjInv : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  ∀ c ∈ Φ, Finset.image (FUSSRED.lft (FUSSRED.S12 χ m)) c ∈ Φ
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSRED.lft`](VERIFY-DEFINITIONS.md#def-fussred-lft), [`FUSSRED.S12`](VERIFY-DEFINITIONS.md#def-fussred-s12), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

## File `Library/Steps/Join68.lean`

<a id="def-join68-labfun"></a>
**`JOIN68.labFun`** (line 299). the function on the labels with the value `x j` at the label `b j` and the value 0 at all other labels.

```lean
def JOIN68.labFun : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] → (cs : CoxeterSystem M W) → (B → B →₀ ℝ) → (B → ℝ) → VIII10A.Lbl cs → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (b : B → B →₀ ℝ) (x : B → ℝ) (v : VIII10A.Lbl cs) ↦
  ∑ j : B, if b j = ↑v then x j else 0
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-join68-ispi"></a>
**`JOIN68.IsPi`** (line 302). `Π`: the point of the maximal cone `τ(C, D, g)` with the coefficients `y` on the vertices of the first copy (over the cluster `C`, list `a`) and `x` on those of the second copy (over the cluster `D`, list `b`) goes to `(φ, ψ)`, `φ` = the coefficients of the second copy, `ψ` = those of the first copy.

```lean
def JOIN68.IsPi : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) ↦
  ∀ (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ),
    FANCHAR.Lists χ a →
      FANCHAR.Lists χ b →
        CLJUMP.IsTrans χ a b r →
          (∀ (i : B), 0 ≤ y i) →
            (∀ (j : B), 0 ≤ x j) →
              ↑(P ((CLCHART.toVC cs) ((CLSTAB.act cs g) (CLSTAB.pt cs χ k a b r y x)))).1 = JOIN68.labFun cs b x ∧
                ↑(P ((CLCHART.toVC cs) ((CLSTAB.act cs g) (CLSTAB.pt cs χ k a b r y x)))).2 = JOIN68.labFun cs a y
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`JOIN68.labFun`](VERIFY-DEFINITIONS.md#def-join68-labfun), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLSTAB.act`](VERIFY-DEFINITIONS.md#def-clstab-act), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc), [`CLSTAB.pt`](VERIFY-DEFINITIONS.md#def-clstab-pt), [`CLJUMP.IsTrans`](VERIFY-DEFINITIONS.md#def-cljump-istrans), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-join68-istheta"></a>
**`JOIN68.IsTheta`** (line 309). `ϑ`: the homeomorphism with `φ(κ₀) ∘ ϑ = q_O`, for the cluster `O` of the negative simple roots.

```lean
def JOIN68.IsTheta : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (A : CLCHART.TropAtlas) → (s₀ : A.V) → B ≃ A.I s₀ → ↑(VIII10A.TT χ) ≃ₜ A.X → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (T : ↑(VIII10A.TT χ) ≃ₜ A.X) ↦
  ∀ (G : B → VIII10A.Lbl cs → ℝ),
    VIII10A.IsG χ CLCHART.O G → ∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s₀ (e i) = VIII10A.qC G (↑φ) i
```

Uses: [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`VIII10A.qC`](VERIFY-DEFINITIONS.md#def-viii10a-qc), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.O`](VERIFY-DEFINITIONS.md#def-clchart-o).

## File `Library/Steps/L73sc.lean`

<a id="def-l73ef-gram"></a>
**`L73EF.gram`** (line 533). The Euler Gram matrix of a frame.

```lean
def L73EF.gram.{u_1, u_2} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : _root_.Module ℝ V] → {I : Type u_2} → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ) → (I → V) → Matrix I I ℝ :=
fun {V : Type u_1} [AddCommGroup V] [_root_.Module ℝ V] {I : Type u_2} (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z : I → V) ↦
  Matrix.of fun (i j : I) ↦ (F (z i)) (z j)
```

<a id="def-l73ef-exch"></a>
**`L73EF.exch`** (line 536). The exchange matrix `Q⁻¹ - Q⁻ᵀ` of a frame with Euler Gram matrix `Q`.

```lean
def L73EF.exch.{u_1, u_2} : {V : Type u_1} →
  [inst : AddCommGroup V] →
    [inst_1 : _root_.Module ℝ V] →
      {I : Type u_2} → [Fintype I] → [DecidableEq I] → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ) → (I → V) → Matrix I I ℝ :=
fun {V : Type u_1} [AddCommGroup V] [_root_.Module ℝ V] {I : Type u_2} [Fintype I] [DecidableEq I]
    (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z : I → V) ↦
  (L73EF.gram F z)⁻¹ - (L73EF.gram F z)⁻¹.transpose
```

Uses: [`L73EF.gram`](VERIFY-DEFINITIONS.md#def-l73ef-gram).

<a id="def-l73w-resolv"></a>
**`L73W.resolv`** (line 1434). `a ↦ x_a = (1 - c)⁻¹ a` as a linear map.

```lean
def L73W.resolv : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  { toFun := F16.xv χ, map_add' := ⋯, map_smul' := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-l73w-eul"></a>
**`L73W.eul`** (line 1440). so `𝓔(x, x) = 1` for each root.

```lean
def L73W.eul : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  2 • LinearMap.compl₂ (F16.CoxeterMatrix.geometricForm M) (L73W.resolv cs χ)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`L73W.resolv`](VERIFY-DEFINITIONS.md#def-l73w-resolv).

<a id="def-l73w-clexch"></a>
**`L73W.clExch`** (line 1851). The exchange matrix of an enumerated cluster (normalized roots), read in the window `[0, h + 1]`, where each label is its own lift.

```lean
def L73W.clExch : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) ↦
  L73EF.exch (L73W.eul cs χ) a
```

Uses: [`L73EF.exch`](VERIFY-DEFINITIONS.md#def-l73ef-exch), [`L73W.eul`](VERIFY-DEFINITIONS.md#def-l73w-eul), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Ltj.lean`

<a id="def-lctro-fc"></a>
**`LCTRO.Fc`** (line 18). 

```lean
def LCTRO.Fc : (V : Type) → Finset (Finset V) → ℕ → Type :=
fun (V : Type) (X : Finset (Finset V)) (k : ℕ) ↦ { s : Finset V // s ∈ X ∧ s.card = k }
```

<a id="def-lctro-instfintypefc"></a>
**`LCTRO.instFintypeFc`** (line 20). 

```lean
@[instance_reducible] def LCTRO.instFintypeFc : (V : Type) →
  [Fintype V] → (X : Finset (Finset V)) → (k : ℕ) → Fintype (LCTRO.Fc V X k) :=
fun (V : Type) [Fintype V] (X : Finset (Finset V)) (k : ℕ) ↦ id inferInstance
```

Uses: [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc).

<a id="def-lctro-bcoef"></a>
**`LCTRO.bcoef`** (line 23). 

```lean
def LCTRO.bcoef : {V : Type} → [LinearOrder V] → Finset V → Finset V → ℚ :=
fun {V : Type} [LinearOrder V] (σ τ : Finset V) ↦
  if τ ⊆ σ ∧ τ.card + 1 = σ.card then ∑ x ∈ σ \ τ, (-1) ^ {y ∈ σ | y < x}.card else 0
```

<a id="def-lctro-bd"></a>
**`LCTRO.bd`** (line 26). 

```lean
def LCTRO.bd : (V : Type) →
  [Fintype V] →
    [LinearOrder V] → (X : Finset (Finset V)) → (k : ℕ) → (LCTRO.Fc V X (k + 1) → ℚ) →ₗ[ℚ] LCTRO.Fc V X k → ℚ :=
fun (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) ↦
  (Matrix.of fun (τ : LCTRO.Fc V X k) (σ : LCTRO.Fc V X (k + 1)) ↦ LCTRO.bcoef ↑σ ↑τ).mulVecLin
```

Uses: [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.bcoef`](VERIFY-DEFINITIONS.md#def-lctro-bcoef), [`LCTRO.instFintypeFc`](VERIFY-DEFINITIONS.md#def-lctro-instfintypefc).

<a id="def-lctro-osign"></a>
**`LCTRO.osign`** (line 30). 

```lean
def LCTRO.osign : {V : Type} → [LinearOrder V] → Equiv.Perm V → Finset V → ℚ :=
fun {V : Type} [LinearOrder V] (g : Equiv.Perm V) (s : Finset V) ↦ (-1) ^ {p ∈ s ×ˢ s | p.1 < p.2 ∧ g p.2 < g p.1}.card
```

<a id="def-lctro-gc"></a>
**`LCTRO.gC`** (line 33). 

```lean
def LCTRO.gC : {V : Type} →
  [Fintype V] →
    [LinearOrder V] →
      (X : Finset (Finset V)) → Equiv.Perm V → (k : ℕ) → (LCTRO.Fc V X k → ℚ) →ₗ[ℚ] LCTRO.Fc V X k → ℚ :=
fun {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (g : Equiv.Perm V) (k : ℕ) ↦
  (Matrix.of fun (τ σ : LCTRO.Fc V X k) ↦
      if ↑τ = Finset.map (Equiv.toEmbedding g) ↑σ then LCTRO.osign g ↑σ else 0).mulVecLin
```

Uses: [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.instFintypeFc`](VERIFY-DEFINITIONS.md#def-lctro-instfintypefc), [`LCTRO.osign`](VERIFY-DEFINITIONS.md#def-lctro-osign).

<a id="def-lctro-z"></a>
**`LCTRO.Z`** (line 38). 

```lean
def LCTRO.Z : (V : Type) →
  [Fintype V] → [LinearOrder V] → (X : Finset (Finset V)) → (k : ℕ) → Submodule ℚ (LCTRO.Fc V X k → ℚ) :=
fun (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (x : ℕ) ↦
  match x with
  | 0 => ⊤
  | k.succ => (LCTRO.bd V X k).ker
```

Uses: [`LCTRO.bd`](VERIFY-DEFINITIONS.md#def-lctro-bd), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc).

<a id="def-lctro-b"></a>
**`LCTRO.B`** (line 42). 

```lean
def LCTRO.B : (V : Type) →
  [Fintype V] → [LinearOrder V] → (X : Finset (Finset V)) → (k : ℕ) → Submodule ℚ (LCTRO.Fc V X k → ℚ) :=
fun (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) ↦ (LCTRO.bd V X k).range
```

Uses: [`LCTRO.bd`](VERIFY-DEFINITIONS.md#def-lctro-bd), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc).

<a id="def-lctro-h"></a>
**`LCTRO.H`** (line 45). 

```lean
def LCTRO.H : (V : Type) → [Fintype V] → [LinearOrder V] → Finset (Finset V) → ℕ → Type :=
fun (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) ↦
  ↥(LCTRO.Z V X k) ⧸ Submodule.comap (LCTRO.Z V X k).subtype (LCTRO.B V X k)
```

Uses: [`LCTRO.Z`](VERIFY-DEFINITIONS.md#def-lctro-z), [`LCTRO.B`](VERIFY-DEFINITIONS.md#def-lctro-b), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc).

<a id="def-lctro-instaddcommgrouph"></a>
**`LCTRO.instAddCommGroupH`** (line 48). 

```lean
@[instance_reducible] def LCTRO.instAddCommGroupH : (V : Type) →
  [inst : Fintype V] → [inst_1 : LinearOrder V] → (X : Finset (Finset V)) → (k : ℕ) → AddCommGroup (LCTRO.H V X k) :=
fun (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) ↦ id inferInstance
```

Uses: [`LCTRO.Z`](VERIFY-DEFINITIONS.md#def-lctro-z), [`LCTRO.B`](VERIFY-DEFINITIONS.md#def-lctro-b), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h).

<a id="def-lctro-instmodulerath"></a>
**`LCTRO.instModuleRatH`** (line 50). 

```lean
@[instance_reducible] def LCTRO.instModuleRatH : (V : Type) →
  [inst : Fintype V] → [inst_1 : LinearOrder V] → (X : Finset (Finset V)) → (k : ℕ) → _root_.Module ℚ (LCTRO.H V X k) :=
fun (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) ↦ id inferInstance
```

Uses: [`LCTRO.Z`](VERIFY-DEFINITIONS.md#def-lctro-z), [`LCTRO.B`](VERIFY-DEFINITIONS.md#def-lctro-b), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h).

<a id="def-lctro-hcls"></a>
**`LCTRO.hcls`** (line 53). 

```lean
def LCTRO.hcls : (V : Type) →
  [inst : Fintype V] →
    [inst_1 : LinearOrder V] → (X : Finset (Finset V)) → (k : ℕ) → ↥(LCTRO.Z V X k) → LCTRO.H V X k :=
fun (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) (z : ↥(LCTRO.Z V X k)) ↦
  Submodule.Quotient.mk z
```

Uses: [`LCTRO.Z`](VERIFY-DEFINITIONS.md#def-lctro-z), [`LCTRO.B`](VERIFY-DEFINITIONS.md#def-lctro-b), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h).

<a id="def-lctre-rchi"></a>
**`LCTRE.rchi`** (line 692). 

```lean
def LCTRE.rchi : {V : Type} → Finset (Finset V) → ℤ :=
fun {V : Type} (X : Finset (Finset V)) ↦ ∑ A ∈ X, -(-1) ^ A.card
```

## File `Library/Steps/P1o5.lean`

<a id="def-p1of-laml"></a>
**`P1OF.lamL`** (line 17). `λ` of Section 4.1 on a label, the colour forgotten: `λ(b) = Σ_{j ∈ J} b_j ω_j - Σ_{i ∈ K} b_i ω_i`, where `J` is the class of the black nodes (colour `true`) and `K` the class of the white nodes (colour `false`); this is `TWU.lamV χ` (`λ(α_i) = ε_i ω_i`, `ε_i = 1` on black and `-1` on white nodes, `ω_i` the fundamental weights).

```lean
def P1OF.lamL : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) × ℕ → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (a : (B →₀ ℝ) × ℕ) ↦
  TWU.lamV χ a.1
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`TWU.lamV`](VERIFY-DEFINITIONS.md#def-twu-lamv).

<a id="def-p1of-rp"></a>
**`P1OF.RP`** (line 24). `t_J` fixes `-α_i` for `i ∈ K` and is `c_J` elsewhere, `t_K` likewise.

```lean
def P1OF.RP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : B →₀ ℝ) ↦
  if ∃ (j : B), χ.colour j = true ∧ x = F16.simpleRoot j then -x
  else
    if ∃ (i : B), χ.colour i = false ∧ x = -F16.simpleRoot i then -x
    else ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true)) x
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-p1of-rotp"></a>
**`P1OF.rotP`** (line 34). `b^k ↦ b^(k+1)` for a positive root `b` and `k < m`; on `b^m` and on `-α_i` it is `t_K t_J` (`RP`), the result getting the colour `1`.

```lean
def P1OF.rotP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  if a.1 ∈ F16.positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (P1OF.RP χ a.1, 1)
```

Uses: [`P1OF.RP`](VERIFY-DEFINITIONS.md#def-p1of-rp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-p1of-compatp"></a>
**`P1OF.CompatP`** (line 40). the `R`-invariant relation in which `-α_i` and `a` are compatible iff `a_i = 0`, in the exists form: for some `n` and `i`, `R^n a = -α_i` and the `α_i`-coefficient of `R^n b` is `0` (that the relation exists and is symmetric, and every orbit meets a `-α_i`, is cited).

```lean
def P1OF.CompatP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a b : (B →₀ ℝ) × ℕ) ↦
  ∃ (n : ℕ) (i : B), (P1OF.rotP χ m)^[n] a = (-F16.simpleRoot i, 1) ∧ ((P1OF.rotP χ m)^[n] b).1 i = 0
```

Uses: [`P1OF.rotP`](VERIFY-DEFINITIONS.md#def-p1of-rotp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-p1of-gammap"></a>
**`P1OF.gammaP`** (line 48). 

```lean
def P1OF.gammaP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Finset (Finset ((B →₀ ℝ) × ℕ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {f ∈ (FUSS.labelsM cs m).powerset | ∀ a ∈ f, ∀ b ∈ f, a ≠ b → P1OF.CompatP χ m a b}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`P1OF.CompatP`](VERIFY-DEFINITIONS.md#def-p1of-compatp).

<a id="def-p1of-inslice"></a>
**`P1OF.InSlice`** (line 59). `1 ≤ s ≤ h` (`h = χ.order`, the order of `c_J c_K`) and `b = c_J c_K c_J ⋯ α_i` (`s - 1` factors, starting with `c_J`) with `i ∈ J` for `s` odd and `i ∈ K` for `s` even.

```lean
def P1OF.InSlice : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (s : ℕ)
    (b : B →₀ ℝ) ↦
  1 ≤ s ∧
    s ≤ χ.order ∧
      ∃ (i : B),
        χ.colour i = decide (s % 2 = 1) ∧
          ((F16.CoxeterSystem.geometricRepresentation cs) (F16.altProd (χ.prod true) (χ.prod false) (s - 1)))
              (F16.simpleRoot i) =
            b
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.altProd`](VERIFY-DEFINITIONS.md#def-f16-altprod), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-p1of-sliceof"></a>
**`P1OF.sliceOf`** (line 65). The slice of a root:

```lean
def P1OF.sliceOf : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B →₀ ℝ) ↦
  sInf {s : ℕ | P1OF.InSlice χ s b}
```

Uses: [`P1OF.InSlice`](VERIFY-DEFINITIONS.md#def-p1of-inslice), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p1of-pos"></a>
**`P1OF.pos`** (line 70). `pos(-α_i) = 0` for `i ∈ K`, `pos(b^k) = s + (k - 1) h` for `b` in slice `s`, and `pos(-α_j) = m h + 1` for `j ∈ J`.

```lean
def P1OF.pos : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  if ∃ (i : B), χ.colour i = false ∧ a.1 = -F16.simpleRoot i then 0
  else
    if ∃ (j : B), χ.colour j = true ∧ a.1 = -F16.simpleRoot j then m * χ.order + 1
    else P1OF.sliceOf χ a.1 + (a.2 - 1) * χ.order
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.sliceOf`](VERIFY-DEFINITIONS.md#def-p1of-sliceof), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-p1of-pf"></a>
**`P1OF.pf`** (line 109). The face `[f, z] = {(a, z λ(a)) : a ∈ f}` (Section 5.1), a vertex being (root, colour, point).

```lean
def P1OF.pf : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) ↦
  Finset.image
    (fun (a : (B →₀ ℝ) × ℕ) ↦
      { root := a.1, colour := a.2, pt := ((F16.CoxeterSystem.geometricRepresentation cs) z) (P1OF.lamL χ a) })
    f
```

Uses: [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-p1of-cpfl"></a>
**`P1OF.cpfL`** (line 115). `CPF^(m)(W)` as in Section 5.1: the faces `[f, z]`, `f` a face of the `m`-cluster complex `gammaP`, `z ∈ W`.

```lean
def P1OF.cpfL : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Finset.image (fun (p : Finset ((B →₀ ℝ) × ℕ) × W) ↦ P1OF.pf χ p.1 p.2) (P1OF.gammaP χ m ×ˢ Finset.univ)
```

Uses: [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`P1OF.pf`](VERIFY-DEFINITIONS.md#def-p1of-pf), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

## File `Library/Steps/P5c511s.lean`

<a id="def-p5c511s-realization"></a>
**`P5C511S.Realization`** (line 16). The geometric realization of a finite complex: the points of `A → ℝ` with non-negative coordinates, supported in a face, adding up to 1 over it.

```lean
def P5C511S.Realization : {A : Type} → Finset (Finset A) → Set (A → ℝ) :=
fun {A : Type} (Δ : Finset (Finset A)) ↦
  {t : A → ℝ | (∀ (a : A), 0 ≤ t a) ∧ ∃ s ∈ Δ, (∀ a ∉ s, t a = 0) ∧ ∑ a ∈ s, t a = 1}
```

## File `Library/Steps/P7c55s.lean`

<a id="def-p7c55s-complexof"></a>
**`P7C55S.complexOf`** (line 19). The abstract simplicial complex of the family `K`, on the vertices that occur in `K`: a nonempty finite set of vertices is a face when it lies in a member of `K`.

```lean
def P7C55S.complexOf : {V : Type} →
  [inst : DecidableEq V] → (K : Finset (Finset V)) → AbstractSimplicialComplex ↥(K.biUnion id) :=
fun {V : Type} [DecidableEq V] (K : Finset (Finset V)) ↦
  { faces := {s : Finset ↥(K.biUnion id) | s.Nonempty ∧ ∃ σ ∈ K, ∀ v ∈ s, ↑v ∈ σ}, isRelLowerSet_faces := ⋯,
    singleton_mem := ⋯ }
```

<a id="def-p7c55s-realization"></a>
**`P7C55S.Realization`** (line 30). The geometric realization of `K` (the empty space when `K` has no vertex).

```lean
@[reducible] def P7C55S.Realization : {V : Type} → [DecidableEq V] → Finset (Finset V) → Type :=
fun {V : Type} [DecidableEq V] (K : Finset (Finset V)) ↦ (P7C55S.complexOf K).Realization
```

Uses: [`AbstractSimplicialComplex.Realization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-realization), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof).

<a id="def-p7c55s-spherewedgetop"></a>
**`P7C55S.sphereWedgeTop`** (line 34). The wedge of `k` spheres of dimension `d`, as an object of `TopCat`; in dimension `d < 0` it is the empty space (the sphere of dimension `-1`).

```lean
def P7C55S.sphereWedgeTop : ℤ → ℕ → TopCat :=
fun (d : ℤ) (k : ℕ) ↦ if d < 0 then ↧Empty else TopCat.sphereWedge fun (x : ULift.{0, 0} (Fin k)) ↦ d.toNat
```

Uses: [`TopCat.sphereWedge`](VERIFY-DEFINITIONS.md#def-topcat-spherewedge).

<a id="def-p7c55s-spherewedge"></a>
**`P7C55S.SphereWedge`** (line 39). The wedge of `k` spheres of dimension `d` as a space.

```lean
@[reducible] def P7C55S.SphereWedge : ℤ → ℕ → Type :=
fun (d : ℤ) (k : ℕ) ↦ ↑(P7C55S.sphereWedgeTop d k)
```

Uses: [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop).

## File `Library/Steps/Printbr.lean`

<a id="def-fuss-fussvtx"></a>
**`FUSS.FussVtx`** (line 14). A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`.

```lean
structure FUSS.FussVtx (B : Type) : Type
number of parameters: 1
fields:
  FUSS.FussVtx.root : B →₀ ℝ
  FUSS.FussVtx.colour : ℕ
  FUSS.FussVtx.pt : B →₀ ℝ
constructor:
  FUSS.FussVtx.mk {B : Type} (root : B →₀ ℝ) (colour : ℕ) (pt : B →₀ ℝ) : FUSS.FussVtx B
```

<a id="def-fuss-fussvtx-linearorder"></a>
**`FUSS.FussVtx.linearOrder`** (line 23). A linear order on the vertices;.

```lean
@[instance_reducible] def FUSS.FussVtx.linearOrder : (B : Type) → LinearOrder (FUSS.FussVtx B) :=
fun (B : Type) ↦ IsWellOrder.linearOrder WellOrderingRel
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fuss-labelsm"></a>
**`FUSS.labelsM`** (line 35). `(β, k)` with `β` a positive root and `1 ≤ k ≤ m`, and `(-α_i, 1)` with `α_i` a simple root: a negative simple root has the one colour `1`.

```lean
def FUSS.labelsM : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → [Finite W] → CoxeterSystem M W → ℕ → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) ↦
  {a ∈ F16.aPos cs ×ˢ Finset.Icc 1 m | a.1 ∈ F16.positiveRoots cs ∨ a.2 = 1}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

## File `Library/Steps/Qgflats.lean`

<a id="def-qgfan-op"></a>
**`QGFan.op`** (line 8134). The opposite colouring.

```lean
def QGFan.op : {I W : Type} →
  [inst : Group W] → {M : CoxeterMatrix I} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.Bicolouring cs :=
fun {I W : Type} [Group W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  { colour := fun (i : I) ↦ !χ.colour i, comm := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/R3even.lean`

<a id="def-r3even-fus"></a>
**`R3EVEN.fuS`** (line 19). The reflection `S` on the point vertices `(a, p)`.

```lean
def R3EVEN.fuS : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  if ∃ (i : B), χ.colour i = false ∧ v.root = -F16.simpleRoot i then { root := -v.root, colour := m, pt := -v.pt }
  else
    if ∃ (j : B), χ.colour j = true ∧ v.root = -F16.simpleRoot j then v
    else
      if ∃ (i : B), χ.colour i = false ∧ v.root = F16.simpleRoot i then
        if v.colour < m then { root := v.root, colour := m - v.colour, pt := v.pt }
        else { root := -v.root, colour := 1, pt := -v.pt }
      else
        { root := ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) v.root, colour := m + 1 - v.colour,
          pt := -v.pt }
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-r3even-fur"></a>
**`R3EVEN.fuR`** (line 29). The rotation `R` on the point vertices: the point is kept, except that it is negated in the two cases `α_j^m ↦ -α_j`, `j ∈ J`, and `-α_i ↦ α_i^1`, `i ∈ K`, where the root is negated.

```lean
def R3EVEN.fuR : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  if v.root ∈ F16.positiveRoots cs ∧ v.colour < m then { root := v.root, colour := v.colour + 1, pt := v.pt }
  else
    if
        (∃ (j : B), χ.colour j = true ∧ v.root = F16.simpleRoot j) ∨
          ∃ (i : B), χ.colour i = false ∧ v.root = -F16.simpleRoot i then
      { root := -v.root, colour := 1, pt := -v.pt }
    else
      { root := ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true)) v.root, colour := 1,
        pt := v.pt }
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-r3even-fuact"></a>
**`R3EVEN.fuAct`** (line 39). `w ∈ W` on the point vertices: `(a, p) ↦ (a, w p)`.

```lean
def R3EVEN.fuAct : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (v : FUSS.FussVtx B) ↦
  { root := v.root, colour := v.colour, pt := ((F16.CoxeterSystem.geometricRepresentation cs) w) v.pt }
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/Steps/Reduce.lean`

<a id="def-reduce-hp"></a>
**`REDUCE.HP`** (line 20). The product of the open upper half-planes, `{w ∈ ℂ^n : Im w_i > 0 for all i}`.

```lean
def REDUCE.HP : (B : Type) → Set (B → ℂ) :=
fun (B : Type) ↦ {w : B → ℂ | ∀ (i : B), 0 < (w i).im}
```

<a id="def-reduce-tframe"></a>
**`REDUCE.TFrame`** (line 23). `g` is a frame of the map `Γ : HP → V_ℂ^reg / W` at the point `w`, for the lift `e` of `Γ(w)`: `n` solutions of `Sol(W)` near `e` with independent gradients, and `g(e') = w'` for all `w'` near `w` and all lifts `e'` near `e` of `Γ(w')`.

```lean
def REDUCE.TFrame : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs →
                ((B → ℂ) → CLFOLDOPP.Orb cs) → (B → ℂ) → ↑(CLCHART.Reg cs) → ((B → ℂ) → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (Γ : (B → ℂ) → CLFOLDOPP.Orb cs) (w : B → ℂ) (e : ↑(CLCHART.Reg cs))
    (g : (B → ℂ) → B → ℂ) ↦
  Γ w = CLFOLDOPP.oc cs e ∧
    CLMAXI.IsFrame cs χ g e ∧
      ∀ᶠ (p : (B → ℂ) × ↑(CLCHART.Reg cs)) in nhds (w, e), Γ p.1 = CLFOLDOPP.oc cs p.2 → g (CLFOLDOPP.vc cs ↑p.2) = p.1
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc).

<a id="def-reduce-istube"></a>
**`REDUCE.IsTube`** (line 27). HP → V_ℂ^reg / W`, one for each cluster list `c`, and a real form `R` of the solutions.`.

```lean
structure REDUCE.IsTube {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ))
  (Γ : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs) : Prop
number of parameters: 11
fields:
  REDUCE.IsTube.real : ∃ (c : B → B →₀ ℝ) (w : B → ℂ) (e : ↑(CLCHART.Reg cs)) (g : (B → ℂ) → B → ℂ),
      FANCHAR.Lists χ c ∧ w ∈ REDUCE.HP B ∧ REDUCE.TFrame cs χ (Γ c) w e g ∧ ∀ (i : B), (fun (z : B → ℂ) ↦ g z i) ∈ R e
  REDUCE.IsTube.cont : ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ContinuousOn (Γ c) (REDUCE.HP B)
  REDUCE.IsTube.flat : ∀ (c : B → B →₀ ℝ),
      FANCHAR.Lists χ c →
        ∀ w ∈ REDUCE.HP B,
          ∀ (e : ↑(CLCHART.Reg cs)), Γ c w = CLFOLDOPP.oc cs e → ∃ (g : (B → ℂ) → B → ℂ), REDUCE.TFrame cs χ (Γ c) w e g
  REDUCE.IsTube.wall : ∀ (c c' : B → B →₀ ℝ) (k : B),
      CLJUMP.IsFlipAt χ c c' k →
        ∀ (w : B → ℂ),
          (w k).im = 0 →
            (w k).re < 0 →
              (∀ (i : B), i ≠ k → 0 < (w i).im) →
                ∃ (o : CLFOLDOPP.Orb cs),
                  Filter.Tendsto (Γ c) (nhdsWithin w (REDUCE.HP B)) (nhds o) ∧
                    Filter.Tendsto (Γ c')
                      (nhdsWithin (((CLHALF.Gm cs χ c c').map Complex.ofReal).mulVec w) (REDUCE.HP B)) (nhds o)
  REDUCE.IsTube.inj : ∀ (c d : B → B →₀ ℝ),
      FANCHAR.Lists χ c →
        FANCHAR.Lists χ d →
          ∀ w ∈ REDUCE.HP B, ∀ w' ∈ REDUCE.HP B, Γ c w = Γ d w' → ∃ (e : Equiv.Perm B), d = c ∘ ⇑e ∧ w' = w ∘ ⇑e
  REDUCE.IsTube.perm : ∀ (c : B → B →₀ ℝ),
      FANCHAR.Lists χ c → ∀ (e : Equiv.Perm B), ∀ w ∈ REDUCE.HP B, Γ (c ∘ ⇑e) (w ∘ ⇑e) = Γ c w
constructor:
  REDUCE.IsTube.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)}
    {Γ : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs}
    (real :
      ∃ (c : B → B →₀ ℝ) (w : B → ℂ) (e : ↑(CLCHART.Reg cs)) (g : (B → ℂ) → B → ℂ),
        FANCHAR.Lists χ c ∧
          w ∈ REDUCE.HP B ∧ REDUCE.TFrame cs χ (Γ c) w e g ∧ ∀ (i : B), (fun (z : B → ℂ) ↦ g z i) ∈ R e)
    (cont : ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ContinuousOn (Γ c) (REDUCE.HP B))
    (flat :
      ∀ (c : B → B →₀ ℝ),
        FANCHAR.Lists χ c →
          ∀ w ∈ REDUCE.HP B,
            ∀ (e : ↑(CLCHART.Reg cs)),
              Γ c w = CLFOLDOPP.oc cs e → ∃ (g : (B → ℂ) → B → ℂ), REDUCE.TFrame cs χ (Γ c) w e g)
    (wall :
      ∀ (c c' : B → B →₀ ℝ) (k : B),
        CLJUMP.IsFlipAt χ c c' k →
          ∀ (w : B → ℂ),
            (w k).im = 0 →
              (w k).re < 0 →
                (∀ (i : B), i ≠ k → 0 < (w i).im) →
                  ∃ (o : CLFOLDOPP.Orb cs),
                    Filter.Tendsto (Γ c) (nhdsWithin w (REDUCE.HP B)) (nhds o) ∧
                      Filter.Tendsto (Γ c')
                        (nhdsWithin (((CLHALF.Gm cs χ c c').map Complex.ofReal).mulVec w) (REDUCE.HP B)) (nhds o))
    (inj :
      ∀ (c d : B → B →₀ ℝ),
        FANCHAR.Lists χ c →
          FANCHAR.Lists χ d →
            ∀ w ∈ REDUCE.HP B, ∀ w' ∈ REDUCE.HP B, Γ c w = Γ d w' → ∃ (e : Equiv.Perm B), d = c ∘ ⇑e ∧ w' = w ∘ ⇑e)
    (perm :
      ∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ∀ (e : Equiv.Perm B), ∀ w ∈ REDUCE.HP B, Γ (c ∘ ⇑e) (w ∘ ⇑e) = Γ c w) :
    REDUCE.IsTube cs χ R Γ
```

Uses: [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`REDUCE.TFrame`](VERIFY-DEFINITIONS.md#def-reduce-tframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLHALF.Gm`](VERIFY-DEFINITIONS.md#def-clhalf-gm), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`REDUCE.HP`](VERIFY-DEFINITIONS.md#def-reduce-hp).

<a id="def-reduce-tubestar"></a>
**`REDUCE.TubeStar`** (line 43). 

```lean
def REDUCE.TubeStar : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → CLFOLDOPP.Orb cs),
    CLMAXI.IsRealForm cs χ R ∧ REDUCE.IsTube cs χ R Γ
```

Uses: [`REDUCE.IsTube`](VERIFY-DEFINITIONS.md#def-reduce-istube), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLMAXI.IsRealForm`](VERIFY-DEFINITIONS.md#def-clmaxi-isrealform).

## File `Library/Steps/Reflhbase.lean`

<a id="def-reflh-hcmw"></a>
**`REFLH.HCMW`** (line 22). `K` is pure of dimension `n - 1`, Cohen-Macaulay over `ℤ` and homotopy Cohen-Macaulay; and for each face `A` of `K` the link of `A` has dimension `n - |A| - 1` and is homotopy equivalent to a wedge of `|χ~(lk A)|` spheres of this dimension.

```lean
def REFLH.HCMW : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℤ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℤ) ↦
  F1.IsPure K ∧
    F1.dim K = n - 1 ∧
      F1.IsCM K ∧
        REM8.IsHCM K ∧
          ∀ A ∈ K,
            ↑A.card ≤ n ∧
              F1.dim (F1.link K A) = n - ↑A.card - 1 ∧
                Nonempty
                  (ContinuousMap.HomotopyEquiv (P7C55S.Realization (F1.link K A))
                    (P7C55S.SphereWedge (n - ↑A.card - 1) (LCTRE.rchi (F1.link K A)).natAbs))
```

Uses: [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`REM8.IsHCM`](VERIFY-DEFINITIONS.md#def-rem8-ishcm), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

## File `Library/Steps/Reflx.lean`

<a id="def-reflx-vt"></a>
**`REFLX.Vt`** (line 22). The type of the vertices of `CPF(W)`.

```lean
@[reducible] def REFLX.Vt : F18.CoxFactor → Type :=
fun (Q : F18.CoxFactor) ↦ ↥(F16.verts (F16.cpf Q.cs Q.chi))
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-reflx-mp"></a>
**`REFLX.mp`** (line 26). The map `F ∘ w` of the vertices of `CPF(W)`, for a permutation `F` of these vertices.

```lean
def REFLX.mp : (Q : F18.CoxFactor) → Equiv.Perm (REFLX.Vt Q) → Q.G → F16.CPFVtx Q.B → F16.CPFVtx Q.B :=
fun (Q : F18.CoxFactor) (F : Equiv.Perm (REFLX.Vt Q)) (w : Q.G) (v : F16.CPFVtx Q.B) ↦
  if h : F16.act Q.cs w v ∈ F16.verts (F16.cpf Q.cs Q.chi) then ↑(F ⟨F16.act Q.cs w v, h⟩) else v
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`REFLX.Vt`](VERIFY-DEFINITIONS.md#def-reflx-vt), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-reflx-kf"></a>
**`REFLX.KF`** (line 30). `K(F, w)`: the orbit complex of the map `F ∘ w` on `CPF(W)`.

```lean
def REFLX.KF : (Q : F18.CoxFactor) → Equiv.Perm (REFLX.Vt Q) → Q.G → Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B))) :=
fun (Q : F18.CoxFactor) (F : Equiv.Perm (REFLX.Vt Q)) (w : Q.G) ↦ F16.orbitC (F16.cpf Q.cs Q.chi) (REFLX.mp Q F w)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`REFLX.Vt`](VERIFY-DEFINITIONS.md#def-reflx-vt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`REFLX.mp`](VERIFY-DEFINITIONS.md#def-reflx-mp).

## File `Library/Steps/Rem8.lean`

<a id="def-rem8-isconn"></a>
**`REM8.IsConn`** (line 4242). (So for `k ≥ 0` it is path connected and `π_j(X, x) = 0` for `1 ≤ j ≤ k`.) For `k ≤ -2` there is no condition.

```lean
def REM8.IsConn : (X : Type) → [TopologicalSpace X] → ℤ → Prop :=
fun (X : Type) [TopologicalSpace X] (k : ℤ) ↦
  (-1 ≤ k → Nonempty X) ∧ ∀ (j : ℕ), ↑j ≤ k → ∀ (f : C(↑(Metric.sphere 0 1), X)), f.Nullhomotopic
```

<a id="def-rem8-ishcm"></a>
**`REM8.IsHCM`** (line 4246). for each face `s`, the empty face included, the geometric realization of the link of `s` is `(dim lk s - 1)`-connected.

```lean
def REM8.IsHCM : {V : Type} → [LinearOrder V] → Finset (Finset V) → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) ↦
  F1.IsComplex K ∧ ∀ s ∈ K, REM8.IsConn (↑(P5C511S.Realization (F1.link K s))) (F1.dim (F1.link K s) - 1)
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`REM8.IsConn`](VERIFY-DEFINITIONS.md#def-rem8-isconn), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

## File `Library/Steps/Rotcm.lean`

<a id="def-rotcm-inv"></a>
**`ROTCM.Inv`** (line 36). `s` is invariant under every map of the set `𝒯`.

```lean
def ROTCM.Inv.{u_1} : {V : Type u_1} → [LinearOrder V] → Set (V → V) → Finset V → Prop :=
fun {V : Type u_1} [LinearOrder V] (𝒯 : Set (V → V)) (s : Finset V) ↦ ∀ T ∈ 𝒯, Finset.image T s = s
```

<a id="def-rotcm-atomss"></a>
**`ROTCM.atomsS`** (line 40). The atoms of a complex `Y` under a set `𝒯` of vertex maps: the minimal nonempty faces that are invariant under every map of `𝒯`.

```lean
def ROTCM.atomsS.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Set (V → V) → Finset (Finset V) :=
fun {V : Type u_1} [LinearOrder V] (Y : Finset (Finset V)) (𝒯 : Set (V → V)) ↦
  {s ∈ Y | s.Nonempty ∧ ROTCM.Inv 𝒯 s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → ROTCM.Inv 𝒯 t → t = s}
```

Uses: [`ROTCM.Inv`](VERIFY-DEFINITIONS.md#def-rotcm-inv).

<a id="def-rotcm-orbits"></a>
**`ROTCM.orbitS`** (line 44). The orbit complex of `Y` under `𝒯`: the vertices are the atoms, and a set of atoms is a face if and only if its union is a face of `Y`.

```lean
def ROTCM.orbitS.{u_1} : {V : Type u_1} →
  [LinearOrder V] → Finset (Finset V) → Set (V → V) → Finset (Finset (F16.AtomOf V)) :=
fun {V : Type u_1} [LinearOrder V] (Y : Finset (Finset V)) (𝒯 : Set (V → V)) ↦
  {A ∈ (Finset.map (F16.AtomOf.emb V) (ROTCM.atomsS Y 𝒯)).powerset | A.biUnion F16.AtomOf.val ∈ Y}
```

Uses: [`ROTCM.atomsS`](VERIFY-DEFINITIONS.md#def-rotcm-atomss), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.AtomOf.emb`](VERIFY-DEFINITIONS.md#def-f16-atomof-emb).

<a id="def-rotcm-rowt"></a>
**`ROTCM.rowT`** (line 54). the vertex map `R^j ∘ u` of `CPF(W)`, for `p = (j, u)`.

```lean
def ROTCM.rowT : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ × W → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℕ × W) (v : F16.CPFVtx B) ↦
  (F16.Rx χ)^[p.1] (F16.act cs p.2 v)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rotcm-rotl"></a>
**`ROTCM.rotL`** (line 57). multiplication by `exp(iθ)` on `V ⊗ ℂ = V × V` (real part, imaginary part).

```lean
def ROTCM.rotL : (B : Type) → ℝ → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun (B : Type) (θ : ℝ) ↦
  (Real.cos θ • LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ) - Real.sin θ • LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ)).prod
    (Real.sin θ • LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ) + Real.cos θ • LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ))
```

<a id="def-rotcm-fixset"></a>
**`ROTCM.fixSet`** (line 77). the points of `V` that every element of `D` fixes.

```lean
def ROTCM.fixSet : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set W → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (D : Set W) ↦
  ⨅ g ∈ D, ((F16.CoxeterSystem.geometricRepresentation cs) g - 1).ker
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-rotcm-cpfon"></a>
**`ROTCM.cpfOn`** (line 81). the part of `CPF(W)` over a subspace `Y` of `V`: the faces with all points in `Y`.

```lean
def ROTCM.cpfOn : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Finset (Finset (F16.CPFVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  {s ∈ F16.cpf cs χ | ∀ v ∈ s, v.pt ∈ Y}
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

## File `Library/Steps/Rothom.lean`

<a id="def-rothom-vs"></a>
**`ROTHOM.Vs`** (line 742). the vertices of a complex, as a type.

```lean
@[reducible] def ROTHOM.Vs : {V : Type} → [LinearOrder V] → Finset (Finset V) → Type :=
fun {V : Type} [LinearOrder V] (Y : Finset (Finset V)) ↦ ↥(F16.verts Y)
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-rothom-xs"></a>
**`ROTHOM.Xs`** (line 745). the complex on its own vertices.

```lean
def ROTHOM.Xs : {V : Type} → [inst : LinearOrder V] → (Y : Finset (Finset V)) → Finset (Finset (ROTHOM.Vs Y)) :=
fun {V : Type} [LinearOrder V] (Y : Finset (Finset V)) ↦
  {s : Finset (ROTHOM.Vs Y) | Finset.map (Function.Embedding.subtype fun (v : V) ↦ v ∈ F16.verts Y) s ∈ Y}
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`ROTHOM.Vs`](VERIFY-DEFINITIONS.md#def-rothom-vs).

<a id="def-rothom-zeta"></a>
**`ROTHOM.zeta`** (line 820). `ζ = exp(π i/(h + 2))`.

```lean
def ROTHOM.zeta : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℂ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  Complex.exp (↑Real.pi * Complex.I / (↑χ.order + 2))
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rothom-vc"></a>
**`ROTHOM.VC`** (line 824). the complex space `V_ℂ = ℂ ⊗ V`.

```lean
@[reducible] def ROTHOM.VC : Type → Type :=
fun (B : Type) ↦ TensorProduct ℝ ℂ (B →₀ ℝ)
```

<a id="def-rothom-linc"></a>
**`ROTHOM.linC`** (line 827). the linear map `x ↦ ζ^(2 j) u x` on `V_ℂ`, for the pair `p = (j, u)`.

```lean
def ROTHOM.linC : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ × W → ROTHOM.VC B →ₗ[ℂ] ROTHOM.VC B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℕ × W) ↦
  ROTHOM.zeta χ ^ (2 * p.1) • LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2)
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`ROTHOM.zeta`](VERIFY-DEFINITIONS.md#def-rothom-zeta), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rothom-ec"></a>
**`ROTHOM.EC`** (line 831). the common fixed space `E = { x ∈ V_ℂ : ζ^(2 j) u x = x for all (j, u) ∈ H }`.

```lean
def ROTHOM.EC : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (ℕ × W) → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (H : Set (ℕ × W)) ↦
  ⨅ p ∈ H, (ROTHOM.linC χ p - 1).ker
```

Uses: [`ROTHOM.linC`](VERIFY-DEFINITIONS.md#def-rothom-linc), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rothom-indmap"></a>
**`ROTHOM.IndMap`** (line 1039). `φ` is the family of the maps that the permutation `γ` of the vertices of `K` induces on the reduced rational homology of `K` (index `k` is degree `k - 1`): the class of a cycle `z` goes to the class of the cycle `γ z`.

```lean
def ROTHOM.IndMap : {V : Type} →
  [inst : LinearOrder V] →
    (K : Finset (Finset V)) →
      Equiv.Perm (ROTHOM.Vs K) →
        ((k : ℕ) → LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k →ₗ[ℚ] LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k) → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (γ : Equiv.Perm (ROTHOM.Vs K))
    (φ : (k : ℕ) → LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k →ₗ[ℚ] LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k) ↦
  ∀ (k : ℕ) (z z' : ↥(LCTRO.Z (ROTHOM.Vs K) (ROTHOM.Xs K) k)),
    ↑z' = (LCTRO.gC (ROTHOM.Xs K) γ k) ↑z →
      (φ k) (LCTRO.hcls (ROTHOM.Vs K) (ROTHOM.Xs K) k z) = LCTRO.hcls (ROTHOM.Vs K) (ROTHOM.Xs K) k z'
```

Uses: [`LCTRO.gC`](VERIFY-DEFINITIONS.md#def-lctro-gc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`LCTRO.hcls`](VERIFY-DEFINITIONS.md#def-lctro-hcls), [`LCTRO.Z`](VERIFY-DEFINITIONS.md#def-lctro-z), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`ROTHOM.Xs`](VERIFY-DEFINITIONS.md#def-rothom-xs), [`ROTHOM.Vs`](VERIFY-DEFINITIONS.md#def-rothom-vs), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath).

<a id="def-rothom-actsby"></a>
**`ROTHOM.ActsBy`** (line 1046). `γ` is the action of the map `T` on the vertices of an orbit complex `K` (a vertex of `K` is a minimal invariant face; it goes to its image under `T`).

```lean
def ROTHOM.ActsBy : {V : Type} →
  [LinearOrder V] → (K : Finset (Finset (F16.AtomOf V))) → (V → V) → Equiv.Perm (ROTHOM.Vs K) → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset (F16.AtomOf V))) (T : V → V) (γ : Equiv.Perm (ROTHOM.Vs K)) ↦
  ∀ (a : ROTHOM.Vs K), (↑(γ a)).val = Finset.image T (↑a).val
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTHOM.Vs`](VERIFY-DEFINITIONS.md#def-rothom-vs).

<a id="def-rothom-indz"></a>
**`ROTHOM.IndZ`** (line 1263). `φ` is the map that the vertex map `f` induces on the reduced integral homology `H~_d(K; ℤ)`: the class of a cycle `z` goes to the class of the image chain `f_# z`, with `f_# [x_0, ..., x_d] = [f x_0, ..., f x_d]`.

```lean
def ROTHOM.IndZ : {V : Type} →
  [inst : LinearOrder V] →
    (K : Finset (Finset V)) → (d : ℤ) → (V → V) → (F1.homology K d →ₗ[ℤ] F1.homology K d) → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℤ) (f : V → V) (φ : F1.homology K d →ₗ[ℤ] F1.homology K d) ↦
  ∀ (z : ↥(F1.bd K d (d - 1)).ker),
    ∃ (h : (FANEQV.push K d f) ↑z ∈ (F1.bd K d (d - 1)).ker),
      φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨(FANEQV.push K d f) ↑z, h⟩
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`FANEQV.push`](VERIFY-DEFINITIONS.md#def-faneqv-push), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-rothom-tracez"></a>
**`ROTHOM.TRACEZ`** (line 1269). The claim (c) over `ℤ` for a complex `K` and a vertex map `f`: `f` induces a map on `H~_(s-1)(K; ℤ)`, and the trace of this map is `(-1)^s (-h - 1)^d`.

```lean
def ROTHOM.TRACEZ : {V : Type} → [LinearOrder V] → Finset (Finset V) → (V → V) → ℕ → ℕ → ℕ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (f : V → V) (s d h : ℕ) ↦
  (∃ (φ : F1.homology K (↑s - 1) →ₗ[ℤ] F1.homology K (↑s - 1)), ROTHOM.IndZ K (↑s - 1) f φ) ∧
    ∀ (φ : F1.homology K (↑s - 1) →ₗ[ℤ] F1.homology K (↑s - 1)),
      ROTHOM.IndZ K (↑s - 1) f φ → (LinearMap.trace ℤ (F1.homology K (↑s - 1))) φ = (-1) ^ s * (-↑h - 1) ^ d
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`ROTHOM.IndZ`](VERIFY-DEFINITIONS.md#def-rothom-indz), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-rothom-ima"></a>
**`ROTHOM.imA`** (line 1274). the map that `T` gives on the vertices of an orbit complex: the set `a` of vertices goes to its image `T(a)`.

```lean
def ROTHOM.imA : {V : Type} → [LinearOrder V] → (V → V) → F16.AtomOf V → F16.AtomOf V :=
fun {V : Type} [LinearOrder V] (T : V → V) (a : F16.AtomOf V) ↦ { val := Finset.image T a.val }
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof).

<a id="def-rothom-hom"></a>
**`ROTHOM.HOM`** (line 1548). The claims (a) and (b) for a complex `K`, a number `s` and the Coxeter number `h`.

```lean
def ROTHOM.HOM : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → ℕ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (s h : ℕ) ↦
  (F1.IsPure K ∧ F1.IsCM K ∧ F1.dim K = ↑s - 1) ∧
    LCTRE.rchi K = -(-↑h - 1) ^ s ∧
      (Module.Free ℤ (F1.homology K (↑s - 1)) ∧
          Module.Finite ℤ (F1.homology K (↑s - 1)) ∧ Module.finrank ℤ (F1.homology K (↑s - 1)) = (h + 1) ^ s) ∧
        ∀ (i : ℤ), i ≠ ↑s - 1 → Subsingleton (F1.homology K i)
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-rothom-trace"></a>
**`ROTHOM.TRACE`** (line 1559). The claim (c) for an orbit complex `K` and a map `T`; a vertex `a` of `K` goes to its image `T(a)` (`imA T`).

```lean
def ROTHOM.TRACE : {V : Type} → [LinearOrder V] → Finset (Finset (F16.AtomOf V)) → (V → V) → ℕ → ℕ → ℕ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset (F16.AtomOf V))) (T : V → V) (s d h : ℕ) ↦
  ROTHOM.TRACEZ K (ROTHOM.imA T) s d h ∧
    (∃ (γ : Equiv.Perm (ROTHOM.Vs K)), ROTHOM.ActsBy K T γ) ∧
      ∀ (γ : Equiv.Perm (ROTHOM.Vs K)),
        ROTHOM.ActsBy K T γ →
          (∃ (φ : (k : ℕ) → LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k →ₗ[ℚ] LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k),
              ROTHOM.IndMap K γ φ) ∧
            ∀ (φ : (k : ℕ) → LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k →ₗ[ℚ] LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) k),
              ROTHOM.IndMap K γ φ →
                (LinearMap.trace ℚ (LCTRO.H (ROTHOM.Vs K) (ROTHOM.Xs K) s)) (φ s) = (-1) ^ s * (-↑h - 1) ^ d
```

Uses: [`ROTHOM.IndMap`](VERIFY-DEFINITIONS.md#def-rothom-indmap), [`ROTHOM.imA`](VERIFY-DEFINITIONS.md#def-rothom-ima), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`ROTHOM.TRACEZ`](VERIFY-DEFINITIONS.md#def-rothom-tracez), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`ROTHOM.Xs`](VERIFY-DEFINITIONS.md#def-rothom-xs), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTHOM.ActsBy`](VERIFY-DEFINITIONS.md#def-rothom-actsby), [`ROTHOM.Vs`](VERIFY-DEFINITIONS.md#def-rothom-vs), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath).

<a id="def-rothom-ef"></a>
**`ROTHOM.EF`** (line 1590). the common fixed space in `V_ℂ` of a set `D ⊆ W` and of a set `H` of pairs: `g x = x` for `g ∈ D` and `ζ^(2 j) u x = x` for `(j, u) ∈ H`.

```lean
def ROTHOM.EF : (Q : F18.CoxFactor) → Set Q.G → Set (ℕ × Q.G) → Submodule ℂ (ROTHOM.VC Q.B) :=
fun (Q : F18.CoxFactor) (D : Set Q.G) (H : Set (ℕ × Q.G)) ↦ ROTHOM.EC Q.chi ((fun (g : Q.G) ↦ (0, g)) '' D ∪ H)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTHOM.EC`](VERIFY-DEFINITIONS.md#def-rothom-ec).

## File `Library/Steps/Rothty.lean`

<a id="def-rothty-wedges"></a>
**`ROTHTY.WEDGES`** (line 26). The claim on the homotopy type of a finite simplicial complex `K`, for the numbers `s` and `N`.

```lean
def ROTHTY.WEDGES : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → ℕ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (s N : ℕ) ↦
  Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization K) (P7C55S.SphereWedge (↑s - 1) ((N + 1) ^ s))) ∧
    (∀ σ ∈ K,
        σ.card ≤ s ∧
          F1.dim (F1.link K σ) = ↑s - ↑σ.card - 1 ∧
            Nonempty
              (ContinuousMap.HomotopyEquiv (P7C55S.Realization (F1.link K σ))
                (P7C55S.SphereWedge (↑s - ↑σ.card - 1) (LCTRE.rchi (F1.link K σ)).natAbs))) ∧
      REM8.IsHCM K
```

Uses: [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`REM8.IsHCM`](VERIFY-DEFINITIONS.md#def-rem8-ishcm), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

## File `Library/Steps/Sec9x.lean`

<a id="def-sec9x-th"></a>
**`SEC9X.th`** (line 19). The angle `θ = π/(h + 2)`.

```lean
def SEC9X.th : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  Real.pi / (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sec9x-tau"></a>
**`SEC9X.tau`** (line 23). The number `τ_x = t + 1 - t_x`.

```lean
def SEC9X.tau : {B : Type} → ℤ → ℤ × B → ℤ :=
fun {B : Type} (t : ℤ) (x : ℤ × B) ↦ t + 1 - x.1
```

<a id="def-sec9x-carr"></a>
**`SEC9X.Carr`** (line 28). `X` with the numbers `b_x` is the set of Lemma 9.8 (1) for the node `i` and the time `t`: the elements of `X` are places at times in `[t - h, t + 1]` that are lifts of different and pairwise compatible labels (`Fam`), all `b_x` are positive, and `u - u' = Σ b_x l_x` for `u = l_(t-1,i)`, `u' = l_(t+1,i)`.

```lean
def SEC9X.Carr : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → B → Finset (ℤ × B) → (ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (t : ℤ) (i : B) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) ↦
  FANPLACE.Fam χ ω (t - ↑χ.order) X ∧
    (∀ x ∈ X, 0 < b x) ∧ FANPLACE.ll χ ω (t - 1, i) - FANPLACE.ll χ ω (t + 1, i) = ∑ x ∈ X, b x • FANPLACE.ll χ ω x
```

Uses: [`FANPLACE.Fam`](VERIFY-DEFINITIONS.md#def-fanplace-fam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sec9x-pij"></a>
**`SEC9X.pij`** (line 33). The number `p_ij = c Γ_ij - s Σ b_x cot(τ_x θ) ⟨d_(t,j), l_x⟩`.

```lean
def SEC9X.pij : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → Finset (ℤ × B) → (ℤ × B → ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) ↦
  Real.cos (SEC9X.th χ) * FANPLACE.Gm M i j -
    Real.sin (SEC9X.th χ) *
      ∑ x ∈ X, b x * Real.cot (↑(SEC9X.tau t x) * SEC9X.th χ) * FANPLACE.ip M (FANPLACE.dd χ (t, j)) (FANPLACE.ll χ ω x)
```

Uses: [`SEC9X.tau`](VERIFY-DEFINITIONS.md#def-sec9x-tau), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`SEC9X.th`](VERIFY-DEFINITIONS.md#def-sec9x-th), [`FANPLACE.Gm`](VERIFY-DEFINITIONS.md#def-fanplace-gm), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-sec9x-rx"></a>
**`SEC9X.rx`** (line 37). The number `r_x = s b_x / sin(τ_x θ)`.

```lean
def SEC9X.rx : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (ℤ × B → ℝ) → ℤ × B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ)
    (b : ℤ × B → ℝ) (x : ℤ × B) ↦
  Real.sin (SEC9X.th χ) * b x / Real.sin (↑(SEC9X.tau t x) * SEC9X.th χ)
```

Uses: [`SEC9X.tau`](VERIFY-DEFINITIONS.md#def-sec9x-tau), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`SEC9X.th`](VERIFY-DEFINITIONS.md#def-sec9x-th).

<a id="def-sec9x-isn"></a>
**`SEC9X.IsN`** (line 41). `N` is the matrix `(N_ij)` of Section 9.4: `N_ij = p_ij + Σ r_x`, with `p_ij = 0` for `j ∉ I_t` and the sum over the places `x = (t_x, j)` in `X_i`; for each node `i` and each `t` with `i ∈ I_(t-1)`.

```lean
def SEC9X.IsN : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) ↦
  ∀ (i : B) (t : ℤ),
    FANPLACE.Pl χ (t - 1, i) →
      ∀ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
        SEC9X.Carr χ ω t i X b →
          ∀ (j : B),
            N i j =
              (if FANPLACE.Pl χ (t, j) then SEC9X.pij χ ω t X b i j else 0) + ∑ x ∈ X with x.2 = j, SEC9X.rx χ t b x
```

Uses: [`SEC9X.Carr`](VERIFY-DEFINITIONS.md#def-sec9x-carr), [`SEC9X.pij`](VERIFY-DEFINITIONS.md#def-sec9x-pij), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`SEC9X.rx`](VERIFY-DEFINITIONS.md#def-sec9x-rx).

## File `Library/Steps/Sign1gal.lean`

<a id="def-sginst-tc"></a>
**`SGINST.tc`** (line 2371). The colour of the time `t`.

```lean
def SGINST.tc : ℤ → Bool :=
fun (t : ℤ) ↦ decide (t % 2 = 1)
```

<a id="def-sginst-cox"></a>
**`SGINST.cox`** (line 2383). The Coxeter element `c = c_b c_w`.

```lean
def SGINST.cox : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → W :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) ↦
  χ.prod true * χ.prod false
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-sginst-rt"></a>
**`SGINST.rt`** (line 2390). The root of the node `i` at the time `t`.

```lean
def SGINST.rt : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℤ → B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (t : ℤ)
    (i : B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (HXT190.gT χ t)) (F16.simpleRoot i)
```

Uses: [`HXT190.gT`](VERIFY-DEFINITIONS.md#def-hxt190-gt), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Viii10a.lean`

<a id="def-viii10a-lbl"></a>
**`VIII10A.Lbl`** (line 17). The labels.

```lean
@[reducible] def VIII10A.Lbl : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦ ↥(F16.aPos cs)
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos).

<a id="def-viii10a-tt"></a>
**`VIII10A.TT`** (line 20). The set `𝒯` of the functions `φ ≥ 0` on the set of labels whose support consists of pairwise compatible labels.

```lean
def VIII10A.TT : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (VIII10A.Lbl cs → ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  {φ : VIII10A.Lbl cs → ℝ |
    (∀ (b : VIII10A.Lbl cs), 0 ≤ φ b) ∧ ∀ (b b' : VIII10A.Lbl cs), φ b ≠ 0 → φ b' ≠ 0 → b ≠ b' → F16.Compat χ ↑b ↑b'}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat).

<a id="def-viii10a-isg"></a>
**`VIII10A.IsG`** (line 27). `G i b` is the number `G_ab` for the label `a = c i` of the cluster `C` with the list `c` and each label `b`: for each lift of `b` (lift number `m`, time `T`) and the lifts of the labels of `C` with a time in `[T - h, T + 1]`, the root of the lift of `b` is the sum of `G_ab` times the roots of these lifts.

```lean
def VIII10A.IsG : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → VIII10A.Lbl cs → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (c : B → B →₀ ℝ) (G : B → VIII10A.Lbl cs → ℝ) ↦
  ∀ (b : VIII10A.Lbl cs) (m : ℤ) (n : B → ℤ),
    (∀ (i : B),
        FANCHAR.time χ (↑b) m - ↑χ.order ≤ FANCHAR.time χ (c i) (n i) ∧
          FANCHAR.time χ (c i) (n i) ≤ FANCHAR.time χ (↑b) m + 1) →
      FANCHAR.lft χ m ↑b = ∑ i : B, G i b • FANCHAR.lft χ (n i) (c i)
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii10a-qc"></a>
**`VIII10A.qC`** (line 33). The map `q_C`: `q_C(φ)_a = ∑_b G_ab φ(b)`, for `a = c i`.

```lean
def VIII10A.qC : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → (B → VIII10A.Lbl cs → ℝ) → (VIII10A.Lbl cs → ℝ) → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (G : B → VIII10A.Lbl cs → ℝ) (φ : VIII10A.Lbl cs → ℝ) (i : B) ↦
  ∑ b : VIII10A.Lbl cs, G i b * φ b
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-viii10a-gg"></a>
**`VIII10A.GG`** (line 805). the numbers `G_ab`.

```lean
def VIII10A.GG : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → B → VIII10A.Lbl cs → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) (i : B) (b : VIII10A.Lbl cs) ↦
  CLSTAB.col cs χ a (↑b) i
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLSTAB.col`](VERIFY-DEFINITIONS.md#def-clstab-col), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

## File `Library/Steps/Viii11j.lean`

<a id="def-viii11j-rp"></a>
**`VIII11J.rp`** (line 44). The printed vectors (formula (2.5) of both papers) of a vertex `v = (a, y)` of `CPF^(m)(W)`: `ρ_1(v) = ε(a) ζ^(m p(a)) y` (`b = false`) and `ρ_2(v) = ζ ρ_1(v)` (`b = true`), `ζ = exp(πi/(mh + 2))`.

```lean
def VIII11J.rp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → FUSS.FussVtx B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (b : Bool) (v : FUSS.FussVtx B) ↦
  (ROTCM.rotL B (Real.pi * (↑m * ↑(P1OF.pos χ m (v.root, v.colour)) + if b = true then 1 else 0) / (↑m * ↑χ.order + 2)))
    (VIII11M.eps χ m (v.root, v.colour) • v.pt, 0)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`VIII11M.eps`](VERIFY-DEFINITIONS.md#def-viii11m-eps), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Viii11m.lean`

<a id="def-viii11m-ip"></a>
**`VIII11M.ip`** (line 23). The printed inner product `⟨u, v⟩`, with `⟨α, α⟩ = 2` for the roots.

```lean
def VIII11M.ip : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
fun {B : Type} (M : CoxeterMatrix B) ↦ 2 • F16.CoxeterMatrix.geometricForm M
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-viii11m-bk"></a>
**`VIII11M.bk`** (line 26). The printed bracket `⟨y | x⟩ = ⟨d_y, l_x⟩` of two places.

```lean
def VIII11M.bk : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → ℤ × B → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (y x : ℤ × B) ↦
  ((VIII11M.ip M) (FUSSPL.dv χ y)) (FUSSPL.lv χ x)
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`VIII11M.ip`](VERIFY-DEFINITIONS.md#def-viii11m-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv).

<a id="def-viii11m-lp"></a>
**`VIII11M.Lp`** (line 29). `L = mh + 2`.

```lean
def VIII11M.Lp : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↑m * ↑χ.order + 2
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-sl"></a>
**`VIII11M.SL`** (line 32). `x` and `y` are lifts of one `m`-label: they are in one orbit of `sh_m`.

```lean
def VIII11M.SL : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x y : ℤ × B) ↦
  ∃ (k : ℤ), y = FUSSPL.shk χ st m k x
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-cp"></a>
**`VIII11M.Cp`** (line 35). The `m`-labels of `x` and `y` are compatible: `⟨y' | x'⟩ = 0` for the lifts `x'` of one and `y'` of the other with `0 ≤ t_x' - t_y' ≤ L - 1`.

```lean
def VIII11M.Cp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x y : ℤ × B) ↦
  ∀ (x' y' : ℤ × B),
    VIII11M.SL χ st m x x' →
      VIII11M.SL χ st m y y' → 0 ≤ x'.1 - y'.1 → x'.1 - y'.1 ≤ VIII11M.Lp χ m - 1 → VIII11M.bk χ y' x' = 0
```

Uses: [`VIII11M.bk`](VERIFY-DEFINITIONS.md#def-viii11m-bk), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.SL`](VERIFY-DEFINITIONS.md#def-viii11m-sl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-ispc"></a>
**`VIII11M.IsPC`** (line 39). `C` is the set of all lifts of a set of pairwise compatible `m`-labels.

```lean
structure VIII11M.IsPC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) : Prop
number of parameters: 10
fields:
  VIII11M.IsPC.pl : ∀ x ∈ C, FUSSPL.IsPl χ x
  VIII11M.IsPC.sh : ∀ x ∈ C, ∀ (k : ℤ), FUSSPL.shk χ st m k x ∈ C
  VIII11M.IsPC.cp : ∀ x ∈ C, ∀ y ∈ C, ¬VIII11M.SL χ st m x y → VIII11M.Cp χ st m x y
constructor:
  VIII11M.IsPC.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {C : Set (ℤ × B)} (pl : ∀ x ∈ C, FUSSPL.IsPl χ x)
    (sh : ∀ x ∈ C, ∀ (k : ℤ), FUSSPL.shk χ st m k x ∈ C)
    (cp : ∀ x ∈ C, ∀ y ∈ C, ¬VIII11M.SL χ st m x y → VIII11M.Cp χ st m x y) : VIII11M.IsPC χ st m C
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`VIII11M.Cp`](VERIFY-DEFINITIONS.md#def-viii11m-cp), [`VIII11M.SL`](VERIFY-DEFINITIONS.md#def-viii11m-sl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl).

<a id="def-viii11m-iscl"></a>
**`VIII11M.IsCl`** (line 45). a maximal set of pairwise compatible `m`-labels.

```lean
def VIII11M.IsCl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) ↦
  Maximal (VIII11M.IsPC χ st m) C
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.IsPC`](VERIFY-DEFINITIONS.md#def-viii11m-ispc).

<a id="def-viii11m-wn"></a>
**`VIII11M.Wn`** (line 49). The lifts of `C` in the window `[s, s + L - 1]`.

```lean
def VIII11M.Wn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → ℤ → Finset (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C : Set (ℤ × B)) (s : ℤ) ↦
  {x ∈ Finset.Icc s (s + VIII11M.Lp χ m - 1) ×ˢ Finset.univ | x ∈ C}
```

Uses: [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-cl"></a>
**`VIII11M.cl`** (line 480). The class `[x; y]` of the pair `(x, y)` for the relation `[sh_m x; (-1)^m y] = [x; y]`, as the set of its pairs.

```lean
def VIII11M.cl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x : ℤ × B) (y : B →₀ ℝ) ↦
  {p : (ℤ × B) × (B →₀ ℝ) | ∃ (k : ℤ), p = (FUSSPL.shk χ st m k x, FUSSPL.sgv (↑m * k) y)}
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`FUSSPL.sgv`](VERIFY-DEFINITIONS.md#def-fusspl-sgv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-fac"></a>
**`VIII11M.fac`** (line 484). `[C, g]_s = {[a; g l_a] : a ∈ C a lift in [s, s + L - 1]}`.

```lean
def VIII11M.fac : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → W → ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (g : W) (s : ℤ) ↦
  {v : Set ((ℤ × B) × (B →₀ ℝ)) |
    ∃ a ∈ VIII11M.Wn χ m C s,
      v = VIII11M.cl χ st m a (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ a))}
```

Uses: [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl).

<a id="def-viii11m-lkv"></a>
**`VIII11M.LkV`** (line 501). Definition 11.5:

```lean
def VIII11M.LkV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (v v' : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  ∃ (x : ℤ × B) (x' : ℤ × B) (g : W),
    FUSSPL.IsPl χ x ∧
      FUSSPL.IsPl χ x' ∧
        0 ≤ x'.1 - x.1 ∧
          x'.1 - x.1 ≤ VIII11M.Lp χ m - 1 ∧
            v = VIII11M.cl χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) ∧
              v' = VIII11M.cl χ st m x' (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x')) ∧
                (x'.1 - x.1 ≤ ↑χ.order ∨ VIII11M.bk χ x x' = 0)
```

Uses: [`VIII11M.bk`](VERIFY-DEFINITIONS.md#def-viii11m-bk), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-linked"></a>
**`VIII11M.Linked`** (line 507). 

```lean
def VIII11M.Linked : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  ∀ v ∈ A, ∀ v' ∈ A', VIII11M.LkV χ st m v v'
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.LkV`](VERIFY-DEFINITIONS.md#def-viii11m-lkv).

<a id="def-viii11m-eps"></a>
**`VIII11M.eps`** (line 1048). The printed sign `ε(a)`: `ε(-α_i) = 1` for `i ∈ I_0`, `ε(-α_j) = (-1)^(m-1)` for `j ∈ I_1`, `ε(b^k) = (-1)^(k-1)`.

```lean
def VIII11M.eps : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  if ∃ (j : B), χ.colour j = true ∧ a.1 = -F16.simpleRoot j then (-1) ^ (m - 1) else (-1) ^ (a.2 - 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-viii11m-rr"></a>
**`VIII11M.rr`** (line 1056). `ρ₁ = ζ^(m t) y` (`b = false`) and `ρ₂ = ζ^(m t + 1) y` (`b = true`) for a pair `(x, y)`, `ζ = exp(πi/(mh + 2))`; `V ⊗ ℂ = V × V` (real part, imaginary part).

```lean
def VIII11M.rr : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → (ℤ × B) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (b : Bool) (p : (ℤ × B) × (B →₀ ℝ)) ↦
  (ROTCM.rotL B (Real.pi * (↑m * ↑p.1.1 + if b = true then 1 else 0) / (↑m * ↑χ.order + 2))) (p.2, 0)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-rv"></a>
**`VIII11M.rv`** (line 1290). The vector `ρ_1(v)` (`b = false`) or `ρ_2(v)` (`b = true`) of a vertex `v = [x; y]`: it is computed from any pair `(x, y)` of the class.

```lean
def VIII11M.rv : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → Set ((ℤ × B) × (B →₀ ℝ)) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (b : Bool) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  if h : v.Nonempty then VIII11M.rr χ m b h.some else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.rr`](VERIFY-DEFINITIONS.md#def-viii11m-rr).

<a id="def-viii11m-fcs"></a>
**`VIII11M.Fcs`** (line 1312). The facets of the complex, as sets of classes.

```lean
def VIII11M.Fcs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set (Set ((ℤ × B) × (B →₀ ℝ)))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {A : Set (Set ((ℤ × B) × (B →₀ ℝ))) |
    ∃ (C : Set (ℤ × B)) (g : W), VIII11M.IsCl χ st m C ∧ A = VIII11M.fac χ st m C g 0}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`VIII11M.fac`](VERIFY-DEFINITIONS.md#def-viii11m-fac).

<a id="def-viii11m-tau"></a>
**`VIII11M.tau`** (line 1315). `τ(A, A')`: the cone spanned by the vectors `ρ_1(v)`, `v ∈ A`, and `ρ_2(v')`, `v' ∈ A'`.

```lean
def VIII11M.tau : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            ℕ →
              Set (Set ((ℤ × B) × (B →₀ ℝ))) →
                Set (Set ((ℤ × B) × (B →₀ ℝ))) → Submodule NNReal ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  Submodule.span NNReal (VIII11M.rv χ m false '' A ∪ VIII11M.rv χ m true '' A')
```

Uses: [`VIII11M.rv`](VERIFY-DEFINITIONS.md#def-viii11m-rv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-cns"></a>
**`VIII11M.Cns`** (line 1539). The set of the cones `τ(A, A')` of the linked pairs of facets.

```lean
def VIII11M.Cns : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {T : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
    ∃ A ∈ VIII11M.Fcs χ st m, ∃ A' ∈ VIII11M.Fcs χ st m, VIII11M.Linked χ st m A A' ∧ T = ↑(VIII11M.tau χ m A A')}
```

Uses: [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11M.tau`](VERIFY-DEFINITIONS.md#def-viii11m-tau), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-isfaceof"></a>
**`VIII11M.IsFaceOf`** (line 2332). `F` is a face of the cone `T`: the zero set in `T` of a linear form that is `≥ 0` on `T`.

```lean
def VIII11M.IsFaceOf : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set E → Set E → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F T : Set E) ↦
  ∃ (l : E →ₗ[ℝ] ℝ), (∀ z ∈ T, 0 ≤ l z) ∧ F = {z : E | z ∈ T ∧ l z = 0}
```

<a id="def-viii11m-fanm"></a>
**`VIII11M.Fanm`** (line 2338). The fan `Fan_m`: all cones `τ(A, A')` of the linked pairs of facets, and all their faces.

```lean
def VIII11M.Fanm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {F : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ T ∈ VIII11M.Cns χ st m, VIII11M.IsFaceOf F T}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.IsFaceOf`](VERIFY-DEFINITIONS.md#def-viii11m-isfaceof), [`VIII11M.Cns`](VERIFY-DEFINITIONS.md#def-viii11m-cns).

## File `Library/Steps/Viii93u.lean`

<a id="def-viii93u-cl"></a>
**`VIII93U.cl`** (line 394). the class product of the nodes at the levels of the parity of `l`.

```lean
def VIII93U.cl : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (l : ℕ) ↦
  χ.prod (decide (l % 2 = 1))
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-viii93u-xw"></a>
**`VIII93U.xw`** (line 397). the alternating products: `x 0 = c_false`, `x 1 = 1`, `x (l + 2) = c_true c_false x l`.

```lean
def VIII93U.xw : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (x : ℕ) ↦
  Nat.brecOn x (VIII93U.xw._f cs χ)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/StepsL3s/L3split.lean`

<a id="def-twm-corootpair"></a>
**`TWM.corootPair`** (line 1428). 

```lean
def TWM.corootPair : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → B → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (x : B →₀ ℝ) (i : B) ↦
  2 * ((F16.CoxeterMatrix.geometricForm M) x) (F16.simpleRoot i) /
    ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot i)
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-twm-fundw"></a>
**`TWM.fundW`** (line 1433). The fundamental weight `ω_m`: a vector with `(ω_m, α_j^∨) = 1` for `j = m` and `0` otherwise.

```lean
def TWM.fundW : {B : Type} → CoxeterMatrix B → B → B →₀ ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (m : B) ↦
  Classical.epsilon fun (x : B →₀ ℝ) ↦ ∀ (j : B), TWM.corootPair M x j = if j = m then 1 else 0
```

Uses: [`TWM.corootPair`](VERIFY-DEFINITIONS.md#def-twm-corootpair).

<a id="def-twu-epscol"></a>
**`TWU.epsCol`** (line 1664). `ε_i`: `+1` on black nodes, `-1` on white nodes.

```lean
def TWU.epsCol : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → B → ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) ↦
  if χ.colour i = true then 1 else -1
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-twu-lamv"></a>
**`TWU.lamV`** (line 1668). 

```lean
def TWU.lamV : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : B →₀ ℝ) ↦
  x.sum fun (i : B) (t : ℝ) ↦ (t * TWU.epsCol χ i) • TWM.fundW M i
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`TWU.epsCol`](VERIFY-DEFINITIONS.md#def-twu-epscol), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

## File `Library/ThirdParty/PaperLib/AlgebraicTopology/Sphere/BouquetCohomology.lean`

<a id="def-topcat-spherebasepoint"></a>
**`TopCat.sphereBasepoint`** (line 181). The canonical basepoint `e_0 = (1, 0, …, 0)` on `TopCat.sphere.{w} d` (`d : ℕ`).

```lean
def TopCat.sphereBasepoint.{w} : (d : ℕ) → ↑(TopCat.sphere d) :=
fun (d : ℕ) ↦ { down := ⟨EuclideanSpace.single 0 1, ⋯⟩ }
```

<a id="def-topcat-spherewedge"></a>
**`TopCat.sphereWedge`** (line 324). The wedge sum `⋁_{i : J} S^{dim i}` of spheres `TopCat.sphere (dim i)` glued along `TopCat.sphereBasepoint (dim i)`, as an object of `TopCat.{w}`.

```lean
def TopCat.sphereWedge.{w} : {J : Type w} → (J → ℕ) → TopCat :=
fun {J : Type w} (dim : J → ℕ) ↦ ↧(TauCeti.WedgeSum fun (i : J) ↦ TopCat.sphereBasepoint (dim i))
```

Uses: [`TopCat.sphereBasepoint`](VERIFY-DEFINITIONS.md#def-topcat-spherebasepoint), [`TauCeti.WedgeSum.instTopologicalSpace`](VERIFY-DEFINITIONS.md#def-tauceti-wedgesum-insttopologicalspace), [`TauCeti.WedgeSum`](VERIFY-DEFINITIONS.md#def-tauceti-wedgesum).

## File `Library/ThirdParty/TauCeti/AlgebraicTopology/SimplicialComplex/Basic.lean`

<a id="def-tauceti-setlike-face"></a>
**`TauCeti.SetLike.Face`** (line 31). A face of a set-like collection of finite sets, bundled with its membership proof.

```lean
@[reducible] def TauCeti.SetLike.Face.{u_1, u_2} : {ι : Type u_1} →
  {S : Type u_2} → [SetLike S (Finset ι)] → S → Type (max 0 u_1) :=
fun {ι : Type u_1} {S : Type u_2} [SetLike S (Finset ι)] (K : S) ↦ ↥K
```

## File `Library/ThirdParty/TauCeti/AlgebraicTopology/SimplicialComplex/Realization/Basic.lean`

<a id="def-abstractsimplicialcomplex-standardgeometriccomplex"></a>
**`AbstractSimplicialComplex.standardGeometricComplex`** (line 64). The standard geometric simplicial complex associated to an abstract simplicial complex.

```lean
def AbstractSimplicialComplex.standardGeometricComplex.{u_1} : {ι : Type u_1} →
  AbstractSimplicialComplex ι → Geometry.SimplicialComplex ℝ (ι →₀ ℝ) :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) ↦
  Geometry.SimplicialComplex.onFinsupp K.toPreAbstractSimplicialComplex
```

<a id="def-abstractsimplicialcomplex-realization"></a>
**`AbstractSimplicialComplex.Realization`** (line 72). The carrier of the geometric realization (polyhedron) of an abstract simplicial complex.

```lean
@[reducible] def AbstractSimplicialComplex.Realization.{u_1} : {ι : Type u_1} →
  AbstractSimplicialComplex ι → Type u_1 :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) ↦ ↑K.standardGeometricComplex.space
```

Uses: [`AbstractSimplicialComplex.standardGeometricComplex`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-standardgeometriccomplex).

<a id="def-abstractsimplicialcomplex-standardsimplex"></a>
**`AbstractSimplicialComplex.StandardSimplex`** (line 76). The closed simplex spanned by a finite vertex set, in standard barycentric coordinates.

```lean
@[reducible] def AbstractSimplicialComplex.StandardSimplex.{u_1} : {ι : Type u_1} → Finset ι → Type u_1 :=
fun {ι : Type u_1} (σ : Finset ι) ↦ ↑((convexHull ℝ) ↑(Finset.image (fun (v : ι) ↦ fun₀ | v => 1) σ))
```

<a id="def-abstractsimplicialcomplex-insttopologicalspacestandardsimplex"></a>
**`AbstractSimplicialComplex.instTopologicalSpaceStandardSimplex`** (line 110). The topology induced by the coordinatewise topology on `ι → ℝ`.

```lean
@[instance_reducible] def AbstractSimplicialComplex.instTopologicalSpaceStandardSimplex.{u_1} : {ι : Type u_1} →
  (σ : Finset ι) → TopologicalSpace (AbstractSimplicialComplex.StandardSimplex σ) :=
fun {ι : Type u_1} (σ : Finset ι) ↦
  TopologicalSpace.induced (fun (x : AbstractSimplicialComplex.StandardSimplex σ) ↦ ⇑↑x) inferInstance
```

Uses: [`AbstractSimplicialComplex.StandardSimplex`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-standardsimplex).

<a id="def-abstractsimplicialcomplex-faceinclusion"></a>
**`AbstractSimplicialComplex.faceInclusion`** (line 151). Include the realization of a face into the whole polyhedron.

```lean
def AbstractSimplicialComplex.faceInclusion.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) →
    (σ : TauCeti.SetLike.Face K) → AbstractSimplicialComplex.StandardSimplex ↑σ → K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) (σ : TauCeti.SetLike.Face K) ↦ Set.inclusion ⋯
```

Uses: [`AbstractSimplicialComplex.Realization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-realization), [`TauCeti.SetLike.Face`](VERIFY-DEFINITIONS.md#def-tauceti-setlike-face), [`AbstractSimplicialComplex.standardGeometricComplex`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-standardgeometriccomplex), [`AbstractSimplicialComplex.StandardSimplex`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-standardsimplex).

<a id="def-abstractsimplicialcomplex-insttopologicalspacerealization"></a>
**`AbstractSimplicialComplex.instTopologicalSpaceRealization`** (line 166). The weak topology on a realization, final with respect to all face inclusions.

```lean
@[instance_reducible] def AbstractSimplicialComplex.instTopologicalSpaceRealization.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) → TopologicalSpace K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) ↦
  ⨆ (σ : TauCeti.SetLike.Face K), TopologicalSpace.coinduced (K.faceInclusion σ) inferInstance
```

Uses: [`AbstractSimplicialComplex.Realization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-realization), [`AbstractSimplicialComplex.instTopologicalSpaceStandardSimplex`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacestandardsimplex), [`AbstractSimplicialComplex.faceInclusion`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-faceinclusion), [`TauCeti.SetLike.Face`](VERIFY-DEFINITIONS.md#def-tauceti-setlike-face), [`AbstractSimplicialComplex.StandardSimplex`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-standardsimplex).

## File `Library/ThirdParty/TauCeti/Topology/WedgeSum.lean`

<a id="def-private-library-thirdparty-tauceti-topology-wedgesum-0-tauceti-wedgenormalize"></a>
**`_private.Library.ThirdParty.TauCeti.Topology.WedgeSum.0.TauCeti.wedgeNormalize`** (line 66). The normal form of a point of `Unit ⊕ Σ i, X i` for the wedge sum: the extra point and every base point `x i` are sent to `none`, and every other point to itself.

```lean
private def TauCeti.wedgeNormalize.{u, v} : {ι : Type u} →
  {X : ι → Type v} → ((i : ι) → X i) → Unit ⊕ (i : ι) × X i → Option ((i : ι) × X i) :=
fun {ι : Type u} {X : ι → Type v} (x : (i : ι) → X i) (a : Unit ⊕ (i : ι) × X i) ↦
  Sum.elim (fun (x : Unit) ↦ none) (fun (p : (i : ι) × X i) ↦ if p.snd = x p.fst then none else some p) a
```

<a id="def-tauceti-wedgesum"></a>
**`TauCeti.WedgeSum`** (line 72). The wedge sum of the pointed spaces `(X i, x i)`: their disjoint union with all the base points identified to one wedge point.

```lean
def TauCeti.WedgeSum.{u, v} : {ι : Type u} → {X : ι → Type v} → ((i : ι) → X i) → Type (max u v) :=
fun {ι : Type u} {X : ι → Type v} (x : (i : ι) → X i) ↦ Quotient (Setoid.ker (TauCeti.wedgeNormalize✝ x))
```

Uses: [`_private.Library.ThirdParty.TauCeti.Topology.WedgeSum.0.TauCeti.wedgeNormalize`](VERIFY-DEFINITIONS.md#def-private-library-thirdparty-tauceti-topology-wedgesum-0-tauceti-wedgenormalize).

<a id="def-tauceti-wedgesum-insttopologicalspace"></a>
**`TauCeti.WedgeSum.instTopologicalSpace`** (line 90). 

```lean
@[instance_reducible] def TauCeti.WedgeSum.instTopologicalSpace.{u, v} : {ι : Type u} →
  {X : ι → Type v} → [(i : ι) → TopologicalSpace (X i)] → {x : (i : ι) → X i} → TopologicalSpace (TauCeti.WedgeSum x) :=
fun {ι : Type u} {X : ι → Type v} [(i : ι) → TopologicalSpace (X i)] {x : (i : ι) → X i} ↦
  { IsOpen := TauCeti.WedgeSum.instTopologicalSpace._aux_1✝, isOpen_univ := ⋯, isOpen_inter := ⋯, isOpen_sUnion := ⋯ }
```

Uses: [`TauCeti.WedgeSum`](VERIFY-DEFINITIONS.md#def-tauceti-wedgesum).

## File `Library/Tools041/Main.lean`

<a id="def-hxt41-levidx"></a>
**`HXT41.levIdx`** (line 71). `h = χ.order`, and `0` if there is none.

```lean
def HXT41.levIdx : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B →₀ ℝ) ↦
  if h : ∃ i ≤ χ.order + 1, a ∈ F16.lev χ i then Nat.find h else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.lev`](VERIFY-DEFINITIONS.md#def-f16-lev), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Tools190/Main.lean`

<a id="def-hxt190-gt"></a>
**`HXT190.gT`** (line 57). `g_(2m+1) = c^m`, `g_(2m+2) = c^m t-` (`c = t- t+ = χ.prod true * χ.prod false`, `t- = c_b = χ.prod true`, `t+ = c_w = χ.prod false`): `/`, `%` on `ℤ` are Lean's Euclidean ones (`(-1) / 2 = -1`, `(-1) % 2 = 1`).

```lean
def HXT190.gT : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) ↦
  (χ.prod true * χ.prod false) ^ ((t - 1) / 2) * if t % 2 = 0 then χ.prod true else 1
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).
