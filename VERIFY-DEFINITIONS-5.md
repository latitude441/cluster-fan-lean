# Definitions, part 5: the definitions that are new in cluster-fan-v1.2

This file belongs to `VERIFY.md`. It has 16 definitions, which only the 14 theorems that were new in `cluster-fan-v1.2` use. The text is what Lean prints for the compiled definition; the sentences before it are the comment in the source. Definitions of Mathlib are not listed.

## File `Library/Steps/Geoconv.lean`

<a id="def-fangap-heights"></a>
**`FANGAP.Heights`** (line 18). The setting of Section 5.1 of the paper: `Φ` is a complete simplicial fan in `X` (its cones are the sets of nonnegative combinations of the vectors `r v`, `v ∈ c`, for the ray sets `c ∈ Φ`), `r v` is a vector on the ray `v`, `H v > 0`, and `f` is linear on each cone with `f (r v) = H v`. The rays of the fan are the `v` with `{v} ∈ Φ`.

```lean
structure FANGAP.Heights {X : Type} [AddCommGroup X] [_root_.Module ℝ X] {ι : Type} [LinearOrder ι] (r : ι → X)
  (Φ : Finset (Finset ι)) (H : ι → ℝ) (f : X → ℝ) : Prop
number of parameters: 9
fields:
  FANGAP.Heights.fan : F74.IsCompleteFan ⊤ r Φ
  FANGAP.Heights.pos : ∀ (v : ι), {v} ∈ Φ → 0 < H v
  FANGAP.Heights.lin : FUSSNP.LinearOnFan r Φ f
  FANGAP.Heights.val : ∀ (v : ι), {v} ∈ Φ → f (r v) = H v
constructor:
  FANGAP.Heights.mk {X : Type} [AddCommGroup X] [_root_.Module ℝ X] {ι : Type} [LinearOrder ι] {r : ι → X}
    {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (fan : F74.IsCompleteFan ⊤ r Φ) (pos : ∀ (v : ι), {v} ∈ Φ → 0 < H v)
    (lin : FUSSNP.LinearOnFan r Φ f) (val : ∀ (v : ι), {v} ∈ Φ → f (r v) = H v) : FANGAP.Heights r Φ H f
```

Uses: [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan).

<a id="def-fangap-polyq"></a>
**`FANGAP.polyQ`** (line 26). the set `Q` of the linear functions `λ` with `λ(r_v) ≤ H_v` for all rays `v`.

```lean
def FANGAP.polyQ : {X : Type} →
  [inst : AddCommGroup X] →
    [inst_1 : _root_.Module ℝ X] → {ι : Type} → (ι → X) → Finset (Finset ι) → (ι → ℝ) → Set (X →ₗ[ℝ] ℝ) :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] {ι : Type} (r : ι → X) (Φ : Finset (Finset ι)) (H : ι → ℝ) ↦
  {l : X →ₗ[ℝ] ℝ | ∀ (v : ι), {v} ∈ Φ → l (r v) ≤ H v}
```

<a id="def-fangap-commonwall"></a>
**`FANGAP.CommonWall`** (line 29). `τ` and `τ'` have a common wall: the number of their common rays is `dim X - 1`.

```lean
def FANGAP.CommonWall : {ι : Type} →
  [LinearOrder ι] → (X : Type) → [inst : AddCommGroup X] → [_root_.Module ℝ X] → Finset ι → Finset ι → Prop :=
fun {ι : Type} [LinearOrder ι] (X : Type) [AddCommGroup X] [_root_.Module ℝ X] (τ τ' : Finset ι) ↦
  (τ ∩ τ').card + 1 = Module.finrank ℝ X
```

<a id="def-fangap-below"></a>
**`FANGAP.Below`** (line 32). the inequality of (C1) for the ordered pair `(τ, τ')`: the linear function that agrees with `f` on `τ` is `< H_v` at the ray `v` of `τ'` that is not in `τ`.

```lean
def FANGAP.Below : {X : Type} →
  [inst : AddCommGroup X] →
    [_root_.Module ℝ X] → {ι : Type} → (ι → X) → (ι → ℝ) → (X → ℝ) → Finset ι → Finset ι → Prop :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] {ι : Type} (r : ι → X) (H : ι → ℝ) (f : X → ℝ) (τ τ' : Finset ι) ↦
  ∀ (l : X →ₗ[ℝ] ℝ), (∀ z ∈ F74.coneOf r τ, f z = l z) → ∀ v ∈ τ', v ∉ τ → l (r v) < H v
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof).

## File `Library/Steps/Geoneglink.lean`

<a id="def-fangap-inc"></a>
**`FANGAP.inc`** (line 20). The inclusion of the vertices of a component into the pairs (root, vector) of `V`, along the inclusion `e` of the nodes.

```lean
def FANGAP.inc : {B B' : Type} → (B' → B) → F16.CPFVtx B' → F16.CPFVtx B :=
fun {B B' : Type} (e : B' → B) (v : F16.CPFVtx B') ↦
  { root := Finsupp.mapDomain e v.root, pt := Finsupp.mapDomain e v.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

<a id="def-fangap-cpfj"></a>
**`FANGAP.cpfJ`** (line 24). `CPF(W_J)`: the join of the complexes `CPF(W_k)` of the components `W_k`, with the vertices written as pairs (root, vector) in `V`: a face is the union of one face of each `CPF(W_k)`.

```lean
def FANGAP.cpfJ : {B : Type} →
  {r : ℕ} → (Q : Fin r → F18.CoxFactor) → ((j : Fin r) → (Q j).B → B) → Finset (Finset (F16.CPFVtx B)) :=
fun {B : Type} {r : ℕ} (Q : Fin r → F18.CoxFactor) (e : (j : Fin r) → (Q j).B → B) ↦
  Finset.image
    (fun (t : (a : Fin r) → Finset (F16.CPFVtx (Q a).B)) ↦
      Finset.univ.biUnion fun (j : Fin r) ↦ Finset.image (FANGAP.inc (e j)) (t j))
    (Fintype.piFinset fun (j : Fin r) ↦ F16.cpf (Q j).cs (Q j).chi)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANGAP.inc`](VERIFY-DEFINITIONS-5.md#def-fangap-inc).

<a id="def-fangap-isprojj"></a>
**`FANGAP.IsProjJ`** (line 29). `p` is the orthogonal projection of `V` onto `V_J`, the span of the `α_k` with `k ≠ i`.

```lean
def FANGAP.IsProjJ : {B : Type} → CoxeterMatrix B → B → ((B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ) → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (i : B) (p : (B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ) ↦
  ∀ (v : B →₀ ℝ),
    p v ∈ Submodule.span ℝ (F16.simpleRoot '' {k : B | k ≠ i}) ∧
      ∀ (k : B), k ≠ i → ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot k)) (v - p v) = 0
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fangap-almostposj"></a>
**`FANGAP.AlmostPosJ`** (line 33). `b` is an almost positive root of `W_J`: an almost positive root of a component.

```lean
def FANGAP.AlmostPosJ : {B : Type} →
  {r : ℕ} → (Q : Fin r → F18.CoxFactor) → ((j : Fin r) → (Q j).B → B) → (B →₀ ℝ) → Prop :=
fun {B : Type} {r : ℕ} (Q : Fin r → F18.CoxFactor) (e : (j : Fin r) → (Q j).B → B) (b : B →₀ ℝ) ↦
  ∃ (j : Fin r), ∃ b' ∈ F16.aPos (Q j).cs, b = Finsupp.mapDomain (e j) b'
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos).

## File `Library/Steps/Linkone.lean`

<a id="def-linkone-linked"></a>
**`LINKONE.Linked`** (line 20). The printed Definition 1.1: the ordered pair `(v, v')` is linked if `v = [x; g l_x]` and `v' = [x'; g l_x']` for places `x`, `x'` with `-1 ≤ t_x' - t_x ≤ h + 1` and one `g ∈ W`.

```lean
def LINKONE.Linked : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → F16.CPFVtx B → F16.CPFVtx B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (v v' : F16.CPFVtx B) ↦
  ∃ (x : ℤ × B) (x' : ℤ × B),
    FANPLACE.Pl χ x ∧
      FANPLACE.Pl χ x' ∧
        -1 ≤ x'.1 - x.1 ∧
          x'.1 - x.1 ≤ ↑χ.order + 1 ∧
            ∃ (g : W),
              v = FANJOIN.cl χ st x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x)) ∧
                v' = FANJOIN.cl χ st x' (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x'))
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-linkone-linkedf"></a>
**`LINKONE.LinkedF`** (line 26). `(A, A')` is a linked pair of facets of `CPF(W)`.

```lean
def LINKONE.LinkedF : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → Finset (F16.CPFVtx B) → Finset (F16.CPFVtx B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (A A' : Finset (F16.CPFVtx B)) ↦
  A ∈ F1.facets (F16.cpf cs χ) ∧ A' ∈ F1.facets (F16.cpf cs χ) ∧ ∀ v ∈ A, ∀ v' ∈ A', LINKONE.Linked χ ω st v v'
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LINKONE.Linked`](VERIFY-DEFINITIONS-5.md#def-linkone-linked), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-linkone-tau"></a>
**`LINKONE.tau`** (line 30). `τ(A, A')`: the cone spanned by the vectors `ρ₁(v)`, `v ∈ A`, and `ρ₂(v')`, `v' ∈ A'`.

```lean
def LINKONE.tau : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
              Finset (F16.CPFVtx B) → Finset (F16.CPFVtx B) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (A A' : Finset (F16.CPFVtx B)) ↦
  F74.coneOf (F74.xiRay χ k) (Finset.image (F74.XiVtx.mk false) A ∪ Finset.image (F74.XiVtx.mk true) A')
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-linkone-taus"></a>
**`LINKONE.Taus`** (line 34). The set of the cones `τ(A, A')` for the linked pairs `(A, A')` of facets.

```lean
def LINKONE.Taus : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → (B → B) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
    ∃ (A : Finset (F16.CPFVtx B)) (A' : Finset (F16.CPFVtx B)),
      LINKONE.LinkedF cs χ ω st A A' ∧ K = LINKONE.tau χ k A A'}
```

Uses: [`LINKONE.LinkedF`](VERIFY-DEFINITIONS-5.md#def-linkone-linkedf), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`LINKONE.tau`](VERIFY-DEFINITIONS-5.md#def-linkone-tau), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Sympolyeq.lean`

<a id="def-sympolyeq-ispolytope"></a>
**`SYMPOLYEQ.IsPolytope`** (line 20). `P` is a convex polytope: the convex hull of a finite set.

```lean
def SYMPOLYEQ.IsPolytope : {X : Type} → [inst : AddCommGroup X] → [_root_.Module ℝ X] → Set X → Prop :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] (P : Set X) ↦ ∃ (s : Finset X), P = (convexHull ℝ) ↑s
```

<a id="def-sympolyeq-zeroinside"></a>
**`SYMPOLYEQ.ZeroInside`** (line 23). `0` is an interior point of the convex set `P`: each vector has a positive multiple in `P`. (In a space of finite dimension this is the topological interior.).

```lean
def SYMPOLYEQ.ZeroInside : {X : Type} → [inst : AddCommGroup X] → [_root_.Module ℝ X] → Set X → Prop :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] (P : Set X) ↦ ∀ (x : X), ∃ (ε : ℝ), 0 < ε ∧ ε • x ∈ P
```

<a id="def-sympolyeq-facefan"></a>
**`SYMPOLYEQ.faceFan`** (line 26). The fan of the faces of `P`, `0` inside `P`: the set of the cones over the proper faces of `P`.

```lean
def SYMPOLYEQ.faceFan : {X : Type} → [inst : AddCommGroup X] → [_root_.Module ℝ X] → Set X → Set (Set X) :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] (P : Set X) ↦
  {K : Set X | ∃ (G : Set X), SYMPOLY.IsProperFace P G ∧ K = SYMPOLY.coneOver 0 G}
```

Uses: [`SYMPOLY.IsProperFace`](VERIFY-DEFINITIONS-3.md#def-sympoly-isproperface), [`SYMPOLY.coneOver`](VERIFY-DEFINITIONS-3.md#def-sympoly-coneover).

<a id="def-sympolyeq-normalfan"></a>
**`SYMPOLYEQ.normalFan`** (line 29). The normal fan of a set `P` of linear functions (a polytope in the dual space): the set of the normal cones of the points `p` of `P`; the normal cone of `p` is the set of the vectors `z` at which `p` has the largest value of all elements of `P`. (The normal cone of a face is the normal cone of each of its inner points.).

```lean
def SYMPOLYEQ.normalFan : {X : Type} →
  [inst : AddCommGroup X] → [inst_1 : _root_.Module ℝ X] → Set (X →ₗ[ℝ] ℝ) → Set (Set X) :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] (P : Set (X →ₗ[ℝ] ℝ)) ↦
  {K : Set X | ∃ p ∈ P, K = {z : X | ∀ q ∈ P, q z ≤ p z}}
```
