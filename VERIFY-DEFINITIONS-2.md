# Definitions, part 2: further definitions

This file belongs to `VERIFY.md`. It has 759 definitions, directly or indirectly used by the statements, in the order of their files. The text is what Lean prints for the compiled definition. The sentence is, with a few exceptions, the first sentence of the comment in the source; where the source has no comment that can stand alone, there is no sentence. Definitions of Mathlib are not listed.

## File `Library/Base001/Basic.lean`

<a id="def-f1-ishomologysphere"></a>
**`F1.IsHomologySphere`** (line 100). `Δ` is a `ℤ`-homology `d`-sphere: `Δ` is a complex and for every face `s`, the empty face included, `H~_i(lk s; ℤ) ≅ ℤ` for `i = d - |s|` and `H~_i(lk s; ℤ) = 0` for every other `i`.

```lean
def F1.IsHomologySphere.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → ℤ → Prop :=
fun {V : Type u_1} [LinearOrder V] (Δ : Finset (Finset V)) (d : ℤ) ↦
  F1.IsComplex Δ ∧
    ∀ s ∈ Δ,
      ∀ (i : ℤ),
        (i = d - ↑s.card → Nonempty (F1.homology (F1.link Δ s) i ≃ₗ[ℤ] ℤ)) ∧
          (i ≠ d - ↑s.card → Subsingleton (F1.homology (F1.link Δ s) i))
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

## File `Library/Base007/Basic.lean`

<a id="def-f7-altprod"></a>
**`F7.altProd`** (line 105). The alternating product `x * y * x * y * ⋯` with `k` factors, starting with `x` (`altProd x y 0 = 1`).

```lean
def F7.altProd.{u_1} : {G : Type u_1} → [Monoid G] → G → G → ℕ → G :=
fun {G : Type u_1} [Monoid G] (x y : G) (x_1 : ℕ) ↦ Nat.brecOn (motive := fun (x : ℕ) ↦ G → G → G) x_1 F7.altProd._f x y
```

## File `Library/Base008/Basic.lean`

<a id="def-f8-coxetermatrix-geometricform"></a>
**`F8.CoxeterMatrix.geometricForm`** (line 42). The canonical bilinear form of a Coxeter matrix on the free real vector space on the index set: the symmetric form whose Gram matrix in the basis of simple roots has entries `-cos (π / M i i')`.

```lean
def F8.CoxeterMatrix.geometricForm.{u_1} : {B : Type u_1} → CoxeterMatrix B → LinearMap.BilinForm ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦
  Finsupp.linearCombination ℝ fun (i : B) ↦ Finsupp.linearCombination ℝ fun (i' : B) ↦ -Real.cos (Real.pi / ↑(M.M i i'))
```

<a id="def-f8-simpleroot"></a>
**`F8.simpleRoot`** (line 111). The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.

```lean
def F8.simpleRoot.{u_1} : {B : Type u_1} → B → B →₀ ℝ :=
fun {B : Type u_1} (i : B) ↦ fun₀ | i => 1
```

<a id="def-f8-isfundamentalweights"></a>
**`F8.IsFundamentalWeights`** (line 166). `ω` is a family of fundamental weights: `B(α_j, ω_i) = 1` if `j = i` and `0` otherwise.

```lean
def F8.IsFundamentalWeights.{u_1} : {B : Type u_1} → [DecidableEq B] → CoxeterMatrix B → (B → B →₀ ℝ) → Prop :=
fun {B : Type u_1} [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) ↦
  ∀ (i j : B), ((F8.CoxeterMatrix.geometricForm M) (F8.simpleRoot j)) (ω i) = if j = i then 1 else 0
```

Uses: [`F8.simpleRoot`](VERIFY-DEFINITIONS-2.md#def-f8-simpleroot), [`F8.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS-2.md#def-f8-coxetermatrix-geometricform).

## File `Library/Base009/Basic.lean`

<a id="def-f9-coxetermatrix-geometricform"></a>
**`F9.CoxeterMatrix.geometricForm`** (line 38). The canonical bilinear form of a Coxeter matrix on the free real vector space on the index set: the symmetric form whose Gram matrix in the basis of simple roots has entries `-cos (π / M i i')`.

```lean
def F9.CoxeterMatrix.geometricForm.{u_1} : {B : Type u_1} → CoxeterMatrix B → LinearMap.BilinForm ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦
  Finsupp.linearCombination ℝ fun (i : B) ↦ Finsupp.linearCombination ℝ fun (i' : B) ↦ -Real.cos (Real.pi / ↑(M.M i i'))
```

<a id="def-f9-coxetermatrix-geometricreflection"></a>
**`F9.CoxeterMatrix.geometricReflection`** (line 48). The simple reflection of the geometric representation attached to an index `i`: the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`.

```lean
def F9.CoxeterMatrix.geometricReflection.{u_1} : {B : Type u_1} → CoxeterMatrix B → B → Module.End ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) (i : B) ↦
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) fun₀ | i => 1) ∘ₗ (2 • (F9.CoxeterMatrix.geometricForm M) fun₀ | i => 1)
```

Uses: [`F9.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS-2.md#def-f9-coxetermatrix-geometricform).

<a id="def-f9-coxetersystem-geometricrepresentation"></a>
**`F9.CoxeterSystem.geometricRepresentation`** (line 66). The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.

```lean
def F9.CoxeterSystem.geometricRepresentation.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Representation ℝ W (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  cs.lift ⟨F9.CoxeterMatrix.geometricReflection M, ⋯⟩
```

Uses: [`F9.CoxeterMatrix.geometricReflection`](VERIFY-DEFINITIONS-2.md#def-f9-coxetermatrix-geometricreflection).

<a id="def-f9-simpleroot"></a>
**`F9.simpleRoot`** (line 153). The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.

```lean
def F9.simpleRoot.{u_1} : {B : Type u_1} → B → B →₀ ℝ :=
fun {B : Type u_1} (i : B) ↦ fun₀ | i => 1
```

<a id="def-f9-roots"></a>
**`F9.roots`** (line 157). The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`.

```lean
def F9.roots.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  {β : B →₀ ℝ | ∃ (w : W) (i : B), ((F9.CoxeterSystem.geometricRepresentation cs) w) (F9.simpleRoot i) = β}
```

Uses: [`F9.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS-2.md#def-f9-coxetersystem-geometricrepresentation), [`F9.simpleRoot`](VERIFY-DEFINITIONS-2.md#def-f9-simpleroot).

<a id="def-f9-isnonneg"></a>
**`F9.IsNonneg`** (line 161). `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`.

```lean
def F9.IsNonneg.{u_1} : {B : Type u_1} → (B →₀ ℝ) → Prop :=
fun {B : Type u_1} (v : B →₀ ℝ) ↦ ∀ (i : B), 0 ≤ v i
```

<a id="def-f9-positiveroots"></a>
**`F9.positiveRoots`** (line 165). The positive roots `Φ⁺`: the roots with all coefficients `≥ 0`.

```lean
def F9.positiveRoots.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  {β : B →₀ ℝ | β ∈ F9.roots cs ∧ F9.IsNonneg β}
```

Uses: [`F9.IsNonneg`](VERIFY-DEFINITIONS-2.md#def-f9-isnonneg), [`F9.roots`](VERIFY-DEFINITIONS-2.md#def-f9-roots).

<a id="def-f9-isrootreflection"></a>
**`F9.IsRootReflection`** (line 169). `t` is a reflection attached to the vector `β`: `β = σ(w) α_i` and `t = w s_i w⁻¹` for some `w ∈ W`, `i ∈ B` (for a root `β` this is `s_β`).

```lean
def F9.IsRootReflection.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → W → Prop :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) ↦
  ∃ (w : W) (i : B), ((F9.CoxeterSystem.geometricRepresentation cs) w) (F9.simpleRoot i) = β ∧ t = w * cs.simple i * w⁻¹
```

Uses: [`F9.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS-2.md#def-f9-coxetersystem-geometricrepresentation), [`F9.simpleRoot`](VERIFY-DEFINITIONS-2.md#def-f9-simpleroot).

<a id="def-f9-cosmatrix"></a>
**`F9.cosMatrix`** (line 188). The matrix `N = (cos (π / M i j))_{i ≠ j}` with zero diagonal (so the Gram matrix of the canonical form in the basis of simple roots is `1 - N`).

```lean
def F9.cosMatrix.{u_1} : {B : Type u_1} → [DecidableEq B] → CoxeterMatrix B → Matrix B B ℝ :=
fun {B : Type u_1} [DecidableEq B] (M : CoxeterMatrix B) ↦
  Matrix.of fun (i j : B) ↦ if i = j then 0 else Real.cos (Real.pi / ↑(M.M i j))
```

<a id="def-f9-refllength"></a>
**`F9.reflLength`** (line 198). The reflection length of `w`: the least `k` such that `w` is a product of `k` reflections of `cs` (Mathlib's `IsReflection`: the conjugates `u s_i u⁻¹` of the simple reflections).

```lean
def F9.reflLength.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℕ :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  sInf {k : ℕ | ∃ (ts : List W), ts.length = k ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w}
```

<a id="def-f9-isposrootof"></a>
**`F9.IsPosRootOf`** (line 204). `β` is the positive root of the reflection `t`: every reflection has exactly one positive root.

```lean
def F9.IsPosRootOf.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B →₀ ℝ) → Prop :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (t : W) (β : B →₀ ℝ) ↦
  β ∈ F9.positiveRoots cs ∧ F9.IsRootReflection cs β t
```

Uses: [`F9.positiveRoots`](VERIFY-DEFINITIONS-2.md#def-f9-positiveroots), [`F9.IsRootReflection`](VERIFY-DEFINITIONS-2.md#def-f9-isrootreflection).

## File `Library/Base009/Glue.lean`

<a id="def-f9-closedchamber"></a>
**`F9.closedChamber`** (line 36). The closed fundamental chamber `C̄ = {x :`.

```lean
def F9.closedChamber.{u_1} : {B : Type u_1} → CoxeterMatrix B → Set (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦
  {x : B →₀ ℝ | ∀ (i : B), 0 ≤ ((F9.CoxeterMatrix.geometricForm M) (F9.simpleRoot i)) x}
```

Uses: [`F9.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS-2.md#def-f9-coxetermatrix-geometricform), [`F9.simpleRoot`](VERIFY-DEFINITIONS-2.md#def-f9-simpleroot).

## File `Library/Base016/Basic.lean`

<a id="def-f16-parabolic"></a>
**`F16.parabolic`** (line 98). The standard parabolic subgroup `W_J` of a Coxeter system: the subgroup generated by the simple reflections `s_j`, `j ∈ J`.

```lean
def F16.parabolic.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set B → Subgroup W :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Set B) ↦
  Subgroup.closure (cs.simple '' J)
```

<a id="def-f16-longest"></a>
**`F16.longest`** (line 103). The longest element `w₀(K)` of the standard parabolic subgroup `W_K`: for finite `W_K` there is exactly one such element.

```lean
def F16.longest.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set B → W :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) ↦
  Classical.epsilon fun (u : W) ↦ u ∈ F16.parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u
```

Uses: [`F16.parabolic`](VERIFY-DEFINITIONS-2.md#def-f16-parabolic).

<a id="def-f16-opp"></a>
**`F16.opp`** (line 108). The opposition involution `ι_K` of `W_K`: `w₀(K) s_i w₀(K) = s_{ι_K i}` (for `i ∈ K`; chosen by `Classical.epsilon`, unspecified otherwise).

```lean
def F16.opp.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set B → B → B :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) (i : B) ↦
  Classical.epsilon fun (j : B) ↦ F16.longest cs K * cs.simple i * F16.longest cs K = cs.simple j
```

Uses: [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest).

## File `Library/Base018/Basic.lean`

<a id="def-f18-joinf"></a>
**`F18.joinF`** (line 27). 

```lean
def F18.joinF.{u_1} : {r : ℕ} →
  {V : Fin r → Type u_1} →
    [(j : Fin r) → LinearOrder (V j)] → ((j : Fin r) → Finset (Finset (V j))) → Finset (Finset (Σₗ (j : Fin r), V j)) :=
fun {r : ℕ} {V : Fin r → Type u_1} [(j : Fin r) → LinearOrder (V j)] (X : (j : Fin r) → Finset (Finset (V j))) ↦
  Finset.image (fun (t : (i : Fin r) → Finset (V i)) ↦ Finset.map toLex.toEmbedding (Finset.univ.sigma t))
    (Fintype.piFinset X)
```

<a id="def-f18-stabf"></a>
**`F18.stabF`** (line 72). 

```lean
def F18.stabF : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Finset (F16.CPFVtx B) → Subgroup W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (σ : Finset (F16.CPFVtx B)) ↦
  { carrier := {u : W | Finset.image (F16.act cs u) σ = σ}, mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act).

<a id="def-f18-parapres"></a>
**`F18.ParaPres`** (line 107). 

```lean
structure F18.ParaPres (B W : Type) [Group W] : Type 1
number of parameters: 3
fields:
  F18.ParaPres.r : ℕ
  F18.ParaPres.Q : Fin self.r → F18.CoxFactor
  F18.ParaPres.y : W
  F18.ParaPres.e : (j : Fin self.r) → (self.Q j).B → B
  F18.ParaPres.iota : (j : Fin self.r) → (self.Q j).G →* W
constructor:
  F18.ParaPres.mk {B W : Type} [Group W] (r : ℕ) (Q : Fin r → F18.CoxFactor) (y : W) (e : (j : Fin r) → (Q j).B → B)
    (iota : (j : Fin r) → (Q j).G →* W) : F18.ParaPres B W
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-f18-isparapres"></a>
**`F18.IsParaPres`** (line 126). (gen) `iota j (s_i) = y s_{e j i} y⁻¹`; (mat) `(Q j).M i i' = M (e j i) (e j i')`; (col) the restricted colouring `(Q j).chi i = χ (e j i)`; (inj) `(j, i) ↦ e j i` injective; (cross) `M = 2` between different factors (the factors commute: `P = P_1 × ... × P_r`); (iota) every `iota j` injective; (stab) `Stab_W(σ) = y W_J y⁻¹` with `J = ⋃_j e_j(B_j)`.

```lean
def F18.IsParaPres : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (F16.CPFVtx B) → F18.ParaPres B W → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (σ : Finset (F16.CPFVtx B)) (pres : F18.ParaPres B W) ↦
  (∀ (j : Fin pres.r) (i : (pres.Q j).B),
      (pres.iota j) ((pres.Q j).cs.simple i) = pres.y * cs.simple (pres.e j i) * pres.y⁻¹) ∧
    (∀ (j : Fin pres.r) (i i' : (pres.Q j).B), (pres.Q j).M.M i i' = M.M (pres.e j i) (pres.e j i')) ∧
      (∀ (j : Fin pres.r) (i : (pres.Q j).B), (pres.Q j).chi.colour i = χ.colour (pres.e j i)) ∧
        (Function.Injective fun (p : (j : Fin pres.r) × (pres.Q j).B) ↦ pres.e p.fst p.snd) ∧
          (∀ (j j' : Fin pres.r) (i : (pres.Q j).B) (i' : (pres.Q j').B),
              j ≠ j' → M.M (pres.e j i) (pres.e j' i') = 2) ∧
            (∀ (j : Fin pres.r), Function.Injective ⇑(pres.iota j)) ∧
              F18.stabF cs σ =
                Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj pres.y))
                  (F16.parabolic cs (⋃ (j : Fin pres.r), Set.range (pres.e j)))
```

Uses: [`F16.parabolic`](VERIFY-DEFINITIONS-2.md#def-f16-parabolic), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F18.stabF`](VERIFY-DEFINITIONS-2.md#def-f18-stabf), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

<a id="def-f18-pvtx"></a>
**`F18.PVtx`** (line 146). 

```lean
@[reducible] def F18.PVtx : {B W : Type} → [inst : Group W] → F18.ParaPres B W → Type :=
fun {B W : Type} [Group W] (pres : F18.ParaPres B W) ↦ Σₗ (j : Fin pres.r), F16.CPFVtx (pres.Q j).B
```

Uses: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-f18-cpfp"></a>
**`F18.cpfP`** (line 149). 

```lean
def F18.cpfP : {B W : Type} → [inst : Group W] → (pres : F18.ParaPres B W) → Finset (Finset (F18.PVtx pres)) :=
fun {B W : Type} [Group W] (pres : F18.ParaPres B W) ↦
  F18.joinF fun (j : Fin pres.r) ↦ F16.cpf (pres.Q j).cs (pres.Q j).chi
```

Uses: [`F18.joinF`](VERIFY-DEFINITIONS-2.md#def-f18-joinf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-f18-pelt"></a>
**`F18.pelt`** (line 152). `pelt g = ∏_j iota j (g j)`, a list product in the order of `Fin r` (the factors commute).

```lean
def F18.pelt : {B W : Type} → [inst : Group W] → (pres : F18.ParaPres B W) → ((j : Fin pres.r) → (pres.Q j).G) → W :=
fun {B W : Type} [Group W] (pres : F18.ParaPres B W) (g : (j : Fin pres.r) → (pres.Q j).G) ↦
  (List.ofFn fun (j : Fin pres.r) ↦ (pres.iota j) (g j)).prod
```

Uses: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-f18-pact"></a>
**`F18.pact`** (line 157). 

```lean
def F18.pact : {B W : Type} →
  [inst : Group W] → (pres : F18.ParaPres B W) → ((j : Fin pres.r) → (pres.Q j).G) → F18.PVtx pres → F18.PVtx pres :=
fun {B W : Type} [Group W] (pres : F18.ParaPres B W) (g : (j : Fin pres.r) → (pres.Q j).G) (x : F18.PVtx pres) ↦
  toLex ⟨(ofLex x).fst, F16.act (pres.Q (ofLex x).fst).cs (g (ofLex x).fst) (ofLex x).snd⟩
```

Uses: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-f18-iscoldiag"></a>
**`F18.IsColDiag`** (line 162). a permutation `δ` of the index set preserving the Coxeter matrix and the colouring.

```lean
def F18.IsColDiag : (Q : F18.CoxFactor) → Equiv.Perm Q.B → Prop :=
fun (Q : F18.CoxFactor) (δ : Equiv.Perm Q.B) ↦
  (∀ (i i' : Q.B), Q.M.M (δ i) (δ i') = Q.M.M i i') ∧ ∀ (i : Q.B), Q.chi.colour (δ i) = Q.chi.colour i
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-f18-dact"></a>
**`F18.dact`** (line 167). `δ` acts on `B →₀ ℝ` by permuting the basis (`α_i ↦ α_{δ i}`, `Finsupp.mapDomain`).

```lean
def F18.dact : {B : Type} → Equiv.Perm B → F16.CPFVtx B → F16.CPFVtx B :=
fun {B : Type} (δ : Equiv.Perm B) (v : F16.CPFVtx B) ↦
  { root := Finsupp.mapDomain (⇑δ) v.root, pt := Finsupp.mapDomain (⇑δ) v.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

<a id="def-f18-issimpaut"></a>
**`F18.IsSimpAut`** (line 180). `T` maps the vertex set of `X` bijectively onto itself, and a set of vertices is a face iff its image is a face.

```lean
def F18.IsSimpAut.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → (V → V) → Prop :=
fun {V : Type u_1} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) ↦
  Set.BijOn T ↑(F16.verts X) ↑(F16.verts X) ∧ ∀ s ⊆ F16.verts X, s ∈ X ↔ Finset.image T s ∈ X
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-f18-rankp"></a>
**`F18.rankP`** (line 240). `∑_j |B_j|` (`= |J|`).

```lean
def F18.rankP : {B W : Type} → [inst : Group W] → F18.ParaPres B W → ℕ :=
fun {B W : Type} [Group W] (pres : F18.ParaPres B W) ↦ ∑ j : Fin pres.r, Fintype.card (pres.Q j).B
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres).

## File `Library/Base019/Basic.lean`

<a id="def-f19-coxetermatrix-geometricform"></a>
**`F19.CoxeterMatrix.geometricForm`** (line 31). The canonical bilinear form of a Coxeter matrix on the free real vector space on the index set: the symmetric form whose Gram matrix in the basis of simple roots has entries `-cos (π / M i i')`.

```lean
def F19.CoxeterMatrix.geometricForm.{u_1} : {B : Type u_1} → CoxeterMatrix B → LinearMap.BilinForm ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦
  Finsupp.linearCombination ℝ fun (i : B) ↦ Finsupp.linearCombination ℝ fun (i' : B) ↦ -Real.cos (Real.pi / ↑(M.M i i'))
```

<a id="def-f19-coxetermatrix-geometricreflection"></a>
**`F19.CoxeterMatrix.geometricReflection`** (line 41). The simple reflection of the geometric representation attached to an index `i`: the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`.

```lean
def F19.CoxeterMatrix.geometricReflection.{u_1} : {B : Type u_1} → CoxeterMatrix B → B → Module.End ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) (i : B) ↦
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) fun₀ | i => 1) ∘ₗ (2 • (F19.CoxeterMatrix.geometricForm M) fun₀ | i => 1)
```

Uses: [`F19.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS-2.md#def-f19-coxetermatrix-geometricform).

<a id="def-f19-coxetersystem-geometricrepresentation"></a>
**`F19.CoxeterSystem.geometricRepresentation`** (line 59). The standard geometric representation of a Coxeter system: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.

```lean
def F19.CoxeterSystem.geometricRepresentation.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Representation ℝ W (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  cs.lift ⟨F19.CoxeterMatrix.geometricReflection M, ⋯⟩
```

Uses: [`F19.CoxeterMatrix.geometricReflection`](VERIFY-DEFINITIONS-2.md#def-f19-coxetermatrix-geometricreflection).

<a id="def-f19-simpleroot"></a>
**`F19.simpleRoot`** (line 87). The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.

```lean
def F19.simpleRoot.{u_1} : {B : Type u_1} → B → B →₀ ℝ :=
fun {B : Type u_1} (i : B) ↦ fun₀ | i => 1
```

<a id="def-f19-roots"></a>
**`F19.roots`** (line 91). The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`.

```lean
def F19.roots.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  {β : B →₀ ℝ | ∃ (w : W) (i : B), ((F19.CoxeterSystem.geometricRepresentation cs) w) (F19.simpleRoot i) = β}
```

Uses: [`F19.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS-2.md#def-f19-coxetersystem-geometricrepresentation), [`F19.simpleRoot`](VERIFY-DEFINITIONS-2.md#def-f19-simpleroot).

## File `Library/Base048/Basic.lean`

<a id="def-f48-refllength"></a>
**`F48.reflLength`** (line 19). The reflection length of `w`: the least `k` such that `w` is a product of `k` reflections of `cs` (Mathlib's `IsReflection`: the conjugates `u s_i u⁻¹` of the simple reflections).

```lean
def F48.reflLength.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℕ :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  sInf {k : ℕ | ∃ (ts : List W), ts.length = k ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w}
```

<a id="def-f48-absle"></a>
**`F48.absLe`** (line 45). `u ≤ w` iff `l(u) + l(u⁻¹ w) = l(w)`, `l = l_T`;.

```lean
def F48.absLe : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → W → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u w : W) ↦
  F48.reflLength cs u + F48.reflLength cs (u⁻¹ * w) = F48.reflLength cs w
```

Uses: [`F48.reflLength`](VERIFY-DEFINITIONS-2.md#def-f48-refllength).

<a id="def-f48-levprod"></a>
**`F48.levProd`** (line 50). for `f ⊆ Φ_{≥-1}`, the product of the reflections `t_α = rootRefl cs α` over `α ∈ f ∩ Π^(i)`, in the order of `Finset.toList` (JV: "the factors are pairwise commuting, so that the product is well-defined").

```lean
def F48.levProd : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) → ℕ → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (i : ℕ) ↦
  (List.map (F16.rootRefl cs) {a ∈ f | a ∈ F16.lev χ i}.toList).prod
```

Uses: [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.lev`](VERIFY-DEFINITIONS.md#def-f16-lev).

<a id="def-f48-jvprod"></a>
**`F48.jvProd`** (line 57). 

```lean
def F48.jvProd : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset (B →₀ ℝ)) ↦
  (List.map (F48.levProd χ f) (List.range (χ.order + 2)).reverse).prod
```

Uses: [`F48.levProd`](VERIFY-DEFINITIONS-2.md#def-f48-levprod), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-f48-gammajv"></a>
**`F48.gammaJV`** (line 62). 2.1 "which can be taken as a definition": the subsets `f` of `Φ_{≥-1}` with `f(h+1) ⋯ f(1) f(0) ∈ NC_k`, `k = |f|`, where `NC = [1, c]` for the absolute order and `NC_k` is its rank-`k` part (rank = reflection length).

```lean
def F48.gammaJV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (Finset (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  {f ∈ (F16.aPos cs).powerset |
    F48.absLe cs (F48.jvProd χ f) (χ.prod true * χ.prod false) ∧ F48.reflLength cs (F48.jvProd χ f) = f.card}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F48.absLe`](VERIFY-DEFINITIONS-2.md#def-f48-absle), [`F48.reflLength`](VERIFY-DEFINITIONS-2.md#def-f48-refllength), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F48.jvProd`](VERIFY-DEFINITIONS-2.md#def-f48-jvprod).

## File `Library/Base049/Basic.lean`

<a id="def-f49-tauc"></a>
**`F49.tauC`** (line 23). `tau_eq`. On `V \ Φ_{≥-1}` the second branch applies.

```lean
def F49.tauC : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Bool → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (e : Bool) (a : B →₀ ℝ) ↦
  if ∃ (i : B), χ.colour i ≠ e ∧ a = -F16.simpleRoot i then a
  else ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod e)) a
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Base062/Basic.lean`

<a id="def-f62-swapchi"></a>
**`F62.swapChi`** (line 22). black and white exchanged, `colour i := !χ.colour i`; the colour classes are the same two sets, so the commutation field is `χ`'s.

```lean
def F62.swapChi : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.Bicolouring cs :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  { colour := fun (i : B) ↦ !χ.colour i, comm := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Base074/Basic.lean`

<a id="def-f74-orbitsum"></a>
**`F74.orbitSum`** (line 37). the sum of the rays of its members (for an atom of `orbitC Φ π`).

```lean
def F74.orbitSum.{u_1, u_2} : {U : Type u_1} → [AddCommGroup U] → {ι : Type u_2} → (ι → U) → F16.AtomOf ι → U :=
fun {U : Type u_1} [AddCommGroup U] {ι : Type u_2} (ρ : ι → U) (A : F16.AtomOf ι) ↦ ∑ a ∈ A.val, ρ a
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof).

<a id="def-f74-fixin"></a>
**`F74.fixIn`** (line 42). 

```lean
def F74.fixIn.{u_1} : {U : Type u_1} →
  [inst : AddCommGroup U] → [inst_1 : _root_.Module ℝ U] → Submodule ℝ U → (U →ₗ[ℝ] U) → Submodule ℝ U :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] (E : Submodule ℝ U) (σ : U →ₗ[ℝ] U) ↦ E ⊓ (σ - 1).ker
```

<a id="def-f74-sigmaw"></a>
**`F74.sigmaW`** (line 174). on `V × V`, `(p, q) ↦ (σ(w) p, -σ(w) q)`.

```lean
def F74.sigmaW : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) w).prodMap (-(F16.CoxeterSystem.geometricRepresentation cs) w)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-f74-fixsigma"></a>
**`F74.fixSigma`** (line 179). 

```lean
def F74.fixSigma : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦ F74.fixIn ⊤ (F74.sigmaW cs w)
```

Uses: [`F74.sigmaW`](VERIFY-DEFINITIONS-2.md#def-f74-sigmaw), [`F74.fixIn`](VERIFY-DEFINITIONS-2.md#def-f74-fixin).

<a id="def-f74-xit"></a>
**`F74.xiT`** (line 182). 

```lean
def F74.xiT : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W → F74.XiVtx B → F74.XiVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (w : W)
    (v : F74.XiVtx B) ↦
  { half := v.half, vtx := F16.Tmap χ (if v.half = true then F16.Refl.SR else F16.Refl.S) w v.vtx }
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-f74-halfatoms"></a>
**`F74.halfAtoms`** (line 203). The two colour classes of the trace: the atoms all of whose vertices lie in the copy `half = b`.

```lean
def F74.halfAtoms : {B : Type} →
  Finset (Finset (F16.AtomOf (F74.XiVtx B))) → Bool → Finset (F16.AtomOf (F74.XiVtx B)) :=
fun {B : Type} (Φ : Finset (Finset (F16.AtomOf (F74.XiVtx B)))) (b : Bool) ↦ {A ∈ F16.verts Φ | ∀ v ∈ A.val, v.half = b}
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder).

## File `Library/Base074/RowIso.lean`

<a id="def-f74-rowiso-atomemb"></a>
**`F74.RowIso.atomEmb`** (line 21). The atoms of `X` pushed to the copy `b` of `Ξ`: `⟨s⟩ ↦ ⟨s.image (mk b)⟩` (injective: `XiVtx.mk b` is).

```lean
def F74.RowIso.atomEmb : {B : Type} → Bool → F16.AtomOf (F16.CPFVtx B) ↪ F16.AtomOf (F74.XiVtx B) :=
fun {B : Type} (b : Bool) ↦
  { toFun := fun (A : F16.AtomOf (F16.CPFVtx B)) ↦ { val := Finset.image (F74.XiVtx.mk b) A.val }, inj' := ⋯ }
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof).

## File `Library/Steps/A3easy.lean`

<a id="def-a3easy-psd"></a>
**`A3EASY.PSD`** (line 25). `K` is pure and shellable, of dimension `d - 1`.

```lean
def A3EASY.PSD : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℕ) ↦ F1.IsPure K ∧ SHL.Shellable K ∧ F1.dim K = ↑d - 1
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable).

<a id="def-a3easy-vt"></a>
**`A3EASY.Vt`** (line 28). The type of the vertices `[x; y]` of the print: a class is a set of pairs (place `x = (t, i)`, point `y`).

```lean
@[reducible] def A3EASY.Vt : Type → Type :=
fun (B : Type) ↦ Set ((ℤ × B) × (B →₀ ℝ))
```

<a id="def-a3easy-fixp"></a>
**`A3EASY.fixP`** (line 34). `Fix(w) = {x ∈ V : w x = x}`.

```lean
def A3EASY.fixP : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) w - LinearMap.id).ker
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-a3easy-fixn"></a>
**`A3EASY.fixN`** (line 37). `Fix(-w) = {x ∈ V : w x = -x}`.

```lean
def A3EASY.fixN : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) w + LinearMap.id).ker
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-a3easy-mlt"></a>
**`A3EASY.mlt`** (line 40). The multiplicity of `z` as an eigenvalue of `w` on `V_ℂ = ℂ ⊗ V`.

```lean
def A3EASY.mlt : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℂ → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (z : ℂ) ↦
  Module.finrank ℂ
    ↥(Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) w)) z)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-a3easy-isstar"></a>
**`A3EASY.IsStar`** (line 46). `st` is the map `i ↦ i*` of the print: `F_h α_i = -α_{i*}`, that is `α_{i*} = -w₀ α_i`.

```lean
def A3EASY.IsStar : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) ↦
  ∀ (i : B),
    ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)
```

Uses: [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-a3easy-iscpf"></a>
**`A3EASY.IsCPF`** (line 50). 

```lean
def A3EASY.IsCPF : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Finset (Finset (A3EASY.Vt B)) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (K : Finset (Finset (A3EASY.Vt B))) ↦
  ∀ (F : Finset (A3EASY.Vt B)), F ∈ K ↔ ∃ A ∈ VIII11M.Fcs χ st m, ↑F ⊆ A
```

Uses: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-a3easy-dict"></a>
**`A3EASY.Dict`** (line 54). y]`: a bijection of the vertices, the faces correspond, it commutes with `w ∈ W`; and with `S = fuS`, `L = mh + 2`: `S₁ = fuR^(L-m) S` (`s1`) and `S₂ = fuR^(L-m+1) S` (`s2`).`.

```lean
structure A3EASY.Dict {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} [Finite W]
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ : FUSS.FussVtx B → A3EASY.Vt B) : Prop
number of parameters: 11
fields:
  A3EASY.Dict.bij : Set.BijOn Φ (↑(F16.verts (P1OF.cpfL cs χ m))) (VIII11M.Vtx χ st m)
  A3EASY.Dict.face : ∀ (F : Set (A3EASY.Vt B)), (∃ A ∈ VIII11M.Fcs χ st m, F ⊆ A) ↔ ∃ f ∈ P1OF.cpfL cs χ m, F = Φ '' ↑f
  A3EASY.Dict.act : ∀ (w : W), ∀ v ∈ F16.verts (P1OF.cpfL cs χ m), Φ (R3EVEN.fuAct cs w v) = VIII11M.Wa cs w (Φ v)
  A3EASY.Dict.rot : ∀ v ∈ F16.verts (P1OF.cpfL cs χ m), VIII11M.Rm χ st (Φ (R3EVEN.fuR χ m v)) = Φ v
  A3EASY.Dict.s1 : ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
      VIII11M.S1 (Φ v) = Φ ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v))
  A3EASY.Dict.s2 : ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
      VIII11M.S2 χ st (Φ v) = Φ ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m + 1] (R3EVEN.fuS χ m v))
constructor:
  A3EASY.Dict.mk {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} [Finite W]
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {Φ : FUSS.FussVtx B → A3EASY.Vt B}
    (bij : Set.BijOn Φ (↑(F16.verts (P1OF.cpfL cs χ m))) (VIII11M.Vtx χ st m))
    (face : ∀ (F : Set (A3EASY.Vt B)), (∃ A ∈ VIII11M.Fcs χ st m, F ⊆ A) ↔ ∃ f ∈ P1OF.cpfL cs χ m, F = Φ '' ↑f)
    (act : ∀ (w : W), ∀ v ∈ F16.verts (P1OF.cpfL cs χ m), Φ (R3EVEN.fuAct cs w v) = VIII11M.Wa cs w (Φ v))
    (rot : ∀ v ∈ F16.verts (P1OF.cpfL cs χ m), VIII11M.Rm χ st (Φ (R3EVEN.fuR χ m v)) = Φ v)
    (s1 :
      ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
        VIII11M.S1 (Φ v) = Φ ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)))
    (s2 :
      ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
        VIII11M.S2 χ st (Φ v) = Φ ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m + 1] (R3EVEN.fuS χ m v))) :
    A3EASY.Dict χ st m Φ
```

Uses: [`VIII11M.Vtx`](VERIFY-DEFINITIONS-3.md#def-viii11m-vtx), [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`VIII11M.Rm`](VERIFY-DEFINITIONS-3.md#def-viii11m-rm), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-a3easy-model"></a>
**`A3EASY.MODEL`** (line 66). The model. For `m ≥ 2` the map `i ↦ i*` exists and is unique, the complex `CPF^(m)(W)` on the classes `[x; y]` exists, and there is an isomorphism `Φ` from the vector model with the formulas of `Dict`.

```lean
def A3EASY.MODEL : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃! st : B → B, A3EASY.IsStar χ st) ∧
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              (∃! K : Finset (Finset (A3EASY.Vt B)), A3EASY.IsCPF χ st m K) ∧
                ∃ (Φ : FUSS.FussVtx B → A3EASY.Vt B), A3EASY.Dict χ st m Φ
```

Uses: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`A3EASY.Dict`](VERIFY-DEFINITIONS-2.md#def-a3easy-dict), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`A3EASY.IsCPF`](VERIFY-DEFINITIONS-2.md#def-a3easy-iscpf).

<a id="def-a3easy-conj"></a>
**`A3EASY.CONJ`** (line 72). The conjugacy.

```lean
def A3EASY.CONJ : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        Even m →
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              (∀ (Φ : FUSS.FussVtx B → A3EASY.Vt B),
                  A3EASY.Dict χ st m Φ →
                    ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                      VIII11M.S1 (Φ ((R3EVEN.fuR χ m)^[(m * χ.order + 2 - m) / 2] v)) =
                          Φ ((R3EVEN.fuR χ m)^[(m * χ.order + 2 - m) / 2] (R3EVEN.fuS χ m v)) ∧
                        VIII11M.S2 χ st (Φ ((R3EVEN.fuR χ m)^[(m * χ.order + 2 - m) / 2 + 1] v)) =
                          Φ ((R3EVEN.fuR χ m)^[(m * χ.order + 2 - m) / 2 + 1] (R3EVEN.fuT χ m v))) ∧
                ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
                  A3EASY.IsCPF χ st m K →
                    ∀ (w : W),
                      F16.SimpIso (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) ∅ w)
                          (F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S1 (VIII11M.Wa cs w v)) ∧
                        F16.SimpIso (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) ∅ w)
                          (F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S2 χ st (VIII11M.Wa cs w v))
```

Uses: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`R3EVEN.fuT`](VERIFY-DEFINITIONS-3.md#def-r3even-fut), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`A3EASY.Dict`](VERIFY-DEFINITIONS-2.md#def-a3easy-dict), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`R3EVEN.KG`](VERIFY-DEFINITIONS-3.md#def-r3even-kg), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`A3EASY.IsCPF`](VERIFY-DEFINITIONS-2.md#def-a3easy-iscpf), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-a3easy-thmd2"></a>
**`A3EASY.THMD2`** (line 83). Theorem D.2 (Both reflections at even `m`).

```lean
def A3EASY.THMD2 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        Even m →
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
                A3EASY.IsCPF χ st m K →
                  ∀ (w : W),
                    A3EASY.PSD (F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S1 (VIII11M.Wa cs w v))
                        (Module.finrank ℝ ↥(A3EASY.fixP cs w)) ∧
                      A3EASY.PSD (F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S2 χ st (VIII11M.Wa cs w v))
                        (Module.finrank ℝ ↥(A3EASY.fixN cs w))
```

Uses: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`A3EASY.fixN`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixn), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`A3EASY.fixP`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixp), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`A3EASY.PSD`](VERIFY-DEFINITIONS-2.md#def-a3easy-psd), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`A3EASY.IsCPF`](VERIFY-DEFINITIONS-2.md#def-a3easy-iscpf), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa).

<a id="def-a3easy-refl57"></a>
**`A3EASY.REFL57`** (line 90). for every reflection.

```lean
def A3EASY.REFL57 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        Even m →
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              (∀ v ∈ VIII11M.Vtx χ st m,
                  VIII11M.S2 χ st v = (VIII11M.Rm χ st)^[m * χ.order + 1] (VIII11M.S1 v) ∧
                    ∀ (l : ℕ),
                      (VIII11M.Rm χ st)^[2 * l] (VIII11M.S1 ((VIII11M.Rm χ st)^[l] v)) =
                          (VIII11M.Rm χ st)^[l] (VIII11M.S1 v) ∧
                        (VIII11M.Rm χ st)^[2 * l + 1] (VIII11M.S1 ((VIII11M.Rm χ st)^[l + 1] v)) =
                          (VIII11M.Rm χ st)^[l + 1] (VIII11M.S2 χ st v)) ∧
                ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
                  A3EASY.IsCPF χ st m K →
                    ∀ (k : ℕ) (w : W),
                      (Even k →
                          A3EASY.PSD
                            (F16.orbitC K fun (v : A3EASY.Vt B) ↦
                              (VIII11M.Rm χ st)^[k] (VIII11M.S1 (VIII11M.Wa cs w v)))
                            (Module.finrank ℝ ↥(A3EASY.fixP cs w))) ∧
                        (Odd k →
                          A3EASY.PSD
                            (F16.orbitC K fun (v : A3EASY.Vt B) ↦
                              (VIII11M.Rm χ st)^[k] (VIII11M.S1 (VIII11M.Wa cs w v)))
                            (Module.finrank ℝ ↥(A3EASY.fixN cs w)))
```

Uses: [`VIII11M.Vtx`](VERIFY-DEFINITIONS-3.md#def-viii11m-vtx), [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`A3EASY.fixN`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixn), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`A3EASY.fixP`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixp), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`VIII11M.Rm`](VERIFY-DEFINITIONS-3.md#def-viii11m-rm), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`A3EASY.PSD`](VERIFY-DEFINITIONS-2.md#def-a3easy-psd), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`A3EASY.IsCPF`](VERIFY-DEFINITIONS-2.md#def-a3easy-iscpf), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-a3easy-rot1838"></a>
**`A3EASY.ROT1838`** (line 103). Let `m ≥ 2`, let `R` be the rotation, and let `s` be the multiplicity of `exp(2πi k/(mh + 2))` as an eigenvalue of `w`.

```lean
def A3EASY.ROT1838 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (st : B → B),
          A3EASY.IsStar χ st →
            ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
              A3EASY.IsCPF χ st m K →
                ∀ (k : ℕ) (w : W),
                  have O := F16.orbitC K fun (v : A3EASY.Vt B) ↦ (VIII11M.Rm χ st)^[k] (VIII11M.Wa cs w v);
                  have s := A3EASY.mlt cs w (Complex.exp (2 * ↑Real.pi * Complex.I * ↑k / (↑m * ↑χ.order + 2)));
                  F1.IsPure O ∧
                    F1.IsCM O ∧
                      F1.dim O = ↑s - 1 ∧
                        (k = 0 ∨ s ≤ 2 → SHL.Shellable O) ∧
                          (Module.Free ℤ (F1.homology O (↑s - 1)) ∧
                              Module.Finite ℤ (F1.homology O (↑s - 1)) ∧
                                Module.finrank ℤ (F1.homology O (↑s - 1)) = (m * χ.order + 1) ^ s) ∧
                            ∀ (i : ℤ), i ≠ ↑s - 1 → Subsingleton (F1.homology O i)
```

Uses: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`A3EASY.mlt`](VERIFY-DEFINITIONS-2.md#def-a3easy-mlt), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`VIII11M.Rm`](VERIFY-DEFINITIONS-3.md#def-viii11m-rm), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`A3EASY.IsCPF`](VERIFY-DEFINITIONS-2.md#def-a3easy-iscpf), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-a3easy-zz"></a>
**`A3EASY.zz`** (line 115). The number `exp(2πi k/(h + 2))`.

```lean
def A3EASY.zz : ℕ → ℕ → ℂ :=
fun (h k : ℕ) ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑k / (↑h + 2))
```

<a id="def-a3easy-ok"></a>
**`A3EASY.OK`** (line 118). The orbit complex of `R₀^k ∘ w` on `CPF(W)`; `F` is one of the two reflections, and `R₀ = F' F`.

```lean
def A3EASY.OK : (Q : F18.CoxFactor) → F16.Refl → ℕ → Q.G → Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B))) :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (k : ℕ) (w : Q.G) ↦
  F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ (P3HT.R0 Q F)^[k] (F16.act Q.cs w v)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`P3HT.R0`](VERIFY-DEFINITIONS-3.md#def-p3ht-r0), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-a3easy-oftype"></a>
**`A3EASY.OfType`** (line 122). The Coxeter matrix of `Q` is `m`, through the numbering `ν` of the nodes.

```lean
def A3EASY.OfType : (Q : F18.CoxFactor) → {n : ℕ} → Q.B ≃ Fin n → (Fin n → Fin n → ℕ) → Prop :=
fun (Q : F18.CoxFactor) {n : ℕ} (ν : Q.B ≃ Fin n) (m : Fin n → Fin n → ℕ) ↦
  ∀ (k l : Fin n), Q.M.M (ν.symm k) (ν.symm l) = m k l
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-a3easy-w22"></a>
**`A3EASY.w22`** (line 125). The element `s₁s₃s₂s₃s₄s₂` of a group of type `D₄` with the branch node 2 (`Fin 4` numbers the nodes from 0): a representative of the class `(| 2, 2)`.

```lean
def A3EASY.w22 : (Q : F18.CoxFactor) → Q.B ≃ Fin 4 → Q.G :=
fun (Q : F18.CoxFactor) (ν : Q.B ≃ Fin 4) ↦ Q.cs.wordProd (List.map ⇑ν.symm [0, 2, 1, 2, 3, 1])
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-a3easy-rot1375"></a>
**`A3EASY.ROT1375`** (line 128). Each finite irreducible `W` with a colouring, both rotations `R₀`, each `k` and `w`: the dimension of the orbit complex of `R₀^k ∘ w` is the multiplicity of `exp(2πi k/(h + 2))` as an eigenvalue of `w`, minus 1.

```lean
def A3EASY.ROT1375 : Prop :=
∀ (Q : F18.CoxFactor) (F : F16.Refl),
  (∀ (k : ℕ) (w : Q.G), F1.dim (A3EASY.OK Q F k w) = ↑(A3EASY.mlt Q.cs w (A3EASY.zz Q.chi.order k)) - 1) ∧
    (∀ (ν : Q.B ≃ Fin 2),
        A3EASY.OfType Q ν REM3.mB2 →
          Q.chi.order = 4 ∧
            ∀ (k : ℕ) (w : Q.G),
              0 < k →
                k < 6 →
                  k ≠ 3 →
                    A3EASY.mlt Q.cs w (A3EASY.zz 4 k) ≤ 1 ∧
                      ((∃ A ∈ A3EASY.OK Q F k w, A.Nonempty) →
                        A3EASY.mlt Q.cs w (A3EASY.zz 4 k) = 1 ∧ F1.dim (A3EASY.OK Q F k w) = 0)) ∧
      (∀ (ν : Q.B ≃ Fin 3),
          A3EASY.OfType Q ν REM3.mB3 →
            Q.chi.order = 6 ∧
              ∀ (k : ℕ) (w : Q.G),
                0 < k →
                  k < 8 →
                    k ≠ 4 →
                      A3EASY.mlt Q.cs w (A3EASY.zz 6 k) ≤ 1 ∧
                        ((∃ A ∈ A3EASY.OK Q F k w, A.Nonempty) →
                          A3EASY.mlt Q.cs w (A3EASY.zz 6 k) = 1 ∧ F1.dim (A3EASY.OK Q F k w) = 0)) ∧
        (∀ (ν : Q.B ≃ Fin 3),
            A3EASY.OfType Q ν REM3.mA3 →
              Q.chi.order = 4 ∧
                ∀ (k : ℕ) (w : Q.G),
                  0 < k →
                    k < 6 →
                      have ex := k = 3 ∧ IsConj (Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2)) w;
                      (ex → A3EASY.mlt Q.cs w (A3EASY.zz 4 k) = 2 ∧ F1.dim (A3EASY.OK Q F k w) = 1) ∧
                        (¬ex →
                          A3EASY.mlt Q.cs w (A3EASY.zz 4 k) ≤ 1 ∧
                            ((∃ A ∈ A3EASY.OK Q F k w, A.Nonempty) →
                              A3EASY.mlt Q.cs w (A3EASY.zz 4 k) = 1 ∧ F1.dim (A3EASY.OK Q F k w) = 0))) ∧
          ∀ (ν : Q.B ≃ Fin 4),
            A3EASY.OfType Q ν REM3.mD4 →
              Q.chi.order = 6 ∧
                (∀ (w : Q.G),
                    IsConj (A3EASY.w22 Q ν) w ↔
                      ∀ (v : Q.B →₀ ℝ),
                        ((F16.CoxeterSystem.geometricRepresentation Q.cs) w)
                            (((F16.CoxeterSystem.geometricRepresentation Q.cs) w) v) =
                          -v) ∧
                  ∀ (k : ℕ) (w : Q.G),
                    0 < k →
                      k < 8 →
                        k ≠ 4 →
                          have ex := (k = 2 ∨ k = 6) ∧ IsConj (A3EASY.w22 Q ν) w;
                          (ex → A3EASY.mlt Q.cs w (A3EASY.zz 6 k) = 2 ∧ F1.dim (A3EASY.OK Q F k w) = 1) ∧
                            (¬ex →
                              A3EASY.mlt Q.cs w (A3EASY.zz 6 k) ≤ 1 ∧
                                ((∃ A ∈ A3EASY.OK Q F k w, A.Nonempty) →
                                  A3EASY.mlt Q.cs w (A3EASY.zz 6 k) = 1 ∧ F1.dim (A3EASY.OK Q F k w) = 0))
```

Uses: [`REM3.mB2`](VERIFY-DEFINITIONS-3.md#def-rem3-mb2), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`A3EASY.mlt`](VERIFY-DEFINITIONS-2.md#def-a3easy-mlt), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`A3EASY.OK`](VERIFY-DEFINITIONS-2.md#def-a3easy-ok), [`A3EASY.zz`](VERIFY-DEFINITIONS-2.md#def-a3easy-zz), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`REM3.mB3`](VERIFY-DEFINITIONS-3.md#def-rem3-mb3), [`A3EASY.OfType`](VERIFY-DEFINITIONS-2.md#def-a3easy-oftype), [`REM3.mA3`](VERIFY-DEFINITIONS-3.md#def-rem3-ma3), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`REM3.mD4`](VERIFY-DEFINITIONS-3.md#def-rem3-md4), [`A3EASY.w22`](VERIFY-DEFINITIONS-2.md#def-a3easy-w22), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/A3polymain.lean`

<a id="def-a3poly-hgt"></a>
**`A3POLY.hgt`** (line 26). the height `b` for the middle node and `1` for the two end nodes.

```lean
def A3POLY.hgt : ℝ → Fin 3 → ℝ :=
fun (b : ℝ) (i : Fin 3) ↦ if i = 1 then b else 1
```

<a id="def-a3poly-zv"></a>
**`A3POLY.zv`** (line 29). the vector `ζ^k g ω_i` of `V ⊗ ℂ = V × V`, `ζ = exp(πi/(4m+2))`, `ω_i` the fundamental weights of type `A_3`.

```lean
def A3POLY.zv : {W : Type} →
  [inst : Group W] → CoxeterSystem (CoxeterMatrix.A 3) W → ℕ → ℤ → W → Fin 3 → (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) :=
fun {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (m : ℕ) (k : ℤ) (g : W) (i : Fin 3) ↦
  (ROTCM.rotL (Fin 3) (↑k * (Real.pi / (4 * ↑m + 2))))
    (((F16.CoxeterSystem.geometricRepresentation cs) g) (TWM.fundW (CoxeterMatrix.A 3) i), 0)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

## File `Library/Steps/Brchart.lean`

<a id="def-brchart-bridgelandruddat94for"></a>
**`BRCHART.BridgelandRuddat94For`** (line 173). The named hypothesis, the conclusion of Bridgeland and Ruddat, Theorem 9.4, for a complex manifold `X`: `X` and `𝒮` (with the atlas of the source) are isomorphic complex manifolds.

```lean
def BRCHART.BridgelandRuddat94For.{u, v, w} : {B : Type} →
  [Fintype B] →
    (A : CLCHART.TropAtlas) →
      ChartedSpace (B → ℂ) ↑A.S →
        {E : Type u} →
          {H : Type v} →
            [inst : NormedAddCommGroup E] →
              [inst_1 : NormedSpace ℂ E] →
                [inst_2 : TopologicalSpace H] →
                  ModelWithCorners ℂ E H → (X : Type w) → [inst : TopologicalSpace X] → [ChartedSpace H X] → Prop :=
fun {B : Type} [Fintype B] (A : CLCHART.TropAtlas) (c : ChartedSpace (B → ℂ) ↑A.S) {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H] (J : ModelWithCorners ℂ E H) (X : Type w)
    [TopologicalSpace X] [ChartedSpace H X] ↦
  Nonempty (Diffeomorph J (modelWithCornersSelf ℂ (B → ℂ)) X ↑A.S ⊤)
```

Uses: [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas).

## File `Library/Steps/Brg.lean`

<a id="def-hxbrgaux-restr"></a>
**`HXBRGAux.restr`** (line 39). The Coxeter matrix restricted to the nodes with `p`.

```lean
def HXBRGAux.restr : {B : Type} → CoxeterMatrix B → (p : B → Prop) → CoxeterMatrix { b : B // p b } :=
fun {B : Type} (M : CoxeterMatrix B) (p : B → Prop) ↦
  { M := fun (i j : { b : B // p b }) ↦ M.M ↑i ↑j, isSymm := ⋯, diagonal := ⋯, off_diagonal := ⋯ }
```

<a id="def-hxbrgaux-split"></a>
**`HXBRGAux.Split`** (line 53). No edge between the nodes with `p` and the others.

```lean
def HXBRGAux.Split : {B : Type} → {M : CoxeterMatrix B} → {p : B → Prop} → Prop :=
fun {B : Type} {M : CoxeterMatrix B} {p : B → Prop} ↦ ∀ (b b' : B), p b → ¬p b' → M.M b b' = 2
```

<a id="def-hxbrgaux-chir"></a>
**`HXBRGAux.chiR`** (line 253). The colouring of the block `p`.

```lean
def HXBRGAux.chiR : {B : Type} →
  [DecidableEq B] →
    {M : CoxeterMatrix B} →
      {p : B → Prop} →
        [DecidablePred p] →
          {W : Type} →
            [inst : Group W] →
              (cs : CoxeterSystem M W) →
                HXBRGAux.Split → F16.Bicolouring cs → F16.Bicolouring (HXBRGAux.restr M p).toCoxeterSystem :=
fun {B : Type} [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p] {W : Type} [Group W]
    (cs : CoxeterSystem M W) (hp : HXBRGAux.Split) (χ : F16.Bicolouring cs) ↦
  { colour := fun (i : { b : B // p b }) ↦ χ.colour ↑i, comm := ⋯ }
```

Uses: [`HXBRGAux.restr`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-restr), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXBRGAux.Split`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-split).

## File `Library/Steps/Cap11cx.lean`

<a id="def-cap11cx-bres"></a>
**`CAP11CX.Bres`** (line 10). `B = (1 - ρ(γ))⁻¹`, the ring inverse in the endomorphisms of `ℝ^B`.

```lean
def CAP11CX.Bres : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Module.End ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) ↦
  Ring.inverse (LinearMap.id - (F16.CoxeterSystem.geometricRepresentation cs) γ)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-cap11cx-eform"></a>
**`CAP11CX.Eform`** (line 14). `E(x, y) = (B x, y)` for the canonical form.

```lean
def CAP11CX.Eform : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B →₀ ℝ) → (B →₀ ℝ) → ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (x y : B →₀ ℝ) ↦
  ((F16.CoxeterMatrix.geometricForm M) ((CAP11CX.Bres cs γ) x)) y
```

Uses: [`CAP11CX.Bres`](VERIFY-DEFINITIONS-2.md#def-cap11cx-bres), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

## File `Library/Steps/Clbelt.lean`

<a id="def-clbelt-upe"></a>
**`CLBELT.upE`** (line 116). the shift as a permutation of the labels.

```lean
def CLBELT.upE : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Equiv.Perm (VIII10A.Lbl cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  Equiv.ofBijective (CLHALF.up χ) ⋯
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHALF.up`](VERIFY-DEFINITIONS-2.md#def-clhalf-up), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

## File `Library/Steps/Clbound.lean`

<a id="def-clbound-isflat"></a>
**`CLBOUND.IsFlat`** (line 22). `w` is a flat vector on `U`: `w` is holomorphic and `dw = Om w`, that is `d_ξ w = ∑_u ((u, ξ)/(u, z)) (u, w) u`, the sum over the positive roots.

```lean
def CLBOUND.IsFlat : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → CoxeterSystem M W → ((B → ℂ) → B → ℂ) → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (w : (B → ℂ) → B → ℂ)
    (U : Set (B → ℂ)) ↦
  ∀ z ∈ U, DifferentiableAt ℂ w z ∧ ∀ (ξ : B → ℂ), (fderiv ℂ w z) ξ = ((LINEZ.Om cs z) ξ) (w z)
```

Uses: [`LINEZ.EndV`](VERIFY-DEFINITIONS-2.md#def-linez-endv), [`LINEZ.Om`](VERIFY-DEFINITIONS-2.md#def-linez-om).

<a id="def-clbound-zn"></a>
**`CLBOUND.Zn`** (line 26). The region given by the signs of real and imaginary parts: `Re (e (b, z)) > 0` for `b ∈ P` and `Im (e (b, z)) > 0` for `b ∈ Q`.

```lean
def CLBOUND.Zn : {B : Type} → [Fintype B] → CoxeterMatrix B → ℂ → Set (B →₀ ℝ) → Set (B →₀ ℝ) → Set (B → ℂ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (e : ℂ) (P Q : Set (B →₀ ℝ)) ↦
  {z : B → ℂ | (∀ b ∈ P, 0 < (e * (CLFOLDOPP.pr M b) z).re) ∧ ∀ b ∈ Q, 0 < (e * (CLFOLDOPP.pr M b) z).im}
```

Uses: [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr).

<a id="def-clbound-ue"></a>
**`CLBOUND.Ue`** (line 30). `Re (e (b, z)) > 0` for each positive root `b`.

```lean
def CLBOUND.Ue : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → ℂ → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (e : ℂ) ↦
  {z : B → ℂ | ∀ (u : VIII10A.Lbl cs), F16.IsNonneg ↑u → 0 < (e * (CLFOLDOPP.pr M ↑u) z).re}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg).

<a id="def-clbound-cj"></a>
**`CLBOUND.Cj`** (line 33). The tube `s_j(C + iV)`; it has the wall `H_j` in common with `C + iV`.

```lean
def CLBOUND.Cj : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → B → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (j : B) ↦
  {z : B → ℂ | (LINEZ.gC cs (cs.simple j)) z ∈ OBEDGE.tube M}
```

Uses: [`LINEZ.EndV`](VERIFY-DEFINITIONS-2.md#def-linez-endv), [`LINEZ.gC`](VERIFY-DEFINITIONS-2.md#def-linez-gc), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-clbound-dj"></a>
**`CLBOUND.Dj`** (line 36). `Re (b, z) > 0` for each positive root `b` that is not `α_j`, and `s Im (α_j, z) > 0`.

```lean
def CLBOUND.Dj : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → ℝ → B → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (s : ℝ) (j : B) ↦
  {z : B → ℂ |
    (∀ (u : VIII10A.Lbl cs), F16.IsNonneg ↑u → ↑u ≠ F16.simpleRoot j → 0 < ((CLFOLDOPP.pr M ↑u) z).re) ∧
      0 < s * ((CLFOLDOPP.pr M (F16.simpleRoot j)) z).im}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-clbound-good"></a>
**`CLBOUND.Good`** (line 40). `R` is open, convex, and has no mirror points; and each solution `f` on `R` has a bounded gradient on each bounded part of `R`, is Lipschitz there, and extends continuously to the closure of `R`.

```lean
def CLBOUND.Good : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (R : Set (B → ℂ)) ↦
  IsOpen R ∧
    Convex ℝ R ∧
      CLSOL.NoMirror cs R ∧
        ∀ (f : (B → ℂ) → ℂ),
          (∀ z ∈ R, CLFOLDOPP.IsSol cs χ f z) →
            (∀ (r : ℝ), ∃ (C : ℝ), ∀ z ∈ R, ‖z‖ ≤ r → ‖fderiv ℂ f z‖ ≤ C) ∧
              (∀ (r : ℝ), ∃ (L : NNReal), LipschitzOnWith L f (R ∩ Metric.closedBall 0 r)) ∧
                ∃ (F : (B → ℂ) → ℂ), ContinuousOn F (closure R) ∧ Set.EqOn F f R
```

Uses: [`CLSOL.NoMirror`](VERIFY-DEFINITIONS.md#def-clsol-nomirror), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

## File `Library/Steps/Clchart.lean`

<a id="def-clchart-reach"></a>
**`CLCHART.Reach`** (line 51). `φ` is the coordinate change from the first seed (with the matrix `v₀`) to a seed with the matrix `v` along some word of mutations.

```lean
inductive CLCHART.Reach : {I : Type} → [DecidableEq I] → Matrix I I ℝ → Matrix I I ℝ → ((I → ℝ) → I → ℝ) → Prop
number of parameters: 3
constructors:
CLCHART.Reach.base : ∀ {I : Type} [inst : DecidableEq I] {v₀ : Matrix I I ℝ}, CLCHART.Reach v₀ v₀ id
CLCHART.Reach.step : ∀ {I : Type} [inst : DecidableEq I] {v₀ v : Matrix I I ℝ} {φ : (I → ℝ) → I → ℝ} (k : I),
  CLCHART.Reach v₀ v φ → CLCHART.Reach v₀ (CLCHART.mutM v k) (CLCHART.mutT v k ∘ φ)
```

Uses: [`CLCHART.mutM`](VERIFY-DEFINITIONS.md#def-clchart-mutm), [`CLCHART.mutT`](VERIFY-DEFINITIONS.md#def-clchart-mutt).

<a id="def-clchart-s"></a>
**`CLCHART.S`** (line 56). The cluster stability space of the matrix `v₀`, written in the chart of the first seed.

```lean
def CLCHART.S : {I : Type} → [DecidableEq I] → Matrix I I ℝ → Set ((I → ℝ) × (I → ℝ)) :=
fun {I : Type} [DecidableEq I] (v₀ : Matrix I I ℝ) ↦
  {p : (I → ℝ) × (I → ℝ) |
    ∃ (v : Matrix I I ℝ) (φ : (I → ℝ) → I → ℝ),
      CLCHART.Reach v₀ v φ ∧ ∀ (i : I), ↑(φ p.1 i) + ↑(φ p.2 i) * Complex.I ∈ CLCHART.Hhalf}
```

Uses: [`CLCHART.Hhalf`](VERIFY-DEFINITIONS.md#def-clchart-hhalf), [`CLCHART.Reach`](VERIFY-DEFINITIONS-2.md#def-clchart-reach).

<a id="def-clchart-isforget"></a>
**`CLCHART.IsForget`** (line 105). `p` forgets the mark in `W` of the straight fan: the point with the coefficients `y` on the cluster `a` of the first copy and `x` on the cluster `b` of the second copy, in the chamber with the mark `g`, goes to the pair (`x` on `b`, `y` on `a`) of points of the tropical space, in the coordinates `q_i = ∑ G_ij x_j` of the cluster of the negative simple roots.

```lean
def CLCHART.IsForget : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (CLCHART.VC cs → (B → ℝ) × (B → ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (p : CLCHART.VC cs → (B → ℝ) × (B → ℝ)) ↦
  ∀ (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ) (G H : Matrix B B ℝ),
    FANCHAR.Lists χ a →
      FANCHAR.Lists χ b →
        CLJUMP.IsTrans χ a b r →
          (∀ (i : B), 0 ≤ y i) →
            (∀ (j : B), 0 ≤ x j) →
              FANCHAR.IsWindow χ (fun (i : B) ↦ -F16.simpleRoot i) b G →
                FANCHAR.IsWindow χ (fun (i : B) ↦ -F16.simpleRoot i) a H →
                  p ((CLCHART.toVC cs) ((CLSTAB.act cs g) (CLSTAB.pt cs χ k a b r y x))) =
                    (fun (i : B) ↦ ∑ j : B, G i j * x j, fun (i : B) ↦ ∑ j : B, H i j * y j)
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLSTAB.act`](VERIFY-DEFINITIONS.md#def-clstab-act), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc), [`CLSTAB.pt`](VERIFY-DEFINITIONS.md#def-clstab-pt), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`CLJUMP.IsTrans`](VERIFY-DEFINITIONS.md#def-cljump-istrans), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Clcross.lean`

<a id="def-clcross-rm"></a>
**`CLCROSS.rm`** (line 22). `A w`, for a real matrix `A` and a complex vector `w`.

```lean
def CLCROSS.rm : {B : Type} → [Fintype B] → Matrix B B ℝ → (B → ℂ) → B → ℂ :=
fun {B : Type} [Fintype B] (A : Matrix B B ℝ) (w : B → ℂ) ↦ (A.map Complex.ofReal).mulVec w
```

## File `Library/Steps/Clends.lean`

<a id="def-clends-halfnum"></a>
**`CLENDS.HalfNum`** (line 48). `d` = the numbers of the half turns: the half turn of `p_k` through `D_j^±` is `p_k ± i d_jk p_j`.

```lean
def CLENDS.HalfNum : {B W : Type} →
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

## File `Library/Steps/Clfoldopp.lean`

<a id="def-clfoldopp-mv"></a>
**`CLFOLDOPP.mv`** (line 985). multiplication by `e^s` on `V_ℂ`.

```lean
def CLFOLDOPP.mv : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → ℂ → CLCHART.VC cs → CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (s : ℂ) (e : CLCHART.VC cs) ↦
  Real.exp s.re • CLHALF.zc cs s.im e
```

Uses: [`CLHALF.zc`](VERIFY-DEFINITIONS-2.md#def-clhalf-zc), [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc).

## File `Library/Steps/Clhalf.lean`

<a id="def-clhalf-isflow"></a>
**`CLHALF.IsFlow`** (line 16). `act` is the flow of the Euler field `E = ∑ w_a ∂/∂w_a` on the space `S`, that has the charts `w a : U a → V`: an action of the group `ℂ`, continuous in both variables, and in each chart the complex derivative of `s ↦ w(act s p)` is `w(act s p)`.

```lean
structure CLHALF.IsFlow {Z ι V : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V] (U : ι → Set Z)
  (w : ι → Z → V) (S : Set Z) (act : ℂ → ↑S → ↑S) : Prop
number of parameters: 10
fields:
  CLHALF.IsFlow.zero : ∀ (p : ↑S), act 0 p = p
  CLHALF.IsFlow.add : ∀ (s t : ℂ) (p : ↑S), act (s + t) p = act s (act t p)
  CLHALF.IsFlow.cont : Continuous fun (z : ℂ × ↑S) ↦ act z.1 z.2
  CLHALF.IsFlow.deriv : ∀ (a : ι) (s : ℂ) (p : ↑S),
      ↑(act s p) ∈ U a → HasDerivAt (fun (s' : ℂ) ↦ w a ↑(act s' p)) (w a ↑(act s p)) s
constructor:
  CLHALF.IsFlow.mk {Z ι V : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V] {U : ι → Set Z}
    {w : ι → Z → V} {S : Set Z} {act : ℂ → ↑S → ↑S} (zero : ∀ (p : ↑S), act 0 p = p)
    (add : ∀ (s t : ℂ) (p : ↑S), act (s + t) p = act s (act t p)) (cont : Continuous fun (z : ℂ × ↑S) ↦ act z.1 z.2)
    (deriv :
      ∀ (a : ι) (s : ℂ) (p : ↑S), ↑(act s p) ∈ U a → HasDerivAt (fun (s' : ℂ) ↦ w a ↑(act s' p)) (w a ↑(act s p)) s) :
    CLHALF.IsFlow U w S act
```

<a id="def-clhalf-up"></a>
**`CLHALF.up`** (line 31). The label `b⁺`: the label `b` moved by `(t, i) ↦ (t + 2, i)`.

```lean
def CLHALF.up : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → VIII10A.Lbl cs → VIII10A.Lbl cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (b : VIII10A.Lbl cs) ↦
  ⟨F16.Rphi χ ↑b, ⋯⟩
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-clhalf-zc"></a>
**`CLHALF.zc`** (line 44). Multiplication by `e^(iθ)` on `V_ℂ`.

```lean
def CLHALF.zc : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → ℝ → CLCHART.VC cs → CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (θ : ℝ) (e : CLCHART.VC cs) ↦
  (CLCHART.toVC cs) ((ROTCM.rotL B θ) ((CLCHART.toVC cs).symm e))
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc).

<a id="def-clhalf-thatw"></a>
**`CLHALF.ThatW`** (line 66). The first half of the shift in the first chart, read at the white positions: `-u_i + ∑_j v₀(i, j) max(0, -u_j)`.

```lean
def CLHALF.ThatW : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (u : B → ℝ) (i : B) ↦
  -u i + ∑ j : B, CLCHART.v0 χ i j * max 0 (-u j)
```

Uses: [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clhalf-that"></a>
**`CLHALF.That`** (line 69). The shift in the chart of the first cluster: `T̂(u)_i = -u_i + ∑_j v₀(i, j) max(0, -u_j)` for `i` white (`false`) and `T̂(u)_j = -u_j + ∑_i v₀(j, i) max(0, T̂(u)_i)` for `j` black (`true`).

```lean
def CLHALF.That : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (u : B → ℝ) (i : B) ↦
  if χ.colour i = false then CLHALF.ThatW χ u i else -u i + ∑ j : B, CLCHART.v0 χ i j * max 0 (CLHALF.ThatW χ u j)
```

Uses: [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHALF.ThatW`](VERIFY-DEFINITIONS-2.md#def-clhalf-thatw).

<a id="def-clhalf-cj"></a>
**`CLHALF.cj`** (line 74). Complex conjugation of `V_ℂ`.

```lean
def CLHALF.cj : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → CLCHART.VC cs → CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (e : CLCHART.VC cs) ↦
  (CLCHART.toVC cs) (((CLCHART.toVC cs).symm e).1, -((CLCHART.toVC cs).symm e).2)
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc).

## File `Library/Steps/Clhreal.lean`

<a id="def-clhreal-pr"></a>
**`CLHREAL.PR`** (line 980). the finite set of the positive roots.

```lean
def CLHREAL.PR : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Finset (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  Finset.filter F16.IsNonneg (F16.aPos cs)
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg).

## File `Library/Steps/Cljump.lean`

<a id="def-cljump-isdual"></a>
**`CLJUMP.IsDual`** (line 31). `R` is the dual basis of the weights of the cluster with the list `a`: `2 (R_i, x_{a j})` is 1 for `i = j` and 0 for `i ≠ j`.

```lean
def CLJUMP.IsDual : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a R : B → B →₀ ℝ) ↦
  ∀ (i j : B), 2 * ((F16.CoxeterMatrix.geometricForm M) (R i)) (F16.xv χ (a j)) = if i = j then 1 else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

## File `Library/Steps/Clnum.lean`

<a id="def-clnum-halfnum"></a>
**`CLNUM.HalfNum`** (line 18). the half turn of `p_k` through `D_j^±` is `p_k ± i d_jk p_j`.

```lean
def CLNUM.HalfNum : {B W : Type} →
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

<a id="def-clnum-num"></a>
**`CLNUM.Num`** (line 22). the half turn of `P_k` through `D_j^±` is `P_k ± 2i cos(π / m_jk) P_j`.

```lean
def CLNUM.Num : {B : Type} → {M : CoxeterMatrix B} → (B → B → ℝ) → Prop :=
fun {B : Type} {M : CoxeterMatrix B} (d : B → B → ℝ) ↦
  ∃ (s : B → ℝ), (∀ (j : B), 0 < s j) ∧ ∀ (j k : B), j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / ↑(M.M j k)) * s j
```

## File `Library/Steps/Clockcoef.lean`

<a id="def-clockcoef-clockpol"></a>
**`CLOCKCOEF.clockPol`** (line 18). The polynomial `det([E_ab]_m G_ab) / det(G_ab)` in the variable `m`.

```lean
def CLOCKCOEF.clockPol : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Polynomial ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  Polynomial.C G.det⁻¹ *
    (Matrix.of fun (i j : B) ↦ Polynomial.Chebyshev.S ℝ (FANCHAR.Eab χ a a' i j - 1) * Polynomial.C (G i j)).det
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

## File `Library/Steps/Clorth.lean`

<a id="def-clorth-pp"></a>
**`CLORTH.PP`** (line 26). The real map `P = (p_1, …, p_n)` on the closed chamber.

```lean
def CLORTH.PP : {B : Type} → (B → (B → ℂ) → ℂ) → (B → ℝ) → B → ℝ :=
fun {B : Type} (p : B → (B → ℂ) → ℂ) (x : B → ℝ) (j : B) ↦ (p j (OBEDGE.re2c x)).re
```

Uses: [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c).

<a id="def-clorth-kc"></a>
**`CLORTH.kc`** (line 29). The factor of the node `j`: `1` for a black node (`true`) and `i` for a white node (`false`).

```lean
def CLORTH.kc : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (j : B) ↦
  if χ.colour j = true then 1 else Complex.I
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clorth-qq"></a>
**`CLORTH.QQ`** (line 32). The complex coordinates `Q_j = κ_j s_j p_j` on the tube `C + iV`, for positive scalings `s_j`.

```lean
def CLORTH.QQ : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → (B → (B → ℂ) → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (s : B → ℝ)
    (p : B → (B → ℂ) → ℂ) (z : B → ℂ) (j : B) ↦
  CLORTH.kc χ j * (↑(s j) * p j z)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLORTH.kc`](VERIFY-DEFINITIONS-2.md#def-clorth-kc).

<a id="def-clorth-ray"></a>
**`CLORTH.ray`** (line 35). The point with the arguments `t` (black) and `t + π/2` (white) and with the absolute values `r`: `w_j = e^(it) κ_j r_j`.

```lean
def CLORTH.ray : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ → (B → ℝ) → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℝ) (r : B → ℝ)
    (j : B) ↦
  Complex.exp (↑t * Complex.I) * (CLORTH.kc χ j * ↑(r j))
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLORTH.kc`](VERIFY-DEFINITIONS-2.md#def-clorth-kc).

<a id="def-clorth-rays"></a>
**`CLORTH.Rays`** (line 38). The set of the points `w` with `arg w_j = t` for black `j` and `arg w_j = t + π/2` for white `j`, `t ∈ I`.

```lean
def CLORTH.Rays : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set ℝ → Set (B → ℂ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (I : Set ℝ) ↦
  {w : B → ℂ | ∃ t ∈ I, ∃ (r : B → ℝ), (∀ (j : B), 0 < r j) ∧ w = CLORTH.ray χ t r}
```

Uses: [`CLORTH.ray`](VERIFY-DEFINITIONS-2.md#def-clorth-ray), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Clslice2.lean`

<a id="def-clslice-nd"></a>
**`CLSLICE.nd`** (line 19). the node of the colour `c` of a system with two nodes: `b` (black) for `true`, `w` (white) for `false`.

```lean
def CLSLICE.nd : {B' : Type} → B' → B' → Bool → B' :=
fun {B' : Type} (w b : B') (c : Bool) ↦ if c = true then b else w
```

<a id="def-clslice-ispv"></a>
**`CLSLICE.IsPv`** (line 22). a positive eigenvector of the diagram matrix with the eigenvalue `cos(π/h)`, with the sum of squares `1` on each colour.

```lean
structure CLSLICE.IsPv {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (ρ : B → ℝ) : Prop
number of parameters: 9
fields:
  CLSLICE.IsPv.pos : ∀ (j : B), 0 < ρ j
  CLSLICE.IsPv.eig : ∀ (j : B),
      ∑ i : B, (if i = j then 0 else Real.cos (Real.pi / ↑(M.M j i))) * ρ i = Real.cos (Real.pi / ↑χ.order) * ρ j
  CLSLICE.IsPv.norm : ∀ (c : Bool), (∑ j : B, if χ.colour j = c then ρ j ^ 2 else 0) = 1
constructor:
  CLSLICE.IsPv.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {ρ : B → ℝ} (pos : ∀ (j : B), 0 < ρ j)
    (eig :
      ∀ (j : B),
        ∑ i : B, (if i = j then 0 else Real.cos (Real.pi / ↑(M.M j i))) * ρ i = Real.cos (Real.pi / ↑χ.order) * ρ j)
    (norm : ∀ (c : Bool), (∑ j : B, if χ.colour j = c then ρ j ^ 2 else 0) = 1) : CLSLICE.IsPv χ ρ
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-clslice-lr"></a>
**`CLSLICE.Lr`** (line 30). the embedding of the real plane: `v ↦ ∑_j ρ_j v_(colour of j) α_j`.

```lean
def CLSLICE.Lr : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → {B' : Type} → F16.Bicolouring cs → (B → ℝ) → B' → B' → (B' →₀ ℝ) →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {B' : Type}
    (χ : F16.Bicolouring cs) (ρ : B → ℝ) (w b : B') ↦
  { toFun := fun (v : B' →₀ ℝ) ↦ Finsupp.equivFunOnFinite.symm fun (j : B) ↦ ρ j * v (CLSLICE.nd w b (χ.colour j)),
    map_add' := ⋯, map_smul' := ⋯ }
```

Uses: [`CLSLICE.nd`](VERIFY-DEFINITIONS-2.md#def-clslice-nd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clslice-lc"></a>
**`CLSLICE.Lc`** (line 36). the embedding of the complex plane: `z ↦ (ρ_j z_(colour of j))_j`.

```lean
def CLSLICE.Lc : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] →
      {cs : CoxeterSystem M W} → {B' : Type} → F16.Bicolouring cs → (B → ℝ) → B' → B' → (B' → ℂ) →L[ℂ] B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {B' : Type} (χ : F16.Bicolouring cs)
    (ρ : B → ℝ) (w b : B') ↦
  ContinuousLinearMap.pi fun (j : B) ↦ ↑(ρ j) • ContinuousLinearMap.proj (CLSLICE.nd w b (χ.colour j))
```

Uses: [`CLSLICE.nd`](VERIFY-DEFINITIONS-2.md#def-clslice-nd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clslice-conx"></a>
**`CLSLICE.Conx`** (line 46). the connection of the system `Sol(W)` at the point `z`: `Ω_z(ξ) η = ∑_u ((u, ξ) (u, η) / (u, z)) u`, over the positive roots `u` (of length 1).

```lean
def CLSLICE.Conx : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → (B → ℂ) → (B → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (z ξ η : B → ℂ) ↦
  ∑ u : VIII10A.Lbl cs,
    if F16.IsNonneg ↑u then ((CLFOLDOPP.pr M ↑u) ξ * (CLFOLDOPP.pr M ↑u) η / (CLFOLDOPP.pr M ↑u) z) • CLFOLDOPP.cv ↑u
    else 0
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv).

<a id="def-clslice-isrlift"></a>
**`CLSLICE.IsRLift`** (line 49). P → ℂ^n` on `S`, with values in the regular points `V_ℂ^reg`.`.

```lean
def CLSLICE.IsRLift.{u_1} : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs →
                {P : Type u_1} →
                  [TopologicalSpace P] →
                    (P → B → ℂ) → Set P → (P → ↑(CLCHART.Reg cs)) → (P → (B → ℂ) →L[ℂ] B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {P : Type u_1} [TopologicalSpace P] (Q : P → B → ℂ) (S : Set P) (x : P → ↑(CLCHART.Reg cs))
    (N : P → (B → ℂ) →L[ℂ] B → ℂ) ↦
  ∀ p ∈ S,
    ContinuousWithinAt x S p ∧
      ∃ (g : (B → ℂ) → B → ℂ),
        CLMAXI.IsFrame cs χ g (x p) ∧
          ∀ᶠ (p' : P) in nhdsWithin p S,
            g (CLFOLDOPP.vc cs ↑(x p')) = Q p' ∧ fderiv ℂ g (CLFOLDOPP.vc cs ↑(x p')) = N p'
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc).

<a id="def-clslice-qb"></a>
**`CLSLICE.Qb`** (line 53). `Q_v(λ) = (v_j` for black `j`, `λ v_j` for white `j)`.

```lean
def CLSLICE.Qb : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) × ℂ → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (p : (B → ℝ) × ℂ)
    (j : B) ↦
  if χ.colour j = true then ↑(p.1 j) else p.2 * ↑(p.1 j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-clslice-tq"></a>
**`CLSLICE.TQ`** (line 56). 

```lean
def CLSLICE.TQ : Set ℂ :=
{l : ℂ | 0 < l.re ∨ 0 < l.im}
```

<a id="def-clslice-atch"></a>
**`CLSLICE.AtCh`** (line 58). 

```lean
def CLSLICE.AtCh : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℝ) → ℝ → ↑(CLCHART.Reg cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (σ : ℝ) (e : ↑(CLCHART.Reg cs)) ↦
  ∃ y ∈ OBEDGE.oCh M,
    CLFOLDOPP.vc cs ↑e = OBEDGE.re2c y ∧ ∀ (j : B), CLORTH.PP p y j = if χ.colour j = true then v j else σ * v j
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`CLORTH.PP`](VERIFY-DEFINITIONS-2.md#def-clorth-pp).

<a id="def-clslice-slice"></a>
**`CLSLICE.Slice`** (line 61). 

```lean
def CLSLICE.Slice : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) ↦
  ∃ (v : B → ℝ) (x : ℂ → ↑(CLCHART.Reg cs)) (N : ℂ → (B → ℂ) →L[ℂ] B → ℂ),
    (∀ (j : B), 0 < v j) ∧
      CLSLICE.IsRLift cs χ (fun (l : ℂ) ↦ CLSLICE.Qb χ (v, l)) CLSLICE.TQ x N ∧
        CLSLICE.AtCh cs χ p v 1 (x Complex.I) ∧
          N Complex.I = fderiv ℂ (CLORTH.QQ χ (fun (x : B) ↦ 1) p) (CLFOLDOPP.vc cs ↑(x Complex.I))
```

Uses: [`CLSLICE.TQ`](VERIFY-DEFINITIONS-2.md#def-clslice-tq), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLSLICE.IsRLift`](VERIFY-DEFINITIONS-2.md#def-clslice-isrlift), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLSLICE.Qb`](VERIFY-DEFINITIONS-2.md#def-clslice-qb), [`CLORTH.QQ`](VERIFY-DEFINITIONS-2.md#def-clorth-qq), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLSLICE.AtCh`](VERIFY-DEFINITIONS-2.md#def-clslice-atch).

## File `Library/Steps/Clstab.lean`

<a id="def-clstab-isrefl"></a>
**`CLSTAB.IsRefl`** (line 30). `t` acts as the reflection in the root `ρ` (norm 1).

```lean
def CLSTAB.IsRefl : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B →₀ ℝ) → Prop :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (t : W) (ρ : B →₀ ℝ) ↦
  ∀ (v : B →₀ ℝ),
    ((F16.CoxeterSystem.geometricRepresentation cs) t) v = v - (2 * ((F16.CoxeterMatrix.geometricForm M) ρ) v) • ρ
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-clstab-trop"></a>
**`CLSTAB.Trop`** (line 395). a nonnegative combination of the labels of one cluster.

```lean
def CLSTAB.Trop : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B →₀ ℝ) →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (φ : (B →₀ ℝ) →₀ ℝ) ↦
  (∀ (y : B →₀ ℝ), 0 ≤ φ y) ∧ ∃ (b : B → B →₀ ℝ), FANCHAR.Lists χ b ∧ ∀ (y : B →₀ ℝ), φ y ≠ 0 → ∃ (j : B), b j = y
```

Uses: [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Conj86.lean`

<a id="def-rt-rpr"></a>
**`RT.rpr`** (line 712). `y_(m-1) ... y_1 y_0`.

```lean
def RT.rpr : {G : Type} → [Group G] → {m : ℕ} → (Fin m → G) → G :=
fun {G : Type} [Group G] {m : ℕ} (y : Fin m → G) ↦ (List.ofFn y).reverse.prod
```

<a id="def-rt-cox"></a>
**`RT.cox`** (line 1367). the bipartite Coxeter element.

```lean
@[reducible] def RT.cox : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  χ.prod true * χ.prod false
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-rt-par"></a>
**`RT.Par`** (line 2225). the pointwise stabiliser of the fixed space of `x`.

```lean
def RT.Par : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Subgroup W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : W) ↦
  {
    carrier :=
      {u : W |
        ∀ (v : B →₀ ℝ),
          ((F16.CoxeterSystem.geometricRepresentation cs) x) v = v →
            ((F16.CoxeterSystem.geometricRepresentation cs) u) v = v},
    mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-rt-kx"></a>
**`RT.Kx`** (line 2255). the Kreweras part of a sequence: `c = y_{M-1} ... y_0 x`.

```lean
def RT.Kx : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → {m : ℕ} → (Fin m → W) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ}
    (y : Fin m → W) ↦
  (RT.rpr y)⁻¹ * RT.cox χ
```

Uses: [`RT.cox`](VERIFY-DEFINITIONS-2.md#def-rt-cox), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`RT.rpr`](VERIFY-DEFINITIONS-2.md#def-rt-rpr).

<a id="def-rt-ispark"></a>
**`RT.IsPark`** (line 2258). Noncrossing parking functions of Fuss parameter `m`: a factorisation `c = y_{m-1} ... y_0 x` with additive reflection lengths, and a left coset `C = u W_x` of the parabolic subgroup `W_x` that fixes `Fix(x)` pointwise.

```lean
def RT.IsPark : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → {m : ℕ} → (Fin m → W) × Set W → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) {m : ℕ}
    (p : (Fin m → W) × Set W) ↦
  ∑ i : Fin m, F48.reflLength cs (p.1 i) + F48.reflLength cs (RT.Kx χ p.1) = F48.reflLength cs (RT.cox χ) ∧
    ∃ (u : W), p.2 = {v : W | u⁻¹ * v ∈ RT.Par cs (RT.Kx χ p.1)}
```

Uses: [`RT.Par`](VERIFY-DEFINITIONS-2.md#def-rt-par), [`RT.Kx`](VERIFY-DEFINITIONS-2.md#def-rt-kx), [`RT.cox`](VERIFY-DEFINITIONS-2.md#def-rt-cox), [`F48.reflLength`](VERIFY-DEFINITIONS-2.md#def-f48-refllength), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rt-prot"></a>
**`RT.prot`** (line 2264). the rotation `(y_0, ..., y_{m-1}; C) ↦ (y_1, ..., y_{m-1}, c y_0 c⁻¹; C y_0⁻¹)`.

```lean
def RT.prot : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → {m : ℕ} → [NeZero m] → (Fin m → W) × Set W → (Fin m → W) × Set W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ}
    [NeZero m] (p : (Fin m → W) × Set W) ↦
  (fun (i : Fin m) ↦ if h : ↑i + 1 < m then p.1 ⟨↑i + 1, h⟩ else RT.cox χ * p.1 0 * (RT.cox χ)⁻¹,
    {v : W | v * p.1 0 ∈ p.2})
```

Uses: [`RT.cox`](VERIFY-DEFINITIONS-2.md#def-rt-cox), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rt-wact"></a>
**`RT.wact`** (line 2268). the action of `w` on the coset.

```lean
def RT.wact : {W : Type} → [Group W] → {m : ℕ} → W → (Fin m → W) × Set W → (Fin m → W) × Set W :=
fun {W : Type} [Group W] {m : ℕ} (w : W) (p : (Fin m → W) × Set W) ↦ (p.1, {v : W | w⁻¹ * v ∈ p.2})
```

<a id="def-rt-eigd"></a>
**`RT.eigD`** (line 4157). `dim_C ker(w - μ)` on the complexified geometric representation.

```lean
def RT.eigD : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℂ → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (μ : ℂ) ↦
  Module.finrank ℂ
    ↥(Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) w)) μ)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/Steps/E1.lean`

<a id="def-e1-lamp"></a>
**`E1.lamP`** (line 19). The vector of `x` for the ordered pair `(J, J')` in which `J` is the colour class `e` of `χ` and `J'` the other class: `λ_x = Σ_{j ∈ J} x_j ω_j - Σ_{i ∈ J'} x_i ω_i`, where `ω_i = TWM.fundW M i`.

```lean
def E1.lamP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Bool → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (e : Bool) (x : B →₀ ℝ) ↦
  ∑ i : B, (if χ.colour i = e then x i else -x i) • TWM.fundW M i
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

## File `Library/Steps/Edge.lean`

<a id="def-obedge-cch"></a>
**`OBEDGE.cCh`** (line 29). The closed chamber: `(α_j, x) ≥ 0` for each simple root `α_j`.

```lean
def OBEDGE.cCh : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B → ℝ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦ {x : B → ℝ | ∀ (j : B), 0 ≤ (OBEDGE.prR M (F16.simpleRoot j)) x}
```

Uses: [`OBEDGE.prR`](VERIFY-DEFINITIONS.md#def-obedge-prr), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-obedge-isrsol"></a>
**`OBEDGE.IsRSol`** (line 35). `p` is continuous on the closed chamber, and on the open chamber it is two times differentiable, `d_ξ d_η p = ∑_u ((u, ξ) (u, η) / (u, x)) d_u p` (sum over the positive roots `u`, of length 1) and `d_x p = ((h + 2) / 2) p`.

```lean
structure OBEDGE.IsRSol {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (p : (B → ℝ) → ℝ) : Prop
number of parameters: 9
fields:
  OBEDGE.IsRSol.cont : ContinuousOn p (OBEDGE.cCh M)
  OBEDGE.IsRSol.diff : ∀ x ∈ OBEDGE.oCh M, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (fderiv ℝ p) x
  OBEDGE.IsRSol.sys : ∀ x ∈ OBEDGE.oCh M,
      ∀ (ξ η : B → ℝ),
        (fderiv ℝ (fun (w : B → ℝ) ↦ (fderiv ℝ p w) η) x) ξ =
          ∑ u : VIII10A.Lbl cs,
            if F16.IsNonneg ↑u then (OBEDGE.prR M ↑u) ξ * (OBEDGE.prR M ↑u) η / (OBEDGE.prR M ↑u) x * (fderiv ℝ p x) ⇑↑u
            else 0
  OBEDGE.IsRSol.euler : ∀ x ∈ OBEDGE.oCh M, (fderiv ℝ p x) x = (↑χ.order + 2) / 2 * p x
constructor:
  OBEDGE.IsRSol.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {p : (B → ℝ) → ℝ} (cont : ContinuousOn p (OBEDGE.cCh M))
    (diff : ∀ x ∈ OBEDGE.oCh M, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (fderiv ℝ p) x)
    (sys :
      ∀ x ∈ OBEDGE.oCh M,
        ∀ (ξ η : B → ℝ),
          (fderiv ℝ (fun (w : B → ℝ) ↦ (fderiv ℝ p w) η) x) ξ =
            ∑ u : VIII10A.Lbl cs,
              if F16.IsNonneg ↑u then
                (OBEDGE.prR M ↑u) ξ * (OBEDGE.prR M ↑u) η / (OBEDGE.prR M ↑u) x * (fderiv ℝ p x) ⇑↑u
              else 0)
    (euler : ∀ x ∈ OBEDGE.oCh M, (fderiv ℝ p x) x = (↑χ.order + 2) / 2 * p x) : OBEDGE.IsRSol cs χ p
```

Uses: [`OBEDGE.cCh`](VERIFY-DEFINITIONS-2.md#def-obedge-cch), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`OBEDGE.prR`](VERIFY-DEFINITIONS.md#def-obedge-prr), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-obedge-solex"></a>
**`OBEDGE.SolEx`** (line 44). each complex linear form is the derivative at `x₀` of a solution on the tube.

```lean
def OBEDGE.SolEx : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∃ x₀ ∈ OBEDGE.oCh M,
    ∀ (l : (B → ℂ) →L[ℂ] ℂ),
      ∃ (f : (B → ℂ) → ℂ),
        (∀ (z : B → ℂ), (∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) z).re) → CLFOLDOPP.IsSol cs χ f z) ∧
          fderiv ℂ f (OBEDGE.re2c x₀) = l
```

Uses: [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-obedge-pl"></a>
**`OBEDGE.PL`** (line 1169). the positive roots, as labels.

```lean
@[reducible] def OBEDGE.PL : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  { u : VIII10A.Lbl cs // F16.IsNonneg ↑u }
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg).

<a id="def-obedge-instfintypepl"></a>
**`OBEDGE.instFintypePL`** (line 1172). 

```lean
@[instance_reducible] def OBEDGE.instFintypePL : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] → [inst_2 : Finite W] → (cs : CoxeterSystem M W) → Fintype (OBEDGE.PL cs) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  Fintype.ofFinite (OBEDGE.PL cs)
```

Uses: [`OBEDGE.PL`](VERIFY-DEFINITIONS-2.md#def-obedge-pl).

<a id="def-obedge-ev"></a>
**`OBEDGE.EV`** (line 1307). the Euclidean space of dimension `|B|`.

```lean
@[reducible] def OBEDGE.EV : (B : Type) → [Fintype B] → Type :=
fun (B : Type) [Fintype B] ↦ EuclideanSpace ℝ (Fin (Fintype.card B))
```

## File `Library/Steps/Exa3.lean`

<a id="def-exa3-isa3"></a>
**`EXA3.IsA3`** (line 21). the setting of the example: `W = 𝔖₄`, `s_i` the transposition of the letters `i` and `i + 1`, `I_0 = {2}` and `I_1 = {1, 3}`.

```lean
def EXA3.IsA3 : (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) → F16.Bicolouring cs → Prop :=
fun (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs) ↦
  (∀ (i : Fin 3), cs.simple i = Equiv.swap i.castSucc i.succ) ∧ ∀ (i : Fin 3), χ.colour i = decide (i ≠ 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-exa3-crd"></a>
**`EXA3.crd`** (line 26). the coordinates in `ℝ⁴`: `α_i = e_i - e_(i+1)`.

```lean
def EXA3.crd : (Fin 3 →₀ ℝ) → Fin 4 → ℝ :=
fun (v : Fin 3 →₀ ℝ) (z : Fin 4) ↦ ∑ i : Fin 3, v i * ((if z = i.castSucc then 1 else 0) - if z = i.succ then 1 else 0)
```

<a id="def-exa3-ea"></a>
**`EXA3.eA`** (line 29). `e_A ∈ V` in the basis of the simple roots;.

```lean
def EXA3.eA : Finset (Fin 4) → Fin 3 →₀ ℝ :=
fun (A : Finset (Fin 4)) ↦
  Finsupp.equivFunOnFinite.symm fun (i : Fin 3) ↦
    ∑ z : Fin 4, if z ≤ i.castSucc then (if z ∈ A then 1 else 0) - ↑A.card / 4 else 0
```

<a id="def-exa3-iscl"></a>
**`EXA3.IsCl`** (line 33). the vertex `v` of `CPF(W)` is the class `[x; e_A]`, `x = (t, i)`: `ρ_1(v) = exp(πi t/6) e_A` (pair of the real and the imaginary part).

```lean
def EXA3.IsCl : {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} →
  F16.Bicolouring cs → FUSS.FussVtx (Fin 3) → ℤ × Fin 3 → Finset (Fin 4) → Prop :=
fun {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : F16.Bicolouring cs) (v : FUSS.FussVtx (Fin 3))
    (x : ℤ × Fin 3) (A : Finset (Fin 4)) ↦
  v ∈ F16.verts (P1OF.cpfL cs χ 1) ∧ FUSSRAY.ray χ 1 false v = (ROTCM.rotL (Fin 3) (Real.pi * ↑x.1 / 6)) (EXA3.eA A, 0)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`EXA3.eA`](VERIFY-DEFINITIONS-2.md#def-exa3-ea), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-exa3-sd"></a>
**`EXA3.sd`** (line 62). the `n` consecutive corners `k, k + 1, …, k + n - 1`.

```lean
def EXA3.sd : ZMod 6 → ℕ → Finset (ZMod 6) :=
fun (k : ZMod 6) (n : ℕ) ↦ Finset.image (fun (j : ℕ) ↦ k + ↑j) (Finset.range n)
```

<a id="def-exa3-dga"></a>
**`EXA3.dgA`** (line 65). the diagonal of a place `(t, i)` (`i` the node of the print, `x.2 + 1` here), given by its two sides: the ends are `(t - i)/2` and `(t + i)/2 + 1`; one side has the `i + 2` corners from `(t - i)/2` to `(t + i)/2 + 1`, the other side has the `6 - i` corners from `(t + i)/2 + 1` to `(t - i)/2`.

```lean
def EXA3.dgA : ℤ × Fin 3 → ZMod 6 :=
fun (x : ℤ × Fin 3) ↦ ↑((x.1 - (↑↑x.2 + 1)) / 2)
```

<a id="def-exa3-dgb"></a>
**`EXA3.dgB`** (line 68). 

```lean
def EXA3.dgB : ℤ × Fin 3 → ZMod 6 :=
fun (x : ℤ × Fin 3) ↦ ↑((x.1 + (↑↑x.2 + 1)) / 2 + 1)
```

<a id="def-exa3-dg"></a>
**`EXA3.dg`** (line 69). 

```lean
def EXA3.dg : ℤ × Fin 3 → Finset (Finset (ZMod 6)) :=
fun (x : ℤ × Fin 3) ↦ {EXA3.sd (EXA3.dgA x) (↑x.2 + 3), EXA3.sd (EXA3.dgB x) (5 - ↑x.2)}
```

Uses: [`EXA3.dgA`](VERIFY-DEFINITIONS-2.md#def-exa3-dga), [`EXA3.sd`](VERIFY-DEFINITIONS-2.md#def-exa3-sd), [`EXA3.dgB`](VERIFY-DEFINITIONS-2.md#def-exa3-dgb).

<a id="def-exa3-ldg"></a>
**`EXA3.ldg`** (line 71). the labelled diagonal of `[(t, i); e_A]`: the side with `i + 2` corners gets the labels in `A`, the other side gets the labels in `A^c`.

```lean
def EXA3.ldg : ℤ × Fin 3 → Finset (Fin 4) → Finset (Finset (ZMod 6) × Finset (Fin 4)) :=
fun (x : ℤ × Fin 3) (A : Finset (Fin 4)) ↦ {(EXA3.sd (EXA3.dgA x) (↑x.2 + 3), A), (EXA3.sd (EXA3.dgB x) (5 - ↑x.2), Aᶜ)}
```

Uses: [`EXA3.dgA`](VERIFY-DEFINITIONS-2.md#def-exa3-dga), [`EXA3.sd`](VERIFY-DEFINITIONS-2.md#def-exa3-sd), [`EXA3.dgB`](VERIFY-DEFINITIONS-2.md#def-exa3-dgb).

<a id="def-exa3-dgs"></a>
**`EXA3.Dgs`** (line 74). all diagonals: the pairs of the two sides, with `i + 2` and `6 - i` corners, `i = 1, 2, 3`.

```lean
def EXA3.Dgs : Finset (Finset (Finset (ZMod 6))) :=
Finset.image (fun (p : ZMod 6 × Fin 3) ↦ {EXA3.sd p.1 (↑p.2 + 3), EXA3.sd (p.1 + ↑↑p.2 + 2) (5 - ↑p.2)}) Finset.univ
```

Uses: [`EXA3.sd`](VERIFY-DEFINITIONS-2.md#def-exa3-sd).

<a id="def-exa3-nc"></a>
**`EXA3.NC`** (line 77). two diagonals do not cross: a side of the one is contained in a side of the other.

```lean
def EXA3.NC : Finset (Finset (ZMod 6)) → Finset (Finset (ZMod 6)) → Prop :=
fun (d d' : Finset (Finset (ZMod 6))) ↦ ∃ P ∈ d, ∃ P' ∈ d', P ⊆ P'
```

<a id="def-exa3-poly"></a>
**`EXA3.Poly`** (line 80). `X` is the set of the corners of a polygon of the dissection `𝒟`: a maximal set of corners that no diagonal of `𝒟` separates.

```lean
def EXA3.Poly : Finset (Finset (Finset (ZMod 6))) → Finset (ZMod 6) → Prop :=
fun (𝒟 : Finset (Finset (Finset (ZMod 6)))) (X : Finset (ZMod 6)) ↦
  (∀ d ∈ 𝒟, ∃ P ∈ d, X ⊆ P) ∧ ∀ (Y : Finset (ZMod 6)), X ⊆ Y → (∀ d ∈ 𝒟, ∃ P ∈ d, Y ⊆ P) → Y = X
```

<a id="def-exa3-ldis"></a>
**`EXA3.LDis`** (line 84). a set `𝒟` of diagonals that do not cross, and a map `f` from the labels to the polygons of `𝒟` such that each polygon with `k + 2` corners gets `k` labels.

```lean
def EXA3.LDis : Finset (Finset (Finset (ZMod 6))) → (Fin 4 → Finset (ZMod 6)) → Prop :=
fun (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)) ↦
  𝒟 ⊆ EXA3.Dgs ∧
    (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, EXA3.NC d d') ∧
      (∀ (c : Fin 4), EXA3.Poly 𝒟 (f c)) ∧
        ∀ (X : Finset (ZMod 6)), EXA3.Poly 𝒟 X → X.card = {c : Fin 4 | f c = X}.card + 2
```

Uses: [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3.Poly`](VERIFY-DEFINITIONS-2.md#def-exa3-poly).

<a id="def-exa3-ldd"></a>
**`EXA3.ldd`** (line 88). the labelled diagonals of a labelled dissection: each side of a diagonal gets the labels of all polygons on this side.

```lean
def EXA3.ldd : Finset (Finset (Finset (ZMod 6))) →
  (Fin 4 → Finset (ZMod 6)) → Finset (Finset (Finset (ZMod 6) × Finset (Fin 4))) :=
fun (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)) ↦
  Finset.image
    (fun (d : Finset (Finset (ZMod 6))) ↦ Finset.image (fun (P : Finset (ZMod 6)) ↦ (P, {c : Fin 4 | f c ⊆ P})) d) 𝒟
```

<a id="def-exa3-mv"></a>
**`EXA3.mv`** (line 92). a map `σ` of the corners and a permutation `w` of the labels act on the labelled diagonals.

```lean
def EXA3.mv : (ZMod 6 → ZMod 6) →
  Equiv.Perm (Fin 4) → Finset (Finset (ZMod 6) × Finset (Fin 4)) → Finset (Finset (ZMod 6) × Finset (Fin 4)) :=
fun (σ : ZMod 6 → ZMod 6) (w : Equiv.Perm (Fin 4)) (D : Finset (Finset (ZMod 6) × Finset (Fin 4))) ↦
  Finset.image (fun (p : Finset (ZMod 6) × Finset (Fin 4)) ↦ (Finset.image σ p.1, Finset.image (⇑w) p.2)) D
```

<a id="def-exa3-rots"></a>
**`EXA3.rots`** (line 125). the rotations of a set of diagonals.

```lean
def EXA3.rots : Finset (Finset (Finset (ZMod 6))) → Finset (Finset (Finset (Finset (ZMod 6)))) :=
fun (𝒟 : Finset (Finset (Finset (ZMod 6)))) ↦
  Finset.image
    (fun (r : ZMod 6) ↦
      Finset.image
        (fun (d : Finset (Finset (ZMod 6))) ↦
          Finset.image (fun (P : Finset (ZMod 6)) ↦ Finset.image (fun (k : ZMod 6) ↦ k + r) P) d)
        𝒟)
    Finset.univ
```

<a id="def-exa3-n1"></a>
**`EXA3.n1`** (line 159). `ℓ_1`: the number of the labels that `w` fixes.

```lean
def EXA3.n1 : Equiv.Perm (Fin 4) → ℕ :=
fun (w : Equiv.Perm (Fin 4)) ↦ {z : Fin 4 | w z = z}.card
```

<a id="def-exa3-n2"></a>
**`EXA3.n2`** (line 161). `ℓ_2`: the number of the labels in the 2-cycles of `w`.

```lean
def EXA3.n2 : Equiv.Perm (Fin 4) → ℕ :=
fun (w : Equiv.Perm (Fin 4)) ↦ {z : Fin 4 | w z ≠ z ∧ w (w z) = z}.card
```

<a id="def-exa3-np2"></a>
**`EXA3.np2`** (line 163). `p`: the number of the sets `A` of two labels with `wA = A`.

```lean
def EXA3.np2 : Equiv.Perm (Fin 4) → ℕ :=
fun (w : Equiv.Perm (Fin 4)) ↦ {A : Finset (Fin 4) | A.card = 2 ∧ Finset.image (⇑w) A = A}.card
```

<a id="def-exa3-nq2"></a>
**`EXA3.nq2`** (line 165). `q`: the number of the sets `A` of two labels with `wA = A^c`.

```lean
def EXA3.nq2 : Equiv.Perm (Fin 4) → ℕ :=
fun (w : Equiv.Perm (Fin 4)) ↦ {A : Finset (Fin 4) | A.card = 2 ∧ Finset.image (⇑w) A = Aᶜ}.card
```

<a id="def-exa3-tb"></a>
**`EXA3.tb`** (line 168). an entry of the tables: the value for the class of `1`, `(12)`, `(12)(34)`, `(123)`, `(1234)`; the class is read off from `(ℓ_1, ℓ_2)`.

```lean
def EXA3.tb : {α : Type} → α → α → α → α → α → Equiv.Perm (Fin 4) → α :=
fun {α : Type} (a b c d e : α) (w : Equiv.Perm (Fin 4)) ↦
  if EXA3.n1 w = 4 then a else if EXA3.n1 w = 2 then b else if EXA3.n2 w = 4 then c else if EXA3.n1 w = 1 then d else e
```

Uses: [`EXA3.n2`](VERIFY-DEFINITIONS-2.md#def-exa3-n2), [`EXA3.n1`](VERIFY-DEFINITIONS-2.md#def-exa3-n1).

<a id="def-exa3-hasf"></a>
**`EXA3.HasF`** (line 172). the face numbers: `K` has `a` vertices, `b` edges, `c` triangles, the empty face, and no other faces.

```lean
def EXA3.HasF : {V : Type} → Finset (Finset V) → ℕ × ℕ × ℕ → Prop :=
fun {V : Type} (K : Finset (Finset V)) (F : ℕ × ℕ × ℕ) ↦
  ∅ ∈ K ∧
    {A ∈ K | A.card = 1}.card = F.1 ∧
      {A ∈ K | A.card = 2}.card = F.2.1 ∧ {A ∈ K | A.card = 3}.card = F.2.2 ∧ ∀ A ∈ K, A.card ≤ 3
```

<a id="def-exa3-ks"></a>
**`EXA3.KS`** (line 176). `K_ν`, the orbit complex of `S_ν ∘ w`; `b = false` for `ν = 1`, `b = true` for `ν = 2`.

```lean
def EXA3.KS : {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} →
  F16.Bicolouring cs → Bool → Equiv.Perm (Fin 4) → Finset (Finset (F16.AtomOf (FUSS.FussVtx (Fin 3)))) :=
fun {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : F16.Bicolouring cs) (b : Bool)
    (w : Equiv.Perm (Fin 4)) ↦
  ROTCM.orbitS (P1OF.cpfL cs χ 1) {fun (v : FUSS.FussVtx (Fin 3)) ↦ FUSSRED.S12 χ 1 b (R3EVEN.fuAct cs w v)}
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSRED.S12`](VERIFY-DEFINITIONS.md#def-fussred-s12), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits).

<a id="def-exa3-kr"></a>
**`EXA3.KR`** (line 180). the orbit complex of `R^j ∘ w`, `j ∈ ℤ`, `R` the rotation of the print.

```lean
def EXA3.KR : {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} →
  F16.Bicolouring cs → ℤ → Equiv.Perm (Fin 4) → Finset (Finset (F16.AtomOf (FUSS.FussVtx (Fin 3)))) :=
fun {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : F16.Bicolouring cs) (j : ℤ)
    (w : Equiv.Perm (Fin 4)) ↦
  ROTCM.orbitS (P1OF.cpfL cs χ 1) {FUSSLEM.thP χ 1 (j, w)}
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSLEM.thP`](VERIFY-DEFINITIONS-2.md#def-fusslem-thp), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits).

<a id="def-exa3-de"></a>
**`EXA3.dE`** (line 202). the diagonal of the hexagon with the ends `a` and `b`, given by its two sides.

```lean
def EXA3.dE : ZMod 6 → ZMod 6 → Finset (Finset (ZMod 6)) :=
fun (a b : ZMod 6) ↦ {EXA3.sd a ((b - a).val + 1), EXA3.sd b ((a - b).val + 1)}
```

Uses: [`EXA3.sd`](VERIFY-DEFINITIONS-2.md#def-exa3-sd).

<a id="def-exa3-o5"></a>
**`EXA3.O5`** (line 205). the five orbits of diagonals of `K_2`, in the cyclic order of the print: `{1,5}`; `{2,4}`; `{0,2} {0,4}`; `{0,3}`; `{1,3} {3,5}`.

```lean
def EXA3.O5 : Fin 5 → Finset (Finset (Finset (ZMod 6))) :=
![{EXA3.dE 1 5}, {EXA3.dE 2 4}, {EXA3.dE 0 2, EXA3.dE 0 4}, {EXA3.dE 0 3}, {EXA3.dE 1 3, EXA3.dE 3 5}]
```

Uses: [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de).

<a id="def-exa3-dgf"></a>
**`EXA3.dgF`** (line 208). the diagonals (without labels) of all vertices of `CPF(W)` in the members of a set `F` of orbits: the diagonal of a vertex `[x; e_A]` is `dg x`.

```lean
def EXA3.dgF : {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} →
  F16.Bicolouring cs → Finset (F16.AtomOf (FUSS.FussVtx (Fin 3))) → Set (Finset (Finset (ZMod 6))) :=
fun {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : F16.Bicolouring cs)
    (F : Finset (F16.AtomOf (FUSS.FussVtx (Fin 3)))) ↦
  {d : Finset (Finset (ZMod 6)) |
    ∃ o ∈ F,
      ∃ v ∈ o.val,
        ∃ (x : ℤ × Fin 3) (A : Finset (Fin 4)), FUSSPL.IsPl χ x ∧ A.card = ↑x.2 + 1 ∧ EXA3.IsCl χ v x A ∧ d = EXA3.dg x}
```

Uses: [`EXA3.dg`](VERIFY-DEFINITIONS-2.md#def-exa3-dg), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`EXA3.IsCl`](VERIFY-DEFINITIONS-2.md#def-exa3-iscl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl).

<a id="def-exa3-edges"></a>
**`EXA3.EDGES`** (line 212). The five orbits of diagonals form a cycle in which exactly the neighbours do not cross.

```lean
def EXA3.EDGES : {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} →
  F16.Bicolouring cs → Equiv.Perm (Fin 4) → Prop :=
fun {cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))} (χ : F16.Bicolouring cs) (w : Equiv.Perm (Fin 4)) ↦
  (∀ (a b : Fin 5), a ≠ b → ((∀ d ∈ EXA3.O5 a, ∀ d' ∈ EXA3.O5 b, EXA3.NC d d') ↔ b = a + 1 ∨ a = b + 1)) ∧
    (∀ F ∈ EXA3.KS χ true w, F.card = 2 → ∃ (a : Fin 5), EXA3.dgF χ F = ↑(EXA3.O5 a ∪ EXA3.O5 (a + 1))) ∧
      ∀ (a : Fin 5),
        {F : Finset (F16.AtomOf (FUSS.FussVtx (Fin 3))) |
              F ∈ EXA3.KS χ true w ∧ F.card = 2 ∧ EXA3.dgF χ F = ↑(EXA3.O5 a ∪ EXA3.O5 (a + 1))}.ncard =
          ![EXA3.n1 w * (EXA3.n1 w - 1), EXA3.n1 w * EXA3.n2 w, if EXA3.n2 w = 4 then 2 * EXA3.nq2 w else 0,
              if EXA3.n2 w = 4 then 2 * EXA3.nq2 w else 0, EXA3.n1 w * EXA3.n2 w]
            a
```

Uses: [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.KS`](VERIFY-DEFINITIONS-2.md#def-exa3-ks), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`EXA3.n2`](VERIFY-DEFINITIONS-2.md#def-exa3-n2), [`EXA3.n1`](VERIFY-DEFINITIONS-2.md#def-exa3-n1), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`EXA3.dgF`](VERIFY-DEFINITIONS-2.md#def-exa3-dgf), [`EXA3.nq2`](VERIFY-DEFINITIONS-2.md#def-exa3-nq2), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`EXA3.O5`](VERIFY-DEFINITIONS-2.md#def-exa3-o5).

<a id="def-exa3-uv"></a>
**`EXA3.uv`** (line 268). the half vectors `u_i = ½ e_{1, i+1}`, `i = 1, 2, 3`.

```lean
def EXA3.uv : Fin 3 → Fin 3 →₀ ℝ :=
fun (i : Fin 3) ↦ (1 / 2) • EXA3.eA {0, i.succ}
```

Uses: [`EXA3.eA`](VERIFY-DEFINITIONS-2.md#def-exa3-ea).

<a id="def-exa3-sg"></a>
**`EXA3.sg`** (line 270). the sign of the corner `e_A`, `|A| ∈ {1, 3}`, at `u_i`.

```lean
def EXA3.sg : Finset (Fin 4) → Fin 3 → ℤ :=
fun (A : Finset (Fin 4)) (i : Fin 3) ↦ if A.card < 2 * (A ∩ {0, i.succ}).card then 1 else -1
```

<a id="def-exa3-cor"></a>
**`EXA3.Cor`** (line 272). `A` stands for a corner.

```lean
def EXA3.Cor : Finset (Fin 4) → Prop :=
fun (A : Finset (Fin 4)) ↦ A.card = 1 ∨ A.card = 3
```

<a id="def-exa3-bridge"></a>
**`EXA3.BRIDGE`** (line 306). (a, y) ↦ (a, 1, y)`;`.

```lean
def EXA3.BRIDGE : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      Function.Injective N3Mixed.jv ∧
        Finset.image (fun (s : Finset (F16.CPFVtx B)) ↦ Finset.image N3Mixed.jv s) (F16.cpf cs χ) = P1OF.cpfL cs χ 1 ∧
          ∀ v ∈ F16.verts (F16.cpf cs χ),
            ∀ (j : ℕ) (w : W), FUSSLEM.thP χ 1 (↑j, w) (N3Mixed.jv v) = N3Mixed.jv (ROTCM.rowT χ (j, w) v)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSLEM.thP`](VERIFY-DEFINITIONS-2.md#def-fusslem-thp), [`N3Mixed.jv`](VERIFY-DEFINITIONS-3.md#def-n3mixed-jv).

## File `Library/Steps/Exa3orb.lean`

<a id="def-exa3orb-decnc"></a>
**`EXA3ORB.decNC`** (line 11). `NC` is decidable, by its definition (needed to filter finite sets by it).

```lean
@[instance_reducible] def EXA3ORB.decNC : (d d' : Finset (Finset (ZMod 6))) → Decidable (EXA3.NC d d') :=
fun (d d' : Finset (Finset (ZMod 6))) ↦
  { decide := decide (∃ (a : Finset (ZMod 6)) (_ : a ∈ d), (fun (P : Finset (ZMod 6)) ↦ ∃ P' ∈ d', P ⊆ P') a),
    reflects_decide := ⋯ }
```

Uses: [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc).

<a id="def-exa3orb-cr"></a>
**`EXA3ORB.Cr`** (line 14). the diagonals `d` and `d'` cross.

```lean
def EXA3ORB.Cr : Finset (Finset (ZMod 6)) → Finset (Finset (ZMod 6)) → Prop :=
fun (d d' : Finset (Finset (ZMod 6))) ↦ ¬EXA3.NC d d'
```

Uses: [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc).

<a id="def-exa3orb-im"></a>
**`EXA3ORB.im`** (line 17). the image of a diagonal under a map `σ` of the corners.

```lean
def EXA3ORB.im : (ZMod 6 → ZMod 6) → Finset (Finset (ZMod 6)) → Finset (Finset (ZMod 6)) :=
fun (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) ↦ Finset.image (fun (P : Finset (ZMod 6)) ↦ Finset.image σ P) d
```

<a id="def-exa3orb-orb"></a>
**`EXA3ORB.orb`** (line 20). the orbit of a diagonal under `σ`, for the maps `σ` of the hexagon, which have `σ⁶ = 1`.

```lean
def EXA3ORB.orb : (ZMod 6 → ZMod 6) → Finset (Finset (ZMod 6)) → Finset (Finset (Finset (ZMod 6))) :=
fun (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) ↦
  Finset.image (fun (n : ℕ) ↦ (EXA3ORB.im σ)^[n] d) (Finset.range 6)
```

Uses: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im).

<a id="def-exa3orb-good"></a>
**`EXA3ORB.good`** (line 23). the orbits of `σ` on the nine diagonals whose diagonals do not cross.

```lean
def EXA3ORB.good : (ZMod 6 → ZMod 6) → Finset (Finset (Finset (Finset (ZMod 6)))) :=
fun (σ : ZMod 6 → ZMod 6) ↦ {o ∈ Finset.image (EXA3ORB.orb σ) EXA3.Dgs | ∀ d ∈ o, ∀ d' ∈ o, d ∈ EXA3.Dgs ∧ EXA3.NC d d'}
```

Uses: [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3ORB.decNC`](VERIFY-DEFINITIONS-2.md#def-exa3orb-decnc), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3ORB.orb`](VERIFY-DEFINITIONS-2.md#def-exa3orb-orb).

<a id="def-exa3orb-keepssides"></a>
**`EXA3ORB.KeepsSides`** (line 26). `σ` keeps the diagonal `d` and each of its two sides.

```lean
def EXA3ORB.KeepsSides : (ZMod 6 → ZMod 6) → Finset (Finset (ZMod 6)) → Prop :=
fun (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) ↦ EXA3ORB.im σ d = d ∧ ∀ P ∈ d, Finset.image σ P = P
```

Uses: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im).

<a id="def-exa3orb-swapssides"></a>
**`EXA3ORB.SwapsSides`** (line 29). `σ` keeps the diagonal `d` and exchanges its two sides.

```lean
def EXA3ORB.SwapsSides : (ZMod 6 → ZMod 6) → Finset (Finset (ZMod 6)) → Prop :=
fun (σ : ZMod 6 → ZMod 6) (d : Finset (Finset (ZMod 6))) ↦
  EXA3ORB.im σ d = d ∧ ∀ P ∈ d, ∀ P' ∈ d, P ≠ P' → Finset.image σ P = P' ∧ Finset.image σ P' = P
```

Uses: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im).

<a id="def-exa3orb-exch"></a>
**`EXA3ORB.Exch`** (line 32). `σ` exchanges the diagonals `d` and `d'`.

```lean
def EXA3ORB.Exch : (ZMod 6 → ZMod 6) → Finset (Finset (ZMod 6)) → Finset (Finset (ZMod 6)) → Prop :=
fun (σ : ZMod 6 → ZMod 6) (d d' : Finset (Finset (ZMod 6))) ↦ d ≠ d' ∧ EXA3ORB.im σ d = d' ∧ EXA3ORB.im σ d' = d
```

Uses: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im).

<a id="def-exa3orb-diags"></a>
**`EXA3ORB.DIAGS`** (line 35). Two diagonals cross if and only if they have no common end and the ends of the second are on different sides of the first.

```lean
def EXA3ORB.DIAGS : Prop :=
EXA3.Dgs =
    {EXA3.dE 0 2, EXA3.dE 1 3, EXA3.dE 2 4, EXA3.dE 3 5, EXA3.dE 4 0, EXA3.dE 5 1, EXA3.dE 0 3, EXA3.dE 1 4,
      EXA3.dE 2 5} ∧
  (∀ (a b : ZMod 6), EXA3.dE a b = EXA3.dE b a) ∧
    ∀ (a b c e : ZMod 6),
      EXA3.dE a b ∈ EXA3.Dgs →
        EXA3.dE c e ∈ EXA3.Dgs →
          (EXA3ORB.Cr (EXA3.dE a b) (EXA3.dE c e) ↔ c ≠ a ∧ c ≠ b ∧ e ≠ a ∧ e ≠ b ∧ ∀ P ∈ EXA3.dE a b, ¬(c ∈ P ∧ e ∈ P))
```

Uses: [`EXA3ORB.Cr`](VERIFY-DEFINITIONS-2.md#def-exa3orb-cr), [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs).

<a id="def-exa3orb-t0"></a>
**`EXA3ORB.T0`** (line 90). the two orbits for `j = ±2`: `{0,2} {2,4} {4,0}` and `{1,3} {3,5} {5,1}`.

```lean
def EXA3ORB.T0 : Finset (Finset (Finset (ZMod 6))) :=
{EXA3.dE 0 2, EXA3.dE 2 4, EXA3.dE 4 0}
```

Uses: [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de).

<a id="def-exa3orb-t1"></a>
**`EXA3ORB.T1`** (line 92). 

```lean
def EXA3ORB.T1 : Finset (Finset (Finset (ZMod 6))) :=
{EXA3.dE 1 3, EXA3.dE 3 5, EXA3.dE 5 1}
```

Uses: [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de).

<a id="def-exa3orb-pr"></a>
**`EXA3ORB.Pr`** (line 116). the pair `{k, k+2} {k+3, k+5}` of the print.

```lean
def EXA3ORB.Pr : ZMod 6 → Finset (Finset (Finset (ZMod 6))) :=
fun (k : ZMod 6) ↦ {EXA3.dE k (k + 2), EXA3.dE (k + 3) (k + 5)}
```

Uses: [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de).

<a id="def-exa3orb-kept"></a>
**`EXA3ORB.Kept`** (line 149). the set of its labelled diagonals goes to itself. the map `R^j ∘ w` acts on the labelled diagonals by `mv σ w` with `σ k = k + j`.

```lean
def EXA3ORB.Kept : (ZMod 6 → ZMod 6) →
  Equiv.Perm (Fin 4) → Finset (Finset (Finset (ZMod 6))) → (Fin 4 → Finset (ZMod 6)) → Prop :=
fun (σ : ZMod 6 → ZMod 6) (w : Equiv.Perm (Fin 4)) (𝒟 : Finset (Finset (Finset (ZMod 6))))
    (f : Fin 4 → Finset (ZMod 6)) ↦
  Finset.image (EXA3.mv σ w) (EXA3.ldd 𝒟 f) = EXA3.ldd 𝒟 f
```

Uses: [`EXA3.ldd`](VERIFY-DEFINITIONS-2.md#def-exa3-ldd), [`EXA3.mv`](VERIFY-DEFINITIONS-2.md#def-exa3-mv).

<a id="def-exa3orb-kept-2"></a>
**`EXA3ORB.KEPT`** (line 154). 

```lean
def EXA3ORB.KEPT : Prop :=
∀ (σ : ZMod 6 → ZMod 6),
  ((∃ (j : ZMod 6), ∀ (k : ZMod 6), σ k = k + j) ∨ ∃ (j : ZMod 6), ∀ (k : ZMod 6), σ k = j - k) →
    ∀ (w : Equiv.Perm (Fin 4)) (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)),
      EXA3.LDis 𝒟 f →
        (EXA3ORB.Kept σ w 𝒟 f ↔ Finset.image (EXA3ORB.im σ) 𝒟 = 𝒟 ∧ ∀ (c : Fin 4), f (w c) = Finset.image σ (f c))
```

Uses: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im), [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`EXA3ORB.Kept`](VERIFY-DEFINITIONS-2.md#def-exa3orb-kept).

## File `Library/Steps/Fanatypea.lean`

<a id="def-fanatypea-hgt"></a>
**`FANATYPEA.hgt`** (line 19). the heights for `n ≤ 4`: `1` at the two end nodes; `7/5` at the inner node of `A_3`; `8/5` at the two inner nodes of `A_4`.

```lean
def FANATYPEA.hgt : ℕ → ℕ → ℝ :=
fun (n j : ℕ) ↦ if j = 1 ∨ j = n then 1 else if n = 3 then 7 / 5 else 8 / 5
```

## File `Library/Steps/Fanb3h.lean`

<a id="def-fanb3h-polytopalby"></a>
**`FANB3H.PolytopalBy`** (line 20). The doubled cluster fan is polytopal by the values `H_i`: there is a function `f` that is linear on each cone of the fan, is strictly convex, and has the value `H_i` at each vector `ζ^n g ω_i`; the set `{f ≤ 1}` is a convex polytope with `0` in its interior, and the fan is the fan of its faces; the set `Q_H` of the linear functions that are at most `H_i` at each `ζ^n g ω_i` is a convex polytope, and the fan is its normal fan.

```lean
def FANB3H.PolytopalBy : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) ↦
  ∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
    FANPOLY.LinearOnCones cs χ ω k f ∧
      FANPOLY.StrictlyConvex cs χ ω k f ∧
        (∀ (n : ℤ) (g : W) (i : B),
            f ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) = H i) ∧
          (FANATYPEA.IsPolytope0 {z : (B →₀ ℝ) × (B →₀ ℝ) | f z ≤ 1} ∧
              FANPOLY.IsFaceFanOf cs χ ω k {z : (B →₀ ℝ) × (B →₀ ℝ) | f z ≤ 1}) ∧
            (∃ (S : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
                S.Finite ∧ {L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ | FANROWCERT.Below cs χ ω H L} = (convexHull ℝ) S) ∧
              FANPOLY.IsNormalFanOf cs χ ω k {L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ | FANROWCERT.Below cs χ ω H L}
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`FANATYPEA.IsPolytope0`](VERIFY-DEFINITIONS.md#def-fanatypea-ispolytope0), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanbru.lean`

<a id="def-fanbru-br"></a>
**`FANBRU.Br`** (line 12). The Bruhat order: `u ≤ v` if there is a chain from `u` to `v` in which each step multiplies by a reflection of `W` from the left and makes the length larger.

```lean
def FANBRU.Br : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → W → Prop :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  Relation.ReflTransGen fun (u v : W) ↦ ∃ (t : W), cs.IsReflection t ∧ v = t * u ∧ cs.length u < cs.length v
```

<a id="def-fanbru-cc"></a>
**`FANBRU.cC`** (line 49). `c^C_s`: the product of the (commuting) simple reflections `s_i` over the nodes `i ∈ I_s` for which the place `(s, i)` is not a lift of a label of `C`.

```lean
def FANBRU.cC : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → W :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (s : ℤ) ↦
  {i : B | FANPLACE.Pl χ (s, i) ∧ ¬FANCONE.Lif χ a (s, i)}.noncommProd cs.simple ⋯
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl).

<a id="def-fanbru-cw"></a>
**`FANBRU.cW`** (line 54). `c^C_s c^C_{s+1} ⋯ c^C_{s+n-1}`, a product of `n` factors.

```lean
def FANBRU.cW : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → ℕ → W :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (s : ℤ) (x : ℕ) ↦
  Nat.brecOn (motive := fun (x : ℕ) ↦ ℤ → W) x (FANBRU.cW._f χ a) s
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanbru-cs"></a>
**`FANBRU.Cs`** (line 60). `C_s v`: the product of the reflections in the (pairwise orthogonal) roots `d_a` of the lifts `a` of `C` at the time `s`.

```lean
def FANBRU.Cs : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  v - ∑ i : B, if FANCONE.Lif χ a (s, i) then FANPLACE.ip M (FANPLACE.dd χ (s, i)) v • FANPLACE.dd χ (s, i) else 0
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fanchar.lean`

<a id="def-fanchar-num"></a>
**`FANCHAR.num`** (line 29). The number of the lift of the label `v` that has its time in the window `[T - h, T + 1]`, where `T` is the level of the label `w`.

```lean
def FANCHAR.num : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → (B →₀ ℝ) → ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v w : B →₀ ℝ) ↦
  if ↑(HXT41.levIdx χ v) < ↑(HXT41.levIdx χ w) - ↑χ.order then 1
  else if ↑(HXT41.levIdx χ v) ≤ ↑(HXT41.levIdx χ w) + 1 then 0 else -1
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanchar-iswindow"></a>
**`FANCHAR.IsWindow`** (line 33). `G` is the matrix of the coefficients `G_ab` of the roots of `a'` in the lifts of `a` in their windows.

```lean
def FANCHAR.IsWindow : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  ∀ (j : B), a' j = ∑ i : B, G i j • FANCHAR.lft χ (FANCHAR.num χ (a i) (a' j)) (a i)
```

Uses: [`FANCHAR.num`](VERIFY-DEFINITIONS-2.md#def-fanchar-num), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanchar-eab"></a>
**`FANCHAR.Eab`** (line 36). The time difference `E_ab = t_b + 1 - t_a`.

```lean
def FANCHAR.Eab : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → B → B → ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (i j : B) ↦
  ↑(HXT41.levIdx χ (a' j)) + 1 - FANCHAR.time χ (a i) (FANCHAR.num χ (a i) (a' j))
```

Uses: [`FANCHAR.num`](VERIFY-DEFINITIONS-2.md#def-fanchar-num), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx).

<a id="def-fanchar-hh"></a>
**`FANCHAR.HH`** (line 39). The space `H`: the real vector space with a basis indexed by all lifts `(i, m)` of the labels of `a`.

```lean
def FANCHAR.HH : Type → Type :=
fun (B : Type) ↦ B × ℤ →₀ ℝ
```

<a id="def-fanchar-instaddcommgrouphh"></a>
**`FANCHAR.instAddCommGroupHH`** (line 42). 

```lean
@[instance_reducible] def FANCHAR.instAddCommGroupHH : (B : Type) → AddCommGroup (FANCHAR.HH B) :=
fun (B : Type) ↦
  { zero := FANCHAR.instAddCommGroupHH._aux_1 B, add := FANCHAR.instAddCommGroupHH._aux_3 B, add_assoc := ⋯,
    zero_add := ⋯, add_zero := ⋯, nsmul := FANCHAR.instAddCommGroupHH._aux_8 B, nsmul_zero := ⋯, nsmul_succ := ⋯,
    neg := FANCHAR.instAddCommGroupHH._aux_12 B, sub := FANCHAR.instAddCommGroupHH._aux_14 B,
    zsmul := FANCHAR.instAddCommGroupHH._aux_16 B, sub_eq_add_neg := ⋯, zsmul_zero' := ⋯, zsmul_succ' := ⋯,
    zsmul_neg' := ⋯, neg_add_cancel := ⋯, add_comm := ⋯ }
```

Uses: [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh).

<a id="def-fanchar-instmodulerealhh"></a>
**`FANCHAR.instModuleRealHH`** (line 44). 

```lean
@[instance_reducible] def FANCHAR.instModuleRealHH : (B : Type) → _root_.Module ℝ (FANCHAR.HH B) :=
fun (B : Type) ↦
  { smul := FANCHAR.instModuleRealHH._aux_1 B, mul_smul := ⋯, one_smul := ⋯, smul_zero := ⋯, smul_add := ⋯,
    add_smul := ⋯, zero_smul := ⋯ }
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh).

<a id="def-fanchar-ea"></a>
**`FANCHAR.eA`** (line 46). The basis vector of the lift number `m` of the label `a i`.

```lean
def FANCHAR.eA : {B : Type} → B × ℤ → FANCHAR.HH B :=
fun {B : Type} (p : B × ℤ) ↦ fun₀ | p => 1
```

Uses: [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh).

<a id="def-fanchar-eb"></a>
**`FANCHAR.eB`** (line 49). The vector of the lift number `m` of the label `a' j`: the combination of the basis vectors with the coefficients `G_ab`.

```lean
def FANCHAR.eB : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → B × ℤ → FANCHAR.HH B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (p : B × ℤ) ↦
  ∑ i : B, G i p.1 • FANCHAR.eA (i, p.2 + FANCHAR.num χ (a i) (a' p.1))
```

Uses: [`FANCHAR.num`](VERIFY-DEFINITIONS-2.md#def-fanchar-num), [`FANCHAR.eA`](VERIFY-DEFINITIONS-2.md#def-fanchar-ea), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-shft"></a>
**`FANCHAR.shft`** (line 52). The shift of `H`: each lift goes to the next lift of the same label.

```lean
def FANCHAR.shft : (B : Type) → FANCHAR.HH B →ₗ[ℝ] FANCHAR.HH B :=
fun (B : Type) ↦ Finsupp.lmapDomain ℝ ℝ fun (p : B × ℤ) ↦ (p.1, p.2 + 1)
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-spa"></a>
**`FANCHAR.spA`** (line 56). The span of the vectors of the lifts of `a` with a time in `S`.

```lean
def FANCHAR.spA : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Set ℤ → Submodule ℝ (FANCHAR.HH B) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (S : Set ℤ) ↦
  Submodule.span ℝ (FANCHAR.eA '' {p : B × ℤ | FANCHAR.time χ (a p.1) p.2 ∈ S})
```

Uses: [`FANCHAR.eA`](VERIFY-DEFINITIONS-2.md#def-fanchar-ea), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-spb"></a>
**`FANCHAR.spB`** (line 59). The span of the vectors of the lifts of `a'` with a time in `S`.

```lean
def FANCHAR.spB : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Set ℤ → Submodule ℝ (FANCHAR.HH B) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (S : Set ℤ) ↦
  Submodule.span ℝ (FANCHAR.eB χ a a' G '' {p : B × ℤ | FANCHAR.time χ (a' p.1) p.2 ∈ S})
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.eB`](VERIFY-DEFINITIONS-2.md#def-fanchar-eb), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-cut"></a>
**`FANCHAR.cut`** (line 63). The cut space at `s`: the vectors that need only lifts of `a` before `s`, and only lifts of `a'` from `s` on.

```lean
def FANCHAR.cut : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℤ → Submodule ℝ (FANCHAR.HH B) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) ↦
  FANCHAR.spA χ a (Set.Iio s) ⊓ FANCHAR.spB χ a a' G (Set.Ici s)
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.spB`](VERIFY-DEFINITIONS-2.md#def-fanchar-spb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.spA`](VERIFY-DEFINITIONS-2.md#def-fanchar-spa), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-cutseq"></a>
**`FANCHAR.cutSeq`** (line 66). The space of the cut vectors modulo the shift, as the space of the sequences `w` with `w s` in the cut space at `s` and `w (s + h + 2) = shift (w s)`.

```lean
def FANCHAR.cutSeq : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Submodule ℝ (ℤ → FANCHAR.HH B) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  {
    carrier :=
      {w : ℤ → FANCHAR.HH B |
        (∀ (s : ℤ), w s ∈ FANCHAR.cut χ a a' G s) ∧ ∀ (s : ℤ), w (s + (↑χ.order + 2)) = (FANCHAR.shft B) (w s)},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
```

Uses: [`FANCHAR.shft`](VERIFY-DEFINITIONS-2.md#def-fanchar-shft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-isup"></a>
**`FANCHAR.IsUp`** (line 73). `U` is the operator "up": its value at `s` is the projection of the value at `s - 1` to the cut space at `s`, along the span of the lifts of `a'` before `s` and the lifts of `a` from `s` on.

```lean
def FANCHAR.IsUp : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (a a' : B → B →₀ ℝ) → (G : Matrix B B ℝ) → Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (U : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)) ↦
  ∀ (w : ↥(FANCHAR.cutSeq χ a a' G)) (s : ℤ),
    ↑w (s - 1) - ↑(U w) s ∈ FANCHAR.spB χ a a' G (Set.Iio s) ⊔ FANCHAR.spA χ a (Set.Ici s)
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.spB`](VERIFY-DEFINITIONS-2.md#def-fanchar-spb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.spA`](VERIFY-DEFINITIONS-2.md#def-fanchar-spa), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-isdn"></a>
**`FANCHAR.IsDn`** (line 78). `D` is the operator "down": its value at `s` is the projection of the value at `s + 1` to the cut space at `s`.

```lean
def FANCHAR.IsDn : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (a a' : B → B →₀ ℝ) → (G : Matrix B B ℝ) → Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)) ↦
  ∀ (w : ↥(FANCHAR.cutSeq χ a a' G)) (s : ℤ),
    ↑w (s + 1) - ↑(D w) s ∈ FANCHAR.spB χ a a' G (Set.Iio s) ⊔ FANCHAR.spA χ a (Set.Ici s)
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.spB`](VERIFY-DEFINITIONS-2.md#def-fanchar-spb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.spA`](VERIFY-DEFINITIONS-2.md#def-fanchar-spa), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanchar-brm"></a>
**`FANCHAR.brM`** (line 82). The matrix `([E_ab]_m G_ab)`, where `[k]_m = S_{k-1}(m)` with the rescaled Chebyshev polynomials of the second kind, so `[k]_{2 cos θ} = sin(kθ)/sin θ`.

```lean
def FANCHAR.brM : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℝ → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (m : ℝ) ↦
  Matrix.of fun (i j : B) ↦ Polynomial.eval m (Polynomial.Chebyshev.S ℝ (FANCHAR.Eab χ a a' i j - 1)) * G i j
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

## File `Library/Steps/Fancomp.lean`

<a id="def-fancomp-sg"></a>
**`FANCOMP.Sg`** (line 19). The vertex set `f` has `2n` vertices with different vectors, and these vectors are the `ω_i` and the `ζ^(e_i) ω_i`, where `e_i = 1` for `e i = true` and `e_i = -1` for `e i = false`.

```lean
def FANCOMP.Sg : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Finset (F74.XiVtx B) → (B → Bool) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (f : Finset (F74.XiVtx B)) (e : B → Bool) ↦
  f.card = 2 * Fintype.card B ∧
    Set.InjOn (F74.xiRay χ k) ↑f ∧
      F74.xiRay χ k '' ↑f =
        (Set.range fun (i : B) ↦ ((1 / 2) • ω i, 0)) ∪
          Set.range fun (i : B) ↦ FANREAL.zpw χ (if e i = true then 1 else -1) ((1 / 2) • ω i, 0)
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fancone.lean`

<a id="def-fancone-lif"></a>
**`FANCONE.Lif`** (line 16). The place `x` is a lift of a label of the cluster listed by `a`:

```lean
def FANCONE.Lif : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (x : ℤ × B) ↦
  FANPLACE.Pl χ x ∧
    ∃ (i : B) (m : ℤ),
      x.1 = FANCHAR.time χ (a i) m ∧
        FANPLACE.dd χ x = ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ m (a i))
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fancone-can"></a>
**`FANCONE.Can`** (line 20). `(Z, e)` is a canonical decomposition of `v` in the window `[s - 1, s + h]` of frame `s`.

```lean
def FANCONE.Can : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → Finset (ℤ × B) → (ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ) ↦
  FANPLACE.Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • FANPLACE.dd χ z
```

Uses: [`FANPLACE.Fam`](VERIFY-DEFINITIONS.md#def-fanplace-fam), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fancone-nn"></a>
**`FANCONE.Nn`** (line 24). `∑ e_z max(ε ⟨d_z, l_y⟩, 0)`: this is `N_y` for `ε = 1` and `N*_y` for `ε = -1`, at a canonical decomposition.

```lean
def FANCONE.Nn : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℝ → ℤ × B → Finset (ℤ × B) → (ℤ × B → ℝ) → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (ε : ℝ) (y : ℤ × B) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ) ↦
  ∑ z ∈ Z, e z * max (ε * FANPLACE.ip M (FANPLACE.dd χ z) (FANPLACE.ll χ ω y)) 0
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-fancone-xs"></a>
**`FANCONE.Xs`** (line 28). Definition 4.5: the set `X_s` for the clusters `C` (listed by `a`) and `D` (listed by `a'`).

```lean
def FANCONE.Xs : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → (B → B →₀ ℝ) → ℤ → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω a a' : B → B →₀ ℝ) (s : ℤ) (x : ℤ × B) ↦
  FANPLACE.Pl χ x ∧
    s ≤ x.1 ∧
      x.1 ≤ s + ↑χ.order - 1 ∧
        (∀ (y : ℤ × B),
            FANCONE.Lif χ a y →
              s ≤ y.1 → y.1 ≤ s + ↑χ.order + 1 → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y) ≤ 0) ∧
          ∀ (y : ℤ × B),
            FANCONE.Lif χ a' y →
              s ≤ y.1 → y.1 ≤ s + ↑χ.order + 1 → 0 ≤ FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y)
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fancone-ks"></a>
**`FANCONE.Ks`** (line 33). The cone `K_s` spanned by the roots `d_x`, `x ∈ X_s`.

```lean
def FANCONE.Ks : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω a a' : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  ∃ (c : ℤ × B → ℝ),
    (∀ (x : ℤ × B), 0 ≤ c x) ∧
      (∀ (x : ℤ × B), c x ≠ 0 → FANCONE.Xs χ ω a a' s x) ∧ v = ∑ x ∈ FANWEIGHT.Win χ s, c x • FANPLACE.dd χ x
```

Uses: [`FANCONE.Xs`](VERIFY-DEFINITIONS-2.md#def-fancone-xs), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANWEIGHT.Win`](VERIFY-DEFINITIONS-2.md#def-fanweight-win), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fancone-upv"></a>
**`FANCONE.upV`** (line 38). The operator `Up` from the time `s` to the time `s + 1`, as a map of `V`: `v ↦ v + ∑ ⟨v, l_{b⁺}⟩ d_b` over the lifts `b` of `D` at the time `s`.

```lean
def FANCONE.upV : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω a' : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  v +
    ∑ j : B, if FANCONE.Lif χ a' (s, j) then FANPLACE.ip M v (FANPLACE.ll χ ω (s + 2, j)) • FANPLACE.dd χ (s, j) else 0
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-fancone-dnv"></a>
**`FANCONE.dnV`** (line 43). The operator `Dn` from the time `s` to the time `s - 1`, as a map of `V`: `v ↦ v - ∑ ⟨v, l_a⟩ d_a` over the lifts `a` of `C` at the time `s - 1`.

```lean
def FANCONE.dnV : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  v -
    ∑ j : B,
      if FANCONE.Lif χ a (s - 1, j) then FANPLACE.ip M v (FANPLACE.ll χ ω (s - 1, j)) • FANPLACE.dd χ (s - 1, j) else 0
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

## File `Library/Steps/Fancor.lean`

<a id="def-fancor-refl"></a>
**`FANCOR.Refl`** (line 15). Each finite Coxeter system with the Coxeter matrix `M` has exactly `N` reflections.

```lean
def FANCOR.Refl : {B : Type} → CoxeterMatrix B → ℕ → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (N : ℕ) ↦
  ∀ (W : Type) [inst : Group W] [Finite W] (cs : CoxeterSystem M W), Nat.card { t : W // cs.IsReflection t } = N
```

## File `Library/Steps/Fancutf.lean`

<a id="def-fancutf-gam"></a>
**`FANCUTF.gam`** (line 16). The Coxeter element `γ` of the bipartite sequence, as a map of `V`.

```lean
def FANCUTF.gam : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : B →₀ ℝ) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true * χ.prod false)) v
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fancutf-fwalk"></a>
**`FANCUTF.fwalk`** (line 19). `C_{s+n-1} ⋯ C_{s+1} C_s v`, a product of `n` factors, for the cluster `C` listed by `a`.

```lean
def FANCUTF.fwalk : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → ℕ → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) (x : ℕ) ↦
  Nat.brecOn x (FANCUTF.fwalk._f χ a s v)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fancutf-yv"></a>
**`FANCUTF.yv`** (line 24). The vector `y^s_C(b)`: `N i` is the number of the lift of the label `a i` in the window of `b`, and `g i` is the coefficient `G_ab` at this lift.

```lean
def FANCUTF.yv : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B → ℤ) → (B → ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (s : ℤ) (N : B → ℤ) (g : B → ℝ) ↦
  ∑ i : B,
    g i •
      if s ≤ FANCHAR.time χ (a i) (N i) then FANCHAR.lft χ (N i) (F16.xv χ (a i))
      else FANCUTF.gam χ (FANCHAR.lft χ (N i) (F16.xv χ (a i)))
```

Uses: [`FANCUTF.gam`](VERIFY-DEFINITIONS-2.md#def-fancutf-gam), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

## File `Library/Steps/Fancuts.lean`

<a id="def-fancuts-rhov"></a>
**`FANCUTS.rhoV`** (line 12). The map `ϱ` from `H` to `V`: the basis vector of the lift number `m` of the label `a i` goes to the root `d_a` of this lift.

```lean
def FANCUTS.rhoV : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → FANCHAR.HH B →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) ↦
  Finsupp.linearCombination ℝ fun (p : B × ℤ) ↦
    ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ p.2 (a p.1))
```

Uses: [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fancuts-rho"></a>
**`FANCUTS.RHO`** (line 17). The map `ϱ` and the cut spaces: `ϱ` maps the vector of a lift of `D` to the root of this lift, and it is injective on each cut space.

```lean
def FANCUTS.RHO : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          ∀ (G : Matrix B B ℝ),
            FANCHAR.IsWindow χ a a' G →
              (∀ (j : B) (m : ℤ),
                  (FANCUTS.rhoV χ a) (FANCHAR.eB χ a a' G (j, m)) =
                    ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ m (a' j))) ∧
                ∀ (s : ℤ), ∀ w ∈ FANCHAR.cut χ a a' G s, (FANCUTS.rhoV χ a) w = 0 → w = 0
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCUTS.rhoV`](VERIFY-DEFINITIONS-2.md#def-fancuts-rhov), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.eB`](VERIFY-DEFINITIONS-2.md#def-fanchar-eb), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

## File `Library/Steps/Fanelem.lean`

<a id="def-fanelem-altword"></a>
**`FANELEM.AltWord`** (line 15). `l` is a word of the alternating product of `k` factors that starts with the class of the colour `e`: `l` is a list of `k` blocks one after the other; the blocks belong to the colours `e, !e, e, ...`, and the block of a colour lists each node of this colour exactly once, in any order.

```lean
def FANELEM.AltWord : {B : Type} → (B → Bool) → Bool → ℕ → List B → Prop :=
fun {B : Type} (colour : B → Bool) (x : Bool) (x_1 : ℕ) (x_2 : List B) ↦
  Nat.brecOn (motive := fun (x : ℕ) ↦ Bool → List B → Prop) x_1 (FANELEM.AltWord._f colour) x x_2
```

<a id="def-fanelem-tree"></a>
**`FANELEM.TREE`** (line 21). Section 1.1 (row 86 of the cover table): the diagram of `W` is a tree; so a colouring of the nodes without an edge inside a class exists, and every colouring `χ` is of this kind.

```lean
def FANELEM.TREE : Prop :=
∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    (F16.coxeterGraph M).IsTree ∧
      Nonempty (F16.Bicolouring cs) ∧
        ∀ (χ : F16.Bicolouring cs) (i j : B), (F16.coxeterGraph M).Adj i j → χ.colour i ≠ χ.colour j
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-fanelem-words"></a>
**`FANELEM.WORDS`** (line 26). Section 2.1 (row 188): each alternating product of at most `h` factors gives a reduced word, when each factor is written out (in any order inside a factor).

```lean
def FANELEM.WORDS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (e : Bool),
      ∀ k ≤ χ.order,
        (∃ (l : List B), FANELEM.AltWord χ.colour e k l) ∧
          ∀ (l : List B),
            FANELEM.AltWord χ.colour e k l → cs.wordProd l = F16.altProd (χ.prod e) (χ.prod !e) k ∧ cs.IsReduced l
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.altProd`](VERIFY-DEFINITIONS.md#def-f16-altprod), [`FANELEM.AltWord`](VERIFY-DEFINITIONS-2.md#def-fanelem-altword), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanelem-fincut"></a>
**`FANELEM.FINCUT`** (line 32). Section 4.2 (row 586, first sentence): each cut space has finite dimension.

```lean
def FANELEM.FINCUT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          ∀ (G : Matrix B B ℝ), FANCHAR.IsWindow χ a a' G → ∀ (s : ℤ), Module.Finite ℝ ↥(FANCHAR.cut χ a a' G s)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanelem-cutsum"></a>
**`FANELEM.CutSum`** (line 40). The sum `⊕_s V_s` of all cut spaces, `s ∈ ℤ`.

```lean
@[reducible] def FANELEM.CutSum : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  DirectSum ℤ fun (s : ℤ) ↦ ↥(FANCHAR.cut χ a a' G s)
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanelem-ins"></a>
**`FANELEM.inS`** (line 43). The vector `w ∈ V_s` in the sum, at the place `s`.

```lean
def FANELEM.inS : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (a a' : B → B →₀ ℝ) →
              (G : Matrix B B ℝ) → (s : ℤ) → ↥(FANCHAR.cut χ a a' G s) →ₗ[ℝ] FANELEM.CutSum χ a a' G :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) ↦
  DirectSum.lof ℝ ℤ (fun (s : ℤ) ↦ ↥(FANCHAR.cut χ a a' G s)) s
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanelem-isshift"></a>
**`FANELEM.IsShift`** (line 47). `T` is the shift on `⊕_s V_s`: it maps `w ∈ V_s` to the shifted vector in `V_{s + h + 2}`.

```lean
def FANELEM.IsShift : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (a a' : B → B →₀ ℝ) → (G : Matrix B B ℝ) → Module.End ℝ (FANELEM.CutSum χ a a' G) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (FANELEM.CutSum χ a a' G)) ↦
  ∀ (s : ℤ) (w : ↥(FANCHAR.cut χ a a' G s)) (w' : ↥(FANCHAR.cut χ a a' G (s + (↑χ.order + 2)))),
    ↑w' = (FANCHAR.shft B) ↑w → T ((FANELEM.inS χ a a' G s) w) = (FANELEM.inS χ a a' G (s + (↑χ.order + 2))) w'
```

Uses: [`FANCHAR.shft`](VERIFY-DEFINITIONS-2.md#def-fanchar-shft), [`FANELEM.inS`](VERIFY-DEFINITIONS-2.md#def-fanelem-ins), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanelem-quo"></a>
**`FANELEM.Quo`** (line 51). The quotient `V` of `⊕_s V_s` by the image of `T - 1`.

```lean
@[reducible] def FANELEM.Quo : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (a a' : B → B →₀ ℝ) → (G : Matrix B B ℝ) → Module.End ℝ (FANELEM.CutSum χ a a' G) → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (FANELEM.CutSum χ a a' G)) ↦
  FANELEM.CutSum χ a a' G ⧸ (T - 1).range
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanelem-cl"></a>
**`FANELEM.cl`** (line 54). The class in the quotient `V` of the vector `w ∈ V_s`.

```lean
def FANELEM.cl : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (a a' : B → B →₀ ℝ) →
              (G : Matrix B B ℝ) →
                (T : Module.End ℝ (FANELEM.CutSum χ a a' G)) →
                  (s : ℤ) → ↥(FANCHAR.cut χ a a' G s) →ₗ[ℝ] FANELEM.Quo χ a a' G T :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (FANELEM.CutSum χ a a' G)) (s : ℤ) ↦
  (T - 1).range.mkQ ∘ₗ FANELEM.inS χ a a' G s
```

Uses: [`FANELEM.Quo`](VERIFY-DEFINITIONS-2.md#def-fanelem-quo), [`FANELEM.inS`](VERIFY-DEFINITIONS-2.md#def-fanelem-ins), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanelem-quot"></a>
**`FANELEM.QUOT`** (line 60). Section 4.2 (row 586, second sentence).

```lean
def FANELEM.QUOT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          ∀ (G : Matrix B B ℝ),
            FANCHAR.IsWindow χ a a' G →
              (∀ (s : ℤ),
                  Submodule.map (FANCHAR.shft B) (FANCHAR.cut χ a a' G s) = FANCHAR.cut χ a a' G (s + (↑χ.order + 2))) ∧
                (∃! T : Module.End ℝ (FANELEM.CutSum χ a a' G), FANELEM.IsShift χ a a' G T) ∧
                  ∀ (T : Module.End ℝ (FANELEM.CutSum χ a a' G)),
                    FANELEM.IsShift χ a a' G T →
                      (∃ (f :
                          (DirectSum { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }
                              fun (s : { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }) ↦ ↥(FANCHAR.cut χ a a' G ↑s)) ≃ₗ[ℝ]
                            FANELEM.Quo χ a a' G T),
                          ∀ (s : { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }) (w : ↥(FANCHAR.cut χ a a' G ↑s)),
                            f
                                ((DirectSum.lof ℝ { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }
                                    (fun (s : { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }) ↦ ↥(FANCHAR.cut χ a a' G ↑s)) s)
                                  w) =
                              (FANELEM.cl χ a a' G T ↑s) w) ∧
                        ∃ (e : FANELEM.Quo χ a a' G T ≃ₗ[ℝ] ↥(FANCHAR.cutSeq χ a a' G)),
                          (∀ (s : ℤ) (w : ↥(FANCHAR.cut χ a a' G s)),
                              ↑(e ((FANELEM.cl χ a a' G T s) w)) s = ↑w ∧
                                ∀ (t : ℤ), ¬↑χ.order + 2 ∣ t - s → ↑(e ((FANELEM.cl χ a a' G T s) w)) t = 0) ∧
                            (∀ (U : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
                                FANCHAR.IsUp χ a a' G U →
                                  ∀ (s : ℤ) (w : ↥(FANCHAR.cut χ a a' G s)) (w' : ↥(FANCHAR.cut χ a a' G (s + 1))),
                                    ↑w - ↑w' ∈
                                        FANCHAR.spB χ a a' G (Set.Iio (s + 1)) ⊔ FANCHAR.spA χ a (Set.Ici (s + 1)) →
                                      U (e ((FANELEM.cl χ a a' G T s) w)) = e ((FANELEM.cl χ a a' G T (s + 1)) w')) ∧
                              ∀ (D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
                                FANCHAR.IsDn χ a a' G D →
                                  ∀ (s : ℤ) (w : ↥(FANCHAR.cut χ a a' G s)) (w' : ↥(FANCHAR.cut χ a a' G (s - 1))),
                                    ↑w - ↑w' ∈
                                        FANCHAR.spB χ a a' G (Set.Iio (s - 1)) ⊔ FANCHAR.spA χ a (Set.Ici (s - 1)) →
                                      D (e ((FANELEM.cl χ a a' G T s) w)) = e ((FANELEM.cl χ a a' G T (s - 1)) w')
```

Uses: [`FANCHAR.shft`](VERIFY-DEFINITIONS-2.md#def-fanchar-shft), [`FANELEM.Quo`](VERIFY-DEFINITIONS-2.md#def-fanelem-quo), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANELEM.IsShift`](VERIFY-DEFINITIONS-2.md#def-fanelem-isshift), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.spB`](VERIFY-DEFINITIONS-2.md#def-fanchar-spb), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.spA`](VERIFY-DEFINITIONS-2.md#def-fanchar-spa), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANELEM.cl`](VERIFY-DEFINITIONS-2.md#def-fanelem-cl), [`FANCHAR.IsUp`](VERIFY-DEFINITIONS-2.md#def-fanchar-isup), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.IsDn`](VERIFY-DEFINITIONS-2.md#def-fanchar-isdn), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fanelem-gram"></a>
**`FANELEM.GRAM`** (line 80). Section 4.4 (row 706): `2 - Γ` is the Gram matrix of the simple roots (with `⟨α, α⟩ = 2`), and it is positive definite.

```lean
def FANELEM.GRAM : Prop :=
∀ (B W : Type) [Fintype B] [inst : DecidableEq B] (M : CoxeterMatrix B) [inst_1 : Group W] [Finite W]
  (a : CoxeterSystem M W),
  F16.IsIrreducible M →
    (∀ (i j : B),
        (2 • 1 - FANPERRON.Gam M) i j =
          2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) ∧
      (2 • 1 - FANPERRON.Gam M).PosDef
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanelem-isatom"></a>
**`FANELEM.IsAtom`** (line 89). `O` is an atom: an orbit of the group `Θ` on the vertices that is a face of `Φ`.

```lean
def FANELEM.IsAtom : {ι : Type} →
  (Θ : Type) → [inst : Group Θ] → [MulAction Θ ι] → Finset (Finset ι) → Finset ι → Prop :=
fun {ι : Type} (Θ : Type) [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)) (O : Finset ι) ↦
  O ∈ Φ ∧ ∃ (v : ι), ↑O = MulAction.orbit Θ v
```

<a id="def-fanelem-orbface"></a>
**`FANELEM.OrbFace`** (line 92). The faces of the orbit complex: the finite sets of atoms with a union that is a face of `Φ`.

```lean
@[reducible] def FANELEM.OrbFace : {ι : Type} →
  [DecidableEq ι] → (Θ : Type) → [inst : Group Θ] → [MulAction Θ ι] → Finset (Finset ι) → Type :=
fun {ι : Type} [DecidableEq ι] (Θ : Type) [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)) ↦
  { A : Finset (Finset ι) // (∀ O ∈ A, FANELEM.IsAtom Θ Φ O) ∧ A.biUnion id ∈ Φ }
```

Uses: [`FANELEM.IsAtom`](VERIFY-DEFINITIONS-2.md#def-fanelem-isatom).

<a id="def-fanelem-invface"></a>
**`FANELEM.InvFace`** (line 95). The `Θ`-invariant faces of `Φ`, ordered by inclusion.

```lean
@[reducible] def FANELEM.InvFace : {ι : Type} →
  [DecidableEq ι] → (Θ : Type) → [inst : Group Θ] → [MulAction Θ ι] → Finset (Finset ι) → Type :=
fun {ι : Type} [DecidableEq ι] (Θ : Type) [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)) ↦
  { c : Finset ι // c ∈ Φ ∧ ∀ (θ : Θ), Finset.image (fun (v : ι) ↦ θ • v) c = c }
```

## File `Library/Steps/Faneqv.lean`

<a id="def-faneqv-dt"></a>
**`FANEQV.dt`** (line 27). The determinant of the restriction of the linear map `f` to a subspace `P` that `f` keeps.

```lean
def FANEQV.dt.{u_1} : {X : Type u_1} →
  [inst : AddCommGroup X] →
    [inst_1 : _root_.Module ℝ X] → (P : Submodule ℝ X) → (f : X →ₗ[ℝ] X) → (∀ y ∈ P, f y ∈ P) → ℝ :=
fun {X : Type u_1} [AddCommGroup X] [_root_.Module ℝ X] (P : Submodule ℝ X) (f : X →ₗ[ℝ] X) (h : ∀ y ∈ P, f y ∈ P) ↦
  LinearMap.det (f.restrict h)
```

## File `Library/Steps/Fanexb.lean`

<a id="def-fanexb-sec"></a>
**`FANEXB.sec`** (line 17). The sector in the plane that is spanned by `ζ^j ω` and `ζ^(j+1) ω`.

```lean
def FANEXB.sec : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B →₀ ℝ) (j : ℤ) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (s : ℝ) (t : ℝ), 0 ≤ s ∧ 0 ≤ t ∧ z = s • FANREAL.zpw χ j (ω, 0) + t • FANREAL.zpw χ (j + 1) (ω, 0)}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw).

<a id="def-fanexb-lab"></a>
**`FANEXB.lab`** (line 61). The almost positive roots of type `A_2` in the order of their times (the column `β(x)` of the table).

```lean
def FANEXB.lab : Fin 5 → Fin 2 →₀ ℝ :=
![-F16.simpleRoot 0, F16.simpleRoot 1, F16.simpleRoot 0 + F16.simpleRoot 1, F16.simpleRoot 0, -F16.simpleRoot 1]
```

Uses: [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanexb-dcol"></a>
**`FANEXB.dcol`** (line 65). The column `d_x` of the table.

```lean
def FANEXB.dcol : Fin 5 → Fin 2 →₀ ℝ :=
![F16.simpleRoot 0, F16.simpleRoot 0 + F16.simpleRoot 1, F16.simpleRoot 1, -F16.simpleRoot 0,
  -F16.simpleRoot 0 - F16.simpleRoot 1]
```

Uses: [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanexb-lcol"></a>
**`FANEXB.lcol`** (line 69). The column `l_x` of the table, for the weights `w 0 = ω_1`, `w 1 = ω_2` of the printed text.

```lean
def FANEXB.lcol : (Fin 2 → Fin 2 →₀ ℝ) → Fin 5 → Fin 2 →₀ ℝ :=
fun (w : Fin 2 → Fin 2 →₀ ℝ) ↦ ![w 0, w 1, w 1 - w 0, -w 0, -w 1]
```

<a id="def-fanexb-node"></a>
**`FANEXB.node`** (line 72). The node of the place in each row.

```lean
def FANEXB.node : Fin 5 → Fin 2 :=
![0, 1, 0, 1, 0]
```

## File `Library/Steps/Fanexch.lean`

<a id="def-fanexch-exch"></a>
**`FANEXCH.EXCH`** (line 24). The exchange lemma for one coloured group and one `m`: `N` is the set of all lifts of `n - 1` pairwise compatible `m`-labels, `f b` is the next complement `b_1`, and `g e` is `c_e`.

```lean
def FANEXCH.EXCH : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  ∀ (N : Set (ℤ × B)),
    VIII11M.IsPC χ st m N →
      {x : ℤ × B | x ∈ N ∧ 0 ≤ x.1 ∧ x.1 < VIII11M.Lp χ m}.ncard + 1 = Fintype.card B →
        ∃ (f : ℤ × B → ℤ × B),
          (∀ (b : ℤ × B),
              VIII11C.Cpl χ (VIII11J.om M) st m N b →
                (∃ (g : ℤ × B →₀ ℝ),
                    FIVEFLIPS.IsNext χ st m N b (f b) 1 g ∧
                      (FUSSPL.dv χ b + FUSSPL.dv χ (f b) = g.sum fun (e : ℤ × B) (c : ℝ) ↦ c • FUSSPL.dv χ e) ∧
                        ∀ (e : ℤ × B), 0 ≤ g e) ∧
                  ∀ (q : ℤ × B), VIII11C.Cpl χ (VIII11J.om M) st m N q → b.1 ≤ q.1 → q.1 ≤ (f b).1 → q = b ∨ q = f b) ∧
            Set.BijOn f {b : ℤ × B | VIII11C.Cpl χ (VIII11J.om M) st m N b}
              {b : ℤ × B | VIII11C.Cpl χ (VIII11J.om M) st m N b}
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11C.Cpl`](VERIFY-DEFINITIONS-3.md#def-viii11c-cpl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11J.om`](VERIFY-DEFINITIONS-3.md#def-viii11j-om), [`VIII11M.IsPC`](VERIFY-DEFINITIONS.md#def-viii11m-ispc), [`FIVEFLIPS.IsNext`](VERIFY-DEFINITIONS-2.md#def-fiveflips-isnext).

## File `Library/Steps/Fanfix.lean`

<a id="def-fanfix-maps"></a>
**`FANFIX.maps`** (line 13). The vertex maps of a group that acts on the vertices.

```lean
def FANFIX.maps : (Θ ι : Type) → [inst : Group Θ] → [MulAction Θ ι] → Set (ι → ι) :=
fun (Θ ι : Type) [Group Θ] [MulAction Θ ι] ↦ Set.range fun (θ : Θ) (v : ι) ↦ θ • v
```

## File `Library/Steps/Fangapa.lean`

<a id="def-fangapa-linz"></a>
**`FANGAPA.linZ`** (line 17). The real linear maps (6.2) of `V ⊕ iV` for `k ∈ ℤ`: for `p = (k, false, w)` the map `z ↦ ζ^(2k) w z`, for `p = (k, true, w)` the map `z ↦ ζ^(2k) w (conj z)`; `ζ = exp(iπ/(h+2))`, so `ζ^(2k) = exp(2πik/(h+2))`.

```lean
def FANGAPA.linZ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × Bool × W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℤ × Bool × W) ↦
  ROTCM.rotL B (2 * Real.pi * ↑p.1 / (↑χ.order + 2)) ∘ₗ
    if p.2.1 = true then F74.sigmaW cs p.2.2
    else
      ((F16.CoxeterSystem.geometricRepresentation cs) p.2.2).prodMap
        ((F16.CoxeterSystem.geometricRepresentation cs) p.2.2)
```

Uses: [`F74.sigmaW`](VERIFY-DEFINITIONS-2.md#def-f74-sigmaw), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapa-isind"></a>
**`FANGAPA.IsInd`** (line 24). `T` is the map of the vertices of `CPF(W)` that the map (6.2) with the triple `p` induces on the copy `b` (`false`: the first copy, `true`: the second copy): `T v` is a vertex and `ρ_ν(T v)` is the image of `ρ_ν(v)`, for each vertex `v`.

```lean
def FANGAPA.IsInd : (Q : F18.CoxFactor) →
  ((Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) → ℤ × Bool × Q.G → Bool → (F16.CPFVtx Q.B → F16.CPFVtx Q.B) → Prop :=
fun (Q : F18.CoxFactor) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (p : ℤ × Bool × Q.G) (b : Bool)
    (T : F16.CPFVtx Q.B → F16.CPFVtx Q.B) ↦
  ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
    T v ∈ F16.verts (F16.cpf Q.cs Q.chi) ∧
      F74.xiRay Q.chi k { half := b, vtx := T v } = (FANGAPA.linZ Q.chi p) (F74.xiRay Q.chi k { half := b, vtx := v })
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANGAPA.linZ`](VERIFY-DEFINITIONS-2.md#def-fangapa-linz), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapa-fixuz"></a>
**`FANGAPA.fixUZ`** (line 29). The space `U` of the points `z = y + iy'` with `y, y' ∈ Y` that every map (6.2) with a triple in `H` fixes.

```lean
def FANGAPA.fixUZ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Set (ℤ × Bool × W) → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × Bool × W)) ↦
  Y.prod Y ⊓ ⨅ p ∈ H, (FANGAPA.linZ χ p - 1).ker
```

Uses: [`FANGAPA.linZ`](VERIFY-DEFINITIONS-2.md#def-fangapa-linz), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fangapa-isactz"></a>
**`FANGAPA.IsActZ`** (line 71). The pair of maps `T` of the vertices of `CPF(W)` is the action of `z ↦ ζ^j g conj(z)` on the two copies, `ζ = exp(iπ/(h+2))`, `j ∈ ℤ`: `T ρ_ν(v) = ρ_ν(T_ν v)`.

```lean
def FANGAPA.IsActZ : (Q : F18.CoxFactor) →
  ((Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) →
    ((Q.B →₀ ℝ) ≃ₗ[ℝ] Q.B →₀ ℝ) → ℤ → (Bool → F16.CPFVtx Q.B → F16.CPFVtx Q.B) → Prop :=
fun (Q : F18.CoxFactor) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] Q.B →₀ ℝ) (j : ℤ)
    (T : Bool → F16.CPFVtx Q.B → F16.CPFVtx Q.B) ↦
  ∀ (b : Bool),
    ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
      T b v ∈ F16.verts (F16.cpf Q.cs Q.chi) ∧
        (SGX.cL g (Real.pi * ↑j / (↑Q.chi.order + 2))) (F74.xiRay Q.chi k { half := b, vtx := v }) =
          F74.xiRay Q.chi k { half := b, vtx := T b v }
```

Uses: [`SGX.cL`](VERIFY-DEFINITIONS-3.md#def-sgx-cl), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapa-isgamz"></a>
**`FANGAPA.IsGamZ`** (line 123). `T` is the action on the copy `b` of the real linear map of `V ⊗ ℂ` that is `z ↦ ζ_i^(j i) g z` (`c i = false`) or `z ↦ ζ_i^(j i) g conj(z)` (`c i = true`) on the part `V_i ⊗ ℂ` of the component `i`, `ζ_i = exp(iπ/(h_i + 2))`, `j i ∈ ℤ`: it maps the vertex `v` of the component `i` to a vertex `v'` of the component `π i`, and `ρ(v')` is the image of `ρ(v)`.

```lean
def FANGAPA.IsGamZ : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} →
        {χ : F16.Bicolouring cs} →
          (D : L85Cyc.Blocks cs χ) →
            ((a : D.A) → ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))) →
              ((B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) →
                Equiv.Perm ((a : D.A) × D.J a) →
                  ((a : D.A) × D.J a → Bool) → ((a : D.A) × D.J a → ℤ) → Bool → (F16.CPFVtx B → F16.CPFVtx B) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    (D : L85Cyc.Blocks cs χ) (k : (a : D.A) → ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2)))
    (g : (B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) (π : Equiv.Perm ((a : D.A) × D.J a)) (c : (a : D.A) × D.J a → Bool)
    (j : (a : D.A) × D.J a → ℤ) (b : Bool) (T : F16.CPFVtx B → F16.CPFVtx B) ↦
  ∀ (i : (a : D.A) × D.J a),
    ∀ v ∈ F16.verts (F16.cpf (D.Q i.fst).cs (D.Q i.fst).chi),
      ∃ v' ∈ F16.verts (F16.cpf (D.Q (π i).fst).cs (D.Q (π i).fst).chi),
        T (D.emb i.fst i.snd v) = D.emb (π i).fst (π i).snd v' ∧
          SGX.rayD D k b (π i) v' =
            (SGX.tL (c i) g (Real.pi * ↑(j i) / (↑(D.Q i.fst).chi.order + 2))) (SGX.rayD D k b i v)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`SGX.tL`](VERIFY-DEFINITIONS-3.md#def-sgx-tl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`L85Cyc.Blocks.emb`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks-emb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`SGX.rayD`](VERIFY-DEFINITIONS-3.md#def-sgx-rayd), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapa-isnorm"></a>
**`FANGAPA.IsNorm`** (line 169). `g W g⁻¹ = W` for a linear automorphism `g` of `V` that keeps the invariant form: `g` is an isometry that normalises `W`.

```lean
def FANGAPA.IsNorm : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ((B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g : (B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) ↦
  (∀ (x y : B →₀ ℝ), ((F16.CoxeterMatrix.geometricForm M) (g x)) (g y) = ((F16.CoxeterMatrix.geometricForm M) x) y) ∧
    ∀ (w : W),
      ∃ (w' : W),
        ∀ (y : B →₀ ℝ),
          g (((F16.CoxeterSystem.geometricRepresentation cs) w) y) =
            ((F16.CoxeterSystem.geometricRepresentation cs) w') (g y)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-fangapa-crd"></a>
**`FANGAPA.crd`** (line 237). The coordinates of a vector of `V` in type `A₃`, as a vector `(z_1, z_2, z_3, z_4) ∈ ℝ⁴` with `z_1 + z_2 + z_3 + z_4 = 0`: the simple roots go to `e_1 - e_2`, `e_2 - e_3`, `e_3 - e_4` (the coordinates `1, 2, 3, 4` of the print are `0, 1, 2, 3` here).

```lean
def FANGAPA.crd : (Fin 3 →₀ ℝ) → Fin 4 → ℝ :=
fun (v : Fin 3 →₀ ℝ) ↦ ![v 0, v 1 - v 0, v 2 - v 1, -v 2]
```

<a id="def-fangapa-conee"></a>
**`FANGAPA.coneE`** (line 241). The cone in `V` that is spanned by the vectors `e_B`, `B ∈ S`, for a set `S` of sets of coordinates.

```lean
def FANGAPA.coneE : Finset (Finset (Fin 4)) → Set ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) :=
fun (S : Finset (Finset (Fin 4))) ↦
  {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
    ∃ (a : Finset (Fin 4) → ℝ), (∀ B ∈ S, 0 ≤ a B) ∧ z = (∑ B ∈ S, a B • REFLX.eB B, 0)}
```

Uses: [`REFLX.eB`](VERIFY-DEFINITIONS-3.md#def-reflx-eb).

## File `Library/Steps/Fangapb.lean`

<a id="def-fangapb-ey"></a>
**`FANGAPB.EY`** (line 36). `E = { z ∈ Y ⊗ ℂ : w z = exp(-2πi j/(h + 2)) z for all (j, w) ∈ H }`.

```lean
def FANGAPB.EY : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  Submodule.baseChange ℂ Y ⊓ FANGAPB.EH χ H
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANGAPB.EH`](VERIFY-DEFINITIONS.md#def-fangapb-eh).

<a id="def-fangapb-thz"></a>
**`FANGAPB.thZ`** (line 39). `θ z = ζ^(2j) w z` on `V_ℂ`, for `p = (j, w)`.

```lean
def FANGAPB.thZ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × W → ROTHOM.VC B →ₗ[ℂ] ROTHOM.VC B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℤ × W) ↦
  ROTHOM.zeta χ ^ (2 * p.1) • LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2)
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`ROTHOM.zeta`](VERIFY-DEFINITIONS.md#def-rothom-zeta), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fangapb-isflat"></a>
**`FANGAPB.IsFlat`** (line 47). A flat: an intersection of reflection hyperplanes (`fixSet cs D` is the intersection of the spaces `ker(t - 1)`, `t ∈ D`); `D = ∅` gives `V`.

```lean
def FANGAPB.IsFlat : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  ∃ (D : Set W), (∀ t ∈ D, cs.IsReflection t) ∧ Y = ROTCM.fixSet cs D
```

Uses: [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset).

<a id="def-fangapb-kh"></a>
**`FANGAPB.KH`** (line 58). `Orb_Θ(CPF(W)_Y)` for the group `Θ = Θ_H`; `CPF(W)_Y` is `cpfOn Q.cs Q.chi Y`, the complex of the faces with all vertices `[x; y]`, `y ∈ Y`.

```lean
def FANGAPB.KH : (Q : F18.CoxFactor) →
  Submodule ℝ (Q.B →₀ ℝ) → Set (ℤ × Q.G) → Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B))) :=
fun (Q : F18.CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) (H : Set (ℤ × Q.G)) ↦
  ROTCM.orbitS (ROTCM.cpfOn Q.cs Q.chi Y) (FANGAPB.Th Q.chi H)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`FANGAPB.Th`](VERIFY-DEFINITIONS.md#def-fangapb-th).

<a id="def-fangapb-wc"></a>
**`FANGAPB.Wc`** (line 65). The irreducible component `W_k` of `W_τ`, as a subgroup of `W`.

```lean
def FANGAPB.Wc : (Q : F18.CoxFactor) → (pres : F18.ParaPres Q.B Q.G) → Fin pres.r → Subgroup Q.G :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (k : Fin pres.r) ↦ (pres.iota k).range
```

Uses: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-fangapb-vc"></a>
**`FANGAPB.Vc`** (line 68). `V_k ⊆ V`, the span of the simple roots `y α_i` of `W_k`.

```lean
def FANGAPB.Vc : (Q : F18.CoxFactor) → (pres : F18.ParaPres Q.B Q.G) → Fin pres.r → Submodule ℝ (Q.B →₀ ℝ) :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (k : Fin pres.r) ↦
  Submodule.span ℝ
    (Set.range fun (i : (pres.Q k).B) ↦
      ((F16.CoxeterSystem.geometricRepresentation Q.cs) pres.y) (F16.simpleRoot (pres.e k i)))
```

Uses: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fangapb-dl"></a>
**`FANGAPB.dl`** (line 72). `δ_k = dim_ℂ { z ∈ V_k ⊗ ℂ : θ^r z = z }`, `θ z = ζ^(2j) u z`, `p = (j, u)`.

```lean
def FANGAPB.dl : (Q : F18.CoxFactor) → (pres : F18.ParaPres Q.B Q.G) → ℤ × Q.G → ℕ → Fin pres.r → ℕ :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (p : ℤ × Q.G) (r : ℕ) (k : Fin pres.r) ↦
  Module.finrank ℂ ↥(Submodule.baseChange ℂ (FANGAPB.Vc Q pres k) ⊓ (FANGAPB.thZ Q.chi p ^ r - 1).ker)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`FANGAPB.thZ`](VERIFY-DEFINITIONS-2.md#def-fangapb-thz), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`FANGAPB.Vc`](VERIFY-DEFINITIONS-2.md#def-fangapb-vc).

<a id="def-fangapb-top"></a>
**`FANGAPB.Top`** (line 78). A complex `K` is pure of dimension `d` and Cohen-Macaulay over `ℤ`, its reduced homology in degree `d` is free of finite rank `n`, and it is zero in all other degrees.

```lean
def FANGAPB.Top : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℤ → ℕ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℤ) (n : ℕ) ↦
  F1.IsPure K ∧
    F1.dim K = d ∧
      F1.IsCM K ∧
        (Module.Free ℤ (F1.homology K d) ∧ Module.Finite ℤ (F1.homology K d) ∧ Module.finrank ℤ (F1.homology K d) = n) ∧
          ∀ (i : ℤ), i ≠ d → Subsingleton (F1.homology K i)
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-fangapb-maps"></a>
**`FANGAPB.MAPS`** (line 87). `(1, 1)` gives `R`, `(0, w)` gives `w`; `(j, w) ↦ R^j ∘ w` is multiplicative, and `R^(h+2) = 1`.

```lean
def FANGAPB.MAPS : Prop :=
∀ (Q : F18.CoxFactor),
  (∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
      FANGAPB.rowZ Q.chi (1, 1) v = F16.Rx Q.chi v ∧
        (∀ (w : Q.G), FANGAPB.rowZ Q.chi (0, w) v = F16.act Q.cs w v) ∧
          (∀ (p q : ℤ × Q.G),
              FANGAPB.rowZ Q.chi q v ∈ F16.verts (F16.cpf Q.cs Q.chi) ∧
                FANGAPB.rowZ Q.chi (p.1 + q.1, p.2 * q.2) v = FANGAPB.rowZ Q.chi p (FANGAPB.rowZ Q.chi q v)) ∧
            ∀ (j k : ℤ) (w : Q.G), FANGAPB.rowZ Q.chi (j + k * (↑Q.chi.order + 2), w) v = FANGAPB.rowZ Q.chi (j, w) v) ∧
    ((∀ (ω : Q.B → Q.B →₀ ℝ),
          F74.IsFundamentalWeights Q.M ω →
            ∀ (st : Q.B → Q.B),
              FANJOIN.IsStar Q.cs st →
                ∀ (x : ℤ × Q.B),
                  FANPLACE.Pl Q.chi x →
                    ∀ (g : Q.G) (y : Q.B →₀ ℝ),
                      y = ((F16.CoxeterSystem.geometricRepresentation Q.cs) g) (FANPLACE.ll Q.chi ω x) →
                        ∀ (j : ℤ) (w : Q.G),
                          FANGAPB.rowZ Q.chi (j, w) (FANJOIN.cl Q.chi st x y) =
                            FANJOIN.cl Q.chi st (x.1 + 2 * j, x.2)
                              (((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y)) ∧
        ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
          F74.IsDecoration Q.cs Q.chi k →
            ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
              ∀ (b : Bool) (p : ℤ × Q.G),
                (ROTHOM.thE Q.B).symm (F74.xiRay Q.chi k { half := b, vtx := FANGAPB.rowZ Q.chi p v }) =
                  (FANGAPB.thZ Q.chi p) ((ROTHOM.thE Q.B).symm (F74.xiRay Q.chi k { half := b, vtx := v }))) ∧
      (∀ (p : ℤ × Q.G), (FANGAPB.thZ Q.chi p - 1).ker = FANGAPB.Eig Q.chi p) ∧
        ∀ (Y : Submodule ℝ (Q.B →₀ ℝ)) (H : Set (ℤ × Q.G)),
          (∀ (a : Finset (F16.CPFVtx Q.B)),
              a ∈ ROTCM.atomsS (ROTCM.cpfOn Q.cs Q.chi Y) (FANGAPB.Th Q.chi H) ↔
                a ∈ ROTCM.cpfOn Q.cs Q.chi Y ∧
                  ∃ v ∈ a, ∀ (x : F16.CPFVtx Q.B), x ∈ a ↔ ∃ T ∈ FANGAPB.Th Q.chi H, x = T v) ∧
            FANGAPB.KH Q Y H = ROTCM.orbitS (ROTCM.cpfOn Q.cs Q.chi Y) (FANGAPB.rowZ Q.chi '' H)
```

Uses: [`ROTCM.atomsS`](VERIFY-DEFINITIONS.md#def-rotcm-atomss), [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANGAPB.thZ`](VERIFY-DEFINITIONS-2.md#def-fangapb-thz), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FANGAPB.KH`](VERIFY-DEFINITIONS-2.md#def-fangapb-kh), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`ROTHOM.thE`](VERIFY-DEFINITIONS-3.md#def-rothom-the), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`FANGAPB.Th`](VERIFY-DEFINITIONS.md#def-fangapb-th), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapb-fixw"></a>
**`FANGAPB.FIXW`** (line 257). the elements of `W` that fix each `ω_i`, `i ∉ J`, form the group `W_J` (the scale of the weights is not used).

```lean
def FANGAPB.FIXW : Prop :=
∀ (Q : F18.CoxFactor) (ω : Q.B → Q.B →₀ ℝ),
  F74.IsFundamentalWeights Q.M ω →
    ∀ (J : Set Q.B),
      {w : Q.G | ∀ i ∉ J, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) (ω i) = ω i} = ↑(F16.parabolic Q.cs J)
```

Uses: [`F16.parabolic`](VERIFY-DEFINITIONS-2.md#def-f16-parabolic), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/Steps/Fangapbx.lean`

<a id="def-fangapbx-qa"></a>
**`FANGAPBX.QA`** (line 20). the group of type `A_3` with its system and its colours, as one object.

```lean
@[reducible] def FANGAPBX.QA : (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) →
  F16.Bicolouring cs → F18.CoxFactor :=
fun (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs) ↦
  { B := Fin 3, instFintype := Fin.fintype 3, instDecEq := instDecidableEqFin 3, M := CoxeterMatrix.A 3,
    G := Equiv.Perm (Fin 4), instGroup := Equiv.Perm.permGroup, instFinite := FANGAPBX.QA._proof_1, cs := cs, chi := χ,
    irr := FANGAPBX.QA._proof_2 }
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fangapbx-tr0"></a>
**`FANGAPBX.Tr0`** (line 126). the vertex map `T` of a complex `K` induces a map on `H~_0(K; ℤ)`, and the trace of this map is `t`.

```lean
def FANGAPBX.Tr0 : {V : Type} → [LinearOrder V] → Finset (Finset V) → (V → V) → ℤ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (T : V → V) (t : ℤ) ↦
  (∃ (φ : F1.homology K 0 →ₗ[ℤ] F1.homology K 0), ROTHOM.IndZ K 0 T φ) ∧
    ∀ (φ : F1.homology K 0 →ₗ[ℤ] F1.homology K 0), ROTHOM.IndZ K 0 T φ → (LinearMap.trace ℤ (F1.homology K 0)) φ = t
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`ROTHOM.IndZ`](VERIFY-DEFINITIONS.md#def-rothom-indz), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

## File `Library/Steps/Fangapc.lean`

<a id="def-fangapc-length"></a>
**`FANGAPC.LENGTH`** (line 23). `Fix(xy) ⊇ Fix(x) ∩ Fix(y)` and `ℓ(xy) ≤ ℓ(x) + ℓ(y)`; `ℓ(x⁻¹) = ℓ(x)`; `ℓ` is constant on the conjugacy classes; if `x ≼ y ≼ v`, then `x ≼ v`; `x ≼ v` is equivalent to `ℓ(v x⁻¹) + ℓ(x) = ℓ(v)`.

```lean
def FANGAPC.LENGTH : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  (∀ (x y : W),
      FUSSLEM.Fx cs x ⊓ FUSSLEM.Fx cs y ≤ FUSSLEM.Fx cs (x * y) ∧
        FUSSLEM.ell cs (x * y) ≤ FUSSLEM.ell cs x + FUSSLEM.ell cs y) ∧
    (∀ (x : W), FUSSLEM.ell cs x⁻¹ = FUSSLEM.ell cs x) ∧
      (∀ (x y : W), IsConj x y → FUSSLEM.ell cs x = FUSSLEM.ell cs y) ∧
        (∀ (x y v : W), FUSSLEM.Le cs x y → FUSSLEM.Le cs y v → FUSSLEM.Le cs x v) ∧
          ∀ (x v : W), FUSSLEM.Le cs x v ↔ FUSSLEM.ell cs (v * x⁻¹) + FUSSLEM.ell cs x = FUSSLEM.ell cs v
```

Uses: [`FUSSLEM.Le`](VERIFY-DEFINITIONS-2.md#def-fusslem-le), [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell), [`FUSSLEM.Fx`](VERIFY-DEFINITIONS-2.md#def-fusslem-fx).

<a id="def-fangapc-move"></a>
**`FANGAPC.MOVE`** (line 33). Let `v = x_1 ⋯ x_r` and `ℓ(v) = ∑ ℓ(x_i)`.

```lean
def FANGAPC.MOVE : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W) (r : ℕ) (x : Fin r → W) (v : W),
  v = (List.ofFn x).prod →
    FUSSLEM.ell cs v = ∑ i : Fin r, FUSSLEM.ell cs (x i) →
      (∀ (i : Fin r), FUSSLEM.Le cs (x i) v) ∧
        ∀ (i j : Fin r),
          i < j →
            (∃ (x' : Fin r → W),
                (∀ (k : Fin r), IsConj (x k) (x' k)) ∧
                  ∃ (v' : W),
                    v' = (List.map x' (List.filter (fun (k : Fin r) ↦ decide (k ≠ i ∧ k ≠ j)) (List.finRange r))).prod ∧
                      v = x i * x j * v' ∧
                        FUSSLEM.ell cs v' + FUSSLEM.ell cs (x i) + FUSSLEM.ell cs (x j) = FUSSLEM.ell cs v) ∧
              FUSSLEM.Le cs (x i * x j) v ∧ FUSSLEM.ell cs (x i * x j) = FUSSLEM.ell cs (x i) + FUSSLEM.ell cs (x j)
```

Uses: [`FUSSLEM.Le`](VERIFY-DEFINITIONS-2.md#def-fusslem-le), [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell).

<a id="def-fangapc-slices"></a>
**`FANGAPC.SLICES`** (line 45). Display (11.25) with the sentence before it: `d_(x[1]) = -d_x` and `d_(x⁺) = γ d_x`, `x⁺ = (t + 2, i)`; `𝒯_(t+h) = 𝒯_t` and `𝒯_(t+2) = γ 𝒯_t γ⁻¹` for each `t ∈ ℤ`.

```lean
def FANGAPC.SLICES : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃! st : B → B, FUSSLEM.IsStar χ st) ∧
        (∀ (st : B → B),
            FUSSLEM.IsStar χ st →
              ∀ (x : ℤ × B),
                FUSSPL.IsPl χ x →
                  (FUSSPL.IsPl χ (FUSSPL.up χ st x) ∧ FUSSPL.dv χ (FUSSPL.up χ st x) = -FUSSPL.dv χ x) ∧
                    FUSSPL.IsPl χ (x.1 + 2, x.2) ∧
                      FUSSPL.dv χ (x.1 + 2, x.2) =
                        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSLEM.gam χ)) (FUSSPL.dv χ x)) ∧
          ∀ (t : ℤ),
            FUSSLEM.TT χ (t + ↑χ.order) = FUSSLEM.TT χ t ∧
              ↑(FUSSLEM.TT χ (t + 2)) = (fun (s : W) ↦ FUSSLEM.gam χ * s * (FUSSLEM.gam χ)⁻¹) '' ↑(FUSSLEM.TT χ t)
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSPL.up`](VERIFY-DEFINITIONS-2.md#def-fusspl-up), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSLEM.gam`](VERIFY-DEFINITIONS-2.md#def-fusslem-gam), [`FUSSLEM.TT`](VERIFY-DEFINITIONS-2.md#def-fusslem-tt), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fangapc-labelsets"></a>
**`FANGAPC.LABELSETS`** (line 55). `B_t ⊆ 𝒯_t`; a place is determined by its time and its reflection; the sets `B_t` determine `B` (two sets of `m`-labels with the same `B_t` for all `t` are equal); `B_(t+L) = γ B_t γ⁻¹` for each `t ∈ ℤ`.

```lean
def FANGAPC.LABELSETS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (x x' : ℤ × B), FUSSPL.IsPl χ x → FUSSPL.IsPl χ x' → x.1 = x'.1 → FUSSLEM.sx χ x = FUSSLEM.sx χ x' → x = x') ∧
        ∀ (m : ℕ),
          1 ≤ m →
            ∀ (st : B → B),
              FUSSLEM.IsStar χ st →
                (∀ (S : Set (ℤ × B)), FUSSLEM.IsLab χ st m S → ∀ (t : ℤ), FUSSLEM.slot χ S t ⊆ FUSSLEM.TT χ t) ∧
                  (∀ (S S' : Set (ℤ × B)),
                      FUSSLEM.IsLab χ st m S →
                        FUSSLEM.IsLab χ st m S' → (∀ (t : ℤ), FUSSLEM.slot χ S t = FUSSLEM.slot χ S' t) → S = S') ∧
                    ∀ (S : Set (ℤ × B)),
                      FUSSLEM.IsLab χ st m S →
                        ∀ (t : ℤ),
                          ↑(FUSSLEM.slot χ S (t + FUSSLEM.LL χ m)) =
                            (fun (s : W) ↦ FUSSLEM.gam χ * s * (FUSSLEM.gam χ)⁻¹) '' ↑(FUSSLEM.slot χ S t)
```

Uses: [`FUSSLEM.slot`](VERIFY-DEFINITIONS-2.md#def-fusslem-slot), [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSLEM.IsLab`](VERIFY-DEFINITIONS-2.md#def-fusslem-islab), [`FUSSLEM.sx`](VERIFY-DEFINITIONS-2.md#def-fusslem-sx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSLEM.LL`](VERIFY-DEFINITIONS-2.md#def-fusslem-ll), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSLEM.gam`](VERIFY-DEFINITIONS-2.md#def-fusslem-gam), [`FUSSLEM.TT`](VERIFY-DEFINITIONS-2.md#def-fusslem-tt).

<a id="def-fangapc-park"></a>
**`FANGAPC.Park`** (line 71). `Park_c(N)`: the tuples `(C; v_0, …, v_N)` with `v_0 v_1 ⋯ v_N = c`, `∑ ℓ(v_i) = n` and `C = gP` a coset, `g ∈ W`, of the group `P` of the elements of `W` that fix `Fix(v_0)` pointwise.

```lean
def FANGAPC.Park : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (N : ℕ) → Set (Set W × (Fin (N + 1) → W)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : W) (N : ℕ) ↦
  {p : Set W × (Fin (N + 1) → W) |
    (List.ofFn p.2).prod = c ∧
      ∑ i : Fin (N + 1), FUSSLEM.ell cs (p.2 i) = Fintype.card B ∧
        ∃ (g : W),
          p.1 =
            {x : W |
              ∃ (u : W),
                (∀ v ∈ FUSSLEM.Fx cs (p.2 0), ((F16.CoxeterSystem.geometricRepresentation cs) u) v = v) ∧ x = g * u}}
```

Uses: [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSLEM.Fx`](VERIFY-DEFINITIONS-2.md#def-fusslem-fx).

<a id="def-fangapc-act"></a>
**`FANGAPC.act`** (line 76). `w (C; v_0, …, v_N) = (wC; v_0, …, v_N)`.

```lean
def FANGAPC.act : {W : Type} → [Group W] → W → {N : ℕ} → Set W × (Fin (N + 1) → W) → Set W × (Fin (N + 1) → W) :=
fun {W : Type} [Group W] (w : W) {N : ℕ} (p : Set W × (Fin (N + 1) → W)) ↦ ({x : W | ∃ y ∈ p.1, x = w * y}, p.2)
```

<a id="def-fangapc-kappa"></a>
**`FANGAPC.KAPPA`** (line 81). `κ(C; v_0, …, v_N) = (C b⁻¹; b v_0 b⁻¹, b, v_1, …, v_(N-1))` with `b = c v_N c⁻¹`.

```lean
def FANGAPC.KAPPA : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W) (c : W) (N : ℕ),
  1 ≤ N →
    (∀ (p : Set W × (Fin (N + 1) → W)) (b : W),
        b = c * p.2 (Fin.last N) * c⁻¹ →
          (VI1STEP.parkGen c p).1 = {x : W | ∃ y ∈ p.1, x = y * b⁻¹} ∧
            ∀ (i : Fin (N + 1)),
              (↑i = 0 → (VI1STEP.parkGen c p).2 i = b * p.2 0 * b⁻¹) ∧
                (↑i = 1 → (VI1STEP.parkGen c p).2 i = b) ∧
                  ∀ (j : Fin (N + 1)), 1 ≤ ↑j → ↑i = ↑j + 1 → (VI1STEP.parkGen c p).2 i = p.2 j) ∧
      ∀ p ∈ FANGAPC.Park cs c N,
        VI1STEP.parkGen c p ∈ FANGAPC.Park cs c N ∧
          ∀ (w : W),
            FANGAPC.act w p ∈ FANGAPC.Park cs c N ∧
              VI1STEP.parkGen c (FANGAPC.act w p) = FANGAPC.act w (VI1STEP.parkGen c p)
```

Uses: [`VI1STEP.parkGen`](VERIFY-DEFINITIONS-3.md#def-vi1step-parkgen), [`FANGAPC.Park`](VERIFY-DEFINITIONS-2.md#def-fangapc-park), [`FANGAPC.act`](VERIFY-DEFINITIONS-2.md#def-fangapc-act).

<a id="def-fangapc-linkdet"></a>
**`FANGAPC.LINKDET`** (line 92). Let `A` be a facet over the `m`-cluster `C`, and let `A₁` and `A₂` be facets over one `m`-cluster `D`.

```lean
def FANGAPC.LINKDET : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (st : B → B),
          FUSSLEM.IsStar χ st →
            ∀ (C D : Set (ℤ × B)),
              VIII11M.IsCl χ st m C →
                VIII11M.IsCl χ st m D →
                  ∀ (A A₁ A₂ : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                    (∃ (g : W) (s : ℤ), A = VIII11M.fac χ st m C g s) →
                      (∃ (g : W) (s : ℤ), A₁ = VIII11M.fac χ st m D g s) →
                        (∃ (g : W) (s : ℤ), A₂ = VIII11M.fac χ st m D g s) →
                          VIII11M.Linked χ st m A A₁ → VIII11M.Linked χ st m A A₂ → A₁ = A₂
```

Uses: [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`VIII11M.fac`](VERIFY-DEFINITIONS.md#def-viii11m-fac).

## File `Library/Steps/Fanind.lean`

<a id="def-fanind-lin"></a>
**`FANIND.lin`** (line 20). The real linear maps (6.2) of `V ⊕ iV`: for `p = (k, false, w)` the map `z ↦ ζ^(2k) w z`, for `p = (k, true, w)` the map `z ↦ ζ^(2k) w (conj z)`; `ζ^2 = exp(2πi/(h+2))`.

```lean
def FANIND.lin : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ × Bool × W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℕ × Bool × W) ↦
  ROTCM.rotL B (2 * Real.pi * ↑p.1 / (↑χ.order + 2)) ∘ₗ
    if p.2.1 = true then F74.sigmaW cs p.2.2
    else
      ((F16.CoxeterSystem.geometricRepresentation cs) p.2.2).prodMap
        ((F16.CoxeterSystem.geometricRepresentation cs) p.2.2)
```

Uses: [`F74.sigmaW`](VERIFY-DEFINITIONS-2.md#def-f74-sigmaw), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanind-cop"></a>
**`FANIND.cop`** (line 26). The map of the vertices of `CPF(W)` that `lin p` induces on the copy `b` (`false` is the first copy, `true` the second): `R^k w` for `p = (k, false, w)`; for `p = (k, true, w)` it is `R^k S_1 w` on the first copy and `R^k S_2 w` on the second (`S_1 = S`, `S_2 = S R`).

```lean
def FANIND.cop : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ × Bool × W → Bool → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℕ × Bool × W) (b : Bool) (v : F16.CPFVtx B) ↦
  (F16.Rx χ)^[p.1]
    (if p.2.1 = true then F16.Tmap χ (if b = true then F16.Refl.SR else F16.Refl.S) p.2.2 v else F16.act cs p.2.2 v)
```

Uses: [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanind-vmap"></a>
**`FANIND.vmap`** (line 31). The map of the vertices of the doubled complex: `cop p b` on the copy `b`.

```lean
def FANIND.vmap : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ × Bool × W → F74.XiVtx B → F74.XiVtx B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℕ × Bool × W) (v : F74.XiVtx B) ↦
  { half := v.half, vtx := FANIND.cop χ p v.half v.vtx }
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FANIND.cop`](VERIFY-DEFINITIONS-2.md#def-fanind-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanind-els"></a>
**`FANIND.els`** (line 34). The elements of `D ⊂ W` as maps `z ↦ g z`.

```lean
def FANIND.els : {W : Type} → Set W → Set (ℕ × Bool × W) :=
fun {W : Type} (D : Set W) ↦ (fun (g : W) ↦ (0, false, g)) '' D
```

<a id="def-fanind-fixu"></a>
**`FANIND.fixU`** (line 37). The space `U` of the points of `Y ⊕ iY` that every map of `H` fixes, for the subspace `Y` of the fixed points of `D`.

```lean
def FANIND.fixU : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → Set W → Set (ℕ × Bool × W) → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (D : Set W) (H : Set (ℕ × Bool × W)) ↦
  (ROTCM.fixSet cs D).prod (ROTCM.fixSet cs D) ⊓ ⨅ p ∈ H, (FANIND.lin χ p - 1).ker
```

Uses: [`FANIND.lin`](VERIFY-DEFINITIONS-2.md#def-fanind-lin), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanind-tr"></a>
**`FANIND.TR`** (line 41). The orbit complex of the doubled complex under the maps of `D` and of `H`.

```lean
def FANIND.TR : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        [DecidableEq B] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                (B → B →₀ ℝ) →
                  ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
                    Set W → Set (ℕ × Bool × W) → Finset (Finset (F16.AtomOf (F74.XiVtx B))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (D : Set W)
    (H : Set (ℕ × Bool × W)) ↦
  ROTCM.orbitS (F74.Xi cs χ ω k) (FANIND.vmap χ '' (FANIND.els D ∪ H))
```

Uses: [`FANIND.els`](VERIFY-DEFINITIONS-2.md#def-fanind-els), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANIND.vmap`](VERIFY-DEFINITIONS-2.md#def-fanind-vmap), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanind-sqfix"></a>
**`FANIND.sqFix`** (line 46). `w² - 1` cut to `Y`: the space `Y ∩ ker(w² - 1)`.

```lean
def FANIND.sqFix : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set W → W → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (D : Set W) (w : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) w * (F16.CoxeterSystem.geometricRepresentation cs) w - 1).ker ⊓
    ROTCM.fixSet cs D
```

Uses: [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fanind-ky"></a>
**`FANIND.KY`** (line 50). `K_ν`: the orbit complex of `S_1 w` (`F = S`) or `S_2 w` (`F = SR`) on the part of `CPF(W)` over `Y`.

```lean
def FANIND.KY : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        [DecidableEq B] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → Set W → F16.Refl → W → Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (D : Set W) (F : F16.Refl) (w : W) ↦
  F16.orbitC (ROTCM.cpfOn cs χ (ROTCM.fixSet cs D)) (F16.Tmap χ F w)
```

Uses: [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-fanind-lift2"></a>
**`FANIND.lift2`** (line 332). 

```lean
def FANIND.lift2 : {B : Type} → (Bool → F16.CPFVtx B → F16.CPFVtx B) → F74.XiVtx B → F74.XiVtx B :=
fun {B : Type} (T : Bool → F16.CPFVtx B → F16.CPFVtx B) (v : F74.XiVtx B) ↦ { half := v.half, vtx := T v.half v.vtx }
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

## File `Library/Steps/Fanjoin.lean`

<a id="def-fanjoin-isstar"></a>
**`FANJOIN.IsStar`** (line 21). `st` is the permutation `i ↦ i*` of the nodes: `w₀ α_i = -α_{i*}`.

```lean
def FANJOIN.IsStar : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B → B) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (st : B → B) ↦
  ∀ (i : B),
    ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
      -F16.simpleRoot (st i)
```

Uses: [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanjoin-bt"></a>
**`FANJOIN.bt`** (line 25). The vector `β(x) = c_0 d_x` of a place `x`.

```lean
def FANJOIN.bt : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANPLACE.dd χ x)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fanjoin-shf"></a>
**`FANJOIN.shf`** (line 29). The power `σ^m` of the shift `σ(t, i) = (t + h + 2, i*)`: as `i = i`, the node is `i` for even `m` and `i*` for odd `m`.

```lean
def FANJOIN.shf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℤ) (x : ℤ × B) ↦
  (x.1 + m * (↑χ.order + 2), if m % 2 = 0 then x.2 else st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanjoin-num"></a>
**`FANJOIN.num`** (line 33). The number `m` with `x = σ^m x₀`, where `x₀` is the lift of the label of `x` with `0 ≤ t ≤ h + 1`.

```lean
def FANJOIN.num : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → ℤ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  x.1 / (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanjoin-lab"></a>
**`FANJOIN.lab`** (line 36). The almost positive root of the label of the place `x`: `β(x₀)` for the lift `x₀` of the label of `x` with `0 ≤ t ≤ h + 1`.

```lean
def FANJOIN.lab : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) ↦
  FANJOIN.bt χ (FANJOIN.shf χ st (-FANJOIN.num χ x) x)
```

Uses: [`FANJOIN.num`](VERIFY-DEFINITIONS-2.md#def-fanjoin-num), [`FANJOIN.shf`](VERIFY-DEFINITIONS-2.md#def-fanjoin-shf), [`FANJOIN.bt`](VERIFY-DEFINITIONS-2.md#def-fanjoin-bt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanjoin-cl"></a>
**`FANJOIN.cl`** (line 39). The class `[x; y]` as a pair (almost positive root, vector).

```lean
def FANJOIN.cl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → (B →₀ ℝ) → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) (y : B →₀ ℝ) ↦
  { root := FANJOIN.lab χ st x, pt := (-1) ^ FANJOIN.num χ x • y }
```

Uses: [`FANJOIN.num`](VERIFY-DEFINITIONS-2.md#def-fanjoin-num), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANJOIN.lab`](VERIFY-DEFINITIONS-2.md#def-fanjoin-lab).

<a id="def-fanjoin-lamb"></a>
**`FANJOIN.lamb`** (line 43). The linear map `λ` with `α_i ↦ -ω_i` for `i ∈ I_0` and `α_j ↦ ω_j` for `j ∈ I_1` (`(1/2) • ω i` is the printed weight `ω_i`).

```lean
def FANJOIN.lamb : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) ↦
  Finsupp.linearCombination ℝ fun (i : B) ↦ if χ.colour i = false then -((1 / 2) • ω i) else (1 / 2) • ω i
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanjoin-isposition"></a>
**`FANJOIN.IsPosition`** (line 47). `p` is the position on the almost positive roots: `p(-α_i) = 0` for `i ∈ I_0`, `p(-α_j) = h + 1` for `j ∈ I_1`, and `p(b) = s` for `b = c_1 c_0 c_1 ⋯ α_i` with `s - 1` factors, `1 ≤ s ≤ h`, `i ∈ I_s`.

```lean
def FANJOIN.IsPosition : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ((B →₀ ℝ) → ℤ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : (B →₀ ℝ) → ℤ) ↦
  (∀ (i : B), χ.colour i = false → p (-F16.simpleRoot i) = 0) ∧
    (∀ (j : B), χ.colour j = true → p (-F16.simpleRoot j) = ↑χ.order + 1) ∧
      ∀ (s : ℕ),
        1 ≤ s →
          s ≤ χ.order →
            ∀ (i : B),
              χ.colour i = decide (s % 2 = 1) →
                p
                    (((F16.CoxeterSystem.geometricRepresentation cs) (F7.altProd (χ.prod true) (χ.prod false) (s - 1)))
                      (F16.simpleRoot i)) =
                  ↑s
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F7.altProd`](VERIFY-DEFINITIONS-2.md#def-f7-altprod), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanjoin-isfz"></a>
**`FANJOIN.IsFZ`** (line 54). `C` is the compatibility relation of Fomin and Zelevinsky for two different almost positive roots:

```lean
def FANJOIN.IsFZ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B →₀ ℝ) → (B →₀ ℝ) → Prop) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (C : (B →₀ ℝ) → (B →₀ ℝ) → Prop) ↦
  (∀ (e : Bool), ∀ a ∈ F16.aPos cs, ∀ b ∈ F16.aPos cs, a ≠ b → (C (F49.tauC χ e a) (F49.tauC χ e b) ↔ C a b)) ∧
    ∀ (i : B), ∀ b ∈ F16.aPos cs, b ≠ -F16.simpleRoot i → (C (-F16.simpleRoot i) b ↔ b i = 0)
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F49.tauC`](VERIFY-DEFINITIONS-2.md#def-f49-tauc), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fanjoin-zy"></a>
**`FANJOIN.zy`** (line 59). The vector `ζ^m y` of `V ⊕ iV` for a real vector `y`, `ζ = exp(iπ/(h+2))`.

```lean
def FANJOIN.zy : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℤ)
    (y : B →₀ ℝ) ↦
  FANREAL.zpw χ m (y, 0)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw).

## File `Library/Steps/Fanlinkd.lean`

<a id="def-fanlinkd-iscomps"></a>
**`FANLINKD.IsComps`** (line 22). the map `e j` puts the diagram of `P_j` into the diagram of `W`, with the numbers `m` and the colours of `W`; different nodes go to different nodes; there is no edge between two different parts (`M = 2`); and the parts cover all nodes but `i`.

```lean
def FANLINKD.IsComps : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} →
        F16.Bicolouring cs → B → {r : ℕ} → (Q : Fin r → F18.CoxFactor) → ((j : Fin r) → (Q j).B → B) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) {r : ℕ}
    (Q : Fin r → F18.CoxFactor) (e : (j : Fin r) → (Q j).B → B) ↦
  (∀ (j : Fin r) (a a' : (Q j).B), (Q j).M.M a a' = M.M (e j a) (e j a')) ∧
    (∀ (j : Fin r) (a : (Q j).B), (Q j).chi.colour a = χ.colour (e j a)) ∧
      (Function.Injective fun (p : (j : Fin r) × (Q j).B) ↦ e p.fst p.snd) ∧
        (∀ (j j' : Fin r) (a : (Q j).B) (a' : (Q j').B), j ≠ j' → M.M (e j a) (e j' a') = 2) ∧
          ∀ (b : B), b ≠ i ↔ ∃ (j : Fin r) (a : (Q j).B), e j a = b
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanlinkd-dvtx"></a>
**`FANLINKD.DVtx`** (line 29). The vertices of the join of the complexes `D(P_j)`: the pairs (number `j` of a factor, vertex of `D(P_j)`).

```lean
@[reducible] def FANLINKD.DVtx : {r : ℕ} → (Fin r → F18.CoxFactor) → Type :=
fun {r : ℕ} (Q : Fin r → F18.CoxFactor) ↦ Σₗ (j : Fin r), F74.XiVtx (Q j).B
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-fanlinkd-dj"></a>
**`FANLINKD.DJ`** (line 32). The complex `D(W_J)` for `W_J = P_1 × ... × P_r` with irreducible factors `P_j = Q j`: If `r = 0` (J is empty) it is `{∅}`.

```lean
def FANLINKD.DJ : {r : ℕ} →
  (Q : Fin r → F18.CoxFactor) →
    ((j : Fin r) → (Q j).B → (Q j).B →₀ ℝ) →
      ((j : Fin r) → ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))) → Finset (Finset (FANLINKD.DVtx Q)) :=
fun {r : ℕ} (Q : Fin r → F18.CoxFactor) (ω : (j : Fin r) → (Q j).B → (Q j).B →₀ ℝ)
    (k : (j : Fin r) → ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))) ↦
  F18.joinF fun (j : Fin r) ↦ F74.Xi (Q j).cs (Q j).chi (ω j) (k j)
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F18.joinF`](VERIFY-DEFINITIONS-2.md#def-f18-joinf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANLINKD.DVtx`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-dvtx).

<a id="def-fanlinkd-isdata"></a>
**`FANLINKD.IsData`** (line 37). `ω j` are the fundamental weights and `k j` is a decoration of the factor `P_j`, for each `j`.

```lean
def FANLINKD.IsData : {r : ℕ} →
  (Q : Fin r → F18.CoxFactor) →
    ((j : Fin r) → (Q j).B → (Q j).B →₀ ℝ) → ((j : Fin r) → ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))) → Prop :=
fun {r : ℕ} (Q : Fin r → F18.CoxFactor) (ω : (j : Fin r) → (Q j).B → (Q j).B →₀ ℝ)
    (k : (j : Fin r) → ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))) ↦
  ∀ (j : Fin r), F74.IsFundamentalWeights (Q j).M (ω j) ∧ F74.IsDecoration (Q j).cs (Q j).chi (k j)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanlinkd-dact"></a>
**`FANLINKD.dAct`** (line 41). The action of `(u_1, ..., u_r)` on the vertices of `D(W_J)`: `u_j` acts on the part `j`.

```lean
def FANLINKD.dAct : {r : ℕ} →
  (Q : Fin r → F18.CoxFactor) → ((j : Fin r) → (Q j).G) → FANLINKD.DVtx Q → FANLINKD.DVtx Q :=
fun {r : ℕ} (Q : Fin r → F18.CoxFactor) (u : (j : Fin r) → (Q j).G) (x : FANLINKD.DVtx Q) ↦
  toLex ⟨(ofLex x).fst, L90SPH.xiAct (Q (ofLex x).fst).cs (u (ofLex x).fst) (ofLex x).snd⟩
```

Uses: [`L90SPH.xiAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-xiact), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANLINKD.DVtx`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-dvtx).

<a id="def-fanlinkd-two"></a>
**`FANLINKD.two`** (line 45). The two copies of a vertex `v` of `CPF(W)` in `D(W)`.

```lean
def FANLINKD.two : {B : Type} → F16.CPFVtx B → Finset (F74.XiVtx B) :=
fun {B : Type} (v : F16.CPFVtx B) ↦ {{ half := false, vtx := v }, { half := true, vtx := v }}
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx).

<a id="def-fanlinkd-isiso"></a>
**`FANLINKD.IsIso`** (line 48). `Ψ` is an isomorphism from the simplicial complex `X` onto the simplicial complex `Y`: a bijection of the vertices such that a set of vertices of `X` is a face of `X` if and only if its image is a face of `Y`.

```lean
def FANLINKD.IsIso : {V V' : Type} →
  [LinearOrder V] → [LinearOrder V'] → Finset (Finset V) → Finset (Finset V') → (V → V') → Prop :=
fun {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (Ψ : V → V') ↦
  Set.BijOn Ψ ↑(F16.verts X) ↑(F16.verts Y) ∧ ∀ s ⊆ F16.verts X, s ∈ X ↔ Finset.image Ψ s ∈ Y
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-fanlinkd-ispolytopal"></a>
**`FANLINKD.IsPolytopal`** (line 53). `Φ` is the boundary complex of a simplicial convex polytope (of the dimension of its space).

```lean
def FANLINKD.IsPolytopal : {V : Type} → [LinearOrder V] → Finset (Finset V) → Prop :=
fun {V : Type} [LinearOrder V] (Φ : Finset (Finset V)) ↦
  ∃ (X : Type) (x : AddCommGroup X) (x_1 : _root_.Module ℝ X) (_ : FiniteDimensional ℝ X) (φ : V → X) (P : Set X),
    SYMPOLY.IsBoundaryIso Φ φ P
```

Uses: [`SYMPOLY.IsBoundaryIso`](VERIFY-DEFINITIONS-3.md#def-sympoly-isboundaryiso).

## File `Library/Steps/Fanmtr.lean`

<a id="def-fanmtr-nrmy"></a>
**`FANMTR.NrmY`** (line 22). The condition on `g = R^k ∘ u` over the flat `Y`: for each `(j, w) ∈ H` there is `(j', w') ∈ H` with `(R^j ∘ w) ∘ g = g ∘ (R^(j') ∘ w')` on the vertices of `CPF(W)_Y`, the vertices `[x; y]` of `CPF(W)` with `y ∈ Y`.

```lean
def FANMTR.NrmY : (Q : F18.CoxFactor) → Submodule ℝ (Q.B →₀ ℝ) → Set (ℤ × Q.G) → ℤ × Q.G → Prop :=
fun (Q : F18.CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) (H : Set (ℤ × Q.G)) (g : ℤ × Q.G) ↦
  ∀ p ∈ H,
    ∃ p' ∈ H,
      ∀ v ∈ F16.verts (ROTCM.cpfOn Q.cs Q.chi Y),
        FANGAPB.rowZ Q.chi p (FANGAPB.rowZ Q.chi g v) = FANGAPB.rowZ Q.chi g (FANGAPB.rowZ Q.chi p' v)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon).

## File `Library/Steps/Fano3.lean`

<a id="def-fano3-convexat"></a>
**`FANO3.ConvexAt`** (line 22). The function `f_H` is convex: `f (z + z') ≤ f z + f z'`.

```lean
def FANO3.ConvexAt : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) ↦
  ∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
    FANPOLY.LinearOnCones cs χ ω k f ∧
      (∀ (n : ℤ) (g : W) (i : B),
          f ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) = H i) ∧
        FANPOLY.Subadd f
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPOLY.Subadd`](VERIFY-DEFINITIONS.md#def-fanpoly-subadd), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fano3-start"></a>
**`FANO3.START`** (line 26). if the spectral radius of `N(W)` is less than `2`, then `f_H` is convex for at least one vector `H` of heights (`H > 0`, `H = H*`, `N(W) H < 2 H`).

```lean
def FANO3.START : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (N : Matrix B B ℝ) ↦
  spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2 →
    ∃ (H : B → ℝ), FANROWCERT.IsHeight cs ω N H ∧ FANO3.ConvexAt cs χ ω k H
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`FANO3.ConvexAt`](VERIFY-DEFINITIONS-2.md#def-fano3-convexat), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fano3-allpairs"></a>
**`FANO3.AllPairs`** (line 30). The pair sentence at all angles for the heights `H`: two rays at which one `L` of `Q_H` is tight lie in a common cone of the fan.

```lean
def FANO3.AllPairs : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) ↦
  ∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
    FANROWCERT.Below cs χ ω H L →
      ∀ (i j : B) (g g' : W) (n n' : ℤ),
        L ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) = H i →
          L ((VIII93U.zL χ n') (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j))) = H j →
            FANTIGHT.Common cs χ ω k ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i)))
              ((VIII93U.zL χ n') (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j)))
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`FANTIGHT.Common`](VERIFY-DEFINITIONS-2.md#def-fantight-common), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanone.lean`

<a id="def-fanone-atone"></a>
**`FANONE.ATONE`** (line 48). (a) The faces of `CPF^(1)(W)` are the images of the faces of `CPF(W)`, and the vectors `ρ₁(v)`, `ρ₂(v)` are the same in the two models.

```lean
def FANONE.ATONE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ((∀ (b : Bool) (s : Finset (F16.CPFVtx B)),
                  s ∈ F16.cpf cs χ ↔
                    Finset.image (fun (v : F16.CPFVtx B) ↦ (FANONE.one { half := b, vtx := v }).vx) s ∈
                      P1OF.cpfL cs χ 1) ∧
                (∀ f ∈ P1OF.cpfL cs χ 1,
                    ∃ s ∈ F16.cpf cs χ,
                      f = Finset.image (fun (v : F16.CPFVtx B) ↦ (FANONE.one { half := false, vtx := v }).vx) s) ∧
                  ∀ (v : F74.XiVtx B),
                    v.vtx ∈ F16.verts (F16.cpf cs χ) →
                      FUSSRAY.ray χ 1 (FANONE.one v).cp (FANONE.one v).vx = F74.xiRay χ k v) ∧
              (∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                  FANONE.IsFan cs χ 1 Φ ↔
                    Φ = Finset.image (fun (c : Finset (F74.XiVtx B)) ↦ Finset.image FANONE.one c) (F74.Xi cs χ ω k)) ∧
                (∀ (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ))
                    (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                    FANUNIQ.LabFan cs χ 1 r X →
                      {C : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ X, C = F74.coneOf r c} = FANZETA.cones cs χ ω k) ∧
                  ∀ (Φ : Finset (Finset (F74.XiVtx B))),
                    (F74.IsCompleteFan ⊤ (F74.xiRay χ k) Φ ∧
                        ∀ (b : Bool) (s : Finset (F16.CPFVtx B)),
                          Finset.image (F74.XiVtx.mk b) s ∈ Φ ↔ s ∈ F16.cpf cs χ) ↔
                      Φ = F74.Xi cs χ ω k
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANUNIQ.LabFan`](VERIFY-DEFINITIONS-2.md#def-fanuniq-labfan), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANONE.one`](VERIFY-DEFINITIONS.md#def-fanone-one), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanperron.lean`

<a id="def-fanperron-gam"></a>
**`FANPERRON.Gam`** (line 14). The matrix `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j` and `Γ_ii = 0`, for simple roots with `⟨α, α⟩ = 2` (twice the canonical form, in which the roots have the length 1).

```lean
def FANPERRON.Gam : {B : Type} → [DecidableEq B] → CoxeterMatrix B → Matrix B B ℝ :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) ↦
  Matrix.of fun (i j : B) ↦
    if i = j then 0 else -(2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j))
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Fanplace.lean`

<a id="def-fanplace-gam"></a>
**`FANPLACE.gam`** (line 22). The Coxeter element `γ = c_0 c_1`.

```lean
def FANPLACE.gam : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  χ.prod false * χ.prod true
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fanplace-nonneg"></a>
**`FANPLACE.Nonneg`** (line 38). `v ≥ 0` in frame `s`: all coordinates `⟨v, F_s ω_i⟩` are `≥ 0`.

```lean
def FANPLACE.Nonneg : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  ∀ (i : B), 0 ≤ FANPLACE.ip M v (((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ s)) ((1 / 2) • ω i))
```

Uses: [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`FANPLACE.Fs`](VERIFY-DEFINITIONS.md#def-fanplace-fs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fanpoly.lean`

<a id="def-fanpoly-d4"></a>
**`FANPOLY.D4`** (line 47). The Coxeter matrix of type `D_4`: the node `1` is joined to the nodes `0`, `2` and `3`.

```lean
def FANPOLY.D4 : CoxeterMatrix (Fin 4) :=
{ M := !![1, 3, 2, 2; 3, 1, 3, 3; 2, 3, 1, 2; 2, 3, 2, 1], isSymm := FANPOLY.D4._proof_1,
  diagonal := FANPOLY.D4._proof_2, off_diagonal := FANPOLY.D4._proof_3 }
```

## File `Library/Steps/Fanrad.lean`

<a id="def-fanrad-gm"></a>
**`FANRAD.Gm`** (line 429). the matrix `Γ` of the diagram: `Γ_ij = 2 cos (π / m_ij)` for `i ≠ j`, `Γ_ii = 0`.

```lean
def FANRAD.Gm : {B : Type} → [DecidableEq B] → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i j : B) ↦ 2 * F9.cosMatrix M i j
```

Uses: [`F9.cosMatrix`](VERIFY-DEFINITIONS-2.md#def-f9-cosmatrix).

## File `Library/Steps/Fanreal.lean`

<a id="def-fanreal-zpw"></a>
**`FANREAL.zpw`** (line 18). Multiplication by the power `ζ^m` of `ζ = exp(iπ/(h+2))` on `V ⊕ iV` (pairs of a real and an imaginary part), for an integer `m`.

```lean
def FANREAL.zpw : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℤ)
    (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (Real.cos (↑m * (Real.pi / (↑χ.order + 2))) • z.1 - Real.sin (↑m * (Real.pi / (↑χ.order + 2))) • z.2,
    Real.sin (↑m * (Real.pi / (↑χ.order + 2))) • z.1 + Real.cos (↑m * (Real.pi / (↑χ.order + 2))) • z.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanreal-realpart"></a>
**`FANREAL.realPart`** (line 23). The real subspace `V` of `V ⊕ iV`.

```lean
def FANREAL.realPart : (B : Type) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun (B : Type) ↦ {z : (B →₀ ℝ) × (B →₀ ℝ) | z.2 = 0}
```

<a id="def-fanreal-chamberface"></a>
**`FANREAL.chamberFace`** (line 26). The cone of the Coxeter fan in `V` that is spanned by the vectors `w ω_i`, `i ∈ J` (a face of the chamber of `w`).

```lean
def FANREAL.chamberFace : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → (B → B →₀ ℝ) → W → Finset B → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (w : W) (J : Finset B) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (a : B → ℝ),
      (∀ i ∈ J, 0 ≤ a i) ∧ z = (∑ i ∈ J, a i • ((F16.CoxeterSystem.geometricRepresentation cs) w) (ω i), 0)}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fanreal-sectorcone"></a>
**`FANREAL.sectorCone`** (line 30). The cone that is spanned by the vectors `ω_i` and `ζ^(e_i) ω_i`, `i ∈ I`, where `e_i = 1` if `e i = true` and `e_i = -1` if `e i = false`.

```lean
def FANREAL.sectorCone : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → Bool) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (e : B → Bool) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (a : B → ℝ) (b : B → ℝ),
      (∀ (i : B), 0 ≤ a i) ∧
        (∀ (i : B), 0 ≤ b i) ∧
          z = ∑ i : B, (a i • (ω i, 0) + b i • FANREAL.zpw χ (if e i = true then 1 else -1) (ω i, 0))}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw).

## File `Library/Steps/Fanred.lean`

<a id="def-fanred-isret"></a>
**`FANRED.IsRet`** (line 29). `S` is the map of the vertices of `CPF(W)`, `W` irreducible, that `z ↦ ζ^j g z` (`c = false`) or `z ↦ ζ^j g conj(z)` (`c = true`) induces on the copy `ν`: `ρ_ν(S v)` is the image of `ρ_ν(v)`.

```lean
def FANRED.IsRet : (Q : F18.CoxFactor) → (F16.CPFVtx Q.B → F16.CPFVtx Q.B) → Prop :=
fun (Q : F18.CoxFactor) (S : F16.CPFVtx Q.B → F16.CPFVtx Q.B) ↦
  ∃ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
    F74.IsDecoration Q.cs Q.chi k ∧
      ∃ (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] Q.B →₀ ℝ) (e : Bool) (c : Bool) (ν : Bool) (j : ℤ),
        FANGAPA.IsNorm Q.cs g ∧
          SGX.Typ Q g e ∧
            j % 2 = ↑e.toNat ∧
              ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
                S v ∈ F16.verts (F16.cpf Q.cs Q.chi) ∧
                  F74.xiRay Q.chi k { half := ν, vtx := S v } =
                    (SGX.tL c g (Real.pi * ↑j / (↑Q.chi.order + 2))) (F74.xiRay Q.chi k { half := ν, vtx := v })
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANGAPA.IsNorm`](VERIFY-DEFINITIONS-2.md#def-fangapa-isnorm), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`SGX.tL`](VERIFY-DEFINITIONS-3.md#def-sgx-tl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`SGX.Typ`](VERIFY-DEFINITIONS-3.md#def-sgx-typ), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanrest.lean`

<a id="def-fanrest-pos"></a>
**`FANREST.pos`** (line 20). the cone spanned by the roots of the places of `Z`.

```lean
def FANREST.pos : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (ℤ × B) → Set (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (Z : Finset (ℤ × B)) ↦
  {v : B →₀ ℝ | ∃ (e : ℤ × B → ℝ), (∀ z ∈ Z, 0 ≤ e z) ∧ v = ∑ z ∈ Z, e z • FANPLACE.dd χ z}
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fanrho.lean`

<a id="def-fanrho-ta"></a>
**`FANRHO.ta`** (line 37). The angle `τ_x θ`, with `τ_x = t + 1 - (time of x)` and `θ = π/(h+2)`.

```lean
def FANRHO.ta : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℕ × B → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℕ)
    (x : ℕ × B) ↦
  (↑t + 1 - ↑x.1) * VIII93U.ang χ
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII93U.ang`](VERIFY-DEFINITIONS-3.md#def-viii93u-ang).

<a id="def-fanrho-ent"></a>
**`FANRHO.ent`** (line 40). The entry `N_ij` from the carrier `X`, `b` of the node `i` at the time `t`: `[j joined to i] (cos θ Γ_ij - sin θ ∑_(x in X) b_x cot(τ_x θ) ⟨d_(t,j), l_x⟩) + ∑_(x in X, x = (., j)) sin θ b_x / sin(τ_x θ)`, with `Γ_ij = -2 ⟪simpleRoot i, simpleRoot j⟫`.

```lean
def FANRHO.ent : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ → Finset (ℕ × B) → (ℕ × B → ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) ↦
  (if i ≠ j ∧ M.M i j ≠ 2 then
      Real.cos (VIII93U.ang χ) * -(2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) -
        Real.sin (VIII93U.ang χ) *
          ∑ x ∈ X,
            b x * Real.cot (FANRHO.ta χ t x) *
              ((F16.CoxeterMatrix.geometricForm M) (FANRHO.rt cs χ (t, j))) (FANRHO.lv cs χ ω x)
    else 0) +
    ∑ x ∈ X with x.2 = j, Real.sin (VIII93U.ang χ) * b x / Real.sin (FANRHO.ta χ t x)
```

Uses: [`FANRHO.lv`](VERIFY-DEFINITIONS.md#def-fanrho-lv), [`FANRHO.ta`](VERIFY-DEFINITIONS-2.md#def-fanrho-ta), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANRHO.rt`](VERIFY-DEFINITIONS.md#def-fanrho-rt), [`VIII93U.ang`](VERIFY-DEFINITIONS-3.md#def-viii93u-ang).

<a id="def-fanrho-isfanmatrix"></a>
**`FANRHO.IsFanMatrix`** (line 48). `N` is the matrix `N(W)`: for each node `i` and each time `t ≥ h` such that `(t - 1, i)` is a place, the row `i` of `N` comes from a carrier of `i` at the time `t`.

```lean
def FANRHO.IsFanMatrix : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) ↦
  ∀ (i : B) (t : ℕ),
    χ.order ≤ t →
      FANPOLY.bit χ i ≠ t % 2 →
        ∃ (X : Finset (ℕ × B)) (b : ℕ × B → ℝ),
          FANRHO.CarrierAt cs χ ω t i X b ∧ ∀ (j : B), N i j = FANRHO.ent cs χ ω t X b i j
```

Uses: [`FANRHO.CarrierAt`](VERIFY-DEFINITIONS.md#def-fanrho-carrierat), [`FANPOLY.bit`](VERIFY-DEFINITIONS.md#def-fanpoly-bit), [`FANRHO.ent`](VERIFY-DEFINITIONS-2.md#def-fanrho-ent), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanrowcert.lean`

<a id="def-fanrowcert-ray"></a>
**`FANROWCERT.ray`** (line 22). The ray `v(x, k) = ζ^(t_x + k) l_x` of the place `x` and the phase `k`, `ζ = exp(π i/(h+2))`; `V ⊕ iV` is the space of the pairs.

```lean
def FANROWCERT.ray : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ × B → ℤ → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (x : ℕ × B) (k : ℤ) ↦
  (VIII93U.zL χ (↑x.1 + k)) (FANRHO.lv cs χ ω x)
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`FANRHO.lv`](VERIFY-DEFINITIONS.md#def-fanrho-lv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanrowcert-isheight"></a>
**`FANROWCERT.IsHeight`** (line 59). The heights: `h_i > 0`, `h_(i*) = h_i` (`i*` is the node with `ω_(i*)` in the orbit of `-ω_i`), and `N h < 2 h` in each coordinate.

```lean
def FANROWCERT.IsHeight : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B → B →₀ ℝ) → Matrix B B ℝ → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (N : Matrix B B ℝ) (h : B → ℝ) ↦
  (∀ (i : B), 0 < h i) ∧
    (∀ (i i' : B) (g : W), ω i' = -((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i) → h i' = h i) ∧
      ∀ (i : B), N.mulVec h i < 2 * h i
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fanrowcert-below"></a>
**`FANROWCERT.Below`** (line 63). `L` is in `Q_h`: the real linear function `L` is at most `h_i` on each ray `ζ^n g ω_i` of the fan.

```lean
def FANROWCERT.Below : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → B →₀ ℝ) → (B → ℝ) → ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (h : B → ℝ) (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) ↦
  ∀ (n : ℤ) (g : W) (i : B), L ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) ≤ h i
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanrowcert-rayof"></a>
**`FANROWCERT.RayOf`** (line 66). `a` is a ray `ζ^n g ω_i` of the node `i`.

```lean
def FANROWCERT.RayOf : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) → B → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (a : (B →₀ ℝ) × (B →₀ ℝ)) (i : B) ↦
  ∃ (n : ℤ) (g : W), a = (VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanrowcert-excluded"></a>
**`FANROWCERT.Excluded`** (line 69). The pair of rays `(a, b)` is excluded: for no heights `h > 0`, `h = h*`, `N h < 2 h` and no `L` in `Q_h` the two rays are both tight.

```lean
def FANROWCERT.Excluded : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → B →₀ ℝ) → Matrix B B ℝ → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) (a b : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ∀ (h : B → ℝ),
    FANROWCERT.IsHeight cs ω N h →
      ∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
        FANROWCERT.Below cs χ ω h L →
          ∀ (i j : B), FANROWCERT.RayOf cs χ ω a i → FANROWCERT.RayOf cs χ ω b j → ¬(L a = h i ∧ L b = h j)
```

Uses: [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`FANROWCERT.RayOf`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-rayof).

<a id="def-fanrowcert-o1pair"></a>
**`FANROWCERT.O1Pair`** (line 73). places `x = (t, i)`, `b = (t + δ, j)` with `3 ≤ δ ≤ L - 3 = h - 1` and `⟨d_x, l_b⟩ ≠ 0`.

```lean
def FANROWCERT.O1Pair : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ × B → ℕ × B → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (x b : ℕ × B) (δ : ℕ) ↦
  FANPOLY.bit χ x.2 = x.1 % 2 ∧
    FANPOLY.bit χ b.2 = b.1 % 2 ∧
      b.1 = x.1 + δ ∧
        3 ≤ δ ∧ δ + 1 ≤ χ.order ∧ ((F16.CoxeterMatrix.geometricForm M) (FANRHO.rt cs χ x)) (FANRHO.lv cs χ ω b) ≠ 0
```

Uses: [`FANRHO.lv`](VERIFY-DEFINITIONS.md#def-fanrho-lv), [`FANPOLY.bit`](VERIFY-DEFINITIONS.md#def-fanpoly-bit), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FANRHO.rt`](VERIFY-DEFINITIONS.md#def-fanrho-rt), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanrowcert-o1"></a>
**`FANROWCERT.O1`** (line 77). 

```lean
def FANROWCERT.O1 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) ↦
  ∀ (x b : ℕ × B) (δ : ℕ),
    FANROWCERT.O1Pair cs χ ω x b δ →
      FANROWCERT.Excluded cs χ ω N (FANROWCERT.ray cs χ ω x 0) (FANROWCERT.ray cs χ ω b 0)
```

Uses: [`FANROWCERT.ray`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-ray), [`FANROWCERT.Excluded`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-excluded), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.O1Pair`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-o1pair).

## File `Library/Steps/Fanrs.lean`

<a id="def-fanrs-isaut"></a>
**`FANRS.IsAut`** (line 16). `f` is an automorphism of the complex `X`: it permutes the vertices, and a set `A` of vertices is a face if and only if its image is a face.

```lean
def FANRS.IsAut : {B : Type} → Finset (Finset (F16.CPFVtx B)) → (F16.CPFVtx B → F16.CPFVtx B) → Prop :=
fun {B : Type} (X : Finset (Finset (F16.CPFVtx B))) (f : F16.CPFVtx B → F16.CPFVtx B) ↦
  Set.BijOn f ↑(F16.verts X) ↑(F16.verts X) ∧ ∀ A ⊆ F16.verts X, A ∈ X ↔ Finset.image f A ∈ X
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder).

## File `Library/Steps/Fansphere.lean`

<a id="def-fansphere-fanpt"></a>
**`FANSPHERE.fanPt`** (line 12). The point of the fan with the barycentric coordinates `t`: the sum of the `t a • ρ a` (a finite sum: `t` has finite support on a finite complex).

```lean
def FANSPHERE.fanPt : {U ι : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → (ι → U) → (ι → ℝ) → U :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] (ρ : ι → U) (t : ι → ℝ) ↦ ∑ᶠ (a : ι), t a • ρ a
```

<a id="def-fansphere-isradial"></a>
**`FANSPHERE.IsRadial`** (line 15). E ≃ N`: the point with the coordinates `t` goes to `L p / ‖L p‖`, `p = ∑ t a • ρ a`.`.

```lean
def FANSPHERE.IsRadial : {U ι N : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [inst_2 : NormedAddCommGroup N] →
        [inst_3 : NormedSpace ℝ N] →
          {E : Submodule ℝ U} →
            (ι → U) →
              (Φ : Finset (Finset ι)) → (↥E ≃ₗ[ℝ] N) → ↑(P5C511S.Realization Φ) ≃ₜ ↑(Metric.sphere 0 1) → Prop :=
fun {U ι N : Type} [AddCommGroup U] [_root_.Module ℝ U] [NormedAddCommGroup N] [NormedSpace ℝ N] {E : Submodule ℝ U}
    (ρ : ι → U) (Φ : Finset (Finset ι)) (L : ↥E ≃ₗ[ℝ] N) (e : ↑(P5C511S.Realization Φ) ≃ₜ ↑(Metric.sphere 0 1)) ↦
  ∀ (t : ↑(P5C511S.Realization Φ)),
    ∃ (h : FANSPHERE.fanPt ρ ↑t ∈ E), ↑(e t) = ‖L ⟨FANSPHERE.fanPt ρ ↑t, h⟩‖⁻¹ • L ⟨FANSPHERE.fanPt ρ ↑t, h⟩
```

Uses: [`FANSPHERE.fanPt`](VERIFY-DEFINITIONS-2.md#def-fansphere-fanpt), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization).

## File `Library/Steps/Fanthm2.lean`

<a id="def-fanthm2-mid"></a>
**`FANTHM2.Mid`** (line 23). if a linear function `L` of `Q_H` is tight at two rays `ζ^n g ω_i`, `ζ^(n+d) g' ω_j` with `3 ≤ d ≤ h - 1`, the two rays lie in a common cone of the fan.

```lean
def FANTHM2.Mid : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) ↦
  ∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
    FANROWCERT.Below cs χ ω H L →
      ∀ (i j : B) (g g' : W) (n : ℤ) (d : ℕ),
        3 ≤ d →
          d + 1 ≤ χ.order →
            L ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) = H i →
              L ((VIII93U.zL χ (n + ↑d)) (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j))) = H j →
                FANTIGHT.Common cs χ ω k ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i)))
                  ((VIII93U.zL χ (n + ↑d)) (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j)))
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`FANTIGHT.Common`](VERIFY-DEFINITIONS-2.md#def-fantight-common), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanthm2-pts"></a>
**`FANTHM2.Pts`** (line 29). The vectors `ζ^n g ω_i / H_i`.

```lean
def FANTHM2.Pts : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → ℝ) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (H : B → ℝ) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (n : ℤ) (g : W) (i : B),
      z = (H i)⁻¹ • (VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))}
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fanthm2-convexheight"></a>
**`FANTHM2.ConvexHeight`** (line 33). `H` is a strictly convex height, and the fan is polytopal by `H`: there is a function `f` that is linear on each cone of the fan, has the value `H_i` at each vector `ζ^n g ω_i`, and is strictly convex; the fan is the normal fan of the polytope `Q_H` (the linear functions that are at most `H_i` at each `ζ^n g ω_i`; `f` bounds each of them), and it is the fan of the faces of the polytope `{f ≤ 1}`, which is the convex hull of the finitely many vectors `ζ^n g ω_i / H_i` and contains a positive multiple of each vector.

```lean
def FANTHM2.ConvexHeight : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) ↦
  ∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
    FANPOLY.LinearOnCones cs χ ω k f ∧
      (∀ (n : ℤ) (g : W) (i : B),
          f ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) = H i) ∧
        FANPOLY.StrictlyConvex cs χ ω k f ∧
          FANPOLY.IsNormalFanOf cs χ ω k {L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ | FANROWCERT.Below cs χ ω H L} ∧
            (∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
                FANROWCERT.Below cs χ ω H L → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), L z ≤ f z) ∧
              (FANTHM2.Pts cs χ ω H).Finite ∧
                {z : (B →₀ ℝ) × (B →₀ ℝ) | f z ≤ 1} = (convexHull ℝ) (FANTHM2.Pts cs χ ω H) ∧
                  (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), ∃ (t : ℝ), 0 < t ∧ f (t • z) ≤ 1) ∧
                    FANPOLY.IsFaceFanOf cs χ ω k {z : (B →₀ ℝ) × (B →₀ ℝ) | f z ≤ 1}
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANTHM2.Pts`](VERIFY-DEFINITIONS-2.md#def-fanthm2-pts), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fanthm3.lean`

<a id="def-fanthm3-isa3"></a>
**`FANTHM3.IsA3`** (line 252). 

```lean
structure FANTHM3.IsA3 {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (a b c : B) : Prop
number of parameters: 6
fields:
  FANTHM3.IsA3.all : ∀ (x : B), x = a ∨ x = b ∨ x = c
  FANTHM3.IsA3.ne : a ≠ c
  FANTHM3.IsA3.ab : FANRAD.Gm M a b = 1
  FANTHM3.IsA3.bc : FANRAD.Gm M b c = 1
  FANTHM3.IsA3.ac : FANRAD.Gm M a c = 0
constructor:
  FANTHM3.IsA3.mk {B : Type} [DecidableEq B] {M : CoxeterMatrix B} {a b c : B} (all : ∀ (x : B), x = a ∨ x = b ∨ x = c)
    (ne : a ≠ c) (ab : FANRAD.Gm M a b = 1) (bc : FANRAD.Gm M b c = 1) (ac : FANRAD.Gm M a c = 0) : FANTHM3.IsA3 M a b c
```

Uses: [`FANRAD.Gm`](VERIFY-DEFINITIONS-2.md#def-fanrad-gm).

<a id="def-fanthm3-isa4"></a>
**`FANTHM3.IsA4`** (line 259). 

```lean
structure FANTHM3.IsA4 {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (a b c d : B) : Prop
number of parameters: 7
fields:
  FANTHM3.IsA4.all : ∀ (x : B), x = a ∨ x = b ∨ x = c ∨ x = d
  FANTHM3.IsA4.nac : a ≠ c
  FANTHM3.IsA4.nad : a ≠ d
  FANTHM3.IsA4.nbd : b ≠ d
  FANTHM3.IsA4.ab : FANRAD.Gm M a b = 1
  FANTHM3.IsA4.bc : FANRAD.Gm M b c = 1
  FANTHM3.IsA4.cd : FANRAD.Gm M c d = 1
  FANTHM3.IsA4.ac : FANRAD.Gm M a c = 0
  FANTHM3.IsA4.ad : FANRAD.Gm M a d = 0
  FANTHM3.IsA4.bd : FANRAD.Gm M b d = 0
constructor:
  FANTHM3.IsA4.mk {B : Type} [DecidableEq B] {M : CoxeterMatrix B} {a b c d : B}
    (all : ∀ (x : B), x = a ∨ x = b ∨ x = c ∨ x = d) (nac : a ≠ c) (nad : a ≠ d) (nbd : b ≠ d)
    (ab : FANRAD.Gm M a b = 1) (bc : FANRAD.Gm M b c = 1) (cd : FANRAD.Gm M c d = 1) (ac : FANRAD.Gm M a c = 0)
    (ad : FANRAD.Gm M a d = 0) (bd : FANRAD.Gm M b d = 0) : FANTHM3.IsA4 M a b c d
```

Uses: [`FANRAD.Gm`](VERIFY-DEFINITIONS-2.md#def-fanrad-gm).

<a id="def-fanthm3-isb3"></a>
**`FANTHM3.IsB3`** (line 271). 

```lean
structure FANTHM3.IsB3 {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (a b c : B) : Prop
number of parameters: 6
fields:
  FANTHM3.IsB3.all : ∀ (x : B), x = a ∨ x = b ∨ x = c
  FANTHM3.IsB3.ne : a ≠ c
  FANTHM3.IsB3.ab : FANRAD.Gm M a b = 1
  FANTHM3.IsB3.bc : FANRAD.Gm M b c = √2
  FANTHM3.IsB3.ac : FANRAD.Gm M a c = 0
constructor:
  FANTHM3.IsB3.mk {B : Type} [DecidableEq B] {M : CoxeterMatrix B} {a b c : B} (all : ∀ (x : B), x = a ∨ x = b ∨ x = c)
    (ne : a ≠ c) (ab : FANRAD.Gm M a b = 1) (bc : FANRAD.Gm M b c = √2) (ac : FANRAD.Gm M a c = 0) :
    FANTHM3.IsB3 M a b c
```

Uses: [`FANRAD.Gm`](VERIFY-DEFINITIONS-2.md#def-fanrad-gm).

## File `Library/Steps/Fantight.lean`

<a id="def-fantight-common"></a>
**`FANTIGHT.Common`** (line 19). two vectors lie in a common cone of the fan.

```lean
def FANTIGHT.Common : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ∃ K ∈ FANZETA.cones cs χ ω k, z ∈ K ∧ z' ∈ K
```

Uses: [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fantight-flagged"></a>
**`FANTIGHT.Flagged`** (line 23). each two elements of `Z` are rays of the fan in a common cone.

```lean
def FANTIGHT.Flagged : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Finset (F74.XiVtx B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (Z : Finset (F74.XiVtx B)) ↦
  ∀ v ∈ Z, ∀ v' ∈ Z, {v, v'} ∈ F74.Xi cs χ ω k
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fantight-paircond"></a>
**`FANTIGHT.PairCond`** (line 27). for each linear function that is at most `h` on the rays, each two rays with equality are in a common cone.

```lean
def FANTIGHT.PairCond : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (F74.XiVtx B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (h : F74.XiVtx B → ℝ) ↦
  ∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
    (∀ (v : F74.XiVtx B), {v} ∈ F74.Xi cs χ ω k → L (F74.xiRay χ k v) ≤ h v) →
      ∀ (v v' : F74.XiVtx B),
        {v} ∈ F74.Xi cs χ ω k →
          {v'} ∈ F74.Xi cs χ ω k → L (F74.xiRay χ k v) = h v → L (F74.xiRay χ k v') = h v' → {v, v'} ∈ F74.Xi cs χ ω k
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fantight-ug"></a>
**`FANTIGHT.Ug`** (line 32). `U_n(Γ)`, with `U_n(2 cos x) = sin((n+1)x) / sin x`; `Γ_ij = 2 cos(π/m_ij)` for `i ≠ j`, and `0` on the diagonal.

```lean
def FANTIGHT.Ug : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℕ → Matrix B B ℝ :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (n : ℕ) ↦
  (Polynomial.aeval (FANPERRON.Gam M)) (Polynomial.Chebyshev.S ℝ ↑n)
```

Uses: [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam).

<a id="def-fantight-sg"></a>
**`FANTIGHT.Sg`** (line 35). `S_p(Γ) = U_0(Γ) + … + U_(p-1)(Γ)`.

```lean
def FANTIGHT.Sg : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℕ → Matrix B B ℝ :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (p : ℕ) ↦ ∑ n ∈ Finset.range p, FANTIGHT.Ug M n
```

Uses: [`FANTIGHT.Ug`](VERIFY-DEFINITIONS-2.md#def-fantight-ug).

<a id="def-fantight-conde"></a>
**`FANTIGHT.CondE`** (line 38). the hypothesis (E): `Γ h < 2 cos(π/(h+2)) h`.

```lean
def FANTIGHT.CondE : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (h : B → ℝ) ↦
  ∀ (i : B), (FANPERRON.Gam M).mulVec h i < 2 * Real.cos (VIII93U.ang χ) * h i
```

Uses: [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII93U.ang`](VERIFY-DEFINITIONS-3.md#def-viii93u-ang).

<a id="def-fantight-hbound"></a>
**`FANTIGHT.HBound`** (line 41). `L` is at most `h_i` on the vectors `ζ^n g ω_i`.

```lean
def FANTIGHT.HBound : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → B →₀ ℝ) → (B → ℝ) → ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (h : B → ℝ) (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) ↦
  ∀ (n : ℤ) (g : W) (i : B), L ((VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) ≤ h i
```

Uses: [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fantight-isexcess"></a>
**`FANTIGHT.IsExcess`** (line 45). `m` is the excess of the vector `v` for the nodes `i`, `j`: `ω_i + ω_j - ν = ∑ m_l α_l`, with `ν` the dominant vector of the orbit of `v` and `α_l = 2 simpleRoot l`.

```lean
def FANTIGHT.IsExcess : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B → B →₀ ℝ) → (B →₀ ℝ) → B → B → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (v : B →₀ ℝ)
    (i j : B) (m : B → ℝ) ↦
  ∃ (w : W),
    ((F16.CoxeterSystem.geometricRepresentation cs) w) v ∈ F9.closedChamber M ∧
      ω i + ω j - ((F16.CoxeterSystem.geometricRepresentation cs) w) v = ∑ l : B, m l • 2 • F16.simpleRoot l
```

Uses: [`F9.closedChamber`](VERIFY-DEFINITIONS-2.md#def-f9-closedchamber), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Fantrans.lean`

<a id="def-fantrans-lists"></a>
**`FANTRANS.Lists`** (line 16). `a` lists a cluster (each label once), with the nodes as index set.

```lean
def FANTRANS.Lists : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) ↦
  Function.Injective a ∧ F74.IsCluster χ (Finset.image a Finset.univ)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster).

<a id="def-fantrans-cox"></a>
**`FANTRANS.cox`** (line 19). The Coxeter element `γ` of the bipartite sequence.

```lean
def FANTRANS.cox : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  χ.prod true * χ.prod false
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fantrans-time"></a>
**`FANTRANS.time`** (line 22). The time of the lift number `m` of the label `a`: the level of `a` plus `m (h + 2)`.

```lean
def FANTRANS.time : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) → ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℤ)
    (a : B →₀ ℝ) ↦
  ↑(HXT41.levIdx χ a) + m * (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fantrans-shift"></a>
**`FANTRANS.shift`** (line 25). The map `(-γ)^m`.

```lean
def FANTRANS.shift : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℤ) ↦
  (-1) ^ m • (F16.CoxeterSystem.geometricRepresentation cs) (FANTRANS.cox χ ^ m)
```

Uses: [`FANTRANS.cox`](VERIFY-DEFINITIONS-2.md#def-fantrans-cox), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fantrunc.lean`

<a id="def-fantrunc-walk"></a>
**`FANTRUNC.walk`** (line 24). `C_{s-k} ⋯ C_{s-2} C_{s-1} v`, a product of `k` factors.

```lean
def FANTRUNC.walk : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → ℕ → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) (x : ℕ) ↦
  Nat.brecOn x (FANTRUNC.walk._f χ a s v)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fantwo.lean`

<a id="def-fantwo-yg"></a>
**`FANTWO.yG`** (line 16). The vector `y^s_C(b)` for the lift number `m` of the label `a' j`: the lift of `a i` in the window of `b` has the number `m + num`, and the coefficients are the column `j` of the window matrix `G`.

```lean
def FANTWO.yG : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℤ → B → ℤ → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) (j : B) (m : ℤ) ↦
  FANCUTF.yv χ a s (fun (i : B) ↦ m + FANCHAR.num χ (a i) (a' j)) fun (i : B) ↦ G i j
```

Uses: [`FANCHAR.num`](VERIFY-DEFINITIONS-2.md#def-fanchar-num), [`FANCUTF.yv`](VERIFY-DEFINITIONS-2.md#def-fancutf-yv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fantwo-istrans"></a>
**`FANTWO.IsTrans`** (line 21). `r` is the transition element `r_s(C, D)`: `r l_b = y^s_C(b)` for all lifts `b` of `D` in `[s, s+h+1]`.

```lean
def FANTWO.IsTrans : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℤ → W → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) (r : W) ↦
  ∀ (j : B) (m : ℤ),
    s ≤ FANCHAR.time χ (a' j) m →
      FANCHAR.time χ (a' j) m ≤ s + ↑χ.order + 1 →
        ((F16.CoxeterSystem.geometricRepresentation cs) r) (FANCHAR.lft χ m (F16.xv χ (a' j))) =
          FANTWO.yG χ a a' G s j m
```

Uses: [`FANTWO.yG`](VERIFY-DEFINITIONS-2.md#def-fantwo-yg), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fantwo-isback"></a>
**`FANTWO.IsBack`** (line 26). `K` is the matrix of the coefficients `K_ba` of the roots of `a` in the lifts of `a'`: the lift of `a' j` in the window `[t_a - 1, t_a + h]` of the root `a i` has the number `-num`.

```lean
def FANTWO.IsBack : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (K : Matrix B B ℝ) ↦
  ∀ (i : B), a i = ∑ j : B, K j i • FANCHAR.lft χ (-FANCHAR.num χ (a i) (a' j)) (a' j)
```

Uses: [`FANCHAR.num`](VERIFY-DEFINITIONS-2.md#def-fanchar-num), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fantwo-gz"></a>
**`FANTWO.Gz`** (line 30). `G(z)`, a matrix of Laurent polynomials.

```lean
def FANTWO.Gz : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Matrix B B (LaurentPolynomial ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  Matrix.of fun (i j : B) ↦ LaurentPolynomial.C (G i j) * LaurentPolynomial.T (FANCHAR.Eab χ a a' i j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

<a id="def-fantwo-kz-prime"></a>
**`FANTWO.Kz'`** (line 34). `K(1/z)`, a matrix of Laurent polynomials.

```lean
def FANTWO.Kz' : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Matrix B B (LaurentPolynomial ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (K : Matrix B B ℝ) ↦
  Matrix.of fun (j i : B) ↦ LaurentPolynomial.C (K j i) * LaurentPolynomial.T (-FANCHAR.Eab χ a a' i j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

## File `Library/Steps/Fanuniq.lean`

<a id="def-fanuniq-labfan"></a>
**`FANUNIQ.LabFan`** (line 23). a complete simplicial fan `X` in `V ⊗ ℂ = V × V` with a ray `r(k, v)` for each vertex `v` of `K = CPF^(m)(W)` in each of two copies (`k = false` is the first copy, `k = true` the second one).

```lean
structure FANUNIQ.LabFan {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (m : ℕ) (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ))
  (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) : Prop
number of parameters: 11
fields:
  FANUNIQ.LabFan.fan : F74.IsCompleteFan ⊤ r X
  FANUNIQ.LabFan.cop : ∀ (b : Bool) (s : Finset (FUSS.FussVtx B)),
      Finset.image (FUSSRED.Cop.mk b) s ∈ X ↔ s ∈ P1OF.cpfL cs χ m
  FANUNIQ.LabFan.setW : ∀ (w : W), ∀ c ∈ X, Finset.image (FUSSRED.lft fun (x : Bool) ↦ R3EVEN.fuAct cs w) c ∈ X
  FANUNIQ.LabFan.setZ : ∀ c ∈ X, Finset.image (FUSSA1.zt χ m) c ∈ X
  FANUNIQ.LabFan.setC : ∀ c ∈ X, Finset.image (FUSSRED.lft (FUSSRED.S12 χ m)) c ∈ X
  FANUNIQ.LabFan.rayW : ∀ (w : W) (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
      a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
        ∃ (k : ℝ), 0 < k ∧ r (FUSSRED.lft (fun (x : Bool) ↦ R3EVEN.fuAct cs w) a) = k • (FUSSRAY.wL cs w) (r a)
  FANUNIQ.LabFan.rayZ : ∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
      a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
        ∃ (k : ℝ), 0 < k ∧ r (FUSSA1.zt χ m a) = k • (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (r a)
  FANUNIQ.LabFan.rayC : ∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
      a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
        ∃ (k : ℝ), 0 < k ∧ r (FUSSRED.lft (FUSSRED.S12 χ m) a) = k • FUSSRAY.cj (r a)
constructor:
  FANUNIQ.LabFan.mk {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)}
    {X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))} (fan : F74.IsCompleteFan ⊤ r X)
    (cop : ∀ (b : Bool) (s : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk b) s ∈ X ↔ s ∈ P1OF.cpfL cs χ m)
    (setW : ∀ (w : W), ∀ c ∈ X, Finset.image (FUSSRED.lft fun (x : Bool) ↦ R3EVEN.fuAct cs w) c ∈ X)
    (setZ : ∀ c ∈ X, Finset.image (FUSSA1.zt χ m) c ∈ X)
    (setC : ∀ c ∈ X, Finset.image (FUSSRED.lft (FUSSRED.S12 χ m)) c ∈ X)
    (rayW :
      ∀ (w : W) (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
        a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
          ∃ (k : ℝ), 0 < k ∧ r (FUSSRED.lft (fun (x : Bool) ↦ R3EVEN.fuAct cs w) a) = k • (FUSSRAY.wL cs w) (r a))
    (rayZ :
      ∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
        a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
          ∃ (k : ℝ), 0 < k ∧ r (FUSSA1.zt χ m a) = k • (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (r a))
    (rayC :
      ∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
        a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
          ∃ (k : ℝ), 0 < k ∧ r (FUSSRED.lft (FUSSRED.S12 χ m) a) = k • FUSSRAY.cj (r a)) :
    FANUNIQ.LabFan cs χ m r X
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`FUSSRED.lft`](VERIFY-DEFINITIONS.md#def-fussred-lft), [`FUSSA1.zt`](VERIFY-DEFINITIONS.md#def-fussa1-zt), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSRED.S12`](VERIFY-DEFINITIONS.md#def-fussred-s12), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`FUSSRAY.wL`](VERIFY-DEFINITIONS.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanuniq-isfanon"></a>
**`FANUNIQ.IsFanOn`** (line 42). `X` is a complete simplicial fan in the space `U` whose rays are the `ρ(v)`, `v` a vertex of `K₁` or of `K₂`, and for which a set of vertices of `K₁` (of `K₂`) spans a cone of `X` if and only if it is a face of `K₁` (of `K₂`).

```lean
def FANUNIQ.IsFanOn : {U : Type} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] →
      {ι : Type} → [LinearOrder ι] → (ι → U) → Finset (Finset ι) → Finset (Finset ι) → Finset (Finset ι) → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type} [LinearOrder ι] (ρ : ι → U)
    (K₁ K₂ X : Finset (Finset ι)) ↦
  F74.IsCompleteFan ⊤ ρ X ∧
    F16.verts X = F16.verts K₁ ∪ F16.verts K₂ ∧
      (∀ s ⊆ F16.verts K₁, s ∈ X ↔ s ∈ K₁) ∧ ∀ s ⊆ F16.verts K₂, s ∈ X ↔ s ∈ K₂
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan).

## File `Library/Steps/Fanweight.lean`

<a id="def-fanweight-ph"></a>
**`FANWEIGHT.ph`** (line 12). `φ(u) = sin(π (u + 1)/(h + 1))`.

```lean
def FANWEIGHT.ph : ℕ → ℝ → ℝ :=
fun (h : ℕ) (u : ℝ) ↦ Real.sin (Real.pi * (u + 1) / (↑h + 1))
```

<a id="def-fanweight-win"></a>
**`FANWEIGHT.Win`** (line 33). The places `x` with `s ≤ t_x ≤ s + h - 1`.

```lean
def FANWEIGHT.Win : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → Finset (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (s : ℤ) ↦
  Finset.filter (FANPLACE.Pl χ) (Finset.Icc s (s + ↑χ.order - 1) ×ˢ Finset.univ)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanweight-exp"></a>
**`FANWEIGHT.Exp`** (line 36). `r = ∑ c_x p_x φ(t_x - s)` for some expression `v = ∑ c_x d_x` with `c_x ≥ 0` and `s ≤ t_x ≤ s + h - 1`.

```lean
def FANWEIGHT.Exp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → ℤ → (B →₀ ℝ) → ℝ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : B → ℝ) (s : ℤ) (v : B →₀ ℝ) (r : ℝ) ↦
  ∃ (c : ℤ × B → ℝ),
    (∀ (x : ℤ × B), 0 ≤ c x) ∧
      v = ∑ x ∈ FANWEIGHT.Win χ s, c x • FANPLACE.dd χ x ∧
        r = ∑ x ∈ FANWEIGHT.Win χ s, c x * (p x.2 * FANWEIGHT.ph χ.order (↑x.1 - ↑s))
```

Uses: [`FANWEIGHT.ph`](VERIFY-DEFINITIONS-2.md#def-fanweight-ph), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANWEIGHT.Win`](VERIFY-DEFINITIONS-2.md#def-fanweight-win), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fanweight-wt"></a>
**`FANWEIGHT.Wt`** (line 40). The weight `W_s(v)`: the smallest of these numbers.

```lean
def FANWEIGHT.Wt : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → ℤ → (B →₀ ℝ) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : B → ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  sInf {r : ℝ | FANWEIGHT.Exp χ p s v r}
```

Uses: [`FANWEIGHT.Exp`](VERIFY-DEFINITIONS-2.md#def-fanweight-exp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fcjoinb.lean`

<a id="def-fcjoinb-lam"></a>
**`FCJOINB.Lam`** (line 63). `Λ_K(x, z)` for `K = CPF(W)`.

```lean
def FCJOINB.Lam : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
                  Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)) →
                    (Finset (F16.CPFVtx B) → ℤ) → (Finset (F16.CPFVtx B) → ℤ) → ℤ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)))
    (x z : Finset (F16.CPFVtx B) → ℤ) ↦
  LINKC.VX (Fintype.card B) β F74.XiVtx.mk (F74.xiRay χ k) (F16.cpf cs χ) (F74.Xi cs χ ω k) x z
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`LINKC.VX`](VERIFY-DEFINITIONS-2.md#def-linkc-vx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`LINKB.xiOrd`](VERIFY-DEFINITIONS-2.md#def-linkb-xiord), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoinb-psh"></a>
**`FCJOINB.psh`** (line 68). `T_* x` for a vertex map `T` of `CPF(W)`.

```lean
def FCJOINB.psh : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (F16.CPFVtx B → F16.CPFVtx B) → (Finset (F16.CPFVtx B) → ℤ) → Finset (F16.CPFVtx B) → ℤ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (T : F16.CPFVtx B → F16.CPFVtx B) (x : Finset (F16.CPFVtx B) → ℤ) ↦
  LINKC.pushX (F16.cpf cs χ) (Fintype.card B) T x
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`LINKC.pushX`](VERIFY-DEFINITIONS-2.md#def-linkc-pushx).

## File `Library/Steps/Fcjoinc.lean`

<a id="def-fcjoinc-ind"></a>
**`FCJOINC.Ind`** (line 52). `θ` is the map `T` on the vertices of `K`.

```lean
def FCJOINC.Ind : {V : Type} →
  [inst : LinearOrder V] → (K : Finset (Finset V)) → (V → V) → Equiv.Perm (VIII1STEP.VS K) → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (T : V → V) (θ : Equiv.Perm (VIII1STEP.VS K)) ↦
  ∀ (v : VIII1STEP.VS K), ↑(θ v) = T ↑v
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs).

<a id="def-fcjoinc-orb1"></a>
**`FCJOINC.Orb1`** (line 55). the orbit complex of the group that `θ` generates.

```lean
def FCJOINC.Orb1 : {V : Type} →
  [inst : LinearOrder V] → (K : Finset (Finset V)) → Equiv.Perm (VIII1STEP.VS K) → Finset (Finset (F16.AtomOf V)) :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (θ : Equiv.Perm (VIII1STEP.VS K)) ↦
  VIII1STEP.OrbG K (Subgroup.zpowers θ)
```

Uses: [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs).

## File `Library/Steps/Fcjoind.lean`

<a id="def-fcjoind-zc"></a>
**`FCJOIND.Zc`** (line 21). the cycles `x = ∑_σ x_σ σ` of dimension `s - 1`, `σ` in the facets of `K`.

```lean
@[reducible] def FCJOIND.Zc : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → Type :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (s : ℕ) ↦ ↥(F1.bd K (↑s - 1) (↑s - 2)).ker
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-fcjoind-cnt"></a>
**`FCJOIND.cnt`** (line 24). the printed signed count, for a point `q`.

```lean
def FCJOIND.cnt : {U V : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [inst_2 : LinearOrder V] →
        {s : ℕ} →
          Module.Basis (Fin (s + s)) ℝ U →
            (Lex (Bool × V) → U) → (K : Finset (Finset V)) → U → FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ :=
fun {U V : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder V] {s : ℕ} (β : Module.Basis (Fin (s + s)) ℝ U)
    (ρ : Lex (Bool × V) → U) (K : Finset (Finset V)) (q : U) (x z : FCJOIND.Zc K s) ↦
  (-1) ^ s *
    ∑ σ ∈ LINKC.topX K s,
      ∑ τ ∈ LINKC.topX K s,
        if LINKG.Hit s ρ q (Finset.image (LINKC.mkL false) σ) (Finset.image (LINKC.mkL true) τ) then
          LINKG.sgJ β ρ (Finset.image (LINKC.mkL false) σ) (Finset.image (LINKC.mkL true) τ) * LINKC.ex (↑x) σ *
            LINKC.ex (↑z) τ
        else 0
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`FCJOIND.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoind-zc), [`LINKC.ex`](VERIFY-DEFINITIONS-2.md#def-linkc-ex), [`LINKG.sgJ`](VERIFY-DEFINITIONS-2.md#def-linkg-sgj), [`LINKG.Hit`](VERIFY-DEFINITIONS-2.md#def-linkg-hit), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-fcjoind-genpos"></a>
**`FCJOIND.GenPos`** (line 29). `q` is in general position: it is in no space spanned by fewer than `2 s` of the vectors `ρ_ν(O)`.

```lean
def FCJOIND.GenPos : {U V : Type} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] → [LinearOrder V] → ℕ → (Lex (Bool × V) → U) → Finset (Finset V) → U → Prop :=
fun {U V : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder V] (s : ℕ) (ρ : Lex (Bool × V) → U)
    (K : Finset (Finset V)) (q : U) ↦
  LINKG.Gen s ρ (LINKC.AX LINKC.mkL K false ∪ LINKC.AX LINKC.mkL K true) q
```

Uses: [`LINKC.AX`](VERIFY-DEFINITIONS-2.md#def-linkc-ax), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`LINKG.Gen`](VERIFY-DEFINITIONS-2.md#def-linkg-gen).

<a id="def-fcjoind-islk"></a>
**`FCJOIND.IsLk`** (line 32). `Λ` is the linking number: the signed count for each point in general position.

```lean
def FCJOIND.IsLk : {U V : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [inst_2 : LinearOrder V] →
        {s : ℕ} →
          Module.Basis (Fin (s + s)) ℝ U →
            (Lex (Bool × V) → U) → (K : Finset (Finset V)) → (FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ) → Prop :=
fun {U V : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder V] {s : ℕ} (β : Module.Basis (Fin (s + s)) ℝ U)
    (ρ : Lex (Bool × V) → U) (K : Finset (Finset V)) (Λ : FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ) ↦
  ∀ (x z : FCJOIND.Zc K s) (q : U), FCJOIND.GenPos s ρ K q → Λ x z = FCJOIND.cnt β ρ K q x z
```

Uses: [`FCJOIND.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoind-zc), [`FCJOIND.cnt`](VERIFY-DEFINITIONS-2.md#def-fcjoind-cnt), [`FCJOIND.GenPos`](VERIFY-DEFINITIONS-2.md#def-fcjoind-genpos).

<a id="def-fcjoind-kp"></a>
**`FCJOIND.KP`** (line 45). `K = Orb_{Θ_H}(CPF(W)_Y)`.

```lean
def FCJOIND.KP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  VIII1STEP.OrbG (ROTCM.cpfOn cs χ Y) (VIII1STEP.ThetaH χ Y H)
```

Uses: [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.ThetaH`](VERIFY-DEFINITIONS-3.md#def-viii1step-thetah), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon).

<a id="def-fcjoind-er"></a>
**`FCJOIND.ER`** (line 48). `E` as a real space: the pairs `(x, y)` with `x + i y ∈ E`.

```lean
def FCJOIND.ER : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  Submodule.comap (VIII1STEP.cx (B →₀ ℝ)) (Submodule.restrictScalars ℝ (VIII1STEP.eigE χ Y H))
```

Uses: [`VIII1STEP.cx`](VERIFY-DEFINITIONS-3.md#def-viii1step-cx), [`VIII1STEP.eigE`](VERIFY-DEFINITIONS-3.md#def-viii1step-eige), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fcjoind-rhop"></a>
**`FCJOIND.rhoP`** (line 51). the vectors `ρ_ν(O)`, `ν = false, true`, in a real subspace `E`.

```lean
def FCJOIND.rhoP : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
              (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) → Lex (Bool × F16.AtomOf (F16.CPFVtx B)) → ↥E :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) ↦
  LINKC.rhoE E (F74.orbitSum (F74.xiRay χ k)) F74.RowIso.atomEmb
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LINKC.rhoE`](VERIFY-DEFINITIONS-2.md#def-linkc-rhoe), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoind-ro"></a>
**`FCJOIND.RO`** (line 55). the map of `R` on the sets of vertices: `O ↦ R(O)`.

```lean
def FCJOIND.RO : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.AtomOf (F16.CPFVtx B) → F16.AtomOf (F16.CPFVtx B) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (O : F16.AtomOf (F16.CPFVtx B)) ↦
  { val := Finset.image (F16.Rx χ) O.val }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fcjoind-setting"></a>
**`FCJOIND.Setting`** (line 58). the setting of the form, for a complex `K` and a real space `E` of dimension `2 s`.

```lean
def FCJOIND.Setting : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
              Finset (Finset (F16.AtomOf (F16.CPFVtx B))) → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) → ℕ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (K : Finset (Finset (F16.AtomOf (F16.CPFVtx B))))
    (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (s : ℕ) ↦
  Module.finrank ℝ ↥E = s + s ∧
    (∀ O ∈ F16.verts K,
        ∀ (ν : Bool), ↑(FCJOIND.rhoP χ k E (LINKC.mkL ν O)) = ∑ v ∈ O.val, F74.xiRay χ k { half := ν, vtx := v }) ∧
      (∃ (q : ↥E), FCJOIND.GenPos s (FCJOIND.rhoP χ k E) K q) ∧
        ∀ (β : Module.Basis (Fin (s + s)) ℝ ↥E),
          ∃! Λ : FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ, FCJOIND.IsLk β (FCJOIND.rhoP χ k E) K Λ
```

Uses: [`FCJOIND.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoind-zc), [`FCJOIND.IsLk`](VERIFY-DEFINITIONS-2.md#def-fcjoind-islk), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`FCJOIND.GenPos`](VERIFY-DEFINITIONS-2.md#def-fcjoind-genpos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FCJOIND.rhoP`](VERIFY-DEFINITIONS-2.md#def-fcjoind-rhop), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoind-perfect2"></a>
**`FCJOIND.Perfect2`** (line 63). the form is perfect over `ℤ`, in both variables.

```lean
def FCJOIND.Perfect2 : {V : Type} →
  [inst : LinearOrder V] → {K : Finset (Finset V)} → {s : ℕ} → (FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ) → Prop :=
fun {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s : ℕ} (Λ : FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ) ↦
  ∀ (l : FCJOIND.Zc K s →ₗ[ℤ] ℤ),
    (∃! x : FCJOIND.Zc K s, ∀ (z : FCJOIND.Zc K s), l z = Λ x z) ∧
      ∃! x' : FCJOIND.Zc K s, ∀ (z : FCJOIND.Zc K s), l z = Λ z x'
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`FCJOIND.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoind-zc), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-fcjoind-rotsym"></a>
**`FCJOIND.RotSym`** (line 67). `R` induces an automorphism `r` of `K`, and `Λ(x, z) = (-1)^s Λ(R z, x)`.

```lean
def FCJOIND.RotSym : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            {K : Finset (Finset (F16.AtomOf (F16.CPFVtx B)))} →
              {s : ℕ} → (FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    {K : Finset (Finset (F16.AtomOf (F16.CPFVtx B)))} {s : ℕ} (Λ : FCJOIND.Zc K s → FCJOIND.Zc K s → ℤ) ↦
  (∃ (r : Equiv.Perm (VIII1STEP.VS K)), VIII1STEP.IsAutP K r ∧ ∀ (O : VIII1STEP.VS K), ↑(r O) = FCJOIND.RO χ ↑O) ∧
    ∃ (T : FCJOIND.Zc K s →ₗ[ℤ] FCJOIND.Zc K s),
      (∀ (z : FCJOIND.Zc K s) (σ : ↥(F1.faces K (↑s - 1))),
          ↑(T z) σ = LINKC.pushX K s (FCJOIND.RO χ) (LINKC.ex ↑z) ↑σ) ∧
        ∀ (x z : FCJOIND.Zc K s), Λ x z = (-1) ^ s * Λ (T z) x
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`FCJOIND.RO`](VERIFY-DEFINITIONS-2.md#def-fcjoind-ro), [`FCJOIND.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoind-zc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`LINKC.ex`](VERIFY-DEFINITIONS-2.md#def-linkc-ex), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`VIII1STEP.IsAutP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isautp), [`LINKC.pushX`](VERIFY-DEFINITIONS-2.md#def-linkc-pushx), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

## File `Library/Steps/Fcjoine.lean`

<a id="def-fcjoine-isprj"></a>
**`FCJOINE.IsPrj`** (line 53). `u` is the projection of `w` to the cut space at `s`, along the span of the lifts of `D` before `s` and the lifts of `C` from `s` on.

```lean
def FCJOINE.IsPrj : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℤ → FANCHAR.HH B → FANCHAR.HH B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) (w u : FANCHAR.HH B) ↦
  u ∈ FANCHAR.cut χ a a' G s ∧ w - u ∈ FANCHAR.spB χ a a' G (Set.Iio s) ⊔ FANCHAR.spA χ a (Set.Ici s)
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.spB`](VERIFY-DEFINITIONS-2.md#def-fanchar-spb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.spA`](VERIFY-DEFINITIONS-2.md#def-fanchar-spa), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fcjoine-ismo"></a>
**`FCJOINE.IsMo`** (line 57). `Mo = Up + Dn` on the quotient `V` of the sum of all cut spaces by the image of `sh - 1`: the class of `w` at `s` goes to the class of the projection of `w` at `s + 1` plus the class of the projection of `w` at `s - 1`.

```lean
def FCJOINE.IsMo : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (a a' : B → B →₀ ℝ) →
              (G : Matrix B B ℝ) →
                (T : Module.End ℝ (FANELEM.CutSum χ a a' G)) → Module.End ℝ (FANELEM.Quo χ a a' G T) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (FANELEM.CutSum χ a a' G))
    (X : Module.End ℝ (FANELEM.Quo χ a a' G T)) ↦
  ∀ (s : ℤ) (w : ↥(FANCHAR.cut χ a a' G s)) (u : ↥(FANCHAR.cut χ a a' G (s + 1))) (v : ↥(FANCHAR.cut χ a a' G (s - 1))),
    FCJOINE.IsPrj χ a a' G (s + 1) ↑w ↑u →
      FCJOINE.IsPrj χ a a' G (s - 1) ↑w ↑v →
        X ((FANELEM.cl χ a a' G T s) w) = (FANELEM.cl χ a a' G T (s + 1)) u + (FANELEM.cl χ a a' G T (s - 1)) v
```

Uses: [`FANELEM.Quo`](VERIFY-DEFINITIONS-2.md#def-fanelem-quo), [`FCJOINE.IsPrj`](VERIFY-DEFINITIONS-2.md#def-fcjoine-isprj), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANELEM.cl`](VERIFY-DEFINITIONS-2.md#def-fanelem-cl), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fcjoine-cuts"></a>
**`FCJOINE.CUTS`** (line 119). `spA S` is the span of the lifts of `C` with times in `S`, `spB S` the same for `D`; `cut s` is the cut space.

```lean
def FCJOINE.CUTS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          ∀ (G : Matrix B B ℝ),
            FANCHAR.IsWindow χ a a' G →
              ((DirectSum.IsInternal fun (t : ℤ) ↦ FANCHAR.spA χ a {t}) ∧
                  DirectSum.IsInternal fun (t : ℤ) ↦ FANCHAR.spB χ a a' G {t}) ∧
                ((∀ (S : Set ℤ), FANCHAR.spA χ a S = ⨆ t ∈ S, FANCHAR.spA χ a {t}) ∧
                    ∀ (S : Set ℤ), FANCHAR.spB χ a a' G S = ⨆ t ∈ S, FANCHAR.spB χ a a' G {t}) ∧
                  ((∀ (T : ℤ), FANCHAR.spB χ a a' G {T} ≤ FANCHAR.spA χ a (Set.Icc (T - ↑χ.order) T)) ∧
                      ∀ (t : ℤ), FANCHAR.spA χ a {t} ≤ FANCHAR.spB χ a a' G (Set.Icc t (t + ↑χ.order))) ∧
                    ∃ (pA : Set ℤ → FANCHAR.HH B →ₗ[ℝ] FANCHAR.HH B) (pB : Set ℤ → FANCHAR.HH B →ₗ[ℝ] FANCHAR.HH B),
                      (∀ (S : Set ℤ),
                          (∀ z ∈ FANCHAR.spA χ a S, (pA S) z = z) ∧ ∀ z ∈ FANCHAR.spA χ a Sᶜ, (pA S) z = 0) ∧
                        (∀ (S : Set ℤ),
                            (∀ z ∈ FANCHAR.spB χ a a' G S, (pB S) z = z) ∧
                              ∀ z ∈ FANCHAR.spB χ a a' G Sᶜ, (pB S) z = 0) ∧
                          ∀ (s : ℤ),
                            FANCHAR.cut χ a a' G s = FANCHAR.spA χ a (Set.Iio s) ⊓ FANCHAR.spB χ a a' G (Set.Ici s) ∧
                              (FANCHAR.spB χ a a' G (Set.Iio s) ≤ FANCHAR.spA χ a (Set.Iio s) ∧
                                  FANCHAR.spA χ a (Set.Ici s) ≤ FANCHAR.spB χ a a' G (Set.Ici s)) ∧
                                (FANCHAR.spB χ a a' G (Set.Iio s) ⊔ FANCHAR.cut χ a a' G s =
                                      FANCHAR.spA χ a (Set.Iio s) ∧
                                    Disjoint (FANCHAR.spB χ a a' G (Set.Iio s)) (FANCHAR.cut χ a a' G s)) ∧
                                  (∀ (z : FANCHAR.HH B),
                                      ∃! p : FANCHAR.HH B × FANCHAR.HH B × FANCHAR.HH B,
                                        p.1 ∈ FANCHAR.spB χ a a' G (Set.Iio s) ∧
                                          p.2.1 ∈ FANCHAR.cut χ a a' G s ∧
                                            p.2.2 ∈ FANCHAR.spA χ a (Set.Ici s) ∧ z = p.1 + p.2.1 + p.2.2) ∧
                                    (∀ (z u : FANCHAR.HH B),
                                        FCJOINE.IsPrj χ a a' G s z u ↔ u = (pA (Set.Iio s)) ((pB (Set.Ici s)) z)) ∧
                                      pA (Set.Iio s) ∘ₗ pB (Set.Ici s) = pB (Set.Ici s) ∘ₗ pA (Set.Iio s) ∧
                                        FANCHAR.cut χ a a' G s ≤ FANCHAR.spA χ a (Set.Icc (s - ↑χ.order) (s - 1)) ∧
                                          Module.Finite ℝ ↥(FANCHAR.cut χ a a' G s) ∧
                                            Set.InjOn ⇑(FANCUTS.rhoV χ a) ↑(FANCHAR.cut χ a a' G s) ∧
                                              (∀ w ∈ FANCHAR.cut χ a a' G s,
                                                  (∀ (u : FANCHAR.HH B),
                                                      FCJOINE.IsPrj χ a a' G (s + 1) w u ↔ u = w - (pB {s}) w) ∧
                                                    (∀ (u : FANCHAR.HH B),
                                                        FCJOINE.IsPrj χ a a' G (s - 1) w u ↔ u = w - (pA {s - 1}) w) ∧
                                                      (∀ (u : ℕ → FANCHAR.HH B),
                                                          u 0 = w →
                                                            (∀ (k : ℕ),
                                                                FCJOINE.IsPrj χ a a' G (s + ↑(k + 1)) (u k)
                                                                  (u (k + 1))) →
                                                              ∀ (k : ℕ), u k = (pB (Set.Ici (s + ↑k))) w) ∧
                                                        (∀ (u : ℕ → FANCHAR.HH B),
                                                            u 0 = w →
                                                              (∀ (k : ℕ),
                                                                  FCJOINE.IsPrj χ a a' G (s - ↑(k + 1)) (u k)
                                                                    (u (k + 1))) →
                                                                ∀ (k : ℕ), u k = (pA (Set.Iio (s - ↑k))) w) ∧
                                                          (∀ (u : FANCHAR.HH B),
                                                              FCJOINE.IsPrj χ a a' G (s + 1) w u →
                                                                FCJOINE.IsPrj χ a a' G (s + (↑χ.order + 2) + 1)
                                                                  ((FANCHAR.shft B) w) ((FANCHAR.shft B) u)) ∧
                                                            ∀ (u : FANCHAR.HH B),
                                                              FCJOINE.IsPrj χ a a' G (s - 1) w u →
                                                                FCJOINE.IsPrj χ a a' G (s + (↑χ.order + 2) - 1)
                                                                  ((FANCHAR.shft B) w) ((FANCHAR.shft B) u)) ∧
                                                Submodule.map (FANCHAR.shft B) (FANCHAR.cut χ a a' G s) =
                                                  FANCHAR.cut χ a a' G (s + (↑χ.order + 2))
```

Uses: [`FANCHAR.shft`](VERIFY-DEFINITIONS-2.md#def-fanchar-shft), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FCJOINE.IsPrj`](VERIFY-DEFINITIONS-2.md#def-fcjoine-isprj), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCUTS.rhoV`](VERIFY-DEFINITIONS-2.md#def-fancuts-rhov), [`FANCHAR.spB`](VERIFY-DEFINITIONS-2.md#def-fanchar-spb), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.spA`](VERIFY-DEFINITIONS-2.md#def-fanchar-spa), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fcjoine-quotk"></a>
**`FCJOINE.QUOTK`** (line 142). The quotient of `⊕_s cut s` by the image of `sh - 1` is isomorphic to `cut 1 ⊕ … ⊕ cut (h + 2)`, by the classes.

```lean
def FCJOINE.QUOTK : Prop :=
(∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
    (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
        FANCHAR.Lists χ a →
          FANCHAR.Lists χ a' →
            ∀ (G : Matrix B B ℝ),
              FANCHAR.IsWindow χ a a' G →
                (∃! T : Module.End ℝ (FANELEM.CutSum χ a a' G), FANELEM.IsShift χ a a' G T) ∧
                  ∀ (T : Module.End ℝ (FANELEM.CutSum χ a a' G)),
                    FANELEM.IsShift χ a a' G T →
                      ∃ (f :
                        (DirectSum { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }
                            fun (s : { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }) ↦ ↥(FANCHAR.cut χ a a' G ↑s)) ≃ₗ[ℝ]
                          FANELEM.Quo χ a a' G T),
                        ∀ (s : { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }) (w : ↥(FANCHAR.cut χ a a' G ↑s)),
                          f
                              ((DirectSum.lof ℝ { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }
                                  (fun (s : { s : ℤ // 1 ≤ s ∧ s ≤ ↑χ.order + 2 }) ↦ ↥(FANCHAR.cut χ a a' G ↑s)) s)
                                w) =
                            (FANELEM.cl χ a a' G T ↑s) w) ∧
  (∀ (K : Type) [inst : Field K] (z : K),
      z ≠ 0 →
        z ^ 2 ≠ 1 →
          ∀ (k : ℤ), (z ^ k - z ^ (-k)) / (z - z⁻¹) = Polynomial.eval (z + z⁻¹) (Polynomial.Chebyshev.S K (k - 1))) ∧
    ∀ (θ : ℝ),
      Real.sin θ ≠ 0 →
        ∀ (k : ℤ), Polynomial.eval (2 * Real.cos θ) (Polynomial.Chebyshev.S ℝ (k - 1)) = Real.sin (↑k * θ) / Real.sin θ
```

Uses: [`FANELEM.Quo`](VERIFY-DEFINITIONS-2.md#def-fanelem-quo), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANELEM.IsShift`](VERIFY-DEFINITIONS-2.md#def-fanelem-isshift), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANELEM.cl`](VERIFY-DEFINITIONS-2.md#def-fanelem-cl), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-fcjoine-label"></a>
**`FCJOINE.LABEL`** (line 197). `sh (t, i) = (t + h + 2, i*)` is a permutation of the places.

```lean
def FCJOINE.LABEL : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            Set.BijOn (REM8.sh χ st) {x : ℤ × B | FANPLACE.Pl χ x} {x : ℤ × B | FANPLACE.Pl χ x} ∧
              (∀ (x : ℤ × B),
                  FANPLACE.Pl χ x →
                    ∀ (s : ℤ),
                      ∃! x' : ℤ × B, FANPLACE.Pl χ x' ∧ REM8.SameLabel χ st x x' ∧ s ≤ x'.1 ∧ x'.1 ≤ s + ↑χ.order + 1) ∧
                ∃ (β : ℤ × B → B →₀ ℝ),
                  (∀ (x : ℤ × B), FANPLACE.Pl χ x → β x ∈ F16.aPos cs) ∧
                    (∀ b ∈ F16.aPos cs, ∃ (x : ℤ × B), FANPLACE.Pl χ x ∧ β x = b) ∧
                      (∀ (x y : ℤ × B), FANPLACE.Pl χ x → FANPLACE.Pl χ y → (β x = β y ↔ REM8.SameLabel χ st x y)) ∧
                        (∀ (x : ℤ × B),
                            FANPLACE.Pl χ x →
                              0 ≤ x.1 →
                                x.1 ≤ ↑χ.order + 1 →
                                  β x =
                                    ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANPLACE.dd χ x)) ∧
                          (∀ (x y : ℤ × B),
                              FANPLACE.Pl χ x →
                                FANPLACE.Pl χ y →
                                  x ≠ y →
                                    y.1 ≤ x.1 →
                                      x.1 ≤ y.1 + ↑χ.order + 1 →
                                        (F16.Compat χ (β x) (β y) ↔
                                          FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0)) ∧
                            ∀ (C : Finset (B →₀ ℝ)),
                              (F74.IsCluster χ C ↔
                                  (C ⊆ F16.aPos cs ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → F16.Compat χ a b) ∧
                                    ∀ D ⊆ F16.aPos cs, (∀ a ∈ D, ∀ b ∈ D, a ≠ b → F16.Compat χ a b) → C ⊆ D → C = D) ∧
                                (F74.IsCluster χ C → C.card = Fintype.card B)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`REM8.sh`](VERIFY-DEFINITIONS-3.md#def-rem8-sh), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`REM8.SameLabel`](VERIFY-DEFINITIONS-3.md#def-rem8-samelabel), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-stark"></a>
**`FCJOINE.STARK`** (line 209). `c t` is the product of the class `I_t`, `Fs t` is `F_t`, `gam` is `γ`, `st` is `i ↦ i*`.

```lean
def FCJOINE.STARK : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (st : B → B),
      (∀ (i : B),
          ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
            -F16.simpleRoot (st i)) →
        ∀ (c : ℤ → W),
          (∀ (t : ℤ), c t = χ.prod (decide (t % 2 = 1))) →
            (FANPLACE.Fs χ 0 = 1 ∧ ∀ (t : ℤ), FANPLACE.Fs χ (t + 1) = FANPLACE.Fs χ t * c t) ∧
              (FANPLACE.Fs χ 2 = FANPLACE.gam χ * FANPLACE.Fs χ 0 ∧
                  FANPLACE.Fs χ 1 = c 0 ∧
                    c 0 = FANPLACE.gam χ * c 1 ∧ FANPLACE.gam χ * c 1 = FANPLACE.gam χ * FANPLACE.Fs χ (-1)) ∧
                (∀ (t : ℤ), FANPLACE.Fs χ (t + 2) = FANPLACE.gam χ * FANPLACE.Fs χ t) ∧
                  (∀ (t : ℤ),
                      F16.longest cs Set.univ = (List.map (fun (j : ℕ) ↦ c (t + ↑j)) (List.range χ.order)).prod) ∧
                    (∀ (t : ℤ), c t * F16.longest cs Set.univ = F16.longest cs Set.univ * c (t + ↑χ.order)) ∧
                      (∀ (t : ℤ),
                          Set.BijOn st {i : B | FANPLACE.Pl χ (t + ↑χ.order, i)} {i : B | FANPLACE.Pl χ (t, i)}) ∧
                        ∀ (x : ℤ × B),
                          FANPLACE.Pl χ x →
                            FANPLACE.Pl χ (x.1 + ↑χ.order, st x.2) ∧ FANPLACE.Pl χ (x.1 + ↑χ.order + 2, st x.2)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.Fs`](VERIFY-DEFINITIONS.md#def-fanplace-fs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-pairp"></a>
**`FCJOINE.PAIRP`** (line 221). `l_(sh x) = -γ l_x`, and `(x, y) ↦ (sh x, -y)` is a permutation of the pairs of a place `x` and a vector `y ∈ W l_x`.

```lean
def FCJOINE.PAIRP : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            (∀ (x : ℤ × B),
                FANPLACE.Pl χ x →
                  FANPLACE.ll χ ω (x.1 + ↑χ.order + 2, st x.2) =
                    -((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (FANPLACE.ll χ ω x)) ∧
              Set.BijOn (fun (p : (ℤ × B) × (B →₀ ℝ)) ↦ ((p.1.1 + ↑χ.order + 2, st p.1.2), -p.2))
                {p : (ℤ × B) × (B →₀ ℝ) |
                  FANPLACE.Pl χ p.1 ∧
                    ∃ (g : W), p.2 = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω p.1)}
                {p : (ℤ × B) × (B →₀ ℝ) |
                  FANPLACE.Pl χ p.1 ∧
                    ∃ (g : W), p.2 = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω p.1)}
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-lamtwo"></a>
**`FCJOINE.LAMTWO`** (line 229). `Λ` is the linear map of formula (4.5) with `Λ(d_x) = ρ_x exp(π i t_x/h)`; there is exactly one.

```lean
def FCJOINE.LAMTWO : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (p : B → ℝ),
      (∀ (i : B), 0 < p i) →
        (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / ↑χ.order)) • p →
          (∃! Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ,
              ∀ (x : ℤ × B),
                FANPLACE.Pl χ x →
                  Λ (FANPLACE.dd χ x) = ↑(p x.2) * Complex.exp (↑Real.pi * Complex.I * ↑x.1 / ↑χ.order)) ∧
            ∀ (Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ),
              (∀ (x : ℤ × B),
                  FANPLACE.Pl χ x →
                    Λ (FANPLACE.dd χ x) = ↑(p x.2) * Complex.exp (↑Real.pi * Complex.I * ↑x.1 / ↑χ.order)) →
                ∀ (s : ℤ) (Λ₁ Λ₂ : (B →₀ ℝ) → ℝ),
                  (∀ (v : B →₀ ℝ), Λ₁ v = (Complex.exp (-(↑Real.pi * Complex.I * ↑s / ↑χ.order)) * Λ v).im) →
                    (∀ (v : B →₀ ℝ), Λ₂ v = (Complex.exp (-(↑Real.pi * Complex.I * (↑s - 1) / ↑χ.order)) * Λ v).im) →
                      IsLinearMap ℝ Λ₁ ∧
                        IsLinearMap ℝ Λ₂ ∧
                          ∀ (z : ℤ × B) (k : ℤ),
                            FANPLACE.Pl χ z →
                              k = z.1 - s →
                                Λ₁ (FANPLACE.dd χ z) = p z.2 * Real.sin (Real.pi * ↑k / ↑χ.order) ∧
                                  Λ₂ (FANPLACE.dd χ z) = p z.2 * Real.sin (Real.pi * (↑k + 1) / ↑χ.order)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-opn"></a>
**`FCJOINE.opn`** (line 240). the places `e` that are lifts of the labels of `E` with `s < t_e < t`, for the label `v`.

```lean
def FCJOINE.opn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ → ℤ → Finset (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (v : B →₀ ℝ) (s t : ℤ) ↦
  {e ∈ Finset.Ioo s t ×ˢ Finset.univ | VIII1STEP.IsLift χ v e}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift).

<a id="def-fcjoine-istau"></a>
**`FCJOINE.IsTau`** (line 275). `ζ = exp(πi/(h+2))`, `V ⊗ ℂ = V × V`.

```lean
def FCJOINE.IsTau : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs →
                (B → B →₀ ℝ) →
                  (B → B →₀ ℝ) →
                    (B → B →₀ ℝ) →
                      Matrix B B ℝ →
                        W →
                          W →
                            (B → ℤ × B) → (B → ℤ × B) → (B → (B →₀ ℝ) × (B →₀ ℝ)) → (B → (B →₀ ℝ) × (B →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ω a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r g : W) (x y : B → ℤ × B)
    (u v : B → (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (FANCHAR.Lists χ a ∧ FANCHAR.Lists χ a' ∧ FANCHAR.IsWindow χ a a' G ∧ FANTWO.IsTrans χ a a' G 0 r) ∧
    (∀ (i : B), VIII1STEP.IsLift χ (a i) (x i) ∧ 0 ≤ (x i).1 ∧ (x i).1 ≤ ↑χ.order + 1) ∧
      (∀ (j : B), VIII1STEP.IsLift χ (a' j) (y j) ∧ 0 ≤ (y j).1 ∧ (y j).1 ≤ ↑χ.order + 1) ∧
        (∀ (i : B),
            u i =
              FANREAL.zpw χ (x i).1 (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω (x i)), 0)) ∧
          ∀ (j : B),
            v j =
              FANREAL.zpw χ ((y j).1 + 1)
                (((F16.CoxeterSystem.geometricRepresentation cs) (g * (χ.prod false * r * χ.prod false)))
                    (FANPLACE.ll χ ω (y j)),
                  0)
```

Uses: [`FANTWO.IsTrans`](VERIFY-DEFINITIONS-2.md#def-fantwo-istrans), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-tauc"></a>
**`FCJOINE.TAUC`** (line 283). For each two clusters `C`, `D` and each `g ∈ W` the data of the cone `τ(C, D, g)` exist.

```lean
def FCJOINE.TAUC : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (∀ (a a' : B → B →₀ ℝ),
                FANCHAR.Lists χ a →
                  FANCHAR.Lists χ a' →
                    ∀ (g : W),
                      ∃ (G : Matrix B B ℝ) (r : W) (x : B → ℤ × B) (y : B → ℤ × B) (u : B → (B →₀ ℝ) × (B →₀ ℝ)) (v :
                        B → (B →₀ ℝ) × (B →₀ ℝ)), FCJOINE.IsTau χ ω a a' G r g x y u v) ∧
              (∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r g : W) (x y : B → ℤ × B) (u v : B → (B →₀ ℝ) × (B →₀ ℝ)),
                  FCJOINE.IsTau χ ω a a' G r g x y u v →
                    ∃ f ∈ F1.facets (F74.Xi cs χ ω k),
                      F74.xiRay χ k '' ↑f = Set.range u ∪ Set.range v ∧
                        f =
                          Finset.image
                              (fun (i : B) ↦
                                { half := false,
                                  vtx :=
                                    { root := a i,
                                      pt :=
                                        ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω (x i)) } })
                              Finset.univ ∪
                            Finset.image
                              (fun (j : B) ↦
                                { half := true,
                                  vtx :=
                                    { root := a' j,
                                      pt :=
                                        ((F16.CoxeterSystem.geometricRepresentation cs)
                                            (g * (χ.prod false * r * χ.prod false)))
                                          (FANPLACE.ll χ ω (y j)) } })
                              Finset.univ) ∧
                (∀ f ∈ F1.facets (F74.Xi cs χ ω k),
                    ∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r : W) (g : W) (x : B → ℤ × B) (y :
                      B → ℤ × B) (u : B → (B →₀ ℝ) × (B →₀ ℝ)) (v : B → (B →₀ ℝ) × (B →₀ ℝ)),
                      FCJOINE.IsTau χ ω a a' G r g x y u v ∧
                        F74.xiRay χ k '' ↑f = Set.range u ∪ Set.range v ∧
                          f =
                            Finset.image
                                (fun (i : B) ↦
                                  { half := false,
                                    vtx :=
                                      { root := a i,
                                        pt :=
                                          ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                            (FANPLACE.ll χ ω (x i)) } })
                                Finset.univ ∪
                              Finset.image
                                (fun (j : B) ↦
                                  { half := true,
                                    vtx :=
                                      { root := a' j,
                                        pt :=
                                          ((F16.CoxeterSystem.geometricRepresentation cs)
                                              (g * (χ.prod false * r * χ.prod false)))
                                            (FANPLACE.ll χ ω (y j)) } })
                                Finset.univ) ∧
                  {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                      ∃ f ∈ F1.facets (F74.Xi cs χ ω k), K = F74.coneOf (F74.xiRay χ k) f} =
                    {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                      ∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r : W) (g : W) (x : B → ℤ × B) (y :
                        B → ℤ × B) (u : B → (B →₀ ℝ) × (B →₀ ℝ)) (v : B → (B →₀ ℝ) × (B →₀ ℝ)),
                        FCJOINE.IsTau χ ω a a' G r g x y u v ∧
                          K =
                            {z : (B →₀ ℝ) × (B →₀ ℝ) |
                              ∃ (p : B → ℝ) (q : B → ℝ),
                                (∀ (i : B), 0 ≤ p i) ∧
                                  (∀ (j : B), 0 ≤ q j) ∧ z = ∑ i : B, p i • u i + ∑ j : B, q j • v j}}
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FCJOINE.IsTau`](VERIFY-DEFINITIONS-2.md#def-fcjoine-istau), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-uvdet"></a>
**`FCJOINE.UVDET`** (line 297). `v_b = ∑_a G_ab ζ^(E_ab) u_a`.

```lean
def FCJOINE.UVDET : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r g : W) (x y : B → ℤ × B) (u v : B → (B →₀ ℝ) × (B →₀ ℝ)),
          FCJOINE.IsTau χ ω a a' G r g x y u v →
            (∀ (j : B), v j = ∑ i : B, G i j • FANREAL.zpw χ (FANCHAR.Eab χ a a' i j) (u i)) ∧
              ∃ (β : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ))),
                (∀ (i : B), β (Sum.inl i) = u i) ∧
                  (∀ (i : B), β (Sum.inr i) = (-(u i).2, (u i).1)) ∧
                    β.det (Sum.elim u v) =
                        (Matrix.of fun (i j : B) ↦
                            Real.sin (Real.pi * ↑(FANCHAR.Eab χ a a' i j) / (↑χ.order + 2)) * G i j).det ∧
                      (0 < Real.pi / (↑χ.order + 2) ∧ Real.pi / (↑χ.order + 2) < Real.pi / (↑χ.order + 1)) ∧
                        (Matrix.of fun (i j : B) ↦
                                Real.sin (Real.pi * ↑(FANCHAR.Eab χ a a' i j) / (↑χ.order + 2)) * G i j).det ≠
                            0 ∧
                          LinearIndependent ℝ (Sum.elim u v) ∧
                            Module.finrank ℝ ↥(Submodule.span ℝ (Set.range (Sum.elim u v))) = 2 * Fintype.card B
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`FCJOINE.IsTau`](VERIFY-DEFINITIONS-2.md#def-fcjoine-istau), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-uvatwo"></a>
**`FCJOINE.UVATWO`** (line 308). Type `A_2`, the nodes `1`, `2` of the print are `0`, `1` here.

```lean
def FCJOINE.UVATWO : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : F16.Bicolouring cs),
  χ.colour 0 = false →
    χ.colour 1 = true →
      ∀ (ω : Fin 2 → Fin 2 →₀ ℝ),
        F74.IsFundamentalWeights (CoxeterMatrix.I 1) ω →
          ∀ (a a' : Fin 2 → Fin 2 →₀ ℝ) (x y : Fin 2 → ℤ × Fin 2),
            x = ![(0, 0), (1, 1)] →
              y = ![(2, 0), (3, 1)] →
                (∀ (i : Fin 2), a i ∈ F16.aPos cs ∧ VIII1STEP.IsLift χ (a i) (x i)) →
                  (∀ (j : Fin 2), a' j ∈ F16.aPos cs ∧ VIII1STEP.IsLift χ (a' j) (y j)) →
                    (∀ (g : W),
                        ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (r : W) (u : Fin 2 → (Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)) (v :
                          Fin 2 → (Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)), FCJOINE.IsTau χ ω a a' G r g x y u v) ∧
                      ∀ (G : Matrix (Fin 2) (Fin 2) ℝ) (r g : W) (u v : Fin 2 → (Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)),
                        FCJOINE.IsTau χ ω a a' G r g x y u v →
                          χ.order = 3 ∧
                            v 0 = -FANREAL.zpw χ 3 (u 0) + FANREAL.zpw χ 2 (u 1) ∧
                              v 1 = -FANREAL.zpw χ 4 (u 0) ∧
                                ∃ (β : Module.Basis (Fin 2 ⊕ Fin 2) ℝ ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ))),
                                  (∀ (i : Fin 2), β (Sum.inl i) = u i) ∧
                                    (∀ (i : Fin 2), β (Sum.inr i) = (-(u i).2, (u i).1)) ∧
                                      β.det (Sum.elim u v) = Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) ∧
                                        0 < Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`FCJOINE.IsTau`](VERIFY-DEFINITIONS-2.md#def-fcjoine-istau), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-wedge"></a>
**`FCJOINE.WEDGE`** (line 318). `CPF(W)` has the same dimension as the cluster complex, `n - 1`.

```lean
def FCJOINE.WEDGE : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (F1.dim (F16.cpf cs χ) = ↑(Fintype.card B) - 1 ∧ F1.dim (F16.gammaC χ) = ↑(Fintype.card B) - 1) ∧
        Nonempty
            (ContinuousMap.HomotopyEquiv (P3T95H.Realization (F16.cpf cs χ))
              (P3T95H.SphereWedge (↑(Fintype.card B) - 1) ((χ.order + 1) ^ Fintype.card B))) ∧
          3 ≤ (χ.order + 1) ^ Fintype.card B ∧
            (∀ (N : ℕ),
                Nonempty
                    (ContinuousMap.HomotopyEquiv (P3T95H.Realization (F16.cpf cs χ))
                      (P3T95H.SphereWedge (↑(Fintype.card B) - 1) N)) →
                  N = (χ.order + 1) ^ Fintype.card B) ∧
              ∀ (e : ℕ),
                ¬Nonempty (ContinuousMap.HomotopyEquiv (P3T95H.Realization (F16.cpf cs χ)) ↑(Metric.sphere 0 1))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`P3T95H.sphereWedgeTop`](VERIFY-DEFINITIONS-3.md#def-p3t95h-spherewedgetop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`P3T95H.Realization`](VERIFY-DEFINITIONS-3.md#def-p3t95h-realization), [`P3T95H.SphereWedge`](VERIFY-DEFINITIONS-3.md#def-p3t95h-spherewedge), [`P3T95H.complexOf`](VERIFY-DEFINITIONS-3.md#def-p3t95h-complexof), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-bothrot"></a>
**`FCJOINE.BOTHROT`** (line 336). First part: the numbers `e^(± 2π i j/(h + 2))` have the same multiplicity `s` in `w`, and part (1) of the Main Theorem holds for `R^j ∘ w` and for `R^(-j) ∘ w` with the same `s`.

```lean
def FCJOINE.BOTHROT : Prop :=
(∀ (Q : F18.CoxFactor) (j : ℤ) (w : Q.G) (s : ℕ),
    s = Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w)) →
      Module.finrank ℂ
            ↥(Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation Q.cs) w))
                (Complex.exp (2 * ↑Real.pi * Complex.I * ↑j / (↑Q.chi.order + 2)))) =
          Module.finrank ℂ
            ↥(Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation Q.cs) w))
                (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑j) / (↑Q.chi.order + 2)))) ∧
        ∀ (j' : ℤ),
          j' = j ∨ j' = -j →
            F1.IsPure (FANGAPB.KZ Q (j', w)) ∧
              F1.IsCM (FANGAPB.KZ Q (j', w)) ∧
                F1.dim (FANGAPB.KZ Q (j', w)) = ↑s - 1 ∧
                  Nonempty
                      (ContinuousMap.HomotopyEquiv (P7C55S.Realization (FANGAPB.KZ Q (j', w)))
                        (P7C55S.SphereWedge (↑s - 1) ((Q.chi.order + 1) ^ s))) ∧
                    Module.Free ℤ (F1.homology (FANGAPB.KZ Q (j', w)) (↑s - 1)) ∧
                      Module.finrank ℤ (F1.homology (FANGAPB.KZ Q (j', w)) (↑s - 1)) = (Q.chi.order + 1) ^ s) ∧
  ∀ (Q : F18.CoxFactor),
    ∃ (R : Equiv.Perm (REFLX.Vt Q)) (S : Equiv.Perm (REFLX.Vt Q)),
      (∀ (v : REFLX.Vt Q), ↑(R v) = F16.Rx Q.chi ↑v) ∧
        (∀ (v : REFLX.Vt Q), ↑(S v) = F16.Sx Q.chi ↑v) ∧
          ∀ F ∈ Subgroup.closure {R, S},
            F ∉ Subgroup.zpowers R →
              ∀ (w : Q.G) (d : ℕ),
                d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation Q.cs) w ^ 2 - 1).ker →
                  ∀ (R' : Equiv.Perm (REFLX.Vt Q)),
                    R' = R ∨ R' = R⁻¹ →
                      (∃ (V : Type) (x : LinearOrder V) (Δ : Finset (Finset V)) (P₁ : Finset V) (P₂ : Finset V),
                          F1.IsComplex Δ ∧
                            Nonempty (↑(P5C511S.Realization Δ) ≃ₜ ↑(Metric.sphere 0 1)) ∧
                              Disjoint P₁ P₂ ∧
                                F16.verts Δ = P₁ ∪ P₂ ∧
                                  F16.SimpIso (F1.induced Δ P₁) (REFLX.KF Q F w) ∧
                                    F16.SimpIso (F1.induced Δ P₂) (REFLX.KF Q (R'⁻¹ * F) w)) ∧
                        (∀ (i : ℤ),
                            Nonempty
                              (F1.homology (REFLX.KF Q F w) i ≃ₗ[ℤ]
                                F1.cohomology (REFLX.KF Q (R'⁻¹ * F) w) (↑d - 2 - i))) ∧
                          (F1.IsPure (REFLX.KF Q F w) ∧ F1.IsCM (REFLX.KF Q F w)) ∧
                            (F1.IsPure (REFLX.KF Q (R'⁻¹ * F) w) ∧ F1.IsCM (REFLX.KF Q (R'⁻¹ * F) w)) ∧
                              F1.dim (REFLX.KF Q F w) + F1.dim (REFLX.KF Q (R'⁻¹ * F) w) = ↑d - 2
```

Uses: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`REFLX.Vt`](VERIFY-DEFINITIONS.md#def-reflx-vt), [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`REFLX.KF`](VERIFY-DEFINITIONS.md#def-reflx-kf), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-fcjoine-srcmaps"></a>
**`FCJOINE.SRCMAPS`** (line 372). `sJV` and `srJV` are its maps `S` and `SR` (products of the reflections of a face).

```lean
def FCJOINE.SRCMAPS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃ (Φ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)),
          (Set.BijOn Φ (P1B.cpfJV cs χ) ↑(F16.cpf cs χ) ∧
              (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, Φ x ⊆ Φ y ↔ P1B.LeJV x y) ∧
                ∀ (u : W), ∀ x ∈ P1B.cpfJV cs χ, Φ (x.1, PRINTBR.coset u x.2) = Finset.image (F16.act cs u) (Φ x)) ∧
            (∀ x ∈ P1B.cpfJV cs χ,
                P1C.sJV χ x ∈ P1B.cpfJV cs χ ∧
                  P1C.srJV χ x ∈ P1B.cpfJV cs χ ∧
                    Φ (P1C.sJV χ x) = Finset.image (F16.Sx χ) (Φ x) ∧
                      Φ (P1C.srJV χ x) = Finset.image (F16.SRx χ) (Φ x) ∧
                        Φ (P1C.sJV χ (P1C.srJV χ x)) = Finset.image (F16.Rx χ) (Φ x)) ∧
              Set.BijOn (fun (x : Finset (B →₀ ℝ) × Set W) ↦ Finset.image P1C.negV (Φ x)) (P1B.cpfJV cs χ)
                  ↑(F16.cpf cs (P1C.swapC χ)) ∧
                ∀ x ∈ P1B.cpfJV cs χ,
                  Finset.image P1C.negV (Φ (P1C.sJV χ x)) =
                      Finset.image (F16.SRx (P1C.swapC χ)) (Finset.image P1C.negV (Φ x)) ∧
                    Finset.image P1C.negV (Φ (P1C.srJV χ x)) =
                        Finset.image (F16.Sx (P1C.swapC χ)) (Finset.image P1C.negV (Φ x)) ∧
                      Finset.image (F16.Rx (P1C.swapC χ)) (Finset.image P1C.negV (Φ (P1C.sJV χ (P1C.srJV χ x)))) =
                        Finset.image P1C.negV (Φ x)) ∧
        ∀ (χ' : F16.Bicolouring cs),
          ∃ (R : Equiv.Perm ↥(F16.verts (F16.cpf cs χ'))) (S₁ : Equiv.Perm ↥(F16.verts (F16.cpf cs χ'))) (S₂ :
            Equiv.Perm ↥(F16.verts (F16.cpf cs χ'))),
            (∀ (v : ↥(F16.verts (F16.cpf cs χ'))), ↑(R v) = F16.Rx χ' ↑v) ∧
              (∀ (v : ↥(F16.verts (F16.cpf cs χ'))), ↑(S₁ v) = F16.Sx χ' ↑v) ∧
                (∀ (v : ↥(F16.verts (F16.cpf cs χ'))), ↑(S₂ v) = F16.SRx χ' ↑v) ∧
                  REM8.IsDih (χ'.order + 2) R S₁ S₂ ∧
                    S₁ * S₂ = R ∧ S₂ * S₁ = R⁻¹ ∧ Subgroup.closure {S₁, S₂} = Subgroup.closure {R, S₁}
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C.sJV`](VERIFY-DEFINITIONS-3.md#def-p1c-sjv), [`P1C.negV`](VERIFY-DEFINITIONS-3.md#def-p1c-negv), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`REM8.IsDih`](VERIFY-DEFINITIONS-3.md#def-rem8-isdih), [`PRINTBR.coset`](VERIFY-DEFINITIONS-3.md#def-printbr-coset), [`P1B.LeJV`](VERIFY-DEFINITIONS-3.md#def-p1b-lejv), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`P1C.srJV`](VERIFY-DEFINITIONS-3.md#def-p1c-srjv), [`P1C.swapC`](VERIFY-DEFINITIONS-3.md#def-p1c-swapc), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-linksph"></a>
**`FCJOINE.LINKSPH`** (line 397). for `d = 0` it is `{∅}`. for `m = d` it is `{∅}`.

```lean
def FCJOINE.LINKSPH : Prop :=
∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [FiniteDimensional ℝ U] [inst_3 : LinearOrder ι]
  (ρ : ι → U) (Φ : Finset (Finset ι)),
  F74.IsCompleteFan ⊤ ρ Φ →
    Nonempty (↑(P5C511S.Realization Φ) ≃ₜ ↑(Metric.sphere 0 1)) ∧
      (Module.finrank ℝ U = 0 → Φ = {∅}) ∧
        ∀ A ∈ Φ,
          A.card ≤ Module.finrank ℝ U ∧
            Nonempty (↑(P5C511S.Realization (F1.link Φ A)) ≃ₜ ↑(Metric.sphere 0 1)) ∧
              (A.card = Module.finrank ℝ U → F1.link Φ A = {∅})
```

Uses: [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

<a id="def-fcjoine-compr"></a>
**`FCJOINE.COMPR`** (line 404). `RC` is a map with the rule of the companion paper: `(b, y)` with `b = β(x)` goes to `(b', y)` with `λ_b' = γ λ_b` if `t_x ≤ h - 1`, and to `(b', -y)` with `λ_b' = -λ_b` if `t_x ≥ h`.

```lean
def FCJOINE.COMPR : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          FANJOIN.IsStar cs st →
            ∀ (RC : F16.CPFVtx B → F16.CPFVtx B),
              (∀ v ∈ F16.verts (F16.cpf cs χ),
                  ∀ (x : ℤ × B),
                    FANPLACE.Pl χ x →
                      0 ≤ x.1 →
                        x.1 ≤ ↑χ.order + 1 →
                          v.root = FANJOIN.bt χ x →
                            (RC v).root ∈ F16.aPos cs ∧
                              (x.1 ≤ ↑χ.order - 1 →
                                  (FANJOIN.lamb χ ω) (RC v).root =
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                        ((FANJOIN.lamb χ ω) v.root) ∧
                                    (RC v).pt = v.pt) ∧
                                (↑χ.order ≤ x.1 →
                                  (FANJOIN.lamb χ ω) (RC v).root = -(FANJOIN.lamb χ ω) v.root ∧ (RC v).pt = -v.pt)) ↔
                ∀ (x : ℤ × B),
                  FANPLACE.Pl χ x →
                    ∀ (g : W),
                      RC (FANJOIN.cl χ st x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x))) =
                        FANJOIN.cl χ st (x.1 + 2, x.2)
                          (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x))
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANJOIN.bt`](VERIFY-DEFINITIONS-2.md#def-fanjoin-bt), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANJOIN.lamb`](VERIFY-DEFINITIONS-2.md#def-fanjoin-lamb), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-mum"></a>
**`FCJOINE.muM`** (line 512). the number `exp(-2πi k/(mh + 2))`.

```lean
def FCJOINE.muM : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (k : ℤ) ↦
  Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k) / (↑m * ↑χ.order + 2))
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-kerc"></a>
**`FCJOINE.kerC`** (line 516). `ker(u - μ) ⊆ V ⊗ ℂ`.

```lean
def FCJOINE.kerC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℂ → Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (μ : ℂ) ↦
  Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) u)) μ
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fcjoine-isrw"></a>
**`FCJOINE.IsRw`** (line 520). `θ` is the map `R^j ∘ w` on the vertices of `CPF^(m)(W)`.

```lean
def FCJOINE.IsRw : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (m : ℕ) →
                Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)) →
                  ℤ × W → Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) (q : ℤ × W)
    (θ : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) ↦
  ∀ (v u : VIII1STEP.VS (P1OF.cpfL cs χ m)), ↑u = R3EVEN.fuAct cs q.2 ↑v → ↑(θ v) = ↑((R ^ q.1) u)
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fcjoine-isrr"></a>
**`FCJOINE.IsRr`** (line 525). `R` satisfies `ζ² ρ_ν(v) = ρ_ν(R v)`, `ν = 1, 2`.

```lean
def FCJOINE.IsRr : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) → (m : ℕ) → Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) ↦
  ∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)) (b : Bool),
    (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2)))
        ((ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (FUSSRAY.ray χ m b ↑v)) =
      FUSSRAY.ray χ m b ↑(R v)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-rotlab"></a>
**`FCJOINE.rotLab`** (line 626). the rotation of the labels of `CPF^(m)(W)`: `b^k ↦ b^(k+1)` for `k < m`; `b^m` and `-α_i` go to the images of `b` and of `-α_i` under `τ_0 τ_1`, with the colour `1`; a label is a pair (root, colour), and `-α_i` has the colour `1`.

```lean
def FCJOINE.rotLab : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) ↦
  if a.1 ∈ F16.positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (F49.tauC χ false (F49.tauC χ true a.1), 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F49.tauC`](VERIFY-DEFINITIONS-2.md#def-f49-tauc), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-fcjoine-labv"></a>
**`FCJOINE.labV`** (line 630). the label `a` of a vertex `(a, y)`.

```lean
def FCJOINE.labV : {B : Type} → FUSS.FussVtx B → (B →₀ ℝ) × ℕ :=
fun {B : Type} (v : FUSS.FussVtx B) ↦ (v.root, v.colour)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fcjoine-posn"></a>
**`FCJOINE.POSN`** (line 633). Section 9.2. `m ≥ 1`, `p` is the position of a label, `L = mh + 2`.

```lean
def FCJOINE.POSN : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        have h := ↑χ.order;
        have L := ↑m * h + 2;
        have p := fun (a : (B →₀ ℝ) × ℕ) ↦ ↑(P1OF.pos χ m a);
        (∀ a ∈ FUSS.labelsM cs m,
            0 ≤ p a ∧
              p a ≤ ↑m * h + 1 ∧
                FCJOINE.rotLab χ m a ∈ FUSS.labelsM cs m ∧ p (FCJOINE.rotLab χ m a) ≡ p a + h [ZMOD L]) ∧
          (m = 1 →
              (∀ a ∈ F16.aPos cs,
                  (F49.tauC χ true (F49.tauC χ false a), 1) ∈ FUSS.labelsM cs m ∧
                    p (F49.tauC χ true (F49.tauC χ false a), 1) ≡ p (a, 1) + 2 [ZMOD h + 2]) ∧
                ∀ a ∈ F16.aPos cs,
                  (p (a, 1) ≤ 1 → p (F49.tauC χ false (F49.tauC χ true a), 1) = p (a, 1) + h) ∧
                    (2 ≤ p (a, 1) → p (F49.tauC χ false (F49.tauC χ true a), 1) = p (a, 1) - 2)) ∧
            (∀ b ∈ F16.positiveRoots cs,
                2 ≤ p (b, 1) →
                  p (b, m) = p (b, 1) + (↑m - 1) * h ∧
                    FCJOINE.rotLab χ m (b, m) = (F49.tauC χ false (F49.tauC χ true b), 1) ∧
                      p (FCJOINE.rotLab χ m (b, m)) = p (b, 1) - 2 ∧ p (b, 1) - 2 ≡ p (b, 1) + ↑m * h [ZMOD L]) ∧
              (∃! R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)), FCJOINE.IsRr χ m R) ∧
                (∃! S₁ : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)),
                    ∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)),
                      FUSSRAY.cj (FUSSRAY.ray χ m false ↑v) = FUSSRAY.ray χ m false ↑(S₁ v)) ∧
                  ∀ (R S₁ : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
                    FCJOINE.IsRr χ m R →
                      (∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)),
                          FUSSRAY.cj (FUSSRAY.ray χ m false ↑v) = FUSSRAY.ray χ m false ↑(S₁ v)) →
                        (∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)),
                            FCJOINE.labV ↑(R⁻¹ v) = FCJOINE.rotLab χ m (FCJOINE.labV ↑v)) ∧
                          (∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)),
                              p (FCJOINE.labV ↑(S₁ v)) ≡ -p (FCJOINE.labV ↑v) [ZMOD L]) ∧
                            (∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)),
                                p (FCJOINE.labV ↑(((R ^ m)⁻¹ * S₁) v)) ≡ -2 - p (FCJOINE.labV ↑v) [ZMOD L]) ∧
                              (∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)), ↑(R⁻¹ v) = R3EVEN.fuR χ m ↑v) ∧
                                ∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)), ↑(((R ^ m)⁻¹ * S₁) v) = R3EVEN.fuS χ m ↑v
```

Uses: [`FCJOINE.labV`](VERIFY-DEFINITIONS-2.md#def-fcjoine-labv), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`FCJOINE.IsRr`](VERIFY-DEFINITIONS-2.md#def-fcjoine-isrr), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`F49.tauC`](VERIFY-DEFINITIONS-2.md#def-f49-tauc), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`FCJOINE.rotLab`](VERIFY-DEFINITIONS-2.md#def-fcjoine-rotlab), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-zc"></a>
**`FCJOINE.Zc`** (line 658). the cycles `x = ∑_σ x_σ σ` of dimension `s - 1`, `σ` in the facets of `K`.

```lean
@[reducible] def FCJOINE.Zc : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → Type :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (s : ℕ) ↦ ↥(F1.bd K (↑s - 1) (↑s - 2)).ker
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-fcjoine-cnt"></a>
**`FCJOINE.cnt`** (line 661). the printed signed count, for a point `q`.

```lean
def FCJOINE.cnt : {U V : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [inst_2 : LinearOrder V] →
        {s : ℕ} →
          Module.Basis (Fin (s + s)) ℝ U →
            (Lex (Bool × V) → U) → (K : Finset (Finset V)) → U → FCJOINE.Zc K s → FCJOINE.Zc K s → ℤ :=
fun {U V : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder V] {s : ℕ} (β : Module.Basis (Fin (s + s)) ℝ U)
    (ρ : Lex (Bool × V) → U) (K : Finset (Finset V)) (q : U) (x z : FCJOINE.Zc K s) ↦
  (-1) ^ s *
    ∑ σ ∈ LINKC.topX K s,
      ∑ τ ∈ LINKC.topX K s,
        if LINKG.Hit s ρ q (Finset.image (LINKC.mkL false) σ) (Finset.image (LINKC.mkL true) τ) then
          LINKG.sgJ β ρ (Finset.image (LINKC.mkL false) σ) (Finset.image (LINKC.mkL true) τ) * LINKC.ex (↑x) σ *
            LINKC.ex (↑z) τ
        else 0
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`FCJOINE.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoine-zc), [`LINKC.ex`](VERIFY-DEFINITIONS-2.md#def-linkc-ex), [`LINKG.sgJ`](VERIFY-DEFINITIONS-2.md#def-linkg-sgj), [`LINKG.Hit`](VERIFY-DEFINITIONS-2.md#def-linkg-hit), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-fcjoine-genpos"></a>
**`FCJOINE.GenPos`** (line 666). `q` is in general position: it is in no space spanned by fewer than `2 s` of the vectors `ρ_ν(O)`.

```lean
def FCJOINE.GenPos : {U V : Type} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] → [LinearOrder V] → ℕ → (Lex (Bool × V) → U) → Finset (Finset V) → U → Prop :=
fun {U V : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder V] (s : ℕ) (ρ : Lex (Bool × V) → U)
    (K : Finset (Finset V)) (q : U) ↦
  LINKG.Gen s ρ (LINKC.AX LINKC.mkL K false ∪ LINKC.AX LINKC.mkL K true) q
```

Uses: [`LINKC.AX`](VERIFY-DEFINITIONS-2.md#def-linkc-ax), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`LINKG.Gen`](VERIFY-DEFINITIONS-2.md#def-linkg-gen).

<a id="def-fcjoine-kp"></a>
**`FCJOINE.KP`** (line 677). `K = Orb_{Θ_H}(CPF(W)_Y)`.

```lean
def FCJOINE.KP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  VIII1STEP.OrbG (ROTCM.cpfOn cs χ Y) (VIII1STEP.ThetaH χ Y H)
```

Uses: [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.ThetaH`](VERIFY-DEFINITIONS-3.md#def-viii1step-thetah), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon).

<a id="def-fcjoine-er"></a>
**`FCJOINE.ER`** (line 680). `E` as a real space: the pairs `(x, y)` with `x + i y ∈ E`.

```lean
def FCJOINE.ER : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  Submodule.comap (VIII1STEP.cx (B →₀ ℝ)) (Submodule.restrictScalars ℝ (VIII1STEP.eigE χ Y H))
```

Uses: [`VIII1STEP.cx`](VERIFY-DEFINITIONS-3.md#def-viii1step-cx), [`VIII1STEP.eigE`](VERIFY-DEFINITIONS-3.md#def-viii1step-eige), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fcjoine-rhop"></a>
**`FCJOINE.rhoP`** (line 683). the vectors `ρ_ν(O)`, `ν = false, true`, in a real subspace `E`.

```lean
def FCJOINE.rhoP : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
              (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) → Lex (Bool × F16.AtomOf (F16.CPFVtx B)) → ↥E :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) ↦
  LINKC.rhoE E (F74.orbitSum (F74.xiRay χ k)) F74.RowIso.atomEmb
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LINKC.rhoE`](VERIFY-DEFINITIONS-2.md#def-linkc-rhoe), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-signcnt"></a>
**`FCJOINE.SIGNCNT`** (line 688). the signed count of formula (7.3) does not depend on the point `q` in general position.

```lean
def FCJOINE.SIGNCNT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)),
              (∀ t ∈ D, cs.IsReflection t) →
                Y = ROTCM.fixSet cs D →
                  ∀ (H : Set (ℤ × W)),
                    (∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) p.2) Y = Y) →
                      ∀ (s : ℕ),
                        s = Module.finrank ℂ ↥(VIII1STEP.eigE χ Y H) →
                          1 ≤ s →
                            F1.IsPure (FCJOINE.KP χ Y H) ∧
                              F1.dim (FCJOINE.KP χ Y H) = ↑s - 1 ∧
                                Module.finrank ℝ ↥(FCJOINE.ER χ Y H) = s + s ∧
                                  (∀ O ∈ F16.verts (FCJOINE.KP χ Y H),
                                      ∀ (ν : Bool),
                                        ↑(FCJOINE.rhoP χ k (FCJOINE.ER χ Y H) (LINKC.mkL ν O)) =
                                          ∑ v ∈ O.val, F74.xiRay χ k { half := ν, vtx := v }) ∧
                                    (∃ (q : ↥(FCJOINE.ER χ Y H)),
                                        FCJOINE.GenPos s (FCJOINE.rhoP χ k (FCJOINE.ER χ Y H)) (FCJOINE.KP χ Y H) q) ∧
                                      ∀ (β : Module.Basis (Fin (s + s)) ℝ ↥(FCJOINE.ER χ Y H))
                                        (x z : FCJOINE.Zc (FCJOINE.KP χ Y H) s) (q q' : ↥(FCJOINE.ER χ Y H)),
                                        FCJOINE.GenPos s (FCJOINE.rhoP χ k (FCJOINE.ER χ Y H)) (FCJOINE.KP χ Y H) q →
                                          FCJOINE.GenPos s (FCJOINE.rhoP χ k (FCJOINE.ER χ Y H)) (FCJOINE.KP χ Y H) q' →
                                            FCJOINE.cnt β (FCJOINE.rhoP χ k (FCJOINE.ER χ Y H)) (FCJOINE.KP χ Y H) q x
                                                z =
                                              FCJOINE.cnt β (FCJOINE.rhoP χ k (FCJOINE.ER χ Y H)) (FCJOINE.KP χ Y H) q'
                                                x z
```

Uses: [`FCJOINE.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoine-zc), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`VIII1STEP.eigE`](VERIFY-DEFINITIONS-3.md#def-viii1step-eige), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FCJOINE.cnt`](VERIFY-DEFINITIONS-2.md#def-fcjoine-cnt), [`FCJOINE.KP`](VERIFY-DEFINITIONS-2.md#def-fcjoine-kp), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FCJOINE.ER`](VERIFY-DEFINITIONS-2.md#def-fcjoine-er), [`FCJOINE.GenPos`](VERIFY-DEFINITIONS-2.md#def-fcjoine-genpos), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FCJOINE.rhoP`](VERIFY-DEFINITIONS-2.md#def-fcjoine-rhop), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fcjoine-ell"></a>
**`FCJOINE.ell`** (line 709). `ℓ(x) = n - dim Fix(x)`.

```lean
def FCJOINE.ell : {B W : Type} → [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → ℕ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (x : W) ↦
  Fintype.card B - Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) x - 1).ker
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fcjoine-cel"></a>
**`FCJOINE.cEl`** (line 712). 

```lean
def FCJOINE.cEl : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  (FANPLACE.gam χ)⁻¹
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam).

<a id="def-fcjoine-ispk"></a>
**`FCJOINE.IsPk`** (line 714). `(C; v_0, …, v_N)` is in `Park_c(N)`: `v_0 v_1 ⋯ v_N = c`, `∑ ℓ(v_i) = n`, and `C = g P` for the group `P` of the elements of `W` that fix `Fix(v_0)` pointwise.

```lean
def FCJOINE.IsPk : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (N : ℕ) → Set W × (Fin (N + 1) → W) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (N : ℕ)
    (p : Set W × (Fin (N + 1) → W)) ↦
  (List.ofFn p.2).prod = FCJOINE.cEl χ ∧
    ∑ i : Fin (N + 1), FCJOINE.ell cs (p.2 i) = Fintype.card B ∧
      ∃ (g : W),
        p.1 =
          {x : W |
            ∃ (u : W),
              (∀ (y : B →₀ ℝ),
                  ((F16.CoxeterSystem.geometricRepresentation cs) (p.2 0)) y = y →
                    ((F16.CoxeterSystem.geometricRepresentation cs) u) y = y) ∧
                x = g * u}
```

Uses: [`FCJOINE.ell`](VERIFY-DEFINITIONS-2.md#def-fcjoine-ell), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FCJOINE.cEl`](VERIFY-DEFINITIONS-2.md#def-fcjoine-cel).

<a id="def-fcjoine-kap"></a>
**`FCJOINE.kap`** (line 719). the rotation `κ(C; v_0, …, v_N) = (C b⁻¹; b v_0 b⁻¹, b, v_1, …, v_(N-1))`, `b = c v_N c⁻¹`.

```lean
def FCJOINE.kap : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (N : ℕ) → Set W × (Fin (N + 1) → W) → Set W × (Fin (N + 1) → W) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (N : ℕ)
    (p : Set W × (Fin (N + 1) → W)) ↦
  have b := FCJOINE.cEl χ * p.2 (Fin.last N) * (FCJOINE.cEl χ)⁻¹;
  ((fun (x : W) ↦ x * b⁻¹) '' p.1, fun (i : Fin (N + 1)) ↦
    if ↑i = 0 then b * p.2 0 * b⁻¹ else if ↑i = 1 then b else p.2 ⟨↑i - 1, ⋯⟩)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FCJOINE.cEl`](VERIFY-DEFINITIONS-2.md#def-fcjoine-cel).

<a id="def-fcjoine-dpk"></a>
**`FCJOINE.dpk`** (line 724). the action of `δ` by the conjugation `φ` of all entries.

```lean
def FCJOINE.dpk : {G : Type} → (G → G) → {N : ℕ} → Set G × (Fin (N + 1) → G) → Set G × (Fin (N + 1) → G) :=
fun {G : Type} (φ : G → G) {N : ℕ} (p : Set G × (Fin (N + 1) → G)) ↦ (φ '' p.1, fun (i : Fin (N + 1)) ↦ φ (p.2 i))
```

<a id="def-fcjoine-delpark"></a>
**`FCJOINE.DELPARK`** (line 727). `δ` permutes the simple roots, `δ α_i = α_(δ i)`, is an isometry of `V` and keeps the classes `I_0`, `I_1` (`δ` on `V` is `Finsupp.mapDomain δ`).

```lean
def FCJOINE.DELPARK : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (δ : Equiv.Perm B),
      (∀ (i j : B),
          FANPLACE.ip M (F16.simpleRoot (δ i)) (F16.simpleRoot (δ j)) =
            FANPLACE.ip M (F16.simpleRoot i) (F16.simpleRoot j)) →
        (∀ (i : B), χ.colour (δ i) = χ.colour i) →
          have D := Finsupp.mapDomain ⇑δ;
          (∀ (i : B), D (F16.simpleRoot i) = F16.simpleRoot (δ i)) ∧
            (∀ (e : Bool) (v : B →₀ ℝ),
                D (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod e)) v) =
                  ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod e)) (D v)) ∧
              (∀ (v : B →₀ ℝ),
                  D (((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) v) =
                    ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (D v)) ∧
                ∃! φ : W ≃* W,
                  (∀ (w : W) (v : B →₀ ℝ),
                      ((F16.CoxeterSystem.geometricRepresentation cs) (φ w)) (D v) =
                        D (((F16.CoxeterSystem.geometricRepresentation cs) w) v)) ∧
                    ∀ (N : ℕ),
                      1 ≤ N →
                        Set.BijOn (FCJOINE.dpk ⇑φ) {p : Set W × (Fin (N + 1) → W) | FCJOINE.IsPk χ N p}
                            {p : Set W × (Fin (N + 1) → W) | FCJOINE.IsPk χ N p} ∧
                          ∀ (p : Set W × (Fin (N + 1) → W)),
                            FCJOINE.IsPk χ N p →
                              FCJOINE.dpk (⇑φ) (FCJOINE.kap χ N p) = FCJOINE.kap χ N (FCJOINE.dpk (⇑φ) p)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FCJOINE.kap`](VERIFY-DEFINITIONS-2.md#def-fcjoine-kap), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FCJOINE.dpk`](VERIFY-DEFINITIONS-2.md#def-fcjoine-dpk), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FCJOINE.IsPk`](VERIFY-DEFINITIONS-2.md#def-fcjoine-ispk).

<a id="def-fcjoine-rhoc"></a>
**`FCJOINE.rhoC`** (line 786). the vector `ρ_ν(v)` of the vertex `v` in the copy `ν`; `V ⊗ ℂ` is written as the pairs of real and imaginary parts.

```lean
def FCJOINE.rhoC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦
  FUSSRAY.ray χ m a.cp a.vx
```

Uses: [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-fcjoine-conesf"></a>
**`FCJOINE.conesF`** (line 789). the set of the cones of the fan `Φ`.

```lean
def FCJOINE.conesF : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs →
              ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  {c : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ s ∈ Φ, c = F74.coneOf (FCJOINE.rhoC χ m) s}
```

Uses: [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FCJOINE.rhoC`](VERIFY-DEFINITIONS-2.md#def-fcjoine-rhoc), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fcjoine-linmaps"></a>
**`FCJOINE.LINMAPS`** (line 793). `n = 2`, `m ≥ 1`.

```lean
def FCJOINE.LINMAPS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B = 2 →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        1 ≤ m →
          ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
            F74.IsCompleteFan ⊤ (FCJOINE.rhoC χ m) Φ ∧
              (∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)), {a} ∈ Φ ↔ a.vx ∈ F16.verts (P1OF.cpfL cs χ m)) ∧
                (∀ (ν : Bool),
                    ∀ A ⊆ F16.verts (P1OF.cpfL cs χ m),
                      F74.coneOf (FCJOINE.rhoC χ m) (Finset.image (FUSSRED.Cop.mk ν) A) ∈ FCJOINE.conesF χ m Φ ↔
                        A ∈ P1OF.cpfL cs χ m) ∧
                  (∃ (R' : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))) (S' :
                      Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))),
                      REM8.IsAutV (P1OF.cpfL cs χ m) R' ∧
                        REM8.IsAutV (P1OF.cpfL cs χ m) S' ∧
                          REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) R' ∧
                            REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) S' ∧
                              (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                  REM8.fLab ↑(R' v) = REM8.fLab (R3EVEN.fuR χ m ↑v)) ∧
                                (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                    REM8.fLab ↑(S' v) = REM8.fLab (R3EVEN.fuS χ m ↑v)) ∧
                                  ∀ (R S₁ : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))),
                                    FCJOINE.IsRr χ m R →
                                      (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                          FUSSRAY.cj (FUSSRAY.ray χ m false ↑v) = FUSSRAY.ray χ m false ↑(S₁ v)) →
                                        R' = R⁻¹ ∧ S' = (R ^ m)⁻¹ * S₁) ∧
                    ∀ (R' S' : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))),
                      REM8.IsAutV (P1OF.cpfL cs χ m) R' →
                        REM8.IsAutV (P1OF.cpfL cs χ m) S' →
                          REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) R' →
                            REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) S' →
                              (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                  REM8.fLab ↑(R' v) = REM8.fLab (R3EVEN.fuR χ m ↑v)) →
                                (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                    REM8.fLab ↑(S' v) = REM8.fLab (R3EVEN.fuS χ m ↑v)) →
                                  ∀
                                    F ∈
                                      Subgroup.closure
                                        ({R', S'} ∪
                                          {T : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m)) |
                                            ∃ (w : W),
                                              ∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))), ↑(T v) = R3EVEN.fuAct cs w ↑v}),
                                    ∀ (ν : Bool),
                                      ∃ (L : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)),
                                        (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                            L (FUSSRAY.ray χ m ν ↑v) = FUSSRAY.ray χ m ν ↑(F v)) ∧
                                          (fun (c : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ ⇑L '' c) '' FCJOINE.conesF χ m Φ =
                                            FCJOINE.conesF χ m Φ
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FCJOINE.conesF`](VERIFY-DEFINITIONS-2.md#def-fcjoine-conesf), [`REM8.ComW`](VERIFY-DEFINITIONS-3.md#def-rem8-comw), [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`REM8.fLab`](VERIFY-DEFINITIONS-3.md#def-rem8-flab), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FCJOINE.rhoC`](VERIFY-DEFINITIONS-2.md#def-fcjoine-rhoc), [`REM8.IsAutV`](VERIFY-DEFINITIONS-3.md#def-rem8-isautv), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`FCJOINE.IsRr`](VERIFY-DEFINITIONS-2.md#def-fcjoine-isrr), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

<a id="def-fcjoine-pathm"></a>
**`FCJOINE.pathM`** (line 814). the adjacency matrix of a path with `n` nodes.

```lean
def FCJOINE.pathM : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ :=
fun (n : ℕ) ↦ Matrix.of fun (i j : Fin n) ↦ if ↑j = ↑i + 1 ∨ ↑j + 1 = ↑i then 1 else 0
```

<a id="def-fcjoine-pathev"></a>
**`FCJOINE.PATHEV`** (line 817). `2 cos(π/(h + 1))` is the largest eigenvalue of the adjacency matrix of a path with `h` nodes, `h ≥ 1`.

```lean
def FCJOINE.PATHEV : Prop :=
∀ (h : ℕ),
  1 ≤ h →
    Module.End.HasEigenvalue (Matrix.toLin' (FCJOINE.pathM h)) (2 * Real.cos (Real.pi / (↑h + 1))) ∧
      ∀ (r : ℝ), Module.End.HasEigenvalue (Matrix.toLin' (FCJOINE.pathM h)) r → r ≤ 2 * Real.cos (Real.pi / (↑h + 1))
```

Uses: [`FCJOINE.pathM`](VERIFY-DEFINITIONS-2.md#def-fcjoine-pathm).

## File `Library/Steps/Fiveflips1.lean`

<a id="def-fiveflips-isnext"></a>
**`FIVEFLIPS.IsNext`** (line 20). `b₁` is the next complement, `c` is the constant and `g e` is `c_e`.

```lean
structure FIVEFLIPS.IsNext {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b₁ : ℤ × B) (c : ℝ) (g : ℤ × B →₀ ℝ) : Prop
number of parameters: 14
fields:
  FIVEFLIPS.IsNext.cpl : VIII11C.Cpl χ (VIII11J.om M) st m N b
  FIVEFLIPS.IsNext.cpl₁ : VIII11C.Cpl χ (VIII11J.om M) st m N b₁
  FIVEFLIPS.IsNext.lo : b.1 + 2 ≤ b₁.1
  FIVEFLIPS.IsNext.hi : b₁.1 ≤ b.1 + ↑χ.order
  FIVEFLIPS.IsNext.pos : 0 < c
  FIVEFLIPS.IsNext.sup : ∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1
  FIVEFLIPS.IsNext.rel : c • FUSSPL.dv χ b₁ = -FUSSPL.dv χ b + g.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e
  FIVEFLIPS.IsNext.brk : VIII11M.bk χ b b₁ = -1 / c
constructor:
  FIVEFLIPS.IsNext.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {N : Set (ℤ × B)} {b b₁ : ℤ × B} {c : ℝ} {g : ℤ × B →₀ ℝ}
    (cpl : VIII11C.Cpl χ (VIII11J.om M) st m N b) (cpl₁ : VIII11C.Cpl χ (VIII11J.om M) st m N b₁) (lo : b.1 + 2 ≤ b₁.1)
    (hi : b₁.1 ≤ b.1 + ↑χ.order) (pos : 0 < c) (sup : ∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1)
    (rel : c • FUSSPL.dv χ b₁ = -FUSSPL.dv χ b + g.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e)
    (brk : VIII11M.bk χ b b₁ = -1 / c) : FIVEFLIPS.IsNext χ st m N b b₁ c g
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`VIII11M.bk`](VERIFY-DEFINITIONS.md#def-viii11m-bk), [`VIII11C.Cpl`](VERIFY-DEFINITIONS-3.md#def-viii11c-cpl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11J.om`](VERIFY-DEFINITIONS-3.md#def-viii11j-om), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Flevm.lean`

<a id="def-flevm-iscpfy"></a>
**`FLEVM.IsCPFY`** (line 21). `K` is the complex `CPF^(m)(W)_Y` of the print: its faces are the finite sets of classes `[x; y]` that lie in a facet of `CPF^(m)(W)` and all of whose vertices `[x; y]` have `y ∈ Y`.

```lean
def FLEVM.IsCPFY : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Submodule ℝ (B →₀ ℝ) → Finset (Finset (A3EASY.Vt B)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset (Finset (A3EASY.Vt B))) ↦
  ∀ (F : Finset (A3EASY.Vt B)), F ∈ K ↔ (∃ A ∈ VIII11M.Fcs χ st m, ↑F ⊆ A) ∧ ∀ v ∈ F, ∀ q ∈ v, q.2 ∈ Y
```

Uses: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Fliso1.lean`

<a id="def-fliso1-iscs"></a>
**`FLISO1.IsCS`** (line 24). chamber system: `a` is a basis of `E`, `o` its dual basis, `b` a finite family (zero vectors and repetitions are allowed), `h` a number.

```lean
structure FLISO1.IsCS {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [DecidableEq J] [Fintype ι]
  (a o : J → E) (b : ι → E) (h : ℝ) : Prop
number of parameters: 11
fields:
  FLISO1.IsCS.indep : LinearIndependent ℝ a
  FLISO1.IsCS.span : Submodule.span ℝ (Set.range a) = ⊤
  FLISO1.IsCS.dual : ∀ (i j : J), inner ℝ (a i) (o j) = if i = j then 1 else 0
  FLISO1.IsCS.nonneg : ∀ (i : ι) (j : J), 0 ≤ inner ℝ (b i) (o j)
  FLISO1.IsCS.simple : ∀ (j : J), ∃ (i : ι), b i = a j
  FLISO1.IsCS.sum : ∀ (v : E), ∑ i : ι, inner ℝ (b i) v • b i = h • v
constructor:
  FLISO1.IsCS.mk {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [DecidableEq J] [Fintype ι]
    {a o : J → E} {b : ι → E} {h : ℝ} (indep : LinearIndependent ℝ a) (span : Submodule.span ℝ (Set.range a) = ⊤)
    (dual : ∀ (i j : J), inner ℝ (a i) (o j) = if i = j then 1 else 0)
    (nonneg : ∀ (i : ι) (j : J), 0 ≤ inner ℝ (b i) (o j)) (simple : ∀ (j : J), ∃ (i : ι), b i = a j)
    (sum : ∀ (v : E), ∑ i : ι, inner ℝ (b i) v • b i = h • v) : FLISO1.IsCS a o b h
```

<a id="def-fliso1-pc"></a>
**`FLISO1.Pc`** (line 33). the open chamber `E_+`.

```lean
def FLISO1.Pc : {E : Type} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → {J : Type} → (J → E) → Set E :=
fun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type} (a : J → E) ↦
  {x : E | ∀ (j : J), 0 < inner ℝ (a j) x}
```

<a id="def-fliso1-rper"></a>
**`FLISO1.RPer`** (line 37). real period function of a chamber system.

```lean
structure FLISO1.RPer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype ι]
  [CompleteSpace E] (a : J → E) (b : ι → E) (h : ℝ) (p : E → ℝ) : Prop
number of parameters: 11
fields:
  FLISO1.RPer.cont : ContinuousOn p (closure (FLISO1.Pc a))
  FLISO1.RPer.smooth : ContDiffOn ℝ 2 p (FLISO1.Pc a)
  FLISO1.RPer.sys : ∀ x ∈ FLISO1.Pc a,
      ∀ (ξ : E),
        (fderiv ℝ (gradient p) x) ξ =
          (1 / 2) • ∑ i : ι with b i ≠ 0, (inner ℝ (b i) ξ / inner ℝ (b i) x * inner ℝ (b i) (gradient p x)) • b i
  FLISO1.RPer.euler : ∀ x ∈ FLISO1.Pc a, inner ℝ x (gradient p x) = (h + 2) / 2 * p x
constructor:
  FLISO1.RPer.mk {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype ι] [CompleteSpace E]
    {a : J → E} {b : ι → E} {h : ℝ} {p : E → ℝ} (cont : ContinuousOn p (closure (FLISO1.Pc a)))
    (smooth : ContDiffOn ℝ 2 p (FLISO1.Pc a))
    (sys :
      ∀ x ∈ FLISO1.Pc a,
        ∀ (ξ : E),
          (fderiv ℝ (gradient p) x) ξ =
            (1 / 2) • ∑ i : ι with b i ≠ 0, (inner ℝ (b i) ξ / inner ℝ (b i) x * inner ℝ (b i) (gradient p x)) • b i)
    (euler : ∀ x ∈ FLISO1.Pc a, inner ℝ x (gradient p x) = (h + 2) / 2 * p x) : FLISO1.RPer a b h p
```

Uses: [`FLISO1.Pc`](VERIFY-DEFINITIONS-2.md#def-fliso1-pc).

<a id="def-fliso1-wall"></a>
**`FLISO1.Wall`** (line 44). the wall `E^j`, the orthogonal complement of `a_j`.

```lean
@[reducible] def FLISO1.Wall : {E : Type} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → {J : Type} → (J → E) → J → Submodule ℝ E :=
fun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type} (a : J → E) (j : J) ↦ (ℝ ∙ a j)ᗮ
```

<a id="def-fliso1-isfr"></a>
**`FLISO1.IsFr`** (line 56). `f = (f_a)` is a frame at the regular point `e`: each `f_a` is a period function near `e`, and each period function near `e` is, near `e`, exactly one linear combination of the `f_a`.

```lean
def FLISO1.IsFr : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → {A : Type} → [Fintype A] → ((B → ℂ) → A → ℂ) → ↑(CLCHART.Reg cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (f : (B → ℂ) → A → ℂ) (e : ↑(CLCHART.Reg cs)) ↦
  (∀ (a : A), CLFOLDOPP.IsSol cs χ (fun (z : B → ℂ) ↦ f z a) (CLFOLDOPP.vc cs ↑e)) ∧
    ∀ (g : (B → ℂ) → ℂ),
      CLFOLDOPP.IsSol cs χ g (CLFOLDOPP.vc cs ↑e) →
        ∃! c : A → ℂ, g =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] fun (z : B → ℂ) ↦ ∑ a : A, c a * f z a
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

<a id="def-fliso1-frpre"></a>
**`FLISO1.FrPre`** (line 61). the pairs `(e, f)`, `f` a frame at `e`.

```lean
def FLISO1.FrPre : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (A : Type) → [Fintype A] → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : Type) [Fintype A] ↦
  { q : ↑(CLCHART.Reg cs) × ((B → ℂ) → A → ℂ) // FLISO1.IsFr cs χ q.2 q.1 }
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr).

<a id="def-fliso1-frsetoid"></a>
**`FLISO1.frSetoid`** (line 64). two frames are equal if they agree near the point.

```lean
@[instance_reducible] def FLISO1.frSetoid : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (A : Type) → [inst_4 : Fintype A] → Setoid (FLISO1.FrPre cs χ A) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : Type) [Fintype A] ↦
  { r := fun (q q' : FLISO1.FrPre cs χ A) ↦ (↑q).1 = (↑q').1 ∧ (↑q).2 =ᶠ[nhds (CLFOLDOPP.vc cs ↑(↑q).1)] (↑q').2,
    iseqv := ⋯ }
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.FrPre`](VERIFY-DEFINITIONS-2.md#def-fliso1-frpre).

<a id="def-fliso1-ut"></a>
**`FLISO1.UT`** (line 69). `Ũ_A`: the pairs of a regular point and a frame there.

```lean
def FLISO1.UT : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (A : Type) → [Fintype A] → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : Type) [Fintype A] ↦
  Quotient (FLISO1.frSetoid cs χ A)
```

Uses: [`FLISO1.frSetoid`](VERIFY-DEFINITIONS-2.md#def-fliso1-frsetoid), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.FrPre`](VERIFY-DEFINITIONS-2.md#def-fliso1-frpre).

<a id="def-fliso1-mku"></a>
**`FLISO1.mkU`** (line 72). the point `(e, f)` of `Ũ_A`.

```lean
def FLISO1.mkU : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                {A : Type} →
                  [inst_4 : Fintype A] →
                    (e : ↑(CLCHART.Reg cs)) → (f : (B → ℂ) → A → ℂ) → FLISO1.IsFr cs χ f e → FLISO1.UT cs χ A :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ)
    (h : FLISO1.IsFr cs χ f e) ↦
  ⟦⟨(e, f), h⟩⟧
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.frSetoid`](VERIFY-DEFINITIONS-2.md#def-fliso1-frsetoid), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.FrPre`](VERIFY-DEFINITIONS-2.md#def-fliso1-frpre).

<a id="def-fliso1-insttopologicalspaceut"></a>
**`FLISO1.instTopologicalSpaceUT`** (line 75). the neighbourhoods of `(e, f)` are the sets of the `(e', f)` with `e'` near `e`.

```lean
@[instance_reducible] def FLISO1.instTopologicalSpaceUT : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (A : Type) → [inst_4 : Fintype A] → TopologicalSpace (FLISO1.UT cs χ A) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : Type) [Fintype A] ↦
  {
    IsOpen := fun (S : Set (FLISO1.UT cs χ A)) ↦
      ∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
        FLISO1.mkU cs χ e f h ∈ S →
          ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e, ∀ (h' : FLISO1.IsFr cs χ f e'), FLISO1.mkU cs χ e' f h' ∈ S,
    isOpen_univ := ⋯, isOpen_inter := ⋯, isOpen_sUnion := ⋯ }
```

Uses: [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-ut-pt"></a>
**`FLISO1.UT.pt`** (line 85). the point `e` of `(e, f)`.

```lean
def FLISO1.UT.pt : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → {A : Type} → [inst_4 : Fintype A] → FLISO1.UT cs χ A → ↑(CLCHART.Reg cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] ↦
  Quotient.lift (fun (q : FLISO1.FrPre cs χ A) ↦ (↑q).1) ⋯
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.frSetoid`](VERIFY-DEFINITIONS-2.md#def-fliso1-frsetoid), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.FrPre`](VERIFY-DEFINITIONS-2.md#def-fliso1-frpre).

<a id="def-fliso1-ut-val"></a>
**`FLISO1.UT.val`** (line 88). the value `f(e)` of `(e, f)`.

```lean
def FLISO1.UT.val : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → {A : Type} → [inst_4 : Fintype A] → FLISO1.UT cs χ A → A → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] ↦
  Quotient.lift (fun (q : FLISO1.FrPre cs χ A) ↦ (↑q).2 (CLFOLDOPP.vc cs ↑(↑q).1)) ⋯
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.frSetoid`](VERIFY-DEFINITIONS-2.md#def-fliso1-frsetoid), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.FrPre`](VERIFY-DEFINITIONS-2.md#def-fliso1-frpre).

<a id="def-fliso1-ut-act"></a>
**`FLISO1.UT.act`** (line 120). `g (e, f) = (g e, f ∘ g⁻¹)`.

```lean
def FLISO1.UT.act : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              {χ : F16.Bicolouring cs} → {A : Type} → [inst_4 : Fintype A] → W → FLISO1.UT cs χ A → FLISO1.UT cs χ A :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    {χ : F16.Bicolouring cs} {A : Type} [Fintype A] (g : W) ↦
  Quotient.lift
    (fun (q : FLISO1.FrPre cs χ A) ↦ FLISO1.mkU cs χ (g • (↑q).1) (fun (z : B → ℂ) ↦ (↑q).2 ((CLHREAL.wC cs g⁻¹) z)) ⋯)
    ⋯
```

Uses: [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`FLISO1.frSetoid`](VERIFY-DEFINITIONS-2.md#def-fliso1-frsetoid), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`FLISO1.FrPre`](VERIFY-DEFINITIONS-2.md#def-fliso1-frpre).

<a id="def-fliso1-instmulactionut"></a>
**`FLISO1.instMulActionUT`** (line 132). 

```lean
@[instance_reducible] def FLISO1.instMulActionUT : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              {χ : F16.Bicolouring cs} → {A : Type} → [inst_4 : Fintype A] → MulAction W (FLISO1.UT cs χ A) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    {χ : F16.Bicolouring cs} {A : Type} [Fintype A] ↦
  { smul := fun (g : W) (m : FLISO1.UT cs χ A) ↦ FLISO1.UT.act cs g m, mul_smul := ⋯, one_smul := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UT.act`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-act), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-ua"></a>
**`FLISO1.UA`** (line 155). `U_A = Ũ_A / W`, with the quotient topology.

```lean
@[reducible] def FLISO1.UA : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (A : Type) → [Fintype A] → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : Type) [Fintype A] ↦
  MulAction.orbitRel.Quotient W (FLISO1.UT cs χ A)
```

Uses: [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-cl"></a>
**`FLISO1.cl`** (line 158). the class `[e, f]`.

```lean
def FLISO1.cl : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → {A : Type} → [inst_4 : Fintype A] → FLISO1.UT cs χ A → FLISO1.UA cs χ A :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (m : FLISO1.UT cs χ A) ↦
  Quotient.mk'' m
```

Uses: [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-ua-pl"></a>
**`FLISO1.UA.pl`** (line 161). the place of `[e, f]`.

```lean
def FLISO1.UA.pl : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → {A : Type} → [inst_4 : Fintype A] → FLISO1.UA cs χ A → CLFOLDOPP.Orb cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] ↦
  Quotient.lift (fun (m : FLISO1.UT cs χ A) ↦ CLFOLDOPP.oc cs (FLISO1.UT.pt cs χ m)) ⋯
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.UT.pt`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-pt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-ua-val"></a>
**`FLISO1.UA.val`** (line 166). the value of `[e, f]`.

```lean
def FLISO1.UA.val : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → {A : Type} → [inst_4 : Fintype A] → FLISO1.UA cs χ A → A → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] ↦
  Quotient.lift (FLISO1.UT.val cs χ) ⋯
```

Uses: [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-fliso1-isflatm"></a>
**`FLISO1.IsFlatM`** (line 171). a flat map on the set `N`.

```lean
def FLISO1.IsFlatM : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                {A : Type} → [inst_4 : Fintype A] → Set (A → ℂ) → ((A → ℂ) → FLISO1.UA cs χ A) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (N : Set (A → ℂ)) (F : (A → ℂ) → FLISO1.UA cs χ A) ↦
  ContinuousOn F N ∧ ∀ w ∈ N, FLISO1.UA.val cs χ (F w) = w
```

Uses: [`FLISO1.UA.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua-val), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-iscont"></a>
**`FLISO1.IsCont`** (line 181). `F` is a continuation along the path `γ` on `[0,1]`: `F s` is a period function near `γ s`, and for `s'` near `s` the functions `F s'` and `F s` are equal near `γ s'`.

```lean
def FLISO1.IsCont : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (ℝ → ↑(CLCHART.Reg cs)) → (ℝ → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (γ : ℝ → ↑(CLCHART.Reg cs)) (F : ℝ → (B → ℂ) → ℂ) ↦
  (∀ s ∈ Set.Icc 0 1, CLFOLDOPP.IsSol cs χ (F s) (CLFOLDOPP.vc cs ↑(γ s))) ∧
    ∀ s ∈ Set.Icc 0 1, ∀ᶠ (s' : ℝ) in nhdsWithin s (Set.Icc 0 1), F s' =ᶠ[nhds (CLFOLDOPP.vc cs ↑(γ s'))] F s
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

<a id="def-fliso1-iscontf"></a>
**`FLISO1.IsContF`** (line 185). `Φ s`, `0 ≤ s ≤ 1`, is the continuation of the family `Φ 0` along the path `γ`.

```lean
def FLISO1.IsContF : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → {A : Type} → (ℝ → ↑(CLCHART.Reg cs)) → (ℝ → (B → ℂ) → A → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} (γ : ℝ → ↑(CLCHART.Reg cs)) (Φ : ℝ → (B → ℂ) → A → ℂ) ↦
  ∀ (a : A), FLISO1.IsCont cs χ γ fun (s : ℝ) (z : B → ℂ) ↦ Φ s z a
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.IsCont`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscont), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-fliso1-istr"></a>
**`FLISO1.IsTr`** (line 188). `T (e, f) = (γ 1, f)`, with `f` continued along the path `γ`, for the path `γ = γ_e` that is given by `path`.

```lean
def FLISO1.IsTr : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                {A : Type} →
                  [inst_4 : Fintype A] →
                    (↑(CLCHART.Reg cs) → (ℝ → ↑(CLCHART.Reg cs)) → Prop) →
                      (FLISO1.UT cs χ A → FLISO1.UT cs χ A) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (path : ↑(CLCHART.Reg cs) → (ℝ → ↑(CLCHART.Reg cs)) → Prop)
    (T : FLISO1.UT cs χ A → FLISO1.UT cs χ A) ↦
  ∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e) (γ : ℝ → ↑(CLCHART.Reg cs)),
    path e γ →
      ∀ (Φ : ℝ → (B → ℂ) → A → ℂ),
        FLISO1.IsContF cs χ γ Φ →
          Φ 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] f →
            ∃ (h' : FLISO1.IsFr cs χ (Φ 1) (γ 1)), T (FLISO1.mkU cs χ e f h) = FLISO1.mkU cs χ (γ 1) (Φ 1) h'
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.IsContF`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscontf), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-ispb"></a>
**`FLISO1.IsPB`** (line 192). the functions `p_j`: period functions on `V_+ + iV`, continuous on the closure, with `p_j(ω_j) = c_j` and `p_j(ω_i) = 0` for `i ≠ j`.

```lean
def FLISO1.IsPB : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → ℝ) → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (c : B → ℝ) (p : B → (B → ℂ) → ℂ) ↦
  (∀ (j : B), (∀ z ∈ OBEDGE.tube M, CLFOLDOPP.IsSol cs χ (p j) z) ∧ ContinuousOn (p j) (closure (OBEDGE.tube M))) ∧
    ∀ (i j : B), p j (CLFOLDOPP.cv (ω i)) = if i = j then ↑(c j) else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-fliso1-isrc"></a>
**`FLISO1.IsRC`** (line 196). a choice of a real vector space `R e` of period functions near `e`, for each regular `e`: (a) on `V_+ + iV` it is the real span of the `p^O_j`, `p^O_j = p_j` for the colour `true` and `i p_j` for the colour `false`; (b) continuation along each path maps `R` at the start onto `R` at the end; (c) `f ∘ g⁻¹ ∈ R (g e)` for `f ∈ R e`.

```lean
structure FLISO1.IsRC {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) :
  Prop
number of parameters: 11
fields:
  FLISO1.IsRC.sol : ∀ (e : ↑(CLCHART.Reg cs)), ∀ f ∈ R e, CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑e)
  FLISO1.IsRC.germ : ∀ (e : ↑(CLCHART.Reg cs)),
      ∀ f ∈ R e, ∀ (g : (B → ℂ) → ℂ), f =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] g → g ∈ R e
  FLISO1.IsRC.zero : ∀ (e : ↑(CLCHART.Reg cs)), (fun (x : B → ℂ) ↦ 0) ∈ R e
  FLISO1.IsRC.lin : ∀ (e : ↑(CLCHART.Reg cs)),
      ∀ f ∈ R e, ∀ g ∈ R e, ∀ (a b : ℝ), (fun (z : B → ℂ) ↦ ↑a * f z + ↑b * g z) ∈ R e
  FLISO1.IsRC.tube : ∀ (e : ↑(CLCHART.Reg cs)),
      CLFOLDOPP.vc cs ↑e ∈ OBEDGE.tube M →
        ∀ (f : (B → ℂ) → ℂ),
          f ∈ R e ↔
            ∃ (c : B → ℝ),
              f =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] fun (z : B → ℂ) ↦
                ∑ i : B, ↑(c i) * ((if χ.colour i = true then 1 else Complex.I) * p i z)
  FLISO1.IsRC.path : ∀ (γ : ℝ → ↑(CLCHART.Reg cs)),
      ContinuousOn γ (Set.Icc 0 1) → ∀ (F : ℝ → (B → ℂ) → ℂ), FLISO1.IsCont cs χ γ F → (F 0 ∈ R (γ 0) ↔ F 1 ∈ R (γ 1))
  FLISO1.IsRC.act : ∀ (g : W) (e : ↑(CLCHART.Reg cs)),
      ∀ f ∈ R e, (fun (z : B → ℂ) ↦ f ((CLHREAL.wC cs g⁻¹) z)) ∈ R (g • e)
constructor:
  FLISO1.IsRC.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {p : B → (B → ℂ) → ℂ} {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)}
    (sol : ∀ (e : ↑(CLCHART.Reg cs)), ∀ f ∈ R e, CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑e))
    (germ : ∀ (e : ↑(CLCHART.Reg cs)), ∀ f ∈ R e, ∀ (g : (B → ℂ) → ℂ), f =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] g → g ∈ R e)
    (zero : ∀ (e : ↑(CLCHART.Reg cs)), (fun (x : B → ℂ) ↦ 0) ∈ R e)
    (lin : ∀ (e : ↑(CLCHART.Reg cs)), ∀ f ∈ R e, ∀ g ∈ R e, ∀ (a b : ℝ), (fun (z : B → ℂ) ↦ ↑a * f z + ↑b * g z) ∈ R e)
    (tube :
      ∀ (e : ↑(CLCHART.Reg cs)),
        CLFOLDOPP.vc cs ↑e ∈ OBEDGE.tube M →
          ∀ (f : (B → ℂ) → ℂ),
            f ∈ R e ↔
              ∃ (c : B → ℝ),
                f =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] fun (z : B → ℂ) ↦
                  ∑ i : B, ↑(c i) * ((if χ.colour i = true then 1 else Complex.I) * p i z))
    (path :
      ∀ (γ : ℝ → ↑(CLCHART.Reg cs)),
        ContinuousOn γ (Set.Icc 0 1) →
          ∀ (F : ℝ → (B → ℂ) → ℂ), FLISO1.IsCont cs χ γ F → (F 0 ∈ R (γ 0) ↔ F 1 ∈ R (γ 1)))
    (act : ∀ (g : W) (e : ↑(CLCHART.Reg cs)), ∀ f ∈ R e, (fun (z : B → ℂ) ↦ f ((CLHREAL.wC cs g⁻¹) z)) ∈ R (g • e)) :
    FLISO1.IsRC cs χ p R
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`FLISO1.IsCont`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscont), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso1-rep"></a>
**`FLISO1.ReP`** (line 207). the pairs with a real frame: all members are in the real form `R`.

```lean
def FLISO1.ReP : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              {A : Type} →
                [inst_4 : Fintype A] →
                  {χ : F16.Bicolouring cs} → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → FLISO1.UT cs χ A → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    {A : Type} [Fintype A] {χ : F16.Bicolouring cs} (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (m : FLISO1.UT cs χ A) ↦
  ∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
    m = FLISO1.mkU cs χ e f h → ∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e
```

Uses: [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-reu"></a>
**`FLISO1.ReU`** (line 210). a class with a real frame.

```lean
def FLISO1.ReU : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              {A : Type} →
                [inst_4 : Fintype A] →
                  {χ : F16.Bicolouring cs} → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → FLISO1.UA cs χ A → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    {A : Type} [Fintype A] {χ : F16.Bicolouring cs} (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (u : FLISO1.UA cs χ A) ↦
  ∃ (m : FLISO1.UT cs χ A), u = FLISO1.cl cs χ m ∧ FLISO1.ReP cs R m
```

Uses: [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.ReP`](VERIFY-DEFINITIONS-2.md#def-fliso1-rep), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-hh"></a>
**`FLISO1.hh`** (line 213). the change of the values by the flow.

```lean
def FLISO1.hh : {A : Type} → ℝ → (A → ℂ) → A → ℂ :=
fun {A : Type} (r : ℝ) (w : A → ℂ) (a : A) ↦ ↑(w a).re + Complex.I * ↑(Real.exp (-r)) * ↑(w a).im
```

<a id="def-fliso1-hk"></a>
**`FLISO1.hk`** (line 216). `w ↦ e^{-r} Re w + i Im w`.

```lean
def FLISO1.hk : {A : Type} → ℝ → (A → ℂ) → A → ℂ :=
fun {A : Type} (r : ℝ) (w : A → ℂ) (a : A) ↦ ↑(Real.exp (-r)) * ↑(w a).re + Complex.I * ↑(w a).im
```

<a id="def-fliso1-isfam"></a>
**`FLISO1.IsFam`** (line 219). `P_r`, `r ∈ ℝ`, is a family of maps of the part `S` of `U_A` into itself, jointly continuous, `P_0 = 1`, that changes the values by `p_r`.

```lean
def FLISO1.IsFam : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                {A : Type} →
                  [inst_4 : Fintype A] →
                    Set (FLISO1.UA cs χ A) → (ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A) → (ℝ → (A → ℂ) → A → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (S : Set (FLISO1.UA cs χ A))
    (P : ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A) (p : ℝ → (A → ℂ) → A → ℂ) ↦
  (∀ (r : ℝ), Set.MapsTo (P r) S S) ∧
    ContinuousOn (fun (q : ℝ × FLISO1.UA cs χ A) ↦ P q.1 q.2) (Set.univ ×ˢ S) ∧
      (∀ u ∈ S, P 0 u = u) ∧ ∀ (r : ℝ), ∀ u ∈ S, FLISO1.UA.val cs χ (P r u) = p r (FLISO1.UA.val cs χ u)
```

Uses: [`FLISO1.UA.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua-val), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-isfamt"></a>
**`FLISO1.IsFamT`** (line 223). the same for the pairs, on `Ũ_A`.

```lean
def FLISO1.IsFamT : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                {A : Type} →
                  [inst_4 : Fintype A] →
                    Set (FLISO1.UT cs χ A) → (ℝ → FLISO1.UT cs χ A → FLISO1.UT cs χ A) → (ℝ → (A → ℂ) → A → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (S : Set (FLISO1.UT cs χ A))
    (P : ℝ → FLISO1.UT cs χ A → FLISO1.UT cs χ A) (p : ℝ → (A → ℂ) → A → ℂ) ↦
  (∀ (r : ℝ), Set.MapsTo (P r) S S) ∧
    ContinuousOn (fun (q : ℝ × FLISO1.UT cs χ A) ↦ P q.1 q.2) (Set.univ ×ˢ S) ∧
      (∀ u ∈ S, P 0 u = u) ∧ ∀ (r : ℝ), ∀ u ∈ S, FLISO1.UT.val cs χ (P r u) = p r (FLISO1.UT.val cs χ u)
```

Uses: [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-fliso1-nm"></a>
**`FLISO1.nm`** (line 227). `|v|_x = max_{b > 0} |b(v)| / |b(x)|`.

```lean
def FLISO1.nm : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → (B → ℂ) → (B → ℂ) → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (x v : B → ℂ) ↦
  ‖fun (b : ↥(CLHREAL.PR cs)) ↦ (CLFOLDOPP.pr M ↑b) v / (CLFOLDOPP.pr M ↑b) x‖
```

Uses: [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr).

<a id="def-fliso1-ups"></a>
**`FLISO1.Ups`** (line 230). 

```lean
def FLISO1.Ups : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → (B → ℂ) → (B → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (x ξ v : B → ℂ) ↦
  ∑ u ∈ CLHREAL.PR cs, ((CLFOLDOPP.pr M u) ξ * (CLFOLDOPP.pr M u) v / (CLFOLDOPP.pr M u) x) • CLFOLDOPP.cv u
```

Uses: [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv).

<a id="def-fliso1-isj"></a>
**`FLISO1.IsJ`** (line 232). `J` is the map `j_x`: `∂_{j_x v} f = conj (∂_v f)` at `x = e` for all `f ∈ R e`.

```lean
def FLISO1.IsJ : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → ↑(CLCHART.Reg cs) → ((B → ℂ) → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (e : ↑(CLCHART.Reg cs)) (J : (B → ℂ) → B → ℂ) ↦
  ∀ f ∈ R e,
    ∀ (v : B → ℂ), (fderiv ℂ f (CLFOLDOPP.vc cs ↑e)) (J v) = (starRingEnd ℂ) ((fderiv ℂ f (CLFOLDOPP.vc cs ↑e)) v)
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-fliso1-len"></a>
**`FLISO1.len`** (line 236). the length of the path for the norms `|·|_x`.

```lean
def FLISO1.len : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → (ℝ → B → ℂ) → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (γ : ℝ → B → ℂ) ↦
  ∫ (s : ℝ) in 0..1, FLISO1.nm cs (γ s) (derivWithin γ (Set.Icc 0 1) s)
```

Uses: [`FLISO1.nm`](VERIFY-DEFINITIONS-2.md#def-fliso1-nm).

<a id="def-fliso1-hs"></a>
**`FLISO1.Hs`** (line 239). the half space `Re w_a > 0` for all `a`.

```lean
def FLISO1.Hs : (A : Type) → Set (A → ℂ) :=
fun (A : Type) ↦ {w : A → ℂ | ∀ (a : A), 0 < (w a).re}
```

<a id="def-fliso1-po"></a>
**`FLISO1.pO`** (line 242). the functions `p^O_j`: `p_j` for the colour `true`, `i p_j` for the colour `false`.

```lean
def FLISO1.pO : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ)
    (z : B → ℂ) (j : B) ↦
  (if χ.colour j = true then 1 else Complex.I) * p j z
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fliso1-isbase"></a>
**`FLISO1.IsBase`** (line 245). `G` is flat on the half space, and `G(w) = [e^{-iε} x, p^O]` at `w = p^O(e^{-iε} x)`, for `x ∈ V_+` and `0 < ε < π / L`.

```lean
def FLISO1.IsBase : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → (B → ℂ) → ℂ) → ((B → ℂ) → FLISO1.UA cs χ B) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (G : (B → ℂ) → FLISO1.UA cs χ B) ↦
  FLISO1.IsFlatM cs χ (FLISO1.Hs B) G ∧
    ∀ (x : B →₀ ℝ) (ε : ℝ) (e : ↑(CLCHART.Reg cs)),
      (∀ (j : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) x) →
        0 < ε →
          ε < Real.pi / (↑χ.order + 2) →
            CLFOLDOPP.vc cs ↑e = Complex.exp (-↑ε * Complex.I) • CLFOLDOPP.cv x →
              ∃ (h : FLISO1.IsFr cs χ (FLISO1.pO cs χ p) e),
                G (FLISO1.pO cs χ p (CLFOLDOPP.vc cs ↑e)) = FLISO1.cl cs χ (FLISO1.mkU cs χ e (FLISO1.pO cs χ p) h)
```

Uses: [`FLISO1.pO`](VERIFY-DEFINITIONS-2.md#def-fliso1-po), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO1.Hs`](VERIFY-DEFINITIONS-2.md#def-fliso1-hs), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.IsFlatM`](VERIFY-DEFINITIONS-2.md#def-fliso1-isflatm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso1-clcs"></a>
**`FLISO1.ClCS`** (line 257). Definition VI.4, Lemma VI.5, Lemma VI.6, Lemma VI.7 for one chamber system with the number `h`.

```lean
def FLISO1.ClCS : (E : Type) →
  [inst : NormedAddCommGroup E] →
    [InnerProductSpace ℝ E] →
      [CompleteSpace E] →
        (J ι : Type) → [Fintype J] → [DecidableEq J] → [Fintype ι] → (J → E) → (J → E) → (ι → E) → ℝ → Prop :=
fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (J ι : Type) [Fintype J] [DecidableEq J]
    [Fintype ι] (a o : J → E) (b : ι → E) (h : ℝ) ↦
  (∀ (i : ι), b i = ∑ j : J, inner ℝ (b i) (o j) • a j ∧ ∀ x ∈ FLISO1.Pc a, b i ≠ 0 → 0 < inner ℝ (b i) x) ∧
    (∀ (j : J),
        FLISO1.IsCS (fun (k : { k : J // k ≠ j }) ↦ (FLISO1.Wall a j).orthogonalProjectionOnto (a ↑k))
            (fun (k : { k : J // k ≠ j }) ↦ (FLISO1.Wall a j).orthogonalProjectionOnto (o ↑k))
            (fun (i : ι) ↦ (FLISO1.Wall a j).orthogonalProjectionOnto (b i)) h ∧
          (∀ (k : J), k ≠ j → ↑((FLISO1.Wall a j).orthogonalProjectionOnto (o k)) = o k) ∧
            ∀ (y : ↥(FLISO1.Wall a j)),
              ((y ∈ FLISO1.Pc fun (k : { k : J // k ≠ j }) ↦ (FLISO1.Wall a j).orthogonalProjectionOnto (a ↑k)) ↔
                  ∀ (k : J), k ≠ j → 0 < inner ℝ (a k) ↑y) ∧
                (y ∈
                    closure
                      (FLISO1.Pc fun (k : { k : J // k ≠ j }) ↦ (FLISO1.Wall a j).orthogonalProjectionOnto (a ↑k)) ↔
                  ↑y ∈ closure (FLISO1.Pc a))) ∧
      (0 < h →
          ∀ (p : E → ℝ),
            FLISO1.RPer a b h p →
              (∀ x ∈ FLISO1.Pc a, ∀ u ∈ closure (FLISO1.Pc a), ‖gradient p x‖ ≤ ‖gradient p (x + u)‖) ∧
                (∀ (r : ℝ), ∃ (K : ℝ), ∀ x ∈ FLISO1.Pc a, ‖x‖ ≤ r → ‖gradient p x‖ ≤ K) ∧
                  (∀ (s : ℝ),
                      0 < s →
                        (∀ x ∈ FLISO1.Pc a, gradient p (s • x) = s ^ (h / 2) • gradient p x) ∧
                          ∀ x ∈ closure (FLISO1.Pc a), p (s • x) = s ^ ((h + 2) / 2) * p x) ∧
                    p 0 = 0 ∧ ((∃ x ∈ FLISO1.Pc a, gradient p x = 0) → ∀ x ∈ closure (FLISO1.Pc a), p x = 0)) ∧
        (0 < h →
            ∀ (p : E → ℝ),
              FLISO1.RPer a b h p →
                ∀ (j : J),
                  (FLISO1.RPer (fun (k : { k : J // k ≠ j }) ↦ (FLISO1.Wall a j).orthogonalProjectionOnto (a ↑k))
                      (fun (i : ι) ↦ (FLISO1.Wall a j).orthogonalProjectionOnto (b i)) h fun (y : ↥(FLISO1.Wall a j)) ↦
                      p ↑y) ∧
                    ∀ (y : ↥(FLISO1.Wall a j)),
                      (∀ (k : J), k ≠ j → 0 < inner ℝ (a k) ↑y) →
                        Filter.Tendsto (gradient p) (nhdsWithin (↑y) (FLISO1.Pc a))
                          (nhds ↑(gradient (fun (y : ↥(FLISO1.Wall a j)) ↦ p ↑y) y))) ∧
          (3 ≤ h →
              ∀ (p : E → ℝ),
                FLISO1.RPer a b h p →
                  ((∀ (j : J), p (o j) ≤ 0) → ∀ x ∈ closure (FLISO1.Pc a), p x ≤ 0) ∧
                    (∀ (q : E → ℝ),
                        FLISO1.RPer a b h q → (∀ (j : J), p (o j) = q (o j)) → ∀ x ∈ closure (FLISO1.Pc a), p x = q x) ∧
                      ((∀ x ∈ closure (FLISO1.Pc a), 0 ≤ p x) →
                          ∀ z ∈ closure (FLISO1.Pc a), p z = 0 → ∀ (k : J), 0 < inner ℝ (a k) z → p (o k) = 0) ∧
                        ∀ (j : J),
                          0 < p (o j) →
                            (∀ (i : J), i ≠ j → p (o i) = 0) →
                              ∀ x ∈ closure (FLISO1.Pc a),
                                (inner ℝ (a j) x = 0 → p x = 0) ∧ (inner ℝ (a j) x ≠ 0 → 0 < p x)) ∧
            (3 ≤ h →
              ∀ (p : J → E → ℝ),
                (∀ (j : J), FLISO1.RPer a b h (p j)) →
                  (∀ (j : J), 0 < p j (o j)) →
                    (∀ (i j : J), i ≠ j → p j (o i) = 0) →
                      ∃ (Q : ↑(closure (FLISO1.Pc a)) ≃ₜ { y : J → ℝ // ∀ (j : J), 0 ≤ y j }),
                        ∀ (x : ↑(closure (FLISO1.Pc a))) (j : J), ↑(Q x) j = p j ↑x)
```

Uses: [`FLISO1.RPer`](VERIFY-DEFINITIONS-2.md#def-fliso1-rper), [`FLISO1.IsCS`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscs), [`FLISO1.Wall`](VERIFY-DEFINITIONS-2.md#def-fliso1-wall), [`FLISO1.Pc`](VERIFY-DEFINITIONS-2.md#def-fliso1-pc).

<a id="def-fliso1-clv"></a>
**`FLISO1.ClV`** (line 290). the text of Definition VI.4: `V` with the simple roots, the weights and the positive roots (of the length `√2`) is a chamber system with `E_+ = V_+`; the number is the Coxeter number, and it is at least 3 for `n ≥ 2`.

```lean
def FLISO1.ClV : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      (2 ≤ Fintype.card B → 3 ≤ χ.order) ∧
        (∃ (φ : (B →₀ ℝ) ≃ₗ[ℝ] OBEDGE.EV B),
            ∀ (x y : B →₀ ℝ), inner ℝ (φ x) (φ y) = ((F16.CoxeterMatrix.geometricForm M) x) y) ∧
          ∀ (φ : (B →₀ ℝ) ≃ₗ[ℝ] OBEDGE.EV B),
            (∀ (x y : B →₀ ℝ), inner ℝ (φ x) (φ y) = ((F16.CoxeterMatrix.geometricForm M) x) y) →
              FLISO1.IsCS (fun (j : B) ↦ √2 • φ (F16.simpleRoot j)) (fun (j : B) ↦ (√2)⁻¹ • φ (ω j))
                  (fun (u : OBEDGE.PL cs) ↦ √2 • φ ↑↑u) ↑χ.order ∧
                ∀ (x : B →₀ ℝ),
                  (φ x ∈ FLISO1.Pc fun (j : B) ↦ √2 • φ (F16.simpleRoot j)) ↔
                    ∀ (j : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) x
```

Uses: [`FLISO1.IsCS`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscs), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`OBEDGE.instFintypePL`](VERIFY-DEFINITIONS-2.md#def-obedge-instfintypepl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.Pc`](VERIFY-DEFINITIONS-2.md#def-fliso1-pc), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`OBEDGE.EV`](VERIFY-DEFINITIONS-2.md#def-obedge-ev), [`OBEDGE.PL`](VERIFY-DEFINITIONS-2.md#def-obedge-pl), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso1-clsol4"></a>
**`FLISO1.ClSol4`** (line 298). Lemma VI.2 (4).

```lean
def FLISO1.ClSol4 : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (χ : F16.Bicolouring cs),
    (∀ (γ : ℝ → ↑(CLCHART.Reg cs)),
        ContinuousOn γ (Set.Icc 0 1) →
          ∀ (f : (B → ℂ) → ℂ),
            CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑(γ 0)) →
              ∃ (F : ℝ → (B → ℂ) → ℂ),
                FLISO1.IsCont cs χ γ F ∧
                  F 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑(γ 0))] f ∧
                    ∀ (F' : ℝ → (B → ℂ) → ℂ),
                      FLISO1.IsCont cs χ γ F' →
                        F' 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑(γ 0))] f →
                          ∀ s ∈ Set.Icc 0 1, F' s =ᶠ[nhds (CLFOLDOPP.vc cs ↑(γ s))] F s) ∧
      (∀ (g : W) (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → ℂ),
          CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑(g • e)) →
            CLFOLDOPP.IsSol cs χ (fun (z : B → ℂ) ↦ f ((CLHREAL.wC cs g) z)) (CLFOLDOPP.vc cs ↑e)) ∧
        (∀ (e : ↑(CLCHART.Reg cs)),
            ∃ (e' : ↑(CLCHART.Reg cs)),
              (CLFOLDOPP.vc cs ↑e' = fun (i : B) ↦ (starRingEnd ℂ) (CLFOLDOPP.vc cs (↑e) i)) ∧
                ∀ (f : (B → ℂ) → ℂ),
                  CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑e) →
                    CLFOLDOPP.IsSol cs χ (fun (z : B → ℂ) ↦ (starRingEnd ℂ) (f fun (i : B) ↦ (starRingEnd ℂ) (z i)))
                      (CLFOLDOPP.vc cs ↑e')) ∧
          ∀ (z : ℂ) (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → ℂ),
            CLFOLDOPP.IsSol cs χ f (CLFOLDOPP.vc cs ↑e) →
              ∃ (γ : ℝ → ↑(CLCHART.Reg cs)),
                Continuous γ ∧
                  (∀ (s : ℝ), CLFOLDOPP.vc cs ↑(γ s) = Complex.exp (z * ↑s) • CLFOLDOPP.vc cs ↑e) ∧
                    ∀ (F : ℝ → (B → ℂ) → ℂ),
                      FLISO1.IsCont cs χ γ F →
                        F 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] f →
                          F 1 (CLFOLDOPP.vc cs ↑(γ 1)) = Complex.exp ((↑χ.order + 2) * z / 2) * f (CLFOLDOPP.vc cs ↑e)
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.IsCont`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscont), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso1-cledge"></a>
**`FLISO1.ClEdge`** (line 308). Proposition VI.8, last sentence.

```lean
def FLISO1.ClEdge : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (c : B → ℝ),
        (∀ (j : B), 0 < c j) →
          (∀ (χ : F16.Bicolouring cs), ∃ (p : B → (B → ℂ) → ℂ), FLISO1.IsPB cs χ ω c p) ∧
            ∀ (χ χ' : F16.Bicolouring cs) (p p' : B → (B → ℂ) → ℂ),
              FLISO1.IsPB cs χ ω c p →
                FLISO1.IsPB cs χ' ω c p' → ∀ (j : B), Set.EqOn (p j) (p' j) (closure (OBEDGE.tube M))
```

Uses: [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-fliso1-cluniq"></a>
**`FLISO1.ClUniq`** (line 313). Lemma VI.12.

```lean
def FLISO1.ClUniq : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (A : Type) → [Fintype A] → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : Type) [Fintype A] ↦
  (T2Space (FLISO1.UT cs χ A) ∧
      T2Space (FLISO1.UA cs χ A) ∧
        IsCoveringMap (FLISO1.cl cs χ) ∧
          IsCoveringMap (FLISO1.UA.pl cs χ) ∧
            IsLocalHomeomorph (FLISO1.UT.val cs χ) ∧ IsLocalHomeomorph (FLISO1.UA.val cs χ)) ∧
    IsCoveringMap (FLISO1.UT.pt cs χ) ∧
      (∀ (N : Set (A → ℂ)) (F : (A → ℂ) → FLISO1.UA cs χ A),
          IsOpen N →
            FLISO1.IsFlatM cs χ N F →
              ∀ w₀ ∈ N,
                ∀ (e₀ : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e₀),
                  F w₀ = FLISO1.cl cs χ (FLISO1.mkU cs χ e₀ f h) →
                    ∃ (x : (A → ℂ) → ↑(CLCHART.Reg cs)),
                      x w₀ = e₀ ∧
                        (∀ᶠ (w : A → ℂ) in nhds w₀,
                            ContinuousAt x w ∧
                              (∃ (h' : FLISO1.IsFr cs χ f (x w)), F w = FLISO1.cl cs χ (FLISO1.mkU cs χ (x w) f h')) ∧
                                FLISO1.UA.pl cs χ (F w) = CLFOLDOPP.oc cs (x w) ∧ f (CLFOLDOPP.vc cs ↑(x w)) = w) ∧
                          ∀ᶠ (e : ↑(CLCHART.Reg cs)) in nhds e₀, x (f (CLFOLDOPP.vc cs ↑e)) = e) ∧
        (∀ (N : Type) [inst_5 : TopologicalSpace N] [ConnectedSpace N],
            (∀ (F F' : N → FLISO1.UA cs χ A),
                Continuous F →
                  Continuous F' →
                    (∀ (n : N), FLISO1.UA.val cs χ (F n) = FLISO1.UA.val cs χ (F' n)) →
                      (∃ (n : N), F n = F' n) → F = F') ∧
              (∀ (F : N → FLISO1.UA cs χ A),
                  Continuous F →
                    (∀ (n n' : N), FLISO1.UA.val cs χ (F n) = FLISO1.UA.val cs χ (F n')) → ∀ (n n' : N), F n = F n') ∧
                (∀ (F F' : N → FLISO1.UT cs χ A),
                    Continuous F →
                      Continuous F' →
                        (∀ (n : N), FLISO1.UT.val cs χ (F n) = FLISO1.UT.val cs χ (F' n)) →
                          (∃ (n : N), F n = F' n) → F = F') ∧
                  ∀ (F : N → FLISO1.UT cs χ A),
                    Continuous F →
                      (∀ (n n' : N), FLISO1.UT.val cs χ (F n) = FLISO1.UT.val cs χ (F n')) → ∀ (n n' : N), F n = F n') ∧
          ∀ (U' : Set (FLISO1.UA cs χ A)) (J : Set ℝ) (P : ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A)
            (p : ℝ → (A → ℂ) → A → ℂ) (r₀ : ℝ),
            IsClopen U' →
              J.OrdConnected →
                (∀ r ∈ J, Set.MapsTo (P r) U' U') →
                  ContinuousOn (fun (q : ℝ × FLISO1.UA cs χ A) ↦ P q.1 q.2) (J ×ˢ U') →
                    (∀ r ∈ J, ∀ m ∈ U', FLISO1.UA.val cs χ (P r m) = p r (FLISO1.UA.val cs χ m)) →
                      r₀ ∈ J →
                        (∀ m ∈ U', P r₀ m = m) →
                          ∀ (N : Set (A → ℂ)) (F : (A → ℂ) → FLISO1.UA cs χ A),
                            IsOpen N →
                              FLISO1.IsFlatM cs χ N F →
                                (∀ w ∈ N, F w ∈ U') → ∀ w ∈ N, (∀ r ∈ J, p r w ∈ N) → ∀ r ∈ J, F (p r w) = P r (F w)
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO1.UA.pl`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua-pl), [`FLISO1.UA.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua-val), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`FLISO1.UT.pt`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-pt), [`FLISO1.IsFlatM`](VERIFY-DEFINITIONS-2.md#def-fliso1-isflatm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-fliso1-clops"></a>
**`FLISO1.ClOps`** (line 331). formula (VI.23) with its text.

```lean
def FLISO1.ClOps : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (A : Type) → [Fintype A] → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : Type) [Fintype A] ↦
  ∃ (mat : ((A → ℂ) ≃L[ℂ] A → ℂ) → FLISO1.UT cs χ A → FLISO1.UT cs χ A) (rot : ℝ → FLISO1.UT cs χ A → FLISO1.UT cs χ A)
    (dil : ℝ → FLISO1.UT cs χ A → FLISO1.UT cs χ A) (mat' : ((A → ℂ) ≃L[ℂ] A → ℂ) → FLISO1.UA cs χ A → FLISO1.UA cs χ A)
    (rot' : ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A) (dil' : ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A),
    (∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
        ∃ (h' : FLISO1.IsFr cs χ (fun (z : B → ℂ) ↦ L (f z)) e),
          mat L (FLISO1.mkU cs χ e f h) = FLISO1.mkU cs χ e (fun (z : B → ℂ) ↦ L (f z)) h') ∧
      (∀ (ς : ℝ),
          FLISO1.IsTr cs χ
            (fun (e : ↑(CLCHART.Reg cs)) (γ : ℝ → ↑(CLCHART.Reg cs)) ↦
              ∀ (r : ℝ),
                CLFOLDOPP.vc cs ↑(γ r) = Complex.exp (2 * Complex.I * ↑r * ↑ς / (↑χ.order + 2)) • CLFOLDOPP.vc cs ↑e)
            (rot ς)) ∧
        (∀ (s : ℝ),
            0 < s →
              FLISO1.IsTr cs χ
                (fun (e : ↑(CLCHART.Reg cs)) (γ : ℝ → ↑(CLCHART.Reg cs)) ↦
                  ∀ (r : ℝ), CLFOLDOPP.vc cs ↑(γ r) = ↑(s ^ (2 * r / (↑χ.order + 2))) • CLFOLDOPP.vc cs ↑e)
                (dil s)) ∧
          ((∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (g : W) (m : FLISO1.UT cs χ A), mat L (g • m) = g • mat L m) ∧
              (∀ (ς : ℝ) (g : W) (m : FLISO1.UT cs χ A), rot ς (g • m) = g • rot ς m) ∧
                ∀ (s : ℝ) (g : W) (m : FLISO1.UT cs χ A), dil s (g • m) = g • dil s m) ∧
            ((∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (m : FLISO1.UT cs χ A),
                  mat' L (FLISO1.cl cs χ m) = FLISO1.cl cs χ (mat L m)) ∧
                (∀ (ς : ℝ) (m : FLISO1.UT cs χ A), rot' ς (FLISO1.cl cs χ m) = FLISO1.cl cs χ (rot ς m)) ∧
                  ∀ (s : ℝ) (m : FLISO1.UT cs χ A), dil' s (FLISO1.cl cs χ m) = FLISO1.cl cs χ (dil s m)) ∧
              ((∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (m : FLISO1.UT cs χ A),
                    FLISO1.UT.val cs χ (mat L m) = L (FLISO1.UT.val cs χ m)) ∧
                  (∀ (ς : ℝ) (m : FLISO1.UT cs χ A),
                      FLISO1.UT.val cs χ (rot ς m) = Complex.exp (Complex.I * ↑ς) • FLISO1.UT.val cs χ m) ∧
                    ∀ (s : ℝ),
                      0 < s → ∀ (m : FLISO1.UT cs χ A), FLISO1.UT.val cs χ (dil s m) = ↑s • FLISO1.UT.val cs χ m) ∧
                ((∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (m : FLISO1.UA cs χ A),
                      FLISO1.UA.val cs χ (mat' L m) = L (FLISO1.UA.val cs χ m)) ∧
                    (∀ (ς : ℝ) (m : FLISO1.UA cs χ A),
                        FLISO1.UA.val cs χ (rot' ς m) = Complex.exp (Complex.I * ↑ς) • FLISO1.UA.val cs χ m) ∧
                      ∀ (s : ℝ),
                        0 < s → ∀ (m : FLISO1.UA cs χ A), FLISO1.UA.val cs χ (dil' s m) = ↑s • FLISO1.UA.val cs χ m) ∧
                  ((Continuous fun (q : ℝ × FLISO1.UT cs χ A) ↦ rot q.1 q.2) ∧
                      ContinuousOn (fun (q : ℝ × FLISO1.UT cs χ A) ↦ dil q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
                        (Continuous fun (q : ℝ × FLISO1.UA cs χ A) ↦ rot' q.1 q.2) ∧
                          ContinuousOn (fun (q : ℝ × FLISO1.UA cs χ A) ↦ dil' q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ)) ∧
                    ((∀ (m : FLISO1.UT cs χ A), rot 0 m = m) ∧
                        (∀ (m : FLISO1.UT cs χ A), dil 1 m = m) ∧
                          (∀ (m : FLISO1.UT cs χ A), mat 1 m = m) ∧
                            (∀ (ς ς' : ℝ) (m : FLISO1.UT cs χ A), rot ς (rot ς' m) = rot (ς + ς') m) ∧
                              (∀ (s s' : ℝ),
                                  0 < s → 0 < s' → ∀ (m : FLISO1.UT cs χ A), dil s (dil s' m) = dil (s * s') m) ∧
                                ∀ (L L' : (A → ℂ) ≃L[ℂ] A → ℂ) (m : FLISO1.UT cs χ A),
                                  mat L (mat L' m) = mat (L * L') m) ∧
                      ((∀ (m : FLISO1.UA cs χ A), rot' 0 m = m) ∧
                          (∀ (m : FLISO1.UA cs χ A), dil' 1 m = m) ∧
                            (∀ (m : FLISO1.UA cs χ A), mat' 1 m = m) ∧
                              (∀ (ς ς' : ℝ) (m : FLISO1.UA cs χ A), rot' ς (rot' ς' m) = rot' (ς + ς') m) ∧
                                (∀ (s s' : ℝ),
                                    0 < s → 0 < s' → ∀ (m : FLISO1.UA cs χ A), dil' s (dil' s' m) = dil' (s * s') m) ∧
                                  ∀ (L L' : (A → ℂ) ≃L[ℂ] A → ℂ) (m : FLISO1.UA cs χ A),
                                    mat' L (mat' L' m) = mat' (L * L') m) ∧
                        ((∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ), IsHomeomorph (mat L)) ∧
                            (∀ (ς : ℝ), IsHomeomorph (rot ς)) ∧
                              (∀ (s : ℝ), 0 < s → IsHomeomorph (dil s)) ∧
                                (∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ), IsHomeomorph (mat' L)) ∧
                                  (∀ (ς : ℝ), IsHomeomorph (rot' ς)) ∧ ∀ (s : ℝ), 0 < s → IsHomeomorph (dil' s)) ∧
                          ((∀ (L L' : (A → ℂ) ≃L[ℂ] A → ℂ),
                                L * L' = L' * L → ∀ (m : FLISO1.UT cs χ A), mat L (mat L' m) = mat L' (mat L m)) ∧
                              (∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (ς : ℝ) (m : FLISO1.UT cs χ A),
                                  mat L (rot ς m) = rot ς (mat L m)) ∧
                                (∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (s : ℝ) (m : FLISO1.UT cs χ A),
                                    mat L (dil s m) = dil s (mat L m)) ∧
                                  ∀ (ς s : ℝ) (m : FLISO1.UT cs χ A), rot ς (dil s m) = dil s (rot ς m)) ∧
                            ((∀ (L L' : (A → ℂ) ≃L[ℂ] A → ℂ),
                                  L * L' = L' * L → ∀ (m : FLISO1.UA cs χ A), mat' L (mat' L' m) = mat' L' (mat' L m)) ∧
                                (∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (ς : ℝ) (m : FLISO1.UA cs χ A),
                                    mat' L (rot' ς m) = rot' ς (mat' L m)) ∧
                                  (∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ) (s : ℝ) (m : FLISO1.UA cs χ A),
                                      mat' L (dil' s m) = dil' s (mat' L m)) ∧
                                    ∀ (ς s : ℝ) (m : FLISO1.UA cs χ A), rot' ς (dil' s m) = dil' s (rot' ς m)) ∧
                              (∀ (N : Set (A → ℂ)) (F : (A → ℂ) → FLISO1.UA cs χ A),
                                  FLISO1.IsFlatM cs χ N F →
                                    (∀ (L : (A → ℂ) ≃L[ℂ] A → ℂ),
                                        FLISO1.IsFlatM cs χ (⇑L '' N) fun (w : A → ℂ) ↦ mat' L (F (L.symm w))) ∧
                                      (∀ (ς : ℝ),
                                          FLISO1.IsFlatM cs χ
                                            ((fun (v : A → ℂ) ↦ Complex.exp (Complex.I * ↑ς) • v) '' N)
                                            fun (w : A → ℂ) ↦ rot' ς (F (Complex.exp (-(Complex.I * ↑ς)) • w))) ∧
                                        ∀ (s : ℝ),
                                          0 < s →
                                            FLISO1.IsFlatM cs χ ((fun (v : A → ℂ) ↦ ↑s • v) '' N) fun (w : A → ℂ) ↦
                                              dil' s (F ((↑s)⁻¹ • w))) ∧
                                ∀ (A' : Type) [inst_5 : Fintype A'] (σ : A ≃ A') (N : Set (A → ℂ))
                                  (F : (A → ℂ) → FLISO1.UA cs χ A),
                                  FLISO1.IsFlatM cs χ N F →
                                    ∃ (F' : (A' → ℂ) → FLISO1.UA cs χ A'),
                                      FLISO1.IsFlatM cs χ {w : A' → ℂ | (fun (a : A) ↦ w (σ a)) ∈ N} F' ∧
                                        ∀ w ∈ N,
                                          ∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
                                            F w = FLISO1.cl cs χ (FLISO1.mkU cs χ e f h) →
                                              ∃ (h' : FLISO1.IsFr cs χ (fun (z : B → ℂ) (a : A') ↦ f z (σ.symm a)) e),
                                                (F' fun (a : A') ↦ w (σ.symm a)) =
                                                  FLISO1.cl cs χ
                                                    (FLISO1.mkU cs χ e (fun (z : B → ℂ) (a : A') ↦ f z (σ.symm a)) h')
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO1.UA.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua-val), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`FLISO1.IsFlatM`](VERIFY-DEFINITIONS-2.md#def-fliso1-isflatm), [`FLISO1.IsTr`](VERIFY-DEFINITIONS-2.md#def-fliso1-istr), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso1-clreal"></a>
**`FLISO1.ClReal`** (line 362). Proposition VI.15 and the text on real frames after it.

```lean
def FLISO1.ClReal : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (c : B → ℝ),
        (∀ (j : B), 0 < c j) →
          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
            FLISO1.IsPB cs χ ω c p →
              (∃! R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ), FLISO1.IsRC cs χ p R) ∧
                (∀ (χ' : F16.Bicolouring cs),
                    (∀ (j : B), χ'.colour j = !χ.colour j) →
                      ∀ (R R' : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                        FLISO1.IsRC cs χ p R →
                          FLISO1.IsRC cs χ' p R' →
                            ∀ (e : ↑(CLCHART.Reg cs)),
                              R' e = {f : (B → ℂ) → ℂ | ∃ g ∈ R e, f = fun (z : B → ℂ) ↦ Complex.I * g z}) ∧
                  ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                    FLISO1.IsRC cs χ p R →
                      ∀ (A : Type) [inst_4 : Fintype A] [inst_5 : DecidableEq A],
                        (∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
                            FLISO1.ReP cs R (FLISO1.mkU cs χ e f h) ↔ ∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e) ∧
                          (∀ (g : W) (m : FLISO1.UT cs χ A), FLISO1.ReP cs R (g • m) ↔ FLISO1.ReP cs R m) ∧
                            (∀ (m : FLISO1.UT cs χ A), FLISO1.ReU cs R (FLISO1.cl cs χ m) ↔ FLISO1.ReP cs R m) ∧
                              IsClopen {m : FLISO1.UT cs χ A | FLISO1.ReP cs R m} ∧
                                IsClopen {u : FLISO1.UA cs χ A | FLISO1.ReU cs R u} ∧
                                  (∀ (N : Set (A → ℂ)) (F : (A → ℂ) → FLISO1.UA cs χ A),
                                      IsPreconnected N →
                                        FLISO1.IsFlatM cs χ N F →
                                          ∀ w₀ ∈ N, FLISO1.ReU cs R (F w₀) → ∀ w ∈ N, FLISO1.ReU cs R (F w)) ∧
                                    (∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ),
                                        FLISO1.IsFr cs χ f e →
                                          (∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e) →
                                            ∀ g ∈ R e,
                                              ∃! c : A → ℝ,
                                                g =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] fun (z : B → ℂ) ↦
                                                  ∑ a : A, ↑(c a) * f z a) ∧
                                      ∀ (e : ↑(CLCHART.Reg cs)) (f f' : (B → ℂ) → A → ℂ),
                                        FLISO1.IsFr cs χ f e →
                                          (∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e) →
                                            FLISO1.IsFr cs χ f' e →
                                              (∀ (a : A), (fun (z : B → ℂ) ↦ f' z a) ∈ R e) →
                                                ∃ (P : GL A ℝ),
                                                  ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e),
                                                    ∀ (a : A), f' z a = ∑ a' : A, ↑(↑P a a') * f z a'
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.IsRC`](VERIFY-DEFINITIONS-2.md#def-fliso1-isrc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`FLISO1.ReU`](VERIFY-DEFINITIONS-2.md#def-fliso1-reu), [`FLISO1.IsFlatM`](VERIFY-DEFINITIONS-2.md#def-fliso1-isflatm), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`FLISO1.ReP`](VERIFY-DEFINITIONS-2.md#def-fliso1-rep), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-fliso1-clbd"></a>
**`FLISO1.ClBd`** (line 378). Lemma VI.16, Lemma VI.17, Proposition VI.18.

```lean
def FLISO1.ClBd : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  (∀ (x : ↑(CLCHART.Reg cs)),
      (∀ (v : B → ℂ), FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) v = 0 ↔ v = 0) ∧
        (∀ (v w : B → ℂ),
            FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) (v + w) ≤
              FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) v + FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) w) ∧
          ∀ (c : ℂ) (v : B → ℂ),
            FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) (c • v) = ‖c‖ * FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) v) ∧
    (∃ (C : ℝ),
        0 ≤ C ∧
          ∀ (x : ↑(CLCHART.Reg cs)) (ξ v : B → ℂ),
            FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) (FLISO1.Ups cs (CLFOLDOPP.vc cs ↑x) ξ v) ≤
              C * FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) ξ * FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) v) ∧
      (∀ (x : ℝ → ↑(CLCHART.Reg cs)),
          ContDiffOn ℝ 1 (fun (s : ℝ) ↦ CLFOLDOPP.vc cs ↑(x s)) (Set.Icc 0 1) →
            ∀ b ∈ CLHREAL.PR cs,
              Real.exp (-FLISO1.len cs fun (s : ℝ) ↦ CLFOLDOPP.vc cs ↑(x s)) ≤
                  ‖(CLFOLDOPP.pr M b) (CLFOLDOPP.vc cs ↑(x 1)) / (CLFOLDOPP.pr M b) (CLFOLDOPP.vc cs ↑(x 0))‖ ∧
                ‖(CLFOLDOPP.pr M b) (CLFOLDOPP.vc cs ↑(x 1)) / (CLFOLDOPP.pr M b) (CLFOLDOPP.vc cs ↑(x 0))‖ ≤
                  Real.exp (FLISO1.len cs fun (s : ℝ) ↦ CLFOLDOPP.vc cs ↑(x s))) ∧
        (∀ (ω : B → B →₀ ℝ),
            F74.IsFundamentalWeights M ω →
              ∀ (c : B → ℝ),
                (∀ (j : B), 0 < c j) →
                  ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
                    FLISO1.IsPB cs χ ω c p →
                      ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                        FLISO1.IsRC cs χ p R →
                          ∀ (x : ↑(CLCHART.Reg cs)),
                            (∃! J : (B → ℂ) → B → ℂ, FLISO1.IsJ cs R x J) ∧
                              ∀ (J : (B → ℂ) → B → ℂ),
                                FLISO1.IsJ cs R x J →
                                  (∀ (v w : B → ℂ), J (v + w) = J v + J w) ∧
                                    ∀ (c : ℂ) (v : B → ℂ), J (c • v) = (starRingEnd ℂ) c • J v) ∧
          (∃ (K : ℝ),
              0 ≤ K ∧
                ∀ (ω : B → B →₀ ℝ),
                  F74.IsFundamentalWeights M ω →
                    ∀ (c : B → ℝ),
                      (∀ (j : B), 0 < c j) →
                        ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
                          FLISO1.IsPB cs χ ω c p →
                            ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                              FLISO1.IsRC cs χ p R →
                                ∀ (x : ℝ → ↑(CLCHART.Reg cs)),
                                  ContDiffOn ℝ 1 (fun (s : ℝ) ↦ CLFOLDOPP.vc cs ↑(x s)) (Set.Icc 0 1) →
                                    ∀ (J₀ J₁ : (B → ℂ) → B → ℂ),
                                      FLISO1.IsJ cs R (x 0) J₀ →
                                        FLISO1.IsJ cs R (x 1) J₁ →
                                          ∀ (N : ℝ),
                                            0 ≤ N →
                                              (∀ (v : B → ℂ),
                                                  FLISO1.nm cs (CLFOLDOPP.vc cs ↑(x 0)) (J₀ v) ≤
                                                    N * FLISO1.nm cs (CLFOLDOPP.vc cs ↑(x 0)) v) →
                                                ∀ (v : B → ℂ),
                                                  FLISO1.nm cs (CLFOLDOPP.vc cs ↑(x 1)) (J₁ v) ≤
                                                    Real.exp (K * FLISO1.len cs fun (s : ℝ) ↦ CLFOLDOPP.vc cs ↑(x s)) *
                                                        N *
                                                      FLISO1.nm cs (CLFOLDOPP.vc cs ↑(x 1)) v) ∧
            (∃ (C : ℝ),
                0 ≤ C ∧
                  ∀ (ω : B → B →₀ ℝ),
                    F74.IsFundamentalWeights M ω →
                      ∀ (c : B → ℝ),
                        (∀ (j : B), 0 < c j) →
                          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
                            FLISO1.IsPB cs χ ω c p →
                              ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                                FLISO1.IsRC cs χ p R →
                                  ∀ (x : B →₀ ℝ),
                                    (∀ (j : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) x) →
                                      ∃ (e : ↑(CLCHART.Reg cs)),
                                        CLFOLDOPP.vc cs ↑e = CLFOLDOPP.cv x ∧
                                          ∀ (J : (B → ℂ) → B → ℂ),
                                            FLISO1.IsJ cs R e J →
                                              ∀ (v : B → ℂ),
                                                FLISO1.nm cs (CLFOLDOPP.cv x) (J v) ≤
                                                  C * FLISO1.nm cs (CLFOLDOPP.cv x) v) ∧
              ∃ (C : ℝ),
                0 ≤ C ∧
                  ∀ (ω : B → B →₀ ℝ),
                    F74.IsFundamentalWeights M ω →
                      ∀ (c : B → ℝ),
                        (∀ (j : B), 0 < c j) →
                          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
                            FLISO1.IsPB cs χ ω c p →
                              ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                                FLISO1.IsRC cs χ p R →
                                  ∀ (x : ↑(CLCHART.Reg cs)) (J : (B → ℂ) → B → ℂ),
                                    FLISO1.IsJ cs R x J →
                                      ∀ (v : B → ℂ),
                                        FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) (J v) ≤
                                          C * FLISO1.nm cs (CLFOLDOPP.vc cs ↑x) v
```

Uses: [`FLISO1.nm`](VERIFY-DEFINITIONS-2.md#def-fliso1-nm), [`FLISO1.IsRC`](VERIFY-DEFINITIONS-2.md#def-fliso1-isrc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.len`](VERIFY-DEFINITIONS-2.md#def-fliso1-len), [`FLISO1.IsJ`](VERIFY-DEFINITIONS-2.md#def-fliso1-isj), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr), [`FLISO1.Ups`](VERIFY-DEFINITIONS-2.md#def-fliso1-ups), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fliso1-clflow"></a>
**`FLISO1.ClFlow`** (line 401). Proposition VI.19.

```lean
def FLISO1.ClFlow : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (c : B → ℝ),
        (∀ (j : B), 0 < c j) →
          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
            FLISO1.IsPB cs χ ω c p →
              ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                FLISO1.IsRC cs χ p R →
                  ∃ (fl : ℝ → ↑(CLCHART.Reg cs) → ↑(CLCHART.Reg cs)),
                    (Continuous fun (q : ℝ × ↑(CLCHART.Reg cs)) ↦ fl q.1 q.2) ∧
                      (∀ (e : ↑(CLCHART.Reg cs)), fl 0 e = e) ∧
                        (∀ (g : W) (r : ℝ) (e : ↑(CLCHART.Reg cs)), fl r (g • e) = g • fl r e) ∧
                          (∀ (e : ↑(CLCHART.Reg cs)),
                              ∀ f ∈ R e,
                                ∀ (r : ℝ) (F : ℝ → (B → ℂ) → ℂ),
                                  FLISO1.IsCont cs χ (fun (s : ℝ) ↦ fl (s * r) e) F →
                                    F 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] f →
                                      F 1 (CLFOLDOPP.vc cs ↑(fl r e)) =
                                        ↑(f (CLFOLDOPP.vc cs ↑e)).re +
                                          Complex.I * ↑(Real.exp (-r)) * ↑(f (CLFOLDOPP.vc cs ↑e)).im) ∧
                            ∀ (A : Type) [inst_4 : Fintype A],
                              IsClopen {u : FLISO1.UA cs χ A | FLISO1.ReU cs R u} ∧
                                ∃ (L : ℝ → FLISO1.UT cs χ A → FLISO1.UT cs χ A) (P :
                                  ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A),
                                  (∀ (r : ℝ) (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
                                      (∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e) →
                                        ∀ (Φ : ℝ → (B → ℂ) → A → ℂ),
                                          FLISO1.IsContF cs χ (fun (s : ℝ) ↦ fl (s * r) e) Φ →
                                            Φ 0 =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] f →
                                              ∃ (h' : FLISO1.IsFr cs χ (Φ 1) (fl r e)),
                                                L r (FLISO1.mkU cs χ e f h) = FLISO1.mkU cs χ (fl r e) (Φ 1) h') ∧
                                    (∀ (r : ℝ) (m : FLISO1.UT cs χ A),
                                        P r (FLISO1.cl cs χ m) = FLISO1.cl cs χ (L r m)) ∧
                                      FLISO1.IsFamT cs χ {m : FLISO1.UT cs χ A | FLISO1.ReP cs R m} L FLISO1.hh ∧
                                        FLISO1.IsFam cs χ {u : FLISO1.UA cs χ A | FLISO1.ReU cs R u} P FLISO1.hh ∧
                                          ∀ (P' : ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A),
                                            FLISO1.IsFam cs χ {u : FLISO1.UA cs χ A | FLISO1.ReU cs R u} P' FLISO1.hh →
                                              ∀ (r : ℝ) (u : FLISO1.UA cs χ A), FLISO1.ReU cs R u → P' r u = P r u
```

Uses: [`FLISO1.IsFamT`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfamt), [`FLISO1.IsRC`](VERIFY-DEFINITIONS-2.md#def-fliso1-isrc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.IsFam`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfam), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`FLISO1.ReU`](VERIFY-DEFINITIONS-2.md#def-fliso1-reu), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`FLISO1.IsContF`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscontf), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.IsCont`](VERIFY-DEFINITIONS-2.md#def-fliso1-iscont), [`FLISO1.ReP`](VERIFY-DEFINITIONS-2.md#def-fliso1-rep), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`FLISO1.hh`](VERIFY-DEFINITIONS-2.md#def-fliso1-hh).

<a id="def-fliso1-clspread"></a>
**`FLISO1.ClSpread`** (line 411). Lemma VI.20: `P` is the flow, `D r` is `dil_{e^r}`.

```lean
def FLISO1.ClSpread : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (c : B → ℝ),
        (∀ (j : B), 0 < c j) →
          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
            FLISO1.IsPB cs χ ω c p →
              ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                FLISO1.IsRC cs χ p R →
                  ∀ (A : Type) [inst_4 : Fintype A] (P D : ℝ → FLISO1.UA cs χ A → FLISO1.UA cs χ A),
                    FLISO1.IsFam cs χ {u : FLISO1.UA cs χ A | FLISO1.ReU cs R u} P FLISO1.hh →
                      (FLISO1.IsFam cs χ Set.univ D fun (r : ℝ) (w : A → ℂ) ↦ ↑(Real.exp r) • w) →
                        ∀ (N : Set (A → ℂ)) (F : (A → ℂ) → FLISO1.UA cs χ A),
                          IsOpen N →
                            FLISO1.IsFlatM cs χ N F →
                              (∀ w ∈ N, FLISO1.ReU cs R (F w)) →
                                ((∀ (w : A → ℂ), IsPreconnected {r : ℝ | FLISO1.hh r w ∈ N}) →
                                    IsOpen {w : A → ℂ | {r : ℝ | FLISO1.hh r w ∈ N}.Nonempty} ∧
                                      ∃ (G : (A → ℂ) → FLISO1.UA cs χ A),
                                        (FLISO1.IsFlatM cs χ {w : A → ℂ | {r : ℝ | FLISO1.hh r w ∈ N}.Nonempty} G ∧
                                            (∀ w ∈ {w : A → ℂ | {r : ℝ | FLISO1.hh r w ∈ N}.Nonempty},
                                                FLISO1.ReU cs R (G w)) ∧
                                              ∀ (w : A → ℂ) (r : ℝ),
                                                FLISO1.hh r w ∈ N → G w = P (-r) (F (FLISO1.hh r w))) ∧
                                          (∀ w ∈ N, G w = F w) ∧
                                            ∀ (G' : (A → ℂ) → FLISO1.UA cs χ A),
                                              (∀ (w : A → ℂ) (r : ℝ),
                                                  FLISO1.hh r w ∈ N → G' w = P (-r) (F (FLISO1.hh r w))) →
                                                Set.EqOn G' G {w : A → ℂ | {r : ℝ | FLISO1.hh r w ∈ N}.Nonempty}) ∧
                                  ((∀ (w : A → ℂ), IsPreconnected {r : ℝ | FLISO1.hk r w ∈ N}) →
                                    IsOpen {w : A → ℂ | {r : ℝ | FLISO1.hk r w ∈ N}.Nonempty} ∧
                                      ∃ (G : (A → ℂ) → FLISO1.UA cs χ A),
                                        (FLISO1.IsFlatM cs χ {w : A → ℂ | {r : ℝ | FLISO1.hk r w ∈ N}.Nonempty} G ∧
                                            (∀ w ∈ {w : A → ℂ | {r : ℝ | FLISO1.hk r w ∈ N}.Nonempty},
                                                FLISO1.ReU cs R (G w)) ∧
                                              ∀ (w : A → ℂ) (r : ℝ),
                                                FLISO1.hk r w ∈ N → G w = D r (P r (F (FLISO1.hk r w)))) ∧
                                          (∀ w ∈ N, G w = F w) ∧
                                            ∀ (G' : (A → ℂ) → FLISO1.UA cs χ A),
                                              (∀ (w : A → ℂ) (r : ℝ),
                                                  FLISO1.hk r w ∈ N → G' w = D r (P r (F (FLISO1.hk r w)))) →
                                                Set.EqOn G' G {w : A → ℂ | {r : ℝ | FLISO1.hk r w ∈ N}.Nonempty})
```

Uses: [`FLISO1.IsRC`](VERIFY-DEFINITIONS-2.md#def-fliso1-isrc), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.IsFam`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfam), [`FLISO1.ReU`](VERIFY-DEFINITIONS-2.md#def-fliso1-reu), [`FLISO1.IsFlatM`](VERIFY-DEFINITIONS-2.md#def-fliso1-isflatm), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.hk`](VERIFY-DEFINITIONS-2.md#def-fliso1-hk), [`FLISO1.hh`](VERIFY-DEFINITIONS-2.md#def-fliso1-hh).

<a id="def-fliso1-cljoin"></a>
**`FLISO1.ClJoin`** (line 422). Proposition VI.22, the uniqueness.

```lean
def FLISO1.ClJoin : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (χ : F16.Bicolouring cs) (A : Type) [inst_4 : Fintype A] (X : Type) [inst_5 : TopologicalSpace X] (K : Set ℂ),
    IsCompact K →
      IsConnected K →
        ∀ (Q : X → ℂ → A → ℂ) (F F' : X × ℂ → FLISO1.UT cs χ A),
          ContinuousOn F (Set.univ ×ˢ K) →
            ContinuousOn F' (Set.univ ×ˢ K) →
              (∀ (x : X), ∀ l ∈ K, FLISO1.UT.val cs χ (F (x, l)) = Q x l) →
                (∀ (x : X), ∀ l ∈ K, FLISO1.UT.val cs χ (F' (x, l)) = Q x l) →
                  (∀ (x : X), ∀ l ∈ frontier K, F (x, l) = F' (x, l)) → Set.EqOn F F' (Set.univ ×ˢ K)
```

Uses: [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-fliso1-clbase"></a>
**`FLISO1.ClBase`** (line 428). Theorem VI.28, the uniqueness and "real".

```lean
def FLISO1.ClBase : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (c : B → ℝ),
        (∀ (j : B), 0 < c j) →
          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
            FLISO1.IsPB cs χ ω c p →
              ∀ (G : (B → ℂ) → FLISO1.UA cs χ B),
                FLISO1.IsBase cs χ p G →
                  (∀ (G' : (B → ℂ) → FLISO1.UA cs χ B), FLISO1.IsBase cs χ p G' → Set.EqOn G' G (FLISO1.Hs B)) ∧
                    ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                      FLISO1.IsRC cs χ p R → ∀ w ∈ FLISO1.Hs B, FLISO1.ReU cs R (G w)
```

Uses: [`FLISO1.IsRC`](VERIFY-DEFINITIONS-2.md#def-fliso1-isrc), [`FLISO1.Hs`](VERIFY-DEFINITIONS-2.md#def-fliso1-hs), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.ReU`](VERIFY-DEFINITIONS-2.md#def-fliso1-reu), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.IsBase`](VERIFY-DEFINITIONS-2.md#def-fliso1-isbase), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

## File `Library/Steps/Fliso2.lean`

<a id="def-fliso2-ct"></a>
**`FLISO2.ct`** (line 18). The colour of the nodes of `I_t`: `I_t = I_0` (colour `false`) for `t` even and `I_t = I_1` (colour `true`) for `t` odd.

```lean
def FLISO2.ct : ℤ → Bool :=
fun (t : ℤ) ↦ decide (t % 2 = 1)
```

<a id="def-fliso2-nl"></a>
**`FLISO2.nl`** (line 21). The label `-α_j`.

```lean
def FLISO2.nl : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} → [inst_1 : Group W] → [inst_2 : Finite W] → (cs : CoxeterSystem M W) → B → VIII10A.Lbl cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (j : B) ↦
  ⟨-F16.simpleRoot j, ⋯⟩
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fliso2-lb"></a>
**`FLISO2.lb`** (line 24). The label of the place `(t, j)`, `j ∈ I_t`: the place `(0, i)` has the label `-α_i`, the place `(-1, k)` has the label `-α_k`, and the label of `(t + 2, j)` is the shift `x⁺` of the label `x` of `(t, j)`.

```lean
def FLISO2.lb : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → B → VIII10A.Lbl cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (t : ℤ) (j : B) ↦
  (CLBELT.upE χ ^ ((t + 1) / 2)) (FLISO2.nl cs j)
```

Uses: [`FLISO2.nl`](VERIFY-DEFINITIONS-2.md#def-fliso2-nl), [`CLBELT.upE`](VERIFY-DEFINITIONS-2.md#def-clbelt-upe), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-fliso2-oo"></a>
**`FLISO2.OO`** (line 27). The set `O_t`, as a list over the nodes: the labels of `(t, j)`, `j ∈ I_t`, and of `(t - 1, l)`, `l ∈ I_{t+1}`.

```lean
def FLISO2.OO : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (t : ℤ) (j : B) ↦
  if χ.colour j = FLISO2.ct t then ↑(FLISO2.lb χ t j) else ↑(FLISO2.lb χ (t - 1) j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct), [`FLISO2.lb`](VERIFY-DEFINITIONS-2.md#def-fliso2-lb).

<a id="def-fliso2-oj"></a>
**`FLISO2.OJ`** (line 30). `O_t` after the flips at the labels of `(t - 1, l)`, `l ∈ J`: these labels are replaced by those of `(t + 1, l)`.

```lean
def FLISO2.OJ : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → Finset B → B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (t : ℤ) (J : Finset B) (j : B) ↦
  if j ∈ J then ↑(FLISO2.lb χ (t + 1) j) else FLISO2.OO χ t j
```

Uses: [`FLISO2.OO`](VERIFY-DEFINITIONS-2.md#def-fliso2-oo), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.lb`](VERIFY-DEFINITIONS-2.md#def-fliso2-lb).

<a id="def-fliso2-gam"></a>
**`FLISO2.gam`** (line 33). `Γ_{ij} = 2 cos(π / m_ij)`.

```lean
def FLISO2.gam : {B : Type} → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (i j : B) ↦ 2 * Real.cos (Real.pi / ↑(M.M i j))
```

<a id="def-fliso2-mt"></a>
**`FLISO2.Mt`** (line 40). the linear map `M_{t, K}`: `(M v)_l = -v_l` for `l ∈ I_{t+1}` and `(M v)_j = v_j + ∑_{l ∈ K} Γ_{jl} v_l` for `j ∈ I_t`.

```lean
def FLISO2.Mt : {B W : Type} →
  [DecidableEq B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → Finset B → Matrix B B ℝ :=
fun {B W : Type} [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (t : ℤ) (K : Finset B) ↦
  Matrix.of fun (i l : B) ↦
    if χ.colour i = FLISO2.ct (t + 1) then if l = i then -1 else 0
    else (if l = i then 1 else 0) + if l ∈ K then FLISO2.gam M i l else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.gam`](VERIFY-DEFINITIONS-2.md#def-fliso2-gam), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct).

<a id="def-fliso2-frel"></a>
**`FLISO2.FRel`** (line 569). The pairs `(x, f)` and `(gx, f ∘ g⁻¹)`, `g ∈ W`, are related: `f' (g y) = f (y)` for all `y` near `x`.

```lean
def FLISO2.FRel : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              ↑(CLCHART.Reg cs) × ((B → ℂ) → B → ℂ) → ↑(CLCHART.Reg cs) × ((B → ℂ) → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (q r : ↑(CLCHART.Reg cs) × ((B → ℂ) → B → ℂ)) ↦
  ∃ (g : W),
    g • q.1 = r.1 ∧ ∀ᶠ (y : ↑(CLCHART.Reg cs)) in nhds q.1, r.2 (CLFOLDOPP.vc cs ↑(g • y)) = q.2 (CLFOLDOPP.vc cs ↑y)
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso2-fp"></a>
**`FLISO2.FP`** (line 591). The set of the classes `[x, f]` of pairs of a regular point `x` and a family of `n` functions `f`, as germs at `x`, modulo `W`.

```lean
def FLISO2.FP : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  Quotient { r := FLISO2.FRel cs, iseqv := ⋯ }
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO2.FRel`](VERIFY-DEFINITIONS-2.md#def-fliso2-frel).

<a id="def-fliso2-fp-2"></a>
**`FLISO2.fp`** (line 594). the class `[x, f]`.

```lean
def FLISO2.fp : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] → (cs : CoxeterSystem M W) → ↑(CLCHART.Reg cs) → ((B → ℂ) → B → ℂ) → FLISO2.FP cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (x : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ) ↦
  ⟦(x, f)⟧
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO2.FRel`](VERIFY-DEFINITIONS-2.md#def-fliso2-frel).

<a id="def-fliso2-fp-place"></a>
**`FLISO2.FP.place`** (line 597). the place `[x]` of `[x, f]`.

```lean
def FLISO2.FP.place : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [inst_3 : Finite W] → {cs : CoxeterSystem M W} → FLISO2.FP cs → CLFOLDOPP.Orb cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} ↦
  Quotient.lift (fun (q : ↑(CLCHART.Reg cs) × ((B → ℂ) → B → ℂ)) ↦ CLFOLDOPP.oc cs q.1) ⋯
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO2.FRel`](VERIFY-DEFINITIONS-2.md#def-fliso2-frel).

<a id="def-fliso2-fp-value"></a>
**`FLISO2.FP.value`** (line 602). the value `f(x)` of `[x, f]`.

```lean
def FLISO2.FP.value : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [inst_3 : Finite W] → {cs : CoxeterSystem M W} → FLISO2.FP cs → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} ↦
  Quotient.lift (fun (q : ↑(CLCHART.Reg cs) × ((B → ℂ) → B → ℂ)) ↦ q.2 (CLFOLDOPP.vc cs ↑q.1)) ⋯
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO2.FRel`](VERIFY-DEFINITIONS-2.md#def-fliso2-frel).

<a id="def-fliso2-isflat"></a>
**`FLISO2.IsFlat`** (line 608). A flat map on the open set `N`: each `F w`, `w ∈ N`, is a class `[x, f]` with a frame `f` at `x` and has the value `w`, and `F` is continuous: if `F w = [x, f]` then for `w'` near `w` the point `F w'` is `[x', f]` with `x'` near `x`.

```lean
def FLISO2.IsFlat : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B → ℂ) → FLISO2.FP cs) → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : (B → ℂ) → FLISO2.FP cs) (N : Set (B → ℂ)) ↦
  ∀ w ∈ N,
    (∃ (x : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ), F w = FLISO2.fp cs x f ∧ CLMAXI.IsFrame cs χ f x) ∧
      (F w).value = w ∧
        ∀ (x : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
          F w = FLISO2.fp cs x f → ∀ U ∈ nhds x, ∀ᶠ (w' : B → ℂ) in nhdsWithin w N, ∃ x' ∈ U, F w' = FLISO2.fp cs x' f
```

Uses: [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO2.fp`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-2), [`FLISO2.FP.value`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-value).

<a id="def-fliso2-act"></a>
**`FLISO2.act`** (line 612). `T · [x, f] = [x, T f]` for a map `T` of the values.

```lean
def FLISO2.act : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] → {cs : CoxeterSystem M W} → ((B → ℂ) → B → ℂ) → FLISO2.FP cs → FLISO2.FP cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (T : (B → ℂ) → B → ℂ) ↦
  Quotient.map (fun (q : ↑(CLCHART.Reg cs) × ((B → ℂ) → B → ℂ)) ↦ (q.1, fun (z : B → ℂ) ↦ T (q.2 z))) ⋯
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO2.FRel`](VERIFY-DEFINITIONS-2.md#def-fliso2-frel).

<a id="def-fliso2-tx"></a>
**`FLISO2.tx`** (line 617). the point `e^(2iς/L) x`, `L = h + 2`.

```lean
def FLISO2.tx : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ → ↑(CLCHART.Reg cs) → ↑(CLCHART.Reg cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ς : ℝ) (x : ↑(CLCHART.Reg cs)) ↦
  ⟨CLFOLDOPP.mv cs (REDUCE.lam χ * (↑ς * Complex.I)) ↑x, ⋯⟩
```

Uses: [`REDUCE.lam`](VERIFY-DEFINITIONS-3.md#def-reduce-lam), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.mv`](VERIFY-DEFINITIONS-2.md#def-clfoldopp-mv), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-fliso2-cont"></a>
**`FLISO2.cont`** (line 620). the continuation of the family `f` of period functions near `x` along `r ↦ e^(2irς/L) x`, `0 ≤ r ≤ 1`: near `e^(2iς/L) x` it is `z ↦ e^(iς) f(e^(-2iς/L) z)`.

```lean
def FLISO2.cont : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ → ((B → ℂ) → B → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (ς : ℝ)
    (f : (B → ℂ) → B → ℂ) (z : B → ℂ) ↦
  Complex.exp (↑ς * Complex.I) • f (Complex.exp (-(REDUCE.lam χ * (↑ς * Complex.I))) • z)
```

Uses: [`REDUCE.lam`](VERIFY-DEFINITIONS-3.md#def-reduce-lam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fliso2-rot"></a>
**`FLISO2.rot`** (line 655). `rot_ς [x, f] = [e^(2iς/L) x, f]`, with `f` continued along `r ↦ e^(2irς/L) x`.

```lean
def FLISO2.rot : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ → FLISO2.FP cs → FLISO2.FP cs :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ς : ℝ) ↦
  Quotient.map (fun (q : ↑(CLCHART.Reg cs) × ((B → ℂ) → B → ℂ)) ↦ (FLISO2.tx χ ς q.1, FLISO2.cont χ ς q.2)) ⋯
```

Uses: [`FLISO2.cont`](VERIFY-DEFINITIONS-2.md#def-fliso2-cont), [`FLISO2.tx`](VERIFY-DEFINITIONS-2.md#def-fliso2-tx), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO2.FRel`](VERIFY-DEFINITIONS-2.md#def-fliso2-frel).

<a id="def-fliso2-isp"></a>
**`FLISO2.IsP`** (line 981). The functions `p_j` of the text: `p_j` spans the period functions on `V_+ + iV` that vanish on the edge condition of the node `j` (`p_j` is a positive multiple of the edge basis `p⁰` with `p⁰_j(ω_i) = δ_ij`), and the positive factors are chosen such that the half turns are `t_k p_j = p_j + i Γ_kj p_k` (`Γ_kk = 0`).

```lean
def FLISO2.IsP : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (P : B → (B → ℂ) → ℂ) ↦
  (∃ (p : B → (B → ℂ) → ℂ) (s : B → ℝ),
      CLORTH.IsEdgeBasis cs χ ω p ∧ (∀ (j : B), 0 < s j) ∧ ∀ (j : B) (z : B → ℂ), P j z = ↑(s j) * p j z) ∧
    ∀ (k j : B),
      CLHREAL.IsTurn cs χ 1 k (P j) fun (z : B → ℂ) ↦
        P j z + Complex.I * ↑(if k = j then 0 else FLISO2.gam M k j) * P k z
```

Uses: [`CLORTH.IsEdgeBasis`](VERIFY-DEFINITIONS.md#def-clorth-isedgebasis), [`FLISO2.gam`](VERIFY-DEFINITIONS-2.md#def-fliso2-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHREAL.IsTurn`](VERIFY-DEFINITIONS.md#def-clhreal-isturn).

<a id="def-fliso2-pt"></a>
**`FLISO2.pt`** (line 987). the time `s` of the place `(s, j)` of `O_t`: `s = t` for `j ∈ I_t` and `s = t - 1` for the other nodes.

```lean
def FLISO2.pt : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → B → ℤ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) (j : B) ↦
  if χ.colour j = FLISO2.ct t then t else t - 1
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct).

<a id="def-fliso2-bv"></a>
**`FLISO2.bv`** (line 990). the point `v` with `v_(s,j) = e^(i(ς - sπ/2)) p_j(x)`.

```lean
def FLISO2.bv : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ℤ → ℝ → (B → ℝ) → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ)
    (t : ℤ) (ς : ℝ) (x : B → ℝ) (j : B) ↦
  Complex.exp (↑(ς - ↑(FLISO2.pt χ t j) * (Real.pi / 2)) * Complex.I) * P j (OBEDGE.re2c x)
```

Uses: [`FLISO2.pt`](VERIFY-DEFINITIONS-2.md#def-fliso2-pt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c).

<a id="def-fliso2-bf"></a>
**`FLISO2.bf`** (line 994). the family `f_(s,j) = e^(-isπ/2) p_j`.

```lean
def FLISO2.bf : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ℤ → (B → ℂ) → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ)
    (t : ℤ) (z : B → ℂ) (j : B) ↦
  Complex.exp (↑(-(↑(FLISO2.pt χ t j) * (Real.pi / 2))) * Complex.I) * P j z
```

Uses: [`FLISO2.pt`](VERIFY-DEFINITIONS-2.md#def-fliso2-pt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fliso2-beltval"></a>
**`FLISO2.BeltVal`** (line 998). the values of `𝓑_t`: for `x ∈ V_+` and `tπ/2 < ς < (t+1)π/2`, `F(v) = [e^(2iς/L) x, f]` at `v_(s,j) = e^(i(ς - sπ/2)) p_j(x)`, with `f_(s,j) = e^(-isπ/2) p_j` continued along the arc from `x`.

```lean
def FLISO2.BeltVal : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ℤ → ((B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ) (t : ℤ) (F : (B → ℂ) → FLISO2.FP cs) ↦
  ∀ (y : ↑(CLCHART.Reg cs)),
    ∀ x ∈ OBEDGE.oCh M,
      CLFOLDOPP.vc cs ↑y = OBEDGE.re2c x →
        ∀ (ς : ℝ),
          ↑t * (Real.pi / 2) < ς →
            ς < (↑t + 1) * (Real.pi / 2) →
              F (FLISO2.bv χ P t ς x) = FLISO2.fp cs (FLISO2.tx χ ς y) (FLISO2.cont χ ς (FLISO2.bf χ P t))
```

Uses: [`FLISO2.cont`](VERIFY-DEFINITIONS-2.md#def-fliso2-cont), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO2.tx`](VERIFY-DEFINITIONS-2.md#def-fliso2-tx), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLISO2.fp`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-2), [`FLISO2.bf`](VERIFY-DEFINITIONS-2.md#def-fliso2-bf), [`FLISO2.bv`](VERIFY-DEFINITIONS-2.md#def-fliso2-bv).

<a id="def-fliso2-po"></a>
**`FLISO2.pO`** (line 1003). `p^O`: `p_i` for `i ∈ I_0` and `i p_k` for `k ∈ I_1`.

```lean
def FLISO2.pO : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ)
    (z : B → ℂ) (j : B) ↦
  if χ.colour j = false then P j z else Complex.I * P j z
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fliso2-rp"></a>
**`FLISO2.RP`** (line 1006). `ℂ^A_→`: all real parts are positive.

```lean
def FLISO2.RP : (B : Type) → Set (B → ℂ) :=
fun (B : Type) ↦ {w : B → ℂ | ∀ (j : B), 0 < (w j).re}
```

<a id="def-fliso2-baseval"></a>
**`FLISO2.BaseVal`** (line 1009). the values of `𝒢_O` in the theorem on the first tube: `F(w) = [e^(-iε) x, p^O]` at `w = p^O(e^(-iε) x)`, for `x ∈ V_+` and `0 < ε < π/L`.

```lean
def FLISO2.BaseVal : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ((B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ) (F : (B → ℂ) → FLISO2.FP cs) ↦
  ∀ (e : ↑(CLCHART.Reg cs)) (x : B → ℝ) (ε : ℝ),
    x ∈ OBEDGE.oCh M →
      0 < ε →
        ε < Real.pi / (↑χ.order + 2) →
          CLFOLDOPP.vc cs ↑e = Complex.exp (↑(-ε) * Complex.I) • OBEDGE.re2c x →
            F (FLISO2.pO χ P (CLFOLDOPP.vc cs ↑e)) = FLISO2.fp cs e (FLISO2.pO χ P)
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.pO`](VERIFY-DEFINITIONS-2.md#def-fliso2-po), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLISO2.fp`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-2), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso2-rm"></a>
**`FLISO2.RM`** (line 1013). the real spaces `ℳ_ℝ(x)` of the colouring `I = I_0 ⊔ I_1`:

```lean
def FLISO2.RM : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ) ↦
  CLHREAL.RF cs (QGFan.op χ) P
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`QGFan.op`](VERIFY-DEFINITIONS.md#def-qgfan-op), [`CLHREAL.RF`](VERIFY-DEFINITIONS.md#def-clhreal-rf), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc).

<a id="def-fliso2-realon"></a>
**`FLISO2.RealOn`** (line 1016). a flat map is real: at each point its frame consists of functions of `ℳ_ℝ`.

```lean
def FLISO2.RealOn : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → ((B → ℂ) → FLISO2.FP cs) → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ) (F : (B → ℂ) → FLISO2.FP cs) (N : Set (B → ℂ)) ↦
  ∀ w ∈ N,
    ∀ (x : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
      F w = FLISO2.fp cs x f → ∀ (i : B), (fun (z : B → ℂ) ↦ f z i) ∈ FLISO2.RM cs χ P x
```

Uses: [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO2.RM`](VERIFY-DEFINITIONS-2.md#def-fliso2-rm), [`FLISO2.fp`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-2).

<a id="def-fliso2-tubelaw"></a>
**`FLISO2.TubeLaw`** (line 1607). the law of the maps `𝒢_C`: `𝒢_C(w) = G^(C O_t) · 𝓑_t((G^(C O_t))⁻¹ w)` for each `t` and each `w` of the tube with `(G^(C O_t))⁻¹ w` in the domain of `𝓑_t`.

```lean
def FLISO2.TubeLaw : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs → (ℤ → (B → ℂ) → FLISO2.FP cs) → (B → B →₀ ℝ) → ((B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) (C : B → B →₀ ℝ) (F : (B → ℂ) → FLISO2.FP cs) ↦
  ∀ (t : ℤ),
    ∀ w ∈ FLISO2.RP B,
      CLCROSS.rm (CLHALF.Gm cs χ C (FLISO2.OO χ t))⁻¹ w ∈ REDUCE.HP B →
        F w =
          FLISO2.act (CLCROSS.rm (CLHALF.Gm cs χ C (FLISO2.OO χ t)))
            (𝓑 t (CLCROSS.rm (CLHALF.Gm cs χ C (FLISO2.OO χ t))⁻¹ w))
```

Uses: [`FLISO2.OO`](VERIFY-DEFINITIONS-2.md#def-fliso2-oo), [`FLISO2.act`](VERIFY-DEFINITIONS-2.md#def-fliso2-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCROSS.rm`](VERIFY-DEFINITIONS-2.md#def-clcross-rm), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLHALF.Gm`](VERIFY-DEFINITIONS.md#def-clhalf-gm), [`FLISO2.RP`](VERIFY-DEFINITIONS-2.md#def-fliso2-rp), [`REDUCE.HP`](VERIFY-DEFINITIONS.md#def-reduce-hp).

<a id="def-fliso2-tp"></a>
**`FLISO2.Tp`** (line 2187). the points with the real part in `C` and the imaginary part in `D`.

```lean
def FLISO2.Tp : {B : Type} → Set (B → ℝ) → Set (B → ℝ) → Set (B → ℂ) :=
fun {B : Type} (C D : Set (B → ℝ)) ↦ {v : B → ℂ | (fun (i : B) ↦ (v i).re) ∈ C ∧ (fun (i : B) ↦ (v i).im) ∈ D}
```

<a id="def-fliso2-cone"></a>
**`FLISO2.Cone`** (line 2257). the cone `P_t`.

```lean
def FLISO2.Cone : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B → ℝ) → ℝ → Set (B → ℝ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) (ce : B → ℝ)
    (ε : ℝ) ↦
  {y : B → ℝ |
    ∃ (σ : ℝ),
      0 < σ ∧
        (∀ (l : B), χ.colour l = FLISO2.ct (t + 1) → |y l| < σ * ε) ∧
          ∀ (j : B), χ.colour j = FLISO2.ct t → |y j - σ * ce j| < σ * ε}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct).

<a id="def-fliso2-nn"></a>
**`FLISO2.NN`** (line 2261). the set `N`.

```lean
def FLISO2.NN : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → Finset B → (B → ℝ) → ℝ → Set (B → ℂ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ)
    (K : Finset B) (ce : B → ℝ) (ε : ℝ) ↦
  {v : B → ℂ |
    (fun (i : B) ↦ (v i).im) ∈ FLISO2.Cone χ t ce ε ∧
      (∀ l ∈ K, 0 < (v l).re) ∧ ∀ (l : B), χ.colour l = FLISO2.ct (t + 1) → l ∉ K → (v l).re < 0}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.Cone`](VERIFY-DEFINITIONS-2.md#def-fliso2-cone), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct).

<a id="def-fliso2-jointlaw"></a>
**`FLISO2.JointLaw`** (line 2560). the law of the map `𝓑_(t,K')`: on the side `Im v_l > 0` it is `𝓑_t`, on the side `Im v_l < 0` it is `𝓑_(t+1)` in the coordinates `M_(t,K') v`.

```lean
def FLISO2.JointLaw : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs →
                (ℤ → (B → ℂ) → FLISO2.FP cs) → ℤ → Finset B → Set (B → ℂ) → ((B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) (t : ℤ) (K : Finset B) (N : Set (B → ℂ))
    (F : (B → ℂ) → FLISO2.FP cs) ↦
  (∀ v ∈ N, (∀ (l : B), χ.colour l = FLISO2.ct (t + 1) → 0 < (v l).im) → F v = 𝓑 t v) ∧
    ∀ v ∈ N,
      (∀ (l : B), χ.colour l = FLISO2.ct (t + 1) → (v l).im < 0) →
        FLISO2.act (CLCROSS.rm (FLISO2.Mt χ t K)) (F v) = 𝓑 (t + 1) (CLCROSS.rm (FLISO2.Mt χ t K) v)
```

Uses: [`FLISO2.act`](VERIFY-DEFINITIONS-2.md#def-fliso2-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.Mt`](VERIFY-DEFINITIONS-2.md#def-fliso2-mt), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct), [`CLCROSS.rm`](VERIFY-DEFINITIONS-2.md#def-clcross-rm), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp).

<a id="def-fliso2-x0"></a>
**`FLISO2.x0`** (line 2607). the point `x_0 = ∑_(j ∈ I_t) ω_j`.

```lean
def FLISO2.x0 : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (t : ℤ) (i : B) ↦
  ∑ j : B with χ.colour j = FLISO2.ct t, (ω j) i
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct).

<a id="def-fliso2-s25"></a>
**`FLISO2.S25`** (line 2642). The belt (Lemma VI.30).

```lean
def FLISO2.S25 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ((∀ (t : ℤ), FANCHAR.Lists χ (FLISO2.OO χ t)) ∧
      (∀ (j : B), FLISO2.OO χ 0 j = -F16.simpleRoot j) ∧
        (∀ (k : B), χ.colour k = true → ↑(FLISO2.lb χ (-1) k) = -F16.simpleRoot k) ∧
          (∀ (t : ℤ) (j : B), FLISO2.OO χ (t + 2) j = F16.Rphi χ (FLISO2.OO χ t j)) ∧
            (∀ (t : ℤ) (b : VIII10A.Lbl cs),
                ↑(HXT41.levIdx χ ↑b) ≡ t [ZMOD ↑χ.order + 2] ↔
                  ∃! j : B, χ.colour j = FLISO2.ct t ∧ FLISO2.lb χ t j = b) ∧
              (∀ (t₀ : ℤ) (b : VIII10A.Lbl cs),
                  ∃ (t : ℤ), t₀ ≤ t ∧ t ≤ t₀ + ↑χ.order ∧ ∃ (j : B), FLISO2.OO χ t j = ↑b) ∧
                ∀ (t : ℤ),
                  FLISO2.OJ χ t ∅ = FLISO2.OO χ t ∧
                    FLISO2.OJ χ t {l : B | χ.colour l = FLISO2.ct (t + 1)} = FLISO2.OO χ (t + 1) ∧
                      ∀ (J : Finset B) (l : B),
                        (∀ j ∈ J, χ.colour j = FLISO2.ct (t + 1)) →
                          χ.colour l = FLISO2.ct (t + 1) →
                            l ∉ J →
                              FANCHAR.Lists χ (FLISO2.OJ χ t J) ∧
                                FLISO2.OJ χ t J l = ↑(FLISO2.lb χ (t - 1) l) ∧
                                  FLISO2.OJ χ t (insert l J) l = ↑(FLISO2.lb χ (t + 1) l) ∧
                                    CLJUMP.IsFlipAt χ (FLISO2.OJ χ t J) (FLISO2.OJ χ t (insert l J)) l) ∧
    (∀ (t : ℤ) (X : Matrix B B ℝ),
        VIII10B.IsExMat χ (FLISO2.OO χ t) X ↔
          ∀ (i j : B),
            X i j =
              if χ.colour i = FLISO2.ct (t + 1) ∧ χ.colour j = FLISO2.ct t then -FLISO2.gam M i j
              else if χ.colour i = FLISO2.ct t ∧ χ.colour j = FLISO2.ct (t + 1) then FLISO2.gam M j i else 0) ∧
      (∀ (C : B → B →₀ ℝ),
          FANCHAR.Lists χ C →
            ∀ (t : ℤ),
              ∃ (K : Finset B),
                (∀ l ∈ K, χ.colour l = FLISO2.ct (t + 1)) ∧
                  (∀ (r : B → ℝ),
                      (∀ (i : B), 0 < r i) →
                        ∀ (l : B),
                          χ.colour l = FLISO2.ct (t + 1) →
                            (l ∈ K → 0 < (CLHALF.Gm cs χ C (FLISO2.OO χ t))⁻¹.mulVec r l) ∧
                              (l ∉ K → (CLHALF.Gm cs χ C (FLISO2.OO χ t))⁻¹.mulVec r l < 0)) ∧
                    CLHALF.Gm cs χ C (FLISO2.OO χ t) * (CLHALF.Gm cs χ C (FLISO2.OO χ t))⁻¹ = 1 ∧
                      CLHALF.Gm cs χ C (FLISO2.OO χ t) = CLHALF.Gm cs χ C (FLISO2.OO χ (t + 1)) * FLISO2.Mt χ t K ∧
                        ∀ (v : B → ℝ) (i : B),
                          (FLISO2.Mt χ t K).mulVec v i =
                            if χ.colour i = FLISO2.ct (t + 1) then -v i else v i + ∑ l ∈ K, FLISO2.gam M i l * v l) ∧
        ∀ (C : B → B →₀ ℝ),
          FANCHAR.Lists χ C →
            ∀ (t₀ : ℤ) (Λ : (B → ℝ) →ₗ[ℝ] ℝ),
              (∀ (t : ℤ),
                  t₀ ≤ t →
                    t ≤ t₀ + ↑χ.order →
                      ∀ (y : B → ℝ), (∀ (i : B), 0 < y i) → 0 ≤ Λ ((CLHALF.Gm cs χ C (FLISO2.OO χ t)).mulVec y)) →
                Λ = 0
```

Uses: [`FLISO2.OJ`](VERIFY-DEFINITIONS-2.md#def-fliso2-oj), [`FLISO2.OO`](VERIFY-DEFINITIONS-2.md#def-fliso2-oo), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FLISO2.gam`](VERIFY-DEFINITIONS-2.md#def-fliso2-gam), [`FLISO2.Mt`](VERIFY-DEFINITIONS-2.md#def-fliso2-mt), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Gm`](VERIFY-DEFINITIONS.md#def-clhalf-gm), [`FLISO2.lb`](VERIFY-DEFINITIONS-2.md#def-fliso2-lb), [`VIII10B.IsExMat`](VERIFY-DEFINITIONS-3.md#def-viii10b-isexmat), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-fliso2-contlaw"></a>
**`FLISO2.ContLaw`** (line 2667). `cont χ ς f` is the continuation of the frame `f` at `x` along the arc `ς ↦ e^(2iς/L) x`: it starts with `f`, it is a frame at each point of the arc, and near each point of the arc it does not change with `ς`; the points `e^(ir) x`, `x ∈ V_+`, are regular.

```lean
def FLISO2.ContLaw : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∀ x ∈ OBEDGE.oCh M,
      ∀ (r : ℝ), ∃! y : ↑(CLCHART.Reg cs), CLFOLDOPP.vc cs ↑y = Complex.exp (↑r * Complex.I) • OBEDGE.re2c x) ∧
    ∀ (x : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
      CLMAXI.IsFrame cs χ f x →
        FLISO2.cont χ 0 f = f ∧
          ∀ (ς₀ : ℝ),
            CLFOLDOPP.vc cs ↑(FLISO2.tx χ ς₀ x) =
                Complex.exp (2 / (↑χ.order + 2) * (↑ς₀ * Complex.I)) • CLFOLDOPP.vc cs ↑x ∧
              CLMAXI.IsFrame cs χ (FLISO2.cont χ ς₀ f) (FLISO2.tx χ ς₀ x) ∧
                ∀ᶠ (ς : ℝ) in nhds ς₀,
                  FLISO2.cont χ ς f =ᶠ[nhds (CLFOLDOPP.vc cs ↑(FLISO2.tx χ ς x))] FLISO2.cont χ ς₀ f
```

Uses: [`FLISO2.cont`](VERIFY-DEFINITIONS-2.md#def-fliso2-cont), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`FLISO2.tx`](VERIFY-DEFINITIONS-2.md#def-fliso2-tx), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso2-isbelt"></a>
**`FLISO2.IsBelt`** (line 2674). the maps `𝓑_t` of the lemma VI.31.

```lean
def FLISO2.IsBelt : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (ℤ → (B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) ↦
  ∀ (t : ℤ), FLISO2.IsFlat cs χ (𝓑 t) (REDUCE.HP B) ∧ FLISO2.BeltVal χ P t (𝓑 t)
```

Uses: [`FLISO2.BeltVal`](VERIFY-DEFINITIONS-2.md#def-fliso2-beltval), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`FLISO2.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fliso2-isflat), [`REDUCE.HP`](VERIFY-DEFINITIONS.md#def-reduce-hp).

<a id="def-fliso2-s26"></a>
**`FLISO2.S26`** (line 2677). The maps of the belt (Lemma VI.31): for each `t` there is exactly one flat map `𝓑_t` on `ℂ^(O_t)_↑` with the printed values (the points `v` are in `ℂ^(O_t)_↑`, and `v` is the value of the framed point); it is real for the colouring `I = I_0 ⊔ I_1`; and `𝓑_0(v) = rot_(π/2) 𝒢_O(-i v)`, where `𝒢_O` is the one flat map on `ℂ^O_→` with the values of Theorem VI.28.

```lean
def FLISO2.S26 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ) ↦
  (∀ (t : ℤ),
      (∃ (F : (B → ℂ) → FLISO2.FP cs), FLISO2.IsFlat cs χ F (REDUCE.HP B) ∧ FLISO2.BeltVal χ P t F) ∧
        (∀ (F F' : (B → ℂ) → FLISO2.FP cs),
            FLISO2.IsFlat cs χ F (REDUCE.HP B) →
              FLISO2.IsFlat cs χ F' (REDUCE.HP B) →
                FLISO2.BeltVal χ P t F → FLISO2.BeltVal χ P t F' → Set.EqOn F F' (REDUCE.HP B)) ∧
          (∀ (F : (B → ℂ) → FLISO2.FP cs),
              FLISO2.IsFlat cs χ F (REDUCE.HP B) → FLISO2.BeltVal χ P t F → FLISO2.RealOn cs χ P F (REDUCE.HP B)) ∧
            ∀ (y : ↑(CLCHART.Reg cs)),
              ∀ x ∈ OBEDGE.oCh M,
                CLFOLDOPP.vc cs ↑y = OBEDGE.re2c x →
                  ∀ (ς : ℝ),
                    ↑t * (Real.pi / 2) < ς →
                      ς < (↑t + 1) * (Real.pi / 2) →
                        FLISO2.bv χ P t ς x ∈ REDUCE.HP B ∧
                          CLMAXI.IsFrame cs χ (FLISO2.bf χ P t) y ∧
                            (FLISO2.fp cs (FLISO2.tx χ ς y) (FLISO2.cont χ ς (FLISO2.bf χ P t))).value =
                              FLISO2.bv χ P t ς x) ∧
    (∀ (e : ↑(CLCHART.Reg cs)) (x : B → ℝ) (ε : ℝ),
        x ∈ OBEDGE.oCh M →
          0 < ε →
            ε < Real.pi / (↑χ.order + 2) →
              CLFOLDOPP.vc cs ↑e = Complex.exp (↑(-ε) * Complex.I) • OBEDGE.re2c x →
                FLISO2.pO χ P (CLFOLDOPP.vc cs ↑e) ∈ FLISO2.RP B) ∧
      (∃ (G : (B → ℂ) → FLISO2.FP cs), FLISO2.IsFlat cs χ G (FLISO2.RP B) ∧ FLISO2.BaseVal χ P G) ∧
        (∀ (G G' : (B → ℂ) → FLISO2.FP cs),
            FLISO2.IsFlat cs χ G (FLISO2.RP B) →
              FLISO2.IsFlat cs χ G' (FLISO2.RP B) →
                FLISO2.BaseVal χ P G → FLISO2.BaseVal χ P G' → Set.EqOn G G' (FLISO2.RP B)) ∧
          ∀ (F G : (B → ℂ) → FLISO2.FP cs),
            FLISO2.IsFlat cs χ F (REDUCE.HP B) →
              FLISO2.BeltVal χ P 0 F →
                FLISO2.IsFlat cs χ G (FLISO2.RP B) →
                  FLISO2.BaseVal χ P G →
                    ∀ v ∈ REDUCE.HP B,
                      -Complex.I • v ∈ FLISO2.RP B ∧ F v = FLISO2.rot χ (Real.pi / 2) (G (-Complex.I • v))
```

Uses: [`FLISO2.cont`](VERIFY-DEFINITIONS-2.md#def-fliso2-cont), [`FLISO2.BaseVal`](VERIFY-DEFINITIONS-2.md#def-fliso2-baseval), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO2.rot`](VERIFY-DEFINITIONS-2.md#def-fliso2-rot), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`FLISO2.RealOn`](VERIFY-DEFINITIONS-2.md#def-fliso2-realon), [`FLISO2.tx`](VERIFY-DEFINITIONS-2.md#def-fliso2-tx), [`FLISO2.BeltVal`](VERIFY-DEFINITIONS-2.md#def-fliso2-beltval), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.pO`](VERIFY-DEFINITIONS-2.md#def-fliso2-po), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLISO2.RP`](VERIFY-DEFINITIONS-2.md#def-fliso2-rp), [`FLISO2.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fliso2-isflat), [`FLISO2.fp`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-2), [`FLISO2.FP.value`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-value), [`FLISO2.bf`](VERIFY-DEFINITIONS-2.md#def-fliso2-bf), [`REDUCE.HP`](VERIFY-DEFINITIONS.md#def-reduce-hp), [`FLISO2.bv`](VERIFY-DEFINITIONS-2.md#def-fliso2-bv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso2-s27"></a>
**`FLISO2.S27`** (line 2688). Two neighbours on the belt (Proposition VI.32): `x_0 = ∑_(j ∈ I_t) ω_j`, `c_j = p_j(x_0)`; for all small `ε` there is exactly one flat map `𝓑_(t,K')` on `N` that is `𝓑_t` on one side and `𝓑_(t+1)`, in the coordinates `M_(t,K') v`, on the other side.

```lean
def FLISO2.S27 : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → B →₀ ℝ) → (B → (B → ℂ) → ℂ) → (ℤ → (B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) ↦
  ∀ (t : ℤ) (K : Finset B),
    (∀ l ∈ K, χ.colour l = FLISO2.ct (t + 1)) →
      ∃ (ce : B → ℝ),
        (∀ (j : B), P j (OBEDGE.re2c (FLISO2.x0 χ ω t)) = ↑(ce j)) ∧
          (∀ (j : B), χ.colour j = FLISO2.ct t → 0 < ce j) ∧
            ∃ ε₀ > 0,
              ∀ (ε : ℝ),
                0 < ε →
                  ε < ε₀ →
                    (IsOpen (FLISO2.Cone χ t ce ε) ∧
                        Convex ℝ (FLISO2.Cone χ t ce ε) ∧
                          (∀ (a : ℝ), 0 < a → ∀ y ∈ FLISO2.Cone χ t ce ε, a • y ∈ FLISO2.Cone χ t ce ε) ∧
                            IsOpen (FLISO2.NN χ t K ce ε) ∧ Convex ℝ (FLISO2.NN χ t K ce ε)) ∧
                      (∀ v ∈ FLISO2.NN χ t K ce ε,
                          ((∀ (l : B), χ.colour l = FLISO2.ct (t + 1) → 0 < (v l).im) → v ∈ REDUCE.HP B) ∧
                            ((∀ (l : B), χ.colour l = FLISO2.ct (t + 1) → (v l).im < 0) →
                              CLCROSS.rm (FLISO2.Mt χ t K) v ∈ REDUCE.HP B)) ∧
                        (∃ (F : (B → ℂ) → FLISO2.FP cs),
                            FLISO2.IsFlat cs χ F (FLISO2.NN χ t K ce ε) ∧
                              FLISO2.JointLaw χ 𝓑 t K (FLISO2.NN χ t K ce ε) F) ∧
                          ∀ (F F' : (B → ℂ) → FLISO2.FP cs),
                            FLISO2.IsFlat cs χ F (FLISO2.NN χ t K ce ε) →
                              FLISO2.IsFlat cs χ F' (FLISO2.NN χ t K ce ε) →
                                FLISO2.JointLaw χ 𝓑 t K (FLISO2.NN χ t K ce ε) F →
                                  FLISO2.JointLaw χ 𝓑 t K (FLISO2.NN χ t K ce ε) F' →
                                    Set.EqOn F F' (FLISO2.NN χ t K ce ε)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.JointLaw`](VERIFY-DEFINITIONS-2.md#def-fliso2-jointlaw), [`FLISO2.x0`](VERIFY-DEFINITIONS-2.md#def-fliso2-x0), [`FLISO2.Cone`](VERIFY-DEFINITIONS-2.md#def-fliso2-cone), [`FLISO2.Mt`](VERIFY-DEFINITIONS-2.md#def-fliso2-mt), [`FLISO2.ct`](VERIFY-DEFINITIONS-2.md#def-fliso2-ct), [`CLCROSS.rm`](VERIFY-DEFINITIONS-2.md#def-clcross-rm), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLISO2.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fliso2-isflat), [`FLISO2.NN`](VERIFY-DEFINITIONS-2.md#def-fliso2-nn), [`REDUCE.HP`](VERIFY-DEFINITIONS.md#def-reduce-hp).

<a id="def-fliso2-s29"></a>
**`FLISO2.S29`** (line 2697). The tubes of all clusters (Theorem VI.34): for each cluster `C` there is exactly one flat map `𝒢_C` on `ℂ^C_→` with `𝒢_C(w) = G^(C O_t) · 𝓑_t((G^(C O_t))⁻¹ w)` for every `t`; it is real; for `C = O` it is the map of Theorem VI.28.

```lean
def FLISO2.S29 : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (ℤ → (B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) ↦
  (∀ (C : B → B →₀ ℝ),
      FANCHAR.Lists χ C →
        (∃ (F : (B → ℂ) → FLISO2.FP cs), FLISO2.IsFlat cs χ F (FLISO2.RP B) ∧ FLISO2.TubeLaw χ 𝓑 C F) ∧
          (∀ (F F' : (B → ℂ) → FLISO2.FP cs),
              FLISO2.IsFlat cs χ F (FLISO2.RP B) →
                FLISO2.IsFlat cs χ F' (FLISO2.RP B) →
                  FLISO2.TubeLaw χ 𝓑 C F → FLISO2.TubeLaw χ 𝓑 C F' → Set.EqOn F F' (FLISO2.RP B)) ∧
            ∀ (F : (B → ℂ) → FLISO2.FP cs),
              FLISO2.IsFlat cs χ F (FLISO2.RP B) → FLISO2.TubeLaw χ 𝓑 C F → FLISO2.RealOn cs χ P F (FLISO2.RP B)) ∧
    ∀ (F : (B → ℂ) → FLISO2.FP cs),
      FLISO2.IsFlat cs χ F (FLISO2.RP B) → FLISO2.TubeLaw χ 𝓑 (fun (j : B) ↦ -F16.simpleRoot j) F → FLISO2.BaseVal χ P F
```

Uses: [`FLISO2.BaseVal`](VERIFY-DEFINITIONS-2.md#def-fliso2-baseval), [`FLISO2.RealOn`](VERIFY-DEFINITIONS-2.md#def-fliso2-realon), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`FLISO2.TubeLaw`](VERIFY-DEFINITIONS-2.md#def-fliso2-tubelaw), [`FLISO2.RP`](VERIFY-DEFINITIONS-2.md#def-fliso2-rp), [`FLISO2.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fliso2-isflat), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Fliso4.lean`

<a id="def-flface-issb"></a>
**`FLFACE.IsSB`** (line 31). `p` is a basis of Proposition VI.8: solutions on the tube `C + iV`, continuous on its closure, with `p_j(ω_j) > 0` and `p_j(ω_i) = 0` for `i ≠ j`.

```lean
def FLFACE.IsSB : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) ↦
  (∀ (j : B), CLBOUND.BV cs χ (OBEDGE.tube M) (p j)) ∧
    ∃ (s : B → ℝ), (∀ (j : B), 0 < s j) ∧ ∀ (i j : B), p j (CLFOLDOPP.cv (ω i)) = if i = j then ↑(s j) else 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLBOUND.BV`](VERIFY-DEFINITIONS.md#def-clbound-bv), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-flsect-sec"></a>
**`FLSECT.Sec`** (line 1883). `s` is an inverse map of `v` on the ball with the radius `ρ` round the value of `ξ`, through `ξ`.

```lean
def FLSECT.Sec.{u_1, u_2} : {E : Type u_1} →
  {V : Type u_2} → [TopologicalSpace E] → [NormedAddCommGroup V] → (E → V) → E → ℝ → (V → E) → Prop :=
fun {E : Type u_1} {V : Type u_2} [TopologicalSpace E] [NormedAddCommGroup V] (v : E → V) (ξ : E) (ρ : ℝ) (s : V → E) ↦
  ContinuousOn s (Metric.ball (v ξ) ρ) ∧ s (v ξ) = ξ ∧ ∀ w ∈ Metric.ball (v ξ) ρ, v (s w) = w
```

<a id="def-flface4-gam"></a>
**`FLFACE4.Gam`** (line 2062). `Γ_jl = 2 cos(π/m_jl)`, and `0` on the diagonal.

```lean
def FLFACE4.Gam : {B : Type} → [DecidableEq B] → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (j l : B) ↦
  if j = l then 0 else 2 * Real.cos (Real.pi / ↑(M.M j l))
```

<a id="def-flface4-isp"></a>
**`FLFACE4.IsP`** (line 2067). the normalised functions `p_j`: the half turn of `p_k` at the wall `j` is `p_k ± i Γ_jk p_j`.

```lean
def FLFACE4.IsP : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) ↦
  FLFACE.IsSB cs χ ω p ∧ CLENDS.HalfNum cs χ p (FLFACE4.Gam M)
```

Uses: [`FLFACE4.Gam`](VERIFY-DEFINITIONS-2.md#def-flface4-gam), [`FLFACE.IsSB`](VERIFY-DEFINITIONS-2.md#def-flface-issb), [`CLENDS.HalfNum`](VERIFY-DEFINITIONS-2.md#def-clends-halfnum), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-flface4-ispt"></a>
**`FLFACE4.IsPt`** (line 2070). 

```lean
def FLFACE4.IsPt : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → (B → ℂ) → ℂ) → ↑(CLCHART.Reg cs) → FLISO1.UT cs χ B → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (e : ↑(CLCHART.Reg cs)) (m : FLISO1.UT cs χ B) ↦
  ∃ (h : FLISO1.IsFr cs χ (fun (z : B → ℂ) (j : B) ↦ p j z) e),
    m = FLISO1.mkU cs χ e (fun (z : B → ℂ) (j : B) ↦ p j z) h
```

Uses: [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-flface4-isact"></a>
**`FLFACE4.IsAct`** (line 2072). `u' = T · u` in `U_A`: `u = [x, f]` and `u' = [x, T f]`.

```lean
def FLFACE4.IsAct : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                {A : Type} → [inst_4 : Fintype A] → ((A → ℂ) → A → ℂ) → FLISO1.UA cs χ A → FLISO1.UA cs χ A → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) {A : Type} [Fintype A] (T : (A → ℂ) → A → ℂ) (u u' : FLISO1.UA cs χ A) ↦
  ∃ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e) (h' :
    FLISO1.IsFr cs χ (fun (z : B → ℂ) ↦ T (f z)) e),
    u = FLISO1.cl cs χ (FLISO1.mkU cs χ e f h) ∧ u' = FLISO1.cl cs χ (FLISO1.mkU cs χ e (fun (z : B → ℂ) ↦ T (f z)) h')
```

Uses: [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr).

<a id="def-flface4-face1"></a>
**`FLFACE4.Face1`** (line 2076). Proposition VI.23 (1); `U z l = u_l(z)` for `l ∈ K` and `U z j = g_j(z)` for `j ∉ K`.

```lean
def FLFACE4.Face1 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs →
                Finset B → (B → (B → ℂ) → ℂ) → (B → ℝ) → (B → ℝ) → Set (B → ℂ) → ℝ → ((B → ℂ) → B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (K : Finset B) (p : B → (B → ℂ) → ℂ) (x₀ c : B → ℝ) (N : Set (B → ℂ)) (r₀ : ℝ)
    (U : (B → ℂ) → B → ℂ) ↦
  IsOpen N ∧
    OBEDGE.re2c x₀ ∈ N ∧
      0 < r₀ ∧
        (∀ l ∈ K, ⇑(CLHREAL.wC cs (cs.simple l)) '' N = N) ∧
          AnalyticOnNhd ℂ U N ∧
            Set.BijOn U N {w : B → ℂ | ∀ (j : B), ‖w j - ↑(c j)‖ < r₀} ∧
              (∃ (Ψ : (B → ℂ) → B → ℂ),
                  AnalyticOnNhd ℂ Ψ {w : B → ℂ | ∀ (j : B), ‖w j - ↑(c j)‖ < r₀} ∧ ∀ z ∈ N, Ψ (U z) = z) ∧
                (∀ (x : B → ℝ), OBEDGE.re2c x ∈ N → ∀ (j : B), (U (OBEDGE.re2c x) j).im = 0) ∧
                  (∀ z ∈ N,
                      (∃ x ∈ OBEDGE.oCh M, z = OBEDGE.re2c x) ↔ (∀ (j : B), (U z j).im = 0) ∧ ∀ l ∈ K, 0 < (U z l).re) ∧
                    (∀ z ∈ N,
                        (∃ (b : VIII10A.Lbl cs), F16.IsNonneg ↑b ∧ (CLFOLDOPP.pr M ↑b) z = 0) ↔ ∏ l ∈ K, U z l = 0) ∧
                      (∀ l ∈ K, ∀ z ∈ N, U ((CLHREAL.wC cs (cs.simple l)) z) = Function.update (U z) l (-U z l)) ∧
                        (∀ x ∈ OBEDGE.oCh M,
                            OBEDGE.re2c x ∈ N →
                              (∀ l ∈ K,
                                  p l (OBEDGE.re2c x) = U (OBEDGE.re2c x) l ^ 2 ∧
                                    0 < (p l (OBEDGE.re2c x)).re ∧ (p l (OBEDGE.re2c x)).im = 0) ∧
                                ∀ j ∉ K,
                                  p j (OBEDGE.re2c x) =
                                    U (OBEDGE.re2c x) j +
                                      ∑ l ∈ K,
                                        ↑(FLFACE4.Gam M j l / (2 * Real.pi)) *
                                          (p l (OBEDGE.re2c x) * ↑(Real.log (p l (OBEDGE.re2c x)).re))) ∧
                          ∀ (γ : ↑unitInterval → ↑(CLCHART.Reg cs)),
                            Continuous γ →
                              (∀ (s : ↑unitInterval), CLFOLDOPP.vc cs ↑(γ s) ∈ N) →
                                (∃ x ∈ OBEDGE.oCh M, CLFOLDOPP.vc cs ↑(γ 0) = OBEDGE.re2c x) →
                                  (∃ (φ : ↑unitInterval → FLISO1.UT cs χ B),
                                      Continuous φ ∧
                                        (∀ (s : ↑unitInterval), FLISO1.UT.pt cs χ (φ s) = γ s) ∧
                                          FLFACE4.IsPt cs χ p (γ 0) (φ 0)) ∧
                                    ∀ (φ : ↑unitInterval → FLISO1.UT cs χ B),
                                      Continuous φ →
                                        (∀ (s : ↑unitInterval), FLISO1.UT.pt cs χ (φ s) = γ s) →
                                          FLFACE4.IsPt cs χ p (γ 0) (φ 0) →
                                            ∃ (L : ↑unitInterval → B → ℂ),
                                              (∀ l ∈ K, Continuous fun (s : ↑unitInterval) ↦ L s l) ∧
                                                (∀ l ∈ K, (L 0 l).im = 0) ∧
                                                  (∀ (s : ↑unitInterval),
                                                      ∀ l ∈ K,
                                                        Complex.exp (L s l) = FLISO1.UT.val cs χ (φ s) l ∧
                                                          FLISO1.UT.val cs χ (φ s) l =
                                                            U (CLFOLDOPP.vc cs ↑(γ s)) l ^ 2) ∧
                                                    ∀ (s : ↑unitInterval),
                                                      ∀ j ∉ K,
                                                        FLISO1.UT.val cs χ (φ s) j =
                                                          U (CLFOLDOPP.vc cs ↑(γ s)) j +
                                                            ∑ l ∈ K,
                                                              ↑(FLFACE4.Gam M j l / (2 * Real.pi)) *
                                                                (FLISO1.UT.val cs χ (φ s) l * L s l)
```

Uses: [`FLFACE4.Gam`](VERIFY-DEFINITIONS-2.md#def-flface4-gam), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`FLISO1.UT.pt`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-pt), [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLFACE4.IsPt`](VERIFY-DEFINITIONS-2.md#def-flface4-ispt), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-flface4-zs"></a>
**`FLFACE4.Zs`** (line 2093). the set `Z_ε`.

```lean
def FLFACE4.Zs : {B : Type} → (K : Finset B) → (B → ℝ) → ℝ → ℝ → Set ((B → ℂ) × (↥K → ℝ)) :=
fun {B : Type} (K : Finset B) (c : B → ℝ) (ςm ε : ℝ) ↦
  {q : (B → ℂ) × (↥K → ℝ) |
    (∀ (l : ↥K), 0 < ‖q.1 ↑l‖ ∧ ‖q.1 ↑l‖ < ε ∧ q.1 ↑l = ↑‖q.1 ↑l‖ * Complex.exp (Complex.I * ↑(q.2 l)) ∧ |q.2 l| < ςm) ∧
      ∀ j ∉ K, ‖q.1 j - ↑(c j)‖ < ε}
```

<a id="def-flface4-zr"></a>
**`FLFACE4.Zr`** (line 2097). the points of `Z_ε` with `ς = 0` and `z` real.

```lean
def FLFACE4.Zr : {B : Type} → (K : Finset B) → (c : B → ℝ) → (ςm ε : ℝ) → ↑(FLFACE4.Zs K c ςm ε) → Prop :=
fun {B : Type} (K : Finset B) (c : B → ℝ) (ςm ε : ℝ) (q : ↑(FLFACE4.Zs K c ςm ε)) ↦
  (↑q).2 = 0 ∧ ∀ (j : B), ((↑q).1 j).im = 0
```

Uses: [`FLFACE4.Zs`](VERIFY-DEFINITIONS-2.md#def-flface4-zs).

<a id="def-flface4-face2"></a>
**`FLFACE4.Face2`** (line 2100). Proposition VI.23 (2); `F(z, ς) = (Y(z, ς), p)`, `p` continued along `Y`.

```lean
def FLFACE4.Face2 : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                (K : Finset B) →
                  (B → (B → ℂ) → ℂ) →
                    (B → ℝ) →
                      (c : B → ℝ) →
                        Set (B → ℂ) →
                          ((B → ℂ) → B → ℂ) →
                            (ςm ε : ℝ) →
                              (↑(FLFACE4.Zs K c ςm ε) → ↑(CLCHART.Reg cs)) →
                                (↑(FLFACE4.Zs K c ςm ε) → FLISO1.UT cs χ B) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (K : Finset B) (p : B → (B → ℂ) → ℂ) (x₀ c : B → ℝ) (N : Set (B → ℂ)) (U : (B → ℂ) → B → ℂ)
    (ςm ε : ℝ) (Y : ↑(FLFACE4.Zs K c ςm ε) → ↑(CLCHART.Reg cs)) (F : ↑(FLFACE4.Zs K c ςm ε) → FLISO1.UT cs χ B) ↦
  Continuous Y ∧
    (∀ (q : ↑(FLFACE4.Zs K c ςm ε)), CLFOLDOPP.vc cs ↑(Y q) ∈ N) ∧
      (∀ᶠ (x : B → ℝ) in nhds x₀,
          x ∈ OBEDGE.oCh M →
            ∃ (h : (fun (j : B) ↦ p j (OBEDGE.re2c x), 0) ∈ FLFACE4.Zs K c ςm ε),
              CLFOLDOPP.vc cs ↑(Y ⟨(fun (j : B) ↦ p j (OBEDGE.re2c x), 0), h⟩) = OBEDGE.re2c x) ∧
        Continuous F ∧
          (∀ (q : ↑(FLFACE4.Zs K c ςm ε)), FLISO1.UT.pt cs χ (F q) = Y q) ∧
            (∀ (q : ↑(FLFACE4.Zs K c ςm ε)),
                FLFACE4.Zr K c ςm ε q →
                  (∃ x ∈ OBEDGE.oCh M, CLFOLDOPP.vc cs ↑(Y q) = OBEDGE.re2c x) ∧ FLFACE4.IsPt cs χ p (Y q) (F q)) ∧
              (∀ (q : ↑(FLFACE4.Zs K c ςm ε)), FLISO1.UT.val cs χ (F q) = (↑q).1) ∧
                (∀ (q : ↑(FLFACE4.Zs K c ςm ε)),
                    ∃ (β : ↑unitInterval → ↑(FLFACE4.Zs K c ςm ε)),
                      Continuous β ∧ FLFACE4.Zr K c ςm ε (β 0) ∧ β 1 = q) ∧
                  (∀ (β : ↑unitInterval → ↑(FLFACE4.Zs K c ςm ε)),
                      Continuous β →
                        FLFACE4.Zr K c ςm ε (β 0) →
                          ∀ (φ : ↑unitInterval → FLISO1.UT cs χ B),
                            Continuous φ →
                              (∀ (s : ↑unitInterval), FLISO1.UT.pt cs χ (φ s) = Y (β s)) →
                                FLFACE4.IsPt cs χ p (Y (β 0)) (φ 0) → φ 1 = F (β 1)) ∧
                    (Continuous fun (q : ↑(FLFACE4.Zs K c ςm ε)) ↦ FLISO1.cl cs χ (F q)) ∧
                      (∀ (q : ↑(FLFACE4.Zs K c ςm ε)), FLISO1.UA.val cs χ (FLISO1.cl cs χ (F q)) = (↑q).1) ∧
                        ∀ (q : ↑(FLFACE4.Zs K c ςm ε)) (l : ↥K),
                          U (CLFOLDOPP.vc cs ↑(Y q)) ↑l = ↑√‖(↑q).1 ↑l‖ * Complex.exp (Complex.I * ↑((↑q).2 l) / 2)
```

Uses: [`FLFACE4.Zs`](VERIFY-DEFINITIONS-2.md#def-flface4-zs), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO1.UA.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua-val), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLFACE4.Zr`](VERIFY-DEFINITIONS-2.md#def-flface4-zr), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`FLISO1.UT.pt`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-pt), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLFACE4.IsPt`](VERIFY-DEFINITIONS-2.md#def-flface4-ispt), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-flface4-tw"></a>
**`FLFACE4.Tw`** (line 2110). the matrix `M` of (3).

```lean
def FLFACE4.Tw : {B : Type} → [DecidableEq B] → CoxeterMatrix B → Finset B → Finset B → (B → ℂ) → B → ℂ :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (K K' : Finset B) (z : B → ℂ) (j : B) ↦
  if j ∈ K then z j else z j + Complex.I * ∑ l ∈ K', ↑(FLFACE4.Gam M j l) * z l
```

Uses: [`FLFACE4.Gam`](VERIFY-DEFINITIONS-2.md#def-flface4-gam).

<a id="def-flface4-face3"></a>
**`FLFACE4.Face3`** (line 2113). Proposition VI.23 (3); the product of the `s_l`, `l ∈ K'`, in each order.

```lean
def FLFACE4.Face3 : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                (K : Finset B) →
                  (c : B → ℝ) →
                    (ςm ε : ℝ) →
                      (↑(FLFACE4.Zs K c ςm ε) → ↑(CLCHART.Reg cs)) →
                        (↑(FLFACE4.Zs K c ςm ε) → FLISO1.UT cs χ B) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (K : Finset B) (c : B → ℝ) (ςm ε : ℝ) (Y : ↑(FLFACE4.Zs K c ςm ε) → ↑(CLCHART.Reg cs))
    (F : ↑(FLFACE4.Zs K c ςm ε) → FLISO1.UT cs χ B) ↦
  ∀ K' ⊆ K,
    ∀ (q q' : ↑(FLFACE4.Zs K c ςm ε)),
      (∀ (l : ↥K), (↑q').2 l = (↑q).2 l + if ↑l ∈ K' then 2 * Real.pi else 0) →
        (↑q').1 = FLFACE4.Tw M K K' (↑q).1 →
          (∀ (o : List B), o.Nodup → o.toFinset = K' → Y q' = (List.map cs.simple o).prod • Y q) ∧
            FLFACE4.IsAct cs χ (FLFACE4.Tw M K K') (FLISO1.cl cs χ (F q)) (FLISO1.cl cs χ (F q'))
```

Uses: [`FLFACE4.Zs`](VERIFY-DEFINITIONS-2.md#def-flface4-zs), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLFACE4.IsAct`](VERIFY-DEFINITIONS-2.md#def-flface4-isact), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLFACE4.Tw`](VERIFY-DEFINITIONS-2.md#def-flface4-tw), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-flface4-faceall"></a>
**`FLFACE4.FaceAll`** (line 2118). Proposition VI.23.

```lean
def FLFACE4.FaceAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) ↦
  ∀ (K : Finset B),
    K.Nonempty →
      (∀ k ∈ K, ∀ l ∈ K, k ≠ l → M.M k l = 2) →
        ∀ x₀ ∈ OBEDGE.cCh M,
          (∀ (j : B), (OBEDGE.prR M (F16.simpleRoot j)) x₀ = 0 ↔ j ∈ K) →
            ∃ (c : B → ℝ),
              (∀ (j : B), p j (OBEDGE.re2c x₀) = ↑(c j)) ∧
                (∀ j ∉ K, 0 < c j) ∧
                  (∀ l ∈ K, c l = 0) ∧
                    ∃ (N : Set (B → ℂ)) (r₀ : ℝ) (U : (B → ℂ) → B → ℂ),
                      FLFACE4.Face1 cs χ K p x₀ c N r₀ U ∧
                        ∀ (ςm : ℝ),
                          0 < ςm →
                            ∃ (ε₀ : ℝ),
                              0 < ε₀ ∧
                                ∀ (ε : ℝ),
                                  0 < ε →
                                    ε ≤ ε₀ →
                                      ∃ (Y : ↑(FLFACE4.Zs K c ςm ε) → ↑(CLCHART.Reg cs)) (F :
                                        ↑(FLFACE4.Zs K c ςm ε) → FLISO1.UT cs χ B),
                                        FLFACE4.Face2 cs χ K p x₀ c N U ςm ε Y F ∧ FLFACE4.Face3 cs χ K c ςm ε Y F
```

Uses: [`FLFACE4.Zs`](VERIFY-DEFINITIONS-2.md#def-flface4-zs), [`OBEDGE.cCh`](VERIFY-DEFINITIONS-2.md#def-obedge-cch), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`OBEDGE.prR`](VERIFY-DEFINITIONS.md#def-obedge-prr), [`FLFACE4.Face2`](VERIFY-DEFINITIONS-2.md#def-flface4-face2), [`FLFACE4.Face1`](VERIFY-DEFINITIONS-2.md#def-flface4-face1), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLFACE4.Face3`](VERIFY-DEFINITIONS-2.md#def-flface4-face3), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-flglue-pos"></a>
**`FLGLUE.Pos`** (line 2578). the positive orthant.

```lean
def FLGLUE.Pos : (B : Type) → Set (B → ℝ) :=
fun (B : Type) ↦ {v : B → ℝ | ∀ (j : B), 0 < v j}
```

<a id="def-flend4-po"></a>
**`FLEND4.pO`** (line 2738). the frame `p^O`: `p_i` for `i ∈ I_0` (colour `true`) and `i p_k` for `k ∈ I_1`.

```lean
def FLEND4.pO : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → B → (B → ℂ) → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ)
    (j : B) (z : B → ℂ) ↦
  (if χ.colour j = true then 1 else Complex.I) * p j z
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-flend4-vl"></a>
**`FLEND4.vl`** (line 2741). the point `(v_0, λ v_1)`.

```lean
def FLEND4.vl : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → ℂ → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (v : B → ℝ) (l : ℂ)
    (j : B) ↦
  if χ.colour j = true then ↑(v j) else l * ↑(v j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-flend4-isx"></a>
**`FLEND4.IsX`** (line 2744). `x = x(v, s)`.

```lean
def FLEND4.IsX : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℝ) → ℝ → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (s : ℝ) (x : B → ℝ) ↦
  x ∈ OBEDGE.oCh M ∧ ∀ (j : B), p j (OBEDGE.re2c x) = if χ.colour j = true then ↑(v j) else ↑(s * v j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c).

<a id="def-flend4-ispto"></a>
**`FLEND4.IsPtO`** (line 2747). `m = (x, p^O)`.

```lean
def FLEND4.IsPtO : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → (B → ℂ) → ℂ) → (B → ℝ) → FLISO1.UT cs χ B → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (x : B → ℝ) (m : FLISO1.UT cs χ B) ↦
  ∃ (e : ↑(CLCHART.Reg cs)), CLFOLDOPP.vc cs ↑e = OBEDGE.re2c x ∧ FLFACE4.IsPt cs χ (FLEND4.pO χ p) e m
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLFACE4.IsPt`](VERIFY-DEFINITIONS-2.md#def-flface4-ispt), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLEND4.pO`](VERIFY-DEFINITIONS-2.md#def-flend4-po), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut).

<a id="def-flend4-endsall"></a>
**`FLEND4.EndsAll`** (line 2750). Lemma VI.24, with the points `x(v, s)`.

```lean
def FLEND4.EndsAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) ↦
  ∃ (X : (B → ℝ) → ℝ → B → ℝ),
    (∀ v ∈ FLGLUE.Pos B, ∀ (s : ℝ), 0 < s → ∀ (x : B → ℝ), FLEND4.IsX cs χ p v s x ↔ x = X v s) ∧
      ContinuousOn (fun (q : (B → ℝ) × ℝ) ↦ X q.1 q.2) {q : (B → ℝ) × ℝ | q.1 ∈ FLGLUE.Pos B ∧ 0 < q.2} ∧
        ∃ (a : (B → ℝ) → ℝ) (b : (B → ℝ) → ℝ) (E₀ : (B → ℝ) × ℂ → FLISO1.UT cs χ B) (Ei :
          (B → ℝ) × ℂ → FLISO1.UT cs χ B),
          ContinuousOn a (FLGLUE.Pos B) ∧
            (∀ v ∈ FLGLUE.Pos B, 0 < a v ∧ a v < 1) ∧
              ContinuousOn b (FLGLUE.Pos B) ∧
                (∀ v ∈ FLGLUE.Pos B, 1 < b v) ∧
                  ContinuousOn E₀ {q : (B → ℝ) × ℂ | q.1 ∈ FLGLUE.Pos B ∧ 0 ≤ q.2.re ∧ 0 < ‖q.2‖ ∧ ‖q.2‖ < a q.1} ∧
                    ContinuousOn Ei {q : (B → ℝ) × ℂ | q.1 ∈ FLGLUE.Pos B ∧ 0 ≤ q.2.re ∧ b q.1 < ‖q.2‖} ∧
                      (∀ v ∈ FLGLUE.Pos B,
                          ∀ (l : ℂ),
                            0 ≤ l.re → 0 < ‖l‖ → ‖l‖ < a v → FLISO1.UT.val cs χ (E₀ (v, l)) = FLEND4.vl χ v l) ∧
                        (∀ v ∈ FLGLUE.Pos B,
                            ∀ (l : ℂ), 0 ≤ l.re → b v < ‖l‖ → FLISO1.UT.val cs χ (Ei (v, l)) = FLEND4.vl χ v l) ∧
                          (∀ v ∈ FLGLUE.Pos B,
                              ∀ (s : ℝ), 0 < s → s < a v → FLEND4.IsPtO cs χ p (X v s) (E₀ (v, ↑s * Complex.I))) ∧
                            ∀ v ∈ FLGLUE.Pos B,
                              ∀ (s : ℝ), b v < s → FLEND4.IsPtO cs χ p (X v s) (Ei (v, ↑s * Complex.I))
```

Uses: [`FLEND4.IsPtO`](VERIFY-DEFINITIONS-2.md#def-flend4-ispto), [`FLGLUE.Pos`](VERIFY-DEFINITIONS-2.md#def-flglue-pos), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLEND4.vl`](VERIFY-DEFINITIONS-2.md#def-flend4-vl), [`FLEND4.IsX`](VERIFY-DEFINITIONS-2.md#def-flend4-isx), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-flrank4-ranktwoall"></a>
**`FLRANK4.RankTwoAll`** (line 3087). Lemma VI.26. `W` has exactly two nodes `b` (index `0`) and `w` (index `1`) with `m_wb ≥ 3`; `f_0 = p b`, `f_1 = p w`.

```lean
def FLRANK4.RankTwoAll : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (w b : B),
  χ.colour w = false →
    χ.colour b = true →
      (∀ (i : B), i = w ∨ i = b) →
        3 ≤ M.M w b →
          ∀ (ω : B → B →₀ ℝ),
            F74.IsFundamentalWeights M ω →
              (∃ (p : B → (B → ℂ) → ℂ),
                  FLFACE.IsSB cs χ ω p ∧ ∀ z ∈ OBEDGE.tube M, (p b fun (i : B) ↦ z ((Equiv.swap w b) i)) = p w z) ∧
                ∀ (p : B → (B → ℂ) → ℂ),
                  FLFACE.IsSB cs χ ω p →
                    (∀ z ∈ OBEDGE.tube M, (p b fun (i : B) ↦ z ((Equiv.swap w b) i)) = p w z) →
                      ∃ (n : ℂ → B → ℂ),
                        ContinuousOn n Complex.slitPlane ∧
                          (∀ l ∈ Complex.slitPlane,
                              n l ∈ OBEDGE.tube M ∧ p b (n l) ≠ 0 ∧ Complex.I * p w (n l) = l * p b (n l)) ∧
                            (∀ (s : ℝ), 0 < s → ∃ x ∈ OBEDGE.oCh M, n (↑s * Complex.I) = OBEDGE.re2c x) ∧
                              ∃ (L : ℂ → ℂ),
                                ContinuousOn L Complex.slitPlane ∧
                                  (∀ l ∈ Complex.slitPlane, Complex.exp (L l) = p b (n l)) ∧
                                    ∀ (s : ℝ), 0 < s → (L (↑s * Complex.I)).im = 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLFACE.IsSB`](VERIFY-DEFINITIONS-2.md#def-flface-issb), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-flplane4-isev"></a>
**`FLPLANE4.IsEv`** (line 3168). a positive eigenvector of the matrix `Γ` with the eigenvalue `2 cos(π/h)`.

```lean
def FLPLANE4.IsEv : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ρ : B → ℝ) ↦
  (∀ (j : B), 0 < ρ j) ∧ ∀ (j : B), ∑ i : B, FLFACE4.Gam M j i * ρ i = 2 * Real.cos (Real.pi / ↑χ.order) * ρ j
```

Uses: [`FLFACE4.Gam`](VERIFY-DEFINITIONS-2.md#def-flface4-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-flplane4-om"></a>
**`FLPLANE4.om`** (line 3171). `ω_(c) = ∑ ρ_i ω_i` over the nodes of the colour `c`.

```lean
def FLPLANE4.om : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → ℝ) → (B → B →₀ ℝ) → Bool → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ρ : B → ℝ) (ω : B → B →₀ ℝ) (c : Bool) ↦
  ∑ i : B with χ.colour i = c, ρ i • ω i
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-flplane4-pl"></a>
**`FLPLANE4.Pl`** (line 3174). the plane `E`.

```lean
def FLPLANE4.Pl : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → ℝ) → (B → B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ρ : B → ℝ) (ω : B → B →₀ ℝ) ↦
  Submodule.span ℝ {FLPLANE4.om cs χ ρ ω true, FLPLANE4.om cs χ ρ ω false}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLPLANE4.om`](VERIFY-DEFINITIONS-2.md#def-flplane4-om).

<a id="def-flplane4-cont"></a>
**`FLPLANE4.Cont`** (line 3177). `F` is a continuation of a period function along the path `γ`.

```lean
def FLPLANE4.Cont : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → (↑unitInterval → B → ℂ) → (↑unitInterval → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (γ : ↑unitInterval → B → ℂ) (F : ↑unitInterval → (B → ℂ) → ℂ) ↦
  (∀ (s : ↑unitInterval), CLFOLDOPP.IsSol cs χ (F s) (γ s)) ∧
    ∀ (s : ↑unitInterval), ∀ᶠ (s' : ↑unitInterval) in nhds s, F s' =ᶠ[nhds (γ s')] F s
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol).

<a id="def-flplane4-planeon"></a>
**`FLPLANE4.PlaneOn`** (line 3180). Lemma VI.25 for one system `cs'` of type `I_2(h)` with the white node `w` and the black node `b`; `L` is the embedding of its space onto `E`, and `LC` is its complex linear extension.

```lean
def FLPLANE4.PlaneOn : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs →
                (B → ℝ) →
                  (B → B →₀ ℝ) →
                    {B' W' : Type} →
                      [Fintype B'] →
                        [DecidableEq B'] →
                          {M' : CoxeterMatrix B'} →
                            [inst : Group W'] →
                              [Finite W'] →
                                (cs' : CoxeterSystem M' W') →
                                  F16.Bicolouring cs' →
                                    B' → B' → ((B' →₀ ℝ) →ₗ[ℝ] B →₀ ℝ) → ((B' → ℂ) →L[ℂ] B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ρ : B → ℝ) (ω : B → B →₀ ℝ) {B' W' : Type} [Fintype B'] [DecidableEq B']
    {M' : CoxeterMatrix B'} [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs') (w b : B')
    (L : (B' →₀ ℝ) →ₗ[ℝ] B →₀ ℝ) (LC : (B' → ℂ) →L[ℂ] B → ℂ) ↦
  (∀ (u v : B' →₀ ℝ), ((F16.CoxeterMatrix.geometricForm M) (L u)) (L v) = ((F16.CoxeterMatrix.geometricForm M') u) v) ∧
    L.range = FLPLANE4.Pl cs χ ρ ω ∧
      (∀ (v : B' →₀ ℝ), LC (CLFOLDOPP.cv v) = CLFOLDOPP.cv (L v)) ∧
        (∀ (v : B' →₀ ℝ),
            ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) (L v) =
              L (((F16.CoxeterSystem.geometricRepresentation cs') (cs'.simple b)) v)) ∧
          (∀ (v : B' →₀ ℝ),
              ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (L v) =
                L (((F16.CoxeterSystem.geometricRepresentation cs') (cs'.simple w)) v)) ∧
            (∀ (v : B' →₀ ℝ),
                (∀ (j : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) (L v)) ↔
                  ∀ (j : B'), 0 < ((F16.CoxeterMatrix.geometricForm M') (F16.simpleRoot j)) v) ∧
              (∀ (z : B' → ℂ),
                  (∀ u ∈ F16.roots cs, (CLFOLDOPP.pr M u) (LC z) ≠ 0) ↔
                    ∀ u ∈ F16.roots cs', (CLFOLDOPP.pr M' u) z ≠ 0) ∧
                (∀ (γ : ↑unitInterval → B' → ℂ),
                    Continuous γ →
                      (∀ (s : ↑unitInterval), ∀ u ∈ F16.roots cs, (CLFOLDOPP.pr M u) (LC (γ s)) ≠ 0) →
                        ∀ (F : ↑unitInterval → (B → ℂ) → ℂ),
                          FLPLANE4.Cont cs χ (fun (s : ↑unitInterval) ↦ LC (γ s)) F →
                            FLPLANE4.Cont cs' χ' γ fun (s : ↑unitInterval) (z : B' → ℂ) ↦ F s (LC z)) ∧
                  (∀ (z : B' → ℂ), LC z ∈ OBEDGE.tube M ↔ z ∈ OBEDGE.tube M') ∧
                    ∀ (p : B → (B → ℂ) → ℂ),
                      FLFACE.IsSB cs χ ω p →
                        ∀ (ω' : B' → B' →₀ ℝ) (f : B' → (B' → ℂ) → ℂ),
                          F74.IsFundamentalWeights M' ω' →
                            FLFACE.IsSB cs' χ' ω' f →
                              ∃ (ρt : B → ℝ),
                                (∀ (j : B), 0 < ρt j) ∧
                                  ∀ z ∈ OBEDGE.tube M',
                                    (∀ (i : B), χ.colour i = true → p i (LC z) = ↑(ρt i) * f b z) ∧
                                      ∀ (k : B), χ.colour k = false → p k (LC z) = ↑(ρt k) * f w z
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLPLANE4.Cont`](VERIFY-DEFINITIONS-2.md#def-flplane4-cont), [`FLPLANE4.Pl`](VERIFY-DEFINITIONS-2.md#def-flplane4-pl), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLFACE.IsSB`](VERIFY-DEFINITIONS-2.md#def-flface-issb), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-flplane4-planeall"></a>
**`FLPLANE4.PlaneAll`** (line 3199). Lemma VI.25.

```lean
def FLPLANE4.PlaneAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  3 ≤ χ.order ∧
    (∃ (ρ : B → ℝ), FLPLANE4.IsEv cs χ ρ) ∧
      ∀ (ρ : B → ℝ),
        FLPLANE4.IsEv cs χ ρ →
          ∀ (ω : B → B →₀ ℝ),
            F74.IsFundamentalWeights M ω →
              FLPLANE4.om cs χ ρ ω true ≠ 0 ∧
                FLPLANE4.om cs χ ρ ω false ≠ 0 ∧
                  LinearIndependent ℝ ![FLPLANE4.om cs χ ρ ω true, FLPLANE4.om cs χ ρ ω false] ∧
                    (∀ (c : Bool),
                        ∀ v ∈ FLPLANE4.Pl cs χ ρ ω,
                          ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod c)) v ∈ FLPLANE4.Pl cs χ ρ ω) ∧
                      (∀ v ∈ FLPLANE4.Pl cs χ ρ ω,
                          (∀ (j : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) v) ↔
                            ∃ (s : ℝ) (t : ℝ),
                              0 < s ∧ 0 < t ∧ v = s • FLPLANE4.om cs χ ρ ω true + t • FLPLANE4.om cs χ ρ ω false) ∧
                        (∃ (M' : CoxeterMatrix Bool),
                            M'.M false true = χ.order ∧
                              Finite M'.Group ∧
                                ∃ (χ' : F16.Bicolouring M'.toCoxeterSystem),
                                  χ'.colour false = false ∧ χ'.colour true = true) ∧
                          ∀ (B' W' : Type) [inst_4 : Fintype B'] [inst_5 : DecidableEq B'] (M' : CoxeterMatrix B')
                            [inst_6 : Group W'] [inst_7 : Finite W'] (cs' : CoxeterSystem M' W')
                            (χ' : F16.Bicolouring cs') (w b : B'),
                            χ'.colour w = false →
                              χ'.colour b = true →
                                (∀ (i : B'), i = w ∨ i = b) →
                                  M'.M w b = χ.order →
                                    ∃ (L : (B' →₀ ℝ) →ₗ[ℝ] B →₀ ℝ) (LC : (B' → ℂ) →L[ℂ] B → ℂ),
                                      FLPLANE4.PlaneOn cs χ ρ ω cs' χ' w b L LC ∧
                                        ∀ (ω' : B' → B' →₀ ℝ),
                                          F74.IsFundamentalWeights M' ω' →
                                            ∃ (t : ℝ),
                                              0 < t ∧
                                                FLPLANE4.om cs χ ρ ω true = t • L (ω' b) ∧
                                                  FLPLANE4.om cs χ ρ ω false = t • L (ω' w)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLPLANE4.Pl`](VERIFY-DEFINITIONS-2.md#def-flplane4-pl), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLPLANE4.IsEv`](VERIFY-DEFINITIONS-2.md#def-flplane4-isev), [`FLPLANE4.PlaneOn`](VERIFY-DEFINITIONS-2.md#def-flplane4-planeon), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FLPLANE4.om`](VERIFY-DEFINITIONS-2.md#def-flplane4-om), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-flbase4-rh"></a>
**`FLBASE4.RH`** (line 3512). the product of the right half planes.

```lean
def FLBASE4.RH : (B : Type) → Set (B → ℂ) :=
fun (B : Type) ↦ {w : B → ℂ | ∀ (j : B), 0 < (w j).re}
```

<a id="def-flbase4-st"></a>
**`FLBASE4.st`** (line 3515). `w = p^O(e^{-iε} x)`.

```lean
def FLBASE4.st : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → (B → ℝ) → ℝ → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ)
    (x : B → ℝ) (ε : ℝ) (j : B) ↦
  FLEND4.pO χ p j (Complex.exp (-(Complex.I * ↑ε)) • OBEDGE.re2c x)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLEND4.pO`](VERIFY-DEFINITIONS-2.md#def-flend4-po).

<a id="def-flbase4-start"></a>
**`FLBASE4.Start`** (line 3518). `G(w) = [e^{-iε} x, p^O]` at `w = p^O(e^{-iε} x)`, for all `x ∈ V_+` and `0 < ε < π/L`.

```lean
def FLBASE4.Start : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → (B → ℂ) → ℂ) → ((B → ℂ) → FLISO1.UA cs χ B) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) (G : (B → ℂ) → FLISO1.UA cs χ B) ↦
  ∀ x ∈ OBEDGE.oCh M,
    ∀ (ε : ℝ),
      0 < ε →
        ε < Real.pi / (↑χ.order + 2) →
          FLBASE4.st χ p x ε ∈ FLBASE4.RH B ∧
            ∃ (e : ↑(CLCHART.Reg cs)),
              CLFOLDOPP.vc cs ↑e = Complex.exp (-(Complex.I * ↑ε)) • OBEDGE.re2c x ∧
                ∃ (m : FLISO1.UT cs χ B),
                  FLFACE4.IsPt cs χ (FLEND4.pO χ p) e m ∧ G (FLBASE4.st χ p x ε) = FLISO1.cl cs χ m
```

Uses: [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLBASE4.RH`](VERIFY-DEFINITIONS-2.md#def-flbase4-rh), [`OBEDGE.oCh`](VERIFY-DEFINITIONS.md#def-obedge-och), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLFACE4.IsPt`](VERIFY-DEFINITIONS-2.md#def-flface4-ispt), [`FLBASE4.st`](VERIFY-DEFINITIONS-2.md#def-flbase4-st), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`OBEDGE.re2c`](VERIFY-DEFINITIONS.md#def-obedge-re2c), [`FLEND4.pO`](VERIFY-DEFINITIONS-2.md#def-flend4-po), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-flbase4-baseall"></a>
**`FLBASE4.BaseAll`** (line 3523). Theorem VI.28, without the word "real".

```lean
def FLBASE4.BaseAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ) ↦
  ∃ (G : (B → ℂ) → FLISO1.UA cs χ B),
    (FLISO1.IsFlatM cs χ (FLBASE4.RH B) G ∧ FLBASE4.Start cs χ p G) ∧
      ∀ (G' : (B → ℂ) → FLISO1.UA cs χ B),
        FLISO1.IsFlatM cs χ (FLBASE4.RH B) G' → FLBASE4.Start cs χ p G' → Set.EqOn G' G (FLBASE4.RH B)
```

Uses: [`FLBASE4.Start`](VERIFY-DEFINITIONS-2.md#def-flbase4-start), [`FLISO1.IsFlatM`](VERIFY-DEFINITIONS-2.md#def-fliso1-isflatm), [`FLBASE4.RH`](VERIFY-DEFINITIONS-2.md#def-flbase4-rh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua).

## File `Library/Steps/Fliso5.lean`

<a id="def-fliso5-eb"></a>
**`FLISO5.Eb`** (line 432). the ball of the Euclidean norm.

```lean
def FLISO5.Eb : {B : Type} → [Fintype B] → (B → ℝ) → ℝ → Set (B → ℝ) :=
fun {B : Type} [Fintype B] (r₀ : B → ℝ) (δ : ℝ) ↦ {r : B → ℝ | √(∑ i : B, (r i - r₀ i) ^ 2) < δ}
```

<a id="def-fliso5-s-walls"></a>
**`FLISO5.S_walls`** (line 533). The walls between two tubes (Theorem VI.35 and the text after it).

```lean
def FLISO5.S_walls : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (ℤ → (B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) ↦
  ∀ (C C' : B → B →₀ ℝ) (x : B),
    CLJUMP.IsFlipAt χ C C' x →
      ∀ (F F' : (B → ℂ) → FLISO2.FP cs),
        FLISO2.IsFlat cs χ F (FLISO2.RP B) →
          FLISO2.TubeLaw χ 𝓑 C F →
            FLISO2.IsFlat cs χ F' (FLISO2.RP B) →
              FLISO2.TubeLaw χ 𝓑 C' F' →
                (∃ (N : Set (B → ℂ)) (𝓕 : (B → ℂ) → FLISO2.FP cs),
                    IsOpen N ∧
                      {w : B → ℂ | (w x).re = 0 ∧ 0 < (w x).im ∧ ∀ (e : B), e ≠ x → 0 < (w e).re} ⊆ N ∧
                        FLISO2.IsFlat cs χ 𝓕 N ∧
                          (∀ w ∈ N, 0 < (w x).re → w ∈ FLISO2.RP B ∧ 𝓕 w = F w) ∧
                            ∀ w ∈ N,
                              (w x).re < 0 →
                                CLCROSS.rm (CLHALF.Gm cs χ C' C) w ∈ FLISO2.RP B ∧
                                  𝓕 w =
                                    FLISO2.act (CLCROSS.rm (CLHALF.Gm cs χ C' C)⁻¹)
                                      (F' (CLCROSS.rm (CLHALF.Gm cs χ C' C) w))) ∧
                  ((∃ (p : ℤ) (q : ℤ) (m : B → ℝ) (m' : B → ℝ),
                        VIII10B.IsLifts χ C C' x p q ∧ VIII10B.IsExch χ C C' x p q m m') ∧
                      ∀ (p q : ℤ) (m m' : B → ℝ),
                        VIII10B.IsLifts χ C C' x p q →
                          VIII10B.IsExch χ C C' x p q m m' →
                            ∀ (w : B → ℂ),
                              (CLCROSS.rm (CLHALF.Gm cs χ C' C) w x = -w x ∧
                                  ∀ (e : B), e ≠ x → CLCROSS.rm (CLHALF.Gm cs χ C' C) w e = w e + ↑(m' e) * w x) ∧
                                CLCROSS.rm (CLHALF.Gm cs χ C C')⁻¹ w x = -w x ∧
                                  ∀ (e : B), e ≠ x → CLCROSS.rm (CLHALF.Gm cs χ C C')⁻¹ w e = w e + ↑(m e) * w x) ∧
                    (CLHALF.Gm cs χ C' C * (CLHALF.Gm cs χ C' C)⁻¹ = 1 ∧
                        CLHALF.Gm cs χ C C' * (CLHALF.Gm cs χ C C')⁻¹ = 1) ∧
                      ∃ (N : Set (B → ℂ)) (𝓕 : (B → ℂ) → FLISO2.FP cs),
                        IsOpen N ∧
                          {w : B → ℂ | (w x).re = 0 ∧ (w x).im < 0 ∧ ∀ (e : B), e ≠ x → 0 < (w e).re} ⊆ N ∧
                            FLISO2.IsFlat cs χ 𝓕 N ∧
                              (∀ w ∈ N, 0 < (w x).re → w ∈ FLISO2.RP B ∧ 𝓕 w = F w) ∧
                                ∀ w ∈ N,
                                  (w x).re < 0 →
                                    CLCROSS.rm (CLHALF.Gm cs χ C C')⁻¹ w ∈ FLISO2.RP B ∧
                                      𝓕 w =
                                        FLISO2.act (CLCROSS.rm (CLHALF.Gm cs χ C C'))
                                          (F' (CLCROSS.rm (CLHALF.Gm cs χ C C')⁻¹ w))
```

Uses: [`FLISO2.act`](VERIFY-DEFINITIONS-2.md#def-fliso2-act), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`VIII10B.IsExch`](VERIFY-DEFINITIONS-3.md#def-viii10b-isexch), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10B.IsLifts`](VERIFY-DEFINITIONS-3.md#def-viii10b-islifts), [`CLCROSS.rm`](VERIFY-DEFINITIONS-2.md#def-clcross-rm), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`FLISO2.TubeLaw`](VERIFY-DEFINITIONS-2.md#def-fliso2-tubelaw), [`CLHALF.Gm`](VERIFY-DEFINITIONS.md#def-clhalf-gm), [`FLISO2.RP`](VERIFY-DEFINITIONS-2.md#def-fliso2-rp), [`FLISO2.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fliso2-isflat).

<a id="def-fliso5-isg"></a>
**`FLISO5.IsG`** (line 548). `F C = 𝒢_C` for all clusters `C`: the maps of Theorem VI.34.

```lean
def FLISO5.IsG : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (ℤ → (B → ℂ) → FLISO2.FP cs) → ((B → B →₀ ℝ) → (B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) (F : (B → B →₀ ℝ) → (B → ℂ) → FLISO2.FP cs) ↦
  ∀ (C : B → B →₀ ℝ), FANCHAR.Lists χ C → FLISO2.IsFlat cs χ (F C) (FLISO2.RP B) ∧ FLISO2.TubeLaw χ 𝓑 C (F C)
```

Uses: [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`FLISO2.TubeLaw`](VERIFY-DEFINITIONS-2.md#def-fliso2-tubelaw), [`FLISO2.RP`](VERIFY-DEFINITIONS-2.md#def-fliso2-rp), [`FLISO2.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fliso2-isflat).

<a id="def-fliso5-s-family"></a>
**`FLISO5.S_family`** (line 552). The printed maps `𝒢_C` in Proposition VI.39 and Theorem VI.43.

```lean
def FLISO5.S_family : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → B →₀ ℝ) → (B → (B → ℂ) → ℂ) → (ℤ → (B → ℂ) → FLISO2.FP cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FLISO2.FP cs) ↦
  (∃ (F : (B → B →₀ ℝ) → (B → ℂ) → FLISO2.FP cs), FLISO5.IsG cs χ 𝓑 F) ∧
    ∀ (F : (B → B →₀ ℝ) → (B → ℂ) → FLISO2.FP cs),
      FLISO5.IsG cs χ 𝓑 F →
        (∀ (p : B → (B → ℂ) → ℂ) (s : B → ℝ),
            CLORTH.IsEdgeBasis cs χ ω p →
              (∀ (j : B), 0 < s j) →
                (∀ (j : B) (z : B → ℂ), P j z = ↑(s j) * p j z) →
                  (FLISO3.Tubes cs χ (FLISO3.MR cs χ p) fun (C : B → B →₀ ℝ) (w : B → ℂ) ↦ (F C w).place) ∧
                    FLISO3.Start cs χ p s fun (w : B → ℂ) ↦ (F CLCHART.O w).place) ∧
          (∃! G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs,
              FLISO3.FlatZ cs χ (FLISO2.RM cs χ P) Set.univ G ∧
                FLISO3.Vals χ (fun (C : B → B →₀ ℝ) (w : B → ℂ) ↦ (F C w).place) G) ∧
            ∀ (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
              FLISO3.FlatZ cs χ (FLISO2.RM cs χ P) Set.univ G →
                FLISO3.Vals χ (fun (C : B → B →₀ ℝ) (w : B → ℂ) ↦ (F C w).place) G → IsHomeomorph G
```

Uses: [`FLISO3.FlatZ`](VERIFY-DEFINITIONS.md#def-fliso3-flatz), [`CLORTH.IsEdgeBasis`](VERIFY-DEFINITIONS.md#def-clorth-isedgebasis), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO3.Tubes`](VERIFY-DEFINITIONS.md#def-fliso3-tubes), [`FLISO5.IsG`](VERIFY-DEFINITIONS-2.md#def-fliso5-isg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`FLISO3.Start`](VERIFY-DEFINITIONS.md#def-fliso3-start), [`FLISO3.MR`](VERIFY-DEFINITIONS.md#def-fliso3-mr), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO3.Vals`](VERIFY-DEFINITIONS.md#def-fliso3-vals), [`FLISO2.FP.place`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp-place), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO2.RM`](VERIFY-DEFINITIONS-2.md#def-fliso2-rm), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.O`](VERIFY-DEFINITIONS.md#def-clchart-o), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso5-s-disc"></a>
**`FLISO5.S_disc`** (line 560). Discs with the boundary in a chain (Proposition VI.33).

```lean
def FLISO5.S_disc : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (P₀ : Set (B → ℝ)) (r₀ : B → ℝ) (m : ℕ) (Y : ℕ → Set (B → ℝ)) (𝓕 : ℕ → (B → ℂ) → FLISO2.FP cs),
    IsOpen P₀ →
      r₀ ∈ P₀ →
        (∀ i ≤ m,
            IsOpen (Y i) ∧
              Convex ℝ (Y i) ∧
                (∀ (a : ℝ), 0 < a → ∀ y ∈ Y i, a • y ∈ Y i) ∧ FLISO2.IsFlat cs χ (𝓕 i) (FLISO2.Tp P₀ (Y i))) →
          (∀ i < m, (Y i ∩ Y (i + 1)).Nonempty ∧ Set.EqOn (𝓕 i) (𝓕 (i + 1)) (FLISO2.Tp P₀ (Y i ∩ Y (i + 1)))) →
            (∀ (Λ : (B → ℝ) →ₗ[ℝ] ℝ), (∀ i ≤ m, ∀ y ∈ Y i, 0 ≤ Λ y) → Λ = 0) →
              ∃ δ > 0,
                ∃ δ' > 0,
                  ∃ (F : (B → ℂ) → FLISO2.FP cs),
                    FLISO2.IsFlat cs χ F (FLISO2.Tp (FLISO5.Eb r₀ δ) (FLISO5.Eb 0 δ')) ∧
                      ∀ i ≤ m, Set.EqOn F (𝓕 i) (FLISO2.Tp (FLISO5.Eb r₀ δ) (FLISO5.Eb 0 δ') ∩ FLISO2.Tp P₀ (Y i))
```

Uses: [`FLISO2.Tp`](VERIFY-DEFINITIONS-2.md#def-fliso2-tp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO2.FP`](VERIFY-DEFINITIONS-2.md#def-fliso2-fp), [`FLISO5.Eb`](VERIFY-DEFINITIONS-2.md#def-fliso5-eb), [`FLISO2.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fliso2-isflat).

## File `Library/Steps/Fliso6.lean`

<a id="def-fliso6-zz"></a>
**`FLISO6.zz`** (line 22). `z_C(φ, ψ) = q̄_C(ψ) + i q_C(φ)` on `T × T`; `K` are the numbers `K_ab` of the cluster `C` with the list `c`.

```lean
def FLISO6.zz : {B W : Type} →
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
  ↑(FLISO3.qbar K (↑z.2) i) + ↑(CLHALF.q χ c (↑z.1) i) * Complex.I
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.qbar`](VERIFY-DEFINITIONS.md#def-fliso3-qbar).

<a id="def-fliso6-s-cover"></a>
**`FLISO6.S_cover`** (line 26). Theorem VI.42.

```lean
def FLISO6.S_cover : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  2 ≤ Fintype.card B →
    ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
      CLMAXI.IsRealForm cs χ R →
        ∀ (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
          FLISO3.FlatZ cs χ R Set.univ G → IsCoveringMap G ∧ Function.Surjective G
```

Uses: [`FLISO3.FlatZ`](VERIFY-DEFINITIONS.md#def-fliso3-flatz), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLMAXI.IsRealForm`](VERIFY-DEFINITIONS.md#def-clmaxi-isrealform), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso6-s-atlas"></a>
**`FLISO6.S_atlas`** (line 30). Lemma 10.4, with the matrices `B^C`, for each exchange graph `A` that belongs to `W`.

```lean
def FLISO6.S_atlas : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀),
    (∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j) →
      ∃ (T : ↑(VIII10A.TT χ) ≃ₜ A.X),
        (∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s₀ (o₀ i) = CLHALF.q χ CLCHART.O (↑φ) i) ∧
          (∀ (φ ψ : ↑(VIII10A.TT χ)),
              (T φ, T ψ) ∈ A.S ↔
                ∃ (c : B → B →₀ ℝ),
                  FANCHAR.Lists χ c ∧
                    ∀ (i : B), 0 < CLHALF.q χ c (↑ψ) i ∨ CLHALF.q χ c (↑ψ) i = 0 ∧ 0 < CLHALF.q χ c (↑φ) i) ∧
            (∀ (s : A.V),
                ∃ (c : B → B →₀ ℝ) (o : B ≃ A.I s),
                  FANCHAR.Lists χ c ∧
                    (∀ (X : Matrix B B ℝ), VIII10B.IsExMat χ c X → ∀ (i j : B), A.v s (o i) (o j) = X i j) ∧
                      ∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s (o i) = CLHALF.q χ c (↑φ) i) ∧
              (∀ (c : B → B →₀ ℝ),
                  FANCHAR.Lists χ c →
                    ∃ (s : A.V) (o : B ≃ A.I s),
                      (∀ (X : Matrix B B ℝ), VIII10B.IsExMat χ c X → ∀ (i j : B), A.v s (o i) (o j) = X i j) ∧
                        ∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s (o i) = CLHALF.q χ c (↑φ) i) ∧
                ∀ (s : A.V) (c : B → B →₀ ℝ) (o : B ≃ A.I s),
                  FANCHAR.Lists χ c →
                    (∀ (φ : ↑(VIII10A.TT χ)) (i : B), ↑(T φ) s (o i) = CLHALF.q χ c (↑φ) i) →
                      ∀ (X : Matrix B B ℝ), VIII10B.IsExMat χ c X → ∀ (i j : B), A.v s (o i) (o j) = X i j
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.O`](VERIFY-DEFINITIONS.md#def-clchart-o), [`VIII10B.IsExMat`](VERIFY-DEFINITIONS-3.md#def-viii10b-isexmat).

<a id="def-fliso6-s-zc"></a>
**`FLISO6.S_zC`** (line 39). the text of Section VI.17 on `z_C`, on the whole space `T × T`.

```lean
def FLISO6.S_zC : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (K : B → VIII10A.Lbl cs → ℝ),
    FLISO3.IsK χ c K →
      (∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) (i : B),
          FLISO6.zz χ c K z i = Complex.I * (starRingEnd ℂ) (FLISO3.wC χ c K z i)) ∧
        IsHomeomorph (FLISO6.zz χ c K) ∧
          (∀ (β : Finset B) (s : ↑(CLHALF.CS χ)), FLISO3.zS χ (⟨c, hc⟩, β) s = FLISO6.zz χ c K ↑s) ∧
            (∀ (β : Finset B) (c' : B → B →₀ ℝ) (hc' : FANCHAR.Lists χ c') (β' : Finset B)
                (K' : B → VIII10A.Lbl cs → ℝ),
                FLISO3.IsK χ c' K' →
                  ∀ z ∈ FLISO3.UA χ hc β ∩ FLISO3.UA χ hc' β',
                    ∃ (N : Matrix B B ℝ),
                      IsUnit N ∧
                        ∀ᶠ (z' : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) in nhds z,
                          FLISO3.wC χ c' K' z' = (N.map Complex.ofReal).mulVec (FLISO3.wC χ c K z') ∧
                            FLISO6.zz χ c' K' z' = (N.map Complex.ofReal).mulVec (FLISO6.zz χ c K z')) ∧
              FLISO6.zz χ c K '' FLISO3.UA χ hc Finset.univ = {w : B → ℂ | ∀ (i : B), 0 < (w i).re} ∧
                (∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
                    z ∈ FLISO3.UA χ hc Finset.univ ↔ ∀ (b : VIII10A.Lbl cs), ↑z.2 b ≠ 0 ↔ ∃ (i : B), c i = ↑b) ∧
                  ∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
                    z ∈ FLISO3.UA χ hc ∅ ↔ ∀ (b : VIII10A.Lbl cs), ↑z.1 b ≠ 0 ↔ ∃ (i : B), c i = ↑b
```

Uses: [`FLISO6.zz`](VERIFY-DEFINITIONS-2.md#def-fliso6-zz), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua).

<a id="def-fliso6-s-flatmap"></a>
**`FLISO6.S_flatmap`** (line 51). the text of Section VI.17 on flat maps, and the last sentence of Section VI.21.

```lean
def FLISO6.S_flatmap : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.IsIrreducible M → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) ↦
  ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
    CLMAXI.IsRealForm cs χ R →
      (∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
          CLMAXI.IsFrame cs χ f e →
            (∀ (i : B), (fun (z : B → ℂ) ↦ f z i) ∈ R e) →
              ∀ (N : Matrix B B ℝ),
                IsUnit N →
                  CLMAXI.IsFrame cs χ (fun (z : B → ℂ) ↦ (N.map Complex.ofReal).mulVec (f z)) e ∧
                    ∀ (i : B), (fun (z : B → ℂ) ↦ (N.map Complex.ofReal).mulVec (f z) i) ∈ R e) ∧
        (∀ (P : Set ↑(CLHALF.CS χ)) (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
            IsOpen P →
              ContinuousOn G P →
                (∀ s ∈ P,
                    ∃ (α : CLHALF.Idx χ),
                      ↑s ∈ CLHALF.Ut χ α ∧
                        ∃ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
                          FLISO3.Fr cs χ (FLISO3.zS χ α) G s e f ∧ ∀ (i : B), (fun (z : B → ℂ) ↦ f z i) ∈ R e) →
                  FLISO3.FlatZ cs χ R P G) ∧
          ∀ (P : Set ↑(CLHALF.CS χ)) (G : ↑(CLHALF.CS χ) → CLFOLDOPP.Orb cs),
            FLISO3.FlatZ cs χ R P G →
              (∀ s ∈ P,
                  ∀ (α : CLHALF.Idx χ),
                    ↑s ∈ CLHALF.Ut χ α →
                      ∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → B → ℂ),
                        FLISO3.Fr cs χ (FLISO3.zS χ α) G s e f →
                          ∃ (X : ↑(CLHALF.CS χ) → ↑(CLCHART.Reg cs)),
                            ContinuousAt X s ∧
                              X s = e ∧
                                ∀ᶠ (s' : ↑(CLHALF.CS χ)) in nhds s,
                                  G s' = CLFOLDOPP.oc cs (X s') ∧ f (CLFOLDOPP.vc cs ↑(X s')) = FLISO3.zS χ α s') ∧
                IsLocalHomeomorphOn G P ∧
                  ∃ (κ : CLFOLDOPP.Orb cs ≃ₜ CLFOLDOPP.Orb cs),
                    (∀ (e : ↑(CLCHART.Reg cs)),
                        ∃ (e' : ↑(CLCHART.Reg cs)),
                          (∀ (i : B), CLFOLDOPP.vc cs (↑e') i = (starRingEnd ℂ) (CLFOLDOPP.vc cs (↑e) i)) ∧
                            κ (CLFOLDOPP.oc cs e) = CLFOLDOPP.oc cs e') ∧
                      ContMDiffOn (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ)) ⊤
                        (fun (s : ↑(CLHALF.CS χ)) ↦ κ (G s)) P
```

Uses: [`FLISO3.Fr`](VERIFY-DEFINITIONS.md#def-fliso3-fr), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FLISO3.FlatZ`](VERIFY-DEFINITIONS.md#def-fliso3-flatz), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLMAXI.IsFrame`](VERIFY-DEFINITIONS.md#def-clmaxi-isframe), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLMFD.sCharted`](VERIFY-DEFINITIONS.md#def-clmfd-scharted), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLMAXI.IsRealForm`](VERIFY-DEFINITIONS.md#def-clmaxi-isrealform), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso6-s-w"></a>
**`FLISO6.S_W`** (line 64). Lemma VI.36.

```lean
def FLISO6.S_W : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (c d : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c),
    FANCHAR.Lists χ d →
      ∀ (β : Finset B),
        (∀ i ∈ β, ∃ (j : B), d j = c i) →
          ∀ (φ : ↑(VIII10A.TT χ)),
            (∀ i ∉ β, 0 ≤ CLHALF.q χ c (↑φ) i) →
              ∀ (G : B → VIII10A.Lbl cs → ℝ),
                VIII10A.IsG χ d G →
                  ∀ (j : B), CLHALF.q χ d (↑φ) j = ∑ i : B, G j (CLHALF.lab hc i) * CLHALF.q χ c (↑φ) i
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso6-s-places"></a>
**`FLISO6.S_places`** (line 69). the text at formula (10.9): the places of the other colouring.

```lean
def FLISO6.S_places : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∀ (b : VIII10A.Lbl cs) (m : ℤ),
      FANCHAR.time (QGFan.op χ) (↑b) (-m - 1) = -1 - FANCHAR.time χ (↑b) m ∧
        ((F16.CoxeterSystem.geometricRepresentation cs) ((QGFan.op χ).prod false))
            (FANCHAR.lft (QGFan.op χ) (-m - 1) ↑b) =
          -((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ m ↑b)) ∧
    (∀ (F F' : ℤ → W),
        F 0 = 1 →
          (∀ (t : ℤ), F (t + 1) = F t * χ.prod (decide (Odd t))) →
            F' 0 = 1 →
              (∀ (t : ℤ), F' (t + 1) = F' t * (QGFan.op χ).prod (decide (Odd t))) →
                ∀ (t : ℤ) (i : B),
                  χ.colour i = decide (Odd t) →
                    (QGFan.op χ).colour i = decide (Odd (-1 - t)) ∧
                      ((F16.CoxeterSystem.geometricRepresentation cs) (F' (-1 - t))) (F16.simpleRoot i) =
                          -((F16.CoxeterSystem.geometricRepresentation cs) (F t)) (F16.simpleRoot i) ∧
                        ∀ (b : VIII10A.Lbl cs) (m : ℤ),
                          FANCHAR.time χ (↑b) m = t →
                            ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ m ↑b) =
                                ((F16.CoxeterSystem.geometricRepresentation cs) (F t)) (F16.simpleRoot i) →
                              FANCHAR.time (QGFan.op χ) (↑b) (-m - 1) = -1 - t ∧
                                ((F16.CoxeterSystem.geometricRepresentation cs) ((QGFan.op χ).prod false))
                                    (FANCHAR.lft (QGFan.op χ) (-m - 1) ↑b) =
                                  ((F16.CoxeterSystem.geometricRepresentation cs) (F' (-1 - t))) (F16.simpleRoot i)) ∧
      (∀ (t s : ℤ), t - 1 ≤ s ∧ s ≤ t + ↑χ.order ↔ -1 - t - ↑(QGFan.op χ).order ≤ -1 - s ∧ -1 - s ≤ -1 - t + 1) ∧
        (∀ (c : B → B →₀ ℝ), FANCHAR.Lists (QGFan.op χ) c ↔ FANCHAR.Lists χ c) ∧ VIII10A.TT (QGFan.op χ) = VIII10A.TT χ
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`QGFan.op`](VERIFY-DEFINITIONS.md#def-qgfan-op), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fliso6-s-inverse"></a>
**`FLISO6.S_inverse`** (line 82). Remark 10.12: the matrix `(K_ad)` is the inverse of `G^{DC}`, and `q̄_C(ψ)` for `supp ψ ⊆ D`.

```lean
def FLISO6.S_inverse : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (c d : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (hd : FANCHAR.Lists χ d) (K G : B → VIII10A.Lbl cs → ℝ),
    FLISO3.IsK χ c K →
      VIII10A.IsG χ d G →
        ((Matrix.of fun (j i : B) ↦ G j (CLHALF.lab hc i)) * Matrix.of fun (i j : B) ↦ K i (CLHALF.lab hd j)) = 1 ∧
          ((Matrix.of fun (i j : B) ↦ K i (CLHALF.lab hd j)) * Matrix.of fun (j i : B) ↦ G j (CLHALF.lab hc i)) = 1 ∧
            ∀ (ψ : ↑(VIII10A.TT χ)),
              (∀ (b : VIII10A.Lbl cs), ↑ψ b ≠ 0 → ∃ (j : B), d j = ↑b) →
                (∀ (i : B), FLISO3.qbar K (↑ψ) i = ∑ j : B, K i (CLHALF.lab hd j) * ↑ψ (CLHALF.lab hd j)) ∧
                  ∀ (j : B), ↑ψ (CLHALF.lab hd j) = ∑ i : B, G j (CLHALF.lab hc i) * FLISO3.qbar K (↑ψ) i
```

Uses: [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.qbar`](VERIFY-DEFINITIONS.md#def-fliso3-qbar), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso6-s-exmat"></a>
**`FLISO6.S_exmat`** (line 88). Lemma 10.1, formula (10.4):

```lean
def FLISO6.S_exmat : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (c : B → B →₀ ℝ),
    FANCHAR.Lists χ c → ∀ (X : Matrix B B ℝ), VIII10B.IsExMat χ c X ↔ ∀ (x e : B), X x e = FLISO3.exB χ c x e
```

Uses: [`FLISO3.exB`](VERIFY-DEFINITIONS.md#def-fliso3-exb), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10B.IsExMat`](VERIFY-DEFINITIONS-3.md#def-viii10b-isexmat).

<a id="def-fliso6-s-charts6"></a>
**`FLISO6.S_charts6`** (line 92). Section 10.5: the charts of `V_ℂ^reg / W`.

```lean
def FLISO6.S_charts6 : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ k ∈ atlas (B → ℂ) (CLFOLDOPP.Orb cs),
    ∀ u ∈ k.source,
      ∃ (e : ↑(CLCHART.Reg cs)),
        CLFOLDOPP.oc cs e = u ∧
          ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e,
            CLFOLDOPP.oc cs e' ∈ k.source ∧ ↑k (CLFOLDOPP.oc cs e') = CLFOLDOPP.vc cs ↑e'
```

Uses: [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

<a id="def-fliso6-s-germ"></a>
**`FLISO6.S_germ`** (line 96). Section VI.17: the continued germ.

```lean
def FLISO6.S_germ : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (m : ↑unitInterval → ↑(CLHALF.CS χ)),
    Continuous m →
      ∀ (α : CLHALF.Idx χ),
        ↑(m 0) ∈ CLHALF.Ut χ α →
          (∃ (z : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ), FLISO3.ContZ χ m z ∧ z 0 =ᶠ[nhds (m 0)] FLISO3.zS χ α) ∧
            ∀ (z z' : ↑unitInterval → ↑(CLHALF.CS χ) → B → ℂ),
              FLISO3.ContZ χ m z →
                FLISO3.ContZ χ m z' →
                  z 0 =ᶠ[nhds (m 0)] FLISO3.zS χ α →
                    z' 0 =ᶠ[nhds (m 0)] FLISO3.zS χ α → ∀ (r : ↑unitInterval), z r =ᶠ[nhds (m r)] z' r
```

Uses: [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FLISO3.zS`](VERIFY-DEFINITIONS.md#def-fliso3-zs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`FLISO3.ContZ`](VERIFY-DEFINITIONS.md#def-fliso3-contz).

<a id="def-fliso6-s-supp"></a>
**`FLISO6.S_supp`** (line 102). Remark 10.12: for a cluster `C` as in the definition of `S_W` and `A = supp ψ`: `A ⊆ C` and `(φ, ψ) ∈ U(C, A)`.

```lean
def FLISO6.S_supp : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c),
    (∀ (i : B), ↑(CLHALF.q χ c (↑z.1) i) + ↑(CLHALF.q χ c (↑z.2) i) * Complex.I ∈ CLCHART.Hhalf) →
      (∀ (b : VIII10A.Lbl cs), ↑z.2 b ≠ 0 → ∃ (i : B), c i = ↑b) ∧
        ∀ (β : Finset B), (∀ (i : B), i ∈ β ↔ ↑z.2 (CLHALF.lab hc i) ≠ 0) → z ∈ FLISO3.UA χ hc β
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLCHART.Hhalf`](VERIFY-DEFINITIONS.md#def-clchart-hhalf), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso6-s-domains"></a>
**`FLISO6.S_domains`** (line 107). Section 10.5: the set `U(σ, τ)` of Bridgeland and Ruddat for `σ = X_s`, `τ = X_{s,J}` is `U(s, J)`.

```lean
def FLISO6.S_domains : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) ↦
  ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀),
    (∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j) →
      ∀ (s : A.V) (J : Set (A.I s)), BRCHART.U A (BRCHART.sig A s) (FLISO3.XF A s J) = FLISO3.UJ A s J
```

Uses: [`BRCHART.U`](VERIFY-DEFINITIONS.md#def-brchart-u), [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`BRCHART.sig`](VERIFY-DEFINITIONS.md#def-brchart-sig), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO3.UJ`](VERIFY-DEFINITIONS.md#def-fliso3-uj), [`FLISO3.XF`](VERIFY-DEFINITIONS.md#def-fliso3-xf).

<a id="def-fliso6-s-example"></a>
**`FLISO6.S_example`** (line 112). Section 10.5: the example in type `A_2` with `I_0 = {i}`, `C = {0, 1}`, `ψ = 1` at the label `2`.

```lean
def FLISO6.S_example : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (i j : B),
    (∀ (k : B), k = i ∨ k = j) →
      M.M i j = 3 →
        χ.colour i = false →
          χ.colour j = true →
            ∃ (c : B → B →₀ ℝ) (b : VIII10A.Lbl cs),
              FANCHAR.Lists χ c ∧
                FANCHAR.time χ (c i) 0 = 0 ∧
                  FANCHAR.time χ (c j) 0 = 1 ∧
                    FANCHAR.time χ (↑b) 0 = 2 ∧
                      ∃ (ψ : ↑(VIII10A.TT χ)),
                        (∀ (b' : VIII10A.Lbl cs), ↑ψ b' = if b' = b then 1 else 0) ∧
                          CLHALF.q χ c (↑ψ) i = -1 ∧
                            CLHALF.q χ c (↑ψ) j = 1 ∧
                              ∀ (K : B → VIII10A.Lbl cs → ℝ),
                                FLISO3.IsK χ c K → FLISO3.qbar K (↑ψ) i = -1 ∧ FLISO3.qbar K (↑ψ) j = 0
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`FLISO3.qbar`](VERIFY-DEFINITIONS.md#def-fliso3-qbar).

<a id="def-fliso6-s-numbers"></a>
**`FLISO6.S_numbers`** (line 118). formula (1.1), formula (10.9): the numbers `G_ab` and `K_ab` exist and are unique.

```lean
def FLISO6.S_numbers : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (c : B → B →₀ ℝ),
    FANCHAR.Lists χ c →
      (∃! G : B → VIII10A.Lbl cs → ℝ, VIII10A.IsG χ c G) ∧ ∃! K : B → VIII10A.Lbl cs → ℝ, FLISO3.IsK χ c K
```

Uses: [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

## File `Library/Steps/Fliso7.lean`

<a id="def-fliso7-cljoine"></a>
**`FLISO7.ClJoinE`** (line 21). Proposition VI.22, the whole statement: a continuous family of maps to `Ũ_A` on the boundary of `K` that extends to `K` for one parameter `x₀` extends for all parameters, in exactly one way.

```lean
def FLISO7.ClJoinE : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (χ : F16.Bicolouring cs) (A : Type) [inst_4 : Fintype A] (X : Type) [inst_5 : TopologicalSpace X]
    [PreconnectedSpace X] (K : Set ℂ),
    IsCompact K →
      closure (interior K) = K →
        ∀ (Q : X × ℂ → A → ℂ),
          ContinuousOn Q (Set.univ ×ˢ K) →
            (∀ (x : X), DifferentiableOn ℂ (fun (l : ℂ) ↦ Q (x, l)) (interior K)) →
              ∀ (F : X × ℂ → FLISO1.UT cs χ A),
                ContinuousOn F (Set.univ ×ˢ frontier K) →
                  (∀ (x : X), ∀ l ∈ frontier K, FLISO1.UT.val cs χ (F (x, l)) = Q (x, l)) →
                    (∃ (x₀ : X) (E : ℂ → FLISO1.UT cs χ A),
                        ContinuousOn E K ∧
                          (∀ l ∈ K, FLISO1.UT.val cs χ (E l) = Q (x₀, l)) ∧ ∀ l ∈ frontier K, E l = F (x₀, l)) →
                      ∃ (G : X × ℂ → FLISO1.UT cs χ A),
                        (ContinuousOn G (Set.univ ×ˢ K) ∧
                            (∀ (x : X), ∀ l ∈ K, FLISO1.UT.val cs χ (G (x, l)) = Q (x, l)) ∧
                              ∀ (x : X), ∀ l ∈ frontier K, G (x, l) = F (x, l)) ∧
                          ∀ (G' : X × ℂ → FLISO1.UT cs χ A),
                            ContinuousOn G' (Set.univ ×ˢ K) →
                              (∀ (x : X), ∀ l ∈ K, FLISO1.UT.val cs χ (G' (x, l)) = Q (x, l)) →
                                (∀ (x : X), ∀ l ∈ frontier K, G' (x, l) = F (x, l)) → Set.EqOn G' G (Set.univ ×ˢ K)
```

Uses: [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-fliso7-clslice"></a>
**`FLISO7.ClSlice`** (line 30). Lemma VI.27, for the functions `p_j` of Proposition VI.8 with any positive factors `c_j`.

```lean
def FLISO7.ClSlice : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (c : B → ℝ),
        (∀ (j : B), 0 < c j) →
          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
            FLISO1.IsPB cs χ ω c p →
              ∃ (v : B → ℝ),
                (∀ (j : B), 0 < v j) ∧
                  ∃ (E : ℂ → FLISO1.UT cs χ B),
                    ContinuousOn E {l : ℂ | 0 ≤ l.re ∧ l ≠ 0} ∧
                      (∀ (l : ℂ),
                          0 ≤ l.re →
                            l ≠ 0 →
                              FLISO1.UT.val cs χ (E l) = fun (j : B) ↦
                                if χ.colour j = true then ↑(v j) else l * ↑(v j)) ∧
                        ∀ (s : ℝ),
                          0 < s →
                            ∃ (x : B →₀ ℝ),
                              (∀ (j : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) x) ∧
                                (∀ (j : B), p j (CLFOLDOPP.cv x) = if χ.colour j = true then ↑(v j) else ↑(s * v j)) ∧
                                  ∃ (e : ↑(CLCHART.Reg cs)) (h :
                                    FLISO1.IsFr cs χ
                                      (fun (z : B → ℂ) (j : B) ↦ (if χ.colour j = true then 1 else Complex.I) * p j z)
                                      e),
                                    CLFOLDOPP.vc cs ↑e = CLFOLDOPP.cv x ∧
                                      E (↑s * Complex.I) =
                                        FLISO1.mkU cs χ e
                                          (fun (z : B → ℂ) (j : B) ↦
                                            (if χ.colour j = true then 1 else Complex.I) * p j z)
                                          h
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

<a id="def-fliso7-cldim"></a>
**`FLISO7.ClDim`** (line 40). the text after Proposition VI.15: at each regular point there is a real frame, and each real frame is a basis of the real vector space `R e`; so the real dimension of `R e` is `n`.

```lean
def FLISO7.ClDim : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (c : B → ℝ),
        (∀ (j : B), 0 < c j) →
          ∀ (χ : F16.Bicolouring cs) (p : B → (B → ℂ) → ℂ),
            FLISO1.IsPB cs χ ω c p →
              ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                FLISO1.IsRC cs χ p R →
                  ∀ (A : Type) [inst_4 : Fintype A],
                    Fintype.card A = Fintype.card B →
                      ∀ (e : ↑(CLCHART.Reg cs)),
                        (∃ (f : (B → ℂ) → A → ℂ), FLISO1.IsFr cs χ f e ∧ ∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e) ∧
                          ∀ (f : (B → ℂ) → A → ℂ),
                            FLISO1.IsFr cs χ f e →
                              (∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e) →
                                ∀ (g : (B → ℂ) → ℂ),
                                  g ∈ R e ↔
                                    ∃! r : A → ℝ,
                                      g =ᶠ[nhds (CLFOLDOPP.vc cs ↑e)] fun (z : B → ℂ) ↦ ∑ a : A, ↑(r a) * f z a
```

Uses: [`FLISO1.IsRC`](VERIFY-DEFINITIONS-2.md#def-fliso1-isrc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr).

<a id="def-fliso7-clmat"></a>
**`FLISO7.ClMat`** (line 46). the text before Lemma VI.29: an invertible linear map `L : ℂ^A → ℂ^A'` acts on the framed points of both spaces, by `L · (x, f) = (x, L f)` on the pairs and by `L · [x, f] = [x, L f]` on the classes, and on the values as `L`; if its matrix is real, it maps real frames to real frames.

```lean
def FLISO7.ClMat : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  ∀ (χ : F16.Bicolouring cs) (A A' : Type) [inst_4 : Fintype A] [inst_5 : Fintype A'] (L : (A → ℂ) ≃ₗ[ℂ] A' → ℂ),
    ∃ (actT : FLISO1.UT cs χ A → FLISO1.UT cs χ A') (act : FLISO1.UA cs χ A → FLISO1.UA cs χ A'),
      Continuous actT ∧
        (∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
            ∃ (h' : FLISO1.IsFr cs χ (fun (z : B → ℂ) ↦ L (f z)) e),
              actT (FLISO1.mkU cs χ e f h) = FLISO1.mkU cs χ e (fun (z : B → ℂ) ↦ L (f z)) h') ∧
          (∀ (m : FLISO1.UT cs χ A), FLISO1.UT.val cs χ (actT m) = L (FLISO1.UT.val cs χ m)) ∧
            (∀ (g : W) (m : FLISO1.UT cs χ A), actT (g • m) = g • actT m) ∧
              (∀ (m : FLISO1.UT cs χ A), act (FLISO1.cl cs χ m) = FLISO1.cl cs χ (actT m)) ∧
                Continuous act ∧
                  (∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e),
                      ∃ (h' : FLISO1.IsFr cs χ (fun (z : B → ℂ) ↦ L (f z)) e),
                        act (FLISO1.cl cs χ (FLISO1.mkU cs χ e f h)) =
                          FLISO1.cl cs χ (FLISO1.mkU cs χ e (fun (z : B → ℂ) ↦ L (f z)) h')) ∧
                    (∀ (u : FLISO1.UA cs χ A), FLISO1.UA.val cs χ (act u) = L (FLISO1.UA.val cs χ u)) ∧
                      ((∃ (P : Matrix A' A ℝ), ∀ (v : A → ℂ) (a' : A'), L v a' = ∑ a : A, ↑(P a' a) * v a) →
                        ∀ (ω : B → B →₀ ℝ),
                          F74.IsFundamentalWeights M ω →
                            ∀ (c : B → ℝ),
                              (∀ (j : B), 0 < c j) →
                                ∀ (p : B → (B → ℂ) → ℂ),
                                  FLISO1.IsPB cs χ ω c p →
                                    ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
                                      FLISO1.IsRC cs χ p R →
                                        (∀ (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → A → ℂ) (h : FLISO1.IsFr cs χ f e)
                                            (h' : FLISO1.IsFr cs χ (fun (z : B → ℂ) ↦ L (f z)) e),
                                            (∀ (a : A), (fun (z : B → ℂ) ↦ f z a) ∈ R e) →
                                              FLISO1.ReP cs R (FLISO1.mkU cs χ e f h) ∧
                                                (∀ (a' : A'), (fun (z : B → ℂ) ↦ L (f z) a') ∈ R e) ∧
                                                  FLISO1.ReP cs R (FLISO1.mkU cs χ e (fun (z : B → ℂ) ↦ L (f z)) h')) ∧
                                          (∀ (m : FLISO1.UT cs χ A), FLISO1.ReP cs R m → FLISO1.ReP cs R (actT m)) ∧
                                            ∀ (u : FLISO1.UA cs χ A), FLISO1.ReU cs R u → FLISO1.ReU cs R (act u))
```

Uses: [`FLISO1.IsRC`](VERIFY-DEFINITIONS-2.md#def-fliso1-isrc), [`FLISO1.UA.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua-val), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLISO1.cl`](VERIFY-DEFINITIONS-2.md#def-fliso1-cl), [`FLISO1.mkU`](VERIFY-DEFINITIONS-2.md#def-fliso1-mku), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO1.instMulActionUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-instmulactionut), [`FLISO1.instTopologicalSpaceUT`](VERIFY-DEFINITIONS-2.md#def-fliso1-insttopologicalspaceut), [`FLISO1.ReU`](VERIFY-DEFINITIONS-2.md#def-fliso1-reu), [`FLISO1.IsPB`](VERIFY-DEFINITIONS-2.md#def-fliso1-ispb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO1.ReP`](VERIFY-DEFINITIONS-2.md#def-fliso1-rep), [`FLISO1.UA`](VERIFY-DEFINITIONS-2.md#def-fliso1-ua), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`FLISO1.IsFr`](VERIFY-DEFINITIONS-2.md#def-fliso1-isfr), [`FLISO1.UT`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut), [`FLISO1.UT.val`](VERIFY-DEFINITIONS-2.md#def-fliso1-ut-val).

## File `Library/Steps/Fliso8.lean`

<a id="def-flhalf8-oth"></a>
**`FLHALF8.Oth`** (line 21). the positive roots `b ≠ α_k`.

```lean
def FLHALF8.Oth : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → B → Set (B →₀ ℝ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (k : B) ↦
  {b : B →₀ ℝ | b ∈ F16.roots cs ∧ F16.IsNonneg b ∧ b ≠ F16.simpleRoot k}
```

Uses: [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-flhalf8-nk"></a>
**`FLHALF8.Nk`** (line 24). `N_k^+` for `s = 1` and `N_k^-` for `s = -1`.

```lean
def FLHALF8.Nk : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℝ → B → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (s : ℝ) (k : B) ↦
  {x : B → ℂ |
    (∀ b ∈ FLHALF8.Oth cs k, 0 < ((CLFOLDOPP.pr M b) x).re) ∧ 0 < s * ((CLFOLDOPP.pr M (F16.simpleRoot k)) x).im}
```

Uses: [`FLHALF8.Oth`](VERIFY-DEFINITIONS-2.md#def-flhalf8-oth), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-flhalf8-sn"></a>
**`FLHALF8.sN`** (line 27). `s_k N_0`, with `N_0 = V_+ + iV`.

```lean
def FLHALF8.sN : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → B → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (k : B) ↦
  ⇑(CLHREAL.wC cs (cs.simple k)) '' OBEDGE.tube M
```

Uses: [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-flhalf8-un"></a>
**`FLHALF8.Un`** (line 30). `N_0 ∪ N_k^± ∪ s_k N_0`.

```lean
def FLHALF8.Un : {B W : Type} →
  [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℝ → B → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (s : ℝ) (k : B) ↦
  OBEDGE.tube M ∪ FLHALF8.Nk cs s k ∪ FLHALF8.sN cs k
```

Uses: [`FLHALF8.Nk`](VERIFY-DEFINITIONS-2.md#def-flhalf8-nk), [`FLHALF8.sN`](VERIFY-DEFINITIONS-2.md#def-flhalf8-sn), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-flhalf8-iscont"></a>
**`FLHALF8.IsCont`** (line 33). `F` is the continuation of `f` from `N_0` through `N_k^±` to `s_k N_0`.

```lean
def FLHALF8.IsCont : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℝ → B → ((B → ℂ) → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (s : ℝ) (k : B)
    (f F : (B → ℂ) → ℂ) ↦
  DifferentiableOn ℂ F (FLHALF8.Un cs s k) ∧ Set.EqOn F f (OBEDGE.tube M)
```

Uses: [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube), [`FLHALF8.Un`](VERIFY-DEFINITIONS-2.md#def-flhalf8-un).

<a id="def-flhalf8-isht"></a>
**`FLHALF8.IsHT`** (line 36). `g` is the half turn `t_k f` (`s = 1`) or `t_k^- f` (`s = -1`).

```lean
def FLHALF8.IsHT : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℝ → B → ((B → ℂ) → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (s : ℝ) (k : B)
    (f g : (B → ℂ) → ℂ) ↦
  ∃ (F : (B → ℂ) → ℂ), FLHALF8.IsCont cs s k f F ∧ ∀ y ∈ OBEDGE.tube M, g y = F ((CLHREAL.wC cs (cs.simple k)) y)
```

Uses: [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`FLHALF8.IsCont`](VERIFY-DEFINITIONS-2.md#def-flhalf8-iscont), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube).

<a id="def-flhalf8-halfall"></a>
**`FLHALF8.HalfAll`** (line 39). the text on the half turns before Proposition VI.10.

```lean
def FLHALF8.HalfAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (k : B) (s : ℝ),
    s = 1 ∨ s = -1 →
      (∀ N ∈ {OBEDGE.tube M, FLHALF8.Nk cs s k, FLHALF8.sN cs k},
          IsOpen N ∧ Convex ℝ N ∧ ∀ x ∈ N, ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) x ≠ 0) ∧
        (∀ (x : B → ℂ), x ∈ OBEDGE.tube M ↔ ∀ b ∈ F16.roots cs, F16.IsNonneg b → 0 < ((CLFOLDOPP.pr M b) x).re) ∧
          Set.BijOn (⇑((F16.CoxeterSystem.geometricRepresentation cs) (cs.simple k))) (FLHALF8.Oth cs k)
              (FLHALF8.Oth cs k) ∧
            FLHALF8.sN cs k =
                {x : B → ℂ |
                  ((CLFOLDOPP.pr M (F16.simpleRoot k)) x).re < 0 ∧
                    ∀ b ∈ FLHALF8.Oth cs k, 0 < ((CLFOLDOPP.pr M b) x).re} ∧
              ⇑(CLHREAL.wC cs (cs.simple k)) '' FLHALF8.Nk cs s k = FLHALF8.Nk cs (-s) k ∧
                (∀ (ω : B → B →₀ ℝ),
                    F74.IsFundamentalWeights M ω →
                      ∀ (p : B →₀ ℝ),
                        p = ∑ i : B, (1 / 2) • ω i →
                          CLFOLDOPP.cv p + (↑s * Complex.I) • CLFOLDOPP.cv p ∈ OBEDGE.tube M ∩ FLHALF8.Nk cs s k ∧
                            (CLHREAL.wC cs (cs.simple k)) (CLFOLDOPP.cv p) + (↑s * Complex.I) • CLFOLDOPP.cv p ∈
                              FLHALF8.sN cs k ∩ FLHALF8.Nk cs s k) ∧
                  Convex ℝ (OBEDGE.tube M ∩ FLHALF8.Nk cs s k) ∧
                    (OBEDGE.tube M ∩ FLHALF8.Nk cs s k).Nonempty ∧
                      Convex ℝ (FLHALF8.Nk cs s k ∩ FLHALF8.sN cs k) ∧
                        (FLHALF8.Nk cs s k ∩ FLHALF8.sN cs k).Nonempty ∧
                          OBEDGE.tube M ∩ FLHALF8.sN cs k = ∅ ∧
                            (∀ (f F₁ F₂ : (B → ℂ) → ℂ),
                                DifferentiableOn ℂ f (OBEDGE.tube M) →
                                  DifferentiableOn ℂ F₁ (FLHALF8.Nk cs s k) →
                                    DifferentiableOn ℂ F₂ (FLHALF8.sN cs k) →
                                      Set.EqOn F₁ f (OBEDGE.tube M ∩ FLHALF8.Nk cs s k) →
                                        Set.EqOn F₂ F₁ (FLHALF8.Nk cs s k ∩ FLHALF8.sN cs k) →
                                          ∃ (F : (B → ℂ) → ℂ),
                                            FLHALF8.IsCont cs s k f F ∧
                                              Set.EqOn F F₁ (FLHALF8.Nk cs s k) ∧ Set.EqOn F F₂ (FLHALF8.sN cs k)) ∧
                              (∀ (f F F' : (B → ℂ) → ℂ),
                                  FLHALF8.IsCont cs s k f F →
                                    FLHALF8.IsCont cs s k f F' → Set.EqOn F F' (FLHALF8.Un cs s k)) ∧
                                (∀ (f g : (B → ℂ) → ℂ),
                                    FLHALF8.IsHT cs s k f g → DifferentiableOn ℂ g (OBEDGE.tube M)) ∧
                                  (∀ (f g g' : (B → ℂ) → ℂ),
                                      FLHALF8.IsHT cs s k f g →
                                        FLHALF8.IsHT cs s k f g' → Set.EqOn g g' (OBEDGE.tube M)) ∧
                                    (∀ (f : (B → ℂ) → ℂ),
                                        (∀ x ∈ OBEDGE.tube M, CLFOLDOPP.IsSol cs χ f x) →
                                          (∃ (g : (B → ℂ) → ℂ), FLHALF8.IsHT cs s k f g) ∧
                                            ∀ (g : (B → ℂ) → ℂ),
                                              FLHALF8.IsHT cs s k f g → ∀ x ∈ OBEDGE.tube M, CLFOLDOPP.IsSol cs χ g x) ∧
                                      ∀ (c : ℝ),
                                        0 < c →
                                          (∀ x ∈ OBEDGE.tube M,
                                              |(Complex.log (↑c * (CLFOLDOPP.pr M (F16.simpleRoot k)) x)).im| <
                                                Real.pi / 2) ∧
                                            FLHALF8.IsHT cs s k
                                              (fun (x : B → ℂ) ↦
                                                Complex.log (↑c * (CLFOLDOPP.pr M (F16.simpleRoot k)) x))
                                              fun (x : B → ℂ) ↦
                                              Complex.log (↑c * (CLFOLDOPP.pr M (F16.simpleRoot k)) x) +
                                                Complex.I * (↑s * ↑Real.pi)
```

Uses: [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FLHALF8.IsHT`](VERIFY-DEFINITIONS-2.md#def-flhalf8-isht), [`FLHALF8.Oth`](VERIFY-DEFINITIONS-2.md#def-flhalf8-oth), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`CLHREAL.wC`](VERIFY-DEFINITIONS.md#def-clhreal-wc), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLHALF8.Nk`](VERIFY-DEFINITIONS-2.md#def-flhalf8-nk), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg), [`CLFOLDOPP.IsSol`](VERIFY-DEFINITIONS.md#def-clfoldopp-issol), [`FLHALF8.sN`](VERIFY-DEFINITIONS-2.md#def-flhalf8-sn), [`FLHALF8.IsCont`](VERIFY-DEFINITIONS-2.md#def-flhalf8-iscont), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`OBEDGE.tube`](VERIFY-DEFINITIONS.md#def-obedge-tube), [`FLHALF8.Un`](VERIFY-DEFINITIONS-2.md#def-flhalf8-un).

<a id="def-fltwist8-pls"></a>
**`FLTWIST8.pls`** (line 276). `x⁺ = (t + 2, i)` for `x = (t, i)`.

```lean
def FLTWIST8.pls : {B : Type} → ℤ × B → ℤ × B :=
fun {B : Type} (x : ℤ × B) ↦ (x.1 + 2, x.2)
```

<a id="def-fltwist8-shp"></a>
**`FLTWIST8.shp`** (line 278). the shift `sh(t, i) = (t + h + 2, i*)`.

```lean
def FLTWIST8.shp : {B : Type} → ℕ → (B → B) → ℤ × B → ℤ × B :=
fun {B : Type} (h : ℕ) (st : B → B) (x : ℤ × B) ↦ (x.1 + ↑h + 2, st x.2)
```

<a id="def-fltwist8-twistall"></a>
**`FLTWIST8.TwistAll`** (line 284). the text before Lemma VI.29, and Lemma VI.29.

```lean
def FLTWIST8.TwistAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∀ (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            (∀ (x : ℤ × B),
                FANPLACE.Pl χ x →
                  FANPLACE.Pl χ (FLTWIST8.pls x) ∧
                    FANPLACE.Pl χ (FLTWIST8.shp χ.order st x) ∧
                      FLTWIST8.pls (FLTWIST8.shp χ.order st x) = FLTWIST8.shp χ.order st (FLTWIST8.pls x) ∧
                        FANPLACE.dd χ (FLTWIST8.pls x) =
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (FANPLACE.dd χ x) ∧
                          FANPLACE.ll χ ω (FLTWIST8.pls x) =
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (FANPLACE.ll χ ω x)) ∧
              ∀ (x : ℤ × B),
                FANPLACE.Pl χ x →
                  0 ≤ x.1 →
                    x.1 ≤ ↑χ.order + 1 →
                      ∃ (y : ℤ × B),
                        FANPLACE.Pl χ y ∧
                          0 ≤ y.1 ∧
                            y.1 ≤ ↑χ.order + 1 ∧
                              (y = FLTWIST8.pls x ∨ FLTWIST8.shp χ.order st y = FLTWIST8.pls x) ∧
                                F16.Rphi χ
                                    (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false))
                                      (FANPLACE.dd χ x)) =
                                  ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANPLACE.dd χ y)) ∧
    Set.BijOn (F16.Rphi χ) ↑(F16.aPos cs) ↑(F16.aPos cs) ∧
      (∀ a ∈ F16.aPos cs, ∀ b ∈ F16.aPos cs, a ≠ b → (F16.Compat χ (F16.Rphi χ a) (F16.Rphi χ b) ↔ F16.Compat χ a b)) ∧
        (∀ (C : B → B →₀ ℝ), FANCHAR.Lists χ C → FANCHAR.Lists χ fun (i : B) ↦ F16.Rphi χ (C i)) ∧
          ∀ (C D : B → B →₀ ℝ) (hC : FANCHAR.Lists χ C) (hD : FANCHAR.Lists χ D) (K G G' : B → VIII10A.Lbl cs → ℝ),
            FLISO3.IsK χ C K →
              VIII10A.IsG χ (fun (i : B) ↦ F16.Rphi χ (C i)) G →
                VIII10A.IsG χ D G' →
                  (∀ (i j : B), K i (CLHALF.lab hD j) = -G i (CLHALF.lab hD j)) ∧
                    ((Matrix.of fun (i j : B) ↦ G' i (CLHALF.lab hC j)) *
                          Matrix.of fun (i j : B) ↦ -G i (CLHALF.lab hD j)) =
                        1 ∧
                      ((Matrix.of fun (i j : B) ↦ -G i (CLHALF.lab hD j)) *
                            Matrix.of fun (i j : B) ↦ G' i (CLHALF.lab hC j)) =
                          1 ∧
                        ((Matrix.of fun (i j : B) ↦ G' i (CLHALF.lab hC j))⁻¹ =
                            Matrix.of fun (i j : B) ↦ -G i (CLHALF.lab hD j)) ∧
                          ∀ (i : B),
                            ((∀ (j : B), 0 ≤ -G i (CLHALF.lab hD j)) ∨ ∀ (j : B), -G i (CLHALF.lab hD j) ≤ 0) ∧
                              ∃ (j : B), -G i (CLHALF.lab hD j) ≠ 0
```

Uses: [`FLTWIST8.pls`](VERIFY-DEFINITIONS-2.md#def-fltwist8-pls), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FLTWIST8.shp`](VERIFY-DEFINITIONS-2.md#def-fltwist8-shp), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-fliso8-mirrorall"></a>
**`FLISO8.MirrorAll`** (line 451). formula (formula (VI.89)): `z = (φ, ψ)` is not in `S_W` iff there are a cluster `C` that contains the support of `ψ` and a label `x` of `C` outside this support with `q_C(φ)_x = 0`.

```lean
def FLISO8.MirrorAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
    z ∉ CLHALF.CS χ ↔
      ∃ (C : B → B →₀ ℝ) (hC : FANCHAR.Lists χ C),
        (∀ (b : VIII10A.Lbl cs), ↑z.2 b ≠ 0 → ∃ (i : B), C i = ↑b) ∧
          ∃ (x : B), ↑z.2 (CLHALF.lab hC x) = 0 ∧ CLHALF.q χ C (↑z.1) x = 0
```

Uses: [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab).

<a id="def-fliso8-rankoneall"></a>
**`FLISO8.RankOneAll`** (line 455). Lemma VI.44, for a group with one simple reflection: `Ω` is `w_O`, and `[x] ↦ w_O⁻¹(b(x)²)` is a period map.

```lean
def FLISO8.RankOneAll : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (k : B),
    ∃ (Ω : ↑(CLHALF.CS χ) ≃ₜ { w : ℂ // w ≠ 0 }),
      (∀ (β : Finset B) (s : ↑(CLHALF.CS χ)), ↑(Ω s) = CLHALF.wm χ (⟨CLCHART.O, ⋯⟩, β) (↑s) k) ∧
        ∃ (Φ : CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ)),
          CLFOLDOPP.IsPer cs χ Φ ∧
            ∀ b ∈ F16.roots cs,
              ∀ (e : ↑(CLCHART.Reg cs)),
                ∃ (h : (2 * (CLFOLDOPP.pr M b) (CLFOLDOPP.vc cs ↑e)) ^ 2 ≠ 0),
                  Φ (CLFOLDOPP.oc cs e) = Ω.symm ⟨(2 * (CLFOLDOPP.pr M b) (CLFOLDOPP.vc cs ↑e)) ^ 2, h⟩
```

Uses: [`CLFOLDOPP.IsPer`](VERIFY-DEFINITIONS.md#def-clfoldopp-isper), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.O`](VERIFY-DEFINITIONS.md#def-clchart-o), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

## File `Library/Steps/Fljoinw.lean`

<a id="def-fljoinw-vtx"></a>
**`FLJOINW.Vtx`** (line 18). the vertices of `CPF(W)`.

```lean
@[reducible] def FLJOINW.Vtx : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  ↥(F16.verts (F16.cpf cs χ))
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-fljoinw-pairs"></a>
**`FLJOINW.Pairs`** (line 21). the pairs `(f, u W_f)`: the faces of the complex of the source.

```lean
@[reducible] def FLJOINW.Pairs : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  { x : Finset (B →₀ ℝ) × Set W // x ∈ P1B.cpfJV cs χ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv).

<a id="def-fljoinw-isiso"></a>
**`FLJOINW.IsIso`** (line 24). 

```lean
def FLJOINW.IsIso : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs → F16.Bicolouring cs → (Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ χ' : F16.Bicolouring cs) (Ψ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) ↦
  Set.BijOn Ψ (P1B.cpfJV cs χ) ↑(F16.cpf cs χ') ∧
    (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, Ψ x ⊆ Ψ y ↔ P1B.LeJV x y) ∧
      ∀ (u : W),
        ∀ x ∈ P1B.cpfJV cs χ,
          (x.1, PRINTBR.coset u x.2) ∈ P1B.cpfJV cs χ ∧ Ψ (x.1, PRINTBR.coset u x.2) = Finset.image (F16.act cs u) (Ψ x)
```

Uses: [`PRINTBR.coset`](VERIFY-DEFINITIONS-3.md#def-printbr-coset), [`P1B.LeJV`](VERIFY-DEFINITIONS-3.md#def-p1b-lejv), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv).

<a id="def-fljoinw-isident"></a>
**`FLJOINW.IsIdent`** (line 29). The identification `Φ` of the pairs `(f, u W_f)` with the faces of `CPF(W)`: `Φ(f, u W_f)` is the set of the vertices `(b, u c λ_b)`, `b ∈ f`, with `c` the product of the simple reflections of colour `false`. the labels of the vertices of `Φ(f, C)` are the elements of `f`, each at one vertex.

```lean
def FLJOINW.IsIdent : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} → F16.Bicolouring cs → (Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (Φ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) ↦
  (∀ f ∈ F48.gammaJV χ,
      ∀ (u : W), Φ (f, PRINTBR.coset u (P3P214N.Wbar cs χ f)) = Printed.pointsFace χ f (u * χ.prod false)) ∧
    (∀ x ∈ P1B.cpfJV cs χ,
        (∀ (b : B →₀ ℝ), (∃ v ∈ Φ x, v.root = b) ↔ b ∈ x.1) ∧ ∀ v ∈ Φ x, ∀ v' ∈ Φ x, v.root = v'.root → v = v') ∧
      FLJOINW.IsIso χ χ Φ
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F48.gammaJV`](VERIFY-DEFINITIONS-2.md#def-f48-gammajv), [`FLJOINW.IsIso`](VERIFY-DEFINITIONS-2.md#def-fljoinw-isiso), [`PRINTBR.coset`](VERIFY-DEFINITIONS-3.md#def-printbr-coset), [`Printed.pointsFace`](VERIFY-DEFINITIONS-3.md#def-printed-pointsface), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P3P214N.Wbar`](VERIFY-DEFINITIONS-3.md#def-p3p214n-wbar), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fljoinw-issrc"></a>
**`FLJOINW.IsSrc`** (line 35). `S` and `SR` are the maps `S` and `SR` of the source on its pairs `(f, u W_f)`.

```lean
def FLJOINW.IsSrc : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) → Equiv.Perm (FLJOINW.Pairs χ) → Equiv.Perm (FLJOINW.Pairs χ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (S SR : Equiv.Perm (FLJOINW.Pairs χ)) ↦
  (∀ (x : FLJOINW.Pairs χ), ↑(S x) = P1C.sJV χ ↑x) ∧ ∀ (x : FLJOINW.Pairs χ), ↑(SR x) = P1C.srJV χ ↑x
```

Uses: [`P1C.sJV`](VERIFY-DEFINITIONS-3.md#def-p1c-sjv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLJOINW.Pairs`](VERIFY-DEFINITIONS-2.md#def-fljoinw-pairs), [`P1C.srJV`](VERIFY-DEFINITIONS-3.md#def-p1c-srjv), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv).

<a id="def-fljoinw-isprt"></a>
**`FLJOINW.IsPrt`** (line 39). `R`, `S₁`, `S₂` are the maps `R`, `S_1`, `S_2` of the print on the vertices of `CPF(W)`.

```lean
def FLJOINW.IsPrt : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              Equiv.Perm (FLJOINW.Vtx χ) → Equiv.Perm (FLJOINW.Vtx χ) → Equiv.Perm (FLJOINW.Vtx χ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (R S₁ S₂ : Equiv.Perm (FLJOINW.Vtx χ)) ↦
  (∀ (v : FLJOINW.Vtx χ), ↑(R v) = F16.Rx χ ↑v) ∧
    (∀ (v : FLJOINW.Vtx χ), ↑(S₁ v) = F16.Sx χ ↑v) ∧ ∀ (v : FLJOINW.Vtx χ), ↑(S₂ v) = F16.SRx χ ↑v
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FLJOINW.Vtx`](VERIFY-DEFINITIONS-2.md#def-fljoinw-vtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-fljoinw-carries"></a>
**`FLJOINW.Carries`** (line 43). `Ψ` carries the map `g` of the pairs to the map `h` of the vertices: `Ψ(g x)` is the image of the face `Ψ(x)` under `h`.

```lean
def FLJOINW.Carries : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {χ χ' : F16.Bicolouring cs} →
                (Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) →
                  Equiv.Perm (FLJOINW.Pairs χ) → Equiv.Perm (FLJOINW.Vtx χ') → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ χ' : F16.Bicolouring cs} (Ψ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) (g : Equiv.Perm (FLJOINW.Pairs χ))
    (h : Equiv.Perm (FLJOINW.Vtx χ')) ↦
  ∀ (x : FLJOINW.Pairs χ) (v : FLJOINW.Vtx χ'), ↑v ∈ Ψ ↑x ↔ ↑(h v) ∈ Ψ ↑(g x)
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FLJOINW.Vtx`](VERIFY-DEFINITIONS-2.md#def-fljoinw-vtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FLJOINW.Pairs`](VERIFY-DEFINITIONS-2.md#def-fljoinw-pairs), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv).

<a id="def-fljoinw-negf"></a>
**`FLJOINW.negF`** (line 47). `Φ` followed by the map `(b, y) ↦ (b, -y)`, which relates the two colourings.

```lean
def FLJOINW.negF : {B W : Type} →
  (Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) → Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B) :=
fun {B W : Type} (Φ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)) (x : Finset (B →₀ ℝ) × Set W) ↦
  Finset.image P1C.negV (Φ x)
```

Uses: [`P1C.negV`](VERIFY-DEFINITIONS-3.md#def-p1c-negv), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder).

## File `Library/Steps/Ftacy.lean`

<a id="def-ftacy-pt"></a>
**`FTACY.pt`** (line 25). the point `exp(i t θ) x` of `V ⊕ iV`.

```lean
def FTACY.pt.{u_1} : {V : Type u_1} → [inst : AddCommGroup V] → [_root_.Module ℝ V] → ℝ → ℤ → V → V × V :=
fun {V : Type u_1} [AddCommGroup V] [_root_.Module ℝ V] (θ : ℝ) (t : ℤ) (x : V) ↦
  (Real.cos (↑t * θ) • x, Real.sin (↑t * θ) • x)
```

<a id="def-ftacy-rt"></a>
**`FTACY.rt`** (line 35). the root of the place `x`: `d_x = l_x - γ l_x`.

```lean
def FTACY.rt : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (w : ℤ × B → B →₀ ℝ) (x : ℤ × B) ↦
  w x - ((F16.CoxeterSystem.geometricRepresentation cs) γ) (w x)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-ftacy-iscl"></a>
**`FTACY.IsCl`** (line 38). a cluster, given by the lifts of its labels in the window `[s, s + n + 1]`: as many places as nodes, and `(d_x, l_y) = 0` for `x ≠ y`, `t_x ≤ t_y`.

```lean
structure FTACY.IsCl {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W)
  (w : ℤ × B → B →₀ ℝ) (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) (C : Finset (ℤ × B)) : Prop
number of parameters: 12
fields:
  FTACY.IsCl.card : C.card = Fintype.card B
  FTACY.IsCl.pl : ∀ x ∈ C, P x ∧ s ≤ x.1 ∧ x.1 ≤ s + ↑n + 1
  FTACY.IsCl.orth : ∀ x ∈ C,
      ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → ((F16.CoxeterMatrix.geometricForm M) (FTACY.rt cs γ w x)) (w y) = 0
constructor:
  FTACY.IsCl.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {γ : W}
    {w : ℤ × B → B →₀ ℝ} {P : ℤ × B → Prop} {n : ℕ} {s : ℤ} {C : Finset (ℤ × B)} (card : C.card = Fintype.card B)
    (pl : ∀ x ∈ C, P x ∧ s ≤ x.1 ∧ x.1 ≤ s + ↑n + 1)
    (orth : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → ((F16.CoxeterMatrix.geometricForm M) (FTACY.rt cs γ w x)) (w y) = 0) :
    FTACY.IsCl cs γ w P n s C
```

Uses: [`FTACY.rt`](VERIFY-DEFINITIONS-2.md#def-ftacy-rt), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-ftacy-link"></a>
**`FTACY.Link`** (line 44). the link rule: the point `p` over the place `x` (first copy) and the point `q` over the place `y` (second copy) are linked if for a lift `y + m` of `y`, at a time `-1 ≤ t_y + m (n + 2) - t_x ≤ n + 1`, one element `g` of the group moves the weights of the two lifts to the points over the two lifts.

```lean
def FTACY.Link : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → ℕ → ℤ × B → (B →₀ ℝ) → ℤ × B → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (w : ℤ × B → B →₀ ℝ) (n : ℕ)
    (x : ℤ × B) (p : B →₀ ℝ) (y : ℤ × B) (q : B →₀ ℝ) ↦
  ∃ (m : ℤ),
    -1 ≤ y.1 + m * (↑n + 2) - x.1 ∧
      y.1 + m * (↑n + 2) - x.1 ≤ ↑n + 1 ∧
        ∃ (g : W),
          ((F16.CoxeterSystem.geometricRepresentation cs) g) (w x) = p ∧
            ((F16.CoxeterSystem.geometricRepresentation cs) g)
                ((-1) ^ m • ((F16.CoxeterSystem.geometricRepresentation cs) (γ ^ m)) (w y)) =
              (-1) ^ m • q
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-ftacy-conecd"></a>
**`FTACY.coneCD`** (line 50). the cone over the rays `ζ^(t_x) u l_x`, `x ∈ C`, and `ζ^(t_y + 1) u' l_y`, `y ∈ D`, with `ζ = exp(iπ/(n+2))`.

```lean
def FTACY.coneCD : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      CoxeterSystem M W → (ℤ × B → B →₀ ℝ) → ℕ → Finset (ℤ × B) → W → Finset (ℤ × B) → W → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : ℤ × B → B →₀ ℝ) (n : ℕ)
    (C : Finset (ℤ × B)) (u : W) (D : Finset (ℤ × B)) (u' : W) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (a : ℤ × B → ℝ) (b : ℤ × B → ℝ),
      (∀ x ∈ C, 0 ≤ a x) ∧
        (∀ y ∈ D, 0 ≤ b y) ∧
          z =
            ∑ x ∈ C,
                a x • FTACY.pt (Real.pi / (↑n + 2)) x.1 (((F16.CoxeterSystem.geometricRepresentation cs) u) (w x)) +
              ∑ y ∈ D,
                b y •
                  FTACY.pt (Real.pi / (↑n + 2)) (y.1 + 1) (((F16.CoxeterSystem.geometricRepresentation cs) u') (w y))}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FTACY.pt`](VERIFY-DEFINITIONS-2.md#def-ftacy-pt).

<a id="def-ftacy-fanw"></a>
**`FTACY.FanW`** (line 55). the maximal cones of the doubled fan of the weights `w`: one for each pair of clusters with sheets `u`, `u'` such that all pairs of places are linked.

```lean
def FTACY.FanW : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → (ℤ × B → Prop) → ℕ → ℤ → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (w : ℤ × B → B →₀ ℝ)
    (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) ↦
  {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
    ∃ (C : Finset (ℤ × B)) (D : Finset (ℤ × B)) (u : W) (u' : W),
      FTACY.IsCl cs γ w P n s C ∧
        FTACY.IsCl cs γ w P n s D ∧
          (∀ x ∈ C,
              ∀ y ∈ D,
                FTACY.Link cs γ w n x (((F16.CoxeterSystem.geometricRepresentation cs) u) (w x)) y
                  (((F16.CoxeterSystem.geometricRepresentation cs) u') (w y))) ∧
            K = FTACY.coneCD cs w n C u D u'}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FTACY.coneCD`](VERIFY-DEFINITIONS-2.md#def-ftacy-conecd), [`FTACY.Link`](VERIFY-DEFINITIONS-2.md#def-ftacy-link), [`FTACY.IsCl`](VERIFY-DEFINITIONS-2.md#def-ftacy-iscl).

<a id="def-ftacy-heightof"></a>
**`FTACY.HeightOf`** (line 67). `ξ` is a height function of the order `l` of the nodes: `ξ` grows by one along each edge, from the earlier node to the later node.

```lean
def FTACY.HeightOf : {B : Type} → CoxeterMatrix B → List B → (B → ℤ) → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (l : List B) (ξ : B → ℤ) ↦
  List.Pairwise (fun (i j : B) ↦ (F16.coxeterGraph M).Adj i j → ξ j = ξ i + 1) l
```

Uses: [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-ftacy-po"></a>
**`FTACY.PO`** (line 70). the places of the height function `ξ`: the pairs `(t, i)` with `t - ξ(i)` even.

```lean
def FTACY.PO : {B : Type} → (B → ℤ) → ℤ × B → Prop :=
fun {B : Type} (ξ : B → ℤ) (x : ℤ × B) ↦ 2 ∣ x.1 - ξ x.2
```

<a id="def-ftacy-wo"></a>
**`FTACY.wO`** (line 73). the weight of a place: `½ c^((t - ξ(i))/2) ω_i`.

```lean
def FTACY.wO : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B → ℤ) → (B → B →₀ ℝ) → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : W) (ξ : B → ℤ) (ω : B → B →₀ ℝ)
    (x : ℤ × B) ↦
  (1 / 2) • ((F16.CoxeterSystem.geometricRepresentation cs) (c ^ ((x.1 - ξ x.2) / 2))) (ω x.2)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-ftacy-z"></a>
**`FTACY.Z`** (line 84). the fundamental weight of the node `i` in the frame of the time `t`.

```lean
def FTACY.Z : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (t : ℤ) (i : B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (HXT190.gT χ t)) (ω i)
```

Uses: [`HXT190.gT`](VERIFY-DEFINITIONS.md#def-hxt190-gt), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-ftacy-pb"></a>
**`FTACY.PB`** (line 87). the bipartite places: `(t, i)` with `i` black for odd `t` and white for even `t`.

```lean
def FTACY.PB : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℤ × B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (x : ℤ × B) ↦
  χ.colour x.2 = decide (x.1 % 2 = 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-ftacy-wb"></a>
**`FTACY.wB`** (line 90). the weight of a bipartite place, half of the fundamental weight in the frame of its time.

```lean
def FTACY.wB : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (x : ℤ × B) ↦
  (1 / 2) • FTACY.Z cs χ ω x.1 x.2
```

Uses: [`FTACY.Z`](VERIFY-DEFINITIONS-2.md#def-ftacy-z), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-ftacy-rot"></a>
**`FTACY.rot`** (line 119). multiplication by `exp(i a)` on `V ⊕ iV`.

```lean
def FTACY.rot.{u_1} : {V : Type u_1} → [inst : AddCommGroup V] → [inst_1 : _root_.Module ℝ V] → ℝ → V × V →ₗ[ℝ] V × V :=
fun {V : Type u_1} [AddCommGroup V] [_root_.Module ℝ V] (a : ℝ) ↦
  { toFun := fun (z : V × V) ↦ (Real.cos a • z.1 - Real.sin a • z.2, Real.sin a • z.1 + Real.cos a • z.2),
    map_add' := ⋯, map_smul' := ⋯ }
```

## File `Library/Steps/Ftcox.lean`

<a id="def-ftcox-sig"></a>
**`FTCOX.sig`** (line 27). the shift `σ(t, i) = (t + n + 2, i*)` of the places, with the opposition involution `i*` of the nodes.

```lean
def FTCOX.sig : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ℕ → ℤ × B → ℤ × B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (x : ℤ × B) ↦
  (x.1 + (↑n + 2), F16.opp cs Set.univ x.2)
```

Uses: [`F16.opp`](VERIFY-DEFINITIONS-2.md#def-f16-opp).

<a id="def-ftcox-sg"></a>
**`FTCOX.sg`** (line 30). the power `σ^m` of the shift: `σ^m (t, i)` has the time `t + m (n + 2)`, and its node is `i` for even `m` and `i*` for odd `m`.

```lean
def FTCOX.sg : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ℕ → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (m : ℤ) (x : ℤ × B) ↦
  (x.1 + m * (↑n + 2), if Even m then x.2 else F16.opp cs Set.univ x.2)
```

Uses: [`F16.opp`](VERIFY-DEFINITIONS-2.md#def-f16-opp).

<a id="def-ftcox-cmp"></a>
**`FTCOX.Cmp`** (line 33). two places have compatible labels: `(d_y, l_x') = 0` for the lifts `x' = σ^m x` with `0 ≤ t_x' - t_y ≤ n + 1`.

```lean
def FTCOX.Cmp : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → ℕ → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (w : ℤ × B → B →₀ ℝ) (n : ℕ)
    (x y : ℤ × B) ↦
  ∀ (m : ℤ),
    0 ≤ (FTCOX.sg cs n m x).1 - y.1 →
      (FTCOX.sg cs n m x).1 - y.1 ≤ ↑n + 1 →
        ((F16.CoxeterMatrix.geometricForm M) (FTACY.rt cs γ w y)) (w (FTCOX.sg cs n m x)) = 0
```

Uses: [`FTACY.rt`](VERIFY-DEFINITIONS-2.md#def-ftacy-rt), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg).

<a id="def-ftcox-islst"></a>
**`FTCOX.IsLst`** (line 37). `a` lists a cluster by one lift of each label (any lift): as many places as nodes, with pairwise compatible labels.

```lean
def FTCOX.IsLst : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → (ℤ × B → Prop) → ℕ → (B → ℤ × B) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (w : ℤ × B → B →₀ ℝ)
    (P : ℤ × B → Prop) (n : ℕ) (a : B → ℤ × B) ↦
  (∀ (i : B), P (a i)) ∧ ∀ (i j : B), i ≠ j → FTCOX.Cmp cs γ w n (a i) (a j)
```

Uses: [`FTCOX.Cmp`](VERIFY-DEFINITIONS-2.md#def-ftcox-cmp).

<a id="def-ftcox-kp"></a>
**`FTCOX.kp`** (line 40). the lift number: `σ^m (a i)` with `m = kp` is the lift of the label of `a i` in the window `[T - n, T + 1]`, `T` the time of `b j`.

```lean
def FTCOX.kp : {B : Type} → ℕ → (B → ℤ × B) → (B → ℤ × B) → B → B → ℤ :=
fun {B : Type} (n : ℕ) (a b : B → ℤ × B) (i j : B) ↦ ((b j).1 + 1 - (a i).1) / (↑n + 2)
```

<a id="def-ftcox-ew"></a>
**`FTCOX.Ew`** (line 43). the exponent `E_ij = T + 1 - t`, with `t` the time of the lift of the label of `a i` in the window of `b j`.

```lean
def FTCOX.Ew : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ℕ → (B → ℤ × B) → (B → ℤ × B) → B → B → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (a b : B → ℤ × B) (i j : B) ↦
  (b j).1 + 1 - (FTCOX.sg cs n (FTCOX.kp n a b i j) (a i)).1
```

Uses: [`FTCOX.kp`](VERIFY-DEFINITIONS-2.md#def-ftcox-kp), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg).

<a id="def-ftcox-iswin"></a>
**`FTCOX.IsWin`** (line 46). `G` is the window matrix of the lists `a`, `b`: the root of `b j` is the sum of `G_ij` times the root of the lift of `a i` in its window.

```lean
def FTCOX.IsWin : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → ℕ → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (w : ℤ × B → B →₀ ℝ)
    (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) ↦
  ∀ (j : B), FTACY.rt cs γ w (b j) = ∑ i : B, G i j • FTACY.rt cs γ w (FTCOX.sg cs n (FTCOX.kp n a b i j) (a i))
```

Uses: [`FTCOX.kp`](VERIFY-DEFINITIONS-2.md#def-ftcox-kp), [`FTACY.rt`](VERIFY-DEFINITIONS-2.md#def-ftacy-rt), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg).

<a id="def-ftcox-gx"></a>
**`FTCOX.Gx`** (line 50). the matrix `G(z) = (G_ij z^(E_ij))` over the Laurent polynomials.

```lean
def FTCOX.Gx : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      CoxeterSystem M W → ℕ → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ → Matrix B B (LaurentPolynomial ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) ↦
  Matrix.of fun (i j : B) ↦ LaurentPolynomial.C (G i j) * LaurentPolynomial.T (FTCOX.Ew cs n a b i j)
```

Uses: [`FTCOX.Ew`](VERIFY-DEFINITIONS-2.md#def-ftcox-ew).

<a id="def-ftcox-istr"></a>
**`FTCOX.IsTr`** (line 53). `r` is the transition element at the cut `s`: `r l_b = ∑ G_ab l_a + ∑ G_ab γ l_a` for each lift `b` in `[s, s + n + 1]`, with the first sum over `t_a ≥ s` and the second sum over `t_a < s`.

```lean
def FTCOX.IsTr : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → ℕ → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ → ℤ → W → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (w : ℤ × B → B →₀ ℝ)
    (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) (s : ℤ) (r : W) ↦
  ∀ (j : B) (m : ℤ),
    s ≤ (FTCOX.sg cs n m (b j)).1 →
      (FTCOX.sg cs n m (b j)).1 ≤ s + ↑n + 1 →
        ((F16.CoxeterSystem.geometricRepresentation cs) r) (w (FTCOX.sg cs n m (b j))) =
          ∑ i : B,
            G i j •
              if s ≤ (FTCOX.sg cs n (m + FTCOX.kp n a b i j) (a i)).1 then
                w (FTCOX.sg cs n (m + FTCOX.kp n a b i j) (a i))
              else ((F16.CoxeterSystem.geometricRepresentation cs) γ) (w (FTCOX.sg cs n (m + FTCOX.kp n a b i j) (a i)))
```

Uses: [`FTCOX.kp`](VERIFY-DEFINITIONS-2.md#def-ftcox-kp), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg).

<a id="def-ftcox-ebx"></a>
**`FTCOX.eBx`** (line 58). the vector of the lift `σ^m (b j)` in the space `H` with the basis of the lifts of `a`.

```lean
def FTCOX.eBx : {B : Type} → [Fintype B] → ℕ → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ → B × ℤ → FANCHAR.HH B :=
fun {B : Type} [Fintype B] (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) (p : B × ℤ) ↦
  ∑ i : B, G i p.1 • FANCHAR.eA (i, p.2 + FTCOX.kp n a b i p.1)
```

Uses: [`FTCOX.kp`](VERIFY-DEFINITIONS-2.md#def-ftcox-kp), [`FANCHAR.eA`](VERIFY-DEFINITIONS-2.md#def-fanchar-ea), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-ftcox-spax"></a>
**`FTCOX.spAx`** (line 61). the span of the vectors of the lifts of `a` with a time in `S`.

```lean
def FTCOX.spAx : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ℕ → (B → ℤ × B) → Set ℤ → Submodule ℝ (FANCHAR.HH B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (a : B → ℤ × B) (S : Set ℤ) ↦
  Submodule.span ℝ (FANCHAR.eA '' {p : B × ℤ | (FTCOX.sg cs n p.2 (a p.1)).1 ∈ S})
```

Uses: [`FANCHAR.eA`](VERIFY-DEFINITIONS-2.md#def-fanchar-ea), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-ftcox-spbx"></a>
**`FTCOX.spBx`** (line 64). the span of the vectors of the lifts of `b` with a time in `S`.

```lean
def FTCOX.spBx : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        CoxeterSystem M W → ℕ → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ → Set ℤ → Submodule ℝ (FANCHAR.HH B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (a b : B → ℤ × B)
    (G : Matrix B B ℝ) (S : Set ℤ) ↦
  Submodule.span ℝ (FTCOX.eBx n a b G '' {p : B × ℤ | (FTCOX.sg cs n p.2 (b p.1)).1 ∈ S})
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FTCOX.eBx`](VERIFY-DEFINITIONS-2.md#def-ftcox-ebx), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-ftcox-seqx"></a>
**`FTCOX.seqx`** (line 67). the space of the cut vectors modulo the shift: the sequences `v` with `v s` in the span of the lifts of `a` before `s` and in the span of the lifts of `b` from `s` on, and `v (s + n + 2)` the shift of `v s`.

```lean
def FTCOX.seqx : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        CoxeterSystem M W → ℕ → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ → Submodule ℝ (ℤ → FANCHAR.HH B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (a b : B → ℤ × B)
    (G : Matrix B B ℝ) ↦
  {
    carrier :=
      {v : ℤ → FANCHAR.HH B |
        (∀ (s : ℤ), v s ∈ FTCOX.spAx cs n a (Set.Iio s) ⊓ FTCOX.spBx cs n a b G (Set.Ici s)) ∧
          ∀ (s : ℤ), v (s + (↑n + 2)) = (FANCHAR.shft B) (v s)},
    add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
```

Uses: [`FANCHAR.shft`](VERIFY-DEFINITIONS-2.md#def-fanchar-shft), [`FTCOX.spAx`](VERIFY-DEFINITIONS-2.md#def-ftcox-spax), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FTCOX.spBx`](VERIFY-DEFINITIONS-2.md#def-ftcox-spbx), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-ftcox-isupx"></a>
**`FTCOX.IsUpx`** (line 75). `U` is the operator "up" of the lists `a`, `b`.

```lean
def FTCOX.IsUpx : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          (n : ℕ) → (a b : B → ℤ × B) → (G : Matrix B B ℝ) → Module.End ℝ ↥(FTCOX.seqx cs n a b G) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (a b : B → ℤ × B)
    (G : Matrix B B ℝ) (U : Module.End ℝ ↥(FTCOX.seqx cs n a b G)) ↦
  ∀ (v : ↥(FTCOX.seqx cs n a b G)) (s : ℤ),
    ↑v (s - 1) - ↑(U v) s ∈ FTCOX.spBx cs n a b G (Set.Iio s) ⊔ FTCOX.spAx cs n a (Set.Ici s)
```

Uses: [`FTCOX.seqx`](VERIFY-DEFINITIONS-2.md#def-ftcox-seqx), [`FTCOX.spAx`](VERIFY-DEFINITIONS-2.md#def-ftcox-spax), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FTCOX.spBx`](VERIFY-DEFINITIONS-2.md#def-ftcox-spbx), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-ftcox-isdnx"></a>
**`FTCOX.IsDnx`** (line 79). `D` is the operator "down" of the lists `a`, `b`.

```lean
def FTCOX.IsDnx : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          (n : ℕ) → (a b : B → ℤ × B) → (G : Matrix B B ℝ) → Module.End ℝ ↥(FTCOX.seqx cs n a b G) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (a b : B → ℤ × B)
    (G : Matrix B B ℝ) (D : Module.End ℝ ↥(FTCOX.seqx cs n a b G)) ↦
  ∀ (v : ↥(FTCOX.seqx cs n a b G)) (s : ℤ),
    ↑v (s + 1) - ↑(D v) s ∈ FTCOX.spBx cs n a b G (Set.Iio s) ⊔ FTCOX.spAx cs n a (Set.Ici s)
```

Uses: [`FTCOX.seqx`](VERIFY-DEFINITIONS-2.md#def-ftcox-seqx), [`FTCOX.spAx`](VERIFY-DEFINITIONS-2.md#def-ftcox-spax), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FTCOX.spBx`](VERIFY-DEFINITIONS-2.md#def-ftcox-spbx), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-ftcox-zwm"></a>
**`FTCOX.zwm`** (line 83). the image of a set of `V ⊕ iV` under the element `u` of the group and the multiplication by `ζ^m`, `ζ = exp(iπ/(n+2))`.

```lean
def FTCOX.zwm : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → ℕ → ℤ → W → Set ((B →₀ ℝ) × (B →₀ ℝ)) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) (m : ℤ) (u : W)
    (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦
  (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
      (FTACY.rot (↑m * (Real.pi / (↑n + 2))))
        (((F16.CoxeterSystem.geometricRepresentation cs) u) z.1,
          ((F16.CoxeterSystem.geometricRepresentation cs) u) z.2)) ''
    K
```

Uses: [`FTACY.rot`](VERIFY-DEFINITIONS-2.md#def-ftacy-rot), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-ftcox-lab"></a>
**`FTCOX.Lab`** (line 89). the place `x` of `(c, w)` is the lift number `m` of the label `v` of the bipartite theory, moved by `g` in `W` and by `δ` in the time: the time of `x` is `t - δ`, its weight is `g l`, its root is `g d`, with the time `t`, the weight `l` and the root `d` of the lift number `m` of `v`.

```lean
def FTCOX.Lab : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → W → (ℤ × B → B →₀ ℝ) → (ℤ × B → Prop) → W → ℤ → ℤ × B → (B →₀ ℝ) → ℤ → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (c : W) (w : ℤ × B → B →₀ ℝ) (P : ℤ × B → Prop) (g : W) (δ : ℤ) (x : ℤ × B) (v : B →₀ ℝ)
    (m : ℤ) ↦
  P x ∧
    v ∈ F16.aPos cs ∧
      x.1 + δ = FANCHAR.time χ v m ∧
        w x = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANCHAR.lft χ m (F16.xv χ v)) ∧
          FTACY.rt cs c w x = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANCHAR.lft χ m v)
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FTACY.rt`](VERIFY-DEFINITIONS-2.md#def-ftacy-rt), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

## File `Library/Steps/Ftcut.lean`

<a id="def-ftcut-rootmap"></a>
**`FTCUT.rootMap`** (line 21). The map `q` from `H` to `V` that sends the basis vector of each lift of a label of `C` to the root of this lift.

```lean
def FTCUT.rootMap : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → FANCHAR.HH B →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) ↦
  Finsupp.linearCombination ℝ fun (p : B × ℤ) ↦ FANCHAR.lft χ p.2 (a p.1)
```

Uses: [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-ftcut-istrans"></a>
**`FTCUT.IsTrans`** (line 25). `r` is a transition element `r_s(C, D)`.

```lean
def FTCUT.IsTrans : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → ℤ → W → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (s : ℤ) (r : W) ↦
  ∀ (j : B) (m' : ℤ) (m : B → ℤ) (g : B → ℝ),
    s ≤ FANCHAR.time χ (a' j) m' →
      FANCHAR.time χ (a' j) m' ≤ s + ↑χ.order + 1 →
        (∀ (i : B),
            FANCHAR.time χ (a' j) m' - ↑χ.order ≤ FANCHAR.time χ (a i) (m i) ∧
              FANCHAR.time χ (a i) (m i) ≤ FANCHAR.time χ (a' j) m' + 1) →
          FANCHAR.lft χ m' (a' j) = ∑ i : B, g i • FANCHAR.lft χ (m i) (a i) →
            ((F16.CoxeterSystem.geometricRepresentation cs) r) (FANCHAR.lft χ m' (F16.xv χ (a' j))) =
              ∑ i : B,
                g i •
                  if s ≤ FANCHAR.time χ (a i) (m i) then FANCHAR.lft χ (m i) (F16.xv χ (a i))
                  else
                    ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true * χ.prod false))
                      (FANCHAR.lft χ (m i) (F16.xv χ (a i)))
```

Uses: [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-ftcut-brp"></a>
**`FTCUT.brP`** (line 34). The matrix `([E_ab]_m G_ab)` with polynomial entries in `m`.

```lean
def FTCUT.brP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Matrix B B (Polynomial ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  Matrix.of fun (i j : B) ↦ Polynomial.Chebyshev.S ℝ (FANCHAR.Eab χ a a' i j - 1) * Polynomial.C (G i j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

## File `Library/Steps/Ftdih.lean`

<a id="def-ftdih-rays"></a>
**`FTDIH.rays`** (line 19). the rays of the doubled cluster fan.

```lean
def FTDIH.rays : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) | ∃ (v : F74.XiVtx B), {v} ∈ F74.Xi cs χ ω k ∧ z = F74.xiRay χ k v}
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Ftlaur.lean`

<a id="def-ftlaur-gz"></a>
**`FTLAUR.Gz`** (line 22). `G(z) = (G_ab z^(E_ab))`.

```lean
def FTLAUR.Gz : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → Matrix B B (LaurentPolynomial ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) ↦
  Matrix.of fun (i j : B) ↦ LaurentPolynomial.C (G i j) * LaurentPolynomial.T (FANCHAR.Eab χ a a' i j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

## File `Library/Steps/Fussarm.lean`

<a id="def-fussarm-gam"></a>
**`FUSSARM.Gam`** (line 24). `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j`, and `Γ_ii = 0`.

```lean
def FUSSARM.Gam : {B : Type} → [DecidableEq B] → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i j : B) ↦
  if i = j then 0 else -FANTRUNC.ip M (F16.simpleRoot i) (F16.simpleRoot j)
```

Uses: [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fussarm-edge"></a>
**`FUSSARM.Edge`** (line 27). `{i, j}` is an edge of the diagram; its label is `M i j`; it is simple if the label is `3`.

```lean
def FUSSARM.Edge : {B : Type} → CoxeterMatrix B → B → B → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (i j : B) ↦ i ≠ j ∧ M.M i j ≠ 2
```

<a id="def-fussarm-bign"></a>
**`FUSSARM.BigN`** (line 30). the node `i` is big: `∑_j Γ_ij² ≥ 3`.

```lean
def FUSSARM.BigN : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → B → Prop :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B) ↦ 3 ≤ ∑ j : B, FUSSARM.Gam M i j ^ 2
```

Uses: [`FUSSARM.Gam`](VERIFY-DEFINITIONS-2.md#def-fussarm-gam).

<a id="def-fussarm-isarm"></a>
**`FUSSARM.IsArm`** (line 33). `e_1, …, e_(r+1)` is an arm of length `r ≥ 1`: the nodes are different, and for `1 ≤ k ≤ r` the edge `{e_k, e_(k+1)}` is simple and `e_k` has no neighbours except `e_(k+1)` and, for `k ≥ 2`, `e_(k-1)`.

```lean
structure FUSSARM.IsArm {B : Type} (M : CoxeterMatrix B) (r : ℕ) (e : ℕ → B) : Prop
number of parameters: 4
fields:
  FUSSARM.IsArm.one : 1 ≤ r
  FUSSARM.IsArm.inj : ∀ (k l : ℕ), 1 ≤ k → k ≤ r + 1 → 1 ≤ l → l ≤ r + 1 → e k = e l → k = l
  FUSSARM.IsArm.edge : ∀ (k : ℕ), 1 ≤ k → k ≤ r → M.M (e k) (e (k + 1)) = 3
  FUSSARM.IsArm.nbr : ∀ (k : ℕ),
      1 ≤ k → k ≤ r → ∀ (j : B), FUSSARM.Edge M (e k) j → j = e (k + 1) ∨ 2 ≤ k ∧ j = e (k - 1)
constructor:
  FUSSARM.IsArm.mk {B : Type} {M : CoxeterMatrix B} {r : ℕ} {e : ℕ → B} (one : 1 ≤ r)
    (inj : ∀ (k l : ℕ), 1 ≤ k → k ≤ r + 1 → 1 ≤ l → l ≤ r + 1 → e k = e l → k = l)
    (edge : ∀ (k : ℕ), 1 ≤ k → k ≤ r → M.M (e k) (e (k + 1)) = 3)
    (nbr : ∀ (k : ℕ), 1 ≤ k → k ≤ r → ∀ (j : B), FUSSARM.Edge M (e k) j → j = e (k + 1) ∨ 2 ≤ k ∧ j = e (k - 1)) :
    FUSSARM.IsArm M r e
```

Uses: [`FUSSARM.Edge`](VERIFY-DEFINITIONS-2.md#def-fussarm-edge).

<a id="def-fussarm-isxi"></a>
**`FUSSARM.IsXi`** (line 41). `ξ` is a positive eigenvector of `Γ`.

```lean
def FUSSARM.IsXi : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → (B → ℝ) → Prop :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (ξ : B → ℝ) ↦
  (∀ (i : B), 0 < ξ i) ∧ ∃ (κ : ℝ), ∀ (i : B), ∑ j : B, FUSSARM.Gam M i j * ξ j = κ * ξ i
```

Uses: [`FUSSARM.Gam`](VERIFY-DEFINITIONS-2.md#def-fussarm-gam).

<a id="def-fussarm-isstar"></a>
**`FUSSARM.IsStar`** (line 44). `st` is the map `i ↦ i*`: `w_0 α_i = -α_(i*)`, `w_0 = F_h`.

```lean
def FUSSARM.IsStar : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) ↦
  ∀ (i : B),
    ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)
```

Uses: [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussarm-ph"></a>
**`FUSSARM.ph`** (line 52). `φ = π / (mh + 2)` (the angle of `ζ`).

```lean
def FUSSARM.ph : ℕ → ℕ → ℝ :=
fun (h m : ℕ) ↦ Real.pi / (↑m * ↑h + 2)
```

<a id="def-fussarm-th"></a>
**`FUSSARM.th`** (line 54). `θ = m φ = mπ / (mh + 2)`.

```lean
def FUSSARM.th : ℕ → ℕ → ℝ :=
fun (h m : ℕ) ↦ ↑m * Real.pi / (↑m * ↑h + 2)
```

<a id="def-fussarm-ps"></a>
**`FUSSARM.ps`** (line 57). 

```lean
def FUSSARM.ps : ℕ → ℝ :=
fun (h : ℕ) ↦ Real.pi / ↑h
```

<a id="def-fussarm-la"></a>
**`FUSSARM.la`** (line 58). `λ = 2 - 2 cos(ψ - θ)`.

```lean
def FUSSARM.la : ℕ → ℕ → ℝ :=
fun (h m : ℕ) ↦ 2 - 2 * Real.cos (FUSSARM.ps h - FUSSARM.th h m)
```

Uses: [`FUSSARM.ps`](VERIFY-DEFINITIONS-2.md#def-fussarm-ps), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-t"></a>
**`FUSSARM.T`** (line 60). `T_k = sin(kθ + φ)`, `k ∈ ℤ`.

```lean
def FUSSARM.T : ℕ → ℕ → ℤ → ℝ :=
fun (h m : ℕ) (k : ℤ) ↦ Real.sin (↑k * FUSSARM.th h m + FUSSARM.ph h m)
```

Uses: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-u"></a>
**`FUSSARM.U`** (line 62). `U_k = sin(kψ)`, `k ∈ ℤ`.

```lean
def FUSSARM.U : ℕ → ℤ → ℝ :=
fun (h : ℕ) (k : ℤ) ↦ Real.sin (↑k * FUSSARM.ps h)
```

Uses: [`FUSSARM.ps`](VERIFY-DEFINITIONS-2.md#def-fussarm-ps).

<a id="def-fussarm-bj"></a>
**`FUSSARM.Bj`** (line 64). `B_j = sin(θ + φ/2) sin(jθ) + j sin θ sin(φ/2) cos(jθ + φ)`.

```lean
def FUSSARM.Bj : ℕ → ℕ → ℕ → ℝ :=
fun (h m j : ℕ) ↦
  Real.sin (FUSSARM.th h m + FUSSARM.ph h m / 2) * Real.sin (↑j * FUSSARM.th h m) +
    ↑j * Real.sin (FUSSARM.th h m) * Real.sin (FUSSARM.ph h m / 2) * Real.cos (↑j * FUSSARM.th h m + FUSSARM.ph h m)
```

Uses: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-pj"></a>
**`FUSSARM.Pj`** (line 67). `P_j = (h/2) sin(jθ) + j sin φ cos(jθ + φ)`.

```lean
def FUSSARM.Pj : ℕ → ℕ → ℕ → ℝ :=
fun (h m j : ℕ) ↦
  ↑h / 2 * Real.sin (↑j * FUSSARM.th h m) +
    ↑j * Real.sin (FUSSARM.ph h m) * Real.cos (↑j * FUSSARM.th h m + FUSSARM.ph h m)
```

Uses: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-del"></a>
**`FUSSARM.del`** (line 69). `δ = cos ψ cos(φ/2) - cos(θ + φ/2)`.

```lean
def FUSSARM.del : ℕ → ℕ → ℝ :=
fun (h m : ℕ) ↦ Real.cos (FUSSARM.ps h) * Real.cos (FUSSARM.ph h m / 2) - Real.cos (FUSSARM.th h m + FUSSARM.ph h m / 2)
```

Uses: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`FUSSARM.ps`](VERIFY-DEFINITIONS-2.md#def-fussarm-ps), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-gg"></a>
**`FUSSARM.gg`** (line 71). `g = δ / cos(θ + φ/2)`.

```lean
def FUSSARM.gg : ℕ → ℕ → ℝ :=
fun (h m : ℕ) ↦ FUSSARM.del h m / Real.cos (FUSSARM.th h m + FUSSARM.ph h m / 2)
```

Uses: [`FUSSARM.del`](VERIFY-DEFINITIONS-2.md#def-fussarm-del), [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-car"></a>
**`FUSSARM.Car`** (line 79). The set `X` with the numbers `b_x` for the time `t` and the node `i`: the elements of `X` are places at times in `[t - h, t + 1]`; they are lifts of different and pairwise compatible labels, that is, `⟨d_x, l_y⟩ = 0` for all different `x, y ∈ X` with `t_x ≤ t_y` (two different places in a window of `h + 2` consecutive times are lifts of different labels); `b_x > 0`; and `l_(t-1,i) - l_(t+1,i) = ∑_(x ∈ X) b_x l_x`.

```lean
structure FUSSARM.Car {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (t : ℤ) (i : B) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) : Prop
number of parameters: 11
fields:
  FUSSARM.Car.plc : ∀ x ∈ X, FUSSPL.IsPl χ x
  FUSSARM.Car.win : ∀ x ∈ X, t - ↑χ.order ≤ x.1 ∧ x.1 ≤ t + 1
  FUSSARM.Car.cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → FANTRUNC.ip M (FUSSPL.dv χ x) (FUSSPL.lv χ y) = 0
  FUSSARM.Car.pos : ∀ x ∈ X, 0 < b x
  FUSSARM.Car.eq : FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i) = ∑ x ∈ X, b x • FUSSPL.lv χ x
constructor:
  FUSSARM.Car.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {t : ℤ} {i : B} {X : Finset (ℤ × B)} {b : ℤ × B → ℝ} (plc : ∀ x ∈ X, FUSSPL.IsPl χ x)
    (win : ∀ x ∈ X, t - ↑χ.order ≤ x.1 ∧ x.1 ≤ t + 1)
    (cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → FANTRUNC.ip M (FUSSPL.dv χ x) (FUSSPL.lv χ y) = 0)
    (pos : ∀ x ∈ X, 0 < b x) (eq : FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i) = ∑ x ∈ X, b x • FUSSPL.lv χ x) :
    FUSSARM.Car χ t i X b
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussarm-tx"></a>
**`FUSSARM.tx`** (line 89). `θ_x = k_x θ + φ`, `k_x = t - t_x`.

```lean
def FUSSARM.tx : {B : Type} → ℕ → ℕ → ℤ → ℤ × B → ℝ :=
fun {B : Type} (h m : ℕ) (t : ℤ) (x : ℤ × B) ↦ ↑(t - x.1) * FUSSARM.th h m + FUSSARM.ph h m
```

Uses: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-qx"></a>
**`FUSSARM.qx`** (line 92). `q_x = (sin θ / sin θ_x) b_x`.

```lean
def FUSSARM.qx : {B : Type} → ℕ → ℕ → ℤ → (ℤ × B → ℝ) → ℤ × B → ℝ :=
fun {B : Type} (h m : ℕ) (t : ℤ) (b : ℤ × B → ℝ) (x : ℤ × B) ↦
  Real.sin (FUSSARM.th h m) / Real.sin (FUSSARM.tx h m t x) * b x
```

Uses: [`FUSSARM.tx`](VERIFY-DEFINITIONS-2.md#def-fussarm-tx), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th).

<a id="def-fussarm-pij"></a>
**`FUSSARM.pij`** (line 95). `p_ij = cos θ Γ_ij - sin θ ∑_(x ∈ X) b_x cot θ_x ⟨d_(t,j), l_x⟩` (used for `j ∈ I_t`).

```lean
def FUSSARM.pij : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → Finset (ℤ × B) → (ℤ × B → ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) ↦
  Real.cos (FUSSARM.th χ.order m) * FUSSARM.Gam M i j -
    Real.sin (FUSSARM.th χ.order m) *
      ∑ x ∈ X, b x * Real.cot (FUSSARM.tx χ.order m t x) * FANTRUNC.ip M (FUSSPL.dv χ (t, j)) (FUSSPL.lv χ x)
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`FUSSARM.tx`](VERIFY-DEFINITIONS-2.md#def-fussarm-tx), [`FUSSARM.Gam`](VERIFY-DEFINITIONS-2.md#def-fussarm-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussarm-nent"></a>
**`FUSSARM.Nent`** (line 100). `N_ij = p_ij + ∑ q_x`, the sum over the `x ∈ X` with the node `j`; here `p_ij` counts as `0` for `j ∉ I_t`.

```lean
def FUSSARM.Nent : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → Finset (ℤ × B) → (ℤ × B → ℝ) → B → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) ↦
  (if FUSSPL.IsPl χ (t, j) then FUSSARM.pij χ m t X b i j else 0) + ∑ x ∈ X with x.2 = j, FUSSARM.qx χ.order m t b x
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSARM.pij`](VERIFY-DEFINITIONS-2.md#def-fussarm-pij), [`FUSSARM.qx`](VERIFY-DEFINITIONS-2.md#def-fussarm-qx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussarm-isnm"></a>
**`FUSSARM.IsNM`** (line 104). `N` is the matrix `(N_ij)`: for each node `i` and each `t` with `i ∈ I_(t-1)` the row `i` of `N` is given by the set `X` and the numbers `b_x` for `t` and `i`.

```lean
def FUSSARM.IsNM : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (N : Matrix B B ℝ) ↦
  ∀ (t : ℤ) (i : B),
    FUSSPL.IsPl χ (t - 1, i) →
      ∃ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ), FUSSARM.Car χ t i X b ∧ ∀ (j : B), N i j = FUSSARM.Nent χ m t X b i j
```

Uses: [`FUSSARM.Nent`](VERIFY-DEFINITIONS-2.md#def-fussarm-nent), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl).

<a id="def-fussarm-zp"></a>
**`FUSSARM.zp`** (line 108). multiplication by `ζ^n`, `ζ = exp(πi/(mh+2))`, on `V_ℂ = V ⊕ iV`; a vector of `V_ℂ` is the pair (real part, imaginary part).

```lean
def FUSSARM.zp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (n : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (ROTCM.rotL B (↑n * FUSSARM.ph χ.order m)) z
```

Uses: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fussarm-le"></a>
**`FUSSARM.le`** (line 112). the vectors of an arm: `l_(s, e_k)` for `k ≥ 1`, and `l_(s, e_0) = 0`.

```lean
def FUSSARM.le : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (ℕ → B) → ℤ → ℕ → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (e : ℕ → B) (s : ℤ) (k : ℕ) ↦
  if k = 0 then 0 else FUSSPL.lv χ (s, e k)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv).

## File `Library/Steps/Fussfan.lean`

<a id="def-fussfan-exch"></a>
**`FUSSFAN.exch`** (line 77). the exchange of the two colours.

```lean
def FUSSFAN.exch : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.Bicolouring cs :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  { colour := fun (i : B) ↦ !χ.colour i, comm := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fussfan-cpfmon"></a>
**`FUSSFAN.cpfMOn`** (line 86). the faces with all points in `Y`.

```lean
def FUSSFAN.cpfMOn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Submodule ℝ (B →₀ ℝ) → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  {t ∈ FUSS.cpfM cs χ m | ∀ v ∈ t, v.pt ∈ Y}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSS.cpfM`](VERIFY-DEFINITIONS-3.md#def-fuss-cpfm).

## File `Library/Steps/Fussi2poly.lean`

<a id="def-fussi2p-rayset"></a>
**`FUSSI2P.rayset`** (line 26). the set of the ray vectors of the two copies of the vertices of `CPF^(m)(W)` in `V ⊕ iV`.

```lean
def FUSSI2P.rayset : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)), a.vx ∈ F16.verts (P1OF.cpfL cs χ m) ∧ z = FUSSNP.rays χ m a}
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fussi2p-polyatrays"></a>
**`FUSSI2P.PolyAtRays`** (line 29). The fan `Φ` is polytopal, with all rays at one height.

```lean
def FUSSI2P.PolyAtRays : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  (∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
      FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f ∧
        ConvexOn ℝ Set.univ f ∧
          FUSSNP.StrictlyConvexOnFan (FUSSNP.rays χ m) Φ f ∧
            (∀ z ∈ FUSSI2P.rayset cs χ m, f z = 1) ∧
              (convexHull ℝ) (FUSSI2P.rayset cs χ m) = {z : (B →₀ ℝ) × (B →₀ ℝ) | f z ≤ 1}) ∧
    (FUSSI2P.rayset cs χ m).Finite ∧
      FUSSNP.IsFaceFan (FUSSNP.rays χ m) Φ ((convexHull ℝ) (FUSSI2P.rayset cs χ m)) ∧
        Set.extremePoints ℝ ((convexHull ℝ) (FUSSI2P.rayset cs χ m)) = FUSSI2P.rayset cs χ m ∧
          (∃ (N : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
              N.Finite ∧ FUSSNP.IsNormalFan (FUSSNP.rays χ m) Φ ((convexHull ℝ) N)) ∧
            ∃ (r : ℝ),
              0 < r ∧
                ∀ z ∈ FUSSI2P.rayset cs χ m,
                  ((F16.CoxeterMatrix.geometricForm M) z.1) z.1 + ((F16.CoxeterMatrix.geometricForm M) z.2) z.2 = r
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan), [`FUSSI2P.rayset`](VERIFY-DEFINITIONS-2.md#def-fussi2p-rayset), [`FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS.md#def-fussnp-isfacefan), [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan), [`FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS.md#def-fussnp-isnormalfan).

## File `Library/Steps/Fusslem.lean`

<a id="def-fusslem-fx"></a>
**`FUSSLEM.Fx`** (line 25). `Fix(x) ⊆ V`: the fixed vectors of `x`.

```lean
def FUSSLEM.Fx : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) x - 1).ker
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fusslem-ell"></a>
**`FUSSLEM.ell`** (line 29). `ℓ(x) = n - dim Fix(x)`, `n` the rank.

```lean
def FUSSLEM.ell : {B W : Type} → [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : W) ↦
  Fintype.card B - Module.finrank ℝ ↥(FUSSLEM.Fx cs x)
```

Uses: [`FUSSLEM.Fx`](VERIFY-DEFINITIONS-2.md#def-fusslem-fx).

<a id="def-fusslem-le"></a>
**`FUSSLEM.Le`** (line 32). `x ≼ v`: `ℓ(x) + ℓ(x⁻¹ v) = ℓ(v)`.

```lean
def FUSSLEM.Le : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → W → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x v : W) ↦
  FUSSLEM.ell cs x + FUSSLEM.ell cs (x⁻¹ * v) = FUSSLEM.ell cs v
```

Uses: [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell).

<a id="def-fusslem-perp"></a>
**`FUSSLEM.perp`** (line 35). the orthogonal complement in `V`.

```lean
def FUSSLEM.perp : {B : Type} → CoxeterMatrix B → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) :=
fun {B : Type} (M : CoxeterMatrix B) (U : Submodule ℝ (B →₀ ℝ)) ↦
  { carrier := {v : B →₀ ℝ | ∀ y ∈ U, ((F16.CoxeterMatrix.geometricForm M) v) y = 0}, add_mem' := ⋯, zero_mem' := ⋯,
    smul_mem' := ⋯ }
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-fusslem-gam"></a>
**`FUSSLEM.gam`** (line 44). the Coxeter element `γ = c_0 c_1` of the print.

```lean
def FUSSLEM.gam : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  χ.prod false * χ.prod true
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-fusslem-ll"></a>
**`FUSSLEM.LL`** (line 47). `L = mh + 2`.

```lean
def FUSSLEM.LL : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↑m * ↑χ.order + 2
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fusslem-sx"></a>
**`FUSSLEM.sx`** (line 50). the reflection `s_x` in `d_x`.

```lean
def FUSSLEM.sx : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  F16.rootRefl cs (FUSSPL.dv χ x)
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fusslem-islab"></a>
**`FUSSLEM.IsLab`** (line 57). a set of `m`-labels, given by the set `S` of all lifts of its members: `S` is a set of places and a union of orbits of `sh_m`.

```lean
def FUSSLEM.IsLab : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (S : Set (ℤ × B)) ↦
  ∀ x ∈ S, FUSSPL.IsPl χ x ∧ ∀ (k : ℤ), FUSSPL.shk χ st m k x ∈ S
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl).

<a id="def-fusslem-win"></a>
**`FUSSLEM.win`** (line 61). the lifts in the window `[s, s + L - 1]`.

```lean
def FUSSLEM.win : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → ℤ → Set (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (S : Set (ℤ × B)) (s : ℤ) ↦
  {x : ℤ × B | x ∈ S ∧ s ≤ x.1 ∧ x.1 ≤ s + FUSSLEM.LL χ m - 1}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSLEM.LL`](VERIFY-DEFINITIONS-2.md#def-fusslem-ll).

<a id="def-fusslem-compat"></a>
**`FUSSLEM.Compat`** (line 64). the `m`-labels of `S` are pairwise compatible: `⟨d_y, l_x⟩ = 0` for lifts `x`, `y` of two different `m`-labels with `0 ≤ t_x - t_y ≤ L - 1`.

```lean
def FUSSLEM.Compat : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (S : Set (ℤ × B)) ↦
  ∀ x ∈ S,
    ∀ y ∈ S,
      (∀ (k : ℤ), y ≠ FUSSPL.shk χ st m k x) →
        0 ≤ x.1 - y.1 →
          x.1 - y.1 ≤ FUSSLEM.LL χ m - 1 → ((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ y)) (FUSSPL.lv χ x) = 0
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSLEM.LL`](VERIFY-DEFINITIONS-2.md#def-fusslem-ll).

<a id="def-fusslem-slot"></a>
**`FUSSLEM.slot`** (line 69). `B_t`: the reflections `s_a` of the lifts `a ∈ S` at the time `t`; for the set of all places this is `𝒯_t`.

```lean
def FUSSLEM.slot : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (ℤ × B) → ℤ → Finset W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (S : Set (ℤ × B)) (t : ℤ) ↦
  ⋯.toFinset
```

Uses: [`FUSSLEM.sx`](VERIFY-DEFINITIONS-2.md#def-fusslem-sx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-fusslem-tt"></a>
**`FUSSLEM.TT`** (line 73). `𝒯_t`: the reflections `s_x` of the places `x` at the time `t`.

```lean
def FUSSLEM.TT : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → Finset W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (t : ℤ) ↦
  FUSSLEM.slot χ {x : ℤ × B | FUSSPL.IsPl χ x} t
```

Uses: [`FUSSLEM.slot`](VERIFY-DEFINITIONS-2.md#def-fusslem-slot), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl).

<a id="def-fusslem-vp"></a>
**`FUSSLEM.vp`** (line 76). `ϖ(X)`: the product of the elements of `X` (used only for sets of commuting elements).

```lean
def FUSSLEM.vp : {W : Type} → [Group W] → Finset W → W :=
fun {W : Type} [Group W] (X : Finset W) ↦ X.toList.prod
```

<a id="def-fusslem-dprod"></a>
**`FUSSLEM.dprod`** (line 79). `f(s + n - 1) ⋯ f(s + 1) f(s)`.

```lean
def FUSSLEM.dprod : {W : Type} → [Group W] → (ℤ → W) → ℤ → ℕ → W :=
fun {W : Type} [Group W] (f : ℤ → W) (s : ℤ) (x : ℕ) ↦ Nat.brecOn x (FUSSLEM.dprod._f f s)
```

<a id="def-fusslem-qs"></a>
**`FUSSLEM.qs`** (line 84). `q_s(B) = ϖ(B_(s+L-1)) ⋯ ϖ(B_(s+1)) ϖ(B_s)`.

```lean
def FUSSLEM.qs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → ℤ → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (S : Set (ℤ × B)) (s : ℤ) ↦
  FUSSLEM.dprod (fun (t : ℤ) ↦ FUSSLEM.vp (FUSSLEM.slot χ S t)) s (m * χ.order + 2)
```

Uses: [`FUSSLEM.slot`](VERIFY-DEFINITIONS-2.md#def-fusslem-slot), [`FUSSLEM.dprod`](VERIFY-DEFINITIONS-2.md#def-fusslem-dprod), [`FUSSLEM.vp`](VERIFY-DEFINITIONS-2.md#def-fusslem-vp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fusslem-thp"></a>
**`FUSSLEM.thP`** (line 90). the map `θ_p = R^j ∘ w`, `p = (j, w)`, `j ∈ ℤ`, on the vertices, `R` the rotation of the print: `R[x; y] = [x[-1]; -y]`.

```lean
def FUSSLEM.thP : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ × W → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℤ × W) ↦
  FUSSRAY.rotT χ m ((-p.1 % FUSSLEM.LL χ m).toNat, p.2)
```

Uses: [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSLEM.LL`](VERIFY-DEFINITIONS-2.md#def-fusslem-ll).

<a id="def-fusslem-zet"></a>
**`FUSSLEM.zet`** (line 94). `ζ = exp(πi/L)`.

```lean
def FUSSLEM.zet : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Complex.exp (↑Real.pi * Complex.I / (↑m * ↑χ.order + 2))
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fusslem-ap"></a>
**`FUSSLEM.AP`** (line 97). `A_p z = ζ^(2j) w z` on `V_ℂ = ℂ ⊗ V`, `p = (j, w)`.

```lean
def FUSSLEM.AP : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ℤ × W → ROTHOM.VC B →ₗ[ℂ] ROTHOM.VC B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℤ × W) ↦
  FUSSLEM.zet χ m ^ (2 * p.1) • LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2)
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSLEM.zet`](VERIFY-DEFINITIONS-2.md#def-fusslem-zet).

<a id="def-fusslem-rho1"></a>
**`FUSSLEM.rho1`** (line 101). `ρ_1(v) ∈ V_ℂ`; `ray χ m false v` is the pair (real part, imaginary part).

```lean
def FUSSLEM.rho1 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → ROTHOM.VC B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  (ROTHOM.thE B).symm (FUSSRAY.ray χ m false v)
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`ROTHOM.thE`](VERIFY-DEFINITIONS-3.md#def-rothom-the).

<a id="def-fusslem-ep"></a>
**`FUSSLEM.EP`** (line 104). `E = { z ∈ Y ⊗ ℂ : w z = exp(-2πi j/L) z for all (j, w) ∈ H }`.

```lean
def FUSSLEM.EP : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → ℕ → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  Submodule.baseChange ℂ Y ⊓
    ⨅ p ∈ H,
      Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2))
        (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑p.1) / (↑m * ↑χ.order + 2)))
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fusslem-labels"></a>
**`FUSSLEM.LABELS`** (line 183). There is exactly one map `i ↦ i*`.

```lean
def FUSSLEM.LABELS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∃! st : B → B, FUSSLEM.IsStar χ st) ∧
          (∀ (st : B → B),
              FUSSLEM.IsStar χ st →
                ∀ (S : Set (ℤ × B)),
                  FUSSLEM.IsLab χ st m S →
                    ∀ (s : ℤ),
                      (FUSSLEM.win χ m S s).Finite ∧ ∀ x ∈ S, ∃! k : ℤ, FUSSPL.shk χ st m k x ∈ FUSSLEM.win χ m S s) ∧
            ∀ (t : ℤ),
              (∀ r ∈ FUSSLEM.TT χ t, ∀ r' ∈ FUSSLEM.TT χ t, Commute r r') ∧
                ∀ (x x' : ℤ × B),
                  FUSSPL.IsPl χ x → FUSSPL.IsPl χ x' → x.1 = t → x'.1 = t → FUSSLEM.sx χ x = FUSSLEM.sx χ x' → x = x'
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSLEM.IsLab`](VERIFY-DEFINITIONS-2.md#def-fusslem-islab), [`FUSSLEM.sx`](VERIFY-DEFINITIONS-2.md#def-fusslem-sx), [`FUSSLEM.win`](VERIFY-DEFINITIONS-2.md#def-fusslem-win), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSLEM.TT`](VERIFY-DEFINITIONS-2.md#def-fusslem-tt).

<a id="def-fusslem-onetime"></a>
**`FUSSLEM.ONETIME`** (line 225). `ϖ(X) ≼ γ` and `ℓ(ϖ(X)) = |X|` for `X ⊆ 𝒯_t`.

```lean
def FUSSLEM.ONETIME : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (t : ℤ),
      ∀ X ⊆ FUSSLEM.TT χ t, FUSSLEM.Le cs (FUSSLEM.vp X) (FUSSLEM.gam χ) ∧ FUSSLEM.ell cs (FUSSLEM.vp X) = X.card
```

Uses: [`FUSSLEM.Le`](VERIFY-DEFINITIONS-2.md#def-fusslem-le), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSLEM.vp`](VERIFY-DEFINITIONS-2.md#def-fusslem-vp), [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSLEM.gam`](VERIFY-DEFINITIONS-2.md#def-fusslem-gam), [`FUSSLEM.TT`](VERIFY-DEFINITIONS-2.md#def-fusslem-tt).

## File `Library/Steps/Fusspl.lean`

<a id="def-fusspl-up"></a>
**`FUSSPL.up`** (line 36). `x[1] = (t + h, i*)`; `st` is `i ↦ i*`.

```lean
def FUSSPL.up : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → ℤ × B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) ↦
  (x.1 + ↑χ.order, st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-fusspl-cmp"></a>
**`FUSSPL.Cmp`** (line 44). for two different places `x`, `y` of the set with `t_x ≤ t_y`, `⟨d_x, l_y⟩ = 0`.

```lean
def FUSSPL.Cmp : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → Finset (ℤ × B) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (s : ℤ) (C : Finset (ℤ × B)) ↦
  (∀ x ∈ C, FUSSPL.IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + ↑m * ↑χ.order + 1) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → ((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ x)) (FUSSPL.lv χ y) = 0
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fussray.lean`

<a id="def-fussray-cpfmon"></a>
**`FUSSRAY.cpfmOn`** (line 38). The part of `CPF^(m)(W)` over a real subspace `Y` of `V`: the faces with all points in `Y`.

```lean
def FUSSRAY.cpfmOn : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Submodule ℝ (B →₀ ℝ) → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  {t ∈ P1OF.cpfL cs χ m | ∀ v ∈ t, v.pt ∈ Y}
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fussray-rott"></a>
**`FUSSRAY.rotT`** (line 42). The vertex map `R^j ∘ w`, for `p = (j, w)`.

```lean
def FUSSRAY.rotT : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℕ × W → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℕ × W) (v : FUSS.FussVtx B) ↦
  (R3EVEN.fuR χ m)^[p.1] (R3EVEN.fuAct cs p.2 v)
```

Uses: [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-fussray-eigs"></a>
**`FUSSRAY.eigS`** (line 46). The space of the `z ∈ Y ⊗ ℂ` with `w z = exp(2πi j/(mh + 2)) z` for all `(j, w) ∈ H`, as a real vector space.

```lean
def FUSSRAY.eigS : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Submodule ℝ (B →₀ ℝ) → Set (ℕ × W) → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℕ × W)) ↦
  Y.prod Y ⊓ ⨅ p ∈ H, (FUSSRAY.wL cs p.2 - ROTCM.rotL B (2 * Real.pi * ↑p.1 / (↑m * ↑χ.order + 2))).ker
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`FUSSRAY.wL`](VERIFY-DEFINITIONS.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Fusstorus.lean`

<a id="def-fusstorus-tor"></a>
**`FUSSTORUS.tor`** (line 19). The coordinates.

```lean
def FUSSTORUS.tor : {B : Type} → ((B →₀ ℝ) ≃ₗ[ℝ] ℝ × ℝ) → (B →₀ ℝ) × (B →₀ ℝ) → ℂ × ℂ :=
fun {B : Type} (f : (B →₀ ℝ) ≃ₗ[ℝ] ℝ × ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  have z₁ := { re := (f z.1).1, im := (f z.2).1 };
  have z₂ := { re := (f z.1).2, im := (f z.2).2 };
  (z₁ + Complex.I * z₂, (starRingEnd ℂ) (z₁ - Complex.I * z₂))
```

<a id="def-fusstorus-grp"></a>
**`FUSSTORUS.grp`** (line 26). the subgroup of the torus that is generated by `(exp iψ, exp iψ)` and `(exp iφ, exp -iφ)`.

```lean
def FUSSTORUS.grp : ℝ → ℝ → Subgroup (Circle × Circle) :=
fun (ψ φ : ℝ) ↦ Subgroup.closure {(Circle.exp ψ, Circle.exp ψ), (Circle.exp φ, Circle.exp (-φ))}
```

## File `Library/Steps/Hr.lean`

<a id="def-parkinghomology-cycles"></a>
**`ParkingHomology.Cycles`** (line 17). Cycles in one homogeneous chain group, viewed inside the ambient module.

```lean
@[reducible] def ParkingHomology.Cycles.{u_1, u_2} : {R : Type u_1} →
  {A : Type u_2} →
    [inst : Ring R] →
      [inst_1 : AddCommGroup A] → [inst_2 : _root_.Module R A] → (A →ₗ[R] A) → Submodule R A → Submodule R A :=
fun {R : Type u_1} {A : Type u_2} [Ring R] [AddCommGroup A] [_root_.Module R A] (d : A →ₗ[R] A)
    (chains : Submodule R A) ↦
  chains ⊓ d.ker
```

<a id="def-parkinghomology-boundaries"></a>
**`ParkingHomology.boundaries`** (line 21). The image of the incoming boundary inside the cycle module.

```lean
def ParkingHomology.boundaries.{u_1, u_2} : {R : Type u_1} →
  {A : Type u_2} →
    [inst : Ring R] →
      [inst_1 : AddCommGroup A] →
        [inst_2 : _root_.Module R A] →
          (d : A →ₗ[R] A) → (chains : Submodule R A) → Submodule R A → Submodule R ↥(ParkingHomology.Cycles d chains) :=
fun {R : Type u_1} {A : Type u_2} [Ring R] [AddCommGroup A] [_root_.Module R A] (d : A →ₗ[R] A)
    (chains incoming : Submodule R A) ↦
  Submodule.comap (ParkingHomology.Cycles d chains).subtype (Submodule.map d incoming)
```

Uses: [`ParkingHomology.Cycles`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-cycles).

<a id="def-parkinghomology-homology"></a>
**`ParkingHomology.Homology`** (line 26). Augmented homology in the degree belonging to the given chain group.

```lean
@[reducible] def ParkingHomology.Homology.{u_1, u_2} : {R : Type u_1} →
  {A : Type u_2} →
    [inst : Ring R] →
      [inst_1 : AddCommGroup A] →
        [inst_2 : _root_.Module R A] → (A →ₗ[R] A) → Submodule R A → Submodule R A → Type u_2 :=
fun {R : Type u_1} {A : Type u_2} [Ring R] [AddCommGroup A] [_root_.Module R A] (d : A →ₗ[R] A)
    (chains incoming : Submodule R A) ↦
  ↥(ParkingHomology.Cycles d chains) ⧸ ParkingHomology.boundaries d chains incoming
```

Uses: [`ParkingHomology.boundaries`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-boundaries), [`ParkingHomology.Cycles`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-cycles).

<a id="def-parkinghomology-classof"></a>
**`ParkingHomology.classOf`** (line 30). 

```lean
@[reducible] def ParkingHomology.classOf.{u_1, u_2} : {R : Type u_1} →
  {A : Type u_2} →
    [inst : Ring R] →
      [inst_1 : AddCommGroup A] →
        [inst_2 : _root_.Module R A] →
          (d : A →ₗ[R] A) →
            (chains incoming : Submodule R A) →
              ↥(ParkingHomology.Cycles d chains) →ₗ[R] ParkingHomology.Homology d chains incoming :=
fun {R : Type u_1} {A : Type u_2} [Ring R] [AddCommGroup A] [_root_.Module R A] (d : A →ₗ[R] A)
    (chains incoming : Submodule R A) ↦
  (ParkingHomology.boundaries d chains incoming).mkQ
```

Uses: [`ParkingHomology.boundaries`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-boundaries), [`ParkingHomology.Homology`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-homology), [`ParkingHomology.Cycles`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-cycles).

<a id="def-parkinghomology-inducedaction"></a>
**`ParkingHomology.InducedAction`** (line 60). An ambient action descends to the indicated map on homology.

```lean
def ParkingHomology.InducedAction.{u_1, u_2} : {R : Type u_1} →
  {A : Type u_2} →
    [inst : Ring R] →
      [inst_1 : AddCommGroup A] →
        [inst_2 : _root_.Module R A] →
          (d : A →ₗ[R] A) →
            (chains incoming : Submodule R A) →
              (A → A) → Module.End R (ParkingHomology.Homology d chains incoming) → Prop :=
fun {R : Type u_1} {A : Type u_2} [Ring R] [AddCommGroup A] [_root_.Module R A] (d : A →ₗ[R] A)
    (chains incoming : Submodule R A) (f : A → A) (F : Module.End R (ParkingHomology.Homology d chains incoming)) ↦
  ∀ (z : ↥(ParkingHomology.Cycles d chains)),
    ∃ (z' : ↥(ParkingHomology.Cycles d chains)),
      ↑z' = f ↑z ∧ F ((ParkingHomology.classOf d chains incoming) z) = (ParkingHomology.classOf d chains incoming) z'
```

Uses: [`ParkingHomology.boundaries`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-boundaries), [`ParkingHomology.Homology`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-homology), [`ParkingHomology.Cycles`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-cycles), [`ParkingHomology.classOf`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-classof).

## File `Library/Steps/Join3b.lean`

<a id="def-join3b-ac"></a>
**`JOIN3B.ac`** (line 32). The action of `g ∈ W` on `V`.

```lean
@[reducible] def JOIN3B.ac : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) (x : B →₀ ℝ) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) g) x
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-join3b-lam"></a>
**`JOIN3B.lam`** (line 39). `λ_b = Σ_J b_j ω_j - Σ_J' b_i ω_i` (Definition 1.4); `J` is the class of the colour `true`.

```lean
@[reducible] def JOIN3B.lam : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B →₀ ℝ) ↦
  E1.lamP χ true b
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`E1.lamP`](VERIFY-DEFINITIONS-2.md#def-e1-lamp).

<a id="def-join3b-face"></a>
**`JOIN3B.face`** (line 43). `[S, g] = {(b, g λ_b) : b ∈ S}`.

```lean
def JOIN3B.face : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) → W → Finset (F16.CPFVtx B) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (S : Finset (B →₀ ℝ)) (g : W) ↦
  Finset.image (fun (b : B →₀ ℝ) ↦ { root := b, pt := JOIN3B.ac cs g (JOIN3B.lam χ b) }) S
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`JOIN3B.ac`](VERIFY-DEFINITIONS-2.md#def-join3b-ac), [`JOIN3B.lam`](VERIFY-DEFINITIONS-2.md#def-join3b-lam).

<a id="def-join3b-cpf"></a>
**`JOIN3B.CPF`** (line 48). `CPF(W)` (Definition 1.5): the faces are the `[S, g]`, `S` a cluster face, `g ∈ W`.

```lean
def JOIN3B.CPF : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → [Finite W] → F16.Bicolouring cs → Finset (Finset (F16.CPFVtx B)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} [Finite W]
    (χ : F16.Bicolouring cs) ↦
  Finset.image (fun (p : Finset (B →₀ ℝ) × W) ↦ JOIN3B.face χ p.1 p.2) (F16.gammaC χ ×ˢ Finset.univ)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`JOIN3B.face`](VERIFY-DEFINITIONS-2.md#def-join3b-face), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac).

<a id="def-join3b-fl"></a>
**`JOIN3B.Fl`** (line 54). `F` on the labels: `F b = b` for `b = -α_j` with `j ∈ J`, and `F b = c_J' b` for the other labels.

```lean
def JOIN3B.Fl : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B →₀ ℝ) ↦
  if ∃ (j : B), χ.colour j = true ∧ b = -F16.simpleRoot j then b else JOIN3B.ac cs (χ.prod false) b
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`JOIN3B.ac`](VERIFY-DEFINITIONS-2.md#def-join3b-ac), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-join3b-fv"></a>
**`JOIN3B.Fv`** (line 59). `F` on the vertices: `F(-α_j, y) = (-α_j, y)` for `j ∈ J`, and `F(b, y) = (F b, -y)` for the other labels.

```lean
def JOIN3B.Fv : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : F16.CPFVtx B) ↦
  if ∃ (j : B), χ.colour j = true ∧ v.root = -F16.simpleRoot j then v else { root := JOIN3B.Fl χ v.root, pt := -v.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`JOIN3B.Fl`](VERIFY-DEFINITIONS-2.md#def-join3b-fl), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-join3b-fv-prime"></a>
**`JOIN3B.Fv'`** (line 67). `F'` on the vertices: the rule of `F` with the two classes exchanged.

```lean
def JOIN3B.Fv' : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : F16.CPFVtx B) ↦
  JOIN3B.Fv (P1C.swapC χ) v
```

Uses: [`JOIN3B.Fv`](VERIFY-DEFINITIONS-2.md#def-join3b-fv), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1C.swapC`](VERIFY-DEFINITIONS-3.md#def-p1c-swapc).

<a id="def-join3b-r0v"></a>
**`JOIN3B.R0v`** (line 70). `R_0 = F' ∘ F`.

```lean
def JOIN3B.R0v : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : F16.CPFVtx B) ↦
  JOIN3B.Fv' χ (JOIN3B.Fv χ v)
```

Uses: [`JOIN3B.Fv`](VERIFY-DEFINITIONS-2.md#def-join3b-fv), [`JOIN3B.Fv'`](VERIFY-DEFINITIONS-2.md#def-join3b-fv-prime), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-join3b-isfacet"></a>
**`JOIN3B.IsFacet`** (line 79). A facet of a complex: a face that lies in no other face.

```lean
def JOIN3B.IsFacet : {V : Type} → Finset (Finset V) → Finset V → Prop :=
fun {V : Type} (X : Finset (Finset V)) (A : Finset V) ↦ A ∈ X ∧ ∀ A' ∈ X, A ⊆ A' → A' = A
```

<a id="def-join3b-rrow"></a>
**`JOIN3B.Rrow`** (line 711). The orbit complex of `R_0^k ∘ w` on `CPF(W)`.

```lean
def JOIN3B.Rrow : (Q : F18.CoxFactor) → ℕ → Q.G → Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B))) :=
fun (Q : F18.CoxFactor) (k : ℕ) (w : Q.G) ↦
  F16.orbitC (JOIN3B.CPF Q.chi) fun (v : F16.CPFVtx Q.B) ↦ (JOIN3B.R0v Q.chi)^[k] (F16.act Q.cs w v)
```

Uses: [`JOIN3B.R0v`](VERIFY-DEFINITIONS-2.md#def-join3b-r0v), [`JOIN3B.CPF`](VERIFY-DEFINITIONS-2.md#def-join3b-cpf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc).

<a id="def-join3b-dfix"></a>
**`JOIN3B.dFix`** (line 715). `dim Fix(w)`.

```lean
def JOIN3B.dFix : (Q : F18.CoxFactor) → Q.G → ℕ :=
fun (Q : F18.CoxFactor) (w : Q.G) ↦
  Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation Q.cs) w - LinearMap.id).ker
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-join3b-dfixn"></a>
**`JOIN3B.dFixN`** (line 719). `dim Fix(-w)`.

```lean
def JOIN3B.dFixN : (Q : F18.CoxFactor) → Q.G → ℕ :=
fun (Q : F18.CoxFactor) (w : Q.G) ↦
  Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation Q.cs) w + LinearMap.id).ker
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-join3b-pure"></a>
**`JOIN3B.Pure`** (line 723). `X` is pure: all its facets have `dim X + 1` vertices.

```lean
def JOIN3B.Pure : {V : Type} → Finset (Finset V) → Prop :=
fun {V : Type} (X : Finset (Finset V)) ↦ ∀ (A : Finset V), JOIN3B.IsFacet X A → ↑A.card = F1.dim X + 1
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`JOIN3B.IsFacet`](VERIFY-DEFINITIONS-2.md#def-join3b-isfacet).

## File `Library/Steps/Join7a.lean`

<a id="def-join7a-hlgy"></a>
**`JOIN7A.Hlgy`** (line 27). Cycles modulo boundaries for `C → A → D`.

```lean
@[reducible] def JOIN7A.Hlgy : {K C A D : Type} →
  [inst : CommRing K] →
    [inst_1 : AddCommGroup C] →
      [inst_2 : _root_.Module K C] →
        [inst_3 : AddCommGroup A] →
          [inst_4 : _root_.Module K A] →
            [inst_5 : AddCommGroup D] → [inst_6 : _root_.Module K D] → (C →ₗ[K] A) → (A →ₗ[K] D) → Type :=
fun {K C A D : Type} [CommRing K] [AddCommGroup C] [_root_.Module K C] [AddCommGroup A] [_root_.Module K A]
    [AddCommGroup D] [_root_.Module K D] (b' : C →ₗ[K] A) (b : A →ₗ[K] D) ↦
  ↥b.ker ⧸ Submodule.comap b.ker.subtype b'.range
```

<a id="def-join7a-induced"></a>
**`JOIN7A.Induced`** (line 32). `U` is the map that the chain map `p` induces on homology: `U [z] = [p z]` for each cycle `z`.

```lean
def JOIN7A.Induced : {K C A D : Type} →
  [inst : CommRing K] →
    [inst_1 : AddCommGroup C] →
      [inst_2 : _root_.Module K C] →
        [inst_3 : AddCommGroup A] →
          [inst_4 : _root_.Module K A] →
            [inst_5 : AddCommGroup D] →
              [inst_6 : _root_.Module K D] →
                (b' : C →ₗ[K] A) → (b : A →ₗ[K] D) → (A →ₗ[K] A) → Module.End K (JOIN7A.Hlgy b' b) → Prop :=
fun {K C A D : Type} [CommRing K] [AddCommGroup C] [_root_.Module K C] [AddCommGroup A] [_root_.Module K A]
    [AddCommGroup D] [_root_.Module K D] (b' : C →ₗ[K] A) (b : A →ₗ[K] D) (p : A →ₗ[K] A)
    (U : Module.End K (JOIN7A.Hlgy b' b)) ↦
  ∀ (z : ↥b.ker), ∃ (z' : ↥b.ker), ↑z' = p ↑z ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z'
```

Uses: [`JOIN7A.Hlgy`](VERIFY-DEFINITIONS-2.md#def-join7a-hlgy).

<a id="def-join7a-hq"></a>
**`JOIN7A.HQ`** (line 37). Reduced rational homology of the complex `X` in degree `d`.

```lean
@[reducible] def JOIN7A.HQ : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℤ → Type :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) ↦
  JOIN7A.Hlgy (P7SMOD.bdQ X (d + 1) d) (P7SMOD.bdQ X d (d - 1))
```

Uses: [`JOIN7A.Hlgy`](VERIFY-DEFINITIONS-2.md#def-join7a-hlgy), [`P7SMOD.bdQ`](VERIFY-DEFINITIONS-3.md#def-p7smod-bdq), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-join7a-actsq"></a>
**`JOIN7A.ActsQ`** (line 41). `U` is the action of the vertex map `f` on `H~_d(X; ℚ)`.

```lean
def JOIN7A.ActsQ : {V : Type} →
  [inst : LinearOrder V] → (X : Finset (Finset V)) → (d : ℤ) → (V → V) → Module.End ℚ (JOIN7A.HQ X d) → Prop :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) (f : V → V) (U : Module.End ℚ (JOIN7A.HQ X d)) ↦
  JOIN7A.Induced (P7SMOD.bdQ X (d + 1) d) (P7SMOD.bdQ X d (d - 1)) (P7SMOD.pushQ X d f) U
```

Uses: [`JOIN7A.Induced`](VERIFY-DEFINITIONS-2.md#def-join7a-induced), [`JOIN7A.HQ`](VERIFY-DEFINITIONS-2.md#def-join7a-hq), [`P7SMOD.pushQ`](VERIFY-DEFINITIONS-3.md#def-p7smod-pushq), [`P7SMOD.bdQ`](VERIFY-DEFINITIONS-3.md#def-p7smod-bdq), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-join7a-actsz"></a>
**`JOIN7A.ActsZ`** (line 45). `U` is the action of the vertex map `f` on `H~_d(X; ℤ)`.

```lean
def JOIN7A.ActsZ : {V : Type} →
  [inst : LinearOrder V] → (X : Finset (Finset V)) → (d : ℤ) → (V → V) → Module.End ℤ (F1.homology X d) → Prop :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) (f : V → V) (U : Module.End ℤ (F1.homology X d)) ↦
  JOIN7A.Induced (F1.bd X (d + 1) d) (F1.bd X d (d - 1)) (P4THIV.pushC X d f) U
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`JOIN7A.Induced`](VERIFY-DEFINITIONS-2.md#def-join7a-induced), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`P4THIV.pushC`](VERIFY-DEFINITIONS-3.md#def-p4thiv-pushc), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-join7a-coactsz"></a>
**`JOIN7A.CoactsZ`** (line 49). `U` is the action `g · φ = φ ∘ g⁻¹` of the vertex map `g` on `H~^d(X; ℤ)`: `U [φ] = [φ']` with `φ' ∘ g = φ` on chains.

```lean
def JOIN7A.CoactsZ : {V : Type} →
  [inst : LinearOrder V] → (X : Finset (Finset V)) → (d : ℤ) → (V → V) → Module.End ℤ (F1.cohomology X d) → Prop :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) (g : V → V) (U : Module.End ℤ (F1.cohomology X d)) ↦
  ∀ (φ : ↥(F1.cobd X d (d + 1)).ker),
    ∃ (φ' : ↥(F1.cobd X d (d + 1)).ker),
      ↑φ' ∘ₗ P4THIV.pushC X d g = ↑φ ∧ U (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ'
```

Uses: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`P4THIV.pushC`](VERIFY-DEFINITIONS-3.md#def-p4thiv-pushc), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd).

<a id="def-join7a-chainson"></a>
**`JOIN7A.chainsOn`** (line 60). The chains of the parking complex `Σ` on its faces with `k` vertices.

```lean
@[reducible] def JOIN7A.chainsOn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Bool → ℕ → Submodule ℚ (Paper53.Chain B) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (positive : Bool) (k : ℕ) ↦
  Paper53.supportedChains ({S ∈ Paper53.parkingComplex cs χ m positive | Finset.card S = k})
```

Uses: [`Paper53.parkingComplex`](VERIFY-DEFINITIONS-3.md#def-paper53-parkingcomplex), [`Paper53.Face`](VERIFY-DEFINITIONS-3.md#def-paper53-face), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`Paper53.Chain`](VERIFY-DEFINITIONS-3.md#def-paper53-chain), [`Paper53.supportedChains`](VERIFY-DEFINITIONS-3.md#def-paper53-supportedchains).

<a id="def-join7a-hpark"></a>
**`JOIN7A.HPark`** (line 64). `H~_(n-1)(Σ; ℚ)`, with `Σ = CPF^(m)` (`positive = false`) or `Σ = CPF^(m),+` (`positive = true`): the cycles on the faces with `n` vertices modulo the boundaries of the chains on the faces with `n + 1` vertices.

```lean
@[reducible] def JOIN7A.HPark : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Bool → Type :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (positive : Bool) ↦
  ParkingHomology.Homology (Paper53.boundary cs χ m) (JOIN7A.chainsOn cs χ m positive (Fintype.card B))
    (JOIN7A.chainsOn cs χ m positive (Fintype.card B + 1))
```

Uses: [`Paper53.Face`](VERIFY-DEFINITIONS-3.md#def-paper53-face), [`ParkingHomology.Homology`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-homology), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`Paper53.boundary`](VERIFY-DEFINITIONS-3.md#def-paper53-boundary), [`Paper53.Chain`](VERIFY-DEFINITIONS-3.md#def-paper53-chain), [`JOIN7A.chainsOn`](VERIFY-DEFINITIONS-2.md#def-join7a-chainson).

<a id="def-join7a-dsig"></a>
**`JOIN7A.DSig`** (line 69). `D_Σ(C)`: the restriction face `D(C)` for `CPF^(m)`, the positive restriction face `D⁺(C) = H⁻¹ D'(HC)` for `CPF^(m),+`.

```lean
def JOIN7A.DSig : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              ℕ → ((B →₀ ℝ) × ℕ → ℕ) → ((B →₀ ℝ) × ℕ → ℕ) → Bool → Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (positive : Bool) (C : Finset ((B →₀ ℝ) × ℕ)) ↦
  if positive = true then P1BLK.Dpos χ m ρ' C else P1OF.Dset χ m ρ C
```

Uses: [`P1BLK.Dpos`](VERIFY-DEFINITIONS-3.md#def-p1blk-dpos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset).

<a id="def-join7a-blocksin"></a>
**`JOIN7A.blocksIn`** (line 73). The Coxeter blocks `B(C, zG) = {[f, zv] : D ⊆ f ⊆ C, v ∈ G}` of `Σ` (`C` a cluster of the family of `Σ`, `D = D_Σ(C)`, `G = W_{X_D}`), as sets of faces, whose base flat `z X_D` lies in `Y`.

```lean
def JOIN7A.blocksIn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              ℕ →
                ((B →₀ ℝ) × ℕ → ℕ) →
                  ((B →₀ ℝ) × ℕ → ℕ) → Bool → Submodule ℝ (B →₀ ℝ) → Set (Set (Finset (FUSS.FussVtx B))) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (positive : Bool) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  {S : Set (Finset (FUSS.FussVtx B)) |
    ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (z : W),
      P1OF.IsCl χ m C ∧
        (positive = true → ∀ a ∈ C, a.1 ∈ F16.positiveRoots cs) ∧
          S = PaperVII.RelativeAttachment.WallBlock cs χ (JOIN7A.DSig cs χ m ρ ρ' positive C) C z ∧
            Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) z)
                (P7DICT.xSpan χ (JOIN7A.DSig cs χ m ρ ρ' positive C)) ≤
              Y}
```

Uses: [`PaperVII.RelativeAttachment.WallBlock`](VERIFY-DEFINITIONS-3.md#def-papervii-relativeattachment-wallblock), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`JOIN7A.DSig`](VERIFY-DEFINITIONS-2.md#def-join7a-dsig), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`P7DICT.xSpan`](VERIFY-DEFINITIONS-3.md#def-p7dict-xspan), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-join7a-cor3-3"></a>
**`JOIN7A.Cor3_3`** (line 82). Corollary 3.3 of the earlier paper on parabolic geometry and homology (The character, block form).

```lean
def JOIN7A.Cor3_3 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
          P1OF.IsLabOrd cs χ m ρ →
            ∀ (ρ' : (B →₀ ℝ) × ℕ → ℕ),
              P1OF.IsLabOrd cs (P1T51B.swapC χ) m ρ' →
                ∀ (positive : Bool) (w : W),
                  ∃ (U : Module.End ℚ (JOIN7A.HPark cs χ m positive)),
                    ParkingHomology.InducedAction (Paper53.boundary cs χ m)
                        (JOIN7A.chainsOn cs χ m positive (Fintype.card B))
                        (JOIN7A.chainsOn cs χ m positive (Fintype.card B + 1)) (P1HOM.actCh cs w) U ∧
                      ↑((LinearMap.trace ℚ (JOIN7A.HPark cs χ m positive)) U) =
                        LinearMap.det ((F16.CoxeterSystem.geometricRepresentation cs) w) *
                          ↑(JOIN7A.blocksIn cs χ m ρ ρ' positive
                                ((F16.CoxeterSystem.geometricRepresentation cs) w - LinearMap.id).ker).ncard
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ParkingHomology.boundaries`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-boundaries), [`ParkingHomology.InducedAction`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-inducedaction), [`JOIN7A.blocksIn`](VERIFY-DEFINITIONS-2.md#def-join7a-blocksin), [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`P1HOM.actCh`](VERIFY-DEFINITIONS-3.md#def-p1hom-actch), [`Paper53.Face`](VERIFY-DEFINITIONS-3.md#def-paper53-face), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`ParkingHomology.Cycles`](VERIFY-DEFINITIONS-2.md#def-parkinghomology-cycles), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`JOIN7A.HPark`](VERIFY-DEFINITIONS-2.md#def-join7a-hpark), [`Paper53.boundary`](VERIFY-DEFINITIONS-3.md#def-paper53-boundary), [`Paper53.Chain`](VERIFY-DEFINITIONS-3.md#def-paper53-chain), [`JOIN7A.chainsOn`](VERIFY-DEFINITIONS-2.md#def-join7a-chainson).

<a id="def-join7a-cpf"></a>
**`JOIN7A.CPF`** (line 96). `CPF(W)`.

```lean
@[reducible] def JOIN7A.CPF : (Q : F18.CoxFactor) → Finset (Finset (F16.CPFVtx Q.B)) :=
fun (Q : F18.CoxFactor) ↦ F16.cpf Q.cs Q.chi
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-join7a-top"></a>
**`JOIN7A.top`** (line 99). The degree `n - 1`.

```lean
@[reducible] def JOIN7A.top : F18.CoxFactor → ℤ :=
fun (Q : F18.CoxFactor) ↦ ↑(Fintype.card Q.B) - 1
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-join7a-chit"></a>
**`JOIN7A.chit`** (line 102). `χ~(K(F, w))`, the empty face counted with `-1`.

```lean
@[reducible] def JOIN7A.chit : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℤ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G) ↦ PaperVII.reducedEuler (F16.Kfw Q.cs Q.chi F w)
```

Uses: [`PaperVII.reducedEuler`](VERIFY-DEFINITIONS-3.md#def-papervii-reducedeuler), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-join7a-nf"></a>
**`JOIN7A.NF`** (line 105). `N_F(w) = |χ~(K(F, w))|`.

```lean
@[reducible] def JOIN7A.NF : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℕ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G) ↦ PaperVII.sphereNumber Q F w
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`PaperVII.sphereNumber`](VERIFY-DEFINITIONS-3.md#def-papervii-spherenumber), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-join7a-prop5-3"></a>
**`JOIN7A.Prop5_3`** (line 108). Proposition 5.3 of the earlier paper on parabolic geometry and homology (The rotation).

```lean
def JOIN7A.Prop5_3 : Prop :=
∀ (Q : F18.CoxFactor),
  2 ≤ Fintype.card Q.B →
    ((∀ v ∈ F16.verts (JOIN7A.CPF Q), (F16.Rx Q.chi)^[Q.chi.order + 2] v = v) ∧
        ∀ (k : ℕ), 0 < k → k < Q.chi.order + 2 → ∃ v ∈ F16.verts (JOIN7A.CPF Q), (F16.Rx Q.chi)^[k] v ≠ v) ∧
      ((∀ (L : Submodule ℝ (Q.B →₀ ℝ)),
            (∃ v ∈ F16.verts (JOIN7A.CPF Q), L = ℝ ∙ v.pt) ↔ Module.finrank ℝ ↥L = 1 ∧ P2T1.IsFlat Q.cs L) ∧
          ∀ (L : Submodule ℝ (Q.B →₀ ℝ)),
            Module.finrank ℝ ↥L = 1 →
              P2T1.IsFlat Q.cs L →
                {u : F16.CPFVtx Q.B | u ∈ F16.verts (JOIN7A.CPF Q) ∧ u.pt ∈ L}.ncard = Q.chi.order + 2 ∧
                  ∃ v ∈ F16.verts (JOIN7A.CPF Q),
                    {u : F16.CPFVtx Q.B | u ∈ F16.verts (JOIN7A.CPF Q) ∧ u.pt ∈ L} =
                      {u : F16.CPFVtx Q.B | ∃ (k : ℕ), (F16.Rx Q.chi)^[k] v = u}) ∧
        ∀ (k : ℕ),
          0 < k →
            k < Q.chi.order + 2 →
              ((∀ v ∈ F16.verts (JOIN7A.CPF Q), (F16.Rx Q.chi)^[k] v ≠ v) ∧
                  ∀ s ∈ JOIN7A.CPF Q, s.Nonempty → Finset.image (F16.Rx Q.chi)^[k] s ≠ s) ∧
                ∃ (U : Module.End ℚ (JOIN7A.HQ (JOIN7A.CPF Q) (JOIN7A.top Q))),
                  JOIN7A.ActsQ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.Rx Q.chi)^[k] U ∧
                    (LinearMap.trace ℚ (JOIN7A.HQ (JOIN7A.CPF Q) (JOIN7A.top Q))) U = (-1) ^ Fintype.card Q.B
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`JOIN7A.HQ`](VERIFY-DEFINITIONS-2.md#def-join7a-hq), [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`JOIN7A.CPF`](VERIFY-DEFINITIONS-2.md#def-join7a-cpf), [`P7SMOD.bdQ`](VERIFY-DEFINITIONS-3.md#def-p7smod-bdq), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`JOIN7A.ActsQ`](VERIFY-DEFINITIONS-2.md#def-join7a-actsq), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`JOIN7A.top`](VERIFY-DEFINITIONS-2.md#def-join7a-top), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-join7a-cor5-8"></a>
**`JOIN7A.Cor5_8`** (line 125). 

```lean
def JOIN7A.Cor5_8 : Prop :=
∀ (Q : F18.CoxFactor),
  2 ≤ Fintype.card Q.B →
    ∀ (F : F16.Refl) (w : Q.G),
      let Y := PaperVII.fixedSquare Q w;
      let d := Module.finrank ℝ ↥Y;
      let X := PaperVII.parkingOn Q Y;
      have g := F16.Tmap Q.chi F w;
      ((∀ s ∈ X, Finset.image g s ∈ X) ∧ ∀ v ∈ F16.verts X, g (g v) = v) ∧
        (∃ (G : Module.End ℤ (F1.homology X (↑d - 1))),
            JOIN7A.ActsZ X (↑d - 1) g G ∧
              ↑(JOIN7A.NF Q F w) =
                (↑Q.chi.order + 1) ^ d -
                  2 * ↑(Module.finrank (ZMod 2) ↥(LinearMap.baseChange (ZMod 2) (G - LinearMap.id)).range)) ∧
          (w ^ 2 = 1 → Y = ⊤ ∧ d = Fintype.card Q.B ∧ X = JOIN7A.CPF Q)
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`PaperVII.parkingOn`](VERIFY-DEFINITIONS-3.md#def-papervii-parkingon), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`JOIN7A.CPF`](VERIFY-DEFINITIONS-2.md#def-join7a-cpf), [`JOIN7A.NF`](VERIFY-DEFINITIONS-2.md#def-join7a-nf), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`JOIN7A.ActsZ`](VERIFY-DEFINITIONS-2.md#def-join7a-actsz), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`PaperVII.fixedSquare`](VERIFY-DEFINITIONS-3.md#def-papervii-fixedsquare), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-join7a-prop5-10"></a>
**`JOIN7A.Prop5_10`** (line 139). Proposition 5.10 of the earlier paper on parabolic geometry and homology (One vanishing trace).

```lean
def JOIN7A.Prop5_10 : Prop :=
∀ (Q : F18.CoxFactor),
  2 ≤ Fintype.card Q.B →
    ∀ (w : Q.G),
      ∃ (R : Module.End ℚ (JOIN7A.HQ (JOIN7A.CPF Q) (JOIN7A.top Q))) (T :
        Module.End ℚ (JOIN7A.HQ (JOIN7A.CPF Q) (JOIN7A.top Q))),
        JOIN7A.ActsQ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.Rx Q.chi) R ∧
          JOIN7A.ActsQ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.act Q.cs w ∘ F16.Fx Q.chi F16.Refl.S) T ∧
            ∃ (hT :
              ∀ x ∈ Module.End.eigenspace (LinearMap.baseChange ℂ R) ((-1) ^ (Fintype.card Q.B + 1)),
                (LinearMap.baseChange ℂ T) x ∈
                  Module.End.eigenspace (LinearMap.baseChange ℂ R) ((-1) ^ (Fintype.card Q.B + 1))),
              JOIN7A.NF Q F16.Refl.S w = JOIN7A.NF Q F16.Refl.SR w ↔
                (LinearMap.trace ℂ ↥(Module.End.eigenspace (LinearMap.baseChange ℂ R) ((-1) ^ (Fintype.card Q.B + 1))))
                    ((LinearMap.baseChange ℂ T).restrict hT) =
                  0
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`JOIN7A.HQ`](VERIFY-DEFINITIONS-2.md#def-join7a-hq), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`JOIN7A.CPF`](VERIFY-DEFINITIONS-2.md#def-join7a-cpf), [`P7SMOD.bdQ`](VERIFY-DEFINITIONS-3.md#def-p7smod-bdq), [`JOIN7A.NF`](VERIFY-DEFINITIONS-2.md#def-join7a-nf), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`JOIN7A.ActsQ`](VERIFY-DEFINITIONS-2.md#def-join7a-actsq), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`JOIN7A.top`](VERIFY-DEFINITIONS-2.md#def-join7a-top), [`F16.Fx`](VERIFY-DEFINITIONS.md#def-f16-fx).

<a id="def-join7a-thm5-11"></a>
**`JOIN7A.Thm5_11`** (line 147). Theorem 5.11 of the earlier paper on parabolic geometry and homology.

```lean
def JOIN7A.Thm5_11 : Prop :=
∀ (Q : F18.CoxFactor),
  (2 ≤ Fintype.card Q.B →
      ∃ (Θ : F1.cohomology (JOIN7A.CPF Q) (JOIN7A.top Q) ≃ₗ[ℤ] F1.homology (JOIN7A.CPF Q) (JOIN7A.top Q)),
        ∀ (u : Q.G),
          ∃ (A : Module.End ℤ (F1.cohomology (JOIN7A.CPF Q) (JOIN7A.top Q))) (E :
            Module.End ℤ (F1.homology (JOIN7A.CPF Q) (JOIN7A.top Q))),
            JOIN7A.CoactsZ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.act Q.cs u ∘ F16.Fx Q.chi F16.Refl.SR) A ∧
              JOIN7A.ActsZ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.act Q.cs u ∘ F16.Fx Q.chi F16.Refl.S) E ∧
                ∀ (x : F1.cohomology (JOIN7A.CPF Q) (JOIN7A.top Q)), E (Θ x) = (-1) ^ Fintype.card Q.B • Θ (A x)) ∧
    ∀ (w : Q.G),
      JOIN7A.NF Q F16.Refl.S w = JOIN7A.NF Q F16.Refl.SR w ∧
        JOIN7A.chit Q F16.Refl.S w = (-1) ^ Fintype.card Q.B * JOIN7A.chit Q F16.Refl.SR w
```

Uses: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`JOIN7A.CPF`](VERIFY-DEFINITIONS-2.md#def-join7a-cpf), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`JOIN7A.NF`](VERIFY-DEFINITIONS-2.md#def-join7a-nf), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`JOIN7A.ActsZ`](VERIFY-DEFINITIONS-2.md#def-join7a-actsz), [`JOIN7A.CoactsZ`](VERIFY-DEFINITIONS-2.md#def-join7a-coactsz), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`JOIN7A.top`](VERIFY-DEFINITIONS-2.md#def-join7a-top), [`F16.Fx`](VERIFY-DEFINITIONS.md#def-f16-fx), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`JOIN7A.chit`](VERIFY-DEFINITIONS-2.md#def-join7a-chit), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-join7a-prop5-12"></a>
**`JOIN7A.Prop5_12`** (line 157). Proposition 5.12 of the earlier paper on parabolic geometry and homology (The two modules).

```lean
def JOIN7A.Prop5_12 : Prop :=
∀ (Q : F18.CoxFactor),
  2 ≤ Fintype.card Q.B →
    ∃ (ρ : Representation ℚ Q.G (JOIN7A.HQ (JOIN7A.CPF Q) (JOIN7A.top Q))) (R :
      Module.End ℚ (JOIN7A.HQ (JOIN7A.CPF Q) (JOIN7A.top Q))) (S :
      Module.End ℚ (JOIN7A.HQ (JOIN7A.CPF Q) (JOIN7A.top Q))),
      ((∀ (w : Q.G), JOIN7A.ActsQ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.act Q.cs w) (ρ w)) ∧
          JOIN7A.ActsQ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.Rx Q.chi) R ∧
            JOIN7A.ActsQ (JOIN7A.CPF Q) (JOIN7A.top Q) (F16.Fx Q.chi F16.Refl.S) S) ∧
        let U := Module.End.eigenspace (LinearMap.baseChange ℂ R) ((-1) ^ (Fintype.card Q.B + 1));
        let Up := (LinearMap.baseChange ℂ S - LinearMap.id).ker ⊓ U;
        let Um := (LinearMap.baseChange ℂ S + LinearMap.id).ker ⊓ U;
        ∃ (r : Representation ℂ Q.G ↥U) (rp : Representation ℂ Q.G ↥Up) (rm : Representation ℂ Q.G ↥Um),
          ((∀ (w : Q.G) (x : ↥U), ↑((r w) x) = (LinearMap.baseChange ℂ (ρ w)) ↑x) ∧
              (∀ (w : Q.G) (x : ↥Up), ↑((rp w) x) = (LinearMap.baseChange ℂ (ρ w)) ↑x) ∧
                ∀ (w : Q.G) (x : ↥Um), ↑((rm w) x) = (LinearMap.baseChange ℂ (ρ w)) ↑x) ∧
            (Up ⊔ Um = U ∧ Up ⊓ Um = ⊥) ∧
              (∃ (hS : ∀ (w : Q.G), ∀ x ∈ U, (LinearMap.baseChange ℂ (ρ w * S)) x ∈ U),
                  ∀ (w : Q.G),
                    (LinearMap.trace ℂ ↥U) ((LinearMap.baseChange ℂ (ρ w * S)).restrict ⋯) =
                      rp.character w - rm.character w) ∧
                ((∀ (w : Q.G), JOIN7A.NF Q F16.Refl.S w = JOIN7A.NF Q F16.Refl.SR w) ↔
                  Nonempty (rp.asModule ≃ₗ[MonoidAlgebra ℂ Q.G] rm.asModule))
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`JOIN7A.HQ`](VERIFY-DEFINITIONS-2.md#def-join7a-hq), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`JOIN7A.CPF`](VERIFY-DEFINITIONS-2.md#def-join7a-cpf), [`P7SMOD.bdQ`](VERIFY-DEFINITIONS-3.md#def-p7smod-bdq), [`JOIN7A.NF`](VERIFY-DEFINITIONS-2.md#def-join7a-nf), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`JOIN7A.ActsQ`](VERIFY-DEFINITIONS-2.md#def-join7a-actsq), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`JOIN7A.top`](VERIFY-DEFINITIONS-2.md#def-join7a-top), [`F16.Fx`](VERIFY-DEFINITIONS.md#def-f16-fx).

<a id="def-join7a-bridge"></a>
**`JOIN7A.Bridge`** (line 179). `F_K` fixes the vertices `(-α_i, y)`, `i ∈ K`, and sends every other vertex `(a, y)` to `(c_{K'} a, -y)`; and `R = S ∘ SR`.

```lean
def JOIN7A.Bridge : Prop :=
(∀ (Q : F18.CoxFactor),
    ∀ v ∈ F16.verts (JOIN7A.CPF Q),
      (∀ (F : F16.Refl),
          F16.Fx Q.chi F v =
            if ∃ (i : Q.B), Q.chi.colour i = P7REFL.fixCls F ∧ v.root = -F16.simpleRoot i then v
            else
              { root := ((F16.CoxeterSystem.geometricRepresentation Q.cs) (Q.chi.prod !P7REFL.fixCls F)) v.root,
                pt := -v.pt }) ∧
        F16.Rx Q.chi v = F16.Fx Q.chi F16.Refl.S (F16.Fx Q.chi F16.Refl.SR v)) ∧
  (∀ (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G),
      JOIN7A.NF Q F w = Module.finrank ℤ (F1.homology (F16.Kfw Q.cs Q.chi F w) (F1.dim (F16.Kfw Q.cs Q.chi F w))) ∧
        ↑(JOIN7A.NF Q F w) = SG3N.NF Q F w) ∧
    ∀ (K C A D : Type) [inst : CommRing K] [inst_1 : AddCommGroup C] [inst_2 : _root_.Module K C]
      [inst_3 : AddCommGroup A] [inst_4 : _root_.Module K A] [inst_5 : AddCommGroup D] [inst_6 : _root_.Module K D]
      (b' : C →ₗ[K] A) (b : A →ₗ[K] D) (p : A →ₗ[K] A) (U U' : Module.End K (JOIN7A.Hlgy b' b)),
      JOIN7A.Induced b' b p U → JOIN7A.Induced b' b p U' → U = U'
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`JOIN7A.Induced`](VERIFY-DEFINITIONS-2.md#def-join7a-induced), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`JOIN7A.Hlgy`](VERIFY-DEFINITIONS-2.md#def-join7a-hlgy), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`JOIN7A.CPF`](VERIFY-DEFINITIONS-2.md#def-join7a-cpf), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`JOIN7A.NF`](VERIFY-DEFINITIONS-2.md#def-join7a-nf), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`P7REFL.fixCls`](VERIFY-DEFINITIONS-3.md#def-p7refl-fixcls), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F16.Fx`](VERIFY-DEFINITIONS.md#def-f16-fx), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`SG3N.NF`](VERIFY-DEFINITIONS-3.md#def-sg3n-nf), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

## File `Library/Steps/L80sgn.lean`

<a id="def-l80s-spherenumberseq"></a>
**`L80S.SphereNumbersEq`** (line 16). the top reduced homology groups over `ℤ` of `K(S, w)` and `K(SR, w)` (each in the degree of the dimension of the complex) are free and finitely generated, and they have the same rank.

```lean
def L80S.SphereNumbersEq : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → W → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (w : W) ↦
  (Module.Free ℤ (F1.homology (F16.Kfw cs χ F16.Refl.S w) (F1.dim (F16.Kfw cs χ F16.Refl.S w))) ∧
      Module.Finite ℤ (F1.homology (F16.Kfw cs χ F16.Refl.S w) (F1.dim (F16.Kfw cs χ F16.Refl.S w)))) ∧
    (Module.Free ℤ (F1.homology (F16.Kfw cs χ F16.Refl.SR w) (F1.dim (F16.Kfw cs χ F16.Refl.SR w))) ∧
        Module.Finite ℤ (F1.homology (F16.Kfw cs χ F16.Refl.SR w) (F1.dim (F16.Kfw cs χ F16.Refl.SR w)))) ∧
      Module.finrank ℤ (F1.homology (F16.Kfw cs χ F16.Refl.S w) (F1.dim (F16.Kfw cs χ F16.Refl.S w))) =
        Module.finrank ℤ (F1.homology (F16.Kfw cs χ F16.Refl.SR w) (F1.dim (F16.Kfw cs χ F16.Refl.SR w)))
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

## File `Library/Steps/L85cyc.lean`

<a id="def-l85cyc-blocks"></a>
**`L85Cyc.Blocks`** (line 24). The components of a coloured Coxeter system `(W, cs, χ)`, sorted by their models.

```lean
structure L85Cyc.Blocks {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) :
  Type 1
number of parameters: 6
fields:
  L85Cyc.Blocks.A : Type
  L85Cyc.Blocks.finA : Fintype self.A
  L85Cyc.Blocks.decA : DecidableEq self.A
  L85Cyc.Blocks.J : self.A → Type
  L85Cyc.Blocks.finJ : (a : self.A) → Fintype (self.J a)
  L85Cyc.Blocks.decJ : (a : self.A) → DecidableEq (self.J a)
  L85Cyc.Blocks.Q : self.A → F18.CoxFactor
  L85Cyc.Blocks.e : (a : self.A) → self.J a → (self.Q a).B → B
  L85Cyc.Blocks.mat : ∀ (a : self.A) (k : self.J a) (i i' : (self.Q a).B),
      (self.Q a).M.M i i' = M.M (self.e a k i) (self.e a k i')
  L85Cyc.Blocks.col : ∀ (a : self.A) (k : self.J a) (i : (self.Q a).B),
      (self.Q a).chi.colour i = χ.colour (self.e a k i)
  L85Cyc.Blocks.inj : ∀ (a : self.A) (k : self.J a) (i : (self.Q a).B) (a' : self.A) (k' : self.J a')
      (i' : (self.Q a').B), self.e a k i = self.e a' k' i' → ⟨a, ⟨k, i⟩⟩ = ⟨a', ⟨k', i'⟩⟩
  L85Cyc.Blocks.cross : ∀ (a : self.A) (k : self.J a) (i : (self.Q a).B) (a' : self.A) (k' : self.J a')
      (i' : (self.Q a').B), ⟨a, k⟩ ≠ ⟨a', k'⟩ → M.M (self.e a k i) (self.e a' k' i') = 2
  L85Cyc.Blocks.cov : ∀ (b : B), ∃ (a : self.A) (k : self.J a) (i : (self.Q a).B), self.e a k i = b
constructor:
  L85Cyc.Blocks.mk {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    (A : Type) [finA : Fintype A] [decA : DecidableEq A] (J : A → Type) [finJ : (a : A) → Fintype (J a)]
    [decJ : (a : A) → DecidableEq (J a)] (Q : A → F18.CoxFactor) (e : (a : A) → J a → (Q a).B → B)
    (mat : ∀ (a : A) (k : J a) (i i' : (Q a).B), (Q a).M.M i i' = M.M (e a k i) (e a k i'))
    (col : ∀ (a : A) (k : J a) (i : (Q a).B), (Q a).chi.colour i = χ.colour (e a k i))
    (inj :
      ∀ (a : A) (k : J a) (i : (Q a).B) (a' : A) (k' : J a') (i' : (Q a').B),
        e a k i = e a' k' i' → ⟨a, ⟨k, i⟩⟩ = ⟨a', ⟨k', i'⟩⟩)
    (cross :
      ∀ (a : A) (k : J a) (i : (Q a).B) (a' : A) (k' : J a') (i' : (Q a').B),
        ⟨a, k⟩ ≠ ⟨a', k'⟩ → M.M (e a k i) (e a' k' i') = 2)
    (cov : ∀ (b : B), ∃ (a : A) (k : J a) (i : (Q a).B), e a k i = b) : L85Cyc.Blocks cs χ
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-l85cyc-blocks-emb"></a>
**`L85Cyc.Blocks.emb`** (line 49). the vertex of `CPF(W)` that the vertex `v` of `CPF(Q a)` is in the component `(a, k)`.

```lean
def L85Cyc.Blocks.emb : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} →
        {χ : F16.Bicolouring cs} → (D : L85Cyc.Blocks cs χ) → (a : D.A) → D.J a → F16.CPFVtx (D.Q a).B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    (D : L85Cyc.Blocks cs χ) (a : D.A) (k : D.J a) (v : F16.CPFVtx (D.Q a).B) ↦
  { root := Finsupp.mapDomain (D.e a k) v.root, pt := Finsupp.mapDomain (D.e a k) v.pt }
```

Uses: [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/L85real.lean`

<a id="def-l85real-pureshellable"></a>
**`L85REAL.PureShellable`** (line 27). `K` is pure, shellable and Cohen-Macaulay over `ℤ`, and its dimension is `d`.

```lean
def L85REAL.PureShellable : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℤ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℤ) ↦
  F1.IsPure K ∧ SHL.Shellable K ∧ F1.IsCM K ∧ F1.dim K = d
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable).

<a id="def-l85real-fixs"></a>
**`L85REAL.fixS`** (line 30). `Fix(ε w)`: the points `x` of `V` with `ε • w x = x`.

```lean
def L85REAL.fixS : (Q : F18.CoxFactor) → ℝ → Q.G → Submodule ℝ (Q.B →₀ ℝ) :=
fun (Q : F18.CoxFactor) (ε : ℝ) (w : Q.G) ↦ (ε • (F16.CoxeterSystem.geometricRepresentation Q.cs) w - LinearMap.id).ker
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/Steps/L90sph.lean`

<a id="def-l90sph-kap"></a>
**`L90SPH.kap`** (line 20). `κ(w) = dim ker(w² - 1)`, in the reflection representation of the group.

```lean
def L90SPH.kap : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-l90sph-xiact"></a>
**`L90SPH.xiAct`** (line 24). `g` on a vertex of the doubled complex: `g` acts on the vertex of `CPF(W)` and keeps the copy.

```lean
def L90SPH.xiAct : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → F74.XiVtx B → F74.XiVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g : W) (v : F74.XiVtx B) ↦
  { half := v.half, vtx := F16.act cs g v.vtx }
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act).

<a id="def-l90sph-xiatomact"></a>
**`L90SPH.xiAtomAct`** (line 27). `g` on an atom (a set of vertices): the image.

```lean
def L90SPH.xiAtomAct : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → W → F16.AtomOf (F74.XiVtx B) → F16.AtomOf (F74.XiVtx B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g : W) (A : F16.AtomOf (F74.XiVtx B)) ↦
  { val := Finset.image (L90SPH.xiAct cs g) A.val }
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`L90SPH.xiAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-xiact), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx).

<a id="def-l90sph-cact"></a>
**`L90SPH.cAct`** (line 30). `g` on `V + iV`: `g` on the real and on the imaginary part.

```lean
def L90SPH.cAct : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) g).prodMap ((F16.CoxeterSystem.geometricRepresentation cs) g)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-l90sph-cform"></a>
**`L90SPH.cForm`** (line 34). The invariant positive definite form of `V + iV`: `(x + iy, x' + iy') = (x, x') + (y, y')`.

```lean
def L90SPH.cForm : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ((F16.CoxeterMatrix.geometricForm M) z.1) z'.1 + ((F16.CoxeterMatrix.geometricForm M) z.2) z'.2
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-l90sph-rowat"></a>
**`L90SPH.RowAt`** (line 55). One row, explicitly.

```lean
def L90SPH.RowAt : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → W → Finset (Finset (F16.AtomOf (F74.XiVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W)
    (Δ : Finset (Finset (F16.AtomOf (F74.XiVtx B)))) ↦
  (F74.IsCompleteFan (F74.fixSigma cs w) (F74.orbitSum (F74.xiRay χ k)) Δ ∧
      F1.IsHomologySphere Δ (↑(L90SPH.kap cs w) - 1)) ∧
    (Disjoint (F74.halfAtoms Δ false) (F74.halfAtoms Δ true) ∧
        F74.halfAtoms Δ false ∪ F74.halfAtoms Δ true = F16.verts Δ ∧
          (∀ (b : Bool),
              F1.induced Δ (F74.halfAtoms Δ b) =
                Finset.image (Finset.map (F74.RowIso.atomEmb b))
                  (F16.Kfw cs χ (if b = true then F16.Refl.SR else F16.Refl.S) w)) ∧
            ∀ (b : Bool) (g : W) (A : F16.AtomOf (F16.CPFVtx B)),
              (F74.RowIso.atomEmb b) (P6KCONJ.atomAct cs g A) = L90SPH.xiAtomAct cs g ((F74.RowIso.atomEmb b) A)) ∧
      ((∀ (A : F16.AtomOf (F74.XiVtx B)), L90SPH.xiAtomAct cs 1 A = A) ∧
          (∀ (g g' : W) (A : F16.AtomOf (F74.XiVtx B)),
              L90SPH.xiAtomAct cs (g * g') A = L90SPH.xiAtomAct cs g (L90SPH.xiAtomAct cs g' A)) ∧
            (∀ (g : W) (A : F16.AtomOf (F74.XiVtx B)),
                F74.orbitSum (F74.xiRay χ k) (L90SPH.xiAtomAct cs g A) =
                  (L90SPH.cAct cs g) (F74.orbitSum (F74.xiRay χ k) A)) ∧
              ∀ g ∈ Subgroup.centralizer {w},
                Finset.image (Finset.image (L90SPH.xiAtomAct cs g)) Δ = Δ ∧
                  ∀ (b : Bool), Finset.image (L90SPH.xiAtomAct cs g) (F74.halfAtoms Δ b) = F74.halfAtoms Δ b) ∧
        ∃ (L : ↥(F74.fixSigma cs w) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (L90SPH.kap cs w))) (θ :
          ↥(Subgroup.centralizer {w}) →*
            EuclideanSpace ℝ (Fin (L90SPH.kap cs w)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (L90SPH.kap cs w)))
          (e : ↑(P5C511S.Realization Δ) ≃ₜ ↑(Metric.sphere 0 1)),
          (∀ (z z' : ↥(F74.fixSigma cs w)), inner ℝ (L z) (L z') = L90SPH.cForm M ↑z ↑z') ∧
            FANSPHERE.IsRadial (F74.orbitSum (F74.xiRay χ k)) Δ L e ∧
              (∀ c ∈ Δ,
                  ∀ (t : ↑(P5C511S.Realization Δ)),
                    (∀ A ∉ c, ↑t A = 0) ↔
                      ∃ (z : ↥(F74.fixSigma cs w)), ↑z ∈ F74.coneOf (F74.orbitSum (F74.xiRay χ k)) c ∧ ↑(e t) = L z) ∧
                (∀ (g : ↥(Subgroup.centralizer {w})) (z : ↥(F74.fixSigma cs w)),
                    ∃ (h : (L90SPH.cAct cs ↑g) ↑z ∈ F74.fixSigma cs w), (θ g) (L z) = L ⟨(L90SPH.cAct cs ↑g) ↑z, h⟩) ∧
                  ∀ (g : ↥(Subgroup.centralizer {w})) (t : ↑(P5C511S.Realization Δ)),
                    ∃ (h :
                      (fun (A : F16.AtomOf (F74.XiVtx B)) ↦ ↑t (L90SPH.xiAtomAct cs (↑g)⁻¹ A)) ∈ P5C511S.Realization Δ),
                      ↑(e ⟨fun (A : F16.AtomOf (F74.XiVtx B)) ↦ ↑t (L90SPH.xiAtomAct cs (↑g)⁻¹ A), h⟩) = (θ g) ↑(e t)
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FANSPHERE.IsRadial`](VERIFY-DEFINITIONS-2.md#def-fansphere-isradial), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.fixSigma`](VERIFY-DEFINITIONS-2.md#def-f74-fixsigma), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F1.IsHomologySphere`](VERIFY-DEFINITIONS-2.md#def-f1-ishomologysphere), [`L90SPH.cAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-cact), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`L90SPH.xiAtomAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-xiatomact), [`F74.halfAtoms`](VERIFY-DEFINITIONS-2.md#def-f74-halfatoms), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`L90SPH.cForm`](VERIFY-DEFINITIONS-2.md#def-l90sph-cform), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`P6KCONJ.atomAct`](VERIFY-DEFINITIONS-3.md#def-p6kconj-atomact), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`L90SPH.kap`](VERIFY-DEFINITIONS-2.md#def-l90sph-kap), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Line.lean`

<a id="def-linez-endv"></a>
**`LINEZ.EndV`** (line 30). `End(V_ℂ)`.

```lean
@[reducible] def LINEZ.EndV : (B : Type) → [Fintype B] → Type :=
fun (B : Type) [Fintype B] ↦ (B → ℂ) →L[ℂ] B → ℂ
```

<a id="def-linez-pi1"></a>
**`LINEZ.pi1`** (line 33). `π_u`, the orthogonal projection `x ↦ (u, x) u` on the line of the root `u` (roots have length 1).

```lean
def LINEZ.pi1 : {B : Type} → [inst : Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → LINEZ.EndV B :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) ↦ (CLFOLDOPP.pr M u).smulRight (CLFOLDOPP.cv u)
```

Uses: [`LINEZ.EndV`](VERIFY-DEFINITIONS-2.md#def-linez-endv), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv).

<a id="def-linez-dl"></a>
**`LINEZ.dl`** (line 36). The form `d log (u, ·) ⊗ P` at `z`: `ξ ↦ ((u, ξ) / (u, z)) P`.

```lean
def LINEZ.dl : {B : Type} →
  [inst : Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → (B → ℂ) → LINEZ.EndV B → (B → ℂ) →L[ℂ] LINEZ.EndV B :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) (z : B → ℂ) (P : LINEZ.EndV B) ↦
  ((CLFOLDOPP.pr M u) z)⁻¹ • (CLFOLDOPP.pr M u).smulRight P
```

Uses: [`LINEZ.EndV`](VERIFY-DEFINITIONS-2.md#def-linez-endv), [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr).

<a id="def-linez-om"></a>
**`LINEZ.Om`** (line 40). The connection form of the periods, `Om = ∑_u d log (u, ·) ⊗ π_u`, the sum over the positive roots.

```lean
def LINEZ.Om : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] → [Finite W] → CoxeterSystem M W → (B → ℂ) → (B → ℂ) →L[ℂ] LINEZ.EndV B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (z : B → ℂ) ↦
  ∑ u : VIII10A.Lbl cs, if F16.IsNonneg ↑u then LINEZ.dl M (↑u) z (LINEZ.pi1 M ↑u) else 0
```

Uses: [`LINEZ.dl`](VERIFY-DEFINITIONS-2.md#def-linez-dl), [`LINEZ.EndV`](VERIFY-DEFINITIONS-2.md#def-linez-endv), [`LINEZ.pi1`](VERIFY-DEFINITIONS-2.md#def-linez-pi1), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY-DEFINITIONS.md#def-f16-isnonneg).

<a id="def-linez-gc"></a>
**`LINEZ.gC`** (line 49). The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns).

```lean
def LINEZ.gC : {B W : Type} →
  [inst : Fintype B] → {M : CoxeterMatrix B} → [inst_1 : Group W] → CoxeterSystem M W → W → LINEZ.EndV B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) ↦
  ∑ i : B,
    (ContinuousLinearMap.proj i).smulRight
      (CLFOLDOPP.cv (((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.simpleRoot i)))
```

Uses: [`LINEZ.EndV`](VERIFY-DEFINITIONS-2.md#def-linez-endv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`CLFOLDOPP.cv`](VERIFY-DEFINITIONS.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Linkb.lean`

<a id="def-linkb-xiord"></a>
**`LINKB.xiOrd`** (line 23). The order of the vertices of the doubled fan: first the first copy, then the second copy, each in the order of `CPF(W)`.

```lean
@[instance_reducible] def LINKB.xiOrd : (B : Type) → LinearOrder (F74.XiVtx B) :=
fun (B : Type) ↦ LinearOrder.lift' (fun (v : F74.XiVtx B) ↦ toLex (v.half, v.vtx)) ⋯
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder).

## File `Library/Steps/Linkd.lean`

<a id="def-linkc-kh"></a>
**`LINKC.KH`** (line 19). `K = Orb(CPF(W))`: the orbit complex of the maps `R^j u`, `(j, u) ∈ H`.

```lean
def LINKC.KH : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → Set (ℕ × W) → Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (H : Set (ℕ × W)) ↦
  ROTCM.orbitS (F16.cpf cs χ) (ROTCM.rowT χ '' H)
```

Uses: [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits).

<a id="def-linkc-fh"></a>
**`LINKC.FH`** (line 22). The fixed fan in `U_H = rowFix χ H`: the cones are the orbit complex of the doubled cluster fan, the rays are the orbit sums; the vertices of the two copies of `K` are the names.

```lean
def LINKC.FH : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
                  Set (ℕ × W) → Finset (Finset (Lex (Bool × F16.AtomOf (F16.CPFVtx B)))) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : Set (ℕ × W)) ↦
  LINKC.pullF (ROTCM.orbitS (F74.Xi cs χ ω k) (ROTCM.liftXi '' ROTCM.rowT χ '' H)) F74.RowIso.atomEmb (LINKC.KH cs χ H)
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`LINKC.pullF`](VERIFY-DEFINITIONS-2.md#def-linkc-pullf), [`LINKC.KH`](VERIFY-DEFINITIONS-2.md#def-linkc-kh), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`ROTCM.liftXi`](VERIFY-DEFINITIONS-3.md#def-rotcm-liftxi), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-linkc-rh"></a>
**`LINKC.rH`** (line 27). The rays of the fixed fan: `ρ_b(A)` is the sum of `ρ_b(v)` over the vertices `v` of the atom `A`, a vector of `U_H`.

```lean
def LINKC.rH : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
              (H : Set (ℕ × W)) → Lex (Bool × F16.AtomOf (F16.CPFVtx B)) → ↥(ROTCM.rowFix χ H) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : Set (ℕ × W)) ↦
  LINKC.rhoE (ROTCM.rowFix χ H) (F74.orbitSum (F74.xiRay χ k)) F74.RowIso.atomEmb
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LINKC.rhoE`](VERIFY-DEFINITIONS-2.md#def-linkc-rhoe), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTCM.rowFix`](VERIFY-DEFINITIONS-3.md#def-rotcm-rowfix), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-linkc-ra"></a>
**`LINKC.RA`** (line 31). The rotation `R` on the atoms.

```lean
def LINKC.RA : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.AtomOf (F16.CPFVtx B) → F16.AtomOf (F16.CPFVtx B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (A : F16.AtomOf (F16.CPFVtx B)) ↦
  { val := Finset.image (F16.Rx χ) A.val }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-linkc-fixedform"></a>
**`LINKC.FixedForm`** (line 40). 

```lean
def LINKC.FixedForm : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
                  (H : Set (ℕ × W)) → (s : ℕ) → Module.Basis (Fin (s + s)) ℝ ↥(ROTCM.rowFix χ H) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : Set (ℕ × W)) (s : ℕ)
    (β : Module.Basis (Fin (s + s)) ℝ ↥(ROTCM.rowFix χ H)) ↦
  LINKG.TwoClass s (LINKC.rH χ k H) (LINKC.FH cs χ ω k H) (LINKC.AX LINKC.mkL (LINKC.KH cs χ H) false)
      (LINKC.AX LINKC.mkL (LINKC.KH cs χ H) true) ∧
    (∀ (b : Bool) (S : Finset (F16.AtomOf (F16.CPFVtx B))),
        Finset.image (LINKC.mkL b) S ∈ LINKC.FH cs χ ω k H ↔ S ∈ LINKC.KH cs χ H) ∧
      ((∀ (φ : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
            LINKC.CycX (LINKC.KH cs χ H) s
              (LINKC.PhiX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H) φ)) ∧
          (∀ (c : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
              LINKC.CycX (LINKC.KH cs χ H) s c →
                ∃ (φ : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
                  ∀ S ∈ LINKC.topX (LINKC.KH cs χ H) s,
                    c S = LINKC.PhiX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H) φ S) ∧
            ∀ (φ : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
              (∀ S ∈ LINKC.topX (LINKC.KH cs χ H) s,
                  LINKC.PhiX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H) φ S = 0) ↔
                LINKC.CobX (LINKC.KH cs χ H) s φ) ∧
        (∀ (φ z : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
            LINKC.CycX (LINKC.KH cs χ H) s z →
              LINKC.VX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H)
                  (LINKC.PhiX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H) φ) z =
                (-1) ^ s * ∑ S ∈ LINKC.topX (LINKC.KH cs χ H) s, φ S * z S) ∧
          (∀ (l : ↥(F1.bd (LINKC.KH cs χ H) (↑s - 1) (↑s - 2)).ker →ₗ[ℤ] ℤ),
              ∃ (x : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
                LINKC.CycX (LINKC.KH cs χ H) s x ∧
                  (∀ (z : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ) (hz : LINKC.CycX (LINKC.KH cs χ H) s z),
                      LINKC.VX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H) x z =
                        l ⟨fun (S : ↥(F1.faces (LINKC.KH cs χ H) (↑s - 1))) ↦ z ↑S, hz⟩) ∧
                    ∀ (y : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
                      LINKC.CycX (LINKC.KH cs χ H) s y →
                        (∀ (z : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ) (hz : LINKC.CycX (LINKC.KH cs χ H) s z),
                            LINKC.VX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H) y z =
                              l ⟨fun (S : ↥(F1.faces (LINKC.KH cs χ H) (↑s - 1))) ↦ z ↑S, hz⟩) →
                          ∀ S ∈ LINKC.topX (LINKC.KH cs χ H) s, y S = x S) ∧
            ∀ (x z : Finset (F16.AtomOf (F16.CPFVtx B)) → ℤ),
              LINKC.CycX (LINKC.KH cs χ H) s x →
                LINKC.CycX (LINKC.KH cs χ H) s z →
                  LINKC.VX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H) x z =
                    (-1) ^ s *
                      LINKC.VX s β LINKC.mkL (LINKC.rH χ k H) (LINKC.KH cs χ H) (LINKC.FH cs χ ω k H)
                        (LINKC.pushX (LINKC.KH cs χ H) s (LINKC.RA χ) z) x
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`LINKC.VX`](VERIFY-DEFINITIONS-2.md#def-linkc-vx), [`LINKC.KH`](VERIFY-DEFINITIONS-2.md#def-linkc-kh), [`LINKC.AX`](VERIFY-DEFINITIONS-2.md#def-linkc-ax), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`LINKC.CobX`](VERIFY-DEFINITIONS-2.md#def-linkc-cobx), [`LINKC.FH`](VERIFY-DEFINITIONS-2.md#def-linkc-fh), [`LINKC.RA`](VERIFY-DEFINITIONS-2.md#def-linkc-ra), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`LINKC.rH`](VERIFY-DEFINITIONS-2.md#def-linkc-rh), [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`LINKC.CycX`](VERIFY-DEFINITIONS-2.md#def-linkc-cycx), [`ROTCM.rowFix`](VERIFY-DEFINITIONS-3.md#def-rotcm-rowfix), [`LINKG.TwoClass`](VERIFY-DEFINITIONS-2.md#def-linkg-twoclass), [`LINKC.pushX`](VERIFY-DEFINITIONS-2.md#def-linkc-pushx), [`LINKC.PhiX`](VERIFY-DEFINITIONS-2.md#def-linkc-phix), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

## File `Library/Steps/Linkg.lean`

<a id="def-linkg-srt"></a>
**`LINKG.srt`** (line 17). The vectors `ρ v`, `v ∈ s`, in the increasing order of the index.

```lean
def LINKG.srt.{u_1, u_2} : {U : Type u_1} →
  [AddCommGroup U] → {ι : Type u_2} → [LinearOrder ι] → (n : ℕ) → (ι → U) → Finset ι → Fin n → U :=
fun {U : Type u_1} [AddCommGroup U] {ι : Type u_2} [LinearOrder ι] (n : ℕ) (ρ : ι → U) (s : Finset ι) ↦
  if h : s.card = n then ρ ∘ ⇑(s.orderEmbOfFin h) else 0
```

<a id="def-linkg-sgj"></a>
**`LINKG.sgJ`** (line 20). The sign of the determinant of the rays of `s`, then the rays of `t`, each set in the increasing order.

```lean
def LINKG.sgJ.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} → [LinearOrder ι] → {n : ℕ} → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset ι → Finset ι → ℤ :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] {n : ℕ}
    (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (s t : Finset ι) ↦
  ↑(SignType.sign (β.det (Fin.append (LINKG.srt n ρ s) (LINKG.srt n ρ t))))
```

Uses: [`LINKG.srt`](VERIFY-DEFINITIONS-2.md#def-linkg-srt).

<a id="def-linkg-twoclass"></a>
**`LINKG.TwoClass`** (line 24). (`dim U = 2n` is the type of the basis `β` below.).

```lean
structure LINKG.TwoClass.{u_1, u_2} {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι]
  (n : ℕ) (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop
number of parameters: 10
fields:
  LINKG.TwoClass.fan : F75.IsCompleteFan ⊤ ρ Φ
  LINKG.TwoClass.disj : Disjoint A1 A2
  LINKG.TwoClass.cov : ∀ c ∈ Φ, c ⊆ A1 ∪ A2
  LINKG.TwoClass.n1 : ∀ c ∈ F1.facets Φ, (c ∩ A1).card = n
  LINKG.TwoClass.n2 : ∀ c ∈ F1.facets Φ, (c ∩ A2).card = n
constructor:
  LINKG.TwoClass.mk.{u_1, u_2} {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι]
    {n : ℕ} {ρ : ι → U} {Φ : Finset (Finset ι)} {A1 A2 : Finset ι} (fan : F75.IsCompleteFan ⊤ ρ Φ)
    (disj : Disjoint A1 A2) (cov : ∀ c ∈ Φ, c ⊆ A1 ∪ A2) (n1 : ∀ c ∈ F1.facets Φ, (c ∩ A1).card = n)
    (n2 : ∀ c ∈ F1.facets Φ, (c ∩ A2).card = n) : LINKG.TwoClass n ρ Φ A1 A2
```

Uses: [`F75.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f75-iscompletefan), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-linkg-tp"></a>
**`LINKG.tp`** (line 32). The simplices of dimension `n - 1` of the complex `X_k` of the cones with all rays in the class `A`.

```lean
def LINKG.tp.{u_2} : {ι : Type u_2} → [LinearOrder ι] → Finset (Finset ι) → Finset ι → ℕ → Finset (Finset ι) :=
fun {ι : Type u_2} [LinearOrder ι] (Φ : Finset (Finset ι)) (A : Finset ι) (n : ℕ) ↦ F1.faces (F1.induced Φ A) (↑n - 1)
```

Uses: [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced).

<a id="def-linkg-istop"></a>
**`LINKG.IsTop`** (line 35). 

```lean
def LINKG.IsTop.{u_2} : {ι : Type u_2} → [LinearOrder ι] → Finset (Finset ι) → Finset ι → ℕ → (Finset ι → ℤ) → Prop :=
fun {ι : Type u_2} [LinearOrder ι] (Φ : Finset (Finset ι)) (A : Finset ι) (n : ℕ) (x : Finset ι → ℤ) ↦
  ((F1.bd (F1.induced Φ A) (↑n - 1) (↑n - 2)) fun (s : ↥(F1.faces (F1.induced Φ A) (↑n - 1))) ↦ x ↑s) = 0
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-linkg-ff"></a>
**`LINKG.FF`** (line 38). The joining map `F`: the value at the facet `s` of `X_1` is the sum of `e(s, t) φ(t)` over the facets `t` of `X_2` for which `s` and `t` together span a cone.

```lean
def LINKG.FF.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} →
        [LinearOrder ι] →
          {n : ℕ} →
            Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → (Finset ι → ℤ) → Finset ι → ℤ :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] {n : ℕ}
    (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (A2 : Finset ι) (φ : Finset ι → ℤ)
    (s : Finset ι) ↦
  ∑ t ∈ LINKG.tp Φ A2 n, if s ∪ t ∈ Φ then LINKG.sgJ β ρ s t * φ t else 0
```

Uses: [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`LINKG.sgJ`](VERIFY-DEFINITIONS-2.md#def-linkg-sgj).

<a id="def-linkg-gen"></a>
**`LINKG.Gen`** (line 44). `q` is in general position: it is in no subspace that is spanned by fewer than `2n` of the rays.

```lean
def LINKG.Gen.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → ℕ → (ι → U) → Finset ι → U → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (n : ℕ) (ρ : ι → U) (V : Finset ι) (q : U) ↦
  ∀ S ⊆ V, S.card < n + n → q ∉ Submodule.span ℝ (ρ '' ↑S)
```

<a id="def-linkg-hit"></a>
**`LINKG.Hit`** (line 48). The cone from the point `q` over the simplex `s` meets the open simplex `t`: `q + Σ r_i s_i = Σ r'_j t_j` with positive coefficients.

```lean
def LINKG.Hit.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [_root_.Module ℝ U] → {ι : Type u_2} → [LinearOrder ι] → ℕ → (ι → U) → U → Finset ι → Finset ι → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (n : ℕ) (ρ : ι → U) (q : U)
    (s t : Finset ι) ↦
  ∃ (r : Fin n → ℝ) (r' : Fin n → ℝ),
    (∀ (i : Fin n), 0 < r i) ∧
      (∀ (i : Fin n), 0 < r' i) ∧ q + ∑ i : Fin n, r i • LINKG.srt n ρ s i = ∑ i : Fin n, r' i • LINKG.srt n ρ t i
```

Uses: [`LINKG.srt`](VERIFY-DEFINITIONS-2.md#def-linkg-srt).

<a id="def-linkg-lkat"></a>
**`LINKG.lkAt`** (line 52). the signed number of the points in which the cone `q * x`, whose boundary is `x`, meets `z`.

```lean
def LINKG.lkAt.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} →
        [LinearOrder ι] →
          {n : ℕ} →
            Module.Basis (Fin (n + n)) ℝ U →
              (ι → U) → Finset (Finset ι) → Finset (Finset ι) → U → (Finset ι → ℤ) → (Finset ι → ℤ) → ℤ :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] {n : ℕ}
    (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (T1 T2 : Finset (Finset ι)) (q : U) (x z : Finset ι → ℤ) ↦
  ∑ s ∈ T1, ∑ t ∈ T2, if LINKG.Hit n ρ q s t then (-1) ^ n * LINKG.sgJ β ρ s t * x s * z t else 0
```

Uses: [`LINKG.sgJ`](VERIFY-DEFINITIONS-2.md#def-linkg-sgj), [`LINKG.Hit`](VERIFY-DEFINITIONS-2.md#def-linkg-hit).

<a id="def-linkg-lk"></a>
**`LINKG.lk`** (line 57). the linking count from a point in general position.

```lean
def LINKG.lk.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} →
        [LinearOrder ι] →
          {n : ℕ} →
            Module.Basis (Fin (n + n)) ℝ U →
              (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → (Finset ι → ℤ) → (Finset ι → ℤ) → ℤ :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] {n : ℕ}
    (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) (x z : Finset ι → ℤ) ↦
  if h : ∃ (q : U), LINKG.Gen n ρ (A1 ∪ A2) q then LINKG.lkAt β ρ (LINKG.tp Φ A1 n) (LINKG.tp Φ A2 n) h.choose x z
  else 0
```

Uses: [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`LINKG.lkAt`](VERIFY-DEFINITIONS-2.md#def-linkg-lkat), [`LINKG.Gen`](VERIFY-DEFINITIONS-2.md#def-linkg-gen).

<a id="def-linkg-vs"></a>
**`LINKG.vs`** (line 61). The sign of the re-sorting of the vertices of `s` under the vertex map `γ`.

```lean
def LINKG.vs.{u_2} : {ι : Type u_2} → [LinearOrder ι] → (ι → ι) → Finset ι → ℤ :=
fun {ι : Type u_2} [LinearOrder ι] (γ : ι → ι) (s : Finset ι) ↦ (-1) ^ {p ∈ s ×ˢ s | p.1 < p.2 ∧ γ p.2 < γ p.1}.card
```

<a id="def-linkg-welldefined"></a>
**`LINKG.WellDefined`** (line 68). 

```lean
def LINKG.WellDefined : {U ι : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder ι] →
        (n : ℕ) → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → Prop :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) ↦
  (∃ (q : U), LINKG.Gen n ρ (A1 ∪ A2) q) ∧
    ∀ (x z : Finset ι → ℤ),
      LINKG.IsTop Φ A1 n x →
        LINKG.IsTop Φ A2 n z →
          ∀ (q : U),
            LINKG.Gen n ρ (A1 ∪ A2) q →
              LINKG.lkAt β ρ (LINKG.tp Φ A1 n) (LINKG.tp Φ A2 n) q x z = LINKG.lk β ρ Φ A1 A2 x z
```

Uses: [`LINKG.IsTop`](VERIFY-DEFINITIONS-2.md#def-linkg-istop), [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`LINKG.lkAt`](VERIFY-DEFINITIONS-2.md#def-linkg-lkat), [`LINKG.lk`](VERIFY-DEFINITIONS-2.md#def-linkg-lk), [`LINKG.Gen`](VERIFY-DEFINITIONS-2.md#def-linkg-gen).

<a id="def-linkg-g1"></a>
**`LINKG.G1`** (line 73). with the signs `e(s, t)`, each `1` or `-1`, they form a top cycle of `X_1`.

```lean
def LINKG.G1 : {U ι : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder ι] →
        (n : ℕ) → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → Prop :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) ↦
  ∀ t ∈ LINKG.tp Φ A2 n,
    (∀ (s : Finset ι), Disjoint s t → s ∪ t ∈ Φ → s ⊆ A1) ∧
      (∀ s ∈ LINKG.tp Φ A1 n, s ∪ t ∈ Φ → LINKG.sgJ β ρ s t = 1 ∨ LINKG.sgJ β ρ s t = -1) ∧
        LINKG.IsTop Φ A1 n fun (s : Finset ι) ↦ if s ∪ t ∈ Φ then LINKG.sgJ β ρ s t else 0
```

Uses: [`LINKG.IsTop`](VERIFY-DEFINITIONS-2.md#def-linkg-istop), [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`LINKG.sgJ`](VERIFY-DEFINITIONS-2.md#def-linkg-sgj).

<a id="def-linkg-g2"></a>
**`LINKG.G2`** (line 80). 

```lean
def LINKG.G2 : {U ι : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder ι] →
        (n : ℕ) → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → Prop :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) ↦
  ∀ (φ z : Finset ι → ℤ),
    LINKG.IsTop Φ A2 n z → LINKG.lk β ρ Φ A1 A2 (LINKG.FF β ρ Φ A2 φ) z = (-1) ^ n * ∑ t ∈ LINKG.tp Φ A2 n, φ t * z t
```

Uses: [`LINKG.IsTop`](VERIFY-DEFINITIONS-2.md#def-linkg-istop), [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`LINKG.lk`](VERIFY-DEFINITIONS-2.md#def-linkg-lk), [`LINKG.FF`](VERIFY-DEFINITIONS-2.md#def-linkg-ff).

<a id="def-linkg-g3"></a>
**`LINKG.G3`** (line 84). `F` is onto the group of these cycles; it is zero exactly on the cochains with the pairing zero with each top cycle of `X_2`; and the linking form is perfect: each homomorphism from one group of top cycles to `ℤ` is the linking number with one and only one top cycle of the other complex.

```lean
def LINKG.G3 : {U ι : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder ι] →
        (n : ℕ) → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → Prop :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) ↦
  (∀ (φ : Finset ι → ℤ), LINKG.IsTop Φ A1 n (LINKG.FF β ρ Φ A2 φ)) ∧
    (∀ (x : Finset ι → ℤ),
        LINKG.IsTop Φ A1 n x → ∃ (φ : Finset ι → ℤ), ∀ s ∈ LINKG.tp Φ A1 n, x s = LINKG.FF β ρ Φ A2 φ s) ∧
      (∀ (φ : Finset ι → ℤ),
          (∀ s ∈ LINKG.tp Φ A1 n, LINKG.FF β ρ Φ A2 φ s = 0) ↔
            ∀ (z : Finset ι → ℤ), LINKG.IsTop Φ A2 n z → ∑ t ∈ LINKG.tp Φ A2 n, φ t * z t = 0) ∧
        (∀ (l : ↥(F1.bd (F1.induced Φ A2) (↑n - 1) (↑n - 2)).ker →ₗ[ℤ] ℤ),
            ∃ (x : Finset ι → ℤ),
              LINKG.IsTop Φ A1 n x ∧
                (∀ (z : Finset ι → ℤ) (hz : LINKG.IsTop Φ A2 n z),
                    LINKG.lk β ρ Φ A1 A2 x z = l ⟨fun (s : ↥(F1.faces (F1.induced Φ A2) (↑n - 1))) ↦ z ↑s, hz⟩) ∧
                  ∀ (y : Finset ι → ℤ),
                    LINKG.IsTop Φ A1 n y →
                      (∀ (z : Finset ι → ℤ) (hz : LINKG.IsTop Φ A2 n z),
                          LINKG.lk β ρ Φ A1 A2 y z = l ⟨fun (s : ↥(F1.faces (F1.induced Φ A2) (↑n - 1))) ↦ z ↑s, hz⟩) →
                        ∀ s ∈ LINKG.tp Φ A1 n, y s = x s) ∧
          ∀ (l : ↥(F1.bd (F1.induced Φ A1) (↑n - 1) (↑n - 2)).ker →ₗ[ℤ] ℤ),
            ∃ (z : Finset ι → ℤ),
              LINKG.IsTop Φ A2 n z ∧
                (∀ (x : Finset ι → ℤ) (hx : LINKG.IsTop Φ A1 n x),
                    LINKG.lk β ρ Φ A1 A2 x z = l ⟨fun (s : ↥(F1.faces (F1.induced Φ A1) (↑n - 1))) ↦ x ↑s, hx⟩) ∧
                  ∀ (y : Finset ι → ℤ),
                    LINKG.IsTop Φ A2 n y →
                      (∀ (x : Finset ι → ℤ) (hx : LINKG.IsTop Φ A1 n x),
                          LINKG.lk β ρ Φ A1 A2 x y = l ⟨fun (s : ↥(F1.faces (F1.induced Φ A1) (↑n - 1))) ↦ x ↑s, hx⟩) →
                        ∀ t ∈ LINKG.tp Φ A2 n, y t = z t
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`LINKG.IsTop`](VERIFY-DEFINITIONS-2.md#def-linkg-istop), [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`LINKG.lk`](VERIFY-DEFINITIONS-2.md#def-linkg-lk), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`LINKG.FF`](VERIFY-DEFINITIONS-2.md#def-linkg-ff), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-linkg-g3k"></a>
**`LINKG.G3K`** (line 101). `F φ = 0` exactly if `φ` is a coboundary of `X_2`.

```lean
def LINKG.G3K : {U ι : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder ι] →
        (n : ℕ) → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → Prop :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) ↦
  ∀ (φ : Finset ι → ℤ),
    (∀ s ∈ LINKG.tp Φ A1 n, LINKG.FF β ρ Φ A2 φ s = 0) ↔
      ∃ (η : Finset ι → ℤ), ∀ t ∈ LINKG.tp Φ A2 n, φ t = ∑ v ∈ t, F1.sign t v * η (t.erase v)
```

Uses: [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`F1.sign`](VERIFY-DEFINITIONS.md#def-f1-sign), [`LINKG.FF`](VERIFY-DEFINITIONS-2.md#def-linkg-ff).

<a id="def-linkg-g4"></a>
**`LINKG.G4`** (line 107). `g_* F = s F g_*`, `s` the sign of `det g`.

```lean
def LINKG.G4 : {U ι : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder ι] →
        (n : ℕ) → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → Prop :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) ↦
  ∀ (g : U →ₗ[ℝ] U) (γ : ι → ι),
    Set.InjOn γ ↑(A1 ∪ A2) →
      (∀ v ∈ A1 ∪ A2, ρ (γ v) = g (ρ v)) →
        Finset.image γ A1 ⊆ A1 →
          Finset.image γ A2 ⊆ A2 →
            (∀ c ∈ Φ, Finset.image γ c ∈ Φ) →
              ∀ (φ φ' : Finset ι → ℤ),
                (∀ t ∈ LINKG.tp Φ A2 n, φ' (Finset.image γ t) = LINKG.vs γ t * φ t) →
                  ∀ s ∈ LINKG.tp Φ A1 n,
                    LINKG.FF β ρ Φ A2 φ' (Finset.image γ s) =
                      ↑(SignType.sign (LinearMap.det g)) * LINKG.vs γ s * LINKG.FF β ρ Φ A2 φ s
```

Uses: [`LINKG.tp`](VERIFY-DEFINITIONS-2.md#def-linkg-tp), [`LINKG.vs`](VERIFY-DEFINITIONS-2.md#def-linkg-vs), [`LINKG.FF`](VERIFY-DEFINITIONS-2.md#def-linkg-ff).

<a id="def-linkg-g5"></a>
**`LINKG.G5`** (line 115). 

```lean
def LINKG.G5 : {U ι : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder ι] →
        (n : ℕ) → Module.Basis (Fin (n + n)) ℝ U → (ι → U) → Finset (Finset ι) → Finset ι → Finset ι → Prop :=
fun {U ι : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) ↦
  ∀ (x z : Finset ι → ℤ),
    LINKG.IsTop Φ A1 n x → LINKG.IsTop Φ A2 n z → LINKG.lk β ρ Φ A1 A2 x z = (-1) ^ n * LINKG.lk β ρ Φ A2 A1 z x
```

Uses: [`LINKG.IsTop`](VERIFY-DEFINITIONS-2.md#def-linkg-istop), [`LINKG.lk`](VERIFY-DEFINITIONS-2.md#def-linkg-lk).

## File `Library/Steps/Linkrank.lean`

<a id="def-linkrank-isrowtwist"></a>
**`LINKRANK.IsRowTwist`** (line 1361). the diagram automorphism `δ` acts on the vertices of `P(W)` as a map `R^k ∘ w`.

```lean
def LINKRANK.IsRowTwist : (Q : F18.CoxFactor) → Equiv.Perm Q.B → Prop :=
fun (Q : F18.CoxFactor) (δ : Equiv.Perm Q.B) ↦
  ∃ (k : ℕ) (w : Q.G), ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi), F18.dact δ v = ROTCM.rowT Q.chi (k, w) v
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.dact`](VERIFY-DEFINITIONS-2.md#def-f18-dact), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

## File `Library/Steps/Linktwo.lean`

<a id="def-linkc-topx"></a>
**`LINKC.topX`** (line 15). The facets of `X` (the simplices with `n` vertices).

```lean
def LINKC.topX : {V : Type} → Finset (Finset V) → ℕ → Finset (Finset V) :=
fun {V : Type} (X : Finset (Finset V)) (n : ℕ) ↦ F1.faces X (↑n - 1)
```

Uses: [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-linkc-cycx"></a>
**`LINKC.CycX`** (line 18). `z` is a top cycle of `X`.

```lean
def LINKC.CycX : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → (Finset V → ℤ) → Prop :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (n : ℕ) (z : Finset V → ℤ) ↦
  ((F1.bd X (↑n - 1) (↑n - 2)) fun (s : ↥(F1.faces X (↑n - 1))) ↦ z ↑s) = 0
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-linkc-cobx"></a>
**`LINKC.CobX`** (line 21). `φ` is a coboundary on the facets of `X`.

```lean
def LINKC.CobX : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → (Finset V → ℤ) → Prop :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (n : ℕ) (φ : Finset V → ℤ) ↦
  ∃ (η : Finset V → ℤ), ∀ s ∈ LINKC.topX X n, φ s = ∑ v ∈ s, F1.sign s v * η (s.erase v)
```

Uses: [`F1.sign`](VERIFY-DEFINITIONS.md#def-f1-sign), [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx).

<a id="def-linkc-pushx"></a>
**`LINKC.pushX`** (line 24). Transport along a vertex map `g`, with the sign of the re-sorting of the vertices: on chains `g_*`, on cochains and for an automorphism `g` it is `φ ↦ φ ∘ g⁻¹`.

```lean
def LINKC.pushX : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → (V → V) → (Finset V → ℤ) → Finset V → ℤ :=
fun {V : Type} [LinearOrder V] (X : Finset (Finset V)) (n : ℕ) (g : V → V) (c : Finset V → ℤ) (s : Finset V) ↦
  ∑ t ∈ LINKC.topX X n with Finset.image g t = s, LINKG.vs g t * c t
```

Uses: [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx), [`LINKG.vs`](VERIFY-DEFINITIONS-2.md#def-linkg-vs).

<a id="def-linkc-phix"></a>
**`LINKC.PhiX`** (line 27). The joining map of `X`: at the facet `s` the sum of `e(s, t) φ(t)` over the facets `t` for which the first copy of `s` and the second copy of `t` span a cone.

```lean
def LINKC.PhiX : {U V C : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder C] →
        (n : ℕ) →
          Module.Basis (Fin (n + n)) ℝ U →
            (Bool → V → C) → (C → U) → Finset (Finset V) → Finset (Finset C) → (Finset V → ℤ) → Finset V → ℤ :=
fun {U V C : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder C] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U)
    (mk : Bool → V → C) (ρ : C → U) (X : Finset (Finset V)) (Φ : Finset (Finset C)) (φ : Finset V → ℤ) (s : Finset V) ↦
  ∑ t ∈ LINKC.topX X n,
    if Finset.image (mk false) s ∪ Finset.image (mk true) t ∈ Φ then
      LINKG.sgJ β ρ (Finset.image (mk false) s) (Finset.image (mk true) t) * φ t
    else 0
```

Uses: [`LINKG.sgJ`](VERIFY-DEFINITIONS-2.md#def-linkg-sgj), [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx).

<a id="def-linkc-ax"></a>
**`LINKC.AX`** (line 44). the rays of the copy `b`.

```lean
def LINKC.AX : {V C : Type} →
  [LinearOrder V] → [LinearOrder C] → (Bool → V → C) → Finset (Finset V) → Bool → Finset C :=
fun {V C : Type} [LinearOrder V] [LinearOrder C] (mk : Bool → V → C) (X : Finset (Finset V)) (b : Bool) ↦
  Finset.image (mk b) (X.biUnion id)
```

<a id="def-linkc-lfx"></a>
**`LINKC.lfX`** (line 47). a chain of `X` read on a copy.

```lean
def LINKC.lfX : {V C : Type} → [LinearOrder C] → (Bool → V → C) → (Finset V → ℤ) → Finset C → ℤ :=
fun {V C : Type} [LinearOrder C] (mk : Bool → V → C) (x : Finset V → ℤ) (c : Finset C) ↦
  if h : ∃ (b : Bool) (s : Finset V), Finset.image (mk b) s = c then x ⋯.choose else 0
```

<a id="def-linkc-vx"></a>
**`LINKC.VX`** (line 431). The linking form `V(x, z) = lk(ρ₁ x, ρ₂ z)` of the two copies of `X`.

```lean
def LINKC.VX : {U V C : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      [LinearOrder V] →
        [LinearOrder C] →
          (n : ℕ) →
            Module.Basis (Fin (n + n)) ℝ U →
              (Bool → V → C) → (C → U) → Finset (Finset V) → Finset (Finset C) → (Finset V → ℤ) → (Finset V → ℤ) → ℤ :=
fun {U V C : Type} [AddCommGroup U] [_root_.Module ℝ U] [LinearOrder V] [LinearOrder C] (n : ℕ)
    (β : Module.Basis (Fin (n + n)) ℝ U) (mk : Bool → V → C) (ρ : C → U) (X : Finset (Finset V)) (Φ : Finset (Finset C))
    (x z : Finset V → ℤ) ↦
  LINKG.lk β ρ Φ (LINKC.AX mk X false) (LINKC.AX mk X true) (LINKC.lfX mk x) (LINKC.lfX mk z)
```

Uses: [`LINKC.AX`](VERIFY-DEFINITIONS-2.md#def-linkc-ax), [`LINKG.lk`](VERIFY-DEFINITIONS-2.md#def-linkg-lk), [`LINKC.lfX`](VERIFY-DEFINITIONS-2.md#def-linkc-lfx).

<a id="def-linkc-mkl"></a>
**`LINKC.mkL`** (line 558). the vertex `v` of the copy `b`; the order is lexicographic: first the first copy, then the second copy.

```lean
def LINKC.mkL : {V : Type} → Bool → V → Lex (Bool × V) :=
fun {V : Type} (b : Bool) (v : V) ↦ toLex (b, v)
```

<a id="def-linkc-ee"></a>
**`LINKC.ee`** (line 561). the name in the fan of a vertex of a copy.

```lean
def LINKC.ee : {C0 V : Type} → (Bool → V ↪ C0) → Lex (Bool × V) → C0 :=
fun {C0 V : Type} (e : Bool → V ↪ C0) (c : Lex (Bool × V)) ↦ (e (ofLex c).1) (ofLex c).2
```

<a id="def-linkc-rhoe"></a>
**`LINKC.rhoE`** (line 564). the ray of a vertex of a copy, as a vector of the subspace `E`.

```lean
def LINKC.rhoE : {U C0 V : Type} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] → (E : Submodule ℝ U) → (C0 → U) → (Bool → V ↪ C0) → Lex (Bool × V) → ↥E :=
fun {U C0 V : Type} [AddCommGroup U] [_root_.Module ℝ U] (E : Submodule ℝ U) (σ : C0 → U) (e : Bool → V ↪ C0)
    (c : Lex (Bool × V)) ↦
  if h : σ (LINKC.ee e c) ∈ E then ⟨σ (LINKC.ee e c), h⟩ else 0
```

Uses: [`LINKC.ee`](VERIFY-DEFINITIONS-2.md#def-linkc-ee).

<a id="def-linkc-pullf"></a>
**`LINKC.pullF`** (line 567). the fan `Ψ`, with the vertices of the two copies of `K` as the names of the rays.

```lean
def LINKC.pullF : {C0 V : Type} →
  [LinearOrder C0] →
    [LinearOrder V] → Finset (Finset C0) → (Bool → V ↪ C0) → Finset (Finset V) → Finset (Finset (Lex (Bool × V))) :=
fun {C0 V : Type} [LinearOrder C0] [LinearOrder V] (Ψ : Finset (Finset C0)) (e : Bool → V ↪ C0)
    (K : Finset (Finset V)) ↦
  {c ∈ (Finset.image (LINKC.mkL false) (K.biUnion id) ∪ Finset.image (LINKC.mkL true) (K.biUnion id)).powerset |
    Finset.image (LINKC.ee e) c ∈ Ψ}
```

Uses: [`LINKC.ee`](VERIFY-DEFINITIONS-2.md#def-linkc-ee), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl).

<a id="def-linkc-ex"></a>
**`LINKC.ex`** (line 743). a chain as a function on all sets of vertices: `0` outside the facets.

```lean
def LINKC.ex : {V : Type} → [LinearOrder V] → {n : ℕ} → {X : Finset (Finset V)} → F1.Chains X (↑n - 1) → Finset V → ℤ :=
fun {V : Type} [LinearOrder V] {n : ℕ} {X : Finset (Finset V)} (x : F1.Chains X (↑n - 1)) (s : Finset V) ↦
  if h : s ∈ LINKC.topX X n then x ⟨s, h⟩ else 0
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

## File `Library/Steps/Loc6.lean`

<a id="def-loc6z-bil"></a>
**`LOC6Z.bil`** (line 23). The complex bilinear extension of the reflection form: `bil M x η = (x, η)`.

```lean
def LOC6Z.bil : {B : Type} → [Fintype B] → CoxeterMatrix B → (B → ℂ) → (B → ℂ) →L[ℂ] ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (x : B → ℂ) ↦ ∑ i : B, x i • CLFOLDOPP.pr M (F16.simpleRoot i)
```

Uses: [`CLFOLDOPP.pr`](VERIFY-DEFINITIONS.md#def-clfoldopp-pr), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).
