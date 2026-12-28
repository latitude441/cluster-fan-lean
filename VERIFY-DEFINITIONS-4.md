# Definitions, part 4: further definitions

This file belongs to `VERIFY.md`. It has 165 definitions, directly or indirectly used by the statements, in the order of their files. The text is what Lean prints for the compiled definition. The sentence is, with a few exceptions, the first sentence of the comment in the source; where the source has no comment that can stand alone, there is no sentence. Definitions of Mathlib are not listed.

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Internal.lean`

<a id="def-tauceti-internalgrading-map"></a>
**`TauCeti.InternalGrading.map`** (line 208). Transport an internal grading across a linear equivalence.

```lean
def TauCeti.InternalGrading.map.{u, v, w} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] →
          {ι : Type} →
            [inst_3 : DecidableEq ι] →
              {N : Type w} →
                [inst_4 : AddCommMonoid N] →
                  [inst_5 : _root_.Module R N] →
                    TauCeti.InternalGrading R M ι → (M ≃ₗ[R] N) → TauCeti.InternalGrading R N ι :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] {ι : Type} [DecidableEq ι] {N : Type w}
    [AddCommMonoid N] [_root_.Module R N] (G : TauCeti.InternalGrading R M ι) (e : M ≃ₗ[R] N) ↦
  { piece := fun (p : ι) ↦ Submodule.map (↑e) (G.piece p), isInternal := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Opposite.lean`

<a id="def-tauceti-internalgrading-opposite"></a>
**`TauCeti.InternalGrading.opposite`** (line 67). The internal grading on the multiplicative opposite, with `op x` in the same degree as `x`.

```lean
def TauCeti.InternalGrading.opposite.{u, v} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] → TauCeti.InternalGrading R M ℤ → TauCeti.InternalGrading R Mᵐᵒᵖ ℤ :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] (G : TauCeti.InternalGrading R M ℤ) ↦
  G.map (MulOpposite.opLinearEquiv R)
```

Uses: [`TauCeti.InternalGrading.map`](VERIFY-DEFINITIONS-4.md#def-tauceti-internalgrading-map), [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Prod.lean`

<a id="def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinl"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInl`** (line 36). 

```lean
private def TauCeti.InternalGrading.prodInl.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                (G : TauCeti.InternalGrading R M ℤ) →
                  (H : TauCeti.InternalGrading R N ℤ) →
                    (p : ℤ) → ↥(G.piece ℤ p) →ₗ[R] ↥((G.piece ℤ p).prod (H.piece ℤ p)) :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) (p : ℤ) ↦
  LinearMap.codRestrict ((G.piece ℤ p).prod (H.piece ℤ p)) (LinearMap.inl R M N ∘ₗ (G.piece ℤ p).subtype) ⋯
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

<a id="def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinr"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInr`** (line 40). 

```lean
private def TauCeti.InternalGrading.prodInr.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                (G : TauCeti.InternalGrading R M ℤ) →
                  (H : TauCeti.InternalGrading R N ℤ) →
                    (p : ℤ) → ↥(H.piece ℤ p) →ₗ[R] ↥((G.piece ℤ p).prod (H.piece ℤ p)) :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) (p : ℤ) ↦
  LinearMap.codRestrict ((G.piece ℤ p).prod (H.piece ℤ p)) (LinearMap.inr R M N ∘ₗ (H.piece ℤ p).subtype) ⋯
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

<a id="def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-proddecompose"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodDecompose`** (line 44). 

```lean
private def TauCeti.InternalGrading.prodDecompose.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                (G : TauCeti.InternalGrading R M ℤ) →
                  (H : TauCeti.InternalGrading R N ℤ) →
                    M × N →ₗ[R] DirectSum ℤ fun (p : ℤ) ↦ ↥((G.piece ℤ p).prod (H.piece ℤ p)) :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) ↦
  DirectSum.lmap (TauCeti.InternalGrading.prodInl✝ G H) ∘ₗ
      ↑(DirectSum.decomposeLinearEquiv (G.piece ℤ)) ∘ₗ LinearMap.fst R M N +
    DirectSum.lmap (TauCeti.InternalGrading.prodInr✝ G H) ∘ₗ
      ↑(DirectSum.decomposeLinearEquiv (H.piece ℤ)) ∘ₗ LinearMap.snd R M N
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.InternalGrading.instDecompositionSubmodulePiece`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-instdecompositionsubmodulepiece), [`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInr`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinr), [`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInl`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinl).

<a id="def-tauceti-internalgrading-prod"></a>
**`TauCeti.InternalGrading.prod`** (line 91). The componentwise internal grading on a product of modules.

```lean
def TauCeti.InternalGrading.prod.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                TauCeti.InternalGrading R M ℤ → TauCeti.InternalGrading R N ℤ → TauCeti.InternalGrading R (M × N) ℤ :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) ↦
  TauCeti.InternalGrading.ofDecomposition fun (p : ℤ) ↦ (G.piece ℤ p).prod (H.piece ℤ p)
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition), [`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodDecompose`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-proddecompose).

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Shift.lean`

<a id="def-tauceti-internalgrading-shift"></a>
**`TauCeti.InternalGrading.shift`** (line 69). The shift of an internal grading by `c`: its degree-`p` piece is the degree-`(p + c)` piece of the original grading.

```lean
def TauCeti.InternalGrading.shift.{u, v} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] → TauCeti.InternalGrading R M ℤ → ℤ → TauCeti.InternalGrading R M ℤ :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] (G : TauCeti.InternalGrading R M ℤ)
    (c : ℤ) ↦
  { piece := fun (p : ℤ) ↦ G.piece ℤ (p + c), isInternal := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

## File `Library/ThirdParty/TauCeti/Algebra/Ring/NegOnePow.lean`

<a id="def-tauceti-negonepowcast"></a>
**`TauCeti.negOnePowCast`** (line 49). The scalar `(-1) ^ e` in a ground ring.

```lean
def TauCeti.negOnePowCast.{uR} : (R : Type uR) → [Ring R] → ℤ → R :=
fun (R : Type uR) [Ring R] (e : ℤ) ↦ ↑↑e.negOnePow
```

## File `Library/ThirdParty/TauCeti/CategoryTheory/DG/Basic.lean`

<a id="def-tauceti-dgcategory"></a>
**`TauCeti.DGCategory`** (line 77). A differential graded category over a commutative ring `R`: a category enriched in cochain complexes of `R`-modules.

```lean
@[reducible] def TauCeti.DGCategory.{v, u} : (R : Type v) → [CommRing R] → Type u → Type (max (max u (v + 1)) v) :=
fun (R : Type v) [CommRing R] (C : Type u) ↦ CategoryTheory.EnrichedCategory (CochainComplex (ModuleCat R) ℤ) C
```

<a id="def-tauceti-dghomcomplex"></a>
**`TauCeti.dgHomComplex`** (line 86). The Hom complex of a differential graded category.

```lean
@[reducible] def TauCeti.dgHomComplex.{v, u} : (R : Type v) →
  [inst : CommRing R] → {C : Type u} → [TauCeti.DGCategory R C] → C → C → CochainComplex (ModuleCat R) ℤ :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y : C) ↦ X ⟶[CochainComplex (ModuleCat R) ℤ] Y
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory).

<a id="def-tauceti-dghom"></a>
**`TauCeti.DGHom`** (line 90). The `R`-module of morphisms `X ⟶ Y` of degree `n` in a differential graded category.

```lean
@[reducible] def TauCeti.DGHom.{v, u} : (R : Type v) →
  [inst : CommRing R] → {C : Type u} → [TauCeti.DGCategory R C] → ℤ → C → C → Type v :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (n : ℤ) (X Y : C) ↦
  ↑((TauCeti.dgHomComplex R X Y).X n)
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dgdifferential"></a>
**`TauCeti.dgDifferential`** (line 93). The differential of a differential graded category, raising the degree of a morphism by one.

```lean
@[reducible] def TauCeti.dgDifferential.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y : C} → (n : ℤ) → TauCeti.DGHom R n X Y →ₗ[R] TauCeti.DGHom R (n + 1) X Y :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] {X Y : C} (n : ℤ) ↦
  ModuleCat.Hom.hom ((TauCeti.dgHomComplex R X Y).d n (n + 1))
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dgcompmap"></a>
**`TauCeti.dgCompMap`** (line 135). The bidegree-`(p, q)` component of the enriched composition of a differential graded category: it computes `TauCeti.dgComp` on a pure tensor.

```lean
def TauCeti.dgCompMap.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y Z : C) →
          (p q n : ℤ) →
            p + q = n →
              (CategoryTheory.MonoidalCategoryStruct.tensorObj ((TauCeti.dgHomComplex R X Y).X p)
                  ((TauCeti.dgHomComplex R Y Z).X q) ⟶
                (TauCeti.dgHomComplex R X Z).X n) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y Z : C) (p q n : ℤ) (h : p + q = n) ↦
  CategoryTheory.CategoryStruct.comp
    (HomologicalComplex.ιTensorObj (TauCeti.dgHomComplex R X Y) (TauCeti.dgHomComplex R Y Z) p q n h)
    ((CategoryTheory.eComp (CochainComplex (ModuleCat R) ℤ) X Y Z).f n)
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dgcomp"></a>
**`TauCeti.dgComp`** (line 150). Composition of a morphism of degree `p` from `X` to `Y` with a morphism of degree `q` from `Y` to `Z`, in Mathlib's enriched factor order: `dgComp f g` is `f` followed by `g`.

```lean
def TauCeti.dgComp.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y Z : C} → {p q n : ℤ} → TauCeti.DGHom R p X Y → TauCeti.DGHom R q Y Z → p + q = n → TauCeti.DGHom R n X Z :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] {X Y Z : C} {p q n : ℤ} (f : TauCeti.DGHom R p X Y)
    (g : TauCeti.DGHom R q Y Z) (h : p + q = n) ↦
  (ModuleCat.Hom.hom (TauCeti.dgCompMap R X Y Z p q n h)) (f ⊗ₜ[R] g)
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCompMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcompmap), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dgid"></a>
**`TauCeti.dgId`** (line 354). The identity morphism of an object of a differential graded category: the degree-zero morphism named by the enriched identity, that is, the image of `1` under the degree-zero component of `CategoryTheory.eId`.

```lean
def TauCeti.dgId.{v, u} : (R : Type v) →
  [inst : CommRing R] → {C : Type u} → [inst_1 : TauCeti.DGCategory R C] → (X : C) → TauCeti.DGHom R 0 X X :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X : C) ↦
  (ModuleCat.Hom.hom ((CategoryTheory.eId (CochainComplex (ModuleCat R) ℤ) X).f 0))
    ((CategoryTheory.ConcreteCategory.hom
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit (ModuleCat R))).inv)
      1)
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom).

## File `Library/ThirdParty/TauCeti/CategoryTheory/DG/ClosedCategory.lean`

<a id="def-tauceti-dgclosedhom"></a>
**`TauCeti.dgClosedHom`** (line 50). The degree-zero component of a morphism in the underlying category of a DG category.

```lean
def TauCeti.dgClosedHom.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C} →
          (X ⟶ Y) →
            TauCeti.DGHom R 0 (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) X)
              (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) Y) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C]
    {X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C} (f : X ⟶ Y) ↦
  (ModuleCat.Hom.hom ((CategoryTheory.ForgetEnrichment.homTo (CochainComplex (ModuleCat R) ℤ) f).f 0))
    ((CategoryTheory.ConcreteCategory.hom
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit (ModuleCat R))).inv)
      1)
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom).

<a id="def-tauceti-dgclosedhomof"></a>
**`TauCeti.dgClosedHomOf`** (line 80). A closed degree-zero morphism, regarded as a morphism in Mathlib's underlying category of the DG enrichment.

```lean
def TauCeti.dgClosedHomOf.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y : C} →
          (f : TauCeti.DGHom R 0 X Y) →
            f ∈ TauCeti.dgCycles R X Y →
              (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) X ⟶
                CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Y) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] {X Y : C} (f : TauCeti.DGHom R 0 X Y)
    (hf : f ∈ TauCeti.dgCycles R X Y) ↦
  CategoryTheory.ForgetEnrichment.homOf (CochainComplex (ModuleCat R) ℤ)
    (HomologicalComplex.mkHomFromSingle
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R (↑((X ⟶[CochainComplex (ModuleCat R) ℤ] Y).1 0)) f)) ⋯)
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dgclosedhomequiv"></a>
**`TauCeti.dgClosedHomEquiv`** (line 128). Morphisms in Mathlib's underlying category of a DG category are precisely the closed degree-zero morphisms of its Hom complexes.

```lean
def TauCeti.dgClosedHomEquiv.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) →
          (X ⟶ Y) ≃
            ↥(TauCeti.dgCycles R (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) X)
                (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) Y)) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C]
    (X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) ↦
  { toFun := fun (f : X ⟶ Y) ↦ ⟨TauCeti.dgClosedHom R f, ⋯⟩,
    invFun :=
      fun
        (f :
          ↥(TauCeti.dgCycles R (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) X)
              (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) Y))) ↦
      TauCeti.dgClosedHomOf R ↑f ⋯,
    left_inv := ⋯, right_inv := ⋯ }
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgClosedHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedhom), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex), [`TauCeti.dgClosedHomOf`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedhomof).

<a id="def-tauceti-dgclosedtohomotopy"></a>
**`TauCeti.dgClosedToHomotopy`** (line 202). The canonical functor from closed degree-zero morphisms to their classes in `H⁰`.

```lean
def TauCeti.dgClosedToHomotopy.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        CategoryTheory.Functor (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C)
          (TauCeti.DGHomotopyCategory R C) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] ↦
  {
    obj := fun (X : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) ↦
      TauCeti.DGHomotopyCategory.of R (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) X),
    map := fun {X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C} (f : X ⟶ Y) ↦
      TauCeti.DGHomotopyCategory.homOf R (TauCeti.dgClosedHom R f) ⋯,
    map_id := ⋯, map_comp := ⋯ }
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgClosedHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedhom), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.DGHomotopyCategory.homOf`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-homof), [`TauCeti.DGHomotopyCategory.of`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-of).

## File `Library/ThirdParty/TauCeti/CategoryTheory/DG/Functor.lean`

<a id="def-categorytheory-enrichedfunctor-ofdgmap"></a>
**`CategoryTheory.EnrichedFunctor.ofDGMap`** (line 141). The DG functor with a prescribed action on homogeneous morphisms: linear maps on the morphisms of each degree which commute with the differential and preserve identities and composition.

```lean
def CategoryTheory.EnrichedFunctor.ofDGMap.{v, u₁, u₂} : {R : Type v} →
  [inst : CommRing R] →
    {C : Type u₁} →
      {D : Type u₂} →
        [inst_1 : TauCeti.DGCategory R C] →
          [inst_2 : TauCeti.DGCategory R D] →
            (obj : C → D) →
              (map : {X Y : C} → (n : ℤ) → TauCeti.DGHom R n X Y →ₗ[R] TauCeti.DGHom R n (obj X) (obj Y)) →
                (∀ {X Y : C} (n : ℤ) (f : TauCeti.DGHom R n X Y),
                    (map (n + 1)) ((TauCeti.dgDifferential R n) f) = (TauCeti.dgDifferential R n) ((map n) f)) →
                  (∀ (X : C), (map 0) (TauCeti.dgId R X) = TauCeti.dgId R (obj X)) →
                    (∀ {X Y Z : C} {p q n : ℤ} (f : TauCeti.DGHom R p X Y) (g : TauCeti.DGHom R q Y Z) (h : p + q = n),
                        (map n) (TauCeti.dgComp R f g h) = TauCeti.dgComp R ((map p) f) ((map q) g) h) →
                      CategoryTheory.EnrichedFunctor (CochainComplex (ModuleCat R) ℤ) C D :=
fun {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} [TauCeti.DGCategory R C] [TauCeti.DGCategory R D]
    (obj : C → D) (map : {X Y : C} → (n : ℤ) → TauCeti.DGHom R n X Y →ₗ[R] TauCeti.DGHom R n (obj X) (obj Y))
    (map_dgDifferential :
      ∀ {X Y : C} (n : ℤ) (f : TauCeti.DGHom R n X Y),
        (map (n + 1)) ((TauCeti.dgDifferential R n) f) = (TauCeti.dgDifferential R n) ((map n) f))
    (map_dgId : ∀ (X : C), (map 0) (TauCeti.dgId R X) = TauCeti.dgId R (obj X))
    (map_dgComp :
      ∀ {X Y Z : C} {p q n : ℤ} (f : TauCeti.DGHom R p X Y) (g : TauCeti.DGHom R q Y Z) (h : p + q = n),
        (map n) (TauCeti.dgComp R f g h) = TauCeti.dgComp R ((map p) f) ((map q) g) h) ↦
  { obj := obj, map := fun (X Y : C) ↦ { f := fun (n : ℤ) ↦ ModuleCat.ofHom (map n), comm' := ⋯ }, map_id := ⋯,
    map_comp := ⋯ }
```

Uses: [`TauCeti.dgId`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgid), [`TauCeti.dgDifferential`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgdifferential), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgComp`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcomp), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-categorytheory-enrichedfunctor-mapdghomotopycategory"></a>
**`CategoryTheory.EnrichedFunctor.mapDGHomotopyCategory`** (line 245). The functor `H⁰(F) : H⁰(C) ⥤ H⁰(D)` induced by a DG functor `F`.

```lean
def CategoryTheory.EnrichedFunctor.mapDGHomotopyCategory.{v, u₁, u₂} : {R : Type v} →
  [inst : CommRing R] →
    {C : Type u₁} →
      {D : Type u₂} →
        [inst_1 : TauCeti.DGCategory R C] →
          [inst_2 : TauCeti.DGCategory R D] →
            CategoryTheory.EnrichedFunctor (CochainComplex (ModuleCat R) ℤ) C D →
              CategoryTheory.Functor (TauCeti.DGHomotopyCategory R C) (TauCeti.DGHomotopyCategory R D) :=
fun {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} [TauCeti.DGCategory R C] [TauCeti.DGCategory R D]
    (F : CategoryTheory.EnrichedFunctor (CochainComplex (ModuleCat R) ℤ) C D) ↦
  {
    obj := fun (X : TauCeti.DGHomotopyCategory R C) ↦
      TauCeti.DGHomotopyCategory.of R (F.obj (TauCeti.DGHomotopyCategory.underlying R X)),
    map := fun {X Y : TauCeti.DGHomotopyCategory R C} (f : X ⟶ Y) ↦
      (ModuleCat.Hom.hom
          (HomologicalComplex.homologyMap
            (F.map (TauCeti.DGHomotopyCategory.underlying R X) (TauCeti.DGHomotopyCategory.underlying R Y)) 0))
        f,
    map_id := ⋯, map_comp := ⋯ }
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.DGHomotopyCategory.underlying`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-underlying), [`TauCeti.DGHomotopyCategory.of`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-of).

<a id="def-categorytheory-enrichedfunctor-forgetcompdgclosedtohomotopyiso"></a>
**`CategoryTheory.EnrichedFunctor.forgetCompDgClosedToHomotopyIso`** (line 282). Taking the homotopy class of a closed morphism commutes with a DG functor.

```lean
def CategoryTheory.EnrichedFunctor.forgetCompDgClosedToHomotopyIso.{v, u₁, u₂} : {R : Type v} →
  [inst : CommRing R] →
    {C : Type u₁} →
      {D : Type u₂} →
        [inst_1 : TauCeti.DGCategory R C] →
          [inst_2 : TauCeti.DGCategory R D] →
            (F : CategoryTheory.EnrichedFunctor (CochainComplex (ModuleCat R) ℤ) C D) →
              F.forget.comp (TauCeti.dgClosedToHomotopy R) ≅
                (TauCeti.dgClosedToHomotopy R).comp F.mapDGHomotopyCategory :=
fun {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} [TauCeti.DGCategory R C] [TauCeti.DGCategory R D]
    (F : CategoryTheory.EnrichedFunctor (CochainComplex (ModuleCat R) ℤ) C D) ↦
  CategoryTheory.NatIso.ofComponents
    (fun (x : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) ↦
      CategoryTheory.Iso.refl ((F.forget.comp (TauCeti.dgClosedToHomotopy R)).obj x))
    ⋯
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.dgClosedToHomotopy`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedtohomotopy), [`CategoryTheory.EnrichedFunctor.mapDGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-enrichedfunctor-mapdghomotopycategory).

## File `Library/ThirdParty/TauCeti/CategoryTheory/DG/HomComplexData.lean`

<a id="def-tauceti-dgcategorydata"></a>
**`TauCeti.DGCategoryData`** (line 74). Explicit Hom-complex data for a differential graded category over `R` on the objects `C`: a Hom complex `hom X Y` for every pair of objects, bilinear composition `comp p q n h : (hom X Y).X p →ₗ[R] (hom Y Z).X q →ₗ[R] (hom X Z).X n` for `p + q = n`, in Mathlib's enriched factor order, and identities `id X` of degree zero, satisfying the graded Leibniz rule, associativity, and the unit laws on homogeneous elements.

```lean
structure TauCeti.DGCategoryData.{v, u} (R : Type v) [CommRing R] (C : Type u) : Type (max u (v + 1))
number of parameters: 3
fields:
  TauCeti.DGCategoryData.hom : C → C → CochainComplex (ModuleCat R) ℤ
  TauCeti.DGCategoryData.comp : {X Y Z : C} →
      (p q n : ℤ) → p + q = n → ↑((self.hom X Y).X p) →ₗ[R] ↑((self.hom Y Z).X q) →ₗ[R] ↑((self.hom X Z).X n)
  TauCeti.DGCategoryData.id : (X : C) → ↑((self.hom X X).X 0)
  TauCeti.DGCategoryData.d_comp : ∀ {X Y Z : C} {p q n : ℤ} (h : p + q = n) (f : ↑((self.hom X Y).X p))
      (g : ↑((self.hom Y Z).X q)),
      (ModuleCat.Hom.hom ((self.hom X Z).d n (n + 1))) (((self.comp p q n h) f) g) =
        ((self.comp (p + 1) q (n + 1) ⋯) ((ModuleCat.Hom.hom ((self.hom X Y).d p (p + 1))) f)) g +
          p.negOnePow • ((self.comp p (q + 1) (n + 1) ⋯) f) ((ModuleCat.Hom.hom ((self.hom Y Z).d q (q + 1))) g)
  TauCeti.DGCategoryData.comp_assoc : ∀ {W X Y Z : C} {p q r pq qr n : ℤ} (hpq : p + q = pq) (hqr : q + r = qr)
      (h : p + q + r = n) (f : ↑((self.hom W X).X p)) (g : ↑((self.hom X Y).X q)) (k : ↑((self.hom Y Z).X r)),
      ((self.comp pq r n ⋯) (((self.comp p q pq hpq) f) g)) k = ((self.comp p qr n ⋯) f) (((self.comp q r qr hqr) g) k)
  TauCeti.DGCategoryData.id_comp : ∀ {X Y : C} {q : ℤ} (g : ↑((self.hom X Y).X q)),
      ((self.comp 0 q q ⋯) (self.id X)) g = g
  TauCeti.DGCategoryData.comp_id : ∀ {X Y : C} {p : ℤ} (f : ↑((self.hom X Y).X p)),
      ((self.comp p 0 p ⋯) f) (self.id Y) = f
constructor:
  TauCeti.DGCategoryData.mk.{v, u} {R : Type v} [CommRing R] {C : Type u} (hom : C → C → CochainComplex (ModuleCat R) ℤ)
    (comp : {X Y Z : C} → (p q n : ℤ) → p + q = n → ↑((hom X Y).X p) →ₗ[R] ↑((hom Y Z).X q) →ₗ[R] ↑((hom X Z).X n))
    (id : (X : C) → ↑((hom X X).X 0))
    (d_comp :
      ∀ {X Y Z : C} {p q n : ℤ} (h : p + q = n) (f : ↑((hom X Y).X p)) (g : ↑((hom Y Z).X q)),
        (ModuleCat.Hom.hom ((hom X Z).d n (n + 1))) (((comp p q n h) f) g) =
          ((comp (p + 1) q (n + 1) ⋯) ((ModuleCat.Hom.hom ((hom X Y).d p (p + 1))) f)) g +
            p.negOnePow • ((comp p (q + 1) (n + 1) ⋯) f) ((ModuleCat.Hom.hom ((hom Y Z).d q (q + 1))) g))
    (comp_assoc :
      ∀ {W X Y Z : C} {p q r pq qr n : ℤ} (hpq : p + q = pq) (hqr : q + r = qr) (h : p + q + r = n)
        (f : ↑((hom W X).X p)) (g : ↑((hom X Y).X q)) (k : ↑((hom Y Z).X r)),
        ((comp pq r n ⋯) (((comp p q pq hpq) f) g)) k = ((comp p qr n ⋯) f) (((comp q r qr hqr) g) k))
    (id_comp : ∀ {X Y : C} {q : ℤ} (g : ↑((hom X Y).X q)), ((comp 0 q q ⋯) (id X)) g = g)
    (comp_id : ∀ {X Y : C} {p : ℤ} (f : ↑((hom X Y).X p)), ((comp p 0 p ⋯) f) (id Y) = f) : TauCeti.DGCategoryData R C
```

<a id="def-tauceti-dgcategorydata-compmap"></a>
**`TauCeti.DGCategoryData.compMap`** (line 118). The bidegree-`(p, q)` component of composition, as a morphism out of the tensor product of the two homogeneous modules.

```lean
def TauCeti.DGCategoryData.compMap.{v, u} : {R : Type v} →
  [inst : CommRing R] →
    {C : Type u} →
      (D : TauCeti.DGCategoryData R C) →
        (X Y Z : C) →
          (p q n : ℤ) →
            p + q = n →
              (CategoryTheory.MonoidalCategoryStruct.tensorObj ((D.hom X Y).X p) ((D.hom Y Z).X q) ⟶ (D.hom X Z).X n) :=
fun {R : Type v} [CommRing R] {C : Type u} (D : TauCeti.DGCategoryData R C) (X Y Z : C) (p q n : ℤ) (h : p + q = n) ↦
  ModuleCat.ofHom (TensorProduct.lift (D.comp p q n h))
```

Uses: [`TauCeti.DGCategoryData`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata).

<a id="def-tauceti-dgcategorydata-enrichedcomp"></a>
**`TauCeti.DGCategoryData.enrichedComp`** (line 130). Composition as a morphism of cochain complexes out of the totalized tensor product of the two Hom complexes.

```lean
def TauCeti.DGCategoryData.enrichedComp.{v, u} : {R : Type v} →
  [inst : CommRing R] →
    {C : Type u} →
      (D : TauCeti.DGCategoryData R C) →
        (X Y Z : C) → CategoryTheory.MonoidalCategoryStruct.tensorObj (D.hom X Y) (D.hom Y Z) ⟶ D.hom X Z :=
fun {R : Type v} [CommRing R] {C : Type u} (D : TauCeti.DGCategoryData R C) (X Y Z : C) ↦
  {
    f := fun (n : ℤ) ↦
      HomologicalComplex.mapBifunctorDesc
        fun (p q : ℤ) (h : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) ↦
        D.compMap X Y Z p q n h,
    comm' := ⋯ }
```

Uses: [`TauCeti.DGCategoryData`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata), [`TauCeti.DGCategoryData.compMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata-compmap).

<a id="def-tauceti-dgcategorydata-enrichedid"></a>
**`TauCeti.DGCategoryData.enrichedId`** (line 164). The identity of `X`, as a morphism from the tensor unit to the Hom complex of `X` with itself.

```lean
def TauCeti.DGCategoryData.enrichedId.{v, u} : {R : Type v} →
  [inst : CommRing R] →
    {C : Type u} →
      (D : TauCeti.DGCategoryData R C) →
        (X : C) → CategoryTheory.MonoidalCategoryStruct.tensorUnit (CochainComplex (ModuleCat R) ℤ) ⟶ D.hom X X :=
fun {R : Type v} [CommRing R] {C : Type u} (D : TauCeti.DGCategoryData R C) (X : C) ↦
  HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton R (↑((D.hom X X).1 0)) (D.id X))) ⋯
```

Uses: [`TauCeti.DGCategoryData`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata).

<a id="def-tauceti-dgcategorydata-todgcategory"></a>
**`TauCeti.DGCategoryData.toDGCategory`** (line 283). The differential graded category determined by explicit Hom-complex data.

```lean
@[instance_reducible] def TauCeti.DGCategoryData.toDGCategory.{v, u} : {R : Type v} →
  [inst : CommRing R] → {C : Type u} → TauCeti.DGCategoryData R C → TauCeti.DGCategory R C :=
fun {R : Type v} [CommRing R] {C : Type u} (D : TauCeti.DGCategoryData R C) ↦
  { Hom := D.hom, id := D.enrichedId, comp := D.enrichedComp, id_comp := ⋯, comp_id := ⋯, assoc := ⋯ }
```

Uses: [`TauCeti.DGCategoryData`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGCategoryData.enrichedId`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata-enrichedid), [`TauCeti.DGCategoryData.enrichedComp`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata-enrichedcomp).

<a id="def-tauceti-dgcategorydata-ofkeller"></a>
**`TauCeti.DGCategoryData.ofKeller`** (line 357). Explicit Hom-complex data from Keller-ordered composition.

```lean
def TauCeti.DGCategoryData.ofKeller.{v, u} : {R : Type v} →
  [inst : CommRing R] →
    {C : Type u} →
      (hom : C → C → CochainComplex (ModuleCat R) ℤ) →
        (comp :
            {X Y Z : C} → (q p n : ℤ) → q + p = n → ↑((hom Y Z).X q) →ₗ[R] ↑((hom X Y).X p) →ₗ[R] ↑((hom X Z).X n)) →
          (id : (X : C) → ↑((hom X X).X 0)) →
            (∀ {X Y Z : C} {q p n : ℤ} (h : q + p = n) (g : ↑((hom Y Z).X q)) (f : ↑((hom X Y).X p)),
                (ModuleCat.Hom.hom ((hom X Z).d n (n + 1))) (((comp q p n h) g) f) =
                  ((comp (q + 1) p (n + 1) ⋯) ((ModuleCat.Hom.hom ((hom Y Z).d q (q + 1))) g)) f +
                    q.negOnePow • ((comp q (p + 1) (n + 1) ⋯) g) ((ModuleCat.Hom.hom ((hom X Y).d p (p + 1))) f)) →
              (∀ {W X Y Z : C} {r q p rq qp n : ℤ} (hrq : r + q = rq) (hqp : q + p = qp) (h : r + q + p = n)
                  (k : ↑((hom Y Z).X r)) (g : ↑((hom X Y).X q)) (f : ↑((hom W X).X p)),
                  ((comp rq p n ⋯) (((comp r q rq hrq) k) g)) f = ((comp r qp n ⋯) k) (((comp q p qp hqp) g) f)) →
                (∀ {X Y : C} {q : ℤ} (g : ↑((hom X Y).X q)), ((comp q 0 q ⋯) g) (id X) = g) →
                  (∀ {X Y : C} {p : ℤ} (f : ↑((hom X Y).X p)), ((comp 0 p p ⋯) (id Y)) f = f) →
                    TauCeti.DGCategoryData R C :=
fun {R : Type v} [CommRing R] {C : Type u} (hom : C → C → CochainComplex (ModuleCat R) ℤ)
    (comp : {X Y Z : C} → (q p n : ℤ) → q + p = n → ↑((hom Y Z).X q) →ₗ[R] ↑((hom X Y).X p) →ₗ[R] ↑((hom X Z).X n))
    (id : (X : C) → ↑((hom X X).X 0))
    (d_comp :
      ∀ {X Y Z : C} {q p n : ℤ} (h : q + p = n) (g : ↑((hom Y Z).X q)) (f : ↑((hom X Y).X p)),
        (ModuleCat.Hom.hom ((hom X Z).d n (n + 1))) (((comp q p n h) g) f) =
          ((comp (q + 1) p (n + 1) ⋯) ((ModuleCat.Hom.hom ((hom Y Z).d q (q + 1))) g)) f +
            q.negOnePow • ((comp q (p + 1) (n + 1) ⋯) g) ((ModuleCat.Hom.hom ((hom X Y).d p (p + 1))) f))
    (comp_assoc :
      ∀ {W X Y Z : C} {r q p rq qp n : ℤ} (hrq : r + q = rq) (hqp : q + p = qp) (h : r + q + p = n)
        (k : ↑((hom Y Z).X r)) (g : ↑((hom X Y).X q)) (f : ↑((hom W X).X p)),
        ((comp rq p n ⋯) (((comp r q rq hrq) k) g)) f = ((comp r qp n ⋯) k) (((comp q p qp hqp) g) f))
    (comp_id : ∀ {X Y : C} {q : ℤ} (g : ↑((hom X Y).X q)), ((comp q 0 q ⋯) g) (id X) = g)
    (id_comp : ∀ {X Y : C} {p : ℤ} (f : ↑((hom X Y).X p)), ((comp 0 p p ⋯) (id Y)) f = f) ↦
  { hom := hom, comp := fun {X Y Z : C} (p q n : ℤ) (h : p + q = n) ↦ (p * q).negOnePow • (comp q p n ⋯).flip, id := id,
    d_comp := ⋯, comp_assoc := ⋯, id_comp := ⋯, comp_id := ⋯ }
```

Uses: [`TauCeti.DGCategoryData`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata).

## File `Library/ThirdParty/TauCeti/CategoryTheory/DG/HomotopyCategory.lean`

<a id="def-tauceti-dgcycles"></a>
**`TauCeti.dgCycles`** (line 74). The degree-zero cocycles in the Hom complex from X to Y.

```lean
def TauCeti.dgCycles.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} → [inst_1 : TauCeti.DGCategory R C] → (X Y : C) → Submodule R (TauCeti.DGHom R 0 X Y) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y : C) ↦ (TauCeti.dgDifferential R 0).ker
```

Uses: [`TauCeti.dgDifferential`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgdifferential), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dgcyclesconcreteequiv"></a>
**`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgCyclesConcreteEquiv`** (line 102). 

```lean
private def TauCeti.dgCyclesConcreteEquiv.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y : C) →
          ↥(TauCeti.dgCycles R X Y) ≃ₗ[R]
            ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1).moduleCatLeftHomologyData.K :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y : C) ↦
  { toFun := fun (f : ↥(TauCeti.dgCycles R X Y)) ↦ id f, map_add' := ⋯, map_smul' := ⋯,
    invFun := fun (f : ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1).moduleCatLeftHomologyData.K) ↦ f,
    left_inv := ⋯, right_inv := ⋯ }
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dghomotopyclass"></a>
**`TauCeti.DGHomotopyClass`** (line 117). A morphism in H⁰(C), using the canonical Mathlib homology object of the DG Hom complex.

```lean
@[reducible] def TauCeti.DGHomotopyClass.{v, u} : (R : Type v) →
  [inst : CommRing R] → {C : Type u} → [TauCeti.DGCategory R C] → C → C → ModuleCat R :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y : C) ↦
  HomologicalComplex.homology (TauCeti.dgHomComplex R X Y) 0
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dghomologyiso"></a>
**`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgHomologyIso`** (line 121). 

```lean
private def TauCeti.dgHomologyIso.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y : C) →
          TauCeti.DGHomotopyClass R X Y ≅
            (HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1).moduleCatLeftHomologyData.H :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y : C) ↦
  HomologicalComplex.homologyIsoSc' (TauCeti.dgHomComplex R X Y) (-1) 0 1 TauCeti.dgHomologyIso._proof_2✝
      TauCeti.dgHomologyIso._proof_3✝ ≪≫
    (HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1).moduleCatHomologyIso
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dghomotopyclasslinearmap"></a>
**`TauCeti.dgHomotopyClassLinearMap`** (line 127). The linear quotient map from degree-zero cocycles to homotopy classes.

```lean
def TauCeti.dgHomotopyClassLinearMap.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y : C) → ↥(TauCeti.dgCycles R X Y) →ₗ[R] ↑(TauCeti.DGHomotopyClass R X Y) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y : C) ↦
  let S := HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1;
  ModuleCat.Hom.hom (TauCeti.dgHomologyIso✝ R X Y).inv ∘ₗ
    ModuleCat.Hom.hom S.moduleCatLeftHomologyData.π ∘ₗ ↑(TauCeti.dgCyclesConcreteEquiv✝ R X Y)
```

Uses: [`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgHomologyIso`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dghomologyiso), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgCyclesConcreteEquiv`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dgcyclesconcreteequiv), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dghomotopyclass-2"></a>
**`TauCeti.dgHomotopyClass`** (line 134). The homotopy class represented by a closed degree-zero morphism.

```lean
def TauCeti.dgHomotopyClass.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y : C} → (f : TauCeti.DGHom R 0 X Y) → f ∈ TauCeti.dgCycles R X Y → ↑(TauCeti.DGHomotopyClass R X Y) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] {X Y : C} (f : TauCeti.DGHom R 0 X Y)
    (hf : f ∈ TauCeti.dgCycles R X Y) ↦
  (TauCeti.dgHomotopyClassLinearMap R X Y) ⟨f, hf⟩
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgHomotopyClassLinearMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclasslinearmap), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dgcompzero"></a>
**`TauCeti.dgCompZero`** (line 343). Composition of two degree-zero DG morphisms.

```lean
def TauCeti.dgCompZero.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y Z : C} → TauCeti.DGHom R 0 X Y → TauCeti.DGHom R 0 Y Z → TauCeti.DGHom R 0 X Z :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] {X Y Z : C} (f : TauCeti.DGHom R 0 X Y)
    (g : TauCeti.DGHom R 0 Y Z) ↦
  TauCeti.dgComp R f g TauCeti.dgCompZero._proof_1✝
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgComp`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcomp), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom).

<a id="def-tauceti-dgcyclescomp"></a>
**`TauCeti.dgCyclesComp`** (line 407). Composition restricted to degree-zero cocycles.

```lean
def TauCeti.dgCyclesComp.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y Z : C) → ↥(TauCeti.dgCycles R X Y) →ₗ[R] ↥(TauCeti.dgCycles R Y Z) →ₗ[R] ↥(TauCeti.dgCycles R X Z) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y Z : C) ↦
  LinearMap.mk₂ R
    (fun (f : ↥(TauCeti.dgCycles R X Y)) (g : ↥(TauCeti.dgCycles R Y Z)) ↦ ⟨TauCeti.dgCompZero R ↑f ↑g, ⋯⟩) ⋯ ⋯ ⋯ ⋯
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgCompZero`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcompzero), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dgconcretecyclescomp"></a>
**`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgConcreteCyclesComp`** (line 434). Composition of homotopy classes, obtained by descending DG composition through the coboundary quotients.

```lean
private def TauCeti.dgConcreteCyclesComp.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y Z : C) →
          ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1).moduleCatLeftHomologyData.K →ₗ[R]
            ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R Y Z) (-1) 0 1).moduleCatLeftHomologyData.K →ₗ[R]
              ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R X Z) (-1) 0 1).moduleCatLeftHomologyData.K :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y Z : C) ↦
  LinearMap.mk₂ R
    (fun (f : ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1).moduleCatLeftHomologyData.K)
        (g : ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R Y Z) (-1) 0 1).moduleCatLeftHomologyData.K) ↦
      (TauCeti.dgCyclesConcreteEquiv✝ R X Z)
        (((TauCeti.dgCyclesComp R X Y Z) ((TauCeti.dgCyclesConcreteEquiv✝ R X Y).symm f))
          ((TauCeti.dgCyclesConcreteEquiv✝ R Y Z).symm g)))
    ⋯ ⋯ ⋯ ⋯
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgCyclesConcreteEquiv`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dgcyclesconcreteequiv), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgCyclesComp`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcyclescomp), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dgconcretehomotopycomp"></a>
**`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgConcreteHomotopyComp`** (line 449). 

```lean
private def TauCeti.dgConcreteHomotopyComp.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y Z : C) →
          ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1).moduleCatLeftHomologyData.H →ₗ[R]
            ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R Y Z) (-1) 0 1).moduleCatLeftHomologyData.H →ₗ[R]
              ↑(HomologicalComplex.sc' (TauCeti.dgHomComplex R X Z) (-1) 0 1).moduleCatLeftHomologyData.H :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y Z : C) ↦
  let SXY := HomologicalComplex.sc' (TauCeti.dgHomComplex R X Y) (-1) 0 1;
  let SYZ := HomologicalComplex.sc' (TauCeti.dgHomComplex R Y Z) (-1) 0 1;
  let SXZ := HomologicalComplex.sc' (TauCeti.dgHomComplex R X Z) (-1) 0 1;
  LinearMap.liftQ₂ SXY.moduleCatToCycles.range SYZ.moduleCatToCycles.range
    ((TauCeti.dgConcreteCyclesComp✝ R X Y Z).compr₂ (ModuleCat.Hom.hom SXZ.moduleCatLeftHomologyData.π)) ⋯ ⋯
```

Uses: [`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgConcreteCyclesComp`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dgconcretecyclescomp), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dghomotopycomp"></a>
**`TauCeti.dgHomotopyComp`** (line 481). The bilinear composition of homotopy classes induced by DG composition.

```lean
def TauCeti.dgHomotopyComp.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y Z : C) →
          ↑(TauCeti.DGHomotopyClass R X Y) →ₗ[R]
            ↑(TauCeti.DGHomotopyClass R Y Z) →ₗ[R] ↑(TauCeti.DGHomotopyClass R X Z) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y Z : C) ↦
  LinearMap.mk₂ R
    (fun (f : ↑(TauCeti.DGHomotopyClass R X Y)) (g : ↑(TauCeti.DGHomotopyClass R Y Z)) ↦
      (CategoryTheory.ConcreteCategory.hom (TauCeti.dgHomologyIso✝ R X Z).inv)
        (((TauCeti.dgConcreteHomotopyComp✝ R X Y Z)
            ((CategoryTheory.ConcreteCategory.hom (TauCeti.dgHomologyIso✝ R X Y).hom) f))
          ((CategoryTheory.ConcreteCategory.hom (TauCeti.dgHomologyIso✝ R Y Z).hom) g)))
    ⋯ ⋯ ⋯ ⋯
```

Uses: [`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgHomologyIso`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dghomologyiso), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`_private.Library.ThirdParty.TauCeti.CategoryTheory.DG.HomotopyCategory.0.TauCeti.dgConcreteHomotopyComp`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-dg-homotopycategory-0-tauceti-dgconcretehomotopycomp), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dghomotopycategory"></a>
**`TauCeti.DGHomotopyCategory`** (line 546). The homotopy category of a differential graded category.

```lean
structure TauCeti.DGHomotopyCategory.{v, u} (R : Type v) (C : Type u) : Type u
number of parameters: 2
fields:
  TauCeti.DGHomotopyCategory.obj : C
constructor:
  TauCeti.DGHomotopyCategory.mk.{v, u} {R : Type v} {C : Type u} (obj : C) : TauCeti.DGHomotopyCategory R C
```

<a id="def-tauceti-dghomotopycategory-of"></a>
**`TauCeti.DGHomotopyCategory.of`** (line 554). Regard an object of a DG category as an object of its homotopy category.

```lean
def TauCeti.DGHomotopyCategory.of.{v, u} : (R : Type v) → {C : Type u} → C → TauCeti.DGHomotopyCategory R C :=
fun (R : Type v) {C : Type u} (X : C) ↦ { obj := X }
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory).

<a id="def-tauceti-dghomotopycategory-underlying"></a>
**`TauCeti.DGHomotopyCategory.underlying`** (line 557). Regard an object of a DG homotopy category as an object of the underlying DG category.

```lean
def TauCeti.DGHomotopyCategory.underlying.{v, u} : (R : Type v) → {C : Type u} → TauCeti.DGHomotopyCategory R C → C :=
fun (R : Type v) {C : Type u} (X : TauCeti.DGHomotopyCategory R C) ↦ X.obj
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory).

<a id="def-tauceti-dghomotopycategory-instquiver"></a>
**`TauCeti.DGHomotopyCategory.instQuiver`** (line 576). 

```lean
@[instance_reducible] def TauCeti.DGHomotopyCategory.instQuiver.{v, u} : (R : Type v) →
  [inst : CommRing R] → {C : Type u} → [TauCeti.DGCategory R C] → Quiver (TauCeti.DGHomotopyCategory R C) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] ↦
  {
    Hom := fun (X Y : TauCeti.DGHomotopyCategory R C) ↦
      ↑(TauCeti.DGHomotopyClass R (TauCeti.DGHomotopyCategory.underlying R X)
          (TauCeti.DGHomotopyCategory.underlying R Y)) }
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyCategory.underlying`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-underlying), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass).

<a id="def-tauceti-dghomotopycategory-instcategory"></a>
**`TauCeti.DGHomotopyCategory.instCategory`** (line 579). 

```lean
@[instance_reducible] def TauCeti.DGHomotopyCategory.instCategory.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} → [TauCeti.DGCategory R C] → CategoryTheory.Category.{v, u} (TauCeti.DGHomotopyCategory R C) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] ↦
  { toQuiver := TauCeti.DGHomotopyCategory.instQuiver R,
    id := fun (X : TauCeti.DGHomotopyCategory R C) ↦
      TauCeti.dgHomotopyClass R (TauCeti.dgId R (TauCeti.DGHomotopyCategory.underlying R X)) ⋯,
    comp := fun {X Y Z : TauCeti.DGHomotopyCategory R C} (f : X ⟶ Y) (g : Y ⟶ Z) ↦
      ((TauCeti.dgHomotopyComp R (TauCeti.DGHomotopyCategory.underlying R X) (TauCeti.DGHomotopyCategory.underlying R Y)
            (TauCeti.DGHomotopyCategory.underlying R Z))
          f)
        g,
    id_comp := ⋯, comp_id := ⋯, assoc := ⋯ }
```

Uses: [`TauCeti.dgId`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgid), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyCategory.instQuiver`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instquiver), [`TauCeti.DGHomotopyCategory.underlying`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-underlying), [`TauCeti.dgHomotopyComp`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycomp), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass), [`TauCeti.dgHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass-2).

<a id="def-tauceti-dghomotopycategory-instpreadditive"></a>
**`TauCeti.DGHomotopyCategory.instPreadditive`** (line 598). 

```lean
@[instance_reducible] def TauCeti.DGHomotopyCategory.instPreadditive.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} → [inst_1 : TauCeti.DGCategory R C] → CategoryTheory.Preadditive (TauCeti.DGHomotopyCategory R C) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] ↦
  {
    homGroup := fun (X Y : TauCeti.DGHomotopyCategory R C) ↦
      (TauCeti.DGHomotopyClass R (TauCeti.DGHomotopyCategory.underlying R X)
          (TauCeti.DGHomotopyCategory.underlying R Y)).isAddCommGroup,
    add_comp := ⋯, comp_add := ⋯ }
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.DGHomotopyCategory.underlying`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-underlying), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass).

<a id="def-tauceti-dghomotopycategory-instlinear"></a>
**`TauCeti.DGHomotopyCategory.instLinear`** (line 606). 

```lean
@[instance_reducible] def TauCeti.DGHomotopyCategory.instLinear.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} → [inst_1 : TauCeti.DGCategory R C] → CategoryTheory.Linear R (TauCeti.DGHomotopyCategory R C) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] ↦
  {
    homModule := fun (X Y : TauCeti.DGHomotopyCategory R C) ↦
      (TauCeti.DGHomotopyClass R (TauCeti.DGHomotopyCategory.underlying R X)
          (TauCeti.DGHomotopyCategory.underlying R Y)).isModule,
    smul_comp := ⋯, comp_smul := ⋯ }
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.DGHomotopyCategory.underlying`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-underlying), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.DGHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass).

<a id="def-tauceti-dghomotopycategory-homof"></a>
**`TauCeti.DGHomotopyCategory.homOf`** (line 626). A closed degree-zero DG morphism, regarded as a morphism in the homotopy category.

```lean
def TauCeti.DGHomotopyCategory.homOf.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y : C} →
          (f : TauCeti.DGHom R 0 X Y) →
            f ∈ TauCeti.dgCycles R X Y → (TauCeti.DGHomotopyCategory.of R X ⟶ TauCeti.DGHomotopyCategory.of R Y) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] {X Y : C} (f : TauCeti.DGHom R 0 X Y)
    (hf : f ∈ TauCeti.dgCycles R X Y) ↦
  TauCeti.dgHomotopyClass R f hf
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHomotopyCategory.instQuiver`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instquiver), [`TauCeti.DGHomotopyCategory.underlying`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-underlying), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.DGHomotopyCategory.of`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-of), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex), [`TauCeti.dgHomotopyClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopyclass-2).

## File `Library/ThirdParty/TauCeti/CategoryTheory/DG/Preadditive.lean`

<a id="def-tauceti-instaddcommgroupdgclosedhom"></a>
**`TauCeti.instAddCommGroupDGClosedHom`** (line 44). Closed morphisms form an additive group by the canonical equivalence with cocycles.

```lean
@[instance_reducible] def TauCeti.instAddCommGroupDGClosedHom.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        (X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) → AddCommGroup (X ⟶ Y) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C]
    (X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) ↦
  (TauCeti.dgClosedHomEquiv R X Y).addCommGroup
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghom), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgClosedHomEquiv`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedhomequiv), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-instpreadditivedgclosedcategory"></a>
**`TauCeti.instPreadditiveDGClosedCategory`** (line 94). The closed category is preadditive by bilinearity of degree-zero DG composition.

```lean
@[instance_reducible] def TauCeti.instPreadditiveDGClosedCategory.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        CategoryTheory.Preadditive (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] ↦
  { homGroup := fun (X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) C) ↦ inferInstance,
    add_comp := ⋯, comp_add := ⋯ }
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategory), [`TauCeti.instAddCommGroupDGClosedHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-instaddcommgroupdgclosedhom).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/ExactStructure.lean`

<a id="def-tauceti-conflationclass"></a>
**`TauCeti.ConflationClass`** (line 77). An isomorphism-closed class of kernel--cokernel pairs in a preadditive category.

```lean
structure TauCeti.ConflationClass.{v, u} (C : Type u) [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Preadditive C] : Type (max u v)
number of parameters: 3
fields:
  TauCeti.ConflationClass.Conflation : CategoryTheory.ObjectProperty (CategoryTheory.ShortComplex C)
  TauCeti.ConflationClass.isKernelCokernelPair : ∀ (S : CategoryTheory.ShortComplex C),
      self.Conflation S → TauCeti.IsKernelCokernelPair S
  TauCeti.ConflationClass.isClosedUnderIsomorphisms : self.Conflation.IsClosedUnderIsomorphisms
constructor:
  TauCeti.ConflationClass.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    (Conflation : CategoryTheory.ObjectProperty (CategoryTheory.ShortComplex C))
    (isKernelCokernelPair : ∀ (S : CategoryTheory.ShortComplex C), Conflation S → TauCeti.IsKernelCokernelPair S)
    (isClosedUnderIsomorphisms : Conflation.IsClosedUnderIsomorphisms) : TauCeti.ConflationClass C
```

Uses: [`TauCeti.IsKernelCokernelPair`](VERIFY-DEFINITIONS-4.md#def-tauceti-iskernelcokernelpair).

<a id="def-tauceti-conflationclass-inflations"></a>
**`TauCeti.ConflationClass.inflations`** (line 101). The inflations: the morphisms occurring as the first map of a conflation.

```lean
def TauCeti.ConflationClass.inflations.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → TauCeti.ConflationClass C → CategoryTheory.MorphismProperty C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (E : TauCeti.ConflationClass C)
    (x Y : C) (i : x ⟶ Y) ↦
  ∃ (Z : C) (p : Y ⟶ Z) (zero : CategoryTheory.CategoryStruct.comp i p = 0),
    E.Conflation { X₁ := x, X₂ := Y, X₃ := Z, f := i, g := p, zero := zero }
```

Uses: [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass).

<a id="def-tauceti-conflationclass-deflations"></a>
**`TauCeti.ConflationClass.deflations`** (line 105). The deflations: the morphisms occurring as the second map of a conflation.

```lean
def TauCeti.ConflationClass.deflations.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → TauCeti.ConflationClass C → CategoryTheory.MorphismProperty C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (E : TauCeti.ConflationClass C)
    (Y x : C) (p : Y ⟶ x) ↦
  ∃ (X : C) (i : X ⟶ Y) (zero : CategoryTheory.CategoryStruct.comp i p = 0),
    E.Conflation { X₁ := X, X₂ := Y, X₃ := x, f := i, g := p, zero := zero }
```

Uses: [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass).

<a id="def-tauceti-conflationclass-isinflation"></a>
**`TauCeti.ConflationClass.IsInflation`** (line 109). A morphism is an inflation when it is the first map of a conflation.

```lean
@[reducible] def TauCeti.ConflationClass.IsInflation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → TauCeti.ConflationClass C → {X Y : C} → (X ⟶ Y) → Prop :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (E : TauCeti.ConflationClass C)
    {X Y : C} (i : X ⟶ Y) ↦
  E.inflations i
```

Uses: [`TauCeti.ConflationClass.inflations`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-inflations), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass).

<a id="def-tauceti-conflationclass-isdeflation"></a>
**`TauCeti.ConflationClass.IsDeflation`** (line 112). A morphism is a deflation when it is the second map of a conflation.

```lean
@[reducible] def TauCeti.ConflationClass.IsDeflation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → TauCeti.ConflationClass C → {Y Z : C} → (Y ⟶ Z) → Prop :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (E : TauCeti.ConflationClass C)
    {Y Z : C} (p : Y ⟶ Z) ↦
  E.deflations p
```

Uses: [`TauCeti.ConflationClass.deflations`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-deflations), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass).

<a id="def-tauceti-exactstructure"></a>
**`TauCeti.ExactStructure`** (line 242). A Quillen exact structure on an additive category, in the self-dual E0/E1/E2 presentation.

```lean
structure TauCeti.ExactStructure.{v, u} (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
  [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] : Type (max u v)
number of parameters: 5
parents:
  TauCeti.ExactStructure.toConflationClass : TauCeti.ConflationClass C
fields:
  TauCeti.ConflationClass.Conflation : CategoryTheory.ObjectProperty (CategoryTheory.ShortComplex C)
  TauCeti.ConflationClass.isKernelCokernelPair : ∀ (S : CategoryTheory.ShortComplex C),
      self.Conflation S → TauCeti.IsKernelCokernelPair S
  TauCeti.ConflationClass.isClosedUnderIsomorphisms : self.Conflation.IsClosedUnderIsomorphisms
  TauCeti.ExactStructure.isInflation_id : ∀ (X : C), self.IsInflation (CategoryTheory.CategoryStruct.id X)
  TauCeti.ExactStructure.isDeflation_id : ∀ (X : C), self.IsDeflation (CategoryTheory.CategoryStruct.id X)
  TauCeti.ExactStructure.isInflation_comp : ∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z),
      self.IsInflation i → self.IsInflation j → self.IsInflation (CategoryTheory.CategoryStruct.comp i j)
  TauCeti.ExactStructure.isDeflation_comp : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
      self.IsDeflation p → self.IsDeflation q → self.IsDeflation (CategoryTheory.CategoryStruct.comp p q)
  TauCeti.ExactStructure.hasPushouts_inflations : self.inflations.HasPushouts
  TauCeti.ExactStructure.isStableUnderCobaseChange_inflations : self.inflations.IsStableUnderCobaseChange
  TauCeti.ExactStructure.hasPullbacks_deflations : self.deflations.HasPullbacks
  TauCeti.ExactStructure.isStableUnderBaseChange_deflations : self.deflations.IsStableUnderBaseChange
constructor:
  TauCeti.ExactStructure.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    (toConflationClass : TauCeti.ConflationClass C)
    (isInflation_id : ∀ (X : C), toConflationClass.IsInflation (CategoryTheory.CategoryStruct.id X))
    (isDeflation_id : ∀ (X : C), toConflationClass.IsDeflation (CategoryTheory.CategoryStruct.id X))
    (isInflation_comp :
      ∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z),
        toConflationClass.IsInflation i →
          toConflationClass.IsInflation j → toConflationClass.IsInflation (CategoryTheory.CategoryStruct.comp i j))
    (isDeflation_comp :
      ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
        toConflationClass.IsDeflation p →
          toConflationClass.IsDeflation q → toConflationClass.IsDeflation (CategoryTheory.CategoryStruct.comp p q))
    (hasPushouts_inflations : toConflationClass.inflations.HasPushouts)
    (isStableUnderCobaseChange_inflations : toConflationClass.inflations.IsStableUnderCobaseChange)
    (hasPullbacks_deflations : toConflationClass.deflations.HasPullbacks)
    (isStableUnderBaseChange_deflations : toConflationClass.deflations.IsStableUnderBaseChange) :
    TauCeti.ExactStructure C
field notation resolution order:
  TauCeti.ExactStructure, TauCeti.ConflationClass
```

Uses: [`TauCeti.ConflationClass.IsDeflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-isdeflation), [`TauCeti.ConflationClass.inflations`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-inflations), [`TauCeti.ConflationClass.deflations`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-deflations), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ConflationClass.IsInflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-isinflation).

<a id="def-tauceti-exactstructure-isinflation"></a>
**`TauCeti.ExactStructure.IsInflation`** (line 284). The predicate that a morphism is the first map of a distinguished conflation.

```lean
@[reducible] def TauCeti.ExactStructure.IsInflation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          TauCeti.ExactStructure C → {X Y : C} → (X ⟶ Y) → Prop :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] (E : TauCeti.ExactStructure C)
    {X Y : C} (i : X ⟶ Y) ↦
  E.IsInflation i
```

Uses: [`TauCeti.ConflationClass.IsInflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-isinflation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-isdeflation"></a>
**`TauCeti.ExactStructure.IsDeflation`** (line 288). The predicate that a morphism is the second map of a distinguished conflation.

```lean
@[reducible] def TauCeti.ExactStructure.IsDeflation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          TauCeti.ExactStructure C → {Y Z : C} → (Y ⟶ Z) → Prop :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] (E : TauCeti.ExactStructure C)
    {Y Z : C} (p : Y ⟶ Z) ↦
  E.IsDeflation p
```

Uses: [`TauCeti.ConflationClass.IsDeflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-isdeflation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Frobenius.lean`

<a id="def-tauceti-exactstructure-isfrobenius"></a>
**`TauCeti.ExactStructure.IsFrobenius`** (line 56). A Frobenius exact structure has enough relative projectives and injectives, and these two classes of objects coincide.

```lean
structure TauCeti.ExactStructure.IsFrobenius.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
  (E : TauCeti.ExactStructure C) : Prop
number of parameters: 6
fields:
  TauCeti.ExactStructure.IsFrobenius.enoughProjectives : E.EnoughProjectives
  TauCeti.ExactStructure.IsFrobenius.enoughInjectives : E.EnoughInjectives
  TauCeti.ExactStructure.IsFrobenius.projective_iff_injective : ∀ (X : C), E.isProjective X ↔ E.isInjective X
constructor:
  TauCeti.ExactStructure.IsFrobenius.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
    [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    {E : TauCeti.ExactStructure C} (enoughProjectives : E.EnoughProjectives) (enoughInjectives : E.EnoughInjectives)
    (projective_iff_injective : ∀ (X : C), E.isProjective X ↔ E.isInjective X) : E.IsFrobenius
```

Uses: [`TauCeti.ExactStructure.isInjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isinjective), [`TauCeti.ExactStructure.EnoughProjectives`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-enoughprojectives), [`TauCeti.ExactStructure.EnoughInjectives`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-enoughinjectives), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.isProjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isprojective).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Injective.lean`

<a id="def-tauceti-exactstructure-isinjective"></a>
**`TauCeti.ExactStructure.isInjective`** (line 64). The objects injective relative to `E`: maps into such an object extend across every inflation of the exact structure.

```lean
def TauCeti.ExactStructure.isInjective.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          TauCeti.ExactStructure C → CategoryTheory.ObjectProperty C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] (E : TauCeti.ExactStructure C)
    (I : C) ↦
  ∀ ⦃X Y : C⦄ {i : X ⟶ Y}, E.IsInflation i → ∀ (f : X ⟶ I), ∃ (g : Y ⟶ I), CategoryTheory.CategoryStruct.comp i g = f
```

Uses: [`TauCeti.ExactStructure.IsInflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isinflation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-isinjective-factorthru"></a>
**`TauCeti.ExactStructure.isInjective.factorThru`** (line 77). The chosen extension of `f : X ⟶ I` across an inflation `i : X ⟶ Y`.

```lean
def TauCeti.ExactStructure.isInjective.factorThru.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            {I : C} → E.isInjective I → {X Y : C} → {i : X ⟶ Y} → E.IsInflation i → (X ⟶ I) → (Y ⟶ I) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    {I : C} (hI : E.isInjective I) {X Y : C} {i : X ⟶ Y} (hi : E.IsInflation i) (f : X ⟶ I) ↦
  ⋯.choose
```

Uses: [`TauCeti.ExactStructure.isInjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isinjective), [`TauCeti.ExactStructure.IsInflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isinflation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-injectivepresentation"></a>
**`TauCeti.ExactStructure.InjectivePresentation`** (line 179). An injective presentation of `X` relative to `E` is a conflation `X → I → K` whose middle term is `E`-injective.

```lean
structure TauCeti.ExactStructure.InjectivePresentation.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
  (E : TauCeti.ExactStructure C) (X : C) : Type (max u v)
number of parameters: 7
fields:
  TauCeti.ExactStructure.InjectivePresentation.I : C
  TauCeti.ExactStructure.InjectivePresentation.K : C
  TauCeti.ExactStructure.InjectivePresentation.i : X ⟶ self.I
  TauCeti.ExactStructure.InjectivePresentation.p : self.I ⟶ self.K
  TauCeti.ExactStructure.InjectivePresentation.zero : CategoryTheory.CategoryStruct.comp self.i self.p = 0
  TauCeti.ExactStructure.InjectivePresentation.conflation : E.Conflation
      { X₁ := X, X₂ := self.I, X₃ := self.K, f := self.i, g := self.p, zero := ⋯ }
  TauCeti.ExactStructure.InjectivePresentation.isInjective : E.isInjective self.I
constructor:
  TauCeti.ExactStructure.InjectivePresentation.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
    [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    {E : TauCeti.ExactStructure C} {X : C} (I K : C) (i : X ⟶ I) (p : I ⟶ K)
    (zero : CategoryTheory.CategoryStruct.comp i p = 0)
    (conflation : E.Conflation { X₁ := X, X₂ := I, X₃ := K, f := i, g := p, zero := zero })
    (isInjective : E.isInjective I) : E.InjectivePresentation X
```

Uses: [`TauCeti.ExactStructure.isInjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isinjective), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-enoughinjectives"></a>
**`TauCeti.ExactStructure.EnoughInjectives`** (line 197). An exact structure has enough injectives if every object admits a relative injective presentation.

```lean
structure TauCeti.ExactStructure.EnoughInjectives.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
  (E : TauCeti.ExactStructure C) : Prop
number of parameters: 6
fields:
  TauCeti.ExactStructure.EnoughInjectives.presentation : ∀ (X : C), Nonempty (E.InjectivePresentation X)
constructor:
  TauCeti.ExactStructure.EnoughInjectives.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
    [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    {E : TauCeti.ExactStructure C} (presentation : ∀ (X : C), Nonempty (E.InjectivePresentation X)) : E.EnoughInjectives
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-injectivepresentation-middlemap"></a>
**`TauCeti.ExactStructure.InjectivePresentation.middleMap`** (line 255). The extension of `f : X ⟶ Y` to the injective middle terms of relative injective presentations `P` of `X` and `Q` of `Y`, chosen by relative injectivity of `Q.I`.

```lean
def TauCeti.ExactStructure.InjectivePresentation.middleMap.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            {X Y : C} → (P : E.InjectivePresentation X) → (Q : E.InjectivePresentation Y) → (X ⟶ Y) → (P.I ⟶ Q.I) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    {X Y : C} (P : E.InjectivePresentation X) (Q : E.InjectivePresentation Y) (f : X ⟶ Y) ↦
  ⋯.factorThru ⋯ (CategoryTheory.CategoryStruct.comp f Q.i)
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure.isInjective.factorThru`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isinjective-factorthru), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-injectivepresentation-cokernelmap"></a>
**`TauCeti.ExactStructure.InjectivePresentation.cokernelMap`** (line 267). The morphism induced by `f : X ⟶ Y` on the cokernel terms of relative injective presentations, through the chosen extension `TauCeti.ExactStructure.InjectivePresentation.middleMap` of the injective middle terms.

```lean
def TauCeti.ExactStructure.InjectivePresentation.cokernelMap.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            {X Y : C} → (P : E.InjectivePresentation X) → (Q : E.InjectivePresentation Y) → (X ⟶ Y) → (P.K ⟶ Q.K) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    {X Y : C} (P : E.InjectivePresentation X) (Q : E.InjectivePresentation Y) (f : X ⟶ Y) ↦
  ⋯.desc (CategoryTheory.CategoryStruct.comp (P.middleMap Q f) Q.p) ⋯
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation.middleMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation-middlemap), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.IsKernelCokernelPair.desc`](VERIFY-DEFINITIONS-4.md#def-tauceti-iskernelcokernelpair-desc), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-enoughinjectives-injectivepresentation"></a>
**`TauCeti.ExactStructure.EnoughInjectives.injectivePresentation`** (line 297). Choose a relative injective presentation from enough relative injectives.

```lean
def TauCeti.ExactStructure.EnoughInjectives.injectivePresentation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} → E.EnoughInjectives → (X : C) → E.InjectivePresentation X :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (h : E.EnoughInjectives) (X : C) ↦
  ⋯.some
```

Uses: [`TauCeti.ExactStructure.EnoughInjectives`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-enoughinjectives), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/KernelCokernelPair.lean`

<a id="def-tauceti-iskernelcokernelpair"></a>
**`TauCeti.IsKernelCokernelPair`** (line 112). A short complex `S : X₁ ⟶ X₂ ⟶ X₃` is a kernel–cokernel pair when `S.f` is a kernel of `S.g` and `S.g` is a cokernel of `S.f`.

```lean
structure TauCeti.IsKernelCokernelPair.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Limits.HasZeroMorphisms C] (S : CategoryTheory.ShortComplex C) : Prop
number of parameters: 4
fields:
  TauCeti.IsKernelCokernelPair.nonempty_fIsKernel : Nonempty
      (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι S.f ⋯))
  TauCeti.IsKernelCokernelPair.nonempty_gIsCokernel : Nonempty
      (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ S.g ⋯))
constructor:
  TauCeti.IsKernelCokernelPair.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
    [CategoryTheory.Limits.HasZeroMorphisms C] {S : CategoryTheory.ShortComplex C}
    (nonempty_fIsKernel : Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι S.f ⋯)))
    (nonempty_gIsCokernel :
      Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ S.g ⋯))) :
    TauCeti.IsKernelCokernelPair S
```

<a id="def-tauceti-iskernelcokernelpair-giscokernel"></a>
**`TauCeti.IsKernelCokernelPair.gIsCokernel`** (line 128). The universal property exhibiting `S.g` as a cokernel of `S.f`.

```lean
def TauCeti.IsKernelCokernelPair.gIsCokernel.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroMorphisms C] →
      {S : CategoryTheory.ShortComplex C} →
        TauCeti.IsKernelCokernelPair S →
          CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ S.g ⋯) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroMorphisms C]
    {S : CategoryTheory.ShortComplex C} (h : TauCeti.IsKernelCokernelPair S) ↦
  ⋯.some
```

Uses: [`TauCeti.IsKernelCokernelPair`](VERIFY-DEFINITIONS-4.md#def-tauceti-iskernelcokernelpair).

<a id="def-tauceti-iskernelcokernelpair-desc"></a>
**`TauCeti.IsKernelCokernelPair.desc`** (line 162). The factorization through the cokernel `S.g` of a morphism out of `S.X₂` killed by `S.f`.

```lean
def TauCeti.IsKernelCokernelPair.desc.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroMorphisms C] →
      {S : CategoryTheory.ShortComplex C} →
        {A : C} →
          TauCeti.IsKernelCokernelPair S → (k : S.X₂ ⟶ A) → CategoryTheory.CategoryStruct.comp S.f k = 0 → (S.X₃ ⟶ A) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroMorphisms C]
    {S : CategoryTheory.ShortComplex C} {A : C} (h : TauCeti.IsKernelCokernelPair S) (k : S.X₂ ⟶ A)
    (hk : CategoryTheory.CategoryStruct.comp S.f k = 0) ↦
  ↑(CategoryTheory.Limits.CokernelCofork.IsColimit.desc' h.gIsCokernel k hk)
```

Uses: [`TauCeti.IsKernelCokernelPair`](VERIFY-DEFINITIONS-4.md#def-tauceti-iskernelcokernelpair), [`TauCeti.IsKernelCokernelPair.gIsCokernel`](VERIFY-DEFINITIONS-4.md#def-tauceti-iskernelcokernelpair-giscokernel).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Projective.lean`

<a id="def-tauceti-exactstructure-isprojective"></a>
**`TauCeti.ExactStructure.isProjective`** (line 135). The objects that are projective relative to the exact structure `E`: those `Q` for which every morphism out of `Q` factors through every deflation of `E`.

```lean
def TauCeti.ExactStructure.isProjective.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          TauCeti.ExactStructure C → CategoryTheory.ObjectProperty C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] (E : TauCeti.ExactStructure C)
    (Q : C) ↦
  ∀ ⦃X Y : C⦄ {p : X ⟶ Y}, E.IsDeflation p → ∀ (f : Q ⟶ Y), ∃ (g : Q ⟶ X), CategoryTheory.CategoryStruct.comp g p = f
```

Uses: [`TauCeti.ExactStructure.IsDeflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isdeflation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-projectivepresentation"></a>
**`TauCeti.ExactStructure.ProjectivePresentation`** (line 276). A projective presentation of `X` relative to `E` is a conflation `K → P → X` whose middle term is `E`-projective.

```lean
structure TauCeti.ExactStructure.ProjectivePresentation.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
  (E : TauCeti.ExactStructure C) (X : C) : Type (max u v)
number of parameters: 7
fields:
  TauCeti.ExactStructure.ProjectivePresentation.K : C
  TauCeti.ExactStructure.ProjectivePresentation.P : C
  TauCeti.ExactStructure.ProjectivePresentation.i : self.K ⟶ self.P
  TauCeti.ExactStructure.ProjectivePresentation.p : self.P ⟶ X
  TauCeti.ExactStructure.ProjectivePresentation.zero : CategoryTheory.CategoryStruct.comp self.i self.p = 0
  TauCeti.ExactStructure.ProjectivePresentation.conflation : E.Conflation
      { X₁ := self.K, X₂ := self.P, X₃ := X, f := self.i, g := self.p, zero := ⋯ }
  TauCeti.ExactStructure.ProjectivePresentation.isProjective : E.isProjective self.P
constructor:
  TauCeti.ExactStructure.ProjectivePresentation.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
    [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    {E : TauCeti.ExactStructure C} {X : C} (K P : C) (i : K ⟶ P) (p : P ⟶ X)
    (zero : CategoryTheory.CategoryStruct.comp i p = 0)
    (conflation : E.Conflation { X₁ := K, X₂ := P, X₃ := X, f := i, g := p, zero := zero })
    (isProjective : E.isProjective P) : E.ProjectivePresentation X
```

Uses: [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.isProjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isprojective).

<a id="def-tauceti-exactstructure-enoughprojectives"></a>
**`TauCeti.ExactStructure.EnoughProjectives`** (line 294). An exact structure has enough projectives if every object admits a relative projective presentation.

```lean
structure TauCeti.ExactStructure.EnoughProjectives.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
  (E : TauCeti.ExactStructure C) : Prop
number of parameters: 6
fields:
  TauCeti.ExactStructure.EnoughProjectives.presentation : ∀ (X : C), Nonempty (E.ProjectivePresentation X)
constructor:
  TauCeti.ExactStructure.EnoughProjectives.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
    [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    {E : TauCeti.ExactStructure C} (presentation : ∀ (X : C), Nonempty (E.ProjectivePresentation X)) :
    E.EnoughProjectives
```

Uses: [`TauCeti.ExactStructure.ProjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivepresentation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Split.lean`

<a id="def-tauceti-conflationclass-split"></a>
**`TauCeti.ConflationClass.split`** (line 105). The class of short complexes admitting a splitting.

```lean
def TauCeti.ConflationClass.split.{v, u} : (C : Type u) →
  [inst : CategoryTheory.Category.{v, u} C] → [inst_1 : CategoryTheory.Preadditive C] → TauCeti.ConflationClass C :=
fun (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] ↦
  { Conflation := fun (S : CategoryTheory.ShortComplex C) ↦ Nonempty S.Splitting, isKernelCokernelPair := ⋯,
    isClosedUnderIsomorphisms := ⋯ }
```

Uses: [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass).

<a id="def-tauceti-exactstructure-split"></a>
**`TauCeti.ExactStructure.split`** (line 304). The split exact structure on an additive category: its conflations are the short complexes admitting a splitting.

```lean
def TauCeti.ExactStructure.split.{v, u} : (C : Type u) →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] → TauCeti.ExactStructure C :=
fun (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] ↦
  let __ConflationClass := TauCeti.ConflationClass.split C;
  { toConflationClass := __ConflationClass, isInflation_id := ⋯, isDeflation_id := ⋯, isInflation_comp := ⋯,
    isDeflation_comp := ⋯, hasPushouts_inflations := ⋯, isStableUnderCobaseChange_inflations := ⋯,
    hasPullbacks_deflations := ⋯, isStableUnderBaseChange_deflations := ⋯ }
```

Uses: [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ConflationClass.IsDeflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-isdeflation), [`TauCeti.ConflationClass.split`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-split), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ConflationClass.IsInflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass-isinflation).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Basic.lean`

<a id="def-tauceti-exactstructure-projectivestableideal"></a>
**`TauCeti.ExactStructure.projectiveStableIdeal`** (line 127). The ideal generated by morphisms factoring through relative projective objects.

```lean
def TauCeti.ExactStructure.projectiveStableIdeal.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] → TauCeti.ExactStructure C → TauCeti.MorphismIdeal C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) ↦
  E.isProjective.factorIdeal
```

Uses: [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`CategoryTheory.ObjectProperty.factorIdeal`](VERIFY-DEFINITIONS-4.md#def-categorytheory-objectproperty-factorideal), [`TauCeti.ExactStructure.isProjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isprojective).

<a id="def-tauceti-exactstructure-projectivestablecategory"></a>
**`TauCeti.ExactStructure.ProjectiveStableCategory`** (line 132). The projective stable category of `E`, formed by quotienting morphisms by those factoring through relative projectives.

```lean
@[reducible] def TauCeti.ExactStructure.ProjectiveStableCategory.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] → TauCeti.ExactStructure C → Type u :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) ↦
  E.projectiveStableIdeal.Quotient
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.MorphismIdeal.Quotient`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-quotient).

<a id="def-tauceti-exactstructure-projectivestablefunctor"></a>
**`TauCeti.ExactStructure.projectiveStableFunctor`** (line 137). The quotient functor from an exact category to its projective stable category.

```lean
@[reducible] def TauCeti.ExactStructure.projectiveStableFunctor.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          (E : TauCeti.ExactStructure C) → CategoryTheory.Functor C E.ProjectiveStableCategory :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) ↦
  E.projectiveStableIdeal.quotientFunctor
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.MorphismIdeal.quotientFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-quotientfunctor), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Connecting.lean`

<a id="def-tauceti-exactstructure-isfrobenius-connectingmiddlemap"></a>
**`TauCeti.ExactStructure.IsFrobenius.connectingMiddleMap`** (line 95). A chosen extension `Y ⟶ I(X)` of the suspension inflation `X ⟶ I(X)` along the inflation `X ⟶ Y` of a conflation `X ⟶ Y ⟶ Z`.

```lean
def TauCeti.ExactStructure.IsFrobenius.connectingMiddleMap.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              {S : CategoryTheory.ShortComplex C} → E.Conflation S → (S.X₂ ⟶ hE.suspensionInjective S.X₁) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) {S : CategoryTheory.ShortComplex C} (hS : E.Conflation S) ↦
  ⋯.factorThru ⋯ (hE.suspensionInflation S.X₁)
```

Uses: [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ExactStructure.IsFrobenius.suspensionInjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensioninjective), [`TauCeti.ExactStructure.isInjective.factorThru`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isinjective-factorthru), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure.IsFrobenius.suspensionInflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensioninflation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionpresentation), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation).

<a id="def-tauceti-exactstructure-isfrobenius-connectingmap"></a>
**`TauCeti.ExactStructure.IsFrobenius.connectingMap`** (line 108). The connecting map `Z ⟶ ΣX` of a conflation `X ⟶ Y ⟶ Z`, induced on cokernels by the chosen extension `Y ⟶ I(X)`.

```lean
def TauCeti.ExactStructure.IsFrobenius.connectingMap.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              {S : CategoryTheory.ShortComplex C} → E.Conflation S → (S.X₃ ⟶ hE.suspensionObj S.X₁) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) {S : CategoryTheory.ShortComplex C} (hS : E.Conflation S) ↦
  ⋯.desc (CategoryTheory.CategoryStruct.comp (hE.connectingMiddleMap hS) (hE.suspensionDeflation S.X₁)) ⋯
```

Uses: [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ExactStructure.IsFrobenius.suspensionInjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensioninjective), [`TauCeti.ExactStructure.IsFrobenius.suspensionObj`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionobj), [`TauCeti.IsKernelCokernelPair.desc`](VERIFY-DEFINITIONS-4.md#def-tauceti-iskernelcokernelpair-desc), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure.IsFrobenius.suspensionDeflation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensiondeflation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.connectingMiddleMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-connectingmiddlemap).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Presentation.lean`

<a id="def-tauceti-exactstructure-injectivepresentation-projectivestableiso"></a>
**`TauCeti.ExactStructure.InjectivePresentation.projectiveStableIso`** (line 114). The canonical isomorphism, in the projective stable category, between the cokernel terms of two relative injective presentations of the same object with relatively projective middle terms.

```lean
def TauCeti.ExactStructure.InjectivePresentation.projectiveStableIso.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            {X : C} →
              (P Q : E.InjectivePresentation X) →
                E.isProjective P.I →
                  E.isProjective Q.I → (E.projectiveStableFunctor.obj P.K ≅ E.projectiveStableFunctor.obj Q.K) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    {X : C} (P Q : E.InjectivePresentation X) (hP : E.isProjective P.I) (hQ : E.isProjective Q.I) ↦
  { hom := E.projectiveStableFunctor.map (P.cokernelMap Q (CategoryTheory.CategoryStruct.id X)),
    inv := E.projectiveStableFunctor.map (Q.cokernelMap P (CategoryTheory.CategoryStruct.id X)), hom_inv_id := ⋯,
    inv_hom_id := ⋯ }
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.InjectivePresentation.cokernelMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation-cokernelmap), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.projectiveStableFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablefunctor), [`TauCeti.ExactStructure.isProjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isprojective).

<a id="def-tauceti-exactstructure-suspensiontostableofpresentations"></a>
**`TauCeti.ExactStructure.suspensionToStableOfPresentations`** (line 162). The functor to the projective stable category sending an object to the cokernel term of a chosen relative injective presentation with relatively projective middle term, and a morphism to the morphism it induces there.

```lean
def TauCeti.ExactStructure.suspensionToStableOfPresentations.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          (E : TauCeti.ExactStructure C) →
            (P : (X : C) → E.InjectivePresentation X) →
              (∀ (X : C), E.isProjective (P X).I) → CategoryTheory.Functor C E.ProjectiveStableCategory :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] (E : TauCeti.ExactStructure C)
    (P : (X : C) → E.InjectivePresentation X) (hP : ∀ (X : C), E.isProjective (P X).I) ↦
  { obj := fun (X : C) ↦ E.projectiveStableFunctor.obj (P X).K,
    map := fun {X Y : C} (f : X ⟶ Y) ↦ E.projectiveStableFunctor.map ((P X).cokernelMap (P Y) f), map_id := ⋯,
    map_comp := ⋯ }
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.InjectivePresentation.cokernelMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation-cokernelmap), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.projectiveStableFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablefunctor), [`TauCeti.ExactStructure.isProjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isprojective).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Pretriangulated.lean`

<a id="def-tauceti-exactstructure-isfrobenius-stablepretriangulated"></a>
**`TauCeti.ExactStructure.IsFrobenius.stablePretriangulated`** (line 81). Happel's theorem, pretriangulated part.

```lean
@[instance_reducible] def TauCeti.ExactStructure.IsFrobenius.stablePretriangulated.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) → CategoryTheory.Pretriangulated E.ProjectiveStableCategory :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) ↦
  { distinguishedTriangles := hE.stableDistinguishedTriangles, isomorphic_distinguished := ⋯,
    contractible_distinguished := ⋯, distinguished_cocone_triangle := ⋯, rotate_distinguished_triangle := ⋯,
    complete_distinguished_triangle_morphism := ⋯ }
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.MorphismIdeal.instPreadditiveQuotient`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-instpreadditivequotient), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure.IsFrobenius.stableDistinguishedTriangles`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stabledistinguishedtriangles), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.stableHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablehasshift).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Shift.lean`

<a id="def-tauceti-exactstructure-isfrobenius-stablehasshift"></a>
**`TauCeti.ExactStructure.IsFrobenius.stableHasShift`** (line 75). The shift by `ℤ` on the stable category of a Frobenius exact structure generated by the stable suspension autoequivalence.

```lean
@[instance_reducible] def TauCeti.ExactStructure.IsFrobenius.stableHasShift.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} → E.IsFrobenius → CategoryTheory.HasShift E.ProjectiveStableCategory ℤ :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) ↦
  hE.stableSuspension.asEquivalence.hasShift
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`CategoryTheory.Equivalence.hasShift`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-hasshift), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-exactstructure-isfrobenius-stableshiftfunctoroneiso"></a>
**`TauCeti.ExactStructure.IsFrobenius.stableShiftFunctorOneIso`** (line 81). The shift by `1` on the stable category of a Frobenius exact structure is stable suspension.

```lean
def TauCeti.ExactStructure.IsFrobenius.stableShiftFunctorOneIso.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) → CategoryTheory.shiftFunctor E.ProjectiveStableCategory 1 ≅ hE.stableSuspension :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) ↦
  hE.stableSuspension.asEquivalence.shiftFunctorOneIso
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`CategoryTheory.Equivalence.shiftFunctorOneIso`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-shiftfunctoroneiso), [`TauCeti.ExactStructure.IsFrobenius.stableHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablehasshift).

<a id="def-tauceti-exactstructure-isfrobenius-commshiftofintertwiningstablesuspensionshift"></a>
**`TauCeti.ExactStructure.IsFrobenius.commShiftOfIntertwiningStableSuspensionShift`** (line 88). A functor identifying stable suspension with an existing target shift by one commutes coherently with all stable shifts and that target shift.

```lean
@[instance_reducible] def TauCeti.ExactStructure.IsFrobenius.commShiftOfIntertwiningStableSuspensionShift.{v, v', u, u'} : {C :
    Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              {D : Type u'} →
                [inst_4 : CategoryTheory.Category.{v', u'} D] →
                  [inst_5 : CategoryTheory.HasShift D ℤ] →
                    (F : CategoryTheory.Functor E.ProjectiveStableCategory D) →
                      (hE.stableSuspension.comp F ≅ F.comp (CategoryTheory.shiftFunctor D 1)) → F.CommShift ℤ :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) {D : Type u'} [CategoryTheory.Category.{v', u'} D] [CategoryTheory.HasShift D ℤ]
    (F : CategoryTheory.Functor E.ProjectiveStableCategory D)
    (α : hE.stableSuspension.comp F ≅ F.comp (CategoryTheory.shiftFunctor D 1)) ↦
  id (TauCeti.Shift.commShiftOfIntertwiningToShift E.ProjectiveStableCategory hE.stableSuspension.asEquivalence F α)
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.Shift.commShiftOfIntertwiningToShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-commshiftofintertwiningtoshift), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.stableHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablehasshift).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Suspension.lean`

<a id="def-tauceti-exactstructure-isfrobenius-suspensionpresentation"></a>
**`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`** (line 71). The chosen conflation `X ⟶ I(X) ⟶ ΣX` used to construct suspension.

```lean
def TauCeti.ExactStructure.IsFrobenius.suspensionPresentation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} → E.IsFrobenius → (X : C) → E.InjectivePresentation X :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) (X : C) ↦
  ⋯.injectivePresentation X
```

Uses: [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.EnoughInjectives.injectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-enoughinjectives-injectivepresentation).

<a id="def-tauceti-exactstructure-isfrobenius-suspensioninjective"></a>
**`TauCeti.ExactStructure.IsFrobenius.suspensionInjective`** (line 75). The chosen injective object in the suspension presentation of `X`.

```lean
@[reducible] def TauCeti.ExactStructure.IsFrobenius.suspensionInjective.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} → E.IsFrobenius → C → C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) (X : C) ↦
  (hE.suspensionPresentation X).I
```

Uses: [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionpresentation), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation).

<a id="def-tauceti-exactstructure-isfrobenius-suspensionobj"></a>
**`TauCeti.ExactStructure.IsFrobenius.suspensionObj`** (line 79). The suspension object `ΣX`, defined as the third term of the chosen injective conflation.

```lean
@[reducible] def TauCeti.ExactStructure.IsFrobenius.suspensionObj.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} → E.IsFrobenius → C → C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) (X : C) ↦
  (hE.suspensionPresentation X).K
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionpresentation).

<a id="def-tauceti-exactstructure-isfrobenius-suspensioninflation"></a>
**`TauCeti.ExactStructure.IsFrobenius.suspensionInflation`** (line 83). The inflation `X ⟶ I(X)` in the chosen suspension presentation.

```lean
@[reducible] def TauCeti.ExactStructure.IsFrobenius.suspensionInflation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} → (hE : E.IsFrobenius) → (X : C) → X ⟶ hE.suspensionInjective X :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) (X : C) ↦
  (hE.suspensionPresentation X).i
```

Uses: [`TauCeti.ExactStructure.IsFrobenius.suspensionInjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensioninjective), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionpresentation).

<a id="def-tauceti-exactstructure-isfrobenius-suspensiondeflation"></a>
**`TauCeti.ExactStructure.IsFrobenius.suspensionDeflation`** (line 87). The deflation `I(X) ⟶ ΣX` in the chosen suspension presentation.

```lean
@[reducible] def TauCeti.ExactStructure.IsFrobenius.suspensionDeflation.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) → (X : C) → hE.suspensionInjective X ⟶ hE.suspensionObj X :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) (X : C) ↦
  (hE.suspensionPresentation X).p
```

Uses: [`TauCeti.ExactStructure.IsFrobenius.suspensionInjective`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensioninjective), [`TauCeti.ExactStructure.IsFrobenius.suspensionObj`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionobj), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionpresentation).

<a id="def-tauceti-exactstructure-isfrobenius-suspensiontostable"></a>
**`TauCeti.ExactStructure.IsFrobenius.suspensionToStable`** (line 97). Suspension from the exact category to its stable quotient, built from the chosen injective presentations.

```lean
def TauCeti.ExactStructure.IsFrobenius.suspensionToStable.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} → E.IsFrobenius → CategoryTheory.Functor C E.ProjectiveStableCategory :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) ↦
  E.suspensionToStableOfPresentations hE.suspensionPresentation ⋯
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionpresentation), [`TauCeti.ExactStructure.suspensionToStableOfPresentations`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-suspensiontostableofpresentations).

<a id="def-tauceti-exactstructure-isfrobenius-stablesuspension"></a>
**`TauCeti.ExactStructure.IsFrobenius.stableSuspension`** (line 151). The additive suspension endofunctor on the stable category of a Frobenius exact structure.

```lean
def TauCeti.ExactStructure.IsFrobenius.stableSuspension.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            E.IsFrobenius → CategoryTheory.Functor E.ProjectiveStableCategory E.ProjectiveStableCategory :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) ↦
  E.projectiveStableIdeal.lift hE.suspensionToStable ⋯
```

Uses: [`TauCeti.ExactStructure.IsFrobenius.suspensionToStable`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensiontostable), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.MorphismIdeal.instPreadditiveQuotient`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-instpreadditivequotient), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.MorphismIdeal.lift`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-lift).

<a id="def-tauceti-exactstructure-isfrobenius-projectivestableisosuspensionobj"></a>
**`TauCeti.ExactStructure.IsFrobenius.projectiveStableIsoSuspensionObj`** (line 189). The cokernel term of an arbitrary relative injective presentation of `X` represents the suspension `ΣX` in the projective stable category: the chosen presentation enjoys no privilege there.

```lean
def TauCeti.ExactStructure.IsFrobenius.projectiveStableIsoSuspensionObj.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              {X : C} →
                (P : E.InjectivePresentation X) →
                  E.projectiveStableFunctor.obj P.K ≅ E.projectiveStableFunctor.obj (hE.suspensionObj X) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) {X : C} (P : E.InjectivePresentation X) ↦
  P.projectiveStableIso (hE.suspensionPresentation X) ⋯ ⋯
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius.suspensionObj`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionobj), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.InjectivePresentation.projectiveStableIso`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation-projectivestableiso), [`TauCeti.ExactStructure.IsFrobenius.suspensionPresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionpresentation), [`TauCeti.ExactStructure.projectiveStableFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablefunctor).

<a id="def-tauceti-exactstructure-isfrobenius-stablesuspensionisoofpresentations"></a>
**`TauCeti.ExactStructure.IsFrobenius.stableSuspensionIsoOfPresentations`** (line 228). Stable suspension from a family of presentations.

```lean
def TauCeti.ExactStructure.IsFrobenius.stableSuspensionIsoOfPresentations.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              (G : CategoryTheory.Functor C C) →
                (P : (X : C) → E.InjectivePresentation X) →
                  (e : (X : C) → E.projectiveStableFunctor.obj (P X).K ≅ E.projectiveStableFunctor.obj (G.obj X)) →
                    (∀ {X Y : C} (f : X ⟶ Y),
                        CategoryTheory.CategoryStruct.comp (E.projectiveStableFunctor.map ((P X).cokernelMap (P Y) f))
                            (e Y).hom =
                          CategoryTheory.CategoryStruct.comp (e X).hom (E.projectiveStableFunctor.map (G.map f))) →
                      (E.projectiveStableFunctor.comp hE.stableSuspension ≅ G.comp E.projectiveStableFunctor) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) (G : CategoryTheory.Functor C C) (P : (X : C) → E.InjectivePresentation X)
    (e : (X : C) → E.projectiveStableFunctor.obj (P X).K ≅ E.projectiveStableFunctor.obj (G.obj X))
    (he :
      ∀ {X Y : C} (f : X ⟶ Y),
        CategoryTheory.CategoryStruct.comp (E.projectiveStableFunctor.map ((P X).cokernelMap (P Y) f)) (e Y).hom =
          CategoryTheory.CategoryStruct.comp (e X).hom (E.projectiveStableFunctor.map (G.map f))) ↦
  CategoryTheory.NatIso.ofComponents
    (fun (X : C) ↦ CategoryTheory.eqToIso ⋯ ≪≫ (hE.projectiveStableIsoSuspensionObj (P X)).symm ≪≫ e X) ⋯
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius.suspensionObj`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionobj), [`TauCeti.ExactStructure.InjectivePresentation.cokernelMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation-cokernelmap), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.projectiveStableIsoSuspensionObj`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-projectivestableisosuspensionobj), [`TauCeti.ExactStructure.projectiveStableFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablefunctor).

<a id="def-tauceti-exactstructure-isfrobenius-stablesuspensioncompisooffactorization"></a>
**`TauCeti.ExactStructure.IsFrobenius.stableSuspensionCompIsoOfFactorization`** (line 291). Transporting a suspension comparison along a factorization.

```lean
def TauCeti.ExactStructure.IsFrobenius.stableSuspensionCompIsoOfFactorization.{v, v', u, u'} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              {D : Type u'} →
                [inst_4 : CategoryTheory.Category.{v', u'} D] →
                  {F : CategoryTheory.Functor E.ProjectiveStableCategory D} →
                    {Q : CategoryTheory.Functor C D} →
                      E.projectiveStableFunctor.comp F = Q →
                        {G : CategoryTheory.Functor C C} →
                          {T : CategoryTheory.Functor D D} →
                            (E.projectiveStableFunctor.comp hE.stableSuspension ≅ G.comp E.projectiveStableFunctor) →
                              (G.comp Q ≅ Q.comp T) → (hE.stableSuspension.comp F ≅ F.comp T) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) {D : Type u'} [CategoryTheory.Category.{v', u'} D]
    {F : CategoryTheory.Functor E.ProjectiveStableCategory D} {Q : CategoryTheory.Functor C D}
    (hF : E.projectiveStableFunctor.comp F = Q) {G : CategoryTheory.Functor C C} {T : CategoryTheory.Functor D D}
    (σ : E.projectiveStableFunctor.comp hE.stableSuspension ≅ G.comp E.projectiveStableFunctor)
    (β : G.comp Q ≅ Q.comp T) ↦
  CategoryTheory.Quotient.natIsoLift E.projectiveStableIdeal.rel
    (((CategoryTheory.Quotient.functor E.projectiveStableIdeal.rel).associator hE.stableSuspension F).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight σ F ≪≫
        G.associator E.projectiveStableFunctor F ≪≫
          G.isoWhiskerLeft (CategoryTheory.eqToIso hF) ≪≫
            β ≪≫
              CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.eqToIso ⋯) T ≪≫
                E.projectiveStableFunctor.associator F T)
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.projectiveStableFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablefunctor).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Triangulated.lean`

<a id="def-tauceti-exactstructure-isfrobenius-pretriangulatedofcommshiftequivalence"></a>
**`TauCeti.ExactStructure.IsFrobenius.pretriangulatedOfCommShiftEquivalence`** (line 249). Transport Happel's pretriangulation along an equivalence respecting the target's shift.

```lean
@[instance_reducible] def TauCeti.ExactStructure.IsFrobenius.pretriangulatedOfCommShiftEquivalence.{v, u, v_1, u_1} : {C :
    Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              {D : Type u_1} →
                [inst_4 : CategoryTheory.Category.{v_1, u_1} D] →
                  [inst_5 : CategoryTheory.Preadditive D] →
                    [inst_6 : CategoryTheory.Limits.HasZeroObject D] →
                      [inst_7 : CategoryTheory.HasShift D ℤ] →
                        [inst_8 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor D n).Additive] →
                          (F : CategoryTheory.Functor E.ProjectiveStableCategory D) →
                            [F.IsEquivalence] → [F.Additive] → F.CommShift ℤ → CategoryTheory.Pretriangulated D :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) {D : Type u_1} [CategoryTheory.Category.{v_1, u_1} D] [CategoryTheory.Preadditive D]
    [CategoryTheory.Limits.HasZeroObject D] [CategoryTheory.HasShift D ℤ]
    [∀ (n : ℤ), (CategoryTheory.shiftFunctor D n).Additive] (F : CategoryTheory.Functor E.ProjectiveStableCategory D)
    [F.IsEquivalence] [F.Additive] (hF : F.CommShift ℤ) ↦
  CategoryTheory.Triangulated.Localization.pretriangulated F
    (CategoryTheory.MorphismProperty.isomorphisms E.ProjectiveStableCategory)
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ExactStructure.IsFrobenius.stablePretriangulated`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablepretriangulated), [`TauCeti.MorphismIdeal.instPreadditiveQuotient`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-instpreadditivequotient), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.stableHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablehasshift).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Exact/Stable/Triangulation.lean`

<a id="def-tauceti-exactstructure-isfrobenius-stableconflationtriangle"></a>
**`TauCeti.ExactStructure.IsFrobenius.stableConflationTriangle`** (line 44). The stable image of a conflation, with its connecting map transported to the suspension shift.

```lean
def TauCeti.ExactStructure.IsFrobenius.stableConflationTriangle.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) →
              (S : CategoryTheory.ShortComplex C) →
                E.Conflation S → CategoryTheory.Pretriangulated.Triangle E.ProjectiveStableCategory :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) (S : CategoryTheory.ShortComplex C) (hS : E.Conflation S) ↦
  let q := E.projectiveStableFunctor;
  have e := hE.stableShiftFunctorOneIso;
  have bridge := ⋯;
  CategoryTheory.Pretriangulated.Triangle.mk (q.map S.f) (q.map S.g)
    (CategoryTheory.CategoryStruct.comp (q.map (hE.connectingMap hS))
      (CategoryTheory.CategoryStruct.comp (CategoryTheory.eqToHom bridge) (e.symm.hom.app (q.obj S.X₁))))
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ExactStructure.IsFrobenius.suspensionObj`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-suspensionobj), [`TauCeti.ExactStructure.IsFrobenius.connectingMap`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-connectingmap), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.ExactStructure.IsFrobenius.stableShiftFunctorOneIso`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stableshiftfunctoroneiso), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.projectiveStableFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablefunctor), [`TauCeti.ExactStructure.IsFrobenius.stableHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablehasshift).

<a id="def-tauceti-exactstructure-isfrobenius-stabledistinguishedtriangles"></a>
**`TauCeti.ExactStructure.IsFrobenius.stableDistinguishedTriangles`** (line 109). The distinguished triangles generated by conflations, up to isomorphism.

```lean
def TauCeti.ExactStructure.IsFrobenius.stableDistinguishedTriangles.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      [inst_2 : CategoryTheory.Limits.HasZeroObject C] →
        [inst_3 : CategoryTheory.Limits.HasBinaryBiproducts C] →
          {E : TauCeti.ExactStructure C} →
            (hE : E.IsFrobenius) → Set (CategoryTheory.Pretriangulated.Triangle E.ProjectiveStableCategory) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) ↦
  {T : CategoryTheory.Pretriangulated.Triangle E.ProjectiveStableCategory |
    ∃ (S : CategoryTheory.ShortComplex C) (hS : E.Conflation S), Nonempty (T ≅ hE.stableConflationTriangle S hS)}
```

Uses: [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.ExactStructure.IsFrobenius.stableConflationTriangle`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stableconflationtriangle), [`TauCeti.ExactStructure.IsFrobenius`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.ExactStructure.IsFrobenius.stableHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablehasshift).

## File `Library/ThirdParty/TauCeti/CategoryTheory/ObjectProperty/FactorsThrough.lean`

<a id="def-categorytheory-objectproperty-factorsthrough"></a>
**`CategoryTheory.ObjectProperty.FactorsThrough`** (line 62). A morphism factors through an object satisfying `P` if it has a factorisation whose midpoint satisfies `P`.

```lean
def CategoryTheory.ObjectProperty.FactorsThrough.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → CategoryTheory.ObjectProperty C → {X Y : C} → (X ⟶ Y) → Prop :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] (P : CategoryTheory.ObjectProperty C) {X Y : C} (f : X ⟶ Y) ↦
  ∃ (d : CategoryTheory.Factorisation f), P d.mid
```

## File `Library/ThirdParty/TauCeti/CategoryTheory/Preadditive/MorphismIdeal/Basic.lean`

<a id="def-tauceti-morphismideal"></a>
**`TauCeti.MorphismIdeal`** (line 88). A two-sided ideal of a preadditive category `C`: for every pair of objects an additive subgroup `hom X Y` of the morphisms `X ⟶ Y`, such that a composite of morphisms lies in the ideal as soon as one of its two factors does.

```lean
structure TauCeti.MorphismIdeal.{v, u} (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] :
  Type (max u v)
number of parameters: 3
fields:
  TauCeti.MorphismIdeal.hom : (X Y : C) → AddSubgroup (X ⟶ Y)
  TauCeti.MorphismIdeal.comp_mem_left : ∀ {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z},
      g ∈ self.hom Y Z → CategoryTheory.CategoryStruct.comp f g ∈ self.hom X Z
  TauCeti.MorphismIdeal.comp_mem_right : ∀ {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z),
      f ∈ self.hom X Y → CategoryTheory.CategoryStruct.comp f g ∈ self.hom X Z
constructor:
  TauCeti.MorphismIdeal.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    (hom : (X Y : C) → AddSubgroup (X ⟶ Y))
    (comp_mem_left :
      ∀ {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z}, g ∈ hom Y Z → CategoryTheory.CategoryStruct.comp f g ∈ hom X Z)
    (comp_mem_right :
      ∀ {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z), f ∈ hom X Y → CategoryTheory.CategoryStruct.comp f g ∈ hom X Z) :
    TauCeti.MorphismIdeal C
```

<a id="def-tauceti-morphismideal-instpartialorder"></a>
**`TauCeti.MorphismIdeal.instPartialOrder`** (line 113). Ideals are ordered by inclusion.

```lean
@[instance_reducible] def TauCeti.MorphismIdeal.instPartialOrder.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → PartialOrder (TauCeti.MorphismIdeal C) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] ↦
  PartialOrder.lift TauCeti.MorphismIdeal.hom ⋯
```

Uses: [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal).

<a id="def-categorytheory-functor-kerideal"></a>
**`CategoryTheory.Functor.kerIdeal`** (line 136). The kernel of an additive functor `F`: the ideal of morphisms that `F` sends to zero.

```lean
def CategoryTheory.Functor.kerIdeal.{v, u, v', u'} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      {D : Type u'} →
        [inst_2 : CategoryTheory.Category.{v', u'} D] →
          [inst_3 : CategoryTheory.Preadditive D] →
            (F : CategoryTheory.Functor C D) → [F.Additive] → TauCeti.MorphismIdeal C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] {D : Type u'}
    [CategoryTheory.Category.{v', u'} D] [CategoryTheory.Preadditive D] (F : CategoryTheory.Functor C D) [F.Additive] ↦
  { hom := fun (x x_1 : C) ↦ F.mapAddHom.ker, comp_mem_left := ⋯, comp_mem_right := ⋯ }
```

Uses: [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal).

<a id="def-tauceti-morphismideal-rel"></a>
**`TauCeti.MorphismIdeal.rel`** (line 165). Congruence modulo `I`: two parallel morphisms are related when their difference lies in `I`.

```lean
def TauCeti.MorphismIdeal.rel.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → TauCeti.MorphismIdeal C → HomRel C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (I : TauCeti.MorphismIdeal C)
    (X Y : C) (f g : X ⟶ Y) ↦
  f - g ∈ I.hom X Y
```

Uses: [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal).

<a id="def-tauceti-morphismideal-quotient"></a>
**`TauCeti.MorphismIdeal.Quotient`** (line 198). The quotient category `C/I`: the objects of `C`, with morphisms taken modulo `I`.

```lean
@[reducible] def TauCeti.MorphismIdeal.Quotient.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → TauCeti.MorphismIdeal C → Type u :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (I : TauCeti.MorphismIdeal C) ↦
  CategoryTheory.Quotient I.rel
```

Uses: [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal).

<a id="def-tauceti-morphismideal-quotientfunctor"></a>
**`TauCeti.MorphismIdeal.quotientFunctor`** (line 203). The quotient functor `C ⥤ C/I`.

```lean
@[reducible] def TauCeti.MorphismIdeal.quotientFunctor.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → (I : TauCeti.MorphismIdeal C) → CategoryTheory.Functor C I.Quotient :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (I : TauCeti.MorphismIdeal C) ↦
  CategoryTheory.Quotient.functor I.rel
```

Uses: [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal), [`TauCeti.MorphismIdeal.Quotient`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-quotient).

<a id="def-tauceti-morphismideal-instpreadditivequotient"></a>
**`TauCeti.MorphismIdeal.instPreadditiveQuotient`** (line 208). 

```lean
@[instance_reducible] def TauCeti.MorphismIdeal.instPreadditiveQuotient.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → (I : TauCeti.MorphismIdeal C) → CategoryTheory.Preadditive I.Quotient :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (I : TauCeti.MorphismIdeal C) ↦
  CategoryTheory.Quotient.preadditive I.rel ⋯
```

Uses: [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal), [`TauCeti.MorphismIdeal.Quotient`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-quotient).

<a id="def-tauceti-morphismideal-lift"></a>
**`TauCeti.MorphismIdeal.lift`** (line 309). The factorization through the quotient category of an additive functor killing `I`.

```lean
@[reducible] def TauCeti.MorphismIdeal.lift.{v, u, v', u'} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] →
      (I : TauCeti.MorphismIdeal C) →
        {D : Type u'} →
          [inst_2 : CategoryTheory.Category.{v', u'} D] →
            [inst_3 : CategoryTheory.Preadditive D] →
              (F : CategoryTheory.Functor C D) →
                [inst_4 : F.Additive] → I ≤ F.kerIdeal → CategoryTheory.Functor I.Quotient D :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C] (I : TauCeti.MorphismIdeal C)
    {D : Type u'} [CategoryTheory.Category.{v', u'} D] [CategoryTheory.Preadditive D] (F : CategoryTheory.Functor C D)
    [F.Additive] (hF : I ≤ F.kerIdeal) ↦
  CategoryTheory.Quotient.lift I.rel F ⋯
```

Uses: [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal), [`TauCeti.MorphismIdeal.instPartialOrder`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-instpartialorder), [`CategoryTheory.Functor.kerIdeal`](VERIFY-DEFINITIONS-4.md#def-categorytheory-functor-kerideal), [`TauCeti.MorphismIdeal.Quotient`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-quotient).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Preadditive/MorphismIdeal/FactorThrough.lean`

<a id="def-categorytheory-objectproperty-factorideal"></a>
**`CategoryTheory.ObjectProperty.factorIdeal`** (line 69). The two-sided morphism ideal additively generated by maps factoring through objects satisfying `P`.

```lean
def CategoryTheory.ObjectProperty.factorIdeal.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Preadditive C] → CategoryTheory.ObjectProperty C → TauCeti.MorphismIdeal C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Preadditive C]
    (P : CategoryTheory.ObjectProperty C) ↦
  { hom := fun (X Y : C) ↦ AddSubgroup.closure {f : X ⟶ Y | P.FactorsThrough f}, comp_mem_left := ⋯,
    comp_mem_right := ⋯ }
```

Uses: [`TauCeti.MorphismIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal), [`CategoryTheory.ObjectProperty.FactorsThrough`](VERIFY-DEFINITIONS-4.md#def-categorytheory-objectproperty-factorsthrough).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Shift/Autoequivalence.lean`

<a id="def-categorytheory-equivalence-intsequence"></a>
**`CategoryTheory.Equivalence.IntSequence`** (line 79). A `ℤ`-indexed sequence of objects of `C` in which each term is identified with the image under `e` of the previous one.

```lean
structure CategoryTheory.Equivalence.IntSequence.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (e : C ≌ C) :
  Type (max u v)
number of parameters: 3
fields:
  CategoryTheory.Equivalence.IntSequence.X : ℤ → C
  CategoryTheory.Equivalence.IntSequence.iso : (n m : ℤ) → n + 1 = m → (e.functor.obj (self.X n) ≅ self.X m)
constructor:
  CategoryTheory.Equivalence.IntSequence.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C}
    (X : ℤ → C) (iso : (n m : ℤ) → n + 1 = m → (e.functor.obj (X n) ≅ X m)) : e.IntSequence
```

<a id="def-categorytheory-equivalence-intsequence-hom"></a>
**`CategoryTheory.Equivalence.IntSequence.Hom`** (line 92). A morphism of `e`-sequences: a family of morphisms of the terms commuting with the identifications `e (X n) ≅ X (n + 1)`.

```lean
structure CategoryTheory.Equivalence.IntSequence.Hom.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C}
  (X Y : e.IntSequence) : Type v
number of parameters: 5
fields:
  CategoryTheory.Equivalence.IntSequence.Hom.f : (n : ℤ) → X.X n ⟶ Y.X n
  CategoryTheory.Equivalence.IntSequence.Hom.comm : ∀ (n m : ℤ) (h : n + 1 = m),
      CategoryTheory.CategoryStruct.comp (e.functor.map (self.f n)) (Y.iso n m h).hom =
        CategoryTheory.CategoryStruct.comp (X.iso n m h).hom (self.f m)
constructor:
  CategoryTheory.Equivalence.IntSequence.Hom.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C}
    {X Y : e.IntSequence} (f : (n : ℤ) → X.X n ⟶ Y.X n)
    (comm :
      ∀ (n m : ℤ) (h : n + 1 = m),
        CategoryTheory.CategoryStruct.comp (e.functor.map (f n)) (Y.iso n m h).hom =
          CategoryTheory.CategoryStruct.comp (X.iso n m h).hom (f m)) :
    X.Hom Y
```

Uses: [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence).

<a id="def-categorytheory-equivalence-intsequence-instcategory"></a>
**`CategoryTheory.Equivalence.IntSequence.instCategory`** (line 103). 

```lean
@[instance_reducible] def CategoryTheory.Equivalence.IntSequence.instCategory.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → {e : C ≌ C} → CategoryTheory.Category.{v, max u v} e.IntSequence :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C} ↦
  { Hom := CategoryTheory.Equivalence.IntSequence.Hom,
    id := fun (X : e.IntSequence) ↦ { f := fun (x : ℤ) ↦ CategoryTheory.CategoryStruct.id (X.X x), comm := ⋯ },
    comp := fun {X Y Z : e.IntSequence} (φ : X.Hom Y) (ψ : Y.Hom Z) ↦
      { f := fun (n : ℤ) ↦ CategoryTheory.CategoryStruct.comp (φ.f n) (ψ.f n), comm := ⋯ },
    id_comp := ⋯, comp_id := ⋯, assoc := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.Hom`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-hom), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence).

<a id="def-categorytheory-equivalence-intsequence-comap"></a>
**`CategoryTheory.Equivalence.IntSequence.comap`** (line 141). The sequence `n ↦ X (g n)`, for an index map `g` compatible with successors.

```lean
def CategoryTheory.Equivalence.IntSequence.comap.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    {e : C ≌ C} → e.IntSequence → (g : ℤ → ℤ) → (∀ (n m : ℤ), n + 1 = m → g n + 1 = g m) → e.IntSequence :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C} (X : e.IntSequence) (g : ℤ → ℤ)
    (hg : ∀ (n m : ℤ), n + 1 = m → g n + 1 = g m) ↦
  { X := fun (n : ℤ) ↦ X.X (g n), iso := fun (n m : ℤ) (h : n + 1 = m) ↦ X.iso (g n) (g m) ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence).

<a id="def-categorytheory-equivalence-intsequence-reindex"></a>
**`CategoryTheory.Equivalence.IntSequence.reindex`** (line 155). Reindexing sequences by `k`: the term in degree `n` of the reindexed sequence is the term in degree `n + k`.

```lean
def CategoryTheory.Equivalence.IntSequence.reindex.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → {e : C ≌ C} → ℤ → CategoryTheory.Functor e.IntSequence e.IntSequence :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C} (k : ℤ) ↦
  { obj := fun (X : e.IntSequence) ↦ X.comap (fun (x : ℤ) ↦ x + k) ⋯,
    map := fun {X Y : e.IntSequence} (φ : X ⟶ Y) ↦ { f := fun (n : ℤ) ↦ φ.f (n + k), comm := ⋯ }, map_id := ⋯,
    map_comp := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.Hom`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-hom), [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.comap`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-comap).

<a id="def-categorytheory-equivalence-intsequence-insthasshiftint"></a>
**`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`** (line 189). The shift of `e`-sequences by `ℤ`, given by reindexing.

```lean
@[instance_reducible] def CategoryTheory.Equivalence.IntSequence.instHasShiftInt.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → {e : C ≌ C} → CategoryTheory.HasShift e.IntSequence ℤ :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C} ↦
  CategoryTheory.hasShiftMk e.IntSequence ℤ
    { F := CategoryTheory.Equivalence.IntSequence.reindex, zero := CategoryTheory.eqToIso ⋯,
      add := fun (a b : ℤ) ↦ CategoryTheory.eqToIso ⋯, assoc_hom_app := ⋯, zero_add_hom_app := ⋯,
      add_zero_hom_app := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.reindex`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-reindex).

<a id="def-categorytheory-equivalence-intsequence-eval"></a>
**`CategoryTheory.Equivalence.IntSequence.eval`** (line 242). Evaluation of a sequence in degree zero.

```lean
def CategoryTheory.Equivalence.IntSequence.eval.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → {e : C ≌ C} → CategoryTheory.Functor e.IntSequence C :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C} ↦
  { obj := fun (X : e.IntSequence) ↦ X.X 0, map := fun {X Y : e.IntSequence} (φ : X ⟶ Y) ↦ φ.f 0, map_id := ⋯,
    map_comp := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.Hom`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-hom), [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence).

<a id="def-categorytheory-equivalence-intsequence-reindexonecompevaliso"></a>
**`CategoryTheory.Equivalence.IntSequence.reindexOneCompEvalIso`** (line 327). Reindexing by one corresponds to `e.functor` under evaluation in degree zero.

```lean
def CategoryTheory.Equivalence.IntSequence.reindexOneCompEvalIso.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    {e : C ≌ C} →
      (CategoryTheory.Equivalence.IntSequence.reindex 1).comp CategoryTheory.Equivalence.IntSequence.eval ≅
        CategoryTheory.Equivalence.IntSequence.eval.comp e.functor :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C} ↦
  CategoryTheory.NatIso.ofComponents
    (fun (X : e.IntSequence) ↦
      (X.iso 0 (0 + 1) CategoryTheory.Equivalence.IntSequence.reindexOneCompEvalIso._proof_1✝).symm)
    ⋯
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.reindex`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-reindex), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

<a id="def-categorytheory-equivalence-hasshift"></a>
**`CategoryTheory.Equivalence.hasShift`** (line 357). The shift of `C` by `ℤ` generated by the autoequivalence `e`: the reindexing shift of `e`-sequences, transported along evaluation in degree zero.

```lean
@[instance_reducible] def CategoryTheory.Equivalence.hasShift.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → (C ≌ C) → CategoryTheory.HasShift C ℤ :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] (e : C ≌ C) ↦
  CategoryTheory.HasShift.induced CategoryTheory.Equivalence.IntSequence.eval ℤ
    (fun (k : ℤ) ↦
      CategoryTheory.Equivalence.IntSequence.eval.inv.comp
        ((CategoryTheory.Equivalence.IntSequence.reindex k).comp CategoryTheory.Equivalence.IntSequence.eval))
    fun (x : ℤ) ↦
    (CategoryTheory.Equivalence.IntSequence.eval.associator CategoryTheory.Equivalence.IntSequence.eval.inv
          ((CategoryTheory.Equivalence.IntSequence.reindex x).comp CategoryTheory.Equivalence.IntSequence.eval)).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight CategoryTheory.Equivalence.IntSequence.eval.asEquivalence.unitIso.symm
          ((CategoryTheory.Equivalence.IntSequence.reindex x).comp CategoryTheory.Equivalence.IntSequence.eval) ≪≫
        ((CategoryTheory.Equivalence.IntSequence.reindex x).comp CategoryTheory.Equivalence.IntSequence.eval).leftUnitor
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.reindex`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-reindex), [`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-insthasshiftint), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

<a id="def-categorytheory-equivalence-evalcommshift"></a>
**`CategoryTheory.Equivalence.evalCommShift`** (line 367). Evaluation in degree zero commutes with the shift generated by an autoequivalence.

```lean
@[instance_reducible] def CategoryTheory.Equivalence.evalCommShift.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → (e : C ≌ C) → CategoryTheory.Equivalence.IntSequence.eval.CommShift ℤ :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] (e : C ≌ C) ↦
  CategoryTheory.Functor.CommShift.ofInduced CategoryTheory.Equivalence.IntSequence.eval ℤ
    (fun (k : ℤ) ↦
      CategoryTheory.Equivalence.IntSequence.eval.inv.comp
        ((CategoryTheory.Equivalence.IntSequence.reindex k).comp CategoryTheory.Equivalence.IntSequence.eval))
    fun (x : ℤ) ↦
    (CategoryTheory.Equivalence.IntSequence.eval.associator CategoryTheory.Equivalence.IntSequence.eval.inv
          ((CategoryTheory.Equivalence.IntSequence.reindex x).comp CategoryTheory.Equivalence.IntSequence.eval)).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight CategoryTheory.Equivalence.IntSequence.eval.asEquivalence.unitIso.symm
          ((CategoryTheory.Equivalence.IntSequence.reindex x).comp CategoryTheory.Equivalence.IntSequence.eval) ≪≫
        ((CategoryTheory.Equivalence.IntSequence.reindex x).comp CategoryTheory.Equivalence.IntSequence.eval).leftUnitor
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.reindex`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-reindex), [`CategoryTheory.Equivalence.hasShift`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-hasshift), [`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-insthasshiftint), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

<a id="def-categorytheory-equivalence-shiftfunctoroneiso"></a>
**`CategoryTheory.Equivalence.shiftFunctorOneIso`** (line 378). The shift by `1` generated by `e` is `e.functor`.

```lean
def CategoryTheory.Equivalence.shiftFunctorOneIso.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] → (e : C ≌ C) → CategoryTheory.shiftFunctor C 1 ≅ e.functor :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] (e : C ≌ C) ↦
  CategoryTheory.Equivalence.IntSequence.eval.inv.isoWhiskerLeft
      CategoryTheory.Equivalence.IntSequence.reindexOneCompEvalIso ≪≫
    (CategoryTheory.Equivalence.IntSequence.eval.inv.associator CategoryTheory.Equivalence.IntSequence.eval
          e.functor).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight CategoryTheory.Equivalence.IntSequence.eval.asEquivalence.counitIso
          e.functor ≪≫
        e.functor.leftUnitor
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.reindex`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-reindex), [`CategoryTheory.Equivalence.hasShift`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-hasshift), [`CategoryTheory.Equivalence.IntSequence.reindexOneCompEvalIso`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-reindexonecompevaliso), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

<a id="def-tauceti-shift-intsequenceisomk"></a>
**`TauCeti.Shift.intSequenceIsoMk`** (line 460). An isomorphism of integer sequences from component isomorphisms respecting the forward linking maps.

```lean
def TauCeti.Shift.intSequenceIsoMk.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    {e : C ≌ C} →
      {X Y : e.IntSequence} →
        (φ : (n : ℤ) → X.X n ≅ Y.X n) →
          (∀ (n m : ℤ) (h : n + 1 = m),
              CategoryTheory.CategoryStruct.comp (e.functor.map (φ n).hom) (Y.iso n m h).hom =
                CategoryTheory.CategoryStruct.comp (X.iso n m h).hom (φ m).hom) →
            (X ≅ Y) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] {e : C ≌ C} {X Y : e.IntSequence} (φ : (n : ℤ) → X.X n ≅ Y.X n)
    (comm :
      ∀ (n m : ℤ) (h : n + 1 = m),
        CategoryTheory.CategoryStruct.comp (e.functor.map (φ n).hom) (Y.iso n m h).hom =
          CategoryTheory.CategoryStruct.comp (X.iso n m h).hom (φ m).hom) ↦
  { hom := { f := fun (n : ℤ) ↦ (φ n).hom, comm := comm }, inv := { f := fun (n : ℤ) ↦ (φ n).inv, comm := ⋯ },
    hom_inv_id := ⋯, inv_hom_id := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.Hom`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-hom).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Shift/Intertwining.lean`

<a id="def-categorytheory-equivalence-intsequence-mapfunctor"></a>
**`CategoryTheory.Equivalence.IntSequence.mapFunctor`** (line 60). Applying a functor degreewise to integer sequences, using an isomorphism saying that the functor intertwines the generating autoequivalences.

```lean
def CategoryTheory.Equivalence.IntSequence.mapFunctor.{v₁, v₂, u₁, u₂} : {C : Type u₁} →
  {D : Type u₂} →
    [inst : CategoryTheory.Category.{v₁, u₁} C] →
      [inst_1 : CategoryTheory.Category.{v₂, u₂} D] →
        {e : C ≌ C} →
          {e' : D ≌ D} →
            {F : CategoryTheory.Functor C D} →
              (e.functor.comp F ≅ F.comp e'.functor) → CategoryTheory.Functor e.IntSequence e'.IntSequence :=
fun {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁, u₁} C] [CategoryTheory.Category.{v₂, u₂} D] {e : C ≌ C}
    {e' : D ≌ D} {F : CategoryTheory.Functor C D} (α : e.functor.comp F ≅ F.comp e'.functor) ↦
  {
    obj := fun (X : e.IntSequence) ↦
      { X := fun (n : ℤ) ↦ F.obj (X.X n),
        iso := fun (n m : ℤ) (h : n + 1 = m) ↦ (α.app (X.X n)).symm ≪≫ F.mapIso (X.iso n m h) },
    map := fun {X Y : e.IntSequence} (φ : X ⟶ Y) ↦ { f := fun (n : ℤ) ↦ F.map (φ.f n), comm := ⋯ }, map_id := ⋯,
    map_comp := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.Hom`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-hom), [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence).

<a id="def-categorytheory-equivalence-intsequence-mapfunctorcompevaliso"></a>
**`CategoryTheory.Equivalence.IntSequence.mapFunctorCompEvalIso`** (line 80). Evaluation in degree zero after applying `mapFunctor` is applying the original functor after evaluation.

```lean
def CategoryTheory.Equivalence.IntSequence.mapFunctorCompEvalIso.{v₁, v₂, u₁, u₂} : {C : Type u₁} →
  {D : Type u₂} →
    [inst : CategoryTheory.Category.{v₁, u₁} C] →
      [inst_1 : CategoryTheory.Category.{v₂, u₂} D] →
        {e : C ≌ C} →
          {e' : D ≌ D} →
            {F : CategoryTheory.Functor C D} →
              (α : e.functor.comp F ≅ F.comp e'.functor) →
                (CategoryTheory.Equivalence.IntSequence.mapFunctor α).comp CategoryTheory.Equivalence.IntSequence.eval ≅
                  CategoryTheory.Equivalence.IntSequence.eval.comp F :=
fun {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁, u₁} C] [CategoryTheory.Category.{v₂, u₂} D] {e : C ≌ C}
    {e' : D ≌ D} {F : CategoryTheory.Functor C D} (α : e.functor.comp F ≅ F.comp e'.functor) ↦
  CategoryTheory.NatIso.ofComponents
    (fun (x : e.IntSequence) ↦
      CategoryTheory.Iso.refl
        (((CategoryTheory.Equivalence.IntSequence.mapFunctor α).comp CategoryTheory.Equivalence.IntSequence.eval).obj
          x))
    ⋯
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.mapFunctor`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctor), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

<a id="def-categorytheory-equivalence-intsequence-mapfunctorshiftiso"></a>
**`CategoryTheory.Equivalence.IntSequence.mapFunctorShiftIso`** (line 104). Applying an intertwining functor degreewise commutes with the reindexing shift.

```lean
def CategoryTheory.Equivalence.IntSequence.mapFunctorShiftIso.{v₁, v₂, u₁, u₂} : {C : Type u₁} →
  {D : Type u₂} →
    [inst : CategoryTheory.Category.{v₁, u₁} C] →
      [inst_1 : CategoryTheory.Category.{v₂, u₂} D] →
        {e : C ≌ C} →
          {e' : D ≌ D} →
            {F : CategoryTheory.Functor C D} →
              (α : e.functor.comp F ≅ F.comp e'.functor) →
                (k : ℤ) →
                  (CategoryTheory.shiftFunctor e.IntSequence k).comp
                      (CategoryTheory.Equivalence.IntSequence.mapFunctor α) ≅
                    (CategoryTheory.Equivalence.IntSequence.mapFunctor α).comp
                      (CategoryTheory.shiftFunctor e'.IntSequence k) :=
fun {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁, u₁} C] [CategoryTheory.Category.{v₂, u₂} D] {e : C ≌ C}
    {e' : D ≌ D} {F : CategoryTheory.Functor C D} (α : e.functor.comp F ≅ F.comp e'.functor) (k : ℤ) ↦
  CategoryTheory.NatIso.ofComponents
    (fun (x : e.IntSequence) ↦
      CategoryTheory.Iso.refl
        (((CategoryTheory.shiftFunctor e.IntSequence k).comp (CategoryTheory.Equivalence.IntSequence.mapFunctor α)).obj
          x))
    ⋯
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-insthasshiftint), [`CategoryTheory.Equivalence.IntSequence.mapFunctor`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctor).

<a id="def-categorytheory-equivalence-intsequence-mapfunctorcommshift"></a>
**`CategoryTheory.Equivalence.IntSequence.mapFunctorCommShift`** (line 173). The degreewise functor associated to an intertwining functor commutes coherently with reindexing.

```lean
@[instance_reducible] def CategoryTheory.Equivalence.IntSequence.mapFunctorCommShift.{v₁, v₂, u₁, u₂} : {C : Type u₁} →
  {D : Type u₂} →
    [inst : CategoryTheory.Category.{v₁, u₁} C] →
      [inst_1 : CategoryTheory.Category.{v₂, u₂} D] →
        {e : C ≌ C} →
          {e' : D ≌ D} →
            {F : CategoryTheory.Functor C D} →
              (α : e.functor.comp F ≅ F.comp e'.functor) →
                (CategoryTheory.Equivalence.IntSequence.mapFunctor α).CommShift ℤ :=
fun {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁, u₁} C] [CategoryTheory.Category.{v₂, u₂} D] {e : C ≌ C}
    {e' : D ≌ D} {F : CategoryTheory.Functor C D} (α : e.functor.comp F ≅ F.comp e'.functor) ↦
  { commShiftIso := CategoryTheory.Equivalence.IntSequence.mapFunctorShiftIso α, commShiftIso_zero := ⋯,
    commShiftIso_add := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-insthasshiftint), [`CategoryTheory.Equivalence.IntSequence.mapFunctor`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctor), [`CategoryTheory.Equivalence.IntSequence.mapFunctorShiftIso`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctorshiftiso).

<a id="def-private-library-thirdparty-tauceti-categorytheory-shift-intertwining-0-tauceti-shift-intertwiningcomparison"></a>
**`_private.Library.ThirdParty.TauCeti.CategoryTheory.Shift.Intertwining.0.TauCeti.Shift.intertwiningComparison`** (line 530). An intertwining functor, reconstructed through the sequence models.

```lean
private def TauCeti.Shift.intertwiningComparison.{v₁, u₁, v_1, u_1} : (C : Type u₁) →
  [inst : CategoryTheory.Category.{v₁, u₁} C] →
    {D : Type u_1} →
      [inst_1 : CategoryTheory.Category.{v_1, u_1} D] →
        [inst_2 : CategoryTheory.HasShift D ℤ] →
          (e : C ≌ C) →
            (F : CategoryTheory.Functor C D) →
              (α : e.functor.comp F ≅ F.comp (CategoryTheory.shiftFunctor D 1)) →
                CategoryTheory.Equivalence.IntSequence.eval.inv.comp
                    ((CategoryTheory.Equivalence.IntSequence.mapFunctor α).comp
                      CategoryTheory.Equivalence.IntSequence.eval) ≅
                  F :=
fun (C : Type u₁) [CategoryTheory.Category.{v₁, u₁} C] {D : Type u_1} [CategoryTheory.Category.{v_1, u_1} D]
    [CategoryTheory.HasShift D ℤ] (e : C ≌ C) (F : CategoryTheory.Functor C D)
    (α : e.functor.comp F ≅ F.comp (CategoryTheory.shiftFunctor D 1)) ↦
  CategoryTheory.Equivalence.IntSequence.eval.inv.isoWhiskerLeft
      (CategoryTheory.Equivalence.IntSequence.mapFunctorCompEvalIso α) ≪≫
    (CategoryTheory.Equivalence.IntSequence.eval.inv.associator CategoryTheory.Equivalence.IntSequence.eval F).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight CategoryTheory.Equivalence.IntSequence.eval.asEquivalence.counitIso F ≪≫
        F.leftUnitor
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.mapFunctorCompEvalIso`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctorcompevaliso), [`CategoryTheory.Equivalence.IntSequence.mapFunctor`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctor), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

<a id="def-tauceti-shift-commshiftofintertwiningtoshift"></a>
**`TauCeti.Shift.commShiftOfIntertwiningToShift`** (line 563). A functor intertwining an autoequivalence with an existing shift by one commutes coherently with the generated source shift and the existing target shift.

```lean
@[instance_reducible] def TauCeti.Shift.commShiftOfIntertwiningToShift.{v₁, u₁, v_1, u_1} : (C : Type u₁) →
  [inst : CategoryTheory.Category.{v₁, u₁} C] →
    {D : Type u_1} →
      [inst_1 : CategoryTheory.Category.{v_1, u_1} D] →
        [inst_2 : CategoryTheory.HasShift D ℤ] →
          (e : C ≌ C) →
            (F : CategoryTheory.Functor C D) →
              (e.functor.comp F ≅ F.comp (CategoryTheory.shiftFunctor D 1)) → F.CommShift ℤ :=
fun (C : Type u₁) [CategoryTheory.Category.{v₁, u₁} C] {D : Type u_1} [CategoryTheory.Category.{v_1, u_1} D]
    [CategoryTheory.HasShift D ℤ] (e : C ≌ C) (F : CategoryTheory.Functor C D)
    (α : e.functor.comp F ≅ F.comp (CategoryTheory.shiftFunctor D 1)) ↦
  CategoryTheory.Functor.CommShift.ofIso (TauCeti.Shift.intertwiningComparison✝ C e F α) ℤ
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.mapFunctorCommShift`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctorcommshift), [`CategoryTheory.Equivalence.evalCommShift`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-evalcommshift), [`CategoryTheory.Equivalence.hasShift`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-hasshift), [`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-insthasshiftint), [`TauCeti.Shift.evalCommShiftOfHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-evalcommshiftofhasshift), [`CategoryTheory.Equivalence.IntSequence.mapFunctor`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-mapfunctor), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval), [`_private.Library.ThirdParty.TauCeti.CategoryTheory.Shift.Intertwining.0.TauCeti.Shift.intertwiningComparison`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-shift-intertwining-0-tauceti-shift-intertwiningcomparison).

## File `Library/ThirdParty/TauCeti/CategoryTheory/Shift/Sequence.lean`

<a id="def-tauceti-shift-sequencefunctor"></a>
**`TauCeti.Shift.sequenceFunctor`** (line 57). The sequence of all integral shifts of an object, linked by the shift by one.

```lean
def TauCeti.Shift.sequenceFunctor.{v, u} : (C : Type u) →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.HasShift C ℤ] → CategoryTheory.Functor C (CategoryTheory.shiftEquiv C 1).IntSequence :=
fun (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.HasShift C ℤ] ↦
  {
    obj := fun (X : C) ↦
      { X := fun (n : ℤ) ↦ X⟦n⟧,
        iso := fun (n m : ℤ) (h : n + 1 = m) ↦ (CategoryTheory.shiftFunctorAdd' C n 1 m h).symm.app X },
    map := fun {X Y : C} (f : X ⟶ Y) ↦ { f := fun (n : ℤ) ↦ f⟦n⟧', comm := ⋯ }, map_id := ⋯, map_comp := ⋯ }
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`CategoryTheory.Equivalence.IntSequence.Hom`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-hom).

<a id="def-tauceti-shift-sequencefunctorcompevaliso"></a>
**`TauCeti.Shift.sequenceFunctorCompEvalIso`** (line 74). Evaluation of the canonical shift sequence recovers the original object.

```lean
def TauCeti.Shift.sequenceFunctorCompEvalIso.{v, u} : (C : Type u) →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.HasShift C ℤ] →
      (TauCeti.Shift.sequenceFunctor C).comp CategoryTheory.Equivalence.IntSequence.eval ≅
        CategoryTheory.Functor.id C :=
fun (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.HasShift C ℤ] ↦ CategoryTheory.shiftFunctorZero C ℤ
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`TauCeti.Shift.sequenceFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-sequencefunctor), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

<a id="def-tauceti-shift-sequencefunctorshiftiso"></a>
**`TauCeti.Shift.sequenceFunctorShiftIso`** (line 93). Shifting the object before forming its sequence agrees with reindexing the sequence.

```lean
def TauCeti.Shift.sequenceFunctorShiftIso.{v, u} : (C : Type u) →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.HasShift C ℤ] →
      (k : ℤ) →
        (CategoryTheory.shiftFunctor C k).comp (TauCeti.Shift.sequenceFunctor C) ≅
          (TauCeti.Shift.sequenceFunctor C).comp
            (CategoryTheory.shiftFunctor (CategoryTheory.shiftEquiv C 1).IntSequence k) :=
fun (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.HasShift C ℤ] (k : ℤ) ↦
  CategoryTheory.NatIso.ofComponents
    (fun (X : C) ↦
      TauCeti.Shift.intSequenceIsoMk (fun (n : ℤ) ↦ (CategoryTheory.shiftFunctorAdd' C k n (n + k) ⋯).symm.app X) ⋯)
    ⋯
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`TauCeti.Shift.intSequenceIsoMk`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-intsequenceisomk), [`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-insthasshiftint), [`TauCeti.Shift.sequenceFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-sequencefunctor).

<a id="def-private-library-thirdparty-tauceti-categorytheory-shift-sequence-0-tauceti-shift-evalisosequenceinverse"></a>
**`_private.Library.ThirdParty.TauCeti.CategoryTheory.Shift.Sequence.0.TauCeti.Shift.evalIsoSequenceInverse`** (line 176). Evaluation is naturally the inverse of the canonical sequence equivalence.

```lean
private def TauCeti.Shift.evalIsoSequenceInverse.{v, u} : (C : Type u) →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.HasShift C ℤ] →
      CategoryTheory.Equivalence.IntSequence.eval ≅ (TauCeti.Shift.sequenceFunctor C).inv :=
fun (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.HasShift C ℤ] ↦
  (TauCeti.Shift.sequenceFunctorCompEvalIso C).isoInverseComp ≪≫ (TauCeti.Shift.sequenceFunctor C).inv.rightUnitor
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`TauCeti.Shift.sequenceFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-sequencefunctor), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval), [`TauCeti.Shift.sequenceFunctorCompEvalIso`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-sequencefunctorcompevaliso).

<a id="def-tauceti-shift-evalcommshiftofhasshift"></a>
**`TauCeti.Shift.evalCommShiftOfHasShift`** (line 183). Evaluation of shift sequences commutes with the already installed shift on the category.

```lean
@[instance_reducible] def TauCeti.Shift.evalCommShiftOfHasShift.{v, u} : (C : Type u) →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.HasShift C ℤ] → CategoryTheory.Equivalence.IntSequence.eval.CommShift ℤ :=
fun (C : Type u) [CategoryTheory.Category.{v, u} C] [CategoryTheory.HasShift C ℤ] ↦
  CategoryTheory.Functor.CommShift.ofIso (TauCeti.Shift.evalIsoSequenceInverse✝ C).symm ℤ
```

Uses: [`CategoryTheory.Equivalence.IntSequence.instCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-instcategory), [`CategoryTheory.Equivalence.IntSequence`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence), [`_private.Library.ThirdParty.TauCeti.CategoryTheory.Shift.Sequence.0.TauCeti.Shift.evalIsoSequenceInverse`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-categorytheory-shift-sequence-0-tauceti-shift-evalisosequenceinverse), [`CategoryTheory.Equivalence.IntSequence.instHasShiftInt`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-insthasshiftint), [`TauCeti.Shift.sequenceFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-shift-sequencefunctor), [`CategoryTheory.Equivalence.IntSequence.eval`](VERIFY-DEFINITIONS-4.md#def-categorytheory-equivalence-intsequence-eval).

## File `Library/ThirdParty/TauCeti/Combinatorics/Quiver/TotalPath.lean`

<a id="def-tauceti-quiver-totalpath"></a>
**`TauCeti.Quiver.TotalPath`** (line 74). The total space of the paths of a quiver: a path together with its source and target.

```lean
@[reducible] def TauCeti.Quiver.TotalPath.{u, v} : (Q : Type u) → [Quiver Q] → Type (max u v) :=
fun (Q : Type u) [Quiver Q] ↦ (a : Q) × (b : Q) × Quiver.Path a b
```

<a id="def-tauceti-quiver-totalpath-mul"></a>
**`TauCeti.Quiver.TotalPath.mul?`** (line 128). Concatenation of indexed paths in the *later factor first* order used by the path algebra: `x.mul? y` traces `y` and then `x`, and is `none` unless `y` ends where `x` starts.

```lean
def TauCeti.Quiver.TotalPath.mul?.{u, v} : {Q : Type u} →
  [inst : Quiver Q] → TauCeti.Quiver.TotalPath Q → TauCeti.Quiver.TotalPath Q → Option (TauCeti.Quiver.TotalPath Q) :=
fun {Q : Type u} [Quiver Q] (x y : TauCeti.Quiver.TotalPath Q) ↦
  if h : y.snd.fst = x.fst then some ⟨y.fst, ⟨x.snd.fst, (h ▸ y.snd.snd).comp x.snd.snd⟩⟩ else none
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath).

## File `Library/ThirdParty/TauCeti/LinearAlgebra/Graded/LinearMap.lean`

<a id="def-tauceti-linearmap-ishomogeneous"></a>
**`TauCeti.LinearMap.IsHomogeneous`** (line 59). A linear map is homogeneous of degree `q` if it maps the degree-`p` piece of `𝒜` into the degree-`p + q` piece of `ℬ`.

```lean
def TauCeti.LinearMap.IsHomogeneous.{uR, uι, uM, uN, u_1, u_2} : {R : Type uR} →
  {ι : Type uι} →
    {M : Type uM} →
      {N : Type uN} →
        {σM : Type u_1} →
          {σN : Type u_2} →
            [inst : Semiring R] →
              [AddMonoid ι] →
                [inst_2 : AddCommMonoid M] →
                  [inst_3 : AddCommMonoid N] →
                    [inst_4 : _root_.Module R M] →
                      [inst_5 : _root_.Module R N] →
                        [SetLike σM M] → [SetLike σN N] → (M →ₗ[R] N) → (ι → σM) → (ι → σN) → ι → Prop :=
fun {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN} {σM : Type u_1} {σN : Type u_2} [Semiring R] [AddMonoid ι]
    [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M] [_root_.Module R N] [SetLike σM M] [SetLike σN N]
    (f : M →ₗ[R] N) (𝒜 : ι → σM) (ℬ : ι → σN) (q : ι) ↦
  ∀ ⦃p : ι⦄ ⦃x : M⦄, x ∈ 𝒜 p → f x ∈ ℬ (p + q)
```

## File `Library/ThirdParty/TauCeti/RepresentationTheory/Quiver/PathAlgebra/Basic.lean`

<a id="def-tauceti-pathalgebra"></a>
**`TauCeti.pathAlgebra`** (line 116). The path algebra of a quiver `Q` over `k`: the free `k`-module on the paths of `Q`, with multiplication the concatenation of composable paths in the *later factor first* order, and `0` on non-composable pairs.

```lean
def TauCeti.pathAlgebra.{u, v, w} : (k : Type w) → (Q : Type u) → [Zero k] → [Quiver Q] → Type (max w v u) :=
fun (k : Type w) (Q : Type u) [Zero k] [Quiver Q] ↦ TauCeti.Quiver.TotalPath Q →₀ k
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath).

<a id="def-tauceti-pathalgebra-instaddcommmonoidpathalgebra"></a>
**`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`** (line 135). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : AddCommMonoid k] → [inst_1 : Quiver Q] → AddCommMonoid (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [AddCommMonoid k] [Quiver Q] ↦
  let __spread.0 := inferInstance;
  { toZero := __spread.0.toZero, toAdd := __spread.0.toAdd, add_assoc := ⋯, zero_add := ⋯, add_zero := ⋯,
    nsmul := fun (n : ℕ) (f : TauCeti.pathAlgebra k Q) ↦ SMul.smul n f, nsmul_zero := ⋯, nsmul_succ := ⋯,
    add_comm := ⋯ }
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebra-single"></a>
**`TauCeti.PathAlgebra.single`** (line 142). The basis element of the path algebra attached to a path, with a coefficient.

```lean
def TauCeti.PathAlgebra.single.{u, v, w} : {k : Type w} →
  {Q : Type u} →
    [inst : AddCommMonoid k] → [inst_1 : Quiver Q] → TauCeti.Quiver.TotalPath Q → k → TauCeti.pathAlgebra k Q :=
fun {k : Type w} {Q : Type u} [AddCommMonoid k] [Quiver Q] (x : TauCeti.Quiver.TotalPath Q) (c : k) ↦ fun₀ | x => c
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebra-instmodulepathalgebra"></a>
**`TauCeti.PathAlgebra.instModulePathAlgebra`** (line 173). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instModulePathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : Semiring k] → [inst_1 : Quiver Q] → _root_.Module k (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [Semiring k] [Quiver Q] ↦
  have __spread.0 := inferInstance;
  { smul := fun (r : k) (f : TauCeti.pathAlgebra k Q) ↦ SMul.smul r f, mul_smul := ⋯, one_smul := ⋯, smul_zero := ⋯,
    smul_add := ⋯, add_smul := ⋯, zero_smul := ⋯ }
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-tauceti-pathalgebra-instmulpathalgebra"></a>
**`TauCeti.PathAlgebra.instMulPathAlgebra`** (line 336). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instMulPathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : NonUnitalNonAssocSemiring k] → [inst_1 : Quiver Q] → Mul (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [NonUnitalNonAssocSemiring k] [Quiver Q] ↦
  {
    mul := fun (f g : TauCeti.pathAlgebra k Q) ↦
      Finsupp.sum f fun (x : TauCeti.Quiver.TotalPath Q) (a : k) ↦
        Finsupp.sum g fun (y : TauCeti.Quiver.TotalPath Q) (b : k) ↦
          (x.mul? y).elim 0 fun (z : TauCeti.Quiver.TotalPath Q) ↦ fun₀ | z => a * b }
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra), [`TauCeti.Quiver.TotalPath.mul?`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath-mul).

<a id="def-tauceti-pathalgebra-instnonunitalnonassocsemiringpathalgebra"></a>
**`TauCeti.PathAlgebra.instNonUnitalNonAssocSemiringPathAlgebra`** (line 347). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instNonUnitalNonAssocSemiringPathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} →
    [inst : NonUnitalNonAssocSemiring k] → [inst_1 : Quiver Q] → NonUnitalNonAssocSemiring (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [NonUnitalNonAssocSemiring k] [Quiver Q] ↦
  { toAddCommMonoid := TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra,
    toMul := TauCeti.PathAlgebra.instMulPathAlgebra, left_distrib := ⋯, right_distrib := ⋯, zero_mul := ⋯,
    mul_zero := ⋯ }
```

Uses: [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra), [`TauCeti.PathAlgebra.instMulPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmulpathalgebra).

<a id="def-tauceti-pathalgebra-instnonunitalsemiringpathalgebra"></a>
**`TauCeti.PathAlgebra.instNonUnitalSemiringPathAlgebra`** (line 378). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instNonUnitalSemiringPathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : NonUnitalSemiring k] → [inst_1 : Quiver Q] → NonUnitalSemiring (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [NonUnitalSemiring k] [Quiver Q] ↦
  { toNonUnitalNonAssocSemiring := TauCeti.PathAlgebra.instNonUnitalNonAssocSemiringPathAlgebra, mul_assoc := ⋯ }
```

Uses: [`TauCeti.PathAlgebra.instNonUnitalNonAssocSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instnonunitalnonassocsemiringpathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebra-ofpath"></a>
**`TauCeti.PathAlgebra.ofPath`** (line 389). The basis element of the path algebra attached to a path.

```lean
def TauCeti.PathAlgebra.ofPath.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : Semiring k] → [inst_1 : Quiver Q] → TauCeti.Quiver.TotalPath Q → TauCeti.pathAlgebra k Q :=
fun {k : Type w} {Q : Type u} [Semiring k] [Quiver Q] (x : TauCeti.Quiver.TotalPath Q) ↦ TauCeti.PathAlgebra.single x 1
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.single`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-single).

<a id="def-tauceti-pathalgebra-vertexidempotent"></a>
**`TauCeti.PathAlgebra.vertexIdempotent`** (line 427). The idempotent of the path algebra attached to a vertex: the trivial path at that vertex.

```lean
def TauCeti.PathAlgebra.vertexIdempotent.{u, v, w} : (k : Type w) →
  {Q : Type u} → [inst : Semiring k] → [inst_1 : Quiver Q] → Q → TauCeti.pathAlgebra k Q :=
fun (k : Type w) {Q : Type u} [Semiring k] [Quiver Q] (v : Q) ↦ TauCeti.PathAlgebra.ofPath ⟨v, ⟨v, Quiver.Path.nil⟩⟩
```

Uses: [`TauCeti.PathAlgebra.ofPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-ofpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebra-instonepathalgebra"></a>
**`TauCeti.PathAlgebra.instOnePathAlgebra`** (line 511). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instOnePathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : Semiring k] → [inst_1 : Quiver Q] → [Finite Q] → One (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [Semiring k] [Quiver Q] [Finite Q] ↦
  { one := ∑ v : Q, TauCeti.PathAlgebra.vertexIdempotent k v }
```

Uses: [`TauCeti.PathAlgebra.vertexIdempotent`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-vertexidempotent), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-tauceti-pathalgebra-instsemiringpathalgebra"></a>
**`TauCeti.PathAlgebra.instSemiringPathAlgebra`** (line 541). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instSemiringPathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : Semiring k] → [inst_1 : Quiver Q] → [Finite Q] → Semiring (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [Semiring k] [Quiver Q] [Finite Q] ↦
  { toAddCommMonoid := TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra,
    toOne := TauCeti.PathAlgebra.instOnePathAlgebra,
    toMul := TauCeti.PathAlgebra.instNonUnitalSemiringPathAlgebra.toMul, mul_assoc := ⋯, one_mul := ⋯, mul_one := ⋯,
    npow := npowRecAuto, npow_zero := ⋯, npow_succ := ⋯, zero_mul := ⋯, mul_zero := ⋯, left_distrib := ⋯,
    right_distrib := ⋯, natCast := Nat.unaryCast, natCast_zero := ⋯, natCast_succ := ⋯ }
```

Uses: [`TauCeti.PathAlgebra.instOnePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instonepathalgebra), [`TauCeti.PathAlgebra.instNonUnitalSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instnonunitalsemiringpathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-tauceti-pathalgebra-instaddcommgrouppathalgebra"></a>
**`TauCeti.PathAlgebra.instAddCommGroupPathAlgebra`** (line 571). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instAddCommGroupPathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : Quiver Q] → [inst_1 : AddCommGroup k] → AddCommGroup (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [Quiver Q] [AddCommGroup k] ↦
  let __spread.0 := inferInstance;
  let __AddCommMonoid := inferInstance;
  { toAddMonoid := __AddCommMonoid.toAddMonoid, toNeg := __spread.0.toNeg, toSub := __spread.0.toSub,
    zsmul := fun (n : ℤ) (f : TauCeti.pathAlgebra k Q) ↦ SMul.smul n f, sub_eq_add_neg := ⋯, zsmul_zero' := ⋯,
    zsmul_succ' := ⋯, zsmul_neg' := ⋯, neg_add_cancel := ⋯, add_comm := ⋯ }
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-tauceti-pathalgebra-instringpathalgebraoffinite"></a>
**`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`** (line 580). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instRingPathAlgebraOfFinite.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : Quiver Q] → [inst_1 : Ring k] → [Finite Q] → Ring (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [Quiver Q] [Ring k] [Finite Q] ↦
  { toSemiring := TauCeti.PathAlgebra.instSemiringPathAlgebra,
    toNeg := TauCeti.PathAlgebra.instAddCommGroupPathAlgebra.toNeg,
    toSub := TauCeti.PathAlgebra.instAddCommGroupPathAlgebra.toSub,
    toZSMul := TauCeti.PathAlgebra.instAddCommGroupPathAlgebra.toZSMul, sub_eq_add_neg := ⋯, zsmul_zero' := ⋯,
    zsmul_succ' := ⋯, zsmul_neg' := ⋯, neg_add_cancel := ⋯, intCast := Int.castDef, intCast_ofNat := ⋯,
    intCast_negSucc := ⋯ }
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommGroupPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommgrouppathalgebra).

<a id="def-tauceti-pathalgebra-instalgebrapathalgebra"></a>
**`TauCeti.PathAlgebra.instAlgebraPathAlgebra`** (line 613). 

```lean
@[instance_reducible] def TauCeti.PathAlgebra.instAlgebraPathAlgebra.{u, v, w} : {k : Type w} →
  {Q : Type u} →
    [inst : CommSemiring k] → [inst_1 : Quiver Q] → [inst_2 : Finite Q] → Algebra k (TauCeti.pathAlgebra k Q) :=
fun {k : Type w} {Q : Type u} [CommSemiring k] [Quiver Q] [Finite Q] ↦ Algebra.ofModule ⋯ ⋯
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebrabasis"></a>
**`TauCeti.pathAlgebraBasis`** (line 631). The paths of `Q` are a `k`-basis of the path algebra.

```lean
def TauCeti.pathAlgebraBasis.{u, v, w} : (k : Type w) →
  (Q : Type u) →
    [inst : Semiring k] → [inst_1 : Quiver Q] → Module.Basis (TauCeti.Quiver.TotalPath Q) k (TauCeti.pathAlgebra k Q) :=
fun (k : Type w) (Q : Type u) [Semiring k] [Quiver Q] ↦ Finsupp.basisSingleOne
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-tauceti-pathalgebra-liftlinear"></a>
**`TauCeti.PathAlgebra.liftLinear`** (line 807). The `k`-linear map extending an assignment of module elements to the basis paths.

```lean
def TauCeti.PathAlgebra.liftLinear.{u, v, w, u_1} : (k : Type w) →
  {Q : Type u} →
    {B : Type u_1} →
      [inst : Semiring k] →
        [inst_1 : Quiver Q] →
          [inst_2 : AddCommMonoid B] →
            [inst_3 : _root_.Module k B] → (TauCeti.Quiver.TotalPath Q → B) → TauCeti.pathAlgebra k Q →ₗ[k] B :=
fun (k : Type w) {Q : Type u} {B : Type u_1} [Semiring k] [Quiver Q] [AddCommMonoid B] [_root_.Module k B]
    (F : TauCeti.Quiver.TotalPath Q → B) ↦
  ((TauCeti.pathAlgebraBasis k Q).constr ℕ) F
```

Uses: [`TauCeti.pathAlgebraBasis`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebrabasis), [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-tauceti-pathalgebra-liftalghom"></a>
**`TauCeti.PathAlgebra.liftAlgHom`** (line 948). The universal property of the path algebra: an assignment `F` of elements of a `k`-algebra `B` to the basis paths extends to a `k`-algebra homomorphism `kQ →ₐ[k] B` as soon as it turns the three defining products of `kQ` into products in `B` — composable paths concatenate (`hcomp`, later factor first, as `TauCeti.PathAlgebra.single_mul_single_of_comp` multiplies them), paths that do not meet annihilate one another (`hzero`), and the trivial paths give a decomposition of the unit (`hone`), as `TauCeti.PathAlgebra.one_def` says of the vertex idempotents.

```lean
def TauCeti.PathAlgebra.liftAlgHom.{u, v, w, u_1} : (k : Type w) →
  {Q : Type u} →
    {B : Type u_1} →
      [inst : CommSemiring k] →
        [inst_1 : Quiver Q] →
          [inst_2 : Semiring B] →
            [inst_3 : Algebra k B] →
              (F : TauCeti.Quiver.TotalPath Q → B) →
                (∀ {a b c : Q} (p : Quiver.Path a b) (q : Quiver.Path c a),
                    F ⟨a, ⟨b, p⟩⟩ * F ⟨c, ⟨a, q⟩⟩ = F ⟨c, ⟨b, q.comp p⟩⟩) →
                  (∀ {x y : TauCeti.Quiver.TotalPath Q}, y.snd.fst ≠ x.fst → F x * F y = 0) →
                    [inst_4 : Finite Q] → ∑ v : Q, F ⟨v, ⟨v, Quiver.Path.nil⟩⟩ = 1 → TauCeti.pathAlgebra k Q →ₐ[k] B :=
fun (k : Type w) {Q : Type u} {B : Type u_1} [CommSemiring k] [Quiver Q] [Semiring B] [Algebra k B]
    (F : TauCeti.Quiver.TotalPath Q → B)
    (hcomp :
      ∀ {a b c : Q} (p : Quiver.Path a b) (q : Quiver.Path c a), F ⟨a, ⟨b, p⟩⟩ * F ⟨c, ⟨a, q⟩⟩ = F ⟨c, ⟨b, q.comp p⟩⟩)
    (hzero : ∀ {x y : TauCeti.Quiver.TotalPath Q}, y.snd.fst ≠ x.fst → F x * F y = 0) [Finite Q]
    (hone : ∑ v : Q, F ⟨v, ⟨v, Quiver.Path.nil⟩⟩ = 1) ↦
  AlgHom.ofLinearMap (TauCeti.PathAlgebra.liftLinear k F) ⋯ ⋯
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.PathAlgebra.liftLinear`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-liftlinear), [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebra-ofarrow"></a>
**`TauCeti.PathAlgebra.ofArrow`** (line 1046). The path-algebra element attached to an arrow.

```lean
def TauCeti.PathAlgebra.ofArrow.{u, v, w} : {k : Type w} →
  {Q : Type u} → [inst : Semiring k] → [inst_1 : Quiver Q] → {a b : Q} → (a ⟶ b) → TauCeti.pathAlgebra k Q :=
fun {k : Type w} {Q : Type u} [Semiring k] [Quiver Q] {a b : Q} (e : a ⟶ b) ↦
  TauCeti.PathAlgebra.ofPath ⟨a, ⟨b, e.toPath⟩⟩
```

Uses: [`TauCeti.PathAlgebra.ofPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-ofpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

## File `Library/ThirdParty/TauCeti/RepresentationTheory/Quiver/PathAlgebra/Cyclic/Derivative.lean`

<a id="def-private-library-thirdparty-tauceti-representationtheory-quiver-pathalgebra-cyclic-derivative-0-tauceti-pathalgebra-cyclicderivativepath"></a>
**`_private.Library.ThirdParty.TauCeti.RepresentationTheory.Quiver.PathAlgebra.Cyclic.Derivative.0.TauCeti.PathAlgebra.cyclicDerivativePath`** (line 88). The sum, over the ways of writing a path `p` as a path `v`, then the arrow `a : i ⟶ j`, then a path `u`, of `ofPath v * y * ofPath u * e_j`.

```lean
@[irreducible] private def TauCeti.PathAlgebra.cyclicDerivativePath.{u, v, w} : (k : Type w) →
  [inst : Semiring k] →
    {Q : Type u} →
      [inst_1 : Quiver Q] →
        {i j : Q} → (i ⟶ j) → {s t : Q} → Quiver.Path s t → TauCeti.pathAlgebra k Q → TauCeti.pathAlgebra k Q :=
fun (k : Type w) [Semiring k] {Q : Type u} [Quiver Q] {i j : Q} (a : i ⟶ j) {s t : Q} (a_1 : Quiver.Path s t)
    (a_2 : TauCeti.pathAlgebra k Q) ↦
  TauCeti.PathAlgebra.cyclicDerivativePath._unary✝ k a ⟨s, ⟨t, ⟨a_1, a_2⟩⟩⟩
```

Uses: [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebra-cyclicderivative"></a>
**`TauCeti.PathAlgebra.cyclicDerivative`** (line 315). The cyclic derivative `∂_a` with respect to an arrow `a : i ⟶ j`.

```lean
def TauCeti.PathAlgebra.cyclicDerivative.{u, v, w} : (k : Type w) →
  [inst : Semiring k] →
    {Q : Type u} → [inst_1 : Quiver Q] → {i j : Q} → (i ⟶ j) → TauCeti.pathAlgebra k Q →ₗ[k] TauCeti.pathAlgebra k Q :=
fun (k : Type w) [Semiring k] {Q : Type u} [Quiver Q] {i j : Q} (a : i ⟶ j) ↦
  TauCeti.PathAlgebra.liftLinear k fun (x : TauCeti.Quiver.TotalPath Q) ↦
    TauCeti.PathAlgebra.cyclicDerivativePath✝ k a x.snd.snd (TauCeti.PathAlgebra.vertexIdempotent k x.fst)
```

Uses: [`_private.Library.ThirdParty.TauCeti.RepresentationTheory.Quiver.PathAlgebra.Cyclic.Derivative.0.TauCeti.PathAlgebra.cyclicDerivativePath`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-representationtheory-quiver-pathalgebra-cyclic-derivative-0-tauceti-pathalgebra-cyclicderivativepath), [`TauCeti.PathAlgebra.liftLinear`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-liftlinear), [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.vertexIdempotent`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-vertexidempotent), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

## File `Library/ThirdParty/TauCeti/RepresentationTheory/Quiver/PathAlgebra/Derivation.lean`

<a id="def-private-library-thirdparty-tauceti-representationtheory-quiver-pathalgebra-derivation-0-tauceti-pathalgebra-liftderivationpath"></a>
**`_private.Library.ThirdParty.TauCeti.RepresentationTheory.Quiver.PathAlgebra.Derivation.0.TauCeti.PathAlgebra.liftDerivationPath`** (line 82). The value of `TauCeti.PathAlgebra.liftDerivation` on a basis path.

```lean
@[irreducible] private def TauCeti.PathAlgebra.liftDerivationPath.{u, v, w} : (k : Type w) →
  [inst : CommRing k] →
    {Q : Type u} →
      [inst_1 : Quiver Q] →
        ({a b : Q} → (a ⟶ b) → ℤ) →
          ({a b : Q} → (a ⟶ b) → TauCeti.pathAlgebra k Q) → {a b : Q} → Quiver.Path a b → TauCeti.pathAlgebra k Q :=
fun (k : Type w) [CommRing k] {Q : Type u} [Quiver Q] (wt : {a b : Q} → (a ⟶ b) → ℤ)
    (f : {a b : Q} → (a ⟶ b) → TauCeti.pathAlgebra k Q) {a b : Q} (a_1 : Quiver.Path a b) ↦
  TauCeti.PathAlgebra.liftDerivationPath._unary✝ k wt f ⟨a, ⟨b, a_1⟩⟩
```

Uses: [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-pathalgebra-liftderivation"></a>
**`TauCeti.PathAlgebra.liftDerivation`** (line 112). The graded derivation of a path algebra extending an assignment on arrows.

```lean
def TauCeti.PathAlgebra.liftDerivation.{u, v, w} : (k : Type w) →
  [inst : CommRing k] →
    {Q : Type u} →
      [inst_1 : Quiver Q] →
        ({a b : Q} → (a ⟶ b) → ℤ) →
          ({a b : Q} → (a ⟶ b) → TauCeti.pathAlgebra k Q) → TauCeti.pathAlgebra k Q →ₗ[k] TauCeti.pathAlgebra k Q :=
fun (k : Type w) [CommRing k] {Q : Type u} [Quiver Q] (wt : {a b : Q} → (a ⟶ b) → ℤ)
    (f : {a b : Q} → (a ⟶ b) → TauCeti.pathAlgebra k Q) ↦
  TauCeti.PathAlgebra.liftLinear k fun (x : TauCeti.Quiver.TotalPath Q) ↦
    TauCeti.PathAlgebra.liftDerivationPath✝ k (fun {a b : Q} ↦ wt) (fun {a b : Q} ↦ f) x.snd.snd
```

Uses: [`TauCeti.PathAlgebra.liftLinear`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-liftlinear), [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`_private.Library.ThirdParty.TauCeti.RepresentationTheory.Quiver.PathAlgebra.Derivation.0.TauCeti.PathAlgebra.liftDerivationPath`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-representationtheory-quiver-pathalgebra-derivation-0-tauceti-pathalgebra-liftderivationpath), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

## File `Library/ThirdParty/TauCeti/RepresentationTheory/Quiver/PathAlgebra/Grading.lean`

<a id="def-tauceti-pathalgebra-gradeby"></a>
**`TauCeti.PathAlgebra.gradeBy`** (line 121). The degree-`m` piece of the grading of the path algebra by the arrow weight `wt`: the `k`-span of the paths whose arrows have weights summing to `m`.

```lean
def TauCeti.PathAlgebra.gradeBy.{u, v, w, u_1} : (k : Type w) →
  [inst : Semiring k] →
    {Q : Type u} →
      [inst_1 : Quiver Q] →
        {M : Type u_1} → [AddMonoid M] → ({a b : Q} → (a ⟶ b) → M) → M → Submodule k (TauCeti.pathAlgebra k Q) :=
fun (k : Type w) [Semiring k] {Q : Type u} [Quiver Q] {M : Type u_1} [AddMonoid M] (wt : {a b : Q} → (a ⟶ b) → M)
    (m : M) ↦
  Submodule.span k
    ((fun (x : TauCeti.Quiver.TotalPath Q) ↦ TauCeti.PathAlgebra.ofPath x) ''
      {x : TauCeti.Quiver.TotalPath Q | Quiver.Path.addWeight (fun {i j : Q} ↦ wt) x.snd.snd = m})
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.ofPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-ofpath), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-private-library-thirdparty-tauceti-representationtheory-quiver-pathalgebra-grading-0-tauceti-pathalgebra-gradebysummand"></a>
**`_private.Library.ThirdParty.TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading.0.TauCeti.PathAlgebra.gradeBySummand`** (line 300). The summand of the direct sum attached to a basis path: the path itself, in the degree its weight names.

```lean
private def TauCeti.PathAlgebra.gradeBySummand.{u, v, w, u_1} : (k : Type w) →
  {Q : Type u} →
    [inst : CommSemiring k] →
      [inst_1 : Quiver Q] →
        {M : Type u_1} →
          [inst_2 : AddCommMonoid M] →
            (wt : {a b : Q} → (a ⟶ b) → M) →
              [DecidableEq M] →
                TauCeti.Quiver.TotalPath Q →
                  DirectSum M fun (m : M) ↦ ↥(TauCeti.PathAlgebra.gradeBy k (fun {a b : Q} ↦ wt) m) :=
fun (k : Type w) {Q : Type u} [CommSemiring k] [Quiver Q] {M : Type u_1} [AddCommMonoid M]
    (wt : {a b : Q} → (a ⟶ b) → M) [DecidableEq M] (x : TauCeti.Quiver.TotalPath Q) ↦
  (DirectSum.of (fun (m : M) ↦ ↥(TauCeti.PathAlgebra.gradeBy k (fun {a b : Q} ↦ wt) m))
      (Quiver.Path.addWeight (fun {i j : Q} ↦ wt) x.snd.snd))
    ⟨TauCeti.PathAlgebra.ofPath x, ⋯⟩
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.ofPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-ofpath), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra).

<a id="def-tauceti-pathalgebra-decomposealghom"></a>
**`TauCeti.PathAlgebra.decomposeAlgHom`** (line 344). The algebra homomorphism into the direct sum of graded pieces that decomposes elements by weight.

```lean
def TauCeti.PathAlgebra.decomposeAlgHom.{u, v, w, u_1} : (k : Type w) →
  {Q : Type u} →
    [inst : CommSemiring k] →
      [inst_1 : Quiver Q] →
        [inst_2 : Finite Q] →
          {M : Type u_1} →
            [inst_3 : AddCommMonoid M] →
              (wt : {a b : Q} → (a ⟶ b) → M) →
                [inst_4 : DecidableEq M] →
                  TauCeti.pathAlgebra k Q →ₐ[k]
                    DirectSum M fun (m : M) ↦ ↥(TauCeti.PathAlgebra.gradeBy k (fun {a b : Q} ↦ wt) m) :=
fun (k : Type w) {Q : Type u} [CommSemiring k] [Quiver Q] [Finite Q] {M : Type u_1} [AddCommMonoid M]
    (wt : {a b : Q} → (a ⟶ b) → M) [DecidableEq M] ↦
  TauCeti.PathAlgebra.liftAlgHom k (TauCeti.PathAlgebra.gradeBySummand✝ k fun {a b : Q} ↦ wt) ⋯ ⋯ ⋯
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.PathAlgebra.liftAlgHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-liftalghom), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra), [`_private.Library.ThirdParty.TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading.0.TauCeti.PathAlgebra.gradeBySummand`](VERIFY-DEFINITIONS-4.md#def-private-library-thirdparty-tauceti-representationtheory-quiver-pathalgebra-grading-0-tauceti-pathalgebra-gradebysummand).

<a id="def-tauceti-pathalgebra-gradeby-gradedalgebra"></a>
**`TauCeti.PathAlgebra.gradeBy.gradedAlgebra`** (line 393). The grading by an arrow weight: the path algebra of a finite quiver is `M`-graded by the weight `wt`, with the span of the paths of weight `m` in degree `m`.

```lean
@[instance_reducible] def TauCeti.PathAlgebra.gradeBy.gradedAlgebra.{u, v, w, u_1} : (k : Type w) →
  {Q : Type u} →
    [inst : CommSemiring k] →
      [inst_1 : Quiver Q] →
        [inst_2 : Finite Q] →
          {M : Type u_1} →
            [inst_3 : AddCommMonoid M] →
              (wt : {a b : Q} → (a ⟶ b) → M) →
                [inst_4 : DecidableEq M] → GradedAlgebra (TauCeti.PathAlgebra.gradeBy k fun {a b : Q} ↦ wt) :=
fun (k : Type w) {Q : Type u} [CommSemiring k] [Quiver Q] [Finite Q] {M : Type u_1} [AddCommMonoid M]
    (wt : {a b : Q} → (a ⟶ b) → M) [DecidableEq M] ↦
  GradedAlgebra.ofAlgHom (TauCeti.PathAlgebra.gradeBy k fun {a b : Q} ↦ wt)
    (TauCeti.PathAlgebra.decomposeAlgHom k fun {a b : Q} ↦ wt) ⋯ ⋯
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.PathAlgebra.decomposeAlgHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-decomposealghom), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby).

## File `Library/ThirdParty/TauCeti/RepresentationTheory/Quiver/PathAlgebra/Map.lean`

<a id="def-prefunctor-maptotalpath"></a>
**`Prefunctor.mapTotalPath`** (line 72). The indexed path of `R` obtained by pushing an indexed path of `Q` along a prefunctor.

```lean
def Prefunctor.mapTotalPath.{u, u', v, v'} : {Q : Type u} →
  {R : Type u'} →
    [inst : Quiver Q] → [inst_1 : Quiver R] → Q ⥤q R → TauCeti.Quiver.TotalPath Q → TauCeti.Quiver.TotalPath R :=
fun {Q : Type u} {R : Type u'} [Quiver Q] [Quiver R] (φ : Q ⥤q R) (x : TauCeti.Quiver.TotalPath Q) ↦
  ⟨φ.obj x.fst, ⟨φ.obj x.snd.fst, φ.mapPath x.snd.snd⟩⟩
```

Uses: [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath).

<a id="def-tauceti-pathalgebra-mapalghom"></a>
**`TauCeti.PathAlgebra.mapAlgHom`** (line 163). The algebra homomorphism of path algebras induced by a prefunctor bijective on vertices: it sends the basis element of a path to the basis element of the image path.

```lean
def TauCeti.PathAlgebra.mapAlgHom.{u, u', v, v', w} : {Q : Type u} →
  {R : Type u'} →
    [inst : Quiver Q] →
      [inst_1 : Quiver R] →
        (k : Type w) →
          [inst_2 : CommSemiring k] →
            [inst_3 : Finite Q] →
              [inst_4 : Finite R] →
                (φ : Q ⥤q R) → Function.Bijective φ.obj → TauCeti.pathAlgebra k Q →ₐ[k] TauCeti.pathAlgebra k R :=
fun {Q : Type u} {R : Type u'} [Quiver Q] [Quiver R] (k : Type w) [CommSemiring k] [Finite Q] [Finite R] (φ : Q ⥤q R)
    (hφ : Function.Bijective φ.obj) ↦
  TauCeti.PathAlgebra.liftAlgHom k
    (fun (x : TauCeti.Quiver.TotalPath Q) ↦ TauCeti.PathAlgebra.ofPath (φ.mapTotalPath x)) ⋯ ⋯ ⋯
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.PathAlgebra.liftAlgHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-liftalghom), [`TauCeti.Quiver.TotalPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-quiver-totalpath), [`TauCeti.PathAlgebra.ofPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-ofpath), [`Prefunctor.mapTotalPath`](VERIFY-DEFINITIONS-4.md#def-prefunctor-maptotalpath), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

## File `Library/ThirdParty/TauCeti/RepresentationTheory/Quiver/Preprojective/Basic.lean`

<a id="def-tauceti-headbacktrackelem"></a>
**`TauCeti.headBacktrackElem`** (line 134). The head backtrack of an arrow `a : i ⟶ j`: the length-two loop of the doubled quiver at the head `j` of `a` which traverses the formal reverse `a*` and then `a`.

```lean
def TauCeti.headBacktrackElem.{u, v, w} : (k : Type w) →
  {Q : Type u} →
    [inst : Semiring k] → [inst_1 : Quiver Q] → {i j : Q} → (i ⟶ j) → TauCeti.pathAlgebra k (Quiver.Symmetrify Q) :=
fun (k : Type w) {Q : Type u} [Semiring k] [Quiver Q] {i j : Q} (a : i ⟶ j) ↦
  TauCeti.PathAlgebra.ofPath
    ⟨Quiver.Symmetrify.of.obj j,
      ⟨Quiver.Symmetrify.of.obj j,
        (Quiver.reverse (Quiver.Symmetrify.of.map a)).toPath.comp (Quiver.Symmetrify.of.map a).toPath⟩⟩
```

Uses: [`TauCeti.PathAlgebra.ofPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-ofpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-tailbacktrackelem"></a>
**`TauCeti.tailBacktrackElem`** (line 142). The tail backtrack of an arrow `a : i ⟶ j`: the length-two loop of the doubled quiver at the tail `i` of `a` which traverses `a` and then its formal reverse `a*`.

```lean
def TauCeti.tailBacktrackElem.{u, v, w} : (k : Type w) →
  {Q : Type u} →
    [inst : Semiring k] → [inst_1 : Quiver Q] → {i j : Q} → (i ⟶ j) → TauCeti.pathAlgebra k (Quiver.Symmetrify Q) :=
fun (k : Type w) {Q : Type u} [Semiring k] [Quiver Q] {i j : Q} (a : i ⟶ j) ↦
  TauCeti.PathAlgebra.ofPath
    ⟨Quiver.Symmetrify.of.obj i,
      ⟨Quiver.Symmetrify.of.obj i,
        (Quiver.Symmetrify.of.map a).toPath.comp (Quiver.reverse (Quiver.Symmetrify.of.map a)).toPath⟩⟩
```

Uses: [`TauCeti.PathAlgebra.ofPath`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-ofpath), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra).

<a id="def-tauceti-localpreprojectiverelator"></a>
**`TauCeti.localPreprojectiveRelator`** (line 428). The local preprojective relator at a vertex `v`, ```text ρ_v = ∑_{head a = v} a a* - ∑_{tail a = v} a* a, ``` which lives in the corner cut out by `e_v`.

```lean
def TauCeti.localPreprojectiveRelator.{u, v, w} : (k : Type w) →
  {Q : Type u} →
    [inst : Ring k] →
      [inst_1 : Quiver Q] →
        [Fintype Q] → [(i j : Q) → Fintype (i ⟶ j)] → Q → TauCeti.pathAlgebra k (Quiver.Symmetrify Q) :=
fun (k : Type w) {Q : Type u} [Ring k] [Quiver Q] [Fintype Q] [(i j : Q) → Fintype (i ⟶ j)] (v : Q) ↦
  ∑ i : Q, ∑ a : i ⟶ v, TauCeti.headBacktrackElem k a - ∑ j : Q, ∑ a : v ⟶ j, TauCeti.tailBacktrackElem k a
```

Uses: [`TauCeti.tailBacktrackElem`](VERIFY-DEFINITIONS-4.md#def-tauceti-tailbacktrackelem), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.headBacktrackElem`](VERIFY-DEFINITIONS-4.md#def-tauceti-headbacktrackelem), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra), [`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instringpathalgebraoffinite).

## File `Library/Tools028/Main.lean`

<a id="def-hxt28-coneof"></a>
**`HXT28.coneOf`** (line 21). The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations.

```lean
def HXT28.coneOf.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset ι → Set U :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (ρ : ι → U) (c : Finset ι) ↦
  {x : U | ∃ (l : ι → ℝ), (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}
```
