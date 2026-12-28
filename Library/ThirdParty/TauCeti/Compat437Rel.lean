/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.TauCeti.AlgebraicTopology.Singular.Relative

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti. Changed here: the module names, and what the Lean version of this repository needs. -/

-- The original project sets these two options for all its files.
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A block of the newer `Singular.Relative`. -/

public section

open CategoryTheory Limits

universe v u w

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (P : TopPair.{w}) (R : C)

/-- The subspace inclusion on singular chains has a cokernel, given by relative chains. -/
instance hasCokernel_singularChainComplexFunctor_obj_map_map :
    HasCokernel (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map) := by
  rw [TauCeti.singularChainComplexFunctor_obj_map, ← toSSetPair_obj_hom]
  exact HasColimit.mk ⟨_, P.isColimitCokernelCoforkSingularChainComplex R⟩

/-- The cokernel of the map of singular chains induced by the inclusion of the subspace of a pair
`P` is the relative singular chain complex of `P`. The isomorphism is induced by the quotient map
(`TopPair.π_cokernelSingularChainComplexIso_hom`). -/
@[no_expose]
noncomputable def cokernelSingularChainComplexIso :
    cokernel (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map) ≅
      P.singularChainComplex R :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (parallelPair (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
      P.map) 0)) (P.isColimitCokernelCoforkSingularChainComplex R)

/-- The identification of the cokernel with the relative singular chain complex of a pair is
induced by the quotient map from the singular chains of the ambient space. -/
@[reassoc]
lemma π_cokernelSingularChainComplexIso_hom :
    cokernel.π _ ≫ (P.cokernelSingularChainComplexIso R).hom = P.singularChainComplexπ R :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- The inverse identification of the relative singular chain complex of a pair with the cokernel
sends the quotient map from the singular chains of the ambient space to the cokernel map. -/
@[reassoc]
lemma singularChainComplexπ_comp_cokernelSingularChainComplexIso_inv :
    P.singularChainComplexπ R ≫ (P.cokernelSingularChainComplexIso R).inv =
      cokernel.π (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map) :=
  (Iso.comp_inv_eq _).2 (π_cokernelSingularChainComplexIso_hom P R).symm

/-- The identification `TopPair.cokernelSingularChainComplexIso` commutes with the maps on
cokernels and relative chains induced by a morphism of topological pairs. -/
@[reassoc (attr := simp↓)]
lemma cokernelSingularChainComplexIso_naturality {P Q : TopPair.{w}} (f : P ⟶ Q) (R : C) :
    cokernel.map (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map)
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map Q.map)
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.snd f))
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.fst f))
        (by rw [← Functor.map_comp, ← Functor.map_comp, Hom.w f]) ≫
      (Q.cokernelSingularChainComplexIso R).hom =
    (P.cokernelSingularChainComplexIso R).hom ≫ singularChainComplexMap f R := by
  have h :
      (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.fst f)) ≫
          Q.singularChainComplexπ R =
        P.singularChainComplexπ R ≫ singularChainComplexMap f R := by
    rw [TauCeti.singularChainComplexFunctor_obj_map]
    exact singularChainComplexπ_pair_naturality f R
  apply (cancel_epi (cokernel.π _)).1
  simp only [cokernel.π_desc_assoc, Category.assoc, π_cokernelSingularChainComplexIso_hom,
    π_cokernelSingularChainComplexIso_hom_assoc]
  exact h

end TopPair
