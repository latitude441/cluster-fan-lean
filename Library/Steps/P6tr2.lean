/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6TR2

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The second sentence of Lemma 2.2 of the sixth paper. -/
def TR2 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (u : Q.G), 2 ≤ Fintype.card Q.B →
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F u v) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F u v) →
      (∃ φ, LTJ.Induced Q g φ) ∧
      ∀ φ, LTJ.Induced Q g φ →
        ((LCTRE.rchi (Kfw Q.cs Q.chi F u) : ℤ) : ℚ) =
          LTJ.sg ((Fintype.card Q.B : ℤ) - 1) * LinearMap.trace ℚ _ (φ (Fintype.card Q.B))

def UNIT_P6TR2 : Prop := TR2

end P6TR2

theorem P6TR2.unitProof_P6TR2 : P6TR2.UNIT_P6TR2 := by
  intro Q F u _
  have hSG2 := SG2.unitProof_SG2 Q F u
  refine ⟨hSG2.1, ?_⟩
  intro g hg
  refine ⟨(hSG2.2 g hg).1, ?_⟩
  intro φ hφ
  rw [← HXSG2Aux.lam_eq Q F u g hg φ hφ]
  congr 1
  apply HXLTJAux.sg_congr
  push_cast
  omega
