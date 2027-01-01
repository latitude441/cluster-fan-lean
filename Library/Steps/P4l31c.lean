/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4c53
public import Library.Steps.D1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L31C

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Lemma 3.1 (c), "for every such choice". -/
def L31C : Prop :=
  ∀ (Q : CoxFactor) (w x : Q.G) (Ms : Set Q.B),
    (grp Q x) '' (RP Q {y | grp Q w y = y ∨ grp Q w y = -y}) =
      {g | g ∈ roots Q.cs ∧ g ∈ Submodule.span ℝ (simpleRoot '' Ms)} →
    ∀ b ∈ Ms, {j | j ∈ Ms ∧ Jn Q (simpleRoot b) (simpleRoot j)}.ncard = 3 →
      ∀ b' : Q.B, ({j | Jn Q (simpleRoot b') (simpleRoot j)}.ncard = 3 ↔ b' = b)

def UNIT_P4L31C : Prop := L31C

end P4L31C

namespace HXP4L31CAux

open F16 F18 HXRF DIMC

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

theorem simpleRoot_joined_iff_adj (Q : CoxFactor) (i j : Q.B) :
    Jn Q (simpleRoot i) (simpleRoot j) ↔ (F26.coxeterGraph Q.M).Adj i j := by
  have hform : bf Q (simpleRoot i) (simpleRoot j) =
      -Real.cos (Real.pi / (Q.M i j : ℝ)) :=
    F16.Glue.geometricForm_simpleRoot_simpleRoot (M := Q.M) i j
  have hinj : Function.Injective (simpleRoot : Q.B → Q.B →₀ ℝ) :=
    Finsupp.single_left_injective one_ne_zero
  constructor
  · intro h
    apply (D1Aux.adj_iff Q.M i j).2
    refine ⟨fun e => h.1 (congrArg simpleRoot e), ?_⟩
    intro he
    apply h.2
    simp [hform, he]
  · intro hadj
    have hne := ((D1Aux.adj_iff Q.M i j).1 hadj).1
    refine ⟨fun e => hne (hinj e), ?_⟩
    rw [hform]
    exact ne_of_lt (by linarith [D1Aux.E_one_le Q.cs hadj])

theorem simpleRoot_neighbors_eq (Q : CoxFactor) (i : Q.B) :
    {j | Jn Q (simpleRoot i) (simpleRoot j)} = (F26.coxeterGraph Q.M).neighborSet i := by
  ext j
  exact simpleRoot_joined_iff_adj Q i j

end HXP4L31CAux

theorem P4L31C.unitProof_P4L31C : P4L31C.UNIT_P4L31C := by
  unfold P4L31C.UNIT_P4L31C P4L31C.L31C
  intro Q _ _ Ms _ b _ hb b'
  letI : Fintype Q.B := Q.instFintype
  letI : Group Q.G := Q.instGroup
  letI : Finite Q.G := Q.instFinite
  have hD1 := D1.unitProof_D1 Q.B Q.G Q.M Q.cs Q.irr
  have hsubset :
      {j | j ∈ Ms ∧ DIMC.Jn Q (F16.simpleRoot b) (F16.simpleRoot j)} ⊆
        (F26.coxeterGraph Q.M).neighborSet b :=
    fun j hj => (HXP4L31CAux.simpleRoot_joined_iff_adj Q b j).1 hj.2
  have hbranch : D1.IsBranch Q.M b := by
    change 3 ≤ ((F26.coxeterGraph Q.M).neighborSet b).ncard
    rw [← hb]
    exact Set.ncard_le_ncard hsubset
  rw [HXP4L31CAux.simpleRoot_neighbors_eq Q b']
  constructor
  · intro hb'
    have hbranch' : D1.IsBranch Q.M b' := le_of_eq hb'.symm
    exact hD1.1.2.1 b' b hbranch' hbranch
  · intro h
    subst b'
    exact hD1.1.2.2.1 b hbranch
