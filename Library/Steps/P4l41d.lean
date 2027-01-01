/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4l41a
public import Library.Steps.P4l31d
public import Library.Steps.P4l31p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L41D

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `Mov(u)`: the orthogonal complement, for the form `( , )` of the geometric representation, of `Fix(u)`. -/
noncomputable def Mov (Q : CoxFactor) (u : Q.G) : Submodule ℝ (Q.B →₀ ℝ) :=
  (F16.CoxeterMatrix.geometricForm Q.M).orthogonal (LinearMap.ker (grp Q u - LinearMap.id))

/-- **Lemma 4.1 (d).** For every finite irreducible Coxeter factor `Q` and every `w`, with `Z(w)` the set of roots
orthogonal to `Fix(w)` and to `Fix(-w)` (`RP`): `Z(w) = Φ ∩ Mov(w²)`; the reflections in `Pc(w²)` are the `s_α`, `α ∈ Z(w)`. -/
def UNIT_P4L41D : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    RP Q {x | grp Q w x = x ∨ grp Q w x = -x} = roots Q.cs ∩ (Mov Q (w * w) : Set (Q.B →₀ ℝ)) ∧
    (∀ g ∈ roots Q.cs, F16.rootRefl Q.cs g ∈ P4L31P.Pc Q (w * w) ↔
      g ∈ RP Q {x | grp Q w x = x ∨ grp Q w x = -x}) ∧
    (∀ t : Q.G, (t ∈ P4L31P.Pc Q (w * w) ∧ Q.cs.IsReflection t) ↔
      ∃ g ∈ RP Q {x | grp Q w x = x ∨ grp Q w x = -x}, t = F16.rootRefl Q.cs g)

end P4L41D

section

open F16 F18 HXRF DIMC

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace HXP4L41DAux

theorem mem_mov_iff (Q : CoxFactor) (u : Q.G) (g : Q.B →₀ ℝ) :
    g ∈ P4L41D.Mov Q u ↔ ∀ x : Q.B →₀ ℝ, grp Q u x = x → bf Q g x = 0 := by
  unfold P4L41D.Mov
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact ⟨fun h x hx => (F16.Glue.geometricForm_comm (M := Q.M) g x).trans (h x hx),
    fun h x hx => (F16.Glue.geometricForm_comm (M := Q.M) x g).trans (h x hx)⟩

theorem rootRefl_spec (Q : CoxFactor) {g : Q.B →₀ ℝ} (hg : g ∈ roots Q.cs) :
    F16.IsRootReflection Q.cs g (F16.rootRefl Q.cs g) := by
  obtain ⟨u, i, hi⟩ := hg
  have hex : ∃ t : Q.G, F16.IsRootReflection Q.cs g t :=
    ⟨u * Q.cs.simple i * u⁻¹, u, i, hi, rfl⟩
  exact Classical.epsilon_spec hex

end HXP4L41DAux

theorem P4L41D.unitProof_P4L41D : P4L41D.UNIT_P4L41D := by
  intro Q w
  refine ⟨?_, ?_, ?_⟩
  · rw [P4L31D.unitProof_P4L31D Q w]
    ext g
    change
      (g ∈ roots Q.cs ∧ ∀ x : Q.B →₀ ℝ, grp Q (w * w) x = x → bf Q g x = 0) ↔
        (g ∈ roots Q.cs ∧ g ∈ P4L41D.Mov Q (w * w))
    rw [HXP4L41DAux.mem_mov_iff]
  · intro g hg
    exact P4L31P.unitProof_P4L31P Q w g _ hg (HXP4L41DAux.rootRefl_spec Q hg)
  · intro t
    constructor
    · rintro ⟨htPc, htReflection⟩
      have hbij := F16.Glue.rootReflection_bijective Q.cs
      obtain ⟨g, ⟨hgPos, hgt⟩, _⟩ := hbij.2 t htReflection
      have hg : g ∈ roots Q.cs := hgPos.1
      obtain ⟨s, _, hs⟩ := hbij.1 g hgPos
      have htEq : t = F16.rootRefl Q.cs g :=
        (hs t hgt).trans (hs _ (HXP4L41DAux.rootRefl_spec Q hg)).symm
      exact ⟨g, (P4L31P.unitProof_P4L31P Q w g t hg hgt).mp htPc, htEq⟩
    · rintro ⟨g, hg, rfl⟩
      have hgRoot : g ∈ roots Q.cs := hg.1
      have hgt := HXP4L41DAux.rootRefl_spec Q hgRoot
      refine ⟨(P4L31P.unitProof_P4L31P Q w g _ hgRoot hgt).mpr hg, ?_⟩
      obtain ⟨u, i, _, hi⟩ := hgt
      exact ⟨u, i, hi⟩

end
