/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4l31d
public import Library.Steps.W2
public import Library.Base009.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L31P

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The parabolic closure of `x`: the intersection of the conjugates of standard parabolic subgroups containing `x`. -/
def Pc (Q : CoxFactor) (x : Q.G) : Subgroup Q.G :=
  ⨅ (g : Q.G) (J : Set Q.B) (_ : x ∈ (F16.parabolic Q.cs J).map (MulAut.conj g).toMonoidHom),
    (F16.parabolic Q.cs J).map (MulAut.conj g).toMonoidHom

/-- **Lemma 3.1 (d) of the earlier paper on fixed complexes and reflection traces, second clause:** the reflections in `Pc(w^2)` are the `s_α`, `α ∈ Z(w)`. -/
def UNIT_P4L31P : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (γ : Q.B →₀ ℝ) (t : Q.G), γ ∈ roots Q.cs → F16.IsRootReflection Q.cs γ t →
    (t ∈ Pc Q (w * w) ↔ γ ∈ RP Q {x | grp Q w x = x ∨ grp Q w x = -x})

end P4L31P

namespace HXP4L31PAux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem grp_mul' (Q : CoxFactor) (a b : Q.G) (x : Q.B →₀ ℝ) : grp Q (a * b) x = grp Q a (grp Q b x) := by
  show (F16.CoxeterSystem.geometricRepresentation Q.cs (a * b)) x = _
  rw [map_mul]
  rfl

theorem grp_inv_cancel' (Q : CoxFactor) (g : Q.G) (x : Q.B →₀ ℝ) : grp Q g⁻¹ (grp Q g x) = x := by
  rw [← grp_mul', inv_mul_cancel]
  show (F16.CoxeterSystem.geometricRepresentation Q.cs 1) x = x
  rw [map_one]
  rfl

theorem fix_conj (Q : CoxFactor) (h x : Q.G) (z : Q.B →₀ ℝ) :
    grp Q (h⁻¹ * x * h) z = z ↔ grp Q x (grp Q h z) = grp Q h z := by
  constructor
  · intro e
    have e2 := congrArg (grp Q h) e
    rw [grp_mul', grp_mul'] at e2
    have e3 : grp Q h (grp Q h⁻¹ (grp Q x (grp Q h z))) = grp Q x (grp Q h z) := by
      rw [← grp_mul', mul_inv_cancel]
      show (F16.CoxeterSystem.geometricRepresentation Q.cs 1) _ = _
      rw [map_one]
      rfl
    rw [e3] at e2
    exact e2
  · intro e
    rw [grp_mul', grp_mul', e, grp_inv_cancel']

theorem mem_conj (Q : CoxFactor) (P : Subgroup Q.G) (c x : Q.G) :
    x ∈ P.map (MulAut.conj c).toMonoidHom ↔ c⁻¹ * x * c ∈ P := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hh
  · intro hx
    exact ⟨c⁻¹ * x * c, hx, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem stab_dom (Q : CoxFactor) (z : Q.B →₀ ℝ)
    (hz : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) z) (g : Q.G) :
    grp Q g z = z ↔ g ∈ F16.parabolic Q.cs {i | F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) z = 0} := by
  have hg : g ∈ F16.parabolic Q.cs Set.univ := by
    rw [Glue.parabolic_univ Q.cs]
    exact Subgroup.mem_top g
  have := U01Aux.parabolic_fix_eq_of_chamber Q Set.univ z (fun i _ => hz i) hg
  simpa using this

theorem refl_fix (Q : CoxFactor) {γ : Q.B →₀ ℝ} {t : Q.G} (hγ : γ ∈ roots Q.cs)
    (ht : F16.IsRootReflection Q.cs γ t) (y : Q.B →₀ ℝ) : grp Q t y = y ↔ bf Q γ y = 0 := by
  have h := (W2.unitProof_W2 Q.B Q.G Q.M Q.cs).1 γ t hγ ht y
  have hne : γ ≠ 0 := by
    intro h0
    obtain ⟨u, i, hu⟩ : ∃ (u : Q.G) (i : Q.B),
        F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.simpleRoot i) = γ := hγ
    have e := grp_inv_cancel' Q u (F16.simpleRoot i)
    change grp Q u⁻¹ (F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.simpleRoot i)) = _ at e
    rw [hu, h0, map_zero] at e
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) (e.symm.trans rfl)
  change F16.CoxeterSystem.geometricRepresentation Q.cs t y = y ↔ _
  rw [h]
  unfold W2.formP bf
  constructor
  · intro h1
    have h2 : (2 * F16.CoxeterMatrix.geometricForm Q.M γ y) • γ = 0 := sub_eq_self.mp h1
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hne
  · intro h1
    rw [h1]
    simp

end HXP4L31PAux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP HXP4L31PAux in
theorem P4L31P.unitProof_P4L31P : P4L31P.UNIT_P4L31P := by
  classical
  intro Q w γ t hγ ht
  rw [P4L31D.unitProof_P4L31D Q w]
  simp only [Set.mem_setOf_eq]
  unfold P4L31P.Pc
  simp only [Subgroup.mem_iInf]
  constructor
  · intro hP
    refine ⟨hγ, fun y hy => ?_⟩
    obtain ⟨g, hg⟩ := F9.Glue.exists_mem_closedChamber Q.cs y
    have hz : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (grp Q g y) := fun i => hg i
    have key : ∀ x : Q.G, x ∈ (F16.parabolic Q.cs
        {i | F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (grp Q g y) = 0}).map
          (MulAut.conj g⁻¹).toMonoidHom ↔ grp Q x y = y := by
      intro x
      rw [mem_conj, ← stab_dom Q _ hz, fix_conj, grp_inv_cancel']
    have h1 := hP g⁻¹ _ ((key (w * w)).2 hy)
    exact (refl_fix Q hγ ht y).1 ((key t).1 h1)
  · rintro ⟨-, hY⟩ c J hc
    let z : Q.B →₀ ℝ := ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), omegaV Q i
    have e : ∀ k i, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k) (omegaV Q i) =
        if k = i then 1 else 0 := by
      intro k i
      have := U09b2Aux.omega_pair Q i (F16.simpleRoot k)
      unfold bf at this
      rw [this]
      simp [F16.simpleRoot, Finsupp.single_apply]
    have hzi : ∀ k, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k) z = if k ∈ J then 0 else 1 := by
      intro k
      simp only [z, map_sum, e]
      rw [Finset.sum_ite_eq]
      by_cases hk : k ∈ J <;> simp [hk]
    have hz : ∀ k, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k) z := by
      intro k
      rw [hzi]
      split_ifs <;> norm_num
    have hJ : {i | F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) z = 0} = J := by
      ext k
      simp only [Set.mem_setOf_eq, hzi]
      by_cases hk : k ∈ J <;> simp [hk]
    have key : ∀ x : Q.G, x ∈ (F16.parabolic Q.cs J).map (MulAut.conj c).toMonoidHom ↔
        grp Q x (grp Q c z) = grp Q c z := by
      intro x
      rw [mem_conj, ← hJ, ← stab_dom Q _ hz, fix_conj]
    rw [key] at hc ⊢
    exact (refl_fix Q hγ ht _).2 (hY _ hc)
