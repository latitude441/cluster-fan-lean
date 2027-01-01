/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs
public import Library.StepsRd.Tw25main.Unitfoldxv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_orbAux

private noncomputable abbrev pairSum {B : Type} (δ : Equiv.Perm B) (a : B →₀ ℝ) :=
  a + F20.thetaV δ a

private theorem neg_fibre (Q : CoxFactor) (δ : Equiv.Perm Q.B) (i : Q.B)
    (b : Q.B →₀ ℝ) (hb : b ∈ aPos Q.cs) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • pairSum δ (-F20.simpleRoot i) = s • pairSum δ b) :
    b = -F20.simpleRoot i ∨ b = F20.thetaV δ (-F20.simpleRoot i) := by
  classical
  rw [pairSum, map_neg, F20.Glue.thetaV_simpleRoot] at h
  rcases (F20.Glue.mem_aPos Q.cs b).mp hb with hpos | ⟨j, rfl⟩
  · have hb0 := hpos.2 i
    have hd0 : 0 ≤ F20.thetaV δ b i := by
      obtain ⟨j, hj⟩ := δ.surjective i
      rw [← hj, F20.Glue.thetaV_apply]
      exact hpos.2 j
    have hδ0 := F20.TauApi.TauInt.simpleRoot_nonneg (δ i) i
    have he := DFunLike.congr_fun h i
    simp only [pairSum, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Finsupp.neg_apply,
      F20.Glue.simpleRoot_apply_self] at he
    nlinarith [mul_nonneg hs.le (add_nonneg hb0 hd0), mul_nonneg hr.le hδ0]
  · rw [map_neg, F20.Glue.thetaV_simpleRoot]
    by_cases hji : j = i
    · exact Or.inl (by rw [hji])
    by_cases hjd : j = δ i
    · exact Or.inr (by rw [hjd])
    have he := DFunLike.congr_fun h j
    have hd0 := F20.TauApi.TauInt.simpleRoot_nonneg (δ j) j
    simp only [pairSum, map_neg, F20.Glue.thetaV_simpleRoot, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.add_apply, Finsupp.neg_apply, F20.Glue.simpleRoot_apply_self,
      F20.TauApi.TauInt.simpleRoot_apply_of_ne hji, F20.TauApi.TauInt.simpleRoot_apply_of_ne hjd] at he
    exfalso
    nlinarith [mul_nonneg hs.le hd0]

private theorem walk_fibre (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ)
    (hδ2 : δ * δ = 1) (i : Q.B) (k : ℕ) (b : Q.B →₀ ℝ) (hb : b ∈ aPos Q.cs)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let χ := F20.Glue.ofF16 Q.chi
    r • pairSum δ (F20.qWalk χ i k) = s • pairSum δ b →
    b = F20.qWalk χ i k ∨ b = F20.thetaV δ (F20.qWalk χ i k) := by
  let χ := F20.Glue.ofF16 Q.chi
  change r • pairSum δ (F20.qWalk χ i k) = s • pairSum δ b → _
  induction k generalizing b with
  | zero =>
    intro h
    exact neg_fibre Q δ i b hb hr hs h
  | succ k ih =>
    intro h
    let e := if k % 2 = 0 then χ.colour i else !χ.colour i
    let a := F20.qWalk χ i (k + 1)
    change b = a ∨ b = F20.thetaV δ a
    have ha := F20.TauApi.TauInt.qWalk_mem_aPos Q.cs χ i (k + 1)
    change a ∈ F20.aPos Q.cs at ha
    change r • pairSum δ a = s • pairSum δ b at h
    rcases (F20.Glue.mem_aPos Q.cs a).mp ha with hap | ⟨j, hj⟩
    case inr =>
      rw [hj] at h ⊢
      exact neg_fibre Q δ j b hb hr hs h
    rcases (F20.Glue.mem_aPos Q.cs b).mp hb with hbp | ⟨j, hj⟩
    case inr =>
      rw [hj] at h ⊢
      rcases neg_fibre Q δ j a ha hs hr h.symm with h₁ | h₂
      · exact Or.inl h₁.symm
      · right
        rw [h₂, map_neg, F20.Glue.thetaV_simpleRoot, map_neg, F20.Glue.thetaV_simpleRoot]
        have hi : δ (δ j) = j := congrArg (fun p : Equiv.Perm Q.B => p j) hδ2
        rw [hi]
    have hcomm := (F20.lemma0_comm Q.cs χ δ hδ.1 hδ.2).1 e
    have hstep := congrArg (F20.CoxeterSystem.geometricRepresentation Q.cs (χ.prod e)) h
    simp only [map_smul, pairSum, map_add, ← hcomm] at hstep
    rw [← F20.TauApi.tauC_of_nonneg Q.cs χ e a hap.2,
        ← F20.TauApi.tauC_of_nonneg Q.cs χ e b hbp.2] at hstep
    have hback : F20.tauC χ e a = F20.qWalk χ i k :=
      F20.TauApi.qWalk_back Q.cs χ (F32.Glue.hsc20 Q.cs) i k
    rw [hback] at hstep
    have hbτ := F20.TauApi.TauInt.tauC_mem_aPos Q.cs χ e hb
    have hcommτ := (F20.lemma0_stable Q.cs χ δ hδ.1 hδ.2).2.2.2 (F20.qWalk χ i k) |>.2.2 e
    have hinv := F20.TauApi.TauInt.tauC_tauC Q.cs χ e hb
    rcases ih _ hbτ hstep with he | he
    · exact Or.inl (hinv.symm.trans (congrArg (F20.tauC χ e) he))
    · right
      rw [← hinv, he, ← hcommτ]
      rfl

end fold_orbAux

/-- two almost positive
roots of `Q` whose `π`-images lie on the ray of one root of `Q'` are in one `δ`-orbit. -/
theorem fold_orb (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (a b : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs)
    (a' : Q'.B →₀ ℝ) (ha' : OnRay δ Lm a' a) (hb' : OnRay δ Lm a' b) :
    b = a ∨ b = dV δ a := by
  obtain ⟨r, hr, hra⟩ := ha'
  obtain ⟨s, hs, hsb⟩ := hb'
  let χ := F20.Glue.ofF16 Q.chi
  obtain ⟨i, j, _, _, hj⟩ := (F20.path_E Q.cs Q.irr χ (F32.Glue.hred20 Q.cs Q.irr χ)
    (F32.Glue.hsc20 Q.cs)).1 a ha
  have h := hra.symm.trans hsb
  simp only [piD, smul_smul] at h
  unfold dV
  rw [← HXT488Aux.thetaV_eq_mapDomain]
  rw [← hj]
  apply fold_orbAux.walk_fibre Q δ hδ hδ2 i (j - 1) b hb (r := r * (1 / 2)) (s := s * (1 / 2))
    (by positivity) (by positivity)
  change _ • (F20.qWalk χ i (j - 1) + F20.thetaV δ (F20.qWalk χ i (j - 1))) = _
  simpa only [hj, HXT488Aux.thetaV_eq_mapDomain, fold_orbAux.pairSum, dV] using h

end HXTW25
