/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs
public import Library.Base049.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_stabAux

theorem fixes_span (Q : CoxFactor) (g : Q.G) (S : Set (Q.B →₀ ℝ))
    (h : ∀ x ∈ S, sig Q g x = x) :
    ∀ x ∈ Submodule.span ℝ S, sig Q g x = x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | smul r y _ hy => rw [map_smul, hy]

theorem reflection_fixes (Q : CoxFactor) (u : Q.G) (i : Q.B) (x : Q.B →₀ ℝ) :
    sig Q (u * Q.cs.simple i * u⁻¹) x = x ↔
      F16.CoxeterMatrix.geometricForm Q.M (sig Q u (simpleRoot i)) x = 0 := by
  let β := sig Q u (simpleRoot i)
  have hβ : β ∈ F16.roots Q.cs := ⟨u, i, rfl⟩
  have hn : β ≠ 0 := F16.Glue.root_ne_zero Q.cs hβ
  change F16.CoxeterSystem.geometricRepresentation Q.cs (u * Q.cs.simple i * u⁻¹) x = x ↔
    F16.CoxeterMatrix.geometricForm Q.M β x = 0
  rw [F16.Glue.geometricRepresentation_conj_apply]
  change x - (2 * F16.CoxeterMatrix.geometricForm Q.M β x) • β = x ↔ _
  rw [sub_eq_self, smul_eq_zero, mul_eq_zero]
  simp [hn]

end fold_stabAux

/-- for a `δ`-invariant face `T` of `Γ`,
`g` fixes every `π(x_a)`, `a ∈ T`, iff it fixes every `x_a`, `a ∈ T`. -/
theorem fold_stab (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (hTδ : T.image (dV δ) = T) (g : Q.G) :
    (∀ a ∈ T, sig Q g (piD δ (xv Q.chi a)) = piD δ (xv Q.chi a)) ↔ ∀ a ∈ T, sig Q g (xv Q.chi a) = xv Q.chi a := by
  have hx (a : Q.B →₀ ℝ) : dV δ (xv Q.chi a) = xv Q.chi (dV δ a) :=
    (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).1 a
  constructor
  · intro hg
    let S : Set (Q.B →₀ ℝ) := (fun a => piD δ (xv Q.chi a)) '' (T : Set (Q.B →₀ ℝ))
    let U := Submodule.span ℝ S
    have hgU : ∀ x ∈ U, sig Q g x = x :=
      fold_stabAux.fixes_span Q g S (by rintro _ ⟨a, ha, rfl⟩; exact hg a ha)
    have hgen := (F49.stab_subspace Q.cs U g).1 hgU
    have hroot (a : Q.B →₀ ℝ) (ha : a ∈ T) : a ∈ aPos Q.cs := by
      simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hT
      exact hT.1 ha
    have hfix : ∀ t ∈ {t : Q.G | Q.cs.IsReflection t ∧ ∀ x ∈ U, sig Q t x = x},
        ∀ x ∈ (xv Q.chi '' (T : Set (Q.B →₀ ℝ))), sig Q t x = x := by
      rintro t ⟨ht, htu⟩ _ ⟨a, ha, rfl⟩
      obtain ⟨u, i, rfl⟩ := ht
      have hπ := (fold_stabAux.reflection_fixes Q u i (piD δ (xv Q.chi a))).1
        (htu _ (Submodule.subset_span (s := S) ⟨a, ha, rfl⟩))
      change F16.CoxeterMatrix.geometricForm Q.M (sig Q u (simpleRoot i))
        ((1 / 2 : ℝ) • (xv Q.chi a + dV δ (xv Q.chi a))) = 0 at hπ
      rw [hx, map_smul, smul_eq_mul] at hπ
      have hsum := (mul_eq_zero.mp hπ).resolve_left (by norm_num)
      have hβ : sig Q u (simpleRoot i) ∈ F16.roots Q.cs := ⟨u, i, rfl⟩
      exact (fold_stabAux.reflection_fixes Q u i _).2
        (HXT488.twSC Q δ hδ hδ2 hδ1 a (hroot a ha) _ hβ hsum).1
    intro a ha
    exact F49.OptStab.closure_fix Q.cs _ _ hfix g hgen _ ⟨a, ha, rfl⟩
  · intro hg a ha
    have hd : dV δ a ∈ T := by
      rw [← hTδ]
      exact Finset.mem_image_of_mem _ ha
    rw [piD, hx, map_smul, map_add, hg a ha, hg _ hd]

end HXTW25
