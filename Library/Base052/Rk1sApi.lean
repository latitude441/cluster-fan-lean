/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared
public import Library.Base052.Rk1Api
public import Library.Base052.InvApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace Rk1sApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

end Internal

section Exports

/-- semilinearity.  (SQ): n' beta = +- beta, so (n'|_{V_Q})^2 = 1 and q2 = 1: L^2 = I.  ... So L in
{1, s, S, SR, Ss, SRs} = {F u : count 1): for a
rank-one factor `j` (generator `s_i`) of `Stab_W(σ)` and an `n`-semilinear simplicial automorphism `L` of `CPF(Q)` with
`L² = q2` and (SQ): `L = F ∘ u` on the vertices with `F ∈ {id, S, SR}`, `u ∈ {1, s}`.  No named hypothesis. -/
theorem rk1_setting {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : Fintype.card (pres.Q j).B = 1) (i : (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (q2 : (pres.Q j).G) (hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs q2 v)
    (hSQ : ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q2)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    ∃ (F : Option F16.Refl) (u : (pres.Q j).G), (u = 1 ∨ u = (pres.Q j).cs.simple i) ∧
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L v = pieceT (pres.Q j) F u 1 v := by
  classical
  have hu : ∀ q : (pres.Q j).G, q = 1 ∨ q = (pres.Q j).cs.simple i :=
    F16.RkModel.elems_of_uniq (pres.Q j).cs i (F16.RkModel.uniq_of_card hrank i)
  have huni : ∀ i' : (pres.Q j).B, i' = i := F16.RkModel.uniq_of_card hrank i
  have hs1 : (pres.Q j).cs.simple i ≠ 1 := F16.RkModel.simple_ne_one' _ i
  obtain ⟨q', hq'⟩ := hn ((pres.Q j).cs.simple i)
  have hq's : q' = (pres.Q j).cs.simple i := by
    rcases hu q' with h | h
    · exfalso
      apply hs1
      rw [h, map_one] at hq'
      have h2 : pres.iota j ((pres.Q j).cs.simple i) = 1 :=
        calc pres.iota j ((pres.Q j).cs.simple i)
            = n⁻¹ * (n * pres.iota j ((pres.Q j).cs.simple i) * n⁻¹) * n := by group
          _ = n⁻¹ * 1 * n := by rw [hq']
          _ = 1 := by group
      exact hP.2.2.2.2.2.1 j (by rw [h2, map_one])
    · exact h
  subst hq's
  have hfix : n * pres.iota j ((pres.Q j).cs.simple i) * n⁻¹ = pres.iota j ((pres.Q j).cs.simple i) := hq'
  have hcomm := hsemi _ _ hfix.symm
  -- σ (n n) β = β
  obtain ⟨ε, hε, hεβ⟩ := InvApi.sign_step cs χ σ pres hP j n 1 (fun _ _ => rfl)
    (fun i' => by rw [huni i']; exact hfix)
  have hβ := hεβ i
  have hnn : F16.CoxeterSystem.geometricRepresentation cs (n * n)
      (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    have hβ' : F16.CoxeterSystem.geometricRepresentation cs n
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        ε • F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) := hβ
    rw [hβ', map_smul, hβ']
    rcases hε with rfl | rfl <;> simp
  -- σ (ι s) β = -β
  have hneg : F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i))
      (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
      -F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) := by
    have e1 : pres.iota j ((pres.Q j).cs.simple i) * pres.y = pres.y * cs.simple (pres.e j i) := by
      rw [hP.1 j i]; group
    calc F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i))
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))
        = F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i) * pres.y)
          (F16.simpleRoot (pres.e j i)) := (F16.Glue.geometricRepresentation_mul_apply _ _ _ _).symm
      _ = F16.CoxeterSystem.geometricRepresentation cs (pres.y * cs.simple (pres.e j i))
          (F16.simpleRoot (pres.e j i)) := by rw [e1]
      _ = F16.CoxeterSystem.geometricRepresentation cs pres.y
          (F16.CoxeterSystem.geometricRepresentation cs (cs.simple (pres.e j i))
            (F16.simpleRoot (pres.e j i))) := F16.Glue.geometricRepresentation_mul_apply _ _ _ _
      _ = F16.CoxeterSystem.geometricRepresentation cs pres.y (-F16.simpleRoot (pres.e j i)) := by
          rw [F16.Glue.geometricRepresentation_simple_simpleRoot]
      _ = _ := map_neg _ _
  have hne : F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) ≠ 0 := by
    intro h0
    apply F16.Glue.simpleRoot_ne_zero (pres.e j i)
    have : F16.CoxeterSystem.geometricRepresentation cs pres.y⁻¹
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.simpleRoot (pres.e j i) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
        F16.Glue.geometricRepresentation_one_apply]
    rw [← this, h0, map_zero]
  have hq2one : q2 = 1 := by
    rcases hu q2 with h | h
    · exact h
    · exfalso
      have h1 := hSQ i
      rw [h, hneg, hnn] at h1
      apply hne
      have h2 : (2 : ℝ) • F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hinv : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = v := fun v hv => by
    rw [hq2 v hv, hq2one, Shared.act_one]
  exact (Rk1Api.rk1_aut (pres.Q j) hrank i L).1 ⟨hL, hcomm, hinv⟩

end Exports

end Rk1sApi

end F52
