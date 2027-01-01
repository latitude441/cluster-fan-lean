/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base050.BetaRefl
public import Library.Base050.Common
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace Schur

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-! ## Internal lemmas: the abstract Schur step -/

/-- A function that is constant along the edges of a graph is constant on a connected graph
(induction on the reflexive-transitive closure of the adjacency relation). -/
theorem eq_of_connected {ι α : Type} {G : SimpleGraph ι} (hG : G.Connected) {l : ι → α}
    (h : ∀ i i', G.Adj i i' → l i = l i') (i i' : ι) : l i = l i' := by
  have hreach : G.Reachable i i' := hG.preconnected i i'
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  induction hreach with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (h _ _ hadj)

/-- `cos (π / m) ≠ 0` for a natural number `m` with `m ≠ 1` and `m ≠ 2`: `m = 0` is the infinite bond
(`π / 0 = 0` in Lean, `cos 0 = 1`), `m ≥ 3` gives `0 < π / m < π / 2`. -/
theorem cos_pi_div_ne_zero (m : ℕ) (hm1 : m ≠ 1) (hm2 : m ≠ 2) : Real.cos (Real.pi / (m : ℝ)) ≠ 0 := by
  rcases Nat.lt_or_ge m 3 with hlt | hge
  · have hm0 : m = 0 := by omega
    subst hm0
    simp
  · have hm : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
    have hpos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos (by linarith)
    have hlt2 : Real.pi / (m : ℝ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt2⟩).ne'

/--  Then `z` is `+1` on all `β i` or `-1` on all `β i`. -/
theorem schur_core {B ι : Type} (Bf : LinearMap.BilinForm ℝ (B →₀ ℝ)) (G : SimpleGraph ι) (hG : G.Connected)
    (β : ι → (B →₀ ℝ)) (r : ι → Module.End ℝ (B →₀ ℝ)) (z : Module.End ℝ (B →₀ ℝ))
    (hr : ∀ i v, r i v = v - (2 * Bf (β i) v) • β i)
    (hself : ∀ i, Bf (β i) (β i) = 1)
    (hadj : ∀ i i', G.Adj i i' → Bf (β i) (β i') ≠ 0)
    (hz : ∀ i, z * r i = r i * z)
    (horth : ∀ i, Bf (z (β i)) (z (β i)) = Bf (β i) (β i)) :
    (∀ i, z (β i) = β i) ∨ ∀ i, z (β i) = -β i := by
  have hβne : ∀ i, β i ≠ 0 := by
    intro i h
    have h0 := hself i
    rw [h] at h0
    simp at h0
  -- (b) z keeps the (-1)-eigenline of every reflection: z (β i) = l i • β i
  have hline : ∀ i, ∃ l : ℝ, z (β i) = l • β i := by
    intro i
    refine ⟨Bf (β i) (z (β i)), ?_⟩
    have hr1 : r i (β i) = -β i := by
      rw [hr, hself]
      module
    have hc : z (r i (β i)) = r i (z (β i)) := by
      have h := LinearMap.congr_fun (hz i) (β i)
      simpa only [Module.End.mul_apply] using h
    rw [hr1, map_neg, hr] at hc
    linear_combination (norm := module) (-1 / 2 : ℝ) • hc
  choose l hl using hline
  -- (c) isometry: l i * l i = 1
  have hsq : ∀ i, l i * l i = 1 := by
    intro i
    have h := horth i
    rw [hl i, hself] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hself] at h
    linarith
  -- (d) adjacent nodes carry the same sign
  have hadj_eq : ∀ i i', G.Adj i i' → l i = l i' := by
    intro i i' hii
    have hb := hadj i i' hii
    have hc : z (r i (β i')) = r i (z (β i')) := by
      have h := LinearMap.congr_fun (hz i) (β i')
      simpa only [Module.End.mul_apply] using h
    have hLHS : z (r i (β i')) =
        l i' • β i' - (2 * Bf (β i) (β i') * l i) • β i := by
      rw [hr i (β i'), map_sub, map_smul, hl i', hl i]
      module
    have hRHS : r i (z (β i')) =
        l i' • β i' - (2 * (l i' * Bf (β i) (β i'))) • β i := by
      rw [hl i', hr i (l i' • β i'), map_smul, smul_eq_mul]
    have h3 : (2 * Bf (β i) (β i') * l i) • β i = (2 * (l i' * Bf (β i) (β i'))) • β i :=
      sub_right_injective (hLHS.symm.trans (hc.trans hRHS))
    have h4 : 2 * Bf (β i) (β i') * l i = 2 * (l i' * Bf (β i) (β i')) :=
      smul_left_injective ℝ (hβne i) h3
    have h5 : (2 * Bf (β i) (β i')) * l i = (2 * Bf (β i) (β i')) * l i' := by
      rw [h4]
      ring
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hb) h5
  -- (e) ONE sign on a connected graph
  obtain ⟨i0⟩ := hG.nonempty
  rcases mul_self_eq_one_iff.mp (hsq i0) with h1 | h1
  · left
    intro i
    rw [hl i, eq_of_connected hG hadj_eq i i0, h1, one_smul]
  · right
    intro i
    rw [hl i, eq_of_connected hG hadj_eq i i0, h1, neg_one_smul]

section Exports

/-- a
linear map `z` of `V` commuting with the simple reflections `ι_j(s_i) = y s_{e j i} y⁻¹` of the irreducible factor
`P_j` and isometric on the spanning roots `β_i = σ(y) α_{e j i}` of `V_j` is `+1` or `-1` on `V_j` (on every `β_i`,
with ONE sign). -/
theorem schur_step {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (z : Module.End ℝ (B →₀ ℝ))
    (hz : ∀ i, z * F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i)) =
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i)) * z)
    (horth : ∀ i, F16.CoxeterMatrix.geometricForm M
        (z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
        (z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) =
      F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    (∀ i, z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) ∨
      ∀ i, z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        -F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) := by
  have hadj : ∀ i i', (coxeterGraph (pres.Q j).M).Adj i i' →
      F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) ≠ 0 := by
    intro i i' hadj
    rw [coxeterGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, hm⟩ := hadj
    have hm2 : (pres.Q j).M i i' ≠ 2 := by
      rcases hm with h | h
      · exact h
      · rw [(pres.Q j).M.symmetric i i']
        exact h
    have hm1 : (pres.Q j).M i i' ≠ 1 := (pres.Q j).M.off_diagonal i i' hne
    rw [F50.BetaRefl.form_beta cs χ σ pres hP j i i']
    exact neg_ne_zero.mpr (cos_pi_div_ne_zero _ hm1 hm2)
  exact schur_core (F16.CoxeterMatrix.geometricForm M) (coxeterGraph (pres.Q j).M) (pres.Q j).irr.2
    (fun i => F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))
    (fun i => F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i)))
    z (fun i v => F50.BetaRefl.rep_iota_simple cs χ σ pres hP j i v)
    (fun i => F16.Glue.geometricForm_root_self cs pres.y (pres.e j i)) hadj hz horth

end Exports

end Schur

end F50
