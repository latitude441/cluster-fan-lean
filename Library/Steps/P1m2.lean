/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.O4r
public import Library.Steps.Hxfussb
public import Library.Steps.O1b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1MIN2

open F1 F16 F18 HXRF DIMC FUSS P1OF

theorem l44_proved : P1F4R.L44 := by
  intro B W _ _ M _ _ cs hirr χ m hm C hC k hk
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  have hCg : C ∈ gammaM Q.chi m := by
    have h := hC.1
    rw [P1F1.gammaP_eq_gammaM_swap] at h
    exact h
  obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 hCg
  have hca : ∀ a ∈ C, HXFUSS.Cod Q m a (HXFUSS.code Q m a) := fun a ha => (HXFUSS.mem_labels Q m hm).1 (hlab a ha)
  have hcinj : Set.InjOn (HXFUSS.code Q m) ↑C := by
    intro a ha b hb he
    exact HXFUSS.cod_inj Q m (hca a ha) (by rw [he]; exact hca b hb)
  have hcard : (C.image (HXFUSS.code Q m)).card = Fintype.card Q.B := by
    rw [Finset.card_image_of_injOn hcinj]
    exact hC.2
  -- step (2): the library's `lam` of the swapped colouring is `-λ` against every vector
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
    rw [HXFUSS.bf_expand Q r (HXRF.lam Q v), HXFUSS.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      apply LD1Aux.lam_pair
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [HXFUSS.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  have hperp : ∀ a ∈ C, ∀ r : B →₀ ℝ,
      (bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = 0 ↔ F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0) := by
    intro a ha r
    have hx1 : (HXFUSS.code Q m a).1 = a.1 ∨ (HXFUSS.code Q m a).1 = -a.1 := by
      have hc := hca a ha
      rw [HXFUSS.cod_code Q m hc]
      rcases hc with ⟨_, _, _, hx⟩ | ⟨i, _, ha', hx⟩ | ⟨j, _, ha', hx⟩
      · left; rw [hx]
      · right; rw [hx, ha']; simp
      · right; rw [hx, ha']; simp
    rw [HXFUSS.vec_perp Q m r]
    have hL : bf Q r (HXFUSS.L Q true (HXFUSS.code Q m a).1) = 0 ↔ bf Q r (HXFUSS.L Q true a.1) = 0 := by
      rcases hx1 with h | h
      · rw [h]
      · rw [h, HXFUSS.L_neg Q true, HXFUSS.bf_neg Q, neg_eq_zero]
    rw [hL, HXFUSS.perp_L Q true r a.1, hlam r a.1, neg_eq_zero]
    rfl
  -- step (3): existence of a positive root orthogonal to `λ(a)`, `a ∈ C`, `a ≠ k`
  obtain ⟨g, hgpos, hgo, _⟩ := HXFUSS.wall Q m hface (Finset.mem_image_of_mem (HXFUSS.code Q m) hk)
  have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
      ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 := by
    refine ⟨g, hgpos, fun a ha hak => (hperp a ha g).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hcinj ha hk h))⟩
  have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
    Classical.epsilon_spec hex
  refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
  -- step (4): orthogonal to all of `λ(C)` would make it `0`
  have hz : wallR cs (lamL χ) C k = 0 := by
    refine HXFUSS.perp_full Q m hface hcard fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    refine (hperp a ha _).2 ?_
    by_cases hak : a = k
    · rw [hak]; exact h0
    · exact hspec.2 a ha hak
  exact F16.Glue.root_ne_zero cs hspec.1.1 hz

end P1MIN2
