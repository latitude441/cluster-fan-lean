/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanthm3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # The irreducible diagrams of rank at least 3 with at most ten reflections

`shape20` is the proof of `FANTHM3.shape` of the library. There the bound `n h ≤ 20` comes from the heights; here it is the hypothesis, and nothing else of the heights is used. -/

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANRAD (Gm Arm Full Big Dg)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Shape
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {v : B → ℝ}

include cs hω hM in
theorem shape20 (hs : Fintype.card B * χ.order ≤ 20) (hc : 3 ≤ Fintype.card B) (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) :
    (∃ e, Full M e 2 ∧ IsA3 M (e 1) (e 2) (e 3) ∧ χ.order = 4) ∨ (∃ e, Full M e 3 ∧ IsA4 M (e 1) (e 2) (e 3) (e 4) ∧ χ.order = 5) ∨
      (∃ e q, Arm M e 1 ∧ e 1 ≠ q ∧ Gm M (e 2) q ^ 2 = 2 ∧ (∀ l, l ≠ e 1 → l ≠ q → Gm M (e 2) l = 0) ∧ (∀ l, l ≠ e 2 → Gm M q l = 0) ∧ IsB3 M (e 1) (e 2) q ∧ χ.order = 6) := by
  classical
  have h2 := ord_two cs χ hω hM
  have h0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  by_cases hb : ∃ w, Big M w
  · right; right
    obtain ⟨w, hw⟩ := hb
    obtain ⟨u, hu⟩ := G.big_nbr hw
    obtain ⟨e, m, A, hm, rfl, rfl, len⟩ := FANDELTA3.end_arm h2 G hw hu
    have hq : ∃ q, q ≠ e m ∧ Gm M (e (m + 1)) q ^ 2 = 2 ∧ ∀ l, l ≠ e (m + 1) → Gm M q l = 0 := by
      by_contra hq
      have := FANDELTA3.count h2 G A hm hw hu len hq
      omega
    obtain ⟨q, q1, q2, q3⟩ := hq
    have others : ∀ l, l ≠ e m → l ≠ q → Gm M (e (m + 1)) l = 0 := fun l l1 l2 => by
      by_contra h3
      have h4 := G.one_le h3
      have h5 := FANRAD.D3 (M := M) (e (m + 1)) l1 l2 q1.symm
      have h6 := G.D_lt (e (m + 1))
      rw [hu, q2] at h5
      nlinarith
    have hord := FANDELTA3.order_B h2 G A hm cs q1.symm q2 others q3
    have hm1 : m = 1 := by
      have := Nat.mul_le_mul_right χ.order hc
      omega
    subst hm1
    refine ⟨e, q, A, q1.symm, q2, others, q3, ⟨fun x => ?_, q1.symm, by rw [G.symm]; exact hu, by rw [← q2, Real.sqrt_sq (G.nn _ _)], ?_⟩, by omega⟩
    · have := G.conn {x | x = e 1 ∨ x = e 2 ∨ x = q} ⟨e 1, Or.inl rfl⟩ (by
        rintro i (rfl | rfl | rfl) j hj
        · right; left
          have r := A 1 le_rfl le_rfl j
          by_contra hne
          rw [ite_eq_right hne, ite_eq_right (fun h => absurd h.1 (by norm_num))] at r
          exact hj (by rw [r]; norm_num)
        · by_contra hne
          simp only [Set.mem_ofPred_eq, not_or] at hne
          exact hj (others j hne.1 hne.2.2)
        · right; left; by_contra hne; exact hj (q3 j hne)) x
      exact this
    · have r := q3 (e 1) (fun h => by
        have h5 := FANRAD.adj_of_Gm (show Gm M (e (1 + 1)) (e 1) ≠ 0 by rw [hu]; exact one_ne_zero)
        exact h5.1 h.symm)
      rw [G.symm]; exact r
  · push Not at hb
    have hsimp : ∀ i, FANRAD.Simp M i := fun i => by
      by_contra hs
      obtain ⟨p, -, -, h⟩ := G.leaf (hb i) hs
      exact hb p h
    obtain ⟨i⟩ := hM.1
    obtain ⟨e, m, hm, A, -, -⟩ := G.arm (hb i) (hsimp i)
    obtain ⟨e, m', h3, A', -, h4⟩ := Arm.up G h2 rfl χ.order e m hm A (by omega)
    have P := h4.resolve_left (hb _)
    have o := P.order G h2 (by field_simp) (by omega)
    have cov := P.all G (by omega)
    have b1 := bit_le χ (e 1)
    rcases (by omega : m' = 1 ∨ m' = 2 ∨ 3 ≤ m') with rfl | rfl | h5
    · exfalso
      have : (Finset.univ : Finset B) ⊆ {e 1, e 2} := fun x _ => by
        obtain ⟨k, k1, k2, rfl⟩ := cov x
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := Finset.card_le_two (a := e 1) (b := e 2)
      omega
    · left
      have r1 := P.1 1 (by omega) (by omega)
      have r2 := P.1 2 (by omega) (by omega)
      have n13 : e 1 ≠ e 3 := fun h' => (FANDELTA3.arm_one cs P.1 (k := 2) (by omega) (by omega)).2 ⟨le_rfl, h'.symm⟩
      refine ⟨e, P, ⟨fun x => ?_, n13, (FANDELTA3.arm_one cs P.1 (k := 1) (by omega) (by omega)).1, (FANDELTA3.arm_one cs P.1 (k := 2) (by omega) (by omega)).1, ?_⟩, by omega⟩
      · obtain ⟨k, k1, k2, rfl⟩ := cov x
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> simp
      · have b2 := P.1.bits χ 2 (by omega) (by omega)
        have b3 := P.1.bits χ 3 (by omega) (by omega)
        by_contra h
        have := bit_adj χ (FANRAD.adj_of_Gm h).1 (FANRAD.adj_of_Gm h).2
        omega
    · obtain ⟨n13, n14, n24, c4⟩ := four_nodes cs χ P.1 h5
      have hm3 : m' = 3 := by
        have := Nat.mul_le_mul_right χ.order c4
        omega
      subst hm3
      right; left
      have same : ∀ {x y : B}, bit χ x = bit χ y → Gm M x y = 0 := fun {x y} hxy => by
        by_contra h
        have := bit_adj χ (FANRAD.adj_of_Gm h).1 (FANRAD.adj_of_Gm h).2
        have := bit_le χ x; have := bit_le χ y
        omega
      have b2 := P.1.bits χ 2 (by omega) (by omega)
      have b3 := P.1.bits χ 3 (by omega) (by omega)
      have b4 := P.1.bits χ 4 (by omega) (by omega)
      refine ⟨e, P, ⟨fun x => ?_, n13, n14, n24, (FANDELTA3.arm_one cs P.1 (k := 1) (by omega) (by omega)).1, (FANDELTA3.arm_one cs P.1 (k := 2) (by omega) (by omega)).1, (FANDELTA3.arm_one cs P.1 (k := 3) (by omega) (by omega)).1,
        same (by omega), ?_, same (by omega)⟩, by omega⟩
      · obtain ⟨k, k1, k2, rfl⟩ := cov x
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> simp
      · have r := P.1 1 (by omega) (by omega) (e 4)
        rw [ite_eq_right n24.symm, ite_eq_right (fun h => absurd h.1 (by norm_num))] at r
        rw [r]; norm_num

end Shape
end FANTHM3
