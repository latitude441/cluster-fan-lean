/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base036.Defs
public import Library.Base036.PathBallAuxChain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace PathBall

-- distances, the tree path of `M|_B`, the Chebyshev entries and the two determinants) are in

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Classical in

theorem pathBallRho [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) (hst : s ≠ t) (l : ℕ) (hl : 1 ≤ l) (hne : ballSet M s t l ≠ Finset.univ)
    (hpath : ∀ x ∈ ballSet M s t l,
      ((ballSet M s t l).filter fun y => (coxeterGraph M).Adj x y).card ≤ 2)
    (hsl : ∀ x ∈ ballSet M s t l, ∀ y ∈ ballSet M s t l, (coxeterGraph M).Adj x y → M x y = 3)
    (i j : ℕ)
    (hi : ((ballSet M s t l).filter fun x =>
      x ≠ s ∧ (coxeterGraph M).dist x t = (coxeterGraph M).dist x s + (coxeterGraph M).dist s t).card = i)
    (hj : ((ballSet M s t l).filter fun x =>
      x ≠ t ∧ (coxeterGraph M).dist x s = (coxeterGraph M).dist x t + (coxeterGraph M).dist s t).card = j)
    (hmax : max i j = l) (hLB : Defs.LocBallFacts M) (hC : Defs.BallChainFacts M) :
    ∀ l' : ℕ, l' ≤ l → holeRho M s t (l' : ℤ) = if l' ≤ min i j then 1 else 0 := by
  intro l' hl'
  have hsK : s ∈ (ballSet M s t l : Set B) := Glue.left_mem_ballSet M s t l
  have htK : t ∈ (ballSet M s t l : Set B) := Glue.right_mem_ballSet M s t l

  rw [hLB s t l ⟨s, hsK⟩ ⟨t, htK⟩ rfl rfl l' hl']

  obtain ⟨e, he_inj, he_ball, he_adj, he_dist, he_s, he_t, -⟩ := hC s t l hst hl hpath i j hi hj
  have hc : PathBallAuxChain.IsChain M (ballSet M s t l : Set B) e
      (i + (coxeterGraph M).dist s t + j) :=
    { inj := he_inj
      mem := fun a ha => (he_ball (e a)).mpr ⟨a, ha, rfl⟩
      cover := fun x hx => (he_ball x).mp hx
      adj := he_adj
      dist := he_dist
      label := fun a b ha hb hadj =>
        hsl _ ((he_ball _).mpr ⟨a, ha, rfl⟩) _ ((he_ball _).mpr ⟨b, hb, rfl⟩) hadj }

  rw [holeRho, ite_eq_right (by omega), Int.toNat_natCast,
    PathBallAuxChain.detPoly_tails hc rfl ⟨s, hsK⟩ ⟨t, htK⟩ he_s.symm he_t.symm,
    PathBallAuxChain.detPoly_univ hc]

  rcases le_total i j with hij | hij
  · rw [min_eq_left hij, show i + (coxeterGraph M).dist s t + j + 1 =
      j + (i + (coxeterGraph M).dist s t) + 1 by omega]
    exact PathBallAuxDet.coeff_ratio i j (i + (coxeterGraph M).dist s t) l' (by omega)
  · rw [min_eq_right hij, mul_comm (PathBallAuxDet.Q i), show i + (coxeterGraph M).dist s t + j + 1 =
      i + (j + (coxeterGraph M).dist s t) + 1 by omega]
    exact PathBallAuxDet.coeff_ratio j i (j + (coxeterGraph M).dist s t) l' (by omega)

end Exports

end PathBall

end F36
