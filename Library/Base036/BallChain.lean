/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base036.Defs
public import Library.Base036.BallChainAuxTree

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace BallChain

section Deg

variable {B : Type*} {M : CoxeterMatrix B}

open Classical in
/-- no ball
vertex has three distinct ball neighbours (`Finset.two_lt_card`). -/
theorem no_three_of_hpath [Fintype B] [DecidableEq B] {s t : B} {l : ℕ}
    (hpath : ∀ x ∈ ballSet M s t l,
      ((ballSet M s t l).filter fun y => (coxeterGraph M).Adj x y).card ≤ 2) :
    ∀ x ∈ ballSet M s t l, ∀ a ∈ ballSet M s t l, ∀ b ∈ ballSet M s t l, ∀ c ∈ ballSet M s t l,
      (coxeterGraph M).Adj x a → (coxeterGraph M).Adj x b → (coxeterGraph M).Adj x c →
      a ≠ b → a ≠ c → b ≠ c → False := by
  intro x hx a ha b hb c hc hxa hxb hxc hab hac hbc
  have h2 := hpath x hx
  have h3 : 2 < ((ballSet M s t l).filter fun y => (coxeterGraph M).Adj x y).card := by
    rw [Finset.two_lt_card]
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hxa⟩, b, Finset.mem_filter.mpr ⟨hb, hxb⟩, c,
      Finset.mem_filter.mpr ⟨hc, hxc⟩, hab, hac, hbc⟩
  omega

end Deg

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem ballChain [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) :
    Defs.BallChainFacts M := by
  intro s t l hst hl hpath i j hi hj
  obtain ⟨col, hcol⟩ := Glue.exists_bipartition cs
  have hproper : ∀ a b : B, (coxeterGraph M).Adj a b → col a ≠ col b := fun a b hab hcab =>
    (Glue.coxeterGraph_adj_iff.mp hab).2 (hcol a b hab.ne hcab)
  exact BallChainAuxTree.chain hirr.2 (Glue.coxeterGraph_isAcyclic cs) col hproper hst hl
    (ballSet M s t l) (pathSet M s t) (fun x => by simp [pathSet]) (Glue.mem_ballSet_iff M s t l)
    (no_three_of_hpath hpath) i j _ _ hi hj (fun x => Finset.mem_filter) (fun x => Finset.mem_filter)

end Exports

end BallChain

end F36
