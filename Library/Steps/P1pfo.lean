/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Printbr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1PF

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The multichains `w_1 ≤ ⋯ ≤ w_m` of `NC(W, c)` in the absolute order. -/
def chainsNC [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Set (Fin m → W) :=
  {w | (∀ i, w i ∈ PRINTBR.NC cs χ) ∧ ∀ i j : Fin m, i ≤ j → PRINTBR.absOrd cs (w i) (w j)}

/-- The `m`-noncrossing parking space `∐_{w_1 ≤ ⋯ ≤ w_m} W / W_{Fix(w_1)}`: pairs (multichain, left coset `v W_{Fix(w_1)}`). -/
def PF [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Set ((Fin m → W) × Set W) :=
  {p | p.1 ∈ chainsNC cs χ m ∧ ∃ (h : 0 < m) (v : W), p.2 = PRINTBR.coset v (PRINTBR.ncPar cs (p.1 ⟨0, h⟩))}

/-- The action of `W`: `g · (w, v W_X) = (w, g v W_X)`. -/
def pfAct {m : ℕ} (g : W) (p : (Fin m → W) × Set W) : (Fin m → W) × Set W := (p.1, PRINTBR.coset g p.2)

/-- The sanity statement of the objects: `PF` is finite, `pfAct` is an action of `W` on it, and `|PF|` is the sum over the
multichains of the index `[W : W_{Fix(w_1)}]`. -/
def UNIT_P1PFO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 0 < m),
    (PF cs χ m).Finite ∧
    (∀ (g : W) p, p ∈ PF cs χ m → pfAct g p ∈ PF cs χ m) ∧
    (∀ p, p ∈ PF cs χ m → pfAct (1 : W) p = p) ∧
    (∀ (g h : W) p, p ∈ PF cs χ m → pfAct (g * h) p = pfAct g (pfAct h p)) ∧
    (PF cs χ m).ncard = ∑ᶠ (w : Fin m → W) (_ : w ∈ chainsNC cs χ m),
      Fintype.card W / (PRINTBR.ncPar cs (w ⟨0, hm⟩)).ncard

end P1PF

namespace HXP1PFOAux

open F16
open scoped Pointwise

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private theorem coset_eq_smul (g : W) (S : Set W) : PRINTBR.coset g S = g • S := by
  ext x
  change (∃ y ∈ S, x = g * y) ↔ ∃ y ∈ S, g * y = x
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩⟩

private theorem coset_one (S : Set W) : PRINTBR.coset (1 : W) S = S := by
  rw [coset_eq_smul, one_smul]

private theorem coset_mul (g h : W) (S : Set W) :
    PRINTBR.coset g (PRINTBR.coset h S) = PRINTBR.coset (g * h) S := by
  simp only [coset_eq_smul, mul_smul]

private theorem exists_stabilizer (cs : CoxeterSystem M W) (π : W) :
    ∃ H : Subgroup W, (H : Set W) = PRINTBR.ncPar cs π := by
  let _ : MulAction W (B →₀ ℝ) :=
    MulAction.compHom (B →₀ ℝ) (CoxeterSystem.geometricRepresentation cs)
  refine ⟨fixingSubgroup W (PRINTBR.fixSp cs π : Set (B →₀ ℝ)), ?_⟩
  ext g
  change g ∈ fixingSubgroup W (PRINTBR.fixSp cs π : Set (B →₀ ℝ)) ↔
    PRINTBR.fixSp cs π ≤ PRINTBR.fixSp cs g
  rw [mem_fixingSubgroup_iff]
  change (∀ x ∈ PRINTBR.fixSp cs π, CoxeterSystem.geometricRepresentation cs g x = x) ↔ _
  have hfix (x : B →₀ ℝ) :
      x ∈ PRINTBR.fixSp cs g ↔ CoxeterSystem.geometricRepresentation cs g x = x := by
    rw [PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact ⟨fun h x hx => (hfix x).mpr (h x hx), fun h x hx => (hfix x).mp (h hx)⟩

private theorem ncard_cosets [Fintype W] (H : Subgroup W) :
    (Set.range fun g : W => PRINTBR.coset g (H : Set W)).ncard =
      Fintype.card W / (H : Set W).ncard := by
  let f : W → Set W := fun g => PRINTBR.coset g (H : Set W)
  have hker : Setoid.ker f = QuotientGroup.leftRel H := by
    refine Setoid.ext fun a b => ?_
    change PRINTBR.coset a (H : Set W) = PRINTBR.coset b (H : Set W) ↔ _
    rw [coset_eq_smul, coset_eq_smul, leftCoset_eq_iff, QuotientGroup.leftRel_apply]
  calc
    (Set.range f).ncard = Nat.card (Quotient (Setoid.ker f)) :=
      (Nat.card_congr (Setoid.quotientKerEquivRange f)).symm
    _ = Nat.card (W ⧸ H) := congrArg (fun r : Setoid W => Nat.card (Quotient r)) hker
    _ = Fintype.card W / (H : Set W).ncard := by
      rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
        Nat.card_eq_fintype_card (α := W), ← Nat.card_coe_set_eq]
      let e : ↥H ≃ ↥(H : Set W) :=
        { toFun := fun x => ⟨x.val, x.property⟩
          invFun := fun x => ⟨x.val, x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact congrArg (fun n => Fintype.card W / n) (Nat.card_congr e)

private theorem finite_and_ncard [Fintype B] [Fintype W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 0 < m) :
    (P1PF.PF cs χ m).Finite ∧
      (P1PF.PF cs χ m).ncard = ∑ᶠ (w : Fin m → W) (_ : w ∈ P1PF.chainsNC cs χ m),
        Fintype.card W / (PRINTBR.ncPar cs (w ⟨0, hm⟩)).ncard := by
  classical
  let chains := P1PF.chainsNC cs χ m
  let cosets (w : Fin m → W) := Set.range fun g : W =>
    PRINTBR.coset g (PRINTBR.ncPar cs (w ⟨0, hm⟩))
  let weight (w : Fin m → W) := Fintype.card W / (PRINTBR.ncPar cs (w ⟨0, hm⟩)).ncard
  have hChains : chains.Finite := Set.toFinite chains
  let _ : Fintype ↥chains := hChains.fintype
  let _ (w : chains) : Finite ↥(cosets w.val) := (Set.finite_range _).to_subtype
  have mem_pf (w : Fin m → W) (S : Set W) :
      (w, S) ∈ P1PF.PF cs χ m ↔ w ∈ chains ∧ S ∈ cosets w := by
    constructor
    · rintro ⟨hw, h, g, hg⟩
      exact ⟨hw, g, hg.symm⟩
    · rintro ⟨hw, g, hg⟩
      exact ⟨hw, hm, g, hg.symm⟩
  let e : ↥(P1PF.PF cs χ m) ≃ Σ w : chains, ↥(cosets w.val) :=
    { toFun := fun p =>
        let hp := (mem_pf p.val.1 p.val.2).mp p.property
        ⟨⟨p.val.1, hp.1⟩, ⟨p.val.2, hp.2⟩⟩
      invFun := fun p =>
        ⟨(p.1.val, p.2.val), (mem_pf p.1.val p.2.val).mpr ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Finite ↥(P1PF.PF cs χ m) := Finite.of_injective e e.injective
  refine ⟨Set.toFinite _, ?_⟩
  calc
    (P1PF.PF cs χ m).ncard = Nat.card (Σ w : chains, ↥(cosets w.val)) := Nat.card_congr e
    _ = ∑ w : chains, (cosets w.val).ncard := Nat.card_sigma
    _ = ∑ w : chains, weight w.val := by
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨H, hH⟩ := exists_stabilizer cs (w.val ⟨0, hm⟩)
      dsimp only [cosets, weight]
      rw [← hH]
      exact ncard_cosets H
    _ = ∑ w ∈ hChains.toFinset, weight w :=
      (Finset.sum_subtype hChains.toFinset (fun _ => hChains.mem_toFinset) weight).symm
    _ = ∑ᶠ (w : Fin m → W) (_ : w ∈ chains), weight w :=
      (finsum_mem_eq_finite_toFinset_sum weight hChains).symm

end HXP1PFOAux

theorem P1PF.unitProof_P1PFO : P1PF.UNIT_P1PFO := by
  intro B W _ _ _ _ _ M cs χ m hm
  obtain ⟨hfinite, hcard⟩ := HXP1PFOAux.finite_and_ncard cs χ m hm
  refine ⟨hfinite, ?_, ?_, ?_, hcard⟩
  · intro g p hp
    obtain ⟨hw, h, v, hv⟩ := hp
    refine ⟨hw, h, g * v, ?_⟩
    simp only [P1PF.pfAct, hv, HXP1PFOAux.coset_mul]
  · intro p _
    simp only [P1PF.pfAct, HXP1PFOAux.coset_one, Prod.mk.eta]
  · intro g h p _
    simp only [P1PF.pfAct, HXP1PFOAux.coset_mul]
