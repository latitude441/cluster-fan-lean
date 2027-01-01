/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Carter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP12CW

/-- `γ` is a Coxeter element: the product of all the simple reflections, each once, in some order. -/
def IsCoxElt {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) : Prop :=
  ∃ l : List B, l.Nodup ∧ (∀ i, i ∈ l) ∧ γ = (l.map cs.simple).prod

/-- Theorem 1.2 (c), first sentence: for a Coxeter element `γ` and roots `a_i`, (iii) holds iff the word is reduced and `u ≤ γ`. -/
def UNIT_CAP12CW : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (γ : W),
    IsCoxElt cs γ → ∀ (k : ℕ) (t : Fin k → W) (a : Fin k → B →₀ ℝ), (∀ j, F9.IsRootReflection cs (a j) (t j)) →
      ((Module.finrank ℝ (PRINTBR.movSp cs (List.ofFn t).prod) = k ∧
          Module.finrank ℝ (LinearMap.range (F16.CoxeterSystem.geometricRepresentation cs (List.ofFn t).prod -
            F16.CoxeterSystem.geometricRepresentation cs γ)) + k = Fintype.card B) ↔
        (PRINTBR.reflLen cs (List.ofFn t).prod = k ∧ PRINTBR.absOrd cs (List.ofFn t).prod γ))

end CAP12CW

namespace HXCAP12CWAux

open HXPRINTBR (sg sg_mul sg_inv_sg sg_sg_inv)

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private theorem finrank_range_sub_eq_finrank_movSp (cs : CoxeterSystem M W) (u γ : W) :
    Module.finrank ℝ (LinearMap.range (sg cs u - sg cs γ)) =
      Module.finrank ℝ (PRINTBR.movSp cs (u⁻¹ * γ)) := by
  have hcomp : (sg cs u).comp (sg cs (u⁻¹ * γ) - LinearMap.id) = -(sg cs u - sg cs γ) := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply, map_sub, sg_mul, sg_sg_inv, neg_sub]
  have hrange : LinearMap.range (sg cs u - sg cs γ) =
      (PRINTBR.movSp cs (u⁻¹ * γ)).map (sg cs u) := by
    change _ = (LinearMap.range (sg cs (u⁻¹ * γ) - LinearMap.id)).map (sg cs u)
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_neg]
  have hleft : Function.LeftInverse (sg cs u⁻¹) (sg cs u) := sg_inv_sg cs u
  rw [hrange]
  exact (Submodule.equivMapOfInjective (sg cs u) hleft.injective
    (PRINTBR.movSp cs (u⁻¹ * γ))).finrank_eq.symm

private theorem reflLen_eq_card_of_isCoxElt [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) {γ : W} (hγ : CAP12CW.IsCoxElt cs γ) :
    PRINTBR.reflLen cs γ = Fintype.card B := by
  classical
  obtain ⟨l, hnodup, hall, rfl⟩ := hγ
  have hinj : Function.Injective l.get := List.nodup_iff_injective_get.mp hnodup
  have hsurj : Function.Surjective l.get := fun i => List.mem_iff_get.mp (hall i)
  have hcard : l.length = Fintype.card B := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective l.get ⟨hinj, hsurj⟩)
  have hroot (j : Fin l.length) :
      F9.IsPosRootOf cs (cs.simple (l.get j)) (F9.simpleRoot (l.get j)) := by
    refine ⟨⟨⟨1, l.get j, by simp⟩, ?_⟩, ⟨1, l.get j, by simp, by simp⟩⟩
    intro i
    rw [F9.simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hli : LinearIndependent ℝ (fun j : Fin l.length => F9.simpleRoot (l.get j)) :=
    (Finsupp.linearIndependent_single_one ℝ B).comp _ hinj
  have hlen := (CARTER.unitProof_CARTER.2.2 B W M cs l.length
    (fun j => cs.simple (l.get j)) (fun j => F9.simpleRoot (l.get j)) hroot).mpr hli
  have hword : (List.ofFn fun j : Fin l.length => cs.simple (l.get j)) = l.map cs.simple :=
    List.ofFn_getElem_eq_map l cs.simple
  rw [hword] at hlen
  exact hlen.trans hcard

end HXCAP12CWAux

theorem CAP12CW.unitProof_CAP12CW : CAP12CW.UNIT_CAP12CW := by
  intro B W _ _ M _ _ cs γ hγ k t _ _
  let u := (List.ofFn t).prod
  change (Module.finrank ℝ (PRINTBR.movSp cs u) = k ∧
      Module.finrank ℝ (LinearMap.range (HXPRINTBR.sg cs u - HXPRINTBR.sg cs γ)) + k =
        Fintype.card B) ↔
    (PRINTBR.reflLen cs u = k ∧ PRINTBR.absOrd cs u γ)
  have hCarter : PRINTBR.CARTER := CARTER.unitProof_CARTER.1
  rw [HXCAP12CWAux.finrank_range_sub_eq_finrank_movSp cs u γ, ← hCarter B W M cs u,
    ← hCarter B W M cs (u⁻¹ * γ), PRINTBR.absOrd, HXCAP12CWAux.reflLen_eq_card_of_isCoxElt cs hγ]
  constructor <;> rintro ⟨hword, hsum⟩ <;>
    exact ⟨hword, by simpa only [hword, Nat.add_comm] using hsum⟩
