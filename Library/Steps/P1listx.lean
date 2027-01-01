/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1fc1p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1LISTX

open F1 F16 FUSS P1OF

/-- The listing of Theorem 5.1 (A) exists. -/
def LISTALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      P1FCP.LISTEX cs χ m ρ

def UNIT_P1LISTX : Prop := LISTALL

end P1LISTX

namespace HXP1LISTXAux

/-- Enumerate a finite set in the strict order of its distinct keys. -/
theorem enumerateByKey {α β : Type*} [LinearOrder β]
    (s : Finset α) (fallback : α) (key : α → β) (hinj : Set.InjOn key ↑s) :
    ∃ (N : ℕ) (p : ℕ → α), (∀ i < N, p i ∈ s) ∧
      (∀ a ∈ s, ∃ i < N, p i = a) ∧
      (∀ i < N, ∀ j < N, p i = p j → i = j) ∧
      ∀ i j, i < j → j < N → key (p i) < key (p j) := by
  classical
  let : LinearOrder ↥s := LinearOrder.lift' (fun a : s => key a.val)
    (fun a b h => Subtype.ext (hinj a.property b.property h))
  let N := Fintype.card ↥s
  let e : Fin N ≃o ↥s := Fintype.orderIsoFinOfCardEq _ rfl
  let p (i : ℕ) : α := if h : i < N then (e ⟨i, h⟩).val else fallback
  have hp (i : ℕ) (h : i < N) : p i = (e ⟨i, h⟩).val := by simp [p, h]
  refine ⟨N, p, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hp i hi]
    exact (e ⟨i, hi⟩).property
  · intro a ha
    obtain ⟨i, hi⟩ := e.surjective (⟨a, ha⟩ : s)
    exact ⟨i.val, i.isLt, (hp i i.isLt).trans (congrArg Subtype.val hi)⟩
  · intro i hi j hj heq
    rw [hp i hi, hp j hj] at heq
    exact congrArg Fin.val (e.injective (Subtype.ext heq))
  · intro i j hij hj
    rw [hp i (hij.trans hj), hp j hj]
    exact e.strictMono (show (⟨i, hij.trans hj⟩ : Fin N) < ⟨j, hj⟩ from hij)

open F1 F16 FUSS P1OF

theorem paperListExists {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) : P1FCP.LISTEX cs χ m ρ := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let pairs := ((gammaP χ m).filter fun C => C.card = Fintype.card B) ×ˢ
    (Finset.univ : Finset W)
  have mem_pairs (p : Finset ((B →₀ ℝ) × ℕ) × W) : p ∈ pairs ↔ IsCl χ m p.1 := by
    simp [pairs, IsCl]
  have sub_labels {C} (hc : IsCl χ m C) : C ⊆ labelsM cs m :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hc.1).1
  let ranks (C : Finset ((B →₀ ℝ) × ℕ)) := (C.image ρ).sort (· ≤ ·)
  let number (z : W) := ((Fintype.equivFin W) z).val
  let key (p : Finset ((B →₀ ℝ) × ℕ) × W) := cs.length p.2 :: number p.2 :: ranks p.1
  have hinj : Set.InjOn key ↑pairs := by
    intro p hp q hq h
    obtain ⟨hz, hr⟩ := List.cons.inj (List.cons.inj h).2
    apply Prod.ext
    · apply (Finset.image_eq_image_iff_of_injOn hρ.1
        (sub_labels ((mem_pairs p).mp hp)) (sub_labels ((mem_pairs q).mp hq))).mp
      simpa only [ranks, Finset.sort_toFinset] using congrArg List.toFinset hr
    · exact (Fintype.equivFin W).injective (Fin.ext hz)
  obtain ⟨N, p, hmem, hcov, huniq, hord⟩ := enumerateByKey pairs (∅, 1) key hinj
  refine ⟨N, fun i => (p i).1, fun i => (p i).2, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (mem_pairs (p i)).mp (hmem i hi)
  · intro C z hC
    obtain ⟨i, hi, heq⟩ := hcov (C, z) ((mem_pairs (C, z)).mpr hC)
    exact ⟨i, hi, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro i hi j hj hC hz
    exact huniq i hi j hj (Prod.ext hC hz)
  · intro i j hij hj
    have h := hord i j hij hj
    change List.Lex (· < ·) (cs.length (p i).2 :: number (p i).2 :: ranks (p i).1)
      (cs.length (p j).2 :: number (p j).2 :: ranks (p j).1) at h
    refine ⟨List.head_le_of_lt h, ?_⟩
    intro hz
    change (p i).2 = (p j).2 at hz
    rw [hz] at h
    exact List.lex_cons_iff.mp (List.lex_cons_iff.mp h)

end HXP1LISTXAux

theorem P1LISTX.unitProof_P1LISTX : P1LISTX.UNIT_P1LISTX := by
  intro B W _ _ M _ _ cs _ χ m _ ρ hρ
  exact HXP1LISTXAux.paperListExists cs χ m ρ hρ
