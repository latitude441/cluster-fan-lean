/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blc
public import Library.Steps.P1hom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1FRB

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- The blocks of the clusters of the family `Fam` in the frame `κ`. -/
def famBlk {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Set (Finset (Finset (FussVtx B))) :=
  {S | ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C ∧ S = P1BLK.parkBlock cs κ (Dset κ m ρ C) C u}

open Classical in
/-- **The frame bridge, positive complex.** -/
def FRAME : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∃ Φ : Finset (Finset (FussVtx B)) → Finset (Finset (FussVtx B)),
        Set.BijOn Φ (P1BLC.blkP cs χ m ρ' (fun _ => True)) (famBlk cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)) ∧
        (∀ S ∈ P1BLC.blkP cs χ m ρ' (fun _ => True), ∀ w : W,
          Φ (S.image fun T => T.image (P1BLK.actVtx cs w)) = (Φ S).image fun T => T.image (P1BLK.actVtx cs w)) ∧
        (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
          Φ (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u) =
            P1BLK.parkBlock cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m))) (C.image (P1T51B.H χ m))
              (u * χ.prod false) ∧
          (((C.powerset.filter fun f => P1BLK.Dpos χ m ρ' C ⊆ f) ×ˢ P1C53B.WF cs χ (P1BLK.Dpos χ m ρ' C)).image fun p =>
              pf (P1T51B.swapC χ) (p.1.image (P1T51B.H χ m)) (u * p.2 * χ.prod false)) =
            Φ (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u))

/-- the frame bridge of the positive complex of Corollary 7.4. -/
def UNIT_P1FRB : Prop := FRAME

end P1FRB

namespace HXP1FRBAux

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
private theorem frame : P1FRB.FRAME := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  let Label := (B →₀ ℝ) × ℕ
  let Block := Finset (Finset (FussVtx B))
  let κ := P1T51B.swapC χ
  let k := χ.prod false
  let HC (C : Finset Label) := C.image (P1T51B.H χ m)
  let Pos (C : Finset Label) := IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs
  let original (C : Finset Label) (u : W) : Block :=
    P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ C) C u
  let exchanged (C : Finset Label) (u : W) : Block :=
    P1BLK.parkBlock cs κ (Dset κ m ρ C) C u
  obtain ⟨_, _, fullDisj, fullCoset, fullAct, fullLeast, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hirr κ m hm ρ hρ
  obtain ⟨posG, posFace, _, _, posDisj, posCoset, posAct, posLeast, _⟩ :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ
  have image_eq (C : Finset Label) {d : DecidableEq Label} :
      @Finset.image Label Label d (P1T51B.H χ m) C = HC C := by
    exact congrArg (fun dec => @Finset.image Label Label dec (P1T51B.H χ m) C)
      (Subsingleton.elim d _)
  have exchanged_cluster (C : Finset Label) (hC : Pos C) : IsCl κ m (HC C) := by
    have h := (HXP1T51BAux.halfStep_cluster_iff χ hm
      (HXP1T51BAux.P1MIN3.cl_sub_labels hC.1)).2 hC.1
    exact (image_eq C) ▸ h
  have kk : k * k = 1 := HXP1T51BAux.Half.prod_mul_self χ false
  have ki : k⁻¹ = k := inv_eq_of_mul_eq_one_right kk
  have undo_sheet (u : W) : u * k * k = u := by
    rw [mul_assoc, kk, mul_one]
  have undo_conjugation (g : W) : k * (k * g * k) * k = g := by
    calc
      _ = (k * k) * g * (k * k) := by simp only [mul_assoc]
      _ = g := by rw [kk, one_mul, mul_one]
  have same_cluster (C : Finset Label) (u v : W) (hC : Pos C) :
      original C u = original C v ↔ exchanged (HC C) (u * k) = exchanged (HC C) (v * k) := by
    calc
      original C u = original C v ↔ u⁻¹ * v ∈ P1C53B.WF cs χ (P1BLK.Dpos χ m ρ C) :=
        posCoset C u v hC
      _ ↔ (u * k)⁻¹ * (v * k) ∈ P1C53B.WF cs κ (Dset κ m ρ (HC C)) := by
        have he : (u * k)⁻¹ * (v * k) = k * (u⁻¹ * v) * k := by
          simp only [mul_inv_rev, ki, mul_assoc]
        rw [he, posG C hC, P1FCP.mem_image_any]
        constructor
        · rintro ⟨g, hg, h⟩
          have hg_eq : k * (u⁻¹ * v) * k = g :=
            (congrArg (fun z => k * z * k) h).symm.trans (undo_conjugation g)
          rwa [hg_eq]
        · intro hg
          exact ⟨_, hg, undo_conjugation (u⁻¹ * v)⟩
      _ ↔ exchanged (HC C) (u * k) = exchanged (HC C) (v * k) :=
        (fullCoset (HC C) (u * k) (v * k) (exchanged_cluster C hC)).symm
  have same_block (C C' : Finset Label) (u v : W) (hC : Pos C) (hC' : Pos C') :
      original C u = original C' v ↔ exchanged (HC C) (u * k) = exchanged (HC C') (v * k) := by
    constructor
    · intro h
      have hface := (posLeast C u hC).1
      have hface' : pf χ (P1BLK.Dpos χ m ρ C) u ∈ original C' v := by
        rw [← h]
        exact hface
      have hcluster := (posDisj C C' u v _ hC hC' hface hface').1
      subst C'
      exact (same_cluster C u v hC).1 h
    · intro h
      have hcl := exchanged_cluster C hC
      have hcl' := exchanged_cluster C' hC'
      have hface := (fullLeast (HC C) (u * k) hcl).1
      have hface' : pf κ (Dset κ m ρ (HC C)) (u * k) ∈ exchanged (HC C') (v * k) := by
        rw [← h]
        exact hface
      have himage := (fullDisj (HC C) (HC C') (u * k) (v * k) _ hcl hcl'
        hface hface').1
      have hlabels := HXP1T51BAux.P1MIN3.cl_sub_labels hC.1
      have hlabels' := HXP1T51BAux.P1MIN3.cl_sub_labels hC'.1
      have hcluster : C = C' := Finset.Subset.antisymm
        ((HXP1T51BAux.halfStep_image_subset χ hm hlabels hlabels').1 (le_of_eq himage))
        ((HXP1T51BAux.halfStep_image_subset χ hm hlabels' hlabels).1 (le_of_eq himage.symm))
      subst C'
      exact (same_cluster C u v hC).2 h
  -- Agreement on representatives lets us choose one value for each original block.
  have exists_value (S : Block) : ∃ T : Block, ∀ C u, Pos C → S = original C u →
      T = exchanged (HC C) (u * k) := by
    by_cases h : ∃ C u, Pos C ∧ S = original C u
    · obtain ⟨C, u, hC, hS⟩ := h
      exact ⟨exchanged (HC C) (u * k), fun C' v hC' hS' =>
        (same_block C C' u v hC hC').1 (hS.symm.trans hS')⟩
    · exact ⟨S, fun C u hC hS => (h ⟨C, u, hC, hS⟩).elim⟩
  let Φ (S : Block) := Classical.choose (exists_value S)
  have image_block (C : Finset Label) (u : W) (hC : Pos C) :
      Φ (original C u) = exchanged (HC C) (u * k) :=
    Classical.choose_spec (exists_value (original C u)) C u hC rfl
  refine ⟨Φ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S hS
    obtain ⟨C, u, hC, rfl, _⟩ := hS
    exact ⟨HC C, u * k, ⟨C, hC, (image_eq C).symm⟩, image_block C u hC⟩
  · intro S hS T hT h
    obtain ⟨C, u, hC, rfl, _⟩ := hS
    obtain ⟨C', v, hC', rfl, _⟩ := hT
    exact (same_block C C' u v hC hC').2
      ((image_block C u hC).symm.trans (h.trans (image_block C' v hC')))
  · intro S hS
    obtain ⟨C', v, hC', rfl⟩ := hS
    obtain ⟨C, hC, h⟩ := hC'
    have hcluster : C' = HC C := h.trans (image_eq C)
    refine ⟨original C (v * k), ⟨C, v * k, hC, rfl, trivial⟩, ?_⟩
    rw [hcluster]
    exact (image_block C (v * k) hC).trans (congrArg (exchanged (HC C)) (undo_sheet v))
  · intro S hS w
    obtain ⟨C, u, hC, rfl, _⟩ := hS
    calc
      _ = Φ (original C (w * u)) := congrArg Φ (posAct C u w hC).symm
      _ = exchanged (HC C) ((w * u) * k) := image_block C (w * u) hC
      _ = exchanged (HC C) (w * (u * k)) := congrArg (exchanged (HC C)) (mul_assoc w u k)
      _ = _ := (fullAct (HC C) (u * k) w (exchanged_cluster C hC)).trans
        (congrArg (fun S : Block => S.image fun T => T.image (P1BLK.actVtx cs w))
          (image_block C u hC).symm)
  · intro C u hC
    have h := image_block C u hC
    exact ⟨h, (posFace C u hC).trans h.symm⟩

end HXP1FRBAux

theorem P1FRB.unitProof_P1FRB : P1FRB.UNIT_P1FRB := by
  exact HXP1FRBAux.frame
