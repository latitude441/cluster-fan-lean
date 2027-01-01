/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7p38
public import Library.Steps.P7t41m
public import Library.Steps.P1blcz
public import Library.Steps.P7p39
public import Library.Steps.Oc
public import Library.Steps.P7dict
public import Library.Steps.P7t25x
public import Library.Steps.P1blk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7THB
open F1 F16 FUSS P1OF
attribute [local instance] FUSS.FussVtx.linearOrder

/-- The set of the Coxeter blocks `B(C, zG)`, `C` in the family, `z ∈ W`, of a parking complex with restriction faces `D C`. -/
def blocks {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (family : Finset ((B →₀ ℝ) × ℕ) → Prop) (D : Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ)) :
    Set (Finset (Finset (FussVtx B))) :=
  {b | ∃ C z, family C ∧ b = P1BLK.parkBlock cs χ (D C) C (z * χ.prod false)}

/-- **Theorem 3.5** for one parking complex `K` with its family of clusters and its restriction faces: the reduced integral
homology is free and concentrated in degree `n - 1`; twisted by `det` it is `ℤ[blocks]` as a `ℤW`-lattice; and the `W`-set of the
blocks is the disjoint union of the sets `W/W_{X_D(C)}`. The action of `w` on a homology class is that of `w` on a cycle. -/
def Splitting {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (family : Finset ((B →₀ ℝ) × ℕ) → Prop) (D : Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ))
    (K : Finset (Finset (FussVtx B))) : Prop :=
  (∀ k : ℤ, k ≠ (Fintype.card B : ℤ) - 1 → Subsingleton (homology K k)) ∧
  Module.Free ℤ (homology K ((Fintype.card B : ℤ) - 1)) ∧ Module.Finite ℤ (homology K ((Fintype.card B : ℤ) - 1)) ∧
  (∃ Θ : homology K ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ (blocks χ family D)),
    ∀ (w : W) (s : ℤ), (s : ℝ) = LinearMap.det (CoxeterSystem.geometricRepresentation cs w) →
      ∀ (z z' : LinearMap.ker (bd K ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)))
        (f f' : ↥(Finsupp.supported ℤ ℤ (blocks χ family D))),
        (z' : Chains K ((Fintype.card B : ℤ) - 1)) = P7P38.actC cs w K ((Fintype.card B : ℤ) - 1) (z : Chains K ((Fintype.card B : ℤ) - 1)) →
        Θ (Submodule.Quotient.mk z) = f →
        (f' : Finset (Finset (FussVtx B)) →₀ ℤ) = Finsupp.mapDomain (P7P38.blockAct cs w) (f : Finset (Finset (FussVtx B)) →₀ ℤ) →
        Θ (Submodule.Quotient.mk z') = s • f') ∧
  ∃ e : (Σ C : {C : Finset ((B →₀ ℝ) × ℕ) // family C}, W ⧸ PaperVII.CoxeterBlocks.pointStab χ (D C)) ≃ ↥(blocks χ family D),
    ∀ (C : {C : Finset ((B →₀ ℝ) × ℕ) // family C}) (z : W),
      ((((e ⟨C, (z : W ⧸ PaperVII.CoxeterBlocks.pointStab χ (D C))⟩ : ↥(blocks χ family D)) : Finset (Finset (FussVtx B))) :
          Set (Finset (FussVtx B))) = PaperVII.CoxeterBlocks.block χ C (D C) z) ∧
      ∀ w : W, P7P38.blockAct cs w (e ⟨C, (z : W ⧸ PaperVII.CoxeterBlocks.pointStab χ (D C))⟩ : ↥(blocks χ family D)) =
        ((e ⟨C, ((w * z : W) : W ⧸ PaperVII.CoxeterBlocks.pointStab χ (D C))⟩ : ↥(blocks χ family D)) : Finset (Finset (FussVtx B)))

/-- **Theorem 3.5 of the earlier paper on parabolic geometry and homology** (Integral splitting), both parking complexes, every `m ≥ 1`. -/
def UNIT_P7T35 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      Splitting cs χ (IsCl χ m) (Dset χ m ρ) (cpfL cs χ m) ∧
      Splitting cs χ (fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ m ρ') (P1T51B.cpfPos cs χ m)

open Classical in
/-- **Theorem B of the earlier paper on parabolic geometry and homology** (Integral homology and flat enumeration), both parking complexes, every `m ≥ 1`; -/
def UNIT_P7THB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      let t : ℤ := (m : ℤ) * (P2L2.hC χ : ℤ) + 1
      let t' : ℤ := (m : ℤ) * (P2L2.hC χ : ℤ) - 1
      -- (a) the integral splitting
      (Splitting cs χ (IsCl χ m) (Dset χ m ρ) (cpfL cs χ m) ∧
        Splitting cs χ (fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ m ρ') (P1T51B.cpfPos cs χ m)) ∧
      -- (b) the number of blocks with base flat `X` and the number of faces of span `X`
      (∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        ((P1BLC.blkF cs χ m ρ (fun Y => Y = X)).ncard : ℤ) = P2T1.chiX cs μ X t ∧
        ((P1BLC.blkP cs χ m ρ' (fun Y => Y = X)).ncard : ℤ) = P2T1.chiX cs μ X t' ∧
        (((cpfL cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ) =
          (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-t) ∧
        (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ) =
          (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-t')) ∧
      -- (c) the trace on the top rational homology of the full complex (`false`) and of the positive complex (`true`)
      (∀ w : W,
        ((LinearMap.trace ℚ (Paper53.topHomologyQ cs χ m false) (Paper53.homologyAction cs χ m false w) : ℚ) : ℝ) =
          LinearMap.det (CoxeterSystem.geometricRepresentation cs w) *
            (t : ℝ) ^ Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) ∧
        ((LinearMap.trace ℚ (Paper53.topHomologyQ cs χ m true) (Paper53.homologyAction cs χ m true w) : ℚ) : ℝ) =
          LinearMap.det (CoxeterSystem.geometricRepresentation cs w) *
            (t' : ℝ) ^ Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))) ∧
      -- (d) links and costars
      (P7P39.LOCAL cs ρ (cpfL cs χ m) (P1BLC.blkF cs χ m ρ (fun _ => True)) ∧
        P7P39.LOCAL cs ρ (P1T51B.cpfPos cs χ m) (P1BLC.blkP cs χ m ρ' (fun _ => True)))

end P7THB

namespace HXP7THBAux
set_option linter.unusedSectionVars false
open F1 F16 FUSS P1OF P7THB
attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the case `Y = V` of Proposition 3.8, with the `W`-set of the blocks written as cosets -/
theorem splitting (χ : Bicolouring cs) (family : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (D : Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ)) (K K' : Finset (Finset (FussVtx B)))
    (Bl : Set (Finset (Finset (FussVtx B)))) (hK : K' = K) (hBl : Bl = blocks χ family D)
    (h38 : P7P38.FLATINT cs ⊤ K' Bl)
    (hdict : ∀ C, family C → ∀ z, P7DICT.BlockDict χ (D C) C z)
    (hstab : ∀ C, family C → P7DICT.ptStab cs (P7DICT.xSpan χ (D C)) =
      (fun g => χ.prod false * g * (χ.prod false)⁻¹) '' ((P1C53B.WF cs χ (D C) : Finset W) : Set W))
    (hne : ∀ C, family C → ∀ u, (P1BLK.parkBlock cs χ (D C) C u).Nonempty)
    (hdis : ∀ C C' u u' S, family C → family C' → S ∈ P1BLK.parkBlock cs χ (D C) C u → S ∈ P1BLK.parkBlock cs χ (D C') C' u' → C = C')
    (hleft : ∀ C u u', family C → (P1BLK.parkBlock cs χ (D C) C u = P1BLK.parkBlock cs χ (D C) C u' ↔
      u⁻¹ * u' ∈ P1C53B.WF cs χ (D C)))
    (hact : ∀ C u w, family C → P1BLK.parkBlock cs χ (D C) C (w * u) =
      P7P38.blockAct cs w (P1BLK.parkBlock cs χ (D C) C u)) :
    Splitting cs χ family D K := by
  subst hK hBl
  have hfr : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = Fintype.card B := by simp
  unfold P7P38.FLATINT at h38
  rw [hfr] at h38
  obtain ⟨⟨h1, h2, h3⟩, Θ, hΘ⟩ := h38
  refine ⟨h1, h2, h3, ⟨Θ, fun w s hs z z' f f' hz hf hf' => hΘ w (fun _ _ => Submodule.mem_top) s ?_ z z' f f' hz hf hf'⟩, ?_⟩
  · rw [hs]
    unfold P7P38.detY
    symm
    have e : (CoxeterSystem.geometricRepresentation cs w).restrict (p := ⊤) (q := ⊤) (fun _ _ => Submodule.mem_top) =
        ((Submodule.topEquiv (R := ℝ) (M := B →₀ ℝ)).symm.toLinearMap ∘ₗ CoxeterSystem.geometricRepresentation cs w) ∘ₗ
          (Submodule.topEquiv (R := ℝ) (M := B →₀ ℝ)).symm.symm.toLinearMap := by
      ext x
      rfl
    rw [e]
    exact LinearMap.det_conj (M := B →₀ ℝ) (N := ↥(⊤ : Submodule ℝ (B →₀ ℝ))) (CoxeterSystem.geometricRepresentation cs w)
      (Submodule.topEquiv (R := ℝ) (M := B →₀ ℝ)).symm
  · have key (C) (hC : family C) (z z' : W) : P1BLK.parkBlock cs χ (D C) C (z * χ.prod false) =
        P1BLK.parkBlock cs χ (D C) C (z' * χ.prod false) ↔ z⁻¹ * z' ∈ PaperVII.CoxeterBlocks.pointStab χ (D C) := by
      rw [hleft C _ _ hC]
      have e : z⁻¹ * z' ∈ PaperVII.CoxeterBlocks.pointStab χ (D C) ↔ z⁻¹ * z' ∈ P7DICT.ptStab cs (P7DICT.xSpan χ (D C)) := Iff.rfl
      rw [e, hstab C hC]
      constructor
      · intro h
        exact ⟨_, h, by group⟩
      · rintro ⟨g, hg, he⟩
        have : (z * χ.prod false)⁻¹ * (z' * χ.prod false) = g := by
          rw [show (z * χ.prod false)⁻¹ * (z' * χ.prod false) = (χ.prod false)⁻¹ * (z⁻¹ * z') * χ.prod false by group, ← he]
          group
        rw [this]
        exact hg
    let φ : (Σ C : {C : Finset ((B →₀ ℝ) × ℕ) // family C}, W ⧸ PaperVII.CoxeterBlocks.pointStab χ (D C)) → ↥(blocks χ family D) :=
      fun q => ⟨P1BLK.parkBlock cs χ (D q.1) q.1 (Quotient.out q.2 * χ.prod false), q.1, _, q.1.2, rfl⟩
    have hφ (C : {C : Finset ((B →₀ ℝ) × ℕ) // family C}) (z : W) :
        (φ ⟨C, (z : W ⧸ PaperVII.CoxeterBlocks.pointStab χ (D C))⟩ : Finset (Finset (FussVtx B))) =
          P1BLK.parkBlock cs χ (D C) C (z * χ.prod false) :=
      (key C C.2 _ _).mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' _))
    have hbij : Function.Bijective φ := by
      constructor
      · rintro ⟨C, q⟩ ⟨C', q'⟩ h
        induction q using QuotientGroup.induction_on with | H z => ?_
        induction q' using QuotientGroup.induction_on with | H z' => ?_
        have h' := congrArg Subtype.val h
        rw [hφ, hφ] at h'
        obtain ⟨S, hS⟩ := hne C C.2 (z * χ.prod false)
        have hCC : C = C' := Subtype.ext (hdis _ _ _ _ S C.2 C'.2 hS (h' ▸ hS))
        subst hCC
        rw [QuotientGroup.eq.mpr ((key C C.2 z z').mp h')]
      · rintro ⟨_, C, z, hC, rfl⟩
        exact ⟨⟨⟨C, hC⟩, (z : W ⧸ PaperVII.CoxeterBlocks.pointStab χ (D C))⟩, Subtype.ext (hφ ⟨C, hC⟩ z)⟩
    refine ⟨Equiv.ofBijective φ hbij, fun C z => ⟨?_, fun w => ?_⟩⟩
    · rw [Equiv.ofBijective_apply, hφ, ← (hdict C C.2 z).1]
      ext S
      constructor
      · rintro ⟨f, h1, h2, v, h3, rfl⟩
        exact ⟨f, h2, h1, v, h3, rfl⟩
      · rintro ⟨f, h1, h2, v, h3, rfl⟩
        exact ⟨f, h2, h1, v, h3, rfl⟩
    · rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hφ, hφ, mul_assoc]
      exact (hact C _ w C.2).symm

theorem act_eq {i : DecidableEq (FussVtx B)} {j : DecidableEq (Finset (FussVtx B))} (w : W) (b : Finset (Finset (FussVtx B))) :
    @Finset.image _ _ j (fun S => @Finset.image _ _ i (P1BLK.actVtx cs w) S) b = P7P38.blockAct cs w b := by
  unfold P7P38.blockAct
  convert rfl

theorem flat_top : P2T1.IsFlat cs (⊤ : Submodule ℝ (B →₀ ℝ)) := ⟨∅, by simp, by simp⟩

theorem theorem35 : UNIT_P7T35 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  classical
  have h38 := P7P38.unitProof_P7P38 B W M cs hirr χ m hm ⊤ flat_top
  have hF := P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm ρ hρ
  have hP := P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ' hρ'
  have hd3 := P7DICT.unitProof_P7DICT.2.2.1 B W M cs hirr χ m hm
  refine ⟨?_, ?_⟩
  · refine splitting χ (IsCl χ m) (Dset χ m ρ) _ _ _ ?_ ?_ (h38.1 ρ hρ)
      (P7DICT.unitProof_P7DICT.2.2.2.1 B W M cs hirr χ m hm ρ hρ) (fun C hC => (hd3 _ ?_).2)
      (fun C hC u => ⟨_, (hF.2.2.2.2.2.1 C u hC).1⟩) (fun C C' u u' S hC hC' h h' => (hF.2.2.1 C C' u u' S hC hC' h h').1)
      hF.2.2.2.1 (fun C u w hC => ?_)
    · unfold P7P38.cpfFlatF
      exact Finset.ext fun S => by rw [P1FCP.mem_filter_any]; simp
    · ext b
      constructor
      · rintro ⟨C, u, hC, rfl, -⟩
        exact ⟨C, u * (χ.prod false)⁻¹, hC, by rw [inv_mul_cancel_right]⟩
      · rintro ⟨C, z, hC, rfl⟩
        exact ⟨C, _, hC, rfl, le_top⟩
    · exact P1FCP.gammaP_sub χ m hC.1 (P1F3R.Dset_sub' χ m ρ C)
    · rw [hF.2.2.2.2.1 C u w hC]
      exact act_eq w _
  · have hP1 := hP.2.2
    refine splitting χ (fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ m ρ') _ _ _ ?_ ?_ (h38.2 ρ' hρ')
      (fun C hC => P7DICT.unitProof_P7DICT.2.2.2.2.1 B W M cs hirr χ m hm ρ' hρ' C hC.1 hC.2) (fun C hC => (hd3 _ ?_).2)
      (fun C hC u => ⟨_, (hP1.2.2.2.2.2.1 C u hC).1⟩) (fun C C' u u' S hC hC' h h' => (hP1.2.2.1 C C' u u' S hC hC' h h').1)
      hP1.2.2.2.1 (fun C u w hC => ?_)
    · unfold P7P38.cpfFlatP
      exact Finset.ext fun S => by rw [P1FCP.mem_filter_any]; simp
    · ext b
      constructor
      · rintro ⟨C, u, hC, rfl, -⟩
        exact ⟨C, u * (χ.prod false)⁻¹, hC, by rw [inv_mul_cancel_right]⟩
      · rintro ⟨C, z, hC, rfl⟩
        exact ⟨C, _, hC, rfl, le_top⟩
    · refine P1FCP.gammaP_sub χ m hC.1.1 ?_
      unfold P1BLK.Dpos
      exact fun a ha => (P1FCP.mem_filter_any.mp ha).1
    · rw [hP1.2.2.2.2.1 C u w hC]
      exact act_eq w _

end HXP7THBAux

theorem P7THB.unitProof_P7T35 : P7THB.UNIT_P7T35 := HXP7THBAux.theorem35

theorem P7THB.unitProof_P7THB : P7THB.UNIT_P7THB := by
  classical
  intro B W _ _ M _ _ _ cs hirr χ m hm μ hμ ρ hρ ρ' hρ'
  have hc := Paper53.ordinaryCharacter B W M cs hirr χ m hm
  refine ⟨HXP7THBAux.theorem35 B W M cs hirr χ m hm ρ hρ ρ' hρ', fun X hX => ?_, fun w => ⟨?_, ?_⟩,
    P7P39.unitProof_P7P39 B W M cs hirr χ m hm ρ hρ ρ' hρ'⟩
  · have h1 := P1BLCZ.unitProof_P1BLCZ.1.1 B W M cs hirr χ m hm ρ hρ ρ' hρ' μ hμ X hX
    have h2 := (P7T41M.unitProof_P7T41M B W M cs hirr χ m hm μ hμ ρ hρ ρ' hρ').1 X hX
    refine ⟨h1.1, h1.2, ?_, ?_⟩
    · convert h2.1
    · convert h2.2
  · exact (hc false).1 w
  · exact (hc true).1 w
