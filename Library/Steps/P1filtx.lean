/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1hom
public import Library.Steps.P1filt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1FILTX

open F1 F16 FUSS P1OF

/-- The chain `z` is supported up to and including the cluster `C`: -/
def UpTo {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (C : Finset ((B →₀ ℝ) × ℕ))
    (z : Finset (FussVtx B) → ℚ) : Prop :=
  ∀ S, z S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C ∨ ∃ y : W, S = pf κ C y

open Classical in
/-- The stages of the filtration of the integral top cycles of one frame `(κ, ρ, Fam)` by the clusters: they increase with the label order, the family has a last cluster whose stage is everything, and nothing but 0 is supported before the first cluster. -/
def XFILT {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  -- (i) the stages increase
  (∀ C' C : Finset ((B →₀ ℝ) × ℕ), Fam C' → Fam C → lexLt ρ C' C →
    ∀ z : Finset (FussVtx B) → ℚ, P1HOM.IsTopCyc cs κ m ρ Fam z → (∀ S, ∃ k : ℤ, z S = (k : ℚ)) →
      UpTo κ ρ Fam C' z → UpTo κ ρ Fam C z) ∧
  -- (ii) a last cluster, and the stages exhaust the integral top cycles
  (∃ Cs : Finset ((B →₀ ℝ) × ℕ), Fam Cs ∧ (∀ C, Fam C → C ≠ Cs → lexLt ρ C Cs) ∧
    ∀ z : Finset (FussVtx B) → ℚ, P1HOM.IsTopCyc cs κ m ρ Fam z → (∀ S, ∃ k : ℤ, z S = (k : ℚ)) →
      UpTo κ ρ Fam Cs z) ∧
  -- (iii) no nonzero integral top cycle is supported strictly before the first cluster
  (∀ C0 : Finset ((B →₀ ℝ) × ℕ), Fam C0 → (∀ C, Fam C → ¬ lexLt ρ C C0) →
    ∀ z : Finset (FussVtx B) → ℚ, P1HOM.IsTopCyc cs κ m ρ Fam z → (∀ S, ∃ k : ℤ, z S = (k : ℚ)) →
      (∀ S, z S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C0) → z = 0)

/-- The stages of the filtration of the top homology over `ℤ`, both complexes, irreducible `W`: Theorem 1.4 (second sentence) and Proposition 7.1 (4b), the word "filtration" (monotone, exhaustive, starting at 0). -/
def UNIT_P1FILTX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      XFILT cs χ m ρ (IsCl χ m) ∧ XFILT cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P1FILTX

namespace HXP1FILTXAux

open F1 F16 FUSS P1OF
open HXP1T51BAux.P1MIN3 (cl_sub_labels lexLt_total)

private theorem oneFrame {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {κ : Bicolouring cs}
    {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}
    {family : Finset ((B →₀ ℝ) × ℕ) → Prop}
    (hρ : IsLabOrd cs κ m ρ) (hcluster : ∀ C, family C → IsCl κ m C)
    (hex : ∃ C, family C) : P1FILTX.XFILT cs κ m ρ family := by
  classical
  let clusters := (gammaP κ m).filter family
  have mem_clusters (C : Finset ((B →₀ ℝ) × ℕ)) : C ∈ clusters ↔ family C := by
    simp only [clusters, Finset.mem_filter]
    exact ⟨And.right, fun hC => ⟨(hcluster C hC).1, hC⟩⟩
  obtain ⟨D, hD⟩ := hex
  let key (C : Finset ((B →₀ ℝ) × ℕ)) := (C.image ρ).sort (· ≤ ·)
  obtain ⟨Cs, hCs, hmax⟩ :=
    Finset.exists_max_image clusters key ⟨D, (mem_clusters D).2 hD⟩
  have hCsFamily := (mem_clusters Cs).1 hCs
  have hlast : ∀ C, family C → C ≠ Cs → lexLt ρ C Cs := by
    intro C hC hne
    refine (lexLt_total hρ (cl_sub_labels (hcluster C hC))
      (cl_sub_labels (hcluster Cs hCsFamily)) hne).resolve_right ?_
    intro h
    exact (not_lt_of_ge (hmax C ((mem_clusters C).2 hC))) (List.lex_lt.mp h)
  refine ⟨?_, ⟨Cs, hCsFamily, hlast, ?_⟩, ?_⟩
  · intro C' C hC' _ hlt z _ _ hz S hS
    left
    rcases hz S hS with ⟨A, w, hA, hbefore, he⟩ | ⟨w, he⟩
    · have htrans : lexLt ρ A C := by
        unfold lexLt at hbefore hlt ⊢
        exact List.lex_lt.mpr ((List.lex_lt.mp hbefore).trans (List.lex_lt.mp hlt))
      exact ⟨A, w, hA, htrans, he⟩
    · exact ⟨C', w, hC', hlt, he⟩
  · intro z hz _ S hS
    obtain ⟨C, w, hC, he⟩ := hz.1 S hS
    by_cases heq : C = Cs
    · subst C
      exact Or.inr ⟨w, he⟩
    · exact Or.inl ⟨C, w, hC, hlast C hC heq, he⟩
  · intro C0 _ hfirst z _ _ hz
    funext S
    change z S = 0
    by_contra hS
    obtain ⟨C, _, hC, hbefore, _⟩ := hz S hS
    exact hfirst C hC hbefore

private theorem bothFrames : P1FILTX.UNIT_P1FILTX := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  have hempty : (∅ : Finset ((B →₀ ℝ) × ℕ)) ∈ gammaP χ m :=
    (HXP1T51BAux.face_iff χ).2 (by simp)
  obtain ⟨D, hD, hDpos, _, _⟩ :=
    HXP1T51BAux.firstPositiveLift χ hirr hm hρ' hempty (by simp)
  refine ⟨oneFrame hρ (fun _ hC => hC) ⟨D, hD⟩, oneFrame hρ' ?_ ?_⟩
  · rintro C ⟨A, ⟨hA, _⟩, rfl⟩
    have h := (HXP1T51BAux.halfStep_cluster_iff χ hm (cl_sub_labels hA)).2 hA
    convert h using 2
  · refine ⟨D.image (P1T51B.H χ m), D, ⟨hD, hDpos⟩, ?_⟩
    ext a
    simp only [P1FCP.mem_image_any]

end HXP1FILTXAux

theorem P1FILTX.unitProof_P1FILTX : P1FILTX.UNIT_P1FILTX := by
  exact HXP1FILTXAux.bothFrames
