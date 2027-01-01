/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base058.Basic
public import Library.Base058.BaseApi
public import Library.Base016.Main
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base047.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

namespace DeltaApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Internal lemmas -/

section Aux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem neg_ne_simple (i j : B) : -simpleRoot i ≠ simpleRoot j := by
  classical
  intro h
  have h1 := DFunLike.congr_fun h i
  simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply] at h1
  split_ifs at h1 <;> norm_num at h1

theorem simple_ne_neg (i j : B) : simpleRoot i ≠ -simpleRoot j := by
  classical
  intro h
  have h1 := DFunLike.congr_fun h i
  simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply] at h1
  split_ifs at h1 <;> norm_num at h1

theorem neg_simple_inj {i j : B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  classical
  have h1 := DFunLike.congr_fun h i
  simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply] at h1
  by_contra hij
  rw [if_neg (Ne.symm hij)] at h1
  norm_num at h1

open Classical in
theorem rphi_neg_black [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) : Rphi χ (-simpleRoot i) = simpleRoot i := by
  unfold Rphi
  rw [if_neg, if_pos ⟨i, hi, rfl⟩, neg_neg]
  rintro ⟨j, _, hj⟩
  exact neg_ne_simple i j hj

open Classical in
theorem sphi_pos_black [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) : Sphi χ (simpleRoot i) = -simpleRoot i := by
  unfold Sphi
  rw [if_neg, if_pos ⟨i, hi, Or.inl rfl⟩]
  rintro ⟨j, _, hj⟩
  exact simple_ne_neg i j hj

open Classical in
theorem sphi_neg_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) : Sphi χ (-simpleRoot i) = -simpleRoot i := by
  unfold Sphi
  rw [if_pos ⟨i, hi, rfl⟩]

theorem dact_sigma [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (i : B) :
    dact δ (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) =
      ⟨-simpleRoot (δ i), xv χ (-simpleRoot (δ i))⟩ := by
  have hr : Finsupp.mapDomain δ (-simpleRoot i) = -simpleRoot (δ i) := by
    have := (Finsupp.lmapDomain ℝ ℝ δ).map_neg (simpleRoot i)
    simp only [Finsupp.lmapDomain_apply] at this
    rw [this]
    simp only [simpleRoot, Finsupp.mapDomain_single]
  have hp := (F47.diag_cpf cs χ δ hδM hδc).1 (-simpleRoot i)
  unfold dact
  simp only [CPFVtx.mk.injEq]
  exact ⟨hr, by rw [hp, hr]⟩

end Aux

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/--  (b) holds
for every finite `W`. -/
theorem delta_sigma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) :
    (IsIrreducible M → ∀ i ∈ J0,
      Fx χ (if b then Refl.SR else Refl.S) (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) =
        ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩) ∧
      ∀ δ : Equiv.Perm B, (∀ i i', M (δ i) (δ i') = M i i') → (∀ i, χ.colour (δ i) = χ.colour i) → J0.image δ = J0 →
        (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)).image (dact δ) =
            J0.image (fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) ∧
          ((∀ i ∈ J0, δ i = i) → ∀ i ∈ J0,
            dact δ (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) = ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩) := by
  have hmem : ∀ i ∈ J0, (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := fun i hi =>
    cpf_face_subset_verts cs χ _ (BaseApi.sigma_mem_cpf cs χ J0) (Finset.mem_image_of_mem _ hi)
  refine ⟨fun hirr i hi => ?_, fun δ hδM hδc hδJ => ?_⟩
  · have hL := F44.OptApi.levelsL1_at cs hirr χ
    have hib := hJ0 i hi
    cases b
    · -- white
      change Sx χ _ = _
      rw [F44.sx_eq cs χ _ (hmem i hi)]
      simp only [CPFVtx.mk.injEq]
      refine ⟨sphi_neg_white χ hib, ?_⟩
      rw [if_pos ⟨i, hib, rfl⟩]
    · -- black
      change SRx χ _ = _
      rw [(F44.rx_eq cs χ hL _ (hmem i hi)).2]
      simp only [CPFVtx.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [rphi_neg_black χ hib, sphi_pos_black χ hib]
      · rw [if_pos ⟨i, hib, rfl⟩]
  · have hs := dact_sigma χ δ hδM hδc
    refine ⟨?_, fun hfix i hi => ?_⟩
    · rw [Finset.image_image]
      have : (dact δ ∘ fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) =
          (fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) ∘ δ := by
        funext i
        exact hs i
      rw [this, ← Finset.image_image, hδJ]
    · rw [hs i, hfix i hi]

end Exports

end DeltaApi

end F58
