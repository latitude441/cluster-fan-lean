/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.B94skel
public import Library.Stab.Simples

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The Euler form of the diagram is positive definite with integral values; a simple-minded collection in the interval of the simple objects, each member of which is the image of a shift of a simple object under a product of twists, has no 2-cycle. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NONCYC
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST
universe v u w

section Defs
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] {B : Type w}

/-- all spaces of maps are finite-dimensional -/
def HomFin (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] : Prop := ∀ E F : C, Module.Finite ℂ (E ⟶ F)

/-- the form `⟨e,f⟩ = ∑ e_i f_i - ∑ n(j,i) e_i f_j`; `n i j` = the number of the arrows `i → j` gives `SKEL.eul` -/
def rf [Fintype B] (n : B → B → ℕ) (e f : B → ℤ) : ℤ := ∑ i, e i * f i - ∑ i, ∑ j, (n j i : ℤ) * e i * f j

/-- the Ringel formula for the heart of `S` and the form of `n` (the text of `SKEL.K3c` for a general category) -/
def K3c [Fintype B] (n : B → B → ℕ) (S : B → C) : Prop := ∀ (E F : C) (e f : B → ℤ), Hrt S E → Hrt S F → cls E = ∑ i, e i • cls (S i) → cls F = ∑ i, f i • cls (S i) →
  (Module.finrank ℂ (E ⟶ F) : ℤ) - Module.finrank ℂ (E ⟶ F⟦(1:ℤ)⟧) = rf n e f

/-- no second extensions inside the heart of `S` (the text of `SKEL.K3d` for a general category) -/
def K3d (S : B → C) : Prop := ∀ (F' F F'' N : C) (a : F' ⟶ F) (b : F ⟶ F'') (c : F'' ⟶ F'⟦(1:ℤ)⟧), Triangle.mk a b c ∈ distTriang C → Hrt S F' → Hrt S F → Hrt S F'' → Hrt S N →
  (∀ y : F' ⟶ N⟦(1:ℤ)⟧, ∃ x : F ⟶ N⟦(1:ℤ)⟧, a ≫ x = y) ∧ ∀ y : N ⟶ F''⟦(1:ℤ)⟧, ∃ x : N ⟶ F⟦(1:ℤ)⟧, x ≫ b⟦(1:ℤ)⟧' = y
end Defs

/-- **G1 IN A GENERAL CATEGORY.** `C` is a `ℂ`-linear triangulated category with finite-dimensional spaces of maps, `S` a simple-minded collection with the Ringel formula for a form `rf n` that is at least 1 on each integer vector
that is not 0, and with no second extensions inside its heart. `Y` is a simple-minded collection in the interval of `S`, and each `Y i` is 3-spherical with a perfect pairing. Then `Y` is `Good`: at most one of the four spaces
`Hom(Y i, Y j[1])`, `Hom(Y j, Y i[1])` is not 0, and its dimension is 1. -/
def UNIT_GEN : Prop := ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
  [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (B : Type w) [Fintype B] (n : B → B → ℕ) (S : B → C), SMC S → HomFin C → K3c n S → K3d S → (∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf n x x) →
    ∀ Y : B → C, SMC Y → Itv S Y → (∀ i, Sph3 (Y i)) → (∀ i, Perf (Y i)) → Good Y

/-- **THE UNIT** for `DQ B`, under the standing hypothesis `Dyn` (an orientation of a diagram of type A, D or E).
(1) K9, with no other hypothesis. (2) The simple objects generate: each object is in some `Up S m`; no other hypothesis. (3) From K3 (b): the family of the simple objects is `Good`, so it is a simple-minded collection.
(4) G1 (no 2-cycles) from K3 (b), K3 (c), K3 (d), K4. -/
def UNIT_NONCYC : Prop := ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], SKEL.Dyn B →
  SKEL.K9 B ∧
  (∀ S : B → VIII10C.DG.DQ B, (∀ i, VIII10C.DG.IsSimpleAt i (S i)) → ∀ E, ∃ m, Up S m E) ∧
  (SKEL.K3b B → ∀ S : B → VIII10C.DG.DQ B, (∀ i, VIII10C.DG.IsSimpleAt i (S i)) → Good S) ∧
  (SKEL.K3b B → SKEL.K3c B → SKEL.K3d B → SKEL.K4 B → SKEL.G1 B)
end NONCYC

/-! ## Part 1: the form, K9 -/
namespace NONCYC
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST
universe v u w

section Form
variable {B : Type w} [Fintype B] (n : B → B → ℕ)

theorem rf_add_left (e e' f : B → ℤ) : rf n (e + e') f = rf n e f + rf n e' f := by
  simp only [rf, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring
theorem rf_add_right (e f f' : B → ℤ) : rf n e (f + f') = rf n e f + rf n e f' := by
  simp only [rf, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
theorem rf_sub_left (e e' f : B → ℤ) : rf n (e - e') f = rf n e f - rf n e' f := by
  have := rf_add_left n (e - e') e' f; rw [sub_add_cancel] at this; linarith
theorem rf_sub_right (e f f' : B → ℤ) : rf n e (f - f') = rf n e f - rf n e f' := by
  have := rf_add_right n e (f - f') f'; rw [sub_add_cancel] at this; linarith
theorem rf_zero (f : B → ℤ) : rf n 0 f = 0 := by simp [rf]
end Form

/-- K9 -/
theorem k9 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3)
    [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M) (x : B → ℤ) (hx : x ≠ 0) : 1 ≤ rf (fun i j : B => Fintype.card (i ⟶ j)) x x := by
  let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (x i : ℝ)
  have hv : v ≠ 0 := fun h => hx (funext fun i => by
    have := DFunLike.congr_fun h i
    simpa [v] using this)
  have h1 := F16.Glue.geometricForm_pos cs v hv
  have h2 : F16.CoxeterMatrix.geometricForm M v v = ∑ i, ∑ j, (x i : ℝ) * (x j) * -Real.cos (Real.pi / M i j) := by
    simp only [F16.CoxeterMatrix.geometricForm, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (by simp), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [v]; ring
  have h3 : ∀ i j, -Real.cos (Real.pi / M i j) = (if i = j then 1 else 0) - (((Fintype.card (j ⟶ i)) : ℝ) + (Fintype.card (i ⟶ j))) / 2 := fun i j => by
    have h4 := hQ i j
    have h5 : (((Fintype.card (j ⟶ i)) : ℝ) + (Fintype.card (i ⟶ j))) = if M i j = 3 then 1 else 0 := by
      rw [add_comm]; exact_mod_cast h4
    rw [h5]
    by_cases hij : i = j
    · subst hij; simp
    · rcases hs i j hij with h | h
      · simp [h, hij]
      · simp [h, hij, Real.cos_pi_div_three]
  have h6 : ∑ i, ∑ j, (x i : ℝ) * (x j) * ((Fintype.card (i ⟶ j)) : ℝ) = ∑ i, ∑ j, (x i : ℝ) * (x j) * ((Fintype.card (j ⟶ i)) : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h7 : F16.CoxeterMatrix.geometricForm M v v = (rf (fun i j : B => Fintype.card (i ⟶ j)) x x : ℝ) := by
    rw [h2]
    have h8 : ∀ i j, (x i : ℝ) * (x j) * -Real.cos (Real.pi / M i j) = (if i = j then (x i : ℝ) * x j else 0) - ((x i : ℝ) * (x j) * ((Fintype.card (j ⟶ i)) : ℝ)) / 2 - ((x i : ℝ) * (x j) * ((Fintype.card (i ⟶ j)) : ℝ)) / 2 := fun i j => by
      rw [h3]; split_ifs <;> ring
    simp only [h8, Finset.sum_sub_distrib, ← Finset.sum_div, h6, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h9 : ∑ i, ∑ j, (x i : ℝ) * (x j) * ((Fintype.card (j ⟶ i)) : ℝ) = ∑ i, ∑ j, ((Fintype.card (j ⟶ i)) : ℝ) * (x i : ℝ) * (x j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h9]
    simp only [rf]; push_cast; ring
  rw [h7] at h1
  have : 0 < rf (fun i j : B => Fintype.card (i ⟶ j)) x x := by exact_mod_cast h1
  omega

end NONCYC

/-! ## Part 2: 3-spherical objects and the pairing under functors; step 5 of G1 -/
namespace NONCYC
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST
universe v u w

section Move
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

theorem fr_iso {E F E' F' : C} (a : E ≅ E') (b : F ≅ F') : Module.finrank ℂ (E ⟶ F) = Module.finrank ℂ (E' ⟶ F') := LinearEquiv.finrank_eq (Linear.homCongr ℂ a b)

theorem fr_map (Φ : C ⥤ C) [Φ.Full] [Φ.Faithful] [Φ.Additive] [Φ.Linear ℂ] (E F : C) : Module.finrank ℂ (Φ.obj E ⟶ Φ.obj F) = Module.finrank ℂ (E ⟶ F) :=
  (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Φ.mapLinearMap ℂ (X := E) (Y := F)) ⟨Φ.map_injective, Φ.map_surjective⟩)).symm

theorem sph3_iso {S S' : C} (e : S ≅ S') (h : Sph3 S) : Sph3 S' := fun m => (fr_iso e (shi m e)).symm.trans (h m)

theorem sph3_map (Φ : C ⥤ C) [Φ.Full] [Φ.Faithful] [Φ.Additive] [Φ.Linear ℂ] (hs : ∀ X (n : ℤ), Nonempty (Φ.obj (X⟦n⟧) ≅ (Φ.obj X)⟦n⟧)) {S : C} : Sph3 (Φ.obj S) ↔ Sph3 S :=
  forall_congr' fun m => by
    obtain ⟨e⟩ := hs S m
    rw [fr_iso (Iso.refl _) e.symm, fr_map]

theorem perf_iso {S S' : C} (e : S ≅ S') (h : Perf S) : Perf S' := fun E => by
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · obtain ⟨g, hg⟩ := (h E).1 (e.hom ≫ f) (fun h0 => hf (by rw [← cancel_epi e.hom, h0, comp_zero]))
    refine ⟨g ≫ (shi 3 e).hom, fun h0 => hg ?_⟩
    rw [← cancel_mono (shi 3 e).hom, Category.assoc, Category.assoc, h0, comp_zero, zero_comp]
  · obtain ⟨f, hf⟩ := (h E).2 (g ≫ (shi 3 e).inv) (fun h0 => hg (by rw [← cancel_mono (shi 3 e).inv, h0, zero_comp]))
    refine ⟨e.inv ≫ f, fun h0 => hf ?_⟩
    rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc, h0, zero_comp, comp_zero]

theorem perf_map (Φ : C ⥤ C) [Φ.IsEquivalence] [Φ.Additive] (hs : ∀ X (n : ℤ), Nonempty (Φ.obj (X⟦n⟧) ≅ (Φ.obj X)⟦n⟧)) {S : C} (h : Perf S) : Perf (Φ.obj S) := fun E => by
  let e : Φ.obj (Φ.objPreimage E) ≅ E := Φ.objObjPreimageIso E
  obtain ⟨σ⟩ := hs S 3
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · obtain ⟨f', hf'⟩ := Φ.map_surjective (f ≫ e.inv)
    obtain ⟨g', hg'⟩ := (h _).1 f' (by
      rintro rfl
      rw [Φ.map_zero] at hf'
      exact hf (by rw [← cancel_mono e.inv, ← hf', zero_comp]))
    refine ⟨e.inv ≫ Φ.map g' ≫ σ.hom, fun h0 => hg' (Φ.map_injective ?_)⟩
    rw [Φ.map_comp, hf', Φ.map_zero, ← cancel_mono σ.hom, zero_comp, ← h0]; simp only [Category.assoc]
  · obtain ⟨g', hg'⟩ := Φ.map_surjective (e.hom ≫ g ≫ σ.inv)
    obtain ⟨f', hf'⟩ := (h _).2 g' (by
      rintro rfl
      rw [Φ.map_zero] at hg'
      exact hg (by rw [← cancel_mono σ.inv, ← cancel_epi e.hom, ← hg', zero_comp, comp_zero]))
    refine ⟨Φ.map f' ≫ e.hom, fun h0 => hf' (Φ.map_injective ?_)⟩
    rw [Φ.map_comp, hg', Φ.map_zero, ← Category.assoc, ← Category.assoc, h0, zero_comp]

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem sph3_shift {S : C} (n : ℤ) : Sph3 (S⟦n⟧) ↔ Sph3 S := sph3_map (shiftFunctor C n) fun X m => ⟨(shiftFunctorComm C m n).app X⟩
omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem perf_shift {S : C} (n : ℤ) (h : Perf S) : Perf (S⟦n⟧) := perf_map (shiftFunctor C n) (fun X m => ⟨(shiftFunctorComm C m n).app X⟩) h

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem aut_perf {Θ : C ⥤ C} (h : Aut3 Θ) {S : C} (hS : Perf S) : Perf (Θ.obj S) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  exact perf_map Θ (fun X n => ⟨(Θ.commShiftIso n).app X⟩) hS
omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem aut_sph {Θ : C ⥤ C} (h : Aut3 Θ) {S : C} (hS : Sph3 S) : Sph3 (Θ.obj S) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  exact (sph3_map Θ (fun X n => ⟨(Θ.commShiftIso n).app X⟩)).2 hS
end Move

section Heart
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
variable {B : Type w}

/-- step 5: `Hom(F,T)` and `Hom(F,T[1])` are not both different from 0 -/
theorem not_both [IsTriangulated C] {S : B → C} (hS : SMC S) (hd : K3d S) {T F : C} (hT : Hrt S T) (hF : Hrt S F) (eT : ∀ x : T ⟶ T, ∃ c : ℂ, x = c • 𝟙 T)
    (eF : ∀ x : F⟦(1:ℤ)⟧ ⟶ F⟦(1:ℤ)⟧, ∃ c : ℂ, x = c • 𝟙 _) (hTF : HZ T (F⟦(1:ℤ)⟧)) (hTT : HZ T (T⟦(1:ℤ)⟧)) (hFF : HZ F (F⟦(1:ℤ)⟧)) (g : F ⟶ T) (hg : g ≠ 0) : HZ F (T⟦(1:ℤ)⟧) := by
  obtain ⟨K, I, Q, i, p, δ, j, v, d', H1, H2, hpj, hK, hI, hQ⟩ := m1c2 S hS F T g hF hT
  obtain ⟨e', he'⟩ := (hd K F I Q i p δ H1 hK hF hI hQ).2 d'
  obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ H2 e' (hTF _)
  dsimp at w hw
  obtain ⟨c, hc⟩ := eF (p⟦(1:ℤ)⟧' ≫ w)
  have h1 : e' = c • e' := by
    conv_lhs => rw [hw, ← he', Category.assoc, hc, Linear.comp_smul, Category.comp_id]
  intro z
  by_cases h0 : e' = 0
  · have hd0 : d' = 0 := by rw [← he', h0, zero_comp]
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ H2 (𝟙 Q) (by dsimp; rw [hd0, comp_zero])
    dsimp at s hs
    obtain ⟨c', hc'⟩ := eT (v ≫ s)
    have hjv : j ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ H2
    have hj : j ≠ 0 := fun h => hg (by rw [← hpj, h, comp_zero])
    have h2 : c' • j = 0 := by
      have : j ≫ v ≫ s = c' • j := by rw [hc', Linear.comp_smul, Category.comp_id]
      rw [← this, ← Category.assoc, hjv, zero_comp]
    have h3 : c' = 0 := (smul_eq_zero.1 h2).resolve_right hj
    have h4 : v = 0 := by
      calc v = v ≫ 𝟙 Q := (Category.comp_id _).symm
        _ = (v ≫ s) ≫ v := by rw [hs, Category.assoc]
        _ = 0 := by rw [hc', h3, zero_smul, zero_comp]
    obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ H2 (𝟙 T) (by dsimp; rw [h4, comp_zero])
    dsimp at r hr
    obtain ⟨x, hx⟩ := (hd K F I F i p δ H1 hK hF hI hF).2 (z ≫ r⟦(1:ℤ)⟧')
    calc z = (z ≫ r⟦(1:ℤ)⟧') ≫ j⟦(1:ℤ)⟧' := by rw [Category.assoc, ← Functor.map_comp, ← hr]; exact ((congrArg (z ≫ ·) ((shiftFunctor C (1:ℤ)).map_id T)).trans (Category.comp_id z)).symm
      _ = 0 := by rw [← hx, hFF x, zero_comp, zero_comp]
  · have h2 : c = 1 := by
      by_contra h
      have : (1 - c) • e' = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 this).elim (fun h' => h (sub_eq_zero.1 h').symm) h0
    obtain ⟨u, rfl⟩ := (shiftFunctor C (1:ℤ)).map_surjective w
    have h3 : p ≫ u = 𝟙 F := (shiftFunctor C (1:ℤ)).map_injective (by rw [Functor.map_comp, hc, h2, one_smul]; exact ((shiftFunctor C (1:ℤ)).map_id F).symm)
    obtain ⟨x, hx⟩ := (hd I T Q T j v d' H2 hI hT hQ hT).1 (u ≫ z)
    calc z = p ≫ u ≫ z := by rw [← Category.assoc, h3, Category.id_comp]
      _ = 0 := by rw [← hx, hTT x, comp_zero, comp_zero]

end Heart

end NONCYC

/-! ## Part 3: class vectors, steps 3 and 4, G1 in a general category -/
namespace NONCYC
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST
universe v u w

section Cls
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem cls_add : SIMPLES.IsAddG (cls : C → K0 C) := fun t ht => by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of t.obj₂ - FreeAbelianGroup.of t.obj₁ - FreeAbelianGroup.of t.obj₃) : K0 C) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨t, ht, rfl⟩)
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h
  exact h

variable {B : Type w} [Fintype B]

/-- each object of the heart has a class vector with entries `≥ 0`; the vector is not 0 if the object is not 0 -/
theorem exists_vec {S : B → C} {E : C} (hE : Hrt S E) : ∃ e : B → ℤ, 0 ≤ e ∧ cls E = ∑ i, e i • cls (S i) ∧ (IsZero E ∨ e ≠ 0) := by
  classical
  refine hE.ind (R := fun E => ∃ e : B → ℤ, 0 ≤ e ∧ cls E = ∑ i, e i • cls (S i) ∧ (IsZero E ∨ e ≠ 0)) ?_ ?_ ?_
  · exact fun E h => ⟨0, le_rfl, by simp [SIMPLES.add_zero' cls_add h], .inl h⟩
  · rintro E ⟨i, ⟨a⟩⟩
    refine ⟨Pi.single i 1, Pi.single_nonneg.2 zero_le_one, ?_, .inr fun h => ?_⟩
    · rw [SIMPLES.add_iso cls_add a, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]
    · simpa using congrFun h i
  · rintro A E D ⟨f, g, h, H⟩ ⟨a, ha, hca, hza⟩ ⟨d, hd, hcd, hzd⟩
    refine ⟨a + d, add_nonneg ha hd, ?_, ?_⟩
    · have := cls_add _ H
      dsimp at this
      rw [this, hca, hcd, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
    · by_cases h0 : a + d = 0
      · have h1 : a = 0 := le_antisymm (fun i => by have := congrFun h0 i; have := hd i; simp only [Pi.add_apply, Pi.zero_apply] at *; omega) ha
        have h2 : d = 0 := by rwa [h1, zero_add] at h0
        left
        have hA := hza.resolve_right (not_not.2 h1)
        have hD := hzd.resolve_right (not_not.2 h2)
        exact (HZ.self (Tri.hzL ⟨f, g, h, H⟩ (HZ.src hA) (HZ.src hD)))
      · exact .inr h0
end Cls

section Main
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
variable {B : Type w}

theorem hz_iff (h : HomFin C) {E F : C} : Module.finrank ℂ (E ⟶ F) = 0 ↔ HZ E F := by
  have := h E F
  rw [Module.finrank_zero_iff]
  exact ⟨fun _ f => Subsingleton.elim _ _, fun h => ⟨fun a b => (h a).trans (h b).symm⟩⟩

theorem scalar {E : C} (h : Module.finrank ℂ (E ⟶ E) = 1) (x : E ⟶ E) : ∃ c : ℂ, x = c • 𝟙 E := by
  have h1 : 𝟙 E ≠ 0 := fun h0 => by
    have : Subsingleton (E ⟶ E) := ⟨fun a b => by rw [← Category.comp_id a, ← Category.comp_id b, h0, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at h; exact absurd h (by omega)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 E) h1).1 h x
  exact ⟨c, hc.symm⟩

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Fintype B] {n : B → B → ℕ} {S : B → C}

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem sph_facts {T : C} (h : Sph3 T) : Module.finrank ℂ (T ⟶ T) = 1 ∧ Module.finrank ℂ (T ⟶ T⟦(1:ℤ)⟧) = 0 :=
  ⟨by have := h 0; rwa [fr_iso (Iso.refl T) (sh0 T)] at this, by have := h 1; simpa using this⟩

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
/-- step 3 -/
theorem same_side (hf : HomFin C) (hc : K3c n S) (pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf n x x) {T T' : C} (hT : Hrt S T) (hT' : Hrt S T') (sT : Sph3 T) (sT' : Sph3 T') (h1 : HZ T T') (h2 : HZ T' T) :
    Module.finrank ℂ (T ⟶ T'⟦(1:ℤ)⟧) + Module.finrank ℂ (T' ⟶ T⟦(1:ℤ)⟧) ≤ 1 := by
  obtain ⟨t, ht, ct, -⟩ := exists_vec hT
  obtain ⟨t', ht', ct', -⟩ := exists_vec hT'
  have e1 := hc T T t t hT hT ct ct
  have e2 := hc T' T' t' t' hT' hT' ct' ct'
  have e3 := hc T T' t t' hT hT' ct ct'
  have e4 := hc T' T t' t hT' hT ct' ct
  rw [(sph_facts sT).1, (sph_facts sT).2] at e1
  rw [(sph_facts sT').1, (sph_facts sT').2] at e2
  rw [(hz_iff hf).2 h1] at e3
  rw [(hz_iff hf).2 h2] at e4
  have ht0 : t ≠ 0 := fun h => by rw [h, rf_zero] at e1; norm_num at e1
  have := pos (t + t') (fun h => ht0 (le_antisymm (fun i => by have := congrFun h i; have := ht' i; simp only [Pi.add_apply, Pi.zero_apply] at *; omega) ht))
  rw [rf_add_left, rf_add_right, rf_add_right, ← e1, ← e2, ← e3, ← e4] at this
  push_cast at this; omega

/-- step 4 -/
theorem two_sides (hS : SMC S) (hf : HomFin C) (hc : K3c n S) (hd : K3d S) (pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf n x x) {T F : C} (hT : Hrt S T) (hF : Hrt S F) (sT : Sph3 T) (pT : Perf T) (sF : Sph3 F)
    (h0 : HZ T F) (h1 : HZ T (F⟦(1:ℤ)⟧)) : Module.finrank ℂ (T ⟶ F⟦(1:ℤ)⟧⟦(1:ℤ)⟧) + Module.finrank ℂ (F⟦(1:ℤ)⟧ ⟶ T⟦(1:ℤ)⟧) ≤ 1 := by
  have a1 : Module.finrank ℂ (F⟦(1:ℤ)⟧ ⟶ T⟦(1:ℤ)⟧) = Module.finrank ℂ (F ⟶ T) := fr_map (shiftFunctor C (1:ℤ)) F T
  have a2 : Module.finrank ℂ (T ⟶ F⟦(1:ℤ)⟧⟦(1:ℤ)⟧) = Module.finrank ℂ (F ⟶ T⟦(1:ℤ)⟧) := by
    have := hf T (F⟦(1:ℤ)⟧⟦(1:ℤ)⟧)
    rw [← (perf_dim (by simpa using sT 3) pT).2, fr_iso (shc F (show (1:ℤ) + 1 = 2 by norm_num)) (Iso.refl _)]
    exact (LinearEquiv.finrank_eq (shE'' F T 1 2 3 (by norm_num))).symm
  rw [a1, a2]
  obtain ⟨t, ht, ct, -⟩ := exists_vec hT
  obtain ⟨f, hf', cf, -⟩ := exists_vec hF
  have e1 := hc T T t t hT hT ct ct
  have e2 := hc F F f f hF hF cf cf
  have e3 := hc T F t f hT hF ct cf
  have e4 := hc F T f t hF hT cf ct
  rw [(sph_facts sT).1, (sph_facts sT).2] at e1
  rw [(sph_facts sF).1, (sph_facts sF).2] at e2
  rw [(hz_iff hf).2 h0, (hz_iff hf).2 h1] at e3
  have ht0 : t ≠ 0 := fun h => by rw [h, rf_zero] at e1; norm_num at e1
  have p1 := pos (f + t) (fun h => ht0 (le_antisymm (fun i => by have := congrFun h i; have := hf' i; simp only [Pi.add_apply, Pi.zero_apply] at *; omega) ht))
  have p2 := pos (f - t) (fun h => by
    rw [sub_eq_zero.1 h, ← e1] at e3; norm_num at e3)
  rw [rf_add_left, rf_add_right, rf_add_right, ← e1, ← e2, ← e3, ← e4] at p1
  rw [rf_sub_left, rf_sub_right, rf_sub_right, ← e1, ← e2, ← e3, ← e4] at p2
  have key : Module.finrank ℂ (F ⟶ T) = 0 ∨ Module.finrank ℂ (F ⟶ T⟦(1:ℤ)⟧) = 0 := by
    by_cases hg : HZ F T
    · exact .inl ((hz_iff hf).2 hg)
    · obtain ⟨g, hg⟩ := not_forall.1 hg
      exact .inr ((hz_iff hf).2 (not_both hS hd hT hF (scalar (sph_facts sT).1) (scalar (sph_facts ((sph3_shift 1).2 sF)).1) h1 ((hz_iff hf).1 (sph_facts sT).2) ((hz_iff hf).1 (sph_facts sF).2) g hg))
  push_cast at p1 p2; omega

/-- **G1** in a general category -/
theorem g1 (hS : SMC S) (hf : HomFin C) (hc : K3c n S) (hd : K3d S) (pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf n x x) {Y : B → C} (hY : SMC Y) (hI : Itv S Y) (sY : ∀ i, Sph3 (Y i)) (pY : ∀ i, Perf (Y i)) : Good Y := by
  refine ⟨hY, sY, fun i j hij => ?_⟩
  have mixed : ∀ i j, i ≠ j → Hrt S (Y i) → (∃ F, Hrt S F ∧ Nonempty (Y j ≅ F⟦(1:ℤ)⟧)) → Module.finrank ℂ (Y i ⟶ (Y j)⟦(1:ℤ)⟧) + Module.finrank ℂ (Y j ⟶ (Y i)⟦(1:ℤ)⟧) ≤ 1 := by
    rintro i j hij hi ⟨F, hF, ⟨e⟩⟩
    have h1 : HZ (Y i) (F⟦(1:ℤ)⟧) := (show HZ (Y i) (Y j) from hY.orth i j hij).isoR e.symm
    have h0 : HZ (Y i) F := (show HZ (Y i) ((Y j)⟦(-1:ℤ)⟧) from hY.neg i j (-1) (by norm_num)).isoR (((shiftEquiv C (1:ℤ)).unitIso.app F) ≪≫ shi (-1) e.symm)
    rw [fr_iso (Iso.refl (Y i)) (shi 1 e), fr_iso e (Iso.refl ((Y i)⟦(1:ℤ)⟧))]
    exact two_sides hS hf hc hd pos hi hF (sY i) (pY i) ((sph3_shift 1).1 (sph3_iso e (sY j))) h0 h1
  rcases m5a S Y hS hY hI i with hi | hi <;> rcases m5a S Y hS hY hI j with hj | hj
  · exact same_side hf hc pos hi hj (sY i) (sY j) (hY.orth i j hij) (hY.orth j i hij.symm)
  · exact mixed i j hij hi hj
  · rw [add_comm]; exact mixed j i hij.symm hj hi
  · obtain ⟨F, hF, ⟨a⟩⟩ := hi
    obtain ⟨F', hF', ⟨a'⟩⟩ := hj
    have h1 : HZ F F' := (hz_shift 1).1 ((show HZ (Y i) (Y j) from hY.orth i j hij).iso a.symm a'.symm)
    have h2 : HZ F' F := (hz_shift 1).1 ((show HZ (Y j) (Y i) from hY.orth j i hij.symm).iso a'.symm a.symm)
    have := same_side hf hc pos hF hF' ((sph3_shift 1).1 (sph3_iso a (sY i))) ((sph3_shift 1).1 (sph3_iso a' (sY j))) h1 h2
    rw [fr_iso a (shi 1 a'), fr_iso a' (shi 1 a)]
    rwa [show Module.finrank ℂ (F⟦(1:ℤ)⟧ ⟶ F'⟦(1:ℤ)⟧⟦(1:ℤ)⟧) = _ from fr_map (shiftFunctor C (1:ℤ)) F (F'⟦(1:ℤ)⟧), show Module.finrank ℂ (F'⟦(1:ℤ)⟧ ⟶ F⟦(1:ℤ)⟧⟦(1:ℤ)⟧) = _ from fr_map (shiftFunctor C (1:ℤ)) F' (F⟦(1:ℤ)⟧)]
end Main

end NONCYC

/-! ## Part 4: the simple objects generate `DQ B` -/
namespace NONCYC
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite TauCeti.PathAlgebra SIMPLES

section Gen
attribute [local implicit_reducible] GinzburgQuiver ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

theorem tri_cone {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {h : IsDGAlgebra 𝒜 d} {M N : Mdl h} (g : Cl M N)
    (m1 : FinCoh h (Hof M)) (m2 : KProj h (Hof M)) (n1 : FinCoh h (Hof N)) (n2 : KProj h (Hof N)) :
    Tri (ofM M m1 m2) (ofM N n1 n2) (ofM (cone g) (cone_fin g m1 n1) (kproj_cone g m2 n2)) := by
  obtain ⟨G, hG⟩ := (FinCoh h ⊓ KProj h).ι.map_surjective (X := ofM M m1 m2) (Y := ofM N n1 n2) (Hm g)
  obtain ⟨Z, G2, G3, hT⟩ := distinguished_cocone_triangle G
  have h2 := (FinCoh h ⊓ KProj h).ι.map_distinguished (Triangle.mk G G2 G3) hT
  have e : Z.obj ≅ Hof (cone g) := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h2 (coneTriangle_distinguished g) (Iso.refl _) (Iso.refl _) (by
    show (FinCoh h ⊓ KProj h).ι.map G ≫ 𝟙 _ = 𝟙 _ ≫ Hm g
    rw [hG]; exact (Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨e'⟩ := dq_iso (X := Z) (Y := ofM (cone g) (cone_fin g m1 n1) (kproj_cone g m2 n2)) e
  exact Tri.iso ⟨G, G2, G3, hT⟩ (Iso.refl _) (Iso.refl _) e'.symm

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- the generation step `SIMPLES.gen_step` with a property `R` in place of an additive function -/
theorem genP_step (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {R : DQ Q → Prop} (hx : ∀ A E D, Tri A E D → R A → R D → R E) (hs : ∀ E (n : ℤ), R E → R (E⟦n⟧)) (h0 : ∀ i, R (So Q i)) (m : ℕ)
    (ih : ∀ m' < m, ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m' → R (ofM M m1 m2))
    {E : Mdl (gam Q)} (e1 : FinCoh (gam Q) (Hof E)) (e2 : KProj (gam Q) (Hof E)) (hE0 : Module.finrank ℂ (Coh E) = m) {z : E} (hEz : z ∈ E.grading 0) (hEd : E.differential z = 0)
    (hEn : ∀ y, E.differential y ≠ z) (hEt : ∀ p, 0 < p → ∀ z ∈ E.grading p, E.differential z = 0 → ∃ y, E.differential y = z) : R (ofM E e1 e2) := by
  classical
  have : Module.Finite ℂ (Coh E) := e1
  obtain ⟨i, ⟨z0, hz0, hdz0, hz0n⟩, hi⟩ := exists_sink hQ (U := {i | ∃ z ∈ E.grading 0, E.differential z = 0 ∧ ∀ y, E.differential y ≠ op (ei i) • z}) (by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hc
    have h2 : ∀ j, ∃ y, E.differential y = op (ei j) • z := fun j => by
      have := hc j
      by_contra h3
      push Not at h3
      exact this ⟨z, hEz, hEd, h3⟩
    choose y hy using h2
    refine hEn (∑ j, y j) ?_
    rw [map_sum, Finset.sum_congr rfl fun j _ => hy j, ← Finset.sum_smul, ← Finset.op_sum, ← sum_ei, op_one, one_smul])
  obtain ⟨g, hg⟩ := map_simple i e2 hEt hz0 hdz0 hz0n (fun k b z hz hdz => by
    by_contra h3
    push Not at h3
    exact hi k b ⟨z, hz, hdz, h3⟩)
  obtain ⟨c', y', hy'⟩ := Sm_line i (z := closedHom g z0) (by rw [differential_closedHom, hdz0, map_zero])
  have hc : c' ≠ 0 := by
    rintro rfl
    exact hg y' (by rw [hy', zero_smul, zero_add])
  obtain ⟨-, hlt⟩ := cone_lt g hdz0 hg (fun s hs => by
    obtain ⟨c, y, hy⟩ := Sm_line i hs
    refine ⟨c / c', y - (c / c') • y', ?_⟩
    rw [hy', hy, smul_add, smul_smul, div_mul_cancel₀ _ hc, map_sub, map_smul]; abel)
  have h4 := ih _ (hE0 ▸ hlt) (cone g) (cone_fin g e1 (fin_of_isSm (isSm_Sm i))) (kproj_cone g e2 (kproj_S i)) rfl
  exact hx _ _ _ (tri_cone g e1 e2 (fin_of_isSm (isSm_Sm i)) (kproj_S i)).inv (hs _ _ h4) (h0 i)

theorem genP (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) {R : DQ Q → Prop} (hz : ∀ E, IsZero E → R E) (hx : ∀ A E D, Tri A E D → R A → R D → R E) (hs : ∀ E (n : ℤ), R E → R (E⟦n⟧))
    (h0 : ∀ i, R (So Q i)) (m : ℕ) : ∀ (M : Mdl (gam Q)) (m1 : FinCoh (gam Q) (Hof M)) (m2 : KProj (gam Q) (Hof M)), Module.finrank ℂ (Coh M) = m → R (ofM M m1 m2) := by
  have hi : ∀ E F, (E ≅ F) → R E → R F := fun E F e h => hx _ _ _ (tri_zero_right e (isZero_zero _)) h (hz _ (isZero_zero _))
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M m1 m2 hm
    have : Module.Finite ℂ (Coh M) := m1
    by_cases h1 : Module.finrank ℂ (Coh M) = 0
    · exact hz _ (dq_zero (X := ofM M m1 m2) (isZero_of m2 (acyclic_of_finrank h1)))
    obtain ⟨n, ⟨z, hz, hdz, hzn⟩, htop⟩ := exists_top M m1 h1
    have key : R (ofM (M.shift n) (fin_shift m1 n) (kproj_shift m2 n)) := by
      refine genP_step hQ hx hs h0 m ih (E := M.shift n) (z := z) (fin_shift m1 n) (kproj_shift m2 n) ((finrank_shift M n).trans hm) ?_ ?_ ?_ ?_
      · rw [shift_grading, zero_add]; exact hz
      · exact (shift_differential_apply M n z).trans (by rw [hdz, smul_zero])
      · exact fun y hy => hzn (((n.negOnePow : ℤˣ) : ℤ) • y) ((sgn M n y).symm.trans hy)
      · intro p hp z hz hdz
        rw [shift_grading] at hz
        obtain ⟨y, hy⟩ := htop (p + n) (by omega) z hz (cyc_shift M n z hdz)
        obtain ⟨y', hy'⟩ := bnd_shift M n y
        exact ⟨y', hy'.trans hy⟩
    obtain ⟨e⟩ := dq_iso (X := (ofM M m1 m2)⟦n⟧) (Y := ofM (M.shift n) (fin_shift m1 n) (kproj_shift m2 n)) (((FinCoh (gam Q) ⊓ KProj (gam Q)).ι.commShiftIso n).app (ofM M m1 m2))
    exact hi _ _ (shi (-n) e.symm ≪≫ ((shiftEquiv (DQ Q) n).unitIso.app _).symm) (hs _ (-n) key)
end Gen

/-- the simple objects generate `DQ Q` by triangles and shifts -/
theorem gen_up {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (hQ : ∀ (i : Q) (p : Quiver.Path i i), p.length = 0) (S : Q → DQ Q) (hS : ∀ i, IsSimpleAt i (S i)) (E : DQ Q) : ∃ m, Up S m E := by
  refine genP hQ (R := fun E => ∃ m, Up S m E) (fun E h => ⟨0, .zero h⟩) ?_ ?_ (fun i => ?_) _ E.obj.obj E.property.1 E.property.2 rfl
  · rintro A E D t ⟨a, ha⟩ ⟨d, hd⟩
    exact ⟨min a d, ExtCl.tri t (Up.mono (min_le_left _ _) ha) (Up.mono (min_le_right _ _) hd)⟩
  · rintro E n ⟨a, ha⟩
    exact ⟨a + n, (up_shift n rfl).2 ha⟩
  · obtain ⟨e⟩ := simple_unique (i := i) ⟨fun b => absurd (hQ i b.toPath) (by simp)⟩ (isSimpleAt_So i) (hS i)
    exact ⟨0, ExtCl.iso (up_gen S i) e⟩

end NONCYC

/-! ## Part 5: the unit -/
namespace NONCYC
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST VIII10C.DG
universe v u w

theorem unitProof_GEN : UNIT_GEN.{v, u, w} := by
  intro C _ _ _ _ _ _ _ _ _ B _ n S hS hf hc hd pos Y hY hI sY pY
  exact g1 hS hf hc hd pos hY hI sY pY

section Quiver
variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- **K9** -/
theorem k9_dyn (hB : SKEL.Dyn B) : SKEL.K9 B := by
  obtain ⟨M, W, _, _, cs, -, hs, hQ⟩ := hB
  intro x hx
  have h := k9 cs hs hQ x hx
  unfold rf at h
  exact h

theorem no_circle_dyn (hB : SKEL.Dyn B) (i : B) (p : Quiver.Path i i) : p.length = 0 := by
  obtain ⟨M, W, _, _, cs, -, -, hQ⟩ := hB
  exact SIMPLES.orient_no_circle cs hQ i p

/-- the generation clause of K2 -/
theorem gen_dyn (hB : SKEL.Dyn B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) (E : DQ B) : ∃ m, Up S m E := gen_up (no_circle_dyn hB) S hS E

/-- between two nodes there is at most one arrow, and there is no loop -/
theorem arrows_dyn (hB : SKEL.Dyn B) : (∀ i : B, Fintype.card (i ⟶ i) = 0) ∧ ∀ i j : B, Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) ≤ 1 := by
  obtain ⟨M, W, _, _, cs, -, -, hQ⟩ := hB
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have := hQ i i
    rw [M.diagonal, ite_eq_right (by norm_num)] at this; omega
  · have := hQ i j
    split_ifs at this <;> omega

/-- **the simple objects are `Good`** -/
theorem good_simples (hB : SKEL.Dyn B) (hb : SKEL.K3b B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : Good S := by
  obtain ⟨hf, -, hd⟩ := hb
  have hd := hd S hS
  obtain ⟨l0, l1⟩ := arrows_dyn hB
  have h00 : ∀ i j, Module.finrank ℂ (S i ⟶ S j) = if i = j then 1 else 0 := fun i j => by
    have := hd i j 0
    rwa [ite_eq_left rfl, fr_iso (Iso.refl _) (sh0 (S j))] at this
  refine ⟨⟨fun i j m hm => (hz_iff hf).1 ?_, fun i j hij => (hz_iff hf).1 ?_, fun i => ?_, gen_dyn hB S hS⟩, fun i m => ?_, fun i j hij => ?_⟩
  · rw [hd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [h00, ite_eq_right hij]
  · rw [h00, ite_eq_left rfl]
  · rw [hd]
    by_cases m0 : m = 0
    · subst m0; simp
    by_cases m1 : m = 1
    · subst m1; simpa using l0 i
    by_cases m2 : m = 2
    · subst m2; simpa using l0 i
    by_cases m3 : m = 3
    · subst m3; simp
    simp [m0, m1, m2, m3]
  · rw [hd, hd, ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl]
    exact l1 j i

/-- **G1** for `DQ B` -/
theorem g1_dyn (hB : SKEL.Dyn B) (hb : SKEL.K3b B) (hc : SKEL.K3c B) (hd : SKEL.K3d B) (h4 : SKEL.K4 B) : SKEL.G1 B := by
  intro S hS Y hY hI hT
  have gS := good_simples hB hb S hS
  have key : ∀ i, Sph3 (Y i) ∧ Perf (Y i) := fun i => by
    obtain ⟨Θ, a, m, hΘ, ⟨e⟩⟩ := hT i
    exact ⟨sph3_iso e.symm (aut_sph hΘ.aut ((sph3_shift m).2 (gS.2.1 a))), perf_iso e.symm (aut_perf hΘ.aut (perf_shift m (h4 a _ (hS a))))⟩
  have e0 : ∀ e f : B → ℤ, SKEL.eul e f = rf (fun i j => Fintype.card (i ⟶ j)) e f := fun e f => by unfold SKEL.eul rf; rfl
  have hc' : K3c (fun i j : B => Fintype.card (i ⟶ j)) S := fun E F e f hE hF he hf => by rw [← e0]; exact hc S hS E F hE hF e f he hf
  have hd' : K3d S := by
    have h := hd S hS
    unfold K3d
    with_reducible exact h
  have pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf (fun i j => Fintype.card (i ⟶ j)) x x := fun x hx => by rw [← e0]; exact k9_dyn hB x hx
  exact g1 gS.1 hb.1 hc' hd' pos hY hI (fun i => (key i).1) (fun i => (key i).2)
end Quiver

theorem unitProof_NONCYC : UNIT_NONCYC := by
  intro B _ _ _ _ hB
  exact ⟨k9_dyn hB, gen_dyn hB, good_simples hB, g1_dyn hB⟩
end NONCYC
