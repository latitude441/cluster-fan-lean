/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Ktwist
public import Library.Stab.Twistfun

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The functor is fully faithful on DQ, by devissage. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
namespace FFDEV
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated KTWIST
open scoped ZeroObject
universe v u

section Gen
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable (Φ : C ⥤ C)

/-- the class of the `E` such that `Φ` is bijective on `Hom(E, F[n])` for all `n` -/
def srcP (F : C) : ObjectProperty C := fun E => ∀ n : ℤ, Bj Φ E (F⟦n⟧)

/-- the class of the `F` such that `Φ` is bijective on `Hom(E, F[n])` for all `n` -/
def tgtP (E : C) : ObjectProperty C := fun F => ∀ n : ℤ, Bj Φ E (F⟦n⟧)

variable {Φ}

theorem bj_zero_src [Φ.Additive] {E F : C} (h : IsZero E) : Bj Φ E F := bj_mk (fun f _ => h.eq_of_src f 0) fun g => ⟨0, (Φ.map_isZero h).eq_of_src _ _⟩

theorem bj_zero_tgt [Φ.Additive] {E F : C} (h : IsZero F) : Bj Φ E F := bj_mk (fun f _ => h.eq_of_tgt f 0) fun g => ⟨0, (Φ.map_isZero h).eq_of_tgt _ _⟩

variable [Φ.CommShift ℤ] [Φ.IsTriangulated]

/-- the five lemma for the maps from a distinguished triangle to a fixed object (`KTWIST.bj_tri` is the other variable) -/
theorem bj_tri_src {F : C} (T : Triangle C) (hT : T ∈ distTriang C) (h1 : Bj Φ T.obj₁ F) (h1' : Bj Φ (T.obj₁⟦(1 : ℤ)⟧) F) (h3 : Bj Φ T.obj₃ F) (h3' : Bj Φ (T.obj₃⟦(-1 : ℤ)⟧) F) : Bj Φ T.obj₂ F := by
  have hM := Φ.map_distinguished _ hT
  refine bj_mk (fun f hf => ?_) (fun y => ?_)
  · have e1 : T.mor₁ ≫ f = 0 := bj_inj h1 _ (by rw [Φ.map_comp, hf, comp_zero])
    obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ T hT f e1
    have e2 : Φ.map T.mor₂ ≫ Φ.map a = 0 := by rw [← Φ.map_comp, ← ha, hf]
    obtain ⟨b, hb⟩ : ∃ b : Φ.obj (T.obj₁⟦(1 : ℤ)⟧) ⟶ Φ.obj F, Φ.map a = Φ.map T.mor₃ ≫ b := Triangle.yoneda_exact₂ _ (Φ.map_distinguished _ (rot_of_distTriang _ hT)) (Φ.map a) e2
    obtain ⟨c, hc⟩ := h1'.2 b
    have e3 : a = T.mor₃ ≫ c := h3.1 (by
      change Φ.map a = Φ.map (T.mor₃ ≫ c)
      rw [Φ.map_comp, show Φ.map c = b from hc, hb])
    rw [ha, e3, ← Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, zero_comp]
  · obtain ⟨c, hc⟩ := h1.2 (Φ.map T.mor₁ ≫ y)
    have hc : Φ.map c = Φ.map T.mor₁ ≫ y := hc
    obtain ⟨u, h0, hu⟩ : ∃ u : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁, u ≫ T.mor₁ = 0 ∧ ∀ c : T.obj₁ ⟶ F, u ≫ c = 0 → ∃ b : T.obj₂ ⟶ F, c = T.mor₁ ≫ b :=
      ⟨T.invRotate.mor₁, comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT), fun c hc => Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) c hc⟩
    have e1 : u ≫ c = 0 := bj_inj h3' _ (by
      rw [Φ.map_comp, hc, ← Category.assoc, ← Φ.map_comp, h0, Φ.map_zero, zero_comp])
    obtain ⟨b, hb⟩ := hu c e1
    have e2 : Φ.map T.mor₁ ≫ (y - Φ.map b) = 0 := by rw [Preadditive.comp_sub, ← hc, hb, Φ.map_comp, sub_self]
    obtain ⟨a, ha⟩ : ∃ a : Φ.obj T.obj₃ ⟶ Φ.obj F, y - Φ.map b = Φ.map T.mor₂ ≫ a := Triangle.yoneda_exact₂ _ hM (y - Φ.map b) e2
    obtain ⟨a', ha'⟩ := h3.2 a
    refine ⟨T.mor₂ ≫ a' + b, ?_⟩
    rw [Φ.map_add, Φ.map_comp, show Φ.map a' = a from ha', ← ha, sub_add_cancel]

instance srcP_iso (F : C) : (srcP Φ F).IsClosedUnderIsomorphisms where
  of_iso e h n := bj_iso e (Iso.refl _) (h n)

instance tgtP_iso (E : C) : (tgtP Φ E).IsClosedUnderIsomorphisms where
  of_iso e h n := bj_iso (Iso.refl _) ((shiftFunctor C n).mapIso e) (h n)

/-- `srcP` is closed under the shifts -/
theorem srcP_shift {E F : C} (h : srcP Φ F E) (a : ℤ) : srcP Φ F (E⟦a⟧) := fun n =>
  bj_shift (-a) (bj_iso ((shiftFunctorCompIsoId C a (-a) (add_neg_cancel a)).app E).symm ((shiftFunctorAdd' C n (-a) (n - a) (by omega)).app F) (h (n - a)))

/-- `tgtP` is closed under the shifts -/
theorem tgtP_shift {E F : C} (h : tgtP Φ E F) (a : ℤ) : tgtP Φ E (F⟦a⟧) := fun n =>
  bj_iso (Iso.refl _) ((shiftFunctorAdd' C a n (a + n) rfl).app F) (h (a + n))

instance srcP_tri (F : C) : (srcP Φ F).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun _ => bj_zero_src (isZero_zero C)⟩
  isStableUnderShiftBy a := ⟨fun _ h => srcP_shift h a⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h1 h3 n => bj_tri_src T hT (h1 n) (srcP_shift h1 1 n) (h3 n) (srcP_shift h3 (-1) n)

instance tgtP_tri (E : C) : (tgtP Φ E).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n => bj_zero_tgt ((shiftFunctor C n).map_isZero (isZero_zero C))⟩
  isStableUnderShiftBy a := ⟨fun _ h => tgtP_shift h a⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h1 h3 n => bj_tri _ (Triangle.shift_distinguished T hT n) (h1 n) (tgtP_shift h1 n 1) (h3 n) (tgtP_shift h3 n (-1))

/-- **DEVISSAGE.** Let `Φ` be a triangulated functor. Let `A`, `B` be classes of objects such that `Φ` is bijective on `Hom(X, Y[n])` for `X` in `A`, `Y` in `B` and all `n`. Then `Φ` is bijective on `Hom(E, F[n])` for all `n`,
if `E` is in each triangulated class that contains `A` and `F` is in each triangulated class that contains `B`. -/
theorem devissage {A B : C → Prop} (h : ∀ X Y, A X → B Y → ∀ n : ℤ, Bj Φ X (Y⟦n⟧)) {E F : C} (hE : ∀ P : ObjectProperty C, P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ X, A X → P X) → P E)
    (hF : ∀ P : ObjectProperty C, P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ Y, B Y → P Y) → P F) (n : ℤ) : Bj Φ E (F⟦n⟧) :=
  hF (tgtP Φ E) inferInstance inferInstance (fun Y hY => hE (srcP Φ Y) inferInstance inferInstance fun X hX => h X Y hX hY) n

/-- the same without the shift -/
theorem devissage_zero {A B : C → Prop} (h : ∀ X Y, A X → B Y → ∀ n : ℤ, Bj Φ X (Y⟦n⟧)) {E F : C} (hE : ∀ P : ObjectProperty C, P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ X, A X → P X) → P E)
    (hF : ∀ P : ObjectProperty C, P.IsClosedUnderIsomorphisms → P.IsTriangulated → (∀ Y, B Y → P Y) → P F) : Bj Φ E F :=
  bj_iso (Iso.refl _) ((shiftFunctorZero C ℤ).app F) (devissage h hE hF 0)

end Gen
end FFDEV
end

section
namespace TWIST
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti VIII10C.DG SIMPLES KTWIST FFDEV

section Quiver
variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- step 7, first devissage: `G` is bijective on the maps `P_j → F[n]` for each `F` in `D` and each node `j` -/
theorem ffp_all (hK : KEYS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) (j : Q) (F : DQ Q) : FFP i j F.obj :=
  hG (tgtP (GI i) (Hof (Pm j))) inferInstance inferInstance (fun k => hK i hi j k) F

/-- the same for a dg module `M` whose class is in `D`, in the form that `BASIS` asks for -/
theorem ffp_mod (hK : KEYS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) (j : Q) (M : Mdl (gam Q)) (hM : (FinCoh (gam Q) ⊓ KProj (gam Q)) (Hof M)) : FFP i j (Hof M) :=
  ffp_all hK hG i hi j ⟨Hof M, hM⟩

/-- step 7 with all shifts: `G` is bijective on the maps `E → F[n]` for `E`, `F` in `D` -/
theorem ffd_shift (hK : KEYS Q) (hC : CELLS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) (E F : DQ Q) (n : ℤ) : Function.Bijective fun f : E.obj ⟶ F.obj⟦n⟧ => (GI i).map f :=
  devissage (Φ := GI i) (A := fun X => ∃ j, X = Hof (Pm j)) (B := fun Y => ∃ k, Y = Hof (Sm k)) (by rintro _ _ ⟨j, rfl⟩ ⟨k, rfl⟩; exact hK i hi j k)
    (fun P h1 h2 h3 => hG P h1 h2 (hC P h1 h2 fun j => h3 _ ⟨j, rfl⟩) E) (fun P h1 h2 h3 => hG P h1 h2 (fun k => h3 _ ⟨k, rfl⟩) F) n

/-- **STEP 7: `G_i` is fully faithful on `D`**, for a node `i` without loop -/
theorem ffd (hK : KEYS Q) (hC : CELLS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) : FFD i := fun E F =>
  bj_iso (Φ := GI i) (Iso.refl _) ((shiftFunctorZero (Ho (gam Q)) ℤ).app F.obj) (ffd_shift hK hC hG i hi E F 0)

/-- step 9 (a) for `D`: with `BASIS`, `β` is onto and its kernel is `M J + dM` for each dg module `M` whose class is in `D` -/
theorem basis_mod (hK : KEYS Q) (hG : GENS Q) (hB : BASIS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) (M : Mdl (gam Q)) (hM : (FinCoh (gam Q) ⊓ KProj (gam Q)) (Hof M)) : BetOnto i M ∧ BetKer i M :=
  hB i hi M (ffp_mod hK hG i hi i M hM)

/-- step 7, all parts -/
theorem unitProof_FFD (hK : KEYS Q) (hC : CELLS Q) (hG : GENS Q) (i : Q) (hi : IsEmpty (i ⟶ i)) : FFD i ∧ ∀ M : Mdl (gam Q), (FinCoh (gam Q) ⊓ KProj (gam Q)) (Hof M) → FFP i i (Hof M) :=
  ⟨ffd hK hC hG i hi, ffp_mod hK hG i hi i⟩

end Quiver
end TWIST
end
