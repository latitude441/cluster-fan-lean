/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Twistfun
import all Library.ThirdParty.TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
import all Library.ThirdParty.TauCeti.Algebra.Homology.Curved.Module.Right.Shift

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # An isomorphism of dg algebras gives a triangulated equivalence of the derived categories

HAND PROOF. Let `e : A → A'` be an isomorphism of dg algebras. A right dg module `M` over `A'` is a right dg module `RM M` over `A` with the same complex, where `a` acts as `e(a)`. A map, or a
homotopy, is linear over `A'` exactly if it is linear over `A`. So this is a full and faithful functor of the homotopy categories (`RF`), and it is onto up to isomorphism, because the
restriction along `e⁻¹` and then along `e` is the identity (`Rb`). The shift and the cone have the same complexes, so the functor is triangulated. It keeps the modules with
finite-dimensional cohomology and the acyclic ones, and so, as an equivalence, also the K-projective ones. So it is an equivalence of the derived categories (`RD`).

FIDELITY. `DGE 𝒜 𝒜' d d'` is an isomorphism of algebras that maps degree `p` onto degree `p` and commutes with the differentials. `D h` is the category of `VIII10C.DG`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace RESTR
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat VIII10C.DG MulOpposite SIMPLES TWIST

section Gen
variable {A A' : Type} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A'] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {𝒜' : ℤ → Submodule ℂ A'} [GradedAlgebra 𝒜'] {d : A →ₗ[ℂ] A} {d' : A' →ₗ[ℂ] A'}
  {h : IsDGAlgebra 𝒜 d} {h' : IsDGAlgebra 𝒜' d'}

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

variable (𝒜 d 𝒜' d') in
/-- an isomorphism of dg algebras -/
structure DGE where
  e : A ≃ₐ[ℂ] A'
  deg : ∀ p a, a ∈ 𝒜 p ↔ e a ∈ 𝒜' p
  dm : ∀ a, e (d a) = d' (e a)

/-- the inverse isomorphism -/
def DGE.symm (I : DGE 𝒜 𝒜' d d') : DGE 𝒜' 𝒜 d' d where
  e := I.e.symm
  deg p a := by rw [I.deg, I.e.apply_symm_apply]
  dm a := by rw [I.e.symm_apply_eq, I.dm, I.e.apply_symm_apply]

variable (I : DGE 𝒜 𝒜' d d')

/-- the restriction of a dg module along the isomorphism: `a` acts as `e a` -/
@[implicit_reducible]
noncomputable def RM (M : Mdl h') : Mdl h := by
  letI m : Module Aᵐᵒᵖ M := Module.compHom M (RingHom.op (I.e : A →+* A'))
  have hs : ∀ (a : Aᵐᵒᵖ) (x : M), a • x = op (I.e a.unop) • x := fun _ _ => rfl
  letI : IsScalarTower ℂ Aᵐᵒᵖ M := ⟨fun c a x => by rw [hs, hs, unop_smul, map_smul, op_smul, smul_assoc]⟩
  letI : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece M.grading :=
    ⟨fun {i j a x} ha hx => act_mem M (p := i) (q := j) rfl ((I.deg i a.unop).1 (by simpa using ((InternalGrading.ofDecomposition 𝒜).mem_opposite_piece_iff i a).1 ha)) hx⟩
  exact
    { carrier := M
      grading := M.grading
      differential := M.differential
      isCurvedDGRightModule :=
        { isHomogeneous := M.isCurvedDGRightModule.isHomogeneous
          leibniz := fun {q x} hx a => by
            have h1 := M.isCurvedDGRightModule.leibniz (x := x) hx (I.e a)
            rw [← I.dm] at h1
            exact h1
          sq_eq := fun x => (sq0 M x).trans (zero_smul Aᵐᵒᵖ x).symm } }

/-- the restriction of a linear map -/
def Rl {M N : Mdl h'} (f : M →ₗ[A'ᵐᵒᵖ] N) : RM (h := h) I M →ₗ[Aᵐᵒᵖ] RM (h := h) I N where
  toFun x := f x
  map_add' x y := f.map_add x y
  map_smul' a x := f.map_smul (op (I.e a.unop)) x

/-- a map that is linear for the restricted action is linear -/
def Rl' {M N : Mdl h'} (g : RM (h := h) I M →ₗ[Aᵐᵒᵖ] RM (h := h) I N) : M →ₗ[A'ᵐᵒᵖ] N where
  toFun x := g x
  map_add' x y := g.map_add x y
  map_smul' a x := by
    let G : M → N := fun x => g x
    have h1 : G (op (I.e (I.e.symm a.unop)) • x) = op (I.e (I.e.symm a.unop)) • G x := g.map_smul (op (I.e.symm a.unop)) x
    rw [I.e.apply_symm_apply] at h1
    exact h1

noncomputable def Rc {M N : Mdl h'} (f : Cl M N) : Cl (RM (h := h) I M) (RM (h := h) I N) :=
  closedHomOf (M := RM (h := h) I M) (N := RM (h := h) I N) (Rl I (closedHom f)) (fun p x hx => closedHom_mem f (show x ∈ M.grading p from hx)) fun x => differential_closedHom f x

theorem Rc_apply {M N : Mdl h'} (f : Cl M N) (x : M) : (closedHom (Rc (h := h) I f) x : N) = closedHom f x :=
  LinearMap.congr_fun (closedHom_closedHomOf (M := RM (h := h) I M) (N := RM (h := h) I N) _ _ _) x

noncomputable def Rc' {M N : Mdl h'} (g : Cl (RM (h := h) I M) (RM (h := h) I N)) : Cl M N :=
  closedHomOf (M := M) (N := N) (Rl' I (closedHom g)) (fun p x hx => closedHom_mem g (show x ∈ (RM (h := h) I M).grading p from hx)) fun x => differential_closedHom g x

theorem Rc'_apply {M N : Mdl h'} (g : Cl (RM (h := h) I M) (RM (h := h) I N)) (x : M) : closedHom (Rc' I g) x = (closedHom g x : N) :=
  LinearMap.congr_fun (closedHom_closedHomOf (M := M) (N := N) _ _ _) x

noncomputable def Rk {M N : Mdl h'} (k : Cm M N) : Cm (RM (h := h) I M) (RM (h := h) I N) :=
  ⟨Rl I k.1, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => dgRightModuleCochains.map_mem k (show x ∈ M.grading p from hx))⟩

noncomputable def Rk' {M N : Mdl h'} (k : Cm (RM (h := h) I M) (RM (h := h) I N)) : Cm M N :=
  ⟨Rl' I k.1, dgRightModuleCochains.mem_iff.2 (LinearMap.isHomogeneous_def.2 fun p x hx => dgRightModuleCochains.map_mem k (show x ∈ (RM (h := h) I M).grading p from hx))⟩

theorem Rc_congr {M N : Mdl h'} {f g : Cl M N} : Hm (Rc (h := h) I f) = Hm (Rc (h := h) I g) ↔ Hm f = Hm g := by
  constructor
  · intro e
    obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 e
    refine (quotient_map_eq_iff_exists_homotopy _ _).2 ⟨Rk' I k, fun x => ?_⟩
    exact (congrArg₂ (fun a b : N => a - b) (Rc_apply (h := h) I f x) (Rc_apply (h := h) I g x)).symm.trans (hk x)
  · intro e
    obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 e
    refine (quotient_map_eq_iff_exists_homotopy _ _).2 ⟨Rk I k, fun x => ?_⟩
    exact (congrArg₂ (fun a b : N => a - b) (Rc_apply (h := h) I f x) (Rc_apply (h := h) I g x)).trans (hk x)

theorem Rc_id (M : Mdl h') : Rc (h := h) I (𝟙 _ : Cl M M) = 𝟙 _ := by
  refine closedHom_ext fun x => (Rc_apply I _ x).trans ?_
  exact (LinearMap.congr_fun (closedHom_id M) x).trans (LinearMap.congr_fun (closedHom_id (RM (h := h) I M)) x).symm

theorem Rc_comp {M N P : Mdl h'} (f : Cl M N) (g : Cl N P) : Rc (h := h) I (f ≫ g) = Rc I f ≫ Rc I g := by
  refine closedHom_ext fun x => (Rc_apply I _ x).trans ?_
  have h1 := (Rc_apply (h := h) I g (closedHom (Rc (h := h) I f) x)).trans (congrArg (closedHom g) (Rc_apply (h := h) I f x))
  exact (LinearMap.congr_fun (closedHom_comp f g) x).trans (h1.symm.trans (LinearMap.congr_fun (closedHom_comp (Rc (h := h) I f) (Rc (h := h) I g)) x).symm)

/-- the action on the maps of the homotopy category -/
noncomputable def Rm {E F : Ho h'} (f : E ⟶ F) : Hof (RM (h := h) I E.obj) ⟶ Hof (RM (h := h) I F.obj) := Hm (Rc I (rep' f).choose)

theorem Rm_Hm {M N : Mdl h'} (f : Cl M N) : Rm (h := h) I (E := Hof M) (F := Hof N) (Hm f) = Hm (Rc I f) := (Rc_congr I).2 (rep' (E := Hof M) (F := Hof N) (Hm f)).choose_spec

theorem Rm_id (E : Ho h') : Rm (h := h) I (𝟙 E) = 𝟙 _ := by
  refine (congrArg (Rm I (E := E) (F := E)) (Hm_id E.obj).symm).trans ((Rm_Hm I _).trans ?_)
  rw [Rc_id, Hm_id]

theorem Rm_comp {M N P : Mdl h'} (f : Hof M ⟶ Hof N) (g : Hof N ⟶ Hof P) : Rm (h := h) I (f ≫ g) = Rm I f ≫ Rm I g := by
  obtain ⟨f, rfl⟩ := rep (M := M) (N := N) f
  obtain ⟨g, rfl⟩ := rep (M := N) (N := P) g
  exact (congrArg (Rm I (E := Hof M) (F := Hof P)) (Hm_comp f g).symm).trans ((Rm_Hm I _).trans ((congrArg Hm (Rc_comp I f g)).trans ((Hm_comp _ _).trans (congrArg₂ (· ≫ ·) (Rm_Hm I f) (Rm_Hm I g)).symm)))

theorem Rm_comp' : ∀ {E F G : Ho h'} (f : E ⟶ F) (g : F ⟶ G), Rm (h := h) I (f ≫ g) = Rm I f ≫ Rm I g
  | ⟨_⟩, ⟨_⟩, ⟨_⟩, f, g => Rm_comp I f g

variable (h h') in
/-- the restriction functor on the homotopy categories -/
@[implicit_reducible]
noncomputable def RF : Ho h' ⥤ Ho h where
  obj E := Hof (RM I E.obj)
  map {E F} f := Rm I f
  map_id E := Rm_id I E
  map_comp {E F G} f g := Rm_comp' I f g

theorem RF_map {M N : Mdl h'} (f : Cl M N) : (RF h h' I).map (Hm f) = Hm (Rc I f) := Rm_Hm I f

instance : (RF h h' I).Additive where
  map_add {E F f g} := by
    obtain ⟨f, rfl⟩ := rep (M := E.obj) (N := F.obj) f
    obtain ⟨g, rfl⟩ := rep (M := E.obj) (N := F.obj) g
    have h1 := RF_map (h := h) I (f + g)
    rw [Hm_add] at h1
    refine h1.trans (Eq.trans ?_ (congrArg₂ (· + ·) (RF_map I f) (RF_map I g)).symm)
    refine Eq.trans ?_ (Hm_add _ _)
    congr 1
    refine closedHom_ext fun x => ?_
    rw [closedHom_add, LinearMap.add_apply]
    refine (Rc_apply I _ x).trans ?_
    rw [closedHom_add, LinearMap.add_apply]
    exact (congrArg₂ (fun a b : F.obj => a + b) (Rc_apply (h := h) I f x) (Rc_apply (h := h) I g x)).symm

instance : (RF h h' I).Linear ℂ where
  map_smul {E F} f c := by
    obtain ⟨f, rfl⟩ := rep (M := E.obj) (N := F.obj) f
    have h1 := RF_map (h := h) I (c • f)
    rw [Hm_smul] at h1
    refine h1.trans (Eq.trans ?_ (congrArg (c • ·) (RF_map I f)).symm)
    refine Eq.trans ?_ (Hm_smul _ _)
    congr 1
    refine closedHom_ext fun x => ?_
    rw [closedHom_smul, LinearMap.smul_apply]
    refine (Rc_apply I _ x).trans ?_
    rw [closedHom_smul, LinearMap.smul_apply]
    exact (congrArg (fun a : F.obj => c • a) (Rc_apply (h := h) I f x)).symm

instance : (RF h h' I).Faithful where
  map_injective {E F} f g e := by
    obtain ⟨f, rfl⟩ := rep (M := E.obj) (N := F.obj) f
    obtain ⟨g, rfl⟩ := rep (M := E.obj) (N := F.obj) g
    exact (Rc_congr (h := h) I).1 ((RF_map I f).symm.trans (e.trans (RF_map I g)))

instance : (RF h h' I).Full where
  map_surjective {E F} g := by
    obtain ⟨g, rfl⟩ := rep (M := RM (h := h) I E.obj) (N := RM (h := h) I F.obj) g
    refine ⟨Hm (Rc' I g), (RF_map I _).trans (congrArg Hm (closedHom_ext fun x => ?_))⟩
    exact (Rc_apply (h := h) I _ x).trans (Rc'_apply I g x)

/-- the restriction along the inverse and then along the isomorphism is the identity -/
noncomputable def Rb (M : Mdl h) : Ci (h := h) (RM (h := h) (h' := h') I (RM (h := h') I.symm M)) M :=
  closedIsoOf (M := RM (h := h) (h' := h') I (RM (h := h') I.symm M)) (N := M)
    { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        have key : ∀ y : M, op (I.e.symm (I.e a.unop)) • y = a • y := fun y => by rw [I.e.symm_apply_apply, op_unop]
        exact key x }
    (fun p x => Iff.rfl) fun x => rfl

instance : (RF h h' I).EssSurj where
  mem_essImage E := ⟨Hof (RM (h := h') I.symm E.obj), ⟨(dgClosedToHomotopy ℂ).mapIso (Rb (h' := h') I E.obj)⟩⟩

instance : (RF h h' I).IsEquivalence where

/-- `(M[n])` restricted is `(M restricted)[n]` -/
noncomputable def Rs (M : Mdl h') (n : ℤ) : Ci (h := h) (RM (h := h) (h' := h') I (M.shift n)) ((RM (h := h) (h' := h') I M).shift n) :=
  closedIsoOf (M := RM (h := h) (h' := h') I (M.shift n)) (N := (RM (h := h) (h' := h') I M).shift n) (LinearEquiv.refl Aᵐᵒᵖ (RM (h := h) (h' := h') I M))
    (fun p x => by
      rw [shift_grading]
      show (x : M) ∈ (M.shift n).grading p ↔ (x : M) ∈ M.grading (p + n)
      rw [shift_grading])
    (fun x => by
      rw [shift_differential_apply]
      show n.negOnePow • M.differential x = (M.shift n).differential x
      rw [shift_differential_apply])

theorem Rs_hom (M : Mdl h') (n : ℤ) (x : M) : (closedHom (Rs (h := h) I M n).hom x : M) = x :=
  LinearMap.congr_fun (closedHom_closedIsoOf_hom (M := RM (h := h) (h' := h') I (M.shift n)) (N := (RM (h := h) (h' := h') I M).shift n) (LinearEquiv.refl Aᵐᵒᵖ (RM (h := h) (h' := h') I M)) _ _) x

theorem Rs_nat {M N : Mdl h'} (n : ℤ) (f : Hof M ⟶ Hof N) : Rm (h := h) I ((shiftFunctor (Ho h') n).map f) ≫ Hm (Rs (h := h) I N n).hom = Hm (Rs (h := h) I M n).hom ≫ (shiftFunctor (Ho h) n).map (Rm I f) := by
  obtain ⟨f, rfl⟩ := rep (M := M) (N := N) f
  have h1 : Rm (h := h) I ((shiftFunctor (Ho h') n).map (Hm f)) = Hm (Rc (h := h) I (M := M.shift n) (N := N.shift n) ((closedShiftFunctor n).map f)) := (congrArg (Rm I) (shift_Hm f n)).trans (Rm_Hm (h := h) I (M := M.shift n) (N := N.shift n) _)
  have h2 : (shiftFunctor (Ho h) n).map (Rm (h := h) I (Hm f)) = Hm (M := (RM (h := h) (h' := h') I M).shift n) (N := (RM (h := h) (h' := h') I N).shift n) ((closedShiftFunctor n).map (Rc (h := h) I f)) := (congrArg (shiftFunctor (Ho h) n).map (Rm_Hm I f)).trans (shift_Hm (Rc (h := h) I f) n)
  refine (congrArg (· ≫ Hm (Rs (h := h) I N n).hom) h1).trans (((Hm_comp _ _).symm.trans (Hm_ext fun x => ?_)).trans ((Hm_comp _ _).trans (congrArg (Hm (Rs (h := h) I M n).hom ≫ ·) h2).symm))
  have e1 := LinearMap.congr_fun (closedHom_comp (Rc (h := h) I (M := M.shift n) (N := N.shift n) ((closedShiftFunctor n).map f)) (Rs (h := h) I N n).hom) x
  have e2 := LinearMap.congr_fun (closedHom_comp (Rs (h := h) I M n).hom ((closedShiftFunctor n).map (Rc (h := h) I f))) x
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine (Rs_hom (h := h) I N n _).trans ((Rc_apply (h := h) I (M := M.shift n) (N := N.shift n) _ x).trans ?_)
  refine (LinearMap.congr_fun (closedHom_closedShiftFunctor_map n f) x).trans ?_
  refine Eq.trans ?_ (LinearMap.congr_fun (closedHom_closedShiftFunctor_map n (Rc (h := h) I f)) (closedHom (Rs (h := h) I M n).hom x)).symm
  exact ((Rc_apply (h := h) I f _).trans (congrArg (closedHom f) (Rs_hom (h := h) I M n x))).symm

theorem Rs_nat' (n : ℤ) : ∀ {E F : Ho h'} (f : E ⟶ F), Rm (h := h) I ((shiftFunctor (Ho h') n).map f) ≫ Hm (Rs (h := h) I F.obj n).hom = Hm (Rs (h := h) I E.obj n).hom ≫ (shiftFunctor (Ho h) n).map (Rm I f)
  | ⟨_⟩, ⟨_⟩, f => Rs_nat I n f

variable (h h') in
noncomputable def RsIso (n : ℤ) : shiftFunctor (Ho h') n ⋙ RF h h' I ≅ RF h h' I ⋙ shiftFunctor (Ho h) n :=
  NatIso.ofComponents (fun E => (dgClosedToHomotopy ℂ).mapIso (Rs (h := h) I E.obj n)) fun f => Rs_nat' I n f

theorem RVal_map {M N : Mdl h'} {f : Hof M ⟶ Hof N} {φ : M → N} (hf : Val f φ) : Val (M := RM (h := h) (h' := h') I M) (N := RM (h := h) (h' := h') I N) ((RF h h' I).map f) φ := by
  obtain ⟨f, rfl, hf⟩ := hf
  exact ⟨Rc (h := h) I f, (RF_map I f).symm, fun x => (Rc_apply (h := h) I f x).trans (hf _)⟩

theorem Val_Rs (M : Mdl h') (n : ℤ) : Val (M := RM (h := h) (h' := h') I (M.shift n)) (N := (RM (h := h) (h' := h') I M).shift n) ((RsIso h h' I n).hom.app (Hof M)) (fun x : M => (x : M)) :=
  ⟨(Rs (h := h) I M n).hom, rfl, fun x => Rs_hom I M n x⟩

theorem rshift_zero : RsIso h h' I 0 = Functor.CommShift.isoZero (RF h h' I) ℤ := by
  refine Iso.ext (NatTrans.ext (funext ?_))
  rintro ⟨M⟩
  rw [Functor.CommShift.isoZero_hom_app]
  exact Val.uniq (M := RM (h := h) (h' := h') I (M.shift 0)) (N := (RM (h := h) (h' := h') I M).shift 0) (Val_Rs (h := h) I M 0) (Val.comp (N := RM (h := h) (h' := h') I M) (RVal_map (h := h) I (M := M.shift 0) (N := M) (Val_zero M)) (Val_zero_inv (RM (h := h) (h' := h') I M))) fun _ => rfl

theorem rshift_add (a b : ℤ) : RsIso h h' I (a + b) = Functor.CommShift.isoAdd (RsIso h h' I a) (RsIso h h' I b) := by
  refine Iso.ext (NatTrans.ext (funext ?_))
  intro E
  rw [Functor.CommShift.isoAdd_hom_app]
  have h1 : Vl ((RF h h' I).map ((shiftFunctorAdd (Ho h') a b).hom.app E)) fun x : E.obj => (x : E.obj) := RVal_map (h := h) I (M := E.obj.shift (a + b)) (N := (E.obj.shift a).shift b) (Val_add E.obj a b)
  have h2 : Vl ((RsIso h h' I b).hom.app ((shiftFunctor (Ho h') a).obj E)) fun x : E.obj => (x : E.obj) := Val_Rs (h := h) I (E.obj.shift a) b
  have h3 : Vl ((shiftFunctor (Ho h) b).map ((RsIso h h' I a).hom.app E)) fun x : E.obj => (x : E.obj) := Val.shift (M := RM (h := h) (h' := h') I (E.obj.shift a)) (N := (RM (h := h) (h' := h') I E.obj).shift a) (Val_Rs (h := h) I E.obj a) b
  have h4 : Vl ((shiftFunctorAdd (Ho h) a b).inv.app ((RF h h' I).obj E)) fun x : E.obj => (x : E.obj) := Val_add_inv (RM (h := h) (h' := h') I E.obj) a b
  have h0 : Vl ((RsIso h h' I (a + b)).hom.app E) fun x : E.obj => (x : E.obj) := Val_Rs (h := h) I E.obj (a + b)
  exact Vl.uniq h0 (Vl.comp h1 (Vl.comp h2 (Vl.comp h3 h4))) fun _ => rfl

noncomputable instance : (RF h h' I).CommShift ℤ where
  commShiftIso n := RsIso h h' I n
  commShiftIso_zero := rshift_zero I
  commShiftIso_add := rshift_add I

/-- the restriction of a cone is the cone of the restriction -/
noncomputable def Rcone {M N : Mdl h'} (f : Cl M N) : Ci (h := h) (RM (h := h) (h' := h') I (cone f)) (cone (Rc (h := h) I f)) :=
  closedIsoOf (M := RM (h := h) (h' := h') I (cone f)) (N := cone (Rc (h := h) I f))
    { toFun := fun x : M × N => (x : M × N), invFun := fun x : M × N => (x : M × N), left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (fun p x => by
      rw [cone_grading]
      show x ∈ (cone f).grading p ↔ _
      rw [cone_grading]; exact Iff.rfl)
    (fun x => by
      refine (cone_differential_apply (Rc (h := h) I f) x).trans ?_
      have h1 := cone_differential_apply f (x : M × N)
      refine Eq.trans ?_ h1.symm
      exact Prod.ext rfl (congrArg (fun y : N => y + N.differential (x : M × N).2) (Rc_apply (h := h) I f _)))

theorem Rcone_hom {M N : Mdl h'} (f : Cl M N) (x : M × N) : (closedHom (Rcone (h := h) I f).hom x : M × N) = x :=
  LinearMap.congr_fun (closedHom_closedIsoOf_hom (M := RM (h := h) (h' := h') I (cone f)) (N := cone (Rc (h := h) I f)) _ _ _) x

theorem Val_cone {M N : Mdl h'} (f : Cl M N) : Val (M := RM (h := h) (h' := h') I (cone f)) (N := cone (Rc (h := h) I f)) (Hm (Rcone (h := h) I f).hom) (fun x : M × N => (x : M × N)) := ⟨_, rfl, Rcone_hom I f⟩

theorem Val_in {h : IsDGAlgebra 𝒜 d} {M N : Mdl h} (f : Cl M N) : Val (M := N) (N := cone f) (Hm (coneInclusion f)) (fun x : N => ((0, x) : M × N)) := ⟨_, rfl, fun x => LinearMap.congr_fun (closedHom_coneInclusion f) x⟩

theorem Val_pr {h : IsDGAlgebra 𝒜 d} {M N : Mdl h} (f : Cl M N) : Val (h := h) (M := cone f) (N := M.shift 1) (Hm (M := cone f) (N := M.shift 1) (coneProjection f)) (fun x : M × N => (x.1 : M)) := ⟨_, rfl, fun x => LinearMap.congr_fun (closedHom_coneProjection f) x⟩

/-- the image of a cone triangle is a cone triangle -/
noncomputable def RtriIso {M N : Mdl h'} (f : Cl M N) : (RF h h' I).mapTriangle.obj (coneTriangle f) ≅ coneTriangle (Rc (h := h) I f) := by
  refine Triangle.isoMk _ (coneTriangle (Rc (h := h) I f)) (Iso.refl (Hof (RM (h := h) (h' := h') I M))) (Iso.refl (Hof (RM (h := h) (h' := h') I N))) ((dgClosedToHomotopy ℂ).mapIso (Rcone (h := h) I f)) ?_ ?_ ?_
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp (Hm (Rc (h := h) I f))).symm)
    exact RF_map I f
  · refine Eq.trans ?_ (Category.id_comp (Hm (coneInclusion (Rc (h := h) I f)))).symm
    exact Val.uniq (M := RM (h := h) (h' := h') I N) (N := cone (Rc (h := h) I f)) (Val.comp (M := RM (h := h) (h' := h') I N) (N := RM (h := h) (h' := h') I (cone f)) (P := cone (Rc (h := h) I f)) (RVal_map (h := h) I (M := N) (N := cone f) (Val_in f)) (Val_cone I f)) (Val_in (Rc (h := h) I f)) fun _ => rfl
  · refine (congrArg (_ ≫ ·) ((shiftFunctor (Ho h) (1 : ℤ)).map_id (Hof (RM (h := h) (h' := h') I M)))).trans ((Category.comp_id _).trans ?_)
    show (RF h h' I).map (-(Hm (M := cone f) (N := M.shift 1) (coneProjection f))) ≫ (RsIso h h' I 1).hom.app (Hof M) = Hm (Rcone (h := h) I f).hom ≫ (-(Hm (coneProjection (Rc (h := h) I f))))
    refine (congrArg (· ≫ (RsIso h h' I 1).hom.app (Hof M)) (Functor.map_neg (RF h h' I))).trans ((Preadditive.neg_comp _ _).trans (Eq.trans ?_ (Preadditive.comp_neg _ _).symm))
    refine congrArg (fun t => -t) ?_
    exact Val.uniq (M := RM (h := h) (h' := h') I (cone f)) (N := (RM (h := h) (h' := h') I M).shift 1)
      (Val.comp (M := RM (h := h) (h' := h') I (cone f)) (N := RM (h := h) (h' := h') I (M.shift 1)) (P := (RM (h := h) (h' := h') I M).shift 1) (RVal_map (h := h) I (M := cone f) (N := M.shift 1) (Val_pr f)) (Val_Rs (h := h) I M 1))
      (Val.comp (M := RM (h := h) (h' := h') I (cone f)) (N := cone (Rc (h := h) I f)) (P := (RM (h := h) (h' := h') I M).shift 1) (Val_cone I f) (Val_pr (Rc (h := h) I f))) fun _ => rfl

instance : (RF h h' I).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨M, N, f, ⟨e⟩⟩ := (mem_distTriang_iff_nonempty_iso_coneTriangle T).1 hT
    exact isomorphic_distinguished _ (coneTriangle_distinguished (Rc (h := h) I f)) _ ((RF h h' I).mapTriangle.mapIso e ≪≫ RtriIso I f)

theorem R_acyc {E : Ho h'} (hE : Acyclic h' E) : Acyclic h ((RF h h' I).obj E) := hE

theorem R_fin {E : Ho h'} (hE : FinCoh h' E) : FinCoh h ((RF h h' I).obj E) := hE

theorem R_kproj {E : Ho h'} (hE : KProj h' E) : KProj h ((RF h h' I).obj E) := by
  intro N f hN
  let i : (RF h h' I).obj (Hof (RM (h := h') I.symm N.obj)) ≅ N := (dgClosedToHomotopy ℂ).mapIso (Rb (h' := h') I N.obj)
  obtain ⟨g, hg⟩ := (RF h h' I).map_surjective (f ≫ i.inv)
  have h1 : g = 0 := hE g (R_acyc (h := h') I.symm hN)
  rw [h1, Functor.map_zero] at hg
  rw [← Category.comp_id f, ← i.inv_hom_id, ← Category.assoc, ← hg, zero_comp]

theorem R_mem (E : D h') : (FinCoh h ⊓ KProj h) ((RF h h' I).obj E.obj) := ⟨R_fin I E.property.1, R_kproj I E.property.2⟩

variable (h h') in
/-- the restriction functor on the derived categories -/
noncomputable def RD : D h' ⥤ D h := (FinCoh h ⊓ KProj h).lift ((FinCoh h' ⊓ KProj h').ι ⋙ RF h h' I) (R_mem I)

theorem RD_obj (E : D h') : ((RD h h' I).obj E).obj = (RF h h' I).obj E.obj := rfl

instance : (RD h h' I).Additive where
  map_add {E F f g} := ObjectProperty.hom_ext _ ((RF h h' I).map_add (f := f.hom) (g := g.hom))

instance : (RD h h' I).Linear ℂ where
  map_smul f r := ObjectProperty.hom_ext _ (Functor.map_smul (RF h h' I) r f.hom)

noncomputable instance : (RD h h' I).CommShift ℤ :=
  ObjectProperty.commShiftLift (P := FinCoh h ⊓ KProj h) (F := (FinCoh h' ⊓ KProj h').ι ⋙ RF h h' I) (hF := R_mem I) (A := ℤ)

instance : (RD h h' I).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (P := FinCoh h ⊓ KProj h) (F := (FinCoh h' ⊓ KProj h').ι ⋙ RF h h' I) (hF := R_mem I)

/-- **The equivalence.** An isomorphism of dg algebras gives a `ℂ`-linear triangulated equivalence of the derived categories of the dg modules with finite-dimensional cohomology. -/
instance : (RD h h' I).IsEquivalence where
  faithful := ⟨fun {E F f g} e => ObjectProperty.hom_ext _ ((RF h h' I).map_injective (congrArg (fun t => t.hom) e))⟩
  full := ⟨fun {E F} g => by
    obtain ⟨f, hf⟩ := (RF h h' I).map_surjective g.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun E => ⟨⟨(RF h' h I.symm).obj E.obj, R_mem (h := h') I.symm E⟩, ⟨ObjectProperty.isoMk _ ((dgClosedToHomotopy ℂ).mapIso (Rb (h' := h') I E.obj.obj))⟩⟩⟩

/-- the restriction along the inverse and then along the isomorphism is the identity functor -/
noncomputable def Rnat : RF h' h I.symm ⋙ RF h h' I ≅ 𝟭 (Ho h) :=
  NatIso.ofComponents (fun E => (dgClosedToHomotopy ℂ).mapIso (Rb (h' := h') I E.obj)) fun {E F} f => by
    obtain ⟨g, rfl⟩ := rep' f
    have h0 : Vl (E := E) (F := F) (Hm g) (fun x => closedHom g x) := ⟨g, rfl, fun _ => rfl⟩
    have h1 : Vl ((RF h h' I).map ((RF h' h I.symm).map (Hm g))) (fun x : E.obj => (closedHom g x : F.obj)) := RVal_map (h := h) I (RVal_map (h := h') I.symm h0)
    have h2 : ∀ E : Ho h, Vl (E := (RF h h' I).obj ((RF h' h I.symm).obj E)) (F := E) (Hm (Rb (h' := h') I E.obj).hom) (fun x : E.obj => (x : E.obj)) := fun E =>
      ⟨_, rfl, fun x => LinearMap.congr_fun (closedHom_closedIsoOf_hom (M := RM (h := h) (h' := h') I (RM (h := h') I.symm E.obj)) (N := E.obj) _ _ _) x⟩
    exact Vl.uniq (Vl.comp h1 (h2 F)) (Vl.comp (h2 E) h0) fun _ => rfl

/-- the same on the derived categories -/
noncomputable def RDnat : RD h' h I.symm ⋙ RD h h' I ≅ 𝟭 (D h) :=
  NatIso.ofComponents (fun E => ObjectProperty.isoMk _ ((Rnat (h := h) (h' := h') I).app E.obj)) fun f => ObjectProperty.hom_ext _ ((Rnat (h := h) (h' := h') I).hom.naturality f.hom)

theorem symm_symm : I.symm.symm = I := rfl

noncomputable def RDnat' : RD h h' I ⋙ RD h' h I.symm ≅ 𝟭 (D h') := RDnat (h := h') (h' := h) I.symm

end Gen
end RESTR
