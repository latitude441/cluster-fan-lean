/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabz
public import Library.Stab.Ktwist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Stability conditions, the twist group and its quotient under a triangulated equivalence of two categories

The hand proof is in the comments of `GINZHAT.setup` and, for the charts, here. `Θ` and `Ξ` are homeomorphisms with `Ξ[σ] = [Θσ]` and `Z_Θσ(S'_i) = Z_σ(S_i)`. So `h` is a chart of the
central charge on the second quotient exactly if `h ∘ Ξ` is one on the first. So `Ξ` maps the one atlas onto the other, and it is biholomorphic (`transport`).

FIDELITY. `Cond`, `Quo`, `Br`, `IsTwist`, `dst` are the definitions of `VIII10C.CatStab`, for any triangulated category. `ZChart` and `ZAtlas` are the texts of `STABZ.IsZChart` and
`STABZ.IsZAtlas` with any category in the place of `DQ B`; for `DQ B` they are the same by definition. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace TRANSP
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab KTWIST

universe v u

section Two
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {Φ : C ⥤ D} {Ψ : D ⥤ C}

theorem zero_of [Φ.Additive] [Φ.Faithful] {X : C} (h : IsZero (Φ.obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact Φ.map_injective (by rw [Φ.map_id, Φ.map_zero]; exact h)

/-- a filtration goes to a filtration -/
theorem hnMap [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Faithful] {P : ℝ → C → Prop} {P' : ℝ → D → Prop} (h : ∀ φ E, P φ E → P' φ (Φ.obj E)) {E : C} {l : List (ℝ × C)} (hl : HN P E l) :
    HN P' (Φ.obj E) (l.map fun p => (p.1, Φ.obj p.2)) := by
  induction hl with
  | nil h0 => exact HN.nil (Φ.map_isZero h0)
  | @snoc E' E A l φ f g δ _ hT hA h0 hlt ih =>
    rw [List.map_append]
    refine HN.snoc (Φ.map f) (Φ.map g) (Φ.map δ ≫ (Φ.commShiftIso (1 : ℤ)).hom.app E') ih (Φ.map_distinguished _ hT) (h _ _ hA) (fun hz => h0 (zero_of hz)) ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hlt q hq

/-- the stability condition `(Z ∘ Ψ, Ψ⁻¹ P)` -/
noncomputable def push (Φ : C ⥤ D) (Ψ : D ⥤ C) [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Faithful] [Ψ.Additive] [Ψ.CommShift ℤ] [Ψ.IsTriangulated] [Ψ.Faithful] (e : Ψ ⋙ Φ ≅ 𝟭 D) (e' : Φ ⋙ Ψ ≅ 𝟭 C) (σ : Cond C) : Cond D where
  Z E := σ.Z (Ψ.obj E)
  P φ E := σ.P φ (Ψ.obj E)
  add T hT := σ.add _ (Ψ.map_distinguished T hT)
  iso h i := σ.iso h (Ψ.mapIso i)
  zero h := σ.zero (Ψ.map_isZero h)
  sum h h' := by
    have := preservesBinaryBiproducts_of_preservesBiproducts Ψ
    exact σ.iso (σ.sum h h') (Ψ.mapBiprod _ _).symm
  charge h h0 := σ.charge h fun hz => h0 (zero_of hz)
  shift := fun {φ E} => ⟨fun h => σ.shift.1 (σ.iso h ((Ψ.commShiftIso (1 : ℤ)).app E)), fun h => σ.iso (σ.shift.2 h) ((Ψ.commShiftIso (1 : ℤ)).app E).symm⟩
  hom hlt hE hF f := Ψ.map_injective (by rw [σ.hom hlt hE hF (Ψ.map f), Ψ.map_zero])
  hn E := by
    obtain ⟨l, hl⟩ := σ.hn (Ψ.obj E)
    have h1 := hnMap (Φ := Φ) (P' := fun φ E => σ.P φ (Ψ.obj E)) (fun φ E h => σ.iso h (e'.app E).symm) hl
    generalize hm : l.map (fun p => (p.1, Φ.obj p.2)) = m at h1
    refine ⟨m, ?_⟩
    have i : Φ.obj (Ψ.obj E) ≅ E := e.app E
    cases h1 with
    | nil h0 => exact HN.nil (h0.of_iso i.symm)
    | snoc f g δ a b c d d' =>
      exact HN.snoc (f ≫ i.hom) (i.inv ≫ g) δ a (isomorphic_distinguished _ b _ (Triangle.isoMk _ _ (Iso.refl _) i.symm (Iso.refl _) (by simp) (by simp) (by simp))) c d d'
  supp f hf := by
    obtain ⟨K, hK⟩ := σ.supp (fun E => f (Φ.obj E)) fun T hT => hf _ (Φ.map_distinguished T hT)
    refine ⟨K, fun φ E h => ?_⟩
    have i : f (Φ.obj (Ψ.obj E)) = f E := KTWIST.add_iso hf (e.app E)
    rw [← i]
    exact hK φ _ h

/-- `τ` is the image of `σ` -/
def Car (Φ : C ⥤ D) (σ : Cond C) (τ : Cond D) : Prop := (∀ E, τ.Z (Φ.obj E) = σ.Z E) ∧ ∀ φ E, τ.P φ (Φ.obj E) ↔ σ.P φ E

theorem dst_le [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Faithful] {σ σ' : Cond C} {τ τ' : Cond D} (h : Car Φ σ τ) (h' : Car Φ σ' τ') : dst σ σ' ≤ dst τ τ' := by
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun l => iSup_le fun m => iSup_le fun hl => iSup_le fun hm => ?_
  have h2 := hnMap (Φ := Φ) (fun φ E => (h.2 φ E).2) hl
  have h3 := hnMap (Φ := Φ) (fun φ E => (h'.2 φ E).2) hm
  have ht : ∀ l : List (ℝ × C), top (l.map fun p => (p.1, Φ.obj p.2)) = top l := fun l => by
    unfold top; rw [List.head?_map]; cases l.head? <;> rfl
  have hb : ∀ l : List (ℝ × C), bot (l.map fun p => (p.1, Φ.obj p.2)) = bot l := fun l => by
    unfold bot; rw [List.getLast?_map]; cases l.getLast? <;> rfl
  have hM : ∀ {σ : Cond C} {τ : Cond D}, Car Φ σ τ → ∀ l : List (ℝ × C), mass τ (l.map fun p => (p.1, Φ.obj p.2)) = mass σ l := fun {σ τ} h l => by
    unfold mass; rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ => congrArg (‖·‖) (h.1 p.2))
  rw [← ht l, ← ht m, ← hb l, ← hb m, ← hM h l, ← hM h' m]
  have h4 : ¬ IsZero (Φ.obj E) := fun h5 => hE (zero_of h5)
  exact le_iSup_of_le (Φ.obj E) (le_iSup_of_le h4 (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le h2 (le_iSup_of_le h3 le_rfl)))))

theorem cont_of {f : Cond C → Cond D} (h : ∀ σ τ, dst (f σ) (f τ) ≤ dst σ τ) : Continuous f := by
  refine ⟨fun U hU σ hσ => ?_⟩
  obtain ⟨ε, h1, h2⟩ := hU _ hσ
  exact ⟨ε, h1, fun τ hτ => h2 _ ((h σ τ).trans_lt hτ)⟩

section Push
variable [Φ.Additive] [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Faithful] [Ψ.Additive] [Ψ.CommShift ℤ] [Ψ.IsTriangulated] [Ψ.Faithful] (e : Ψ ⋙ Φ ≅ 𝟭 D) (e' : Φ ⋙ Ψ ≅ 𝟭 C)

theorem car_push (σ : Cond C) : Car Φ σ (push Φ Ψ e e' σ) :=
  ⟨fun E => KTWIST.add_iso σ.add (e'.app E), fun _ E => ⟨fun h => σ.iso h (e'.app E), fun h => σ.iso h (e'.app E).symm⟩⟩

theorem car_back (σ : Cond C) : Car Ψ (push Φ Ψ e e' σ) σ := ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem push_push (σ : Cond C) : push Ψ Φ e' e (push Φ Ψ e e' σ) = σ :=
  KTWIST.Cond.ext' (funext fun E => KTWIST.add_iso σ.add (e'.app E)) (funext fun _ => funext fun E => propext ⟨fun h => σ.iso h (e'.app E), fun h => σ.iso h (e'.app E).symm⟩)

/-- an equivalence gives a homeomorphism of the spaces of the stability conditions -/
noncomputable def homeo : Cond C ≃ₜ Cond D where
  toFun := push Φ Ψ e e'
  invFun := push Ψ Φ e' e
  left_inv := push_push e e'
  right_inv := push_push e' e
  continuous_toFun := cont_of fun σ τ => dst_le (car_back e e' σ) (car_back e e' τ)
  continuous_invFun := cont_of fun σ τ => dst_le (car_back e' e σ) (car_back e' e τ)

end Push

variable [Linear ℂ C] [Linear ℂ D]

/-- a quasi-inverse -/
theorem hinv (G : C ⥤ D) [G.IsEquivalence] [G.Additive] [G.Linear ℂ] [G.CommShift ℤ] [G.IsTriangulated] :
    ∃ Ψ : D ⥤ C, Ψ.IsEquivalence ∧ (∃ _ : Ψ.Additive, Ψ.Linear ℂ) ∧ (∃ _ : Ψ.CommShift ℤ, Ψ.IsTriangulated) ∧ Nonempty (Ψ ⋙ G ≅ 𝟭 D) ∧ Nonempty (G ⋙ Ψ ≅ 𝟭 C) := by
  have h1 : G.asEquivalence.functor.Additive := inferInstanceAs G.Additive
  have h2 : G.asEquivalence.functor.Linear ℂ := inferInstanceAs (G.Linear ℂ)
  letI h3 : G.asEquivalence.functor.CommShift ℤ := inferInstanceAs (G.CommShift ℤ)
  have h4 : G.asEquivalence.functor.IsTriangulated := inferInstanceAs G.IsTriangulated
  letI h5 : G.asEquivalence.inverse.CommShift ℤ := G.asEquivalence.commShiftInverse ℤ
  have h6 : G.asEquivalence.CommShift ℤ := G.asEquivalence.commShift_of_functor ℤ
  have h7 : G.asEquivalence.toAdjunction.CommShift ℤ := h6
  exact ⟨G.asEquivalence.inverse, inferInstance, ⟨inferInstance, inferInstance⟩, ⟨h5, G.asEquivalence.toAdjunction.isTriangulated_rightAdjoint⟩, ⟨G.asEquivalence.counitIso⟩, ⟨G.asEquivalence.unitIso.symm⟩⟩

/-- the conjugate of a spherical twist is a spherical twist -/
theorem conj_twist [Φ.IsEquivalence] [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated] [Ψ.IsEquivalence] [Ψ.Additive] [Ψ.Linear ℂ] [Ψ.CommShift ℤ] [Ψ.IsTriangulated] (e : Ψ ⋙ Φ ≅ 𝟭 D)
    {S : C} {T : C ⥤ C} (h : IsTwist S T) : IsTwist (Φ.obj S) (Ψ ⋙ T ⋙ Φ) := by
  obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, η, h⟩ := h
  refine ⟨inferInstance, ⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩, ⟨fun E => e.inv.app E ≫ Φ.map (η.app (Ψ.obj E)), fun E F f => ?_⟩, fun E => ?_⟩
  · have a1 := e.inv.naturality f
    have a2 := η.naturality (Ψ.map f)
    simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at a1 a2 ⊢
    rw [← Category.assoc, a1, Category.assoc, Category.assoc, ← Φ.map_comp, ← Φ.map_comp, a2]
  obtain ⟨d, b, X, ι, ev, δ, hfin, ⟨hc⟩, hb, hT⟩ := h (Ψ.obj E)
  let c : Φ.obj (Ψ.obj E) ≅ E := e.app E
  let s : ∀ n : ℤ, Φ.obj (S⟦n⟧) ≅ (Φ.obj S)⟦n⟧ := fun n => (Φ.commShiftIso n).app S
  let m : ∀ n : ℤ, (S⟦n⟧ ⟶ Ψ.obj E) ≃ₗ[ℂ] (Φ.obj (S⟦n⟧) ⟶ Φ.obj (Ψ.obj E)) := fun n => LinearEquiv.ofBijective (Φ.mapLinearMap ℂ) ⟨Φ.map_injective, Φ.map_surjective⟩
  have hc' : IsColimit (Cofan.mk (Φ.obj X) fun p => Φ.map (ι p)) := isColimitCofanMkObjOfIsColimit Φ _ _ hc
  refine ⟨d, fun n => (b n).map ((m n).trans (Linear.homCongr ℂ (s n) c)), Φ.obj X, fun p => (s p.1).inv ≫ Φ.map (ι p), Φ.map ev ≫ c.hom, Φ.map δ ≫ (Φ.commShiftIso (1 : ℤ)).hom.app X, hfin, ⟨?_⟩, fun p => ?_, ?_⟩
  · exact Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc hc' fun p => (s p.1).hom ≫ t.inj p)
      (fun t p => by
        change ((s p.1).inv ≫ Φ.map (ι p)) ≫ _ = _
        rw [Category.assoc, show Φ.map (ι p) ≫ _ = _ from Cofan.IsColimit.fac hc' _ p, Iso.inv_hom_id_assoc])
      (fun t m hm => Cofan.IsColimit.hom_ext hc' _ _ fun p => by
        rw [Cofan.IsColimit.fac hc']
        have h1 : ((s p.1).inv ≫ Φ.map (ι p)) ≫ m = t.inj p := hm p
        rw [← h1, Category.assoc, Iso.hom_inv_id_assoc]
        rfl)
  · rw [Module.Basis.map_apply, ← hb]
    simp [Linear.homCongr, m]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.hom) (Φ.map_comp (ι p) ev).symm)
  · refine isomorphic_distinguished _ (Φ.map_distinguished _ hT) _ (Triangle.isoMk _ _ (Iso.refl _) c.symm (Iso.refl _) ?_ ?_ ?_)
    · simp
    · simp [c]
    · simp

variable {s : C → Prop} {s' : D → Prop}

/-- the homeomorphism carries the twist group into the twist group -/
theorem conj_br [Φ.IsEquivalence] [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated] [Ψ.IsEquivalence] [Ψ.Additive] [Ψ.Linear ℂ] [Ψ.CommShift ℤ] [Ψ.IsTriangulated] (e : Ψ ⋙ Φ ≅ 𝟭 D) (e' : Φ ⋙ Ψ ≅ 𝟭 C)
    (hs : ∀ S, s S → s' (Φ.obj S)) {π : Equiv.Perm (Cond C)} (hπ : π ∈ Br s) : (homeo e e').toEquiv.permCongr π ∈ Br s' := by
  have h1 : Br s ≤ (Br s').comap (homeo e e').toEquiv.permCongrHom.toMonoidHom := by
    refine (Subgroup.closure_le _).2 ?_
    rintro π ⟨S, T, hS, hT, hc⟩
    refine Subgroup.subset_closure ⟨Φ.obj S, Ψ ⋙ T ⋙ Φ, hs S hS, conj_twist e hT, fun τ => ?_⟩
    have a1 := hc ((homeo e e').symm τ)
    have a2 := car_push e e' (π ((homeo e e').symm τ))
    have a3 := car_push e' e τ
    exact ⟨fun E => (a2.1 _).trans ((a1.1 _).trans (a3.1 E)), fun φ E => (a2.2 φ _).trans ((a1.2 φ _).trans (a3.2 φ E))⟩
  exact h1 hπ

theorem orb_map (Θ : Cond C ≃ₜ Cond D) (hΘ : ∀ π ∈ Br s, Θ.toEquiv.permCongr π ∈ Br s') {σ τ : Cond C} (h : (MulAction.orbitRel (Br s) (Cond C)) σ τ) : (MulAction.orbitRel (Br s') (Cond D)) (Θ σ) (Θ τ) := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
  refine MulAction.orbitRel_apply.2 ⟨⟨_, hΘ g.1 g.2⟩, ?_⟩
  have h1 : g.1 τ = σ := hg
  show Θ (g.1 (Θ.symm (Θ τ))) = Θ σ
  rw [Θ.symm_apply_apply, h1]

/-- the homeomorphism of the quotients -/
noncomputable def quoHomeo (Θ : Cond C ≃ₜ Cond D) (h : ∀ π ∈ Br s, Θ.toEquiv.permCongr π ∈ Br s') (h' : ∀ π ∈ Br s', Θ.symm.toEquiv.permCongr π ∈ Br s) : Quo s ≃ₜ Quo s' where
  toFun := Quotient.map' Θ fun _ _ => orb_map Θ h
  invFun := Quotient.map' Θ.symm fun _ _ => orb_map Θ.symm h'
  left_inv x := by
    induction x using Quotient.inductionOn'
    exact congrArg Quotient.mk'' (Θ.symm_apply_apply _)
  right_inv x := by
    induction x using Quotient.inductionOn'
    exact congrArg Quotient.mk'' (Θ.apply_symm_apply _)
  continuous_toFun := Θ.continuous.quotient_map' _
  continuous_invFun := Θ.symm.continuous.quotient_map' _

end Two

section Charts
open Topology Filter
open scoped Manifold ContDiff
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear ℂ D]
variable {B : Type} [Fintype B] {s : C → Prop} {s' : D → Prop}

/-- `h` is a chart of the central charge: near each class of its domain it is `[τ] ↦ (Z_τ(S_i))_i` on a local lift. (The text of `STABZ.IsZChart`, for any category.) -/
def ZChart (s : C → Prop) (S : B → C) (h : OpenPartialHomeomorph (Quo s) (B → ℂ)) : Prop :=
  ∀ x ∈ h.source, ∃ σ : Cond C, (Quotient.mk'' σ : Quo s) = x ∧ ∀ᶠ τ in 𝓝 σ, h (Quotient.mk'' τ) = fun i => τ.Z (S i)

/-- the structure whose atlas is the set of the charts of the central charge. (The text of `STABZ.IsZAtlas`, for any category.) -/
def ZAtlas (s : C → Prop) (S : B → C) (c : ChartedSpace (B → ℂ) (Quo s)) : Prop := c.atlas = {h | ZChart s S h}

theorem chart_map (Θ : Cond C ≃ₜ Cond D) (Ξ : Quo s ≃ₜ Quo s') (hΞ : ∀ σ, Ξ (Quotient.mk'' σ) = Quotient.mk'' (Θ σ)) {S : B → C} {S' : B → D} (hZ : ∀ σ i, (Θ σ).Z (S' i) = σ.Z (S i))
    {h : OpenPartialHomeomorph (Quo s') (B → ℂ)} (hh : ZChart s' S' h) : ZChart s S (Ξ.toOpenPartialHomeomorph ≫ₕ h) := by
  intro x hx
  have hx' : Ξ x ∈ h.source := by simpa using hx
  obtain ⟨τ, h1, h2⟩ := hh _ hx'
  refine ⟨Θ.symm τ, Ξ.injective ?_, ?_⟩
  · rw [hΞ, Θ.apply_symm_apply, h1]
  · have h3 : Tendsto Θ (𝓝 (Θ.symm τ)) (𝓝 τ) := by simpa using Θ.continuous.tendsto (Θ.symm τ)
    filter_upwards [h3.eventually h2] with σ h4
    show h (Ξ (Quotient.mk'' σ)) = _
    rw [hΞ, h4]
    exact funext fun i => hZ σ i

/-- **The transport of the structure.** -/
theorem transport [DecidableEq B] (Θ : Cond C ≃ₜ Cond D) (Ξ : Quo s ≃ₜ Quo s') (hΞ : ∀ σ, Ξ (Quotient.mk'' σ) = Quotient.mk'' (Θ σ)) {S : B → C} {S' : B → D} (hZ : ∀ σ i, (Θ σ).Z (S' i) = σ.Z (S i))
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (B → ℂ) Y] (c' : ChartedSpace (B → ℂ) (Quo s')) (hc' : ZAtlas s' S' c')
    (hm : letI := c'; IsManifold 𝓘(ℂ, B → ℂ) ω (Quo s') ∧ Nonempty (Quo s' ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Y)) :
    (∃ c : ChartedSpace (B → ℂ) (Quo s), ZAtlas s S c) ∧ ∀ c : ChartedSpace (B → ℂ) (Quo s), ZAtlas s S c →
      letI := c; IsManifold 𝓘(ℂ, B → ℂ) ω (Quo s) ∧ Nonempty (Quo s ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Y) := by
  refine ⟨⟨{ atlas := {h | ZChart s S h}, chartAt := fun x => Ξ.toOpenPartialHomeomorph ≫ₕ c'.chartAt (Ξ x), mem_chart_source := fun x => by simp, chart_mem_atlas := fun x => ?_ }, rfl⟩, fun c hc => ?_⟩
  · have h0 : c'.chartAt (Ξ x) ∈ c'.atlas := c'.chart_mem_atlas (Ξ x)
    rw [show c'.atlas = _ from hc'] at h0
    exact chart_map Θ Ξ hΞ hZ h0
  · letI := c'
    letI := c
    obtain ⟨h1, ⟨f⟩⟩ := hm
    have H : ∀ h ∈ atlas (B → ℂ) (Quo s), STABZ.LinCh Ξ h := by
      intro h hh x hx
      have hh' : ZChart s S h := by
        have : h ∈ c.atlas := hh
        rw [hc] at this; exact this
      refine ⟨Ξ.symm.toOpenPartialHomeomorph ≫ₕ h, ?_, ContinuousLinearEquiv.refl ℂ _, by simpa using hx, Eventually.of_forall fun y => ?_⟩
      · show _ ∈ c'.atlas
        rw [hc']
        refine chart_map Θ.symm Ξ.symm (fun τ => ?_) (fun τ i => ?_) hh'
        · rw [Ξ.symm_apply_eq, hΞ, Θ.apply_symm_apply]
        · rw [← hZ, Θ.apply_symm_apply]
      · show h y = h (Ξ.symm (Ξ y))
        rw [Ξ.symm_apply_apply]
    exact ⟨STABZ.lin_mfd H, ⟨(STABZ.linDiffeo H).trans f⟩⟩

end Charts
end TRANSP
