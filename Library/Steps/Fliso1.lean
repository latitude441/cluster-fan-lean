/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clorth
public import Library.Steps.Clsol
public import Library.Steps.Clflow
public import Library.Steps.Cldisc
public import Library.Steps.Clrfuniq

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Topology Filter
namespace FLISO1

/-! ### chamber systems -/
section CSdef
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

/-- chamber system: `a` is a basis of `E`, `o` its dual basis, `b` a finite family (zero vectors and repetitions are allowed), `h` a number -/
structure IsCS (a o : J → E) (b : ι → E) (h : ℝ) : Prop where
  indep : LinearIndependent ℝ a
  span : Submodule.span ℝ (Set.range a) = ⊤
  dual : ∀ i j, ⟪a i, o j⟫ = if i = j then 1 else 0
  nonneg : ∀ i j, 0 ≤ ⟪b i, o j⟫
  simple : ∀ j, ∃ i, b i = a j
  sum : ∀ v, ∑ i, ⟪b i, v⟫ • b i = h • v

/-- the open chamber `E_+` -/
def Pc (a : J → E) : Set E := {x | ∀ j, 0 < ⟪a j, x⟫}

open Classical in
/-- real period function of a chamber system -/
structure RPer [CompleteSpace E] (a : J → E) (b : ι → E) (h : ℝ) (p : E → ℝ) : Prop where
  cont : ContinuousOn p (closure (Pc a))
  smooth : ContDiffOn ℝ 2 p (Pc a)
  sys : ∀ x ∈ Pc a, ∀ ξ, fderiv ℝ (gradient p) x ξ = (1 / 2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i => b i ≠ 0), (⟪b i, ξ⟫ / ⟪b i, x⟫ * ⟪b i, gradient p x⟫) • b i
  euler : ∀ x ∈ Pc a, ⟪x, gradient p x⟫ = (h + 2) / 2 * p x

/-- the wall `E^j`, the orthogonal complement of `a_j` -/
noncomputable abbrev Wall (a : J → E) (j : J) : Submodule ℝ E := (ℝ ∙ a j)ᗮ

end CSdef

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ

/-! ### frames, the spaces `Ũ_A` and `U_A` -/
section Frames
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable (A : Type) [Fintype A]

/-- `f = (f_a)` is a frame at the regular point `e`: each `f_a` is a period function near `e`, and each period function near `e` is, near `e`, exactly one linear combination of the `f_a` -/
def IsFr {A : Type} [Fintype A] (f : (B → ℂ) → A → ℂ) (e : Reg cs) : Prop :=
  (∀ a, IsSol cs χ (fun z => f z a) (vc cs e.1)) ∧
  ∀ g, IsSol cs χ g (vc cs e.1) → ∃! c : A → ℂ, g =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, c a * f z a

/-- the pairs `(e, f)`, `f` a frame at `e` -/
def FrPre : Type := {q : Reg cs × ((B → ℂ) → A → ℂ) // IsFr cs χ q.2 q.1}

/-- two frames are equal if they agree near the point -/
instance frSetoid : Setoid (FrPre cs χ A) where
  r q q' := q.1.1 = q'.1.1 ∧ q.1.2 =ᶠ[𝓝 (vc cs q.1.1.1)] q'.1.2
  iseqv := ⟨fun q => ⟨rfl, .rfl⟩, fun {q q'} h => ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩, fun {q q' q''} h h' => ⟨h.1.trans h'.1, h.2.trans (by rw [h.1]; exact h'.2)⟩⟩

/-- `Ũ_A`: the pairs of a regular point and a frame there -/
def UT : Type := Quotient (frSetoid cs χ A)

/-- the point `(e, f)` of `Ũ_A` -/
def mkU {A : Type} [Fintype A] (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : UT cs χ A := Quotient.mk _ ⟨(e, f), h⟩

/-- the neighbourhoods of `(e, f)` are the sets of the `(e', f)` with `e'` near `e` -/
instance : TopologicalSpace (UT cs χ A) where
  IsOpen S := ∀ (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e), mkU cs χ e f h ∈ S → ∀ᶠ e' in 𝓝 e, ∀ h' : IsFr cs χ f e', mkU cs χ e' f h' ∈ S
  isOpen_univ := fun _ _ _ _ => .of_forall fun _ _ => trivial
  isOpen_inter S T hS hT e f h hm := by
    filter_upwards [hS e f h hm.1, hT e f h hm.2] with e' h1 h2 h' using ⟨h1 h', h2 h'⟩
  isOpen_sUnion S hS e f h := by
    rintro ⟨T, hT, hm⟩
    filter_upwards [hS T hT e f h hm] with e' h1 h' using ⟨T, hT, h1 h'⟩

/-- the point `e` of `(e, f)` -/
def UT.pt {A : Type} [Fintype A] : UT cs χ A → Reg cs := Quotient.lift (fun q => q.1.1) fun _ _ h => h.1

/-- the value `f(e)` of `(e, f)` -/
noncomputable def UT.val {A : Type} [Fintype A] : UT cs χ A → A → ℂ := Quotient.lift (fun q => q.1.2 (vc cs q.1.1.1)) fun q q' h => by
  show q.1.2 (vc cs q.1.1.1) = q'.1.2 (vc cs q'.1.1.1)
  rw [← h.1]; exact h.2.self_of_nhds

end Frames

section Act
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

theorem mkU_eq {e e' : Reg cs} {f f' : (B → ℂ) → A → ℂ} {h : IsFr cs χ f e} {h' : IsFr cs χ f' e'} : mkU cs χ e f h = mkU cs χ e' f' h' ↔ e = e' ∧ f =ᶠ[𝓝 (vc cs e.1)] f' :=
  ⟨fun H => Quotient.exact H, fun H => Quotient.sound H⟩

theorem mkU_surj (m : UT cs χ A) : ∃ e f h, m = mkU cs χ e f h := by
  obtain ⟨⟨⟨e, f⟩, h⟩, rfl⟩ := Quotient.exists_rep m
  exact ⟨e, f, h, rfl⟩

/-- `f` is a frame at `e` iff `f ∘ g⁻¹` is a frame at `g e` -/
theorem isFr_act (g : W) {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) : IsFr cs χ (fun z => f (wC cs g⁻¹ z)) (g • e) := by
  have hz : wC cs g⁻¹ (vc cs (g • e).1) = vc cs e.1 := by rw [show (g • e).1 = g • e.1 from rfl, ← wC_vc, wC_inv]
  have hz' : wC cs g (vc cs e.1) = vc cs (g • e).1 := by rw [show (g • e).1 = g • e.1 from rfl, ← wC_vc]
  have t1 : Tendsto (wC cs g⁻¹) (𝓝 (vc cs (g • e).1)) (𝓝 (vc cs e.1)) := by rw [← hz]; exact (wC cs g⁻¹).continuous.tendsto _
  have t2 : Tendsto (wC cs g) (𝓝 (vc cs e.1)) (𝓝 (vc cs (g • e).1)) := by rw [← hz']; exact (wC cs g).continuous.tendsto _
  refine ⟨fun a => sol_act cs χ g⁻¹ (by rw [hz]; exact h.1 a), fun G hG => ?_⟩
  obtain ⟨c, hc, hu⟩ := h.2 (fun z => G (wC cs g z)) (sol_act cs χ g (by rw [hz']; exact hG))
  refine ⟨c, ?_, fun c' hc' => hu c' ?_⟩
  · filter_upwards [t1.eventually hc] with z h1
    rw [wC_inv'] at h1; exact h1
  · filter_upwards [t2.eventually hc'] with z h1
    rw [h1]; simp only [wC_inv]

/-- `g (e, f) = (g e, f ∘ g⁻¹)` -/
noncomputable def UT.act (g : W) : UT cs χ A → UT cs χ A := Quotient.lift (fun q : FrPre cs χ A => mkU cs χ (g • q.1.1) (fun z => q.1.2 (wC cs g⁻¹ z)) (isFr_act cs g q.2)) fun q q' h => by
  obtain ⟨⟨e, f⟩, hf⟩ := q
  obtain ⟨⟨e', f'⟩, hf'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  have h1' : e = e' := h1
  subst h1'
  refine (mkU_eq cs).2 ⟨rfl, ?_⟩
  have hz : wC cs g⁻¹ (vc cs (g • e).1) = vc cs e.1 := by rw [show (g • e).1 = g • e.1 from rfl, ← wC_vc, wC_inv]
  have t1 : Tendsto (wC cs g⁻¹) (𝓝 (vc cs (g • e).1)) (𝓝 (vc cs e.1)) := by rw [← hz]; exact (wC cs g⁻¹).continuous.tendsto _
  exact t1.eventually h2

noncomputable instance : MulAction W (UT cs χ A) where
  smul g m := UT.act cs g m
  one_smul m := by
    obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
    exact (mkU_eq cs).2 ⟨one_smul _ _, .of_forall fun z => by show f (wC cs 1⁻¹ z) = f z; rw [inv_one, wC_one]⟩
  mul_smul g g' m := by
    obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
    exact (mkU_eq cs).2 ⟨mul_smul _ _ _, .of_forall fun z => by show f (wC cs (g * g')⁻¹ z) = f (wC cs g'⁻¹ (wC cs g⁻¹ z)); rw [mul_inv_rev, wC_mul]⟩

theorem pt_smul (g : W) (m : UT cs χ A) : UT.pt cs χ (g • m) = g • UT.pt cs χ m := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl

theorem val_smul (g : W) (m : UT cs χ A) : UT.val cs χ (g • m) = UT.val cs χ m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  show f (wC cs g⁻¹ (vc cs (g • e).1)) = f (vc cs e.1)
  rw [show (g • e).1 = g • e.1 from rfl, ← wC_vc, wC_inv]

theorem oc_eq' {e e' : Reg cs} : oc cs e = oc cs e' ↔ ∃ g : W, g • e' = e := Quotient.eq''

end Act

section UAdef
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (A : Type) [Fintype A]

/-- `U_A = Ũ_A / W`, with the quotient topology -/
noncomputable abbrev UA : Type := MulAction.orbitRel.Quotient W (UT cs χ A)

/-- the class `[e, f]` -/
noncomputable def cl {A : Type} [Fintype A] (m : UT cs χ A) : UA cs χ A := Quotient.mk'' m

/-- the place of `[e, f]` -/
noncomputable def UA.pl {A : Type} [Fintype A] : UA cs χ A → Orb cs := Quotient.lift (fun m => oc cs (UT.pt cs χ m)) fun m m' h => by
  obtain ⟨g, rfl⟩ := h
  exact (oc_eq' cs).2 ⟨g, (pt_smul cs g m').symm⟩

/-- the value of `[e, f]` -/
noncomputable def UA.val {A : Type} [Fintype A] : UA cs χ A → A → ℂ := Quotient.lift (UT.val cs χ) fun m m' h => by
  obtain ⟨g, rfl⟩ := h
  exact val_smul cs g m'

/-- a flat map on the set `N` -/
def IsFlatM {A : Type} [Fintype A] (N : Set (A → ℂ)) (F : (A → ℂ) → UA cs χ A) : Prop := ContinuousOn F N ∧ ∀ w ∈ N, UA.val cs χ (F w) = w

end UAdef

/-! ### continuation, real spaces, families, norms, the start map -/
section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable {A : Type} [Fintype A]

/-- `F` is a continuation along the path `γ` on `[0,1]`: `F s` is a period function near `γ s`, and for `s'` near `s` the functions `F s'` and `F s` are equal near `γ s'` -/
def IsCont (γ : ℝ → Reg cs) (F : ℝ → (B → ℂ) → ℂ) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) 1, IsSol cs χ (F s) (vc cs (γ s).1)) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s' in 𝓝[Set.Icc 0 1] s, F s' =ᶠ[𝓝 (vc cs (γ s').1)] F s

/-- `Φ s`, `0 ≤ s ≤ 1`, is the continuation of the family `Φ 0` along the path `γ` -/
def IsContF (γ : ℝ → Reg cs) (Φ : ℝ → (B → ℂ) → A → ℂ) : Prop := ∀ a, IsCont cs χ γ fun s z => Φ s z a

/-- `T (e, f) = (γ 1, f)`, with `f` continued along the path `γ`, for the path `γ = γ_e` that is given by `path` -/
def IsTr (path : Reg cs → (ℝ → Reg cs) → Prop) (T : UT cs χ A → UT cs χ A) : Prop :=
  ∀ e f h γ, path e γ → ∀ Φ, IsContF cs χ γ Φ → Φ 0 =ᶠ[𝓝 (vc cs e.1)] f → ∃ h', T (mkU cs χ e f h) = mkU cs χ (γ 1) (Φ 1) h'

/-- the functions `p_j`: period functions on `V_+ + iV`, continuous on the closure, with `p_j(ω_j) = c_j` and `p_j(ω_i) = 0` for `i ≠ j` -/
def IsPB (ω : B → B →₀ ℝ) (c : B → ℝ) (p : B → (B → ℂ) → ℂ) : Prop :=
  (∀ j, (∀ z ∈ tube M, IsSol cs χ (p j) z) ∧ ContinuousOn (p j) (closure (tube M))) ∧ ∀ i j, p j (cv (ω i)) = if i = j then (c j : ℂ) else 0

/-- a choice of a real vector space `R e` of period functions near `e`, for each regular `e`: (a) on `V_+ + iV` it is the real span of the `p^O_j`, `p^O_j = p_j` for the colour `true` and `i p_j` for the colour `false`;
(b) continuation along each path maps `R` at the start onto `R` at the end; (c) `f ∘ g⁻¹ ∈ R (g e)` for `f ∈ R e` -/
structure IsRC (p : B → (B → ℂ) → ℂ) (R : Reg cs → Set ((B → ℂ) → ℂ)) : Prop where
  sol : ∀ e, ∀ f ∈ R e, IsSol cs χ f (vc cs e.1)
  germ : ∀ e, ∀ f ∈ R e, ∀ g, f =ᶠ[𝓝 (vc cs e.1)] g → g ∈ R e
  zero : ∀ e, (fun _ => 0) ∈ R e
  lin : ∀ e, ∀ f ∈ R e, ∀ g ∈ R e, ∀ a b : ℝ, (fun z => (a : ℂ) * f z + (b : ℂ) * g z) ∈ R e
  tube : ∀ e, vc cs e.1 ∈ tube M → ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, f =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ i, (c i : ℂ) * ((if χ.colour i = true then 1 else Complex.I) * p i z)
  path : ∀ γ : ℝ → Reg cs, ContinuousOn γ (Set.Icc 0 1) → ∀ F, IsCont cs χ γ F → (F 0 ∈ R (γ 0) ↔ F 1 ∈ R (γ 1))
  act : ∀ (g : W) e, ∀ f ∈ R e, (fun z => f (wC cs g⁻¹ z)) ∈ R (g • e)

/-- the pairs with a real frame: all members are in the real form `R` -/
def ReP {χ : Bicolouring cs} (R : Reg cs → Set ((B → ℂ) → ℂ)) (m : UT cs χ A) : Prop := ∀ (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e), m = mkU cs χ e f h → ∀ a, (fun z => f z a) ∈ R e

/-- a class with a real frame -/
def ReU {χ : Bicolouring cs} (R : Reg cs → Set ((B → ℂ) → ℂ)) (u : UA cs χ A) : Prop := ∃ m, u = cl cs χ m ∧ ReP cs R m

/-- the change of the values by the flow -/
noncomputable def hh (r : ℝ) (w : A → ℂ) : A → ℂ := fun a => ((w a).re : ℂ) + Complex.I * Real.exp (-r) * ((w a).im : ℂ)

/-- `w ↦ e^{-r} Re w + i Im w` -/
noncomputable def hk (r : ℝ) (w : A → ℂ) : A → ℂ := fun a => (Real.exp (-r) : ℂ) * ((w a).re : ℂ) + Complex.I * ((w a).im : ℂ)

/-- `P_r`, `r ∈ ℝ`, is a family of maps of the part `S` of `U_A` into itself, jointly continuous, `P_0 = 1`, that changes the values by `p_r` -/
def IsFam (S : Set (UA cs χ A)) (P : ℝ → UA cs χ A → UA cs χ A) (p : ℝ → (A → ℂ) → A → ℂ) : Prop :=
  (∀ r, Set.MapsTo (P r) S S) ∧ ContinuousOn (fun q : ℝ × UA cs χ A => P q.1 q.2) (Set.univ ×ˢ S) ∧ (∀ u ∈ S, P 0 u = u) ∧ ∀ r, ∀ u ∈ S, UA.val cs χ (P r u) = p r (UA.val cs χ u)

/-- the same for the pairs, on `Ũ_A` -/
def IsFamT (S : Set (UT cs χ A)) (P : ℝ → UT cs χ A → UT cs χ A) (p : ℝ → (A → ℂ) → A → ℂ) : Prop :=
  (∀ r, Set.MapsTo (P r) S S) ∧ ContinuousOn (fun q : ℝ × UT cs χ A => P q.1 q.2) (Set.univ ×ˢ S) ∧ (∀ u ∈ S, P 0 u = u) ∧ ∀ r, ∀ u ∈ S, UT.val cs χ (P r u) = p r (UT.val cs χ u)

/-- `|v|_x = max_{b > 0} |b(v)| / |b(x)|` -/
noncomputable def nm (x v : B → ℂ) : ℝ := ‖fun b : PR cs => pr M b.1 v / pr M b.1 x‖

noncomputable def Ups (x ξ v : B → ℂ) : B → ℂ := ∑ u ∈ PR cs, (pr M u ξ * pr M u v / pr M u x) • cv u

/-- `J` is the map `j_x`: `∂_{j_x v} f = conj (∂_v f)` at `x = e` for all `f ∈ R e` -/
def IsJ (R : Reg cs → Set ((B → ℂ) → ℂ)) (e : Reg cs) (J : (B → ℂ) → B → ℂ) : Prop :=
  ∀ f ∈ R e, ∀ v, fderiv ℂ f (vc cs e.1) (J v) = starRingEnd ℂ (fderiv ℂ f (vc cs e.1) v)

/-- the length of the path for the norms `|·|_x` -/
noncomputable def len (γ : ℝ → B → ℂ) : ℝ := ∫ s in (0 : ℝ)..1, nm cs (γ s) (derivWithin γ (Set.Icc 0 1) s)

/-- the half space `Re w_a > 0` for all `a` -/
def Hs (A : Type) : Set (A → ℂ) := {w | ∀ a, 0 < (w a).re}

/-- the functions `p^O_j`: `p_j` for the colour `true`, `i p_j` for the colour `false` -/
noncomputable def pO (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) : (B → ℂ) → B → ℂ := fun z j => (if χ.colour j = true then 1 else Complex.I) * p j z

/-- `G` is flat on the half space, and `G(w) = [e^{-iε} x, p^O]` at `w = p^O(e^{-iε} x)`, for `x ∈ V_+` and `0 < ε < π / L` -/
def IsBase (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (G : (B → ℂ) → UA cs χ B) : Prop :=
  IsFlatM cs χ (Hs B) G ∧ ∀ (x : B →₀ ℝ) (ε : ℝ) (e : Reg cs), (∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) x) → 0 < ε → ε < Real.pi / ((χ.order : ℝ) + 2) → vc cs e.1 = Complex.exp (-(ε : ℂ) * Complex.I) • cv x →
    ∃ h, G (pO cs χ p (vc cs e.1)) = cl cs χ (mkU cs χ e (pO cs χ p) h)

end Defs

/-! ### the clauses -/
section Clauses

section CSc
open scoped RealInnerProductSpace
/-- Definition VI.4, Lemma VI.5, Lemma VI.6, Lemma VI.7 for one chamber system with the number `h` -/
def ClCS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (J ι : Type) [Fintype J] [DecidableEq J] [Fintype ι] (a o : J → E) (b : ι → E) (h : ℝ) : Prop :=
  -- the text of the definition: the members of the family
  (∀ i, (b i = ∑ j, ⟪b i, o j⟫ • a j) ∧ ∀ x ∈ Pc a, b i ≠ 0 → 0 < ⟪b i, x⟫) ∧
  -- the text of the definition: each wall is a chamber system with the same `h`; its open and its closed chamber
  (∀ j, IsCS (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k)) (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (o k)) (fun i => (Wall a j).orthogonalProjectionOnto (b i)) h ∧
    (∀ k, k ≠ j → ((Wall a j).orthogonalProjectionOnto (o k) : E) = o k) ∧
    ∀ y : Wall a j, (y ∈ Pc (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k)) ↔ ∀ k, k ≠ j → 0 < ⟪a k, (y : E)⟫) ∧
      (y ∈ closure (Pc (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k))) ↔ (y : E) ∈ closure (Pc a))) ∧
  -- facet (1)
  (0 < h → ∀ p, RPer a b h p →
    (∀ x ∈ Pc a, ∀ u ∈ closure (Pc a), ‖gradient p x‖ ≤ ‖gradient p (x + u)‖) ∧
    (∀ r : ℝ, ∃ K : ℝ, ∀ x ∈ Pc a, ‖x‖ ≤ r → ‖gradient p x‖ ≤ K) ∧
    (∀ s : ℝ, 0 < s → (∀ x ∈ Pc a, gradient p (s • x) = s ^ (h / 2) • gradient p x) ∧ ∀ x ∈ closure (Pc a), p (s • x) = s ^ ((h + 2) / 2) * p x) ∧
    p 0 = 0 ∧ ((∃ x ∈ Pc a, gradient p x = 0) → ∀ x ∈ closure (Pc a), p x = 0)) ∧
  -- facet (2)
  (0 < h → ∀ p, RPer a b h p → ∀ j,
    RPer (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k)) (fun i => (Wall a j).orthogonalProjectionOnto (b i)) h (fun y : Wall a j => p (y : E)) ∧
    ∀ y : Wall a j, (∀ k, k ≠ j → 0 < ⟪a k, (y : E)⟫) → Tendsto (gradient p) (𝓝[Pc a] (y : E)) (𝓝 ((gradient (fun y : Wall a j => p (y : E)) y : Wall a j) : E))) ∧
  -- sign (1), (2), (3), (4)
  (3 ≤ h → ∀ p, RPer a b h p →
    ((∀ j, p (o j) ≤ 0) → ∀ x ∈ closure (Pc a), p x ≤ 0) ∧
    (∀ q, RPer a b h q → (∀ j, p (o j) = q (o j)) → ∀ x ∈ closure (Pc a), p x = q x) ∧
    ((∀ x ∈ closure (Pc a), 0 ≤ p x) → ∀ z ∈ closure (Pc a), p z = 0 → ∀ k, 0 < ⟪a k, z⟫ → p (o k) = 0) ∧
    ∀ j, 0 < p (o j) → (∀ i, i ≠ j → p (o i) = 0) → ∀ x ∈ closure (Pc a), (⟪a j, x⟫ = 0 → p x = 0) ∧ (⟪a j, x⟫ ≠ 0 → 0 < p x)) ∧
  -- orth
  (3 ≤ h → ∀ p : J → E → ℝ, (∀ j, RPer a b h (p j)) → (∀ j, 0 < p j (o j)) → (∀ i j, i ≠ j → p j (o i) = 0) →
    ∃ Q : closure (Pc a) ≃ₜ {y : J → ℝ // ∀ j, 0 ≤ y j}, ∀ x j, (Q x).1 j = p j x.1)
end CSc

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

open scoped RealInnerProductSpace in
/-- the text of Definition VI.4: `V` with the simple roots, the weights and the positive roots (of the length `√2`) is a chamber system with `E_+ = V_+`; the number is the Coxeter number, and it is at least 3 for `n ≥ 2` -/
def ClV : Prop :=
  ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → (2 ≤ Fintype.card B → 3 ≤ χ.order) ∧
    (∃ φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B, ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y) ∧
    ∀ φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B, (∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y) →
      IsCS (fun j => √2 • φ (simpleRoot j)) (fun j => (√2)⁻¹ • φ (ω j)) (fun u : PL cs => √2 • φ u.1.1) (χ.order : ℝ) ∧
      ∀ x, φ x ∈ Pc (fun j => √2 • φ (simpleRoot j)) ↔ ∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) x

/-- Lemma VI.2 (4) -/
def ClSol4 : Prop :=
  ∀ χ : Bicolouring cs,
  (∀ γ : ℝ → Reg cs, ContinuousOn γ (Set.Icc 0 1) → ∀ f, IsSol cs χ f (vc cs (γ 0).1) → ∃ F, IsCont cs χ γ F ∧ F 0 =ᶠ[𝓝 (vc cs (γ 0).1)] f ∧
    ∀ F', IsCont cs χ γ F' → F' 0 =ᶠ[𝓝 (vc cs (γ 0).1)] f → ∀ s ∈ Set.Icc (0 : ℝ) 1, F' s =ᶠ[𝓝 (vc cs (γ s).1)] F s) ∧
  (∀ (g : W) (e : Reg cs) f, IsSol cs χ f (vc cs (g • e).1) → IsSol cs χ (fun z => f (wC cs g z)) (vc cs e.1)) ∧
  (∀ e : Reg cs, ∃ e' : Reg cs, (vc cs e'.1 = fun i => starRingEnd ℂ (vc cs e.1 i)) ∧ ∀ f, IsSol cs χ f (vc cs e.1) → IsSol cs χ (fun z => starRingEnd ℂ (f fun i => starRingEnd ℂ (z i))) (vc cs e'.1)) ∧
  ∀ (z : ℂ) (e : Reg cs) f, IsSol cs χ f (vc cs e.1) → ∃ γ : ℝ → Reg cs, Continuous γ ∧ (∀ s : ℝ, vc cs (γ s).1 = Complex.exp (z * s) • vc cs e.1) ∧
    ∀ F, IsCont cs χ γ F → F 0 =ᶠ[𝓝 (vc cs e.1)] f → F 1 (vc cs (γ 1).1) = Complex.exp (((χ.order : ℂ) + 2) * z / 2) * f (vc cs e.1)

/-- Proposition VI.8, last sentence -/
def ClEdge : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ c : B → ℝ, (∀ j, 0 < c j) → (∀ χ : Bicolouring cs, ∃ p, IsPB cs χ ω c p) ∧
    ∀ (χ χ' : Bicolouring cs) p p', IsPB cs χ ω c p → IsPB cs χ' ω c p' → ∀ j, Set.EqOn (p j) (p' j) (closure (tube M))

/-- Lemma VI.12 -/
def ClUniq (χ : Bicolouring cs) (A : Type) [Fintype A] : Prop :=
  -- (1)
  (T2Space (UT cs χ A) ∧ T2Space (UA cs χ A) ∧ IsCoveringMap (cl cs χ (A := A)) ∧ IsCoveringMap (UA.pl cs χ (A := A)) ∧ IsLocalHomeomorph (UT.val cs χ (A := A)) ∧ IsLocalHomeomorph (UA.val cs χ (A := A))) ∧
  IsCoveringMap (UT.pt cs χ (A := A)) ∧
  (∀ (N : Set (A → ℂ)) F, IsOpen N → IsFlatM cs χ N F → ∀ w₀ ∈ N, ∀ e₀ f h, F w₀ = cl cs χ (mkU cs χ e₀ f h) →
    ∃ x : (A → ℂ) → Reg cs, x w₀ = e₀ ∧ (∀ᶠ w in 𝓝 w₀, ContinuousAt x w ∧ (∃ h', F w = cl cs χ (mkU cs χ (x w) f h')) ∧ UA.pl cs χ (F w) = oc cs (x w) ∧ f (vc cs (x w).1) = w) ∧ ∀ᶠ e in 𝓝 e₀, x (f (vc cs e.1)) = e) ∧
  -- (2)
  (∀ (N : Type) [TopologicalSpace N] [ConnectedSpace N],
    (∀ F F' : N → UA cs χ A, Continuous F → Continuous F' → (∀ n, UA.val cs χ (F n) = UA.val cs χ (F' n)) → (∃ n, F n = F' n) → F = F') ∧
    (∀ F : N → UA cs χ A, Continuous F → (∀ n n', UA.val cs χ (F n) = UA.val cs χ (F n')) → ∀ n n', F n = F n') ∧
    (∀ F F' : N → UT cs χ A, Continuous F → Continuous F' → (∀ n, UT.val cs χ (F n) = UT.val cs χ (F' n)) → (∃ n, F n = F' n) → F = F') ∧
    ∀ F : N → UT cs χ A, Continuous F → (∀ n n', UT.val cs χ (F n) = UT.val cs χ (F n')) → ∀ n n', F n = F n') ∧
  -- (3)
  ∀ (U' : Set (UA cs χ A)) (J : Set ℝ) (P : ℝ → UA cs χ A → UA cs χ A) (p : ℝ → (A → ℂ) → A → ℂ) (r₀ : ℝ), IsClopen U' → J.OrdConnected → (∀ r ∈ J, Set.MapsTo (P r) U' U') →
    ContinuousOn (fun q : ℝ × UA cs χ A => P q.1 q.2) (J ×ˢ U') → (∀ r ∈ J, ∀ m ∈ U', UA.val cs χ (P r m) = p r (UA.val cs χ m)) → r₀ ∈ J → (∀ m ∈ U', P r₀ m = m) →
    ∀ (N : Set (A → ℂ)) F, IsOpen N → IsFlatM cs χ N F → (∀ w ∈ N, F w ∈ U') → ∀ w ∈ N, (∀ r ∈ J, p r w ∈ N) → ∀ r ∈ J, F (p r w) = P r (F w)

/-- formula (VI.23) with its text -/
def ClOps (χ : Bicolouring cs) (A : Type) [Fintype A] : Prop :=
  ∃ (mat : ((A → ℂ) ≃L[ℂ] (A → ℂ)) → UT cs χ A → UT cs χ A) (rot dil : ℝ → UT cs χ A → UT cs χ A) (mat' : ((A → ℂ) ≃L[ℂ] (A → ℂ)) → UA cs χ A → UA cs χ A) (rot' dil' : ℝ → UA cs χ A → UA cs χ A),
  -- the formulas, with `f` continued along the printed paths
  (∀ L e f h, ∃ h', mat L (mkU cs χ e f h) = mkU cs χ e (fun z => L (f z)) h') ∧
  (∀ ς : ℝ, IsTr cs χ (fun e γ => ∀ r : ℝ, vc cs (γ r).1 = Complex.exp (2 * Complex.I * r * ς / ((χ.order : ℂ) + 2)) • vc cs e.1) (rot ς)) ∧
  (∀ s : ℝ, 0 < s → IsTr cs χ (fun e γ => ∀ r : ℝ, vc cs (γ r).1 = ((s ^ (2 * r / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) • vc cs e.1) (dil s)) ∧
  -- they commute with `W` and give the maps of the classes
  ((∀ L (g : W) m, mat L (g • m) = g • mat L m) ∧ (∀ ς (g : W) m, rot ς (g • m) = g • rot ς m) ∧ (∀ s (g : W) m, dil s (g • m) = g • dil s m)) ∧
  ((∀ L m, mat' L (cl cs χ m) = cl cs χ (mat L m)) ∧ (∀ ς m, rot' ς (cl cs χ m) = cl cs χ (rot ς m)) ∧ ∀ s m, dil' s (cl cs χ m) = cl cs χ (dil s m)) ∧
  -- the values
  ((∀ L m, UT.val cs χ (mat L m) = L (UT.val cs χ m)) ∧ (∀ (ς : ℝ) m, UT.val cs χ (rot ς m) = Complex.exp (Complex.I * ς) • UT.val cs χ m) ∧ ∀ s : ℝ, 0 < s → ∀ m, UT.val cs χ (dil s m) = (s : ℂ) • UT.val cs χ m) ∧
  ((∀ L m, UA.val cs χ (mat' L m) = L (UA.val cs χ m)) ∧ (∀ (ς : ℝ) m, UA.val cs χ (rot' ς m) = Complex.exp (Complex.I * ς) • UA.val cs χ m) ∧ ∀ s : ℝ, 0 < s → ∀ m, UA.val cs χ (dil' s m) = (s : ℂ) • UA.val cs χ m) ∧
  -- joint continuity
  ((Continuous fun q : ℝ × UT cs χ A => rot q.1 q.2) ∧ (ContinuousOn (fun q : ℝ × UT cs χ A => dil q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ)) ∧ (Continuous fun q : ℝ × UA cs χ A => rot' q.1 q.2) ∧ ContinuousOn (fun q : ℝ × UA cs χ A => dil' q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ)) ∧
  -- identities and composition
  ((∀ m, rot 0 m = m) ∧ (∀ m, dil 1 m = m) ∧ (∀ m, mat 1 m = m) ∧ (∀ ς ς' m, rot ς (rot ς' m) = rot (ς + ς') m) ∧ (∀ s s' : ℝ, 0 < s → 0 < s' → ∀ m, dil s (dil s' m) = dil (s * s') m) ∧ ∀ L L' m, mat L (mat L' m) = mat (L * L') m) ∧
  ((∀ m, rot' 0 m = m) ∧ (∀ m, dil' 1 m = m) ∧ (∀ m, mat' 1 m = m) ∧ (∀ ς ς' m, rot' ς (rot' ς' m) = rot' (ς + ς') m) ∧ (∀ s s' : ℝ, 0 < s → 0 < s' → ∀ m, dil' s (dil' s' m) = dil' (s * s') m) ∧ ∀ L L' m, mat' L (mat' L' m) = mat' (L * L') m) ∧
  -- homeomorphisms
  ((∀ L, IsHomeomorph (mat L)) ∧ (∀ ς, IsHomeomorph (rot ς)) ∧ (∀ s : ℝ, 0 < s → IsHomeomorph (dil s)) ∧ (∀ L, IsHomeomorph (mat' L)) ∧ (∀ ς, IsHomeomorph (rot' ς)) ∧ ∀ s : ℝ, 0 < s → IsHomeomorph (dil' s)) ∧
  -- they commute
  ((∀ L L', L * L' = L' * L → ∀ m, mat L (mat L' m) = mat L' (mat L m)) ∧ (∀ L ς m, mat L (rot ς m) = rot ς (mat L m)) ∧ (∀ L s m, mat L (dil s m) = dil s (mat L m)) ∧ ∀ ς s m, rot ς (dil s m) = dil s (rot ς m)) ∧
  ((∀ L L', L * L' = L' * L → ∀ m, mat' L (mat' L' m) = mat' L' (mat' L m)) ∧ (∀ L ς m, mat' L (rot' ς m) = rot' ς (mat' L m)) ∧ (∀ L s m, mat' L (dil' s m) = dil' s (mat' L m)) ∧ ∀ ς s m, rot' ς (dil' s m) = dil' s (rot' ς m)) ∧
  -- `w ↦ P F(p⁻¹ w)` is flat on `p(N)`
  (∀ (N : Set (A → ℂ)) F, IsFlatM cs χ N F → (∀ L : (A → ℂ) ≃L[ℂ] (A → ℂ), IsFlatM cs χ (L '' N) fun w => mat' L (F (L.symm w))) ∧
    (∀ ς : ℝ, IsFlatM cs χ ((fun v : A → ℂ => Complex.exp (Complex.I * ς) • v) '' N) fun w => rot' ς (F (Complex.exp (-(Complex.I * ς)) • w))) ∧
    ∀ s : ℝ, 0 < s → IsFlatM cs χ ((fun v : A → ℂ => (s : ℂ) • v) '' N) fun w => dil' s (F ((s : ℂ)⁻¹ • w))) ∧
  -- relabelled coordinates
  ∀ (A' : Type) [Fintype A'] (σ : A ≃ A') (N : Set (A → ℂ)) F, IsFlatM cs χ N F → ∃ F' : (A' → ℂ) → UA cs χ A', IsFlatM cs χ {w | (fun a => w (σ a)) ∈ N} F' ∧
    ∀ w ∈ N, ∀ e f h, F w = cl cs χ (mkU cs χ e f h) → ∃ h', F' (fun a => w (σ.symm a)) = cl cs χ (mkU cs χ e (fun z a => f z (σ.symm a)) h')

/-- Proposition VI.15 and the text on real frames after it -/
def ClReal : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p →
  (∃! R, IsRC cs χ p R) ∧
  (∀ χ' : Bicolouring cs, (∀ j, χ'.colour j = !χ.colour j) → ∀ R R', IsRC cs χ p R → IsRC cs χ' p R' → ∀ e, R' e = {f | ∃ g ∈ R e, f = fun z => Complex.I * g z}) ∧
  ∀ R, IsRC cs χ p R → ∀ (A : Type) [Fintype A] [DecidableEq A],
    -- "real" does not depend on the frame near the point or on the representative
    (∀ e f h, ReP cs R (mkU cs χ (A := A) e f h) ↔ ∀ a, (fun z => f z a) ∈ R e) ∧ (∀ (g : W) (m : UT cs χ A), ReP cs R (g • m) ↔ ReP cs R m) ∧ (∀ m : UT cs χ A, ReU cs R (cl cs χ m) ↔ ReP cs R m) ∧
    -- open and closed; one real frame is enough on a connected set
    IsClopen {m : UT cs χ A | ReP cs R m} ∧ IsClopen {u : UA cs χ A | ReU cs R u} ∧
    (∀ (N : Set (A → ℂ)) F, IsPreconnected N → IsFlatM cs χ N F → ∀ w₀ ∈ N, ReU cs R (F w₀) → ∀ w ∈ N, ReU cs R (F w)) ∧
    -- a real frame is a basis of the real space, and two real frames at one point differ by a matrix in `GL(ℝ^A)`
    (∀ e (f : (B → ℂ) → A → ℂ), IsFr cs χ f e → (∀ a, (fun z => f z a) ∈ R e) → ∀ g ∈ R e, ∃! c : A → ℝ, g =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, (c a : ℂ) * f z a) ∧
    ∀ e (f f' : (B → ℂ) → A → ℂ), IsFr cs χ f e → (∀ a, (fun z => f z a) ∈ R e) → IsFr cs χ f' e → (∀ a, (fun z => f' z a) ∈ R e) →
      ∃ P : GL A ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), ∀ a, f' z a = ∑ a', ((P.1 a a' : ℝ) : ℂ) * f z a'

/-- Lemma VI.16, Lemma VI.17, Proposition VI.18 -/
def ClBd : Prop :=
  -- `|·|_x` is a norm
  (∀ x : Reg cs, (∀ v, nm cs (vc cs x.1) v = 0 ↔ v = 0) ∧ (∀ v w, nm cs (vc cs x.1) (v + w) ≤ nm cs (vc cs x.1) v + nm cs (vc cs x.1) w) ∧ ∀ (c : ℂ) v, nm cs (vc cs x.1) (c • v) = ‖c‖ * nm cs (vc cs x.1) v) ∧
  -- transport, first claim
  (∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Reg cs) ξ v, nm cs (vc cs x.1) (Ups cs (vc cs x.1) ξ v) ≤ C * nm cs (vc cs x.1) ξ * nm cs (vc cs x.1) v) ∧
  -- transport, second claim
  (∀ x : ℝ → Reg cs, ContDiffOn ℝ 1 (fun s => vc cs (x s).1) (Set.Icc 0 1) → ∀ b ∈ PR cs,
    Real.exp (-len cs fun s => vc cs (x s).1) ≤ ‖pr M b (vc cs (x 1).1) / pr M b (vc cs (x 0).1)‖ ∧ ‖pr M b (vc cs (x 1).1) / pr M b (vc cs (x 0).1)‖ ≤ Real.exp (len cs fun s => vc cs (x s).1)) ∧
  -- the map `j_x`
  (∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R → ∀ x, (∃! J, IsJ cs R x J) ∧
    ∀ J, IsJ cs R x J → (∀ v w, J (v + w) = J v + J w) ∧ ∀ (c : ℂ) v, J (c • v) = starRingEnd ℂ c • J v) ∧
  -- transport, third claim: the bound `e^{K ℓ} N`, `N` a bound for `j` at the start, `K` a constant for `W`
  (∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R →
    ∀ x : ℝ → Reg cs, ContDiffOn ℝ 1 (fun s => vc cs (x s).1) (Set.Icc 0 1) → ∀ J₀ J₁, IsJ cs R (x 0) J₀ → IsJ cs R (x 1) J₁ → ∀ N : ℝ, 0 ≤ N → (∀ v, nm cs (vc cs (x 0).1) (J₀ v) ≤ N * nm cs (vc cs (x 0).1) v) →
      ∀ v, nm cs (vc cs (x 1).1) (J₁ v) ≤ Real.exp (K * len cs fun s => vc cs (x s).1) * N * nm cs (vc cs (x 1).1) v) ∧
  -- chamber
  (∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R →
    ∀ x : B →₀ ℝ, (∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) x) → ∃ e : Reg cs, vc cs e.1 = cv x ∧ ∀ J, IsJ cs R e J → ∀ v, nm cs (cv x) (J v) ≤ C * nm cs (cv x) v) ∧
  -- bd, for all `v`
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R →
    ∀ x J, IsJ cs R x J → ∀ v, nm cs (vc cs x.1) (J v) ≤ C * nm cs (vc cs x.1) v

/-- Proposition VI.19 -/
def ClFlow : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R →
  ∃ fl : ℝ → Reg cs → Reg cs, (Continuous fun q : ℝ × Reg cs => fl q.1 q.2) ∧ (∀ e, fl 0 e = e) ∧ (∀ (g : W) r e, fl r (g • e) = g • fl r e) ∧
    (∀ e, ∀ f ∈ R e, ∀ r F, IsCont cs χ (fun s => fl (s * r) e) F → F 0 =ᶠ[𝓝 (vc cs e.1)] f → F 1 (vc cs (fl r e).1) = ((f (vc cs e.1)).re : ℂ) + Complex.I * Real.exp (-r) * ((f (vc cs e.1)).im : ℂ)) ∧
    ∀ (A : Type) [Fintype A], IsClopen {u : UA cs χ A | ReU cs R u} ∧ ∃ (L : ℝ → UT cs χ A → UT cs χ A) (P : ℝ → UA cs χ A → UA cs χ A),
      (∀ r e f h, (∀ a, (fun z => f z a) ∈ R e) → ∀ Φ, IsContF cs χ (fun s => fl (s * r) e) Φ → Φ 0 =ᶠ[𝓝 (vc cs e.1)] f → ∃ h', L r (mkU cs χ e f h) = mkU cs χ (fl r e) (Φ 1) h') ∧
      (∀ r m, P r (cl cs χ m) = cl cs χ (L r m)) ∧ IsFamT cs χ {m | ReP cs R m} L hh ∧ IsFam cs χ {u | ReU cs R u} P hh ∧
      ∀ P', IsFam cs χ {u | ReU cs R u} P' hh → ∀ r, ∀ u, ReU cs R u → P' r u = P r u

/-- Lemma VI.20: `P` is the flow, `D r` is `dil_{e^r}` -/
def ClSpread : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ R, IsRC cs χ p R → ∀ (A : Type) [Fintype A] (P D : ℝ → UA cs χ A → UA cs χ A),
  IsFam cs χ {u | ReU cs R u} P hh → IsFam cs χ Set.univ D (fun r w => (Real.exp r : ℂ) • w) → ∀ (N : Set (A → ℂ)) F, IsOpen N → IsFlatM cs χ N F → (∀ w ∈ N, ReU cs R (F w)) →
  ((∀ w, IsPreconnected {r : ℝ | hh r w ∈ N}) → IsOpen {w | {r : ℝ | hh r w ∈ N}.Nonempty} ∧
    ∃ G : (A → ℂ) → UA cs χ A, (IsFlatM cs χ {w | {r : ℝ | hh r w ∈ N}.Nonempty} G ∧ (∀ w ∈ {w | {r : ℝ | hh r w ∈ N}.Nonempty}, ReU cs R (G w)) ∧ ∀ w r, hh r w ∈ N → G w = P (-r) (F (hh r w))) ∧ (∀ w ∈ N, G w = F w) ∧
      ∀ G' : (A → ℂ) → UA cs χ A, (∀ w r, hh r w ∈ N → G' w = P (-r) (F (hh r w))) → Set.EqOn G' G {w | {r : ℝ | hh r w ∈ N}.Nonempty}) ∧
  ((∀ w, IsPreconnected {r : ℝ | hk r w ∈ N}) → IsOpen {w | {r : ℝ | hk r w ∈ N}.Nonempty} ∧
    ∃ G : (A → ℂ) → UA cs χ A, (IsFlatM cs χ {w | {r : ℝ | hk r w ∈ N}.Nonempty} G ∧ (∀ w ∈ {w | {r : ℝ | hk r w ∈ N}.Nonempty}, ReU cs R (G w)) ∧ ∀ w r, hk r w ∈ N → G w = D r (P r (F (hk r w)))) ∧ (∀ w ∈ N, G w = F w) ∧
      ∀ G' : (A → ℂ) → UA cs χ A, (∀ w r, hk r w ∈ N → G' w = D r (P r (F (hk r w)))) → Set.EqOn G' G {w | {r : ℝ | hk r w ∈ N}.Nonempty})

/-- Proposition VI.22, the uniqueness -/
def ClJoin : Prop :=
  ∀ (χ : Bicolouring cs) (A : Type) [Fintype A] (X : Type) [TopologicalSpace X] (K : Set ℂ), IsCompact K → IsConnected K → ∀ (Q : X → ℂ → A → ℂ) (F F' : X × ℂ → UT cs χ A),
    ContinuousOn F (Set.univ ×ˢ K) → ContinuousOn F' (Set.univ ×ˢ K) → (∀ x, ∀ l ∈ K, UT.val cs χ (F (x, l)) = Q x l) → (∀ x, ∀ l ∈ K, UT.val cs χ (F' (x, l)) = Q x l) →
    (∀ x, ∀ l ∈ frontier K, F (x, l) = F' (x, l)) → Set.EqOn F F' (Set.univ ×ˢ K)

/-- Theorem VI.28, the uniqueness and "real" -/
def ClBase : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (c : B → ℝ), (∀ j, 0 < c j) → ∀ (χ : Bicolouring cs) p, IsPB cs χ ω c p → ∀ G, IsBase cs χ p G →
    (∀ G', IsBase cs χ p G' → Set.EqOn G' G (Hs B)) ∧ ∀ R, IsRC cs χ p R → ∀ w ∈ Hs B, ReU cs R (G w)
end Clauses

/-- Source. Statements of an earlier version of "Convex polytopes and cluster stability spaces from doubled cluster fans" that are not printed in the present version. The members are: `ClCS` (Lemmas VI.5, VI.6 and VI.7), `ClSol4` (Lemma VI.2, part 4), `ClEdge` (Proposition VI.8, last sentence), `ClUniq` (Lemma
VI.12), `ClReal` (Proposition VI.15), `ClBd` (Lemmas VI.16 and VI.17, Proposition VI.18), `ClFlow` (Proposition VI.19), `ClSpread` (Lemma VI.20), `ClJoin` (Proposition VI.22, the uniqueness), `ClBase` (Theorem VI.28, the uniqueness and "real"). `ClV` and `ClOps` are texts around them.

Hand proof. `ClCS`, one chamber. A real period function `p` on the closed chamber has a gradient that solves a linear system with the terms `<b,xi><b,v>/<b,x> b`, and `p` is homogeneous of degree `(h+2)/2`.
Facets (Lemma VI.5). The matrices of the system are nonnegative along the chamber, so the length of the gradient increases when a vector of the closed chamber is added; this gives the bound near the walls. The gradient is homogeneous of degree `h/2`, and `p` of degree `(h+2)/2`, so `p(0) = 0`; a zero of the gradient
gives the zero function by uniqueness for the system. At an open facet the gradient has a limit, the limit is tangent to the wall, and it is the gradient of the restriction. So the restriction to a wall is a period function of the wall.
Sign (Lemma VI.6). If `p <= 0` at the edges, then `p <= 0`: by induction on the number of the walls this holds on the facets; a positive maximum on a sphere would be in the open chamber, and there the system and the condition on `h` exclude it. Applied to `p - q` and `q - p`, this shows that the values at the
edges determine `p`. For `p >= 0` a zero in an open face makes `p` zero on this face, and so at its edges. The last claim combines these three.
Coordinates (Lemma VI.7). The functions `p_j` that are positive at one edge and zero at the others are together a continuous, proper and one-to-one map of the closed chamber onto the nonnegative orthant; a continuous proper bijection of this kind is a homeomorphism.
`ClSol4`. Near each regular point the solutions form a space of dimension `n` and are determined by their germ, so they can be continued along each path, in one way. The system is invariant under `W` and under conjugation. Along `exp(z s) e` the homogeneity gives the factor `exp((h+2) z/2)`.
`ClEdge`. `h` does not depend on the colouring, so the period functions for two colourings are the same; by the uniqueness of the values at the edges, `p_j` is the same function.
`ClUniq`. The frames over a small convex set form disjoint sheets, so the space of the pairs (point, frame) is a covering of the regular points; `W` acts freely, so the quotient is covered too. The derivative of a frame is invertible, so the value is a local homeomorphism. Two continuous maps from a connected space with
the same values that agree at one point are then equal. The third claim follows, applied to the parameter of the family.
`ClReal`. On the tube over the chamber the real space is the real span of the functions `p_j` or `i p_j`. It is carried to the other points by continuation along paths and by `W`; that this does not depend on the path is the existence theorem for the real form. Exchange of the colours multiplies the space by `i`. Continuation keeps the
real frames, so they form a set that is open and closed.
`ClBd`. The norm is `|v|_x = max |b(v)|/|b(x)|`. The connection is a sum of terms that are bounded in this norm; along a path the numbers `b(x)` change by a factor between `exp(-l)` and `exp(l)`, `l` the length; the map `j_x` along the path solves a linear equation, so Gronwall's inequality bounds its norm. For a general point `x`: a number `c`
turns `c x` away from the imaginary directions of all root values, an element of `W` and a positive factor then bring it into a bounded sector of the tube, and in this sector the bound is proved with the functions `p_j`. Turning, scaling and the group change the norm of `j` by nothing. This gives one constant for all regular points.
`ClFlow`. The bound for `j_x` makes the vector field of the flow complete. It moves the values of the real functions as stated. The flow of the points lifts to the pairs by continuation; it commutes with `W` and goes down to the quotient. A family with the same change of the values is the same family by `ClUniq`.
`ClSpread`. For `w` with some `h_r(w)` in `N` put `G(w) = P_(-r)(F(h_r(w)))`. On the connected set of such `r` this is continuous with constant values, so it does not depend on `r`. It is continuous in `w` and has the value `w`. The second form uses the flow and the scaling together.
`ClJoin`. For fixed `x` the two maps on the connected set `K` have the same values and agree on the boundary of `K`, which is not empty as `K` is compact. So they agree on `K`.
`ClBase`. The half space is convex, and both maps are given at the value of one turned point `exp(-i eps) x`, whose coordinates have positive real parts. So they are equal by `ClUniq`. At this point the frame is real, so it is real on the half space.

Fidelity. For all members: the wording of the earlier version was not compared, because it is not a part of the present papers. The chamber systems are for any finite family of vectors, with zero vectors and repetitions allowed, and with a real number `h` (`h > 0` for the facets, `h >= 3` for the sign and the coordinates). Vectors with
complex coordinates are written by their products with the simple roots, and the roots have the length 1 there, so that a sum over positive roots has no factor `1/2`. `ClReal`, `ClBd`, `ClFlow`, `ClSpread` and `ClBase` are for rank at least two. `ClJoin` and `ClBase` have only the uniqueness; the existence is not in this statement. -/
def UNIT_FLISO1 : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (J ι : Type) [Fintype J] [DecidableEq J] [Fintype ι] (a o : J → E) (b : ι → E) (h : ℝ), IsCS a o b h → ClCS E J ι a o b h) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ClV cs ∧ ClSol4 cs ∧ ClEdge cs ∧ (∀ (χ : Bicolouring cs) (A : Type) [Fintype A], ClUniq cs χ A ∧ ClOps cs χ A) ∧ ClJoin cs ∧
    (2 ≤ Fintype.card B → ClReal cs ∧ ClBd cs ∧ ClFlow cs ∧ ClSpread cs ∧ ClBase cs)

end FLISO1

section PartA1
open Topology Filter
open scoped RealInnerProductSpace

namespace FLISO1
open OBEDGE.Abs CLORTH

section CSdef
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

end CSdef

section CSpf
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]
variable {a o : J → E} {b : ι → E} {h : ℝ}

theorem IsCS.ext0 (F : IsCS a o b h) {x : E} (hx : ∀ j, ⟪a j, x⟫ = 0) : x = 0 := by
  have h1 : ∀ y : E, ⟪y, x⟫ = 0 := fun y => by
    have hy : y ∈ Submodule.span ℝ (Set.range a) := by rw [F.span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hx j
    | zero => exact inner_zero_left _
    | add y z _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c y _ h1 => rw [real_inner_smul_left, h1, mul_zero]
  exact inner_self_eq_zero.1 (h1 x)

theorem IsCS.fr (F : IsCS a o b h) : Fr a o b h where
  dual j k hjk := by rw [F.dual, if_neg hjk]
  one j := by rw [F.dual, if_pos rfl]
  exp x := by
    rw [← sub_eq_zero]
    refine F.ext0 fun k => ?_
    rw [inner_sub_right, inner_sum, sub_eq_zero]
    simp only [inner_smul_right, F.dual, mul_ite, mul_one, mul_zero]
    simp
  nonneg := F.nonneg
  simple := F.simple
  tight := F.sum

theorem of_fr (F : Fr a o b h) : IsCS a o b h where
  dual i j := by split_ifs with hij; · rw [hij, F.one]
                 · exact F.dual i j hij
  nonneg := F.nonneg
  simple := F.simple
  sum := F.tight
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun y => ⟪y, o i⟫) hg
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at this
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [F.dual k i hk, mul_zero]) (fun h => absurd (Finset.mem_univ i) h), F.one, mul_one] at this
    exact this
  span := by
    rw [Submodule.eq_top_iff']
    have hf : FiniteDimensional ℝ (Submodule.span ℝ (Set.range o)) := FiniteDimensional.span_of_finite ℝ (Set.finite_range o)
    have ho : ∀ y : E, y ∈ Submodule.span ℝ (Set.range o) := fun y => by
      rw [← F.exp y]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    haveI : FiniteDimensional ℝ E := by
      refine ⟨⟨(Set.finite_range o).toFinset, ?_⟩⟩
      rw [Set.Finite.coe_toFinset, Submodule.eq_top_iff']; exact ho
    intro x
    have h2 : Submodule.span ℝ (Set.range a) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro z hz
      rw [← F.exp z]
      exact Finset.sum_eq_zero fun j _ => by
        rw [(Submodule.mem_orthogonal _ _).1 hz _ (Submodule.subset_span ⟨j, rfl⟩), zero_smul]
    rw [h2]; trivial

theorem IsCS.fin (F : IsCS a o b h) : FiniteDimensional ℝ E :=
  ⟨⟨(Set.finite_range a).toFinset, by rw [Set.Finite.coe_toFinset]; exact F.span⟩⟩

theorem Pc_eq : Pc a = Ch a := rfl

variable [CompleteSpace E]

open Classical in
theorem sum_filt (x ξ v : E) : (1 / 2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i => b i ≠ 0), (⟪b i, ξ⟫ / ⟪b i, x⟫ * ⟪b i, v⟫) • b i = Om b (1 / 2) x v ξ := by
  rw [Om_apply, Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : b i = 0
  · simp [hi]
  · rw [if_pos hi, smul_smul]; congr 1; ring

theorem RPer.flat (F : IsCS a o b h) {p : E → ℝ} (H : RPer a b h p) : Flat a b (1 / 2) ((h + 2) / 2) p (gradient p) where
  cont := by rw [← F.fr.closure_Ch]; exact H.cont
  grad x hx := by
    have h1 : DifferentiableAt ℝ p x := (H.smooth.differentiableOn (by norm_num)).differentiableAt (isOpen_Ch.mem_nhds hx)
    have h2 := h1.hasGradientAt.hasFDerivAt
    exact h2
  sys x hx := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ p) (Ch a) := H.smooth.fderiv_of_isOpen isOpen_Ch (by norm_num)
    have h2 : DifferentiableAt ℝ (fderiv ℝ p) x := (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ch.mem_nhds hx)
    have h3 : DifferentiableAt ℝ (gradient p) x := ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x h2
    have h4 := h3.hasFDerivAt
    have h5 : fderiv ℝ (gradient p) x = Om b (1 / 2) x (gradient p x) := ContinuousLinearMap.ext fun ξ => by
      rw [← sum_filt]; exact H.sys x hx ξ
    rwa [h5] at h4
  euler x hx := by rw [real_inner_comm]; exact H.euler x hx

theorem flat_grad {p : E → ℝ} {w : E → E} (H : Flat a b (1 / 2) ((h + 2) / 2) p w) {x : E} (hx : x ∈ Ch a) : gradient p x = w x :=
  (show HasGradientAt p (w x) x from H.grad x hx).gradient

theorem of_flat (F : IsCS a o b h) {p : E → ℝ} {w : E → E} (H : Flat a b (1 / 2) ((h + 2) / 2) p w) : RPer a b h p where
  cont := by rw [show Pc a = Ch a from rfl, F.fr.closure_Ch]; exact H.cont
  smooth := by
    have hw : ContinuousOn w (Ch a) := Sys.w_cont H.sys
    have h1 : ContDiffOn ℝ 1 w (Ch a) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ch]
      refine ⟨fun x hx => (H.sys x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      have h2 : ContinuousOn (fun x => Om b (1 / 2) x (w x)) (Ch a) := by
        unfold Om
        refine continuousOn_finsetSum _ fun i _ => ?_
        by_cases hi : b i = 0
        · simp only [hi, map_zero]
          refine continuousOn_const.congr (f := fun _ => (0 : E →L[ℝ] E)) fun x _ => ?_
          ext; simp
        · refine ContinuousOn.smul (continuousOn_const.mul (ContinuousOn.div ((innerSL ℝ (b i)).continuous.comp_continuousOn hw) ((innerSL ℝ (b i)).continuous.continuousOn) fun x hx => (F.fr.b_pos hi hx).ne')) continuousOn_const
      exact h2.congr fun x hx => (H.sys x hx).fderiv
    show ContDiffOn ℝ 2 p (Ch a)
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ch]
    refine ⟨fun x hx => (H.grad x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((innerSL ℝ).contDiff.comp_contDiffOn h1).congr fun x hx => (H.grad x hx).fderiv
  sys x hx ξ := by
    have h1 : gradient p =ᶠ[𝓝 x] w := by
      filter_upwards [isOpen_Ch.mem_nhds hx] with y hy using flat_grad H hy
    rw [h1.fderiv_eq, flat_grad H hx, sum_filt, (H.sys x hx).fderiv]
  euler x hx := by
    show ⟪x, gradient p x⟫ = _
    rw [flat_grad H hx, real_inner_comm]; exact H.euler x hx

omit [CompleteSpace E] in
theorem pj_eq (u v : E) : pj u v = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto v := by
  refine ext_inner_right ℝ fun z => ?_
  rw [pj_inner]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z v).symm

/-- the wall is a chamber system with the same number -/
theorem IsCS.wall (F : IsCS a o b h) (j : J) :
    IsCS (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k)) (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (o k)) (fun i => (Wall a j).orthogonalProjectionOnto (b i)) h := by
  have h1 := of_fr (F.fr.facet j)
  have h2 : (fun k : {k // k ≠ j} => (⟨o k, mem_Kf.2 (F.fr.dual j k (Ne.symm k.2))⟩ : Kf (a j))) = fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (o k) := funext fun k => by
    rw [← pj_eq, ← pj_self (a j) ⟨o k, mem_Kf.2 (F.fr.dual j k (Ne.symm k.2))⟩]
  rw [h2] at h1
  simpa only [pj_eq] using h1

/-- the gradient has a limit at the open facet, and the limit is the gradient of the restriction -/
theorem lim_facet [FiniteDimensional ℝ E] (F : Fr a o b h) {p : E → ℝ} {w : E → E} {j : J} {w' : Kf (a j) → Kf (a j)} (hh : 0 < h) (H : Flat a b (1 / 2) ((h + 2) / 2) p w)
    (H' : Flat (fun k : {k // k ≠ j} => pj (a j) (a k)) (fun i => pj (a j) (b i)) (1 / 2) ((h + 2) / 2) (fun y => p (y : E)) w') {y : Kf (a j)} (hy : (y : E) ∈ Fa a j) :
    Tendsto w (𝓝[Ch a] (y : E)) (𝓝 (w' y : E)) := by
  obtain ⟨V, hV⟩ := H.lim F (by norm_num) hy
  have h1 : HasFDerivWithinAt p (innerSL ℝ (V : E)) (closure (Ch a)) (y : E) := by
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun x hx => (H.grad x hx).differentiableAt.differentiableWithinAt) convex_Ch isOpen_Ch ?_ ?_
    · intro x hx
      exact (H.cont x (by rwa [F.closure_Ch] at hx)).mono Ch_sub
    · refine (((innerSL ℝ).continuous.tendsto _).comp hV).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (H.grad x hx).fderiv.symm
  have h2 : HasFDerivAt (fun z : Kf (a j) => p (z : E)) ((innerSL ℝ (V : E)).comp (Kf (a j)).subtypeL) y := by
    have h3 := h1.comp (s := Ch (fun k : {k // k ≠ j} => pj (a j) (a k))) y ((Kf (a j)).subtypeL.hasFDerivAt.hasFDerivWithinAt) (fun z hz => by
      rw [F.closure_Ch]; exact facet_Cl.1 (Ch_sub hz))
    exact h3.hasFDerivAt (isOpen_Ch.mem_nhds (facet_Ch.2 hy))
  have h4 := h2.unique (H'.grad y (facet_Ch.2 hy))
  have h5 : V = w' y := by
    refine ext_inner_right ℝ fun z => ?_
    have := congrArg (fun l => l z) h4
    simpa using this
  rwa [← h5]

/-- cs-facet (1) -/
theorem cs_facet1 (F : IsCS a o b h) (hh : 0 < h) {p : E → ℝ} (H : RPer a b h p) :
    (∀ x ∈ Pc a, ∀ u ∈ closure (Pc a), ‖gradient p x‖ ≤ ‖gradient p (x + u)‖) ∧
    (∀ r : ℝ, ∃ K : ℝ, ∀ x ∈ Pc a, ‖x‖ ≤ r → ‖gradient p x‖ ≤ K) ∧
    (∀ s : ℝ, 0 < s → (∀ x ∈ Pc a, gradient p (s • x) = s ^ (h / 2) • gradient p x) ∧ ∀ x ∈ closure (Pc a), p (s • x) = s ^ ((h + 2) / 2) * p x) ∧
    p 0 = 0 ∧ ((∃ x ∈ Pc a, gradient p x = 0) → ∀ x ∈ closure (Pc a), p x = 0) := by
  haveI := F.fin
  have hcl : closure (Pc a) = Cl a := F.fr.closure_Ch
  have G := H.flat F
  have hk : (h + 2) / 2 = 1 + 1 / 2 * h := by ring
  rw [hcl]
  have hs : ∀ s : ℝ, 0 < s → ∀ x ∈ Cl a, p (s • x) = s ^ ((h + 2) / 2) * p x := fun s hs x hx => flat_hom F.fr G hk (by positivity) hx hs
  refine ⟨fun x hx u hu => G.mono F.fr (by norm_num) hx hu, fun r => ?_, fun s hs' => ⟨fun x hx => ?_, hs s hs'⟩, ?_, ?_⟩
  · obtain ⟨K, -, hK⟩ := G.bdd F.fr (by norm_num) r
    exact ⟨K, hK⟩
  · have h1 := G.w_exp F.fr hx (Real.log s)
    rw [Real.exp_log hs'] at h1
    rw [h1, Real.rpow_def_of_pos hs']; congr 2; ring
  · have h1 := hs 2 two_pos 0 (fun j => by rw [inner_zero_right])
    rw [smul_zero] at h1
    have h2 : (1 : ℝ) < 2 ^ ((h + 2) / 2) := Real.one_lt_rpow one_lt_two (by positivity)
    nlinarith
  · rintro ⟨z, hz, h0⟩
    exact flat_all F.fr G (by norm_num) (by positivity) hz h0

/-- cs-facet (2) -/
theorem cs_facet2 (F : IsCS a o b h) (hh : 0 < h) {p : E → ℝ} (H : RPer a b h p) (j : J) :
    RPer (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k)) (fun i => (Wall a j).orthogonalProjectionOnto (b i)) h (fun y : Wall a j => p (y : E)) ∧
    ∀ y : Wall a j, (∀ k, k ≠ j → 0 < ⟪a k, (y : E)⟫) → Tendsto (gradient p) (𝓝[Pc a] (y : E)) (𝓝 ((gradient (fun y : Wall a j => p (y : E)) y : Wall a j) : E)) := by
  haveI := F.fin
  have G := H.flat F
  obtain ⟨w', G'⟩ := G.facet F.fr (by norm_num) j
  have F' := F.wall j
  have G2 := G'
  simp only [pj_eq] at G2
  refine ⟨of_flat F' G2, fun y hy => ?_⟩
  have hy' : (y : E) ∈ Fa a j := ⟨mem_Kf.1 y.2, hy⟩
  have h1 := lim_facet F.fr hh G G' hy'
  rwa [← flat_grad G' (facet_Ch.2 hy')] at h1

/-- cs-sign -/
theorem cs_sign (F : IsCS a o b h) (hh : 3 ≤ h) {p : E → ℝ} (H : RPer a b h p) :
    ((∀ j, p (o j) ≤ 0) → ∀ x ∈ closure (Pc a), p x ≤ 0) ∧
    (∀ q : E → ℝ, RPer a b h q → (∀ j, p (o j) = q (o j)) → ∀ x ∈ closure (Pc a), p x = q x) ∧
    ((∀ x ∈ closure (Pc a), 0 ≤ p x) → ∀ z ∈ closure (Pc a), p z = 0 → ∀ k, 0 < ⟪a k, z⟫ → p (o k) = 0) ∧
    ∀ j, 0 < p (o j) → (∀ i, i ≠ j → p (o i) = 0) → ∀ x ∈ closure (Pc a), (⟪a j, x⟫ = 0 → p x = 0) ∧ (⟪a j, x⟫ ≠ 0 → 0 < p x) := by
  haveI := F.fin
  have hcl : closure (Pc a) = Cl a := F.fr.closure_Ch
  have G := H.flat F
  have hk : (h + 2) / 2 = 1 + 1 / 2 * h := by ring
  have hk0 : 0 < (h + 2) / 2 := by linarith
  have hT : 2 ≤ Fintype.card J → 1 < 1 / 2 * h := fun _ => by linarith
  rw [hcl]
  refine ⟨edge_one (by norm_num) hk hk0 hT F.fr G, fun q Q hpq => edge_uniq (by norm_num) hk hk0 hT F.fr G (Q.flat F) hpq,
    fun hp z hz h0 k hk' => edge_zero (by norm_num) hk0 _ E J a o b p _ rfl F.fr G hp z hz h0 k hk', fun j hj hi x hx => ?_⟩
  have G1 := G.comb G (p (o j))⁻¹ 0
  obtain ⟨h1, h2, -⟩ := edge_three (by norm_num) hk hk0 hT F.fr G1 (j := j) (by rw [zero_mul, add_zero, inv_mul_cancel₀ hj.ne']) (fun k hk => by rw [hi k hk]; ring)
  constructor
  · intro h0
    have := h1 x hx h0
    rw [zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hj.ne')
  · intro h0
    have := h2 x hx h0
    rw [zero_mul, add_zero] at this
    exact (pos_iff_pos_of_mul_pos this).1 (inv_pos.2 hj)

/-- cs-orth -/
theorem cs_orth (F : IsCS a o b h) (hh : 3 ≤ h) {p : J → E → ℝ} (H : ∀ j, RPer a b h (p j)) (hp : ∀ j, 0 < p j (o j)) (h0 : ∀ i j, i ≠ j → p j (o i) = 0) :
    ∃ Q : closure (Pc a) ≃ₜ {y : J → ℝ // ∀ j, 0 ≤ y j}, ∀ x j, (Q x).1 j = p j x.1 := by
  haveI := F.fin
  have hcl : closure (Pc a) = Cl a := F.fr.closure_Ch
  have hk : (h + 2) / 2 = 1 + 1 / 2 * h := by ring
  have hk0 : 0 < (h + 2) / 2 := by linarith
  have hT : 2 ≤ Fintype.card J → 1 < 1 / 2 * h := fun _ => by linarith
  have G : EB a o b (1 / 2) ((h + 2) / 2) (fun j x => (p j (o j))⁻¹ * p j x + 0 * p j x) _ :=
    ⟨fun j => ((H j).flat F).comb ((H j).flat F) (p j (o j))⁻¹ 0, fun j k => by
      split_ifs with hkj
      · subst hkj; rw [zero_mul, add_zero, inv_mul_cancel₀ (hp k).ne']
      · rw [h0 k j hkj]; ring⟩
  set q : J → E → ℝ := fun j x => (p j (o j))⁻¹ * p j x + 0 * p j x with hq
  have hpq : ∀ j x, p j x = p j (o j) * q j x := fun j x => by simp only [hq, zero_mul, add_zero]; rw [mul_inv_cancel_left₀ (hp j).ne']
  let f : Cl a → {y : J → ℝ // ∀ j, 0 ≤ y j} := fun x => ⟨fm q x.1, fun j => (G.sign (by norm_num) hk hk0 hT F.fr j x.2).1⟩
  have hfc : Continuous f := (G.cont.domRestrict).subtype_mk _
  have hcl' : IsClosed {y : J → ℝ | ∀ j, 0 ≤ y j} := by
    have : {y : J → ℝ | ∀ j, 0 ≤ y j} = ⋂ j, {y | 0 ≤ y j} := by ext; simp
    rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have : LocallyCompactSpace {y : J → ℝ // ∀ j, 0 ≤ y j} := hcl'.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hpr : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun {K} hK => ?_⟩
    have h1 := G.compact (by norm_num) hk hk0 hT F.fr (hK.image continuous_subtype_val)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have h2 : Subtype.val '' (f ⁻¹' K) = Cl a ∩ fm q ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, f x, hx, rfl⟩
      · rintro ⟨hx, y, hy, hyx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : f ⟨x, hx⟩ = y := Subtype.ext hyx.symm
        rw [Set.mem_preimage, this]; exact hy
    rw [h2]; exact h1
  have hinj := EB.inj (by norm_num) hk hk0 _ E J a o b q _ rfl F.fr G hT
  have hb : Function.Bijective f := ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), fun y => by
    have h3 : y.1 ∈ fm q '' Cl a := by rw [G.onto (by norm_num) hk hk0 hT F.fr]; exact y.2
    obtain ⟨x, hx, h⟩ := h3
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  let Q1 : Cl a ≃ₜ {y : J → ℝ // ∀ j, 0 ≤ y j} := (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hfc hpr.isClosedMap
  let S : {y : J → ℝ // ∀ j, 0 ≤ y j} ≃ₜ {y : J → ℝ // ∀ j, 0 ≤ y j} :=
    { toFun := fun y => ⟨fun j => p j (o j) * y.1 j, fun j => mul_nonneg (hp j).le (y.2 j)⟩
      invFun := fun y => ⟨fun j => (p j (o j))⁻¹ * y.1 j, fun j => mul_nonneg (inv_pos.2 (hp j)).le (y.2 j)⟩
      left_inv := fun y => Subtype.ext (funext fun j => inv_mul_cancel_left₀ (hp j).ne' _)
      right_inv := fun y => Subtype.ext (funext fun j => mul_inv_cancel_left₀ (hp j).ne' _)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun j => (continuous_const (y := p j (o j))).mul ((continuous_apply j).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun j => (continuous_const (y := (p j (o j))⁻¹)).mul ((continuous_apply j).comp continuous_subtype_val)) _ }
  exact ⟨((Homeomorph.setCongr hcl).trans Q1).trans S, fun x j => (hpq j x.1).symm⟩

end CSpf
end FLISO1
end PartA1

section PartB1
open Topology Filter

namespace FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL

section Frames
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable (A : Type) [Fintype A]

end Frames

section Pf
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

/-- small convex open sets without mirror points -/
theorem small (e : Reg cs) {S : Set (B → ℂ)} (hS : S ∈ 𝓝 (vc cs e.1)) : ∃ O ⊆ S, IsOpen O ∧ Convex ℝ O ∧ CLSOL.NoMirror cs O ∧ vc cs e.1 ∈ O := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hS (reg_nhds cs e))
  refine ⟨Metric.ball (vc cs e.1) r, fun z hz => (h hz).1, Metric.isOpen_ball, convex_ball _ _, fun z hz u hu => ?_, Metric.mem_ball_self hr⟩
  exact (h hz).2 u.1 (by classical exact Finset.mem_filter.2 ⟨u.2, hu⟩)

/-- equal near one point of a convex set gives equal on the set -/
theorem eq_on {O : Set (B → ℂ)} (hO : IsOpen O) (hc : Convex ℝ O) {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ O, IsSol cs χ f z) (hg : ∀ z ∈ O, IsSol cs χ g z) {z : B → ℂ} (hz : z ∈ O) (h : f =ᶠ[𝓝 z] g) : Set.EqOn f g O :=
  AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hf z hz).1) (fun z hz => (hg z hz).1) hc.isPreconnected hz h

theorem isFr_congr {e : Reg cs} {f f' : (B → ℂ) → A → ℂ} (h : f =ᶠ[𝓝 (vc cs e.1)] f') (hf : IsFr cs χ f e) : IsFr cs χ f' e := by
  refine ⟨fun a => CLSOL.isSol_congr cs χ (h.mono fun z hz => congrFun hz a) (hf.1 a), fun g hg => ?_⟩
  have h1 : ∀ c : A → ℂ, (g =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, c a * f' z a) ↔ g =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, c a * f z a := fun c => by
    have h2 : (fun z => ∑ a, c a * f' z a) =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, c a * f z a := h.mono fun z hz => by simp only [hz]
    exact ⟨fun h3 => h3.trans h2, fun h3 => h3.trans h2.symm⟩
  obtain ⟨c, hc, hu⟩ := hf.2 g hg
  exact ⟨c, (h1 c).2 hc, fun c' hc' => hu c' ((h1 c').1 hc')⟩

/-- a frame at one point of a convex set where the members are period functions is a frame at each point of it -/
theorem isFr_on (hM : IsIrreducible M) {O : Set (B → ℂ)} (hO : IsOpen O) (hc : Convex ℝ O) (hm : CLSOL.NoMirror cs O) {f : (B → ℂ) → A → ℂ} (hf : ∀ z ∈ O, ∀ a, IsSol cs χ (fun z => f z a) z)
    {e e' : Reg cs} (he : vc cs e.1 ∈ O) (he' : vc cs e'.1 ∈ O) (h : IsFr cs χ f e) : IsFr cs χ f e' := by
  refine ⟨hf _ he', fun g hg => ?_⟩
  obtain ⟨G, ⟨hG, hGg⟩, -⟩ := CLSOL.germ_ex cs χ hM hO hc hm he' hg
  have hs : ∀ c : A → ℂ, ∀ z ∈ O, IsSol cs χ (fun z => ∑ a, c a * f z a) z := fun c z hz => sol_sum cs χ Finset.univ (hf z hz) c
  have h1 : ∀ c : A → ℂ, (g =ᶠ[𝓝 (vc cs e'.1)] fun z => ∑ a, c a * f z a) ↔ G =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, c a * f z a := fun c =>
    ⟨fun h1 => (eq_on cs hO hc hG.1 (hs c) he' (hGg.trans h1)).eventuallyEq_of_mem (hO.mem_nhds he),
      fun h1 => hGg.symm.trans ((eq_on cs hO hc hG.1 (hs c) he h1).eventuallyEq_of_mem (hO.mem_nhds he'))⟩
  obtain ⟨c, hc, hu⟩ := h.2 G (hG.1 _ he)
  exact ⟨c, (h1 c).2 hc, fun c' hc' => hu c' ((h1 c').1 hc')⟩

/-- a convex neighbourhood on which the members are period functions -/
theorem isFr_small {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) {S : Set (B → ℂ)} (hS : S ∈ 𝓝 (vc cs e.1)) :
    ∃ O ⊆ S, IsOpen O ∧ Convex ℝ O ∧ CLSOL.NoMirror cs O ∧ vc cs e.1 ∈ O ∧ ∀ z ∈ O, ∀ a, IsSol cs χ (fun z => f z a) z := by
  obtain ⟨O, h1, h2, h3, h4, h5⟩ := small cs e (Filter.inter_mem hS (eventually_all.2 fun a => CLMAXI.sol_ev (h.1 a)))
  exact ⟨O, fun z hz => (h1 hz).1, h2, h3, h4, h5, fun z hz => (h1 hz).2⟩

theorem isFr_ev (hM : IsIrreducible M) {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) : ∀ᶠ e' in 𝓝 e, IsFr cs χ f e' := by
  obtain ⟨O, -, h2, h3, h4, h5, h6⟩ := isFr_small cs h Filter.univ_mem
  filter_upwards [(CLRFUNIQ.vc_cont cs).continuousAt.preimage_mem_nhds (h2.mem_nhds h5)] with e' he' using isFr_on cs hM h2 h3 h4 h6 h5 he' h

open Classical in
/-- the derivative of a frame is invertible -/
theorem isFr_inv (hM : IsIrreducible M) {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) : (fderiv ℂ f (vc cs e.1)).IsInvertible := by
  have hd : ∀ a, DifferentiableAt ℂ (fun z => f z a) (vc cs e.1) := fun a => (h.1 a).1.differentiableAt
  have hT : ∀ v a, fderiv ℂ f (vc cs e.1) v a = fderiv ℂ (fun z => f z a) (vc cs e.1) v := fun v a => by
    rw [fderiv_apply (differentiableAt_pi.2 hd)]; rfl
  have hsum : ∀ c : A → ℂ, fderiv ℂ (fun z => ∑ a, c a * f z a) (vc cs e.1) = ∑ a, c a • fderiv ℂ (fun z => f z a) (vc cs e.1) := fun c =>
    (HasFDerivAt.fun_sum fun a _ => (hd a).hasFDerivAt.const_mul (c a)).fderiv
  obtain ⟨O, -, h2, h3, h4, h5⟩ := small cs e Filter.univ_mem
  have hi : Function.Injective (fderiv ℂ f (vc cs e.1)) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h6 : ∀ l : (B → ℂ) →L[ℂ] ℂ, l v = 0 := fun l => by
      obtain ⟨G, hG⟩ := (CLSOL.gradL_bij cs χ hM h2 h3 h4 h5).2 l
      have hG' : fderiv ℂ G.1 (vc cs e.1) = l := hG
      obtain ⟨c, hc, -⟩ := h.2 G.1 (G.2.1 _ h5)
      rw [← hG', hc.fderiv_eq, hsum]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ← hT, hv]
      simp
    funext i
    exact h6 (ContinuousLinearMap.proj i)
  have hs : Function.Surjective (fderiv ℂ f (vc cs e.1)) := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨l, hl, hl'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h7 : IsSol cs χ (fun z => ∑ a, l (Pi.single a 1) * f z a) (vc cs e.1) := sol_sum cs χ Finset.univ h.1 _
    have h8 : fderiv ℂ (fun z => ∑ a, l (Pi.single a 1) * f z a) (vc cs e.1) = 0 := by
      ext v
      rw [hsum]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ← hT, smul_eq_mul]
      have h9 := hl' ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ] at h9
      simp only [smul_eq_mul] at h9
      rw [ContinuousLinearMap.zero_apply, ← h9]
      exact Finset.sum_congr rfl fun a _ => by
        rw [mul_comm]; congr 2; funext b; simp [Pi.single_apply, eq_comm]
    have h9 := sol_zero cs χ h7 (h4 _ h5) h8
    obtain ⟨c, -, hu⟩ := h.2 (fun _ => 0) (CLSOL.isSol_zero cs χ _)
    have h10 : (fun a => l (Pi.single a 1)) = (0 : A → ℂ) := (hu _ (h9.mono fun z hz => hz.symm)).trans (hu 0 (.of_forall fun z => by simp)).symm
    refine hl (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
    exact congrFun h10 a
  exact ⟨(ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hi) (LinearMap.range_eq_top.2 hs)), rfl⟩

/-! ### the covering `Ũ_A → V^reg` -/
theorem pt_cont : Continuous (UT.pt cs χ (A := A)) := ⟨fun V hV e f h hm => by
  filter_upwards [hV.mem_nhds hm] with e' he' h' using he'⟩

/-- the sheet of a frame over an open set is open -/
theorem sheet_open {V : Set (Reg cs)} (hV : IsOpen V) {f : (B → ℂ) → A → ℂ} (h : ∀ e ∈ V, IsFr cs χ f e) : IsOpen {m | ∃ e, ∃ he : e ∈ V, m = mkU cs χ e f (h e he)} := by
  rintro e g hg ⟨e₁, he₁, hm⟩
  obtain ⟨rfl, hgf⟩ := (mkU_eq cs).1 hm
  filter_upwards [hV.mem_nhds he₁, (CLRFUNIQ.vc_cont cs).continuousAt.eventually hgf.eventuallyEq_nhds] with e' h1 h2 h3
  exact ⟨e', h1, (mkU_eq cs).2 ⟨rfl, h2⟩⟩

/-- the sheet of a frame is a continuous map -/
theorem sheet_cont {X : Type*} [TopologicalSpace X] {x : X → Reg cs} (hx : Continuous x) {f : (B → ℂ) → A → ℂ} (h : ∀ t, IsFr cs χ f (x t)) : Continuous fun t => mkU cs χ (x t) f (h t) := by
  refine ⟨fun S hS => isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
  filter_upwards [hx.continuousAt.eventually (hS (x t) f (h t) ht)] with t' h1 using h1 (h t')

/-- the frames over a convex set, the index set of the sheets -/
def Idx1 (χ : Bicolouring cs) (A : Type) [Fintype A] (O : Set (B → ℂ)) (e : Reg cs) : Type := {F : (B → ℂ) → A → ℂ // (∀ a, (fun z => F z a) ∈ CLSOL.Sol cs χ O) ∧ IsFr cs χ F e}
instance (O : Set (B → ℂ)) (e : Reg cs) : TopologicalSpace (Idx1 cs χ A O e) := ⊥
instance (O : Set (B → ℂ)) (e : Reg cs) : DiscreteTopology (Idx1 cs χ A O e) := ⟨rfl⟩

section Cov
variable (hM : IsIrreducible M) {O : Set (B → ℂ)} (hO : IsOpen O) (hc : Convex ℝ O) (hm : CLSOL.NoMirror cs O) {e₀ : Reg cs} (he₀ : vc cs e₀.1 ∈ O)
include hM hO hc hm he₀

theorem idx_fr (F : Idx1 cs χ A O e₀) {e : Reg cs} (he : vc cs e.1 ∈ O) : IsFr cs χ F.1 e := isFr_on cs hM hO hc hm (fun z hz a => (F.2.1 a).1 z hz) he₀ he F.2.2

/-- the sheets over `O` -/
def shU (q : {e : Reg cs // vc cs e.1 ∈ O} × Idx1 cs χ A O e₀) : UT cs χ A := mkU cs χ q.1.1 q.2.1 (idx_fr cs hM hO hc hm he₀ q.2 q.1.2)

theorem shU_cont : Continuous (shU cs (χ := χ) (A := A) hM hO hc hm he₀) :=
  continuous_prod_of_discrete_right.2 fun F => sheet_cont cs (x := fun t : {e : Reg cs // vc cs e.1 ∈ O} => t.1) continuous_subtype_val fun t => idx_fr cs hM hO hc hm he₀ F t.2

theorem shU_open : IsOpenMap (shU cs (χ := χ) (A := A) hM hO hc hm he₀) := by
  intro S hS
  have hU : IsOpen {e : Reg cs | vc cs e.1 ∈ O} := hO.preimage (CLRFUNIQ.vc_cont cs)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨e, F⟩, hS', rfl⟩
  have h1 : IsOpen (Subtype.val '' ((fun e' : {e : Reg cs // vc cs e.1 ∈ O} => (e', F)) ⁻¹' S)) := hU.isOpenMap_subtype_val _ (hS.preimage (by fun_prop))
  have h2 : ∀ e' ∈ Subtype.val '' ((fun e' : {e : Reg cs // vc cs e.1 ∈ O} => (e', F)) ⁻¹' S), vc cs e'.1 ∈ O := by rintro _ ⟨e', -, rfl⟩; exact e'.2
  refine Filter.mem_of_superset ((sheet_open cs h1 fun e' he' => idx_fr cs hM hO hc hm he₀ F (h2 e' he')).mem_nhds ⟨e.1, ⟨e, hS', rfl⟩, rfl⟩) ?_
  rintro _ ⟨_, ⟨e', h3, rfl⟩, rfl⟩
  exact ⟨(e', F), h3, rfl⟩

theorem shU_inj : Function.Injective (shU cs (χ := χ) (A := A) hM hO hc hm he₀) := by
  rintro ⟨⟨e, he⟩, F⟩ ⟨⟨e', he'⟩, F'⟩ h
  obtain ⟨h1, h2⟩ := (mkU_eq cs).1 h
  have h1' : e = e' := h1
  subst h1'
  refine Prod.ext rfl (Subtype.ext (funext fun z => funext fun a => ?_))
  by_cases hz : z ∈ O
  · exact eq_on cs hO hc (F.2.1 a).1 (F'.2.1 a).1 he (h2.mono fun y hy => congrFun hy a) hz
  · exact ((F.2.1 a).2 z hz).trans ((F'.2.1 a).2 z hz).symm

theorem shU_range (m : UT cs χ A) (hp : vc cs (UT.pt cs χ m).1 ∈ O) : ∃ q, shU cs hM hO hc hm he₀ q = m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  have he : vc cs e.1 ∈ O := hp
  choose F hF using fun a => (CLSOL.germ_ex cs χ hM hO hc hm he (h.1 a)).exists
  have h1 : (fun z a => F a z) =ᶠ[𝓝 (vc cs e.1)] f := (eventually_all.2 fun a => (hF a).2).mono fun z hz => funext hz
  have h2 : IsFr cs χ (fun z a => F a z) e := isFr_congr cs h1.symm h
  exact ⟨(⟨e, he⟩, ⟨fun z a => F a z, fun a => (hF a).1, isFr_on cs hM hO hc hm (fun z hz a => (hF a).1.1 z hz) he he₀ h2⟩), (mkU_eq cs).2 ⟨rfl, h1⟩⟩

theorem even_cov : IsEvenlyCovered (UT.pt cs χ (A := A)) e₀ (Idx1 cs χ A O e₀) := by
  have hU : IsOpen {e : Reg cs | vc cs e.1 ∈ O} := hO.preimage (CLRFUNIQ.vc_cont cs)
  let Ψ : {e : Reg cs // vc cs e.1 ∈ O} × Idx1 cs χ A O e₀ → UT.pt cs χ (A := A) ⁻¹' {e : Reg cs | vc cs e.1 ∈ O} := fun q => ⟨shU cs hM hO hc hm he₀ q, q.1.2⟩
  have h1 : Continuous Ψ := (shU_cont cs hM hO hc hm he₀).subtype_mk _
  have h2 : Function.Bijective Ψ := ⟨fun q q' h => shU_inj cs hM hO hc hm he₀ (congrArg Subtype.val h), fun m => by
    obtain ⟨q, hq⟩ := shU_range cs hM hO hc hm he₀ m.1 m.2
    exact ⟨q, Subtype.ext hq⟩⟩
  have h3 : IsOpenMap Ψ := fun S hS => by
    have : Ψ '' S = Subtype.val ⁻¹' (shU cs hM hO hc hm he₀ '' S) := by
      ext m; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, h⟩; exact ⟨q, hq, Subtype.ext h⟩
    rw [this]; exact (shU_open cs hM hO hc hm he₀ S hS).preimage continuous_subtype_val
  let H := (Equiv.ofBijective Ψ h2).toHomeomorphOfContinuousOpen h1 h3
  refine ⟨inferInstance, {e : Reg cs | vc cs e.1 ∈ O}, he₀, hU, hU.preimage (pt_cont cs), H.symm, fun m => ?_⟩
  obtain ⟨q, rfl⟩ := H.surjective m
  rw [H.symm_apply_apply]; rfl

end Cov

/-- `Ũ_A → V^reg` is a covering -/
theorem pt_cov (hM : IsIrreducible M) : IsCoveringMap (UT.pt cs χ (A := A)) := fun e => by
  obtain ⟨O, -, h2, h3, h4, h5⟩ := small cs e Filter.univ_mem
  exact (even_cov cs hM h2 h3 h4 h5).to_isEvenlyCovered_preimage

theorem cov_t2 {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {p : E → X} (h : IsCoveringMap p) : T2Space E := ⟨fun x y hxy => by
  by_cases hp : p x = p y
  · exact h.isSeparatedMap x y hp hxy
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hp
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage h.continuous, hV.preimage h.continuous, hx, hy, hd.preimage p⟩⟩

theorem ut_t2 (hM : IsIrreducible M) : T2Space (UT cs χ A) := cov_t2 (pt_cov cs hM)

theorem val_mk (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : UT.val cs χ (mkU cs χ e f h) = f (vc cs e.1) := rfl
theorem pt_mk (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : UT.pt cs χ (mkU cs χ e f h) = e := rfl

/-- near a point `(e, f)` the value is `f` of the place -/
theorem val_near (hM : IsIrreducible M) {e : Reg cs} {f : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e) : ∀ᶠ m in 𝓝 (mkU cs χ e f h), UT.val cs χ m = f (vc cs (UT.pt cs χ m).1) ∧ ∃ h', m = mkU cs χ (UT.pt cs χ m) f h' := by
  obtain ⟨O, -, h2, h3, h4, h5, h6⟩ := isFr_small cs h Filter.univ_mem
  have hU : IsOpen {e : Reg cs | vc cs e.1 ∈ O} := h2.preimage (CLRFUNIQ.vc_cont cs)
  filter_upwards [(sheet_open cs hU fun e' he' => isFr_on cs hM h2 h3 h4 h6 h5 he' h).mem_nhds ⟨e, h5, rfl⟩]
  rintro _ ⟨e', he', rfl⟩
  exact ⟨rfl, _, rfl⟩

/-- the regular points are an open subset of `ℂ^B` -/
theorem vc_open : IsOpenEmbedding fun e : Reg cs => vc cs e.1 := by
  refine ⟨(vcH cs).isEmbedding.comp .subtypeVal, isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨e, rfl⟩
  filter_upwards [reg_nhds cs e] with z hz
  obtain ⟨e', he'⟩ := CLRFUNIQ.reg_of cs hz
  exact ⟨e', he'⟩

/-- the value is a local homeomorphism -/
theorem val_loc (hM : IsIrreducible M) : IsLocalHomeomorph (UT.val cs χ (A := A)) := by
  refine IsLocalHomeomorph.mk _ fun m => ?_
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  haveI : Nonempty (Reg cs) := ⟨e⟩
  obtain ⟨T, hT⟩ := isFr_inv cs hM h
  have hs : HasStrictFDerivAt f (T : (B → ℂ) →L[ℂ] A → ℂ) (vc cs e.1) := by
    rw [hT]; exact (AnalyticAt.pi fun a => (h.1 a).1).hasStrictFDerivAt
  obtain ⟨p1, hp1, hp1'⟩ := (pt_cov cs (χ := χ) (A := A) hM).isLocalHomeomorph (mkU cs χ e f h)
  let p2 := (vc_open cs).toOpenPartialHomeomorph
  let p3 := hs.toOpenPartialHomeomorph f
  obtain ⟨S, hS, hSo, hmS⟩ := eventually_nhds_iff.1 (val_near cs hM h)
  have hx1 : p1 (mkU cs χ e f h) = e := by rw [← hp1']; rfl
  refine ⟨((p1.trans p2).trans p3).restrOpen S hSo, ⟨⟨⟨hp1, by simp [p2]⟩, ?_⟩, hmS⟩, ?_⟩
  · show p2 (p1 (mkU cs χ e f h)) ∈ p3.source
    rw [hx1]; exact hs.mem_toOpenPartialHomeomorph_source
  · intro m hm
    show UT.val cs χ m = f (vc cs (p1 m).1)
    rw [← hp1']; exact (hS m hm.2).1

/-! ### the group action and `U_A` -/

theorem smul_mk (g : W) (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : g • mkU cs χ e f h = mkU cs χ (g • e) (fun z => f (wC cs g⁻¹ z)) (isFr_act cs g h) := rfl

/-- a map to `Ũ_A` is continuous if it is given near each point by one frame -/
theorem cont_iff {X : Type*} [TopologicalSpace X] {φ : X → UT cs χ A} (hp : Continuous fun t => UT.pt cs χ (φ t))
    (h : ∀ t, ∃ f, ∀ᶠ t' in 𝓝 t, ∃ h', φ t' = mkU cs χ (UT.pt cs χ (φ t')) f h') : Continuous φ := by
  refine ⟨fun S hS => isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
  obtain ⟨f, hf⟩ := h t
  obtain ⟨h0, h1⟩ := hf.self_of_nhds
  have h2 : mkU cs χ (UT.pt cs χ (φ t)) f h0 ∈ S := by rw [← h1]; exact ht
  filter_upwards [hf, hp.continuousAt.eventually (hS _ f h0 h2)] with t' ⟨h3, h4⟩ h5
  show φ t' ∈ S
  rw [h4]; exact h5 h3

theorem smul_cont (hM : IsIrreducible M) (g : W) : Continuous fun m : UT cs χ A => g • m := by
  refine cont_iff cs (by simp only [pt_smul]; exact (continuous_const_smul g).comp (pt_cont cs)) fun m => ?_
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine ⟨fun z => f (wC cs g⁻¹ z), ?_⟩
  filter_upwards [val_near cs hM h] with m hm
  obtain ⟨-, h', hm⟩ := hm
  exact ⟨by rw [pt_smul]; exact isFr_act cs g h', by conv_lhs => rw [hm]
                                                     exact (mkU_eq cs).2 ⟨(pt_smul cs g m).symm, .rfl⟩⟩

/-- `W` acts freely on the regular points, and each point has a neighbourhood that is disjoint from its translates -/
theorem reg_disj (hM : IsIrreducible M) (χ : Bicolouring cs) (e : Reg cs) : ∃ U : Set (Reg cs), IsOpen U ∧ e ∈ U ∧ ∀ g : W, ∀ u ∈ U, g • u ∈ U → g = 1 := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  obtain ⟨U, hU, hinj⟩ := CLCOVER.oc_inj (cs := cs) hM χ e
  obtain ⟨V, hVU, hV, heV⟩ := mem_nhds_iff.1 hU
  refine ⟨V, hV, heV, fun g u hu hgu => ?_⟩
  have h1 : g • u = u := hinj (hVU hgu) (hVU hu) ((oc_eq cs).2 ⟨g, rfl⟩)
  exact (preimage_S cs χ hM hω hk hp u.1).2.1 u.2 g (congrArg Subtype.val h1)

end Pf

section UAdef
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (A : Type) [Fintype A]

end UAdef

section Pf2
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

theorem cl_eq {m m' : UT cs χ A} : cl cs χ m = cl cs χ m' ↔ ∃ g : W, g • m' = m := Quotient.eq''
theorem cl_surj (u : UA cs χ A) : ∃ m, cl cs χ m = u := Quotient.exists_rep u
theorem cl_cont : Continuous (cl cs χ (A := A)) := continuous_quot_mk

theorem cl_open (hM : IsIrreducible M) : IsOpenMap (cl cs χ (A := A)) := by
  haveI : ContinuousConstSMul W (UT cs χ A) := ⟨smul_cont cs hM⟩
  exact isOpenMap_quotient_mk'_mul

/-- `Ũ_A → U_A` is a covering -/
theorem cl_quot (hM : IsIrreducible M) : IsQuotientCoveringMap (cl cs χ (A := A)) W := by
  haveI : ContinuousConstSMul W (UT cs χ A) := ⟨smul_cont cs hM⟩
  refine { toIsQuotientMap := isQuotientMap_quotient_mk', continuous_const_smul := fun g => continuous_const_smul g, apply_eq_iff_mem_orbit := fun {u v} => cl_eq cs, disjoint := fun m => ?_ }
  obtain ⟨U, hU, he, h⟩ := reg_disj cs hM χ (UT.pt cs χ m)
  refine ⟨UT.pt cs χ ⁻¹' U, (hU.preimage (pt_cont cs)).mem_nhds he, fun g ⟨u, ⟨v, hv, hvu⟩, hu⟩ => h g _ hv ?_⟩
  rw [← pt_smul]
  have h1 : g • v = u := hvu
  rw [h1]; exact hu

theorem cl_cov (hM : IsIrreducible M) : IsCoveringMap (cl cs χ (A := A)) := (cl_quot cs hM).isCoveringMap

theorem uval_loc (hM : IsIrreducible M) : IsLocalHomeomorph (UA.val cs χ (A := A)) := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ, ← Set.range_eq_univ.2 (cl_surj cs (χ := χ) (A := A)), ← Set.image_univ]
  exact IsLocalHomeomorphOn.of_comp_right ((val_loc cs hM).isLocalHomeomorphOn) ((cl_cov cs hM).isLocalHomeomorph.isLocalHomeomorphOn)

theorem oc_openMap : IsOpenMap (oc cs) := (oc_quot cs).isOpenMap

/-- `U_A → U` is a covering -/
theorem pl_cov (hM : IsIrreducible M) : IsCoveringMap (UA.pl cs χ (A := A)) := by
  intro o
  obtain ⟨e, rfl⟩ := oc_surj cs o
  obtain ⟨U, hU, heU, hdis⟩ := reg_disj cs hM χ e
  obtain ⟨O, h1, h2, h3, h4, h5⟩ := small cs e ((vc_open cs).isOpenMap.image_mem_nhds (hU.mem_nhds heU))
  have hOU : ∀ u : Reg cs, vc cs u.1 ∈ O → u ∈ U := fun u hu => by
    obtain ⟨u', hu', h⟩ := h1 hu
    rwa [← (vc_open cs).injective h]
  let S := {e : Reg cs // vc cs e.1 ∈ O}
  have hS : IsOpen {e : Reg cs | vc cs e.1 ∈ O} := h2.preimage (CLRFUNIQ.vc_cont cs)
  let α : S → Orb cs := fun u => oc cs u.1
  have hα : IsOpenEmbedding α := by
    refine .of_continuous_injective_isOpenMap ((oc_cont cs).comp continuous_subtype_val) (fun u v huv => ?_) ((oc_openMap cs).comp (hS.isOpenMap_subtype_val))
    obtain ⟨g, hg⟩ := (oc_eq' cs).1 huv
    have h6 : g = 1 := hdis g v.1 (hOU _ v.2) (by have : g • v.1 = u.1 := hg; rw [this]; exact hOU _ u.2)
    refine Subtype.ext ?_
    have : g • v.1 = u.1 := hg
    rw [← this, h6, one_smul]
  let β : S × Idx1 cs χ A O e → UA cs χ A := fun q => cl cs χ (shU cs hM h2 h3 h4 h5 q)
  have hpl : ∀ q, UA.pl cs χ (β q) = α q.1 := fun q => rfl
  have hβ : IsOpenEmbedding β := by
    refine .of_continuous_injective_isOpenMap ((cl_cont cs).comp (shU_cont cs hM h2 h3 h4 h5)) (fun q q' h => ?_) ((cl_open cs hM).comp (shU_open cs hM h2 h3 h4 h5))
    have h6 : q.1 = q'.1 := hα.injective (by rw [← hpl, ← hpl, h])
    obtain ⟨g, hg⟩ := (cl_eq cs).1 h
    have h7 : g • q'.1.1 = q.1.1 := by have := congrArg (UT.pt cs χ) hg; rwa [pt_smul] at this
    have h8 : g = 1 := hdis g _ (hOU _ q'.1.2) (by rw [h7]; exact hOU _ q.1.2)
    rw [h8, one_smul] at hg
    exact (shU_inj cs hM h2 h3 h4 h5 hg).symm
  have hr : Set.range β = UA.pl cs χ ⁻¹' Set.range α := by
    ext u; constructor
    · rintro ⟨q, rfl⟩; exact ⟨q.1, (hpl q).symm⟩
    · rintro ⟨s, hs⟩
      obtain ⟨m, rfl⟩ := cl_surj cs u
      obtain ⟨g, hg⟩ := (oc_eq' cs).1 hs
      have h9 : UT.pt cs χ (g • m) = s.1 := by rw [pt_smul]; exact hg
      obtain ⟨q, hq⟩ := shU_range cs hM h2 h3 h4 h5 (g • m) (by rw [h9]; exact s.2)
      exact ⟨q, (cl_eq cs).2 ⟨g, hq.symm⟩⟩
  let Hα := hα.isEmbedding.toHomeomorph
  let Hβ := (hβ.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Idx1 cs χ A O e) ⟨inferInstance, Set.range α, ⟨⟨e, h5⟩, rfl⟩, hα.isOpen_range, by rw [← hr]; exact hβ.isOpen_range, Hβ.symm.trans (Hα.prodCongr (Homeomorph.refl _)), fun u => ?_⟩
  obtain ⟨q, rfl⟩ := Hβ.surjective u
  show ((Hα.prodCongr (Homeomorph.refl _)) (Hβ.symm (Hβ q))).1.1 = _
  rw [Hβ.symm_apply_apply]; rfl

theorem ua_t2 (hM : IsIrreducible M) : T2Space (UA cs χ A) := by
  haveI := (CLMAXI.orb_top hM χ).2.2
  exact cov_t2 (pl_cov cs hM)

end Pf2
end FLISO1
end PartB1

section PartC1
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

/-- two maps with the same values that agree at one point are equal -/
theorem lift_uniq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] {v : Y → Z} (hv : IsLocalHomeomorph v) {S : Set X} (hS : IsPreconnected S) {F F' : X → Y}
    (hF : ContinuousOn F S) (hF' : ContinuousOn F' S) (h : ∀ s ∈ S, v (F s) = v (F' s)) {s₀ : X} (h0 : s₀ ∈ S) (h1 : F s₀ = F' s₀) : Set.EqOn F F' S := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have h2 := IsSeparatedMap.eq_of_comp_eq (T2Space.isSeparatedMap v) hv.isLocallyInjective (continuousOn_iff_continuous_domRestrict.1 hF) (continuousOn_iff_continuous_domRestrict.1 hF') (funext fun s => h s.1 s.2) ⟨s₀, h0⟩ h1
  exact fun s hs => congrFun h2 ⟨s, hs⟩

/-- uniq (3) -/
theorem uniq3 (hM : IsIrreducible M) {U' : Set (UA cs χ A)} {J : Set ℝ} (hJ : J.OrdConnected) {P : ℝ → UA cs χ A → UA cs χ A} {p : ℝ → (A → ℂ) → A → ℂ} (hP : ContinuousOn (fun q : ℝ × UA cs χ A => P q.1 q.2) (J ×ˢ U'))
    (hv : ∀ r ∈ J, ∀ m ∈ U', UA.val cs χ (P r m) = p r (UA.val cs χ m)) {r₀ : ℝ} (hr₀ : r₀ ∈ J) (h0 : ∀ m ∈ U', P r₀ m = m) {N : Set (A → ℂ)} {F : (A → ℂ) → UA cs χ A} (hF : IsFlatM cs χ N F) (hFU : ∀ w ∈ N, F w ∈ U')
    {w : A → ℂ} (hw : ∀ r ∈ J, p r w ∈ N) (hwN : w ∈ N) : ∀ r ∈ J, F (p r w) = P r (F w) := by
  haveI := ua_t2 cs hM (χ := χ) (A := A)
  have h1 : ContinuousOn (fun r => P r (F w)) J := hP.comp (f := fun r : ℝ => (r, F w)) (by fun_prop) fun r hr => ⟨hr, hFU w hwN⟩
  have h2 : ∀ r ∈ J, UA.val cs χ (P r (F w)) = p r w := fun r hr => by rw [hv r hr _ (hFU w hwN), hF.2 w hwN]
  have h3 : ContinuousOn (fun r => p r w) J := ((uval_loc cs hM).continuous.comp_continuousOn h1).congr fun r hr => (h2 r hr).symm
  have h4 : p r₀ w = w := by rw [← h2 r₀ hr₀, h0 _ (hFU w hwN), hF.2 w hwN]
  exact lift_uniq (uval_loc cs hM) hJ.isPreconnected (hF.1.comp h3 hw) h1 (fun r hr => by rw [h2 r hr]; exact hF.2 _ (hw r hr)) hr₀ (by show F (p r₀ w) = P r₀ (F w); rw [h4, h0 _ (hFU w hwN)])

/-- the place of a flat map is locally the inverse of a frame -/
theorem place_inv (hM : IsIrreducible M) {N : Set (A → ℂ)} (hN : IsOpen N) {F : (A → ℂ) → UA cs χ A} (hF : IsFlatM cs χ N F) {w₀ : A → ℂ} (hw : w₀ ∈ N) {e₀ : Reg cs} {f : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e₀) (h0 : F w₀ = cl cs χ (mkU cs χ e₀ f h)) :
    ∃ x : (A → ℂ) → Reg cs, x w₀ = e₀ ∧ (∀ᶠ w in 𝓝 w₀, ContinuousAt x w ∧ (∃ h', F w = cl cs χ (mkU cs χ (x w) f h')) ∧ UA.pl cs χ (F w) = oc cs (x w) ∧ f (vc cs (x w).1) = w) ∧ ∀ᶠ e in 𝓝 e₀, x (f (vc cs e.1)) = e := by
  obtain ⟨q, hq, hq'⟩ := (cl_cov cs (χ := χ) (A := A) hM).isLocalHomeomorph (mkU cs χ e₀ f h)
  have hcl : ∀ m, q m = cl cs χ m := fun m => by rw [← hq']
  let τ : (A → ℂ) → UT cs χ A := fun w => q.symm (F w)
  have hFw : F w₀ ∈ q.target := by rw [h0, ← hcl]; exact q.map_source hq
  have hτ0 : τ w₀ = mkU cs χ e₀ f h := by show q.symm (F w₀) = _; rw [h0, ← hcl]; exact q.left_inv hq
  have hFc : ∀ w ∈ N, ContinuousAt F w := fun w hw => hF.1.continuousAt (hN.mem_nhds hw)
  have hT : ∀ᶠ w in 𝓝 w₀, w ∈ N ∧ F w ∈ q.target := (hN.eventually_mem hw).and ((hFc _ hw).eventually (q.open_target.eventually_mem hFw))
  have hτc : ∀ w, w ∈ N ∧ F w ∈ q.target → ContinuousAt τ w := fun w hw => ContinuousAt.comp (f := F) (q.continuousAt_symm hw.2) (hFc w hw.1)
  have hτF : ∀ w, F w ∈ q.target → cl cs χ (τ w) = F w := fun w hw => by rw [← hcl]; exact q.right_inv hw
  have hn : ∀ᶠ w in 𝓝 w₀, UT.val cs χ (τ w) = f (vc cs (UT.pt cs χ (τ w)).1) ∧ ∃ h', τ w = mkU cs χ (UT.pt cs χ (τ w)) f h' :=
    (hτc w₀ hT.self_of_nhds).eventually (by rw [hτ0]; exact val_near cs hM h)
  have hv : ∀ w, w ∈ N ∧ F w ∈ q.target → UT.val cs χ (τ w) = w := fun w hw => by
    have h1 : UA.val cs χ (cl cs χ (τ w)) = w := by rw [hτF w hw.2]; exact hF.2 w hw.1
    exact h1
  refine ⟨fun w => UT.pt cs χ (τ w), by show UT.pt cs χ (τ w₀) = _; rw [hτ0]; rfl, ?_, ?_⟩
  · filter_upwards [hT, hn] with w h1 ⟨h2, h3, h4⟩
    refine ⟨(pt_cont cs).continuousAt.comp (hτc w h1), ⟨h3, by rw [← h4, hτF w h1.2]⟩, ?_, by rw [← h2]; exact hv w h1⟩
    rw [← hτF w h1.2]; rfl
  · obtain ⟨V, hVo, hVm, hinj⟩ := (val_loc cs (χ := χ) (A := A) hM).isLocallyInjective (mkU cs χ e₀ f h)
    have hV : V ∈ 𝓝 (mkU cs χ e₀ f h) := hVo.mem_nhds hVm
    have hfc : Tendsto (fun e : Reg cs => f (vc cs e.1)) (𝓝 e₀) (𝓝 w₀) := by
      have h1 : f (vc cs e₀.1) = w₀ := by have := hF.2 w₀ hw; rw [h0] at this; exact this
      rw [← h1]
      exact ContinuousAt.comp (f := fun e : Reg cs => vc cs e.1) (AnalyticAt.pi fun a => (h.1 a).1).continuousAt (CLRFUNIQ.vc_cont cs).continuousAt
    have h5 : ∀ᶠ e in 𝓝 e₀, ∀ h' : IsFr cs χ f e, mkU cs χ e f h' ∈ V := hVo e₀ f h hVm
    filter_upwards [isFr_ev cs hM h, h5, hfc.eventually hT, hfc.eventually ((hτc w₀ hT.self_of_nhds).eventually (by rw [hτ0]; exact hV))] with e h1 h2 h3 h4
    have h6 : τ (f (vc cs e.1)) = mkU cs χ e f h1 := hinj h4 (h2 h1) (by rw [hv _ h3]; rfl)
    show UT.pt cs χ (τ (f (vc cs e.1))) = e
    rw [h6]; rfl

/-- a tuple of period functions with an invertible derivative is a frame -/
theorem isFr_of_inv {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h1 : ∀ a, IsSol cs χ (fun z => f z a) (vc cs e.1)) (h2 : (fderiv ℂ f (vc cs e.1)).IsInvertible) : IsFr cs χ f e := by
  classical
  refine ⟨h1, fun g hg => ?_⟩
  have hd : ∀ a, DifferentiableAt ℂ (fun z => f z a) (vc cs e.1) := fun a => (h1 a).1.differentiableAt
  obtain ⟨T, hT⟩ := h2
  have hT' : ∀ v a, T v a = fderiv ℂ (fun z => f z a) (vc cs e.1) v := fun v a => by
    rw [← ContinuousLinearEquiv.coe_coe, hT, fderiv_apply (differentiableAt_pi.2 hd)]; rfl
  have hsum : ∀ c : A → ℂ, ∀ v, fderiv ℂ (fun z => ∑ a, c a * f z a) (vc cs e.1) v = ∑ a, c a * T v a := fun c v => by
    rw [(HasFDerivAt.fun_sum fun a _ => (hd a).hasFDerivAt.const_mul (c a)).fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hT']
  let l : (A → ℂ) →ₗ[ℂ] ℂ := (fderiv ℂ g (vc cs e.1)).toLinearMap.comp T.symm.toLinearEquiv.toLinearMap
  have hl : ∀ y, l y = ∑ a, l (Pi.single a 1) * y a := fun y => by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ l y]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_eq_mul, mul_comm]; congr 2; funext b; simp [Pi.single_apply, eq_comm]
  have hlT : ∀ v, l (T v) = fderiv ℂ g (vc cs e.1) v := fun v => by
    show fderiv ℂ g (vc cs e.1) (T.symm (T v)) = _
    rw [T.symm_apply_apply]
  have hm : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (vc cs e.1) ≠ 0 := fun u hu => (reg_nhds cs e |> mem_of_mem_nhds) u.1 (by classical exact Finset.mem_filter.2 ⟨u.2, hu⟩)
  refine ⟨fun a => l (Pi.single a 1), ?_, fun c hc => ?_⟩
  · obtain ⟨h3, h4⟩ := CLSOL.isSol_lin cs χ hg (sol_sum cs χ Finset.univ h1 fun a => l (Pi.single a 1)) 1 (-1)
    have h5 := sol_zero cs χ h3 hm (by
      rw [h4]; ext v
      have h6 := hsum (fun a => l (Pi.single a 1)) v
      rw [← hl, hlT] at h6
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, h6]; simp)
    exact h5.mono fun z hz => by linear_combination hz
  · have h3 : ∀ y, ∑ a, c a * y a = l y := fun y => by
      obtain ⟨v, rfl⟩ := T.surjective y
      rw [← hsum, ← (show g =ᶠ[𝓝 (vc cs e.1)] _ from hc).fderiv_eq, hlT]
    funext a
    rw [← h3]; simp [Pi.single_apply]

theorem isFr_iff (hM : IsIrreducible M) {f : (B → ℂ) → A → ℂ} {e : Reg cs} : IsFr cs χ f e ↔ (∀ a, IsSol cs χ (fun z => f z a) (vc cs e.1)) ∧ (fderiv ℂ f (vc cs e.1)).IsInvertible :=
  ⟨fun h => ⟨h.1, isFr_inv cs hM h⟩, fun h => isFr_of_inv cs h.1 h.2⟩

theorem isFr_frame (hM : IsIrreducible M) {f : (B → ℂ) → B → ℂ} {e : Reg cs} : IsFr cs χ f e ↔ CLMAXI.IsFrame cs χ f e := isFr_iff cs hM

/-- a linear bijection maps frames to frames -/
theorem isFr_lin (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) : IsFr cs χ (fun z => L (f z)) e := by
  classical
  have hd : DifferentiableAt ℂ f (vc cs e.1) := (AnalyticAt.pi fun a => (h.1 a).1).differentiableAt
  refine isFr_of_inv cs (fun a => ?_) ?_
  · refine CLSOL.isSol_congr cs χ (.of_forall fun z => ?_) (sol_sum cs χ Finset.univ h.1 fun b => L (Pi.single b 1) a)
    show _ = L (f z) a
    conv_rhs => rw [show f z = ∑ b, f z b • (Pi.single b (1 : ℂ) : A → ℂ) from (by funext c; simp [Finset.sum_apply, Pi.single_apply])]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · obtain ⟨T, hT⟩ := isFr_inv cs hM h
    refine ⟨T.trans L, ?_⟩
    have := (L.hasFDerivAt.comp (vc cs e.1) hd.hasFDerivAt).fderiv
    rw [← hT] at this
    exact this.symm

/-! ### the scaling -/
/-- the exponent `L/2 = (h+2)/2` -/
noncomputable def kp (χ : Bicolouring cs) : ℂ := ((χ.order : ℂ) + 2) / 2

/-- `e^t e` for a regular point `e` -/
noncomputable def mvR (t : ℂ) (e : Reg cs) : Reg cs := ⟨mv cs t e.1, fun g hg h => e.2 g hg (mv_inj cs (s := t) (e := g • e.1) (by rw [← mv_smul]; exact h))⟩

theorem vc_mvR (t : ℂ) (e : Reg cs) : vc cs (mvR cs t e).1 = Complex.exp t • vc cs e.1 := vc_mv cs t e.1
theorem mvR_cont : Continuous fun q : ℂ × Reg cs => mvR cs q.1 q.2 := Continuous.subtype_mk ((mv_cont cs).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
theorem mvR_zero (e : Reg cs) : mvR cs 0 e = e := Subtype.ext (mv_zero cs e.1)
theorem mvR_add (s t : ℂ) (e : Reg cs) : mvR cs (s + t) e = mvR cs s (mvR cs t e) := Subtype.ext (mv_add cs s t e.1)
theorem mvR_smul (g : W) (s : ℂ) (e : Reg cs) : g • mvR cs s e = mvR cs s (g • e) := Subtype.ext (mv_smul cs g s e.1)

/-- a period function is homogeneous near its point -/
theorem hom_loc {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f z₀) : ∀ᶠ q : ℂ × (B → ℂ) in 𝓝 (0, z₀), f (Complex.exp q.1 • q.2) = Complex.exp (kp cs χ * q.1) * f q.2 := by
  have hc : Tendsto (fun q : ℂ × (B → ℂ) => Complex.exp q.1 • q.2) (𝓝 (0, z₀)) (𝓝 z₀) := by
    have : Continuous fun q : ℂ × (B → ℂ) => Complex.exp q.1 • q.2 := by fun_prop
    simpa using this.tendsto (0, z₀)
  have h1 := hc.eventually (CLMAXI.sol_ev hf)
  rw [nhds_prod_eq] at h1 ⊢
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hP
  refine Filter.eventually_prod_iff.2 ⟨fun s => s ∈ Metric.ball (0 : ℂ) r, Metric.ball_mem_nhds _ hr, Q, hQ, fun {s} hs {z} hz => ?_⟩
  let φ : ℂ → ℂ := fun s => Complex.exp (-(kp cs χ * s)) * f (Complex.exp s • z)
  have hd : ∀ s ∈ Metric.ball (0 : ℂ) r, HasDerivAt φ 0 s := fun s hs => by
    have h2 := hPQ (hb s hs) hz
    have h3 : HasDerivAt (fun s : ℂ => Complex.exp s • z) (Complex.exp s • z) s := (Complex.hasDerivAt_exp s).smul_const z
    have h4 := (h2.1.differentiableAt.hasFDerivAt).comp_hasDerivAt s h3
    have h5 : fderiv ℂ f (Complex.exp s • z) (Complex.exp s • z) = kp cs χ * f (Complex.exp s • z) := (h2.2.self_of_nhds).2
    rw [h5] at h4
    have h6 : HasDerivAt (fun s : ℂ => Complex.exp (-(kp cs χ * s))) (Complex.exp (-(kp cs χ * s)) * -(kp cs χ)) s := by
      have := ((hasDerivAt_id s).const_mul (kp cs χ)).neg.cexp
      simpa using this
    refine (h6.mul h4).congr_deriv ?_
    simp only [Function.comp]; ring
  have h7 := (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := φ) (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => by
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hs]
    have := (hd s hs).hasFDerivAt.fderiv
    rw [this]; ext; simp) hs (Metric.mem_ball_self hr)
  have h8 : Complex.exp (-(kp cs χ * s)) * f (Complex.exp s • z) = f z := by simpa [φ] using h7
  show f (Complex.exp s • z) = Complex.exp (kp cs χ * s) * f z
  rw [← h8, ← mul_assoc, ← Complex.exp_add]; simp

/-- the frame `f` continued along `e^{rt} e` -/
noncomputable def scF (χ : Bicolouring cs) (t : ℂ) (f : (B → ℂ) → A → ℂ) : (B → ℂ) → A → ℂ := fun z a => Complex.exp (kp cs χ * t) * f (Complex.exp (-t) • z) a

theorem isFr_sc (hM : IsIrreducible M) (t : ℂ) {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) : IsFr cs χ (scF cs χ t f) (mvR cs t e) := by
  have hz : Complex.exp (-t) • vc cs (mvR cs t e).1 = vc cs e.1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
  let D : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.smulLeft (Units.mk0 (Complex.exp (-t)) (Complex.exp_ne_zero _))
  let K : (A → ℂ) ≃L[ℂ] (A → ℂ) := ContinuousLinearEquiv.smulLeft (Units.mk0 (Complex.exp (kp cs χ * t)) (Complex.exp_ne_zero _))
  have hD : ∀ z, D z = Complex.exp (-t) • z := fun z => rfl
  have hg : IsFr cs χ (fun z => f (Complex.exp (-t) • z)) (mvR cs t e) := by
    refine isFr_of_inv cs (fun a => REDUCE.sol_scale (Complex.exp (-t)) (f := fun z => f z a) (by rw [hz]; exact h.1 a)) ?_
    obtain ⟨T, hT⟩ := isFr_inv cs hM h
    have hd : DifferentiableAt ℂ f (D (vc cs (mvR cs t e).1)) := by rw [hD, hz]; exact (AnalyticAt.pi fun a => (h.1 a).1).differentiableAt
    refine ⟨D.trans T, ?_⟩
    have := (hd.hasFDerivAt.comp _ D.hasFDerivAt).fderiv
    rw [hD, hz, ← hT] at this
    exact this.symm
  exact isFr_lin cs hM K hg

end U
end FLISO1P
end PartC1

section PartC2
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

theorem wC_sm (g : W) (c : ℂ) (z : B → ℂ) : wC cs g (c • z) = c • wC cs g z := map_smul _ _ _

/-- a map of `Ũ_A` given on the pairs -/
noncomputable def UT.map {t : Reg cs → Reg cs} {Φ : ((B → ℂ) → A → ℂ) → (B → ℂ) → A → ℂ} (h1 : ∀ e f, IsFr cs χ f e → IsFr cs χ (Φ f) (t e))
    (h2 : ∀ e f f', IsFr cs χ f e → f =ᶠ[𝓝 (vc cs e.1)] f' → Φ f =ᶠ[𝓝 (vc cs (t e).1)] Φ f') : UT cs χ A → UT cs χ A :=
  Quotient.lift (fun q : FrPre cs χ A => mkU cs χ (t q.1.1) (Φ q.1.2) (h1 _ _ q.2)) fun q q' h => by
    obtain ⟨⟨e, f⟩, hf⟩ := q
    obtain ⟨⟨e', f'⟩, hf'⟩ := q'
    obtain ⟨h3, h4⟩ := h
    have h1' : e = e' := h3
    subst h1'
    exact (mkU_eq cs).2 ⟨rfl, h2 _ _ _ hf h4⟩

/-- `M (e, f) = (e, M f)` -/
noncomputable def UT.mat (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) : UT cs χ A → UT cs χ A :=
  UT.map cs (t := id) (Φ := fun f z => L (f z)) (fun e f h => isFr_lin cs hM L h) fun e f f' _ h => h.mono fun z hz => by simp only [hz]

/-- `(e^t e, f)`, with `f` continued -/
noncomputable def UT.sc (hM : IsIrreducible M) (t : ℂ) : UT cs χ A → UT cs χ A :=
  UT.map cs (t := mvR cs t) (Φ := scF cs χ t) (fun e f h => isFr_sc cs hM t h) fun e f f' _ h => by
    have hz : Complex.exp (-t) • vc cs (mvR cs t e).1 = vc cs e.1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
    have t1 : Tendsto (fun z : B → ℂ => Complex.exp (-t) • z) (𝓝 (vc cs (mvR cs t e).1)) (𝓝 (vc cs e.1)) := by rw [← hz]; exact (continuous_const_smul _).tendsto _
    filter_upwards [t1.eventually h] with z hz
    funext a; simp only [scF, hz]

theorem mat_mk (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : UT.mat cs hM L (mkU cs χ e f h) = mkU cs χ e (fun z => L (f z)) (isFr_lin cs hM L h) := rfl
theorem sc_mk (hM : IsIrreducible M) (t : ℂ) (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : UT.sc cs hM t (mkU cs χ e f h) = mkU cs χ (mvR cs t e) (scF cs χ t f) (isFr_sc cs hM t h) := rfl

theorem pt_mat (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (m : UT cs χ A) : UT.pt cs χ (UT.mat cs hM L m) = UT.pt cs χ m := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem pt_sc (hM : IsIrreducible M) (t : ℂ) (m : UT cs χ A) : UT.pt cs χ (UT.sc cs hM t m) = mvR cs t (UT.pt cs χ m) := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem val_mat (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (m : UT cs χ A) : UT.val cs χ (UT.mat cs hM L m) = L (UT.val cs χ m) := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem val_sc (hM : IsIrreducible M) (t : ℂ) (m : UT cs χ A) : UT.val cs χ (UT.sc cs hM t m) = Complex.exp (kp cs χ * t) • UT.val cs χ m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  have hz : Complex.exp (-t) • vc cs (mvR cs t e).1 = vc cs e.1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
  funext a
  show Complex.exp (kp cs χ * t) * f (Complex.exp (-t) • vc cs (mvR cs t e).1) a = _
  rw [hz]; rfl

theorem mat_smul (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (g : W) (m : UT cs χ A) : UT.mat cs hM L (g • m) = g • UT.mat cs hM L m := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem sc_smul (hM : IsIrreducible M) (t : ℂ) (g : W) (m : UT cs χ A) : UT.sc cs hM t (g • m) = g • UT.sc cs hM t m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine (mkU_eq cs).2 ⟨(mvR_smul cs g t e).symm, .of_forall fun z => funext fun a => ?_⟩
  show Complex.exp (kp cs χ * t) * f (wC cs g⁻¹ (Complex.exp (-t) • z)) a = Complex.exp (kp cs χ * t) * f (Complex.exp (-t) • wC cs g⁻¹ z) a
  rw [wC_sm]

theorem sc_zero (hM : IsIrreducible M) (m : UT cs χ A) : UT.sc cs hM 0 m = m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  exact (mkU_eq cs).2 ⟨mvR_zero cs e, .of_forall fun z => funext fun a => by simp [scF]⟩
theorem sc_add (hM : IsIrreducible M) (s t : ℂ) (m : UT cs χ A) : UT.sc cs hM (s + t) m = UT.sc cs hM s (UT.sc cs hM t m) := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine (mkU_eq cs).2 ⟨mvR_add cs s t e, .of_forall fun z => funext fun a => ?_⟩
  simp only [scF]
  rw [← mul_assoc, ← Complex.exp_add, smul_smul, ← Complex.exp_add]
  congr 2 <;> [ring_nf; (congr 2; ring_nf)]
theorem mat_mul (hM : IsIrreducible M) (L L' : (A → ℂ) ≃L[ℂ] (A → ℂ)) (m : UT cs χ A) : UT.mat cs hM (L * L') m = UT.mat cs hM L (UT.mat cs hM L' m) := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem mat_one (hM : IsIrreducible M) (m : UT cs χ A) : UT.mat cs hM 1 m = m := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem mat_sc (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (t : ℂ) (m : UT cs χ A) : UT.mat cs hM L (UT.sc cs hM t m) = UT.sc cs hM t (UT.mat cs hM L m) := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine (mkU_eq cs).2 ⟨rfl, .of_forall fun z => ?_⟩
  show L (Complex.exp (kp cs χ * t) • f (Complex.exp (-t) • z)) = Complex.exp (kp cs χ * t) • L (f (Complex.exp (-t) • z))
  exact map_smul _ _ _

theorem mat_cont (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) : Continuous (UT.mat cs (χ := χ) hM L) := by
  refine cont_iff cs (by simp only [pt_mat]; exact pt_cont cs) fun m => ?_
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine ⟨fun z => L (f z), ?_⟩
  filter_upwards [val_near cs hM h] with m ⟨_, h', hm⟩
  exact ⟨by rw [pt_mat]; exact isFr_lin cs hM L h', (congrArg (UT.mat cs hM L) hm).trans ((mkU_eq cs).2 ⟨(pt_mat cs hM L m).symm, .rfl⟩)⟩

theorem sc_cont (hM : IsIrreducible M) : Continuous fun q : ℂ × UT cs χ A => UT.sc cs hM q.1 q.2 := by
  refine cont_iff cs (by simp only [pt_sc]; exact (mvR_cont cs).comp (continuous_fst.prodMk ((pt_cont cs).comp continuous_snd))) ?_
  rintro ⟨t₀, m⟩
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine ⟨scF cs χ t₀ f, ?_⟩
  -- `f` is homogeneous near `e`
  have h1 : ∀ᶠ q : ℂ × (B → ℂ) in 𝓝 (0, vc cs e.1), ∀ a, f (Complex.exp q.1 • q.2) a = Complex.exp (kp cs χ * q.1) * f q.2 a := eventually_all.2 fun a => hom_loc cs (h.1 a)
  have t1 : Tendsto (fun q : ℂ × UT cs χ A => ((q.1 - t₀, vc cs (UT.pt cs χ q.2).1) : ℂ × (B → ℂ))) (𝓝 (t₀, mkU cs χ e f h)) (𝓝 (0, vc cs e.1)) := by
    have : Continuous fun q : ℂ × UT cs χ A => ((q.1 - t₀, vc cs (UT.pt cs χ q.2).1) : ℂ × (B → ℂ)) := (continuous_fst.sub continuous_const).prodMk ((CLRFUNIQ.vc_cont cs).comp ((pt_cont cs).comp continuous_snd))
    have h2 : Tendsto _ _ (𝓝 ((t₀ - t₀, vc cs e.1) : ℂ × (B → ℂ))) := this.tendsto (t₀, mkU cs χ e f h)
    rwa [sub_self] at h2
  filter_upwards [t1.eventually h1.eventually_nhds, continuous_snd.continuousAt.eventually (val_near cs hM h)] with ⟨t, m⟩ h2 ⟨_, h3, h4⟩
  -- the two frames agree near the point `e^t e'`
  have h5 : scF cs χ t f =ᶠ[𝓝 (vc cs (mvR cs t (UT.pt cs χ m)).1)] scF cs χ t₀ f := by
    have hz : Complex.exp (-t) • vc cs (mvR cs t (UT.pt cs χ m)).1 = vc cs (UT.pt cs χ m).1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
    have t2 : Tendsto (fun y : B → ℂ => ((t - t₀, Complex.exp (-t) • y) : ℂ × (B → ℂ))) (𝓝 (vc cs (mvR cs t (UT.pt cs χ m)).1)) (𝓝 (t - t₀, vc cs (UT.pt cs χ m).1)) := by
      rw [← hz]; exact (Continuous.prodMk continuous_const (continuous_const_smul _)).tendsto _
    filter_upwards [t2.eventually h2] with y hy
    funext a
    have h6 := hy a
    simp only [smul_smul, ← Complex.exp_add] at h6
    simp only [scF]
    rw [show -t₀ = t - t₀ + -t by ring, h6, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have h4' : m = mkU cs χ (UT.pt cs χ m) f h3 := h4
  have h7 : UT.sc cs hM t m = mkU cs χ (mvR cs t (UT.pt cs χ m)) (scF cs χ t f) (isFr_sc cs hM t h3) := congrArg (UT.sc cs hM t) h4'
  have h8 := isFr_congr cs h5 (isFr_sc cs hM t h3)
  exact ⟨by show IsFr cs χ (scF cs χ t₀ f) (UT.pt cs χ (UT.sc cs hM t m)); rw [pt_sc]; exact h8, h7.trans ((mkU_eq cs).2 ⟨(pt_sc cs hM t m).symm, h5⟩)⟩

/-! ### the maps of `U_A` -/
/-- a map of `Ũ_A` that commutes with `W` induces a map of `U_A` -/
noncomputable def UA.dn (φ : UT cs χ A → UT cs χ A) (h : ∀ (g : W) m, φ (g • m) = g • φ m) : UA cs χ A → UA cs χ A := Quotient.map φ fun m m' ⟨g, hg⟩ => ⟨g, by
  have h1 : g • m' = m := hg
  show g • φ m' = φ m
  rw [← h, h1]⟩

theorem dn_cl (φ : UT cs χ A → UT cs χ A) (h : ∀ (g : W) m, φ (g • m) = g • φ m) (m : UT cs χ A) : UA.dn cs φ h (cl cs χ m) = cl cs χ (φ m) := rfl

/-- joint continuity goes down to `U_A` -/
theorem dn_cont {X : Type*} [TopologicalSpace X] (hM : IsIrreducible M) {φ : X → UT cs χ A → UT cs χ A} (h : ∀ t (g : W) m, φ t (g • m) = g • φ t m) {S : Set X} (hc : ContinuousOn (fun q : X × UT cs χ A => φ q.1 q.2) (S ×ˢ Set.univ)) :
    ContinuousOn (fun q : X × UA cs χ A => UA.dn cs (φ q.1) (h q.1) q.2) (S ×ˢ Set.univ) := by
  have ho : IsOpenQuotientMap (Prod.map (id : X → X) (cl cs χ (A := A))) := IsOpenQuotientMap.id.prodMap ⟨cl_surj cs, cl_cont cs, cl_open cs hM⟩
  rintro ⟨t, u⟩ hq
  obtain ⟨m, rfl⟩ := cl_surj cs u
  have h1 : ContinuousWithinAt (fun q : X × UT cs χ A => cl cs χ (φ q.1 q.2)) (S ×ˢ Set.univ) (t, m) := (cl_cont cs).continuousAt.comp_continuousWithinAt (hc (t, m) ⟨hq.1, trivial⟩)
  intro V hV
  have h2 := h1 hV
  rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h2 ⊢
  obtain ⟨T, hT, hTV⟩ := h2
  refine ⟨Prod.map id (cl cs χ (A := A)) '' T, ho.isOpenMap.image_mem_nhds hT, ?_⟩
  rintro _ ⟨⟨⟨t', m'⟩, hm', rfl⟩, h3⟩
  exact hTV ⟨hm', h3.1, trivial⟩

end U
end FLISO1P
end PartC2

section PartC3
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

end Def

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

/-- period functions near a path are determined by one germ -/
theorem cont_uniq {γ : ℝ → Reg cs} {F F' : ℝ → (B → ℂ) → ℂ} (hγ : ContinuousOn γ (Set.Icc 0 1)) (h : IsCont cs χ γ F) (h' : IsCont cs χ γ F') (h0 : F 0 =ᶠ[𝓝 (vc cs (γ 0).1)] F' 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, F s =ᶠ[𝓝 (vc cs (γ s).1)] F' s := by
  intro s hs
  refine (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂' (fun s s' => (F s =ᶠ[𝓝 (vc cs (γ s).1)] F' s) → F s' =ᶠ[𝓝 (vc cs (γ s').1)] F' s') (fun s hs => ?_) (fun x y z _ _ _ h1 h2 h3 => h2 (h1 h3)) (Set.left_mem_Icc.2 zero_le_one) hs h0
  obtain ⟨O, h1, h2, h3, h4, h5⟩ := small cs (γ s) (Filter.inter_mem (CLMAXI.sol_ev (h.1 s hs)) (CLMAXI.sol_ev (h'.1 s hs)))
  have h6 : ∀ᶠ s' in 𝓝[Set.Icc 0 1] s, vc cs (γ s').1 ∈ O := ((CLRFUNIQ.vc_cont cs).continuousAt.comp_continuousWithinAt (hγ s hs)).eventually (h2.mem_nhds h5)
  filter_upwards [h.2 s hs, h'.2 s hs, h6] with s' a1 a2 a3
  have key : ∀ z ∈ O, ∀ z' ∈ O, F s =ᶠ[𝓝 z] F' s → F s =ᶠ[𝓝 z'] F' s := fun z hz z' hz' he =>
    (eq_on cs h2 h3 (fun y hy => (h1 hy).1) (fun y hy => (h1 hy).2) hz he).eventuallyEq_of_mem (h2.mem_nhds hz')
  exact ⟨fun he => a1.trans ((key _ h5 _ a3 he).trans a2.symm), fun he => key _ a3 _ h5 (a1.symm.trans (he.trans a2))⟩

/-- there is a frame at each regular point -/
theorem frame_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (e : Reg cs) : ∃ f : (B → ℂ) → B → ℂ, IsFr cs χ f e := by
  obtain ⟨O, -, h2, h3, h4, h5⟩ := small cs e Filter.univ_mem
  choose G hG using fun i : B => (CLSOL.gradL_bij cs χ hM h2 h3 h4 h5).2 (ContinuousLinearMap.proj i)
  refine ⟨fun z i => (G i).1 z, isFr_of_inv cs (fun i => (G i).2.1 _ h5) ⟨ContinuousLinearEquiv.refl ℂ _, ?_⟩⟩
  ext v i
  have h6 : HasFDerivAt (fun z i => (G i).1 z) (ContinuousLinearMap.pi fun i => fderiv ℂ (G i).1 (vc cs e.1)) (vc cs e.1) := hasFDerivAt_pi.2 fun i => ((G i).2.1 _ h5).1.differentiableAt.hasFDerivAt
  rw [h6.fderiv]
  have : fderiv ℂ (G i).1 (vc cs e.1) = ContinuousLinearMap.proj i := hG i
  show v i = fderiv ℂ (G i).1 (vc cs e.1) v
  rw [this]; rfl

/-- lifts of paths to `Ũ_A` -/
theorem path_lift (hM : IsIrreducible M) {γ : ℝ → Reg cs} (hγ : ContinuousOn γ (Set.Icc 0 1)) (m : UT cs χ A) (hm : UT.pt cs χ m = γ 0) :
    ∃ σ : ℝ → UT cs χ A, ContinuousOn σ (Set.Icc 0 1) ∧ σ 0 = m ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, UT.pt cs χ (σ s) = γ s := by
  let c : C(unitInterval, Reg cs) := ⟨fun s => γ s.1, continuousOn_iff_continuous_domRestrict.1 hγ⟩
  have h0 : c 0 = UT.pt cs χ m := hm.symm
  let L := (pt_cov cs (χ := χ) (A := A) hM).liftPath c m h0
  refine ⟨fun s => L (Set.projIcc 0 1 zero_le_one s), (L.continuous.comp continuous_projIcc).continuousOn, ?_, fun s hs => ?_⟩
  · show L (Set.projIcc 0 1 zero_le_one 0) = m
    rw [Set.projIcc_left]; exact (pt_cov cs hM).liftPath_zero c m h0
  · have h1 := congrFun ((pt_cov cs (χ := χ) (A := A) hM).liftPath_lifts c m h0) (Set.projIcc 0 1 zero_le_one s)
    have h2 : (Set.projIcc (0 : ℝ) 1 zero_le_one s).1 = s := by rw [Set.projIcc_of_mem _ hs]
    refine h1.trans ?_
    show γ (Set.projIcc (0 : ℝ) 1 zero_le_one s).1 = γ s
    rw [h2]

/-- a lift of a path gives a continuation of the members of the frame, and of each linear combination -/
theorem lift_cont (hM : IsIrreducible M) {σ : ℝ → UT cs χ A} (hσ : ContinuousOn σ (Set.Icc 0 1)) {γ : ℝ → Reg cs} (hγ : ContinuousOn γ (Set.Icc 0 1)) (hp : ∀ s ∈ Set.Icc (0 : ℝ) 1, UT.pt cs χ (σ s) = γ s) :
    ∃ φ : ℝ → (B → ℂ) → A → ℂ, (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ h, σ s = mkU cs χ (γ s) (φ s) h) ∧ ∀ c : A → ℂ, IsCont cs χ γ fun s z => ∑ a, c a * φ s z a := by
  have h1 : ∀ s, ∃ f, s ∈ Set.Icc (0 : ℝ) 1 → ∃ h, σ s = mkU cs χ (γ s) f h := fun s => by
    obtain ⟨e, f, h, he⟩ := mkU_surj cs (σ s)
    refine ⟨f, fun hs => ?_⟩
    have h2 := hp s hs
    rw [he] at h2
    have h3 : e = γ s := h2
    subst h3; exact ⟨h, he⟩
  choose φ hφ using h1
  refine ⟨φ, hφ, fun c => ⟨fun s hs => sol_sum cs χ Finset.univ (hφ s hs).choose.1 c, fun s hs => ?_⟩⟩
  obtain ⟨h, he⟩ := hφ s hs
  have h2 : ∀ᶠ m in 𝓝 (σ s), UT.val cs χ m = φ s (vc cs (UT.pt cs χ m).1) ∧ ∃ h', m = mkU cs χ (UT.pt cs χ m) (φ s) h' := by rw [he]; exact val_near cs hM h
  filter_upwards [(hσ s hs).eventually h2, self_mem_nhdsWithin] with s' ⟨_, h3, h4⟩ hs'
  obtain ⟨h5, h6⟩ := hφ s' hs'
  obtain ⟨-, h7⟩ := (mkU_eq cs).1 (h6.symm.trans h4)
  exact h7.mono fun z hz => by simp only [hz]

/-- **continuation along each path**, and it is unique -/
theorem cont_ex (hM : IsIrreducible M) {γ : ℝ → Reg cs} (hγ : ContinuousOn γ (Set.Icc 0 1)) {f : (B → ℂ) → ℂ} (hf : IsSol cs χ f (vc cs (γ 0).1)) :
    ∃ F, IsCont cs χ γ F ∧ F 0 =ᶠ[𝓝 (vc cs (γ 0).1)] f := by
  obtain ⟨q, hq⟩ := frame_ex cs hM χ (γ 0)
  obtain ⟨σ, h1, h2, h3⟩ := path_lift cs hM hγ (mkU cs χ (γ 0) q hq) rfl
  obtain ⟨φ, h4, h5⟩ := lift_cont cs hM h1 hγ h3
  obtain ⟨c, hc, -⟩ := hq.2 f hf
  refine ⟨_, h5 c, ?_⟩
  obtain ⟨h6, h7⟩ := h4 0 (Set.left_mem_Icc.2 zero_le_one)
  rw [h2] at h7
  obtain ⟨-, h8⟩ := (mkU_eq cs).1 h7
  refine EventuallyEq.trans ?_ hc.symm
  exact h8.mono fun z hz => by simp only [hz]

/-- the continuation along `e^{z' s} x` -/
theorem cont_scale (t : ℂ) (e : Reg cs) {f : (B → ℂ) → ℂ} (hf : IsSol cs χ f (vc cs e.1)) :
    IsCont cs χ (fun s : ℝ => mvR cs (t * s) e) fun s z => Complex.exp (kp cs χ * (t * s)) * f (Complex.exp (-(t * s)) • z) := by
  have hz : ∀ t : ℂ, Complex.exp (-t) • vc cs (mvR cs t e).1 = vc cs e.1 := fun t => by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
  refine ⟨fun s _ => ?_, fun s _ => mem_nhdsWithin_of_mem_nhds ?_⟩
  · have h1 := REDUCE.sol_scale (cs := cs) (χ := χ) (z₀ := vc cs (mvR cs (t * s) e).1) (Complex.exp (-(t * s))) (by rw [hz]; exact hf)
    exact CLSOL.isSol_congr cs χ (.of_forall fun z => by simp) (CLSOL.isSol_lin cs χ h1 h1 (Complex.exp (kp cs χ * (t * s))) 0).1
  · have h1 := hom_loc cs hf
    have t1 : Tendsto (fun s' : ℝ => ((t * s' - t * s, vc cs e.1) : ℂ × (B → ℂ))) (𝓝 s) (𝓝 (0, vc cs e.1)) := by
      have : Continuous fun s' : ℝ => ((t * s' - t * s, vc cs e.1) : ℂ × (B → ℂ)) := by fun_prop
      have h2 := this.tendsto s
      simpa using h2
    filter_upwards [t1.eventually h1.eventually_nhds] with s' h2
    have t2 : Tendsto (fun y : B → ℂ => ((t * s' - t * s, Complex.exp (-(t * s')) • y) : ℂ × (B → ℂ))) (𝓝 (vc cs (mvR cs (t * s') e).1)) (𝓝 (t * s' - t * s, vc cs e.1)) := by
      rw [← hz (t * s')]; exact (Continuous.prodMk continuous_const (continuous_const_smul _)).tendsto _
    filter_upwards [t2.eventually h2] with y hy
    simp only [smul_smul, ← Complex.exp_add] at hy
    rw [show -(t * (s : ℂ)) = t * s' - t * s + -(t * s') by ring, hy, ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2; ring

/-- the conjugate of a period function -/
theorem sol_conj (hM : IsIrreducible M) {f : (B → ℂ) → ℂ} {e e' : Reg cs} (he : vc cs e'.1 = fun i => (starRingEnd ℂ) (vc cs e.1 i)) (hf : IsSol cs χ f (vc cs e.1)) :
    IsSol cs χ (fun z => (starRingEnd ℂ) (f fun i => (starRingEnd ℂ) (z i))) (vc cs e'.1) := by
  obtain ⟨O, h1, h2, -, h4, h5⟩ := small cs e (CLMAXI.sol_ev hf)
  let U : Set (B → ℂ) := CLBOUND.CJ B ⁻¹' O
  have hU : IsOpen U := h2.preimage (CLBOUND.CJ B).continuous
  have hm : CLSOL.NoMirror cs U := fun z hz u hu h0 => h4 _ hz u hu (by rw [CLBOUND.pr_conj, h0, map_zero])
  obtain ⟨w, hw, hg⟩ := CLBOUND.grad_ex cs χ h2 h1
  have h6 := (CLBOUND.to_flat cs χ h2 fun z hz => ⟨h1 hz, hg z hz⟩).2
  refine (CLBOUND.of_flat cs χ hM hU hm (w := fun z => CLBOUND.CJ B (w (CLBOUND.CJ B z))) (fun z hz => ?_) (fun z hz => ?_) _ ?_).1
  · obtain ⟨a1, a2⟩ := hw _ hz
    have a3 := CLBOUND.conj_deriv a1.hasFDerivAt
    refine ⟨a3.differentiableAt, fun ξ => ?_⟩
    rw [a3.fderiv]
    show CLBOUND.CJ B (fderiv ℂ w (CLBOUND.CJ B z) (CLBOUND.CJ B ξ)) = _
    rw [a2, ← CLBOUND.Om_conj, CLBOUND.CJ_CJ, CLBOUND.CJ_CJ]
  · show (starRingEnd ℂ) (f (CLBOUND.CJ B z)) = _
    rw [h6 _ hz, map_mul, ← CLBOUND.bil_conj, CLBOUND.CJ_CJ]
    congr 1
    have h3 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    rw [map_div₀, map_add, map_natCast, h3]
  · show CLBOUND.CJ B (vc cs e'.1) ∈ O
    rw [he]; show CLBOUND.CJ B (CLBOUND.CJ B (vc cs e.1)) ∈ O
    rw [CLBOUND.CJ_CJ]; exact h5

end U
end FLISO1P
end PartC3

section PartD1
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R)
include hR

theorem reP_mk {e : Reg cs} {f : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e) : ReP cs R (mkU cs χ e f h) ↔ ∀ a, (fun z => f z a) ∈ R e := by
  refine ⟨fun H => H e f h rfl, fun H e' f' h' he a => ?_⟩
  obtain ⟨h1, h2⟩ := (mkU_eq cs).1 he
  subst h1
  exact CLRFUNIQ.mem_congr cs hR (h2.mono fun z hz => congrFun hz a) (H a)

theorem reP_clopen (hM : IsIrreducible M) : IsClopen {m : UT cs χ A | ReP cs R m} := by
  have key : ∀ (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e), ∀ᶠ e' in 𝓝 e, ∀ h' : IsFr cs χ f e', (ReP cs R (mkU cs χ e' f h') ↔ ReP cs R (mkU cs χ e f h)) := fun e f h => by
    obtain ⟨O, -, h2, h3, h4, h5, h6⟩ := isFr_small cs h Filter.univ_mem
    filter_upwards [(CLRFUNIQ.vc_cont cs).continuousAt.preimage_mem_nhds (h2.mem_nhds h5)] with e' he' h'
    rw [reP_mk cs hR, reP_mk cs hR]
    exact forall_congr' fun a => ⟨CLRFUNIQ.along cs hR h2 h3 h4 (fun z hz => h6 z hz a) he' h5, CLRFUNIQ.along cs hR h2 h3 h4 (fun z hz => h6 z hz a) h5 he'⟩
  constructor
  · rw [← isOpen_compl_iff]
    intro e f h hm
    filter_upwards [key e f h] with e' h1 h' h2 using hm ((h1 h').1 h2)
  · intro e f h hm
    filter_upwards [key e f h] with e' h1 h' using (h1 h').2 hm

theorem reP_smul (g : W) (m : UT cs χ A) : ReP cs R (g • m) ↔ ReP cs R m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  rw [smul_mk, reP_mk cs hR, reP_mk cs hR]
  refine forall_congr' fun a => ?_
  rw [CLRFUNIQ.inv_iff cs hR g e]
  simp only [wC_inv]

theorem reU_cl (m : UT cs χ A) : ReU cs R (cl cs χ m) ↔ ReP cs R m := by
  refine ⟨fun ⟨m', h1, h2⟩ => ?_, fun h => ⟨m, rfl, h⟩⟩
  obtain ⟨g, rfl⟩ := (cl_eq cs).1 h1
  exact (reP_smul cs hR g m').2 h2

theorem reU_clopen (hM : IsIrreducible M) : IsClopen {u : UA cs χ A | ReU cs R u} := by
  have h1 : (cl cs χ (A := A)) ⁻¹' {u | ReU cs R u} = {m | ReP cs R m} := Set.ext fun m => reU_cl cs hR m
  have hq : IsQuotientMap (cl cs χ (A := A)) := isQuotientMap_quotient_mk'
  exact ⟨hq.isClosed_preimage.1 (by rw [h1]; exact (reP_clopen cs hR hM).1), hq.isOpen_preimage.1 (by rw [h1]; exact (reP_clopen cs hR hM).2)⟩

/-- along a connected set a continuous map to `Ũ_A` stays real -/
theorem reP_path (hM : IsIrreducible M) {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {φ : X → UT cs χ A} (hφ : ContinuousOn φ S) {s s' : X} (hs : s ∈ S) (hs' : s' ∈ S) (h : ReP cs R (φ s)) : ReP cs R (φ s') := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have h1 : IsClopen (S.domRestrict φ ⁻¹' {m | ReP cs R m}) := (reP_clopen cs hR hM).preimage (continuousOn_iff_continuous_domRestrict.1 hφ)
  have h2 := h1.eq_univ ⟨⟨s, hs⟩, h⟩
  have h3 : (⟨s', hs'⟩ : S) ∈ S.domRestrict φ ⁻¹' {m | ReP cs R m} := by rw [h2]; trivial
  exact h3

omit hR in
/-- lifts of a family of maps of the regular points -/
theorem fam_lift {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] {p : E → X} (hp : IsCoveringMap p) {H : ℝ × Y → X} (hH : Continuous H) {s : Y → E} (hs : Continuous s) (h0 : ∀ y, H (0, y) = p (s y)) :
    ∃ L : ℝ × Y → E, Continuous L ∧ (∀ q, p (L q) = H q) ∧ ∀ y, L (0, y) = s y := by
  let H' : C(unitInterval × (ℝ × Y), X) := ⟨fun q => H (q.1.1 * q.2.1, q.2.2), hH.comp (by fun_prop)⟩
  let f : C(ℝ × Y, E) := ⟨fun q => s q.2, hs.comp continuous_snd⟩
  have H0 : ∀ a, H' (0, a) = p (f a) := fun a => by
    show H ((0 : ℝ) * a.1, a.2) = p (s a.2); rw [zero_mul]; exact h0 _
  let L := hp.liftHomotopy H' f H0
  have hL : ∀ t a, p (L (t, a)) = H (t.1 * a.1, a.2) := fun t a => congrFun (hp.liftHomotopy_lifts H' f H0) (t, a)
  refine ⟨fun q => L (1, q), L.continuous.comp (by fun_prop), fun q => by rw [hL]; simp, fun y => ?_⟩
  have h1 : (fun t : unitInterval => L (t, ((0 : ℝ), y))) = fun _ => s y := by
    refine hp.eq_of_comp_eq (L.continuous.comp (by fun_prop)) continuous_const (funext fun t => ?_) 0 ?_
    · show p (L (t, (0, y))) = p (s y); rw [hL]; simp only [mul_zero]; exact h0 y
    · exact hp.liftHomotopy_zero H' f H0 (0, y)
  exact congrFun h1 1

/-- **the flow on `Ũ_A`** -/
theorem flowU (hM : IsIrreducible M) {Ψ : ℝ → Reg cs → Reg cs} (h1 : Continuous fun q : ℝ × Reg cs => Ψ q.1 q.2) (h2 : ∀ e, Ψ 0 e = e) (h3 : ∀ s t e, Ψ (s + t) e = Ψ s (Ψ t e)) (h4 : ∀ (g : W) t e, Ψ t (g • e) = g • Ψ t e)
    (h5 : ∀ t₀ e, ∀ f ∈ R e, ∃ f' ∈ R (Ψ t₀ e), ∀ᶠ q : ℝ × Reg cs in 𝓝 (t₀, e), f' (vc cs (Ψ q.1 q.2).1) = ((f (vc cs q.2.1)).re : ℂ) + Complex.I * Real.exp (-q.1) * ((f (vc cs q.2.1)).im : ℂ)) :
    ∃ L : ℝ → UT cs χ A → UT cs χ A, (Continuous fun q : ℝ × UT cs χ A => L q.1 q.2) ∧ (∀ m, L 0 m = m) ∧ (∀ r m, UT.pt cs χ (L r m) = Ψ r (UT.pt cs χ m)) ∧ (∀ s t m, L (s + t) m = L s (L t m)) ∧ (∀ (g : W) r m, L r (g • m) = g • L r m) ∧
      ∀ r m, ReP cs R m → ReP cs R (L r m) ∧ UT.val cs χ (L r m) = hh r (UT.val cs χ m) := by
  have hp := pt_cov cs (χ := χ) (A := A) hM
  obtain ⟨L, hL1, hL2, hL3⟩ := fam_lift hp (H := fun q : ℝ × UT cs χ A => Ψ q.1 (UT.pt cs χ q.2)) (h1.comp (continuous_fst.prodMk ((pt_cont cs).comp continuous_snd))) continuous_id (fun m => h2 _)
  have hL0 : ∀ m, L (0, m) = m := hL3
  have hc : ∀ m, Continuous fun r => L (r, m) := fun m => hL1.comp (by fun_prop)
  refine ⟨fun r m => L (r, m), hL1, hL0, fun r m => hL2 _, fun s t m => ?_, fun g r m => ?_, fun r m hm => ?_⟩
  · have := hp.eq_of_comp_eq (g₁ := fun s => L (s + t, m)) (g₂ := fun s => L (s, L (t, m))) ((hc m).comp (by fun_prop)) (hc _) (funext fun s => by
      show UT.pt cs χ (L (s + t, m)) = UT.pt cs χ (L (s, L (t, m))); rw [hL2, hL2]
      show Ψ (s + t) _ = Ψ s (UT.pt cs χ (L (t, m))); rw [hL2]; exact h3 _ _ _) 0 (by show L (0 + t, m) = L (0, L (t, m)); rw [zero_add, hL0])
    exact congrFun this s
  · have := hp.eq_of_comp_eq (g₁ := fun r => L (r, g • m)) (g₂ := fun r => g • L (r, m)) (hc _) ((smul_cont cs hM g).comp (hc m)) (funext fun r => by
      show UT.pt cs χ (L (r, g • m)) = UT.pt cs χ (g • L (r, m)); rw [pt_smul, hL2, hL2]
      show Ψ r (UT.pt cs χ (g • m)) = g • Ψ r (UT.pt cs χ m); rw [pt_smul]; exact h4 _ _ _) 0 (by show L (0, g • m) = g • L (0, m); rw [hL0, hL0])
    exact congrFun this r
  · refine ⟨reP_path cs hR hM isPreconnected_univ (hc m).continuousOn (Set.mem_univ 0) (Set.mem_univ r) (by show ReP cs R (L (0, m)); rw [hL0]; exact hm), ?_⟩
    obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
    have hf := (reP_mk cs hR h).1 hm
    -- `Ψ t` is a homeomorphism
    have hinv : ∀ t e, Ψ (-t) (Ψ t e) = e := fun t e => by rw [← h3, neg_add_cancel, h2]
    have hinv' : ∀ t e, Ψ t (Ψ (-t) e) = e := fun t e => by rw [← h3, add_neg_cancel, h2]
    have hct : ∀ t, Continuous (Ψ t) := fun t => h1.comp (Continuous.prodMk_right t)
    choose f' hf' hfe using fun t₀ a => h5 t₀ e (fun z => f z a) (hf a)
    have hG : ∀ t₀, ∀ᶠ q : ℝ × Reg cs in 𝓝 (t₀, e), (fun a => f' t₀ a (vc cs (Ψ q.1 q.2).1)) = hh q.1 (f (vc cs q.2.1)) := fun t₀ => (eventually_all.2 fun a => hfe t₀ a).mono fun q hq => funext hq
    choose e₁ F hF hLF using fun t => mkU_surj cs (L (t, mkU cs χ e f h))
    have he₁ : ∀ t, e₁ t = Ψ t e := fun t => by have := hL2 (t, mkU cs χ e f h); rw [hLF] at this; exact this
    -- the claim at the time `t`
    let P : ℝ → Prop := fun t => ∀ᶠ e' in 𝓝 e, F t (vc cs (Ψ t e').1) = hh t (f (vc cs e'.1))
    have hPg : ∀ t (g : (B → ℂ) → A → ℂ), (∀ᶠ e' in 𝓝 e, g (vc cs (Ψ t e').1) = hh t (f (vc cs e'.1))) → (P t ↔ F t =ᶠ[𝓝 (vc cs (Ψ t e).1)] g) := fun t g a1 => by
      constructor
      · intro hp
        have a2 : ∀ᶠ e'' in 𝓝 (Ψ t e), F t (vc cs e''.1) = g (vc cs e''.1) := by
          have a3 : Tendsto (Ψ (-t)) (𝓝 (Ψ t e)) (𝓝 e) := by have := (hct (-t)).tendsto (Ψ t e); rwa [hinv] at this
          filter_upwards [a3.eventually (hp.and a1)] with e'' h6
          rw [hinv'] at h6; rw [h6.1, ← h6.2]
        have a4 := (vc_open cs).isOpenMap.image_mem_nhds a2
        filter_upwards [a4] with z hz
        obtain ⟨e'', h6, rfl⟩ := hz; exact h6
      · intro hp
        have a5 : Tendsto (fun e' => vc cs (Ψ t e').1) (𝓝 e) (𝓝 (vc cs (Ψ t e).1)) := ((CLRFUNIQ.vc_cont cs).comp (hct t)).tendsto e
        filter_upwards [a1, a5.eventually hp] with e' h6 h7
        rw [h7, h6]
    have hP : ∀ t, P t ↔ F t =ᶠ[𝓝 (vc cs (Ψ t e).1)] fun z a => f' t a z := fun t => hPg t _ ((Continuous.prodMk_right t).continuousAt.eventually (hG t))
    have hstep : ∀ t₀, ∀ᶠ t in 𝓝 t₀, (P t₀ → P t) ∧ (P t → P t₀) := fun t₀ => by
      have hF₀ : IsFr cs χ (F t₀) (Ψ t₀ e) := he₁ t₀ ▸ hF t₀
      have hf₀ : ∀ a, IsSol cs χ (f' t₀ a) (vc cs (Ψ t₀ e).1) := fun a => CLRFUNIQ.mem_sol cs hR (hf' t₀ a)
      obtain ⟨O, -, b2, b3, b4, b5, b6⟩ := isFr_small cs hF₀ (eventually_all.2 fun a => CLMAXI.sol_ev (hf₀ a))
      obtain ⟨O', b1', b2', b3', b4', b5'⟩ := small cs (Ψ t₀ e) (Filter.inter_mem (b2.mem_nhds b5) (eventually_all.2 fun a => CLMAXI.sol_ev (hf₀ a)))
      have hΨt : Tendsto (fun t => vc cs (Ψ t e).1) (𝓝 t₀) (𝓝 (vc cs (Ψ t₀ e).1)) := ((CLRFUNIQ.vc_cont cs).comp (h1.comp (by fun_prop : Continuous fun t : ℝ => (t, e)))).tendsto t₀
      have c1 : ∀ᶠ t in 𝓝 t₀, F t =ᶠ[𝓝 (vc cs (Ψ t e).1)] F t₀ := by
        have h0 := val_near cs hM (hF t₀)
        rw [← hLF t₀] at h0
        have := ((hc (mkU cs χ e f h)).tendsto t₀).eventually h0
        filter_upwards [this] with t ⟨_, h6, h7⟩
        have h8 := (mkU_eq cs).1 ((hLF t).symm.trans h7)
        rw [← he₁ t]; exact h8.2
      have c2 : ∀ᶠ t in 𝓝 t₀, ∀ᶠ e' in 𝓝 e, (fun a => f' t₀ a (vc cs (Ψ t e').1)) = hh t (f (vc cs e'.1)) :=
        ((continuous_id.prodMk continuous_const).tendsto' t₀ (t₀, e) rfl).eventually (hG t₀).eventually_nhds |>.mono fun t ht => (Continuous.prodMk_right t).continuousAt.eventually ht
      have key : ∀ z ∈ O', ∀ z' ∈ O', (F t₀ =ᶠ[𝓝 z] fun z a => f' t₀ a z) → F t₀ =ᶠ[𝓝 z'] fun z a => f' t₀ a z := fun z hz z' hz' H => by
        have : ∀ a, Set.EqOn (fun z => F t₀ z a) (f' t₀ a) O' := fun a => eq_on cs b2' b3' (fun y hy => b6 y (b1' hy).1 a) (fun y hy => (b1' hy).2 a) hz (H.mono fun y hy => congrFun hy a)
        filter_upwards [b2'.mem_nhds hz'] with y hy using funext fun a => this a hy
      filter_upwards [c1, c2, hΨt.eventually (b2'.mem_nhds b5')] with t d1 d2 d3
      have d4 : P t ↔ F t₀ =ᶠ[𝓝 (vc cs (Ψ t e).1)] fun z a => f' t₀ a z :=
        (hPg t (fun z a => f' t₀ a z) d2).trans ⟨fun H => d1.symm.trans H, fun H => d1.trans H⟩
      rw [d4, hP t₀]
      exact ⟨key _ b5' _ d3, key _ d3 _ b5'⟩
    have hP0 : P 0 := by
      have a1 : F 0 =ᶠ[𝓝 (vc cs e.1)] f := by
        have := (mkU_eq cs).1 ((hLF 0).symm.trans (hL0 _))
        have h6 : e₁ 0 = e := this.1
        rw [← h6]; exact this.2
      filter_upwards [(CLRFUNIQ.vc_cont cs).continuousAt.eventually a1] with e' h6
      rw [h2, h6]; funext a
      show f _ a = ((f _ a).re : ℂ) + Complex.I * Real.exp (-0) * ((f _ a).im : ℂ)
      rw [neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
    have hPr : P r := (isPreconnected_univ (α := ℝ)).induction₂' (fun s t => P s → P t) (fun t _ => mem_nhdsWithin_of_mem_nhds (hstep t)) (fun _ _ _ _ _ _ a b c => b (a c)) (Set.mem_univ 0) (Set.mem_univ r) hP0
    show UT.val cs χ (L (r, mkU cs χ e f h)) = _
    rw [hLF r]
    show F r (vc cs (e₁ r).1) = hh r (f (vc cs e.1))
    rw [he₁ r]; exact hPr.self_of_nhds

end U
end FLISO1P
end PartD1

section PartE1
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable {A : Type} [Fintype A]

end Def

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

/-- a family is determined by the change of the values -/
theorem fam_uniq (hM : IsIrreducible M) {S : Set (UA cs χ A)} {P P' : ℝ → UA cs χ A → UA cs χ A} {p : ℝ → (A → ℂ) → A → ℂ} (h : IsFam cs χ S P p) (h' : IsFam cs χ S P' p) : ∀ r, ∀ u ∈ S, P r u = P' r u := by
  haveI := ua_t2 cs hM (χ := χ) (A := A)
  intro r u hu
  have hc : ∀ {P : ℝ → UA cs χ A → UA cs χ A}, IsFam cs χ S P p → ContinuousOn (fun r => P r u) Set.univ := fun h => h.2.1.comp (f := fun r : ℝ => (r, u)) (by fun_prop) fun r _ => ⟨trivial, hu⟩
  exact lift_uniq (uval_loc cs hM) isPreconnected_univ (hc h) (hc h') (fun r _ => by rw [h.2.2.2 r u hu, h'.2.2.2 r u hu]) (Set.mem_univ 0) (by rw [h.2.2.1 u hu, h'.2.2.1 u hu]) (Set.mem_univ r)

/-- the scaling on `U_A` -/
noncomputable def UA.sc (hM : IsIrreducible M) (t : ℂ) : UA cs χ A → UA cs χ A := UA.dn cs (UT.sc cs hM t) fun g m => sc_smul cs hM t g m
noncomputable def UA.mat (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) : UA cs χ A → UA cs χ A := UA.dn cs (UT.mat cs hM L) fun g m => mat_smul cs hM L g m

theorem usc_cl (hM : IsIrreducible M) (t : ℂ) (m : UT cs χ A) : UA.sc cs hM t (cl cs χ m) = cl cs χ (UT.sc cs hM t m) := rfl
theorem umat_cl (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (m : UT cs χ A) : UA.mat cs hM L (cl cs χ m) = cl cs χ (UT.mat cs hM L m) := rfl

theorem usc_cont (hM : IsIrreducible M) : Continuous fun q : ℂ × UA cs χ A => UA.sc cs hM q.1 q.2 := by
  have h := dn_cont cs hM (φ := fun t => UT.sc cs (χ := χ) (A := A) hM t) (fun t g m => sc_smul cs hM t g m) (S := Set.univ) (sc_cont cs hM).continuousOn
  rw [Set.univ_prod_univ] at h
  exact continuousOn_univ.1 h

theorem umat_cont (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) : Continuous (UA.mat cs (χ := χ) hM L) :=
  continuous_quot_lift _ ((cl_cont cs).comp (mat_cont cs hM L))

/-! ### the flow on `U_A` -/
theorem flowAll (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) :
    ∃ Ψ : ℝ → Reg cs → Reg cs, (Continuous fun q : ℝ × Reg cs => Ψ q.1 q.2) ∧ (∀ e, Ψ 0 e = e) ∧ (∀ (g : W) t e, Ψ t (g • e) = g • Ψ t e) ∧
      (∀ s t e, Ψ (s + t) e = Ψ s (Ψ t e)) ∧ ∀ (A : Type) [Fintype A], ∃ (L : ℝ → UT cs χ A → UT cs χ A) (P : ℝ → UA cs χ A → UA cs χ A), (∀ r m, UT.pt cs χ (L r m) = Ψ r (UT.pt cs χ m)) ∧ (∀ r m, P r (cl cs χ m) = cl cs χ (L r m)) ∧
      IsFamT cs χ {m | ReP cs R m} L hh ∧ IsFam cs χ {u | ReU cs R u} P hh := by
  obtain ⟨Ψ, h3, h4, h5, h6, h7⟩ := CLFLOW.flow1 cs χ hM h2 R hR
  refine ⟨Ψ, h3, h4, h6, h5, fun A _ => ?_⟩
  obtain ⟨L, a1, a2, a3, a4, a5, a6⟩ := flowU cs (A := A) hR hM h3 h4 h5 h6 h7
  refine ⟨L, fun r => UA.dn cs (L r) fun g m => a5 g r m, a3, fun r m => rfl, ⟨fun r m hm => (a6 r m hm).1, a1.continuousOn, fun m _ => a2 m, fun r m hm => (a6 r m hm).2⟩, ?_, ?_, ?_, ?_⟩
  · intro r u hu
    obtain ⟨m, rfl⟩ := cl_surj cs u
    exact (reU_cl cs hR _).2 (a6 r m ((reU_cl cs hR m).1 hu)).1
  · have h := dn_cont cs hM (φ := L) (fun r g m => a5 g r m) (S := Set.univ) a1.continuousOn
    exact h.mono (Set.prod_mono_right (Set.subset_univ _))
  · intro u _
    obtain ⟨m, rfl⟩ := cl_surj cs u
    show cl cs χ (L 0 m) = _; rw [a2]
  · intro r u hu
    obtain ⟨m, rfl⟩ := cl_surj cs u
    exact (a6 r m ((reU_cl cs hR m).1 hu)).2

/-! ### spreading -/
/-- **spreading along a family** `P_r` on an open set `S`; `h_r` is the inverse of the change `p_r` of the values -/
theorem spread_gen (hM : IsIrreducible M) {S : Set (UA cs χ A)} (hS : IsOpen S) {P : ℝ → UA cs χ A → UA cs χ A} {p h : ℝ → (A → ℂ) → A → ℂ} (hP : IsFam cs χ S P p) (hh1 : ∀ r w, p r (h r w) = w) (hh0 : ∀ w, h 0 w = w)
    (hhc : Continuous fun q : ℝ × (A → ℂ) => h q.1 q.2) {N : Set (A → ℂ)} (hN : IsOpen N) {F : (A → ℂ) → UA cs χ A} (hF : IsFlatM cs χ N F) (hFS : ∀ w ∈ N, F w ∈ S) (hc : ∀ w, IsPreconnected {r : ℝ | h r w ∈ N}) :
    IsOpen {w | {r : ℝ | h r w ∈ N}.Nonempty} ∧ ∃ G : (A → ℂ) → UA cs χ A, (IsFlatM cs χ {w | {r : ℝ | h r w ∈ N}.Nonempty} G ∧ (∀ w ∈ {w | {r : ℝ | h r w ∈ N}.Nonempty}, G w ∈ S) ∧ ∀ w r, h r w ∈ N → G w = P r (F (h r w))) ∧
      (∀ w ∈ N, G w = F w) ∧ ∀ G' : (A → ℂ) → UA cs χ A, (∀ w r, h r w ∈ N → G' w = P r (F (h r w))) → Set.EqOn G' G {w | {r : ℝ | h r w ∈ N}.Nonempty} := by
  classical
  haveI := ua_t2 cs hM (χ := χ) (A := A)
  have hcw : ∀ w, Continuous fun r => h r w := fun w => hhc.comp (Continuous.prodMk_left w)
  have hcr : ∀ r, Continuous (h r) := fun r => hhc.comp (Continuous.prodMk_right r)
  have hopen : IsOpen {w | {r : ℝ | h r w ∈ N}.Nonempty} := by
    refine isOpen_iff_mem_nhds.2 fun w ⟨r, hr⟩ => ?_
    filter_upwards [(hN.preimage (hcr r)).mem_nhds hr] with w' hw' using ⟨r, hw'⟩
  have hval : ∀ w r, h r w ∈ N → UA.val cs χ (P r (F (h r w))) = w := fun w r hr => by rw [hP.2.2.2 r _ (hFS _ hr), hF.2 _ hr, hh1]
  have hconst : ∀ w r r', h r w ∈ N → h r' w ∈ N → P r (F (h r w)) = P r' (F (h r' w)) := fun w r r' hr hr' => by
    have h1 : ContinuousOn (fun r => P r (F (h r w))) {r : ℝ | h r w ∈ N} :=
      hP.2.1.comp (f := fun r => (r, F (h r w))) (continuousOn_id.prodMk (hF.1.comp (hcw w).continuousOn fun r hr => hr)) fun r hr => ⟨trivial, hFS _ hr⟩
    exact lift_uniq (uval_loc cs hM) (hc w) h1 (F' := fun _ => P r' (F (h r' w))) continuousOn_const (fun s hs => by rw [hval w s hs, hval w r' hr']) hr' rfl hr
  let G : (A → ℂ) → UA cs χ A := fun w => if hw : {r : ℝ | h r w ∈ N}.Nonempty then P hw.choose (F (h hw.choose w)) else F w
  have hG : ∀ w r, h r w ∈ N → G w = P r (F (h r w)) := fun w r hr => by
    have hw : {r : ℝ | h r w ∈ N}.Nonempty := ⟨r, hr⟩
    show (if hw : {r : ℝ | h r w ∈ N}.Nonempty then P hw.choose (F (h hw.choose w)) else F w) = _
    rw [dif_pos hw]; exact hconst w _ _ hw.choose_spec hr
  refine ⟨hopen, G, ⟨⟨fun w ⟨r, hr⟩ => ContinuousAt.continuousWithinAt ?_, fun w ⟨r, hr⟩ => by rw [hG w r hr]; exact hval w r hr⟩, fun w ⟨r, hr⟩ => by rw [hG w r hr]; exact hP.1 r (hFS _ hr), hG⟩,
    fun w hw => by rw [hG w 0 (by rw [hh0]; exact hw), hh0, hP.2.2.1 _ (hFS _ hw)], fun G' hG' w ⟨r, hr⟩ => by rw [hG' w r hr, hG w r hr]⟩
  have h2 : ∀ᶠ w' in 𝓝 w, h r w' ∈ N := (hN.preimage (hcr r)).mem_nhds hr
  have h3 : ContinuousAt (fun w' => P r (F (h r w'))) w := by
    have h4 : ContinuousAt (fun q : ℝ × UA cs χ A => P q.1 q.2) (r, F (h r w)) := hP.2.1.continuousAt ((isOpen_univ.prod hS).mem_nhds ⟨trivial, hFS _ hr⟩)
    have h5 : ContinuousAt (fun w' => (r, F (h r w'))) w := continuousAt_const.prodMk ((hF.1.continuousAt (hN.mem_nhds hr)).comp (hcr r).continuousAt)
    exact ContinuousAt.comp (f := fun w' => (r, F (h r w'))) h4 h5
  exact h3.congr (h2.mono fun w' hw' => (hG w' r hw').symm)

theorem hh_hh (r s : ℝ) (w : A → ℂ) : hh r (hh s w) = hh (r + s) w := by
  funext a
  have h1 : (hh s w a).re = (w a).re := by
    show (((w a).re : ℂ) + Complex.I * Real.exp (-s) * ((w a).im : ℂ)).re = _
    simp [-Complex.ofReal_exp]
  have h2 : (hh s w a).im = Real.exp (-s) * (w a).im := by
    show (((w a).re : ℂ) + Complex.I * Real.exp (-s) * ((w a).im : ℂ)).im = _
    simp [-Complex.ofReal_exp]
  show ((hh s w a).re : ℂ) + Complex.I * Real.exp (-r) * ((hh s w a).im : ℂ) = _
  rw [h1, h2]
  show _ = ((w a).re : ℂ) + Complex.I * Real.exp (-(r + s)) * ((w a).im : ℂ)
  rw [neg_add, Real.exp_add]; push_cast; ring

theorem hh_zero (w : A → ℂ) : hh 0 w = w := by
  funext a
  show ((w a).re : ℂ) + Complex.I * Real.exp (-0) * ((w a).im : ℂ) = _
  rw [neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one, mul_comm Complex.I]; exact Complex.re_add_im _

theorem hh_cont : Continuous fun q : ℝ × (A → ℂ) => hh q.1 q.2 := by
  unfold FLISO1.hh; fun_prop

theorem hk_eq (r : ℝ) (w : A → ℂ) : hk r w = (Real.exp (-r) : ℂ) • hh (-r) w := by
  funext a
  show (Real.exp (-r) : ℂ) * ((w a).re : ℂ) + Complex.I * ((w a).im : ℂ) = (Real.exp (-r) : ℂ) * (((w a).re : ℂ) + Complex.I * Real.exp (- -r) * ((w a).im : ℂ))
  have h1 : (Real.exp (-r) : ℂ) * (Real.exp (- -r) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  linear_combination (-Complex.I * ((w a).im : ℂ)) * h1

theorem hh_sm (r t : ℝ) (w : A → ℂ) : hh r ((t : ℂ) • w) = (t : ℂ) • hh r w := by
  funext a
  show (((t : ℂ) * w a).re : ℂ) + Complex.I * Real.exp (-r) * (((t : ℂ) * w a).im : ℂ) = (t : ℂ) * (((w a).re : ℂ) + Complex.I * Real.exp (-r) * ((w a).im : ℂ))
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; push_cast; ring

/-- the scaling keeps the points with a real frame -/
theorem reP_sc (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) (t : ℂ) {m : UT cs χ A} (h : ReP cs R m) : ReP cs R (UT.sc cs hM t m) := by
  have := reP_path cs hR hM (isPreconnected_univ (α := ℝ)) (φ := fun s : ℝ => UT.sc cs hM (s * t) m) (((sc_cont cs hM).comp (by fun_prop : Continuous fun s : ℝ => (((s : ℂ) * t, m) : ℂ × UT cs χ A))).continuousOn) (Set.mem_univ 0) (Set.mem_univ 1) (by
    show ReP cs R (UT.sc cs hM (((0 : ℝ) : ℂ) * t) m); rw [Complex.ofReal_zero, zero_mul, sc_zero]; exact h)
  simpa using this

theorem reU_sc (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) (t : ℂ) {u : UA cs χ A} (h : ReU cs R u) : ReU cs R (UA.sc cs hM t u) := by
  obtain ⟨m, rfl⟩ := cl_surj cs u
  exact (reU_cl cs hR _).2 (reP_sc cs hM hR t ((reU_cl cs hR m).1 h))

theorem kp_ne : kp cs χ ≠ 0 := by
  unfold kp
  have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : χ.order + 2 ≠ 0)
  exact div_ne_zero this two_ne_zero

theorem uval_sc (hM : IsIrreducible M) (t : ℂ) (u : UA cs χ A) : UA.val cs χ (UA.sc cs hM t u) = Complex.exp (kp cs χ * t) • UA.val cs χ u := by
  obtain ⟨m, rfl⟩ := cl_surj cs u; exact val_sc cs hM t m

/-- `dil_{e^r}`, `r ∈ ℝ`, is a family -/
theorem dil_fam (hM : IsIrreducible M) : IsFam cs χ Set.univ (fun r => UA.sc cs (A := A) hM (r / kp cs χ)) fun r w => (Real.exp r : ℂ) • w := by
  refine ⟨fun _ _ _ => trivial, ((usc_cont cs hM).comp (by fun_prop : Continuous fun q : ℝ × UA cs χ A => (((q.1 : ℂ) / kp cs χ, q.2) : ℂ × UA cs χ A))).continuousOn, fun u _ => ?_, fun r u _ => ?_⟩
  · obtain ⟨m, rfl⟩ := cl_surj cs u
    show UA.sc cs hM (((0 : ℝ) : ℂ) / kp cs χ) (cl cs χ m) = _
    rw [usc_cl, Complex.ofReal_zero, zero_div, sc_zero]
  · rw [uval_sc, mul_div_cancel₀ _ (kp_ne cs), ← Complex.ofReal_exp]

/-- **spread, both forms** -/
theorem spread_one (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {P : ℝ → UA cs χ A → UA cs χ A} (hP : IsFam cs χ {u | ReU cs R u} P hh) {N : Set (A → ℂ)} (hN : IsOpen N) {F : (A → ℂ) → UA cs χ A}
    (hF : IsFlatM cs χ N F) (hFS : ∀ w ∈ N, ReU cs R (F w)) (hc : ∀ w, IsPreconnected {r : ℝ | hh r w ∈ N}) :
    IsOpen {w | {r : ℝ | hh r w ∈ N}.Nonempty} ∧ ∃ G : (A → ℂ) → UA cs χ A, (IsFlatM cs χ {w | {r : ℝ | hh r w ∈ N}.Nonempty} G ∧ (∀ w ∈ {w | {r : ℝ | hh r w ∈ N}.Nonempty}, ReU cs R (G w)) ∧ ∀ w r, hh r w ∈ N → G w = P (-r) (F (hh r w))) ∧
      (∀ w ∈ N, G w = F w) ∧ ∀ G' : (A → ℂ) → UA cs χ A, (∀ w r, hh r w ∈ N → G' w = P (-r) (F (hh r w))) → Set.EqOn G' G {w | {r : ℝ | hh r w ∈ N}.Nonempty} := by
  have hP' : IsFam cs χ {u | ReU cs R u} (fun r => P (-r)) fun r => hh (-r) :=
    ⟨fun r => hP.1 (-r), hP.2.1.comp (f := fun q : ℝ × UA cs χ A => (-q.1, q.2)) (by fun_prop) fun q hq => ⟨trivial, hq.2⟩, fun u hu => by show P (-0) u = u; rw [neg_zero]; exact hP.2.2.1 u hu, fun r => hP.2.2.2 (-r)⟩
  exact spread_gen cs hM (reU_clopen cs hR hM).2 hP' (fun r w => by rw [hh_hh, neg_add_cancel, hh_zero]) hh_zero hh_cont hN hF hFS hc

theorem spread_two (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {P D : ℝ → UA cs χ A → UA cs χ A} (hP : IsFam cs χ {u | ReU cs R u} P hh) (hD : IsFam cs χ Set.univ D fun r w => (Real.exp r : ℂ) • w)
    {N : Set (A → ℂ)} (hN : IsOpen N) {F : (A → ℂ) → UA cs χ A} (hF : IsFlatM cs χ N F) (hFS : ∀ w ∈ N, ReU cs R (F w)) (hc : ∀ w, IsPreconnected {r : ℝ | hk r w ∈ N}) :
    IsOpen {w | {r : ℝ | hk r w ∈ N}.Nonempty} ∧ ∃ G : (A → ℂ) → UA cs χ A, (IsFlatM cs χ {w | {r : ℝ | hk r w ∈ N}.Nonempty} G ∧ (∀ w ∈ {w | {r : ℝ | hk r w ∈ N}.Nonempty}, ReU cs R (G w)) ∧ ∀ w r, hk r w ∈ N → G w = D r (P r (F (hk r w)))) ∧
      (∀ w ∈ N, G w = F w) ∧ ∀ G' : (A → ℂ) → UA cs χ A, (∀ w r, hk r w ∈ N → G' w = D r (P r (F (hk r w)))) → Set.EqOn G' G {w | {r : ℝ | hk r w ∈ N}.Nonempty} := by
  have hDe : ∀ r u, D r u = UA.sc cs hM (r / kp cs χ) u := fun r u => fam_uniq cs hM hD (dil_fam cs hM) r u trivial
  have hP' : IsFam cs χ {u | ReU cs R u} (fun r u => D r (P r u)) fun r w => (Real.exp r : ℂ) • hh r w := by
    refine ⟨fun r u hu => ?_, ?_, fun u hu => ?_, fun r u hu => ?_⟩
    · show ReU cs R (D r (P r u)); rw [hDe]; exact reU_sc cs hM hR _ (hP.1 r hu)
    · exact hD.2.1.comp (f := fun q : ℝ × UA cs χ A => (q.1, P q.1 q.2)) (continuousOn_fst.prodMk hP.2.1) fun q hq => ⟨trivial, trivial⟩
    · show D 0 (P 0 u) = u; rw [hP.2.2.1 u hu, hD.2.2.1 u trivial]
    · rw [hD.2.2.2 r _ trivial, hP.2.2.2 r u hu]
  refine spread_gen cs hM (reU_clopen cs hR hM).2 hP' (fun r w => ?_) (fun w => ?_) ?_ hN hF hFS hc
  · rw [hk_eq, hh_sm, hh_hh, smul_smul, add_neg_cancel, hh_zero, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
  · rw [hk_eq, neg_zero, hh_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
  · unfold hk; fun_prop

/-- uniqueness of the extension over `𝔹`: a connected set with a nonempty boundary -/
theorem join_uniq (hM : IsIrreducible M) {X : Type} [TopologicalSpace X] {K : Set ℂ} (hK : IsPreconnected K) (hf : (frontier K).Nonempty) (hfK : frontier K ⊆ K) {Q : X → ℂ → A → ℂ} {F F' : X × ℂ → UT cs χ A}
    (hF : ContinuousOn F (Set.univ ×ˢ K)) (hF' : ContinuousOn F' (Set.univ ×ˢ K)) (hv : ∀ x, ∀ l ∈ K, UT.val cs χ (F (x, l)) = Q x l) (hv' : ∀ x, ∀ l ∈ K, UT.val cs χ (F' (x, l)) = Q x l) (he : ∀ x, ∀ l ∈ frontier K, F (x, l) = F' (x, l)) :
    Set.EqOn F F' (Set.univ ×ˢ K) := by
  haveI := ut_t2 cs hM (χ := χ) (A := A)
  rintro ⟨x, l⟩ ⟨-, hl⟩
  obtain ⟨l₀, h0⟩ := hf
  have hc : ∀ {F : X × ℂ → UT cs χ A}, ContinuousOn F (Set.univ ×ˢ K) → ContinuousOn (fun l => F (x, l)) K := fun h => h.comp (f := fun l => (x, l)) (by fun_prop) fun l hl => ⟨trivial, hl⟩
  exact lift_uniq (val_loc cs hM) hK (hc hF) (hc hF') (fun l hl => by rw [hv x l hl, hv' x l hl]) (hfK h0) (he x l₀ h0) hl

end U
end FLISO1P
end PartE1

section PartE2
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

end Def

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

/-- the order `h` does not depend on the colouring -/
theorem order_eq (hM : IsIrreducible M) (χ χ' : Bicolouring cs) : χ.order = χ'.order := by
  haveI := hM.1
  have h := (CLSOL.card_RR cs hM χ).symm.trans (CLSOL.card_RR cs hM χ')
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h

theorem isSol_col (hM : IsIrreducible M) (χ χ' : Bicolouring cs) {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSol cs χ f z) : IsSol cs χ' f z := by
  unfold IsSol at h ⊢; rw [← order_eq cs hM χ χ']; exact h

/-- **edge, last sentence**: the `p_j` depend on `W` and on the positive factors only -/
theorem pb_col (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {χ χ' : Bicolouring cs} {c : B → ℝ} {p p' : B → (B → ℂ) → ℂ} (h : IsPB cs χ ω c p) (h' : IsPB cs χ' ω c p') :
    ∀ j, Set.EqOn (p j) (p' j) (closure (tube M)) := by
  intro j z hz
  have h1 : CLBOUND.BV cs χ (tube M) (p' j) := ⟨fun z hz => isSol_col cs hM χ' χ ((h'.1 j).1 z hz), (h'.1 j).2⟩
  have h2 := CLBOUND.zero_edges cs χ hM hω (CLBOUND.BV.lin cs χ (h.1 j) h1 1 (-1)) (fun i => by rw [h.2, h'.2]; ring) z hz
  linear_combination h2

theorem pb_scale (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {c c' : B → ℝ} {p p' : B → (B → ℂ) → ℂ} (h : IsPB cs χ ω c p) (h' : IsPB cs χ ω c' p') (hc' : ∀ j, c' j ≠ 0) :
    ∀ j, ∀ z ∈ closure (tube M), p j z = ((c j / c' j : ℝ) : ℂ) * p' j z := by
  intro j z hz
  have h2 := CLBOUND.zero_edges cs χ hM hω (CLBOUND.BV.lin cs χ (h.1 j) (h'.1 j) 1 (-((c j / c' j : ℝ) : ℂ))) (fun i => by
    rw [h.2, h'.2]
    split_ifs with hij
    · have h3 : (c' j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc' j)
      push_cast; field_simp; ring
    · ring) z hz
  linear_combination h2

theorem reg_pc (hM : IsIrreducible M) (e e' : Reg cs) : ∃ γ : ℝ → Reg cs, Continuous γ ∧ γ 0 = e ∧ γ 1 = e' := by
  haveI : PathConnectedSpace (Reg cs) := isPathConnected_iff_pathConnectedSpace.1 (reg_path cs e.2)
  let q := PathConnectedSpace.somePath e e'
  exact ⟨q.extend, q.continuous_extend, q.extend_zero, q.extend_one⟩

theorem tube_pt (hM : IsIrreducible M) (χ : Bicolouring cs) : ∃ e : Reg cs, vc cs e.1 ∈ tube M := by
  have h0 : (0 : B → ℂ) ∈ closure (tube M) := by rw [CLBOUND.closure_tube cs χ hM]; intro j; simp
  obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨_, h0⟩
  have h1 : ∀ b ∈ PR cs, pr M b z ≠ 0 := fun b hb => noMirror_tube cs z hz ⟨b, by have h := hb; unfold PR at h; classical exact (Finset.mem_filter.1 h).1⟩ ((mem_PR cs).1 hb).2
  obtain ⟨e, he⟩ := CLRFUNIQ.reg_of cs h1
  exact ⟨e, by rw [he]; exact hz⟩

/-- a real form is kept by continuation along paths -/
theorem cont_real {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {γ : ℝ → Reg cs} (hγ : ContinuousOn γ (Set.Icc 0 1)) {F : ℝ → (B → ℂ) → ℂ} (h : IsCont cs χ γ F) {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (h0 : F s ∈ R (γ s)) : F s' ∈ R (γ s') := by
  refine (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂' (fun s s' => F s ∈ R (γ s) → F s' ∈ R (γ s')) (fun s hs => ?_) (fun x y z _ _ _ h1 h2 h3 => h2 (h1 h3)) hs hs' h0
  obtain ⟨O, h1, h2, h3, h4, h5⟩ := small cs (γ s) (CLMAXI.sol_ev (h.1 s hs))
  have h6 : ∀ᶠ s' in 𝓝[Set.Icc 0 1] s, vc cs (γ s').1 ∈ O := ((CLRFUNIQ.vc_cont cs).continuousAt.comp_continuousWithinAt (hγ s hs)).eventually (h2.mem_nhds h5)
  filter_upwards [h.2 s hs, h6] with s' a1 a2
  exact ⟨fun h7 => CLRFUNIQ.mem_congr cs hR a1.symm (CLRFUNIQ.along cs hR h2 h3 h4 h1 h5 a2 h7), fun h7 => CLRFUNIQ.along cs hR h2 h3 h4 h1 a2 h5 (CLRFUNIQ.mem_congr cs hR a1 h7)⟩

theorem uu_if (χ : Bicolouring cs) (i : B) (x : ℂ) : (if χ.colour i = true then 1 else Complex.I) * x = uu χ i * x := rfl

/-- a real form with the right values on the tube is a choice -/
theorem rc_of_form {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R)
    (ht : ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, f =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ i, (c i : ℂ) * ((if χ.colour i = true then 1 else Complex.I) * p i z)) : IsRC cs χ p R := by
  have hloc : ∀ e : Reg cs, ∃ q : (B → ℂ) → B → ℂ, ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * q z i := fun e => by
    obtain ⟨q, -, hq⟩ := hR.1 e; exact ⟨q, hq.self_of_nhds⟩
  refine ⟨fun e f hf => CLRFUNIQ.mem_sol cs hR hf, fun e f hf g hg => CLRFUNIQ.mem_congr cs hR hg hf, fun e => ?_, fun e f hf g hg a b => ?_, ht, fun γ hγ F hF => ?_, fun g e f hf => ?_⟩
  · obtain ⟨q, hq⟩ := hloc e
    exact (hq _).2 ⟨0, .of_forall fun z => by simp⟩
  · obtain ⟨q, hq⟩ := hloc e
    obtain ⟨c, hc⟩ := (hq f).1 hf
    obtain ⟨d, hd⟩ := (hq g).1 hg
    refine (hq _).2 ⟨fun i => a * c i + b * d i, ?_⟩
    filter_upwards [hc, hd] with z h1 h2
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  · exact ⟨cont_real cs hR hγ hF (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one), cont_real cs hR hγ hF (Set.right_mem_Icc.2 zero_le_one) (Set.left_mem_Icc.2 zero_le_one)⟩
  · rw [CLRFUNIQ.inv_iff cs hR g e]; simpa only [wC_inv] using hf

/-- two choices are equal -/
theorem rc_uniq (hM : IsIrreducible M) {p : B → (B → ℂ) → ℂ} {R R' : Reg cs → Set ((B → ℂ) → ℂ)} (h : IsRC cs χ p R) (h' : IsRC cs χ p R') : R = R' := by
  have key : ∀ {R R' : Reg cs → Set ((B → ℂ) → ℂ)}, IsRC cs χ p R → IsRC cs χ p R' → ∀ e, R e ⊆ R' e := fun {R R'} h h' e f hf => by
    obtain ⟨e₀, he₀⟩ := tube_pt cs hM χ
    obtain ⟨γ, h1, h2, h3⟩ := reg_pc cs hM e e₀
    subst h2; subst h3
    obtain ⟨F, hF, hF0⟩ := cont_ex cs hM h1.continuousOn (h.sol _ f hf)
    have h4 := (h.path γ h1.continuousOn F hF).1 (h.germ _ f hf _ hF0.symm)
    have h5 := (h'.path γ h1.continuousOn F hF).2 ((h'.tube _ he₀ _).2 ((h.tube _ he₀ _).1 h4))
    exact h'.germ _ _ h5 _ hF0
  exact funext fun e => Set.Subset.antisymm (key h h' e) (key h' h e)

/-- **real**: existence -/
theorem rc_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {c : B → ℝ} (hc : ∀ j, 0 < c j) {p : B → (B → ℂ) → ℂ} (hp : IsPB cs χ ω c p) :
    ∃ R, CLMAXI.IsRealForm cs χ R ∧ IsRC cs χ p R := by
  obtain ⟨p₀, q, d, E, D, hd, -⟩ := half_all cs hM h2 χ hω
  obtain ⟨hR, hRt⟩ := real_form cs hM hω E D
  have h0 : IsPB cs χ ω (fun _ => 1) p₀ := ⟨E.bv, fun i j => by rw [E.edge cs hω]; simp⟩
  have h1 := pb_scale cs hM hω hp h0 (fun _ => one_ne_zero)
  refine ⟨_, hR, rc_of_form cs hR fun e he f => (hRt e he f).trans ?_⟩
  have hev : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ j, p j z = (c j : ℂ) * p₀ j z := by
    filter_upwards [isOpen_tube.mem_nhds he] with z hz j
    rw [h1 j z (subset_closure hz), div_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i / c i, ?_⟩
    filter_upwards [ha, hev] with z h3 h4
    rw [h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc i).ne'
    show (a i : ℂ) * ((if χ.colour i = true then 1 else Complex.I) * p₀ i z) = _
    rw [h4]; push_cast; field_simp
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i * c i, ?_⟩
    filter_upwards [ha, hev] with z h3 h4
    rw [h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = ((a i * c i : ℝ) : ℂ) * ((if χ.colour i = true then 1 else Complex.I) * p₀ i z)
    rw [h4]; push_cast; ring

/-- **the other colouring** gives `i R` -/
theorem rc_other (hM : IsIrreducible M) {χ' : Bicolouring cs} (hχ : ∀ j, χ'.colour j = !χ.colour j) {p : B → (B → ℂ) → ℂ} {R R' : Reg cs → Set ((B → ℂ) → ℂ)} (h : IsRC cs χ p R) (h' : IsRC cs χ' p R') :
    ∀ e, R' e = {f | ∃ g ∈ R e, f = fun z => Complex.I * g z} := by
  let R₂ : Reg cs → Set ((B → ℂ) → ℂ) := fun e => {f | ∃ g ∈ R e, f = fun z => Complex.I * g z}
  have hm : ∀ e f, f ∈ R₂ e ↔ (fun z => -Complex.I * f z) ∈ R e := fun e f => by
    constructor
    · rintro ⟨g, hg, rfl⟩
      have : (fun z => -Complex.I * (Complex.I * g z)) = g := funext fun z => by rw [← mul_assoc]; simp
      rw [this]; exact hg
    · exact fun h1 => ⟨_, h1, funext fun z => by rw [← mul_assoc]; simp⟩
  have h2 : IsRC cs χ' p R₂ := by
    refine ⟨?_, fun e f hf g hg => ?_, fun e => ?_, fun e f hf g hg a b => ?_, fun e he f => ?_, fun γ hγ F hF => ?_, fun g e f hf => ?_⟩
    · rintro e _ ⟨g, hg, rfl⟩
      exact isSol_col cs hM χ χ' (CLSOL.isSol_congr cs χ (.of_forall fun z => by simp) (CLSOL.isSol_lin cs χ (h.sol e g hg) (h.sol e g hg) Complex.I 0).1)
    · rw [hm] at hf ⊢; exact h.germ e _ hf _ (hg.mono fun z hz => by simp only [hz])
    · rw [hm]; simpa using h.zero e
    · rw [hm] at hf hg ⊢
      refine h.germ e _ (h.lin e _ hf _ hg a b) _ (.of_forall fun z => ?_)
      show (a : ℂ) * (-Complex.I * f z) + b * (-Complex.I * g z) = -Complex.I * (a * f z + b * g z); ring
    · rw [hm, h.tube e he]
      have hu : ∀ i x, -Complex.I * ((if χ'.colour i = true then 1 else Complex.I) * x) = ((if χ.colour i = true then 1 else -1 : ℝ) : ℂ) * ((if χ.colour i = true then 1 else Complex.I) * x) * (if χ.colour i = true then 1 else 1) := fun i x => by
        rw [hχ]; cases χ.colour i
        · simp
        · simp [← mul_assoc]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨fun i => (if χ.colour i = true then 1 else -1) * c i, ?_⟩
        filter_upwards [hc] with z hz
        have h3 : f z = Complex.I * (-Complex.I * f z) := by rw [← mul_assoc]; simp
        rw [h3, hz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h4 := hu i (p i z)
        rw [hχ]; cases χ.colour i
        · simp; ring_nf; simp
        · simp; ring
      · rintro ⟨c, hc⟩
        refine ⟨fun i => (if χ.colour i = true then 1 else -1) * c i, ?_⟩
        filter_upwards [hc] with z hz
        rw [hz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hχ]; cases χ.colour i
        · simp; ring
        · simp; ring_nf; simp
    · rw [hm, hm]
      refine h.path γ hγ (fun s z => -Complex.I * F s z) ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have h5 := isSol_col cs hM χ' χ (hF.1 s hs)
        exact CLSOL.isSol_congr cs χ (.of_forall fun z => by simp) (CLSOL.isSol_lin cs χ h5 h5 (-Complex.I) 0).1
      · filter_upwards [hF.2 s hs] with s' h6 using h6.mono fun z hz => by simp only [hz]
    · rw [hm] at hf ⊢; exact h.act g e _ hf
  intro e
  rw [rc_uniq cs hM h' h2]

end U
end FLISO1P
end PartE2

section PartF1
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ
open CLFLOW (Rg Rg_iff Rg_vc frame_nhds pr_inj Rg_open)

/-! ### Gronwall with a variable coefficient -/
section G
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gronV {Y Y' : ℝ → E} {k : ℝ → ℝ} (hk : ContinuousOn k (Set.Icc 0 1)) (hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y (Y' s) (Set.Icc 0 1) s) (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Y' s‖ ≤ k s * ‖Y s‖) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Y s‖ ≤ Real.exp (∫ u in (0 : ℝ)..s, k u) * ‖Y 0‖ := by
  let k' : ℝ → ℝ := Set.IccExtend zero_le_one (Set.restrict (Set.Icc (0 : ℝ) 1) k)
  have hk' : Continuous k' := (continuousOn_iff_continuous_restrict.1 hk).Icc_extend'
  have hkk : ∀ s ∈ Set.Icc (0 : ℝ) 1, k' s = k s := fun s hs => by simp only [k', Set.IccExtend_of_mem zero_le_one _ hs]; rfl
  have hint : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..s, k' u = ∫ u in (0 : ℝ)..s, k u := fun s hs => intervalIntegral.integral_congr fun u hu => hkk u (by
    rw [Set.uIcc_of_le hs.1] at hu; exact ⟨hu.1, hu.2.trans hs.2⟩)
  have key : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Y s‖ ≤ (‖Y 0‖ + ε) * Real.exp ((∫ u in (0 : ℝ)..s, k' u) + ε * s) := fun ε hε => by
    have hB : ∀ s, HasDerivAt (fun s => (‖Y 0‖ + ε) * Real.exp ((∫ u in (0 : ℝ)..s, k' u) + ε * s)) ((‖Y 0‖ + ε) * (Real.exp ((∫ u in (0 : ℝ)..s, k' u) + ε * s) * (k' s + ε))) s := fun s => by
      have h1 : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, k' u) (k' s) s := intervalIntegral.integral_hasDerivAt_right (hk'.intervalIntegrable _ _) (hk'.stronglyMeasurableAtFilter _ _) hk'.continuousAt
      have h2 : HasDerivAt (fun s : ℝ => ε * s) ε s := by simpa using (hasDerivAt_id s).const_mul ε
      exact ((h1.add h2).exp).const_mul _
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f' := Y') (fun s hs => (hY s hs).continuousWithinAt) (fun s hs => ?_) (B := fun s => (‖Y 0‖ + ε) * Real.exp ((∫ u in (0 : ℝ)..s, k' u) + ε * s)) ?_ (fun s _ => (hB s).continuousAt.continuousWithinAt) (fun s _ => (hB s).hasDerivWithinAt) fun s hs he => ?_
    · exact (hY s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hs.2) (Set.Icc_subset_Icc_left hs.1))
    · simp; exact hε.le
    · have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have hp : 0 < (‖Y 0‖ + ε) * Real.exp ((∫ u in (0 : ℝ)..s, k' u) + ε * s) := by positivity
      have h3 := hb s hs'
      rw [he, ← hkk s hs'] at h3
      refine h3.trans_lt ?_
      nlinarith
  intro s hs
  rw [← hint s hs]
  have h1 : Tendsto (fun ε : ℝ => (‖Y 0‖ + ε) * Real.exp ((∫ u in (0 : ℝ)..s, k' u) + ε * s)) (𝓝[>] 0) (𝓝 ((‖Y 0‖ + 0) * Real.exp ((∫ u in (0 : ℝ)..s, k' u) + 0 * s))) := by
    have : Continuous fun ε : ℝ => (‖Y 0‖ + ε) * Real.exp ((∫ u in (0 : ℝ)..s, k' u) + ε * s) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε s hs)
  rw [add_zero, zero_mul, add_zero, mul_comm] at h2; exact h2

theorem gronV1 {Y Y' : ℝ → E} {k : ℝ → ℝ} (hk : ContinuousOn k (Set.Icc 0 1)) (hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y (Y' s) (Set.Icc 0 1) s) (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Y' s‖ ≤ k s * ‖Y s‖) :
    ‖Y 1‖ ≤ Real.exp (∫ u in (0 : ℝ)..1, k u) * ‖Y 0‖ ∧ ‖Y 0‖ ≤ Real.exp (∫ u in (0 : ℝ)..1, k u) * ‖Y 1‖ := by
  refine ⟨gronV hk hY hb 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hm : Set.MapsTo (fun s : ℝ => 1 - s) (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := gronV (Y := fun s => Y (1 - s)) (Y' := fun s => -Y' (1 - s)) (k := fun s => k (1 - s)) (hk.comp (by fun_prop) hm) (fun s hs => by
    have h2 : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1 : ℝ) (Set.Icc 0 1) s := by simpa using ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
    exact ((hY _ (hm hs)).scomp s h2 hm).congr_deriv (by simp)) (fun s hs => by rw [norm_neg]; exact hb _ (hm hs)) 1 ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegral.integral_comp_sub_left (fun u => k u) 1] at h1
  simpa using h1
end G

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

end Def

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

theorem nm_nonneg (x v : B → ℂ) : 0 ≤ nm cs x v := norm_nonneg _

theorem nm_le {x v : B → ℂ} (hx : x ∈ Rg cs) {A : ℝ} (hA : 0 ≤ A) : nm cs x v ≤ A ↔ ∀ b ∈ PR cs, ‖pr M b v‖ ≤ A * ‖pr M b x‖ := by
  rw [nm, pi_norm_le_iff_of_nonneg hA]
  have h1 : ∀ b ∈ PR cs, (‖pr M b v / pr M b x‖ ≤ A ↔ ‖pr M b v‖ ≤ A * ‖pr M b x‖) := fun b hb => by rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hx b hb))]
  exact ⟨fun h b hb => (h1 b hb).1 (h ⟨b, hb⟩), fun h b => (h1 b.1 b.2).2 (h b.1 b.2)⟩

theorem PR_RR {P : (B →₀ ℝ) → Prop} (h1 : ∀ b ∈ PR cs, P b) (h2 : ∀ b, P b → P (-b)) : ∀ b ∈ CLSOL.RR cs, P b := fun b hb => by
  rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
  · exact h1 b ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 hb, h⟩)
  · have h3 := h2 _ (h1 (-b) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs hb), fun i => by have := h i; simpa using this⟩))
    rwa [neg_neg] at h3

theorem RR_PR : ∀ b ∈ PR cs, b ∈ CLSOL.RR cs := fun b hb => (CLSOL.mem_RR cs).2 ((mem_PR cs).1 hb).1

/-- **the connection is bounded** -/
theorem ups_bd {x ξ v : B → ℂ} (hx : x ∈ Rg cs) : nm cs x (Ups cs x ξ v) ≤ (3 * (CLSOL.RR cs).card) * nm cs x ξ * nm cs x v := by
  have hA := nm_nonneg cs x ξ
  have hB := nm_nonneg cs x v
  refine (nm_le cs hx (by positivity)).2 fun b hb => ?_
  have h1 := (nm_le cs hx hA).1 le_rfl
  have h2 := (nm_le cs hx hB).1 le_rfl
  have h3 := CLFLOWR.conn cs (z := x) (ξ := ξ) (v := v) hA hB (PR_RR cs hx fun b h => by rw [pr_neg]; exact neg_ne_zero.2 h)
    (PR_RR cs h1 fun b h => by rw [pr_neg, pr_neg, norm_neg, norm_neg]; exact h) (PR_RR cs h2 fun b h => by rw [pr_neg, pr_neg, norm_neg, norm_neg]; exact h) (RR_PR cs b hb)
  have h4 : pr M b (Ups cs x ξ v) = 1 / 2 * ∑ u ∈ CLSOL.RR cs, pr M u ξ * pr M u v / pr M u x * (F16.CoxeterMatrix.geometricForm M b u : ℂ) := by
    rw [← CLFLOWR.half_sum cs (fun u => pr M u ξ * pr M u v / pr M u x * (F16.CoxeterMatrix.geometricForm M b u : ℂ)) fun u => by simp only [pr_neg, map_neg]; push_cast; ring, Ups, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, pr_cv, smul_eq_mul]
  rw [h4, norm_mul]
  have h5 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  calc _ ≤ 1 * ((CLSOL.RR cs).card * (3 * nm cs x ξ * nm cs x v) * ‖pr M b x‖) := mul_le_mul h5 h3 (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-! ### flat vectors of a frame -/
theorem ffv_spec {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) (l : B → ℂ) (i : B) :
    fderiv ℂ (fun z => Q z i) (vc cs e.1) ((fderiv ℂ Q (vc cs e.1)).inverse l) = l i := by
  obtain ⟨h1, L, hL⟩ := hQ
  rw [← fd_coord (fun i => (h1 i).1.differentiableAt) _ i, ← hL, ContinuousLinearMap.inverse_equiv]
  show L (L.symm l) i = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem ffv_eq {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) {l v : B → ℂ} (h : ∀ i, fderiv ℂ (fun z => Q z i) (vc cs e.1) v = l i) : (fderiv ℂ Q (vc cs e.1)).inverse l = v :=
  CLFLOWR.frame_inj cs hQ fun i => by rw [ffv_spec cs hQ, h]

theorem ffv_fd {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) (hev : ∀ᶠ e' : Reg cs in 𝓝 e, CLMAXI.IsFrame cs χ Q e') (l : B → ℂ) :
    ∃ D : (B → ℂ) →L[ℂ] (B → ℂ), HasFDerivAt (fun z => (fderiv ℂ Q z).inverse l) D (vc cs e.1) ∧ ∀ ξ, D ξ = -Ups cs (vc cs e.1) ξ ((fderiv ℂ Q (vc cs e.1)).inverse l) := by
  have h1 : DifferentiableAt ℂ (fun z => (fderiv ℂ Q z).inverse l) (vc cs e.1) := by
    obtain ⟨hs, L, hL⟩ := hQ
    have h2 : AnalyticAt ℂ Q (vc cs e.1) := by
      have : AnalyticAt ℂ (fun y i => Q y i) (vc cs e.1) := AnalyticAt.pi fun i => (hs i).1
      exact this
    have h3 : ContDiffAt ℂ 1 ContinuousLinearMap.inverse (fderiv ℂ Q (vc cs e.1)) := by rw [← hL]; exact contDiffAt_map_inverse L
    have h4 : DifferentiableAt ℂ (fun z => (fderiv ℂ Q z).inverse) (vc cs e.1) := (h3.differentiableAt one_ne_zero).comp _ h2.fderiv.differentiableAt
    exact h4.clm_apply (differentiableAt_const l)
  refine ⟨_, h1.hasFDerivAt, fun ξ => ?_⟩
  let γ : ℝ → B → ℂ := fun t => vc cs e.1 + t • ξ
  have hγ0 : γ 0 = vc cs e.1 := by simp [γ]
  have hγ : HasDerivAt γ ξ 0 := (((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add (vc cs e.1)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t => (fderiv ℂ Q (γ t)).inverse l) (fderiv ℂ (fun z => (fderiv ℂ Q z).inverse l) (vc cs e.1) ξ) 0 := by
    have := (h1.hasFDerivAt.restrictScalars ℝ)
    rw [← hγ0] at this ⊢
    exact this.comp_hasDerivAt (0 : ℝ) hγ
  have hreg : ∀ᶠ t : ℝ in 𝓝 0, ∃ e' : Reg cs, vc cs e'.1 = γ t ∧ CLMAXI.IsFrame cs χ Q e' := by
    have h5 : ∀ᶠ z in 𝓝 (vc cs e.1), ∃ e' : Reg cs, vc cs e'.1 = z ∧ CLMAXI.IsFrame cs χ Q e' := by
      obtain ⟨N, hN, hNo, heN⟩ := eventually_nhds_iff.1 hev
      filter_upwards [((vc_open cs).isOpenMap N hNo).mem_nhds ⟨e, heN, rfl⟩] with z ⟨e', he', hz⟩ using ⟨e', hz, hN e' he'⟩
    rw [← hγ0] at h5
    exact hγ.continuousAt.eventually h5
  refine CLFLOWR.frame_inj cs hQ fun j => ?_
  have h3 := CLFLOWR.sol_dd2 cs (f := fun z => Q z j) (γ := γ) (v := fun t => (fderiv ℂ Q (γ t)).inverse l) (t := 0) (by rw [hγ0]; exact hQ.1 j) hγ h2
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℂ (fun z => Q z j) (γ t) ((fderiv ℂ Q (γ t)).inverse l)) 0 0 := (hasDerivAt_const (0 : ℝ) (l j)).congr_of_eventuallyEq (hreg.mono fun t ⟨e', h6, h7⟩ => by
    show fderiv ℂ (fun z => Q z j) (γ t) ((fderiv ℂ Q (γ t)).inverse l) = l j; rw [← h6]; exact ffv_spec cs h7 l j)
  have h5 := h3.unique h4
  rw [hγ0] at h5
  rw [map_neg, Ups, map_sum]
  simp only [map_smul, smul_eq_mul]
  linear_combination h5

/-! ### the map `j_x` -/
theorem isJ_uniq {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {e : Reg cs} {v v' w : B → ℂ} (h : ∀ f ∈ R e, fderiv ℂ f (vc cs e.1) w = starRingEnd ℂ (fderiv ℂ f (vc cs e.1) v))
    (h' : ∀ f ∈ R e, fderiv ℂ f (vc cs e.1) v' = starRingEnd ℂ (fderiv ℂ f (vc cs e.1) v)) : w = v' := by
  obtain ⟨Q, hQ, hev⟩ := frame_nhds cs hR e
  exact CLFLOWR.frame_inj cs hQ fun i => by rw [h _ (hev.self_of_nhds.2.1 i), h' _ (hev.self_of_nhds.2.1 i)]

theorem isJ_ex {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) (e : Reg cs) : ∃ J, IsJ cs R e J := by
  obtain ⟨Q, hQ, hev⟩ := frame_nhds cs hR e
  refine ⟨fun v => (fderiv ℂ Q (vc cs e.1)).inverse fun i => starRingEnd ℂ (fderiv ℂ (fun z => Q z i) (vc cs e.1) v), fun f hf v => ?_⟩
  obtain ⟨c, hc⟩ := (hev.self_of_nhds.2.2 f).1 hf
  have h1 : fderiv ℂ f (vc cs e.1) = ∑ i, (c i : ℂ) • fderiv ℂ (fun z => Q z i) (vc cs e.1) := by
    have h2 : HasFDerivAt (fun z => ∑ i, (c i : ℂ) * Q z i) (∑ i, (c i : ℂ) • fderiv ℂ (fun z => Q z i) (vc cs e.1)) (vc cs e.1) :=
      HasFDerivAt.fun_sum fun i _ => ((hQ.1 i).1.differentiableAt.hasFDerivAt).const_mul _
    exact (h2.congr_of_eventuallyEq hc).fderiv
  rw [h1]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => by rw [ffv_spec cs hQ]

theorem isJ_all {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) (e : Reg cs) : ∃! J, IsJ cs R e J := by
  obtain ⟨J, hJ⟩ := isJ_ex cs hR e
  exact ⟨J, hJ, fun J' hJ' => funext fun v => isJ_uniq cs hR (fun f hf => hJ' f hf v) fun f hf => hJ f hf v⟩

theorem isJ_anti {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {e : Reg cs} {J : (B → ℂ) → B → ℂ} (hJ : IsJ cs R e J) :
    (∀ v w, J (v + w) = J v + J w) ∧ ∀ (c : ℂ) v, J (c • v) = starRingEnd ℂ c • J v :=
  ⟨fun v w => isJ_uniq cs hR (fun f hf => hJ f hf (v + w)) fun f hf => by rw [map_add, hJ f hf, hJ f hf, map_add, map_add],
   fun c v => isJ_uniq cs hR (fun f hf => hJ f hf (c • v)) fun f hf => by rw [map_smul, hJ f hf, map_smul, smul_eq_mul, smul_eq_mul, map_mul]⟩

end U
end FLISO1P
end PartF1

section PartF2
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ
open CLFLOW (Rg Rg_iff Rg_vc frame_nhds pr_inj Rg_open)

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

theorem nm_cont {γ δ : ℝ → B → ℂ} {S : Set ℝ} (hγ : ContinuousOn γ S) (hδ : ContinuousOn δ S) (h : ∀ s ∈ S, γ s ∈ Rg cs) : ContinuousOn (fun s => nm cs (γ s) (δ s)) S :=
  (continuousOn_pi.2 fun b : PR cs => ((pr M b.1).continuous.comp_continuousOn hδ).div ((pr M b.1).continuous.comp_continuousOn hγ) fun s hs => h s hs b.1 b.2).norm

/-- **second claim**: the values of the roots change by a factor between `e^{-ℓ}` and `e^ℓ` -/
theorem root_len {γ : ℝ → B → ℂ} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Rg cs) {b : B →₀ ℝ} (hb : b ∈ PR cs) :
    Real.exp (-len cs γ) ≤ ‖pr M b (γ 1) / pr M b (γ 0)‖ ∧ ‖pr M b (γ 1) / pr M b (γ 0)‖ ≤ Real.exp (len cs γ) := by
  have hd := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have h1 := gronV1 (Y := fun s => pr M b (γ s)) (Y' := fun s => pr M b (derivWithin γ (Set.Icc 0 1) s)) (nm_cont cs hγ.continuousOn hd h)
    (fun s hs => ((pr M b).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt s ((hγ.differentiableOn one_ne_zero) s hs).hasDerivWithinAt)
    fun s hs => (nm_le cs (h s hs) (nm_nonneg cs _ _)).1 le_rfl b hb
  have h0 : 0 < ‖pr M b (γ 0)‖ := norm_pos_iff.2 (h 0 ⟨le_rfl, zero_le_one⟩ b hb)
  have e1 : ∫ u in (0 : ℝ)..1, nm cs (γ u) (derivWithin γ (Set.Icc 0 1) u) = len cs γ := rfl
  rw [e1] at h1
  rw [norm_div, div_le_iff₀ h0, le_div_iff₀ h0, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact ⟨h1.2, h1.1⟩

/-- a frame that is continued along a path; its members stay in a real form -/
theorem frame_path (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {γ : ℝ → Reg cs} (hγ : ContinuousOn γ (Set.Icc 0 1)) :
    ∃ F : ℝ → (B → ℂ) → B → ℂ, (∀ s ∈ Set.Icc (0 : ℝ) 1, IsFr cs χ (F s) (γ s)) ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, (fun z => F s z i) ∈ R (γ s)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s' in 𝓝[Set.Icc 0 1] s, F s' =ᶠ[𝓝 (vc cs (γ s').1)] F s := by
  classical
  obtain ⟨Q, hQ, hev⟩ := frame_nhds cs hR (γ 0)
  have hQ' : IsFr cs χ Q (γ 0) := (isFr_frame cs hM).2 hQ
  obtain ⟨σ, h1, h2, h3⟩ := path_lift cs hM hγ (mkU cs χ (γ 0) Q hQ') rfl
  obtain ⟨φ, h4, h5⟩ := lift_cont cs hM h1 hγ h3
  have h6 : ∀ i, IsCont cs χ γ fun s z => φ s z i := fun i => by
    have := h5 (Pi.single i 1)
    have e : (fun (s : ℝ) (z : B → ℂ) => ∑ a, (Pi.single i 1 : B → ℂ) a * φ s z a) = fun s z => φ s z i := by
      funext s z
      rw [Finset.sum_eq_single i (fun a _ ha => by rw [Pi.single_eq_of_ne ha, zero_mul]) fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, one_mul]
    rwa [e] at this
  have hm0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h7 : φ 0 =ᶠ[𝓝 (vc cs (γ 0).1)] Q := by
    obtain ⟨h, h8⟩ := h4 0 hm0
    rw [h2] at h8
    exact ((mkU_eq cs).1 h8.symm).2
  refine ⟨φ, fun s hs => (h4 s hs).choose, fun s hs i => cont_real cs hR hγ (h6 i) hm0 hs (mem_congr cs hR (h7.symm.mono fun z hz => congrFun hz i) (hev.self_of_nhds.2.1 i)), fun s hs => ?_⟩
  have h9 := eventually_all.2 fun i => (h6 i).2 s hs
  filter_upwards [h9] with s' h10
  filter_upwards [eventually_all.2 h10] with z hz using funext hz

/-- flat vectors along a path -/
theorem flat_len (hM : IsIrreducible M) {e : ℝ → Reg cs} (hγ : ContDiffOn ℝ 1 (fun s => vc cs (e s).1) (Set.Icc 0 1)) {F : ℝ → (B → ℂ) → B → ℂ} (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsFr cs χ (F s) (e s))
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s' in 𝓝[Set.Icc 0 1] s, F s' =ᶠ[𝓝 (vc cs (e s').1)] F s) (l : B → ℂ) :
    nm cs (vc cs (e 1).1) ((fderiv ℂ (F 1) (vc cs (e 1).1)).inverse l) ≤ Real.exp ((3 * (CLSOL.RR cs).card + 1) * len cs fun s => vc cs (e s).1) * nm cs (vc cs (e 0).1) ((fderiv ℂ (F 0) (vc cs (e 0).1)).inverse l) ∧
      nm cs (vc cs (e 0).1) ((fderiv ℂ (F 0) (vc cs (e 0).1)).inverse l) ≤ Real.exp ((3 * (CLSOL.RR cs).card + 1) * len cs fun s => vc cs (e s).1) * nm cs (vc cs (e 1).1) ((fderiv ℂ (F 1) (vc cs (e 1).1)).inverse l) := by
  set γ : ℝ → B → ℂ := fun s => vc cs (e s).1 with hγd
  set V : ℝ → B → ℂ := fun s => (fderiv ℂ (F s) (γ s)).inverse l with hV
  set D : ℝ → B → ℂ := derivWithin γ (Set.Icc 0 1) with hD
  have hr : ∀ s, γ s ∈ Rg cs := fun s => Rg_vc cs (e s)
  have hd := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hγ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (D s) (Set.Icc 0 1) s := fun s hs => ((hγ.differentiableOn one_ne_zero) s hs).hasDerivWithinAt
  have hV' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V (-Ups cs (γ s) (D s) (V s)) (Set.Icc 0 1) s := fun s hs => by
    have hf := (isFr_frame cs hM).1 (h1 s hs)
    obtain ⟨L, h4, h5⟩ := ffv_fd cs hf ((isFr_ev cs hM (h1 s hs)).mono fun e' h => (isFr_frame cs hM).1 h) l
    have h6 : HasDerivWithinAt (fun s' => (fderiv ℂ (F s) (γ s')).inverse l) (L (D s)) (Set.Icc 0 1) s := HasFDerivAt.comp_hasDerivWithinAt (l := fun z => (fderiv ℂ (F s) z).inverse l) (l' := L.restrictScalars ℝ) s (h4.restrictScalars ℝ) (hγ' s hs)
    rw [h5] at h6
    exact h6.congr_of_eventuallyEq ((h3 s hs).mono fun s' h7 => by show (fderiv ℂ (F s') (γ s')).inverse l = _; rw [h7.fderiv_eq]) rfl
  set c : ℝ := 3 * (CLSOL.RR cs).card with hc
  have hc0 : 0 ≤ c := by positivity
  have h8 := gronV1 (E := PR cs → ℂ) (Y := fun s (b : PR cs) => pr M b.1 (V s) / pr M b.1 (γ s))
    (Y' := fun s (b : PR cs) => (pr M b.1 (-Ups cs (γ s) (D s) (V s)) * pr M b.1 (γ s) - pr M b.1 (V s) * pr M b.1 (D s)) / pr M b.1 (γ s) ^ 2) (k := fun s => (c + 1) * nm cs (γ s) (D s))
    (continuousOn_const.mul (nm_cont cs hγ.continuousOn hd fun s _ => hr s)) (fun s hs => hasDerivWithinAt_pi.2 fun b =>
      (((pr M b.1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt s (hV' s hs)).div (((pr M b.1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt s (hγ' s hs)) (hr s b.1 b.2)) fun s hs => by
      have hN : ‖fun b : PR cs => pr M b.1 (V s) / pr M b.1 (γ s)‖ = nm cs (γ s) (V s) := rfl
      have p1 := nm_nonneg cs (γ s) (D s)
      have p2 := nm_nonneg cs (γ s) (V s)
      rw [hN]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
      have hb0 : 0 < ‖pr M b.1 (γ s)‖ := norm_pos_iff.2 (hr s b.1 b.2)
      have a1 := (nm_le cs (hr s) (nm_nonneg cs _ _)).1 (le_refl (nm cs (γ s) (Ups cs (γ s) (D s) (V s)))) b.1 b.2
      have a2 := ups_bd cs (ξ := D s) (v := V s) (hr s)
      have a3 := (nm_le cs (hr s) p1).1 le_rfl b.1 b.2
      have a4 := (nm_le cs (hr s) p2).1 le_rfl b.1 b.2
      show ‖(pr M b.1 (-Ups cs (γ s) (D s) (V s)) * pr M b.1 (γ s) - pr M b.1 (V s) * pr M b.1 (D s)) / pr M b.1 (γ s) ^ 2‖ ≤ _
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity), map_neg]
      set g := ‖pr M b.1 (γ s)‖
      set d := nm cs (γ s) (D s)
      set v := nm cs (γ s) (V s)
      calc _ ≤ ‖pr M b.1 (Ups cs (γ s) (D s) (V s))‖ * g + ‖pr M b.1 (V s)‖ * ‖pr M b.1 (D s)‖ := by
            refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul, norm_neg]
        _ ≤ (c * d * v * g) * g + (v * g) * (d * g) := add_le_add (mul_le_mul_of_nonneg_right (a1.trans (mul_le_mul_of_nonneg_right a2 hb0.le)) hb0.le) (mul_le_mul a4 a3 (norm_nonneg _) (by positivity))
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at h8
  exact h8

/-- **third claim**: the norm of `j_x` along a path -/
theorem j_len (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {e : ℝ → Reg cs} (hγ : ContDiffOn ℝ 1 (fun s => vc cs (e s).1) (Set.Icc 0 1)) {J₀ J₁ : (B → ℂ) → B → ℂ}
    (h0 : IsJ cs R (e 0) J₀) (h1 : IsJ cs R (e 1) J₁) {N : ℝ} (hN : 0 ≤ N) (hJ : ∀ v, nm cs (vc cs (e 0).1) (J₀ v) ≤ N * nm cs (vc cs (e 0).1) v) :
    ∀ v, nm cs (vc cs (e 1).1) (J₁ v) ≤ Real.exp (2 * (3 * (CLSOL.RR cs).card + 1) * len cs fun s => vc cs (e s).1) * N * nm cs (vc cs (e 1).1) v := by
  intro v
  have hc : ContinuousOn e (Set.Icc 0 1) := (vc_open cs).isInducing.continuousOn_iff.2 hγ.continuousOn
  obtain ⟨F, a1, a2, a3⟩ := frame_path cs hM hR hc
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have f0 := (isFr_frame cs hM).1 (a1 0 m0)
  have f1 := (isFr_frame cs hM).1 (a1 1 m1)
  set l : B → ℂ := fun i => fderiv ℂ (fun z => F 1 z i) (vc cs (e 1).1) v with hl
  have b1 : (fderiv ℂ (F 1) (vc cs (e 1).1)).inverse l = v := ffv_eq cs f1 fun i => rfl
  have b2 : (fderiv ℂ (F 1) (vc cs (e 1).1)).inverse (fun i => starRingEnd ℂ (l i)) = J₁ v := ffv_eq cs f1 fun i => h1 _ (a2 1 m1 i) v
  have b3 : (fderiv ℂ (F 0) (vc cs (e 0).1)).inverse (fun i => starRingEnd ℂ (l i)) = J₀ ((fderiv ℂ (F 0) (vc cs (e 0).1)).inverse l) := ffv_eq cs f0 fun i => by
    rw [h0 _ (a2 0 m0 i), ffv_spec cs f0]
  have c1 := (flat_len cs hM hγ a1 a3 l).2
  have c2 := (flat_len cs hM hγ a1 a3 fun i => starRingEnd ℂ (l i)).1
  rw [b1] at c1
  rw [b2, b3] at c2
  set E := Real.exp ((3 * (CLSOL.RR cs).card + 1) * len cs fun s => vc cs (e s).1) with hE
  have hEE : Real.exp (2 * (3 * (CLSOL.RR cs).card + 1) * len cs fun s => vc cs (e s).1) = E * E := by rw [hE, ← Real.exp_add]; congr 1; ring
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  rw [hEE]
  calc _ ≤ E * (N * (E * nm cs (vc cs (e 1).1) v)) := c2.trans (mul_le_mul_of_nonneg_left ((hJ _).trans (mul_le_mul_of_nonneg_left c1 hN)) hE0)
    _ = _ := by ring

/-! ### the bound for all vectors -/
theorem col_fin : Finite (Bicolouring cs) := Finite.of_injective (fun χ : Bicolouring cs => χ.colour) fun χ χ' h => by cases χ; cases χ'; simp only at h; subst h; rfl

/-- `j` at a multiple of the point: -/
theorem j_scale {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {e e₁ : Reg cs} {l : ℂ} (hl : l ≠ 0) (h : vc cs e₁.1 = l • vc cs e.1) {J J₁ : (B → ℂ) → B → ℂ} (hJ : IsJ cs R e J) (hJ₁ : IsJ cs R e₁ J₁) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ v, J₁ v = ε • J v := by
  have hlc : Complex.exp (Complex.log l) = l := Complex.exp_log hl
  set c := Complex.log l
  set a : ℂ := Complex.exp (kp cs χ * c) * Complex.exp (-c) with ha
  have ha0 : a ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  refine ⟨starRingEnd ℂ a / a, by rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 ha0)], fun v => ?_⟩
  have key : ∀ f ∈ R e, ∃ f₁ ∈ R e₁, ∀ v, fderiv ℂ f₁ (vc cs e₁.1) v = a * fderiv ℂ f (vc cs e.1) v := fun f hf => by
    have hsol := mem_sol cs hR hf
    have h1 := cont_scale cs c e hsol
    have hγ : Continuous fun s : ℝ => mvR cs (c * s) e := (mvR_cont cs).comp (by fun_prop : Continuous fun s : ℝ => ((c * s, e) : ℂ × Reg cs))
    have h2 := cont_real cs hR hγ.continuousOn h1 (s := 0) (s' := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by
      have e1 : mvR cs (c * ((0 : ℝ) : ℂ)) e = e := by rw [Complex.ofReal_zero, mul_zero, mvR_zero]
      rw [e1]
      refine mem_congr cs hR (.of_forall fun z => ?_) hf
      simp)
    have e2 : mvR cs (c * ((1 : ℝ) : ℂ)) e = e₁ := Subtype.ext (vc_inj cs (by rw [vc_mvR, h, Complex.ofReal_one, mul_one, hlc]))
    rw [e2] at h2
    refine ⟨_, h2, fun v => ?_⟩
    have h3 : Complex.exp (-(c * ((1 : ℝ) : ℂ))) • vc cs e₁.1 = vc cs e.1 := by rw [h, smul_smul, Complex.ofReal_one, mul_one, ← hlc, ← Complex.exp_add]; simp
    have h4 : HasFDerivAt f (fderiv ℂ f (vc cs e.1)) (Complex.exp (-(c * ((1 : ℝ) : ℂ))) • vc cs e₁.1) := by rw [h3]; exact hsol.1.differentiableAt.hasFDerivAt
    have h5 := (h4.comp (vc cs e₁.1) ((hasFDerivAt_id (𝕜 := ℂ) (vc cs e₁.1)).const_smul (Complex.exp (-(c * ((1 : ℝ) : ℂ)))))).const_mul (Complex.exp (kp cs χ * (c * ((1 : ℝ) : ℂ))))
    have h6 : fderiv ℂ (fun z => Complex.exp (kp cs χ * (c * ((1 : ℝ) : ℂ))) * f (Complex.exp (-(c * ((1 : ℝ) : ℂ))) • z)) (vc cs e₁.1) = _ := h5.fderiv
    rw [h6]
    show Complex.exp (kp cs χ * (c * ((1 : ℝ) : ℂ))) * fderiv ℂ f (vc cs e.1) (Complex.exp (-(c * ((1 : ℝ) : ℂ))) • v) = _
    rw [map_smul, smul_eq_mul, ha, Complex.ofReal_one, mul_one]; ring
  obtain ⟨Q, hQ, hev⟩ := frame_nhds cs hR e
  refine CLFLOWR.frame_inj cs hQ fun i => ?_
  have hi := hev.self_of_nhds.2.1 i
  obtain ⟨f₁, g1, g2⟩ := key _ hi
  have g3 := hJ₁ f₁ g1 v
  rw [g2, g2, map_mul] at g3
  rw [map_smul, smul_eq_mul, hJ _ hi v]
  field_simp
  linear_combination g3

/-- `j` and the group -/
theorem j_act {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) (g : W) {e : Reg cs} {J J₁ : (B → ℂ) → B → ℂ} (hJ : IsJ cs R e J) (hJ₁ : IsJ cs R (g • e) J₁) (v : B → ℂ) : J₁ (wC cs g v) = wC cs g (J v) := by
  refine isJ_uniq cs hR (e := g • e) (v := wC cs g v) (fun f hf => hJ₁ f hf _) fun f hf => ?_
  have h1 := (inv_iff cs hR g e f).1 hf
  have h2 : ∀ v, fderiv ℂ (fun z => f (wC cs g z)) (vc cs e.1) v = fderiv ℂ f (vc cs (g • e).1) (wC cs g v) := fun v => by
    have h3 : HasFDerivAt f (fderiv ℂ f (vc cs (g • e).1)) (wC cs g (vc cs e.1)) := by rw [wC_vc]; exact (mem_sol cs hR hf).1.differentiableAt.hasFDerivAt
    exact congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L v) (h3.comp (vc cs e.1) (wC cs g).hasFDerivAt).fderiv
  have h4 := hJ _ h1 v
  rwa [h2, h2] at h4

end U
end FLISO1P
end PartF2

section PartF3
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ
open CLFLOW (Rg Rg_iff Rg_vc frame_nhds pr_inj Rg_open)

section Bd
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
local notation "gf" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- `j` in the tube: `dp_j(j_x v) = ε_j conj (dp_j(v))` with numbers `ε_j` of absolute value 1 -/
theorem j_tube (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) {d : B → B → ℝ} (D : TD cs χ p d) (hd : ∀ j k, 3 ≤ M j k → 0 < d j k) (hR : CLMAXI.IsRealForm cs χ R) :
    ∃ ε : B → ℂ, (∀ j, ‖ε j‖ = 1) ∧ ∀ e : Reg cs, vc cs e.1 ∈ OBEDGE.tube M → ∀ J, IsJ cs R e J → ∀ v j, fderiv ℂ (p j) (vc cs e.1) (J v) = ε j * starRingEnd ℂ (fderiv ℂ (p j) (vc cs e.1) v) := by
  classical
  obtain ⟨c, hc, h1⟩ := to_RF cs hM h2 hω E D hd hR
  set s : B → ℂ := fun j => c⁻¹ * uu χ j with hs
  have hs0 : ∀ j, s j ≠ 0 := fun j => mul_ne_zero (inv_ne_zero hc) (uu_ne cs j)
  refine ⟨fun j => starRingEnd ℂ (s j) / s j, fun j => by rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 (hs0 j))], fun e he J hJ v j => ?_⟩
  have h3 : (fun z => s j * p j z) ∈ R e := by
    rw [h1, (real_form cs hM hω E D).2 e he]
    refine ⟨Pi.single j 1, Eventually.of_forall fun z => ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]
    show c * (c⁻¹ * uu χ j * p j z) = ((1 : ℝ) : ℂ) * (uu χ j * p j z)
    push_cast; field_simp
  have h4 := hJ _ h3 v
  have h5 : fderiv ℂ (fun z => s j * p j z) (vc cs e.1) = s j • fderiv ℂ (p j) (vc cs e.1) := (((E.bv j).1 _ he).1.differentiableAt.hasFDerivAt.const_mul (s j)).fderiv
  rw [h5] at h4
  have h6 : s j * fderiv ℂ (p j) (vc cs e.1) (J v) = starRingEnd ℂ (s j * fderiv ℂ (p j) (vc cs e.1) v) := h4
  rw [map_mul] at h6
  have := hs0 j
  field_simp
  linear_combination h6

/-- the norm `|·|` and the group -/
theorem nm_act (g : W) {x : B → ℂ} (hx : x ∈ Rg cs) (v : B → ℂ) : nm cs (wC cs g x) (wC cs g v) ≤ nm cs x v := by
  have hroot : ∀ b ∈ CLSOL.RR cs, ∀ g : W, σ g b ∈ CLSOL.RR cs := fun b hb g => (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((CLSOL.mem_RR cs).1 hb))
  have h1 := PR_RR cs ((nm_le cs hx (nm_nonneg cs x v)).1 le_rfl) fun b h => by rw [pr_neg, pr_neg, norm_neg, norm_neg]; exact h
  have h2 := PR_RR cs (P := fun b => pr M b x ≠ 0) hx fun b h => by rw [pr_neg]; exact neg_ne_zero.2 h
  have h3 : ∀ b ∈ PR cs, ∀ w, pr M b (wC cs g w) = pr M (σ g⁻¹ b) w := fun b _ w => pr_wC cs g b w
  refine (nm_le cs (fun b hb => ?_) (nm_nonneg cs x v)).2 fun b hb => ?_
  · rw [h3 b hb]; exact h2 _ (hroot b (RR_PR cs b hb) g⁻¹)
  · rw [h3 b hb, h3 b hb]; exact h1 _ (hroot b (RR_PR cs b hb) g⁻¹)

/-- **the bound for one colouring** -/
theorem bd1 (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R, CLMAXI.IsRealForm cs χ R → ∀ (e : Reg cs) (J : (B → ℂ) → B → ℂ), IsJ cs R e J → ∀ v, nm cs (vc cs e.1) (J v) ≤ C * nm cs (vc cs e.1) v := by
  classical
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p, q, d, E, D, hd, -⟩ := half_all cs hM h2 χ hω
  set K : ℝ := 2 * (1 + ((PR cs).card : ℝ) ^ 2) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨C, hC, hsec⟩ := CLFLOWR.sector cs hM hω E hK0.le
  refine ⟨C * (1 + K), by positivity, fun R hR e J hJ v => ?_⟩
  obtain ⟨ε, hε, hfld⟩ := j_tube cs hM h2 hω E D hd hR
  set z := vc cs e.1 with hz
  have hzR : z ∈ Rg cs := Rg_vc cs e
  -- the turn
  obtain ⟨l, hl, hl1⟩ := CLFLOWR.turn (PR cs) (fun b => pr M b z) fun b hb => hzR b hb
  obtain ⟨x', y', hxy'⟩ := ptt_surj (l • z)
  have hpr : ∀ b, l * pr M b z = ((gf b x' : ℝ) : ℂ) + Complex.I * ((gf b y' : ℝ) : ℂ) := fun b => by rw [← pr_ptt, ← hxy', map_smul, smul_eq_mul]
  have hre : ∀ b, (l * pr M b z).re = gf b x' := fun b => by rw [hpr]; simp
  have him : ∀ b, (l * pr M b z).im = gf b y' := fun b => by rw [hpr]; simp
  have hxne : ∀ b ∈ PR cs, gf b x' ≠ 0 := fun b hb h0 => by
    have h3 := hl1 b hb
    rw [hre, h0, abs_zero, mul_zero] at h3
    exact mul_ne_zero hl (hzR b hb) (norm_le_zero_iff.1 h3)
  have hy' : ∀ b ∈ CLSOL.RR cs, |gf b y'| ≤ K * |gf b x'| := PR_RR cs (fun b hb => by
      rw [← him, ← hre]; exact (Complex.abs_im_le_norm _).trans (hl1 b hb)) fun b h => by rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, abs_neg, abs_neg]; exact h
  -- the chamber and the scale
  obtain ⟨g, hg⟩ := CLFLOWR.to_ch cs hxne
  set r : ℝ := (1 + ∑ i, gf (simpleRoot i) (σ g x'))⁻¹ with hr
  have hsum : 0 ≤ ∑ i, gf (simpleRoot i) (σ g x') := Finset.sum_nonneg fun i _ => (hg i).le
  have hr0 : 0 < r := by positivity
  set x := r • σ g x' with hx
  set y := r • σ g y' with hy
  have hx0 : ∀ i, 0 < gf (simpleRoot i) x := fun i => by rw [hx, map_smul, smul_eq_mul]; exact mul_pos hr0 (hg i)
  have hx1 : ∀ i, gf (simpleRoot i) x ≤ 1 := fun i => by
    rw [hx, map_smul, smul_eq_mul, hr, inv_mul_le_iff₀ (by positivity), mul_one]
    have := Finset.single_le_sum (f := fun i => gf (simpleRoot i) (σ g x')) (fun i _ => (hg i).le) (Finset.mem_univ i)
    linarith
  have hroot : ∀ b ∈ CLSOL.RR cs, ∀ g : W, σ g b ∈ CLSOL.RR cs := fun b hb g => (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((CLSOL.mem_RR cs).1 hb))
  have hxy : ∀ b ∈ PR cs, |gf b y| ≤ K * gf b x := fun b hb => by
    have h3 := hy' _ (hroot b (RR_PR cs b hb) g⁻¹)
    have h4 : 0 < gf b x := gf_pos cs hb hx0
    rw [← abs_of_pos h4, hx, hy, map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos hr0, gf_act, gf_act]
    calc r * |gf (σ g⁻¹ b) y'| ≤ r * (K * |gf (σ g⁻¹ b) x'|) := mul_le_mul_of_nonneg_left h3 hr0.le
      _ = _ := by ring
  -- the point in the sector
  set L : ℂ := (r : ℂ) * l with hL
  have hL0 : L ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') hl
  have hz1 : wC cs g (L • z) = ptt x y := by
    rw [hL, mul_smul, hxy', map_smul, wC_ptt, hx, hy, ptt, ptt, cv_smul, cv_smul, smul_add, smul_comm (r : ℂ) Complex.I]
  obtain ⟨e₁, he₁⟩ := (Rg_iff cs).1 (CLFLOWR.Rg_smul cs hL0 hzR)
  have hv₂ : vc cs (g • e₁).1 = ptt x y := by
    have h3 : wC cs g (vc cs e₁.1) = vc cs (g • e₁).1 := wC_vc cs g e₁.1
    rw [← h3, he₁, hz1]
  have htube : ptt x y ∈ OBEDGE.tube M := fun i => by rw [ptt_re]; exact hx0 i
  obtain ⟨J₁, hJ₁⟩ := isJ_ex cs hR e₁
  obtain ⟨J₂, hJ₂⟩ := isJ_ex cs hR (g • e₁)
  obtain ⟨η, hη, hJη⟩ := j_scale cs hR hL0 he₁ hJ hJ₁
  -- the bound at the point `g • e₁` for the vector `L • g v`
  have hup : ∀ b ∈ PR cs, ‖pr M b (ptt x y)‖ ≤ (1 + K) * gf b x := fun b hb => by
    rw [pr_ptt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (gf_pos cs hb hx0).le, Real.norm_eq_abs, add_mul, one_mul]
    linarith [hxy b hb]
  have hP : ptt x y ∈ Rg cs := by rw [← hv₂]; exact Rg_vc cs _
  have main : ∀ u, nm cs (ptt x y) (J₂ u) ≤ C * (1 + K) * nm cs (ptt x y) u := fun u => by
    set A := nm cs (ptt x y) u with hA
    have hA0 : 0 ≤ A := nm_nonneg cs _ _
    set lv : B → ℂ := fun j => fderiv ℂ (p j) (ptt x y) u with hlv
    have h3 : CLFLOWR.fv p lv (ptt x y) = u := CLFLOWR.fv_uniq cs hM hω E htube fun j => CLFLOWR.fv_spec cs hM hω E _ htube j
    have h4 : CLFLOWR.fv p (fun j => ε j * starRingEnd ℂ (lv j)) (ptt x y) = J₂ u := CLFLOWR.fv_uniq cs hM hω E htube fun j => by
      have h5 := hfld (g • e₁) (by rw [hv₂]; exact htube) J₂ hJ₂ u j
      rw [hv₂] at h5
      rw [CLFLOWR.fv_spec cs hM hω E _ htube, h5]
    have h5 := (nm_le cs hP hA0).1 le_rfl
    have h6 := hsec x y hx0 hx1 hxy lv ε hε (A * (1 + K)) (by positivity) (fun b hb => by
      rw [h3]
      refine (h5 b hb).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hup b hb) hA0)
    refine (nm_le cs hP (by positivity)).2 fun b hb => ?_
    have h7 : gf b x ≤ ‖pr M b (ptt x y)‖ := by
      rw [← ptt_re b x y]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have h8 := h6 b hb
    rw [h4] at h8
    refine h8.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)); ring
  -- back to `e`
  have hz2 : wC cs g⁻¹ (ptt x y) = L • z := by rw [← hz1, wC_inv]
  have sc : ∀ (c : ℂ) x v, c ≠ 0 → nm cs (c • x) (c • v) = nm cs x v := fun c x v hc => by
    unfold nm; congr 1; funext b; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc]
  have un : ∀ (c : ℂ) x v, nm cs x (c • v) = ‖c‖ * nm cs x v := fun c x v => by
    unfold nm; rw [← norm_smul]; congr 1; funext b; rw [map_smul, smul_eq_mul, mul_div_assoc]; rfl
  have hLR : L • z ∈ Rg cs := CLFLOWR.Rg_smul cs hL0 hzR
  have e1 : nm cs z (J v) = nm cs (L • z) (L • J v) := (sc L z _ hL0).symm
  have e2 : L • J v = (L * η⁻¹) • J₁ v := by rw [hJη, smul_smul, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hη]; exact one_ne_zero)), mul_one]
  have e3 : ‖L * η⁻¹‖ = ‖L‖ := by rw [norm_mul, norm_inv, hη, inv_one, mul_one]
  have e4 : nm cs (L • z) (J₁ v) ≤ nm cs (ptt x y) (J₂ (wC cs g v)) := by
    have h3 := nm_act cs g⁻¹ hP (J₂ (wC cs g v))
    have h4 := j_act cs hR g hJ₁ hJ₂ v
    rw [hz2, h4, wC_inv] at h3
    rwa [h4]
  have e5 : nm cs (ptt x y) (wC cs g v) ≤ nm cs (L • z) v := by rw [← hz1]; exact nm_act cs g hLR v
  calc _ = ‖L‖ * nm cs (L • z) (J₁ v) := by rw [e1, e2, un, e3]
    _ ≤ ‖L‖ * (C * (1 + K) * nm cs (L • z) v) := mul_le_mul_of_nonneg_left (e4.trans ((main _).trans (mul_le_mul_of_nonneg_left e5 (by positivity)))) (norm_nonneg _)
    _ = C * (1 + K) * nm cs (L • z) (L • v) := by rw [un]; ring
    _ = _ := by rw [sc L z v hL0]

/-- **bd for all vectors**, one constant for the group -/
theorem bd_all (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : Bicolouring cs) R, CLMAXI.IsRealForm cs χ R → ∀ (e : Reg cs) (J : (B → ℂ) → B → ℂ), IsJ cs R e J → ∀ v, nm cs (vc cs e.1) (J v) ≤ C * nm cs (vc cs e.1) v := by
  haveI := col_fin cs
  haveI := Fintype.ofFinite (Bicolouring cs)
  choose C h1 h3 using fun χ : Bicolouring cs => bd1 cs hM h2 χ
  refine ⟨∑ χ, C χ, Finset.sum_nonneg fun χ _ => h1 χ, fun χ R hR e J hJ v => (h3 χ R hR e J hJ v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun χ _ => h1 χ) (Finset.mem_univ χ)) (nm_nonneg cs _ _)

end Bd
end FLISO1P
end PartF3

section PartG1
open Topology Filter

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ
open CLFLOW (Rg Rg_iff Rg_vc frame_nhds)

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable {A : Type} [Fintype A]

end Def

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

/-- a lift of a path to the pairs is the continuation of the frame -/
theorem lift_is_cont (hM : IsIrreducible M) {γ : ℝ → Reg cs} (hγ : ContinuousOn γ (Set.Icc 0 1)) {σ : ℝ → UT cs χ A} (hσ : ContinuousOn σ (Set.Icc 0 1)) (hp : ∀ s ∈ Set.Icc (0 : ℝ) 1, UT.pt cs χ (σ s) = γ s) {f : (B → ℂ) → A → ℂ} {h : IsFr cs χ f (γ 0)}
    (h0 : σ 0 = mkU cs χ (γ 0) f h) {Φ : ℝ → (B → ℂ) → A → ℂ} (hΦ : IsContF cs χ γ Φ) (hΦ0 : Φ 0 =ᶠ[𝓝 (vc cs (γ 0).1)] f) : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ h', σ s = mkU cs χ (γ s) (Φ s) h' := by
  classical
  obtain ⟨φ, h4, h5⟩ := lift_cont cs hM hσ hγ hp
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨h1, h2⟩ := h4 0 m0
  have h3 : φ 0 =ᶠ[𝓝 (vc cs (γ 0).1)] f := ((mkU_eq cs).1 (h2.symm.trans h0)).2
  have h6 : ∀ a, IsCont cs χ γ fun s z => φ s z a := fun a => by
    have := h5 (Pi.single a 1)
    have e : (fun (s : ℝ) (z : B → ℂ) => ∑ i, (Pi.single a 1 : A → ℂ) i * φ s z i) = fun s z => φ s z a := by
      funext s z
      rw [Finset.sum_eq_single a (fun i _ ha => by rw [Pi.single_eq_of_ne ha, zero_mul]) fun h => absurd (Finset.mem_univ a) h, Pi.single_eq_same, one_mul]
    rwa [e] at this
  intro s hs
  obtain ⟨h7, h8⟩ := h4 s hs
  have h9 : φ s =ᶠ[𝓝 (vc cs (γ s).1)] Φ s := by
    filter_upwards [eventually_all.2 fun a => cont_uniq cs hγ (h6 a) (hΦ a) (((h3.trans hΦ0.symm)).mono fun z hz => congrFun hz a) s hs] with z hz using funext hz
  exact ⟨isFr_congr cs h9 h7, h8.trans ((mkU_eq cs).2 ⟨rfl, h9⟩)⟩

/-- the scaling is the continuation along `s ↦ e^{cs} e` -/
theorem sc_tr (hM : IsIrreducible M) (c : ℂ) : IsTr cs χ (fun e γ => ∀ s : ℝ, vc cs (γ s).1 = Complex.exp (c * s) • vc cs e.1) (UT.sc cs (A := A) hM c) := by
  intro e f h γ hγ Φ hΦ hΦ0
  have e1 : γ = fun s : ℝ => mvR cs (c * s) e := funext fun s => Subtype.ext (vc_inj cs (by rw [hγ, vc_mvR]))
  have hγc : Continuous γ := by rw [e1]; exact (mvR_cont cs).comp (by fun_prop : Continuous fun s : ℝ => ((c * s, e) : ℂ × Reg cs))
  have e0 : γ 0 = e := by rw [e1]; show mvR cs (c * ((0 : ℝ) : ℂ)) e = e; rw [Complex.ofReal_zero, mul_zero, mvR_zero]
  subst e0
  obtain ⟨h1, h2⟩ := lift_is_cont cs hM hγc.continuousOn (σ := fun s : ℝ => UT.sc cs hM (c * s) (mkU cs χ (γ 0) f h)) (((sc_cont cs hM).comp (by fun_prop : Continuous fun s : ℝ => ((c * s, mkU cs χ (γ 0) f h) : ℂ × UT cs χ A))).continuousOn)
    (fun s _ => by show UT.pt cs χ (UT.sc cs hM (c * s) _) = _; rw [pt_sc]; exact (congrFun e1 s).symm) (h := h) (by show UT.sc cs hM (c * ((0 : ℝ) : ℂ)) _ = _; rw [Complex.ofReal_zero, mul_zero, sc_zero]) hΦ hΦ0 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨h1, ?_⟩
  rw [← h2]; show _ = UT.sc cs hM (c * ((1 : ℝ) : ℂ)) _; rw [Complex.ofReal_one, mul_one]

/-- a map of the pairs over a flow is the continuation along the flow -/
theorem flow_tr (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {Ψ : ℝ → Reg cs → Reg cs} (h1 : Continuous fun q : ℝ × Reg cs => Ψ q.1 q.2) (h2 : ∀ e, Ψ 0 e = e) {L : ℝ → UT cs χ A → UT cs χ A}
    (h3 : ∀ r m, UT.pt cs χ (L r m) = Ψ r (UT.pt cs χ m)) (h4 : IsFamT cs χ {m | ReP cs R m} L hh) (r : ℝ) {e : Reg cs} {f : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e) (hf : ∀ a, (fun z => f z a) ∈ R e) {Φ : ℝ → (B → ℂ) → A → ℂ} (hΦ : IsContF cs χ (fun s => Ψ (s * r) e) Φ) (hΦ0 : Φ 0 =ᶠ[𝓝 (vc cs e.1)] f) :
    ∃ h', L r (mkU cs χ e f h) = mkU cs χ (Ψ r e) (Φ 1) h' := by
  have hm : ReP cs R (mkU cs χ e f h) := (reP_mk cs hR h).2 hf
  have hγ : Continuous fun s : ℝ => Ψ (s * r) e := h1.comp (by fun_prop : Continuous fun s : ℝ => ((s * r, e) : ℝ × Reg cs))
  have e0 : Ψ (0 * r) e = e := by rw [zero_mul, h2]
  have e1 : Ψ (1 * r) e = Ψ r e := by rw [one_mul]
  have hfr : IsFr cs χ f (Ψ (0 * r) e) := by rw [e0]; exact h
  have key := lift_is_cont cs hM hγ.continuousOn (σ := fun s : ℝ => L (s * r) (mkU cs χ e f h)) (h4.2.1.comp (f := fun s : ℝ => (s * r, mkU cs χ e f h)) (by fun_prop) fun s _ => ⟨trivial, hm⟩)
    (fun s _ => by show UT.pt cs χ (L (s * r) _) = _; rw [h3, pt_mk]) (h := hfr) (by
      have a1 : L (0 * r) (mkU cs χ e f h) = mkU cs χ e f h := by rw [zero_mul]; exact h4.2.2.1 _ hm
      exact a1.trans ((mkU_eq cs).2 ⟨e0.symm, .rfl⟩)) hΦ (by show Φ 0 =ᶠ[𝓝 (vc cs (Ψ (0 * r) e).1)] f; rw [e0]; exact hΦ0) 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨h5, h6⟩ := key
  have h7 : IsFr cs χ (Φ 1) (Ψ r e) := by have := h5; simp only [one_mul] at this; exact this
  refine ⟨h7, ?_⟩
  have a1 : L r (mkU cs χ e f h) = L (1 * r) (mkU cs χ e f h) := by rw [one_mul]
  exact a1.trans ((show L (1 * r) (mkU cs χ e f h) = _ from h6).trans ((mkU_eq cs).2 ⟨e1, .rfl⟩))

/-- continuation of a real function along the flow: the value -/
theorem flow_val (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {Ψ : ℝ → Reg cs → Reg cs} (h1 : Continuous fun q : ℝ × Reg cs => Ψ q.1 q.2) (h2 : ∀ e, Ψ 0 e = e) {L : ℝ → UT cs χ B → UT cs χ B}
    (h3 : ∀ r m, UT.pt cs χ (L r m) = Ψ r (UT.pt cs χ m)) (h4 : IsFamT cs χ {m | ReP cs R m} L hh) (r : ℝ) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) {F : ℝ → (B → ℂ) → ℂ} (hF : IsCont cs χ (fun s => Ψ (s * r) e) F) (hF0 : F 0 =ᶠ[𝓝 (vc cs e.1)] f) :
    F 1 (vc cs (Ψ r e).1) = ((f (vc cs e.1)).re : ℂ) + Complex.I * Real.exp (-r) * ((f (vc cs e.1)).im : ℂ) := by
  classical
  obtain ⟨Q, hQ, hev⟩ := frame_nhds cs hR e
  have hQ' : IsFr cs χ Q e := (isFr_frame cs hM).2 hQ
  have hreal := hev.self_of_nhds.2.1
  obtain ⟨c, hc⟩ := (hev.self_of_nhds.2.2 f).1 hf
  have hγ : Continuous fun s : ℝ => Ψ (s * r) e := h1.comp (by fun_prop : Continuous fun s : ℝ => ((s * r, e) : ℝ × Reg cs))
  have e0 : Ψ (0 * r) e = e := by rw [zero_mul, h2]
  have e1 : Ψ (1 * r) e = Ψ r e := by rw [one_mul]
  have hex : ∀ i, ∃ G, IsCont cs χ (fun s => Ψ (s * r) e) G ∧ G 0 =ᶠ[𝓝 (vc cs e.1)] fun z => Q z i := fun i => by
    have := cont_ex cs hM hγ.continuousOn (f := fun z => Q z i) (by show IsSol cs χ _ (vc cs (Ψ (0 * r) e).1); rw [e0]; exact hQ.1 i)
    obtain ⟨G, h5, h6⟩ := this
    refine ⟨G, h5, ?_⟩
    have h7 : G 0 =ᶠ[𝓝 (vc cs (Ψ (0 * r) e).1)] fun z => Q z i := h6
    rwa [e0] at h7
  choose G hG hG0 using hex
  have hΦ0 : (fun z i => G i 0 z) =ᶠ[𝓝 (vc cs e.1)] Q := by filter_upwards [eventually_all.2 hG0] with z hz using funext hz
  obtain ⟨h5, h6⟩ := flow_tr cs hM hR h1 h2 h3 h4 r hQ' hreal (Φ := fun s z i => G i s z) hG hΦ0
  have h7 : ∀ i, G i 1 (vc cs (Ψ r e).1) = hh r (Q (vc cs e.1)) i := fun i => by
    have h8 := h4.2.2.2 r _ ((reP_mk cs hR hQ').2 hreal)
    rw [h6, val_mk, val_mk] at h8
    exact congrFun h8 i
  have hsum : IsCont cs χ (fun s => Ψ (s * r) e) fun s z => ∑ i, (c i : ℂ) * G i s z := ⟨fun s hs => sol_sum cs χ Finset.univ (fun i => (hG i).1 s hs) fun i => (c i : ℂ), fun s hs => by
    filter_upwards [eventually_all.2 fun i => (hG i).2 s hs] with s' h9
    filter_upwards [eventually_all.2 h9] with z hz
    exact Finset.sum_congr rfl fun i _ => by rw [hz i]⟩
  have h8 := cont_uniq cs hγ.continuousOn hF hsum (by
    show F 0 =ᶠ[𝓝 (vc cs (Ψ (0 * r) e).1)] _
    rw [e0]
    filter_upwards [hF0, hc, eventually_all.2 hG0] with z a1 a2 a3
    rw [a1, a2]; exact Finset.sum_congr rfl fun i _ => by rw [a3 i]) 1 ⟨zero_le_one, le_rfl⟩
  have h9 : F 1 (vc cs (Ψ (1 * r) e).1) = ∑ i, (c i : ℂ) * G i 1 (vc cs (Ψ (1 * r) e).1) := h8.self_of_nhds
  rw [e1] at h9
  rw [h9, hc.self_of_nhds]
  simp only [h7]
  have a1 : (∑ i, (c i : ℂ) * Q (vc cs e.1) i).re = ∑ i, c i * (Q (vc cs e.1) i).re := by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  have a2 : (∑ i, (c i : ℂ) * Q (vc cs e.1) i).im = ∑ i, c i * (Q (vc cs e.1) i).im := by rw [Complex.im_sum]; exact Finset.sum_congr rfl fun i _ => Complex.im_ofReal_mul _ _
  rw [a1, a2, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (c i : ℂ) * (((Q (vc cs e.1) i).re : ℂ) + Complex.I * Real.exp (-r) * ((Q (vc cs e.1) i).im : ℂ)) = _
  push_cast; ring

/-! ### real frames -/
/-- a real frame is a basis of the real space -/
theorem real_basis (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {e : Reg cs} {f : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e) (hf : ∀ a, (fun z => f z a) ∈ R e) {g : (B → ℂ) → ℂ} (hg : g ∈ R e) :
    ∃! c : A → ℝ, g =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a, (c a : ℂ) * f z a := by
  classical
  obtain ⟨J, hJ⟩ := isJ_ex cs hR e
  obtain ⟨c, hc, hu⟩ := h.2 g (mem_sol cs hR hg)
  have hd : ∀ a, HasFDerivAt (fun z => f z a) (fderiv ℂ (fun z => f z a) (vc cs e.1)) (vc cs e.1) := fun a => (h.1 a).1.differentiableAt.hasFDerivAt
  have h1 : ∀ v, fderiv ℂ g (vc cs e.1) v = ∑ a, c a * fderiv ℂ (fun z => f z a) (vc cs e.1) v := fun v => by
    have h2 : HasFDerivAt (fun z => ∑ a, c a * f z a) (∑ a, c a • fderiv ℂ (fun z => f z a) (vc cs e.1)) (vc cs e.1) := HasFDerivAt.fun_sum fun a _ => (hd a).const_mul _
    rw [(h2.congr_of_eventuallyEq hc).fderiv]
    simp [ContinuousLinearMap.sum_apply]
  obtain ⟨T, hT⟩ := isFr_inv cs hM h
  have h3 : ∀ v a, T v a = fderiv ℂ (fun z => f z a) (vc cs e.1) v := fun v a => by rw [← fd_coord (fun i => (h.1 i).1.differentiableAt) v a, ← hT]; rfl
  have h4 : ∀ a, starRingEnd ℂ (c a) = c a := fun a => by
    have h5 := hJ g hg (T.symm (Pi.single a 1))
    have h6 : ∀ a', fderiv ℂ (fun z => f z a') (vc cs e.1) (T.symm (Pi.single a 1)) = (Pi.single a 1 : A → ℂ) a' := fun a' => by rw [← h3, ContinuousLinearEquiv.apply_symm_apply]
    have l1 : fderiv ℂ g (vc cs e.1) (J (T.symm (Pi.single a 1))) = c a := by
      rw [h1, Finset.sum_eq_single a (fun i _ ha => by rw [hJ _ (hf i), h6, Pi.single_eq_of_ne ha, map_zero, mul_zero]) fun h => absurd (Finset.mem_univ a) h, hJ _ (hf a), h6, Pi.single_eq_same, map_one, mul_one]
    have l2 : fderiv ℂ g (vc cs e.1) (T.symm (Pi.single a 1)) = c a := by
      rw [h1, Finset.sum_eq_single a (fun i _ ha => by rw [h6, Pi.single_eq_of_ne ha, mul_zero]) fun h => absurd (Finset.mem_univ a) h, h6, Pi.single_eq_same, mul_one]
    rw [l1, l2] at h5
    exact h5.symm
  have h7 : ∀ a, (((c a).re : ℝ) : ℂ) = c a := fun a => Complex.conj_eq_iff_re.1 (h4 a)
  refine ⟨fun a => (c a).re, by simp only [h7]; exact hc, fun c' hc' => funext fun a => ?_⟩
  have h8 := congrFun (hu (fun a => (c' a : ℂ)) hc') a
  have h9 : (c' a : ℂ) = c a := h8
  rw [← h9, Complex.ofReal_re]

/-- two real frames at one point differ by a real invertible matrix -/
theorem real_GL [DecidableEq A] (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {e : Reg cs} {f f' : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e) (hf : ∀ a, (fun z => f z a) ∈ R e) (h' : IsFr cs χ f' e) (hf' : ∀ a, (fun z => f' z a) ∈ R e) :
    ∃ P : GL A ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), ∀ a, f' z a = ∑ a', ((P.1 a a' : ℝ) : ℂ) * f z a' := by
  choose P hP _ using fun a => real_basis cs hM hR h hf (hf' a)
  choose Q hQ _ using fun a => real_basis cs hM hR h' hf' (hf a)
  have key : ∀ {f f' : (B → ℂ) → A → ℂ} (h : IsFr cs χ f e) {P Q : A → A → ℝ}, (∀ a, (fun z => f' z a) =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a', (P a a' : ℂ) * f z a') → (∀ a, (fun z => f z a) =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ a', (Q a a' : ℂ) * f' z a') →
      (Matrix.of Q) * (Matrix.of P) = 1 := fun {f f'} h {P Q} hP hQ => by
    ext a b
    obtain ⟨c, -, hu⟩ := h.2 _ (h.1 a)
    have h1 := hu (fun b => (((Matrix.of Q * Matrix.of P) a b : ℝ) : ℂ)) (by
      filter_upwards [hQ a, eventually_all.2 hP] with z h2 h3
      have h2' : f z a = ∑ a', (Q a a' : ℂ) * f' z a' := h2
      show f z a = ∑ b, (((Matrix.of Q * Matrix.of P) a b : ℝ) : ℂ) * f z b
      rw [h2', Finset.sum_congr rfl fun a' _ => by rw [show f' z a' = _ from h3 a', Finset.mul_sum], Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a' _ => by simp only [Matrix.of_apply]; push_cast; ring)
    have h4 := hu (Pi.single a 1) (.of_forall fun z => by
      show f z a = ∑ b, (Pi.single a 1 : A → ℂ) b * f z b
      rw [Finset.sum_eq_single a (fun i _ ha => by rw [Pi.single_eq_of_ne ha, zero_mul]) fun h => absurd (Finset.mem_univ a) h, Pi.single_eq_same, one_mul])
    have h5 := congrFun (h1.trans h4.symm) b
    have h6 : (((Matrix.of Q * Matrix.of P) a b : ℝ) : ℂ) = (Pi.single a 1 : A → ℂ) b := h5
    rw [Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [Pi.single_eq_same] at h6; rw [if_pos rfl]; exact_mod_cast h6
    · rw [Pi.single_eq_of_ne (Ne.symm hab)] at h6; rw [if_neg hab]; exact_mod_cast h6
  refine ⟨⟨Matrix.of P, Matrix.of Q, key h' hQ hP, key h hP hQ⟩, ?_⟩
  filter_upwards [eventually_all.2 hP] with z hz using hz

/-- on a connected set one real frame is enough -/
theorem real_conn (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : CLMAXI.IsRealForm cs χ R) {X : Type*} [TopologicalSpace X] {N : Set X} (hN : IsPreconnected N) {F : X → UA cs χ A} (hF : ContinuousOn F N) {w₀ : X} (hw₀ : w₀ ∈ N) (h0 : ReU cs R (F w₀)) {w : X} (hw : w ∈ N) : ReU cs R (F w) := by
  have h1 := (hN.image F hF).subset_isClopen (reU_clopen cs hR hM) ⟨F w₀, ⟨w₀, hw₀, rfl⟩, h0⟩
  exact h1 ⟨w, hw, rfl⟩

/-- a choice of real spaces is a real form -/
theorem rc_form (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {c : B → ℝ} (hc : ∀ j, 0 < c j) {p : B → (B → ℂ) → ℂ} (hp : IsPB cs χ ω c p) {R : Reg cs → Set ((B → ℂ) → ℂ)} (h : IsRC cs χ p R) :
    CLMAXI.IsRealForm cs χ R := by
  obtain ⟨R', h1, h3⟩ := rc_ex cs hM h2 hω hc hp
  rw [rc_uniq cs hM h h3]; exact h1

end U
end FLISO1P
end PartG1

section PartG2
open Topology Filter
open scoped RealInnerProductSpace

/-! ### chamber systems: the space `V`, the walls -/
namespace FLISO1P
open FLISO1
section CS
open OBEDGE.Abs CLORTH
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]
variable {a o : J → E} {b : ι → E} {h : ℝ}

/-- the members of the family are combinations of the basis with coefficients `≥ 0`, and they are positive on the open chamber -/
theorem cs_pos (F : IsCS a o b h) (i : ι) : (b i = ∑ j, ⟪b i, o j⟫ • a j) ∧ ∀ x ∈ Pc a, b i ≠ 0 → 0 < ⟪b i, x⟫ := by
  have h1 : b i = ∑ j, ⟪b i, o j⟫ • a j := by
    have h2 : ∀ k, ⟪b i - ∑ j, ⟪b i, o j⟫ • a j, o k⟫ = 0 := fun k => by
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single k (fun j _ hj => by rw [real_inner_smul_left, F.dual, if_neg hj, mul_zero]) fun h => absurd (Finset.mem_univ k) h, real_inner_smul_left, F.dual, if_pos rfl, mul_one, sub_self]
    have h3 : ∀ x : E, ⟪b i - ∑ j, ⟪b i, o j⟫ • a j, x⟫ = 0 := fun x => by
      rw [← F.fr.exp x, inner_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [real_inner_smul_right, h2, mul_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 (h3 _))
  refine ⟨h1, fun x hx hb => ?_⟩
  have h4 : ⟪b i, x⟫ = ∑ j, ⟪b i, o j⟫ * ⟪a j, x⟫ := by
    have h6 : ⟪∑ j, ⟪b i, o j⟫ • a j, x⟫ = ∑ j, ⟪b i, o j⟫ * ⟪a j, x⟫ := by rw [sum_inner]; exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
    rwa [← h1] at h6
  rw [h4]
  have h5 : ∃ j, ⟪b i, o j⟫ ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hb (by rw [h1]; exact Finset.sum_eq_zero fun j _ => by rw [hcon j, zero_smul])
  obtain ⟨j, hj⟩ := h5
  exact Finset.sum_pos' (fun j _ => mul_nonneg (F.nonneg i j) (hx j).le) ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (F.nonneg i j) (Ne.symm hj)) (hx j)⟩

/-- the chambers of a wall -/
theorem wall_ch (F : IsCS a o b h) (j : J) (y : Wall a j) :
    (y ∈ Pc (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k)) ↔ ∀ k, k ≠ j → 0 < ⟪a k, (y : E)⟫) ∧
      (y ∈ closure (Pc (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k))) ↔ (y : E) ∈ closure (Pc a)) := by
  haveI := F.fin
  haveI := FiniteDimensional.complete ℝ E
  have h1 : ∀ k, ⟪(Wall a j).orthogonalProjectionOnto (a k), y⟫ = ⟪a k, (y : E)⟫ := fun k => Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y (a k)
  have h2 : ⟪a j, (y : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  refine ⟨⟨fun hy k hk => by rw [← h1]; exact hy ⟨k, hk⟩, fun hy k => by rw [h1]; exact hy k.1 k.2⟩, ?_⟩
  rw [show closure (Pc a) = Cl a from F.fr.closure_Ch, show closure (Pc (fun k : {k // k ≠ j} => (Wall a j).orthogonalProjectionOnto (a k))) = Cl _ from (F.wall j).fr.closure_Ch]
  refine ⟨fun hy k => ?_, fun hy k => by rw [h1]; exact hy k.1⟩
  by_cases hk : k = j
  · subst hk; exact h2.ge
  · rw [← h1]; exact hy ⟨k, hk⟩
end CS

section V
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- **`V` is a chamber system** -/
theorem v_cs (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = gf x y) :
    IsCS (fun j => √2 • φ (simpleRoot j)) (fun j => (√2)⁻¹ • φ (ω j)) (fun u : PL cs => √2 • φ u.1.1) (χ.order : ℝ) := by
  have F := OBEDGE.frame cs hφ hM χ hω
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  refine of_fr (F := ⟨fun j k h => ?_, fun j => ?_, fun x => ?_, fun u j => ?_, fun j => ?_, fun v => ?_⟩)
  · rw [real_inner_smul_left, real_inner_smul_right, F.dual j k h, mul_zero, mul_zero]
  · rw [real_inner_smul_left, real_inner_smul_right, F.one j, mul_one, mul_inv_cancel₀ h0]
  · conv_rhs => rw [← F.exp x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, smul_smul]; congr 1; field_simp
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]; exact F.nonneg u j
  · obtain ⟨u, hu⟩ := F.simple j
    exact ⟨u, congrArg (fun y => √2 • y) hu⟩
  · have h1 := congrArg (fun y => (2 : ℝ) • y) (F.tight v)
    simp only [smul_smul, Finset.smul_sum] at h1
    rw [mul_div_cancel₀ _ (two_ne_zero)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [real_inner_smul_left, smul_smul]; congr 1; linear_combination ⟪φ u.1.1, v⟫ * h2

theorem v_ch {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = gf x y) (x : B →₀ ℝ) : φ x ∈ Pc (fun j => √2 • φ (simpleRoot j)) ↔ ∀ j, 0 < gf (simpleRoot j) x :=
  forall_congr' fun j => by rw [real_inner_smul_left, hφ]; exact mul_pos_iff_of_pos_left (by positivity)
end V
end FLISO1P

namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ
open CLFLOW (Rg Rg_iff Rg_vc frame_nhds)

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A A' : Type} [Fintype A] [Fintype A']

/-! ### relabelling, moved flat maps -/
theorem isFr_re (σ : A ≃ A') {f : (B → ℂ) → A → ℂ} {e : Reg cs} (h : IsFr cs χ f e) : IsFr cs χ (fun z a => f z (σ.symm a)) e := by
  refine ⟨fun a => h.1 _, fun g hg => ?_⟩
  have h1 : ∀ (c : A' → ℂ) z, ∑ a, c a * f z (σ.symm a) = ∑ a, c (σ a) * f z a := fun c z => by
    rw [← σ.sum_comp]; exact Finset.sum_congr rfl fun a _ => by rw [σ.symm_apply_apply]
  obtain ⟨c, hc, hu⟩ := h.2 g hg
  refine ⟨fun a => c (σ.symm a), ?_, fun c' hc' => ?_⟩
  · refine hc.trans (.of_forall fun z => ?_)
    show _ = ∑ a, c (σ.symm a) * f z (σ.symm a)
    rw [h1 (fun a => c (σ.symm a))]; exact Finset.sum_congr rfl fun a _ => by rw [σ.symm_apply_apply]
  · have := hu (fun a => c' (σ a)) (hc'.trans (.of_forall fun z => h1 c' z))
    funext a
    rw [← this]; simp

noncomputable def UT.re (σ : A ≃ A') : UT cs χ A → UT cs χ A' := Quotient.lift (fun q : FrPre cs χ A => mkU cs χ q.1.1 (fun z a => q.1.2 z (σ.symm a)) (isFr_re cs σ q.2)) fun q q' h => by
  obtain ⟨⟨e, f⟩, hf⟩ := q
  obtain ⟨⟨e', f'⟩, hf'⟩ := q'
  have h1 : mkU cs χ e f hf = mkU cs χ e' f' hf' := Quotient.sound h
  obtain ⟨h2, h3⟩ := (mkU_eq cs).1 h1
  exact (mkU_eq cs).2 ⟨h2, h3.mono fun z hz => by simp only [hz]⟩

theorem re_mk (σ : A ≃ A') (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : UT.re cs σ (mkU cs χ e f h) = mkU cs χ e (fun z a => f z (σ.symm a)) (isFr_re cs σ h) := rfl
theorem pt_re (σ : A ≃ A') (m : UT cs χ A) : UT.pt cs χ (UT.re cs σ m) = UT.pt cs χ m := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem re_smul (σ : A ≃ A') (g : W) (m : UT cs χ A) : UT.re cs σ (g • m) = g • UT.re cs σ m := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl

theorem re_cont (hM : IsIrreducible M) (σ : A ≃ A') : Continuous (UT.re cs (χ := χ) σ) := by
  refine cont_iff cs (by simp only [pt_re]; exact pt_cont cs) fun m => ?_
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine ⟨fun z a => f z (σ.symm a), ?_⟩
  filter_upwards [val_near cs hM h] with m ⟨_, h', hm⟩
  exact ⟨by rw [pt_re]; exact isFr_re cs σ h', (congrArg (UT.re cs σ) hm).trans ((mkU_eq cs).2 ⟨(pt_re cs σ m).symm, .rfl⟩)⟩

noncomputable def UA.re (σ : A ≃ A') : UA cs χ A → UA cs χ A' := Quotient.map (UT.re cs σ) fun m m' ⟨g, hg⟩ => ⟨g, by
  have h1 : g • m' = m := hg
  show g • UT.re cs σ m' = UT.re cs σ m
  rw [← re_smul, h1]⟩

/-- a flat map with relabelled coordinates -/
theorem flat_re (hM : IsIrreducible M) (σ : A ≃ A') {N : Set (A → ℂ)} {F : (A → ℂ) → UA cs χ A} (hF : IsFlatM cs χ N F) :
    ∃ F' : (A' → ℂ) → UA cs χ A', IsFlatM cs χ {w | (fun a => w (σ a)) ∈ N} F' ∧ ∀ w ∈ N, ∀ e f h, F w = cl cs χ (mkU cs χ e f h) → ∃ h', F' (fun a => w (σ.symm a)) = cl cs χ (mkU cs χ e (fun z a => f z (σ.symm a)) h') := by
  have hc : Continuous (UA.re cs (χ := χ) σ) := continuous_quot_lift _ ((cl_cont cs).comp (re_cont cs hM σ))
  refine ⟨fun w => UA.re cs σ (F fun a => w (σ a)), ⟨hc.comp_continuousOn (hF.1.comp (by fun_prop) fun w hw => hw), fun w hw => ?_⟩, fun w hw e f h he => ⟨isFr_re cs σ h, ?_⟩⟩
  · obtain ⟨m, hm⟩ := cl_surj cs (F fun a => w (σ a))
    obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
    have h1 := hF.2 _ hw
    show UA.val cs χ (UA.re cs σ (F fun a => w (σ a))) = w
    rw [← hm] at h1 ⊢
    have h2 : f (vc cs e.1) = fun a => w (σ a) := h1
    show (fun a => f (vc cs e.1) (σ.symm a)) = w
    rw [h2]; funext a; simp
  · have h1 : (fun a => (fun a => w (σ.symm a)) (σ a)) = w := funext fun a => by simp
    show UA.re cs σ (F fun a => (fun a => w (σ.symm a)) (σ a)) = _
    rw [h1, he]; rfl

/-- a flat map, moved by a map with a known change of the values -/
theorem flat_move {P : UA cs χ A → UA cs χ A} (hP : Continuous P) (p : (A → ℂ) ≃ₜ (A → ℂ)) (hv : ∀ u, UA.val cs χ (P u) = p (UA.val cs χ u)) {N : Set (A → ℂ)} {F : (A → ℂ) → UA cs χ A} (hF : IsFlatM cs χ N F) :
    IsFlatM cs χ (p '' N) fun w => P (F (p.symm w)) := by
  refine ⟨hP.comp_continuousOn (hF.1.comp p.symm.continuous.continuousOn ?_), ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; rwa [p.symm_apply_apply]
  · rintro _ ⟨w, hw, rfl⟩
    rw [hv, p.symm_apply_apply, hF.2 w hw]

/-! ### the start map -/

theorem pb_real (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {c : B → ℝ} (hc : ∀ j, 0 < c j) {p : B → (B → ℂ) → ℂ} (hp : IsPB cs χ ω c p) (j : B) {x : B →₀ ℝ} (hx : ∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) x) :
    ∃ r : ℝ, 0 < r ∧ p j (cv x) = (r : ℂ) := by
  obtain ⟨p₀, q, E⟩ := EB.ex cs hM χ hω
  have h0 : IsPB cs χ ω (fun _ => 1) p₀ := ⟨E.bv, fun i j => by rw [E.edge cs hω]; simp⟩
  have hx0 : (x : B → ℝ) ∈ oCh M := fun j => by rw [prR_coe]; exact hx j
  have ht : cv x ∈ tube M := re2c_tube.2 hx0
  have h1 := pb_scale cs hM hω hp h0 (fun _ => one_ne_zero) j (cv x) (subset_closure ht)
  have hx1 : (x : B → ℝ) ∈ cCh M := fun j => (hx0 j).le
  have h2 : p₀ j (cv x) = ((q j x : ℝ) : ℂ) := E.re j _ hx1
  refine ⟨c j / 1 * q j x, mul_pos (by simpa using hc j) (E.pos j _ hx1 (hx0 j).ne'), ?_⟩
  rw [h1, h2, ← Complex.ofReal_mul]

/-- the turned point: the values `p^O` have a positive real part -/
theorem base_pt (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {c : B → ℝ} (hc : ∀ j, 0 < c j) {p : B → (B → ℂ) → ℂ} (hp : IsPB cs χ ω c p) {x : B →₀ ℝ} (hx : ∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) x)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < Real.pi / ((χ.order : ℝ) + 2)) {e : Reg cs} (he : vc cs e.1 = Complex.exp (-(ε : ℂ) * Complex.I) • cv x) : vc cs e.1 ∈ tube M ∧ pO cs χ p (vc cs e.1) ∈ Hs B := by
  have hx0 : (x : B → ℝ) ∈ oCh M := fun j => by rw [prR_coe]; exact hx j
  have ht : cv x ∈ tube M := re2c_tube.2 hx0
  have hL : (2 : ℝ) ≤ (χ.order : ℝ) + 2 := by have : (0 : ℝ) ≤ χ.order := Nat.cast_nonneg _; linarith
  have hε : ε < Real.pi / 2 := h1.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le two_pos hL)
  have hzR : cv x ∈ Rg cs := fun b hb => by rw [pr_cv]; exact Complex.ofReal_ne_zero.2 (gf_pos cs hb hx).ne'
  obtain ⟨e₀, he₀⟩ := (Rg_iff cs).1 hzR
  set t : ℂ := -(ε : ℂ) * Complex.I with ht'
  have hpt : ∀ s : ℝ, vc cs (mvR cs (t * s) e₀).1 = Complex.exp (((-(ε * s) : ℝ) : ℂ) * Complex.I) • cv x := fun s => by rw [vc_mvR, he₀, ht']; congr 2; push_cast; ring
  have htube : ∀ s ∈ Set.Icc (0 : ℝ) 1, vc cs (mvR cs (t * s) e₀).1 ∈ tube M := fun s hs j => by
    rw [hpt, map_smul, pr_cv, smul_eq_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    refine mul_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (hx j)
    · have := mul_nonneg h0.le hs.1; linarith [Real.pi_pos]
    · have := mul_le_mul_of_nonneg_left hs.2 h0.le; linarith
  have e1 : mvR cs (t * ((1 : ℝ) : ℂ)) e₀ = e := Subtype.ext (vc_inj cs (by rw [vc_mvR, he₀, he, Complex.ofReal_one, mul_one]))
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hte : vc cs e.1 ∈ tube M := by rw [← e1]; exact htube 1 m1
  refine ⟨hte, fun j => ?_⟩
  obtain ⟨r, hr, hrp⟩ := pb_real cs hM hω hc hp j hx
  have hγ : Continuous fun s : ℝ => mvR cs (t * s) e₀ := (mvR_cont cs).comp (by fun_prop : Continuous fun s : ℝ => ((t * s, e₀) : ℂ × Reg cs))
  have h2 : IsCont cs χ (fun s : ℝ => mvR cs (t * s) e₀) fun _ => p j := ⟨fun s hs => (hp.1 j).1 _ (htube s hs), fun s _ => .of_forall fun _ => .rfl⟩
  have h3 := cont_scale cs t e₀ (f := p j) ((hp.1 j).1 _ (by rw [he₀]; exact ht))
  have h4 := (cont_uniq cs hγ.continuousOn h2 h3 (.of_forall fun z => by simp) 1 m1).self_of_nhds
  have h5 : p j (vc cs e.1) = Complex.exp (kp cs χ * t) * r := by
    have h6 : p j (vc cs (mvR cs (t * ((1 : ℝ) : ℂ)) e₀).1) = Complex.exp (kp cs χ * (t * ((1 : ℝ) : ℂ))) * p j (Complex.exp (-(t * ((1 : ℝ) : ℂ))) • vc cs (mvR cs (t * ((1 : ℝ) : ℂ)) e₀).1) := h4
    rw [e1, he, smul_smul, Complex.ofReal_one, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul, hrp] at h6
    rw [he]; exact h6
  set θ : ℝ := ((χ.order : ℝ) + 2) / 2 * ε with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < Real.pi / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [hθ]; linarith
  have h7 : kp cs χ * t = ((-θ : ℝ) : ℂ) * Complex.I := by rw [hθ, ht', kp]; push_cast; ring
  show 0 < ((if χ.colour j = true then 1 else Complex.I) * p j (vc cs e.1)).re
  rw [h5, h7]
  split_ifs
  · rw [one_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩) hr
  · rw [Complex.I_mul_re, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_mul, neg_neg]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])) hr

theorem hs_conv (A : Type) : Convex ℝ (Hs A) := fun x hx y hy s t hs ht hst a => by
  show 0 < (s • x a + t • y a).re
  rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have h1 := hx a; have h2 := hy a
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using h2
  · have := mul_pos h h1; have := mul_nonneg ht h2.le; linarith

/-- **base: at most one map, and it is real** -/
theorem base_uniq (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {c : B → ℝ} (hc : ∀ j, 0 < c j) {p : B → (B → ℂ) → ℂ} (hp : IsPB cs χ ω c p) {G : (B → ℂ) → UA cs χ B} (hG : IsBase cs χ p G) :
    (∀ G', IsBase cs χ p G' → Set.EqOn G' G (Hs B)) ∧ ∀ R, CLMAXI.IsRealForm cs χ R → IsRC cs χ p R → ∀ w ∈ Hs B, ReU cs R (G w) := by
  classical
  haveI := ua_t2 cs hM (χ := χ) (A := B)
  set x := CLFLOWR.Yo ω (fun _ : B => (1 : ℝ)) with hxd
  have hx : ∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) x := fun j => by rw [hxd, CLFLOWR.gf_Yo_simple hω]; exact one_pos
  have hL : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  set ε : ℝ := Real.pi / ((χ.order : ℝ) + 2) / 2 with hε
  have hε0 : 0 < ε := by have := Real.pi_pos; positivity
  have hε1 : ε < Real.pi / ((χ.order : ℝ) + 2) := half_lt_self (by have := Real.pi_pos; positivity)
  have hzR : cv x ∈ Rg cs := fun b hb => by rw [pr_cv]; exact Complex.ofReal_ne_zero.2 (gf_pos cs hb hx).ne'
  obtain ⟨e, he⟩ := (Rg_iff cs).1 (CLFLOWR.Rg_smul cs (Complex.exp_ne_zero (-(ε : ℂ) * Complex.I)) hzR)
  obtain ⟨h1, h2⟩ := base_pt cs hM hω hc hp hx hε0 hε1 he
  obtain ⟨h3, h4⟩ := hG.2 x ε e hx hε0 hε1 he
  have hpre := (hs_conv B).isPreconnected
  refine ⟨fun G' hG' => ?_, fun R hR hRC w hw => ?_⟩
  · obtain ⟨h5, h6⟩ := hG'.2 x ε e hx hε0 hε1 he
    exact lift_uniq (uval_loc cs hM) hpre hG'.1.1 hG.1.1 (fun w hw => by rw [hG'.1.2 w hw, hG.1.2 w hw]) h2 (h6.trans h4.symm)
  · have h5 : ReU cs R (G (pO cs χ p (vc cs e.1))) := by
      rw [h4]
      refine (reU_cl cs hR _).2 ((reP_mk cs hR h3).2 fun a => (hRC.tube e h1 _).2 ⟨Pi.single a 1, .of_forall fun z => ?_⟩)
      show pO cs χ p z a = ∑ i, (((Pi.single a 1 : B → ℝ) i : ℝ) : ℂ) * ((if χ.colour i = true then 1 else Complex.I) * p i z)
      rw [Finset.sum_eq_single a (fun i _ ha => by rw [Pi.single_eq_of_ne ha]; simp) fun h => absurd (Finset.mem_univ a) h, Pi.single_eq_same]
      simp [pO]
    exact real_conn cs hM hR hpre hG.1.1 h2 h5 hw

end U
end FLISO1P
end PartG2

section PartT
open Topology Filter
namespace FLISO1P
open FLISO1
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ
open CLFLOW (Rg Rg_iff Rg_vc frame_nhds)

section TCS
open OBEDGE.Abs CLORTH
open scoped RealInnerProductSpace
theorem clCS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (J ι : Type) [Fintype J] [DecidableEq J] [Fintype ι] (a o : J → E) (b : ι → E) (h : ℝ) (F : IsCS a o b h) : ClCS E J ι a o b h := by
  refine ⟨cs_pos F, fun j => ⟨F.wall j, fun k hk => ?_, wall_ch F j⟩, fun hh p H => cs_facet1 F hh H, fun hh p H j => cs_facet2 F hh H j, fun hh p H => cs_sign F hh H, fun hh p H hp h0 => cs_orth F hh H hp h0⟩
  have h1 := pj_self (a j) ⟨o k, mem_Kf.2 (F.fr.dual j k (Ne.symm hk))⟩
  rw [pj_eq] at h1
  exact congrArg Subtype.val h1
end TCS

section T
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

theorem clV (hM : IsIrreducible M) : ClV cs := fun χ ω hω => ⟨fun h2 => by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card B)
  obtain ⟨q⟩ := hM.2.preconnected i j
  cases q with
  | nil => exact absurd rfl hij
  | cons hadj _ => exact F59.OppAux.three_le_order χ hadj, ex_model cs, fun φ hφ => ⟨v_cs cs hM χ hω hφ, v_ch hφ⟩⟩

theorem reg_conj (e : Reg cs) : ∃ e' : Reg cs, vc cs e'.1 = fun i => starRingEnd ℂ (vc cs e.1 i) := by
  refine (Rg_iff cs).1 fun b hb => ?_
  have h1 : pr M b (fun i => starRingEnd ℂ (vc cs e.1 i)) = starRingEnd ℂ (pr M b (vc cs e.1)) := CLBOUND.pr_conj _ _
  rw [h1]
  exact (map_ne_zero _).2 (Rg_vc cs e b hb)

theorem clSol4 (hM : IsIrreducible M) : ClSol4 cs := fun χ => by
  refine ⟨fun γ hγ f hf => ?_, fun g e f hf => sol_act cs χ g (by rw [wC_vc]; exact hf), fun e => ?_, fun z e f hf => ?_⟩
  · obtain ⟨F, h1, h2⟩ := cont_ex cs hM hγ hf
    exact ⟨F, h1, h2, fun F' h3 h4 => cont_uniq cs hγ h3 h1 (h4.trans h2.symm)⟩
  · obtain ⟨e', he'⟩ := reg_conj cs e
    exact ⟨e', he', fun f hf => sol_conj cs hM he' hf⟩
  · have hγ : Continuous fun s : ℝ => mvR cs (z * s) e := (mvR_cont cs).comp (by fun_prop : Continuous fun s : ℝ => ((z * s, e) : ℂ × Reg cs))
    have e0 : mvR cs (z * ((0 : ℝ) : ℂ)) e = e := by rw [Complex.ofReal_zero, mul_zero, mvR_zero]
    refine ⟨fun s : ℝ => mvR cs (z * s) e, hγ, fun s => vc_mvR cs _ e, fun F hF hF0 => ?_⟩
    have h1 := (cont_uniq cs hγ.continuousOn hF (cont_scale cs z e hf) (by
      show F 0 =ᶠ[𝓝 (vc cs (mvR cs (z * ((0 : ℝ) : ℂ)) e).1)] _
      rw [e0]; exact hF0.trans (.of_forall fun y => by simp)) 1 ⟨zero_le_one, le_rfl⟩).self_of_nhds
    refine h1.trans ?_
    show Complex.exp (kp cs χ * (z * ((1 : ℝ) : ℂ))) * f (Complex.exp (-(z * ((1 : ℝ) : ℂ))) • vc cs (mvR cs (z * ((1 : ℝ) : ℂ)) e).1) = _
    rw [vc_mvR, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    congr 2; rw [kp, Complex.ofReal_one]; ring

theorem pb_ex (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (c : B → ℝ) : ∃ p, IsPB cs χ ω c p := by
  obtain ⟨p₀, q, E⟩ := EB.ex cs hM χ hω
  refine ⟨fun j z => (c j : ℂ) * p₀ j z + 0 * p₀ j z, fun j => CLBOUND.BV.lin cs χ (E.bv j) (E.bv j) (c j) 0, fun i j => ?_⟩
  show (c j : ℂ) * p₀ j (cv (ω i)) + 0 * p₀ j (cv (ω i)) = _
  rw [E.edge cs hω]; split_ifs <;> simp

theorem clEdge (hM : IsIrreducible M) : ClEdge cs := fun ω hω c hc => ⟨fun χ => pb_ex cs hM χ hω c, fun χ χ' p p' h h' => pb_col cs hM hω h h'⟩

theorem clUniq (hM : IsIrreducible M) (χ : Bicolouring cs) (A : Type) [Fintype A] : ClUniq cs χ A := by
  haveI := ua_t2 cs hM (χ := χ) (A := A)
  haveI := ut_t2 cs hM (χ := χ) (A := A)
  have k1 : ∀ (N : Type) [TopologicalSpace N] [ConnectedSpace N] (F F' : N → UA cs χ A), Continuous F → Continuous F' → (∀ n, UA.val cs χ (F n) = UA.val cs χ (F' n)) → (∃ n, F n = F' n) → F = F' := fun N _ _ F F' h h' hv ⟨n, hn⟩ =>
    funext fun m => lift_uniq (uval_loc cs hM) isPreconnected_univ h.continuousOn h'.continuousOn (fun n _ => hv n) (Set.mem_univ n) hn (Set.mem_univ m)
  have k2 : ∀ (N : Type) [TopologicalSpace N] [ConnectedSpace N] (F F' : N → UT cs χ A), Continuous F → Continuous F' → (∀ n, UT.val cs χ (F n) = UT.val cs χ (F' n)) → (∃ n, F n = F' n) → F = F' := fun N _ _ F F' h h' hv ⟨n, hn⟩ =>
    funext fun m => lift_uniq (val_loc cs hM) isPreconnected_univ h.continuousOn h'.continuousOn (fun n _ => hv n) (Set.mem_univ n) hn (Set.mem_univ m)
  refine ⟨⟨ut_t2 cs hM, ua_t2 cs hM, cl_cov cs hM, pl_cov cs hM, val_loc cs hM, uval_loc cs hM⟩, pt_cov cs hM, fun N F hN hF w₀ hw e₀ f h h0 => place_inv cs hM hN hF hw h h0, fun N _ _ => ⟨k1 N, fun F h hv n n' => ?_, k2 N, fun F h hv n n' => ?_⟩, ?_⟩
  · exact congrFun (k1 N F (fun _ => F n') h continuous_const (fun m => hv m n') ⟨n', rfl⟩) n
  · exact congrFun (k2 N F (fun _ => F n') h continuous_const (fun m => hv m n') ⟨n', rfl⟩) n
  · exact fun U' J P p r₀ _ hJ _ hP hv hr₀ h0 N F _ hF hFU w hwN hw => uniq3 cs hM hJ hP hv hr₀ h0 hF hFU hw hwN

/-! the operations -/
theorem isTr_congr {A : Type} [Fintype A] {P P' : Reg cs → (ℝ → Reg cs) → Prop} {T : UT cs χ A → UT cs χ A} (h : ∀ e γ, P' e γ → P e γ) (hT : IsTr cs χ P T) : IsTr cs χ P' T := fun e f hf γ hγ => hT e f hf γ (h e γ hγ)

theorem homeo_of {X : Type} [TopologicalSpace X] {f g : X → X} (hf : Continuous f) (hg : Continuous g) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) : IsHomeomorph f := (⟨⟨f, g, h1, h2⟩, hf, hg⟩ : X ≃ₜ X).isHomeomorph

set_option maxHeartbeats 1000000 in
theorem clOps (hM : IsIrreducible M) (χ : Bicolouring cs) (A : Type) [Fintype A] : ClOps cs χ A := by
  have hk := kp_ne cs (χ := χ)
  have hkL : kp cs χ = ((χ.order : ℂ) + 2) / 2 := rfl
  have hL0 : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : χ.order + 2 ≠ 0)
  let tr : ℝ → ℂ := fun ς => Complex.I * ς / kp cs χ
  let td : ℝ → ℂ := fun s => (Real.log s : ℂ) / kp cs χ
  have htr : Continuous tr := by fun_prop
  have htd : ContinuousOn td (Set.Ioi 0) := (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun s hs => (ne_of_gt hs : s ≠ 0))).div_const _
  have er : ∀ ς : ℝ, Complex.exp (kp cs χ * tr ς) = Complex.exp (Complex.I * ς) := fun ς => by simp only [tr]; rw [mul_div_cancel₀ _ hk]
  have ed : ∀ s : ℝ, 0 < s → Complex.exp (kp cs χ * td s) = (s : ℂ) := fun s hs => by simp only [td]; rw [mul_div_cancel₀ _ hk, ← Complex.ofReal_exp, Real.exp_log hs]
  have tr0 : tr 0 = 0 := by simp [tr]
  have td1 : td 1 = 0 := by simp [td]
  have tra : ∀ ς ς', tr (ς + ς') = tr ς + tr ς' := fun ς ς' => by simp only [tr]; push_cast; ring
  have tda : ∀ s s' : ℝ, 0 < s → 0 < s' → td (s * s') = td s + td s' := fun s s' h h' => by simp only [td]; rw [Real.log_mul h.ne' h'.ne']; push_cast; ring
  have ux0 : ∀ u : UA cs χ A, UA.sc cs hM 0 u = u := fun u => by obtain ⟨m, rfl⟩ := cl_surj cs u; rw [usc_cl, sc_zero]
  have uxa : ∀ s t (u : UA cs χ A), UA.sc cs hM (s + t) u = UA.sc cs hM s (UA.sc cs hM t u) := fun s t u => by obtain ⟨m, rfl⟩ := cl_surj cs u; rw [usc_cl, usc_cl, usc_cl, sc_add]
  have um1 : ∀ u : UA cs χ A, UA.mat cs hM 1 u = u := fun u => by obtain ⟨m, rfl⟩ := cl_surj cs u; rw [umat_cl, mat_one]
  have umm : ∀ L L' (u : UA cs χ A), UA.mat cs hM (L * L') u = UA.mat cs hM L (UA.mat cs hM L' u) := fun L L' u => by obtain ⟨m, rfl⟩ := cl_surj cs u; rw [umat_cl, umat_cl, umat_cl, mat_mul]
  have ums : ∀ L t (u : UA cs χ A), UA.mat cs hM L (UA.sc cs hM t u) = UA.sc cs hM t (UA.mat cs hM L u) := fun L t u => by obtain ⟨m, rfl⟩ := cl_surj cs u; rw [usc_cl, umat_cl, umat_cl, usc_cl, mat_sc]
  have umv : ∀ L (u : UA cs χ A), UA.val cs χ (UA.mat cs hM L u) = L (UA.val cs χ u) := fun L u => by obtain ⟨m, rfl⟩ := cl_surj cs u; exact val_mat cs hM L m
  have c1 : ∀ t, Continuous (UT.sc cs (χ := χ) (A := A) hM t) := fun t => (sc_cont cs hM).comp (Continuous.prodMk_right t)
  have c2 : ∀ t, Continuous (UA.sc cs (χ := χ) (A := A) hM t) := fun t => (usc_cont cs hM).comp (Continuous.prodMk_right t)
  have h1 : ∀ t, IsHomeomorph (UT.sc cs (χ := χ) (A := A) hM t) := fun t => homeo_of (c1 t) (c1 (-t)) (fun m => by rw [← sc_add, neg_add_cancel, sc_zero]) fun m => by rw [← sc_add, add_neg_cancel, sc_zero]
  have h2 : ∀ t, IsHomeomorph (UA.sc cs (χ := χ) (A := A) hM t) := fun t => homeo_of (c2 t) (c2 (-t)) (fun m => by rw [← uxa, neg_add_cancel, ux0]) fun m => by rw [← uxa, add_neg_cancel, ux0]
  have h3 : ∀ L, IsHomeomorph (UT.mat cs (χ := χ) (A := A) hM L) := fun L => homeo_of (mat_cont cs hM L) (mat_cont cs hM L⁻¹) (fun m => by rw [← mat_mul, inv_mul_cancel, mat_one]) fun m => by rw [← mat_mul, mul_inv_cancel, mat_one]
  have h4 : ∀ L, IsHomeomorph (UA.mat cs (χ := χ) (A := A) hM L) := fun L => homeo_of (umat_cont cs hM L) (umat_cont cs hM L⁻¹) (fun m => by rw [← umm, inv_mul_cancel, um1]) fun m => by rw [← umm, mul_inv_cancel, um1]
  have cS : ∀ s t (m : UT cs χ A), UT.sc cs hM s (UT.sc cs hM t m) = UT.sc cs hM t (UT.sc cs hM s m) := fun s t m => by rw [← sc_add, ← sc_add, add_comm]
  have cS' : ∀ s t (m : UA cs χ A), UA.sc cs hM s (UA.sc cs hM t m) = UA.sc cs hM t (UA.sc cs hM s m) := fun s t m => by rw [← uxa, ← uxa, add_comm]
  have mv : ∀ {t : ℂ} {c : ℂ} (hc : c ≠ 0), Complex.exp (kp cs χ * t) = c → ∀ (N : Set (A → ℂ)) F, IsFlatM cs χ N F → IsFlatM cs χ ((fun v : A → ℂ => c • v) '' N) fun w => UA.sc cs hM t (F (c⁻¹ • w)) := fun {t c} hc ht N F hF =>
    flat_move cs (c2 t) (Homeomorph.smulOfNeZero c hc) (fun u => by rw [uval_sc, ht]; rfl) hF
  have d1 : ContinuousOn (fun q : ℝ × UT cs χ A => ((td q.1, q.2) : ℂ × UT cs χ A)) (Set.Ioi 0 ×ˢ Set.univ) := (htd.comp (f := fun q : ℝ × UT cs χ A => q.1) continuousOn_fst fun q (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) => hq.1).prodMk continuousOn_snd
  have d2 : ContinuousOn (fun q : ℝ × UA cs χ A => ((td q.1, q.2) : ℂ × UA cs χ A)) (Set.Ioi 0 ×ˢ Set.univ) := (htd.comp (f := fun q : ℝ × UA cs χ A => q.1) continuousOn_fst fun q (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) => hq.1).prodMk continuousOn_snd
  have d3 : ContinuousOn (fun q : ℝ × UT cs χ A => UT.sc cs hM (td q.1) q.2) (Set.Ioi 0 ×ˢ Set.univ) := (sc_cont cs hM).comp_continuousOn d1
  have d4 : ContinuousOn (fun q : ℝ × UA cs χ A => UA.sc cs hM (td q.1) q.2) (Set.Ioi 0 ×ˢ Set.univ) := (usc_cont cs hM).comp_continuousOn d2
  have d5 : Continuous fun q : ℝ × UT cs χ A => UT.sc cs hM (tr q.1) q.2 := (sc_cont cs hM).comp ((htr.comp continuous_fst).prodMk continuous_snd)
  have d6 : Continuous fun q : ℝ × UA cs χ A => UA.sc cs hM (tr q.1) q.2 := (usc_cont cs hM).comp ((htr.comp continuous_fst).prodMk continuous_snd)
  have etr : ∀ ς : ℝ, tr ς = Complex.I * ς / kp cs χ := fun _ => rfl
  have etd : ∀ s : ℝ, td s = (Real.log s : ℂ) / kp cs χ := fun _ => rfl
  clear_value tr td
  refine ⟨UT.mat cs hM, fun ς => UT.sc cs hM (tr ς), fun s => UT.sc cs hM (td s), UA.mat cs hM, fun ς => UA.sc cs hM (tr ς), fun s => UA.sc cs hM (td s),
    fun L e f h => ⟨isFr_lin cs hM L h, mat_mk cs hM L e f h⟩, fun ς => isTr_congr cs (fun e γ hγ s => ?_) (sc_tr cs hM (tr ς)), fun s hs => isTr_congr cs (fun e γ hγ r => ?_) (sc_tr cs hM (td s)),
    ⟨fun L g m => mat_smul cs hM L g m, fun ς g m => sc_smul cs hM _ g m, fun s g m => sc_smul cs hM _ g m⟩, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨val_mat cs hM, fun ς m => by rw [val_sc, er], fun s hs m => by rw [val_sc, ed s hs]⟩, ⟨umv, fun ς m => by rw [uval_sc, er], fun s hs m => by rw [uval_sc, ed s hs]⟩,
    ⟨d5, d3, d6, d4⟩,
    ⟨fun m => by beta_reduce; rw [tr0, sc_zero], fun m => by beta_reduce; rw [td1, sc_zero], mat_one cs hM, fun ς ς' m => by beta_reduce; rw [tra, sc_add], fun s s' h h' m => by beta_reduce; rw [tda s s' h h', sc_add], fun L L' m => (mat_mul cs hM L L' m).symm⟩,
    ⟨fun m => by beta_reduce; rw [tr0, ux0], fun m => by beta_reduce; rw [td1, ux0], um1, fun ς ς' m => by beta_reduce; rw [tra, uxa], fun s s' h h' m => by beta_reduce; rw [tda s s' h h', uxa], fun L L' m => (umm L L' m).symm⟩,
    ⟨h3, fun ς => h1 _, fun s _ => h1 _, h4, fun ς => h2 _, fun s _ => h2 _⟩,
    ⟨fun L L' h m => by rw [← mat_mul, h, mat_mul], fun L ς m => mat_sc cs hM L _ m, fun L s m => mat_sc cs hM L _ m, fun ς s m => cS _ _ m⟩,
    ⟨fun L L' h m => by rw [← umm, h, umm], fun L ς m => ums L _ m, fun L s m => ums L _ m, fun ς s m => cS' _ _ m⟩,
    fun N F hF => ⟨fun L => flat_move cs (umat_cont cs hM L) L.toHomeomorph (umv L) hF, fun ς => ?_, fun s hs => mv (Complex.ofReal_ne_zero.2 hs.ne') (ed s hs) N F hF⟩, fun A' _ σ N F hF => flat_re cs hM σ hF⟩
  · rw [hγ]; congr 2; rw [etr, hkL]; field_simp
  · rw [hγ, Real.rpow_def_of_pos hs, Complex.ofReal_exp]; congr 2; rw [etd, hkL]; push_cast; field_simp
  · have := mv (Complex.exp_ne_zero (Complex.I * ς)) (er ς) N F hF
    simpa only [Complex.exp_neg] using this

theorem clReal (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ClReal cs := fun ω hω c hc χ p hp => by
  obtain ⟨R₀, -, h0⟩ := rc_ex cs hM h2 hω hc hp
  refine ⟨⟨R₀, h0, fun R h => rc_uniq cs hM h h0⟩, fun χ' hχ R R' h h' => rc_other cs hM hχ h h', fun R h A _ _ => ?_⟩
  have hR := rc_form cs hM h2 hω hc hp h
  exact ⟨fun e f h => reP_mk cs hR h, reP_smul cs hR, reU_cl cs hR, reP_clopen cs hR hM, reU_clopen cs hR hM, fun N F hN hF w₀ hw₀ h0 w hw => real_conn cs hM hR hN hF.1 hw₀ h0 hw,
    fun e f h hf g hg => real_basis cs hM hR h hf hg, fun e f f' h hf h' hf' => real_GL cs hM hR h hf h' hf'⟩

theorem nm_zero {x : B → ℂ} (hx : x ∈ Rg cs) {v : B → ℂ} (h : nm cs x v = 0) : v = 0 := by
  have h1 := (nm_le cs hx le_rfl).1 h.le
  have h2 : ∀ i, pr M (simpleRoot i) v = 0 := fun i => by simpa using h1 _ (simple_PR cs i)
  obtain ⟨y, y', rfl⟩ := ptt_surj v
  have h3 : ∀ y : B →₀ ℝ, (∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0) → y = 0 := fun y hy => by
    by_contra h0
    have h4 := F16.Glue.geometricForm_pos cs y h0
    rw [gf_sum y y, Finset.sum_eq_zero fun i _ => by rw [hy i, mul_zero]] at h4
    exact lt_irrefl _ h4
  have h4 : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0 ∧ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y' = 0 := fun i => by
    have h5 := h2 i
    rw [pr_ptt] at h5
    have h6 := congrArg Complex.re h5
    have h7 := congrArg Complex.im h5
    simp at h6 h7
    exact ⟨h6, h7⟩
  rw [h3 y fun i => (h4 i).1, h3 y' fun i => (h4 i).2]
  funext i; simp [ptt, cv]

theorem clBd (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ClBd cs := by
  obtain ⟨C, hC, hbd⟩ := bd_all cs hM h2
  refine ⟨fun x => ⟨fun v => ⟨nm_zero cs (Rg_vc cs x), fun h => by subst h; unfold nm; simp only [map_zero, zero_div]; exact norm_zero⟩, fun v w => ?_, fun c v => ?_⟩, ⟨_, by positivity, fun x ξ v => ups_bd cs (Rg_vc cs x)⟩, fun x hx b hb => root_len cs hx (fun s _ => Rg_vc cs _) hb,
    fun ω hω c hc χ p hp R hRC x => ?_, ⟨2 * (3 * (CLSOL.RR cs).card + 1), by positivity, fun ω hω c hc χ p hp R hRC x hx J₀ J₁ h0 h1 N hN hJ => j_len cs hM (rc_form cs hM h2 hω hc hp hRC) hx h0 h1 hN hJ⟩,
    ⟨C, hC, fun ω hω c hc χ p hp R hRC x hx => ?_⟩, ⟨C, hC, fun ω hω c hc χ p hp R hRC x J hJ v => hbd χ R (rc_form cs hM h2 hω hc hp hRC) x J hJ v⟩⟩
  · unfold nm; refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; funext b; simp only [map_add, add_div, Pi.add_apply]
  · unfold nm; rw [← norm_smul]; congr 1; funext b; rw [map_smul, smul_eq_mul, mul_div_assoc]; rfl
  · have hR := rc_form cs hM h2 hω hc hp hRC
    exact ⟨isJ_all cs hR x, fun J hJ => isJ_anti cs hR hJ⟩
  · obtain ⟨e, he⟩ := (Rg_iff cs).1 (show cv x ∈ Rg cs from fun b hb => by rw [pr_cv]; exact Complex.ofReal_ne_zero.2 (gf_pos cs hb hx).ne')
    exact ⟨e, he, fun J hJ v => by rw [← he]; exact hbd χ R (rc_form cs hM h2 hω hc hp hRC) e J hJ v⟩

theorem clFlow (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ClFlow cs := fun ω hω c hc χ p hp R hRC => by
  have hR := rc_form cs hM h2 hω hc hp hRC
  obtain ⟨Ψ, h1, h0, h3, h4, hA⟩ := flowAll cs hM h2 hR
  refine ⟨Ψ, h1, h0, h3, fun e f hf r F hF hF0 => ?_, fun A _ => ⟨reU_clopen cs hR hM, ?_⟩⟩
  · obtain ⟨L, P, a1, a2, a3, a4⟩ := hA B
    exact flow_val cs hM hR h1 h0 a1 a3 r hf hF hF0
  · obtain ⟨L, P, a1, a2, a3, a4⟩ := hA A
    exact ⟨L, P, fun r e f h hf Φ hΦ hΦ0 => flow_tr cs hM hR h1 h0 a1 a3 r h hf hΦ hΦ0, a2, a3, a4, fun P' h' r u hu => fam_uniq cs hM h' a4 r u hu⟩

theorem clSpread (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ClSpread cs := fun ω hω c hc χ p hp R hRC A _ P D hP hD N F hN hF hFS => by
  have hR := rc_form cs hM h2 hω hc hp hRC
  exact ⟨spread_one cs hM hR hP hN hF hFS, spread_two cs hM hR hP hD hN hF hFS⟩

theorem clJoin (hM : IsIrreducible M) : ClJoin cs := fun χ A _ X _ K hK hKc Q F F' hF hF' hv hv' he => by
  refine join_uniq cs hM hKc.isPreconnected ?_ hK.isClosed.frontier_subset hF hF' hv hv' he
  rw [Set.nonempty_iff_ne_empty]
  intro h0
  rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h0) with h | h
  · exact hKc.nonempty.ne_empty h
  · exact noncompact_univ ℂ (h ▸ hK)

theorem clBase (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ClBase cs := fun ω hω c hc χ p hp G hG =>
  ⟨(base_uniq cs hM hω hc hp hG).1, fun R hRC w hw => (base_uniq cs hM hω hc hp hG).2 R (rc_form cs hM h2 hω hc hp hRC) hRC w hw⟩
end T

end FLISO1P

namespace  FLISO1
open F1 F16 FLISO1P

theorem unitProof_FLISO1 : UNIT_FLISO1 :=
  ⟨clCS, fun B W _ _ M _ _ cs hM => ⟨clV cs hM, clSol4 cs hM, clEdge cs hM, fun χ A _ => ⟨clUniq cs hM χ A, clOps cs hM χ A⟩, clJoin cs hM, fun h2 => ⟨clReal cs hM h2, clBd cs hM h2, clFlow cs hM h2, clSpread cs hM h2, clBase cs hM h2⟩⟩⟩
end  FLISO1
end PartT
