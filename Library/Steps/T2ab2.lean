/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D3
public import Library.Steps.R7
public import Library.Steps.C2
public import Library.StepsL3s.Basept
public import Library.Steps.S4
public import Library.Steps.H6
public import Library.Steps.D11
public import Library.Steps.T3c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace T2P

open F26 BASEPT

/-- the set `X` of the statement: the connected component of `NewIn C` containing `y₀` (`C = C(D)`). -/
def Xc {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) (y₀ : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {y | y ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) ∧
    (y : B → ℝ) ∈ connectedComponentIn
      ((fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D)) (y₀ : B → ℝ)}

def Ctx {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ) : Prop :=
  IsIrreducible M ∧ 1 < Fintype.card B ∧ R0.IsBlockVec χ e q ∧ R0B.IsElliptic cs q u ∧
  D3.IsLChamber cs q u Db ∧ D3.IsLChamber cs q u D ∧
  (∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R) ∧
  (∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) ∧
  g ∈ R0B.Stab cs q ∧
  (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D ⊆ R2.Dq χ e q ∧
  y₀ ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) ∧
  (∃ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S ∧ R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧
      R0B.IsRealised χ e u g' S ∧ (Xc χ e q u D y₀ ∩ R6.Cell χ e g' S).Nonempty)

/-- `Y` is a piece of `N(q)` with `g⁻¹ X = Y ∩ g⁻¹ C`. -/
def YOK {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) (g : W) (y₀ : B →₀ ℝ)
    (Y : Set (B →₀ ℝ)) : Prop :=
  C2.IsPiece χ e (R0.NQ cs q) Y ∧
    (CoxeterSystem.geometricRepresentation cs g⁻¹) '' Xc χ e q u D y₀ =
      Y ∩ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D

/-- the set of the coordinate forms. -/
def WsSet {B : Type} {E : Submodule ℝ (B →₀ ℝ)} (rv : Finset (B →₀ ℝ)) : Set (E →ₗ[ℝ] ℝ) :=
  {w | ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w}

/-- the set of the forms `ℒ`. -/
def LsSet {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (g : W) (Y : Set (B →₀ ℝ)) (E : Submodule ℝ (B →₀ ℝ)) :
    Set (E →ₗ[ℝ] ℝ) :=
  {l | (∃ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ y : E,
        l y = E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ))) ∨
      (∃ γ ∈ C2.NMinus χ e (R0.NQ cs q) Y, ∀ y : E,
        l y = -E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ)))}

/-- the set of the cells `𝒦`. -/
def KSet {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (E : Submodule ℝ (B →₀ ℝ)) :
    Set (Finset E) :=
  {c | ∃ (S : Finset (B →₀ ℝ)) (g' : W), T3R.T2AB2.IsCellIn χ e q u C S g' c}

/-- the four characterisations of the statement. -/
def Chars {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (Y : Set (B →₀ ℝ))
    (Ws Ds Ls : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ))
    (K : Finset (Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)))) : Prop :=
  (∀ w, w ∈ Ws ↔ ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w) ∧
  (∀ w, w ∈ Ds ↔ w ∈ Ws ∧ ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w ∧ T3R.T2AB2.IsDescentAt cs q u Db D v) ∧
  (∀ l, l ∈ Ls ↔ l ∈ LsSet χ e q g Y (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))) ∧
  (∀ c, c ∈ K ↔ ∃ (S : Finset (B →₀ ℝ)) (g' : W), T3R.T2AB2.IsCellIn χ e q u (T3R.T2AB2.ConeD χ e q u D) S g' c)

/-- there is a piece `Y` of `N(q)` with `g⁻¹ X = Y ∩ g⁻¹ C`. -/
def PY : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∃ Y, YOK χ e q u D g y₀ Y

/-- the sets of `𝒲`, `ℒ` and `𝒦` are finite. -/
def PFIN : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y →
    (WsSet (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) rv).Finite ∧
    (LsSet χ e q g Y (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))).Finite ∧
    (KSet χ e q u (T3R.T2AB2.ConeD χ e q u D) (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))).Finite

/-- `𝒦` is a complex of simplicial cones. -/
def PCX : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K → IsConeComplex K

/-- the coordinate forms are linearly independent. -/
def PLI : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    LinearIndependent ℝ (fun w : Ws => (w : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ))

/-- `X` is the set `Xset 𝒲 ℒ` of Section 12 (read in `V`). -/
def PXS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    (fun y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (y : B →₀ ℝ)) '' Xset Ws Ls = Xc χ e q u D y₀

/-- the cells whose relative interior meets `X` lie in `X`, and they cover `X`. -/
def PCOV : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    (∀ S ∈ K, (RelInt S ∩ Xset Ws Ls).Nonempty → RelInt S ⊆ Xset Ws Ls) ∧
      ∀ y ∈ Xset Ws Ls, ∃ S ∈ K, y ∈ RelInt S

/-- the cells of `X` are the cells of the new faces in `C` whose relative interior meets `X`. -/
def PCELLX : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    ∀ c, CellX K Ws Ls c ↔ ∃ (S : Finset (B →₀ ℝ)) (g' : W),
      T3R.T2AB2.IsCellIn χ e q u (T3R.T2AB2.ConeD χ e q u D) S g' c ∧ R7.IsNew χ e q S ∧
        (R6.CellInt χ e g' S ∩ Xc χ e q u D y₀).Nonempty

/-- every `y ∈ X` lies in the relative interior of the cell of `[S(ŷ), g]`, `S(ŷ)` free and realised at `g`. -/
def PLAST : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∀ y ∈ Xc χ e q u D y₀, ∀ (v : B →₀ ℝ) (S : Finset (B →₀ ℝ)), R6.IsHat χ e q y v → G4.IsCarrier χ e v S →
      R0.IsFree χ e S ∧ R0B.IsRealised χ e u g S ∧ y ∈ R6.CellInt χ e g S

/-- a point of `X` on every wall that `X` meets. -/
def PP0 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    ∃ p0 ∈ Xset Ws Ls, ∀ w ∈ Ws, Meets (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) Ws Ls w → w p0 = 0

/-- `Xset` is convex. -/
theorem convex_xset {E : Type*} [AddCommGroup E] [Module ℝ E] (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) :
    Convex ℝ (Xset Ws Ls) := by
  intro x hx y hy a b ha hb hab
  have hx' : (∀ w ∈ Ws, 0 ≤ w x) ∧ ∀ l ∈ Ls, 0 < l x := hx
  have hy' : (∀ w ∈ Ws, 0 ≤ w y) ∧ ∀ l ∈ Ls, 0 < l y := hy
  show (∀ w ∈ Ws, 0 ≤ w (a • x + b • y)) ∧ ∀ l ∈ Ls, 0 < l (a • x + b • y)
  refine ⟨fun w hw => ?_, fun l hl => ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hx'.1 w hw
    have h2 := hy'.1 w hw
    positivity
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hx'.2 l hl
    have h2 := hy'.2 l hl
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
    · have hb1 : b = 1 := by rw [← ha'] at hab; linarith
      rw [← ha', hb1]
      linarith

theorem unit_of_pieces (hY : PY) (hF : PFIN) (hCX : PCX) (hLI : PLI) (hXS : PXS) (hCOV : PCOV)
    (hCE : PCELLX) (hL : PLAST) (hP0 : PP0) : T3R.T2AB2.UNIT_T2AB2 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu Db hDb D hD rv hrv1 hrv2 g hg hgC y₀ hy₀ C X ginv hmeet
  have hctx : Ctx χ e q u Db D rv g y₀ := ⟨hirr, hcard, hq, hu, hDb, hD, hrv1, hrv2, hg, hgC, hy₀, hmeet⟩
  obtain ⟨Y, hYp, hYX⟩ := hY B W M cs χ e q u Db D rv g y₀ hctx
  have hYOK : YOK χ e q u D g y₀ Y := ⟨hYp, hYX⟩
  refine ⟨Y, hYp, hYX, ?_⟩
  obtain ⟨fW, fL, fK⟩ := hF B W M cs χ e q u Db D rv g y₀ hctx Y hYOK
  classical
  let Ws := fW.toFinset
  let Ds := Ws.filter (fun w => ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w ∧ T3R.T2AB2.IsDescentAt cs q u Db D v)
  let Ls := fL.toFinset
  let K := fK.toFinset
  have hch : Chars χ e q u Db D rv g Y Ws Ds Ls K :=
    ⟨fun w => fW.mem_toFinset, fun w => Finset.mem_filter, fun l => fL.mem_toFinset,
      fun c => fK.mem_toFinset⟩
  have hCOV' := hCOV B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  have hSet : Setting K Ws Ds Ls :=
    ⟨hCX B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch, Finset.filter_subset _ _,
      hCOV'.1, hCOV'.2⟩
  have hli := hLI B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  have hxs := hXS B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  obtain ⟨p0, hp0, hw0⟩ := hP0 B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  have hconv : Convex ℝ (Xc χ e q u D y₀) := by
    have hc : Convex ℝ (Xset (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) Ws Ls) :=
      convex_xset (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) Ws Ls
    rw [← hxs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, hc hx hy ha hb hab, by simp⟩
  refine ⟨Ws, Ds, Ls, K, hch.1, hch.2.1, hch.2.2.1, hch.2.2.2,
    ⟨hSet, hli, hxs, hconv, hCE B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch,
      hL B W M cs χ e q u Db D rv g y₀ hctx⟩, ?_⟩
  exact BASEPT.unitProof_BASEPT.1 _ K Ws Ds Ls hSet hli p0 hp0 hw0

end T2P

namespace T2PF

open F26 BASEPT T2P

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D : Set (B →₀ ℝ)} {rv : Finset (B →₀ ℝ)}

/-- every vector of `rv` lies in `C = C(D)`. -/
theorem rv_mem_cone (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R) (v : B →₀ ℝ) (hv : v ∈ rv) :
    v ∈ T3R.T2AB2.ConeD χ e q u D := by
  obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
  simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
  refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
  intro x hx
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
  subst hx
  exact Set.mem_sUnion.2 ⟨R, hR, hvR⟩

/-- `C ⊆ span rv`: every point of a chart ray is a multiple of the vector of `rv` on it. -/
theorem cone_sub_span (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R)
    (hrv2 : ∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) :
    T3R.T2AB2.ConeD χ e q u D ⊆ Submodule.span ℝ (rv : Set (B →₀ ℝ)) := by
  intro y hy
  simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hy
  obtain ⟨s, k, hs, -, rfl⟩ := hy
  refine Submodule.sum_mem _ (fun v' hv' => Submodule.smul_mem _ _ ?_)
  obtain ⟨R, hR, hv'R⟩ := Set.mem_sUnion.1 (hs hv')
  obtain ⟨v, ⟨hvrv, hvR⟩, -⟩ := hrv2 R hR
  have hv0 : v ≠ 0 := (hrv1 v hvrv).1
  have hR' : R ⊆ D ∧ R6.IsChartCone χ e q u R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR
  have h1 : Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR'.2.2
  have hle : Submodule.span ℝ ({v} : Set (B →₀ ℝ)) ≤ Submodule.span ℝ R :=
    Submodule.span_mono (Set.singleton_subset_iff.2 hvR)
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (B →₀ ℝ))) = 1 := finrank_span_singleton hv0
  have heq : Submodule.span ℝ ({v} : Set (B →₀ ℝ)) = Submodule.span ℝ R :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [h1, h2])
  have hv'v : v' ∈ Submodule.span ℝ ({v} : Set (B →₀ ℝ)) := heq ▸ Submodule.subset_span hv'R
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hvrv)) hv'v

/-- the coordinate form of `v` for `rv` on `E₀ = span C` is unique. -/
theorem coord_unique (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R)
    (hrv2 : ∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) (v : B →₀ ℝ)
    (w1 w2 : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ)
    (h1 : T3R.T2AB2.IsCoordOf rv v w1) (h2 : T3R.T2AB2.IsCoordOf rv v w2) : w1 = w2 := by
  have hsub : (rv : Set (B →₀ ℝ)) ⊆
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype := by
    intro v' hv'
    have hv'E : v' ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
      Submodule.subset_span (rv_mem_cone hrv1 v' (Finset.mem_coe.1 hv'))
    refine Submodule.mem_map.2 ⟨⟨v', hv'E⟩, ?_, rfl⟩
    rw [LinearMap.mem_eqLocus, h1 ⟨v', hv'E⟩ v' (Finset.mem_coe.1 hv') rfl,
      h2 ⟨v', hv'E⟩ v' (Finset.mem_coe.1 hv') rfl]
  have hspan : Submodule.span ℝ (rv : Set (B →₀ ℝ)) ≤
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype :=
    Submodule.span_le.2 hsub
  ext x
  have hx : (x : B →₀ ℝ) ∈ Submodule.span ℝ (rv : Set (B →₀ ℝ)) :=
    (Submodule.span_le.2 (cone_sub_span hrv1 hrv2)) x.2
  obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.1 (hspan hx)
  have hx'x : x' = x := Subtype.ext hxx
  rw [← hx'x]
  exact LinearMap.mem_eqLocus.1 hx'

theorem pfin : PFIN := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY
  obtain ⟨-, -, -, -, -, -, hrv1, hrv2, -⟩ := hctx
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hsub : WsSet (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) rv ⊆
        ⋃ v ∈ (rv : Set (B →₀ ℝ)), {w | T3R.T2AB2.IsCoordOf rv v w} := by
      rintro w ⟨v, hv, hw⟩
      exact Set.mem_biUnion (Finset.mem_coe.2 hv) hw
    refine Set.Finite.subset (Set.Finite.biUnion rv.finite_toSet fun v _ => ?_) hsub
    exact Set.Subsingleton.finite (fun w1 h1 w2 h2 => coord_unique hrv1 hrv2 v w1 w2 h1 h2)
  · have hN : (R0.NQ cs q).Finite := (F26.Glue.positiveRoots_finite cs).subset (fun β hβ => hβ.1)
    have hsub : LsSet χ e q g Y (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) ⊆
        ⋃ γ ∈ R0.NQ cs q,
          ({l : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ | ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
              l y = E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ))} ∪
            {l : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ | ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
              l y = -E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ))}) := by
      rintro l (⟨γ, hγ, hl⟩ | ⟨γ, hγ, hl⟩)
      · have hγN : γ ∈ R0.NQ cs q := hγ.1
        exact Set.mem_biUnion hγN (Or.inl hl)
      · have hγN : γ ∈ R0.NQ cs q := hγ.1
        exact Set.mem_biUnion hγN (Or.inr hl)
    refine Set.Finite.subset (hN.biUnion fun γ _ => ?_) hsub
    refine Set.Finite.union ?_ ?_
    · exact Set.Subsingleton.finite (fun l1 h1 l2 h2 => LinearMap.ext fun y => by rw [h1 y, h2 y])
    · exact Set.Subsingleton.finite (fun l1 h1 l2 h2 => LinearMap.ext fun y => by rw [h1 y, h2 y])
  · have hsub : KSet χ e q u (T3R.T2AB2.ConeD χ e q u D) (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) ⊆
        ⋃ S ∈ ((F16.gammaC (Glue.toF16 χ) : Finset (Finset (B →₀ ℝ))) : Set (Finset (B →₀ ℝ))),
          ⋃ g' : W, {c | T3R.T2AB2.IsCellIn χ e q u (T3R.T2AB2.ConeD χ e q u D) S g' c} := by
      rintro c ⟨S, g', hc⟩
      have hfree : R0.IsFree χ e S := hc.1
      exact Set.mem_biUnion (Finset.mem_coe.2 hfree.1) (Set.mem_iUnion.2 ⟨g', hc⟩)
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun S _ =>
      Set.finite_iUnion fun g' => ?_) hsub
    refine Set.Subsingleton.finite fun c1 h1 c2 h2 => ?_
    obtain ⟨-, -, -, -, e1⟩ := h1
    obtain ⟨-, -, -, -, e2⟩ := h2
    exact Finset.image_injective Subtype.coe_injective (by convert e1.trans e2.symm)

theorem pli : PLI := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  obtain ⟨-, -, -, -, -, -, hrv1, hrv2, -⟩ := hctx
  classical
  rw [linearIndependent_iff']
  intro s c hs i0 hi0
  obtain ⟨v0, hv0, hc0⟩ := (hch.1 i0).1 i0.2
  have hx0 : v0 ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := Submodule.subset_span (rv_mem_cone hrv1 v0 hv0)
  have happ := congrArg (fun f => f ⟨v0, hx0⟩) hs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at happ
  rw [Finset.sum_eq_single i0] at happ
  · rw [hc0 ⟨v0, hx0⟩ v0 hv0 rfl, if_pos rfl, mul_one] at happ
    exact happ
  · intro i _ hne
    obtain ⟨v, hv, hci⟩ := (hch.1 i).1 i.2
    rw [hci ⟨v0, hx0⟩ v0 hv0 rfl]
    by_cases h : v0 = v
    · exfalso
      apply hne
      subst h
      exact Subtype.ext (coord_unique hrv1 hrv2 _ _ _ hci hc0)
    · rw [if_neg h, mul_zero]
  · intro h
    exact absurd hi0 h

end T2PF

namespace T2PC

open F26 BASEPT T2P

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the coefficients of the vectors `M_o` of a free face are unique (they are independent). -/
theorem mo_indep (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S)
    (k : Finset (B →₀ ℝ) → ℝ) (hk : ∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o = 0) :
    ∀ o ∈ R3.atoms χ e S, k o = 0 := by
  classical
  obtain ⟨-, hclo, hinv, -⟩ := HXR6.free_basic χ e hfree
  rw [HXR3Aux.sum_Mo χ e hclo hinv k] at hk
  have hli := HXV3Aux.lam_indep (Glue.toF16 χ) e S hfree.1
  rw [Fintype.linearIndependent_iff] at hli
  have h0 := hli (fun b => k ({(b : B →₀ ℝ), E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) /
      (({(b : B →₀ ℝ), E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)).card : ℝ))
    ((Finset.sum_coe_sort S (fun b => (k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) /
      (({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)).card : ℝ)) • E1.lamP (Glue.toF16 χ) e b)).trans hk)
  intro o ho
  obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
  have h1 := h0 ⟨b, hb⟩
  have hcard : (0 : ℝ) < (({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨b, Finset.mem_insert_self _ _⟩
  simp only at h1
  rcases div_eq_zero_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 hcard.ne'

theorem rep_inv_apply (g : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- the same for the vectors `g' M_o`. -/
theorem gmo_indep (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S) (g' : W)
    (k : Finset (B →₀ ℝ) → ℝ)
    (hk : ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) = 0) :
    ∀ o ∈ R3.atoms χ e S, k o = 0 := by
  apply mo_indep χ e hfree k
  have h1 : CoxeterSystem.geometricRepresentation cs g' (∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact hk
  have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g'⁻¹) h1
  rwa [rep_inv_apply, map_zero] at h2

/-- `o ↦ g' M_o` is injective on the atoms of a free face. -/
theorem gmo_inj (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S) (g' : W) :
    ∀ o ∈ R3.atoms χ e S, ∀ o' ∈ R3.atoms χ e S,
      CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) =
        CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o') → o = o' := by
  classical
  intro o ho o' ho' h
  by_contra hne
  have h0 := gmo_indep χ e hfree g' (fun x => (if x = o then 1 else 0) - (if x = o' then 1 else 0)) (by
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq, ho, ho', if_true, h, sub_self]) o ho
  simp [hne] at h0

open Classical in
/-- sums over a cell `c` (in `E₀`) are sums over the atoms. -/
theorem sum_conv {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (c : Finset E)
    (A : Finset (Finset (B →₀ ℝ))) (G : Finset (B →₀ ℝ) → (B →₀ ℝ))
    (hG : ∀ o ∈ A, ∀ o' ∈ A, G o = G o' → o = o')
    (himg : c.image (fun x : E => (x : B →₀ ℝ)) = A.image G) (k : E → ℝ) :
    ((∑ e ∈ c, k e • e : E) : B →₀ ℝ) =
      ∑ o ∈ A, (if h : G o ∈ E then k ⟨G o, h⟩ else 0) • G o := by
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  have h1 : ∑ e ∈ c, k e • (e : B →₀ ℝ) =
      ∑ x ∈ c.image (fun x : E => (x : B →₀ ℝ)), (if h : x ∈ E then k ⟨x, h⟩ else 0) • x := by
    rw [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [dif_pos e.2]
  rw [h1, himg, Finset.sum_image hG]

/-- each atom gives a vector of the cell. -/
theorem atom_vec {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (c : Finset E)
    (A : Finset (Finset (B →₀ ℝ))) (G : Finset (B →₀ ℝ) → (B →₀ ℝ))
    (himg : c.image (fun x : E => (x : B →₀ ℝ)) = A.image G) (o : Finset (B →₀ ℝ)) (ho : o ∈ A) :
    ∃ x ∈ c, (x : B →₀ ℝ) = G o := by
  have : G o ∈ c.image (fun x : E => (x : B →₀ ℝ)) := by
    rw [himg]
    exact Finset.mem_image_of_mem G ho
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 this
  exact ⟨x, hx, hxe⟩

/-- each vector of the cell comes from an atom. -/
theorem vec_atom {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (c : Finset E)
    (A : Finset (Finset (B →₀ ℝ))) (G : Finset (B →₀ ℝ) → (B →₀ ℝ))
    (himg : c.image (fun x : E => (x : B →₀ ℝ)) = A.image G) (x : E) (hx : x ∈ c) :
    ∃ o ∈ A, G o = (x : B →₀ ℝ) := by
  have : (x : B →₀ ℝ) ∈ A.image G := by
    rw [← himg]
    exact Finset.mem_image_of_mem _ hx
  exact Finset.mem_image.1 this

theorem pcx : PCX := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  obtain ⟨hirr, hcard, hq, hu, -⟩ := hctx
  classical
  have hK := hch.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · -- subsets of cells are cells
    intro c hc c' hc'
    obtain ⟨S, g', hfree, hg', hreal, hcellC, himg0⟩ := (hK c).1 hc
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    obtain ⟨hA, hclo, hinv, hpos⟩ := HXR6.free_basic χ e hfree
    let G : Finset (B →₀ ℝ) → (B →₀ ℝ) := fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)
    let F := E3A.Flab (Glue.toF16 χ) e
    let S' := S.filter (fun b => G {b, F b} ∈ c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)))
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    have hpair : ∀ b ∈ S, ({F b, F (F b)} : Finset (B →₀ ℝ)) = {b, F b} := by
      intro b hb
      have hinvF : ∀ b ∈ S, F (F b) = b := hinv
      rw [hinvF b hb, Finset.pair_comm]
    have hclo' : ∀ b ∈ S', F b ∈ S' := by
      intro b hb
      have hb' := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨hclo b hb'.1, ?_⟩
      rw [hpair b hb'.1]
      exact hb'.2
    have hatoms : R3.atoms χ e S' ⊆ R3.atoms χ e S := Finset.image_subset_image hS'S
    have hfree' : R0.IsFree χ e S' := by
      obtain ⟨hS1, hS2⟩ := HXR3Aux.gamma_sub (Glue.toF16 χ) hfree.1
      refine ⟨HXR3Aux.gamma_mk (Glue.toF16 χ) (hS'S.trans hS1)
        (fun a ha b hb hab => hS2 a (hS'S ha) b (hS'S hb) hab), ?_, ?_⟩
      · ext x
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact hclo' b hb
        · intro hx
          refine ⟨F x, hclo' x hx, ?_⟩
          exact hinv x (hS'S hx)
      · intro j hj hmem
        exact hfree.2.2 j hj (hS'S hmem)
    refine (hK c').2 ⟨S', g', hfree', hg', fun b hb => hreal b (hS'S hb), ?_, ?_⟩
    · -- the cell of S' lies in the cell of S, hence in C
      rintro y ⟨k, hk, rfl⟩
      apply hcellC
      refine ⟨fun o => if o ∈ R3.atoms χ e S' then k o else 0, fun o _ => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact hk o h
        · exact le_refl 0
      · rw [← Finset.sum_subset hatoms (fun o _ ho => by simp only [if_neg ho, zero_smul])]
        exact Finset.sum_congr rfl (fun o ho => by simp only [if_pos ho])
    · -- the vectors of c' are those of the atoms of S'
      have hgoal : c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
          (R3.atoms χ e S').image G := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨o, ho, hGo⟩ := vec_atom c _ G himg x (hc' hx)
          obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
          have hbS' : b ∈ S' := Finset.mem_filter.2 ⟨hb, by rw [hGo]; exact Finset.mem_image_of_mem _ hx⟩
          exact Finset.mem_image.2 ⟨{b, F b}, HXR3Aux.mem_atoms χ e hbS', hGo⟩
        · intro hy
          obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
          exact (Finset.mem_filter.1 hb).2
      convert hgoal
  · -- every cell is linearly independent
    intro c hc
    obtain ⟨S, g', hfree, -, -, -, himg0⟩ := (hK c).1 hc
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    refine Fintype.linearIndependent_iff.2 ?_
    intro f hf i
    let k : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) → ℝ := fun x => if h : x ∈ c then f ⟨x, h⟩ else 0
    have hsum : ∑ x ∈ c, k x • x = 0 := by
      rw [← Finset.sum_coe_sort c (fun x => k x • x)]
      rw [← hf]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [k, dif_pos x.2]
    have hV := congrArg (fun z : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (z : B →₀ ℝ)) hsum
    rw [sum_conv c _ _ (gmo_inj χ e hfree g') himg k, Submodule.coe_zero] at hV
    have h0 := gmo_indep χ e hfree g' _ hV
    have hk0 : ∀ x ∈ c, k x = 0 := by
      intro x hx
      obtain ⟨o, ho, hGo⟩ := vec_atom c _ _ himg x hx
      have h1 := h0 o ho
      have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈
          Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := by rw [hGo]; exact x.2
      simp only [dif_pos hmem] at h1
      have hxx : (⟨_, hmem⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) = x := Subtype.ext hGo
      rwa [hxx] at h1
    have hki : k i.1 = f i := dif_pos i.2
    rw [← hki]
    exact hk0 i.1 i.2
  · -- relative interiors meet only for equal cells
    rintro c hc c' hc' ⟨y, hy, hy'⟩
    obtain ⟨S, g1, hfree, hg1, hreal, -, himg0⟩ := (hK c).1 hc
    obtain ⟨S', g2, hfree', hg2, hreal', -, himg0'⟩ := (hK c').1 hc'
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g1 (R3.MoOf χ e o)) := by
      convert himg0
    have himg' : c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S').image (fun o => CoxeterSystem.geometricRepresentation cs g2 (R3.MoOf χ e o)) := by
      convert himg0'
    -- y in the relative interior of the cell of [S, g1] and of [S', g2]
    have hint : ∀ (c : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))) (S : Finset (B →₀ ℝ)) (g' : W),
        R0.IsFree χ e S →
        c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
          (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) →
        y ∈ RelInt c → (y : B →₀ ℝ) ∈ R6.CellInt χ e g' S := by
      intro c S g' hfr him hyc
      obtain ⟨k, hk, hyk⟩ := hyc
      refine ⟨fun o => if h : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈
          Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) then k ⟨_, h⟩ else 0, fun o ho => ?_, ?_⟩
      · obtain ⟨x, hx, hxe⟩ := atom_vec c _ _ him o ho
        have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈
            Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := by rw [← hxe]; exact x.2
        dsimp only
        rw [dif_pos hmem]
        have hxx : (⟨_, hmem⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) = x := Subtype.ext hxe.symm
        rw [hxx]
        exact hk x hx
      · rw [hyk, sum_conv c _ _ (gmo_inj χ e hfr g') him k]
    have hy1 := hint c S g1 hfree himg hy
    have hy2 := hint c' S' g2 hfree' himg' hy'
    obtain ⟨hSS, hlam⟩ := (R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S hfree g1 hg1 hreal _ hy1).2.2.2.2.2
      S' hfree' g2 hg2 hreal' hy2
    subst hSS
    obtain ⟨-, hclo, hinv, -⟩ := HXR6.free_basic χ e hfree
    have hG : ∀ o ∈ R3.atoms χ e S', CoxeterSystem.geometricRepresentation cs g2 (R3.MoOf χ e o) =
        CoxeterSystem.geometricRepresentation cs g1 (R3.MoOf χ e o) := by
      intro o ho
      simp only [R3.MoOf, map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl (fun b hb => hlam b (HXR3Aux.atom_mem χ e hclo hinv ho hb).1)
    have himg2 : c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) := by
      rw [himg', himg]
      exact Finset.image_congr (by intro o ho; exact hG o ho)
    exact (Finset.image_injective Subtype.coe_injective himg2).symm

end T2PC

namespace T2PL

open F26 BASEPT T2P

/-- `C(D)`, the cone on the chart rays of `D`, is a chart cone. -/
def PCH : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → R6.IsChartCone χ e q u (T3R.T2AB2.ConeD χ e q u D)

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a point of the closed cell of a free face realised at `g'` is in the relative interior of the cell of a sub-face. -/
theorem subface (χ : Bicolouring cs) (e : Bool) {u g' : W} {S0 : Finset (B →₀ ℝ)} (hfree0 : R0.IsFree χ e S0)
    (hreal0 : R0B.IsRealised χ e u g' S0) (k : Finset (B →₀ ℝ) → ℝ) (hk : ∀ o ∈ R3.atoms χ e S0, 0 ≤ k o) :
    ∃ S1 : Finset (B →₀ ℝ), R0.IsFree χ e S1 ∧ R0B.IsRealised χ e u g' S1 ∧ S1 ⊆ S0 ∧
      (∑ o ∈ R3.atoms χ e S0, k o • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) ∈
        R6.CellInt χ e g' S1 := by
  classical
  obtain ⟨-, hclo, hinv, -⟩ := HXR6.free_basic χ e hfree0
  let S1 := S0.filter (fun b => 0 < k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)))
  have hS1 : S1 ⊆ S0 := Finset.filter_subset _ _
  have hclo1 : ∀ b ∈ S1, E3A.Flab (Glue.toF16 χ) e b ∈ S1 := by
    intro b hb
    have hb' := Finset.mem_filter.1 hb
    refine Finset.mem_filter.2 ⟨hclo b hb'.1, ?_⟩
    rw [hinv b hb'.1, Finset.pair_comm]
    exact hb'.2
  have hfree1 : R0.IsFree χ e S1 := by
    obtain ⟨hA1, hA2⟩ := HXR3Aux.gamma_sub (Glue.toF16 χ) hfree0.1
    refine ⟨HXR3Aux.gamma_mk (Glue.toF16 χ) (hS1.trans hA1)
      (fun a ha b hb hab => hA2 a (hS1 ha) b (hS1 hb) hab), ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hclo1 b hb
      · intro hx
        exact ⟨E3A.Flab (Glue.toF16 χ) e x, hclo1 x hx, hinv x (hS1 hx)⟩
    · intro j hj hmem
      exact hfree0.2.2 j hj (hS1 hmem)
  refine ⟨S1, hfree1, fun b hb => hreal0 b (hS1 hb), hS1, k, ?_, ?_⟩
  · intro o ho
    obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
    exact (Finset.mem_filter.1 hb).2
  · refine (Finset.sum_subset (Finset.image_subset_image hS1) (fun o ho ho1 => ?_)).symm
    obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
    have hnot : ¬ 0 < k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) :=
      fun h => ho1 (HXR3Aux.mem_atoms χ e (Finset.mem_filter.2 ⟨hb, h⟩))
    have h0 : k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) = 0 :=
      le_antisymm (not_lt.1 hnot) (hk _ (HXR3Aux.mem_atoms χ e hb))
    rw [h0, zero_smul]

theorem plast_of_pch (hCH : PCH) : PLAST := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx y hyX v S hhat hcar
  have hCh := hCH B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -, S0, g', hfree0, -, hg', hreal0, y1, hy1X, hy1cell⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  -- the hat of a point of C is its image under g⁻¹
  have hatEq : ∀ z ∈ T3R.T2AB2.ConeD χ e q u D, ∀ w, R6.IsHat χ e q z w →
      w = CoxeterSystem.geometricRepresentation cs g⁻¹ z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : CoxeterSystem.geometricRepresentation cs g⁻¹ z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w := by
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hXC : ∀ z ∈ Xc χ e q u D y₀, z ∈ T3R.T2AB2.ConeD χ e q u D := fun z hz => hz.1.1
  have hnew : ∀ z ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D),
      CoxeterSystem.geometricRepresentation cs g⁻¹ z ∈
        R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D) := by
    rintro z ⟨hzC, w, S', hw, hS', hnS'⟩
    refine ⟨⟨z, hzC, rfl⟩, S', ?_, hnS'⟩
    rw [← hatEq z hzC w hw]
    exact hS'
  -- the sub-face at the point y1 of X in the cell of the hypothesis
  obtain ⟨k1, hk1, hy1eq⟩ := hy1cell
  obtain ⟨S1, hfree1, hreal1g', -, hy1int⟩ := subface χ e hfree0 hreal0 k1 hk1
  rw [← hy1eq] at hy1int
  obtain ⟨hhat1, hC01, hcar1, -, -, -⟩ :=
    R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S1 hfree1 g' hg' hreal1g' y1 hy1int
  have hy1C := hXC y1 hy1X
  have hv1 : CoxeterSystem.geometricRepresentation cs g'⁻¹ y1 = CoxeterSystem.geometricRepresentation cs g⁻¹ y1 :=
    hatEq y1 hy1C _ hhat1
  have hneg := (HXR6.cell_data hirr hcard χ e hq hu hfree1 hg' hreal1g' hy1int).2.2.2.1
  have hR4 := ((R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu _ hC01 S1 hcar1 g' hg' hneg).2 hreal1g').2
  have hw : g⁻¹ * g' ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.stab_inv hg) hg'
  have hwv : CoxeterSystem.geometricRepresentation cs (g⁻¹ * g') (CoxeterSystem.geometricRepresentation cs g'⁻¹ y1) =
      CoxeterSystem.geometricRepresentation cs g'⁻¹ y1 := by
    rw [HXR5.rep_mul, HXR5.rep_rep_inv, hv1]
  have hlam := hR4 _ hw hwv

  have hreal1 : R0B.IsRealised χ e u g S1 := by
    intro b hb
    obtain ⟨-, hclo1, -, -⟩ := HXR6.free_basic χ e hfree1
    have h1 := hreal1g' b hb
    have h2 := hlam _ (hclo1 b hb)
    have h3 := hlam b hb
    have hconj : R0B.conj u g = (g⁻¹ * g') * R0B.conj u g' * (g⁻¹ * g')⁻¹ := by
      simp only [R0B.conj]
      group
    have h4 : CoxeterSystem.geometricRepresentation cs (g⁻¹ * g')⁻¹ (E1.lamP (Glue.toF16 χ) e b) =
        E1.lamP (Glue.toF16 χ) e b := by
      conv_lhs => rw [← h3]
      exact HXR5.rep_inv_rep cs _ _
    rw [hconj, HXR5.rep_mul, HXR5.rep_mul, h4, h1, map_neg, h2]

  have hconn : ((CoxeterSystem.geometricRepresentation cs g⁻¹ y : B →₀ ℝ) : B → ℝ) ∈
      connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) ''
        R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D))
        ((CoxeterSystem.geometricRepresentation cs g⁻¹ y1 : B →₀ ℝ) : B → ℝ) := by
    let L := Finsupp.linearEquivFunOnFinite ℝ ℝ B
    let fL : (B → ℝ) →ₗ[ℝ] (B → ℝ) :=
      L.toLinearMap ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ L.symm.toLinearMap
    have hf : Continuous fL := LinearMap.continuous_of_finiteDimensional fL
    have hfx : ∀ x : B →₀ ℝ, fL (x : B → ℝ) =
        ((CoxeterSystem.geometricRepresentation cs g⁻¹ x : B →₀ ℝ) : B → ℝ) := by
      intro x
      simp [fL, L]
      rfl
    have hyc : (y : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D)) (y1 : B → ℝ) := by
      rw [← connectedComponentIn_eq hy1X.2]
      exact hyX.2
    have hy1m : (y1 : B → ℝ) ∈
        (fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) :=
      Set.mem_image_of_mem _ hy1X.1
    have h1 := hf.image_connectedComponentIn_subset hy1m
    have h2 : fL '' ((fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D)) ⊆
        (fun x : B →₀ ℝ => (x : B → ℝ)) ''
          R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, hnew z hz, (hfx z).symm⟩
    have h3 := h1 (Set.mem_image_of_mem fL hyc)
    have h4 := connectedComponentIn_mono _ h2 h3
    rw [hfx y, hfx y1] at h4
    exact h4
  have hR7 := R7.unitProof_R7 B W M cs hirr hcard χ e q hq u hu _ hCh g hg hgC _ (hnew y1 hy1X.1) _
    (hnew y hyX.1) hconn ⟨S1, hv1 ▸ hcar1, hreal1⟩
  have hvy : v = CoxeterSystem.geometricRepresentation cs g⁻¹ y := hatEq y (hXC y hyX) v hhat
  subst hvy
  have hrealS := hR7 S hcar
  have hC0 := (HXR7.hat_props hirr hcard χ e hq hCh hg hgC _ ⟨y, hXC y hyX, rfl⟩).2.1
  obtain ⟨hfreeS, k, hk, hvk, -⟩ := (R3.unitProof_R3 B W M cs hirr hcard χ e).1 _ hC0 S hcar
  refine ⟨hfreeS, hrealS, k, hk, ?_⟩
  have hy := congrArg (CoxeterSystem.geometricRepresentation cs g) hvk
  rw [HXR5.rep_rep_inv, map_sum] at hy
  rw [hy]
  exact Finset.sum_congr rfl (fun o _ => map_smul _ _ _)

end T2PL

namespace T2PH

open F26 BASEPT T2P

/-- `C(D)` is a face of the fan of `Φ_q`. -/
def PFF : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → R5.IsFanFace cs q (T3R.T2AB2.ConeD χ e q u D)

theorem pch_of_pff (hFF : PFF) : T2PL.PCH := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  have hff := hFF B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  have hmemC : ∀ R ∈ D3.chartRays χ e q u D, ∀ v ∈ R, v ∈ T3R.T2AB2.ConeD χ e q u D := by
    intro R hR v hv
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
    refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
    intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_sUnion.2 ⟨R, hR, hv⟩
  refine ⟨hff, ?_, g, hg, hgC, ?_⟩
  · intro y hy
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hy
    obtain ⟨s, k, hs, -, rfl⟩ := hy
    show CoxeterSystem.geometricRepresentation cs u (∑ v ∈ s, k v • v) = -(∑ v ∈ s, k v • v)
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    obtain ⟨R, hR, hvR⟩ := Set.mem_sUnion.1 (hs hv)
    have hR' : R ⊆ D ∧ R6.IsChartCone χ e q u R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR
    have hvL : CoxeterSystem.geometricRepresentation cs u v = -v := hR'.2.1.2.1 hvR
    rw [map_smul, hvL, smul_neg]
  · rintro _ ⟨y, hy, rfl⟩
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hy
    obtain ⟨s, k, hs, hk, rfl⟩ := hy
    rw [map_sum]
    simp only [map_smul]
    refine HXR6.C0_sum χ e s (fun v => CoxeterSystem.geometricRepresentation cs g⁻¹ v) k (fun v hv => ?_) hk
    obtain ⟨R, hR, hvR⟩ := Set.mem_sUnion.1 (hs hv)
    have hR' : R ⊆ D ∧ R6.IsChartCone χ e q u R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR
    obtain ⟨h, hh, hhD, hhC⟩ := hR'.2.1.2.2
    have hgv : CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ R2.Dq χ e q := hgC ⟨v, hmemC R hR v hvR, rfl⟩
    have hhv : CoxeterSystem.geometricRepresentation cs h⁻¹ v ∈ R2.Dq χ e q := hhD ⟨v, hvR, rfl⟩
    have hmul : h⁻¹ * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.stab_inv hh) hg
    have hw : CoxeterSystem.geometricRepresentation cs (h⁻¹ * g) (CoxeterSystem.geometricRepresentation cs g⁻¹ v) =
        CoxeterSystem.geometricRepresentation cs h⁻¹ v := by
      rw [HXR5.rep_mul, HXR5.rep_rep_inv]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgv (by rw [hw]; exact hhv)
    rw [hw] at hfix
    show CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ R0.C0 χ e
    rw [← hfix]
    exact hhC ⟨v, hvR, rfl⟩

end T2PH

namespace T2PY

open F26 BASEPT T2P

/-- `g⁻¹ C(D)` is the cone on the `ev i`, `i ∈ T ⊆ Δ`. -/
def PCONE : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∃ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (T : Finset (B →₀ ℝ)),
      S4.IsSimpleOfDq χ e q Δ ∧ (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
      (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) ∧ T ⊆ Δ ∧
      (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D =
        {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i}

variable {B : Type} [Fintype B]

/-- a linear map carries a point of a connected component into the component of the image. -/
theorem comp_map (A : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) {P Q : Set (B →₀ ℝ)} (hPQ : A '' P ⊆ Q) {a x : B →₀ ℝ} (ha : a ∈ P)
    (hx : (x : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' P) (a : B → ℝ)) :
    ((A x : B →₀ ℝ) : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' Q) ((A a : B →₀ ℝ) : B → ℝ) := by
  let L := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let fL : (B → ℝ) →ₗ[ℝ] (B → ℝ) := L.toLinearMap ∘ₗ A ∘ₗ L.symm.toLinearMap
  have hf : Continuous fL := LinearMap.continuous_of_finiteDimensional fL
  have hfx : ∀ z : B →₀ ℝ, fL (z : B → ℝ) = ((A z : B →₀ ℝ) : B → ℝ) := by
    intro z
    simp [fL, L]
    rfl
  have ham : (a : B → ℝ) ∈ (fun z : B →₀ ℝ => (z : B → ℝ)) '' P := Set.mem_image_of_mem _ ha
  have h1 := hf.continuousOn.image_connectedComponentIn_subset ham
  have h2 : fL '' ((fun z : B →₀ ℝ => (z : B → ℝ)) '' P) ⊆ (fun z : B →₀ ℝ => (z : B → ℝ)) '' Q := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨A z, hPQ ⟨z, hz, rfl⟩, (hfx z).symm⟩
  have h3 := connectedComponentIn_mono _ h2 (h1 (Set.mem_image_of_mem fL hx))
  rw [hfx x, hfx a] at h3
  exact h3

theorem py_of (hS4 : S4.UNIT_S4) (hCH : T2PL.PCH) (hCONE : PCONE) : PY := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  have hCh := hCH B W M cs χ e q u Db D rv g y₀ hctx
  have hLAST := T2PL.plast_of_pch hCH B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, hΔ, hev, hdual, hT, hcone⟩ := hCONE B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, hy₀, S0, g', -, -, -, -, y1, hy1X, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  set C := T3R.T2AB2.ConeD χ e q u D with hCdef
  let G := CoxeterSystem.geometricRepresentation cs g⁻¹
  let H := CoxeterSystem.geometricRepresentation cs g
  have hHG : ∀ z, H (G z) = z := fun z => HXR5.rep_rep_inv cs g z
  have hGH : ∀ z, G (H z) = z := fun z => by
    show CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g z) = z
    exact HXR5.rep_inv_rep cs g z
  have hatEq : ∀ z ∈ C, ∀ w, R6.IsHat χ e q z w → w = G z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : G z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g) (G z) = w := by
      show CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hnew : ∀ z ∈ T3R.T2AB2.NewIn χ e q C, G z ∈ R7.NewSet χ e q (G '' C) := by
    rintro z ⟨hzC, w, S', hw, hS', hnS'⟩
    refine ⟨⟨z, hzC, rfl⟩, S', ?_, hnS'⟩
    rw [← hatEq z hzC w hw]
    exact hS'
  have hback : ∀ v ∈ R7.NewSet χ e q (G '' C), H v ∈ T3R.T2AB2.NewIn χ e q C := by
    rintro v ⟨⟨z, hzC, rfl⟩, S', hS', hnS'⟩
    rw [hHG]
    refine ⟨hzC, G z, S', ⟨hgC ⟨z, hzC, rfl⟩, g⁻¹, HXR4Aux.stab_inv hg, rfl⟩, hS', hnS'⟩
  have hGimg : G '' T3R.T2AB2.NewIn χ e q C ⊆ R7.NewSet χ e q (G '' C) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hnew z hz
  have hHimg : H '' R7.NewSet χ e q (G '' C) ⊆ T3R.T2AB2.NewIn χ e q C := by
    rintro _ ⟨z, hz, rfl⟩
    exact hback z hz
  have hv₀ := hnew y₀ hy₀
  have hX : {v | v ∈ R7.NewSet χ e q (G '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q (G '' C)) ((G y₀ : B →₀ ℝ) : B → ℝ)} =
      G '' Xc χ e q u D y₀ := by
    ext v
    constructor
    · rintro ⟨hv, hvc⟩
      refine ⟨H v, ⟨hback v hv, ?_⟩, hGH v⟩
      have := comp_map H hHimg hv₀ hvc
      rwa [hHG] at this
    · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
      exact ⟨hnew y hy, comp_map G hGimg hy₀ hyc⟩
  -- the hypothesis of Theorem 10.4 at `g⁻¹ y1`
  have hexS : ∃ v ∈ G '' Xc χ e q u D y₀, ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ R0B.IsRealised χ e u g S := by
    obtain ⟨-, w, S', hw, hS', -⟩ := hy1X.1
    have hwG := hatEq y1 hy1X.1.1 w hw
    refine ⟨G y1, ⟨y1, hy1X, rfl⟩, S', hwG ▸ hS', (hLAST y1 hy1X w S' hw hS').2.1⟩
  have hmain := hS4 B W M cs hirr hcard χ e q hq u hu C hCh g hg hgC Δ ev T hΔ hev hdual hT hcone (G y₀) hv₀
  simp only at hmain
  rw [hX] at hmain
  obtain ⟨⟨Y, ⟨hYp, hYeq⟩, -⟩, -⟩ := hmain hexS
  exact ⟨Y, hYp, hYeq⟩

end T2PY

namespace T2PX

open F26 BASEPT T2P

/-- a point of `span C(D)` is in `C(D)` iff every coordinate form is `≥ 0` at it. -/
def PWS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∀ Ws : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ),
      (∀ w, w ∈ Ws ↔ ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w) →
      ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
        ((y : B →₀ ℝ) ∈ T3R.T2AB2.ConeD χ e q u D ↔ ∀ w ∈ Ws, 0 ≤ w y)

/-- the form `(γ, ·)` as a linear map. -/
noncomputable def formL {B : Type} [Fintype B] (M : CoxeterMatrix B) (γ : B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun := fun y => E1.formP M γ y
  map_add' := by
    intro x y
    unfold E1.formP
    simp only [map_add]
    ring
  map_smul' := by
    intro c x
    unfold E1.formP
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem pxs_of (hWS : PWS) : PXS := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  have hws := hWS B W M cs χ e q u Db D rv g y₀ hctx Ws hch.1
  obtain ⟨hYp, hYeq⟩ := hY
  classical
  have hN := HXH6Aux.nq_cc (cs := cs) χ e q
  have hd := (C2d.unitProof_C2d B W M cs χ e (R0.NQ cs q) Y hN hYp).1
  have hXc : ∀ y, y ∈ Xc χ e q u D y₀ ↔
      y ∈ T3R.T2AB2.ConeD χ e q u D ∧ CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ Y := by
    intro y
    constructor
    · intro hy
      have h1 : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈
          (CoxeterSystem.geometricRepresentation cs g⁻¹) '' Xc χ e q u D y₀ := ⟨y, hy, rfl⟩
      rw [hYeq] at h1
      exact ⟨hy.1.1, h1.1⟩
    · rintro ⟨hyC, hyY⟩
      have h1 : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈
          Y ∩ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D := ⟨hyY, y, hyC, rfl⟩
      rw [← hYeq] at h1
      obtain ⟨z, hz, hzy⟩ := h1
      have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g) hzy
      rw [HXR5.rep_rep_inv, HXR5.rep_rep_inv] at h2
      rwa [h2] at hz
  have hLs : ∀ x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (∀ l ∈ Ls, 0 < l x) ↔
      CoxeterSystem.geometricRepresentation cs g⁻¹ (x : B →₀ ℝ) ∈ Y := by
    intro x
    rw [hd]
    constructor
    · intro hl
      refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
      · have hmem : (formL M γ ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
            (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype) ∈ Ls :=
          (hch.2.2.1 _).2 (Or.inl ⟨γ, hγ, fun y => rfl⟩)
        exact hl _ hmem
      · have hmem : (-(formL M γ ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
            (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype)) ∈ Ls :=
          (hch.2.2.1 _).2 (Or.inr ⟨γ, hγ, fun y => rfl⟩)
        have h1 := hl _ hmem
        have h2 : (-(formL M γ ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
            (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype)) x =
            -E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (x : B →₀ ℝ)) := rfl
        rw [h2] at h1
        linarith
    · rintro ⟨hP, hM⟩ l hl
      rcases (hch.2.2.1 l).1 hl with ⟨γ, hγ, hlγ⟩ | ⟨γ, hγ, hlγ⟩
      · rw [hlγ]
        exact hP γ hγ
      · rw [hlγ]
        linarith [hM γ hγ]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (∀ w ∈ Ws, 0 ≤ w x) ∧ ∀ l ∈ Ls, 0 < l x := hx
    exact (hXc _).2 ⟨(hws x).2 hx'.1, (hLs x).1 hx'.2⟩
  · intro hy
    obtain ⟨hyC, hyY⟩ := (hXc y).1 hy
    let x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := ⟨y, Submodule.subset_span hyC⟩
    have hx : x ∈ Xset Ws Ls := by
      show (∀ w ∈ Ws, 0 ≤ w x) ∧ ∀ l ∈ Ls, 0 < l x
      exact ⟨(hws x).1 hyC, (hLs x).2 hyY⟩
    exact ⟨x, hx, rfl⟩

end T2PX

namespace T2PW

open F26 BASEPT T2P

/-- the chosen ray vectors are linearly independent. -/
def PRVLI : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → LinearIndependent ℝ (fun v : rv => (v : B →₀ ℝ))

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem c0_coord {χ : Bicolouring cs} {e : Bool} {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) (i : B) : 0 ≤ v i := by
  obtain ⟨t, ht, rfl⟩ := hv
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg (fun j _ => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (ht j) ?_
  simp only [simpleRoot]
  classical
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

theorem ray_nonneg {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D R : Set (B →₀ ℝ)}
    (hR : R ∈ D3.chartRays χ e q u D) {vR v : B →₀ ℝ} (hvR0 : vR ≠ 0) (hvR : vR ∈ R) (hv : v ∈ R) :
    ∃ c : ℝ, 0 ≤ c ∧ v = c • vR := by
  obtain ⟨-, hch, h1⟩ := hR
  have hle : Submodule.span ℝ {vR} ≤ Submodule.span ℝ R := Submodule.span_mono (Set.singleton_subset_iff.2 hvR)
  have heq : Submodule.span ℝ {vR} = Submodule.span ℝ R :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hvR0, h1])
  have hvs : v ∈ Submodule.span ℝ {vR} := heq ▸ Submodule.subset_span hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvs
  refine ⟨c, ?_, rfl⟩
  by_contra hc
  push_neg at hc
  obtain ⟨h, -, -, hhC⟩ := hch.2.2
  have hA := hhC ⟨_, hv, rfl⟩
  have hB := hhC ⟨_, hvR, rfl⟩
  apply hvR0
  have hz : CoxeterSystem.geometricRepresentation cs h⁻¹ vR = 0 := by
    ext i
    have a1 := c0_coord hA i
    have a2 := c0_coord hB i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at a1
    rw [Finsupp.zero_apply]
    exact le_antisymm (by nlinarith) a2
  have h3 := congrArg (CoxeterSystem.geometricRepresentation cs h) hz
  rwa [HXR5.rep_rep_inv, map_zero] at h3

theorem mem_cone_of_ray {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D : Set (B →₀ ℝ)} {v : B →₀ ℝ}
    (hv : v ∈ ⋃₀ D3.chartRays χ e q u D) : v ∈ T3R.T2AB2.ConeD χ e q u D := by
  simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
  refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
  intro x hx
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
  subst hx
  exact hv

theorem pws_of (hLI : PRVLI) : T2PX.PWS := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Ws hWs y
  have hli := hLI B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨-, -, -, -, -, -, hrv1, hrv2, -⟩ := hctx
  classical
  have hrvE : ∀ v ∈ rv, v ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
    fun v hv => Submodule.subset_span (T2PF.rv_mem_cone hrv1 v hv)
  constructor
  · intro hyC w hw
    obtain ⟨v0, hv0, hcw⟩ := (hWs w).1 hw
    have hyC' := hyC
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hyC'
    obtain ⟨s, k, hs, hk, hy⟩ := hyC'
    have hvE : ∀ v ∈ s, v ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
      fun v hv => Submodule.subset_span (mem_cone_of_ray (hs hv))
    have hyx : y = ∑ v ∈ s.attach,
        k v • (⟨v, hvE v v.2⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [Finset.sum_attach s (fun v => k v • v)]
      exact hy
    rw [hyx, map_sum]
    refine Finset.sum_nonneg (fun v _ => ?_)
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (hk v v.2) ?_
    obtain ⟨R, hR, hvR⟩ := Set.mem_sUnion.1 (hs v.2)
    obtain ⟨vR, ⟨hvRrv, hvRR⟩, -⟩ := hrv2 R hR
    obtain ⟨c, hc, hvc⟩ := ray_nonneg hR (hrv1 vR hvRrv).1 hvRR hvR
    have hsub : (⟨(v : B →₀ ℝ), hvE v v.2⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) =
        c • (⟨vR, hrvE vR hvRrv⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) :=
      Subtype.ext (by simp [hvc])
    rw [hsub, map_smul, hcw ⟨vR, hrvE vR hvRrv⟩ vR hvRrv rfl, smul_eq_mul]
    split_ifs <;> nlinarith
  · intro hw
    have hrange : Set.range (fun v : rv => (v : B →₀ ℝ)) = (rv : Set (B →₀ ℝ)) := by
      ext x
      simp
    have hle : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) ≤
        Submodule.span ℝ (Set.range (fun v : rv => (v : B →₀ ℝ))) := by
      rw [hrange]
      exact Submodule.span_le.2 (T2PF.cone_sub_span hrv1 hrv2)
    let cw : rv → (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ) := fun v0 =>
      (Finsupp.lapply v0) ∘ₗ hli.repr ∘ₗ Submodule.inclusion hle
    have hcw : ∀ v0 : rv, T3R.T2AB2.IsCoordOf rv (v0 : B →₀ ℝ) (cw v0) := by
      rintro ⟨v0, hv0⟩ x v' hv' hx
      show hli.repr (Submodule.inclusion hle x) ⟨v0, hv0⟩ = _
      rw [hli.repr_eq_single ⟨v', hv'⟩ (Submodule.inclusion hle x) hx, Finsupp.single_apply]
      simp only [Subtype.mk.injEq]
    have hnn : ∀ v0 : rv, 0 ≤ hli.repr (Submodule.inclusion hle y) v0 := by
      intro v0
      exact hw (cw v0) ((hWs _).2 ⟨v0, v0.2, hcw v0⟩)
    have hy' : (y : B →₀ ℝ) = Finsupp.linearCombination ℝ (fun v : rv => (v : B →₀ ℝ))
        (hli.repr (Submodule.inclusion hle y)) := (hli.linearCombination_repr (Submodule.inclusion hle y)).symm
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
    refine ⟨rv, fun v => if h : v ∈ rv then hli.repr (Submodule.inclusion hle y) ⟨v, h⟩ else 0, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
      exact Set.mem_sUnion.2 ⟨R, hR, hvR⟩
    · intro v hv
      simp only [dif_pos hv]
      exact hnn _
    · rw [hy', Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
        ← Finset.sum_coe_sort rv (fun v => (if h : v ∈ rv then hli.repr (Submodule.inclusion hle y) ⟨v, h⟩ else 0) • v)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [dif_pos i.2]

end T2PW

namespace T2P0

open F26 BASEPT T2P

/-- the chart-ray description of `C(D)` (Lemma 11.3). -/
def PWALL : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∃ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (T : Finset (B →₀ ℝ)),
      S4.IsSimpleOfDq χ e q Δ ∧ (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
      (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) ∧ T ⊆ Δ ∧
      (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D =
        {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} ∧
      ∃ (idx : (B →₀ ℝ) → (B →₀ ℝ)) (sc : (B →₀ ℝ) → ℝ), ∀ v ∈ rv, idx v ∈ T ∧ 0 < sc v ∧
        CoxeterSystem.geometricRepresentation cs g⁻¹ v = sc v • ev (idx v) ∧ ∀ v' ∈ rv, idx v' = idx v → v' = v

theorem pcone_of_pwall (hW : PWALL) : T2PY.PCONE := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, h1, h2, h3, h4, h5, -⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  exact ⟨Δ, ev, T, h1, h2, h3, h4, h5⟩

/-- two forms on `span C(D)` that agree on the chosen ray vectors are equal. -/
theorem agree {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D : Set (B →₀ ℝ)} {rv : Finset (B →₀ ℝ)}
    (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R)
    (hrv2 : ∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R)
    (w1 w2 : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ)
    (h : ∀ v' ∈ rv, ∀ x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (x : B →₀ ℝ) = v' → w1 x = w2 x) :
    w1 = w2 := by
  have hsub : (rv : Set (B →₀ ℝ)) ⊆
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype := by
    intro v' hv'
    have hv'E : v' ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
      Submodule.subset_span (T2PF.rv_mem_cone hrv1 v' (Finset.mem_coe.1 hv'))
    exact Submodule.mem_map.2 ⟨⟨v', hv'E⟩, LinearMap.mem_eqLocus.2 (h v' (Finset.mem_coe.1 hv') ⟨v', hv'E⟩ rfl), rfl⟩
  have hspan : Submodule.span ℝ (rv : Set (B →₀ ℝ)) ≤
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype :=
    Submodule.span_le.2 hsub
  ext x
  have hx : (x : B →₀ ℝ) ∈ Submodule.span ℝ (rv : Set (B →₀ ℝ)) :=
    (Submodule.span_le.2 (T2PF.cone_sub_span hrv1 hrv2)) x.2
  obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.1 (hspan hx)
  have hx'x : x' = x := Subtype.ext hxx
  rw [← hx'x]
  exact LinearMap.mem_eqLocus.1 hx'

theorem pp0_of (hS4 : S4.UNIT_S4) (hCH : T2PL.PCH) (hW : PWALL) (hXS : PXS) : PP0 := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  have hCh := hCH B W M cs χ e q u Db D rv g y₀ hctx
  have hLAST := T2PL.plast_of_pch hCH B W M cs χ e q u Db D rv g y₀ hctx
  have hxs := hXS B W M cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  obtain ⟨Δ, ev, T, hΔ, hev, hdual, hT, hcone, idx, sc, hidx⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, hrv1, hrv2, hg, hgC, hy₀, S0, g', -, -, -, -, y1, hy1X, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  let G := CoxeterSystem.geometricRepresentation cs g⁻¹
  let H := CoxeterSystem.geometricRepresentation cs g
  have hHG : ∀ z, H (G z) = z := fun z => HXR5.rep_rep_inv cs g z
  have hGH : ∀ z, G (H z) = z := fun z => by
    show CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g z) = z
    exact HXR5.rep_inv_rep cs g z
  have hatEq : ∀ z ∈ (T3R.T2AB2.ConeD χ e q u D), ∀ w, R6.IsHat χ e q z w → w = G z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : G z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g) (G z) = w := by
      show CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hnew : ∀ z ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D), G z ∈ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) := by
    rintro z ⟨hzC, w, S', hw, hS', hnS'⟩
    refine ⟨⟨z, hzC, rfl⟩, S', ?_, hnS'⟩
    rw [← hatEq z hzC w hw]
    exact hS'
  have hback : ∀ v ∈ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)), H v ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    rintro v ⟨⟨z, hzC, rfl⟩, S', hS', hnS'⟩
    rw [hHG]
    refine ⟨hzC, G z, S', ⟨hgC ⟨z, hzC, rfl⟩, g⁻¹, HXR4Aux.stab_inv hg, rfl⟩, hS', hnS'⟩
  have hGimg : G '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) ⊆ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hnew z hz
  have hHimg : H '' R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) ⊆ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hback z hz
  have hv₀ := hnew y₀ hy₀
  have hX : {v | v ∈ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D))) ((G y₀ : B →₀ ℝ) : B → ℝ)} =
      G '' Xc χ e q u D y₀ := by
    ext v
    constructor
    · rintro ⟨hv, hvc⟩
      refine ⟨H v, ⟨hback v hv, ?_⟩, hGH v⟩
      have := T2PY.comp_map H hHimg hv₀ hvc
      rwa [hHG] at this
    · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
      exact ⟨hnew y hy, T2PY.comp_map G hGimg hy₀ hyc⟩
  -- the hypothesis of Theorem 10.4 at `g⁻¹ y1`
  have hexS : ∃ v ∈ G '' Xc χ e q u D y₀, ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ R0B.IsRealised χ e u g S := by
    obtain ⟨-, w, S', hw, hS', -⟩ := hy1X.1
    have hwG := hatEq y1 hy1X.1.1 w hw
    refine ⟨G y1, ⟨y1, hy1X, rfl⟩, S', hwG ▸ hS', (hLAST y1 hy1X w S' hw hS').2.1⟩
  have hmain := hS4 B W M cs hirr hcard χ e q hq u hu (T3R.T2AB2.ConeD χ e q u D) hCh g hg hgC Δ ev T hΔ hev hdual hT hcone (G y₀) hv₀
  simp only at hmain
  rw [hX] at hmain
  obtain ⟨-, hZ⟩ := hmain hexS
  have hkey : ∀ w ∈ Ws, ∃ i ∈ T, ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
      (w y = 0 ↔ E1.formP M i (G (y : B →₀ ℝ)) = 0) := by
    intro w hw
    obtain ⟨v0, hv0, hcw⟩ := (hch.1 w).1 hw
    obtain ⟨hi0T, hc0, -, -⟩ := hidx v0 hv0
    refine ⟨idx v0, hi0T, ?_⟩
    have hEq : (T2PX.formL M (idx v0) ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
        (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype) = sc v0 • w := by
      apply agree hrv1 hrv2
      intro v' hv' x hx
      obtain ⟨hi'T, -, hg', hinj'⟩ := hidx v' hv'
      simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply]
      show E1.formP M (idx v0) (CoxeterSystem.geometricRepresentation cs g⁻¹ (x : B →₀ ℝ)) = _
      rw [hcw x v' hv' hx, hx, hg']
      have hlin : E1.formP M (idx v0) (sc v' • ev (idx v')) = sc v' * E1.formP M (idx v0) (ev (idx v')) := by
        unfold E1.formP
        simp only [map_smul, smul_eq_mul]
        ring
      rw [hlin, hdual _ (hT hi0T) _ (hT hi'T)]
      by_cases hvv : v' = v0
      · subst hvv
        simp
      · have hne : idx v0 ≠ idx v' := fun h => hvv (hinj' v0 hv0 h).symm
        simp [hne, hvv]
    intro y
    have h1 := LinearMap.congr_fun hEq y
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply] at h1
    have h2 : E1.formP M (idx v0) (G (y : B →₀ ℝ)) = sc v0 * w y := h1
    constructor
    · intro h
      rw [h2, h, mul_zero]
    · intro h
      rw [h2] at h
      exact (mul_eq_zero.1 h).resolve_left hc0.ne'
  obtain ⟨x, hxX, hxZ⟩ := hZ (T.filter (fun i => ∃ x ∈ G '' Xc χ e q u D y₀, E1.formP M i x = 0))
    (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.1 hi).2)
  obtain ⟨y, hyX, rfl⟩ := hxX
  have hyE : y ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := Submodule.subset_span hyX.1.1
  have hp0 : (⟨y, hyE⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) ∈ Xset Ws Ls := by
    have h1 : y ∈ (fun y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (y : B →₀ ℝ)) '' Xset Ws Ls := by
      rw [hxs]
      exact hyX
    obtain ⟨z, hz, hzy⟩ := h1
    have h2 : z = ⟨y, hyE⟩ := Subtype.ext hzy
    rwa [← h2]
  refine ⟨⟨y, hyE⟩, hp0, fun w hw hmeet => ?_⟩
  obtain ⟨i, hiT, hi⟩ := hkey w hw
  obtain ⟨z, hz, hwz⟩ := hmeet
  have hzX : (z : B →₀ ℝ) ∈ Xc χ e q u D y₀ := by
    rw [← hxs]
    exact ⟨z, hz, rfl⟩
  have hiZ : i ∈ T.filter (fun i => ∃ x ∈ G '' Xc χ e q u D y₀, E1.formP M i x = 0) :=
    Finset.mem_filter.2 ⟨hiT, G z, ⟨z, hzX, rfl⟩, (hi z).1 hwz⟩
  exact (hi ⟨y, hyE⟩).2 (hxZ i hiZ)

end T2P0

namespace T2PFF

open F26 BASEPT T2P

theorem pff_of_pwall (hW : T2P0.PWALL) : T2PH.PFF := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, hΔ, hev, hdual, hT, hcone, -⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -⟩ := hctx
  classical
  obtain ⟨ρ, hρV, hreg, hPos, hDqc⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).1 (hΔ.1 hδ)
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hp => hΔ.2.2 γ ((hPos γ).2 ⟨hγ, hp⟩)
  have hd1 : ∀ i ∈ Δ, E1.formP M i (ev i) = 1 := fun i hi => by rw [hdual i hi i hi, if_pos rfl]
  have hd0 : ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → E1.formP M i (ev l) = 0 :=
    fun i hi l hl h => by rw [hdual i hi l hl, if_neg h]
  have hy1V : (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i) ∈ R0.VQ cs q :=
    Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (hev i (hT hi)))
  have hy1 : ∀ δ ∈ Δ, E1.formP M δ (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i) = if δ ∈ T then 1 else 0 :=
    fun δ hδ => HXD3Lib.dual_sum Δ T hT ev hd1 hd0 (fun _ => (1 : ℝ)) hδ
  have hy1nn : ∀ δ ∈ Δ, 0 ≤ E1.formP M δ (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i) := by
    intro δ hδ
    rw [hy1 δ hδ]
    split_ifs <;> norm_num
  have hface := HXD3Lib.face_cone q ρ hreg Δ hΔP hgen ev hev hd1 hd0 hy1V hy1nn
  have hfilt : Δ.filter (fun i => 0 < E1.formP M i (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i)) = T := by
    ext i
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hp⟩
      rw [hy1 i hi] at hp
      by_contra hn
      rw [if_neg hn] at hp
      exact lt_irrefl 0 hp
    · intro hi
      refine ⟨hT hi, ?_⟩
      rw [hy1 i (hT hi), if_pos hi]
      norm_num
  rw [hfilt] at hface
  have hC : T3R.T2AB2.ConeD χ e q u D =
      R5.FanFaceOf cs q (HXR5.signVec M (CoxeterSystem.geometricRepresentation cs g
        (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i))) := by
    rw [← HXD3Lib.stab_face q hg, hface]
    have h1 := HXD3Lib.image_inv_image (cs := cs) g (T3R.T2AB2.ConeD χ e q u D)
    rw [hcone] at h1
    exact h1.symm
  exact ⟨_, ⟨_, HXR5.stab_VQ cs q hg hy1V, fun γ _ => rfl⟩, hC⟩

end T2PFF

namespace T2PA

open F26 BASEPT T2P

/-- apply `g⁻¹` and pair with `δ_{i(v)}` (the `ev` are dual to `Δ`, `v ↦ i(v)` injective). -/
theorem prvli_of_pwall (hW : T2P0.PWALL) : T2PW.PRVLI := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, -, -, hdual, hT, -, idx, sc, hidx⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  classical
  apply LinearIndependent.of_comp (CoxeterSystem.geometricRepresentation cs g⁻¹)
  rw [linearIndependent_iff']
  intro s c hs i0 hi0
  obtain ⟨hi0T, hc0, -, -⟩ := hidx i0 i0.2
  have h1 := congrArg (T2PX.formL M (idx i0)) hs
  rw [map_sum, map_zero] at h1
  have h2 : ∀ i ∈ s, T2PX.formL M (idx i0)
      (c i • ((CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ fun v : rv => (v : B →₀ ℝ)) i) =
      if i = i0 then c i * sc i else 0 := by
    intro i _
    obtain ⟨hiT, -, hgi, hinj⟩ := hidx i i.2
    rw [map_smul, Function.comp_apply, hgi, map_smul]
    simp only [smul_eq_mul]
    change c i * (sc i * E1.formP M (idx i0) (ev (idx i))) = _
    rw [hdual _ (hT hi0T) _ (hT hiT)]
    by_cases h : i = i0
    · subst h
      simp
    · have hne : idx i0 ≠ idx i := fun hh => h (Subtype.ext (hinj i0 i0.2 hh).symm)
      simp [hne, h]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' s i0, if_pos hi0] at h1
  exact (mul_eq_zero.1 h1).resolve_right hc0.ne'

theorem unit_of (hS4 : S4.UNIT_S4) (hW : T2P0.PWALL) (hCOV : PCOV) (hCE : PCELLX) :
    T3R.T2AB2.UNIT_T2AB2 := by
  have hCH := T2PH.pch_of_pff (T2PFF.pff_of_pwall hW)
  have hXS := T2PX.pxs_of (T2PW.pws_of (prvli_of_pwall hW))
  exact unit_of_pieces (T2PY.py_of hS4 hCH (T2P0.pcone_of_pwall hW)) T2PF.pfin T2PC.pcx T2PF.pli hXS hCOV hCE
    (T2PL.plast_of_pch hCH) (T2P0.pp0_of hS4 hCH hW hXS)

end T2PA

namespace T2PWL

open F26

section W

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

open HXD7C1 HXD11T Classical in

theorem exists_simple (hn : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) :
    ∃ Δ : Finset (B →₀ ℝ), S4.IsSimpleOfDq χ e q Δ := by
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  set x : W := F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2) with hx
  set g0 : (B →₀ ℝ) →ₗ[ℝ] ℝ := hL ∘ₗ (CoxeterSystem.geometricRepresentation cs x⁻¹) with hg0def
  have hroot : ∀ γ ∈ R0.PhiQ cs q, CoxeterSystem.geometricRepresentation cs x⁻¹ γ ∈ roots cs :=
    fun γ hγ => F26.Glue.geometricRepresentation_mem_roots cs x⁻¹ hγ.1
  have hPos : R2.PosSys χ e q = Pg (R0.PhiQ cs q) g0 := by
    ext γ
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      show 0 < hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ)
      exact (pos_iff (hroot γ h1)).mp h2
    · intro h
      have h1 : γ ∈ R0.PhiQ cs q := h.1
      have h2 : 0 < hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) := h.2
      exact ⟨h1, (pos_iff (hroot γ h1)).mpr h2⟩
  have hg0 : ∀ γ ∈ R0.PhiQ cs q, g0 γ ≠ 0 := by
    intro γ hγ
    show hL (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) ≠ 0
    rcases root_cases (hroot γ hγ) with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber cs q
  set z : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs w with hz
  set zi : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs w⁻¹ with hzi
  have hzz : ∀ x, zi (z x) = x := fun x => by
    rw [hz, hzi, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hzz' : ∀ x, z (zi x) = x := fun x => by
    rw [hz, hzi, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hz_iso : ∀ x y, E1.formP M (z x) (z y) = E1.formP M x y := fun x y => by
    rw [fP_def, fP_def, hz]
    exact congrArg (2 * ·) (F26.Glue.geometricForm_geometricRepresentation cs w x y)
  have hz_root : ∀ {γ}, γ ∈ roots cs → z γ ∈ roots cs := fun {γ} h =>
    F26.Glue.geometricRepresentation_mem_roots cs w h
  have hzi_root : ∀ {γ}, γ ∈ roots cs → zi γ ∈ roots cs := fun {γ} h =>
    F26.Glue.geometricRepresentation_mem_roots cs w⁻¹ h
  set q' := z q with hq'
  set Ψ : Set (B →₀ ℝ) := R0.PhiQ cs q' with hΨdef
  have hΨ : PsiOK cs Ψ := by
    refine ⟨fun γ h => h.1, fun γ h => ?_, fun a ha γ hγ => HXD3Lib.refl_mem_PhiQ q' ha hγ⟩
    refine ⟨(F26.Glue.neg_mem_roots_iff cs γ).mpr h.1, ?_⟩
    have : E1.formP M (-γ) q' = - E1.formP M γ q' := by simp [fP_def]
    rw [this, h.2, neg_zero]
  set g1 : (B →₀ ℝ) →ₗ[ℝ] ℝ := g0 ∘ₗ zi with hg1def
  have hmemΨ : ∀ γ', γ' ∈ Ψ → zi γ' ∈ R0.PhiQ cs q := by
    intro γ' hγ'
    refine ⟨hzi_root hγ'.1, ?_⟩
    have := hz_iso (zi γ') q
    rw [hzz'] at this
    rw [← this]
    exact hγ'.2
  have hmemΨ' : ∀ γ, γ ∈ R0.PhiQ cs q → z γ ∈ Ψ := by
    intro γ hγ
    exact ⟨hz_root hγ.1, by rw [hq', hz_iso]; exact hγ.2⟩
  have hPeq : z '' Pg (R0.PhiQ cs q) g0 = Pg Ψ g1 := by
    ext γ'
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨hmemΨ' γ hγ.1, by show 0 < g0 (zi (z γ)); rw [hzz]; exact hγ.2⟩
    · intro h
      have hm : γ' ∈ Ψ := h.1
      have hp : 0 < g1 γ' := h.2
      exact ⟨zi γ', ⟨hmemΨ γ' hm, hp⟩, hzz' γ'⟩
  have hg1 : ∀ γ ∈ Ψ, g1 γ ≠ 0 := fun γ hγ => hg0 _ (hmemΨ γ hγ)
  have hL0 : ∀ γ ∈ Ψ, hL γ ≠ 0 := by
    intro γ hγ
    rcases root_cases hγ.1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hCSK := dominant_CS (cs := cs) (q' := q') (fun i => hw i)
  -- the transport, run from the dominant functional `hL` to `g1`
  obtain ⟨T, hTi, -, hT⟩ := conj_pos hΨ g1 hg1 _ hL _ hL0 hCSK rfl
  obtain ⟨Δ1, hCS2⟩ : ∃ Δ1 : Finset (B →₀ ℝ), CS (Pg Ψ g1) Δ1 :=
    ⟨_, by rw [← hT]; exact CS_map hCSK T hTi⟩
  have hzi_inj : Function.Injective zi := Function.LeftInverse.injective hzz'
  have hCS3 := CS_map hCS2 zi hzi_inj
  have hPeq' : zi '' Pg Ψ g1 = Pg (R0.PhiQ cs q) g0 := by
    rw [← hPeq, Set.image_image]
    simp only [hzz, Set.image_id']
  rw [hPeq', ← hPos] at hCS3
  exact ⟨_, hCS3⟩

end W

theorem exists_rep_f {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ v, v ≠ 0 → 0 < Bf v v)
    (U : Submodule ℝ V) (f : Module.Dual ℝ U) : ∃ ρ ∈ U, ∀ u (hu : u ∈ U), Bf u ρ = f ⟨u, hu⟩ := by
  let Br : LinearMap.BilinForm ℝ U := Bf.restrict U
  have hBr : ∀ x n : U, Br x n = Bf (x : V) (n : V) := fun x n => rfl
  have key : ∀ x : U, (∀ n : U, Br x n = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have hx0 : (x : V) ≠ 0 := fun h => hne (Subtype.ext (by simpa using h))
    have h1 := hpos (x : V) hx0
    have h2 := hx x
    rw [hBr] at h2
    linarith
  have hnd : Br.Nondegenerate :=
    ⟨key, fun n hn => key n (fun m => by rw [hBr, hsymm, ← hBr]; exact hn m)⟩
  refine ⟨((Br.toDual hnd).symm f : U), ((Br.toDual hnd).symm f).2, fun u hu => ?_⟩
  have h := LinearMap.BilinForm.apply_toDual_symm_apply (B := Br) (hB := hnd) f ⟨u, hu⟩
  rw [hsymm]
  exact h

open Classical in

theorem exists_dual {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (Δ : Finset (B →₀ ℝ)) (hli : LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ))) :
    ∃ ev : (B →₀ ℝ) → (B →₀ ℝ), (∀ l ∈ Δ, ev l ∈ Submodule.span ℝ (Set.range (fun x : Δ => (x : B →₀ ℝ)))) ∧
      ∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0 := by
  set U : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ (Set.range (fun x : Δ => (x : B →₀ ℝ))) with hU
  have hsymm : ∀ x y, HXR2Aux.Bf M x y = HXR2Aux.Bf M y x := fun x y => by
    rw [HXR2Aux.Bf_apply, HXR2Aux.Bf_apply, HXR2Aux.formP_symm]
  have hpos : ∀ v, v ≠ 0 → 0 < HXR2Aux.Bf M v v := fun v hv => by
    rw [HXR2Aux.Bf_apply]
    unfold E1.formP
    have := F26.Glue.geometricForm_pos cs v hv
    have h2 : (0 : ℝ) < F16.CoxeterMatrix.geometricForm M v v := this
    linarith
  let b0 : Module.Basis Δ ℝ U := Module.Basis.span hli
  have hiU : ∀ i ∈ Δ, i ∈ U := fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hb0 : ∀ i (hi : i ∈ Δ), (⟨i, hiU i hi⟩ : U) = b0 ⟨i, hi⟩ := fun i hi =>
    (Module.Basis.span_apply hli ⟨i, hi⟩).symm
  have hrep : ∀ l : Δ, ∃ ρ ∈ U, ∀ u (hu : u ∈ U), HXR2Aux.Bf M u ρ = b0.coord l ⟨u, hu⟩ :=
    fun l => exists_rep_f (HXR2Aux.Bf M) hsymm hpos U (b0.coord l)
  choose ρ hρU hρ using hrep
  refine ⟨fun l => if hl : l ∈ Δ then ρ ⟨l, hl⟩ else 0, ?_, ?_⟩
  · intro l hl
    simp only [dif_pos hl]
    exact hρU _
  · intro i hi l hl
    simp only [dif_pos hl]
    have h := hρ ⟨l, hl⟩ i (hiU i hi)
    rw [HXR2Aux.Bf_apply] at h
    rw [h, hb0 i hi, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hil : i = l
    · subst hil; simp
    · have : (⟨i, hi⟩ : Δ) ≠ ⟨l, hl⟩ := fun h' => hil (congrArg Subtype.val h')
      rw [if_neg this, if_neg hil]

section W2

variable {B : Type}

theorem cone_single (ev : (B →₀ ℝ) → (B →₀ ℝ)) (i y : B →₀ ℝ) :
    y ∈ HXD3Lib.cone ev {i} ↔ ∃ c : ℝ, 0 ≤ c ∧ y = c • ev i := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c i, hc i (Finset.mem_singleton_self i), by rw [Finset.sum_singleton]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun _ => c, fun _ _ => hc, by rw [Finset.sum_singleton]⟩

end W2

open Classical in

theorem pwall : T2P0.PWALL := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, hD, hrv1, hrv2, hg, hgC, -⟩ := hctx
  obtain ⟨Δ, hΔ⟩ := exists_simple (cs := cs) hcard χ e q
  obtain ⟨ev, hevU, hdual⟩ := exists_dual cs Δ hΔ.2.1
  have hdualX : ∀ P : Prop, ∀ (d1 d2 : Decidable P), @ite ℝ P d1 1 0 = @ite ℝ P d2 1 0 := by
    intro P d1 d2
    by_cases h : P <;> simp [h]
  have hΔV : ∀ δ ∈ Δ, δ ∈ R0.VQ cs q := fun δ hδ => Submodule.subset_span (hΔ.1 hδ).1
  have hUV : Submodule.span ℝ (Set.range (fun x : Δ => (x : B →₀ ℝ))) ≤ R0.VQ cs q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    exact hΔV x x.2
  have hev : ∀ i ∈ Δ, ev i ∈ R0.VQ cs q := fun i hi => hUV (hevU i hi)
  obtain ⟨ρ, hρV, hreg, hPos, hDqc⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).1 (hΔ.1 hδ)
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hp => hΔ.2.2 γ ((hPos γ).2 ⟨hγ, hp⟩)
  have hd1 : ∀ i ∈ Δ, E1.formP M i (ev i) = 1 := fun i hi => by rw [hdual i hi i hi, if_pos rfl]
  have hd0 : ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → E1.formP M i (ev l) = 0 :=
    fun i hi l hl h => by rw [hdual i hi l hl, if_neg h]
  have hDq_nn : ∀ y ∈ R2.Dq χ e q, ∀ δ ∈ Δ, 0 ≤ E1.formP M δ y :=
    fun y hy δ hδ => ((hDqc y).1 hy).2 δ (hΔ.1 hδ)
  have hgi : g⁻¹ ∈ R0B.Stab cs q := HXR5.stab_inv cs q hg
  have hginj : Function.Injective (CoxeterSystem.geometricRepresentation cs g⁻¹) := by
    intro x y h
    have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g) h
    rwa [HXR5.rep_rep_inv, HXR5.rep_rep_inv] at h2
  -- ev j on the ray of ev i: j = i
  have hsingle : ∀ i ∈ Δ, ∀ j ∈ Δ, ∀ c : ℝ, ev j = c • ev i → j = i := by
    intro i hi j hj c hc
    by_contra hne
    have h1 := hd1 j hj
    rw [hc, HXD11T.fP_smul_r, hd0 j hj i hi hne, mul_zero] at h1
    exact zero_ne_one h1
  -- every point of a chart ray lies in C(D)
  have hRC : ∀ R ∈ D3.chartRays χ e q u D, ∀ x ∈ R, x ∈ T3R.T2AB2.ConeD χ e q u D := by
    intro R hR x hx
    refine ⟨{x}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact Set.mem_sUnion.2 ⟨R, hR, hx⟩
  -- each chart ray: g⁻¹ R = cone(ev i), i ∈ Δ
  have hray : ∀ R ∈ D3.chartRays χ e q u D, ∃ i ∈ Δ,
      (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R = HXD3Lib.cone ev {i} := by
    intro R hR
    obtain ⟨y0, hy0V, hReq⟩ := HXD3Lib.fanFace_own q hR.2.1.1
    have hCeq : (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R =
        R5.FanFaceOf cs q (HXR5.signVec M (CoxeterSystem.geometricRepresentation cs g⁻¹ y0)) := by
      rw [hReq]
      exact HXD3Lib.stab_face q hgi y0
    have hy1V : CoxeterSystem.geometricRepresentation cs g⁻¹ y0 ∈ R0.VQ cs q := HXR5.stab_VQ cs q hgi hy0V
    have hy0R : y0 ∈ R := by
      rw [hReq]
      exact HXR5.self_mem cs q hy0V (fun _ _ => rfl)
    have hy1D : CoxeterSystem.geometricRepresentation cs g⁻¹ y0 ∈ R2.Dq χ e q :=
      hgC ⟨y0, hRC R hR y0 hy0R, rfl⟩
    have hface := HXD3Lib.face_cone q ρ hreg Δ hΔP hgen ev hev hd1 hd0 hy1V (hDq_nn _ hy1D)
    rw [← hCeq] at hface
    have hex : ∃ TR : Finset (B →₀ ℝ), TR ⊆ Δ ∧
        (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R = HXD3Lib.cone ev TR := by
      refine ⟨_, ?_, hface⟩
      exact Finset.filter_subset _ _
    obtain ⟨TR, hTRΔ, hTR⟩ := hex
    have hcard1 := HXD3Lib.finrank_cone Δ TR hTRΔ ev hd1 hd0
    rw [← hTR, HXD3Lib.finrank_image, hR.2.2] at hcard1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard1.symm
    exact ⟨i, hTRΔ (Finset.mem_singleton_self i), hTR⟩
  -- the index and the scale of each chosen ray vector
  have hpick : ∀ v ∈ rv, ∃ i : B →₀ ℝ, ∃ c : ℝ, i ∈ Δ ∧ 0 < c ∧
      CoxeterSystem.geometricRepresentation cs g⁻¹ v = c • ev i ∧
      ∀ R ∈ D3.chartRays χ e q u D, v ∈ R → (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R = HXD3Lib.cone ev {i} := by
    intro v hv
    obtain ⟨hv0, R0', hR0, hvR0⟩ := hrv1 v hv
    obtain ⟨i, hi, hRi⟩ := hray R0' hR0
    have hmem : CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ HXD3Lib.cone ev {i} := by
      rw [← hRi]; exact ⟨v, hvR0, rfl⟩
    obtain ⟨c, hc, hcv⟩ := (cone_single ev i _).1 hmem
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hcv
      exact hv0 (hginj (by rw [hcv, map_zero]))
    refine ⟨i, c, hi, lt_of_le_of_ne hc (Ne.symm hc0), hcv, fun R hR hvR => ?_⟩
    obtain ⟨i', hi', hRi'⟩ := hray R hR
    have hmem' : CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ HXD3Lib.cone ev {i'} := by
      rw [← hRi']; exact ⟨v, hvR, rfl⟩
    obtain ⟨c', -, hcv'⟩ := (cone_single ev i' _).1 hmem'
    have hev_eq : ev i = (c' / c) • ev i' := by
      have h3 : c • ev i = c' • ev i' := by rw [← hcv, ← hcv']
      rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hsingle i' hi' i hi _ hev_eq]
    exact hRi'
  choose! idx sc hidx using hpick
  have hinj : ∀ v ∈ rv, ∀ v' ∈ rv, idx v' = idx v → v' = v := by
    intro v hv v' hv' h
    obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
    obtain ⟨-, R', hR', hvR'⟩ := hrv1 v' hv'
    have h1 := (hidx v hv).2.2.2 R hR hvR
    have h2 := (hidx v' hv').2.2.2 R' hR' hvR'
    rw [h] at h2
    have hRR : R' = R := (Set.image_injective.2 hginj) (h2.trans h1.symm)
    obtain ⟨w0, -, huniq⟩ := hrv2 R hR
    have e1 := huniq v ⟨hv, hvR⟩
    have e2 := huniq v' ⟨hv', hRR ▸ hvR'⟩
    rw [e1, e2]
  set T : Finset (B →₀ ℝ) := rv.image idx with hTdef
  have hTΔ : T ⊆ Δ := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    exact (hidx v hv).1
  refine ⟨Δ, ev, T, hΔ, hev, fun i hi l hl => (hdual i hi l hl).trans (hdualX _ _ _), hTΔ, ?_, idx, sc, fun v hv => ⟨Finset.mem_image_of_mem idx hv, (hidx v hv).2.1,
    (hidx v hv).2.2.1, fun v' hv' h => hinj v hv v' hv' h⟩⟩
  ext y
  constructor
  · rintro ⟨y', ⟨s, k, hs, hk, rfl⟩, rfl⟩
    -- each x ∈ s is on a chart ray R; g⁻¹ x is a multiple of ev (idx v_R)
    have hx : ∀ x ∈ s, ∃ j : B →₀ ℝ, ∃ c : ℝ, j ∈ T ∧ 0 ≤ c ∧
        CoxeterSystem.geometricRepresentation cs g⁻¹ x = c • ev j := by
      intro x hxs
      obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hs hxs)
      obtain ⟨v, ⟨hv, hvR⟩, -⟩ := hrv2 R hR
      have h1 := (hidx v hv).2.2.2 R hR hvR
      have hmem : CoxeterSystem.geometricRepresentation cs g⁻¹ x ∈ HXD3Lib.cone ev {idx v} := by
        rw [← h1]; exact ⟨x, hxR, rfl⟩
      obtain ⟨c, hc, hcx⟩ := (cone_single ev (idx v) _).1 hmem
      exact ⟨idx v, c, Finset.mem_image_of_mem idx hv, hc, hcx⟩
    choose! jx cx hjx using hx
    refine ⟨fun i => ∑ x ∈ s.filter (fun x => jx x = i), k x * cx x, fun i _ =>
      Finset.sum_nonneg (fun x hx' => mul_nonneg (hk x (Finset.mem_filter.1 hx').1)
        (hjx x (Finset.mem_filter.1 hx').1).2.1), ?_⟩
    rw [map_sum]
    have h1 : ∀ x ∈ s, CoxeterSystem.geometricRepresentation cs g⁻¹ (k x • x) = (k x * cx x) • ev (jx x) := by
      intro x hxs
      rw [map_smul, (hjx x hxs).2.2, smul_smul]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := jx) (t := T) (fun x hxs => (hjx x hxs).1)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun x hx' => ?_)
    rw [(Finset.mem_filter.1 hx').2]
  · rintro ⟨t, ht, rfl⟩
    have hinjOn : Set.InjOn idx (rv : Set (B →₀ ℝ)) := fun a ha b hb h => hinj b hb a ha h
    rw [hTdef, Finset.sum_image hinjOn]
    have hevv : ∀ v ∈ rv, ev (idx v) = (sc v)⁻¹ • CoxeterSystem.geometricRepresentation cs g⁻¹ v := by
      intro v hv
      rw [(hidx v hv).2.2.1, smul_smul, inv_mul_cancel₀ (hidx v hv).2.1.ne', one_smul]
    refine ⟨∑ v ∈ rv, (t (idx v) * (sc v)⁻¹) • v, ⟨rv, fun v => t (idx v) * (sc v)⁻¹, ?_, ?_, rfl⟩, ?_⟩
    · intro v hv
      obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
      exact Set.mem_sUnion.2 ⟨R, hR, hvR⟩
    · intro v hv
      exact mul_nonneg (ht _ (Finset.mem_image_of_mem idx hv)) (inv_nonneg.2 (hidx v hv).2.1.le)
    · rw [map_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [map_smul, hevv v hv, smul_smul]

end T2PWL

theorem T2PWL.unit_of2 (hS4 : S4.UNIT_S4) (hCOV : T2P.PCOV) (hCE : T2P.PCELLX) : T3R.T2AB2.UNIT_T2AB2 :=
  T2PA.unit_of hS4 T2PWL.pwall hCOV hCE

namespace T2PCV

open F26 BASEPT T2P

section G

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the face of the fan at a point of a face `C` of the fan lies in `C`. -/
theorem faceAt_sub (q : B →₀ ℝ) {C : Set (B →₀ ℝ)} (hC : R5.IsFanFace cs q C) {y : B →₀ ℝ} (hy : y ∈ C) :
    R6.FaceAt cs q y ⊆ C := by
  obtain ⟨σ, -, rfl⟩ := hC
  rintro z ⟨hzV, hz⟩
  refine ⟨hzV, fun γ hγ => ?_⟩
  obtain ⟨h0, hp, hn⟩ := hy.2 γ hγ
  obtain ⟨z0, zp, zn⟩ := hz γ hγ
  rcases lt_trichotomy (E1.formP M γ y) 0 with hl | he | hg
  · have hz' := zn (sign_neg hl)
    exact ⟨fun h => absurd (h0 h) hl.ne, fun h => absurd (hp h) (not_le.2 hl), fun _ => hz'⟩
  · have hs : SignType.sign (E1.formP M γ y) = 0 := by rw [he, sign_zero]
    have hz' := z0 hs
    exact ⟨fun _ => hz', fun _ => hz'.ge, fun _ => hz'.le⟩
  · have hz' := zp (sign_pos hg)
    exact ⟨fun h => absurd (h0 h) hg.ne', fun _ => hz', fun h => absurd (hn h) (not_le.2 hg)⟩

open Classical in

theorem relint_cell {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (χ : Bicolouring cs) (e : Bool) (c : Finset E)
    (S : Finset (B →₀ ℝ)) (g' : W) (hfr : R0.IsFree χ e S)
    (him : c.image (fun x : E => (x : B →₀ ℝ)) =
      (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)))
    (y : E) (hyc : y ∈ RelInt c) : (y : B →₀ ℝ) ∈ R6.CellInt χ e g' S := by
  obtain ⟨k, hk, hyk⟩ := hyc
  refine ⟨fun o => if h : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈ E then k ⟨_, h⟩ else 0,
    fun o ho => ?_, ?_⟩
  · obtain ⟨x, hx, hxe⟩ := T2PC.atom_vec c _ _ him o ho
    have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈ E := by rw [← hxe]; exact x.2
    dsimp only
    rw [dif_pos hmem]
    have hxx : (⟨_, hmem⟩ : E) = x := Subtype.ext hxe.symm
    rw [hxx]
    exact hk x hx
  · rw [hyk, T2PC.sum_conv c _ _ (T2PC.gmo_inj χ e hfr g') him k]

open Classical in
/-- a point of `E` in the open cell is in the relative interior of the cell `c`. -/
theorem cell_relint {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (χ : Bicolouring cs) (e : Bool) (c : Finset E)
    (S : Finset (B →₀ ℝ)) (g' : W) (hfr : R0.IsFree χ e S)
    (him : c.image (fun x : E => (x : B →₀ ℝ)) =
      (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)))
    (y : E) (hy : (y : B →₀ ℝ) ∈ R6.CellInt χ e g' S) : y ∈ RelInt c := by
  obtain ⟨kf, hk, hyk⟩ := hy
  let k : E → ℝ := fun x => if h : ∃ o ∈ R3.atoms χ e S,
      CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) = (x : B →₀ ℝ) then kf (Classical.choose h) else 0
  refine ⟨k, fun x hx => ?_, ?_⟩
  · obtain ⟨o, ho, hGo⟩ := T2PC.vec_atom c _ _ him x hx
    have h : ∃ o ∈ R3.atoms χ e S, CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) = (x : B →₀ ℝ) :=
      ⟨o, ho, hGo⟩
    simp only [k, dif_pos h]
    exact hk _ (Classical.choose_spec h).1
  · apply Subtype.ext
    rw [T2PC.sum_conv c _ _ (T2PC.gmo_inj χ e hfr g') him k, hyk]
    refine Finset.sum_congr rfl (fun o ho => ?_)
    obtain ⟨x, hx, hxe⟩ := T2PC.atom_vec c _ _ him o ho
    have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈ E := by rw [← hxe]; exact x.2
    rw [dif_pos hmem]
    have h : ∃ o' ∈ R3.atoms χ e S, CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o') =
        ((⟨_, hmem⟩ : E) : B →₀ ℝ) := ⟨o, ho, rfl⟩
    have hch := Classical.choose_spec h
    have heq : Classical.choose h = o := T2PC.gmo_inj χ e hfr g' _ hch.1 o ho hch.2
    simp only [k, dif_pos h, heq]

end G

/-- the open cell of a free face realised at `g'` with its cell in `C`, meeting `X`: the face is new and the open cell
lies in `X`. -/
theorem cell_core : ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∀ (S0 : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S0 → g' ∈ R0B.Stab cs q → R0B.IsRealised χ e u g' S0 →
    R6.Cell χ e g' S0 ⊆ T3R.T2AB2.ConeD χ e q u D → ∀ y1 ∈ R6.CellInt χ e g' S0, y1 ∈ Xc χ e q u D y₀ →
    R7.IsNew χ e q S0 ∧ R6.CellInt χ e g' S0 ⊆ Xc χ e q u D y₀ := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx S0 g' hfree hg' hreal hcellC y1 hy1 hy1X
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq

  have hatEq : ∀ z ∈ T3R.T2AB2.ConeD χ e q u D, ∀ w, R6.IsHat χ e q z w →
      w = CoxeterSystem.geometricRepresentation cs g⁻¹ z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : CoxeterSystem.geometricRepresentation cs g⁻¹ z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w := by
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hCI : ∀ y ∈ R6.CellInt χ e g' S0, y ∈ T3R.T2AB2.ConeD χ e q u D := by
    rintro y ⟨k, hk, hyk⟩
    exact hcellC ⟨k, fun o ho => (hk o ho).le, hyk⟩
  obtain ⟨hhat1, -, hcar1, -, -, -⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S0 hfree g' hg' hreal y1 hy1
  obtain ⟨-, w, S, hw, hS, hnS⟩ := hy1X.1
  have e1 := hatEq y1 (hCI y1 hy1) w hw
  have e2 := hatEq y1 (hCI y1 hy1) _ hhat1
  rw [e1] at hS
  rw [e2] at hcar1
  have hSS : S = S0 := HXR7.carriers_eq χ e hS hcar1
  have hnew : R7.IsNew χ e q S0 := hSS ▸ hnS
  have hall : ∀ z ∈ R6.CellInt χ e g' S0, z ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    intro z hz
    obtain ⟨hhatz, -, hcarz, -, -, -⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S0 hfree g' hg' hreal z hz
    exact ⟨hCI z hz, _, S0, hhatz, hcarz, hnew⟩
  refine ⟨hnew, fun y' hy' => ⟨hall y' hy', ?_⟩⟩
  have hconv : Convex ℝ (R6.CellInt χ e g' S0) := by
    rintro x ⟨k1, hk1, rfl⟩ y ⟨k2, hk2, rfl⟩ a b ha hb hab
    refine ⟨fun o => a * k1 o + b * k2 o, fun o ho => ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hk1 o ho)) (mul_nonneg hb (hk2 o ho).le)
      · have hb' : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hk1 o ho).le) (mul_pos hb' (hk2 o ho))
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun o _ => by simp only [smul_smul, add_smul])
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := Finsupp.lcoeFun
  have hconvI : Convex ℝ (L '' R6.CellInt χ e g' S0) := hconv.linear_image L
  have hsub : L '' R6.CellInt χ e g' S0 ⊆
      (fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hall z hz, rfl⟩
  have h1 := hconvI.isPreconnected.subset_connectedComponentIn ⟨y1, hy1, rfl⟩ hsub
  have h2 := h1 ⟨y', hy', rfl⟩
  rw [connectedComponentIn_eq hy1X.2]
  exact h2

theorem pcov : PCOV := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  classical
  have hXS := T2PX.pxs_of (T2PW.pws_of (T2PA.prvli_of_pwall T2PWL.pwall)) B W M cs χ e q u Db D rv g y₀ hctx Y hY
    Ws Ds Ls K hch
  have hcore := cell_core B W M cs χ e q u Db D rv g y₀ hctx
  have hK := hch.2.2.2
  have toX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), y ∈ Xset Ws Ls →
      (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ := fun y hy => hXS ▸ ⟨y, hy, rfl⟩
  have ofX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ →
      y ∈ Xset Ws Ls := by
    intro y hy
    rw [← hXS] at hy
    obtain ⟨y', hy', he⟩ := hy
    rwa [← Subtype.ext he]
  constructor
  · rintro c hc ⟨y1, hy1c, hy1X⟩ y hy
    obtain ⟨S0, g', hfree, hg', hreal, hcellC, himg0⟩ := (hK c).1 hc
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S0).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    have h1 := relint_cell χ e c S0 g' hfree himg y1 hy1c
    exact ofX y ((hcore S0 g' hfree hg' hreal hcellC _ h1 (toX y1 hy1X)).2
      (relint_cell χ e c S0 g' hfree himg y hy))
  · intro y hy
    have hyX := toX y hy
    obtain ⟨-, v, S, hhat, hcar, -⟩ := hyX.1
    have hCH := T2PH.pch_of_pff (T2PFF.pff_of_pwall T2PWL.pwall)
    obtain ⟨hfreeS, hrealS, hyint⟩ :=
      T2PL.plast_of_pch hCH B W M cs χ e q u Db D rv g y₀ hctx _ hyX v S hhat hcar
    have hFF := T2PFF.pff_of_pwall T2PWL.pwall B W M cs χ e q u Db D rv g y₀ hctx
    obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, -, -⟩ := hctx
    obtain ⟨-, -, -, -, hcellF, -⟩ :=
      R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S hfreeS g hg hrealS _ hyint
    have hcellC : R6.Cell χ e g S ⊆ T3R.T2AB2.ConeD χ e q u D := hcellF.trans (faceAt_sub q hFF hyX.1.1)
    have hAE : ∀ x ∈ (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)),
        x ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := by
      intro x hx
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
      apply Submodule.subset_span
      apply hcellC
      refine ⟨fun o' => if o' = o then 1 else 0, fun o' _ => ?_, ?_⟩
      · show (0 : ℝ) ≤ if o' = o then 1 else 0
        split_ifs <;> norm_num
      · simp [ho]
    let c : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) :=
      ((R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o))).subtype
        (fun x => x ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)) := by
      have h := Finset.subtype_map_of_mem hAE
      rw [Finset.map_eq_image] at h
      exact h
    exact ⟨c, (hK c).2 ⟨S, g, hfreeS, hg, hrealS, hcellC, himg⟩, cell_relint χ e c S g hfreeS himg y hyint⟩

theorem pcellx : PCELLX := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch c
  classical
  have hXS := T2PX.pxs_of (T2PW.pws_of (T2PA.prvli_of_pwall T2PWL.pwall)) B W M cs χ e q u Db D rv g y₀ hctx Y hY
    Ws Ds Ls K hch
  have hcore := cell_core B W M cs χ e q u Db D rv g y₀ hctx
  have hK := hch.2.2.2
  have toX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), y ∈ Xset Ws Ls →
      (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ := fun y hy => hXS ▸ ⟨y, hy, rfl⟩
  have ofX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ →
      y ∈ Xset Ws Ls := by
    intro y hy
    rw [← hXS] at hy
    obtain ⟨y', hy', he⟩ := hy
    rwa [← Subtype.ext he]
  constructor
  · rintro ⟨hc, hsub⟩
    obtain ⟨S0, g', hcell⟩ := (hK c).1 hc
    obtain ⟨hfree, hg', hreal, hcellC, himg0⟩ := hcell
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S0).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    have hy : (∑ x ∈ c, (fun _ => (1 : ℝ)) x • x) ∈ RelInt c := ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
    have hyX := toX _ (hsub hy)
    have hyC := relint_cell χ e c S0 g' hfree himg _ hy
    exact ⟨S0, g', ⟨hfree, hg', hreal, hcellC, himg0⟩, (hcore S0 g' hfree hg' hreal hcellC _ hyC hyX).1,
      ⟨_, hyC, hyX⟩⟩
  · rintro ⟨S0, g', hcell, -, y1, hy1c, hy1X⟩
    have hcK : c ∈ K := (hK c).2 ⟨S0, g', hcell⟩
    obtain ⟨hfree, hg', hreal, hcellC, himg0⟩ := hcell
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S0).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    exact ⟨hcK, fun y hy => ofX y ((hcore S0 g' hfree hg' hreal hcellC y1 hy1c hy1X).2
      (relint_cell χ e c S0 g' hfree himg y hy))⟩

end T2PCV

theorem T2PCV.unit_of_S4 (hS4 : S4.UNIT_S4) : T3R.T2AB2.UNIT_T2AB2 :=
  T2PA.unit_of hS4 T2PWL.pwall T2PCV.pcov T2PCV.pcellx

theorem T2AB2P.unitProof_T2AB2_of_S4 (hS4 : S4.UNIT_S4) : T3R.T2AB2.UNIT_T2AB2 :=
  T2PCV.unit_of_S4 hS4

theorem T2AB2.unitProof_T2AB2 : T3R.T2AB2.UNIT_T2AB2 := by
  exact T2AB2P.unitProof_T2AB2_of_S4 S4.unitProof_S4
