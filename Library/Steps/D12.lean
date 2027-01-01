/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D3
public import Library.Steps.R7
public import Library.Steps.D1
public import Library.Steps.D4
public import Library.Steps.D7
public import Library.Steps.D8
public import Library.Steps.D9
public import Library.Steps.D11

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D12

open F26

/-- every finite irreducible Coxeter system of rank `n ≥ 2` (`1 < Fintype.card B`), every
colouring `χ`, both orders `e` (`J` = the class `e`: `i ∈ J` iff `χ.colour i = e`), every `q` with `(α_j, q) = 0` for `j ∈ J`
(`q = 0` allowed), every elliptic `u ∈ G = Stab(q)`, `L = Fix(-u)`.  Let `C` (the paper's `B`) be a chart cone that holds a
new realised cell in its relative interior: for
`C = {0}` the face is the empty one, whose newness says `q ∈ C_0`. `K = I`. -/
def UNIT_D12 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    -- the chart cone `C` (the paper's `B`) and its new realised cell
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C →
    ∀ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S → R7.IsNew χ e q S →
    g' ∈ R0B.Stab cs q → R0B.IsRealised χ e u g' S →
    (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) →
    -- the chamber `D` of `L` with `C ⊆ D`
    ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D → C ⊆ D →
    ((D3.chartRays χ e q u D).ncard : ℚ) = D2.rK χ e Set.univ u

end D12

namespace D12S

open F26

section Defs

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

open Classical in

noncomputable def D0 (χ : Bicolouring cs) (e : Bool) (Δ : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  if χ.order % 2 = 1 then ∅ else Δ.filter (fun i => W4B.IsLayer χ e (-i) (χ.order / 2))

noncomputable def starF (cs : CoxeterSystem M W) (wq : W) (i : B →₀ ℝ) : B →₀ ℝ :=
  -(CoxeterSystem.geometricRepresentation cs wq i)

open Classical in
/-- `σ(i) = -1` for `i ∈ Δ₀`, `σ(i) = 1` otherwise. -/
noncomputable def sgn (Δ₀ : Finset (B →₀ ℝ)) (i : B →₀ ℝ) : ℤ := if i ∈ Δ₀ then -1 else 1

/-- The cone on the `e_i`, `i ∈ T`. -/
def coneT (ev : (B →₀ ℝ) → (B →₀ ℝ)) (T : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ c i) ∧ x = ∑ i ∈ T, c i • ev i}

/-- joined iff different with form value `≠ 0`. -/
def compZ (M : CoxeterMatrix B) (Z : Finset (B →₀ ℝ)) (i : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {l | ∃ (hi : i ∈ (↑Z : Set (B →₀ ℝ))) (hl : l ∈ (↑Z : Set (B →₀ ℝ))),
    (D2.rootGraph M (↑Z : Set (B →₀ ℝ))).Reachable ⟨i, hi⟩ ⟨l, hl⟩}

/-- `i` is the branch node of a component `Y` of the diagram of `Z` with `Y^* = Y` and `*` the identity on `Y`, and the
three arms of `i` in `Y` have an odd number of nodes each. -/
def OddB (cs : CoxeterSystem M W) (wq : W) (Z : Finset (B →₀ ℝ)) (i : B →₀ ℝ) : Prop :=
  ∃ hi : i ∈ compZ M Z i, (∀ l ∈ compZ M Z i, starF cs wq l = l) ∧
    D2.IsBranch (D2.rootGraph M (compZ M Z i)) ⟨i, hi⟩ ∧
    Nat.card (D2.Arm (D2.rootGraph M (compZ M Z i)) ⟨i, hi⟩) = 3 ∧
    ∀ A : D2.Arm (D2.rootGraph M (compZ M Z i)) ⟨i, hi⟩, Odd A.supp.ncard

/-- The diagram of `W` has a branch node in `J`. -/
def BJ (χ : Bicolouring cs) (e : Bool) : Prop := ∃ b : B, D1.IsBranch M b ∧ χ.colour b = e

end Defs

def Ctx (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) : Prop :=
  IsIrreducible M ∧ 1 < Fintype.card B ∧ R0.IsBlockVec χ e q ∧ R0B.IsElliptic cs q u ∧ R6.IsChartCone χ e q u C ∧
    R0.IsFree χ e S ∧ R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u g' S ∧
    (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) ∧ D3.IsLChamber cs q u D ∧ C ⊆ D

open Classical in
/-- The situation of the paper's proof: -/
def Sit (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ) : Prop :=
  Ctx B W M cs χ e q u C S g' D ∧ S4.IsSimpleOfDq χ e q Δ ∧ (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) ∧ D3.IsLongestG χ e q wq ∧
    g ∈ R0B.Stab cs q ∧ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D ⊆ R2.Dq χ e q ∧
    T ⊆ Δ ∧ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D = coneT ev T ∧ (∀ i ∈ T, starF cs wq i = i) ∧
    y ∈ R6.CellInt χ e g' S ∧ R6.IsHat χ e q y v

open Classical in
/-- the data of the proof exist: `Δ`, `e_i`, `w_q`, `g ∈ G` with `g⁻¹ D ⊆ D_q`, and a point `y` of the
relative interior of the cell with its hat `v`. -/
def P0Setup : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)), Ctx B W M cs χ e q u C S g' D →
    ∃ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W),
      S4.IsSimpleOfDq χ e q Δ ∧ (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
      (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) ∧ D3.IsLongestG χ e q wq ∧
      g ∈ R0B.Stab cs q ∧ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D ⊆ R2.Dq χ e q ∧
      ∃ y ∈ R6.CellInt χ e g' S, ∃ v : B →₀ ℝ, R6.IsHat χ e q y v

open Classical in
/-- `|J| - |J'| = tr(-c_J) = -dim Fix(u) + Σ_{i ∈ Δ, i^* = i} σ(i)`. -/
def P1Trace : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)),
    S4.IsSimpleOfDq χ e q Δ → (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) →
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) →
    ∀ wq : W, D3.IsLongestG χ e q wq →
    (({j | j ∈ (Set.univ : Set B) ∧ χ.colour j = e}.ncard : ℤ) -
        ({j | j ∈ (Set.univ : Set B) ∧ χ.colour j ≠ e}.ncard : ℤ)) =
      -(Module.finrank ℝ (D2.fixK cs Set.univ u 1) : ℤ) +
        ∑ i ∈ Δ.filter (fun i => starF cs wq i = i), sgn (D0 χ e Δ) i

/-- `dim Fix(-u)` is the dimension of `L = Fix(-u)`. -/
def P2Fix : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] (cs : CoxeterSystem M W) (u : W),
    Module.finrank ℝ (D2.fixK cs Set.univ u (-1)) = Module.finrank ℝ (Submodule.span ℝ (R0B.Lfix cs u))

/-- `corr_J(u) = corr_J(u^g)`. -/
def P2Conj : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (w g : W),
    D2.corrK χ e Set.univ w = D2.corrK χ e Set.univ (R0B.conj w g)

open Classical in
/-- per component `Y` of the diagram of `Z`, the sum of `σ` over its `*`-fixed nodes is `0`, or `-2 σ(b_Y)` when
`*` is the identity on `Y` and `Y` has a branch node `b_Y` with three odd arms (Lemmas 11.3 (e), 11.4 (b), 11.7 (b), 11.8). -/
def P3Comp : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∑ i ∈ (Δ \ T).filter (fun i => starF cs wq i = i), sgn (D0 χ e Δ) i =
      -2 * ∑ i ∈ (Δ \ T).filter (fun i => OddB cs wq (Δ \ T) i), sgn (D0 χ e Δ) i

open Classical in
/-- the odd branch components of `u^g` are the `Φ_Y` of the components `Y` of the diagram of `Z` with
`*` the identity on `Y`, a branch node and three odd arms (Lemmas 11.3 (e), 11.9, simple transitivity); one term `∓ 2` each. -/
def P4Odd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    D2.corrK χ e Set.univ (R0B.conj u g) =
      ∑ _i ∈ (Δ \ T).filter (fun i => OddB cs wq (Δ \ T) i), (if BJ χ e then (-2 : ℤ) else 2)

open Classical in
/-- at the branch node `b_Y` of such a component, `-2 σ(b_Y)` is the term of `corr_J` (Lemma 11.11). -/
def P5Sign : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i ∈ Δ \ T, OddB cs wq (Δ \ T) i → -2 * sgn (D0 χ e Δ) i = (if BJ χ e then (-2 : ℤ) else 2)

open Classical in
/-- `Σ_{i ∈ T} σ(i) = 2 |T \ Δ₀| - |T|`. -/
theorem sum_sgn {B : Type} (Δ₀ T : Finset (B →₀ ℝ)) :
    ∑ i ∈ T, sgn Δ₀ i = 2 * ((T \ Δ₀).card : ℤ) - (T.card : ℤ) := by
  have h1 : ∑ i ∈ T, sgn Δ₀ i = ((T.filter (fun i => i ∉ Δ₀)).card : ℤ) - ((T.filter (fun i => i ∈ Δ₀)).card : ℤ) := by
    unfold sgn
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, mul_neg, mul_one, nsmul_eq_mul]
    ring
  have h2 := Finset.card_filter_add_card_filter_not (s := T) (fun i => i ∈ Δ₀)
  have h3 : T.filter (fun i => i ∉ Δ₀) = T \ Δ₀ := by
    ext x; simp [Finset.mem_sdiff]
  rw [h1, h3]
  rw [h3] at h2
  omega

open Classical in
/-- the pieces imply Theorem 11.12. -/
theorem assembly (h0 : P0Setup) (h1 : P1Trace) (h2 : P2Fix) (h2c : P2Conj) (h3 : P3Comp) (h4 : P4Odd)
    (h5 : P5Sign) : D12.UNIT_D12 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu C hC S g' hfree hnew hg' hreal hface D hD hCD
  have hctx : Ctx B W M cs χ e q u C S g' D := ⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩
  obtain ⟨Δ, ev, wq, g, hΔ, hev, hdual, hwq, hg, hgD, y, hy, v, hv⟩ := h0 B W M cs χ e q u C S g' D hctx
  obtain ⟨-, -, -, -, -, -, h45⟩ := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  obtain ⟨T, hTΔ, hTcone, hTstar, hTcard, hrays, -⟩ := h45 D hD g hg hgD
  have hsit : Sit B W M cs χ e q u C S g' D Δ ev wq g T y v :=
    ⟨hctx, hΔ, hev, hdual, hwq, hg, hgD, hTΔ, hTcone, hTstar, hy, hv⟩
  have hrays' : (D3.chartRays χ e q u D).ncard = (T \ D0 χ e Δ).card := hrays
  -- step (a)
  have eA := h1 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  -- step (b)
  have eB : Module.finrank ℝ (D2.fixK cs Set.univ u (-1)) = T.card := by rw [h2 B W M cs u, hTcard]
  have eΔ : ∑ i ∈ Δ.filter (fun i => starF cs wq i = i), sgn (D0 χ e Δ) i =
      ∑ i ∈ T, sgn (D0 χ e Δ) i + ∑ i ∈ (Δ \ T).filter (fun i => starF cs wq i = i), sgn (D0 χ e Δ) i := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sdiff hTΔ, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (show starF cs wq i = i from hTstar i hi)]
  have eT := sum_sgn (D0 χ e Δ) T
  -- steps (c), (d), (e)
  have eC := h3 B W M cs χ e q u C S g' D Δ ev wq g T y v hsit
  have eD := h4 B W M cs χ e q u C S g' D Δ ev wq g T y v hsit
  have eE := h5 B W M cs χ e q u C S g' D Δ ev wq g T y v hsit
  have ecorr : D2.corrK χ e Set.univ u =
      ∑ i ∈ (Δ \ T).filter (fun i => starF cs wq i = i), sgn (D0 χ e Δ) i := by
    rw [h2c B W M cs hirr χ e u g, eD, eC, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    exact (eE i hi.1 hi.2).symm
  unfold D2.rK
  rw [hrays', eB]
  have eA' : ((({j | j ∈ (Set.univ : Set B) ∧ χ.colour j = e}.ncard : ℤ) : ℚ) -
      (({j | j ∈ (Set.univ : Set B) ∧ χ.colour j ≠ e}.ncard : ℤ) : ℚ)) =
      -((Module.finrank ℝ (D2.fixK cs Set.univ u 1) : ℤ) : ℚ) +
        ((∑ i ∈ Δ.filter (fun i => starF cs wq i = i), sgn (D0 χ e Δ) i : ℤ) : ℚ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) eA
  rw [eΔ, eT] at eA'
  rw [ecorr]
  push_cast at eA' ⊢
  linarith

theorem unit_of_pieces (h0 : P0Setup) (h1 : P1Trace) (h2 : P2Fix) (h2c : P2Conj) (h3 : P3Comp) (h4 : P4Odd)
    (h5 : P5Sign) : D12.UNIT_D12 :=
  assembly h0 h1 h2 h2c h3 h4 h5

end D12S

namespace D12S

open F26

section P0

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The reflection in a root of `Φ_q` is an element of `G`. -/
theorem refl_elem {q γ : B →₀ ℝ} (hγ : γ ∈ R0.PhiQ cs q) :
    ∃ τ ∈ R0B.Stab cs q, ∀ v, CoxeterSystem.geometricRepresentation cs τ v = v - E1.formP M γ v • γ := by
  obtain ⟨τ, hτ, hτv⟩ := HXD3Lib.listProd_elem (cs := cs) q [γ] (by simpa using hγ)
  refine ⟨τ, hτ, fun v => ?_⟩
  rw [hτv]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact HXD3Lib.refl_apply_root hγ.1 v

/-- every `y ∈ V_q` has a point `g y` (`g ∈ G`) in `D_q` (take `g` with `(g y, ρ)` largest). -/
theorem hat_exists (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {y : B →₀ ℝ} (hy : y ∈ R0.VQ cs q) :
    ∃ g ∈ R0B.Stab cs q, CoxeterSystem.geometricRepresentation cs g y ∈ R2.Dq χ e q := by
  obtain ⟨ρ, -, -, hPos, hDq⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hfin : (R0B.Stab cs q).Finite := Set.toFinite _
  have hne : (R0B.Stab cs q).Nonempty := ⟨1, HXD3Lib.rep_one' q⟩
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image _
    (fun g => E1.formP M (CoxeterSystem.geometricRepresentation cs g y) ρ) hfin hne
  refine ⟨g, hg, (hDq _).mpr ⟨HXR5.stab_VQ cs q hg hy, fun γ hγ => ?_⟩⟩
  by_contra hneg
  push_neg at hneg
  obtain ⟨hγQ, hγρ⟩ := (hPos γ).mp hγ
  obtain ⟨τ, hτ, hτv⟩ := refl_elem hγQ
  have h1 := hmax (τ * g) (HXR4Aux.stab_mul hτ hg)
  have key : E1.formP M (CoxeterSystem.geometricRepresentation cs τ (CoxeterSystem.geometricRepresentation cs g y)) ρ =
      E1.formP M (CoxeterSystem.geometricRepresentation cs g y) ρ -
        E1.formP M γ (CoxeterSystem.geometricRepresentation cs g y) * E1.formP M γ ρ := by
    rw [hτv, HXR5.fP_symm, HXR5.fP_sub, HXR5.fP_smul, HXR5.fP_symm ρ, HXR5.fP_symm ρ γ]
  rw [HXR5.rep_mul, key] at h1
  nlinarith [mul_neg_of_neg_of_pos hneg hγρ]

/-- The longest element `w_q` of `G` exists (the element of `G` that brings `-ρ` into `D_q`, inverted). -/
theorem wq_exists (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) : ∃ wq : W, D3.IsLongestG χ e q wq := by
  obtain ⟨ρ, hρV, hreg, hPos, hDq⟩ := HXD3Items.R2a hirr hcard χ e hq
  obtain ⟨g, hg, hgD⟩ := hat_exists hirr hcard χ e hq (Submodule.neg_mem _ hρV)
  have hgD' := ((hDq _).mp hgD).2
  refine ⟨g⁻¹, HXR4Aux.stab_inv hg, fun γ hγ => ?_⟩
  obtain ⟨hγQ, -⟩ := (hPos γ).mp hγ
  have hγ'Q : CoxeterSystem.geometricRepresentation cs g⁻¹ γ ∈ R0.PhiQ cs q :=
    HXR5.stab_PhiQ cs q (HXR4Aux.stab_inv hg) hγQ
  have h1 : E1.formP M γ (CoxeterSystem.geometricRepresentation cs g (-ρ)) =
      -E1.formP M (CoxeterSystem.geometricRepresentation cs g⁻¹ γ) ρ := by
    rw [← HXR5.fP_rep cs g⁻¹, HXR5.rep_inv_rep, HXR5.fP_neg]
  have h2 := hgD' γ hγ
  rw [h1] at h2
  have h3 := hreg _ hγ'Q
  refine (hPos _).mpr ⟨HXR6.neg_phiq hγ'Q, ?_⟩
  rw [HXR2Aux.formP_neg_left]
  rcases lt_or_gt_of_ne h3 with h | h
  · linarith
  · linarith

/-- For a chamber `D` of `L`: some `g ∈ G` has `g⁻¹ D ⊆ D_q` (take `g⁻¹ y ∈ D_q` for a point `y` of `D` with the
sign vector of `D`). -/
theorem gD_exists (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {u : W} (hu : R0B.IsElliptic cs q u) {D : Set (B →₀ ℝ)}
    (hD : D3.IsLChamber cs q u D) :
    ∃ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D ⊆ R2.Dq χ e q := by
  obtain ⟨ρ, -, -, hPos, hDq⟩ := HXD3Items.R2a hirr hcard χ e hq
  obtain ⟨⟨τ, ⟨y, hyL, hysign⟩, hDτ⟩, -⟩ := hD
  obtain ⟨g0, hg0, hg0y⟩ := hat_exists hirr hcard χ e hq (HXR5.Lfix_sub_VQ cs q hu hyL)
  refine ⟨g0⁻¹, HXR4Aux.stab_inv hg0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hDτ] at hz
  have hz' : z ∈ R0B.Lfix cs u ∧ ∀ γ ∈ R0.PhiQ cs q, ¬ (∀ z' ∈ R0B.Lfix cs u, E1.formP M γ z' = 0) →
      (τ γ = 0 → E1.formP M γ z = 0) ∧ (τ γ = 1 → 0 ≤ E1.formP M γ z) ∧ (τ γ = -1 → E1.formP M γ z ≤ 0) := hz
  rw [inv_inv]
  refine (hDq _).mpr ⟨HXR5.stab_VQ cs q hg0 (HXR5.Lfix_sub_VQ cs q hu hz'.1), fun γ hγ => ?_⟩
  obtain ⟨hγQ, -⟩ := (hPos γ).mp hγ
  have hγ'Q : CoxeterSystem.geometricRepresentation cs g0⁻¹ γ ∈ R0.PhiQ cs q :=
    HXR5.stab_PhiQ cs q (HXR4Aux.stab_inv hg0) hγQ
  have hx : ∀ x, E1.formP M γ (CoxeterSystem.geometricRepresentation cs g0 x) =
      E1.formP M (CoxeterSystem.geometricRepresentation cs g0⁻¹ γ) x := by
    intro x; rw [← HXR5.fP_rep cs g0⁻¹, HXR5.rep_inv_rep]
  rw [hx]
  have hyp : 0 ≤ E1.formP M (CoxeterSystem.geometricRepresentation cs g0⁻¹ γ) y := by
    rw [← hx]; exact ((hDq _).mp hg0y).2 γ hγ
  by_cases hL : ∀ z' ∈ R0B.Lfix cs u, E1.formP M (CoxeterSystem.geometricRepresentation cs g0⁻¹ γ) z' = 0
  · rw [hL z hz'.1]
  · have hs := hysign _ hγ'Q hL
    rcases HXR5.sign_fP_nonneg hs hyp with h0 | h1
    · rw [(hz'.2 _ hγ'Q hL).1 h0]
    · exact (hz'.2 _ hγ'Q hL).2.1 h1

/-- `λ x = μ y + Σ_T c δ` with `x ≠ y` in `T`, `λ, μ > 0`, `c ≥ 0`, is impossible for a generating set `T` none of whose
elements is a nonnegative combination of the others, all on the positive side of `ρ`. -/
theorem no_rel [DecidableEq (B →₀ ℝ)] (T : Finset (B →₀ ℝ)) (ρ : B →₀ ℝ) (hTρ : ∀ δ ∈ T, 0 < E1.formP M δ ρ)
    (hnot : ∀ β ∈ T, ¬ ∃ k : (B →₀ ℝ) → ℝ, (∀ δ ∈ T.erase β, 0 ≤ k δ) ∧ β = ∑ δ ∈ T.erase β, k δ • δ)
    {x y : B →₀ ℝ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (c : (B →₀ ℝ) → ℝ) (hc : ∀ δ ∈ T, 0 ≤ c δ) (hrel : l • x = m • y + ∑ δ ∈ T, c δ • δ) : False := by
  have hsplit : ∑ δ ∈ T, c δ • δ = c x • x + ∑ δ ∈ T.erase x, c δ • δ := (Finset.add_sum_erase T _ hx).symm
  have hyE : y ∈ T.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  by_cases hcx : c x < l
  · apply hnot x hx
    refine ⟨fun δ => (c δ + if δ = y then m else 0) / (l - c x), fun δ hδ => ?_, ?_⟩
    · apply div_nonneg _ (by linarith)
      have := hc δ (Finset.mem_of_mem_erase hδ)
      split_ifs <;> linarith
    · have h1 : (l - c x) • x = m • y + ∑ δ ∈ T.erase x, c δ • δ := by
        rw [sub_smul, hrel, hsplit]; abel
      have hd : l - c x ≠ 0 := by linarith
      have h3 : ∑ δ ∈ T.erase x, ((c δ + if δ = y then m else 0) / (l - c x)) • δ =
          (l - c x)⁻¹ • (m • y + ∑ δ ∈ T.erase x, c δ • δ) := by
        have hpt : ∀ δ ∈ T.erase x, ((c δ + if δ = y then m else 0) / (l - c x)) • δ =
            (l - c x)⁻¹ • ((if δ = y then m else 0) • δ) + (l - c x)⁻¹ • (c δ • δ) := by
          intro δ _; rw [div_eq_inv_mul, mul_add, add_smul, mul_smul, mul_smul, add_comm]
        have hy' : ∑ δ ∈ T.erase x, (if δ = y then m else 0) • δ = m • y := by
          have hpt' : ∀ δ ∈ T.erase x, (if δ = y then m else 0) • δ = if δ = y then m • δ else 0 :=
            fun δ _ => by split_ifs <;> simp
          rw [Finset.sum_congr rfl hpt', Finset.sum_ite_eq', if_pos hyE]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hy', smul_add]
      beta_reduce
      rw [h3, ← h1, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · push_neg at hcx
    have h : l * E1.formP M ρ x = m * E1.formP M ρ y + ∑ δ ∈ T, c δ * E1.formP M ρ δ := by
      have h0 := congrArg (fun v => E1.formP M ρ v) hrel
      rwa [HXR5.fP_smul, HXR5.fP_add, HXR5.fP_smul, HXR5.fP_sum_right] at h0
    have hsum : c x * E1.formP M ρ x ≤ ∑ δ ∈ T, c δ * E1.formP M ρ δ := by
      rw [← Finset.add_sum_erase T _ hx]
      have : 0 ≤ ∑ δ ∈ T.erase x, c δ * E1.formP M ρ δ := Finset.sum_nonneg (fun δ hδ =>
        mul_nonneg (hc δ (Finset.mem_of_mem_erase hδ))
          (by rw [HXR5.fP_symm]; exact le_of_lt (hTρ δ (Finset.mem_of_mem_erase hδ))))
      linarith
    have hxρ : 0 < E1.formP M ρ x := by rw [HXR5.fP_symm]; exact hTρ x hx
    have hyρ : 0 < E1.formP M ρ y := by rw [HXR5.fP_symm]; exact hTρ y hy
    nlinarith [mul_pos hm hyρ, mul_le_mul_of_nonneg_right hcx (le_of_lt hxρ)]

open Classical in
/-- `Δ` exists: a smallest set of positive roots of `D_q` that generates them with nonnegative coefficients is obtuse,
hence linearly independent. -/
theorem simple_exists (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) : ∃ Δ : Finset (B →₀ ℝ), S4.IsSimpleOfDq χ e q Δ := by
  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hPfin : (R2.PosSys χ e q).Finite :=
    (HXR5.roots_finite cs).subset (fun γ hγ => ((hPos γ).mp hγ).1.1)
  let Gen : Finset (B →₀ ℝ) → Prop := fun T => (↑T : Set (B →₀ ℝ)) ⊆ R2.PosSys χ e q ∧
    ∀ γ ∈ R2.PosSys χ e q, ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ T, 0 ≤ c δ) ∧ γ = ∑ δ ∈ T, c δ • δ
  have hex : ∃ n, ∃ T, Gen T ∧ T.card = n := by
    refine ⟨_, hPfin.toFinset, ⟨by simp, fun γ hγ => ⟨fun δ => if δ = γ then 1 else 0, ?_, ?_⟩⟩, rfl⟩
    · intro δ _; show (0 : ℝ) ≤ if δ = γ then 1 else 0; split_ifs <;> norm_num
    · simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq']
      simp [hγ]
  obtain ⟨T, hT, hTc⟩ := Nat.find_spec hex
  have hTmin : ∀ T', Gen T' → T.card ≤ T'.card := fun T' hT' => by
    rw [hTc]; exact Nat.find_min' hex ⟨T', hT', rfl⟩
  have hTρ : ∀ δ ∈ T, 0 < E1.formP M δ ρ := fun δ hδ => ((hPos δ).mp (hT.1 hδ)).2
  have hTQ : ∀ δ ∈ T, δ ∈ R0.PhiQ cs q := fun δ hδ => ((hPos δ).mp (hT.1 hδ)).1
  -- no element of `T` is a nonnegative combination of the others
  have hnot : ∀ β ∈ T, ¬ ∃ k : (B →₀ ℝ) → ℝ, (∀ δ ∈ T.erase β, 0 ≤ k δ) ∧ β = ∑ δ ∈ T.erase β, k δ • δ := by
    rintro β hβ ⟨k, hk, hβk⟩
    have hGen' : Gen (T.erase β) := by
      refine ⟨fun x hx => hT.1 (Finset.mem_of_mem_erase hx), fun γ hγ => ?_⟩
      obtain ⟨c, hc, hγc⟩ := hT.2 γ hγ
      refine ⟨fun δ => c δ + c β * k δ, fun δ hδ =>
        add_nonneg (hc δ (Finset.mem_of_mem_erase hδ)) (mul_nonneg (hc β hβ) (hk δ hδ)), ?_⟩
      have h1 : c β • β = c β • ∑ δ ∈ T.erase β, k δ • δ := by rw [← hβk]
      rw [hγc, ← Finset.add_sum_erase T _ hβ, h1, Finset.smul_sum]
      simp only [smul_smul, add_smul, Finset.sum_add_distrib]
      abel
    have := hTmin _ hGen'
    rw [Finset.card_erase_of_mem hβ] at this
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨β, hβ⟩
    omega
  -- `T` is obtuse
  have hobt : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → E1.formP M a b ≤ 0 := by
    intro a ha b hb hab
    by_contra hpos
    push_neg at hpos
    obtain ⟨τ, hτ, hτv⟩ := refl_elem (hTQ a ha)
    have hsQ : b - E1.formP M a b • a ∈ R0.PhiQ cs q := by
      rw [← hτv]; exact HXR5.stab_PhiQ cs q hτ (hTQ b hb)
    rcases lt_or_gt_of_ne (hreg _ hsQ) with hneg | hps
    · have hmem : -(b - E1.formP M a b • a) ∈ R2.PosSys χ e q := by
        refine (hPos _).mpr ⟨HXR6.neg_phiq hsQ, ?_⟩
        rw [HXR2Aux.formP_neg_left]; linarith
      obtain ⟨c, hc, hsc⟩ := hT.2 _ hmem
      exact no_rel T ρ hTρ hnot ha hb hab hpos one_pos c hc (by rw [one_smul, ← hsc]; abel)
    · obtain ⟨c, hc, hsc⟩ := hT.2 _ ((hPos _).mpr ⟨hsQ, hps⟩)
      exact no_rel T ρ hTρ hnot hb ha (Ne.symm hab) one_pos hpos c hc (by rw [one_smul, ← hsc]; abel)
  -- `T` is linearly independent
  have hli : LinearIndependent ℝ (fun x : T => (x : B →₀ ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let c : (B →₀ ℝ) → ℝ := fun δ => if h : δ ∈ T then g ⟨δ, h⟩ else 0
    have hcg : ∀ x : T, c x = g x := fun x => by simp [c, x.2]
    have hsum0 : ∑ δ ∈ T, c δ • δ = 0 := by
      rw [← hg, ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl (fun x _ => by rw [hcg])
    set Tp := T.filter (fun δ => 0 < c δ)
    set Tn := T.filter (fun δ => ¬ 0 < c δ)
    have hsplit : ∑ δ ∈ Tp, c δ • δ = ∑ δ ∈ Tn, (-c δ) • δ := by
      have := Finset.sum_filter_add_sum_filter_not T (fun δ => 0 < c δ) (fun δ => c δ • δ)
      rw [hsum0] at this
      simp only [neg_smul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left this
    set v := ∑ δ ∈ Tp, c δ • δ with hvdef
    have hvv : E1.formP M v v ≤ 0 := by
      rw [show E1.formP M v v = E1.formP M v (∑ δ ∈ Tn, (-c δ) • δ) by rw [← hsplit]]
      rw [HXR5.fP_sum_right]
      apply Finset.sum_nonpos
      intro ε hε
      rw [HXR5.fP_symm, hvdef, HXR5.fP_sum_right, Finset.mul_sum]
      apply Finset.sum_nonpos
      intro δ hδ
      have hδT := (Finset.mem_filter.mp hδ).1
      have hεT := (Finset.mem_filter.mp hε).1
      have hcδ : 0 < c δ := (Finset.mem_filter.mp hδ).2
      have hcε : ¬ 0 < c ε := (Finset.mem_filter.mp hε).2
      have hne : ε ≠ δ := by rintro rfl; exact hcε hcδ
      have hf := hobt ε hεT δ hδT hne
      push_neg at hcε
      have hp : 0 ≤ -c ε * c δ := mul_nonneg (neg_nonneg.mpr hcε) (le_of_lt hcδ)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp hf]
    have hv0 : v = 0 := by
      by_contra hv
      have := HXR5.fP_pos cs v hv
      linarith
    have hTp : ∀ δ ∈ Tp, False := by
      intro δ hδ
      have h0 : E1.formP M ρ v = 0 := by rw [hv0, HXD3Lib.fP_zero_right]
      rw [HXR5.fP_sum_right] at h0
      have hterm : ∀ x ∈ Tp, 0 ≤ c x * E1.formP M ρ x := fun x hx =>
        mul_nonneg (le_of_lt (Finset.mem_filter.mp hx).2)
          (by rw [HXR5.fP_symm]; exact le_of_lt (hTρ x (Finset.mem_filter.mp hx).1))
      have := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h0 δ hδ
      have h1 := (Finset.mem_filter.mp hδ).2
      have h2 : 0 < E1.formP M ρ δ := by rw [HXR5.fP_symm]; exact hTρ δ (Finset.mem_filter.mp hδ).1
      have := mul_pos h1 h2
      linarith
    have hTn : ∀ δ ∈ Tn, c δ = 0 := by
      have h0 : E1.formP M ρ (∑ δ ∈ Tn, (-c δ) • δ) = 0 := by
        rw [← hsplit]; show E1.formP M ρ v = 0; rw [hv0, HXD3Lib.fP_zero_right]
      rw [HXR5.fP_sum_right] at h0
      have hterm : ∀ x ∈ Tn, 0 ≤ (-c x) * E1.formP M ρ x := fun x hx =>
        mul_nonneg (by have := (Finset.mem_filter.mp hx).2; push_neg at this; linarith)
          (by rw [HXR5.fP_symm]; exact le_of_lt (hTρ x (Finset.mem_filter.mp hx).1))
      intro δ hδ
      have := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h0 δ hδ
      have h2 : 0 < E1.formP M ρ δ := by rw [HXR5.fP_symm]; exact hTρ δ (Finset.mem_filter.mp hδ).1
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    rw [← hcg]
    by_cases hp : 0 < c i
    · exact (hTp i (Finset.mem_filter.mpr ⟨i.2, hp⟩)).elim
    · exact hTn i (Finset.mem_filter.mpr ⟨i.2, hp⟩)
  exact ⟨T, hT.1, hli, hT.2⟩

open Classical in
/-- The vectors `e_i ∈ V_q` dual to `Δ` exist: `v ↦ ((δ_i, v))_i` is injective on `V_q = span Δ`, of dimension `|Δ|`. -/
theorem dual_exists (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {Δ : Finset (B →₀ ℝ)} (hΔ : S4.IsSimpleOfDq χ e q Δ) :
    ∃ ev : (B →₀ ℝ) → (B →₀ ℝ), (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
      ∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0 := by
  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q := fun δ hδ => ((hPos δ).mp (hΔ.1 hδ)).1
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  have hΔV : ∀ δ ∈ Δ, δ ∈ R0.VQ cs q := fun δ hδ => Submodule.subset_span (hΔP δ hδ)
  have hli : LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ)) := hΔ.2.1
  have hone : ∀ l ∈ Δ, ∃ w ∈ R0.VQ cs q, ∀ i ∈ Δ, E1.formP M i w = if i = l then 1 else 0 := by
    intro l hl
    set U := Submodule.span ℝ (↑(Δ.erase l) : Set (B →₀ ℝ)) with hUdef
    obtain ⟨p, hpU, hp⟩ := HXR5.proj_exists cs U l
    have hUV : U ≤ R0.VQ cs q :=
      Submodule.span_le.mpr (fun x hx => hΔV x (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
    set w := l - p with hwdef
    have hwV : w ∈ R0.VQ cs q := Submodule.sub_mem _ (hΔV l hl) (hUV hpU)
    have hzero : ∀ i ∈ Δ.erase l, E1.formP M i w = 0 := by
      intro i hi
      rw [hwdef, HXR5.fP_sub, hp i (Submodule.subset_span (Finset.mem_coe.mpr hi)), sub_self]
    have hpw : E1.formP M p w = 0 := by rw [hwdef, HXR5.fP_sub, hp p hpU, sub_self]
    have hww : E1.formP M w w = E1.formP M l w := by
      have h1 : E1.formP M w w = E1.formP M w l - E1.formP M w p := HXR5.fP_sub w l p
      rw [h1, HXR5.fP_symm w l, HXR5.fP_symm w p, hpw, sub_zero]
    have himg : (fun x : Δ => (x : B →₀ ℝ)) '' {x : Δ | (x : B →₀ ℝ) ≠ l} = ↑(Δ.erase l) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, x.2⟩)
      · intro hy
        have hy' := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
        exact ⟨⟨y, hy'.2⟩, hy'.1, rfl⟩
    have hw0 : w ≠ 0 := by
      intro h0
      have hlU : l ∈ U := by
        have : l = p := sub_eq_zero.mp h0
        rw [this]; exact hpU
      exact hli.notMem_span_image (s := {x : Δ | (x : B →₀ ℝ) ≠ l}) (x := ⟨l, hl⟩) (by simp)
        (by rw [himg]; exact hlU)
    have hlw : 0 < E1.formP M l w := by rw [← hww]; exact HXR5.fP_pos cs w hw0
    refine ⟨(E1.formP M l w)⁻¹ • w, Submodule.smul_mem _ _ hwV, fun i hi => ?_⟩
    rw [HXR5.fP_smul]
    by_cases hil : i = l
    · rw [if_pos hil, hil, inv_mul_cancel₀ (ne_of_gt hlw)]
    · rw [if_neg hil, hzero i (Finset.mem_erase.mpr ⟨hil, hi⟩), mul_zero]
  choose! ev hevV hevd using hone
  exact ⟨ev, hevV, fun i hi l hl => hevd l hl i hi⟩

end P0

theorem p0_proof : P0Setup := by
  intro B W _ M _ _ cs χ e q u C S g' D hctx
  obtain ⟨hirr, hcard, hq, hu, -, hfree, -, hg', hreal, -, hD, -⟩ := hctx
  obtain ⟨Δ, hΔ⟩ := simple_exists hirr hcard χ e hq
  obtain ⟨ev, hev, hdual⟩ := dual_exists hirr hcard χ e hq hΔ
  obtain ⟨wq, hwq⟩ := wq_exists hirr hcard χ e hq
  obtain ⟨g, hg, hgD⟩ := gD_exists hirr hcard χ e hq hu hD
  have hy : (∑ o ∈ R3.atoms χ e S, (1 : ℝ) • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) ∈
      R6.CellInt χ e g' S := ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  obtain ⟨hv, -⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S hfree g' hg' hreal _ hy
  exact ⟨Δ, ev, wq, g, hΔ, hev, hdual, hwq, hg, hgD, _, hy, _, hv⟩

end D12S

namespace D12S

open F26

/-- The trace of an endomorphism that maps each of two complementary subspaces into itself is the sum of the traces of
its restrictions. -/
theorem trace_split {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (p r : Submodule ℝ V) (h : IsCompl p r) (f : V →ₗ[ℝ] V) (hp : ∀ x ∈ p, f x ∈ p) (hr : ∀ x ∈ r, f x ∈ r) :
    LinearMap.trace ℝ V f = LinearMap.trace ℝ p (f.restrict hp) + LinearMap.trace ℝ r (f.restrict hr) := by
  rw [← LinearMap.trace_prodMap', ← LinearMap.trace_conj' _ (Submodule.prodEquivOfIsCompl p r h)]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  conv_lhs => rw [← (Submodule.prodEquivOfIsCompl p r h).apply_symm_apply x]
  rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
  simp [LinearMap.restrict_apply, map_add]

open Classical in
/-- `|J| - |J'| = tr(-c_J) = -dim Fix(u) + Σ_{i ∈ Δ, i^* = i} σ(i)`. `V = V_q ⊕ Fix(u)` (`u` elliptic, the form is positive definite), `-c_J = -1` on
`Fix(u)` (the `α_j`, `j ∈ J`, lie in `Φ_q`), and on `V_q` in the basis `Δ` the diagonal coefficient of `-c_J δ_i = t_{Δ₀} δ_{i^*}`
(Lemma 11.3, item 2) is `σ(i)` if `i^* = i` and `0` otherwise. -/
theorem p1_proof : P1Trace := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  obtain ⟨-, h1e, -, h2i, h2c, -, -⟩ := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).mp (hΔ.1 hδ)
  have hΔroot : ∀ δ ∈ Δ, δ ∈ roots cs := fun δ hδ => (hΔP δ hδ).1.1
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  have hwqn : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      E1.formP M (CoxeterSystem.geometricRepresentation cs wq γ) ρ < 0 := by
    intro γ hγ hpos
    have h := ((hPos _).mp (hwq.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩))).2
    rw [HXR2Aux.formP_neg_left] at h
    linarith
  have hstarΔ : ∀ i ∈ Δ, starF cs wq i ∈ Δ := HXD3Lib.star_mem q ρ hreg Δ hΔP hΔ.2.1 hgen wq hwq.1 hwqn
  -- Δ₀
  have hD0sub : D0 χ e Δ ⊆ Δ := by
    unfold D0; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.filter_subset _ _
  have horth : ∀ a ∈ D0 χ e Δ, ∀ b ∈ D0 χ e Δ, a ≠ b → E1.formP M a b = 0 := by
    by_cases hodd : χ.order % 2 = 1
    · intro a ha; unfold D0 at ha; rw [if_pos hodd] at ha; exact absurd ha (Finset.notMem_empty a)
    · exact (h1e (by omega)).1
  have hD0star : ∀ i ∈ D0 χ e Δ, starF cs wq i ∈ D0 χ e Δ := h2c
  -- the diagonal coefficient of `-c_J` at `δ_i`
  set f : Module.End ℝ (B →₀ ℝ) := -(CoxeterSystem.geometricRepresentation cs (χ.prod e)) with hf
  have hdiag : ∀ i ∈ Δ, E1.formP M (f i) (ev i) = if starF cs wq i = i then (sgn (D0 χ e Δ) i : ℝ) else 0 := by
    intro i hi
    have hfi : f i = D3.tProd M (D0 χ e Δ) (starF cs wq i) := (h2i i hi).1
    rw [hfi, D3.tProd, HXD3Lib.tProd_apply (cs := cs) (D0 χ e Δ) (fun γ hγ => hΔroot γ (hD0sub hγ)) horth,
      HXR5.fP_symm, HXR5.fP_sub, HXR5.fP_sum_right]
    have hs1 : E1.formP M (ev i) (starF cs wq i) = if starF cs wq i = i then 1 else 0 := by
      rw [HXR5.fP_symm, hdual _ (hstarΔ i hi) i hi]
    have hs2 : ∑ l ∈ D0 χ e Δ, E1.formP M l (starF cs wq i) * E1.formP M (ev i) l =
        if i ∈ D0 χ e Δ then E1.formP M i (starF cs wq i) else 0 := by
      have : ∀ l ∈ D0 χ e Δ, E1.formP M l (starF cs wq i) * E1.formP M (ev i) l =
          if l = i then E1.formP M i (starF cs wq i) else 0 := by
        intro l hl
        rw [HXR5.fP_symm (ev i) l, hdual l (hD0sub hl) i hi]
        split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    rw [hs1, hs2]
    unfold sgn
    by_cases hst : starF cs wq i = i
    · rw [if_pos hst, if_pos hst]
      by_cases hi0 : i ∈ D0 χ e Δ
      · rw [if_pos hi0, if_pos hi0, hst, HXD3Lib.formP_root_two (hΔroot i hi)]; norm_num
      · rw [if_neg hi0, if_neg hi0]; norm_num
    · rw [if_neg hst, if_neg hst]
      by_cases hi0 : i ∈ D0 χ e Δ
      · rw [if_pos hi0, horth i hi0 _ (hD0star i hi0) (Ne.symm hst)]; norm_num
      · rw [if_neg hi0]; norm_num
  -- `V_q = span Δ`
  have hli : LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ)) := hΔ.2.1
  set p : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ (Set.range (fun x : Δ => (x : B →₀ ℝ))) with hpdef
  have hrange : Set.range (fun x : Δ => (x : B →₀ ℝ)) = (↑Δ : Set (B →₀ ℝ)) := by
    ext x; simp
  have hpVQ : p = R0.VQ cs q := by
    rw [hpdef, hrange]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro δ hδ
      exact Submodule.subset_span (hΔP δ hδ).1
    · exact HXD3Lib.VQ_le_span q ρ hreg Δ hgen
  -- `Fix(u)`
  set U : Submodule ℝ (B →₀ ℝ) := D2.fixK cs Set.univ u 1 with hUdef
  have hUmem : ∀ y, y ∈ U ↔ ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ y = 0 := by
    intro y
    rw [hUdef]
    unfold D2.fixK D2.VK
    rw [Finsupp.supported_univ, top_inf_eq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, one_smul, sub_eq_zero]
    exact hu.2 y
  have hcompl : IsCompl p U := by
    rw [hpVQ]
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxU
      exact HXR5.vq_zero cs q hx ((hUmem x).mp hxU)
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro y
      obtain ⟨a, haV, ha⟩ := HXR5.proj_exists cs (R0.VQ cs q) y
      rw [Submodule.mem_sup]
      refine ⟨a, haV, y - a, (hUmem _).mpr ?_, by abel⟩
      intro γ hγ
      rw [HXR5.fP_sub, ha γ (Submodule.subset_span hγ), sub_self]
  -- `-c_J` keeps `V_q` and is `-1` on `Fix(u)`
  have hcJ := HXR4Aux.cJ_stab χ e hq
  have hfp : ∀ x ∈ p, f x ∈ p := by
    intro x hx
    rw [hpVQ] at hx ⊢
    rw [hf, LinearMap.neg_apply]
    exact Submodule.neg_mem _ (HXR5.stab_VQ cs q hcJ hx)
  have hfU' : ∀ x ∈ U, f x = -x := by
    intro x hx
    rw [hf, LinearMap.neg_apply, F26.Glue.prod_apply]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) x) • simpleRoot i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiQ : simpleRoot i ∈ R0.PhiQ cs q :=
        ⟨F26.Glue.simpleRoot_mem_roots cs i, hq i (Finset.mem_filter.mp hi).2⟩
      have h2 : E1.formP M (simpleRoot i) x = 0 := (hUmem x).mp hx _ hiQ
      have h3 : E1.formP M (simpleRoot i) x = 2 * CoxeterMatrix.geometricForm M (simpleRoot i) x := rfl
      rw [← h3, h2, zero_smul]
    rw [h0, sub_zero]
  have hfU : ∀ x ∈ U, f x ∈ U := by
    intro x hx; rw [hfU' x hx]; exact Submodule.neg_mem _ hx
  -- trace on `Fix(u)`
  have htrU : LinearMap.trace ℝ U (f.restrict hfU) = -(Module.finrank ℝ U : ℝ) := by
    have : f.restrict hfU = (-1 : ℝ) • LinearMap.id := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      rw [LinearMap.restrict_coe_apply, hfU' x.1 x.2, LinearMap.smul_apply, LinearMap.id_apply,
        Submodule.coe_smul, neg_one_smul]
    rw [this, map_smul, smul_eq_mul]
    haveI : Module.Free ℝ U := Module.Free.of_divisionRing ℝ U
    convert congrArg (fun t : ℝ => -1 * t) (LinearMap.trace_id ℝ U) using 1
    ring
  -- trace on `V_q` in the basis `Δ`
  have htrp : LinearMap.trace ℝ p (f.restrict hfp) =
      ∑ i ∈ Δ.filter (fun i => starF cs wq i = i), (sgn (D0 χ e Δ) i : ℝ) := by
    set b : Module.Basis Δ ℝ p := Module.Basis.span hli with hb
    have hbv : ∀ x : Δ, ((b x : p) : B →₀ ℝ) = (x : B →₀ ℝ) := by
      intro x; rw [hb, Module.Basis.span_apply]
    have hrepr : ∀ (y : p) (x : Δ), b.repr y x = E1.formP M (y : B →₀ ℝ) (ev x) := by
      intro y x
      have hy : (y : B →₀ ℝ) = ∑ l : Δ, b.repr y l • (l : B →₀ ℝ) := by
        conv_lhs => rw [← b.sum_repr y]
        rw [Submodule.coe_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [Submodule.coe_smul, hbv]
      rw [hy, HXR5.fP_symm, HXR5.fP_sum_right]
      have : ∀ l ∈ (Finset.univ : Finset Δ), b.repr y l * E1.formP M (ev x) (l : B →₀ ℝ) =
          if l = x then b.repr y l else 0 := by
        intro l _
        rw [HXR5.fP_symm, hdual l l.2 x x.2]
        by_cases hlx : l = x
        · rw [if_pos hlx, if_pos (congrArg Subtype.val hlx)]; ring
        · rw [if_neg hlx, if_neg (fun h => hlx (Subtype.ext h))]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply]
    have : ∀ x : Δ, b.repr ((f.restrict hfp) (b x)) x =
        if starF cs wq (x : B →₀ ℝ) = x then (sgn (D0 χ e Δ) x : ℝ) else 0 := by
      intro x
      have hx : (((f.restrict hfp) (b x)) : B →₀ ℝ) = f x := by
        rw [LinearMap.restrict_coe_apply, hbv]
      rw [hrepr, hx]
      exact hdiag x x.2
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_filter]
    exact Finset.sum_coe_sort Δ (fun i => if starF cs wq i = i then (sgn (D0 χ e Δ) i : ℝ) else 0)
  -- trace on `V` in the basis `α_k`
  have hJset : {j | j ∈ (Set.univ : Set B) ∧ χ.colour j = e} = ↑(Finset.univ.filter (fun j => χ.colour j = e)) := by
    ext j; simp
  have hJ'set : {j | j ∈ (Set.univ : Set B) ∧ χ.colour j ≠ e} =
      ↑(Finset.univ.filter (fun j => ¬ χ.colour j = e)) := by
    ext j; simp
  have hcoef : ∀ k : B, (f (Finsupp.single k 1)) k = if χ.colour k = e then 1 else -1 := by
    intro k
    have hs : ∀ i : B, (simpleRoot i : B →₀ ℝ) = Finsupp.single i 1 := fun i => rfl
    rw [hf, LinearMap.neg_apply, Finsupp.neg_apply, F26.Glue.prod_apply, Finsupp.sub_apply,
      Finsupp.finsetSum_apply]
    by_cases hk : χ.colour k = e
    · rw [Finset.sum_eq_single k, if_pos hk, ← hs k, F26.Glue.geometricForm_simpleRoot_self]
      · simp only [Finsupp.smul_apply, hs, Finsupp.single_eq_same, smul_eq_mul]; norm_num
      · intro i _ hik
        rw [Finsupp.smul_apply, hs i, Finsupp.single_apply, if_neg hik, smul_zero]
      · intro hk'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hk'
    · rw [Finset.sum_eq_zero, if_neg hk]
      · simp only [Finsupp.single_eq_same]; norm_num
      · intro i hi
        have hik : i ≠ k := fun h => hk (h ▸ (Finset.mem_filter.mp hi).2)
        rw [Finsupp.smul_apply, hs i, Finsupp.single_apply, if_neg hik, smul_zero]
  have htrV : LinearMap.trace ℝ (B →₀ ℝ) f =
      ((Finset.univ.filter (fun j => χ.colour j = e)).card : ℝ) -
        ((Finset.univ.filter (fun j => ¬ χ.colour j = e)).card : ℝ) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)), Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.coe_basisSingleOne]
    rw [Finset.sum_congr rfl (fun k _ => hcoef k), Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    ring
  have hsplit := trace_split p U hcompl f hfp hfU
  rw [htrp, htrU, htrV] at hsplit
  rw [hJset, hJ'set, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hR : (((Finset.univ.filter (fun j => χ.colour j = e)).card : ℤ) : ℝ) -
      (((Finset.univ.filter (fun j => ¬ χ.colour j = e)).card : ℤ) : ℝ) =
      -((Module.finrank ℝ U : ℤ) : ℝ) +
        ((∑ i ∈ Δ.filter (fun i => starF cs wq i = i), sgn (D0 χ e Δ) i : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hR

end D12S

namespace D12S

open F26

theorem p2fix_proof : P2Fix := by
  intro B W _ M _ cs u
  have hL : R0B.Lfix cs u = ((LinearMap.ker (F26.CoxeterSystem.geometricRepresentation cs u -
      (-1 : ℝ) • LinearMap.id) : Submodule ℝ (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
    ext y
    simp only [R0B.Lfix, Set.mem_setOf_eq, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, neg_smul, one_smul, sub_neg_eq_add]
    constructor
    · intro h; rw [h]; simp
    · intro h; exact eq_neg_of_add_eq_zero_left h
  have h : D2.fixK cs Set.univ u (-1) = Submodule.span ℝ (R0B.Lfix cs u) := by
    rw [hL, Submodule.span_eq]
    unfold D2.fixK D2.VK
    rw [Finsupp.supported_univ, top_inf_eq]
  rw [h]

end D12S

namespace D12S

open F26

namespace P2B

section Graph

variable {α β : Type} {G : SimpleGraph α} {G' : SimpleGraph β}

theorem supp_iso (ψ : G ≃g G') (c : G.ConnectedComponent) :
    (ψ.connectedComponentEquiv c).supp = ψ '' c.supp := by
  induction c using SimpleGraph.ConnectedComponent.ind
  rename_i v
  ext y
  have e1 : ψ.connectedComponentEquiv (G.connectedComponentMk v) = G'.connectedComponentMk (ψ v) := rfl
  rw [e1]
  constructor
  · intro hy
    have hy' : G'.connectedComponentMk y = G'.connectedComponentMk (ψ v) := hy
    refine ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩
    have hr : G'.Reachable y (ψ v) := SimpleGraph.ConnectedComponent.eq.mp hy'
    have hr2 : G.Reachable (ψ.symm y) (ψ.symm (ψ v)) := hr.map ψ.symm.toHom
    rw [ψ.symm_apply_apply] at hr2
    exact SimpleGraph.ConnectedComponent.eq.mpr hr2
  · rintro ⟨x, hx, rfl⟩
    have hx' : G.connectedComponentMk x = G.connectedComponentMk v := hx
    have hr : G.Reachable x v := SimpleGraph.ConnectedComponent.eq.mp hx'
    exact SimpleGraph.ConnectedComponent.eq.mpr (hr.map ψ.toHom)

theorem neighborSet_iso (ψ : G ≃g G') (b : α) : G'.neighborSet (ψ b) = ψ '' G.neighborSet b := by
  ext y
  rw [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro h
    refine ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩
    rw [SimpleGraph.mem_neighborSet, ← ψ.map_adj_iff, ψ.apply_symm_apply]
    exact h
  · rintro ⟨x, hx, rfl⟩
    exact ψ.map_adj_iff.mpr hx

/-- The isomorphism of the graphs with `b` and `ψ b` deleted. -/
def isoInduce (ψ : G ≃g G') (b : α) : G.induce ({b}ᶜ : Set α) ≃g G'.induce ({ψ b}ᶜ : Set β) where
  toEquiv := ψ.toEquiv.subtypeEquiv (fun x => by
    rw [Set.mem_compl_singleton_iff, Set.mem_compl_singleton_iff]
    exact (ψ.injective.ne_iff).symm)
  map_rel_iff' := ψ.map_adj_iff

theorem hasOddBranch_iso (ψ : G ≃g G') (h : D2.HasOddBranch G) : D2.HasOddBranch G' := by
  obtain ⟨b, hbr, hcard, hodd⟩ := h
  refine ⟨ψ b, ?_, ?_, ?_⟩
  · unfold D2.IsBranch at hbr ⊢
    rw [neighborSet_iso ψ b, Set.ncard_image_of_injective _ ψ.injective]
    exact hbr
  · exact (Nat.card_congr (isoInduce ψ b).connectedComponentEquiv).symm.trans hcard
  · intro A
    obtain ⟨A0, rfl⟩ := (isoInduce ψ b).connectedComponentEquiv.surjective A
    rw [supp_iso, Set.ncard_image_of_injective _ (isoInduce ψ b).injective]
    exact hodd A0

end Graph

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

theorem rep_inj (cs : CoxeterSystem M W) (h : W) :
    Function.Injective (F26.CoxeterSystem.geometricRepresentation cs h) := by
  intro x y hxy
  have := congrArg (F26.CoxeterSystem.geometricRepresentation cs h⁻¹) hxy
  rwa [HXR5.rep_inv_rep, HXR5.rep_inv_rep] at this

theorem form_rep (cs : CoxeterSystem M W) (h : W) (x y : B →₀ ℝ) :
    F26.CoxeterMatrix.geometricForm M (F26.CoxeterSystem.geometricRepresentation cs h x)
      (F26.CoxeterSystem.geometricRepresentation cs h y) = F26.CoxeterMatrix.geometricForm M x y :=
  F26.Glue.geometricForm_geometricRepresentation cs h x y

/-- `σ(h)` is an isomorphism of `rootGraph M S` onto `rootGraph M (σ(h) S)`. -/
noncomputable def isoRoot (cs : CoxeterSystem M W) (h : W) (S : Set (B →₀ ℝ)) :
    D2.rootGraph M S ≃g D2.rootGraph M (F26.CoxeterSystem.geometricRepresentation cs h '' S) where
  toEquiv := Equiv.Set.image _ S (rep_inj cs h)
  map_rel_iff' := by
    intro a b
    have key : ∀ x y : S, F26.CoxeterMatrix.geometricForm M
        ((Equiv.Set.image _ S (rep_inj cs h) x : B →₀ ℝ)) (Equiv.Set.image _ S (rep_inj cs h) y : B →₀ ℝ) =
        F26.CoxeterMatrix.geometricForm M x y := fun x y => form_rep cs h x y
    unfold D2.rootGraph
    simp only [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hr⟩
      refine ⟨fun hab => hne (by rw [hab]), ?_⟩
      rcases hr with hr | hr
      · left; rw [key] at hr; exact hr
      · right; rw [key] at hr; exact hr
    · rintro ⟨hne, hr⟩
      refine ⟨fun hab => hne ((Equiv.Set.image _ S (rep_inj cs h)).injective hab), ?_⟩
      rcases hr with hr | hr
      · left; rw [key]; exact hr
      · right; rw [key]; exact hr

theorem isComp_map (cs : CoxeterSystem M W) (h : W) {S Γ : Set (B →₀ ℝ)} (hc : D2.IsComp M S Γ) :
    D2.IsComp M (F26.CoxeterSystem.geometricRepresentation cs h '' S)
      (F26.CoxeterSystem.geometricRepresentation cs h '' Γ) := by
  obtain ⟨c, rfl⟩ := hc
  refine ⟨(isoRoot cs h S).connectedComponentEquiv c, ?_⟩
  rw [supp_iso, Set.image_image, Set.image_image]
  rfl

theorem mem_fix (cs : CoxeterSystem M W) {w : W} {ε : ℝ} {x : B →₀ ℝ} :
    x ∈ D2.fixK cs Set.univ w ε ↔ F26.CoxeterSystem.geometricRepresentation cs w x = ε • x := by
  unfold D2.fixK D2.VK
  rw [Finsupp.supported_univ, top_inf_eq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

theorem fix_map (cs : CoxeterSystem M W) (h w : W) {ε : ℝ} {x : B →₀ ℝ} (hx : x ∈ D2.fixK cs Set.univ w ε) :
    F26.CoxeterSystem.geometricRepresentation cs h x ∈ D2.fixK cs Set.univ (h * w * h⁻¹) ε := by
  rw [mem_fix] at hx ⊢
  rw [HXR5.rep_mul, HXR5.rep_mul, HXR5.rep_inv_rep, hx, map_smul]

theorem conj_back (h w : W) : h⁻¹ * (h * w * h⁻¹) * h⁻¹⁻¹ = w := by simp [mul_assoc]

theorem zk_map (cs : CoxeterSystem M W) (h w : W) {γ : B →₀ ℝ} (hγ : γ ∈ D2.ZK cs Set.univ w) :
    F26.CoxeterSystem.geometricRepresentation cs h γ ∈ D2.ZK cs Set.univ (h * w * h⁻¹) := by
  obtain ⟨⟨hr, -⟩, h1, h2⟩ := hγ
  refine ⟨⟨HXR5.rep_mem_roots cs h hr, ?_⟩, ?_, ?_⟩
  · unfold D2.VK
    rw [Finsupp.supported_univ]
    exact Submodule.mem_top
  · intro x hx
    have hx' := fix_map cs h⁻¹ (h * w * h⁻¹) hx
    rw [conj_back] at hx'
    have := h1 _ hx'
    rw [← form_rep cs h, HXR5.rep_rep_inv] at this
    exact this
  · intro x hx
    have hx' := fix_map cs h⁻¹ (h * w * h⁻¹) hx
    rw [conj_back] at hx'
    have := h2 _ hx'
    rw [← form_rep cs h, HXR5.rep_rep_inv] at this
    exact this

theorem zk_image (cs : CoxeterSystem M W) (h w : W) :
    D2.ZK cs Set.univ (h * w * h⁻¹) = F26.CoxeterSystem.geometricRepresentation cs h '' D2.ZK cs Set.univ w := by
  ext γ
  constructor
  · intro hγ
    refine ⟨F26.CoxeterSystem.geometricRepresentation cs h⁻¹ γ, ?_, HXR5.rep_rep_inv cs h γ⟩
    have := zk_map cs h⁻¹ (h * w * h⁻¹) hγ
    rwa [conj_back] at this
  · rintro ⟨x, hx, rfl⟩
    exact zk_map cs h w hx

open Classical in
theorem simple_map (cs : CoxeterSystem M W) (h : W) {Γ : Set (B →₀ ℝ)} {Δ : Finset (B →₀ ℝ)}
    (hs : D2.IsSimpleSys Γ Δ) :
    D2.IsSimpleSys (F26.CoxeterSystem.geometricRepresentation cs h '' Γ)
      (Δ.image (F26.CoxeterSystem.geometricRepresentation cs h)) := by
  obtain ⟨hsub, hli, hcomb⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_mono hsub
  · have h1 : LinearIndependent ℝ ((F26.CoxeterSystem.geometricRepresentation cs h) ∘
        (fun x : Δ => (x : B →₀ ℝ))) :=
      hli.map' (F26.CoxeterSystem.geometricRepresentation cs h) (LinearMap.ker_eq_bot.mpr (rep_inj cs h))
    let e : Δ ≃ (Δ.image (F26.CoxeterSystem.geometricRepresentation cs h)) :=
      Equiv.ofBijective (fun x : Δ => ⟨F26.CoxeterSystem.geometricRepresentation cs h x,
        Finset.mem_image_of_mem _ x.2⟩)
        ⟨fun a b hab => Subtype.ext (rep_inj cs h (congrArg Subtype.val hab)), fun y => by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    exact (linearIndependent_equiv' e rfl).mp h1
  · intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := hγ'
    obtain ⟨c, hc, hsum⟩ := hcomb γ hγ
    refine ⟨fun δ' => c (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ δ'), ?_, ?_⟩
    · intro δ' hδ'
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hδ'
      simp only [HXR5.rep_inv_rep]
      exact hc δ hδ
    · have key : ∑ δ' ∈ Δ.image (F26.CoxeterSystem.geometricRepresentation cs h),
          c (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ δ') • δ' =
          F26.CoxeterSystem.geometricRepresentation cs h (∑ δ ∈ Δ, c δ • δ) := by
        rw [Finset.sum_image (fun x _ y _ hxy => rep_inj cs h hxy), map_sum]
        refine Finset.sum_congr rfl (fun δ _ => ?_)
        rw [HXR5.rep_inv_rep, map_smul]
      rw [key]
      rcases hsum with hs | hs
      · left; rw [hs]
      · right; rw [hs, map_neg]

/-- Conjugation by `σ(h)` on the endomorphisms of `V`, a monoid map. -/
noncomputable def cj (cs : CoxeterSystem M W) (h : W) : Module.End ℝ (B →₀ ℝ) →* Module.End ℝ (B →₀ ℝ) where
  toFun a := (F26.CoxeterSystem.geometricRepresentation cs h).comp (a.comp (F26.CoxeterSystem.geometricRepresentation cs h⁻¹))
  map_one' := LinearMap.ext fun x => by
    show F26.CoxeterSystem.geometricRepresentation cs h (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ x) = x
    exact HXR5.rep_rep_inv cs h x
  map_mul' a b := LinearMap.ext fun x => by
    show F26.CoxeterSystem.geometricRepresentation cs h (a (b (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ x))) =
      F26.CoxeterSystem.geometricRepresentation cs h (a (F26.CoxeterSystem.geometricRepresentation cs h⁻¹
        (F26.CoxeterSystem.geometricRepresentation cs h (b (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ x)))))
    rw [HXR5.rep_inv_rep]

theorem refl_conj (cs : CoxeterSystem M W) (h : W) (γ : B →₀ ℝ) :
    cj cs h (D2.refl M γ) = D2.refl M (F26.CoxeterSystem.geometricRepresentation cs h γ) := by
  apply LinearMap.ext
  intro x
  have e1 := form_rep cs h γ γ
  have e2 : F26.CoxeterMatrix.geometricForm M (F26.CoxeterSystem.geometricRepresentation cs h γ) x =
      F26.CoxeterMatrix.geometricForm M γ (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ x) := by
    rw [← form_rep cs h γ (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ x), HXR5.rep_rep_inv]
  show F26.CoxeterSystem.geometricRepresentation cs h (D2.refl M γ (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ x)) =
    D2.refl M (F26.CoxeterSystem.geometricRepresentation cs h γ) x
  unfold D2.refl
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, map_sub, map_smul, HXR5.rep_rep_inv, e1, e2]

theorem odd_map (cs : CoxeterSystem M W) (h w : W) {Γ : Set (B →₀ ℝ)} (hΓ : D2.IsOddComp cs Set.univ w Γ) :
    D2.IsOddComp cs Set.univ (h * w * h⁻¹) (F26.CoxeterSystem.geometricRepresentation cs h '' Γ) := by
  classical
  obtain ⟨hcomp, ⟨Δ, hs, hob⟩, hinv, g, hg, hact⟩ := hΓ
  refine ⟨?_, ⟨Δ.image (F26.CoxeterSystem.geometricRepresentation cs h), simple_map cs h hs, ?_⟩, ?_,
    cj cs h g, ?_, ?_⟩
  · rw [zk_image]
    exact isComp_map cs h hcomp
  · rw [Finset.coe_image]
    exact hasOddBranch_iso (isoRoot cs h ↑Δ) hob
  · have e : ∀ x, F26.CoxeterSystem.geometricRepresentation cs (h * w * h⁻¹)
        (F26.CoxeterSystem.geometricRepresentation cs h x) =
        F26.CoxeterSystem.geometricRepresentation cs h (F26.CoxeterSystem.geometricRepresentation cs w x) :=
      fun x => by rw [HXR5.rep_mul, HXR5.rep_mul, HXR5.rep_inv_rep]
    rw [Set.image_image]
    simp only [e]
    rw [← Set.image_image (F26.CoxeterSystem.geometricRepresentation cs h)
      (F26.CoxeterSystem.geometricRepresentation cs w), hinv]
  · have h1 := Submonoid.mem_map_of_mem (cj cs h) hg
    rw [MonoidHom.map_mclosure, Set.image_image] at h1
    rw [Set.image_image]
    simp only [refl_conj] at h1
    exact h1
  · intro x hx
    rw [Submodule.span_image] at hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    show F26.CoxeterSystem.geometricRepresentation cs (h * w * h⁻¹) (F26.CoxeterSystem.geometricRepresentation cs h y) =
      F26.CoxeterSystem.geometricRepresentation cs h (g (F26.CoxeterSystem.geometricRepresentation cs h⁻¹
        (F26.CoxeterSystem.geometricRepresentation cs h y)))
    rw [HXR5.rep_inv_rep, ← hact y hy, HXR5.rep_mul, HXR5.rep_mul, HXR5.rep_inv_rep]

theorem odd_set (cs : CoxeterSystem M W) (h w : W) :
    {Γ | D2.IsOddComp cs Set.univ (h * w * h⁻¹) Γ} =
      (fun Γ => F26.CoxeterSystem.geometricRepresentation cs h '' Γ) '' {Γ | D2.IsOddComp cs Set.univ w Γ} := by
  ext Γ'
  constructor
  · intro hΓ'
    refine ⟨F26.CoxeterSystem.geometricRepresentation cs h⁻¹ '' Γ', ?_, ?_⟩
    · have := odd_map cs h⁻¹ (h * w * h⁻¹) hΓ'
      rwa [conj_back] at this
    · show F26.CoxeterSystem.geometricRepresentation cs h '' (F26.CoxeterSystem.geometricRepresentation cs h⁻¹ '' Γ') = Γ'
      rw [Set.image_image]
      simp only [HXR5.rep_rep_inv, Set.image_id']
  · rintro ⟨Γ, hΓ, rfl⟩
    exact odd_map cs h w hΓ

theorem branch_iff (cs : CoxeterSystem M W) (hconn : (F26.coxeterGraph M).Connected) (χ : Bicolouring cs) (e : Bool)
    (Γ : Set (B →₀ ℝ)) :
    D2.BranchInJ χ e Set.univ Γ ↔ (∃ b : (Set.univ : Set B), χ.colour b = e ∧
      D2.IsBranch ((F26.coxeterGraph M).induce Set.univ) b) ∧ ∃ γ ∈ Γ, γ ≠ 0 := by
  constructor
  · rintro ⟨b, hb, hbr, γ, hγ, i, hi, -⟩
    exact ⟨⟨b, hb, hbr⟩, γ, hγ, fun h0 => hi (by simp [h0])⟩
  · rintro ⟨⟨b, hb, hbr⟩, γ, hγ, hne⟩
    obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (Finsupp.ext (fun i => by simp [hcon i]))
    refine ⟨b, hb, hbr, γ, hγ, ⟨i, Set.mem_univ i⟩, hi, ?_⟩
    let f : F26.coxeterGraph M →g (F26.coxeterGraph M).induce Set.univ :=
      { toFun := fun x => ⟨x, Set.mem_univ x⟩, map_rel' := fun hxy => hxy }
    exact (hconn.preconnected b.1 i).map f

theorem branch_map (cs : CoxeterSystem M W) (hconn : (F26.coxeterGraph M).Connected) (χ : Bicolouring cs)
    (e : Bool) (h : W) (Γ : Set (B →₀ ℝ)) :
    D2.BranchInJ χ e Set.univ (F26.CoxeterSystem.geometricRepresentation cs h '' Γ) ↔
      D2.BranchInJ χ e Set.univ Γ := by
  rw [branch_iff cs hconn, branch_iff cs hconn]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, hne⟩
    exact ⟨γ, hγ, fun h0 => hne (by rw [h0, map_zero])⟩
  · rintro ⟨γ, hγ, hne⟩
    exact ⟨F26.CoxeterSystem.geometricRepresentation cs h γ, ⟨γ, hγ, rfl⟩,
      fun h0 => hne (rep_inj cs h (by rw [h0, map_zero]))⟩

end P2B

open Classical in
/-- `corr_J(w) = corr_J(w^g)`. -/
theorem p2conj_proof : P2Conj := by
  intro B W _ M _ _ cs hirr χ e w g
  obtain ⟨-, hconn⟩ := hirr
  have hdef : ∀ w' : W, D2.corrK χ e Set.univ w' =
      ∑ᶠ Γ ∈ {Γ | D2.IsOddComp cs Set.univ w' Γ}, (if D2.BranchInJ χ e Set.univ Γ then (-2 : ℤ) else 2) :=
    fun _ => rfl
  have hc : R0B.conj w g = g⁻¹ * w * g⁻¹⁻¹ := by
    show g⁻¹ * w * g = g⁻¹ * w * g⁻¹⁻¹
    rw [inv_inv]
  rw [hc, hdef, hdef, P2B.odd_set cs g⁻¹ w, finsum_mem_image]
  · apply finsum_mem_congr rfl
    intro Γ _
    simp only [P2B.branch_map cs hconn χ e g⁻¹ Γ]
  · intro Γ1 _ Γ2 _ h12
    exact (Set.image_injective.mpr (P2B.rep_inj cs g⁻¹)) h12

end D12S

namespace D12S

open F26

open Classical in
/-- step (c) for one component `Y = compZ M Z i0` of the diagram of `Z = Δ \ T` that holds a `*`-fixed node. -/
def P3Y : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i0 ∈ Δ \ T, (∃ l ∈ Δ \ T, l ∈ compZ M (Δ \ T) i0 ∧ starF cs wq l = l) →
    ∑ i ∈ (Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0 ∧ starF cs wq i = i), sgn (D0 χ e Δ) i =
      -2 * ∑ i ∈ (Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0 ∧ OddB cs wq (Δ \ T) i), sgn (D0 χ e Δ) i

open Classical in
/-- a component `Y` of the diagram of `Z` with a `*`-fixed node has an even number of nodes (Lemma 11.3 (e):
`Y^* = Y`, `u^g` maps `span Y` to itself without eigenvalue `±1`). -/
def P3Even : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i0 ∈ Δ \ T, (∃ l ∈ Δ \ T, l ∈ compZ M (Δ \ T) i0 ∧ starF cs wq l = l) →
    Even ((Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0)).card

open Classical in
/-- Lemma 11.8 on a component `Y` of the diagram of `Z` with a `*`-fixed node and an even number of nodes. -/
def P3D8 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i0 ∈ Δ \ T, (∃ l ∈ Δ \ T, l ∈ compZ M (Δ \ T) i0 ∧ starF cs wq l = l) →
    Even ((Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0)).card →
    ∑ i ∈ (Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0 ∧ starF cs wq i = i), sgn (D0 χ e Δ) i =
      -2 * ∑ i ∈ (Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0 ∧ OddB cs wq (Δ \ T) i), sgn (D0 χ e Δ) i

theorem p3Y_of (hE : P3Even) (h8 : P3D8) : P3Y := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i0 hi0 hex
  exact h8 B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i0 hi0 hex
    (hE B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i0 hi0 hex)

section Comp

variable {B : Type}

theorem compZ_eq {M : CoxeterMatrix B} {Z : Finset (B →₀ ℝ)} {i j : B →₀ ℝ} (hi : i ∈ Z) (hj : j ∈ Z) :
    j ∈ compZ M Z i ↔ compZ M Z j = compZ M Z i := by
  constructor
  · rintro ⟨hi', hj', hr⟩
    ext l
    constructor
    · rintro ⟨hj'', hl, hr2⟩
      exact ⟨hi', hl, hr.trans hr2⟩
    · rintro ⟨hi'', hl, hr2⟩
      exact ⟨hj', hl, hr.symm.trans hr2⟩
  · intro h
    rw [← h]
    exact ⟨hj, hj, SimpleGraph.Reachable.refl _⟩

open Classical in
/-- The sum over `Z` is the sum over the components of the diagram of `Z`; a component without a node with `P` gives
`0 = 0` when `Q` implies `P`. -/
theorem sum_by_comp (M : CoxeterMatrix B) (Z : Finset (B →₀ ℝ)) (P Q : (B →₀ ℝ) → Prop) [DecidablePred P]
    [DecidablePred Q] (f : (B →₀ ℝ) → ℤ) (hQP : ∀ i, Q i → P i)
    (hY : ∀ i0 ∈ Z, (∃ l ∈ Z, l ∈ compZ M Z i0 ∧ P l) →
      ∑ i ∈ Z.filter (fun i => i ∈ compZ M Z i0 ∧ P i), f i =
        -2 * ∑ i ∈ Z.filter (fun i => i ∈ compZ M Z i0 ∧ Q i), f i) :
    ∑ i ∈ Z.filter P, f i = -2 * ∑ i ∈ Z.filter Q, f i := by
  have hm1 : ∀ i ∈ Z.filter P, compZ M Z i ∈ Z.image (compZ M Z) :=
    fun i hi => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1
  have hm2 : ∀ i ∈ Z.filter Q, compZ M Z i ∈ Z.image (compZ M Z) :=
    fun i hi => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1
  rw [← Finset.sum_fiberwise_of_maps_to hm1, ← Finset.sum_fiberwise_of_maps_to hm2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hc
  have ef : ∀ (R : (B →₀ ℝ) → Prop) [DecidablePred R],
      (Z.filter R).filter (fun i => compZ M Z i = compZ M Z i0) = Z.filter (fun i => i ∈ compZ M Z i0 ∧ R i) := by
    intro R _
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi, hr⟩, hc⟩
      exact ⟨hi, (compZ_eq hi0 hi).mpr hc, hr⟩
    · rintro ⟨hi, hc, hr⟩
      exact ⟨⟨hi, hr⟩, (compZ_eq hi0 hi).mp hc⟩
  rw [Finset.sum_congr (ef P) (fun _ _ => rfl), Finset.sum_congr (ef Q) (fun _ _ => rfl)]
  by_cases hex : ∃ l ∈ Z, l ∈ compZ M Z i0 ∧ P l
  · exact hY i0 hi0 hex
  · have h1 : Z.filter (fun i => i ∈ compZ M Z i0 ∧ P i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi hP
      exact hex ⟨i, hi, hP.1, hP.2⟩
    have h2 : Z.filter (fun i => i ∈ compZ M Z i0 ∧ Q i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi hQ
      exact hex ⟨i, hi, hQ.1, hQP i hQ.2⟩
    rw [h1, h2]
    simp

end Comp

open Classical in

theorem p3_of_p3Y (h3 : P3Y) : P3Comp := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit
  apply sum_by_comp M (Δ \ T) (fun i => starF cs wq i = i) (fun i => OddB cs wq (Δ \ T) i) (sgn (D0 χ e Δ))
  · intro i hi
    obtain ⟨hii, hfix, -⟩ := hi
    exact hfix i hii
  · intro i0 hi0 hex
    exact h3 B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i0 hi0 hex

theorem p3_of_split (hE : P3Even) (h8 : P3D8) : P3Comp := p3_of_p3Y (p3Y_of hE h8)

end D12S

namespace D12S

namespace P3E

open Matrix

/-- a linear map `T` that maps the span of a linearly independent finite set `Y` to
itself, keeps an anisotropic bilinear form on `Y`, and has no eigenvector for `1` or `-1` in `span Y`: then `|Y|` is even.
(Gram matrix `G`, matrix `A` of `T`: `Aᵀ G A = G`; for `|Y|` odd, `det (A - 1) (1 + det A) = 0` and
`det (A + 1) (1 - det A) = 0`, so `A` has the eigenvalue `1` or `-1`.) -/
theorem even_card_of_isometry {V : Type} [AddCommGroup V] [Module ℝ V] (F : LinearMap.BilinForm ℝ V)
    (Y : Finset V) (hli : LinearIndependent ℝ (fun x : Y => (x : V)))
    (hanis : ∀ x : V, F x x = 0 → x = 0)
    (T : V →ₗ[ℝ] V) (hT : ∀ i ∈ Y, T i ∈ Submodule.span ℝ (Y : Set V))
    (hiso : ∀ a ∈ Y, ∀ b ∈ Y, F (T a) (T b) = F a b)
    (hfix : ∀ x ∈ Submodule.span ℝ (Y : Set V), T x = x → x = 0)
    (hneg : ∀ x ∈ Submodule.span ℝ (Y : Set V), T x = -x → x = 0) : Even Y.card := by
  classical
  have hspan : Submodule.span ℝ (Y : Set V) = Submodule.span ℝ (Set.range (fun x : Y => (x : V))) := by
    rw [Subtype.range_coe_subtype]
    rfl
  have hcoef : ∀ j : Y, ∃ c : Y → ℝ, ∑ i, c i • (i : V) = T (j : V) := by
    intro j
    have h := hT j j.2
    rw [hspan] at h
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  choose A' hA' using hcoef
  let A : Matrix Y Y ℝ := fun i j => A' j i
  have hA : ∀ j : Y, T (j : V) = ∑ i, A i j • (i : V) := fun j => (hA' j).symm
  let G : Matrix Y Y ℝ := fun i j => F (i : V) (j : V)
  have hli' := Fintype.linearIndependent_iff.mp hli
  -- `T` on a combination
  have hTc : ∀ c : Y → ℝ, T (∑ i, c i • (i : V)) = ∑ l, (A *ᵥ c) l • (l : V) := by
    intro c
    simp only [map_sum, map_smul, hA, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [mul_comm]
  have hmem : ∀ c : Y → ℝ, ∑ i, c i • (i : V) ∈ Submodule.span ℝ (Y : Set V) := by
    intro c
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span i.2))
  -- the Gram matrix is invertible
  have hG : G.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hc0
    have hrow : ∀ i : Y, F (i : V) (∑ l, c l • (l : V)) = 0 := by
      intro i
      have e : F (i : V) (∑ l, c l • (l : V)) = (G *ᵥ c) i := by
        simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, G]
        exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
      rw [e, hc]
      rfl
    have hx : ∑ i, c i • (i : V) = 0 := by
      apply hanis
      rw [LinearMap.map_sum₂]
      apply Finset.sum_eq_zero
      intro i _
      rw [LinearMap.map_smul₂, hrow i, smul_zero]
    funext i
    exact hli' c hx i
  -- `Aᵀ G A = G`
  have hAGA : Aᵀ * G * A = G := by
    ext j k
    have h1 := hiso (j : V) j.2 (k : V) k.2
    rw [hA j, hA k] at h1
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [G]
    rw [← h1]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  by_contra hodd
  have hodd' : Odd (Fintype.card Y) := by
    rw [Fintype.card_coe]
    exact Nat.not_even_iff_odd.mp hodd
  have hneg1 : ∀ N : Matrix Y Y ℝ, (-N).det = -N.det := fun N => by
    rw [Matrix.det_neg, hodd'.neg_one_pow, neg_one_mul]
  have e1 : G * (A - 1) = (1 - Aᵀ) * G * A := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hAGA]
  have e2 : G * (A + 1) = (1 + Aᵀ) * G * A := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, hAGA]
  have t1 : (1 - Aᵀ).det = -(A - 1).det := by
    have : (1 - Aᵀ) = (-(A - 1))ᵀ := by
      rw [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_one, neg_sub]
    rw [this, Matrix.det_transpose, hneg1]
  have t2 : (1 + Aᵀ).det = (A + 1).det := by
    have : (1 + Aᵀ) = (A + 1)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one, add_comm]
    rw [this, Matrix.det_transpose]
  have d1 : G.det * (A - 1).det = (1 - Aᵀ).det * G.det * A.det := by
    rw [← Matrix.det_mul, e1, Matrix.det_mul, Matrix.det_mul]
  have d2 : G.det * (A + 1).det = (1 + Aᵀ).det * G.det * A.det := by
    rw [← Matrix.det_mul, e2, Matrix.det_mul, Matrix.det_mul]
  rw [t1] at d1
  rw [t2] at d2
  have f1 : (A - 1).det * (1 + A.det) = 0 := by
    have : G.det * ((A - 1).det * (1 + A.det)) = 0 := by linear_combination d1
    exact (mul_eq_zero.mp this).resolve_left hG
  have f2 : (A + 1).det * (1 - A.det) = 0 := by
    have : G.det * ((A + 1).det * (1 - A.det)) = 0 := by linear_combination d2
    exact (mul_eq_zero.mp this).resolve_left hG
  by_cases h1 : (A - 1).det = 0
  · obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
    apply hc0
    have hAc : A *ᵥ c = c := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hc
      exact hc
    have hx := hfix _ (hmem c) (by rw [hTc, hAc])
    funext i
    exact hli' c hx i
  · have hdet : A.det = -1 := by
      have := (mul_eq_zero.mp f1).resolve_left h1
      linarith
    have h2 : (A + 1).det = 0 := by
      rw [hdet] at f2
      have : (A + 1).det * 2 = 0 := by linarith
      linarith
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h2
    apply hc0
    have hAc : A *ᵥ c = -c := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have hx := hneg _ (hmem c) (by
      rw [hTc, hAc, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Pi.neg_apply, neg_smul])
    funext i
    exact hli' c hx i

end P3E

end D12S

namespace D12S

open F26

namespace P3V

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

/-- Reachability in `rootGraph M S` is kept by an injective map of `S` into itself that keeps the form. -/
theorem reach_fun (f : (B →₀ ℝ) → (B →₀ ℝ)) (hinj : Function.Injective f)
    (hform : ∀ x y, F26.CoxeterMatrix.geometricForm M (f x) (f y) = F26.CoxeterMatrix.geometricForm M x y)
    {S : Set (B →₀ ℝ)} (hS : ∀ x ∈ S, f x ∈ S) {a b a' b' : S} (ha : (a' : B →₀ ℝ) = f a)
    (hb : (b' : B →₀ ℝ) = f b) (h : (D2.rootGraph M S).Reachable a b) :
    (D2.rootGraph M S).Reachable a' b' := by
  let φ : D2.rootGraph M S →g D2.rootGraph M S :=
    { toFun := fun x => ⟨f x, hS x x.2⟩
      map_rel' := by
        intro x y hxy
        unfold D2.rootGraph at hxy ⊢
        rw [SimpleGraph.fromRel_adj] at hxy ⊢
        obtain ⟨hne, hr⟩ := hxy
        refine ⟨fun he => hne (Subtype.ext (hinj (congrArg Subtype.val he))), ?_⟩
        rcases hr with hr | hr
        · left
          show F26.CoxeterMatrix.geometricForm M (f x) (f y) ≠ 0
          rw [hform]
          exact hr
        · right
          show F26.CoxeterMatrix.geometricForm M (f y) (f x) ≠ 0
          rw [hform]
          exact hr }
  have e1 : a' = ⟨f a, hS a a.2⟩ := Subtype.ext ha
  have e2 : b' = ⟨f b, hS b b.2⟩ := Subtype.ext hb
  rw [e1, e2]
  exact h.map φ

open Classical in
/-- The cone on the `e_i`, `i ∈ T`, determines `T` (the `e_i` are dual to the `δ_i`). -/
theorem cone_inj {ev : (B →₀ ℝ) → (B →₀ ℝ)} {Δ T T' : Finset (B →₀ ℝ)} (hT : T ⊆ Δ) (hT' : T' ⊆ Δ)
    (hdual : ∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0)
    (h : coneT ev T = coneT ev T') : T ⊆ T' := by
  intro i hi
  have hmem : ev i ∈ coneT ev T := by
    refine ⟨fun l => if l = i then 1 else 0, fun l _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [ite_smul, Finset.sum_ite_eq', hi]
  rw [h] at hmem
  obtain ⟨c, -, hc⟩ := hmem
  by_contra hi'
  have h1 : E1.formP M i (ev i) = 1 := by rw [hdual i (hT hi) i (hT hi), if_pos rfl]
  have h0 : ∑ l ∈ T', c l * E1.formP M i (ev l) = 0 := Finset.sum_eq_zero (fun l hl => by
    rw [hdual i (hT hi) l (hT' hl), if_neg (fun hil => hi' (by rw [hil]; exact hl)), mul_zero])
  rw [hc, HXR5.fP_sum_right, h0] at h1
  exact zero_ne_one h1

end P3V

open Classical in
/-- a component `Y` of the diagram of `Z` with a `*`-fixed node has an even number of nodes. -/
theorem p3even_proof : P3Even := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i0 hi0 hex
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit
  obtain ⟨-, -, -, -, -, -, h45⟩ := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  obtain ⟨T', hT'Δ, hT'cone, -, -, -, h5⟩ := h45 D hD g hg hgD
  have hTT : T' = T := by
    have hc : coneT ev T' = coneT ev T := hT'cone.symm.trans hTcone
    exact Finset.Subset.antisymm (P3V.cone_inj hT'Δ hTΔ hdual hc) (P3V.cone_inj hTΔ hT'Δ hdual hc.symm)
  subst hTT
  dsimp only at h5
  obtain ⟨-, hno1, hnom1, ⟨κ, hκ, yy, hyy, hug⟩, -⟩ := h5

  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).mp (hΔ.1 hδ)
  have hΔroot : ∀ δ ∈ Δ, δ ∈ roots cs := fun δ hδ => (hΔP δ hδ).1.1
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  have hwqn : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      E1.formP M (CoxeterSystem.geometricRepresentation cs wq γ) ρ < 0 := by
    intro γ hγ hpos
    have h := ((hPos _).mp (hwq.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩))).2
    rw [HXR2Aux.formP_neg_left] at h
    linarith
  have hstarΔ : ∀ i ∈ Δ, starF cs wq i ∈ Δ := HXD3Lib.star_mem q ρ hreg Δ hΔP hΔ.2.1 hgen wq hwq.1 hwqn
  have hsq : wq⁻¹ = wq := HXD3Lib.longest_sq q ρ hreg wq hwq.1 hwqn
  have hstst : ∀ x, starF cs wq (starF cs wq x) = x := by
    intro x
    have h := HXR5.rep_rep_inv cs wq x
    rw [hsq] at h
    unfold starF
    rw [map_neg, neg_neg, h]
  have hstinj : Function.Injective (starF cs wq) := by
    intro a b hab
    rw [← hstst a, hab, hstst b]
  have hstform : ∀ a b, F26.CoxeterMatrix.geometricForm M (starF cs wq a) (starF cs wq b) =
      F26.CoxeterMatrix.geometricForm M a b := by
    intro a b
    simp only [starF, map_neg, LinearMap.neg_apply, neg_neg]
    exact F26.Glue.geometricForm_geometricRepresentation cs wq a b
  -- `*` maps `Z` to `Z`
  have hstZ : ∀ i ∈ Δ \ T', starF cs wq i ∈ Δ \ T' := by
    intro i hi
    obtain ⟨hiΔ, hiT⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨hstarΔ i hiΔ, fun hsT => hiT ?_⟩
    have h1 := hTstar _ hsT
    rw [hstst] at h1
    rw [h1]
    exact hsT
  have hstZs : ∀ x ∈ (↑(Δ \ T') : Set (B →₀ ℝ)), starF cs wq x ∈ (↑(Δ \ T') : Set (B →₀ ℝ)) :=
    fun x hx => hstZ x hx
  -- `*` maps `Y` to `Y`
  obtain ⟨l, hlZ, hlY, hlfix⟩ := hex
  have hstY : ∀ i, i ∈ compZ M (Δ \ T') i0 → starF cs wq i ∈ compZ M (Δ \ T') i0 := by
    rintro i ⟨hi0', hi', hr⟩
    obtain ⟨hi0'', hl', hrl⟩ := hlY
    have r1 : (D2.rootGraph M (↑(Δ \ T') : Set (B →₀ ℝ))).Reachable ⟨starF cs wq i0, hstZs i0 hi0'⟩
        ⟨starF cs wq i, hstZs i hi'⟩ := P3V.reach_fun (starF cs wq) hstinj hstform hstZs rfl rfl hr
    have r2 : (D2.rootGraph M (↑(Δ \ T') : Set (B →₀ ℝ))).Reachable ⟨starF cs wq i0, hstZs i0 hi0'⟩
        ⟨l, hl'⟩ := P3V.reach_fun (starF cs wq) hstinj hstform hstZs rfl hlfix.symm hrl
    -- i0 ~ l ~ i0^*  and  i0^* ~ i^*
    exact ⟨hi0', hstZs i hi', hrl.trans (r2.symm.trans r1)⟩
  -- the nodes of `Y`
  set Yf : Finset (B →₀ ℝ) := (Δ \ T').filter (fun i => i ∈ compZ M (Δ \ T') i0) with hYf
  have hYfZ : Yf ⊆ Δ \ T' := Finset.filter_subset _ _
  have hYfΔ : Yf ⊆ Δ := fun x hx => (Finset.mem_sdiff.mp (hYfZ hx)).1
  have hmemY : ∀ i, i ∈ Yf ↔ i ∈ Δ \ T' ∧ i ∈ compZ M (Δ \ T') i0 := fun i => Finset.mem_filter
  have hli : LinearIndependent ℝ (fun x : Yf => (x : B →₀ ℝ)) :=
    hΔ.2.1.comp (fun x : Yf => (⟨x, hYfΔ x.2⟩ : Δ)) (fun a b hab => by
      have h := congrArg Subtype.val hab
      exact Subtype.ext h)
  have hspanZ : Submodule.span ℝ (↑Yf : Set (B →₀ ℝ)) ≤ Submodule.span ℝ (↑(Δ \ T') : Set (B →₀ ℝ)) :=
    Submodule.span_mono (Finset.coe_subset.mpr hYfZ)
  -- a node of `Z` outside `Y` is orthogonal to `Y`
  have horth : ∀ i ∈ Δ \ T', i ∉ Yf → ∀ x ∈ Yf, E1.formP M i x = 0 := by
    intro i hi hiY x hx
    by_contra hne
    have hne' : i ≠ x := fun hix => hiY (hix ▸ hx)
    rw [hmemY] at hx
    obtain ⟨-, hi0', hx', hr⟩ := hx
    apply hiY
    rw [hmemY]
    refine ⟨hi, hi0', hi, ?_⟩
    have hadj : (D2.rootGraph M (↑(Δ \ T') : Set (B →₀ ℝ))).Adj ⟨x, hx'⟩ ⟨i, hi⟩ := by
      unfold D2.rootGraph
      rw [SimpleGraph.fromRel_adj]
      refine ⟨fun h => hne' (congrArg Subtype.val h).symm, Or.inr ?_⟩
      show F26.CoxeterMatrix.geometricForm M i x ≠ 0
      intro h0
      apply hne
      rw [HXD11T.fP_def, h0, mul_zero]
    exact hr.trans hadj.reachable
  -- the reflections in `δ_i`, `i ∈ Z`, map `span Y` to itself
  have hrefl : ∀ i ∈ Δ \ T', ∀ x ∈ Yf, D2.refl M i x ∈ Submodule.span ℝ (↑Yf : Set (B →₀ ℝ)) := by
    intro i hi x hx
    have hiroot : i ∈ roots cs := hΔroot i (Finset.mem_sdiff.mp hi).1
    rw [HXD3Lib.refl_apply_root hiroot]
    by_cases hiY : i ∈ Yf
    · exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.smul_mem _ _ (Submodule.subset_span hiY))
    · rw [horth i hi hiY x hx, zero_smul, sub_zero]
      exact Submodule.subset_span hx
  have hreflinv : ∀ (r : W) (i : B →₀ ℝ), i ∈ Δ \ T' → CoxeterSystem.geometricRepresentation cs r = D2.refl M i →
      ∀ x, CoxeterSystem.geometricRepresentation cs r⁻¹ x = D2.refl M i x := by
    intro r i hi hr x
    have hiroot : i ∈ roots cs := hΔroot i (Finset.mem_sdiff.mp hi).1
    have h1 := HXR5.rep_inv_rep cs r (D2.refl M i x)
    rw [hr, HXD3Lib.refl_invol hiroot] at h1
    exact h1
  have hW : ∀ r ∈ Subgroup.closure {r : W | ∃ i ∈ Δ \ T', CoxeterSystem.geometricRepresentation cs r = D2.refl M i},
      Submodule.span ℝ (↑Yf : Set (B →₀ ℝ)) ≤
          (Submodule.span ℝ (↑Yf : Set (B →₀ ℝ))).comap (CoxeterSystem.geometricRepresentation cs r) ∧
        Submodule.span ℝ (↑Yf : Set (B →₀ ℝ)) ≤
          (Submodule.span ℝ (↑Yf : Set (B →₀ ℝ))).comap (CoxeterSystem.geometricRepresentation cs r⁻¹) := by
    intro r hr
    induction hr using Subgroup.closure_induction with
    | mem r hr =>
      obtain ⟨i, hi, hri⟩ := hr
      constructor
      · rw [Submodule.span_le]
        intro x hx
        rw [SetLike.mem_coe, Submodule.mem_comap, hri]
        exact hrefl i hi x hx
      · rw [Submodule.span_le]
        intro x hx
        rw [SetLike.mem_coe, Submodule.mem_comap, hreflinv r i hi hri x]
        exact hrefl i hi x hx
    | one =>
      constructor
      · intro x hx
        rw [Submodule.mem_comap, F26.Glue.geometricRepresentation_one_apply]
        exact hx
      · intro x hx
        rw [Submodule.mem_comap, inv_one, F26.Glue.geometricRepresentation_one_apply]
        exact hx
    | mul a b _ _ ha hb =>
      constructor
      · intro x hx
        rw [Submodule.mem_comap, HXR5.rep_mul]
        exact ha.1 (hb.1 hx)
      · intro x hx
        rw [Submodule.mem_comap, mul_inv_rev, HXR5.rep_mul]
        exact hb.2 (ha.2 hx)
    | inv a _ ha =>
      rw [inv_inv]
      exact ⟨ha.2, ha.1⟩
  -- `κ` maps `span Y` to itself
  have hκY : Submodule.span ℝ (↑Yf : Set (B →₀ ℝ)) ≤ (Submodule.span ℝ (↑Yf : Set (B →₀ ℝ))).comap κ := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_comap, hκ x (hYfZ hx)]
    apply Submodule.subset_span
    rw [Finset.mem_coe, hmemY] at hx ⊢
    exact ⟨hstZ x hx.1, hstY x hx.2⟩

  apply P3E.even_card_of_isometry (F26.CoxeterMatrix.geometricForm M) Yf hli
    (T := CoxeterSystem.geometricRepresentation cs (R0B.conj u g))
  · intro x hx
    by_contra hne
    have h := HXR5.fP_pos cs x hne
    rw [HXD11T.fP_def, hx, mul_zero] at h
    exact lt_irrefl _ h
  · intro i hi
    have hiZ : i ∈ Submodule.span ℝ (↑(Δ \ T') : Set (B →₀ ℝ)) := hspanZ (Submodule.subset_span hi)
    have h1 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) i =
        -(κ (CoxeterSystem.geometricRepresentation cs yy i)) := hug i hiZ
    rw [h1]
    apply Submodule.neg_mem
    exact hκY ((hW yy hyy).1 (Submodule.subset_span hi))
  · intro a _ b _
    exact F26.Glue.geometricForm_geometricRepresentation cs (R0B.conj u g) a b
  · intro x hx hfx
    exact hno1 x (hspanZ hx) hfx
  · intro x hx hfx
    exact hnom1 x (hspanZ hx) hfx

end D12S

namespace D12S

open F26

/-- TransportF: -/
def TransportF : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ (Δ : Finset (B →₀ ℝ)), S4.IsSimpleOfDq χ e q Δ →
    ∃ ι : (B →₀ ℝ) → B, Set.InjOn ι (↑Δ : Set (B →₀ ℝ)) ∧
      ∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i l = E1.formP M (simpleRoot (ι i)) (simpleRoot (ι l))

open HXD7C1 HXD11T Classical in
theorem transportF_proof : TransportF := by
  intro B W hF M hG hFin cs hirr hn χ e q hq Δ hSimp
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
  have hCS : CS (Pg (R0.PhiQ cs q) g0) Δ := by
    rw [← hPos]; exact hSimp
  exact transport_core (cs := cs) q g0 hg0 Δ hCS

end D12S

namespace D12S

open F26

open Classical in
/-- a map `s` of `Y` to itself that is an involution and keeps the form; signs `σ = ±1` on
the `s`-fixed points that alternate on joined `s`-fixed points.  Then the sum of `σ` over the `s`-fixed points of `Y` is
`-2` times the sum of `σ` over the points `a` of `Y` such that `s` is the identity on `Y`, `a` is a branch node of the
graph of `Y` and its three arms have an odd number of nodes each. -/
def P3G : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M →
    ∀ (Y : Finset (B →₀ ℝ)) (ι : (B →₀ ℝ) → B), Set.InjOn ι (↑Y : Set (B →₀ ℝ)) →
    (∀ a ∈ Y, ∀ b ∈ Y, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b))) →
    (D2.rootGraph M (↑Y : Set (B →₀ ℝ))).Connected → Even Y.card →
    ∀ s : (B →₀ ℝ) → (B →₀ ℝ), (∀ a ∈ Y, s a ∈ Y) → (∀ a ∈ Y, s (s a) = a) →
    (∀ a ∈ Y, ∀ b ∈ Y, E1.formP M (s a) (s b) = E1.formP M a b) →
    ∀ σ : (B →₀ ℝ) → ℤ, (∀ a ∈ Y, s a = a → σ a = 1 ∨ σ a = -1) →
    (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → s a = a → s b = b → E1.formP M a b ≠ 0 → σ a = -σ b) →
    ∑ a ∈ Y.filter (fun a => s a = a), σ a =
      -2 * ∑ a ∈ Y.filter (fun a => ∃ ha : a ∈ (↑Y : Set (B →₀ ℝ)), (∀ l ∈ (↑Y : Set (B →₀ ℝ)), s l = l) ∧
        D2.IsBranch (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) ⟨a, ha⟩ ∧
        Nat.card (D2.Arm (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) ⟨a, ha⟩) = 3 ∧
        ∀ A : D2.Arm (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) ⟨a, ha⟩, Odd A.supp.ncard), σ a

open Classical in
/-- the component `Y` of the diagram of `Z` (connected, even by hypothesis), carried into the diagram of
`W` by TransportF, with `s = *` (it maps `Y` to itself as `Y` holds a `*`-fixed node) and `σ` (alternating on joined
`*`-fixed nodes of `Δ_Ψ ⊇ Z`, Lemmas 11.4 (b) and 11.7 (b)). -/
theorem p3d8_of (hG : P3G) : P3D8 := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i0 hi0 hex heven
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit
  -- Lemma 11.4 (b): `Z ⊆ Δ_Ψ`; Lemma 11.7 (b): alternation on `Δ_Ψ`
  obtain ⟨-, -, -, -, -, hZ, -, -⟩ := D4.unitProof_D4 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual D hD g hg T hTΔ
    hTcone C hC hCD S g' hfree hnew hg' hreal hface y hy v hv
  have hZΨ : ∀ l ∈ Δ \ T, l ∈ Δ.filter (fun l => E1.formP M l v = 0) := hZ
  have h7 := D7.unitProof_D7 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  dsimp only at h7
  have h7' := h7 D hD g hg T hTΔ hTcone C hC hCD S g' hfree hnew hg' hreal hface y hy v hv
  obtain ⟨-, -, h7b⟩ := h7'
  -- the transport of `Δ`
  obtain ⟨ι, hinj, hform⟩ := transportF_proof B W M cs hirr hcard χ e q hq Δ hΔ

  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).mp (hΔ.1 hδ)
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  have hwqn : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      E1.formP M (CoxeterSystem.geometricRepresentation cs wq γ) ρ < 0 := by
    intro γ hγ hpos
    have h := ((hPos _).mp (hwq.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩))).2
    rw [HXR2Aux.formP_neg_left] at h
    linarith
  have hstarΔ : ∀ i ∈ Δ, starF cs wq i ∈ Δ := HXD3Lib.star_mem q ρ hreg Δ hΔP hΔ.2.1 hgen wq hwq.1 hwqn
  have hsq : wq⁻¹ = wq := HXD3Lib.longest_sq q ρ hreg wq hwq.1 hwqn
  have hstst : ∀ x, starF cs wq (starF cs wq x) = x := by
    intro x
    have h := HXR5.rep_rep_inv cs wq x
    rw [hsq] at h
    unfold starF
    rw [map_neg, neg_neg, h]
  have hstinj : Function.Injective (starF cs wq) := by
    intro a b hab
    rw [← hstst a, hab, hstst b]
  have hstform : ∀ a b, F26.CoxeterMatrix.geometricForm M (starF cs wq a) (starF cs wq b) =
      F26.CoxeterMatrix.geometricForm M a b := by
    intro a b
    simp only [starF, map_neg, LinearMap.neg_apply, neg_neg]
    exact F26.Glue.geometricForm_geometricRepresentation cs wq a b
  have hstZ : ∀ i ∈ Δ \ T, starF cs wq i ∈ Δ \ T := by
    intro i hi
    obtain ⟨hiΔ, hiT⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨hstarΔ i hiΔ, fun hsT => hiT ?_⟩
    have h1 := hTstar _ hsT
    rw [hstst] at h1
    rw [h1]
    exact hsT
  have hstZs : ∀ x ∈ (↑(Δ \ T) : Set (B →₀ ℝ)), starF cs wq x ∈ (↑(Δ \ T) : Set (B →₀ ℝ)) :=
    fun x hx => hstZ x hx
  obtain ⟨l, hlZ, hlY, hlfix⟩ := hex
  have hstY : ∀ i, i ∈ compZ M (Δ \ T) i0 → starF cs wq i ∈ compZ M (Δ \ T) i0 := by
    rintro i ⟨hi0', hi', hr⟩
    obtain ⟨hi0'', hl', hrl⟩ := hlY
    have r1 : (D2.rootGraph M (↑(Δ \ T) : Set (B →₀ ℝ))).Reachable ⟨starF cs wq i0, hstZs i0 hi0'⟩
        ⟨starF cs wq i, hstZs i hi'⟩ := P3V.reach_fun (starF cs wq) hstinj hstform hstZs rfl rfl hr
    have r2 : (D2.rootGraph M (↑(Δ \ T) : Set (B →₀ ℝ))).Reachable ⟨starF cs wq i0, hstZs i0 hi0'⟩
        ⟨l, hl'⟩ := P3V.reach_fun (starF cs wq) hstinj hstform hstZs rfl hlfix.symm hrl
    exact ⟨hi0', hstZs i hi', hrl.trans (r2.symm.trans r1)⟩
  -- the nodes of `Y`
  set Yf : Finset (B →₀ ℝ) := (Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0) with hYf
  have hmemY : ∀ i, i ∈ Yf ↔ i ∈ Δ \ T ∧ i ∈ compZ M (Δ \ T) i0 := fun i => Finset.mem_filter
  have hYfΔ : ∀ x ∈ Yf, x ∈ Δ := fun x hx => (Finset.mem_sdiff.mp ((hmemY x).mp hx).1).1
  have hi0Y : i0 ∈ Yf := (hmemY i0).mpr ⟨hi0, hi0, hi0, SimpleGraph.Reachable.refl _⟩
  have hcompY : ∀ i ∈ Yf, compZ M (Δ \ T) i = (↑Yf : Set (B →₀ ℝ)) := by
    intro i hi
    obtain ⟨hiZ, hic⟩ := (hmemY i).mp hi
    rw [(compZ_eq hi0 hiZ).mp hic]
    ext x
    constructor
    · intro hx
      obtain ⟨h0, hxZ, hr⟩ := hx
      exact (hmemY x).mpr ⟨hxZ, h0, hxZ, hr⟩
    · intro hx
      exact ((hmemY x).mp hx).2
  -- `Y` is connected
  have hwalk : ∀ (a b : (↑(Δ \ T) : Set (B →₀ ℝ))) (p : (D2.rootGraph M (↑(Δ \ T) : Set (B →₀ ℝ))).Walk a b)
      (ha : (a : B →₀ ℝ) ∈ Yf), ∃ hb : (b : B →₀ ℝ) ∈ Yf,
        (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a c b hadj p ih =>
      intro ha
      have hc : (c : B →₀ ℝ) ∈ Yf := by
        obtain ⟨-, h0, ha', hr⟩ := (hmemY _).mp ha
        exact (hmemY _).mpr ⟨c.2, h0, c.2, hr.trans hadj.reachable⟩
      obtain ⟨hb, hr⟩ := ih hc
      refine ⟨hb, SimpleGraph.Reachable.trans ?_ hr⟩
      apply SimpleGraph.Adj.reachable
      unfold D2.rootGraph at hadj ⊢
      rw [SimpleGraph.fromRel_adj] at hadj ⊢
      refine ⟨fun h => hadj.1 ?_, hadj.2⟩
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  have hfrom0 : ∀ x : (↑Yf : Set (B →₀ ℝ)),
      (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Reachable ⟨i0, hi0Y⟩ x := by
    intro x
    obtain ⟨-, h0, hx', hr⟩ := (hmemY _).mp x.2
    obtain ⟨p⟩ := hr
    obtain ⟨hb, hr2⟩ := hwalk _ _ p hi0Y
    exact hr2
  have hconn : (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨fun x z => (hfrom0 x).symm.trans (hfrom0 z), ⟨⟨i0, hi0Y⟩⟩⟩

  have hinjY : Set.InjOn ι (↑Yf : Set (B →₀ ℝ)) := fun a ha b hb h => hinj (hYfΔ a ha) (hYfΔ b hb) h
  have hformY : ∀ a ∈ Yf, ∀ b ∈ Yf, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b)) :=
    fun a ha b hb => hform a (hYfΔ a ha) b (hYfΔ b hb)
  have hsY : ∀ a ∈ Yf, starF cs wq a ∈ Yf := by
    intro a ha
    obtain ⟨haZ, hac⟩ := (hmemY a).mp ha
    exact (hmemY _).mpr ⟨hstZ a haZ, hstY a hac⟩
  have hssY : ∀ a ∈ Yf, starF cs wq (starF cs wq a) = a := fun a _ => hstst a
  have hsform : ∀ a ∈ Yf, ∀ b ∈ Yf, E1.formP M (starF cs wq a) (starF cs wq b) = E1.formP M a b := by
    intro a _ b _
    rw [HXD11T.fP_def, HXD11T.fP_def, hstform]
  have hsgn : ∀ a ∈ Yf, starF cs wq a = a → sgn (D0 χ e Δ) a = 1 ∨ sgn (D0 χ e Δ) a = -1 := by
    intro a _ _
    unfold sgn
    split_ifs
    · right; rfl
    · left; rfl
  have halt : ∀ a ∈ Yf, ∀ b ∈ Yf, a ≠ b → starF cs wq a = a → starF cs wq b = b → E1.formP M a b ≠ 0 →
      sgn (D0 χ e Δ) a = -sgn (D0 χ e Δ) b := by
    intro a ha b hb hab hsa hsb hfab
    have haΨ := hZΨ a ((hmemY a).mp ha).1
    have hbΨ := hZΨ b ((hmemY b).mp hb).1
    rcases h7b a haΨ b hbΨ hab hsa hsb hfab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : a ∈ D0 χ e Δ := h1
      have h2' : b ∉ D0 χ e Δ := h2
      simp only [sgn, if_pos h1', if_neg h2', neg_neg]
    · have h1' : b ∈ D0 χ e Δ := h1
      have h2' : a ∉ D0 χ e Δ := h2
      simp only [sgn, if_pos h1', if_neg h2', neg_neg]
  -- the two sums as sums over `Y`
  have hOdd : ∀ i ∈ Yf, OddB cs wq (Δ \ T) i ↔ ∃ ha : i ∈ (↑Yf : Set (B →₀ ℝ)),
      (∀ l ∈ (↑Yf : Set (B →₀ ℝ)), starF cs wq l = l) ∧
      D2.IsBranch (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))) ⟨i, ha⟩ ∧
      Nat.card (D2.Arm (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))) ⟨i, ha⟩) = 3 ∧
      ∀ A : D2.Arm (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))) ⟨i, ha⟩, Odd A.supp.ncard := by
    intro i hi
    unfold OddB
    rw [hcompY i hi]
  have eL : (Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0 ∧ starF cs wq i = i) =
      Yf.filter (fun a => starF cs wq a = a) := by
    ext x
    simp only [Finset.mem_filter, hmemY, and_assoc]
  have eR : (Δ \ T).filter (fun i => i ∈ compZ M (Δ \ T) i0 ∧ OddB cs wq (Δ \ T) i) =
      Yf.filter (fun a => ∃ ha : a ∈ (↑Yf : Set (B →₀ ℝ)), (∀ l ∈ (↑Yf : Set (B →₀ ℝ)), starF cs wq l = l) ∧
        D2.IsBranch (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))) ⟨a, ha⟩ ∧
        Nat.card (D2.Arm (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))) ⟨a, ha⟩) = 3 ∧
        ∀ A : D2.Arm (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))) ⟨a, ha⟩, Odd A.supp.ncard) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxZ, hxc, hodd⟩
      have hxY : x ∈ Yf := (hmemY x).mpr ⟨hxZ, hxc⟩
      exact ⟨hxY, (hOdd x hxY).mp hodd⟩
    · rintro ⟨hxY, hodd⟩
      obtain ⟨hxZ, hxc⟩ := (hmemY x).mp hxY
      exact ⟨hxZ, hxc, (hOdd x hxY).mpr hodd⟩
  rw [Finset.sum_congr eL (fun _ _ => rfl), Finset.sum_congr eR (fun _ _ => rfl)]
  exact hG B W M cs hirr Yf ι hinjY hformY hconn heven (starF cs wq) hsY hssY hsform (sgn (D0 χ e Δ)) hsgn halt

theorem p3_of_p3G (hG : P3G) : P3Comp := p3_of_split p3even_proof (p3d8_of hG)

end D12S

namespace D12S

open F26

namespace P3GA

/-- `π / m ∈ [0, π]` for a natural number `m` (`π / 0 = 0`). -/
theorem mem_Icc (m : ℕ) : Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp [Real.pi_pos.le]
  · exact ⟨div_nonneg Real.pi_pos.le (Nat.cast_nonneg m),
      div_le_self Real.pi_pos.le (by exact_mod_cast hpos)⟩

/-- The label `m` is determined by `cos (π / m)`. -/
theorem nat_of_cos {m m' : ℕ} (h : Real.cos (Real.pi / (m : ℝ)) = Real.cos (Real.pi / (m' : ℝ))) : m = m' := by
  have h1 := Real.injOn_cos (mem_Icc m) (mem_Icc m') h
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    rcases Nat.eq_zero_or_pos m' with h0' | hpos'
    · exact h0'.symm
    · exfalso
      have h2 : Real.pi / (m' : ℝ) = 0 := by rw [← h1]; simp
      rcases div_eq_zero_iff.mp h2 with h | h
      · exact Real.pi_ne_zero h
      · exact absurd h (by exact_mod_cast hpos'.ne')
  · rcases Nat.eq_zero_or_pos m' with h0' | hpos'
    · subst h0'
      exfalso
      have h2 : Real.pi / (m : ℝ) = 0 := by rw [h1]; simp
      rcases div_eq_zero_iff.mp h2 with h | h
      · exact Real.pi_ne_zero h
      · exact absurd h (by exact_mod_cast hpos.ne')
    · have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hmr' : (m' : ℝ) ≠ 0 := by exact_mod_cast hpos'.ne'
      rw [div_eq_div_iff hmr hmr'] at h1
      have h3 : (m' : ℝ) = m := mul_left_cancel₀ Real.pi_ne_zero h1
      exact_mod_cast h3.symm

variable {B : Type} [Fintype B]

theorem fP_simple (M : CoxeterMatrix B) (i j : B) :
    E1.formP M (simpleRoot i) (simpleRoot j) = 2 * (-Real.cos (Real.pi / (M.M i j : ℕ))) := by
  rw [HXD11T.fP_def]
  exact congrArg (2 * ·) (F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j)

theorem label_eq (M : CoxeterMatrix B) {i j i' j' : B}
    (h : E1.formP M (simpleRoot i) (simpleRoot j) = E1.formP M (simpleRoot i') (simpleRoot j')) :
    M.M i j = M.M i' j' := by
  rw [fP_simple, fP_simple] at h
  exact nat_of_cos (by linarith)

/-- A branch node with three arms, each with an odd number of nodes. -/
def OddAt {α : Type} (G : SimpleGraph α) (b : α) : Prop :=
  D2.IsBranch G b ∧ Nat.card (D2.Arm G b) = 3 ∧ ∀ A : D2.Arm G b, Odd A.supp.ncard

theorem oddAt_iso {α β : Type} {G : SimpleGraph α} {G' : SimpleGraph β} (ψ : G ≃g G') {b : α} (h : OddAt G b) :
    OddAt G' (ψ b) := by
  obtain ⟨hbr, hcard, hodd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold D2.IsBranch at hbr ⊢
    rw [P2B.neighborSet_iso ψ b, Set.ncard_image_of_injective _ ψ.injective]
    exact hbr
  · exact (Nat.card_congr (P2B.isoInduce ψ b).connectedComponentEquiv).symm.trans hcard
  · intro A
    obtain ⟨A0, rfl⟩ := (P2B.isoInduce ψ b).connectedComponentEquiv.surjective A
    rw [P2B.supp_iso, Set.ncard_image_of_injective _ (P2B.isoInduce ψ b).injective]
    exact hodd A0

end P3GA

open Classical in

theorem p3g_proof : P3G := by
  intro B W _ M _ _ cs hirr Y ι hinj hform hconn heven s hsY hss hsform σ hσ halt
  let K : Set B := ι '' (↑Y : Set (B →₀ ℝ))
  let f : (↑Y : Set (B →₀ ℝ)) → K := fun a => ⟨ι a, a, a.2, rfl⟩
  have hfbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext (hinj a.2 b.2 h)
    · rintro ⟨k, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  let eY : (↑Y : Set (B →₀ ℝ)) ≃ K := Equiv.ofBijective f hfbij
  have heYv : ∀ a, ((eY a : K) : B) = ι a := fun a => rfl
  haveI : Finite (F13.restrictMatrix M K).Group := Finite.of_injective _ (F13.Para.psi_injective cs K)
  let MK : CoxeterMatrix K := F13.restrictMatrix M K
  have hMK : ∀ x y : K, MK.M x y = M.M x y := fun x y => rfl
  have hsymm : ∀ x z : B →₀ ℝ, F26.CoxeterMatrix.geometricForm M x z = F26.CoxeterMatrix.geometricForm M z x := by
    intro x z
    have h := HXR2Aux.formP_symm (M := M) x z
    rw [HXD11T.fP_def, HXD11T.fP_def] at h
    linarith
  -- the diagram of `K` is the graph of `Y`
  have hlab : ∀ a b : (↑Y : Set (B →₀ ℝ)),
      (MK.M (eY a) (eY b) ≠ 2 ↔ F26.CoxeterMatrix.geometricForm M a b ≠ 0) := by
    intro a b
    rw [hMK, heYv, heYv]
    have hcos := P3GA.fP_simple M (ι a) (ι b)
    rw [← hform a a.2 b b.2, HXD11T.fP_def] at hcos
    constructor
    · intro h h0
      apply h
      rw [h0] at hcos
      have h1 : Real.cos (Real.pi / (M.M (ι a) (ι b) : ℕ)) = 0 := by linarith
      exact (D10.cos_pi_div_eq_zero_iff _).mp h1
    · intro h h2
      apply h
      rw [h2] at hcos
      simp only [Nat.cast_ofNat, Real.cos_pi_div_two, neg_zero, mul_zero] at hcos
      linarith
  have hadjK : ∀ a b : (↑Y : Set (B →₀ ℝ)),
      (F26.coxeterGraph MK).Adj (eY a) (eY b) ↔ (D2.rootGraph M (↑Y : Set (B →₀ ℝ))).Adj a b := by
    intro a b
    rw [D1Aux.adj_iff]
    unfold D2.rootGraph
    rw [SimpleGraph.fromRel_adj, eY.injective.ne_iff]
    have hl := hlab a b
    constructor
    · rintro ⟨hne, h2⟩
      exact ⟨hne, Or.inl (hl.mp h2)⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, hl.mpr h⟩
      · refine ⟨hne, hl.mpr ?_⟩
        rw [hsymm]
        exact h
  let ψ : D2.rootGraph M (↑Y : Set (B →₀ ℝ)) ≃g F26.coxeterGraph MK :=
    { toEquiv := eY, map_rel_iff' := fun {a b} => hadjK a b }
  -- `M_K` is irreducible, `|K|` is even
  obtain ⟨a0⟩ := hconn.nonempty
  have hconnK : (F26.coxeterGraph MK).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨ψ a0, fun w => ?_⟩
    have h := (hconn.preconnected a0 (ψ.symm w)).map ψ.toHom
    have e : ψ.toHom (ψ.symm w) = w := ψ.apply_symm_apply w
    rw [e] at h
    exact h
  have hirrK : IsIrreducible MK := ⟨⟨ψ a0⟩, hconnK⟩
  have hcardK : Fintype.card K = Y.card := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eY]
    simp
  have hevenK : Even (Fintype.card K) := by rw [hcardK]; exact heven
  -- `κ` from `s`
  let sY : (↑Y : Set (B →₀ ℝ)) → (↑Y : Set (B →₀ ℝ)) := fun a => ⟨s a, hsY a a.2⟩
  have hsYY : Function.Involutive sY := fun a => Subtype.ext (hss a a.2)
  let κ : Equiv.Perm K := eY.symm.trans ((Function.Involutive.toPerm sY hsYY).trans eY)
  have hκa : ∀ a, κ (eY a) = eY (sY a) := by
    intro a
    show eY (sY (eY.symm (eY a))) = eY (sY a)
    rw [Equiv.symm_apply_apply]
  have hκκ : κ * κ = 1 := by
    apply Equiv.ext
    intro k
    obtain ⟨a, rfl⟩ := eY.surjective k
    rw [Equiv.Perm.mul_apply, hκa, hκa, hsYY a, Equiv.Perm.one_apply]
  have hκM : ∀ i j : K, MK (κ i) (κ j) = MK i j := by
    intro i j
    obtain ⟨a, rfl⟩ := eY.surjective i
    obtain ⟨b, rfl⟩ := eY.surjective j
    rw [hκa, hκa]
    show M.M (ι (s a)) (ι (s b)) = M.M (ι a) (ι b)
    apply P3GA.label_eq
    rw [← hform _ (hsY a a.2) _ (hsY b b.2), hsform a a.2 b b.2, hform a a.2 b b.2]
  have hfixiff : ∀ a : (↑Y : Set (B →₀ ℝ)), κ (eY a) = eY a ↔ s a = a := by
    intro a
    rw [hκa, eY.injective.eq_iff]
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  let σ' : K → ℤ := fun k => σ (eY.symm k)
  have hσ'a : ∀ a, σ' (eY a) = σ a := fun a => by
    show σ (eY.symm (eY a)) = σ a
    rw [Equiv.symm_apply_apply]
  have hσK : ∀ x : K, κ x = x → σ' x = 1 ∨ σ' x = -1 := by
    intro x hx
    obtain ⟨a, rfl⟩ := eY.surjective x
    rw [hσ'a]
    exact hσ a a.2 ((hfixiff a).mp hx)
  have haltK : ∀ x y : K, κ x = x → κ y = y → (F26.coxeterGraph MK).Adj x y → σ' x = -σ' y := by
    intro x y hx hy hxy
    obtain ⟨a, rfl⟩ := eY.surjective x
    obtain ⟨b, rfl⟩ := eY.surjective y
    rw [hσ'a, hσ'a]
    have hab := (hadjK a b).mp hxy
    unfold D2.rootGraph at hab
    rw [SimpleGraph.fromRel_adj] at hab
    obtain ⟨hne, hr⟩ := hab
    have hne' : (a : B →₀ ℝ) ≠ b := fun h => hne (Subtype.ext h)
    have hf : E1.formP M a b ≠ 0 := by
      rw [HXD11T.fP_def]
      rcases hr with h | h
      · exact mul_ne_zero two_ne_zero h
      · rw [hsymm]
        exact mul_ne_zero two_ne_zero h
    exact halt a a.2 b b.2 hne' ((hfixiff a).mp hx) ((hfixiff b).mp hy) hf
  obtain ⟨hD8a, hD8b⟩ := D8.unitProof_D8 K (F13.restrictMatrix M K).Group MK
    (F13.restrictMatrix M K).toCoxeterSystem hirrK hevenK κ hκM hκκ σ' hσK haltK
  -- the left sum
  have hL : ∑ a ∈ Y.filter (fun a => s a = a), σ a = ∑ x ∈ Finset.univ.filter (fun x => κ x = x), σ' x := by
    rw [Finset.sum_filter, Finset.sum_filter,
      Finset.sum_subtype Y (p := fun x => x ∈ (↑Y : Set (B →₀ ℝ))) (fun x => Iff.rfl)]
    apply Fintype.sum_equiv eY
    intro a
    by_cases h : s a = a
    · rw [if_pos h, if_pos ((hfixiff a).mpr h), hσ'a]
    · rw [if_neg h, if_neg (fun h' => h ((hfixiff a).mp h'))]
  rw [hL]
  -- the branch data at a node of `Y` and at the node of `K`
  have hbrY : ∀ a : (↑Y : Set (B →₀ ℝ)), P3GA.OddAt (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) a ↔
      (D1.IsBranch MK (eY a) ∧ Nat.card (D1.Arm MK (eY a)) = 3 ∧ ∀ A : D1.Arm MK (eY a), Odd A.supp.ncard) := by
    intro a
    constructor
    · intro h
      exact P3GA.oddAt_iso ψ h
    · intro h
      have h2 := P3GA.oddAt_iso ψ.symm (b := ψ a) h
      rw [ψ.symm_apply_apply] at h2
      exact h2
  have hD1 := D1.unitProof_D1 K (F13.restrictMatrix M K).Group MK (F13.restrictMatrix M K).toCoxeterSystem hirrK
  obtain ⟨⟨-, huniq, -, -⟩, -, -⟩ := hD1
  by_cases hcase : (∀ l ∈ Y, s l = l) ∧ ∃ b ∈ Y, ∃ hb : b ∈ (↑Y : Set (B →₀ ℝ)),
      P3GA.OddAt (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) ⟨b, hb⟩
  · obtain ⟨hid, b, hbY, hb, hodd⟩ := hcase
    have hκ1 : κ = 1 := by
      apply Equiv.ext
      intro k
      obtain ⟨a, rfl⟩ := eY.surjective k
      rw [Equiv.Perm.one_apply]
      exact (hfixiff a).mpr (hid a a.2)
    obtain ⟨hbr, hc3, hodd3⟩ := (hbrY ⟨b, hb⟩).mp hodd
    have hS : ∑ x ∈ Finset.univ.filter (fun x => κ x = x), σ' x = -2 * σ' (eY ⟨b, hb⟩) := by
      convert hD8a (eY ⟨b, hb⟩) hκ1 hbr hc3 hodd3
    rw [hS, hσ'a]
    congr 1
    symm
    apply Finset.sum_eq_single_of_mem b (Finset.mem_filter.mpr ⟨hbY, hb, hid, hodd⟩)
    intro a ha hab
    exfalso
    obtain ⟨haY, ha', -, hodda⟩ := Finset.mem_filter.mp ha
    have h1 := ((hbrY ⟨a, ha'⟩).mp hodda).1
    have h2 := (hbrY ⟨b, hb⟩).mp hodd
    have := huniq _ _ h1 h2.1
    exact hab (congrArg Subtype.val (eY.injective this))
  · have hR : Y.filter (fun a => ∃ ha : a ∈ (↑Y : Set (B →₀ ℝ)), (∀ l ∈ (↑Y : Set (B →₀ ℝ)), s l = l) ∧
        D2.IsBranch (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) ⟨a, ha⟩ ∧
        Nat.card (D2.Arm (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) ⟨a, ha⟩) = 3 ∧
        ∀ A : D2.Arm (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) ⟨a, ha⟩, Odd A.supp.ncard) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      rintro a haY ⟨ha, hid, hodd⟩
      exact hcase ⟨hid, a, haY, ha, hodd⟩
    rw [hR, Finset.sum_empty, mul_zero]
    convert hD8b ?_
    rintro ⟨hκ1, k, hbr, hc3, hodd3⟩
    apply hcase
    obtain ⟨b, rfl⟩ := eY.surjective k
    refine ⟨fun l hl => ?_, b, b.2, b.2, (hbrY b).mpr ⟨hbr, hc3, hodd3⟩⟩
    have h := (hfixiff ⟨l, hl⟩).mp (by rw [hκ1, Equiv.Perm.one_apply])
    exact h

end D12S

namespace D12S

open F26

open Classical in
/-- the odd branch components of `u^g` are the images, injectively, of the nodes `i`
of `Z = Δ \ T` with `OddB` (one node per component `Y` of the diagram of `Z` with `*` the identity on `Y` and an odd
branch node; the image of `b_Y` is `Φ_Y`). -/
def P4Bij : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∃ f : (B →₀ ℝ) → Set (B →₀ ℝ),
      Set.InjOn f (↑((Δ \ T).filter (fun i => OddB cs wq (Δ \ T) i)) : Set (B →₀ ℝ)) ∧
      f '' (↑((Δ \ T).filter (fun i => OddB cs wq (Δ \ T) i)) : Set (B →₀ ℝ)) =
        {Γ | D2.IsOddComp cs Set.univ (R0B.conj u g) Γ}

/-- For `W` irreducible, `b_Γ ∈ J` holds for an odd branch component `Γ` iff the diagram of `W` has a branch node in `J`. -/
theorem branchInJ_iff {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hconn : (F26.coxeterGraph M).Connected) (χ : Bicolouring cs) (e : Bool) (w : W) (Γ : Set (B →₀ ℝ))
    (hΓ : D2.IsOddComp cs Set.univ w Γ) : D2.BranchInJ χ e Set.univ Γ ↔ BJ χ e := by
  rw [P2B.branch_iff cs hconn]
  have hne : ∃ γ ∈ Γ, γ ≠ 0 := by
    obtain ⟨⟨c, rfl⟩, -⟩ := hΓ
    obtain ⟨x, hx⟩ := c.nonempty_supp
    refine ⟨x, ⟨x, hx, rfl⟩, ?_⟩
    exact D2Aux.root_ne_zero' cs x.2.1.1
  have hb : (∃ b : (Set.univ : Set B), χ.colour b = e ∧
      D2.IsBranch ((F26.coxeterGraph M).induce Set.univ) b) ↔ BJ χ e := by
    let ψ := SimpleGraph.induceUnivIso (F26.coxeterGraph M)
    have hbr : ∀ b : (Set.univ : Set B), D2.IsBranch ((F26.coxeterGraph M).induce Set.univ) b ↔
        D1.IsBranch M (b : B) := by
      intro b
      unfold D2.IsBranch D1.IsBranch
      have h1 := P2B.neighborSet_iso ψ b
      have h2 : ψ b = (b : B) := rfl
      rw [h2] at h1
      rw [h1, Set.ncard_image_of_injective _ ψ.injective]
    constructor
    · rintro ⟨b, hbe, hbb⟩
      exact ⟨b, (hbr b).mp hbb, hbe⟩
    · rintro ⟨b, hbb, hbe⟩
      exact ⟨⟨b, Set.mem_univ b⟩, hbe, (hbr _).mpr hbb⟩
  rw [hb]
  exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩

open Classical in

theorem p4_of_bij (hB : P4Bij) : P4Odd := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit
  have hconn : (F26.coxeterGraph M).Connected := hsit.1.1.2
  obtain ⟨f, hinj, himg⟩ := hB B W M cs χ e q u C S g' D Δ ev wq g T y v hsit
  have hdef : D2.corrK χ e Set.univ (R0B.conj u g) =
      ∑ᶠ Γ ∈ {Γ | D2.IsOddComp cs Set.univ (R0B.conj u g) Γ},
        (if D2.BranchInJ χ e Set.univ Γ then (-2 : ℤ) else 2) := rfl
  rw [hdef]
  have hc : ∑ᶠ Γ ∈ {Γ | D2.IsOddComp cs Set.univ (R0B.conj u g) Γ},
        (if D2.BranchInJ χ e Set.univ Γ then (-2 : ℤ) else 2) =
      ∑ᶠ Γ ∈ {Γ | D2.IsOddComp cs Set.univ (R0B.conj u g) Γ}, (if BJ χ e then (-2 : ℤ) else 2) := by
    apply finsum_mem_congr rfl
    intro Γ hΓ
    have h := branchInJ_iff cs hconn χ e (R0B.conj u g) Γ hΓ
    by_cases hJ : BJ χ e
    · rw [if_pos hJ, if_pos (h.mpr hJ)]
    · rw [if_neg hJ, if_neg (fun h' => hJ (h.mp h'))]
  rw [hc, ← himg, finsum_mem_image hinj, finsum_mem_coe_finset]

end D12S

namespace D12S

open F26

/-- Lemma 11.3 (e) read for `Z(u^g)`: the roots of `Z(u^g)` (taken in `W` on `V`) are the roots of `Φ_q` in `span Z`,
`Z = Δ \ T`. -/
theorem zk_eq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {C : Set (B →₀ ℝ)} {S : Finset (B →₀ ℝ)} {g' : W}
    {D : Set (B →₀ ℝ)} {Δ : Finset (B →₀ ℝ)} {ev : (B →₀ ℝ) → (B →₀ ℝ)} {wq g : W} {T : Finset (B →₀ ℝ)}
    {y v : B →₀ ℝ} (hsit : Sit B W M cs χ e q u C S g' D Δ ev wq g T y v) (γ : B →₀ ℝ) :
    γ ∈ D2.ZK cs Set.univ (R0B.conj u g) ↔
      γ ∈ R0.PhiQ cs q ∧ γ ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := by
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit
  obtain ⟨-, -, -, -, -, -, h45⟩ := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  obtain ⟨T', hT'Δ, hT'cone, -, -, -, h5⟩ := h45 D hD g hg hgD
  have hTT : T' = T := by
    have hc : coneT ev T' = coneT ev T := hT'cone.symm.trans hTcone
    exact Finset.Subset.antisymm (P3V.cone_inj hT'Δ hTΔ hdual hc) (P3V.cone_inj hTΔ hT'Δ hdual hc.symm)
  subst hTT
  dsimp only at h5
  obtain ⟨-, -, -, -, hZ⟩ := h5
  have hfix : ∀ (ε : ℝ) (x : B →₀ ℝ), x ∈ D2.fixK cs Set.univ (R0B.conj u g) ε ↔
      CoxeterSystem.geometricRepresentation cs (R0B.conj u g) x = ε • x := by
    intro ε x
    simp only [D2.fixK, D2.VK, Finsupp.supported_univ, Submodule.mem_inf, Submodule.mem_top, true_and,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨⟨hr, -⟩, h1, h2⟩
    have hA : ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (R0B.conj u g) x = x →
        E1.formP M γ x = 0 := by
      intro x hx
      have hx' : x ∈ D2.fixK cs Set.univ (R0B.conj u g) 1 := by
        rw [hfix, one_smul]
        exact hx
      rw [HXD11T.fP_def, h1 x hx', mul_zero]
    have hB : ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (R0B.conj u g) x = -x →
        E1.formP M γ x = 0 := by
      intro x hx
      have hx' : x ∈ D2.fixK cs Set.univ (R0B.conj u g) (-1) := by
        rw [hfix, neg_one_smul]
        exact hx
      rw [HXD11T.fP_def, h2 x hx', mul_zero]
    obtain ⟨hP, hS⟩ := (hZ γ hr).mp ⟨hA, hB⟩
    exact ⟨hP, by convert hS⟩
  · rintro ⟨hq', hs⟩
    have hr : γ ∈ roots cs := hq'.1
    obtain ⟨h1, h2⟩ := (hZ γ hr).mpr ⟨hq', by convert hs⟩
    refine ⟨⟨hr, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · show γ ∈ Finsupp.supported ℝ ℝ (Set.univ : Set B)
      rw [Finsupp.supported_univ]
      exact Submodule.mem_top
    · have hx' := (hfix 1 x).mp hx
      rw [one_smul] at hx'
      have h := h1 x hx'
      rw [HXD11T.fP_def] at h
      linarith
    · have hx' := (hfix (-1) x).mp hx
      rw [neg_one_smul] at hx'
      have h := h2 x hx'
      rw [HXD11T.fP_def] at h
      linarith

end D12S

namespace D12S

open F26

open Classical in
/-- Lemma 11.11 at the branch node `i = b_Y` of a component `Y` of the diagram of `Z` with `*` the identity on
`Y` and three odd arms.  Its three neighbours in `Δ_Ψ`: every neighbour is `*`-fixed (in `T` by Lemma 11.3 (d), in `Y` by hypothesis). -/
theorem p5_proof : P5Sign := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i hiZ hodd
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit
  obtain ⟨-, -, -, -, -, hZ, -, -⟩ := D4.unitProof_D4 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual D hD g hg T hTΔ
    hTcone C hC hCD S g' hfree hnew hg' hreal hface y hy v hv
  obtain ⟨hiY, hYstar, hbr, -, -⟩ := hodd
  have hiΔ : i ∈ Δ := (Finset.mem_sdiff.mp hiZ).1
  have hstar_i : starF cs wq i = i := hYstar i hiY
  have hZΨ : ∀ l ∈ Δ \ T, l ∈ Δ.filter (fun l => E1.formP M l v = 0) := hZ
  have hsymm : ∀ x z : B →₀ ℝ, CoxeterMatrix.geometricForm M x z = CoxeterMatrix.geometricForm M z x := by
    intro x z
    have h := HXR2Aux.formP_symm (M := M) x z
    rw [HXD11T.fP_def, HXD11T.fP_def] at h
    linarith
  have hfP : ∀ x z : B →₀ ℝ, CoxeterMatrix.geometricForm M x z ≠ 0 → E1.formP M x z ≠ 0 := by
    intro x z h
    rw [HXD11T.fP_def]
    exact mul_ne_zero two_ne_zero h
  -- adjacency in the diagram of `Z`
  have hadjZ : ∀ (l : B →₀ ℝ) (hi : i ∈ (↑(Δ \ T) : Set (B →₀ ℝ))) (hl : l ∈ (↑(Δ \ T) : Set (B →₀ ℝ))),
      l ≠ i → E1.formP M i l ≠ 0 → (D2.rootGraph M (↑(Δ \ T) : Set (B →₀ ℝ))).Adj ⟨i, hi⟩ ⟨l, hl⟩ := by
    intro l hi hl hne hf
    rw [D2.rootGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => hne (congrArg Subtype.val h).symm, Or.inl ?_⟩
    intro h0
    apply hf
    rw [HXD11T.fP_def]
    simp [h0]
  set N : Finset (B →₀ ℝ) :=
    (Δ.filter (fun l => E1.formP M l v = 0)).filter (fun l => l ≠ i ∧ E1.formP M i l ≠ 0) with hN
  obtain ⟨ι, hinj, hadj⟩ := D11.transportD_proof B W M cs hirr hcard χ e q hq Δ hΔ
  have hNΔ : ∀ l ∈ N, l ∈ Δ := fun l hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
  have hsub : (↑(N.image ι) : Set B) ⊆ (coxeterGraph M).neighborSet (ι i) := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨l, hlN, rfl⟩ := hx
    have hl2 := (Finset.mem_filter.mp hlN).2
    exact (hadj i hiΔ l (hNΔ l hlN) (Ne.symm hl2.1)).mp hl2.2
  have hNimg : (N.image ι).card = N.card :=
    Finset.card_image_of_injOn (fun a ha b hb h => hinj (hNΔ a ha) (hNΔ b hb) h)
  -- at least three: the neighbours of `i` in `Y`
  have h3 : 3 ≤ N.card := by
    have hbr' : 3 ≤ ((D2.rootGraph M (compZ M (Δ \ T) i)).neighborSet ⟨i, hiY⟩).ncard := hbr
    have hmap : Subtype.val '' ((D2.rootGraph M (compZ M (Δ \ T) i)).neighborSet ⟨i, hiY⟩) ⊆
        (↑N : Set (B →₀ ℝ)) := by
      rintro x ⟨⟨l, hlY⟩, hadjl, rfl⟩
      rw [SimpleGraph.mem_neighborSet, D2.rootGraph, SimpleGraph.fromRel_adj] at hadjl
      obtain ⟨hne, hor⟩ := hadjl
      have hlZ : l ∈ Δ \ T := by obtain ⟨_, hl, _⟩ := hlY; exact hl
      have hli : l ≠ i := fun h => hne (Subtype.ext h.symm)
      have hf : E1.formP M i l ≠ 0 := by
        rcases hor with h | h
        · exact hfP _ _ h
        · rw [hsymm] at h; exact hfP _ _ h
      simp only [Finset.coe_filter, Set.mem_setOf_eq, hN]
      exact ⟨hZΨ l hlZ, hli, hf⟩
    have hle := Set.ncard_le_ncard hmap (Finset.finite_toSet N)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hle
    omega
  -- at most three: Lemma 11.1
  have hbranch : D1.IsBranch M (ι i) := by
    unfold D1.IsBranch
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hNimg] at hle
    omega
  obtain ⟨⟨-, huniq, hdeg, -⟩, -, -⟩ := D1.unitProof_D1 B W M cs hirr
  have hN3 : N.card = 3 := by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hNimg, hdeg (ι i) hbranch] at hle
    omega
  -- every neighbour in `Δ_Ψ` is `*`-fixed
  have hnb : ∀ l ∈ Δ.filter (fun l => E1.formP M l v = 0), l ≠ i → E1.formP M i l ≠ 0 → starF cs wq l = l := by
    intro l hl hne hf
    have hlΔ : l ∈ Δ := (Finset.mem_filter.mp hl).1
    by_cases hlT : l ∈ T
    · exact hTstar l hlT
    · have hlZ : l ∈ Δ \ T := Finset.mem_sdiff.mpr ⟨hlΔ, hlT⟩
      apply hYstar
      have hiZ' : i ∈ (↑(Δ \ T) : Set (B →₀ ℝ)) := Finset.mem_coe.mpr hiZ
      have hlZ' : l ∈ (↑(Δ \ T) : Set (B →₀ ℝ)) := Finset.mem_coe.mpr hlZ
      exact ⟨hiZ', hlZ', (hadjZ l hiZ' hlZ' hne hf).reachable⟩
  obtain ⟨b, hbB, hiff⟩ := D11.unitProof_D11 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq D hD g hg T
    hTΔ hTcone C hC hCD S g' hfree hnew hg' hreal hface y hy v hv i hiΔ hstar_i (hZΨ i hiZ) hN3 hnb
  have hiff' : i ∈ D0 χ e Δ ↔ χ.colour b ≠ e := hiff
  unfold sgn BJ
  by_cases hBJ : ∃ b' : B, D1.IsBranch M b' ∧ χ.colour b' = e
  · obtain ⟨b', hb', hce⟩ := hBJ
    have hbb : b = b' := huniq b b' hbB hb'
    have hni : i ∉ D0 χ e Δ := fun h => hiff'.mp h (hbb ▸ hce)
    rw [if_neg hni, if_pos ⟨b', hb', hce⟩]
    norm_num
  · have hce : χ.colour b ≠ e := fun h => hBJ ⟨b, hbB, h⟩
    rw [if_pos (hiff'.mpr hce), if_neg hBJ]
    norm_num

end D12S

namespace D12S

theorem p3comp_proof : P3Comp := p3_of_p3G p3g_proof

/-- every other piece is proved. -/
theorem unit_of_p4bij (h : P4Bij) : D12.UNIT_D12 :=
  assembly p0_proof p1_proof p2fix_proof p2conj_proof p3comp_proof (p4_of_bij h) p5_proof

end D12S

namespace D12S

open F26

/-- `Φ_Y` for the component `Y` of `i` in the diagram of `Z`: the roots of `Z(u^g)` in `span Y`. -/
def PhiY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u g : W) (Z : Finset (B →₀ ℝ))
    (i : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {γ | γ ∈ D2.ZK cs Set.univ (R0B.conj u g) ∧ γ ∈ Submodule.span ℝ (compZ M Z i)}

open Classical in

def P4H : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ γ ∈ D2.ZK cs Set.univ (R0B.conj u g), ∃ i ∈ Δ \ T, γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i)

open Classical in
/-- each `Φ_Y` is a component of `Z(u^g)`. -/
def P4Conn : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i ∈ Δ \ T, D2.IsComp M (D2.ZK cs Set.univ (R0B.conj u g)) (PhiY cs u g (Δ \ T) i)

open Classical in
/-- for a node `i` with `OddB`, `Φ_Y` has a simple system with an odd branch diagram, is mapped onto itself by
`u^g`, and `u^g` acts on `span Φ_Y` as an element of the reflection monoid of `Φ_Y`. -/
def P4Fwd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i ∈ Δ \ T, OddB cs wq (Δ \ T) i →
      (∃ Δ' : Finset (B →₀ ℝ), D2.IsSimpleSys (PhiY cs u g (Δ \ T) i) Δ' ∧ D2.HasOddBranch (D2.rootGraph M ↑Δ')) ∧
      (CoxeterSystem.geometricRepresentation cs (R0B.conj u g)) '' PhiY cs u g (Δ \ T) i = PhiY cs u g (Δ \ T) i ∧
      ∃ g₀ ∈ Submonoid.closure (D2.refl M '' PhiY cs u g (Δ \ T) i),
        ∀ x ∈ Submodule.span ℝ (PhiY cs u g (Δ \ T) i),
          CoxeterSystem.geometricRepresentation cs (R0B.conj u g) x = g₀ x

open Classical in
/-- if `Φ_Y` is an odd branch component of `u^g`, the component `Y` holds a node `j` with `OddB`. -/
def P4Bwd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i ∈ Δ \ T, D2.IsOddComp cs Set.univ (R0B.conj u g) (PhiY cs u g (Δ \ T) i) →
      ∃ j ∈ compZ M (Δ \ T) i, OddB cs wq (Δ \ T) j

open Classical in
/-- two nodes with `OddB` and the same `Φ_Y` are equal. -/
def P4Inj : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i ∈ Δ \ T, ∀ j ∈ Δ \ T, OddB cs wq (Δ \ T) i → OddB cs wq (Δ \ T) j →
      PhiY cs u g (Δ \ T) i = PhiY cs u g (Δ \ T) j → i = j

section Glue

variable {B : Type} {M : CoxeterMatrix B}

theorem cz_self {Z : Finset (B →₀ ℝ)} {i : B →₀ ℝ} (hi : i ∈ Z) : i ∈ compZ M Z i :=
  ⟨hi, hi, SimpleGraph.Reachable.refl _⟩

theorem cz_mem {Z : Finset (B →₀ ℝ)} {i j : B →₀ ℝ} (hj : j ∈ compZ M Z i) : j ∈ Z := by
  obtain ⟨-, hl, -⟩ := hj
  exact hl

theorem cz_eq {Z : Finset (B →₀ ℝ)} {i j : B →₀ ℝ} (hj : j ∈ compZ M Z i) : compZ M Z j = compZ M Z i := by
  obtain ⟨hi, hj', hr⟩ := hj
  ext l
  constructor
  · rintro ⟨hj'', hl, hr'⟩
    exact ⟨hi, hl, hr.trans hr'⟩
  · rintro ⟨hi', hl, hr'⟩
    exact ⟨hj', hl, hr.symm.trans hr'⟩

theorem comp_eq_of_mem {S Γ Γ' : Set (B →₀ ℝ)} (h : D2.IsComp M S Γ) (h' : D2.IsComp M S Γ') {γ : B →₀ ℝ}
    (hγ : γ ∈ Γ) (hγ' : γ ∈ Γ') : Γ = Γ' := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', rfl⟩ := h'
  obtain ⟨x, hx, rfl⟩ := hγ
  obtain ⟨x', hx', hxx⟩ := hγ'
  have hxe : x' = x := Subtype.ext hxx
  subst hxe
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hx'
  rw [← hx, ← hx']

end Glue

open Classical in
/-- The components of `Z(u^g)` are the `Φ_Y`. -/
theorem p4comp_of (hH : P4H) (hC : P4Conn) {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {C : Set (B →₀ ℝ)}
    {S : Finset (B →₀ ℝ)} {g' : W} {D : Set (B →₀ ℝ)} {Δ : Finset (B →₀ ℝ)} {ev : (B →₀ ℝ) → (B →₀ ℝ)} {wq g : W}
    {T : Finset (B →₀ ℝ)} {y v : B →₀ ℝ} (hsit : Sit B W M cs χ e q u C S g' D Δ ev wq g T y v)
    {Γ : Set (B →₀ ℝ)} (hΓ : D2.IsComp M (D2.ZK cs Set.univ (R0B.conj u g)) Γ) :
    ∃ i ∈ Δ \ T, Γ = PhiY cs u g (Δ \ T) i := by
  have hΓ' := hΓ
  obtain ⟨c, rfl⟩ := hΓ'
  obtain ⟨x, hx⟩ := c.nonempty_supp
  obtain ⟨i, hi, hsp⟩ := hH B W M cs χ e q u C S g' D Δ ev wq g T y v hsit x.1 x.2
  have hm : x.1 ∈ PhiY cs u g (Δ \ T) i := by
    unfold PhiY
    exact ⟨x.2, hsp⟩
  exact ⟨i, hi, comp_eq_of_mem hΓ (hC B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i hi) ⟨x, hx, rfl⟩ hm⟩

open Classical in

theorem p4bij_of (hH : P4H) (hC : P4Conn) (hF : P4Fwd) (hB : P4Bwd) (hI : P4Inj) : P4Bij := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit
  refine ⟨PhiY cs u g (Δ \ T), ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨hiZ, hOi⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    obtain ⟨hjZ, hOj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    exact hI B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i hiZ j hjZ hOi hOj hij
  · ext Γ
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hiZ, hOi⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      obtain ⟨h1, h2, h3⟩ := hF B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i hiZ hOi
      show D2.IsOddComp cs Set.univ (R0B.conj u g) (PhiY cs u g (Δ \ T) i)
      unfold D2.IsOddComp
      exact ⟨hC B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i hiZ, h1, h2, h3⟩
    · intro hΓ
      have hΓ' : D2.IsOddComp cs Set.univ (R0B.conj u g) Γ := hΓ
      obtain ⟨i, hiZ, rfl⟩ := p4comp_of hH hC hsit hΓ'.1
      obtain ⟨j, hj, hOj⟩ := hB B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i hiZ hΓ'
      refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨cz_mem hj, hOj⟩), ?_⟩
      unfold PhiY
      rw [cz_eq hj]

end D12S

namespace D12S

open F26

section P4HAux

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem fP_sum (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (y : B →₀ ℝ) :
    E1.formP M (∑ δ ∈ s, c δ • δ) y = ∑ δ ∈ s, c δ * E1.formP M δ y := by
  rw [HXD11T.fP_def, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, HXD11T.fP_def]
  ring

theorem fP_sub_smul (x z y : B →₀ ℝ) (t : ℝ) :
    E1.formP M (x - t • z) y = E1.formP M x y - t * E1.formP M z y := by
  simp only [HXD11T.fP_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A vector of `span X` is orthogonal to `z` when every vector of `X` is. -/
theorem fP_span_zero {X : Set (B →₀ ℝ)} {z x : B →₀ ℝ}
    (h : ∀ l ∈ X, F26.CoxeterMatrix.geometricForm M l z = 0) (hx : x ∈ Submodule.span ℝ X) :
    E1.formP M x z = 0 := by
  have hle : Submodule.span ℝ X ≤ LinearMap.ker ((F26.CoxeterMatrix.geometricForm M).flip z) := by
    apply Submodule.span_le.mpr
    intro l hl
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact h l hl
  have h1 : F26.CoxeterMatrix.geometricForm M x z = 0 := hle hx
  rw [HXD11T.fP_def, h1, mul_zero]

end P4HAux

open Classical in
/-- every root of `Z(u^g) = Φ_q ∩ span Z` lies in `span Y` for a component `Y` of the diagram of `Z`.  By induction on
`(γ, ρ)` over the positive roots: a positive root `γ ∉ Δ` of `span Z` has `δ ∈ Z` with `c_δ > 0` and `(δ, γ) > 0`; `t_δ γ` is a
positive root of `span Z` with smaller `(·, ρ)`, in `span Y`; `δ` is in `Y` since `(t_δ γ, δ) = -(δ, γ) ≠ 0`. -/
theorem p4h_proof : P4H := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit γ0 hγ0
  have hsit' := hsit
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit'
  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).mp (hΔ.1 hδ)
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  have hfin : (R0.PhiQ cs q).Finite := (HXR5.roots_finite cs).subset (fun x hx => hx.1)
  set P : Finset (B →₀ ℝ) := hfin.toFinset with hPdef
  have hself : ∀ x ∈ R0.PhiQ cs q, E1.formP M x x = 2 := by
    intro x hx
    rw [HXD11T.fP_def, HXD3Lib.formP_root_self hx.1]
    norm_num
  -- coefficients on `T` of a vector of `span Z` vanish
  have hT0 : ∀ x ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)), ∀ δ ∈ T, E1.formP M x (ev δ) = 0 := by
    intro x hx δ hδ
    apply fP_span_zero _ hx
    intro l hl
    have hl' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hl)
    have h1 := hdual l hl'.1 δ (hTΔ hδ)
    have hne : l ≠ δ := fun h => hl'.2 (h ▸ hδ)
    rw [if_neg hne, HXD11T.fP_def] at h1
    linarith
  have claim : ∀ (n : ℕ) (γ : B →₀ ℝ), (P.filter (fun β => E1.formP M β ρ < E1.formP M γ ρ)).card = n →
      γ ∈ R0.PhiQ cs q → 0 < E1.formP M γ ρ → γ ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) →
      ∃ i ∈ Δ \ T, γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro γ hn hγQ hγpos hγZ
    obtain ⟨c, hc0, hcγ⟩ := hgen γ hγQ hγpos
    have hcoef : ∀ δ ∈ Δ, c δ = E1.formP M γ (ev δ) := by
      intro δ hδΔ
      have h := fP_sum (M := M) Δ c (ev δ)
      rw [← hcγ] at h
      rw [h, Finset.sum_eq_single δ (fun b hb hne => by rw [hdual b hb δ hδΔ, if_neg hne, mul_zero])
        (fun h' => absurd hδΔ h'), hdual δ hδΔ δ hδΔ, if_pos rfl, mul_one]
    by_cases hγΔ : γ ∈ Δ
    · have hγT : γ ∉ T := by
        intro hT
        have h1 := hT0 γ hγZ γ hT
        have h2 := hdual γ hγΔ γ hγΔ
        rw [if_pos rfl] at h2
        linarith
      have hγZ' : γ ∈ Δ \ T := Finset.mem_sdiff.mpr ⟨hγΔ, hγT⟩
      exact ⟨γ, hγZ', Submodule.subset_span (cz_self hγZ')⟩
    · have hsum := fP_sum (M := M) Δ c γ
      rw [← hcγ, hself γ hγQ] at hsum
      have hex : ∃ δ ∈ Δ, 0 < c δ ∧ 0 < E1.formP M δ γ := by
        by_contra hno
        push_neg at hno
        have hle : ∑ δ ∈ Δ, c δ * E1.formP M δ γ ≤ 0 := by
          apply Finset.sum_nonpos
          intro δ hδ
          rcases (hc0 δ hδ).lt_or_eq with h | h
          · exact mul_nonpos_of_nonneg_of_nonpos h.le (hno δ hδ h)
          · rw [← h, zero_mul]
        linarith
      obtain ⟨δ, hδΔ, hcδ, hfδ⟩ := hex
      have hδZ : δ ∈ Δ \ T := by
        refine Finset.mem_sdiff.mpr ⟨hδΔ, fun hT => ?_⟩
        have h1 := hT0 γ hγZ δ hT
        rw [← hcoef δ hδΔ] at h1
        linarith
      have hδQ := (hΔP δ hδΔ).1
      set t : ℝ := E1.formP M δ γ with ht
      have hβ : D2.refl M δ γ = γ - t • δ := HXD3Lib.refl_apply_root hδQ.1 γ
      have hβQ : D2.refl M δ γ ∈ R0.PhiQ cs q := HXD3Lib.refl_mem_PhiQ q hδQ hγQ
      have hβpos : 0 < E1.formP M (D2.refl M δ γ) ρ :=
        HXD3Lib.refl_pos q ρ hreg Δ hΔP hΔ.2.1 hgen hδΔ hγQ hγpos (fun h => hγΔ (h ▸ hδΔ))
      have hβlt : E1.formP M (D2.refl M δ γ) ρ < E1.formP M γ ρ := by
        rw [hβ, fP_sub_smul]
        have := mul_pos hfδ (hΔP δ hδΔ).2
        linarith
      have hβZ : D2.refl M δ γ ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := by
        rw [hβ]
        exact Submodule.sub_mem _ hγZ (Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hδZ)))
      have hcard' : (P.filter (fun β => E1.formP M β ρ < E1.formP M (D2.refl M δ γ) ρ)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨D2.refl M δ γ, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hβQ, hβlt⟩, ?_⟩
          intro hm
          exact lt_irrefl _ (Finset.mem_filter.mp hm).2
        · intro x hx
          obtain ⟨hxP, hxl⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxP, hxl.trans hβlt⟩
      obtain ⟨i, hiZ, hβi⟩ := ih _ hcard' (D2.refl M δ γ) rfl hβQ hβpos hβZ
      by_cases hδi : δ ∈ compZ M (Δ \ T) i
      · refine ⟨i, hiZ, ?_⟩
        have hγe : γ = D2.refl M δ γ + t • δ := by rw [hβ]; abel
        rw [hγe]
        exact Submodule.add_mem _ hβi (Submodule.smul_mem _ _ (Submodule.subset_span hδi))
      · exfalso
        have hortho : ∀ l ∈ compZ M (Δ \ T) i, F26.CoxeterMatrix.geometricForm M l δ = 0 := by
          intro l hl
          by_contra hne
          obtain ⟨hi', hl', hr⟩ := hl
          by_cases hlδ : l = δ
          · subst hlδ
            exact hδi ⟨hi', hl', hr⟩
          · apply hδi
            refine ⟨hi', Finset.mem_coe.mpr hδZ, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
            unfold D2.rootGraph
            rw [SimpleGraph.fromRel_adj]
            exact ⟨fun h => hlδ (congrArg Subtype.val h), Or.inl hne⟩
        have h0 : E1.formP M (D2.refl M δ γ) δ = 0 := fP_span_zero hortho hβi
        rw [hβ, fP_sub_smul, hself δ hδQ, HXR2Aux.formP_symm (M := M) γ δ] at h0
        linarith
  -- the root `γ0` or its negative is positive
  have hγ0' := (zk_eq hsit γ0).mp hγ0
  have hγQ : γ0 ∈ R0.PhiQ cs q := hγ0'.1
  have hγZ : γ0 ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := by
    have h := hγ0'.2
    convert h
  rcases (hreg γ0 hγQ).lt_or_gt with hneg | hpos
  · have hmQ : -γ0 ∈ R0.PhiQ cs q := by
      have h := HXD3Lib.refl_mem_PhiQ q hγQ hγQ
      rw [HXD3Lib.refl_self hγQ.1] at h
      exact h
    have hmpos : 0 < E1.formP M (-γ0) ρ := by
      rw [HXR2Aux.formP_neg_left]
      linarith
    obtain ⟨i, hiZ, hi⟩ := claim _ (-γ0) rfl hmQ hmpos (Submodule.neg_mem _ hγZ)
    refine ⟨i, hiZ, ?_⟩
    have h := Submodule.neg_mem _ hi
    rw [neg_neg] at h
    exact h
  · exact claim _ γ0 rfl hγQ hpos hγZ

end D12S

namespace D12S

open F26

open Classical in
/-- `Φ_Y` is the component of `Z(u^g)` through `i`.  A root of `Φ_Y` is joined to a node of `Y` (it is not
orthogonal to `span Y`) and `Y` is connected; -/
theorem p4conn_of (hH : P4H) : P4Conn := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i hi
  have hsit' := hsit
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit'
  have hZZK : ∀ l ∈ Δ \ T, l ∈ D2.ZK cs Set.univ (R0B.conj u g) := by
    intro l hl
    refine (zk_eq hsit l).mpr ⟨(hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hl).1)).1, ?_⟩
    have h0 : l ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := Submodule.subset_span (Finset.mem_coe.mpr hl)
    convert h0
  have hsymm : ∀ a b : B →₀ ℝ, F26.CoxeterMatrix.geometricForm M a b = F26.CoxeterMatrix.geometricForm M b a := by
    intro a b
    have hs := HXR2Aux.formP_symm (M := M) a b
    rw [HXD11T.fP_def, HXD11T.fP_def] at hs
    linarith
  have hself : ∀ x ∈ D2.ZK cs Set.univ (R0B.conj u g), E1.formP M x x = 2 := by
    intro x hx
    rw [HXD11T.fP_def, HXD3Lib.formP_root_self hx.1.1]
    norm_num
  -- different components are orthogonal
  have horth : ∀ j ∈ Δ \ T, j ∉ compZ M (Δ \ T) i → ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
      ∀ z ∈ Submodule.span ℝ (compZ M (Δ \ T) j), E1.formP M x z = 0 := by
    intro j hj hji x hx z hz
    have h1 : ∀ l ∈ compZ M (Δ \ T) i, ∀ l' ∈ compZ M (Δ \ T) j, F26.CoxeterMatrix.geometricForm M l l' = 0 := by
      intro l hl l' hl'
      by_contra hne
      apply hji
      obtain ⟨hi', hlZ, hr⟩ := hl
      have hl'Z := cz_mem hl'
      have hl'i : l' ∈ compZ M (Δ \ T) i := by
        by_cases hll : l = l'
        · subst hll
          exact ⟨hi', hlZ, hr⟩
        · refine ⟨hi', hl'Z, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
          unfold D2.rootGraph
          rw [SimpleGraph.fromRel_adj]
          exact ⟨fun h => hll (congrArg Subtype.val h), Or.inl hne⟩
      have e1 := cz_eq hl'
      have e2 := cz_eq hl'i
      rw [← e2, e1]
      exact cz_self hj
    have h2 : ∀ l ∈ compZ M (Δ \ T) i, F26.CoxeterMatrix.geometricForm M l z = 0 := by
      intro l hl
      have h3 := fP_span_zero (M := M) (X := compZ M (Δ \ T) j) (z := l)
        (fun l' hl' => by rw [hsymm]; exact h1 l hl l' hl') hz
      rw [HXD11T.fP_def, hsymm] at h3
      linarith
    exact fP_span_zero h2 hx
  -- a root joined to a vector of `span Y` lies in `span Y`
  have hstep : ∀ x z : B →₀ ℝ, x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) →
      z ∈ D2.ZK cs Set.univ (R0B.conj u g) → F26.CoxeterMatrix.geometricForm M x z ≠ 0 →
      z ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
    intro x z hx hz hne
    obtain ⟨j, hj, hzj⟩ := hH B W M cs χ e q u C S g' D Δ ev wq g T y v hsit z hz
    by_cases hji : j ∈ compZ M (Δ \ T) i
    · rw [← cz_eq hji]
      exact hzj
    · exfalso
      have h0 := horth j hj hji x hx z hzj
      rw [HXD11T.fP_def] at h0
      apply hne
      linarith
  have hwalk : ∀ (a b : D2.ZK cs Set.univ (R0B.conj u g))
      (p : (D2.rootGraph M (D2.ZK cs Set.univ (R0B.conj u g))).Walk a b),
      (a : B →₀ ℝ) ∈ Submodule.span ℝ (compZ M (Δ \ T) i) → (b : B →₀ ℝ) ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b hadj p ih =>
      intro ha
      apply ih
      unfold D2.rootGraph at hadj
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact hstep _ _ ha c.2 h
      · exact hstep _ _ ha c.2 (by rw [hsymm]; exact h)
  have hiZK := hZZK i hi
  let φ : D2.rootGraph M (↑(Δ \ T) : Set (B →₀ ℝ)) →g D2.rootGraph M (D2.ZK cs Set.univ (R0B.conj u g)) :=
    { toFun := fun x => ⟨x.1, hZZK x.1 x.2⟩
      map_rel' := fun {a b} h => by
        unfold D2.rootGraph at h ⊢
        rw [SimpleGraph.fromRel_adj] at h ⊢
        exact ⟨fun e => h.1 (Subtype.ext (Subtype.mk.inj e)), h.2⟩ }
  refine ⟨(D2.rootGraph M (D2.ZK cs Set.univ (R0B.conj u g))).connectedComponentMk ⟨i, hiZK⟩, ?_⟩
  ext γ
  constructor
  · intro hγ
    unfold PhiY at hγ
    obtain ⟨hγZK, hγs⟩ := hγ
    refine ⟨⟨γ, hγZK⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    have hl : ∃ l ∈ compZ M (Δ \ T) i, F26.CoxeterMatrix.geometricForm M l γ ≠ 0 := by
      by_contra hno
      push_neg at hno
      have h0 := fP_span_zero hno hγs
      rw [hself γ hγZK] at h0
      norm_num at h0
    obtain ⟨l, hl, hlγ⟩ := hl
    have hlZ := cz_mem hl
    obtain ⟨hi', hlZ', hr⟩ := hl
    have hr1 : (D2.rootGraph M (D2.ZK cs Set.univ (R0B.conj u g))).Reachable ⟨i, hiZK⟩ ⟨l, hZZK l hlZ⟩ :=
      hr.map φ
    have hr2 : (D2.rootGraph M (D2.ZK cs Set.univ (R0B.conj u g))).Reachable ⟨l, hZZK l hlZ⟩ ⟨γ, hγZK⟩ := by
      by_cases hle : l = γ
      · subst hle
        exact SimpleGraph.Reachable.refl _
      · apply SimpleGraph.Adj.reachable
        unfold D2.rootGraph
        rw [SimpleGraph.fromRel_adj]
        exact ⟨fun h => hle (congrArg Subtype.val h), Or.inl hlγ⟩
    exact (hr1.trans hr2).symm
  · rintro ⟨x, hx, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hx
    obtain ⟨p⟩ := hx.symm
    have h := hwalk _ _ p (Submodule.subset_span (cz_self hi))
    unfold PhiY
    exact ⟨x.2, h⟩

theorem p4conn_proof : P4Conn := p4conn_of p4h_proof

end D12S

namespace D12S

open F26

open Classical in
/-- A connected finite set `Y` of vectors carried injectively into the simple roots of `W` with equal form values has
at most one branch node (Lemma 11.1 on the restricted Coxeter system of `K = ι(Y)`; the carrying as in `p3g_proof`). -/
theorem branch_unique_Y {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (Y : Finset (B →₀ ℝ)) (ι : (B →₀ ℝ) → B) (hinj : Set.InjOn ι (↑Y : Set (B →₀ ℝ)))
    (hform : ∀ a ∈ Y, ∀ b ∈ Y, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b)))
    (hconn : (D2.rootGraph M (↑Y : Set (B →₀ ℝ))).Connected) (a b : (↑Y : Set (B →₀ ℝ)))
    (ha : D2.IsBranch (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) a)
    (hb : D2.IsBranch (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) b) : a = b := by
  let K : Set B := ι '' (↑Y : Set (B →₀ ℝ))
  let f : (↑Y : Set (B →₀ ℝ)) → K := fun a => ⟨ι a, a, a.2, rfl⟩
  have hfbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext (hinj a.2 b.2 h)
    · rintro ⟨k, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  let eY : (↑Y : Set (B →₀ ℝ)) ≃ K := Equiv.ofBijective f hfbij
  have heYv : ∀ a, ((eY a : K) : B) = ι a := fun a => rfl
  haveI : Finite (F13.restrictMatrix M K).Group := Finite.of_injective _ (F13.Para.psi_injective cs K)
  let MK : CoxeterMatrix K := F13.restrictMatrix M K
  have hMK : ∀ x y : K, MK.M x y = M.M x y := fun x y => rfl
  have hsymm : ∀ x z : B →₀ ℝ, F26.CoxeterMatrix.geometricForm M x z = F26.CoxeterMatrix.geometricForm M z x := by
    intro x z
    have h := HXR2Aux.formP_symm (M := M) x z
    rw [HXD11T.fP_def, HXD11T.fP_def] at h
    linarith
  have hlab : ∀ a b : (↑Y : Set (B →₀ ℝ)),
      (MK.M (eY a) (eY b) ≠ 2 ↔ F26.CoxeterMatrix.geometricForm M a b ≠ 0) := by
    intro a b
    rw [hMK, heYv, heYv]
    have hcos := P3GA.fP_simple M (ι a) (ι b)
    rw [← hform a a.2 b b.2, HXD11T.fP_def] at hcos
    constructor
    · intro h h0
      apply h
      rw [h0] at hcos
      have h1 : Real.cos (Real.pi / (M.M (ι a) (ι b) : ℕ)) = 0 := by linarith
      exact (D10.cos_pi_div_eq_zero_iff _).mp h1
    · intro h h2
      apply h
      rw [h2] at hcos
      simp only [Nat.cast_ofNat, Real.cos_pi_div_two, neg_zero, mul_zero] at hcos
      linarith
  have hadjK : ∀ a b : (↑Y : Set (B →₀ ℝ)),
      (F26.coxeterGraph MK).Adj (eY a) (eY b) ↔ (D2.rootGraph M (↑Y : Set (B →₀ ℝ))).Adj a b := by
    intro a b
    rw [D1Aux.adj_iff]
    unfold D2.rootGraph
    rw [SimpleGraph.fromRel_adj, eY.injective.ne_iff]
    have hl := hlab a b
    constructor
    · rintro ⟨hne, h2⟩
      exact ⟨hne, Or.inl (hl.mp h2)⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, hl.mpr h⟩
      · refine ⟨hne, hl.mpr ?_⟩
        rw [hsymm]
        exact h
  let ψ : D2.rootGraph M (↑Y : Set (B →₀ ℝ)) ≃g F26.coxeterGraph MK :=
    { toEquiv := eY, map_rel_iff' := fun {a b} => hadjK a b }
  obtain ⟨a0⟩ := hconn.nonempty
  have hconnK : (F26.coxeterGraph MK).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨ψ a0, fun w => ?_⟩
    have h := (hconn.preconnected a0 (ψ.symm w)).map ψ.toHom
    have e : ψ.toHom (ψ.symm w) = w := ψ.apply_symm_apply w
    rw [e] at h
    exact h
  have hirrK : IsIrreducible MK := ⟨⟨ψ a0⟩, hconnK⟩
  have hD1 := D1.unitProof_D1 K (F13.restrictMatrix M K).Group MK (F13.restrictMatrix M K).toCoxeterSystem hirrK
  obtain ⟨⟨-, huniq, -, -⟩, -, -⟩ := hD1
  have h1 : D2.IsBranch (F26.coxeterGraph MK) (ψ a) := by
    unfold D2.IsBranch at ha ⊢
    rw [P2B.neighborSet_iso ψ a, Set.ncard_image_of_injective _ ψ.injective]
    exact ha
  have h2 : D2.IsBranch (F26.coxeterGraph MK) (ψ b) := by
    unfold D2.IsBranch at hb ⊢
    rw [P2B.neighborSet_iso ψ b, Set.ncard_image_of_injective _ ψ.injective]
    exact hb
  exact ψ.injective (huniq _ _ h1 h2)

open Classical in
/-- two nodes with `OddB` and the same `Φ_Y` are equal: `Φ_Y ∩ Z = Y` (linear independence of `Δ`), so they lie
in one component `Y`, and `Y` has one branch node (`branch_unique_Y`). -/
theorem p4inj_proof : P4Inj := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i hi j hj hOi hOj hPhi
  have hsit' := hsit
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit'
  obtain ⟨ι, hinj, hform⟩ := transportF_proof B W M cs hirr hcard χ e q hq Δ hΔ
  have hjΔ : j ∈ Δ := (Finset.mem_sdiff.mp hj).1
  have hjZK : j ∈ D2.ZK cs Set.univ (R0B.conj u g) :=
    (zk_eq hsit j).mpr ⟨(hΔ.1 (Finset.mem_coe.mpr hjΔ)).1, by
      have h0 : j ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := Submodule.subset_span (Finset.mem_coe.mpr hj)
      convert h0⟩
  have hjPj : j ∈ PhiY cs u g (Δ \ T) j := by
    unfold PhiY
    exact ⟨hjZK, Submodule.subset_span (cz_self hj)⟩
  rw [← hPhi] at hjPj
  have hjspan : j ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := hjPj.2
  have hjc : j ∈ compZ M (Δ \ T) i := by
    by_contra hn
    have himg : (fun x : Δ => (x : B →₀ ℝ)) '' {x : Δ | (x : B →₀ ℝ) ∈ compZ M (Δ \ T) i} =
        compZ M (Δ \ T) i := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hz
        exact ⟨⟨z, (Finset.mem_sdiff.mp (cz_mem hz)).1⟩, hz, rfl⟩
    have h := hΔ.2.1.notMem_span_image (s := {x : Δ | (x : B →₀ ℝ) ∈ compZ M (Δ \ T) i})
      (x := ⟨j, hjΔ⟩) hn
    apply h
    rw [himg]
    exact hjspan
  -- the nodes of `Y` as a finset
  set Yf : Finset (B →₀ ℝ) := (Δ \ T).filter (fun l => l ∈ compZ M (Δ \ T) i) with hYfdef
  have hmemY : ∀ x, x ∈ Yf ↔ x ∈ Δ \ T ∧ x ∈ compZ M (Δ \ T) i := fun x => Finset.mem_filter
  have hYf : (↑Yf : Set (B →₀ ℝ)) = compZ M (Δ \ T) i := by
    ext x
    constructor
    · intro hx
      exact ((hmemY x).mp (Finset.mem_coe.mp hx)).2
    · intro hx
      exact Finset.mem_coe.mpr ((hmemY x).mpr ⟨cz_mem hx, hx⟩)
  have hYfΔ : ∀ x ∈ Yf, x ∈ Δ := fun x hx => (Finset.mem_sdiff.mp ((hmemY x).mp hx).1).1
  have hi0Y : i ∈ Yf := (hmemY i).mpr ⟨hi, hi, hi, SimpleGraph.Reachable.refl _⟩
  -- `Y` is connected
  have hwalk : ∀ (a b : (↑(Δ \ T) : Set (B →₀ ℝ))) (p : (D2.rootGraph M (↑(Δ \ T) : Set (B →₀ ℝ))).Walk a b)
      (ha : (a : B →₀ ℝ) ∈ Yf), ∃ hb : (b : B →₀ ℝ) ∈ Yf,
        (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a c b hadj p ih =>
      intro ha
      have hc : (c : B →₀ ℝ) ∈ Yf := by
        obtain ⟨-, h0, ha', hr⟩ := (hmemY _).mp ha
        exact (hmemY _).mpr ⟨c.2, h0, c.2, hr.trans hadj.reachable⟩
      obtain ⟨hb, hr⟩ := ih hc
      refine ⟨hb, SimpleGraph.Reachable.trans ?_ hr⟩
      apply SimpleGraph.Adj.reachable
      unfold D2.rootGraph at hadj ⊢
      rw [SimpleGraph.fromRel_adj] at hadj ⊢
      refine ⟨fun h => hadj.1 ?_, hadj.2⟩
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  have hfrom0 : ∀ x : (↑Yf : Set (B →₀ ℝ)),
      (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Reachable ⟨i, hi0Y⟩ x := by
    intro x
    obtain ⟨-, h0, hx', hr⟩ := (hmemY _).mp x.2
    obtain ⟨p⟩ := hr
    obtain ⟨hb, hr2⟩ := hwalk _ _ p hi0Y
    exact hr2
  have hconn : (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨fun x z => (hfrom0 x).symm.trans (hfrom0 z), ⟨⟨i, hi0Y⟩⟩⟩
  have hinjY : Set.InjOn ι (↑Yf : Set (B →₀ ℝ)) := fun a ha b hb h => hinj (hYfΔ a ha) (hYfΔ b hb) h
  have hformY : ∀ a ∈ Yf, ∀ b ∈ Yf, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b)) :=
    fun a ha b hb => hform a (hYfΔ a ha) b (hYfΔ b hb)
  have key : ∀ (Ys Ys' : Set (B →₀ ℝ)) (a b : B →₀ ℝ) (ha : a ∈ Ys) (hb : b ∈ Ys'),
      Ys = ↑Yf → Ys' = ↑Yf → D2.IsBranch (D2.rootGraph M Ys) ⟨a, ha⟩ →
      D2.IsBranch (D2.rootGraph M Ys') ⟨b, hb⟩ → a = b := by
    intro Ys Ys' a b ha hb hYs hYs' h1 h2
    subst hYs
    subst hYs'
    exact congrArg Subtype.val (branch_unique_Y cs Yf ι hinjY hformY hconn ⟨a, ha⟩ ⟨b, hb⟩ h1 h2)
  obtain ⟨hi', -, hbi, -, -⟩ := hOi
  obtain ⟨hj', -, hbj, -, -⟩ := hOj
  exact key _ _ i j hi' hj' hYf.symm ((cz_eq hjc).trans hYf.symm) hbi hbj

end D12S

namespace D12S

open F26

/-- a connected finite set `Y` of vectors, carried injectively into the simple
roots of `W` with equal form values, with a branch node with three arms, each with an odd number of nodes: some element of
the monoid generated by the reflections in the vectors of `Y` acts as `-1` on `span Y`. -/
def D9Y : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (Y : Finset (B →₀ ℝ)) (ι : (B →₀ ℝ) → B), Set.InjOn ι (↑Y : Set (B →₀ ℝ)) →
    (∀ a ∈ Y, ∀ b ∈ Y, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b))) →
    (D2.rootGraph M (↑Y : Set (B →₀ ℝ))).Connected →
    ∀ b : (↑Y : Set (B →₀ ℝ)), D2.IsBranch (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) b →
    Nat.card (D2.Arm (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) b) = 3 →
    (∀ A : D2.Arm (D2.rootGraph M (↑Y : Set (B →₀ ℝ))) b, Odd A.supp.ncard) →
    ∃ m ∈ Submonoid.closure (D2.refl M '' (↑Y : Set (B →₀ ℝ))),
      ∀ x ∈ Submodule.span ℝ (↑Y : Set (B →₀ ℝ)), m x = -x

section YF

variable {B : Type} {M : CoxeterMatrix B}

open Classical in
theorem yf_coe (Z : Finset (B →₀ ℝ)) (i : B →₀ ℝ) :
    (↑(Z.filter (fun l => l ∈ compZ M Z i)) : Set (B →₀ ℝ)) = compZ M Z i := by
  ext x
  constructor
  · intro hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  · intro hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨cz_mem hx, hx⟩)

open Classical in
/-- The component `Y` of `i` in the diagram of `Z` is connected. -/
theorem yf_conn (Z : Finset (B →₀ ℝ)) {i : B →₀ ℝ} (hi : i ∈ Z) :
    (D2.rootGraph M (↑(Z.filter (fun l => l ∈ compZ M Z i)) : Set (B →₀ ℝ))).Connected := by
  set Yf : Finset (B →₀ ℝ) := Z.filter (fun l => l ∈ compZ M Z i) with hYfdef
  have hmemY : ∀ x, x ∈ Yf ↔ x ∈ Z ∧ x ∈ compZ M Z i := fun x => Finset.mem_filter
  have hi0Y : i ∈ Yf := (hmemY i).mpr ⟨hi, hi, hi, SimpleGraph.Reachable.refl _⟩
  have hwalk : ∀ (a b : (↑Z : Set (B →₀ ℝ))) (p : (D2.rootGraph M (↑Z : Set (B →₀ ℝ))).Walk a b)
      (ha : (a : B →₀ ℝ) ∈ Yf), ∃ hb : (b : B →₀ ℝ) ∈ Yf,
        (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a c b hadj p ih =>
      intro ha
      have hc : (c : B →₀ ℝ) ∈ Yf := by
        obtain ⟨-, h0, ha', hr⟩ := (hmemY _).mp ha
        exact (hmemY _).mpr ⟨c.2, h0, c.2, hr.trans hadj.reachable⟩
      obtain ⟨hb, hr⟩ := ih hc
      refine ⟨hb, SimpleGraph.Reachable.trans ?_ hr⟩
      apply SimpleGraph.Adj.reachable
      unfold D2.rootGraph at hadj ⊢
      rw [SimpleGraph.fromRel_adj] at hadj ⊢
      refine ⟨fun h => hadj.1 ?_, hadj.2⟩
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  have hfrom0 : ∀ x : (↑Yf : Set (B →₀ ℝ)),
      (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Reachable ⟨i, hi0Y⟩ x := by
    intro x
    obtain ⟨-, h0, hx', hr⟩ := (hmemY _).mp x.2
    obtain ⟨p⟩ := hr
    obtain ⟨hb, hr2⟩ := hwalk _ _ p hi0Y
    exact hr2
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x z => (hfrom0 x).symm.trans (hfrom0 z), ⟨⟨i, hi0Y⟩⟩⟩

end YF

open Classical in
/-- `Y` is a simple system of `Φ_Y` (coefficients outside `Y` vanish, by the dual vectors `e_δ`) with the odd
branch diagram of `OddB`; `u^g` keeps `Z(u^g)` and `span Y`, and maps the finite set `Φ_Y` into, hence
onto, itself. -/
theorem p4fwd_of (hD9 : D9Y) : P4Fwd := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i hi hOi
  have hsit' := hsit
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit'
  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  obtain ⟨ι, hinj, hform⟩ := transportF_proof B W M cs hirr hcard χ e q hq Δ hΔ
  have hZZK : ∀ l ∈ Δ \ T, l ∈ D2.ZK cs Set.univ (R0B.conj u g) := by
    intro l hl
    refine (zk_eq hsit l).mpr ⟨(hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hl).1)).1, ?_⟩
    have h0 : l ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := Submodule.subset_span (Finset.mem_coe.mpr hl)
    convert h0
  have hsymm : ∀ a b : B →₀ ℝ, F26.CoxeterMatrix.geometricForm M a b = F26.CoxeterMatrix.geometricForm M b a := by
    intro a b
    have hs := HXR2Aux.formP_symm (M := M) a b
    rw [HXD11T.fP_def, HXD11T.fP_def] at hs
    linarith
  -- the nodes of `Y`
  set Yf : Finset (B →₀ ℝ) := (Δ \ T).filter (fun l => l ∈ compZ M (Δ \ T) i) with hYfdef
  have hYf : (↑Yf : Set (B →₀ ℝ)) = compZ M (Δ \ T) i := yf_coe (Δ \ T) i
  have hmemY : ∀ x, x ∈ Yf ↔ x ∈ Δ \ T ∧ x ∈ compZ M (Δ \ T) i := fun x => Finset.mem_filter
  have hYfΔ : ∀ x ∈ Yf, x ∈ Δ := fun x hx => (Finset.mem_sdiff.mp ((hmemY x).mp hx).1).1
  have hconn : (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Connected := yf_conn (Δ \ T) hi
  have hinjY : Set.InjOn ι (↑Yf : Set (B →₀ ℝ)) := fun a ha b hb h => hinj (hYfΔ a ha) (hYfΔ b hb) h
  have hformY : ∀ a ∈ Yf, ∀ b ∈ Yf, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b)) :=
    fun a ha b hb => hform a (hYfΔ a ha) b (hYfΔ b hb)
  have hYPhi : ∀ l ∈ compZ M (Δ \ T) i, l ∈ PhiY cs u g (Δ \ T) i := by
    intro l hl
    unfold PhiY
    exact ⟨hZZK l (cz_mem hl), Submodule.subset_span hl⟩
  have hPhiY : ∀ γ ∈ PhiY cs u g (Δ \ T) i, γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := fun γ hγ => hγ.2
  obtain ⟨hi', hstar, hbr, hc3, hodd⟩ := hOi
  -- (1) `Y` is a simple system of `Φ_Y` with an odd branch diagram
  have hexp : ∀ x ∈ R0.PhiQ cs q, 0 < E1.formP M x ρ → x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Yf, 0 ≤ c δ) ∧ x = ∑ δ ∈ Yf, c δ • δ := by
    intro x hxQ hxpos hxs
    obtain ⟨c, hc0, hcx⟩ := hgen x hxQ hxpos
    have hcoef : ∀ δ ∈ Δ, c δ = E1.formP M x (ev δ) := by
      intro δ hδΔ
      have h := fP_sum (M := M) Δ c (ev δ)
      rw [← hcx] at h
      rw [h, Finset.sum_eq_single δ (fun b hb hne => by rw [hdual b hb δ hδΔ, if_neg hne, mul_zero])
        (fun h' => absurd hδΔ h'), hdual δ hδΔ δ hδΔ, if_pos rfl, mul_one]
    have hzero : ∀ δ ∈ Δ, δ ∉ Yf → c δ = 0 := by
      intro δ hδΔ hδY
      rw [hcoef δ hδΔ]
      apply fP_span_zero _ hxs
      intro l hl
      have hlY : l ∈ Yf := (hmemY l).mpr ⟨cz_mem hl, hl⟩
      have h1 := hdual l (hYfΔ l hlY) δ hδΔ
      have hne : l ≠ δ := fun h => hδY (h ▸ hlY)
      rw [if_neg hne, HXD11T.fP_def] at h1
      linarith
    refine ⟨c, fun δ hδ => hc0 δ (hYfΔ δ hδ), ?_⟩
    rw [hcx]
    symm
    apply Finset.sum_subset (fun δ hδ => hYfΔ δ hδ)
    intro δ hδΔ hδY
    rw [hzero δ hδΔ hδY, zero_smul]
  have hsimp : D2.IsSimpleSys (PhiY cs u g (Δ \ T) i) Yf := by
    refine ⟨fun x hx => hYPhi x (hYf ▸ hx), ?_, ?_⟩
    · exact hΔ.2.1.comp (fun x : Yf => (⟨x.1, hYfΔ x.1 x.2⟩ : Δ))
        (fun a b h => Subtype.ext (Subtype.mk.inj h))
    · intro γ hγ
      have hγQ : γ ∈ R0.PhiQ cs q := ((zk_eq hsit γ).mp hγ.1).1
      rcases (hreg γ hγQ).lt_or_gt with hneg | hpos
      · have hmQ : -γ ∈ R0.PhiQ cs q := by
          have h := HXD3Lib.refl_mem_PhiQ q hγQ hγQ
          rw [HXD3Lib.refl_self hγQ.1] at h
          exact h
        have hmpos : 0 < E1.formP M (-γ) ρ := by
          rw [HXR2Aux.formP_neg_left]
          linarith
        obtain ⟨c, hc0, hc⟩ := hexp (-γ) hmQ hmpos (Submodule.neg_mem _ (hPhiY γ hγ))
        refine ⟨c, hc0, Or.inr ?_⟩
        rw [← hc, neg_neg]
      · obtain ⟨c, hc0, hc⟩ := hexp γ hγQ hpos (hPhiY γ hγ)
        exact ⟨c, hc0, Or.inl hc⟩
  have hodd' : D2.HasOddBranch (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))) := by
    rw [hYf]
    exact ⟨⟨i, hi'⟩, hbr, hc3, hodd⟩
  -- (2) item 5 of Lemma 11.3
  obtain ⟨-, -, -, -, -, -, h45⟩ := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  obtain ⟨T', hT'Δ, hT'cone, -, -, -, h5⟩ := h45 D hD g hg hgD
  have hTT : T' = T := by
    have hc : coneT ev T' = coneT ev T := hT'cone.symm.trans hTcone
    exact Finset.Subset.antisymm (P3V.cone_inj hT'Δ hTΔ hdual hc) (P3V.cone_inj hTΔ hT'Δ hdual hc.symm)
  dsimp only at h5
  rw [hTT] at h5
  obtain ⟨-, -, -, ⟨κ, hκ, w0, hw0, hug⟩, -⟩ := h5
  -- orthogonality of `span Y` to the other nodes of `Z`
  have horthZ : ∀ l ∈ Δ \ T, l ∉ compZ M (Δ \ T) i → ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
      E1.formP M l x = 0 := by
    intro l hlZ hli x hx
    have hortho : ∀ l' ∈ compZ M (Δ \ T) i, F26.CoxeterMatrix.geometricForm M l' l = 0 := by
      intro l' hl'
      by_contra hne
      obtain ⟨hi'', hl'', hr⟩ := hl'
      by_cases hll : l' = l
      · subst hll
        exact hli ⟨hi'', hl'', hr⟩
      · apply hli
        refine ⟨hi'', Finset.mem_coe.mpr hlZ, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
        unfold D2.rootGraph
        rw [SimpleGraph.fromRel_adj]
        exact ⟨fun h => hll (congrArg Subtype.val h), Or.inl hne⟩
    have h0 := fP_span_zero hortho hx
    rw [HXD11T.fP_def, hsymm] at h0
    rw [HXD11T.fP_def]
    linarith
  -- `y` acts on `span Y` as an element of the monoid of the reflections in `Φ_Y`
  have hgenY : ∀ (r : W) (l : B →₀ ℝ), l ∈ Δ \ T →
      CoxeterSystem.geometricRepresentation cs r = D2.refl M l →
      ∃ m ∈ Submonoid.closure (D2.refl M '' PhiY cs u g (Δ \ T) i),
        ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
          CoxeterSystem.geometricRepresentation cs r x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) ∧
          CoxeterSystem.geometricRepresentation cs r x = m x := by
    intro r l hlZ hrl
    have hlroot : l ∈ roots cs := (hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hlZ).1)).1.1
    by_cases hli : l ∈ compZ M (Δ \ T) i
    · refine ⟨D2.refl M l, Submonoid.subset_closure ⟨l, hYPhi l hli, rfl⟩, fun x hx => ⟨?_, by rw [hrl]⟩⟩
      rw [hrl, HXD3Lib.refl_apply_root hlroot]
      exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (Submodule.subset_span hli))
    · refine ⟨1, Submonoid.one_mem _, fun x hx => ?_⟩
      have h0 : E1.formP M l x = 0 := horthZ l hlZ hli x hx
      have e : CoxeterSystem.geometricRepresentation cs r x = x := by
        rw [hrl, HXD3Lib.refl_apply_root hlroot, h0, zero_smul, sub_zero]
      exact ⟨by rw [e]; exact hx, e.trans rfl⟩
  have hw0' : w0 ∈ (Subgroup.closure _).toSubmonoid := hw0
  rw [Subgroup.closure_toSubmonoid] at hw0'
  have hA : ∃ m ∈ Submonoid.closure (D2.refl M '' PhiY cs u g (Δ \ T) i),
      ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
        CoxeterSystem.geometricRepresentation cs w0 x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) ∧
        CoxeterSystem.geometricRepresentation cs w0 x = m x := by
    clear hug hw0
    induction hw0' using Submonoid.closure_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · obtain ⟨l, hl, hrl⟩ := hr
        exact hgenY r l (by convert hl) hrl
      · obtain ⟨l, hl, hrl⟩ := Set.mem_inv.mp hr
        have hlZ : l ∈ Δ \ T := by convert hl
        have hlroot : l ∈ roots cs := (hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hlZ).1)).1.1
        have hrl' : CoxeterSystem.geometricRepresentation cs r = D2.refl M l := by
          apply LinearMap.ext
          intro x
          have e := HXR5.rep_rep_inv cs r (D2.refl M l x)
          rw [hrl, HXD3Lib.refl_invol hlroot] at e
          exact e
        exact hgenY r l hlZ hrl'
    | one =>
      refine ⟨1, Submonoid.one_mem _, fun x hx => ?_⟩
      have e := HXD3Lib.rep_one' (cs := cs) x
      exact ⟨by rw [e]; exact hx, e.trans rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨ma, hma, hfa⟩ := ha
      obtain ⟨mb, hmb, hfb⟩ := hb
      refine ⟨ma * mb, Submonoid.mul_mem _ hma hmb, fun x hx => ?_⟩
      obtain ⟨hb1, hb2⟩ := hfb x hx
      obtain ⟨ha1, ha2⟩ := hfa _ hb1
      have e1 := HXR5.rep_mul cs a b x
      refine ⟨by rw [e1]; exact ha1, ?_⟩
      rw [e1, ha2]
      exact congrArg ma hb2
  obtain ⟨m1, hm1, hf1⟩ := hA
  -- `κ = 1` on `span Y`
  have hκid : ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i), κ x = x := by
    intro x hx
    have hEq : Set.EqOn κ (LinearMap.id : Module.End ℝ (B →₀ ℝ)) (compZ M (Δ \ T) i) := by
      intro l hl
      have h1 := hκ l (by convert cz_mem hl)
      have h2 := hstar l hl
      unfold starF at h2
      rw [h1, LinearMap.id_apply]
      exact h2
    exact LinearMap.eqOn_span hEq hx
  have hYZ : ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i), x ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) :=
    fun x hx => Submodule.span_mono (fun l hl => Finset.mem_coe.mpr (cz_mem hl)) hx
  have hrep : ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
      CoxeterSystem.geometricRepresentation cs (R0B.conj u g) x = -(m1 x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hf1 x hx
    rw [hug x (by convert hYZ x hx), hκid _ h1, h2]

  have hD9' : ∀ (Ys : Set (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ Ys), Ys = ↑Yf →
      D2.IsBranch (D2.rootGraph M Ys) ⟨b, hb⟩ → Nat.card (D2.Arm (D2.rootGraph M Ys) ⟨b, hb⟩) = 3 →
      (∀ A : D2.Arm (D2.rootGraph M Ys) ⟨b, hb⟩, Odd A.supp.ncard) →
      ∃ m ∈ Submonoid.closure (D2.refl M '' Ys), ∀ x ∈ Submodule.span ℝ Ys, m x = -x := by
    intro Ys b hb hYs h1 h2 h3
    subst hYs
    exact hD9 B W M cs Yf ι hinjY hformY hconn ⟨b, hb⟩ h1 h2 h3
  obtain ⟨mn, hmn, hneg⟩ := hD9' _ i hi' hYf.symm hbr hc3 hodd
  have hmn' : mn ∈ Submonoid.closure (D2.refl M '' PhiY cs u g (Δ \ T) i) :=
    Submonoid.closure_mono (Set.image_mono (fun l hl => hYPhi l hl)) hmn
  have hspan : ∀ x ∈ Submodule.span ℝ (PhiY cs u g (Δ \ T) i), x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) :=
    fun x hx => (Submodule.span_le.mpr (fun γ hγ => hPhiY γ hγ)) hx
  have hmaps : ∀ γ ∈ PhiY cs u g (Δ \ T) i,
      CoxeterSystem.geometricRepresentation cs (R0B.conj u g) γ ∈ PhiY cs u g (Δ \ T) i := by
    intro γ hγ
    unfold PhiY
    refine ⟨?_, ?_⟩
    · have h := P2B.zk_image cs (R0B.conj u g) (R0B.conj u g)
      rw [mul_inv_cancel_right] at h
      rw [h]
      exact ⟨γ, hγ.1, rfl⟩
    · obtain ⟨h1, h2⟩ := hf1 γ (hPhiY γ hγ)
      rw [hrep γ (hPhiY γ hγ)]
      rw [h2] at h1
      exact Submodule.neg_mem _ h1
  have hfinY : (PhiY cs u g (Δ \ T) i).Finite :=
    (HXR5.roots_finite cs).subset (fun x hx => hx.1.1.1)
  refine ⟨⟨Yf, hsimp, hodd'⟩, ?_, ⟨mn * m1, Submonoid.mul_mem _ hmn' hm1, fun x hx => ?_⟩⟩
  · apply Set.Subset.antisymm (by rintro _ ⟨γ, hγ, rfl⟩; exact hmaps γ hγ)
    intro γ hγ
    haveI : Finite ↥(PhiY cs u g (Δ \ T) i) := hfinY.to_subtype
    let f : ↥(PhiY cs u g (Δ \ T) i) → ↥(PhiY cs u g (Δ \ T) i) :=
      fun x => ⟨CoxeterSystem.geometricRepresentation cs (R0B.conj u g) x, hmaps x x.2⟩
    have hfi : Function.Injective f := fun a b h => Subtype.ext (P2B.rep_inj cs _ (Subtype.mk.inj h))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hfi ⟨γ, hγ⟩
    exact ⟨x, x.2, Subtype.mk.inj hx⟩
  · have hxY := hspan x hx
    rw [hrep x hxY]
    have hm1x : m1 x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
      obtain ⟨h1, h2⟩ := hf1 x hxY
      rw [h2] at h1
      exact h1
    show -(m1 x) = mn (m1 x)
    rw [hneg _ hm1x]

end D12S

namespace D12S

open F26

theorem refl_norm1 {B : Type} [Fintype B] {M : CoxeterMatrix B} {γ : B →₀ ℝ}
    (h1 : CoxeterMatrix.geometricForm M γ γ = 1) (v : B →₀ ℝ) :
    D2.refl M γ v = v - E1.formP M γ v • γ := by
  have h2 : E1.formP M γ v = 2 * CoxeterMatrix.geometricForm M γ v := rfl
  rw [h2]
  simp only [D2.refl, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, h1, div_one, smul_smul]

open Classical in
/-- the element `w = s_{k_1} ⋯ s_{k_r}` acting as
`-1` on `V_K` is carried by the linear map `Ψ : α_k ↦ δ_k` (which intertwines `s_k` with the reflection in `δ_k`, as the form
values agree) to the product of the reflections in the `δ_{k_j}`, which acts as `-1` on `span Y = Ψ(V_K)`. -/
theorem d9y_proof : D9Y := by
  intro B W _ M _ _ cs Y ι hinj hform hconn b hbr hc3 hodd
  let K : Set B := ι '' (↑Y : Set (B →₀ ℝ))
  let f : (↑Y : Set (B →₀ ℝ)) → K := fun a => ⟨ι a, a, a.2, rfl⟩
  have hfbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext (hinj a.2 b.2 h)
    · rintro ⟨k, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  let eY : (↑Y : Set (B →₀ ℝ)) ≃ K := Equiv.ofBijective f hfbij
  have heYv : ∀ a, ((eY a : K) : B) = ι a := fun a => rfl
  haveI : Finite (F13.restrictMatrix M K).Group := Finite.of_injective _ (F13.Para.psi_injective cs K)
  let MK : CoxeterMatrix K := F13.restrictMatrix M K
  have hMK : ∀ x y : K, MK.M x y = M.M x y := fun x y => rfl
  have hsymm : ∀ x z : B →₀ ℝ, F26.CoxeterMatrix.geometricForm M x z = F26.CoxeterMatrix.geometricForm M z x := by
    intro x z
    have h := HXR2Aux.formP_symm (M := M) x z
    rw [HXD11T.fP_def, HXD11T.fP_def] at h
    linarith
  have hlab : ∀ a b : (↑Y : Set (B →₀ ℝ)),
      (MK.M (eY a) (eY b) ≠ 2 ↔ F26.CoxeterMatrix.geometricForm M a b ≠ 0) := by
    intro a b
    rw [hMK, heYv, heYv]
    have hcos := P3GA.fP_simple M (ι a) (ι b)
    rw [← hform a a.2 b b.2, HXD11T.fP_def] at hcos
    constructor
    · intro h h0
      apply h
      rw [h0] at hcos
      have h1 : Real.cos (Real.pi / (M.M (ι a) (ι b) : ℕ)) = 0 := by linarith
      exact (D10.cos_pi_div_eq_zero_iff _).mp h1
    · intro h h2
      apply h
      rw [h2] at hcos
      simp only [Nat.cast_ofNat, Real.cos_pi_div_two, neg_zero, mul_zero] at hcos
      linarith
  have hadjK : ∀ a b : (↑Y : Set (B →₀ ℝ)),
      (F26.coxeterGraph MK).Adj (eY a) (eY b) ↔ (D2.rootGraph M (↑Y : Set (B →₀ ℝ))).Adj a b := by
    intro a b
    rw [D1Aux.adj_iff]
    unfold D2.rootGraph
    rw [SimpleGraph.fromRel_adj, eY.injective.ne_iff]
    have hl := hlab a b
    constructor
    · rintro ⟨hne, h2⟩
      exact ⟨hne, Or.inl (hl.mp h2)⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, hl.mpr h⟩
      · refine ⟨hne, hl.mpr ?_⟩
        rw [hsymm]
        exact h
  let ψ : D2.rootGraph M (↑Y : Set (B →₀ ℝ)) ≃g F26.coxeterGraph MK :=
    { toEquiv := eY, map_rel_iff' := fun {a b} => hadjK a b }
  obtain ⟨a0⟩ := hconn.nonempty
  have hconnK : (F26.coxeterGraph MK).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨ψ a0, fun w => ?_⟩
    have h := (hconn.preconnected a0 (ψ.symm w)).map ψ.toHom
    have e : ψ.toHom (ψ.symm w) = w := ψ.apply_symm_apply w
    rw [e] at h
    exact h
  have hirrK : IsIrreducible MK := ⟨⟨ψ a0⟩, hconnK⟩
  obtain ⟨h1, h2, h3⟩ := P3GA.oddAt_iso ψ (b := b) ⟨hbr, hc3, hodd⟩
  set csK := (F13.restrictMatrix M K).toCoxeterSystem with hcsK
  obtain ⟨w, hw⟩ := D9.unitProof_D9 K (F13.restrictMatrix M K).Group MK csK hirrK (ψ b) h1 h2 h3
  obtain ⟨ω, rfl⟩ := csK.wordProd_surjective w
  let δ : K → B →₀ ℝ := fun k => ((eY.symm k : (↑Y : Set (B →₀ ℝ))) : B →₀ ℝ)
  have hδY : ∀ k, δ k ∈ (↑Y : Set (B →₀ ℝ)) := fun k => (eY.symm k).2
  have hιδ : ∀ k : K, ι (δ k) = (k : B) := by
    intro k
    have h := heYv (eY.symm k)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hgg : ∀ k j : K, CoxeterMatrix.geometricForm MK (simpleRoot k) (simpleRoot j) =
      CoxeterMatrix.geometricForm M (δ k) (δ j) := by
    intro k j
    have e1 := P3GA.fP_simple MK k j
    have e2 := hform (δ k) (hδY k) (δ j) (hδY j)
    rw [hιδ, hιδ, P3GA.fP_simple M] at e2
    rw [HXD11T.fP_def] at e1 e2
    rw [hMK k j] at e1
    linarith
  have hδnorm : ∀ k, CoxeterMatrix.geometricForm M (δ k) (δ k) = 1 := by
    intro k
    have e := hform (δ k) (hδY k) (δ k) (hδY k)
    rw [P3GA.fP_simple M, M.diagonal, Nat.cast_one, div_one, Real.cos_pi, HXD11T.fP_def] at e
    linarith
  let Ψ : (K →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.linearCombination ℝ δ
  have hΨs : ∀ k, Ψ (simpleRoot k) = δ k := by
    intro k
    show Finsupp.linearCombination ℝ δ (Finsupp.single k 1) = δ k
    rw [Finsupp.linearCombination_single, one_smul]
  have hlin : ∀ (k : K) (v : K →₀ ℝ),
      CoxeterMatrix.geometricForm MK (simpleRoot k) v = CoxeterMatrix.geometricForm M (δ k) (Ψ v) := by
    intro k v
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add f f' hf hf' => rw [map_add, map_add, map_add, hf, hf']
    | single j r =>
      have e : Finsupp.single j r = r • simpleRoot j := by
        show Finsupp.single j r = r • Finsupp.single j 1
        rw [Finsupp.smul_single_one]
      rw [e, map_smul, map_smul, hΨs, map_smul, hgg k j]
  have hint : ∀ (k : K) (v : K →₀ ℝ),
      Ψ (CoxeterSystem.geometricRepresentation csK (csK.simple k) v) = D2.refl M (δ k) (Ψ v) := by
    intro k v
    rw [F26.Glue.geometricRepresentation_simple_apply, refl_norm1 (hδnorm k), map_sub, map_smul, hΨs,
      HXD11T.fP_def, hlin k v]
  have hword : ∀ (ω : List K) (v : K →₀ ℝ),
      Ψ (CoxeterSystem.geometricRepresentation csK (csK.wordProd ω) v) =
        (ω.map (fun k => D2.refl M (δ k))).prod (Ψ v) := by
    intro ω
    induction ω with
    | nil =>
      intro v
      rw [CoxeterSystem.wordProd_nil, map_one, List.map_nil, List.prod_nil]
      rfl
    | cons k ω ih =>
      intro v
      rw [CoxeterSystem.wordProd_cons, map_mul, Module.End.mul_apply, hint, ih, List.map_cons, List.prod_cons,
        Module.End.mul_apply]
  refine ⟨(ω.map (fun k => D2.refl M (δ k))).prod, ?_, ?_⟩
  · apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact Submonoid.subset_closure ⟨δ k, hδY k, rfl⟩
  · intro x hx
    have hrange : x ∈ LinearMap.range Ψ := by
      rw [Finsupp.range_linearCombination]
      have hr : Set.range δ = (↑Y : Set (B →₀ ℝ)) := by
        ext z
        constructor
        · rintro ⟨k, rfl⟩
          exact hδY k
        · intro hz
          refine ⟨eY ⟨z, hz⟩, ?_⟩
          show ((eY.symm (eY ⟨z, hz⟩) : (↑Y : Set (B →₀ ℝ))) : B →₀ ℝ) = z
          rw [Equiv.symm_apply_apply]
      rw [hr]
      exact hx
    obtain ⟨v, rfl⟩ := hrange
    rw [← hword ω v, hw v, map_neg]

end D12S

namespace D12S

open F26

open Classical in
/-- if `Φ_Y` is an odd branch component of `u^g` (some simple system of `Φ_Y` has an odd branch diagram), the
diagram of `Y` itself has an odd branch node (the diagrams of two simple systems of `Φ_Y` agree). -/
def P4BDiag : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i ∈ Δ \ T, D2.IsOddComp cs Set.univ (R0B.conj u g) (PhiY cs u g (Δ \ T) i) →
      D2.HasOddBranch (D2.rootGraph M (compZ M (Δ \ T) i))

open Classical in
/-- if `Φ_Y` is an odd branch component of `u^g` and `Y` has an odd branch diagram, `*` is the identity on `Y`. -/
def P4BStar : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W)
    (D : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (wq g : W) (T : Finset (B →₀ ℝ))
    (y v : B →₀ ℝ), Sit B W M cs χ e q u C S g' D Δ ev wq g T y v →
    ∀ i ∈ Δ \ T, D2.IsOddComp cs Set.univ (R0B.conj u g) (PhiY cs u g (Δ \ T) i) →
      D2.HasOddBranch (D2.rootGraph M (compZ M (Δ \ T) i)) →
      ∀ l ∈ compZ M (Δ \ T) i, starF cs wq l = l

open Classical in
/-- the branch node `j` of `Y` has `OddB`. -/
theorem p4bwd_of (h1 : P4BDiag) (h2 : P4BStar) : P4Bwd := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i hi hodd
  have hY := h1 B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i hi hodd
  have hst := h2 B W M cs χ e q u C S g' D Δ ev wq g T y v hsit i hi hodd hY
  obtain ⟨⟨j, hj⟩, hbr, hc3, hoddA⟩ := hY
  refine ⟨j, hj, ?_⟩
  unfold OddB
  rw [cz_eq hj]
  exact ⟨hj, hst, hbr, hc3, hoddA⟩

theorem unit_of_bwd (h1 : P4BDiag) (h2 : P4BStar) : D12.UNIT_D12 :=
  unit_of_p4bij (p4bij_of p4h_proof p4conn_proof (p4fwd_of d9y_proof) (p4bwd_of h1 h2) p4inj_proof)

end D12S

namespace D12S

open F26

theorem fP_sum2 {B : Type} [Fintype B] {M : CoxeterMatrix B} (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ)
    (f : (B →₀ ℝ) → (B →₀ ℝ)) (y : B →₀ ℝ) :
    E1.formP M (∑ δ ∈ s, c δ • f δ) y = ∑ δ ∈ s, c δ * E1.formP M (f δ) y := by
  rw [HXD11T.fP_def, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, HXD11T.fP_def]
  ring

open Classical in
/--  `k` keeps the positive roots of `Φ_q`: a positive root with a positive coefficient
outside `Y` keeps it; one in `span Y` goes to a nonnegative combination of the `δ_{l^*}`. -/
theorem p4bstar_proof : P4BStar := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i hi hoddc hY l0 hl0
  have hsit' := hsit
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit'
  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  obtain ⟨ι, hinj, hform⟩ := transportF_proof B W M cs hirr hcard χ e q hq Δ hΔ
  have hZZK : ∀ l ∈ Δ \ T, l ∈ D2.ZK cs Set.univ (R0B.conj u g) := by
    intro l hl
    refine (zk_eq hsit l).mpr ⟨(hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hl).1)).1, ?_⟩
    have h0 : l ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := Submodule.subset_span (Finset.mem_coe.mpr hl)
    convert h0
  have hsymm : ∀ a b : B →₀ ℝ, F26.CoxeterMatrix.geometricForm M a b = F26.CoxeterMatrix.geometricForm M b a := by
    intro a b
    have hs := HXR2Aux.formP_symm (M := M) a b
    rw [HXD11T.fP_def, HXD11T.fP_def] at hs
    linarith
  -- the nodes of `Y`
  set Yf : Finset (B →₀ ℝ) := (Δ \ T).filter (fun l => l ∈ compZ M (Δ \ T) i) with hYfdef
  have hYf : (↑Yf : Set (B →₀ ℝ)) = compZ M (Δ \ T) i := yf_coe (Δ \ T) i
  have hmemY : ∀ x, x ∈ Yf ↔ x ∈ Δ \ T ∧ x ∈ compZ M (Δ \ T) i := fun x => Finset.mem_filter
  have hYfΔ : ∀ x ∈ Yf, x ∈ Δ := fun x hx => (Finset.mem_sdiff.mp ((hmemY x).mp hx).1).1
  have hconn : (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Connected := yf_conn (Δ \ T) hi
  have hinjY : Set.InjOn ι (↑Yf : Set (B →₀ ℝ)) := fun a ha b hb h => hinj (hYfΔ a ha) (hYfΔ b hb) h
  have hformY : ∀ a ∈ Yf, ∀ b ∈ Yf, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b)) :=
    fun a ha b hb => hform a (hYfΔ a ha) b (hYfΔ b hb)
  have hYPhi : ∀ l ∈ compZ M (Δ \ T) i, l ∈ PhiY cs u g (Δ \ T) i := by
    intro l hl
    unfold PhiY
    exact ⟨hZZK l (cz_mem hl), Submodule.subset_span hl⟩
  have hPhiY : ∀ γ ∈ PhiY cs u g (Δ \ T) i, γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := fun γ hγ => hγ.2
  -- (2) item 5 of Lemma 11.3
  obtain ⟨-, -, -, -, -, -, h45⟩ := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual wq hwq
  obtain ⟨T', hT'Δ, hT'cone, -, -, -, h5⟩ := h45 D hD g hg hgD
  have hTT : T' = T := by
    have hc : coneT ev T' = coneT ev T := hT'cone.symm.trans hTcone
    exact Finset.Subset.antisymm (P3V.cone_inj hT'Δ hTΔ hdual hc) (P3V.cone_inj hTΔ hT'Δ hdual hc.symm)
  dsimp only at h5
  rw [hTT] at h5
  obtain ⟨-, -, -, ⟨κ, hκ, w0, hw0, hug⟩, -⟩ := h5
  -- orthogonality of `span Y` to the other nodes of `Z`
  have horthZ : ∀ l ∈ Δ \ T, l ∉ compZ M (Δ \ T) i → ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
      E1.formP M l x = 0 := by
    intro l hlZ hli x hx
    have hortho : ∀ l' ∈ compZ M (Δ \ T) i, F26.CoxeterMatrix.geometricForm M l' l = 0 := by
      intro l' hl'
      by_contra hne
      obtain ⟨hi'', hl'', hr⟩ := hl'
      by_cases hll : l' = l
      · subst hll
        exact hli ⟨hi'', hl'', hr⟩
      · apply hli
        refine ⟨hi'', Finset.mem_coe.mpr hlZ, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
        unfold D2.rootGraph
        rw [SimpleGraph.fromRel_adj]
        exact ⟨fun h => hll (congrArg Subtype.val h), Or.inl hne⟩
    have h0 := fP_span_zero hortho hx
    rw [HXD11T.fP_def, hsymm] at h0
    rw [HXD11T.fP_def]
    linarith
  -- `y` acts on `span Y` as an element of the monoid of the reflections in `Φ_Y`
  have hgenY : ∀ (r : W) (l : B →₀ ℝ), l ∈ Δ \ T →
      CoxeterSystem.geometricRepresentation cs r = D2.refl M l →
      ∃ m ∈ Submonoid.closure (D2.refl M '' PhiY cs u g (Δ \ T) i),
        ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
          CoxeterSystem.geometricRepresentation cs r x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) ∧
          CoxeterSystem.geometricRepresentation cs r x = m x := by
    intro r l hlZ hrl
    have hlroot : l ∈ roots cs := (hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hlZ).1)).1.1
    by_cases hli : l ∈ compZ M (Δ \ T) i
    · refine ⟨D2.refl M l, Submonoid.subset_closure ⟨l, hYPhi l hli, rfl⟩, fun x hx => ⟨?_, by rw [hrl]⟩⟩
      rw [hrl, HXD3Lib.refl_apply_root hlroot]
      exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (Submodule.subset_span hli))
    · refine ⟨1, Submonoid.one_mem _, fun x hx => ?_⟩
      have h0 : E1.formP M l x = 0 := horthZ l hlZ hli x hx
      have e : CoxeterSystem.geometricRepresentation cs r x = x := by
        rw [hrl, HXD3Lib.refl_apply_root hlroot, h0, zero_smul, sub_zero]
      exact ⟨by rw [e]; exact hx, e.trans rfl⟩
  have hw0' : w0 ∈ (Subgroup.closure _).toSubmonoid := hw0
  rw [Subgroup.closure_toSubmonoid] at hw0'
  have hA : ∃ m ∈ Submonoid.closure (D2.refl M '' PhiY cs u g (Δ \ T) i),
      ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i),
        CoxeterSystem.geometricRepresentation cs w0 x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) ∧
        CoxeterSystem.geometricRepresentation cs w0 x = m x := by
    clear hug hw0
    induction hw0' using Submonoid.closure_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · obtain ⟨l, hl, hrl⟩ := hr
        exact hgenY r l (by convert hl) hrl
      · obtain ⟨l, hl, hrl⟩ := Set.mem_inv.mp hr
        have hlZ : l ∈ Δ \ T := by convert hl
        have hlroot : l ∈ roots cs := (hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hlZ).1)).1.1
        have hrl' : CoxeterSystem.geometricRepresentation cs r = D2.refl M l := by
          apply LinearMap.ext
          intro x
          have e := HXR5.rep_rep_inv cs r (D2.refl M l x)
          rw [hrl, HXD3Lib.refl_invol hlroot] at e
          exact e
        exact hgenY r l hlZ hrl'
    | one =>
      refine ⟨1, Submonoid.one_mem _, fun x hx => ?_⟩
      have e := HXD3Lib.rep_one' (cs := cs) x
      exact ⟨by rw [e]; exact hx, e.trans rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨ma, hma, hfa⟩ := ha
      obtain ⟨mb, hmb, hfb⟩ := hb
      refine ⟨ma * mb, Submonoid.mul_mem _ hma hmb, fun x hx => ?_⟩
      obtain ⟨hb1, hb2⟩ := hfb x hx
      obtain ⟨ha1, ha2⟩ := hfa _ hb1
      have e1 := HXR5.rep_mul cs a b x
      refine ⟨by rw [e1]; exact ha1, ?_⟩
      rw [e1, ha2]
      exact congrArg ma hb2
  obtain ⟨m1, hm1, hf1⟩ := hA
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).mp (hΔ.1 hδ)
  have hwqn : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      E1.formP M (CoxeterSystem.geometricRepresentation cs wq γ) ρ < 0 := by
    intro γ hγ hpos
    have h := ((hPos _).mp (hwq.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩))).2
    rw [HXR2Aux.formP_neg_left] at h
    linarith
  have hstarΔ : ∀ i ∈ Δ, starF cs wq i ∈ Δ := HXD3Lib.star_mem q ρ hreg Δ hΔP hΔ.2.1 hgen wq hwq.1 hwqn
  have hcoefG : ∀ (x : B →₀ ℝ) (c : (B →₀ ℝ) → ℝ), x = ∑ δ ∈ Δ, c δ • δ → ∀ δ ∈ Δ, c δ = E1.formP M x (ev δ) := by
    intro x c hcx δ hδΔ
    have h := fP_sum (M := M) Δ c (ev δ)
    rw [← hcx] at h
    rw [h, Finset.sum_eq_single δ (fun b hb hne => by rw [hdual b hb δ hδΔ, if_neg hne, mul_zero])
      (fun h' => absurd hδΔ h'), hdual δ hδΔ δ hδΔ, if_pos rfl, mul_one]
  have hYZ : ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i), x ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) :=
    fun x hx => Submodule.span_mono (fun l hl => Finset.mem_coe.mpr (cz_mem hl)) hx
  have hYsub : ∀ γ ∈ PhiY cs u g (Δ \ T) i, γ ∈ R0.PhiQ cs q := fun γ hγ => ((zk_eq hsit γ).mp hγ.1).1
  -- lifts of monoid elements to `G`, moving vectors inside `span Y`
  have lift : ∀ (A : Set (B →₀ ℝ)), (∀ γ ∈ A, γ ∈ R0.PhiQ cs q) →
      (∀ γ ∈ A, γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i)) →
      ∀ m ∈ Submonoid.closure (D2.refl M '' A), ∃ z ∈ R0B.Stab cs q,
        (∀ x, CoxeterSystem.geometricRepresentation cs z x = m x) ∧
        ∀ x, CoxeterSystem.geometricRepresentation cs z x - x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
    intro A hAQ hAY m hm
    induction hm using Submonoid.closure_induction with
    | mem m hm =>
      obtain ⟨γ, hγ, rfl⟩ := hm
      obtain ⟨τ, hτ, hτv⟩ := HXD3Lib.listProd_elem (cs := cs) q [γ]
        (fun x hx => by rw [List.mem_singleton.1 hx]; exact hAQ γ hγ)
      have hτ' : ∀ x, CoxeterSystem.geometricRepresentation cs τ x = D2.refl M γ x := fun x => by rw [hτv x]; simp
      refine ⟨τ, hτ, hτ', fun x => ?_⟩
      rw [hτ', HXD3Lib.refl_apply_root (hAQ γ hγ).1, sub_sub_cancel_left]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hAY γ hγ))
    | one =>
      refine ⟨1, F26.Glue.geometricRepresentation_one_apply cs q, fun x => ?_, fun x => ?_⟩
      · rw [HXD3Lib.rep_one' (cs := cs)]
        rfl
      · rw [HXD3Lib.rep_one' (cs := cs), sub_self]
        exact Submodule.zero_mem _
    | mul a b _ _ ha hb =>
      obtain ⟨za, hza, hfa, hqa⟩ := ha
      obtain ⟨zb, hzb, hfb, hqb⟩ := hb
      have hza' : CoxeterSystem.geometricRepresentation cs za q = q := hza
      have hzb' : CoxeterSystem.geometricRepresentation cs zb q = q := hzb
      refine ⟨za * zb, ?_, fun x => ?_, fun x => ?_⟩
      · show CoxeterSystem.geometricRepresentation cs (za * zb) q = q
        rw [HXR5.rep_mul, hzb', hza']
      · rw [HXR5.rep_mul, hfb, hfa, Module.End.mul_apply]
      · rw [HXR5.rep_mul]
        have h := Submodule.add_mem _ (hqa (CoxeterSystem.geometricRepresentation cs zb x)) (hqb x)
        rw [sub_add_sub_cancel] at h
        exact h
  -- the three lifts
  obtain ⟨-, -, -, g₀, hg₀, hg₀act⟩ := hoddc
  have hΓY : ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i), x ∈ Submodule.span ℝ (PhiY cs u g (Δ \ T) i) :=
    fun x hx => Submodule.span_mono (fun l hl => hYPhi l hl) hx
  obtain ⟨z0, hz0, hf0, hq0⟩ := lift _ hYsub hPhiY g₀ hg₀
  obtain ⟨z1, hz1, hf1', hq1⟩ := lift _ hYsub hPhiY m1 hm1
  obtain ⟨bY, hbr, hc3, hoddA⟩ := hY
  have hD9' : ∀ (Ys : Set (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ Ys), Ys = ↑Yf →
      D2.IsBranch (D2.rootGraph M Ys) ⟨b, hb⟩ → Nat.card (D2.Arm (D2.rootGraph M Ys) ⟨b, hb⟩) = 3 →
      (∀ A : D2.Arm (D2.rootGraph M Ys) ⟨b, hb⟩, Odd A.supp.ncard) →
      ∃ m ∈ Submonoid.closure (D2.refl M '' Ys), ∀ x ∈ Submodule.span ℝ Ys, m x = -x := by
    intro Ys b hb hYs h1 h2 h3
    subst hYs
    exact d9y_proof B W M cs Yf ι hinjY hformY hconn ⟨b, hb⟩ h1 h2 h3
  obtain ⟨mn, hmn, hneg⟩ := hD9' _ bY.1 bY.2 hYf.symm hbr hc3 hoddA
  obtain ⟨zn, hzn, hfn, hqn⟩ := lift (compZ M (Δ \ T) i)
    (fun l hl => (hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp (cz_mem hl)).1)).1)
    (fun l hl => Submodule.subset_span hl) mn hmn
  have hz0' : CoxeterSystem.geometricRepresentation cs z0 q = q := hz0
  have hz1' : CoxeterSystem.geometricRepresentation cs z1 q = q := hz1
  have hzn' : CoxeterSystem.geometricRepresentation cs zn q = q := hzn
  have hz1i' : CoxeterSystem.geometricRepresentation cs z1⁻¹ q = q := by
    have h := HXR5.rep_inv_rep cs z1 q
    rw [hz1'] at h
    exact h
  have hq1i : ∀ x, CoxeterSystem.geometricRepresentation cs z1⁻¹ x - x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
    intro x
    have h := Submodule.neg_mem _ (hq1 (CoxeterSystem.geometricRepresentation cs z1⁻¹ x))
    rw [HXR5.rep_rep_inv, neg_sub] at h
    exact h
  set k : W := zn * z0 * z1⁻¹ with hkdef
  have hkq : CoxeterSystem.geometricRepresentation cs k q = q := by
    rw [hkdef, HXR5.rep_mul, HXR5.rep_mul, hz1i', hz0', hzn']
  have hkQ : ∀ x, CoxeterSystem.geometricRepresentation cs k x - x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
    intro x
    have h := Submodule.add_mem _ (Submodule.add_mem _
      (hqn (CoxeterSystem.geometricRepresentation cs z0 (CoxeterSystem.geometricRepresentation cs z1⁻¹ x)))
      (hq0 (CoxeterSystem.geometricRepresentation cs z1⁻¹ x))) (hq1i x)
    rw [hkdef, HXR5.rep_mul, HXR5.rep_mul]
    convert h using 1
    abel
  -- `k = κ` on `span Y`
  have hkκ : ∀ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i), CoxeterSystem.geometricRepresentation cs k x = κ x := by
    intro x hx
    have hx' : CoxeterSystem.geometricRepresentation cs z1⁻¹ x ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
      have h := Submodule.add_mem _ (hq1i x) hx
      rw [sub_add_cancel] at h
      exact h
    have e1 := HXR5.rep_rep_inv cs z1 x
    have e2 : CoxeterSystem.geometricRepresentation cs w0 (CoxeterSystem.geometricRepresentation cs z1⁻¹ x) = x := by
      rw [(hf1 _ hx').2, ← hf1' _, e1]
    have e3 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g)
        (CoxeterSystem.geometricRepresentation cs z1⁻¹ x) = -(κ x) := by
      rw [hug _ (by convert hYZ _ hx'), e2]
    have e4 : CoxeterSystem.geometricRepresentation cs z0 (CoxeterSystem.geometricRepresentation cs z1⁻¹ x) = -(κ x) := by
      rw [hf0, ← hg₀act _ (hΓY _ hx'), e3]
    have hκx : -(κ x) ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
      have h := Submodule.add_mem _ (hq0 (CoxeterSystem.geometricRepresentation cs z1⁻¹ x)) hx'
      rw [sub_add_cancel, e4] at h
      exact h
    rw [hkdef, HXR5.rep_mul, HXR5.rep_mul, e4, hfn, hneg _ hκx, neg_neg]
  -- `k` keeps the positive roots of `Φ_q`
  have hκpos : ∀ δ ∈ Yf, 0 < E1.formP M (κ δ) ρ := by
    intro δ hδ
    have h1 := hκ δ (by convert ((hmemY δ).mp hδ).1)
    have h2 : κ δ = starF cs wq δ := by rw [h1]; rfl
    rw [h2]
    exact (hΔP _ (hstarΔ δ (hYfΔ δ hδ))).2
  have hpos : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      0 < E1.formP M (CoxeterSystem.geometricRepresentation cs k γ) ρ := by
    intro γ hγQ hγpos
    obtain ⟨c, hc0, hcγ⟩ := hgen γ hγQ hγpos
    have hkγQ : CoxeterSystem.geometricRepresentation cs k γ ∈ R0.PhiQ cs q := by
      refine ⟨F26.Glue.geometricRepresentation_mem_roots cs k hγQ.1, ?_⟩
      have h := F26.Glue.geometricForm_geometricRepresentation cs k γ q
      rw [hkq] at h
      have h2 := hγQ.2
      show E1.formP M (CoxeterSystem.geometricRepresentation cs k γ) q = 0
      rw [HXD11T.fP_def] at h2 ⊢
      rw [h]
      exact h2
    by_cases hA : ∃ δ ∈ Δ, δ ∉ Yf ∧ 0 < c δ
    · obtain ⟨δ, hδΔ, hδY, hcδ⟩ := hA
      rcases (hreg _ hkγQ).lt_or_gt with hneg' | hpos'
      · exfalso
        have hmQ : -(CoxeterSystem.geometricRepresentation cs k γ) ∈ R0.PhiQ cs q := by
          have h := HXD3Lib.refl_mem_PhiQ q hkγQ hkγQ
          rw [HXD3Lib.refl_self hkγQ.1] at h
          exact h
        have hmpos : 0 < E1.formP M (-(CoxeterSystem.geometricRepresentation cs k γ)) ρ := by
          rw [HXR2Aux.formP_neg_left]
          linarith
        obtain ⟨c', hc'0, hc'⟩ := hgen _ hmQ hmpos
        have hc'δ := hcoefG _ c' hc' δ hδΔ
        have hcδ' := hcoefG _ c hcγ δ hδΔ
        have hdiff : E1.formP M (CoxeterSystem.geometricRepresentation cs k γ - γ) (ev δ) = 0 := by
          apply fP_span_zero _ (hkQ γ)
          intro l hl
          have hlY : l ∈ Yf := (hmemY l).mpr ⟨cz_mem hl, hl⟩
          have h1 := hdual l (hYfΔ l hlY) δ hδΔ
          have hne : l ≠ δ := fun h => hδY (h ▸ hlY)
          rw [if_neg hne, HXD11T.fP_def] at h1
          linarith
        have e5 := fP_sub_smul (M := M) (CoxeterSystem.geometricRepresentation cs k γ) γ (ev δ) 1
        rw [one_smul, one_mul] at e5
        rw [HXR2Aux.formP_neg_left] at hc'δ
        have := hc'0 δ hδΔ
        linarith
      · exact hpos'
    · push_neg at hA
      have hcz : ∀ δ ∈ Δ, δ ∉ Yf → c δ = 0 := fun δ h1 h2 => le_antisymm (hA δ h1 h2) (hc0 δ h1)
      have hγY : γ = ∑ δ ∈ Yf, c δ • δ := by
        rw [hcγ]
        symm
        apply Finset.sum_subset (fun δ hδ => hYfΔ δ hδ)
        intro δ hδΔ hδY
        rw [hcz δ hδΔ hδY, zero_smul]
      have hγs : γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := by
        rw [hγY]
        exact Submodule.sum_mem _ (fun δ hδ => Submodule.smul_mem _ _ (Submodule.subset_span ((hmemY δ).mp hδ).2))
      have hex : ∃ δ ∈ Yf, 0 < c δ := by
        by_contra hno
        push_neg at hno
        have h0 : γ = 0 := by
          rw [hγY]
          apply Finset.sum_eq_zero
          intro δ hδ
          rw [le_antisymm (hno δ hδ) (hc0 δ (hYfΔ δ hδ)), zero_smul]
        rw [h0, HXD11T.fP_def, map_zero, LinearMap.zero_apply, mul_zero] at hγpos
        exact lt_irrefl _ hγpos
      rw [hkκ γ hγs, hγY, map_sum]
      simp only [map_smul]
      rw [fP_sum2]
      apply Finset.sum_pos' (fun δ hδ => mul_nonneg (hc0 δ (hYfΔ δ hδ)) (hκpos δ hδ).le)
      obtain ⟨δ, hδ, hcδ⟩ := hex
      exact ⟨δ, hδ, mul_pos hcδ (hκpos δ hδ)⟩
  have hk1 : k = 1 := HXD3Lib.eq_one_of_maps_pos q ρ hreg k hkq hpos
  have h1 := hkκ l0 (Submodule.subset_span hl0)
  rw [hk1, HXD3Lib.rep_one' (cs := cs)] at h1
  have h2 := hκ l0 (by convert cz_mem hl0)
  unfold starF
  rw [← h2]
  exact h1.symm

end D12S

namespace D12S

open F26

/-- An injective linear isometry `T` carries the root graph of `S` onto that of `T '' S`. -/
noncomputable def isoLin {B : Type} [Fintype B] {M : CoxeterMatrix B} (T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hT : Function.Injective T) (hiso : ∀ x y, E1.formP M (T x) (T y) = E1.formP M x y) (S : Set (B →₀ ℝ)) :
    D2.rootGraph M S ≃g D2.rootGraph M (⇑T '' S) where
  toEquiv := Equiv.Set.image (⇑T) S hT
  map_rel_iff' := by
    intro a b
    have key : ∀ x y : S, F26.CoxeterMatrix.geometricForm M
        ((Equiv.Set.image (⇑T) S hT x : B →₀ ℝ)) (Equiv.Set.image (⇑T) S hT y : B →₀ ℝ) =
        F26.CoxeterMatrix.geometricForm M x y := by
      intro x y
      have h := hiso x y
      rw [HXD11T.fP_def, HXD11T.fP_def] at h
      show F26.CoxeterMatrix.geometricForm M (T x) (T y) = _
      linarith
    unfold D2.rootGraph
    simp only [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hr⟩
      refine ⟨fun hab => hne (by rw [hab]), ?_⟩
      rcases hr with hr | hr
      · left; rw [key] at hr; exact hr
      · right; rw [key] at hr; exact hr
    · rintro ⟨hne, hr⟩
      refine ⟨fun hab => hne ((Equiv.Set.image (⇑T) S hT).injective hab), ?_⟩
      rcases hr with hr | hr
      · left; rw [key]; exact hr
      · right; rw [key]; exact hr

open Classical in
/-- `Y` is a simple system of the positive roots of `Φ_Y` at `ρ`; the simple system `Δ'` of `IsOddComp` is the
simple system of the positive roots at a functional `G` with `G = 1` on `Δ'`; -/
theorem p4bdiag_proof : P4BDiag := by
  intro B W _ M _ _ cs χ e q u C S g' D Δ ev wq g T y v hsit i hi hoddc
  have hsit' := hsit
  obtain ⟨⟨hirr, hcard, hq, hu, hC, hfree, hnew, hg', hreal, hface, hD, hCD⟩, hΔ, hev, hdual, hwq, hg, hgD, hTΔ,
    hTcone, hTstar, hy, hv⟩ := hsit'
  obtain ⟨ρ, -, hreg, hPos, -⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hpos => hΔ.2.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩)
  obtain ⟨ι, hinj, hform⟩ := transportF_proof B W M cs hirr hcard χ e q hq Δ hΔ
  have hZZK : ∀ l ∈ Δ \ T, l ∈ D2.ZK cs Set.univ (R0B.conj u g) := by
    intro l hl
    refine (zk_eq hsit l).mpr ⟨(hΔ.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hl).1)).1, ?_⟩
    have h0 : l ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) := Submodule.subset_span (Finset.mem_coe.mpr hl)
    convert h0
  have hsymm : ∀ a b : B →₀ ℝ, F26.CoxeterMatrix.geometricForm M a b = F26.CoxeterMatrix.geometricForm M b a := by
    intro a b
    have hs := HXR2Aux.formP_symm (M := M) a b
    rw [HXD11T.fP_def, HXD11T.fP_def] at hs
    linarith
  -- the nodes of `Y`
  set Yf : Finset (B →₀ ℝ) := (Δ \ T).filter (fun l => l ∈ compZ M (Δ \ T) i) with hYfdef
  have hYf : (↑Yf : Set (B →₀ ℝ)) = compZ M (Δ \ T) i := yf_coe (Δ \ T) i
  have hmemY : ∀ x, x ∈ Yf ↔ x ∈ Δ \ T ∧ x ∈ compZ M (Δ \ T) i := fun x => Finset.mem_filter
  have hYfΔ : ∀ x ∈ Yf, x ∈ Δ := fun x hx => (Finset.mem_sdiff.mp ((hmemY x).mp hx).1).1
  have hconn : (D2.rootGraph M (↑Yf : Set (B →₀ ℝ))).Connected := yf_conn (Δ \ T) hi
  have hinjY : Set.InjOn ι (↑Yf : Set (B →₀ ℝ)) := fun a ha b hb h => hinj (hYfΔ a ha) (hYfΔ b hb) h
  have hformY : ∀ a ∈ Yf, ∀ b ∈ Yf, E1.formP M a b = E1.formP M (simpleRoot (ι a)) (simpleRoot (ι b)) :=
    fun a ha b hb => hform a (hYfΔ a ha) b (hYfΔ b hb)
  have hYPhi : ∀ l ∈ compZ M (Δ \ T) i, l ∈ PhiY cs u g (Δ \ T) i := by
    intro l hl
    unfold PhiY
    exact ⟨hZZK l (cz_mem hl), Submodule.subset_span hl⟩
  have hPhiY : ∀ γ ∈ PhiY cs u g (Δ \ T) i, γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i) := fun γ hγ => hγ.2
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).mp (hΔ.1 hδ)
  have hwqn : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      E1.formP M (CoxeterSystem.geometricRepresentation cs wq γ) ρ < 0 := by
    intro γ hγ hpos
    have h := ((hPos _).mp (hwq.2 γ ((hPos γ).mpr ⟨hγ, hpos⟩))).2
    rw [HXR2Aux.formP_neg_left] at h
    linarith
  have hstarΔ : ∀ i ∈ Δ, starF cs wq i ∈ Δ := HXD3Lib.star_mem q ρ hreg Δ hΔP hΔ.2.1 hgen wq hwq.1 hwqn
  have hcoefG : ∀ (x : B →₀ ℝ) (c : (B →₀ ℝ) → ℝ), x = ∑ δ ∈ Δ, c δ • δ → ∀ δ ∈ Δ, c δ = E1.formP M x (ev δ) := by
    intro x c hcx δ hδΔ
    have h := fP_sum (M := M) Δ c (ev δ)
    rw [← hcx] at h
    rw [h, Finset.sum_eq_single δ (fun b hb hne => by rw [hdual b hb δ hδΔ, if_neg hne, mul_zero])
      (fun h' => absurd hδΔ h'), hdual δ hδΔ δ hδΔ, if_pos rfl, mul_one]
  have hYsub : ∀ γ ∈ PhiY cs u g (Δ \ T) i, γ ∈ R0.PhiQ cs q := fun γ hγ => ((zk_eq hsit γ).mp hγ.1).1
  obtain ⟨-, ⟨Δ', hΔ'S, hΔ'odd⟩, -, -⟩ := hoddc
  have hmemΨ : ∀ γ, γ ∈ R0.PhiQ cs q → γ ∈ Submodule.span ℝ (compZ M (Δ \ T) i) → γ ∈ (PhiY cs u g (Δ \ T) i) := by
    intro γ hγQ hγs
    refine ⟨(zk_eq hsit γ).mpr ⟨hγQ, ?_⟩, hγs⟩
    have h0 : γ ∈ Submodule.span ℝ (↑(Δ \ T) : Set (B →₀ ℝ)) :=
      Submodule.span_mono (fun l hl => Finset.mem_coe.mpr (cz_mem hl)) hγs
    convert h0
  have hPsi : HXD7C1.PsiOK cs (PhiY cs u g (Δ \ T) i) := by
    refine ⟨fun γ hγ => (hYsub γ hγ).1, fun γ hγ => ?_, fun a ha γ hγ => ?_⟩
    · apply hmemΨ
      · have h := HXD3Lib.refl_mem_PhiQ q (hYsub γ hγ) (hYsub γ hγ)
        rw [HXD3Lib.refl_self (hYsub γ hγ).1] at h
        exact h
      · exact Submodule.neg_mem _ (hPhiY γ hγ)
    · apply hmemΨ _ (HXD3Lib.refl_mem_PhiQ q (hYsub a ha) (hYsub γ hγ))
      rw [HXD3Lib.refl_apply_root (hYsub a ha).1]
      exact Submodule.sub_mem _ (hPhiY γ hγ) (Submodule.smul_mem _ _ (hPhiY a ha))
  -- the functional of `Y`
  set g0 : (B →₀ ℝ) →ₗ[ℝ] ℝ := (2 : ℝ) • (F26.CoxeterMatrix.geometricForm M).flip ρ with hg0def
  have hg0 : ∀ x, g0 x = E1.formP M x ρ := fun x => by
    rw [hg0def, LinearMap.smul_apply, HXD11T.fP_def, smul_eq_mul]
    rfl
  have hg0ne : ∀ γ ∈ (PhiY cs u g (Δ \ T) i), g0 γ ≠ 0 := fun γ hγ => by rw [hg0]; exact hreg γ (hYsub γ hγ)
  have hCS0 : HXD11T.CS (HXD7C1.Pg (PhiY cs u g (Δ \ T) i) g0) Yf := by
    refine ⟨fun δ hδ => ⟨hYPhi δ ((hmemY δ).mp hδ).2, by rw [hg0]; exact (hΔP δ (hYfΔ δ hδ)).2⟩, ?_, ?_⟩
    · exact hΔ.2.1.comp (fun x : Yf => (⟨x.1, hYfΔ x.1 x.2⟩ : Δ))
        (fun a b h => Subtype.ext (congrArg Subtype.val h :))
    · rintro γ ⟨hγΨ, hγpos⟩
      rw [hg0] at hγpos
      obtain ⟨c, hc0, hcγ⟩ := hgen γ (hYsub γ hγΨ) hγpos
      refine ⟨c, fun δ hδ => hc0 δ (hYfΔ δ hδ), ?_⟩
      have hcz : ∀ δ ∈ Δ, δ ∉ Yf → c δ = 0 := by
        intro δ hδΔ hδY
        rw [hcoefG γ c hcγ δ hδΔ]
        apply fP_span_zero _ (hPhiY γ hγΨ)
        intro l hl
        have hlY : l ∈ Yf := (hmemY l).mpr ⟨cz_mem hl, hl⟩
        have h1 := hdual l (hYfΔ l hlY) δ hδΔ
        have hne : l ≠ δ := fun h => hδY (h ▸ hlY)
        rw [if_neg hne, HXD11T.fP_def] at h1
        linarith
      rw [hcγ]
      symm
      apply Finset.sum_subset (fun δ hδ => hYfΔ δ hδ)
      intro δ hδΔ hδY
      rw [hcz δ hδΔ hδY, zero_smul]
  -- the functional of `Δ'`
  have hli' := hΔ'S.2.1
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (Module.Basis.span hli').sumCoords
  have hG1 : ∀ δ ∈ Δ', G δ = 1 := by
    intro δ hδ
    have h1 := LinearMap.congr_fun hG (Module.Basis.span hli' ⟨δ, hδ⟩)
    rw [Module.Basis.sumCoords_self_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at h1
    exact h1
  have hGsum : ∀ c : (B →₀ ℝ) → ℝ, G (∑ δ ∈ Δ', c δ • δ) = ∑ δ ∈ Δ', c δ := by
    intro c
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro δ hδ
    rw [map_smul, hG1 δ hδ, smul_eq_mul, mul_one]
  have hnz : ∀ γ ∈ (PhiY cs u g (Δ \ T) i), ∀ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ', 0 ≤ c δ) →
      (γ = ∑ δ ∈ Δ', c δ • δ ∨ γ = -∑ δ ∈ Δ', c δ • δ) → 0 < ∑ δ ∈ Δ', c δ := by
    intro γ hγ c hc0 hcγ
    rcases (Finset.sum_nonneg hc0).lt_or_eq with h | h
    · exact h
    · exfalso
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hc0).mp h.symm
      have hs : ∑ δ ∈ Δ', c δ • δ = 0 := Finset.sum_eq_zero (fun δ hδ => by rw [hall δ hδ, zero_smul])
      have hγ0 : γ = 0 := by rcases hcγ with h' | h' <;> rw [h', hs] <;> simp
      have h2 := HXD3Lib.formP_root_two (cs := cs) (hYsub γ hγ).1
      rw [hγ0] at h2
      simp [HXD11T.fP_def] at h2
  have hGne : ∀ γ ∈ (PhiY cs u g (Δ \ T) i), G γ ≠ 0 := by
    intro γ hγ
    obtain ⟨c, hc0, hcγ⟩ := hΔ'S.2.2 γ hγ
    have hp := hnz γ hγ c hc0 hcγ
    rcases hcγ with h | h
    · rw [h, hGsum]; exact hp.ne'
    · rw [h, map_neg, hGsum]; exact (neg_neg_of_pos hp).ne
  have hCS' : HXD11T.CS (HXD7C1.Pg (PhiY cs u g (Δ \ T) i) G) Δ' := by
    refine ⟨fun δ hδ => ⟨hΔ'S.1 hδ, by rw [hG1 δ hδ]; exact one_pos⟩, hli', ?_⟩
    rintro γ ⟨hγΨ, hγpos⟩
    obtain ⟨c, hc0, hcγ⟩ := hΔ'S.2.2 γ hγΨ
    refine ⟨c, hc0, ?_⟩
    have hp := hnz γ hγΨ c hc0 hcγ
    rcases hcγ with h | h
    · exact h
    · exfalso
      rw [h, map_neg, hGsum] at hγpos
      linarith
  -- conjugacy of the two positive systems and uniqueness of simple systems
  obtain ⟨Tm, hTinj, hTiso, hTimg⟩ := HXD11T.conj_pos hPsi G hGne _ g0 Yf hg0ne hCS0 rfl
  have hCSm := HXD11T.CS_map hCS0 Tm hTinj
  rw [hTimg] at hCSm
  have hnorm : ∀ γ ∈ HXD7C1.Pg (PhiY cs u g (Δ \ T) i) G, E1.formP M γ γ = 2 :=
    fun γ hγ => HXD3Lib.formP_root_two (cs := cs) (hYsub γ hγ.1).1
  have heq := HXD11T.CS_unique hnorm hCSm hCS'
  have hset : (↑Δ' : Set (B →₀ ℝ)) = ⇑Tm '' (↑Yf : Set (B →₀ ℝ)) := by
    rw [← heq, Finset.coe_image]
  rw [hset] at hΔ'odd
  have hfin := P2B.hasOddBranch_iso (isoLin Tm hTinj hTiso (↑Yf : Set (B →₀ ℝ))).symm hΔ'odd
  rw [hYf] at hfin
  exact hfin

end D12S

theorem D12.unitProof_D12 : D12.UNIT_D12 := by
  exact D12S.unit_of_bwd D12S.p4bdiag_proof D12S.p4bstar_proof

theorem D12S.D0_bridge : @D12S.D0 = @D11S.D0 := rfl
theorem D12S.starF_bridge : @D12S.starF = @D11S.starF := rfl
