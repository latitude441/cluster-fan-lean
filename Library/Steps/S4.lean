/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Steps.R0
public import Library.Steps.R7
public import Library.Steps.H4
public import Library.Steps.S3
public import Library.Steps.R4
public import Library.Steps.H3
public import Library.Steps.G4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace S4

open F26

/-- `Δ` is the set of simple roots `δ_i` of `D_q`: `Δ ⊆ Φ_q ∩ xx_m Φ⁺`, `Δ` is linearly
independent, and every root of `Φ_q ∩ xx_m Φ⁺` is a combination of `Δ` with all coefficients `≥ 0`. -/
def IsSimpleOfDq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Δ : Finset (B →₀ ℝ)) : Prop :=
  (↑Δ : Set (B →₀ ℝ)) ⊆ R2.PosSys χ e q ∧ LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ)) ∧
    ∀ γ ∈ R2.PosSys χ e q, ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ

/-- let `C` (the paper's `B`) be a
chart cone, `g ∈ G` with `g⁻¹ C = Ĉ` (that is, `g⁻¹ C ⊆ D_q`), `Δ` the simple roots `δ_i` of `D_q`, `e_i = ev δ_i`
vectors of `V_q` dual to them (`(δ_i, e_l) = 1` for `i = l`, `0` otherwise), and `T ⊆ Δ` with `Ĉ` the cone on the `e_i`,
`i ∈ T`; `t_i = (δ_i, ·)`.  Let `X` be the connected component of `{v ∈ Ĉ : and for every `Z ⊆ T` such that `X` meets the wall `t_i = 0` for each
`i ∈ Z`, some point of `X` has `t_i = 0` for all `i ∈ Z`. -/
def UNIT_S4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C →
    ∀ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C ⊆ R2.Dq χ e q →
    ∀ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (T : Finset (B →₀ ℝ)),
    IsSimpleOfDq χ e q Δ → (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) →
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) →
    T ⊆ Δ → (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C =
      {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} →
    ∀ v₀ ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C),
    let X : Set (B →₀ ℝ) := {v | v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (v₀ : B → ℝ)}
    (∃ v ∈ X, ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ R0B.IsRealised χ e u g S) →
    (∃! Y : Set (B →₀ ℝ), C2.IsPiece χ e (R0.NQ cs q) Y ∧
      X = Y ∩ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
    ∀ Z ⊆ T, (∀ i ∈ Z, ∃ x ∈ X, E1.formP M i x = 0) →
      ∃ x ∈ X, ∀ i ∈ Z, E1.formP M i x = 0

end S4

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace S4PAux

open F26

section Form

variable {B : Type} {M : CoxeterMatrix B}

theorem fadd (x u v : B →₀ ℝ) : E1.formP M x (u + v) = E1.formP M x u + E1.formP M x v := by
  unfold E1.formP
  rw [map_add]
  ring

theorem fsub (x u v : B →₀ ℝ) : E1.formP M x (u - v) = E1.formP M x u - E1.formP M x v := by
  unfold E1.formP
  rw [map_sub]
  ring

theorem fsmul (x : B →₀ ℝ) (r : ℝ) (u : B →₀ ℝ) : E1.formP M x (r • u) = r * E1.formP M x u := by
  unfold E1.formP
  rw [map_smul, smul_eq_mul]
  ring

theorem fneg (x u : B →₀ ℝ) : E1.formP M x (-u) = -E1.formP M x u := by
  unfold E1.formP
  rw [map_neg]
  ring

theorem fcomm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x :=
  congrArg (fun r : ℝ => 2 * r) (F26.Glue.geometricForm_comm (M := M) x y)

theorem fsum {ι : Type} (s : Finset ι) (x : B →₀ ℝ) (f : ι → B →₀ ℝ) :
    E1.formP M x (∑ i ∈ s, f i) = ∑ i ∈ s, E1.formP M x (f i) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]

theorem fnegl (x u : B →₀ ℝ) : E1.formP M (-x) u = -E1.formP M x u := by
  rw [fcomm, fneg, fcomm]

theorem fzero (x : B →₀ ℝ) : E1.formP M x 0 = 0 := by
  unfold E1.formP
  rw [map_zero]
  ring

theorem fcomb (x a b : B →₀ ℝ) (s : ℝ) :
    E1.formP M x ((1 - s) • a + s • b) = (1 - s) * E1.formP M x a + s * E1.formP M x b := by
  rw [fadd, fsmul, fsmul]

end Form

section Cone

variable {B : Type}

theorem cone_convex (T : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) :
    Convex ℝ {y : B →₀ ℝ | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', rfl⟩ := hy
  refine ⟨fun i => a * t i + b * t' i, fun i hi => add_nonneg (mul_nonneg ha (ht i hi)) (mul_nonneg hb (ht' i hi)), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, smul_smul, add_smul]

end Cone

end S4PAux

namespace S4P

open F26

/-- Piece PA (paper proof, step 1): `{v ∈ H : S(v) is new} = H ∖ O(N(q))`. -/
def PA : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (H : Set (B →₀ ℝ)) (v : B →₀ ℝ),
    v ∈ R7.NewSet χ e q H ↔ v ∈ H ∧ v ∉ C1.ON χ e (R0.NQ cs q)

/-- Piece PB: `N(q)` is co-closed in planes when `(α_j, q) = 0` for `j ∈ J`. -/
def PB : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q → C1.IsCoClosed cs (R0.NQ cs q)

/-- Piece PC (paper proof, step 1, and the first sentence): `Y₀` (the component of `v₀` in `V ∖ O(N)`) is a piece, it is
convex, `X = Y₀ ∩ H`, and every piece `Y` with `X = Y ∩ H` is `Y₀`. -/
def PC : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N H NS : Set (B →₀ ℝ)) (v₀ : B →₀ ℝ),
    C1.IsCoClosed cs N → Convex ℝ H → (∀ v, v ∈ NS ↔ v ∈ H ∧ v ∉ C1.ON χ e N) → v₀ ∈ NS →
    C2.IsPiece χ e N {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ)} ∧
    (∀ a ∈ {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ)},
      ∀ b ∈ {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ)},
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • a + s • b ∈ {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ)}) ∧
    {v | v ∈ NS ∧ (v : B → ℝ) ∈ connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) '' NS) (v₀ : B → ℝ)} =
      {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ)} ∩ H ∧
    ∀ Y : Set (B →₀ ℝ), C2.IsPiece χ e N Y →
      {v | v ∈ NS ∧ (v : B → ℝ) ∈ connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) '' NS) (v₀ : B → ℝ)} =
        Y ∩ H →
      Y = {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ)}

/-- Piece PD (paper proof, steps 2 to 4): in the setting of Theorem 10.4, with `X ⊆ Y₀ ∩ Ĉ` and `N(q)` co-closed, there is a
point `k ∈ Y₀ ∩ V_q` with `(γ, k) = 0` for every `γ ∈ Φ_q` orthogonal to a point of `X`. -/
def PD : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C →
    ∀ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C ⊆ R2.Dq χ e q →
    ∀ v₀ ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C),
    C1.IsCoClosed cs (R0.NQ cs q) →
    (∀ v ∈ {v | v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (v₀ : B → ℝ)},
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)) →
    (∀ a ∈ {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)},
      ∀ b ∈ {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)},
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • a + s • b ∈ {y : B →₀ ℝ | (y : B → ℝ) ∈
        connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)}) →
    (∃ v ∈ {v | v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (v₀ : B → ℝ)}, ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ R0B.IsRealised χ e u g S) →
    ∃ k : B →₀ ℝ, (k : B → ℝ) ∈ connectedComponentIn
        ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ) ∧
      k ∈ R0.VQ cs q ∧
      ∀ γ ∈ R0.PhiQ cs q, (∃ v ∈ {v | v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
        (v : B → ℝ) ∈ connectedComponentIn
          ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
          (v₀ : B → ℝ)}, E1.formP M γ v = 0) → E1.formP M γ k = 0

/-- every `y ∈ V_q` is `Σ_{l ∈ Δ} (δ_l, y) e_l`. -/
def PE1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)),
    S4.IsSimpleOfDq χ e q Δ → (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) →
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) →
    ∀ y ∈ R0.VQ cs q, y = ∑ l ∈ Δ, E1.formP M l y • ev l

/-- the segment argument. -/
def PE2 : Prop :=
  ∀ (B : Type) [Fintype B] (M : CoxeterMatrix B) (Y H X : Set (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ))
    (Δ T : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (k v₀ : B →₀ ℝ),
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) → T ⊆ Δ →
    H = {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} →
    X = Y ∩ H → (∀ a ∈ Y, ∀ b ∈ Y, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • a + s • b ∈ Y) →
    (∀ y ∈ U, y = ∑ l ∈ Δ, E1.formP M l y • ev l) → (∀ i ∈ Δ, ev i ∈ U) →
    k ∈ Y → k ∈ U → v₀ ∈ X →
    (∀ i ∈ Δ, (∃ v ∈ X, E1.formP M i v = 0) → E1.formP M i k = 0) →
    ∀ Z ⊆ T, (∀ i ∈ Z, ∃ x ∈ X, E1.formP M i x = 0) → ∃ x ∈ X, ∀ i ∈ Z, E1.formP M i x = 0

/-- The assembly: the six pieces imply Theorem 10.4. -/
theorem unit_of_pieces (hA : PA) (hB : PB) (hC : PC) (hD : PD) (hE1 : PE1) (hE2 : PE2) : S4.UNIT_S4 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu C hC' g hg hgD Δ ev T hΔ hev hdual hT hHeq v₀ hv₀ X hreal
  have hN := hB B W M cs χ e q hq
  have hNS : ∀ v, v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ↔
      v ∈ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C ∧ v ∉ C1.ON χ e (R0.NQ cs q) :=
    fun v => hA B W M cs χ e q _ v
  have hHconv : Convex ℝ ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) := by
    rw [hHeq]; exact S4PAux.cone_convex T ev
  obtain ⟨hpiece, hconv, hXeq, huniq⟩ :=
    hC B W M cs χ e (R0.NQ cs q) _ (R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C)) v₀
      hN hHconv hNS hv₀
  have hv0X : v₀ ∈ X := ⟨hv₀, mem_connectedComponentIn ⟨v₀, hv₀, rfl⟩⟩
  have hXY : ∀ v ∈ X, (v : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ) := by
    intro v hv
    exact ((Set.ext_iff.mp hXeq v).mp hv).1
  refine ⟨⟨_, ⟨hpiece, hXeq⟩, fun Y hY => huniq Y hY.1 hY.2⟩, ?_⟩
  intro Z hZ hZw
  obtain ⟨k, hkY, hkV, hk⟩ := hD B W M cs hirr hcard χ e q hq u hu C hC' g hg hgD v₀ hv₀ hN hXY hconv hreal
  exact hE2 B M _ _ X (R0.VQ cs q) Δ T ev k v₀ hdual hT hHeq hXeq hconv
    (hE1 B W M cs χ e q Δ ev hΔ hev hdual) hev hkY hkV hv0X
    (fun i hi hiX => hk i (hΔ.1 hi).1 hiX) Z hZ hZw

end S4P

namespace S4P

open F26

/-- Piece PA proved: -/
theorem pA : PA := by
  intro B W _ M _ _ cs χ e q H v
  constructor
  · rintro ⟨hvH, S, hS, hnew⟩
    refine ⟨hvH, fun hon => ?_⟩
    simp only [C1.ON, Set.mem_iUnion] at hon
    obtain ⟨γ, hγN, hγw⟩ := hon
    exact hnew γ hγN (((G4.unitProof_G4 B W M cs χ e γ hγN.1).1 v S hS).2 hγw)
  · rintro ⟨hvH, hvon⟩
    obtain ⟨S, hS⟩ := HXH4Aux.carrier_exists χ e v
    refine ⟨hvH, S, hS, fun γ hγN hγS => hvon ?_⟩
    simp only [C1.ON, Set.mem_iUnion]
    exact ⟨γ, hγN, ((G4.unitProof_G4 B W M cs χ e γ hγN.1).1 v S hS).1 hγS⟩

end S4P

namespace S4P

open F26

/-- Piece PB proved: -/
theorem pB : PB := by
  intro B W _ M _ _ cs χ e q hq
  have hc := ((H4.unitProof_H4 B W M cs χ e e 1 (Or.inl ⟨rfl, rfl⟩)).2.2.2.2.2.2 q).1
  have hcq : H4.c χ e q = q := HXR4Aux.cJ_stab χ e hq
  rw [hcq] at hc
  exact hc

end S4P

namespace S4P

open F26

/-- Piece PC proved: the piece is open and convex, components in `B → ℝ`. -/
theorem pC : PC := by
  intro B W _ M _ _ cs χ e N H NS v₀ hN hH hNS hv₀
  have hv₀' := (hNS v₀).1 hv₀
  have hC1 := C1.unitProof_C1 B W M cs χ e N hN v₀ hv₀'.2
  have hnotON : ∀ x : B →₀ ℝ, (x : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ) → x ∉ C1.ON χ e N := by
    intro x hx
    obtain ⟨x', hx', hxx'⟩ := connectedComponentIn_subset _ _ hx
    have h : x' = x := DFunLike.coe_injective hxx'
    rw [← h]
    exact hx'
  refine ⟨⟨v₀, hv₀'.2, rfl⟩, ?_, ?_, ?_⟩
  · intro a ha b hb s hs0 hs1
    show (((1 - s) • a + s • b : B →₀ ℝ) : B → ℝ) ∈ connectedComponentIn _ _
    rw [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul]
    exact hC1.2 ha hb (by linarith) hs0 (by ring)
  · ext v
    constructor
    · rintro ⟨hvNS, hvcc⟩
      refine ⟨?_, ((hNS v).1 hvNS).1⟩
      have hsub : (fun x : B →₀ ℝ => (x : B → ℝ)) '' NS ⊆ (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ :=
        Set.image_mono (fun x hx => ((hNS x).1 hx).2)
      exact connectedComponentIn_mono _ hsub hvcc
    · rintro ⟨hvY, hvH⟩
      have hHc : Convex ℝ ((fun z : B →₀ ℝ => (z : B → ℝ)) '' H) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
        exact ⟨a • x + b • y, hH hx hy ha hb hab, by ext i; simp⟩
      have hK := (hC1.2.inter hHc).isPreconnected
      have hsub : connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (v₀ : B → ℝ) ∩
          (fun z : B →₀ ℝ => (z : B → ℝ)) '' H ⊆ (fun x : B →₀ ℝ => (x : B → ℝ)) '' NS := by
        rintro z ⟨hz1, ⟨x, hxH, rfl⟩⟩
        exact ⟨x, (hNS x).2 ⟨hxH, hnotON x hz1⟩, rfl⟩
      have h0 : (v₀ : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ)
          (v₀ : B → ℝ) ∩ (fun z : B →₀ ℝ => (z : B → ℝ)) '' H :=
        ⟨mem_connectedComponentIn ⟨v₀, hv₀'.2, rfl⟩, ⟨v₀, hv₀'.1, rfl⟩⟩
      exact ⟨(hNS v).2 ⟨hvH, hnotON v hvY⟩, hK.subset_connectedComponentIn h0 hsub ⟨hvY, ⟨v, hvH, rfl⟩⟩⟩
  · rintro Y ⟨x, hx, rfl⟩ hXY
    have h2 := (Set.ext_iff.mp hXY v₀).mp ⟨hv₀, mem_connectedComponentIn ⟨v₀, hv₀, rfl⟩⟩
    have h1 : (v₀ : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ)
        (x : B → ℝ) := h2.1
    rw [connectedComponentIn_eq h1]

end S4P

namespace S4P

open F26

/-- Piece PD proved (paper proof, steps 2 to 4): -/
theorem pD : PD := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu C hC g hg hgD v₀ hv₀ hN hXY hconv hreal
  have hat := HXR7.hat_props hirr hcard χ e hq hC hg hgD
  -- v₀ is outside O(N)
  have hv0ON : v₀ ∉ C1.ON χ e (R0.NQ cs q) := by
    obtain ⟨-, S, hS, hnew⟩ := hv₀
    intro hon
    simp only [C1.ON, Set.mem_iUnion] at hon
    obtain ⟨γ, hγN, hγw⟩ := hon
    exact hnew γ hγN (((G4.unitProof_G4 B W M cs χ e γ hγN.1).1 v₀ S hS).2 hγw)
  have hY0piece : C2.IsPiece χ e (R0.NQ cs q) {y : B →₀ ℝ | (y : B → ℝ) ∈
      connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)} :=
    ⟨v₀, hv0ON, rfl⟩
  have hv0K : (v₀ : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ) :=
    mem_connectedComponentIn ⟨v₀, hv0ON, rfl⟩

  have hrealall : ∀ v ∈ {v | v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (v₀ : B → ℝ)}, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S → R0B.IsRealised χ e u g S := by
    obtain ⟨vr, hvr, Sr, hSr, hRr⟩ := hreal
    intro v hv S hS
    have hcc : (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (vr : B → ℝ) := by
      rw [← connectedComponentIn_eq hvr.2]
      exact hv.2
    exact R7.unitProof_R7 B W M cs hirr hcard χ e q hq u hu C hC g hg hgD vr hvr.1 v hv.1 hcc ⟨Sr, hSr, hRr⟩ S hS

  obtain ⟨p, hpY, -, hp⟩ := S3.unitProof_S3 B W M cs χ e q (R0.NQ cs q) _ rfl hY0piece
  -- step 4 for p
  have horthp : ∀ γ ∈ R0.PhiQ cs q, ∀ v ∈ {v | v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (v₀ : B → ℝ)}, E1.formP M γ v = 0 → E1.formP M γ p = 0 := by
    intro γ hγ v hv hγv
    obtain ⟨-, hvC0, hvneg⟩ := hat v hv.1.1
    obtain ⟨S, hS⟩ := HXH4Aux.carrier_exists χ e v
    have hR := hrealall v hv S hS
    have hγS : γ ∈ G3.PhiS χ e S :=
      ((R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu v hvC0 S hS g hg hvneg).2 hR).1 γ hγ hγv
    have hvY := hXY v hv
    obtain ⟨hγr, hγq⟩ := hγ
    by_cases hnn : ∀ i, 0 ≤ γ i
    · have hγpos : γ ∈ positiveRoots cs := (F26.Glue.mem_positiveRoots_iff cs γ).2 ⟨hγr, hnn⟩
      have hw : v ∈ G2.Wall χ e γ := ((G4.unitProof_G4 B W M cs χ e γ hγpos).1 v S hS).1 hγS
      exact hp γ ⟨hγpos, hγq⟩ ⟨v, hvY, hw⟩
    · push_neg at hnn
      obtain ⟨i, hi⟩ := hnn
      have hnpos : -γ ∈ positiveRoots cs := F26.Glue.neg_mem_positiveRoots_of_neg cs hγr hi
      have hnS : -γ ∈ G3.PhiS χ e S :=
        ⟨(F26.Glue.neg_mem_roots_iff cs γ).2 hγr, fun b hb => by rw [S4PAux.fnegl, hγS.2 b hb, neg_zero]⟩
      have hw : v ∈ G2.Wall χ e (-γ) := ((G4.unitProof_G4 B W M cs χ e (-γ) hnpos).1 v S hS).1 hnS
      have h := hp (-γ) ⟨hnpos, by rw [S4PAux.fnegl, hγq, neg_zero]⟩ ⟨v, hvY, hw⟩
      rw [S4PAux.fnegl] at h
      linarith
  -- step 3: (α_j, p) ≥ 0 for j ∈ J
  obtain ⟨-, hv0C0, -⟩ := hat v₀ hv₀.1
  have hpJ : ∀ j : B, χ.colour j = e → 0 ≤ E1.formP M (simpleRoot j) p := by
    intro j hj
    by_contra hneg
    push_neg at hneg
    have ha : 0 ≤ E1.formP M (simpleRoot j) v₀ := HXR4Aux.C0_form_nonneg χ e hv0C0 hj
    have hab : 0 < E1.formP M (simpleRoot j) v₀ - E1.formP M (simpleRoot j) p := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = E1.formP M (simpleRoot j) v₀ /
        (E1.formP M (simpleRoot j) v₀ - E1.formP M (simpleRoot j) p) := ⟨_, rfl⟩
    have hsab : s * (E1.formP M (simpleRoot j) v₀ - E1.formP M (simpleRoot j) p) = E1.formP M (simpleRoot j) v₀ := by
      rw [hs]; exact div_mul_cancel₀ _ (ne_of_gt hab)
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg ha hab.le
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hab]; linarith
    have hyY := hconv v₀ hv0K p hpY s hs0 hs1
    have hy0 : E1.formP M (simpleRoot j) ((1 - s) • v₀ + s • p) = 0 := by
      rw [S4PAux.fcomb]
      have h3 : (1 - s) * E1.formP M (simpleRoot j) v₀ + s * E1.formP M (simpleRoot j) p =
          E1.formP M (simpleRoot j) v₀ - s * (E1.formP M (simpleRoot j) v₀ - E1.formP M (simpleRoot j) p) := by ring
      rw [h3, hsab]
      ring
    have hyw : (1 - s) • v₀ + s • p ∈ G2.Wall χ e (simpleRoot j) :=
      ⟨hy0, fun Ψ _ hnb => absurd hnb (HXH3Aux.not_nonBasic_simple cs Ψ j)⟩
    have h := hp (simpleRoot j) ⟨F26.Glue.simpleRoot_mem_positiveRoots cs j, hq j hj⟩ ⟨_, hyY, hyw⟩
    linarith
  -- step 2: a point y₀ of Y₀ in the open half-space H_J°, fixed by -c_J
  have hopen := (C1.unitProof_C1 B W M cs χ e (R0.NQ cs q) hN v₀ hv0ON).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hv0K
  obtain ⟨w, hw⟩ : ∃ w : B →₀ ℝ, w = ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e), simpleRoot j := ⟨_, rfl⟩
  obtain ⟨nw, hnw⟩ : ∃ r : ℝ, r = ‖(w : B → ℝ)‖ := ⟨_, rfl⟩
  have hnw0 : 0 ≤ nw := by rw [hnw]; exact norm_nonneg _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (2 * (nw + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hy0K : ((v₀ + t • w : B →₀ ℝ) : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ((v₀ + t • w : B →₀ ℝ) : B → ℝ) - (v₀ : B → ℝ) = t • (w : B → ℝ) := by
      ext i; simp
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← hnw]
    have h2 : t * (2 * (nw + 1)) = ε := by rw [ht]; exact div_mul_cancel₀ ε (by positivity)
    have h3 : t * nw < t * (2 * (nw + 1)) := mul_lt_mul_of_pos_left (by linarith) ht0
    linarith
  have hy0C0 : v₀ + t • w ∈ R0.C0 χ e := by
    obtain ⟨t0, ht0', hv0eq⟩ := hv0C0
    refine ⟨fun j => t0 j + t, fun j => add_nonneg (ht0' j) ht0.le, ?_⟩
    rw [hv0eq, hw, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (add_smul _ _ _).symm)
  have hwj : ∀ j : B, χ.colour j = e → E1.formP M (simpleRoot j) w = 2 := by
    intro j hj
    rw [hw, S4PAux.fsum, Finset.sum_eq_single j]
    · have h1 : E1.formP M (simpleRoot j) (simpleRoot j) = 2 * 1 :=
        congrArg (fun r : ℝ => 2 * r) (F26.Glue.geometricForm_simpleRoot_self (M := M) j)
      linarith
    · intro l hl hlj
      have h0 : E1.formP M (simpleRoot j) (simpleRoot l) = 2 * 0 :=
        congrArg (fun r : ℝ => 2 * r) (F26.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hlj)
          (hj.trans (Finset.mem_filter.mp hl).2.symm))
      linarith
    · intro hj'
      exact (hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
  have hy0HJo : v₀ + t • w ∈ H4.HJo χ e 1 := by
    intro j hj
    rw [one_mul, S4PAux.fadd, S4PAux.fsmul, hwj j hj]
    have := HXR4Aux.C0_form_nonneg χ e hv0C0 hj
    linarith
  have hcy0 : -H4.c χ e (v₀ + t • w) = v₀ + t • w := by
    have h : H4.c χ e (v₀ + t • w) = -(v₀ + t • w) := HXR4Aux.cJ_neg χ e hy0C0
    rw [h, neg_neg]

  have hH4 := H4.unitProof_H4 B W M cs χ e e 1 (Or.inl ⟨rfl, rfl⟩)
  have hc2 := (hH4.2.2.2.2.2.2 q).2.1
  have hcq : H4.c χ e q = q := HXR4Aux.cJ_stab χ e hq
  rw [hcq] at hc2
  obtain ⟨Y₁, hY₁piece, hY₁a, hY₁b, -⟩ := hH4.2.2.2.2.1 (R0.NQ cs q) _ (R0.NQ cs q) hN hY0piece hN hc2
    ⟨v₀ + t • w, hy0K, hy0HJo⟩
  have hy0Y1 : v₀ + t • w ∈ Y₁ := by
    have h := hY₁a (v₀ + t • w) ⟨hy0K, hy0HJo⟩
    rw [hcy0] at h
    exact h
  have hY1 : Y₁ = {y : B →₀ ℝ | (y : B → ℝ) ∈
      connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)} := by
    obtain ⟨x1, -, hY1eq⟩ := hY₁piece
    rw [hY1eq] at hy0Y1 ⊢
    ext y
    simp only [Set.mem_setOf_eq]
    rw [connectedComponentIn_eq hy0Y1, connectedComponentIn_eq hy0K]

  obtain ⟨-, -, hscale, -, -, hsum, -⟩ := C2.unitProof_C2 B W M cs χ e (R0.NQ cs q) _ hN hY0piece
  have hpCl : p ∈ C2.Cl {y : B →₀ ℝ | (y : B → ℝ) ∈
      connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)} :=
    fun ε' hε' => ⟨p, hpY, fun i => by rw [sub_self, abs_zero]; exact hε'⟩
  have hpHJ : p ∈ H4.HJ χ e 1 := fun j hj => by rw [one_mul]; exact hpJ j hj
  have hpClo : p ∈ C2.Cl ({y : B →₀ ℝ | (y : B → ℝ) ∈
      connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)} ∩
      H4.HJo χ e 1) := by
    intro ε' hε'
    obtain ⟨S0, hS0⟩ : ∃ r : ℝ, r = ∑ i : B, |(v₀ + t • w) i| := ⟨_, rfl⟩
    have hS00 : 0 ≤ S0 := by rw [hS0]; exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ε' / (2 * (S0 + 1)) := ⟨_, rfl⟩
    have hτ0 : 0 < τ := by rw [hτ]; positivity
    refine ⟨τ • (v₀ + t • w) + p, ⟨hsum _ (hscale _ hy0K τ hτ0) p hpCl, ?_⟩, fun i => ?_⟩
    · intro j hj
      rw [one_mul, S4PAux.fadd, S4PAux.fsmul]
      have h1 := hy0HJo j hj
      rw [one_mul] at h1
      have h2 := hpJ j hj
      have h3 := mul_pos hτ0 h1
      linarith
    · have h1 : (τ • (v₀ + t • w) + p) i - p i = τ * (v₀ + t • w) i := by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        ring
      rw [h1, abs_mul, abs_of_pos hτ0]
      have h2 : |(v₀ + t • w) i| ≤ S0 := by
        rw [hS0]
        exact Finset.single_le_sum (f := fun i => |(v₀ + t • w) i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 : τ * (2 * (S0 + 1)) = ε' := by rw [hτ]; exact div_mul_cancel₀ ε' (by positivity)
      have h4 : τ * |(v₀ + t • w) i| ≤ τ * S0 := mul_le_mul_of_nonneg_left h2 hτ0.le
      have h5 : τ * S0 < τ * (2 * (S0 + 1)) := mul_lt_mul_of_pos_left (by linarith) hτ0
      linarith
  have hmcp1 := hY₁b p ⟨hpCl, hpHJ⟩ hpClo
  rw [hY1] at hmcp1
  have hmcp : -(CoxeterSystem.geometricRepresentation cs (χ.prod e) p) ∈ C2.Cl {y : B →₀ ℝ | (y : B → ℝ) ∈
      connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (v₀ : B → ℝ)} := hmcp1
  -- the point k
  refine ⟨(1 / 2 : ℝ) • (p + -(CoxeterSystem.geometricRepresentation cs (χ.prod e) p)),
    hscale _ (hsum p hpY _ hmcp) (1 / 2) (by norm_num), ?_, ?_⟩
  · have hcp : CoxeterSystem.geometricRepresentation cs (χ.prod e) p =
        p - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e), E1.formP M (simpleRoot i) p • simpleRoot i :=
      F26.Glue.prod_apply cs χ e p
    rw [hcp]
    have h1 : p + -(p - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e), E1.formP M (simpleRoot i) p • simpleRoot i) =
        ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e), E1.formP M (simpleRoot i) p • simpleRoot i := by abel
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ ?_))
    exact Submodule.subset_span ⟨F26.Glue.simpleRoot_mem_roots cs i, hq i (Finset.mem_filter.mp hi).2⟩
  · rintro γ hγ ⟨v, hv, hγv⟩
    have h1 := horthp γ hγ v hv hγv
    obtain ⟨-, hvC0, -⟩ := hat v hv.1.1
    have hcγ : CoxeterSystem.geometricRepresentation cs (χ.prod e) γ ∈ R0.PhiQ cs q :=
      HXR4Aux.phiq_perm (HXR4Aux.cJ_stab χ e hq) hγ
    have hcv : CoxeterSystem.geometricRepresentation cs (χ.prod e) v = -v := HXR4Aux.cJ_neg χ e hvC0
    have hinv := HXR4Aux.formP_inv (cs := cs) (χ.prod e) γ v
    rw [hcv, S4PAux.fneg] at hinv
    have hcγv : E1.formP M (CoxeterSystem.geometricRepresentation cs (χ.prod e) γ) v = 0 := by linarith
    have h2 := horthp _ hcγ v hv hcγv
    have hccp : CoxeterSystem.geometricRepresentation cs (χ.prod e)
        (CoxeterSystem.geometricRepresentation cs (χ.prod e) p) = p := by
      rw [← F26.Glue.geometricRepresentation_mul_apply, F26.Glue.prod_mul_self,
        F26.Glue.geometricRepresentation_one_apply]
    have h3 := HXR4Aux.formP_inv (cs := cs) (χ.prod e) γ (CoxeterSystem.geometricRepresentation cs (χ.prod e) p)
    rw [hccp] at h3
    rw [S4PAux.fsmul, S4PAux.fadd, S4PAux.fneg, ← h3, h1, h2]
    ring

end S4P

namespace S4P

open F26

/-- the expansion of a vector of `V_q` in the dual vectors `e_l` of the simple roots `δ_l` of `D_q`. -/
theorem pE1 : PE1 := by
  intro B W _ M _ _ cs χ e q Δ ev hΔ hev hdual y hy
  obtain ⟨hΔsub, -, hΔpos⟩ := hΔ
  obtain ⟨z, hz⟩ : ∃ z : B →₀ ℝ, z = y - ∑ l ∈ Δ, E1.formP M l y • ev l := ⟨_, rfl⟩
  have hzV : z ∈ R0.VQ cs q := by
    rw [hz]
    exact Submodule.sub_mem _ hy (Submodule.sum_mem _ (fun l hl => Submodule.smul_mem _ _ (hev l hl)))
  have hzΔ : ∀ i ∈ Δ, E1.formP M i z = 0 := by
    intro i hi
    rw [hz, S4PAux.fsub, S4PAux.fsum]
    rw [Finset.sum_congr rfl (fun l hl => by rw [S4PAux.fsmul, hdual i hi l hl])]
    simp [mul_ite, Finset.sum_ite_eq, hi]
  have hcomb : ∀ γ ∈ R2.PosSys χ e q, E1.formP M γ z = 0 := by
    intro γ hγ
    obtain ⟨c, -, hγeq⟩ := hΔpos γ hγ
    rw [hγeq, S4PAux.fcomm, S4PAux.fsum]
    refine Finset.sum_eq_zero (fun δ hδ => ?_)
    rw [S4PAux.fsmul, S4PAux.fcomm, hzΔ δ hδ, mul_zero]
  have hPhi : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ z = 0 := by
    intro γ hγ
    by_cases hp : CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ γ ∈ positiveRoots cs
    · exact hcomb γ ⟨hγ, hp⟩
    · obtain ⟨hγr, hγq⟩ := hγ
      have hr := F26.Glue.geometricRepresentation_mem_roots cs
        (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ hγr
      have hnotall : ¬ ∀ i, 0 ≤ (CoxeterSystem.geometricRepresentation cs
          (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ γ) i :=
        fun h => hp ((F26.Glue.mem_positiveRoots_iff cs _).2 ⟨hr, h⟩)
      push_neg at hnotall
      obtain ⟨i, hi⟩ := hnotall
      have hn : -γ ∈ R2.PosSys χ e q := by
        refine ⟨⟨(F26.Glue.neg_mem_roots_iff cs γ).2 hγr, by rw [S4PAux.fnegl, hγq, neg_zero]⟩, ?_⟩
        rw [map_neg]
        exact F26.Glue.neg_mem_positiveRoots_of_neg cs hr hi
      have h := hcomb (-γ) hn
      rw [S4PAux.fnegl] at h
      linarith
  have hzz : E1.formP M z z = 0 := by
    have hle : R0.VQ cs q ≤ LinearMap.ker ((F16.CoxeterMatrix.geometricForm M).flip z) := by
      apply Submodule.span_le.mpr
      intro γ hγ
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      show F16.CoxeterMatrix.geometricForm M γ z = 0
      have h := hPhi γ hγ
      unfold E1.formP at h
      linarith
    have h := hle hzV
    rw [LinearMap.mem_ker] at h
    have h' : F16.CoxeterMatrix.geometricForm M z z = 0 := h
    unfold E1.formP
    rw [h']
    ring
  have hz0 : z = 0 := by
    by_contra hne
    have hpos := F26.Glue.geometricForm_pos cs z hne
    have h2 : 0 < E1.formP M z z := mul_pos two_pos hpos
    linarith
  rw [hz] at hz0
  exact sub_eq_zero.mp hz0

end S4P

namespace S4P

open F26

/-- the point `k` lies in `H` (the first wall hit on the segment from `v₀` to `k`), so
in `X`, and it is orthogonal to `δ_i` for every `i ∈ Z`. -/
theorem pE2 : PE2 := by
  intro B _ M Y H X U Δ T ev k v₀ hdual hT hHeq hXeq hYc hexp hevU hkY hkU hv0X horth Z hZ hZw
  subst hHeq
  have hv0 : v₀ ∈ Y ∩ {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} := by
    rw [← hXeq]; exact hv0X
  have hpair : ∀ (t : (B →₀ ℝ) → ℝ) (l : B →₀ ℝ), l ∈ Δ →
      E1.formP M l (∑ i ∈ T, t i • ev i) = if l ∈ T then t l else 0 := by
    intro t l hl
    rw [S4PAux.fsum]
    rw [Finset.sum_congr rfl (fun i hi => by rw [S4PAux.fsmul, hdual l hl i (hT hi)])]
    simp [mul_ite, Finset.sum_ite_eq]
  obtain ⟨t0, ht0, hv0eq⟩ := hv0.2
  have hoffv : ∀ l ∈ Δ, l ∉ T → E1.formP M l v₀ = 0 := by
    intro l hl hlT
    rw [hv0eq, hpair t0 l hl, if_neg hlT]
  have hoffk : ∀ l ∈ Δ, l ∉ T → E1.formP M l k = 0 :=
    fun l hl hlT => horth l hl ⟨v₀, hv0X, hoffv l hl hlT⟩
  have hTv : ∀ l ∈ T, 0 ≤ E1.formP M l v₀ := by
    intro l hl
    rw [hv0eq, hpair t0 l (hT hl), if_pos hl]
    exact ht0 l hl
  have hv0U : v₀ ∈ U := by
    rw [hv0eq]
    exact U.sum_mem (fun i hi => U.smul_mem _ (hevU i (hT hi)))
  have hinH : ∀ y ∈ U, (∀ l ∈ Δ, l ∉ T → E1.formP M l y = 0) → (∀ l ∈ T, 0 ≤ E1.formP M l y) →
      y ∈ {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} := by
    intro y hyU hoff hon
    refine ⟨fun l => E1.formP M l y, hon, ?_⟩
    conv_lhs => rw [hexp y hyU]
    exact (Finset.sum_subset hT (fun l hlΔ hlT => by rw [hoff l hlΔ hlT, zero_smul])).symm
  have hkpos : ∀ l ∈ T, 0 ≤ E1.formP M l k := by
    by_contra hneg
    push_neg at hneg
    have hTnne : (T.filter (fun l => E1.formP M l k < 0)).Nonempty := by
      obtain ⟨l, hl, hlk⟩ := hneg
      exact ⟨l, Finset.mem_filter.mpr ⟨hl, hlk⟩⟩
    obtain ⟨i0, hi0, hmin⟩ := (T.filter (fun l => E1.formP M l k < 0)).exists_min_image
      (fun l => E1.formP M l v₀ / (E1.formP M l v₀ - E1.formP M l k)) hTnne
    obtain ⟨hi0T, hi0k⟩ := Finset.mem_filter.mp hi0
    have ha : 0 ≤ E1.formP M i0 v₀ := hTv i0 hi0T
    have hab : 0 < E1.formP M i0 v₀ - E1.formP M i0 k := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = E1.formP M i0 v₀ / (E1.formP M i0 v₀ - E1.formP M i0 k) := ⟨_, rfl⟩
    have hsab : s * (E1.formP M i0 v₀ - E1.formP M i0 k) = E1.formP M i0 v₀ := by
      rw [hs]; exact div_mul_cancel₀ _ (ne_of_gt hab)
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg ha hab.le
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hab]; linarith
    have hyf : ∀ l, E1.formP M l ((1 - s) • v₀ + s • k) =
        (1 - s) * E1.formP M l v₀ + s * E1.formP M l k := fun l => S4PAux.fcomb l v₀ k s
    have hyi0 : E1.formP M i0 ((1 - s) • v₀ + s • k) = 0 := by
      rw [hyf]
      have h3 : (1 - s) * E1.formP M i0 v₀ + s * E1.formP M i0 k =
          E1.formP M i0 v₀ - s * (E1.formP M i0 v₀ - E1.formP M i0 k) := by ring
      rw [h3, hsab]
      ring
    have hyU : (1 - s) • v₀ + s • k ∈ U := U.add_mem (U.smul_mem _ hv0U) (U.smul_mem _ hkU)
    have hyH := hinH _ hyU
      (fun l hl hlT => by rw [hyf, hoffv l hl hlT, hoffk l hl hlT]; ring)
      (fun l hl => by
        rw [hyf]
        by_cases hlk : E1.formP M l k < 0
        · have hle : s ≤ E1.formP M l v₀ / (E1.formP M l v₀ - E1.formP M l k) := by
            have h := hmin l (Finset.mem_filter.mpr ⟨hl, hlk⟩)
            rw [hs]
            exact h
          have hal := hTv l hl
          have hpos : 0 < E1.formP M l v₀ - E1.formP M l k := by linarith
          rw [le_div_iff₀ hpos] at hle
          have h3 : (1 - s) * E1.formP M l v₀ + s * E1.formP M l k =
              E1.formP M l v₀ - s * (E1.formP M l v₀ - E1.formP M l k) := by ring
          rw [h3]
          linarith
        · push_neg at hlk
          have h1 := mul_nonneg (sub_nonneg.mpr hs1) (hTv l hl)
          have h2 := mul_nonneg hs0 hlk
          linarith)
    have hyY : (1 - s) • v₀ + s • k ∈ Y := hYc v₀ hv0.1 k hkY s hs0 hs1
    have hyX : (1 - s) • v₀ + s • k ∈ X := by
      rw [hXeq]; exact ⟨hyY, hyH⟩
    have h := horth i0 (hT hi0T) ⟨_, hyX, hyi0⟩
    linarith
  have hkX : k ∈ X := by
    rw [hXeq]; exact ⟨hkY, hinH k hkU hoffk hkpos⟩
  refine ⟨k, hkX, fun i hi => ?_⟩
  obtain ⟨x, hxX, hx0⟩ := hZw i hi
  exact horth i (hT (hZ hi)) ⟨x, hxX, hx0⟩

end S4P

theorem S4.unitProof_S4 : S4.UNIT_S4 := by
  exact S4P.unit_of_pieces S4P.pA S4P.pB S4P.pC S4P.pD S4P.pE1 S4P.pE2
