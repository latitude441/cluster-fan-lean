/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.S9fan
public import Library.Steps.P3s94

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace S91

open F16
open scoped ContinuousMap

/-- The poset of the `x ∈ NC` with `π <_T x <_T c` such that `Φ_x⁺` meets the set `P` of roots. -/
def IP {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (π : W) (P : Set (B →₀ ℝ)) : Type :=
  {x : W // x ∈ PRINTBR.NC cs χ ∧ PRINTBR.absOrd cs π x ∧ π ≠ x ∧ x ≠ PRINTBR.coxC χ ∧ ∃ β ∈ S9NC.pOf cs x, β ∈ P}

/-- The order `≤_T`. -/
instance {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (π : W) (P : Set (B →₀ ℝ)) :
    PartialOrder (IP cs χ π P) where
  le x y := PRINTBR.absOrd cs x.1 y.1
  le_refl x := by
    change PRINTBR.reflLen cs x.1 + PRINTBR.reflLen cs (x.1⁻¹ * x.1) = _
    have h : PRINTBR.reflLen cs (1 : W) = 0 := Nat.le_zero.1 (S9NC.len_le cs [] (by simp) rfl)
    rw [inv_mul_cancel, h, add_zero]
  le_trans x y z h1 h2 := F48.RlApi.absLe_trans cs (u := x.1) (v := y.1) (w := z.1) h1 h2
  le_antisymm x y h1 h2 := Subtype.ext (F48.RlApi.absLe_antisymm cs (u := x.1) (w := y.1) h1 h2)

/-- `Neg`: the positive roots that are negative at `g`. -/
def Neg {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {β | β ∈ positiveRoots cs ∧ CoxeterMatrix.geometricForm M β g < 0}

/-- `I_g(π)` (the earlier paper on the shellability of reflection-fixed complexes, Theorem 9.1): the `x ∈ NC` with `π <_T x <_T c` and `Φ_x⁺ ∩ Neg ≠ ∅`. -/
abbrev Ig {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (π : W) (g : B →₀ ℝ) : Type :=
  IP cs χ π (Neg cs g)

open Classical in
/-- The sets `f ⊆ Neg` with `f ∪ f₀ ∈ Δ⁺`. -/
noncomputable def Xi {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f0 : Finset (B →₀ ℝ)) (g : B →₀ ℝ) : Finset (Finset (B →₀ ℝ)) :=
  (gammaC χ).filter fun f => f ∪ f0 ∈ gammaC χ ∧ ∀ b ∈ f, b ∈ positiveRoots cs ∧ CoxeterMatrix.geometricForm M b g < 0

def CITED_SKELETON : Prop :=
  ∀ (V : Type) [DecidableEq V] (K : Finset (Finset V)) (k : ℕ), F1.IsComplex K → (∀ s ∈ K, s.card ≤ k + 2) → ContractibleSpace (S9Top.R K) →
    Nonempty (S9Top.R (K.filter fun s => s.card ≤ k + 1) ≃ₕ P7C55S.SphereWedge (k : ℤ) (K.filter fun s => s.card = k + 2).card)

/-- Theorem 9.1, the part with no cited input: -/
def UNIT_S91A : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs), ∀ π ∈ PRINTBR.NC cs χ, ∀ d : ℕ, d + PRINTBR.reflLen cs π = Fintype.card B → 2 ≤ d →
    ∀ g ∈ PRINTBR.fixSp cs π, (∃ β ∈ positiveRoots cs, CoxeterMatrix.geometricForm M β g < 0) →
    ∀ f0 ∈ gammaC χ, (∀ b ∈ f0, b ∈ S9NC.pOf cs π) → f0.card = PRINTBR.reflLen cs π → ∀ [Fintype (Ig cs χ π g)],
      F1.IsComplex (Xi cs χ f0 g) ∧ (∀ f ∈ Xi cs χ f0 g, f.card ≤ d ∧ Disjoint f f0) ∧ ContractibleSpace (S9Top.R (Xi cs χ f0 g)) ∧
      Nonempty (S9Top.R (S9Top.chains (Ig cs χ π g)) ≃ₕ S9Top.R ((Xi cs χ f0 g).filter fun f => f.card ≤ d - 1))

open Classical in

def UNIT_S91 : Prop :=
  CITED_SKELETON →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs), ∀ π ∈ PRINTBR.NC cs χ, ∀ d : ℕ, d + PRINTBR.reflLen cs π = Fintype.card B → 2 ≤ d →
    ∀ g ∈ PRINTBR.fixSp cs π, (∃ β ∈ positiveRoots cs, CoxeterMatrix.geometricForm M β g < 0) →
    ∀ f0 ∈ gammaC χ, (∀ b ∈ f0, b ∈ S9NC.pOf cs π) → f0.card = PRINTBR.reflLen cs π → ∀ [Fintype (Ig cs χ π g)],
      Nonempty (P7C55S.Realization (S9Top.chains (Ig cs χ π g)) ≃ₕ
        P7C55S.SphereWedge ((d : ℤ) - 2) ((Xi cs χ f0 g).filter fun f => f.card = d).card)

/-- `f₀` is a facet of `Δ⁺(π)`, the complex of the cluster faces with all roots in `Φ_π⁺`. -/
def IsFacetOf {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (π : W)
    (f0 : Finset (B →₀ ℝ)) : Prop :=
  (f0 ∈ gammaC χ ∧ ∀ b ∈ f0, b ∈ S9NC.pOf cs π) ∧ ∀ T ∈ gammaC χ, (∀ b ∈ T, b ∈ S9NC.pOf cs π) → f0 ⊆ T → T = f0

open Classical in
/-- `N` is the number of the `f ⊆ Neg` with `|f| = d`, `f ∩ f₀ = ∅`, `f ∪ f₀ ∈ Δ⁺`. -/
def UNIT_THM91 : Prop :=
  CITED_SKELETON →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs), ∀ π ∈ PRINTBR.NC cs χ, ∀ d : ℕ, d + PRINTBR.reflLen cs π = Fintype.card B → 2 ≤ d →
    ∀ g ∈ PRINTBR.fixSp cs π, (Neg cs g).Nonempty → ∀ f0, IsFacetOf cs χ π f0 → ∀ [Fintype (Ig cs χ π g)],
      Nonempty (P7C55S.Realization (S9Top.chains (Ig cs χ π g)) ≃ₕ P7C55S.SphereWedge ((d : ℤ) - 2)
        ((gammaC χ).filter fun f => (∀ b ∈ f, b ∈ Neg cs g) ∧ f.card = d ∧ Disjoint f f0 ∧ f ∪ f0 ∈ gammaC χ ∧ ∀ b ∈ f ∪ f0, b ∈ positiveRoots cs).card)

/-- `Inv(m)`: the positive roots that `m` makes negative. -/
def Inv {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (m : W) : Set (B →₀ ℝ) :=
  {β | β ∈ positiveRoots cs ∧ -(CoxeterSystem.geometricRepresentation cs m β) ∈ positiveRoots cs}

open Classical in

def UNIT_COR92 : Prop :=
  CITED_SKELETON →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (K : Set B), ∀ π ∈ PRINTBR.NC cs χ, ∀ (m : W) (d : ℕ), d = Module.finrank ℝ (PRINTBR.fixSp cs π) → 2 ≤ d →
      (∀ v, v ∈ PRINTBR.fixSp cs π ↔ ∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs m v) = 0) →
      (∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar cs π), cs.length m ≤ cs.length x) → m ≠ 1 → ∀ [Fintype (IP cs χ π (Inv cs m))],
        Nonempty (IP cs χ π (Inv cs m)) ∧
        ∃ N : ℕ, Nonempty (P7C55S.Realization (S9Top.chains (IP cs χ π (Inv cs m))) ≃ₕ P7C55S.SphereWedge ((d : ℤ) - 2) N)

end S91

namespace S9NC

open F16 S91
open scoped ContinuousMap

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem carter (w : W) : PRINTBR.reflLen cs w + Module.finrank ℝ (PRINTBR.fixSp cs w) = Fintype.card B := F9.carter_reflLength_add_finrank_ker cs w

theorem len_c : PRINTBR.reflLen cs (PRINTBR.coxC χ) = Fintype.card B := by
  have h := carter cs (PRINTBR.coxC χ)
  rwa [HXPRINTBR.fix_c_bot, finrank_bot, add_zero] at h

/-- The right complement of a noncrossing partition is one. -/
theorem comp_NC {x : W} (h : x ∈ PRINTBR.NC cs χ) : x⁻¹ * PRINTBR.coxC χ ∈ PRINTBR.NC cs χ := by
  have h1 : PRINTBR.reflLen cs x + PRINTBR.reflLen cs (x⁻¹ * PRINTBR.coxC χ) = PRINTBR.reflLen cs (PRINTBR.coxC χ) := h
  change PRINTBR.reflLen cs (x⁻¹ * PRINTBR.coxC χ) + PRINTBR.reflLen cs ((x⁻¹ * PRINTBR.coxC χ)⁻¹ * PRINTBR.coxC χ) = _
  have e : (x⁻¹ * PRINTBR.coxC χ)⁻¹ * PRINTBR.coxC χ = (PRINTBR.coxC χ)⁻¹ * x * (PRINTBR.coxC χ)⁻¹⁻¹ := by group
  rw [e, HXPRINTBR.reflLen_conj]
  omega

theorem fix_anti {a x : W} (h : PRINTBR.absOrd cs a x) : PRINTBR.fixSp cs x ≤ PRINTBR.fixSp cs a := by
  have h0 : PRINTBR.reflLen cs a + PRINTBR.reflLen cs (a⁻¹ * x) = PRINTBR.reflLen cs x := h
  obtain ⟨p, p1, p2, p3⟩ := len_exists cs a
  obtain ⟨q, q1, q2, q3⟩ := len_exists cs (a⁻¹ * x)
  obtain ⟨lp, a1, -⟩ := word_roots cs p p2
  obtain ⟨lq, b1, -⟩ := word_roots cs q q2
  have hw : List.Forall₂ (IsRootReflection cs) (lp ++ lq) (p ++ q) := List.rel_append a1 b1
  have hp : (p ++ q).prod = x := by rw [List.prod_append, p3, q3]; group
  intro v hv
  rw [← hp] at hv
  have h1 := (fix_eq cs hw (by rw [hp, ← h0, List.length_append, ← f2_len a1, ← f2_len b1, p1, q1]) v).1 hv
  rw [mf, ← p3]
  exact fix_word cs a1 v fun γ hγ => h1 γ (List.mem_append_left _ hγ)

/-- `b ∈ Φ_x⁺` if and only if the point of `b` is fixed by the right complement of `x`. -/
theorem kr {x : W} (hx : x ∈ PRINTBR.NC cs χ) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) :
    b ∈ pOf cs x ↔ xv χ b ∈ PRINTBR.fixSp cs (x⁻¹ * PRINTBR.coxC χ) := by
  set c := PRINTBR.coxC χ with hc
  have hq : ∀ v, v ∈ PRINTBR.fixSp cs (x⁻¹ * c) ↔ ρ cs x v = ρ cs c v := by
    intro v
    rw [mf, rho_mul]
    constructor
    · intro h; rw [← h, rho_inv']; rw [h]
    · intro h; rw [← h, rho_inv]
  constructor
  · intro h
    let D : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := ρ cs c - LinearMap.id
    let G := F16.CoxeterMatrix.geometricForm M
    have hcb : PRINTBR.fixSp cs c = ⊥ := HXPRINTBR.fix_c_bot cs χ
    have hD : Function.Injective D := LinearMap.ker_eq_bot.mp (show LinearMap.ker D = ⊥ from hcb)
    have hG : G.Nondegenerate := F73.RootApi.geometricForm_nondegenerate cs
    have himage : (PRINTBR.fixSp cs (x⁻¹ * c)).map D = G.orthogonal (PRINTBR.fixSp cs x) := by
      apply Submodule.eq_of_le_of_finrank_le
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
        apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
        intro z hz
        change G z (ρ cs c v - v) = 0
        rw [LinearMap.BilinForm.sub_right, ← (hq v).1 hv]
        have hi : G (ρ cs x z) (ρ cs x v) = G z v := form_rho cs x z v
        rw [(mf cs x z).1 hz] at hi
        exact sub_eq_zero.mpr hi
      · rw [G.finrank_orthogonal hG, Module.finrank_finsupp_self, ← (Submodule.equivMapOfInjective D hD (PRINTBR.fixSp cs (x⁻¹ * c))).finrank_eq]
        have h1 := carter cs x
        have h2 := carter cs (x⁻¹ * c)
        have h3 : PRINTBR.reflLen cs x + PRINTBR.reflLen cs (x⁻¹ * c) = PRINTBR.reflLen cs c := hx
        have h4 := len_c cs χ
        rw [← hc] at h4
        omega
    have hbm : b ∈ G.orthogonal (PRINTBR.fixSp cs x) := by
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro z hz
      change G z b = 0
      exact (F9.Glue.geometricForm_comm (M := M) z b).trans (h.2 z hz)
    rw [← himage] at hbm
    obtain ⟨v, hv, e⟩ := Submodule.mem_map.1 hbm
    have e' : ρ cs c v - v = b := e
    have : xv χ b = -v := (F44.Bridge.xv_eq_iff cs χ b (-v)).2 (by
      change -v - ρ cs c (-v) = b
      rw [map_neg, ← e']; abel)
    rw [this]
    exact Submodule.neg_mem _ hv
  · intro h
    refine ⟨hb, fun v hv => ?_⟩
    have h1 := x_sub cs χ b
    rw [← hc, ← (hq _).1 h] at h1
    have h2 := form_rho cs x (xv χ b) v
    rw [(mf cs x v).1 hv] at h2
    nth_rw 1 [← h1]
    rw [map_sub, LinearMap.sub_apply, h2, sub_self]

theorem jv_facts (hirr : IsIrreducible M) {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) (hp : ∀ b ∈ S, b ∈ positiveRoots cs) :
    F48.jvProd χ S ∈ PRINTBR.NC cs χ ∧ PRINTBR.reflLen cs (F48.jvProd χ S) = S.card ∧
    ∀ x ∈ PRINTBR.NC cs χ, PRINTBR.absOrd cs (F48.jvProd χ S) x ↔ ∀ b ∈ S, b ∈ pOf cs x := by
  classical
  have hS' := hS
  rw [← P1A.unitProof_P1A.1 B W M cs hirr χ] at hS'
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hS').2
  have hJ : F48.jvProd χ S ∈ PRINTBR.NC cs χ := h1
  have hfix := P1A.unitProof_P1A.2.1 B W M cs hirr χ S hS
  have hJb : ∀ b ∈ S, b ∈ pOf cs (F48.jvProd χ S) := fun b hb => (kr cs χ hJ (hp b hb)).2 (by
    change xv χ b ∈ PRINTBR.fixSp cs ((F48.jvProd χ S)⁻¹ * (χ.prod true * χ.prod false))
    rw [hfix]; exact Submodule.subset_span ⟨b, hb, rfl⟩)
  refine ⟨hJ, h2, fun x hx => ⟨fun h b hb => ⟨hp b hb, fun v hv => (hJb b hb).2 v (fix_anti cs h hv)⟩, fun h => ?_⟩⟩
  have hle : PRINTBR.fixSp cs ((F48.jvProd χ S)⁻¹ * PRINTBR.coxC χ) ≤ PRINTBR.fixSp cs (x⁻¹ * PRINTBR.coxC χ) := by
    change PRINTBR.fixSp cs ((F48.jvProd χ S)⁻¹ * (χ.prod true * χ.prod false)) ≤ _
    rw [hfix, Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact (kr cs χ hx (hp b hb)).1 (h b hb)
  have h3 := HXKPNCFAux.absOrd_of_fixed_le cs (HXPRINTBR.fix_c_bot cs χ) (comp_NC cs χ hx) (comp_NC cs χ hJ) hle
  set J := F48.jvProd χ S
  set c := PRINTBR.coxC χ
  have h4 : PRINTBR.reflLen cs (x⁻¹ * c) + PRINTBR.reflLen cs ((x⁻¹ * c)⁻¹ * (J⁻¹ * c)) = PRINTBR.reflLen cs (J⁻¹ * c) := h3
  have e : (x⁻¹ * c)⁻¹ * (J⁻¹ * c) = (c⁻¹ * J) * (J⁻¹ * x) * (c⁻¹ * J)⁻¹ := by group
  rw [e, HXPRINTBR.reflLen_conj] at h4
  have h5 : PRINTBR.reflLen cs J + PRINTBR.reflLen cs (J⁻¹ * c) = PRINTBR.reflLen cs c := hJ
  have h6 : PRINTBR.reflLen cs x + PRINTBR.reflLen cs (x⁻¹ * c) = PRINTBR.reflLen cs c := hx
  change PRINTBR.reflLen cs J + PRINTBR.reflLen cs (J⁻¹ * x) = PRINTBR.reflLen cs x
  omega

open Classical in
theorem mem_Xi {f0 f : Finset (B →₀ ℝ)} {g : B →₀ ℝ} : f ∈ Xi cs χ f0 g ↔ f ∈ gammaC χ ∧ f ∪ f0 ∈ gammaC χ ∧
    ∀ b ∈ f, b ∈ positiveRoots cs ∧ Bf M b g < 0 := by
  classical
  unfold Xi
  rw [Finset.mem_filter]

/-- The faces of `Ξ_c` with all roots in `Φ_x`: contractible as soon as `Φ_x⁺` has a root that is negative at `g`. -/
theorem xi_contr (hirr : IsIrreducible M) {f0 : Finset (B →₀ ℝ)} {g : B →₀ ℝ} (hf0 : f0 ∈ gammaC χ)
    (h0 : ∀ b ∈ f0, b ∈ positiveRoots cs ∧ Bf M b g = 0) {x : W} (hx : x ∈ PRINTBR.NC cs χ) (h0x : ∀ b ∈ f0, b ∈ pOf cs x)
    (hn : ∃ β ∈ pOf cs x, Bf M β g < 0) {L : Finset (Finset (B →₀ ℝ))} (hL : ∀ f, f ∈ L ↔ f ∈ Xi cs χ f0 g ∧ ∀ b ∈ f, b ∈ pOf cs x) :
    ContractibleSpace (S9Top.R L) := by
  classical
  obtain ⟨φ, h1, h2, h3⟩ := fan_facts cs χ hirr (x⁻¹ * PRINTBR.coxC χ)
  let ψ : (B →₀ ℝ) →ₗ[ℝ] ℝ := (Bf M).flip g
  have hK : ∀ S, S ∈ Kf cs χ (x⁻¹ * PRINTBR.coxC χ) ↔ S ∈ gammaC χ ∧ ∀ b ∈ S, b ∈ pOf cs x := by
    intro S
    rw [mem_Kf]
    refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun _ => ?_
    exact ⟨fun h => (kr cs χ hx h.1).2 h.2, fun h => ⟨h.1, (kr cs χ hx h.1).1 h⟩⟩
  have hcx := Kf_cx cs χ (x⁻¹ * PRINTBR.coxC χ)
  have hf0K : f0 ∈ Kf cs χ (x⁻¹ * PRINTBR.coxC χ) := (hK f0).2 ⟨hf0, h0x⟩
  have hLK : ∀ f, f ∈ L ↔ f ∪ f0 ∈ Kf cs χ (x⁻¹ * PRINTBR.coxC χ) ∧ ∀ v ∈ f, ψ (id v) < 0 := by
    intro f
    rw [hL, mem_Xi, hK]
    constructor
    · rintro ⟨⟨-, a2, a3⟩, a4⟩
      exact ⟨⟨a2, fun b hb => (Finset.mem_union.1 hb).elim (a4 b) (h0x b)⟩, fun v hv => (a3 v hv).2⟩
    · rintro ⟨⟨a1, a2⟩, a3⟩
      exact ⟨⟨(gammaC_isComplex cs χ).2 _ a1 _ Finset.subset_union_left, a1, fun b hb => ⟨(a2 b (Finset.mem_union_left _ hb)).1, a3 b hb⟩⟩,
        fun b hb => a2 b (Finset.mem_union_left _ hb)⟩
  have hLcx : F1.IsComplex L := by
    refine ⟨(hLK ∅).2 ⟨by rwa [Finset.empty_union], by simp⟩, fun s hs t hts => (hLK t).2 ?_⟩
    obtain ⟨a1, a2⟩ := (hLK s).1 hs
    exact ⟨hcx.2 _ a1 _ (Finset.union_subset_union_left hts), fun v hv => a2 v (hts hv)⟩
  have hv0 : ∃ v, {v} ∈ Kf cs χ (x⁻¹ * PRINTBR.coxC χ) ∧ ψ (id v) < 0 := by
    obtain ⟨β, hβ, hβn⟩ := hn
    refine ⟨β, (hK _).2 ⟨(mem_gC χ _).2 ⟨?_, ?_⟩, ?_⟩, hβn⟩
    · intro a ha
      rw [Finset.mem_singleton.1 ha]
      exact (F16.mem_aPos cs β).2 (Or.inl hβ.1)
    · intro a ha a' ha' h
      exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 ha').symm) h
    · intro a ha
      rw [Finset.mem_singleton.1 ha]; exact hβ
  rcases f0.eq_empty_or_nonempty with rfl | hne
  · exact S9Top.side_contr0 hcx hLcx id φ ψ h1 h2 h3 (fun f => by rw [hLK, Finset.union_empty]) hv0
  · exact S9Top.side_contr hcx hLcx id φ ψ h1 h2 h3 hf0K hne (fun v hv => (h0 v hv).2) hLK hv0

theorem unitProof_S91A : UNIT_S91A := by
  classical
  intro B W _ M _ _ cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0 hf0π hcard inst
  have h0 : ∀ b ∈ f0, b ∈ positiveRoots cs ∧ Bf M b g = 0 := fun b hb => ⟨(hf0π b hb).1, (hf0π b hb).2 g hg⟩
  have hdis : ∀ f ∈ Xi cs χ f0 g, Disjoint f f0 := fun f hf => Finset.disjoint_left.2 fun v hv hv' => by
    have := (((mem_Xi cs χ).1 hf).2.2 v hv).2
    rw [(h0 v hv').2] at this; exact lt_irrefl _ this
  have hup : ∀ f ∈ Xi cs χ f0 g, ∀ b ∈ f ∪ f0, b ∈ positiveRoots cs := fun f hf b hb =>
    (Finset.mem_union.1 hb).elim (fun h => (((mem_Xi cs χ).1 hf).2.2 b h).1) fun h => (h0 b h).1
  have hcd : ∀ f ∈ Xi cs χ f0 g, PRINTBR.reflLen cs (F48.jvProd χ (f ∪ f0)) = f.card + f0.card := fun f hf => by
    rw [(jv_facts cs χ hirr ((mem_Xi cs χ).1 hf).2.1 (hup f hf)).2.1, Finset.card_union_of_disjoint (hdis f hf)]
  have hle : ∀ f ∈ Xi cs χ f0 g, f.card ≤ d := fun f hf => by
    have h1 := carter cs (F48.jvProd χ (f ∪ f0))
    rw [hcd f hf] at h1; omega
  have hcx : F1.IsComplex (Xi cs χ f0 g) := by
    refine ⟨(mem_Xi cs χ).2 ⟨(gammaC_isComplex cs χ).1, by rwa [Finset.empty_union], by simp⟩, fun s hs t hts => (mem_Xi cs χ).2 ?_⟩
    obtain ⟨a1, a2, a3⟩ := (mem_Xi cs χ).1 hs
    exact ⟨(gammaC_isComplex cs χ).2 _ a1 _ hts, (gammaC_isComplex cs χ).2 _ a2 _ (Finset.union_subset_union_left hts), fun b hb => a3 b (hts hb)⟩
  have hcNC : PRINTBR.coxC χ ∈ PRINTBR.NC cs χ := by
    change PRINTBR.reflLen cs _ + PRINTBR.reflLen cs (_⁻¹ * _) = _
    have h : PRINTBR.reflLen cs (1 : W) = 0 := Nat.le_zero.1 (len_le cs [] (by simp) rfl)
    rw [inv_mul_cancel, h, add_zero]
  have hcall : ∀ b ∈ positiveRoots cs, b ∈ pOf cs (PRINTBR.coxC χ) := fun b hb => ⟨hb, fun v hv => by
    rw [HXPRINTBR.fix_c_bot, Submodule.mem_bot] at hv; rw [hv, map_zero]⟩
  have hcontr : ContractibleSpace (S9Top.R (Xi cs χ f0 g)) := by
    obtain ⟨β, hβ, hβn⟩ := hneg
    exact xi_contr cs χ hirr hf0 h0 hcNC (fun b hb => hcall b (h0 b hb).1) ⟨β, hcall β hβ, hβn⟩
      fun f => ⟨fun h => ⟨h, fun b hb => hcall b (((mem_Xi cs χ).1 h).2.2 b hb).1⟩, fun h => h.1⟩
  refine ⟨hcx, fun f hf => ⟨hle f hf, hdis f hf⟩, hcontr, ?_⟩
  -- `π` is the product of `f0`
  have hπ0 : F48.jvProd χ f0 = π := by
    obtain ⟨-, a2, a3⟩ := jv_facts cs χ hirr hf0 fun b hb => (h0 b hb).1
    have a4 : PRINTBR.reflLen cs (F48.jvProd χ f0) + PRINTBR.reflLen cs ((F48.jvProd χ f0)⁻¹ * π) = PRINTBR.reflLen cs π := (a3 π hπ).2 hf0π
    obtain ⟨w, w1, -, w3⟩ := len_exists cs ((F48.jvProd χ f0)⁻¹ * π)
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    rw [this, List.prod_nil] at w3
    exact inv_mul_eq_one.1 w3.symm
  have hmem : ∀ f ∈ Xi cs χ f0 g, f.Nonempty → f.card ≤ d - 1 → F48.jvProd χ (f ∪ f0) ∈ PRINTBR.NC cs χ ∧ PRINTBR.absOrd cs π (F48.jvProd χ (f ∪ f0)) ∧
      π ≠ F48.jvProd χ (f ∪ f0) ∧ F48.jvProd χ (f ∪ f0) ≠ PRINTBR.coxC χ ∧ ∃ β ∈ pOf cs (F48.jvProd χ (f ∪ f0)), β ∈ Neg cs g := by
    intro f hf hne hc
    obtain ⟨a1, -, a3⟩ := jv_facts cs χ hirr ((mem_Xi cs χ).1 hf).2.1 (hup f hf)
    have a4 := hcd f hf
    have hcp := Finset.card_pos.2 hne
    have hself : PRINTBR.absOrd cs (F48.jvProd χ (f ∪ f0)) (F48.jvProd χ (f ∪ f0)) := by
      change PRINTBR.reflLen cs _ + PRINTBR.reflLen cs (_⁻¹ * _) = _
      have h : PRINTBR.reflLen cs (1 : W) = 0 := Nat.le_zero.1 (len_le cs [] (by simp) rfl)
      rw [inv_mul_cancel, h, add_zero]
    have hall := (a3 _ a1).1 hself
    refine ⟨a1, ?_, fun e => ?_, fun e => ?_, ?_⟩
    · have := ((jv_facts cs χ hirr hf0 fun b hb => (h0 b hb).1).2.2 _ a1).2 fun b hb => hall b (Finset.mem_union_right _ hb)
      rwa [hπ0] at this
    · rw [← e] at a4; omega
    · rw [e, len_c] at a4; omega
    · obtain ⟨v, hv⟩ := hne
      exact ⟨v, hall v (Finset.mem_union_left _ hv), ((mem_Xi cs χ).1 hf).2.2 v hv⟩
  have hIne : Nonempty (Ig cs χ π g) := by
    obtain ⟨t⟩ := (inferInstance : Nonempty (S9Top.R (Xi cs χ f0 g)))
    obtain ⟨-, σ, hσ, hz, h1⟩ := t.2
    obtain ⟨v, hv⟩ : σ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
    exact ⟨⟨_, hmem {v} (hcx.2 σ hσ _ (Finset.singleton_subset_iff.2 hv)) (Finset.singleton_nonempty v) (by rw [Finset.card_singleton]; omega)⟩⟩
  let G : Finset (B →₀ ℝ) → Ig cs χ π g := fun f =>
    if h : f ∈ Xi cs χ f0 g ∧ f.Nonempty ∧ f.card ≤ d - 1 then ⟨_, hmem f h.1 h.2.1 h.2.2⟩ else Classical.arbitrary _
  have hG : ∀ f (h1 : f ∈ Xi cs χ f0 g) (h2 : f.Nonempty) (h3 : f.card ≤ d - 1), (G f).1 = F48.jvProd χ (f ∪ f0) := fun f h1 h2 h3 => by
    have e : G f = ⟨_, hmem f h1 h2 h3⟩ := dif_pos ⟨h1, h2, h3⟩
    rw [e]
  have hcx' : F1.IsComplex ((Xi cs χ f0 g).filter fun f => f.card ≤ d - 1) :=
    ⟨Finset.mem_filter.2 ⟨hcx.1, by simp⟩, fun s hs t hts => Finset.mem_filter.2 ⟨hcx.2 s (Finset.mem_filter.1 hs).1 t hts,
      (Finset.card_le_card hts).trans (Finset.mem_filter.1 hs).2⟩⟩
  have key : ∀ f (_ : f ∈ (Xi cs χ f0 g).filter fun f => f.card ≤ d - 1) (_ : f.Nonempty) (x : W) (_ : x ∈ PRINTBR.NC cs χ),
      PRINTBR.absOrd cs (G f).1 x ↔ ∀ b ∈ f ∪ f0, b ∈ pOf cs x := by
    intro f hf hne x hx
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hf
    rw [hG f a1 hne a2]
    exact (jv_facts cs χ hirr ((mem_Xi cs χ).1 a1).2.1 (hup f a1)).2.2 x hx
  obtain ⟨e⟩ := S9Top.fibre hcx' (g := G) (by
    intro σ τ hστ hτ hne
    change PRINTBR.absOrd cs (G σ).1 (G τ).1
    rw [key σ (hcx'.2 τ hτ σ hστ) hne _ (G τ).2.1]
    have h1 := (key τ hτ (hne.mono hστ) _ (G τ).2.1).1 (le_refl (G τ))
    exact fun b hb => h1 b (Finset.union_subset_union_left hστ hb)) (by
    intro q
    have hq0 : ∀ b ∈ f0, b ∈ pOf cs q.1 := ((jv_facts cs χ hirr hf0 fun b hb => (h0 b hb).1).2.2 _ q.2.1).1 (by rw [hπ0]; exact q.2.2.1)
    obtain ⟨β, hβ, hβn⟩ := q.2.2.2.2.2
    refine xi_contr cs χ hirr hf0 h0 q.2.1 hq0 ⟨β, hβ, hβn.2⟩ fun f => ?_
    rw [S9Top.mem_below, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      refine ⟨a1, fun b hb => ?_⟩
      exact (key f (Finset.mem_filter.2 ⟨a1, a2⟩) ⟨b, hb⟩ _ q.2.1).1 (a3 ⟨b, hb⟩) b (Finset.mem_union_left _ hb)
    · rintro ⟨a1, a2⟩
      have hall : ∀ b ∈ f ∪ f0, b ∈ pOf cs q.1 := fun b hb => (Finset.mem_union.1 hb).elim (a2 b) (hq0 b)
      have hc : f.card ≤ d - 1 := by
        have b1 : PRINTBR.reflLen cs (F48.jvProd χ (f ∪ f0)) + PRINTBR.reflLen cs ((F48.jvProd χ (f ∪ f0))⁻¹ * q.1) = PRINTBR.reflLen cs q.1 :=
          ((jv_facts cs χ hirr ((mem_Xi cs χ).1 a1).2.1 (hup f a1)).2.2 _ q.2.1).2 hall
        rw [hcd f a1] at b1
        have b2 : PRINTBR.reflLen cs q.1 + PRINTBR.reflLen cs (q.1⁻¹ * PRINTBR.coxC χ) = PRINTBR.reflLen cs (PRINTBR.coxC χ) := q.2.1
        rw [len_c] at b2
        have b3 : PRINTBR.reflLen cs (q.1⁻¹ * PRINTBR.coxC χ) ≠ 0 := by
          intro h
          obtain ⟨w, w1, -, w3⟩ := len_exists cs (q.1⁻¹ * PRINTBR.coxC χ)
          have : w = [] := List.length_eq_zero_iff.1 (by omega)
          rw [this, List.prod_nil] at w3
          exact q.2.2.2.2.1 (inv_mul_eq_one.1 w3.symm)
        omega
      exact ⟨⟨a1, hc⟩, fun hne => (key f (Finset.mem_filter.2 ⟨a1, hc⟩) hne _ q.2.1).2 hall⟩)
  exact ⟨e.symm⟩

theorem unitProof_S91 : UNIT_S91 := by
  classical
  intro hC B W _ M _ _ cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0 hf0π hcard inst
  obtain ⟨h1, h2, h3, ⟨e⟩⟩ := unitProof_S91A B W M cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0 hf0π hcard
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨e2⟩ := hC _ (Xi cs χ f0 g) k h1 (fun s hs => (h2 s hs).1) h3
  have e3 := S9Top.realHomeo (chains_cx (Ig cs χ π g))
  have hz : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
  rw [hz]
  exact ⟨e3.toHomotopyEquiv.trans (e.trans e2)⟩

theorem facet_card (hirr : IsIrreducible M) {π : W} (hπ : π ∈ PRINTBR.NC cs χ) {f0 : Finset (B →₀ ℝ)} (h : IsFacetOf cs χ π f0) :
    f0.card = PRINTBR.reflLen cs π := by
  classical
  obtain ⟨⟨hf0, h0⟩, hmax⟩ := h
  obtain ⟨a1, a2, a3⟩ := jv_facts cs χ hirr hf0 fun b hb => (h0 b hb).1
  have hle := (a3 π hπ).2 h0
  have hF := fix_anti cs hle
  by_contra hne
  have hlt : PRINTBR.fixSp cs π ≠ PRINTBR.fixSp cs (F48.jvProd χ f0) := by
    intro e
    have c1 := carter cs π
    have c2 := carter cs (F48.jvProd χ f0)
    rw [← e, a2] at c2
    omega
  obtain ⟨g, hg, hg'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hF hlt)
  obtain ⟨β, hβ, hβn⟩ : ∃ β ∈ pOf cs π, Bf M β g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg' (fix_of_orth cs π g hcon)
  have hself := (a3 _ a1).1 (by
    change PRINTBR.reflLen cs _ + PRINTBR.reflLen cs (_⁻¹ * _) = _
    have h : PRINTBR.reflLen cs (1 : W) = 0 := Nat.le_zero.1 (len_le cs [] (by simp) rfl)
    rw [inv_mul_cancel, h, add_zero])
  have main : ∀ g : B →₀ ℝ, g ∈ PRINTBR.fixSp cs (F48.jvProd χ f0) → Bf M β g < 0 → False := by
    intro g hg hlt
    have hc := xi_contr cs χ hirr (g := g) hf0 (fun b hb => ⟨(h0 b hb).1, (hself b hb).2 g hg⟩) hπ h0 ⟨β, hβ, hlt⟩
      (L := (Xi cs χ f0 g).filter fun f => ∀ b ∈ f, b ∈ pOf cs π) fun f => Finset.mem_filter
    obtain ⟨t⟩ := (inferInstance : Nonempty (S9Top.R ((Xi cs χ f0 g).filter fun f => ∀ b ∈ f, b ∈ pOf cs π)))
    obtain ⟨-, σ, hσ, hz, h1⟩ := t.2
    obtain ⟨v, hv⟩ : σ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hσ
    obtain ⟨-, k3, k4⟩ := (mem_Xi cs χ).1 k1
    have e := hmax (σ ∪ f0) k3 (fun b hb => (Finset.mem_union.1 hb).elim (k2 b) (h0 b)) Finset.subset_union_right
    have hvf : v ∈ f0 := e ▸ Finset.mem_union_left _ hv
    have := (k4 v hv).2
    rw [(hself v hvf).2 g hg] at this
    exact lt_irrefl _ this
  rcases lt_or_gt_of_ne hβn with hl | hl
  · exact main g hg hl
  · exact main (-g) (Submodule.neg_mem _ hg) (by rw [map_neg]; linarith)

theorem exists_facet (π : W) : ∃ f0, IsFacetOf cs χ π f0 := by
  classical
  let F := (gammaC χ).filter fun f => ∀ b ∈ f, b ∈ pOf cs π
  obtain ⟨f0, h1, h2⟩ := F.exists_max_image Finset.card ⟨∅, Finset.mem_filter.2 ⟨(gammaC_isComplex cs χ).1, by simp⟩⟩
  exact ⟨f0, Finset.mem_filter.1 h1, fun T hT hp hs => (Finset.eq_of_subset_of_card_le hs (h2 T (Finset.mem_filter.2 ⟨hT, hp⟩))).symm⟩

theorem unitProof_THM91 : UNIT_THM91 := by
  classical
  intro hC B W _ M _ _ cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0 inst
  have h := unitProof_S91 hC B W M cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0.1.1 hf0.1.2 (facet_card cs χ hirr hπ hf0)
  have e : (Xi cs χ f0 g).filter (fun f => f.card = d) =
      (gammaC χ).filter fun f => (∀ b ∈ f, b ∈ Neg cs g) ∧ f.card = d ∧ Disjoint f f0 ∧ f ∪ f0 ∈ gammaC χ ∧ ∀ b ∈ f ∪ f0, b ∈ positiveRoots cs := by
    ext f
    rw [Finset.mem_filter, mem_Xi, Finset.mem_filter]
    constructor
    · rintro ⟨⟨b1, b2, b3⟩, b4⟩
      refine ⟨b1, b3, b4, Finset.disjoint_left.2 fun v hv hv' => ?_, b2, fun b hb => (Finset.mem_union.1 hb).elim (fun h => (b3 b h).1) fun h => (hf0.1.2 b h).1⟩
      have := (b3 v hv).2
      rw [(hf0.1.2 v hv').2 g hg] at this
      exact lt_irrefl _ this
    · rintro ⟨b1, b2, b3, -, b5, -⟩
      exact ⟨⟨b1, b5, b2⟩, b3⟩
  rw [← e]
  exact h

theorem unitProof_COR92 : UNIT_COR92 := by
  classical
  intro hC B W _ M _ _ cs hirr χ K π hπ m d hd hd2 hX hm hm1 inst
  -- a point of `X_K` that is positive at the other simple roots
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hω' : ∀ i j, Bf M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  let y : B →₀ ℝ := ∑ i, if i ∈ K then 0 else ω i
  have hy : ∀ j, Bf M (simpleRoot j) y = if j ∈ K then 0 else 1 := by
    intro j
    change Bf M (simpleRoot j) (∑ i, if i ∈ K then 0 else ω i) = _
    rw [map_sum, Finset.sum_eq_single j]
    · split_ifs with h
      · simp
      · rw [hω' j j, if_pos rfl]
    · intro i _ hi
      split_ifs with h
      · simp
      · rw [hω' i j, if_neg fun e => hi e.symm]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hexp : ∀ u v : B →₀ ℝ, Bf M u v = ∑ i, u i * Bf M (simpleRoot i) v := by
    intro u v
    have e : u = ∑ i, u i • simpleRoot i := by
      ext j
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp [simpleRoot]
      · intro i _ hi; simp [simpleRoot, Finsupp.single_eq_of_ne hi.symm]
      · simp
    conv_lhs => rw [e]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  set g := ρ cs m⁻¹ y with hgdef
  have hgF : g ∈ PRINTBR.fixSp cs π := (hX g).2 fun k hk => by rw [hgdef, rho_inv', hy, if_pos hk]
  have hval : ∀ β, Bf M β g = Bf M (ρ cs m β) y := fun β => by
    rw [← form_rho cs m β g, hgdef, rho_inv']
  have hset : Neg cs g = Inv cs m := by
    ext β
    refine and_congr_right fun hβ => ?_
    rw [hval]
    have hr := rho_roots cs m hβ.1
    constructor
    · intro hlt
      refine ⟨(F16.Glue.neg_mem_roots_iff cs _).2 hr, ?_⟩
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with a | a
      · exfalso
        rw [hexp] at hlt
        refine absurd hlt (not_lt.2 (Finset.sum_nonneg fun i _ => mul_nonneg (a i) ?_))
        rw [hy]; split_ifs <;> norm_num
      · exact fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)
    · intro hn
      have hterm : ∀ i ∈ (Finset.univ : Finset B), ρ cs m β i * Bf M (simpleRoot i) y ≤ 0 := fun i _ => by
        have h1 := hn.2 i
        rw [Finsupp.neg_apply] at h1
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
        rw [hy]; split_ifs <;> norm_num
      refine lt_of_le_of_ne (by rw [hexp]; exact Finset.sum_nonpos hterm) fun h0 => ?_
      rw [hexp] at h0
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 h0
      -- then `β ∈ Φ_π`, against the minimal length of `m`
      have hβπ : ∀ v ∈ PRINTBR.fixSp cs π, Bf M β v = 0 := by
        intro v hv
        rw [← form_rho cs m, hexp]
        refine Finset.sum_eq_zero fun i hi => ?_
        by_cases hk : i ∈ K
        · rw [(hX v).1 hv i hk, mul_zero]
        · have := hz i hi
          rw [hy, if_neg hk, mul_one] at this
          rw [this, zero_mul]
      obtain ⟨t, ht⟩ := exists_refl cs hβ.1
      have hpos := pos_of_len cs hβ ht m (hm _ ⟨t, fun v hv => by rw [mf, refl_apply cs ht, hβπ v hv]; simp, rfl⟩)
      have h1 := form_root cs hr
      have : ρ cs m β = 0 := by
        ext i
        have c1 := hpos i
        have c2 := hn.2 i
        rw [Finsupp.neg_apply] at c2
        exact le_antisymm (neg_nonneg.1 c2) c1
      rw [this] at h1
      simp at h1
  have hnegne : (Neg cs g).Nonempty := by
    rw [hset]
    -- a right descent of `m`
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hm1
    have h1 := F9.Glue.nonpos_of_length_gt cs m i hi
    have hs0 : IsNonneg (simpleRoot i : B →₀ ℝ) := fun j => by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num
    exact ⟨simpleRoot i, ⟨simple_roots cs i, hs0⟩, (F16.Glue.neg_mem_roots_iff cs _).2 (rho_roots cs m (simple_roots cs i)),
      fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (h1 j)⟩
  obtain ⟨f0, hf0⟩ := exists_facet cs χ π
  have hdc : d + PRINTBR.reflLen cs π = Fintype.card B := by rw [hd, add_comm]; exact carter cs π
  revert inst
  rw [← hset]
  intro inst
  have hw := unitProof_THM91 hC B W M cs hirr χ π hπ d hdc hd2 g hgF hnegne f0 hf0
  refine ⟨?_, _, hw⟩
  obtain ⟨-, -, h3, ⟨e⟩⟩ := unitProof_S91A B W M cs hirr χ π hπ d hdc hd2 g hgF hnegne f0 hf0.1.1 hf0.1.2 (facet_card cs χ hirr hπ hf0)
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  obtain ⟨t⟩ := (inferInstance : Nonempty (S9Top.R (Xi cs χ f0 g)))
  obtain ⟨-, σ, hσ, hz, h1⟩ := t.2
  obtain ⟨v, hv⟩ : σ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
  have hcx := (unitProof_S91A B W M cs hirr χ π hπ d hdc hd2 g hgF hnegne f0 hf0.1.1 hf0.1.2 (facet_card cs χ hirr hπ hf0)).1
  have hvX := hcx.2 σ hσ {v} (Finset.singleton_subset_iff.2 hv)
  let t0 : S9Top.R ((Xi cs χ f0 g).filter fun f => f.card ≤ d - 1) := ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, {v},
    Finset.mem_filter.2 ⟨hvX, by rw [Finset.card_singleton]; omega⟩, fun w hw => if_neg fun h => hw (by simp [h]), by simp⟩
  obtain ⟨-, τ, -, -, h2⟩ := (e.invFun t0).2
  rw [Finset.eq_empty_of_isEmpty τ, Finset.sum_empty] at h2
  exact zero_ne_one h2

end S9NC
