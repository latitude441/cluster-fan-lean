/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.Steps.P6h34t
import all Mathlib.GroupTheory.Perm.Cycle.Type
import all Mathlib.GroupTheory.Perm.Cycle.Factors
public import Library.Steps.P6sec3
public import Library.Steps.P6s1
public import Library.Steps.P6dihgen
public import Library.Base059.OppAux
public import Library.Steps.P6count
public import Library.Steps.Conj86full
public import Mathlib.RingTheory.Flat.Equalizer
public import Library.Base060.Main
public import Library.Steps.P6sec8
public import Library.Steps.P6pre
public import Library.Steps.P5p47full
public import Library.Base026.Main
public import Library.Base026.MainOpt
public import Library.Tools071.Main
public import Library.Steps.P6tab
public import Library.Steps.P6lxr
public import Library.Steps.P6rsf
public import Library.Steps.P6h34t
public import Library.Base062.Main
public import Library.Base048.RlApi
public import Library.Base048.Ncc
public import Library.Steps.P6bnd
public import Library.Steps.Vi96mod
public import Library.Steps.P6dom
public import Library.Base052.Shared
public import Library.Steps.Ncfull
public import Library.Steps.P6rho
public import Library.Steps.Vi96tr
public import Library.Steps.P6thmb
public import Library.Steps.P6kconj
public import Library.Steps.Haiminv
public import Library.Steps.Vi9lab
public import Library.Steps.Vi9trc
public import Library.Steps.Vi9kap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace REM6
open F1 F16 P6V Classical
attribute [local instance] F16.CPFVtx.linearOrder

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

def NotJoined (χ : Bicolouring cs) : Prop :=
  ∃ s ∈ facets (cpf cs χ), ∃ t ∈ facets (cpf cs χ), P6S1.joined χ s t ∧
    ¬ P6S1.joined χ (s.image (Fx χ Refl.SR)) (t.image (Fx χ Refl.S))

def AtMostOne (χ : Bicolouring cs) : Prop :=
  ∀ C ∈ clusters χ, ∀ D ∈ clusters χ, ∀ z₁ : W,
    (∀ z₂ z₂' : W, joinedAt χ C z₁ D z₂ → joinedAt χ C z₁ D z₂' → z₂ = z₂') ∧
    ∀ z₂ : W, joinedAt χ C z₁ D z₂ ↔ ∃ ρ : W, Partner χ C D ρ ∧ z₂ = z₁ * ρ

def BetaColumn (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
    (col χ a + 2 ≤ col χ b → ¬ SUP1.Terminal χ a) ∧
    (¬ SUP1.Terminal χ a →
      beta χ a b = if col χ a + 1 ≤ col χ b then F16.CoxeterMatrix.geometricForm M (lpt χ (Rphi χ a)) (lpt χ b)
        else F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b))

def FoldsAtWalls (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) : Prop :=
  ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ∀ r : B →₀ ℝ, IsWall χ C C' r →
    ∀ v v' : (B →₀ ℝ) → (B →₀ ℝ), (∀ e ∈ D, P6SEC3.IsG χ C e (v e)) → (∀ e ∈ D, P6SEC3.IsG χ C' e (v' e)) →
      (∀ e ∈ D, v' e = v e) ∨ (∀ e ∈ D, v' e = reflectIn M r (v e))

def FoldsIffPartners (χ : Bicolouring cs) : Prop :=
  ∀ D ∈ clusters χ, FoldsAtWalls χ D ↔ ∀ C ∈ clusters χ, ∃ ρ : W, Partner χ C D ρ
end
end REM6

namespace HXREM6Aux
open F1 F16 P6V Classical P6SEC3 REM6
open private column_data terminal_iff cluster_labels from Library.Steps.P6dom
attribute [local instance] F16.CPFVtx.linearOrder
set_option maxHeartbeats 1000000
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

theorem atMostOne (hirr : IsIrreducible M) : AtMostOne χ := by
  intro C hC D hD z
  refine ⟨fun _ _ => HXP6JUAux.joinedAt_unique hirr hC hD, fun z₂ => ⟨fun h => ⟨z⁻¹ * z₂, HXP6JUAux.joinedAt_iff_partner.mp h, by group⟩, ?_⟩⟩
  rintro ⟨ρ, h, rfl⟩
  exact (HXP6JUAux.joinedAt_mul_iff_partner z ρ).mpr h

theorem betaColumn (hirr : IsIrreducible M) : BetaColumn χ := by
  intro a ha b hb
  have hq := (column_data (χ := χ) hirr hb).1
  refine ⟨fun h hT => ?_, fun hT => ?_⟩
  · have := (terminal_iff hirr ha).mp hT
    omega
  · unfold beta
    by_cases h : col χ a + 2 ≤ col χ b
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h]
      by_cases h1 : col χ a + 1 ≤ col χ b
      · rw [ite_eq_left h1]
        have h2 := HXP6SEC3Aux.law1 (χ := χ) hirr ha hb hT
        have h3 : G (dvec χ a) (lpt χ b) = 0 := le_antisymm (h2.2 h1) (h2.1 (by omega))
        rw [HXP6SEC3Aux.d_diff hT, map_sub, LinearMap.sub_apply] at h3
        linarith
      · rw [ite_eq_right h1]

theorem foldsIff (hirr : IsIrreducible M) : FoldsIffPartners χ := by
  intro D hD
  have h := HXP6SEC3Aux.partners_folds (χ := χ) hirr
  exact ⟨fun _ C hC => (h.1 C hC D hD).exists, fun _ C hC C' hC' r hw => h.2.2 C hC C' hC' D hD r hw⟩

theorem exists_white (hirr : IsIrreducible M) (hr : 2 ≤ Fintype.card B) (χ : Bicolouring cs) :
    (∃ i, χ.colour i = false) ∧ (∃ i, χ.colour i = true) ∧ 3 ≤ χ.order := by
  obtain ⟨j, k, hjk⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card B by omega)
  obtain ⟨w⟩ := hirr.2.preconnected j k
  cases w with
  | nil => exact absurd rfl hjk
  | @cons _ p _ h _ =>
    have h3 := F59.OppAux.three_le_order χ h
    have hne := F16.Glue.colour_ne_of_adj χ h
    refine ⟨?_, ?_, h3⟩
    · cases hj : χ.colour j
      · exact ⟨j, hj⟩
      · exact ⟨p, by cases hp : χ.colour p <;> simp_all⟩
    · cases hj : χ.colour j
      · exact ⟨p, by cases hp : χ.colour p <;> simp_all⟩
      · exact ⟨j, hj⟩

theorem notJoined (hirr : IsIrreducible M) (hr : 2 ≤ Fintype.card B) : NotJoined χ := by
  obtain ⟨⟨i, hi⟩, -, h3⟩ := exists_white hirr hr χ
  have hF := HXP6SEC3Aux.first_cluster (χ := χ) hirr
  have hs : cfacet χ (first χ) (1 : W) ∈ facets (cpf cs χ) := P6DIHLINK.cfacet_mem_facets hF 1
  refine ⟨_, hs, _, hs, ?_, ?_⟩
  · intro vb hb0 va ha0
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb0
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha0
    have h1 := (HXP6SEC3Aux.trivial_partners (χ := χ) hirr).2.2.2 _ hF b hb a ha
    rw [F16.Glue.geometricRepresentation_one_apply] at h1
    change G (σ 1 (lpt χ b)) (σ 1 (lpt χ a)) = beta χ a b
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply, h1]
  · intro h
    have hm : (-simpleRoot i : V) ∈ first χ := by
      unfold first
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hi]⟩
    have hv : vtx χ (1 : W) (-simpleRoot i) ∈ cfacet χ (first χ) (1 : W) := Finset.mem_image_of_mem _ hm
    have hvv := (F16.cpf_face_subset_verts cs χ _ (Finset.mem_filter.mp hs).1) hv
    have h1 := h _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hv)
    have hL := F72.Rot.levelsL1_of cs hirr χ
    have hne : ∀ j, (-simpleRoot i : V) ≠ simpleRoot j := by
      intro j hj
      have := DFunLike.congr_fun hj j
      rw [Finsupp.neg_apply] at this
      by_cases hij : i = j
      · subst hij; norm_num [simpleRoot] at this
      · norm_num [simpleRoot, Finsupp.single_apply, hij] at this
    have hinj : ∀ j, (-simpleRoot i : V) = -simpleRoot j → i = j := by
      intro j hj
      by_contra hij
      have := DFunLike.congr_fun (neg_injective hj) j
      norm_num [simpleRoot, Finsupp.single_apply, hij] at this
    have hNT : ¬ SUP1.Terminal χ (-simpleRoot i) := by
      rintro (⟨j, -, hj⟩ | ⟨j, hj, hj'⟩)
      · exact hne j hj
      · rw [← hinj j hj'] at hj; rw [hi] at hj; exact absurd hj (by simp)
    have ha := cluster_labels hF hm
    have e1 : Fx χ Refl.S (vtx χ (1 : W) (-simpleRoot i)) = vtx χ (1 : W) (-simpleRoot i) := by
      change Sx χ _ = _
      rw [F44.sx_eq cs χ _ hvv]
      have hc : ∃ j, χ.colour j = false ∧ (vtx χ (1 : W) (-simpleRoot i)).root = -simpleRoot j := ⟨i, hi, rfl⟩
      rw [ite_eq_left hc]
      unfold Sphi
      rw [ite_eq_left hc]
    have e2 := (F44.rx_eq cs χ hL _ hvv).2
    have hc' : ¬ ∃ j, χ.colour j = true ∧ (vtx χ (1 : W) (-simpleRoot i)).root = -simpleRoot j := by
      rintro ⟨j, hj, hj'⟩
      rw [← hinj j hj', hi] at hj; exact absurd hj (by simp)
    rw [ite_eq_right hc'] at e2
    change G (SRx χ (vtx χ (1 : W) (-simpleRoot i))).pt (Fx χ Refl.S (vtx χ (1 : W) (-simpleRoot i))).pt =
      beta χ (Fx χ Refl.S (vtx χ (1 : W) (-simpleRoot i))).root (SRx χ (vtx χ (1 : W) (-simpleRoot i))).root at h1
    rw [e1] at h1
    -- the label of `SR` is `α_i`
    have e3 : Sphi χ (Rphi χ (-simpleRoot i)) = simpleRoot i := by
      have hb : (simpleRoot i : V) ∈ aPos cs := by
        have := HXP6SEC3Aux.last_mem (χ := χ) i
        simpa [last, hi] using this
      have hT : SUP1.Terminal χ (simpleRoot i) := Or.inl ⟨i, hi, rfl⟩
      have h7 : Sphi χ (Rphi χ (simpleRoot i)) = -simpleRoot i := by
        rw [HXP6SEC3Aux.R_T hT]
        unfold Sphi
        rw [ite_eq_left ⟨i, hi, rfl⟩]
      have h8 := F44.Bridge.srphi_srphi cs χ hb
      rwa [h7] at h8
    rw [e2] at h1
    change G (-(σ 1 (lpt χ (-simpleRoot i)))) (σ 1 (lpt χ (-simpleRoot i))) =
      beta χ (-simpleRoot i) (Sphi χ (Rphi χ (-simpleRoot i))) at h1
    have hb : (simpleRoot i : V) ∈ aPos cs := by
      have := HXP6SEC3Aux.last_mem (χ := χ) i
      simpa [last, hi] using this
    rw [e3, F16.Glue.geometricRepresentation_one_apply, HXP6SEC3Aux.beta_eq hirr ha hb,
      show (simpleRoot i : V) = -(-simpleRoot i) by simp, HXP6SEC3Aux.lpt_neg (-simpleRoot i)] at h1
    have h5 := (HXP6SEC3Aux.dvectors (χ := χ) hirr).1 _ ha hNT
    have h6 := h5.2.2.1
    rw [HXP6SEC3Aux.root_unit h5.1.1] at h6
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at h1 h6
    rw [h6] at h1
    norm_num at h1

end HXREM6Aux

namespace REM6
open F1 F16 F18 Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- `r` and `s` are the vertex permutations `R` and `S` of `X`. -/
def IsRS (Q : CoxFactor) (r s : Equiv.Perm (LTJ.Vt Q)) : Prop :=
  (∀ v, (r v).1 = Rx Q.chi v.1) ∧ ∀ v, (s v).1 = Sx Q.chi v.1

def Dihedral (Q : CoxFactor) : Prop :=
  (∃ r s, IsRS Q r s) ∧ ∀ r s, IsRS Q r s →
    r ^ (Q.chi.order + 2) = 1 ∧ (r * s) ^ 2 = 1 ∧ s ^ 2 = 1 ∧
    (∀ k : ℕ, orderOf (r ^ k) = (Q.chi.order + 2) / Nat.gcd (Q.chi.order + 2) k) ∧
    s ∉ Subgroup.zpowers r ∧ s * r ∉ Subgroup.zpowers r ∧
    s * r = r⁻¹ * s ∧
    (∀ k : ℤ, r ^ k * s * r ^ (-k) = r ^ (2 * k) * s ∧ (r ^ k * s * r ^ (-k) = s * r ↔ r ^ (2 * k + 1) = 1)) ∧
    (∀ g ∈ Subgroup.closure {r, s}, ∃ k : ℤ, g = r ^ k ∨
      (g = r ^ k * s ∧ ((∃ m : ℤ, g = r ^ m * s * r ^ (-m)) ∨ ∃ m : ℤ, g = r ^ m * (s * r) * r ^ (-m)))) ∧
    (Odd Q.chi.order → r ^ ((Q.chi.order + 1) / 2) * s * (r ^ ((Q.chi.order + 1) / 2))⁻¹ = s * r) ∧
    (Even Q.chi.order → (∀ k : ℤ, r ^ (2 * k + 1) ≠ 1) ∧ ∀ g ∈ Subgroup.closure {r, s}, g * s * g⁻¹ ≠ s * r)

def GroupCharacter (Q : CoxFactor) : Prop :=
  ∀ w : Q.G, (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = act Q.cs w v.1) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = act Q.cs w v.1) →
      (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
          (-1 : ℚ) ^ F48.reflLength Q.cs w * ((Q.chi.order : ℚ) + 1) ^ (Fintype.card Q.B - F48.reflLength Q.cs w)

def Determined (Q : CoxFactor) : Prop :=
  ∀ (u : Q.G) (k : ℕ),
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = (Rx Q.chi)^[k] (Sx Q.chi (act Q.cs u v.1))) ∧
    ∀ g g₀ : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = (Rx Q.chi)^[k] (Sx Q.chi (act Q.cs u v.1))) →
      (∀ v, (g₀ v).1 = Sx Q.chi (act Q.cs u v.1)) →
      (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ φ₀, LTJ.Induced Q g φ → LTJ.Induced Q g₀ φ₀ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
          (if Even k then 1 else (-1 : ℚ) ^ Fintype.card Q.B) * LinearMap.trace ℚ _ (φ₀ (Fintype.card Q.B))
end REM6

namespace HXREM6Aux
open F1 F16 F18 Classical REM6
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Grp
variable {G : Type*} [Group G] {r s : G}

theorem g_inv (hs : s ^ 2 = 1) : s⁻¹ = s := by rw [inv_eq_iff_mul_eq_one, ← pow_two, hs]
theorem g_conj (hs : s ^ 2 = 1) (hrs : (r * s) ^ 2 = 1) : s * r = r⁻¹ * s := by
  have h : r * s * (r * s) = 1 := by rw [← pow_two, hrs]
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc]
  calc r * s * r = (r * s * (r * s)) * s⁻¹ := by group
    _ = s := by rw [h, one_mul, g_inv hs]
theorem g_pow (hs : s ^ 2 = 1) (hrs : (r * s) ^ 2 = 1) (k : ℤ) : s * r ^ k = r ^ (-k) * s := by
  have h : s * r * s⁻¹ = r⁻¹ := by rw [g_conj hs hrs, mul_assoc, mul_inv_cancel, mul_one]
  have h2 : s * r ^ k * s⁻¹ = (r⁻¹) ^ k := by rw [← h, conj_zpow]
  rw [inv_zpow, ← zpow_neg] at h2
  rw [← h2]; group
theorem g_refl (hs : s ^ 2 = 1) (hrs : (r * s) ^ 2 = 1) (k : ℤ) : r ^ k * s * r ^ (-k) = r ^ (2 * k) * s := by
  rw [mul_assoc, g_pow hs hrs, neg_neg, ← mul_assoc, ← zpow_add]; congr 2; ring
theorem g_refl' (hs : s ^ 2 = 1) (hrs : (r * s) ^ 2 = 1) (k : ℤ) : r ^ k * (s * r) * r ^ (-k) = r ^ (2 * k - 1) * s := by
  rw [g_conj hs hrs]
  calc r ^ k * (r⁻¹ * s) * r ^ (-k) = r ^ (k - 1) * (s * r ^ (-k)) := by group
    _ = _ := by rw [g_pow hs hrs, ← mul_assoc, ← zpow_add]; congr 2; ring
theorem g_closure (hs : s ^ 2 = 1) (hrs : (r * s) ^ 2 = 1) {g : G} (hg : g ∈ Subgroup.closure {r, s}) :
    ∃ k : ℤ, g = r ^ k ∨ g = r ^ k * s := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, Or.inl (zpow_one _).symm⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨0, Or.inr (by simp)⟩
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl | rfl⟩ := hx <;> obtain ⟨b, rfl | rfl⟩ := hy
    · exact ⟨a + b, Or.inl (zpow_add _ _ _).symm⟩
    · exact ⟨a + b, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨a - b, Or.inr (by rw [mul_assoc, g_pow hs hrs, ← mul_assoc, ← zpow_add, sub_eq_add_neg])⟩
    · refine ⟨a - b, Or.inl ?_⟩
      calc r ^ a * s * (r ^ b * s) = r ^ a * (s * r ^ b) * s := by group
        _ = r ^ a * r ^ (-b) * (s * s) := by rw [g_pow hs hrs]; group
        _ = _ := by rw [← pow_two, hs, mul_one, ← zpow_add, sub_eq_add_neg]
  | inv x _ hx =>
    obtain ⟨a, rfl | rfl⟩ := hx
    · exact ⟨-a, Or.inl (zpow_neg _ _).symm⟩
    · refine ⟨a, Or.inr ?_⟩
      rw [mul_inv_rev, g_inv hs, ← zpow_neg, g_pow hs hrs, neg_neg]
end Grp

variable (Q : CoxFactor)

theorem isRS_exists : ∃ r s, IsRS Q r s := by
  obtain ⟨r, hr⟩ := RT.perm_of (F52.Shared.rx_isSimpAut Q)
  obtain ⟨s, hs⟩ := RT.perm_of (F52.Shared.fx_isSimpAut Q Refl.S)
  exact ⟨r, s, hr, hs⟩

variable {Q}
theorem rpow_val {r s : Equiv.Perm (LTJ.Vt Q)} (h : IsRS Q r s) (k : ℕ) (v : LTJ.Vt Q) :
    ((r ^ k) v).1 = (Rx Q.chi)^[k] v.1 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, h.1]; rfl

theorem pt_ne {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : v.pt ≠ 0 := by
  obtain ⟨ha, u, hu⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv
  intro h0
  have h1 : xv Q.chi v.root = 0 := by
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs u
    rw [map_zero, ← h0]; exact hu.symm
  have h2 := F44.Bridge.xv_sub Q.cs Q.chi v.root
  rw [h1, map_zero, sub_zero] at h2
  have h3 := HXP6SEC3Aux.root_unit (HXP6SEC3Aux.label_root ha)
  rw [← h2] at h3
  simp at h3

theorem r_order {r s : Equiv.Perm (LTJ.Vt Q)} (h : IsRS Q r s) : orderOf r = Q.chi.order + 2 := by
  have hp : r ^ (Q.chi.order + 2) = 1 := by
    ext1 v; apply Subtype.ext
    rw [rpow_val h]; exact F52.Shared.rx_period Q v.2
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hp) ?_
  set d := orderOf r with hd
  obtain ⟨i⟩ := Q.irr.2.nonempty
  obtain ⟨v0, hv0, -⟩ := F52.Shared.exists_vert_root Q (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i)
  let v : LTJ.Vt Q := ⟨v0, hv0⟩
  have h1 : (Rx Q.chi)^[d] v0 = v0 := by
    have := congrArg Subtype.val (Equiv.Perm.ext_iff.mp (pow_orderOf_eq_one r) v)
    rw [rpow_val h] at this; exact this
  have h2 : (Rphi Q.chi)^[d] v0.root = v0.root := by
    rw [← F52.Shared.rx_iter_root, h1]
  have h3 := (F47.OrdApi.rot_order_gamma Q.cs Q.chi (F52.Shared.l1_47 Q)).2 d _ (F52.Shared.root_mem_aPos Q hv0) h2
  by_contra h4
  obtain ⟨c, hc⟩ := h3
  have hodd : Odd c := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨e, rfl⟩
    exact h4 ⟨e, by nlinarith⟩
  have heven : Even Q.chi.order := by
    have : Even ((Q.chi.order + 2) * c) := ⟨d, by omega⟩
    rcases Nat.even_mul.mp this with h | h
    · exact (Nat.even_add.mp h).mpr (by decide)
    · exact absurd hodd (Nat.not_odd_iff_even.mpr h)
  obtain ⟨e, rfl⟩ := hodd
  obtain ⟨q, hq⟩ := heven
  have h5 : d = (Q.chi.order + 2) / 2 + (Q.chi.order + 2) * e := by
    have : (Q.chi.order + 2) / 2 = q + 1 := by omega
    rw [this]
    have h6 : (Q.chi.order + 2) * (2 * e + 1) = 2 * ((Q.chi.order + 2) * e) + (Q.chi.order + 2) := by ring
    omega
  have h7 : r ^ ((Q.chi.order + 2) / 2) = 1 := by
    have := pow_orderOf_eq_one r
    rw [← hd, h5, pow_add, pow_mul, hp, one_pow, mul_one] at this
    exact this
  have h8 := congrArg Subtype.val (Equiv.Perm.ext_iff.mp h7 v)
  rw [rpow_val h, F47.OptApi.half_cpf Q.cs Q.irr Q.chi (F52.Shared.l1_47 Q) ⟨q, hq⟩ _ hv0] at h8
  have h9 : -v0.pt = v0.pt := congrArg CPFVtx.pt h8
  exact pt_ne hv0 (self_eq_neg.mp h9.symm)

theorem dihedral : Dihedral Q := by
  refine ⟨isRS_exists Q, fun r s h => ?_⟩
  have ho := r_order h
  have hr : r ^ (Q.chi.order + 2) = 1 := ho ▸ pow_orderOf_eq_one r
  have hs : s ^ 2 = 1 := by
    ext1 v; apply Subtype.ext
    rw [pow_two, Equiv.Perm.mul_apply, h.2, h.2]
    exact F52.Shared.sx_sx Q v.2
  have hrs : (r * s) ^ 2 = 1 := by
    have h1 : r * s * r = s := by
      ext1 v; apply Subtype.ext
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h.1, h.2, h.1, h.2]
      exact F52.Shared.rx_sx_rx Q v.2
    calc (r * s) ^ 2 = r * s * r * s := by rw [pow_two, ← mul_assoc]
      _ = 1 := by rw [h1, ← pow_two, hs]
  have hdvd : ∀ k : ℤ, r ^ k = 1 → ((Q.chi.order + 2 : ℕ) : ℤ) ∣ k := fun k hk => by
    rw [← ho]; exact orderOf_dvd_iff_zpow_eq_one.mpr hk
  have hpos : 0 < Q.chi.order := orderOf_pos _
  have hns : ∀ k : ℤ, s ≠ r ^ k := by
    intro k hk
    have h1 := g_conj hs hrs
    have h2 : r * r = 1 := by
      have h3 : s * r = r * s := by rw [hk]; group
      rw [h3] at h1
      have h4 : r = r⁻¹ := mul_right_cancel h1
      rw [mul_eq_one_iff_eq_inv]; exact h4
    have := hdvd 2 (by rw [zpow_ofNat, pow_two, h2])
    have := Int.le_of_dvd (by norm_num) this
    push_cast at this; omega
  have heq : ∀ k : ℤ, r ^ k * s * r ^ (-k) = s * r ↔ r ^ (2 * k + 1) = 1 := by
    intro k
    rw [g_refl hs hrs, g_conj hs hrs, mul_left_inj, ← mul_inv_eq_one, inv_inv, zpow_add_one]
  refine ⟨hr, hrs, hs, ?_, ?_, ?_, g_conj hs hrs, fun k => ⟨g_refl hs hrs k, heq k⟩, ?_, ?_, ?_⟩
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [orderOf_pow' _ hk.ne', ho]
  · rintro ⟨k, hk⟩; exact hns k hk.symm
  · rintro ⟨k, hk⟩
    refine hns (k - 1) ?_
    rw [zpow_sub_one]; simp only at hk; rw [hk]; group
  · intro g hg
    obtain ⟨k, rfl | rfl⟩ := g_closure hs hrs hg
    · exact ⟨k, Or.inl rfl⟩
    · refine ⟨k, Or.inr ⟨rfl, ?_⟩⟩
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact Or.inl ⟨m, by rw [g_refl hs hrs, two_mul]⟩
      · exact Or.inr ⟨m + 1, by rw [g_refl' hs hrs]; congr 2; ring⟩
  · rintro ⟨m, hm⟩
    have h1 := (heq ((Q.chi.order + 1) / 2 : ℕ)).mpr (by
      rw [show (2 * (((Q.chi.order + 1) / 2 : ℕ) : ℤ) + 1) = ((Q.chi.order + 2 : ℕ) : ℤ) by omega, zpow_natCast, hr])
    rwa [zpow_neg, zpow_natCast] at h1
  · rintro ⟨m, hm⟩
    have hne : ∀ k : ℤ, r ^ (2 * k + 1) ≠ 1 := by
      intro k hk
      obtain ⟨c, hc⟩ := hdvd _ hk
      rw [hm] at hc; push_cast at hc
      have : 2 * k + 1 = 2 * ((m + 1) * c) := by rw [hc]; ring
      omega
    refine ⟨hne, fun g hg => ?_⟩
    obtain ⟨k, rfl | rfl⟩ := g_closure hs hrs hg
    · intro h1
      rw [← zpow_neg, heq] at h1
      exact hne k h1
    · intro h1
      apply hne k
      rw [← heq, ← h1, mul_inv_rev, g_inv hs, zpow_neg]
      calc r ^ k * s * (r ^ k)⁻¹ = r ^ k * (s * s) * s * (r ^ k)⁻¹ := by rw [← pow_two, hs, mul_one]
        _ = _ := by group

theorem eigD_one (w : Q.G) : RT.eigD Q.cs w 1 = Fintype.card Q.B - F48.reflLength Q.cs w := by
  have h := F48.RlApi.reflLength_add_finrank_ker Q.cs w
  have h1 : RT.eigD Q.cs w 1 =
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id)) := by
    unfold RT.eigD
    rw [Module.End.eigenspace_def]
    have e : LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w) - algebraMap ℂ _ (1 : ℂ) =
        LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id) := by
      rw [LinearMap.baseChange_sub, LinearMap.baseChange_id, map_one]; rfl
    first
      | rw [e]
      | (rw [show LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w) - (1 : ℂ) • 1 =
          LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id) by
            rw [LinearMap.baseChange_sub, LinearMap.baseChange_id, one_smul]; rfl])
    have e2 := (LinearMap.tensorKerEquiv ℂ ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id)).finrank_eq
    have : Module.Free ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id)) :=
      Module.Free.of_divisionRing ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id))
    rw [Module.finrank_baseChange] at e2
    exact e2.symm
  rw [h1]; omega

theorem groupCharacter : GroupCharacter Q := by
  intro w
  obtain ⟨h1, h2⟩ := C86.unit_CONJ86FULL Q 0 w 1 (by simp)
  refine ⟨h1, fun g hg => ⟨(h2 g hg).1, fun φ hφ => ?_⟩⟩
  rw [(h2 g hg).2 φ hφ, eigD_one]
  have h := F48.RlApi.reflLength_add_finrank_ker Q.cs w
  have hle : F48.reflLength Q.cs w ≤ Fintype.card Q.B := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  rw [hm, Nat.add_sub_cancel_left, show (-(Q.chi.order : ℚ) - 1) = (-1) * ((Q.chi.order : ℚ) + 1) by ring, mul_pow, pow_add]
  have : ((-1 : ℚ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc _ = (-1 : ℚ) ^ F48.reflLength Q.cs w * (((-1 : ℚ) ^ m) * (-1) ^ m) * ((Q.chi.order : ℚ) + 1) ^ m := by ring
    _ = _ := by rw [this, mul_one]

theorem determined (hn : 2 ≤ Fintype.card Q.B) : Determined Q := by
  intro u k
  have aS := F52.Shared.isSimpAut_comp _ (F52.Shared.fx_isSimpAut Q Refl.S) (F52.Shared.act_isSimpAut Q u)
  have aSR := F52.Shared.isSimpAut_comp _ (F52.Shared.fx_isSimpAut Q Refl.SR) (F52.Shared.act_isSimpAut Q u)
  have aT := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) aS
  refine ⟨RT.perm_of aT, fun g g₀ hg hg₀ => ⟨RT.induced_of aT hg, fun φ φ₀ hφ hφ₀ => ?_⟩⟩
  obtain ⟨r, s, hrs⟩ := isRS_exists Q
  obtain ⟨w, hw⟩ := RT.perm_of (F52.Shared.act_isSimpAut Q u)
  obtain ⟨hr1, hr2, hs2, -⟩ := (dihedral (Q := Q)).2 r s hrs
  have hrw : r * w = w * r := by
    ext1 v; apply Subtype.ext
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrs.1, hw, hw, hrs.1]
    exact F52.Shared.rx_act Q u v.2
  have eg : g = r ^ k * (s * w) := by
    ext1 v; apply Subtype.ext
    rw [hg, Equiv.Perm.mul_apply, rpow_val hrs, Equiv.Perm.mul_apply, hrs.2, hw]
  have eg₀ : g₀ = s * w := by
    ext1 v; apply Subtype.ext
    rw [hg₀, Equiv.Perm.mul_apply, hrs.2, hw]
  have hcw : ∀ m : ℤ, w * r ^ m = r ^ m * w := fun m => ((show Commute r w from hrw).zpow_left m).eq.symm
  have hmv : ∀ m : ℤ, s * w * r ^ m = r ^ (-m) * (s * w) := fun m => by
    rw [mul_assoc, hcw, ← mul_assoc, g_pow hs2 hr2, mul_assoc]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [ite_eq_left (show Even k from ⟨m, hm⟩), one_mul]
    refine (RT.trace_conj aS (F52.Shared.rx_iter_isSimpAut Q m) aT hg₀ (rpow_val hrs m) hg ?_ φ₀ φ hφ₀ hφ).symm
    intro v
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
    refine congrArg (fun p : Equiv.Perm (LTJ.Vt Q) => p v) ?_
    rw [eg, eg₀, mul_assoc, ← zpow_natCast r m, hmv, ← zpow_natCast r k]
    simp only [← mul_assoc]
    rw [← zpow_add, hm]
    congr 2; push_cast; ring
  · rw [ite_eq_right (show ¬ Even k by rw [hm]; exact Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
    obtain ⟨g₁, hg₁⟩ := RT.perm_of aSR
    have eg₁ : g₁ = r ^ (-1 : ℤ) * (s * w) := by
      ext1 v; apply Subtype.ext
      rw [zpow_neg_one, ← mul_assoc, ← g_conj hs2 hr2, hg₁, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrs.2, hrs.1, hw]
      rfl
    have hC := (P6COUNT.unitProof_P6COUNT.2 Q u hn).2 g₀ g₁ hg₀ hg₁
    obtain ⟨φ₁, hφ₁⟩ := hC.2.1
    rw [hC.2.2 φ₀ φ₁ hφ₀ hφ₁, ← mul_assoc, ← mul_pow]
    norm_num
    refine (RT.trace_conj aSR (F52.Shared.rx_iter_isSimpAut Q (m + 1)) aT hg₁ (rpow_val hrs (m + 1)) hg ?_ φ₁ φ hφ₁ hφ).symm
    intro v
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
    refine congrArg (fun p : Equiv.Perm (LTJ.Vt Q) => p v) ?_
    rw [eg, eg₁, mul_assoc, ← zpow_natCast r (m + 1), hmv, ← zpow_natCast r k]
    simp only [← mul_assoc]
    rw [← zpow_add, ← zpow_add, hm]
    congr 2; push_cast; ring
end HXREM6Aux

namespace REM6
open F1 F16 P6V Classical
attribute [local instance] F16.CPFVtx.linearOrder

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The sign of the map `s` on the labels of `C`, listed in the order of the labels and in the order of the vertices. -/
noncomputable def mapSign (s : (B →₀ ℝ) → CPFVtx B) (C : Finset (B →₀ ℝ)) : ℤ :=
  (-1) ^ ((C ×ˢ C).filter (fun p => @LT.lt (B →₀ ℝ) (rootOrder B).toLT p.1 p.2 ∧ s p.2 < s p.1)).card

def LinkSection (χ : Bicolouring cs) : Prop :=
  (∀ T ∈ cpf cs χ, T.image CPFVtx.root ∈ gammaC χ) ∧
  (∀ a ∈ aPos cs, ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, a ∈ C → a ∈ C' →
    Relation.ReflTransGen (fun E E' : Finset (B →₀ ℝ) => E ∈ clusters χ ∧ E' ∈ clusters χ ∧
      (E ∩ E').card + 1 = Fintype.card B ∧ a ∈ E ∩ E') C C') ∧
  ∀ D ∈ clusters χ, ∀ z : W,
    (∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ∀ r, IsWall χ C C' r → ∀ ρ ρ' : W, Partner χ C D ρ → Partner χ C' D ρ' →
      ∃ t : W, IsRootReflection cs r t ∧ (ρ'⁻¹ = ρ⁻¹ ∨ ρ'⁻¹ = ρ⁻¹ * t) ∧
        ∀ a ∈ C ∩ C', CoxeterSystem.geometricRepresentation cs t (lpt χ a) = lpt χ a) ∧
    ∃ s : (B →₀ ℝ) → CPFVtx B,
      (∀ a, (s a).root = a) ∧
      (∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ a ∈ C, s a = vtx χ (z * ρ⁻¹) a) ∧
      (∀ E ∈ gammaC χ, E.image s ∈ cpf cs χ) ∧
      (∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → C.image s = cfacet χ C (z * ρ⁻¹) ∧ C.image s ∈ facets (cpf cs χ)) ∧
      ∀ (o : Finset (B →₀ ℝ) → ℤ) (T : Finset (CPFVtx B)),
        LKc χ o D z T = ∑ C ∈ clusters χ, if C.image s = T then o C * mapSign s C else 0
end
end REM6

namespace HXREM6Aux
open F1 F16 P6V Classical P6SEC3 REM6
open private column_data terminal_iff cluster_labels extend_face from Library.Steps.P6dom
attribute [local instance] F16.CPFVtx.linearOrder
set_option maxHeartbeats 1000000
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

/-- One step in the star of the label `a`. -/
def Star (χ : Bicolouring cs) (a : V) (E E' : Finset V) : Prop :=
  E ∈ clusters χ ∧ E' ∈ clusters χ ∧ (E ∩ E').card + 1 = Fintype.card B ∧ a ∈ E ∩ E'

theorem star_neg (i : B) {C C' : Finset V} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ)
    (h : -simpleRoot i ∈ C) (h' : -simpleRoot i ∈ C') : Relation.ReflTransGen (Star χ (-simpleRoot i)) C C' := by
  obtain ⟨g1, c1⟩ := P6DIHLINK.cluster_iff.mp hC
  obtain ⟨g2, c2⟩ := P6DIHLINK.cluster_iff.mp hC'
  refine F60.Gamma.link_pkg cs χ i _ ?_
  intro B' W' _ _ _ M' cs' χ' e he hr hcard hlink
  obtain ⟨E, hE, rfl⟩ := (hlink _).mp ⟨g1, h⟩
  obtain ⟨E', hE', rfl⟩ := (hlink _).mp ⟨g2, h'⟩
  have hc : ∀ T : Finset (B' →₀ ℝ), (insert (-simpleRoot i) (T.image (Finsupp.mapDomain e))).card = T.card + 1 :=
    F60.Gamma.insert_neg_card e he i hr
  rw [hc] at c1 c2
  refine Relation.ReflTransGen.lift (fun T : Finset (B' →₀ ℝ) => insert (-simpleRoot i) (T.image (Finsupp.mapDomain e))) ?_ _ _
    (F60.Sconn.gamma_strongConn cs' χ' E hE E' hE' (by omega) (by omega))
  rintro T T' ⟨hT, hT', n1, n2, n3⟩
  refine ⟨P6DIHLINK.cluster_iff.mpr ⟨((hlink _).mpr ⟨T, hT, rfl⟩).1, by rw [hc]; omega⟩,
    P6DIHLINK.cluster_iff.mpr ⟨((hlink _).mpr ⟨T', hT', rfl⟩).1, by rw [hc]; omega⟩, ?_, by simp⟩
  rw [← Finset.insert_inter_distrib, ← Finset.image_inter _ _ (F60.Gamma.mapDomain_inj_real e he), hc]
  omega

theorem star_connected {a : V} (ha : a ∈ aPos cs) {C C' : Finset V} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ)
    (h : a ∈ C) (h' : a ∈ C') : Relation.ReflTransGen (Star χ a) C C' := by
  obtain ⟨k, i, hi⟩ := (F49.rot_neg cs χ).1 a ha
  obtain ⟨k', hk⟩ := F60.Gamma.exists_inv_iter cs χ k
  have hb : ∀ {E : Finset V}, E ∈ clusters χ → (E.image (Rphi χ)^[k]).image (Rphi χ)^[k'] = E := by
    intro E hE
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := E)]
    exact Finset.image_congr fun x hx => (hk x (cluster_labels hE hx)).1
  have hr : ∀ (m : ℕ) {E : Finset V}, E ∈ clusters χ → E.image (Rphi χ)^[m] ∈ clusters χ := by
    intro m E hE
    obtain ⟨g, c⟩ := P6DIHLINK.cluster_iff.mp hE
    have := F60.Gamma.rot_face cs χ m g
    exact P6DIHLINK.cluster_iff.mpr ⟨this.1, this.2.trans c⟩
  have hs := star_neg i (hr k hC) (hr k hC') (hi ▸ Finset.mem_image_of_mem _ h) (hi ▸ Finset.mem_image_of_mem _ h')
  rw [← hb hC, ← hb hC']
  refine Relation.ReflTransGen.lift (fun T : Finset V => T.image (Rphi χ)^[k']) ?_ _ _ hs
  rintro T T' ⟨h1, h2, h3, h4⟩
  obtain ⟨g1, c1⟩ := P6DIHLINK.cluster_iff.mp h1
  obtain ⟨g2, c2⟩ := P6DIHLINK.cluster_iff.mp h2
  have hadj := F60.Sconn.adj_image cs χ k' (g := T) (g' := T') ⟨g1, g2, c1, c2, h3⟩
  refine ⟨hr k' h1, hr k' h2, hadj.2.2.2.2, ?_⟩
  have e1 : (Rphi χ)^[k'] (-simpleRoot i) = a := by rw [← hi]; exact (hk a ha).1
  rw [← e1]
  exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp h4).1,
    Finset.mem_image_of_mem _ (Finset.mem_inter.mp h4).2⟩

/-- The point `ρ(C,D)⁻¹ l_a` does not depend on the cluster `C` that contains `a`. -/
theorem sheet_free (hirr : IsIrreducible M) {D C C' : Finset V} (hD : D ∈ clusters χ) {ρ ρ' : W}
    (h : Partner χ C D ρ) (h' : Partner χ C' D ρ') {a : V} (ha : a ∈ C) (ha' : a ∈ C') :
    σ ρ⁻¹ (lpt χ a) = σ ρ'⁻¹ (lpt χ a) := by
  refine HXP6S3Aux.eq_of_cluster_pairings hirr hD fun e he => ?_
  rw [F16.Glue.geometricForm_comm _ (lpt χ e), F16.Glue.geometricForm_comm _ (lpt χ e), HXP6SEC3Aux.adjoint,
    HXP6SEC3Aux.adjoint, F16.Glue.geometricForm_comm _ (lpt χ a), F16.Glue.geometricForm_comm _ (lpt χ a), h a ha e he,
    h' a ha' e he]

theorem linkSection (hirr : IsIrreducible M) : LinkSection χ := by
  have hP := HXP6SEC3Aux.partners_folds (χ := χ) hirr
  refine ⟨?_, fun a ha C hC C' hC' h h' => star_connected ha hC hC' h h', fun D hD z => ⟨?_, ?_⟩⟩
  · intro T hT
    obtain ⟨C, hC, w, rfl⟩ := P6DIHLINK.cpf_iff.mp hT
    rwa [P6DIHLINK.cfacet_root]
  · intro C hC C' hC' r hw ρ ρ' h h'
    obtain ⟨t, ht⟩ : ∃ t, IsRootReflection cs r t := by
      obtain ⟨w, i, e⟩ := hw.2.2.1.1
      exact ⟨_, w, i, e, rfl⟩
    have hts : t * t = 1 := by
      obtain ⟨w, i, -, rfl⟩ := ht
      simp [mul_assoc]
    have huniq : ∀ t', IsRootReflection cs r t' → t' = t := fun t' h1 => by
      rw [F73.RootApi.rootRefl_eq_of_isRootReflection cs h1, F73.RootApi.rootRefl_eq_of_isRootReflection cs ht]
    refine ⟨t, ht, ?_, ?_⟩
    · rcases HXP6S3Aux.partners_across_wall hirr hC hD hw h h' with e | e
      · exact Or.inl (by rw [e])
      · right
        have e2 := huniq _ e
        have : ρ' = t * ρ := by rw [← e2]; group
        rw [this, mul_inv_rev, inv_eq_of_mul_eq_one_right hts]
    · intro a ha
      obtain ⟨w, i, e, rfl⟩ := ht
      rw [F16.Glue.geometricRepresentation_conj_apply, e, F16.Glue.geometricForm_comm r, hw.2.2.2 a ha]
      simp
  · choose! ρ hρ using fun C (hC : C ∈ clusters χ) => (hP.1 C hC D hD).exists
    let s : V → CPFVtx B := fun a => if h : ∃ C ∈ clusters χ, a ∈ C then vtx χ (z * (ρ h.choose)⁻¹) a else ⟨a, 0⟩
    have hroot : ∀ a, (s a).root = a := by
      intro a
      by_cases h : ∃ C ∈ clusters χ, a ∈ C
      · simp only [s, dite_eq_left h]; rfl
      · simp only [s, dite_eq_right h]
    have hs : ∀ C ∈ clusters χ, ∀ ρ' : W, Partner χ C D ρ' → ∀ a ∈ C, s a = vtx χ (z * ρ'⁻¹) a := by
      intro C hC ρ' h' a ha
      have h : ∃ C ∈ clusters χ, a ∈ C := ⟨C, hC, ha⟩
      simp only [s, dite_eq_left h]
      have := sheet_free hirr hD (hρ _ h.choose_spec.1) h' h.choose_spec.2 ha
      unfold vtx
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, this]
    have him : ∀ C ∈ clusters χ, ∀ E ⊆ C, E.image s = cfacet χ E (z * (ρ C)⁻¹) := fun C hC E hE =>
      Finset.image_congr fun a ha => hs C hC _ (hρ C hC) a (hE ha)
    have hfull : ∀ C ∈ clusters χ, ∀ ρ' : W, Partner χ C D ρ' → C.image s = cfacet χ C (z * ρ'⁻¹) :=
      fun C hC ρ' h' => Finset.image_congr fun a ha => hs C hC _ h' a ha
    refine ⟨s, hroot, hs, ?_, fun C hC ρ' h' => ⟨hfull C hC ρ' h', by
      rw [hfull C hC ρ' h']; exact P6DIHLINK.cfacet_mem_facets hC _⟩, ?_⟩
    · intro E hE
      obtain ⟨C, hC, hEC⟩ := extend_face hE
      rw [him C hC E hEC]
      exact P6DIHLINK.cpf_iff.mpr ⟨E, hE, _, rfl⟩
    · intro o T
      unfold LKc
      refine Finset.sum_congr rfl fun C hC => ?_
      have hf : ∀ (i : Fintype W) , (@Finset.univ W i).filter (fun ρ' => Partner χ C D ρ') = {ρ C} := by
        intro i
        ext ρ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => (hP.1 C hC D hD).unique h (hρ C hC), fun h => h ▸ hρ C hC⟩
      rw [hf, Finset.sum_singleton, hfull C hC _ (hρ C hC)]
      refine if_congr Iff.rfl ?_ rfl
      congr 1
      unfold osign mapSign
      congr 2
      refine Finset.filter_congr fun p hp => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      rw [hs C hC _ (hρ C hC) _ h1, hs C hC _ (hρ C hC) _ h2]
end HXREM6Aux

namespace REM6
open F1 F16 P6V Classical

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `P[p, q) = c_p c_{p+1} ⋯ c_{q-1}`, with `c_m = c_w` for `m` even and `c_m = c_b` for `m` odd. -/
noncomputable def Pfx (χ : Bicolouring cs) (p q : ℕ) : W :=
  ((List.range' p (q - p)).map (fun m => χ.prod (decide (m % 2 = 1)))).prod

def LabelVectors (χ : Bicolouring cs) : Prop :=
  (∀ a : B →₀ ℝ, xv χ a = CoxeterSystem.geometricRepresentation cs (χ.prod false) (lpt χ a) ∧
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (lpt χ a) -
      CoxeterSystem.geometricRepresentation cs (χ.prod true) (lpt χ a) = a ∧
    lpt χ a - CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lpt χ a) =
      CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ∧
  Function.Injective (lpt χ) ∧
  Function.Bijective (fun x : B →₀ ℝ => x - CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) x)

def Columns (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i) ∧
  2 * (aPos cs).card = Fintype.card B * (χ.order + 2) ∧
  2 * (positiveRoots cs).ncard = Fintype.card B * χ.order ∧
  (∀ a ∈ aPos cs, (1 ≤ col χ a ∧ col χ a ≤ χ.order) ↔ a ∈ positiveRoots cs) ∧
  ∃ ω : B → B →₀ ℝ,
    (∀ j k, F16.CoxeterMatrix.geometricForm M (ω j) (simpleRoot k) = if k = j then 1 / 2 else 0) ∧
    ∀ a ∈ aPos cs, ∃ i : B, χ.colour i = decide (col χ a % 2 = 1) ∧
      lpt χ a = CoxeterSystem.geometricRepresentation cs (Pfx χ 0 (col χ a)) (ω i) ∧
      CoxeterSystem.geometricRepresentation cs (Pfx χ 0 (col χ a + 1)) (ω i) =
        CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lpt χ a) ∧
      CoxeterSystem.geometricRepresentation cs (Pfx χ 0 (col χ a + 2)) (ω i) =
        CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lpt χ a)

def Window (χ : Bicolouring cs) : Prop :=
  (∀ p : ℕ, Pfx χ p (p + χ.order) = longest cs Set.univ) ∧
  (∀ p q : ℕ, p ≤ q → q ≤ p + χ.order →
    cs.length (Pfx χ p q) = ∑ m ∈ Finset.Ico p q, (Finset.univ.filter fun i => χ.colour i = decide (m % 2 = 1)).card) ∧
  ∀ m : ℕ, longest cs Set.univ * χ.prod (decide (m % 2 = 1)) * longest cs Set.univ = χ.prod (decide ((m + χ.order) % 2 = 1))

def Arrows (χ : Bicolouring cs) : Prop :=
  ∀ ν L, P6SEC8.LabelOrder χ ν L →
    (∀ C C' x x', P6SEC8.Adj χ C C' x x' → P6SEC8.Before L x x' →
      ∃ r ∈ positiveRoots cs, IsWall χ C C' r ∧
        0 < F16.CoxeterMatrix.geometricForm M r (lpt χ x) ∧ F16.CoxeterMatrix.geometricForm M r (lpt χ x') < 0 ∧
        P6SEC8.gv χ C' x = reflectIn M r (lpt χ x) ∧ P6SEC8.gv χ C' x ≠ lpt χ x ∧ col χ x + 2 ≤ col χ x' ∧
        ∑ i, P6SEC8.pp χ C' i < ∑ i, P6SEC8.pp χ C i) ∧
    (∀ C C', P6SEC8.Le χ L C C' → P6SEC8.Le χ L C' C → C = C') ∧
    ∀ C ∈ clusters χ, ∀ b ∈ C, b ∉ P6SEC8.Om χ L C →
      ∃ E x r, P6SEC8.Adj χ E C x b ∧ P6SEC8.Before L x b ∧ r ∈ positiveRoots cs ∧ IsWall χ C E r ∧
        F16.CoxeterMatrix.geometricForm M r (lpt χ b) < 0
end
end REM6

namespace HXREM6Aux
open F1 F16 P6V Classical P6SEC3 REM6
open private fw_pairing col_spec position_of_label from Library.Steps.P6pre
set_option maxHeartbeats 1000000
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

theorem prod_sq (b : Bool) : χ.prod b * χ.prod b = 1 := F44.Bridge.prod_mul_self cs χ b

theorem labelVectors : LabelVectors χ := by
  have h0 : ∀ a, σ (χ.prod false) (lpt χ a) = xv χ a := fun a => by
    rw [lpt, ← F16.Glue.geometricRepresentation_mul_apply, prod_sq, F16.Glue.geometricRepresentation_one_apply]
  have h1 : ∀ a, xv χ a - σ (χ.prod true * χ.prod false) (xv χ a) = a := F44.Bridge.xv_sub cs χ
  have h2 : ∀ x, σ (χ.prod false) (x - σ (χ.prod true * χ.prod false) x) = σ (χ.prod false) x -
      σ (χ.prod false * χ.prod true) (σ (χ.prod false) x) := fun x => by
    rw [map_sub, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc]
  refine ⟨fun a => ⟨(h0 a).symm, ?_, ?_⟩, fun a b h => ?_, ?_⟩
  · have := h1 a
    rwa [F16.Glue.geometricRepresentation_mul_apply, ← lpt, ← h0 a] at this
  · conv_rhs => rw [← h1 a]
    rw [h2]; rfl
  · have h3 := congrArg (σ (χ.prod false)) h
    rw [h0, h0] at h3
    rw [← h1 a, ← h1 b, h3]
  · have hb := (F16.one_sub_cox_bijective cs χ).1
    have hs : Function.Bijective (σ (χ.prod false)) := by
      refine ⟨F16.Glue.geometricRepresentation_apply_injective cs _, fun y => ⟨σ (χ.prod false) y, ?_⟩⟩
      rw [← F16.Glue.geometricRepresentation_mul_apply, prod_sq, F16.Glue.geometricRepresentation_one_apply]
    have e : (fun x : V => x - σ (χ.prod false * χ.prod true) x) =
        σ (χ.prod false) ∘ (fun x => x - σ (χ.prod true * χ.prod false) x) ∘ σ (χ.prod false) := by
      funext x
      simp only [Function.comp_apply]
      rw [h2, ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false) (χ.prod false), prod_sq,
        F16.Glue.geometricRepresentation_one_apply]
    rw [e]
    exact hs.comp (hb.comp hs)

theorem pfx_pw (k : ℕ) : Pfx χ 0 k = P6PRE.Pw χ k := by
  unfold Pfx P6PRE.Pw; rw [Nat.sub_zero, List.range_eq_range']

theorem pw_succ (k : ℕ) : P6PRE.Pw χ (k + 1) = P6PRE.Pw χ k * χ.prod (decide (k % 2 = 1)) := by
  unfold P6PRE.Pw; rw [List.range_succ]; simp

theorem pw_two (k : ℕ) : P6PRE.Pw χ (k + 2) = χ.prod false * χ.prod true * P6PRE.Pw χ k := by
  induction k with
  | zero => rw [pw_succ, pw_succ]; simp [P6PRE.Pw]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, pw_succ, ih, pw_succ k, ← mul_assoc]
    congr 2; simp only [Nat.add_mod_right]

theorem prod_fix {b : Bool} {i : B} (h : χ.colour i ≠ b) : σ (χ.prod b) (P6PRE.fw M i) = P6PRE.fw M i := by
  rw [F44.Bridge.prod_apply cs χ b (P6PRE.fw M i), sub_eq_self]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_filter] at hm
  have hmj : m ≠ i := by rintro rfl; exact h hm.2
  rw [F16.Glue.geometricForm_comm, fw_pairing cs, ite_eq_right hmj, mul_zero, zero_smul]

theorem columns (hirr : IsIrreducible M) : Columns χ := by
  have hc := P5P47U.label_count cs hirr χ
  refine ⟨(F49.rot_neg cs χ).1, hc, ?_, ?_, P6PRE.fw M, fw_pairing cs, ?_⟩
  · let χ₁ : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
    have h := F26.coxnum cs hirr χ₁
    rw [F26.Opt.ncard_roots] at h
    exact h
  · intro a ha
    obtain ⟨h1, h2⟩ := col_spec (χ := χ) hirr ha
    refine ⟨fun h => F72.Lev.lev_pos cs hirr χ h2 h.1 h.2, fun h => ?_⟩
    obtain ⟨p, hp1, hp2, hp⟩ := F72.Lev.exists_lev cs hirr χ h
    have := HXP6S3Aux.col_eq_at_level (χ := χ) hirr (by omega) hp
    omega
  · intro a ha
    obtain ⟨i, hi, -, he⟩ := position_of_label (χ := χ) hirr ha
    have h2 : σ (Pfx χ 0 (col χ a + 2)) (P6PRE.fw M i) = σ (χ.prod false * χ.prod true) (lpt χ a) := by
      rw [pfx_pw, pw_two, F16.Glue.geometricRepresentation_mul_apply, ← he]
    refine ⟨i, hi, by rw [pfx_pw]; exact he, ?_, h2⟩
    rw [← h2, pfx_pw, pfx_pw, pw_succ (col χ a + 1), F16.Glue.geometricRepresentation_mul_apply cs _ (χ.prod _), prod_fix]
    rw [hi]
    rcases Nat.mod_two_eq_zero_or_one (col χ a) with h | h <;> simp [h, Nat.add_mod]

theorem pfx_cons (p k : ℕ) : Pfx χ p (p + (k + 1)) = χ.prod (decide (p % 2 = 1)) * Pfx χ (p + 1) (p + 1 + k) := by
  unfold Pfx
  rw [show p + (k + 1) - p = k + 1 by omega, show p + 1 + k - (p + 1) = k by omega, List.range'_succ]
  simp

theorem pfx_snoc (p k : ℕ) : Pfx χ p (p + (k + 1)) = Pfx χ p (p + k) * χ.prod (decide ((p + k) % 2 = 1)) := by
  unfold Pfx
  rw [show p + (k + 1) - p = k + 1 by omega, show p + k - p = k by omega, List.range'_1_concat]
  simp

/-- The library bicolouring with the same colours. -/
def b26 (χ : Bicolouring cs) : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem par_succ (p : ℕ) : decide ((p + 1) % 2 = 1) = !decide (p % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h, Nat.add_mod]

theorem pfx_word (k p : ℕ) : Pfx χ p (p + k) = cs.wordProd (F26.awList (b26 χ) (decide (p % 2 = 1)) k) ∧
    (F26.awList (b26 χ) (decide (p % 2 = 1)) k).length =
      ∑ m ∈ Finset.Ico p (p + k), (Finset.univ.filter fun i => χ.colour i = decide (m % 2 = 1)).card := by
  induction k generalizing p with
  | zero => simp [Pfx, F26.Glue.awList_zero]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (p + 1)
    rw [par_succ] at h1 h2
    rw [F26.Glue.awList_succ, CoxeterSystem.wordProd_append, ← h1, List.length_append, h2, F26.Glue.length_classList,
      ← F26.Glue.prod_eq_wordProd_classList, pfx_cons, Finset.sum_eq_sum_Ico_succ_bot (show p < p + (k + 1) by omega),
      show p + (k + 1) = p + 1 + k by ring]
    exact ⟨rfl, rfl⟩

theorem aw_prefix (k j : ℕ) (e : Bool) : F26.awList (b26 χ) e k <+: F26.awList (b26 χ) e (k + j) := by
  induction k generalizing e with
  | zero => exact List.nil_prefix
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by ring, F26.Glue.awList_succ, F26.Glue.awList_succ]
    exact (List.prefix_append_right_inj _).mpr (ih _)

theorem window (hirr : IsIrreducible M) : Window χ := by
  have hw : ∀ p : ℕ, Pfx χ p (p + χ.order) = longest cs Set.univ := by
    intro p
    rw [(pfx_word χ.order p).1, F26.Glue.wordProd_awList]
    have h := F26.Glue.altProd_order_eq_longest cs hirr (b26 χ)
    cases decide (p % 2 = 1)
    · exact h.2
    · exact h.1
  refine ⟨hw, fun p q h1 h2 => ?_, fun m => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show k ≤ χ.order by omega)
    rw [(pfx_word k p).1, ← (pfx_word k p).2]
    have hr : cs.IsReduced (F26.awList (b26 χ) (decide (p % 2 = 1)) (k + j)) := hj ▸ F26.hred cs hirr (b26 χ) _
    obtain ⟨l, hl⟩ := aw_prefix (χ := χ) k j (decide (p % 2 = 1))
    have := hr.take (F26.awList (b26 χ) (decide (p % 2 = 1)) k).length
    rw [← hl, List.take_left] at this
    exact this
  · have h1 := pfx_cons (χ := χ) m χ.order
    rw [hw, pfx_snoc, hw] at h1
    rw [mul_assoc, ← h1, ← mul_assoc, HXT71.longest_mul_longest cs, one_mul]

open P6SEC8 in
theorem arrows (hirr : IsIrreducible M) : Arrows χ := by
  intro ν L hL
  obtain ⟨-, hg, h⟩ := P6SEC8.unitProof_P6SEC8 B W M cs hirr χ
  obtain ⟨h4, h5, h8, -⟩ := h ν L hL
  have hlab : ∀ {C : Finset V}, C ∈ clusters χ → ∀ {a}, a ∈ C → a ∈ aPos cs := fun hC a ha =>
    ((F16.CpfApi.mem_gammaC_iff χ _).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1 ha
  have hpos : ∀ r ∈ positiveRoots cs, 0 < ∑ i, r i := by
    intro r hr
    refine Finset.sum_pos' (fun i _ => hr.2 i) ?_
    by_contra hc
    push Not at hc
    have h0 : r = 0 := Finsupp.ext fun i => le_antisymm (hc i (Finset.mem_univ i)) (hr.2 i)
    have := HXP6SEC3Aux.root_unit hr.1
    rw [h0] at this; simp at this
  have key : ∀ C C' x x', Adj χ C C' x x' → Before L x x' →
      ∃ r ∈ positiveRoots cs, IsWall χ C C' r ∧ 0 < G r (lpt χ x) ∧ G r (lpt χ x') < 0 ∧
        gv χ C' x = reflectIn M r (lpt χ x) ∧ gv χ C' x ≠ lpt χ x ∧ col χ x + 2 ≤ col χ x' ∧
        ∑ i, pp χ C' i < ∑ i, pp χ C i := by
    intro C C' x x' hA hB
    obtain ⟨⟨hr, -, -⟩, ⟨h42, h42'⟩, -, h43, h43'⟩ := h4 C C' x x' hA hB
    obtain ⟨-, hW, t, ht, hpp⟩ := h8.2.2.2 C C' x x' hA hB
    have hC := hA.1
    have hC' := hA.2.1
    have hxP := hlab hC hA.2.2.1
    have hx'P := hlab hC' hA.2.2.2.2.1
    have hxx : ¬ Before L x' x' := by
      rintro ⟨L₁, L₂, e, hm⟩
      have := hL.nodup
      rw [e] at this
      exact (List.nodup_append.mp this).2.2 _ hm _ (by simp) rfl
    have hne : x' ≠ x := fun e => hA.2.2.2.1 (e ▸ hA.2.2.2.2.1)
    have e1 : y cs ν L C x = lpt χ x := (h5 C hC).1.1 x hA.2.2.1
    have e2 : y cs ν L C x' = lpt χ x' := by
      rw [← h42' x' hx'P (by rintro (e | ⟨-, e⟩); exacts [hne e, hxx e])]
      exact (h5 C' hC').1.1 x' hA.2.2.2.2.1
    have e3 : gv χ C' x = reflectIn M (q cs ν L C x) (lpt χ x) := by
      rw [(h5 C' hC').2 x hxP, h42 x hxP (Or.inl rfl), e1]
    rw [e1] at h43
    rw [e2] at h43'
    have hne2 : gv χ C' x ≠ lpt χ x := by
      rw [e3, HXP6SEC3Aux.refl_apply hr.1]
      intro e
      rw [sub_eq_self, smul_eq_zero] at e
      rcases e with e | e
      · rw [F16.Glue.geometricForm_comm] at e; linarith
      · have := HXP6SEC3Aux.root_unit hr.1
        rw [e] at this; simp at this
    refine ⟨_, hr, hW, h43, h43', e3, hne2, ?_, ?_⟩
    · by_contra hlt
      apply hne2
      refine ((hg C' hC' x hxP).2 _ ?_).symm
      intro b hb
      by_cases hbx : b = x'
      · subst hbx
        unfold beta
        rw [if_neg hlt, F16.Glue.geometricForm_comm]
      · have hbx2 : b ≠ x := fun e => hA.2.2.2.1 (e ▸ hb)
        have hbC := (hA.2.2.2.2.2.2 b hbx2 hbx).mpr hb
        have := (hg C hC x hxP).1 b hbC
        rwa [(h5 C hC).2 x hxP, e1] at this
    · have h9 : ∀ i, pp χ C i = pp χ C' i + t * (q cs ν L C x) i := fun i => by
        have := DFunLike.congr_fun hpp i
        rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at this
        linarith
      simp only [h9]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have := mul_pos ht (hpos _ hr)
      linarith
  have mono : ∀ C C', Le χ L C C' → C = C' ∨ ∑ i, pp χ C' i < ∑ i, pp χ C i := by
    intro C C' h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ h2 ih =>
      obtain ⟨x, x', hA, hB⟩ := h2
      obtain ⟨-, -, -, -, -, -, -, -, h3⟩ := key _ _ x x' hA hB
      rcases ih with rfl | ih
      · exact Or.inr h3
      · exact Or.inr (h3.trans ih)
  refine ⟨key, fun C C' h1 h2 => ?_, fun C hC b hb hbO => ?_⟩
  · rcases mono _ _ h1 with e | e
    · exact e
    · rcases mono _ _ h2 with e' | e'
      · exact e'.symm
      · exact absurd (e.trans e') (lt_irrefl _)
  · obtain ⟨r, hr, -, -, E, x, hA, hW⟩ := (h5 C hC).1.2.2 b hb
    have hE := hA.2.1
    have hxE := hA.2.2.2.2.1
    have hbx : b ≠ x := fun e => hA.2.2.2.1 (e ▸ hxE)
    have hA' : Adj χ E C x b := ⟨hE, hC, hxE, hA.2.2.2.2.2.1, hb, hA.2.2.2.1, fun c h1 h2 =>
      (hA.2.2.2.2.2.2 c h2 h1).symm⟩
    have hnB : ¬ Before L b x := fun hB => hbO (Finset.mem_filter.mpr ⟨hb, E, x, hA, hB⟩)
    have hB : Before L x b := by
      obtain ⟨L₁, L₂, e⟩ := List.append_of_mem ((hL.mem b).mpr (hlab hC hb))
      refine ⟨L₁, L₂, e, ?_⟩
      have hx := (hL.mem x).mpr (hlab hE hxE)
      rw [e] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hx
      rcases List.mem_cons.mp hx with hx | hx
      · exact absurd hx.symm hbx
      · exfalso
        obtain ⟨L₃, L₄, e'⟩ := List.append_of_mem hx
        exact hnB ⟨L₁ ++ b :: L₃, L₄, by rw [e, e']; simp, by simp⟩
    obtain ⟨r', hr', hW', -, hlt, -⟩ := key E C x b hA' hB
    refine ⟨E, x, r', hA', hB, hr', ⟨hW'.1.symm, ?_, hr', fun c hc => hW'.2.2.2 c (by rwa [Finset.inter_comm])⟩, hlt⟩
    have h1 := hW'.2.1
    rw [Finset.inter_comm, h1, HXP6S3Aux.card_of_mem_clusters hE, HXP6S3Aux.card_of_mem_clusters hC]
end HXREM6Aux

namespace REM6
open F1 F16 P6V P6SEC3 Classical
attribute [local instance] F16.CPFVtx.linearOrder

section
variable {W : Type} [Group W] [Finite W]

/-- `a α₁ + b α₂`. -/
noncomputable def pt2 (a b : ℝ) : Fin 2 →₀ ℝ := a • simpleRoot 0 + b • simpleRoot 1

/-- `ω₁ = (2α₁ + α₂)/3` and `ω₂ = (α₁ + 2α₂)/3`. -/
noncomputable def om1 : Fin 2 →₀ ℝ := pt2 (2 / 3) (1 / 3)
noncomputable def om2 : Fin 2 →₀ ℝ := pt2 (1 / 3) (2 / 3)

/-- The form of the print, `(α_i, α_i) = 2`. -/
noncomputable def ip (x y : Fin 2 →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 1) x y

local notation "α₁" => (simpleRoot 0 : Fin 2 →₀ ℝ)
local notation "α₂" => (simpleRoot 1 : Fin 2 →₀ ℝ)

/-- `w₀ = s₁ s₂ s₁`. -/
def w0A (cs : CoxeterSystem (CoxeterMatrix.I 1) W) : W := cs.simple 0 * cs.simple 1 * cs.simple 0

/-- `θ = 3ω₁ + 5ω₂`, `η = 7ω₁ + 2ω₂`. -/
noncomputable def thA : Fin 2 →₀ ℝ := (3 : ℝ) • om1 + (5 : ℝ) • om2
noncomputable def etA : Fin 2 →₀ ℝ := (7 : ℝ) • om1 + (2 : ℝ) • om2

/-- The value `(z⁻¹ θ, η)`. -/
noncomputable def fA (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (z : W) : ℝ :=
  ip (F16.CoxeterSystem.geometricRepresentation cs z⁻¹ thA) etA

/-- The constants of the example. -/
def A2Const (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  ip α₁ α₁ = 2 ∧ ip α₂ α₂ = 2 ∧ ip α₁ α₂ = -1 ∧ ip om1 α₁ = 1 ∧ ip om1 α₂ = 0 ∧ ip om2 α₁ = 0 ∧ ip om2 α₂ = 1 ∧
    χ.prod false * χ.prod true = cs.simple 0 * cs.simple 1 ∧ χ.order = 3 ∧ Nat.card W = 6 ∧ w0A cs = longest cs Set.univ ∧
    (facets (cpf cs χ)).card = 5 * 6 ∧ Module.finrank ℤ (LinearMap.ker (bd (cpf cs χ) 1 0)) = 16

/-- The table of the labels, the clusters and the first cluster. -/
def A2Labels (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  aPos cs = {-α₁, α₂, α₁ + α₂, α₁, -α₂} ∧
    (col χ (-α₁) = 0 ∧ lpt χ (-α₁) = om1 ∧ dvec χ (-α₁) = α₁) ∧
    (col χ α₂ = 1 ∧ lpt χ α₂ = om2 ∧ dvec χ α₂ = α₁ + α₂) ∧
    (col χ (α₁ + α₂) = 2 ∧ lpt χ (α₁ + α₂) = om2 - om1 ∧ dvec χ (α₁ + α₂) = α₂) ∧
    (col χ α₁ = 3 ∧ lpt χ α₁ = -om1 ∧ dvec χ α₁ = 0) ∧
    (col χ (-α₂) = 4 ∧ lpt χ (-α₂) = -om2 ∧ dvec χ (-α₂) = 0) ∧
  clusters χ = {{-α₁, -α₂}, {-α₂, α₁}, {α₁, α₁ + α₂}, {α₁ + α₂, α₂}, {α₂, -α₁}} ∧ first χ = {-α₁, α₂}

/-- One row of Table 1: the cluster `C`, `g = g^C_{α₂}`, `g' = g^C_{α₁+α₂}`, `ρ = ρ(C, D)`, the sheet `(C, z)` of `LK(D, 1)`
over `C` and the value `t`, for `D = {α₂, α₁ + α₂}`. -/
def A2Row (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) (C : Finset (Fin 2 →₀ ℝ))
    (g g' : Fin 2 →₀ ℝ) (ρ z : W) (t : ℝ) : Prop :=
  (IsG χ C α₂ g ∧ IsG χ C (α₁ + α₂) g') ∧
    (F16.CoxeterSystem.geometricRepresentation cs ρ om2 = g ∧ F16.CoxeterSystem.geometricRepresentation cs ρ (om2 - om1) = g') ∧
    Partner χ C {α₂, α₁ + α₂} ρ ∧ (z = ρ⁻¹ ∧ joinedAt χ C z {α₂, α₁ + α₂} 1) ∧ fA cs z = t

/-- Table 1, and the computation of `g^C_{α₂}` for `C = {α₁ + α₂, α₁}`. -/
def A2Table (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  A2Row cs χ {-α₁, α₂} om2 (om2 - om1) 1 1 (103 / 3) ∧
  A2Row cs χ {-α₁, -α₂} (om1 - om2) (-om2) (cs.simple 1) (cs.simple 1) (73 / 3) ∧
  A2Row cs χ {α₂, α₁ + α₂} om2 (om2 - om1) 1 1 (103 / 3) ∧
  A2Row cs χ {α₁ + α₂, α₁} (-om1) (om2 - om1) (w0A cs) (w0A cs) (-113 / 3) ∧
  A2Row cs χ {α₁, -α₂} (-om1) (-om2) (cs.simple 0 * cs.simple 1) (cs.simple 1 * cs.simple 0) (-95 / 3) ∧
  ip (α₁ + α₂) (om2 - om1) = 0 ∧ ip (α₁ + α₂) (-om1) = -1 ∧ om2 - (α₁ + α₂) = -om1

/-- The walls and the folds. -/
def A2Folds (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  IsWall χ {-α₁, α₂} {α₂, α₁ + α₂} α₁ ∧ IsWall χ {α₂, α₁ + α₂} {α₁ + α₂, α₁} (α₁ + α₂) ∧
    IsWall χ {-α₁, α₂} {-α₁, -α₂} α₂ ∧ IsWall χ {-α₁, -α₂} {α₁, -α₂} α₁ ∧ IsWall χ {α₁ + α₂, α₁} {α₁, -α₂} α₂ ∧
    (∀ v, F16.CoxeterSystem.geometricRepresentation cs (w0A cs) v = reflectIn (CoxeterMatrix.I 1) (α₁ + α₂) v) ∧
    (∀ v, F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0) v = reflectIn (CoxeterMatrix.I 1) α₁ v) ∧
    (∀ v, F16.CoxeterSystem.geometricRepresentation cs (cs.simple 1) v = reflectIn (CoxeterMatrix.I 1) α₂ v) ∧
    cs.simple 1 = cs.simple 1 * 1 ∧ cs.simple 0 * cs.simple 1 = cs.simple 1 * w0A cs

/-- The six values, the last facet of `LK(D, 1)`, and the number of last facets. -/
def A2Last (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  (∀ z : W, z = 1 ∨ z = cs.simple 1 ∨ z = cs.simple 0 ∨ z = cs.simple 0 * cs.simple 1 ∨ z = cs.simple 1 * cs.simple 0 ∨ z = w0A cs) ∧
    (fA cs 1 = 103 / 3 ∧ fA cs (cs.simple 1) = 73 / 3 ∧ fA cs (cs.simple 0) = 40 / 3 ∧ fA cs (cs.simple 0 * cs.simple 1) = -8 / 3 ∧
      fA cs (cs.simple 1 * cs.simple 0) = -95 / 3 ∧ fA cs (w0A cs) = -113 / 3) ∧
    Function.Injective (fA cs) ∧
    (joinedAt χ {α₁ + α₂, α₁} (w0A cs) {α₂, α₁ + α₂} 1 ∧
      ∀ C ∈ clusters χ, ∀ z, joinedAt χ C z {α₂, α₁ + α₂} 1 → (C, z) ≠ ({α₁ + α₂, α₁}, w0A cs) → fA cs (w0A cs) < fA cs z) ∧
    (∃ rk, P6LKGEN.OrderData χ thA etA rk) ∧
    ∀ rk, P6LKGEN.OrderData χ thA etA rk → ∀ o, IsTopCycle χ o → (∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) →
      Nat.card {p : Finset (Fin 2 →₀ ℝ) × W // P6COUNT.LastOfSomeLink χ o thA etA rk p} = 16

/-- The worked example `W = A_2`: node 1 white, node 2 black. -/
def ExampleA2 (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  A2Const cs χ ∧ A2Labels cs χ ∧ A2Table cs χ ∧ A2Folds cs χ ∧ A2Last cs χ
end
end REM6

namespace HXREM6Aux
open F1 F16 P6V P6SEC3 Classical REM6 P6DIHBR
attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder
set_option maxHeartbeats 1000000
section A2
variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.I 1) W} {χ : Bicolouring cs}
local notation "G" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 1)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem g00 : G (simpleRoot 0) (simpleRoot 0) = 1 := F16.Glue.geometricForm_simpleRoot_self _
theorem g11 : G (simpleRoot 1) (simpleRoot 1) = 1 := F16.Glue.geometricForm_simpleRoot_self _
theorem g01 : G (simpleRoot 0) (simpleRoot 1) = -(1 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have : ((CoxeterMatrix.I 1) 0 1 : ℕ) = 3 := by decide
  rw [this]; norm_num [Real.cos_pi_div_three]
theorem g10 : G (simpleRoot 1) (simpleRoot 0) = -(1 / 2) := by rw [F16.Glue.geometricForm_comm]; exact g01

theorem gpt (a b c d : ℝ) : G (pt2 a b) (pt2 c d) = a * c + b * d - (a * d + b * c) / 2 := by
  unfold pt2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, g00, g11, g01, g10]
  ring

theorem r0 : (simpleRoot 0 : Fin 2 →₀ ℝ) = pt2 1 0 := by simp [pt2]
theorem r1 : (simpleRoot 1 : Fin 2 →₀ ℝ) = pt2 0 1 := by simp [pt2]
theorem padd (a b c d : ℝ) : pt2 a b + pt2 c d = pt2 (a + c) (b + d) := by unfold pt2; module
theorem psub (a b c d : ℝ) : pt2 a b - pt2 c d = pt2 (a - c) (b - d) := by unfold pt2; module
theorem pneg (a b : ℝ) : -pt2 a b = pt2 (-a) (-b) := by unfold pt2; module
theorem psmul (t a b : ℝ) : t • pt2 a b = pt2 (t * a) (t * b) := by unfold pt2; module
theorem pzero : (0 : Fin 2 →₀ ℝ) = pt2 0 0 := by simp [pt2]
theorem pinj {a b c d : ℝ} : pt2 a b = pt2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simpa [pt2, simpleRoot] using And.intro h0 h1
  · rintro ⟨rfl, rfl⟩; rfl
theorem peta (v : Fin 2 →₀ ℝ) : v = pt2 (v 0) (v 1) := by
  ext i; fin_cases i <;> simp [pt2, simpleRoot]

theorem s0p (a b : ℝ) : σ (cs.simple 0) (pt2 a b) = pt2 (b - a) b := by
  rw [F16.Glue.geometricRepresentation_simple_apply, r0, gpt, psmul, psub]
  congr 1 <;> ring
theorem s1p (a b : ℝ) : σ (cs.simple 1) (pt2 a b) = pt2 a (a - b) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, r1, gpt, psmul, psub]
  congr 1 <;> ring
theorem mulp (g h : W) (v : Fin 2 →₀ ℝ) : σ (g * h) v = σ g (σ h v) := F16.Glue.geometricRepresentation_mul_apply cs g h v

/-- Coordinates: every closed expression in `α₁, α₂, s₁, s₂` is a point `pt2 a b`. -/
macro "crd" : tactic => `(tactic| simp only [mulp, s0p, s1p, r0, r1, padd, psub, pneg, psmul, F16.Glue.geometricRepresentation_one_apply, mul_inv_rev,
  CoxeterSystem.inv_simple, inv_one])

variable (F : Frame (m := 3) cs χ)

theorem fw_eq (h1 : χ.colour 1 = true) : F.w = 0 := by
  have := F.hw
  generalize F.w = w at this
  fin_cases w
  · rfl
  · exact absurd (this.symm.trans h1) (by decide)
theorem fb_eq (h0 : χ.colour 0 = false) : F.b = 1 := by
  have := F.hb
  generalize F.b = w at this
  fin_cases w
  · exact absurd (this.symm.trans h0) (by decide)
  · rfl

theorem lpt_unique {a l : Fin 2 →₀ ℝ} (h : σ (χ.prod false) l - σ (χ.prod true) l = a) : lpt χ a = l := by
  obtain ⟨h1, -, h3⟩ := labelVectors (cs := cs) (χ := χ)
  apply h3.1
  have h4 := (h1 a).2.1
  rw [← h] at h4
  have h5 := congrArg (σ (χ.prod false)) h4
  simp only [map_sub] at h5
  simp only [← F16.Glue.geometricRepresentation_mul_apply, prod_sq, F16.Glue.geometricRepresentation_one_apply] at h5
  rw [h] at h5
  exact h5

structure A2D (F : Frame (m := 3) cs χ) : Prop where
  cw : χ.prod false = cs.simple 0
  cb : χ.prod true = cs.simple 1
  l0 : lpt χ (-simpleRoot 0) = pt2 (2 / 3) (1 / 3)
  l1 : lpt χ (simpleRoot 1) = pt2 (1 / 3) (2 / 3)
  l2 : lpt χ (simpleRoot 0 + simpleRoot 1) = pt2 (-1 / 3) (1 / 3)
  l3 : lpt χ (simpleRoot 0) = pt2 (-2 / 3) (-1 / 3)
  l4 : lpt χ (-simpleRoot 1) = pt2 (-1 / 3) (-2 / 3)
  L0 : F.L 0 = -simpleRoot 0
  L1 : F.L 1 = simpleRoot 1
  L2 : F.L 2 = simpleRoot 0 + simpleRoot 1
  L3 : F.L 3 = simpleRoot 0
  L4 : F.L 4 = -simpleRoot 1

theorem a2d (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) : A2D F := by
  have fw := fw_eq F h1
  have fb := fb_eq F h0
  have cw : χ.prod false = cs.simple 0 := (sw_eq F).trans (congrArg cs.simple fw)
  have cb : χ.prod true = cs.simple 1 := (sb_eq F).trans (congrArg cs.simple fb)
  have l0 : lpt χ (-simpleRoot 0) = pt2 (2 / 3) (1 / 3) := lpt_unique (by rw [cw, cb]; crd; rw [pinj]; norm_num)
  have l1 : lpt χ (simpleRoot 1) = pt2 (1 / 3) (2 / 3) := lpt_unique (by rw [cw, cb]; crd; rw [pinj]; norm_num)
  have l2 : lpt χ (simpleRoot 0 + simpleRoot 1) = pt2 (-1 / 3) (1 / 3) := lpt_unique (by rw [cw, cb]; crd; rw [pinj]; norm_num)
  have l3 : lpt χ (simpleRoot 0) = pt2 (-2 / 3) (-1 / 3) := lpt_unique (by rw [cw, cb]; crd; rw [pinj]; norm_num)
  have l4 : lpt χ (-simpleRoot 1) = pt2 (-1 / 3) (-2 / 3) := lpt_unique (by rw [cw, cb]; crd; rw [pinj]; norm_num)
  have L0 : F.L 0 = -simpleRoot 0 := F.zero.trans (by rw [fw])
  have L1 : F.L 1 = simpleRoot 1 := F.one.trans (by rw [fb])
  have L3 : F.L (-2) = simpleRoot 0 := F.neg2.trans (by rw [fw])
  have L4 : F.L (-1) = -simpleRoot 1 := F.neg.trans (by rw [fb])
  refine ⟨cw, cb, l0, l1, l2, l3, l4, L0, L1, ?_, L3, L4⟩
  apply (labelVectors (cs := cs) (χ := χ)).2.1
  have h := v_shift F (n := 0) (by norm_num)
  have e : v F ((0 : ℕ) : ZMod (3 + 2)) = pt2 (2 / 3) (1 / 3) := by
    rw [Nat.cast_zero]; exact (congrArg (lpt χ) L0).trans l0
  rw [e, cw, cb] at h
  rw [l2]
  refine Eq.trans h ?_
  crd; rw [pinj]; norm_num

theorem ptne {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) : pt2 a b ≠ pt2 c d := fun e => by
  rw [pinj] at e; rcases h with h | h; exacts [h e.1, h e.2]

variable {F}
theorem A2D.cols (H : A2D F) : col χ (-simpleRoot 0) = 0 ∧ col χ (simpleRoot 1) = 1 ∧ col χ (simpleRoot 0 + simpleRoot 1) = 2 ∧
    col χ (simpleRoot 0) = 3 ∧ col χ (-simpleRoot 1) = 4 := by
  have c : ∀ n : ℕ, n ≤ 4 → col χ (F.L (n : ZMod (3 + 2))) = n := fun n hn => col_eq F hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← H.L0]; exact c 0 (by norm_num)
  · rw [← H.L1]; exact c 1 (by norm_num)
  · rw [← H.L2]; exact c 2 (by norm_num)
  · rw [← H.L3]; exact c 3 (by norm_num)
  · rw [← H.L4]; exact c 4 (by norm_num)

theorem A2D.dv (H : A2D F) (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) :
    dvec χ (-simpleRoot 0) = simpleRoot 0 ∧ dvec χ (simpleRoot 1) = simpleRoot 0 + simpleRoot 1 ∧
    dvec χ (simpleRoot 0 + simpleRoot 1) = simpleRoot 1 ∧ dvec χ (simpleRoot 0) = 0 ∧ dvec χ (-simpleRoot 1) = 0 := by
  have nT : ∀ {a : Fin 2 →₀ ℝ}, a ≠ simpleRoot 0 → a ≠ -simpleRoot 1 → ¬ SUP1.Terminal χ a := by
    rintro a ha hb (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> fin_cases i
    · exact ha rfl
    · exact absurd (hi.symm.trans h1) (by decide)
    · exact absurd (hi.symm.trans h0) (by decide)
    · exact hb rfl
  refine ⟨?_, ?_, ?_, ite_eq_left (Or.inl ⟨0, h0, rfl⟩), ite_eq_left (Or.inr ⟨1, h1, rfl⟩)⟩
  all_goals
    rw [dvec, ite_eq_right (nT (by crd; exact ptne (by norm_num)) (by crd; exact ptne (by norm_num))), H.cw]; crd; rw [pinj]; norm_num

theorem z5 : ∀ x : ZMod (3 + 2), x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide

theorem A2D.cls (H : A2D F) : cl F 0 = {-simpleRoot 0, simpleRoot 1} ∧ cl F 1 = {simpleRoot 1, simpleRoot 0 + simpleRoot 1} ∧
    cl F 2 = {simpleRoot 0 + simpleRoot 1, simpleRoot 0} ∧ cl F 3 = {simpleRoot 0, -simpleRoot 1} ∧
    cl F 4 = {-simpleRoot 1, -simpleRoot 0} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cl; rw [H.L0, zero_add, H.L1]
  · unfold cl; rw [H.L1, show (1 : ZMod (3 + 2)) + 1 = 2 by decide, H.L2]
  · unfold cl; rw [H.L2, show (2 : ZMod (3 + 2)) + 1 = 3 by decide, H.L3]
  · unfold cl; rw [H.L3, show (3 : ZMod (3 + 2)) + 1 = 4 by decide, H.L4]
  · unfold cl; rw [H.L4, show (4 : ZMod (3 + 2)) + 1 = 0 by decide, H.L0]

theorem A2D.mem (H : A2D F) (a : Fin 2 →₀ ℝ) : a ∈ aPos cs ↔
    a = -simpleRoot 0 ∨ a = simpleRoot 1 ∨ a = simpleRoot 0 + simpleRoot 1 ∨ a = simpleRoot 0 ∨ a = -simpleRoot 1 := by
  have m0 := F.mem 0
  have m1 := F.mem 1
  have m2 := F.mem 2
  have m3 := F.mem 3
  have m4 := F.mem 4
  rw [H.L0] at m0
  rw [H.L1] at m1
  rw [H.L2] at m2
  rw [H.L3] at m3
  rw [H.L4] at m4
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := F.surj a ha
    rcases z5 x with e | e | e | e | e
    · rw [e, H.L0] at hx; exact Or.inl hx.symm
    · rw [e, H.L1] at hx; exact Or.inr (Or.inl hx.symm)
    · rw [e, H.L2] at hx; exact Or.inr (Or.inr (Or.inl hx.symm))
    · rw [e, H.L3] at hx; exact Or.inr (Or.inr (Or.inr (Or.inl hx.symm)))
    · rw [e, H.L4] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr hx.symm)))
  · rintro (e | e | e | e | e) <;> rw [e] <;> assumption

theorem A2D.labels (H : A2D F) :
    aPos cs = {-simpleRoot 0, simpleRoot 1, simpleRoot 0 + simpleRoot 1, simpleRoot 0, -simpleRoot 1} := by
  ext a
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  exact H.mem a

theorem A2D.clus (H : A2D F) : clusters χ = {{-simpleRoot 0, -simpleRoot 1}, {-simpleRoot 1, simpleRoot 0},
      {simpleRoot 0, simpleRoot 0 + simpleRoot 1}, {simpleRoot 0 + simpleRoot 1, simpleRoot 1}, {simpleRoot 1, -simpleRoot 0}} := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := H.cls
  ext C
  rw [mem_clusters F, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    rcases z5 x with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (k0.trans (Finset.pair_comm _ _)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (k1.trans (Finset.pair_comm _ _)))))
    · exact Or.inr (Or.inr (Or.inl (k2.trans (Finset.pair_comm _ _))))
    · exact Or.inr (Or.inl (k3.trans (Finset.pair_comm _ _)))
    · exact Or.inl (k4.trans (Finset.pair_comm _ _))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨4, ((k4).trans (Finset.pair_comm _ _)).symm⟩, ⟨3, ((k3).trans (Finset.pair_comm _ _)).symm⟩,
      ⟨2, ((k2).trans (Finset.pair_comm _ _)).symm⟩, ⟨1, ((k1).trans (Finset.pair_comm _ _)).symm⟩,
      ⟨0, ((k0).trans (Finset.pair_comm _ _)).symm⟩]

theorem eqW {g h : W} (e : ∀ a b, σ g (pt2 a b) = σ h (pt2 a b)) : g = h :=
  F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => by rw [peta v]; exact e _ _)

/-- The partner elements of `D = {α₂, α₁ + α₂}`. -/
theorem A2D.part (H : A2D F) : Partner χ (cl F 0) (cl F 1) 1 ∧ Partner χ (cl F 1) (cl F 1) 1 ∧
    Partner χ (cl F 2) (cl F 1) (cs.simple 0 * cs.simple 1 * cs.simple 0) ∧
    Partner χ (cl F 3) (cl F 1) (cs.simple 0 * cs.simple 1) ∧ Partner χ (cl F 4) (cl F 1) (cs.simple 1) := by
  have h : ∀ j : ℕ, j ≤ 4 → Partner χ (cl F (j : ZMod (3 + 2))) (cl F ((1 : ℕ) : ZMod (3 + 2))) (Rn (m := 3) χ j 1) :=
    fun j hj => partner_nat F hj (by norm_num)
  have e2 : Rn (m := 3) χ 2 1 = cs.simple 0 * cs.simple 1 * cs.simple 0 := by
    have e : Rn (m := 3) χ 2 1 = T (m := 3) χ (0 + 2) := by unfold Rn; norm_num
    rw [e, T, T, H.cw, H.cb]
    apply eqW (cs := cs)
    intro a b; crd; rw [pinj]; constructor <;> ring
  have e3 : Rn (m := 3) χ 3 1 = cs.simple 0 * cs.simple 1 := by
    have e : Rn (m := 3) χ 3 1 = χ.prod false * χ.prod true := by unfold Rn; norm_num
    rw [e, H.cw, H.cb]
  have e4 : Rn (m := 3) χ 4 1 = cs.simple 1 := by
    have e : Rn (m := 3) χ 4 1 = χ.prod true := by unfold Rn; norm_num
    rw [e, H.cb]
  have a0 := h 0 (by norm_num)
  have a1 := h 1 (by norm_num)
  have a2 := h 2 (by norm_num)
  have a3 := h 3 (by norm_num)
  have a4 := h 4 (by norm_num)
  have e0 : Rn (m := 3) χ 0 1 = 1 := by unfold Rn; norm_num
  have e1 : Rn (m := 3) χ 1 1 = 1 := by unfold Rn; norm_num
  rw [Nat.cast_one] at a0 a1 a2 a3 a4
  rw [Nat.cast_zero, e0] at a0
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  rw [e4] at a4
  exact ⟨a0, a1, a2, a3, a4⟩

theorem isG_of {C D : Finset (Fin 2 →₀ ℝ)} {ρ : W} (h : Partner χ C D ρ) {a g : Fin 2 →₀ ℝ} (ha : a ∈ D) (e : σ ρ (lpt χ a) = g) :
    IsG χ C a g := fun b hb => by rw [← e]; exact h b hb a ha

theorem joined_of {C D : Finset (Fin 2 →₀ ℝ)} {ρ : W} (h : Partner χ C D ρ) : joinedAt χ C ρ⁻¹ D 1 := fun b hb a ha => by
  rw [F16.Glue.geometricRepresentation_one_apply, ← h b hb a ha]
  conv_lhs => rw [← F16.Glue.geometricForm_geometricRepresentation cs ρ, F16.Glue.geometricRepresentation_apply_inv_apply]

theorem A2D.six (H : A2D F) (z : W) : z = 1 ∨ z = cs.simple 1 ∨ z = cs.simple 0 ∨ z = cs.simple 0 * cs.simple 1 ∨
    z = cs.simple 1 * cs.simple 0 ∨ z = cs.simple 0 * cs.simple 1 * cs.simple 0 := by
  have braid : cs.simple 1 * (cs.simple 0 * cs.simple 1) = cs.simple 0 * cs.simple 1 * cs.simple 0 := by
    apply eqW (cs := cs)
    intro a b; crd; rw [pinj]; constructor <;> ring
  have a0 := cs.simple_mul_simple_self 0
  have a1 := cs.simple_mul_simple_self 1
  induction z using cs.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w i ih =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rcases ih with e | e | e | e | e | e <;> rw [e]
      · simp
      · simp
      · left; exact a0
      · right; left; rw [← mul_assoc, a0, one_mul]
      · iterate 5 right
        rw [mul_assoc]
      · iterate 4 right
        left; rw [mul_assoc, ← mul_assoc, a0, one_mul]
    · rcases ih with e | e | e | e | e | e <;> rw [e]
      · simp
      · left; exact a1
      · simp
      · iterate 5 right
        exact braid
      · right; right; left; rw [← mul_assoc, a1, one_mul]
      · right; right; right; left; rw [← braid, ← mul_assoc, a1, one_mul]

/-- The values of the order of the facets. -/
theorem vals : fA cs 1 = 103 / 3 ∧ fA cs (cs.simple 1) = 73 / 3 ∧ fA cs (cs.simple 0) = 40 / 3 ∧
    fA cs (cs.simple 0 * cs.simple 1) = -8 / 3 ∧ fA cs (cs.simple 1 * cs.simple 0) = -95 / 3 ∧ fA cs (w0A cs) = -113 / 3 := by
  unfold fA ip thA etA om1 om2 w0A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> crd <;> rw [gpt] <;> norm_num

theorem faInj (H : A2D F) : Function.Injective (fA cs) := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := vals (cs := cs)
  unfold w0A at v6
  intro a b hab
  rcases H.six a with e | e | e | e | e | e <;> rcases H.six b with e' | e' | e' | e' | e' | e' <;>
    first
      | exact e.trans e'.symm
      | (exfalso; rw [e, e'] at hab; simp only [v1, v2, v3, v4, v5, v6] at hab; norm_num at hab)

theorem posr : simpleRoot 0 ∈ positiveRoots cs ∧ simpleRoot 1 ∈ positiveRoots cs ∧ simpleRoot 0 + simpleRoot 1 ∈ positiveRoots cs := by
  have p := F26.Glue.simpleRoot_mem_positiveRoots cs
  refine ⟨p 0, p 1, ⟨cs.simple 0, 1, ?_⟩, fun i => ?_⟩
  · crd; rw [pinj]; norm_num
  · fin_cases i <;> simp [simpleRoot]

theorem wall_pair {a b c r : Fin 2 →₀ ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hr : r ∈ positiveRoots cs)
    (h : G (lpt χ a) r = 0) : IsWall χ {b, a} {a, c} r := by
  have e : ({b, a} : Finset (Fin 2 →₀ ℝ)) ∩ {a, c} = {a} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h | h⟩
      · exact h
      · exact absurd h hbc
      · rfl
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
  refine ⟨fun h2 => ?_, ?_, hr, fun x hx => ?_⟩
  · rw [← h2, Finset.inter_self] at e
    have := congrArg Finset.card e
    rw [Finset.card_pair hab.symm, Finset.card_singleton] at this
    omega
  · have k : (({b, a} : Finset (Fin 2 →₀ ℝ)) ∩ {a, c}).card + 1 = ({b, a} : Finset (Fin 2 →₀ ℝ)).card := by
      rw [e, Finset.card_pair hab.symm, Finset.card_singleton]
    convert k
  · have k : x ∈ ({b, a} : Finset (Fin 2 →₀ ℝ)) ∩ {a, c} := by convert hx
    rw [e, Finset.mem_singleton] at k; rw [k]; exact h

theorem refl_pt (r a b c d : ℝ) (hr : r = 1) (hG : G (pt2 a b) (pt2 a b) = r) :
    reflectIn (CoxeterMatrix.I 1) (pt2 a b) (pt2 c d) = pt2 c d - (2 * G (pt2 c d) (pt2 a b)) • pt2 a b := by
  unfold reflectIn; rw [hG, hr, div_one]

open private exists_flip_rank from Library.Steps.P6lxr

theorem nes : (-simpleRoot 0 : Fin 2 →₀ ℝ) ≠ simpleRoot 1 ∧ (-simpleRoot 0 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 + simpleRoot 1 ∧
    (-simpleRoot 0 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 ∧ (-simpleRoot 0 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 ∧
    (simpleRoot 1 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 + simpleRoot 1 ∧ (simpleRoot 1 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 ∧
    (simpleRoot 1 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 ∧ (simpleRoot 0 + simpleRoot 1 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 ∧
    (simpleRoot 0 + simpleRoot 1 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 ∧ (simpleRoot 0 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 := by
  crd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ptne (by norm_num)

theorem a2folds (H : A2D F) : A2Folds cs χ := by
  obtain ⟨n01, n02, n03, n04, n12, n13, n14, n23, n24, n34⟩ := nes
  obtain ⟨r0', r1', r2'⟩ := posr (cs := cs)
  have rf : ∀ {g : W} {a b : ℝ}, G (pt2 a b) (pt2 a b) = 1 → (∀ c d, σ g (pt2 c d) = pt2 c d - (2 * G (pt2 c d) (pt2 a b)) • pt2 a b) →
      ∀ v, σ g v = reflectIn (CoxeterMatrix.I 1) (pt2 a b) v := fun h1 h2 v => by
    rw [peta v, refl_pt 1 _ _ _ _ rfl h1]; exact h2 _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (mul_one _).symm, ?_⟩
  · exact wall_pair n01.symm n12 n02 r0' (by rw [H.l1, r0, gpt]; norm_num)
  · exact wall_pair n12.symm n23 n13 r2' (by rw [H.l2]; crd; rw [gpt]; norm_num)
  · rw [Finset.pair_comm (-simpleRoot 0) (simpleRoot 1)]
    exact wall_pair n01 n04 n14 r1' (by rw [H.l0, r1, gpt]; norm_num)
  · rw [Finset.pair_comm (simpleRoot 0) (-simpleRoot 1)]
    exact wall_pair n04.symm n34.symm n03 r0' (by rw [H.l4, r0, gpt]; norm_num)
  · exact wall_pair n23.symm n34 n24 r1' (by rw [H.l3, r1, gpt]; norm_num)
  · rw [r0, r1, padd]
    unfold w0A
    refine rf (a := 1 + 0) (b := 0 + 1) (by rw [gpt]; norm_num) fun c d => ?_
    rw [gpt]; crd; rw [pinj]; constructor <;> ring
  · rw [r0]
    refine rf (a := 1) (b := 0) (by rw [gpt]; norm_num) fun c d => ?_
    rw [gpt]; crd; rw [pinj]; constructor <;> ring
  · rw [r1]
    refine rf (a := 0) (b := 1) (by rw [gpt]; norm_num) fun c d => ?_
    rw [gpt]; crd; rw [pinj]; constructor <;> ring
  · unfold w0A; apply eqW (cs := cs); intro a b; crd; rw [pinj]; constructor <;> ring

theorem a2labels (H : A2D F) (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) : A2Labels cs χ := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := H.cols
  obtain ⟨d0, d1, d2, d3, d4⟩ := H.dv h0 h1
  refine ⟨H.labels, ⟨c0, H.l0, d0⟩, ⟨c1, H.l1, d1⟩, ⟨c2, ?_, d2⟩, ⟨c3, ?_, d3⟩, ⟨c4, ?_, d4⟩, H.clus, ?_⟩
  · rw [H.l2]; unfold om1 om2; crd; rw [pinj]; norm_num
  · rw [H.l3]; unfold om1; crd; rw [pinj]; norm_num
  · rw [H.l4]; unfold om2; crd; rw [pinj]; norm_num
  · unfold first
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · left; rw [ite_eq_left h0]
      · right; rw [ite_eq_right (by rw [h1]; decide)]
    · rintro (rfl | rfl)
      · exact ⟨0, ite_eq_left h0⟩
      · exact ⟨1, ite_eq_right (by rw [h1]; decide)⟩

theorem a2table (H : A2D F) : A2Table cs χ := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := H.cls
  obtain ⟨p0, p1, p2, p3, p4⟩ := H.part
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := vals (cs := cs)
  have hD : (simpleRoot 1 : Fin 2 →₀ ℝ) ∈ cl F 1 ∧ simpleRoot 0 + simpleRoot 1 ∈ cl F 1 := by
    rw [k1]; simp
  have e1 : lpt χ (simpleRoot 1) = om2 := H.l1
  have e2 : lpt χ (simpleRoot 0 + simpleRoot 1) = om2 - om1 := by rw [H.l2]; unfold om1 om2; crd; rw [pinj]; norm_num
  have row : ∀ {C : Finset (Fin 2 →₀ ℝ)} {ρ z : W} {g g' : Fin 2 →₀ ℝ} {t : ℝ}, Partner χ C (cl F 1) ρ → σ ρ om2 = g →
      σ ρ (om2 - om1) = g' → z = ρ⁻¹ → fA cs z = t → A2Row cs χ C g g' ρ z t := by
    intro C ρ z g g' t hP e e' hz hv
    refine ⟨⟨isG_of hP hD.1 (by rw [e1]; exact e), isG_of hP hD.2 (by rw [e2]; exact e')⟩, ⟨e, e'⟩, k1 ▸ hP, ⟨hz, ?_⟩, hv⟩
    rw [hz, ← k1]; exact joined_of hP
  have w0inv : (w0A cs)⁻¹ = w0A cs := by
    unfold w0A; simp only [mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc]
  have s12inv : (cs.simple 0 * cs.simple 1)⁻¹ = cs.simple 1 * cs.simple 0 := by simp only [mul_inv_rev, CoxeterSystem.inv_simple]
  have p4' : Partner χ {-simpleRoot 0, -simpleRoot 1} (cl F 1) (cs.simple 1) := by
    rw [Finset.pair_comm, ← k4]; exact p4
  rw [k0] at p0
  rw [k2] at p2
  rw [k3] at p3
  have p1' : Partner χ {simpleRoot 1, simpleRoot 0 + simpleRoot 1} (cl F 1) 1 := by rw [← k1]; exact p1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine row p0 ?_ ?_ inv_one.symm v1 <;> exact F16.Glue.geometricRepresentation_one_apply cs _
  · refine row p4' ?_ ?_ (cs.inv_simple 1).symm v2 <;> unfold om1 om2 <;> crd <;> rw [pinj] <;> norm_num
  · refine row p1' ?_ ?_ inv_one.symm v1 <;> exact F16.Glue.geometricRepresentation_one_apply cs _
  · refine row p2 ?_ ?_ w0inv.symm v6 <;> unfold w0A om1 om2 <;> crd <;> rw [pinj] <;> norm_num
  · refine row p3 ?_ ?_ s12inv.symm v5 <;> unfold om1 om2 <;> crd <;> rw [pinj] <;> norm_num
  · unfold ip om1 om2; crd; rw [gpt]; norm_num
  · unfold ip om1; crd; rw [gpt]; norm_num
  · unfold om1 om2; crd; rw [pinj]; norm_num

theorem a2irr (F : Frame (m := 3) cs χ) : IsIrreducible (CoxeterMatrix.I 1) := irr F
theorem a2W (F : Frame (m := 3) cs χ) : Nat.card W = 6 := card_W F
theorem ord_gen (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k = m - 2) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I k) W)
    (χ : Bicolouring cs) : χ.order = m := by
  subst hk; exact HXP5P91Aux.order_eq hm cs χ
theorem a2ord (F : Frame (m := 3) cs χ) : χ.order = 3 := ord_gen 3 le_rfl 1 (by norm_num) W cs χ
theorem a2cl : (clusters χ).card = 5 := (P6DIHGEN.unitProof_P6DIHGEN 3 le_rfl W cs χ).1.2.1

theorem dih_rank (m : ℕ) (hm : 3 ≤ m) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs) : Module.finrank ℤ (LinearMap.ker (bd (cpf cs χ) 1 0)) = (m + 1) ^ 2 := by
  obtain ⟨-, -, -, -, ⟨o, ho, ho1⟩, -, h⟩ := P6DIHGEN.unitProof_P6DIHGEN m hm W cs χ
  exact (h o ho ho1).2.2.2.2.1

theorem dih_count (m : ℕ) (hm : 3 ≤ m) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs) : Nat.card W = 2 * m ∧ (clusters χ).card = m + 2 ∧ (faces (cpf cs χ) 1).card = 2 * m * (m + 2) :=
  (P6DIHGEN.unitProof_P6DIHGEN m hm W cs χ).1

theorem a2rank : Module.finrank ℤ (LinearMap.ker (bd (cpf cs χ) 1 0)) = 16 := dih_rank 3 le_rfl W cs χ

theorem a2facets (hirr : IsIrreducible (CoxeterMatrix.I 1)) (hW : Nat.card W = 6) (hc : (clusters χ).card = 5) :
    (facets (cpf cs χ)).card = 5 * 6 := by
  let Q : F18.CoxFactor := ⟨Fin 2, CoxeterMatrix.I 1, W, cs, χ, hirr⟩
  have h := HXP6TABAux.card_facets Q
  refine Eq.trans h ?_
  change Nat.card W * (clusters χ).card = _
  rw [hW, hc]

theorem a2const (H : A2D F) : A2Const cs χ := by
  have hirr : IsIrreducible (CoxeterMatrix.I 1) := a2irr F
  have hW : Nat.card W = 6 := a2W F
  have hord : χ.order = 3 := a2ord F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hord, hW, ?_, ?_, ?_⟩
  · unfold ip; rw [g00]; norm_num
  · unfold ip; rw [g11]; norm_num
  · unfold ip; rw [g01]; norm_num
  · unfold ip om1; rw [r0, gpt]; norm_num
  · unfold ip om1; rw [r1, gpt]; norm_num
  · unfold ip om2; rw [r0, gpt]; norm_num
  · unfold ip om2; rw [r1, gpt]; norm_num
  · rw [H.cw, H.cb]
  · have h := (window (cs := cs) (χ := χ) hirr).1 0
    rw [← h, hord]
    simp [Pfx, List.range'_succ, H.cw, H.cb, mul_assoc, w0A]
  · exact a2facets hirr hW a2cl
  · exact a2rank

theorem a2card16 (hirr : IsIrreducible (CoxeterMatrix.I 1)) (hord : χ.order = 3) {o : Finset (Fin 2 →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    (ho1 : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) {θ η : Fin 2 →₀ ℝ} {rk} (hrk : P6LKGEN.OrderData χ θ η rk) :
    Nat.card {p : Finset (Fin 2 →₀ ℝ) × W // P6COUNT.LastOfSomeLink χ o θ η rk p} = 16 := by
  have h := ((P6COUNT.unitProof_P6COUNT.1 (Fin 2) W (CoxeterMatrix.I 1) cs hirr (by simp) χ).2 o ho ho1 _ _ rk hrk).2.2
  rw [hord, Fintype.card_fin] at h
  exact h

theorem a2lastfacet (H : A2D F) (hirr : IsIrreducible (CoxeterMatrix.I 1)) : joinedAt χ {simpleRoot 0 + simpleRoot 1, simpleRoot 0} (w0A cs)
      {simpleRoot 1, simpleRoot 0 + simpleRoot 1} 1 ∧
    ∀ C ∈ clusters χ, ∀ z, joinedAt χ C z {simpleRoot 1, simpleRoot 0 + simpleRoot 1} 1 →
      (C, z) ≠ ({simpleRoot 0 + simpleRoot 1, simpleRoot 0}, w0A cs) → fA cs (w0A cs) < fA cs z := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := H.cls
  obtain ⟨p0, p1, p2, p3, p4⟩ := H.part
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := vals (cs := cs)
  constructor
  · have h := joined_of p2
    rw [k1, k2] at h
    have w0inv : (cs.simple 0 * cs.simple 1 * cs.simple 0)⁻¹ = w0A cs := by
      unfold w0A; simp only [mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc]
    rwa [w0inv] at h
  · intro C hC z hz hne
    obtain ⟨x, rfl⟩ := (mem_clusters F).1 hC
    rw [← k1] at hz
    have uniq : ∀ {ρ : W}, Partner χ (cl F x) (cl F 1) ρ → z = ρ⁻¹ := by
      intro ρ hP
      have h1 := HXP6JUAux.joinedAt_iff_partner.mp hz
      have h2 := HXP6JUAux.partner_unique hirr hC (cl_mem F 1) h1 hP
      rw [← h2, mul_one, inv_inv]
    rcases z5 x with rfl | rfl | rfl | rfl | rfl
    · rw [uniq p0, inv_one, v1, v6]; norm_num
    · rw [uniq p1, inv_one, v1, v6]; norm_num
    · exfalso; apply hne; rw [k2, uniq p2]; unfold w0A
      simp only [mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc]
    · rw [uniq p3, mul_inv_rev, cs.inv_simple, cs.inv_simple, v5, v6]; norm_num
    · rw [uniq p4, cs.inv_simple, v2, v6]; norm_num

open private exists_flip_rank from Library.Steps.P6lxr

theorem a2last (H : A2D F) (hirr : IsIrreducible (CoxeterMatrix.I 1)) (hord : χ.order = 3) : A2Last cs χ := by
  have hw : ∀ i : Fin 2, 0 < G thA (Finsupp.single i 1) ∧ 0 < G etA (Finsupp.single i 1) := by
    intro i
    unfold thA etA om1 om2
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [show (Finsupp.single 0 1 : Fin 2 →₀ ℝ) = pt2 1 0 from r0]; crd; rw [gpt, gpt]; norm_num
    · rw [show (Finsupp.single 1 1 : Fin 2 →₀ ℝ) = pt2 0 1 from r1]; crd; rw [gpt, gpt]; norm_num
  have hinj : Function.Injective fun z : W => G (σ z⁻¹ thA) etA := fun a b h =>
    faInj H (show 2 * G (σ a⁻¹ thA) etA = 2 * G (σ b⁻¹ thA) etA by dsimp only at h; rw [h])
  refine ⟨H.six, vals, faInj H, a2lastfacet H hirr, ?_, fun rk hrk o ho ho1 => a2card16 hirr hord ho ho1 hrk⟩
  obtain ⟨rk, h1, h2⟩ := exists_flip_rank hirr χ (θ := thA) fun i => (hw i).1
  exact ⟨rk, fun i => (hw i).1, fun i => (hw i).2, hinj, h1, h2⟩

theorem exampleA2 (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) : ExampleA2 cs χ := by
  obtain ⟨F⟩ := exists_frame (m := 3) le_rfl cs χ
  have H := a2d F h0 h1
  exact ⟨a2const H, a2labels H h0 h1, a2table H, a2folds H, a2last H (a2irr F) (a2ord F)⟩
end A2
end HXREM6Aux

namespace REM6
open F1 F16 F18 P6V Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `W(x)`: the elements of `W` that fix every vector of `Fix(x)`. -/
def InWx (cs : CoxeterSystem M W) (x u : W) : Prop :=
  ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs x v = v → F16.CoxeterSystem.geometricRepresentation cs u v = v

def AbsoluteOrder (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ u x y : W, InWx cs (u * x * u⁻¹) y ↔ ∃ g, InWx cs x g ∧ y = u * g * u⁻¹) ∧
  (∀ x : W, F48.reflLength cs x + Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs x - LinearMap.id)) =
    Fintype.card B) ∧
  (∀ x v : W, F48.absLe cs x v ↔ F48.reflLength cs x + F48.reflLength cs (x⁻¹ * v) = F48.reflLength cs v) ∧
  (∀ x : W, F48.absLe cs x x) ∧ (∀ x y z : W, F48.absLe cs x y → F48.absLe cs y z → F48.absLe cs x z) ∧
  (∀ x y : W, F48.absLe cs x y → F48.absLe cs y x → x = y) ∧
  (∀ u x : W, F48.reflLength cs (u * x * u⁻¹) = F48.reflLength cs x) ∧
  (∀ x v : W, F48.reflLength cs (x⁻¹ * v) = F48.reflLength cs (v * x⁻¹)) ∧
  (∀ x v : W, F48.absLe cs x v ↔ ∃ y, v = y * x ∧ F48.reflLength cs y + F48.reflLength cs x = F48.reflLength cs v) ∧
  F48.reflLength cs (χ.prod true * χ.prod false) = Fintype.card B ∧ F48.reflLength cs (χ.prod false * χ.prod true) = Fintype.card B

/-- `m_w(μ) = m_w(μ̄)`, for the complexified reflection representation. -/
def ConjMult (cs : CoxeterSystem M W) : Prop :=
  ∀ (w : W) (μ : ℂ), Module.finrank ℂ (LinearMap.ker ((F16.CoxeterSystem.geometricRepresentation cs w).baseChange ℂ - μ • LinearMap.id)) =
    Module.finrank ℂ (LinearMap.ker ((F16.CoxeterSystem.geometricRepresentation cs w).baseChange ℂ - (starRingEnd ℂ) μ • LinearMap.id))

/-- Display `x ≤_B y ⇒ y ω_j ⪯ x ω_j`. -/
def BruhatWeights (cs : CoxeterSystem M W) : Prop :=
  ∀ ω : B → B →₀ ℝ, (∀ j k, F16.CoxeterMatrix.geometricForm M (ω j) (simpleRoot k) = if k = j then 1 / 2 else 0) →
    ∀ x y : W, F81.bruhatLE cs x y → ∀ j i,
      (F16.CoxeterSystem.geometricRepresentation cs y (ω j)) i ≤ (F16.CoxeterSystem.geometricRepresentation cs x (ω j)) i

/-- `u Δ̄` is a maximal cone of the fan `𝔉_c` if and only if `u` is a `c`-singleton; the maximal cone that
contains a chamber `u Δ` is the union of the closed chambers of the fibre of `π(u)`. -/
def Singletons (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ c : List B, (c = CAMBORD.cword χ ∨ c = L84F.bipWord χ) → ∀ u v : W, P6PFACT.IsPiJ cs c Set.univ u v →
    (P6PFACT.chamberJ cs Set.univ u ⊆ P6PFACT.coneJ cs c Set.univ v ∧
      P6PFACT.coneJ cs c Set.univ v = {x | ∃ w, P6PFACT.IsPiJ cs c Set.univ w v ∧ x ∈ P6PFACT.chamberJ cs Set.univ w}) ∧
    ((∃ v', L84F.IsSortable cs (P6PFACT.restr c Set.univ) v' ∧ P6PFACT.chamberJ cs Set.univ u = P6PFACT.coneJ cs c Set.univ v') ↔
      ∀ w, P6PFACT.IsPiJ cs c Set.univ w v → w = u)
end

/-- The exchange of the two colourings: the labels and the compatibility do not change, `λ` changes its sign (`(a, y) ↦ (a, -y)` maps
the faces of `X` onto the faces of the complex of the other colouring), and `K(S, u)` and `K(SR, u)` are exchanged. -/
def ColourExchange (Q : CoxFactor) : Prop :=
  (∀ i, (F62.swapChi Q.chi).colour i = !Q.chi.colour i) ∧
  gammaC (F62.swapChi Q.chi) = gammaC Q.chi ∧
  (∀ s : Finset (CPFVtx Q.B), s ⊆ verts (cpf Q.cs Q.chi) →
    (s ∈ cpf Q.cs Q.chi ↔ s.image F62.negPt ∈ cpf Q.cs (F62.swapChi Q.chi))) ∧
  (∀ v ∈ verts (cpf Q.cs Q.chi), F62.negPt (Sx Q.chi v) = SRx (F62.swapChi Q.chi) (F62.negPt v) ∧
    F62.negPt (SRx Q.chi v) = Sx (F62.swapChi Q.chi) (F62.negPt v)) ∧
  ∀ u : Q.G, SimpIso (Kfw Q.cs Q.chi Refl.S u) (Kfw Q.cs (F62.swapChi Q.chi) Refl.SR u) ∧
    SimpIso (Kfw Q.cs Q.chi Refl.SR u) (Kfw Q.cs (F62.swapChi Q.chi) Refl.S u) ∧
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = LCTRE.rchi (Kfw Q.cs (F62.swapChi Q.chi) Refl.SR u) ∧
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) = LCTRE.rchi (Kfw Q.cs (F62.swapChi Q.chi) Refl.S u)

/-- The number `o_g(f)` of the `g`-orbits on the vertices of `f`, for `g(f) = f`. -/
noncomputable def orbCount {V : Type} (g : V → V) (f : Finset V) : ℕ :=
  (f.image fun v => f.filter fun w => ∃ k : ℕ, g^[k] v = w).card

/-- The display of Appendix A: `χ̃(K(F, u)) = -1 + ∑ (-1)^(o_g(f) - 1)`, over the non-empty faces `f` with `g(f) = f`, `g = F ∘ u`. -/
def FixedFaceSum (Q : CoxFactor) : Prop :=
  ∀ (F : Refl) (u : Q.G), LCTRE.rchi (Kfw Q.cs Q.chi F u) =
    -1 + ∑ f ∈ (cpf Q.cs Q.chi).filter (fun f => f ≠ ∅ ∧ f.image (Tmap Q.chi F u) = f), (-1 : ℤ) ^ (orbCount (Tmap Q.chi F u) f - 1)
end REM6

namespace HXREM6Aux
open F1 F16 F18 P6V Classical REM6
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1000000
section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem wx_conj (u x y : W) (h : InWx cs x y) : InWx cs (u * x * u⁻¹) (u * y * u⁻¹) := by
  intro v hv
  simp only [F16.Glue.geometricRepresentation_mul_apply] at hv ⊢
  have h1 : σ x (σ u⁻¹ v) = σ u⁻¹ v := by
    have := congrArg (σ u⁻¹) hv
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply] at this
  rw [h _ h1, F16.Glue.geometricRepresentation_apply_inv_apply]

theorem absoluteOrder : AbsoluteOrder cs χ := by
  have hcomm : ∀ x v : W, F48.reflLength cs (x⁻¹ * v) = F48.reflLength cs (v * x⁻¹) := fun x v => by
    rw [← F48.RlApi.reflLength_conj cs x (x⁻¹ * v)]; congr 1; group
  refine ⟨fun u x y => ⟨fun h => ⟨u⁻¹ * y * u, ?_, by group⟩, ?_⟩, F48.RlApi.reflLength_add_finrank_ker cs, fun _ _ => Iff.rfl,
    F48.RlApi.absLe_refl cs, fun _ _ _ => F48.RlApi.absLe_trans cs, fun _ _ => F48.RlApi.absLe_antisymm cs,
    F48.RlApi.reflLength_conj cs, hcomm, fun x v => ⟨fun h => ⟨v * x⁻¹, by group, ?_⟩, ?_⟩, F48.Ncc.reflLength_cox cs χ, ?_⟩
  · have := wx_conj u⁻¹ _ _ h
    rwa [show u⁻¹ * (u * x * u⁻¹) * u⁻¹⁻¹ = x by group, inv_inv] at this
  · rintro ⟨g, hg, rfl⟩; exact wx_conj u x g hg
  · rw [← hcomm, add_comm]; exact h
  · rintro ⟨y, rfl, h⟩
    rw [F48.RlApi.absLe_iff, hcomm, mul_inv_cancel_right, add_comm]; exact h
  · rw [← F48.Ncc.reflLength_cox cs χ, ← F48.RlApi.reflLength_conj cs (χ.prod true) (χ.prod false * χ.prod true)]
    congr 1
    rw [inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ true), ← mul_assoc, mul_assoc _ (χ.prod true) (χ.prod true),
      F44.Bridge.prod_mul_self cs χ true, mul_one]
end

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open TensorProduct in
theorem conjMult : ConjMult cs := by
  intro w μ
  let J : (ℂ ⊗[ℝ] (B →₀ ℝ)) ≃ₗ[ℝ] (ℂ ⊗[ℝ] (B →₀ ℝ)) := TensorProduct.congr Complex.conjAe.toLinearEquiv (LinearEquiv.refl ℝ _)
  have Jt : ∀ (z : ℂ) (v : B →₀ ℝ), J (z ⊗ₜ v) = (starRingEnd ℂ z) ⊗ₜ v := fun z v => rfl
  have Js : ∀ (z : ℂ) (m : ℂ ⊗[ℝ] (B →₀ ℝ)), J (z • m) = (starRingEnd ℂ z) • J m := by
    intro z m
    induction m with
    | tmul a v => rw [TensorProduct.smul_tmul', Jt, Jt, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  have JJ : ∀ m, J (J m) = m := by
    intro m
    induction m with
    | tmul a v => rw [Jt, Jt, Complex.conj_conj]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have JT : ∀ m, J ((σ w).baseChange ℂ m) = (σ w).baseChange ℂ (J m) := by
    intro m
    induction m with
    | tmul a v => rw [LinearMap.baseChange_tmul, Jt, Jt, LinearMap.baseChange_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have key : ∀ (ν : ℂ) (m : ℂ ⊗[ℝ] (B →₀ ℝ)), m ∈ LinearMap.ker ((σ w).baseChange ℂ - ν • LinearMap.id) →
      J m ∈ LinearMap.ker ((σ w).baseChange ℂ - (starRingEnd ℂ) ν • LinearMap.id) := by
    intro ν m hm
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hm ⊢
    rw [← JT, hm, Js]
  let e : LinearMap.ker ((σ w).baseChange ℂ - μ • LinearMap.id) ≃+ LinearMap.ker ((σ w).baseChange ℂ - (starRingEnd ℂ) μ • LinearMap.id) :=
    { toFun := fun x => ⟨J x, key μ _ x.2⟩
      invFun := fun x => ⟨J x, by have := key _ _ x.2; rwa [Complex.conj_conj] at this⟩
      left_inv := fun x => Subtype.ext (JJ _)
      right_inv := fun x => Subtype.ext (JJ _)
      map_add' := fun x y => Subtype.ext (map_add J _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    ⟨RingHom.injective _, fun z => ⟨starRingEnd ℂ z, Complex.conj_conj z⟩⟩ (fun r m => Subtype.ext (Js r _)))

open private weight_coord_of_bruhat from Library.Steps.P6bnd in
theorem bruhatWeights : BruhatWeights cs := by
  intro ω hω x y h j i
  have h2 := weight_coord_of_bruhat cs (ω := fun j => (2 : ℝ) • ω j) (fun j k => by
    rw [map_smul, smul_eq_mul, F16.Glue.geometricForm_comm, hω]; by_cases e : k = j <;> simp [e]) h j i
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  linarith

open P6PFACT L84F CAMBORD HXP6PFACT in
theorem singletons (hirr : IsIrreducible M) : Singletons cs χ := by
  intro c hc u v hv
  have mem : ∀ w : W, w ∈ WJ cs Set.univ := fun w => by
    unfold WJ; rw [Set.image_univ, cs.subgroup_closure_range_simple]; trivial
  have hcw : IsCoxWord c := by
    have h := P6RSF.unitProof_P6RSF B W M cs hirr χ
    rcases hc with rfl | rfl
    exacts [h.1.1, h.2.1.1]
  have sub : ∀ w w' : W, chamberJ cs Set.univ w ⊆ chamberJ cs Set.univ w' → w = w' := by
    intro w w' h
    obtain ⟨ρ, hρ, hp⟩ := exists_rhoJ cs Set.univ
    have hw : σ w ρ ∈ VJ (B := B) Set.univ := mem_VJ.2 fun i hi => absurd (Set.mem_univ i) hi
    have hm : (⟨σ w ρ, hw⟩ : VJ (B := B) Set.univ) ∈ chamberJ cs Set.univ w := fun j _ => by
      change 0 ≤ G (σ w (simpleRoot j)) (σ w ρ)
      rw [F16.Glue.geometricForm_geometricRepresentation]
      exact (hp _ (F26.Glue.simpleRoot_mem_positiveRoots cs j) (mem_VJ.2 fun i hi => absurd (Set.mem_univ i) hi)).le
    have h2 := h hm
    have h3 : ∀ j, σ (w⁻¹ * w') (simpleRoot j) ∈ positiveRoots cs := by
      intro j
      have hr : σ (w⁻¹ * w') (simpleRoot j) ∈ roots cs := ⟨_, j, rfl⟩
      by_contra hn
      have hn' := (HXCAMBORDAux.not_pos_iff cs hr).1 hn
      have h4 := hp _ hn' (mem_VJ.2 fun i hi => absurd (Set.mem_univ i) hi)
      have h5 : 0 ≤ G (σ w' (simpleRoot j)) (σ w ρ) := h2 j (Set.mem_univ j)
      rw [← F16.Glue.geometricForm_geometricRepresentation cs w⁻¹, F16.Glue.geometricRepresentation_inv_apply_apply,
        ← F16.Glue.geometricRepresentation_mul_apply] at h5
      rw [map_neg, LinearMap.neg_apply] at h4
      linarith
    by_contra hne
    have h6 : w⁻¹ * w' ≠ 1 := fun e => hne (inv_mul_eq_one.mp e)
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h6
    have h7 := F16.Glue.nonneg_of_length_lt cs (w⁻¹ * w' * cs.simple i) i (by
      rw [cs.simple_mul_simple_cancel_right]; exact hi)
    have h8 : σ (w⁻¹ * w' * cs.simple i) (simpleRoot i) = -σ (w⁻¹ * w') (simpleRoot i) := by
      rw [F16.Glue.geometricRepresentation_mul_apply cs _ (cs.simple i), F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg]
    refine F16.Glue.root_ne_zero cs (h3 i).1 (Finsupp.ext fun k => le_antisymm ?_ ((h3 i).2 k))
    have := h7 k
    rw [h8, Finsupp.neg_apply] at this
    rw [Finsupp.zero_apply]; linarith
  refine ⟨⟨fun x hx => ⟨u, mem u, hv, hx⟩, ?_⟩, ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨w, _, h1, h2⟩ => ⟨w, h1, h2⟩, fun ⟨w, h1, h2⟩ => ⟨w, mem w, h1, h2⟩⟩
  · rintro ⟨v', hs, he⟩ w hw
    have hv' : IsPiJ cs c Set.univ v' v' := by
      refine ⟨⟨mem _, hs, ?_⟩, fun _ _ _ h => h⟩
      unfold WeakLE; rw [inv_mul_cancel, cs.length_one, add_zero]
    have e1 : v' = u := sub _ _ (he ▸ fun x hx => ⟨v', mem _, hv', hx⟩)
    subst e1
    have e2 := piJ_unique hv hv'
    subst e2
    exact sub _ _ (he ▸ fun x hx => ⟨w, mem _, hw, hx⟩)
  · intro h
    refine ⟨v, hv.1.2.1, ?_⟩
    ext x
    exact ⟨fun hx => ⟨u, mem u, hv, hx⟩, fun ⟨w, _, h1, h2⟩ => h w h1 ▸ h2⟩
end

theorem simpIso_congr {V V' : Type} [LinearOrder V] [LinearOrder V'] {A A' : Finset (Finset V)} {C C' : Finset (Finset V')}
    (h : A = A') (h' : C = C') (hs : SimpIso A C) : SimpIso A' C' := by subst h; subst h'; exact hs

theorem nSR : Refl.S ≠ Refl.SR := fun h => Refl.noConfusion h

-- This proof needs the older, weaker transparency check of isDefEq.
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem exch (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) :
    SimpIso (Kfw Q.cs Q.chi F u) (Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi F' u) := by
  have hd : F18.IsColDiag Q 1 := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hs := (F62.cswap_piece Q F F' hF u 1 hd).2
  have h₁ := F18.RkPiece.piece_some_one Q F u
  have h₂ := F18.RkPiece.piece_some_one (F62.qSwap Q) F' u
  exact simpIso_congr h₁ h₂ hs

open private rchi_swap from Library.Steps.P6h34t in
theorem colourExchange (Q : CoxFactor) : ColourExchange Q :=
  ⟨fun _ => rfl, F62.Shared.gammaC_swapChi _ _, F62.Iso.face_iff Q.cs Q.chi, F62.cswap_exch Q, fun u =>
    ⟨exch Q _ _ nSR u, exch Q _ _ nSR.symm u, rchi_swap Q _ _ nSR u, rchi_swap Q _ _ nSR.symm u⟩⟩

section FF
variable {V : Type} [DecidableEq V] {T : V → V} {s : Finset V}

theorem iter_mem (h : s.image T = s) {v : V} (hv : v ∈ s) (k : ℕ) : T^[k] v ∈ s := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; rw [← h]; exact Finset.mem_image_of_mem T ih

theorem inv_eq (h : s.image T = s) {a : Finset V} (ha : a ⊆ s) (hi : ∀ v ∈ a, T v ∈ a) : a.image T = a := by
  have hin : Set.InjOn T s := Finset.card_image_iff.mp (by rw [h])
  exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hi) (by rw [Finset.card_image_of_injOn (hin.mono (by exact_mod_cast ha))])

/-- The orbit of `v` in `s`. -/
noncomputable def orbS (T : V → V) (s : Finset V) (v : V) : Finset V := s.filter fun w => ∃ k : ℕ, T^[k] v = w

theorem orbS_inv (h : s.image T = s) (v : V) : (orbS T s v).image T = orbS T s v :=
  inv_eq h (Finset.filter_subset _ _) fun w hw => by
    obtain ⟨h1, k, rfl⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨by rw [← h]; exact Finset.mem_image_of_mem T h1, k + 1, Function.iterate_succ_apply' _ _ _⟩

theorem orbS_sub {a : Finset V} (ha : a.image T = a) {v : V} (hv : v ∈ a) : orbS T s v ⊆ a := fun w hw => by
  obtain ⟨-, k, rfl⟩ := Finset.mem_filter.mp hw
  exact iter_mem ha hv k

open private localOrbits orbitSum orbit_sum_bridge from Library.Steps.P6h34t

theorem localOrbits_eq (h : s.image T = s) : localOrbits T s = s.image (orbS T s) := by
  have self : ∀ v ∈ s, v ∈ orbS T s v := fun v hv => Finset.mem_filter.mpr ⟨hv, 0, rfl⟩
  ext a
  unfold localOrbits
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨ha, ⟨v, hv⟩, hi, hm⟩
    refine ⟨v, ha hv, hm _ (Finset.mem_powerset.mpr (orbS_sub hi hv)) ⟨v, self v (ha hv)⟩ (orbS_inv h v)⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Finset.filter_subset _ _, ⟨v, self v hv⟩, orbS_inv h v, fun t ht hn hi => ?_⟩
    have ht' := Finset.mem_powerset.mp ht
    refine Finset.Subset.antisymm ht' (orbS_sub hi ?_)
    by_contra hvt
    -- the complement of `t` in the orbit is invariant and contains `v`
    have hc : ((orbS T s v) \ t).image T = (orbS T s v) \ t := by
      refine inv_eq h (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) fun w hw => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hw
      refine Finset.mem_sdiff.mpr ⟨by rw [← orbS_inv h v]; exact Finset.mem_image_of_mem T h1, fun h3 => h2 ?_⟩
      rw [← hi] at h3
      obtain ⟨w', hw', e⟩ := Finset.mem_image.mp h3
      have hin : Set.InjOn T s := Finset.card_image_iff.mp (by rw [h])
      rw [← hin (Finset.filter_subset _ _ (ht' hw')) (Finset.filter_subset _ _ h1) e]; exact hw'
    obtain ⟨w, hw⟩ := hn
    exact (Finset.mem_sdiff.mp (orbS_sub (s := s) hc (Finset.mem_sdiff.mpr ⟨self v hv, hvt⟩) (ht' hw))).2 hw
theorem orbCount_eq (f : Finset V) : orbCount T f = (f.image (orbS T f)).card := by
  unfold orbCount orbS; congr!
end FF

open private localOrbits orbitSum orbit_sum_bridge from Library.Steps.P6h34t in
theorem fixedFaceSum (Q : CoxFactor) : FixedFaceSum Q := by
  intro F u
  set T := Tmap Q.chi F u with hT
  have hX := cpf_isComplex Q.cs Q.chi
  have h := orbit_sum_bridge (cpf Q.cs Q.chi) T hX id Function.injective_id T ((cpf Q.cs Q.chi).filter fun s => s.image T = s)
    (by rw [show (Finset.image id : Finset (CPFVtx Q.B) → _) = id from funext fun s => Finset.image_id, Finset.image_id])
    (fun _ _ _ _ => rfl)
  change LCTRE.rchi (orbitC (cpf Q.cs Q.chi) T) = _
  rw [h]
  unfold orbitSum
  have he : (cpf Q.cs Q.chi).filter (fun s => s.image T = s) =
      insert ∅ ((cpf Q.cs Q.chi).filter fun f => f ≠ ∅ ∧ f.image T = f) := by
    ext s
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : s = ∅
      · exact Or.inl h3
      · exact Or.inr ⟨h1, h3, h2⟩
    · rintro (rfl | ⟨h1, -, h2⟩)
      · exact ⟨hX.1, Finset.image_empty _⟩
      · exact ⟨h1, h2⟩
  rw [he, Finset.sum_insert (by simp)]
  congr 1
  · refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hf
    have h3 : (localOrbits T f).card = orbCount T f := by rw [localOrbits_eq h2, orbCount_eq]
    have h4 : 0 < orbCount T f := by
      rw [orbCount_eq]
      exact Finset.card_pos.mpr ((Finset.nonempty_iff_ne_empty.mpr h1).image _)
    rw [h3]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h4.ne'
    rw [hk, Nat.succ_sub_one, pow_succ]; ring
end HXREM6Aux

namespace REM6
open F1 F16 F18 P6V P6SEC3 Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The columns `I₂(5)` and `I₂(7)` of Table 2 for one colouring. -/
def DihedralColumns : Prop :=
  (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 3) W) (χ : Bicolouring cs),
    ∃ hirr : IsIrreducible (CoxeterMatrix.I 3),
      P6TAB.Column ⟨Fin 2, CoxeterMatrix.I 3, W, cs, χ, hirr⟩ 10 5 7 70 36 ∧
      P6TAB.RankRow ⟨Fin 2, CoxeterMatrix.I 3, W, cs, χ, hirr⟩ 1000003 34 36) ∧
  (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 5) W) (χ : Bicolouring cs),
    ∃ hirr : IsIrreducible (CoxeterMatrix.I 5),
      P6TAB.Column ⟨Fin 2, CoxeterMatrix.I 5, W, cs, χ, hirr⟩ 14 7 9 126 64 ∧
      P6TAB.RankRow ⟨Fin 2, CoxeterMatrix.I 5, W, cs, χ, hirr⟩ 1000003 62 64)

/-- The facts on `d_a`, `t^C_a = l_a - g^C_a` and the last columns that the print states before Lemma 3.14. -/
def TerminalVectors {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  (∀ a, ¬ SUP1.Terminal χ a → lpt χ (Rphi χ a) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lpt χ a)) ∧
  (∀ a, SUP1.Terminal χ a → lpt χ (Rphi χ a) = -lpt χ a ∧ dvec χ a = 0 ∧
    (a ∈ aPos cs → (∀ b ∈ aPos cs, beta χ a b = F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b)) ∧
      ∀ C ∈ clusters χ, ∀ g, IsG χ C a g → lpt χ a - g = 0)) ∧
  (∀ a ∈ aPos cs, ∀ g, IsG χ (first χ) a g → lpt χ a - g = 0) ∧
  ∀ a ∈ aPos cs, ∀ k, 0 ≤ dvec χ a k

/-- A homomorphism from the dihedral group `⟨R, S⟩` to `{1, -1}` with the values `(-1)^|•|` at `S` and `(-1)^|∘|` at `SR` has the
value `(-1)^n` at `R`. -/
def SignCharacter (Q : CoxFactor) : Prop :=
  ∀ r s : Equiv.Perm (LTJ.Vt Q), ∀ Sg : Subgroup.closure ({r, s} : Set (Equiv.Perm (LTJ.Vt Q))) →* ℤˣ,
    Sg ⟨s, Subgroup.subset_closure (by simp)⟩ = (-1) ^ (Finset.univ.filter fun i => Q.chi.colour i = true).card →
    Sg (⟨s, Subgroup.subset_closure (by simp)⟩ * ⟨r, Subgroup.subset_closure (by simp)⟩) =
      (-1) ^ (Finset.univ.filter fun i => Q.chi.colour i = false).card →
    Sg ⟨r, Subgroup.subset_closure (by simp)⟩ = (-1) ^ Fintype.card Q.B

/-- If `θ = η`, then `z` and `z⁻¹` have the same value; and `(z⁻¹ θ, η) = (θ, z η)`. -/
def OrderControl {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Prop :=
  ∀ (z : W) (θ η : B →₀ ℝ),
    F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η =
      F16.CoxeterMatrix.geometricForm M θ (F16.CoxeterSystem.geometricRepresentation cs z η) ∧
    F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs z⁻¹ θ) θ =
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs z θ) θ
end REM6

namespace HXREM6Aux
open private cluster_labels from Library.Steps.P6dom
open F1 F16 F18 P6V P6SEC3 Classical REM6 P6DIHBR
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem tab_ord (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k = m - 2) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I k) W)
    (χ : Bicolouring cs) : χ.order = m := by
  subst hk; exact HXP5P91Aux.order_eq hm cs χ
theorem tab_irr (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k = m - 2) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I k) W)
    (χ : Bicolouring cs) : IsIrreducible (CoxeterMatrix.I k) := by
  subst hk
  obtain ⟨F⟩ := exists_frame (m := m) hm cs χ
  exact irr F
theorem tab_cnt (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k = m - 2) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I k) W)
    (χ : Bicolouring cs) : Nat.card W = 2 * m ∧ (clusters χ).card = m + 2 := by
  subst hk
  have h := (P6DIHGEN.unitProof_P6DIHGEN m hm W cs χ).1
  exact ⟨h.1, h.2.1⟩

theorem tab_col (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k = m - 2) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I k) W)
    (χ : Bicolouring cs) (hirr : IsIrreducible (CoxeterMatrix.I k)) :
    P6TAB.Column ⟨Fin 2, CoxeterMatrix.I k, W, cs, χ, hirr⟩ (2 * m) m (m + 2) (2 * m * (m + 2)) ((m + 1) ^ 2) := by
  have ho := tab_ord m hm k hk W cs χ
  obtain ⟨h1, h2⟩ := tab_cnt m hm k hk W cs χ
  refine ⟨h1, ho, h2, ?_, ?_, ?_⟩
  · refine (HXP6TABAux.card_facets ⟨Fin 2, CoxeterMatrix.I k, W, cs, χ, hirr⟩).trans ?_
    change Nat.card W * (clusters χ).card = _
    rw [h1, h2]
  · intro o ho' ho1 θ η rk hrk
    have h := ((P6COUNT.unitProof_P6COUNT.1 (Fin 2) W (CoxeterMatrix.I k) cs hirr (by simp) χ).2 o ho' ho1 _ _ rk hrk).2.2
    rw [ho, Fintype.card_fin] at h
    exact h
  · change (m + 1) ^ Fintype.card (Fin 2) = _
    simp
theorem tab_rank (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k = m - 2) (W : Type) [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.I k) W) (χ : Bicolouring cs) (hirr : IsIrreducible (CoxeterMatrix.I k)) (r : ℕ)
    (hr : r + (m + 1) ^ 2 = 2 * m * (m + 2)) :
    P6TAB.RankRow ⟨Fin 2, CoxeterMatrix.I k, W, cs, χ, hirr⟩ p r ((m + 1) ^ 2) := by
  obtain ⟨-, h2, -, h4, -, h6⟩ := tab_col m hm k hk W cs χ hirr
  have h := P6TAB.unitProof_P6TAB.2 (ZMod p) ⟨Fin 2, CoxeterMatrix.I k, W, cs, χ, hirr⟩
  rw [h4, h2, h6] at h
  unfold P6TAB.RankRow
  rw [h4]
  constructor <;> omega

theorem dihedralColumns : DihedralColumns := by
  have : Fact (Nat.Prime 1000003) := ⟨by norm_num⟩
  constructor
  · intro W _ _ cs χ
    have hi := tab_irr 5 (by norm_num) 3 (by norm_num) W cs χ
    exact ⟨hi, tab_col 5 (by norm_num) 3 (by norm_num) W cs χ hi, tab_rank 1000003 5 (by norm_num) 3 (by norm_num) W cs χ hi 34 (by norm_num)⟩
  · intro W _ _ cs χ
    have hi := tab_irr 7 (by norm_num) 5 (by norm_num) W cs χ
    exact ⟨hi, tab_col 7 (by norm_num) 5 (by norm_num) W cs χ hi, tab_rank 1000003 7 (by norm_num) 5 (by norm_num) W cs χ hi 62 (by norm_num)⟩

theorem signCharacter (Q : CoxFactor) : SignCharacter Q := by
  intro r s Sg h1 h2
  rw [map_mul, h1] at h2
  have h3 : (Finset.univ.filter fun i => Q.chi.colour i = true).card + (Finset.univ.filter fun i => Q.chi.colour i = false).card =
      Fintype.card Q.B := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => Q.chi.colour i = true]
    congr 2
  rw [← h3, pow_add, ← h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem orderControl {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : OrderControl cs := by
  have h : ∀ (z : W) (θ η : B →₀ ℝ), F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η =
      F16.CoxeterMatrix.geometricForm M θ (F16.CoxeterSystem.geometricRepresentation cs z η) := fun z θ η => by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs z, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
  exact fun z θ η => ⟨h z θ η, by rw [h, F16.Glue.geometricForm_comm]⟩

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
theorem terminalVectors (hirr : IsIrreducible M) : TerminalVectors χ := by
  have key : ∀ C ∈ clusters χ, ∀ a, ∀ g, (∀ b ∈ C, beta χ a b = F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b)) → IsG χ C a g →
      lpt χ a - g = 0 := by
    intro C hC a g hb hg
    rw [HXP6SEC3Aux.isG_unique hirr hC hg (g' := lpt χ a) fun b hb' => by rw [hb b hb', F16.Glue.geometricForm_comm], sub_self]
  refine ⟨fun a h => HXP6SEC3Aux.l_N h, fun a h => ⟨HXP6SEC3Aux.l_T h, HXP6SEC3Aux.d_T h, fun ha => ?_⟩, fun a ha g hg => ?_, fun a ha k =>
    HXP6SEC3Aux.d_nonneg hirr ha k⟩
  · have hb : ∀ b ∈ aPos cs, beta χ a b = F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b) := fun b hb => by
      rw [HXP6SEC3Aux.beta_eq hirr ha hb, HXP6SEC3Aux.d_T h]; simp
    exact ⟨hb, fun C hC g hg => key C hC a g (fun b hb' => hb b (cluster_labels hC hb')) hg⟩
  · have hC := HXP6SEC3Aux.first_cluster (χ := χ) hirr
    refine key _ hC a g (fun b hb => ?_) hg
    rw [HXP6SEC3Aux.beta_eq hirr ha (cluster_labels hC hb)]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    have h0 := HXP6SEC3Aux.d_nonneg (χ := χ) hirr ha k
    have h1 : F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ (if χ.colour k = false then -simpleRoot k else simpleRoot k)) = dvec χ a k / 2 := by
      rw [HXP6SEC3Aux.first_last, HXP6SEC3Aux.lpt_neg, map_neg, HXP6SEC3Aux.pairL']; ring
    rw [h1, max_eq_left (by linarith), add_zero]
end
end HXREM6Aux

namespace REM6
open MvPolynomial NCCount C86 VI96

/-- `z = x₁ + i x₂` and `z̄ = x₁ - i x₂` as polynomials. -/
noncomputable def zz : MvPolynomial (Fin 2) ℂ := X 0 + C Complex.I * X 1
noncomputable def zc : MvPolynomial (Fin 2) ℂ := X 0 - C Complex.I * X 1
/-- `p₁ = (x, x)/2` and `p₂ = z³ + z̄³`. -/
noncomputable def pA (j : Fin 2) : MvPolynomial (Fin 2) ℂ := if j = 0 then C (1 / 2) * (X 0 ^ 2 + X 1 ^ 2) else zz ^ 3 + zc ^ 3
/-- `J`: the matrix of the partial derivatives of `p₁, p₂`. -/
noncomputable def JA (x : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j s => eval x (pderiv s (pA j))
/-- `B` on the space of orbits: `B(p₁, p₂) = J Jᵗ` as a matrix of polynomials in `p₁, p₂`. -/
noncomputable def BA (s : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![2 * s 0, 3 * s 1; 3 * s 1, 144 * s 0 ^ 2]
/-- `η`: the coefficient of `p₂` in `B`. -/
def etaA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 3; 3, 0]
/-- `Θ(x) = J(x)ᵗ U(π(x)) dp₁`, `U = η⁻¹ B`, for `M = 1`. -/
noncomputable def ThA (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (JA x).transpose.mulVec (((etaA⁻¹ * BA fun j => eval x (pA j))).mulVec ![1, 0])

/-- The two equivariant fields of degree `4` for `A₂` (the last sentences of the paragraph before Remark 9.6). -/
def TwoFields : Prop :=
  -- `z z̄ = 2 p₁`, and `B`, `η` are the matrices of the print
  (zz * zc = 2 * pA 0 ∧ (∀ x, JA x * (JA x).transpose = BA fun j => eval x (pA j)) ∧
    ∀ (s : Fin 2 → ℂ) (t : ℂ), BA ![s 0, s 1 + t] = BA s + t • etaA) ∧
  -- the `z`-component of `Θ` is `z⁴ + 3 z z̄³`
  (∀ x, ThA x 0 + Complex.I * ThA x 1 = eval x (zz ^ 4 + 3 * zz * zc ^ 3)) ∧
  -- the primitive derivation: `D p₁ = 0`, `D p₂ = 1`; it exists on the field of the rational functions and maps the coordinates
  -- `z⁴ + 2 z z̄³`, `z̄⁴ + 2 z̄ z³` to `(4/3) z`, `(4/3) z̄`, that is, the field to `4/3` of the Euler field
  (∀ (K : Type) [Field K] [Algebra (MvPolynomial (Fin 2) ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) K]
      [IsFractionRing (MvPolynomial (Fin 2) ℂ) K] (D : Derivation ℂ K K),
      D (algebraMap _ K (pA 0)) = 0 → D (algebraMap _ K (pA 1)) = 1 →
      D (algebraMap _ K (zz ^ 4 + 2 * zz * zc ^ 3)) = 4 / 3 * algebraMap _ K zz ∧
      D (algebraMap _ K (zc ^ 4 + 2 * zc * zz ^ 3)) = 4 / 3 * algebraMap _ K zc) ∧
  (∃ (E : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)) (δ : MvPolynomial (Fin 2) ℂ), δ ≠ 0 ∧
      E (pA 0) = 0 ∧ E (pA 1) = δ ∧ E (zz ^ 4 + 2 * zz * zc ^ 3) = C (4 / 3) * δ * zz ∧
      E (zc ^ 4 + 2 * zc * zz ^ 3) = C (4 / 3) * δ * zc) ∧
  -- the two fields are not proportional
  ∀ t : ℂ, zz ^ 4 + 3 * zz * zc ^ 3 ≠ C t * (zz ^ 4 + 2 * zz * zc ^ 3)

/-- Remark 9.5: `W` of type `I₂(5)` in the plane, `M = 1`, `w` with the eigenvalue `ω = exp(2πi/5)`. The element `w g` fixes `6`
elements of `Park_c(1)`, but `w ω² x = x` only for `x = 0`; so no bijection from the solutions of `Θ(x) = x` onto `Park_c(1)` carries
`w` to `w` and `x ↦ ω² x` to `g`. Such a `w` exists. -/
def RootOfUnity : Prop :=
  ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W), IsFinIrrRefl W → IsCoxeterElt W c → orderOf c = 5 →
    (∃ w : W, (∃ x ≠ 0, (cM W w).mulVec x = om W c 0 • x) ∧ ∃ x ≠ 0, (cM W w).mulVec x = (om W c 0)⁻¹ • x) ∧
    ∀ w : W, (∃ x ≠ 0, (cM W w).mulVec x = om W c 0 • x) →
      Set.ncard {a | a ∈ RPark W c 1 ∧ Ract W w (Rgen W c a) = a} = 6 ∧
      (∀ x : Fin 2 → ℂ, (cM W w).mulVec (om W c 0 ^ 2 • x) = x → x = 0) ∧
      ∀ θ : Fin 2 → MvPolynomial (Fin 2) ℂ, Sys W c 0 θ →
        ¬ ∃ Φ : (Fin 2 → ℂ) → Set W × (Fin 2 → W), Set.BijOn Φ (VT θ) (RPark W c 1) ∧
          (∀ (w : W), ∀ x ∈ VT θ, Φ ((cM W w).mulVec x) = Ract W w (Φ x)) ∧
          ∀ x ∈ VT θ, om W c 0 ^ 2 • x ∈ VT θ ∧ Φ (om W c 0 ^ 2 • x) = Rgen W c (Φ x)
end REM6

namespace HXREM6Aux
open MvPolynomial NCCount C86 VI96 REM6

theorem cI : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq]; simp
theorem c2 : (C (1 / 2) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
  rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
theorem zzc : zz * zc = 2 * pA 0 := by
  unfold zz zc pA; rw [if_pos rfl]
  linear_combination (-(X 1 ^ 2 : MvPolynomial (Fin 2) ℂ)) * cI - (X 0 ^ 2 + X 1 ^ 2) * c2
theorem dz (s : Fin 2) : pderiv s zz = if s = 0 then 1 else C Complex.I := by
  unfold zz; fin_cases s <;> simp [pderiv_X, Pi.single_apply]
theorem dc (s : Fin 2) : pderiv s zc = if s = 0 then 1 else -C Complex.I := by
  unfold zc; fin_cases s <;> simp [pderiv_X, Pi.single_apply]
theorem ja (x : Fin 2 → ℂ) : JA x = !![x 0, x 1; 3 * (x 0 + Complex.I * x 1) ^ 2 + 3 * (x 0 - Complex.I * x 1) ^ 2,
    3 * Complex.I * ((x 0 + Complex.I * x 1) ^ 2 - (x 0 - Complex.I * x 1) ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JA, pA, Derivation.leibniz_pow, dz, dc, zz, zc, pderiv_X, Pi.single_apply, map_ofNat] <;> ring
theorem ba (x : Fin 2 → ℂ) : (BA fun j => eval x (pA j)) = !![x 0 ^ 2 + x 1 ^ 2, 3 * ((x 0 + Complex.I * x 1) ^ 3 + (x 0 - Complex.I * x 1) ^ 3);
    3 * ((x 0 + Complex.I * x 1) ^ 3 + (x 0 - Complex.I * x 1) ^ 3), 36 * (x 0 ^ 2 + x 1 ^ 2) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BA, pA, zz, zc] <;> ring
theorem eta_inv : etaA⁻¹ = !![0, 1 / 3; 1 / 3, 0] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [etaA, Matrix.mul_apply]

theorem twoFields : TwoFields := by
  have hI := Complex.I_sq
  refine ⟨⟨zzc, fun x => ?_, fun s t => ?_⟩, fun x => ?_, ?_, ?_, ?_⟩
  · rw [ja, ba]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination (0 : ℂ) * hI
    · linear_combination (0 : ℂ) * hI
    · linear_combination (x 0 ^ 2 * x 1 ^ 2 * (144 * Complex.I ^ 2 - 72) + 36 * x 1 ^ 4 * (Complex.I ^ 2 - 1)) * hI
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [BA, etaA] <;> ring
  · unfold ThA
    rw [ja, ba, eta_inv]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zz, zc]
    linear_combination (2 * x 0 ^ 2 * x 1 ^ 2 + 4 * x 0 ^ 3 * x 1 * Complex.I + 2 * Complex.I ^ 2 * x 1 ^ 4) * hI
  · intro K _ _ _ _ _ D h1 h2
    have e1 : algebraMap (MvPolynomial (Fin 2) ℂ) K zz * algebraMap _ K zc = 2 * algebraMap _ K (pA 0) := by
      rw [← map_mul, zzc, map_mul, map_ofNat]
    have e2 : algebraMap (MvPolynomial (Fin 2) ℂ) K (pA 1) = algebraMap _ K zz ^ 3 + algebraMap _ K zc ^ 3 := by
      unfold pA; rw [if_neg (by decide), map_add, map_pow, map_pow]
    have h3 := congrArg D e1
    rw [e2] at h2
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, smul_eq_mul, h1, map_ofNat, nsmul_eq_mul] at h2 h3
    have hz : D (2 : K) = 0 := by exact_mod_cast D.map_natCast 2
    have c0 : (algebraMap ℂ K) 3 = 3 := map_ofNat _ 3
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    simp only [map_add, map_mul, map_pow, map_ofNat, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hz] at h2 h3 ⊢
    set z := algebraMap (MvPolynomial (Fin 2) ℂ) K zz
    set y := algebraMap (MvPolynomial (Fin 2) ℂ) K zc
    push_cast at h2 h3 ⊢
    constructor
    · linear_combination (4 / 3 * z) * h2 + (-4 * y ^ 2 + 6 * y ^ 2) * h3
    · linear_combination (4 / 3 * y) * h2 + (-4 * z ^ 2 + 6 * z ^ 2) * h3
  · let E : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) := mkDerivation ℂ ![C Complex.I * X 1, -(C Complex.I * X 0)]
    have E0 : E (X 0) = C Complex.I * X 1 := by simp [E, mkDerivation_X]
    have E1 : E (X 1) = -(C Complex.I * X 0) := by simp [E, mkDerivation_X]
    have EI : E (C Complex.I) = 0 := by simp [E]
    have Eh : E (C (1 / 2)) = 0 := E.map_algebraMap _
    have E2 : E (2 : MvPolynomial (Fin 2) ℂ) = 0 := by exact_mod_cast E.map_natCast 2
    have Ez : E zz = zz := by
      unfold zz; rw [map_add, E.leibniz, E0, E1, EI]; simp only [smul_eq_mul, mul_zero, add_zero]
      linear_combination (-X 0 : MvPolynomial (Fin 2) ℂ) * cI
    have Ec : E zc = -zc := by
      unfold zc; rw [map_sub, E.leibniz, E0, E1, EI]; simp only [smul_eq_mul, mul_zero, add_zero]
      linear_combination (X 0 : MvPolynomial (Fin 2) ℂ) * cI
    have c3 : (C (4 / 3) : MvPolynomial (Fin 2) ℂ) * 3 = 4 := by
      rw [show (3 : MvPolynomial (Fin 2) ℂ) = C 3 from (map_ofNat C 3).symm, ← C_mul]; norm_num [map_ofNat]
    refine ⟨E, 3 * (zz ^ 3 - zc ^ 3), fun h => ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg (eval ![1, 1]) h
      simp [zz, zc] at h1
      have h2 : Complex.I * 4 = 0 := by linear_combination h1 - 2 * Complex.I * hI
      simp at h2
    · unfold pA; rw [if_pos rfl]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Eh, E0, E1, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    · unfold pA; rw [if_neg (by decide)]
      simp only [Derivation.leibniz_pow, map_add, Ez, Ec, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    · simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Ez, Ec, E2, smul_eq_mul, nsmul_eq_mul]
      push_cast; linear_combination (-(zz ^ 3 - zc ^ 3) * zz) * c3
    · simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Ez, Ec, E2, smul_eq_mul, nsmul_eq_mul]
      push_cast; linear_combination (-(zz ^ 3 - zc ^ 3) * zc) * c3
  · intro t ht
    have h1 := congrArg (eval ![1, 0]) ht
    have h2 := congrArg (eval ![0, 1]) ht
    simp [zz, zc, map_ofNat] at h1 h2
    have h3 : t = 4 / 3 := by linear_combination (-1 / 3 : ℂ) * h1
    subst h3
    have h4 : (2 / 3 : ℂ) = 0 := by linear_combination (-1 : ℂ) * h2 - (1 / 3 : ℂ) * (Complex.I ^ 2 - 1) * hI
    norm_num at h4

section Root
open Matrix NCL
variable {W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))} {c : W}

theorem om5 (h5 : orderOf c = 5) : IsPrimitiveRoot (om W c 0) 5 := by
  unfold om
  rw [h5]
  have := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  convert this using 2
  push_cast; ring

theorem cM_conj (w : W) {x : Fin 2 → ℂ} {s : ℂ} (h : cM W w *ᵥ x = s • x) : cM W w *ᵥ (star x) = star s • star x := by
  have h1 : (cM W w).map (starRingEnd ℂ) = cM W w := by
    rw [cM_mat]; ext i j; simp only [Matrix.map_apply]; exact Complex.conj_ofReal _
  have h2 := congrArg star h
  rw [star_smul] at h2
  rw [← h2]
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← h1]
  rfl

theorem cM_inj {w : W} (h : cM W w = 1) : w = 1 := by
  rw [cM_mat] at h
  have h1 : matH W w = 1 := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply] at this
    apply (algebraMap ℝ ℂ).injective
    rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro x
  have h2 := NCL.mat_ofLp w.1 x
  change matH W w *ᵥ x.ofLp = _ at h2
  rw [h1, Matrix.one_mulVec] at h2
  exact (WithLp.ofLp_injective 2 h2).symm

theorem cM_pow (w : W) (k : ℕ) : cM W (w ^ k) = cM W w ^ k := by
  induction k with
  | zero => simp [cM_one]
  | succ k ih => rw [pow_succ, pow_succ, cM_mul, ih]

theorem eig_two (A : Matrix (Fin 2) (Fin 2) ℂ) {a b d : ℂ} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) {x y v : Fin 2 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : v ≠ 0) (h1 : A *ᵥ x = a • x) (h2 : A *ᵥ y = b • y) (h3 : A *ᵥ v = d • v) : False := by
  have hr : ∀ {s : ℂ} {u : Fin 2 → ℂ}, u ≠ 0 → A *ᵥ u = s • u → s ∈ A.charpoly.roots := fun {s u} hu h => by
    rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨u, hu, ?_⟩
    rw [Matrix.sub_mulVec, h, sub_eq_zero]
    funext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hs : ({a, b, d} : Finset ℂ) ⊆ A.charpoly.roots.toFinset := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Multiset.mem_toFinset]
    rcases hs with rfl | rfl | rfl
    · exact hr hx h1
    · exact hr hy h2
    · exact hr hv h3
  have h4 := (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd] at h4
  omega
theorem om_star (h5 : orderOf c = 5) : star (om W c 0) = (om W c 0)⁻¹ := by
  have h := Complex.norm_eq_one_of_pow_eq_one (om5 h5).pow_eq_one (by norm_num)
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem star_ne {x : Fin 2 → ℂ} (h : x ≠ 0) : star x ≠ 0 := fun h' => h (star_eq_zero.mp h')

theorem exists_rot (h5 : orderOf c = 5) : ∃ w : W, ∃ x ≠ 0, cM W w *ᵥ x = om W c 0 • x := by
  set ω := om W c 0 with hω
  have hp := om5 h5
  rw [← hω] at hp
  set A := cM W c with hA
  have hA5 : A ^ 5 = 1 := by rw [hA, ← cM_pow, ← h5, pow_orderOf_eq_one, cM_one]
  have hA1 : A ≠ 1 := fun h => by
    have := cM_inj h
    rw [this, orderOf_one] at h5; omega
  let P : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j => ∑ k ∈ Finset.range 5, (ω ^ (4 * j * k)) • A ^ k
  have hw5 : ω ^ 5 = 1 := hp.pow_eq_one
  have hAP : ∀ j, A * P j = ω ^ j • P j := by
    intro j
    simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_add, smul_add, mul_smul_comm, smul_smul, ← pow_succ', ← pow_add]
    rw [show (4 : ℕ) + 1 = 5 from rfl, hA5]
    have e : ∀ m, ω ^ (m + 5 * j) = ω ^ m := fun m => by rw [pow_add, pow_mul, hw5, one_pow, mul_one]
    rw [show j + 4 * j * 1 = 0 + 5 * j by ring, show j + 4 * j * 2 = 4 * j * 1 + 5 * j by ring, show j + 4 * j * 3 = 4 * j * 2 + 5 * j by ring,
      show j + 4 * j * 4 = 4 * j * 3 + 5 * j by ring, e, e, e, e]
    simp only [mul_zero, add_zero, pow_zero, one_smul, zero_add, pow_one]
    have e2 : ω ^ (4 * j * 4) = ω ^ j := by rw [show 4 * j * 4 = j + 5 * (3 * j) by ring, pow_add, pow_mul, hw5, one_pow, mul_one]
    rw [e2]; abel
  have hsum : P 0 + P 1 + P 2 + P 3 + P 4 = (5 : ℂ) • 1 := by
    have hg : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
      have := hp.geom_sum_eq_zero (by norm_num)
      simpa [Finset.sum_range_succ] using this
    have r : ∀ (a b q : ℕ), a = b + 5 * q → ω ^ a = ω ^ b := fun a b q h => by rw [h, pow_add, pow_mul, hw5, one_pow, mul_one]
    simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_zero, zero_mul, one_smul]
    rw [r (4 * 1 * 2) 3 1 rfl, r (4 * 1 * 3) 2 2 rfl, r (4 * 1 * 4) 1 3 rfl, r (4 * 2 * 3) 4 4 rfl, r (4 * 2 * 4) 2 6 rfl,
      r (4 * 3 * 3) 1 7 rfl, r (4 * 3 * 4) 3 9 rfl, r (4 * 4 * 4) 4 12 rfl]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_one]
    linear_combination (A a b + (A ^ 2) a b + (A ^ 3) a b + (A ^ 4) a b) * hg
  by_cases h0 : P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0 ∧ P 4 = 0
  · exfalso; apply hA1
    obtain ⟨e1, e2, e3, e4⟩ := h0
    rw [e1, e2, e3, e4, add_zero, add_zero, add_zero, add_zero] at hsum
    have := hAP 0
    rw [hsum, pow_zero, one_smul, mul_smul_comm, mul_one] at this
    exact smul_right_injective _ (by norm_num : (5 : ℂ) ≠ 0) this
  · have h1 : ∃ j k : ℕ, P j ≠ 0 ∧ ω ^ (j * k) = ω := by
      have e : ∀ m, ω ^ (1 + 5 * m) = ω := fun m => by rw [pow_add, pow_mul, hw5, one_pow, mul_one, pow_one]
      by_cases e1 : P 1 = 0
      · by_cases e2 : P 2 = 0
        · by_cases e3 : P 3 = 0
          · exact ⟨4, 4, fun e4 => h0 ⟨e1, e2, e3, e4⟩, e 3⟩
          · exact ⟨3, 2, e3, e 1⟩
        · exact ⟨2, 3, e2, e 1⟩
      · exact ⟨1, 1, e1, e 0⟩
    obtain ⟨j, k, hj, hjk⟩ := h1
    have h2 : ∃ v, P j *ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hj (Matrix.ext_of_mulVec_single fun i => by rw [h, Matrix.zero_mulVec])
    obtain ⟨v, hv⟩ := h2
    refine ⟨c ^ k, P j *ᵥ v, hv, ?_⟩
    have h3 : A *ᵥ (P j *ᵥ v) = ω ^ j • (P j *ᵥ v) := by rw [Matrix.mulVec_mulVec, hAP, Matrix.smul_mulVec]
    have h4 : ∀ k : ℕ, A ^ k *ᵥ (P j *ᵥ v) = ω ^ (j * k) • (P j *ᵥ v) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h3, smul_smul, ← pow_add]; congr 2
    rw [cM_pow, h4, hjk]

theorem only_zero (h5 : orderOf c = 5) {w : W} {x : Fin 2 → ℂ} (hx : x ≠ 0) (h : cM W w *ᵥ x = om W c 0 • x) (y : Fin 2 → ℂ)
    (hy : cM W w *ᵥ (om W c 0 ^ 2 • y) = y) : y = 0 := by
  by_contra h0
  have hp := om5 h5
  have hne : om W c 0 ≠ 0 := hp.ne_zero (by norm_num)
  have h1 : cM W w *ᵥ y = (om W c 0) ^ 3 • y := by
    have e : (om W c 0) ^ 3 • (cM W w *ᵥ (om W c 0 ^ 2 • y)) = cM W w *ᵥ y := by
      rw [Matrix.mulVec_smul, smul_smul, ← pow_add, hp.pow_eq_one, one_smul]
    rw [← e, hy]
  have h2 := cM_conj w h
  have e4 : star (om W c 0) = om W c 0 ^ 4 := by
    rw [om_star h5]
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hp.pow_eq_one])).symm
  rw [e4] at h2
  have hd : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → om W c 0 ^ i ≠ om W c 0 ^ j := fun i j hi hj hij h => hij (hp.pow_inj hi hj h)
  refine eig_two (cM W w) (a := om W c 0) ?_ ?_ ?_ hx (star_ne hx) h0 h h2 h1
  · simpa using hd 1 4 (by norm_num) (by norm_num) (by norm_num)
  · exact hd 4 3 (by norm_num) (by norm_num) (by norm_num)
  · simpa using hd 1 3 (by norm_num) (by norm_num) (by norm_num)
theorem dim_one (h5 : orderOf c = 5) {w : W} {x : Fin 2 → ℂ} (hx : x ≠ 0) (h : cM W w *ᵥ x = om W c 0 • x) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w - (om W c 0)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)))) = 1 := by
  have hp := om5 h5
  have hm : ∀ y, y ∈ LinearMap.ker (Matrix.toLin' (cM W w - (om W c 0)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ↔ cM W w *ᵥ y = (om W c 0)⁻¹ • y := fun y => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have h2 := cM_conj w h
  rw [om_star h5] at h2
  set E := LinearMap.ker (Matrix.toLin' (cM W w - (om W c 0)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) with hE
  have h1 : 0 < Module.finrank ℂ E := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨star x, (hm _).mpr h2⟩, fun h' => star_ne hx (congrArg Subtype.val h')⟩
  have h3 : Module.finrank ℂ E ≠ 2 := by
    intro h3
    have h4 : E = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h3, Module.finrank_fin_fun])
    have h5' := (hm x).mp (by rw [h4]; trivial)
    rw [h] at h5'
    have h6 : (om W c 0 - (om W c 0)⁻¹) • x = 0 := by rw [sub_smul, h5', sub_self]
    rcases smul_eq_zero.mp h6 with h7 | h7
    · have h8 : om W c 0 ^ 2 = 1 := by
        have := sub_eq_zero.mp h7
        rw [pow_two]; nth_rewrite 2 [this]; exact mul_inv_cancel₀ (hp.ne_zero (by norm_num))
      have := (hp.pow_eq_one_iff_dvd 2).mp h8
      omega
    · exact hx h7
  have h4 : Module.finrank ℂ E ≤ 2 := (Submodule.finrank_le E).trans_eq (Module.finrank_fin_fun ℂ)
  omega

theorem fixed_count (h5 : orderOf c = 5) {θ : Fin 2 → MvPolynomial (Fin 2) ℂ} (hS : Sys W c 0 θ) {w : W} {x : Fin 2 → ℂ} (hx : x ≠ 0)
    (h : cM W w *ᵥ x = om W c 0 • x) : Set.ncard {y | y ∈ VT θ ∧ cM W w *ᵥ (om W c 0 • y) = y} = 6 := by
  obtain ⟨h1, h2, -, h3, -, h5'⟩ := hS
  have hp := om5 h5
  have hne : om W c 0 ≠ 0 := hp.ne_zero (by norm_num)
  have hV : ∀ x, x ∈ VT θ ↔ ∀ i, eval x (θ i) = x i := fun x => by simp [VT, sub_eq_zero]
  have hm : ∀ y, y ∈ LinearMap.ker (Matrix.toLin' (cM W w - (om W c 0)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ↔ cM W w *ᵥ y = (om W c 0)⁻¹ • y := fun y => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have h16 : ∀ i, (θ i).IsHomogeneous (5 + 1) := fun i => by have := h1 i; rwa [h5, zero_add, one_mul] at this
  have hsim : ∀ x : Fin 2 → ℂ, (∀ t, eval x (θ t) = x t) → ∀ x' : Fin 2 → ℂ, (∀ t, ∑ j, eval x (pderiv j (θ t)) * x' j = x' t) → x' = 0 := by
    intro x hx x' hx'
    refine Matrix.eq_zero_of_mulVec_eq_zero (h5' x ((hV x).mpr hx)) (funext fun t => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sub, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero]
    rw [hx', Finset.sum_eq_single t]
    · simp
    · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
    · simp
  suffices hE : ∀ x ∈ LinearMap.ker (Matrix.toLin' (cM W w - (om W c 0)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))), (fun t => eval x (θ t)) ∈
      LinearMap.ker (Matrix.toLin' (cM W w - (om W c 0)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) by
    have hcount := NCBez.bez_sub θ (5 + 1) (by omega) h16 h2 hsim
      (LinearMap.ker (Matrix.toLin' (cM W w - (om W c 0)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)))) hE
    rw [dim_one h5 hx h] at hcount
    refine Eq.trans ?_ hcount
    congr 1; ext y
    change (y ∈ VT θ ∧ _) ↔ (y ∈ LinearMap.ker _ ∧ ∀ t, _)
    rw [hm, hV, and_comm, Matrix.mulVec_smul]
    refine and_congr_left fun _ => ⟨fun e => ?_, fun e => by rw [e, smul_smul, mul_inv_cancel₀ hne, one_smul]⟩
    rw [eq_inv_smul_iff₀ hne]; exact e
  · intro x hx
    rw [hm] at hx ⊢
    funext i
    have e1 := h3 w x i
    have e6 : (om W c 0)⁻¹ ^ 5 = 1 := by rw [inv_pow, hp.pow_eq_one, inv_one]
    rw [hx, NCL.Dat.hom_eval (h16 i), pow_succ, e6, one_mul] at e1
    exact e1.symm

theorem rootOfUnity : RootOfUnity := by
  intro W c hW hc h5
  have := hW.fin
  refine ⟨?_, fun w ⟨x, hx, h⟩ => ⟨?_, only_zero h5 hx h, fun θ hθ => ?_⟩⟩
  · obtain ⟨w, x, hx, h⟩ := exists_rot h5
    refine ⟨w, ⟨x, hx, h⟩, star x, star_ne hx, ?_⟩
    have := cM_conj w h; rwa [om_star h5] at this
  all_goals obtain ⟨θ', hS, ⟨Φ, h1, h2, h3⟩, -⟩ := unit_VI96MOD 2 W c 0 hW hc
  all_goals
    have key : Set.ncard {a | a ∈ RPark W c 1 ∧ Ract W w (Rgen W c a) = a} = 6 := by
      rw [← fixed_count h5 hS hx h]
      have e : {a | a ∈ RPark W c 1 ∧ Ract W w (Rgen W c a) = a} = Φ '' {y | y ∈ VT θ' ∧ cM W w *ᵥ (om W c 0 • y) = y} := by
        ext a
        constructor
        · rintro ⟨ha, hf⟩
          obtain ⟨y, hy, rfl⟩ := h1.surjOn ha
          refine ⟨y, ⟨hy, h1.injOn (h2 w _ (h3 y hy).1).1 hy ?_⟩, rfl⟩
          rw [(h2 w _ (h3 y hy).1).2, (h3 y hy).2, hf]
        · rintro ⟨y, ⟨hy, hf⟩, rfl⟩
          exact ⟨h1.mapsTo hy, by rw [← (h3 y hy).2, ← (h2 w _ (h3 y hy).1).2, hf]⟩
      rw [e]; exact Set.InjOn.ncard_image fun a ha b hb hab => h1.injOn ha.1 hb.1 hab
  · exact key
  · rintro ⟨Ψ, k1, k2, k3⟩
    have e : {a | a ∈ RPark W c 1 ∧ Ract W w (Rgen W c a) = a} ⊆ {Ψ 0} := by
      rintro a ⟨ha, hf⟩
      obtain ⟨y, hy, rfl⟩ := k1.surjOn ha
      have hy0 : y = 0 := by
        apply only_zero h5 hx h y
        rw [← (k3 y hy).2, ← k2 w _ (k3 y hy).1] at hf
        refine k1.injOn ?_ hy hf
        have hV : ∀ x, x ∈ VT θ ↔ ∀ i, eval x (θ i) = x i := fun x => by simp [VT, sub_eq_zero]
        rw [hV]
        intro i
        rw [hθ.2.2.2.1 w]
        change _ = ∑ j, cM W w i j * (om W c 0 ^ 2 • y) j
        exact Finset.sum_congr rfl fun j _ => by rw [(hV _).mp (k3 y hy).1 j]
      rw [hy0]; rfl
    have := Set.ncard_le_ncard e (Set.finite_singleton _)
    rw [key, Set.ncard_singleton] at this
    omega
end Root
end HXREM6Aux

namespace REM6
open F1 F16 Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- For `W = A₂` and a reflection `u` the nonempty faces fixed by `T = F ∘ u` are one vertex and two edges whose two ends `T` exchanges,
and `K(F, u)` is three points. -/
def FixedFacesA2 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  ∀ (F : Refl) (u : W), cs.IsReflection u →
    ∃ (v a₁ b₁ a₂ b₂ : CPFVtx (Fin 2)), a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ ({a₁, b₁} : Finset (CPFVtx (Fin 2))) ≠ {a₂, b₂} ∧
      (Tmap χ F u a₁ = b₁ ∧ Tmap χ F u b₁ = a₁ ∧ Tmap χ F u a₂ = b₂ ∧ Tmap χ F u b₂ = a₂) ∧
      (∀ s, (s ∈ cpf cs χ ∧ s ≠ ∅ ∧ s.image (Tmap χ F u) = s) ↔ s = {v} ∨ s = {a₁, b₁} ∨ s = {a₂, b₂}) ∧
      ∀ A, A ∈ Kfw cs χ F u ↔ A = ∅ ∨ A = {⟨{v}⟩} ∨ A = {⟨{a₁, b₁}⟩} ∨ A = {⟨{a₂, b₂}⟩}
end REM6

namespace HXREM6Aux
open F1 F16 P6V Classical REM6 P6DIHBR
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder P6V.rootOrder
open private extend_face from Library.Steps.P6dom
set_option maxHeartbeats 1000000

theorem gamma_sub {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {C D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ) (h : C ⊆ D) : C ∈ gammaC χ := by
  unfold gammaC at hD ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
  exact ⟨h.trans hD.1, fun a ha b hb => hD.2 a (h ha) b (h hb)⟩

/-- The orbit complex when the fixed nonempty faces form an antichain. -/
theorem orbit_antichain {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} {P : Finset V → Prop} (h0 : ∅ ∈ Y)
    (h : ∀ s, (s ∈ Y ∧ s ≠ ∅ ∧ s.image T = s) ↔ P s) (ha : ∀ s s', P s → P s' → s ⊆ s' → s = s') (A : Finset (AtomOf V)) :
    A ∈ orbitC Y T ↔ A = ∅ ∨ ∃ s, P s ∧ A = {⟨s⟩} := by
  have hat : ∀ s, s ∈ atoms Y T ↔ P s := by
    intro s
    unfold atoms
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3, -⟩; exact (h s).1 ⟨h1, h2.ne_empty, h3⟩
    · intro hs
      obtain ⟨h1, h2, h3⟩ := (h s).2 hs
      exact ⟨h1, Finset.nonempty_iff_ne_empty.2 h2, h3, fun t ht hts hn hT => ha t s ((h t).1 ⟨ht, hn.ne_empty, hT⟩) hs hts⟩
  have hmem : ∀ x : AtomOf V, x ∈ (atoms Y T).map (AtomOf.emb V) ↔ P x.val := by
    intro x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact (hat s).1 hs
    · intro hx; exact ⟨x.val, (hat _).2 hx, rfl⟩
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    · right
      have hP : ∀ y ∈ A, P y.val := fun y hy => (hmem y).1 (h1 hy)
      have hU : P (A.biUnion AtomOf.val) := by
        refine (h _).1 ⟨h2, ?_, ?_⟩
        · obtain ⟨-, h3, -⟩ := (h _).2 (hP x hx)
          obtain ⟨a, ha'⟩ := Finset.nonempty_iff_ne_empty.2 h3
          exact Finset.nonempty_iff_ne_empty.1 ⟨a, Finset.mem_biUnion.2 ⟨x, hx, ha'⟩⟩
        · rw [Finset.biUnion_image]
          exact Finset.biUnion_congr rfl fun y hy => ((h _).2 (hP y hy)).2.2
      have he : ∀ y ∈ A, y = ⟨A.biUnion AtomOf.val⟩ := fun y hy => by
        have := ha _ _ (hP y hy) hU (Finset.subset_biUnion_of_mem AtomOf.val hy)
        cases y; exact congrArg AtomOf.mk this
      refine ⟨_, hU, ?_⟩
      ext y; rw [Finset.mem_singleton]
      exact ⟨he y, fun hy => by rw [hy, ← he x hx]; exact hx⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨Finset.empty_subset _, by rw [Finset.biUnion_empty]; exact h0⟩
    · refine ⟨fun y hy => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hy; rw [hmem, hy]; exact hs
      · rw [Finset.singleton_biUnion]; exact ((h s).2 hs).1
section
variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.I 1) W} {χ : Bicolouring cs}
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
variable (F : Frame (m := 3) cs χ)

/-- The reflection of the labels, its fixed label and its fixed edge. -/
def sg5 : Refl → ZMod (3 + 2) → ZMod (3 + 2)
  | Refl.S => fun x => -x
  | Refl.SR => fun x => -2 - x
def x05 : Refl → ZMod (3 + 2)
  | Refl.S => 0
  | Refl.SR => -1
def e05 : Refl → ZMod (3 + 2)
  | Refl.S => 2
  | Refl.SR => 1

theorem sg_fix : ∀ f x, sg5 f x = x ↔ x = x05 f := by
  intro f; cases f <;> decide
theorem sg_e (f) : sg5 f (e05 f) = e05 f + 1 ∧ sg5 f (e05 f + 1) = e05 f := by cases f <;> decide
theorem sg_edge : ∀ f x, sg5 f x = x + 1 → x = e05 f := by
  intro f; cases f <;> decide

theorem zz5 : ∀ x : ZMod (3 + 2), x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide

/-- `S (L x) = L (-x)`. -/
theorem sL (x : ZMod (3 + 2)) : Sphi χ (F.L x) = F.L (-x) := by
  have hSS : ∀ y, Sphi χ (Sphi χ (F.L y)) = F.L y := fun y => F47.Shared.sphi_sphi cs χ (F.mem y)
  have h0 : Sphi χ (F.L 0) = F.L 0 := by rw [F.zero]; exact F44.Vert.sphi_white χ F.hw
  have h4 : Sphi χ (F.L 4) = F.L 1 := by
    rw [show (4 : ZMod (3 + 2)) = -1 from by decide, F.neg, F.one, F44.Vert.sphi_black_neg χ F.hb]
  have h1 : Sphi χ (F.L 1) = F.L 4 := by rw [← h4, hSS]
  have h2 : Sphi χ (F.L 2) = F.L 3 := by
    obtain ⟨y, hy⟩ := F.surj _ (F47.Shared.sphi_mem_aPos cs χ (F.mem 2))
    have e1 : Sphi χ (Rphi χ (F.L y)) = F.L 0 := by
      have h := F47.Shared.sr_sr cs χ (F.mem 0)
      rw [F.rot, zero_add, ← hy, F.rot] at h
      rw [F.rot]; exact h
    have e2 : Rphi χ (F.L y) = F.L 0 := by
      rw [← F47.Shared.sphi_sphi cs χ (F47.Shared.rphi_mem_aPos cs χ (F.mem y)), e1, h0]
    rw [F.rot] at e2
    have e3 : ∀ y : ZMod (3 + 2), y + 2 = 0 → y = 3 := by decide
    rw [← hy, e3 y (F.inj e2)]
  have h3 : Sphi χ (F.L 3) = F.L 2 := by rw [← h2, hSS]
  rcases zz5 x with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem vtx_verts (z : W) (x : ZMod (3 + 2)) : vtx χ z (F.L x) ∈ verts (cpf cs χ) := by
  refine (F44.Vert.mem_verts_cpf cs χ _).2 ⟨F.mem x, z * χ.prod false, ?_⟩
  rw [F16.Glue.geometricRepresentation_mul_apply]; rfl

theorem lab_ex {b : Bool} {i : Fin 2} (hc : χ.colour i = b) : (b = false → i = F.w) ∧ (b = true → i = F.b) := by
  have hwb : F.w ≠ F.b := fun h => by have h1 := F.hw; rw [h, F.hb] at h1; exact Bool.noConfusion h1
  rcases HXP5P91Aux.fin2_cases hwb i with rfl | rfl
  · refine ⟨fun _ => rfl, fun h => ?_⟩; rw [h, F.hw] at hc; exact absurd hc (by decide)
  · refine ⟨fun h => ?_, fun _ => rfl⟩; rw [h, F.hb] at hc; exact absurd hc (by decide)

theorem fxv (f : Refl) (z : W) (x : ZMod (3 + 2)) :
    Fx χ f (vtx χ z (F.L x)) = ⟨F.L (sg5 f x), if x = x05 f then σ z (v F x) else -σ z (v F x)⟩ := by
  cases f
  · refine (F44.sx_eq cs χ _ (vtx_verts F z x)).trans ?_
    have e : (∃ i, χ.colour i = false ∧ F.L x = -simpleRoot i) ↔ x = 0 := by
      constructor
      · rintro ⟨i, hi, h⟩
        rw [(lab_ex F hi).1 rfl, ← F.zero] at h; exact F.inj h
      · rintro rfl; exact ⟨F.w, F.hw, F.zero⟩
    refine congrArg₂ CPFVtx.mk (sL F x) ?_
    by_cases h : x = 0
    · exact (ite_eq_left (e.2 h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (fun h' => h (e.1 h'))).trans (ite_eq_right h).symm
  · refine (F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs (irr F) χ) _ (vtx_verts F z x)).2.trans ?_
    have e : (∃ i, χ.colour i = true ∧ F.L x = -simpleRoot i) ↔ x = -1 := by
      constructor
      · rintro ⟨i, hi, h⟩
        rw [(lab_ex F hi).2 rfl, ← F.neg] at h; exact F.inj h
      · rintro rfl; exact ⟨F.b, F.hb, F.neg⟩
    refine congrArg₂ CPFVtx.mk ?_ ?_
    · change Sphi χ (Rphi χ (F.L x)) = _
      rw [F.rot, sL]; congr 1; change _ = -2 - x; ring
    · by_cases h : x = -1
      · exact (ite_eq_left (e.2 h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right (fun h' => h (e.1 h'))).trans (ite_eq_right h).symm

/-- The element `g` with `-v_e = g v_{e+1}` and `-v_{e+1} = g v_e`. -/
noncomputable def g5 (χ : Bicolouring cs) : Refl → W
  | Refl.S => χ.prod false
  | Refl.SR => χ.prod true

theorem sq5 (b : Bool) (y : Fin 2 →₀ ℝ) : σ (χ.prod b) (σ (χ.prod b) y) = y := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

theorem g_edge (f : Refl) : σ (g5 χ f) (v F (e05 f + 1)) = -v F (e05 f) ∧ σ (g5 χ f) (v F (e05 f)) = -v F (e05 f + 1) := by
  have v2 : v F 2 = σ (χ.prod false) (v F 0) := by
    have h := v_shift F (n := 0) (by norm_num)
    have e0 : ((0 : ℕ) : ZMod (3 + 2)) = 0 := by decide
    have e2 : ((0 + 2 : ℕ) : ZMod (3 + 2)) = 2 := by decide
    rw [e0, e2, F16.Glue.geometricRepresentation_mul_apply, sb_zero F] at h; exact h
  have v3 : v F 3 = -v F 0 := by
    have h := v_neg_two F
    rwa [show (-2 : ZMod (3 + 2)) = 3 from by decide] at h
  have v4 : -v F 1 = σ (χ.prod false) (σ (χ.prod true) (v F 2)) := by
    have h := v_shift F (n := 2) (by norm_num)
    have e0 : ((2 : ℕ) : ZMod (3 + 2)) = 2 := by decide
    have e2 : ((2 + 2 : ℕ) : ZMod (3 + 2)) = -1 := by decide
    rw [e0, e2, F16.Glue.geometricRepresentation_mul_apply, v_neg_one F] at h; exact h
  cases f
  · change σ (χ.prod false) (v F (2 + 1)) = -v F 2 ∧ σ (χ.prod false) (v F 2) = -v F (2 + 1)
    rw [show (2 + 1 : ZMod (3 + 2)) = 3 from by decide, v3, v2, map_neg, sq5, neg_neg]
    exact ⟨rfl, rfl⟩
  · change σ (χ.prod true) (v F (1 + 1)) = -v F 1 ∧ σ (χ.prod true) (v F 1) = -v F (1 + 1)
    have h1 : σ (χ.prod true) (v F 2) = -v F 1 := by
      rw [← sq5 (χ := χ) false (σ (χ.prod true) (v F 2)), ← v4, map_neg, sw_one F]
    rw [show (1 + 1 : ZMod (3 + 2)) = 2 from by decide]
    refine ⟨h1, ?_⟩
    rw [← neg_neg (v F 1), ← h1, map_neg, sq5]

include F in
theorem eps_g5 (f : Refl) : eps (m := 3) cs (g5 χ f) = -1 := by
  cases f
  · exact eps_sw F
  · exact eps_sb F

/-- `T` on the vertices. -/
theorem tv (f : Refl) (u z : W) (x : ZMod (3 + 2)) :
    Tmap χ f u (vtx χ z (F.L x)) = ⟨F.L (sg5 f x), if x = x05 f then σ (u * z) (v F x) else -σ (u * z) (v F x)⟩ := by
  rw [← fxv F f (u * z) x]
  unfold Tmap
  congr 1
  unfold act vtx
  rw [F16.Glue.geometricRepresentation_mul_apply]

theorem tv_fix (f : Refl) (u z : W) : Tmap χ f u (vtx χ z (F.L (x05 f))) = vtx χ (u * z) (F.L (x05 f)) := by
  rw [tv, if_pos rfl, (sg_fix f _).2 rfl]; rfl
theorem e_ne (f) : e05 f ≠ x05 f ∧ e05 f + 1 ≠ x05 f := by cases f <;> decide
theorem tv_edge (f : Refl) (u z : W) : Tmap χ f u (vtx χ z (F.L (e05 f))) = vtx χ (u * z * g5 χ f) (F.L (e05 f + 1)) ∧
    Tmap χ f u (vtx χ z (F.L (e05 f + 1))) = vtx χ (u * z * g5 χ f) (F.L (e05 f)) := by
  obtain ⟨h1, h2⟩ := g_edge F f
  constructor
  · rw [tv, if_neg (e_ne f).1, (sg_e f).1]
    refine congrArg (CPFVtx.mk _) ?_
    rw [F16.Glue.geometricRepresentation_mul_apply cs (u * z)]
    change _ = σ (u * z) (σ (g5 χ f) (v F (e05 f + 1)))
    rw [h1, map_neg]
  · rw [tv, if_neg (e_ne f).2, (sg_e f).2]
    refine congrArg (CPFVtx.mk _) ?_
    rw [F16.Glue.geometricRepresentation_mul_apply cs (u * z)]
    change _ = σ (u * z) (σ (g5 χ f) (v F (e05 f)))
    rw [h2, map_neg]

/-! The group of order six. -/
include F in
theorem cube {g : W} (hg : eps (m := 3) cs g = 1) : g ^ 3 = 1 := by
  obtain ⟨k, rfl⟩ := even_form F hg
  rw [← pow_mul, mul_comm, pow_mul]
  have := pow_orderOf_eq_one (χ.prod false * χ.prod true)
  rw [order_c F] at this
  rw [this, one_pow]
include F in
theorem odd_sq {t : W} (ht : eps (m := 3) cs t = -1) : t * t = 1 := by
  rcases c_form F t with ⟨k, h | h⟩
  · exfalso
    rw [h, map_zpow, eps_c F, one_zpow] at ht
    exact absurd ht (by decide)
  · have hw := F44.Bridge.prod_mul_self cs χ false
    have hb := F44.Bridge.prod_mul_self cs χ true
    have h1 : χ.prod false * (χ.prod false * χ.prod true) * (χ.prod false)⁻¹ = (χ.prod false * χ.prod true)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hw, inv_eq_of_mul_eq_one_right hb, ← mul_assoc, hw, one_mul]
    have h2 := conj_zpow (i := k) (a := χ.prod false) (b := χ.prod false * χ.prod true)
    rw [h1, inv_zpow] at h2
    have h3 : χ.prod false * (χ.prod false * χ.prod true) ^ k = ((χ.prod false * χ.prod true) ^ k)⁻¹ * χ.prod false := by
      rw [h2]; group
    rw [h, mul_assoc, ← mul_assoc (χ.prod false), h3, mul_assoc _⁻¹, hw, mul_one, mul_inv_cancel]

include F in
/-- Two odd elements `u, t`: the solutions `z` of `z⁻¹ u z = t` are `z₀` and `z₀ t`. -/
theorem conj_sol {u t : W} (hu : eps (m := 3) cs u = -1) (ht : eps (m := 3) cs t = -1) :
    ∃ z₀ : W, ∀ z : W, z⁻¹ * u * z = t ↔ z = z₀ ∨ z = z₀ * t := by
  have huu := odd_sq F hu
  have htt := odd_sq F ht
  have hut : eps (m := 3) cs (u * t) = 1 := by rw [map_mul, hu, ht]; decide
  have h3 := cube F hut
  have ui : u⁻¹ = u := inv_eq_of_mul_eq_one_right huu
  have ti : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
  have hz : u * (u * t * (u * t)) = u * t * (u * t) * t := by
    have e : u * t * (u * t) * (u * t) = 1 := by rw [← h3, pow_succ, pow_two]
    have e2 : u * t * (u * t) = t * u := by
      have := eq_inv_of_mul_eq_one_left e
      rw [this, mul_inv_rev, ti, ui]
    rw [e2, ← mul_assoc]
    have e3 : u * t * u = t * u * t := by
      have h := congrArg (fun q => q * u⁻¹) e2
      simp only [ui] at h
      calc u * t * u = (u * t * (u * t)) * t⁻¹ := by group
        _ = t * u * t := by rw [e2, ti]
    exact e3
  have cent : ∀ g : W, t * g = g * t → g = 1 ∨ g = t := by
    have even : ∀ g : W, eps (m := 3) cs g = 1 → t * g = g * t → g = 1 := by
      intro g hg hc
      have h1 := cube F hg
      have hgt : eps (m := 3) cs (g * t) = -1 := by rw [map_mul, hg, ht]; decide
      have h2 := odd_sq F hgt
      have h4 : g * g = 1 := by
        calc g * g = g * (t * t) * g := by rw [htt, mul_one]
          _ = g * t * (t * g) := by group
          _ = 1 := by rw [hc, h2]
      calc g = g ^ 3 * (g * g)⁻¹ := by group
        _ = 1 := by rw [h1, h4]; group
    intro g hc
    rcases Int.units_eq_one_or (eps (m := 3) cs g) with hg | hg
    · exact Or.inl (even g hg hc)
    · right
      have h1 : eps (m := 3) cs (g * t) = 1 := by rw [map_mul, hg, ht]; decide
      have h2 := even (g * t) h1 (by rw [← mul_assoc, hc])
      rw [eq_inv_of_mul_eq_one_left h2, ti]
  refine ⟨u * t * (u * t), fun z => ?_⟩
  set z₀ := u * t * (u * t) with hz0
  have h0 : z₀⁻¹ * u * z₀ = t := by rw [mul_assoc, hz, inv_mul_cancel_left]
  constructor
  · intro h
    have hc : t * (z₀⁻¹ * z) = z₀⁻¹ * z * t := by
      rw [← h]; nth_rewrite 1 [h, ← h0]; group
    rcases cent _ hc with h1 | h1
    · left; exact (inv_mul_eq_one.mp h1).symm
    · right; rw [← h1, mul_inv_cancel_left]
  · rintro (rfl | rfl)
    · exact h0
    · calc (z₀ * t)⁻¹ * u * (z₀ * t) = t⁻¹ * (z₀⁻¹ * u * z₀) * t := by group
        _ = t := by rw [h0]; group

include F in
theorem face5 {s : Finset (CPFVtx (Fin 2))} : (s ∈ cpf cs χ ∧ s ≠ ∅) ↔
    ∃ (x : ZMod (3 + 2)) (z : W), s = {vtx χ z (F.L x)} ∨ s = {vtx χ z (F.L x), vtx χ z (F.L (x + 1))} := by
  constructor
  · rintro ⟨hs, hne⟩
    obtain ⟨C, hC, z, rfl⟩ := P6DIHLINK.cpf_iff.1 hs
    obtain ⟨D, hD, hCD⟩ := extend_face hC
    obtain ⟨x, rfl⟩ := (mem_clusters F).1 hD
    have hsub : ∀ a ∈ C, a = F.L x ∨ a = F.L (x + 1) := fun a ha => (mem_cl F).1 (hCD ha)
    have hC0 : C ≠ ∅ := by rintro rfl; exact hne (Finset.image_empty _)
    by_cases h1 : F.L x ∈ C <;> by_cases h2 : F.L (x + 1) ∈ C
    · refine ⟨x, z, Or.inr ?_⟩
      have : C = {F.L x, F.L (x + 1)} := by
        ext a; rw [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hsub a, by rintro (rfl | rfl) <;> assumption⟩
      rw [this]; unfold cfacet; rw [Finset.image_insert, Finset.image_singleton]
    · refine ⟨x, z, Or.inl ?_⟩
      have : C = {F.L x} := by
        ext a; rw [Finset.mem_singleton]
        exact ⟨fun ha => (hsub a ha).resolve_right (by rintro rfl; exact h2 ha), by rintro rfl; exact h1⟩
      rw [this]; unfold cfacet; rw [Finset.image_singleton]
    · refine ⟨x + 1, z, Or.inl ?_⟩
      have : C = {F.L (x + 1)} := by
        ext a; rw [Finset.mem_singleton]
        exact ⟨fun ha => (hsub a ha).resolve_left (by rintro rfl; exact h1 ha), by rintro rfl; exact h2⟩
      rw [this]; unfold cfacet; rw [Finset.image_singleton]
    · exfalso
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hC0
      rcases hsub a ha with rfl | rfl
      · exact h1 ha
      · exact h2 ha
  · rintro ⟨x, z, h⟩
    have hcl : {F.L x, F.L (x + 1)} ∈ gammaC χ := (F1.Glue.mem_facets_iff.mp (cl_mem F x)).1
    rcases h with rfl | rfl
    · refine ⟨P6DIHLINK.cpf_iff.2 ⟨{F.L x}, ?_, z, ?_⟩, Finset.singleton_ne_empty _⟩
      · exact gamma_sub hcl fun a ha => by rw [Finset.mem_singleton] at ha; simp [ha]
      · unfold cfacet; rw [Finset.image_singleton]
    · refine ⟨P6DIHLINK.cpf_iff.2 ⟨_, hcl, z, ?_⟩, Finset.insert_ne_empty _ _⟩
      unfold cfacet; rw [Finset.image_insert, Finset.image_singleton]

theorem vne (z z' : W) {x y : ZMod (3 + 2)} (h : x ≠ y) : vtx χ z (F.L x) ≠ vtx χ z' (F.L y) := fun e =>
  h (F.inj (congrArg CPFVtx.root e))

theorem edge_inj {x : ZMod (3 + 2)} {z z' : W} (h : vtx χ z (F.L x) = vtx χ z' (F.L x)) (h' : vtx χ z (F.L (x + 1)) = vtx χ z' (F.L (x + 1))) :
    z = z' := by
  have e : cfacet χ (cl F x) z = cfacet χ (cl F x) z' := by
    unfold cfacet cl; rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton, h, h']
  exact (P6DIHLINK.cfacet_inj (irr F) (cl_mem F x) e).2

theorem one5 : ∀ x : ZMod (3 + 2), x ≠ x + 1 := by decide

theorem fixedFacesA2 : FixedFacesA2 cs χ := by
  obtain ⟨F⟩ := exists_frame (m := 3) le_rfl cs χ
  intro f u hu
  have eu : eps (m := 3) cs u = -1 := eps_refl hu
  have et : eps (m := 3) cs (tr F (x05 f)) = -1 := eps_refl (tr_refl F _)
  have u1 : u ≠ 1 := ne_one_of_eps eu
  obtain ⟨z₁, h₁⟩ := conj_sol F eu et
  obtain ⟨z₂, h₂⟩ := conj_sol F eu (eps_g5 F f)
  have hgg : g5 χ f * g5 χ f = 1 := odd_sq F (eps_g5 F f)
  have gi : (g5 χ f)⁻¹ = g5 χ f := inv_eq_of_mul_eq_one_right hgg
  -- the condition for a fixed edge
  have hE : ∀ z, u * z * g5 χ f = z ↔ z = z₂ ∨ z = z₂ * g5 χ f := fun z => by
    rw [← h₂]
    constructor
    · intro h
      calc z⁻¹ * u * z = z⁻¹ * (u * z * g5 χ f) * (g5 χ f)⁻¹ := by group
        _ = g5 χ f := by rw [h, gi]; group
    · intro h
      calc u * z * g5 χ f = z * (z⁻¹ * u * z) * g5 χ f := by group
        _ = z := by rw [h, mul_assoc, hgg, mul_one]
  have ed : ∀ z, (z = z₂ ∨ z = z₂ * g5 χ f) → Tmap χ f u (vtx χ z (F.L (e05 f))) = vtx χ z (F.L (e05 f + 1)) ∧
      Tmap χ f u (vtx χ z (F.L (e05 f + 1))) = vtx χ z (F.L (e05 f)) := fun z hz => by
    have h := tv_edge F f u z
    rwa [(hE z).2 hz] at h
  -- the condition for a fixed vertex
  have hV : ∀ z, Tmap χ f u (vtx χ z (F.L (x05 f))) = vtx χ z (F.L (x05 f)) ↔ vtx χ z (F.L (x05 f)) = vtx χ z₁ (F.L (x05 f)) := fun z => by
    rw [tv_fix]
    refine (vtx_eq_iff F _ _ _ _).trans (Iff.trans ?_ (vtx_eq_iff F _ _ _ _).symm)
    simp only [true_and]
    rw [← h₁]
    constructor
    · rintro (h | h)
      · exact absurd (mul_eq_right.mp h) u1
      · rw [mul_assoc, h, inv_mul_cancel_left]
    · intro h; right; rw [← h]; group
  have hroot : ∀ z x, (Tmap χ f u (vtx χ z (F.L x))).root = F.L (sg5 f x) := fun z x => by rw [tv]
  have hfix : ∀ s, (s ∈ cpf cs χ ∧ s ≠ ∅ ∧ s.image (Tmap χ f u) = s) ↔ s = {vtx χ z₁ (F.L (x05 f))} ∨
      s = {vtx χ z₂ (F.L (e05 f)), vtx χ z₂ (F.L (e05 f + 1))} ∨
      s = {vtx χ (z₂ * g5 χ f) (F.L (e05 f)), vtx χ (z₂ * g5 χ f) (F.L (e05 f + 1))} := by
    intro s
    rw [← and_assoc, face5 F]
    constructor
    · rintro ⟨⟨x, z, rfl | rfl⟩, h⟩
      · left
        rw [Finset.image_singleton, Finset.singleton_inj] at h
        have hx : x = x05 f := (sg_fix f x).1 (F.inj (by rw [← hroot z x, h]; rfl))
        subst hx
        rw [(hV z).1 h]
      · right
        rw [Finset.image_insert, Finset.image_singleton] at h
        have m1 : Tmap χ f u (vtx χ z (F.L x)) ∈ ({vtx χ z (F.L x), vtx χ z (F.L (x + 1))} : Finset _) := by rw [← h]; simp
        have m2 : Tmap χ f u (vtx χ z (F.L (x + 1))) ∈ ({vtx χ z (F.L x), vtx χ z (F.L (x + 1))} : Finset _) := by rw [← h]; simp
        have lab : ∀ y, Tmap χ f u (vtx χ z (F.L y)) ∈ ({vtx χ z (F.L x), vtx χ z (F.L (x + 1))} : Finset _) → sg5 f y = x ∨ sg5 f y = x + 1 := by
          intro y hy
          rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy
          · left; exact F.inj (by rw [← hroot z y, hy]; rfl)
          · right; exact F.inj (by rw [← hroot z y, hy]; rfl)
        have hx : x = e05 f := by
          have key : ∀ f x, (sg5 f x = x ∨ sg5 f x = x + 1) → (sg5 f (x + 1) = x ∨ sg5 f (x + 1) = x + 1) → x = e05 f := by
            intro f; cases f <;> decide
          exact key f x (lab x m1) (lab _ m2)
        subst hx
        have hz : u * z * g5 χ f = z := by
          obtain ⟨t1, t2⟩ := tv_edge F f u z
          rw [t1, Finset.mem_insert, Finset.mem_singleton] at m1
          rw [t2, Finset.mem_insert, Finset.mem_singleton] at m2
          exact edge_inj F (m2.resolve_right (vne F _ _ (one5 _))) (m1.resolve_left (vne F _ _ (one5 _).symm))
        rcases (hE z).1 hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rintro (rfl | rfl | rfl)
      · refine ⟨⟨_, _, Or.inl rfl⟩, ?_⟩
        rw [Finset.image_singleton, (hV z₁).2 rfl]
      · refine ⟨⟨_, _, Or.inr rfl⟩, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, (ed z₂ (Or.inl rfl)).1, (ed z₂ (Or.inl rfl)).2, Finset.pair_comm]
      · refine ⟨⟨_, _, Or.inr rfl⟩, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, (ed _ (Or.inr rfl)).1, (ed _ (Or.inr rfl)).2, Finset.pair_comm]
  have g1 : z₂ ≠ z₂ * g5 χ f := fun h => ne_one_of_eps (eps_g5 F f) (mul_eq_left.mp h.symm)
  have hee : ({vtx χ z₂ (F.L (e05 f)), vtx χ z₂ (F.L (e05 f + 1))} : Finset (CPFVtx (Fin 2))) ≠
      {vtx χ (z₂ * g5 χ f) (F.L (e05 f)), vtx χ (z₂ * g5 χ f) (F.L (e05 f + 1))} := by
    intro h
    have m1 : vtx χ z₂ (F.L (e05 f)) ∈ ({vtx χ (z₂ * g5 χ f) (F.L (e05 f)), vtx χ (z₂ * g5 χ f) (F.L (e05 f + 1))} : Finset (CPFVtx (Fin 2))) := by
      rw [← h]; simp
    have m2 : vtx χ z₂ (F.L (e05 f + 1)) ∈ ({vtx χ (z₂ * g5 χ f) (F.L (e05 f)), vtx χ (z₂ * g5 χ f) (F.L (e05 f + 1))} : Finset (CPFVtx (Fin 2))) := by
      rw [← h]; simp
    rw [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    exact g1 (edge_inj F (m1.resolve_right (vne F _ _ (one5 _))) (m2.resolve_left (vne F _ _ (one5 _).symm)))
  refine ⟨vtx χ z₁ (F.L (x05 f)), _, _, _, _, vne F _ _ (one5 _), vne F _ _ (one5 _), hee,
    ⟨(ed z₂ (Or.inl rfl)).1, (ed z₂ (Or.inl rfl)).2, (ed _ (Or.inr rfl)).1, (ed _ (Or.inr rfl)).2⟩, hfix, fun A => ?_⟩
  have h0 : (∅ : Finset (CPFVtx (Fin 2))) ∈ cpf cs χ :=
    P6DIHLINK.cpf_iff.2 ⟨∅, gamma_sub (F1.Glue.mem_facets_iff.mp (cl_mem F 0)).1 (Finset.empty_subset _), 1, Finset.image_empty _⟩
  have c2 : ∀ z, ({vtx χ z (F.L (e05 f)), vtx χ z (F.L (e05 f + 1))} : Finset (CPFVtx (Fin 2))).card = 2 := fun z =>
    Finset.card_pair (vne F _ _ (one5 _))
  have nv : ∀ z, vtx χ z₁ (F.L (x05 f)) ∉ ({vtx χ z (F.L (e05 f)), vtx χ z (F.L (e05 f + 1))} : Finset (CPFVtx (Fin 2))) := fun z h => by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact vne F _ _ (e_ne f).1.symm h
    · exact vne F _ _ (e_ne f).2.symm h
  refine (orbit_antichain h0 hfix ?_ A).trans ?_
  · rintro s s' (rfl | rfl | rfl) (rfl | rfl | rfl) hs
    · rfl
    · exact absurd (hs (Finset.mem_singleton_self _)) (nv _)
    · exact absurd (hs (Finset.mem_singleton_self _)) (nv _)
    · have := Finset.card_le_card hs; rw [c2, Finset.card_singleton] at this; omega
    · rfl
    · exact Finset.eq_of_subset_of_card_le hs (by rw [c2, c2])
    · have := Finset.card_le_card hs; rw [c2, Finset.card_singleton] at this; omega
    · exact Finset.eq_of_subset_of_card_le hs (by rw [c2, c2])
    · rfl
  · constructor
    · rintro (h | ⟨s, rfl | rfl | rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨_, Or.inl rfl, h⟩
      · exact Or.inr ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact Or.inr ⟨_, Or.inr (Or.inr rfl), h⟩
end
end HXREM6Aux

namespace REM6
open F1 F16 P6V P6SEC3 Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The label map `F` and the class `J` of `F ∈ {S, SR}`. -/
noncomputable def FL (χ : Bicolouring cs) : Refl → (B →₀ ℝ) → (B →₀ ℝ)
  | Refl.S => Sphi χ
  | Refl.SR => fun a => Sphi χ (Rphi χ a)
/-- `a ∈ -Π_J`, `J` the white class for `S` and the black class for `SR`. -/
def InNegJ (χ : Bicolouring cs) (F : Refl) (a : B →₀ ℝ) : Prop :=
  ∃ i, χ.colour i = (match F with | Refl.S => false | Refl.SR => true) ∧ a = -simpleRoot i
/-- `ε_a = 1` if `F` fixes the vertices over `a` and `ε_a = -1` otherwise. -/
noncomputable def epsF (χ : Bicolouring cs) (F : Refl) (a : B →₀ ℝ) : ℝ := if InNegJ χ F a then 1 else -1

/-- The displays for F, R and xR on the points and the vertices, and the fixed-face test of Appendix A. -/
def MapFormulas (χ : Bicolouring cs) : Prop :=
  -- `λ ∘ c_{J'} = -c_J ∘ λ`
  (∀ x : B →₀ ℝ, lpt χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) x) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (lpt χ x) ∧
    lpt χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) x) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true) (lpt χ x)) ∧
  -- the vertices are the pairs `(a, y)`, `y ∈ W l_a`
  (∀ v : CPFVtx B, v ∈ verts (cpf cs χ) ↔
    v.root ∈ aPos cs ∧ ∃ z : W, v.pt = CoxeterSystem.geometricRepresentation cs z (lpt χ v.root)) ∧
  -- `F(a, y) = (a, y)` for `a ∈ -Π_J` and `F(a, y) = (F a, -y)` otherwise; `R = S ∘ SR`, `R(a, y) = (R a, ± y)`
  (∀ F, ∀ v ∈ verts (cpf cs χ), Fx χ F v = ⟨FL χ F v.root, epsF χ F v.root • v.pt⟩ ∧ (InNegJ χ F v.root → FL χ F v.root = v.root)) ∧
  (∀ v ∈ verts (cpf cs χ), Rx χ v = Sx χ (SRx χ v) ∧
    (¬ SUP1.Terminal χ v.root → Rx χ v = ⟨Rphi χ v.root, v.pt⟩) ∧ (SUP1.Terminal χ v.root → Rx χ v = ⟨Rphi χ v.root, -v.pt⟩)) ∧
  -- the display of the start of Subsection 9.6, `c = c_b c_w`
  (∀ a, ¬ SUP1.Terminal χ a →
    xv χ (Rphi χ a) = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) ∧
    Rphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a ∧
    ∀ t : W, IsRootReflection cs a t →
      IsRootReflection cs (Rphi χ a) (χ.prod true * χ.prod false * t * (χ.prod true * χ.prod false)⁻¹)) ∧
  (∀ a, SUP1.Terminal χ a → xv χ (Rphi χ a) = -xv χ a ∧ Rphi χ a = -a ∧
    ∀ t : W, IsRootReflection cs a t → IsRootReflection cs (Rphi χ a) t) ∧
  -- the fixed-face test
  ∀ (F : Refl) (u z : W), ∀ E ∈ gammaC χ, (cfacet χ E z).image (Tmap χ F u) = cfacet χ E z ↔
    E.image (FL χ F) = E ∧ ∀ a ∈ E, CoxeterSystem.geometricRepresentation cs (u * z) (lpt χ a) =
      epsF χ F a • CoxeterSystem.geometricRepresentation cs z (lpt χ (FL χ F a))

/-- The coordinates of (G): `(g^C_a, g^C_a') = B_C(a)ᵗ G_C⁻¹ B_C(a')`. -/
def GramCoordinates (χ : Bicolouring cs) : Prop :=
  ∀ C ∈ clusters χ, IsUnit (Matrix.of fun b b' : C => F16.CoxeterMatrix.geometricForm M (lpt χ b.1) (lpt χ b'.1)).det ∧
    ∀ a a' g g', IsG χ C a g → IsG χ C a' g' →
      F16.CoxeterMatrix.geometricForm M g g' = (fun b : C => beta χ a b.1) ⬝ᵥ
        ((Matrix.of fun b b' : C => F16.CoxeterMatrix.geometricForm M (lpt χ b.1) (lpt χ b'.1))⁻¹.mulVec fun b : C => beta χ a' b.1)
end

end REM6

namespace HXREM6Aux
open F1 F16 P6V P6SEC3 Classical REM6
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem prsq (b : Bool) (y : B →₀ ℝ) : σ (χ.prod b) (σ (χ.prod b) y) = y := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

theorem lpt_def (a : B →₀ ℝ) : σ (χ.prod false) (lpt χ a) = xv χ a := by unfold lpt; rw [prsq]
theorem lpt_char (a : B →₀ ℝ) : σ (χ.prod false) (lpt χ a) - σ (χ.prod true) (lpt χ a) = a := by
  have h := F44.Bridge.xv_sub cs χ a
  rw [F16.Glue.geometricRepresentation_mul_apply] at h
  rw [lpt_def]; exact h
theorem lpt_uniq {a l : B →₀ ℝ} (h : σ (χ.prod false) l - σ (χ.prod true) l = a) : lpt χ a = l := by
  have h1 : xv χ a = σ (χ.prod false) l := by
    rw [F44.Bridge.xv_eq_iff, F16.Glue.geometricRepresentation_mul_apply, prsq]; exact h
  unfold lpt; rw [h1, prsq]

theorem inter1 (x : B →₀ ℝ) : lpt χ (σ (χ.prod true) x) = -σ (χ.prod false) (lpt χ x) := by
  apply lpt_uniq
  have h := congrArg (σ (χ.prod true)) (lpt_char (χ := χ) x)
  rw [map_sub, prsq] at h
  rw [map_neg, map_neg, prsq, ← h]; abel
theorem inter2 (x : B →₀ ℝ) : lpt χ (σ (χ.prod false) x) = -σ (χ.prod true) (lpt χ x) := by
  apply lpt_uniq
  have h := congrArg (σ (χ.prod false)) (lpt_char (χ := χ) x)
  rw [map_sub, prsq] at h
  rw [map_neg, map_neg, prsq, ← h]; abel

theorem refl_conj {a : B →₀ ℝ} {t : W} (h : IsRootReflection cs a t) (g : W) : IsRootReflection cs (σ g a) (g * t * g⁻¹) := by
  obtain ⟨w, i, h1, h2⟩ := h
  exact ⟨g * w, i, by rw [F16.Glue.geometricRepresentation_mul_apply, h1], by rw [h2]; group⟩
theorem refl_neg {a : B →₀ ℝ} {t : W} (h : IsRootReflection cs a t) : IsRootReflection cs (-a) t := by
  obtain ⟨w, i, h1, h2⟩ := h
  refine ⟨w * cs.simple i, i, ?_, by rw [h2]; simp [mul_assoc]⟩
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg, h1]

theorem mem_vertsL (v : CPFVtx B) : v ∈ verts (cpf cs χ) ↔ v.root ∈ aPos cs ∧ ∃ z : W, v.pt = σ z (lpt χ v.root) := by
  rw [F44.Vert.mem_verts_cpf]
  refine and_congr_right fun _ => ⟨fun ⟨u, h⟩ => ⟨u * χ.prod false, by rw [h, F16.Glue.geometricRepresentation_mul_apply, lpt_def]⟩,
    fun ⟨u, h⟩ => ⟨u * χ.prod false, by rw [h, F16.Glue.geometricRepresentation_mul_apply, ← lpt_def, prsq]⟩⟩

theorem not_white_black {i j : B} (hi : χ.colour i = false) (hj : χ.colour j = true) (s t : ℝ) (hs : s ≠ 0)
    (h : s • (simpleRoot i : B →₀ ℝ) = t • simpleRoot j) : False := by
  have hij : j ≠ i := fun h' => by rw [h', hi] at hj; exact absurd hj (by decide)
  have := DFunLike.congr_fun h i
  simp only [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, if_neg hij, if_true, smul_eq_mul, mul_one, mul_zero] at this
  exact hs this

theorem fl_fix (F : Refl) {a : B →₀ ℝ} (h : InNegJ χ F a) : FL χ F a = a := by
  obtain ⟨i, hi, rfl⟩ := h
  cases F with
  | S => exact F44.Vert.sphi_white χ hi
  | SR =>
    change Sphi χ (Rphi χ (-simpleRoot i)) = _
    have h1 : Rphi χ (-simpleRoot i) = simpleRoot i := by
      unfold Rphi
      rw [if_neg, if_pos ⟨i, hi, rfl⟩, neg_neg]
      rintro ⟨j, hj, h⟩
      exact not_white_black (χ := χ) hj hi 1 (-1) one_ne_zero (by rw [one_smul, neg_one_smul]; exact h.symm)
    rw [h1]
    exact F44.Vert.sphi_black_pos χ hi

theorem fx_eq (hirr : IsIrreducible M) (F : Refl) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Fx χ F v = ⟨FL χ F v.root, epsF χ F v.root • v.pt⟩ := by
  cases F with
  | S =>
    rw [show Fx χ Refl.S v = Sx χ v from rfl, F44.sx_eq cs χ v hv]
    unfold epsF
    by_cases h : InNegJ χ Refl.S v.root
    · rw [if_pos h, if_pos (show ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i from h), one_smul]; rfl
    · rw [if_neg h, if_neg (show ¬ ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i from h), neg_one_smul]; rfl
  | SR =>
    rw [show Fx χ Refl.SR v = SRx χ v from rfl, (F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) v hv).2]
    unfold epsF
    by_cases h : InNegJ χ Refl.SR v.root
    · rw [if_pos h, if_pos (show ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i from h), one_smul]; rfl
    · rw [if_neg h, if_neg (show ¬ ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i from h), neg_one_smul]; rfl

theorem eps_sq (F : Refl) (a : B →₀ ℝ) : epsF χ F a * epsF χ F a = 1 := by
  unfold epsF; split_ifs <;> norm_num

theorem rphi_nt {a : B →₀ ℝ} (h : ¬ SUP1.Terminal χ a) : Rphi χ a = σ (χ.prod true * χ.prod false) a := by
  unfold SUP1.Terminal at h
  push Not at h
  unfold Rphi
  rw [if_neg (by rintro ⟨i, hi, h'⟩; exact h.1 i hi h'), if_neg (by rintro ⟨i, hi, h'⟩; exact h.2 i hi h')]
theorem rphi_t {a : B →₀ ℝ} (h : SUP1.Terminal χ a) : Rphi χ a = -a := by
  unfold Rphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · rw [if_pos h1]
  · rw [if_neg h1, if_pos (h.resolve_left h1)]

theorem mapFormulas (hirr : IsIrreducible M) : MapFormulas χ := by
  refine ⟨fun x => ⟨inter1 x, inter2 x⟩, mem_vertsL, fun F v hv => ⟨fx_eq hirr F hv, fl_fix F⟩, fun v hv => ?_, fun a h => ?_,
    fun a h => ?_, fun F u z E hE => ?_⟩
  · have hr := (F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) v hv).1
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
      have h1 := F52.Shared.sx_sx Q (F52.Shared.rx_mem_verts Q hv)
      exact h1.symm
    · rw [hr]; unfold SUP1.Terminal at h; rw [if_neg h]
    · rw [hr]; unfold SUP1.Terminal at h; rw [if_pos h]
  · rw [rphi_nt h]
    exact ⟨F44.Orth.xv_cox cs χ a, rfl, fun t ht => refl_conj ht _⟩
  · rw [rphi_t h]
    exact ⟨F44.Orth.xv_neg cs χ a, rfl, fun t ht => refl_neg ht⟩
  · have hsub : ∀ a ∈ E, a ∈ aPos cs := fun a ha => F60.Gamma.subset_aPos_of_mem_gammaC hE ha
    have hT : ∀ a ∈ E, Tmap χ F u (vtx χ z a) = ⟨FL χ F a, epsF χ F a • σ (u * z) (lpt χ a)⟩ := fun a ha => by
      unfold Tmap
      rw [fx_eq hirr F (F44.Vert.act_mem_verts cs χ u ((mem_vertsL (χ := χ) (vtx χ z a)).2 ⟨hsub a ha, z, rfl⟩)),
        F16.Glue.geometricRepresentation_mul_apply]
      rfl
    constructor
    · intro h
      have key : ∀ a ∈ E, FL χ F a ∈ E ∧ epsF χ F a • σ (u * z) (lpt χ a) = σ z (lpt χ (FL χ F a)) := fun a ha => by
        have h1 : Tmap χ F u (vtx χ z a) ∈ cfacet χ E z := h ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
        rw [hT a ha] at h1
        obtain ⟨b, hb, h2⟩ := Finset.mem_image.mp h1
        have h3 : b = FL χ F a := congrArg CPFVtx.root h2
        have h4 : σ z (lpt χ b) = epsF χ F a • σ (u * z) (lpt χ a) := congrArg CPFVtx.pt h2
        rw [← h3]; exact ⟨hb, h4.symm⟩
      refine ⟨?_, fun a ha => ?_⟩
      · apply Finset.Subset.antisymm
        · intro b hb
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
          exact (key a ha).1
        · intro b hb
          have h1 : vtx χ z b ∈ (cfacet χ E z).image (Tmap χ F u) := by rw [h]; exact Finset.mem_image_of_mem _ hb
          obtain ⟨v, hv, h2⟩ := Finset.mem_image.mp h1
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
          rw [hT a ha] at h2
          exact Finset.mem_image.mpr ⟨a, ha, congrArg CPFVtx.root h2⟩
      · rw [← (key a ha).2, smul_smul, eps_sq, one_smul]
    · rintro ⟨h1, h2⟩
      have h3 : ∀ a ∈ E, Tmap χ F u (vtx χ z a) = vtx χ z (FL χ F a) := fun a ha => by
        rw [hT a ha, h2 a ha, smul_smul, eps_sq, one_smul]; rfl
      unfold cfacet
      rw [Finset.image_image]
      conv_rhs => rw [← h1, Finset.image_image]
      exact Finset.image_congr fun a ha => h3 a ha

theorem gramCoordinates (hirr : IsIrreducible M) : GramCoordinates χ := by
  intro C hC
  have hface : C ∈ gammaC χ := by
    let : LinearOrder (B →₀ ℝ) := rootOrder B
    exact (F1.Glue.mem_facets_iff.mp (show C ∈ F1.facets (gammaC χ) from hC)).1
  have hli := HXP6JUAux.lpt_linearIndependent_of_face hirr hface
  have hsp := HXP6JUAux.span_lpt_of_cluster hirr hC
  set G : Matrix C C ℝ := Matrix.of fun b b' : C => F16.CoxeterMatrix.geometricForm M (lpt χ b.1) (lpt χ b'.1) with hG
  have hex : ∀ g : B →₀ ℝ, ∃ x : C → ℝ, ∑ b, x b • lpt χ b.1 = g := fun g => by
    have : g ∈ Submodule.span ℝ (Set.range (fun b : C => lpt χ b)) := by rw [hsp]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp this
  have hmul : ∀ (x : C → ℝ) (b : C), G.mulVec x b = F16.CoxeterMatrix.geometricForm M (lpt χ b.1) (∑ b, x b • lpt χ b.1) := fun x b => by
    rw [map_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hu : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h2 : (∑ b, x b • lpt χ b.1) = 0 := HXP6JUAux.eq_of_cluster_pairings hirr hC fun b hb => by
      have := hmul x ⟨b, hb⟩
      rw [h1] at this
      rw [← this, map_zero]; rfl
    exact hx (funext fun b => Fintype.linearIndependent_iff.mp hli x h2 b)
  refine ⟨hu, fun a a' g g' hg hg' => ?_⟩
  obtain ⟨x, rfl⟩ := hex g
  obtain ⟨y, rfl⟩ := hex g'
  have e1 : G.mulVec x = fun b : C => beta χ a b.1 := funext fun b => by rw [hmul]; exact hg b.1 b.2
  have e2 : G.mulVec y = fun b : C => beta χ a' b.1 := funext fun b => by rw [hmul]; exact hg' b.1 b.2
  have hsym : G.transpose = G := Matrix.ext fun i j => F16.Glue.geometricForm_comm _ _
  have e3 : G⁻¹.mulVec (fun b : C => beta χ a' b.1) = y := by
    rw [← e2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [e3, ← e1, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, hmul, F16.Glue.geometricForm_comm]
end
end HXREM6Aux

namespace REM6
open NCCount MvPolynomial Matrix in
/-- The pencil of the invariant of highest degree. For every finite irreducible reflection group `W` and Coxeter element `c` of order `h`
there are basic invariants `p_j` of degrees `d_j` (one of degree `h`, the others of smaller degree), and a symmetric matrix `B` of
polynomials with `J Jᵗ = B ∘ π`; `B(s - z ε) = B(s) - z η(s)`, `η` does not depend on `p_n`, its determinant is a constant that is not
zero, `U = η⁻¹ B` is self-adjoint for `η`, `η (U - z) = B(s - z ε)`, and `z` is a root of `s` if and only if the points over `s - z ε`
have a stabiliser that is not trivial. -/
def Pencil : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W), IsFinIrrRefl W → IsCoxeterElt W c →
    ∃ (p : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (last : Fin n) (B : Fin n → Fin n → MvPolynomial (Fin n) ℂ)
      (η : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
      (∀ j, (p j).IsHomogeneous (d j)) ∧ d last = orderOf c ∧ (∀ j, j ≠ last → d j < orderOf c) ∧
      (∀ (w : W) x j, eval ((NCL.cmat w.1).mulVec x) (p j) = eval x (p j)) ∧
      (∀ f : MvPolynomial (Fin n) ℂ, (∀ (w : W) x, eval ((NCL.cmat w.1).mulVec x) f = eval x f) → ∃ q : MvPolynomial (Fin n) ℂ, f = aeval p q) ∧
      let π := fun x : Fin n → ℂ => fun j => eval x (p j)
      let Bm := fun s : Fin n → ℂ => Matrix.of fun i j => eval s (B i j)
      let J := fun x : Fin n → ℂ => Matrix.of fun j s => eval x (pderiv s (p j))
      let ε : Fin n → ℂ := Pi.single last 1
      Function.Surjective π ∧ (∀ x x', π x = π x' → ∃ w : W, (NCL.cmat w.1).mulVec x = x') ∧
      (∀ x, J x * (J x)ᵀ = Bm (π x)) ∧ (∀ s, (Bm s)ᵀ = Bm s) ∧
      (∀ (s : Fin n → ℂ) (z : ℂ), Bm (s - z • ε) = Bm s - z • η s) ∧ (∀ (s : Fin n → ℂ) (z : ℂ), η (s + z • ε) = η s) ∧
      (∀ s : Fin n → ℂ, (η s).det = (η 0).det) ∧ (η 0).det ≠ 0 ∧ (∀ s : Fin n → ℂ, (η s)ᵀ = η s) ∧
      (∀ s : Fin n → ℂ, η s * ((η s)⁻¹ * Bm s) = Bm s ∧ ((η s)⁻¹ * Bm s)ᵀ * η s = η s * ((η s)⁻¹ * Bm s)) ∧
      (∀ (s : Fin n → ℂ) (z : ℂ), η s * ((η s)⁻¹ * Bm s - z • 1) = Bm (s - z • ε)) ∧
      ∀ (s : Fin n → ℂ) (z : ℂ), ((∃ a, a ≠ 0 ∧ ((η s)⁻¹ * Bm s).mulVec a = z • a) ↔ (Bm (s - z • ε)).det = 0) ∧
        ∀ y, π y = s - z • ε → ((Bm (s - z • ε)).det = 0 ↔ ∃ w : W, w ≠ 1 ∧ (NCL.cmat w.1).mulVec y = y)
end REM6

namespace HXREM6Aux
open NCCount MvPolynomial Matrix NCL REM6
open NCL
theorem pencil : Pencil := by
  intro n W c hW hc
  haveI := hW.fin
  haveI := Fintype.ofFinite W
  obtain ⟨D, hD1, hD2⟩ := exists_dat chevalleyThm coxeterThm W c (fun y g hg h => steinbergW hW hc y g hg h) hW hc
  have ho : D.h = orderOf c := by rw [← hD1]; exact D.c_ord.symm
  have hact : ∀ (w : W) x, D.act w x = (NCL.cmat w.1).mulVec x := fun w x => by
    rw [D.act_apply]; unfold Dat.R; rw [hD2]; rfl
  have hBm : ∀ (s : Fin n → ℂ) (z : ℂ), D.B (s - z • D.e) = D.B s - z • D.eta s := fun s z => by
    have := D.B_line s (-z)
    rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  refine ⟨D.p, D.d, D.last, D.Bp, D.eta, D.hom, D.d_last.trans ho, fun j hj => ho ▸ D.d_lt j hj, fun w x j => ?_, fun f hf => ?_, D.P_surj,
    fun x x' h => ?_, fun x => (D.B_P x).symm, D.B_symm, hBm, D.eta_line, D.det_eta, D.det_eta_ne.1, D.eta_symm, fun s => ⟨D.eta_U s, ?_⟩,
    D.eta_U_sub, fun s z => ⟨?_, fun y hy => ?_⟩⟩
  · rw [← hact]; exact D.inv w x j
  · refine D.gen f fun w x => ?_
    have := hf w x
    rw [← hact] at this; exact this
  · obtain ⟨w, hw⟩ := D.orbit h
    exact ⟨w, by rw [← hact]; exact hw⟩
  · have h1 : D.eta s * D.U s = D.B s := D.eta_U s
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, D.eta_symm, D.B_symm] at h2
    exact h2.trans h1.symm
  · have h1 : (∃ a, a ≠ 0 ∧ (D.B (s - z • D.e)).mulVec a = 0) ↔ (D.B (s - z • D.e)).det = 0 := Matrix.exists_mulVec_eq_zero_iff
    refine Iff.trans ?_ h1
    exact exists_congr fun a => and_congr_right fun _ => D.eigen_iff s z a
  · have h1 := D.mem_Q y
    have h2 : D.P y = s - z • D.e := hy
    rw [h2] at h1
    have h3 : ¬ (s - z • D.e ∈ D.Q) ↔ (D.B (s - z • D.e)).det = 0 := not_not
    refine h3.symm.trans (h1.not.trans ?_)
    push Not
    exact exists_congr fun w => by rw [hact, and_comm]
end HXREM6Aux

namespace REM6
open F1 F16 P6V Classical
attribute [local instance] F16.CPFVtx.linearOrder

/-- The example after Theorem 8.18 (closed formulas), `W = A₂`, node 1 white: `C = {α₁, -α₂}`, `D = {α₂, α₁ + α₂}`. -/
def ExampleRho {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) : Prop :=
  -- `v(C) = w₀` with the sorting word `s₁ s₂ s₁`, and its roots are `α₁, α₁ + α₂, α₂`
  P6RHO.SortOf χ {simpleRoot 0, -simpleRoot 1} (w0A cs) ∧
  L84F.blockWord (CAMBORD.cword χ) [Set.univ, {0}] = [0, 1, 0] ∧ cs.wordProd [0, 1, 0] = w0A cs ∧ cs.length (w0A cs) = 3 ∧
  P6RHO.wordRoots cs [0, 1, 0] = [simpleRoot 0, simpleRoot 0 + simpleRoot 1, simpleRoot 1] ∧
  -- `v(D) = s₁`, `γ₁(s₁) = -α₁`, `γ₂(s₁) = α₁ + α₂`
  P6RHO.SortOf χ {simpleRoot 1, simpleRoot 0 + simpleRoot 1} (cs.simple 0) ∧
  L84F.camRoot cs (CAMBORD.cword χ) (cs.simple 0) 0 = -simpleRoot 0 ∧
  L84F.camRoot cs (CAMBORD.cword χ) (cs.simple 0) 1 = simpleRoot 0 + simpleRoot 1 ∧
  -- `α₁` is not kept; the kept roots are `q₁ = α₁ + α₂`, `q₂ = α₂`
  simpleRoot 0 ∉ P6RHO.rootCone cs χ (cs.simple 0) ∧
  P6RHO.pick (P6RHO.rootCone cs χ (cs.simple 0)) (P6RHO.wordRoots cs [0, 1, 0]) ⊥ = [simpleRoot 0 + simpleRoot 1, simpleRoot 1] ∧
  -- `ρ(C, D) = σ_{α₂} σ_{α₁ + α₂} = s₁ s₂`
  Partner χ {simpleRoot 0, -simpleRoot 1} {simpleRoot 1, simpleRoot 0 + simpleRoot 1} (cs.simple 0 * cs.simple 1) ∧
  ∀ v, F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0 * cs.simple 1) v =
    reflectIn (CoxeterMatrix.I 1) (simpleRoot 1) (reflectIn (CoxeterMatrix.I 1) (simpleRoot 0 + simpleRoot 1) v)
end REM6

namespace HXREM6Aux
open F1 F16 P6V P6SEC3 Classical REM6 P6DIHBR
attribute [local instance] F16.CPFVtx.linearOrder

section
variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.I 1) W} {χ : Bicolouring cs}
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "G" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 1)

theorem ne_of_act {g h : W} (a b : ℝ) (e : σ g (pt2 a b) ≠ σ h (pt2 a b)) : g ≠ h := fun k => e (by rw [k])

theorem len2 : cs.length (cs.simple 1 * cs.simple 0) = 2 := by
  have h := cs.length_simple_mul (cs.simple 0) 1
  rw [cs.length_simple] at h
  rcases h with h | h
  · exact h
  · exfalso
    have h0 : cs.length (cs.simple 1 * cs.simple 0) = 0 := by omega
    refine ne_of_act (cs := cs) 1 0 ?_ (cs.length_eq_zero_iff.mp h0)
    rw [mulp, s0p, s1p, F16.Glue.geometricRepresentation_one_apply]
    exact ptne (Or.inl (by norm_num))

theorem len3 : cs.length (w0A cs) = 3 := by
  have h := cs.length_simple_mul (cs.simple 1 * cs.simple 0) 0
  rw [len2, ← mul_assoc] at h
  rcases h with h | h
  · exact h
  · exfalso
    have h0 : cs.length (cs.simple 0 * cs.simple 1 * cs.simple 0) = 1 := by omega
    obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp h0
    have key : ∀ i : Fin 2, cs.simple 0 * cs.simple 1 * cs.simple 0 ≠ cs.simple i := by
      intro i
      fin_cases i
      · refine ne_of_act (cs := cs) 1 0 ?_
        simp only [mulp, s0p, s1p, Fin.zero_eta]
        exact ptne (Or.inl (by norm_num))
      · refine ne_of_act (cs := cs) 0 1 ?_
        simp only [mulp, s0p, s1p, Fin.mk_one]
        exact ptne (Or.inl (by norm_num))
    exact key i hi

theorem cw2 (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) : CAMBORD.cword χ = [0, 1] := by
  have e0 : (Finset.univ.filter fun i : Fin 2 => χ.colour i = false) = {0} := by
    ext i; fin_cases i <;> simp [h0, h1]
  have e1 : (Finset.univ.filter fun i : Fin 2 => χ.colour i = true) = {1} := by
    ext i; fin_cases i <;> simp [h0, h1]
  unfold CAMBORD.cword L84F.cls
  rw [e0, e1, Finset.toList_singleton, Finset.toList_singleton]; rfl

theorem wr3 : P6RHO.wordRoots cs [0, 1, 0] = [simpleRoot 0, simpleRoot 0 + simpleRoot 1, simpleRoot 1] := by
  simp only [P6RHO.wordRoots, List.map_nil, List.map_cons, r0, r1, padd, s0p, s1p]
  norm_num

/-- the roots at `1` for the word `s₂ s₁` -/
theorem cam0 (r : Fin 2) : L84F.camRoot cs [1, 0] 1 r = simpleRoot r := by
  have h1 : ∀ i, ¬ cs.length (cs.simple i * 1) < cs.length 1 := fun i => by rw [mul_one, cs.length_simple, cs.length_one]; omega
  rw [L84F.camRoot_asc cs r (h1 1), L84F.camRoot_asc cs r (h1 0)]
  fin_cases r <;> simp

theorem cam1 (r : Fin 2) : L84F.camRoot cs [0, 1] (cs.simple 0) r = σ (cs.simple 0) (simpleRoot r) := by
  have h : cs.length (cs.simple 0 * cs.simple 0) < cs.length (cs.simple 0) := by
    rw [cs.simple_mul_simple_self, cs.length_simple, cs.length_one]; omega
  rw [L84F.camRoot_desc cs r h, cs.simple_mul_simple_self]
  exact congrArg _ (cam0 r)

theorem cam3 (r : Fin 2) : L84F.camRoot cs [0, 1] (w0A cs) r = σ (cs.simple 0) (σ (cs.simple 1) (σ (cs.simple 0) (simpleRoot r))) := by
  have e1 : cs.simple 0 * w0A cs = cs.simple 1 * cs.simple 0 := by unfold w0A; rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have e2 : cs.simple 1 * (cs.simple 1 * cs.simple 0) = cs.simple 0 := by rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have h : cs.length (cs.simple 0 * w0A cs) < cs.length (w0A cs) := by rw [e1, len2, len3]; omega
  have h' : cs.length (cs.simple 1 * (cs.simple 1 * cs.simple 0)) < cs.length (cs.simple 1 * cs.simple 0) := by
    rw [e2, len2, cs.length_simple]; omega
  rw [L84F.camRoot_desc cs r h, e1]
  refine congrArg _ ?_
  change L84F.camRoot cs [1, 0] _ r = _
  rw [L84F.camRoot_desc cs r h', e2]
  exact congrArg _ (cam1 r)

theorem cone2 {p q : Fin 2 →₀ ℝ} (h : p ≠ q) : CAMBORD.lcone χ {p, q} = {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • lpt χ p + t • lpt χ q} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t p, t q, ht p (by simp), ht q (by simp), Finset.sum_pair h⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨fun a => if a = p then s else t, fun a _ => ?_, ?_⟩
    · dsimp only; split_ifs <;> assumption
    · rw [Finset.sum_pair h]; dsimp only; rw [if_pos rfl, if_neg h.symm]

theorem rcone (r : Fin 2 →₀ ℝ) (hc : CAMBORD.cword χ = [0, 1]) : r ∈ P6RHO.rootCone cs χ (cs.simple 0) ↔ 0 ≤ r 1 ∧ r 0 ≤ r 1 := by
  unfold P6RHO.rootCone
  rw [hc]
  simp only [Set.mem_setOf_eq, Fin.sum_univ_two, cam1, r0, r1, s0p, s1p, psmul, padd]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [peta r, pinj] at h
    have := hn 0; have := hn 1
    constructor <;> linarith [h.1, h.2]
  · rintro ⟨h1, h2⟩
    refine ⟨![r 1 - r 0, r 1], fun i => ?_, ?_⟩
    · fin_cases i
      · exact sub_nonneg.mpr h2
      · exact h1
    · conv_lhs => rw [peta r]
      rw [pinj]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring

theorem ptv (a b : ℝ) : (pt2 a b) 0 = a ∧ (pt2 a b) 1 = b := by
  have := pinj.mp (peta (pt2 a b)); exact ⟨this.1.symm, this.2.symm⟩

theorem exampleRho (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) : ExampleRho cs χ := by
  obtain ⟨F⟩ := exists_frame (m := 3) le_rfl cs χ
  have H := a2d F h0 h1
  have hc := cw2 h0 h1
  have hb : L84F.blockWord (CAMBORD.cword χ) [Set.univ, {0}] = [0, 1, 0] := by
    rw [hc]; simp [L84F.blockWord]
  have hw : cs.wordProd [0, 1, 0] = w0A cs := by
    simp [CoxeterSystem.wordProd, w0A, mul_assoc]
  have rcn := fun r => rcone (cs := cs) (χ := χ) r hc
  have n1 : (simpleRoot 0 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 := by rw [r0, r1, pneg]; exact ptne (Or.inl (by norm_num))
  have n2 : (simpleRoot 1 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 + simpleRoot 1 := by rw [r0, r1, padd]; exact ptne (Or.inl (by norm_num))
  refine ⟨⟨⟨[Set.univ, {0}], by simp, by rw [hb, hw], by rw [hb, len3]; rfl⟩, ?_⟩, hb, hw, len3, wr3,
    ⟨⟨[{0}], by simp, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cone2 n1, H.l3, H.l4]
    ext x
    unfold CAMBORD.camCone
    rw [hc]
    simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cam3, r0, r1, s0p, s1p, psmul, padd]
    rw [peta x, gpt, gpt]
    constructor
    · rintro ⟨s, t, hs, ht, h⟩
      rw [pinj] at h
      constructor <;> linarith [h.1, h.2]
    · rintro ⟨h1, h2⟩
      refine ⟨x 1 - 2 * x 0, x 0 - 2 * x 1, by linarith, by linarith, ?_⟩
      rw [pinj]; constructor <;> ring
  · rw [hc]; simp [L84F.blockWord, CoxeterSystem.wordProd]
  · rw [hc, cs.length_simple]; simp [L84F.blockWord]
  · rw [cone2 n2, H.l1, H.l2]
    ext x
    unfold CAMBORD.camCone
    rw [hc]
    simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cam1, r0, r1, s0p, s1p, psmul, padd]
    rw [peta x, gpt, gpt]
    constructor
    · rintro ⟨s, t, hs, ht, h⟩
      rw [pinj] at h
      constructor <;> linarith [h.1, h.2]
    · rintro ⟨h1, h2⟩
      refine ⟨x 0 + x 1, x 1 - 2 * x 0, by linarith, by linarith, ?_⟩
      rw [pinj]; constructor <;> ring
  · rw [hc, cam1]; simp only [r0, s0p, pneg]; norm_num
  · rw [hc, cam1]; simp only [r0, r1, s0p, padd]; norm_num
  · rw [rcn, r0, (ptv 1 0).1, (ptv 1 0).2]; norm_num
  · rw [wr3]
    have a1 : (simpleRoot 0 : Fin 2 →₀ ℝ) ∉ P6RHO.rootCone cs χ (cs.simple 0) := by
      rw [rcn, r0, (ptv 1 0).1, (ptv 1 0).2]; norm_num
    have a2 : (simpleRoot 0 + simpleRoot 1 : Fin 2 →₀ ℝ) ∈ P6RHO.rootCone cs χ (cs.simple 0) := by
      rw [rcn, r0, r1, padd, (ptv _ _).1, (ptv _ _).2]; norm_num
    have a3 : (simpleRoot 1 : Fin 2 →₀ ℝ) ∈ P6RHO.rootCone cs χ (cs.simple 0) := by
      rw [rcn, r1, (ptv _ _).1, (ptv _ _).2]; norm_num
    have b1 : (simpleRoot 0 + simpleRoot 1 : Fin 2 →₀ ℝ) ∉ (⊥ : Submodule ℝ (Fin 2 →₀ ℝ)) := by
      rw [Submodule.mem_bot, r0, r1, padd, pzero]; exact ptne (Or.inl (by norm_num))
    have b2 : (simpleRoot 1 : Fin 2 →₀ ℝ) ∉ (⊥ : Submodule ℝ (Fin 2 →₀ ℝ)) ⊔ Submodule.span ℝ {simpleRoot 0 + simpleRoot 1} := by
      rw [bot_sup_eq, Submodule.mem_span_singleton]
      rintro ⟨t, h⟩
      rw [r0, r1, padd, psmul, pinj] at h
      linarith [h.1, h.2]
    unfold P6RHO.pick
    rw [if_neg (fun h => a1 h.1)]
    unfold P6RHO.pick
    rw [if_pos ⟨a2, b1⟩]
    unfold P6RHO.pick
    rw [if_pos ⟨a3, b2⟩]
    unfold P6RHO.pick
    rfl
  · have h := (a2table H).2.2.2.2.1.2.2.1
    exact h
  · intro v
    have h := (a2folds H).2.2.2.2.2
    rw [← h.1, ← h.2.2.1, ← mulp, ← h.2.2.2.2]
end
end HXREM6Aux

namespace REM6
open F16 F18 VI96 FCKOSZ
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Remark 9.6, `W = A₁`, `i = 0`, `k = 1`: the trace of `R` on `U₀` is `-1`, but `f₀(q) = q`, and its value at `e^(2πi/4) = i` is not
real. -/
def KirkmanA1 : Prop :=
  ∀ (Q : CoxFactor) [LinearOrder (La Q)], Fintype.card Q.B = 1 →
    ∀ θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ, Par1 Q θ →
      ∃ h : ∀ g, Id θ ≤ (Id θ).comap (FCKOSZ.pact (rF Q) g),
        LinearMap.trace ℚ (UU Q 0) (RU 1 0) = -1 ∧ (∀ q : ℂ, kirk Q θ h 0 q = q) ∧
        mu Q 1 = Complex.exp (2 * Real.pi * Complex.I / 4) ∧ (kirk Q θ h 0 (mu Q 1)).im ≠ 0
end REM6

namespace HXREM6Aux
open F16 F18 VI96 FCKOSZ REM6 MvPolynomial
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section
variable {Q : CoxFactor}

theorem a1_TT {i : Q.B} (b : RkBase Q.cs Q.chi i) (k : ℕ) : TT Q k 0 = if Even k then 1 else -1 := by
  have hn : Fintype.card Q.B = 1 := Fintype.card_eq_one_iff.mpr ⟨i, b.uniq⟩
  have hm : ∀ a, a ∈ aPos Q.cs ↔ a = simpleRoot i ∨ a = -simpleRoot i := RkModel.mem_aPos_iff Q.cs i b.uniq
  set p : La Q := ⟨simpleRoot i, (hm _).2 (Or.inl rfl)⟩ with hp
  set q : La Q := ⟨-simpleRoot i, (hm _).2 (Or.inr rfl)⟩ with hq
  have hpq : p ≠ q := fun h => b.root_ne (congrArg Subtype.val h)
  have hall : ∀ a : La Q, a = p ∨ a = q := fun a => by
    rcases (hm a.1).1 a.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hG : ∀ H : Finset (La Q), H ∈ Ga Q ↔ H = ∅ ∨ H = {p} ∨ H = {q} := by
    intro H
    rw [mem_Ga, RkModel.mem_gammaC_iff Q.cs Q.chi i b.uniq]
    have hinj : Function.Injective (fun H : Finset (La Q) => rt H) := Finset.map_injective _
    have e0 : (∅ : Finset (Q.B →₀ ℝ)) = rt (∅ : Finset (La Q)) := (Finset.map_empty _).symm
    have e1 : ({simpleRoot i} : Finset (Q.B →₀ ℝ)) = rt ({p} : Finset (La Q)) := by unfold rt; rw [Finset.map_singleton]; rfl
    have e2 : ({-simpleRoot i} : Finset (Q.B →₀ ℝ)) = rt ({q} : Finset (La Q)) := by unfold rt; rw [Finset.map_singleton]; rfl
    rw [e0, e1, e2]
    exact or_congr hinj.eq_iff (or_congr hinj.eq_iff hinj.eq_iff)
  have hth : ∀ k : ℕ, (Even k → th Q k p = p ∧ th Q k q = q) ∧ (¬ Even k → th Q k p = q ∧ th Q k q = p) := by
    have hv : ∀ k : ℕ, (Even k → (Rphi Q.chi)^[k] (simpleRoot i) = simpleRoot i ∧ (Rphi Q.chi)^[k] (-simpleRoot i) = -simpleRoot i) ∧
        (¬ Even k → (Rphi Q.chi)^[k] (simpleRoot i) = -simpleRoot i ∧ (Rphi Q.chi)^[k] (-simpleRoot i) = simpleRoot i) := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd Even.zero h⟩
      | succ k ih =>
        simp only [Function.iterate_succ', Function.comp_apply, Nat.even_add_one, not_not]
        constructor
        · intro h; rw [(ih.2 h).1, (ih.2 h).2]; exact ⟨b.rphi_neg, b.rphi_pos⟩
        · intro h; rw [(ih.1 h).1, (ih.1 h).2]; exact ⟨b.rphi_pos, b.rphi_neg⟩
    exact fun k => ⟨fun h => ⟨Subtype.ext ((hv k).1 h).1, Subtype.ext ((hv k).1 h).2⟩, fun h => ⟨Subtype.ext ((hv k).2 h).1, Subtype.ext ((hv k).2 h).2⟩⟩
  have o0 : oH k (∅ : Finset (La Q)) = 0 := by unfold oH; rw [Finset.image_empty, Finset.card_empty]
  have o1 : ∀ a : La Q, oH k ({a} : Finset (La Q)) = 1 := fun a => by unfold oH; rw [Finset.image_singleton, Finset.card_singleton]
  have hf : (Ga Q).filter (fun f => f.card = 0 ∧ f = f.map (th Q k).toEmbedding) = {∅} := by
    ext f
    rw [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h => h.2.1, fun h => by subst h; exact ⟨(hG _).2 (Or.inl rfl), rfl, (Finset.map_empty _).symm⟩⟩
  unfold TT
  rw [hf, Finset.sum_singleton, o0, hn]
  have hms : ∀ a : La Q, ({a} : Finset (La Q)).map (th Q k).toEmbedding = {th Q k a} := fun a => Finset.map_singleton _ _
  by_cases hk : Even k
  · rw [if_pos hk]
    have hH : (Ga Q).filter (fun H => ∅ ⊆ H ∧ H = H.map (th Q k).toEmbedding) = {∅, {p}, {q}} := by
      ext H
      rw [Finset.mem_filter, hG]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.empty_subset, true_and]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rcases h with rfl | rfl | rfl
      · exact (Finset.map_empty _).symm
      · rw [hms, ((hth k).1 hk).1]
      · rw [hms, ((hth k).1 hk).2]
    have n1 : ({p} : Finset (La Q)) ≠ {q} := fun h => hpq (Finset.singleton_injective h)
    rw [hH, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, o0, o1, o1]
    · norm_num
    · rw [Finset.mem_singleton]; exact n1
    · rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact Finset.singleton_ne_empty _ h.symm
      · exact Finset.singleton_ne_empty _ h.symm
  · rw [if_neg hk]
    have hH : (Ga Q).filter (fun H => ∅ ⊆ H ∧ H = H.map (th Q k).toEmbedding) = {∅} := by
      ext H
      rw [Finset.mem_filter, hG, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, -, h2⟩
        · exact h
        · rw [h, hms, ((hth k).2 hk).1] at h2
          exact absurd (Finset.singleton_injective h2) hpq
        · rw [h, hms, ((hth k).2 hk).2] at h2
          exact absurd (Finset.singleton_injective h2) hpq.symm
      · rintro rfl
        exact ⟨Or.inl rfl, Finset.empty_subset _, (Finset.map_empty _).symm⟩
    rw [hH, Finset.sum_singleton, o0]
    norm_num

/-- the pieces of degree `≥ 3` are zero -/
theorem a1_piece (hn : Fintype.card Q.B = 1) (ho : Q.chi.order = 2) {θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ}
    (hθ : Par1 Q θ) {d : ℕ} (hd : 3 ≤ d) : piece (Id θ) d = ⊥ := by
  have : Unique (Fin (Fintype.card Q.B)) := by rw [hn]; infer_instance
  have mono : ∀ (e : ℕ) (f : MvPolynomial (Fin (Fintype.card Q.B)) ℂ), f.IsHomogeneous e → ∃ a : ℂ, f = C a * X default ^ e := by
    intro e f hf
    refine ⟨f.coeff (Finsupp.single default e), ?_⟩
    rw [C_mul_X_pow_eq_monomial]
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra h0
      have h1 := hf h0
      apply h
      refine Finsupp.ext fun j => ?_
      rw [Unique.eq_default j, Finsupp.single_eq_same, ← h1]
      simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  obtain ⟨b, hb⟩ := mono _ _ (hθ.hom default)
  rw [ho] at hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hb
    have h1 := hθ.reg default 1 (by rw [hb, zero_mul]; exact Ideal.zero_mem _)
    have h2 : {g | ∃ j : Fin (Fintype.card Q.B), j.val < (default : Fin (Fintype.card Q.B)).val ∧ g = θ j} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, -⟩
      rw [Unique.eq_default j] at hj; exact lt_irrefl _ hj
    unfold Jc at h1
    rw [h2, Ideal.span_empty] at h1
    exact one_ne_zero ((Submodule.mem_bot _).mp h1)
  rw [eq_bot_iff]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨a, rfl⟩ := mono d f hf
  rw [Submodule.mem_bot]
  change Ideal.Quotient.mk (Id θ) _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have e : (C a * X default ^ d : MvPolynomial (Fin (Fintype.card Q.B)) ℂ) = (C (a * b⁻¹) * X default ^ (d - 3)) * θ default := by
    rw [hb, mul_mul_mul_comm, ← C_mul, ← pow_add, inv_mul_cancel_right₀ hb0]
    congr 2; omega
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨default, rfl⟩)

theorem kirkmanA1 : KirkmanA1 := by
  intro Q _ hn θ hθ
  obtain ⟨i⟩ : Nonempty Q.B := Fintype.card_pos_iff.mp (by omega)
  have b := RkModel.rkBase Q.cs Q.chi hn i
  obtain ⟨h, hh⟩ := TT_kirk Q θ hθ
  have ho : Q.chi.order = 2 := b.order_eq
  set c : ℕ → ℕ := fun d => Module.finrank ℂ (Representation.IntertwiningMap (extR Q (Fintype.card Q.B - 0)) (pieR (rF Q) (Id θ) h d)) with hc
  have hc3 : ∀ d, 3 ≤ d → c d = 0 := fun d hd => by
    have h1 := a1_piece hn ho hθ hd
    have h2 : Subsingleton (piece (Id θ) d) := by rw [h1]; infer_instance
    have h3 : Subsingleton (Representation.IntertwiningMap (extR Q (Fintype.card Q.B - 0)) (pieR (rF Q) (Id θ) h d)) :=
      ⟨fun f g => by apply DFunLike.ext; intro x; exact Subsingleton.elim _ _⟩
    exact Module.finrank_zero_of_subsingleton
  have hk : ∀ q : ℂ, kirk Q θ h 0 q = c 0 + c 1 * q + c 2 * q ^ 2 := by
    intro q
    unfold kirk
    rw [finsum_eq_sum_of_support_subset (s := Finset.range 3)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [hc, pow_zero, pow_one, mul_one]
    · intro d hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h3
      apply hd
      have := hc3 d (by omega)
      rw [hc] at this
      dsimp only at this ⊢
      rw [this, Nat.cast_zero, zero_mul]
  have m0 : mu Q 0 = 1 := by unfold mu; simp
  have m1 : mu Q 1 = Complex.exp (2 * Real.pi * Complex.I / 4) := by unfold mu; rw [ho]; congr 1; push_cast; ring
  have m1' : mu Q 1 = Complex.I := by
    rw [m1, show (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  have m2 : mu Q 2 = -1 := by
    unfold mu; rw [ho, show (2 * Real.pi * Complex.I * (2 : ℕ) / ((2 : ℕ) + 2) : ℂ) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have e0 := hh 0 0 (Nat.zero_le _)
  have e2 := hh 2 0 (Nat.zero_le _)
  rw [a1_TT b, m0, hk, hn] at e0
  rw [a1_TT b, m2, hk, hn] at e2
  norm_num at e0 e2
  have h1 : (c 0 + c 1 + c 2 : ℂ) = 1 := by linear_combination -e0
  have h2 : (c 1 : ℂ) = c 0 + c 2 + 1 := by linear_combination -e2
  have h1' : c 0 + c 1 + c 2 = 1 := by exact_mod_cast h1
  have h2' : c 1 = c 0 + c 2 + 1 := by exact_mod_cast h2
  have k0 : c 0 = 0 := by omega
  have k1 : c 1 = 1 := by omega
  have k2 : c 2 = 0 := by omega
  have hq : ∀ q : ℂ, kirk Q θ h 0 q = q := fun q => by rw [hk, k0, k1, k2]; push_cast; ring
  refine ⟨h, ?_, hq, m1, ?_⟩
  · rw [trace_RU, a1_TT b]; norm_num
  · rw [hq, m1']; simp
end
end HXREM6Aux

namespace HXREM6Aux
namespace Md
open F1 F16 F18 P6V
set_option maxHeartbeats 1000000

/-! ### The integral model: vectors with coordinates `a + b√2` in the basis of the simple roots -/

abbrev C2 := ℤ × ℤ
abbrev Vec (n : ℕ) := Fin n → C2
noncomputable def ev (x : C2) : ℝ := x.1 + x.2 * √2
def mul (x y : C2) : C2 := (x.1 * y.1 + 2 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

theorem ev_add (x y : C2) : ev (x + y) = ev x + ev y := by simp only [ev, Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem ev_sub (x y : C2) : ev (x - y) = ev x - ev y := by simp only [ev, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
theorem ev_neg (x : C2) : ev (-x) = -ev x := by simp only [ev, Prod.fst_neg, Prod.snd_neg]; push_cast; ring
theorem ev_zero : ev 0 = 0 := by simp [ev]
theorem ev_mul (x y : C2) : ev (mul x y) = ev x * ev y := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [ev, mul]; push_cast; linear_combination (-(x.2 : ℝ) * y.2) * h
theorem ev_inj {x y : C2} (h : ev x = ev y) : x = y := by
  have h1 : ((x.1 - y.1 : ℤ) : ℝ) = ((y.2 - x.2 : ℤ) : ℝ) * √2 := by simp only [ev] at h; push_cast; linarith
  have h2 : y.2 - x.2 = 0 := by
    by_contra h0
    have h3 : ((y.2 - x.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0
    apply irrational_sqrt_two
    exact ⟨((x.1 - y.1 : ℤ) : ℚ) / ((y.2 - x.2 : ℤ) : ℚ), by push_cast at h1 h3 ⊢; rw [h1]; field_simp⟩
  rw [h2] at h1
  have h4 : x.1 - y.1 = 0 := by exact_mod_cast (by simpa using h1 : ((x.1 - y.1 : ℤ) : ℝ) = 0)
  exact Prod.ext (by omega) (by omega)
theorem ev_list {ι : Type} (l : List ι) (f : ι → C2) : ev ((l.map f).sum) = (l.map fun i => ev (f i)).sum := by
  induction l with
  | nil => simp [ev_zero]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ev_add, ih]
theorem ev_nonneg {x : C2} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) : 0 ≤ ev x := by
  have : (0 : ℝ) ≤ x.1 := by exact_mod_cast h1
  have : (0 : ℝ) ≤ x.2 := by exact_mod_cast h2
  unfold ev; positivity

variable {n : ℕ}
noncomputable def dec (v : Vec n) : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => ev (v i)
theorem dec_apply (v : Vec n) (i : Fin n) : dec v i = ev (v i) := rfl
theorem dec_inj : Function.Injective (dec (n := n)) := fun v w h => funext fun i => ev_inj (DFunLike.congr_fun h i)
theorem dec_neg (v : Vec n) : dec (-v) = -dec v := Finsupp.ext fun i => by rw [Finsupp.neg_apply, dec_apply, dec_apply, Pi.neg_apply, ev_neg]

/-- the simple root `α_i` -/
def sv (i : Fin n) : Vec n := fun j => if j = i then (1, 0) else (0, 0)
theorem dec_sv (i : Fin n) : dec (sv i) = simpleRoot i := by
  refine Finsupp.ext fun j => ?_
  rw [dec_apply]
  unfold sv simpleRoot
  rw [Finsupp.single_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm]; simp [ev]
  · rw [if_neg h, if_neg (Ne.symm h)]; simp [ev]

variable (A : Fin n → Fin n → C2)
/-- the simple reflection `s_i` -/
def rf (i : Fin n) (v : Vec n) : Vec n := fun j => if j = i then v j - ((List.finRange n).map fun k => mul (A i k) (v k)).sum else v j

section Rep
variable {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} {A}
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "G" => CoxeterMatrix.geometricForm M

/-- `A` is the matrix of the numbers `2 (α_i, α_j)` -/
def IsGram (A : Fin n → Fin n → C2) (M : CoxeterMatrix (Fin n)) : Prop := ∀ i j, ev (A i j) = 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)

theorem expand (y : Fin n →₀ ℝ) : y = ∑ k, y k • simpleRoot k := by
  conv_lhs => rw [← Finsupp.univ_sum_single y]
  exact Finset.sum_congr rfl fun k _ => by simp [simpleRoot]

theorem pair_dec (hA : IsGram A M) (i : Fin n) (v : Vec n) :
    ev (((List.finRange n).map fun k => mul (A i k) (v k)).sum) = 2 * G (simpleRoot i) (dec v) := by
  rw [ev_list]
  have h : dec v = ∑ k, ev (v k) • simpleRoot k := expand (dec v)
  rw [h, map_sum, Finset.mul_sum, ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ev_mul, hA, map_smul, smul_eq_mul]; ring

theorem rf_dec (hA : IsGram A M) (i : Fin n) (v : Vec n) : dec (rf A i v) = σ (cs.simple i) (dec v) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, ← pair_dec hA]
  refine Finsupp.ext fun j => ?_
  rw [Finsupp.sub_apply, Finsupp.smul_apply, dec_apply, dec_apply, smul_eq_mul]
  unfold rf simpleRoot
  rw [Finsupp.single_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm, ev_sub, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero, sub_zero]

/-- The certificate of an orbit: `L` is closed under the reflections (`nx` are the positions of the images), and every member after the
first `s` is the image of an earlier one (`pa`). -/
def Closed (A : Fin n → Fin n → C2) (L : List (Vec n)) (nx : List (List ℕ)) : Prop :=
  ∀ k < L.length, ∀ i : Fin n, (nx.getD k []).getD i 0 < L.length ∧ rf A i (L.getD k 0) = L.getD ((nx.getD k []).getD i 0) 0
def Reach (A : Fin n → Fin n → C2) (L : List (Vec n)) (pa : List (ℕ × ℕ)) (s : ℕ) : Prop :=
  ∀ k < L.length, s ≤ k → (pa.getD k (0, 0)).1 < k ∧ ∃ i : Fin n, i.val = (pa.getD k (0, 0)).2 ∧ L.getD k 0 = rf A i (L.getD (pa.getD k (0, 0)).1 0)
instance (L : List (Vec n)) (nx) : Decidable (Closed A L nx) := by unfold Closed; infer_instance
instance (L : List (Vec n)) (pa s) : Decidable (Reach A L pa s) := by unfold Reach; infer_instance

theorem getD_mem {L : List (Vec n)} {k : ℕ} (h : k < L.length) : L.getD k 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem exists_getD {L : List (Vec n)} {v : Vec n} (h : v ∈ L) : ∃ k < L.length, L.getD k 0 = v := by
  obtain ⟨k, hk, h1⟩ := List.getElem_of_mem h
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk, h1]⟩

theorem closed_mem (hA : IsGram A M) {L : List (Vec n)} {nx} (hc : Closed A L nx) (w : W) :
    ∀ v ∈ L, ∃ v' ∈ L, dec v' = σ w (dec v) := by
  induction w using cs.simple_induction_left with
  | one => exact fun v hv => ⟨v, hv, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
  | mul_simple_left w i ih =>
    intro v hv
    obtain ⟨v', hv', h⟩ := ih v hv
    obtain ⟨k, hk, rfl⟩ := exists_getD hv'
    obtain ⟨h1, h2⟩ := hc k hk i
    exact ⟨_, getD_mem h1, by rw [← h2, rf_dec (cs := cs) hA, h, F16.Glue.geometricRepresentation_mul_apply]⟩

theorem reach_mem (hA : IsGram A M) {L : List (Vec n)} {pa s} (hr : Reach A L pa s) :
    ∀ k < L.length, ∃ j < s, ∃ w : W, (j < L.length ∧ dec (L.getD k 0) = σ w (dec (L.getD j 0))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h : s ≤ k
    · obtain ⟨h1, i, -, h2⟩ := hr k hk h
      obtain ⟨j, hj, w, hj', h3⟩ := ih _ h1 (h1.trans hk)
      exact ⟨j, hj, cs.simple i * w, hj', by rw [h2, rf_dec (cs := cs) hA, h3, F16.Glue.geometricRepresentation_mul_apply]⟩
    · exact ⟨k, by omega, 1, hk, by rw [F16.Glue.geometricRepresentation_one_apply]⟩

/-- the roots -/
theorem roots_eq (hA : IsGram A M) {L : List (Vec n)} {nx pa} (hc : Closed A L nx) (hr : Reach A L pa n)
    (hs : ∀ i : Fin n, i.val < L.length ∧ L.getD i 0 = sv i) : roots cs = {β | ∃ v ∈ L, dec v = β} := by
  ext β
  constructor
  · rintro ⟨w, i, rfl⟩
    obtain ⟨v', h1, h2⟩ := closed_mem (cs := cs) hA hc w (sv i) (by rw [← (hs i).2]; exact getD_mem (hs i).1)
    exact ⟨v', h1, by rw [h2, dec_sv]⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk, rfl⟩ := exists_getD hv
    obtain ⟨j, hj, w, -, h⟩ := reach_mem (cs := cs) hA hr k hk
    exact ⟨w, ⟨j, hj⟩, by rw [h, (hs ⟨j, hj⟩).2, dec_sv]⟩

/-- the stabiliser of a point of the open chamber is trivial -/
theorem free_point {x : Fin n →₀ ℝ} (hx : ∀ i, 0 < G (simpleRoot i) x) {w : W} (h : σ w x = x) : w = 1 := by
  by_contra h0
  have h1 : w⁻¹ ≠ 1 := fun h => h0 (inv_eq_one.mp h)
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
  have h2 : cs.length (w⁻¹ * cs.simple i) < cs.length (w⁻¹ * cs.simple i * cs.simple i) := by
    rw [cs.simple_mul_simple_cancel_right]; exact hi
  have h3 := F16.Glue.nonneg_of_length_lt cs _ i h2
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg] at h3
  have h4 : G (σ w⁻¹ (simpleRoot i)) x = G (simpleRoot i) x := by
    conv_rhs => rw [← h]
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel,
      F16.Glue.geometricRepresentation_one_apply]
  have h5 : 0 ≤ G (-σ w⁻¹ (simpleRoot i)) x := by
    rw [expand (-σ w⁻¹ (simpleRoot i)), map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (h3 k) (hx k).le
  rw [map_neg, LinearMap.neg_apply, h4] at h5
  linarith [hx i]

include cs in
/-- the order of the group -/
theorem card_group (hA : IsGram A M) {L : List (Vec n)} {nx pa} (hc : Closed A L nx) (hr : Reach A L pa 1) (hl : 0 < L.length)
    (hd : ∀ i : Fin n, 0 < ev (((List.finRange n).map fun k => mul (A i k) (L.getD 0 0 k)).sum)) (hn : L.Nodup) : Nat.card W = L.length := by
  have hx : ∀ i, 0 < G (simpleRoot i) (dec (L.getD 0 0)) := fun i => by have := hd i; rw [pair_dec hA] at this; linarith
  have h0 : L.getD 0 0 ∈ L := getD_mem hl
  choose f hf1 hf2 using fun w : W => closed_mem (cs := cs) hA hc w _ h0
  have e : W ≃ {v // v ∈ L} := by
    refine Equiv.ofBijective (fun w => ⟨f w, hf1 w⟩) ⟨fun a b h => ?_, fun ⟨v, hv⟩ => ?_⟩
    · have h1 : f a = f b := congrArg Subtype.val h
      have h2 : σ a (dec (L.getD 0 0)) = σ b (dec (L.getD 0 0)) := by rw [← hf2, ← hf2, h1]
      have h3 : σ (b⁻¹ * a) (dec (L.getD 0 0)) = dec (L.getD 0 0) := by
        rw [F16.Glue.geometricRepresentation_mul_apply, h2, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
          F16.Glue.geometricRepresentation_one_apply]
      exact (inv_mul_eq_one.mp (free_point (cs := cs) hx h3)).symm
    · obtain ⟨k, hk, rfl⟩ := exists_getD hv
      obtain ⟨j, hj, w, -, h⟩ := reach_mem (cs := cs) hA hr k hk
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨w, Subtype.ext (dec_inj (by rw [hf2, h]))⟩
  have e2 : Nat.card W = Nat.card {v // v ∈ L.toFinset} := Nat.card_congr (e.trans (Equiv.subtypeEquivRight fun v => List.mem_toFinset.symm))
  rw [e2, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hn]
end Rep
end Md
end HXREM6Aux

namespace HXREM6Aux
namespace Md
open F1 F16 F18 P6V
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
set_option maxHeartbeats 1000000
theorem mem_gamma {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (f : Finset (B →₀ ℝ)) : f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  unfold gammaC
  rw [Finset.mem_filter, Finset.mem_powerset]

variable {n : ℕ} (A : Fin n → Fin n → C2)

/-- the class product `c_e`, for the colour function `b` -/
def cp (b : Fin n → Bool) (e : Bool) (v : Vec n) : Vec n := ((List.finRange n).filter fun i => b i = e).foldr (fun i v => rf A i v) v
/-- the rotation of the labels -/
def rotV (b : Fin n → Bool) (v : Vec n) : Vec n :=
  if ∃ i, b i = false ∧ v = sv i then -v else if ∃ i, b i = true ∧ v = -sv i then -v else cp A b true (cp A b false v)

/-- the relation of compatibility on the positions of the list of the labels; the first `n` labels are the `-α_i` -/
def rel1 (Lb : List (Vec n)) (th : List ℕ) (P : ℕ) (a b : ℕ) : Bool :=
  (List.range P).any fun t => (List.finRange n).any fun i => (fun k => th.getD k 0)^[t] a == i.val && decide (Lb.getD ((fun k => th.getD k 0)^[t] b) 0 i = (0, 0))
def rel (Lb : List (Vec n)) (th : List ℕ) (P : ℕ) (a b : ℕ) : Bool := rel1 Lb th P a b && rel1 Lb th P b a

/-- the certificate of the labels: `Ls` are the roots, `Lb` the labels, `th` the rotation, `P` a period -/
structure LabOK (b : Fin n → Bool) (Ls Lb : List (Vec n)) (th : List ℕ) (P : ℕ) : Prop where
  pos : 0 < P
  len : n ≤ Lb.length
  fst : ∀ i : Fin n, Lb.getD i 0 = -sv i
  nn : ∀ k < Lb.length, n ≤ k → Lb.getD k 0 ∈ Ls ∧ ∀ j, 0 ≤ (Lb.getD k 0 j).1 ∧ 0 ≤ (Lb.getD k 0 j).2
  all : ∀ v ∈ Ls, v ∈ Lb ∨ ∃ j, (v j).1 ≤ 0 ∧ (v j).2 ≤ 0 ∧ v j ≠ 0
  nod : Lb.Nodup
  rot : ∀ k < Lb.length, th.getD k 0 < Lb.length ∧ rotV A b (Lb.getD k 0) = Lb.getD (th.getD k 0) 0
  per : ∀ k < Lb.length, (fun k => th.getD k 0)^[P] k = k

section Rep
variable {A} {W : Type} [Group W] [Finite W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem cp_dec (hA : IsGram A M) {b : Fin n → Bool} (hb : ∀ i, χ.colour i = b i) (e : Bool) (v : Vec n) :
    dec (cp A b e v) = σ (χ.prod e) (dec v) := by
  have h1 : ∀ l : List (Fin n), dec (l.foldr (fun i v => rf A i v) v) = σ (l.map cs.simple).prod (dec v) := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, F16.Glue.geometricRepresentation_one_apply]; rfl
    | cons a l ih => rw [List.foldr_cons, rf_dec (cs := cs) hA, ih, List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
  have h2 : (Finset.univ.filter fun i => χ.colour i = e) = ((List.finRange n).filter fun i => b i = e).toFinset := by
    ext i; simp [hb]
  have h3 : χ.prod e = (((List.finRange n).filter fun i => b i = e).map cs.simple).prod := by
    unfold Bicolouring.prod
    rw [← Finset.noncommProd_toFinset _ cs.simple (fun i hi j hj _ => χ.comm i j (by
      rw [← h2] at hi hj
      exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)) ((List.nodup_finRange n).filter _)]
    exact Finset.noncommProd_congr h2 (fun _ _ => rfl) _
  rw [h3, ← h1]; rfl

theorem rot_dec (hA : IsGram A M) {b : Fin n → Bool} (hb : ∀ i, χ.colour i = b i) (v : Vec n) : dec (rotV A b v) = Rphi χ (dec v) := by
  have e1 : (∃ i, χ.colour i = false ∧ dec v = simpleRoot i) ↔ ∃ i, b i = false ∧ v = sv i :=
    exists_congr fun i => by rw [hb, ← dec_sv, dec_inj.eq_iff]
  have e2 : (∃ i, χ.colour i = true ∧ dec v = -simpleRoot i) ↔ ∃ i, b i = true ∧ v = -sv i :=
    exists_congr fun i => by rw [hb, ← dec_sv, ← dec_neg, dec_inj.eq_iff]
  unfold rotV Rphi
  by_cases h1 : ∃ i, b i = false ∧ v = sv i
  · rw [if_pos h1, if_pos (e1.mpr h1), dec_neg]
  · rw [if_neg h1, if_neg (e1.not.mpr h1)]
    by_cases h2 : ∃ i, b i = true ∧ v = -sv i
    · rw [if_pos h2, if_pos (e2.mpr h2), dec_neg]
    · rw [if_neg h2, if_neg (e2.not.mpr h2), cp_dec hA hb, cp_dec hA hb, F16.Glue.geometricRepresentation_mul_apply]

variable {b : Fin n → Bool} {Ls Lb : List (Vec n)} {th : List ℕ} {P : ℕ}

theorem aPos_iff (h : LabOK A b Ls Lb th P) (hr : roots cs = {β | ∃ v ∈ Ls, dec v = β}) (a : Fin n →₀ ℝ) :
    a ∈ aPos cs ↔ ∃ k < Lb.length, dec (Lb.getD k 0) = a := by
  rw [F44.Bridge.mem_aPos]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨i, rfl⟩)
    · rw [hr] at h1
      obtain ⟨v, hv, rfl⟩ := h1
      rcases h.all v hv with h3 | ⟨j, h3, h4, h5⟩
      · obtain ⟨k, hk, rfl⟩ := exists_getD h3; exact ⟨k, hk, rfl⟩
      · exfalso
        have h6 : 0 ≤ ev (v j) := h2 j
        have h7 : 0 ≤ ev (-(v j)) := ev_nonneg (by simp [h3]) (by simp [h4])
        rw [ev_neg] at h7
        exact h5 (ev_inj (by rw [ev_zero]; linarith))
    · exact ⟨i, i.2.trans_le h.len, by rw [h.fst, dec_neg, dec_sv]⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hn : n ≤ k
    · obtain ⟨h1, h2⟩ := h.nn k hk hn
      exact Or.inl ⟨by rw [hr]; exact ⟨_, h1, rfl⟩, fun j => ev_nonneg (h2 j).1 (h2 j).2⟩
    · exact Or.inr ⟨⟨k, by omega⟩, by rw [h.fst ⟨k, by omega⟩, dec_neg, dec_sv]⟩

theorem th_lt (h : LabOK A b Ls Lb th P) {k : ℕ} (hk : k < Lb.length) (t : ℕ) : (fun k => th.getD k 0)^[t] k < Lb.length := by
  induction t with
  | zero => exact hk
  | succ t ih => rw [Function.iterate_succ_apply']; exact (h.rot _ ih).1

theorem rot_it (hA : IsGram A M) (hb : ∀ i, χ.colour i = b i) (h : LabOK A b Ls Lb th P) {k : ℕ} (hk : k < Lb.length) (t : ℕ) :
    (Rphi χ)^[t] (dec (Lb.getD k 0)) = dec (Lb.getD ((fun k => th.getD k 0)^[t] k) 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, ← rot_dec hA hb, (h.rot _ (th_lt h hk t)).2, Function.iterate_succ_apply']

theorem lab_inj (h : LabOK A b Ls Lb th P) {k l : ℕ} (hk : k < Lb.length) (hl : l < Lb.length) (e : dec (Lb.getD k 0) = dec (Lb.getD l 0)) : k = l := by
  have := dec_inj e
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at this
  exact (List.Nodup.getElem_inj_iff h.nod).mp this

theorem compat_iff (hA : IsGram A M) (hb : ∀ i, χ.colour i = b i) (h : LabOK A b Ls Lb th P) {k l : ℕ} (hk : k < Lb.length) (hl : l < Lb.length) :
    Compat χ (dec (Lb.getD k 0)) (dec (Lb.getD l 0)) ↔ rel1 Lb th P k l = true := by
  unfold rel1 Compat
  simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨t, i, h1, h2⟩
    have hm : ∀ {k}, k < Lb.length → (fun k => th.getD k 0)^[t % P] k = (fun k => th.getD k 0)^[t] k := fun {k} hk => by
      have hq : ∀ q, (fun k => th.getD k 0)^[P * q] k = k := fun q => by
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, h.per k hk, ih]
      conv_rhs => rw [← Nat.mod_add_div t P, Function.iterate_add_apply, hq]
    refine ⟨t % P, Nat.mod_lt _ h.pos, i, ?_, ?_⟩
    · rw [hm hk]
      rw [rot_it hA hb h hk] at h1
      refine lab_inj h (th_lt h hk t) (i.2.trans_le h.len) ?_
      rw [h1, h.fst, dec_neg, dec_sv]
    · rw [hm hl]
      rw [rot_it hA hb h hl, dec_apply] at h2
      exact ev_inj (h2.trans ev_zero.symm)
  · rintro ⟨t, -, i, h1, h2⟩
    refine ⟨t, i, ?_, ?_⟩
    · rw [rot_it hA hb h hk, h1, h.fst, dec_neg, dec_sv]
    · rw [rot_it hA hb h hl, dec_apply, h2]; exact ev_zero

/-- faces of the cluster complex and cliques -/
theorem gamma_iff (hA : IsGram A M) (hb : ∀ i, χ.colour i = b i) (h : LabOK A b Ls Lb th P) (hr : roots cs = {β | ∃ v ∈ Ls, dec v = β})
    (f : Finset (Fin n →₀ ℝ)) : f ∈ gammaC χ ↔ ∃ t : Finset ℕ, t ⊆ Finset.range Lb.length ∧ (∀ k ∈ t, ∀ l ∈ t, k ≠ l → rel Lb th P k l = true) ∧
      t.image (fun k => dec (Lb.getD k 0)) = f := by
  classical
  rw [mem_gamma]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(Finset.range Lb.length).filter fun k => dec (Lb.getD k 0) ∈ f, Finset.filter_subset _ _, fun k hk l hl hkl => ?_, ?_⟩
    · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
      have hk1 := Finset.mem_range.mp hk1
      have hl1 := Finset.mem_range.mp hl1
      have hne : dec (Lb.getD k 0) ≠ dec (Lb.getD l 0) := fun e => hkl (lab_inj h hk1 hl1 e)
      unfold rel
      rw [Bool.and_eq_true]
      exact ⟨(compat_iff hA hb h hk1 hl1).mp (h2 _ hk2 _ hl2 hne), (compat_iff hA hb h hl1 hk1).mp (h2 _ hl2 _ hk2 hne.symm)⟩
    · ext a
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
      · intro ha
        obtain ⟨k, hk, rfl⟩ := (aPos_iff h hr a).mp (h1 ha)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ha⟩, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩
    refine ⟨fun a ha => ?_, fun a ha c hc hac => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      exact (aPos_iff h hr _).mpr ⟨k, Finset.mem_range.mp (h1 hk), rfl⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      have := h2 k hk l hl fun e => hac (by rw [e])
      unfold rel at this
      rw [Bool.and_eq_true] at this
      exact (compat_iff hA hb h (Finset.mem_range.mp (h1 hk)) (Finset.mem_range.mp (h1 hl))).mpr this.1

/-- the number of the clusters -/
theorem card_clusters (hirr : IsIrreducible M) (hA : IsGram A M) (hb : ∀ i, χ.colour i = b i) (h : LabOK A b Ls Lb th P)
    (hr : roots cs = {β | ∃ v ∈ Ls, dec v = β}) : (clusters χ).card = HXP6TABAux.cnt (rel Lb th P) n (List.range Lb.length) := by
  classical
  have hs : ∀ a b, rel Lb th P a b = rel Lb th P b a := fun a b => Bool.and_comm _ _
  rw [← HXP6TABAux.card_cliques _ hs n _ List.nodup_range]
  have hinj : Set.InjOn (fun k => dec (Lb.getD k 0)) (Finset.range Lb.length : Set ℕ) := fun k hk l hl e =>
    lab_inj h (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) e
  symm
  refine Finset.card_bij (fun t _ => t.image fun k => dec (Lb.getD k 0)) (fun t ht => ?_) (fun t ht u hu e => ?_) (fun f hf => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.mp h1
    rw [List.toFinset_range] at h3
    refine (HXP6TABAux.mem_clusters { B := Fin n, M := M, G := W, cs := cs, chi := χ, irr := hirr } _).mpr
      ⟨(gamma_iff hA hb h hr _).mpr ⟨t, h3, fun a ha b hb' => h2 a ha b hb', rfl⟩, ?_⟩
    rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr h3)), h4]
    exact (Fintype.card_fin n).symm
  · have h3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
    have h4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).1
    rw [List.toFinset_range] at h3 h4
    have sub : ∀ {t u : Finset ℕ}, t ⊆ Finset.range Lb.length → u ⊆ Finset.range Lb.length →
        (t.image fun k => dec (Lb.getD k 0)) = (u.image fun k => dec (Lb.getD k 0)) → t ⊆ u := fun {t u} h3 h4 e k hk => by
      have h5 : dec (Lb.getD k 0) ∈ u.image fun k => dec (Lb.getD k 0) := e ▸ Finset.mem_image_of_mem _ hk
      obtain ⟨l, hl, h6⟩ := Finset.mem_image.mp h5
      exact hinj (h4 hl) (h3 hk) h6 ▸ hl
    exact Finset.Subset.antisymm (sub h3 h4 e) (sub h4 h3 e.symm)
  · obtain ⟨h1, h2⟩ := (HXP6TABAux.mem_clusters { B := Fin n, M := M, G := W, cs := cs, chi := χ, irr := hirr } f).mp hf
    obtain ⟨t, h3, h4, rfl⟩ := (gamma_iff hA hb h hr _).mp h1
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by rw [List.toFinset_range]; exact h3, ?_⟩, h4⟩, rfl⟩
    rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr h3))] at h2
    exact h2.trans (Fintype.card_fin n)

/-- the Coxeter number -/
theorem order_eq (hirr : IsIrreducible M) (hn : 0 < n) (hr : roots cs = {β | ∃ v ∈ Ls, dec v = β}) (hd : Ls.Nodup) {h : ℕ} (hl : Ls.length = n * h) :
    χ.order = h := by
  classical
  let χ₁ : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have h1 : (roots cs).ncard = Fintype.card (Fin n) * χ.order := F26.coxnum cs hirr χ₁
  have h2 : {β | ∃ v ∈ Ls, dec v = β} = ((Ls.toFinset.image dec : Finset (Fin n →₀ ℝ)) : Set (Fin n →₀ ℝ)) := by
    ext β; simp
  rw [hr, h2, Set.ncard_coe_finset, Finset.card_image_of_injective _ dec_inj, List.toFinset_card_of_nodup hd, hl, Fintype.card_fin] at h1
  exact (Nat.eq_of_mul_eq_mul_left hn h1).symm

/-- a column of Table 2 with its rank row -/
theorem column (hirr : IsIrreducible M) (hn : 2 ≤ n) {w h c f N r : ℕ} (p : ℕ) [Fact p.Prime] (hw : Nat.card W = w) (hh : χ.order = h)
    (hc : (clusters χ).card = c) (hf : w * c = f) (hN : (h + 1) ^ n = N) (hr : r + N = f) :
    P6TAB.Column ⟨Fin n, M, W, cs, χ, hirr⟩ w h c f N ∧ P6TAB.RankRow ⟨Fin n, M, W, cs, χ, hirr⟩ p r N := by
  have h4 : (facets (cpf cs χ)).card = f := by
    refine (HXP6TABAux.card_facets ⟨Fin n, M, W, cs, χ, hirr⟩).trans ?_
    change Nat.card W * (clusters χ).card = _
    rw [hw, hc, hf]
  refine ⟨⟨hw, hh, hc, h4, ?_, ?_⟩, ?_⟩
  · intro o ho' ho1 θ η rk hrk
    have h := ((P6COUNT.unitProof_P6COUNT.1 (Fin n) W M cs hirr (by simpa using hn) χ).2 o ho' ho1 _ _ rk hrk).2.2
    rw [hh, Fintype.card_fin, hN] at h
    exact h
  · change (h + 1) ^ Fintype.card (Fin n) = _
    rw [Fintype.card_fin, hN]
  · have h1 := P6TAB.unitProof_P6TAB.2 (ZMod p) ⟨Fin n, M, W, cs, χ, hirr⟩
    change _ + (χ.order + 1) ^ Fintype.card (Fin n) = (facets (cpf cs χ)).card at h1
    have e : (χ.order + 1) ^ Fintype.card (Fin n) = N := by rw [hh, Fintype.card_fin, hN]
    rw [h4, e] at h1
    unfold P6TAB.RankRow
    change _ ∧ (facets (cpf cs χ)).card - r = N
    rw [h4]
    constructor <;> omega
end Rep
end Md
end HXREM6Aux

namespace REM6
/-- The Coxeter matrix of type `D₄`: the node `1` is joined to the nodes `0`, `2` and `3`. -/
def matD4 : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 2, 2; 3, 1, 3, 3; 2, 3, 1, 2; 2, 3, 2, 1]
  isSymm := by unfold Matrix.IsSymm; decide
  diagonal := by decide
  off_diagonal := by intro i j; fin_cases i <;> fin_cases j <;> decide
end REM6

namespace HXREM6Aux
namespace Md
open F1 F16 F18 P6V
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
variable {n : ℕ}

theorem gram_of {A : Fin n → Fin n → C2} {M : CoxeterMatrix (Fin n)}
    (h : ∀ i j, (M i j, A i j) ∈ [((1 : ℕ), ((2, 0) : C2)), (2, (0, 0)), (3, (-1, 0)), (4, (0, -1))]) :
    IsGram A M := by
  intro i j
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h' := h i j
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> unfold ev
  · norm_num
  · norm_num
  · norm_num
  · push_cast; rw [Real.cos_pi_div_four]; ring

/-- a code of a vector -/
def code (v : Vec n) : ℤ := ((List.finRange n).foldl (fun z i => (z * 40 + (v i).1) * 40 + (v i).2) 0)
theorem nodup_code {L : List (Vec n)} {c : List ℤ} (h : L.map code = c) (hc : c.Nodup) : L.Nodup := List.Nodup.of_map _ (h ▸ hc)

theorem dom_of {f : Fin n → C2} (h : ∀ i, 0 ≤ (f i).1 ∧ 0 ≤ (f i).2 ∧ f i ≠ 0) : ∀ i, 0 < ev (f i) := fun i =>
  lt_of_le_of_ne (ev_nonneg (h i).1 (h i).2.1) fun e => (h i).2.2 (ev_inj (by rw [ev_zero]; exact e.symm))
def AA3 : Fin 3 → Fin 3 → C2 := ![![(2, 0), (-1, 0), (0, 0)], ![(-1, 0), (2, 0), (-1, 0)], ![(0, 0), (-1, 0), (2, 0)]]
def LsA3 : List (Vec 3) := [![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)], ![(-1, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0)],
  ![(0, 0), (1, 0), (1, 0)], ![(0, 0), (0, 0), (-1, 0)], ![(-1, 0), (-1, 0), (0, 0)], ![(1, 0), (1, 0), (1, 0)], ![(0, 0), (-1, 0), (-1, 0)], ![(-1, 0), (-1, 0), (-1, 0)]]
def nxA3 : List (List ℕ) := [[3, 4, 0], [4, 5, 6], [2, 6, 7], [0, 8, 3], [1, 0, 9], [8, 1, 10],
  [9, 2, 1], [7, 10, 2], [5, 3, 11], [6, 9, 4], [11, 7, 5], [10, 11, 8]]
def paA3 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 1), (4, 2),
  (5, 2), (8, 2)]
def LbA3 : List (Vec 3) := [![(-1, 0), (0, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 0)], ![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)],
  ![(1, 0), (1, 0), (0, 0)], ![(0, 0), (1, 0), (1, 0)], ![(1, 0), (1, 0), (1, 0)]]
def thA30 : List ℕ := [6, 4, 7, 0, 8, 2, 5, 3, 1]
def thA31 : List ℕ := [3, 8, 5, 7, 1, 6, 0, 2, 4]
def coA30 : Fin 3 → Bool := ![false, true, false]
def coA31 : Fin 3 → Bool := ![true, false, true]
def GpA3 : List (Vec 3) := [![(3, 0), (4, 0), (3, 0)], ![(1, 0), (4, 0), (3, 0)], ![(3, 0), (2, 0), (3, 0)], ![(3, 0), (4, 0), (1, 0)], ![(1, 0), (0, 0), (3, 0)], ![(1, 0), (4, 0), (1, 0)],
  ![(-1, 0), (2, 0), (3, 0)], ![(3, 0), (2, 0), (-1, 0)], ![(3, 0), (0, 0), (1, 0)], ![(-1, 0), (0, 0), (3, 0)], ![(1, 0), (0, 0), (-3, 0)], ![(1, 0), (-2, 0), (1, 0)],
  ![(-1, 0), (2, 0), (-1, 0)], ![(3, 0), (0, 0), (-1, 0)], ![(-3, 0), (0, 0), (1, 0)], ![(-1, 0), (0, 0), (-3, 0)], ![(1, 0), (-2, 0), (-3, 0)], ![(-3, 0), (-2, 0), (1, 0)],
  ![(-1, 0), (-4, 0), (-1, 0)], ![(-3, 0), (0, 0), (-1, 0)], ![(-1, 0), (-4, 0), (-3, 0)], ![(-3, 0), (-2, 0), (-3, 0)], ![(-3, 0), (-4, 0), (-1, 0)], ![(-3, 0), (-4, 0), (-3, 0)]]
def gxA3 : List (List ℕ) := [[1, 2, 3], [0, 4, 5], [6, 0, 7], [5, 8, 0], [9, 1, 10], [3, 11, 1], [2, 9, 12], [12, 13, 2],
  [14, 3, 13], [4, 6, 15], [15, 16, 4], [17, 5, 16], [7, 18, 6], [19, 7, 8], [8, 17, 19], [10, 20, 9],
  [21, 10, 11], [11, 14, 21], [22, 12, 20], [13, 22, 14], [23, 15, 18], [16, 23, 17], [18, 19, 23], [20, 21, 22]]
def gpA3 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 2), (3, 1), (4, 0), (4, 2), (5, 1),
  (6, 2), (7, 1), (8, 0), (9, 2), (10, 1), (11, 0), (12, 1), (13, 0), (15, 1), (16, 0), (18, 0), (20, 0)]
def gcA3 : List ℤ := [307456120, 102656120, 307328120, 307456040, 102400120, 102656040, -102271880, 307327960, 307200040, -102399880,
  102399880, 102272040, -102272040, 307199960, -307199960, -102400120, 102271880, -307327960, -102656040, -307200040,
  -102656120, -307328120, -307456040, -307456120]
def lcA3 : List ℤ := [102400000, 64000, 40, -102400000, 102464000, -64000, 64040, -40, -102464000, 102464040,
  -64040, -102464040]

theorem A3_gram : IsGram AA3 (CoxeterMatrix.A 3) := gram_of (by decide)
theorem A3_cl : Closed AA3 LsA3 nxA3 := by decide +kernel
theorem A3_re : Reach AA3 LsA3 paA3 3 := by decide +kernel
theorem A3_st : ∀ i : Fin 3, i.val < LsA3.length ∧ LsA3.getD i 0 = sv i := by decide +kernel
theorem A3_nd : LsA3.Nodup := nodup_code (c := lcA3) (by decide +kernel) (by decide +kernel)
theorem A3_gcl : Closed AA3 GpA3 gxA3 := by decide +kernel
theorem A3_gre : Reach AA3 GpA3 gpA3 1 := by decide +kernel
theorem A3_gnd : GpA3.Nodup := nodup_code (c := gcA3) (by decide +kernel) (by decide +kernel)
theorem A3_dom : ∀ i : Fin 3, 0 < ev (((List.finRange 3).map fun k => mul (AA3 i k) (GpA3.getD 0 0 k)).sum) := dom_of (by decide +kernel)
theorem A3_lab0 : LabOK AA3 coA30 LsA3 LbA3 thA30 6 where
  pos := by decide
  len := by decide +kernel
  fst := by decide +kernel
  nn := by decide +kernel
  all := by decide +kernel
  nod := by decide +kernel
  rot := by decide +kernel
  per := by decide +kernel
theorem A3_cnt0 : HXP6TABAux.cnt (rel LbA3 thA30 6) 3 (List.range LbA3.length) = 14 := by decide +kernel
theorem A3_lab1 : LabOK AA3 coA31 LsA3 LbA3 thA31 6 where
  pos := by decide
  len := by decide +kernel
  fst := by decide +kernel
  nn := by decide +kernel
  all := by decide +kernel
  nod := by decide +kernel
  rot := by decide +kernel
  per := by decide +kernel
theorem A3_cnt1 : HXP6TABAux.cnt (rel LbA3 thA31 6) 3 (List.range LbA3.length) = 14 := by decide +kernel

def AB3 : Fin 3 → Fin 3 → C2 := ![![(2, 0), (-1, 0), (0, 0)], ![(-1, 0), (2, 0), (0, -1)], ![(0, 0), (0, -1), (2, 0)]]
def LsB3 : List (Vec 3) := [![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)], ![(-1, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0)],
  ![(0, 0), (1, 0), (0, 1)], ![(0, 0), (0, 1), (1, 0)], ![(0, 0), (0, 0), (-1, 0)], ![(-1, 0), (-1, 0), (0, 0)], ![(1, 0), (1, 0), (0, 1)], ![(0, 0), (-1, 0), (0, -1)],
  ![(0, 1), (0, 1), (1, 0)], ![(0, 0), (0, -1), (-1, 0)], ![(-1, 0), (-1, 0), (0, -1)], ![(1, 0), (2, 0), (0, 1)], ![(0, -1), (0, -1), (-1, 0)], ![(-1, 0), (-2, 0), (0, -1)]]
def nxB3 : List (List ℕ) := [[3, 4, 0], [4, 5, 6], [2, 7, 8], [0, 9, 3], [1, 0, 10], [9, 1, 11],
  [10, 6, 1], [12, 2, 7], [8, 13, 2], [5, 3, 14], [6, 15, 4], [14, 11, 5],
  [7, 12, 12], [16, 8, 13], [11, 17, 9], [15, 10, 15], [13, 16, 16], [17, 14, 17]]
def paB3 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1),
  (4, 2), (5, 2), (7, 0), (8, 1), (9, 2), (10, 1), (13, 0), (14, 1)]
def LbB3 : List (Vec 3) := [![(-1, 0), (0, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 0)], ![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)],
  ![(1, 0), (1, 0), (0, 0)], ![(0, 0), (1, 0), (0, 1)], ![(0, 0), (0, 1), (1, 0)], ![(1, 0), (1, 0), (0, 1)], ![(0, 1), (0, 1), (1, 0)], ![(1, 0), (2, 0), (0, 1)]]
def thB30 : List ℕ := [6, 4, 8, 0, 11, 2, 7, 3, 10, 1, 5, 9]
def thB31 : List ℕ := [3, 9, 5, 7, 1, 10, 0, 6, 2, 11, 8, 4]
def coB30 : Fin 3 → Bool := ![false, true, false]
def coB31 : Fin 3 → Bool := ![true, false, true]
def GpB3 : List (Vec 3) := [![(4, 1), (6, 2), (3, 3)], ![(2, 1), (6, 2), (3, 3)], ![(4, 1), (4, 2), (3, 3)], ![(4, 1), (6, 2), (1, 3)], ![(2, 1), (2, 2), (3, 3)], ![(2, 1), (6, 2), (1, 3)],
  ![(0, 1), (4, 2), (3, 3)], ![(4, 1), (4, 2), (1, 1)], ![(4, 1), (4, 0), (1, 3)], ![(0, 1), (2, 2), (3, 3)], ![(2, 1), (2, 2), (1, -1)], ![(2, 1), (2, 0), (1, 3)],
  ![(0, 1), (4, 2), (1, 1)], ![(4, 1), (2, 0), (1, 1)], ![(0, -1), (4, 0), (1, 3)], ![(4, 1), (4, 0), (-1, 1)], ![(0, 1), (2, 2), (1, -1)], ![(2, 1), (-2, 0), (1, -1)],
  ![(0, -1), (2, 0), (1, 3)], ![(2, 1), (2, 0), (-1, -1)], ![(0, 1), (-2, 0), (1, 1)], ![(-2, -1), (2, 0), (1, 1)], ![(4, 1), (2, 0), (-1, 1)], ![(0, -1), (4, 0), (-1, 1)],
  ![(0, 1), (-4, 0), (1, -1)], ![(-4, -1), (-2, 0), (1, -1)], ![(2, 1), (-2, 0), (-1, -1)], ![(0, -1), (2, 0), (-1, -1)], ![(-2, -1), (-2, 0), (1, 1)], ![(0, 1), (-2, 0), (-1, -3)],
  ![(-2, -1), (2, 0), (-1, 1)], ![(0, -1), (-2, -2), (-1, 1)], ![(-4, -1), (-4, 0), (1, -1)], ![(0, 1), (-4, 0), (-1, -3)], ![(-4, -1), (-2, 0), (-1, -1)], ![(0, -1), (-4, -2), (-1, -1)],
  ![(-2, -1), (-2, 0), (-1, -3)], ![(-2, -1), (-2, -2), (-1, 1)], ![(0, -1), (-2, -2), (-3, -3)], ![(-4, -1), (-4, 0), (-1, -3)], ![(-4, -1), (-4, -2), (-1, -1)], ![(0, -1), (-4, -2), (-3, -3)],
  ![(-2, -1), (-6, -2), (-1, -3)], ![(-2, -1), (-2, -2), (-3, -3)], ![(-4, -1), (-6, -2), (-1, -3)], ![(-4, -1), (-4, -2), (-3, -3)], ![(-2, -1), (-6, -2), (-3, -3)], ![(-4, -1), (-6, -2), (-3, -3)]]
def gxB3 : List (List ℕ) := [[1, 2, 3], [0, 4, 5], [6, 0, 7], [5, 8, 0], [9, 1, 10], [3, 11, 1], [2, 9, 12], [12, 13, 2],
  [14, 3, 15], [4, 6, 16], [16, 17, 4], [18, 5, 19], [7, 20, 6], [21, 7, 22], [8, 18, 23], [23, 22, 8],
  [10, 24, 9], [25, 10, 26], [11, 14, 27], [27, 26, 11], [28, 12, 29], [13, 28, 30], [30, 15, 13], [15, 31, 14],
  [32, 16, 33], [17, 32, 34], [34, 19, 17], [19, 35, 18], [20, 21, 36], [36, 33, 20], [22, 37, 21], [37, 23, 38],
  [24, 25, 39], [39, 29, 24], [26, 40, 25], [40, 27, 41], [29, 42, 28], [31, 30, 43], [43, 41, 31], [33, 44, 32],
  [35, 34, 45], [45, 38, 35], [44, 36, 46], [38, 46, 37], [42, 39, 47], [41, 47, 40], [47, 43, 42], [46, 45, 44]]
def gpB3 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 2), (3, 1), (4, 0), (4, 2), (5, 1),
  (6, 2), (7, 1), (8, 0), (8, 2), (9, 2), (10, 1), (11, 0), (11, 2), (12, 1), (13, 0), (13, 2), (14, 2),
  (16, 1), (17, 0), (17, 2), (18, 2), (20, 0), (20, 2), (21, 2), (23, 1), (24, 0), (24, 2), (25, 2), (27, 1),
  (28, 2), (30, 1), (31, 2), (32, 2), (34, 1), (35, 2), (36, 1), (37, 2), (39, 1), (40, 2), (42, 2), (44, 2)]
def gcB3 : List ℤ := [412547323, 207747323, 412419323, 412547243, 207491323, 207747243, 2819323, 412419241, 412416043, 2691323,
  207491239, 207488043, 2819241, 412288041, -2303957, 412415961, 2691239, 207232039, -2431957, 207487959,
  2432041, -207231959, 412287961, -2304039, 2304039, -412287961, 207231959, -2432041, -207487959, 2431957,
  -207232039, -2691239, -412415961, 2303957, -412288041, -2819241, -207488043, -207491239, -2691323, -412416043,
  -412419241, -2819323, -207747243, -207491323, -412547243, -412419323, -207747323, -412547323]
def lcB3 : List ℤ := [102400000, 64000, 40, -102400000, 102464000, -64000, 64001, 1640, -40, -102464000,
  102464001, -64001, 2561640, -1640, -102464001, 102528001, -2561640, -102528001]

theorem B3_gram : IsGram AB3 (CoxeterMatrix.B 3) := gram_of (by decide)
theorem B3_cl : Closed AB3 LsB3 nxB3 := by decide +kernel
theorem B3_re : Reach AB3 LsB3 paB3 3 := by decide +kernel
theorem B3_st : ∀ i : Fin 3, i.val < LsB3.length ∧ LsB3.getD i 0 = sv i := by decide +kernel
theorem B3_nd : LsB3.Nodup := nodup_code (c := lcB3) (by decide +kernel) (by decide +kernel)
theorem B3_gcl : Closed AB3 GpB3 gxB3 := by decide +kernel
theorem B3_gre : Reach AB3 GpB3 gpB3 1 := by decide +kernel
theorem B3_gnd : GpB3.Nodup := nodup_code (c := gcB3) (by decide +kernel) (by decide +kernel)
theorem B3_dom : ∀ i : Fin 3, 0 < ev (((List.finRange 3).map fun k => mul (AB3 i k) (GpB3.getD 0 0 k)).sum) := dom_of (by decide +kernel)
theorem B3_lab0 : LabOK AB3 coB30 LsB3 LbB3 thB30 8 where
  pos := by decide
  len := by decide +kernel
  fst := by decide +kernel
  nn := by decide +kernel
  all := by decide +kernel
  nod := by decide +kernel
  rot := by decide +kernel
  per := by decide +kernel
theorem B3_cnt0 : HXP6TABAux.cnt (rel LbB3 thB30 8) 3 (List.range LbB3.length) = 20 := by decide +kernel
theorem B3_lab1 : LabOK AB3 coB31 LsB3 LbB3 thB31 8 where
  pos := by decide
  len := by decide +kernel
  fst := by decide +kernel
  nn := by decide +kernel
  all := by decide +kernel
  nod := by decide +kernel
  rot := by decide +kernel
  per := by decide +kernel
theorem B3_cnt1 : HXP6TABAux.cnt (rel LbB3 thB31 8) 3 (List.range LbB3.length) = 20 := by decide +kernel

def AD4 : Fin 4 → Fin 4 → C2 := ![![(2, 0), (-1, 0), (0, 0), (0, 0)], ![(-1, 0), (2, 0), (-1, 0), (-1, 0)], ![(0, 0), (-1, 0), (2, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0), (2, 0)]]
def LsD4 : List (Vec 4) := [![(1, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (1, 0)], ![(-1, 0), (0, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)],
  ![(0, 0), (-1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (1, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0), (1, 0)], ![(0, 0), (0, 0), (-1, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (-1, 0)], ![(-1, 0), (-1, 0), (0, 0), (0, 0)],
  ![(1, 0), (1, 0), (1, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (1, 0)], ![(0, 0), (-1, 0), (-1, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0), (-1, 0)], ![(0, 0), (1, 0), (1, 0), (1, 0)], ![(-1, 0), (-1, 0), (-1, 0), (0, 0)],
  ![(-1, 0), (-1, 0), (0, 0), (-1, 0)], ![(1, 0), (1, 0), (1, 0), (1, 0)], ![(0, 0), (-1, 0), (-1, 0), (-1, 0)], ![(-1, 0), (-1, 0), (-1, 0), (-1, 0)], ![(1, 0), (2, 0), (1, 0), (1, 0)], ![(-1, 0), (-2, 0), (-1, 0), (-1, 0)]]
def nxD4 : List (List ℕ) := [[4, 5, 0, 0], [5, 6, 7, 8], [2, 7, 9, 2], [3, 8, 3, 10], [0, 11, 4, 4], [1, 0, 12, 13],
  [11, 1, 14, 15], [12, 2, 1, 16], [13, 3, 16, 1], [9, 14, 2, 9], [10, 15, 10, 3], [6, 4, 17, 18],
  [7, 12, 5, 19], [8, 13, 19, 5], [17, 9, 6, 20], [18, 10, 20, 6], [19, 16, 8, 7], [14, 17, 11, 21],
  [15, 18, 21, 11], [16, 22, 13, 12], [21, 20, 15, 14], [20, 23, 18, 17], [22, 19, 22, 22], [23, 21, 23, 23]]
def paD4 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2),
  (3, 3), (4, 1), (5, 2), (5, 3), (6, 2), (6, 3), (7, 3), (11, 2), (11, 3), (12, 3),
  (14, 3), (17, 3), (19, 1), (21, 1)]
def LbD4 : List (Vec 4) := [![(-1, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (-1, 0)], ![(1, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0), (0, 0)],
  ![(0, 0), (0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (1, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (1, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0), (1, 0)], ![(1, 0), (1, 0), (1, 0), (0, 0)],
  ![(1, 0), (1, 0), (0, 0), (1, 0)], ![(0, 0), (1, 0), (1, 0), (1, 0)], ![(1, 0), (1, 0), (1, 0), (1, 0)], ![(1, 0), (2, 0), (1, 0), (1, 0)]]
def thD40 : List ℕ := [8, 5, 9, 10, 0, 15, 2, 3, 13, 12, 11, 7, 6, 4, 1, 14]
def thD41 : List ℕ := [4, 14, 6, 7, 13, 1, 12, 11, 0, 2, 3, 10, 9, 8, 15, 5]
def coD40 : Fin 4 → Bool := ![false, true, false, false]
def coD41 : Fin 4 → Bool := ![true, false, true, true]
def GpD4 : List (Vec 4) := [![(6, 0), (10, 0), (6, 0), (6, 0)], ![(4, 0), (10, 0), (6, 0), (6, 0)], ![(6, 0), (8, 0), (6, 0), (6, 0)], ![(6, 0), (10, 0), (4, 0), (6, 0)], ![(6, 0), (10, 0), (6, 0), (4, 0)], ![(4, 0), (6, 0), (6, 0), (6, 0)],
  ![(4, 0), (10, 0), (4, 0), (6, 0)], ![(4, 0), (10, 0), (6, 0), (4, 0)], ![(2, 0), (8, 0), (6, 0), (6, 0)], ![(6, 0), (8, 0), (2, 0), (6, 0)], ![(6, 0), (8, 0), (6, 0), (2, 0)], ![(6, 0), (6, 0), (4, 0), (6, 0)],
  ![(6, 0), (10, 0), (4, 0), (4, 0)], ![(6, 0), (6, 0), (6, 0), (4, 0)], ![(2, 0), (6, 0), (6, 0), (6, 0)], ![(4, 0), (6, 0), (0, 0), (6, 0)], ![(4, 0), (6, 0), (6, 0), (0, 0)], ![(4, 0), (4, 0), (4, 0), (6, 0)],
  ![(4, 0), (10, 0), (4, 0), (4, 0)], ![(4, 0), (4, 0), (6, 0), (4, 0)], ![(2, 0), (8, 0), (2, 0), (6, 0)], ![(2, 0), (8, 0), (6, 0), (2, 0)], ![(6, 0), (6, 0), (2, 0), (6, 0)], ![(6, 0), (8, 0), (2, 0), (2, 0)],
  ![(6, 0), (6, 0), (6, 0), (2, 0)], ![(0, 0), (6, 0), (4, 0), (6, 0)], ![(6, 0), (6, 0), (4, 0), (0, 0)], ![(6, 0), (4, 0), (4, 0), (4, 0)], ![(0, 0), (6, 0), (6, 0), (4, 0)], ![(6, 0), (6, 0), (0, 0), (4, 0)],
  ![(2, 0), (6, 0), (0, 0), (6, 0)], ![(2, 0), (6, 0), (6, 0), (0, 0)], ![(4, 0), (4, 0), (0, 0), (6, 0)], ![(4, 0), (6, 0), (0, 0), (0, 0)], ![(4, 0), (4, 0), (6, 0), (0, 0)], ![(0, 0), (4, 0), (4, 0), (6, 0)],
  ![(4, 0), (4, 0), (4, 0), (-2, 0)], ![(4, 0), (2, 0), (4, 0), (4, 0)], ![(0, 0), (4, 0), (6, 0), (4, 0)], ![(4, 0), (4, 0), (-2, 0), (4, 0)], ![(2, 0), (2, 0), (2, 0), (6, 0)], ![(2, 0), (8, 0), (2, 0), (2, 0)],
  ![(2, 0), (2, 0), (6, 0), (2, 0)], ![(0, 0), (6, 0), (2, 0), (6, 0)], ![(6, 0), (6, 0), (2, 0), (0, 0)], ![(6, 0), (2, 0), (2, 0), (2, 0)], ![(0, 0), (6, 0), (6, 0), (2, 0)], ![(6, 0), (6, 0), (0, 0), (2, 0)],
  ![(0, 0), (6, 0), (4, 0), (0, 0)], ![(6, 0), (4, 0), (4, 0), (0, 0)], ![(-2, 0), (4, 0), (4, 0), (4, 0)], ![(6, 0), (4, 0), (0, 0), (4, 0)], ![(0, 0), (6, 0), (0, 0), (4, 0)], ![(2, 0), (2, 0), (0, 0), (6, 0)],
  ![(2, 0), (6, 0), (0, 0), (0, 0)], ![(2, 0), (2, 0), (6, 0), (0, 0)], ![(0, 0), (4, 0), (0, 0), (6, 0)], ![(4, 0), (4, 0), (0, 0), (-2, 0)], ![(4, 0), (-2, 0), (0, 0), (0, 0)], ![(0, 0), (4, 0), (6, 0), (0, 0)],
  ![(4, 0), (4, 0), (-2, 0), (0, 0)], ![(0, 0), (4, 0), (4, 0), (-2, 0)], ![(4, 0), (2, 0), (4, 0), (-2, 0)], ![(-2, 0), (2, 0), (4, 0), (4, 0)], ![(4, 0), (2, 0), (-2, 0), (4, 0)], ![(0, 0), (4, 0), (-2, 0), (4, 0)],
  ![(0, 0), (2, 0), (2, 0), (6, 0)], ![(2, 0), (2, 0), (2, 0), (-4, 0)], ![(2, 0), (-2, 0), (2, 0), (2, 0)], ![(0, 0), (2, 0), (6, 0), (2, 0)], ![(2, 0), (2, 0), (-4, 0), (2, 0)], ![(0, 0), (6, 0), (2, 0), (0, 0)],
  ![(6, 0), (2, 0), (2, 0), (0, 0)], ![(-4, 0), (2, 0), (2, 0), (2, 0)], ![(6, 0), (2, 0), (0, 0), (2, 0)], ![(0, 0), (6, 0), (0, 0), (2, 0)], ![(0, 0), (-2, 0), (4, 0), (0, 0)], ![(-2, 0), (4, 0), (4, 0), (0, 0)],
  ![(6, 0), (4, 0), (0, 0), (0, 0)], ![(-2, 0), (4, 0), (0, 0), (4, 0)], ![(0, 0), (-2, 0), (0, 0), (4, 0)], ![(0, 0), (2, 0), (0, 0), (6, 0)], ![(2, 0), (2, 0), (0, 0), (-4, 0)], ![(2, 0), (-4, 0), (0, 0), (0, 0)],
  ![(0, 0), (2, 0), (6, 0), (0, 0)], ![(2, 0), (2, 0), (-4, 0), (0, 0)], ![(0, 0), (4, 0), (0, 0), (-2, 0)], ![(4, 0), (-2, 0), (0, 0), (-2, 0)], ![(-6, 0), (-2, 0), (0, 0), (0, 0)], ![(4, 0), (-2, 0), (-2, 0), (0, 0)],
  ![(0, 0), (4, 0), (-2, 0), (0, 0)], ![(0, 0), (-2, 0), (4, 0), (-2, 0)], ![(-2, 0), (2, 0), (4, 0), (-2, 0)], ![(4, 0), (2, 0), (-2, 0), (-2, 0)], ![(-2, 0), (2, 0), (-2, 0), (4, 0)], ![(0, 0), (-2, 0), (-2, 0), (4, 0)],
  ![(0, 0), (2, 0), (2, 0), (-4, 0)], ![(2, 0), (-2, 0), (2, 0), (-4, 0)], ![(-4, 0), (-2, 0), (2, 0), (2, 0)], ![(2, 0), (-2, 0), (-4, 0), (2, 0)], ![(0, 0), (2, 0), (-4, 0), (2, 0)], ![(0, 0), (-4, 0), (2, 0), (0, 0)],
  ![(-4, 0), (2, 0), (2, 0), (0, 0)], ![(6, 0), (2, 0), (0, 0), (0, 0)], ![(-4, 0), (2, 0), (0, 0), (2, 0)], ![(0, 0), (-4, 0), (0, 0), (2, 0)], ![(-2, 0), (-2, 0), (4, 0), (0, 0)], ![(0, 0), (-2, 0), (-6, 0), (0, 0)],
  ![(-2, 0), (4, 0), (0, 0), (0, 0)], ![(-2, 0), (-2, 0), (0, 0), (4, 0)], ![(0, 0), (-2, 0), (0, 0), (-6, 0)], ![(0, 0), (2, 0), (0, 0), (-4, 0)], ![(2, 0), (-4, 0), (0, 0), (-4, 0)], ![(-6, 0), (-4, 0), (0, 0), (0, 0)],
  ![(2, 0), (-4, 0), (-4, 0), (0, 0)], ![(0, 0), (2, 0), (-4, 0), (0, 0)], ![(0, 0), (-6, 0), (0, 0), (-2, 0)], ![(-6, 0), (-2, 0), (0, 0), (-2, 0)], ![(4, 0), (-2, 0), (-2, 0), (-2, 0)], ![(-6, 0), (-2, 0), (-2, 0), (0, 0)],
  ![(0, 0), (-6, 0), (-2, 0), (0, 0)], ![(-2, 0), (-2, 0), (4, 0), (-2, 0)], ![(0, 0), (-2, 0), (-6, 0), (-2, 0)], ![(-2, 0), (2, 0), (-2, 0), (-2, 0)], ![(-2, 0), (-2, 0), (-2, 0), (4, 0)], ![(0, 0), (-2, 0), (-2, 0), (-6, 0)],
  ![(0, 0), (-4, 0), (2, 0), (-4, 0)], ![(-4, 0), (-2, 0), (2, 0), (-4, 0)], ![(2, 0), (-2, 0), (-4, 0), (-4, 0)], ![(-4, 0), (-2, 0), (-4, 0), (2, 0)], ![(0, 0), (-4, 0), (-4, 0), (2, 0)], ![(-4, 0), (-4, 0), (2, 0), (0, 0)],
  ![(0, 0), (-4, 0), (-6, 0), (0, 0)], ![(-4, 0), (2, 0), (0, 0), (0, 0)], ![(-4, 0), (-4, 0), (0, 0), (2, 0)], ![(0, 0), (-4, 0), (0, 0), (-6, 0)], ![(-2, 0), (-2, 0), (-6, 0), (0, 0)], ![(-2, 0), (-6, 0), (0, 0), (0, 0)],
  ![(-2, 0), (-2, 0), (0, 0), (-6, 0)], ![(0, 0), (-6, 0), (0, 0), (-4, 0)], ![(-6, 0), (-4, 0), (0, 0), (-4, 0)], ![(2, 0), (-4, 0), (-4, 0), (-4, 0)], ![(-6, 0), (-4, 0), (-4, 0), (0, 0)], ![(0, 0), (-6, 0), (-4, 0), (0, 0)],
  ![(-6, 0), (-6, 0), (0, 0), (-2, 0)], ![(0, 0), (-6, 0), (-6, 0), (-2, 0)], ![(-6, 0), (-2, 0), (-2, 0), (-2, 0)], ![(-6, 0), (-6, 0), (-2, 0), (0, 0)], ![(0, 0), (-6, 0), (-2, 0), (-6, 0)], ![(-2, 0), (-2, 0), (-6, 0), (-2, 0)],
  ![(-2, 0), (-8, 0), (-2, 0), (-2, 0)], ![(-2, 0), (-2, 0), (-2, 0), (-6, 0)], ![(-4, 0), (-4, 0), (2, 0), (-4, 0)], ![(0, 0), (-4, 0), (-6, 0), (-4, 0)], ![(-4, 0), (-2, 0), (-4, 0), (-4, 0)], ![(-4, 0), (-4, 0), (-4, 0), (2, 0)],
  ![(0, 0), (-4, 0), (-4, 0), (-6, 0)], ![(-4, 0), (-4, 0), (-6, 0), (0, 0)], ![(-4, 0), (-6, 0), (0, 0), (0, 0)], ![(-4, 0), (-4, 0), (0, 0), (-6, 0)], ![(-2, 0), (-6, 0), (-6, 0), (0, 0)], ![(-2, 0), (-6, 0), (0, 0), (-6, 0)],
  ![(-6, 0), (-6, 0), (0, 0), (-4, 0)], ![(0, 0), (-6, 0), (-6, 0), (-4, 0)], ![(-6, 0), (-4, 0), (-4, 0), (-4, 0)], ![(-6, 0), (-6, 0), (-4, 0), (0, 0)], ![(0, 0), (-6, 0), (-4, 0), (-6, 0)], ![(-6, 0), (-6, 0), (-6, 0), (-2, 0)],
  ![(-6, 0), (-8, 0), (-2, 0), (-2, 0)], ![(-6, 0), (-6, 0), (-2, 0), (-6, 0)], ![(-2, 0), (-8, 0), (-6, 0), (-2, 0)], ![(-2, 0), (-8, 0), (-2, 0), (-6, 0)], ![(-4, 0), (-4, 0), (-6, 0), (-4, 0)], ![(-4, 0), (-10, 0), (-4, 0), (-4, 0)],
  ![(-4, 0), (-4, 0), (-4, 0), (-6, 0)], ![(-4, 0), (-6, 0), (-6, 0), (0, 0)], ![(-4, 0), (-6, 0), (0, 0), (-6, 0)], ![(-2, 0), (-6, 0), (-6, 0), (-6, 0)], ![(-6, 0), (-6, 0), (-6, 0), (-4, 0)], ![(-6, 0), (-10, 0), (-4, 0), (-4, 0)],
  ![(-6, 0), (-6, 0), (-4, 0), (-6, 0)], ![(-6, 0), (-8, 0), (-6, 0), (-2, 0)], ![(-6, 0), (-8, 0), (-2, 0), (-6, 0)], ![(-2, 0), (-8, 0), (-6, 0), (-6, 0)], ![(-4, 0), (-10, 0), (-6, 0), (-4, 0)], ![(-4, 0), (-10, 0), (-4, 0), (-6, 0)],
  ![(-4, 0), (-6, 0), (-6, 0), (-6, 0)], ![(-6, 0), (-10, 0), (-6, 0), (-4, 0)], ![(-6, 0), (-10, 0), (-4, 0), (-6, 0)], ![(-6, 0), (-8, 0), (-6, 0), (-6, 0)], ![(-4, 0), (-10, 0), (-6, 0), (-6, 0)], ![(-6, 0), (-10, 0), (-6, 0), (-6, 0)]]
def gxD4 : List (List ℕ) := [[1, 2, 3, 4], [0, 5, 6, 7], [8, 0, 9, 10], [6, 11, 0, 12], [7, 13, 12, 0], [14, 1, 15, 16], [3, 17, 1, 18], [4, 19, 18, 1],
  [2, 14, 20, 21], [20, 22, 2, 23], [21, 24, 23, 2], [25, 3, 22, 26], [18, 27, 4, 3], [28, 4, 29, 24], [5, 8, 30, 31], [30, 32, 5, 33],
  [31, 34, 33, 5], [35, 6, 32, 36], [12, 37, 7, 6], [38, 7, 39, 34], [9, 40, 8, 41], [10, 42, 41, 8], [43, 9, 11, 44], [41, 45, 10, 9],
  [46, 10, 47, 13], [11, 35, 43, 48], [48, 49, 44, 11], [50, 12, 51, 49], [13, 38, 52, 46], [52, 51, 13, 47], [15, 53, 14, 54], [16, 55, 54, 14],
  [56, 15, 17, 57], [54, 58, 16, 15], [59, 16, 60, 19], [17, 25, 56, 61], [61, 62, 57, 17], [63, 18, 64, 62], [19, 28, 65, 59], [65, 64, 19, 60],
  [66, 20, 53, 67], [23, 68, 21, 20], [69, 21, 70, 55], [22, 66, 25, 71], [71, 72, 26, 22], [73, 23, 74, 72], [24, 69, 75, 28], [75, 74, 24, 29],
  [26, 76, 71, 25], [77, 26, 78, 27], [27, 63, 79, 77], [79, 29, 27, 78], [29, 80, 28, 75], [81, 30, 40, 82], [33, 83, 31, 30], [84, 31, 85, 42],
  [32, 81, 35, 86], [86, 87, 36, 32], [88, 33, 89, 87], [34, 84, 90, 38], [90, 89, 34, 39], [36, 91, 86, 35], [92, 36, 93, 37], [37, 50, 94, 92],
  [94, 39, 37, 93], [39, 95, 38, 90], [40, 43, 81, 96], [96, 97, 82, 40], [98, 41, 99, 97], [42, 46, 100, 84], [100, 99, 42, 85], [44, 101, 48, 43],
  [102, 44, 103, 45], [45, 98, 104, 102], [104, 47, 45, 103], [47, 105, 46, 52], [106, 48, 107, 91], [49, 106, 108, 50], [108, 103, 49, 51], [51, 109, 50, 108],
  [109, 52, 95, 110], [53, 56, 66, 111], [111, 112, 67, 53], [113, 54, 114, 112], [55, 59, 115, 69], [115, 114, 55, 70], [57, 116, 61, 56], [117, 57, 118, 58],
  [58, 113, 119, 117], [119, 60, 58, 118], [60, 120, 59, 65], [121, 61, 122, 76], [62, 121, 123, 63], [123, 118, 62, 64], [64, 124, 63, 123], [124, 65, 80, 125],
  [67, 126, 111, 66], [127, 67, 128, 68], [68, 73, 129, 127], [129, 70, 68, 128], [70, 130, 69, 115], [131, 71, 132, 126], [72, 131, 133, 73], [133, 78, 72, 74],
  [74, 134, 73, 133], [134, 75, 130, 135], [76, 77, 136, 121], [136, 132, 76, 122], [78, 137, 77, 79], [80, 79, 124, 138], [138, 135, 125, 80], [82, 139, 96, 81],
  [140, 82, 141, 83], [83, 88, 142, 140], [142, 85, 83, 141], [85, 143, 84, 100], [144, 86, 145, 139], [87, 144, 146, 88], [146, 93, 87, 89], [89, 147, 88, 146],
  [147, 90, 143, 148], [91, 92, 149, 106], [149, 145, 91, 107], [93, 150, 92, 94], [95, 94, 109, 151], [151, 148, 110, 95], [152, 96, 153, 101], [97, 152, 154, 98],
  [154, 141, 97, 99], [99, 155, 98, 154], [155, 100, 105, 156], [101, 102, 157, 152], [157, 107, 101, 153], [103, 158, 102, 104], [105, 104, 155, 159], [159, 110, 156, 105],
  [107, 160, 106, 149], [158, 108, 160, 161], [110, 161, 151, 109], [162, 111, 163, 116], [112, 162, 164, 113], [164, 128, 112, 114], [114, 165, 113, 164], [165, 115, 120, 166],
  [116, 117, 167, 162], [167, 122, 116, 163], [118, 168, 117, 119], [120, 119, 165, 169], [169, 125, 166, 120], [122, 170, 121, 136], [168, 123, 170, 171], [125, 171, 138, 124],
  [126, 127, 172, 131], [172, 163, 126, 132], [128, 173, 127, 129], [130, 129, 134, 174], [174, 166, 135, 130], [132, 175, 131, 172], [137, 133, 175, 176], [135, 176, 174, 134],
  [175, 136, 137, 177], [176, 138, 177, 137], [139, 140, 178, 144], [178, 153, 139, 145], [141, 179, 140, 142], [143, 142, 147, 180], [180, 156, 148, 143], [145, 181, 144, 178],
  [150, 146, 181, 182], [148, 182, 180, 147], [181, 149, 150, 183], [182, 151, 183, 150], [153, 184, 152, 157], [179, 154, 184, 185], [156, 185, 159, 155], [160, 157, 158, 186],
  [161, 159, 186, 158], [186, 183, 161, 160], [163, 187, 162, 167], [173, 164, 187, 188], [166, 188, 169, 165], [170, 167, 168, 189], [171, 169, 189, 168], [189, 177, 171, 170],
  [187, 172, 173, 190], [188, 174, 190, 173], [177, 190, 176, 175], [184, 178, 179, 191], [185, 180, 191, 179], [183, 191, 182, 181], [191, 186, 185, 184], [190, 189, 188, 187]]
def gpD4 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 1),
  (3, 3), (4, 1), (5, 0), (5, 2), (5, 3), (6, 1), (6, 3), (7, 1), (8, 2), (8, 3), (9, 1), (9, 3),
  (10, 1), (11, 0), (11, 3), (12, 1), (13, 0), (13, 2), (14, 2), (14, 3), (15, 1), (15, 3), (16, 1), (17, 0),
  (17, 3), (18, 1), (19, 0), (19, 2), (20, 1), (20, 3), (21, 1), (22, 0), (22, 3), (23, 1), (24, 0), (24, 2),
  (25, 3), (26, 1), (27, 0), (27, 2), (28, 2), (30, 1), (30, 3), (31, 1), (32, 0), (32, 3), (33, 1), (34, 0),
  (34, 2), (35, 3), (36, 1), (37, 0), (37, 2), (38, 2), (40, 0), (40, 3), (41, 1), (42, 0), (42, 2), (43, 3),
  (44, 1), (45, 0), (45, 2), (46, 2), (48, 1), (49, 0), (49, 2), (50, 2), (52, 1), (53, 0), (53, 3), (54, 1),
  (55, 0), (55, 2), (56, 3), (57, 1), (58, 0), (58, 2), (59, 2), (61, 1), (62, 0), (62, 2), (63, 2), (65, 1),
  (66, 3), (67, 1), (68, 0), (68, 2), (69, 2), (71, 1), (72, 0), (72, 2), (73, 2), (75, 1), (76, 0), (76, 2),
  (77, 2), (79, 1), (80, 3), (81, 3), (82, 1), (83, 0), (83, 2), (84, 2), (86, 1), (87, 0), (87, 2), (88, 2),
  (90, 1), (91, 0), (91, 2), (92, 2), (94, 1), (95, 3), (96, 1), (97, 0), (97, 2), (98, 2), (100, 1), (101, 0),
  (101, 2), (102, 2), (104, 1), (105, 3), (106, 2), (108, 1), (109, 3), (111, 1), (112, 0), (112, 2), (113, 2), (115, 1),
  (116, 0), (116, 2), (117, 2), (119, 1), (120, 3), (121, 2), (123, 1), (124, 3), (126, 0), (126, 2), (127, 2), (129, 1),
  (130, 3), (131, 2), (133, 1), (134, 3), (136, 1), (137, 3), (139, 0), (139, 2), (140, 2), (142, 1), (143, 3), (144, 2),
  (146, 1), (147, 3), (149, 1), (150, 3), (152, 2), (154, 1), (155, 3), (157, 1), (158, 3), (160, 3), (162, 2), (164, 1),
  (165, 3), (167, 1), (168, 3), (170, 3), (172, 1), (173, 3), (175, 3), (178, 1), (179, 3), (181, 3), (184, 3), (187, 3)]
def gcD4 : List ℤ := [984064384240, 656384384240, 983859584240, 984064256240, 984064384160, 655974784240, 656384256240, 656384384160, 328499584240, 983859328240,
  983859584080, 983654656240, 984064256160, 983654784160, 328294784240, 655974400240, 655974784000, 655769856240, 656384256160, 655769984160,
  328499328240, 328499584080, 983654528240, 983859328080, 983654784080, 614656240, 983654656000, 983449856160, 614784160, 983654400160,
  328294400240, 328294784000, 655769600240, 655974400000, 655769984000, 409856240, 655769855920, 655565056160, 409984160, 655769472160,
  327884928240, 328499328080, 327885184080, 614528240, 983654528000, 983244928080, 614784080, 983654400080, 614656000, 983449856000,
  -327270143840, 983449600160, 614400160, 327884800240, 328294400000, 327885184000, 409600240, 655769599920, 655155200000, 409984000,
  655769472000, 409855920, 655565055920, -327474943840, 655564672160, 409472160, 204928240, 327884927840, 327475328080, 205184080,
  327884544080, 614528000, 983244928000, -655155071920, 983244800080, 614400080, -204544000, -327270144000, 983449600000, -327270399840,
  -204799840, 204800240, 327884799840, 327270400000, 205184000, 327884544000, 409599920, 655155199920, -983244800000, 655155072000,
  409472000, -204544080, -327474944080, 655564671920, -327475327840, -204927840, 204927840, 327475327840, -655564671920, 327474944080,
  204544080, -409472000, -655155072000, 983244800000, -655155199920, -409599920, -327884544000, -205184000, -327270400000, -327884799840,
  -204800240, 204799840, 327270399840, -983449600000, 327270144000, 204544000, -614400080, -983244800080, 655155071920, -983244928000,
  -614528000, -327884544080, -205184080, -327475328080, -327884927840, -204928240, -409472160, -655564672160, 327474943840, -655565055920,
  -409855920, -655769472000, -409984000, -655155200000, -655769599920, -409600240, -327885184000, -328294400000, -327884800240, -614400160,
  -983449600160, 327270143840, -983449856000, -614656000, -983654400080, -614784080, -983244928080, -983654528000, -614528240, -327885184080,
  -328499328080, -327884928240, -655769472160, -409984160, -655565056160, -655769855920, -409856240, -655769984000, -655974400000, -655769600240,
  -328294784000, -328294400240, -983654400160, -614784160, -983449856160, -983654656000, -614656240, -983654784080, -983859328080, -983654528240,
  -328499584080, -328499328240, -655769984160, -656384256160, -655769856240, -655974784000, -655974400240, -328294784240, -983654784160, -984064256160,
  -983654656240, -983859584080, -983859328240, -328499584240, -656384384160, -656384256240, -655974784240, -984064384160, -984064256240, -983859584240,
  -656384384240, -984064384240]
def lcD4 : List ℤ := [163840000000, 102400000, 64000, 40, -163840000000, 163942400000, -102400000, 102464000, 102400040, -64000,
  -40, -163942400000, 163942464000, 163942400040, -102464000, -102400040, 102464040, -163942464000, -163942400040, 163942464040,
  -102464040, -163942464040, 164044864040, -164044864040]

theorem D4_gram : IsGram AD4 (REM6.matD4) := gram_of (by decide)
theorem D4_cl : Closed AD4 LsD4 nxD4 := by decide +kernel
theorem D4_re : Reach AD4 LsD4 paD4 4 := by decide +kernel
theorem D4_st : ∀ i : Fin 4, i.val < LsD4.length ∧ LsD4.getD i 0 = sv i := by decide +kernel
theorem D4_nd : LsD4.Nodup := nodup_code (c := lcD4) (by decide +kernel) (by decide +kernel)
theorem D4_gcl : Closed AD4 GpD4 gxD4 := by decide +kernel
theorem D4_gre : Reach AD4 GpD4 gpD4 1 := by decide +kernel
theorem D4_gnd : GpD4.Nodup := nodup_code (c := gcD4) (by decide +kernel) (by decide +kernel)
theorem D4_dom : ∀ i : Fin 4, 0 < ev (((List.finRange 4).map fun k => mul (AD4 i k) (GpD4.getD 0 0 k)).sum) := dom_of (by decide +kernel)
theorem D4_lab0 : LabOK AD4 coD40 LsD4 LbD4 thD40 8 where
  pos := by decide
  len := by decide +kernel
  fst := by decide +kernel
  nn := by decide +kernel
  all := by decide +kernel
  nod := by decide +kernel
  rot := by decide +kernel
  per := by decide +kernel
theorem D4_cnt0 : HXP6TABAux.cnt (rel LbD4 thD40 8) 4 (List.range LbD4.length) = 50 := by decide +kernel
theorem D4_lab1 : LabOK AD4 coD41 LsD4 LbD4 thD41 8 where
  pos := by decide
  len := by decide +kernel
  fst := by decide +kernel
  nn := by decide +kernel
  all := by decide +kernel
  nod := by decide +kernel
  rot := by decide +kernel
  per := by decide +kernel
theorem D4_cnt1 : HXP6TABAux.cnt (rel LbD4 thD41 8) 4 (List.range LbD4.length) = 50 := by decide +kernel
end Md
end HXREM6Aux

namespace HXREM6Aux
namespace Md
open F1 F16 F18 P6V Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem irr3 {M : CoxeterMatrix (Fin 3)} (h1 : M 0 1 ≠ 2) (h2 : M 1 2 ≠ 2) : IsIrreducible M := by
  have a1 : (coxeterGraph M).Adj 0 1 := ⟨by decide, Or.inl (h1)⟩
  have a2 : (coxeterGraph M).Adj 1 2 := ⟨by decide, Or.inl (h2)⟩
  refine ⟨⟨0⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨1, fun j => ?_⟩⟩
  fin_cases j
  · exact a1.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable

theorem irrD4 : IsIrreducible REM6.matD4 := by
  have a1 : (coxeterGraph REM6.matD4).Adj 1 0 := ⟨by decide, Or.inl (by decide)⟩
  have a2 : (coxeterGraph REM6.matD4).Adj 1 2 := ⟨by decide, Or.inl (by decide)⟩
  have a3 : (coxeterGraph REM6.matD4).Adj 1 3 := ⟨by decide, Or.inl (by decide)⟩
  refine ⟨⟨0⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨1, fun j => ?_⟩⟩
  fin_cases j
  · exact a1.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable
  · exact a3.reachable

theorem colne {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : Fin n} (h : i ≠ j)
    (h2 : M i j ≠ 2) : χ.colour j = !χ.colour i := by
  have := F16.Glue.colour_ne_of_adj χ (i := i) (j := j) ⟨h, Or.inl h2⟩
  revert this; cases χ.colour i <;> cases χ.colour j <;> simp

section
variable {W : Type} [Group W] [Finite W]

theorem B3_col (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (χ : Bicolouring cs) (hirr : IsIrreducible (CoxeterMatrix.B 3)) (p : ℕ) [Fact p.Prime] :
    P6TAB.Column ⟨Fin 3, CoxeterMatrix.B 3, W, cs, χ, hirr⟩ 48 6 20 960 343 ∧ P6TAB.RankRow ⟨Fin 3, CoxeterMatrix.B 3, W, cs, χ, hirr⟩ p 617 343 := by
  have hr := roots_eq (cs := cs) B3_gram B3_cl B3_re B3_st
  have hw : Nat.card W = 48 := card_group (cs := cs) B3_gram B3_gcl B3_gre (by decide +kernel) B3_dom B3_gnd
  have hh : χ.order = 6 := order_eq hirr (by norm_num) hr B3_nd (by decide +kernel)
  have h1 := colne χ (i := 0) (j := 1) (by decide) (by decide)
  have h2 := colne χ (i := 1) (j := 2) (by decide) (by decide)
  have hc : (clusters χ).card = 20 := by
    cases h0 : χ.colour 0 with
    | false => exact (card_clusters hirr B3_gram (fun i => by fin_cases i <;> simp_all [coB30]) B3_lab0 hr).trans B3_cnt0
    | true => exact (card_clusters hirr B3_gram (fun i => by fin_cases i <;> simp_all [coB31]) B3_lab1 hr).trans B3_cnt1
  exact column hirr (by norm_num) p hw hh hc (by norm_num) (by norm_num) (by norm_num)

theorem D4_col (cs : CoxeterSystem REM6.matD4 W) (χ : Bicolouring cs) (hirr : IsIrreducible REM6.matD4) (p : ℕ) [Fact p.Prime] :
    P6TAB.Column ⟨Fin 4, REM6.matD4, W, cs, χ, hirr⟩ 192 6 50 9600 2401 ∧ P6TAB.RankRow ⟨Fin 4, REM6.matD4, W, cs, χ, hirr⟩ p 7199 2401 := by
  have hr := roots_eq (cs := cs) D4_gram D4_cl D4_re D4_st
  have hw : Nat.card W = 192 := card_group (cs := cs) D4_gram D4_gcl D4_gre (by decide +kernel) D4_dom D4_gnd
  have hh : χ.order = 6 := order_eq hirr (by norm_num) hr D4_nd (by decide +kernel)
  have h1 := colne χ (i := 1) (j := 0) (by decide) (by decide)
  have h2 := colne χ (i := 1) (j := 2) (by decide) (by decide)
  have h3 := colne χ (i := 1) (j := 3) (by decide) (by decide)
  have hc : (clusters χ).card = 50 := by
    cases h0 : χ.colour 1 with
    | true => exact (card_clusters hirr D4_gram (fun i => by fin_cases i <;> simp_all [coD40]) D4_lab0 hr).trans D4_cnt0
    | false => exact (card_clusters hirr D4_gram (fun i => by fin_cases i <;> simp_all [coD41]) D4_lab1 hr).trans D4_cnt1
  exact column hirr (by norm_num) p hw hh hc (by norm_num) (by norm_num) (by norm_num)
end
end Md
end HXREM6Aux

namespace REM6
open F1 F16 F18 P6V Classical
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Table 2, the columns `B₃` and `D₄`, for each of the two colourings, with the rows `r_p` and `f - r_p`, `p = 1000003`. -/
def ColumnsB3D4 : Prop :=
  Nat.Prime 1000003 ∧
  (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (χ : Bicolouring cs) (hirr : IsIrreducible (CoxeterMatrix.B 3)),
    P6TAB.Column ⟨Fin 3, CoxeterMatrix.B 3, W, cs, χ, hirr⟩ 48 6 20 960 343 ∧
    P6TAB.RankRow ⟨Fin 3, CoxeterMatrix.B 3, W, cs, χ, hirr⟩ 1000003 617 343) ∧
  (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem matD4 W) (χ : Bicolouring cs) (hirr : IsIrreducible matD4),
    P6TAB.Column ⟨Fin 4, matD4, W, cs, χ, hirr⟩ 192 6 50 9600 2401 ∧
    P6TAB.RankRow ⟨Fin 4, matD4, W, cs, χ, hirr⟩ 1000003 7199 2401) ∧
  IsIrreducible (CoxeterMatrix.B 3) ∧ IsIrreducible matD4
end REM6

namespace HXREM6Aux
open F1 F16 F18 P6V Classical
theorem columnsB3D4 : REM6.ColumnsB3D4 := by
  have hp : Nat.Prime 1000003 := by norm_num
  haveI : Fact (Nat.Prime 1000003) := ⟨hp⟩
  exact ⟨hp, fun W _ _ cs χ hirr => Md.B3_col cs χ hirr _, fun W _ _ cs χ hirr => Md.D4_col cs χ hirr _,
    Md.irr3 (by decide) (by decide), Md.irrD4⟩
end HXREM6Aux

namespace REM6
open F1 F16 F18 P6V Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- One entry of Example 2.8: the dimensions `d`, `d'` of `K(S, u)` and `K(SR, u)`, the common number `N` of spheres, and the reduced
Euler characteristics `e`, `e'`. -/
def RowA3 (Q : CoxFactor) (u : Q.G) (d d' : ℤ) (N : ℕ) (e e' : ℤ) : Prop :=
  (F1.dim (Kfw Q.cs Q.chi Refl.S u) = d ∧ F1.dim (Kfw Q.cs Q.chi Refl.SR u) = d') ∧
  (P6THMB.sphereNumber Q Refl.S u = N ∧ P6THMB.sphereNumber Q Refl.SR u = N) ∧
  LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = e ∧ LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) = e'

/-- Example 2.8 (`A₃`, the end nodes black): `W` is the symmetric group of four letters, `h = 4`, and the five classes. -/
def ExampleA3 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs),
    χ.colour 0 = true → χ.colour 1 = false → χ.colour 2 = true →
    ∃ hirr : IsIrreducible (CoxeterMatrix.A 3), χ.order = 4 ∧
      ∃ φ : W ≃* Equiv.Perm (Fin 4), (∀ i : Fin 3, φ (cs.simple i) = Equiv.swap i.castSucc i.succ) ∧
        ∀ u : W,
          ((φ u).cycleType = 0 → RowA3 ⟨Fin 3, CoxeterMatrix.A 3, W, cs, χ, hirr⟩ u 0 1 5 5 (-5)) ∧
          ((φ u).cycleType = {2} → RowA3 ⟨Fin 3, CoxeterMatrix.A 3, W, cs, χ, hirr⟩ u 0 1 3 3 (-3)) ∧
          ((φ u).cycleType = {3} → RowA3 ⟨Fin 3, CoxeterMatrix.A 3, W, cs, χ, hirr⟩ u (-1) 0 1 (-1) 1) ∧
          ((φ u).cycleType = {2, 2} → RowA3 ⟨Fin 3, CoxeterMatrix.A 3, W, cs, χ, hirr⟩ u 0 1 5 5 (-5)) ∧
          ((φ u).cycleType = {4} → RowA3 ⟨Fin 3, CoxeterMatrix.A 3, W, cs, χ, hirr⟩ u (-1) 0 1 (-1) 1)
end REM6

namespace HXREM6Aux
namespace A3
open F1 F16 F18 P6V Md REM6
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
open private localOrbits orbitSum orbit_sum_bridge rchi_conj from Library.Steps.P6h34t
open private cpf_iff from Library.Steps.P6l43b

section Bridge
open Finset
/-- the largest number of atoms of a face of the orbit complex, from the fixed faces -/
theorem sup_bridge {A V : Type} [DecidableEq A] [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y)
    (f : A → V) (hf : Function.Injective f) (D : A → A) (Z : Finset (Finset A))
    (hZ : Y.filter (fun s => s.image T = s) = Z.image (Finset.image f)) (hD : ∀ s ∈ Z, ∀ a ∈ s, T (f a) = f (D a)) :
    (F16.orbitC Y T).sup Finset.card = Z.sup fun s => (localOrbits D s).card := by
  have hi := Finset.image_injective hf
  have hmem : ∀ s ∈ Z, s.image f ∈ Y ∧ (s.image f).image T = s.image f := fun s hs => by
    have h := mem_image_of_mem (Finset.image f) hs
    rw [← hZ] at h
    exact (mem_filter (p := fun s : Finset V => s.image T = s)).mp h
  have hcard : ∀ s ∈ Z, ((F16.atoms Y T).filter fun a => a ⊆ s.image f).card = (localOrbits D s).card := by
    intro s hs
    have hfix : ∀ a ⊆ s, ((a.image f).image T = a.image f ↔ a.image D = a) := fun a ha => by
      rw [show (a.image f).image T = (a.image D).image f by
        rw [image_image, image_image]; exact image_congr fun v hv => hD s hs v (ha hv), hi.eq_iff]
    have hy : ∀ a ⊆ s, a.image f ∈ Y := fun a ha => hY.2 _ (hmem s hs).1 _ (image_subset_image ha)
    rw [← card_image_of_injective _ hi]
    congr 1
    ext x
    rw [mem_filter, OrbitApi.mem_atoms_iff, mem_image]
    constructor
    · rintro ⟨⟨-, h1, h2, h3⟩, h4⟩
      obtain ⟨a, ha, rfl⟩ := subset_image_iff.mp h4
      refine ⟨a, ?_, rfl⟩
      unfold localOrbits
      refine mem_filter.mpr ⟨mem_powerset.mpr ha, image_nonempty.mp h1, (hfix a ha).mp h2, fun t ht h5 h6 => ?_⟩
      have hta := mem_powerset.mp ht
      exact hi (h3 _ (hy _ (hta.trans ha)) (image_subset_image hta) (image_nonempty.mpr h5) ((hfix _ (hta.trans ha)).mpr h6))
    · rintro ⟨a, h, rfl⟩
      unfold localOrbits at h
      obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp h
      have ha := mem_powerset.mp h1
      refine ⟨⟨hy a ha, image_nonempty.mpr h2, (hfix a ha).mpr h3, fun t _ h5 h6 h7 => ?_⟩, image_subset_image ha⟩
      obtain ⟨t', h8, rfl⟩ := subset_image_iff.mp h5
      exact congrArg _ (h4 t' (mem_powerset.mpr h8) (image_nonempty.mp h6) ((hfix _ (h8.trans ha)).mp h7))
  obtain ⟨hU, hiU⟩ := F16.orbitC_faces Y T hY
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    have h1 := mem_image_of_mem (fun a : Finset (AtomOf V) => a.biUnion AtomOf.val) hx
    rw [hU, hZ] at h1
    obtain ⟨s, hs, h2⟩ := mem_image.mp h1
    have h3 : x ⊆ ((F16.atoms Y T).filter fun a => a ⊆ s.image f).map (AtomOf.emb V) := fun y hy => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp ((OrbitApi.mem_orbitC_iff.mp hx).1 hy)
      refine mem_map_of_mem _ (mem_filter.mpr ⟨ha, ?_⟩)
      rw [h2]
      exact fun v hv => mem_biUnion.mpr ⟨_, hy, hv⟩
    refine (card_le_card h3).trans ?_
    rw [card_map, hcard s hs]
    exact Finset.le_sup (f := fun s => (localOrbits D s).card) hs
  · refine Finset.sup_le fun s hs => ?_
    rw [← hcard s hs, ← card_map (AtomOf.emb V)]
    refine Finset.le_sup (f := Finset.card) (OrbitApi.mem_orbitC_iff.mpr ⟨map_subset_map.mpr (filter_subset _ _), ?_⟩)
    rw [OrbitApi.biUnion_map_emb, F16.biUnion_atoms_of_invariant _ _ hY _ (hmem s hs).1 (hmem s hs).2]
    exact (hmem s hs).1
end Bridge

def Pt : Fin 14 → Vec 3 := ![![(-3, 0), (-2, 0), (-1, 0)], ![(2, 0), (4, 0), (2, 0)], ![(-1, 0), (-2, 0), (-3, 0)], ![(3, 0), (2, 0), (1, 0)], ![(-2, 0), (-4, 0), (-2, 0)], ![(1, 0), (2, 0), (3, 0)], ![(1, 0), (-2, 0), (-1, 0)], ![(-1, 0), (-2, 0), (1, 0)], ![(2, 0), (0, 0), (2, 0)], ![(-1, 0), (2, 0), (1, 0)], ![(-2, 0), (0, 0), (-2, 0)], ![(1, 0), (2, 0), (-1, 0)], ![(-2, 0), (0, 0), (2, 0)], ![(2, 0), (0, 0), (-2, 0)]]
def nxP : Fin 14 → Fin 3 → Fin 14 := ![![6, 0, 0], ![1, 8, 1], ![2, 2, 7], ![9, 3, 3], ![4, 10, 4], ![5, 5, 11], ![0, 11, 6], ![7, 9, 2], ![12, 1, 13], ![3, 7, 9], ![13, 4, 12], ![11, 6, 5], ![8, 12, 10], ![10, 13, 8]]
def ngP : Fin 14 → Fin 14 := ![3, 4, 5, 0, 1, 2, 9, 11, 10, 6, 8, 7, 13, 12]
def La : Fin 9 → Vec 3 := ![![(-1, 0), (0, 0), (0, 0)], ![(0, 0), (-1, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 0)], ![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)], ![(1, 0), (1, 0), (0, 0)], ![(0, 0), (1, 0), (1, 0)], ![(1, 0), (1, 0), (1, 0)]]
def lp : Fin 9 → Fin 14 := ![0, 1, 2, 3, 4, 5, 6, 7, 8]
def flF : Refl → Fin 9 → Fin 9
  | Refl.S => ![3, 1, 5, 0, 8, 2, 7, 6, 4]
  | Refl.SR => ![0, 4, 2, 6, 1, 7, 3, 5, 8]
def njF : Refl → Fin 9 → Bool
  | Refl.S => ![false, true, false, false, false, false, false, false, false]
  | Refl.SR => ![true, false, true, false, false, false, false, false, false]
def Wd : List (List (Fin 3)) := [[], [0], [1], [2], [1, 0], [2, 0], [0, 1], [2, 1], [1, 2], [0, 1, 0], [2, 1, 0], [1, 2, 0], [2, 0, 1], [1, 2, 1], [0, 1, 2], [2, 0, 1, 0], [1, 2, 1, 0], [0, 1, 2, 0], [1, 2, 0, 1], [0, 1, 2, 1], [1, 2, 0, 1, 0], [0, 1, 2, 1, 0], [0, 1, 2, 0, 1], [0, 1, 2, 0, 1, 0]]
def Cq : List (Finset (Fin 9)) := [∅, {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {0, 1}, {0, 2}, {0, 4}, {0, 5}, {0, 7}, {1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {2, 6}, {3, 5}, {3, 6}, {3, 8}, {4, 6}, {4, 7}, {5, 7}, {5, 8}, {6, 7}, {6, 8}, {7, 8}, {0, 1, 2}, {0, 1, 5}, {0, 2, 4}, {0, 4, 7}, {0, 5, 7}, {1, 2, 3}, {1, 3, 5}, {2, 3, 6}, {2, 4, 6}, {3, 5, 8}, {3, 6, 8}, {4, 6, 7}, {5, 7, 8}, {6, 7, 8}]

/-- the word `w` on the positions of the points -/
def wk (w : List (Fin 3)) (p : Fin 14) : Fin 14 := w.foldr (fun i p => nxP p i) p
/-- the face over the labels `t` for the word `z` -/
def fc (t : Finset (Fin 9)) (z : List (Fin 3)) : Finset (Fin 9 × Fin 14) := t.image fun k => (k, wk z (lp k))
/-- the map `F ∘ u` on the vertices -/
def D (F : Refl) (u : List (Fin 3)) (v : Fin 9 × Fin 14) : Fin 9 × Fin 14 := (flF F v.1, if njF F v.1 then wk u v.2 else ngP (wk u v.2))
/-- the faces that `F ∘ u` fixes -/
def Z (F : Refl) (u : List (Fin 3)) : Finset (Finset (Fin 9 × Fin 14)) :=
  ((Cq.flatMap fun t => Wd.map fun z => fc t z).filter fun s => s.image (D F u) = s).toFinset

theorem c_nx : ∀ p i, rf AA3 i (Pt p) = Pt (nxP p i) := by decide +kernel
theorem c_ng : ∀ p, -Pt p = Pt (ngP p) := by decide +kernel
theorem c_la : ∀ k : Fin 9, La k = LbA3.getD k 0 := by decide +kernel
theorem c_len : LbA3.length = 9 := by decide +kernel
theorem c_lp : ∀ k, cp AA3 coA31 false (Pt (lp k)) - cp AA3 coA31 true (Pt (lp k)) = fun j => mul (4, 0) (La k j) := by decide +kernel
theorem c_inj : Function.Injective La ∧ Function.Injective Pt := by
  constructor <;> (intro a b h; revert h; revert a b; decide +kernel)
theorem c_cq : ∀ t : Finset (Fin 9), t ∈ Cq ↔ ∀ k ∈ t, ∀ l ∈ t, k ≠ l → rel LbA3 thA31 6 k.val l.val = true := by decide +kernel
/-- `S` on the label vectors -/
def srV (v : Vec 3) : Vec 3 := if ∃ i, coA31 i = false ∧ v = -sv i then v else if ∃ i, coA31 i = true ∧ (v = sv i ∨ v = -sv i) then -v else cp AA3 coA31 true v
theorem c_S : ∀ k, srV (La k) = La (flF Refl.S k) := by decide +kernel
theorem c_SR : ∀ k, srV (rotV AA3 coA31 (La k)) = La (flF Refl.SR k) := by decide +kernel
theorem c_nS : ∀ k, (njF Refl.S k = true ↔ ∃ i, coA31 i = false ∧ La k = -sv i) := by decide +kernel
theorem c_nSR : ∀ k, (njF Refl.SR k = true ↔ ∃ i, coA31 i = true ∧ La k = -sv i) := by decide +kernel
/-- the position of the image of the first point under a word -/
def gw (w : List (Fin 3)) : ℕ := w.foldr (fun (i : Fin 3) (p : ℕ) => (gxA3.getD p []).getD i.val 0) 0
theorem c_wd : ∀ k : Fin 24, gw (Wd.getD k.val []) = k.val := by decide +kernel
theorem c_wl : Wd.length = 24 ∧ GpA3.length = 24 := by decide +kernel

theorem v1S : orbitSum (D Refl.S []) (Z Refl.S []) = 5 ∧ ((Z Refl.S []).sup fun s => (localOrbits (D Refl.S []) s).card) = 1 := by decide +kernel
theorem v1R : orbitSum (D Refl.SR []) (Z Refl.SR []) = -5 ∧ ((Z Refl.SR []).sup fun s => (localOrbits (D Refl.SR []) s).card) = 2 := by decide +kernel
theorem v2S : orbitSum (D Refl.S [0]) (Z Refl.S [0]) = 3 ∧ ((Z Refl.S [0]).sup fun s => (localOrbits (D Refl.S [0]) s).card) = 1 := by decide +kernel
theorem v2R : orbitSum (D Refl.SR [0]) (Z Refl.SR [0]) = -3 ∧ ((Z Refl.SR [0]).sup fun s => (localOrbits (D Refl.SR [0]) s).card) = 2 := by decide +kernel
theorem v3S : orbitSum (D Refl.S [0, 1]) (Z Refl.S [0, 1]) = -1 ∧ ((Z Refl.S [0, 1]).sup fun s => (localOrbits (D Refl.S [0, 1]) s).card) = 0 := by decide +kernel
theorem v3R : orbitSum (D Refl.SR [0, 1]) (Z Refl.SR [0, 1]) = 1 ∧ ((Z Refl.SR [0, 1]).sup fun s => (localOrbits (D Refl.SR [0, 1]) s).card) = 1 := by decide +kernel
theorem v4S : orbitSum (D Refl.S [0, 2]) (Z Refl.S [0, 2]) = 5 ∧ ((Z Refl.S [0, 2]).sup fun s => (localOrbits (D Refl.S [0, 2]) s).card) = 1 := by decide +kernel
theorem v4R : orbitSum (D Refl.SR [0, 2]) (Z Refl.SR [0, 2]) = -5 ∧ ((Z Refl.SR [0, 2]).sup fun s => (localOrbits (D Refl.SR [0, 2]) s).card) = 2 := by decide +kernel
theorem v5S : orbitSum (D Refl.S [0, 1, 2]) (Z Refl.S [0, 1, 2]) = -1 ∧ ((Z Refl.S [0, 1, 2]).sup fun s => (localOrbits (D Refl.S [0, 1, 2]) s).card) = 0 := by decide +kernel
theorem v5R : orbitSum (D Refl.SR [0, 1, 2]) (Z Refl.SR [0, 1, 2]) = 1 ∧ ((Z Refl.SR [0, 1, 2]).sup fun s => (localOrbits (D Refl.SR [0, 1, 2]) s).card) = 1 := by decide +kernel

section
variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A 3) W} {χ : Bicolouring cs}
local notation "σ" => CoxeterSystem.geometricRepresentation cs
/-- the element of a word -/
abbrev wq (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (w : List (Fin 3)) : W := (List.map cs.simple w).prod
theorem wq_nil : wq cs [] = 1 := rfl
theorem wq_cons (i : Fin 3) (w : List (Fin 3)) : wq cs (i :: w) = cs.simple i * wq cs w := List.prod_cons

theorem wk_dec (w : List (Fin 3)) (p : Fin 14) : dec (Pt (wk w p)) = σ (wq cs w) (dec (Pt p)) := by
  induction w with
  | nil => rw [wq_nil, F16.Glue.geometricRepresentation_one_apply]; rfl
  | cons i w ih =>
    rw [wq_cons, F16.Glue.geometricRepresentation_mul_apply, ← ih, ← rf_dec (cs := cs) A3_gram, c_nx]; rfl

theorem words (z : W) : ∃ w ∈ Wd, z = wq cs w := by
  have hw : ∀ w : List (Fin 3), gw w < GpA3.length ∧
      dec (GpA3.getD (gw w) 0) = σ (wq cs w) (dec (GpA3.getD 0 0)) := by
    intro w
    induction w with
    | nil => exact ⟨by decide +kernel, by rw [wq_nil, F16.Glue.geometricRepresentation_one_apply]; rfl⟩
    | cons i w ih =>
      obtain ⟨h1, h2⟩ := A3_gcl _ ih.1 i
      refine ⟨h1, ?_⟩
      rw [wq_cons, F16.Glue.geometricRepresentation_mul_apply, ← ih.2, ← rf_dec (cs := cs) A3_gram, h2]; rfl
  obtain ⟨v, hv, h1⟩ := closed_mem (cs := cs) A3_gram A3_gcl z _ (getD_mem (L := GpA3) (k := 0) (by decide +kernel))
  obtain ⟨k, hk, rfl⟩ := exists_getD hv
  have hk' : k < 24 := c_wl.2 ▸ hk
  have h2 := (hw (Wd.getD k [])).2
  rw [show gw (Wd.getD k []) = k from c_wd ⟨k, hk'⟩, h1] at h2
  refine ⟨Wd.getD k [], ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (c_wl.1.symm ▸ hk')]; exact List.getElem_mem _
  · have h3 : σ ((wq cs (Wd.getD k []))⁻¹ * z) (dec (GpA3.getD 0 0)) = dec (GpA3.getD 0 0) := by
      rw [F16.Glue.geometricRepresentation_mul_apply, h2, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
        F16.Glue.geometricRepresentation_one_apply]
    have hx : ∀ i, 0 < CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot i) (dec (GpA3.getD 0 0)) := fun i => by
      have := A3_dom i; rw [pair_dec A3_gram] at this; linarith
    exact (inv_mul_eq_one.mp (free_point (cs := cs) hx h3)).symm

variable (h0 : χ.colour 0 = true) (h1 : χ.colour 1 = false) (h2 : χ.colour 2 = true)
include h0 h1 h2
theorem col31 (i : Fin 3) : χ.colour i = coA31 i := by fin_cases i <;> simp_all [coA31]

theorem lpt_dec (k : Fin 9) : lpt χ (dec (La k)) = (1 / 4 : ℝ) • dec (Pt (lp k)) := by
  let E : (Fin 3 →₀ ℝ) →ₗ[ℝ] (Fin 3 →₀ ℝ) := σ (χ.prod false) - σ (χ.prod true)
  have hs : Function.Surjective E := fun a => ⟨lpt χ a, lpt_char a⟩
  have hi : Function.Injective E := LinearMap.injective_iff_surjective.mpr hs
  apply hi
  have e1 : E (lpt χ (dec (La k))) = dec (La k) := lpt_char _
  rw [e1, map_smul]
  have e2 : E (dec (Pt (lp k))) = (4 : ℝ) • dec (La k) := by
    change σ (χ.prod false) _ - σ (χ.prod true) _ = _
    rw [← cp_dec A3_gram (col31 h0 h1 h2), ← cp_dec A3_gram (col31 h0 h1 h2)]
    refine Finsupp.ext fun j => ?_
    rw [Finsupp.sub_apply, dec_apply, dec_apply, ← ev_sub, ← Pi.sub_apply, c_lp, ev_mul, Finsupp.smul_apply, dec_apply, smul_eq_mul]
    congr 1; simp [ev]
  rw [e2, smul_smul]; norm_num

theorem S_dec (v : Vec 3) : Sphi χ (dec v) = dec (srV v) := by
  have hb := col31 h0 h1 h2
  have e1 : (∃ i, χ.colour i = false ∧ dec v = -simpleRoot i) ↔ ∃ i, coA31 i = false ∧ v = -sv i :=
    exists_congr fun i => by rw [hb, ← dec_sv, ← dec_neg, dec_inj.eq_iff]
  have e2 : (∃ i, χ.colour i = true ∧ (dec v = simpleRoot i ∨ dec v = -simpleRoot i)) ↔ ∃ i, coA31 i = true ∧ (v = sv i ∨ v = -sv i) :=
    exists_congr fun i => by rw [hb, ← dec_sv, ← dec_neg, dec_inj.eq_iff, dec_inj.eq_iff]
  unfold srV Sphi
  by_cases h3 : ∃ i, coA31 i = false ∧ v = -sv i
  · rw [if_pos h3, if_pos (e1.mpr h3)]
  · rw [if_neg h3, if_neg (e1.not.mpr h3)]
    by_cases h4 : ∃ i, coA31 i = true ∧ (v = sv i ∨ v = -sv i)
    · rw [if_pos h4, if_pos (e2.mpr h4), dec_neg]
    · rw [if_neg h4, if_neg (e2.not.mpr h4), cp_dec A3_gram hb]

theorem FL_dec (F : Refl) (k : Fin 9) : FL χ F (dec (La k)) = dec (La (flF F k)) := by
  cases F
  · change Sphi χ _ = _
    rw [S_dec h0 h1 h2, c_S]
  · change Sphi χ (Rphi χ _) = _
    rw [← rot_dec A3_gram (col31 h0 h1 h2), S_dec h0 h1 h2, c_SR]

theorem neg_dec (F : Refl) (k : Fin 9) : InNegJ χ F (dec (La k)) ↔ njF F k = true := by
  have hb := col31 h0 h1 h2
  cases F
  · rw [c_nS]; exact exists_congr fun i => by rw [hb, ← dec_sv, ← dec_neg, dec_inj.eq_iff]
  · rw [c_nSR]; exact exists_congr fun i => by rw [hb, ← dec_sv, ← dec_neg, dec_inj.eq_iff]
omit h0 h1 h2

/-- the vertex of a pair of positions -/
noncomputable def tv (v : Fin 9 × Fin 14) : CPFVtx (Fin 3) := ⟨dec (La v.1), (1 / 4 : ℝ) • dec (Pt v.2)⟩
theorem tv_inj : Function.Injective tv := by
  intro v w h
  have e1 : dec (La v.1) = dec (La w.1) := congrArg CPFVtx.root h
  have e2 : (1 / 4 : ℝ) • dec (Pt v.2) = (1 / 4 : ℝ) • dec (Pt w.2) := congrArg CPFVtx.pt h
  exact Prod.ext (c_inj.1 (dec_inj e1)) (c_inj.2 (dec_inj (smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) e2)))

variable (hirr : IsIrreducible (CoxeterMatrix.A 3))
include h0 h1 h2
theorem fc_dec (t : Finset (Fin 9)) (z : List (Fin 3)) :
    (fc t z).image tv = cfacet χ (t.image fun k => dec (La k)) (wq cs z) := by
  unfold fc cfacet
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun k _ => ?_
  change (⟨_, _⟩ : CPFVtx (Fin 3)) = ⟨_, _⟩
  rw [lpt_dec h0 h1 h2, map_smul, ← wk_dec]

include hirr in
theorem step_dec (F : Refl) (u : List (Fin 3)) (v : Fin 9 × Fin 14) (hv : tv v ∈ verts (cpf cs χ)) :
    Tmap χ F (wq cs u) (tv v) = tv (D F u v) := by
  have h3 := F44.Vert.act_mem_verts cs χ (wq cs u) hv
  have h4 := ((mapFormulas (χ := χ) hirr).2.2.1 F _ h3).1
  change Fx χ F (act cs (wq cs u) (tv v)) = _
  rw [h4]
  change (⟨FL χ F (dec (La v.1)), epsF χ F (dec (La v.1)) • σ (wq cs u) ((1 / 4 : ℝ) • dec (Pt v.2))⟩ : CPFVtx (Fin 3)) =
    ⟨dec (La (flF F v.1)), (1 / 4 : ℝ) • dec (Pt (if njF F v.1 then wk u v.2 else ngP (wk u v.2)))⟩
  rw [FL_dec h0 h1 h2, map_smul, ← wk_dec]
  congr 1
  unfold epsF
  by_cases h5 : njF F v.1 = true
  · rw [if_pos ((neg_dec h0 h1 h2 F _).mpr h5), if_pos h5, one_smul]
  · rw [if_neg ((neg_dec h0 h1 h2 F _).not.mpr h5), if_neg h5, ← c_ng, dec_neg, smul_neg, neg_one_smul]

theorem gam (f : Finset (Fin 3 →₀ ℝ)) : f ∈ gammaC χ ↔ ∃ t ∈ Cq, (t.image fun k => dec (La k)) = f := by
  classical
  have hr := roots_eq (cs := cs) A3_gram A3_cl A3_re A3_st
  rw [gamma_iff A3_gram (col31 h0 h1 h2) A3_lab1 hr]
  constructor
  · rintro ⟨t, h3, h4, rfl⟩
    rw [c_len] at h3
    refine ⟨Finset.univ.filter fun k : Fin 9 => k.val ∈ t, (c_cq _).mpr fun k hk l hl hkl =>
      h4 _ (Finset.mem_filter.mp hk).2 _ (Finset.mem_filter.mp hl).2 fun e => hkl (Fin.ext e), ?_⟩
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by rw [c_la]⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, Finset.mem_range.mp (h3 hk)⟩, hk, by rw [c_la]⟩
  · rintro ⟨t, h3, rfl⟩
    refine ⟨t.image Fin.val, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
      rw [c_len]; exact Finset.mem_range.mpr l.2
    · intro k hk l hl hkl
      obtain ⟨k, hk', rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨l, hl', rfl⟩ := Finset.mem_image.mp hl
      exact (c_cq t).mp h3 k hk' l hl' fun e => hkl (by rw [e])
    · rw [Finset.image_image]
      exact Finset.image_congr fun k _ => by simp only [Function.comp_apply, c_la]

include hirr in
theorem fixed_dec (F : Refl) (u : List (Fin 3)) :
    (cpf cs χ).filter (fun s => s.image (Tmap χ F (wq cs u)) = s) = (Z F u).image (Finset.image tv) ∧
      ∀ s ∈ Z F u, ∀ a ∈ s, Tmap χ F (wq cs u) (tv a) = tv (D F u a) := by
  classical
  have hf : ∀ t ∈ Cq, ∀ z : List (Fin 3), (fc t z).image tv ∈ cpf cs χ := fun t ht z => by
    rw [fc_dec h0 h1 h2]
    exact cpf_iff.mpr ⟨_, (gam h0 h1 h2 _).mpr ⟨t, ht, rfl⟩, _, rfl⟩
  have hst : ∀ t ∈ Cq, ∀ z : List (Fin 3), ∀ a ∈ fc t z, Tmap χ F (wq cs u) (tv a) = tv (D F u a) := fun t ht z a ha =>
    step_dec h0 h1 h2 hirr F u a (F44.Vert.mem_verts_of_mem_face cs χ (hf t ht z) (Finset.mem_image_of_mem _ ha))
  have hfx : ∀ t ∈ Cq, ∀ z : List (Fin 3), (((fc t z).image tv).image (Tmap χ F (wq cs u)) = (fc t z).image tv ↔ (fc t z).image (D F u) = fc t z) := fun t ht z => by
    rw [show ((fc t z).image tv).image (Tmap χ F (wq cs u)) = ((fc t z).image (D F u)).image tv by
      rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun a ha => hst t ht z a ha, (Finset.image_injective tv_inj).eq_iff]
  have hZ : ∀ s, s ∈ Z F u ↔ (∃ t ∈ Cq, ∃ z ∈ Wd, fc t z = s) ∧ s.image (D F u) = s := fun s => by
    unfold Z
    rw [List.mem_toFinset, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    simp only [List.mem_map]
  refine ⟨?_, fun s hs a ha => ?_⟩
  · ext s
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨E, hE, z, rfl⟩ := cpf_iff.mp h3
      obtain ⟨t, ht, rfl⟩ := (gam h0 h1 h2 E).mp hE
      obtain ⟨w, hw, rfl⟩ := words (cs := cs) z
      rw [← fc_dec h0 h1 h2] at h4 ⊢
      exact ⟨_, (hZ _).mpr ⟨⟨t, ht, w, hw, rfl⟩, (hfx t ht w).mp h4⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨⟨t, ht, w, hw, rfl⟩, h3⟩ := (hZ s).mp hs
      exact ⟨hf t ht w, (hfx t ht w).mpr h3⟩
  · obtain ⟨⟨t, ht, w, hw, rfl⟩, h3⟩ := (hZ s).mp hs
    exact hst t ht w a ha

include hirr in
theorem val (F : Refl) (u : List (Fin 3)) {e : ℤ} {c : ℕ} (hv : orbitSum (D F u) (Z F u) = e ∧ ((Z F u).sup fun s => (localOrbits (D F u) s).card) = c) :
    LCTRE.rchi (Kfw cs χ F (wq cs u)) = e ∧ F1.dim (Kfw cs χ F (wq cs u)) = (c : ℤ) - 1 := by
  obtain ⟨h3, h4⟩ := fixed_dec h0 h1 h2 hirr F u
  constructor
  · exact (orbit_sum_bridge (cpf cs χ) (Tmap χ F (wq cs u)) (cpf_isComplex cs χ) tv tv_inj (D F u) (Z F u) (by convert h3) h4).trans hv.1
  · unfold F1.dim
    congr 2
    exact (sup_bridge (cpf cs χ) (Tmap χ F (wq cs u)) (cpf_isComplex cs χ) tv tv_inj (D F u) (Z F u) (by convert h3) h4).trans hv.2
omit h0 h1 h2

include hirr in
theorem dim_conj (F : Refl) (g u : W) : F1.dim (Kfw cs χ F (g * u * g⁻¹)) = F1.dim (Kfw cs χ F u) := by
  classical
  have hle : ∀ g u : W, (Kfw cs χ F (g * u * g⁻¹)).sup Finset.card ≤ (Kfw cs χ F u).sup Finset.card := fun g u => by
    rw [P6KCONJ.unitProof_P6KCONJ (Fin 3) W _ cs hirr χ F g u]
    refine Finset.sup_le fun s hs => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.card_image_le.trans (Finset.le_sup (f := Finset.card) ht)
  have h3 := hle g⁻¹ (g * u * g⁻¹)
  rw [show g⁻¹ * (g * u * g⁻¹) * g⁻¹⁻¹ = u by group] at h3
  unfold F1.dim
  rw [le_antisymm (hle g u) h3]

include h0 h1 h2 in
theorem row (u : List (Fin 3)) {e e' : ℤ} {c c' N : ℕ}
    (hS : orbitSum (D Refl.S u) (Z Refl.S u) = e ∧ ((Z Refl.S u).sup fun s => (localOrbits (D Refl.S u) s).card) = c)
    (hR : orbitSum (D Refl.SR u) (Z Refl.SR u) = e' ∧ ((Z Refl.SR u).sup fun s => (localOrbits (D Refl.SR u) s).card) = c')
    (h3 : e.natAbs = N) (h4 : e'.natAbs = N) {d d' : ℤ} (h5 : (c : ℤ) - 1 = d) (h6 : (c' : ℤ) - 1 = d') (x : W) (hx : IsConj (wq cs u) x) :
    RowA3 ⟨Fin 3, CoxeterMatrix.A 3, W, cs, χ, hirr⟩ x d d' N e e' := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hx
  obtain ⟨a1, a2⟩ := val h0 h1 h2 hirr Refl.S u hS
  obtain ⟨b1, b2⟩ := val h0 h1 h2 hirr Refl.SR u hR
  let Q : CoxFactor := ⟨Fin 3, CoxeterMatrix.A 3, W, cs, χ, hirr⟩
  have rS : LCTRE.rchi (Kfw cs χ Refl.S (g * wq cs u * g⁻¹)) = e := (rchi_conj Q Refl.S g (wq cs u)).trans a1
  have rR : LCTRE.rchi (Kfw cs χ Refl.SR (g * wq cs u * g⁻¹)) = e' := (rchi_conj Q Refl.SR g (wq cs u)).trans b1
  refine ⟨⟨(dim_conj hirr _ g _).trans (a2.trans h5), (dim_conj hirr _ g _).trans (b2.trans h6)⟩, ⟨?_, ?_⟩, rS, rR⟩
  · exact (HXP6THMBAux.sphereNumber_eq Q Refl.S _).trans ((congrArg Int.natAbs rS).trans h3)
  · exact (HXP6THMBAux.sphereNumber_eq Q Refl.SR _).trans ((congrArg Int.natAbs rR).trans h4)
end

/-- the transpositions -/
def sw (i : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap i.castSucc i.succ
theorem sw_all : ∀ p : Equiv.Perm (Fin 4), ∃ w ∈ Wd, (w.map sw).prod = p := by decide +kernel
theorem sw_ct : (([0] : List (Fin 3)).map sw).prod.cycleType = {2} ∧ (([0, 1] : List (Fin 3)).map sw).prod.cycleType = {3} ∧
    (([0, 2] : List (Fin 3)).map sw).prod.cycleType = {2, 2} ∧ (([0, 1, 2] : List (Fin 3)).map sw).prod.cycleType = {4} := by decide +kernel
theorem sw_lift : (CoxeterMatrix.A 3).IsLiftable sw := by
  intro i j; revert i j; decide +kernel

theorem exampleA3 : ExampleA3 := by
  intro W _ _ cs χ h0 h1 h2
  have hirr : IsIrreducible (CoxeterMatrix.A 3) := irr3 (by decide) (by decide)
  have hr := roots_eq (cs := cs) A3_gram A3_cl A3_re A3_st
  have hw : Nat.card W = 24 := card_group (cs := cs) A3_gram A3_gcl A3_gre (by decide +kernel) A3_dom A3_gnd
  refine ⟨hirr, order_eq hirr (by norm_num) hr A3_nd (by decide +kernel), ?_⟩
  let ψ : W →* Equiv.Perm (Fin 4) := cs.lift ⟨sw, sw_lift⟩
  have hs : ∀ i, ψ (cs.simple i) = sw i := fun i => cs.lift_apply_simple sw_lift i
  have hl : ∀ w : List (Fin 3), ψ ((List.map cs.simple w).prod) = (w.map sw).prod := fun w => by
    rw [map_list_prod, List.map_map]; congr 1; exact List.map_congr_left fun i _ => hs i
  have hsur : Function.Surjective ψ := fun p => by obtain ⟨w, -, h⟩ := sw_all p; exact ⟨_, (hl w).trans h⟩
  have hbij : Function.Bijective ψ := (Nat.bijective_iff_surjective_and_card ψ).mpr ⟨hsur, by
    rw [hw, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl⟩
  let φ : W ≃* Equiv.Perm (Fin 4) := MulEquiv.ofBijective ψ hbij
  have hcj : ∀ (w : List (Fin 3)) (u : W), (φ u).cycleType = (w.map sw).prod.cycleType → IsConj ((List.map cs.simple w).prod) u := fun w u h => by
    have h3 : IsConj (ψ ((List.map cs.simple w).prod)) (ψ u) := by rw [hl]; exact Equiv.Perm.isConj_iff_cycleType_eq.mpr h.symm
    obtain ⟨g, hg⟩ := isConj_iff.mp h3
    obtain ⟨g', rfl⟩ := hsur g
    exact isConj_iff.mpr ⟨g', hbij.1 (by rw [map_mul, map_mul, map_inv, hg])⟩
  refine ⟨φ, hs, fun u => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · exact row h0 h1 h2 hirr [] v1S v1R (by decide) (by decide) (by norm_num) (by norm_num) u (hcj [] u (by rw [h]; simp))
  · exact row h0 h1 h2 hirr [0] v2S v2R (by decide) (by decide) (by norm_num) (by norm_num) u (hcj _ u (h.trans sw_ct.1.symm))
  · exact row h0 h1 h2 hirr [0, 1] v3S v3R (by decide) (by decide) (by norm_num) (by norm_num) u (hcj _ u (h.trans sw_ct.2.1.symm))
  · exact row h0 h1 h2 hirr [0, 2] v4S v4R (by decide) (by decide) (by norm_num) (by norm_num) u (hcj _ u (h.trans sw_ct.2.2.1.symm))
  · exact row h0 h1 h2 hirr [0, 1, 2] v5S v5R (by decide) (by decide) (by norm_num) (by norm_num) u (hcj _ u (h.trans sw_ct.2.2.2.symm))
end A3
end HXREM6Aux

namespace REM6
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- the rows of the table for `H₄`: the word `i₁⋯i_k`, the size, the length, `a`, `b` with trace `a + bφ`, the value for `S`, the value for `SR` -/
def H4Rows : List (List ℕ × ℕ × ℕ × ℤ × ℤ × ℤ × ℤ) :=
  [([], 1, 0, 4, 0, (-2281), (-2281)),
   ([1], 60, 1, 2, 0, (-165), (-165)),
   ([2, 1], 144, 2, 1, 1, 9, 9),
   ([3, 1], 450, 2, 0, 0, (-57), (-57)),
   ([3, 2], 400, 2, 1, 0, 11, 11),
   ([3, 2, 1], 720, 3, 0, 1, 5, 5),
   ([4, 2, 1], 720, 3, (-1), 1, 5, 5),
   ([4, 3, 1], 1200, 3, (-1), 0, 3, 3),
   ([4, 3, 2], 1800, 3, 0, 0, 3, 3),
   ([2, 1, 2, 1], 144, 4, 2, (-1), 9, 9),
   ([4, 3, 2, 1], 480, 4, (-1), 1, (-1), (-1)),
   ([3, 2, 1, 2, 1], 1200, 5, 1, 0, 3, 3),
   ([4, 2, 1, 2, 1], 720, 5, 0, (-1), 5, 5),
   ([4, 3, 2, 1, 2, 1], 720, 6, 0, 0, (-1), (-1)),
   ([3, 4, 2, 3, 2, 1, 2, 1], 480, 8, 0, 1, (-1), (-1)),
   ([3, 2, 1, 2, 3, 2, 1, 2, 1], 720, 9, 1, (-1), 5, 5),
   ([4, 3, 2, 1, 2, 3, 2, 1, 2, 1], 1200, 10, 0, 0, (-1), (-1)),
   ([3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 1], 24, 12, 0, 2, (-1), (-1)),
   ([3, 4, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 288, 14, 1, 0, (-1), (-1)),
   ([3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 60, 15, (-2), 0, (-165), (-165)),
   ([4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 144, 16, (-2), 1, 9, 9),
   ([4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 2, 1, 2, 1], 480, 16, 1, (-1), (-1), (-1)),
   ([4, 3, 2, 1, 2, 3, 4, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 720, 18, 0, 0, (-1), (-1)),
   ([4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 40, 20, 2, 0, (-1), (-1)),
   ([4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 400, 22, (-1), 0, 11, 11),
   ([3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 24, 24, (-2), 2, (-1), (-1)),
   ([3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 288, 26, (-1), 0, (-1), (-1)),
   ([4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 1], 480, 28, 0, (-1), (-1), (-1)),
   ([4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 1, 2, 1, 2, 3, 4, 2, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 60, 30, 0, 0, (-1), (-1)),
   ([3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 24, 36, 2, (-2), (-1), (-1)),
   ([4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 144, 38, (-1), (-1), 9, 9),
   ([4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 1, 2, 1, 2, 3, 4, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 2, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 40, 40, (-2), 0, (-1), (-1)),
   ([3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 24, 48, 0, (-2), (-1), (-1)),
   ([4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1], 1, 60, (-4), 0, (-2281), (-2281))]

/-- the printed node `k` in `1, 2, 3, 4` (the edge `{1,2}` is labelled `5`) is the node `4 - k` of Mathlib's `CoxeterMatrix.H₄` -/
def h4node (k : ℕ) : Fin 4 := Fin.ofNat 4 (4 - k)
def h4elt {W : Type} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₄ W) (l : List ℕ) : W := cs.wordProd (l.map h4node)
end REM6

namespace HXREM6Aux
namespace H4
open Finset F1 F16 F18 HXP6H34TAux
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open private Coeff cadd csub cmul gramTwice reflect reflect_eq vsub scale Vec wordMove wordMat simpleV evalC eval_inj eval_add decode decode_apply decode_simple decode_inj decode_word Represents represents_word represents_unique
  represents_mat_unique h4_gram h4_group_order kap kap_conj wd wd_append wd_reverse repW
  black h4_colours reflection rchi_formula allRoots_decode h4_roots_certificate labels_decode h4_period h4_points recF recF_st recF_nd recF_ok recT recT_st recT_nd recT_ok
  aggR sum_recs agg_eq rchi_swap from Library.Steps.P6h34t
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def U (i : Fin 34) : List (Fin 4) := (REM6.H4Rows.getD i.val default).1.map REM6.h4node
def sg (i : Fin 34) : ℕ := ([0, 1, 4, 3, 2, 8, 7, 6, 5, 10, 9, 12, 11, 13, 14, 15, 16, 17, 18, 19, 21, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] : List ℕ).getD i.val 0
def qw (i : Fin 34) : List (Fin 4) := ([[], [1, 2, 3, 0, 1, 2, 3, 2], [2], [3, 2, 3, 2, 1, 0], [2, 0, 1, 0], [3, 1], [2], [0], [2, 0], [2], [3, 0, 1, 0], [3, 1], [2], [3, 0, 1, 0], [3, 0, 1, 0], [3, 1], [3, 2, 3, 0], [1, 2, 0, 1, 0], [3, 0, 1, 0], [], [0], [3, 0, 1, 0], [3, 0, 1, 0], [2, 3, 0, 1, 0], [0, 1, 2, 3, 2, 1, 0], [1, 2, 0, 1, 0], [1, 2, 0, 1, 0], [1, 2, 0, 1, 0], [3, 1, 2, 3, 2, 0], [1, 2, 0, 1, 0], [2, 1, 0], [2, 3, 0, 1, 0], [1, 2, 0, 1, 0], []] : List (List (Fin 4))).getD i.val []
def X : List (List (Fin 4)) := [[], [0], [1, 0], [2, 1, 0], [3, 2, 1, 0], [2, 3, 2, 1, 0], [1, 2, 3, 2, 1, 0], [3, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 0], [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0], [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]]
def H : List (List (Fin 4)) := [[], [1], [2], [3], [2, 1], [3, 1], [1, 2], [3, 2], [2, 3], [1, 2, 1], [3, 2, 1], [2, 3, 1], [3, 1, 2], [2, 3, 2], [1, 2, 3], [3, 2, 3], [3, 1, 2, 1], [2, 3, 2, 1], [1, 2, 3, 1], [3, 2, 3, 1], [2, 3, 1, 2], [1, 2, 3, 2], [3, 2, 3, 2], [3, 1, 2, 3], [2, 3, 2, 3], [2, 3, 1, 2, 1], [1, 2, 3, 2, 1], [3, 2, 3, 2, 1], [3, 1, 2, 3, 1], [2, 3, 2, 3, 1], [1, 2, 3, 1, 2], [3, 2, 3, 1, 2], [3, 1, 2, 3, 2], [2, 3, 2, 3, 2], [2, 3, 1, 2, 3], [1, 2, 3, 2, 3], [1, 2, 3, 1, 2, 1], [3, 2, 3, 1, 2, 1], [3, 1, 2, 3, 2, 1], [2, 3, 2, 3, 2, 1], [2, 3, 1, 2, 3, 1], [1, 2, 3, 2, 3, 1], [3, 1, 2, 3, 1, 2], [2, 3, 2, 3, 1, 2], [2, 3, 1, 2, 3, 2], [1, 2, 3, 2, 3, 2], [1, 2, 3, 1, 2, 3], [3, 2, 3, 1, 2, 3], [3, 1, 2, 3, 1, 2, 1], [2, 3, 2, 3, 1, 2, 1], [2, 3, 1, 2, 3, 2, 1], [1, 2, 3, 2, 3, 2, 1], [1, 2, 3, 1, 2, 3, 1], [3, 2, 3, 1, 2, 3, 1], [2, 3, 1, 2, 3, 1, 2], [1, 2, 3, 2, 3, 1, 2], [1, 2, 3, 1, 2, 3, 2], [3, 2, 3, 1, 2, 3, 2], [3, 1, 2, 3, 1, 2, 3], [2, 3, 2, 3, 1, 2, 3], [2, 3, 1, 2, 3, 1, 2, 1], [1, 2, 3, 2, 3, 1, 2, 1], [1, 2, 3, 1, 2, 3, 2, 1], [3, 2, 3, 1, 2, 3, 2, 1], [3, 1, 2, 3, 1, 2, 3, 1], [2, 3, 2, 3, 1, 2, 3, 1], [1, 2, 3, 1, 2, 3, 1, 2], [3, 2, 3, 1, 2, 3, 1, 2], [3, 1, 2, 3, 1, 2, 3, 2], [2, 3, 2, 3, 1, 2, 3, 2], [2, 3, 1, 2, 3, 1, 2, 3], [1, 2, 3, 2, 3, 1, 2, 3], [1, 2, 3, 1, 2, 3, 1, 2, 1], [3, 2, 3, 1, 2, 3, 1, 2, 1], [3, 1, 2, 3, 1, 2, 3, 2, 1], [2, 3, 2, 3, 1, 2, 3, 2, 1], [2, 3, 1, 2, 3, 1, 2, 3, 1], [1, 2, 3, 2, 3, 1, 2, 3, 1], [3, 1, 2, 3, 1, 2, 3, 1, 2], [2, 3, 2, 3, 1, 2, 3, 1, 2], [2, 3, 1, 2, 3, 1, 2, 3, 2], [1, 2, 3, 2, 3, 1, 2, 3, 2], [1, 2, 3, 1, 2, 3, 1, 2, 3], [3, 2, 3, 1, 2, 3, 1, 2, 3], [3, 1, 2, 3, 1, 2, 3, 1, 2, 1], [2, 3, 2, 3, 1, 2, 3, 1, 2, 1], [2, 3, 1, 2, 3, 1, 2, 3, 2, 1], [1, 2, 3, 2, 3, 1, 2, 3, 2, 1], [1, 2, 3, 1, 2, 3, 1, 2, 3, 1], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2], [1, 2, 3, 2, 3, 1, 2, 3, 1, 2], [1, 2, 3, 1, 2, 3, 1, 2, 3, 2], [3, 2, 3, 1, 2, 3, 1, 2, 3, 2], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1], [1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 1], [1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 1], [3, 2, 3, 1, 2, 3, 1, 2, 3, 2, 1], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1], [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 2], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3], [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 1], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 2], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3], [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 1], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 2], [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 1], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1]]
/-- a vector with the coordinates `(a₀ + b₀φ, …, a₃ + b₃φ)` -/
structure P4 where
  a0 : ℤ
  b0 : ℤ
  a1 : ℤ
  b1 : ℤ
  a2 : ℤ
  b2 : ℤ
  a3 : ℤ
  b3 : ℤ
deriving DecidableEq
def rP (i : Fin 4) (v : P4) : P4 :=
  match i, v with
  | 0, ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩ => ⟨a1 - a0, b1 - b0, a1, b1, a2, b2, a3, b3⟩
  | 1, ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩ => ⟨a0, b0, a0 + a2 - a1, b0 + b2 - b1, a2, b2, a3, b3⟩
  | 2, ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩ => ⟨a0, b0, a1, b1, a1 + b3 - a2, b1 + (a3 + b3) - b2, a3, b3⟩
  | 3, ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩ => ⟨a0, b0, a1, b1, a2, b2, b2 - a3, a2 + b2 - b3⟩
def app (w : List (Fin 4)) (v : P4) : P4 := w.foldr rP v
def toV (v : P4) : Fin 4 → ℤ × ℤ := ![(v.a0, v.b0), (v.a1, v.b1), (v.a2, v.b2), (v.a3, v.b3)]
def eP (j : Fin 4) : P4 :=
  match j with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
def mP (w : List (Fin 4)) : P4 × P4 × P4 × P4 := (app w (eP 0), app w (eP 1), app w (eP 2), app w (eP 3))

theorem toV_inj : Function.Injective toV := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  rcases v with ⟨_, _, _, _, _, _, _, _⟩
  rcases w with ⟨_, _, _, _, _, _, _, _⟩
  simp [toV] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]
theorem toV_eP (j : Fin 4) : toV (eP j) = simpleV j := by
  fin_cases j <;> funext i <;> fin_cases i <;> rfl
theorem rP_bridge (i : Fin 4) (v : P4) : toV (rP i v) = reflect i (toV v) := by
  rcases v with ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
  rw [reflect_eq]
  funext j
  fin_cases i <;> fin_cases j <;> refine Prod.ext ?_ ?_ <;>
    simp +decide [toV, rP, vsub, scale, simpleV, cmul, csub, gramTwice, Fin.sum_univ_four] <;> ring
theorem app_bridge (w : List (Fin 4)) (v : P4) : toV (app w v) = wordMove w (toV v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change toV (rP i (app w v)) = reflect i (wordMove w (toV v))
    rw [rP_bridge, ih]

def pp : P4 := ⟨0, 2, 1, 3, 2, 4, 2, 3⟩
def qq : P4 := ⟨3, 1, 7, 2, 5, 9, 8, 4⟩
def cod (v : P4) : ℕ := (v.a0 + 1000 + 2048 * (v.b0 + 1000 + 2048 * (v.a1 + 1000 + 2048 * (v.b1 + 1000 + 2048 * (v.a2 + 1000 + 2048 * (v.b2 + 1000 + 2048 * (v.a3 + 1000 + 2048 * (v.b3 + 1000)))))))).toNat
def la (u : List (Fin 4)) : List ℕ := X.map fun x => cod (app (x.reverse ++ u ++ x) qq)
def lb (v : List (Fin 4)) : List ℕ := H.map fun h => cod (app (h ++ v ++ h.reverse) qq)
def cnt (L M : List ℕ) : ℕ := (L.map fun a => (M.filter fun b => Nat.beq a b).length).sum
def size (i : Fin 34) : ℕ := (REM6.H4Rows.getD i.val default).2.1
/-- the trace of a word in the model -/
def tc (w : List (Fin 4)) : ℤ × ℤ :=
  ((app w (eP 0)).a0 + (app w (eP 1)).a1 + (app w (eP 2)).a2 + (app w (eP 3)).a3,
   (app w (eP 0)).b0 + (app w (eP 1)).b1 + (app w (eP 2)).b2 + (app w (eP 3)).b3)

theorem c_conj : ∀ i : Fin 34, mP (qw i ++ U i ++ (qw i).reverse) = mP (repW (sg i)) := by decide +kernel
theorem c_cnt : ∀ i : Fin 34, cnt (la (U i)) (lb (U i)) * size i = 14400 := by decide +kernel
theorem c_inv : ∀ i j : Fin 34, tc (U i) = tc (U j) → tc (U i ++ U i) = tc (U j ++ U j) → tc (U i ++ U i ++ U i) = tc (U j ++ U j ++ U j) → i = j := by
  decide +kernel
theorem c_X : (X.map fun x => app x pp).Nodup ∧ X.length = 120 := by decide +kernel
theorem c_H : (H.map mP).Nodup ∧ H.length = 120 ∧ ∀ h ∈ H, app h pp = pp := by decide +kernel
theorem c_sg : ∀ i : Fin 34, sg i < 34 ∧ (∀ j : Fin 34, sg i = sg j → i = j) := by decide +kernel
theorem c_su : ∀ j < 34, ∃ i : Fin 34, sg i = j := by decide +kernel
theorem c_sum : ∑ i : Fin 34, size i = 14400 := by decide +kernel
def val (i : Fin 34) : ℤ := (REM6.H4Rows.getD i.val default).2.2.2.2.2.1
theorem c_val : ∀ i : Fin 34, (120 * val i + 120) * (size i : ℤ) = aggR recF (sg i) * 14400 := by decide +kernel

section
variable (Q : CoxFactor) (e : Q.B ≃ Fin 4) (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))
include hm

theorem app_eq {l r : List (Fin 4)} (h : wd Q e l = wd Q e r) (v : P4) : app l v = app r v := by
  have hg := h4_gram Q e hm
  apply toV_inj
  apply decode_inj e
  rw [app_bridge, app_bridge, ← decode_word e Q.cs hg, ← decode_word e Q.cs hg]
  exact congrArg (fun g => Q.cs.geometricRepresentation g (decode e (toV v))) h

theorem wordMat_eq (l : List (Fin 4)) (j : Fin 4) : wordMat l j = toV (app l (eP j)) := by
  rw [app_bridge, toV_eP]; rfl

theorem wd_mP {l r : List (Fin 4)} : wd Q e l = wd Q e r ↔ mP l = mP r := by
  have hg := h4_gram Q e hm
  constructor
  · intro h
    simp only [mP, app_eq Q e hm h]
  · intro h
    simp only [mP, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have hM : wordMat l = wordMat r := by
      funext j
      rw [wordMat_eq Q e hm, wordMat_eq Q e hm]
      fin_cases j
      · exact congrArg toV h0
      · exact congrArg toV h1
      · exact congrArg toV h2
      · exact congrArg toV h3
    exact represents_unique e Q.cs (represents_word e Q.cs hg l) (hM ▸ represents_word e Q.cs hg r)

theorem trace_wd (l : List (Fin 4)) :
    LinearMap.trace ℝ (Q.B →₀ ℝ) (Q.cs.geometricRepresentation (wd Q e l)) = (tc l).1 + (tc l).2 * Real.goldenRatio := by
  have hg := h4_gram Q e hm
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Finsupp.basisSingleOne : Module.Basis Q.B ℝ (Q.B →₀ ℝ)), Matrix.trace]
  have h1 : ∀ b : Q.B, Matrix.diag (LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (Q.cs.geometricRepresentation (wd Q e l))) b =
      evalC (toV (app l (eP (e b))) (e b)) := by
    intro b
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change Q.cs.geometricRepresentation (wd Q e l) (simpleRoot b) b = _
    have h := represents_word e Q.cs hg l (e b)
    rw [Equiv.symm_apply_apply] at h
    rw [← wordMat_eq Q e hm]
    exact DFunLike.congr_fun h b
  rw [Finset.sum_congr rfl fun b _ => h1 b, Equiv.sum_comp e (fun j => evalC (toV (app l (eP j)) j)), Fin.sum_univ_four]
  simp only [evalC, toV, tc]
  simp
  ring

theorem tc_conj {l r : List (Fin 4)} (h : IsConj (wd Q e l) (wd Q e r)) : tc l = tc r := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have h1 := trace_wd Q e hm l
  have h2 := trace_wd Q e hm r
  have h3 : LinearMap.trace ℝ (Q.B →₀ ℝ) (Q.cs.geometricRepresentation (wd Q e r)) =
      LinearMap.trace ℝ (Q.B →₀ ℝ) (Q.cs.geometricRepresentation (wd Q e l)) := by
    rw [← hg, map_mul Q.cs.geometricRepresentation (g * wd Q e l) g⁻¹, LinearMap.trace_mul_comm, ← map_mul Q.cs.geometricRepresentation, inv_mul_cancel_left]
  exact eval_inj (by change _ = _; simp only [evalC]; rw [← h1, ← h2, h3])

theorem conj_ij {i j : Fin 34} (h : IsConj (wd Q e (U i)) (wd Q e (U j))) : i = j := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have h2 : IsConj (wd Q e (U i ++ U i)) (wd Q e (U j ++ U j)) := by
    refine isConj_iff.mpr ⟨g, ?_⟩
    rw [wd_append, wd_append, ← hg]; group
  have h3 : IsConj (wd Q e (U i ++ U i ++ U i)) (wd Q e (U j ++ U j ++ U j)) := by
    refine isConj_iff.mpr ⟨g, ?_⟩
    rw [wd_append, wd_append, wd_append, wd_append, ← hg]; group
  exact c_inv i j (tc_conj Q e hm h) (tc_conj Q e hm h2) (tc_conj Q e hm h3)

variable [Fintype Q.G] [DecidableEq Q.G]

theorem factor_inj : Set.InjOn (fun p : List (Fin 4) × List (Fin 4) => wd Q e p.1 * wd Q e p.2) (X.toFinset ×ˢ H.toFinset : Finset _) := by
  rintro ⟨x, h⟩ h1 ⟨x', h'⟩ h2 h3
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, List.mem_toFinset] at h1 h2 h3
  have h4 : app (x ++ h) pp = app (x' ++ h') pp := app_eq Q e hm (by rw [wd_append, wd_append]; exact h3) pp
  have h5 : ∀ (a b : List (Fin 4)) (v : P4), app (a ++ b) v = app a (app b v) := fun a b v => by simp [app, List.foldr_append]
  rw [h5, h5, c_H.2.2 h h1.2, c_H.2.2 h' h2.2] at h4
  have e1 : x = x' := List.inj_on_of_nodup_map c_X.1 h1.1 h2.1 h4
  subst e1
  have e2 := mul_left_cancel h3
  rw [wd_mP Q e hm] at e2
  rw [List.inj_on_of_nodup_map c_H.1 h1.2 h2.2 e2]

theorem card_G : Fintype.card Q.G = 14400 := by rw [← Nat.card_eq_fintype_card]; exact h4_group_order Q e hm

theorem factor_univ : (X.toFinset ×ˢ H.toFinset).image (fun p : List (Fin 4) × List (Fin 4) => wd Q e p.1 * wd Q e p.2) = (Finset.univ : Finset Q.G) := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (factor_inj Q e hm), Finset.card_product, List.toFinset_card_of_nodup (List.Nodup.of_map _ c_X.1),
    List.toFinset_card_of_nodup (List.Nodup.of_map _ c_H.1), c_X.2, c_H.2.1, card_G Q e hm]

theorem kap_le (u v : List (Fin 4)) : kap Q (wd Q e u) (wd Q e v) ≤ cnt (la u) (lb v) := by
  let F : List (Fin 4) → List (Fin 4) → Bool := fun x h => Nat.beq (cod (app (x.reverse ++ u ++ x) qq)) (cod (app (h ++ v ++ h.reverse) qq))
  have h1 : cnt (la u) (lb v) = ∑ x ∈ X.toFinset, (H.toFinset.filter fun h => F x h = true).card := by
    unfold cnt la lb
    rw [List.sum_toFinset _ (List.Nodup.of_map _ c_X.1), List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    rw [List.filter_map, List.length_map, ← List.toFinset_filter, List.toFinset_card_of_nodup ((List.Nodup.of_map _ c_H.1).filter _)]
    rfl
  rw [h1, ← Finset.card_sigma]
  unfold kap
  refine Finset.card_le_card_of_surjOn (fun p => wd Q e p.1 * wd Q e p.2) ?_
  intro g hg
  have hg' : g⁻¹ * wd Q e u * g = wd Q e v := by simpa using hg
  have hgu := Finset.mem_univ g
  rw [← factor_univ Q e hm] at hgu
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Finset.mem_image.mp hgu
  obtain ⟨hx, hh⟩ := Finset.mem_product.mp hp
  refine ⟨⟨x, h⟩, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
  refine ⟨hx, hh, ?_⟩
  have h2 : wd Q e (x.reverse ++ u ++ x) = wd Q e (h ++ v ++ h.reverse) := by
    rw [wd_append, wd_append, wd_append, wd_append, wd_reverse, wd_reverse, ← hg']; group
  change Nat.beq (cod (app (x.reverse ++ u ++ x) qq)) (cod (app (h ++ v ++ h.reverse) qq)) = true
  rw [app_eq Q e hm h2 qq]
  exact Nat.beq_refl _

/-- the conjugacy class -/
def cl (u : Q.G) : Finset Q.G := Finset.univ.filter fun g => IsConj u g
omit hm in
theorem cl_mul (u : Q.G) : (cl Q u).card * kap Q u u = Fintype.card Q.G := by
  have h1 : ∀ g ∈ (Finset.univ : Finset Q.G), g⁻¹ * u * g ∈ cl Q u := fun g _ => by
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact isConj_iff.mpr ⟨g⁻¹, by group⟩
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise h1, Finset.sum_congr rfl (g := fun _ => kap Q u u), Finset.sum_const, smul_eq_mul]
  intro v hv
  simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨q, rfl⟩ := isConj_iff.mp hv
  exact kap_conj Q u u q

theorem size_le (i : Fin 34) : size i ≤ (cl Q (wd Q e (U i))).card := by
  have h1 := cl_mul Q (wd Q e (U i))
  have h2 := kap_le Q e hm (U i) (U i)
  have h3 := c_cnt i
  rw [card_G Q e hm] at h1
  by_contra h
  push Not at h
  have : (cl Q (wd Q e (U i))).card * kap Q (wd Q e (U i)) (wd Q e (U i)) ≤ (cl Q (wd Q e (U i))).card * cnt (la (U i)) (lb (U i)) := Nat.mul_le_mul_left _ h2
  have h4 : 0 < cnt (la (U i)) (lb (U i)) := by
    rcases Nat.eq_zero_or_pos (cnt (la (U i)) (lb (U i))) with h5 | h5
    · rw [h5] at h3; omega
    · exact h5
  nlinarith

theorem classes : (∀ i : Fin 34, (cl Q (wd Q e (U i))).card = size i) ∧ ∀ g : Q.G, ∃ i : Fin 34, IsConj (wd Q e (U i)) g := by
  have hd : ((Finset.univ : Finset (Fin 34)) : Set (Fin 34)).PairwiseDisjoint fun i => cl Q (wd Q e (U i)) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun g h1 h2 => hij ?_
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact conj_ij Q e hm (h1.trans h2.symm)
  have h1 := Finset.card_biUnion hd
  have h2 : ((Finset.univ : Finset (Fin 34)).biUnion fun i => cl Q (wd Q e (U i))).card ≤ 14400 := by
    rw [← card_G Q e hm]; exact Finset.card_le_univ _
  have h3 : ∑ i : Fin 34, size i ≤ ∑ i : Fin 34, (cl Q (wd Q e (U i))).card := Finset.sum_le_sum fun i _ => size_le Q e hm i
  have h4 := c_sum
  refine ⟨fun i => ((Finset.sum_eq_sum_iff_of_le fun i _ => size_le Q e hm i).mp (by omega) i (Finset.mem_univ i)).symm, fun g => ?_⟩
  have h5 : ((Finset.univ : Finset (Fin 34)).biUnion fun i => cl Q (wd Q e (U i))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_G Q e hm]; omega
  have h6 := Finset.mem_univ g
  rw [← h5] at h6
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h6
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

theorem kap_rep (i : Fin 34) (j : ℕ) (hj : j < 34) :
    kap Q (wd Q e (U i)) (wd Q e (repW j)) * size i = if j = sg i then 14400 else 0 := by
  obtain ⟨i', rfl⟩ := c_su j hj
  have h1 : wd Q e (repW (sg i')) = wd Q e (qw i') * wd Q e (U i') * (wd Q e (qw i'))⁻¹ := by
    rw [← wd_reverse, ← wd_append, ← wd_append]
    exact ((wd_mP Q e hm).mpr (c_conj i')).symm
  rw [h1, kap_conj]
  split_ifs with h
  · obtain rfl := (c_sg i').2 i h
    have h2 := cl_mul Q (wd Q e (U i'))
    rw [(classes Q e hm).1 i', card_G Q e hm] at h2
    rw [mul_comm]; exact h2
  · have h2 : kap Q (wd Q e (U i)) (wd Q e (U i')) = 0 := by
      unfold kap
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hg
      have h3 : i = i' := conj_ij Q e hm (isConj_iff.mpr ⟨g⁻¹, by rw [← hg]; group⟩)
      exact h (by rw [h3])
    rw [h2, zero_mul]

theorem value_white (hc : Q.chi.colour (e.symm 0) = false) (i : Fin 34) :
    LCTRE.rchi (Kfw Q.cs Q.chi .S (wd Q e (U i))) = val i ∧ LCTRE.rchi (Kfw Q.cs Q.chi .SR (wd Q e (U i))) = val i := by
  have hg := h4_gram Q e hm
  have hb : ∀ i, Q.chi.colour (e.symm i) = black false i := fun i => by
    simpa only [hc] using h4_colours Q e hm i
  have hroot := allRoots_decode Q e hg h4_roots_certificate.1 h4_roots_certificate.2
  have hl := labels_decode Q e hroot
  have hS := rchi_formula Q e hm hb hl h4_period h4_points false recF recF_st recF_nd.1 recF_nd.2.1
    recF_ok (wd Q e (U i))
  have hT := rchi_formula Q e hm hb hl h4_period h4_points true recT recT_st recT_nd.1 recT_nd.2.1
    recT_ok (wd Q e (U i))
  have e1 := sum_recs recF 34 (fun j => (kap Q (wd Q e (U i)) (wd Q e (repW j)) : ℤ)) recF_nd.2.2
  have e2 := sum_recs recT 34 (fun j => (kap Q (wd Q e (U i)) (wd Q e (repW j)) : ℤ)) recT_nd.2.2
  have e3 : ∑ j ∈ range 34, aggR recT j * (kap Q (wd Q e (U i)) (wd Q e (repW j)) : ℤ) =
      ∑ j ∈ range 34, aggR recF j * (kap Q (wd Q e (U i)) (wd Q e (repW j)) : ℤ) :=
    sum_congr rfl fun j hj => by rw [agg_eq j hj]
  have e4 : (∑ j ∈ range 34, aggR recF j * (kap Q (wd Q e (U i)) (wd Q e (repW j)) : ℤ)) * (size i : ℤ) = aggR recF (sg i) * 14400 := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem (sg i) (mem_range.mpr (c_sg i).1)]
    · have h := kap_rep Q e hm i (sg i) (c_sg i).1
      rw [if_pos rfl] at h
      have h' : (kap Q (wd Q e (U i)) (wd Q e (repW (sg i))) : ℤ) * (size i : ℤ) = 14400 := by exact_mod_cast h
      rw [mul_assoc, h']
    · intro j hj hne
      have h := kap_rep Q e hm i j (mem_range.mp hj)
      rw [if_neg hne] at h
      have h' : (kap Q (wd Q e (U i)) (wd Q e (repW j)) : ℤ) * (size i : ℤ) = 0 := by exact_mod_cast h
      rw [mul_assoc, h', mul_zero]
  have hs : (size i : ℤ) ≠ 0 := by
    have := c_cnt i
    intro h
    have h0 : size i = 0 := by exact_mod_cast h
    rw [h0] at this; omega
  have e5 := c_val i
  rw [← e4] at e5
  have e6 := mul_right_cancel₀ hs e5
  try simp only at e1 e2
  rw [e1] at hS
  rw [e2, e3] at hT
  constructor
  · change LCTRE.rchi (Kfw Q.cs Q.chi (reflection false) (wd Q e (U i))) = val i
    linarith
  · change LCTRE.rchi (Kfw Q.cs Q.chi (reflection true) (wd Q e (U i))) = val i
    linarith

theorem value (i : Fin 34) :
    LCTRE.rchi (Kfw Q.cs Q.chi .S (wd Q e (U i))) = val i ∧ LCTRE.rchi (Kfw Q.cs Q.chi .SR (wd Q e (U i))) = val i := by
  cases hc : Q.chi.colour (e.symm 0)
  · exact value_white Q e hm hc i
  · have hfalse : (F62.qSwap Q).chi.colour (e.symm 0) = false := by
      change (!Q.chi.colour (e.symm 0)) = false
      simp [hc]
    letI i1 : Fintype (F62.qSwap Q).G := (inferInstance : Fintype Q.G)
    letI i2 : DecidableEq (F62.qSwap Q).G := (inferInstance : DecidableEq Q.G)
    have h := value_white (F62.qSwap Q) e hm hfalse i
    exact ⟨(rchi_swap Q .S .SR (by intro he; cases he) _).trans h.2, (rchi_swap Q .SR .S (by intro he; cases he) _).trans h.1⟩
end
end H4
end HXREM6Aux

namespace HXREM6Aux
namespace H4
open Finset F1 F16 F18 HXP6H34TAux
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open private wd wd_append wd_reverse from Library.Steps.P6h34t
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- a `4 × 4` matrix of residues mod `1009` -/
structure M4 where
  a00 : ℕ
  a01 : ℕ
  a02 : ℕ
  a03 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ
  a13 : ℕ
  a20 : ℕ
  a21 : ℕ
  a22 : ℕ
  a23 : ℕ
  a30 : ℕ
  a31 : ℕ
  a32 : ℕ
  a33 : ℕ
deriving DecidableEq
def rs (a b : ℤ) : ℕ := ((a + b * 383) % 1009).toNat
def mN (w : List (Fin 4)) : M4 :=
  ⟨rs (app w (eP 0)).a0 (app w (eP 0)).b0, rs (app w (eP 1)).a0 (app w (eP 1)).b0, rs (app w (eP 2)).a0 (app w (eP 2)).b0, rs (app w (eP 3)).a0 (app w (eP 3)).b0,
   rs (app w (eP 0)).a1 (app w (eP 0)).b1, rs (app w (eP 1)).a1 (app w (eP 1)).b1, rs (app w (eP 2)).a1 (app w (eP 2)).b1, rs (app w (eP 3)).a1 (app w (eP 3)).b1,
   rs (app w (eP 0)).a2 (app w (eP 0)).b2, rs (app w (eP 1)).a2 (app w (eP 1)).b2, rs (app w (eP 2)).a2 (app w (eP 2)).b2, rs (app w (eP 3)).a2 (app w (eP 3)).b2,
   rs (app w (eP 0)).a3 (app w (eP 0)).b3, rs (app w (eP 1)).a3 (app w (eP 1)).b3, rs (app w (eP 2)).a3 (app w (eP 2)).b3, rs (app w (eP 3)).a3 (app w (eP 3)).b3⟩
/-- the trace of `A B` -/
def t1 (A B : M4) : ℕ :=
  (A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20 + A.a03 * B.a30 + A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31 +
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32 + A.a30 * B.a03 + A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33) % 1009
def mm (A B : M4) : M4 :=
  ⟨(A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20 + A.a03 * B.a30) % 1009, (A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21 + A.a03 * B.a31) % 1009,
   (A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22 + A.a03 * B.a32) % 1009, (A.a00 * B.a03 + A.a01 * B.a13 + A.a02 * B.a23 + A.a03 * B.a33) % 1009,
   (A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20 + A.a13 * B.a30) % 1009, (A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31) % 1009,
   (A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32) % 1009, (A.a10 * B.a03 + A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33) % 1009,
   (A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20 + A.a23 * B.a30) % 1009, (A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31) % 1009,
   (A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32) % 1009, (A.a20 * B.a03 + A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33) % 1009,
   (A.a30 * B.a00 + A.a31 * B.a10 + A.a32 * B.a20 + A.a33 * B.a30) % 1009, (A.a30 * B.a01 + A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31) % 1009,
   (A.a30 * B.a02 + A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32) % 1009, (A.a30 * B.a03 + A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33) % 1009⟩
def RL : List (ℕ × ℕ × ℕ) := [(0, 4, 4), (1, 2, 4), (2, 384, 628), (2, 0, 4), (2, 1, 1), (3, 383, 384), (3, 382, 628), (3, 1008, 1), (3, 0, 0), (4, 628, 384), (4, 382, 383), (5, 1, 1), (5, 626, 384), (6, 0, 766), (8, 383, 627), (9, 627, 628), (10, 0, 2), (12, 766, 764), (14, 1, 1008), (15, 1007, 4), (16, 381, 384), (16, 627, 383), (18, 0, 245), (20, 2, 1007), (22, 1008, 1), (24, 764, 243), (26, 1008, 1008), (28, 626, 627), (30, 0, 1005), (36, 245, 243), (38, 625, 628), (40, 1007, 1007), (48, 243, 764), (60, 1005, 4)]
def XM : List (M4 × ℕ) := [(⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, 0), (⟨1008, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, 1), (⟨1008, 1, 0, 0, 1008, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, 2), (⟨1008, 1, 0, 0, 1008, 0, 1, 0, 1008, 0, 0, 383, 0, 0, 0, 1⟩, 3), (⟨1008, 1, 0, 0, 1008, 0, 1, 0, 1008, 0, 0, 383, 626, 0, 0, 383⟩, 4), (⟨1008, 1, 0, 0, 1008, 0, 1, 0, 625, 0, 1, 1, 626, 0, 0, 383⟩, 5), (⟨1008, 1, 0, 0, 625, 1, 0, 1, 625, 0, 1, 1, 626, 0, 0, 383⟩, 6), (⟨1008, 1, 0, 0, 1008, 0, 1, 0, 625, 0, 1, 1, 625, 0, 383, 0⟩, 6), (⟨626, 0, 0, 1, 625, 1, 0, 1, 625, 0, 1, 1, 626, 0, 0, 383⟩, 7), (⟨1008, 1, 0, 0, 625, 1, 0, 1, 625, 0, 1, 1, 625, 0, 383, 0⟩, 7), (⟨626, 0, 0, 1, 625, 1, 0, 1, 625, 0, 1, 1, 625, 0, 383, 0⟩, 8), (⟨1008, 1, 0, 0, 625, 1, 0, 1, 242, 1, 383, 0, 625, 0, 383, 0⟩, 8), (⟨626, 0, 0, 1, 625, 1, 0, 1, 242, 1, 383, 0, 625, 0, 383, 0⟩, 9), (⟨1008, 1, 0, 0, 625, 1, 0, 1, 242, 1, 383, 0, 242, 383, 1, 0⟩, 9), (⟨626, 0, 0, 1, 243, 0, 383, 0, 242, 1, 383, 0, 625, 0, 383, 0⟩, 10), (⟨626, 0, 0, 1, 625, 1, 0, 1, 242, 1, 383, 0, 242, 383, 1, 0⟩, 10), (⟨1008, 1, 0, 0, 625, 1, 0, 1, 241, 384, 0, 1, 242, 383, 1, 0⟩, 10), (⟨626, 0, 0, 1, 243, 0, 383, 0, 242, 1, 383, 0, 242, 383, 1, 0⟩, 11), (⟨626, 0, 0, 1, 625, 1, 0, 1, 241, 384, 0, 1, 242, 383, 1, 0⟩, 11), (⟨1008, 1, 0, 0, 624, 384, 0, 0, 241, 384, 0, 1, 242, 383, 1, 0⟩, 11), (⟨626, 0, 0, 1, 243, 0, 383, 0, 868, 383, 383, 0, 242, 383, 1, 0⟩, 12), (⟨626, 0, 0, 1, 242, 383, 0, 1, 241, 384, 0, 1, 242, 383, 1, 0⟩, 12), (⟨625, 383, 0, 0, 624, 384, 0, 0, 241, 384, 0, 1, 242, 383, 1, 0⟩, 12), (⟨626, 0, 0, 1, 242, 383, 0, 1, 868, 383, 383, 0, 242, 383, 1, 0⟩, 13), (⟨626, 0, 0, 1, 243, 0, 383, 0, 868, 383, 383, 0, 241, 1, 383, 0⟩, 13), (⟨625, 383, 0, 0, 242, 383, 0, 1, 241, 384, 0, 1, 242, 383, 1, 0⟩, 13), (⟨625, 383, 0, 0, 242, 383, 0, 1, 868, 383, 383, 0, 242, 383, 1, 0⟩, 14), (⟨626, 0, 0, 1, 242, 383, 0, 1, 868, 383, 383, 0, 241, 1, 383, 0⟩, 14), (⟨626, 0, 0, 1, 243, 0, 383, 0, 868, 0, 384, 0, 241, 1, 383, 0⟩, 14), (⟨625, 383, 0, 0, 242, 383, 0, 1, 868, 383, 383, 0, 241, 1, 383, 0⟩, 15), (⟨626, 0, 0, 1, 242, 383, 0, 1, 867, 383, 1, 1, 241, 1, 383, 0⟩, 15), (⟨626, 0, 0, 1, 242, 0, 1, 1, 868, 0, 384, 0, 241, 1, 383, 0⟩, 15), (⟨625, 383, 0, 0, 242, 383, 0, 1, 867, 383, 1, 1, 241, 1, 383, 0⟩, 16), (⟨626, 0, 0, 1, 242, 0, 1, 1, 867, 383, 1, 1, 241, 1, 383, 0⟩, 16), (⟨626, 0, 0, 1, 242, 383, 0, 1, 867, 383, 1, 1, 868, 383, 0, 383⟩, 16), (⟨625, 0, 1, 0, 242, 0, 1, 1, 868, 0, 384, 0, 241, 1, 383, 0⟩, 16), (⟨625, 383, 0, 0, 241, 383, 1, 0, 867, 383, 1, 1, 241, 1, 383, 0⟩, 17), (⟨625, 383, 0, 0, 242, 383, 0, 1, 867, 383, 1, 1, 868, 383, 0, 383⟩, 17), (⟨625, 0, 1, 0, 242, 0, 1, 1, 867, 383, 1, 1, 241, 1, 383, 0⟩, 17), (⟨626, 0, 0, 1, 242, 0, 1, 1, 867, 383, 1, 1, 868, 383, 0, 383⟩, 17), (⟨625, 0, 1, 0, 241, 383, 1, 0, 867, 383, 1, 1, 241, 1, 383, 0⟩, 18), (⟨625, 383, 0, 0, 241, 383, 1, 0, 867, 383, 1, 1, 868, 383, 0, 383⟩, 18), (⟨625, 0, 1, 0, 242, 0, 1, 1, 867, 383, 1, 1, 868, 383, 0, 383⟩, 18), (⟨626, 0, 0, 1, 242, 0, 1, 1, 867, 1, 0, 384, 868, 383, 0, 383⟩, 18), (⟨625, 0, 1, 0, 241, 383, 1, 0, 867, 383, 1, 1, 868, 383, 0, 383⟩, 19), (⟨625, 383, 0, 0, 241, 383, 1, 0, 866, 384, 0, 383, 868, 383, 0, 383⟩, 19), (⟨625, 0, 1, 0, 242, 0, 1, 1, 867, 1, 0, 384, 868, 383, 0, 383⟩, 19), (⟨626, 0, 0, 1, 242, 0, 1, 1, 867, 1, 0, 384, 241, 0, 0, 384⟩, 19), (⟨625, 0, 1, 0, 241, 383, 1, 0, 866, 384, 0, 383, 868, 383, 0, 383⟩, 20), (⟨625, 383, 0, 0, 241, 383, 1, 0, 866, 384, 0, 383, 867, 384, 0, 1⟩, 20), (⟨625, 0, 1, 0, 241, 1, 0, 383, 867, 1, 0, 384, 868, 383, 0, 383⟩, 20), (⟨625, 0, 1, 0, 242, 0, 1, 1, 867, 1, 0, 384, 241, 0, 0, 384⟩, 20), (⟨625, 0, 1, 0, 241, 1, 0, 383, 866, 384, 0, 383, 868, 383, 0, 383⟩, 21), (⟨625, 0, 1, 0, 241, 383, 1, 0, 866, 384, 0, 383, 867, 384, 0, 1⟩, 21), (⟨625, 383, 0, 0, 241, 383, 1, 0, 484, 766, 1, 0, 867, 384, 0, 1⟩, 21), (⟨625, 0, 1, 0, 241, 1, 0, 383, 867, 1, 0, 384, 241, 0, 0, 384⟩, 21), (⟨625, 0, 1, 0, 241, 1, 0, 383, 866, 384, 0, 383, 867, 384, 0, 1⟩, 22), (⟨625, 0, 1, 0, 241, 383, 1, 0, 484, 766, 1, 0, 867, 384, 0, 1⟩, 22), (⟨625, 383, 0, 0, 868, 766, 0, 0, 484, 766, 1, 0, 867, 384, 0, 1⟩, 22), (⟨625, 0, 1, 0, 241, 1, 0, 383, 867, 0, 0, 766, 241, 0, 0, 384⟩, 22), (⟨625, 0, 1, 0, 241, 1, 0, 383, 484, 384, 0, 383, 867, 384, 0, 1⟩, 23), (⟨625, 0, 1, 0, 868, 383, 1, 0, 484, 766, 1, 0, 867, 384, 0, 1⟩, 23), (⟨243, 383, 0, 0, 868, 766, 0, 0, 484, 766, 1, 0, 867, 384, 0, 1⟩, 23), (⟨625, 0, 1, 0, 241, 1, 0, 383, 867, 0, 0, 766, 868, 0, 0, 384⟩, 23), (⟨625, 0, 1, 0, 868, 383, 1, 0, 484, 384, 0, 383, 867, 384, 0, 1⟩, 24), (⟨625, 0, 1, 0, 241, 1, 0, 383, 484, 384, 0, 383, 867, 383, 0, 383⟩, 24), (⟨243, 383, 0, 0, 868, 383, 1, 0, 484, 766, 1, 0, 867, 384, 0, 1⟩, 24), (⟨625, 0, 1, 0, 241, 1, 0, 383, 866, 1, 0, 384, 868, 0, 0, 384⟩, 24), (⟨243, 383, 0, 0, 868, 383, 1, 0, 484, 384, 0, 383, 867, 384, 0, 1⟩, 25), (⟨625, 0, 1, 0, 868, 383, 1, 0, 484, 384, 0, 383, 867, 383, 0, 383⟩, 25), (⟨625, 0, 1, 0, 241, 1, 0, 383, 866, 1, 0, 384, 867, 383, 0, 383⟩, 25), (⟨625, 0, 1, 0, 241, 0, 1, 1, 866, 1, 0, 384, 868, 0, 0, 384⟩, 25), (⟨243, 383, 0, 0, 868, 383, 1, 0, 484, 384, 0, 383, 867, 383, 0, 383⟩, 26), (⟨625, 0, 1, 0, 868, 383, 1, 0, 484, 383, 1, 1, 867, 383, 0, 383⟩, 26), (⟨625, 0, 1, 0, 241, 0, 1, 1, 866, 1, 0, 384, 867, 383, 0, 383⟩, 26), (⟨625, 0, 0, 1, 241, 0, 1, 1, 866, 1, 0, 384, 868, 0, 0, 384⟩, 26), (⟨243, 383, 0, 0, 868, 383, 1, 0, 484, 383, 1, 1, 867, 383, 0, 383⟩, 27), (⟨625, 0, 1, 0, 241, 0, 1, 1, 484, 383, 1, 1, 867, 383, 0, 383⟩, 27), (⟨625, 0, 1, 0, 868, 383, 1, 0, 484, 383, 1, 1, 867, 1, 383, 0⟩, 27), (⟨625, 0, 0, 1, 241, 0, 1, 1, 866, 1, 0, 384, 867, 383, 0, 383⟩, 27), (⟨243, 383, 0, 0, 868, 383, 0, 1, 484, 383, 1, 1, 867, 383, 0, 383⟩, 28), (⟨243, 383, 0, 0, 868, 383, 1, 0, 484, 383, 1, 1, 867, 1, 383, 0⟩, 28), (⟨625, 0, 0, 1, 241, 0, 1, 1, 484, 383, 1, 1, 867, 383, 0, 383⟩, 28), (⟨625, 0, 1, 0, 241, 0, 1, 1, 484, 383, 1, 1, 867, 1, 383, 0⟩, 28), (⟨625, 0, 0, 1, 868, 383, 0, 1, 484, 383, 1, 1, 867, 383, 0, 383⟩, 29), (⟨243, 383, 0, 0, 868, 383, 0, 1, 484, 383, 1, 1, 867, 1, 383, 0⟩, 29), (⟨625, 0, 0, 1, 241, 0, 1, 1, 484, 383, 1, 1, 867, 1, 383, 0⟩, 29), (⟨625, 0, 1, 0, 241, 0, 1, 1, 866, 0, 384, 0, 867, 1, 383, 0⟩, 29), (⟨625, 0, 0, 1, 868, 383, 0, 1, 484, 383, 1, 1, 867, 1, 383, 0⟩, 30), (⟨243, 383, 0, 0, 868, 383, 0, 1, 484, 383, 383, 0, 867, 1, 383, 0⟩, 30), (⟨625, 0, 0, 1, 241, 0, 1, 1, 866, 0, 384, 0, 867, 1, 383, 0⟩, 30), (⟨625, 0, 0, 1, 868, 383, 0, 1, 484, 383, 383, 0, 867, 1, 383, 0⟩, 31), (⟨243, 383, 0, 0, 868, 383, 0, 1, 484, 383, 383, 0, 867, 383, 1, 0⟩, 31), (⟨625, 0, 0, 1, 241, 0, 383, 0, 866, 0, 384, 0, 867, 1, 383, 0⟩, 31), (⟨625, 0, 0, 1, 241, 0, 383, 0, 484, 383, 383, 0, 867, 1, 383, 0⟩, 32), (⟨625, 0, 0, 1, 868, 383, 0, 1, 484, 383, 383, 0, 867, 383, 1, 0⟩, 32), (⟨243, 383, 0, 0, 868, 383, 0, 1, 484, 384, 0, 1, 867, 383, 1, 0⟩, 32), (⟨625, 0, 0, 1, 241, 0, 383, 0, 484, 383, 383, 0, 867, 383, 1, 0⟩, 33), (⟨625, 0, 0, 1, 868, 383, 0, 1, 484, 384, 0, 1, 867, 383, 1, 0⟩, 33), (⟨243, 383, 0, 0, 868, 384, 0, 0, 484, 384, 0, 1, 867, 383, 1, 0⟩, 33), (⟨625, 0, 0, 1, 241, 0, 383, 0, 866, 1, 383, 0, 867, 383, 1, 0⟩, 34), (⟨625, 0, 0, 1, 241, 1, 0, 1, 484, 384, 0, 1, 867, 383, 1, 0⟩, 34), (⟨625, 1, 0, 0, 868, 384, 0, 0, 484, 384, 0, 1, 867, 383, 1, 0⟩, 34), (⟨625, 0, 0, 1, 241, 1, 0, 1, 866, 1, 383, 0, 867, 383, 1, 0⟩, 35), (⟨625, 0, 0, 1, 241, 0, 383, 0, 866, 1, 383, 0, 868, 0, 383, 0⟩, 35), (⟨625, 1, 0, 0, 241, 1, 0, 1, 484, 384, 0, 1, 867, 383, 1, 0⟩, 35), (⟨625, 1, 0, 0, 241, 1, 0, 1, 866, 1, 383, 0, 867, 383, 1, 0⟩, 36), (⟨625, 0, 0, 1, 241, 1, 0, 1, 866, 1, 383, 0, 868, 0, 383, 0⟩, 36), (⟨625, 1, 0, 0, 241, 1, 0, 1, 866, 1, 383, 0, 868, 0, 383, 0⟩, 37), (⟨625, 0, 0, 1, 241, 1, 0, 1, 867, 0, 1, 1, 868, 0, 383, 0⟩, 37), (⟨625, 1, 0, 0, 241, 1, 0, 1, 867, 0, 1, 1, 868, 0, 383, 0⟩, 38), (⟨625, 0, 0, 1, 241, 1, 0, 1, 867, 0, 1, 1, 241, 0, 0, 383⟩, 38), (⟨625, 1, 0, 0, 242, 0, 1, 0, 867, 0, 1, 1, 868, 0, 383, 0⟩, 39), (⟨625, 1, 0, 0, 241, 1, 0, 1, 867, 0, 1, 1, 241, 0, 0, 383⟩, 39), (⟨625, 1, 0, 0, 242, 0, 1, 0, 867, 0, 1, 1, 241, 0, 0, 383⟩, 40), (⟨625, 1, 0, 0, 242, 0, 1, 0, 868, 0, 0, 383, 241, 0, 0, 383⟩, 41), (⟨625, 1, 0, 0, 242, 0, 1, 0, 868, 0, 0, 383, 242, 0, 0, 1⟩, 42), (⟨625, 1, 0, 0, 242, 0, 1, 0, 241, 0, 1, 0, 242, 0, 0, 1⟩, 43), (⟨625, 1, 0, 0, 624, 1, 0, 0, 241, 0, 1, 0, 242, 0, 0, 1⟩, 44), (⟨1008, 0, 0, 0, 624, 1, 0, 0, 241, 0, 1, 0, 242, 0, 0, 1⟩, 45)]
def HM : List (M4 × ℕ) := [(⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, 0), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, 1), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1008, 383, 0, 0, 0, 1⟩, 1), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 383, 1008⟩, 1), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 1, 1008, 0, 383, 0, 0, 0, 1⟩, 2), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 0, 0, 1, 0, 0, 0, 383, 1008⟩, 2), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 0, 1, 1008, 383, 0, 0, 0, 1⟩, 2), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1008, 383, 0, 383, 626, 383⟩, 2), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 383, 626, 0, 0, 383, 1008⟩, 2), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 1, 1008, 0, 383, 0, 0, 0, 1⟩, 3), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 1, 1008, 0, 383, 383, 626, 0, 383⟩, 3), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 1, 1008, 384, 626, 0, 0, 383, 1008⟩, 3), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 0, 1, 1008, 383, 0, 383, 626, 383⟩, 3), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 384, 626, 1, 0, 383, 626, 383⟩, 3), (⟨1, 0, 0, 0, 1, 0, 383, 626, 0, 1, 383, 626, 0, 0, 383, 1008⟩, 3), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 383, 626, 0, 383, 1, 626⟩, 3), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 1, 1008, 0, 383, 383, 626, 0, 383⟩, 4), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 384, 625, 1, 1, 383, 626, 0, 383⟩, 4), (⟨1, 0, 0, 0, 1, 0, 383, 626, 1, 1008, 384, 626, 0, 0, 383, 1008⟩, 4), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 1, 1008, 384, 626, 383, 626, 384, 626⟩, 4), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 1, 383, 625, 384, 0, 383, 626, 383⟩, 4), (⟨1, 0, 0, 0, 1, 383, 626, 1, 0, 384, 626, 1, 0, 383, 626, 383⟩, 4), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 384, 626, 1, 0, 384, 1008, 0⟩, 4), (⟨1, 0, 0, 0, 1, 0, 383, 626, 0, 1, 383, 626, 0, 383, 1, 626⟩, 4), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 384, 0, 1008, 0, 383, 1, 626⟩, 4), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 384, 626, 1008, 384, 383, 626, 0, 383⟩, 5), (⟨1, 0, 0, 0, 384, 626, 0, 1, 384, 625, 1, 1, 383, 626, 0, 383⟩, 5), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 384, 625, 1, 1, 384, 625, 383, 0⟩, 5), (⟨1, 0, 0, 0, 1, 0, 383, 626, 1, 1008, 384, 626, 383, 626, 384, 626⟩, 5), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 384, 625, 384, 1008, 383, 626, 384, 626⟩, 5), (⟨1, 0, 0, 0, 1, 383, 626, 1, 1, 383, 625, 384, 0, 383, 626, 383⟩, 5), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 1, 383, 625, 384, 383, 1, 625, 384⟩, 5), (⟨1, 0, 0, 0, 1, 383, 626, 1, 0, 384, 626, 1, 0, 384, 1008, 0⟩, 5), (⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 384, 0, 1008, 0, 384, 1008, 0⟩, 5), (⟨1, 0, 0, 0, 1, 0, 383, 626, 1, 383, 383, 625, 0, 383, 1, 626⟩, 5), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 0, 384, 0, 1008, 0, 383, 1, 626⟩, 5), (⟨1, 0, 0, 0, 384, 626, 0, 1, 384, 626, 1008, 384, 383, 626, 0, 383⟩, 6), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 384, 626, 1008, 384, 384, 1008, 626, 384⟩, 6), (⟨1, 0, 0, 0, 384, 626, 0, 1, 384, 625, 1, 1, 384, 625, 383, 0⟩, 6), (⟨1, 0, 0, 0, 1, 1008, 1, 0, 384, 625, 384, 1008, 384, 625, 383, 0⟩, 6), (⟨1, 0, 0, 0, 1, 0, 383, 626, 384, 626, 766, 625, 383, 626, 384, 626⟩, 6), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 384, 625, 384, 1008, 383, 626, 384, 626⟩, 6), (⟨1, 0, 0, 0, 1, 383, 626, 1, 1, 383, 625, 384, 383, 1, 625, 384⟩, 6), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 384, 0, 625, 766, 383, 1, 625, 384⟩, 6), (⟨1, 0, 0, 0, 1, 383, 626, 1, 1, 766, 626, 0, 0, 384, 1008, 0⟩, 6), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 0, 384, 0, 1008, 0, 384, 1008, 0⟩, 6), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 1, 383, 383, 625, 0, 383, 1, 626⟩, 6), (⟨1, 0, 0, 0, 1, 0, 383, 626, 1, 383, 383, 625, 383, 1, 383, 625⟩, 6), (⟨1, 0, 0, 0, 384, 626, 0, 1, 384, 626, 1008, 384, 384, 1008, 626, 384⟩, 7), (⟨1, 0, 0, 0, 1, 0, 1008, 383, 384, 0, 625, 766, 384, 1008, 626, 384⟩, 7), (⟨1, 0, 0, 0, 384, 626, 0, 1, 767, 243, 383, 0, 384, 625, 383, 0⟩, 7), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 384, 625, 384, 1008, 384, 625, 383, 0⟩, 7), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 384, 626, 766, 625, 383, 626, 384, 626⟩, 7), (⟨1, 0, 0, 0, 1, 0, 383, 626, 384, 626, 766, 625, 384, 1008, 384, 625⟩, 7), (⟨1, 0, 0, 0, 1, 383, 626, 1, 384, 383, 243, 384, 383, 1, 625, 384⟩, 7), (⟨1, 0, 0, 0, 384, 0, 626, 383, 384, 0, 625, 766, 383, 1, 625, 384⟩, 7), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 1, 766, 626, 0, 0, 384, 1008, 0⟩, 7), (⟨1, 0, 0, 0, 1, 383, 626, 1, 1, 766, 626, 0, 383, 384, 626, 0⟩, 7), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 1, 383, 383, 625, 383, 1, 383, 625⟩, 7), (⟨1, 0, 0, 0, 1, 0, 383, 626, 384, 0, 384, 243, 383, 1, 383, 625⟩, 7), (⟨1, 0, 0, 0, 384, 626, 0, 1, 767, 626, 626, 384, 384, 1008, 626, 384⟩, 8), (⟨1, 0, 0, 0, 384, 0, 626, 383, 384, 0, 625, 766, 384, 1008, 626, 384⟩, 8), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 767, 243, 383, 0, 384, 625, 383, 0⟩, 8), (⟨1, 0, 0, 0, 384, 626, 0, 1, 767, 243, 383, 0, 767, 625, 1, 0⟩, 8), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 384, 626, 766, 625, 384, 1008, 384, 625⟩, 8), (⟨1, 0, 0, 0, 1, 0, 383, 626, 384, 0, 384, 243, 384, 1008, 384, 625⟩, 8), (⟨1, 0, 0, 0, 384, 0, 626, 383, 384, 383, 243, 384, 383, 1, 625, 384⟩, 8), (⟨1, 0, 0, 0, 1, 383, 626, 1, 384, 383, 243, 384, 384, 383, 625, 383⟩, 8), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 1, 766, 626, 0, 383, 384, 626, 0⟩, 8), (⟨1, 0, 0, 0, 1, 383, 626, 1, 384, 384, 625, 1, 383, 384, 626, 0⟩, 8), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 384, 383, 1, 625, 383, 1, 383, 625⟩, 8), (⟨1, 0, 0, 0, 384, 0, 1, 626, 384, 0, 384, 243, 383, 1, 383, 625⟩, 8), (⟨1, 0, 0, 0, 384, 0, 626, 383, 767, 626, 626, 384, 384, 1008, 626, 384⟩, 9), (⟨1, 0, 0, 0, 384, 626, 0, 1, 767, 626, 626, 384, 767, 626, 1008, 383⟩, 9), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 767, 243, 383, 0, 767, 625, 1, 0⟩, 9), (⟨1, 0, 0, 0, 384, 626, 0, 1, 768, 625, 0, 1, 767, 625, 1, 0⟩, 9), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 767, 626, 384, 625, 384, 1008, 384, 625⟩, 9), (⟨1, 0, 0, 0, 384, 0, 1, 626, 384, 0, 384, 243, 384, 1008, 384, 625⟩, 9), (⟨1, 0, 0, 0, 384, 0, 626, 383, 384, 383, 243, 384, 384, 383, 625, 383⟩, 9), (⟨1, 0, 0, 0, 1, 383, 626, 1, 384, 384, 625, 1, 384, 383, 625, 383⟩, 9), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 384, 384, 1008, 1008, 383, 384, 626, 0⟩, 9), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 384, 384, 625, 1, 383, 384, 626, 0⟩, 9), (⟨1, 0, 0, 0, 384, 0, 1, 626, 384, 383, 1, 625, 383, 1, 383, 625⟩, 9), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 384, 383, 1, 625, 384, 383, 0, 626⟩, 9), (⟨1, 0, 0, 0, 384, 0, 626, 383, 767, 626, 626, 384, 767, 626, 1008, 383⟩, 10), (⟨1, 0, 0, 0, 384, 626, 0, 1, 768, 625, 0, 1, 767, 626, 1008, 383⟩, 10), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 768, 625, 383, 1008, 767, 625, 1, 0⟩, 10), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 625, 0, 1, 767, 625, 1, 0⟩, 10), (⟨1, 0, 0, 0, 384, 0, 1, 626, 767, 626, 384, 625, 384, 1008, 384, 625⟩, 10), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 767, 626, 384, 625, 767, 626, 383, 626⟩, 10), (⟨1, 0, 0, 0, 384, 0, 626, 383, 767, 1, 625, 383, 384, 383, 625, 383⟩, 10), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 384, 384, 625, 1, 384, 383, 625, 383⟩, 10), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 384, 384, 1008, 1008, 383, 384, 626, 0⟩, 10), (⟨1, 0, 0, 0, 1, 383, 0, 1008, 384, 384, 1008, 1008, 384, 383, 0, 626⟩, 10), (⟨1, 0, 0, 0, 384, 0, 1, 626, 384, 383, 1, 625, 384, 383, 0, 626⟩, 10), (⟨1, 0, 0, 0, 384, 0, 626, 383, 768, 1008, 626, 383, 767, 626, 1008, 383⟩, 11), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 625, 0, 1, 767, 626, 1008, 383⟩, 11), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 625, 383, 1008, 767, 625, 1, 0⟩, 11), (⟨1, 0, 0, 0, 384, 626, 383, 1008, 768, 625, 383, 1008, 767, 626, 383, 626⟩, 11), (⟨1, 0, 0, 0, 384, 0, 1, 626, 767, 626, 384, 625, 767, 626, 383, 626⟩, 11), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 767, 1, 625, 383, 384, 383, 625, 383⟩, 11), (⟨1, 0, 0, 0, 384, 0, 626, 383, 767, 1, 625, 383, 767, 0, 626, 1⟩, 11), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 384, 384, 1008, 1008, 384, 383, 0, 626⟩, 11), (⟨1, 0, 0, 0, 384, 0, 1, 626, 767, 1, 0, 626, 384, 383, 0, 626⟩, 11), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 1008, 626, 383, 767, 626, 1008, 383⟩, 12), (⟨1, 0, 0, 0, 384, 0, 626, 383, 768, 1008, 626, 383, 767, 0, 626, 1⟩, 12), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 625, 383, 1008, 767, 626, 383, 626⟩, 12), (⟨1, 0, 0, 0, 384, 0, 1, 626, 768, 1008, 1, 626, 767, 626, 383, 626⟩, 12), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 767, 1, 625, 383, 767, 0, 626, 1⟩, 12), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 767, 1, 0, 626, 384, 383, 0, 626⟩, 12), (⟨1, 0, 0, 0, 384, 0, 1, 626, 767, 1, 0, 626, 767, 0, 0, 1008⟩, 12), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 1008, 626, 383, 767, 0, 626, 1⟩, 13), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 1008, 1, 626, 767, 626, 383, 626⟩, 13), (⟨1, 0, 0, 0, 384, 0, 1, 626, 768, 1008, 1, 626, 767, 0, 0, 1008⟩, 13), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 768, 0, 1008, 0, 767, 0, 626, 1⟩, 13), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 767, 1, 0, 626, 767, 0, 0, 1008⟩, 13), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 0, 1008, 0, 767, 0, 626, 1⟩, 14), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 1008, 1, 626, 767, 0, 0, 1008⟩, 14), (⟨1, 0, 0, 0, 384, 1, 1008, 0, 768, 0, 1008, 0, 767, 0, 0, 1008⟩, 14), (⟨1, 0, 0, 0, 385, 1008, 0, 0, 768, 0, 1008, 0, 767, 0, 0, 1008⟩, 15)]
def nX : List (List ℕ) := [[1, 0, 0, 0], [0, 2, 1, 1], [2, 1, 3, 2], [3, 3, 2, 4], [4, 4, 5, 3], [5, 6, 4, 7], [8, 5, 6, 9], [7, 9, 7, 5], [6, 8, 8, 10], [10, 7, 11, 6], [9, 10, 12, 8], [12, 11, 9, 13], [11, 14, 10, 15], [15, 13, 16, 11], [14, 12, 14, 17], [13, 17, 18, 12], [18, 19, 13, 16], [17, 15, 20, 14], [16, 21, 15, 18], [22, 16, 19, 19], [20, 23, 17, 24], [25, 18, 23, 21], [19, 25, 22, 22], [26, 20, 21, 27], [24, 27, 28, 20], [21, 22, 26, 25], [23, 26, 25, 29], [29, 24, 30, 23], [28, 31, 24, 28], [27, 29, 32, 26], [32, 33, 27, 34], [35, 28, 33, 31], [30, 36, 29, 37], [38, 30, 31, 39], [37, 39, 34, 30], [31, 35, 38, 35], [40, 32, 36, 41], [34, 41, 37, 32], [33, 40, 35, 42], [42, 34, 43, 33], [36, 38, 40, 44], [44, 37, 45, 36], [39, 44, 46, 38], [46, 43, 39, 47], [41, 42, 48, 40], [48, 45, 41, 49], [43, 50, 42, 51], [51, 47, 47, 43], [45, 52, 44, 53], [53, 49, 54, 45], [50, 46, 52, 55], [47, 55, 51, 46], [52, 48, 50, 56], [49, 56, 57, 48], [57, 58, 49, 54], [55, 51, 59, 50], [56, 53, 60, 52], [54, 61, 53, 57], [62, 54, 58, 58], [59, 59, 55, 63], [60, 64, 56, 65], [66, 57, 64, 61], [58, 66, 62, 62], [63, 63, 67, 59], [68, 60, 61, 69], [65, 69, 70, 60], [61, 62, 68, 66], [67, 71, 63, 70], [64, 68, 66, 72], [72, 65, 73, 64], [70, 74, 65, 67], [75, 67, 71, 74], [69, 72, 76, 68], [76, 77, 69, 78], [79, 70, 77, 71], [71, 75, 75, 79], [73, 80, 72, 81], [82, 73, 74, 83], [81, 83, 78, 73], [74, 79, 82, 75], [84, 76, 80, 85], [78, 85, 81, 76], [77, 84, 79, 86], [86, 78, 87, 77], [80, 82, 84, 88], [88, 81, 89, 80], [83, 88, 90, 82], [90, 87, 83, 87], [85, 86, 91, 84], [91, 89, 85, 92], [87, 93, 86, 90], [89, 94, 88, 95], [95, 92, 96, 89], [93, 90, 94, 93], [94, 91, 93, 97], [92, 97, 98, 91], [98, 99, 92, 96], [97, 95, 100, 94], [96, 101, 95, 98], [102, 96, 99, 99], [100, 103, 97, 104], [105, 98, 103, 101], [99, 105, 102, 102], [106, 100, 101, 107], [104, 107, 104, 100], [101, 102, 106, 105], [103, 106, 105, 108], [108, 104, 109, 103], [107, 108, 110, 106], [110, 109, 107, 111], [109, 112, 108, 113], [113, 111, 111, 109], [112, 110, 112, 114], [111, 114, 113, 110], [114, 113, 115, 112], [115, 115, 114, 116], [116, 116, 117, 115], [117, 118, 116, 117], [119, 117, 118, 118], [118, 119, 119, 119]]
def nH : List (List ℕ) := [[1, 2, 3], [0, 4, 5], [6, 0, 7], [5, 8, 0], [9, 1, 10], [3, 11, 1], [2, 9, 12], [12, 13, 2], [14, 3, 15], [4, 6, 16], [16, 17, 4], [18, 5, 19], [7, 20, 6], [21, 7, 22], [8, 18, 23], [23, 24, 8], [10, 25, 9], [26, 10, 27], [11, 14, 28], [28, 29, 11], [30, 12, 31], [13, 30, 32], [32, 33, 13], [15, 34, 14], [35, 15, 33], [36, 16, 37], [17, 36, 38], [38, 39, 17], [19, 40, 18], [41, 19, 39], [20, 21, 42], [42, 43, 20], [22, 44, 21], [45, 22, 24], [46, 23, 47], [24, 46, 45], [25, 26, 48], [48, 49, 25], [27, 50, 26], [51, 27, 29], [52, 28, 53], [29, 52, 51], [31, 54, 30], [55, 31, 49], [56, 32, 57], [33, 56, 35], [34, 35, 58], [58, 59, 34], [37, 60, 36], [61, 37, 43], [62, 38, 63], [39, 62, 41], [40, 41, 64], [64, 65, 40], [66, 42, 67], [43, 66, 61], [44, 45, 68], [68, 69, 44], [47, 70, 46], [71, 47, 65], [72, 48, 73], [49, 72, 55], [50, 51, 74], [74, 75, 50], [53, 76, 52], [77, 53, 59], [54, 55, 78], [78, 79, 54], [57, 80, 56], [81, 57, 79], [82, 58, 83], [59, 82, 77], [60, 61, 84], [84, 85, 60], [63, 86, 62], [87, 63, 85], [88, 64, 89], [65, 88, 71], [67, 90, 66], [91, 67, 69], [92, 68, 93], [69, 92, 91], [70, 71, 94], [94, 93, 70], [73, 95, 72], [96, 73, 75], [97, 74, 98], [75, 97, 96], [76, 77, 99], [99, 98, 76], [100, 78, 101], [79, 100, 81], [80, 81, 102], [102, 83, 80], [83, 103, 82], [104, 84, 105], [85, 104, 87], [86, 87, 106], [106, 89, 86], [89, 107, 88], [90, 91, 108], [108, 105, 90], [93, 109, 92], [109, 94, 110], [95, 96, 111], [111, 101, 95], [98, 112, 97], [112, 99, 113], [101, 114, 100], [103, 102, 115], [115, 113, 103], [105, 116, 104], [107, 106, 117], [117, 110, 107], [116, 108, 118], [110, 118, 109], [114, 111, 119], [113, 119, 112], [119, 115, 114], [118, 117, 116]]
/-- no row of the table with a length above `l` and of the same parity has the two traces of `A B` -/
def ok (A B : M4) (l : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (L, s1, s2) :: r => (Nat.ble L l || !(Nat.beq s1 (t1 A B)) || !(Nat.beq (L % 2) (l % 2)) || !(Nat.beq s2 (t1 (mm A B) (mm A B)))) && ok A B l r

theorem d_XM : XM = X.map fun x => (mN x, x.length) := by decide +kernel
theorem d_HM : HM = H.map fun x => (mN x, x.length) := by decide +kernel
def one4 : M4 := ⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
theorem d_RL : ∀ i : Fin 34, RL.getD i.val default = ((U i).length, t1 (mN (U i)) one4, t1 (mN (U i)) (mN (U i))) ∧ RL.length = 34 := by decide +kernel
theorem d_len : ∀ i : Fin 34, (U i).length = (REM6.H4Rows.getD i.val default).2.2.1 := by decide +kernel
theorem d_nX : ∀ k < 120, ∀ i : Fin 4, app (i :: X.getD k []) pp = app (X.getD ((nX.getD k []).getD i.val 0) []) pp ∧
    (X.getD ((nX.getD k []).getD i.val 0) []).length ≤ (X.getD k []).length + 1 ∧ (nX.getD k []).getD i.val 0 < 120 := by decide +kernel
theorem d_nH : ∀ k < 120, ∀ i : Fin 3, app (i.succ :: H.getD k []) qq = app (H.getD ((nH.getD k []).getD i.val 0) []) qq ∧
    (H.getD ((nH.getD k []).getD i.val 0) []).length ≤ (H.getD k []).length + 1 ∧ (nH.getD k []).getD i.val 0 < 120 := by decide +kernel
theorem d_H : (H.map fun h => app h qq).Nodup ∧ (∀ h ∈ H, ∀ i ∈ h, i ≠ 0) ∧ ∀ i : Fin 4, i ≠ 0 → rP i pp = pp := by decide +kernel
theorem d_0 : X.getD 0 [] = [] ∧ H.getD 0 [] = [] := by decide +kernel
theorem d_min : (XM.all fun a => HM.all fun b => ok a.1 b.1 (a.2 + b.2) RL) = true := by decide +kernel

/-! ### the residues are a representation -/
local instance : NeZero 1009 := ⟨by norm_num⟩
def rh (z : ℤ × ℤ) : ZMod 1009 := (z.1 : ZMod 1009) + (z.2 : ZMod 1009) * 383
theorem hr : (383 : ZMod 1009) * 383 = 383 + 1 := by decide
theorem rs_rh (a b : ℤ) : ((rs a b : ℕ) : ZMod 1009) = rh (a, b) := by
  have h : (0 : ℤ) ≤ (a + b * 383) % 1009 := Int.emod_nonneg _ (by norm_num)
  have h2 : ((rs a b : ℕ) : ℤ) = (a + b * 383) % 1009 := Int.toNat_of_nonneg h
  have h3 : ((rs a b : ℕ) : ZMod 1009) = (((a + b * 383) % 1009 : ℤ) : ZMod 1009) := by rw [← h2]; simp
  rw [h3, show ((1009 : ℤ)) = ((1009 : ℕ) : ℤ) by norm_num, ZMod.intCast_mod]
  simp [rh]
def rv (v : P4) : Fin 4 → ZMod 1009 := fun i => rh (toV v i)
def RM (w : List (Fin 4)) : Matrix (Fin 4) (Fin 4) (ZMod 1009) := fun i j => rv (app w (eP j)) i
theorem rv_rP (i : Fin 4) (v : P4) : rv (rP i v) = (RM [i]).mulVec (rv v) := by
  rcases v with ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
  have h := hr
  funext j
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [rv, rh, toV, rP, RM, app, eP] <;> first | ring1 | linear_combination (b3 : ZMod 1009) * h | linear_combination (b2 : ZMod 1009) * h | linear_combination -(b3 : ZMod 1009) * h | linear_combination -(b2 : ZMod 1009) * h
theorem rv_app (w : List (Fin 4)) (v : P4) : rv (app w v) = ((w.map fun i => RM [i]).prod).mulVec (rv v) := by
  induction w with
  | nil => simp [app]
  | cons i w ih =>
    change rv (rP i (app w v)) = _
    rw [rv_rP, ih, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]
theorem rv_eP (j k : Fin 4) : rv (eP j) k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> simp [rv, rh, toV, eP]
theorem RM_prod (w : List (Fin 4)) : RM w = (w.map fun i => RM [i]).prod := by
  funext k j
  change rv (app w (eP j)) k = _
  rw [rv_app, Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [rv_eP, if_pos rfl, mul_one]
  · intro b _ hb
    rw [rv_eP, if_neg (Ne.symm hb), mul_zero]
theorem RM_append (l r : List (Fin 4)) : RM (l ++ r) = RM l * RM r := by
  rw [RM_prod, RM_prod l, RM_prod r, List.map_append, List.prod_append]
def toM (A : M4) : Matrix (Fin 4) (Fin 4) (ZMod 1009) :=
  !![(A.a00 : ZMod 1009), A.a01, A.a02, A.a03; A.a10, A.a11, A.a12, A.a13; A.a20, A.a21, A.a22, A.a23; A.a30, A.a31, A.a32, A.a33]
theorem toM_mN (w : List (Fin 4)) : toM (mN w) = RM w := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [toM, mN, rs_rh, RM, rv, toV]
theorem toM_mm (A B : M4) : toM (mm A B) = toM A * toM B := by
  funext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [toM, mm]
theorem t1_tr (A B : M4) : ((t1 A B : ℕ) : ZMod 1009) = Matrix.trace (toM A * toM B) := by
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp [toM, t1]
  ring
theorem toM_one : toM one4 = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [toM, one4]
theorem t1_eq {A B C D : M4} (h : Matrix.trace (toM A * toM B) = Matrix.trace (toM C * toM D)) : t1 A B = t1 C D := by
  rw [← t1_tr, ← t1_tr, ZMod.natCast_eq_natCast_iff'] at h
  simpa [t1, Nat.mod_mod] using h

section
variable (Q : CoxFactor) (e : Q.B ≃ Fin 4) (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))
include hm

theorem RM_eq {l r : List (Fin 4)} (h : wd Q e l = wd Q e r) : RM l = RM r := by
  funext i j
  change rv (app l (eP j)) i = rv (app r (eP j)) i
  rw [app_eq Q e hm h]
theorem RM_conj {l r : List (Fin 4)} (h : IsConj (wd Q e l) (wd Q e r)) : Matrix.trace (RM l) = Matrix.trace (RM r) := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have hgu := Finset.mem_univ g
  rw [← factor_univ Q e hm] at hgu
  obtain ⟨⟨x, y⟩, -, rfl⟩ := Finset.mem_image.mp hgu
  have h1 : wd Q e ((x ++ y) ++ l ++ (x ++ y).reverse) = wd Q e r := by
    rw [wd_append, wd_append, wd_reverse, wd_append]; exact hg
  have h2 : wd Q e ((x ++ y).reverse ++ (x ++ y) ++ l) = wd Q e l := by
    rw [wd_append, wd_append, wd_reverse, inv_mul_cancel, one_mul]
  rw [← RM_eq Q e hm h1, RM_append, RM_append, Matrix.trace_mul_comm, ← mul_assoc, ← RM_append, ← RM_append, RM_eq Q e hm h2]

omit hm in
theorem wd_len (l : List (Fin 4)) : Q.cs.length (wd Q e l) ≤ l.length ∧ Q.cs.length (wd Q e l) % 2 = l.length % 2 := by
  refine ⟨(Q.cs.length_wordProd_le _).trans (by simp), ?_⟩
  induction l with
  | nil => simp [wd]
  | cons i l ih =>
    have h : wd Q e (i :: l) = Q.cs.simple (e.symm i) * wd Q e l := by simp [wd, Q.cs.wordProd_cons]
    rw [h, Q.cs.length_mul_mod_two, Q.cs.length_simple, List.length_cons]
    omega

theorem near_X (l : List (Fin 4)) : ∃ k < 120, app l pp = app (X.getD k []) pp ∧ (X.getD k []).length ≤ l.length := by
  induction l with
  | nil => exact ⟨0, by norm_num, by rw [d_0.1], by rw [d_0.1]⟩
  | cons i l ih =>
    obtain ⟨k, hk, h1, h2⟩ := ih
    obtain ⟨h3, h4, h5⟩ := d_nX k hk i
    refine ⟨_, h5, ?_, h4.trans (by simpa using h2)⟩
    rw [← h3]
    change rP i (app l pp) = rP i (app _ pp)
    rw [h1]
theorem near_H (l : List (Fin 4)) (hl : ∀ i ∈ l, i ≠ 0) : ∃ k < 120, app l qq = app (H.getD k []) qq ∧ (H.getD k []).length ≤ l.length := by
  induction l with
  | nil => exact ⟨0, by norm_num, by rw [d_0.2], by rw [d_0.2]⟩
  | cons i l ih =>
    obtain ⟨k, hk, h1, h2⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (hl i List.mem_cons_self)
    obtain ⟨h3, h4, h5⟩ := d_nH k hk i'
    refine ⟨_, h5, ?_, h4.trans (by simpa using h2)⟩
    rw [← h3]
    change rP i'.succ (app l qq) = rP i'.succ (app _ qq)
    rw [h1]
theorem fix_pp (l : List (Fin 4)) (hl : ∀ i ∈ l, i ≠ 0) : app l pp = pp := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change rP i (app l pp) = pp
    rw [ih fun j hj => hl j (List.mem_cons_of_mem _ hj), d_H.2.2 i (hl i List.mem_cons_self)]

omit hm in
theorem getD_mem' {L : List (List (Fin 4))} {k : ℕ} (h : k < L.length) : L.getD k [] ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
omit hm in
theorem word_of (l : List Q.B) : Q.cs.wordProd l = wd Q e (l.map e) := by
  unfold wd; rw [List.map_map]; simp

/-- the lengths add in the factorisation -/
theorem len_xh {x h : List (Fin 4)} (hx : x ∈ X) (hh : h ∈ H) : Q.cs.length (wd Q e x * wd Q e h) = x.length + h.length := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let J : Set Q.B := {i | e i ≠ 0}
  have hJ : ∀ {l : List Q.B}, (∀ i ∈ l, i ∈ J) → ∀ i ∈ l.map e, i ≠ 0 := by
    intro l hl i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    exact hl b hb
  have hap : ∀ (a b : List (Fin 4)) (v : P4), app (a ++ b) v = app a (app b v) := fun a b v => by simp [app, List.foldr_append]
  have h1 : ∀ v ∈ F2.CoxParabolic.parabolic Q.cs J, x.length ≤ Q.cs.length (wd Q e x * v) := by
    intro v hv
    obtain ⟨ω, hω, rfl⟩ := F2.CoxParabolic.exists_wordProd_eq_of_mem_parabolic Q.cs hv
    obtain ⟨τ, hτ, -, hτ'⟩ := F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic Q.cs (J := Set.univ) (w := wd Q e x * Q.cs.wordProd ω)
      (by rw [F2.CoxParabolic.parabolic_univ]; exact Subgroup.mem_top _)
    obtain ⟨k, hk, h2, h3⟩ := near_X Q e hm (τ.map e)
    have h4 : wd Q e (x ++ ω.map e) = wd Q e (τ.map e) := by rw [wd_append, ← word_of, ← word_of, hτ']
    have h5 := app_eq Q e hm h4 pp
    rw [hap, fix_pp Q e hm _ (hJ hω), h2] at h5
    have h6 := List.inj_on_of_nodup_map c_X.1 hx (getD_mem' (by rw [c_X.2]; exact hk)) h5
    rw [← h6] at h3
    rw [← hτ', hτ]; simpa using h3
  have hmem : wd Q e h ∈ F2.CoxParabolic.parabolic Q.cs J := by
    refine F2.CoxParabolic.wordProd_mem_parabolic Q.cs ?_
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    change e (e.symm j) ≠ 0
    rw [Equiv.apply_symm_apply]; exact d_H.2.1 h hh j hj
  have h2 : F2.CoxParabolic.IsMinimalCosetRep Q.cs J (wd Q e x) := fun v hv => (wd_len Q e x).1.trans (h1 v hv)
  rw [F2.CoxParabolic.length_mul_of_isMinimalCosetRep Q.cs h2 hmem]
  have h3 : Q.cs.length (wd Q e x) = x.length := le_antisymm (wd_len Q e x).1 (by simpa using h1 1 (one_mem _))
  have h4 : Q.cs.length (wd Q e h) = h.length := by
    refine le_antisymm (wd_len Q e h).1 ?_
    obtain ⟨τ, hr, hτ, hτ'⟩ := F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic Q.cs hmem
    obtain ⟨k, hk, h5, h6⟩ := near_H Q e hm (τ.map e) (hJ hτ)
    have h7 : wd Q e h = wd Q e (τ.map e) := by rw [← word_of, hτ']
    have h8 := app_eq Q e hm h7 qq
    rw [h5] at h8
    have h9 := List.inj_on_of_nodup_map d_H.1 hh (getD_mem' (by rw [c_H.2.1]; exact hk)) h8
    rw [← h9] at h6
    rw [← hτ', hr]; simpa using h6
  rw [h3, h4]

omit hm in
theorem ok_mem {A B : M4} {l : ℕ} : ∀ {R : List (ℕ × ℕ × ℕ)}, ok A B l R = true → ∀ r ∈ R, r.1 ≤ l ∨ r.2.1 ≠ t1 A B ∨ r.1 % 2 ≠ l % 2 ∨ r.2.2 ≠ t1 (mm A B) (mm A B) := by
  intro R
  induction R with
  | nil => intro _ r hr; exact absurd hr List.not_mem_nil
  | cons a R ih =>
    obtain ⟨L, s1, s2⟩ := a
    intro h r hr
    rw [ok, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · have h1 := h.1
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at h1
      have hb : ∀ {a b : ℕ}, Nat.beq a b = false → a ≠ b := fun h => Nat.ne_of_beq_eq_false h
      rcases h1 with ((h1 | h1) | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hb h1))
      · exact Or.inr (Or.inr (Or.inl (hb h1)))
      · exact Or.inr (Or.inr (Or.inr (hb h1)))
    · exact ih h.2 r hr

theorem min_len (i : Fin 34) (g : Q.G) (hg : IsConj (wd Q e (U i)) g) : (U i).length ≤ Q.cs.length g := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  have hgu := Finset.mem_univ g
  rw [← factor_univ Q e hm] at hgu
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Finset.mem_image.mp hgu
  obtain ⟨hx, hh⟩ := Finset.mem_product.mp hp
  rw [List.mem_toFinset] at hx hh
  change _ ≤ Q.cs.length (wd Q e x * wd Q e h)
  change IsConj _ (wd Q e x * wd Q e h) at hg
  rw [len_xh Q e hm hx hh]
  have h1 := List.all_eq_true.mp d_min (mN x, x.length) (by rw [d_XM]; exact List.mem_map_of_mem hx)
  have h2 := List.all_eq_true.mp h1 (mN h, h.length) (by rw [d_HM]; exact List.mem_map_of_mem hh)
  have h3 := ok_mem h2 (RL.getD i.val default) (by
    rw [List.getD_eq_getElem _ _ (by rw [(d_RL i).2]; exact i.2)]; exact List.getElem_mem _)
  rw [(d_RL i).1] at h3
  have hg2 : IsConj (wd Q e (U i)) (wd Q e (x ++ h)) := by rw [wd_append]; exact hg
  have hg3 : IsConj (wd Q e (U i ++ U i)) (wd Q e ((x ++ h) ++ (x ++ h))) := by
    obtain ⟨c, hc⟩ := isConj_iff.mp hg2
    exact isConj_iff.mpr ⟨c, by rw [wd_append, wd_append Q e (x ++ h), ← hc]; group⟩
  rcases h3 with h3 | h3 | h3 | h3
  · exact h3
  · exact absurd (t1_eq (by rw [toM_one, mul_one, toM_mN, toM_mN, toM_mN, ← RM_append]; exact RM_conj Q e hm hg2)) h3
  · refine absurd ?_ h3
    have h4 := (wd_len Q e (U i)).2
    have h5 := len_xh Q e hm hx hh
    obtain ⟨c, hc⟩ := isConj_iff.mp hg
    change (U i).length % 2 = (x.length + h.length) % 2
    rw [← h4, ← h5, ← hc, Q.cs.length_mul_mod_two, Q.cs.length_inv]
    have h6 := Q.cs.length_mul_mod_two c (wd Q e (U i))
    omega
  · exact absurd (t1_eq (by rw [toM_mm, toM_mN, toM_mN, toM_mN, ← RM_append, ← RM_append, ← RM_append]; exact RM_conj Q e hm hg3)) h3

theorem len_U (i : Fin 34) : Q.cs.length (wd Q e (U i)) = (U i).length :=
  le_antisymm (wd_len Q e (U i)).1 (min_len Q e hm i _ (IsConj.refl _))
end
end H4
end HXREM6Aux

namespace REM6
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The table for `H₄` in Appendix A: the 34 words represent the 34 conjugacy classes, one word for each class; and each row gives the size of the class, the length of
the element (it is a shortest element of its class), its trace `a + bφ`, and the values for `S` and `SR` at each element of the class, for each colouring. -/
def TableH4 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₄ W) (χ : Bicolouring cs), IsIrreducible CoxeterMatrix.H₄ →
    H4Rows.length = 34 ∧
    (∀ g : W, ∃! k : ℕ, k < 34 ∧ IsConj (h4elt cs (H4Rows.getD k default).1) g) ∧
    ∀ (w : List ℕ) (size len : ℕ) (a b s t : ℤ), (w, size, len, a, b, s, t) ∈ H4Rows →
      Nat.card {g : W // IsConj (h4elt cs w) g} = size ∧
      cs.length (h4elt cs w) = len ∧ (∀ g : W, IsConj (h4elt cs w) g → len ≤ cs.length g) ∧
      LinearMap.trace ℝ (Fin 4 →₀ ℝ) (CoxeterSystem.geometricRepresentation cs (h4elt cs w)) = a + b * Real.goldenRatio ∧
      ∀ g : W, IsConj (h4elt cs w) g → LCTRE.rchi (Kfw cs χ Refl.S g) = s ∧ LCTRE.rchi (Kfw cs χ Refl.SR g) = t
end REM6

namespace HXREM6Aux
namespace H4
open F1 F16 F18 HXP6H34TAux
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open private wd rchi_conj from Library.Steps.P6h34t
theorem f_row : ∀ i : Fin 34, tc (U i) = ((REM6.H4Rows.getD i.val default).2.2.2.1, (REM6.H4Rows.getD i.val default).2.2.2.2.1) ∧
    (REM6.H4Rows.getD i.val default).2.2.2.2.2.2 = val i := by decide +kernel

theorem tableH4 : REM6.TableH4 := by
  intro W _ _ cs χ hirr
  classical
  let Q : CoxFactor := ⟨Fin 4, CoxeterMatrix.H₄, W, cs, χ, hirr⟩
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let e : Q.B ≃ Fin 4 := Equiv.refl _
  have hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j) := fun _ _ => rfl
  have hlen : REM6.H4Rows.length = 34 := by decide
  have hw : ∀ i : Fin 34, REM6.h4elt cs (REM6.H4Rows.getD i.val default).1 = wd Q e (U i) := by
    intro i
    change cs.wordProd _ = cs.wordProd ((U i).map (Equiv.refl (Fin 4)).symm)
    rw [show ((Equiv.refl (Fin 4)).symm : Fin 4 → Fin 4) = id from rfl, List.map_id]; rfl
  refine ⟨hlen, fun g => ?_, fun w size' len a b s t hr => ?_⟩
  · obtain ⟨i, hi⟩ := (classes Q e hm).2 g
    refine ⟨i.val, ⟨i.2, by rw [hw i]; exact hi⟩, ?_⟩
    rintro k ⟨hk, hk'⟩
    have h1 := hw ⟨k, hk⟩
    simp only at h1
    rw [h1] at hk'
    exact congrArg Fin.val (conj_ij Q e hm (hk'.trans hi.symm))
  · obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hr
    let i : Fin 34 := ⟨k, hlen ▸ hk⟩
    have hrow : REM6.H4Rows.getD i.val default = (w, size', len, a, b, s, t) := by
      rw [List.getD_eq_getElem _ _ hk]; exact hk'
    have h0 := hw i
    have hf := f_row i
    have hl := d_len i
    have hs : size i = size' := by unfold size; rw [hrow]
    have hv : val i = s := by unfold val; rw [hrow]
    rw [hrow] at h0 hf hl
    simp only at h0 hf hl
    rw [h0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hs, ← (classes Q e hm).1 i, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    · rw [← hl]; exact len_U Q e hm i
    · intro g hg
      rw [← hl]; exact min_len Q e hm i g hg
    · have h := trace_wd Q e hm (U i)
      rw [hf.1] at h
      exact h
    · intro g hg
      obtain ⟨c, rfl⟩ := isConj_iff.mp hg
      have h := value Q e hm i
      rw [← hf.2.trans rfl] at h
      refine ⟨(rchi_conj Q .S c (wd Q e (U i))).trans (h.1.trans (hf.2.trans hv)), (rchi_conj Q .SR c (wd Q e (U i))).trans h.2⟩
end H4
end HXREM6Aux

namespace REM6
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- the rows of the table for `H₃`: the word, the size of the class, the value for `S`, the value for `SR` (node `1` black) -/
def H3Rows : List (List ℕ × ℕ × ℤ × ℤ) :=
  [([], 1, 29, (-29)), ([1], 15, 5, (-5)), ([1, 2], 12, (-1), 1), ([1, 3], 15, 5, (-5)), ([2, 3], 20, (-1), 1), ([1, 2, 3], 12, (-1), 1),
   ([1, 2, 1, 2], 12, (-1), 1), ([1, 2, 1, 2, 3], 20, (-1), 1), ([1, 2, 1, 2, 3, 2, 1, 2, 3], 12, (-1), 1),
   ([1, 2, 1, 2, 1, 3, 2, 1, 2, 1, 3, 2, 1, 2, 3], 1, 29, (-29))]
/-- the printed node `k` in `1, 2, 3` (the edge `{1,2}` is labelled `5`) is the node `3 - k` of Mathlib's `CoxeterMatrix.H₃` -/
def h3node (k : ℕ) : Fin 3 := Fin.ofNat 3 (3 - k)
def h3elt {W : Type} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (l : List ℕ) : W := cs.wordProd (l.map h3node)

/-- The table for `H₃` in Appendix A: one word for each conjugacy class, the size of the class, the two values when node `1` is black, and the exchanged values for the
other colouring. -/
def TableH3 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs), IsIrreducible CoxeterMatrix.H₃ →
    H3Rows.length = 10 ∧
    (∀ g : W, ∃! k : ℕ, k < 10 ∧ IsConj (h3elt cs (H3Rows.getD k default).1) g) ∧
    ∀ (w : List ℕ) (size : ℕ) (s t : ℤ), (w, size, s, t) ∈ H3Rows →
      Nat.card {g : W // IsConj (h3elt cs w) g} = size ∧
      ∀ g : W, IsConj (h3elt cs w) g →
        (χ.colour (h3node 1) = true → LCTRE.rchi (Kfw cs χ Refl.S g) = s ∧ LCTRE.rchi (Kfw cs χ Refl.SR g) = t) ∧
        (χ.colour (h3node 1) = false → LCTRE.rchi (Kfw cs χ Refl.S g) = t ∧ LCTRE.rchi (Kfw cs χ Refl.SR g) = s)
end REM6

namespace HXREM6Aux
namespace H3
open Finset F1 F16 F18 HXP6H34TAux
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open private Mat wordMat decode decode_inj Represents represents_word represents_unique h3_gram h3_colours groupCodes h3words group_complete h3_word_nil h3_group_closed
  black reflection allRoots_decode h3_roots_start h3_roots_closed labels_decode h3_rotate_period h3_point_relation rchi_decode orbitSum step fixed rchi_swap rchi_conj
  h3representative h3_class_representative evalC eval_inj kap kap_conj
  from Library.Steps.P6h34t
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def U (i : Fin 10) : List (Fin 3) := (REM6.H3Rows.getD i.val default).1.map REM6.h3node
def size (i : Fin 10) : ℕ := (REM6.H3Rows.getD i.val default).2.1
/-- the trace of a word in the model -/
def tc (w : List (Fin 3)) : ℤ × ℤ :=
  ((wordMat w 0 0).1 + (wordMat w 1 1).1 + (wordMat w 2 2).1, (wordMat w 0 0).2 + (wordMat w 1 1).2 + (wordMat w 2 2).2)
def cnt (i : Fin 10) : ℕ := (h3words.filter fun w => decide (wordMat (U i ++ w) = wordMat (w ++ U i))).length
theorem c_rep : ∀ i : Fin 10, wordMat (h3representative i) = wordMat (U i) := by decide +kernel
theorem c_nodup : (h3words.map wordMat).Nodup ∧ h3words.length = 120 := by decide +kernel
theorem c_cnt : ∀ i : Fin 10, cnt i * size i = 120 := by decide +kernel
theorem c_inv : ∀ i j : Fin 10, tc (U i) = tc (U j) → tc (U i ++ U i ++ U i) = tc (U j ++ U j ++ U j) → i = j := by decide +kernel
theorem c_sum : ∑ i : Fin 10, size i = 120 := by decide +kernel
theorem c_val : ∀ i : Fin 10, orbitSum (step true false (wordMat (U i))) (fixed h3words true false (wordMat (U i))) = (REM6.H3Rows.getD i.val default).2.2.1 := by
  decide +kernel
theorem c_neg : ∀ i : Fin 10, (REM6.H3Rows.getD i.val default).2.2.2 = -(REM6.H3Rows.getD i.val default).2.2.1 := by decide +kernel

section
variable (Q : CoxFactor) (e : Q.B ≃ Fin 3) (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j))
noncomputable def el (l : List (Fin 3)) : Q.G := Q.cs.wordProd (l.map e.symm)
include hm
theorem exists_mat : ∃ mt : Q.G → Mat 3, (∀ l, mt (el Q e l) = wordMat l) ∧ Function.Injective mt ∧ ∀ g, ∃ w ∈ h3words, g = el Q e w := by
  have hg := h3_gram Q e hm
  choose mt h1 h2 using group_complete Q e hg h3_word_nil h3_group_closed
  have h3 : ∀ l, mt (el Q e l) = wordMat l := fun l => by
    funext j
    exact decode_inj e ((h2 _ j).symm.trans (represents_word e Q.cs hg l j))
  have h4 : Function.Injective mt := fun g g' h => represents_unique e Q.cs (h2 g) (h ▸ h2 g')
  refine ⟨mt, h3, h4, fun g => ?_⟩
  obtain ⟨w, hw, h5⟩ := List.mem_map.mp (List.mem_toFinset.mp (h1 g))
  exact ⟨w, hw, h4 (h5.symm.trans (h3 w).symm)⟩

omit hm in
theorem el_conj (w l : List (Fin 3)) : el Q e (w ++ l ++ w.reverse) = el Q e w * el Q e l * (el Q e w)⁻¹ := by
  simp only [el, List.map_append, List.map_reverse, Q.cs.wordProd_append, Q.cs.wordProd_reverse]

theorem trace_el (l : List (Fin 3)) :
    LinearMap.trace ℝ (Q.B →₀ ℝ) (Q.cs.geometricRepresentation (el Q e l)) = (tc l).1 + (tc l).2 * Real.goldenRatio := by
  have hg := h3_gram Q e hm
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Finsupp.basisSingleOne : Module.Basis Q.B ℝ (Q.B →₀ ℝ)), Matrix.trace]
  have h1 : ∀ b : Q.B, Matrix.diag (LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (Q.cs.geometricRepresentation (el Q e l))) b =
      evalC (wordMat l (e b) (e b)) := by
    intro b
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change Q.cs.geometricRepresentation (el Q e l) (simpleRoot b) b = _
    have h := represents_word e Q.cs hg l (e b)
    rw [Equiv.symm_apply_apply] at h
    exact DFunLike.congr_fun h b
  rw [Finset.sum_congr rfl fun b _ => h1 b, Equiv.sum_comp e (fun j => evalC (wordMat l j j)), Fin.sum_univ_three]
  simp only [evalC, tc]
  push_cast
  ring

theorem tc_conj {l r : List (Fin 3)} (h : IsConj (el Q e l) (el Q e r)) : tc l = tc r := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have h1 := trace_el Q e hm l
  have h2 := trace_el Q e hm r
  have h3 : LinearMap.trace ℝ (Q.B →₀ ℝ) (Q.cs.geometricRepresentation (el Q e r)) =
      LinearMap.trace ℝ (Q.B →₀ ℝ) (Q.cs.geometricRepresentation (el Q e l)) := by
    rw [← hg, map_mul Q.cs.geometricRepresentation (g * el Q e l) g⁻¹, LinearMap.trace_mul_comm, ← map_mul Q.cs.geometricRepresentation, inv_mul_cancel_left]
  exact eval_inj (by change _ = _; simp only [evalC]; rw [← h1, ← h2, h3])

omit hm in
theorem el_append (a b : List (Fin 3)) : el Q e (a ++ b) = el Q e a * el Q e b := by
  simp only [el, List.map_append, Q.cs.wordProd_append]

theorem conj_ij {i j : Fin 10} (h : IsConj (el Q e (U i)) (el Q e (U j))) : i = j := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have h3 : IsConj (el Q e (U i ++ U i ++ U i)) (el Q e (U j ++ U j ++ U j)) := by
    refine isConj_iff.mpr ⟨g, ?_⟩
    rw [el_append, el_append, el_append, el_append, ← hg]; group
  exact c_inv i j (tc_conj Q e hm h) (tc_conj Q e hm h3)

theorem all_conj (g : Q.G) : ∃ i : Fin 10, IsConj (el Q e (U i)) g := by
  obtain ⟨mt, h1, h2, -⟩ := exists_mat Q e hm
  obtain ⟨i, w, h⟩ := h3_class_representative Q e hm g
  refine ⟨i, isConj_iff.mpr ⟨w, ?_⟩⟩
  rw [h]
  have h4 : el Q e (U i) = Q.cs.wordProd ((h3representative i).map e.symm) := h2 (by
    rw [h1]; exact (c_rep i).symm.trans (h1 (h3representative i)).symm)
  rw [h4]

variable [Fintype Q.G] [DecidableEq Q.G]
/-- the conjugacy class -/
def cl (u : Q.G) : Finset Q.G := Finset.univ.filter fun g => IsConj u g
omit hm in
theorem cl_mul (u : Q.G) : (cl Q u).card * kap Q u u = Fintype.card Q.G := by
  have h1 : ∀ g ∈ (Finset.univ : Finset Q.G), g⁻¹ * u * g ∈ cl Q u := fun g _ => by
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact isConj_iff.mpr ⟨g⁻¹, by group⟩
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise h1, Finset.sum_congr rfl (g := fun _ => kap Q u u), Finset.sum_const, smul_eq_mul]
  intro v hv
  simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨q, rfl⟩ := isConj_iff.mp hv
  exact kap_conj Q u u q

theorem card_G : Fintype.card Q.G = 120 := by
  obtain ⟨mt, h1, h2, h3⟩ := exists_mat Q e hm
  have h4 : (h3words.toFinset.image (el Q e)) = (Finset.univ : Finset Q.G) := by
    refine Finset.eq_univ_iff_forall.mpr fun g => ?_
    obtain ⟨w, hw, rfl⟩ := h3 g
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hw)
  rw [← Finset.card_univ, ← h4, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (List.Nodup.of_map _ c_nodup.1), c_nodup.2]
  intro a ha b hb hab
  refine List.inj_on_of_nodup_map c_nodup.1 (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ?_
  rw [← h1, ← h1]; exact congrArg mt hab

theorem kap_le (i : Fin 10) : kap Q (el Q e (U i)) (el Q e (U i)) ≤ cnt i := by
  obtain ⟨mt, h1, h2, h3⟩ := exists_mat Q e hm
  unfold cnt
  rw [← List.toFinset_card_of_nodup ((List.Nodup.of_map _ c_nodup.1).filter _)]
  unfold kap
  refine Finset.card_le_card_of_surjOn (el Q e) ?_
  intro g hg
  have hg' : g⁻¹ * el Q e (U i) * g = el Q e (U i) := by simpa using hg
  obtain ⟨w, hw, rfl⟩ := h3 g
  refine ⟨w, ?_, rfl⟩
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
  refine ⟨hw, decide_eq_true ?_⟩
  rw [← h1, ← h1, el_append, el_append]
  refine congrArg mt ?_
  calc el Q e (U i) * el Q e w = el Q e w * ((el Q e w)⁻¹ * el Q e (U i) * el Q e w) := by group
    _ = _ := by rw [hg']

theorem size_le (i : Fin 10) : size i ≤ (cl Q (el Q e (U i))).card := by
  have h1 := cl_mul Q (el Q e (U i))
  have h2 := kap_le Q e hm i
  have h3 := c_cnt i
  rw [card_G Q e hm] at h1
  by_contra h
  push Not at h
  have : (cl Q (el Q e (U i))).card * kap Q (el Q e (U i)) (el Q e (U i)) ≤ (cl Q (el Q e (U i))).card * cnt i := Nat.mul_le_mul_left _ h2
  have h4 : 0 < cnt i := by
    rcases Nat.eq_zero_or_pos (cnt i) with h5 | h5
    · rw [h5] at h3; omega
    · exact h5
  nlinarith

theorem classes (i : Fin 10) : (cl Q (el Q e (U i))).card = size i := by
  have hd : ((Finset.univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint fun i => cl Q (el Q e (U i)) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun g h1 h2 => hij ?_
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact conj_ij Q e hm (h1.trans h2.symm)
  have h1 := Finset.card_biUnion hd
  have h2 : ((Finset.univ : Finset (Fin 10)).biUnion fun i => cl Q (el Q e (U i))).card ≤ 120 := by
    rw [← card_G Q e hm]; exact Finset.card_le_univ _
  have h3 : ∑ i : Fin 10, size i = ∑ i : Fin 10, (cl Q (el Q e (U i))).card :=
    le_antisymm (Finset.sum_le_sum fun i _ => size_le Q e hm i) (by rw [c_sum, ← h1]; exact h2)
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ => size_le Q e hm i).mp h3 i (Finset.mem_univ i)).symm

omit [Fintype Q.G] [DecidableEq Q.G] in
theorem value_black (hc : Q.chi.colour (e.symm 0) = true) (i : Fin 10) :
    LCTRE.rchi (Kfw Q.cs Q.chi .S (el Q e (U i))) = (REM6.H3Rows.getD i.val default).2.2.1 ∧
    LCTRE.rchi (Kfw Q.cs Q.chi .SR (el Q e (U i))) = (REM6.H3Rows.getD i.val default).2.2.2 := by
  have hg := h3_gram Q e hm
  have hb : ∀ i, Q.chi.colour (e.symm i) = black true i := by
    intro i
    simpa only [hc] using h3_colours Q e hm i
  have hl := labels_decode Q e (allRoots_decode Q e hg h3_roots_start h3_roots_closed)
  have hr := represents_word e Q.cs hg (U i)
  have hS := rchi_decode Q e true hg hb hl (h3_rotate_period true) (h3_point_relation true) h3words h3_word_nil h3_group_closed false _ _ hr
  have h1 : LCTRE.rchi (Kfw Q.cs Q.chi .S (el Q e (U i))) = (REM6.H3Rows.getD i.val default).2.2.1 := hS.trans (c_val i)
  refine ⟨h1, ?_⟩
  have h2 := P6H34T.unitProof_P6H34T Q (Or.inl ⟨e, hm⟩) (el Q e (U i))
  rw [h1, Fintype.card_congr e, Fintype.card_fin] at h2
  rw [c_neg, h2]
  ring
end

theorem tableH3 : REM6.TableH3 := by
  intro W _ _ cs χ hirr
  classical
  let Q : CoxFactor := ⟨Fin 3, CoxeterMatrix.H₃, W, cs, χ, hirr⟩
  let e : Q.B ≃ Fin 3 := Equiv.refl _
  have hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j) := fun _ _ => rfl
  have hlen : REM6.H3Rows.length = 10 := by decide
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  have hw : ∀ i : Fin 10, REM6.h3elt cs (REM6.H3Rows.getD i.val default).1 = el Q e (U i) := by
    intro i
    change cs.wordProd _ = cs.wordProd ((U i).map (Equiv.refl (Fin 3)).symm)
    rw [show ((Equiv.refl (Fin 3)).symm : Fin 3 → Fin 3) = id from rfl, List.map_id]; rfl
  have h02 : χ.colour (REM6.h3node 1) = χ.colour 0 := by
    have h := h3_colours Q e hm 2
    change χ.colour 2 = black (χ.colour 0) 2 at h
    change χ.colour 2 = χ.colour 0
    rw [h]
    simp [black]
  refine ⟨hlen, fun g => ?_, fun w size' s t hr => ?_⟩
  · obtain ⟨i, hi⟩ := all_conj Q e hm g
    refine ⟨i.val, ⟨i.2, by rw [hw i]; exact hi⟩, ?_⟩
    rintro k ⟨hk, hk'⟩
    have h5 := hw ⟨k, hk⟩
    simp only at h5
    rw [h5] at hk'
    exact (congrArg Fin.val (conj_ij Q e hm (hi.trans hk'.symm))).symm
  · obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hr
    let i : Fin 10 := ⟨k, hlen ▸ hk⟩
    have hrow : REM6.H3Rows.getD i.val default = (w, size', s, t) := by
      rw [List.getD_eq_getElem _ _ hk]; exact hk'
    have h0 := hw i
    rw [hrow] at h0
    simp only at h0
    rw [h0]
    refine ⟨?_, ?_⟩
    · have hs := classes Q e hm i
      unfold size at hs
      rw [hrow] at hs
      simp only at hs
      rw [← hs, Nat.card_eq_fintype_card, Fintype.card_subtype]
      unfold cl
      congr 1
    · intro g hg
      obtain ⟨c, rfl⟩ := isConj_iff.mp hg
      have hS := rchi_conj Q .S c (el Q e (U i))
      have hT := rchi_conj Q .SR c (el Q e (U i))
      change LCTRE.rchi (Kfw cs χ Refl.S (c * el Q e (U i) * c⁻¹)) = _ at hS
      change LCTRE.rchi (Kfw cs χ Refl.SR (c * el Q e (U i) * c⁻¹)) = _ at hT
      rw [hS, hT, h02]
      constructor
      · intro hc
        have h := value_black Q e hm hc i
        rw [hrow] at h
        exact h
      · intro hc
        have hf : (F62.qSwap Q).chi.colour (e.symm 0) = true := by
          change (!χ.colour 0) = true
          rw [hc]; rfl
        have h := value_black (F62.qSwap Q) e hm hf i
        rw [hrow] at h
        exact ⟨(rchi_swap Q .S .SR (by intro he; cases he) _).trans h.2, (rchi_swap Q .SR .S (by intro he; cases he) _).trans h.1⟩
end H3
end HXREM6Aux

namespace REM6
open MvPolynomial Finset

/-- the action `w(z_i) = z_(w(i))` of `S_N` on `P = ℂ[z_1, ..., z_N]` -/
noncomputable def perm {N : ℕ} (w : Equiv.Perm (Fin N)) : Module.End ℂ (MvPolynomial (Fin N) ℂ) := (rename w).toLinearMap
/-- the multiplication by a polynomial -/
noncomputable def mult {N : ℕ} (f : MvPolynomial (Fin N) ℂ) : Module.End ℂ (MvPolynomial (Fin N) ℂ) := LinearMap.mulLeft ℂ f
/-- `d_i = T_i - (1/N) ∑ T_k` -/
noncomputable def reduced {N : ℕ} (T : Fin N → Module.End ℂ (MvPolynomial (Fin N) ℂ)) (i : Fin N) : Module.End ℂ (MvPolynomial (Fin N) ℂ) :=
  T i - (1 / (N : ℂ)) • ∑ k, T k
/-- `T_i = ∂/∂z_i - γ ∑_(j ≠ i) (1 - s_ij)/(z_i - z_j)`: the quotients are polynomials `q_j` -/
def IsDunkl {N : ℕ} (γ : ℂ) (T : Fin N → Module.End ℂ (MvPolynomial (Fin N) ℂ)) : Prop :=
  ∀ i f, ∃ q : Fin N → MvPolynomial (Fin N) ℂ, (∀ j, j ≠ i → (X i - X j) * q j = f - perm (Equiv.swap i j) f) ∧
    T i f = pderiv i f - γ • ∑ j ∈ univ.erase i, q j

/-- The text of the subsection "Dunkl operators" of Appendix B, for each `N ≥ 1` and `γ = 1 + 1/N`: the operators exist and are unique; degree `-1`; `w T_i w⁻¹ = T_(w(i))`; the `T_i` commute; their sum is the sum of the derivatives; the same facts for the `d_i`; `[d_i, p] = 0`. -/
def DunklText : Prop :=
  ∀ N : ℕ, 0 < N → ∃! T : Fin N → Module.End ℂ (MvPolynomial (Fin N) ℂ), IsDunkl (1 + 1 / (N : ℂ)) T ∧
    (∀ i n f, f.IsHomogeneous (n + 1) → (T i f).IsHomogeneous n) ∧ (∀ i, T i 1 = 0) ∧
    (∀ (w : Equiv.Perm (Fin N)) i, perm w * T i * perm w⁻¹ = T (w i)) ∧
    (∀ i, T i * mult (X i) - mult (X i) * T i = 1 - (1 + 1 / (N : ℂ)) • ∑ k ∈ univ.erase i, perm (Equiv.swap i k)) ∧
    (∀ i j, i ≠ j → T i * mult (X j) - mult (X j) * T i = (1 + 1 / (N : ℂ)) • perm (Equiv.swap i j)) ∧
    (∀ i j, T i * T j = T j * T i) ∧
    (∑ k, T k = ∑ k, (pderiv k).toLinearMap) ∧
    (∀ i j, reduced T i * reduced T j = reduced T j * reduced T i) ∧ (∑ i, reduced T i = 0) ∧
    (∀ (w : Equiv.Perm (Fin N)) i, perm w * reduced T i * perm w⁻¹ = reduced T (w i)) ∧
    (∀ i, reduced T i * mult (X i) - mult (X i) * reduced T i =
      (1 - 1 / (N : ℂ)) • 1 - (1 + 1 / (N : ℂ)) • ∑ k ∈ univ.erase i, perm (Equiv.swap i k)) ∧
    (∀ i j, i ≠ j → reduced T i * mult (X j) - mult (X j) * reduced T i = -(1 / (N : ℂ)) • 1 + (1 + 1 / (N : ℂ)) • perm (Equiv.swap i j)) ∧
    (∀ i, reduced T i * mult (∑ k, X k) = mult (∑ k, X k) * reduced T i)
end REM6

namespace HXREM6Aux
namespace Dunkl
open MvPolynomial Finset C7Rec REM6
variable {N : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem hom_dd {i j : Fin N} (h : i ≠ j) {n : ℕ} {f : Po ℂ N} (hf : f.IsHomogeneous (n + 1)) : (dd i j f).IsHomogeneous n := by
  classical
  have hL : (X i - X j : Po ℂ N).IsHomogeneous 1 := (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)
  have hs : (f - sw i j f).IsHomogeneous (n + 1) := hf.sub (hf.rename_isHomogeneous)
  rw [← mul_dd h f] at hs
  have key : ∀ m, m ≠ n → homogeneousComponent m (dd i j f) = 0 := by
    intro m hm
    have h1 := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin N) ℂ) (i := 1) (j := m) (b := dd i j f) hL
    have h2 := DirectSum.decompose_of_mem_ne (homogeneousSubmodule (Fin N) ℂ) (i := n + 1) (j := 1 + m) hs (by omega)
    rw [h2] at h1
    have h3 := (mul_eq_zero.mp h1.symm).resolve_left (X_sub_ne h)
    exact (decomposition.decompose'_apply (dd i j f) m).symm.trans h3
  rw [← sum_homogeneousComponent (dd i j f)]
  refine IsHomogeneous.sum _ _ _ fun m _ => ?_
  by_cases hm : m = n
  · subst hm; exact homogeneousComponent_isHomogeneous _ _
  · rw [key m hm]; exact isHomogeneous_zero _ _ _

theorem gam (hN : 0 < N) : (1 + 1 / (N : ℂ)) = HAIMINV.cc N := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold HAIMINV.cc; field_simp

theorem perm_apply (w : Equiv.Perm (Fin N)) (f : Po ℂ N) : perm w f = rename w f := rfl
theorem perm_swap (i j : Fin N) (f : Po ℂ N) : perm (Equiv.swap i j) f = sw i j f := rfl
theorem mult_apply (g f : Po ℂ N) : mult g f = g * f := rfl
theorem perm_inv (w : Equiv.Perm (Fin N)) (f : Po ℂ N) : perm w (perm w⁻¹ f) = f := by
  rw [perm_apply, perm_apply, rename_rename]
  have : (⇑w ∘ ⇑w⁻¹ : Fin N → Fin N) = id := by funext x; simp
  rw [this, rename_id_apply]

theorem isDunkl (c : ℂ) : IsDunkl c (D c : Fin N → Po ℂ N →ₗ[ℂ] Po ℂ N) := fun i f =>
  ⟨fun j => dd i j f, fun _ hj => mul_dd hj.symm f, D_apply c i f⟩

theorem unique {c : ℂ} {T : Fin N → Module.End ℂ (Po ℂ N)} (h : IsDunkl c T) : T = D c := by
  funext i; refine LinearMap.ext fun f => ?_
  obtain ⟨q, h1, h2⟩ := h i f
  rw [h2, D_apply]
  congr 2
  exact sum_congr rfl fun j hj => (eq_dd (ne_of_mem_erase hj).symm (h1 j (ne_of_mem_erase hj))).symm

theorem red (hN : 0 < N) (i : Fin N) : reduced (D (HAIMINV.cc N)) i = HAIMINV.Dt N i := by
  unfold reduced HAIMINV.Dt; rw [one_div]

theorem dunklText : DunklText := by
  intro N hN
  rw [gam hN]
  have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  generalize hD : (D (HAIMINV.cc N) : Fin N → Po ℂ N →ₗ[ℂ] Po ℂ N) = T
  have aT : ∀ i f, T i f = D (HAIMINV.cc N) i f := fun i f => by rw [hD]
  have aR : ∀ i f, reduced T i f = HAIMINV.Dt N i f := fun i f => by rw [← hD, red hN]
  refine ⟨T, ⟨hD ▸ isDunkl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun T' hT => (unique hT.1).trans hD⟩
  · intro i n f hf
    rw [aT, D_apply]
    refine IsHomogeneous.sub hf.pderiv ?_
    rw [smul_eq_C_mul]
    have h : (∑ j ∈ univ.erase i, dd i j f : Po ℂ N).IsHomogeneous n := IsHomogeneous.sum _ _ _ fun j hj => hom_dd (ne_of_mem_erase hj).symm hf
    have h2 := (isHomogeneous_C (Fin N) (HAIMINV.cc N)).mul h
    rw [zero_add] at h2
    exact h2
  · intro i
    rw [aT, D_apply]
    have : ∀ j ∈ univ.erase i, dd i j (1 : Po ℂ N) = 0 := fun j hj => eq_dd (ne_of_mem_erase hj).symm (by simp)
    rw [sum_congr rfl this]; simp
  · intro w i; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply]
    rw [aT, aT, perm_apply, rename_D, show rename w (perm w⁻¹ f) = f from perm_inv w f]
  · intro i; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, LinearMap.sub_apply, mult_apply, LinearMap.smul_apply, LinearMap.sum_apply, perm_swap, Module.End.one_apply]
    rw [aT, aT, HAIMINV.D_X_mul_self]; abel
  · intro i j hij; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, LinearMap.sub_apply, mult_apply, LinearMap.smul_apply, perm_swap]
    rw [aT, aT, HAIMINV.D_X_mul_ne _ hij]; abel
  · intro i j; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply]
    rw [aT, aT, aT, aT]; exact D_comm _ i j f
  · refine LinearMap.ext fun f => ?_
    rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_congr rfl fun i _ => aT i f]; exact HAIMINV.sum_D _ f
  · intro i j; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply]
    rw [aR, aR, aR, aR]; exact HAIMINV.Dt_comm i j f
  · unfold reduced
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_one_div_cancel h0, one_smul, sub_self]
  · intro w i; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply]
    rw [aR, aR, perm_apply, HAIMINV.rename_Dt, show rename w (perm w⁻¹ f) = f from perm_inv w f]
  · intro i; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, LinearMap.sub_apply, mult_apply, LinearMap.smul_apply, LinearMap.sum_apply, perm_swap, Module.End.one_apply]
    rw [aR, aR, HAIMINV.Dt_X_self, one_div]; abel
  · intro i j hij; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, mult_apply, LinearMap.smul_apply, perm_swap, Module.End.one_apply]
    rw [aR, aR, HAIMINV.Dt_X_ne hij, one_div, neg_smul]; abel
  · intro i; refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply]
    rw [aR, aR]; exact HAIMINV.Dt_pp i f
end Dunkl
end HXREM6Aux

namespace REM6
open Module VI9LAB NCCount

/-- `F` is a continuous lift through `π` of the path `t ↦ s - z(t) ε` on the open set `Ω` -/
def LiftOn {n : ℕ} [NeZero n] {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (I : VI9LAB.Inv W) (s : Fin n → ℂ)
    (Ω : Set ℂ) (z : ℂ → ℂ) (F : ℂ → Fin n → ℂ) : Prop :=
  ContinuousOn F Ω ∧ ∀ u ∈ Ω, I.pi (F u) = s - z u • eps n

/-- The displays before Lemma 9.20, in the coordinate `w = log z` of the universal cover: `a_(j+M) = c⁻¹ a_j c`; `v_0⁻¹` is the monodromy at `0`;
the small positive loop around `e^(2πij/M)` (`w = 2πij/M + e^u`, `u` to `u + 2πi`) carries `ξ^(j-1)` to `a_j⁻¹ ξ^(j-1)`; the lengths are the multiplicities of the roots;
`a_j = 1` if the point is not a root. -/
def LabelText : Prop :=
  ∀ (n : ℕ) [NeZero n] (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ), IsFinIrrRefl W → IsCoxeterElt W c →
    ∀ (I : VI9LAB.Inv W) (e : Fin n → ℂ), I.IsEc c e → ∀ s, I.Rooted (m + 1) s →
      (∀ ξ, I.IsLift c e (m + 1) s ξ →
        (∀ w ∈ Dom (m + 1), ξ (w + 2 * Real.pi * Complex.I) = (C86.cM W c⁻¹).mulVec (ξ w)) ∧
        (∀ (j : ℤ) (a : W), IsJump W (m + 1) ξ j a → IsJump W (m + 1) ξ (j + (m + 1 : ℕ)) (c⁻¹ * a * c)) ∧
        (∃ F, LiftOn I s {w | w.re < 0} Complex.exp F ∧ (∀ w ∈ Sector (m + 1) 0, w.re < 0 → F w = ξ w) ∧
          ∀ w : ℂ, w.re < 0 → F (w + 2 * Real.pi * Complex.I) = (C86.cM W (I.lab c e (m + 1) s 0)⁻¹).mulVec (F w)) ∧
        (∀ (j : ℤ) (a : W), IsJump W (m + 1) ξ j a →
          let p : ℂ → ℂ := fun u => 2 * Real.pi * Complex.I * j / (m + 1 : ℕ) + Complex.exp u
          let Ω : Set ℂ := {u | u.re < Real.log (2 * Real.pi / (m + 1 : ℕ))}
          ∃ F, LiftOn I s Ω (fun u => Complex.exp (p u)) F ∧
            (∀ u ∈ Ω, -Real.pi < u.im → u.im < 0 → p u ∈ Sector (m + 1) (j - 1) ∧ F u = ξ (p u)) ∧
            ∀ u ∈ Ω, F (u + 2 * Real.pi * Complex.I) = (C86.cM W a⁻¹).mulVec (F u))) ∧
      (refLen W (I.lab c e (m + 1) s 0) = finrank ℂ (End.eigenspace (I.U s).mulVecLin 0) ∧
        refLen W (I.lab c e (m + 1) s 0) = (I.U s).mulVecLin.charpoly.rootMultiplicity 0) ∧
      ∀ i : Fin (m + 1), let z := Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) + 1) / (m + 1 : ℕ))
        refLen W (I.lab c e (m + 1) s i.succ) = finrank ℂ (End.eigenspace (I.U s).mulVecLin z) ∧
        refLen W (I.lab c e (m + 1) s i.succ) = (I.U s).mulVecLin.charpoly.rootMultiplicity z ∧
        (¬ I.IsRoot s z → I.lab c e (m + 1) s i.succ = 1)
end REM6

namespace HXREM6Aux
namespace Lab
open MvPolynomial Module Matrix NCCount Filter Topology NCL NCL.Dat VI9LAB
set_option linter.unusedSectionVars false

section dat
variable {σ : Type} [Fintype σ] [DecidableEq σ] {W : Type} [Group W] [Fintype W] {D : Dat σ W}
variable {M : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ}

theorem left_Q (hM : 1 ≤ M) (hp : D.Rts M p) : ∀ u ∈ {w : ℂ | w.re < 0}, D.qe p u ∈ D.Q := fun _ hu => qe_Q hM hp (Or.inl (ne_of_lt hu))

/-- the continuation around the centre -/
theorem around (h : D.WL M a p f) (hM : 1 ≤ M) (hp : D.Rts M p) :
    ∃ F, D.IsLift {w | w.re < 0} (D.qe p) F ∧ (∀ w ∈ strip (st M 0) (st M (0 + 1)), w.re < 0 → F w = f w) ∧
      ∀ w : ℂ, w.re < 0 → F (w + 2 * Real.pi * Complex.I) = D.act (pr a M * D.c) (F w) := by
  have hq := (qe_diff (D := D) p).continuous
  let b : ℤ → ℂ := fun j => ⟨-1, (st M j + st M (j + 1)) / 2⟩
  have hb : ∀ j, b j ∈ strip (st M j) (st M (j + 1)) := fun j => by
    have := st_lt hM (lt_add_one j)
    exact ⟨by change _ < (_ : ℝ) / 2; linarith, by change (_ : ℝ) / 2 < _; linarith⟩
  have hbn : ∀ j, (b j).re < 0 := fun j => by change (-1 : ℝ) < 0; norm_num
  obtain ⟨F, hF, hF0⟩ := D.exists_lift (left_convex 0) (left_open 0) hq.continuousOn (left_Q hM hp) (u0 := b 0) (hbn 0) (h.lift _ (Or.inl (ne_of_lt (hbn 0))))
  have hSc : ∀ j, IsPreconnected (strip (st M j) (st M (j + 1)) ∩ {u : ℂ | u.re < 0}) := fun j => ((strip_convex _ _).inter (left_convex 0)).isPreconnected
  have hQ' : ∀ (A : Set ℂ), ∀ u ∈ A ∩ {u : ℂ | u.re < 0}, D.qe p u ∈ D.Q := fun A u hu => left_Q hM hp u hu.2
  have key : ∀ k : ℕ, ∀ w ∈ strip (st M k) (st M (k + 1)) ∩ {u : ℂ | u.re < 0}, F w = D.act (pr a k) (f w) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [pr, act_one]
      exact lift_eq (hSc 0) (hQ' _) (hF.mono Set.inter_subset_right) ((h.onA hM 0).mono Set.inter_subset_left) ⟨hb 0, hbn 0⟩ hF0 w hw
    | succ k ih =>
      intro w hw
      have hBc : IsPreconnected (Bs M ((k : ℤ) + 1)) := ((strip_convex _ _).inter (left_convex 0)).isPreconnected
      have hk : ((k : ℤ) + 1) - 1 = k := by ring
      have l1 : st M k < st M ((k : ℤ) + 1) := st_lt hM (lt_add_one _)
      have l2 : st M ((k : ℤ) + 1) < st M ((k : ℤ) + 1 + 1) := st_lt hM (lt_add_one _)
      have hbk := hb k
      have h1 := lift_eq hBc (hQ' _) (hF.mono Set.inter_subset_right) ((h.onB hM ((k : ℤ) + 1)).act (pr a k))
        (u0 := b k) ⟨⟨by rw [hk]; exact hbk.1, hbk.2.trans l2⟩, hbn k⟩ (by
          rw [ih _ ⟨hbk, hbn k⟩]; congr 1
          exact (if_pos hbk.2).symm)
      push_cast at hw
      rw [h1 w ⟨⟨by rw [hk]; exact l1.trans hw.1.1, hw.1.2⟩, hw.2⟩, pr, act_mul]
      congr 1
      exact if_neg (not_lt.mpr hw.1.1.le)
  refine ⟨F, hF, fun w hw hr => by rw [key 0 w ⟨hw, hr⟩, pr, act_one], ?_⟩
  have h2 : D.IsLift {w | w.re < 0} (D.qe p) fun w => F (w + 2 * Real.pi * Complex.I) := hF.shift fun w hw => sh_neg hw
  have h3 := lift_eq (left_convex 0).isPreconnected (left_Q hM hp) h2 (hF.act (pr a M * D.c)) (hbn 0) (by
    have hs : b 0 + 2 * Real.pi * Complex.I ∈ strip (st M (M : ℕ)) (st M ((M : ℕ) + 1)) ∩ {u : ℂ | u.re < 0} := by
      refine ⟨⟨?_, ?_⟩, sh_neg (hbn 0)⟩
      · rw [(im_shift _).1, show ((M : ℕ) : ℤ) = 0 + M by ring, st_add hM]; linarith [(hb 0).1]
      · rw [(im_shift _).1, show ((M : ℕ) : ℤ) + 1 = 0 + 1 + M by ring, st_add hM]; linarith [(hb 0).2]
    change F (b 0 + 2 * Real.pi * Complex.I) = _
    rw [key M _ hs, h.per, act_mul]
    have := key 0 (b 0) ⟨hb 0, hbn 0⟩
    rw [pr, act_one] at this
    rw [this])
  exact fun w hw => h3 w hw

theorem exp_period (u : ℂ) : Complex.exp (u + 2 * Real.pi * Complex.I) = Complex.exp u := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- the small loop around `e^(2πij/M)` -/
theorem loop (h : D.WL M a p f) (hM : 1 ≤ M) (hp : D.Rts M p) (j : ℤ) :
    ∃ F, D.IsLift {u | u.re < Real.log (2 * Real.pi / M)} (fun u => D.qe p (⟨0, st M j⟩ + Complex.exp u)) F ∧
      (∀ u : ℂ, u.re < Real.log (2 * Real.pi / M) → -Real.pi < u.im → u.im < 0 →
        (⟨0, st M j⟩ + Complex.exp u : ℂ) ∈ strip (st M (j - 1)) (st M (j - 1 + 1)) ∧ F u = f (⟨0, st M j⟩ + Complex.exp u)) ∧
      ∀ u : ℂ, u.re < Real.log (2 * Real.pi / M) → F (u + 2 * Real.pi * Complex.I) = D.act (a j)⁻¹ (F u) := by
  set w0 : ℂ := ⟨0, st M j⟩ with hw0
  set L := Real.log (2 * Real.pi / M)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpi := Real.pi_pos
  have hρ : 0 < 2 * Real.pi / M := by positivity
  have hstep : ∀ i : ℤ, st M (i + 1) = st M i + 2 * Real.pi / M := fun i => by unfold st; push_cast; field_simp
  have hstep' : st M (j - 1) = st M j - 2 * Real.pi / M := by have := hstep (j - 1); rw [sub_add_cancel] at this; linarith
  have him : ∀ u : ℂ, (w0 + Complex.exp u).im = st M j + Real.exp u.re * Real.sin u.im := fun u => by
    rw [Complex.add_im, Complex.exp_im]
  have hre : ∀ u : ℂ, (w0 + Complex.exp u).re = Real.exp u.re * Real.cos u.im := fun u => by
    rw [Complex.add_re, Complex.exp_re, zero_add]
  have hsm : ∀ u : ℂ, u.re < L → Real.exp u.re < 2 * Real.pi / M := fun u hu => by
    rw [← Real.exp_log hρ]; exact Real.exp_lt_exp.mpr hu
  have habs : ∀ u : ℂ, u.re < L → |Real.exp u.re * Real.sin u.im| < 2 * Real.pi / M := fun u hu => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans_lt (hsm u hu)
  have hns : ∀ u : ℂ, u.re < L → ((w0 + Complex.exp u).re ≠ 0 ∨ ∀ i, (w0 + Complex.exp u).im ≠ st M i) := by
    intro u hu
    by_contra hc
    push Not at hc
    obtain ⟨h1, i, h2⟩ := hc
    have h3 := abs_lt.mp (habs u hu)
    rw [him] at h2
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have : st M i ≤ st M (j - 1) := by
          rcases eq_or_lt_of_le (Int.le_sub_one_iff.mpr h) with h' | h'
          · rw [h']
          · exact (st_lt hM h').le
        rw [hstep'] at this; linarith [h3.1]
      · exact h
      · have : st M (j + 1) ≤ st M i := by
          rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h) with h' | h'
          · rw [h']
          · exact (st_lt hM h').le
        rw [hstep] at this; linarith [h3.2]
    subst hij
    have h4 : Complex.exp u = 0 := Complex.ext (by have := h1; rw [Complex.add_re, zero_add] at this; exact this)
      (by rw [Complex.exp_im]; change _ = (0 : ℝ); linarith)
    exact Complex.exp_ne_zero _ h4
  set q : ℂ → σ → ℂ := fun u => D.qe p (w0 + Complex.exp u) with hq0
  have hq : Continuous q := (qe_diff (D := D) p).continuous.comp (continuous_const.add Complex.continuous_exp)
  have hQ : ∀ u ∈ {u : ℂ | u.re < L}, q u ∈ D.Q := fun u hu => qe_Q hM hp (hns u hu)
  let v : ℝ → ℂ := fun t => ⟨L - 1, t⟩
  have hv : ∀ t, (v t).re < L := fun t => by change L - 1 < L; linarith
  -- positions
  have pos_lo : ∀ u : ℂ, u.re < L → Real.sin u.im < 0 → (w0 + Complex.exp u) ∈ strip (st M (j - 1)) (st M (j - 1 + 1)) := fun u hu hs => by
    have h3 := abs_lt.mp (habs u hu)
    have h4 := mul_neg_of_pos_of_neg (Real.exp_pos u.re) hs
    refine ⟨?_, ?_⟩
    · rw [him, hstep']; linarith [h3.1]
    · rw [him, sub_add_cancel]; linarith
  have pos_up : ∀ u : ℂ, u.re < L → 0 < Real.sin u.im → (w0 + Complex.exp u) ∈ strip (st M j) (st M (j + 1)) := fun u hu hs => by
    have h3 := abs_lt.mp (habs u hu)
    have h4 := mul_pos (Real.exp_pos u.re) hs
    refine ⟨?_, ?_⟩
    · rw [him]; linarith
    · rw [him, hstep]; linarith [h3.2]
  have hcomp : Continuous fun u : ℂ => w0 + Complex.exp u := continuous_const.add Complex.continuous_exp
  -- the section `f` along the lower, right and upper side
  have hA : D.IsLift (strip (-Real.pi) Real.pi ∩ {u | u.re < L}) q (fun u => f (w0 + Complex.exp u)) := by
    refine ⟨fun u hu => ?_, fun u hu => h.lift _ (hns u hu.2)⟩
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := f) ?_ hcomp.continuousAt)
    rcases lt_trichotomy u.im 0 with h1 | h1 | h1
    · exact (h.an1 _ (strip_ne hM (pos_lo u hu.2 (Real.sin_neg_of_neg_of_neg_pi_lt h1 hu.1.1)))).continuousAt
    · refine (h.an2 _ ?_).continuousAt
      rw [hre, h1, Real.cos_zero, mul_one]; exact Real.exp_pos _
    · exact (h.an1 _ (strip_ne hM (pos_up u hu.2 (Real.sin_pos_of_pos_of_lt_pi h1 hu.1.2)))).continuousAt
  -- the glued section along the left side
  have hC : D.IsLift (strip (Real.pi / 2) (3 * Real.pi / 2) ∩ {u | u.re < L}) q (fun u => glu (D := D) M a f j (w0 + Complex.exp u)) := by
    refine ⟨(h.onB hM j).1.comp hcomp.continuousOn ?_, fun u hu => (h.onB hM j).2 _ ?_⟩
    all_goals
      first
      | intro u hu
      | skip
    all_goals
      have h3 := abs_lt.mp (habs u hu.2)
      refine ⟨⟨by rw [him, hstep']; linarith [h3.1], by rw [him, hstep]; linarith [h3.2]⟩, ?_⟩
      change (w0 + Complex.exp u).re < 0
      rw [hre]
      refine mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.cos_neg_of_pi_div_two_lt_of_lt hu.1.1 ?_)
      have := hu.1.2
      linarith
  have cA : IsPreconnected (strip (-Real.pi) Real.pi ∩ {u : ℂ | u.re < L}) := ((strip_convex _ _).inter (left_convex L)).isPreconnected
  have cC : IsPreconnected (strip (Real.pi / 2) (3 * Real.pi / 2) ∩ {u : ℂ | u.re < L}) := ((strip_convex _ _).inter (left_convex L)).isPreconnected
  have mA : ∀ t, -Real.pi < t → t < Real.pi → v t ∈ strip (-Real.pi) Real.pi ∩ {u : ℂ | u.re < L} := fun t h1 h2 => ⟨⟨h1, h2⟩, hv t⟩
  have mC : ∀ t, Real.pi / 2 < t → t < 3 * Real.pi / 2 → v t ∈ strip (Real.pi / 2) (3 * Real.pi / 2) ∩ {u : ℂ | u.re < L} := fun t h1 h2 => ⟨⟨h1, h2⟩, hv t⟩
  obtain ⟨F, hF, hF0⟩ := D.exists_lift (left_convex L) (left_open L) hq.continuousOn hQ (u0 := v 0) (hv 0) (hA.2 _ (mA 0 (by linarith) hpi))
  have e1 := lift_eq cA (fun u hu => hQ u hu.2) (hF.mono Set.inter_subset_right) hA (mA 0 (by linarith) hpi) hF0
  have t1 : v (3 * Real.pi / 4) ∈ strip (Real.pi / 2) (3 * Real.pi / 2) ∩ {u : ℂ | u.re < L} := mC _ (by linarith) (by linarith)
  have e2 := lift_eq cC (fun u hu => hQ u hu.2) (hF.mono Set.inter_subset_right) (hC.act (a j)⁻¹) t1 (by
    rw [e1 _ (mA _ (by linarith) (by linarith))]
    have h5 := pos_up (v (3 * Real.pi / 4)) (hv _) (Real.sin_pos_of_pos_of_lt_pi (by change 0 < 3 * Real.pi / 4; linarith) (by change 3 * Real.pi / 4 < _; linarith))
    simp only [glu]
    rw [if_neg (not_lt.mpr h5.1.le), act_inv_act])
  refine ⟨F, hF, fun u h1 h2 h3 => ⟨pos_lo u h1 (Real.sin_neg_of_neg_of_neg_pi_lt h3 h2), e1 u ⟨⟨h2, by linarith⟩, h1⟩⟩, ?_⟩
  have hsh : D.IsLift {u : ℂ | u.re < L} q (fun u => F (u + 2 * Real.pi * Complex.I)) := by
    have hm : ∀ u ∈ {u : ℂ | u.re < L}, u + 2 * Real.pi * Complex.I ∈ {u : ℂ | u.re < L} := fun u hu => by
      rw [Set.mem_ofPred_eq, (im_shift u).2]; exact hu
    refine ⟨hF.1.comp (by fun_prop) hm, fun u hu => ?_⟩
    rw [hF.2 _ (hm u hu)]
    change D.qe p (w0 + Complex.exp (u + 2 * Real.pi * Complex.I)) = _
    rw [exp_period]
  have e3 := lift_eq (left_convex L).isPreconnected hQ hsh (hF.act (a j)⁻¹) (u0 := v (-(3 * Real.pi / 4))) (hv _) (by
    have hvv : v (-(3 * Real.pi / 4)) + 2 * Real.pi * Complex.I = v (5 * Real.pi / 4) := by
      apply Complex.ext
      · rw [(im_shift _).2]
      · rw [(im_shift _).1]; change -(3 * Real.pi / 4) + 2 * Real.pi = 5 * Real.pi / 4; ring
    change F (v (-(3 * Real.pi / 4)) + 2 * Real.pi * Complex.I) = _
    have h6 := pos_lo (v (-(3 * Real.pi / 4))) (hv _) (Real.sin_neg_of_neg_of_neg_pi_lt (by change -(3 * Real.pi / 4) < 0; linarith) (by change _ < -(3 * Real.pi / 4); linarith))
    rw [hvv, e2 _ (mC _ (by linarith) (by linarith)), e1 _ (mA _ (by linarith) (by linarith)), ← hvv, exp_period]
    congr 1
    have h7 := h6.2
    rw [sub_add_cancel] at h7
    exact if_pos h7)
  exact fun u hu => e3 u hu

theorem rank_eq (h : D.WL M a p f) (hM : 1 ≤ M) (ha : D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ)
    (h0 : D.cod (pr a M * D.c) ≤ finrank ℂ (D.K p 0)) :
    D.cod (pr a M * D.c) = finrank ℂ (D.K p 0) ∧ ∀ i < M, D.cod (a ((i : ℤ) + 1)) = finrank ℂ (D.K p (Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) + 1) / M))) := by
  classical
  have hM0 : M ≠ 0 := by omega
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  let ω : ℕ → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) + 1) / M)
  have hω : ∀ i, ω i = Complex.exp (2 * Real.pi * Complex.I / M) ^ (i + 1) := fun i => by
    rw [← Complex.exp_nat_mul]; change Complex.exp _ = _; congr 1; push_cast; ring
  have hKj : ∀ i : ℕ, D.cod (a ((i : ℤ) + 1)) ≤ finrank ℂ (D.K p (ω i)) := by
    intro i
    obtain ⟨y, hy1, hy2⟩ := h.sing hM ((i : ℤ) + 1)
    have he : Complex.exp (⟨0, st M ((i : ℤ) + 1)⟩ : ℂ) = ω i := by
      congr 1
      rw [Complex.mk_eq_add_mul_I]; unfold st; push_cast; ring
    have hy1' : D.P y = p - ω i • D.e := by rw [hy1, qe, he]
    rw [D.K_finrank (y := y) hy1', cod]
    have : D.Fx y ≤ D.fixS (a ((i : ℤ) + 1)) := fun u hu => D.mem_fixS.mpr (hu _ hy2)
    have := Submodule.finrank_mono this; omega
  have hprim := Complex.isPrimitiveRoot_exp M hM0
  have hinj : Set.InjOn ω (Finset.range M : Set ℕ) := by
    intro i hi i' hi' he
    rw [Finset.coe_range, Set.mem_Iio] at hi hi'
    rw [hω, hω, _root_.pow_succ, _root_.pow_succ] at he
    exact hprim.pow_inj hi hi' (mul_right_cancel₀ (Complex.exp_ne_zero _) he)
  have h1 := D.K_sum_le p (insert 0 ((Finset.range M).image ω))
  rw [Finset.sum_insert (by simp only [Finset.mem_image, not_exists, not_and]; exact fun i _ => Complex.exp_ne_zero _), Finset.sum_image hinj] at h1
  have h2 : ∑ i ∈ Finset.range M, D.cod (a ((i : ℤ) + 1)) ≤ ∑ i ∈ Finset.range M, finrank ℂ (D.K p (ω i)) := Finset.sum_le_sum fun i _ => hKj i
  refine ⟨by omega, fun i hi => ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hKj i).mp (by omega) i (Finset.mem_range.mpr hi)

theorem mult_eq (s : σ → ℂ) (z : ℂ) : finrank ℂ (D.K s z) = (D.U s).mulVecLin.charpoly.rootMultiplicity z := by
  let φ : End ℂ (σ → ℂ) := (D.U s).mulVecLin
  have h1 : ⨆ t, φ.eigenspace t = ⊤ := D.diagonalizable s
  have h2 : φ.maxGenEigenspace z = φ.eigenspace z := by
    have hi := φ.independent_maxGenEigenspace z
    have hle : ∀ t, φ.eigenspace t ≤ φ.maxGenEigenspace t := fun t => End.eigenspace_le_maxGenEigenspace
    have h3 : φ.eigenspace z ⊔ ⨆ t, ⨆ (_ : t ≠ z), φ.eigenspace t = ⊤ := by
      rw [eq_top_iff, ← h1]
      refine iSup_le fun t => ?_
      by_cases ht : t = z
      · subst ht; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le t ht le_rfl)
    have h4 : φ.maxGenEigenspace z ⊓ ⨆ t, ⨆ (_ : t ≠ z), φ.eigenspace t = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_left _ (iSup₂_mono fun t _ => hle t)).trans (le_bot_iff.mpr (disjoint_iff.mp hi)))
    have h5 := sup_inf_assoc_of_le (⨆ t, ⨆ (_ : t ≠ z), φ.eigenspace t) (hle z)
    rw [h3, top_inf_eq, inf_comm, h4, sup_bot_eq] at h5
    exact h5
  rw [← LinearMap.finrank_maxGenEigenspace_eq φ z, h2]; rfl
end dat

section trans
variable {n : ℕ} [NeZero n] {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} [Fintype W]
variable {I : VI9LAB.Inv W} {c : W} {e : Fin n → ℂ} {D : Dat (Fin n) W} {g : W} {m : ℕ} {s : Fin n → ℂ}

theorem shift_dom {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : w ∈ Dom M) : w + 2 * Real.pi * Complex.I ∈ Dom M := by
  rcases hw with hw | hw
  · exact Dom_right (sh_pos hw)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
    refine Dom_sec (j := j + M) ?_
    rw [Sector_eq] at hj ⊢
    refine ⟨?_, ?_⟩
    · rw [(im_shift w).1, st_add hM]; linarith [hj.1]
    · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hj.2]

theorem label_clause (L : Link I c e D g) (hs : I.Rooted (m + 1) s) :
    (∀ ξ, I.IsLift c e (m + 1) s ξ →
        (∀ w ∈ Dom (m + 1), ξ (w + 2 * Real.pi * Complex.I) = (C86.cM W c⁻¹).mulVec (ξ w)) ∧
        (∀ (j : ℤ) (a : W), IsJump W (m + 1) ξ j a → IsJump W (m + 1) ξ (j + (m + 1 : ℕ)) (c⁻¹ * a * c)) ∧
        (∃ F, REM6.LiftOn I s {w | w.re < 0} Complex.exp F ∧ (∀ w ∈ Sector (m + 1) 0, w.re < 0 → F w = ξ w) ∧
          ∀ w : ℂ, w.re < 0 → F (w + 2 * Real.pi * Complex.I) = (C86.cM W (I.lab c e (m + 1) s 0)⁻¹).mulVec (F w)) ∧
        (∀ (j : ℤ) (a : W), IsJump W (m + 1) ξ j a →
          let p : ℂ → ℂ := fun u => 2 * Real.pi * Complex.I * j / (m + 1 : ℕ) + Complex.exp u
          let Ω : Set ℂ := {u | u.re < Real.log (2 * Real.pi / (m + 1 : ℕ))}
          ∃ F, REM6.LiftOn I s Ω (fun u => Complex.exp (p u)) F ∧
            (∀ u ∈ Ω, -Real.pi < u.im → u.im < 0 → p u ∈ Sector (m + 1) (j - 1) ∧ F u = ξ (p u)) ∧
            ∀ u ∈ Ω, F (u + 2 * Real.pi * Complex.I) = (C86.cM W a⁻¹).mulVec (F u))) ∧
      (refLen W (I.lab c e (m + 1) s 0) = finrank ℂ (End.eigenspace (I.U s).mulVecLin 0) ∧
        refLen W (I.lab c e (m + 1) s 0) = (I.U s).mulVecLin.charpoly.rootMultiplicity 0) ∧
      ∀ i : Fin (m + 1), let z := Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) + 1) / (m + 1 : ℕ))
        refLen W (I.lab c e (m + 1) s i.succ) = finrank ℂ (End.eigenspace (I.U s).mulVecLin z) ∧
        refLen W (I.lab c e (m + 1) s i.succ) = (I.U s).mulVecLin.charpoly.rootMultiplicity z ∧
        (¬ I.IsRoot s z → I.lab c e (m + 1) s i.succ = 1) := by
  obtain ⟨y, z, hz, hB⟩ := L.exists_y hs
  obtain ⟨l1, -⟩ := L.lab_pt hz hB
  obtain ⟨p, f, h1, h2, h3⟩ := hB
  obtain ⟨Y, a0, a1, -⟩ := lims hM1 h1 h3
  obtain rfl : p = s := by rw [← a1 0, a0, hz]
  have hcts := (D.act g).continuous_of_finiteDimensional
  have hD : D.c = c⁻¹ := L.hc
  have hP : ∀ x, I.pi x = D.P x := P_eq L.hp
  have he : D.e = eps n := e_eq L.hl
  have hl := L.lift hM1 h1
  have h0lab : (I.lab c e (m + 1) p 0)⁻¹ = g * ((rp y)⁻¹ * D.c) * g⁻¹ := by
    rw [l1]; simp only [tw, Fin.cons_zero]; group
  have hslab : ∀ i : Fin (m + 1), I.lab c e (m + 1) p i.succ = g * (y i)⁻¹ * g⁻¹ := fun i => by
    rw [l1]; simp only [tw, Fin.cons_succ]
  have hcod : ∀ x : W, refLen W x = D.cod x := refLen_cod D L.hρ
  refine ⟨fun ξ hξ => ?_, ?_⟩
  · have hu : Set.EqOn ξ (fun w => D.act g (f w)) (Dom (m + 1)) := L.lift_uniq hM1 h2 hl hξ
    have hjump : ∀ j b, IsJump W (m + 1) ξ j b ↔ b = g * D.lab hM1 y j * g⁻¹ := fun j b =>
      ⟨fun h => (L.jump hM1 h2 h1 j b).mp (jump_congr hu.symm h), fun h => jump_congr hu ((L.jump hM1 h2 h1 j b).mpr h)⟩
    refine ⟨fun w hw => ?_, fun j b hb => ?_, ?_, fun j b hb => ?_⟩
    · rw [hu hw, hu (shift_dom hM1 hw), act_eq L.hρ, ← hD]
      change D.act g (f (w + 2 * Real.pi * Complex.I)) = D.act D.c (D.act g (f w))
      rw [h1.per, ← D.act_mul, ← D.act_mul, L.hg]
    · rw [hjump] at hb ⊢
      rw [D.lab_per, hb, ← hD, show c = D.c⁻¹ by rw [hD, inv_inv]]
      have hg := L.hg
      have hg' : D.c⁻¹ * g⁻¹ = g⁻¹ * D.c⁻¹ := by rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hg]
      calc D.c * (g * D.lab hM1 y j * g⁻¹) * D.c⁻¹ = (D.c * g) * D.lab hM1 y j * (g⁻¹ * D.c⁻¹) := by group
        _ = (g * D.c) * D.lab hM1 y j * (D.c⁻¹ * g⁻¹) := by rw [hg, hg']
        _ = _ := by group
    · obtain ⟨F, f1, f2, f3⟩ := around h1 hM1 h2
      refine ⟨fun w => D.act g (F w), ⟨hcts.comp_continuousOn f1.1, fun w hw => ?_⟩, fun w hw hr => ?_, fun w hw => ?_⟩
      · rw [hP, D.P_act, f1.2 w hw, qe, he]
      · rw [hu (Dom_sec hw)]
        change D.act g (F w) = D.act g (f w)
        rw [Sector_eq] at hw
        rw [f2 w hw hr]
      · change D.act g (F (w + 2 * Real.pi * Complex.I)) = _
        rw [f3 w hw, act_eq L.hρ, h0lab, pr_lab, ← D.act_mul, ← D.act_mul]
        congr 2; group
    · intro p' Ω
      rw [hjump] at hb
      have hp' : ∀ u, p' u = ⟨0, st (m + 1) j⟩ + Complex.exp u := fun u => by
        change _ + Complex.exp u = _
        congr 1
        rw [Complex.mk_eq_add_mul_I]; unfold st; push_cast; ring
      obtain ⟨F, f1, f2, f3⟩ := loop h1 hM1 h2 j
      refine ⟨fun w => D.act g (F w), ⟨hcts.comp_continuousOn f1.1, fun u hw => ?_⟩, fun u hu' k1 k2 => ?_, fun u hu' => ?_⟩
      · rw [hP, D.P_act, f1.2 u hw]
        change p - Complex.exp (⟨0, st (m + 1) j⟩ + Complex.exp u) • D.e = _
        rw [he, ← hp']
      · obtain ⟨k3, k4⟩ := f2 u hu' k1 k2
        rw [← hp'] at k3 k4
        have k5 : p' u ∈ Sector (m + 1) (j - 1) := by rw [Sector_eq]; exact k3
        refine ⟨k5, ?_⟩
        rw [hu (Dom_sec k5)]
        change D.act g (F u) = D.act g (f (p' u))
        rw [k4]
      · change D.act g (F (u + 2 * Real.pi * Complex.I)) = _
        rw [f3 u hu', act_eq L.hρ, hb, ← D.act_mul, ← D.act_mul]
        congr 2; group
  · obtain ⟨Y, b1, b2, b3, b4⟩ := h1.left hM1
    obtain ⟨-, c2, c3⟩ := h1.len hM1 b1 b3 b4
    have hK0 : D.cod (pr (D.lab hM1 y) (m + 1) * D.c) = finrank ℂ (D.K p 0) := by
      rw [D.K_finrank (y := Y 0) (by rw [b1, zero_smul, sub_zero]), cod, c2]
    obtain ⟨r0, r1⟩ := rank_eq h1 hM1 c3 hK0.le
    have hU : I.U p = D.U p := U_eq L.hp L.hl p
    have e0 : refLen W (I.lab c e (m + 1) p 0) = finrank ℂ (D.K p 0) := by
      rw [hcod, ← D.cod_inv, h0lab, D.cod_conj, ← pr_lab D hM1 y]; exact hK0
    refine ⟨⟨by rw [hU]; exact e0, by rw [hU, e0]; exact mult_eq p 0⟩, fun i => ?_⟩
    intro z
    have ei : refLen W (I.lab c e (m + 1) p i.succ) = finrank ℂ (D.K p z) := by
      rw [hcod, hslab, D.cod_conj, ← D.lab_succ hM1 y i]; exact r1 i i.2
    refine ⟨by rw [hU]; exact ei, by rw [hU, ei]; exact mult_eq p z, fun hz' => ?_⟩
    have h5 : D.K p z = ⊥ := by
      by_contra h
      exact hz' (by rw [Inv.IsRoot, hU, Module.End.hasEigenvalue_iff]; exact h)
    rw [h5, finrank_bot, hcod] at ei
    by_contra hne
    obtain ⟨_, _, _, h6⟩ := D.step hne
    exact absurd h6 (by rw [ei]; exact Nat.not_lt_zero _)
end trans

theorem labelText : REM6.LabelText := by
  intro n _ W c m hW hc I e he s hs
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, g, L⟩ := exists_link I hW hc he
  exact label_clause L hs
end Lab
end HXREM6Aux

namespace REM6
open Finset F16 F48 VI9TRC
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
noncomputable local instance instFQa (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

/-- The unnumbered statements of Subsections 9.8 and 9.9: and `q(p) = c^(-lr) (c^l p)^r`, `x(p) = (c^l p)^(-r) τ`, `c^l p` commutes with `x(p)` and normalises `W(x(p))`. -/
def AlgebraText : Prop := ∀ Q : F18.CoxFactor,
  (∀ τ : Q.G, τ ∈ Subgroup.zpowers (RT.cox Q.chi) → (∀ i : ℤ, (T Q.chi i).image (fun t => τ * t * τ⁻¹) = T Q.chi i) →
    (∃ ε : NCA Q.chi τ →ₐ[ℚ] ℚ, (∀ x, ε x = x ⟨1, one_InP⟩) ∧
      (∀ l : List (NCA Q.chi τ), l.length = Fintype.card Q.B + 1 → (∀ x ∈ l, ε x = 0) → l.prod = 0) ∧
      ∀ x, ε x ≠ 0 → IsUnit x) ∧
    ∀ i : ℤ, (∀ O ∈ (T Q.chi i).image (RT.orb τ), br Q.chi τ (RT.pi O) * br Q.chi τ (RT.pi O) = 0) ∧
      ∃ y : NCA Q.chi τ, aa Q.chi τ i * y = 1 ∧ y * aa Q.chi τ i = 1 ∧
        y = (((T Q.chi i).image (RT.orb τ)).toList.map fun O => 1 + br Q.chi τ (RT.pi O)).prod ∧
        y = ∑ Y ∈ (T Q.chi i).powerset.filter (fun Y => ∀ t ∈ Y, τ * t * τ⁻¹ ∈ Y), br Q.chi τ (RT.pi Y)) ∧
  ∀ (k : ℕ) (j : ℤ) (r e : ℕ), Sector Q.chi.order k j r e → ∀ l : ℤ, l = k - j → ∀ τ : Q.G, τ = RT.cox Q.chi ^ (l * r + 1) →
    ∀ p : Q.G, InP Q.chi τ p →
      qp Q.chi l r p = RT.cox Q.chi ^ (-(l * r)) * (RT.cox Q.chi ^ l * p) ^ r ∧
      xp Q.chi l r p = ((RT.cox Q.chi ^ l * p) ^ r)⁻¹ * τ ∧
      Commute (RT.cox Q.chi ^ l * p) (xp Q.chi l r p) ∧
      ∀ u : Q.G, u ∈ RT.Par Q.cs (xp Q.chi l r p) ↔ (RT.cox Q.chi ^ l * p) * u * (RT.cox Q.chi ^ l * p)⁻¹ ∈ RT.Par Q.cs (xp Q.chi l r p)
end REM6

namespace HXREM6Aux
namespace Alg
open Finset F16 F48 VI9TRC
open scoped Classical

theorem two_inv {R : Type*} [Monoid R] {a y : R} (hu : IsUnit a) (k1 : y * a = 1) : a * y = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h : y = ↑u⁻¹ := by rw [← mul_one y, ← Units.mul_inv u, ← mul_assoc, k1, one_mul]
  rw [h, Units.mul_inv]

theorem comm_sub {R : Type*} [Ring R] {a b : R} (h : Commute (1 - a) (1 - b)) : Commute a b := by
  have h1 := (Commute.one_right (1 - a)).sub_right h
  rw [sub_sub_cancel] at h1
  have h3 := (Commute.one_left b).sub_left h1
  rwa [sub_sub_cancel] at h3

theorem list_inv {R ι : Type*} [Ring R] (f : ι → R) (l : List ι) (hc : ∀ x ∈ l, ∀ y ∈ l, Commute (1 - f x) (1 - f y)) (h0 : ∀ x ∈ l, f x * f x = 0) :
    (l.map fun x => 1 - f x).prod * (l.map fun x => 1 + f x).prod = 1 := by
  induction l with
  | nil => simp
  | cons O l ih =>
    have hc' : Commute (l.map fun x => 1 - f x).prod (1 + f O) := by
      refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨O', hO', rfl⟩ := List.mem_map.mp hx
      have := comm_sub (hc O' (List.mem_cons_of_mem _ hO') O List.mem_cons_self)
      exact (Commute.one_left _).sub_left ((Commute.one_right _).add_right this)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, ← mul_assoc _ (1 + _) _, hc'.eq, mul_assoc,
      ih (fun x hx y hy => hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)),
      mul_one, sub_mul, one_mul, mul_add, mul_one, h0 O List.mem_cons_self, add_zero, add_sub_cancel_right]

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {τ : W}

noncomputable def ep (χ : Bicolouring cs) (τ : W) : NCA χ τ →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap ((RT.aug (RT.Dc cs χ τ)).toLinearMap ∘ₗ PhiL)
    (by change RT.aug _ (Phi 1) = 1; rw [Phi_one, map_one])
    (by intro x y; change RT.aug _ (Phi (x * y)) = RT.aug _ (Phi x) * RT.aug _ (Phi y); rw [Phi_mul, map_mul, mul_comm])

theorem ep_apply (x : NCA χ τ) : ep χ τ x = x ⟨1, one_InP⟩ := by
  change (Phi x).co 1 = _
  rw [Phi_co, dif_pos one_InP]

/-- a product of `m` elements of the kernel has no coefficient at an element of length `< m` -/
theorem low (l : List (NCA χ τ)) (h : ∀ x ∈ l, ep χ τ x = 0) : ∀ v, reflLength cs v.1 < l.length → l.prod v = 0 := by
  induction l with
  | nil => intro v hv; exact absurd hv (Nat.not_lt_zero _)
  | cons a l ih =>
    intro v hv
    rw [List.prod_cons]
    change ∑ p : {p : W // InP χ τ p}, ∑ q : {q : W // InP χ τ q}, (if p.1 * q.1 = v.1 ∧ reflLength cs (p.1 * q.1) = reflLength cs p.1 + reflLength cs q.1 then a p * l.prod q else 0) = (0 : ℚ)
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hc
    · by_cases hp : reflLength cs p.1 = 0
      · have h1 : p.1 = 1 := (RT.Dc cs χ τ).l_zero _ hp
        have h2 : a p = 0 := by
          rw [← h a List.mem_cons_self, ep_apply]; congr 1; exact Subtype.ext h1
        rw [h2, zero_mul]
      · rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) q, mul_zero]
        have h3 := hc.2
        rw [hc.1] at h3
        rw [List.length_cons] at hv
        omega
    · rfl

theorem len_le {p : W} (hp : InP χ τ p) : reflLength cs p ≤ Fintype.card B := by
  have h1 : reflLength cs p + reflLength cs (p⁻¹ * RT.cox χ) = reflLength cs (RT.cox χ) := (F48.RlApi.absLe_iff cs _ _).mp hp.1
  have h2 : reflLength cs (RT.cox χ) = Fintype.card B := F48.Ncc.reflLength_cox cs χ
  omega

theorem nil (l : List (NCA χ τ)) (hl : l.length = Fintype.card B + 1) (h : ∀ x ∈ l, ep χ τ x = 0) : l.prod = 0 :=
  funext fun v => low l h v (by rw [hl]; exact Nat.lt_succ_of_le (len_le v.2))

theorem unit (x : NCA χ τ) (hx : ep χ τ x ≠ 0) : IsUnit x := by
  refine Conj86.isUnit_of_aug (ep χ τ) (fun y hy => ⟨Fintype.card B + 1, ?_⟩) x hx
  rw [← List.prod_replicate]
  exact nil _ List.length_replicate fun z hz => by rw [List.eq_of_mem_replicate hz]; exact hy

theorem sq_zero (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hτ : ∀ i : ℤ, (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i) (i : ℤ)
    (O : Finset W) (hO : O ∈ (T χ i).image (RT.orb τ)) : br χ τ (RT.pi O) * br χ τ (RT.pi O) = 0 := by
  have hst := stab_T hτ i
  obtain ⟨m, hm⟩ := exists_nat (χ := χ) (by omega) i
  have hS : RT.IsSlice (RT.Dc cs χ τ) τ (T χ i) := by rw [T_ts hm]; exact RT.isSlice hL h2 τ m
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hO
  have a1 : RT.orb τ t ∈ RT.Ss τ (T χ i) := mem_filter.mpr ⟨mem_powerset.mpr (RT.orb_sub hst ht), RT.orb_stab t⟩
  apply Phi_inj
  rw [Phi_mul, Phi_br, RT.slice_mul hS a1 a1, if_neg, Phi_zero]
  rw [Finset.disjoint_self_iff_empty]
  exact Finset.ne_empty_of_mem (RT.self_mem_orb t)

theorem inv_a (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hτ : ∀ i : ℤ, (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i) (i : ℤ) :
    ∃ y : NCA χ τ, aa χ τ i * y = 1 ∧ y * aa χ τ i = 1 ∧
        y = (((T χ i).image (RT.orb τ)).toList.map fun O => 1 + br χ τ (RT.pi O)).prod ∧
        y = ∑ Y ∈ (T χ i).powerset.filter (fun Y => ∀ t ∈ Y, τ * t * τ⁻¹ ∈ Y), br χ τ (RT.pi Y) := by
  obtain ⟨n, hn⟩ := exists_nat (χ := χ) (by omega) i
  have hS : RT.IsSlice (RT.Dc cs χ τ) τ (T χ i) := by rw [T_ts hn]; exact RT.isSlice hL h2 τ n
  set y : NCA χ τ := ∑ Y ∈ (T χ i).powerset.filter (fun Y => ∀ t ∈ Y, τ * t * τ⁻¹ ∈ Y), br χ τ (RT.pi Y) with hy
  have hP : Phi y = RT.Ds (RT.Dc cs χ τ) τ (T χ i) := by
    rw [hy, Phi_sum]
    exact Finset.sum_congr (by unfold RT.Ss RT.Stab; congr!) fun Y _ => Phi_br _
  have k1 : y * aa χ τ i = 1 := Phi_inj (by rw [Phi_mul, hP, Phi_aa hL h2 hτ, RT.As_Ds hS, Phi_one])
  have hu : IsUnit (aa χ τ i) := unit _ (by
    change RT.aug _ (Phi (aa χ τ i)) ≠ 0
    rw [Phi_aa hL h2 hτ, RT.aug_As hS]; exact one_ne_zero)
  have k2 : aa χ τ i * y = 1 := two_inv hu k1
  refine ⟨y, k2, k1, ?_, rfl⟩
  have h5 : aa χ τ i * (((T χ i).image (RT.orb τ)).toList.map fun O => 1 + br χ τ (RT.pi O)).prod = 1 :=
    list_inv (fun O => br χ τ (RT.pi O)) _ (fun O hO O' hO' => factors_comm hL h2 hτ i O O' (mem_toList.mp hO) (mem_toList.mp hO'))
      fun O hO => sq_zero hL h2 hτ i O (mem_toList.mp hO)
  calc y = y * (aa χ τ i * (((T χ i).image (RT.orb τ)).toList.map fun O => 1 + br χ τ (RT.pi O)).prod) := by rw [h5, mul_one]
    _ = _ := by rw [← mul_assoc, k1, one_mul]

/-- `q(p) = c^(-lr) (c^l p)^r` -/
theorem qp_eq (l : ℤ) (r : ℕ) (p : W) : qp χ l r p = RT.cox χ ^ (-(l * r)) * (RT.cox χ ^ l * p) ^ r := by
  have hit : ∀ m : ℕ, (al χ l)^[m] p = RT.cox χ ^ (-(l * m)) * p * RT.cox χ ^ (l * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, al]
      have e1 : RT.cox χ ^ (-(l * ((m + 1 : ℕ) : ℤ))) = RT.cox χ ^ (-l) * RT.cox χ ^ (-(l * m)) := by rw [← zpow_add]; congr 1; push_cast; ring
      have e2 : RT.cox χ ^ (l * ((m + 1 : ℕ) : ℤ)) = RT.cox χ ^ (l * m) * RT.cox χ ^ l := by rw [← zpow_add]; congr 1; push_cast; ring
      rw [e1, e2]; simp only [mul_assoc]
  unfold qp
  induction r with
  | zero => simp [desc]
  | succ r ih =>
    rw [desc, ih, hit, pow_succ']
    have e1 : RT.cox χ ^ (l * (r : ℤ)) * (RT.cox χ ^ (-(l * (r : ℤ))) * (RT.cox χ ^ l * p) ^ r) = (RT.cox χ ^ l * p) ^ r := by
      rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    have e2 : RT.cox χ ^ (-(l * ((r + 1 : ℕ) : ℤ))) * RT.cox χ ^ l = RT.cox χ ^ (-(l * r)) := by rw [← zpow_add]; congr 1; push_cast; ring
    rw [mul_assoc, e1, ← mul_assoc _ (RT.cox χ ^ l * p), ← mul_assoc (RT.cox χ ^ (-(l * ((r + 1 : ℕ) : ℤ)))), e2]

theorem xp_eq (l : ℤ) (r : ℕ) (hτ : τ = RT.cox χ ^ (l * r + 1)) (p : W) : xp χ l r p = ((RT.cox χ ^ l * p) ^ r)⁻¹ * τ := by
  rw [xp, qp_eq, hτ, _root_.mul_inv_rev, ← zpow_neg, neg_neg, zpow_add, zpow_one, mul_assoc]

theorem comm_x (l : ℤ) (r : ℕ) (hτ : τ = RT.cox χ ^ (l * r + 1)) {p : W} (hp : p * τ = τ * p) : Commute (RT.cox χ ^ l * p) (xp χ l r p) := by
  rw [xp_eq l r hτ]
  refine ((Commute.refl _).pow_right r).inv_right.mul_right ?_
  refine Commute.mul_left ?_ hp
  rw [hτ]; exact ((Commute.refl _).zpow_left _).zpow_right _
end Gen

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
noncomputable local instance instFQa (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

theorem algebraText : REM6.AlgebraText := by
  intro Q
  have hL := RT.lvQ Q
  have h2 : 2 ≤ Q.chi.order := F59.Orb.order_ge_two Q
  refine ⟨fun τ _ hτ => ⟨⟨ep _ τ, ep_apply, fun l hl h => nil l hl h, unit⟩, fun i => ⟨sq_zero hL h2 hτ i, inv_a hL h2 hτ i⟩⟩, ?_⟩
  intro k j r e S l hl τ hτ p hp
  have hc := comm_x l r hτ hp.2
  refine ⟨qp_eq l r p, xp_eq l r hτ p, hc, fun u => ?_⟩
  have h := RT.Par_conj Q.cs (RT.cox Q.chi ^ l * p) (xp Q.chi l r p) u
  rwa [show RT.cox Q.chi ^ l * p * xp Q.chi l r p * (RT.cox Q.chi ^ l * p)⁻¹ = xp Q.chi l r p by rw [hc.eq, mul_inv_cancel_right]] at h
end Alg
end HXREM6Aux

namespace REM6
open MvPolynomial Module Matrix Topology Filter

/-- The derivative `B'_v` of the matrix `B` along the tangent vector `v`, at `q`. -/
noncomputable def dB {r : ℕ} (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ)) (q v : Fin (r + 1) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i j => ∑ k, v k * eval q (pderiv k (B i j))

/-- The unnumbered paragraph "Local invariants" before Lemma 9.12 and its display, at a point `y` of `V_ℂ`: `V a` are the irreducible parts of `W_y`,
`f a l` the basic invariants of `W_α` on `V_α` with the degrees `e a l`; `B(df, dg)∘π = (grad f, grad g)`. -/
def LinearText : Prop :=
  ∀ (r : ℕ) (W : Subgroup (VI9KAP.EV (r + 1) ≃ₗᵢ[ℝ] VI9KAP.EV (r + 1))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c →
    ∀ (p : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ) (d : Fin (r + 1) → ℕ) (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ)),
      VI9KAP.IsBasic W p d → VI9KAP.IsGram p B →
    (∀ (y : Fin (r + 1) → ℂ) (k : ℕ) (V : Fin k → Submodule ℝ (VI9KAP.EV (r + 1))) (m : Fin k → ℕ) (f : ∀ a, Fin (m a + 1) → MvPolynomial (Fin (r + 1)) ℂ)
      (e : ∀ a, Fin (m a + 1) → ℕ), VI9KAP.IsDecomp (VI9KAP.stab W y) V → (∀ a, VI9KAP.IsLocalBasic (VI9KAP.stab W y) (V a) (f a) (e a)) →
      -- local coordinates
      (∀ (s : ℕ) (q : Fin s → MvPolynomial (Fin (r + 1)) ℂ), s + ∑ a, (m a + 1) = r + 1 → (∀ j, (q j).IsHomogeneous 1) → LinearIndependent ℂ q →
        (∀ g ∈ VI9KAP.stab W y, ∀ x j, eval (VI9KAP.gx g x) (q j) = eval x (q j)) →
        (∃ G : Fin s → (Fin (r + 1) → ℂ) → ℂ, ∀ j, VI9KAP.IsDescent p y (q j) (G j)) ∧
        ∀ (G : Fin s → (Fin (r + 1) → ℂ) → ℂ) (F : ∀ a, Fin (m a + 1) → (Fin (r + 1) → ℂ) → ℂ), (∀ j, VI9KAP.IsDescent p y (q j) (G j)) →
          (∀ a l, VI9KAP.IsDescent p y (f a l) (F a l)) →
          ∃ Φ : OpenPartialHomeomorph (Fin (r + 1) → ℂ) (Fin s ⊕ (Σ a, Fin (m a + 1)) → ℂ), VI9KAP.piMap p y ∈ Φ.source ∧
            (∀ x, Φ x = Sum.elim (fun j => G j x) fun i => F i.1 i.2 x) ∧ AnalyticAt ℂ Φ (VI9KAP.piMap p y) ∧ AnalyticAt ℂ Φ.symm (Φ (VI9KAP.piMap p y))) ∧
      -- different parts
      (∀ a b, a ≠ b → ∀ l t x, VI9KAP.grad (f a l) x ⬝ᵥ VI9KAP.grad (f b t) x = 0) ∧
      -- Euler's formula
      (∀ a t x, VI9KAP.grad (f a 0) x ⬝ᵥ VI9KAP.grad (f a t) x = e a t * eval x (f a t)) ∧
      -- one part: the polynomial `u` of `B(df_l, df_t)` in the coordinates, its degree and its linear part
      ∀ a l t, ∃ u : MvPolynomial (Fin (m a + 1)) ℂ, (∀ x, VI9KAP.grad (f a l) x ⬝ᵥ VI9KAP.grad (f a t) x = eval x (aeval (f a) u)) ∧
        (∀ u' : MvPolynomial (Fin (m a + 1)) ℂ, (∀ x, VI9KAP.grad (f a l) x ⬝ᵥ VI9KAP.grad (f a t) x = eval x (aeval (f a) u')) → u' = u) ∧
        u.IsWeightedHomogeneous (e a) (e a l + e a t - 2) ∧
        (l ≠ 0 → ∀ j, u.coeff (Finsupp.single j 1) ≠ 0 → e a t < e a j) ∧
        (l ≠ 0 → t = Fin.last (m a) → ∀ j, u.coeff (Finsupp.single j 1) = 0)) ∧
    -- the derivative of `B(a, b)` for `a, b ∈ K`
    (∀ q v (a b : ℂ → Fin (r + 1) → ℂ), DifferentiableAt ℂ a 0 → DifferentiableAt ℂ b 0 → VI9KAP.Bat B q *ᵥ a 0 = 0 → VI9KAP.Bat B q *ᵥ b 0 = 0 →
      HasDerivAt (fun t : ℂ => a t ⬝ᵥ (VI9KAP.Bat B (q + t • v) *ᵥ b t)) (a 0 ⬝ᵥ (dB B q v *ᵥ b 0)) 0) ∧
    ∀ q, dB B q VI9KAP.eps = VI9KAP.etaAt B q
end REM6

namespace HXREM6Aux
namespace Lin
open MvPolynomial Module Matrix Topology Filter VI9KAP

theorem deriv_poly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (q v : Fin n → ℂ) :
    HasDerivAt (fun t : ℂ => eval (q + t • v) P) (∑ k, v k * eval q (pderiv k P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add f g hf hg =>
    have := hf.add hg
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact this
  | mul_X f i hf =>
    have h1 : HasDerivAt (fun t : ℂ => (q + t • v) i) (v i) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (q i)
      simpa [one_mul] using this
    have h2 := hf.mul h1
    have e1 : (∑ k, v k * eval q (pderiv k (f * X i))) = (∑ k, v k * eval q (pderiv k f)) * (q + (0 : ℂ) • v) i + eval (q + (0 : ℂ) • v) f * v i := by
      classical
      have : ∀ k, v k * eval q (pderiv k (f * X i)) = v k * eval q (pderiv k f) * q i + if k = i then eval q f * v i else 0 := fun k => by
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X]
        by_cases hk : k = i
        · subst hk; simp; ring
        · rw [if_neg hk]; simp [Pi.single_apply, Ne.symm hk]; ring
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    rw [e1]
    simp only [map_mul, eval_X]
    exact h2

theorem dB_eps {r : ℕ} (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ)) (q : Fin (r + 1) → ℂ) : REM6.dB B q eps = etaAt B q := by
  ext i j
  simp [REM6.dB, eps, etaAt, Pi.single_apply]

section one
variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))} [Fintype W] {D : NCL.Dat (Fin (r + 1)) W} {y : Fin (r + 1) → ℂ}
variable {p : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ} {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ)}

theorem Bat_symm (hp : D.p = p) (hB : IsGram p B) (s : Fin (r + 1) → ℂ) : (Bat B s)ᵀ = Bat B s := by
  obtain ⟨x, hx⟩ := D.P_surj s
  have h : piMap p x = s := by rw [← hx, P_eq D hp]
  ext i j
  change eval s (B j i) = eval s (B i j)
  rw [← h, hB, hB, dotProduct_comm]

theorem deriv_B (hp : D.p = p) (hB : IsGram p B) (q v : Fin (r + 1) → ℂ) (a b : ℂ → Fin (r + 1) → ℂ) (ha : DifferentiableAt ℂ a 0) (hb : DifferentiableAt ℂ b 0)
    (h1 : Bat B q *ᵥ a 0 = 0) (h2 : Bat B q *ᵥ b 0 = 0) :
    HasDerivAt (fun t : ℂ => a t ⬝ᵥ (Bat B (q + t • v) *ᵥ b t)) (a 0 ⬝ᵥ (REM6.dB B q v *ᵥ b 0)) 0 := by
  have ha' := hasDerivAt_pi.mp ha.hasDerivAt
  have hb' := hasDerivAt_pi.mp hb.hasDerivAt
  have hm : HasDerivAt (fun t : ℂ => ∑ i, a t i * ∑ j, eval (q + t • v) (B i j) * b t j)
      (∑ i, (deriv a 0 i * ∑ j, eval (q + (0 : ℂ) • v) (B i j) * b 0 j +
        a 0 i * ∑ j, ((∑ k, v k * eval q (pderiv k (B i j))) * b 0 j + eval (q + (0 : ℂ) • v) (B i j) * deriv b 0 j))) 0 := by
    refine HasDerivAt.fun_sum fun i _ => (ha' i).mul (HasDerivAt.fun_sum fun j _ => (deriv_poly (B i j) q v).mul (hb' j))
  have e1 : (∑ i, (deriv a 0 i * ∑ j, eval (q + (0 : ℂ) • v) (B i j) * b 0 j +
        a 0 i * ∑ j, ((∑ k, v k * eval q (pderiv k (B i j))) * b 0 j + eval (q + (0 : ℂ) • v) (B i j) * deriv b 0 j))) =
      deriv a 0 ⬝ᵥ (Bat B q *ᵥ b 0) + (a 0 ⬝ᵥ (REM6.dB B q v *ᵥ b 0) + a 0 ⬝ᵥ (Bat B q *ᵥ deriv b 0)) := by
    rw [zero_smul, add_zero]
    simp only [Finset.sum_add_distrib, mul_add]; rfl
  rw [e1, h2, dotProduct_zero, zero_add, dotProduct_mulVec _ (Bat B q), ← mulVec_transpose, Bat_symm hp hB, h1, zero_dotProduct, add_zero] at hm
  exact hm

variable {k : ℕ} {V : Fin k → Submodule ℝ (EV (r + 1))} {m : Fin k → ℕ} {f : ∀ a, Fin (m a + 1) → MvPolynomial (Fin (r + 1)) ℂ}
  {d : ∀ a, Fin (m a + 1) → ℕ}
variable (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) (hb : ∀ a, IsLocalBasic (stab W y) (V a) (f a) (d a))
include hρ hV hb

theorem ne_part {a b : Fin k} (h : b ≠ a) (l : Fin (m b + 1)) (t : Fin (m a + 1)) (x : Fin (r + 1) → ℂ) : grad (f b l) x ⬝ᵥ grad (f a t) x = 0 := by
  change NCL.Dat.grad (f b l) x ⬝ᵥ NCL.Dat.grad (f a t) x = 0
  rw [← ((spl_V (D := D) hρ (hV.stable b)).grad_block (f_blk hρ hV hb b l) x).2.1,
      ← ((spl_V (D := D) hρ (hV.stable a)).grad_block (f_blk hρ hV hb a t) x).2.1, dotProduct_mulVec, ← mulVec_transpose, qm_symm, mulVec_mulVec,
      qm_orth (hV.orth a b (Ne.symm h)), zero_mulVec, zero_dotProduct]

theorem euler (a : Fin k) (t : Fin (m a + 1)) (x : Fin (r + 1) → ℂ) : grad (f a 0) x ⬝ᵥ grad (f a t) x = d a t * eval x (f a t) := by
  change NCL.Dat.grad (f a 0) x ⬝ᵥ NCL.Dat.grad (f a t) x = _
  have h0 : f a 0 = NCL.sub (qm (V a)) (D.p D.one) := NCL.pext fun x => by
    rw [(hb a).quad, NCL.eval_sub, D.p_one, comp_eq]
  rw [h0, NCL.Dat.grad_sub, D.grad_one, qm_symm, mulVec_mulVec, qm_idem, ← NCL.Dat.euler_eval ((hb a).hom t)]
  conv_rhs => rw [← ((spl_V (D := D) hρ (hV.stable a)).grad_block (f_blk hρ hV hb a t) x).2.1]
  rw [dotProduct_mulVec, ← mulVec_transpose, qm_symm]

theorem lin_part (a : Fin k) (l t : Fin (m a + 1)) : ∃ u : MvPolynomial (Fin (m a + 1)) ℂ, (∀ x, grad (f a l) x ⬝ᵥ grad (f a t) x = eval x (aeval (f a) u)) ∧
    (∀ u' : MvPolynomial (Fin (m a + 1)) ℂ, (∀ x, grad (f a l) x ⬝ᵥ grad (f a t) x = eval x (aeval (f a) u')) → u' = u) ∧
    u.IsWeightedHomogeneous (d a) (d a l + d a t - 2) ∧
    (l ≠ 0 → ∀ j, u.coeff (Finsupp.single j 1) ≠ 0 → d a t < d a j) ∧
    (l ≠ 0 → t = Fin.last (m a) → ∀ j, u.coeff (Finsupp.single j 1) = 0) := by
  classical
  have hq := spl_V (D := D) hρ (hV.stable a)
  have h1 : D.Inv y (NCL.dg (f a l) (f a t)) := (f_inv hρ hV hb a l).dg (f_inv hρ hV hb a t)
  have h2 := hq.dg_block (f_blk hρ hV hb a l) (f_blk hρ hV hb a t)
  obtain ⟨u, hu⟩ := (hb a).gen (NCL.dg (f a l) (f a t)) (fun x => by
      rw [comp_eq, ← NCL.eval_sub, h2]) fun g hg x => by
      rw [← act_eq D hρ ⟨g, hg.1.1⟩]; exact h1 _ ((mem_stab hρ _).mpr hg.1) x
  have g1 := deg_ge (hb a) l
  have g2 := deg_ge (hb a) t
  have h3 : (NCL.dg (f a l) (f a t)).IsHomogeneous (d a l + d a t - 2) := by
    rw [show d a l + d a t - 2 = d a l - 1 + (d a t - 1) by omega]
    exact IsHomogeneous.sum _ _ _ fun s _ => ((hb a).hom l).pderiv.mul ((hb a).hom t).pderiv
  set N := d a l + d a t - 2 with hN
  have hinj := algebraicIndependent_iff_injective_aeval.mp (hb a).alg
  have hw : weightedHomogeneousComponent (d a) N u = u := by
    apply hinj
    have q1 := weightedHomogeneousComponent_finsupp (w := d a) u
    have q2 := sum_weightedHomogeneousComponent (d a) u
    rw [finsum_eq_sum _ q1] at q2
    have q4 : homogeneousComponent N (aeval (f a) u) = aeval (f a) u := by rw [homogeneousComponent_of_mem (hu ▸ h3), if_pos rfl]
    rw [← q4]
    conv_rhs => rw [← q2, map_sum, map_sum]
    have q5 : ∀ i, homogeneousComponent N (aeval (f a) (weightedHomogeneousComponent (d a) i u)) = if N = i then aeval (f a) (weightedHomogeneousComponent (d a) N u) else 0 := fun i => by
      rw [homogeneousComponent_of_mem (NCL.Chev.RAct.wh_aeval (hb a).hom (weightedHomogeneousComponent_isWeightedHomogeneous i u))]
      split_ifs with h
      · rw [h]
      · rfl
    simp only [q5, Finset.sum_ite_eq]
    split_ifs with h6
    · rfl
    · have h7 : weightedHomogeneousComponent (d a) N u = 0 := by
        by_contra h8; exact h6 ((Set.Finite.mem_toFinset _).mpr h8)
      rw [h7, map_zero]
  have hwh : u.IsWeightedHomogeneous (d a) N := by rw [← hw]; exact weightedHomogeneousComponent_isWeightedHomogeneous N u
  have hco : ∀ j, u.coeff (Finsupp.single j 1) ≠ 0 → d a j = N := fun j hj => by
    have := hwh hj
    rwa [Finsupp.weight_single, one_smul] at this
  have hev : ∀ x, grad (f a l) x ⬝ᵥ grad (f a t) x = eval x (aeval (f a) u) := fun x => by rw [← hu, NCL.eval_dg]; rfl
  refine ⟨u, hev, fun u' h' => hinj (NCL.pext fun x => by rw [← h' x, hev]), hwh, fun hl j hj => ?_, fun hl ht j => ?_⟩
  · have := hco j hj; have := (hb a).lt l hl; omega
  · by_contra hj
    have := hco j hj; have := (hb a).lt l hl; have := (hb a).mono (Fin.le_last j); rw [ht] at hN; omega

/-- the covectors of the coordinates are independent -/
theorem coord_indep {s : ℕ} {q : Fin s → MvPolynomial (Fin (r + 1)) ℂ} (hq1 : ∀ j, (q j).IsHomogeneous 1) (hqi : LinearIndependent ℂ q) (hqw : ∀ j, D.Inv y (q j)) :
    LinearIndependent ℂ (Sum.elim (fun j => D.lin y (q j)) fun i : (Σ a, Fin (m a + 1)) => D.lin y (f i.1 i.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  have h1 : ∑ j, g (Sum.inl j) • NCL.Dat.grad (q j) 0 = 0 := by
    have h2 := congrArg (fun v => (D.J y)ᵀ *ᵥ v) hg
    beta_reduce at h2
    rw [mulVec_add, mulVec_sum, mulVec_sum, mulVec_zero] at h2
    simp only [mulVec_smul, NCL.Dat.lin_grad (hqw _), lin_ker hρ hV hb, smul_zero, Finset.sum_const_zero, add_zero] at h2
    exact h2
  have h3 : ∑ j, g (Sum.inl j) • q j = 0 := by
    choose a ha using fun j => NCL.lin_form (hq1 j)
    have h4 : ∀ j i, NCL.Dat.grad (q j) 0 i = a j i := fun j i => by
      classical
      change eval 0 (pderiv i (q j)) = _
      rw [ha j, map_sum, map_sum, Finset.sum_eq_single i]
      · rw [Derivation.leibniz, pderiv_X_self]; simp
      · intro i' _ h; rw [Derivation.leibniz, pderiv_X_of_ne h]; simp
      · simp
    have h5 : ∀ i, ∑ j, g (Sum.inl j) * a j i = 0 := fun i => by
      have := congrFun h1 i
      rw [Finset.sum_apply] at this
      simpa [h4] using this
    calc ∑ j, g (Sum.inl j) • q j = ∑ i, C (∑ j, g (Sum.inl j) * a j i) * X i := by
          simp only [map_sum, Finset.sum_mul, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [ha j]
          rw [smul_eq_C_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [h5]
  have h6 := Fintype.linearIndependent_iff.mp hqi _ h3
  simp only [h6, zero_smul, Finset.sum_const_zero, zero_add] at hg
  have h7 := Fintype.linearIndependent_iff.mp (lin_indep hρ hV hb) _ hg
  rintro (j | i)
  · exact h6 j
  · exact h7 i

theorem chart (hp : D.p = p) {s : ℕ} (hs : s + ∑ a, (m a + 1) = r + 1) {q : Fin s → MvPolynomial (Fin (r + 1)) ℂ} (hq1 : ∀ j, (q j).IsHomogeneous 1)
    (hqi : LinearIndependent ℂ q) (hqw : ∀ j, D.Inv y (q j)) (G : Fin s → (Fin (r + 1) → ℂ) → ℂ) (F : ∀ a, Fin (m a + 1) → (Fin (r + 1) → ℂ) → ℂ)
    (hG : ∀ j, IsDescent p y (q j) (G j)) (hF : ∀ a l, IsDescent p y (f a l) (F a l)) :
    ∃ Φ : OpenPartialHomeomorph (Fin (r + 1) → ℂ) (Fin s ⊕ (Σ a, Fin (m a + 1)) → ℂ), piMap p y ∈ Φ.source ∧
      (∀ x, Φ x = Sum.elim (fun j => G j x) fun i => F i.1 i.2 x) ∧ AnalyticAt ℂ Φ (piMap p y) ∧ AnalyticAt ℂ Φ.symm (Φ (piMap p y)) := by
  set Q := piMap p y
  let Ψ : (Fin (r + 1) → ℂ) → (Fin s ⊕ (Σ a, Fin (m a + 1)) → ℂ) := fun x => Sum.elim (fun j => G j x) fun i => F i.1 i.2 x
  have hcard : Fintype.card (Fin s ⊕ (Σ a, Fin (m a + 1))) = r + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]; simpa using hs
  have hcomp : ∀ i, AnalyticAt ℂ (fun x => Ψ x i) Q := by
    rintro (j | i)
    · exact (hG j).an
    · exact (hF i.1 i.2).an
  have hΨ : AnalyticAt ℂ Ψ Q := AnalyticAt.pi hcomp
  let L := fderiv ℂ Ψ Q
  have hL : ∀ v i, L v i = (Sum.elim (fun j => D.lin y (q j)) (fun i : (Σ a, Fin (m a + 1)) => D.lin y (f i.1 i.2)) i) ⬝ᵥ v := by
    intro v i
    have h1 : L v i = fderiv ℂ (fun x => Ψ x i) Q v := by
      have := fderiv_apply hΨ.differentiableAt i
      change (fderiv ℂ Ψ Q v) i = _
      rw [this]; rfl
    have h2 : ∀ (H : (Fin (r + 1) → ℂ) → ℂ), fderiv ℂ H Q v = dAt H Q ⬝ᵥ v := fun H => by
      classical
      conv_lhs => rw [show v = ∑ j, v j • (Pi.single j (1 : ℂ) : Fin (r + 1) → ℂ) from by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [h1]
    rcases i with j | i
    · exact (h2 (G j)).trans (by rw [dAt_eq_lin D hp (hqw j) (hG j)]; rfl)
    · exact (h2 (F i.1 i.2)).trans (by rw [dAt_eq_lin D hp (f_inv hρ hV hb i.1 i.2) (hF i.1 i.2)]; rfl)
  have hind := coord_indep hρ hV hb hq1 hqi hqw
  have hsp := hind.span_eq_top_of_card_eq_finrank' (by rw [hcard]; simp)
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h3 : ∀ w : Fin (r + 1) → ℂ, w ⬝ᵥ v = 0 := fun w => by
      have hw : w ∈ (⊤ : Submodule ℂ (Fin (r + 1) → ℂ)) := trivial
      rw [← hsp] at hw
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ v = 0) ?_ (zero_dotProduct _) (fun u u' _ _ h h' => by rw [add_dotProduct, h, h', add_zero])
        (fun c u _ h => by rw [smul_dotProduct, h, smul_zero]) hw
      rintro _ ⟨i, rfl⟩
      rw [← hL]; exact congrFun hv i
    exact dotProduct_eq_zero v fun w => by rw [dotProduct_comm]; exact h3 w
  let E : (Fin (r + 1) → ℂ) ≃L[ℂ] (Fin s ⊕ (Σ a, Fin (m a + 1)) → ℂ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hinj (by simp only [finrank_fintype_fun_eq_card, hcard, Fintype.card_fin])).toContinuousLinearEquiv
  have hE : (E : (Fin (r + 1) → ℂ) →L[ℂ] _) = L := ContinuousLinearMap.ext fun v => rfl
  have hst : HasStrictFDerivAt Ψ (E : (Fin (r + 1) → ℂ) →L[ℂ] _) Q := by rw [hE]; exact hΨ.hasStrictFDerivAt
  let Φ := hst.toOpenPartialHomeomorph Ψ
  have hΦ : (Φ : _ → _) = Ψ := hst.toOpenPartialHomeomorph_coe
  have hmem : Q ∈ Φ.source := hst.mem_toOpenPartialHomeomorph_source
  refine ⟨Φ, hmem, fun x => by rw [hΦ], by rw [hΦ]; exact hΨ, ?_⟩
  refine Φ.analyticAt_symm' (i := E) hmem (by rw [hΦ]; exact hΨ) ?_
  rw [hΦ, hE]
end one

theorem linearText : REM6.LinearText := by
  intro r W c hW hc p d B h hB
  haveI := hW.fin
  haveI := Fintype.ofFinite W
  obtain ⟨D, hρ, hp, -⟩ := exists_dat hW hc h
  refine ⟨fun y k V m f e hV hb => ⟨fun s q hs hq1 hqi hqw => ?_, fun a b hab l t x => ne_part hρ hV hb hab l t x, euler hρ hV hb, lin_part hρ hV hb⟩,
    deriv_B hp hB, dB_eps B⟩
  have hi : ∀ j, D.Inv y (q j) := fun j w hw x => by
    rw [act_eq D hρ]; exact hqw _ ((mem_stab hρ w).mp hw) x j
  refine ⟨?_, chart hρ hV hb hp hs hq1 hqi hi⟩
  choose G hG using fun j => exists_descent hW hc hρ y (hi j)
  exact ⟨G, fun j => hp ▸ hG j⟩
end Lin
end HXREM6Aux

namespace REM6
open F1 F16 F18 P6V Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

def UNIT_REM6 : Prop :=
  -- (A) for every finite irreducible Coxeter system `(W, S)` with a bipartite colouring `χ`
  (∀ (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : Bicolouring cs), IsIrreducible M →
    (LabelVectors χ ∧ MapFormulas χ ∧ Columns χ ∧ TerminalVectors χ) ∧
    (AtMostOne χ ∧ BetaColumn χ ∧ (2 ≤ Fintype.card B → NotJoined χ) ∧ FoldsIffPartners χ ∧ GramCoordinates χ) ∧
    (Singletons cs χ ∧ LinkSection χ ∧ Window χ ∧ Arrows χ) ∧
    (BruhatWeights cs ∧ AbsoluteOrder cs χ ∧ ConjMult cs ∧ OrderControl cs)) ∧
  -- (B) the same groups, as the packages `Q` of the library: the group `⟨R, S⟩`, the traces, and the exchange of the colours
  (∀ Q : CoxFactor, Dihedral Q ∧ GroupCharacter Q ∧ (2 ≤ Fintype.card Q.B → Determined Q) ∧ SignCharacter Q ∧ ColourExchange Q ∧ FixedFaceSum Q) ∧
  -- (C) the examples that name a group: `A₂`, `A₃`, the columns `I₂(5)`, `I₂(7)`, `B₃` and `D₄` of Table 2, and the tables for `H₃` and `H₄` in Appendix A
  (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs),
    (χ.colour 0 = false → χ.colour 1 = true → ExampleA2 cs χ ∧ ExampleRho cs χ) ∧ FixedFacesA2 cs χ) ∧
  ExampleA3 ∧ DihedralColumns ∧ ColumnsB3D4 ∧ TableH3 ∧ TableH4 ∧
  -- (D) Section 9: the pencil, the local invariants and (eq. lin), the displays on the labels, the algebra and the sectors, the two fields for `A₂`, Remark 9.5, and the Kirkman value for `A₁`
  Pencil ∧ LinearText ∧ LabelText ∧ AlgebraText ∧ TwoFields ∧ RootOfUnity ∧ KirkmanA1 ∧
  -- (E) Appendix B: the Dunkl operators
  DunklText

theorem unitProof_REM6 : UNIT_REM6 :=
  ⟨fun _ _ _ _ _ _ cs _ hirr =>
    ⟨⟨HXREM6Aux.labelVectors, HXREM6Aux.mapFormulas hirr, HXREM6Aux.columns hirr, HXREM6Aux.terminalVectors hirr⟩,
     ⟨HXREM6Aux.atMostOne hirr, HXREM6Aux.betaColumn hirr, HXREM6Aux.notJoined hirr, HXREM6Aux.foldsIff hirr, HXREM6Aux.gramCoordinates hirr⟩,
     ⟨HXREM6Aux.singletons hirr, HXREM6Aux.linkSection hirr, HXREM6Aux.window hirr, HXREM6Aux.arrows hirr⟩,
     ⟨HXREM6Aux.bruhatWeights, HXREM6Aux.absoluteOrder, HXREM6Aux.conjMult, HXREM6Aux.orderControl cs⟩⟩,
   fun Q => ⟨HXREM6Aux.dihedral (Q := Q), HXREM6Aux.groupCharacter (Q := Q), HXREM6Aux.determined (Q := Q), HXREM6Aux.signCharacter Q, HXREM6Aux.colourExchange Q,
     HXREM6Aux.fixedFaceSum Q⟩,
   fun _ _ _ _ _ => ⟨fun h0 h1 => ⟨HXREM6Aux.exampleA2 h0 h1, HXREM6Aux.exampleRho h0 h1⟩, HXREM6Aux.fixedFacesA2⟩,
   HXREM6Aux.A3.exampleA3, HXREM6Aux.dihedralColumns, HXREM6Aux.columnsB3D4, HXREM6Aux.H3.tableH3, HXREM6Aux.H4.tableH4, HXREM6Aux.pencil, HXREM6Aux.Lin.linearText, HXREM6Aux.Lab.labelText, HXREM6Aux.Alg.algebraText, HXREM6Aux.twoFields, HXREM6Aux.rootOfUnity, HXREM6Aux.kirkmanA1, HXREM6Aux.Dunkl.dunklText⟩
end REM6
