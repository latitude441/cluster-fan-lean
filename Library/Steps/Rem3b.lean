/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D12
public import Library.Steps.Qgflats
public import Library.Steps.P3s94
public import Library.Steps.P3flat
public import Library.Steps.Rem3
public import Library.Steps.D2
public import Library.Steps.P3rf
public import Library.Steps.Printbr
public import Library.Steps.P6rho
public import Library.Base044.Vert
public import Library.Steps.P3lk
public import Library.Base013.Para
public import Library.Steps.T3c
public import Library.Steps.D3
public import Library.Steps.R2
public import Library.Steps.W4b
public import Library.Steps.P3shdMain
public import Library.Steps.R7
public import Library.Steps.G3
public import Library.Steps.K6bn
public import Library.Steps.P3s91x
public import Library.Steps.Skelh
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import Library.Steps.Kpncf
public import Library.Steps.Classnc
public import Library.Steps.P3fo
public import Library.Steps.P4rmk
public import Library.Steps.P3s91
public import Library.Base051.Iota

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace REM3B

/-! ## Part 1 -/

section CorrSupp

open F26

/-- Section 5, the sentence after the definition of `corr_J` and `r_J`: for every finite `W`, irreducible or not, these numbers depend only on the
conjugacy class of `w`. `J` is the colour class `e`. -/
def UNIT_CORR : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (w t : W),
    D2.corrK χ e Set.univ (t * w * t⁻¹) = D2.corrK χ e Set.univ w ∧ D2.rK χ e Set.univ (t * w * t⁻¹) = D2.rK χ e Set.univ w

/-- Section 1.1, the support of a root (Humphreys, Corollary 1.5 and Proposition 1.10(a)): a root with support `P` is the image of some `α_i`, `i ∈ P`,
under a product of reflections `s_k`, `k ∈ P`; if `P` had two parts with no edge between them, this image would lie in the span of the part that
contains `i`; the support is connected. -/
def UNIT_SUPP : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ β ∈ roots cs, ∃ (l : List B) (i : B), (∀ k ∈ l, β k ≠ 0) ∧ β i ≠ 0 ∧ β = CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot i)) ∧
    (∀ (P₁ P₂ : Set B), (∀ i ∈ P₁, ∀ j ∈ P₂, ¬ (coxeterGraph M).Adj i j) → ∀ l : List B, (∀ k ∈ l, k ∈ P₁ ∪ P₂) → ∀ i ∈ P₁,
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot i) ∈ Submodule.span ℝ (simpleRoot '' P₁ : Set (B →₀ ℝ))) ∧
    ∀ β ∈ roots cs, ((coxeterGraph M).induce (β.support : Set B)).Connected

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

omit [Fintype B] in
theorem form_na {i j : B} (hne : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  have hM : M i j = 2 := by
    by_contra hm
    exact h ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl hm⟩)
  rw [Glue.geometricForm_simpleRoot_simpleRoot, hM]
  simp

open Classical in
omit [Fintype B] in
theorem sr_apply (i j : B) : (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := by unfold simpleRoot; rw [Finsupp.single_apply]

/-- The vectors that vanish on a set of nodes `C` with no edge to the other nodes: a stable subspace. -/
theorem vanish_simple (cs : CoxeterSystem M W) (C : Set B) (hC : ∀ i ∈ C, ∀ j ∉ C, ¬ (coxeterGraph M).Adj i j) (k : B) (x : B →₀ ℝ)
    (hx : ∀ i ∈ C, x i = 0) : ∀ i ∈ C, CoxeterSystem.geometricRepresentation cs (cs.simple k) x i = 0 := by
  classical
  intro i hi
  rw [Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, hx i hi, Finsupp.smul_apply, sr_apply]
  split_ifs with hk
  · subst hk
    have h0 : CoxeterMatrix.geometricForm M (simpleRoot k) x = 0 := by
      have hs : x = ∑ j ∈ x.support, x j • (simpleRoot j : B →₀ ℝ) := by
        conv_lhs => rw [← Finsupp.sum_single x]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjC : j ∉ C := fun h => (Finsupp.mem_support_iff.1 hj) (hx j h)
      rw [map_smul, form_na (fun h => hjC (by rw [← h]; exact hi)) (hC k hi j hjC), smul_zero]
    rw [h0]; simp
  · simp

theorem vanish (cs : CoxeterSystem M W) (C : Set B) (hC : ∀ i ∈ C, ∀ j ∉ C, ¬ (coxeterGraph M).Adj i j) (g : W) :
    ∀ x : B →₀ ℝ, (∀ i ∈ C, x i = 0) → ∀ i ∈ C, CoxeterSystem.geometricRepresentation cs g x i = 0 := by
  induction g using cs.simple_induction_left with
  | one => intro x hx; rw [Glue.geometricRepresentation_one_apply]; exact hx
  | mul_simple_left g k ih => intro x hx; rw [Glue.geometricRepresentation_mul_apply]; exact vanish_simple cs C hC k _ (ih x hx)

theorem branch_map (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (h : W) (Γ : Set (B →₀ ℝ)) :
    D2.BranchInJ χ e Set.univ (CoxeterSystem.geometricRepresentation cs h '' Γ) ↔ D2.BranchInJ χ e Set.univ Γ := by
  have key : ∀ (h : W) (Γ : Set (B →₀ ℝ)), D2.BranchInJ χ e Set.univ Γ → D2.BranchInJ χ e Set.univ (CoxeterSystem.geometricRepresentation cs h '' Γ) := by
    rintro h Γ ⟨b, hb, hbr, γ, hγ, i, hi, hr⟩
    refine ⟨b, hb, hbr, _, ⟨γ, hγ, rfl⟩, ?_⟩
    by_contra hcon
    push Not at hcon
    let C : Set B := {j | ((coxeterGraph M).induce Set.univ).Reachable b ⟨j, Set.mem_univ j⟩}
    have hC : ∀ i ∈ C, ∀ j ∉ C, ¬ (coxeterGraph M).Adj i j := by
      intro i hi j hj ha
      have ha' : ((coxeterGraph M).induce Set.univ).Adj ⟨i, Set.mem_univ i⟩ ⟨j, Set.mem_univ j⟩ := ha
      exact hj ((show ((coxeterGraph M).induce Set.univ).Reachable b ⟨i, Set.mem_univ i⟩ from hi).trans ha'.reachable)
    have h1 := vanish cs C hC h⁻¹ (CoxeterSystem.geometricRepresentation cs h γ) fun j hj => by
      by_contra h0
      exact hcon ⟨j, Set.mem_univ j⟩ h0 hj
    have h2 := h1 i.1 hr
    rw [HXR5.rep_inv_rep] at h2
    exact hi h2
  refine ⟨fun hh => ?_, key h Γ⟩
  have := key h⁻¹ _ hh
  rw [Set.image_image] at this
  simpa only [HXR5.rep_inv_rep, Set.image_id'] using this

open Classical in
theorem corr_conj [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (w t : W) :
    D2.corrK χ e Set.univ (t * w * t⁻¹) = D2.corrK χ e Set.univ w := by
  have hdef : ∀ w' : W, D2.corrK χ e Set.univ w' =
      ∑ᶠ Γ ∈ {Γ | D2.IsOddComp cs Set.univ w' Γ}, (if D2.BranchInJ χ e Set.univ Γ then (-2 : ℤ) else 2) := fun _ => rfl
  rw [hdef, hdef, D12S.P2B.odd_set cs t w, finsum_mem_image]
  · apply finsum_mem_congr rfl
    intro Γ _
    simp only [branch_map cs χ e t Γ]
  · intro Γ1 _ Γ2 _ h12
    exact (Set.image_injective.mpr (D12S.P2B.rep_inj cs t)) h12

theorem fix_conj (cs : CoxeterSystem M W) (w t : W) (ε : ℝ) :
    Module.finrank ℝ (D2.fixK cs Set.univ (t * w * t⁻¹) ε) = Module.finrank ℝ (D2.fixK cs Set.univ w ε) := by
  have h : D2.fixK cs Set.univ (t * w * t⁻¹) ε = (D2.fixK cs Set.univ w ε).map (CoxeterSystem.geometricRepresentation cs t) := by
    ext x
    constructor
    · intro hx
      have h1 := D12S.P2B.fix_map cs t⁻¹ (t * w * t⁻¹) hx
      rw [D12S.P2B.conj_back] at h1
      exact ⟨_, h1, HXR5.rep_rep_inv cs t x⟩
    · rintro ⟨y, hy, rfl⟩
      exact D12S.P2B.fix_map cs t w hy
  rw [h]
  exact (Submodule.equivMapOfInjective _ (D12S.P2B.rep_inj cs t) _).finrank_eq.symm

theorem unitProof_CORR : UNIT_CORR := by
  intro B W _ M _ _ cs χ e w t
  refine ⟨corr_conj cs χ e w t, ?_⟩
  unfold D2.rK
  rw [corr_conj cs χ e w t, fix_conj, fix_conj]

theorem word_of_par (cs : CoxeterSystem M W) (P : Set B) {w : W} (hw : w ∈ parabolic cs P) : ∃ l : List B, (∀ k ∈ l, k ∈ P) ∧ cs.wordProd l = w := by
  unfold parabolic at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact ⟨[j], by simpa using hj, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, h1, rfl⟩ := hx
    obtain ⟨l', h1', rfl⟩ := hy
    exact ⟨l ++ l', fun k hk => (List.mem_append.1 hk).elim (h1 k) (h1' k), cs.wordProd_append l l'⟩
  | inv x _ hx => obtain ⟨l, h1, rfl⟩ := hx; exact ⟨l.reverse, fun k hk => h1 k (List.mem_reverse.1 hk), cs.wordProd_reverse l⟩

omit [Fintype B] in
theorem span_vk (P : Set B) {x : B →₀ ℝ} (hx : ∀ i ∉ P, x i = 0) : x ∈ Submodule.span ℝ (simpleRoot '' P : Set (B →₀ ℝ)) := by
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjP : j ∈ P := by by_contra h; exact (Finsupp.mem_support_iff.1 hj) (hx j h)
  have : (Finsupp.single j (x j) : B →₀ ℝ) = x j • simpleRoot j := by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjP, rfl⟩)

theorem word_part (cs : CoxeterSystem M W) (P₁ P₂ : Set B) (h12 : ∀ i ∈ P₁, ∀ j ∈ P₂, ¬ (coxeterGraph M).Adj i j) (x : B →₀ ℝ)
    (hx : ∀ i ∉ P₁, x i = 0) : ∀ l : List B, (∀ k ∈ l, k ∈ P₁ ∪ P₂) → ∀ i ∉ P₁, CoxeterSystem.geometricRepresentation cs (cs.wordProd l) x i = 0
  | [], _ => by rw [cs.wordProd_nil, Glue.geometricRepresentation_one_apply]; exact hx
  | k :: l, hl => by
    classical
    have ih := word_part cs P₁ P₂ h12 x hx l fun j hj => hl j (List.mem_cons_of_mem _ hj)
    intro i hi
    rw [cs.wordProd_cons, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, ih i hi, Finsupp.smul_apply, sr_apply]
    split_ifs with hk
    · subst hk
      have hk2 : k ∈ P₂ := (hl k List.mem_cons_self).resolve_left hi
      set y := CoxeterSystem.geometricRepresentation cs (cs.wordProd l) x with hy
      have h0 : CoxeterMatrix.geometricForm M (simpleRoot k) y = 0 := by
        have hs : y = ∑ j ∈ y.support, y j • (simpleRoot j : B →₀ ℝ) := by
          conv_lhs => rw [← Finsupp.sum_single y]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : j ∈ P₁ := by by_contra h; exact (Finsupp.mem_support_iff.1 hj) (ih j h)
        rw [map_smul, form_na (fun h => hi (by rw [h]; exact hj1)) (fun h => h12 j hj1 k hk2 h.symm), smul_zero]
      rw [h0]; simp
    · simp

theorem unitProof_SUPP : UNIT_SUPP := by
  intro B W _ M _ _ cs
  have part : ∀ (P₁ P₂ : Set B), (∀ i ∈ P₁, ∀ j ∈ P₂, ¬ (coxeterGraph M).Adj i j) → ∀ l : List B, (∀ k ∈ l, k ∈ P₁ ∪ P₂) → ∀ i ∈ P₁,
      ∀ j ∉ P₁, CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot i) j = 0 := by
    intro P₁ P₂ h12 l hl i hi
    classical
    exact word_part cs P₁ P₂ h12 _ (fun j hj => by rw [sr_apply, ite_eq_right]; rintro rfl; exact hj hi) l hl
  have first : ∀ β ∈ roots cs, ∃ (l : List B) (i : B), (∀ k ∈ l, β k ≠ 0) ∧ β i ≠ 0 ∧ β = CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot i) := by
    intro β hβ
    obtain ⟨w, hw, i, hi, h⟩ := D2Aux.deodhar cs {k | β k ≠ 0} hβ (by
      rw [D2.VK, Finsupp.mem_supported']; intro k hk; by_contra h; exact hk h)
    obtain ⟨l, h1, rfl⟩ := word_of_par cs _ hw
    exact ⟨l, i, h1, hi, h⟩
  refine ⟨first, fun P₁ P₂ h12 l hl i hi => span_vk _ (part P₁ P₂ h12 l hl i hi), fun β hβ => ?_⟩
  obtain ⟨l, i, h1, hi, h⟩ := first β hβ
  have hi' : i ∈ (β.support : Set B) := by simpa using hi
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨i, hi'⟩, fun ⟨j, hj⟩ => ?_⟩
  by_contra hn
  let G := (coxeterGraph M).induce (β.support : Set B)
  let P₁ : Set B := {k | ∃ hk : k ∈ (β.support : Set B), G.Reachable ⟨i, hi'⟩ ⟨k, hk⟩}
  let P₂ : Set B := {k | ∃ hk : k ∈ (β.support : Set B), ¬ G.Reachable ⟨i, hi'⟩ ⟨k, hk⟩}
  have h12 : ∀ a ∈ P₁, ∀ b ∈ P₂, ¬ (coxeterGraph M).Adj a b := by
    rintro a ⟨ha, hra⟩ b ⟨hb, hrb⟩ hab
    exact hrb (hra.trans (show G.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable)
  have := part P₁ P₂ h12 l (fun k hk => by
    have hks : k ∈ (β.support : Set B) := by simpa using h1 k hk
    by_cases hr : G.Reachable ⟨i, hi'⟩ ⟨k, hks⟩
    · exact Or.inl ⟨hks, hr⟩
    · exact Or.inr ⟨hks, hr⟩) i ⟨hi', SimpleGraph.Reachable.refl _⟩ j (fun ⟨_, h⟩ => hn h)
  rw [← h] at this
  exact (by simpa using hj : β j ≠ 0) this

end CorrSupp

section Tops

open F1 F16 F18 HXRF DIMC F16.Glue FUSS HXFUSS HXFLAT QGFlats

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- A flat `X` is the intersection of the hyperplanes of a set `A` of roots, and `X_K` is the
flat of the simple roots `α_k`, `k ∈ K`. A point of `X` on no other root hyperplane exists; if `u` moves such a point into the closure of the fundamental
chamber, then `u X = X_K`, `K` the set of the simple roots that are `0` at the moved point; so each flat is a `W`-translate of a flat `X_K`. -/
def UNIT_TOPS : Prop :=
  ∀ (Q : CoxFactor),
    (∀ A : Set (Q.B →₀ ℝ), A ⊆ roots Q.cs →
      (∃ p ∈ flatOf Q.M A, ∀ γ ∈ roots Q.cs, bf Q γ p = 0 → ∀ x ∈ flatOf Q.M A, bf Q γ x = 0) ∧
      (∀ p ∈ flatOf Q.M A, (∀ γ ∈ roots Q.cs, bf Q γ p = 0 → ∀ x ∈ flatOf Q.M A, bf Q γ x = 0) →
        (∃ u : Q.G, ∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q u p)) ∧
        ∀ u : Q.G, (∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q u p)) →
          (flatOf Q.M A).map (grp Q u) = flatOf Q.M (simpleRoot '' {k | bf Q (simpleRoot k) (grp Q u p) = 0})) ∧
      ∃ (K : Set Q.B) (u : Q.G), flatOf Q.M A = (flatOf Q.M (simpleRoot '' K)).map (grp Q u)) ∧
    ∀ (c w : Q.G) (X : Submodule ℝ (Q.B →₀ ℝ)), S94.PFof Q.cs c (X.map (grp Q w)) = (fun s => (fun x => w * x) '' s) '' S94.PFof Q.cs c X

theorem move (Q : CoxFactor) {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) {p : Q.B →₀ ℝ} (hp : p ∈ flatOf Q.M A)
    (hg : ∀ γ ∈ roots Q.cs, bf Q γ p = 0 → ∀ x ∈ flatOf Q.M A, bf Q γ x = 0) (u : Q.G) (hu : ∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q u p)) :
    (flatOf Q.M A).map (grp Q u) = flatOf Q.M (simpleRoot '' {k | bf Q (simpleRoot k) (grp Q u p) = 0}) := by
  classical
  have hback (r x : Q.B →₀ ℝ) : bf Q r (grp Q u x) = bf Q (grp Q u⁻¹ r) x := by
    rw [← bf_grp Q u (grp Q u⁻¹ r), grp_inv_cancel]
  have hsr (i : Q.B) : grp Q u⁻¹ (simpleRoot i) ∈ roots Q.cs := root_grp Q _ (simple_pos Q i).1
  ext y
  rw [mem_flatOf]
  constructor
  · rintro ⟨x, hx, rfl⟩ r ⟨i, hi, rfl⟩
    have h : bf Q (simpleRoot i) (grp Q u p) = 0 := hi
    rw [hback] at h ⊢
    exact hg _ (hsr i) h x hx
  · intro hy
    refine ⟨grp Q u⁻¹ y, (mem_flatOf Q).2 fun r hr => ?_, grp_inv_cancel u y⟩
    have key : ∀ s, IsPosRoot Q s → bf Q s (grp Q u p) = 0 → bf Q s y = 0 := by
      intro s hs h0
      rw [bf_expand] at h0 ⊢
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hs.2 i) (hu i))).1 h0
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases mul_eq_zero.1 (hz i hi) with h | h
      · rw [h, zero_mul]
      · rw [hy _ ⟨i, h, rfl⟩, mul_zero]
    have h1 : bf Q (grp Q u r) (grp Q u p) = 0 := by rw [bf_grp]; exact (mem_flatOf Q).1 hp r hr
    have h2 : bf Q (grp Q u r) y = 0 := by
      rcases sign_root Q (root_grp Q u (hA hr)) with h | h
      · exact key _ h h1
      · have := key _ h (by rw [neg_bf, h1, neg_zero])
        rwa [neg_bf, neg_eq_zero] at this
    rwa [← grp_inv_cancel u y, bf_grp] at h2

theorem pf_shift (Q : CoxFactor) (c w : Q.G) (X : Submodule ℝ (Q.B →₀ ℝ)) {s : Set Q.G} (h : s ∈ S94.PFof Q.cs c X) :
    (fun x => w * x) '' s ∈ S94.PFof Q.cs c (X.map (grp Q w)) := by
  obtain ⟨v, π, h1, rfl, h2⟩ := h
  refine ⟨w * v, π, h1, ?_, fun x hx => ⟨_, h2 x hx, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (mul_assoc _ _ _).symm⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, (mul_assoc _ _ _).symm⟩
  · change grp Q w (grp Q v x) = grp Q (w * v) x
    unfold grp; rw [map_mul]; rfl

theorem unitProof_TOPS : UNIT_TOPS := by
  intro Q
  refine ⟨fun A hA => ?_, fun c w X => ?_⟩
  · obtain ⟨p, hp, hn⟩ := near_point Q hA (Submodule.zero_mem (flatOf Q.M A))
    have hg : ∀ γ ∈ roots Q.cs, bf Q γ p = 0 → ∀ x ∈ flatOf Q.M A, bf Q γ x = 0 := fun γ hγ => (hn γ hγ).2
    have hex : ∀ p : Q.B →₀ ℝ, ∃ u : Q.G, ∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q u p) := fun p => by
      obtain ⟨u, hu⟩ := to_negative Q (-p)
      exact ⟨u, fun i => by have := hu i; rw [map_neg] at this; unfold bf at this ⊢; rw [map_neg] at this; linarith⟩
    refine ⟨⟨p, hp, hg⟩, fun q hq hq' => ⟨hex q, move Q hA hq hq'⟩, ?_⟩
    obtain ⟨u, hu⟩ := hex p
    refine ⟨{k | bf Q (simpleRoot k) (grp Q u p) = 0}, u⁻¹, ?_⟩
    rw [← move Q hA hp hg u hu, ← Submodule.map_comp]
    have : (grp Q u⁻¹).comp (grp Q u) = LinearMap.id := LinearMap.ext fun x => HXP3FLAT.grp_cancel_inv u x
    rw [this, Submodule.map_id]
  · ext s
    constructor
    · intro hs
      refine ⟨(fun x => w⁻¹ * x) '' s, ?_, ?_⟩
      · have := pf_shift Q c w⁻¹ _ hs
        rw [← Submodule.map_comp, show (grp Q w⁻¹).comp (grp Q w) = LinearMap.id from LinearMap.ext fun x => HXP3FLAT.grp_cancel_inv w x, Submodule.map_id] at this
        exact this
      · simp only [Set.image_image, mul_inv_cancel_left, Set.image_id']
    · rintro ⟨s, hs, rfl⟩
      exact pf_shift Q c w X hs

end Tops

/-! ## Part 2 -/

section Dex

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- `{b, a₁, a₂, a₃}` is a simple system of type `D₄` of the root system `Γ`: two roots joined by an edge with the label 3 have the product `-1`. -/
def IsD4Sys {B : Type} [Fintype B] (M : CoxeterMatrix B) (Γ : Set (B →₀ ℝ)) (b a₁ a₂ a₃ : B →₀ ℝ) : Prop :=
  D2.IsSimpleSys Γ {b, a₁, a₂, a₃} ∧ (∀ γ ∈ Γ, E1.formP M γ γ = 2) ∧ (b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧
    (E1.formP M b a₁ = -1 ∧ E1.formP M b a₂ = -1 ∧ E1.formP M b a₃ = -1) ∧ E1.formP M a₁ a₂ = 0 ∧ E1.formP M a₁ a₃ = 0 ∧ E1.formP M a₂ a₃ = 0

/-- Section 5, the examples in the types `D₄` and `D₅`, in the coordinates `T` in which the simple roots are the printed ones (`T` exists, and the
paper's form is the standard inner product): the group element with the printed matrix exists and is unique; `p(w) = 2` and `ℓ_T(w²) = 4`, `Z(w)` is
the whole root system, one component of type `D₄` with three arms of one node, and it is an odd branch component; and in `D₅`: `Fix(-w)` is the line
of `e₅`, `Z(w)` is the root system of type `D₄` on `e₁, …, e₄`, `w` acts there as an element of the group of type `B₄` and not as an element of the
group of type `D₄`; so `Z(w)` is not an odd branch component, there is none, and `corr_J(w) = 0`. -/
def UNIT_DEX : Prop :=
  (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (e : B ≃ Fin 4), REM3.IsDn M 4 e →
    let a := fun k : Fin 4 => (simpleRoot (e.symm k) : B →₀ ℝ); let s := fun k : Fin 4 => cs.simple (e.symm k)
    let w := s 0 * s 2 * (s 1 * s 2 * s 3 * s 1)
    let Co := fun T : (B →₀ ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) => T (a 0) = ![1, -1, 0, 0] ∧ T (a 1) = ![0, 1, -1, 0] ∧ T (a 2) = ![0, 0, 1, -1] ∧ T (a 3) = ![0, 0, 1, 1]
    (∃ T, Co T) ∧ ∀ T, Co T →
      (∀ x y, E1.formP M x y = ∑ k, T x k * T y k) ∧ (∀ g, (∀ x, T (σ cs g x) = ![-T x 1, T x 0, -T x 3, T x 2]) ↔ g = w) ∧
      (∀ x, σ cs (w * w) x = -x) ∧ (∀ x, σ cs w x = x → x = 0) ∧ (∀ x, σ cs w x = -x → x = 0) ∧
      P3RF.nonreal cs w = 2 * 2 ∧ PRINTBR.reflLen cs (w * w) = 4 ∧
      D2.ZK cs Set.univ w = roots cs ∧ IsD4Sys M (roots cs) (a 1) (a 0) (a 2) (a 3) ∧ D2.IsOddComp cs Set.univ w (roots cs)) ∧
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (e : B ≃ Fin 5), REM3.IsDn M 5 e →
    let a := fun k : Fin 5 => (simpleRoot (e.symm k) : B →₀ ℝ); let s := fun k : Fin 5 => cs.simple (e.symm k)
    let w := s 0 * s 1 * s 2 * s 3 * s 4
    let Co := fun T : (B →₀ ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) => T (a 0) = ![1, -1, 0, 0, 0] ∧ T (a 1) = ![0, 1, -1, 0, 0] ∧ T (a 2) = ![0, 0, 1, -1, 0] ∧ T (a 3) = ![0, 0, 0, 1, -1] ∧ T (a 4) = ![0, 0, 0, 1, 1]
    (∃ T, Co T) ∧ ∀ T, Co T →
      let Z := D2.ZK cs Set.univ w
      (∀ x y, E1.formP M x y = ∑ k, T x k * T y k) ∧ (∀ g, (∀ x, T (σ cs g x) = ![-T x 3, T x 0, T x 1, T x 2, -T x 4]) ↔ g = w) ∧
      (∀ x, σ cs w x = x → x = 0) ∧ (∀ x, σ cs w x = -x ↔ ∃ t : ℝ, T x = ![0, 0, 0, 0, t]) ∧
      Z = {γ | γ ∈ roots cs ∧ T γ 4 = 0} ∧
      T '' Z = {y | ∃ i j : Fin 5, i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 ∧ ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ y = s • Pi.single i 1 + t • Pi.single j 1} ∧
      T (a 2 + a 3 + a 4) = ![0, 0, 1, 1, 0] ∧ IsD4Sys M Z (a 1) (a 0) (a 2) (a 2 + a 3 + a 4) ∧ D2.IsComp M Z Z ∧ σ cs w '' Z = Z ∧
      (∃ g ∈ Submonoid.closure (D2.refl M '' (Z ∪ {x | ∃ k : Fin 5, k ≠ 4 ∧ T x = Pi.single k 1})), ∀ x ∈ Submodule.span ℝ Z, σ cs w x = g x) ∧
      (¬ ∃ g ∈ Submonoid.closure (D2.refl M '' Z), ∀ x ∈ Submodule.span ℝ Z, σ cs w x = g x) ∧
      (∀ Γ, ¬ D2.IsOddComp cs Set.univ w Γ) ∧ ∀ (χ : Bicolouring cs) (c : Bool), D2.corrK χ c Set.univ w = 0

/-! ### A root system of type `D₄` is one component, and its diagram has three arms of one node -/

theorem bot_comps {α : Type} (G : SimpleGraph α) (h : G = ⊥) : Nat.card G.ConnectedComponent = Nat.card α ∧ ∀ A : G.ConnectedComponent, A.supp.ncard = 1 := by
  subst h
  constructor
  · refine (Nat.card_eq_of_bijective (SimpleGraph.connectedComponentMk ⊥) ⟨fun x y hxy => ?_, fun c => ?_⟩).symm
    · exact SimpleGraph.reachable_bot.1 (SimpleGraph.ConnectedComponent.eq.1 hxy)
    · induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  · intro A
    induction A using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      rw [Set.ncard_eq_one]
      refine ⟨v, Set.ext fun x => ?_⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_bot, Set.mem_singleton_iff]

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

theorem fP (x y : B →₀ ℝ) : E1.formP M x y = 2 * CoxeterMatrix.geometricForm M x y := rfl

theorem fPc (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by rw [fP, fP, Glue.geometricForm_comm]

theorem g0 {x y : B →₀ ℝ} (h : E1.formP M x y = 0) : CoxeterMatrix.geometricForm M x y = 0 := by rw [fP] at h; linarith

theorem g1 {x y : B →₀ ℝ} (h : E1.formP M x y ≠ 0) : CoxeterMatrix.geometricForm M x y ≠ 0 := fun h' => h (by rw [fP, h', mul_zero])

theorem adj_of {S : Set (B →₀ ℝ)} {x y : S} (hne : (x : B →₀ ℝ) ≠ y) (h : E1.formP M (x : B →₀ ℝ) y ≠ 0) : (D2.rootGraph M S).Adj x y :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h' => hne (congrArg _ h'), Or.inl (g1 h)⟩

theorem d4_pair {Γ : Set (B →₀ ℝ)} {Δ : Finset (B →₀ ℝ)} (h : D2.IsSimpleSys Γ Δ) {γ : B →₀ ℝ} (hγ : γ ∈ Γ) (h2 : E1.formP M γ γ = 2) : ∃ δ ∈ Δ, E1.formP M γ δ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, -, hc⟩ := h.2.2 γ hγ
  have h0 : CoxeterMatrix.geometricForm M γ (∑ δ ∈ Δ, c δ • δ) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun δ hδ => by rw [map_smul, g0 (hcon δ hδ), smul_zero]
  have h3 : CoxeterMatrix.geometricForm M γ γ = 0 := by
    rcases hc with hc | hc
    · conv_lhs => rw [show CoxeterMatrix.geometricForm M γ γ = CoxeterMatrix.geometricForm M γ (∑ δ ∈ Δ, c δ • δ) from congrArg _ hc]
      exact h0
    · conv_lhs => rw [show CoxeterMatrix.geometricForm M γ γ = CoxeterMatrix.geometricForm M γ (-∑ δ ∈ Δ, c δ • δ) from congrArg _ hc]
      rw [map_neg, h0, neg_zero]
  rw [fP, h3] at h2
  norm_num at h2

theorem d4_comp {Γ : Set (B →₀ ℝ)} {b a₁ a₂ a₃ : B →₀ ℝ} (h : IsD4Sys M Γ b a₁ a₂ a₃) : D2.IsComp M Γ Γ := by
  obtain ⟨hs, h2, ⟨n1, n2, n3, -⟩, ⟨f1, f2, f3⟩, -⟩ := h
  have hb : b ∈ Γ := hs.1 (by simp)
  have hre : ∀ δ (hδ : δ ∈ ({b, a₁, a₂, a₃} : Finset (B →₀ ℝ))), (D2.rootGraph M Γ).Reachable ⟨b, hb⟩ ⟨δ, hs.1 hδ⟩ := by
    intro δ hδ
    have hδ' := hδ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ'
    rcases hδ' with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact (adj_of (x := ⟨b, hb⟩) (y := ⟨δ, hs.1 hδ⟩) n1 (by change E1.formP M b δ ≠ 0; rw [f1]; norm_num)).reachable
    · exact (adj_of (x := ⟨b, hb⟩) (y := ⟨δ, hs.1 hδ⟩) n2 (by change E1.formP M b δ ≠ 0; rw [f2]; norm_num)).reachable
    · exact (adj_of (x := ⟨b, hb⟩) (y := ⟨δ, hs.1 hδ⟩) n3 (by change E1.formP M b δ ≠ 0; rw [f3]; norm_num)).reachable
  refine ⟨(D2.rootGraph M Γ).connectedComponentMk ⟨b, hb⟩, Set.Subset.antisymm (fun γ hγ => ⟨⟨γ, hγ⟩, ?_, rfl⟩) ?_⟩
  · rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    obtain ⟨δ, hδ, hf⟩ := d4_pair hs hγ (h2 γ hγ)
    refine SimpleGraph.Reachable.trans ?_ (hre δ hδ).symm
    by_cases hne : γ = δ
    · subst hne; exact SimpleGraph.Reachable.refl _
    · exact (adj_of (x := ⟨γ, hγ⟩) (y := ⟨δ, hs.1 hδ⟩) hne hf).reachable
  · rintro _ ⟨x, -, rfl⟩; exact x.2

theorem d4_branch {Γ : Set (B →₀ ℝ)} {b a₁ a₂ a₃ : B →₀ ℝ} (h : IsD4Sys M Γ b a₁ a₂ a₃) :
    ∃ Δ : Finset (B →₀ ℝ), D2.IsSimpleSys Γ Δ ∧ D2.HasOddBranch (D2.rootGraph M (↑Δ : Set (B →₀ ℝ))) := by
  obtain ⟨hs, h2, ⟨n1, n2, n3, n12, n13, n23⟩, ⟨f1, f2, f3⟩, f12, f13, f23⟩ := h
  refine ⟨_, hs, ?_⟩
  set Δ : Finset (B →₀ ℝ) := {b, a₁, a₂, a₃} with hΔ
  have mb : b ∈ (↑Δ : Set (B →₀ ℝ)) := by simp [hΔ]
  have m1 : a₁ ∈ (↑Δ : Set (B →₀ ℝ)) := by simp [hΔ]
  have m2 : a₂ ∈ (↑Δ : Set (B →₀ ℝ)) := by simp [hΔ]
  have m3 : a₃ ∈ (↑Δ : Set (B →₀ ℝ)) := by simp [hΔ]
  have hcard : Nat.card (↑Δ : Set (B →₀ ℝ)) = 4 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hΔ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [n1, n2, n3, n12, n13, n23]
  have hfin : Finite (↑Δ : Set (B →₀ ℝ)) := Δ.finite_toSet
  let b' : (↑Δ : Set (B →₀ ℝ)) := ⟨b, mb⟩
  have hbot : (D2.rootGraph M (↑Δ : Set (B →₀ ℝ))).induce ({b'}ᶜ : Set _) = ⊥ := by
    ext ⟨⟨x, hx⟩, hx'⟩ ⟨⟨y, hy⟩, hy'⟩
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have hadj' : (D2.rootGraph M (↑Δ : Set (B →₀ ℝ))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
    obtain ⟨hne, hor⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj'
    have hxb : x ≠ b := fun h => hx' (Subtype.ext h)
    have hyb : y ≠ b := fun h => hy' (Subtype.ext h)
    have hxy : x ≠ y := fun h => hne (Subtype.ext h)
    have f12' := g0 f12; have f13' := g0 f13; have f23' := g0 f23
    have f21' := f12'; have f31' := f13'; have f32' := f23'
    rw [Glue.geometricForm_comm] at f21' f31' f32'
    have hz : CoxeterMatrix.geometricForm M x y = 0 := by
      rw [Finset.mem_coe, hΔ] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;>
        first
        | exact absurd h hxb
        | exact absurd h' hyb
        | exact absurd (h.trans h'.symm) hxy
        | (rw [h, h']; assumption)
    rcases hor with h | h
    · exact h hz
    · exact h (by change CoxeterMatrix.geometricForm M y x = 0; rw [Glue.geometricForm_comm]; exact hz)
  obtain ⟨c1, c2⟩ := bot_comps _ hbot
  refine ⟨b', ?_, ?_, fun A => by rw [c2 A]; exact odd_one⟩
  · unfold D2.IsBranch
    have h3 : ({⟨a₁, m1⟩, ⟨a₂, m2⟩, ⟨a₃, m3⟩} : Set (↑Δ : Set (B →₀ ℝ))).ncard = 3 := Set.ncard_eq_three.2 ⟨_, _, _, fun h => n12 (congrArg Subtype.val h), fun h => n13 (congrArg Subtype.val h), fun h => n23 (congrArg Subtype.val h), rfl⟩
    rw [← h3]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro x (rfl | rfl | rfl)
    · exact adj_of (x := b') (y := ⟨a₁, m1⟩) n1 (by change E1.formP M b a₁ ≠ 0; rw [f1]; norm_num)
    · exact adj_of (x := b') (y := ⟨a₂, m2⟩) n2 (by change E1.formP M b a₂ ≠ 0; rw [f2]; norm_num)
    · exact adj_of (x := b') (y := ⟨a₃, m3⟩) n3 (by change E1.formP M b a₃ ≠ 0; rw [f3]; norm_num)
  · refine c1.trans ?_
    have := Set.ncard_add_ncard_compl ({b'} : Set (↑Δ : Set (B →₀ ℝ)))
    rw [Set.ncard_singleton, hcard] at this
    rw [Nat.card_coe_set_eq]; omega

/-- Four vectors: the combinations with coefficients of one sign. -/
theorem four_comb {b a₁ a₂ a₃ γ : B →₀ ℝ} (n1 : b ≠ a₁) (n2 : b ≠ a₂) (n3 : b ≠ a₃) (n12 : a₁ ≠ a₂) (n13 : a₁ ≠ a₃) (n23 : a₂ ≠ a₃) {k k₁ k₂ k₃ : ℝ}
    (h0 : 0 ≤ k) (h1 : 0 ≤ k₁) (h2 : 0 ≤ k₂) (h3 : 0 ≤ k₃) (h : γ = k • b + k₁ • a₁ + k₂ • a₂ + k₃ • a₃ ∨ γ = -(k • b + k₁ • a₁ + k₂ • a₂ + k₃ • a₃)) :
    ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ ({b, a₁, a₂, a₃} : Finset (B →₀ ℝ)), 0 ≤ c δ) ∧ (γ = ∑ δ ∈ ({b, a₁, a₂, a₃} : Finset (B →₀ ℝ)), c δ • δ ∨ γ = -∑ δ ∈ ({b, a₁, a₂, a₃} : Finset (B →₀ ℝ)), c δ • δ) := by
  let c : (B →₀ ℝ) → ℝ := fun δ => if δ = b then k else if δ = a₁ then k₁ else if δ = a₂ then k₂ else k₃
  have e0 : c b = k := ite_eq_left rfl
  have e1 : c a₁ = k₁ := by change ite _ _ _ = _; rw [ite_eq_right n1.symm, ite_eq_left rfl]
  have e2 : c a₂ = k₂ := by change ite _ _ _ = _; rw [ite_eq_right n2.symm, ite_eq_right n12.symm, ite_eq_left rfl]
  have e3 : c a₃ = k₃ := by change ite _ _ _ = _; rw [ite_eq_right n3.symm, ite_eq_right n13.symm, ite_eq_right n23.symm]
  have hs : ∑ δ ∈ ({b, a₁, a₂, a₃} : Finset (B →₀ ℝ)), c δ • δ = k • b + k₁ • a₁ + k₂ • a₂ + k₃ • a₃ := by
    rw [Finset.sum_insert (by simp [n1, n2, n3]), Finset.sum_insert (by simp [n12, n13]), Finset.sum_insert (by simp [n23]), Finset.sum_singleton, e0, e1, e2, e3]
    abel
  refine ⟨c, fun δ hδ => ?_, by rw [hs]; exact h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl | rfl | rfl
  · rw [e0]; exact h0
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e3]; exact h3

/-- Four independent vectors as a finite set. -/
theorem four_li {b a₁ a₂ a₃ : B →₀ ℝ} (h : ∀ k k₁ k₂ k₃ : ℝ, k • b + k₁ • a₁ + k₂ • a₂ + k₃ • a₃ = 0 → k = 0 ∧ k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0) :
    LinearIndependent ℝ (fun x : ({b, a₁, a₂, a₃} : Finset (B →₀ ℝ)) => (x : B →₀ ℝ)) := by
  have h1 : LinearIndependent ℝ ![b, a₁, a₂, a₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    obtain ⟨h0, h1, h2, h3⟩ := h _ _ _ _ hg
    intro i; fin_cases i
    exacts [h0, h1, h2, h3]
  have h2 := h1.linearIndepOn_id
  have hr : Set.range ![b, a₁, a₂, a₃] = (↑({b, a₁, a₂, a₃} : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
    ext x
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [hr] at h2
  exact h2

/-! ### Coordinates -/

theorem fmD {n : ℕ} {e : B ≃ Fin n} (hD : REM3.IsDn M n e) (i j : Fin n) :
    E1.formP M (simpleRoot (e.symm i)) (simpleRoot (e.symm j)) = if i = j then 2 else if REM3.DnAdj n (i + 1) (j + 1) then -1 else 0 := by
  rw [fP, Glue.geometricForm_simpleRoot_simpleRoot, hD]
  simp only [e.symm.injective.eq_iff, e.apply_symm_apply]
  split_ifs
  · push_cast; rw [div_one, Real.cos_pi]; norm_num
  · push_cast; rw [Real.cos_pi_div_three]; norm_num
  · push_cast; rw [Real.cos_pi_div_two]; norm_num

theorem fcoord {n : ℕ} (e : B ≃ Fin n) (T : (B →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ i j : Fin n, E1.formP M (simpleRoot (e.symm i)) (simpleRoot (e.symm j)) = ∑ k, T (simpleRoot (e.symm i)) k * T (simpleRoot (e.symm j)) k) (x y : B →₀ ℝ) :
    E1.formP M x y = ∑ k, T x k * T y k := by
  have hsg : ∀ (b : B) (r : ℝ), (Finsupp.single b r : B →₀ ℝ) = r • simpleRoot b := fun b r => by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  induction x using Finsupp.induction_linear with
  | zero => simp [fP]
  | add x x' hx hx' => rw [fP, map_add, LinearMap.add_apply, mul_add, ← fP, ← fP, hx, hx', map_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring
  | single b r =>
    induction y using Finsupp.induction_linear with
    | zero => simp [fP]
    | add y y' hy hy' => rw [fP, map_add, mul_add, ← fP, ← fP, hy, hy', map_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring
    | single b' r' =>
      have h1 := h (e b) (e b')
      rw [e.symm_apply_apply, e.symm_apply_apply] at h1
      rw [hsg, hsg, fP, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_smul, map_smul]
      rw [fP] at h1
      calc 2 * (r' * (r * CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot b'))) = r * r' * (2 * CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot b')) := by ring
        _ = _ := by rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

theorem exT [Finite W] (cs : CoxeterSystem M W) {n : ℕ} (e : B ≃ Fin n) (v : Fin n → Fin n → ℝ)
    (h : ∀ i j : Fin n, E1.formP M (simpleRoot (e.symm i)) (simpleRoot (e.symm j)) = ∑ k, v i k * v j k) :
    ∃ T : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ), ∀ i, T (simpleRoot (e.symm i)) = v i := by
  let T0 : (B →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) := Finsupp.linearCombination ℝ fun b => v (e b)
  have h0 : ∀ i, T0 (simpleRoot (e.symm i)) = v i := fun i => by
    change Finsupp.linearCombination ℝ _ (Finsupp.single _ _) = _
    rw [Finsupp.linearCombination_single, one_smul, e.apply_symm_apply]
  have hf := fcoord (M := M) e T0 fun i j => by rw [h0, h0]; exact h i j
  have hinj : Function.Injective T0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have h1 := Glue.geometricForm_pos cs x hne
    have h2 := hf x x
    rw [hx, fP] at h2
    simp at h2
    linarith
  have hd : Module.finrank ℝ (B →₀ ℝ) = Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_finsupp_self, Module.finrank_fin_fun, Fintype.card_congr e, Fintype.card_fin]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq T0 hinj hd, fun i => h0 i⟩

theorem reflT (cs : CoxeterSystem M W) {n : ℕ} {T : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (hf : ∀ x y, E1.formP M x y = ∑ k, T x k * T y k) (b : B) (x : B →₀ ℝ) :
    T (σ cs (cs.simple b) x) = T x - (∑ k, T (simpleRoot b) k * T x k) • T (simpleRoot b) := by
  rw [Glue.geometricRepresentation_simple_apply, ← fP, map_sub, map_smul, hf]

/-- The coordinates of a root are integers. -/
theorem intT [Finite W] (cs : CoxeterSystem M W) {n : ℕ} {T : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (hf : ∀ x y, E1.formP M x y = ∑ k, T x k * T y k) (e : B ≃ Fin n) (u : Fin n → Fin n → ℤ)
    (hu : ∀ i k, T (simpleRoot (e.symm i)) k = u i k) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) : ∃ z : Fin n → ℤ, (∀ k, T γ k = z k) ∧ ∑ k, z k * z k = 2 := by
  have h1 : ∃ z : Fin n → ℤ, ∀ k, T γ k = z k := by
    obtain ⟨w, i, rfl⟩ := hγ
    induction w using cs.simple_induction_left with
    | one => rw [Glue.geometricRepresentation_one_apply]; exact ⟨u (e i), fun k => by rw [← hu, e.symm_apply_apply]⟩
    | mul_simple_left w b ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨fun k => z k - (∑ l, u (e b) l * z l) * u (e b) k, fun k => ?_⟩
      have hb : ∀ k, T (simpleRoot b) k = u (e b) k := fun k => by rw [← hu, e.symm_apply_apply]
      rw [Glue.geometricRepresentation_mul_apply, reflT cs hf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz, hb]
      push_cast
      simp only [hz, hb]
  obtain ⟨z, hz⟩ := h1
  refine ⟨z, hz, ?_⟩
  have h2 := hf γ γ
  rw [fP, D2Aux.root_form_self cs hγ] at h2
  simp only [hz] at h2
  have : ((∑ k, z k * z k : ℤ) : ℝ) = 2 := by push_cast; linarith
  exact_mod_cast this

/-! ### Type `D₄` -/

theorem gram {n : ℕ} {e : B ≃ Fin n} (hD : REM3.IsDn M n e) (u : Fin n → Fin n → ℤ)
    (h : ∀ i j : Fin n, (if i = j then (2 : ℤ) else if REM3.DnAdj n (i + 1) (j + 1) then -1 else 0) = ∑ k, u i k * u j k) (i j : Fin n) :
    E1.formP M (simpleRoot (e.symm i)) (simpleRoot (e.symm j)) = ∑ k, (u i k : ℝ) * (u j k : ℝ) := by
  have h' := congrArg (fun z : ℤ => (z : ℝ)) (h i j)
  rw [fmD hD]
  push_cast at h'
  exact h'

def u4 : Fin 4 → Fin 4 → ℤ := ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 1, 1]]
def u5 : Fin 5 → Fin 5 → ℤ := ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 0, 1, -1], ![0, 0, 0, 1, 1]]

theorem u4g : ∀ i j : Fin 4, (if i = j then (2 : ℤ) else if REM3.DnAdj 4 (i + 1) (j + 1) then -1 else 0) = ∑ k, u4 i k * u4 j k := by decide
theorem u5g : ∀ i j : Fin 5, (if i = j then (2 : ℤ) else if REM3.DnAdj 5 (i + 1) (j + 1) then -1 else 0) = ∑ k, u5 i k * u5 j k := by decide

omit [Fintype B] in
theorem expand {n : ℕ} (e : B ≃ Fin n) (x : B →₀ ℝ) : x = ∑ i, x (e.symm i) • (simpleRoot (e.symm i) : B →₀ ℝ) := by
  ext b
  obtain ⟨j, rfl⟩ := e.symm.surjective b
  change _ = Finsupp.lapply (R := ℝ) (e.symm j) (∑ i, x (e.symm i) • (simpleRoot (e.symm i) : B →₀ ℝ))
  rw [map_sum, Finset.sum_eq_single j]
  · change _ = (x (e.symm j) • (simpleRoot (e.symm j) : B →₀ ℝ)) (e.symm j)
    rw [Finsupp.smul_apply, show (simpleRoot (e.symm j) : B →₀ ℝ) (e.symm j) = 1 from Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro i _ hij
    change (x (e.symm i) • (simpleRoot (e.symm i) : B →₀ ℝ)) (e.symm j) = 0
    rw [Finsupp.smul_apply, show (simpleRoot (e.symm i) : B →₀ ℝ) (e.symm j) = 0 from Finsupp.single_eq_of_ne (fun h => hij (e.symm.injective h.symm)), smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem refl_eq [Finite W] (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) (x : B →₀ ℝ) : D2.refl M γ x = x - E1.formP M γ x • γ := by
  unfold D2.refl
  rw [D2Aux.root_form_self cs hγ, fP]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_smul]
  norm_num

theorem rep_closure [Finite W] (cs : CoxeterSystem M W) (w : W) : σ cs w ∈ Submonoid.closure (D2.refl M '' roots cs) := by
  induction w using cs.simple_induction_left with
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul_simple_left w b ih =>
    rw [map_mul]
    refine Submonoid.mul_mem _ (Submonoid.subset_closure ⟨simpleRoot b, D2Aux.simpleRoot_mem_roots' cs b, ?_⟩) ih
    refine LinearMap.ext fun x => ?_
    rw [refl_eq cs (D2Aux.simpleRoot_mem_roots' cs b), Glue.geometricRepresentation_simple_apply, fP]

theorem rep_eq (cs : CoxeterSystem M W) {g w : W} (h : ∀ x, σ cs g x = σ cs w x) : g = w :=
  F9.Glue.geometricRepresentation_injective cs (LinearMap.ext h)

theorem mem_fixK (cs : CoxeterSystem M W) (w : W) (c : ℝ) (x : B →₀ ℝ) : x ∈ D2.fixK cs Set.univ w c ↔ σ cs w x = c • x := by
  unfold D2.fixK D2.VK
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨by rw [Finsupp.mem_supported]; exact Set.subset_univ _, h⟩⟩

theorem mem_ZK (cs : CoxeterSystem M W) (w : W) (γ : B →₀ ℝ) : γ ∈ D2.ZK cs Set.univ w ↔
    γ ∈ roots cs ∧ (∀ x, σ cs w x = x → E1.formP M γ x = 0) ∧ ∀ x, σ cs w x = -x → E1.formP M γ x = 0 := by
  unfold D2.ZK D2.rootsK D2.VK
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨h1, fun x hx => by rw [fP, h2 x ((mem_fixK cs w 1 x).2 (by rw [hx, one_smul])), mul_zero], fun x hx => by rw [fP, h3 x ((mem_fixK cs w (-1) x).2 (by rw [hx, neg_one_smul])), mul_zero]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, by rw [Finsupp.mem_supported]; exact Set.subset_univ _⟩, fun x hx => g0 (h2 x ?_), fun x hx => g0 (h3 x ?_)⟩
    · rw [(mem_fixK cs w 1 x).1 hx, one_smul]
    · rw [(mem_fixK cs w (-1) x).1 hx, neg_one_smul]

theorem roots_image (cs : CoxeterSystem M W) (w : W) : σ cs w '' roots cs = roots cs := by
  refine Set.Subset.antisymm ?_ fun γ hγ => ⟨σ cs w⁻¹ γ, Glue.geometricRepresentation_mem_roots cs _ hγ, HXR5.rep_rep_inv cs w γ⟩
  rintro _ ⟨γ, hγ, rfl⟩; exact Glue.geometricRepresentation_mem_roots cs _ hγ

theorem dex4 [Finite W] (cs : CoxeterSystem M W) (e : B ≃ Fin 4) (hD : REM3.IsDn M 4 e) :
    let a := fun k : Fin 4 => (simpleRoot (e.symm k) : B →₀ ℝ); let s := fun k : Fin 4 => cs.simple (e.symm k)
    let w := s 0 * s 2 * (s 1 * s 2 * s 3 * s 1)
    let Co := fun T : (B →₀ ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) => T (a 0) = ![1, -1, 0, 0] ∧ T (a 1) = ![0, 1, -1, 0] ∧ T (a 2) = ![0, 0, 1, -1] ∧ T (a 3) = ![0, 0, 1, 1]
    (∃ T, Co T) ∧ ∀ T, Co T →
      (∀ x y, E1.formP M x y = ∑ k, T x k * T y k) ∧ (∀ g, (∀ x, T (σ cs g x) = ![-T x 1, T x 0, -T x 3, T x 2]) ↔ g = w) ∧
      (∀ x, σ cs (w * w) x = -x) ∧ (∀ x, σ cs w x = x → x = 0) ∧ (∀ x, σ cs w x = -x → x = 0) ∧
      P3RF.nonreal cs w = 2 * 2 ∧ PRINTBR.reflLen cs (w * w) = 4 ∧
      D2.ZK cs Set.univ w = roots cs ∧ IsD4Sys M (roots cs) (a 1) (a 0) (a 2) (a 3) ∧ D2.IsOddComp cs Set.univ w (roots cs) := by
  intro a s w Co
  have hG := gram hD u4 u4g
  constructor
  · obtain ⟨T, hT⟩ := exT cs e (fun i k => (u4 i k : ℝ)) hG
    refine ⟨T, (hT 0).trans ?_, (hT 1).trans ?_, (hT 2).trans ?_, (hT 3).trans ?_⟩ <;> (funext k; fin_cases k <;> simp [u4])
  · rintro T ⟨h0, h1, h2, h3⟩
    have hT : ∀ i k, T (simpleRoot (e.symm i)) k = u4 i k := by
      intro i k
      fin_cases i
      · refine (congrFun h0 k).trans ?_; fin_cases k <;> simp [u4]
      · refine (congrFun h1 k).trans ?_; fin_cases k <;> simp [u4]
      · refine (congrFun h2 k).trans ?_; fin_cases k <;> simp [u4]
      · refine (congrFun h3 k).trans ?_; fin_cases k <;> simp [u4]
    have hf := fcoord (M := M) e (T : (B →₀ ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) fun i j => by
      rw [hG]; exact Finset.sum_congr rfl fun k _ => by rw [LinearEquiv.coe_coe, hT, hT]
    simp only [LinearEquiv.coe_coe] at hf
    have r : ∀ (i : Fin 4) (x : B →₀ ℝ), T (σ cs (s i) x) = T x - (∑ k, T (a i) k * T x k) • T (a i) := fun i x => reflT cs hf _ x
    have hw : ∀ x, T (σ cs w x) = ![-T x 1, T x 0, -T x 3, T x 2] := fun x => by
      change T (σ cs (s 0 * s 2 * (s 1 * s 2 * s 3 * s 1)) x) = _
      simp only [Glue.geometricRepresentation_mul_apply, r, h0, h1, h2, h3, Fin.sum_univ_four]
      funext k
      fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
    have hww : ∀ x, σ cs (w * w) x = -x := fun x => T.injective (by
      rw [Glue.geometricRepresentation_mul_apply, hw, hw, map_neg]; funext k; fin_cases k <;> simp)
    have hz : ∀ x, (∀ k, T x k = 0) → x = 0 := fun x hx => T.map_eq_zero_iff.1 (funext hx)
    have h5 : ∀ x, σ cs w x = x → x = 0 := fun x hx => hz x fun k => by
      have q := hw x; rw [hx] at q
      have q0 := congrFun q 0; have q1 := congrFun q 1; have q2 := congrFun q 2; have q3 := congrFun q 3
      simp at q0 q1 q2 q3
      fin_cases k <;> simp <;> linarith
    have h6 : ∀ x, σ cs w x = -x → x = 0 := fun x hx => hz x fun k => by
      have q := hw x; rw [hx, map_neg] at q
      have q0 := congrFun q 0; have q1 := congrFun q 1; have q2 := congrFun q 2; have q3 := congrFun q 3
      simp at q0 q1 q2 q3
      fin_cases k <;> simp <;> linarith
    obtain ⟨-, -, hev, hdim⟩ := P3RF.unitProof_P3RF.1 B W M cs w
    have hb1 : PRINTBR.fixSp cs w = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => h5 x (sub_eq_zero.1 (LinearMap.mem_ker.1 hx))
    have hb2 : P3RF.fixNeg cs w = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => h6 x (eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.1 hx))
    rw [hb1, hb2, finrank_bot, Fintype.card_congr e, Fintype.card_fin] at hdim
    obtain ⟨m, hm⟩ := hev
    have hZ : D2.ZK cs Set.univ w = roots cs := Set.ext fun γ => by
      rw [mem_ZK]
      exact ⟨fun h => h.1, fun h => ⟨h, fun x hx => by rw [h5 x hx, fP, map_zero, mul_zero], fun x hx => by rw [h6 x hx, fP, map_zero, mul_zero]⟩⟩
    have hne : ∀ i j : Fin 4, i ≠ j → a i ≠ a j := fun i j hij h => hij (by
      have := DFunLike.congr_fun h (e.symm i)
      by_contra hc
      rw [show a i (e.symm i) = 1 from Finsupp.single_eq_same, show a j (e.symm i) = 0 from Finsupp.single_eq_of_ne (fun h => hc (e.symm.injective h))] at this
      exact one_ne_zero this)
    have hfa : ∀ i j : Fin 4, E1.formP M (a i) (a j) = if i = j then 2 else if REM3.DnAdj 4 (i + 1) (j + 1) then -1 else 0 := fmD hD
    have hS : IsD4Sys M (roots cs) (a 1) (a 0) (a 2) (a 3) := by
      refine ⟨⟨?_, four_li fun k k₁ k₂ k₃ h => ?_, fun γ hγ => ?_⟩, fun γ hγ => by rw [fP, D2Aux.root_form_self cs hγ, mul_one],
        ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact D2Aux.simpleRoot_mem_roots' cs _
      · have q := congrArg T h
        rw [map_zero, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1, h2, h3] at q
        have q0 := congrFun q 0; have q1 := congrFun q 1; have q2 := congrFun q 2; have q3 := congrFun q 3
        simp at q0 q1 q2 q3
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · have hx := expand e γ
        rw [Fin.sum_univ_four] at hx
        rcases (Glue.root_nonneg_or_nonpos cs γ hγ).1 with h | h
        · refine four_comb (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (h (e.symm 1)) (h (e.symm 0)) (h (e.symm 2)) (h (e.symm 3)) (Or.inl ?_)
          refine hx.trans ?_; abel
        · refine four_comb (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (neg_nonneg.2 (h (e.symm 1))) (neg_nonneg.2 (h (e.symm 0)))
            (neg_nonneg.2 (h (e.symm 2))) (neg_nonneg.2 (h (e.symm 3))) (Or.inr ?_)
          refine hx.trans ?_; simp only [neg_smul]; abel
      all_goals exact (hfa _ _).trans (by simp [REM3.DnAdj])
    refine ⟨hf, fun g => ⟨fun h => rep_eq cs fun x => T.injective ((h x).trans (hw x).symm), fun h => by rw [h]; exact hw⟩, hww, h5, h6, by omega, ?_, hZ, hS, ?_⟩
    · rw [P3RF.unitProof_P3RF.2 B W M cs w]; omega
    · refine ⟨by rw [hZ]; exact d4_comp hS, d4_branch hS, roots_image cs w, σ cs w, rep_closure cs w, fun x _ => rfl⟩

/-! ### Type `D₅` -/

theorem intcase : ∀ f : Fin 4 → Fin 3, ∑ k, ((f k : ℤ) - 1) * ((f k : ℤ) - 1) = 2 → ∃ i j : Fin 4, i ≠ j ∧ ∃ s t : Bool,
    ∀ k, (f k : ℤ) - 1 = (if k = i then (if s then 1 else -1) else 0) + if k = j then (if t then 1 else -1) else 0 := by decide +kernel

/-- An integral vector of norm 2 with the last coordinate 0 is `± e_i ± e_j`. -/
theorem shape5 {z : Fin 5 → ℤ} (h : ∑ k, z k * z k = 2) (h4 : z 4 = 0) : ∃ i j : Fin 5, i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 ∧ ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    (fun k => (z k : ℝ)) = s • Pi.single i (1 : ℝ) + t • Pi.single j 1 := by
  rw [Fin.sum_univ_five, h4] at h
  have hb : ∀ k : Fin 4, -1 ≤ z k.castSucc ∧ z k.castSucc ≤ 1 := by
    intro k
    fin_cases k
    · change -1 ≤ z 0 ∧ z 0 ≤ 1
      constructor <;> nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1), mul_self_nonneg (z 2), mul_self_nonneg (z 3)]
    · change -1 ≤ z 1 ∧ z 1 ≤ 1
      constructor <;> nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1), mul_self_nonneg (z 2), mul_self_nonneg (z 3)]
    · change -1 ≤ z 2 ∧ z 2 ≤ 1
      constructor <;> nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1), mul_self_nonneg (z 2), mul_self_nonneg (z 3)]
    · change -1 ≤ z 3 ∧ z 3 ≤ 1
      constructor <;> nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1), mul_self_nonneg (z 2), mul_self_nonneg (z 3)]
  let f : Fin 4 → Fin 3 := fun k => ⟨(z k.castSucc + 1).toNat, by have := hb k; omega⟩
  have hf : ∀ k, (f k : ℤ) - 1 = z k.castSucc := fun k => by
    have := hb k
    change (((z k.castSucc + 1).toNat : ℕ) : ℤ) - 1 = _
    omega
  obtain ⟨i, j, hij, s, t, hk⟩ := intcase f (by
    simp only [hf]; rw [Fin.sum_univ_four]; change z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 = 2; linarith)
  refine ⟨i.castSucc, j.castSucc, fun h => hij (Fin.castSucc_injective _ h), (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last j).ne, if s then 1 else -1, if t then 1 else -1, by cases s <;> simp, by cases t <;> simp, ?_⟩
  funext k
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.single_apply, Pi.single_apply]
  induction k using Fin.lastCases with
  | last => rw [ite_eq_right (Fin.castSucc_lt_last i).ne', ite_eq_right (Fin.castSucc_lt_last j).ne', show z (Fin.last 4) = 0 from h4]; simp
  | cast k =>
    have h1 := hk k
    rw [hf] at h1
    rw [h1]
    simp only [Fin.castSucc_inj]
    cases s <;> cases t <;> split_ifs <;> push_cast <;> norm_num

theorem comp_unique {Z Γ : Set (B →₀ ℝ)} (h : D2.IsComp M Z Z) (h' : D2.IsComp M Z Γ) : Γ = Z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', rfl⟩ := h'
  have : c' = c := by
    induction c' using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      have hv : (v : B →₀ ℝ) ∈ Subtype.val '' c.supp := hc ▸ v.2
      obtain ⟨v', hv', he⟩ := hv
      rw [Subtype.ext he] at hv'
      exact hv'
  rw [this]; exact hc.symm

theorem sum_root [Finite W] (cs : CoxeterSystem M W) {γ δ : B →₀ ℝ} (hγ : γ ∈ roots cs) (hδ : δ ∈ roots cs) (h : E1.formP M γ δ = -1) : δ + γ ∈ roots cs := by
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs γ) δ = δ - E1.formP M γ δ • γ := F44.Vert.rootRefl_apply cs hγ δ
  rw [h, neg_one_smul, sub_neg_eq_add] at h1
  rw [← h1]
  exact Glue.geometricRepresentation_mem_roots cs _ hδ

set_option maxHeartbeats 4000000 in
theorem dex5 [Finite W] (cs : CoxeterSystem M W) (e : B ≃ Fin 5) (hD : REM3.IsDn M 5 e) :
    let a := fun k : Fin 5 => (simpleRoot (e.symm k) : B →₀ ℝ); let s := fun k : Fin 5 => cs.simple (e.symm k)
    let w := s 0 * s 1 * s 2 * s 3 * s 4
    let Co := fun T : (B →₀ ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) => T (a 0) = ![1, -1, 0, 0, 0] ∧ T (a 1) = ![0, 1, -1, 0, 0] ∧ T (a 2) = ![0, 0, 1, -1, 0] ∧ T (a 3) = ![0, 0, 0, 1, -1] ∧ T (a 4) = ![0, 0, 0, 1, 1]
    (∃ T, Co T) ∧ ∀ T, Co T →
      let Z := D2.ZK cs Set.univ w
      (∀ x y, E1.formP M x y = ∑ k, T x k * T y k) ∧ (∀ g, (∀ x, T (σ cs g x) = ![-T x 3, T x 0, T x 1, T x 2, -T x 4]) ↔ g = w) ∧
      (∀ x, σ cs w x = x → x = 0) ∧ (∀ x, σ cs w x = -x ↔ ∃ t : ℝ, T x = ![0, 0, 0, 0, t]) ∧
      Z = {γ | γ ∈ roots cs ∧ T γ 4 = 0} ∧
      T '' Z = {y | ∃ i j : Fin 5, i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 ∧ ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ y = s • Pi.single i 1 + t • Pi.single j 1} ∧
      T (a 2 + a 3 + a 4) = ![0, 0, 1, 1, 0] ∧ IsD4Sys M Z (a 1) (a 0) (a 2) (a 2 + a 3 + a 4) ∧ D2.IsComp M Z Z ∧ σ cs w '' Z = Z ∧
      (∃ g ∈ Submonoid.closure (D2.refl M '' (Z ∪ {x | ∃ k : Fin 5, k ≠ 4 ∧ T x = Pi.single k 1})), ∀ x ∈ Submodule.span ℝ Z, σ cs w x = g x) ∧
      (¬ ∃ g ∈ Submonoid.closure (D2.refl M '' Z), ∀ x ∈ Submodule.span ℝ Z, σ cs w x = g x) ∧
      (∀ Γ, ¬ D2.IsOddComp cs Set.univ w Γ) ∧ ∀ (χ : Bicolouring cs) (c : Bool), D2.corrK χ c Set.univ w = 0 := by
  intro a s w Co
  have hG := gram hD u5 u5g
  constructor
  · obtain ⟨T, hT⟩ := exT cs e (fun i k => (u5 i k : ℝ)) hG
    refine ⟨T, (hT 0).trans ?_, (hT 1).trans ?_, (hT 2).trans ?_, (hT 3).trans ?_, (hT 4).trans ?_⟩ <;> (funext k; fin_cases k <;> simp [u5])
  · rintro T ⟨h0, h1, h2, h3, h4⟩ Z
    have hT : ∀ i k, T (simpleRoot (e.symm i)) k = u5 i k := by
      intro i k
      fin_cases i
      · refine (congrFun h0 k).trans ?_; fin_cases k <;> simp [u5]
      · refine (congrFun h1 k).trans ?_; fin_cases k <;> simp [u5]
      · refine (congrFun h2 k).trans ?_; fin_cases k <;> simp [u5]
      · refine (congrFun h3 k).trans ?_; fin_cases k <;> simp [u5]
      · refine (congrFun h4 k).trans ?_; fin_cases k <;> simp [u5]
    have hf := fcoord (M := M) e (T : (B →₀ ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) fun i j => by
      rw [hG]; exact Finset.sum_congr rfl fun k _ => by rw [LinearEquiv.coe_coe, hT, hT]
    simp only [LinearEquiv.coe_coe] at hf
    have r : ∀ (i : Fin 5) (x : B →₀ ℝ), T (σ cs (s i) x) = T x - (∑ k, T (a i) k * T x k) • T (a i) := fun i x => reflT cs hf _ x
    have hw : ∀ x, T (σ cs w x) = ![-T x 3, T x 0, T x 1, T x 2, -T x 4] := fun x => by
      change T (σ cs (s 0 * s 1 * s 2 * s 3 * s 4) x) = _
      simp only [Glue.geometricRepresentation_mul_apply, r, h0, h1, h2, h3, h4, Fin.sum_univ_five]
      generalize T x = y
      funext k
      fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring_nf
    have hz : ∀ x, (∀ k, T x k = 0) → x = 0 := fun x hx => T.map_eq_zero_iff.1 (funext hx)
    have h5 : ∀ x, σ cs w x = x → x = 0 := fun x hx => hz x fun k => by
      have q := hw x; rw [hx] at q
      have q0 := congrFun q 0; have q1 := congrFun q 1; have q2 := congrFun q 2; have q3 := congrFun q 3; have q4 := congrFun q 4
      simp at q0 q1 q2 q3 q4
      fin_cases k <;> simp <;> linarith
    have h6 : ∀ x, σ cs w x = -x ↔ ∃ t : ℝ, T x = ![0, 0, 0, 0, t] := fun x => by
      constructor
      · intro hx
        refine ⟨T x 4, ?_⟩
        have q := hw x; rw [hx, map_neg] at q
        have q0 := congrFun q 0; have q1 := congrFun q 1; have q2 := congrFun q 2; have q3 := congrFun q 3
        simp at q0 q1 q2 q3
        funext k; fin_cases k <;> simp <;> linarith
      · rintro ⟨t, ht⟩
        apply T.injective
        rw [hw, map_neg, ht]
        funext k; fin_cases k <;> simp
    have hZ : Z = {γ | γ ∈ roots cs ∧ T γ 4 = 0} := Set.ext fun γ => by
      refine (mem_ZK cs w γ).trans ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun x hx => by rw [h5 x hx, fP, map_zero, mul_zero], fun x hx => ?_⟩⟩
      · have q := h.2.2 (T.symm ![0, 0, 0, 0, 1]) ((h6 _).2 ⟨1, T.apply_symm_apply _⟩)
        rw [hf, T.apply_symm_apply, Fin.sum_univ_five] at q
        simpa using q
      · obtain ⟨t, ht⟩ := (h6 x).1 hx
        rw [hf, ht, Fin.sum_univ_five, h.2]; simp
    have hshape : ∀ γ ∈ Z, ∃ i j : Fin 5, i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 ∧ ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ T γ = s • Pi.single i 1 + t • Pi.single j 1 := fun γ hγ => by
      rw [hZ] at hγ
      obtain ⟨z, hz1, hz2⟩ := intT cs hf e u5 hT hγ.1
      obtain ⟨i, j, hij, hi, hj, s, t, hs, ht, he⟩ := shape5 hz2 (by have := hz1 4; rw [hγ.2] at this; exact_mod_cast this.symm)
      exact ⟨i, j, hij, hi, hj, s, t, hs, ht, (funext hz1).trans he⟩
    -- the roots in coordinates
    let R : Set (Fin 5 → ℝ) := {y | ∃ γ ∈ roots cs, T γ = y}
    let E : Fin 5 → Fin 5 → ℝ := fun i => Pi.single i 1
    have Rneg : ∀ y ∈ R, -y ∈ R := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨-γ, (Glue.neg_mem_roots_iff cs γ).2 hγ, map_neg _ _⟩
    have Radd : ∀ y ∈ R, ∀ z ∈ R, ∑ k, z k * y k = -1 → y + z ∈ R := by
      rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ h
      exact ⟨γ + δ, sum_root cs hδ hγ (by rw [hf]; exact h), map_add _ _ _⟩
    have a01 : E 0 - E 1 ∈ R := ⟨a 0, D2Aux.simpleRoot_mem_roots' cs _, h0.trans (by funext k; fin_cases k <;> simp [E, Pi.single_apply])⟩
    have a12 : E 1 - E 2 ∈ R := ⟨a 1, D2Aux.simpleRoot_mem_roots' cs _, h1.trans (by funext k; fin_cases k <;> simp [E, Pi.single_apply])⟩
    have a23 : E 2 - E 3 ∈ R := ⟨a 2, D2Aux.simpleRoot_mem_roots' cs _, h2.trans (by funext k; fin_cases k <;> simp [E, Pi.single_apply])⟩
    have a34 : E 3 - E 4 ∈ R := ⟨a 3, D2Aux.simpleRoot_mem_roots' cs _, h3.trans (by funext k; fin_cases k <;> simp [E, Pi.single_apply])⟩
    have b34 : E 3 + E 4 ∈ R := ⟨a 4, D2Aux.simpleRoot_mem_roots' cs _, h4.trans (by funext k; fin_cases k <;> simp [E, Pi.single_apply])⟩
    have a02 : E 0 - E 2 ∈ R := by
      have := Radd _ a01 _ a12 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [sub_add_sub_cancel] at this
    have a03 : E 0 - E 3 ∈ R := by
      have := Radd _ a02 _ a23 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [sub_add_sub_cancel] at this
    have a13 : E 1 - E 3 ∈ R := by
      have := Radd _ a12 _ a23 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [sub_add_sub_cancel] at this
    have b24 : E 2 + E 4 ∈ R := by
      have := Radd _ a23 _ b34 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [show E 2 - E 3 + (E 3 + E 4) = E 2 + E 4 by abel] at this
    have b23 : E 2 + E 3 ∈ R := by
      have := Radd _ b24 _ a34 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [show E 2 + E 4 + (E 3 - E 4) = E 2 + E 3 by abel] at this
    have b13 : E 1 + E 3 ∈ R := by
      have := Radd _ a12 _ b23 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [show E 1 - E 2 + (E 2 + E 3) = E 1 + E 3 by abel] at this
    have b12 : E 1 + E 2 ∈ R := by
      have := Radd _ b13 _ a23 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [show E 1 + E 3 + (E 2 - E 3) = E 1 + E 2 by abel] at this
    have b03 : E 0 + E 3 ∈ R := by
      have := Radd _ a01 _ b13 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [show E 0 - E 1 + (E 1 + E 3) = E 0 + E 3 by abel] at this
    have b02 : E 0 + E 2 ∈ R := by
      have := Radd _ b03 _ a23 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [show E 0 + E 3 + (E 2 - E 3) = E 0 + E 2 by abel] at this
    have b01 : E 0 + E 1 ∈ R := by
      have := Radd _ b02 _ a12 (by simp [E, Fin.sum_univ_five, Pi.single_apply]); rwa [show E 0 + E 2 + (E 1 - E 2) = E 0 + E 1 by abel] at this
    have symD : ∀ i j, E i - E j ∈ R → E j - E i ∈ R := fun i j h => by have := Rneg _ h; rwa [neg_sub] at this
    have symS : ∀ i j, E i + E j ∈ R → E j + E i ∈ R := fun i j h => by rwa [add_comm] at h
    have both : ∀ i j : Fin 5, i ≠ j → i ≠ 4 → j ≠ 4 → E i - E j ∈ R ∧ E i + E j ∈ R := by
      intro i j
      match i, j with
      | 0, 0 => exact fun h => absurd rfl h
      | 1, 1 => exact fun h => absurd rfl h
      | 2, 2 => exact fun h => absurd rfl h
      | 3, 3 => exact fun h => absurd rfl h
      | 4, _ => exact fun _ h => absurd rfl h
      | 0, 4 => exact fun _ _ h => absurd rfl h
      | 1, 4 => exact fun _ _ h => absurd rfl h
      | 2, 4 => exact fun _ _ h => absurd rfl h
      | 3, 4 => exact fun _ _ h => absurd rfl h
      | 0, 1 => exact fun _ _ _ => ⟨a01, b01⟩
      | 0, 2 => exact fun _ _ _ => ⟨a02, b02⟩
      | 0, 3 => exact fun _ _ _ => ⟨a03, b03⟩
      | 1, 2 => exact fun _ _ _ => ⟨a12, b12⟩
      | 1, 3 => exact fun _ _ _ => ⟨a13, b13⟩
      | 2, 3 => exact fun _ _ _ => ⟨a23, b23⟩
      | 1, 0 => exact fun _ _ _ => ⟨symD _ _ a01, symS _ _ b01⟩
      | 2, 0 => exact fun _ _ _ => ⟨symD _ _ a02, symS _ _ b02⟩
      | 3, 0 => exact fun _ _ _ => ⟨symD _ _ a03, symS _ _ b03⟩
      | 2, 1 => exact fun _ _ _ => ⟨symD _ _ a12, symS _ _ b12⟩
      | 3, 1 => exact fun _ _ _ => ⟨symD _ _ a13, symS _ _ b13⟩
      | 3, 2 => exact fun _ _ _ => ⟨symD _ _ a23, symS _ _ b23⟩
    have hTZ : T '' Z = {y | ∃ i j : Fin 5, i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 ∧ ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ y = s • Pi.single i 1 + t • Pi.single j 1} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨γ, hγ, rfl⟩; exact hshape γ hγ
      · rintro y ⟨i, j, hij, hi, hj, s, t, hs, ht, rfl⟩
        have key : s • E i + t • E j ∈ R := by
          obtain ⟨p1, p2⟩ := both i j hij hi hj
          obtain ⟨p3, -⟩ := both j i hij.symm hj hi
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · rw [one_smul, one_smul]; exact p2
          · rw [one_smul, neg_one_smul, ← sub_eq_add_neg]; exact p1
          · rw [one_smul, neg_one_smul, neg_add_eq_sub]; exact p3
          · rw [neg_one_smul, neg_one_smul, ← neg_add]; exact Rneg _ p2
        obtain ⟨γ, hγ, he⟩ := key
        refine ⟨γ, ?_, he⟩
        rw [hZ]
        exact ⟨hγ, by rw [he]; simp [E, Pi.single_apply, hi.symm, hj.symm]⟩
    have hδ : T (a 2 + a 3 + a 4) = ![0, 0, 1, 1, 0] := by
      rw [map_add, map_add, h2, h3, h4]; funext k; fin_cases k <;> simp <;> norm_num
    have mZ : ∀ γ, T γ ∈ T '' Z → γ ∈ Z := fun γ ⟨γ', h, he⟩ => T.injective he ▸ h
    have z0 : a 0 ∈ Z := by rw [hZ]; exact ⟨D2Aux.simpleRoot_mem_roots' cs _, by rw [h0]; simp⟩
    have z1 : a 1 ∈ Z := by rw [hZ]; exact ⟨D2Aux.simpleRoot_mem_roots' cs _, by rw [h1]; simp⟩
    have z2 : a 2 ∈ Z := by rw [hZ]; exact ⟨D2Aux.simpleRoot_mem_roots' cs _, by rw [h2]; simp⟩
    have z3 : a 2 + a 3 + a 4 ∈ Z := mZ _ (by
      rw [hTZ, hδ]; exact ⟨2, 3, by decide, by decide, by decide, 1, 1, Or.inl rfl, Or.inl rfl, by funext k; fin_cases k <;> simp [Pi.single_apply]⟩)
    have hS : IsD4Sys M Z (a 1) (a 0) (a 2) (a 2 + a 3 + a 4) := by
      have ne : ∀ x y : B →₀ ℝ, ∀ k, T x k ≠ T y k → x ≠ y := fun x y k h h' => h (by rw [h'])
      have n1 : a 1 ≠ a 0 := ne _ _ 0 (by rw [h0, h1]; simp)
      have n2 : a 1 ≠ a 2 := ne _ _ 1 (by rw [h2, h1]; simp)
      have n3 : a 1 ≠ a 2 + a 3 + a 4 := ne _ _ 1 (by rw [hδ, h1]; simp)
      have n4 : a 0 ≠ a 2 := ne _ _ 0 (by rw [h0, h2]; simp)
      have n5 : a 0 ≠ a 2 + a 3 + a 4 := ne _ _ 0 (by rw [h0, hδ]; simp)
      have n6 : a 2 ≠ a 2 + a 3 + a 4 := ne _ _ 3 (by rw [h2, hδ]; simp; norm_num)
      refine ⟨⟨?_, four_li fun k k₁ k₂ k₃ h => ?_, fun γ hγ => ?_⟩, fun γ hγ => by rw [fP, D2Aux.root_form_self cs (hZ ▸ hγ).1, mul_one],
        ⟨n1, n2, n3, n4, n5, n6⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [z1, z0, z2, z3]
      · have q := congrArg T h
        rw [map_zero, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1, h2, hδ] at q
        have q0 := congrFun q 0; have q1 := congrFun q 1; have q2 := congrFun q 2; have q3 := congrFun q 3
        simp at q0 q1 q2 q3
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · obtain ⟨i, j, hij, hi, hj, s, t, hs, ht, he⟩ := hshape γ hγ
        have hγ4 : T γ 4 = 0 := (hZ ▸ hγ).2
        have comb : γ = (T γ 0 + T γ 1) • a 1 + T γ 0 • a 0 + ((T γ 0 + T γ 1 + T γ 2 - T γ 3) / 2) • a 2 + ((T γ 0 + T γ 1 + T γ 2 + T γ 3) / 2) • (a 2 + a 3 + a 4) := T.injective (by
          rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1, h2, hδ]
          funext k; fin_cases k <;> simp <;> first | ring1 | linarith [hγ4])
        have sg : (0 ≤ T γ 0 + T γ 1 ∧ 0 ≤ T γ 0 ∧ 0 ≤ (T γ 0 + T γ 1 + T γ 2 - T γ 3) / 2 ∧ 0 ≤ (T γ 0 + T γ 1 + T γ 2 + T γ 3) / 2) ∨
            (T γ 0 + T γ 1 ≤ 0 ∧ T γ 0 ≤ 0 ∧ (T γ 0 + T γ 1 + T γ 2 - T γ 3) / 2 ≤ 0 ∧ (T γ 0 + T γ 1 + T γ 2 + T γ 3) / 2 ≤ 0) := by
          rw [he]
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact absurd rfl hi | exact absurd rfl hj |
            (rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> first | (left; norm_num [Pi.single_apply]; done) | (right; norm_num [Pi.single_apply]; done))
        rcases sg with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
        · exact four_comb n1 n2 n3 n4 n5 n6 g1 g2 g3 g4 (Or.inl comb)
        · refine four_comb n1 n2 n3 n4 n5 n6 (neg_nonneg.2 g1) (neg_nonneg.2 g2) (neg_nonneg.2 g3) (neg_nonneg.2 g4) (Or.inr (comb.trans ?_))
          simp only [neg_smul]; abel
      all_goals (rw [hf, Fin.sum_univ_five]; simp only [h0, h1, h2, hδ]; simp)
    have hC := d4_comp hS
    have hwZ : σ cs w '' Z = Z := by
      have hs : ∀ γ ∈ Z, σ cs w γ ∈ Z := fun γ hγ => by
        rw [hZ] at hγ ⊢; exact ⟨Glue.geometricRepresentation_mem_roots cs _ hγ.1, by rw [hw, show (![-T γ 3, T γ 0, T γ 1, T γ 2, -T γ 4] : Fin 5 → ℝ) 4 = -T γ 4 from rfl, hγ.2, neg_zero]⟩
      refine Set.Subset.antisymm (by rintro _ ⟨γ, hγ, rfl⟩; exact hs γ hγ) fun γ hγ => ⟨σ cs w⁻¹ γ, ?_, HXR5.rep_rep_inv cs w γ⟩
      rw [hZ] at hγ ⊢
      refine ⟨Glue.geometricRepresentation_mem_roots cs _ hγ.1, ?_⟩
      have q := congrFun (hw (σ cs w⁻¹ γ)) 4
      rw [HXR5.rep_rep_inv, hγ.2, show (![-T (σ cs w⁻¹ γ) 3, T (σ cs w⁻¹ γ) 0, T (σ cs w⁻¹ γ) 1, T (σ cs w⁻¹ γ) 2, -T (σ cs w⁻¹ γ) 4] : Fin 5 → ℝ) 4 = -T (σ cs w⁻¹ γ) 4 from rfl] at q
      linarith
    have hsp4 : ∀ x ∈ Submodule.span ℝ Z, T x 4 = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hZ ▸ hx).2
      | zero => rw [map_zero]; rfl
      | add x y _ _ hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, Pi.smul_apply, hx, smul_zero]
    have hrr : ∀ γ ∈ roots cs, ∀ x, T (D2.refl M γ x) = T x - (∑ k, T γ k * T x k) • T γ := fun γ hγ x => by rw [refl_eq cs hγ, map_sub, map_smul, hf]
    have hno : ¬ ∃ g ∈ Submonoid.closure (D2.refl M '' Z), ∀ x ∈ Submodule.span ℝ Z, σ cs w x = g x := by
      rintro ⟨g, hg, h⟩
      have inv : ∀ x, T (g x) 0 * T (g x) 1 * T (g x) 2 * T (g x) 3 = T x 0 * T x 1 * T x 2 * T x 3 := by
        clear h
        induction hg using Submonoid.closure_induction with
        | mem g hg =>
          obtain ⟨γ, hγ, rfl⟩ := hg
          intro x
          obtain ⟨i, j, hij, hi, hj, s, t, hs, ht, he⟩ := hshape γ hγ
          rw [hrr γ (hZ ▸ hγ).1, he]
          generalize T x = y
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact absurd rfl hi | exact absurd rfl hj |
            (rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [Pi.single_apply, Fin.sum_univ_five] <;> first | ring1 | (ring_nf; tauto))
        | one => intro x; rfl
        | mul g g' _ _ hg hg' => intro x; rw [Module.End.mul_apply, hg, hg']
      have hx : T (T.symm ![1, 1, 1, 1, 0]) = ![1, 1, 1, 1, 0] := T.apply_symm_apply _
      have hx' : T.symm ![1, 1, 1, 1, 0] ∈ Submodule.span ℝ Z := by
        have : T.symm ![1, 1, 1, 1, 0] = (2 : ℝ) • a 1 + (1 : ℝ) • a 0 + (1 : ℝ) • a 2 + (2 : ℝ) • (a 2 + a 3 + a 4) := T.injective (by
          rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1, h2, hδ]; funext k; fin_cases k <;> simp <;> norm_num)
        rw [this]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span z1)) (Submodule.smul_mem _ _ (Submodule.subset_span z0)))
          (Submodule.smul_mem _ _ (Submodule.subset_span z2))) (Submodule.smul_mem _ _ (Submodule.subset_span z3))
      have q := inv (T.symm ![1, 1, 1, 1, 0])
      rw [← h _ hx', hw, hx] at q
      simp at q
      norm_num at q
    have hodd : ∀ Γ, ¬ D2.IsOddComp cs Set.univ w Γ := fun Γ h => by
      have : Γ = Z := comp_unique hC h.1
      subst this
      exact hno h.2.2.2
    refine ⟨hf, fun g => ⟨fun h => rep_eq cs fun x => T.injective ((h x).trans (hw x).symm), fun h => by rw [h]; exact hw⟩, h5, h6, hZ, hTZ, hδ, hS, hC, hwZ, ?_, hno, hodd, fun χ c => ?_⟩
    · let v : B →₀ ℝ := T.symm (Pi.single 3 1)
      have hv : T v = Pi.single 3 1 := T.apply_symm_apply _
      have mem : ∀ γ ∈ Z, D2.refl M γ ∈ Submonoid.closure (D2.refl M '' (Z ∪ {x | ∃ k : Fin 5, k ≠ 4 ∧ T x = Pi.single k 1})) := fun γ h => Submonoid.subset_closure ⟨γ, Or.inl h, rfl⟩
      have hvv : CoxeterMatrix.geometricForm M v v = 1 / 2 := by
        have := hf v v; rw [hv, fP] at this; simp [Fin.sum_univ_five, Pi.single_apply] at this; linarith
      have rv : ∀ x, T (D2.refl M v x) = T x - (2 * T x 3) • Pi.single 3 1 := fun x => by
        have h1 : 2 * CoxeterMatrix.geometricForm M v x = T x 3 := by
          have := hf v x; rw [hv, fP] at this; rw [this]; simp [Fin.sum_univ_five, Pi.single_apply]
        unfold D2.refl
        rw [hvv]
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_smul]
        rw [map_sub, map_smul, hv, ← h1]; congr 2; ring
      refine ⟨D2.refl M (a 0) * D2.refl M (a 1) * D2.refl M (a 2) * D2.refl M v, Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (mem _ z0) (mem _ z1)) (mem _ z2))
        (Submonoid.subset_closure ⟨v, Or.inr ⟨3, by decide, hv⟩, rfl⟩), fun x hx => T.injective ?_⟩
      have hx4 := hsp4 x hx
      rw [hw, hx4]
      simp only [Module.End.mul_apply, hrr _ (hZ ▸ z0).1, hrr _ (hZ ▸ z1).1, hrr _ (hZ ▸ z2).1, rv, h0, h1, h2, Fin.sum_univ_five]
      generalize T x = y at hx4 ⊢
      funext k
      fin_cases k <;> simp [Matrix.vecHead, Matrix.vecTail, Pi.single_apply] <;> first | ring1 | exact hx4.symm
    · unfold D2.corrK
      refine finsum_eq_zero_of_forall_eq_zero fun Γ => ?_
      have : IsEmpty (D2.IsOddComp cs Set.univ w Γ) := ⟨hodd Γ⟩
      exact finsum_of_isEmpty _

theorem unitProof_DEX : UNIT_DEX := ⟨fun B W _ M _ _ cs e hD => dex4 cs e hD, fun B W _ M _ _ cs e hD => dex5 cs e hD⟩

end Dex

/-! ## Part 3 -/

section Sq

open F1 F16 F18 HXRF RHOP
open scoped Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Section 5, the example in type `E₆` (Bourbaki numbering, node `k` of the print is `ν.symm (k - 1)`), `P = {2, 3, 4, 5}`, `V'` the span of
`α₂, …, α₅`, `w = s₂ s₄ s₅ s₂ s₄ s₃`: in the coordinates `ε₁, …, ε₄` of type `D₄` on `V'` (`α₃ = ε₁ - ε₂`, `α₄ = ε₂ - ε₃`, `α₂ = ε₃ - ε₄`,
`α₅ = ε₃ + ε₄`) the element `w` has the two negative cycles `ε₁ ↦ -ε₂ ↦ -ε₁` and `ε₃ ↦ ε₄ ↦ -ε₃` of length 2, and it is one of the 12 elements
`g` of `W_P` with `g² = -1` on `V'`. -/
def UNIT_D4SQ : Prop :=
  ∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 6), REM3.IsE6 Q.M ν →
    let a := fun k : Fin 6 => (simpleRoot (ν.symm k) : Q.B →₀ ℝ)
    let s := fun k : Fin 6 => Q.cs.simple (ν.symm k)
    let ρ := CoxeterSystem.geometricRepresentation Q.cs
    let P : Set Q.B := {i | ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4}
    let V' := Submodule.span ℝ ({a 1, a 2, a 3, a 4} : Set (Q.B →₀ ℝ))
    let w := s 1 * s 3 * s 4 * s 1 * s 3 * s 2
    let X : Set Q.G := {g | g ∈ parabolic Q.cs P ∧ ∀ v ∈ V', ρ (g ^ 2) v = -v}
    (∃ ε : Fin 4 → (Q.B →₀ ℝ), (∀ i, ε i ∈ V') ∧ (∀ i j, E1.formP Q.M (ε i) (ε j) = if i = j then 1 else 0) ∧
      (a 2 = ε 0 - ε 1 ∧ a 3 = ε 1 - ε 2 ∧ a 1 = ε 2 - ε 3 ∧ a 4 = ε 2 + ε 3) ∧
      ρ w (ε 0) = -ε 1 ∧ ρ w (ε 1) = ε 0 ∧ ρ w (ε 2) = ε 3 ∧ ρ w (ε 3) = -ε 2) ∧
    w ∈ X ∧ X.ncard = 12

theorem fmE {Q : CoxFactor} {ν : Q.B ≃ Fin 6} (h : REM3.IsE6 Q.M ν) (i j : Fin 6) :
    E1.formP Q.M (simpleRoot (ν.symm i)) (simpleRoot (ν.symm j)) = if i = j then 2 else if REM3.E6Adj (i + 1) (j + 1) then -1 else 0 := by
  have h1 : E1.formP Q.M (simpleRoot (ν.symm i)) (simpleRoot (ν.symm j)) = 2 * -Real.cos (Real.pi / Q.M (ν.symm i) (ν.symm j)) :=
    congrArg (2 * ·) (Glue.geometricForm_simpleRoot_simpleRoot _ _)
  rw [h1, h]
  simp only [ν.symm.injective.eq_iff, ν.apply_symm_apply]
  split_ifs
  · push_cast; rw [div_one, Real.cos_pi]; norm_num
  · push_cast; rw [Real.cos_pi_div_three]; norm_num
  · push_cast; rw [Real.cos_pi_div_two]; norm_num

theorem count12 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (P : Set B) (f : Fin 4 → B) (hf : Function.Injective f)
    (hP : ∀ i, i ∈ P ↔ ∃ k, f k = i) (hm : ∀ k l, M (f k) (f l) = REM3.mD4 k l) :
    {g : W | g ∈ F13.parabolic cs P ∧ ∀ v ∈ Submodule.span ℝ (Set.range fun k => (F26.simpleRoot (f k) : B →₀ ℝ)), F26.CoxeterSystem.geometricRepresentation cs (g ^ 2) v = -v}.ncard = 12 := by
  let f' : Fin 4 → P := fun k => ⟨f k, (hP _).2 ⟨k, rfl⟩⟩
  have hf' : Function.Bijective f' := ⟨fun k l h => hf (congrArg Subtype.val h), fun ⟨i, hi⟩ => by obtain ⟨k, rfl⟩ := (hP i).1 hi; exact ⟨k, rfl⟩⟩
  let ν := (Equiv.ofBijective f' hf').symm
  have hν : ∀ k, ν.symm k = f' k := fun k => rfl
  let cs' := F13.Para.paraSystem cs P
  have hpar : P3LK.Par cs cs' Subtype.val (F13.parabolic cs P).subtype := ⟨Subtype.val_injective, fun _ _ => rfl, fun k => F13.Para.paraSystem_simple cs P k⟩
  have hD := REM3.unitProof_D4SQ P (F13.parabolic cs P) (F13.restrictMatrix M P) cs' ν (fun k l => by rw [hν, hν]; exact hm k l)
  have hE : ∀ x : P →₀ ℝ, P3LK.E Subtype.val x ∈ Submodule.span ℝ (Set.range fun k => (F26.simpleRoot (f k) : B →₀ ℝ)) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single i r =>
      obtain ⟨k, hk⟩ := hf'.2 i
      have h1 : (Finsupp.single i r : P →₀ ℝ) = r • F26.simpleRoot i := by unfold F26.simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ?_⟩)
      rw [← hk]; exact (P3LK.E_simple (Subtype.val : P → B) (f' k)).symm
  have hE' : ∀ v ∈ Submodule.span ℝ (Set.range fun k => (F26.simpleRoot (f k) : B →₀ ℝ)), ∃ x : P →₀ ℝ, P3LK.E Subtype.val x = v := by
    intro v hv
    have : Submodule.span ℝ (Set.range fun k => (F26.simpleRoot (f k) : B →₀ ℝ)) ≤ LinearMap.range (P3LK.E (Subtype.val : P → B)) :=
      Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨F26.simpleRoot (f' k), P3LK.E_simple _ _⟩)
    exact this hv
  rw [← hD, ← Set.ncard_image_of_injective _ (Subtype.val_injective : Function.Injective (Subtype.val : F13.parabolic cs P → W))]
  congr 1
  ext g
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨⟨g, hg⟩, fun x => hpar.E_inj ?_, rfl⟩
    have h1 := hpar.gr (⟨g, hg⟩ ^ 2) x
    refine h1.symm.trans ?_
    rw [map_neg]
    exact h _ (hE x)
  · rintro ⟨g', h, rfl⟩
    refine ⟨g'.2, fun v hv => ?_⟩
    obtain ⟨x, rfl⟩ := hE' v hv
    have h1 := hpar.gr (g' ^ 2) x
    refine h1.trans ?_
    rw [← map_neg]
    exact congrArg _ (h x)

theorem unitProof_D4SQ : UNIT_D4SQ := by
  intro Q ν h a s ρ P V' w X
  obtain ⟨⟨-, e1, e2, e3, e4, -, hsq⟩, ⟨-, -, -, -, -, -, -, -, hpar, -⟩, -, -⟩ := REM3.unitProof_E6 Q ν h
  have m1 : a 1 ∈ V' := Submodule.subset_span (Or.inl rfl)
  have m2 : a 2 ∈ V' := Submodule.subset_span (Or.inr (Or.inl rfl))
  have m3 : a 3 ∈ V' := Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
  have m4 : a 4 ∈ V' := Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨?_, ⟨hpar, fun v hv => by rw [pow_two]; exact hsq v hv⟩, ?_⟩
  · let c : Fin 4 → (Q.B →₀ ℝ) := ![a 2 + a 3 + (1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4, a 3 + (1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4, (1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4, (-1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4]
    have c0 : c 0 = a 2 + a 3 + (1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4 := rfl
    have c1 : c 1 = a 3 + (1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4 := rfl
    have c2 : c 2 = (1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4 := rfl
    have c3 : c 3 = (-1 / 2 : ℝ) • a 1 + (1 / 2 : ℝ) • a 4 := rfl
    have e1' : ρ w (a 1) = a 4 := e1
    have e2' : ρ w (a 2) = -(a 1 + a 2 + (2 : ℝ) • a 3 + a 4) := e2
    have e3' : ρ w (a 3) = a 1 + a 2 + a 3 := e3
    have e4' : ρ w (a 4) = -a 1 := e4
    refine ⟨c, fun i => ?_, fun i j => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · fin_cases i
      · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ m2 m3) (Submodule.smul_mem _ _ m1)) (Submodule.smul_mem _ _ m4)
      · exact Submodule.add_mem _ (Submodule.add_mem _ m3 (Submodule.smul_mem _ _ m1)) (Submodule.smul_mem _ _ m4)
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m4)
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m4)
    · have hf : ∀ i j : Fin 6, E1.formP Q.M (a i) (a j) = if i = j then 2 else if REM3.E6Adj (i + 1) (j + 1) then -1 else 0 := fmE h
      have f11 : E1.formP Q.M (a 1) (a 1) = 2 := (hf _ _).trans (by simp)
      have f22 : E1.formP Q.M (a 2) (a 2) = 2 := (hf _ _).trans (by simp)
      have f33 : E1.formP Q.M (a 3) (a 3) = 2 := (hf _ _).trans (by simp)
      have f44 : E1.formP Q.M (a 4) (a 4) = 2 := (hf _ _).trans (by simp)
      have f12 : E1.formP Q.M (a 1) (a 2) = 0 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f13 : E1.formP Q.M (a 1) (a 3) = -1 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f14 : E1.formP Q.M (a 1) (a 4) = 0 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f23 : E1.formP Q.M (a 2) (a 3) = -1 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f24 : E1.formP Q.M (a 2) (a 4) = 0 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f34 : E1.formP Q.M (a 3) (a 4) = -1 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f21 : E1.formP Q.M (a 2) (a 1) = 0 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f31 : E1.formP Q.M (a 3) (a 1) = -1 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f41 : E1.formP Q.M (a 4) (a 1) = 0 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f32 : E1.formP Q.M (a 3) (a 2) = -1 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f42 : E1.formP Q.M (a 4) (a 2) = 0 := (hf _ _).trans (by simp [REM3.E6Adj])
      have f43 : E1.formP Q.M (a 4) (a 3) = -1 := (hf _ _).trans (by simp [REM3.E6Adj])
      fin_cases i <;> fin_cases j <;> simp only [c, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, REM3.fadd, REM3.faddr, REM3.fsmul, REM3.fsmulr, f11, f22, f33, f44, f12, f13, f14, f23, f24, f34, f21, f31, f41, f32, f42, f43] <;> norm_num
    · rw [c0, c1]; module
    · rw [c1, c2]; module
    · rw [c2, c3]; module
    · rw [c2, c3]; module
    · rw [c0, c1, map_add, map_add, map_add, map_smul, map_smul, e1', e2', e3', e4']; module
    · rw [c0, c1, map_add, map_add, map_smul, map_smul, e1', e3', e4']; module
    · rw [c2, c3, map_add, map_smul, map_smul, e1', e4']; module
    · rw [c2, c3, map_add, map_smul, map_smul, e1', e4']; module
  · have hs : Set.range (fun k => (F26.simpleRoot ((![ν.symm 1, ν.symm 3, ν.symm 2, ν.symm 4] : Fin 4 → Q.B) k) : Q.B →₀ ℝ)) = ({a 1, a 2, a 3, a 4} : Set (Q.B →₀ ℝ)) := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))]
      · rintro (rfl | rfl | rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
    have := count12 Q.cs P ![ν.symm 1, ν.symm 3, ν.symm 2, ν.symm 4] ?_ ?_ ?_
    · rw [hs] at this; exact this
    · intro k l hkl
      fin_cases k <;> fin_cases l <;> first | rfl | exact absurd (ν.symm.injective hkl) (by decide)
    · intro i
      constructor
      · rintro (hi | hi | hi | hi)
        exacts [⟨0, by rw [← ν.symm_apply_apply i, hi]; rfl⟩, ⟨2, by rw [← ν.symm_apply_apply i, hi]; rfl⟩, ⟨1, by rw [← ν.symm_apply_apply i, hi]; rfl⟩, ⟨3, by rw [← ν.symm_apply_apply i, hi]; rfl⟩]
      · rintro ⟨k, rfl⟩
        fin_cases k
        exacts [Or.inl (ν.apply_symm_apply _), Or.inr (Or.inr (Or.inl (ν.apply_symm_apply _))), Or.inr (Or.inl (ν.apply_symm_apply _)), Or.inr (Or.inr (Or.inr (ν.apply_symm_apply _)))]
    · intro k l
      rw [h]
      fin_cases k <;> fin_cases l <;> simp [REM3.E6Adj, REM3.mD4, ν.symm.injective.eq_iff]

end Sq

/-! ## Part 4 -/

section Quad

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The quadrant `Q` of the plane `L` with the signs `c₁`, `c₃` (each `1` or `-1`), in the printed coordinates `y = x₁ α₁ / √2 + x₃ α₃ / √2`. -/
def Qd {B : Type} [Fintype B] (ν : B ≃ Fin 3) (c₁ c₃ : ℝ) : Set (B →₀ ℝ) := {y | ∃ x₁ x₃ : ℝ, 0 ≤ c₁ * x₁ ∧ 0 ≤ c₃ * x₃ ∧ y = REM3.ptL ν x₁ x₃}

/-- The walls of a chamber `D` of `L = Fix(-u)`: the hyperplanes `γ^⊥ ∩ L` of `L`, `γ ∈ Φ_q`, that carry a facet of `D`. -/
def WallsL {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : Set (Set (B →₀ ℝ)) :=
  {H | ∃ γ ∈ R0.PhiQ cs q, H = {y | y ∈ R0B.Lfix cs u ∧ E1.formP M γ y = 0} ∧
    Module.finrank ℝ (Submodule.span ℝ (D ∩ H)) + 1 = Module.finrank ℝ (Submodule.span ℝ (R0B.Lfix cs u))}

/-- The descent walls of the chamber `D` for the base chamber `Db`: the walls of `D` that separate it from `Db`. -/
def DescL {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) : Set (Set (B →₀ ℝ)) :=
  {H | ∃ γ ∈ R0.PhiQ cs q, H = {y | y ∈ R0B.Lfix cs u ∧ E1.formP M γ y = 0} ∧
    Module.finrank ℝ (Submodule.span ℝ (D ∩ H)) + 1 = Module.finrank ℝ (Submodule.span ℝ (R0B.Lfix cs u)) ∧ ∀ x ∈ D, ∀ b ∈ Db, E1.formP M γ x * E1.formP M γ b ≤ 0}

/-- The lines `x₁ = 0` and `x₃ = 0` of `L`. -/
def Ax₁ {B : Type} [Fintype B] (ν : B ≃ Fin 3) : Set (B →₀ ℝ) := {y | ∃ t : ℝ, y = REM3.ptL ν 0 t}
def Ax₃ {B : Type} [Fintype B] (ν : B ≃ Fin 3) : Set (B →₀ ℝ) := {y | ∃ t : ℝ, y = REM3.ptL ν t 0}

/-- The printed sentences on the quadrants, for `J` the class of the colour `true`, `w = s₁ s₃` and the point `q`: `D_q = {x₁ ≥ 0, x₃ ≥ 0} = C₀`;
the chambers of `L` are the four quadrants; each is its own chart (a chart cone, equal to the cone on its chart rays), with the walls `x₁ = 0` and
`x₃ = 0`; with the base `Q₊₊`: `Q₋₊ = s₁ Q₊₊` and `Q₊₋ = s₃ Q₊₊` have the one descent wall `x₁ = 0`, respectively `x₃ = 0`, and `Q₋₋` has both. -/
def Quadrants {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ν : B ≃ Fin 3) (q : B →₀ ℝ) : Prop :=
  let s₁ := cs.simple (ν.symm 0); let s₃ := cs.simple (ν.symm 2); let w := s₁ * s₃
  (R2.Dq χ true q = Qd ν 1 1 ∧ R0.C0 χ true = Qd ν 1 1) ∧
  (∀ D, D3.IsLChamber cs q w D ↔ D = Qd ν 1 1 ∨ D = Qd ν (-1) 1 ∨ D = Qd ν 1 (-1) ∨ D = Qd ν (-1) (-1)) ∧ {D | D3.IsLChamber cs q w D}.ncard = 4 ∧
  (∀ D, D3.IsLChamber cs q w D → R6.IsChartCone χ true q w D ∧ T3R.T2AB2.ConeD χ true q w D = D ∧ WallsL cs q w D = {Ax₁ ν, Ax₃ ν}) ∧
  (σ cs s₁ '' Qd ν 1 1 = Qd ν (-1) 1 ∧ σ cs s₃ '' Qd ν 1 1 = Qd ν 1 (-1)) ∧
  DescL cs q w (Qd ν 1 1) (Qd ν 1 1) = ∅ ∧ DescL cs q w (Qd ν 1 1) (Qd ν (-1) 1) = {Ax₁ ν} ∧ DescL cs q w (Qd ν 1 1) (Qd ν 1 (-1)) = {Ax₃ ν} ∧
  DescL cs q w (Qd ν 1 1) (Qd ν (-1) (-1)) = {Ax₁ ν, Ax₃ ν}

/-- `x₁` and `x₃` as linear forms on the coordinate plane. -/
noncomputable def cx₁ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
noncomputable def cx₃ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

/-- The cells of the quadrant with the signs `c₁`, `c₃` in type `A₃`: the faces of the two cones on the midpoints `(1/√2, 0)`, `(1/√2, 1/√2)` of
`Ω₁ = o₁ ∪ o₀` and `(0, 1/√2)`, `(1/√2, 1/√2)` of `Ω₂ = o₃ ∪ o₀`, moved by the signs. -/
noncomputable def Kc (c₁ c₃ : ℝ) : Finset (Finset (ℝ × ℝ)) :=
  let o₁ : ℝ × ℝ := (c₁ / √2, 0); let o₃ : ℝ × ℝ := (0, c₃ / √2); let o₀ : ℝ × ℝ := (c₁ / √2, c₃ / √2)
  {∅, {o₁}, {o₃}, {o₀}, {o₁, o₀}, {o₃, o₀}}

/-- positive on the forms of the piece and on the descent walls, negative on every other wall
that the piece meets, in general position. -/
def Admissible : Prop :=
  (BASEPT.Xset {cx₁, cx₃} {cx₁ - cx₃} = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < p.1} ∧ BASEPT.IsBase (Kc 1 1) {cx₁, cx₃} ∅ {cx₁ - cx₃} (1, -1) ∧
    BASEPT.Meets {cx₁, cx₃} {cx₁ - cx₃} cx₃ ∧ ¬ BASEPT.Meets {cx₁, cx₃} {cx₁ - cx₃} cx₁ ∧ ((1, -1) : ℝ × ℝ) = (2 * √2) • (1 / √2, 0) - √2 • (1 / √2, 1 / √2)) ∧
  (BASEPT.Xset {cx₁, cx₃} {cx₃ - cx₁} = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2} ∧ BASEPT.IsBase (Kc 1 1) {cx₁, cx₃} ∅ {cx₃ - cx₁} (-1, 1) ∧
    BASEPT.Meets {cx₁, cx₃} {cx₃ - cx₁} cx₁ ∧ ¬ BASEPT.Meets {cx₁, cx₃} {cx₃ - cx₁} cx₃) ∧
  (BASEPT.Xset {-cx₁, cx₃} {cx₃ + cx₁} = {p : ℝ × ℝ | 0 ≤ -p.1 ∧ -p.1 < p.2} ∧ BASEPT.IsBase (Kc (-1) 1) {-cx₁, cx₃} {-cx₁} {cx₃ + cx₁} (-1, 2) ∧
    BASEPT.Meets {-cx₁, cx₃} {cx₃ + cx₁} (-cx₁) ∧ ¬ BASEPT.Meets {-cx₁, cx₃} {cx₃ + cx₁} cx₃) ∧
  (BASEPT.Xset {-cx₁, cx₃} {-cx₁ - cx₃} = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < -p.1} ∧ BASEPT.IsBase (Kc (-1) 1) {-cx₁, cx₃} {-cx₁} {-cx₁ - cx₃} (-2, -1) ∧
    BASEPT.Meets {-cx₁, cx₃} {-cx₁ - cx₃} cx₃) ∧
  (BASEPT.Xset {cx₁, cx₃} ∅ = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧ BASEPT.IsBase (Kc 1 1) {cx₁, cx₃} ∅ ∅ (-2, -1) ∧
    BASEPT.Meets {cx₁, cx₃} ∅ cx₁ ∧ BASEPT.Meets {cx₁, cx₃} ∅ cx₃)

/-- Section 7, the example with two blocks, type `A₃`, `J = {1, 3}`, `w = s₁ s₃`, `q = -ω₂` and `q = ω₂`: the quadrants, the charts, the walls, the
descent walls and the admissible points. -/
def UNIT_A3D : Prop :=
  (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 3),
    (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mA3 k l) → (∀ k, χ.colour (ν.symm k) = ![true, false, true] k) →
      Quadrants χ ν (-TWM.fundW M (ν.symm 1)) ∧ Quadrants χ ν (TWM.fundW M (ν.symm 1))) ∧ Admissible

/-- The same blocks in type `B₃`: `D_q = C₀` and the four quadrant charts are as in `A₃`. -/
def UNIT_B3D : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 3),
    (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mB3 k l) → (∀ k, χ.colour (ν.symm k) = ![true, false, true] k) →
      Quadrants χ ν (-TWM.fundW M (ν.symm 1)) ∧ Quadrants χ ν (TWM.fundW M (ν.symm 1))

/-- `x` lies on the closed side of the sign of `r`. -/
def cnd (r x : ℝ) : Prop := (r = 0 → x = 0) ∧ (0 < r → 0 ≤ x) ∧ (r < 0 → x ≤ 0)

theorem cnd_ne {r x : ℝ} (hr : r ≠ 0) : cnd r x ↔ 0 ≤ r * x := by
  unfold cnd
  rcases lt_or_gt_of_ne hr with h | h
  · exact ⟨fun h' => mul_nonneg_of_nonpos_of_nonpos h.le (h'.2.2 h), fun h' => ⟨fun h'' => absurd h'' hr, fun h'' => absurd h'' h.not_gt, fun _ => by nlinarith⟩⟩
  · exact ⟨fun h' => mul_nonneg h.le (h'.2.1 h), fun h' => ⟨fun h'' => absurd h'' hr, fun _ => by nlinarith, fun h'' => absurd h'' h.not_gt⟩⟩

theorem cnd_zero {x : ℝ} : cnd 0 x ↔ x = 0 := ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩⟩

theorem cnd_mul {c r x : ℝ} (hc : 0 < c) : cnd (c * r) (c * x) ↔ cnd r x := by
  by_cases hr : r = 0
  · rw [hr, mul_zero, cnd_zero, cnd_zero, mul_eq_zero]; exact ⟨fun h => h.resolve_left hc.ne', Or.inr⟩
  · rw [cnd_ne hr, cnd_ne (mul_ne_zero hc.ne' hr), show c * r * (c * x) = (c * c) * (r * x) by ring]
    exact ⟨fun h => nonneg_of_mul_nonneg_right h (mul_pos hc hc), fun h => mul_nonneg (mul_pos hc hc).le h⟩

theorem cnd_neg {r x : ℝ} : cnd (-r) (-x) ↔ cnd r x := by
  by_cases hr : r = 0
  · rw [hr, neg_zero, cnd_zero, cnd_zero, neg_eq_zero]
  · rw [cnd_ne hr, cnd_ne (neg_ne_zero.2 hr), neg_mul_neg]

theorem tri_cnd {R A : ℝ} {t : SignType} (h : SignType.sign R = t) : ((t = 0 → A = 0) ∧ (t = 1 → 0 ≤ A) ∧ (t = -1 → A ≤ 0)) ↔ cnd R A := by
  rw [← h, sign_eq_zero_iff, sign_eq_one_iff, sign_eq_neg_one_iff]; rfl

structure QF {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ν : B ≃ Fin 3) (q : B →₀ ℝ) : Prop where
  irr : IsIrreducible M
  col : ∀ k, χ.colour (ν.symm k) = ![true, false, true] k
  hL : R0B.Lfix cs (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) = {y | ∃ x₁ x₃, y = REM3.ptL ν x₁ x₃}
  hP : {γ | γ ∈ positiveRoots cs ∧ E1.formP M γ q = 0} = {simpleRoot (ν.symm 0), simpleRoot (ν.symm 2)}
  hS : R0B.Stab cs q = {1, cs.simple (ν.symm 0), cs.simple (ν.symm 2), cs.simple (ν.symm 0) * cs.simple (ν.symm 2)}
  f1 : ∀ x₁ x₃, E1.formP M (simpleRoot (ν.symm 0)) (REM3.ptL ν x₁ x₃) = √2 * x₁
  f3 : ∀ x₁ x₃, E1.formP M (simpleRoot (ν.symm 2)) (REM3.ptL ν x₁ x₃) = √2 * x₃

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ν : B ≃ Fin 3} {q : B →₀ ℝ}

theorem pt_add (a b c d : ℝ) : REM3.ptL ν a b + REM3.ptL ν c d = REM3.ptL ν (a + c) (b + d) := by unfold REM3.ptL; rw [add_div, add_div]; module
theorem pt_smul (t a b : ℝ) : t • REM3.ptL ν a b = REM3.ptL ν (t * a) (t * b) := by unfold REM3.ptL; rw [mul_div_assoc, mul_div_assoc]; module
theorem pt_zero : REM3.ptL ν 0 0 = 0 := by unfold REM3.ptL; simp
theorem r2p : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
theorem r22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem fnl (x y : B →₀ ℝ) : E1.formP M (-x) y = -E1.formP M x y := REM3.fnegl x y

/-- A face with the signs of `r₁`, `r₃`. -/
def Fc (ν : B ≃ Fin 3) (r₁ r₃ : ℝ) : Set (B →₀ ℝ) := {y | ∃ x₁ x₃, y = REM3.ptL ν x₁ x₃ ∧ cnd r₁ x₁ ∧ cnd r₃ x₃}

theorem fc_mem {r₁ r₃ x₁ x₃ : ℝ} : REM3.ptL ν x₁ x₃ ∈ Fc ν r₁ r₃ ↔ cnd r₁ x₁ ∧ cnd r₃ x₃ :=
  ⟨fun ⟨a, b, h, h'⟩ => by obtain ⟨rfl, rfl⟩ := REM3.ptL_inj h; exact h', fun h => ⟨_, _, rfl, h⟩⟩

theorem qd_mem {c₁ c₃ x₁ x₃ : ℝ} : REM3.ptL ν x₁ x₃ ∈ Qd ν c₁ c₃ ↔ 0 ≤ c₁ * x₁ ∧ 0 ≤ c₃ * x₃ :=
  ⟨fun ⟨a, b, h1, h2, h⟩ => by obtain ⟨rfl, rfl⟩ := REM3.ptL_inj h; exact ⟨h1, h2⟩, fun h => ⟨_, _, h.1, h.2, rfl⟩⟩

theorem fc_qd {r₁ r₃ : ℝ} (h1 : r₁ ≠ 0) (h3 : r₃ ≠ 0) : Fc ν r₁ r₃ = Qd ν r₁ r₃ := by
  ext y; constructor
  · rintro ⟨a, b, rfl, h⟩; exact ⟨a, b, (cnd_ne h1).1 h.1, (cnd_ne h3).1 h.2, rfl⟩
  · rintro ⟨a, b, h, h', rfl⟩; exact ⟨a, b, rfl, (cnd_ne h1).2 h, (cnd_ne h3).2 h'⟩

theorem cnd_congr {r r' : ℝ} (h : 0 < r * r') (x : ℝ) : cnd r x ↔ cnd r' x := by
  have h1 : r ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact lt_irrefl _ h
  have h2 : r' ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
  rw [cnd_ne h1, cnd_ne h2]
  constructor
  · intro h3
    refine nonneg_of_mul_nonneg_right (a := r * r) ?_ (mul_self_pos.2 h1)
    have := mul_nonneg h.le h3; nlinarith
  · intro h3
    refine nonneg_of_mul_nonneg_right (a := r' * r') ?_ (mul_self_pos.2 h2)
    have := mul_nonneg h.le h3; nlinarith

theorem li2 : LinearIndependent ℝ ![REM3.ptL ν 1 0, REM3.ptL ν 0 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [pt_smul, pt_smul, pt_add, ← pt_zero (ν := ν)] at h
  obtain ⟨h1, h2⟩ := REM3.ptL_inj h
  constructor <;> linarith

theorem rank2 {S : Set (B →₀ ℝ)} (h : ∀ y ∈ S, ∃ x₁ x₃, y = REM3.ptL ν x₁ x₃) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : REM3.ptL ν a 0 ∈ S) (h2 : REM3.ptL ν 0 b ∈ S) :
    Module.finrank ℝ (Submodule.span ℝ S) = 2 := by
  have : Submodule.span ℝ S = Submodule.span ℝ (Set.range ![REM3.ptL ν 1 0, REM3.ptL ν 0 1]) := by
    apply le_antisymm
    · refine Submodule.span_le.2 fun y hy => ?_
      obtain ⟨x, z, rfl⟩ := h y hy
      have e : REM3.ptL ν x z = x • REM3.ptL ν 1 0 + z • REM3.ptL ν 0 1 := by rw [pt_smul, pt_smul, pt_add]; congr 1 <;> ring
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · have : REM3.ptL ν 1 0 = a⁻¹ • REM3.ptL ν a 0 := by rw [pt_smul, inv_mul_cancel₀ ha, mul_zero]
        change REM3.ptL ν 1 0 ∈ _
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
      · have : REM3.ptL ν 0 1 = b⁻¹ • REM3.ptL ν 0 b := by rw [pt_smul, inv_mul_cancel₀ hb, mul_zero]
        change REM3.ptL ν 0 1 ∈ _
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h2)
  rw [this, finrank_span_eq_card li2, Fintype.card_fin]

theorem rank1le {S : Set (B →₀ ℝ)} {v : B →₀ ℝ} (h : ∀ y ∈ S, ∃ t : ℝ, y = t • v) : Module.finrank ℝ (Submodule.span ℝ S) ≤ 1 := by
  have h1 : Submodule.span ℝ S ≤ Submodule.span ℝ {v} := Submodule.span_le.2 fun y hy => by obtain ⟨t, rfl⟩ := h y hy; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  refine (Submodule.finrank_mono h1).trans ?_
  exact (finrank_span_le_card _).trans (by simp)

theorem rank1 {S : Set (B →₀ ℝ)} {v : B →₀ ℝ} (h : ∀ y ∈ S, ∃ t : ℝ, y = t • v) {x : B →₀ ℝ} (hx : x ∈ S) (h0 : x ≠ 0) : Module.finrank ℝ (Submodule.span ℝ S) = 1 := by
  refine le_antisymm (rank1le h) ?_
  exact Nat.succ_le_of_lt ((Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Submodule.span ℝ S)).2 ⟨⟨x, Submodule.subset_span hx⟩, fun h' => h0 (congrArg Subtype.val h')⟩)

theorem pt_ne1 {t : ℝ} (h : t ≠ 0) : REM3.ptL ν t 0 ≠ 0 := fun h' => h (REM3.ptL_inj (h'.trans pt_zero.symm)).1
theorem pt_ne3 {t : ℝ} (h : t ≠ 0) : REM3.ptL ν 0 t ≠ 0 := fun h' => h (REM3.ptL_inj (h'.trans pt_zero.symm)).2

theorem phiQ (h : QF χ ν q) (γ : B →₀ ℝ) : γ ∈ R0.PhiQ cs q ↔ γ = simpleRoot (ν.symm 0) ∨ γ = -simpleRoot (ν.symm 0) ∨ γ = simpleRoot (ν.symm 2) ∨ γ = -simpleRoot (ν.symm 2) := by
  have hp : ∀ γ, (γ ∈ positiveRoots cs ∧ E1.formP M γ q = 0) ↔ γ = simpleRoot (ν.symm 0) ∨ γ = simpleRoot (ν.symm 2) := fun γ => by
    have := congrArg (γ ∈ ·) h.hP; simpa using this
  constructor
  · rintro ⟨h1, h2⟩
    rcases (Glue.root_nonneg_or_nonpos cs γ h1).1 with h3 | h3
    · rcases (hp γ).1 ⟨⟨h1, h3⟩, h2⟩ with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (Or.inr (Or.inl h4))
    · rcases (hp (-γ)).1 ⟨⟨(Glue.neg_mem_roots_iff cs γ).2 h1, fun i => neg_nonneg.2 (h3 i)⟩, by rw [fnl, h2, neg_zero]⟩ with h4 | h4
      · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.1 h4))
      · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.1 h4)))
  · have a := (hp _).2 (Or.inl rfl); have b := (hp _).2 (Or.inr rfl)
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a.1.1, a.2⟩
    · exact ⟨(Glue.neg_mem_roots_iff cs _).2 a.1.1, by rw [fnl, a.2, neg_zero]⟩
    · exact ⟨b.1.1, b.2⟩
    · exact ⟨(Glue.neg_mem_roots_iff cs _).2 b.1.1, by rw [fnl, b.2, neg_zero]⟩

theorem a1pt : (simpleRoot (ν.symm 0) : B →₀ ℝ) = REM3.ptL ν √2 0 := by unfold REM3.ptL; rw [div_self r2p.ne', zero_div]; module
theorem a3pt : (simpleRoot (ν.symm 2) : B →₀ ℝ) = REM3.ptL ν 0 √2 := by unfold REM3.ptL; rw [div_self r2p.ne', zero_div]; module

theorem vq (h : QF χ ν q) (y : B →₀ ℝ) : y ∈ R0.VQ cs q ↔ ∃ x₁ x₃, y = REM3.ptL ν x₁ x₃ := by
  unfold R0.VQ
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases (phiQ h y).1 hy with rfl | rfl | rfl | rfl
      · exact ⟨_, _, a1pt⟩
      · exact ⟨-1 * √2, -1 * 0, by rw [← pt_smul, ← a1pt, neg_one_smul]⟩
      · exact ⟨_, _, a3pt⟩
      · exact ⟨-1 * 0, -1 * √2, by rw [← pt_smul, ← a3pt, neg_one_smul]⟩
    | zero => exact ⟨0, 0, pt_zero.symm⟩
    | add x y _ _ hx hy => obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy; exact ⟨_, _, pt_add _ _ _ _⟩
    | smul t x _ hx => obtain ⟨a, b, rfl⟩ := hx; exact ⟨_, _, pt_smul _ _ _⟩
  · rintro ⟨a, b, rfl⟩
    unfold REM3.ptL
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ((phiQ h _).2 (Or.inl rfl)))) (Submodule.smul_mem _ _ (Submodule.subset_span ((phiQ h _).2 (Or.inr (Or.inr (Or.inl rfl))))))

theorem signs (h : QF χ ν q) {τ : (B →₀ ℝ) → SignType} {r₁ r₃ : ℝ} (hτ : ∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ (REM3.ptL ν r₁ r₃)) = τ γ) (x₁ x₃ : ℝ) :
    (∀ γ ∈ R0.PhiQ cs q, (τ γ = 0 → E1.formP M γ (REM3.ptL ν x₁ x₃) = 0) ∧ (τ γ = 1 → 0 ≤ E1.formP M γ (REM3.ptL ν x₁ x₃)) ∧ (τ γ = -1 → E1.formP M γ (REM3.ptL ν x₁ x₃) ≤ 0)) ↔ cnd r₁ x₁ ∧ cnd r₃ x₃ := by
  have e : (∀ γ ∈ R0.PhiQ cs q, (τ γ = 0 → E1.formP M γ (REM3.ptL ν x₁ x₃) = 0) ∧ (τ γ = 1 → 0 ≤ E1.formP M γ (REM3.ptL ν x₁ x₃)) ∧ (τ γ = -1 → E1.formP M γ (REM3.ptL ν x₁ x₃) ≤ 0)) ↔
      ∀ γ ∈ R0.PhiQ cs q, cnd (E1.formP M γ (REM3.ptL ν r₁ r₃)) (E1.formP M γ (REM3.ptL ν x₁ x₃)) := forall₂_congr fun γ hγ => tri_cnd (hτ γ hγ)
  rw [e]
  constructor
  · intro h1
    have h2 := h1 _ ((phiQ h _).2 (Or.inl rfl)); have h3 := h1 _ ((phiQ h _).2 (Or.inr (Or.inr (Or.inl rfl))))
    rw [h.f1, h.f1, cnd_mul r2p] at h2; rw [h.f3, h.f3, cnd_mul r2p] at h3
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩ γ hγ
    rcases (phiQ h γ).1 hγ with rfl | rfl | rfl | rfl
    · rw [h.f1, h.f1, cnd_mul r2p]; exact h2
    · rw [fnl, fnl, cnd_neg, h.f1, h.f1, cnd_mul r2p]; exact h2
    · rw [h.f3, h.f3, cnd_mul r2p]; exact h3
    · rw [fnl, fnl, cnd_neg, h.f3, h.f3, cnd_mul r2p]; exact h3

theorem lmem (h : QF χ ν q) (y : B →₀ ℝ) : y ∈ R0B.Lfix cs (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) ↔ ∃ x₁ x₃, y = REM3.ptL ν x₁ x₃ := by rw [h.hL]; rfl

theorem not_all (h : QF χ ν q) {γ : B →₀ ℝ} (hγ : γ ∈ R0.PhiQ cs q) : ¬ ∀ z ∈ R0B.Lfix cs (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)), E1.formP M γ z = 0 := by
  intro h1
  have h2 := h1 (REM3.ptL ν 1 1) ((lmem h _).2 ⟨_, _, rfl⟩)
  have h3 := r2p
  rcases (phiQ h γ).1 hγ with rfl | rfl | rfl | rfl
  · rw [h.f1] at h2; linarith
  · rw [fnl, h.f1] at h2; linarith
  · rw [h.f3] at h2; linarith
  · rw [fnl, h.f3] at h2; linarith

theorem lface (h : QF χ ν q) (D : Set (B →₀ ℝ)) : R5.IsLFace cs q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) D ↔ ∃ r₁ r₃, D = Fc ν r₁ r₃ := by
  have key : ∀ (τ : (B →₀ ℝ) → SignType) (r₁ r₃ : ℝ), (∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ (REM3.ptL ν r₁ r₃)) = τ γ) →
      R5.LFaceOf cs q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) τ = Fc ν r₁ r₃ := fun τ r₁ r₃ hτ => by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, rfl⟩ := (lmem h y).1 h1
      exact fc_mem.2 ((signs h hτ a b).1 fun γ hγ => h2 γ hγ (not_all h hγ))
    · rintro ⟨a, b, rfl, h1⟩
      exact ⟨(lmem h _).2 ⟨a, b, rfl⟩, fun γ hγ _ => (signs h hτ a b).2 h1 γ hγ⟩
  constructor
  · rintro ⟨τ, ⟨y, hy, hτ⟩, rfl⟩
    obtain ⟨a, b, rfl⟩ := (lmem h y).1 hy
    exact ⟨a, b, key τ a b fun γ hγ => hτ γ hγ (not_all h hγ)⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨fun γ => SignType.sign (E1.formP M γ (REM3.ptL ν a b)), ⟨_, (lmem h _).2 ⟨a, b, rfl⟩, fun _ _ _ => rfl⟩, (key _ a b fun _ _ => rfl).symm⟩

theorem fface (h : QF χ ν q) (D : Set (B →₀ ℝ)) : R5.IsFanFace cs q D ↔ ∃ r₁ r₃, D = Fc ν r₁ r₃ := by
  have key : ∀ (τ : (B →₀ ℝ) → SignType) (r₁ r₃ : ℝ), (∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ (REM3.ptL ν r₁ r₃)) = τ γ) →
      R5.FanFaceOf cs q τ = Fc ν r₁ r₃ := fun τ r₁ r₃ hτ => by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, rfl⟩ := (vq h y).1 h1
      exact fc_mem.2 ((signs h hτ a b).1 h2)
    · rintro ⟨a, b, rfl, h1⟩
      exact ⟨(vq h _).2 ⟨a, b, rfl⟩, (signs h hτ a b).2 h1⟩
  constructor
  · rintro ⟨τ, ⟨y, hy, hτ⟩, rfl⟩
    obtain ⟨a, b, rfl⟩ := (vq h y).1 hy
    exact ⟨a, b, key τ a b hτ⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨fun γ => SignType.sign (E1.formP M γ (REM3.ptL ν a b)), ⟨_, (vq h _).2 ⟨a, b, rfl⟩, fun _ _ => rfl⟩, (key _ a b fun _ _ => rfl).symm⟩

theorem rankL (h : QF χ ν q) : Module.finrank ℝ (Submodule.span ℝ (R0B.Lfix cs (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)))) = 2 :=
  rank2 (fun y hy => (lmem h y).1 hy) one_ne_zero one_ne_zero ((lmem h _).2 ⟨1, 0, rfl⟩) ((lmem h _).2 ⟨0, 1, rfl⟩)

theorem qd_congr {c₁ c₃ r₁ r₃ : ℝ} (h1 : 0 < c₁ * r₁) (h3 : 0 < c₃ * r₃) : Qd ν c₁ c₃ = Qd ν r₁ r₃ := by
  have n : ∀ {a b : ℝ}, 0 < a * b → a ≠ 0 ∧ b ≠ 0 := fun h => ⟨fun h' => by rw [h', zero_mul] at h; exact lt_irrefl _ h, fun h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h⟩
  rw [← fc_qd (n h1).1 (n h3).1, ← fc_qd (n h1).2 (n h3).2]
  ext y; exact exists₂_congr fun a b => by rw [cnd_congr h1, cnd_congr h3]

theorem rankQ {c₁ c₃ : ℝ} (h1 : c₁ ≠ 0) (h3 : c₃ ≠ 0) : Module.finrank ℝ (Submodule.span ℝ (Qd ν c₁ c₃)) = 2 :=
  rank2 (fun _ ⟨a, b, _, _, e⟩ => ⟨a, b, e⟩) h1 h3 (qd_mem.2 ⟨mul_self_nonneg _, by rw [mul_zero]⟩) (qd_mem.2 ⟨by rw [mul_zero], mul_self_nonneg _⟩)

theorem chamb (h : QF χ ν q) (D : Set (B →₀ ℝ)) : D3.IsLChamber cs q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) D ↔ D = Qd ν 1 1 ∨ D = Qd ν (-1) 1 ∨ D = Qd ν 1 (-1) ∨ D = Qd ν (-1) (-1) := by
  unfold D3.IsLChamber
  rw [rankL h, lface h]
  constructor
  · rintro ⟨⟨r₁, r₃, rfl⟩, h2⟩
    have h1 : r₁ ≠ 0 := by
      rintro rfl
      have := rank1le (S := Fc ν 0 r₃) (v := REM3.ptL ν 0 1) (by rintro _ ⟨a, b, rfl, h1, -⟩; rw [cnd_zero.1 h1]; exact ⟨b, by rw [pt_smul, mul_zero, mul_one]⟩)
      omega
    have h3 : r₃ ≠ 0 := by
      rintro rfl
      have := rank1le (S := Fc ν r₁ 0) (v := REM3.ptL ν 1 0) (by rintro _ ⟨a, b, rfl, -, h1⟩; rw [cnd_zero.1 h1]; exact ⟨a, by rw [pt_smul, mul_zero, mul_one]⟩)
      omega
    rw [fc_qd h1 h3]
    rcases lt_or_gt_of_ne h1 with g1 | g1 <;> rcases lt_or_gt_of_ne h3 with g3 | g3
    · exact Or.inr (Or.inr (Or.inr (qd_congr (by linarith) (by linarith))))
    · exact Or.inr (Or.inl (qd_congr (by linarith) (by linarith)))
    · exact Or.inr (Or.inr (Or.inl (qd_congr (by linarith) (by linarith))))
    · exact Or.inl (qd_congr (by linarith) (by linarith))
  · have g : ∀ c₁ c₃ : ℝ, c₁ ≠ 0 → c₃ ≠ 0 → (∃ r₁ r₃, Qd ν c₁ c₃ = Fc ν r₁ r₃) ∧ Module.finrank ℝ (Submodule.span ℝ (Qd ν c₁ c₃)) = 2 := fun c₁ c₃ h1 h3 => ⟨⟨c₁, c₃, (fc_qd h1 h3).symm⟩, rankQ h1 h3⟩
    rintro (rfl | rfl | rfl | rfl) <;> exact g _ _ (by norm_num) (by norm_num)

theorem s1pt [Finite W] (h : QF χ ν q) (a b : ℝ) : σ cs (cs.simple (ν.symm 0)) (REM3.ptL ν a b) = REM3.ptL ν (-a) b := by
  rw [REM3.refl_s, h.f1, a1pt (ν := ν), pt_smul, sub_eq_add_neg, ← neg_one_smul ℝ, pt_smul, pt_add]
  congr 1
  · linear_combination (-a) * r22
  · ring
theorem s3pt [Finite W] (h : QF χ ν q) (a b : ℝ) : σ cs (cs.simple (ν.symm 2)) (REM3.ptL ν a b) = REM3.ptL ν a (-b) := by
  rw [REM3.refl_s, h.f3, a3pt (ν := ν), pt_smul, sub_eq_add_neg, ← neg_one_smul ℝ, pt_smul, pt_add]
  congr 1
  · ring
  · linear_combination (-b) * r22

theorem imgQ1 [Finite W] (h : QF χ ν q) (c₁ c₃ : ℝ) : σ cs (cs.simple (ν.symm 0)) '' Qd ν c₁ c₃ = Qd ν (-c₁) c₃ := by
  ext y; constructor
  · rintro ⟨_, ⟨a, b, h1, h2, rfl⟩, rfl⟩; exact ⟨-a, b, by rwa [neg_mul_neg], h2, s1pt h a b⟩
  · rintro ⟨a, b, h1, h2, rfl⟩; exact ⟨_, ⟨-a, b, by rw [mul_neg, ← neg_mul]; exact h1, h2, rfl⟩, by rw [s1pt h, neg_neg]⟩
theorem imgQ3 [Finite W] (h : QF χ ν q) (c₁ c₃ : ℝ) : σ cs (cs.simple (ν.symm 2)) '' Qd ν c₁ c₃ = Qd ν c₁ (-c₃) := by
  ext y; constructor
  · rintro ⟨_, ⟨a, b, h1, h2, rfl⟩, rfl⟩; exact ⟨a, -b, h1, by rwa [neg_mul_neg], s3pt h a b⟩
  · rintro ⟨a, b, h1, h2, rfl⟩; exact ⟨_, ⟨a, -b, h1, by rw [mul_neg, ← neg_mul]; exact h2, rfl⟩, by rw [s3pt h, neg_neg]⟩

/-- Each quadrant is carried to `Q₊₊` by an element of the stabiliser. -/
theorem actq [Finite W] (h : QF χ ν q) {c₁ c₃ : ℝ} (h1 : c₁ = 1 ∨ c₁ = -1) (h3 : c₃ = 1 ∨ c₃ = -1) : ∃ g ∈ R0B.Stab cs q, ∀ a b, σ cs g⁻¹ (REM3.ptL ν a b) = REM3.ptL ν (c₁ * a) (c₃ * b) := by
  rw [h.hS]
  rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exact ⟨1, Or.inl rfl, fun a b => by rw [inv_one, Glue.geometricRepresentation_one_apply, one_mul, one_mul]⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), fun a b => by rw [cs.inv_simple, s3pt h, one_mul, neg_one_mul]⟩
  · exact ⟨_, Or.inr (Or.inl rfl), fun a b => by rw [cs.inv_simple, s1pt h, one_mul, neg_one_mul]⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), fun a b => by rw [mul_inv_rev, cs.inv_simple, cs.inv_simple, Glue.geometricRepresentation_mul_apply, s1pt h, s3pt h, neg_one_mul, neg_one_mul]⟩

theorem c0Q (h : QF χ ν q) : R0.C0 χ true = Qd ν 1 1 := by
  have hf : (Finset.univ.filter fun j => χ.colour j = true) = {ν.symm 0, ν.symm 2} := by
    ext j
    obtain ⟨k, rfl⟩ := ν.symm.surjective j
    rw [Finset.mem_filter, h.col, Finset.mem_insert, Finset.mem_singleton, ν.symm.injective.eq_iff, ν.symm.injective.eq_iff]
    fin_cases k <;> simp
  have h02 : ν.symm 0 ≠ ν.symm 2 := fun h' => absurd (ν.symm.injective h') (by decide)
  unfold R0.C0
  rw [hf]
  ext v; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨√2 * t (ν.symm 0), √2 * t (ν.symm 2), by rw [one_mul]; exact mul_nonneg r2p.le (ht _), by rw [one_mul]; exact mul_nonneg r2p.le (ht _), ?_⟩
    rw [Finset.sum_pair h02]; unfold REM3.ptL; rw [mul_div_cancel_left₀ _ r2p.ne', mul_div_cancel_left₀ _ r2p.ne']
  · rintro ⟨a, b, h1, h2, rfl⟩
    rw [one_mul] at h1 h2
    refine ⟨fun j => if j = ν.symm 0 then a / √2 else b / √2, fun j => by dsimp only; split_ifs <;> exact div_nonneg (by assumption) r2p.le, ?_⟩
    rw [Finset.sum_pair h02]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right h02.symm]; rfl

theorem bvec (h : QF χ ν q) : R0.IsBlockVec χ true q := fun j hj => by
  obtain ⟨k, rfl⟩ := ν.symm.surjective j
  rw [h.col] at hj
  have a := (phiQ h (simpleRoot (ν.symm 0))).2 (Or.inl rfl); have b := (phiQ h (simpleRoot (ν.symm 2))).2 (Or.inr (Or.inr (Or.inl rfl)))
  fin_cases k
  · exact a.2
  · exact absurd hj (by decide)
  · exact b.2

theorem card3 (ν : B ≃ Fin 3) : 1 < Fintype.card B := by rw [Fintype.card_congr ν, Fintype.card_fin]; norm_num

theorem dqQ [Finite W] (h : QF χ ν q) : R2.Dq χ true q = Qd ν 1 1 := by
  have hW := (W4B.unitProof_W4B B W M cs h.irr χ true).2.2
  have hR := (R2.unitProof_R2 B W M cs h.irr (card3 ν) χ true q (bvec h)).2.2
  have c0 : χ.colour (ν.symm 0) = true := by rw [h.col]; rfl
  have c2 : χ.colour (ν.symm 2) = true := by rw [h.col]; rfl
  have huniq := fun γ hγ => (REM3.unitProof_SLICE B W M cs h.irr χ true).1 γ hγ
  ext v; constructor
  · intro hv
    obtain ⟨a, b, rfl⟩ := (vq h v).1 hv.1
    have h1 := hR _ hv _ c0; have h2 := hR _ hv _ c2
    rw [h.f1] at h1; rw [h.f3] at h2
    exact qd_mem.2 ⟨by rw [one_mul]; exact nonneg_of_mul_nonneg_right h1 r2p, by rw [one_mul]; exact nonneg_of_mul_nonneg_right h2 r2p⟩
  · rintro ⟨a, b, h1, h2, rfl⟩
    rw [one_mul] at h1 h2
    refine ⟨(vq h _).2 ⟨a, b, rfl⟩, fun γ hγ s hs => ?_⟩
    have hγ' : γ = simpleRoot (ν.symm 0) ∨ γ = simpleRoot (ν.symm 2) := by
      have : γ ∈ ({simpleRoot (ν.symm 0), simpleRoot (ν.symm 2)} : Set (B →₀ ℝ)) := h.hP ▸ hγ
      exact this
    have hcol : W4B.IsLayer χ true γ χ.order := by rcases hγ' with rfl | rfl; exacts [hW _ c0, hW _ c2]
    have hso : s = χ.order := (huniq γ hγ.1).unique hs hcol
    have hpos : 1 ≤ χ.order := hcol.1
    refine ⟨fun hle => by omega, fun _ => ?_⟩
    rcases hγ' with rfl | rfl
    · rw [h.f1]; exact mul_nonneg r2p.le h1
    · rw [h.f3]; exact mul_nonneg r2p.le h2

theorem fan_chart [Finite W] (h : QF χ ν q) {c₁ c₃ : ℝ} (h1 : c₁ = 1 ∨ c₁ = -1) (h3 : c₃ = 1 ∨ c₃ = -1) {R : Set (B →₀ ℝ)} (hR : R5.IsFanFace cs q R) (hs : R ⊆ Qd ν c₁ c₃) :
    R6.IsChartCone χ true q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) R := by
  obtain ⟨g, hg, ha⟩ := actq h h1 h3
  have key : (σ cs g⁻¹) '' R ⊆ Qd ν 1 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, b, h1, h2, rfl⟩ := hs hy
    rw [ha]; exact qd_mem.2 ⟨by rw [one_mul]; exact h1, by rw [one_mul]; exact h2⟩
  exact ⟨hR, fun y hy => (lmem h y).2 (by obtain ⟨a, b, -, -, e⟩ := hs hy; exact ⟨a, b, e⟩), g, hg, by rw [dqQ h]; exact key, by rw [c0Q h]; exact key⟩

theorem coneQ [Finite W] (h : QF χ ν q) {c₁ c₃ : ℝ} (h1 : c₁ = 1 ∨ c₁ = -1) (h3 : c₃ = 1 ∨ c₃ = -1) :
    T3R.T2AB2.ConeD χ true q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν c₁ c₃) = Qd ν c₁ c₃ := by
  have n1 : c₁ ≠ 0 := by rcases h1 with rfl | rfl <;> norm_num
  have n3 : c₃ ≠ 0 := by rcases h3 with rfl | rfl <;> norm_num
  apply Set.Subset.antisymm
  · rintro _ ⟨s, k, hs, hk, rfl⟩
    have : ∀ v ∈ s, v ∈ Qd ν c₁ c₃ := fun v hv => by obtain ⟨R, hR, hvR⟩ := hs hv; exact hR.1 hvR
    clear hs
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, ← pt_zero (ν := ν)]; exact qd_mem.2 ⟨by rw [mul_zero], by rw [mul_zero]⟩
    | insert v s hv ih =>
      rw [Finset.sum_insert hv]
      obtain ⟨a, b, g1, g2, e⟩ := ih (fun v hv => hk v (Finset.mem_insert_of_mem hv)) fun v hv => this v (Finset.mem_insert_of_mem hv)
      obtain ⟨a', b', g1', g2', e'⟩ := this v (Finset.mem_insert_self _ _)
      have hk' := hk v (Finset.mem_insert_self _ _)
      obtain ⟨t, ht⟩ : ∃ t, t = k v := ⟨_, rfl⟩
      rw [← ht] at hk' ⊢
      rw [e, e', pt_smul, pt_add]
      exact qd_mem.2 ⟨by have := mul_nonneg hk' g1'; linear_combination this + g1, by have := mul_nonneg hk' g2'; linear_combination this + g2⟩
  · rintro _ ⟨a, b, g1, g2, rfl⟩
    have r1 : Fc ν c₁ 0 ∈ D3.chartRays χ true q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν c₁ c₃) := by
      have hsub : Fc ν c₁ 0 ⊆ Qd ν c₁ c₃ := by rintro _ ⟨x, y, rfl, e1, e2⟩; rw [cnd_zero.1 e2]; exact qd_mem.2 ⟨(cnd_ne n1).1 e1, by rw [mul_zero]⟩
      exact ⟨hsub, fan_chart h h1 h3 ((fface h _).2 ⟨_, _, rfl⟩) hsub, rank1 (v := REM3.ptL ν 1 0) (by rintro _ ⟨x, y, rfl, e1, e2⟩; rw [cnd_zero.1 e2]; exact ⟨x, by rw [pt_smul, mul_zero, mul_one]⟩)
        (fc_mem.2 ⟨(cnd_ne n1).2 (mul_self_nonneg c₁), cnd_zero.2 rfl⟩) (pt_ne1 n1)⟩
    have r3 : Fc ν 0 c₃ ∈ D3.chartRays χ true q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν c₁ c₃) := by
      have hsub : Fc ν 0 c₃ ⊆ Qd ν c₁ c₃ := by rintro _ ⟨x, y, rfl, e1, e2⟩; rw [cnd_zero.1 e1]; exact qd_mem.2 ⟨by rw [mul_zero], (cnd_ne n3).1 e2⟩
      exact ⟨hsub, fan_chart h h1 h3 ((fface h _).2 ⟨_, _, rfl⟩) hsub, rank1 (v := REM3.ptL ν 0 1) (by rintro _ ⟨x, y, rfl, e1, e2⟩; rw [cnd_zero.1 e1]; exact ⟨y, by rw [pt_smul, mul_zero, mul_one]⟩)
        (fc_mem.2 ⟨cnd_zero.2 rfl, (cnd_ne n3).2 (mul_self_nonneg c₃)⟩) (pt_ne3 n3)⟩
    have m1 : REM3.ptL ν a 0 ∈ Fc ν c₁ 0 := fc_mem.2 ⟨(cnd_ne n1).2 g1, cnd_zero.2 rfl⟩
    have m3 : REM3.ptL ν 0 b ∈ Fc ν 0 c₃ := fc_mem.2 ⟨cnd_zero.2 rfl, (cnd_ne n3).2 g2⟩
    by_cases h0 : a = 0 ∧ b = 0
    · refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
      rw [h0.1, h0.2, pt_zero, Finset.sum_empty]
    · have hne : REM3.ptL ν a 0 ≠ REM3.ptL ν 0 b := fun e => h0 (by obtain ⟨e1, e2⟩ := REM3.ptL_inj e; exact ⟨e1, e2.symm⟩)
      refine ⟨{REM3.ptL ν a 0, REM3.ptL ν 0 b}, fun _ => 1, ?_, fun _ _ => zero_le_one, ?_⟩
      · intro v hv
        rw [Finset.coe_insert, Finset.coe_singleton] at hv
        rcases hv with rfl | rfl
        exacts [⟨_, r1, m1⟩, ⟨_, r3, m3⟩]
      · rw [Finset.sum_pair hne, one_smul, one_smul, pt_add, add_zero, zero_add]

theorem hyp1 (h : QF χ ν q) {γ : B →₀ ℝ} (hγ : γ = simpleRoot (ν.symm 0) ∨ γ = -simpleRoot (ν.symm 0)) :
    {y | y ∈ R0B.Lfix cs (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) ∧ E1.formP M γ y = 0} = Ax₁ ν := by
  ext y; constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, rfl⟩ := (lmem h y).1 h1
    have : a = 0 := by
      rcases hγ with rfl | rfl
      · rw [h.f1] at h2; exact (mul_eq_zero.1 h2).resolve_left r2p.ne'
      · rw [fnl, h.f1, neg_eq_zero] at h2; exact (mul_eq_zero.1 h2).resolve_left r2p.ne'
    exact ⟨b, by rw [this]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(lmem h _).2 ⟨_, _, rfl⟩, ?_⟩
    rcases hγ with rfl | rfl
    · rw [h.f1, mul_zero]
    · rw [fnl, h.f1, mul_zero, neg_zero]
theorem hyp3 (h : QF χ ν q) {γ : B →₀ ℝ} (hγ : γ = simpleRoot (ν.symm 2) ∨ γ = -simpleRoot (ν.symm 2)) :
    {y | y ∈ R0B.Lfix cs (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) ∧ E1.formP M γ y = 0} = Ax₃ ν := by
  ext y; constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, rfl⟩ := (lmem h y).1 h1
    have : b = 0 := by
      rcases hγ with rfl | rfl
      · rw [h.f3] at h2; exact (mul_eq_zero.1 h2).resolve_left r2p.ne'
      · rw [fnl, h.f3, neg_eq_zero] at h2; exact (mul_eq_zero.1 h2).resolve_left r2p.ne'
    exact ⟨a, by rw [this]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(lmem h _).2 ⟨_, _, rfl⟩, ?_⟩
    rcases hγ with rfl | rfl
    · rw [h.f3, mul_zero]
    · rw [fnl, h.f3, mul_zero, neg_zero]

theorem rkA1 {c₁ c₃ : ℝ} (n3 : c₃ ≠ 0) : Module.finrank ℝ (Submodule.span ℝ (Qd ν c₁ c₃ ∩ Ax₁ ν)) = 1 :=
  rank1 (v := REM3.ptL ν 0 1) (by rintro _ ⟨-, t, rfl⟩; exact ⟨t, by rw [pt_smul, mul_zero, mul_one]⟩) ⟨qd_mem.2 ⟨by rw [mul_zero], mul_self_nonneg c₃⟩, c₃, rfl⟩ (pt_ne3 n3)
theorem rkA3 {c₁ c₃ : ℝ} (n1 : c₁ ≠ 0) : Module.finrank ℝ (Submodule.span ℝ (Qd ν c₁ c₃ ∩ Ax₃ ν)) = 1 :=
  rank1 (v := REM3.ptL ν 1 0) (by rintro _ ⟨-, t, rfl⟩; exact ⟨t, by rw [pt_smul, mul_zero, mul_one]⟩) ⟨qd_mem.2 ⟨mul_self_nonneg c₁, by rw [mul_zero]⟩, c₁, rfl⟩ (pt_ne1 n1)

theorem wallsQ (h : QF χ ν q) {c₁ c₃ : ℝ} (n1 : c₁ ≠ 0) (n3 : c₃ ≠ 0) : WallsL cs q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν c₁ c₃) = {Ax₁ ν, Ax₃ ν} := by
  ext H; constructor
  · rintro ⟨γ, hγ, rfl, -⟩
    rcases (phiQ h γ).1 hγ with h' | h' | h' | h'
    · exact Or.inl (hyp1 h (Or.inl h'))
    · exact Or.inl (hyp1 h (Or.inr h'))
    · exact Or.inr (hyp3 h (Or.inl h'))
    · exact Or.inr (hyp3 h (Or.inr h'))
  · rintro (rfl | rfl)
    · exact ⟨_, (phiQ h _).2 (Or.inl rfl), (hyp1 h (Or.inl rfl)).symm, by rw [rkA1 n3, rankL h]⟩
    · exact ⟨_, (phiQ h _).2 (Or.inr (Or.inr (Or.inl rfl))), (hyp3 h (Or.inl rfl)).symm, by rw [rkA3 n1, rankL h]⟩

theorem descQ (h : QF χ ν q) {c₁ c₃ : ℝ} (h1 : c₁ = 1 ∨ c₁ = -1) (h3 : c₃ = 1 ∨ c₃ = -1) (H : Set (B →₀ ℝ)) :
    H ∈ DescL cs q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν 1 1) (Qd ν c₁ c₃) ↔ (H = Ax₁ ν ∧ c₁ = -1) ∨ (H = Ax₃ ν ∧ c₃ = -1) := by
  have n1 : c₁ ≠ 0 := by rcases h1 with rfl | rfl <;> norm_num
  have n3 : c₃ ≠ 0 := by rcases h3 with rfl | rfl <;> norm_num
  have hq := r22
  have u1 : (REM3.ptL ν 1 0) ∈ Qd ν 1 1 := qd_mem.2 ⟨by norm_num, by norm_num⟩
  have u3 : (REM3.ptL ν 0 1) ∈ Qd ν 1 1 := qd_mem.2 ⟨by norm_num, by norm_num⟩
  have v1 : (REM3.ptL ν c₁ 0) ∈ Qd ν c₁ c₃ := qd_mem.2 ⟨mul_self_nonneg _, by rw [mul_zero]⟩
  have v3 : (REM3.ptL ν 0 c₃) ∈ Qd ν c₁ c₃ := qd_mem.2 ⟨by rw [mul_zero], mul_self_nonneg _⟩
  constructor
  · rintro ⟨γ, hγ, rfl, -, hs⟩
    rcases (phiQ h γ).1 hγ with h' | h' | h' | h'
    · refine Or.inl ⟨hyp1 h (Or.inl h'), h1.resolve_left fun e => ?_⟩
      have := hs _ v1 _ u1; rw [h', h.f1, h.f1, e] at this; linarith
    · refine Or.inl ⟨hyp1 h (Or.inr h'), h1.resolve_left fun e => ?_⟩
      have := hs _ v1 _ u1; rw [h', fnl, fnl, h.f1, h.f1, e] at this; linarith
    · refine Or.inr ⟨hyp3 h (Or.inl h'), h3.resolve_left fun e => ?_⟩
      have := hs _ v3 _ u3; rw [h', h.f3, h.f3, e] at this; linarith
    · refine Or.inr ⟨hyp3 h (Or.inr h'), h3.resolve_left fun e => ?_⟩
      have := hs _ v3 _ u3; rw [h', fnl, fnl, h.f3, h.f3, e] at this; linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨_, (phiQ h _).2 (Or.inl rfl), (hyp1 h (Or.inl rfl)).symm, by rw [rkA1 n3, rankL h], ?_⟩
      rintro _ ⟨a, b, g1, -, rfl⟩ _ ⟨a', b', g1', -, rfl⟩
      rw [h.f1, h.f1, show √2 * a * (√2 * a') = √2 * √2 * (a * a') by ring, hq]; nlinarith
    · refine ⟨_, (phiQ h _).2 (Or.inr (Or.inr (Or.inl rfl))), (hyp3 h (Or.inl rfl)).symm, by rw [rkA3 n1, rankL h], ?_⟩
      rintro _ ⟨a, b, -, g1, rfl⟩ _ ⟨a', b', -, g1', rfl⟩
      rw [h.f3, h.f3, show √2 * b * (√2 * b') = √2 * √2 * (b * b') by ring, hq]; nlinarith

theorem quadrants [Finite W] (h : QF χ ν q) : Quadrants χ ν q := by
  have pm : ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) := Or.inr rfl
  have pp : ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := Or.inl rfl
  have neq : ∀ {c₁ c₃ d₁ d₃ : ℝ}, (c₁ * d₁ < 0 ∨ c₃ * d₃ < 0) → Qd ν c₁ c₃ ≠ Qd ν d₁ d₃ := fun {c₁ c₃ d₁ d₃} hc e => by
    have : REM3.ptL ν d₁ d₃ ∈ Qd ν c₁ c₃ := by rw [e]; exact qd_mem.2 ⟨mul_self_nonneg _, mul_self_nonneg _⟩
    obtain ⟨e1, e2⟩ := qd_mem.1 this
    rcases hc with hc | hc <;> linarith
  have n11 : (-1 : ℝ) ≠ 1 := by norm_num
  refine ⟨⟨dqQ h, c0Q h⟩, chamb h, ?_, fun D hD => ?_, ⟨by rw [imgQ1 h], by rw [imgQ3 h]⟩, ?_, ?_, ?_, ?_⟩
  · have : {D | D3.IsLChamber cs q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) D} = {Qd ν 1 1, Qd ν (-1) 1, Qd ν 1 (-1), Qd ν (-1) (-1)} := Set.ext fun D => chamb h D
    rw [this, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact neq (Or.inl (by norm_num))
    · rintro (e | e)
      · exact neq (Or.inl (by norm_num)) e
      · exact neq (Or.inr (by norm_num)) e
    · rintro (e | e | e)
      · exact neq (Or.inl (by norm_num)) e
      · exact neq (Or.inr (by norm_num)) e
      · exact neq (Or.inl (by norm_num)) e
  · have g : ∀ {c₁ c₃ : ℝ}, (c₁ = 1 ∨ c₁ = -1) → (c₃ = 1 ∨ c₃ = -1) → R6.IsChartCone χ true q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν c₁ c₃) ∧
        T3R.T2AB2.ConeD χ true q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν c₁ c₃) = Qd ν c₁ c₃ ∧ WallsL cs q (cs.simple (ν.symm 0) * cs.simple (ν.symm 2)) (Qd ν c₁ c₃) = {Ax₁ ν, Ax₃ ν} := fun {c₁ c₃} h1 h3 => by
      have n1 : c₁ ≠ 0 := by rcases h1 with rfl | rfl <;> norm_num
      have n3 : c₃ ≠ 0 := by rcases h3 with rfl | rfl <;> norm_num
      exact ⟨fan_chart h h1 h3 ((fface h _).2 ⟨_, _, (fc_qd n1 n3).symm⟩) subset_rfl, coneQ h h1 h3, wallsQ h n1 n3⟩
    rcases (chamb h D).1 hD with rfl | rfl | rfl | rfl
    exacts [g pp pp, g pm pp, g pp pm, g pm pm]
  · ext H; rw [descQ h pp pp]
    simp only [n11.symm, and_false, or_false, Set.mem_empty_iff_false]
  · ext H; rw [descQ h pm pp]
    simp only [n11.symm, and_false, or_false, and_true, Set.mem_singleton_iff]
  · ext H; rw [descQ h pp pm]
    simp only [n11.symm, and_false, false_or, and_true, Set.mem_singleton_iff]
  · ext H; rw [descQ h pm pm]
    simp only [and_true, Set.mem_insert_iff, Set.mem_singleton_iff]

end

theorem genpos {c₁ c₃ a b : ℝ} (n1 : c₁ ≠ 0) (n3 : c₃ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : a * c₃ ≠ b * c₁) :
    ∀ S ∈ Kc c₁ c₃, S.card < Module.finrank ℝ (ℝ × ℝ) → ((a, b) : ℝ × ℝ) ∉ Submodule.span ℝ (S : Set (ℝ × ℝ)) := by
  have hf : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have k1 : c₁ / √2 ≠ 0 := div_ne_zero n1 r2p.ne'
  have k3 : c₃ / √2 ≠ 0 := div_ne_zero n3 r2p.ne'
  intro S hS hc hm
  rw [hf] at hc
  simp only [Kc, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, Prod.mk_eq_zero] at hm; exact ha hm.1
  · rw [Finset.coe_singleton, Submodule.mem_span_singleton] at hm
    obtain ⟨t, ht⟩ := hm
    have := congrArg Prod.snd ht
    simp at this; exact hb this.symm
  · rw [Finset.coe_singleton, Submodule.mem_span_singleton] at hm
    obtain ⟨t, ht⟩ := hm
    have := congrArg Prod.fst ht
    simp at this; exact ha this.symm
  · rw [Finset.coe_singleton, Submodule.mem_span_singleton] at hm
    obtain ⟨t, ht⟩ := hm
    have e1 : t * (c₁ / √2) = a := congrArg Prod.fst ht
    have e2 : t * (c₃ / √2) = b := congrArg Prod.snd ht
    exact h (by rw [← e1, ← e2]; ring)
  · rw [Finset.card_pair fun e => k3 (congrArg Prod.snd e).symm] at hc; omega
  · rw [Finset.card_pair fun e => k1 (congrArg Prod.fst e).symm] at hc; omega

theorem c1v (p : ℝ × ℝ) : cx₁ p = p.1 := rfl
theorem c3v (p : ℝ × ℝ) : cx₃ p = p.2 := rfl

theorem unitProof_ADM : Admissible := by
  have o : (1 : ℝ) ≠ 0 := one_ne_zero
  have mo : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨⟨?_, ⟨?_, ?_, ?_, genpos o o (by norm_num) (by norm_num) (by norm_num)⟩, ?_, ?_, ?_⟩, ⟨?_, ⟨?_, ?_, ?_, genpos o o (by norm_num) (by norm_num) (by norm_num)⟩, ?_, ?_⟩,
    ⟨?_, ⟨?_, ?_, ?_, genpos mo o (by norm_num) (by norm_num) (by norm_num)⟩, ?_, ?_⟩, ⟨?_, ⟨?_, ?_, ?_, genpos mo o (by norm_num) (by norm_num) (by norm_num)⟩, ?_⟩,
    ⟨?_, ⟨?_, ?_, ?_, genpos o o (by norm_num) (by norm_num) (by norm_num)⟩, ?_, ?_⟩⟩
  -- the piece `X₁`
  · ext p; simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v]
    exact ⟨fun h => ⟨h.1.2, by linarith [h.2]⟩, fun h => ⟨⟨by linarith [h.1, h.2], h.1⟩, by linarith [h.2]⟩⟩
  · intro l hl; rw [Finset.mem_singleton.1 hl, LinearMap.sub_apply, c1v, c3v]; norm_num
  · intro w hw; exact absurd hw (Finset.notMem_empty _)
  · rintro w hw - ⟨y, hy, h0⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [c1v] at h0; exact absurd hy.2 (by linarith [hy.1.2])
    · rw [c3v]; norm_num
  · refine ⟨(1, 0), ?_, rfl⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v]; norm_num
  · rintro ⟨y, hy, h0⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v] at hy
    rw [c1v] at h0; linarith [hy.1.2, hy.2]
  · have := r2p.ne'
    ext
    · change (1 : ℝ) = 2 * √2 * (1 / √2) - √2 * (1 / √2); field_simp; norm_num
    · change (-1 : ℝ) = 2 * √2 * 0 - √2 * (1 / √2); field_simp; norm_num
  -- the piece `X₂`
  · ext p; simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v]
    exact ⟨fun h => ⟨h.1.1, by linarith [h.2]⟩, fun h => ⟨⟨h.1, by linarith [h.1, h.2]⟩, by linarith [h.2]⟩⟩
  · intro l hl; rw [Finset.mem_singleton.1 hl, LinearMap.sub_apply, c1v, c3v]; norm_num
  · intro w hw; exact absurd hw (Finset.notMem_empty _)
  · rintro w hw - ⟨y, hy, h0⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [c1v]; norm_num
    · rw [c3v] at h0; exact absurd hy.2 (by linarith [hy.1.1])
  · refine ⟨(0, 1), ?_, rfl⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v]; norm_num
  · rintro ⟨y, hy, h0⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, c1v, c3v] at hy
    rw [c3v] at h0; linarith [hy.1.1, hy.2]
  -- the piece `s₁ X₂`
  · ext p; simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.add_apply, LinearMap.neg_apply, c1v, c3v]
    exact ⟨fun h => ⟨h.1.1, by linarith [h.2]⟩, fun h => ⟨⟨h.1, by linarith [h.1, h.2]⟩, by linarith [h.2]⟩⟩
  · intro l hl; rw [Finset.mem_singleton.1 hl, LinearMap.add_apply, c1v, c3v]; norm_num
  · intro w hw; rw [Finset.mem_singleton.1 hw, LinearMap.neg_apply, c1v]; norm_num
  · rintro w hw hd ⟨y, hy, h0⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.add_apply, LinearMap.neg_apply, c1v, c3v] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hd
    rcases hw with rfl | rfl
    · exact absurd rfl hd
    · rw [c3v] at h0; exact absurd hy.2 (by linarith [hy.1.1])
  · refine ⟨(0, 1), ?_, by rw [LinearMap.neg_apply, c1v, neg_zero]⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.add_apply, LinearMap.neg_apply, c1v, c3v]; norm_num
  · rintro ⟨y, hy, h0⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.add_apply, LinearMap.neg_apply, c1v, c3v] at hy
    rw [c3v] at h0; linarith [hy.1.1, hy.2]
  -- the piece `s₁ X₁`
  · ext p; simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, LinearMap.neg_apply, c1v, c3v]
    exact ⟨fun h => ⟨h.1.2, by linarith [h.2]⟩, fun h => ⟨⟨by linarith [h.1, h.2], h.1⟩, by linarith [h.2]⟩⟩
  · intro l hl; rw [Finset.mem_singleton.1 hl, LinearMap.sub_apply, LinearMap.neg_apply, c1v, c3v]; norm_num
  · intro w hw; rw [Finset.mem_singleton.1 hw, LinearMap.neg_apply, c1v]; norm_num
  · rintro w hw hd -
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hd
    rcases hw with rfl | rfl
    · exact absurd rfl hd
    · rw [c3v]; norm_num
  · refine ⟨(-1, 0), ?_, rfl⟩
    simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, LinearMap.sub_apply, LinearMap.neg_apply, c1v, c3v]; norm_num
  -- the one piece at `q = ω₂`
  · ext p; simp only [BASEPT.Xset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, c1v, c3v]
    exact ⟨fun h => h.1, fun h => ⟨h, fun l hl => absurd hl (Finset.notMem_empty _)⟩⟩
  · intro l hl; exact absurd hl (Finset.notMem_empty _)
  · intro w hw; exact absurd hw (Finset.notMem_empty _)
  · rintro w hw - -
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [c1v]; norm_num
    · rw [c3v]; norm_num
  · exact ⟨0, ⟨fun w _ => by rw [map_zero], fun l hl => absurd hl (Finset.notMem_empty _)⟩, map_zero _⟩
  · exact ⟨0, ⟨fun w _ => by rw [map_zero], fun l hl => absurd hl (Finset.notMem_empty _)⟩, map_zero _⟩

theorem qf_neg {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ν : B ≃ Fin 3} {q : B →₀ ℝ} (h : QF χ ν (-q))
    (hS : R0B.Stab cs q = R0B.Stab cs (-q)) : QF χ ν q :=
  ⟨h.irr, h.col, h.hL, by
    rw [← h.hP]; ext γ
    exact and_congr_right fun _ => by rw [REM3.fneg, neg_eq_zero], by rw [hS, h.hS], h.f1, h.f3⟩

theorem unitProof_A3D : UNIT_A3D := by
  refine ⟨fun B W _ M _ _ cs χ ν hm hc => ?_, unitProof_ADM⟩
  obtain ⟨-, ⟨-, s1, s2, -, hL, -, hP, -, -, hf⟩, -⟩ := REM3.unitProof_A3D B W M cs χ ν hm hc
  have h : QF χ ν (-TWM.fundW M (ν.symm 1)) := ⟨REM3.irr3 hm (by decide) (by decide), hc, hL, hP, s1, fun a b => (hf a b).1, fun a b => (hf a b).2.1⟩
  exact ⟨quadrants h, quadrants (qf_neg h (s2.trans s1.symm))⟩

theorem unitProof_B3D : UNIT_B3D := by
  intro B W _ M _ _ cs χ ν hm hc
  obtain ⟨-, ⟨s1, s2, -, hL, -, hP, -, -, -, hf⟩, -⟩ := REM3.unitProof_B3D B W M cs χ ν hm hc
  have h : QF χ ν (-TWM.fundW M (ν.symm 1)) := ⟨REM3.irr3 hm (by decide) (by decide), hc, hL, hP, s1, fun a b => (hf a b).1, fun a b => (hf a b).2.1⟩
  exact ⟨quadrants h, quadrants (qf_neg h (s2.trans s1.symm))⟩

end Quad

/-! ## Part 5 -/

section Shd

open F26
open scoped Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The shards of the arrangement: the shards in the hyperplanes of the positive roots. -/
def Shards {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Set (Set (B →₀ ℝ)) :=
  {S | ∃ γ ∈ positiveRoots cs, P3SHD.IsShard cs γ S}

/-- The cited theorem, Reading 2011, Proposition 3.3, for the arrangement of a finite Coxeter group with the dominant chamber as base region (the
region of `g` is `g C`, the join-irreducible elements of the poset of regions are the `g` with one right descent `b`, and `(g s_b) C` is the one region
that `g C` covers): the map that takes a join-irreducible region to the shard that contains its lower facet `g C ∩ g s_b C` is a bijection from the
join-irreducible elements onto the shards. -/
def Reading33 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    ∃ sh : W → Set (B →₀ ℝ), Set.BijOn sh {g | ∃! b, cs.IsRightDescent g b} (Shards cs) ∧
      ∀ g b, (∃! b, cs.IsRightDescent g b) → cs.IsRightDescent g b →
        σ cs g '' {x | (∀ i, 0 ≤ E1.formP M (simpleRoot i) x) ∧ E1.formP M (simpleRoot b) x = 0} ⊆ sh g

/-- After Proposition 4.22: the numbers of the shards and of the walls in the types `A₂`, `B₂`, `A₃`, `B₃`, `D₄`, `H₃`; the number of the shards is
that of the join-irreducible elements of the weak order. The numbers of the shards use the cited theorem; the numbers of the walls do not. -/
def UNIT_SHN : Prop :=
  (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    let walls := {S : Set (B →₀ ℝ) | ∃ γ ∈ positiveRoots cs, S = G2.Wall χ e γ}.ncard
    (∀ ν : B ≃ Fin 2, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mA2 k l) → walls = 3) ∧ (∀ ν : B ≃ Fin 2, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mB2 k l) → walls = 4) ∧
    (∀ ν : B ≃ Fin 3, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mA3 k l) → walls = 6) ∧ (∀ ν : B ≃ Fin 3, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mB3 k l) → walls = 9) ∧
    (∀ ν : B ≃ Fin 4, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mD4 k l) → walls = 12)) ∧
  (∀ Q : F18.CoxFactor, P6TAB.HasType Q CoxeterMatrix.H₃ → ∀ (χ : Bicolouring Q.cs) (e : Bool),
      {S : Set (Q.B →₀ ℝ) | ∃ γ ∈ positiveRoots Q.cs, S = G2.Wall χ e γ}.ncard = 15) ∧
  (Reading33 →
    (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
      (Shards cs).ncard = {g : W | ∃! b, cs.IsRightDescent g b}.ncard ∧
      (∀ ν : B ≃ Fin 2, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mA2 k l) → (Shards cs).ncard = 4) ∧ (∀ ν : B ≃ Fin 2, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mB2 k l) → (Shards cs).ncard = 6) ∧
      (∀ ν : B ≃ Fin 3, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mA3 k l) → (Shards cs).ncard = 11) ∧ (∀ ν : B ≃ Fin 3, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mB3 k l) → (Shards cs).ncard = 23) ∧
      (∀ ν : B ≃ Fin 4, (∀ k l, M (ν.symm k) (ν.symm l) = REM3.mD4 k l) → (Shards cs).ncard = 44)) ∧
    ∀ Q : F18.CoxFactor, P6TAB.HasType Q CoxeterMatrix.H₃ → (Shards Q.cs).ncard = 59)

theorem walls_card {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    {S : Set (B →₀ ℝ) | ∃ γ ∈ positiveRoots cs, S = G2.Wall χ e γ}.ncard = (positiveRoots cs).ncard := by
  have h1 : {S : Set (B →₀ ℝ) | ∃ γ ∈ positiveRoots cs, S = G2.Wall χ e γ} = (fun γ => G2.Wall χ e γ) '' positiveRoots cs := by
    ext S; exact ⟨fun ⟨γ, h, h'⟩ => ⟨γ, h, h'.symm⟩, fun ⟨γ, h, h'⟩ => ⟨γ, h, h'.symm⟩⟩
  rw [h1]
  refine Set.InjOn.ncard_image fun γ hγ δ hδ h => ?_
  have h2 := HXP3SHDAux.shard_subset ((P3SHD.unitProof_P3SHD B W M cs χ e).1 γ hγ)
  exact HXP3SHDAux.wall_normal χ e hγ hδ (by rw [← show G2.Wall χ e γ = G2.Wall χ e δ from h]; exact h2)

theorem shards_card (hR : Reading33) {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) :
    (Shards cs).ncard = {g : W | ∃! b, cs.IsRightDescent g b}.ncard := by
  obtain ⟨f, hf, -⟩ := hR B W M cs
  rw [← hf.image_eq, hf.injOn.ncard_image]

theorem unitProof_SHN : UNIT_SHN := by
  obtain ⟨h1, h2⟩ := REM3.unitProof_JI
  refine ⟨fun B W _ M _ _ cs χ e => ?_, fun Q hQ χ e => (walls_card χ e).trans (h2 Q hQ).2, fun hR => ⟨fun B W _ M _ _ cs => ?_, fun Q hQ => (shards_card hR Q.cs).trans (h2 Q hQ).1⟩⟩
  · obtain ⟨-, a, b, c, d, f⟩ := h1 B W M cs
    refine ⟨fun ν h => (walls_card χ e).trans (a ν h).2, fun ν h => (walls_card χ e).trans (b ν h).2, fun ν h => (walls_card χ e).trans (c ν h).2,
      fun ν h => (walls_card χ e).trans (d ν h).2, fun ν h => (walls_card χ e).trans (f ν h).2⟩
  · obtain ⟨-, a, b, c, d, f⟩ := h1 B W M cs
    have hs := shards_card hR cs
    exact ⟨hs, fun ν h => hs.trans (a ν h).1, fun ν h => hs.trans (b ν h).1, fun ν h => hs.trans (c ν h).1, fun ν h => hs.trans (d ν h).1, fun ν h => hs.trans (f ν h).1⟩

end Shd

/-! ## Part 6 -/

section A2B

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The faces of `K(F, w)` that are new at `q`, for the generic point `p`: the kept faces `[S, g]` with `g⁻¹ p = q` and `N(q) ∩ Φ_S = ∅`. -/
def NewAt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (w : W) (p q : B →₀ ℝ) :
    Set (Finset (F16.CPFVtx B)) :=
  {X | ∃ S ∈ F16.gammaC (Glue.toF16 χ), ∃ g : W, X = REM3.PFace (Glue.toF16 χ) e S g ∧ REM3.Kept (Glue.toF16 χ) e w X ∧ σ cs g⁻¹ p = q ∧ R7.IsNew χ e q S}

/-- Section 7.2, the example in type `A₂` (`i`, `j` the nodes 1, 2; `J = {1}`, `w = s₁`, `p = t ω₂`, `t ≠ 0`): the three points of `Q` are `t ω₂`,
`t s₂ ω₂`, `t s₁ s₂ ω₂`, with `|N(q)| = 0, 1, 2` for `t > 0` and `2, 1, 0` for `t < 0`. The block of `t ω₂` has two facets, each one atom; the block of
`t s₂ ω₂` has no new face; the block of `t s₁ s₂ ω₂` has one facet, the atom of the fixed label `-α₁`. So for `t > 0` the last facet is the atom of
`-α₁`, and for `t < 0` this atom comes first. The empty face is new at the point with `N(q) = ∅`. -/
def UNIT_A2B : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i j : B),
    (∀ k, k = i ∨ k = j) → i ≠ j → M i j = 3 → χ.colour i = e → ∀ t : ℝ, t ≠ 0 →
    let p := t • TWM.fundW M j
    let q₁ := t • TWM.fundW M j; let q₂ := t • σ cs (cs.simple j) (TWM.fundW M j); let q₃ := t • σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)
    let New := NewAt χ e (cs.simple i) p
    (σ cs (cs.simple i) p = p ∧ {q | ∃ g : W, q = σ cs g p} = {q₁, q₂, q₃} ∧ {q | ∃ g : W, q = σ cs g p}.ncard = 3) ∧
    ((0 < t → (R0.NQ cs q₁).ncard = 0 ∧ (R0.NQ cs q₂).ncard = 1 ∧ (R0.NQ cs q₃).ncard = 2) ∧ (t < 0 → (R0.NQ cs q₁).ncard = 2 ∧ (R0.NQ cs q₂).ncard = 1 ∧ (R0.NQ cs q₃).ncard = 0)) ∧
    (New q₁ \ {∅}).ncard = 2 ∧ (∀ X ∈ New q₁ \ {∅}, ∃ g : W, X = REM3.PFace (Glue.toF16 χ) e {simpleRoot i, simpleRoot i + simpleRoot j} g) ∧
    R3.atoms χ e {simpleRoot i, simpleRoot i + simpleRoot j} = {{simpleRoot i, simpleRoot i + simpleRoot j}} ∧
    New q₂ = ∅ ∧
    (New q₃ \ {∅}).ncard = 1 ∧ (∀ X ∈ New q₃ \ {∅}, ∃ g : W, X = REM3.PFace (Glue.toF16 χ) e {-simpleRoot i} g) ∧
    ∀ q, (∅ : Finset (F16.CPFVtx B)) ∈ New q ↔ (0 < t ∧ q = q₁) ∨ (t < 0 ∧ q = q₃)

theorem unitProof_A2B : UNIT_A2B := by
  intro B W _ M _ _ cs χ e i j hU hij hm hc t ht p q₁ q₂ q₃ New
  obtain ⟨-, ⟨-, hgam, -⟩, ⟨hk, -, hn2, hn1, hQ, hpos, hneg⟩, -, hSt, -, -, hfree, hat, hMo, hr1, hr2, -, -⟩ := REM3.unitProof_A2 B W M cs χ e i j hU hij hm hc
  have hfr := ((hfree _).2 rfl).1
  have hne : simpleRoot i ≠ (simpleRoot j : B →₀ ℝ) := fun h => hij (HXW4DAux.sr_inj h)
  have hne2 : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot i + simpleRoot j := fun h => by
    have h2 : (simpleRoot j : B →₀ ℝ) = 0 := by simpa using h.symm
    have := DFunLike.congr_fun h2 j
    rw [show (simpleRoot j : B →₀ ℝ) j = 1 from Finsupp.single_eq_same] at this; exact one_ne_zero this
  have hne3 : (simpleRoot j : B →₀ ℝ) ≠ simpleRoot i + simpleRoot j := fun h => by
    have h2 : (simpleRoot i : B →₀ ℝ) = 0 := by simpa using h.symm
    have := DFunLike.congr_fun h2 i
    rw [show (simpleRoot i : B →₀ ℝ) i = 1 from Finsupp.single_eq_same] at this; exact one_ne_zero this
  obtain ⟨p1, p2, p3⟩ := hpos 1 one_pos
  rw [one_smul] at p1 p2 p3
  have d12 : TWM.fundW M j ≠ σ cs (cs.simple j) (TWM.fundW M j) := fun h => by
    rw [← h, p1] at p2; exact (Set.singleton_ne_empty _ p2.symm)
  have d13 : TWM.fundW M j ≠ σ cs (cs.simple i * cs.simple j) (TWM.fundW M j) := fun h => by
    rw [← h, p1] at p3; exact ((Set.insert_nonempty _ _).ne_empty p3.symm)
  have d23 : σ cs (cs.simple j) (TWM.fundW M j) ≠ σ cs (cs.simple i * cs.simple j) (TWM.fundW M j) := fun h => by
    rw [← h, p2] at p3
    exact hne (by simpa using (p3 ▸ (Or.inl rfl) : (simpleRoot i : B →₀ ℝ) ∈ ({simpleRoot j} : Set (B →₀ ℝ))))
  have sc : ∀ {x y : B →₀ ℝ}, t • x = t • y ↔ x = y := fun {x y} => ⟨fun h => smul_right_injective _ ht h, fun h => by rw [h]⟩
  have lin : ∀ (g : W) (x : B →₀ ℝ), σ cs g (t • x) = t • σ cs g x := fun g x => map_smul _ _ _
  have fixp : σ cs (cs.simple i) (TWM.fundW M j) = TWM.fundW M j := by
    have : cs.simple i ∈ R0B.Stab cs (TWM.fundW M j) := by rw [hSt]; exact Or.inr rfl
    exact this
  have orb : {q | ∃ g : W, q = σ cs g p} = {q₁, q₂, q₃} := by
    have hx : ∀ y, (∃ g : W, y = σ cs g (TWM.fundW M j)) ↔ y = TWM.fundW M j ∨ y = σ cs (cs.simple j) (TWM.fundW M j) ∨ y = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j) := fun y => by
      have := congrArg (y ∈ ·) hQ; simpa using this
    ext q; constructor
    · rintro ⟨g, rfl⟩
      change σ cs g (t • _) ∈ _
      rw [lin]
      rcases (hx _).1 ⟨g, rfl⟩ with h | h | h <;> rw [h]
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by rw [Glue.geometricRepresentation_one_apply]⟩
      · exact ⟨_, (lin _ _).symm⟩
      · exact ⟨_, (lin _ _).symm⟩
  -- `N(q)` of the three points
  have hN2 : (R0.NQ cs q₂).Nonempty := by
    rcases lt_or_gt_of_ne ht with h | h
    · change (R0.NQ cs (t • _)).Nonempty; rw [(hneg t h).2.1]; exact ⟨_, rfl⟩
    · change (R0.NQ cs (t • _)).Nonempty; rw [(hpos t h).2.1]; exact ⟨_, rfl⟩
  have card2 : ∀ {a b : B →₀ ℝ}, a ≠ b → ({a, b} : Set (B →₀ ℝ)).ncard = 2 := fun h => Set.ncard_pair h
  -- the vectors of the labels
  have hcj : χ.colour j ≠ e := fun h => Glue.colour_ne_of_adj χ ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl (by rw [hm]; decide)⟩) (hc.trans h.symm)
  have hun : (Finset.univ : Finset B) = {i, j} := by ext k; simpa using hU k
  have lamS : ∀ x : B →₀ ℝ, E1.lamP (Glue.toF16 χ) e x = x i • TWM.fundW M i - x j • TWM.fundW M j := fun x => by
    unfold E1.lamP
    rw [hun, Finset.sum_pair hij, ite_eq_left (show (Glue.toF16 χ).colour i = e from hc), ite_eq_right (show ¬ (Glue.toF16 χ).colour j = e from hcj), neg_smul, ← sub_eq_add_neg]
  have ii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have jj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
  have ij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  have ji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  have pw : ∀ (γ : B →₀ ℝ) k, E1.formP M γ (TWM.fundW M k) = γ k := fun γ k => by rw [HXE1Aux.fsymm]; exact HXE1Aux.weight_pair cs k γ
  have lin2 : ∀ (γ : B →₀ ℝ) (a b : ℝ), E1.formP M γ (a • TWM.fundW M i - b • TWM.fundW M j) = a * γ i - b * γ j := fun γ a b => by
    rw [sub_eq_add_neg, ← neg_smul, REM3.faddr, REM3.fsmulr, REM3.fsmulr, pw, pw]; ring
  -- the orthogonal roots of the two labels
  have orthA : ∀ γ, γ ∉ G3.PhiS χ e {simpleRoot i, simpleRoot i + simpleRoot j} := by
    rintro γ ⟨hγ, h0⟩
    have ha := h0 (simpleRoot i) (Finset.mem_insert_self _ _)
    have hb := h0 (simpleRoot i + simpleRoot j) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [lamS, lin2, ii, ij] at ha
    rw [lamS, lin2, Finsupp.add_apply, Finsupp.add_apply, ii, ij, ji, jj] at hb
    have h1 : γ = 0 := by
      ext k; rw [Finsupp.zero_apply]
      rcases hU k with rfl | rfl <;> linarith
    have h2 := D2Aux.root_form_self cs hγ
    rw [h1, map_zero] at h2; exact zero_ne_one h2
  have orthB : ∀ γ, γ ∈ G3.PhiS χ e {-simpleRoot i} → γ i = 0 := by
    rintro γ ⟨-, h0⟩
    have ha := h0 _ (Finset.mem_singleton_self _)
    rw [lamS, lin2, Finsupp.neg_apply, Finsupp.neg_apply, ii, ij] at ha
    linarith
  have gB : ({-simpleRoot i} : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ) := by
    have h := REM3.gam _ (hgam 3)
    have hm4 : (-simpleRoot i : B →₀ ℝ) ∈ ({REM3.A2L i j 3, REM3.A2L i j (3 + 1)} : Finset (B →₀ ℝ)) := Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl)
    exact REM3.gam_mk _ (Finset.singleton_subset_iff.2 (h.1 hm4)) fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  have g0 : (∅ : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ) := REM3.gam_mk _ (Finset.empty_subset _) fun a ha => absurd ha (Finset.notMem_empty _)
  have pfe : ∀ (S : Finset (B →₀ ℝ)) (g : W), REM3.PFace (Glue.toF16 χ) e S g = ∅ ↔ S = ∅ := fun S g => by rw [← Finset.card_eq_zero, REM3.pface_card, Finset.card_eq_zero]
  have gp : ∀ g : W, σ cs g⁻¹ p = t • σ cs g⁻¹ (TWM.fundW M j) := fun g => lin _ _
  have newA : R7.IsNew χ e q₁ {simpleRoot i, simpleRoot i + simpleRoot j} := fun γ _ => orthA γ
  have newB : R7.IsNew χ e q₃ {-simpleRoot i} := fun γ hγ hγ' => by
    have h0 := orthB γ hγ'
    rcases lt_or_gt_of_ne ht with h | h
    · rw [show R0.NQ cs q₃ = ∅ from (hneg t h).2.2] at hγ; exact hγ
    · rw [show R0.NQ cs q₃ = _ from (hpos t h).2.2] at hγ
      rcases hγ with rfl | hγ
      · rw [ii] at h0; exact one_ne_zero h0
      · rw [Set.mem_singleton_iff.1 hγ, Finsupp.add_apply, ii, ji, add_zero] at h0; exact one_ne_zero h0
  have nn : ∀ {a : B →₀ ℝ} {T : Finset (B →₀ ℝ)}, a ∈ T → T ≠ ∅ := fun ha h => Finset.notMem_empty _ (h ▸ ha)
  have E1' : New q₁ \ {∅} = {x | ∃ g : W, x = REM3.PFace (Glue.toF16 χ) e {simpleRoot i, simpleRoot i + simpleRoot j} g ∧ σ cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j} := by
    ext X; constructor
    · rintro ⟨⟨S, hS, g, rfl, hK, hg, -⟩, hX⟩
      have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hX ((pfe S g).2 h)
      rw [gp, sc] at hg
      rcases (hk S hS hSn g).1 hK with ⟨rfl, h⟩ | ⟨-, h⟩
      · exact ⟨g, rfl, h⟩
      · exact absurd (hg.symm.trans h) d13
    · rintro ⟨g, rfl, hg⟩
      exact ⟨⟨_, hfr.1, g, rfl, (hk _ hfr.1 ⟨_, Finset.mem_insert_self _ _⟩ g).2 (Or.inl ⟨rfl, hg⟩), by rw [gp, sc]; exact hg, newA⟩, fun h => nn (Finset.mem_insert_self _ _) ((pfe _ g).1 h)⟩
  have E3' : New q₃ \ {∅} = {x | ∃ g : W, x = REM3.PFace (Glue.toF16 χ) e {-simpleRoot i} g ∧ σ cs g⁻¹ (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)} := by
    ext X; constructor
    · rintro ⟨⟨S, hS, g, rfl, hK, hg, -⟩, hX⟩
      have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hX ((pfe S g).2 h)
      rw [gp, sc] at hg
      rcases (hk S hS hSn g).1 hK with ⟨-, h⟩ | ⟨rfl, h⟩
      · exact absurd (h.symm.trans hg) d13
      · exact ⟨g, rfl, h⟩
    · rintro ⟨g, rfl, hg⟩
      exact ⟨⟨_, gB, g, rfl, (hk _ gB ⟨_, Finset.mem_singleton_self _⟩ g).2 (Or.inr ⟨rfl, hg⟩), by rw [gp, sc]; exact hg, newB⟩, fun h => nn (Finset.mem_singleton_self _) ((pfe _ g).1 h)⟩
  have nE : ∀ q, R7.IsNew χ e q ∅ ↔ R0.NQ cs q = ∅ := fun q =>
    ⟨fun h => Set.eq_empty_iff_forall_notMem.2 fun γ hγ => h γ hγ ⟨hγ.1.1, fun b hb => absurd hb (Finset.notMem_empty _)⟩, fun h γ hγ => by rw [h] at hγ; exact absurd hγ (Set.notMem_empty _)⟩
  refine ⟨⟨by rw [lin, fixp], orb, by
      rw [orb, Set.ncard_insert_of_notMem, Set.ncard_pair fun h => d23 (sc.1 h)]
      rintro (h | h)
      · exact d12 (sc.1 h)
      · exact d13 (sc.1 h)⟩,
    ⟨fun h => ⟨by rw [(hpos t h).1, Set.ncard_empty], by rw [(hpos t h).2.1, Set.ncard_singleton], by rw [(hpos t h).2.2, card2 hne2]⟩,
      fun h => ⟨by rw [(hneg t h).1, card2 hne3], by rw [(hneg t h).2.1, Set.ncard_singleton], by rw [(hneg t h).2.2, Set.ncard_empty]⟩⟩,
    by rw [E1', hn2], fun X hX => by rw [E1'] at hX; obtain ⟨g, h, -⟩ := hX; exact ⟨g, h⟩, hat, ?_, by rw [E3', hn1],
    fun X hX => by rw [E3'] at hX; obtain ⟨g, h, -⟩ := hX; exact ⟨g, h⟩, fun q => ⟨?_, ?_⟩⟩
  · refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro X ⟨S, hS, g, rfl, hK, hg, hN⟩
    by_cases hSe : S = ∅
    · rw [hSe, nE] at hN; exact hN2.ne_empty hN
    · rw [gp, sc] at hg
      rcases (hk S hS (Finset.nonempty_iff_ne_empty.2 hSe) g).1 hK with ⟨-, h⟩ | ⟨-, h⟩
      · exact d12 (h.symm.trans hg)
      · exact d23 (hg.symm.trans h)
  · rintro ⟨S, hS, g, h0, hK, hg, hN⟩
    have hSe := (pfe S g).1 h0.symm
    rw [hSe, nE] at hN
    have hq : q ∈ ({q₁, q₂, q₃} : Set (B →₀ ℝ)) := by rw [← orb]; exact ⟨_, hg.symm⟩
    rcases hq with rfl | rfl | hq
    · refine Or.inl ⟨(lt_or_gt_of_ne ht).resolve_left fun h => ?_, rfl⟩
      rw [(hneg t h).1] at hN; exact (Set.insert_nonempty _ _).ne_empty hN
    · exact absurd hN hN2.ne_empty
    · have hq' : q = q₃ := hq
      rw [hq'] at hN
      refine Or.inr ⟨(lt_or_gt_of_ne ht).resolve_right fun h => ?_, hq'⟩
      rw [(hpos t h).2.2] at hN; exact (Set.insert_nonempty _ _).ne_empty hN
  · have mk : ∀ g : W, σ cs g⁻¹ p = q → R0.NQ cs q = ∅ → (∅ : Finset (F16.CPFVtx B)) ∈ New q := fun g hg hN =>
      ⟨∅, g0, g, ((pfe ∅ g).2 rfl).symm, (by unfold REM3.Kept; simp), hg, (nE q).2 hN⟩
    rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact mk 1 (by rw [inv_one, Glue.geometricRepresentation_one_apply]) (hpos t h).1
    · exact mk (cs.simple i * cs.simple j)⁻¹ (by rw [inv_inv, lin]) (hneg t h).2.2

end A2B

/-! ## Part 7 -/

section E6B

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- Section 6, the end of the `E₆` example (Bourbaki numbering, node `k` is `ν.symm (k - 1)`; `J = {1, 4, 6}` is the class `e`), in the terms of
Section 7. Let `[S, g]` be a facet of `K(F, w)` (a kept face with two atoms) and `q = g⁻¹ p` its block for a point `p` of `Fix(w)` off the
hyperplanes of the roots that are not orthogonal to `Fix(w)`. The facet is the simplex of the two fixed negative simple labels with the empty free
face: `S = {-α₁, -α₆}`, `A_q = {1, 6}`, and the empty face is the one free face of `U_q`. The free faces are those of a block of `W_P`,
`P = {2, 3, 4, 5}`, with the colouring `({4}, {2, 3, 5})` (Lemma 7.10), where `r_{4}(w) = 0`; no chart ray occurs, in `W` or in `W_P`. -/
def UNIT_E6B : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (ν : B ≃ Fin 6),
    REM3.IsE6 M ν → χ.colour (ν.symm 3) = e →
    let s := fun k : Fin 6 => cs.simple (ν.symm k)
    let w := s 1 * s 3 * s 4 * s 1 * s 3 * s 2
    let P : Set B := {i | ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4}
    (D2.rK χ e P w = 0 ∧ ∀ i ∈ P, χ.colour i = e ↔ i = ν.symm 3) ∧
    ∀ S ∈ F16.gammaC (Glue.toF16 χ), ∀ g : W, REM3.Kept (Glue.toF16 χ) e w (REM3.PFace (Glue.toF16 χ) e S g) → S.card = 2 →
      (∀ k, K6B.InAq cs χ e w g k ↔ k = ν.symm 0 ∨ k = ν.symm 5) ∧ S = {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} ∧ S = K6B.AqLabels cs χ e w g ∧
      ∀ p : B →₀ ℝ, σ cs w p = p → (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, σ cs w y = y ∧ E1.formP M γ y ≠ 0) → E1.formP M γ p ≠ 0) →
        let q := σ cs g⁻¹ p
        (∀ T ∈ F16.gammaC (Glue.toF16 χ), ∀ h : W, σ cs h q = q → K6B.IsStable χ e w (g * h) T → K6B.IsFree χ e T → T = ∅) ∧
        (R0B.Lfix cs (R0B.conj w g) = {0} ∧ ∀ D, D3.chartRays χ e q (R0B.conj w g) D = ∅) ∧
        (R7.IsNew χ e q S →
          ∀ q' : B →₀ ℝ, (∀ k : B, K6B.InAq cs χ e w g k → q' k = 0) → (∀ i : B, ¬ K6B.InAq cs χ e w g i → E1.formP M (simpleRoot i) (q - q') = 0) →
          ∀ (W2 : Type) [Group W2] [Finite W2] (M2 : CoxeterMatrix (K6B.Iprime cs χ e w g)) (cs2 : CoxeterSystem M2 W2),
            (∀ i j : K6B.Iprime cs χ e w g, M2 i j = M i.1 j.1) →
          ∀ ψ : W2 →* W, Function.Injective ψ → (∀ i : K6B.Iprime cs χ e w g, ψ (cs2.simple i) = cs.simple i.1) →
          ∀ χ2 : Bicolouring cs2, (∀ i : K6B.Iprime cs χ e w g, χ2.colour i = χ.colour i.1) →
          ∀ q2 : K6B.Iprime cs χ e w g →₀ ℝ, K6B.emb q2 = q' → ∀ u2 : W2, ψ u2 = R0B.conj w g →
            (∀ i : K6B.Iprime cs χ e w g, i.1 ∈ P) ∧ (∀ i : K6B.Iprime cs χ e w g, χ2.colour i = e ↔ i.1 = ν.symm 3) ∧
            (∀ T h2, K6B.IsBlockFace χ2 e q2 u2 (T, h2) ↔ T = ∅ ∧ h2 ∈ R0B.Stab cs2 q2) ∧ ∀ D, D3.chartRays χ2 e q2 u2 D = ∅)

theorem noRay {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W)
    (h : ∀ x, σ cs u x = -x → x = 0) (D : Set (B →₀ ℝ)) : D3.chartRays χ e q u D = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun R hR => ?_
  have h1 : Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR.2.2
  have h2 : Submodule.span ℝ R = ⊥ := (Submodule.span_eq_bot (R := ℝ)).2 fun x hx => h x (hR.2.1.2.1 hx)
  rw [h2, finrank_bot] at h1; exact zero_ne_one h1

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (ν : B ≃ Fin 6)

theorem colE {χ : Bicolouring cs} {e : Bool} (h : REM3.IsE6 M ν) (h3 : χ.colour (ν.symm 3) = e) :
    χ.colour (ν.symm 0) = e ∧ χ.colour (ν.symm 1) ≠ e ∧ χ.colour (ν.symm 2) ≠ e ∧ χ.colour (ν.symm 4) ≠ e ∧ χ.colour (ν.symm 5) = e := by
  have key : ∀ k l : Fin 6, REM3.E6Adj (k + 1) (l + 1) → k ≠ l → χ.colour (ν.symm k) ≠ χ.colour (ν.symm l) := fun k l hkl hne =>
    Glue.colour_ne_of_adj χ ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h' => hne (ν.symm.injective h'), Or.inl (by
      rw [h]; simp only [ν.symm.injective.eq_iff, ν.apply_symm_apply, ite_eq_right hne, ite_eq_left hkl]; decide)⟩)
  have k31 := key 3 1 (by decide) (by decide)
  have k32 := key 3 2 (by decide) (by decide)
  have k34 := key 3 4 (by decide) (by decide)
  have k20 := key 2 0 (by decide) (by decide)
  have k45 := key 4 5 (by decide) (by decide)
  rw [h3] at k31 k32 k34
  have bb : ∀ {a b c : Bool}, a ≠ b → b ≠ c → c = a := by decide
  exact ⟨bb k32 k20, k31.symm, k32.symm, k34.symm, bb k34 k45⟩

omit [Fintype B] in
theorem irrE (h : REM3.IsE6 M ν) : IsIrreducible M := by
  have adj : ∀ k l : Fin 6, REM3.E6Adj (k + 1) (l + 1) → k ≠ l → (coxeterGraph M).Adj (ν.symm k) (ν.symm l) := fun k l hkl hne =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h' => hne (ν.symm.injective h'), Or.inl (by
      rw [h]; simp only [ν.symm.injective.eq_iff, ν.apply_symm_apply, ite_eq_right hne, ite_eq_left hkl]; decide)⟩
  have a1 := (adj 3 1 (by decide) (by decide)).reachable
  have a2 := (adj 3 2 (by decide) (by decide)).reachable
  have a4 := (adj 3 4 (by decide) (by decide)).reachable
  refine ⟨⟨ν.symm 0⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨ν.symm 3, fun v => ?_⟩⟩
  obtain ⟨k, rfl⟩ := ν.symm.surjective v
  fin_cases k
  · exact a2.trans (adj 2 0 (by decide) (by decide)).reachable
  · exact a1
  · exact a2
  · exact SimpleGraph.Reachable.refl _
  · exact a4
  · exact a4.trans (adj 4 5 (by decide) (by decide)).reachable

/-- `r_{4}(w) = 0` in `W_P`. -/
theorem rE6P {χ : Bicolouring cs} {e : Bool} (h : REM3.IsE6 M ν) (h3 : χ.colour (ν.symm 3) = e) :
    D2.rK χ e {i | ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4} (REM3.w6 cs ν) = 0 := by
  obtain ⟨c0, c1, c2, c4, c5⟩ := colE cs ν h h3
  set P : Set B := {i | ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4} with hP
  set w := REM3.w6 cs ν with hw
  let a := fun k : Fin 6 => (simpleRoot (ν.symm k) : B →₀ ℝ)
  have hPm : ∀ k : Fin 6, ν.symm k ∈ P ↔ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := fun k => by rw [hP, Set.mem_setOf_eq, ν.apply_symm_apply]
  have hVK : ∀ x : B →₀ ℝ, x ∈ D2.VK P ↔ x (ν.symm 0) = 0 ∧ x (ν.symm 5) = 0 := fun x => by
    unfold D2.VK
    rw [Finsupp.mem_supported']
    constructor
    · intro hx; exact ⟨hx _ fun h' => by have := (hPm 0).1 h'; revert this; decide, hx _ fun h' => by have := (hPm 5).1 h'; revert this; decide⟩
    · rintro ⟨h0, h5⟩ i hi
      obtain ⟨k, rfl⟩ := ν.symm.surjective i
      rw [hPm] at hi
      fin_cases k
      · exact h0
      · exact absurd (Or.inl rfl) hi
      · exact absurd (Or.inr (Or.inl rfl)) hi
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hi
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hi
      · exact h5
  have f1 : D2.fixK cs P w 1 = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx2
    have hx3 : σ cs w x = x := by rw [hx2]; simp
    obtain ⟨t, u, rfl⟩ := (REM3.w6fix' cs ν h x).1 hx3
    obtain ⟨h0, h5⟩ := (hVK _).1 hx1
    rw [REM3.omlin cs ν h] at h0 h5
    simp at h0 h5
    have ht : t = 0 := by linarith
    have hu : u = 0 := by linarith
    rw [ht, hu]; simp
  have f2 : D2.fixK cs P w (-1) = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    obtain ⟨-, hx2⟩ := Submodule.mem_inf.1 hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx2
    have hx3 : σ cs w x = -x := by rw [hx2]; simp
    exact REM3.w6neg cs ν h x hx3
  have hZ : D2.ZK cs P w = D2.rootsK cs P := Set.ext fun γ => ⟨fun h => h.1, fun h => ⟨h, fun x hx => by
    rw [f1, Submodule.mem_bot] at hx; rw [hx, map_zero], fun x hx => by rw [f2, Submodule.mem_bot] at hx; rw [hx, map_zero]⟩⟩
  have hfa : ∀ i j : Fin 6, E1.formP M (a i) (a j) = if i = j then 2 else if REM3.E6Adj (i + 1) (j + 1) then -1 else 0 := fun i j => by
    have h1 : E1.formP M (simpleRoot (ν.symm i)) (simpleRoot (ν.symm j)) = 2 * -Real.cos (Real.pi / M (ν.symm i) (ν.symm j)) :=
      congrArg (2 * ·) (Glue.geometricForm_simpleRoot_simpleRoot _ _)
    change E1.formP M (simpleRoot (ν.symm i)) (simpleRoot (ν.symm j)) = _
    rw [h1, h]
    simp only [ν.symm.injective.eq_iff, ν.apply_symm_apply]
    split_ifs
    · push_cast; rw [div_one, Real.cos_pi]; norm_num
    · push_cast; rw [Real.cos_pi_div_three]; norm_num
    · push_cast; rw [Real.cos_pi_div_two]; norm_num
  have cr : ∀ k l : Fin 6, (a k) (ν.symm l) = if k = l then 1 else 0 := REM3.crd ν
  have hne : ∀ i j : Fin 6, i ≠ j → a i ≠ a j := fun i j hij h' => by
    have := DFunLike.congr_fun h' (ν.symm i)
    rw [cr, cr, ite_eq_left rfl, ite_eq_right hij.symm] at this; exact one_ne_zero this
  have mR : ∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 → a k ∈ D2.rootsK cs P := fun k hk => ⟨D2Aux.simpleRoot_mem_roots' cs _, (hVK _).2 (by rw [cr, cr]; rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)⟩
  have hS : IsD4Sys M (D2.rootsK cs P) (a 3) (a 1) (a 2) (a 4) := by
    refine ⟨⟨?_, four_li fun k k₁ k₂ k₃ h' => ?_, fun γ hγ => ?_⟩, fun γ hγ => by rw [fP, D2Aux.root_form_self cs hγ.1, mul_one],
      ⟨hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact mR _ (by decide)
    · have q := fun l : Fin 6 => DFunLike.congr_fun h' (ν.symm l)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, cr, smul_eq_mul, Finsupp.zero_apply] at q
      have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4
      simp at q1 q2 q3 q4
      exact ⟨q3, q1, q2, q4⟩
    · have hx := expand ν γ
      obtain ⟨g0, g5⟩ := (hVK γ).1 hγ.2
      rw [Fin.sum_univ_six, g0, g5, zero_smul, zero_smul, zero_add, add_zero] at hx
      rcases (Glue.root_nonneg_or_nonpos cs γ hγ.1).1 with h' | h'
      · refine four_comb (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (h' (ν.symm 3)) (h' (ν.symm 1)) (h' (ν.symm 2)) (h' (ν.symm 4)) (Or.inl ?_)
        refine hx.trans ?_; abel
      · refine four_comb (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (neg_nonneg.2 (h' (ν.symm 3))) (neg_nonneg.2 (h' (ν.symm 1)))
          (neg_nonneg.2 (h' (ν.symm 2))) (neg_nonneg.2 (h' (ν.symm 4))) (Or.inr ?_)
        refine hx.trans ?_; simp only [neg_smul]; abel
    all_goals exact (hfa _ _).trans (by simp [REM3.E6Adj])
  -- `w` is a product of reflections of `Φ_P`
  have hcl : σ cs w ∈ Submonoid.closure (D2.refl M '' D2.rootsK cs P) := by
    have one : ∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 → σ cs (cs.simple (ν.symm k)) ∈ Submonoid.closure (D2.refl M '' D2.rootsK cs P) := fun k hk =>
      Submonoid.subset_closure ⟨a k, mR k hk, LinearMap.ext fun x => by
        rw [refl_eq cs (D2Aux.simpleRoot_mem_roots' cs _), Glue.geometricRepresentation_simple_apply, fP]⟩
    rw [hw]; unfold REM3.w6
    simp only [map_mul]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (one 1 (by decide)) (one 3 (by decide))) (one 4 (by decide))) (one 1 (by decide))) (one 3 (by decide))) (one 2 (by decide))
  have hx0 : ∀ (g : W) , (∀ x, σ cs g x (ν.symm 0) = x (ν.symm 0) ∧ σ cs g x (ν.symm 5) = x (ν.symm 5)) → ∀ γ ∈ D2.rootsK cs P, σ cs g γ ∈ D2.rootsK cs P := fun g hg γ hγ =>
    ⟨Glue.geometricRepresentation_mem_roots cs _ hγ.1, (hVK _).2 (by rw [(hg γ).1, (hg γ).2]; exact (hVK _).1 hγ.2)⟩
  have hwx : ∀ x, σ cs w x (ν.symm 0) = x (ν.symm 0) ∧ σ cs w x (ν.symm 5) = x (ν.symm 5) := fun x => ⟨(REM3.w6x cs ν h x).1, (REM3.w6x cs ν h x).2.2.2.2.2⟩
  have himg : σ cs w '' D2.rootsK cs P = D2.rootsK cs P := by
    refine Set.Subset.antisymm (by rintro _ ⟨γ, hγ, rfl⟩; exact hx0 w hwx γ hγ) fun γ hγ => ⟨σ cs w⁻¹ γ, hx0 w⁻¹ (fun x => ?_) γ hγ, HXR5.rep_rep_inv cs w γ⟩
    have := hwx (σ cs w⁻¹ x)
    rw [show σ cs w (σ cs w⁻¹ x) = x from HXR5.rep_rep_inv cs w x] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have hodd : D2.IsOddComp cs P w (D2.rootsK cs P) := ⟨by rw [hZ]; exact d4_comp hS, d4_branch hS, himg, σ cs w, hcl, fun x _ => rfl⟩
  have huniq : ∀ Γ, D2.IsOddComp cs P w Γ → Γ = D2.rootsK cs P := fun Γ hΓ => comp_unique (d4_comp hS) (hZ ▸ hΓ.1)
  have adjE : ∀ k l : Fin 6, REM3.E6Adj (k + 1) (l + 1) → k ≠ l → (coxeterGraph M).Adj (ν.symm k) (ν.symm l) := fun k l hkl hne =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h' => hne (ν.symm.injective h'), Or.inl (by
      rw [h]; simp only [ν.symm.injective.eq_iff, ν.apply_symm_apply, ite_eq_right hne, ite_eq_left hkl]; decide)⟩
  have hbr : D2.BranchInJ χ e P (D2.rootsK cs P) := by
    let n := fun (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) => (⟨ν.symm k, (hPm k).2 hk⟩ : P)
    have ninj : ∀ k l hk hl, k ≠ l → n k hk ≠ n l hl := fun k l hk hl hkl h' => hkl (ν.symm.injective (congrArg Subtype.val h'))
    refine ⟨n 3 (by decide), h3, ?_, a 3, mR 3 (by decide), n 3 (by decide), ?_, SimpleGraph.Reachable.refl _⟩
    · have hsub : ({n 1 (by decide), n 2 (by decide), n 4 (by decide)} : Set P) ⊆ ((coxeterGraph M).induce P).neighborSet (n 3 (by decide)) := by
        rintro x (rfl | rfl | rfl)
        · exact adjE 3 1 (by decide) (by decide)
        · exact adjE 3 2 (by decide) (by decide)
        · exact adjE 3 4 (by decide) (by decide)
      have hc : ({n 1 (by decide), n 2 (by decide), n 4 (by decide)} : Set P).ncard = 3 := by
        have hn : n 1 (by decide) ∉ ({n 2 (by decide), n 4 (by decide)} : Set P) := by
          intro h'
          rcases h' with h' | h'
          · exact ninj 1 2 (by decide) (by decide) (by decide) h'
          · exact ninj 1 4 (by decide) (by decide) (by decide) h'
        rw [Set.ncard_insert_of_notMem hn, Set.ncard_pair (ninj 2 4 (by decide) (by decide) (by decide))]
      unfold D2.IsBranch
      rw [← hc]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    · change (a 3) (ν.symm 3) ≠ 0
      rw [cr, ite_eq_left rfl]; exact one_ne_zero
  have hcorr : D2.corrK χ e P w = -2 := by
    unfold D2.corrK
    rw [finsum_eq_single _ (D2.rootsK cs P) (fun Γ hΓ => by haveI : IsEmpty (D2.IsOddComp cs P w Γ) := ⟨fun h' => hΓ (huniq Γ h')⟩; exact finsum_of_isEmpty _)]
    haveI : Unique (D2.IsOddComp cs P w (D2.rootsK cs P)) := uniqueProp hodd
    rw [finsum_unique, ite_eq_left hbr]
  have hJ1 : {j | j ∈ P ∧ χ.colour j = e} = {ν.symm 3} := by
    ext j; obtain ⟨k, rfl⟩ := ν.symm.surjective j
    rw [Set.mem_setOf_eq, hPm, Set.mem_singleton_iff, ν.symm.injective.eq_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h'⟩
      exacts [absurd h' c1, absurd h' c2, rfl, absurd h' c4]
    · rintro rfl; exact ⟨by decide, h3⟩
  have hJ2 : {j | j ∈ P ∧ χ.colour j ≠ e} = {ν.symm 1, ν.symm 2, ν.symm 4} := by
    ext j; obtain ⟨k, rfl⟩ := ν.symm.surjective j
    simp only [Set.mem_setOf_eq, hPm, Set.mem_insert_iff, Set.mem_singleton_iff, ν.symm.injective.eq_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h'⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), absurd h3 h', Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨by decide, c1⟩, ⟨by decide, c2⟩, ⟨by decide, c4⟩]
  have hc3 : ({ν.symm 1, ν.symm 2, ν.symm 4} : Set B).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair fun h' => absurd (ν.symm.injective h') (by decide)]
    rintro (h' | h') <;> exact absurd (ν.symm.injective h') (by decide)
  unfold D2.rK
  rw [f1, f2, hcorr, hJ1, hJ2, hc3, Set.ncard_singleton, finrank_bot]
  norm_num

end

theorem unitProof_E6B : UNIT_E6B := by
  intro B W _ M _ _ cs χ e ν h h3 s w P
  obtain ⟨c0, c1, c2, c4, c5⟩ := colE cs ν h h3
  have hw : w = REM3.w6 cs ν := rfl
  have hPm : ∀ k : Fin 6, ν.symm k ∈ P ↔ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := fun k => by change ν (ν.symm k) = 1 ∨ _ ↔ _; rw [ν.apply_symm_apply]
  have hcP : ∀ i ∈ P, χ.colour i = e ↔ i = ν.symm 3 := fun i hi => by
    obtain ⟨k, rfl⟩ := ν.symm.surjective i
    constructor
    · intro h'
      rcases (hPm k).1 hi with rfl | rfl | rfl | rfl
      exacts [absurd h' c1, absurd h' c2, rfl, absurd h' c4]
    · intro h'; rw [h']; exact h3
  refine ⟨⟨rE6P cs ν h h3, hcP⟩, fun S hS g hK hcard => ?_⟩
  -- the kept faces
  have kept : ∀ T ∈ F16.gammaC (Glue.toF16 χ), ∀ g : W, REM3.Kept (Glue.toF16 χ) e w (REM3.PFace (Glue.toF16 χ) e T g) →
      ∀ b ∈ T, (b = -simpleRoot (ν.symm 0) ∨ b = -simpleRoot (ν.symm 5)) ∧ ∃ j, χ.colour j = e ∧ b = -simpleRoot j ∧ σ cs w (σ cs g (TWM.fundW M j)) = σ cs g (TWM.fundW M j) := fun T hT g hk b hb => by
    obtain ⟨h1, h2⟩ := ((REM3.unitProof_NEGFIX B W M cs (Glue.toF16 χ) e w (REM3.w6neg cs ν h) T hT g).1).1 hk
    obtain ⟨j, hj, rfl⟩ := h1 b hb
    obtain ⟨k, rfl⟩ := ν.symm.surjective j
    have h4 := h2 _ hb
    refine ⟨?_, _, hj, rfl, h4⟩
    rcases REM3.plane_j cs ν h k g h4 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have n05 : (-simpleRoot (ν.symm 0) : B →₀ ℝ) ≠ -simpleRoot (ν.symm 5) := fun h' => by
    have := ν.symm.injective (HXW4DAux.sr_inj (neg_injective h')); revert this; decide
  have hSe : S = {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} :=
    Finset.eq_of_subset_of_card_le (fun b hb => by rw [Finset.mem_insert, Finset.mem_singleton]; exact (kept S hS g hK b hb).1) (by rw [hcard, Finset.card_pair n05])
  have hfixiff : ∀ k, σ cs (R0B.conj w g) (TWM.fundW M k) = TWM.fundW M k ↔ σ cs w (σ cs g (TWM.fundW M k)) = σ cs g (TWM.fundW M k) := fun k => by
    unfold R0B.conj
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply]
    constructor
    · intro h'
      have := congrArg (σ cs g) h'
      rwa [show σ cs g (σ cs g⁻¹ _) = _ from HXR5.rep_rep_inv cs g _] at this
    · intro h'
      rw [h']; have := HXR5.rep_rep_inv cs g⁻¹ (TWM.fundW M k); rwa [inv_inv] at this
  have hA : ∀ k, K6B.InAq cs χ e w g k ↔ k = ν.symm 0 ∨ k = ν.symm 5 := fun k => by
    unfold K6B.InAq
    rw [hfixiff]
    constructor
    · rintro ⟨-, h'⟩
      obtain ⟨l, rfl⟩ := ν.symm.surjective k
      rcases REM3.plane_j cs ν h l g h' with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · have hm : ∀ k, (-simpleRoot k : B →₀ ℝ) ∈ S → χ.colour k = e ∧ σ cs w (σ cs g (TWM.fundW M k)) = σ cs g (TWM.fundW M k) := fun k hk => by
        obtain ⟨-, j, hj, he, hf⟩ := kept S hS g hK _ hk
        have : k = j := HXW4DAux.sr_inj (neg_injective he)
        rw [this]; exact ⟨hj, hf⟩
      rintro (rfl | rfl)
      · exact hm _ (by rw [hSe]; exact Finset.mem_insert_self _ _)
      · exact hm _ (by rw [hSe]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hneg : ∀ x, σ cs (R0B.conj w g) x = -x → x = 0 := fun x hx => by
    unfold R0B.conj at hx
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply] at hx
    have h1 := congrArg (σ cs g) hx
    rw [show σ cs g (σ cs g⁻¹ _) = _ from HXR5.rep_rep_inv cs g _, map_neg] at h1
    have h2 := REM3.w6neg cs ν h _ h1
    have h4 := HXR5.rep_rep_inv cs g⁻¹ x
    rw [inv_inv, show σ cs g x = 0 from h2] at h4
    exact h4.symm.trans (map_zero _)
  refine ⟨hA, hSe, ?_, fun p hp hgen => ?_⟩
  · ext b
    unfold K6B.AqLabels
    rw [hSe, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, (hA _).2 (Or.inl rfl)⟩, rfl⟩
      · exact ⟨_, (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, (hA _).2 (Or.inr rfl)⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases (hA k).1 ((@Finset.mem_filter _ _ (_) _ _).1 hk).2 with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  intro q
  have free : ∀ T ∈ F16.gammaC (Glue.toF16 χ), ∀ h' : W, K6B.IsStable χ e w (g * h') T → K6B.IsFree χ e T → T = ∅ := fun T hT h' hs hf => by
    have hk : REM3.Kept (Glue.toF16 χ) e w (REM3.PFace (Glue.toF16 χ) e T (g * h')) := by
      refine ((REM3.unitProof_KEEP B W M cs (Glue.toF16 χ) e T hT (g * h') w).1).2 ⟨?_, fun b hb hb' => ?_, fun j hj hj' => ?_⟩
      · rw [← Finset.coe_inj, Finset.coe_image]; exact hs.1
      · exact (Glue.geometricRepresentation_mul_apply cs w (g * h') _).trans (hs.2.1 b hb hb')
      · exact (Glue.geometricRepresentation_mul_apply cs w (g * h') _).trans (hs.2.2 j hj hj')
    refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
    obtain ⟨-, j, hj, rfl, -⟩ := kept T hT _ hk b hb
    exact hf j hj hb
  refine ⟨fun T hT h' _ hs hf => free T hT h' hs hf, ⟨?_, noRay χ e q _ hneg⟩, fun hnew q' hq1 hq2 W2 _ _ M2 cs2 hM ψ hψ hs χ2 hχ q2 hq u2 hu => ?_⟩
  · ext x; exact ⟨fun hx => hneg x hx, fun hx => by rw [Set.mem_singleton_iff.1 hx]; change σ cs _ 0 = -0; rw [map_zero, neg_zero]⟩
  have hgq : σ cs g q = p := HXR5.rep_rep_inv cs g p
  have hst : K6B.IsStable χ e w (g * 1) S := by
    obtain ⟨k1, k2, k3⟩ := ((REM3.unitProof_KEEP B W M cs (Glue.toF16 χ) e S hS g w).1).1 hK
    rw [mul_one]
    refine ⟨by rw [← Finset.coe_image]; exact congrArg _ k1, fun b hb hb' => ?_, fun j hj hj' => ?_⟩
    · exact (Glue.geometricRepresentation_mul_apply cs w g _).symm.trans (k2 b hb hb')
    · exact (Glue.geometricRepresentation_mul_apply cs w g _).symm.trans (k3 j hj hj')
  have hirr : IsIrreducible M := irrE ν h
  obtain ⟨-, k2, -⟩ := K6B.unitProof_K6B B W M cs hirr (by rw [Fintype.card_congr ν]; decide) χ e w p hp hgen q ⟨g⁻¹, rfl⟩ g hgq
    ⟨1, by rw [map_one]; rfl, S, hS, hst, hnew⟩ q' hq1 hq2 W2 M2 cs2 hM ψ hψ hs χ2 hχ q2 hq u2 hu
  have hI : ∀ i : K6B.Iprime cs χ e w g, i.1 ∈ P := fun i => by
    obtain ⟨k, hk⟩ := ν.symm.surjective i.1
    have h' := i.2
    rw [hA, ← hk, ν.symm.injective.eq_iff, ν.symm.injective.eq_iff] at h'
    rw [← hk, hPm]
    have hd : ∀ k : Fin 6, ¬(k = 0 ∨ k = 5) → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
    exact hd k h'
  have hpar : P3LK.Par cs cs2 (Subtype.val : K6B.Iprime cs χ e w g → B) ψ := ⟨Subtype.val_injective, hM, hs⟩
  refine ⟨hI, fun i => by rw [hχ]; exact hcP _ (hI i), fun T h2 => ⟨fun hT => ?_, ?_⟩, noRay χ2 e q2 u2 fun x hx => ?_⟩
  · obtain ⟨-, hg', hs', hf'⟩ := k2 T h2 hT
    have h0 := free _ hg' _ hs' hf'
    exact ⟨Finset.image_eq_empty.1 h0, hT.2.1⟩
  · rintro ⟨rfl, hst'⟩
    exact ⟨⟨REM3.gam_mk _ (Finset.empty_subset _) fun a ha => absurd ha (Finset.notMem_empty _), by simp, fun j _ => Finset.notMem_empty _⟩, hst', fun b hb => absurd hb (Finset.notMem_empty _)⟩
  · refine hpar.E_inj ?_
    rw [map_zero]
    refine hneg _ ?_
    rw [← hu]
    refine (hpar.gr u2 x).trans ?_
    rw [← map_neg]; exact congrArg _ hx

end E6B

/-! ## Part 8 -/

section Eul

open scoped Classical ContinuousMap
open TauCeti

/-- The alternating sum of a finite complex. -/
noncomputable def alt {V : Type} (K : Finset (Finset V)) : ℤ := ∑ s ∈ K, (-1 : ℤ) ^ s.card

theorem complexOf_mem {V : Type} [DecidableEq V] {K : Finset (Finset V)} (hK : F1.IsComplex K) (s : Finset {v // v ∈ K.biUnion id}) :
    s ∈ P7C55S.complexOf K ↔ s.Nonempty ∧ s.map (Function.Embedding.subtype _) ∈ K := by
  constructor
  · rintro ⟨h, σ, hσ, h1⟩
    refine ⟨h, hK.2 σ hσ _ fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    exact h1 u hu
  · rintro ⟨h, h1⟩
    exact ⟨h, _, h1, fun v hv => Finset.mem_map.2 ⟨v, hv, rfl⟩⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- The rational homology of a wedge of spheres, carried along a homotopy equivalence. -/
theorem hom_wedge {X : Type} [TopologicalSpace X] {k N : ℕ} (e : X ≃ₕ P7C55S.SphereWedge (k : ℤ) N) (q : ℕ) :
    Nonempty (((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) q).obj (TopCat.of X)) ≃ₗ[ℚ]
      ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) q).obj (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin N) => k)))) := by
  rw [← SkelH.wedge_eq]
  exact ⟨(e.reducedSingularHomologyIso (ModuleCat.of ℚ ℚ) q).toLinearEquiv⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem hom_rank {X : Type} [TopologicalSpace X] {k N : ℕ} (e : X ≃ₕ P7C55S.SphereWedge (k : ℤ) N) (q : ℕ) :
    Module.finrank ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) q).obj (TopCat.of X)) = if q = k then N else 0 := by
  obtain ⟨f⟩ := hom_wedge e q
  rw [f.finrank_eq, TopCat.finrank_reducedSingularHomology_sphereWedge]
  by_cases h : q = k
  · subst h; simp
  · rw [ite_eq_right h, Finset.card_eq_zero]; exact Finset.filter_eq_empty_iff.2 fun i _ h' => h h'.symm

set_option synthInstance.maxHeartbeats 200000 in
theorem hom_fin {X : Type} [TopologicalSpace X] {k N : ℕ} (e : X ≃ₕ P7C55S.SphereWedge (k : ℤ) N) :
    Module.Finite ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.of X)) := by
  obtain ⟨f⟩ := hom_wedge e 0
  have hfin : Module.Finite ℚ ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin N) => k))) := Module.Finite.equiv (TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := ℚ) (fun _ : ULift.{0} (Fin N) => k) 0).symm
  exact Module.Finite.equiv f.symm

theorem wedge_ne (k N : ℕ) : Nonempty (P7C55S.SphereWedge (k : ℤ) N) := by
  change Nonempty (P7C55S.sphereWedgeTop (k : ℤ) N)
  rw [SkelH.wedge_eq]
  exact ⟨Classical.arbitrary _⟩

theorem finsum_aux (k N : ℕ) (f : ℕ → ℕ) (h : ∀ q, f q = (if q = k then N else 0) + if q = 0 then 1 else 0) :
    ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (f q : ℤ) = (-1) ^ k * (N : ℤ) + 1 := by
  have hq : ∀ q : ℕ, (-1 : ℤ) ^ q * (f q : ℤ) = (if q = k then (-1) ^ k * (N : ℤ) else 0) + if q = 0 then 1 else 0 := fun q => by
    rw [h]
    by_cases a : q = k <;> by_cases b : q = 0
    · subst a; subst b; simp
    · subst a; simp [b]
    · subst b; simp [a]
    · simp [a, b]
  rw [finsum_congr hq, finsum_add_distrib]
  · rw [finsum_eq_single _ k fun q h => ite_eq_right h, finsum_eq_single _ 0 fun q h => ite_eq_right h, ite_eq_left rfl, ite_eq_left rfl]
  · exact (Set.finite_singleton k).subset fun q h => by by_contra h'; exact h (ite_eq_right h')
  · exact (Set.finite_singleton 0).subset fun q h => by by_contra h'; exact h (ite_eq_right h')

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem hom_unred {X : Type} [TopologicalSpace X] {k N : ℕ} (e : X ≃ₕ P7C55S.SphereWedge (k : ℤ) N) (q : ℕ) :
    Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) =
      (if q = k then N else 0) + if q = 0 then 1 else 0 := by
  obtain ⟨x⟩ := wedge_ne k N
  have hne : Nonempty (TopCat.of X) := ⟨e.symm.toFun x⟩
  have hf0 := hom_fin e
  have h1 := ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add (ModuleCat.of ℚ ℚ) (X := TopCat.of X) q
  have h2 : Module.finrank ℚ (ModuleCat.of ℚ ℚ) = 1 := Module.finrank_self ℚ
  rw [hom_rank e q, h2] at h1
  exact h1

set_option synthInstance.maxHeartbeats 200000 in
theorem euler_of_wedge {X : Type} [TopologicalSpace X] [FiniteCWType X] {k N : ℕ} (e : X ≃ₕ P7C55S.SphereWedge (k : ℤ) N) :
    eulerChar X = (-1) ^ k * (N : ℤ) + 1 :=
  (eulerChar_eq_finsum_finrank_singularHomology X ℚ).trans (finsum_aux k N _ (hom_unred e))

theorem alt_wedge {V : Type} [DecidableEq V] {K : Finset (Finset V)} (hK : F1.IsComplex K) {k N : ℕ}
    (e : P7C55S.Realization K ≃ₕ P7C55S.SphereWedge (k : ℤ) N) : alt K = (-1) ^ (k + 1) * (N : ℤ) := by
  have hfin : Finite (SetLike.Face (P7C55S.complexOf K)) := Finite.of_injective (fun σ => σ.1) fun a b h => Subtype.ext h
  let _ : Fintype (SetLike.Face (P7C55S.complexOf K)) := Fintype.ofFinite _
  -- the count of the faces
  have h1 : eulerChar (P7C55S.complexOf K).Realization = 1 - alt K := by
    rw [AbstractSimplicialComplex.eulerChar_realization, finsum_eq_sum_of_fintype]
    have h2 : alt K = 1 + ∑ s ∈ K.erase ∅, (-1 : ℤ) ^ s.card := by
      unfold alt; rw [← Finset.add_sum_erase K _ hK.1]; simp
    have h3 : ∑ σ : SetLike.Face (P7C55S.complexOf K), (-1 : ℤ) ^ (σ.1.card + 1) = -∑ s ∈ K.erase ∅, (-1 : ℤ) ^ s.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun σ _ => σ.1.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_
      · intro σ _
        obtain ⟨a, b⟩ := (complexOf_mem hK σ.1).1 σ.2
        exact Finset.mem_erase.2 ⟨by rw [← Finset.nonempty_iff_ne_empty, Finset.map_nonempty]; exact a, b⟩
      · intro σ _ τ _ h
        exact Subtype.ext (Finset.map_injective _ h)
      · intro s hs
        obtain ⟨hs0, hs1⟩ := Finset.mem_erase.1 hs
        have he : (s.subtype (fun v => v ∈ K.biUnion id)).map (Function.Embedding.subtype _) = s :=
          Finset.subtype_map_of_mem fun x hx => Finset.mem_biUnion.2 ⟨s, hs1, hx⟩
        refine ⟨⟨s.subtype (fun v => v ∈ K.biUnion id), (complexOf_mem hK _).2 ⟨?_, by rw [he]; exact hs1⟩⟩, Finset.mem_univ _, he⟩
        rw [← Finset.map_nonempty (f := Function.Embedding.subtype _), he]
        exact Finset.nonempty_iff_ne_empty.2 hs0
      · intro σ _
        rw [Finset.card_map, pow_succ]; ring
    rw [h3, h2]; ring
  -- the count of the homology
  have h4 := euler_of_wedge (X := (P7C55S.complexOf K).Realization) e
  rw [h1] at h4
  rw [pow_succ]; linarith

/-! ### The recursion over the tops -/

variable {P : Type} [PartialOrder P] [Fintype P]

/-- The chains in a set of elements. -/
noncomputable def chIn (D : Finset P) : Finset (Finset P) := D.powerset.filter fun s => IsChain (· ≤ ·) (s : Set P)

omit [Fintype P] in
theorem mem_chIn {D s : Finset P} : s ∈ chIn D ↔ s ⊆ D ∧ IsChain (· ≤ ·) (s : Set P) := by
  unfold chIn; rw [Finset.mem_filter, Finset.mem_powerset]

omit [Fintype P] in
theorem chain_max {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P)) (hne : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  obtain ⟨m, hm, h⟩ := s.exists_maximal hne
  refine ⟨m, hm, fun x hx => ?_⟩
  by_cases e : x = m
  · exact e.le
  · rcases hs hx hm e with h' | h'
    · exact h'
    · exact h hx h'

theorem alt_union {D₁ D₂ : Finset P} (h1 : ∀ x ∈ D₁, ∀ y ≤ x, y ∈ D₁) (h2 : ∀ x ∈ D₂, ∀ y ≤ x, y ∈ D₂) :
    alt (chIn (D₁ ∪ D₂)) = alt (chIn D₁) + alt (chIn D₂) - alt (chIn (D₁ ∩ D₂)) := by
  have hu : chIn (D₁ ∪ D₂) = chIn D₁ ∪ chIn D₂ := by
    ext s
    rw [Finset.mem_union, mem_chIn, mem_chIn, mem_chIn]
    constructor
    · rintro ⟨hs, hc⟩
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl ⟨Finset.empty_subset _, hc⟩
      · obtain ⟨m, hm, h⟩ := chain_max hc hne
        rcases Finset.mem_union.1 (hs hm) with h' | h'
        · exact Or.inl ⟨fun x hx => h1 m h' x (h x hx), hc⟩
        · exact Or.inr ⟨fun x hx => h2 m h' x (h x hx), hc⟩
    · rintro (⟨hs, hc⟩ | ⟨hs, hc⟩)
      · exact ⟨hs.trans Finset.subset_union_left, hc⟩
      · exact ⟨hs.trans Finset.subset_union_right, hc⟩
  have hi : chIn (D₁ ∩ D₂) = chIn D₁ ∩ chIn D₂ := by
    ext s
    rw [Finset.mem_inter, mem_chIn, mem_chIn, mem_chIn, Finset.subset_inter_iff]
    tauto
  unfold alt
  rw [hu, hi, eq_sub_iff_add_eq, Finset.sum_union_inter]

omit [Fintype P] in
theorem alt_cone {D : Finset P} {z : P} (hz : z ∈ D) (h : ∀ y ∈ D, y ≤ z) : alt (chIn D) = 0 := by
  have e : ∀ D : Finset P, alt (chIn D) = ∑ s ∈ D.powerset, if IsChain (· ≤ ·) (s : Set P) then (-1 : ℤ) ^ s.card else 0 := fun D => by
    unfold alt chIn; rw [Finset.sum_filter]
  rw [e, ← Finset.insert_erase hz, Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_powerset.1 hs
  have hzs : z ∉ s := fun h' => Finset.notMem_erase z D (hs' h')
  have hiff : IsChain (· ≤ ·) ((insert z s : Finset P) : Set P) ↔ IsChain (· ≤ ·) (s : Set P) := by
    rw [Finset.coe_insert]
    exact ⟨fun h' => h'.mono (Set.subset_insert _ _), fun h' => h'.insert fun b hb _ => Or.inr (h b (Finset.mem_of_mem_erase (hs' hb)))⟩
  by_cases hc : IsChain (· ≤ ·) (s : Set P)
  · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc), Finset.card_insert_of_notMem hzs, pow_succ]; ring
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc (hiff.1 h'), add_zero]

theorem alt_empty : alt (chIn (∅ : Finset P)) = 1 := by
  have : chIn (∅ : Finset P) = {∅} := by
    ext s; rw [mem_chIn, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; simp⟩⟩
  rw [this]; unfold alt; simp

/-- The elements below `z i` that are below an earlier `z j`. -/
noncomputable def Early {t : ℕ} (z : Fin t → P) (i : Fin t) : Finset P := Finset.univ.filter fun y => y ≤ z i ∧ ∃ j < i, y ≤ z j

theorem alt_rec {t : ℕ} (z : Fin t → P) (ht : 0 < t) (hall : ∀ y, ∃ i, y ≤ z i) :
    alt (S9Top.chains P) = -∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), alt (chIn (Early z i)) := by
  let D : ℕ → Finset P := fun n => Finset.univ.filter fun y => ∃ j : Fin t, j.val < n ∧ y ≤ z j
  have key : ∀ n, 1 ≤ n → n ≤ t → alt (chIn (D n)) = -∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val < n), alt (chIn (Early z i)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      have h0 : Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val < 1) = ∅ := Finset.filter_eq_empty_iff.2 fun i _ => by omega
      rw [h0, Finset.sum_empty, neg_zero]
      refine alt_cone (z := z ⟨0, ht⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨0, ht⟩, Nat.zero_lt_one, le_rfl⟩) fun y hy => ?_
      obtain ⟨-, j, hj, h⟩ := Finset.mem_filter.1 hy
      have : j = ⟨0, ht⟩ := Fin.ext (by simpa using hj)
      rwa [this] at h
    | succ n hn ih =>
      intro hnt
      let i : Fin t := ⟨n, by omega⟩
      let L : Finset P := Finset.univ.filter fun y => y ≤ z i
      have hD : D (n + 1) = D n ∪ L := by
        ext y
        simp only [D, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | h'
          · exact Or.inl ⟨j, h', h⟩
          · exact Or.inr (by rwa [show i = j from Fin.ext h'.symm])
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by omega, h⟩
          · exact ⟨i, Nat.lt_succ_self n, h⟩
      have hI : D n ∩ L = Early z i := by
        ext y
        simp only [D, L, Early, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
      have hL : alt (chIn L) = 0 := alt_cone (z := z i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩) fun y hy => (Finset.mem_filter.1 hy).2
      rw [hD, alt_union (fun x hx y hy => ?_) (fun x hx y hy => ?_), hL, hI, ih (by omega)]
      · have hs : Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val < n + 1) = insert i (Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val < n)) := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, b⟩
            by_cases h' : j.val = n
            · exact Or.inl (Fin.ext h')
            · exact Or.inr ⟨a, by omega⟩
          · rintro (rfl | ⟨a, b⟩)
            · exact ⟨hn, Nat.lt_succ_self n⟩
            · exact ⟨a, by omega⟩
        rw [hs, Finset.sum_insert (by simp [i])]; ring
      · obtain ⟨-, j, hj, h⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, hy.trans h⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.trans (Finset.mem_filter.1 hx).2⟩
  have h1 : S9Top.chains P = chIn (D t) := by
    ext s
    unfold S9Top.chains chIn
    rw [show D t = Finset.univ from Finset.eq_univ_iff_forall.2 fun y => Finset.mem_filter.2 ⟨Finset.mem_univ _, by obtain ⟨i, h⟩ := hall y; exact ⟨i, i.2, h⟩⟩]
  rw [h1, key t ht le_rfl]
  congr 2
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, i.2⟩⟩

/-- Two posets with the same comparability have the same alternating sum. -/
theorem alt_iso {Q : Type} [PartialOrder Q] [Fintype Q] (f : Q → P) (hf : Function.Injective f) (hle : ∀ a b, a ≤ b ∨ b ≤ a ↔ f a ≤ f b ∨ f b ≤ f a) (D : Finset P)
    (hD : ∀ y, y ∈ D ↔ ∃ a, f a = y) : alt (S9Top.chains Q) = alt (chIn D) := by
  unfold alt
  refine Finset.sum_bij (fun s _ => s.map ⟨f, hf⟩) ?_ ?_ ?_ fun s _ => by rw [Finset.card_map]
  · intro s hs
    have hc : IsChain (· ≤ ·) (s : Set Q) := (Finset.mem_filter.1 hs).2
    refine mem_chIn.2 ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hy; exact (hD _).2 ⟨a, rfl⟩
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact (hle a b).1 (hc ha hb fun h => hab (congrArg f h))
  · intro s _ s' _ h; exact Finset.map_injective _ h
  · intro u hu
    obtain ⟨hu1, hu2⟩ := mem_chIn.1 hu
    have he : (Finset.univ.filter fun a => f a ∈ u).map ⟨f, hf⟩ = u := by
      ext y; rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (Finset.mem_filter.1 ha).2
      · intro hy; obtain ⟨a, rfl⟩ := (hD y).1 (hu1 hy); exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, rfl⟩
    refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩, he⟩
    intro a ha b hb hab
    exact (hle a b).2 (hu2 (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 fun h => hab (hf h))

end Eul

/-! ## Part 9 -/

section Sph

open F16 F18 S91
open scoped Classical ContinuousMap
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- `π ∈ NC`, `m Fix(π) = X`, and `m` has minimal length in `m W_π`. -/
def IsTop (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)) (m π : Q.G) : Prop :=
  π ∈ PRINTBR.NC Q.cs Q.chi ∧ (∀ v, v ∈ X ↔ ∃ x ∈ PRINTBR.fixSp Q.cs π, v = CoxeterSystem.geometricRepresentation Q.cs m x) ∧
    ∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs π), Q.cs.length m ≤ Q.cs.length x

def TopList (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)) (t : ℕ) (m π : Fin t → Q.G) : Prop :=
  (∀ i, IsTop Q X (m i) (π i)) ∧
  (∀ i j, PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs (π i)) = PRINTBR.coset (m j) (PRINTBR.ncPar Q.cs (π j)) → i = j) ∧
  (∀ u ξ : Q.G, IsTop Q X u ξ → ∃ i, PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs (π i)) = PRINTBR.coset u (PRINTBR.ncPar Q.cs ξ)) ∧
  ∀ i j, i ≤ j → Q.cs.length (m i) ≤ Q.cs.length (m j)

/-- Auxiliary statement. -/
def UNIT_SPH : Prop :=
  ∀ (Q : CoxFactor), IsIrreducible Q.M → ∀ A : Set (Q.B →₀ ℝ), A ⊆ roots Q.cs → 2 ≤ Module.finrank ℝ (QGFlats.flatOf Q.M A) →
    ∃ (g : Q.G) (K : Set Q.B),
      (∀ v, v ∈ QGFlats.flatOf Q.M A ↔ CoxeterSystem.geometricRepresentation Q.cs g⁻¹ v ∈ QGFlats.flatOf Q.M (simpleRoot '' K)) ∧
      (∃ (t : ℕ) (m π : Fin t → Q.G), TopList Q (QGFlats.flatOf Q.M (simpleRoot '' K)) t m π) ∧
      ∀ (t : ℕ) (m π : Fin t → Q.G), TopList Q (QGFlats.flatOf Q.M (simpleRoot '' K)) t m π →
        0 < t ∧ (∀ i, m i = 1 ↔ i.val = 0) ∧
        ∀ [Fintype (S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M A))] [∀ i, Fintype (IP Q.cs Q.chi (π i) (Inv Q.cs (m i)))],
          (∀ i, 0 < i.val → Nonempty (IP Q.cs Q.chi (π i) (Inv Q.cs (m i))) ∧
            ∃ n : ℕ, Nonempty (P7C55S.Realization (S9Top.chains (IP Q.cs Q.chi (π i) (Inv Q.cs (m i)))) ≃ₕ
              P7C55S.SphereWedge ((Module.finrank ℝ (QGFlats.flatOf Q.M A) : ℤ) - 2) n)) ∧
          (∃ N : ℕ, Nonempty (P7C55S.Realization (S9Top.chains (S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M A))) ≃ₕ
              P7C55S.SphereWedge ((Module.finrank ℝ (QGFlats.flatOf Q.M A) : ℤ) - 1) N)) ∧
          ∀ (N : ℕ) (n : Fin t → ℕ),
            Nonempty (P7C55S.Realization (S9Top.chains (S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M A))) ≃ₕ
              P7C55S.SphereWedge ((Module.finrank ℝ (QGFlats.flatOf Q.M A) : ℤ) - 1) N) →
            (∀ i, 0 < i.val → Nonempty (P7C55S.Realization (S9Top.chains (IP Q.cs Q.chi (π i) (Inv Q.cs (m i)))) ≃ₕ
              P7C55S.SphereWedge ((Module.finrank ℝ (QGFlats.flatOf Q.M A) : ℤ) - 2) (n i))) →
            N = ∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), n i

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

theorem supp_par {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {K : Set B} {u : W} (hu : u ∈ parabolic cs K) {j : B} (hj : j ∉ K) :
    ∀ v : B →₀ ℝ, ρ cs u v j = v j := by
  unfold parabolic at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    intro v
    have : j ≠ k := fun h => hj (h ▸ hk)
    rw [S9NC.simple_apply]; simp [simpleRoot, Finsupp.single_eq_of_ne this]
  | one => intro v; rw [S9NC.rho_one]
  | mul a b _ _ ha hb => intro v; rw [S9NC.rho_mul, ha, hb]
  | inv a _ ha => intro v; have := ha (ρ cs a⁻¹ v); rwa [S9NC.rho_inv', eq_comm] at this

/-- An element of `W_π` other than `1` makes some root of `Φ_π⁺` negative. -/
theorem neg_in (Q : CoxFactor) (π q : Q.G) (hq : q ∈ PRINTBR.ncPar Q.cs π) (hq1 : q ≠ 1) :
    ∃ β ∈ S9NC.pOf Q.cs π, -(ρ Q.cs q β) ∈ S9NC.pOf Q.cs π := by
  have hFA : ∀ v, v ∈ PRINTBR.fixSp Q.cs π ↔ v ∈ QGFlats.flatOf Q.M (S9NC.pOf Q.cs π) := fun v => by
    rw [REM3.mem_flatOf]
    exact ⟨fun hv r hr => hr.2 v hv, fun h => S9NC.fix_of_orth Q.cs π v h⟩
  obtain ⟨g0, K, hg0⟩ := REM3.flat_transl Q (S9NC.pOf Q.cs π) fun r hr => hr.1.1
  obtain ⟨g, ⟨u0, hu0, rfl⟩, hmin⟩ := Set.exists_min_image {x | ∃ u ∈ parabolic Q.cs K, x = g0 * u} Q.cs.length (Set.toFinite _) ⟨g0 * 1, 1, one_mem _, rfl⟩
  have hXK : ∀ v, v ∈ QGFlats.flatOf Q.M (simpleRoot '' K) ↔ ∀ k ∈ K, Bf Q.M (simpleRoot k) v = 0 := fun v => by
    rw [REM3.mem_flatOf]; exact ⟨fun h k hk => h _ ⟨k, hk, rfl⟩, by rintro h _ ⟨k, hk, rfl⟩; exact h k hk⟩
  have hg : ∀ v, v ∈ PRINTBR.fixSp Q.cs π ↔ ∀ k ∈ K, Bf Q.M (simpleRoot k) (ρ Q.cs (g0 * u0)⁻¹ v) = 0 := fun v => by
    rw [hFA, hg0, hXK, mul_inv_rev, S9NC.rho_mul]
    constructor
    · intro h k hk; rw [S9NC.parabolic_fix Q.cs h (inv_mem hu0)]; exact h k hk
    · intro h
      have h1 := S9NC.parabolic_fix Q.cs h hu0
      rw [S9NC.rho_inv'] at h1
      intro k hk; rw [h1]; exact h k hk
  have hgpos : ∀ k ∈ K, ∀ l, 0 ≤ ρ Q.cs (g0 * u0) (simpleRoot k) l := fun k hk => by
    have hs0 : IsNonneg (simpleRoot k : Q.B →₀ ℝ) := fun j => by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num
    refine S9NC.pos_of_len Q.cs ⟨S9NC.simple_roots Q.cs k, hs0⟩ (t := Q.cs.simple k) ⟨1, k, S9NC.rho_one _ _, by group⟩ (g0 * u0) ?_
    exact hmin _ ⟨u0 * Q.cs.simple k, mul_mem hu0 (Subgroup.subset_closure ⟨k, hk, rfl⟩), by group⟩
  clear hmin
  generalize g0 * u0 = g at hg hgpos
  obtain ⟨y, hy1, hy2⟩ := S9NC.generic Q.cs K
  have hk0 : g⁻¹ * q * g ∈ parabolic Q.cs K := by
    refine hy2 _ ?_
    have h1 : ρ Q.cs g y ∈ PRINTBR.fixSp Q.cs π := (hg _).2 fun k hk => by rw [S9NC.rho_inv]; exact hy1 k hk
    rw [S9NC.rho_mul, S9NC.rho_mul, (S9NC.mf _ _ _).1 (hq h1), S9NC.rho_inv]
  have hk1 : g⁻¹ * q * g ≠ 1 := fun h => hq1 (by
    have : q = g * (g⁻¹ * q * g) * g⁻¹ := by group
    rw [this, h]; group)
  obtain ⟨i, hi⟩ := Q.cs.exists_rightDescent_of_ne_one hk1
  have hneg := F9.Glue.nonpos_of_length_gt Q.cs (g⁻¹ * q * g) i hi
  have hiK : i ∈ K := by
    by_contra hi'
    have h1 := hneg i
    have h2 := supp_par Q.cs hk0 hi' (simpleRoot i)
    have h3 : ρ Q.cs (g⁻¹ * q * g) (simpleRoot i) i ≤ 0 := h1
    rw [h2] at h3
    simp [simpleRoot] at h3
    linarith
  have hort : ∀ v ∈ PRINTBR.fixSp Q.cs π, Bf Q.M (ρ Q.cs g (simpleRoot i)) v = 0 := fun v hv => by
    have := (hg v).1 hv i hiK
    rwa [← S9NC.form_rho Q.cs g, S9NC.rho_inv'] at this
  refine ⟨ρ Q.cs g (simpleRoot i), ⟨⟨S9NC.rho_roots Q.cs g (S9NC.simple_roots Q.cs i), hgpos i hiK⟩, hort⟩,
    ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).2 (S9NC.rho_roots Q.cs q (S9NC.rho_roots Q.cs g (S9NC.simple_roots Q.cs i))), fun l => ?_⟩, fun v hv => ?_⟩
  · have e1 : ρ Q.cs q (ρ Q.cs g (simpleRoot i)) = ρ Q.cs g (ρ Q.cs (g⁻¹ * q * g) (simpleRoot i)) := by
      rw [← S9NC.rho_mul, ← S9NC.rho_mul]; congr 1; group
    rw [e1]
    set z := ρ Q.cs (g⁻¹ * q * g) (simpleRoot i) with hz
    have e2 : z = ∑ j, z j • simpleRoot j := by
      ext l'
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single l']
      · simp [simpleRoot]
      · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
      · simp
    rw [e2, map_sum, Finsupp.neg_apply, Finsupp.finsetSum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ K
    · have h4 : z j ≤ 0 := hneg j
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h4 (hgpos j hj l))
    · have h3 : z j = 0 := by
        rw [hz, supp_par Q.cs hk0 hj]
        have : j ≠ i := fun h => hj (h ▸ hiK)
        simp [simpleRoot, Finsupp.single_eq_of_ne this]
      rw [h3]; simp
  · have h1 := (S9NC.mf _ _ _).1 (hq hv)
    rw [map_neg, LinearMap.neg_apply]
    conv_lhs => rw [← h1]
    rw [S9NC.form_rho, hort v hv, neg_zero]

theorem par_mul (Q : CoxFactor) (π : Q.G) {a b : Q.G} (ha : a ∈ PRINTBR.ncPar Q.cs π) (hb : b ∈ PRINTBR.ncPar Q.cs π) : a * b ∈ PRINTBR.ncPar Q.cs π := fun v hv => by
  rw [S9NC.mf, S9NC.rho_mul, (S9NC.mf _ _ _).1 (hb hv), (S9NC.mf _ _ _).1 (ha hv)]

theorem par_inv (Q : CoxFactor) (π : Q.G) {a : Q.G} (ha : a ∈ PRINTBR.ncPar Q.cs π) : a⁻¹ ∈ PRINTBR.ncPar Q.cs π := fun v hv => by
  rw [S9NC.mf]; conv_lhs => rw [← (S9NC.mf _ _ _).1 (ha hv)]
  rw [S9NC.rho_inv]

theorem self_par (Q : CoxFactor) (π : Q.G) : π ∈ PRINTBR.ncPar Q.cs π := show PRINTBR.fixSp Q.cs π ≤ PRINTBR.fixSp Q.cs π from le_rfl

theorem one_par (Q : CoxFactor) (π : Q.G) : (1 : Q.G) ∈ PRINTBR.ncPar Q.cs π := fun v _ => (S9NC.mf _ _ _).2 (S9NC.rho_one _ _)

theorem mem_self (Q : CoxFactor) (m π : Q.G) : m ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs π) := ⟨1, one_par Q π, (mul_one m).symm⟩

theorem coset_of_mem (Q : CoxFactor) {m u π : Q.G} (h : u ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs π)) :
    PRINTBR.coset m (PRINTBR.ncPar Q.cs π) = PRINTBR.coset u (PRINTBR.ncPar Q.cs π) := by
  obtain ⟨y, hy, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨y⁻¹ * z, par_mul Q π (par_inv Q π hy) hz, by group⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨y * z, par_mul Q π hy hz, by group⟩

/-- If `m` has minimal length in `m W_π`, then `m Φ_π⁺` is positive. -/
theorem min_pos (Q : CoxFactor) (m π : Q.G) (hm : ∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs π), Q.cs.length m ≤ Q.cs.length x) (β : Q.B →₀ ℝ)
    (hβ : β ∈ S9NC.pOf Q.cs π) : IsNonneg (ρ Q.cs m β) := by
  obtain ⟨t, ht⟩ := S9NC.exists_refl Q.cs hβ.1.1
  exact S9NC.pos_of_len Q.cs hβ.1 ht m (hm _ ⟨t, fun v hv => by rw [S9NC.mf, S9NC.refl_apply Q.cs ht, hβ.2 v hv]; simp, rfl⟩)

/-- If `u W_π` has an element `v ≠ u` that is not longer than `u`, then `u` makes a root of `Φ_π⁺` negative. -/
theorem inv_ex (Q : CoxFactor) (u v π : Q.G) (hv : v ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs π)) (hne : v ≠ u) (hl : Q.cs.length v ≤ Q.cs.length u) :
    ∃ β ∈ S9NC.pOf Q.cs π, β ∈ Inv Q.cs u := by
  -- from an element of minimal length
  have key : ∀ m' ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs π), m' ≠ u → (∀ x ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs π), Q.cs.length m' ≤ Q.cs.length x) →
      ∃ β ∈ S9NC.pOf Q.cs π, β ∈ Inv Q.cs u := by
    intro m' hm' hne' hmin
    have hc := coset_of_mem Q hm'
    obtain ⟨q, hq, hu⟩ : u ∈ PRINTBR.coset m' (PRINTBR.ncPar Q.cs π) := hc ▸ mem_self Q u π
    obtain ⟨β, hβ, hβ'⟩ := neg_in Q π q hq fun h => hne' (by rw [hu, h, mul_one])
    refine ⟨β, hβ, hβ.1, ?_⟩
    have h1 := min_pos Q m' π (hc ▸ hmin) _ hβ'
    have h2 : -(ρ Q.cs u β) = ρ Q.cs m' (-(ρ Q.cs q β)) := by rw [map_neg, hu, S9NC.rho_mul]
    change -(ρ Q.cs u β) ∈ positiveRoots Q.cs
    rw [h2]
    exact ⟨S9NC.rho_roots Q.cs m' hβ'.1.1, h1⟩
  obtain ⟨m', hm', hmin⟩ := Set.exists_min_image (PRINTBR.coset u (PRINTBR.ncPar Q.cs π)) Q.cs.length (Set.toFinite _) ⟨u, mem_self Q u π⟩
  by_cases h : m' = u
  · subst h; exact key v hv hne fun x hx => hl.trans (hmin x hx)
  · exact key m' hm' h hmin

/-- An inversion in `Φ_π⁺` gives a shorter element of `u W_π`. -/
theorem shorter (Q : CoxFactor) (u π : Q.G) (β : Q.B →₀ ℝ) (hβ : β ∈ S9NC.pOf Q.cs π) (hi : β ∈ Inv Q.cs u) :
    ∃ v ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs π), Q.cs.length v < Q.cs.length u := by
  by_contra hcon
  push Not at hcon
  have h1 := min_pos Q u π hcon β hβ
  have h2 : -(ρ Q.cs u β) ∈ positiveRoots Q.cs := hi.2
  have h3 : ρ Q.cs u β = 0 := by
    ext j; have a := h1 j; have b := h2.2 j; rw [Finsupp.neg_apply] at b; exact le_antisymm (neg_nonneg.1 b) a
  have h4 := S9NC.form_root Q.cs (S9NC.rho_roots Q.cs u hβ.1.1)
  rw [h3] at h4; simp at h4

/-- an element of `NC` is determined by its fixed space. -/
theorem nc_inj (Q : CoxFactor) {x y : Q.G} (hx : x ∈ PRINTBR.NC Q.cs Q.chi) (hy : y ∈ PRINTBR.NC Q.cs Q.chi) (h : PRINTBR.fixSp Q.cs x = PRINTBR.fixSp Q.cs y) :
    x = y := by
  have hc := HXPRINTBR.fix_c_bot (cs := Q.cs) (χ := Q.chi)
  exact F48.RlApi.absLe_antisymm Q.cs (HXKPNCFAux.absOrd_of_fixed_le Q.cs hc hx hy h.ge) (HXKPNCFAux.absOrd_of_fixed_le Q.cs hc hy hx h.le)

theorem mem_XK (Q : CoxFactor) (K : Set Q.B) (v : Q.B →₀ ℝ) : v ∈ QGFlats.flatOf Q.M (simpleRoot '' K) ↔ ∀ k ∈ K, Bf Q.M (simpleRoot k) v = 0 := by
  rw [REM3.mem_flatOf]; exact ⟨fun h k hk => h _ ⟨k, hk, rfl⟩, by rintro h _ ⟨k, hk, rfl⟩; exact h k hk⟩

theorem rho_inj (Q : CoxFactor) (m : Q.G) : Function.Injective (ρ Q.cs m) := fun a b h => by
  have := congrArg (ρ Q.cs m⁻¹) h; rwa [S9NC.rho_inv, S9NC.rho_inv] at this

theorem top_fix (Q : CoxFactor) {X : Submodule ℝ (Q.B →₀ ℝ)} {m π : Q.G} (h : IsTop Q X m π) (v : Q.B →₀ ℝ) : v ∈ PRINTBR.fixSp Q.cs π ↔ ρ Q.cs m v ∈ X := by
  rw [h.2.1]
  constructor
  · exact fun hv => ⟨v, hv, rfl⟩
  · rintro ⟨x, hx, e⟩; rwa [rho_inj Q m e]

theorem top_dim (Q : CoxFactor) {X : Submodule ℝ (Q.B →₀ ℝ)} {m π : Q.G} (h : IsTop Q X m π) : Module.finrank ℝ (PRINTBR.fixSp Q.cs π) = Module.finrank ℝ X := by
  have hmap : (PRINTBR.fixSp Q.cs π).map (ρ Q.cs m) = X := by
    ext v; rw [Submodule.mem_map, h.2.1]
    exact exists_congr fun x => and_congr_right fun _ => eq_comm
  rw [← hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rho_inj Q m) _))

theorem top_same (Q : CoxFactor) {X : Submodule ℝ (Q.B →₀ ℝ)} {m π π' : Q.G} (h : IsTop Q X m π) (h' : IsTop Q X m π') : π = π' :=
  nc_inj Q h.1 h'.1 (by ext v; rw [top_fix Q h, top_fix Q h'])

/-- Tops, one contained in the other, are equal. -/
theorem top_sub (Q : CoxFactor) {X : Submodule ℝ (Q.B →₀ ℝ)} {m π m' π' : Q.G} (h : IsTop Q X m π) (h' : IsTop Q X m' π')
    (hs : PRINTBR.coset m (PRINTBR.ncPar Q.cs π) ⊆ PRINTBR.coset m' (PRINTBR.ncPar Q.cs π')) :
    PRINTBR.coset m (PRINTBR.ncPar Q.cs π) = PRINTBR.coset m' (PRINTBR.ncPar Q.cs π') := by
  have h1 := coset_of_mem Q (hs (mem_self Q m π))
  have h2 : π ∈ PRINTBR.ncPar Q.cs π' := by
    obtain ⟨y, hy, e⟩ := h1 ▸ hs ⟨π, self_par Q π, rfl⟩
    rwa [mul_left_cancel e]
  have h3 : PRINTBR.fixSp Q.cs π' = PRINTBR.fixSp Q.cs π :=
    Submodule.eq_of_le_of_finrank_eq h2 (by rw [top_dim Q h, top_dim Q h'])
  rw [h1, nc_inj Q h.1 h'.1 h3.symm]

theorem top_ex (Q : CoxFactor) (K : Set Q.B) (m π : Q.G) (hπ : π ∈ PRINTBR.NC Q.cs Q.chi)
    (hX : ∀ v ∈ PRINTBR.fixSp Q.cs π, ρ Q.cs m v ∈ QGFlats.flatOf Q.M (simpleRoot '' K))
    (hmin : ∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs π), Q.cs.length m ≤ Q.cs.length x) :
    ∃ ξ, IsTop Q (QGFlats.flatOf Q.M (simpleRoot '' K)) m ξ ∧ PRINTBR.coset m (PRINTBR.ncPar Q.cs ξ) ⊆ PRINTBR.coset m (PRINTBR.ncPar Q.cs π) := by
  obtain ⟨ξ, h1, h2, h3, h4⟩ := REM3.topK Q K m π hπ hX hmin
  exact ⟨ξ, ⟨h1, h3, h4⟩, h2⟩

theorem list_ex (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)) : ∃ (t : ℕ) (m π : Fin t → Q.G), TopList Q X t m π := by
  let T : Type := {s : Set Q.G // ∃ u ξ, IsTop Q X u ξ ∧ s = PRINTBR.coset u (PRINTBR.ncPar Q.cs ξ)}
  let _ : Fintype T := Fintype.ofFinite _
  choose u ξ h1 h2 using fun s : T => s.2
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let f : Fin (Fintype.card T) → ℕ := fun i => Q.cs.length (u (e i))
  let σ := Tuple.sort f
  refine ⟨Fintype.card T, fun i => u (e (σ i)), fun i => ξ (e (σ i)), fun i => h1 _, fun i j h => ?_, fun a b hab => ?_, fun i j hij => Tuple.monotone_sort f hij⟩
  · dsimp only at h
    rw [← h2, ← h2] at h
    exact σ.injective (e.injective (Subtype.ext h))
  · refine ⟨σ.symm (e.symm ⟨_, a, b, hab, rfl⟩), ?_⟩
    dsimp only
    rw [← h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

section list
variable (Q : CoxFactor) (K : Set Q.B) {t : ℕ} {m π : Fin t → Q.G}

theorem first (hL : TopList Q (QGFlats.flatOf Q.M (simpleRoot '' K)) t m π) : 0 < t ∧ ∀ i, m i = 1 ↔ i.val = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  have hc : PRINTBR.coxC Q.chi ∈ PRINTBR.NC Q.cs Q.chi := by
    change PRINTBR.reflLen Q.cs _ + PRINTBR.reflLen Q.cs _ = _
    rw [inv_mul_cancel, show PRINTBR.reflLen Q.cs (1 : Q.G) = 0 from Nat.le_zero.1 (S9NC.len_le Q.cs [] (by simp) rfl), add_zero]
  obtain ⟨ξ, hξ, -⟩ := top_ex Q K 1 (PRINTBR.coxC Q.chi) hc (fun v hv => by
    rw [HXPRINTBR.fix_c_bot, Submodule.mem_bot] at hv; rw [hv, map_zero]; exact zero_mem _) fun x _ => by rw [Q.cs.length_one]; exact Nat.zero_le _
  obtain ⟨i, hi⟩ := h3 1 ξ hξ
  have hi1 : Q.cs.length (m i) = 0 := Nat.le_zero.1 (Q.cs.length_one ▸ (h1 i).2.2 1 (hi ▸ mem_self Q 1 ξ))
  have ht : 0 < t := i.pos
  have h0 : m ⟨0, ht⟩ = 1 := Q.cs.length_eq_zero_iff.1 (Nat.le_zero.1 ((h4 ⟨0, ht⟩ i (Nat.zero_le _)).trans hi1.le))
  refine ⟨ht, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · have a := h1 j
    have b := h1 ⟨0, ht⟩
    rw [hj] at a; rw [h0] at b
    have := h2 j ⟨0, ht⟩ (by rw [hj, h0, top_same Q a b])
    rw [this]
  · rw [show j = ⟨0, ht⟩ from Fin.ext hj]; exact h0

theorem not_univ {u x : Q.G} (hx : x ∈ PRINTBR.NC Q.cs Q.chi) (h : PRINTBR.coset u (PRINTBR.ncPar Q.cs x) = Set.univ) : x = PRINTBR.coxC Q.chi := by
  have h1 : u * PRINTBR.coxC Q.chi ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs x) := h ▸ Set.mem_univ _
  obtain ⟨y, hy, e⟩ := h1
  have h2 : PRINTBR.fixSp Q.cs x ≤ PRINTBR.fixSp Q.cs (PRINTBR.coxC Q.chi) := by rw [mul_left_cancel e]; exact hy
  have hc : PRINTBR.coxC Q.chi ∈ PRINTBR.NC Q.cs Q.chi := by
    change PRINTBR.reflLen Q.cs _ + PRINTBR.reflLen Q.cs _ = _
    rw [inv_mul_cancel, show PRINTBR.reflLen Q.cs (1 : Q.G) = 0 from Nat.le_zero.1 (S9NC.len_le Q.cs [] (by simp) rfl), add_zero]
  refine nc_inj Q hx hc (le_antisymm h2 ?_)
  rw [HXPRINTBR.fix_c_bot]; exact bot_le

/-- The recursion over the tops for `X = X_K`. -/
theorem sum_tops (h2 : 2 ≤ Module.finrank ℝ (QGFlats.flatOf Q.M (simpleRoot '' K))) (hL : TopList Q (QGFlats.flatOf Q.M (simpleRoot '' K)) t m π)
    [Fintype (S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M (simpleRoot '' K)))] [∀ i, Fintype (IP Q.cs Q.chi (π i) (Inv Q.cs (m i)))] :
    alt (S9Top.chains (S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M (simpleRoot '' K)))) =
      -∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), alt (S9Top.chains (IP Q.cs Q.chi (π i) (Inv Q.cs (m i)))) := by
  obtain ⟨ht, -⟩ := first Q K hL
  obtain ⟨g1, g2, g3, g4⟩ := hL
  have hzne : ∀ i, PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs (π i)) ≠ Set.univ := fun i h => by
    have e := not_univ Q (g1 i).1 h
    have h3 := top_dim Q (g1 i)
    rw [e, HXPRINTBR.fix_c_bot, finrank_bot] at h3
    omega
  let z : Fin t → S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M (simpleRoot '' K)) := fun i =>
    OrderDual.toDual ⟨_, ⟨m i, π i, (g1 i).1, rfl, fun v hv => (top_fix Q (g1 i) v).1 hv⟩, hzne i⟩
  have hz : ∀ i y, y ≤ z i ↔ PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs (π i)) ⊆ (OrderDual.ofDual y).1 := fun i y => Iff.rfl
  -- an element lies below the top of its minimal element
  have below : ∀ u x : Q.G, x ∈ PRINTBR.NC Q.cs Q.chi → (∀ v ∈ PRINTBR.fixSp Q.cs x, ρ Q.cs u v ∈ QGFlats.flatOf Q.M (simpleRoot '' K)) →
      ∀ m' ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs x), (∀ y ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs x), Q.cs.length m' ≤ Q.cs.length y) →
      ∃ i, PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs (π i)) ⊆ PRINTBR.coset u (PRINTBR.ncPar Q.cs x) ∧ Q.cs.length (m i) ≤ Q.cs.length m' := by
    intro u x hx hX m' hm' hmin
    have hc := coset_of_mem Q hm'
    obtain ⟨ξ, h3, h4⟩ := top_ex Q K m' x hx (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := hm'
      rw [S9NC.rho_mul, (S9NC.mf _ _ _).1 (hy hv)]; exact hX v hv) (hc ▸ hmin)
    obtain ⟨i, hi⟩ := g3 m' ξ h3
    exact ⟨i, by rw [hi, hc]; exact h4, (g1 i).2.2 m' (by rw [hi]; exact mem_self Q m' ξ)⟩
  rw [alt_rec z ht fun y => ?_]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    have hIX : ∀ a : IP Q.cs Q.chi (π i) (Inv Q.cs (m i)), ∀ v ∈ PRINTBR.fixSp Q.cs a.1, ρ Q.cs (m i) v ∈ QGFlats.flatOf Q.M (simpleRoot '' K) := fun a v hv =>
      (top_fix Q (g1 i) v).1 (S9NC.fix_anti Q.cs a.2.2.1 hv)
    let f : IP Q.cs Q.chi (π i) (Inv Q.cs (m i)) → S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M (simpleRoot '' K)) := fun a =>
      OrderDual.toDual ⟨PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs a.1), ⟨m i, a.1, a.2.1, rfl, hIX a⟩, fun h => a.2.2.2.2.1 (not_univ Q a.2.1 h)⟩
    have hsub : ∀ x x' : Q.G, PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs x) ⊆ PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs x') ↔ PRINTBR.fixSp Q.cs x' ≤ PRINTBR.fixSp Q.cs x := by
      intro x x'
      constructor
      · intro h
        obtain ⟨y, hy, e⟩ := h ⟨x, self_par Q x, rfl⟩
        rw [mul_left_cancel e]; exact hy
      · rintro h _ ⟨y, hy, rfl⟩; exact ⟨y, h.trans hy, rfl⟩
    have hcb := HXPRINTBR.fix_c_bot (cs := Q.cs) (χ := Q.chi)
    have hord : ∀ a b : IP Q.cs Q.chi (π i) (Inv Q.cs (m i)), a ≤ b ↔ f b ≤ f a := fun a b => by
      change PRINTBR.absOrd Q.cs a.1 b.1 ↔ PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs a.1) ⊆ PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs b.1)
      rw [hsub]
      exact ⟨fun h => S9NC.fix_anti Q.cs h, fun h => HXKPNCFAux.absOrd_of_fixed_le Q.cs hcb a.2.1 b.2.1 h⟩
    refine alt_iso f (fun a b h => le_antisymm ((hord _ _).2 h.ge) ((hord _ _).2 h.le)) (fun a b => by rw [hord a b, hord b a, or_comm]) _ fun y => ?_
    unfold Early
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h3, j, hj, h4⟩
      rw [hz] at h3 h4
      obtain ⟨⟨u, x, hx, hs, hX⟩, hne⟩ := (OrderDual.ofDual y).2
      rw [hs] at h3 h4 hne
      have hc := coset_of_mem Q (h3 (mem_self Q (m i) (π i)))
      rw [hc] at h3 h4 hne
      have hle := (hsub _ _).1 h3
      have hne' : π i ≠ x := fun h => by
        have h5 := top_sub Q (g1 j) (g1 i) (h ▸ h4)
        exact hj.ne (g2 j i h5)
      have hjm := h4 (mem_self Q (m j) (π j))
      have hmne : m j ≠ m i := fun h => by
        have a := g1 j
        rw [h] at a
        exact hj.ne (g2 j i (by rw [h, top_same Q a (g1 i)]))
      obtain ⟨β, hβ, hβ'⟩ := inv_ex Q (m i) (m j) x hjm hmne (g4 j i hj.le)
      refine ⟨⟨x, hx, HXKPNCFAux.absOrd_of_fixed_le Q.cs hcb (g1 i).1 hx hle, hne', fun h => hne ?_, β, hβ, hβ'⟩, ?_⟩
      · rw [h]
        refine Set.eq_univ_of_forall fun w => ⟨(m i)⁻¹ * w, ?_, by group⟩
        change PRINTBR.fixSp Q.cs (PRINTBR.coxC Q.chi) ≤ _
        rw [hcb]; exact bot_le
      · apply OrderDual.ofDual.injective
        exact Subtype.ext (hs.trans hc).symm
    · rintro ⟨a, rfl⟩
      have h3 : PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs (π i)) ⊆ PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs a.1) := (hsub _ _).2 (S9NC.fix_anti Q.cs a.2.2.1)
      refine ⟨Finset.mem_univ _, h3, ?_⟩
      obtain ⟨β, hβ, hβ'⟩ := a.2.2.2.2.2
      obtain ⟨v, hv, hlt⟩ := shorter Q (m i) a.1 β hβ hβ'
      obtain ⟨m', hm', hmin⟩ := Set.exists_min_image (PRINTBR.coset (m i) (PRINTBR.ncPar Q.cs a.1)) Q.cs.length (Set.toFinite _) ⟨v, hv⟩
      obtain ⟨j, hj1, hj2⟩ := below (m i) a.1 a.2.1 (hIX a) m' hm' hmin
      refine ⟨j, ?_, hj1⟩
      by_contra hcon
      have h5 := g4 i j (not_lt.1 hcon)
      have h6 := hmin v hv
      omega
  · obtain ⟨⟨u, x, hx, hs, hX⟩, hne⟩ := (OrderDual.ofDual y).2
    obtain ⟨m', hm', hmin⟩ := Set.exists_min_image (PRINTBR.coset u (PRINTBR.ncPar Q.cs x)) Q.cs.length (Set.toFinite _) ⟨u, mem_self Q u x⟩
    obtain ⟨i, hi, -⟩ := below u x hx hX m' hm' hmin
    exact ⟨i, by rw [hz, hs]; exact hi⟩

end list

theorem alt_shift (Q : CoxFactor) (g : Q.G) (X Y : Submodule ℝ (Q.B →₀ ℝ)) (h : ∀ v, v ∈ X ↔ ρ Q.cs g⁻¹ v ∈ Y)
    [Fintype (S94.Proper Q.cs (PRINTBR.coxC Q.chi) X)] [Fintype (S94.Proper Q.cs (PRINTBR.coxC Q.chi) Y)] :
    alt (S9Top.chains (S94.Proper Q.cs (PRINTBR.coxC Q.chi) X)) = alt (S9Top.chains (S94.Proper Q.cs (PRINTBR.coxC Q.chi) Y)) := by
  have hmem : ∀ (a : Q.G) (X Y : Submodule ℝ (Q.B →₀ ℝ)), (∀ v ∈ X, ρ Q.cs a v ∈ Y) → ∀ s : Set Q.G, s ∈ S94.PFof Q.cs (PRINTBR.coxC Q.chi) X ∧ s ≠ Set.univ →
      {x | a⁻¹ * x ∈ s} ∈ S94.PFof Q.cs (PRINTBR.coxC Q.chi) Y ∧ {x | a⁻¹ * x ∈ s} ≠ Set.univ := by
    rintro a X Y hXY _ ⟨⟨w, x, hx, rfl, hX⟩, hne⟩
    refine ⟨⟨a * w, x, hx, ?_, fun v hv => by rw [S9NC.rho_mul]; exact hXY _ (hX v hv)⟩, fun hu => hne (Set.eq_univ_of_forall fun y => ?_)⟩
    · ext y
      constructor
      · rintro ⟨p, hp, e⟩; exact ⟨p, hp, by rw [mul_assoc, ← e]; group⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by group⟩
    · have h5 := Set.eq_univ_iff_forall.1 hu (a * y)
      rw [Set.mem_ofPred_eq, inv_mul_cancel_left] at h5
      exact h5
  let f : S94.Proper Q.cs (PRINTBR.coxC Q.chi) X → S94.Proper Q.cs (PRINTBR.coxC Q.chi) Y := fun s =>
    OrderDual.toDual ⟨_, hmem g⁻¹ X Y (fun v hv => (h v).1 hv) (OrderDual.ofDual s).1 (OrderDual.ofDual s).2⟩
  have hle : ∀ a b, a ≤ b ↔ f a ≤ f b := fun a b => by
    change (OrderDual.ofDual b).1 ⊆ (OrderDual.ofDual a).1 ↔ {x | (g⁻¹)⁻¹ * x ∈ (OrderDual.ofDual b).1} ⊆ {x | (g⁻¹)⁻¹ * x ∈ (OrderDual.ofDual a).1}
    constructor
    · exact fun h x hx => h hx
    · intro h x hx
      have h1 : g⁻¹ * x ∈ {x | (g⁻¹)⁻¹ * x ∈ (OrderDual.ofDual b).1} := by
        rw [Set.mem_ofPred_eq, inv_inv, mul_inv_cancel_left]; exact hx
      have h2 := h h1
      rw [Set.mem_ofPred_eq, inv_inv, mul_inv_cancel_left] at h2
      exact h2
  have hu : S9Top.chains (S94.Proper Q.cs (PRINTBR.coxC Q.chi) Y) = chIn Finset.univ := rfl
  rw [hu]
  refine alt_iso f (fun a b h => le_antisymm ((hle _ _).2 h.le) ((hle _ _).2 h.ge)) (fun a b => by rw [hle a b, hle b a]) _ fun y => ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
  refine ⟨OrderDual.toDual ⟨_, hmem g Y X (fun v hv => (h _).2 (by rwa [S9NC.rho_inv])) (OrderDual.ofDual y).1 (OrderDual.ofDual y).2⟩, ?_⟩
  apply OrderDual.ofDual.injective
  refine Subtype.ext ?_
  ext x
  change g⁻¹ * ((g⁻¹)⁻¹ * x) ∈ (OrderDual.ofDual y).1 ↔ _
  rw [mul_inv_cancel_left]

theorem unitProof_SPH : UNIT_SPH := by
  intro Q hirr A hA hd
  obtain ⟨g, K, hg⟩ := REM3.flat_transl Q A hA
  have hdim : Module.finrank ℝ (QGFlats.flatOf Q.M A) = Module.finrank ℝ (QGFlats.flatOf Q.M (simpleRoot '' K)) := by
    have hmap : (QGFlats.flatOf Q.M A).map (ρ Q.cs g⁻¹) = QGFlats.flatOf Q.M (simpleRoot '' K) := by
      ext v; rw [Submodule.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hg x).1 hx
      · intro hv; exact ⟨ρ Q.cs g v, (hg _).2 (by rwa [S9NC.rho_inv]), S9NC.rho_inv _ _ _⟩
    rw [← hmap]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rho_inj Q g⁻¹) _))
  refine ⟨g, K, hg, list_ex Q _, fun t m π hL => ⟨(first Q K hL).1, (first Q K hL).2, ?_⟩⟩
  intro _ _
  let _ : Fintype (S94.Proper Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M (simpleRoot '' K))) := Fintype.ofFinite _
  refine ⟨fun i hi => ?_, S9NC.unitProof_S94C Q.B Q.G Q.M Q.cs hirr Q.chi _ (IsConj.refl _) A hA, fun N n hN hn => ?_⟩
  · have hT := hL.1 i
    have h1 := P3S9X.unitProof_COR92X Q.B Q.G Q.M Q.cs hirr Q.chi K (π i) hT.1 (m i) _ rfl (by rw [top_dim Q hT, ← hdim]; exact hd)
      (fun v => by rw [top_fix Q hT, mem_XK]) hT.2.2 fun h => hi.ne' (((first Q K hL).2 i).1 h)
    rw [top_dim Q hT, ← hdim] at h1
    exact h1
  · have h1 := sum_tops Q K (hdim ▸ hd) hL
    rw [← alt_shift Q g _ _ hg] at h1
    obtain ⟨d, hd'⟩ : ∃ d : ℕ, Module.finrank ℝ (QGFlats.flatOf Q.M A) = d + 2 := ⟨_, (Nat.sub_add_cancel hd).symm⟩
    rw [hd'] at hN hn
    rw [show ((d + 2 : ℕ) : ℤ) - 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring] at hN
    obtain ⟨eN⟩ := hN
    rw [alt_wedge (S9NC.chains_cx _) eN] at h1
    have h2 : ∀ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), alt (S9Top.chains (IP Q.cs Q.chi (π i) (Inv Q.cs (m i)))) = (-1) ^ (d + 1) * (n i : ℤ) := by
      intro i hi
      have h3 := hn i (Finset.mem_filter.1 hi).2
      rw [show ((d + 2 : ℕ) : ℤ) - 2 = (d : ℤ) by push_cast; ring] at h3
      obtain ⟨e⟩ := h3
      exact alt_wedge (S9NC.chains_cx _) e
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, pow_succ (-1 : ℤ) (d + 1), mul_neg_one, neg_mul, neg_inj] at h1
    have h4 := mul_left_cancel₀ (pow_ne_zero (d + 1) (by norm_num : (-1 : ℤ) ≠ 0)) h1
    exact_mod_cast h4

end Sph

/-! ## Part 10 -/

section Diag

open UCore

/-! ### Symmetries of the diagrams of the named types -/

/-- `σ` keeps the entries `E`. -/
def Keeps {r : ℕ} (E : Fin r → Fin r → ℕ) (σ : Fin r → Fin r) : Prop := Function.Injective σ ∧ ∀ i j, E (σ i) (σ j) = E i j

theorem fix_step {r : ℕ} {E : Fin r → Fin r → ℕ} {σ : Fin r → Fin r} (h : Keeps E σ) {p j : Fin r} (hp : σ p = p) (hjp : j ≠ p) (hj : E p j ≠ 2)
    (hk : ∀ k, k ≠ p → E p k ≠ 2 → k ≠ j → σ k = k) : σ j = j := by
  by_contra hne
  have h1 : E p (σ j) ≠ 2 := by
    have := h.2 p j; rw [hp] at this; rw [this]; exact hj
  have h2 : σ j ≠ p := fun e => hjp (h.1 (e.trans hp.symm))
  exact hne (h.1 (hk _ h2 h1 hne))

/-- `A_n`, `B_n`, `D_n` on `Fin n`. -/
def eA (n : ℕ) (i j : Fin n) : ℕ := if i.val = j.val then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2

@[inherit_doc eA] def eB (n : ℕ) (i j : Fin n) : ℕ := if i.val = j.val then 1 else
    if i.val + 1 = n ∧ j.val + 2 = n ∨ j.val + 1 = n ∧ i.val + 2 = n then 4 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2

@[inherit_doc eA] def eD (n : ℕ) (i j : Fin n) : ℕ := if i.val = j.val then 1 else
    if (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨ (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then 3 else 2

theorem entA (n : ℕ) : (TypeName.A n).entry = eA n := by
  funext i j
  change (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = _
  unfold eA
  simp only [Fin.ext_iff]

theorem entB (n : ℕ) (hn : 2 ≤ n) : (TypeName.B n).entry = eB n := by
  funext i j
  change (if i = j then 1 else if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2 then 4 else
    if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = _
  have a : ∀ k : ℕ, k = n - 1 ↔ k + 1 = n := fun k => by omega
  have b : ∀ k : ℕ, k = n - 2 ↔ k + 2 = n := fun k => by omega
  unfold eB
  simp only [Fin.ext_iff, a, b]

theorem entD (n : ℕ) : (TypeName.D n).entry = eD n := by
  funext i j
  change (if i = j then 1 else if _ then 3 else 2) = _
  unfold eD
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]
  · rw [ite_eq_right h, ite_eq_right fun e => h (Fin.ext e)]

theorem symA0 (n : ℕ) {σ : Fin n → Fin n} (h : Keeps (eA n) σ) (hn : 0 < n) (h0 : σ ⟨0, hn⟩ = ⟨0, hn⟩) : ∀ i, σ i = i := by
  have key : ∀ k : ℕ, ∀ hk : k < n, σ ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | k
      · exact h0
      · refine fix_step h (ih k (Nat.lt_succ_self k) (by omega)) (by simp [Fin.ext_iff]) (by unfold eA; simp) fun l hl1 hl2 hl3 => ?_
        have : l.val < k + 1 := by
          unfold eA at hl2
          rw [ne_eq, Fin.ext_iff] at hl1 hl3
          dsimp only at hl1 hl2 hl3
          split_ifs at hl2 <;> omega
        exact ih l.val this l.2
  exact fun i => key i.val i.2

theorem symA (n : ℕ) {σ : Fin n → Fin n} (h : Keeps (eA n) σ) : (∀ i, σ i = i) ∨ ∀ i, (σ i).val + i.val + 1 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl fun i => i.elim0
  by_cases h0 : σ ⟨0, hn⟩ = ⟨0, hn⟩
  · exact Or.inl (symA0 n h hn h0)
  · right
    -- the image of an end is an end
    have hadj : ∀ i j : Fin n, i.val + 1 = j.val → (σ i).val + 1 = (σ j).val ∨ (σ j).val + 1 = (σ i).val := by
      intro i j hij
      have h1 := h.2 i j
      unfold eA at h1
      rw [ite_eq_right (by omega : ¬ i.val = j.val), ite_eq_left (Or.inr hij)] at h1
      split_ifs at h1 <;> omega
    have hend : (σ ⟨0, hn⟩).val + 1 = n := by
      by_contra hne
      obtain ⟨s, hs⟩ : ∃ s, s = σ ⟨0, hn⟩ := ⟨_, rfl⟩
      have hs0 : s.val ≠ 0 := fun e => h0 (by rw [← hs]; exact Fin.ext e)
      rw [← hs] at hne
      have hsl := s.2
      -- the two neighbours of `s` are images of neighbours of `0`
      have hsur := Finite.injective_iff_surjective.1 h.1
      have hpre : ∀ j : Fin n, ((σ j).val + 1 = s.val ∨ s.val + 1 = (σ j).val) → j.val = 1 := by
        intro j hj
        have h1 := h.2 ⟨0, hn⟩ j
        rw [← hs] at h1
        have h3 : eA n s (σ j) = 3 := by unfold eA; rw [ite_eq_right (by omega), ite_eq_left hj]
        by_contra hj1
        have h4 : eA n ⟨0, hn⟩ j ≠ 3 := by
          unfold eA
          have h0v : (⟨0, hn⟩ : Fin n).val = 0 := rfl
          rw [h0v]
          by_cases a : 0 = j.val
          · rw [ite_eq_left a]; norm_num
          · rw [ite_eq_right a, ite_eq_right (by omega)]; norm_num
        exact h4 (h1.symm.trans h3)
      obtain ⟨j1, hj1⟩ := hsur ⟨s.val - 1, by omega⟩
      obtain ⟨j2, hj2⟩ := hsur ⟨s.val + 1, by omega⟩
      have k1 := hpre j1 (by rw [hj1]; dsimp only; omega)
      have k2 := hpre j2 (by rw [hj2]; dsimp only; omega)
      have : j1 = j2 := Fin.ext (k1.trans k2.symm)
      rw [this, hj2, Fin.ext_iff] at hj1
      dsimp only at hj1; omega
    have h2 : Keeps (eA n) fun i => Fin.rev (σ i) := by
      refine ⟨fun a b e => h.1 (Fin.rev_injective e), fun i j => ?_⟩
      rw [← h.2 i j]
      unfold eA
      simp only [Fin.val_rev]
      have a := (σ i).2; have b := (σ j).2
      split_ifs <;> omega
    have h3 := symA0 n h2 hn (Fin.ext (by rw [Fin.val_rev]; dsimp only; omega))
    intro i
    have h4 := congrArg Fin.val (h3 i)
    rw [Fin.val_rev] at h4
    have := (σ i).2; have := i.2
    omega

theorem symB (n : ℕ) (hn : 2 ≤ n) {σ : Fin n → Fin n} (h : Keeps (eB n) σ) (c : Fin n → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → (eB n) i j = 2) (hcs : ∀ i, c (σ i) = c i) : ∀ i, σ i = i := by
  obtain ⟨p, hpv⟩ : ∃ p : Fin n, p.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  obtain ⟨q, hqv⟩ : ∃ q : Fin n, q.val = n - 2 := ⟨⟨n - 2, by omega⟩, rfl⟩
  have hpq : p ≠ q := by rw [ne_eq, Fin.ext_iff]; omega
  have hE : (eB n) p q = 4 := by
    unfold eB; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hcpq : c p ≠ c q := fun e => by have := hc p q hpq e; rw [hE] at this; norm_num at this
  have h1 : ((σ p).val + 1 = n ∧ (σ q).val + 2 = n) ∨ ((σ q).val + 1 = n ∧ (σ p).val + 2 = n) := by
    have e := (h.2 p q).trans hE
    unfold eB at e
    split_ifs at e <;> omega
  have hp : σ p = p ∧ σ q = q := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · have : σ p = q := Fin.ext (by omega)
      exact absurd (by rw [← hcs p, this]) hcpq
  have key : ∀ k : ℕ, ∀ i : Fin n, i.val + k + 1 = n → σ i = i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      rcases k with _ | _ | k
      · rw [show i = p from Fin.ext (by omega)]; exact hp.1
      · rw [show i = q from Fin.ext (by omega)]; exact hp.2
      · have hi' : i.val + 1 < n := by omega
        refine fix_step h (p := ⟨i.val + 1, hi'⟩) (ih (k + 1) (by omega) _ (by dsimp only; omega)) (by simp [Fin.ext_iff])
          (by unfold eB; dsimp only; split_ifs <;> omega) fun l hl1 hl2 hl3 => ?_
        have : l.val = i.val + 2 := by
          unfold eB at hl2
          rw [ne_eq, Fin.ext_iff] at hl1 hl3
          dsimp only at hl1 hl2 hl3
          split_ifs at hl2 <;> omega
        exact ih k (by omega) l (by omega)
  exact fun i => key (n - 1 - i.val) i (by have := i.2; omega)

/-- Neighbours in `D_n`. -/
def adD (n p q : ℕ) : Prop := (p + 1 = q ∧ q + 2 ≤ n) ∨ (q + 1 = p ∧ p + 2 ≤ n) ∨ (p + 3 = n ∧ q + 1 = n) ∨ (q + 3 = n ∧ p + 1 = n)

theorem adD_low {n p q : ℕ} (hp : p + 3 < n) (h : adD n p q) : q = p + 1 ∨ q + 1 = p := by unfold adD at h; omega
theorem adD_high {n p q : ℕ} (hp : n < p + 3) (h : adD n p q) : q + 3 = n := by unfold adD at h; omega
theorem adD_mid {n p q : ℕ} (hp : p + 3 = n) (h : adD n p q) : q + 4 = n ∨ q + 2 = n ∨ q + 1 = n := by unfold adD at h; omega

theorem three_nb {p x y z : ℕ} (f1 : x = p + 1 ∨ x + 1 = p) (f2 : y = p + 1 ∨ y + 1 = p) (f3 : z = p + 1 ∨ z + 1 = p) (n1 : x ≠ y) (n2 : x ≠ z) (n3 : y ≠ z) : False := by
  omega

theorem eD_adj {n : ℕ} {i j : Fin n} : eD n i j = 3 ↔ adD n i.val j.val := by
  unfold eD adD
  constructor
  · intro h; split_ifs at h with a b
    · norm_num at h
    · assumption
    · norm_num at h
  · intro h; rw [ite_eq_right (by omega : ¬ i.val = j.val), ite_eq_left h]

theorem symD (n : ℕ) (hn : 5 ≤ n) {σ : Fin n → Fin n} (h : Keeps (eD n) σ) :
    (∀ i : Fin n, i.val + 3 ≤ n → σ i = i) ∧ ((∀ i, σ i = i) ∨ ((σ ⟨n - 2, by omega⟩).val = n - 1 ∧ (σ ⟨n - 1, by omega⟩).val = n - 2)) := by
  have hadj : ∀ i j : Fin n, adD n i.val j.val → adD n (σ i).val (σ j).val := fun i j hij => eD_adj.1 ((h.2 i j).trans (eD_adj.2 hij))
  have hne : ∀ i j : Fin n, i.val ≠ j.val → (σ i).val ≠ (σ j).val := fun i j hij e => hij (congrArg Fin.val (h.1 (Fin.ext e)))
  obtain ⟨b, bv⟩ : ∃ p : Fin n, p.val = n - 3 := ⟨⟨n - 3, by omega⟩, rfl⟩
  obtain ⟨x, xv⟩ : ∃ p : Fin n, p.val = n - 4 := ⟨⟨n - 4, by omega⟩, rfl⟩
  obtain ⟨y, yv⟩ : ∃ p : Fin n, p.val = n - 2 := ⟨⟨n - 2, by omega⟩, rfl⟩
  obtain ⟨z, zv⟩ : ∃ p : Fin n, p.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  obtain ⟨u, uv⟩ : ∃ p : Fin n, p.val = n - 5 := ⟨⟨n - 5, by omega⟩, rfl⟩
  have e1 := hadj b x (by unfold adD; omega)
  have e2 := hadj b y (by unfold adD; omega)
  have e3 := hadj b z (by unfold adD; omega)
  have e4 := hadj x u (by unfold adD; omega)
  have n1 := hne x y (by omega)
  have n2 := hne x z (by omega)
  have n3 := hne y z (by omega)
  have n4 := hne u b (by omega)
  have hb : (σ b).val + 3 = n := by
    by_contra hp
    rcases Nat.lt_or_gt_of_ne hp with hp | hp
    · exact three_nb (adD_low hp e1) (adD_low hp e2) (adD_low hp e3) n1 n2 n3
    · have f1 := adD_high hp e1; have f2 := adD_high hp e2
      omega
  have hx : (σ x).val + 4 = n := by
    rcases adD_mid hb e1 with f1 | f1 | f1
    · exact f1
    · have := adD_high (by omega) e4; omega
    · have := adD_high (by omega) e4; omega
  have hb' : σ b = b := Fin.ext (by omega)
  have hx' : σ x = x := Fin.ext (by omega)
  have hy : (σ y).val + 2 = n ∨ (σ y).val + 1 = n := by
    rcases adD_mid hb e2 with f1 | f1
    · omega
    · exact f1
  have hz : (σ z).val + 2 = n ∨ (σ z).val + 1 = n := by
    rcases adD_mid hb e3 with f1 | f1
    · omega
    · exact f1
  have key : ∀ k : ℕ, ∀ i : Fin n, i.val + k + 3 = n → σ i = i := by
    clear hy hz
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      rcases k with _ | _ | k
      · rw [show i = b from Fin.ext (by omega)]; exact hb'
      · rw [show i = x from Fin.ext (by omega)]; exact hx'
      · obtain ⟨p, hp⟩ : ∃ p : Fin n, p.val = i.val + 1 := ⟨⟨i.val + 1, by omega⟩, rfl⟩
        have hpi : eD n p i = 3 := eD_adj.2 (by unfold adD; omega)
        refine fix_step h (p := p) (ih (k + 1) (by omega) _ (by omega)) (by rw [ne_eq, Fin.ext_iff]; omega) (by rw [hpi]; norm_num) fun l hl1 hl2 hl3 => ?_
        rw [ne_eq, Fin.ext_iff] at hl1 hl3
        have h3 : adD n p.val l.val := eD_adj.1 (by unfold eD at hl2 ⊢; split_ifs at hl2 ⊢ <;> first | rfl | exact absurd rfl hl2 | omega)
        have := adD_low (by omega) h3
        exact ih k (by omega) l (by omega)
  have hlow : ∀ i : Fin n, i.val + 3 ≤ n → σ i = i := fun i hi => key (n - 3 - i.val) i (by omega)
  refine ⟨hlow, ?_⟩
  rcases hy with hy | hy
  · left
    intro i
    by_cases hi : i.val + 3 ≤ n
    · exact hlow i hi
    · have := i.2
      by_cases hi2 : i.val + 2 = n
      · rw [show i = y from Fin.ext (by omega)]; exact Fin.ext (by omega)
      · rw [show i = z from Fin.ext (by omega)]; exact Fin.ext (by omega)
  · right
    rw [show (⟨n - 2, by omega⟩ : Fin n) = y from Fin.ext yv.symm, show (⟨n - 1, by omega⟩ : Fin n) = z from Fin.ext zv.symm]
    omega

theorem symD4 : ∀ σ : Equiv.Perm (Fin 4), σ * σ = 1 → (∀ i j, dEntry 4 (σ i) (σ j) = dEntry 4 i j) → σ = 1 ∨ Equiv.Perm.sign σ = -1 := by
  decide

def e6 (i j : Fin 6) : ℕ := if i = j then 1 else if (i, j) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5)] ∨ (j, i) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5)] then 3 else 2

theorem entE6 : (TypeName.E6).entry = e6 := by
  funext i j
  change CoxeterMatrix.E₆.M i j = _
  fin_cases i <;> fin_cases j <;> rfl

def e7 (i j : Fin 7) : ℕ := if i = j then 1 else if (i, j) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6)] ∨ (j, i) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6)] then 3 else 2

theorem entE7 : (TypeName.E7).entry = e7 := by
  funext i j
  change CoxeterMatrix.E₇.M i j = _
  fin_cases i <;> fin_cases j <;> rfl

def e8 (i j : Fin 8) : ℕ := if i = j then 1 else if (i, j) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] ∨ (j, i) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] then 3 else 2

theorem entE8 : (TypeName.E8).entry = e8 := by
  funext i j
  change CoxeterMatrix.E₈.M i j = _
  fin_cases i <;> fin_cases j <;> rfl

def f4 (i j : Fin 4) : ℕ := if i = j then 1 else if (i, j) = (1, 2) ∨ (j, i) = (1, 2) then 4 else if (i, j) ∈ [(0, 1), (2, 3)] ∨ (j, i) ∈ [(0, 1), (2, 3)] then 3 else 2

theorem entF4 : (TypeName.F4).entry = f4 := by
  funext i j
  change CoxeterMatrix.F₄.M i j = _
  fin_cases i <;> fin_cases j <;> rfl

def h3 (i j : Fin 3) : ℕ := if i = j then 1 else if (i, j) = (1, 2) ∨ (j, i) = (1, 2) then 5 else if (i, j) ∈ [(0, 1)] ∨ (j, i) ∈ [(0, 1)] then 3 else 2

theorem entH3 : (TypeName.H3).entry = h3 := by
  funext i j
  change CoxeterMatrix.H₃.M i j = _
  fin_cases i <;> fin_cases j <;> rfl

def h4 (i j : Fin 4) : ℕ := if i = j then 1 else if (i, j) = (2, 3) ∨ (j, i) = (2, 3) then 5 else if (i, j) ∈ [(0, 1), (1, 2)] ∨ (j, i) ∈ [(0, 1), (1, 2)] then 3 else 2

theorem entH4 : (TypeName.H4).entry = h4 := by
  funext i j
  change CoxeterMatrix.H₄.M i j = _
  fin_cases i <;> fin_cases j <;> rfl

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
theorem decE6 : ∀ a3 a2 : Fin 6, e6 a3 a2 = 3 → ∀ a4, e6 a3 a4 = 3 → a2 ≠ a4 → ∀ a1, e6 a3 a1 = 3 → a1 ≠ a2 → a1 ≠ a4 →
    ∀ a0, e6 a2 a0 = 3 → a0 ≠ a3 → ∀ a5, e6 a4 a5 = 3 → a5 ≠ a3 →
    a3 = 3 ∧ a1 = 1 ∧ ((a2 = 2 ∧ a4 = 4 ∧ a0 = 0 ∧ a5 = 5) ∨ (a2 = 4 ∧ a4 = 2 ∧ a0 = 5 ∧ a5 = 0)) := by
  decide

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
theorem decE7 : ∀ a3 a2 : Fin 7, e7 a3 a2 = 3 → ∀ a4, e7 a3 a4 = 3 → a2 ≠ a4 → ∀ a1, e7 a3 a1 = 3 → a1 ≠ a2 → a1 ≠ a4 →
    ∀ a0, e7 a2 a0 = 3 → a0 ≠ a3 → ∀ a5, e7 a4 a5 = 3 → a5 ≠ a3 →
    a3 = 3 ∧ a1 = 1 ∧ ((a2 = 2 ∧ a4 = 4 ∧ a0 = 0 ∧ a5 = 5) ∨ (a2 = 4 ∧ a4 = 2 ∧ a0 = 5 ∧ a5 = 0)) := by
  decide

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
theorem decE8 : ∀ a3 a2 : Fin 8, e8 a3 a2 = 3 → ∀ a4, e8 a3 a4 = 3 → a2 ≠ a4 → ∀ a1, e8 a3 a1 = 3 → a1 ≠ a2 → a1 ≠ a4 →
    ∀ a0, e8 a2 a0 = 3 → a0 ≠ a3 → ∀ a5, e8 a4 a5 = 3 → a5 ≠ a3 →
    a3 = 3 ∧ a1 = 1 ∧ ((a2 = 2 ∧ a4 = 4 ∧ a0 = 0 ∧ a5 = 5) ∨ (a2 = 4 ∧ a4 = 2 ∧ a0 = 5 ∧ a5 = 0)) := by
  decide

theorem decE7' : (∀ a : Fin 7, e7 0 a = 3 → a = 2) ∧ ∀ a : Fin 7, e7 5 a = 3 → a ≠ 4 → a = 6 := by decide

theorem decE8' : (∀ a : Fin 8, e8 0 a = 3 → a = 2) ∧ (∀ a : Fin 8, e8 5 a = 3 → a ≠ 4 → a = 6) ∧ ∀ a : Fin 8, e8 6 a = 3 → a ≠ 5 → a = 7 := by decide

theorem decF4 : (∀ a1 a2 : Fin 4, f4 a1 a2 = 4 → (a1 = 1 ∧ a2 = 2) ∨ (a1 = 2 ∧ a2 = 1)) ∧
    (∀ a : Fin 4, f4 1 a = 3 → a = 0) ∧ ∀ a : Fin 4, f4 2 a = 3 → a = 3 := by decide

theorem decH3 : (∀ a1 a2 : Fin 3, h3 a1 a2 = 5 → (a1 = 1 ∧ a2 = 2) ∨ (a1 = 2 ∧ a2 = 1)) ∧ ∀ a : Fin 3, h3 1 a = 3 → a = 0 := by decide

theorem decH4 : (∀ a1 a2 : Fin 4, h4 a1 a2 = 5 → (a1 = 2 ∧ a2 = 3) ∨ (a1 = 3 ∧ a2 = 2)) ∧
    (∀ a : Fin 4, h4 2 a = 3 → a = 1) ∧ ∀ a : Fin 4, h4 1 a = 3 → a ≠ 2 → a = 0 := by decide

/-- The symmetries of the diagram of a named type that keep a colouring. -/
theorem symAll (T : TypeName) (hT : T.Valid) (σ : Fin T.rank → Fin T.rank) (h : Keeps T.entry σ) (c : Fin T.rank → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → T.entry i j = 2) (hcs : ∀ i, c (σ i) = c i) :
    (∀ i, σ i = i) ∨ (∃ m, 2 ≤ m ∧ T = .A (2 * m - 1)) ∨ (∃ n, T = .D n) ∨ T = .E6 := by
  cases T with
  | A n =>
    rw [entA] at h hc
    rcases symA n h with h1 | h1
    · exact Or.inl h1
    · have hc' : ∀ i j : Fin n, i ≠ j → c i = c j → eA n i j = 2 := hc
      have hcs' : ∀ i : Fin n, c (σ i) = c i := hcs
      have h1' : ∀ i : Fin n, (σ i).val + i.val + 1 = n := h1
      have hT' : 1 ≤ n := hT
      clear h hc hcs h1 hT
      let c' : Fin n → Bool := c
      have hcs2 : ∀ i j : Fin n, i.val + j.val + 1 = n → c' j = c' i := fun i j hij => by
        have a := hcs' i
        rwa [show σ i = j from Fin.ext (by have := h1' i; omega)] at a
      have hadj : ∀ i j : Fin n, i.val + 1 = j.val → c' i ≠ c' j := fun i j hij e => by
        have a := hc' i j (by rw [ne_eq, Fin.ext_iff]; omega) e
        unfold eA at a
        rw [ite_eq_right (by omega), ite_eq_left (Or.inr hij)] at a
        norm_num at a
      have halt : ∀ k : ℕ, ∀ hk : k < n, c' ⟨k, hk⟩ = (c' ⟨0, hT'⟩ ^^ decide (k % 2 = 1)) := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          have a := hadj ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
          rw [ih (by omega)] at a
          have b : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
            rcases Nat.mod_two_eq_zero_or_one k with e | e
            · rw [e, show (k + 1) % 2 = 1 by omega]; rfl
            · rw [e, show (k + 1) % 2 = 0 by omega]; rfl
          rw [b]
          revert a
          cases c' ⟨k + 1, hk⟩ <;> cases c' ⟨0, hT'⟩ <;> cases decide (k % 2 = 1) <;> simp
      have hodd : n % 2 = 1 := by
        have a := hcs2 ⟨0, hT'⟩ ⟨n - 1, by omega⟩ (by dsimp only; omega)
        rw [halt (n - 1) (by omega)] at a
        by_contra hne
        rw [show (n - 1) % 2 = 1 by omega] at a
        revert a
        cases c' ⟨0, hT'⟩ <;> simp
      by_cases hn : n = 1
      · left
        intro i
        have a := h1' i
        have b := (show Fin n from i).2
        exact Fin.ext (by change (σ i).val = i.val; omega)
      · right; left
        exact ⟨(n + 1) / 2, by omega, by congr 1; omega⟩
  | B n =>
    rw [entB n hT] at h hc
    exact Or.inl (symB n hT h c hc hcs)
  | D n => exact Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))
  | I2 k =>
    left
    have h01 : c (0 : Fin 2) ≠ c (1 : Fin 2) := fun e => by
      have a : i2Entry k 0 1 = 2 := hc (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide) e
      have b : i2Entry k 0 1 = k := rfl
      have : 3 ≤ k := hT
      omega
    have key : ∀ i j : Fin 2, c i = c j → i = j := by
      intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e h01 | exact absurd e.symm h01
    exact fun i => key _ _ (hcs i)
  | E6 => exact Or.inr (Or.inr (Or.inr rfl))
  | E7 =>
    left
    rw [entE7] at h
    have hs : ∀ i j : Fin 7, e7 i j = 3 → e7 (σ i) (σ j) = 3 := fun i j e => (h.2 i j).trans e
    have hn : ∀ i j : Fin 7, i ≠ j → σ i ≠ σ j := fun i j hij e => hij (h.1 e)
    obtain ⟨a3, a1, hh⟩ := decE7 _ _ (hs 3 2 rfl) _ (hs 3 4 rfl) (hn _ _ (by decide)) _ (hs 3 1 rfl) (hn _ _ (by decide)) (hn _ _ (by decide)) _ (hs 2 0 rfl) (hn _ _ (by decide)) _
      (hs 4 5 rfl) (hn _ _ (by decide))
    rcases hh with ⟨a2, a4, a0, a5⟩ | ⟨a2, a4, a0, a5⟩
    · have a6 := decE7'.2 _ (a5 ▸ hs 5 6 rfl) (a4 ▸ hn 6 4 (by decide))
      intro i
      fin_cases i
      exacts [a0, a1, a2, a3, a4, a5, a6]
    · exact absurd (decE7'.1 _ (a5 ▸ hs 5 6 rfl)) (a4 ▸ hn 6 4 (by decide))
  | E8 =>
    left
    rw [entE8] at h
    have hs : ∀ i j : Fin 8, e8 i j = 3 → e8 (σ i) (σ j) = 3 := fun i j e => (h.2 i j).trans e
    have hn : ∀ i j : Fin 8, i ≠ j → σ i ≠ σ j := fun i j hij e => hij (h.1 e)
    obtain ⟨a3, a1, hh⟩ := decE8 _ _ (hs 3 2 rfl) _ (hs 3 4 rfl) (hn _ _ (by decide)) _ (hs 3 1 rfl) (hn _ _ (by decide)) (hn _ _ (by decide)) _ (hs 2 0 rfl) (hn _ _ (by decide)) _
      (hs 4 5 rfl) (hn _ _ (by decide))
    rcases hh with ⟨a2, a4, a0, a5⟩ | ⟨a2, a4, a0, a5⟩
    · have a6 := decE8'.2.1 _ (a5 ▸ hs 5 6 rfl) (a4 ▸ hn 6 4 (by decide))
      have a7 := decE8'.2.2 _ (a6 ▸ hs 6 7 rfl) (a5 ▸ hn 7 5 (by decide))
      intro i
      fin_cases i
      exacts [a0, a1, a2, a3, a4, a5, a6, a7]
    · exact absurd (decE8'.1 _ (a5 ▸ hs 5 6 rfl)) (a4 ▸ hn 6 4 (by decide))
  | F4 =>
    left
    rw [entF4] at h hc
    have hs : ∀ i j : Fin 4, True → f4 (σ i) (σ j) = f4 i j := fun i j _ => h.2 i j
    have h12 : c (1 : Fin 4) ≠ c (2 : Fin 4) := fun e => absurd (hc (1 : Fin 4) (2 : Fin 4) (show (1 : Fin 4) ≠ 2 by decide) e) (by decide)
    rcases decF4.1 _ _ ((hs 1 2 trivial).trans rfl) with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have a0 := decF4.2.1 _ (a1 ▸ (hs 1 0 trivial).trans rfl)
      have a3 := decF4.2.2 _ (a2 ▸ (hs 2 3 trivial).trans rfl)
      intro i
      fin_cases i
      exacts [a0, a1, a2, a3]
    · exact absurd (by rw [← a1]; exact (hcs (1 : Fin 4)).symm) h12
  | H3 =>
    left
    rw [entH3] at h hc
    have hs : ∀ i j : Fin 3, h3 (σ i) (σ j) = h3 i j := fun i j => h.2 i j
    have h12 : c (1 : Fin 3) ≠ c (2 : Fin 3) := fun e => absurd (hc (1 : Fin 3) (2 : Fin 3) (show (1 : Fin 3) ≠ 2 by decide) e) (by decide)
    rcases decH3.1 _ _ ((hs 1 2).trans rfl) with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have a0 := decH3.2 _ (a1 ▸ (hs 1 0).trans rfl)
      intro i
      fin_cases i
      exacts [a0, a1, a2]
    · exact absurd (by rw [← a1]; exact (hcs (1 : Fin 3)).symm) h12
  | H4 =>
    left
    rw [entH4] at h hc
    have hs : ∀ i j : Fin 4, h4 (σ i) (σ j) = h4 i j := fun i j => h.2 i j
    have h12 : c (2 : Fin 4) ≠ c (3 : Fin 4) := fun e => absurd (hc (2 : Fin 4) (3 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide) e) (by decide)
    rcases decH4.1 _ _ ((hs 2 3).trans rfl) with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have b1 := decH4.2.1 _ (a1 ▸ (hs 2 1).trans rfl)
      have b0 := decH4.2.2 _ (b1 ▸ (hs 1 0).trans rfl) (fun e => absurd (h.1 (e.trans a1.symm)) (show (0 : Fin 4) ≠ 2 by decide))
      intro i
      fin_cases i
      exacts [b0, b1, a1, a2]
    · exact absurd (by rw [← a1]; exact (hcs (2 : Fin 4)).symm) h12

end Diag

/-! ## Part 11 -/

section Fold

open UCore F16 F18
open scoped Classical
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The Coxeter matrix `M` has the named type `T`, after a numbering of the nodes. -/
def IsType {B : Type} (M : CoxeterMatrix B) (T : TypeName) : Prop := ∃ e : B ≃ Fin T.rank, HasEntries T (CoxeterMatrix.reindex e M)

/-- `W^θ`, with the reflections of the `β_O` on `Fix(θ)` as its simple reflections, is a Coxeter group of the named type `T`. -/
def FoldType (Q : CoxFactor) (T : TypeName) : Prop :=
  ∃ (M' : CoxeterMatrix (P3FO.Orb Q)) (cs' : CoxeterSystem M' (P3FO.Wth Q)),
    (∀ O, ∀ x ∈ P3FO.FixT Q, CoxeterSystem.geometricRepresentation Q.cs (cs'.simple O : Q.G) x = x - P3FO.ip Q (P3FO.beta Q O) x • P3FO.beta Q O) ∧ IsType M' T

/-- The types of the irreducible groups with even `h` and `w₀ ≠ -1`, and the types of `W^θ`. -/
def UNIT_TYP : Prop :=
  (∀ Q : CoxFactor, (Even Q.chi.order ∧ ∃ x, CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x ≠ -x) ↔
    ((∃ m, 2 ≤ m ∧ (IsType Q.M (.A (2 * m - 1)) ∨ IsType Q.M (.D (2 * m + 1)))) ∨ IsType Q.M .E6)) ∧
  (∀ (Q : CoxFactor) (m : ℕ), 2 ≤ m → (IsType Q.M (.A (2 * m - 1)) → FoldType Q (.B m)) ∧ (IsType Q.M (.D (2 * m + 1)) → FoldType Q (.B (2 * m)))) ∧
  ∀ Q : CoxFactor, (IsType Q.M (.A 3) → FoldType Q (.B 2)) ∧ (IsType Q.M (.A 5) → FoldType Q (.B 3)) ∧ (IsType Q.M (.A 7) → FoldType Q (.B 4)) ∧
    (IsType Q.M (.D 5) → FoldType Q (.B 4)) ∧ (IsType Q.M (.D 7) → FoldType Q (.B 6)) ∧ (IsType Q.M .E6 → FoldType Q .F4)

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

/-- The opposition on the nodes. -/
noncomputable def dl (Q : CoxFactor) : Equiv.Perm Q.B := HXRF.U01Aux.oppPerm Q

theorem dl_dl (Q : CoxFactor) (i : Q.B) : dl Q (dl Q i) = i := (F51.Iota.opp_spec Q.cs).1 i
theorem dl_M (Q : CoxFactor) (i j : Q.B) : Q.M (dl Q i) (dl Q j) = Q.M i j := (F51.Iota.opp_spec Q.cs).2.1 i j
theorem dl_even (Q : CoxFactor) : Even Q.chi.order ↔ ∀ i, Q.chi.colour (dl Q i) = Q.chi.colour i := (F51.Iota.opp_colour Q.cs Q.irr Q.chi).1
theorem dl_odd (Q : CoxFactor) (h : ¬ Even Q.chi.order) (i : Q.B) : dl Q i ≠ i := fun e => by
  have := (F51.Iota.opp_colour Q.cs Q.irr Q.chi).2 (Nat.not_even_iff_odd.1 h) i
  change Q.chi.colour (dl Q i) = _ at this
  rw [e] at this
  cases h : Q.chi.colour i <;> simp [h] at this

theorem dl_neg (Q : CoxFactor) (x : Q.B →₀ ℝ) : ρ Q.cs (longest Q.cs Set.univ) (Finsupp.mapDomain (dl Q) x) = -x := LFOLD.opp_neg Q x

theorem root_inj {B : Type} {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := (Finsupp.single_left_injective one_ne_zero) h

theorem minus_iff (Q : CoxFactor) : (∀ x, ρ Q.cs (longest Q.cs Set.univ) x = -x) ↔ ∀ i, dl Q i = i := by
  constructor
  · intro h i
    have h1 := dl_neg Q (simpleRoot i)
    rw [h, neg_inj] at h1
    have h2 : Finsupp.mapDomain (dl Q) (simpleRoot i : Q.B →₀ ℝ) = simpleRoot (dl Q i) := Finsupp.mapDomain_single
    exact root_inj (h2.symm.trans h1)
  · intro h x
    have h1 := dl_neg Q x
    have h2 : Finsupp.mapDomain (dl Q) x = x := by
      rw [show (dl Q : Q.B → Q.B) = id from funext h]; exact Finsupp.mapDomain_id
    rwa [h2] at h1

theorem type_ent {B : Type} {M : CoxeterMatrix B} {T : TypeName} {e : B ≃ Fin T.rank} (h : HasEntries T (CoxeterMatrix.reindex e M)) (i j : B) :
    T.entry (e i) (e j) = M i j := by
  have := h (e i) (e j)
  rw [← this]
  change M (e.symm (e i)) (e.symm (e j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The opposition on the numbers of the nodes. -/
noncomputable def sg (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank) (k : Fin T.rank) : Fin T.rank := e (dl Q (e.symm k))

theorem sg_e (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank) (i : Q.B) : sg Q e (e i) = e (dl Q i) := by unfold sg; rw [Equiv.symm_apply_apply]

theorem sg_keeps (Q : CoxFactor) {T : TypeName} {e : Q.B ≃ Fin T.rank} (h : HasEntries T (CoxeterMatrix.reindex e Q.M)) : Keeps T.entry (sg Q e) := by
  refine ⟨fun a b hab => e.symm.injective ((dl Q).injective (e.injective hab)), fun i j => ?_⟩
  unfold sg
  rw [type_ent h, dl_M, ← type_ent h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The determinant of `w₀`, for even `h` and even rank, is `1`; so the opposition is an even permutation. -/
theorem sign_one (Q : CoxFactor) (h : Even Q.chi.order) (hr : Even (Fintype.card Q.B)) : Equiv.Perm.sign (dl Q) = 1 := by
  have h1 : LinearMap.det (ρ Q.cs (longest Q.cs Set.univ)) = 1 := by
    have h2 : longest Q.cs Set.univ = PRINTBR.coxC Q.chi ^ (Q.chi.order / 2) := (F20.path_COR Q.cs Q.irr (F20.Glue.ofF16 Q.chi)).1 h
    rw [h2, map_pow, map_pow, HXP4RMKAux.det_reflLen, S9NC.len_c, hr.neg_one_pow, one_pow]
  have h2 : (ρ Q.cs (longest Q.cs Set.univ)) ∘ₗ (Finsupp.lmapDomain ℝ ℝ (dl Q)) = (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, dl_neg]; simp
  have h3 := congrArg LinearMap.det h2
  rw [LinearMap.det_comp, h1, one_mul, LinearMap.det_smul, LinearMap.det_id, mul_one] at h3
  have h4 : Module.finrank ℝ (Q.B →₀ ℝ) = Fintype.card Q.B := Module.finrank_finsupp_self ℝ
  rw [h4, hr.neg_one_pow] at h3
  have h5 : LinearMap.det (Finsupp.lmapDomain ℝ ℝ (dl Q)) = ((Equiv.Perm.sign (dl Q) : ℤ) : ℝ) := by
    let b : Module.Basis Q.B ℝ (Q.B →₀ ℝ) := Finsupp.basisSingleOne
    rw [← LinearMap.det_toMatrix b, ← Matrix.det_permutation]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (Finsupp.mapDomain (dl Q) (b j)) i = _
    rw [show b j = Finsupp.single j (1 : ℝ) by simp [b], Finsupp.mapDomain_single, Finsupp.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    by_cases hh : dl Q j = i
    · rw [ite_eq_left hh, ite_eq_left (by rw [← hh, dl_dl])]
    · rw [ite_eq_right hh, ite_eq_right fun e => hh (by rw [← e, dl_dl])]
  rw [h5] at h3
  have h6 : (Equiv.Perm.sign (dl Q) : ℤ) = 1 := by exact_mod_cast h3
  exact Units.ext h6

/-- In type `D_n` an opposition other than the identity is an odd permutation. -/
theorem sign_D (Q : CoxFactor) (n : ℕ) (hn : 4 ≤ n) {e : Q.B ≃ Fin (TypeName.D n).rank} (h : HasEntries (.D n) (CoxeterMatrix.reindex e Q.M)) (hne : ¬ ∀ i, dl Q i = i) :
    Equiv.Perm.sign (dl Q) = -1 := by
  have hk := sg_keeps Q h
  have e' : Q.B ≃ Fin n := e
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl : n = 4 := by omega
    let τ : Equiv.Perm (Fin 4) := (Equiv.permCongr e) (dl Q)
    have hτ : ∀ k : Fin 4, τ k = sg Q e k := fun k => rfl
    rcases symD4 τ (Equiv.ext fun k => by
        rw [Equiv.Perm.mul_apply, hτ, hτ]; unfold sg; rw [Equiv.symm_apply_apply, dl_dl]; exact e.apply_symm_apply k)
      (fun i j => hk.2 i j) with h1 | h1
    · exact absurd (fun i => e.injective ((sg_e Q e i).symm.trans (Equiv.congr_fun h1 (e i)))) hne
    · rw [← h1]; exact (Equiv.Perm.sign_permCongr e (dl Q)).symm
  · have hk' : Keeps (eD n) (sg Q e) := by have := hk; rw [entD] at this; exact this
    obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := symD n h5 hk'
    · exact absurd (fun i => e.injective ((sg_e Q e i).symm.trans (h2 (e i)))) hne
    · let a : Fin n := ⟨n - 2, by omega⟩
      let b : Fin n := ⟨n - 1, by omega⟩
      have hab : e.symm a ≠ e.symm b := fun he => by
        have := congrArg Fin.val (e.symm.injective he : a = b)
        change n - 2 = n - 1 at this; omega
      have : dl Q = Equiv.swap (e.symm a) (e.symm b) := by
        refine Equiv.ext fun i => ?_
        have hi := sg_e Q e i
        by_cases ha : i = e.symm a
        · rw [ha, Equiv.swap_apply_left]
          exact (Equiv.eq_symm_apply e).2 (Fin.ext h2)
        · by_cases hb : i = e.symm b
          · rw [hb, Equiv.swap_apply_right]
            exact (Equiv.eq_symm_apply e).2 (Fin.ext h3)
          · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
            apply e.injective
            rw [← hi]
            refine h1 (e i) ?_
            have c1 : (e i).val ≠ n - 2 := fun c => ha ((Equiv.eq_symm_apply e).2 (Fin.ext c))
            have c2 : (e i).val ≠ n - 1 := fun c => hb ((Equiv.eq_symm_apply e).2 (Fin.ext c))
            have c3 : (e i).val < n := (e i).2
            omega
      rw [this]; exact Equiv.Perm.sign_swap hab

theorem card_type {B : Type} [Fintype B] {T : TypeName} (e : B ≃ Fin T.rank) : Fintype.card B = T.rank := (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem list_fwd (Q : CoxFactor) (h : Even Q.chi.order) (hne : ¬ ∀ i, dl Q i = i) :
    (∃ m, 2 ≤ m ∧ (IsType Q.M (.A (2 * m - 1)) ∨ IsType Q.M (.D (2 * m + 1)))) ∨ IsType Q.M .E6 := by
  obtain ⟨T, e, hT, hE⟩ := CLASSNC.unitProof_CLASSNC Q.B Q.G Q.M Q.cs Q.irr
  rcases symAll T hT (sg Q e) (sg_keeps Q hE) (fun k => Q.chi.colour (e.symm k)) (fun i j hij hc => by
      have h1 := type_ent hE (e.symm i) (e.symm j)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      rw [h1]
      exact F16.Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi (fun e' => hij (e.symm.injective e')) hc) (fun i => by
      unfold sg; rw [Equiv.symm_apply_apply]; exact (dl_even Q).1 h _) with h1 | ⟨m, hm, rfl⟩ | ⟨n, rfl⟩ | rfl
  · exact absurd (fun i => e.injective ((sg_e Q e i).symm.trans (h1 (e i)))) hne
  · exact Or.inl ⟨m, hm, Or.inl ⟨e, hE⟩⟩
  · have hT' : 4 ≤ n := hT
    left
    rcases Nat.even_or_odd n with hn | ⟨m, hm⟩
    · have h1 := sign_one Q h (by rw [card_type e]; exact hn)
      rw [sign_D Q n hT' hE hne] at h1
      exact absurd h1 (by decide)
    · exact ⟨m, by omega, Or.inr ⟨by rw [← hm]; exact e, by subst hm; exact hE⟩⟩
  · exact Or.inr ⟨e, hE⟩

end Fold

/-! ## Part 12 -/

section Back

open UCore F16 F18
open scoped Classical
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

/-! ### `w₀ ≠ -1` by the root lattice -/

/-- The value of `2 (α_i, α_j)` of the form with `(α_i, α_i) = 1`, for an entry at most `3`. -/
def cE (k : ℕ) : ℤ := if k = 1 then 2 else if k = 3 then -1 else 0

theorem form_cE {B : Type} {M : CoxeterMatrix B} (i j : B) (h : M i j = 1 ∨ M i j = 2 ∨ M i j = 3) : 2 * Bf M (simpleRoot i) (simpleRoot j) = (cE (M i j) : ℝ) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  rcases h with h | h | h <;> rw [h] <;> unfold cE
  · norm_num
  · norm_num
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; norm_num

/-- If the entries are at most `3` and `x` pairs with the simple roots in integers, then `w₀ = -1` makes `2x` an integer vector. -/
theorem lattice (Q : CoxFactor) (hM : ∀ i j, Q.M i j = 1 ∨ Q.M i j = 2 ∨ Q.M i j = 3) (x : Q.B →₀ ℝ)
    (hx : ∀ i, ∃ z : ℤ, 2 * Bf Q.M (simpleRoot i) x = z) (hm : ∀ y, ρ Q.cs (longest Q.cs Set.univ) y = -y) (i : Q.B) : ∃ z : ℤ, 2 * x i = z := by
  have hexp : ∀ v : Q.B →₀ ℝ, v = ∑ j, v j • simpleRoot j := fun v => by
    ext l
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single l]
    · simp [simpleRoot]
    · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
    · simp
  have hint : ∀ v : Q.B →₀ ℝ, (∀ j, ∃ z : ℤ, v j = z) → ∀ i, ∃ z : ℤ, 2 * Bf Q.M (simpleRoot i) v = z := by
    intro v hv i
    choose z hz using hv
    refine ⟨∑ j, z j * cE (Q.M i j), ?_⟩
    conv_lhs => rw [hexp v]
    rw [map_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hz, ← form_cE i j (hM i j)]; ring
  have key : ∀ w : Q.G, ∀ j, ∃ z : ℤ, (ρ Q.cs w x - x) j = z := by
    intro w
    induction w using Q.cs.simple_induction_left with
    | one => intro j; exact ⟨0, by rw [S9NC.rho_one]; simp⟩
    | mul_simple_left w i ih =>
      intro j
      obtain ⟨a, ha⟩ := ih j
      obtain ⟨b, hb⟩ := hx i
      obtain ⟨c, hc⟩ := hint _ ih i
      rw [map_sub, mul_sub, hb] at hc
      have h1 : 2 * Bf Q.M (simpleRoot i) (ρ Q.cs w x) = ((b + c : ℤ) : ℝ) := by push_cast; linarith
      rw [Finsupp.sub_apply] at ha
      rw [S9NC.rho_mul, S9NC.simple_apply, h1, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply]
      by_cases hij : i = j
      · subst hij
        refine ⟨a - (b + c), ?_⟩
        simp only [simpleRoot, Finsupp.single_eq_same, smul_eq_mul]; push_cast; linarith
      · refine ⟨a, ?_⟩
        rw [simpleRoot, Finsupp.single_eq_of_ne (Ne.symm hij), smul_zero, sub_zero]; exact ha
  obtain ⟨z, hz⟩ := key (longest Q.cs Set.univ) i
  rw [hm, Finsupp.sub_apply, Finsupp.neg_apply] at hz
  exact ⟨-z, by push_cast; linarith⟩

/-- The same with the coordinates on the numbers of the nodes. -/
theorem lattice' (Q : CoxFactor) {T : TypeName} {e : Q.B ≃ Fin T.rank} (h : HasEntries T (CoxeterMatrix.reindex e Q.M))
    (hM : ∀ i j, T.entry i j = 1 ∨ T.entry i j = 2 ∨ T.entry i j = 3) (f : Fin T.rank → ℝ)
    (hf : ∀ i, ∃ z : ℤ, ∑ j, f j * (cE (T.entry i j) : ℝ) = z) (k : Fin T.rank) (hk : ¬ ∃ z : ℤ, 2 * f k = z) : ¬ ∀ i, dl Q i = i := by
  intro hd
  have hM' : ∀ i j, Q.M i j = 1 ∨ Q.M i j = 2 ∨ Q.M i j = 3 := fun i j => by rw [← type_ent h]; exact hM _ _
  let x : Q.B →₀ ℝ := ∑ j, f (e j) • simpleRoot j
  have hx : ∀ l, x l = f (e l) := fun l => by
    change (∑ j, f (e j) • (simpleRoot j : Q.B →₀ ℝ)) l = _
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single l]
    · simp [simpleRoot]
    · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
    · simp
  obtain ⟨z, hz⟩ := lattice Q hM' x (fun i => by
    obtain ⟨z, hz⟩ := hf (e i)
    refine ⟨z, ?_⟩
    rw [← hz, ← Equiv.sum_comp e]
    change 2 * Bf Q.M (simpleRoot i) (∑ j, f (e j) • simpleRoot j) = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [type_ent h, map_smul, smul_eq_mul, ← form_cE i j (hM' i j)]; ring) ((minus_iff Q).2 hd) (e.symm k)
  rw [hx, Equiv.apply_symm_apply] at hz
  exact hk ⟨z, hz⟩

theorem ind_sum (n a : ℕ) (f : ℕ → ℝ) : ∑ l : Fin n, (if l.val = a then f l.val else 0) = if a < n then f a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = a then f l else 0) n, Finset.sum_ite_eq']
  simp

theorem not_int {a : ℝ} (z : ℤ) (h1 : (z : ℝ) < a) (h2 : a < z + 1) : ¬ ∃ y : ℤ, a = y := by
  rintro ⟨y, rfl⟩
  have h3 : z < y := by exact_mod_cast h1
  have h4 : y < z + 1 := by exact_mod_cast h2
  omega

theorem ne_A (Q : CoxFactor) (n : ℕ) (hn : 2 ≤ n) (h : IsType Q.M (.A n)) : ¬ ∀ i, dl Q i = i := by
  obtain ⟨e, h⟩ := h
  have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
  let g : ℕ → ℝ := fun k => ((n : ℝ) - k) / (n + 1)
  refine lattice' Q h (fun i j => ?_) (fun k : Fin n => g k.val) (fun i => ?_) (⟨0, by omega⟩ : Fin n) (not_int 1 ?_ ?_)
  · rw [entA]; unfold eA; split_ifs <;> simp
  · rw [entA]
    have hs : ∀ i : Fin n, ∑ j : Fin n, g j.val * (cE (eA n i j) : ℝ) = 2 * g i.val - (if i.val = 0 then 0 else g (i.val - 1)) - g (i.val + 1) := by
      intro i
      have h1 : ∀ j : Fin n, g j.val * (cE (eA n i j) : ℝ) = (if j.val = i.val then 2 * g j.val else 0) - (if j.val = i.val - 1 then (if i.val = 0 then 0 else g j.val) else 0)
          - (if j.val = i.val + 1 then g j.val else 0) := by
        intro j
        unfold eA cE
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ind_sum n i.val fun l => 2 * g l,
        ind_sum n (i.val - 1) fun l => if i.val = 0 then 0 else g l, ind_sum n (i.val + 1) g, ite_eq_left i.2, ite_eq_left (by have := i.2; omega)]
      by_cases a : i.val + 1 < n
      · rw [ite_eq_left a]
      · rw [ite_eq_right a, show g (i.val + 1) = 0 by
          simp only [g]; rw [show ((i.val + 1 : ℕ) : ℝ) = n by exact_mod_cast (show i.val + 1 = n by have := i.2; omega)]; simp]
    have hi := hs i
    by_cases a : (i : Fin n).val = 0
    · refine ⟨1, hi.trans ?_⟩
      rw [ite_eq_left a, a]
      simp only [g]; push_cast; field_simp; ring
    · refine ⟨0, hi.trans ?_⟩
      rw [ite_eq_right a]
      have : (((i : Fin n).val - 1 : ℕ) : ℝ) = (i : Fin n).val - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [g]; rw [this]; push_cast; field_simp; ring
  · simp only [g]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; linarith
  · simp only [g]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; linarith

set_option maxHeartbeats 1000000 in
theorem ne_D (Q : CoxFactor) (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) (h : IsType Q.M (.D n)) : ¬ ∀ i, dl Q i = i := by
  obtain ⟨e, h⟩ := h
  let g : ℕ → ℝ := fun k => if k + 3 ≤ n then ((k : ℝ) + 1) / 2 else if k + 2 = n then ((n : ℝ) - 2) / 4 else (n : ℝ) / 4
  have g1 : ∀ k, k + 3 ≤ n → g k = ((k : ℝ) + 1) / 2 := fun k hk => by simp only [g]; rw [ite_eq_left hk]
  have g2 : g (n - 2) = ((n : ℝ) - 2) / 4 := by simp only [g]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have g3 : g (n - 1) = (n : ℝ) / 4 := by simp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have c3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have c4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  refine lattice' Q h (fun i j => ?_) (fun k : Fin n => g k.val) (fun i => ?_) (⟨n - 1, by omega⟩ : Fin n) ?_
  · rw [entD]; unfold eD; split_ifs <;> simp
  · rw [entD]
    have hs : ∀ i : Fin n, ∃ z : ℤ, ∑ j : Fin n, g j.val * (cE (eD n i j) : ℝ) = z := by
      intro i
      have hi := i.2
      rcases Nat.lt_trichotomy (i.val + 3) n with a | a | a
      · have h1 : ∀ j : Fin n, g j.val * (cE (eD n i j) : ℝ) = (if j.val = i.val then 2 * g j.val else 0) - (if j.val = i.val - 1 then (if i.val = 0 then 0 else g j.val) else 0)
            - (if j.val = i.val + 1 then g j.val else 0) := by
          intro j
          unfold eD cE
          split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
        refine ⟨0, ?_⟩
        rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ind_sum n i.val fun l => 2 * g l,
          ind_sum n (i.val - 1) fun l => if i.val = 0 then 0 else g l, ind_sum n (i.val + 1) g, ite_eq_left i.2, ite_eq_left (show i.val - 1 < n by omega), ite_eq_left (show i.val + 1 < n by omega), g1 i.val (by omega), g1 (i.val + 1) (by omega)]
        by_cases b : i.val = 0
        · rw [ite_eq_left b, b]; norm_num
        · rw [ite_eq_right b, g1 (i.val - 1) (by omega), show ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; norm_num]; push_cast; ring
      · have h1 : ∀ j : Fin n, g j.val * (cE (eD n i j) : ℝ) = (if j.val = n - 3 then 2 * g j.val else 0) - (if j.val = n - 4 then g j.val else 0)
            - (if j.val = n - 2 then g j.val else 0) - (if j.val = n - 1 then g j.val else 0) := by
          intro j
          unfold eD cE
          split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
        refine ⟨0, ?_⟩
        rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ind_sum n (n - 3) fun l => 2 * g l,
          ind_sum n (n - 4) g, ind_sum n (n - 2) g, ind_sum n (n - 1) g, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          g1 (n - 3) (by omega), g1 (n - 4) (by omega), g2, g3, c3, c4]
        push_cast; ring
      · have h1 : ∀ j : Fin n, g j.val * (cE (eD n i j) : ℝ) = (if j.val = i.val then 2 * g j.val else 0) - (if j.val = n - 3 then g j.val else 0) := by
          intro j
          have hj := j.2
          unfold eD cE
          split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
        rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ind_sum n i.val fun l => 2 * g l, ind_sum n (n - 3) g, ite_eq_left i.2, ite_eq_left (by omega), g1 (n - 3) (by omega), c3]
        by_cases b : i.val + 2 = n
        · exact ⟨0, by rw [show i.val = n - 2 by omega, g2]; push_cast; ring⟩
        · exact ⟨1, by rw [show i.val = n - 1 by omega, g3]; push_cast; ring⟩
    exact hs i
  · rintro ⟨z, hz⟩
    have hz' : 2 * g (n - 1) = z := hz
    rw [g3] at hz'
    have h2 : (n : ℝ) = ((2 * z : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (n : ℤ) = 2 * z := by exact_mod_cast h2
    obtain ⟨k, hk⟩ := hodd
    omega

theorem ne_E6 (Q : CoxFactor) (h : IsType Q.M .E6) : ¬ ∀ i, dl Q i = i := by
  obtain ⟨e, h⟩ := h
  refine lattice' Q h (fun i j => ?_) (![4 / 3, 1, 5 / 3, 2, 4 / 3, 2 / 3] : Fin 6 → ℝ) (fun i => ?_) (0 : Fin 6) (not_int 2 ?_ ?_)
  · rw [entE6]; unfold e6; split_ifs <;> simp
  · rw [entE6]
    have hs : ∀ i : Fin 6, ∃ z : ℤ, ∑ j : Fin 6, (![4 / 3, 1, 5 / 3, 2, 4 / 3, 2 / 3] : Fin 6 → ℝ) j * (cE (e6 i j) : ℝ) = z := by
      intro i
      refine ⟨if i = 0 then 1 else 0, ?_⟩
      fin_cases i <;> rw [Fin.sum_univ_six] <;> simp [e6, cE] <;> norm_num
    exact hs i
  · norm_num
  · norm_num

theorem even_of_card (Q : CoxFactor) (h : Odd (Fintype.card Q.B)) : Even Q.chi.order := by
  by_contra hodd
  have h1 : ∑ _i : Q.B, (1 : ZMod 2) = 0 := Finset.sum_involution (fun i _ => dl Q i) (fun _ _ => by decide) (fun i _ _ => dl_odd Q hodd i) (fun _ _ => Finset.mem_univ _) fun i _ => dl_dl Q i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  exact (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 h1)

theorem sg_E6 (Q : CoxFactor) {e : Q.B ≃ Fin TypeName.E6.rank} (h : HasEntries .E6 (CoxeterMatrix.reindex e Q.M)) :
    ∀ s : Fin 6 → Fin 6, s = sg Q e → s 3 = 3 ∧ s 1 = 1 ∧ ((s 2 = 2 ∧ s 4 = 4 ∧ s 0 = 0 ∧ s 5 = 5) ∨ (s 2 = 4 ∧ s 4 = 2 ∧ s 0 = 5 ∧ s 5 = 0)) := by
  rintro s rfl
  have hk := sg_keeps Q h
  rw [entE6] at hk
  have hs : ∀ i j : Fin 6, e6 i j = 3 → e6 (sg Q e i) (sg Q e j) = 3 := fun i j e' => (hk.2 i j).trans e'
  have hn : ∀ i j : Fin 6, i ≠ j → sg Q e i ≠ sg Q e j := fun i j hij e' => hij (hk.1 e')
  exact decE6 _ _ (hs 3 2 rfl) _ (hs 3 4 rfl) (hn _ _ (by decide)) _ (hs 3 1 rfl) (hn _ _ (by decide)) (hn _ _ (by decide)) _ (hs 2 0 rfl) (hn _ _ (by decide)) _
    (hs 4 5 rfl) (hn _ _ (by decide))

theorem even_E6 (Q : CoxFactor) (h : IsType Q.M .E6) : Even Q.chi.order := by
  obtain ⟨e, h⟩ := h
  by_contra hodd
  refine dl_odd Q hodd (e.symm (3 : Fin 6)) ?_
  have h1 := (sg_E6 Q h _ rfl).1
  exact (Equiv.eq_symm_apply e).2 h1

end Back

/-! ## Part 13 -/

section FoldT

open UCore F16 F18
open scoped Classical
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

/-! ### The entries of the matrix of `W^θ` -/

theorem theta_root (Q : CoxFactor) (i : Q.B) : P3FO.theta Q (simpleRoot i) = simpleRoot (dl Q i) := by
  have h1 := dl_neg Q (simpleRoot (dl Q i))
  have h2 : Finsupp.mapDomain (dl Q) (simpleRoot (dl Q i) : Q.B →₀ ℝ) = simpleRoot (dl Q (dl Q i)) := Finsupp.mapDomain_single
  rw [h2, dl_dl] at h1
  change -(ρ Q.cs (longest Q.cs Set.univ) (simpleRoot i)) = _
  rw [h1, neg_neg]

attribute [-instance] F18.CoxFactor.instDecEq in
theorem mem_orb (Q : CoxFactor) (i j : Q.B) : j ∈ P3FO.orbN Q i ↔ j = i ∨ j = dl Q i := by
  refine Finset.mem_filter.trans ?_
  rw [theta_root]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl (root_inj h)
    · exact Or.inr (root_inj h)
  · rintro (rfl | rfl)
    · exact ⟨Finset.mem_univ _, Or.inl rfl⟩
    · exact ⟨Finset.mem_univ _, Or.inr rfl⟩

/-- The orbit of `i`. -/
noncomputable def ob (Q : CoxFactor) (i : Q.B) : P3FO.Orb Q := ⟨P3FO.orbN Q i, i, rfl⟩

theorem ob_eq (Q : CoxFactor) (i j : Q.B) : ob Q i = ob Q j ↔ i = j ∨ i = dl Q j := by
  constructor
  · intro h
    have h1 : i ∈ (ob Q j).1 := h ▸ (mem_orb Q i i).2 (Or.inl rfl)
    exact (mem_orb Q j i).1 h1
  · rintro (rfl | rfl)
    · rfl
    · refine Subtype.ext (Finset.ext fun k => ?_)
      change k ∈ P3FO.orbN Q _ ↔ k ∈ P3FO.orbN Q _
      rw [mem_orb, mem_orb, dl_dl]; exact or_comm

theorem beta_fix (Q : CoxFactor) {i : Q.B} (h : dl Q i = i) : P3FO.beta Q (ob Q i) = simpleRoot i := by
  have : (ob Q i).1 = {i} := by ext j; change j ∈ P3FO.orbN Q i ↔ _; rw [mem_orb, h, or_self, Finset.mem_singleton]
  unfold P3FO.beta
  rw [this]; simp

theorem beta_mov (Q : CoxFactor) {i : Q.B} (h : dl Q i ≠ i) : P3FO.beta Q (ob Q i) = (Real.sqrt 2)⁻¹ • (simpleRoot i + simpleRoot (dl Q i)) := by
  have : (ob Q i).1 = {i, dl Q i} := by ext j; change j ∈ P3FO.orbN Q i ↔ _; rw [mem_orb, Finset.mem_insert, Finset.mem_singleton]
  unfold P3FO.beta
  rw [this, Finset.card_pair (Ne.symm h), Finset.sum_pair (Ne.symm h)]; norm_num

theorem cos_inj {a b : ℕ} (ha : a ≠ 1) (hb : 2 ≤ b) (h : Real.cos (Real.pi / a) = Real.cos (Real.pi / b)) : a = b := by
  have hp := Real.pi_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have mb : Real.pi / b ∈ Set.Icc 0 Real.pi := ⟨by positivity, div_le_self hp.le (by exact_mod_cast (by omega : 1 ≤ b))⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · exfalso
    have h1 := Real.injOn_cos (show Real.pi / ((0 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi by simp [hp.le]) mb h
    have : 0 < Real.pi / b := by positivity
    rw [Nat.cast_zero, div_zero] at h1
    linarith
  · have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have ma : Real.pi / a ∈ Set.Icc 0 Real.pi := ⟨by positivity, div_le_self hp.le (by exact_mod_cast ha0)⟩
    have h1 := Real.injOn_cos ma mb h
    rw [div_eq_div_iff ha'.ne' hb'.ne'] at h1
    have h2 := mul_left_cancel₀ hp.ne' h1
    exact_mod_cast h2.symm

theorem ip_root (Q : CoxFactor) (i j : Q.B) : P3FO.ip Q (simpleRoot i) (simpleRoot j) = -2 * Real.cos (Real.pi / Q.M i j) := by
  unfold P3FO.ip
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring

theorem ip_two (Q : CoxFactor) {i j : Q.B} (h : Q.M i j = 2) : P3FO.ip Q (simpleRoot i) (simpleRoot j) = 0 := by rw [ip_root, h]; norm_num

theorem ip_add (Q : CoxFactor) (x y z : Q.B →₀ ℝ) : P3FO.ip Q x (y + z) = P3FO.ip Q x y + P3FO.ip Q x z := by unfold P3FO.ip; rw [map_add]; ring
theorem ip_smul (Q : CoxFactor) (c : ℝ) (x y : Q.B →₀ ℝ) : P3FO.ip Q x (c • y) = c * P3FO.ip Q x y := by unfold P3FO.ip; rw [map_smul, smul_eq_mul]; ring
theorem ip_comm (Q : CoxFactor) (x y : Q.B →₀ ℝ) : P3FO.ip Q x y = P3FO.ip Q y x := by unfold P3FO.ip; rw [F16.Glue.geometricForm_comm]

section ent
variable (Q : CoxFactor) (M' : CoxeterMatrix (P3FO.Orb Q)) (hip : ∀ O P, P3FO.ip Q (P3FO.beta Q O) (P3FO.beta Q P) = -2 * Real.cos (Real.pi / M' O P))
include hip

theorem ent_of {i j : Q.B} (hij : ob Q i ≠ ob Q j) {b : ℕ} (hb : 2 ≤ b) (h : P3FO.ip Q (P3FO.beta Q (ob Q i)) (P3FO.beta Q (ob Q j)) = -2 * Real.cos (Real.pi / b)) :
    M' (ob Q i) (ob Q j) = b :=
  cos_inj (M'.off_diagonal _ _ hij) hb (by rw [hip] at h; linarith)

theorem ent_ff {i j : Q.B} (hij : ob Q i ≠ ob Q j) (hi : dl Q i = i) (hj : dl Q j = j) (hb : 2 ≤ Q.M i j) : M' (ob Q i) (ob Q j) = Q.M i j :=
  ent_of Q M' hip hij hb (by rw [beta_fix Q hi, beta_fix Q hj, ip_root])

theorem ent_fm {i j : Q.B} (hij : ob Q i ≠ ob Q j) (hi : dl Q i = i) (hj : dl Q j ≠ j) {b : ℕ} (hb : Q.M i j = 3 ∧ b = 4 ∨ Q.M i j = 2 ∧ b = 2) : M' (ob Q i) (ob Q j) = b := by
  have h1 : Q.M i (dl Q j) = Q.M i j := by conv_lhs => rw [← hi]
                                           rw [dl_M]
  refine ent_of Q M' hip hij (by omega) ?_
  rw [beta_fix Q hi, beta_mov Q hj, ip_smul, ip_add]
  rcases hb with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [ip_root, ip_root, h1, h, show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_three, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; nlinarith
  · rw [ip_two Q h, ip_two Q (h1.trans h)]; norm_num

theorem ent_mm {i j : Q.B} (hij : ob Q i ≠ ob Q j) (hi : dl Q i ≠ i) (hj : dl Q j ≠ j) (h2 : Q.M i (dl Q j) = 2) (hb : 2 ≤ Q.M i j) : M' (ob Q i) (ob Q j) = Q.M i j := by
  have h3 : Q.M (dl Q i) j = 2 := by rw [← h2, ← dl_M, dl_dl]
  refine ent_of Q M' hip hij hb ?_
  rw [beta_mov Q hi, beta_mov Q hj, ip_smul, ip_comm, ip_smul, ip_add, ip_comm, ip_add, ip_comm Q _ (simpleRoot (dl Q i)), ip_add, ip_two Q h2, ip_two Q h3, ip_root, ip_root, dl_M]
  have h4 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination (-4 * Real.cos (Real.pi / Q.M i j)) * h4

end ent

/-- The type of `W^θ` from representatives of the orbits. `s` is the opposition on the numbers of the nodes. -/
theorem fold_num (Q : CoxFactor) {T T' : TypeName} {e : Q.B ≃ Fin T.rank} (h : HasEntries T (CoxeterMatrix.reindex e Q.M)) (heven : Even Q.chi.order) (hne : ¬ ∀ i, dl Q i = i)
    (r : Fin T'.rank → Fin T.rank) (hinj : ∀ k l, k ≠ l → r k ≠ r l ∧ r k ≠ sg Q e (r l)) (hsur : ∀ i, ∃ k, i = r k ∨ i = sg Q e (r k)) (hdiag : ∀ k, T'.entry k k = 1)
    (hent : ∀ k l, k ≠ l →
      (sg Q e (r k) = r k ∧ sg Q e (r l) = r l ∧ 2 ≤ T.entry (r k) (r l) ∧ T'.entry k l = T.entry (r k) (r l)) ∨
      ((sg Q e (r k) = r k ∧ sg Q e (r l) ≠ r l ∨ sg Q e (r k) ≠ r k ∧ sg Q e (r l) = r l) ∧ (T.entry (r k) (r l) = 3 ∧ T'.entry k l = 4 ∨ T.entry (r k) (r l) = 2 ∧ T'.entry k l = 2)) ∨
      (sg Q e (r k) ≠ r k ∧ sg Q e (r l) ≠ r l ∧ T.entry (r k) (sg Q e (r l)) = 2 ∧ 2 ≤ T.entry (r k) (r l) ∧ T'.entry k l = T.entry (r k) (r l))) :
    FoldType Q T' := by
  have hx : ∃ x, ρ Q.cs (longest Q.cs Set.univ) x ≠ -x := by
    by_contra hcon
    push Not at hcon
    exact hne ((minus_iff Q).1 hcon)
  obtain ⟨-, -, -, -, -, -, -, M', cs', -, hrefl, hip, -⟩ := P3FO.unitProof_P3FO Q heven hx
  let q : Fin T'.rank → Q.B := fun k => e.symm (r k)
  have hsq : ∀ k, sg Q e (r k) = e (dl Q (q k)) := fun k => rfl
  have hrq : ∀ k, r k = e (q k) := fun k => (Equiv.apply_symm_apply e _).symm
  have hoq : ∀ k l, k ≠ l → ob Q (q k) ≠ ob Q (q l) := fun k l hkl hh => by
    obtain ⟨h1, h2⟩ := hinj k l hkl
    rcases (ob_eq Q _ _).1 hh with h3 | h3
    · exact h1 (by rw [hrq k, hrq l, h3])
    · exact h2 (by rw [hrq k, hsq l, h3])
  have hbij : Function.Bijective fun k => ob Q (q k) := by
    refine ⟨fun k l hkl => by by_contra hne'; exact hoq k l hne' hkl, ?_⟩
    rintro ⟨O, i, rfl⟩
    obtain ⟨k, hk⟩ := hsur (e i)
    refine ⟨k, ((ob_eq Q i (q k)).2 ?_).symm⟩
    rcases hk with hk | hk
    · exact Or.inl (e.injective (hk.trans (hrq k)))
    · exact Or.inr (e.injective (hk.trans (hsq k)))
  let ε : Fin T'.rank ≃ P3FO.Orb Q := Equiv.ofBijective _ hbij
  refine ⟨M', cs', hrefl, ε.symm, fun k l => ?_⟩
  change M' (ε k) (ε l) = _
  change M' (ob Q (q k)) (ob Q (q l)) = _
  by_cases hkl : k = l
  · rw [hkl, M'.diagonal, hdiag]
  have hfix : ∀ k, sg Q e (r k) = r k ↔ dl Q (q k) = q k := fun k => by rw [hsq, hrq]; exact e.injective.eq_iff
  have hE : ∀ i j, T.entry (e i) (e j) = Q.M i j := type_ent h
  rcases hent k l hkl with ⟨a, b, c, d⟩ | ⟨a, c⟩ | ⟨a, b, a', c, d⟩
  · rw [d]; rw [hrq k, hrq l, hE] at c ⊢
    exact ent_ff Q M' hip (hoq k l hkl) ((hfix k).1 a) ((hfix l).1 b) c
  · rw [hrq k, hrq l, hE] at c
    rcases a with ⟨a, b⟩ | ⟨a, b⟩
    · exact ent_fm Q M' hip (hoq k l hkl) ((hfix k).1 a) (fun hh => b ((hfix l).2 hh)) c
    · rw [M'.symmetric]
      exact ent_fm Q M' hip (hoq l k (Ne.symm hkl)) ((hfix l).1 b) (fun hh => a ((hfix k).2 hh)) (by rw [Q.M.symmetric]; exact c)
  · rw [d]
    rw [hsq l, hrq k, hE] at a'
    rw [hrq k, hrq l, hE] at c ⊢
    exact ent_mm Q M' hip (hoq k l hkl) (fun hh => a ((hfix k).2 hh)) (fun hh => b ((hfix l).2 hh)) a' c

/-- The entries of `A` and `B` by the difference of the numbers. -/
theorem eA3 {n : ℕ} {i j : Fin n} (h : j.val + 1 = i.val ∨ i.val + 1 = j.val) : eA n i j = 3 := by unfold eA; rw [ite_eq_right (by omega), ite_eq_left h]
theorem eA2 {n : ℕ} {i j : Fin n} (h0 : i.val ≠ j.val) (h : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val)) : eA n i j = 2 := by unfold eA; rw [ite_eq_right h0, ite_eq_right h]
theorem eB4 {n : ℕ} {i j : Fin n} (h : i.val + 1 = n ∧ j.val + 2 = n ∨ j.val + 1 = n ∧ i.val + 2 = n) : eB n i j = 4 := by unfold eB; rw [ite_eq_right (by omega), ite_eq_left h]
theorem eB3 {n : ℕ} {i j : Fin n} (h0 : ¬ (i.val + 1 = n ∧ j.val + 2 = n ∨ j.val + 1 = n ∧ i.val + 2 = n)) (h : j.val + 1 = i.val ∨ i.val + 1 = j.val) : eB n i j = 3 := by
  unfold eB; rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_left h]
theorem eB2 {n : ℕ} {i j : Fin n} (h0 : i.val ≠ j.val) (h : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val)) : eB n i j = 2 := by
  unfold eB; rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right h]
theorem eD3 {n : ℕ} {i j : Fin n} (h : adD n i.val j.val) : eD n i j = 3 := eD_adj.2 h
theorem eD2 {n : ℕ} {i j : Fin n} (h0 : i.val ≠ j.val) (h : ¬ adD n i.val j.val) : eD n i j = 2 := by unfold eD; rw [ite_eq_right h0]; exact ite_eq_right h

theorem fold_A (Q : CoxFactor) (m : ℕ) (hm : 2 ≤ m) (hT : IsType Q.M (.A (2 * m - 1))) : FoldType Q (.B m) := by
  have hne := ne_A Q (2 * m - 1) (by omega) hT
  obtain ⟨e, h⟩ := hT
  have hev := even_of_card Q (by rw [card_type e]; exact ⟨m - 1, by change 2 * m - 1 = _; omega⟩)
  have hk : Keeps (eA (2 * m - 1)) (sg Q e) := by have := sg_keeps Q h; rw [entA] at this; exact this
  have hs : ∀ i : Fin (2 * m - 1), (sg Q e i).val + i.val + 1 = 2 * m - 1 := by
    rcases symA _ hk with h1 | h1
    · exact absurd (fun i => e.injective ((sg_e Q e i).symm.trans (h1 (e i)))) hne
    · exact h1
  have hF : ∀ i j : Fin (2 * m - 1), i = j ↔ i.val = j.val := fun i j => Fin.ext_iff
  let r : Fin m → Fin (2 * m - 1) := fun k => ⟨k.val, by have := k.2; omega⟩
  have hr : ∀ k, (r k).val = k.val := fun k => rfl
  refine fold_num (T' := .B m) Q h hev hne r (fun (k l : Fin m) hkl => ?_) (fun (i : Fin (2 * m - 1)) => ?_) (fun k => ?_) (fun (k l : Fin m) hkl => ?_)
  · have h1 := hs (r l); have h2 := k.2; have h3 := l.2
    have h4 : k.val ≠ l.val := fun hh => hkl (Fin.ext hh)
    refine ⟨fun hh => h4 (congrArg Fin.val hh : (r k).val = (r l).val), fun hh => ?_⟩
    have h5 : (r k).val = (sg Q e (r l)).val := congrArg Fin.val hh
    rw [hr] at h5
    rw [hr] at h1; omega
  · have h1 := hs i; have h2 := i.2
    by_cases hi : i.val < m
    · exact ⟨⟨i.val, hi⟩, Or.inl rfl⟩
    · refine ⟨(⟨2 * m - 2 - i.val, by omega⟩ : Fin m), Or.inr (Fin.ext ?_)⟩
      have h3 := hs (r ⟨2 * m - 2 - i.val, by omega⟩)
      rw [hr] at h3
      change _ + (2 * m - 2 - i.val) + 1 = _ at h3
      omega
  · rw [entB m hm]; unfold eB; exact ite_eq_left rfl
  · have h1 := hs (r k); have h1' := hs (r l); have h2 := k.2; have h3 := l.2
    have h4 : k.val ≠ l.val := fun hh => hkl (Fin.ext hh)
    rw [entB m hm, entA]
    have hfix : ∀ k : Fin m, sg Q e (r k) = r k ↔ k.val + 1 = m := fun k => by
      have a := hs (r k); have b := k.2
      rw [hr] at a
      constructor
      · intro hh
        have hh' : (sg Q e (r k)).val = (r k).val := congrArg Fin.val hh
        rw [hr] at hh'; omega
      · intro hh; exact Fin.ext (by change (sg Q e (r k)).val = k.val; omega)
    have hrk := hr k; have hrl := hr l
    rw [hr] at h1 h1'
    by_cases c1 : k.val + 1 = m
    · right; left
      refine ⟨Or.inl ⟨(hfix k).2 c1, fun hh => absurd ((hfix l).1 hh) (by omega)⟩, ?_⟩
      by_cases c2 : l.val + 2 = m
      · exact Or.inl ⟨eA3 (by omega), eB4 (by omega)⟩
      · exact Or.inr ⟨eA2 (by omega) (by omega), eB2 (by omega) (by omega)⟩
    · by_cases c3 : l.val + 1 = m
      · right; left
        refine ⟨Or.inr ⟨fun hh => c1 ((hfix k).1 hh), (hfix l).2 c3⟩, ?_⟩
        by_cases c2 : k.val + 2 = m
        · exact Or.inl ⟨eA3 (by omega), eB4 (by omega)⟩
        · exact Or.inr ⟨eA2 (by omega) (by omega), eB2 (by omega) (by omega)⟩
      · right; right
        refine ⟨fun hh => c1 ((hfix k).1 hh), fun hh => c3 ((hfix l).1 hh), eA2 (by omega) (by omega), ?_⟩
        by_cases c5 : l.val + 1 = k.val ∨ k.val + 1 = l.val
        · have e1 : eA (2 * m - 1) (r k) (r l) = 3 := eA3 (by omega)
          rw [e1]; exact ⟨by norm_num, eB3 (by omega) c5⟩
        · have e1 : eA (2 * m - 1) (r k) (r l) = 2 := eA2 (by omega) (by omega)
          rw [e1]; exact ⟨le_rfl, eB2 h4 c5⟩

theorem fold_D (Q : CoxFactor) (m : ℕ) (hm : 2 ≤ m) (hT : IsType Q.M (.D (2 * m + 1))) : FoldType Q (.B (2 * m)) := by
  have hne := ne_D Q (2 * m + 1) (by omega) ⟨m, rfl⟩ hT
  obtain ⟨e, h⟩ := hT
  have hev := even_of_card Q (by rw [card_type e]; exact ⟨m, rfl⟩)
  have hk : Keeps (eD (2 * m + 1)) (sg Q e) := by have := sg_keeps Q h; rw [entD] at this; exact this
  obtain ⟨hlow, hs⟩ := symD _ (by omega) hk
  have hs := hs.resolve_left fun h1 => hne fun i => e.injective ((sg_e Q e i).symm.trans (h1 (e i)))
  let r : Fin (2 * m) → Fin (2 * m + 1) := fun k => ⟨k.val, by have := k.2; omega⟩
  have hr : ∀ k, (r k).val = k.val := fun k => rfl
  have hfx : ∀ k : Fin (2 * m), k.val + 1 < 2 * m → sg Q e (r k) = r k := fun k hk => hlow (r k) (by rw [hr]; omega)
  have hmv : ∀ k : Fin (2 * m), k.val + 1 = 2 * m → (sg Q e (r k)).val = 2 * m := fun k hk => by
    have h1 := hs.1
    rwa [show (⟨2 * m + 1 - 2, by omega⟩ : Fin (2 * m + 1)) = r k from Fin.ext (by rw [hr]; dsimp only; omega)] at h1
  have hv : ∀ k : Fin (2 * m), (sg Q e (r k)).val = if k.val + 1 = 2 * m then 2 * m else k.val := fun k => by
    by_cases c : k.val + 1 = 2 * m
    · rw [ite_eq_left c, hmv k c]
    · rw [ite_eq_right c, hfx k (by have := k.2; omega)]
  refine fold_num (T' := .B (2 * m)) Q h hev hne r (fun (k l : Fin (2 * m)) hkl => ?_) (fun (i : Fin (2 * m + 1)) => ?_) (fun k => ?_) (fun (k l : Fin (2 * m)) hkl => ?_)
  · have h1 := hv l; have h2 := k.2; have h3 := l.2
    have h4 : k.val ≠ l.val := fun hh => hkl (Fin.ext hh)
    refine ⟨fun hh => h4 (congrArg Fin.val hh : (r k).val = (r l).val), fun hh => ?_⟩
    have h5 : (r k).val = (sg Q e (r l)).val := congrArg Fin.val hh
    rw [hr] at h5
    rw [h1] at h5; split_ifs at h5 <;> omega
  · have h2 := i.2
    by_cases hi : i.val < 2 * m
    · exact ⟨⟨i.val, hi⟩, Or.inl rfl⟩
    · refine ⟨(⟨2 * m - 1, by omega⟩ : Fin (2 * m)), Or.inr (Fin.ext ?_)⟩
      rw [hmv ⟨2 * m - 1, by omega⟩ (by dsimp only; omega)]; omega
  · rw [entB _ (by omega)]; unfold eB; exact ite_eq_left rfl
  · have h2 := k.2; have h3 := l.2
    have h4 : k.val ≠ l.val := fun hh => hkl (Fin.ext hh)
    rw [entB _ (by omega), entD]
    have hfix : ∀ k : Fin (2 * m), sg Q e (r k) = r k ↔ k.val + 1 ≠ 2 * m := fun k => by
      have b := k.2
      constructor
      · intro hh c
        have hh' : (sg Q e (r k)).val = k.val := congrArg Fin.val hh
        rw [hmv k c] at hh'; omega
      · exact fun c => hfx k (by omega)
    have hrk := hr k; have hrl := hr l
    by_cases c1 : k.val + 1 = 2 * m
    · right; left
      refine ⟨Or.inr ⟨fun hh => (hfix k).1 hh c1, (hfix l).2 (by omega)⟩, ?_⟩
      by_cases c2 : l.val + 2 = 2 * m
      · exact Or.inl ⟨eD3 (by unfold adD; omega), eB4 (by omega)⟩
      · exact Or.inr ⟨eD2 (by omega) (by unfold adD; omega), eB2 (by omega) (by omega)⟩
    · by_cases c3 : l.val + 1 = 2 * m
      · right; left
        refine ⟨Or.inl ⟨(hfix k).2 c1, fun hh => (hfix l).1 hh c3⟩, ?_⟩
        by_cases c2 : k.val + 2 = 2 * m
        · exact Or.inl ⟨eD3 (by unfold adD; omega), eB4 (by omega)⟩
        · exact Or.inr ⟨eD2 (by omega) (by unfold adD; omega), eB2 (by omega) (by omega)⟩
      · left
        refine ⟨(hfix k).2 c1, (hfix l).2 c3, ?_⟩
        by_cases c5 : l.val + 1 = k.val ∨ k.val + 1 = l.val
        · have e1 : eD (2 * m + 1) (r k) (r l) = 3 := eD3 (by unfold adD; omega)
          rw [e1]; exact ⟨by norm_num, eB3 (by omega) c5⟩
        · have e1 : eD (2 * m + 1) (r k) (r l) = 2 := eD2 (by omega) (by unfold adD; omega)
          rw [e1]; exact ⟨le_rfl, eB2 h4 c5⟩

theorem side1 : ∀ k l : Fin 4, k ≠ l → (![1, 3, 2, 0] : Fin 4 → Fin 6) k ≠ (![1, 3, 2, 0] : Fin 4 → Fin 6) l ∧
    (![1, 3, 2, 0] : Fin 4 → Fin 6) k ≠ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) := by
  intro k l hkl; fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | exact ⟨by simp, by simp⟩

theorem side2 : ∀ i : Fin 6, ∃ k : Fin 4, i = (![1, 3, 2, 0] : Fin 4 → Fin 6) k ∨ i = (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) := by
  intro i; fin_cases i
  exacts [⟨3, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, ⟨2, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩, ⟨3, Or.inr rfl⟩]

theorem side3 : ∀ k : Fin 4, f4 k k = 1 := fun k => by unfold f4; exact ite_eq_left rfl

theorem side4 : ∀ k l : Fin 4, k ≠ l →
    ((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) = (![1, 3, 2, 0] : Fin 4 → Fin 6) k ∧ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) = (![1, 3, 2, 0] : Fin 4 → Fin 6) l ∧
      2 ≤ e6 ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) ∧ f4 k l = e6 ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l)) ∨
    (((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) = (![1, 3, 2, 0] : Fin 4 → Fin 6) k ∧ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) ≠ (![1, 3, 2, 0] : Fin 4 → Fin 6) l ∨
        (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ≠ (![1, 3, 2, 0] : Fin 4 → Fin 6) k ∧ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) = (![1, 3, 2, 0] : Fin 4 → Fin 6) l) ∧
      (e6 ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) = 3 ∧ f4 k l = 4 ∨ e6 ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) = 2 ∧ f4 k l = 2)) ∨
    ((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ≠ (![1, 3, 2, 0] : Fin 4 → Fin 6) k ∧ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) ≠ (![1, 3, 2, 0] : Fin 4 → Fin 6) l ∧
      e6 ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l)) = 2 ∧ 2 ≤ e6 ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l) ∧
      f4 k l = e6 ((![1, 3, 2, 0] : Fin 4 → Fin 6) k) ((![1, 3, 2, 0] : Fin 4 → Fin 6) l)) := by
  intro k l hkl
  fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | (simp [e6, f4])

theorem fold_E6 (Q : CoxFactor) (hT : IsType Q.M .E6) : FoldType Q .F4 := by
  have hne := ne_E6 Q hT
  have hev := even_E6 Q hT
  obtain ⟨e, h⟩ := hT
  obtain ⟨s, hs⟩ : ∃ s : Fin 6 → Fin 6, s = sg Q e := ⟨_, rfl⟩
  obtain ⟨s3, s1, hh⟩ := sg_E6 Q h s hs
  have hh := hh.resolve_left fun ⟨a, b, c, d⟩ => hne fun i => e.injective ((sg_e Q e i).symm.trans (by
    rw [← hs]
    have : ∀ k : Fin 6, s k = k := by intro k; fin_cases k; exacts [c, s1, a, s3, b, d]
    exact this (e i)))
  obtain ⟨s2, s4, s0, s5⟩ := hh
  obtain ⟨s', hs'⟩ : ∃ s' : Fin 6 → Fin 6, s' = ![5, 1, 4, 3, 2, 0] := ⟨_, rfl⟩
  have hss : s = s' := by funext k; rw [hs']; fin_cases k; exacts [s0, s1, s2, s3, s4, s5]
  have key := fold_num (T' := .F4) Q h hev hne (![1, 3, 2, 0] : Fin 4 → Fin 6)
  rw [← hs, hss, hs', entE6, entF4] at key
  exact key side1 side2 side3 side4

theorem unitProof_TYP : UNIT_TYP := by
  have hiff : ∀ Q : CoxFactor, (∃ x, ρ Q.cs (longest Q.cs Set.univ) x ≠ -x) ↔ ¬ ∀ i, dl Q i = i := fun Q => by
    rw [← minus_iff]; push Not; rfl
  refine ⟨fun Q => ⟨fun h => list_fwd Q h.1 ((hiff Q).1 h.2), ?_⟩, fun Q m hm => ⟨fold_A Q m hm, fold_D Q m hm⟩, fun Q => ?_⟩
  · rintro (⟨m, hm, h | h⟩ | h)
    · refine ⟨?_, (hiff Q).2 (ne_A Q _ (by omega) h)⟩
      obtain ⟨e, -⟩ := h
      exact even_of_card Q (by rw [card_type e]; exact ⟨m - 1, by change 2 * m - 1 = _; omega⟩)
    · refine ⟨?_, (hiff Q).2 (ne_D Q _ (by omega) ⟨m, rfl⟩ h)⟩
      obtain ⟨e, -⟩ := h
      exact even_of_card Q (by rw [card_type e]; exact ⟨m, rfl⟩)
    · exact ⟨even_E6 Q h, (hiff Q).2 (ne_E6 Q h)⟩
  · exact ⟨fold_A Q 2 (by norm_num), fold_A Q 3 (by norm_num), fold_A Q 4 (by norm_num), fold_D Q 2 (by norm_num), fold_D Q 3 (by norm_num), fold_E6 Q⟩

end FoldT

/-- The final statement: the eight clauses of the first list and the small claims b and c, one clause for each printed part. -/
def UNIT_REM3B : Prop :=
  UNIT_CORR ∧ UNIT_DEX ∧ UNIT_D4SQ ∧ UNIT_A3D ∧ UNIT_B3D ∧ UNIT_SHN ∧ UNIT_SUPP ∧ UNIT_TOPS ∧ UNIT_E6B ∧ UNIT_A2B ∧ UNIT_SPH ∧ UNIT_TYP

theorem unitProof_REM3B : UNIT_REM3B :=
  ⟨unitProof_CORR, unitProof_DEX, unitProof_D4SQ, unitProof_A3D, unitProof_B3D, unitProof_SHN, unitProof_SUPP, unitProof_TOPS, unitProof_E6B, unitProof_A2B, unitProof_SPH, unitProof_TYP⟩

end REM3B
