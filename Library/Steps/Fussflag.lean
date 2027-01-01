/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Smallrows

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace FUSSFLAG

open F1 F16 F74 FUSSPL VIII11M
open SMALLROWS (WCl C2 Adm Del Lift CutAt LkF FLAGCUT FLAGW del_iff wcl_cl w_span support sign uniq Lp_succ up_inj dn_inj lift_cl c2_pair ordCl lksph_fan fcs_card lk_top Unc unc_card fcs_fin linked_of)

/-! ## 1. The statement -/

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- The entry of the matrix `G^(A,B)` in the row of the label of `a` and the column of the lift `b`, when the row is written for the representative `a ∈ [s, s + L)`: the lift of this label in `[t_b - L + 1, t_b]`
is `a` or `sh⁻¹ a`, and the vector of `sh⁻¹ a` is `(-1)^m` times the vector of `a`. -/
noncomputable def colGsg (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (a b : ℤ × B) : ℝ :=
  if a ∈ Wn χ m C (b.1 - Lp χ m + 1) then G a b else sg m * G (shk χ st m (-1) a) b

/-- for each facet `A = [C,1]` (window `[s, s+L)`) and each set `F` of `Δ_s(C)` there is a facet `A'` over an `m`-cluster `D`, linked with `A`
and cut at `s`, such that the point `p_F = Σ_F l_x` lies in the local-fan cone `G^(A,A')(R^D_(≥0))`, written in the basis `l_a`, `a ∈ C_s`: it is a combination with coefficients `q_b ≥ 0` of the columns
`Σ_(a ∈ C_s) G_ab l_a`, `b ∈ D_s`. -/
def SUPPORTsg (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) : Prop :=
  ∀ C, IsCl χ st m C → ∀ F, Del χ m s (Wn χ m C s) F →
    ∃ D g G, IsCl χ st m D ∧ Linked χ st m (fac χ st m C 1 s) (fac χ st m D g s) ∧ CutAt χ st m (fac χ st m C 1 s) (fac χ st m D g s) s ∧ IsG χ m C D G ∧
      ∃ q : ℤ × B → ℝ, (∀ b, 0 ≤ q b) ∧ ∑ x ∈ F, lv χ x = ∑ b ∈ Wn χ m D s, q b • ∑ a ∈ Wn χ m C s, colGsg χ st m C G a b • lv χ a

/-- `A` a facet, `F` a face, each vertex of `F` linked with each vertex of `A`, the pair `(A, F)` cut at `s`. Then `F` lies in a facet `A₁` that is linked with `A`,
and the pair `(A, A₁)` is cut at the same `s`. -/
def FLAGS (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ A ∈ Fcs χ st m, ∀ F, (∃ A₀ ∈ Fcs χ st m, F ⊆ A₀) → (∀ v ∈ A, ∀ v' ∈ F, LkV χ st m v v') → ∀ s, CutAt χ st m A F s →
    ∃ A₁ ∈ Fcs χ st m, Linked χ st m A A₁ ∧ CutAt χ st m A A₁ s ∧ F ⊆ A₁

/-- `A` a facet, `F` a face with at most `m` vertices, each vertex of `F` linked with each vertex of `A`. Each period of `L` integers has an `s` at which the pair `(A, F)` is cut,
and `F` lies in a facet that is linked with `A`. -/
def FLAGM (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ A ∈ Fcs χ st m, ∀ F, (∃ A₀ ∈ Fcs χ st m, F ⊆ A₀) → (∀ v ∈ A, ∀ v' ∈ F, LkV χ st m v v') → F.ncard ≤ m →
    (∀ s₀ : ℤ, ∃ s, s₀ ≤ s ∧ s < s₀ + Lp χ m ∧ CutAt χ st m A F s) ∧ LkF χ st m A F

end Defs

/-- `st` is `i ↦ i*`, given by `F_h α_i = -α_{i*}`: No premise. -/
def UNIT_FUSSFLAG : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      (∀ s : ℤ, FLAGCUT χ m s) ∧ (∀ s : ℤ, SUPPORTsg χ st m s) ∧ FLAGS χ st m ∧ FLAGM χ st m ∧ FLAGW χ st m

/-! ## 2. Complete simplicial fans: the flip criterion, the flip in a complete fan, a small push -/

section Gen
variable {U ι : Type} [AddCommGroup U] [Module ℝ U]

/-- two nonnegative combinations of the rays, with supports in members of `T`, that give the same vector have the same coefficients. -/
def Uq (r : ι → U) (T : Finset (Finset ι)) : Prop :=
  ∀ F ∈ T, ∀ F' ∈ T, ∀ c c' : ι → ℝ, (∀ z, 0 ≤ c z) → (∀ z, 0 ≤ c' z) → (∀ z, z ∉ F → c z = 0) → (∀ z, z ∉ F' → c' z = 0) →
    ∑ z ∈ F, c z • r z = ∑ z ∈ F', c' z • r z → c = c'

theorem sum_ext {r : ι → U} {F S : Finset ι} (h : F ⊆ S) {c : ι → ℝ} (hc : ∀ z, z ∉ F → c z = 0) : ∑ z ∈ F, c z • r z = ∑ z ∈ S, c z • r z :=
  Finset.sum_subset h fun z _ hz => by rw [hc z hz, zero_smul]

theorem uq2 {r : ι → U} {T : Finset (Finset ι)} (hu : Uq r T) {F F' S : Finset ι} (hF : F ∈ T) (hF' : F' ∈ T) (h : F ⊆ S) (h' : F' ⊆ S) {c c' : ι → ℝ}
    (h0 : ∀ z, 0 ≤ c z) (h0' : ∀ z, 0 ≤ c' z) (h1 : ∀ z, z ∉ F → c z = 0) (h1' : ∀ z, z ∉ F' → c' z = 0) (he : ∑ z ∈ S, (c z - c' z) • r z = 0) : c = c' := by
  refine hu F hF F' hF' c c' h0 h0' h1 h1' ?_
  rw [sum_ext h h1, sum_ext h' h1']
  simp only [sub_smul, Finset.sum_sub_distrib] at he
  exact sub_eq_zero.1 he

theorem pm (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem uq_zero {r : ι → U} {T : Finset (Finset ι)} (hu : Uq r T) {F : Finset ι} (hF : F ∈ T) {g : ι → ℝ} (h1 : ∀ z, z ∉ F → g z = 0) (h : ∑ z ∈ F, g z • r z = 0) (z : ι) : g z = 0 := by
  have h2 := uq2 hu hF hF le_rfl le_rfl (c := fun z => max (g z) 0) (c' := fun z => max (-g z) 0) (fun z => le_max_right _ _) (fun z => le_max_right _ _)
    (fun z hz => by rw [h1 z hz, max_self]) (fun z hz => by rw [h1 z hz, neg_zero, max_self]) (by simp only [pm]; exact h)
  have h3 := congrFun h2 z
  rw [← pm (g z), h3, sub_self]

theorem uq_li {r : ι → U} {T : Finset (Finset ι)} (hu : Uq r T) {F : Finset ι} (hF : F ∈ T) : LinearIndependent ℝ (fun a : F => r (a : ι)) := by
  classical
  refine VIII11M.li_of fun g hg z hz => ?_
  have h := uq_zero hu hF (g := fun z => if z ∈ F then g z else 0) (fun z hz => if_neg hz) (by rw [← hg]; exact Finset.sum_congr rfl fun z hz => by rw [if_pos hz]) z
  rwa [if_pos hz] at h

/-- the coordinate of a ray `a` of a member with `dim U` rays, and the coordinates of each vector -/
theorem crd [FiniteDimensional ℝ U] {r : ι → U} {F : Finset ι} (hl : LinearIndependent ℝ (fun a : F => r (a : ι))) (hc : F.card = Module.finrank ℝ U) {a : ι} (ha : a ∈ F) :
    ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (r a) = 1 ∧ (∀ b ∈ F, b ≠ a → ℓ (r b) = 0) ∧ ∀ v, ∃ g : ι → ℝ, (∀ z, z ∉ F → g z = 0) ∧ v = ∑ z ∈ F, g z • r z ∧ g a = ℓ v := by
  classical
  have : Nonempty F := ⟨⟨a, ha⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hl (by rw [Fintype.card_coe]; exact hc)
  have hb : ∀ x : F, b x = r x := fun x => by simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨b.coord ⟨a, ha⟩, ?_, fun c hc hne => ?_, fun v => ⟨fun z => if h : z ∈ F then b.repr v ⟨z, h⟩ else 0, fun z hz => dif_neg hz, ?_, ?_⟩⟩
  · rw [← hb ⟨a, ha⟩, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  · rw [← hb ⟨c, hc⟩, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    exact fun h => hne (congrArg Subtype.val h).symm
  · conv_lhs => rw [← b.sum_repr v]
    rw [← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [dif_pos x.2, hb]
  · dsimp only; rw [dif_pos ha, Module.Basis.coord_apply]

/-- **Two members on the two sides of a common wall** (from the unique supports) -/
theorem side {r : ι → U} {T : Finset (Finset ι)} (hu : Uq r T) {c c' : Finset ι} (hc : c ∈ T) (hc' : c' ∈ T) {a x : ι} (hs : ∀ b ∈ c, b ≠ a → b ∈ c') (hx : x ∈ c') (hxc : x ∉ c)
    {g : ι → ℝ} (h1 : ∀ z, z ∉ c → g z = 0) (h2 : r x = ∑ z ∈ c, g z • r z) : g a < 0 := by
  classical
  by_contra hn
  rw [not_lt] at hn
  have h3 := uq2 hu hc' hc (Finset.subset_union_right (s₁ := c)) (Finset.subset_union_left (s₂ := c')) (c := fun z => (if z = x then 1 else 0) + max (-g z) 0) (c' := fun z => max (g z) 0)
    (fun z => add_nonneg (by split_ifs <;> norm_num) (le_max_right _ _)) (fun z => le_max_right _ _) (fun z hz => by
      rw [if_neg (fun e : z = x => hz (e ▸ hx)), zero_add]
      by_cases h : z ∈ c
      · by_cases hza : z = a
        · rw [hza]; exact max_eq_right (by linarith)
        · exact absurd (hs z h hza) hz
      · rw [h1 z h, neg_zero, max_self]) (fun z hz => by rw [h1 z hz, max_self]) (by
      have e : ∀ z, ((if z = x then (1 : ℝ) else 0) + max (-g z) 0 - max (g z) 0) • r z = (if z = x then (1 : ℝ) else 0) • r z - g z • r z := fun z => by
        rw [← sub_smul]; congr 1; have := pm (g z); linarith
      rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, ← sum_ext Finset.subset_union_left h1, ← h2]
      simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_union_right _ hx), sub_self])
  have h4 := congrFun h3 x
  rw [if_pos rfl, h1 x hxc, neg_zero, max_self, add_zero] at h4
  exact one_ne_zero h4

theorem new_ray {c c' : Finset ι} (h : c'.card = c.card) (hne : c' ≠ c) : ∃ x ∈ c', x ∉ c := by
  by_contra h1
  push Not at h1
  exact hne (Finset.eq_of_subset_of_card_le h1 h.ge)

/-- a finite non-empty family of sets of `dim U` rays with unique supports, in which each ray of each member can be exchanged, covers `U`. -/
theorem cover [FiniteDimensional ℝ U] {r : ι → U} {T : Finset (Finset ι)} (h0 : T.Nonempty) (hn : ∀ c ∈ T, c.card = Module.finrank ℝ U) (hu : Uq r T)
    (hf : ∀ c ∈ T, ∀ a ∈ c, ∃ c' ∈ T, c' ≠ c ∧ ∀ b ∈ c, b ≠ a → b ∈ c') (v : U) : ∃ c ∈ T, v ∈ F75.coneOf r c := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let Φ : Finset (Finset ι) := T.biUnion Finset.powerset
  have hΦ : ∀ s, s ∈ Φ ↔ ∃ c ∈ T, s ⊆ c := fun s => by simp only [Φ, Finset.mem_biUnion, Finset.mem_powerset]
  have hfac : ∀ s, s ∈ facets Φ ↔ s ∈ T := by
    intro s
    unfold facets
    rw [Finset.mem_filter, hΦ]
    constructor
    · rintro ⟨⟨c, hc, hs⟩, h⟩
      rw [h c ((hΦ c).2 ⟨c, hc, le_rfl⟩) hs]; exact hc
    · intro hs
      refine ⟨⟨s, hs, le_rfl⟩, fun t ht hst => ?_⟩
      obtain ⟨c, hc, htc⟩ := (hΦ t).1 ht
      have : s = c := Finset.eq_of_subset_of_card_le (hst.trans htc) (by rw [hn s hs, hn c hc])
      exact Finset.Subset.antisymm hst (by rw [this]; exact htc)
  obtain ⟨c0, hc0⟩ := h0
  have hpt : ∀ c ∈ T, ∀ s ⊆ c, ∑ z ∈ c0, r z ∈ F75.coneOf r s → c0 ⊆ s := by
    rintro c hc s hs ⟨l, hl, he⟩ z hz
    have h1 := uq2 hu hc0 hc (Finset.subset_union_left (s₂ := c)) (Finset.subset_union_right (s₁ := c0)) (c := fun z => if z ∈ c0 then 1 else 0) (c' := fun z => if z ∈ s then l z else 0)
      (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs with h; exacts [hl z h, le_rfl]) (fun z h => if_neg h) (fun z h => if_neg fun h' => h (hs h')) (by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left, Finset.inter_eq_right.2 (hs.trans Finset.subset_union_right), he, sub_self])
    have h2 := congrFun h1 z
    rw [if_pos hz] at h2
    by_contra h3
    rw [if_neg h3] at h2; exact one_ne_zero h2
  have hsep : ∀ c ∈ T, ∀ a ∈ c, ∀ c' ∈ T, c' ≠ c → (∀ b ∈ c, b ≠ a → b ∈ c') → ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (r a) = 1 ∧ (∀ b ∈ c, b ≠ a → ℓ (r b) = 0) ∧ ∀ b ∈ c', b ∉ c → ℓ (r b) < 0 := by
    intro c hc a ha c' hc' hne hs
    obtain ⟨ℓ, h1, h2, h3⟩ := crd (uq_li hu hc) (hn c hc) ha
    refine ⟨ℓ, h1, h2, fun x hx hxc => ?_⟩
    obtain ⟨g, k1, k2, k3⟩ := h3 (r x)
    rw [← k3]; exact side hu hc hc' hs hx hxc k1 k2
  have huni : ∀ c ∈ T, ∀ a ∈ c, ∀ c1 ∈ T, ∀ c2 ∈ T, c1 ≠ c → c2 ≠ c → (∀ b ∈ c, b ≠ a → b ∈ c1) → (∀ b ∈ c, b ≠ a → b ∈ c2) → c1 = c2 := by
    intro c hc a ha c1 hc1 c2 hc2 hn1 hn2 hs1 hs2
    obtain ⟨x, hx, hxc⟩ := new_ray (by rw [hn c1 hc1, hn c hc]) hn1
    obtain ⟨y, hy, hyc⟩ := new_ray (by rw [hn c2 hc2, hn c hc]) hn2
    obtain ⟨ℓ, -, -, h3⟩ := crd (uq_li hu hc) (hn c hc) ha
    obtain ⟨g, k1, k2, -⟩ := h3 (r x)
    obtain ⟨g', k1', k2', -⟩ := h3 (r y)
    have k3 := side hu hc hc1 hs1 hx hxc k1 k2
    have k3' := side hu hc hc2 hs2 hy hyc k1' k2'
    let k : ι → ℝ := fun z => -g' a * g z + g a * g' z
    have ka : k a = 0 := by simp only [k]; ring
    have kc : ∀ z, z ∉ c → k z = 0 := fun z hz => by simp only [k]; rw [k1 z hz, k1' z hz]; ring
    have hxy : x = y := by
      by_contra hxy
      set S := c ∪ (c1 ∪ c2) with hS
      have s0 : c ⊆ S := Finset.subset_union_left
      have s1 : c1 ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
      have s2 : c2 ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
      have hk : ∀ (c' : Finset ι), (∀ b ∈ c, b ≠ a → b ∈ c') → ∀ z, z ∉ c' → k z = 0 := fun c' hs z hz => by
        by_cases h : z ∈ c
        · by_cases hza : z = a
          · rw [hza]; exact ka
          · exact absurd (hs z h hza) hz
        · exact kc z h
      have h4 := uq2 hu hc1 hc2 s1 s2 (c := fun z => (if z = x then -g' a else 0) + max (-k z) 0) (c' := fun z => (if z = y then -g a else 0) + max (k z) 0)
        (fun z => add_nonneg (by split_ifs <;> linarith) (le_max_right _ _)) (fun z => add_nonneg (by split_ifs <;> linarith) (le_max_right _ _))
        (fun z hz => by rw [if_neg (fun e : z = x => hz (e ▸ hx)), hk c1 hs1 z hz, neg_zero, max_self, add_zero])
        (fun z hz => by rw [if_neg (fun e : z = y => hz (e ▸ hy)), hk c2 hs2 z hz, max_self, add_zero]) (by
          have e : ∀ z, ((if z = x then -g' a else 0) + max (-k z) 0 - ((if z = y then -g a else 0) + max (k z) 0)) • r z =
              (if z = x then -g' a else 0) • r z - (if z = y then -g a else 0) • r z - (-g' a • (g z • r z) + g a • (g' z • r z)) := fun z => by
            rw [smul_smul, smul_smul, ← add_smul, ← sub_smul, ← sub_smul]; congr 1; have := pm (k z); simp only [k] at this ⊢; linarith
          rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← sum_ext s0 k1, ← sum_ext s0 k1', ← k2, ← k2']
          simp only [ite_smul, zero_smul]
          rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (s1 hx), if_pos (s2 hy)]
          module)
      have h5 := congrFun h4 x
      rw [if_pos rfl, if_neg hxy, kc x hxc, neg_zero, max_self] at h5
      linarith
    subst hxy
    have hI : ∀ c' ∈ T, x ∈ c' → (∀ b ∈ c, b ≠ a → b ∈ c') → insert x (c.erase a) = c' := fun c' hc' hx' hs => by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hx'
        · exact hs z (Finset.mem_erase.1 hz).2 (Finset.mem_erase.1 hz).1
      · rw [Finset.card_insert_of_notMem (fun h => hxc (Finset.mem_erase.1 h).2), Finset.card_erase_of_mem ha, hn c' hc', hn c hc]; omega
    rw [← hI c1 hc1 hx hs1, hI c2 hc2 hy hs2]
  have hcert : F76.FanCert (⊤ : Submodule ℝ U) r Φ :=
    { complex := ⟨(hΦ ∅).2 ⟨c0, hc0, Finset.empty_subset _⟩, fun s hs t ht => by
        obtain ⟨c, hc, hsc⟩ := (hΦ s).1 hs
        exact (hΦ t).2 ⟨c, hc, ht.trans hsc⟩⟩
      card_eq := fun c hc => by rw [finrank_top]; exact hn c ((hfac c).1 hc)
      indep := fun c hc => uq_li hu ((hfac c).1 hc)
      mem := fun _ _ _ _ => Submodule.mem_top
      closed := fun c hc a ha => by
        have hc := (hfac c).1 hc
        obtain ⟨c', h1, h2, h3⟩ := hf c hc a ha
        refine ⟨c', ⟨(hfac c').2 h1, h2, fun z hz => h3 z (Finset.mem_erase.1 hz).2 (Finset.mem_erase.1 hz).1⟩, ?_⟩
        rintro d ⟨k1, k2, k3⟩
        exact huni c hc a ha d ((hfac d).1 k1) c' h1 k2 h2 (fun b hb hne => k3 (Finset.mem_erase.2 ⟨hne, hb⟩)) h3
      sep := fun c hc a ha c' hc' hne hs => by
        obtain ⟨ℓ, h1, h2, h3⟩ := hsep c ((hfac c).1 hc) a ha c' ((hfac c').1 hc') hne (fun b hb hne => hs (Finset.mem_erase.2 ⟨hne, hb⟩))
        exact ⟨ℓ, h1, fun b hb => h2 b (Finset.mem_erase.1 hb).2 (Finset.mem_erase.1 hb).1, h3⟩
      p := ∑ z ∈ c0, r z
      p_mem := Submodule.mem_top
      p_generic := fun c hc s hs hp => by
        have hc := (hfac c).1 hc
        have h1 := Finset.card_le_card (hpt c hc s hs.1 hp)
        have h2 := Finset.card_lt_card hs
        rw [hn c hc] at h2; rw [hn c0 hc0] at h1; omega
      cover := ⟨c0, ⟨(hfac c0).2 hc0, fun _ => 1, fun _ _ => zero_le_one, by simp only [one_smul]⟩, fun c hc => by
        have hc1 := (hfac c).1 hc.1
        exact (Finset.eq_of_subset_of_card_le (hpt c hc1 c le_rfl hc.2) (by rw [hn c hc1, hn c0 hc0])).symm⟩ }
  obtain ⟨c, h1, h2⟩ := F78.FanPlug.fanCert_plug.2.1 U ι ⊤ r Φ hcert v Submodule.mem_top
  exact ⟨c, (hfac c).1 h1, h2⟩

/-- **The flip in a complete simplicial fan**: a cone of full dimension and a ray of it; another cone of full dimension contains the other rays. -/
theorem ridge [FiniteDimensional ℝ U] [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)} (hF : F75.IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    (hp : ∀ c ∈ Φ, ∃ σ ∈ Φ, σ.card = Module.finrank ℝ U ∧ c ⊆ σ) {c : Finset ι} (hc : c ∈ Φ) (hn : c.card = Module.finrank ℝ U) {a : ι} (ha : a ∈ c) :
    ∃ c' ∈ Φ, c'.card = Module.finrank ℝ U ∧ c' ≠ c ∧ ∀ b ∈ c, b ≠ a → b ∈ c' := by
  classical
  have h0 : ∀ g : ι → ℝ, ∑ z ∈ c, g z • r z = 0 → ∀ z ∈ c, g z = 0 := fun g hg z hz => by
    have h := linearIndependent_iff'.1 (hF.2.2.1 c hc) Finset.univ (fun x => g x) (by rw [Finset.sum_coe_sort c fun z => g z • r z]; exact hg) ⟨z, hz⟩ (Finset.mem_univ _)
    exact h
  obtain ⟨ε₀, he0, he⟩ := F76.Coord.eps_avoid (ρ := r) (Φ := Φ.filter fun σ => σ.card = Module.finrank ℝ U ∧ ∑ z ∈ c, (if z = a then (0 : ℝ) else 1) • r z ∉ F75.coneOf r σ)
    (∑ z ∈ c, (if z = a then (0 : ℝ) else 1) • r z) (-r a) (fun σ hσ => hF.2.2.1 σ (Finset.mem_filter.1 hσ).1) (fun σ hσ => (Finset.mem_filter.1 hσ).2.1) (fun σ hσ => (Finset.mem_filter.1 hσ).2.2)
  have h1 := he (ε₀ / 2) (by linarith) (by linarith)
  have e1 : ∑ z ∈ c, (if z = a then (0 : ℝ) else 1) • r z + (ε₀ / 2) • -r a = ∑ z ∈ c, (if z = a then -(ε₀ / 2) else 1) • r z := by
    have : ∀ z, (if z = a then -(ε₀ / 2) else (1 : ℝ)) • r z = (if z = a then (0 : ℝ) else 1) • r z + if z = a then (ε₀ / 2) • -r z else 0 := fun z => by
      split_ifs
      · rw [zero_smul, zero_add, smul_neg, neg_smul]
      · rw [add_zero]
    rw [Finset.sum_congr rfl fun z _ => this z, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ha]
  obtain ⟨c1, hc1, l1, hl1, e2⟩ := hF.2.2.2.2 (∑ z ∈ c, (if z = a then (0 : ℝ) else 1) • r z + (ε₀ / 2) • -r a) Submodule.mem_top
  obtain ⟨σ, hσ, hσn, hs⟩ := hp c1 hc1
  have h2 : ∑ z ∈ c, (if z = a then (0 : ℝ) else 1) • r z + (ε₀ / 2) • -r a ∈ F75.coneOf r σ := F76.Coord.coneOf_mono hs ⟨l1, hl1, e2⟩
  have h3 : ∑ z ∈ c, (if z = a then (0 : ℝ) else 1) • r z ∈ F75.coneOf r σ := by
    by_contra h; exact h1 σ (Finset.mem_filter.2 ⟨hσ, hσn, h⟩) h2
  refine ⟨σ, hσ, hσn, ?_, fun b hb hba => ?_⟩
  · rintro rfl
    obtain ⟨l, hl, e3⟩ := h2
    rw [e1] at e3
    have h4 := h0 (fun z => (if z = a then -(ε₀ / 2) else 1) - l z) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [e3, sub_self]) a ha
    rw [if_pos rfl] at h4
    have := hl a ha
    linarith
  · have h4 : ∑ z ∈ c, (if z = a then (0 : ℝ) else 1) • r z ∈ F75.coneOf r (c ∩ σ) := by
      rw [← hF.2.2.2.1 c hc σ hσ]
      exact ⟨⟨_, fun z _ => by split_ifs <;> norm_num, rfl⟩, h3⟩
    obtain ⟨l, hl, e3⟩ := h4
    by_contra hbσ
    have h5 := h0 (fun z => (if z = a then (0 : ℝ) else 1) - if z ∈ c ∩ σ then l z else 0) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [e3, sub_eq_zero]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left]) b hb
    rw [if_neg hba, if_neg (fun h => hbσ (Finset.mem_inter.1 h).2), sub_zero] at h5
    exact one_ne_zero h5

/-- **A small push**: for finitely many simplicial cones of full dimension there is `ε > 0` such that each of them that contains `p + ε d` contains `p`. -/
theorem push [FiniteDimensional ℝ U] {r : ι → U} (T : Finset (Finset ι)) (p d : U) (hl : ∀ c ∈ T, LinearIndependent ℝ (fun a : c => r (a : ι))) (hn : ∀ c ∈ T, c.card = Module.finrank ℝ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ T, p + ε • d ∈ F75.coneOf r c → p ∈ F75.coneOf r c := by
  classical
  obtain ⟨ε₀, he0, he⟩ := F76.Coord.eps_avoid (ρ := r) (Φ := T.filter fun c => p ∉ F75.coneOf r c) p d (fun c hc => hl c (Finset.mem_filter.1 hc).1) (fun c hc => hn c (Finset.mem_filter.1 hc).1)
    (fun c hc => (Finset.mem_filter.1 hc).2)
  refine ⟨ε₀ / 2, by linarith, fun c hc h => ?_⟩
  by_contra h1
  exact he (ε₀ / 2) (by linarith) (by linarith) c (Finset.mem_filter.2 ⟨hc, h1⟩) h

end Gen

section Adms
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm hst in
theorem c2_self {s : ℤ} {C : Finset (ℤ × B)} (hC : WCl χ m s C) : C2 χ C C := fun a ha b hb =>
  ⟨fun h => ((Cmp_def χ).1 hC.1).2 a ha b hb (by rintro rfl; have := ord_pos hM χ; omega) (by have := ord_pos hM χ; omega),
    fun h => ((Cmp_def χ).1 hC.1).2 b hb a ha (by rintro rfl; omega) h.le⟩

end Adms

section Fl
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the facet `{[a; l_a] : a ∈ D}` of a window form `D` -/
noncomputable def fc (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (D : Finset (ℤ × B)) : Set (Set ((ℤ × B) × (B →₀ ℝ))) := fac χ st m (orb χ st m D) 1 s

include hM hm hst in
theorem mem_fc {s : ℤ} {D : Finset (ℤ × B)} (hD : WCl χ m s D) (v : Cl) : v ∈ fc χ st m s D ↔ ∃ a ∈ D, v = cl χ st m a (lv χ a) := by
  have h : v ∈ fc χ st m s D ↔ ∃ a ∈ Wn χ m (orb χ st m D) s, v = cl χ st m a (ρ cs 1 (lv χ a)) := Iff.rfl
  rw [h, (wcl_cl hM χ hm hst hD).2]
  simp only [rho_one]

include hM hst in
theorem cl_win {s : ℤ} {x x' : ℤ × B} {y y' : V} (h : cl χ st m x y = cl χ st m x' y') (hx : s ≤ x.1 ∧ x.1 ≤ s + LL - 1) (hx' : s ≤ x'.1 ∧ x'.1 ≤ s + LL - 1) : x = x' := by
  obtain ⟨k, hk, -⟩ := (cl_iff hM χ hst).1 h
  exact win_ne hM χ hx hx' ⟨k, hk⟩

include hM hm hst in
/-- the facets linked with `{[a; l_a] : a ∈ C}`, for `C` with no place in the last `h` times of the window, are the facets of window forms with (c2) -/
theorem back {s : ℤ} {C : Finset (ℤ × B)} (hC : WCl χ m s C) (h0 : ∀ a ∈ C, a.1 ≤ s + LL - 1 - χ.order) {A : Set Cl} (hA : A ∈ Fcs χ st m) (hl : Linked χ st m (fc χ st m s C) A) :
    ∃ D, WCl χ m s D ∧ C2 χ C D ∧ A = fc χ st m s D := by
  obtain ⟨D, y, f, hy⟩ := fcs_ex hM χ hm hst hA
  have hC1 := (Cmp_def χ).1 hC.1
  have key : ∀ a ∈ C, ∀ b ∈ Wn χ m D s, (χ.order + 1 ≤ b.1 - a.1 → bk χ a b = 0) ∧ (b.1 < a.1 → bk χ b a = 0) ∧ ip M (lv χ a) (y b) = ip M (lv χ a) (lv χ b) := by
    intro a ha b hb
    have b1 := (mem_Wn χ).1 hb
    refine c2_pair hM χ hm hst (hC1.1 a ha).1 (hy.clu.1.pl b b1.1) (hC1.1 a ha).2 b1.2 (hl _ ((mem_fc hM χ hm hst hC _).2 ⟨a, ha, rfl⟩) _ ((hy.vec _).2 ⟨b, b1.1, rfl⟩)) fun h1 h2 => ?_
    have := h0 a ha
    omega
  have hyl : ∀ b ∈ Wn χ m D s, y b = lv χ b := by
    intro b hb
    refine ip_ext cs fun w => ?_
    obtain ⟨c, rfl⟩ := w_span hM χ hm hst hC w
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, ip_symm _ (lv χ a), (key a ha b hb).2.2, ip_symm (lv χ a)]
  have hD : WCl χ m s (Wn χ m D s) := ⟨Wn_Cmp hM χ hy.clu.1 s, cl_card hM χ hm hst hy.clu s⟩
  refine ⟨Wn χ m D s, hD, fun a ha b hb => ⟨(key a ha b hb).1, (key a ha b hb).2.1⟩, ?_⟩
  ext v
  rw [mem_fc hM χ hm hst hD, fct_fac hM χ hm hst hy s]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, by rw [← hy.el s a ha, hyl a ha]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, by rw [← hy.el s a ha, hyl a ha]⟩

include hM hm hst in
theorem fc_mem {s : ℤ} {D : Finset (ℤ × B)} (hD : WCl χ m s D) : fc χ st m s D ∈ Fcs χ st m := fac_mem hM χ hm hst (wcl_cl hM χ hm hst hD).1 1 s

include hM hm hst in
theorem fc_lk {s : ℤ} {C D : Finset (ℤ × B)} (hC : WCl χ m s C) (hD : WCl χ m s D) (h : C2 χ C D) : Linked χ st m (fc χ st m s C) (fc χ st m s D) :=
  linked_of hM χ hm hst (wcl_cl hM χ hm hst hC).1 (wcl_cl hM χ hm hst hD).1 (by rw [(wcl_cl hM χ hm hst hC).2, (wcl_cl hM χ hm hst hD).2]; exact h) 1

attribute [local instance] ordCl in
include hM hst in
/-- **The flip** (Lemma 6 of the hand proof), at a level `m ≥ 2`, for `C` with no place in the last `h` times of the window -/
theorem flip (hm2 : 2 ≤ m) {s : ℤ} {C : Finset (ℤ × B)} (hC : WCl χ m s C) (h0 : ∀ a ∈ C, a.1 ≤ s + LL - 1 - χ.order) {D : Finset (ℤ × B)} (hD : WCl χ m s D) (h2 : C2 χ C D)
    {b : ℤ × B} (hb : b ∈ D) : ∃ D1, WCl χ m s D1 ∧ C2 χ C D1 ∧ D1 ≠ D ∧ ∀ x ∈ D, x ≠ b → x ∈ D1 := by
  have hm : 1 ≤ m := by omega
  have hA := fc_mem hM χ hm hst hC
  have hBm := fc_mem hM χ hm hst hD
  have hAB := fc_lk hM χ hm hst hC hD h2
  obtain ⟨⟨Φ, h3, h4⟩, h5⟩ := lksph_fan hM χ hm2 hst hA
  have hfin : ∀ {A' : Set Cl}, A' ∈ Fcs χ st m → Linked χ st m (fc χ st m s C) A' → ∃ σ ∈ Φ, σ.card = Module.finrank ℝ ((V × V) ⧸ Submodule.span ℝ (rv χ m false '' fc χ st m s C)) ∧ (σ : Set Cl) = A' := by
    intro A' k1 k2
    have k4 := fcs_fin hM χ hm hst k1
    have e : (k4.toFinset : Set Cl) = A' := k4.coe_toFinset
    exact ⟨k4.toFinset, (h3 _).2 (by rw [e]; exact ⟨A', k1, k2, le_rfl⟩), by rw [← Set.ncard_coe_finset, e, h5]; exact fcs_card hM χ hm2 hst k1, e⟩
  obtain ⟨c, hc, hcn, hcB⟩ := hfin hBm hAB
  have hbc : cl χ st m b (lv χ b) ∈ c := by rw [← Finset.mem_coe, hcB]; exact (mem_fc hM χ hm hst hD _).2 ⟨b, hb, rfl⟩
  obtain ⟨c', hc', hn', hne, hs⟩ := ridge h4 (fun c hc => by
    obtain ⟨A', k1, k2, k3⟩ := (h3 c).1 hc
    obtain ⟨σ, k4, k5, k6⟩ := hfin k1 k2
    exact ⟨σ, k4, k5, fun v hv => by rw [← Finset.mem_coe, k6]; exact k3 hv⟩) hc hcn hbc
  obtain ⟨k1, k2⟩ : (c' : Set Cl) ∈ Fcs χ st m ∧ Linked χ st m (fc χ st m s C) c' := by
    have := (Set.ext_iff.1 (lk_top hM χ hm2 hst (A := fc χ st m s C)) (c' : Set Cl)).2 ⟨(h3 c').1 hc', by rw [Set.ncard_coe_finset, hn', h5]⟩
    exact this
  obtain ⟨D1, g1, g2, g3⟩ := back hM χ hm hst hC h0 k1 k2
  have w := ((Cmp_def χ).1 hD.1).1
  have w1 := ((Cmp_def χ).1 g1.1).1
  refine ⟨D1, g1, g2, ?_, fun x hx hxb => ?_⟩
  · rintro rfl
    exact hne (Finset.coe_injective (by rw [g3, hcB]))
  · have k3 : cl χ st m x (lv χ x) ∈ c' := by
      refine hs _ ?_ fun e => hxb (cl_win hM χ hst e (w x hx).2 (w b hb).2)
      rw [← Finset.mem_coe, hcB]; exact (mem_fc hM χ hm hst hD _).2 ⟨x, hx, rfl⟩
    rw [← Finset.mem_coe, g3] at k3
    obtain ⟨x', hx', e⟩ := (mem_fc hM χ hm hst g1 _).1 k3
    rw [cl_win hM χ hst e (w x hx).2 (w1 x' hx').2]; exact hx'

/-- the full members of `Δ(C)` in the window `[s, s + L)` -/
noncomputable def Fm (χ : Bicolouring cs) (m : ℕ) (s : ℤ) (C : Finset (ℤ × B)) : Finset (Finset (ℤ × B)) :=
  ((Finset.Icc s (s + Lp χ m - 1) ×ˢ Finset.univ).powerset).filter fun D => WCl χ m s D ∧ C2 χ C D

theorem mem_Fm {s : ℤ} {C D : Finset (ℤ × B)} : D ∈ Fm χ m s C ↔ WCl χ m s D ∧ C2 χ C D := by
  unfold Fm
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun x hx => ?_, h⟩⟩
  have := (((Cmp_def χ).1 h.1.1).1 x hx).2
  exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 this, Finset.mem_univ _⟩

include hM hm hst in
theorem Fm_uq {s : ℤ} {C : Finset (ℤ × B)} (hC : WCl χ m s C) : Uq (lv χ) (Fm χ m s C) := fun F hF F' hF' c c' h0 h0' h1 h1' he =>
  uniq hM χ hm hst hC ((del_iff χ).2 ⟨((mem_Fm χ).1 hF).1.1, ((mem_Fm χ).1 hF).2⟩) ((del_iff χ).2 ⟨((mem_Fm χ).1 hF').1.1, ((mem_Fm χ).1 hF').2⟩) h0 h0' h1 h1' he

theorem fr_V : Module.finrank ℝ V = Fintype.card B := Module.finrank_finsupp_self ℝ

include hM hst in
/-- **The complete fan in `V`** (Proposition 7): the cones of the full members cover `V` -/
theorem fan_cover (hm2 : 2 ≤ m) {s : ℤ} {C : Finset (ℤ × B)} (hC : WCl χ m s C) (h0 : ∀ a ∈ C, a.1 ≤ s + LL - 1 - χ.order) (v : V) : ∃ D ∈ Fm χ m s C, v ∈ F75.coneOf (lv χ) D := by
  have hm : 1 ≤ m := by omega
  refine cover ⟨C, (mem_Fm χ).2 ⟨hC, c2_self hM χ hm hst hC⟩⟩ (fun D hD => ?_) (Fm_uq hM χ hm hst hC) (fun D hD b hb => ?_) v
  · rw [fr_V]; exact ((mem_Fm χ).1 hD).1.2
  · obtain ⟨D1, h1, h2, h3, h4⟩ := flip hM χ hst hm2 hC h0 ((mem_Fm χ).1 hD).1 ((mem_Fm χ).1 hD).2 hb
    exact ⟨D1, (mem_Fm χ).2 ⟨h1, h2⟩, h3, h4⟩

include hM hst in
/-- **The completion stays in the short window** (the claim in the proof of Theorem 8) -/
theorem compl (hm2 : 2 ≤ m) {s : ℤ} {C F : Finset (ℤ × B)} (hC : WCl χ m s C) (h0 : ∀ a ∈ C, a.1 ≤ s + LL - 1 - χ.order) (hF : Cmp χ m s F) (h2 : C2 χ C F)
    (hF0 : ∀ x ∈ F, x.1 ≤ s + LL - 1 - χ.order) : ∃ D, F ⊆ D ∧ WCl χ m s D ∧ C2 χ C D ∧ ∀ x ∈ D, x.1 ≤ s + LL - 1 - χ.order := by
  have hm : 1 ≤ m := by omega
  have hCD : Del χ m s C C := (del_iff χ).2 ⟨hC.1, c2_self hM χ hm hst hC⟩
  have hFD : Del χ m s C F := (del_iff χ).2 ⟨hF, h2⟩
  obtain ⟨ε, hε0, he⟩ := push (r := lv χ) (Fm χ m s C) (∑ x ∈ F, lv χ x) (∑ a ∈ C, lv χ a) (fun D hD => uq_li (Fm_uq hM χ hm hst hC) hD) (fun D hD => by rw [fr_V]; exact ((mem_Fm χ).1 hD).1.2)
  obtain ⟨D, hD, hp⟩ := fan_cover hM χ hst hm2 hC h0 (∑ x ∈ F, lv χ x + ε • ∑ a ∈ C, lv χ a)
  have hp0 : ∑ x ∈ F, lv χ x ∈ F75.coneOf (lv χ) D := he D hD hp
  obtain ⟨hD1, hD2⟩ := (mem_Fm χ).1 hD
  have hDD : Del χ m s C D := (del_iff χ).2 ⟨hD1.1, hD2⟩
  have hFDs : F ⊆ D := by
    obtain ⟨l, hl, e⟩ := hp0
    have hu := uniq hM χ hm hst hC hFD hDD (c := fun z => if z ∈ F then 1 else 0) (c' := fun z => if z ∈ D then l z else 0)
      (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs with h; exacts [hl z h, le_rfl]) (fun z h => if_neg h) (fun z h => if_neg h) (by
        have k1 : ∑ z ∈ F, (if z ∈ F then (1 : ℝ) else 0) • lv χ z = ∑ x ∈ F, lv χ x := Finset.sum_congr rfl fun z hz => by rw [if_pos hz, one_smul]
        rw [k1, e]
        exact Finset.sum_congr rfl fun z hz => by rw [if_pos hz])
    intro x hx
    by_contra hn
    have := congrFun hu x
    rw [if_pos hx, if_neg hn] at this
    exact one_ne_zero this
  refine ⟨D, hFDs, hD1, hD2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨b0, hb0, hlt⟩ := hcon
  obtain ⟨b, hb, hmax⟩ := D.exists_max_image (fun z => z.1) ⟨b0, hb0⟩
  have hbt : s + LL - 1 - χ.order < b.1 := lt_of_lt_of_le hlt (hmax b0 hb0)
  have hDp := (Cmp_def χ).1 hD1.1
  -- the functional `ψ_b(v) = ⟨(1 - g) v, l_b⟩`
  let ψ : V →ₗ[ℝ] ℝ := (ip M).flip (lv χ b) ∘ₗ (LinearMap.id - ρ cs gg)
  have hψ : ∀ z, IsPl χ z → ψ (lv χ z) = bk χ z b := fun z hz => by
    simp only [ψ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.flip_apply]
    unfold bk; rw [dl hM χ hz]
  obtain ⟨l, hl, e⟩ := hp
  have e1' := congrArg ψ e
  rw [map_add, map_smul, map_sum, map_sum, map_sum] at e1'
  have k1 : ∑ x ∈ F, ψ (lv χ x) = 0 := Finset.sum_eq_zero fun x hx => by
    rw [hψ x (hFD.2 x hx).1]
    exact hDp.2 x (hFDs hx) b hb (by rintro rfl; have := hF0 x hx; omega) (hmax x (hFDs hx))
  have k2 : ∑ z ∈ D, ψ (l z • lv χ z) = l b := by
    rw [Finset.sum_eq_single b]
    · rw [map_smul, hψ b (hDp.1 b hb).1, e1 hM χ rfl, if_pos rfl, smul_eq_mul, mul_one]
    · intro z hz hzb
      rw [map_smul, hψ z (hDp.1 z hz).1, hDp.2 z hz b hb hzb (hmax z hz), smul_zero]
    · exact fun h => absurd hb h
  have k3 : ∀ a ∈ C, ψ (lv χ a) ≤ 0 := fun a ha => by
    rw [hψ a (hCD.2 a ha).1]
    exact (sign hM χ hm hst hC (hDD.2 b hb) (hCD.2 a ha) (by have := h0 a ha; omega)).1
  have k4 : ∑ a ∈ C, ψ (lv χ a) < 0 := by
    refine lt_of_le_of_ne (Finset.sum_nonpos k3) fun h => ?_
    have h5 := (Finset.sum_eq_zero_iff_of_nonpos k3).1 h
    obtain ⟨h6, h7⟩ := wcl_cl hM χ hm hst hC
    have h8 : ∀ v : V, ip M v (lv χ b) = 0 := by
      intro v
      obtain ⟨c, rfl⟩ := d_span hM χ hm hst h6 s v
      rw [h7, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun a ha => ?_
      have h9 := h5 a ha
      rw [hψ a (hCD.2 a ha).1] at h9
      unfold bk at h9
      rw [map_smul, LinearMap.smul_apply, h9, smul_zero]
    have h9 := e1 hM χ (rfl : b.1 = b.1)
    unfold bk at h9
    rw [h8, if_pos rfl] at h9
    exact absurd h9 (by norm_num)
  rw [k1, k2, zero_add, smul_eq_mul] at e1'
  have := hl b hb
  have := mul_neg_of_pos_of_neg hε0 k4
  linarith

include hM hm hst in

theorem flagcut (s : ℤ) : FLAGCUT χ m s := by
  intro C F hC hF h2
  have hC1 := (Cmp_def χ).1 hC.1
  have hh := ord_pos hM χ
  have hLs := Lp_succ χ (m := m)
  have huf : ∀ x : ℤ × B, (up χ st x).1 = x.1 + χ.order := fun x => rfl
  have hdf : ∀ x : ℤ × B, (dn χ st x).1 = x.1 - χ.order := fun x => rfl
  have hup : ∀ G : Finset (ℤ × B), Cmp χ m s G → Cmp χ (m + 1) (s + χ.order) (G.image (up χ st)) ∧ ∀ x ∈ G.image (up χ st), x.1 ≤ s + χ.order + Lp χ (m + 1) - 1 - χ.order := by
    intro G hG
    have hG := (Cmp_def χ).1 hG
    refine ⟨(Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      have := hG.1 z hz
      refine ⟨up_pl' hM χ hst this.1, ?_, ?_⟩ <;> rw [huf] <;> omega
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rw [bk_up hM χ hst]
      rw [huf, huf] at hle
      exact hG.2 z hz w hw (fun e => hne (by rw [e])) (by omega)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      have := hG.1 z hz
      rw [huf]; omega
  have hC' : WCl χ (m + 1) (s + χ.order) (C.image (up χ st)) := ⟨(hup C hC.1).1, by
    rw [Finset.card_image_of_injective _ fun x y h => up_inj hM χ hst h]; exact hC.2⟩
  obtain ⟨D', h3, h4, h5, h6⟩ := compl hM χ hst (by omega : 2 ≤ m + 1) hC' (hup C hC.1).2 (hup F hF).1 (by
    intro a ha b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    have := h2 z hz w hw
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [bk_up hM χ hst] <;> rw [huf, huf] at h
    · exact this.1 (by omega)
    · exact this.2 (by omega)) (hup F hF).2
  have hD1 := (Cmp_def χ).1 h4.1
  refine ⟨D'.image (dn χ st), fun x hx => ?_, ⟨(Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩, ?_⟩, fun a ha b hb => ?_⟩
  · exact Finset.mem_image.2 ⟨_, h3 (Finset.mem_image_of_mem _ hx), dn_up hM χ hst x⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have a1 := hD1.1 z hz
    have a2 := h6 z hz
    refine ⟨dn_pl hM χ hst a1.1, ?_, ?_⟩ <;> rw [hdf] <;> omega
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    rw [bk_dn hM χ hst]
    rw [hdf, hdf] at hle
    exact hD1.2 z hz w hw (fun e => hne (by rw [e])) (by omega)
  · rw [Finset.card_image_of_injective _ fun x y h => dn_inj hM χ hst h]; exact h4.2
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    have := h5 _ (Finset.mem_image_of_mem _ ha) w hw
    have e1' : bk χ a (dn χ st w) = bk χ (up χ st a) w := by rw [← bk_up hM χ hst a, up_dn hM χ hst]
    have e2' : bk χ (dn χ st w) a = bk χ w (up χ st a) := by rw [← bk_up hM χ hst _ a, up_dn hM χ hst]
    rw [huf] at this
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hdf] at h
    · rw [e1']; exact this.1 (by omega)
    · rw [e2']; exact this.2 (by omega)

end Fl

section Co
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm hst in
/-- window forms with (c2) give facets that are cut at the start of the window -/
theorem cut_of {s : ℤ} {C D : Set (ℤ × B)} (hC : IsCl χ st m C) (hD : IsCl χ st m D) (h : C2 χ (Wn χ m C s) (Wn χ m D s)) (g g' : W) :
    CutAt χ st m (fac χ st m C g s) (fac χ st m D g' s) s := by
  rintro a b ⟨ha, y, a1, ha1, e⟩ ⟨hb, y', b1, hb1, e'⟩ h1 h2 h3
  have hLh := h_le hM χ hm
  have hh := ord_pos hM χ
  have wa := (mem_Wn χ).1 ha1
  have wb := (mem_Wn χ).1 hb1
  obtain ⟨k, hk, -⟩ := (cl_iff hM χ hst).1 e
  obtain ⟨j, hj, -⟩ := (cl_iff hM χ hst).1 e'
  have hbb : b = b1 := win_ne hM χ (s := s) (by omega) wb.2 ⟨j, hj⟩
  have haa : shk χ st m 1 a = a1 := win_ne hM χ (s := s) (by rw [sh_fst']; omega) wa.2 (SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) ⟨k, hk⟩)
  subst hbb
  have h4 := (h a1 ha1 b hb1).2 (by rw [← haa, sh_fst']; omega)
  rw [← haa] at h4
  exact (e4' hM χ hm hst hb ha).1 h4

include hM hm hst in
/-- the columns of `G` are the vectors `l_b`, for the entry without the sign and for the entry with it -/
theorem hcol {s : ℤ} {C D : Set (ℤ × B)} {G : ℤ × B → ℤ × B → ℝ} (hC : IsCl χ st m C) (hD : IsCl χ st m D) (h : C2 χ (Wn χ m C s) (Wn χ m D s)) (hG : IsG χ m C D G) :
    ∀ b ∈ Wn χ m D s, ∑ a ∈ Wn χ m C s, SMALLROWS.colG χ st m C G a b • lv χ a = lv χ b ∧ ∑ a ∈ Wn χ m C s, colGsg χ st m C G a b • lv χ a = lv χ b := by
  have hCw : WCl χ m s (Wn χ m C s) := ⟨Wn_Cmp hM χ hC.1 s, cl_card hM χ hm hst hC s⟩
  have hDD : Del χ m s (Wn χ m C s) (Wn χ m D s) := (del_iff χ).2 ⟨Wn_Cmp hM χ hD.1 s, h⟩
  intro b hb
  have b1 := (mem_Wn χ).1 hb
  obtain ⟨P, hP, hs⟩ := support hM χ hm hst hCw (hDD.2 b hb)
  set Wb := Wn χ m C (b.1 - LL + 1) with hWb
  have hh := ord_pos hM χ
  have hhL := h_le hM χ hm
  have hin : ∀ a ∈ Wn χ m C s, P a ≠ 0 → a ∈ Wb := fun a ha hne => by
    have := hs a ha hne
    exact (mem_Wn χ).2 ⟨((mem_Wn χ).1 ha).1, by omega, by omega⟩
  have e1' : lv χ b = ∑ a ∈ Wb, G a b • lv χ a :=
    d_to_l hM χ hm hst (hD.1.pl b b1.1) (fun a ha => hC.1.pl a ((mem_Wn χ).1 ha).1) (fun a => G a b) (hG b b1.1)
  have e2' : lv χ b = ∑ a ∈ Wb, (if a ∈ Wn χ m C s then P a else 0) • lv χ a := by
    rw [hP, ← Finset.sum_filter_ne_zero (s := Wn χ m C s)]
    rw [← Finset.sum_filter_ne_zero (s := Wb)]
    refine Finset.sum_congr ?_ fun a ha => ?_
    · ext a
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hin a h1 fun h0 => h2 (by rw [h0, zero_smul]), by rw [if_pos h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : a ∈ Wn χ m C s
        · rw [if_pos h3] at h2; exact ⟨h3, h2⟩
        · rw [if_neg h3, zero_smul] at h2; exact absurd rfl h2
    · have h3 : a ∈ Wn χ m C s := by
        by_contra h3
        have h4 := (Finset.mem_filter.1 ha).2
        rw [if_neg h3, zero_smul] at h4; exact h4 rfl
      rw [if_pos h3]
  have e3' : ∀ a ∈ Wb, G a b = if a ∈ Wn χ m C s then P a else 0 := fun a ha => by
    have := l_zero hM χ (Wn_Cmp hM χ hC.1 _) (fun a => G a b - if a ∈ Wn χ m C s then P a else 0) (by
      simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hWb, ← e1', ← e2', sub_self]) a ha
    exact sub_eq_zero.1 this
  have key : ∀ a ∈ Wn χ m C s, SMALLROWS.colG χ st m C G a b = P a ∧ colGsg χ st m C G a b = P a := fun a ha => by
    have a1 := (mem_Wn χ).1 ha
    unfold SMALLROWS.colG colGsg
    by_cases h1 : a ∈ Wb
    · rw [if_pos h1, if_pos h1, e3' a h1, if_pos ha]; exact ⟨rfl, rfl⟩
    · have h0 : P a = 0 := by by_contra hne; exact h1 (hin a ha hne)
      have h3 : ¬ a.1 ≤ b.1 := fun h3 => h1 ((mem_Wn χ).2 ⟨a1.1, by omega, h3.trans (by omega)⟩)
      have h4 : shk χ st m (-1) a ∈ Wb := (mem_Wn χ).2 ⟨hC.1.sh a a1.1 _, by rw [sh_fst']; omega, by rw [sh_fst']; omega⟩
      have h5 : shk χ st m (-1) a ∉ Wn χ m C s := fun h5 => by
        have := ((mem_Wn χ).1 h5).2.1
        rw [sh_fst'] at this; omega
      rw [if_neg h1, if_neg h1, e3' _ h4, if_neg h5, h0]; exact ⟨rfl, mul_zero _⟩
  constructor
  · rw [hP]; exact Finset.sum_congr rfl fun a ha => by rw [(key a ha).1]
  · rw [hP]; exact Finset.sum_congr rfl fun a ha => by rw [(key a ha).2]

include hM hm hst in
/-- one facet `A'` over `D`, one `G` and one `q` for both entries -/
theorem support_both (s : ℤ) : ∀ C, IsCl χ st m C → ∀ F, Del χ m s (Wn χ m C s) F →
    ∃ D g G, IsCl χ st m D ∧ Linked χ st m (fac χ st m C 1 s) (fac χ st m D g s) ∧ CutAt χ st m (fac χ st m C 1 s) (fac χ st m D g s) s ∧ IsG χ m C D G ∧
      ∃ q : ℤ × B → ℝ, (∀ b, 0 ≤ q b) ∧ ∑ x ∈ F, lv χ x = ∑ b ∈ Wn χ m D s, q b • ∑ a ∈ Wn χ m C s, SMALLROWS.colG χ st m C G a b • lv χ a ∧
        ∑ x ∈ F, lv χ x = ∑ b ∈ Wn χ m D s, q b • ∑ a ∈ Wn χ m C s, colGsg χ st m C G a b • lv χ a := by
  intro C hC F hF
  have hCw : WCl χ m s (Wn χ m C s) := ⟨Wn_Cmp hM χ hC.1 s, cl_card hM χ hm hst hC s⟩
  obtain ⟨hF1, hF2⟩ := (del_iff χ).1 hF
  obtain ⟨Ds, h1, h2, h3⟩ := flagcut hM χ hm hst s (Wn χ m C s) F hCw hF1 hF2
  obtain ⟨h4, h5⟩ := wcl_cl hM χ hm hst h2
  have h6 : C2 χ (Wn χ m C s) (Wn χ m (orb χ st m Ds) s) := by rw [h5]; exact h3
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hC (orb χ st m Ds)
  have hc := hcol hM χ hm hst hC h4 h6 hG
  have h7 : ∀ f : ℤ × B → V, (∀ b ∈ Wn χ m (orb χ st m Ds) s, f b = lv χ b) →
      ∑ x ∈ F, lv χ x = ∑ b ∈ Wn χ m (orb χ st m Ds) s, (if b ∈ F then (1 : ℝ) else 0) • f b := fun f hf => by
    rw [Finset.sum_congr rfl fun b hb => congrArg (fun z => (if b ∈ F then (1 : ℝ) else 0) • z) (hf b hb), h5]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h1]
  exact ⟨orb χ st m Ds, 1, G, h4, linked_of hM χ hm hst hC h4 h6 1, cut_of hM χ hm hst hC h4 h6 1 1, hG, fun b => if b ∈ F then 1 else 0,
    fun b => by dsimp only; split_ifs <;> norm_num, h7 _ fun b hb => (hc b hb).1, h7 _ fun b hb => (hc b hb).2⟩

include hM hm hst in

theorem support_all (s : ℤ) : SUPPORTsg χ st m s := fun C hC F hF => by
  obtain ⟨D, g, G, h1, h2, h3, h4, q, h5, -, h6⟩ := support_both hM χ hm hst s C hC F hF
  exact ⟨D, g, G, h1, h2, h3, h4, q, h5, h6⟩

include hM hm hst in

theorem support_print (s : ℤ) : SMALLROWS.SUPPORT χ st m s := fun C hC F hF => by
  obtain ⟨D, g, G, h1, h2, h3, h4, q, h5, h6, -⟩ := support_both hM χ hm hst s C hC F hF
  exact ⟨D, g, G, h1, h2, h3, h4, q, h5, h6⟩

include hM hm hst in

theorem flags : FLAGS χ st m := by
  rintro A hA F ⟨A₀, hA₀, hFA⟩ hl s hs
  obtain ⟨C, y, f, hy⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨D₀, y₀, f₀, hy₀⟩ := fcs_ex hM χ hm hst hA₀
  let Fs : Finset (ℤ × B) := (Wn χ m D₀ s).filter fun b => cl χ st m b (y₀ b) ∈ F
  have hFs : ∀ b, b ∈ Fs ↔ b ∈ Wn χ m D₀ s ∧ cl χ st m b (y₀ b) ∈ F := fun b => Finset.mem_filter
  have key : ∀ a ∈ Wn χ m C s, ∀ b ∈ Fs, (χ.order + 1 ≤ b.1 - a.1 → bk χ a b = 0) ∧ (b.1 < a.1 → bk χ b a = 0) ∧ ip M (y a) (y₀ b) = ip M (lv χ a) (lv χ b) := by
    intro a ha b hb
    have a1 := (mem_Wn χ).1 ha
    have b0 := (hFs b).1 hb
    have b1 := (mem_Wn χ).1 b0.1
    have hpa := hy.clu.1.pl a a1.1
    have hpb := hy₀.clu.1.pl b b1.1
    have hA' : cl χ st m a (y a) ∈ A := (hy.vec _).2 ⟨a, a1.1, rfl⟩
    refine c2_pair hM χ hm hst hpa hpb a1.2 b1.2 (hl _ hA' _ b0.2) fun h1 h2 => ?_
    refine hs _ _ (lift_cl hM χ hm hst hpa hA' (-1)) ⟨hpb, _, b0.2⟩ ?_ b1.2.1 ?_ <;> rw [sh_fst'] <;> omega
  have hy0 : ∀ b ∈ Fs, y₀ b = ρ cs (f s) (lv χ b) := by
    intro b hb
    refine ip_ext cs fun w => ?_
    obtain ⟨c, hc⟩ := l_span hM χ hm hst hy.clu s (ρ cs (f s)⁻¹ w)
    have hw : w = ∑ a ∈ Wn χ m C s, c a • y a := by
      rw [← rho_inv' (cs := cs) (f s) w, hc, map_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hy.el _ a ha]
    rw [hw, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, ip_symm _ (y a), (key a ha b hb).2.2, ip_symm _ (y a), hy.el _ a ha, ip_rho]
  have hcF : Cmp χ m s Fs := by
    have := (Cmp_def χ).1 (Wn_Cmp hM χ hy₀.clu.1 s)
    exact (Cmp_def χ).2 ⟨fun x hx => this.1 x ((hFs x).1 hx).1, fun x hx z hz => this.2 x ((hFs x).1 hx).1 z ((hFs z).1 hz).1⟩
  obtain ⟨Ds, h1, h2, h3⟩ := flagcut hM χ hm hst s (Wn χ m C s) Fs ⟨Wn_Cmp hM χ hy.clu.1 s, cl_card hM χ hm hst hy.clu s⟩ hcF fun a ha b hb => ⟨(key a ha b hb).1, (key a ha b hb).2.1⟩
  obtain ⟨h4, h5⟩ := wcl_cl hM χ hm hst h2
  have h6 : C2 χ (Wn χ m C s) (Wn χ m (orb χ st m Ds) s) := by rw [h5]; exact h3
  refine ⟨fac χ st m (orb χ st m Ds) (f s) s, fac_mem hM χ hm hst h4 _ _, ?_, ?_, fun v hv => ?_⟩
  · rw [fct_fac hM χ hm hst hy s]
    exact linked_of hM χ hm hst hy.clu h4 h6 _
  · rw [fct_fac hM χ hm hst hy s]
    exact cut_of hM χ hm hst hy.clu h4 h6 _ _
  · obtain ⟨x, hx, rfl⟩ := (hy₀.vec v).1 (hFA hv)
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s x
    have e : cl χ st m x (y₀ x) = cl χ st m (shk χ st m k x) (y₀ (shk χ st m k x)) := by
      rw [tw_all hM χ hst hy₀.clu.1 hy₀.tw hx, cl_sh hM χ hst]
    have hb : shk χ st m k x ∈ Fs := (hFs _).2 ⟨(mem_Wn χ).2 ⟨hy₀.clu.1.sh x hx k, hk⟩, by rw [← e]; exact hv⟩
    exact ⟨_, by rw [h5]; exact h1 hb, by rw [e, hy0 _ hb]⟩

include hM hm hst in

theorem flagw : FLAGW χ st m := fun A hA F hF hl ⟨s, hs⟩ => by
  obtain ⟨A₁, h1, h2, -, h3⟩ := flags hM χ hm hst A hA F hF hl s hs
  exact ⟨A₁, h1, h2, h3⟩

include hM hm hst in
/-- no cut clause for a face with at most `m` vertices -/
theorem flagm : FLAGM χ st m := by
  rintro A hA F ⟨A₀, hA₀, hFA⟩ hl hj
  have hfin := (fcs_fin hM χ hm hst hA₀).subset hFA
  have hcut : ∀ s₀ : ℤ, ∃ s, s₀ ≤ s ∧ s < s₀ + LL ∧ CutAt χ st m A F s := by
    intro s₀
    by_contra h
    push Not at h
    have h1 : Unc χ st m A F s₀ = Finset.Ico s₀ (s₀ + LL) := by
      unfold Unc
      refine Finset.filter_true_of_mem fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      exact h s hs.1 hs.2
    have h2 := unc_card hM χ (m := m) hst A F hfin s₀
    rw [h1, Int.card_Ico] at h2
    have h3 : F.ncard * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ hj
    have h4 : ((m * χ.order : ℕ) : ℤ) = LL - 2 := by unfold Lp; push_cast; ring
    omega
  refine ⟨hcut, ?_⟩
  obtain ⟨s, -, -, hs⟩ := hcut 0
  exact flagw hM χ hm hst A hA F ⟨A₀, hA₀, hFA⟩ hl ⟨s, hs⟩

end Co

/-- **Theorem 8, Corollary 11, Corollary 12** -/
theorem unitProof_FUSSFLAG : UNIT_FUSSFLAG := by
  intro B W _ _ _ _ M cs hM χ m hm
  exact ⟨(VIII11M.unitProof_VIII11M cs hM χ 2 le_rfl).1, fun st hst =>
    ⟨fun s => flagcut hM χ hm hst s, fun s => support_all hM χ hm hst s, flags hM χ hm hst, flagm hM χ hm hst, flagw hM χ hm hst⟩⟩

theorem raise_closed {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
    (hst : SMALLROWS.STAR cs χ st) (m : ℕ) (hm : 1 ≤ m) : (∀ s : ℤ, SMALLROWS.FLAGCUT χ m s) ∧ (∀ s : ℤ, SMALLROWS.SUPPORT χ st m s) ∧ SMALLROWS.FLAGW χ st m :=
  ⟨fun s => flagcut hM χ hm hst s, fun s => support_print hM χ hm hst s, flagw hM χ hm hst⟩

/-- exactly one polynomial `R` has `N(W,m) = #W R(m)` for all `m ≥ n` and for all `m ≥ max(2, n/2)`. -/
theorem midlev_closed {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
    (hst : SMALLROWS.STAR cs χ st) : ∃! R : Polynomial ℚ, (∀ m : ℕ, Fintype.card B ≤ m → (SMALLROWS.NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ)) ∧
      ∀ m : ℕ, max 2 (Fintype.card B / 2) ≤ m → (SMALLROWS.NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ) := by
  obtain ⟨R, ⟨h0, h⟩, hu⟩ := ((SMALLROWS.unitProof_SMALLROWS.2 B W M cs hM χ).2 st hst).2.2.2.2.2.2.1
  exact ⟨R, ⟨h0, h fun m hm => (raise_closed cs hM χ hst m (by omega)).2.2⟩, fun R' h' => hu R' ⟨h'.1, fun _ => h'.2⟩⟩

/-- its four clauses, for the same polynomials `Φ_j`. -/
theorem facepoly_closed {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
    (hst : SMALLROWS.STAR cs χ st) : ∃ Φ : ℕ → Polynomial ℚ, (∀ j m : ℕ, 1 ≤ m → j ≤ m → (SMALLROWS.FW χ st m j : ℚ) = (Φ j).eval (m : ℚ)) ∧
      (∀ m : ℕ, Fintype.card B ≤ m → (SMALLROWS.FW χ st m (Fintype.card B) : ℚ) = (Φ (Fintype.card B)).eval (m : ℚ)) ∧
      (∀ m : ℕ, 1 ≤ m → SMALLROWS.NW χ st m = Nat.card W * SMALLROWS.FW χ st m (Fintype.card B)) ∧
      ∀ m : ℕ, 2 ≤ m → (SMALLROWS.NW χ st m : ℚ) = (Nat.card W : ℚ) * ((Φ (Fintype.card B)).eval (m : ℚ) +
        ∑ j ∈ Finset.Ioc m (Fintype.card B / 2), (SMALLROWS.cnum (Fintype.card B) j : ℚ) * ((SMALLROWS.FW χ st m j : ℚ) - (Φ j).eval (m : ℚ))) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := ((SMALLROWS.unitProof_SMALLROWS.2 B W M cs hM χ).2 st hst).2.2.2.2.2.1
  exact ⟨Φ, fun j m hm hj => h1 j m hm hj (raise_closed cs hM χ hst m hm).2.2, h2, h3, h4 fun m hm => (raise_closed cs hM χ hst m (by omega)).2.2⟩

end FUSSFLAG
