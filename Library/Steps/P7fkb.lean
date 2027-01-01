/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Propertyi
public import Library.Steps.P1c74s
public import Library.Steps.P1l43s
public import Library.Steps.P1blc
public import Library.Steps.P1pfo

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7FKB

open F1 F16 FUSS P1OF

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The entry of index `i : Fin m`
is `FK_{i+1}(C)`. -/
noncomputable def FK (Q : F18.CoxFactor) (m : ℕ) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ)) :
    Fin m → Q.G :=
  fun i => P1L61.gam Q.chi * (P1L61.uf Q.cs ρ (P7P28.Dge Q m ρ C ((i : ℕ) + 1)))⁻¹

open Classical in
/-- **The explicit Fuss correspondence of the full complex.** -/
def UNIT_P7FKB : Prop :=
  ∀ (Q : F18.CoxFactor) (m : ℕ) (hm : 0 < m) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ), IsLabOrd Q.cs Q.chi m ρ →
    -- the Coxeter element of the parking space of the exchanged colouring is `γ`
    PRINTBR.coxC (P1T51B.swapC Q.chi) = P1L61.gam Q.chi ∧
    -- `D_{≥1}(C) = D(C)`
    (∀ C, IsCl Q.chi m C → P7P28.Dge Q m ρ C 1 = Dset Q.chi m ρ C) ∧
    -- the map is injective on the `m`-clusters
    Set.InjOn (FK Q m ρ) {C | IsCl Q.chi m C} ∧
    -- it is a bijection from the `m`-clusters onto the `m`-multichains of `[1, γ]`
    Set.BijOn (FK Q m ρ) {C | IsCl Q.chi m C} (P1PF.chainsNC Q.cs (P1T51B.swapC Q.chi) m) ∧

    (∀ C, IsCl Q.chi m C → PRINTBR.fixSp Q.cs (FK Q m ρ C ⟨0, hm⟩) =
      Submodule.span ℝ (((Dset Q.chi m ρ C).image (P7P28.xOf Q) : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ))) ∧

    ∃ Φ : Finset (Finset (FussVtx Q.B)) → (Fin m → Q.G) × Set Q.G,
      Set.BijOn Φ (P1BLC.blkF Q.cs Q.chi m ρ (fun _ => True)) (P1PF.PF Q.cs (P1T51B.swapC Q.chi) m) ∧
      (∀ C z, IsCl Q.chi m C →
        Φ (P1BLK.parkBlock Q.cs Q.chi (Dset Q.chi m ρ C) C (z * Q.chi.prod false)) =
          (FK Q m ρ C, PRINTBR.coset z (PRINTBR.ncPar Q.cs (FK Q m ρ C ⟨0, hm⟩)))) ∧
      ∀ (w : Q.G), ∀ S ∈ P1BLC.blkF Q.cs Q.chi m ρ (fun _ => True),
        Φ (S.image fun T => T.image (P1BLK.actVtx Q.cs w)) = P1PF.pfAct w (Φ S)

end P7FKB

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open F16 FUSS P1OF
open scoped BigOperators Classical

namespace HXP7FKBAux

open private label_pos_zero pos_le_last step_pos step_cluster ordered_pairing simple_lam_zero form_white
  wall_data wall_symm label_root step_label step_inj negative_label zero_wall no_tied_completion hit earlier
  degree degree_at_zero degree_step ordered_degree dual_expansion dual_triangular wall_degree_aux
  label_pairing_of_descent from Library.Steps.Propertyi

noncomputable section

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (χ : Bicolouring cs) {m : ℕ}

local notation "V" => B →₀ ℝ
local notation "Label" => V × ℕ
local notation "G" => CoxeterMatrix.geometricForm M
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "E" => P1L42.E χ
local notation "H" => P1L41.H χ m
local notation "χ'" => P1L41.swapC χ
local notation "p" => pos χ m
local notation "p'" => pos χ' m
local notation "Λ" => labelsM cs m
local notation "g" => wallR cs (lamL χ)

theorem sub_labels {C : Finset Label} (hC : IsCl χ m C) : C ⊆ Λ :=
  HXP1T51BAux.P1MIN3.cl_sub_labels hC

/-! ### Exchange degrees: at most `m`, and equal to `m` at the last position -/

/-- The labels `b` for which `(C \ a) ∪ b` is a cluster; `a` is one of them. -/
def compl (χ : Bicolouring cs) (m : ℕ) (C : Finset Label) (a : Label) : Finset Label :=
  (labelsM cs m).filter fun b => IsCl χ m (insert b (C.erase a))

theorem compl_card (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C)
    {a : Label} (ha : a ∈ C) : (compl χ m C a).card = m + 1 := by
  have hcard : (C.erase a).card + 1 = C.card := Finset.card_erase_add_one ha
  have hface : C.erase a ∈ gammaP χ m := by
    obtain ⟨hl, hc⟩ := (HXP1T51BAux.face_iff χ).1 hC.1
    exact (HXP1T51BAux.face_iff χ).2 ⟨(Finset.erase_subset _ _).trans hl,
      fun x hx y hy => hc x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
  have h := (P1L43S.unitProof_P1L43S B W M cs hirr χ m hm).2 (C.erase a) hface (by rw [hcard, hC.2])
  rw [← h]
  have hout {b : Label} (hb : IsCl χ m (insert b (C.erase a))) : b ∉ C.erase a := by
    intro hm'
    have := hb.2
    rw [Finset.insert_eq_of_mem hm', ← hC.2] at this
    omega
  refine Finset.card_bij (fun b _ => insert b (C.erase a)) ?_ ?_ ?_
  · intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    exact P1FCP.mem_filter_any.mpr ⟨hb'.1, hb', Finset.subset_insert _ _⟩
  · intro b hb c hc he
    have hb' := hout (Finset.mem_filter.mp hb).2
    have hmem : b ∈ insert c (C.erase a) := he ▸ Finset.mem_insert_self b _
    exact (Finset.mem_insert.mp hmem).resolve_right hb'
  · intro K hK
    obtain ⟨_, hK, hsub⟩ := P1FCP.mem_filter_any.mp hK
    obtain ⟨b, hb, rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsub, by rw [hcard, hC.2, hK.2]⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨sub_labels χ hK (Finset.mem_insert_self _ _), hK⟩, rfl⟩

theorem mem_compl_self {C : Finset Label} (hC : IsCl χ m C) {a : Label} (ha : a ∈ C) :
    a ∈ compl χ m C a :=
  Finset.mem_filter.mpr ⟨sub_labels χ hC ha, by rwa [Finset.insert_erase ha]⟩

theorem degree_le (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C)
    {a : Label} (ha : a ∈ C) : degree χ m C a ≤ m := by
  have hsub : earlier χ m C a ⊆ (compl χ m C a).erase a := by
    intro b hb
    obtain ⟨hb, hcl, hlt⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_erase.mpr ⟨fun e => (e ▸ hlt).false, Finset.mem_filter.mpr ⟨hb, hcl⟩⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (mem_compl_self χ hC ha), compl_card χ hirr hm hC ha] at h
  simpa [degree] using h

theorem degree_last (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C)
    {a : Label} (ha : a ∈ C) (hl : p a = m * χ.order + 1) : degree χ m C a = m := by
  have hsub : (compl χ m C a).erase a ⊆ earlier χ m C a := by
    intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨hb, hcl⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨hb, hcl, lt_of_le_of_ne ?_ ?_⟩
    · rw [hl]; exact pos_le_last χ hirr hb
    · exact fun he => hne (no_tied_completion χ hirr hm hC ha hb hcl he)
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (mem_compl_self χ hC ha), compl_card χ hirr hm hC ha] at h
  exact le_antisymm (degree_le χ hirr hm hC ha) (by simpa [degree] using h)

/-! ### The key lemma: one exchange degree on the support of a white coordinate -/

theorem label_coeff_ne {C : Finset Label} (hirr : IsIrreducible M) (hm : 1 ≤ m) (hC : IsCl χ m C)
    {a : Label} (ha : a ∈ C) {s : B} (hg : g C a = simpleRoot s) : a.1 s ≠ 0 := by
  intro h
  have := (simple_lam_zero χ s a).2 h
  exact (wall_data χ hirr hm hC ha).2.2 (hg ▸ this)

theorem label_coeff_zero {C : Finset Label} (hirr : IsIrreducible M) (hm : 1 ≤ m) (hC : IsCl χ m C)
    {a b : Label} (ha : a ∈ C) (hb : b ∈ C) (hne : b ≠ a) {s : B} (hg : g C a = simpleRoot s) :
    b.1 s = 0 :=
  (simple_lam_zero χ s b).1 (hg ▸ (wall_data χ hirr hm hC ha).2.1 b hb hne)

theorem form_root (x : V) (hx : x ∈ roots cs) : E x x = 1 / 2 := by
  have h := wall_symm χ x x
  obtain ⟨w, i, rfl⟩ := hx
  rw [F16.Glue.geometricForm_root_self cs] at h
  linarith

/-- If all labels of `C` with a nonzero `s`-coefficient (`s` white) have the same exchange degree, then `α_s`
is a wall root of `C`. -/
theorem single_wall (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C)
    (s : B) (hs : χ.colour s = false) (j : ℕ) (hj : ∀ b ∈ C, b.1 s ≠ 0 → degree χ m C b = j) :
    ∃ b ∈ C, g C b = simpleRoot s := by
  have hn : C.Nonempty := Finset.card_pos.mp (by rw [hC.2]; exact Fintype.card_pos_iff.mpr ⟨s⟩)
  let c : Label → ℝ := fun k => G (simpleRoot s) (lamL χ k) / G (g C k) (lamL χ k)
  have hex : simpleRoot s = ∑ k ∈ C, c k • g C k := dual_expansion χ hirr hm hC hn (simpleRoot s)
  have hc0 (k : Label) (h : k.1 s = 0) : c k = 0 := by
    simp only [c, (simple_lam_zero χ s k).2 h, zero_div]
  have hw (k : Label) (hk : k ∈ C) := wall_data χ hirr hm hC hk
  have hE (k : Label) : (g C k) s / 2 = ∑ a ∈ C, c a * E (g C a) (g C k) := by
    rw [← form_white χ s hs, hex]
    unfold P1L42.E
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hpos : ∀ n : ℕ, ∀ k ∈ C, m * χ.order + 1 - p k < n → 0 ≤ c k := by
    intro n
    induction n with
    | zero => intro k _ h; omega
    | succ n ih =>
      intro k hk hlt
      by_cases hks : k.1 s = 0
      · exact (hc0 k hks).ge
      have h := hE k
      rw [← Finset.add_sum_erase C _ hk, form_root χ _ (hw k hk).1.1] at h
      have hrest : ∑ a ∈ C.erase k, c a * E (g C a) (g C k) ≤ 0 := by
        apply Finset.sum_nonpos
        intro a ha
        obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
        by_cases hap : p a ≤ p k
        · rw [dual_triangular χ hirr hm hC ha hk hne hap, mul_zero]
        · have hap : p k < p a := lt_of_not_ge hap
          by_cases has : a.1 s = 0
          · rw [hc0 a has, zero_mul]
          have hal := pos_le_last χ hirr (sub_labels χ hC ha)
          have hca : 0 ≤ c a := ih a ha (by omega)
          refine mul_nonpos_of_nonneg_of_nonpos hca ?_
          have hsym := wall_symm χ (g C k) (g C a)
          rw [dual_triangular χ hirr hm hC hk ha hne.symm hap.le, zero_add] at hsym
          rw [hsym]
          by_contra hgt
          have hgt : 0 < G (g C k) (g C a) := lt_of_not_ge hgt
          have hd := wall_degree_aux hirr hm (p k + 1) χ hC hk ha (Nat.lt_succ_self _) hap hgt.ne'
          rw [ite_eq_left hgt, hj k hk hks, hj a ha has] at hd
          omega
      have hgs : 0 ≤ (g C k) s := (hw k hk).1.2 s
      linarith
  have hc (k : Label) (hk : k ∈ C) : 0 ≤ c k := hpos _ k hk (Nat.lt_succ_self _)
  have hcoord (i : B) : (simpleRoot s : V) i = ∑ k ∈ C, c k * (g C k) i := by
    conv_lhs => rw [hex]
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp
  obtain ⟨k, hk, hck⟩ : ∃ k ∈ C, c k ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hcoord s
    rw [Finset.sum_eq_zero (fun k hk => by rw [h k hk, zero_mul]), F16.Glue.simpleRoot_apply_self] at h1
    exact one_ne_zero h1
  refine ⟨k, hk, HXP1L41Aux.eq_simpleRoot_of_support cs (hw k hk).1.1 (hw k hk).1.2 s ?_⟩
  intro l hl
  have h0 : ∑ k ∈ C, c k * (g C k) l = 0 := by
    rw [← hcoord l]
    simp [simpleRoot, Ne.symm hl]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k hk => mul_nonneg (hc k hk) ((hw k hk).1.2 l))).1 h0 k hk
  exact (mul_eq_zero.mp hz).resolve_left hck

/-! ### The flag of a cluster -/

/-- The span of the roots of the labels of `C` of exchange degree at least `j`. -/
def hi (χ : Bicolouring cs) (m : ℕ) (C : Finset Label) (j : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Prod.fst '' (↑(C.filter fun b => j ≤ degree χ m C b) : Set Label))

/-- The span of the roots of the labels of `C` of exchange degree below `j`. -/
def lo (χ : Bicolouring cs) (m : ℕ) (C : Finset Label) (j : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Prod.fst '' (↑(C.filter fun b => degree χ m C b < j) : Set Label))

theorem mem_hi {C : Finset Label} {j : ℕ} {b : Label} (hb : b ∈ C) (h : j ≤ degree χ m C b) :
    b.1 ∈ hi χ m C j :=
  Submodule.subset_span ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hb, h⟩), rfl⟩

theorem mem_lo {C : Finset Label} {j : ℕ} {b : Label} (hb : b ∈ C) (h : degree χ m C b < j) :
    b.1 ∈ lo χ m C j :=
  Submodule.subset_span ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hb, h⟩), rfl⟩

/-- A linear condition holds on a span of roots of labels if it holds on the labels. -/
theorem span_le_of {S : Finset Label} {U : Submodule ℝ V} (h : ∀ b ∈ S, b.1 ∈ U) :
    Submodule.span ℝ (Prod.fst '' (↑S : Set Label)) ≤ U :=
  Submodule.span_le.mpr (by rintro _ ⟨b, hb, rfl⟩; exact h b (Finset.mem_coe.mp hb))

theorem span_cluster (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C) :
    Submodule.span ℝ (Prod.fst '' (↑C : Set Label)) = ⊤ := by
  let D := σ (χ.prod false) - σ (χ.prod true)
  have hd (v : V) : D (TWU.lamV χ v) = v := HXP1L61Aux.colour_difference cs χ v
  have hli := (P1L44S.unitProof_P1L44S B W M cs hirr χ m hm).1 C hC.1
  have hspan : Submodule.span ℝ (Set.range (fun a : C => lamL χ (a : Label))) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_finsupp_self, finrank_span_eq_card hli, Fintype.card_coe, hC.2]
  have h := congrArg (Submodule.map D) hspan
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr (fun v => ⟨_, hd v⟩)] at h
  rw [← h]
  congr 1
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, hd b.1⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b.1, b.2, (hd b.1.1).symm⟩

theorem hi_sup_lo (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C) (j : ℕ) :
    lo χ m C j ⊔ hi χ m C j = ⊤ := by
  rw [eq_top_iff, ← span_cluster χ hirr hm hC]
  apply span_le_of
  intro b hb
  rcases lt_or_ge (degree χ m C b) j with h | h
  · exact Submodule.mem_sup_left (mem_lo χ hb h)
  · exact Submodule.mem_sup_right (mem_hi χ hb h)

/-- A label of smaller degree is left orthogonal for the Wall form to a label of larger degree. -/
theorem form_low_high (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C)
    {b d : Label} (hb : b ∈ C) (hd : d ∈ C) (h : degree χ m C b < degree χ m C d) : E b.1 d.1 = 0 := by
  have hne : b ≠ d := fun e => (e ▸ h).false
  rcases le_or_gt (p b) (p d) with hp | hp
  · exact ordered_pairing χ hirr hm hC hb hd hne hp
  · exact label_pairing_of_descent χ hirr hm hC hd hb hp h

/-- The low space is the left orthogonal space of the high space: it depends on the high space only. -/
theorem mem_lo_iff (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C) (j : ℕ)
    (v : V) : v ∈ lo χ m C j ↔ ∀ d ∈ hi χ m C j, E v d = 0 := by
  have horth : ∀ u ∈ lo χ m C j, ∀ d ∈ hi χ m C j, E u d = 0 := by
    intro u hu d hd
    have h1 : hi χ m C j ≤ LinearMap.ker (G u - (G).flip (σ (χ.prod false) (TWU.lamV χ u))) := by
      apply span_le_of
      intro d hd
      obtain ⟨hd, hdj⟩ := Finset.mem_filter.mp hd
      have h2 : lo χ m C j ≤ LinearMap.ker ((G).flip (σ (χ.prod false) (TWU.lamV χ d.1))) := by
        apply span_le_of
        intro b hb
        obtain ⟨hb, hbj⟩ := Finset.mem_filter.mp hb
        exact LinearMap.mem_ker.mpr (form_low_high χ hirr hm hC hb hd (lt_of_lt_of_le hbj hdj))
      have h3 : E u d.1 = 0 := LinearMap.mem_ker.mp (h2 hu)
      have h4 := wall_symm χ u d.1
      refine LinearMap.mem_ker.mpr ?_
      change G u d.1 - E d.1 u = 0
      linarith
    have h5 : G u d - E d u = 0 := LinearMap.mem_ker.mp (h1 hd)
    have h4 := wall_symm χ u d
    linarith
  refine ⟨horth v, fun h => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hi_sup_lo χ hirr hm hC j ▸ Submodule.mem_top (x := v))
  have hz : E w w = 0 := by
    have h1 := h w hw
    have h2 := horth u hu w hw
    unfold P1L42.E at h1 h2 ⊢
    rwa [map_add, LinearMap.add_apply, h2, zero_add] at h1
  have hzero : w = 0 := by
    by_contra hne
    have := wall_symm χ w w
    have hp := F16.Glue.geometricForm_pos cs w hne
    linarith
  rwa [hzero, add_zero]

/-! ### One half-step -/

/-- The labels of `C` that do not stand at position `0` and whose image has degree at least `j` after the half-step. -/
def kap (χ : Bicolouring cs) (m : ℕ) (C : Finset Label) (j : ℕ) : Finset Label :=
  C.filter fun b => 0 < pos χ m b ∧ j ≤ degree (P1L41.swapC χ) m (C.image (P1L41.H χ m)) (P1L41.H χ m b)

/-- The span of `kap` is cut out of the high space by white coordinates that the flag names. -/
theorem mem_kap_span (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C) {j : ℕ}
    (hj : 1 ≤ j) (v : V) :
    v ∈ Submodule.span ℝ (Prod.fst '' (↑(kap χ m C j) : Set Label)) ↔
      v ∈ hi χ m C j ∧ ∀ s : B, χ.colour s = false → (∀ w ∈ hi χ m C (j + 1), w s = 0) →
        (∀ u ∈ lo χ m C j, u s = 0) → v s = 0 := by
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · refine span_le_of (U := hi χ m C j) ?_ hv
      intro b hb
      obtain ⟨hb, hp, hd⟩ := Finset.mem_filter.mp hb
      have h := degree_step χ hirr hm hC hb hp
      exact mem_hi χ hb (by omega)
    · intro s hs hhi hlo
      have hle : Submodule.span ℝ (Prod.fst '' (↑(kap χ m C j) : Set Label)) ≤
          LinearMap.ker (Finsupp.lapply s : V →ₗ[ℝ] ℝ) := by
        apply span_le_of
        intro b hb
        obtain ⟨hb, hp, hd⟩ := Finset.mem_filter.mp hb
        refine LinearMap.mem_ker.mpr ?_
        change b.1 s = 0
        by_contra hbs
        have hdeg : ∀ c ∈ C, c.1 s ≠ 0 → degree χ m C c = j := by
          intro c hc hcs
          rcases lt_trichotomy (degree χ m C c) j with h | h | h
          · exact (hcs (hlo _ (mem_lo χ hc h))).elim
          · exact h
          · exact (hcs (hhi _ (mem_hi χ hc h))).elim
        obtain ⟨a, ha, hga⟩ := single_wall χ hirr hm hC s hs j hdeg
        have hba : b = a := by
          by_contra hne
          exact hbs (label_coeff_zero χ hirr hm hC ha hb hne hga)
        subst hba
        have h := degree_step χ hirr hm hC hb hp
        rw [ite_eq_left ⟨s, hs, hga⟩, hdeg b hb hbs] at h
        omega
      exact LinearMap.mem_ker.mp (hle hv)
  · rintro ⟨hv, hs⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hv
    apply Submodule.sum_mem
    rintro ⟨b, hb⟩ -
    change c ⟨b, hb⟩ • b.1 ∈ _
    obtain ⟨hbC, hbj⟩ := Finset.mem_filter.mp hb
    by_cases hk : b ∈ kap χ m C j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hk, rfl⟩)
    have hp : 0 < p b := by
      by_contra h
      have := degree_at_zero χ (m := m) (C := C) (a := b) (by omega)
      omega
    have hd := degree_step χ hirr hm hC hbC hp
    have hlt : degree χ' m (C.image H) (H b) < j := by
      by_contra h
      exact hk (Finset.mem_filter.mpr ⟨hbC, hp, le_of_not_gt h⟩)
    have hh : hit χ C b := by
      by_contra h
      rw [ite_eq_right h] at hd
      omega
    rw [ite_eq_left hh] at hd
    obtain ⟨s, hcs, hg⟩ := hh
    have hz : ∀ a ∈ C, a ≠ b → a.1 s = 0 := fun a ha hne =>
      label_coeff_zero χ hirr hm hC hbC ha hne hg
    have hv0 := hs s hcs
      (fun w hw => LinearMap.mem_ker.mp ((span_le_of (U := LinearMap.ker (Finsupp.lapply s : V →ₗ[ℝ] ℝ))
        (fun a ha => LinearMap.mem_ker.mpr (hz a (Finset.mem_filter.mp ha).1
          (fun e => by have := (Finset.mem_filter.mp ha).2; rw [e] at this; omega)))) hw))
      (fun w hw => LinearMap.mem_ker.mp ((span_le_of (U := LinearMap.ker (Finsupp.lapply s : V →ₗ[ℝ] ℝ))
        (fun a ha => LinearMap.mem_ker.mpr (hz a (Finset.mem_filter.mp ha).1
          (fun e => by have := (Finset.mem_filter.mp ha).2; rw [e] at this; omega)))) hw))
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem ⟨b, hb⟩ (Finset.mem_univ _) (fun a _ hne => by
      rw [Finsupp.smul_apply, hz a.1 (Finset.mem_filter.mp a.2).1 (fun e => hne (Subtype.ext e)), smul_zero])] at hv0
    have hcb : c ⟨b, hb⟩ = 0 := by
      have h : c ⟨b, hb⟩ * b.1 s = 0 := hv0
      exact (mul_eq_zero.mp h).resolve_right (label_coeff_ne χ hirr hm hC hbC hg)
    rw [hcb, zero_smul]
    exact Submodule.zero_mem _

/-- Away from position `0` the half-step moves the root line of a label by the black product. -/
theorem step_line {b : Label} (hp : 0 < p b) :
    (H b).1 = σ (χ.prod true) b.1 ∨ (H b).1 = -σ (χ.prod true) b.1 := by
  unfold P1L41.H
  split
  · rename_i h
    obtain ⟨i, hi, he⟩ := h
    have hb : b = (-simpleRoot i, b.2) := Prod.ext he rfl
    rw [hb, P1F1.pos_negK χ m b.2 i hi] at hp
    omega
  · split
    · rename_i h
      obtain ⟨i, hi, he⟩ := h
      left
      rw [he, map_neg, HXP1L41Aux.prod_simpleRoot_self cs χ hi]
    · split
      · rename_i h
        obtain ⟨i, hi, he⟩ := h
        rw [he, HXP1L41Aux.prod_simpleRoot_self cs χ hi]
        split
        · left; rfl
        · right; simp
      · left; rfl

/-- The labels at position `0` are determined by the first high space. -/
theorem zero_transfer (hirr : IsIrreducible M) (hm : 1 ≤ m) {C K : Finset Label} (hC : IsCl χ m C)
    (hK : IsCl χ m K) (h1 : hi χ m C 1 = hi χ m K 1) {a : Label} (ha : a ∈ C) (hz : p a = 0) : a ∈ K := by
  obtain ⟨s, hs, hae, hg⟩ := zero_wall χ hirr hm hC ha hz
  have hker : hi χ m C 1 ≤ LinearMap.ker (Finsupp.lapply s : V →ₗ[ℝ] ℝ) := by
    apply span_le_of
    intro b hb
    obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
    refine LinearMap.mem_ker.mpr (label_coeff_zero χ hirr hm hC ha hb ?_ hg)
    intro e
    rw [e, degree_at_zero χ hz] at hd
    omega
  have hdeg : ∀ b ∈ K, b.1 s ≠ 0 → degree χ m K b = 0 := by
    intro b hb hbs
    by_contra hd
    exact hbs (LinearMap.mem_ker.mp (hker (h1 ▸ mem_hi χ hb (Nat.one_le_iff_ne_zero.mpr hd))))
  obtain ⟨b, hb, hgb⟩ := single_wall χ hirr hm hK s hs 0 hdeg
  have hd0 := hdeg b hb (label_coeff_ne χ hirr hm hK hb hgb)
  have hbz : p b = 0 := by
    by_contra hp
    have h := degree_step χ hirr hm hK hb (Nat.pos_of_ne_zero hp)
    rw [ite_eq_left ⟨s, hs, hgb⟩, hd0] at h
    omega
  obtain ⟨i, _, hbe, hgi⟩ := zero_wall χ hirr hm hK hb hbz
  have his : i = s := HXP1T51BAux.Half.simple_inj (hgi.symm.trans hgb)
  rw [hae, ← his, ← hbe]
  exact hb

theorem hi_top (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C) :
    hi χ m C (m + 1) = ⊥ := by
  rw [eq_bot_iff]
  apply span_le_of
  intro b hb
  obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
  have := degree_le χ hirr hm hC hb
  omega

/-- The flag of `C` determines the flag after one half-step. -/
theorem flag_step (hirr : IsIrreducible M) (hm : 1 ≤ m) {C K : Finset Label} (hC : IsCl χ m C)
    (hK : IsCl χ m K) (h : ∀ j, 1 ≤ j → j ≤ m → hi χ m C j = hi χ m K j) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    hi χ' m (C.image H) j ≤ hi χ' m (K.image H) j := by
  have hnext : hi χ m C (j + 1) = hi χ m K (j + 1) := by
    rcases Nat.lt_or_ge j m with hlt | hge
    · exact h (j + 1) (by omega) hlt
    · have : j = m := by omega
      rw [this, hi_top χ hirr hm hC, hi_top χ hirr hm hK]
  have hlow : lo χ m C j = lo χ m K j := by
    ext v
    rw [mem_lo_iff χ hirr hm hC, mem_lo_iff χ hirr hm hK, h j hj hjm]
  have hkap (v : V) (hv : v ∈ Submodule.span ℝ (Prod.fst '' (↑(kap χ m C j) : Set Label))) :
      v ∈ Submodule.span ℝ (Prod.fst '' (↑(kap χ m K j) : Set Label)) := by
    rw [mem_kap_span χ hirr hm hK hj, ← h j hj hjm, ← hnext, ← hlow]
    exact (mem_kap_span χ hirr hm hC hj v).1 hv
  have hmove : (Submodule.span ℝ (Prod.fst '' (↑(kap χ m K j) : Set Label))).map (σ (χ.prod true)) ≤
      hi χ' m (K.image H) j := by
    rw [Submodule.map_le_iff_le_comap]
    apply span_le_of
    intro b hb
    obtain ⟨hb, hp, hd⟩ := Finset.mem_filter.mp hb
    have hmem := mem_hi χ' (Finset.mem_image_of_mem H hb) hd
    rw [Submodule.mem_comap]
    rcases step_line χ hp with he | he
    · rwa [he] at hmem
    · rw [he] at hmem
      simpa using Submodule.neg_mem _ hmem
  apply span_le_of
  intro x hx
  obtain ⟨hx, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  rcases Nat.eq_zero_or_pos (p b) with hz | hp
  · have hbK := zero_transfer χ hirr hm hC hK (h 1 le_rfl hm) hb hz
    have hbl := sub_labels χ hC hb
    have hlast : p' (H b) = m * (P1L41.swapC χ).order + 1 := by
      rw [HXP1L41Aux.halfStep_pos_zero χ hirr m b hbl hz, HXP1L41Aux.swap_order]
    apply mem_hi χ' (Finset.mem_image_of_mem H hbK)
    rw [degree_last χ' hirr hm (step_cluster χ hm hK) (Finset.mem_image_of_mem H hbK) hlast]
    exact hjm
  · have h1 : b.1 ∈ Submodule.span ℝ (Prod.fst '' (↑(kap χ m C j) : Set Label)) :=
      Submodule.subset_span ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hb, hp, hd⟩), rfl⟩
    have h2 := hmove (Submodule.mem_map_of_mem (hkap _ h1))
    rcases step_line χ hp with he | he
    · rwa [he]
    · rw [he]
      exact Submodule.neg_mem _ h2

theorem flag_sub (hirr : IsIrreducible M) (hm : 1 ≤ m) (n : ℕ) :
    ∀ (χ : Bicolouring cs) {C K : Finset Label}, IsCl χ m C → IsCl χ m K →
      (∀ j, 1 ≤ j → j ≤ m → hi χ m C j = hi χ m K j) → ∀ a ∈ C, pos χ m a < n → a ∈ K := by
  induction n with
  | zero => intro χ C K hC hK h a ha hn; omega
  | succ n ih =>
    intro χ C K hC hK h a ha hn
    by_cases hz : pos χ m a = 0
    · exact zero_transfer χ hirr hm hC hK (h 1 le_rfl hm) ha hz
    · have hal := sub_labels χ hC ha
      have hs := step_pos χ hirr hm hal (Nat.pos_of_ne_zero hz)
      have hmem := ih (P1L41.swapC χ) (step_cluster χ hm hC) (step_cluster χ hm hK)
        (fun j hj hjm => le_antisymm (flag_step χ hirr hm hC hK h hj hjm)
          (flag_step χ hirr hm hK hC (fun i hi' him => (h i hi' him).symm) hj hjm))
        (P1L41.H χ m a) (Finset.mem_image_of_mem _ ha) (by omega)
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hmem
      rwa [← step_inj χ hm (sub_labels χ hK hb) hal he]

/-- **A cluster is determined by its flag.** -/
theorem flag_injective (hirr : IsIrreducible M) (hm : 1 ≤ m) {C K : Finset Label} (hC : IsCl χ m C)
    (hK : IsCl χ m K) (h : ∀ j, 1 ≤ j → j ≤ m → hi χ m C j = hi χ m K j) : C = K :=
  Finset.eq_of_subset_of_card_le
    (fun a ha => flag_sub hirr hm (p a + 1) χ hC hK h a ha (Nat.lt_succ_self _)) (by rw [hC.2, hK.2])

end
end HXP7FKBAux

namespace HXP7FKBAux

open F1 F16 FUSS P1OF P7FKB
open private orderedLabels refl_spec root_of_label from Library.Steps.P7p28
open private degree ordered_degree from Library.Steps.Propertyi

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable section

variable (Q : F18.CoxFactor) {m : ℕ} {ρ : (Q.B →₀ ℝ) × ℕ → ℕ}

local notation "V" => Q.B →₀ ℝ
local notation "L" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation Q.cs
local notation "χ" => Q.chi
local notation "κ" => Bicolouring.prod (F18.CoxFactor.chi Q) false
local notation "κ₁" => Bicolouring.prod (F18.CoxFactor.chi Q) true

theorem uf_isU (hρ : IsLabOrd Q.cs χ m ρ) {f : Finset L} (hf : f ⊆ labelsM Q.cs m) :
    P7P28.IsU Q ρ f (P1L61.uf Q.cs ρ f) := by
  obtain ⟨hmem, hnodup, hord⟩ := orderedLabels f ρ (hρ.1.mono (Finset.coe_subset.mpr hf))
  refine ⟨_, _, hnodup, hmem, hord, ?_, rfl⟩
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun a ha => refl_spec Q (root_of_label Q (hf ((hmem a).1 ha)))

theorem dge_eq (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) {C : Finset L} (hC : IsCl χ m C) (j : ℕ) :
    P7P28.Dge Q m ρ C j = C.filter fun b => j ≤ degree χ m C b := by
  unfold P7P28.Dge
  apply Finset.filter_congr
  intro b hb
  rw [ordered_degree Q hm hρ hC hb]

theorem fk_isFK (hρ : IsLabOrd Q.cs χ m ρ) {C : Finset L} (hC : IsCl χ m C) (i : Fin m) :
    P7P28.IsFK Q m ρ C ((i : ℕ) + 1) (FK Q m ρ C i) :=
  ⟨_, uf_isU Q hρ ((Finset.filter_subset _ _).trans (sub_labels χ hC)), rfl⟩

theorem fk_data (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) {C : Finset L} (hC : IsCl χ m C) (i : Fin m) :
    PRINTBR.fixSp Q.cs (FK Q m ρ C i) =
        Submodule.span ℝ ((P7P28.Dge Q m ρ C ((i : ℕ) + 1)).image (P7P28.xOf Q) : Set V) ∧
      (∀ h : (i : ℕ) + 1 < m, PRINTBR.absOrd Q.cs (FK Q m ρ C i) (FK Q m ρ C ⟨(i : ℕ) + 1, h⟩)) ∧
      ((i : ℕ) + 1 = m → PRINTBR.absOrd Q.cs (FK Q m ρ C i) (P1L61.gam χ)) := by
  have hI : P7P28.PropI Q m ρ C := fun a ha b hb hab hd ta tb hta htb =>
    PaperVII.propertyI Q m hm ρ hρ C hC a ha b hb hab hd ta tb hta htb
  obtain ⟨_, h2, h3, h4⟩ := (P7P28.unitProof_P7P28 Q m hm ρ hρ C hC hI ((i : ℕ) + 1) (by omega)
    (by omega)).2 _ (fk_isFK Q hρ hC i)
  refine ⟨?_, fun h => h3 h _ (fk_isFK Q hρ hC ⟨(i : ℕ) + 1, h⟩), fun h => h4 h⟩
  ext v
  exact HXPRINTBR.mem_fix.trans (h2 v)

/-- The high space of the roots is a linear image of the fixed space. -/
theorem hi_eq_map (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) {C : Finset L} (hC : IsCl χ m C) (i : Fin m) :
    hi χ m C ((i : ℕ) + 1) = (PRINTBR.fixSp Q.cs (FK Q m ρ C i)).map
      ((σ κ - σ κ₁) ∘ₗ σ κ) := by
  rw [(fk_data Q hm hρ hC i).1, Submodule.map_span, dge_eq Q hm hρ hC, Finset.coe_image, Set.image_image]
  unfold hi
  congr 1
  refine Set.image_congr fun b _ => ?_
  change b.1 = (σ κ - σ κ₁) (σ κ (σ κ (TWU.lamV χ b.1)))
  rw [show σ κ (σ κ (TWU.lamV χ b.1)) = TWU.lamV χ b.1 from
    HXPRINTBR.invol Q.cs χ false _]
  exact (HXP1L61Aux.colour_difference Q.cs χ b.1).symm

theorem fk_inj (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) : Set.InjOn (FK Q m ρ) {C | IsCl χ m C} := by
  intro C hC K hK h
  apply flag_injective χ Q.irr hm hC hK
  intro j hj hjm
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 := hi_eq_map Q hm hρ hC ⟨i, by omega⟩
  have h2 := hi_eq_map Q hm hρ hK ⟨i, by omega⟩
  rw [← h] at h2
  exact h1.trans h2.symm

theorem cox_swap : PRINTBR.coxC (P1T51B.swapC χ) = P1L61.gam χ := by
  unfold PRINTBR.coxC P1L61.gam
  rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod]
  rfl

theorem fk_le (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) {C : Finset L} (hC : IsCl χ m C) (n : ℕ) :
    ∀ i j : Fin m, (j : ℕ) = i + n → PRINTBR.absOrd Q.cs (FK Q m ρ C i) (FK Q m ρ C j) := by
  induction n with
  | zero =>
    intro i j h
    have : j = i := Fin.ext (by omega)
    subst this
    unfold PRINTBR.absOrd
    rw [inv_mul_cancel, show PRINTBR.reflLen Q.cs 1 = 0 from F9.Carter.reflLength_one Q.cs, add_zero]
  | succ n ih =>
    intro i j h
    have hj := j.2
    let k : Fin m := ⟨i + n, by omega⟩
    have h1 := ih i k rfl
    have h2 := (fk_data Q hm hρ hC k).2.1 (by simp only [k]; omega)
    have he : (⟨(k : ℕ) + 1, by simp only [k]; omega⟩ : Fin m) = j := Fin.ext (by simp only [k]; omega)
    rw [he] at h2
    exact HXP2HDSAux.absOrd_trans h1 h2

theorem fk_maps (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) :
    Set.MapsTo (FK Q m ρ) {C | IsCl χ m C} (P1PF.chainsNC Q.cs (P1T51B.swapC χ) m) := by
  intro C hC
  refine ⟨fun i => ?_, fun i j hij => fk_le Q hm hρ hC (j - i) i j (by have : (i : ℕ) ≤ j := hij; omega)⟩
  change PRINTBR.absOrd Q.cs _ (PRINTBR.coxC (P1T51B.swapC χ))
  rw [cox_swap]
  let e : Fin m := ⟨m - 1, by omega⟩
  have h1 := fk_le Q hm hρ hC (m - 1 - i) i e (by simp only [e]; omega)
  exact HXP2HDSAux.absOrd_trans h1 ((fk_data Q hm hρ hC e).2.2 (by simp only [e]; omega))

theorem absOrd_conj (k u v : Q.G) (h : PRINTBR.absOrd Q.cs u v) :
    PRINTBR.absOrd Q.cs (k * u * k⁻¹) (k * v * k⁻¹) := by
  unfold PRINTBR.absOrd at h ⊢
  rw [show (k * u * k⁻¹)⁻¹ * (k * v * k⁻¹) = k * (u⁻¹ * v) * k⁻¹ by group,
    HXPRINTBR.reflLen_conj, HXPRINTBR.reflLen_conj, HXPRINTBR.reflLen_conj, h]

theorem chains_card (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) :
    (P1PF.chainsNC Q.cs (P1T51B.swapC χ) m).ncard ≤ {C | IsCl χ m C}.ncard := by
  let _ : Fintype Q.G := Fintype.ofFinite _
  obtain ⟨τ, hτ, _⟩ := P1C74S.unitProof_P1C74S Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ
  have h1 : (P1PF.chainsNC Q.cs χ m).ncard = {C | IsCl χ m C}.ncard := by
    rw [← hτ.image_eq, hτ.injOn.ncard_image]
  rw [← h1]
  refine Set.ncard_le_ncard_of_injOn (fun w i => κ * w i * κ⁻¹) ?_ ?_ (Set.toFinite _)
  · intro w hw
    refine ⟨fun i => ?_, fun i j hij => absOrd_conj Q κ _ _ (hw.2 i j hij)⟩
    have h := absOrd_conj Q κ _ _ (hw.1 i)
    rw [cox_swap] at h
    have he : κ * P1L61.gam χ * κ⁻¹ = PRINTBR.coxC χ := by
      have hk : κ * κ = 1 := HXP1T51BAux.Half.prod_mul_self χ false
      unfold P1L61.gam PRINTBR.coxC
      rw [← mul_assoc, hk, one_mul, HXPRINTBR.prod_inv_self Q.cs]
    rwa [he] at h
  · intro w _ w' _ h
    funext i
    simpa using congrFun h i

theorem fk_bij (hm : 1 ≤ m) (hρ : IsLabOrd Q.cs χ m ρ) :
    Set.BijOn (FK Q m ρ) {C | IsCl χ m C} (P1PF.chainsNC Q.cs (P1T51B.swapC χ) m) := by
  refine ⟨fk_maps Q hm hρ, fk_inj Q hm hρ, ?_⟩
  have himg : FK Q m ρ '' {C | IsCl χ m C} = P1PF.chainsNC Q.cs (P1T51B.swapC χ) m := by
    apply Set.eq_of_subset_of_ncard_le (fk_maps Q hm hρ).image_subset _ (Set.toFinite _)
    rw [(fk_inj Q hm hρ).ncard_image]
    exact chains_card Q hm hρ
  exact himg.ge

/-! ### `D_{≥1}(C) = D(C)` -/

theorem mem_ins {A : Type} {d : DecidableEq A} {x a : A} {s : Finset A} :
    x ∈ @insert A (Finset A) (@Finset.instInsert A d) a s ↔ x = a ∨ x ∈ s := Finset.mem_insert

theorem mem_er {A : Type} {d : DecidableEq A} {x a : A} {s : Finset A} :
    x ∈ @Finset.erase A d s a ↔ x ≠ a ∧ x ∈ s := Finset.mem_erase

theorem lex_ex {ρ : L → ℕ} {S T U : Finset L} {l k : L} (hT : ∀ x, x ∈ T ↔ x = l ∨ x ∈ S)
    (hU : ∀ x, x ∈ U ↔ x = k ∨ x ∈ S) (hl : l ∉ S) (hk : k ∉ S)
    (hinj : Set.InjOn ρ {x | x = l ∨ x ∈ U}) (hlt : ρ l < ρ k) : lexLt ρ T U := by
  have h := P1F3R.lexLt_exchange ρ S l k hl hk (hinj.mono fun x hx => by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    exact hx.imp id (hU x).2) hlt
  convert h using 1
  · ext x; exact (hT x).trans mem_ins.symm
  · ext x; exact (hU x).trans mem_ins.symm

theorem dge_one (hρ : IsLabOrd Q.cs χ m ρ) {C : Finset L} (hC : IsCl χ m C) :
    P7P28.Dge Q m ρ C 1 = Dset χ m ρ C := by
  have hCL := sub_labels χ hC
  have hout {k l : L} (hk : k ∈ C) (hcl : IsCl χ m (insert l (C.erase k))) : l ∉ C.erase k := by
    intro h
    have hc := hcl.2
    have h1 := Finset.card_erase_add_one hk
    rw [Finset.insert_eq_of_mem h, ← hC.2] at hc
    omega
  have hCe {k : L} (hk : k ∈ C) (x : L) : x ∈ C ↔ x = k ∨ x ∈ C.erase k := by
    rw [Finset.mem_erase]
    by_cases hx : x = k
    · simp [hx, hk]
    · simp [hx]
  ext k
  constructor
  · intro h
    obtain ⟨hk, hd⟩ := Finset.mem_filter.mp h
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    obtain ⟨hl, hcl, hlt⟩ := Finset.mem_filter.mp hl
    refine P1FCP.mem_filter_any.mpr ⟨hk, insert l (C.erase k), hcl,
      fun x hx => mem_ins.2 (Or.inr (mem_er.2 (mem_er.1 hx))), ?_⟩
    refine lex_ex Q (S := C.erase k) (fun x => mem_ins) (hCe hk) (hout hk hcl)
      (Finset.notMem_erase k C) (hρ.1.mono ?_) hlt
    rintro x (rfl | hx)
    · exact hl
    · exact hCL hx
  · intro h
    obtain ⟨hk, K, hK, hsub, hlex⟩ := P1FCP.mem_filter_any.mp h
    have hsub : C.erase k ⊆ K := fun x hx => hsub (mem_er.2 (mem_er.1 hx))
    obtain ⟨l, hlo, rfl⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hsub, by rw [Finset.card_erase_add_one hk, hC.2, hK.2]⟩
    have hl : l ∈ labelsM Q.cs m := sub_labels χ hK (Finset.mem_insert_self _ _)
    refine Finset.mem_filter.mpr ⟨hk, Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hK, ?_⟩⟩⟩
    by_contra hge
    have hne : l ≠ k := by
      rintro rfl
      rw [Finset.insert_erase hk] at hlex
      exact HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlex hlex
    have hlt : ρ k < ρ l := lt_of_le_of_ne (le_of_not_gt hge) fun e => hne (hρ.1 hl (hCL hk) e.symm)
    refine HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlex (lex_ex Q (S := C.erase k) (hCe hk)
      (fun x => mem_ins) (Finset.notMem_erase k C) hlo (hρ.1.mono ?_) hlt)
    rintro x (rfl | hx)
    · exact hCL hk
    · exact sub_labels χ hK hx

/-! ### The block map -/

theorem kk : κ * κ = 1 := HXP1T51BAux.Half.prod_mul_self χ false

theorem mem_par (hm : 0 < m) (hρ : IsLabOrd Q.cs χ m ρ) {C : Finset L} (hC : IsCl χ m C) (w : Q.G) :
    w ∈ PRINTBR.ncPar Q.cs (FK Q m ρ C ⟨0, hm⟩) ↔ κ * w * κ ∈ P1C53B.WF Q.cs χ (Dset χ m ρ C) := by
  have hs (v : V) : σ κ (σ κ v) = v := HXPRINTBR.invol Q.cs χ false v
  have hfix := (fk_data Q hm hρ hC ⟨0, hm⟩).1
  change PRINTBR.fixSp Q.cs (FK Q m ρ C ⟨0, hm⟩) = Submodule.span ℝ
    ((P7P28.Dge Q m ρ C 1).image (P7P28.xOf Q) : Set V) at hfix
  change PRINTBR.fixSp Q.cs _ ≤ PRINTBR.fixSp Q.cs w ↔ _
  rw [hfix, dge_one Q hρ hC, Submodule.span_le]
  simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
  constructor
  · intro h a ha
    have h1 : σ w (σ κ (lamL χ a)) = σ κ (lamL χ a) :=
      HXPRINTBR.mem_fix.mp (h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h1, hs]
  · intro h v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    apply HXPRINTBR.mem_fix.mpr
    have h1 := congrArg (σ κ) (h a ha)
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hs] at h1
    exact h1

theorem par_mul {π u v : Q.G} (hu : u ∈ PRINTBR.ncPar Q.cs π) (hv : v ∈ PRINTBR.ncPar Q.cs π) :
    u * v ∈ PRINTBR.ncPar Q.cs π := by
  intro x hx
  apply HXPRINTBR.mem_fix.mpr
  rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp (hv hx), HXPRINTBR.mem_fix.mp (hu hx)]

theorem par_inv {π u : Q.G} (hu : u ∈ PRINTBR.ncPar Q.cs π) : u⁻¹ ∈ PRINTBR.ncPar Q.cs π := by
  intro x hx
  apply HXPRINTBR.mem_fix.mpr
  conv_lhs => rw [← HXPRINTBR.mem_fix.mp (hu hx)]
  exact HXPRINTBR.sg_inv_sg Q.cs u x

theorem coset_eq_iff (π u v : Q.G) :
    PRINTBR.coset u (PRINTBR.ncPar Q.cs π) = PRINTBR.coset v (PRINTBR.ncPar Q.cs π) ↔
      u⁻¹ * v ∈ PRINTBR.ncPar Q.cs π := by
  have inc {a b : Q.G} (h : a⁻¹ * b ∈ PRINTBR.ncPar Q.cs π) :
      PRINTBR.coset b (PRINTBR.ncPar Q.cs π) ⊆ PRINTBR.coset a (PRINTBR.ncPar Q.cs π) := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨a⁻¹ * b * y, par_mul Q h hy, by group⟩
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ : v ∈ PRINTBR.coset u (PRINTBR.ncPar Q.cs π) :=
      h ▸ HXPRINTBR.self_mem_coset v (HXPRINTBR.one_mem_ncPar Q.cs π)
    rwa [he, inv_mul_cancel_left]
  · intro h
    refine Set.Subset.antisymm (inc ?_) (inc h)
    have := par_inv Q h
    rwa [mul_inv_rev, inv_inv] at this

theorem coset_coset (g u : Q.G) (S : Set Q.G) :
    PRINTBR.coset g (PRINTBR.coset u S) = PRINTBR.coset (g * u) S := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by group⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by group⟩

/-- The value of the block map on the block of `C` and `u` (in the coordinates of the paper on shellings). -/
def blockVal (hm : 0 < m) (ρ : L → ℕ) (C : Finset L) (u : Q.G) : (Fin m → Q.G) × Set Q.G :=
  (FK Q m ρ C, PRINTBR.coset (u * κ) (PRINTBR.ncPar Q.cs (FK Q m ρ C ⟨0, hm⟩)))

theorem block_iff (hm : 0 < m) (hρ : IsLabOrd Q.cs χ m ρ) {C K : Finset L} (hC : IsCl χ m C) (hK : IsCl χ m K)
    (u v : Q.G) :
    P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C u = P1BLK.parkBlock Q.cs χ (Dset χ m ρ K) K v ↔
      blockVal Q hm ρ C u = blockVal Q hm ρ K v := by
  obtain ⟨_, _, hpart, hco, _, hleast, _⟩ := P1BLK.unitProof_P1BLK.2.1 Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ
  have hsame (C : Finset L) (hC : IsCl χ m C) (u v : Q.G) :
      P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C u = P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C v ↔
        blockVal Q hm ρ C u = blockVal Q hm ρ C v := by
    rw [hco C u v hC]
    unfold blockVal
    rw [Prod.mk.injEq, coset_eq_iff, mem_par Q hm hρ hC]
    have hk := kk Q
    have hi' : κ⁻¹ = κ := HXPRINTBR.prod_inv_self Q.cs χ false
    have he : κ * ((u * κ)⁻¹ * (v * κ)) * κ = u⁻¹ * v := by
      rw [mul_inv_rev, hi']
      calc κ * (κ * u⁻¹ * (v * κ)) * κ = (κ * κ) * (u⁻¹ * v) * (κ * κ) := by group
        _ = u⁻¹ * v := by rw [hk, one_mul, mul_one]
    rw [he]
    simp
  constructor
  · intro h
    have h1 := (hleast C u hC).1
    obtain ⟨rfl, _⟩ := hpart C K u v _ hC hK h1 (h ▸ h1)
    exact (hsame C hC u v).1 h
  · intro h
    have hCK : C = K := fk_inj Q hm hρ hC hK (congrArg Prod.fst h)
    subst hCK
    exact (hsame C hC u v).2 h

theorem block_map (hm : 0 < m) (hρ : IsLabOrd Q.cs χ m ρ) :
    ∃ Φ : Finset (Finset (FussVtx Q.B)) → (Fin m → Q.G) × Set Q.G,
      Set.BijOn Φ (P1BLC.blkF Q.cs χ m ρ (fun _ => True)) (P1PF.PF Q.cs (P1T51B.swapC χ) m) ∧
      (∀ C z, IsCl χ m C → Φ (P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C (z * κ)) =
          (FK Q m ρ C, PRINTBR.coset z (PRINTBR.ncPar Q.cs (FK Q m ρ C ⟨0, hm⟩)))) ∧
      ∀ (w : Q.G), ∀ S ∈ P1BLC.blkF Q.cs χ m ρ (fun _ => True),
        Φ (S.image fun T => T.image (P1BLK.actVtx Q.cs w)) = P1PF.pfAct w (Φ S) := by
  let R (S : Finset (Finset (FussVtx Q.B))) (x : Finset L × Q.G) : Prop :=
    IsCl χ m x.1 ∧ S = P1BLK.parkBlock Q.cs χ (Dset χ m ρ x.1) x.1 x.2
  let Φ (S : Finset (Finset (FussVtx Q.B))) : (Fin m → Q.G) × Set Q.G :=
    if h : ∃ x, R S x then blockVal Q hm ρ h.choose.1 h.choose.2 else (1, ∅)
  have hΦ (C : Finset L) (u : Q.G) (hC : IsCl χ m C) :
      Φ (P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C u) = blockVal Q hm ρ C u := by
    have h : ∃ x, R (P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C u) x := ⟨(C, u), hC, rfl⟩
    have hs := h.choose_spec
    simp only [Φ]
    rw [dite_eq_left h]
    exact (block_iff Q hm hρ hs.1 hC _ _).1 hs.2.symm
  have hz (z : Q.G) : z * κ * κ = z := by rw [mul_assoc, kk Q, mul_one]
  refine ⟨Φ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨C, u, hC, rfl, _⟩
    rw [hΦ C u hC]
    exact ⟨fk_maps Q hm hρ hC, hm, u * κ, rfl⟩
  · rintro _ ⟨C, u, hC, rfl, _⟩ _ ⟨K, v, hK, rfl, _⟩ h
    rw [hΦ C u hC, hΦ K v hK] at h
    exact (block_iff Q hm hρ hC hK u v).2 h
  · rintro ⟨w, S⟩ ⟨hw, h0, v, hS⟩
    obtain ⟨C, hC, rfl⟩ := (fk_bij Q hm hρ).surjOn hw
    refine ⟨_, ⟨C, v * κ, hC, rfl, trivial⟩, ?_⟩
    rw [hΦ C _ hC]
    unfold blockVal
    rw [hz]
    exact Prod.ext rfl hS.symm
  · intro C z hC
    rw [hΦ C _ hC]
    unfold blockVal
    rw [hz]
  · rintro w _ ⟨C, u, hC, rfl, _⟩
    have hact := (P1BLK.unitProof_P1BLK.2.1 Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ).2.2.2.2.1 C u w hC
    have he : (P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C u).image (fun T => T.image (P1BLK.actVtx Q.cs w)) =
        P1BLK.parkBlock Q.cs χ (Dset χ m ρ C) C (w * u) := by
      rw [hact]
      congr!
    rw [he, hΦ C _ hC, hΦ C _ hC]
    unfold blockVal P1PF.pfAct
    rw [coset_coset, mul_assoc]

end
end HXP7FKBAux

theorem P7FKB.unitProof_P7FKB : P7FKB.UNIT_P7FKB := by
  intro Q m hm ρ hρ
  refine ⟨HXP7FKBAux.cox_swap Q, fun C hC => HXP7FKBAux.dge_one Q hρ hC, HXP7FKBAux.fk_inj Q hm hρ,
    HXP7FKBAux.fk_bij Q hm hρ, fun C hC => ?_, HXP7FKBAux.block_map Q hm hρ⟩
  rw [← HXP7FKBAux.dge_one Q hρ hC]
  exact (HXP7FKBAux.fk_data Q hm hρ hC ⟨0, hm⟩).1
