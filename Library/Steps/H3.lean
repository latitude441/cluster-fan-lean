/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Steps.H1
public import Library.Steps.E3a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace H3

open F26

/-- `χ.colour j = e`; `J'`: `χ.colour i = !e`:
(a) Let `γ ∈ N⁺(Y)`, and for every `j ∈ J` with `α_j ≠ γ` let `Y` have a point at which `(α_j, ·) > 0`.  Then `Σ_γ` has
a generic point `y ∈ overline(Y)` with `(α_j, y) > 0` for all `j ∈ J` with `α_j ≠ γ`.
(b) Let `γ ∈ N⁻(Y)`, and for every `i ∈ J'` with `α_i ≠ γ` let `Y` have a point at which `(α_i, ·) < 0`.  Then `Σ_γ` has
a generic point `y ∈ overline(Y)` with `(α_i, y) < 0` for all `i ∈ J'` with `α_i ≠ γ`. -/
def UNIT_H3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    -- (a)
    (∀ γ ∈ C2.NPlus χ e N Y,
      (∀ j : B, χ.colour j = e → simpleRoot j ≠ γ → ∃ z ∈ Y, 0 < E1.formP M (simpleRoot j) z) →
      ∃ y ∈ C2.Cl Y, C2.IsGeneric χ e γ y ∧ ∀ j : B, χ.colour j = e → simpleRoot j ≠ γ →
        0 < E1.formP M (simpleRoot j) y) ∧
    -- (b)
    (∀ γ ∈ C2.NMinus χ e N Y,
      (∀ i : B, χ.colour i = !e → simpleRoot i ≠ γ → ∃ z ∈ Y, E1.formP M (simpleRoot i) z < 0) →
      ∃ y ∈ C2.Cl Y, C2.IsGeneric χ e γ y ∧ ∀ i : B, χ.colour i = !e → simpleRoot i ≠ γ →
        E1.formP M (simpleRoot i) y < 0)

end H3

namespace HXH3Aux

open F26

section Alg

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the reflection of a root in a simple root is a root. -/
theorem refl_root (cs : CoxeterSystem M W) (k : B) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    β - (E1.formP M (simpleRoot k) β) • simpleRoot k ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := hβ
  refine ⟨cs.simple k * w, i, ?_⟩
  have h := F16.Glue.geometricRepresentation_simple_apply cs k
    (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i))
  have h2 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k * w) (F16.simpleRoot i) =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple k)
        (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) := by
    rw [map_mul]; rfl
  exact h2.trans h

/-- a simple root is non-basic in no plane. -/
theorem not_nonBasic_simple (cs : CoxeterSystem M W) (Ψ : Set (B →₀ ℝ)) (j : B) :
    ¬ G1.IsNonBasic cs Ψ (simpleRoot j) := by
  classical
  rintro ⟨hΨ, hpos, hnb⟩
  apply hnb
  refine ⟨hΨ, hpos, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  have hcoord : ∀ k, (simpleRoot j : B →₀ ℝ) k = ∑ β ∈ T, c β * β k := by
    intro k
    conv_lhs => rw [hsum]
    simp [Finset.sum_apply']
  have hnn : ∀ β ∈ T, ∀ k, 0 ≤ c β * β k := fun β hβ k =>
    mul_nonneg (hT β hβ).2.2.2 ((hT β hβ).2.1.2 k)
  have hj1 : ∑ β ∈ T, c β * β j = 1 := by
    rw [← hcoord j]; simp [simpleRoot]
  have hex : ∃ β ∈ T, c β * β j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_eq_zero hcon] at hj1
    exact zero_ne_one hj1
  obtain ⟨β, hβT, hβne⟩ := hex
  have hcb : 0 < c β := by
    rcases (hT β hβT).2.2.2.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hβne; exact absurd rfl hβne
  have hoth : ∀ k, k ≠ j → β k = 0 := by
    intro k hk
    have hk0 : ∑ β ∈ T, c β * β k = 0 := by
      rw [← hcoord k]; simp [simpleRoot, Finsupp.single_apply, Ne.symm hk]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => hnn β hβ k)).1 hk0 β hβT
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcb.ne'
    · exact h
  have hβj : 0 ≤ β j := (hT β hβT).2.1.2 j
  have hβeq : β = (β j) • (simpleRoot j : B →₀ ℝ) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [simpleRoot]
    · simp [simpleRoot, Finsupp.single_apply, Ne.symm hk, hoth k hk]
  have hn := HXG2Aux.form_root cs (hT β hβT).2.1.1
  have hn2 : E1.formP M β β = β j * β j * 2 := by
    conv_lhs => rw [hβeq]
    have hG : E1.formP M (simpleRoot j) (simpleRoot j) = 2 := HXE1Aux.G_self j
    rw [HXG2Aux.formP_smul, hG]
  have hb1 : β j = 1 := by
    have : β j * β j = 1 := by linarith
    nlinarith
  apply (hT β hβT).2.2.1
  rw [hβeq, hb1, one_smul]

/-- the wall of a simple root is its whole hyperplane. -/
theorem wall_simple (χ : Bicolouring cs) (e : Bool) (j : B) (x : B →₀ ℝ)
    (hx : E1.formP M (simpleRoot j) x = 0) : x ∈ G2.Wall χ e (simpleRoot j) :=
  ⟨hx, fun Ψ _ hnb _ _ => absurd hnb (not_nonBasic_simple cs Ψ j)⟩

/-- a positive root supported on a set `A` of pairwise orthogonal simple roots is one of them. -/
theorem root_single (cs : CoxeterSystem M W) (A : Finset B)
    (horth : ∀ j ∈ A, ∀ k ∈ A, j ≠ k → E1.formP M (simpleRoot j) (simpleRoot k) = 0)
    {β : B →₀ ℝ} (hβ : β ∈ roots cs) (hpos : ∀ i, 0 ≤ β i) (hsupp : ∀ k, k ∉ A → β k = 0) :
    ∃ j ∈ A, β = simpleRoot j := by
  classical
  have hne := F26.Glue.root_ne_zero cs hβ
  obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
    by_contra h; push_neg at h; exact hne (Finsupp.ext h)
  have hkA : k ∈ A := by
    by_contra h; exact hk (hsupp k h)
  have hkpos : 0 < β k := lt_of_le_of_ne (hpos k) (Ne.symm hk)
  have hform : E1.formP M (simpleRoot k) β = 2 * β k := by
    rw [HXE1Aux.expandR (simpleRoot k) β, Finset.sum_eq_single k]
    · have hG : E1.formP M (simpleRoot k) (F16.simpleRoot k) = 2 := HXE1Aux.G_self k
      rw [hG]; ring
    · intro l _ hl
      by_cases hlA : l ∈ A
      · have h0 : E1.formP M (simpleRoot k) (F16.simpleRoot l) = 0 := horth k hkA l hlA (Ne.symm hl)
        rw [h0]; ring
      · rw [hsupp l hlA]; ring
    · intro h; exact absurd (Finset.mem_univ k) h
  by_cases hl : ∃ l, l ≠ k ∧ β l ≠ 0
  · exfalso
    obtain ⟨l, hlk, hl0⟩ := hl
    have hlpos : 0 < β l := lt_of_le_of_ne (hpos l) (Ne.symm hl0)
    have hr := refl_root cs k hβ
    rw [hform] at hr
    have hkc : (β - (2 * β k) • (simpleRoot k : B →₀ ℝ)) k = - β k := by
      simp [simpleRoot]; ring
    have hlc : (β - (2 * β k) • (simpleRoot k : B →₀ ℝ)) l = β l := by
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hlk]
    rcases (F26.Glue.root_nonneg_or_nonpos cs _ hr).1 with h | h
    · have := h k; rw [hkc] at this; linarith
    · have := h l; rw [hlc] at this; linarith
  · push_neg at hl
    refine ⟨k, hkA, ?_⟩
    have hβeq : β = (β k) • (simpleRoot k : B →₀ ℝ) := by
      ext m
      by_cases hm : m = k
      · subst hm; simp [simpleRoot]
      · simp [simpleRoot, Finsupp.single_apply, Ne.symm hm, hl m hm]
    have hn := HXG2Aux.form_root cs hβ
    have hG : E1.formP M (simpleRoot k) (simpleRoot k) = 2 := HXE1Aux.G_self k
    have hn2 : E1.formP M β β = β k * β k * 2 := by
      conv_lhs => rw [hβeq]
      rw [HXG2Aux.formP_smul, hG]
    have hb1 : β k = 1 := by
      have : β k * β k = 1 := by linarith
      nlinarith
    rw [hβeq, hb1, one_smul]

/-- the labels of a cluster face other than `-α_j` have coefficient `0` at `j` when `-α_j` is in the face. -/
theorem comp_zero (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ))
    (hSg : S ∈ F16.gammaC (Glue.toF16 χ)) (j : B) (hm : -simpleRoot j ∈ S) :
    ∀ b ∈ S, b ≠ -simpleRoot j → b j = 0 := by
  classical
  have hSa : S ⊆ F16.aPos cs := HXG4aAux.gamma_sub (Glue.toF16 χ) hSg
  intro b hb hne
  have hSg' := hSg
  unfold F16.gammaC at hSg'
  have hc : F16.Compat (Glue.toF16 χ) (-simpleRoot j) b :=
    (Finset.mem_filter.1 hSg').2 _ hm b hb (Ne.symm hne)
  exact ((E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).1.2.2.2 j b (hSa hb) hne).1 hc

/-- the structure of `Φ_{S'}`: every root of `Φ_{S'}` is `c γ` plus a combination of the `α_j`, `j ∈ A`. -/
theorem phi_struct (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (S' : Finset (B →₀ ℝ))
    (hS' : S' ∈ F16.gammaC (Glue.toF16 χ)) (A : Finset B)
    (hγr : γ ∈ roots cs) (hγA : ∀ j ∈ A, γ j = 0) (hγS : γ ∈ G3.PhiS χ e S')
    (hAS : ∀ j ∈ A, simpleRoot j ∈ G3.PhiS χ e S')
    (hcard : S'.card + A.card + 1 = Fintype.card B) :
    ∀ δ ∈ G3.PhiS χ e S', ∃ c : ℝ, ∀ k, k ∉ A → δ k = c * γ k := by
  classical
  have hF : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e S')) + S'.card = Fintype.card B :=
    F1C.unitProof_F1C B W M cs (Glue.toF16 χ) e S' hS'
  have hfr : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e S')) = A.card + 1 := by omega
  let v : Option ↥A → (B →₀ ℝ) := fun o => o.elim γ (fun j => simpleRoot j.1)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoord : ∀ k, g none * γ k + ∑ j : ↥A, g (some j) * (simpleRoot j.1 : B →₀ ℝ) k = 0 := by
      intro k
      have := congrArg (fun f : B →₀ ℝ => f k) hg
      simpa [Fintype.sum_option, v, Finset.sum_apply'] using this
    have hsome : ∀ j : ↥A, g (some j) = 0 := by
      intro j
      have := hcoord j.1
      rw [hγA j.1 j.2, Finset.sum_eq_single j] at this
      · simpa [simpleRoot] using this
      · intro j' _ hj'
        have : j.1 ≠ j'.1 := fun h => hj' (Subtype.ext h.symm)
        simp [simpleRoot, Finsupp.single_apply, this]
      · simp
    have hnone : g none = 0 := by
      have hg2 : g none • γ = 0 := by
        ext k
        have := hcoord k
        simp [hsome] at this
        simpa using this
      rcases smul_eq_zero.1 hg2 with h | h
      · exact h
      · exact absurd h (F26.Glue.root_ne_zero cs hγr)
    intro o
    cases o with
    | none => exact hnone
    | some j => exact hsome j
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = A.card + 1 := by
    rw [finrank_span_eq_card hli]; simp
  have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (G3.PhiS χ e S') := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    apply Submodule.subset_span
    cases o with
    | none => exact hγS
    | some j => exact hAS j.1 j.2
  have heq := Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hfr.symm)
  intro δ hδ
  have hmem : δ ∈ Submodule.span ℝ (Set.range v) := by
    rw [heq]; exact Submodule.subset_span hδ
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨g none, fun k hk => ?_⟩
  rw [← hg]
  simp only [Fintype.sum_option, v]
  simp only [Option.elim, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply']
  rw [Finset.sum_eq_zero (fun j _ => ?_), add_zero]
  have : j.1 ≠ k := fun h => hk (h ▸ j.2)
  simp [simpleRoot, Finsupp.single_apply, this]

/-- `y ∈ Cl Y` and a sign on `Y` give the weak sign at `y`. -/
theorem cl_nonneg {Y : Set (B →₀ ℝ)} (β : B →₀ ℝ) (c : ℝ) (h : ∀ z ∈ Y, 0 < c * E1.formP M β z)
    (y : B →₀ ℝ) (hy : y ∈ C2.Cl Y) : 0 ≤ c * E1.formP M β y := by
  by_contra hlt
  push_neg at hlt
  have hK0 : 0 ≤ ∑ l, |E1.formP M β (F16.simpleRoot l)| := Finset.sum_nonneg fun l _ => abs_nonneg _
  set K := ∑ l, |E1.formP M β (F16.simpleRoot l)| with hK
  set a := -(c * E1.formP M β y) with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hcK : 0 ≤ |c| * K := mul_nonneg (abs_nonneg c) hK0
  have hε : 0 < a / (2 * (|c| * K + 1)) := by positivity
  obtain ⟨z, hz, hzε⟩ := hy _ hε
  have hnear := HXG5Aux.near (M := M) β z y _ hzε
  have hcz := h z hz
  set ε := a / (2 * (|c| * K + 1)) with hεdef
  have hε2 : ε * (|c| * K + 1) = a / 2 := by rw [hεdef]; field_simp
  have hεK : ε * (|c| * K) ≤ a / 2 := by nlinarith [hε.le]
  have hdiff : |c * (E1.formP M β z - E1.formP M β y)| ≤ a / 2 := by
    rw [abs_mul]
    calc |c| * |E1.formP M β z - E1.formP M β y| ≤ |c| * (ε * K) :=
          mul_le_mul_of_nonneg_left hnear (abs_nonneg c)
      _ = ε * (|c| * K) := by ring
      _ ≤ a / 2 := hεK
  have := (abs_le.1 hdiff).2
  nlinarith

/-- a convex set outside `O(N)` that meets the piece `Y` lies in `Y`. -/
theorem sub_piece (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) (H : Set (B →₀ ℝ))
    (hH : ∀ a ∈ H, ∀ b ∈ H, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → p • a + q • b ∈ H)
    (hHO : ∀ x ∈ H, x ∉ C1.ON χ e N) (y : B →₀ ℝ) (hyY : y ∈ Y) (hyH : y ∈ H) : H ⊆ Y := by
  obtain ⟨-, -, -, -, -, -, -, -, hlast⟩ := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  intro z hz
  exact hlast y z hyY (fun p q hp hq hpq => hHO _ (hH y hyH z hz p q hp hq hpq))

theorem form_expand (u x : B →₀ ℝ) : E1.formP M u x = ∑ l, u l * E1.formP M (simpleRoot l) x := by
  have h := HXE1Aux.expandR (M := M) x u
  rw [HXE1Aux.fsymm u x, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : E1.formP M x (F16.simpleRoot l) = E1.formP M (simpleRoot l) x := HXE1Aux.fsymm _ _
  rw [h2]

theorem formP_sum' {ι : Type} (s : Finset ι) (c : ι → ℝ) (v : ι → B →₀ ℝ) (u : B →₀ ℝ) :
    E1.formP M u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * E1.formP M u (v i) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

theorem formP_sub' (u a b : B →₀ ℝ) : E1.formP M u (a - b) = E1.formP M u a - E1.formP M u b := by
  unfold E1.formP
  rw [map_sub]; ring

theorem form_decomp (A : Finset B) (γ δ : B →₀ ℝ) (c : ℝ) (hγA : ∀ j ∈ A, γ j = 0)
    (hδ : ∀ k, k ∉ A → δ k = c * γ k) (x : B →₀ ℝ) :
    E1.formP M δ x = c * E1.formP M γ x + ∑ j ∈ A, δ j * E1.formP M (simpleRoot j) x := by
  classical
  rw [form_expand δ x, form_expand γ x]
  have h1 := Finset.sum_add_sum_compl A (fun l => δ l * E1.formP M (simpleRoot l) x)
  have h2 := Finset.sum_add_sum_compl A (fun l => γ l * E1.formP M (simpleRoot l) x)
  rw [Finset.sum_eq_zero (s := A) (fun l hl => by rw [hγA l hl, zero_mul]), zero_add] at h2
  have h3 : ∑ l ∈ Aᶜ, δ l * E1.formP M (simpleRoot l) x = c * ∑ l ∈ Aᶜ, γ l * E1.formP M (simpleRoot l) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hδ l (Finset.mem_compl.1 hl)]; ring
  rw [← h1, ← h2, h3]; ring

theorem c_nonneg (A : Finset B) (γ δ : B →₀ ℝ) (c : ℝ) (hγpos : ∀ i, 0 ≤ γ i) (hγ0 : γ ≠ 0)
    (hγA : ∀ j ∈ A, γ j = 0) (hδpos : ∀ i, 0 ≤ δ i) (hδ : ∀ k, k ∉ A → δ k = c * γ k) : 0 ≤ c := by
  obtain ⟨k, hk⟩ : ∃ k, γ k ≠ 0 := by
    by_contra h; push_neg at h; exact hγ0 (Finsupp.ext h)
  have hkA : k ∉ A := fun h => hk (hγA k h)
  have hkpos : 0 < γ k := lt_of_le_of_ne (hγpos k) (Ne.symm hk)
  have := hδpos k
  rw [hδ k hkA] at this
  by_contra hc
  push_neg at hc
  nlinarith

theorem vec_zero (A : Finset B) (γ δ : B →₀ ℝ) (c : ℝ) (hc : c = 0) (hδA : ∀ j ∈ A, δ j = 0)
    (hδ : ∀ k, k ∉ A → δ k = c * γ k) : δ = 0 := by
  ext k
  by_cases hk : k ∈ A
  · simpa using hδA k hk
  · rw [hδ k hk, hc]; simp

theorem dual_vec (A : Finset B)
    (horth : ∀ j ∈ A, ∀ k ∈ A, j ≠ k → E1.formP M (simpleRoot j) (simpleRoot k) = 0)
    (cs : CoxeterSystem M W) (γ : B →₀ ℝ) (hγpos : ∀ i, 0 ≤ γ i) (hγ0 : γ ≠ 0)
    (hγA : ∀ j ∈ A, γ j = 0) :
    ∃ ν : B →₀ ℝ, (∀ j ∈ A, E1.formP M (simpleRoot j) ν = 0) ∧ 0 < E1.formP M γ ν := by
  classical
  set ν : B →₀ ℝ := γ - ∑ i ∈ A, (E1.formP M (simpleRoot i) γ / 2) • (simpleRoot i : B →₀ ℝ) with hν
  have hN1 : ∀ j ∈ A, E1.formP M (simpleRoot j) ν = 0 := by
    intro j hj
    rw [hν, formP_sub', formP_sum', Finset.sum_eq_single j]
    · have hG : E1.formP M (simpleRoot j) (simpleRoot j) = 2 := HXE1Aux.G_self j
      rw [hG]; ring
    · intro i hi hij
      rw [horth j hj i hi (Ne.symm hij)]; ring
    · intro h; exact absurd hj h
  refine ⟨ν, hN1, ?_⟩
  have hk : ∃ k, k ∉ A ∧ 0 < γ k := by
    obtain ⟨k, hk⟩ : ∃ k, γ k ≠ 0 := by
      by_contra h; push_neg at h; exact hγ0 (Finsupp.ext h)
    exact ⟨k, fun h => hk (hγA k h), lt_of_le_of_ne (hγpos k) (Ne.symm hk)⟩
  obtain ⟨k, hkA, hkpos⟩ := hk
  have hν0 : ν ≠ 0 := by
    intro h
    have h1 : ν k = γ k := by
      rw [hν]
      simp only [Finsupp.sub_apply, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero (fun i hi => ?_), sub_zero]
      have : i ≠ k := fun h => hkA (h ▸ hi)
      simp [simpleRoot, Finsupp.single_apply, this]
    rw [h] at h1
    simp at h1
    linarith
  have hpos := C2u.formP_pos cs ν hν0
  have hsym := HXE1Aux.fsymm (M := M) ν γ
  have hexp : E1.formP M ν ν = E1.formP M ν γ := by
    have : E1.formP M ν ν = E1.formP M ν γ - ∑ i ∈ A, (E1.formP M (simpleRoot i) γ / 2) * E1.formP M ν (simpleRoot i) := by
      conv_lhs => rw [hν]
      rw [formP_sub', formP_sum']
    rw [this, Finset.sum_eq_zero (fun i hi => ?_), sub_zero]
    rw [HXE1Aux.fsymm ν (simpleRoot i)]
    have := hN1 i hi
    rw [this]; ring
  rw [HXE1Aux.fsymm γ ν]
  linarith

theorem formP_add' (u a b : B →₀ ℝ) : E1.formP M u (a + b) = E1.formP M u a + E1.formP M u b := by
  unfold E1.formP
  rw [map_add]; ring

theorem formP_P (u y' ν w : B →₀ ℝ) (a b : ℝ) :
    E1.formP M u (y' + a • ν + b • w) = E1.formP M u y' + a * E1.formP M u ν + b * E1.formP M u w := by
  rw [formP_add', formP_add', C2y.formP_smul_right, C2y.formP_smul_right]

theorem comb_pos {p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hu : 0 < u) (hv : 0 < v) :
    0 < p * u + q * v := by
  rcases hp.lt_or_eq with h | h
  · have h1 := mul_pos h hu
    have h2 := mul_nonneg hq hv.le
    linarith
  · have hq1 : q = 1 := by linarith
    rw [← h, hq1]; linarith

theorem sm_le {v : ℝ} {ε t a : ℝ} (h : |t * v| < ε) (ha : |a| ≤ t) : |a * v| < ε := by
  have h1 : |a * v| ≤ |t * v| := by
    rw [abs_mul, abs_mul]
    have : |t| = t := abs_of_nonneg ((abs_nonneg a).trans ha)
    rw [this]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg v)
  exact lt_of_le_of_lt h1 h

theorem conv_H (y' γ : B →₀ ℝ) (ρ : ℝ) (A : Finset B) (ε s : ℝ) :
    ∀ a ∈ {x : B →₀ ℝ | (∀ i, |x i - y' i| < ρ) ∧ 0 < ε * E1.formP M γ x ∧
        ∀ j ∈ A, 0 < s * (ε * E1.formP M (simpleRoot j) x)},
      ∀ b ∈ {x : B →₀ ℝ | (∀ i, |x i - y' i| < ρ) ∧ 0 < ε * E1.formP M γ x ∧
        ∀ j ∈ A, 0 < s * (ε * E1.formP M (simpleRoot j) x)},
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      p • a + q • b ∈ {x : B →₀ ℝ | (∀ i, |x i - y' i| < ρ) ∧ 0 < ε * E1.formP M γ x ∧
        ∀ j ∈ A, 0 < s * (ε * E1.formP M (simpleRoot j) x)} := by
  rintro a ⟨ha1, ha2, ha3⟩ b ⟨hb1, hb2, hb3⟩ p q hp hq hpq
  refine ⟨C2c.box_comb a b y' ρ p q hp hq hpq ha1 hb1, ?_, fun j hj => ?_⟩
  · rw [C2c.formP_comb2]
    have := comb_pos hp hq hpq ha2 hb2
    linarith
  · rw [C2c.formP_comb2]
    have := comb_pos hp hq hpq (ha3 j hj) (hb3 j hj)
    nlinarith

theorem pi_gamma (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (S' : Finset (B →₀ ℝ)) (A : Finset B)
    (hγp : γ ∈ positiveRoots cs) (hγA : ∀ j ∈ A, γ j = 0) (hγS : γ ∈ G3.PhiS χ e S')
    (hstruct : ∀ δ ∈ G3.PhiS χ e S', ∃ c : ℝ, ∀ k, k ∉ A → δ k = c * γ k) :
    γ ∈ G5.PiS χ e S' := by
  classical
  refine ⟨hγS, hγp, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  have hγ0 := F26.Glue.root_ne_zero cs hγp.1
  have hcoord : ∀ k, γ k = ∑ β ∈ T, c β * β k := by
    intro k
    conv_lhs => rw [hsum]
    simp [Finset.sum_apply']
  have hnn : ∀ β ∈ T, ∀ k, 0 ≤ c β * β k := fun β hβ k =>
    mul_nonneg (hT β hβ).2.2.2 ((hT β hβ).2.1.2 k)
  have hall : ∀ β ∈ T, c β = 0 := by
    intro β hβ
    by_contra hne
    have hA0 : ∀ k ∈ A, β k = 0 := by
      intro k hk
      have h0 : ∑ β ∈ T, c β * β k = 0 := by rw [← hcoord k]; exact hγA k hk
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => hnn β hβ k)).1 h0 β hβ
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨c', hc'⟩ := hstruct β (hT β hβ).1
    have hβeq : β = c' • γ := by
      ext k
      by_cases hk : k ∈ A
      · simp [hA0 k hk, hγA k hk]
      · simp [hc' k hk]
    have hn := HXG2Aux.form_root cs (hT β hβ).2.1.1
    have hnγ := HXG2Aux.form_root cs hγp.1
    have h2 : E1.formP M β β = c' * c' * E1.formP M γ γ := by
      conv_lhs => rw [hβeq]
      exact HXG2Aux.formP_smul γ γ c' c'
    have hc'nn : 0 ≤ c' := c_nonneg A γ β c' hγp.2 hγ0 hγA (hT β hβ).2.1.2 hc'
    have h1 : c' * c' = 1 := by rw [hn, hnγ] at h2; linarith
    have : c' = 1 := by nlinarith
    exact (hT β hβ).2.2.1 (by rw [hβeq, this, one_smul])
  have : γ = 0 := by
    rw [hsum]; exact Finset.sum_eq_zero (fun β hβ => by rw [hall β hβ, zero_smul])
  exact hγ0 this

set_option maxHeartbeats 4000000 in
theorem core_main (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (P : B → Prop)
    (hlam : ∀ j, P j → ∀ b : B →₀ ℝ,
      E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) = ε * b j)
    (hlam' : ∀ l j : B, l ≠ j →
      E1.formP M (simpleRoot l) (E1.lamP (Glue.toF16 χ) e (-simpleRoot j)) = 0)
    (hH1 : ∀ (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)), G4.IsCarrier χ e y S → ∀ j, P j →
      (ε * E1.formP M (simpleRoot j) y < 0 ↔ -simpleRoot j ∈ S) ∧
      (ε * E1.formP M (simpleRoot j) y < 0 → ∀ δ ∈ G5.Ro χ e y, δ j = 0) ∧
      (E1.formP M (simpleRoot j) y = 0 → simpleRoot j ∈ G5.Ro χ e y))
    (horth : ∀ j k, P j → P k → j ≠ k → E1.formP M (simpleRoot j) (simpleRoot k) = 0)
    (γ : B →₀ ℝ) (hγN : γ ∈ N) (y0 : B →₀ ℝ) (hy0 : y0 ∈ C2.Cl Y) (hg0 : C2.IsGeneric χ e γ y0)
    (hsg : ∀ z ∈ Y, 0 < ε * E1.formP M γ z)
    (hz : ∀ j, P j → simpleRoot j ≠ γ → ∃ z ∈ Y, 0 < ε * E1.formP M (simpleRoot j) z) :
    ∃ y ∈ C2.Cl Y, C2.IsGeneric χ e γ y ∧
      ∀ j, P j → simpleRoot j ≠ γ → 0 < ε * E1.formP M (simpleRoot j) y := by
  classical
  have hεsq : ε * ε = 1 := by rcases hε with h | h <;> subst h <;> norm_num
  obtain ⟨-, -, -, -, hb3, -, -, hc, -, -, -, -, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hN hY
  obtain ⟨-, hYO, -, hYconv, -, -, -, -, -⟩ := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  -- the carrier of y0
  obtain ⟨S, hSg, t, ht, hy0t⟩ := (F2A.unitProof_F2A _ _ _ cs (Glue.toF16 χ) e).1 y0
  have hS : G4.IsCarrier χ e y0 S := ⟨hSg, t, ht, hy0t⟩
  obtain ⟨hγp, hγS, -⟩ := C2n.ro_generic χ e γ y0 S hg0 hS
  have hγRo : γ ∈ G5.Ro χ e y0 := by
    unfold C2.IsGeneric at hg0; rw [hg0]; exact Set.mem_singleton γ
  have hγroot : γ ∈ roots cs := hγp.1
  have hγ0 : γ ≠ 0 := F26.Glue.root_ne_zero cs hγroot
  -- the set A of the negative nodes
  obtain ⟨A, hAdef⟩ : ∃ A : Finset B, A = Finset.univ.filter
      (fun j => P j ∧ ε * E1.formP M (simpleRoot j) y0 < 0) := ⟨_, rfl⟩
  have hAmem : ∀ j, j ∈ A ↔ P j ∧ ε * E1.formP M (simpleRoot j) y0 < 0 := by
    intro j; rw [hAdef]; simp
  have hAP : ∀ j ∈ A, P j := fun j hj => ((hAmem j).1 hj).1
  have hAneg : ∀ j ∈ A, ε * E1.formP M (simpleRoot j) y0 < 0 := fun j hj => ((hAmem j).1 hj).2
  have hAm : ∀ j ∈ A, -simpleRoot j ∈ S := fun j hj =>
    ((hH1 y0 S hS j (hAP j hj)).1).1 (hAneg j hj)
  have hγA : ∀ j ∈ A, γ j = 0 := fun j hj => (hH1 y0 S hS j (hAP j hj)).2.1 (hAneg j hj) γ hγRo
  have hAnotγ : ∀ j ∈ A, simpleRoot j ≠ γ := by
    intro j hj h
    have := hγA j hj
    rw [← h] at this
    simp [simpleRoot] at this
  have hAorth : ∀ j ∈ A, ∀ k ∈ A, j ≠ k → E1.formP M (simpleRoot j) (simpleRoot k) = 0 :=
    fun j hj k hk hjk => horth j k (hAP j hj) (hAP k hk) hjk
  -- Step 1: alpha_j not in N for j in A
  have hαN : ∀ j ∈ A, simpleRoot j ∉ N := by
    intro j hj hjN
    obtain ⟨z0, hz0Y, hz0⟩ := hz j (hAP j hj) (hAnotγ j hj)
    have hall : ∀ z ∈ Y, 0 < ε * E1.formP M (simpleRoot j) z := by
      intro z hzY
      by_contra hle
      push_neg at hle
      set u := ε * E1.formP M (simpleRoot j) z0 with hu
      set v := ε * E1.formP M (simpleRoot j) z with hv
      have huv : 0 < u - v := by linarith
      have hm := hYconv z0 hz0Y z hzY (-v / (u - v)) (u / (u - v)) (by
        apply div_nonneg <;> linarith) (by apply div_nonneg <;> linarith) (by field_simp; ring)
      have hzero : E1.formP M (simpleRoot j) ((-v / (u - v)) • z0 + (u / (u - v)) • z) = 0 := by
        rw [C2c.formP_comb2]
        have h1 : ε * E1.formP M (simpleRoot j) z0 = u := hu.symm
        have h2 : ε * E1.formP M (simpleRoot j) z = v := hv.symm
        have : ε * ((-v / (u - v)) * E1.formP M (simpleRoot j) z0 + (u / (u - v)) * E1.formP M (simpleRoot j) z) = 0 := by
          have e1 : ε * ((-v / (u - v)) * E1.formP M (simpleRoot j) z0 + (u / (u - v)) * E1.formP M (simpleRoot j) z)
              = (-v / (u - v)) * (ε * E1.formP M (simpleRoot j) z0) + (u / (u - v)) * (ε * E1.formP M (simpleRoot j) z) := by ring
          rw [e1, h1, h2]; field_simp; ring
        rcases hε with h | h <;> rw [h] at this <;> linarith
      have hmO : ((-v / (u - v)) • z0 + (u / (u - v)) • z) ∈ C1.ON χ e N := by
        simp only [C1.ON, Set.mem_iUnion]
        exact ⟨simpleRoot j, hjN, wall_simple χ e j _ hzero⟩
      exact hYO _ hm hmO
    have := cl_nonneg (M := M) (simpleRoot j) ε hall y0 hy0
    have := hAneg j hj
    linarith
  -- the face S' and the point y'
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (B →₀ ℝ), T = A.image (fun j => -simpleRoot j) := ⟨_, rfl⟩
  have hTmem : ∀ j ∈ A, -simpleRoot j ∈ T := fun j hj => by
    rw [hTdef]; exact Finset.mem_image_of_mem _ hj
  have hTS : T ⊆ S := by
    intro b hb
    rw [hTdef] at hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    exact hAm j hj
  obtain ⟨S', hS'def⟩ : ∃ S' : Finset (B →₀ ℝ), S' = S \ T := ⟨_, rfl⟩
  have hS'S : S' ⊆ S := by rw [hS'def]; exact Finset.sdiff_subset
  have hS'g : S' ∈ F16.gammaC (Glue.toF16 χ) := by
    have h := hSg
    rw [F16.CpfApi.mem_gammaC_iff] at h ⊢
    exact ⟨hS'S.trans h.1, fun a ha b hb hab => h.2 a (hS'S ha) b (hS'S hb) hab⟩
  obtain ⟨y', hy'⟩ : ∃ y' : B →₀ ℝ, y' = ∑ b ∈ S', t b • E1.lamP (Glue.toF16 χ) e b := ⟨_, rfl⟩
  have hS'car : G4.IsCarrier χ e y' S' := ⟨hS'g, t, fun b hb => ht b (hS'S hb), hy'⟩
  have hy0split : y0 = y' + ∑ b ∈ T, t b • E1.lamP (Glue.toF16 χ) e b := by
    rw [hy0t, hy', hS'def]
    exact (Finset.sum_sdiff hTS (f := fun b => t b • E1.lamP (Glue.toF16 χ) e b)).symm
  -- labels of S' have coefficient 0 at the nodes of A
  have hbj0 : ∀ j ∈ A, ∀ b ∈ S', b j = 0 := by
    intro j hj b hb
    rw [hS'def] at hb
    obtain ⟨hbS, hbT⟩ := Finset.mem_sdiff.1 hb
    exact comp_zero χ e S hSg j (hAm j hj) b hbS (fun h => hbT (h ▸ hTmem j hj))
  have hpairA : ∀ j ∈ A, ∀ b ∈ S', E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) = 0 := by
    intro j hj b hb
    rw [hlam j (hAP j hj) b, hbj0 j hj b hb, mul_zero]
  have hy'A : ∀ j ∈ A, E1.formP M (simpleRoot j) y' = 0 := by
    intro j hj
    rw [hy', formP_sum']
    exact Finset.sum_eq_zero (fun b hb => by rw [hpairA j hj b hb, mul_zero])
  have hγS' : γ ∈ G3.PhiS χ e S' := ⟨hγroot, fun b hb => hγS.2 b (hS'S hb)⟩
  have hγy' : E1.formP M γ y' = 0 := by
    rw [hy', formP_sum']
    exact Finset.sum_eq_zero (fun b hb => by rw [hγS'.2 b hb, mul_zero])
  have hγy0 : E1.formP M γ y0 = 0 := hγRo.2.1
  -- off A the form values of y' and y0 agree
  have hy'off : ∀ l, l ∉ A → E1.formP M (simpleRoot l) y' = E1.formP M (simpleRoot l) y0 := by
    intro l hl
    rw [hy0split, formP_add', formP_sum']
    have : ∑ b ∈ T, t b * E1.formP M (simpleRoot l) (E1.lamP (Glue.toF16 χ) e b) = 0 := by
      refine Finset.sum_eq_zero (fun b hb => ?_)
      rw [hTdef] at hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      rw [hlam' l j (fun h => hl (h ▸ hj)), mul_zero]
    rw [this, add_zero]
  -- the dimension count
  have hcardS : S.card = Fintype.card B - 1 := C2n.card_generic χ e γ y0 S hg0 hS
  have hTcard : T.card = A.card := by
    rw [hTdef]
    refine Finset.card_image_of_injective _ (fun j k h => ?_)
    by_contra hjk
    have h2 := congrArg (fun f : B →₀ ℝ => f j) h
    have hkj : k ≠ j := fun h => hjk h.symm
    simp [simpleRoot, Finsupp.single_apply, hjk, hkj] at h2
  have hS'card : S'.card = S.card - T.card := by rw [hS'def]; exact Finset.card_sdiff_of_subset hTS
  have hTle : T.card ≤ S.card := Finset.card_le_card hTS
  have hnpos : 0 < Fintype.card B := by
    obtain ⟨k, hk⟩ : ∃ k, γ k ≠ 0 := by
      by_contra h; push_neg at h; exact hγ0 (Finsupp.ext h)
    exact Fintype.card_pos_iff.2 ⟨k⟩
  have hcard : S'.card + A.card + 1 = Fintype.card B := by omega
  have hAS' : ∀ j ∈ A, simpleRoot j ∈ G3.PhiS χ e S' := fun j hj =>
    ⟨F26.Glue.simpleRoot_mem_roots cs j, fun b hb => hpairA j hj b hb⟩
  have hstruct := phi_struct χ e γ S' hS'g A hγroot hγA hγS' hAS' hcard
  have hpi := pi_gamma χ e γ S' A hγp hγA hγS' hstruct

  have hG5 := G5.unitProof_G5 B W M cs χ e y' S' hS'car
  obtain ⟨ρ0, hρ0, hρ0'⟩ := hG5.1
  have hγRo' : γ ∈ G5.Ro χ e y' :=
    ⟨hγp, ((G4.unitProof_G4 B W M cs χ e γ hγp).1 y' S' hS'car).1 hγS'⟩
  obtain ⟨ρ1, hρ1, hρ1'⟩ := hG5.2.2 γ hγRo'
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min ρ0 ρ1 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρdef]; exact lt_min hρ0 hρ1
  have hρ0le : ρ ≤ ρ0 := by rw [hρdef]; exact min_le_left _ _
  have hρ1le : ρ ≤ ρ1 := by rw [hρdef]; exact min_le_right _ _
  have hRo : ∀ x : B →₀ ℝ, (∀ i, |x i - y' i| < ρ) → ∀ β ∈ G5.Ro χ e x,
      β ∈ positiveRoots cs ∧ β ∈ G3.PhiS χ e S' := by
    intro x hx β hβ
    have h1 : β ∈ G5.Ro χ e y' := hρ0' x (fun i => lt_of_lt_of_le (hx i) hρ0le) hβ
    exact ⟨h1.1, ((G4.unitProof_G4 B W M cs χ e β h1.1).1 y' S' hS'car).2 h1.2⟩
  have hwallγ : ∀ x : B →₀ ℝ, (∀ i, |x i - y' i| < ρ) → E1.formP M γ x = 0 → x ∈ G2.Wall χ e γ := by
    intro x hx h0
    exact ((hρ1' x (fun i => lt_of_lt_of_le (hx i) hρ1le)).2 hpi).2 h0
  -- the vectors nu and w
  obtain ⟨ν0, hν0A, hν0pos⟩ := dual_vec A hAorth cs γ hγp.2 hγ0 hγA
  obtain ⟨ν, hνdef⟩ : ∃ ν : B →₀ ℝ, ν = ε • ν0 := ⟨_, rfl⟩
  have hνA : ∀ j ∈ A, E1.formP M (simpleRoot j) ν = 0 := by
    intro j hj; rw [hνdef, C2y.formP_smul_right, hν0A j hj, mul_zero]
  have hκ : ε * E1.formP M γ ν = E1.formP M γ ν0 := by
    rw [hνdef, C2y.formP_smul_right, ← mul_assoc, hεsq, one_mul]
  obtain ⟨w, hwdef⟩ : ∃ w : B →₀ ℝ,
      w = ∑ j ∈ A, (-1 : ℝ) • E1.lamP (Glue.toF16 χ) e (-simpleRoot j) := ⟨_, rfl⟩
  have hw1 : ∀ l, l ∉ A → E1.formP M (simpleRoot l) w = 0 := by
    intro l hl
    rw [hwdef, formP_sum']
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [hlam' l j (fun h => hl (h ▸ hj)), mul_zero]
  have hw2 : ∀ j ∈ A, ε * E1.formP M (simpleRoot j) w = 1 := by
    intro j hj
    rw [hwdef, formP_sum', Finset.sum_eq_single j]
    · rw [hlam j (hAP j hj)]
      have : (-simpleRoot j : B →₀ ℝ) j = -1 := by simp [simpleRoot]
      rw [this]
      linear_combination hεsq
    · intro i hi hij
      rw [hlam' j i (Ne.symm hij), mul_zero]
    · intro h; exact absurd hj h
  have hw3 : E1.formP M γ w = 0 := by
    rw [form_expand γ w]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases hl : l ∈ A
    · rw [hγA l hl, zero_mul]
    · rw [hw1 l hl, mul_zero]
  obtain ⟨t1, ht1, ht1'⟩ := C2c.small ν (ρ / 4) (by linarith)
  obtain ⟨t2, ht2, ht2'⟩ := C2c.small w (ρ / 4) (by linarith)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min t1 t2 := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσdef]; exact lt_min ht1 ht2
  have hσ : ∀ a b : ℝ, |a| ≤ σ → |b| ≤ σ → ∀ i, |(y' + a • ν + b • w) i - y' i| < ρ := by
    intro a b ha hb i
    have e1 : (y' + a • ν + b • w) i - y' i = a * ν i + b * w i := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [e1]
    have h1 := sm_le (ht1' i) (ha.trans (by rw [hσdef]; exact min_le_left _ _))
    have h2 := sm_le (ht2' i) (hb.trans (by rw [hσdef]; exact min_le_right _ _))
    calc |a * ν i + b * w i| ≤ |a * ν i| + |b * w i| := abs_add_le _ _
      _ < ρ / 4 + ρ / 4 := add_lt_add h1 h2
      _ < ρ := by linarith
  have hcoord : ∀ a b : ℝ, ε * E1.formP M γ (y' + a • ν + b • w) = a * E1.formP M γ ν0 ∧
      ∀ j ∈ A, ε * E1.formP M (simpleRoot j) (y' + a • ν + b • w) = b := by
    intro a b
    refine ⟨?_, fun j hj => ?_⟩
    · rw [formP_P, hγy', hw3, ← hκ]; ring
    · rw [formP_P, hy'A j hj, hνA j hj]
      have : ε * (0 + a * 0 + b * E1.formP M (simpleRoot j) w) = b * (ε * E1.formP M (simpleRoot j) w) := by ring
      rw [this, hw2 j hj, mul_one]
  have hon : ∀ x : B →₀ ℝ, x ∈ C1.ON χ e N ↔ ∃ β ∈ N, β ∈ G5.Ro χ e x :=
    fun x => C2r.on_iff χ e N hN.1 x
  have hH2O : ∀ x : B →₀ ℝ, (∀ i, |x i - y' i| < ρ) → 0 < ε * E1.formP M γ x →
      (∀ j ∈ A, 0 < ε * E1.formP M (simpleRoot j) x) → x ∉ C1.ON χ e N := by
    intro x hx hg ha hxO
    obtain ⟨β, hβN, hβRo⟩ := (hon x).1 hxO
    obtain ⟨hβp, hβS⟩ := hRo x hx β hβRo
    obtain ⟨c, hc⟩ := hstruct β hβS
    have hcn := c_nonneg A γ β c hγp.2 hγ0 hγA hβp.2 hc
    have hdec := form_decomp (M := M) A γ β c hγA hc x
    have h0 : E1.formP M β x = 0 := hβRo.2.1
    rw [h0] at hdec
    have hterm : ∀ j ∈ A, 0 ≤ β j * (ε * E1.formP M (simpleRoot j) x) :=
      fun j hj => mul_nonneg (hβp.2 j) (ha j hj).le
    have e : ε * (c * E1.formP M γ x + ∑ j ∈ A, β j * E1.formP M (simpleRoot j) x) =
        c * (ε * E1.formP M γ x) + ∑ j ∈ A, β j * (ε * E1.formP M (simpleRoot j) x) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [← hdec, mul_zero] at e
    have hs0 : 0 ≤ ∑ j ∈ A, β j * (ε * E1.formP M (simpleRoot j) x) := Finset.sum_nonneg hterm
    have hc0 : 0 ≤ c * (ε * E1.formP M γ x) := mul_nonneg hcn hg.le
    have hc00 : c * (ε * E1.formP M γ x) = 0 := by linarith
    have hcz : c = 0 := by
      rcases mul_eq_zero.1 hc00 with h | h
      · exact h
      · exact absurd h hg.ne'
    have hsz : ∑ j ∈ A, β j * (ε * E1.formP M (simpleRoot j) x) = 0 := by linarith
    have hβj : ∀ j ∈ A, β j = 0 := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsz j hj
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (ha j hj).ne'
    exact F26.Glue.root_ne_zero cs hβp.1 (vec_zero A γ β c hcz hβj hc)
  have hH1O : ∀ x : B →₀ ℝ, (∀ i, |x i - y' i| < ρ) → 0 < ε * E1.formP M γ x →
      (∀ j ∈ A, ε * E1.formP M (simpleRoot j) x < 0) → x ∉ C1.ON χ e N := by
    intro x hx hg ha hxO
    obtain ⟨β, hβN, hβRo⟩ := (hon x).1 hxO
    obtain ⟨hβp, hβS⟩ := hRo x hx β hβRo
    obtain ⟨c, hc⟩ := hstruct β hβS
    obtain ⟨Sx, hSxg, tx, htx, hxt⟩ := (F2A.unitProof_F2A _ _ _ cs (Glue.toF16 χ) e).1 x
    have hSx : G4.IsCarrier χ e x Sx := ⟨hSxg, tx, htx, hxt⟩
    have hβj : ∀ j ∈ A, β j = 0 := fun j hj =>
      (hH1 x Sx hSx j (hAP j hj)).2.1 (ha j hj) β hβRo
    have hdec := form_decomp (M := M) A γ β c hγA hc x
    have h0 : E1.formP M β x = 0 := hβRo.2.1
    rw [h0, Finset.sum_eq_zero (fun j hj => by rw [hβj j hj, zero_mul]), add_zero] at hdec
    have hcz : c = 0 := by
      rcases mul_eq_zero.1 hdec.symm with h | h
      · exact h
      · exfalso; rw [h, mul_zero] at hg; exact lt_irrefl _ hg
    exact F26.Glue.root_ne_zero cs hβp.1 (vec_zero A γ β c hcz hβj hc)
  have hx0O : ∀ x : B →₀ ℝ, (∀ i, |x i - y' i| < ρ) → 0 < ε * E1.formP M γ x →
      (∀ j ∈ A, E1.formP M (simpleRoot j) x = 0) → x ∉ C1.ON χ e N := by
    intro x hx hg ha hxO
    obtain ⟨β, hβN, hβRo⟩ := (hon x).1 hxO
    obtain ⟨hβp, hβS⟩ := hRo x hx β hβRo
    obtain ⟨c, hc⟩ := hstruct β hβS
    have hdec := form_decomp (M := M) A γ β c hγA hc x
    have h0 : E1.formP M β x = 0 := hβRo.2.1
    rw [h0, Finset.sum_eq_zero (fun j hj => by rw [ha j hj, mul_zero]), add_zero] at hdec
    have hcz : c = 0 := by
      rcases mul_eq_zero.1 hdec.symm with h | h
      · exact h
      · exfalso; rw [h, mul_zero] at hg; exact lt_irrefl _ hg
    obtain ⟨j, hj, hβj⟩ := root_single cs A hAorth hβp.1 hβp.2
      (fun k hk => by rw [hc k hk, hcz, zero_mul])
    exact hαN j hj (hβj ▸ hβN)
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hεsq; norm_num at hεsq
  have hg0' : G5.Ro χ e y0 = {γ} := hg0

  obtain ⟨τ, hτ, hτ'⟩ := C2c.small (y0 - y') (ρ / 2) (by linarith)
  obtain ⟨yt, hytdef⟩ : ∃ yt : B →₀ ℝ, yt = y' + τ • (y0 - y') := ⟨_, rfl⟩
  obtain ⟨t', ht'def⟩ : ∃ t' : (B →₀ ℝ) → ℝ, t' = fun b => if b ∈ T then τ * t b else t b := ⟨_, rfl⟩
  have hy0y' : y0 - y' = ∑ b ∈ T, t b • E1.lamP (Glue.toF16 χ) e b := by rw [hy0split]; abel
  have hyt_eq : yt = ∑ b ∈ S, t' b • E1.lamP (Glue.toF16 χ) e b := by
    rw [← Finset.sum_sdiff hTS (f := fun b => t' b • E1.lamP (Glue.toF16 χ) e b)]
    have h1 : ∑ b ∈ S \ T, t' b • E1.lamP (Glue.toF16 χ) e b = y' := by
      rw [hy', hS'def]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have : b ∉ T := (Finset.mem_sdiff.1 hb).2
      rw [ht'def]; simp [this]
    have h2 : ∑ b ∈ T, t' b • E1.lamP (Glue.toF16 χ) e b = τ • (y0 - y') := by
      rw [hy0y', Finset.smul_sum]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [ht'def]; simp [hb, smul_smul]
    rw [h1, h2, hytdef]
  have ht'pos : ∀ b ∈ S, 0 < t' b := by
    intro b hb
    rw [ht'def]
    by_cases hbT : b ∈ T
    · simp only [hbT, if_true]; exact mul_pos hτ (ht b hb)
    · simp only [hbT, if_false]; exact ht b hb
  have hyt_car : G4.IsCarrier χ e yt S := ⟨hSg, t', ht'pos, hyt_eq⟩
  have hyt_cl : yt ∈ C2.Cl Y := hb3 y0 hy0 S hS ⟨t', fun b hb => (ht'pos b hb).le, hyt_eq⟩
  have hyt_gen : C2.IsGeneric χ e γ yt :=
    (C2n.unitProof_C2n B W M cs χ e γ y0 hg0 S hS).2 yt hyt_car
  have hyt_g : E1.formP M γ yt = 0 := by
    have : γ ∈ G5.Ro χ e yt := by
      unfold C2.IsGeneric at hyt_gen; rw [hyt_gen]; exact Set.mem_singleton γ
    exact this.2.1
  obtain ⟨-, ⟨s, hs, hsY, ρc, hρc, hρY⟩, -⟩ := hc γ hγN yt hyt_cl hyt_gen
  have hsε : s = ε := by
    obtain ⟨z, hzY, -⟩ := hy0 1 one_pos
    have h1 := hsY z hzY
    have h2 := hsg z hzY
    rcases hs with hs | hs <;> rcases hε with hε' | hε'
    · rw [hs, hε']
    · exfalso; rw [hs] at h1; rw [hε'] at h2; linarith
    · exfalso; rw [hs] at h1; rw [hε'] at h2; linarith
    · rw [hs, hε']
  obtain ⟨η1, hη1, hη1'⟩ := C2c.small ν (min ρc (ρ / 2)) (lt_min hρc (by linarith))
  obtain ⟨x1, hx1def⟩ : ∃ x1 : B →₀ ℝ, x1 = yt + η1 • ν := ⟨_, rfl⟩
  have hx1near : ∀ i, |x1 i - y' i| < ρ := by
    intro i
    have e1 : x1 i - y' i = τ * (y0 - y') i + η1 * ν i := by
      rw [hx1def, hytdef]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [e1]
    have h1 := hτ' i
    have h2 := lt_of_lt_of_le (hη1' i) (min_le_right _ _)
    calc |τ * (y0 - y') i + η1 * ν i| ≤ |τ * (y0 - y') i| + |η1 * ν i| := abs_add_le _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add h1 h2
      _ = ρ := by ring
  have hx1g : ε * E1.formP M γ x1 = η1 * E1.formP M γ ν0 := by
    rw [hx1def, formP_add', hyt_g, C2y.formP_smul_right, ← hκ]; ring
  have hx1a : ∀ j ∈ A, ε * E1.formP M (simpleRoot j) x1 < 0 := by
    intro j hj
    rw [hx1def, formP_add', hytdef, formP_add', C2y.formP_smul_right, formP_sub',
      C2y.formP_smul_right, hy'A j hj, hνA j hj]
    have e : ε * (0 + τ * (E1.formP M (simpleRoot j) y0 - 0) + η1 * 0) =
        τ * (ε * E1.formP M (simpleRoot j) y0) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg hτ (hAneg j hj)
  have hx1Y : x1 ∈ Y := by
    apply hρY x1
    · intro i
      have : x1 i - yt i = η1 * ν i := by
        rw [hx1def]; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
      rw [this]
      exact lt_of_lt_of_le (hη1' i) (min_le_left _ _)
    · rw [hsε, hx1g]; exact mul_pos hη1 hν0pos

  have hH1Y : {x : B →₀ ℝ | (∀ i, |x i - y' i| < ρ) ∧ 0 < ε * E1.formP M γ x ∧
      ∀ j ∈ A, 0 < (-1 : ℝ) * (ε * E1.formP M (simpleRoot j) x)} ⊆ Y := by
    refine sub_piece χ e N Y hN hY _ (conv_H y' γ ρ A ε (-1)) ?_ x1 hx1Y
      ⟨hx1near, by rw [hx1g]; exact mul_pos hη1 hν0pos, fun j hj => by have := hx1a j hj; linarith⟩
    rintro x ⟨hx, hg, ha⟩
    exact hH1O x hx hg (fun j hj => by have := ha j hj; linarith)
  -- the point x0 on the hyperplane a = 0, and the ball around it outside O(N)
  obtain ⟨x0, hx0def⟩ : ∃ x0 : B →₀ ℝ, x0 = y' + σ • ν + (0 : ℝ) • w := ⟨_, rfl⟩
  have hx0near : ∀ i, |x0 i - y' i| < ρ := by
    rw [hx0def]; exact hσ σ 0 (by rw [abs_of_pos hσpos]) (by simp [hσpos.le])
  have hx0g : ε * E1.formP M γ x0 = σ * E1.formP M γ ν0 := by
    rw [hx0def]; exact (hcoord σ 0).1
  have hx0a : ∀ j ∈ A, E1.formP M (simpleRoot j) x0 = 0 := by
    intro j hj
    have := (hcoord σ 0).2 j hj
    rw [← hx0def] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hε0
    · exact h
  have hx0O' : x0 ∉ C1.ON χ e N :=
    hx0O x0 hx0near (by rw [hx0g]; exact mul_pos hσpos hν0pos) hx0a
  obtain ⟨Sx0, hSx0g, tx0, htx0, hx0t⟩ := (F2A.unitProof_F2A _ _ _ cs (Glue.toF16 χ) e).1 x0
  have hSx0 : G4.IsCarrier χ e x0 Sx0 := ⟨hSx0g, tx0, htx0, hx0t⟩
  obtain ⟨r0, hr0, hr0'⟩ := (G5.unitProof_G5 B W M cs χ e x0 Sx0 hSx0).1
  have hUO : ∀ x : B →₀ ℝ, (∀ i, |x i - x0 i| < r0) → x ∉ C1.ON χ e N := by
    intro x hx hxO
    obtain ⟨β, hβN, hβRo⟩ := (hon x).1 hxO
    exact hx0O' ((hon x0).2 ⟨β, hβN, hr0' x hx hβRo⟩)
  obtain ⟨t3, ht3, ht3'⟩ := C2c.small w r0 hr0
  obtain ⟨s', hs'def⟩ : ∃ s' : ℝ, s' = min σ t3 := ⟨_, rfl⟩
  have hs'pos : 0 < s' := by rw [hs'def]; exact lt_min hσpos ht3
  have hs'σ : s' ≤ σ := by rw [hs'def]; exact min_le_left _ _
  have hs't3 : s' ≤ t3 := by rw [hs'def]; exact min_le_right _ _
  -- the points x0 -/+ s' w
  have hxm_near : ∀ i, |(y' + σ • ν + (-s') • w) i - y' i| < ρ :=
    hσ σ (-s') (by rw [abs_of_pos hσpos]) (by rw [abs_neg, abs_of_pos hs'pos]; exact hs'σ)
  have hxp_near : ∀ i, |(y' + σ • ν + s' • w) i - y' i| < ρ :=
    hσ σ s' (by rw [abs_of_pos hσpos]) (by rw [abs_of_pos hs'pos]; exact hs'σ)
  have hxm_H1 : (y' + σ • ν + (-s') • w) ∈ {x : B →₀ ℝ | (∀ i, |x i - y' i| < ρ) ∧
      0 < ε * E1.formP M γ x ∧ ∀ j ∈ A, 0 < (-1 : ℝ) * (ε * E1.formP M (simpleRoot j) x)} := by
    refine ⟨hxm_near, ?_, fun j hj => ?_⟩
    · rw [(hcoord σ (-s')).1]; exact mul_pos hσpos hν0pos
    · rw [(hcoord σ (-s')).2 j hj]; linarith
  have hxp_H2 : (y' + σ • ν + s' • w) ∈ {x : B →₀ ℝ | (∀ i, |x i - y' i| < ρ) ∧
      0 < ε * E1.formP M γ x ∧ ∀ j ∈ A, 0 < (1 : ℝ) * (ε * E1.formP M (simpleRoot j) x)} := by
    refine ⟨hxp_near, ?_, fun j hj => ?_⟩
    · rw [(hcoord σ s').1]; exact mul_pos hσpos hν0pos
    · rw [(hcoord σ s').2 j hj]; linarith
  have hxm_U : ∀ i, |(y' + σ • ν + (-s') • w) i - x0 i| < r0 := by
    intro i
    have e1 : (y' + σ • ν + (-s') • w) i - x0 i = (-s') * w i := by
      rw [hx0def]; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [e1]
    exact sm_le (ht3' i) (by rw [abs_neg, abs_of_pos hs'pos]; exact hs't3)
  have hxp_U : ∀ i, |(y' + σ • ν + s' • w) i - x0 i| < r0 := by
    intro i
    have e1 : (y' + σ • ν + s' • w) i - x0 i = s' * w i := by
      rw [hx0def]; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [e1]
    exact sm_le (ht3' i) (by rw [abs_of_pos hs'pos]; exact hs't3)
  have hxmY : (y' + σ • ν + (-s') • w) ∈ Y := hH1Y hxm_H1
  have hUY : {x : B →₀ ℝ | ∀ i, |x i - x0 i| < r0} ⊆ Y := by
    refine sub_piece χ e N Y hN hY _ ?_ (fun x hx => hUO x hx) _ hxmY hxm_U
    intro a ha b hb p q hp hq hpq
    exact C2c.box_comb a b x0 r0 p q hp hq hpq ha hb
  have hxpY : (y' + σ • ν + s' • w) ∈ Y := hUY hxp_U
  have hH2Y : {x : B →₀ ℝ | (∀ i, |x i - y' i| < ρ) ∧ 0 < ε * E1.formP M γ x ∧
      ∀ j ∈ A, 0 < (1 : ℝ) * (ε * E1.formP M (simpleRoot j) x)} ⊆ Y := by
    refine sub_piece χ e N Y hN hY _ (conv_H y' γ ρ A ε 1) ?_ _ hxpY hxp_H2
    rintro x ⟨hx, hg, ha⟩
    exact hH2O x hx hg (fun j hj => by have := ha j hj; linarith)
  -- the final point
  obtain ⟨y'', hy''def⟩ : ∃ y'' : B →₀ ℝ, y'' = y' + (0 : ℝ) • ν + σ • w := ⟨_, rfl⟩
  have hy''near : ∀ i, |y'' i - y' i| < ρ := by
    rw [hy''def]; exact hσ 0 σ (by simp [hσpos.le]) (by rw [abs_of_pos hσpos])
  have hy''f : E1.formP M γ y'' = 0 := by
    have := (hcoord 0 σ).1
    rw [← hy''def, zero_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hε0
    · exact h
  have hy''a : ∀ j ∈ A, E1.formP M (simpleRoot j) y'' = ε * σ := by
    intro j hj
    have := (hcoord 0 σ).2 j hj
    rw [← hy''def] at this
    calc E1.formP M (simpleRoot j) y'' = ε * (ε * E1.formP M (simpleRoot j) y'') := by
          rw [← mul_assoc, hεsq, one_mul]
      _ = ε * σ := by rw [this]
  have hy''Cl : y'' ∈ C2.Cl Y := by
    intro ε' hε'
    obtain ⟨η, hη, hη'⟩ := C2c.small ν ε' hε'
    refine ⟨y' + (min η σ) • ν + σ • w, hH2Y ⟨?_, ?_, fun j hj => ?_⟩, fun i => ?_⟩
    · exact hσ (min η σ) σ (by rw [abs_of_pos (lt_min hη hσpos)]; exact min_le_right _ _)
        (by rw [abs_of_pos hσpos])
    · rw [(hcoord (min η σ) σ).1]; exact mul_pos (lt_min hη hσpos) hν0pos
    · rw [(hcoord (min η σ) σ).2 j hj]; linarith
    · have e1 : (y' + (min η σ) • ν + σ • w) i - y'' i = (min η σ) * ν i := by
        rw [hy''def]; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
      rw [e1]
      exact sm_le (hη' i) (by rw [abs_of_pos (lt_min hη hσpos)]; exact min_le_left _ _)
  have hgen : C2.IsGeneric χ e γ y'' := by
    unfold C2.IsGeneric
    ext β
    constructor
    · intro hβ
      obtain ⟨hβp, hβS⟩ := hRo y'' hy''near β hβ
      obtain ⟨c, hc⟩ := hstruct β hβS
      have hdec := form_decomp (M := M) A γ β c hγA hc y''
      have h0 : E1.formP M β y'' = 0 := hβ.2.1
      have hsum : ∑ j ∈ A, β j * E1.formP M (simpleRoot j) y'' = (∑ j ∈ A, β j) * (ε * σ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j hj => by rw [hy''a j hj])
      rw [h0, hy''f, mul_zero, zero_add, hsum] at hdec
      have hsσ : ∑ j ∈ A, β j = 0 := by
        rcases mul_eq_zero.1 hdec.symm with h | h
        · exact h
        · exfalso; exact mul_ne_zero hε0 hσpos.ne' h
      have hβj : ∀ j ∈ A, β j = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hβp.2 j)).1 hsσ j hj
      have hcn := c_nonneg A γ β c hγp.2 hγ0 hγA hβp.2 hc
      have hβeq : β = c • γ := by
        ext k
        by_cases hk : k ∈ A
        · simp [hβj k hk, hγA k hk]
        · simp [hc k hk]
      have h2 : E1.formP M β β = c * c * E1.formP M γ γ := by
        conv_lhs => rw [hβeq]
        exact HXG2Aux.formP_smul γ γ c c
      have hn := HXG2Aux.form_root cs hβp.1
      have hnγ := HXG2Aux.form_root cs hγroot
      have h1c : c * c = 1 := by rw [hn, hnγ] at h2; linarith
      have hc1 : c = 1 := by nlinarith
      rw [hβeq, hc1, one_smul]
      exact Set.mem_singleton γ
    · intro hβ
      rw [Set.mem_singleton_iff] at hβ
      rw [hβ]
      exact ⟨hγp, hwallγ y'' hy''near hy''f⟩
  refine ⟨y'', hy''Cl, hgen, fun j hjP hjγ => ?_⟩
  by_cases hjA : j ∈ A
  · have := (hcoord 0 σ).2 j hjA
    rw [← hy''def] at this
    rw [this]; exact hσpos
  · have h1 : E1.formP M (simpleRoot j) y'' = E1.formP M (simpleRoot j) y0 := by
      rw [hy''def, formP_P, hw1 j hjA, hy'off j hjA]; ring
    rw [h1]
    have hnot : ¬ (ε * E1.formP M (simpleRoot j) y0 < 0) := fun h => hjA ((hAmem j).2 ⟨hjP, h⟩)
    push_neg at hnot
    rcases hnot.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : E1.formP M (simpleRoot j) y0 = 0 := by
        rcases mul_eq_zero.1 h.symm with h' | h'
        · exact absurd h' hε0
        · exact h'
      have := (hH1 y0 S hS j hjP).2.2 h0
      rw [hg0'] at this
      exact hjγ (Set.mem_singleton_iff.1 this)

theorem lam_zero (χ : Bicolouring cs) (e : Bool) (l j : B) (hlj : l ≠ j) :
    E1.formP M (simpleRoot l) (E1.lamP (Glue.toF16 χ) e (-simpleRoot j)) = 0 := by
  have hz : (-simpleRoot j : B →₀ ℝ) l = 0 := by
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hlj]
  by_cases hl : χ.colour l = e
  · rw [HXH1Aux.pair_J (Glue.toF16 χ) e _ l hl, hz]
  · have hl' : χ.colour l = !e := by
      cases h : χ.colour l <;> cases e <;> simp_all
    rw [HXH1Aux.pair_K (Glue.toF16 χ) e _ l hl', hz]; simp

theorem orth_same (χ : Bicolouring cs) (j k : B) (hjk : j ≠ k) (hc : χ.colour j = χ.colour k) :
    E1.formP M (simpleRoot j) (simpleRoot k) = 0 :=
  HXE1Aux.G_same (Glue.toF16 χ) hjk hc

end Alg

end HXH3Aux

theorem H3.unitProof_H3 : H3.UNIT_H3 := by
  intro B W _ M _ _ cs χ e N Y hN hY
  have hH1 := H1.unitProof_H1 B W M cs
  refine ⟨?_, ?_⟩
  · intro γ hγ hhyp
    obtain ⟨hγN, ⟨y0, hy0, hg0⟩, hpos⟩ := hγ
    obtain ⟨y, hyCl, hgen, hsig⟩ := HXH3Aux.core_main χ e N Y hN hY 1 (Or.inl rfl)
      (fun j => χ.colour j = e)
      (fun j hj b => by rw [HXH1Aux.pair_J (F26.Glue.toF16 χ) e b j hj, one_mul])
      (fun l j hlj => HXH3Aux.lam_zero χ e l j hlj)
      (fun y S hS j hj => by
        have h := (hH1 χ e y S hS).1 j hj
        exact ⟨by simpa using h.1, fun h' => h.2.1 (by simpa using h'), fun h' => (h.2.2 h').1⟩)
      (fun j k hj hk hjk => HXH3Aux.orth_same χ j k hjk (hj.trans hk.symm))
      γ hγN y0 hy0 hg0 (fun z hz => by simpa using hpos z hz)
      (fun j hj hne => by
        obtain ⟨z, hzY, hz⟩ := hhyp j hj hne
        exact ⟨z, hzY, by simpa using hz⟩)
    exact ⟨y, hyCl, hgen, fun j hj hne => by simpa using hsig j hj hne⟩
  · intro γ hγ hhyp
    obtain ⟨hγN, ⟨y0, hy0, hg0⟩, hneg⟩ := hγ
    obtain ⟨y, hyCl, hgen, hsig⟩ := HXH3Aux.core_main χ e N Y hN hY (-1) (Or.inr rfl)
      (fun j => χ.colour j = !e)
      (fun j hj b => by rw [HXH1Aux.pair_K (F26.Glue.toF16 χ) e b j hj, neg_one_mul])
      (fun l j hlj => HXH3Aux.lam_zero χ e l j hlj)
      (fun y S hS j hj => by
        have h := (hH1 χ e y S hS).2 j hj
        exact ⟨by simpa [neg_lt_zero] using h.1, fun h' => h.2.1 (by simpa [neg_lt_zero] using h'),
          fun h' => (h.2.2 h').1⟩)
      (fun j k hj hk hjk => HXH3Aux.orth_same χ j k hjk (hj.trans hk.symm))
      γ hγN y0 hy0 hg0 (fun z hz => by have := hneg z hz; linarith)
      (fun j hj hne => by
        obtain ⟨z, hzY, hz⟩ := hhyp j hj hne
        exact ⟨z, hzY, by linarith⟩)
    exact ⟨y, hyCl, hgen, fun j hj hne => by have := hsig j hj hne; linarith⟩
