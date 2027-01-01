/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Steps.R0
public import Library.Steps.H6
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace S1

open F26

/-- `ρ` has `(γ, ρ) > 0` for every positive root, `ε > 0` is such that
`N₂ = N(q - ε ρ) = N ∪ Φ_q⁺`; a region of `Y` is a piece `R` of `N₂` with `R ⊆ Y`. -/
def UNIT_S1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q ρ : B →₀ ℝ) (ε : ℝ) (N N₂ Y R : Set (B →₀ ℝ)),
    N = R0.NQ cs q → C2.IsPiece χ e N Y →
    (∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) → 0 < ε →
    N₂ = R0.NQ cs (q - ε • ρ) → N₂ = N ∪ R0.PhiQpos cs q →
    C2.IsPiece χ e N₂ R → R ⊆ Y →
    -- (a)
    (C2.NPlus χ e N₂ R ∩ N ⊆ C2.NPlus χ e N Y ∧
      C2.NMinus χ e N₂ R ∩ N ⊆ C2.NMinus χ e N Y ∧
      (C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q) ∪ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) ⊆ C2.NZero χ e N Y ∩ R0.PhiQ cs q ∧
      ∀ γ ∈ C2.NPlus χ e N₂ R, ∀ β ∈ C2.NMinus χ e N₂ R, E1.Eform (Glue.toF16 χ) e γ β = 0) ∧
    -- (b)
    (∀ z ∈ C2.Cl R, (∀ γ ∈ C2.NPlus χ e N₂ R ∩ N, 0 < E1.formP M γ z) →
      (∀ γ ∈ C2.NMinus χ e N₂ R ∩ N, E1.formP M γ z < 0) → z ∈ Y) ∧
    -- (c)
    (∃ z ∈ Y ∩ C2.Cl R, (∀ γ ∈ C2.NPlus χ e N₂ R, 0 < E1.formP M γ z) ∧
      (∀ γ ∈ C2.NMinus χ e N₂ R ∩ N, E1.formP M γ z < 0) ∧
      ∀ γ ∈ C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ z = 0) ∧
    -- (d)
    ((C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q).Nonempty →
      ∃ w ∈ Y ∩ C2.Cl R, (∀ γ ∈ C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ w = 0) ∧
        ∃ γ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ w = 0)

end S1

namespace S1Aux

theorem gordan {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (a : ι → Module.Dual ℝ V) (F : Submodule ℝ (Module.Dual ℝ V)) :
    (∃ u : V, (∀ i, 0 < a i u) ∧ ∀ f ∈ F, f u = 0) ∨
    (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∑ i, c i • a i ∈ F) := by
  classical
  by_cases h : ∃ u : V, (∀ i, 0 < a i u) ∧ ∀ f ∈ F, f u = 0
  · exact Or.inl h
  right
  push_neg at h
  let T : V →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => a i)
  let S : Submodule ℝ (ι → ℝ) := F.dualCoannihilator.map T
  let s : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Ioi (0:ℝ))
  have hs1 : Convex ℝ s := convex_pi (fun i _ => convex_Ioi (0:ℝ))
  have hs2 : IsOpen s := isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioi)
  have hdisj : Disjoint s (S : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨u, hu, rfl⟩
    have hu' : ∀ f ∈ F, f u = 0 := (Submodule.mem_dualCoannihilator u).1 hu
    obtain ⟨f, hf, hne⟩ := h u (fun i => hx i (Set.mem_univ i))
    exact hne (hu' f hf)
  obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hs1 hs2 S.convex hdisj
  have hu0 : u ≤ 0 := by simpa using hft 0 S.zero_mem
  have hfS : ∀ b ∈ S, f b = 0 := by
    intro b hb
    by_contra hne
    have := hft (((u - 1) / f b) • b) (S.smul_mem _ hb)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hone : f (fun _ => (1:ℝ)) < u := hfs _ (fun i _ => by simp)
  have hsum : ∀ x : ι → ℝ, f x = ∑ i, x i * f (fun j => if i = j then 1 else 0) := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) x
    simpa using this
  have hnonpos : ∀ i, f (fun j => if i = j then 1 else 0) ≤ 0 := by
    intro i
    by_contra hpos
    push_neg at hpos
    set e := f (fun j => if i = j then 1 else 0) with he
    have hx : (fun j => if i = j then (1 + (|f (fun _ => (1:ℝ))| + 1) / e) else 1) ∈ s := by
      intro j _
      show (0:ℝ) < _
      by_cases hij : i = j
      · simp only [hij, if_true]
        have : 0 < (|f (fun _ => (1:ℝ))| + 1) / e := div_pos (by positivity) hpos
        linarith
      · simp [hij]
    have h1 := hfs _ hx
    rw [hsum] at h1
    have h2 : ∑ j, (if i = j then (1 + (|f (fun _ => (1:ℝ))| + 1) / e) else 1) *
        f (fun k => if j = k then 1 else 0) =
        f (fun _ => (1:ℝ)) + (|f (fun _ => (1:ℝ))| + 1) / e * e := by
      have h3 := hsum (fun _ => (1:ℝ))
      rw [Finset.sum_congr rfl (fun j _ => by
        have : (if i = j then (1 + (|f (fun _ => (1:ℝ))| + 1) / e) else 1) =
            1 + (if i = j then (|f (fun _ => (1:ℝ))| + 1) / e else 0) := by split_ifs <;> simp
        rw [this, add_mul])]
      rw [Finset.sum_add_distrib, ← h3]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [he]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [h2, mul_comm, mul_div_cancel₀ _ hpos.ne'] at h1
    have := le_abs_self (-f (fun _ => (1:ℝ)))
    rw [abs_neg] at this
    linarith [neg_abs_le (f (fun _ => (1:ℝ)))]
  refine ⟨fun i => - f (fun j => if i = j then 1 else 0), fun i => by linarith [hnonpos i], ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    have : f (fun _ => (1:ℝ)) ≥ 0 := by
      rw [hsum]
      apply Finset.sum_nonneg
      intro i _
      have := hcon i
      simp only [one_mul]
      linarith
    linarith
  · have hmem : (∑ i, (-f (fun j => if i = j then 1 else 0)) • a i) ∈ F.dualCoannihilator.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      have hTw : T w ∈ S := ⟨w, hw, rfl⟩
      have h0 := hfS _ hTw
      rw [hsum] at h0
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have h5 : ∑ i, (-f (fun j => if i = j then (1:ℝ) else 0)) * a i w =
          -(∑ i, T w i * f (fun j => if i = j then (1:ℝ) else 0)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [T, LinearMap.pi_apply]
        ring
      rw [h5, h0, neg_zero]
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem

theorem smallt {ι : Type*} (s : Finset ι) (p r : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hpr : ∀ i ∈ s, p i = 0 → 0 < r i) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, 0 < p i + t * r i := by
  have h : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i ∈ s, 0 < p i + t * r i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rcases (hp i hi).lt_or_eq with h0 | h0
    · have hc : ContinuousAt (fun t : ℝ => p i + t * r i) 0 := by fun_prop
      have : ∀ᶠ t in nhds (0:ℝ), 0 < p i + t * r i :=
        hc.eventually (lt_mem_nhds (by simpa using h0))
      exact nhdsWithin_le_nhds this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← h0, zero_add]
      exact mul_pos ht (hpr i hi h0.symm)
  obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht⟩

end S1Aux

namespace S1Aux

open F26

section Bil

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

/-- the E form as a bilinear map -/
noncomputable def Em (χ : Bicolouring cs) (e : Bool) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (E1.Eform (Glue.toF16 χ) e)
    (by
      intro x x' y
      simp only [E1.Eform, Finsupp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [E1.Eform, Finsupp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
    (by
      intro x y y'
      simp only [E1.Eform, Finsupp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [E1.Eform, Finsupp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)

theorem Em_apply (χ : Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    Em χ e x y = E1.Eform (Glue.toF16 χ) e x y := rfl

/-- the functional `x ↦ (x, y)` as a linear map in `x`. -/
noncomputable def fl (M : CoxeterMatrix B) (y : B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  (2:ℝ) • (F16.CoxeterMatrix.geometricForm M).flip y

theorem fl_apply (M : CoxeterMatrix B) (x y : B →₀ ℝ) : fl M y x = E1.formP M x y := by
  simp [fl, E1.formP]

/-- the linear map `x ↦ (x, ·)` into the dual. -/
noncomputable def lfm (M : CoxeterMatrix B) : (B →₀ ℝ) →ₗ[ℝ] Module.Dual ℝ (B →₀ ℝ) :=
  (2:ℝ) • F16.CoxeterMatrix.geometricForm M

theorem lfm_apply (M : CoxeterMatrix B) (x y : B →₀ ℝ) : lfm M x y = E1.formP M x y := by
  simp [lfm, E1.formP]

theorem formP_sum_left (M : CoxeterMatrix B) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → B →₀ ℝ) (y : B →₀ ℝ) :
    E1.formP M (∑ i ∈ s, c i • v i) y = ∑ i ∈ s, c i * E1.formP M (v i) y := by
  rw [← fl_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, fl_apply]

theorem formP_sub_left (M : CoxeterMatrix B) (x x' y : B →₀ ℝ) :
    E1.formP M (x - x') y = E1.formP M x y - E1.formP M x' y := by
  rw [← fl_apply, map_sub, fl_apply, fl_apply]

theorem formP_add_left (M : CoxeterMatrix B) (x x' y : B →₀ ℝ) :
    E1.formP M (x + x') y = E1.formP M x y + E1.formP M x' y := by
  rw [← fl_apply, map_add, fl_apply, fl_apply]

theorem formP_smul_left (M : CoxeterMatrix B) (c : ℝ) (x y : B →₀ ℝ) :
    E1.formP M (c • x) y = c * E1.formP M x y := by
  rw [← fl_apply, map_smul, fl_apply, smul_eq_mul]

theorem formP_zero_left (M : CoxeterMatrix B) (y : B →₀ ℝ) : E1.formP M 0 y = 0 := by
  rw [← fl_apply, map_zero]

/-- the functional `(·, q)` vanishes on the span of vectors orthogonal to `q`. -/
theorem span_orth (M : CoxeterMatrix B) (q : B →₀ ℝ) (S : Set (B →₀ ℝ)) (hS : ∀ f ∈ S, E1.formP M f q = 0)
    (x : B →₀ ℝ) (hx : x ∈ Submodule.span ℝ S) : E1.formP M x q = 0 := by
  have : Submodule.span ℝ S ≤ LinearMap.ker (fl M q) := by
    rw [Submodule.span_le]
    intro f hf
    rw [SetLike.mem_coe, LinearMap.mem_ker, fl_apply]
    exact hS f hf
  have h := this hx
  rwa [LinearMap.mem_ker, fl_apply] at h

theorem lfm_inj (M : CoxeterMatrix B) (hpd : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.formP M v v) :
    Function.Injective (lfm M) := by
  intro x y hxy
  by_contra hne
  have hne' : x - y ≠ 0 := sub_ne_zero.2 hne
  have h := hpd _ hne'
  have h2 : E1.formP M (x - y) (x - y) = 0 := by
    rw [formP_sub_left, ← lfm_apply M x, ← lfm_apply M y, hxy]
    simp [lfm_apply]
  linarith

/-- the Gordan alternative with vectors, signs given by two disjoint finite sets. -/
theorem gordanPN [DecidableEq (B →₀ ℝ)] (M : CoxeterMatrix B) (hpd : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.formP M v v)
    (Ap An Fs : Finset (B →₀ ℝ)) (hd : Disjoint Ap An) :
    (∃ u : B →₀ ℝ, (∀ a ∈ Ap, 0 < E1.formP M a u) ∧ (∀ a ∈ An, E1.formP M a u < 0) ∧
        ∀ f ∈ Fs, E1.formP M f u = 0) ∨
    (∃ c : (B →₀ ℝ) → ℝ, (∀ a ∈ Ap ∪ An, 0 ≤ c a) ∧ (∃ a ∈ Ap ∪ An, 0 < c a) ∧
        ∃ x ∈ Submodule.span ℝ (Fs : Set (B →₀ ℝ)), ∑ a ∈ Ap, c a • a - ∑ a ∈ An, c a • a = x) := by
  let σ : (B →₀ ℝ) → ℝ := fun a => if a ∈ Ap then 1 else -1
  let F : Submodule ℝ (Module.Dual ℝ (B →₀ ℝ)) := (Submodule.span ℝ (Fs : Set (B →₀ ℝ))).map (lfm M)
  have hg := gordan (V := B →₀ ℝ) (ι := ↥(Ap ∪ An)) (fun a => σ a.1 • lfm M a.1) F
  rcases hg with ⟨u, hu, hF⟩ | ⟨c, hc0, ⟨i0, hi0⟩, hmem⟩
  · left
    refine ⟨u, fun a ha => ?_, fun a ha => ?_, fun f hf => ?_⟩
    · have h := hu ⟨a, Finset.mem_union_left _ ha⟩
      simpa [σ, ha, lfm_apply] using h
    · have h := hu ⟨a, Finset.mem_union_right _ ha⟩
      have hna : a ∉ Ap := fun h' => Finset.disjoint_left.1 hd h' ha
      simp only [σ, hna, if_false, LinearMap.smul_apply, lfm_apply, smul_eq_mul] at h
      linarith
    · have := hF (lfm M f) ⟨f, Submodule.subset_span hf, rfl⟩
      rwa [lfm_apply] at this
  · right
    let c' : (B →₀ ℝ) → ℝ := fun a => if h : a ∈ Ap ∪ An then c ⟨a, h⟩ else 0
    refine ⟨c', ?_, ?_, ?_⟩
    · intro a ha
      simp only [c', dif_pos ha]
      exact hc0 _
    · refine ⟨i0.1, i0.2, ?_⟩
      simp only [c', dif_pos i0.2]
      exact hi0
    · obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hmem
      refine ⟨x, hx, ?_⟩
      apply lfm_inj M hpd
      rw [hxe]
      have h1 : ∑ i : ↥(Ap ∪ An), c i • (σ i.1 • lfm M i.1) =
          ∑ a ∈ Ap ∪ An, c' a • (σ a • lfm M a) := by
        rw [← Finset.sum_coe_sort (Ap ∪ An)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c', dif_pos i.2]
      rw [h1, Finset.sum_union hd, map_sub, sub_eq_add_neg, map_sum, map_sum, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [σ, ha, if_true, one_smul, map_smul]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have hna : a ∉ Ap := fun h' => Finset.disjoint_left.1 hd h' ha
        simp only [σ, hna, if_false, map_smul]
        module

end Bil

end S1Aux

namespace S1Aux

open F26

section Key

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

theorem Em_span (χ : Bicolouring cs) (e : Bool) (P Mi : Set (B →₀ ℝ))
    (hE : ∀ γ ∈ P, ∀ β ∈ Mi, E1.Eform (Glue.toF16 χ) e γ β = 0) :
    ∀ a ∈ Submodule.span ℝ P, ∀ b ∈ Submodule.span ℝ Mi, E1.Eform (Glue.toF16 χ) e a b = 0 := by
  have h1 : ∀ γ ∈ P, Submodule.span ℝ Mi ≤ LinearMap.ker (Em χ e γ) := by
    intro γ hγ
    rw [Submodule.span_le]
    intro β hβ
    rw [SetLike.mem_coe, LinearMap.mem_ker, Em_apply]
    exact hE γ hγ β hβ
  intro a ha b hb
  have h2 : Submodule.span ℝ P ≤ LinearMap.ker ((Em χ e).flip b) := by
    rw [Submodule.span_le]
    intro γ hγ
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, Em_apply]
    have := h1 γ hγ hb
    rwa [LinearMap.mem_ker, Em_apply] at this
  have := h2 ha
  rwa [LinearMap.mem_ker, LinearMap.flip_apply, Em_apply] at this

theorem pos_comb_zero (M : CoxeterMatrix B) (A : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (ρ : B →₀ ℝ)
    (hA : ∀ γ ∈ A, 0 < E1.formP M γ ρ) (hc : ∀ γ ∈ A, 0 ≤ c γ)
    (h0 : E1.formP M (∑ γ ∈ A, c γ • γ) ρ = 0) : ∀ γ ∈ A, c γ = 0 := by
  rw [formP_sum_left] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun γ hγ => mul_nonneg (hc γ hγ) (hA γ hγ).le)).1 h0
  intro γ hγ
  have h := this γ hγ
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h (hA γ hγ).ne'

theorem neg_comb_zero (M : CoxeterMatrix B) (A : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (q : B →₀ ℝ)
    (hA : ∀ γ ∈ A, E1.formP M γ q < 0) (hc : ∀ γ ∈ A, 0 ≤ c γ)
    (h0 : E1.formP M (∑ γ ∈ A, c γ • γ) q = 0) : ∀ γ ∈ A, c γ = 0 := by
  rw [formP_sum_left] at h0
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun γ hγ => mul_nonpos_of_nonneg_of_nonpos (hc γ hγ) (hA γ hγ).le)).1 h0
  intro γ hγ
  have h := this γ hγ
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h (hA γ hγ).ne

theorem key1 (χ : Bicolouring cs) (e : Bool) (P Mi : Set (B →₀ ℝ))
    (hE : ∀ γ ∈ P, ∀ β ∈ Mi, E1.Eform (Glue.toF16 χ) e γ β = 0)
    (hpd : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.Eform (Glue.toF16 χ) e v v) (q ρ : B →₀ ℝ)
    (A₁ A₂ Fs : Finset (B →₀ ℝ)) (c₁ c₂ : (B →₀ ℝ) → ℝ) (x : B →₀ ℝ)
    (hA₁ : ∀ γ ∈ A₁, γ ∈ P ∧ 0 < E1.formP M γ ρ) (hA₂ : ∀ β ∈ A₂, β ∈ Mi ∧ E1.formP M β q < 0)
    (hFs : ∀ f ∈ Fs, f ∈ Mi ∧ E1.formP M f q = 0) (hc₁ : ∀ γ ∈ A₁, 0 ≤ c₁ γ) (hc₂ : ∀ β ∈ A₂, 0 ≤ c₂ β)
    (hx : x ∈ Submodule.span ℝ (Fs : Set (B →₀ ℝ)))
    (heq : ∑ γ ∈ A₁, c₁ γ • γ - ∑ β ∈ A₂, c₂ β • β = x) :
    (∀ γ ∈ A₁, c₁ γ = 0) ∧ (∀ β ∈ A₂, c₂ β = 0) := by
  set a := ∑ γ ∈ A₁, c₁ γ • γ with ha_def
  set a' := ∑ β ∈ A₂, c₂ β • β with ha'_def
  have ha : a ∈ Submodule.span ℝ P :=
    Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (Submodule.subset_span (hA₁ γ hγ).1)
  have ha' : a' ∈ Submodule.span ℝ Mi :=
    Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ (Submodule.subset_span (hA₂ β hβ).1)
  have hxM : x ∈ Submodule.span ℝ Mi :=
    Submodule.span_mono (fun f hf => (hFs f (Finset.mem_coe.1 hf)).1) hx
  have hax : a = a' + x := by rw [← heq]; abel
  have hEa : E1.Eform (Glue.toF16 χ) e a a = 0 := by
    have h1 := Em_span χ e P Mi hE a ha a' ha'
    have h2 := Em_span χ e P Mi hE a ha x hxM
    have h3 : E1.Eform (Glue.toF16 χ) e a (a' + x) =
        E1.Eform (Glue.toF16 χ) e a a' + E1.Eform (Glue.toF16 χ) e a x := by
      simp only [← Em_apply, map_add]
    rw [← hax] at h3
    rw [h3, h1, h2, add_zero]
  have ha0 : a = 0 := by
    by_contra hne
    have := hpd a hne
    linarith
  have hρ : E1.formP M a ρ = 0 := by rw [ha0]; exact formP_zero_left M ρ
  refine ⟨pos_comb_zero M A₁ c₁ ρ (fun γ hγ => (hA₁ γ hγ).2) hc₁ hρ, ?_⟩
  have hxq : E1.formP M x q = 0 := span_orth M q (Fs : Set (B →₀ ℝ)) (fun f hf => (hFs f hf).2) x hx
  have ha'x : a' = -x := by
    have : a' = a - x := by rw [hax]; abel
    rw [this, ha0, zero_sub]
  have : E1.formP M a' q = 0 := by
    rw [ha'x]
    have := formP_smul_left M (-1) x q
    rw [neg_one_smul] at this
    rw [this, hxq, mul_zero]
  exact neg_comb_zero M A₂ c₂ q (fun β hβ => (hA₂ β hβ).2) hc₂ this

theorem key2 (χ : Bicolouring cs) (e : Bool) (P Mi : Set (B →₀ ℝ))
    (hE : ∀ γ ∈ P, ∀ β ∈ Mi, E1.Eform (Glue.toF16 χ) e γ β = 0)
    (hpd : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.Eform (Glue.toF16 χ) e v v) (q ρ : B →₀ ℝ)
    (γ : B →₀ ℝ) (hγP : γ ∈ P) (hγq : E1.formP M γ q = 0) (hγρ : 0 < E1.formP M γ ρ)
    (A₁ A₂ Fs : Finset (B →₀ ℝ)) (c₁ c₂ : (B →₀ ℝ) → ℝ) (x : B →₀ ℝ)
    (hA₁ : ∀ δ ∈ A₁, δ ∈ P ∧ E1.formP M δ q < 0) (hA₂ : ∀ β ∈ A₂, β ∈ Mi)
    (hFs : ∀ f ∈ Fs, f ∈ Mi) (hc₁ : ∀ δ ∈ A₁, 0 ≤ c₁ δ)
    (hx : x ∈ Submodule.span ℝ (Fs : Set (B →₀ ℝ)))
    (heq : γ = ∑ δ ∈ A₁, c₁ δ • δ - ∑ β ∈ A₂, c₂ β • β + x) : False := by
  set a := ∑ δ ∈ A₁, c₁ δ • δ with ha_def
  set a' := ∑ β ∈ A₂, c₂ β • β with ha'_def
  have ha : a ∈ Submodule.span ℝ P :=
    Submodule.sum_mem _ fun δ hδ => Submodule.smul_mem _ _ (Submodule.subset_span (hA₁ δ hδ).1)
  have ha' : a' ∈ Submodule.span ℝ Mi :=
    Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ (Submodule.subset_span (hA₂ β hβ))
  have hxM : x ∈ Submodule.span ℝ Mi :=
    Submodule.span_mono (fun f hf => hFs f (Finset.mem_coe.1 hf)) hx
  have hγs : γ ∈ Submodule.span ℝ P := Submodule.subset_span hγP
  have e1 := Em_span χ e P Mi hE γ hγs a' ha'
  have e2 := Em_span χ e P Mi hE γ hγs x hxM
  have e3 := Em_span χ e P Mi hE a ha a' ha'
  have e4 := Em_span χ e P Mi hE a ha x hxM
  have hγe : γ = a - a' + x := heq
  have h1 : E1.Eform (Glue.toF16 χ) e γ γ = E1.Eform (Glue.toF16 χ) e γ a := by
    have := congrArg (Em χ e γ) hγe
    simp only [map_add, map_sub, Em_apply] at this
    rw [this, e1, e2]; ring
  have h2 : E1.Eform (Glue.toF16 χ) e a γ = E1.Eform (Glue.toF16 χ) e a a := by
    have := congrArg (Em χ e a) hγe
    simp only [map_add, map_sub, Em_apply] at this
    rw [this, e3, e4]; ring
  have h3 : E1.Eform (Glue.toF16 χ) e (a - γ) (a - γ) = 0 := by
    have : Em χ e (a - γ) (a - γ) = Em χ e a a - Em χ e a γ - Em χ e γ a + Em χ e γ γ := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    simp only [Em_apply] at this
    rw [this, h1, h2]; ring
  have h4 : a - γ = 0 := by
    by_contra hne
    have := hpd _ hne
    linarith
  have h5 : γ = a := (sub_eq_zero.1 h4).symm
  have h6 : E1.formP M a q = 0 := by rw [← h5]; exact hγq
  have h7 := neg_comb_zero M A₁ c₁ q (fun δ hδ => (hA₁ δ hδ).2) hc₁ h6
  have h8 : a = 0 := by
    rw [ha_def]
    exact Finset.sum_eq_zero fun δ hδ => by rw [h7 δ hδ, zero_smul]
  rw [h5, h8] at hγρ
  rw [formP_zero_left] at hγρ
  exact lt_irrefl _ hγρ

end Key

end S1Aux

namespace S1Aux

open F26

section Ctx

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

structure Ctx (χ : Bicolouring cs) (e : Bool) (q ρ : B →₀ ℝ) (ε : ℝ) (N N₂ Y R : Set (B →₀ ℝ)) : Prop where
  hN : N = R0.NQ cs q
  hY : C2.IsPiece χ e N Y
  hρ : ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ
  hε : 0 < ε
  h2a : N₂ = R0.NQ cs (q - ε • ρ)
  h2b : N₂ = N ∪ R0.PhiQpos cs q
  hR : C2.IsPiece χ e N₂ R
  hRY : R ⊆ Y

variable {χ : Bicolouring cs} {e : Bool} {q ρ : B →₀ ℝ} {ε : ℝ} {N N₂ Y R : Set (B →₀ ℝ)}

theorem Ctx.ccN (h : Ctx χ e q ρ ε N N₂ Y R) : C1.IsCoClosed cs N := by
  rw [h.hN]; exact HXH6Aux.nq_cc χ e q

theorem Ctx.ccN2 (h : Ctx χ e q ρ ε N N₂ Y R) : C1.IsCoClosed cs N₂ := by
  rw [h.h2a]; exact HXH6Aux.nq_cc χ e _

theorem Ctx.R_ne (h : Ctx χ e q ρ ε N N₂ Y R) : ∃ x, x ∈ R := by
  obtain ⟨x, hx, hR⟩ := h.hR
  refine ⟨x, ?_⟩
  rw [hR]
  show (x : B → ℝ) ∈ connectedComponentIn _ _
  exact mem_connectedComponentIn ⟨x, hx, rfl⟩

theorem Cl_mono {Y R : Set (B →₀ ℝ)} (hRY : R ⊆ Y) : C2.Cl R ⊆ C2.Cl Y := by
  intro y hy ε hε
  obtain ⟨z, hz, hzy⟩ := hy ε hε
  exact ⟨z, hRY hz, hzy⟩

theorem Ctx.N2_cases (h : Ctx χ e q ρ ε N N₂ Y R) {γ : B →₀ ℝ} (hγ : γ ∈ N₂) :
    (γ ∈ positiveRoots cs ∧ E1.formP M γ q < 0) ∨ (γ ∈ positiveRoots cs ∧ E1.formP M γ q = 0) := by
  rw [h.h2b] at hγ
  rcases hγ with hγ | hγ
  · rw [h.hN] at hγ; exact Or.inl hγ
  · exact Or.inr hγ

theorem Ctx.mem_N (h : Ctx χ e q ρ ε N N₂ Y R) {γ : B →₀ ℝ} : γ ∈ N ↔ γ ∈ positiveRoots cs ∧ E1.formP M γ q < 0 := by
  rw [h.hN]; rfl

theorem Ctx.E_PM (h : Ctx χ e q ρ ε N N₂ Y R) :
    ∀ γ ∈ C2.NPlus χ e N₂ R, ∀ β ∈ C2.NMinus χ e N₂ R, E1.Eform (Glue.toF16 χ) e γ β = 0 := by
  have := H6.unitProof_H6 B W M cs χ e (q - ε • ρ) R (by rw [← h.h2a]; exact h.hR)
  rw [← h.h2a] at this
  exact this

theorem Ctx.P_disj_M (h : Ctx χ e q ρ ε N N₂ Y R) {γ : B →₀ ℝ} (h1 : γ ∈ C2.NPlus χ e N₂ R)
    (h2 : γ ∈ C2.NMinus χ e N₂ R) : False := by
  obtain ⟨x0, hx0⟩ := h.R_ne
  have a := h1.2.2 x0 hx0
  have b := h2.2.2 x0 hx0
  linarith

theorem Ctx.a_plus (h : Ctx χ e q ρ ε N N₂ Y R) : C2.NPlus χ e N₂ R ∩ N ⊆ C2.NPlus χ e N Y := by
  rintro γ ⟨⟨hγ2, ⟨y, hyR, hgen⟩, hpos⟩, hγN⟩
  obtain ⟨x0, hx0⟩ := h.R_ne
  obtain ⟨-, -, -, -, -, -, -, hc, -, -, -, -, -⟩ := C2.unitProof_C2 B W M cs χ e N Y h.ccN h.hY
  obtain ⟨-, -, hmem⟩ := hc γ hγN y (Cl_mono h.hRY hyR) hgen
  rcases hmem with hm | hm
  · exact hm
  · exfalso
    have h1 := hm.2.2 x0 (h.hRY hx0)
    have h2 := hpos x0 hx0
    linarith

theorem Ctx.a_minus (h : Ctx χ e q ρ ε N N₂ Y R) : C2.NMinus χ e N₂ R ∩ N ⊆ C2.NMinus χ e N Y := by
  rintro γ ⟨⟨hγ2, ⟨y, hyR, hgen⟩, hneg⟩, hγN⟩
  obtain ⟨x0, hx0⟩ := h.R_ne
  obtain ⟨-, -, -, -, -, -, -, hc, -, -, -, -, -⟩ := C2.unitProof_C2 B W M cs χ e N Y h.ccN h.hY
  obtain ⟨-, -, hmem⟩ := hc γ hγN y (Cl_mono h.hRY hyR) hgen
  rcases hmem with hm | hm
  · exfalso
    have h1 := hm.2.2 x0 (h.hRY hx0)
    have h2 := hneg x0 hx0
    linarith
  · exact hm

theorem Ctx.a_zero (h : Ctx χ e q ρ ε N N₂ Y R) :
    (C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q) ∪ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) ⊆
      C2.NZero χ e N Y ∩ R0.PhiQ cs q := by
  obtain ⟨-, -, -, -, -, -, hb5, -, -, -, -, -, -⟩ := C2.unitProof_C2 B W M cs χ e N Y h.ccN h.hY
  have key : ∀ γ, γ ∈ N₂ → (∃ y ∈ C2.Cl R, C2.IsGeneric χ e γ y) → γ ∈ R0.PhiQ cs q →
      γ ∈ C2.NZero χ e N Y := by
    intro γ hγ2 ⟨y, hyR, hgen⟩ hq
    have hpos : γ ∈ positiveRoots cs := h.ccN2.1 hγ2
    have hγN : γ ∉ N := by
      intro hN'
      have h1 := (h.mem_N.1 hN').2
      have h2 := hq.2
      linarith
    have hgen' : G5.Ro χ e y = {γ} := hgen
    have hγRo : γ ∈ G5.Ro χ e y := by rw [hgen']; exact Set.mem_singleton γ
    have hyY : y ∈ Y := by
      by_contra hn
      have hon := hb5 y (Cl_mono h.hRY hyR) hn
      obtain ⟨δ, hδN, hδ⟩ := (C2r.on_iff χ e N h.ccN.1 y).1 hon
      rw [hgen'] at hδ
      have : δ = γ := hδ
      exact hγN (this ▸ hδN)
    exact ⟨hpos, hγN, y, hyY, hγRo.2⟩
  rintro γ (⟨⟨hγ2, hg, -⟩, hq⟩ | ⟨⟨hγ2, hg, -⟩, hq⟩)
  · exact ⟨key γ hγ2 hg hq, hq⟩
  · exact ⟨key γ hγ2 hg hq, hq⟩

end Ctx

end S1Aux

namespace S1Aux

open F26

section PartB

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem pdE (χ : Bicolouring cs) (e : Bool) : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.Eform (Glue.toF16 χ) e v v :=
  (E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.2.2.1

theorem pdP (χ : Bicolouring cs) (e : Bool) : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.formP M v v := by
  intro v hv
  have h1 := (E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.2.1 v
  have h2 := pdE χ e v hv
  rw [h1] at h2
  linarith

theorem orth_sum (M : CoxeterMatrix B) (A : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (q : B →₀ ℝ)
    (hA : ∀ a ∈ A, E1.formP M a q = 0) : E1.formP M (∑ a ∈ A, c a • a) q = 0 := by
  rw [formP_sum_left]
  exact Finset.sum_eq_zero fun a ha => by rw [hA a ha, mul_zero]

variable {χ : Bicolouring cs} {e : Bool} {q ρ : B →₀ ℝ} {ε : ℝ} {N N₂ Y R : Set (B →₀ ℝ)}

theorem Ctx.regB (h : Ctx χ e q ρ ε N N₂ Y R) :
    ∀ z ∈ C2.Cl R, (∀ γ ∈ C2.NPlus χ e N₂ R ∩ N, 0 < E1.formP M γ z) →
      (∀ γ ∈ C2.NMinus χ e N₂ R ∩ N, E1.formP M γ z < 0) → z ∈ Y := by
  classical
  intro z hzR hP hM
  by_contra hzY
  have hzY' : z ∈ C2.Cl Y := Cl_mono h.hRY hzR
  obtain ⟨-, -, -, -, -, -, -, -, hd1, hd2, -, -, -⟩ :=
    C2.unitProof_C2 B W M cs χ e N Y h.ccN h.hY
  obtain ⟨-, -, -, -, -, -, -, -, hd1', hd2', -, -, -⟩ :=
    C2.unitProof_C2 B W M cs χ e N₂ R h.ccN2 h.hR
  obtain ⟨β, s, hβN, hs, hβY, hβz⟩ : ∃ β s, β ∈ N ∧ (s = 1 ∨ s = -1) ∧
      (∀ y ∈ Y, 0 < s * E1.formP M β y) ∧ E1.formP M β z = 0 := by
    by_contra hcon
    apply hzY
    rw [hd1 z]
    have hcl := (hd2 z).1 hzY'
    constructor
    · intro γ hγ
      rcases (hcl.1 γ hγ).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        exact hcon ⟨γ, 1, hγ.1, Or.inl rfl, fun y hy => by simpa using hγ.2.2 y hy, heq.symm⟩
    · intro γ hγ
      rcases (hcl.2 γ hγ).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        exact hcon ⟨γ, -1, hγ.1, Or.inr rfl, fun y hy => by have := hγ.2.2 y hy; linarith, heq⟩
  have hβq : E1.formP M β q < 0 := (h.mem_N.1 hβN).2
  set β' : B →₀ ℝ := s • β with hβ'
  have hs0 : s ≠ 0 := by rcases hs with hs | hs <;> simp [hs]
  have hβ'Y : ∀ y ∈ Y, 0 < E1.formP M β' y := by
    intro y hy; rw [hβ', formP_smul_left]; exact hβY y hy
  have hβ'z : E1.formP M β' z = 0 := by rw [hβ', formP_smul_left, hβz, mul_zero]
  have hβ'q : E1.formP M β' q ≠ 0 := by
    rw [hβ', formP_smul_left]
    exact mul_ne_zero hs0 hβq.ne
  -- the roots vanishing at z
  set P := C2.NPlus χ e N₂ R with hPdef
  set Mi := C2.NMinus χ e N₂ R with hMdef
  have hsub : P ∪ Mi ⊆ positiveRoots cs := fun γ hγ =>
    h.ccN2.1 (hγ.elim (fun h' => h'.1) (fun h' => h'.1))
  have hfin : (P ∪ Mi).Finite := (C2a.finite_pos cs).subset hsub
  set Pf := hfin.toFinset with hPf
  have hPfmem : ∀ δ, δ ∈ Pf ↔ δ ∈ P ∨ δ ∈ Mi := by
    intro δ; rw [hPf, Set.Finite.mem_toFinset]; rfl
  set Dp := Pf.filter (fun δ => δ ∈ P ∧ E1.formP M δ z = 0) with hDp
  set Dm := Pf.filter (fun δ => δ ∈ Mi ∧ E1.formP M δ z = 0) with hDm
  have orthP : ∀ δ ∈ P, E1.formP M δ z = 0 → E1.formP M δ q = 0 := by
    intro δ hδ hz0
    rcases h.N2_cases hδ.1 with hc | hc
    · exfalso
      have := hP δ ⟨hδ, h.mem_N.2 hc⟩
      linarith
    · exact hc.2
  have orthM : ∀ δ ∈ Mi, E1.formP M δ z = 0 → E1.formP M δ q = 0 := by
    intro δ hδ hz0
    rcases h.N2_cases hδ.1 with hc | hc
    · exfalso
      have := hM δ ⟨hδ, h.mem_N.2 hc⟩
      linarith
    · exact hc.2
  have hβ'Dm : β' ∉ Dm := by
    intro hm
    have hm' := (Finset.mem_filter.1 hm).2
    exact hβ'q (orthM β' hm'.1 hm'.2)
  have hd : Disjoint Dp (insert β' Dm) := by
    rw [Finset.disjoint_left]
    intro δ hδ hδ'
    have hδ1 := (Finset.mem_filter.1 hδ).2
    rcases Finset.mem_insert.1 hδ' with hδb | hδm
    · exact hβ'q (hδb ▸ orthP δ hδ1.1 hδ1.2)
    · exact h.P_disj_M hδ1.1 (Finset.mem_filter.1 hδm).2.1
  rcases gordanPN M (pdP χ e) Dp (insert β' Dm) ∅ hd with ⟨u, hu1, hu2, -⟩ | ⟨c, hc0, ⟨a0, ha0mem, ha0⟩, x, hx, hxe⟩
  · -- the point z + t u lies in R
    let σ : (B →₀ ℝ) → ℝ := fun δ => if δ ∈ P then 1 else -1
    have hp : ∀ δ ∈ Pf, 0 ≤ σ δ * E1.formP M δ z := by
      intro δ hδ
      have hcl := (hd2' z).1 hzR
      by_cases hδP : δ ∈ P
      · simp only [σ, hδP, if_true, one_mul]; exact hcl.1 δ hδP
      · have hδM : δ ∈ Mi := ((hPfmem δ).1 hδ).resolve_left hδP
        simp only [σ, hδP, if_false]
        have := hcl.2 δ hδM
        linarith
    have hpr : ∀ δ ∈ Pf, σ δ * E1.formP M δ z = 0 → 0 < σ δ * E1.formP M δ u := by
      intro δ hδ h0
      by_cases hδP : δ ∈ P
      · simp only [σ, hδP, if_true, one_mul] at h0 ⊢
        exact hu1 δ (Finset.mem_filter.2 ⟨hδ, hδP, h0⟩)
      · have hδM : δ ∈ Mi := ((hPfmem δ).1 hδ).resolve_left hδP
        simp only [σ, hδP, if_false] at h0 ⊢
        have hz0 : E1.formP M δ z = 0 := by linarith
        have := hu2 δ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hδ, hδM, hz0⟩))
        linarith
    obtain ⟨t, ht, hall⟩ := smallt Pf (fun δ => σ δ * E1.formP M δ z) (fun δ => σ δ * E1.formP M δ u) hp hpr
    have hxR : z + t • u ∈ R := by
      rw [hd1' (z + t • u)]
      constructor
      · intro γ hγ
        have := hall γ ((hPfmem γ).2 (Or.inl hγ))
        simp only [σ, hγ, if_true, one_mul] at this
        rw [C2g.formP_add_smul]; exact this
      · intro γ hγ
        have hγP : γ ∉ P := fun hP' => h.P_disj_M hP' hγ
        have := hall γ ((hPfmem γ).2 (Or.inr hγ))
        simp only [σ, hγP, if_false] at this
        rw [C2g.formP_add_smul]; linarith
    have h1 := hβ'Y _ (h.hRY hxR)
    rw [C2g.formP_add_smul, hβ'z, zero_add] at h1
    have h2 := hu2 β' (Finset.mem_insert_self _ _)
    nlinarith
  · -- Farkas alternative
    have hx0 : x = 0 := by simpa using hx
    rw [Finset.sum_insert hβ'Dm, hx0] at hxe
    have hq := congrArg (fun v => E1.formP M v q) hxe
    simp only [formP_zero_left, formP_sub_left, formP_add_left, formP_smul_left] at hq
    have hq1 : E1.formP M (∑ a ∈ Dp, c a • a) q = 0 :=
      orth_sum M Dp c q fun a ha => let h' := (Finset.mem_filter.1 ha).2; orthP a h'.1 h'.2
    have hq2 : E1.formP M (∑ a ∈ Dm, c a • a) q = 0 :=
      orth_sum M Dm c q fun a ha => let h' := (Finset.mem_filter.1 ha).2; orthM a h'.1 h'.2
    have hcβ : c β' = 0 := by
      rw [hq1, hq2] at hq
      have : c β' * E1.formP M β' q = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · exact absurd h0 hβ'q
    -- pairing with u0 = x0 - z
    obtain ⟨x0, hx0R⟩ := h.R_ne
    have hR1 := (hd1' x0).1 hx0R
    have hu01 : ∀ a ∈ Dp, 0 < E1.formP M a (x0 - z) := by
      intro a ha
      have h' := (Finset.mem_filter.1 ha).2
      have := hR1.1 a h'.1
      rw [show x0 - z = x0 + (-1 : ℝ) • z by simp [sub_eq_add_neg], C2g.formP_add_smul, h'.2]
      linarith
    have hu02 : ∀ a ∈ Dm, E1.formP M a (x0 - z) < 0 := by
      intro a ha
      have h' := (Finset.mem_filter.1 ha).2
      have := hR1.2 a h'.1
      rw [show x0 - z = x0 + (-1 : ℝ) • z by simp [sub_eq_add_neg], C2g.formP_add_smul, h'.2]
      linarith
    have hp0 := congrArg (fun v => E1.formP M v (x0 - z)) hxe
    simp only [formP_zero_left, formP_sub_left, formP_add_left, formP_smul_left, hcβ, zero_mul, zero_add,
      formP_sum_left] at hp0
    have hs1 : 0 ≤ ∑ a ∈ Dp, c a * E1.formP M a (x0 - z) :=
      Finset.sum_nonneg fun a ha => mul_nonneg (hc0 a (Finset.mem_union_left _ (by
        exact ha))) (hu01 a ha).le
    have hs2 : 0 ≤ ∑ a ∈ Dm, c a * (-E1.formP M a (x0 - z)) :=
      Finset.sum_nonneg fun a ha => mul_nonneg (hc0 a (Finset.mem_union_right _
        (Finset.mem_insert_of_mem ha))) (neg_nonneg.2 (hu02 a ha).le)
    have hs3 : ∑ a ∈ Dp, c a * E1.formP M a (x0 - z) + ∑ a ∈ Dm, c a * (-E1.formP M a (x0 - z)) = 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith
    have hs1' : ∑ a ∈ Dp, c a * E1.formP M a (x0 - z) = 0 := by linarith
    have hs2' : ∑ a ∈ Dm, c a * (-E1.formP M a (x0 - z)) = 0 := by linarith
    have hz1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => mul_nonneg (hc0 a (Finset.mem_union_left _ ha))
      (hu01 a ha).le)).1 hs1'
    have hz2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => mul_nonneg (hc0 a (Finset.mem_union_right _
        (Finset.mem_insert_of_mem ha))) (neg_nonneg.2 (hu02 a ha).le))).1 hs2'
    rcases Finset.mem_union.1 ha0mem with hm | hm
    · have := hz1 a0 hm
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 (hu01 a0 hm).ne'
    · rcases Finset.mem_insert.1 hm with hm | hm
      · rw [hm] at ha0; linarith
      · have := hz2 a0 hm
        rcases mul_eq_zero.1 this with h0 | h0
        · linarith
        · exact absurd (neg_eq_zero.1 h0) (hu02 a0 hm).ne

end PartB

end S1Aux

namespace S1Aux

open F26

section PartC

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem exists_fin (cs : CoxeterSystem M W) (S : Set (B →₀ ℝ)) (h : S ⊆ positiveRoots cs) :
    ∃ A : Finset (B →₀ ℝ), ∀ a, a ∈ A ↔ a ∈ S :=
  ⟨((C2a.finite_pos cs).subset h).toFinset, fun a => Set.Finite.mem_toFinset _⟩

theorem formP_sub_right (M : CoxeterMatrix B) (δ y z : B →₀ ℝ) :
    E1.formP M δ (y - z) = E1.formP M δ y - E1.formP M δ z := by
  unfold E1.formP
  simp only [map_sub]
  ring

variable {χ : Bicolouring cs} {e : Bool} {q ρ : B →₀ ℝ} {ε : ℝ} {N N₂ Y R : Set (B →₀ ℝ)}

theorem Ctx.P_sub (h : Ctx χ e q ρ ε N N₂ Y R) : C2.NPlus χ e N₂ R ⊆ positiveRoots cs :=
  fun γ hγ => h.ccN2.1 hγ.1

theorem Ctx.M_sub (h : Ctx χ e q ρ ε N N₂ Y R) : C2.NMinus χ e N₂ R ⊆ positiveRoots cs :=
  fun γ hγ => h.ccN2.1 hγ.1

theorem Ctx.regC (h : Ctx χ e q ρ ε N N₂ Y R) :
    ∃ z ∈ Y ∩ C2.Cl R, (∀ γ ∈ C2.NPlus χ e N₂ R, 0 < E1.formP M γ z) ∧
      (∀ γ ∈ C2.NMinus χ e N₂ R ∩ N, E1.formP M γ z < 0) ∧
      ∀ γ ∈ C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ z = 0 := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, hd2', -, -, -⟩ :=
    C2.unitProof_C2 B W M cs χ e N₂ R h.ccN2 h.hR
  obtain ⟨-, -, -, -, -, -, -, -, hd1', -, -, -, -⟩ :=
    C2.unitProof_C2 B W M cs χ e N₂ R h.ccN2 h.hR
  obtain ⟨Pf, hPf⟩ := exists_fin cs (C2.NPlus χ e N₂ R) h.P_sub
  obtain ⟨Mnf, hMnf⟩ := exists_fin cs (C2.NMinus χ e N₂ R ∩ N) (fun γ hγ => h.M_sub hγ.1)
  obtain ⟨Mzf, hMzf⟩ := exists_fin cs (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) (fun γ hγ => h.M_sub hγ.1)
  have hd : Disjoint Pf Mnf := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    exact h.P_disj_M ((hPf a).1 ha) ((hMnf a).1 ha').1
  -- every element of the minus set is in N or in Phi_q
  have hMsplit : ∀ γ ∈ C2.NMinus χ e N₂ R, γ ∈ N ∨ γ ∈ R0.PhiQ cs q := by
    intro γ hγ
    rcases h.N2_cases hγ.1 with hc | hc
    · exact Or.inl (h.mem_N.2 hc)
    · exact Or.inr ⟨(h.ccN2.1 hγ.1).1, hc.2⟩
  rcases gordanPN M (pdP χ e) Pf Mnf Mzf hd with ⟨u, hu1, hu2, hu3⟩ | ⟨c, hc0, ⟨a0, ha0mem, ha0⟩, x, hx, hxe⟩
  · have hzP : ∀ γ ∈ C2.NPlus χ e N₂ R, 0 < E1.formP M γ u := fun γ hγ => hu1 γ ((hPf γ).2 hγ)
    have hzMn : ∀ γ ∈ C2.NMinus χ e N₂ R ∩ N, E1.formP M γ u < 0 := fun γ hγ => hu2 γ ((hMnf γ).2 hγ)
    have hzMz : ∀ γ ∈ C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ u = 0 :=
      fun γ hγ => hu3 γ ((hMzf γ).2 hγ)
    have hCl : u ∈ C2.Cl R := by
      rw [hd2' u]
      refine ⟨fun γ hγ => (hzP γ hγ).le, fun γ hγ => ?_⟩
      rcases hMsplit γ hγ with hN' | hq
      · exact (hzMn γ ⟨hγ, hN'⟩).le
      · exact (hzMz γ ⟨hγ, hq⟩).le
    have hY' : u ∈ Y := h.regB u hCl (fun γ hγ => hzP γ hγ.1) (fun γ hγ => hzMn γ hγ)
    exact ⟨u, ⟨hY', hCl⟩, hzP, hzMn, hzMz⟩
  · exfalso
    have hk := key1 χ e (C2.NPlus χ e N₂ R) (C2.NMinus χ e N₂ R) h.E_PM (pdE χ e) q ρ Pf Mnf Mzf c c x
      (fun γ hγ => ⟨(hPf γ).1 hγ, h.hρ γ (h.P_sub ((hPf γ).1 hγ))⟩)
      (fun β hβ => ⟨((hMnf β).1 hβ).1, (h.mem_N.1 ((hMnf β).1 hβ).2).2⟩)
      (fun f hf => ⟨((hMzf f).1 hf).1, ((hMzf f).1 hf).2.2⟩)
      (fun γ hγ => hc0 γ (Finset.mem_union_left _ hγ)) (fun β hβ => hc0 β (Finset.mem_union_right _ hβ))
      hx hxe
    rcases Finset.mem_union.1 ha0mem with hm | hm
    · exact absurd (hk.1 a0 hm) ha0.ne'
    · exact absurd (hk.2 a0 hm) ha0.ne'

end PartC

end S1Aux

namespace S1Aux

open F26

section PartD

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {e : Bool} {q ρ : B →₀ ℝ} {ε : ℝ} {N N₂ Y R : Set (B →₀ ℝ)}

theorem Ctx.split_mem (h : Ctx χ e q ρ ε N N₂ Y R) {γ : B →₀ ℝ} (hγ : γ ∈ N₂) :
    γ ∈ N ∨ γ ∈ R0.PhiQ cs q := by
  rcases h.N2_cases hγ with hc | hc
  · exact Or.inl (h.mem_N.2 hc)
  · exact Or.inr ⟨hc.1.1, hc.2⟩

theorem Ctx.regD (h : Ctx χ e q ρ ε N N₂ Y R) :
    (C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q).Nonempty →
      ∃ w ∈ Y ∩ C2.Cl R, (∀ γ ∈ C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ w = 0) ∧
        ∃ γ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ w = 0 := by
  classical
  rintro ⟨γ₀, hγ₀P, hγ₀q⟩
  obtain ⟨z, ⟨hzY, hzCl⟩, hzP, hzMn, hzMz⟩ := h.regC
  obtain ⟨-, -, -, -, -, -, -, -, -, hd2', -, -, -⟩ :=
    C2.unitProof_C2 B W M cs χ e N₂ R h.ccN2 h.hR
  let Mw : (B →₀ ℝ) → Prop := fun y =>
    (∀ γ ∈ C2.NPlus χ e N₂ R ∩ N, 0 < E1.formP M γ y) ∧
    (∀ γ ∈ C2.NMinus χ e N₂ R ∩ N, E1.formP M γ y < 0) ∧
    ∀ γ ∈ C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ y = 0
  have hMwz : Mw z := ⟨fun γ hγ => hzP γ hγ.1, hzMn, hzMz⟩
  have hgood : ∀ w, Mw w → (∀ δ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q, 0 ≤ E1.formP M δ w) →
      w ∈ Y ∩ C2.Cl R := by
    rintro w ⟨hw1, hw2, hw3⟩ hw4
    have hCl : w ∈ C2.Cl R := by
      rw [hd2' w]
      refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
      · rcases h.split_mem hγ.1 with hN' | hq
        · exact (hw1 γ ⟨hγ, hN'⟩).le
        · exact hw4 γ ⟨hγ, hq⟩
      · rcases h.split_mem hγ.1 with hN' | hq
        · exact (hw2 γ ⟨hγ, hN'⟩).le
        · exact (hw3 γ ⟨hγ, hq⟩).le
    exact ⟨h.regB w hCl (fun γ hγ => hw1 γ hγ) (fun γ hγ => hw2 γ hγ), hCl⟩
  by_cases hcase : ∃ y, Mw y ∧ ∃ γ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q, E1.formP M γ y ≤ 0
  · obtain ⟨y, hy, γ₁, hγ₁, hle⟩ := hcase
    obtain ⟨Zf, hZf⟩ := exists_fin cs {δ | δ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q ∧ E1.formP M δ y ≤ 0}
      (fun δ hδ => h.P_sub hδ.1.1)
    have hZne : Zf.Nonempty := ⟨γ₁, (hZf γ₁).2 ⟨hγ₁, hle⟩⟩
    obtain ⟨δs, hδsZ, hmin⟩ := Finset.exists_min_image Zf
      (fun δ => E1.formP M δ z / (E1.formP M δ z - E1.formP M δ y)) hZne
    have hzpos : ∀ δ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q, 0 < E1.formP M δ z := fun δ hδ => hzP δ hδ.1
    have hδs := (hZf δs).1 hδsZ
    have hden : 0 < E1.formP M δs z - E1.formP M δs y := by
      have := hzpos δs hδs.1; linarith [hδs.2]
    set t := E1.formP M δs z / (E1.formP M δs z - E1.formP M δs y) with ht
    have ht0 : 0 < t := div_pos (hzpos δs hδs.1) hden
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hden]; linarith [hδs.2]
    have htd : t * (E1.formP M δs z - E1.formP M δs y) = E1.formP M δs z := div_mul_cancel₀ _ hden.ne'
    have hlin : ∀ δ, E1.formP M δ (z + t • (y - z)) = E1.formP M δ z + t * (E1.formP M δ y - E1.formP M δ z) := by
      intro δ; rw [C2g.formP_add_smul, formP_sub_right]
    have hMw : Mw (z + t • (y - z)) := by
      refine ⟨fun γ hγ => ?_, fun γ hγ => ?_, fun γ hγ => ?_⟩
      · have h1 := hy.1 γ hγ
        have h2 := hMwz.1 γ hγ
        rw [hlin]
        have := mul_nonneg (sub_nonneg.2 ht1) h2.le
        have := mul_pos ht0 h1
        nlinarith
      · have h1 := hy.2.1 γ hγ
        have h2 := hMwz.2.1 γ hγ
        rw [hlin]
        have := mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 h2.le)
        have := mul_pos ht0 (neg_pos.2 h1)
        nlinarith
      · rw [hlin, hy.2.2 γ hγ, hMwz.2.2 γ hγ]; ring
    have hnn : ∀ δ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q, 0 ≤ E1.formP M δ (z + t • (y - z)) := by
      intro δ hδ
      rw [hlin]
      have hfz := hzpos δ hδ
      by_cases hδy : E1.formP M δ y ≤ 0
      · have hmin' := hmin δ ((hZf δ).2 ⟨hδ, hδy⟩)
        have hd : 0 < E1.formP M δ z - E1.formP M δ y := by linarith
        rw [le_div_iff₀ hd] at hmin'
        nlinarith
      · push_neg at hδy
        have := mul_nonneg (sub_nonneg.2 ht1) hfz.le
        have := mul_pos ht0 hδy
        nlinarith
    refine ⟨z + t • (y - z), hgood _ hMw hnn, hMw.2.2, δs, hδs.1, ?_⟩
    rw [hlin]; linarith
  · exfalso
    have hcase' : ∀ y, Mw y → ∀ γ ∈ C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q, 0 < E1.formP M γ y := by
      intro y hy γ hγ
      by_contra hn
      exact hcase ⟨y, hy, γ, hγ, not_lt.1 hn⟩
    obtain ⟨A₁, hA₁⟩ := exists_fin cs (C2.NPlus χ e N₂ R ∩ N) (fun γ hγ => h.P_sub hγ.1)
    obtain ⟨A₂, hA₂⟩ := exists_fin cs (C2.NMinus χ e N₂ R ∩ N) (fun γ hγ => h.M_sub hγ.1)
    obtain ⟨Fs, hFs⟩ := exists_fin cs (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) (fun γ hγ => h.M_sub hγ.1)
    have hγ₀A₁ : γ₀ ∉ A₁ := by
      intro hm
      have := (h.mem_N.1 ((hA₁ γ₀).1 hm).2).2
      have h2 := hγ₀q.2
      linarith
    have hγ₀A₂ : γ₀ ∉ A₂ := fun hm => h.P_disj_M hγ₀P ((hA₂ γ₀).1 hm).1
    have hd : Disjoint A₁ (insert γ₀ A₂) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      rcases Finset.mem_insert.1 ha' with hh | hh
      · exact hγ₀A₁ (hh ▸ ha)
      · exact h.P_disj_M ((hA₁ a).1 ha).1 ((hA₂ a).1 hh).1
    rcases gordanPN M (pdP χ e) A₁ (insert γ₀ A₂) Fs hd with
      ⟨u, hu1, hu2, hu3⟩ | ⟨c, hc0, ⟨a0, ha0mem, ha0⟩, x, hx, hxe⟩
    · have hMwu : Mw u := ⟨fun γ hγ => hu1 γ ((hA₁ γ).2 hγ),
        fun γ hγ => hu2 γ (Finset.mem_insert_of_mem ((hA₂ γ).2 hγ)), fun γ hγ => hu3 γ ((hFs γ).2 hγ)⟩
      have h1 := hcase' u hMwu γ₀ ⟨hγ₀P, hγ₀q⟩
      have h2 := hu2 γ₀ (Finset.mem_insert_self _ _)
      linarith
    · rw [Finset.sum_insert hγ₀A₂] at hxe
      have hc₁ : ∀ γ ∈ A₁, 0 ≤ c γ := fun γ hγ => hc0 γ (Finset.mem_union_left _ hγ)
      have hc₂ : ∀ γ ∈ A₂, 0 ≤ c γ := fun γ hγ =>
        hc0 γ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hγ))
      have hcγ : 0 ≤ c γ₀ := hc0 γ₀ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      by_cases hc0z : c γ₀ = 0
      · rw [hc0z, zero_smul, zero_add] at hxe
        have hk := key1 χ e (C2.NPlus χ e N₂ R) (C2.NMinus χ e N₂ R) h.E_PM (pdE χ e) q ρ A₁ A₂ Fs c c x
          (fun γ hγ => ⟨((hA₁ γ).1 hγ).1, h.hρ γ (h.P_sub ((hA₁ γ).1 hγ).1)⟩)
          (fun β hβ => ⟨((hA₂ β).1 hβ).1, (h.mem_N.1 ((hA₂ β).1 hβ).2).2⟩)
          (fun f hf => ⟨((hFs f).1 hf).1, ((hFs f).1 hf).2.2⟩) hc₁ hc₂ hx hxe
        rcases Finset.mem_union.1 ha0mem with hm | hm
        · exact absurd (hk.1 a0 hm) ha0.ne'
        · rcases Finset.mem_insert.1 hm with hm | hm
          · rw [hm] at ha0; exact absurd hc0z ha0.ne'
          · exact absurd (hk.2 a0 hm) ha0.ne'
      · have hcpos : 0 < c γ₀ := lt_of_le_of_ne hcγ (Ne.symm hc0z)
        set k := (c γ₀)⁻¹ with hkdef
        have hk : k * c γ₀ = 1 := inv_mul_cancel₀ hcpos.ne'
        have hk0 : 0 ≤ k := inv_nonneg.2 hcpos.le
        refine key2 χ e (C2.NPlus χ e N₂ R) (C2.NMinus χ e N₂ R) h.E_PM (pdE χ e) q ρ γ₀ hγ₀P hγ₀q.2
          (h.hρ γ₀ (h.P_sub hγ₀P)) A₁ A₂ Fs (fun a => k * c a) (fun a => k * c a) ((-k) • x)
          (fun δ hδ => ⟨((hA₁ δ).1 hδ).1, (h.mem_N.1 ((hA₁ δ).1 hδ).2).2⟩)
          (fun β hβ => ((hA₂ β).1 hβ).1) (fun f hf => ((hFs f).1 hf).1)
          (fun δ hδ => mul_nonneg hk0 (hc₁ δ hδ)) (Submodule.smul_mem _ _ hx) ?_
        have h3 : c γ₀ • γ₀ = ∑ a ∈ A₁, c a • a - ∑ a ∈ A₂, c a • a - x := by
          rw [← hxe]; abel
        have e1 : ∑ a ∈ A₁, (k * c a) • a = k • ∑ a ∈ A₁, c a • a := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [mul_smul]
        have e2 : ∑ a ∈ A₂, (k * c a) • a = k • ∑ a ∈ A₂, c a • a := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [mul_smul]
        show γ₀ = ∑ a ∈ A₁, (k * c a) • a - ∑ a ∈ A₂, (k * c a) • a + (-k) • x
        rw [e1, e2]
        calc γ₀ = k • (c γ₀ • γ₀) := by rw [smul_smul, hk, one_smul]
          _ = k • (∑ a ∈ A₁, c a • a - ∑ a ∈ A₂, c a • a - x) := by rw [h3]
          _ = _ := by module

end PartD

end S1Aux

theorem S1.unitProof_S1 : S1.UNIT_S1 := by
  intro B W _ M _ _ cs χ e q ρ ε N N₂ Y R hN hY hρ hε h2a h2b hR hRY
  have h : S1Aux.Ctx χ e q ρ ε N N₂ Y R := ⟨hN, hY, hρ, hε, h2a, h2b, hR, hRY⟩
  exact ⟨⟨h.a_plus, h.a_minus, h.a_zero, h.E_PM⟩, h.regB, h.regC, h.regD⟩
