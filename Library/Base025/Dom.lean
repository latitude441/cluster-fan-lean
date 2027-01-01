/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Glue
public import Library.Base025.Defs
public import Mathlib.Tactic.Group

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

namespace Dom

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(a w a⁻¹) (σ(a) x) = σ(a) (σ(w) x)`. -/
theorem conj_apply_apply (cs : CoxeterSystem M W) (a w : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (a * w * a⁻¹) (CoxeterSystem.geometricRepresentation cs a x) =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs w x) := by
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply,
    Glue.geometricRepresentation_mul_apply]

/-- `a w a⁻¹` fixes `σ(a) x` iff `w` fixes `x`. -/
theorem conj_fix_iff (cs : CoxeterSystem M W) (a w : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (a * w * a⁻¹) (CoxeterSystem.geometricRepresentation cs a x) =
        CoxeterSystem.geometricRepresentation cs a x ↔
      CoxeterSystem.geometricRepresentation cs w x = x := by
  rw [conj_apply_apply]
  exact (Glue.geometricRepresentation_apply_injective cs a).eq_iff

/-- If every `v⁻¹ s_l v` (`l ∈ L`) lies in the subgroup `H`, then `v⁻¹ g v ∈ H` for every `g ∈ W_L`. -/
theorem conj_mem_of_mem_parabolic (cs : CoxeterSystem M W) (v : W) {L : Set B} {H : Subgroup W}
    (hgen : ∀ l ∈ L, v⁻¹ * cs.simple l * v ∈ H) {g : W} (hg : g ∈ parabolic cs L) : v⁻¹ * g * v ∈ H := by
  refine Subgroup.closure_induction (p := fun g _ => v⁻¹ * g * v ∈ H) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨l, hl, rfl⟩
    exact hgen l hl
  · have h : v⁻¹ * 1 * v = 1 := by group
    rw [h]
    exact H.one_mem
  · intro x y _ _ hx hy
    have h : v⁻¹ * (x * y) * v = (v⁻¹ * x * v) * (v⁻¹ * y * v) := by group
    rw [h]
    exact H.mul_mem hx hy
  · intro x _ hx
    have h : v⁻¹ * x⁻¹ * v = (v⁻¹ * x * v)⁻¹ := by group
    rw [h]
    exact H.inv_mem hx

theorem stab_two_of (cs : CoxeterSystem M W) [Finite W]
    (hS : ∀ (J : Set B) (x : B →₀ ℝ) (w : W), x ∈ closedChamberOn M J → w ∈ parabolic cs J →
      (CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (J ∩ wallIndices M x)))
    {p q : B →₀ ℝ} {v : W}
    (hp : CoxeterSystem.geometricRepresentation cs v p ∈ closedChamberOn M Set.univ)
    (hq : CoxeterSystem.geometricRepresentation cs v q ∈
      closedChamberOn M (wallIndices M (CoxeterSystem.geometricRepresentation cs v p))) (w : W) :
    (CoxeterSystem.geometricRepresentation cs w p = p ∧ CoxeterSystem.geometricRepresentation cs w q = q ↔
      v * w * v⁻¹ ∈ parabolic cs (wallIndices M (CoxeterSystem.geometricRepresentation cs v p) ∩
        wallIndices M (CoxeterSystem.geometricRepresentation cs v q))) := by
  rw [← conj_fix_iff cs v w p, ← conj_fix_iff cs v w q, Glue.fix_iff_mem_parabolic cs hp]
  constructor
  · rintro ⟨hgJ, hgq⟩
    exact (hS _ _ _ hq hgJ).1 hgq
  · intro hgL
    have hgJ := Glue.parabolic_mono cs Set.inter_subset_left hgL
    exact ⟨hgJ, (hS _ _ _ hq hgJ).2 hgL⟩

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem domUniq [Finite W] (cs : CoxeterSystem M W) {J : Set B} {Y : Set (B →₀ ℝ)}
    (hY : ∀ w ∈ parabolic cs J, ∀ y ∈ Y, CoxeterSystem.geometricRepresentation cs w y ∈ Y)
    (hP : Defs.PFDFacts cs) :
    (∃! y₀, y₀ ∈ Y ∩ closedChamberOn M J) ↔
      (Y.Nonempty ∧ ∀ y ∈ Y, ∀ y' ∈ Y, ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w y = y') := by
  obtain ⟨hE, hU, -⟩ := hP
  constructor
  · rintro ⟨y₀, ⟨hy₀Y, -⟩, huniq⟩
    refine ⟨⟨y₀, hy₀Y⟩, fun y hy y' hy' => ?_⟩
    obtain ⟨u, hu, huC⟩ := hE J y
    obtain ⟨u', hu', hu'C⟩ := hE J y'
    have h1 : CoxeterSystem.geometricRepresentation cs u y = y₀ := huniq _ ⟨hY u hu y hy, huC⟩
    have h2 : CoxeterSystem.geometricRepresentation cs u' y' = y₀ := huniq _ ⟨hY u' hu' y' hy', hu'C⟩
    refine ⟨u'⁻¹ * u, Subgroup.mul_mem _ (Subgroup.inv_mem _ hu') hu, ?_⟩
    rw [Glue.geometricRepresentation_mul_apply, h1, ← h2, Glue.geometricRepresentation_inv_apply_apply]
  · rintro ⟨⟨y, hy⟩, htrans⟩
    obtain ⟨u, hu, huC⟩ := hE J y
    refine ⟨CoxeterSystem.geometricRepresentation cs u y, ⟨hY u hu y hy, huC⟩, ?_⟩
    rintro y₁ ⟨hy₁Y, hy₁C⟩
    obtain ⟨w, hw, hwy⟩ := htrans _ (hY u hu y hy) y₁ hy₁Y
    have hfix := hU J _ w huC hw (by rw [hwy]; exact hy₁C)
    rw [hwy] at hfix
    exact hfix

theorem domUniq_conj [Finite W] (cs : CoxeterSystem M W) {J : Set B} {y y' z z' : B →₀ ℝ} {u u' : W}
    (hu : u ∈ parabolic cs J) (hz : CoxeterSystem.geometricRepresentation cs u y = z)
    (hzJ : z ∈ closedChamberOn M J) (hu' : u' ∈ parabolic cs J)
    (hz' : CoxeterSystem.geometricRepresentation cs u' y' = z') (hz'J : z' ∈ closedChamberOn M J)
    (hP : Defs.PFDFacts cs) :
    (∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w y = y') ↔ z = z' := by
  obtain ⟨-, hU, -⟩ := hP
  constructor
  · rintro ⟨w, hw, hwy⟩
    have hg : u' * w * u⁻¹ ∈ parabolic cs J :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hu' hw) (Subgroup.inv_mem _ hu)
    have hgz : CoxeterSystem.geometricRepresentation cs (u' * w * u⁻¹) z = z' := by
      rw [← hz, ← hz', ← hwy, Glue.geometricRepresentation_mul_apply,
        Glue.geometricRepresentation_inv_apply_apply, Glue.geometricRepresentation_mul_apply]
    have hfix := hU J z (u' * w * u⁻¹) hzJ hg (by rw [hgz]; exact hz'J)
    rw [hgz] at hfix
    exact hfix.symm
  · intro hzz
    refine ⟨u'⁻¹ * u, Subgroup.mul_mem _ (Subgroup.inv_mem _ hu') hu, ?_⟩
    rw [Glue.geometricRepresentation_mul_apply, hz, hzz, ← hz', Glue.geometricRepresentation_inv_apply_apply]

theorem stab2 [Finite W] (cs : CoxeterSystem M W) (p q : B →₀ ℝ)
    (hP : Defs.PFDFacts cs) :
    ∃ v : W, CoxeterSystem.geometricRepresentation cs v p ∈ closedChamberOn M Set.univ ∧
      CoxeterSystem.geometricRepresentation cs v q ∈
        closedChamberOn M (wallIndices M (CoxeterSystem.geometricRepresentation cs v p)) ∧
      ∀ w : W, (CoxeterSystem.geometricRepresentation cs w p = p ∧ CoxeterSystem.geometricRepresentation cs w q = q ↔
        v * w * v⁻¹ ∈ parabolic cs (wallIndices M (CoxeterSystem.geometricRepresentation cs v p) ∩
          wallIndices M (CoxeterSystem.geometricRepresentation cs v q))) := by
  obtain ⟨hE, -, hS⟩ := hP
  obtain ⟨v₁, hv₁⟩ := Glue.exists_mem_closedChamber cs p
  obtain ⟨u, hu, huq⟩ :=
    hE (wallIndices M (CoxeterSystem.geometricRepresentation cs v₁ p)) (CoxeterSystem.geometricRepresentation cs v₁ q)
  have hvp : CoxeterSystem.geometricRepresentation cs (u * v₁) p = CoxeterSystem.geometricRepresentation cs v₁ p := by
    rw [Glue.geometricRepresentation_mul_apply]
    exact (Glue.fix_iff_mem_parabolic cs hv₁ u).2 hu
  have hp' : CoxeterSystem.geometricRepresentation cs (u * v₁) p ∈ closedChamberOn M Set.univ := by
    rw [hvp]
    exact hv₁
  have hq' : CoxeterSystem.geometricRepresentation cs (u * v₁) q ∈
      closedChamberOn M (wallIndices M (CoxeterSystem.geometricRepresentation cs (u * v₁) p)) := by
    rw [hvp, Glue.geometricRepresentation_mul_apply]
    exact huq
  exact ⟨u * v₁, hp', hq', stab_two_of cs hS hp' hq'⟩

theorem stabFin [Finite W] (cs : CoxeterSystem M W) (s : Finset (B →₀ ℝ))
    (hP : Defs.PFDFacts cs) :
    ∃ (v : W) (L : Set B), ∀ w : W,
      (∀ p ∈ s, CoxeterSystem.geometricRepresentation cs w p = p) ↔ v * w * v⁻¹ ∈ parabolic cs L := by
  obtain ⟨hE, -, hS⟩ := hP
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, Set.univ, fun w => ?_⟩
    rw [Glue.parabolic_univ]
    simp
  | insert p s hps ih =>
    obtain ⟨v, L, hvL⟩ := ih
    obtain ⟨u, hu, hux⟩ := hE L (CoxeterSystem.geometricRepresentation cs v p)
    refine ⟨u * v, L ∩ wallIndices M (CoxeterSystem.geometricRepresentation cs u
      (CoxeterSystem.geometricRepresentation cs v p)), fun w => ?_⟩
    rw [Finset.forall_mem_insert, hvL w, ← conj_fix_iff cs v w p,
      ← conj_fix_iff cs u (v * w * v⁻¹) (CoxeterSystem.geometricRepresentation cs v p),
      show u * v * w * (u * v)⁻¹ = u * (v * w * v⁻¹) * u⁻¹ by group]
    constructor
    · rintro ⟨hfix, hg⟩
      have hg' : u * (v * w * v⁻¹) * u⁻¹ ∈ parabolic cs L :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hg) (Subgroup.inv_mem _ hu)
      exact (hS L _ _ hux hg').1 hfix
    · intro hg'L
      have hg' : u * (v * w * v⁻¹) * u⁻¹ ∈ parabolic cs L := Glue.parabolic_mono cs Set.inter_subset_left hg'L
      refine ⟨(hS L _ _ hux hg').2 hg'L, ?_⟩
      have key : u⁻¹ * (u * (v * w * v⁻¹) * u⁻¹) * u ∈ parabolic cs L :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hg') hu
      rwa [show u⁻¹ * (u * (v * w * v⁻¹) * u⁻¹) * u = v * w * v⁻¹ by group] at key

theorem fixer_subspace [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (w : W)
    (hP : Defs.PFDFacts cs) :
    (∀ u ∈ U, CoxeterSystem.geometricRepresentation cs w u = u) ↔
      w ∈ Subgroup.closure {t : W | ∃ β ∈ roots cs, IsRootReflection cs β t ∧
        ∀ u ∈ U, CoxeterMatrix.geometricForm M β u = 0} := by
  have : Finite B := Glue.finite_index cs
  constructor
  · intro hw
    obtain ⟨S, hSU⟩ : U.FG := IsNoetherian.noetherian U
    obtain ⟨v, L, hvL⟩ := stabFin cs S hP
    have hfixS : ∀ p ∈ S, CoxeterSystem.geometricRepresentation cs w p = p := fun p hp =>
      hw p (by rw [← hSU]; exact Submodule.subset_span hp)
    have hg : v * w * v⁻¹ ∈ parabolic cs L := (hvL w).1 hfixS
    rw [show w = v⁻¹ * (v * w * v⁻¹) * v by group]
    refine conj_mem_of_mem_parabolic cs v ?_ hg
    intro l hl
    apply Subgroup.subset_closure
    have ht : v * (v⁻¹ * cs.simple l * v) * v⁻¹ ∈ parabolic cs L := by
      rw [show v * (v⁻¹ * cs.simple l * v) * v⁻¹ = cs.simple l by group]
      exact Glue.simple_mem_parabolic cs hl
    have hfixt := (hvL _).2 ht
    have horthS : ∀ p ∈ S, CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs v⁻¹ (simpleRoot l)) p = 0 := by
      intro p hp
      have h1 := hfixt p hp
      rw [show v⁻¹ * cs.simple l * v = v⁻¹ * cs.simple l * v⁻¹⁻¹ by rw [inv_inv],
        Glue.geometricRepresentation_conj_apply, sub_eq_self, smul_eq_zero] at h1
      rcases h1 with h1 | h1
      · linarith
      · exact absurd h1 (Glue.root_ne_zero cs ⟨v⁻¹, l, rfl⟩)
    refine ⟨_, ⟨v⁻¹, l, rfl⟩, ⟨v⁻¹, l, rfl, by rw [inv_inv]⟩, fun u hu => ?_⟩
    rw [← hSU] at hu
    exact LinearMap.mem_ker.1 (Submodule.span_le.2 (fun p hp => LinearMap.mem_ker.2 (horthS p hp)) hu)
  · intro hw u hu
    refine Subgroup.closure_induction (p := fun w _ => CoxeterSystem.geometricRepresentation cs w u = u)
      ?_ ?_ ?_ ?_ hw
    · rintro t ⟨β, -, ⟨x, i, hxi, rfl⟩, horth⟩
      rw [Glue.geometricRepresentation_conj_apply, hxi, horth u hu]
      simp
    · exact Glue.geometricRepresentation_one_apply cs u
    · intro x y _ _ hx hy
      rw [Glue.geometricRepresentation_mul_apply, hy, hx]
    · intro x _ hx
      have h := Glue.geometricRepresentation_inv_apply_apply cs x u
      rwa [hx] at h

end Exports

end Dom

end F25
