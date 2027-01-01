/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6pfact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6RSF

open F1 F16 P6V L84F CAMBORD P6PFACT
open scoped Classical

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a = w_J`: the factor in `W_J` of `w = w_J · ʲw`, where `ʲw = a⁻¹ w` has minimal length in the coset `W_J w`. -/
def IsPart (cs : CoxeterSystem M W) (J : Set B) (w a : W) : Prop :=
  a ∈ WJ cs J ∧ ∀ g ∈ WJ cs J, cs.length (a⁻¹ * w) ≤ cs.length (g * (a⁻¹ * w))

/-- `u` is a longest element of `W_J`. -/
def IsLong (cs : CoxeterSystem M W) (J : Set B) (u : W) : Prop := u ∈ WJ cs J ∧ ∀ g ∈ WJ cs J, cs.length g ≤ cs.length u

end Defs

def UNIT_P6RSF : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs),
      -- the word of `c'` and the word of its inverse
      (IsCoxWord (cword χ) ∧ cs.wordProd (cword χ) = χ.prod false * χ.prod true) ∧
      (IsCoxWord (bipWord χ) ∧ cs.wordProd (bipWord χ) = (χ.prod false * χ.prod true)⁻¹) ∧
      -- `c` is one of the two words, `d` is the other one; `J` is any set of nodes, `J = univ` gives `W` itself
      ∀ (c d : List B), (c = cword χ ∧ d = bipWord χ ∨ c = bipWord χ ∧ d = cword χ) → ∀ J : Set B,
        -- the longest element of `W_J`, the factor `w_J`, the largest `c|_J`-sortable element below an element of `W_J`
        (∃! u₀, IsLong cs J u₀) ∧ (∀ w, ∃! a, IsPart cs J w a) ∧ (∀ w ∈ WJ cs J, ∃! v, IsPiJ cs c J w v) ∧

        (∀ u₀ w v x, IsLong cs J u₀ → w ∈ WJ cs J → IsPiJ cs c J w v → IsPiJ cs d J (w * u₀) x →
          ∀ u ∈ WJ cs J, IsPiJ cs c J u v ↔ WeakLE cs v u ∧ WeakLE cs u (x * u₀)) ∧

        ((∀ v, IsSortable cs (restr c J) v → v ∈ WJ cs J ∧
            ∃ b : Module.Basis J ℝ (VJ J), coneJ cs c J v = {x | ∀ j, 0 ≤ b.repr x j}) ∧
          (∀ x : VJ J, ∃ v, IsSortable cs (restr c J) v ∧ x ∈ coneJ cs c J v) ∧
          (∀ v v', IsSortable cs (restr c J) v → IsSortable cs (restr c J) v' →
            (coneJ cs c J v ⊆ coneJ cs c J v' → v = v') ∧
            ∀ x ∈ coneJ cs c J v ∩ coneJ cs c J v',
              x ∈ Submodule.span NNReal {y | IsRay (coneJ cs c J v) y ∧ IsRay (coneJ cs c J v') y})) ∧

        (∀ w v a b, IsPiJ cs c Set.univ w v → IsPart cs J w a → IsPart cs J v b → IsPiJ cs c J a b) ∧

        (∀ p, IsProj M J p → ∀ w a, IsPart cs J w a → ∀ x ∈ chamber cs w, p x ∈ chamberJ cs J a) ∧
        (∀ r ∈ roots cs, r ∈ VJ J ↔ ∃ w ∈ WJ cs J, ∃ j ∈ J, r = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot j)) ∧
        ∀ w₀ u₀ w a, IsLong cs Set.univ w₀ → IsLong cs J u₀ → IsPart cs J w a → IsPart cs J (w * w₀) (a * u₀)

end P6RSF

namespace HXP6RSF

open F1 F16 P6V L84F CAMBORD HXCAMBORDAux P6PFACT HXP6PFACT P6RSF
open scoped Classical
open private extend_face cluster_labels cluster_expansion cluster_of_full_face from Library.Steps.P6dom
set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section D

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {J : Set B}
variable {χ : Bicolouring cs}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

/-! ### The parabolic factor `w_J` -/

/-- The root form of `a = w_J`. -/
def Crit (cs : CoxeterSystem M W) (J : Set B) (w a : W) : Prop :=
  a ∈ WJ cs J ∧ ∀ j ∈ J, gr cs (w⁻¹ * a) (simpleRoot j) ∈ positiveRoots cs

/-- If `g` maps the simple roots of `J` to positive roots, then it maps every positive root in `V_J` to a positive root. -/
theorem pos_map {g : W} (hg : ∀ j ∈ J, gr cs g (simpleRoot j) ∈ positiveRoots cs) {γ : V} (hγ : γ ∈ positiveRoots cs)
    (hJ : γ ∈ VJ J) : gr cs g γ ∈ positiveRoots cs := by
  refine ⟨gr_root cs _ hγ.1, fun i => ?_⟩
  rw [eq_sum_simple γ, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ J
  · exact mul_nonneg (hγ.2 k) ((hg k hk).2 i)
  · rw [VJ_zero hJ hk, zero_mul]

theorem crit_iff {w a : W} (h : Crit cs J w a) {γ : V} (hγ : γ ∈ roots cs) (hJ : γ ∈ VJ J) :
    gr cs a⁻¹ γ ∈ positiveRoots cs ↔ gr cs w⁻¹ γ ∈ positiveRoots cs := by
  have key : ∀ δ : V, δ ∈ VJ J → gr cs a⁻¹ δ ∈ positiveRoots cs → gr cs w⁻¹ δ ∈ positiveRoots cs := fun δ hδ h1 => by
    have h2 := pos_map h.2 h1 (WJ_VJ (Subgroup.inv_mem _ h.1) hδ)
    rwa [gr_mul, gr_gr_inv] at h2
  refine ⟨key γ hJ, fun h1 => ?_⟩
  by_contra h2
  have h3 := (not_pos_iff cs (gr_root cs _ hγ)).1 h2
  rw [← map_neg] at h3
  have h4 := key (-γ) (Submodule.neg_mem _ hJ) h3
  rw [map_neg] at h4
  exact not_both_pos cs h1 h4

/-- The inversions of an element of `W_J` lie in `V_J`. -/
theorem inv_VJ {a : W} (ha : a ∈ WJ cs J) {γ : V} (hγ : γ ∈ positiveRoots cs) (h : gr cs a⁻¹ γ ∉ positiveRoots cs) : γ ∈ VJ J := by
  refine mem_VJ.2 fun i hi => ?_
  by_contra h1
  refine h (pos_of_coord (i := i) (gr_root cs _ hγ.1) ?_)
  rw [WJ_coord (Subgroup.inv_mem _ ha) _ hi]
  exact lt_of_le_of_ne (hγ.2 i) (Ne.symm h1)

theorem crit_unique {w a b : W} (h : Crit cs J w a) (h' : Crit cs J w b) : a = b := by
  have key : ∀ a b, Crit cs J w a → Crit cs J w b → Inv cs a b := fun a b h h' γ hγ h1 => by
    have hJ := inv_VJ h.1 hγ h1
    rw [crit_iff h' hγ.1 hJ, ← crit_iff h hγ.1 hJ]; exact h1
  exact inv_antisymm cs (key a b h h') (key b a h' h)

theorem crit_of_part {w a : W} (h : IsPart cs J w a) : Crit cs J w a := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h1 := h.2 (cs.simple j) (simple_WJ hj)
  have h2 := (sgn cs j (a⁻¹ * w)).not.1 (not_lt.2 h1)
  rw [not_not, mul_inv_rev, inv_inv] at h2; exact h2

theorem exists_part (cs : CoxeterSystem M W) (J : Set B) (w : W) : ∃ a, IsPart cs J w a := by
  obtain ⟨g, hg, hm⟩ := Set.exists_min_image ((WJ cs J : Subgroup W) : Set W) (fun g => cs.length (g * w)) (Set.toFinite _)
    ⟨1, Subgroup.one_mem _⟩
  refine ⟨g⁻¹, Subgroup.inv_mem _ hg, fun h hh => ?_⟩
  rw [inv_inv, ← mul_assoc]
  exact hm (h * g) (Subgroup.mul_mem _ hh hg)

theorem part_iff {w a : W} : IsPart cs J w a ↔ Crit cs J w a := by
  refine ⟨crit_of_part, fun h => ?_⟩
  obtain ⟨b, hb⟩ := exists_part cs J w
  rw [crit_unique h (crit_of_part hb)]; exact hb

theorem crit_self {w : W} (hw : w ∈ WJ cs J) : Crit cs J w w :=
  ⟨hw, fun j _ => by rw [inv_mul_cancel, gr_one]; exact sr_pos cs j⟩

/-- `pr_J` maps the chamber of `w` into the chamber of `w_J`. -/
theorem proj_cham {w a : W} (h : Crit cs J w a) {p : V →ₗ[ℝ] VJ J} (hp : IsProj M J p) {x : V} (hx : x ∈ chamber cs w) :
    p x ∈ chamberJ cs J a := by
  intro j hj
  change 0 ≤ G (gr cs a (simpleRoot j)) _
  rw [proj_pair hp (WJ_VJ h.1 (sr_VJ hj))]
  have h1 := dom_pair cs (h.2 j hj) ((mem_chamber cs w x).1 hx)
  rwa [form_gr, ← gr_mul, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at h1

/-- Every root in `V_J` is a root of `W_J`. -/
theorem root_VJ {r : V} (hr : r ∈ roots cs) : r ∈ VJ J ↔ ∃ w ∈ WJ cs J, ∃ j ∈ J, r = gr cs w (simpleRoot j) := by
  constructor
  swap
  · rintro ⟨w, hw, j, hj, rfl⟩; exact WJ_VJ hw (sr_VJ hj)
  have key : ∀ r ∈ positiveRoots cs, r ∈ VJ J → ∃ w ∈ WJ cs J, ∃ j ∈ J, r = gr cs w (simpleRoot j) := by
    intro r hr hJ
    obtain ⟨g, ⟨hg, hgp⟩, hm⟩ := Set.exists_min_image {g : W | g ∈ WJ cs J ∧ gr cs g r ∈ positiveRoots cs}
      (fun g => ∑ i, gr cs g r i) (Set.toFinite _) ⟨1, Subgroup.one_mem _, by rw [gr_one]; exact hr⟩
    have hgJ := WJ_VJ hg hJ
    have h1 : ∃ j ∈ J, 0 < crd M (gr cs g r) j := by
      by_contra h
      push Not at h
      have h2 : 0 < G (gr cs g r) (gr cs g r) := F8.geometricForm_pos cs _ (F16.Glue.root_ne_zero cs hgp.1)
      have h3 := pr_crd (M := M) (gr cs g r) (gr cs g r)
      have h4 : pr (gr cs g r) (crd M (gr cs g r)) ≤ 0 := Finset.sum_nonpos fun i _ => by
        by_cases hi : i ∈ J
        · exact mul_nonpos_of_nonneg_of_nonpos (hgp.2 i) (h i hi)
        · rw [VJ_zero hgJ hi, zero_mul]
      linarith
    obtain ⟨j, hj, hpos⟩ := h1
    refine ⟨g⁻¹, Subgroup.inv_mem _ hg, j, hj, ?_⟩
    by_contra hne
    have h2 : gr cs g r ≠ simpleRoot j := fun h => hne (by rw [← h, gr_inv_gr])
    have h3 := gr_pos cs j hgp h2
    have h4 := hm (cs.simple j * g) ⟨Subgroup.mul_mem _ (simple_WJ hj) hg, by rw [gr_mul]; exact h3⟩
    have h5 : ∑ i, gr cs (cs.simple j * g) r i = ∑ i, gr cs g r i - crd M (gr cs g r) j := by
      rw [gr_mul, gr_simple]
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, sr_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
    beta_reduce at h4
    rw [h5] at h4; linarith
  intro hJ
  rcases root_cases cs hr with h | h
  · exact key r h hJ
  · obtain ⟨w, hw, j, hj, e⟩ := key (-r) h (Submodule.neg_mem _ hJ)
    refine ⟨w * cs.simple j, Subgroup.mul_mem _ hw (simple_WJ hj), j, hj, ?_⟩
    rw [gr_mul, gr_simple_self, map_neg, ← e, neg_neg]

/-! ### Longest elements -/

theorem long_simple {u : W} (h : IsLong cs J u) {j : B} (hj : j ∈ J) : -gr cs u (simpleRoot j) ∈ positiveRoots cs := by
  refine (not_pos_iff cs ⟨u, j, rfl⟩).1 fun h1 => ?_
  exact absurd ((asc_iff cs u j).2 h1) (not_lt.2 (h.2 _ (Subgroup.mul_mem _ h.1 (simple_WJ hj))))

theorem long_neg {u : W} (h : IsLong cs J u) {γ : V} (hγ : γ ∈ positiveRoots cs) (hJ : γ ∈ VJ J) :
    -gr cs u γ ∈ positiveRoots cs := by
  refine ⟨(F8.neg_mem_roots_iff cs _).2 (gr_root cs _ hγ.1), fun i => ?_⟩
  rw [eq_sum_simple γ, map_sum, Finsupp.neg_apply, Finsupp.finsetSum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_neg]
  by_cases hk : k ∈ J
  · exact mul_nonneg (hγ.2 k) ((long_simple h hk).2 i)
  · rw [VJ_zero hJ hk, zero_mul]

theorem long_inv {u : W} (h : IsLong cs J u) : IsLong cs J u⁻¹ :=
  ⟨Subgroup.inv_mem _ h.1, fun g hg => by rw [cs.length_inv]; exact h.2 g hg⟩

theorem mem_univ_VJ (x : V) : x ∈ VJ (Set.univ : Set B) := mem_VJ.2 fun _ hi => absurd trivial hi

theorem mem_univ_WJ (w : W) : w ∈ WJ cs (Set.univ : Set B) := by
  obtain ⟨l, _, rfl⟩ := cs.exists_isReduced w
  exact word_WJ l fun _ _ => trivial

theorem long_sq {w₀ : W} (h : IsLong cs Set.univ w₀) : w₀ * w₀ = 1 := by
  have key : ∀ γ ∈ positiveRoots cs, gr cs (w₀ * w₀)⁻¹ γ ∈ positiveRoots cs := fun γ hγ => by
    have h1 := long_neg (long_inv h) hγ (mem_univ_VJ γ)
    have h2 := long_neg (long_inv h) h1 (mem_univ_VJ _)
    rw [map_neg, neg_neg] at h2
    rw [mul_inv_rev, gr_mul]; exact h2
  exact inv_antisymm cs (fun γ hγ h1 => absurd (key γ hγ) h1) (inv_one cs _)

/-- Right multiplication by the longest element reverses the weak order. -/
theorem long_rev {w₀ : W} (h : IsLong cs Set.univ w₀) {x y : W} (hxy : Inv cs x y) : Inv cs (y * w₀) (x * w₀) := by
  intro γ hγ h1 h2
  rw [mul_inv_rev, gr_mul] at h1 h2
  by_cases h3 : gr cs x⁻¹ γ ∈ positiveRoots cs
  · exact not_both_pos cs h2 (long_neg (long_inv h) h3 (mem_univ_VJ _))
  · have h4 := (not_pos_iff cs (gr_root cs _ hγ.1)).1 (hxy γ hγ h3)
    have h5 := long_neg (long_inv h) h4 (mem_univ_VJ _)
    rw [map_neg, neg_neg] at h5; exact h1 h5

theorem exists_long (cs : CoxeterSystem M W) (J : Set B) : ∃ u, IsLong cs J u := by
  obtain ⟨g, hg, hm⟩ := Set.exists_max_image ((WJ cs J : Subgroup W) : Set W) cs.length (Set.toFinite _) ⟨1, Subgroup.one_mem _⟩
  exact ⟨g, hg, fun h hh => hm h hh⟩

theorem long_unique {u u' : W} (h : IsLong cs J u) (h' : IsLong cs J u') : u = u' := by
  have key : ∀ u u', IsLong cs J u → IsLong cs J u' → Inv cs u u' := fun u u' h h' γ hγ h1 h2 => by
    have h3 := long_neg (long_inv h') hγ (inv_VJ h.1 hγ h1)
    exact not_both_pos cs h2 h3
  exact inv_antisymm cs (key u u' h h') (key u' u h' h)

/-- `(w w₀)_J = w_J w₀(J)`. -/
theorem part_long {w a w₀ u : W} (h : Crit cs J w a) (h0 : IsLong cs Set.univ w₀) (hu : IsLong cs J u) :
    Crit cs J (w * w₀) (a * u) := by
  refine ⟨Subgroup.mul_mem _ h.1 hu.1, fun j hj => ?_⟩
  have h1 := pos_map h.2 (long_simple hu hj) (Submodule.neg_mem _ (WJ_VJ hu.1 (sr_VJ hj)))
  have h2 := long_neg (long_inv h0) h1 (mem_univ_VJ _)
  rw [map_neg, map_neg, neg_neg] at h2
  rw [mul_inv_rev, mul_assoc, gr_mul, ← mul_assoc, gr_mul]; exact h2

end D

end HXP6RSF

namespace HXP6RSF

open F1 F16 P6V L84F CAMBORD HXCAMBORDAux P6PFACT HXP6PFACT P6RSF
open scoped Classical
open private extend_face cluster_labels cluster_expansion cluster_of_full_face from Library.Steps.P6dom
set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section E

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {J : Set B}
variable {χ : Bicolouring cs}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

theorem restr_univ (c : List B) : restr c Set.univ = c := by unfold restr; simp

theorem weak_trans {u v w : W} (h : WeakLE cs u v) (h' : WeakLE cs v w) : WeakLE cs u w :=
  (weak_iff cs _ _).2 (inv_trans cs ((weak_iff cs _ _).1 h) ((weak_iff cs _ _).1 h'))

theorem weak_refl (w : W) : WeakLE cs w w := (weak_iff cs _ _).2 (inv_refl cs w)

/-- For `w ∈ W_J` the largest `c'|_J`-sortable element below `w` is the largest `c'`-sortable element below `w`. -/
theorem piJ_univ (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {w v : W} (hw : w ∈ WJ cs J) :
    IsPiJ cs (cword χ) J w v ↔ IsPiJ cs (cword χ) Set.univ w v := by
  have key : ∀ v, IsPiJ cs (cword χ) J w v → IsPiJ cs (cword χ) Set.univ w v := by
    intro v h
    have h1 := good_of_pi hirr χ hw h
    have hv' := sortable_up_J h.1.2.1
    obtain ⟨h2, h3⟩ := cam_J (J := J) _ (cword χ) rfl _ v rfl h.1.1
    refine pi_of_good hirr χ (mem_univ_WJ w) (by rw [restr_univ]; exact hv') fun r _ => ?_
    rw [restr_univ]
    by_cases hr : r ∈ J
    · rw [h2 r hr]; exact h1 r hr
    · refine pos_of_coord (i := r) (gr_root cs _ (cam_root χ hv' r)) ?_
      rw [WJ_coord (Subgroup.inv_mem _ hw) _ hr, h3 r ((cox_cword χ).2 r) hr r hr, ite_eq_left rfl]; norm_num
  refine ⟨key v, fun h => ?_⟩
  obtain ⟨v', h1, h2⟩ := exists_good (cs := cs) (J := J) (cox_cword χ) w
  have h3 := pi_of_good hirr χ hw h1 h2
  rw [piJ_unique h (key v' h3)]; exact h3

/-- The cluster of a fibre of `π`. -/
theorem exists_cluster (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {v : W} (hv : IsSortable cs (cword χ) v) :
    ∃ C ∈ clusters χ, ∀ w, IsPiJ cs (cword χ) Set.univ w v ↔ chamber cs w ⊆ lcone χ C := by
  obtain ⟨C, hC, hr⟩ := exists_C χ hv
  have hcone := cone_eq hirr hC hv hr
  refine ⟨C, hC, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := good_of_pi hirr χ (mem_univ_WJ w) h
    refine cham_of_pos hcone fun r => ?_
    have h2 := h1 r trivial
    rwa [restr_univ] at h2
  · refine pi_of_good hirr χ (mem_univ_WJ w) (by rw [restr_univ]; exact hv) fun r _ => ?_
    rw [restr_univ]; exact pos_of_cham hv hcone h r

theorem lin_zero {w : W} {L : V →ₗ[ℝ] ℝ} (h : ∀ x ∈ chamber cs w, L x = 0) : L = 0 := by
  obtain ⟨ω, hω⟩ := exists_wt cs
  refine LinearMap.ext fun x => ?_
  rw [weight_expand cs hω w x, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h _ (weight_mem cs hω w j), smul_zero]

theorem psi_nonneg {d x : V} (h : 0 ≤ G d x) : psi M d x = 0 := max_eq_left (by linarith)
theorem psi_nonpos {d x : V} (h : G d x ≤ 0) : psi M d x = -G d x := max_eq_right (by linarith)

/-- **No wall of `F_J` cuts the image of a cone.**  The function `Ψ_κ` of a wall root `κ` is not linear across the wall. -/
theorem no_wall (hirr : F16.IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {w₁ w₂ a₁ a₂ v₁ v₂ : W}
    (h1 : chamber cs w₁ ⊆ lcone χ C) (h2 : chamber cs w₂ ⊆ lcone χ C) (k1 : Crit cs J w₁ a₁) (k2 : Crit cs J w₂ a₂)
    (s1 : IsSortable cs (restr (cword χ) J) v₁) (s2 : IsSortable cs (restr (cword χ) J) v₂)
    (g1 : HXP6PFACT.Good cs (cword χ) J a₁ v₁) (g2 : HXP6PFACT.Good cs (cword χ) J a₂ v₂) {q q' : B} (hq : q ∈ J) (hq' : q' ∈ J) {κ : V}
    (hκ : κ ∈ positiveRoots cs) (e1 : camRoot cs (restr (cword χ) J) v₁ q = κ)
    (e2 : camRoot cs (restr (cword χ) J) v₂ q' = -κ) : False := by
  obtain ⟨p, hp⟩ := exists_proj cs J
  obtain ⟨lb₁, ρ₁, S1⟩ := exists_sys (cox_cword χ) s1
  obtain ⟨lb₂, ρ₂, S2⟩ := exists_sys (cox_cword χ) s2
  have hκJ : κ ∈ VJ J := e1 ▸ S1.cam q hq
  obtain ⟨Ψ, hΨ, _⟩ := exists_psi hirr χ hκ
  have hmem : ∀ {r}, r ∈ (restr (cword χ) J).toFinset → r ∈ J := fun h =>
    (mem_restr_cox (cox_cword χ)).1 (List.mem_toFinset.1 h)
  obtain ⟨L, hL⟩ := hΨ.1 C hC
  have hL0 : L = 0 := by
    refine lin_zero (cs := cs) (w := w₁) fun y hy => ?_
    rw [← hL y (h1 hy), psi_value hirr hκ hκJ hΨ hp s1 S1 ⟨a₁, k1.1, pi_of_good hirr χ k1.1 s1 g1, proj_cham k1 hp hy⟩]
    refine Finset.sum_eq_zero fun r hr => ?_
    have h3 := S1.orth q hq r (hmem hr)
    rw [e1] at h3
    rw [psi_nonneg (by rw [h3]; split_ifs <;> norm_num), mul_zero]
  obtain ⟨σ, hσ, hσ'⟩ := exists_rho cs
  have hy := rho_mem cs hσ w₂
  have h3 := hL _ (h2 hy)
  rw [hL0, LinearMap.zero_apply, psi_value hirr hκ hκJ hΨ hp s2 S2
    ⟨a₂, k2.1, pi_of_good hirr χ k2.1 s2 g2, proj_cham k2 hp hy⟩, Finset.sum_eq_single q'] at h3
  · have h4 := S2.orth q' hq' q' hq'
    rw [e2, ite_eq_left rfl, map_neg, LinearMap.neg_apply] at h4
    rw [e2, psi_nonpos (by linarith)] at h3
    have h5 : gr cs w₂⁻¹ (-κ) ∈ positiveRoots cs := by
      rw [← crit_iff k2 ((F8.neg_mem_roots_iff cs κ).2 hκ.1) (Submodule.neg_mem _ hκJ), ← e2]; exact g2 q' hq'
    have h6 := hσ' _ h5
    rw [← form_gr] at h6
    rw [show -G κ (ρ₂ q') = 1 / 2 by linarith] at h3
    linarith
  · intro r hr hne
    have h4 := S2.orth q' hq' r (hmem hr)
    rw [e2, ite_eq_right hne.symm, map_neg, LinearMap.neg_apply] at h4
    rw [psi_nonneg (by linarith), mul_zero]
  · intro h; exact absurd (List.mem_toFinset.2 ((mem_restr_cox (cox_cword χ)).2 hq')) h

/-- Two adjacent chambers of one Cambrian cone have projections in one cone of `F_J`. -/
theorem adj (hirr : F16.IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {w a b v₁ v₂ : W} {s : B}
    (h1 : chamber cs w ⊆ lcone χ C) (h2 : chamber cs (w * cs.simple s) ⊆ lcone χ C) (k1 : Crit cs J w a)
    (k2 : Crit cs J (w * cs.simple s) b)
    (s1 : IsSortable cs (restr (cword χ) J) v₁) (s2 : IsSortable cs (restr (cword χ) J) v₂)
    (g1 : HXP6PFACT.Good cs (cword χ) J a v₁) (g2 : HXP6PFACT.Good cs (cword χ) J b v₂) : v₁ = v₂ := by
  by_cases c1 : HXP6PFACT.Good cs (cword χ) J b v₁
  · exact piJ_unique (pi_of_good hirr χ k2.1 s1 c1) (pi_of_good hirr χ k2.1 s2 g2)
  by_cases c2 : HXP6PFACT.Good cs (cword χ) J a v₂
  · exact piJ_unique (pi_of_good hirr χ k1.1 s1 g1) (pi_of_good hirr χ k1.1 s2 c2)
  exfalso
  unfold HXP6PFACT.Good at c1 c2
  push Not at c1 c2
  obtain ⟨q, hq, c1⟩ := c1
  obtain ⟨q', hq', c2⟩ := c2
  obtain ⟨_, _, S1⟩ := exists_sys (cox_cword χ) s1
  obtain ⟨_, _, S2⟩ := exists_sys (cox_cword χ) s2
  have root : ∀ {v : W} {x : V}, gr cs v⁻¹ x ∈ positiveRoots cs → x ∈ roots cs := fun {v x} h => by
    have h := gr_root cs v h.1
    rwa [gr_gr_inv] at h
  have r1 := root (S1.pos q hq)
  have r2 := root (S2.pos q' hq')
  have hinv : ∀ x, gr cs (w * cs.simple s)⁻¹ x = gr cs (cs.simple s) (gr cs w⁻¹ x) := fun x => by
    rw [mul_inv_rev, gr_mul, cs.inv_simple]
  have a1 := (crit_iff k1 r1 (S1.cam q hq)).1 (g1 q hq)
  have b1 := (crit_iff k2 r1 (S1.cam q hq)).not.1 c1
  have b2 := (crit_iff k2 r2 (S2.cam q' hq')).1 (g2 q' hq')
  have a2 := (crit_iff k1 r2 (S2.cam q' hq')).not.1 c2
  rw [hinv] at b1 b2
  have e1 : gr cs w⁻¹ (camRoot cs (restr (cword χ) J) v₁ q) = simpleRoot s := by
    by_contra h; exact b1 (gr_pos cs s a1 h)
  have e2 : -gr cs w⁻¹ (camRoot cs (restr (cword χ) J) v₂ q') = simpleRoot s := by
    by_contra h
    have h3 := gr_pos cs s ((not_pos_iff cs (gr_root cs _ r2)).1 a2) h
    rw [map_neg] at h3
    exact not_both_pos cs b2 h3
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = gr cs w (simpleRoot s) := ⟨_, rfl⟩
  have e1' : camRoot cs (restr (cword χ) J) v₁ q = κ := by rw [hκ, ← e1, gr_gr_inv]
  have e2' : camRoot cs (restr (cword χ) J) v₂ q' = -κ := by rw [hκ, ← e2, map_neg, gr_gr_inv, neg_neg]
  rcases root_cases cs (e1' ▸ r1) with h | h
  · exact no_wall hirr hC h1 h2 k1 k2 s1 s2 g1 g2 hq hq' h e1' e2'
  · exact no_wall hirr hC h2 h1 k2 k1 s2 s1 g2 g1 hq' hq h e2' (by rw [e1', neg_neg])

/-- A step down inside an interval of the weak order. -/
theorem step_down {v w : W} (h : WeakLE cs v w) (hne : v ≠ w) :
    ∃ s, cs.length (w * cs.simple s) < cs.length w ∧ WeakLE cs v (w * cs.simple s) ∧ WeakLE cs (w * cs.simple s) w := by
  have h1 : v⁻¹ * w ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1)
  obtain ⟨s, hs⟩ := cs.exists_rightDescent_of_ne_one h1
  have hs' : cs.length (v⁻¹ * w * cs.simple s) < cs.length (v⁻¹ * w) := hs
  have h2 := cs.length_mul_simple (v⁻¹ * w) s
  have h3 := cs.length_mul_simple w s
  have h4 := cs.length_mul_le v (v⁻¹ * w * cs.simple s)
  have e : v * (v⁻¹ * w * cs.simple s) = w * cs.simple s := by group
  rw [e] at h4
  unfold WeakLE at h
  refine ⟨s, by omega, ?_, ?_⟩
  · unfold WeakLE; rw [← mul_assoc]; omega
  · unfold WeakLE
    have e2 : (w * cs.simple s)⁻¹ * w = cs.simple s := by
      rw [mul_inv_rev, cs.inv_simple, mul_assoc, inv_mul_cancel, mul_one]
    rw [e2, cs.length_simple]; omega

/-- **`pr_J` maps a Cambrian cone into one cone of `F_J`.** -/
theorem fibre (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {v b v' : W} (hv : IsSortable cs (cword χ) v)
    (hb : Crit cs J v b) (hs : IsSortable cs (restr (cword χ) J) v') :
    ∀ (n : ℕ) (w a : W), cs.length w = n → IsPiJ cs (cword χ) Set.univ w v → Crit cs J w a →
      HXP6PFACT.Good cs (cword χ) J a v' → HXP6PFACT.Good cs (cword χ) J b v' := by
  obtain ⟨C, hC, hfib⟩ := exists_cluster hirr χ hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w a hn hw ha hg
    by_cases hne : v = w
    · subst hne; rw [crit_unique hb ha]; exact hg
    obtain ⟨s, h1, h2, h3⟩ := step_down hw.1.2.2 hne
    have hw' : IsPiJ cs (cword χ) Set.univ (w * cs.simple s) v :=
      ⟨⟨hw.1.1, hw.1.2.1, h2⟩, fun u hu hu' hu'' => hw.2 u hu hu' (weak_trans hu'' h3)⟩
    obtain ⟨a', ha'⟩ := exists_part cs J (w * cs.simple s)
    have ha' := crit_of_part ha'
    obtain ⟨v₂, k1, k2⟩ := exists_good (cs := cs) (J := J) (cox_cword χ) a'
    have e := adj hirr hC ((hfib w).1 hw) ((hfib _).1 hw') ha ha' hs k1 hg k2
    subst e
    exact ih _ (hn ▸ h1) _ a' rfl hw' ha' k2

theorem S2 (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {w v a b : W} (h : IsPiJ cs (cword χ) Set.univ w v)
    (ha : Crit cs J w a) (hb : Crit cs J v b) : IsPiJ cs (cword χ) J a b := by
  have hv : IsSortable cs (cword χ) v := by have := h.1.2.1; rwa [restr_univ] at this
  obtain ⟨v', s1, g1⟩ := exists_good (cs := cs) (J := J) (cox_cword χ) a
  have g2 := fibre hirr χ hv hb s1 _ w a rfl h ha g1
  have k1 := pi_of_good hirr χ ha.1 s1 g1
  have k2 := pi_of_good hirr χ hb.1 s1 g2
  suffices h0 : v' = b by rw [← h0]; exact k1
  refine inv_antisymm cs ((weak_iff cs _ _).1 k2.1.2.2) fun γ hγ h1 => ?_
  have hγJ := inv_VJ hb.1 hγ h1
  rw [crit_iff hb hγ.1 hγJ] at h1
  -- `γ ≤ 0` on the cone of `v`
  obtain ⟨C, hC, hr⟩ := exists_C χ hv
  have hcone := cone_eq hirr hC hv hr
  have h2 := (inv_v hv hcone hγ).1 h1
  have hchv : chamber cs v ⊆ lcone χ C := cham_of_pos hcone (cam_pos χ hv)
  obtain ⟨p, hp⟩ := exists_proj cs J
  obtain ⟨lb, ρ, S⟩ := exists_sys (cox_cword χ) s1
  obtain ⟨Ψ, hΨ, _⟩ := exists_psi hirr χ hγ
  have hmem : ∀ {r}, r ∈ (restr (cword χ) J).toFinset → r ∈ J := fun h =>
    (mem_restr_cox (cox_cword χ)).1 (List.mem_toFinset.1 h)
  obtain ⟨L, hL⟩ : ∃ L : V →ₗ[ℝ] ℝ, L = -(G γ) - ∑ r ∈ (restr (cword χ) J).toFinset,
      (2 * psi M γ (ρ r)) • G (camRoot cs (restr (cword χ) J) v' r) := ⟨_, rfl⟩
  have hLap : ∀ y, L y = -(G γ y) - ∑ r ∈ (restr (cword χ) J).toFinset,
      (2 * G (camRoot cs (restr (cword χ) J) v' r) y) * psi M γ (ρ r) := fun y => by
    rw [hL, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [LinearMap.smul_apply, smul_eq_mul]; ring
  have hL0 : L = 0 := by
    refine lin_zero (cs := cs) (w := v) fun y hy => ?_
    have h3 := psi_value hirr hγ hγJ hΨ hp s1 S ⟨b, hb.1, k2, proj_cham hb hp hy⟩
    have h4 : Ψ y = -(G γ y) := by
      have h5 := psi_grad hΨ hC (t := -γ) (fun c hc => by
        rw [map_neg, LinearMap.neg_apply, psi_nonpos (h2 c hc)]) (hchv hy)
      rw [h5, map_neg, LinearMap.neg_apply]
    rw [hLap, ← h3, h4, sub_self]
  have h5 : ∀ r ∈ J, G γ (ρ r) ≤ 0 := by
    intro r hr
    have h6 := hLap (ρ r)
    rw [hL0, LinearMap.zero_apply, Finset.sum_eq_single r] at h6
    · rw [S.orth r hr r hr, ite_eq_left rfl] at h6
      have : 0 ≤ psi M γ (ρ r) := le_max_left _ _
      linarith
    · intro r' hr' hne
      rw [S.orth r' (hmem hr') r hr, ite_eq_right hne]; ring
    · intro h; exact absurd (List.mem_toFinset.2 ((mem_restr_cox (cox_cword χ)).2 hr)) h
  intro h6
  obtain ⟨σ, hσJ, hσ⟩ := exists_rhoJ cs J
  have hv'J := sortable_WJ s1
  have h7 := hσ _ h6 (WJ_VJ (Subgroup.inv_mem _ hv'J) hγJ)
  rw [← form_gr, S.expan _ (WJ_VJ hv'J hσJ), map_sum] at h7
  refine absurd h7 (not_lt.2 (Finset.sum_nonpos fun r hr => ?_))
  rw [map_smul, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ (h5 r (hmem hr))
  have h8 := hσ _ (S.pos r (hmem hr)) (WJ_VJ (Subgroup.inv_mem _ hv'J) (S.cam r (hmem hr)))
  rw [← form_gr] at h8; linarith

end E

end HXP6RSF

namespace HXP6RSF

open F1 F16 P6V L84F CAMBORD HXCAMBORDAux P6PFACT HXP6PFACT P6RSF
open scoped Classical
open private extend_face cluster_labels cluster_expansion cluster_of_full_face from Library.Steps.P6dom
set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section F

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {J : Set B}
variable {χ : Bicolouring cs}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

/-! ### The other colouring -/

/-- The colouring with the two colours exchanged. -/
def swp (χ : Bicolouring cs) : Bicolouring cs := ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (by simpa using h)⟩

theorem swp_swp (χ : Bicolouring cs) : swp (swp χ) = χ := by
  cases χ; simp [swp]

theorem cls_swp (χ : Bicolouring cs) (e : Bool) : cls (swp χ) e = cls χ (!e) := by
  unfold cls
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  change (!χ.colour i) = e ↔ _
  cases χ.colour i <;> cases e <;> simp

theorem cword_swp (χ : Bicolouring cs) : cword (swp χ) = bipWord χ := by
  unfold cword bipWord; rw [cls_swp, cls_swp]; rfl

theorem bip_swp (χ : Bicolouring cs) : bipWord (swp χ) = cword χ := by rw [← cword_swp, swp_swp]

theorem lpt_swp (χ : Bicolouring cs) (a : V) : lpt (swp χ) a = -lpt χ a := by
  refine crd_injective cs fun j => ?_
  have h : crd M (-lpt χ a) j = -crd M (lpt χ a) j := by unfold crd; rw [map_neg]; ring
  rw [h, crd_lpt, crd_lpt]
  change (if (!χ.colour j) = true then _ else _) = _
  cases χ.colour j <;> simp

theorem gamma_tau (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {C : Finset V} (h : C ∈ gammaC χ) :
    C.image (F49.tauC χ true) ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff] at h ⊢
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha; exact tau_mem χ (h.1 hx)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have h1 := (F49.BaseApi.tau_eq16 cs χ).1
    rw [← h1, ← h1]
    exact (F44.Bridge.compat_sphi cs hirr χ (h.1 hx) (h.1 hy) hxy).2 (h.2 x hx y hy hxy)

theorem gamma_swp (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) : gammaC (swp χ) = gammaC χ := by
  have key : ∀ χ : Bicolouring cs, ∀ C ∈ gammaC χ, C ∈ gammaC (swp χ) := by
    intro χ C hC
    have hCa := ((F16.CpfApi.mem_gammaC_iff χ C).1 hC).1
    have h1 := gamma_tau hirr χ hC
    have h2 := (face_cword χ ((F16.CpfApi.mem_gammaC_iff χ _).1 h1).1).2 h1
    have h3 : (C.image (F49.tauC χ true)).image (F49.tauC χ true) = C := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := C)]
      exact Finset.image_congr fun a ha => tau_tau χ (hCa ha)
    rw [h3, ← bip_swp χ] at h2
    exact (face_iff_gammaC cs (swp χ) C).1 h2
  refine Finset.ext fun C => ⟨fun h => ?_, key χ C⟩
  have := key _ C h; rwa [swp_swp] at this

theorem clusters_swp (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) : clusters (swp χ) = clusters χ := by
  unfold clusters; rw [gamma_swp hirr χ]

theorem lcone_swp (χ : Bicolouring cs) (C : Finset V) (x : V) : x ∈ lcone (swp χ) C ↔ -x ∈ lcone χ C := by
  constructor
  · rintro ⟨t, h1, rfl⟩
    exact ⟨t, h1, by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [lpt_swp, smul_neg, neg_neg]⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, h1, by
      rw [← neg_neg x, h2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [lpt_swp, smul_neg]⟩

theorem cham_long {w₀ : W} (h : IsLong cs Set.univ w₀) (w : W) (x : V) : x ∈ chamber cs (w * w₀) ↔ -x ∈ chamber cs w := by
  have key : ∀ (w : W) (x : V), x ∈ chamber cs w → -x ∈ chamber cs (w * w₀) := by
    intro w x hx
    have h1 := (mem_chamber cs w x).1 hx
    refine (mem_chamber cs _ _).2 fun j => ?_
    have h2 := dom_pair cs (long_simple h (j := j) trivial) h1
    rw [map_neg, LinearMap.neg_apply, form_gr, ← gr_mul] at h2
    rw [inv_inv] at h2
    unfold crd
    rw [form_gr, inv_inv, map_neg]; linarith
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have := key _ _ hx; rwa [mul_assoc, long_sq h, mul_one] at this
  · have := key _ _ hx; rwa [neg_neg] at this

theorem S1_univ (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {w₀ w v x : W} (h0 : IsLong cs Set.univ w₀)
    (hv : IsPiJ cs (cword χ) Set.univ w v) (hx : IsPiJ cs (bipWord χ) Set.univ (w * w₀) x) (u : W) :
    IsPiJ cs (cword χ) Set.univ u v ↔ WeakLE cs v u ∧ WeakLE cs u (x * w₀) := by
  have hvs : IsSortable cs (cword χ) v := by have := hv.1.2.1; rwa [restr_univ] at this
  obtain ⟨C, hC, hfib⟩ := exists_cluster hirr χ hvs
  have hx' := hx
  rw [← cword_swp] at hx'
  have hxs : IsSortable cs (cword (swp χ)) x := by have := hx'.1.2.1; rwa [restr_univ] at this
  obtain ⟨D, hD, hfib'⟩ := exists_cluster hirr (swp χ) hxs
  rw [clusters_swp hirr χ] at hD
  -- the chamber of `u` is in the cone of `D` exactly if `u w₀` is in the fibre of `x`
  have h1 : ∀ u, IsPiJ cs (cword (swp χ)) Set.univ (u * w₀) x ↔ chamber cs u ⊆ lcone χ D := fun u => by
    rw [hfib']
    refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · have h2 := h ((cham_long h0 u (-y)).2 (by rwa [neg_neg]))
      rwa [lcone_swp, neg_neg] at h2
    · rw [lcone_swp]; exact h ((cham_long h0 u y).1 hy)
  have hCD : C = D := cham_unique hirr hC hD ((hfib w).1 hv) ((h1 w).1 hx')
  subst hCD
  have hsq := long_sq h0
  -- the element `x w₀` is in the fibre
  have hxx : IsPiJ cs (cword (swp χ)) Set.univ (x * w₀ * w₀) x := by
    rw [mul_assoc, hsq, mul_one]
    exact ⟨⟨hx'.1.1, hx'.1.2.1, weak_refl x⟩, fun u _ _ h => h⟩
  have h2 : IsPiJ cs (cword χ) Set.univ (x * w₀) v := (hfib _).2 ((h1 _).1 hxx)
  constructor
  · intro h
    refine ⟨h.1.2.2, (weak_iff cs _ _).2 ?_⟩
    have h3 := (h1 u).2 ((hfib u).1 h)
    have h4 := long_rev h0 ((weak_iff cs _ _).1 h3.1.2.2)
    rwa [mul_assoc, hsq, mul_one] at h4
  · rintro ⟨h3, h4⟩
    exact ⟨⟨hv.1.1, hv.1.2.1, h3⟩, fun y hy hy' hy'' => h2.2 y hy hy' (weak_trans hy'' h4)⟩

theorem exists_pi (χ : Bicolouring cs) (hirr : F16.IsIrreducible M) (J : Set B) {w : W} (hw : w ∈ WJ cs J) :
    ∃ v, IsPiJ cs (cword χ) J w v := by
  obtain ⟨v, h1, h2⟩ := exists_good (cs := cs) (J := J) (cox_cword χ) w
  exact ⟨v, pi_of_good hirr χ hw h1 h2⟩

theorem WJ_mono {w : W} : w ∈ WJ cs (Set.univ : Set B) := mem_univ_WJ w

/-- For `u ∈ W_J`: `u ≤ y` if and only if `u ≤ y_J`. -/
theorem le_part {u y b : W} (hu : u ∈ WJ cs J) (hb : Crit cs J y b) : WeakLE cs u y ↔ WeakLE cs u b := by
  rw [weak_iff, weak_iff]
  constructor
  · intro h γ hγ h1
    rw [crit_iff hb hγ.1 (inv_VJ hu hγ h1)]; exact h γ hγ h1
  · intro h γ hγ h1
    rw [← crit_iff hb hγ.1 (inv_VJ hu hγ h1)]; exact h γ hγ h1

theorem S1 (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {u₀ w v x : W} (h0 : IsLong cs J u₀) (hw : w ∈ WJ cs J)
    (hv : IsPiJ cs (cword χ) J w v) (hx : IsPiJ cs (bipWord χ) J (w * u₀) x) {u : W} (hu : u ∈ WJ cs J) :
    IsPiJ cs (cword χ) J u v ↔ WeakLE cs v u ∧ WeakLE cs u (x * u₀) := by
  obtain ⟨w₀, hw₀⟩ := exists_long cs Set.univ
  obtain ⟨y, hy⟩ := exists_pi (swp χ) hirr Set.univ (mem_univ_WJ (cs := cs) (w * w₀))
  have hy' := hy
  rw [cword_swp] at hy'
  rw [piJ_univ hirr χ hu, S1_univ hirr χ hw₀ ((piJ_univ hirr χ hw).1 hv) hy' u]
  obtain ⟨b, hb⟩ := exists_part cs J y
  have hb := crit_of_part hb
  have h1 := S2 (J := J) hirr (swp χ) hy (part_long (crit_self hw) hw₀ h0) hb
  rw [cword_swp] at h1
  have h2 := piJ_unique h1 hx
  subst h2
  rw [le_part hu (part_long hb hw₀ h0)]

end F

end HXP6RSF

namespace HXP6RSF

open F1 F16 P6V L84F CAMBORD HXCAMBORDAux P6PFACT HXP6PFACT P6RSF
open scoped Classical
open private extend_face cluster_labels cluster_expansion cluster_of_full_face from Library.Steps.P6dom
set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Fan

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {J : Set B}
variable {χ : Bicolouring cs}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

/-- A cone of `F_J` is the cone of a basis of `V_J`. -/
theorem cone_basis (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {v : W} (hv : IsSortable cs (restr (cword χ) J) v) :
    ∃ b : Module.Basis J ℝ (VJ J), coneJ cs (cword χ) J v = {x | ∀ j, 0 ≤ b.repr x j} := by
  obtain ⟨lb, ρ, S⟩ := exists_sys (cox_cword χ) hv
  obtain ⟨e, he⟩ : ∃ e : J → VJ J, e = fun j => ⟨ρ j, S.mem j j.2⟩ := ⟨_, rfl⟩
  have hsum : ∀ f : B → V, ∑ r ∈ (restr (cword χ) J).toFinset, f r = ∑ j : J, f j := fun f => by
    refine (Finset.sum_subtype _ (fun r => ?_) f)
    rw [List.mem_toFinset, mem_restr_cox (cox_cword χ)]
  have hx : ∀ x : VJ J, x = ∑ j : J, (2 * G (camRoot cs (restr (cword χ) J) v j) (x : V)) • e j := fun x => by
    refine Subtype.ext ?_
    conv_lhs => rw [S.expan x x.2, hsum]
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by rw [he]; rfl
  have hli0 : LinearIndependent ℝ (fun j : J => ρ j) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 : G (camRoot cs (restr (cword χ) J) v i) (∑ j : J, g j • ρ j) = 0 := by rw [hg, map_zero]
    rw [map_sum, Finset.sum_eq_single i] at h1
    · rw [map_smul, S.orth i i.2 i i.2, ite_eq_left rfl, smul_eq_mul] at h1; linarith
    · intro j _ hne
      rw [map_smul, S.orth i i.2 j j.2, ite_eq_right fun h => hne (Subtype.ext h.symm), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hli : LinearIndependent ℝ e := by
    refine LinearIndependent.of_comp (VJ J).subtype ?_
    have h1 : (VJ J).subtype ∘ e = fun j : J => ρ j := by rw [he]; rfl
    rw [h1]; exact hli0
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range e) := fun x _ => by
    rw [hx x]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨Module.Basis.mk hli hsp, Set.ext fun x => ?_⟩
  have hrep : ∀ j, (Module.Basis.mk hli hsp).repr x j = 2 * G (camRoot cs (restr (cword χ) J) v j) (x : V) := by
    have h1 : x = ∑ j : J, (2 * G (camRoot cs (restr (cword χ) J) v j) (x : V)) • (Module.Basis.mk hli hsp) j := by
      conv_lhs => rw [hx x]
      exact Finset.sum_congr rfl fun j _ => by rw [Module.Basis.mk_apply]
    intro j
    conv_lhs => rw [h1]
    rw [Module.Basis.repr_sum_self]
  rw [mem_coneJ hirr χ hv]
  simp only [Set.mem_ofPred_eq, hrep]
  exact ⟨fun h j => mul_nonneg (by norm_num) (h j j.2), fun h r hr => by have := h ⟨r, hr⟩; beta_reduce at this; linarith⟩

/-- Different sortable elements have different cones. -/
theorem cone_unique (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {v v' : W} (hv : IsSortable cs (restr (cword χ) J) v)
    (hv' : IsSortable cs (restr (cword χ) J) v') (h : coneJ cs (cword χ) J v ⊆ coneJ cs (cword χ) J v') : v = v' := by
  obtain ⟨_, _, S⟩ := exists_sys (cox_cword χ) hv
  obtain ⟨_, _, S'⟩ := exists_sys (cox_cword χ) hv'
  have hvJ := sortable_WJ hv
  have h0 : IsPiJ cs (cword χ) J v v := ⟨⟨hvJ, hv, weak_refl v⟩, fun u _ _ h => h⟩
  refine piJ_unique h0 (pi_of_good hirr χ hvJ hv' fun r hr => ?_)
  obtain ⟨σ, hσJ, hσ⟩ := exists_rhoJ cs J
  have h1 : (⟨gr cs v σ, WJ_VJ hvJ hσJ⟩ : VJ J) ∈ coneJ cs (cword χ) J v := by
    rw [mem_coneJ hirr χ hv]
    intro q hq
    have := hσ _ (S.pos q hq) (WJ_VJ (Subgroup.inv_mem _ hvJ) (S.cam q hq))
    rw [← form_gr] at this; exact this.le
  have h2 := (mem_coneJ hirr χ hv' _).1 (h h1) r hr
  have hroot : camRoot cs (restr (cword χ) J) v' r ∈ roots cs := by
    have h := gr_root cs v' (S'.pos r hr).1
    rwa [gr_gr_inv] at h
  by_contra h3
  have h4 := hσ _ ((not_pos_iff cs (gr_root cs _ hroot)).1 h3) (Submodule.neg_mem _ (WJ_VJ (Subgroup.inv_mem _ hvJ) (S'.cam r hr)))
  rw [map_neg, LinearMap.neg_apply, ← form_gr] at h4
  change 0 ≤ G (camRoot cs (restr (cword χ) J) v' r) (gr cs v σ) at h2
  linarith

/-- The image of a ray of the cone of `v` in `V` is `0` or a ray of the cone of `v` in `V_J`. -/
theorem ray_proj (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {v : W} (hv : IsSortable cs (restr (cword χ) J) v)
    {p : V →ₗ[ℝ] VJ J} (hp : IsProj M J p) {l : V} (hl : l ∈ camRays cs (cword χ) v) :
    p l = 0 ∨ IsRay (coneJ cs (cword χ) J v) (p l) := by
  obtain ⟨lb, ρ, S⟩ := exists_sys (cox_cword χ) hv
  obtain ⟨h2, _⟩ := cam_J (J := J) _ (cword χ) rfl _ v rfl (sortable_WJ hv)
  obtain ⟨-, q, hq, hpos, hzero⟩ := hl
  have h3 : ∀ r ∈ J, G (camRoot cs (restr (cword χ) J) v r) (p l : V) = G (camRoot cs (cword χ) v r) l := fun r hr => by
    rw [proj_pair hp (S.cam r hr), h2 r hr]
  have h4 := S.expan (p l) (p l).2
  by_cases hqJ : q ∈ J
  · right
    rw [Finset.sum_eq_single q] at h4
    · have h5 := ray_rho hirr hv S hqJ
      obtain ⟨k, hk⟩ : ∃ k, k = 2 * G (camRoot cs (restr (cword χ) J) v q) (p l : V) := ⟨_, rfl⟩
      have hk0 : 0 < k := by rw [hk, h3 q hqJ]; linarith
      have h6 : p l = k • (⟨ρ q, S.mem q hqJ⟩ : VJ J) := Subtype.ext (by rw [Submodule.coe_smul, hk]; exact h4)
      rw [h6]
      refine ⟨?_, smul_ne_zero hk0.ne' h5.2.1, fun y hy z hz hyz => ?_⟩
      · have h7 := h5.1
        rw [mem_coneJ hirr χ hv] at h7 ⊢
        intro r hr
        rw [Submodule.coe_smul, map_smul, smul_eq_mul]; exact mul_nonneg hk0.le (h7 r hr)
      · have hsc : ∀ y ∈ coneJ cs (cword χ) J v, k⁻¹ • y ∈ coneJ cs (cword χ) J v := fun y hy => by
          rw [mem_coneJ hirr χ hv] at hy ⊢
          intro r hr
          rw [Submodule.coe_smul, map_smul, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hk0.le) (hy r hr)
        obtain ⟨t, ht, h8⟩ := h5.2.2 _ (hsc y hy) _ (hsc z hz) (by rw [← smul_add, hyz, smul_smul, inv_mul_cancel₀ hk0.ne', one_smul])
        refine ⟨t, ht, ?_⟩
        rw [smul_comm, ← h8, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
    · intro r hr hne
      have hr' := (mem_restr_cox (cox_cword χ)).1 (List.mem_toFinset.1 hr)
      rw [h3 r hr', hzero r ((cox_cword χ).2 r) hne, mul_zero, zero_smul]
    · intro h; exact absurd (List.mem_toFinset.2 ((mem_restr_cox (cox_cword χ)).2 hqJ)) h
  · left
    refine Subtype.ext ?_
    rw [h4]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr' := (mem_restr_cox (cox_cword χ)).1 (List.mem_toFinset.1 hr)
    rw [h3 r hr', hzero r ((cox_cword χ).2 r) (fun h => hqJ (h ▸ hr')), mul_zero, zero_smul]

/-- Two cones of `F_J` meet in the cone of their common rays. -/
theorem cone_inter (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {v v' : W} (hv : IsSortable cs (restr (cword χ) J) v)
    (hv' : IsSortable cs (restr (cword χ) J) v') {x : VJ J} (h1 : x ∈ coneJ cs (cword χ) J v) (h2 : x ∈ coneJ cs (cword χ) J v') :
    x ∈ Submodule.span NNReal {y | IsRay (coneJ cs (cword χ) J v) y ∧ IsRay (coneJ cs (cword χ) J v') y} := by
  obtain ⟨p, hp⟩ := exists_proj cs J
  obtain ⟨ω, hω⟩ := exists_wt cs
  obtain ⟨z, hz⟩ : ∃ z : V, z = ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), ω i := ⟨_, rfl⟩
  have hform : ∀ y : V, 2 * G y z = ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), y i := by
    intro y
    have h : ∀ i, 2 * G y (ω i) = y i := fun i => by
      have h3 := pr_crd (M := M) y (ω i)
      unfold pr at h3
      rw [← h3]
      simp only [hω i _, mul_ite, mul_one, mul_zero]; simp
    rw [hz, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h i
  have hz0 : p z = 0 := by
    refine Subtype.ext ?_
    refine G_def cs ?_
    rw [proj_pair hp (p z).2]
    have := hform (p z : V)
    rw [Finset.sum_eq_zero fun i hi => VJ_zero (p z).2 (Finset.mem_filter.1 hi).2] at this; linarith
  -- the point `x + N z` lies in the cone of `v` in `V` for large `N`
  have hbig : ∀ v, IsSortable cs (restr (cword χ) J) v → x ∈ coneJ cs (cword χ) J v →
      ∀ᶠ N : ℝ in Filter.atTop, (x : V) + N • z ∈ camCone cs (cword χ) v := by
    intro v hv hx
    obtain ⟨k1, k2⟩ := cam_J (J := J) _ (cword χ) rfl _ v rfl (sortable_WJ hv)
    obtain ⟨_, _, S⟩ := exists_sys (cox_cword χ) hv
    have h3 : ∀ᶠ N : ℝ in Filter.atTop, ∀ r, 0 ≤ G (camRoot cs (cword χ) v r) ((x : V) + N • z) := by
      refine Filter.eventually_all.2 fun r => ?_
      by_cases hr : r ∈ J
      · refine Filter.Eventually.of_forall fun N => ?_
        have h4 := hform (camRoot cs (cword χ) v r)
        rw [Finset.sum_eq_zero fun i hi => by rw [k1 r hr]; exact VJ_zero (S.cam r hr) (Finset.mem_filter.1 hi).2] at h4
        have h5 := (mem_coneJ hirr χ hv x).1 hx r hr
        rw [map_add, map_smul, show G (camRoot cs (cword χ) v r) z = 0 by linarith, smul_zero, add_zero, k1 r hr]; exact h5
      · have h4 := hform (camRoot cs (cword χ) v r)
        rw [Finset.sum_congr rfl fun i hi => k2 r ((cox_cword χ).2 r) hr i (Finset.mem_filter.1 hi).2] at h4
        rw [Finset.sum_ite_eq'] at h4
        have h6 : r ∈ Finset.univ.filter (fun i => i ∉ J) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩
        rw [ite_eq_left h6] at h4
        refine (Filter.eventually_ge_atTop (-2 * G (camRoot cs (cword χ) v r) (x : V))).mono fun N hN => ?_
        rw [map_add, map_smul, smul_eq_mul, show G (camRoot cs (cword χ) v r) z = 1 / 2 by linarith]; linarith
    exact h3.mono fun N h r _ => h r
  obtain ⟨N, hN, hN'⟩ := ((hbig v hv h1).and (hbig v' hv' h2)).exists
  obtain ⟨C, hC, hr⟩ := exists_C χ (sortable_up_J hv)
  obtain ⟨D, hD, hr'⟩ := exists_C χ (sortable_up_J hv')
  rw [← cone_eq hirr hC (sortable_up_J hv) hr] at hN
  rw [← cone_eq hirr hD (sortable_up_J hv') hr'] at hN'
  obtain ⟨t, ht, e⟩ := hN
  rw [e] at hN'
  have h3 := common hirr hC hD ht hN'
  have h4 : x = ∑ a ∈ C, t a • p (lpt χ a) := by
    have h5 := congrArg p e
    rw [map_add, map_smul, hz0, smul_zero, add_zero, proj_self cs hp x, map_sum] at h5
    rw [h5]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  rw [h4]
  refine Submodule.sum_mem _ fun a ha => ?_
  by_cases haD : a ∈ D
  · have h5 : t a • p (lpt χ a) = (⟨t a, ht a ha⟩ : NNReal) • p (lpt χ a) := rfl
    rw [h5]
    refine Submodule.smul_mem _ _ ?_
    rcases ray_proj hirr χ hv hp (hr a ha) with h | h
    · rw [h]; exact Submodule.zero_mem _
    rcases ray_proj hirr χ hv' hp (hr' a haD) with h' | h'
    · rw [h']; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨h, h'⟩
  · rw [h3 a ha haD, zero_smul]; exact Submodule.zero_mem _

theorem main : UNIT_P6RSF := by
  intro B W _ M _ _ cs hirr χ
  have hp : ∀ e, (swp χ).prod e = χ.prod (!e) := fun e => by
    unfold Bicolouring.prod
    refine Finset.noncommProd_congr (Finset.filter_congr fun i _ => ?_) (fun _ _ => rfl) _
    change (!χ.colour i) = e ↔ _
    cases χ.colour i <;> cases e <;> simp
  have hc := (unitProof_CAMBORD B W M cs hirr χ).1
  have hc' := (unitProof_CAMBORD B W M cs hirr (swp χ)).1
  rw [cword_swp, hp, hp] at hc'
  have hsq : ∀ e, χ.prod e * χ.prod e = 1 := fun e => by
    exact F44.Bridge.prod_mul_self cs χ e
  refine ⟨hc, ⟨hc'.1, ?_⟩, ?_⟩
  · rw [hc'.2]
    refine eq_inv_of_mul_eq_one_left ?_
    change χ.prod true * χ.prod false * _ = 1
    rw [mul_assoc, ← mul_assoc (χ.prod false), hsq, one_mul, hsq]
  have key : ∀ (χ : Bicolouring cs) (J : Set B),
      (∃! u₀, IsLong cs J u₀) ∧ (∀ w, ∃! a, IsPart cs J w a) ∧ (∀ w ∈ WJ cs J, ∃! v, IsPiJ cs (cword χ) J w v) ∧
        (∀ u₀ w v x, IsLong cs J u₀ → w ∈ WJ cs J → IsPiJ cs (cword χ) J w v → IsPiJ cs (bipWord χ) J (w * u₀) x →
          ∀ u ∈ WJ cs J, IsPiJ cs (cword χ) J u v ↔ WeakLE cs v u ∧ WeakLE cs u (x * u₀)) ∧
        ((∀ v, IsSortable cs (restr (cword χ) J) v → v ∈ WJ cs J ∧
            ∃ b : Module.Basis J ℝ (VJ J), coneJ cs (cword χ) J v = {x | ∀ j, 0 ≤ b.repr x j}) ∧
          (∀ x : VJ J, ∃ v, IsSortable cs (restr (cword χ) J) v ∧ x ∈ coneJ cs (cword χ) J v) ∧
          (∀ v v', IsSortable cs (restr (cword χ) J) v → IsSortable cs (restr (cword χ) J) v' →
            (coneJ cs (cword χ) J v ⊆ coneJ cs (cword χ) J v' → v = v') ∧
            ∀ x ∈ coneJ cs (cword χ) J v ∩ coneJ cs (cword χ) J v',
              x ∈ Submodule.span NNReal {y | IsRay (coneJ cs (cword χ) J v) y ∧ IsRay (coneJ cs (cword χ) J v') y})) ∧
        (∀ w v a b, IsPiJ cs (cword χ) Set.univ w v → IsPart cs J w a → IsPart cs J v b → IsPiJ cs (cword χ) J a b) ∧
        (∀ p, IsProj M J p → ∀ w a, IsPart cs J w a → ∀ x ∈ chamber cs w, p x ∈ chamberJ cs J a) ∧
        (∀ r ∈ roots cs, r ∈ VJ J ↔ ∃ w ∈ WJ cs J, ∃ j ∈ J, r = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot j)) ∧
        ∀ w₀ u₀ w a, IsLong cs Set.univ w₀ → IsLong cs J u₀ → IsPart cs J w a → IsPart cs J (w * w₀) (a * u₀) := by
    intro χ J
    refine ⟨?_, fun w => ?_, fun w hw => ?_, fun u₀ w v x h0 hw hv hx u hu => S1 hirr χ h0 hw hv hx hu,
      ⟨fun v hv => ⟨sortable_WJ hv, cone_basis hirr χ hv⟩, coverJ hirr χ,
        fun v v' hv hv' => ⟨cone_unique hirr χ hv hv', fun x hx => cone_inter hirr χ hv hv' hx.1 hx.2⟩⟩,
      fun w v a b h ha hb => S2 hirr χ h (part_iff.1 ha) (part_iff.1 hb),
      fun p hp w a ha x hx => proj_cham (part_iff.1 ha) hp hx, fun r hr => root_VJ hr,
      fun w₀ u₀ w a h0 hu ha => part_iff.2 (part_long (part_iff.1 ha) h0 hu)⟩
    · obtain ⟨u, hu⟩ := exists_long cs J
      exact ⟨u, hu, fun u' hu' => long_unique hu' hu⟩
    · obtain ⟨a, ha⟩ := exists_part cs J w
      exact ⟨a, ha, fun b hb => crit_unique (part_iff.1 hb) (part_iff.1 ha)⟩
    · obtain ⟨v, hv⟩ := exists_pi χ hirr J hw
      exact ⟨v, hv, fun v' hv' => piJ_unique hv' hv⟩
  rintro c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) J
  · exact key χ J
  · have h := key (swp χ) J
    rw [cword_swp, bip_swp] at h; exact h

end Fan

end HXP6RSF

theorem P6RSF.unitProof_P6RSF : P6RSF.UNIT_P6RSF := HXP6RSF.main
