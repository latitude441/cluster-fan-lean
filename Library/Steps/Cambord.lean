/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L84cpfc
public import Library.Steps.P6lkgen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAMBORD

open F1 F16 P6V L84F
open scoped Classical

/-- The right weak order: `u ≤ w` iff `ℓ(u) + ℓ(u⁻¹ w) = ℓ(w)`, that is, a reduced word of `u` is a prefix of a reduced
word of `w`. -/
def WeakLE {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u w : W) : Prop :=
  cs.length u + cs.length (u⁻¹ * w) = cs.length w

section DefsB

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The Coxeter word of `c' = c_w c_b`: the white letters, then the black letters (`false` is white, `true` is black). -/
noncomputable def cword (χ : Bicolouring cs) : List B := L84F.cls χ false ++ L84F.cls χ true

/-- The closed cone spanned by the vectors `l_a`, `a ∈ C`. -/
def lcone (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {x | ∃ t : (B →₀ ℝ) → ℝ, (∀ a ∈ C, 0 ≤ t a) ∧ x = ∑ a ∈ C, t a • P6V.lpt χ a}

/-- The `c`-Cambrian cone of the `c`-sortable element `v` (Reading-Speyer): the points that pair nonnegatively with every
root `C_c^r(v)`. -/
def camCone (cs : CoxeterSystem M W) (c : List B) (v : W) : Set (B →₀ ℝ) :=
  {x | ∀ r ∈ c, 0 ≤ F16.CoxeterMatrix.geometricForm M (L84F.camRoot cs c v r) x}

end DefsB

section DefsC

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- An arrow `C → C'` of Section 8: `C` and `C'` are clusters with a common wall, `r` is the positive root of the wall, and
`(r, l_x) > 0` for the label `x` of `C` that is not in `C'`. -/
def Arrow (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : Prop :=
  C ∈ clusters χ ∧ C' ∈ clusters χ ∧ P6LF.flipLT χ C C'

/-- The order of Section 8: `C ≤ C'` iff `C = C'` or there is a chain of arrows from `C` to `C'`. -/
def ClusterLE (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : Prop := Relation.ReflTransGen (Arrow χ) C C'

/-- `C'` is an upper cover of `C` in the order of Section 8. -/
def Covers (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : Prop :=
  ClusterLE χ C C' ∧ C ≠ C' ∧ ∀ D ∈ clusters χ, ClusterLE χ C D → ClusterLE χ D C' → D = C ∨ D = C'

omit [Fintype B] [Finite W] in
/-- The closed chamber `w Δ`: the points `x` with `(w α_i, x) ≥ 0` for every node `i`. -/
def chamber (cs : CoxeterSystem M W) (w : W) : Set (B →₀ ℝ) :=
  {x | ∀ i : B, 0 ≤ F16.CoxeterMatrix.geometricForm M
    (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) x}

end DefsC

/--  For every finite irreducible Coxeter system and either colouring there is a map `v` from the clusters to `W`
with the properties (1) to (8). -/
def UNIT_CAMBORD : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ χ : Bicolouring cs,
      -- (0) `cword χ` is a Coxeter word, and its product is `c' = c_w c_b`
      (IsCoxWord (cword χ) ∧ cs.wordProd (cword χ) = χ.prod false * χ.prod true) ∧
      ∃ v : Finset (B →₀ ℝ) → W,
        -- (1) the cone of a cluster `C` is the `c'`-Cambrian cone of the `c'`-sortable element `v C`, and of no other one
        (∀ C ∈ clusters χ, ∀ u : W, (IsSortable cs (cword χ) u ∧ lcone χ C = camCone cs (cword χ) u) ↔ u = v C) ∧
        -- (2) every `c'`-sortable element is `v C` for exactly one cluster `C`
        (∀ u : W, IsSortable cs (cword χ) u → ∃! C, C ∈ clusters χ ∧ v C = u) ∧
        -- (3) the order of the clusters is the weak order on the `c'`-sortable elements
        (∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ClusterLE χ C C' ↔ WeakLE cs (v C) (v C')) ∧
        -- (4) every chamber lies in the cone of exactly one cluster; for the chambers `w` in the cone of `C`, the element `v C` is
        -- the least of these `w`, and it is the greatest `c'`-sortable element below each of them
        (∀ w : W, ∃! C, C ∈ clusters χ ∧ chamber cs w ⊆ lcone χ C) ∧
        (∀ C ∈ clusters χ, chamber cs (v C) ⊆ lcone χ C ∧ ∀ w, chamber cs w ⊆ lcone χ C →
          WeakLE cs (v C) w ∧ ∀ u, IsSortable cs (cword χ) u → WeakLE cs u w → WeakLE cs u (v C)) ∧
        -- (5) so the order of the clusters is the quotient of the weak order by these classes
        (∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ClusterLE χ C C' ↔
          ∃ w w', chamber cs w ⊆ lcone χ C ∧ chamber cs w' ⊆ lcone χ C' ∧ WeakLE cs w w') ∧
        -- (6) it is a lattice: a least upper bound and a greatest lower bound of two clusters exist
        (∀ C ∈ clusters χ, ∀ C' ∈ clusters χ,
          (∃ J ∈ clusters χ, ClusterLE χ C J ∧ ClusterLE χ C' J ∧
            ∀ E ∈ clusters χ, ClusterLE χ C E → ClusterLE χ C' E → ClusterLE χ J E) ∧
          (∃ J ∈ clusters χ, ClusterLE χ J C ∧ ClusterLE χ J C' ∧
            ∀ E ∈ clusters χ, ClusterLE χ E C → ClusterLE χ E C' → ClusterLE χ E J)) ∧
        -- (7) the covering pairs are the arrows, and the pairs of adjacent cones
        (∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, (Covers χ C C' ↔ P6LF.flipLT χ C C') ∧
          ((C ∩ C').card + 1 = C.card ↔ (Covers χ C C' ∨ Covers χ C' C))) ∧
        -- (8) `Ω(C₀)` holds the labels whose flips lead to the upper covers of `C₀`
        (∀ C₀ ∈ clusters χ, ∀ k, k ∈ P6DOM.Kset χ C₀ ↔ ∃ C' ∈ clusters χ, Covers χ C₀ C' ∧ C₀ \ C' = {k})

end CAMBORD

namespace HXCAMBORDAux

open F1 F16 L84F CAMBORD
open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

/-! ### Part 1: the weak order and inversion sets -/

/-- Every inversion of `u` is an inversion of `w`. -/
def Inv (cs : CoxeterSystem M W) (u w : W) : Prop :=
  ∀ γ ∈ positiveRoots cs, gr cs u⁻¹ γ ∉ positiveRoots cs → gr cs w⁻¹ γ ∉ positiveRoots cs

theorem gr_root (cs : CoxeterSystem M W) (w : W) {x : B →₀ ℝ} (h : x ∈ roots cs) : gr cs w x ∈ roots cs := by
  obtain ⟨u, s, rfl⟩ := h
  exact ⟨w * u, s, (gr_mul cs w u _)⟩

theorem root_cases (cs : CoxeterSystem M W) {x : B →₀ ℝ} (h : x ∈ roots cs) :
    x ∈ positiveRoots cs ∨ -x ∈ positiveRoots cs := by
  rcases (F8.root_nonneg_or_nonpos cs x h).1 with h1 | h1
  · exact Or.inl ⟨h, h1⟩
  · refine Or.inr ⟨(F8.neg_mem_roots_iff cs x).2 h, fun i => ?_⟩
    have := h1 i
    rw [Finsupp.neg_apply]; linarith

theorem not_pos_iff (cs : CoxeterSystem M W) {x : B →₀ ℝ} (h : x ∈ roots cs) :
    x ∉ positiveRoots cs ↔ -x ∈ positiveRoots cs := by
  constructor
  · intro h1; exact (root_cases cs h).resolve_left h1
  · intro h1 h2
    refine F16.Glue.root_ne_zero cs h (Finsupp.ext fun i => le_antisymm ?_ (h2.2 i))
    have := h1.2 i; rw [Finsupp.neg_apply] at this; simpa using this

theorem asc_iff (cs : CoxeterSystem M W) (w : W) (s : B) :
    cs.length w < cs.length (w * cs.simple s) ↔ gr cs w (simpleRoot s) ∈ positiveRoots cs := by
  have h := sgn cs s w⁻¹
  rw [inv_inv] at h
  have e : cs.length (cs.simple s * w⁻¹) = cs.length (w * cs.simple s) := by
    rw [← cs.length_inv (w * cs.simple s), mul_inv_rev, cs.inv_simple]
  rw [e, cs.length_inv] at h
  have h2 := cs.length_mul_simple_ne w s
  constructor
  · intro h1; by_contra h3; have := h.2 h3; omega
  · intro h1; by_contra h3
    exact h.1 (lt_of_le_of_ne (not_lt.1 h3) h2) h1

theorem inv_step (cs : CoxeterSystem M W) {w u : W} {s : B} (hs : gr cs w (simpleRoot s) ∈ positiveRoots cs) :
    Inv cs (w * cs.simple s) u ↔ Inv cs w u ∧ gr cs u⁻¹ (gr cs w (simpleRoot s)) ∉ positiveRoots cs := by
  have e : ∀ γ, gr cs (w * cs.simple s)⁻¹ γ = gr cs (cs.simple s) (gr cs w⁻¹ γ) := fun γ => by
    rw [mul_inv_rev, cs.inv_simple, gr_mul]
  constructor
  · intro h
    refine ⟨fun γ hγ h1 => h γ hγ ?_, h _ hs ?_⟩
    · rw [e, not_pos_iff cs (gr_root cs _ (gr_root cs _ hγ.1)), ← map_neg]
      refine gr_pos cs s ((not_pos_iff cs (gr_root cs _ hγ.1)).1 h1) fun h2 => ?_
      have h3 : γ = -gr cs w (simpleRoot s) := by
        rw [← h2, map_neg, gr_gr_inv, neg_neg]
      rw [h3] at hγ
      exact not_both_pos cs hs hγ
    · rw [e, gr_inv_gr, gr_simple_self]
      exact fun h1 => not_both_pos cs (sr_pos cs s) h1
  · rintro ⟨h1, h2⟩ γ hγ h3
    by_cases h4 : gr cs w⁻¹ γ ∈ positiveRoots cs
    · have h5 : gr cs w⁻¹ γ = simpleRoot s := by
        by_contra hne; rw [e] at h3; exact h3 (gr_pos cs s h4 hne)
      have h6 : γ = gr cs w (simpleRoot s) := by rw [← h5, gr_gr_inv]
      rw [h6]; exact h2
    · exact h1 γ hγ h4

theorem inv_refl (cs : CoxeterSystem M W) (u : W) : Inv cs u u := fun _ _ h => h

theorem inv_trans (cs : CoxeterSystem M W) {u v w : W} (h : Inv cs u v) (h' : Inv cs v w) : Inv cs u w :=
  fun γ hγ h1 => h' γ hγ (h γ hγ h1)

theorem inv_one (cs : CoxeterSystem M W) (u : W) : Inv cs 1 u := fun γ hγ h => by
  rw [_root_.inv_one, gr_one] at h; exact absurd hγ h

/-- Induction along a chain of simple steps from `u` up to `w`. -/
theorem weak_ind (cs : CoxeterSystem M W) (P : W → W → Prop) (hr : ∀ w, P w w)
    (hstep : ∀ u s w, gr cs u (simpleRoot s) ∈ positiveRoots cs → Inv cs (u * cs.simple s) w →
      cs.length (cs.simple s * (u⁻¹ * w)) < cs.length (u⁻¹ * w) → P (u * cs.simple s) w → P u w) :
    ∀ u w, Inv cs u w → P u w := by
  have key : ∀ (n : ℕ) (u w : W), cs.length (u⁻¹ * w) = n → Inv cs u w → P u w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u w hn h
      by_cases h1 : u⁻¹ * w = 1
      · have : u = w := inv_mul_eq_one.1 h1
        rw [this]; exact hr w
      · obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one h1
        have hs' : cs.length (cs.simple s * (u⁻¹ * w)) < cs.length (u⁻¹ * w) := hs
        have h2 := (sgn cs s (u⁻¹ * w)).1 hs'
        rw [mul_inv_rev, inv_inv, gr_mul] at h2
        have hroot : gr cs u (simpleRoot s) ∈ roots cs := gr_root cs u (sr_pos cs s).1
        have h3 : gr cs u (simpleRoot s) ∈ positiveRoots cs := by
          by_contra h4
          have h5 := (not_pos_iff cs hroot).1 h4
          have h6 := h _ h5 (by
            rw [map_neg, gr_inv_gr]; exact fun h => not_both_pos cs (sr_pos cs s) h)
          rw [map_neg, not_pos_iff cs (by rw [← map_neg]; exact gr_root cs _ h5.1), neg_neg] at h6
          exact h2 h6
        have h7 := (inv_step cs (u := w) h3).2 ⟨h, h2⟩
        refine hstep u s w h3 h7 hs' (ih _ (by rw [← hn]; exact hs') _ _ ?_ h7)
        rw [mul_inv_rev, cs.inv_simple, mul_assoc]
  exact fun u w h => key _ u w rfl h

theorem weak_of_inv (cs : CoxeterSystem M W) : ∀ u w, Inv cs u w → WeakLE cs u w := by
  refine weak_ind cs (WeakLE cs) (fun w => by simp [WeakLE]) fun u s w h1 _ h3 h4 => ?_
  unfold WeakLE at h4 ⊢
  have h5 := (asc_iff cs u s).2 h1
  have h6 := cs.length_mul_simple u s
  have h7 := cs.length_simple_mul (u⁻¹ * w) s
  have h8 : (u * cs.simple s)⁻¹ * w = cs.simple s * (u⁻¹ * w) := by
    rw [mul_inv_rev, cs.inv_simple, mul_assoc]
  rw [h8] at h4; omega

theorem inv_of_weak (cs : CoxeterSystem M W) : ∀ u w, WeakLE cs u w → Inv cs u w := by
  have key : ∀ (n : ℕ) (x u : W), cs.length x = n → cs.length u + cs.length x = cs.length (u * x) →
      Inv cs u (u * x) := by
    intro n
    induction n with
    | zero => intro x u h _; rw [cs.length_eq_zero_iff.1 h, mul_one]; exact inv_refl cs u
    | succ n ih =>
      intro x u h h1
      have hx : x ≠ 1 := fun e => by rw [e, cs.length_one] at h; omega
      obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hx
      have hs' : cs.length (cs.simple s * x) < cs.length x := hs
      have h2 := cs.length_simple_mul x s
      have e : u * x = u * cs.simple s * (cs.simple s * x) := by
        rw [mul_assoc, cs.simple_mul_simple_cancel_left]
      have h3 := cs.length_mul_le (u * cs.simple s) (cs.simple s * x)
      have h4 := cs.length_mul_simple u s
      rw [← e] at h3
      have h5 := ih (cs.simple s * x) (u * cs.simple s) (by omega) (by rw [← e]; omega)
      rw [← e] at h5
      exact ((inv_step cs ((asc_iff cs u s).1 (by omega))).1 h5).1
  intro u w h
  have := key _ (u⁻¹ * w) u rfl (by rw [mul_inv_cancel_left]; exact h)
  rwa [mul_inv_cancel_left] at this

theorem weak_iff (cs : CoxeterSystem M W) (u w : W) : WeakLE cs u w ↔ Inv cs u w :=
  ⟨inv_of_weak cs u w, weak_of_inv cs u w⟩

theorem inv_antisymm (cs : CoxeterSystem M W) {u w : W} (h : Inv cs u w) (h' : Inv cs w u) : u = w := by
  have h1 := weak_of_inv cs u w h
  have h2 := weak_of_inv cs w u h'
  unfold WeakLE at h1 h2
  exact inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))

/-! ### Part 2: joins in the weak order of a finite group -/

theorem closure_apply (cs : CoxeterSystem M W) {s t : B} {d : W}
    (hd : d ∈ Subgroup.closure ({cs.simple s, cs.simple t} : Set W)) (x : B →₀ ℝ) {i : B} (hs : i ≠ s) (ht : i ≠ t) :
    gr cs d x i = x i := by
  induction hd using Subgroup.closure_induction generalizing x with
  | mem d h =>
    rcases h with rfl | h
    · rw [gr_simple_apply, ite_eq_right hs]
    · rw [Set.mem_singleton_iff] at h; subst h; rw [gr_simple_apply, ite_eq_right ht]
  | one => rw [gr_one]
  | mul a b _ _ ha hb => rw [gr_mul, ha, hb]
  | inv a _ ha =>
    have := ha (gr cs a⁻¹ x)
    rw [gr_gr_inv] at this; exact this.symm

/-- A root whose support lies in `{s, t}`. -/
theorem two_support {x : B →₀ ℝ} {s t : B} (hst : s ≠ t) (h : ∀ i, i ≠ s → i ≠ t → x i = 0) :
    x = x s • simpleRoot s + x t • simpleRoot t := by
  ext i
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, sr_apply, sr_apply]
  by_cases h1 : i = s
  · subst h1; simp [hst]
  · by_cases h2 : i = t
    · subst h2; simp [h1]
    · simp [h1, h2, h i h1 h2]

/-- Two different covers `x s`, `x t` of `x` have a least upper bound. -/
theorem join_step [Finite W] (cs : CoxeterSystem M W) {x : W} {s t : B} (hst : s ≠ t)
    (hs : gr cs x (simpleRoot s) ∈ positiveRoots cs) (ht : gr cs x (simpleRoot t) ∈ positiveRoots cs) :
    ∃ j, Inv cs (x * cs.simple s) j ∧ Inv cs (x * cs.simple t) j ∧
      ∀ u, Inv cs (x * cs.simple s) u → Inv cs (x * cs.simple t) u → Inv cs j u := by
  obtain ⟨H, hH⟩ : ∃ H, H = Subgroup.closure ({cs.simple s, cs.simple t} : Set W) := ⟨_, rfl⟩
  have hsH : cs.simple s ∈ H := by rw [hH]; exact Subgroup.subset_closure (by simp)
  have htH : cs.simple t ∈ H := by rw [hH]; exact Subgroup.subset_closure (by simp)
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image (H : Set W) cs.length (Set.toFinite _) ⟨1, H.one_mem⟩
  have hdinv : d⁻¹ ∈ Subgroup.closure ({cs.simple s, cs.simple t} : Set W) := by rw [← hH]; exact H.inv_mem hd
  have hdown : ∀ k, cs.simple k ∈ H → gr cs d⁻¹ (simpleRoot k) ∉ positiveRoots cs := fun k hk => by
    rw [← sgn]
    exact lt_of_le_of_ne (hmax _ (H.mul_mem hk hd)) (cs.length_simple_mul_ne d k)
  have hds := hdown s hsH
  have hdt := hdown t htH
  have e : ∀ γ, gr cs (x * d)⁻¹ γ = gr cs d⁻¹ (gr cs x⁻¹ γ) := fun γ => by rw [mul_inv_rev, gr_mul]
  -- a positive root that `d⁻¹` makes negative has support in `{s, t}`
  have hsupp : ∀ β ∈ positiveRoots cs, gr cs d⁻¹ β ∉ positiveRoots cs → ∀ i, i ≠ s → i ≠ t → β i = 0 := by
    intro β hβ h i h1 h2
    have h3 := ((not_pos_iff cs (gr_root cs _ hβ.1)).1 h).2 i
    rw [Finsupp.neg_apply, closure_apply cs hdinv β h1 h2] at h3
    exact le_antisymm (by linarith) (hβ.2 i)
  have hx : Inv cs x (x * d) := by
    intro γ hγ h1 h2
    rw [e] at h2
    have h3 := (not_pos_iff cs (gr_root cs x⁻¹ hγ.1)).1 h1
    have h4 := hsupp _ h3 (by rw [map_neg, not_pos_iff cs (by rw [← map_neg]; exact gr_root cs _ h3.1), neg_neg]; exact h2)
    have h5 := two_support hst h4
    have h6 : gr cs x (-gr cs x⁻¹ γ) = -γ := by rw [map_neg, gr_gr_inv]
    refine not_both_pos cs hγ ⟨(F8.neg_mem_roots_iff cs γ).2 hγ.1, fun i => ?_⟩
    rw [← h6, h5, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
    exact add_nonneg (mul_nonneg (h3.2 s) (hs.2 i)) (mul_nonneg (h3.2 t) (ht.2 i))
  refine ⟨x * d, (inv_step cs hs).2 ⟨hx, ?_⟩, (inv_step cs ht).2 ⟨hx, ?_⟩, fun u hu hu' γ hγ h1 => ?_⟩
  · rw [e, gr_inv_gr]; exact hds
  · rw [e, gr_inv_gr]; exact hdt
  · obtain ⟨h2, h3⟩ := (inv_step cs hs).1 hu
    obtain ⟨_, h4⟩ := (inv_step cs ht).1 hu'
    by_cases h5 : gr cs x⁻¹ γ ∈ positiveRoots cs
    · rw [e] at h1
      have h6 := two_support hst (hsupp _ h5 h1)
      have h7 : gr cs u⁻¹ γ = gr cs x⁻¹ γ s • gr cs u⁻¹ (gr cs x (simpleRoot s)) +
          gr cs x⁻¹ γ t • gr cs u⁻¹ (gr cs x (simpleRoot t)) := by
        have h12 := congrArg (fun z => gr cs u⁻¹ (gr cs x z)) h6
        simpa only [map_add, map_smul, gr_gr_inv] using h12
      rw [not_pos_iff cs (gr_root cs _ hγ.1)]
      refine ⟨(F8.neg_mem_roots_iff cs _).2 (gr_root cs _ hγ.1), fun i => ?_⟩
      have h8 := ((not_pos_iff cs (gr_root cs _ hs.1)).1 h3).2 i
      have h9 := ((not_pos_iff cs (gr_root cs _ ht.1)).1 h4).2 i
      rw [Finsupp.neg_apply] at h8 h9
      rw [h7, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h10 := mul_nonneg (h5.2 s) h8
      have h11 := mul_nonneg (h5.2 t) h9
      linarith
    · exact h2 γ hγ h5

/-- **Joins.**  Two elements of a finite Coxeter group have a least upper bound in the weak order. -/
theorem weak_join [Finite W] (cs : CoxeterSystem M W) (a b : W) :
    ∃ j, Inv cs a j ∧ Inv cs b j ∧ ∀ u, Inv cs a u → Inv cs b u → Inv cs j u := by
  obtain ⟨m, _, hm⟩ := Set.exists_max_image (Set.univ : Set W) cs.length (Set.toFinite _) ⟨1, trivial⟩
  obtain ⟨L, hL⟩ : ∃ L, ∀ w, cs.length w ≤ L := ⟨_, fun w => hm w trivial⟩
  have first : ∀ x a, Inv cs x a → x ≠ a → ∃ s, gr cs x (simpleRoot s) ∈ positiveRoots cs ∧ Inv cs (x * cs.simple s) a :=
    weak_ind cs (fun x a => x ≠ a → ∃ s, gr cs x (simpleRoot s) ∈ positiveRoots cs ∧ Inv cs (x * cs.simple s) a)
      (fun w h => absurd rfl h) fun u s w h1 h2 _ _ _ => ⟨s, h1, h2⟩
  have key : ∀ (n : ℕ) (x : W), L - cs.length x = n → ∀ a b, Inv cs x a → Inv cs x b →
      ∃ j, Inv cs a j ∧ Inv cs b j ∧ ∀ u, Inv cs a u → Inv cs b u → Inv cs j u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx a b ha hb
      by_cases h1 : x = a
      · subst h1; exact ⟨b, hb, inv_refl cs b, fun u _ h => h⟩
      by_cases h2 : x = b
      · subst h2; exact ⟨a, inv_refl cs a, ha, fun u h _ => h⟩
      obtain ⟨s, hs, hsa⟩ := first x a ha h1
      obtain ⟨t, ht, htb⟩ := first x b hb h2
      have low : ∀ k, gr cs x (simpleRoot k) ∈ positiveRoots cs → L - cs.length (x * cs.simple k) < n := fun k hk => by
        have := (asc_iff cs x k).2 hk
        have := hL (x * cs.simple k)
        omega
      by_cases hst : s = t
      · subst hst; exact ih _ (low s hs) _ rfl a b hsa htb
      obtain ⟨j0, h3, h4, h5⟩ := join_step cs hst hs ht
      obtain ⟨j1, h6, h7, h8⟩ := ih _ (low s hs) _ rfl a j0 hsa h3
      obtain ⟨j2, h9, h10, h11⟩ := ih _ (low t ht) _ rfl j1 b (inv_trans cs h4 h7) htb
      exact ⟨j2, inv_trans cs h6 h9, h10, fun u hu hu' =>
        h11 u (h8 u hu (h5 u (inv_trans cs hsa hu) (inv_trans cs htb hu'))) hu'⟩
  exact key _ 1 rfl a b (inv_one cs a) (inv_one cs b)

/-! ### Part 3: a sortable element is the least chamber of its Cambrian cone -/

theorem sortable_least (cs : CoxeterSystem M W) : ∀ (n : ℕ) (c : List B), c.length = n → c.Nodup → ∀ (m : ℕ) (v : W),
    cs.length v = m → IsSortable cs c v → ∀ w, (∀ r ∈ c, gr cs w⁻¹ (camRoot cs c v r) ∈ positiveRoots cs) →
      Inv cs v w := by
  intro n
  induction n with
  | zero =>
    intro c hc _ m v _ hv w _
    have h0 : c = [] := List.eq_nil_of_length_eq_zero hc
    subst h0
    obtain ⟨K, _, h1, _⟩ := hv
    have h2 : blockWord ([] : List B) K = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by
      simpa using blockWord_mem hi
    rw [h2, cs.wordProd_nil] at h1
    rw [← h1]; exact inv_one cs w
  | succ n IH =>
    intro c hc hn m
    induction m using Nat.strong_induction_on generalizing c with
    | _ m IHm =>
      intro v hv hsort w hw
      cases c with
      | nil => simp at hc
      | cons s c =>
        have hs : s ∉ c := (List.nodup_cons.1 hn).1
        by_cases hd : cs.length (cs.simple s * v) < cs.length v
        · have hinv : ∀ (u : W) x, gr cs (cs.simple s * u)⁻¹ (gr cs (cs.simple s) x) = gr cs u⁻¹ x := fun u x => by
            rw [mul_inv_rev, gr_mul, cs.inv_simple, gr_ss]
          have h1 := IHm _ (hv ▸ hd) (c ++ [s]) (by simpa using hc)
            (by rw [List.nodup_append_comm]; exact hn) (cs.simple s * v) rfl (sortable_down cs hs hsort hd)
            (cs.simple s * w) fun r hr => by
              have h2 := hw r ((mem_rot r).1 hr)
              rw [camRoot_desc cs r hd, ← hinv, gr_ss] at h2; exact h2
          -- `α_s` is an inversion of `w`
          have h3 : gr cs w⁻¹ (simpleRoot s) ∉ positiveRoots cs := by
            obtain ⟨lb, hD⟩ := exists_dual cs _ (s :: c) rfl hn _ v rfl hsort
            have h4 := hD.expan (simpleRoot s) fun i hi => by rw [sr_apply, ite_eq_right (ne_head hi)]
            simp only [pr_simple] at h4
            have h5 : ∀ r ∈ s :: c, mu M (s :: c) (lb r) s ≤ 0 := by
              by_contra hh
              push Not at hh
              obtain ⟨r0, hr0, h6⟩ := hh
              have hlab := fun r (hr : r ∈ s :: c) => hD.face.1 _ (Finset.mem_image_of_mem lb (List.mem_toFinset.2 hr))
              have h7 : lb r0 = -simpleRoot s := by
                by_contra h8; exact absurd (mu_head_nonpos (hlab r0 hr0) h8) (not_le.2 h6)
              have h8 : (simpleRoot s : B →₀ ℝ) = camRoot cs (s :: c) v r0 := by
                conv_lhs => rw [h4]
                rw [Finset.sum_eq_single r0]
                · rw [h7, mu_neg, ite_eq_left rfl, one_smul]
                · intro r hr hne
                  have hr' := List.mem_toFinset.1 hr
                  have h9 : lb r ≠ lb r0 := fun h => by
                    have h10 := hD.orth r hr' r hr'
                    have h11 := hD.orth r hr' r0 hr0
                    rw [ite_eq_left rfl, h] at h10
                    rw [ite_eq_right hne, h10] at h11; norm_num at h11
                  rw [(mu_head_zero hD.face (h7 ▸ Finset.mem_image_of_mem lb (List.mem_toFinset.2 hr0))
                    (Finset.mem_image_of_mem lb hr) (h7 ▸ h9)).2, zero_smul]
                · intro h; exact absurd (List.mem_toFinset.2 hr0) h
              have h9 := hD.pos r0 hr0
              rw [← h8] at h9
              exact (sgn cs s v).1 hd h9
            intro h6
            refine F16.Glue.root_ne_zero cs h6.1 (Finsupp.ext fun i => le_antisymm ?_ (h6.2 i))
            rw [h4, map_sum, Finsupp.finsetSum_apply]
            refine Finset.sum_nonpos fun r hr => ?_
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
            exact mul_nonpos_of_nonpos_of_nonneg (h5 r (List.mem_toFinset.1 hr)) ((hw r (List.mem_toFinset.1 hr)).2 i)
          intro γ hγ h4
          by_cases hγs : γ = simpleRoot s
          · rw [hγs]; exact h3
          · have h5 := h1 _ (gr_pos cs s hγ hγs) (by rw [hinv]; exact h4)
            rwa [hinv] at h5
        · refine IH c (by simpa using hc) (List.nodup_cons.1 hn).2 _ v rfl (sortable_drop cs hsort hd) w fun r hr => ?_
          have h1 := hw r (List.mem_cons_of_mem _ hr)
          rwa [camRoot_asc cs r hd, ite_eq_right (ne_of_mem_of_not_mem hr hs)] at h1

end HXCAMBORDAux

namespace HXCAMBORDAux

open F1 F16 P6V L84F CAMBORD
open scoped Classical
open private extend_face cluster_labels wall_at_label single_wall_pair cluster_expansion support_at_clusters supports_diff
  wall_symm K_wall cluster_of_full_face from Library.Steps.P6dom

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

/-! ### Part 4: the vectors `l_a` are the rays of the `c'`-Cambrian fan -/

omit [Finite W] in
theorem cox_cword (χ : Bicolouring cs) : IsCoxWord (cword χ) := by
  refine ⟨List.nodup_append'.2 ⟨cls_nodup χ _, cls_nodup χ _, fun i h h' => ?_⟩, fun i => ?_⟩
  · rw [mem_cls] at h h'; rw [h] at h'; exact absurd h' (by decide)
  · unfold cword; rw [List.mem_append, mem_cls, mem_cls]
    cases χ.colour i <;> simp

omit [Finite W] in
theorem prod_apply (χ : Bicolouring cs) (e : Bool) (v : V) (j : B) :
    gr cs (χ.prod e) v j = v j - if χ.colour j = e then crd M v j else 0 := by
  have h := gr_prod cs χ e v
  rw [h, Finsupp.sub_apply]
  congr 1
  unfold cls
  rw [Finset.sum_map_toList, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, sr_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The coordinates of `l_a`: `a_j` at a black node `j` and `-a_j` at a white node `j`. -/
theorem crd_lpt (χ : Bicolouring cs) (a : V) (j : B) :
    crd M (lpt χ a) j = if χ.colour j = true then a j else -a j := by
  have h1 := F44.Bridge.xv_sub cs χ a
  have h2 : gr cs (χ.prod false) (lpt χ a) = xv χ a := gr_prod_prod cs χ false (xv χ a)
  have h3 : gr cs (χ.prod true) (lpt χ a) = xv χ a - a := by
    have h4 : gr cs (χ.prod true * χ.prod false) (xv χ a) = gr cs (χ.prod true) (lpt χ a) := gr_mul cs _ _ _
    rw [← h4, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']; exact h1.symm
  have h5 := DFunLike.congr_fun h2 j
  have h6 := DFunLike.congr_fun h3 j
  rw [prod_apply] at h5 h6
  rw [Finsupp.sub_apply] at h6
  cases h : χ.colour j <;> simp [h] at h5 h6 ⊢ <;> linarith

theorem lpt_inj (χ : Bicolouring cs) {a b : V} (h : lpt χ a = lpt χ b) : a = b := by
  ext j
  have h1 := congrArg (fun x => crd M x j) h
  simp only [crd_lpt] at h1
  split_ifs at h1 <;> linarith

omit [Fintype B] [Finite W] in
/-- The Euler coordinates of a word `l r` at a letter of `r`. -/
theorem eu_two {l r : List B} {j : B} (hj : j ∉ l) (hr : j ∈ r) (y : V) :
    eu M (l ++ r) y j = eu M r y j + (l.map fun i => cC M i j * y i).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.mem_cons, not_or] at hj
    simp only [List.cons_append, eu]
    rw [ite_eq_right hj.1, ih hj.2, ite_eq_left (List.mem_append.2 (Or.inr hr)), List.map_cons, List.sum_cons]
    ring

omit [Finite W] in
theorem crd_split (χ : Bicolouring cs) (y : V) {j : B} (hj : χ.colour j = true) :
    crd M y j = 2 * y j + ((cls χ false).map fun i => cC M i j * y i).sum := by
  rw [crd_eq_sum]
  unfold cls
  rw [Finset.sum_map_toList, Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), cC_self,
    ← Finset.sum_erase_add (a := j) _ (fun i => if χ.colour i = false then cC M i j * y i else 0) (Finset.mem_univ j)]
  rw [ite_eq_right (by rw [hj]; decide)]
  have : ∑ x ∈ Finset.univ.erase j, cC M j x * y x =
      ∑ x ∈ Finset.univ.erase j, if χ.colour x = false then cC M x j * y x else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne := Finset.ne_of_mem_erase hi
    split_ifs with h
    · rw [cC_comm]
    · rw [cC_two (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hne.symm (by rw [hj]; simpa using h)), zero_mul]
  rw [this]; ring

/-- **The rays.**  `l_a` is the ray, at the word of `c'`, of the label `τ_b a`. -/
theorem ray_tau (χ : Bicolouring cs) {a : V} (ha : a ∈ aPos cs) :
    ray cs (cword χ) (F49.tauC χ true a) = lpt χ a := by
  refine crd_injective cs fun j => ?_
  rw [crd_ray, crd_lpt]
  by_cases h : ∃ i, χ.colour i ≠ true ∧ a = -simpleRoot i
  · unfold F49.tauC
    rw [ite_eq_left h]
    obtain ⟨i, hi, rfl⟩ := h
    rw [mu_neg, nsr_apply]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  · obtain ⟨y, hy⟩ : ∃ y, y = F49.tauC χ true a := ⟨_, rfl⟩
    have h1 : y = gr cs (χ.prod true) a := by rw [hy]; unfold F49.tauC; rw [ite_eq_right h]
    have h2 : a = gr cs (χ.prod true) y := by rw [h1, gr_prod_prod]
    have h3 : a j = y j - if χ.colour j = true then crd M y j else 0 := by
      conv_lhs => rw [h2]
      exact prod_apply χ true y j
    have hlab : y ∈ aPos cs := by rw [hy]; exact (F49.BaseApi.tau_aPos16 cs χ).1 true a ha
    rw [← hy]
    by_cases hn : Neg y
    · obtain ⟨k, hk⟩ := hn
      have hkb : χ.colour k = true := by
        by_contra hkw
        have h4 : a k = -1 := by
          have h5 : a k = y k - if χ.colour k = true then crd M y k else 0 := by
            conv_lhs => rw [h2]
            exact prod_apply χ true y k
          rw [ite_eq_right hkw, hk, nsr_apply, ite_eq_left rfl, sub_zero] at h5; exact h5
        rcases (F16.mem_aPos cs a).1 ha with h5 | ⟨m, hm⟩
        · have := h5.2 k; rw [h4] at this; norm_num at this
        · rw [hm, nsr_apply] at h4
          have : k = m := by by_contra hne; rw [ite_eq_right hne] at h4; norm_num at h4
          subst this; exact h ⟨k, hkw, hm⟩
      rw [hk, mu_neg]
      rw [hk, nsr_apply, crd_neg] at h3
      by_cases hj : j = k
      · subst hj
        have h6 : crd M (simpleRoot j) j = 2 := cC_self j
        rw [ite_eq_left hkb, h6, ite_eq_left rfl] at h3
        rw [ite_eq_left rfl, ite_eq_left hkb, h3]; norm_num
      · rw [ite_eq_right hj] at h3 ⊢
        by_cases hjb : χ.colour j = true
        · rw [ite_eq_left hjb, crd_simple_two (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hj (hjb.trans hkb.symm))] at h3
          rw [ite_eq_left hjb, h3]; norm_num
        · rw [ite_eq_right hjb] at h3 ⊢; rw [h3]; norm_num
    · rw [mu_not_neg _ hn]
      by_cases hjb : χ.colour j = true
      · have hjr : j ∈ cls χ true := (mem_cls χ true j).2 hjb
        have hjl : j ∉ cls χ false := fun h => by rw [mem_cls, hjb] at h; exact absurd h (by decide)
        have h4 : eu M (cls χ true) y j = y j := by
          have := eu_front (r := []) (cls_two χ true) (cls_nodup χ true) y j hjr
          rwa [List.append_nil] at this
        unfold cword
        rw [eu_two hjl hjr, h4, ite_eq_left hjb, h3, ite_eq_left hjb, crd_split χ y hjb]; ring
      · have hjl : j ∈ cls χ false := (mem_cls χ false j).2 (by simpa using hjb)
        unfold cword
        rw [eu_front (cls_two χ false) (cls_nodup χ false) y j hjl, ite_eq_right hjb, h3, ite_eq_right hjb, sub_zero]

theorem lab_aPos (χ : Bicolouring cs) (a : V) : IsLab cs (cword χ) a ↔ a ∈ aPos cs :=
  lab_iff_aPos cs (cox_cword χ) a

theorem tau_mem (χ : Bicolouring cs) {a : V} (ha : a ∈ aPos cs) : F49.tauC χ true a ∈ aPos cs :=
  (F49.BaseApi.tau_aPos16 cs χ).1 true a ha

theorem tau_tau (χ : Bicolouring cs) {a : V} (ha : a ∈ aPos cs) : F49.tauC χ true (F49.tauC χ true a) = a :=
  (F49.BaseApi.tau_eq16 cs χ).2.2.2 true a ha

theorem tau_inj (χ : Bicolouring cs) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (h : F49.tauC χ true a = F49.tauC χ true b) : a = b := by
  rw [← tau_tau χ ha, h, tau_tau χ hb]

/-- `C` is a face of the cluster complex iff `τ_b C` is a face of the label complex at the word of `c'`. -/
theorem face_cword (χ : Bicolouring cs) {C : Finset V} (hC : C ⊆ aPos cs) :
    IsFace cs (cword χ) (C.image (F49.tauC χ true)) ↔ C ∈ gammaC χ := by
  rw [← face_iff_gammaC cs χ C]
  have hc := cox_bip χ
  have key : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      (Cmp M (bipWord χ) a b ↔ Cmp M (cword χ) (F49.tauC χ true a) (F49.tauC χ true b)) := fun a ha b hb hab => by
    have la := (lab_iff_aPos cs hc a).2 (hC ha)
    have lb := (lab_iff_aPos cs hc b).2 (hC hb)
    have h := cmp_prefix cs (cls χ true) (cls χ false) hc.1 a b la lb hab
    rw [mvs_cls cs χ true hc la, mvs_cls cs χ true hc lb] at h
    exact h
  constructor
  · intro h
    refine ⟨fun a ha => (lab_iff_aPos cs hc a).2 (hC ha), fun a ha b hb hab => (key a ha b hb hab).2 ?_⟩
    exact h.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) fun e => hab (tau_inj χ (hC ha) (hC hb) e)
  · intro h
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact (lab_aPos χ _).2 (tau_mem χ (hC ha))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      have hab : a ≠ b := fun e => hxy (by rw [e])
      exact (key a ha b hb hab).1 (h.2 a ha b hb hab)

/-! ### Part 5: clusters and sortable elements -/

/-- The cone of a cluster has its rays on a `c'`-Cambrian cone. -/
theorem exists_v (χ : Bicolouring cs) {C : Finset V} (hC : C ∈ clusters χ) :
    ∃ v, IsSortable cs (cword χ) v ∧ ∀ a ∈ C, lpt χ a ∈ camRays cs (cword χ) v := by
  have hP := cluster_labels hC
  have hf := (face_cword χ hP).2 (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have h1 : ((C.image (F49.tauC χ true)).image fun a =>
      (⟨ray cs (cword χ) a, gr cs 1 (ray cs (cword χ) a)⟩ : CPFVtx B)) ∈ cpfSet cs (cword χ) := by
    rw [cpfSet_eq cs (cox_cword χ)]
    exact ⟨_, 1, hf, rfl⟩
  obtain ⟨v, z, F, hv, hF, e⟩ := h1
  refine ⟨v, hv, fun a ha => hF _ ?_⟩
  have h2 := congrArg (Finset.image CPFVtx.root) e
  rw [Finset.image_image, Finset.image_image, Finset.image_image] at h2
  have h3 : F.image (CPFVtx.root ∘ fun x => (⟨x, gr cs z x⟩ : CPFVtx B)) = F := Finset.image_id
  rw [h3] at h2
  rw [← h2]
  exact Finset.mem_image.2 ⟨a, ha, ray_tau χ (hP ha)⟩

/-- Every `c'`-Cambrian cone is the cone of a cluster. -/
theorem exists_C (χ : Bicolouring cs) {v : W} (hv : IsSortable cs (cword χ) v) :
    ∃ C ∈ clusters χ, ∀ a ∈ C, lpt χ a ∈ camRays cs (cword χ) v := by
  have hc := cox_cword χ
  obtain ⟨lb, hD⟩ := exists_dual cs _ (cword χ) rfl hc.1 _ v rfl hv
  have hall : (cword χ).toFinset = Finset.univ := Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (hc.2 i)
  have hinj : Function.Injective lb := fun r r' h => by
    by_contra hne
    have h1 := hD.orth r (hc.2 r) r (hc.2 r)
    have h2 := hD.orth r (hc.2 r) r' (hc.2 r')
    rw [ite_eq_left rfl, h] at h1
    rw [ite_eq_right hne, h1] at h2; norm_num at h2
  have hlab : ∀ r, lb r ∈ aPos cs := fun r =>
    (lab_aPos χ _).1 (hD.face.1 _ (Finset.mem_image_of_mem lb (by rw [hall]; exact Finset.mem_univ r)))
  obtain ⟨C, hCdef⟩ : ∃ C, C = Finset.univ.image fun r => F49.tauC χ true (lb r) := ⟨_, rfl⟩
  have hCP : C ⊆ aPos cs := fun a ha => by
    rw [hCdef] at ha; obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 ha; exact tau_mem χ (hlab r)
  have hCi : C.image (F49.tauC χ true) = (cword χ).toFinset.image lb := by
    rw [hCdef, Finset.image_image, hall]
    exact Finset.image_congr fun r _ => tau_tau χ (hlab r)
  have hCf : C ∈ gammaC χ := (face_cword χ hCP).1 (by rw [hCi]; exact hD.face)
  have hcard : C.card = Fintype.card B := by
    rw [hCdef, Finset.card_image_of_injective _ fun r r' h => hinj (tau_inj χ (hlab r) (hlab r') h), Finset.card_univ]
  refine ⟨C, cluster_of_full_face hCf hcard, fun a ha => ?_⟩
  rw [hCdef] at ha
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 ha
  have e : lpt χ (F49.tauC χ true (lb r)) = ray cs (cword χ) (lb r) := by
    rw [← ray_tau χ (tau_mem χ (hlab r)), tau_tau χ (hlab r)]
  rw [e]
  have hl := (lab_aPos χ _).2 (hlab r)
  refine ⟨ray_orb cs (hits_all cs hc.1 hl) hc hl, r, hc.2 r, ?_, fun r' hr' hne => ?_⟩
  · have h1 := form_ray cs (cword χ) (camRoot cs (cword χ) v r) (lb r)
    rw [hD.orth r (hc.2 r) r (hc.2 r), ite_eq_left rfl] at h1; linarith
  · have h1 := form_ray cs (cword χ) (camRoot cs (cword χ) v r') (lb r)
    rw [hD.orth r' hr' r (hc.2 r), ite_eq_right hne] at h1; linarith

/-- A vector that is orthogonal to every root `C_c^r(v)` is zero. -/
theorem zero_of_cam (χ : Bicolouring cs) {v : W} (hv : IsSortable cs (cword χ) v) {x : V}
    (h : ∀ r, G (camRoot cs (cword χ) v r) x = 0) : x = 0 := by
  have hc := cox_cword χ
  obtain ⟨lb, hD⟩ := exists_dual cs _ (cword χ) rfl hc.1 _ v rfl hv
  refine crd_injective cs fun j => ?_
  have h4 := hD.expan (simpleRoot j) fun i hi => absurd (hc.2 i) hi
  have h5 : crd M x j = 2 * G (simpleRoot j) x := rfl
  have h6 : crd M (0 : V) j = 0 := by unfold crd; rw [map_zero, mul_zero]
  rw [h6, h5, h4, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, mul_zero]
  intro r _
  rw [map_smul, LinearMap.smul_apply, h r, smul_zero]

/-- The roots `C_c^r(v)` are positive on the chamber of `v`. -/
theorem cam_pos (χ : Bicolouring cs) {v : W} (hv : IsSortable cs (cword χ) v) (r : B) :
    gr cs v⁻¹ (camRoot cs (cword χ) v r) ∈ positiveRoots cs := by
  have hc := cox_cword χ
  obtain ⟨lb, hD⟩ := exists_dual cs _ (cword χ) rfl hc.1 _ v rfl hv
  exact hD.pos r (hc.2 r)

theorem cam_root (χ : Bicolouring cs) {v : W} (hv : IsSortable cs (cword χ) v) (r : B) :
    camRoot cs (cword χ) v r ∈ roots cs := by
  have h := gr_root cs v (cam_pos χ hv r).1
  rwa [gr_gr_inv] at h

/-- The cone spanned by the vectors `l_a` of a cluster is the Cambrian cone that carries them. -/
theorem cone_eq (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C : Finset V} (hC : C ∈ clusters χ) {v : W}
    (hv : IsSortable cs (cword χ) v) (h : ∀ a ∈ C, lpt χ a ∈ camRays cs (cword χ) v) :
    lcone χ C = camCone cs (cword χ) v := by
  have hc := cox_cword χ
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩ r hr
    rw [map_sum]
    refine Finset.sum_nonneg fun a ha => ?_
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (ht a ha) ?_
    obtain ⟨_, r', _, h1, h2⟩ := h a ha
    by_cases hr' : r = r'
    · subst hr'; exact h1.le
    · exact (h2 r hr hr').ge
  · intro hx
    obtain ⟨t, ht⟩ := cluster_expansion hirr hC x
    refine ⟨t, fun b hb => ?_, ht⟩
    obtain ⟨hob, r, hr, h1, h2⟩ := h b hb
    have h3 : ∀ a ∈ C, a ≠ b → G (camRoot cs (cword χ) v r) (lpt χ a) = 0 := by
      intro a ha hab
      obtain ⟨hoa, r', hr', h4, h5⟩ := h a ha
      by_cases hrr : r = r'
      · exfalso
        subst hrr
        refine hab (lpt_inj χ ?_)
        have h6 : G (camRoot cs (cword χ) v r) (lpt χ b) • lpt χ a - G (camRoot cs (cword χ) v r) (lpt χ a) • lpt χ b = 0 := by
          refine zero_of_cam χ hv fun r1 => ?_
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          by_cases h7 : r1 = r
          · subst h7; ring
          · rw [h2 r1 (hc.2 r1) h7, h5 r1 (hc.2 r1) h7]; ring
        refine orb_unique cs hoa hob (div_pos h4 h1) ?_
        rw [sub_eq_zero] at h6
        rw [div_eq_inv_mul, mul_smul, ← h6, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      · exact h5 r hr hrr
    have h4 := hx r hr
    rw [ht, map_sum, Finset.sum_eq_single_of_mem b hb fun a ha hab => by rw [map_smul, h3 a ha hab, smul_zero], map_smul,
      smul_eq_mul] at h4
    exact nonneg_of_mul_nonneg_left h4 h1

/-- A point of the cones of two clusters is supported on the common labels. -/
theorem common (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) {t : V → ℝ} (ht : ∀ a ∈ C, 0 ≤ t a) (h : ∑ a ∈ C, t a • lpt χ a ∈ lcone χ D) :
    ∀ a ∈ C, a ∉ D → t a = 0 := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  have h1 : G (p C - p D) (∑ a ∈ C, t a • lpt χ a) = ∑ a ∈ C, t a * (s a - G (p D) (lpt χ a)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply, (hp C hC a (cluster_labels hC ha)).1 ha]
  have h2 : G (p C - p D) (∑ a ∈ D, u a • lpt χ a) ≤ 0 := by
    rw [map_sum]
    refine Finset.sum_nonpos fun a ha => ?_
    rw [map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply, (hp D hD a (cluster_labels hD ha)).1 ha]
    refine mul_nonpos_of_nonneg_of_nonpos (hu a ha) (sub_nonpos.2 ?_)
    by_cases h3 : a ∈ C
    · exact ((hp C hC a (cluster_labels hD ha)).1 h3).le
    · exact ((hp C hC a (cluster_labels hD ha)).2 h3).le
  have h3 : ∀ a ∈ C, 0 ≤ t a * (s a - G (p D) (lpt χ a)) := fun a ha => by
    refine mul_nonneg (ht a ha) (sub_nonneg.2 ?_)
    by_cases h4 : a ∈ D
    · exact ((hp D hD a (cluster_labels hC ha)).1 h4).le
    · exact ((hp D hD a (cluster_labels hC ha)).2 h4).le
  rw [← e, h1] at h2
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 (le_antisymm h2 (Finset.sum_nonneg h3))
  intro a ha haD
  have h6 := (hp D hD a (cluster_labels hC ha)).2 haD
  rcases mul_eq_zero.1 (h5 a ha) with h7 | h7
  · exact h7
  · exact absurd h7 (by linarith)

theorem lpt_mem_cone (χ : Bicolouring cs) {C : Finset V} {a : V} (ha : a ∈ C) : lpt χ a ∈ lcone χ C :=
  ⟨fun b => if b = a then 1 else 0, fun b _ => by beta_reduce; split_ifs <;> norm_num, by
    simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' C a, ite_eq_left ha]⟩

/-- A cluster is determined by its cone. -/
theorem cone_inj (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) (h : lcone χ C ⊆ lcone χ D) : C = D := by
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_)
    (by rw [HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hD])
  by_contra haD
  have h1 := h (lpt_mem_cone χ ha)
  have e : lpt χ a = ∑ b ∈ C, (if b = a then (1 : ℝ) else 0) • lpt χ b := by
    simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' C a, ite_eq_left ha]
  rw [e] at h1
  have h2 := common hirr hC hD (fun b _ => by split_ifs <;> norm_num) h1 a ha haD
  rw [ite_eq_left rfl] at h2; norm_num at h2

end HXCAMBORDAux

namespace HXCAMBORDAux

open F1 F16 P6V L84F CAMBORD
open scoped Classical
open private extend_face cluster_labels wall_at_label single_wall_pair cluster_expansion support_at_clusters supports_diff
  wall_symm K_wall cluster_of_full_face exists_g column_data terminal_iff from Library.Steps.P6dom
open private sub_pairing coordinateBounds g_le_label mono_g_flip from Library.Steps.P6lkgen

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

/-! ### Part 6: chambers and cones of clusters -/

omit [Fintype B] [Finite W] in
theorem form_gr (cs : CoxeterSystem M W) (w : W) (x y : V) : G x (gr cs w y) = G (gr cs w⁻¹ x) y := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs w (gr cs w⁻¹ x) y
  change G (gr cs w (gr cs w⁻¹ x)) (gr cs w y) = _ at h
  rwa [gr_gr_inv] at h

omit [Fintype B] [Finite W] in
theorem mem_chamber (cs : CoxeterSystem M W) (w : W) (x : V) :
    x ∈ chamber cs w ↔ ∀ i, 0 ≤ crd M (gr cs w⁻¹ x) i := by
  refine forall_congr' fun i => ?_
  have h : G (gr cs w (simpleRoot i)) x = G (simpleRoot i) (gr cs w⁻¹ x) := by
    rw [form_gr cs w⁻¹, inv_inv]
  change 0 ≤ G (gr cs w (simpleRoot i)) x ↔ 0 ≤ 2 * G (simpleRoot i) (gr cs w⁻¹ x)
  rw [h]; constructor <;> intro <;> linarith

omit [Finite W] in
theorem dom_pair (cs : CoxeterSystem M W) {γ y : V} (hγ : γ ∈ positiveRoots cs) (hy : ∀ i, 0 ≤ crd M y i) : 0 ≤ G γ y := by
  have h := pr_crd (M := M) γ y
  have h2 : 0 ≤ pr γ (crd M y) := Finset.sum_nonneg fun i _ => mul_nonneg (hγ.2 i) (hy i)
  linarith

theorem exists_rho (cs : CoxeterSystem M W) : ∃ ρ : V, (∀ i, 0 ≤ crd M ρ i) ∧ ∀ γ ∈ positiveRoots cs, 0 < G γ ρ := by
  obtain ⟨ρ, hρ⟩ := exists_vec cs fun _ => 1
  refine ⟨ρ, fun i => by rw [hρ]; norm_num, fun γ hγ => ?_⟩
  have h := pr_crd (M := M) γ ρ
  have h2 : 0 < pr γ (crd M ρ) := by
    have h3 : pr γ (crd M ρ) = ∑ j, γ j := Finset.sum_congr rfl fun j _ => by rw [hρ, mul_one]
    rw [h3]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hγ.2 i) fun h4 => ?_
    refine F16.Glue.root_ne_zero cs hγ.1 (Finsupp.ext fun i => ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hγ.2 i).1 h4.symm i (Finset.mem_univ i)
  linarith

theorem cham_of_pos {χ : Bicolouring cs} {C : Finset V} {v w : W} (hcone : lcone χ C = camCone cs (cword χ) v)
    (h : ∀ r, gr cs w⁻¹ (camRoot cs (cword χ) v r) ∈ positiveRoots cs) : chamber cs w ⊆ lcone χ C := by
  intro x hx
  rw [hcone]
  intro r _
  have h1 := dom_pair cs (h r) ((mem_chamber cs w x).1 hx)
  rw [form_gr cs w⁻¹, inv_inv, gr_gr_inv] at h1
  exact h1

theorem rho_mem (cs : CoxeterSystem M W) {ρ : V} (hρ : ∀ i, 0 ≤ crd M ρ i) (w : W) : gr cs w ρ ∈ chamber cs w := by
  rw [mem_chamber]; intro i; rw [gr_inv_gr]; exact hρ i

theorem pos_of_cham {χ : Bicolouring cs} {C : Finset V} {v w : W} (hv : IsSortable cs (cword χ) v)
    (hcone : lcone χ C = camCone cs (cword χ) v) (h : chamber cs w ⊆ lcone χ C) (r : B) :
    gr cs w⁻¹ (camRoot cs (cword χ) v r) ∈ positiveRoots cs := by
  obtain ⟨ρ, h1, h2⟩ := exists_rho cs
  have h3 := h (rho_mem cs h1 w)
  rw [hcone] at h3
  have h4 := h3 r ((cox_cword χ).2 r)
  rw [form_gr] at h4
  by_contra h5
  have h6 := h2 _ ((not_pos_iff cs (gr_root cs _ (cam_root χ hv r))).1 h5)
  rw [map_neg, LinearMap.neg_apply] at h6
  linarith

/-- Every chamber lies in the cone of a cluster. -/
theorem exists_cham (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) (w : W) : ∃ C ∈ clusters χ, chamber cs w ⊆ lcone χ C := by
  have hc := cox_cword χ
  obtain ⟨v, hv, _, h⟩ := exists_sortable cs _ (cword χ) rfl hc.1 _ w rfl
  obtain ⟨C, hC, hr⟩ := exists_C χ hv
  exact ⟨C, hC, cham_of_pos (cone_eq hirr hC hv hr) fun r => h r (hc.2 r)⟩

/-- A point of the cones of two clusters lies in the span of the common labels. -/
theorem mem_span_inter (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) {x : V} (h1 : x ∈ lcone χ C) (h2 : x ∈ lcone χ D) :
    x ∈ Submodule.span ℝ (((C ∩ D).image (lpt χ) : Finset V) : Set V) := by
  obtain ⟨t, ht, rfl⟩ := h1
  have h3 := common hirr hC hD ht h2
  refine Submodule.sum_mem _ fun a ha => ?_
  by_cases haD : a ∈ D
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_inter.2 ⟨ha, haD⟩))))
  · rw [h3 a ha haD, zero_smul]; exact Submodule.zero_mem _

theorem weight_mem (cs : CoxeterSystem M W) {ω : B → V} (hω : ∀ t, IsWt M t (ω t)) (w : W) (j : B) :
    gr cs w (ω j) ∈ chamber cs w := by
  rw [mem_chamber]; intro i; rw [gr_inv_gr, hω j i]; split_ifs <;> norm_num

theorem weight_expand (cs : CoxeterSystem M W) {ω : B → V} (hω : ∀ t, IsWt M t (ω t)) (w : W) (x : V) :
    x = ∑ j, crd M (gr cs w⁻¹ x) j • gr cs w (ω j) := by
  have h : gr cs w⁻¹ x = ∑ j, crd M (gr cs w⁻¹ x) j • ω j := by
    refine crd_injective cs fun i => ?_
    have h1 : crd M (∑ j, crd M (gr cs w⁻¹ x) j • ω j) i = ∑ j, crd M (gr cs w⁻¹ x) j * crd M (ω j) i := by
      rw [show crd M (∑ j, crd M (gr cs w⁻¹ x) j • ω j) i = 2 * G (simpleRoot i) (∑ j, crd M (gr cs w⁻¹ x) j • ω j) from rfl,
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]; unfold crd; ring
    rw [h1]; simp only [hω _ i, mul_ite, mul_one, mul_zero]; simp
  conv_lhs => rw [← gr_gr_inv cs w x, h, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]

theorem finrank_V : Module.finrank ℝ V = Fintype.card B := Module.finrank_finsupp_self ℝ

/-- One chamber lies in the cone of one cluster only. -/
theorem cham_unique (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) {w : W} (h1 : chamber cs w ⊆ lcone χ C) (h2 : chamber cs w ⊆ lcone χ D) : C = D := by
  obtain ⟨ω, hω⟩ := exists_wt cs
  have htop : Submodule.span ℝ (((C ∩ D).image (lpt χ) : Finset V) : Set V) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    rw [weight_expand cs hω w x]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (mem_span_inter hirr hC hD (h1 (weight_mem cs hω w j)) (h2 (weight_mem cs hω w j)))
  have h3 := finrank_span_finset_le_card (R := ℝ) ((C ∩ D).image (lpt χ))
  unfold Set.finrank at h3
  rw [htop, finrank_top, finrank_V] at h3
  have h4 : Fintype.card B ≤ (C ∩ D).card := h3.trans Finset.card_image_le
  have h5 : C ∩ D = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by rw [HXP6S3Aux.card_of_mem_clusters hC]; exact h4)
  have h6 : C ∩ D = D := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by rw [HXP6S3Aux.card_of_mem_clusters hD]; exact h4)
  rw [← h5, h6]

/-- **One simple step.**  The chambers of `w < w s` lie in the cones of one cluster, or of two clusters joined by an arrow. -/
theorem cham_step (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) {w : W} {s : B} (hs : gr cs w (simpleRoot s) ∈ positiveRoots cs)
    (h1 : chamber cs w ⊆ lcone χ C) (h2 : chamber cs (w * cs.simple s) ⊆ lcone χ D) : C = D ∨ P6LF.flipLT χ C D := by
  by_cases hCD : C = D
  · exact Or.inl hCD
  right
  obtain ⟨ω, hω⟩ := exists_wt cs
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span ℝ (((C ∩ D).image (lpt χ) : Finset V) : Set V) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Submodule.span ℝ ((fun j => gr cs w (ω j)) '' {j | j ≠ s}) := ⟨_, rfl⟩
  have hz : ∀ j, j ≠ s → gr cs w (ω j) ∈ S := fun j hj => by
    rw [hS]
    refine mem_span_inter hirr hC hD (h1 (weight_mem cs hω w j)) (h2 ?_)
    have e : gr cs (w * cs.simple s) (ω j) = gr cs w (ω j) := by
      rw [gr_mul, gr_simple, hω j s, ite_eq_right hj.symm, zero_smul, sub_zero]
    rw [← e]; exact weight_mem cs hω _ j
  have hFS : F ≤ S := by
    rw [hF]; refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩; exact hz j hj
  have hSc : Module.finrank ℝ S ≤ (C ∩ D).card := by
    have h3 := finrank_span_finset_le_card (R := ℝ) ((C ∩ D).image (lpt χ))
    unfold Set.finrank at h3
    rw [← hS] at h3; exact h3.trans Finset.card_image_le
  have hFc : Fintype.card B ≤ Module.finrank ℝ F + 1 := by
    have h3 : F ⊔ Submodule.span ℝ ((({gr cs w (ω s)} : Finset V)) : Set V) = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun x => ?_
      rw [weight_expand cs hω w x]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      by_cases hj : j = s
      · subst hj; exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      · refine Submodule.mem_sup_left ?_
        rw [hF]; exact Submodule.subset_span ⟨j, hj, rfl⟩
    have h4 := Submodule.finrank_add_le_finrank_add_finrank F (Submodule.span ℝ ((({gr cs w (ω s)} : Finset V)) : Set V))
    rw [h3, finrank_top, finrank_V] at h4
    have h5 := finrank_span_finset_le_card (R := ℝ) ({gr cs w (ω s)} : Finset V)
    unfold Set.finrank at h5
    rw [Finset.card_singleton] at h5
    omega
  have hCc := HXP6S3Aux.card_of_mem_clusters hC
  have hDc := HXP6S3Aux.card_of_mem_clusters hD
  have hlt : (C ∩ D).card < C.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => hCD ?_⟩)
    exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h) (by rw [hCc, hDc])
  have hFSe : F = S := Submodule.eq_of_le_of_finrank_le hFS (by omega)
  have hFSr : Module.finrank ℝ F = Module.finrank ℝ S := by rw [hFSe]
  have horth : ∀ b ∈ C ∩ D, G (lpt χ b) (gr cs w (simpleRoot s)) = 0 := by
    intro b hb
    have h3 : lpt χ b ∈ F := by
      rw [hFSe, hS]; exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb))
    have h4 : F ≤ LinearMap.ker (G (gr cs w (simpleRoot s))) := by
      rw [hF]; refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      change G (gr cs w (simpleRoot s)) (gr cs w (ω j)) = 0
      rw [form_gr, gr_inv_gr]
      have := hω j s
      rw [ite_eq_right (Ne.symm hj)] at this; unfold crd at this; linarith
    rw [F16.Glue.geometricForm_comm]; exact h4 h3
  refine ⟨gr cs w (simpleRoot s), ⟨hCD, by omega, hs, horth⟩, ?_⟩
  obtain ⟨ρ, hρ, hρ'⟩ := exists_rho cs
  obtain ⟨t, ht, e⟩ := h1 (rho_mem cs hρ w)
  have h5 : 0 < G (gr cs w (simpleRoot s)) (gr cs w ρ) := by
    rw [form_gr, gr_inv_gr]; exact hρ' _ (sr_pos cs s)
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by
    have := Finset.card_sdiff_add_card_inter C D; omega)
  intro x hx
  have hxx : x = x0 := by rw [hx0] at hx; exact Finset.mem_singleton.1 hx
  subst hxx
  have hxC := (Finset.mem_sdiff.1 hx).1
  rw [e, map_sum, Finset.sum_eq_single_of_mem x hxC, map_smul, smul_eq_mul] at h5
  · exact pos_of_mul_pos_right h5 (ht x hxC)
  · intro b hb hbx
    have hbD : b ∈ D := by
      by_contra h; exact hbx (Finset.mem_singleton.1 (hx0 ▸ Finset.mem_sdiff.2 ⟨hb, h⟩))
    rw [map_smul, F16.Glue.geometricForm_comm, horth b (Finset.mem_inter.2 ⟨hb, hbD⟩), smul_zero]

/-- **Chains of chambers.**  If `w ≤ w'` in the weak order, then the cluster of `w` is below the cluster of `w'`. -/
theorem le_of_weak (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) : ∀ w w', Inv cs w w' →
    ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, chamber cs w ⊆ lcone χ C → chamber cs w' ⊆ lcone χ C' → ClusterLE χ C C' := by
  refine weak_ind cs (fun w w' => ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, chamber cs w ⊆ lcone χ C →
    chamber cs w' ⊆ lcone χ C' → ClusterLE χ C C') (fun w C hC C' hC' h h' => ?_) fun u s w h1 _ _ ih C hC C' hC' h h' => ?_
  · rw [cham_unique hirr hC hC' h h']; exact Relation.ReflTransGen.refl
  · obtain ⟨D, hD, hD'⟩ := exists_cham hirr χ (u * cs.simple s)
    have h2 := ih D hD C' hC' hD' h'
    rcases cham_step hirr hC hD h1 h hD' with rfl | h3
    · exact h2
    · exact Relation.ReflTransGen.head ⟨hC, hD, h3⟩ h2

/-! ### Part 7: the inversions of `v C` -/

/-- The inversions of the sortable element of `C` are the positive roots that are `≤ 0` on the cone of `C`. -/
theorem inv_v {χ : Bicolouring cs} {C : Finset V} {v : W} (hv : IsSortable cs (cword χ) v)
    (hcone : lcone χ C = camCone cs (cword χ) v) {γ : V} (hγ : γ ∈ positiveRoots cs) :
    gr cs v⁻¹ γ ∉ positiveRoots cs ↔ ∀ b ∈ C, G γ (lpt χ b) ≤ 0 := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_rho cs
  have hc := cox_cword χ
  constructor
  · intro h b hb
    by_contra hpos
    push Not at hpos
    obtain ⟨K, hK⟩ : ∃ K, K = |G γ (gr cs v ρ)| + 1 := ⟨_, rfl⟩
    have hKpos : 0 < K := by rw [hK]; positivity
    obtain ⟨ε, hε⟩ : ∃ ε, ε = G γ (lpt χ b) / (2 * K) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; positivity
    obtain ⟨g, hg⟩ := F8.exists_mem_closedChamber cs (lpt χ b + ε • gr cs v ρ)
    have hdom : ∀ i, 0 ≤ crd M (gr cs g (lpt χ b + ε • gr cs v ρ)) i := fun i => mul_nonneg (by norm_num) (hg i)
    have h1 : Inv cs v g⁻¹ := by
      refine sortable_least cs _ (cword χ) rfl hc.1 _ v rfl hv g⁻¹ fun r hr => ?_
      rw [inv_inv]
      by_contra h2
      have h3 := dom_pair cs ((not_pos_iff cs (gr_root cs _ (cam_root χ hv r))).1 h2) hdom
      rw [map_neg, LinearMap.neg_apply, form_gr, gr_inv_gr, map_add, map_smul, smul_eq_mul, form_gr] at h3
      have h4 : 0 ≤ G (camRoot cs (cword χ) v r) (lpt χ b) := by
        have := lpt_mem_cone χ hb
        rw [hcone] at this; exact this r hr
      have h5 := mul_pos hεpos (hρ' _ (cam_pos χ hv r))
      linarith
    have h2 := h1 γ hγ h
    rw [inv_inv] at h2
    have h3 := dom_pair cs ((not_pos_iff cs (gr_root cs _ hγ.1)).1 h2) hdom
    rw [map_neg, LinearMap.neg_apply, form_gr, gr_inv_gr, map_add, map_smul, smul_eq_mul] at h3
    have h4 : -(K) ≤ G γ (gr cs v ρ) := by
      have := neg_abs_le (G γ (gr cs v ρ)); rw [hK]; linarith
    have h5 : ε * K = G γ (lpt χ b) / 2 := by rw [hε]; field_simp
    have h6 := mul_le_mul_of_nonneg_left h4 hεpos.le
    rw [mul_neg, h5] at h6
    linarith
  · intro h h1
    have h2 : gr cs v ρ ∈ lcone χ C := cham_of_pos hcone (cam_pos χ hv) (rho_mem cs hρ v)
    obtain ⟨t, ht, e⟩ := h2
    have h3 := hρ' _ h1
    rw [← form_gr, e, map_sum] at h3
    refine absurd h3 (not_lt.2 (Finset.sum_nonpos fun b hb => ?_))
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (ht b hb) (h b hb)

/-! ### Part 8: arrows are monotone -/

/-- Every positive root is `c_w a = l_a - l_(R a)` for a label `a` outside the last two columns. -/
theorem label_of_root (χ : Bicolouring cs) {γ : V} (hγ : γ ∈ positiveRoots cs) :
    ∃ a ∈ aPos cs, ¬ SUP1.Terminal χ a ∧ gr cs (χ.prod false) a = γ := by
  have h1 : F49.tauC χ false γ = gr cs (χ.prod false) γ := by
    unfold F49.tauC
    rw [ite_eq_right]
    rintro ⟨i, _, h⟩; exact not_neg_of_pos hγ ⟨i, h⟩
  have h2 : F49.tauC χ false γ ∈ aPos cs :=
    (F49.BaseApi.tau_aPos16 cs χ).1 false γ ((F16.mem_aPos cs γ).2 (Or.inl hγ))
  rw [h1] at h2
  refine ⟨_, h2, ?_, gr_prod_prod cs χ false γ⟩
  rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
  · have h3 : γ = gr cs (χ.prod false) (simpleRoot i) := by rw [← h, gr_prod_prod]
    have h4 := hγ.2 i
    have h5 : crd M (simpleRoot i) i = 2 := cC_self i
    rw [h3, prod_apply, ite_eq_left hi, h5, sr_apply, ite_eq_left rfl] at h4; norm_num at h4
  · have h3 : γ = gr cs (χ.prod false) (-simpleRoot i) := by rw [← h, gr_prod_prod]
    have h4 := hγ.2 i
    rw [h3, prod_apply, ite_eq_right (by rw [hi]; decide), nsr_apply, ite_eq_left rfl] at h4; norm_num at h4

theorem lpt_rot (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) {a : V} (ha : a ∈ aPos cs)
    (ht : ¬ SUP1.Terminal χ a) : lpt χ a - lpt χ (Rphi χ a) = gr cs (χ.prod false) a := by
  obtain ⟨_, hl⟩ := column_data (χ := χ) hirr ha
  have hlt : col χ a < χ.order := Nat.lt_of_not_ge fun h => ht ((terminal_iff hirr ha).2 h)
  have hdiff := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) (F44.Bridge.xv_sub cs χ a)
  rw [map_sub] at hdiff
  simp only [P6V.lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox]
  exact hdiff

/-- Across an arrow the roots that are `≤ 0` on the cone stay `≤ 0`. -/
theorem neg_mono (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) (hf : P6LF.flipLT χ C D) {γ : V} (hγ : γ ∈ positiveRoots cs)
    (h : ∀ b ∈ C, G γ (lpt χ b) ≤ 0) : ∀ b ∈ D, G γ (lpt χ b) ≤ 0 := by
  obtain ⟨a, ha, ht, rfl⟩ := label_of_root χ hγ
  obtain ⟨g, hg⟩ := exists_g hirr hC ha
  obtain ⟨g', hg'⟩ := exists_g hirr hD ha
  have h1 : lpt χ a - g = gr cs (χ.prod false) a := HXP6S3Aux.eq_of_cluster_pairings hirr hC fun b hb => by
    rw [sub_pairing hirr hC ha hg hb, ite_eq_right ht]; exact min_eq_right (h b hb)
  have h2 : lpt χ a - g' = gr cs (χ.prod false) a := by
    ext i
    have h3 := mono_g_flip hirr hC hD hf ha hg hg' i
    have h4 := (coordinateBounds hirr D hD a ha (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) g' hg' i).2
    rw [lpt_rot hirr χ ha ht] at h4
    have h5 := DFunLike.congr_fun h1 i
    rw [Finsupp.sub_apply] at h4 h5 ⊢
    linarith
  intro b hb
  have h3 := sub_pairing hirr hD ha hg' hb
  rw [h2, ite_eq_right ht] at h3
  change G (gr cs (χ.prod false) a) (lpt χ b) = min 0 (G (gr cs (χ.prod false) a) (lpt χ b)) at h3
  rw [h3]; exact min_le_left _ _

/-- Across an arrow, read backwards, the roots that are `≥ 0` on the cone stay `≥ 0`. -/
theorem pos_mono (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) (hf : P6LF.flipLT χ C D) {γ : V} (hγ : γ ∈ positiveRoots cs)
    (h : ∀ b ∈ D, 0 ≤ G γ (lpt χ b)) : ∀ b ∈ C, 0 ≤ G γ (lpt χ b) := by
  obtain ⟨a, ha, ht, rfl⟩ := label_of_root χ hγ
  obtain ⟨g, hg⟩ := exists_g hirr hC ha
  obtain ⟨g', hg'⟩ := exists_g hirr hD ha
  have h1 : lpt χ a - g' = 0 := HXP6S3Aux.eq_of_cluster_pairings hirr hD fun b hb => by
    rw [sub_pairing hirr hD ha hg' hb, ite_eq_right ht, map_zero, LinearMap.zero_apply]; exact min_eq_left (h b hb)
  have h2 : lpt χ a - g = 0 := by
    ext i
    have h3 := mono_g_flip hirr hC hD hf ha hg hg' i
    have h4 := g_le_label hirr hC ha hg i
    have h5 := DFunLike.congr_fun h1 i
    rw [Finsupp.sub_apply, Finsupp.zero_apply] at h5 ⊢
    linarith
  intro b hb
  have h3 := sub_pairing hirr hC ha hg hb
  rw [h2, ite_eq_right ht, map_zero, LinearMap.zero_apply] at h3
  change 0 = min 0 (G (gr cs (χ.prod false) a) (lpt χ b)) at h3
  exact min_eq_left_iff.1 h3.symm

theorem neg_mono_le (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (h : ClusterLE χ C D) {γ : V}
    (hγ : γ ∈ positiveRoots cs) (h1 : ∀ b ∈ C, G γ (lpt χ b) ≤ 0) : ∀ b ∈ D, G γ (lpt χ b) ≤ 0 := by
  induction h with
  | refl => exact h1
  | tail _ h3 ih => exact neg_mono hirr h3.1 h3.2.1 h3.2.2 hγ ih

theorem pos_mono_le (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (h : ClusterLE χ C D) {γ : V}
    (hγ : γ ∈ positiveRoots cs) (h1 : ∀ b ∈ D, 0 ≤ G γ (lpt χ b)) : ∀ b ∈ C, 0 ≤ G γ (lpt χ b) := by
  induction h with
  | refl => exact h1
  | tail _ h3 ih => exact ih (pos_mono hirr h3.1 h3.2.1 h3.2.2 hγ h1)

end HXCAMBORDAux

namespace HXCAMBORDAux

open F1 F16 P6V L84F CAMBORD
open scoped Classical
open private extend_face cluster_labels wall_at_label single_wall_pair cluster_expansion support_at_clusters supports_diff
  wall_symm K_wall from Library.Steps.P6dom

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

/-! ### Part 9: walls -/

theorem sdiff_single {χ : Bicolouring cs} {C D : Finset V} {r : V} (hr : IsWall χ C D r) : ∃ a, C \ D = {a} := by
  have h1 := Finset.card_sdiff_add_card_inter C D
  have h2 := hr.2.1
  exact Finset.card_eq_one.mp (by omega)

/-- The two labels off a common wall lie on different sides of the wall. -/
theorem wall_opp (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) {r : V} (hr : IsWall χ C D r) {a b : V} (ha : a ∈ C \ D) (hb : b ∈ D \ C) :
    (0 < G r (lpt χ a) → G r (lpt χ b) < 0) ∧ (G r (lpt χ a) < 0 → 0 < G r (lpt χ b)) := by
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  obtain ⟨a0, ha0⟩ := sdiff_single hr
  have haa : a = a0 := by rw [ha0] at ha; exact Finset.mem_singleton.1 ha
  subst haa
  obtain ⟨t, ht, htp⟩ := supports_diff hirr hp hC hD hr ha0
  have hbD := (Finset.mem_sdiff.1 hb).1
  have hbP := cluster_labels hD hbD
  have h1 : t * G r (lpt χ b) < 0 := by
    have h2 : G (p C - p D) (lpt χ b) < 0 := by
      rw [map_sub, LinearMap.sub_apply, (hp D hD b hbP).1 hbD]
      exact sub_neg.2 ((hp C hC b hbP).2 (Finset.mem_sdiff.1 hb).2)
    rwa [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  constructor
  · intro h
    have h3 : 0 < t := pos_of_mul_pos_left htp h.le
    exact neg_of_mul_neg_right h1 h3.le
  · intro h
    have h3 : t < 0 := neg_of_mul_pos_left htp h.le
    exact pos_of_mul_neg_right h1 h3.le

/-- A wall has one cluster on each side: two clusters with a common wall on the same side of it are equal. -/
theorem same_side (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) {r a a' : V} (ha : a ∈ C) (hCD : ∀ b ∈ C, b ≠ a → b ∈ D ∧ G r (lpt χ b) = 0)
    (hpos : 0 < G r (lpt χ a)) (ha' : a' ∈ D) (hDC : ∀ b ∈ D, b ≠ a' → b ∈ C) (hpos' : 0 < G r (lpt χ a')) : C = D := by
  have key : a' ∈ C := by
    by_contra hn
    obtain ⟨c, hc⟩ := cluster_expansion hirr hC (lpt χ a')
    have hca : 0 < c a := by
      have h1 : G r (lpt χ a') = c a * G r (lpt χ a) := by
        conv_lhs => rw [hc]
        rw [map_sum, Finset.sum_eq_single_of_mem a ha fun b hb hba => by rw [map_smul, (hCD b hb hba).2, smul_zero],
          map_smul, smul_eq_mul]
      rw [h1] at hpos'
      exact pos_of_mul_pos_left hpos' hpos.le
    obtain ⟨K, hK⟩ : ∃ K, K = ∑ b ∈ C, |c b| := ⟨_, rfl⟩
    have hKb : ∀ b ∈ C, |c b| ≤ K := fun b hb => by
      rw [hK]; exact Finset.single_le_sum (fun i _ => abs_nonneg (c i)) hb
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKb a ha)
    have haD : a ∉ D ∨ a ∈ D := (em _).symm
    -- the point `l_{a'} + K Σ l_b`, the sum over the labels `b ≠ a'` of `D`
    have hx : ∑ b ∈ D, (if b = a' then (1 : ℝ) else K) • lpt χ b ∈ lcone χ C := by
      refine ⟨fun b => c b + if b ∈ D then K else 0, fun b hb => ?_, ?_⟩
      · beta_reduce
        have h1 := neg_abs_le (c b)
        have h2 := hKb b hb
        by_cases hba : b = a
        · subst hba; split_ifs <;> linarith
        · rw [ite_eq_left (hCD b hb hba).1]; linarith
      · have e1 : ∑ b ∈ D, (if b = a' then (1 : ℝ) else K) • lpt χ b = lpt χ a' + ∑ b ∈ D.erase a', K • lpt χ b := by
          rw [← Finset.add_sum_erase D _ ha', ite_eq_left rfl, one_smul]
          congr 1
          exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.ne_of_mem_erase hb)]
        have e2 : D.erase a' = C.filter fun b => b ∈ D := by
          ext b
          rw [Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨hDC b h2 h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨fun h => hn (h ▸ h1), h2⟩
        rw [e1, e2, Finset.sum_filter]
        conv_lhs => rw [hc]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [add_smul]
        split_ifs <;> simp
    have h1 := common hirr hD hC (fun b _ => by split_ifs <;> linarith) hx a' ha' hn
    rw [ite_eq_left rfl] at h1; norm_num at h1
  refine (Finset.eq_of_subset_of_card_le (fun b hb => ?_)
    (by rw [HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hD])).symm
  by_cases h : b = a'
  · rw [h]; exact key
  · exact hDC b hb h

/-! ### Part 10: the order and its covers -/

/-- `v` is the sortable element of the cluster `C`. -/
def Good (χ : Bicolouring cs) (C : Finset V) (v : W) : Prop :=
  IsSortable cs (cword χ) v ∧ lcone χ C = camCone cs (cword χ) v

theorem good_exists (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C : Finset V} (hC : C ∈ clusters χ) : ∃ v, Good χ C v := by
  obtain ⟨v, hv, h⟩ := exists_v χ hC
  exact ⟨v, hv, cone_eq hirr hC hv h⟩

theorem good_cham {χ : Bicolouring cs} {C : Finset V} {v : W} (h : Good χ C v) : chamber cs v ⊆ lcone χ C :=
  cham_of_pos h.2 (cam_pos χ h.1)

theorem good_least {χ : Bicolouring cs} {C : Finset V} {v w : W} (h : Good χ C v) (hw : chamber cs w ⊆ lcone χ C) :
    Inv cs v w :=
  sortable_least cs _ (cword χ) rfl (cox_cword χ).1 _ v rfl h.1 w fun r _ => pos_of_cham h.1 h.2 hw r

theorem good_unique {χ : Bicolouring cs} {C : Finset V} {v v' : W} (h : Good χ C v) (h' : Good χ C v') : v = v' :=
  inv_antisymm cs (good_least h (good_cham h')) (good_least h' (good_cham h))

theorem le_iff (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {v w : W} (hv : Good χ C v) (hw : Good χ D w) : ClusterLE χ C D ↔ Inv cs v w := by
  constructor
  · intro h γ hγ h1
    rw [inv_v hw.1 hw.2 hγ]
    exact neg_mono_le hirr h hγ ((inv_v hv.1 hv.2 hγ).1 h1)
  · intro h
    exact le_of_weak hirr χ v w h C hC D hD (good_cham hv) (good_cham hw)

theorem le_antisymm' (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C D : Finset V} (hC : C ∈ clusters χ)
    (hD : D ∈ clusters χ) (h : ClusterLE χ C D) (h' : ClusterLE χ D C) : C = D := by
  obtain ⟨v, hv⟩ := good_exists hirr hC
  obtain ⟨w, hw⟩ := good_exists hirr hD
  have e := inv_antisymm cs ((le_iff hirr hC hD hv hw).1 h) ((le_iff hirr hD hC hw hv).1 h')
  subst e
  exact cone_inj hirr hC hD (by rw [hv.2, hw.2])

theorem le_mem {χ : Bicolouring cs} {C D : Finset V} (h : ClusterLE χ C D) (hC : C ∈ clusters χ) : D ∈ clusters χ := by
  induction h with
  | refl => exact hC
  | tail _ h _ => exact h.2.1

theorem wall_ne {χ : Bicolouring cs} {C D : Finset V} (h : P6LF.flipLT χ C D) : C ≠ D := by
  obtain ⟨r, hr, _⟩ := h; exact hr.1

/-- An arrow is a cover. -/
theorem cover_of_flip (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C C' : Finset V} (hC : C ∈ clusters χ)
    (hC' : C' ∈ clusters χ) (hf : P6LF.flipLT χ C C') : Covers χ C C' := by
  refine ⟨Relation.ReflTransGen.single ⟨hC, hC', hf⟩, wall_ne hf, fun D hD h1 h2 => ?_⟩
  rcases Relation.ReflTransGen.cases_tail h2 with h3 | ⟨E, h3, hE, _, hf'⟩
  · exact Or.inr h3.symm
  left
  -- the last arrow `E → C'` of the chain starts at `C`
  have hEC : C = E := by
    obtain ⟨r, hr, hpos⟩ := hf
    obtain ⟨r', hr', hpos'⟩ := hf'
    obtain ⟨a, ha⟩ := sdiff_single hr
    obtain ⟨a', ha'⟩ := sdiff_single hr'
    obtain ⟨x', hx'⟩ := sdiff_single (wall_symm hE hC' hr')
    have haC : a ∈ C \ C' := by rw [ha]; exact Finset.mem_singleton_self a
    have haE : a' ∈ E \ C' := by rw [ha']; exact Finset.mem_singleton_self a'
    have offC : ∀ b ∈ C, b ≠ a → b ∈ C' := fun b hb hba => by
      by_contra h; exact hba (Finset.mem_singleton.1 (ha ▸ Finset.mem_sdiff.2 ⟨hb, h⟩))
    have offE : ∀ b ∈ E, b ≠ a' → b ∈ C' := fun b hb hba => by
      by_contra h; exact hba (Finset.mem_singleton.1 (ha' ▸ Finset.mem_sdiff.2 ⟨hb, h⟩))
    have z : ∀ b ∈ C, b ∈ C' → G r (lpt χ b) = 0 := fun b h1 h2 => by
      rw [F16.Glue.geometricForm_comm]; exact hr.2.2.2 b (Finset.mem_inter.2 ⟨h1, h2⟩)
    have z' : ∀ b ∈ E, b ∈ C' → G r' (lpt χ b) = 0 := fun b h1 h2 => by
      rw [F16.Glue.geometricForm_comm]; exact hr'.2.2.2 b (Finset.mem_inter.2 ⟨h1, h2⟩)
    -- `r'` is `≥ 0` on `E`, so also on `C`; and `≤ 0` on `C'`
    have p1 : ∀ b ∈ E, 0 ≤ G r' (lpt χ b) := fun b hb => by
      by_cases h : b ∈ C'
      · exact (z' b hb h).ge
      · exact (hpos' b (Finset.mem_sdiff.2 ⟨hb, h⟩)).le
    have p2 := pos_mono_le hirr (h1.trans h3) hr'.2.2.1 p1
    have n1 : ∀ b ∈ C', b ∉ E → G r' (lpt χ b) < 0 := fun b hb h =>
      (wall_opp hirr hE hC' hr' haE (Finset.mem_sdiff.2 ⟨hb, h⟩)).1 (hpos' a' haE)
    have n2 : ∀ b ∈ C', G r' (lpt χ b) ≤ 0 := fun b hb => by
      by_cases h : b ∈ E
      · exact (z' b h hb).le
      · exact (n1 b hb h).le
    have z2 : ∀ b ∈ C, b ≠ a → G r' (lpt χ b) = 0 := fun b hb hba => le_antisymm (n2 b (offC b hb hba)) (p2 b hb)
    have hra := hpos a haC
    have haC1 := (Finset.mem_sdiff.1 haC).1
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = G r' (lpt χ a) / G r (lpt χ a) := ⟨_, rfl⟩
    have e : r' = κ • r := HXP6S3Aux.eq_of_cluster_pairings hirr hC fun b hb => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hba : b = a
      · subst hba; rw [hκ, div_mul_cancel₀ _ hra.ne']
      · rw [z2 b hb hba, z b hb (offC b hb hba), mul_zero]
    have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (p2 a haC1) hra.le
    have hκp : 0 < κ := lt_of_le_of_ne hκ0 fun h => F16.Glue.root_ne_zero cs hr'.2.2.1.1 (by rw [e, ← h, zero_smul])
    have q : ∀ x, G r' x = κ * G r x := fun x => by rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine same_side hirr hC hE haC1 (fun b hb hba => ⟨?_, z b hb (offC b hb hba)⟩) hra
      (Finset.mem_sdiff.1 haE).1 (fun b hb hba => ?_) ?_
    · by_contra h; exact absurd (z2 b hb hba) (n1 b (offC b hb hba) h).ne
    · by_contra h
      have h4 := z' b hb (offE b hb hba)
      rw [q] at h4
      have h5 := (wall_opp hirr hC hC' hr haC (Finset.mem_sdiff.2 ⟨offE b hb hba, h⟩)).1 hra
      rcases mul_eq_zero.1 h4 with h6 | h6 <;> linarith
    · have h4 := hpos' a' haE
      rw [q] at h4; exact pos_of_mul_pos_right h4 hκ0
  subst hEC
  exact (le_antisymm' hirr hC hD h1 h3).symm

theorem flip_of_cover {χ : Bicolouring cs} {C C' : Finset V} (h : Covers χ C C') : P6LF.flipLT χ C C' := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases Relation.ReflTransGen.cases_head h1 with h4 | ⟨D, h4, h5⟩
  · exact absurd h4 h2
  · rcases h3 D h4.2.1 (Relation.ReflTransGen.single h4) h5 with h6 | h6
    · exact absurd h6.symm (wall_ne h4.2.2)
    · rw [← h6]; exact h4.2.2

/-- Two adjacent clusters are joined by an arrow, in one of the two directions. -/
theorem adjacent (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C C' : Finset V} (hC : C ∈ clusters χ)
    (hC' : C' ∈ clusters χ) (h : (C ∩ C').card + 1 = C.card) : P6LF.flipLT χ C C' ∨ P6LF.flipLT χ C' C := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (C \ C').card = 1 by
    have := Finset.card_sdiff_add_card_inter C C'; omega)
  have haC : a ∈ C \ C' := by rw [ha]; exact Finset.mem_singleton_self a
  obtain ⟨D, hD, r, hr, hoff⟩ := wall_at_label hC (Finset.mem_sdiff.1 haC).1
  have hint : C ∩ C' = C ∩ D := by
    rw [← Finset.sdiff_sdiff_self_left C C', ← Finset.sdiff_sdiff_self_left C D, ha, hoff]
  have hw : IsWall χ C C' r := ⟨fun e => by rw [← e, Finset.inter_self] at h; omega, h, hr.2.2.1, by rw [hint]; exact hr.2.2.2⟩
  rcases lt_or_gt_of_ne (single_wall_pair hirr hC hw ha) with h1 | h1
  · exact Or.inr ⟨r, wall_symm hC hC' hw, fun b hb => (wall_opp hirr hC hC' hw haC hb).2 h1⟩
  · refine Or.inl ⟨r, hw, fun b hb => ?_⟩
    rw [ha] at hb; rw [Finset.mem_singleton.1 hb]; exact h1

/-- A least upper bound of two clusters. -/
theorem exists_lub (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C C' : Finset V} (hC : C ∈ clusters χ)
    (hC' : C' ∈ clusters χ) : ∃ J ∈ clusters χ, ClusterLE χ C J ∧ ClusterLE χ C' J ∧
      ∀ E ∈ clusters χ, ClusterLE χ C E → ClusterLE χ C' E → ClusterLE χ J E := by
  obtain ⟨v, hv⟩ := good_exists hirr hC
  obtain ⟨v', hv'⟩ := good_exists hirr hC'
  obtain ⟨j, h1, h2, h3⟩ := weak_join cs v v'
  obtain ⟨J, hJ, hj⟩ := exists_cham hirr χ j
  refine ⟨J, hJ, le_of_weak hirr χ v j h1 C hC J hJ (good_cham hv) hj,
    le_of_weak hirr χ v' j h2 C' hC' J hJ (good_cham hv') hj, fun E hE h4 h5 => ?_⟩
  obtain ⟨u, hu⟩ := good_exists hirr hE
  exact le_of_weak hirr χ j u (h3 u ((le_iff hirr hC hE hv hu).1 h4) ((le_iff hirr hC' hE hv' hu).1 h5)) J hJ E hE hj (good_cham hu)

/-- A greatest lower bound of two clusters. -/
theorem exists_glb (hirr : F16.IsIrreducible M) {χ : Bicolouring cs} {C C' : Finset V} (hC : C ∈ clusters χ)
    (hC' : C' ∈ clusters χ) : ∃ J ∈ clusters χ, ClusterLE χ J C ∧ ClusterLE χ J C' ∧
      ∀ E ∈ clusters χ, ClusterLE χ E C → ClusterLE χ E C' → ClusterLE χ E J := by
  obtain ⟨v, hv⟩ : ∃ v : Finset V → W, ∀ C ∈ clusters χ, Good χ C (v C) := by
    refine ⟨fun C => if h : C ∈ clusters χ then (good_exists hirr h).choose else 1, fun C hC => ?_⟩
    beta_reduce
    rw [dite_eq_left hC]; exact (good_exists hirr hC).choose_spec
  obtain ⟨B0, hB0, hb⟩ := exists_cham hirr χ (1 : W)
  have bot : ∀ E ∈ clusters χ, ClusterLE χ B0 E := fun E hE =>
    le_of_weak hirr χ 1 (v E) (inv_one cs _) B0 hB0 E hE hb (good_cham (hv E hE))
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image ((clusters χ).filter fun D => ClusterLE χ D C ∧ ClusterLE χ D C')
    (fun D => cs.length (v D)) ⟨B0, Finset.mem_filter.2 ⟨hB0, bot C hC, bot C' hC'⟩⟩
  obtain ⟨hJ1, hJ2, hJ3⟩ := Finset.mem_filter.1 hJ
  refine ⟨J, hJ1, hJ2, hJ3, fun E hE h1 h2 => ?_⟩
  obtain ⟨L, hL, h3, h4, h5⟩ := exists_lub hirr hJ1 hE
  have h6 := hmax L (Finset.mem_filter.2 ⟨hL, h5 C hC hJ2 h1, h5 C' hC' hJ3 h2⟩)
  have h7 := weak_of_inv cs _ _ ((le_iff hirr hJ1 hL (hv J hJ1) (hv L hL)).1 h3)
  have h8 : v J = v L := by
    unfold WeakLE at h7
    exact inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))
  have h9 : J = L := cone_inj hirr hJ1 hL (by rw [(hv J hJ1).2, (hv L hL).2, h8])
  rw [h9]; exact h4

end HXCAMBORDAux

open F1 F16 P6V L84F CAMBORD HXCAMBORDAux in
open scoped Classical in
open private K_wall from Library.Steps.P6dom in
/-- **The order of Section 8 is the `c'`-Cambrian lattice.** -/
theorem CAMBORD.unitProof_CAMBORD : CAMBORD.UNIT_CAMBORD := by
  intro B W _ M _ _ cs hirr χ
  refine ⟨⟨cox_cword χ, ?_⟩, ?_⟩
  · have h : ∀ e, cs.wordProd (cls χ e) = χ.prod e := fun e => by
      unfold cls CoxeterSystem.wordProd F16.Bicolouring.prod
      exact (F26.Glue.noncommProd_eq_prod_toList _ _ _).symm
    unfold cword
    rw [cs.wordProd_append, h, h]
  obtain ⟨v, hv⟩ : ∃ v : Finset (B →₀ ℝ) → W, ∀ C ∈ clusters χ, Good χ C (v C) := by
    refine ⟨fun C => if h : C ∈ clusters χ then (good_exists hirr h).choose else 1, fun C hC => ?_⟩
    beta_reduce
    rw [dite_eq_left hC]; exact (good_exists hirr hC).choose_spec
  have hle : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ClusterLE χ C C' ↔ WeakLE cs (v C) (v C') := fun C hC C' hC' => by
    rw [weak_iff]; exact le_iff hirr hC hC' (hv C hC) (hv C' hC')
  have hcov : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, (Covers χ C C' ↔ P6LF.flipLT χ C C') := fun C hC C' hC' =>
    ⟨flip_of_cover, cover_of_flip hirr hC hC'⟩
  refine ⟨v, fun C hC u => ⟨fun h => good_unique h (hv C hC), fun h => h ▸ hv C hC⟩, fun u hu => ?_, hle,
    fun w => ?_,
    fun C hC => ⟨good_cham (hv C hC), fun w hw => ⟨(weak_iff cs _ _).2 (good_least (hv C hC) hw), fun u hu huw => ?_⟩⟩,
    fun C hC C' hC' => ⟨fun h => ⟨v C, v C', good_cham (hv C hC), good_cham (hv C' hC'), (hle C hC C' hC').1 h⟩, ?_⟩,
    fun C hC C' hC' => ⟨exists_lub hirr hC hC', exists_glb hirr hC hC'⟩,
    fun C hC C' hC' => ⟨hcov C hC C' hC', ?_⟩, fun C hC k => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨C, hC, h⟩ := exists_C χ hu
    have h1 : Good χ C u := ⟨hu, cone_eq hirr hC hu h⟩
    refine ⟨C, ⟨hC, good_unique (hv C hC) h1⟩, fun D hD => ?_⟩
    refine cone_inj hirr hD.1 hC ?_
    rw [(hv D hD.1).2, hD.2, h1.2]
  · obtain ⟨C, hC, h⟩ := exists_cham hirr χ w
    exact ⟨C, ⟨hC, h⟩, fun D hD => cham_unique hirr hD.1 hC hD.2 h⟩
  · obtain ⟨D, hD, h⟩ := exists_C χ hu
    have h1 : Good χ D u := ⟨hu, cone_eq hirr hD hu h⟩
    exact (weak_iff cs _ _).2 ((le_iff hirr hD hC h1 (hv C hC)).1
      (le_of_weak hirr χ u w ((weak_iff cs _ _).1 huw) D hD C hC (good_cham h1) hw))
  · rintro ⟨w, w', h1, h2, h3⟩
    exact le_of_weak hirr χ w w' ((weak_iff cs _ _).1 h3) C hC C' hC' h1 h2
  · rw [hcov C hC C' hC', hcov C' hC' C hC]
    constructor
    · exact adjacent hirr hC hC'
    · rintro (⟨r, hr, _⟩ | ⟨r, hr, _⟩)
      · exact hr.2.1
      · have h := hr.2.1
        rw [Finset.inter_comm, HXP6S3Aux.card_of_mem_clusters hC'] at h
        rw [h, HXP6S3Aux.card_of_mem_clusters hC]
  · obtain ⟨D, hD, r, hr, h1, h2⟩ := K_wall χ h
    refine ⟨D, hD, cover_of_flip hirr hC hD ⟨r, hr, fun x hx => ?_⟩, h1⟩
    rw [h1] at hx; rw [Finset.mem_singleton.1 hx]; exact h2
  · rintro ⟨D, hD, h1, h2⟩
    obtain ⟨r, hr, h3⟩ := flip_of_cover h1
    have hk : k ∈ C \ D := by rw [h2]; exact Finset.mem_singleton_self k
    exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hk).1, D, hD, r, hr, (Finset.mem_sdiff.1 hk).2, h3 k hk⟩
