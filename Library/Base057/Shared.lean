/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base057.Basic
public import Library.Base016.Glue
public import Library.Base025.Main
public import Library.Base031.MainOpt
public import Library.Base013.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F57

namespace Shared

open F16

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_uVX_iff (cs : CoxeterSystem M W) (u : W) (X : Set B) (x : B →₀ ℝ) :
    x ∈ uVX cs u X ↔ ∃ y ∈ VX X, CoxeterSystem.geometricRepresentation cs u y = x := by
  unfold uVX
  exact Submodule.mem_map

/-- `1 V_X = V_X`. -/
theorem uVX_one (cs : CoxeterSystem M W) (X : Set B) : uVX cs 1 X = VX X := by
  ext x
  rw [mem_uVX_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact hy
  · intro hx
    exact ⟨x, hx, F16.Glue.geometricRepresentation_one_apply cs x⟩

/-- `(u w) V_X = σ(u) (w V_X)`. -/
theorem uVX_mul (cs : CoxeterSystem M W) (u w : W) (X : Set B) :
    uVX cs (u * w) X = (uVX cs w X).map (CoxeterSystem.geometricRepresentation cs u) := by
  ext x
  rw [mem_uVX_iff, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨CoxeterSystem.geometricRepresentation cs w y, (mem_uVX_iff cs w X _).2 ⟨y, hy, rfl⟩,
      (F16.Glue.geometricRepresentation_mul_apply cs u w y).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (mem_uVX_iff cs w X z).1 hz
    exact ⟨y, hy, F16.Glue.geometricRepresentation_mul_apply cs u w y⟩

/-- `u V_X` is the span of the frame roots `σ(u) α_j`, `j ∈ X`. -/
theorem uVX_eq_span (cs : CoxeterSystem M W) (u : W) (X : Set B) :
    uVX cs u X =
      Submodule.span ℝ ((fun j => CoxeterSystem.geometricRepresentation cs u (simpleRoot j)) '' X) := by
  unfold uVX VX
  rw [Submodule.map_span, Set.image_image]

/-- `x ∈ V_X` iff every coordinate of `x` outside `X` vanishes. -/
theorem mem_VX_iff (X : Set B) (x : B →₀ ℝ) : x ∈ VX X ↔ ∀ k, k ∉ X → x k = 0 := by
  unfold VX
  have h : simpleRoot '' X = (fun k => Finsupp.single k (1 : ℝ)) '' X := rfl
  rw [h, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported']

/-- `x ∈ V_{S - i}` iff the `i`-th coordinate of `x` vanishes. -/
theorem mem_VX_compl_singleton_iff (i : B) (x : B →₀ ℝ) : x ∈ VX ({i}ᶜ : Set B) ↔ x i = 0 := by
  rw [mem_VX_iff]
  constructor
  · intro h
    exact h i (by simp)
  · intro h k hk
    have hki : k = i := by simpa using hk
    rw [hki]
    exact h

/-- `V_X` is monotone in `X`. -/
theorem VX_mono {X Y : Set B} (h : X ⊆ Y) : VX X ≤ VX Y :=
  Submodule.span_mono (Set.image_mono h)

/-- `α_j ∈ V_X` for `j ∈ X`. -/
theorem simpleRoot_mem_VX {X : Set B} {j : B} (hj : j ∈ X) : simpleRoot j ∈ VX X :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- The frame root `σ(u) α_j` lies in `u V_X` for `j ∈ X`. -/
theorem frame_mem_uVX (cs : CoxeterSystem M W) (u : W) {X : Set B} {j : B} (hj : j ∈ X) :
    CoxeterSystem.geometricRepresentation cs u (simpleRoot j) ∈ uVX cs u X :=
  (mem_uVX_iff cs u X _).2 ⟨simpleRoot j, simpleRoot_mem_VX hj, rfl⟩

/-- The frame root `σ(u) α_j` is a root. -/
theorem frame_mem_roots (cs : CoxeterSystem M W) (u : W) (j : B) :
    CoxeterSystem.geometricRepresentation cs u (simpleRoot j) ∈ roots cs :=
  F16.Glue.geometricRepresentation_mem_roots cs u (F16.Glue.simpleRoot_mem_roots cs j)

/-- `Fix(-v)`: `x ∈ negFix cs v` iff `σ(v) x = -x` (the kernel of `σ(v) + id`, NOT of `σ(v) - id`). -/
theorem mem_negFix_iff (cs : CoxeterSystem M W) (v : W) (x : B →₀ ℝ) :
    x ∈ negFix cs v ↔ CoxeterSystem.geometricRepresentation cs v x = -x := by
  unfold negFix
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]

/-- `B(σ(u) α_j, σ(u) α_j) = 1`. -/
theorem form_frame_self (cs : CoxeterSystem M W) (u : W) (j : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs u (simpleRoot j))
      (CoxeterSystem.geometricRepresentation cs u (simpleRoot j)) = 1 :=
  F16.Glue.geometricForm_root_self cs u j

/-- Frame roots of one colour class are pairwise orthogonal: `B(σ(u) α_j, σ(u) α_k) = 0` for `j ≠ k` of one colour. -/
theorem form_frame_ne (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W) {j k : B} (hjk : j ≠ k)
    (h : χ.colour j = χ.colour k) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs u (simpleRoot j))
      (CoxeterSystem.geometricRepresentation cs u (simpleRoot k)) = 0 := by
  rw [F16.Glue.geometricForm_geometricRepresentation]
  exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hjk h

/-- The frame roots `σ(u) α_j`, `j ∈ X`, are linearly independent (any `X`). -/
theorem frame_linearIndependent (cs : CoxeterSystem M W) (u : W) (X : Set B) :
    LinearIndependent ℝ (fun j : X => CoxeterSystem.geometricRepresentation cs u (simpleRoot (j : B))) := by
  have h0 : LinearIndependent ℝ (fun j : X => simpleRoot (j : B)) :=
    (Finsupp.linearIndependent_single_one (ι := B) (R := ℝ)).comp (fun j : X => (j : B)) Subtype.val_injective
  exact h0.map' (CoxeterSystem.geometricRepresentation cs u)
    (LinearMap.ker_eq_bot.mpr (F16.Glue.geometricRepresentation_apply_injective cs u))

/-- `dim (u V_X) = |X|`. -/
theorem finrank_uVX [Fintype B] (cs : CoxeterSystem M W) (u : W) (X : Set B) :
    Module.finrank ℝ ↥(uVX cs u X) = X.ncard := by
  classical
  rw [uVX_eq_span, Set.image_eq_range, finrank_span_eq_card (frame_linearIndependent cs u X),
    Set.fintypeCard_eq_ncard]

/-- The reflection formula: -/
theorem reflection_apply (cs : CoxeterSystem M W) (w : W) (i : B) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) x =
      x - (2 * CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) x) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F16.Glue.geometricRepresentation_conj_apply cs w i x

/-- The reflection formula at a simple reflection: -/
theorem simple_apply (cs : CoxeterSystem M W) (i : B) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) x =
      x - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) x) • simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_apply cs i x

/-- `W_X ≤ W_Y` for `X ⊆ Y`. -/
theorem parabolic_mono (cs : CoxeterSystem M W) {X Y : Set B} (h : X ⊆ Y) :
    parabolic cs X ≤ parabolic cs Y :=
  (F16.Glue.parabolic_le_iff cs).2 fun _ hi => F16.Glue.simple_mem_parabolic cs (h hi)

/-- `w ∈ W_X` moves every vector inside `V_X`: -/
theorem apply_sub_mem_VX (cs : CoxeterSystem M W) {X : Set B} {w : W} (hw : w ∈ parabolic cs X)
    (x : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs w x - x ∈ VX X := by
  rw [mem_VX_iff]
  intro k hk
  have h : CoxeterSystem.geometricRepresentation cs w x k = x k :=
    F25.Glue.parabolic_apply_apply_of_notMem (J := X) cs hw hk x
  rw [Finsupp.sub_apply, h, sub_self]

/-- `W_X` preserves `V_X`. -/
theorem apply_mem_VX (cs : CoxeterSystem M W) {X : Set B} {w : W} (hw : w ∈ parabolic cs X)
    {x : B →₀ ℝ} (hx : x ∈ VX X) : CoxeterSystem.geometricRepresentation cs w x ∈ VX X := by
  have h := (VX X).add_mem (apply_sub_mem_VX cs hw x) hx
  rwa [sub_add_cancel] at h

/-- `u V_X ≤ V_K` for `u ∈ W_K` and `X ⊆ K`. -/
theorem uVX_le_VX (cs : CoxeterSystem M W) {K X : Set B} {u : W} (hu : u ∈ parabolic cs K) (hX : X ⊆ K) :
    uVX cs u X ≤ VX K := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_uVX_iff cs u X x).1 hx
  exact apply_mem_VX cs hu (VX_mono hX hy)

/-- L-B: `Fix(-v) ≤ V_K` for `v ∈ W_K`. -/
theorem negFix_le_VX (cs : CoxeterSystem M W) {K : Set B} {v : W} (hv : v ∈ parabolic cs K) :
    negFix cs v ≤ VX K := by
  intro x hx
  rw [mem_negFix_iff] at hx
  rw [mem_VX_iff]
  intro k hk
  have h : CoxeterSystem.geometricRepresentation cs v x k = x k :=
    F25.Glue.parabolic_apply_apply_of_notMem (J := K) cs hv hk x
  rw [hx, Finsupp.neg_apply] at h
  linarith

theorem apply_eq_self_of_orth (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ}
    (hJ : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) {w : W} (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F25.Glue.apply_eq_self_of_mem_parabolic cs hJ hw

/-- the roots in `V_J` are the `σ(u) α_j`, `u ∈ W_J`,
`j ∈ J`. -/
theorem parSub [Finite W] (cs : CoxeterSystem M W) (J : Set B) :
    {β | β ∈ roots cs ∧ β ∈ VX J} =
      {β | ∃ u ∈ parabolic cs J, ∃ j ∈ J, CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β} :=
  F31.parSub cs J

/-- the pointwise fixer of a subspace `U` is generated by the
reflections along the roots orthogonal to `U`. -/
theorem fixer_subspace [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (w : W) :
    (∀ u ∈ U, CoxeterSystem.geometricRepresentation cs w u = u) ↔
      w ∈ Subgroup.closure {t : W | ∃ β ∈ roots cs, IsRootReflection cs β t ∧
        ∀ u ∈ U, CoxeterMatrix.geometricForm M β u = 0} :=
  F25.fixer_subspace cs U w

/-- the pointwise stabiliser of a finite set is `v⁻¹ W_L v`. -/
theorem stabFin [Finite W] (cs : CoxeterSystem M W) (s : Finset (B →₀ ℝ)) :
    ∃ (v : W) (L : Set B), ∀ w : W,
      (∀ p ∈ s, CoxeterSystem.geometricRepresentation cs w p = p) ↔ v * w * v⁻¹ ∈ parabolic cs L :=
  F25.stabFin cs s

/-- the `J`-dominant cone written out. -/
theorem pfd_exists [Finite W] (cs : CoxeterSystem M W) (J : Set B) (x : B →₀ ℝ) :
    ∃ w ∈ parabolic cs J, ∀ j ∈ J,
      0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs w x) :=
  F25.pfd_exists cs J x

theorem pfd_unique [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) x) (hw : w ∈ parabolic cs J)
    (hwx : ∀ j ∈ J,
      0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs w x)) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F25.pfd_unique cs hx hw hwx

theorem pfd_stab [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) x) (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔
      w ∈ parabolic cs (J ∩ {k | CoxeterMatrix.geometricForm M (simpleRoot k) x = 0}) :=
  F25.pfd_stab cs hx hw

/-- the closed chambers written out. -/
theorem stab2 [Finite W] (cs : CoxeterSystem M W) (p q : B →₀ ℝ) :
    ∃ v : W, (∀ j, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs v p)) ∧
      (∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs v p) = 0 →
        0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs v q)) ∧
      ∀ w : W, (CoxeterSystem.geometricRepresentation cs w p = p ∧ CoxeterSystem.geometricRepresentation cs w q = q ↔
        v * w * v⁻¹ ∈ parabolic cs
          ({k | CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs v p) = 0} ∩
            {k | CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs v q) = 0})) := by
  obtain ⟨v, h1, h2, h3⟩ := F25.stab2 cs p q
  exact ⟨v, fun j => h1 j (Set.mem_univ j), fun j hj => h2 j hj, h3⟩

/-- `B(α_j, ω_i) = δ_ij`. -/
theorem exists_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 :=
  F25.Glue.exists_isFundamentalWeights cs

theorem form_fundamentalWeight [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (x : B →₀ ℝ) (t : B) : CoxeterMatrix.geometricForm M x (ω t) = x t :=
  F25.Glue.form_omega M hω x t

theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F25.Glue.fixer_fundamentalWeights cs hω T w

/-- `W_K` is a Coxeter system on `K` with the
restricted matrix, simple reflections `s_i` (`i ∈ K`) and the restricted length. -/
theorem parabolicCoxeter (cs : CoxeterSystem M W) (K : Set B) :
    ∃ cs' : CoxeterSystem (F13.restrictMatrix M K) (parabolic cs K),
      (∀ i : K, ((cs'.simple i : parabolic cs K) : W) = cs.simple (i : B)) ∧
        ∀ w : parabolic cs K, cs'.length w = cs.length (w : W) :=
  F13.parabolicCoxeter_fact cs K

end Exports

end Shared

end F57
