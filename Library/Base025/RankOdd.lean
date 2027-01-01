/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Glue
public import Library.Base007.Par
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

namespace RankOdd

section ParityCore

theorem parity_of_core {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (cd : InnerProductSpace.Core ℝ E) (T : E →ₗ[ℝ] E)
    (hT : ∀ x y : E, cd.inner (T x) (T y) = cd.inner x y) :
    Even ((Module.finrank ℝ E : ℤ) - (Module.finrank ℝ (LinearMap.ker (T - LinearMap.id)) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (T + LinearMap.id)) : ℤ)) := by
  letI : InnerProductSpace.Core ℝ E := cd
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore _
  exact F7.Par.parity_finrank_ker' (T.isometryOfInner hT)

/-- `parity_of_core` with the three dimensions named. -/
theorem parity_of_core_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (cd : InnerProductSpace.Core ℝ E) (T : E →ₗ[ℝ] E)
    (hT : ∀ x y : E, cd.inner (T x) (T y) = cd.inner x y) (n a b : ℕ)
    (hn : Module.finrank ℝ E = n) (ha : Module.finrank ℝ (LinearMap.ker (T - LinearMap.id)) = a)
    (hb : Module.finrank ℝ (LinearMap.ker (T + LinearMap.id)) = b) :
    Even ((n : ℤ) - (a : ℤ) - (b : ℤ)) := by
  have key := parity_of_core cd T hT
  rw [hn, ha, hb] at key
  exact key

end ParityCore

section Span

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- every `w ∈ W_K` moves every vector by an element of `V_K = span {α_k : k ∈ K}`:
`σ(w) v - v ∈ V_K` (closure induction; a generator `s_k` moves `v` by `-(2 B(α_k, v)) α_k`). -/
theorem apply_sub_mem_span (cs : CoxeterSystem M W) (K : Set B) {w : W} (hw : w ∈ parabolic cs K)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w v - v ∈ Submodule.span ℝ (simpleRoot '' K) := by
  have key : ∀ x ∈ parabolic cs K, ∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs x v - v ∈ Submodule.span ℝ (simpleRoot '' K) := by
    intro x hx
    refine Subgroup.closure_induction (p := fun x _ => ∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs x v - v ∈ Submodule.span ℝ (simpleRoot '' K))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk, rfl⟩ v
      rw [Glue.geometricRepresentation_simple_apply, sub_sub_cancel_left]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
    · intro v
      rw [Glue.geometricRepresentation_one_apply, sub_self]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy v
      rw [Glue.geometricRepresentation_mul_apply]
      have h := Submodule.add_mem _ (hx (CoxeterSystem.geometricRepresentation cs y v)) (hy v)
      rwa [sub_add_sub_cancel] at h
    · intro x _ hx v
      have h := hx (CoxeterSystem.geometricRepresentation cs x⁻¹ v)
      rw [Glue.geometricRepresentation_apply_inv_apply] at h
      have h2 := Submodule.neg_mem _ h
      rwa [neg_sub] at h2
  exact key w hw v

/-- `W_K` maps `V_K` into itself. -/
theorem apply_mem_span (cs : CoxeterSystem M W) (K : Set B) {w : W} (hw : w ∈ parabolic cs K)
    {v : B →₀ ℝ} (hv : v ∈ Submodule.span ℝ (simpleRoot '' K)) :
    CoxeterSystem.geometricRepresentation cs w v ∈ Submodule.span ℝ (simpleRoot '' K) := by
  have h := Submodule.add_mem _ (apply_sub_mem_span cs K hw v) hv
  rwa [sub_add_cancel] at h

/-- For `w ∈ W_K`, `ker (σ(w) + 1) ⊆ V_K` (`σ(w) v = -v` gives `v = -(1/2) (σ(w) v - v)`). -/
theorem ker_add_le_span (cs : CoxeterSystem M W) (K : Set B) {w : W} (hw : w ∈ parabolic cs K) :
    LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + LinearMap.id) ≤
      Submodule.span ℝ (simpleRoot '' K) := by
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hv
  have hsub := apply_sub_mem_span cs K hw v
  have hneg : CoxeterSystem.geometricRepresentation cs w v = -v := eq_neg_of_add_eq_zero_left hv
  have hv' : v = (-(1 / 2 : ℝ)) • (CoxeterSystem.geometricRepresentation cs w v - v) := by
    rw [hneg]
    module
  rw [hv']
  exact Submodule.smul_mem _ _ hsub

/-- `dim V_K = |K|` (the simple roots are linearly independent). -/
theorem finrank_span_simpleRoot (K : Finset B) :
    Module.finrank ℝ (Submodule.span ℝ (simpleRoot '' (K : Set B))) = K.card := by
  have hb0 := (Finsupp.linearIndependent_single_one ℝ B).comp (fun x : ((K : Set B)) => (x : B))
    Subtype.val_injective
  have hb : LinearIndependent ℝ (fun x : ((K : Set B)) => simpleRoot (x : B)) := hb0
  rw [Set.image_eq_range, finrank_span_eq_card hb]
  exact Fintype.card_coe K

end Span

section Core

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W`, the form `B(-, -)` restricted to a submodule `V` of `B →₀ ℝ` is an inner product
(symmetric: `Glue.geometricForm_comm`; positive definite: `Glue.geometricForm_pos`). -/
noncomputable def formCore [Finite W] (cs : CoxeterSystem M W) (V : Submodule ℝ (B →₀ ℝ)) :
    InnerProductSpace.Core ℝ V where
  inner x y := CoxeterMatrix.geometricForm M (x : B →₀ ℝ) (y : B →₀ ℝ)
  conj_inner_symm x y := by
    show (starRingEnd ℝ) (CoxeterMatrix.geometricForm M (y : B →₀ ℝ) (x : B →₀ ℝ)) =
      CoxeterMatrix.geometricForm M (x : B →₀ ℝ) (y : B →₀ ℝ)
    rw [conj_trivial]
    exact Glue.geometricForm_comm (y : B →₀ ℝ) (x : B →₀ ℝ)
  re_inner_nonneg x := by
    show 0 ≤ CoxeterMatrix.geometricForm M (x : B →₀ ℝ) (x : B →₀ ℝ)
    by_cases hx : (x : B →₀ ℝ) = 0
    · simp [hx]
    · exact (Glue.geometricForm_pos cs _ hx).le
  add_left x y z := by
    show CoxeterMatrix.geometricForm M ((x + y : V) : B →₀ ℝ) (z : B →₀ ℝ) =
      CoxeterMatrix.geometricForm M (x : B →₀ ℝ) (z : B →₀ ℝ) +
        CoxeterMatrix.geometricForm M (y : B →₀ ℝ) (z : B →₀ ℝ)
    rw [Submodule.coe_add, map_add, LinearMap.add_apply]
  smul_left x y r := by
    show CoxeterMatrix.geometricForm M ((r • x : V) : B →₀ ℝ) (y : B →₀ ℝ) =
      (starRingEnd ℝ) r * CoxeterMatrix.geometricForm M (x : B →₀ ℝ) (y : B →₀ ℝ)
    rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]
  definite x hx := by
    have hx' : CoxeterMatrix.geometricForm M (x : B →₀ ℝ) (x : B →₀ ℝ) = 0 := hx
    by_contra hne
    have hx0 : (x : B →₀ ℝ) ≠ 0 := fun h => hne ((Submodule.coe_eq_zero).mp h)
    exact (Glue.geometricForm_pos cs _ hx0).ne' hx'

end Core

section OddOfEmbedding

/-- `E` embeds into `F` by an injective `ι`, `T` on `E` is the restriction of `S` on `F`
(`ι ∘ T = S ∘ ι`) and preserves the inner product `cd`, `ker (S + 1)` lies in the image of `ι`, `T` has no nonzero
fixed vector and `dim ker (S + 1) = 1`; -/
theorem odd_of_embedding {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (cd : InnerProductSpace.Core ℝ E) (ι : E →ₗ[ℝ] F)
    (hι : Function.Injective ι) (S : F →ₗ[ℝ] F) (T : E →ₗ[ℝ] E) (hTι : ∀ x, ι (T x) = S (ι x))
    (hT : ∀ x y : E, cd.inner (T x) (T y) = cd.inner x y)
    (hrange : ∀ v, v ∈ LinearMap.ker (S + LinearMap.id) → ∃ x, ι x = v)
    (hfix : ∀ x, T x = x → x = 0)
    (hneg : Module.finrank ℝ (LinearMap.ker (S + LinearMap.id)) = 1)
    (n : ℕ) (hn : Module.finrank ℝ E = n) : Odd n := by
  have hE : FiniteDimensional ℝ E := FiniteDimensional.of_injective ι hι
  have h2 : Module.finrank ℝ (LinearMap.ker (T - LinearMap.id)) = 0 := by
    have hbot : LinearMap.ker (T - LinearMap.id) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
      exact hfix x hx
    rw [hbot, finrank_bot]
  have h3 : Module.finrank ℝ (LinearMap.ker (T + LinearMap.id)) = 1 := by
    have hmap : (LinearMap.ker (T + LinearMap.id)).map ι = LinearMap.ker (S + LinearMap.id) := by
      apply le_antisymm
      · rintro v ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hx
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, ← hTι, ← map_add ι, hx, map_zero]
      · intro v hv
        obtain ⟨x, rfl⟩ := hrange v hv
        refine ⟨x, ?_, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hv
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
        apply hι
        rw [map_add, hTι, map_zero]
        exact hv
    rw [← hmap] at hneg
    rw [← hneg]
    exact (Submodule.equivMapOfInjective ι hι _).finrank_eq
  have hpar := parity_of_core_eq cd T hT n 0 1 hn h2 h3
  rcases Nat.even_or_odd n with he | ho
  · exfalso
    obtain ⟨r, hr⟩ := hpar
    obtain ⟨a, ha⟩ := he
    omega
  · exact ho

end OddOfEmbedding

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, a
finite set `K` of nodes (connected or not: the proof does not use connectedness) and `g ∈ W_K` with no nonzero
fixed vector in `V_K = span {α_k : k ∈ K}` and `dim ker (σ(g) + 1) = 1` on `V`: `|K|` is odd. -/
theorem rankOdd [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {g : W} (hg : g ∈ parabolic cs (K : Set B))
    (hfix : ∀ v ∈ Submodule.span ℝ (simpleRoot '' (K : Set B)),
      CoxeterSystem.geometricRepresentation cs g v = v → v = 0)
    (hneg : Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs g + LinearMap.id)) = 1) :
    Odd K.card := by
  have hB : Finite B := Glue.finite_index cs
  have hmaps : ∀ v ∈ Submodule.span ℝ (simpleRoot '' (K : Set B)),
      CoxeterSystem.geometricRepresentation cs g v ∈ Submodule.span ℝ (simpleRoot '' (K : Set B)) :=
    fun v hv => apply_mem_span cs (K : Set B) hg hv
  exact odd_of_embedding (formCore cs (Submodule.span ℝ (simpleRoot '' (K : Set B))))
    (Submodule.span ℝ (simpleRoot '' (K : Set B))).subtype Subtype.val_injective
    (CoxeterSystem.geometricRepresentation cs g)
    ((CoxeterSystem.geometricRepresentation cs g).restrict hmaps) (fun _ => rfl)
    (fun x y => Glue.geometricForm_geometricRepresentation cs g (x : B →₀ ℝ) (y : B →₀ ℝ))
    (fun v hv => ⟨⟨v, ker_add_le_span cs (K : Set B) hg hv⟩, rfl⟩)
    (fun x hx => (Submodule.coe_eq_zero).mp (hfix x x.2 (congrArg Subtype.val hx)))
    hneg K.card (finrank_span_simpleRoot K)

end Exports

end RankOdd

end F25
