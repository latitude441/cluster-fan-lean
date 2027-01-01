/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Basic
public import Library.Base016.Glue
public import Library.Base008.Main
public import Library.Base007.Main
public import Library.Base015.Main
public import Library.Base001.Main
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F16.CoxeterMatrix.geometricForm M := rfl

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricForm_eq_port (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F2.CoxGeom.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F16.CoxeterMatrix.geometricReflection M := rfl

theorem geometricReflection_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F8.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F16 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F16.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F16 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F16.parabolic cs J := rfl

theorem parabolic_eq_F8 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F8.parabolic cs J := rfl

theorem coxeterGraph_eq_F16 (M : CoxeterMatrix B) : coxeterGraph M = F16.coxeterGraph M := rfl

theorem coxeterGraph_eq_F8 (M : CoxeterMatrix B) : coxeterGraph M = F8.coxeterGraph M := rfl

theorem simpleRoot_eq_F16 (i : B) : simpleRoot i = F16.simpleRoot i := rfl

theorem simpleRoot_eq_F8 (i : B) : simpleRoot i = F8.simpleRoot i := rfl

theorem roots_eq_F16 (cs : CoxeterSystem M W) : roots cs = F16.roots cs := rfl

theorem roots_eq_F8 (cs : CoxeterSystem M W) : roots cs = F8.roots cs := rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

theorem closedChamber_eq_F8 (M : CoxeterMatrix B) : closedChamber M = F8.closedChamber M := rfl

theorem isFundamentalWeights_iff_F8 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F8.IsFundamentalWeights M ω := Iff.rfl

/-- The definition of `simpleRoot` (`Finsupp.single i 1`). -/
theorem simpleRoot_def (i : B) : simpleRoot i = Finsupp.single i (1 : ℝ) := rfl

/-- Membership in the closed chamber, unfolded. -/
theorem mem_closedChamber_iff (M : CoxeterMatrix B) (x : B →₀ ℝ) :
    x ∈ closedChamber M ↔ ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) x := Iff.rfl

/-- The definition of `IsIrreducible`. -/
theorem isIrreducible_iff (M : CoxeterMatrix B) :
    IsIrreducible M ↔ Nonempty B ∧ (coxeterGraph M).Connected := Iff.rfl

/-- The Coxeter graph's adjacency, unfolded: `i ~ j` iff `i ≠ j` and `M i j ≠ 2` (`M` is symmetric). -/
theorem coxeterGraph_adj_iff (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  rw [coxeterGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, h⟩
    · exact ⟨hij, by rwa [M.symmetric]⟩
  · rintro ⟨hij, h⟩
    exact ⟨hij, Or.inl h⟩

/-- `thetaV θ` permutes the coordinates: `(thetaV θ v) (θ i) = v i`. -/
theorem thetaV_apply_apply {B : Type*} (θ : Equiv.Perm B) (v : B →₀ ℝ) (i : B) :
    thetaV θ v (θ i) = v i := by
  simp [thetaV, Finsupp.domLCongr_apply]

end Bridges

section BridgesCx

theorem joinFace_eq_F16 {V V' : Type*} [LinearOrder V] [LinearOrder V'] (s : Finset V) (t : Finset V') :
    joinFace s t = F16.joinFace s t := rfl

theorem join_eq_F16 {V V' : Type*} [LinearOrder V] [LinearOrder V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) : join K L = F16.join K L := rfl

theorem verts_eq_F16 {V : Type*} [LinearOrder V] (X : Finset (Finset V)) : verts X = F16.verts X := rfl

theorem isSimpIsoMap_iff_F16 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (e : verts X ≃ verts Y) : IsSimpIsoMap X Y e ↔ F16.IsSimpIsoMap X Y e := Iff.rfl

theorem simpIso_iff_F16 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) : SimpIso X Y ↔ F16.SimpIso X Y := Iff.rfl

theorem imageFace_eq_F16 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (e : verts X ≃ verts Y) (s : Finset V) :
    imageFace X Y e s = F16.imageFace X Y e s := rfl

theorem joinIrreducible_iff_F16 {V : Type*} [LinearOrder V] (X : Finset (Finset V)) :
    JoinIrreducible X ↔ F16.JoinIrreducible X := Iff.rfl

theorem ridgeAdj_iff_F7 {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (F G : Finset V) :
    RidgeAdj Δ F G ↔ F7.RidgeAdj Δ F G := Iff.rfl

theorem stronglyConnected_iff_F7 {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) :
    StronglyConnected Δ ↔ F7.StronglyConnected Δ := Iff.rfl

theorem skeletonConnected_iff_F7 {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) :
    SkeletonConnected Δ ↔ F7.SkeletonConnected Δ := Iff.rfl

theorem skeletonConnected_iff_F15 {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) :
    SkeletonConnected Δ ↔ F15.SkeletonConnected Δ := Iff.rfl

end BridgesCx

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F16.Glue.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F16.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F16.Glue.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F16.Glue.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F16.Glue.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F16.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F16.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F16.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F16.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F16.Glue.geometricRepresentation_apply_injective cs w

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F16.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- Every root has `B(β, β) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F16.Glue.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F16.Glue.simpleRoot_apply_self i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F16.Glue.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F16.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F16.Glue.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F16.Glue.geometricRepresentation_mem_roots cs w hβ

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F16.Glue.simple_injective cs

/-- `orderOf (s_i s_j) = M i j`. -/
theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F16.Glue.orderOf_simple_mul_simple cs i j

theorem orderOf_simple (cs : CoxeterSystem M W) (i : B) : orderOf (cs.simple i) = 2 :=
  F16.Glue.orderOf_simple cs i

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F16.Glue.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F16.Glue.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F16.Glue.simple_mem_parabolic_iff cs

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F16.Glue.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F16.Glue.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F16.Glue.parabolic_le_iff cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F16.Glue.mem_parabolic_iff_exists_wordProd_eq cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F16.Glue.neg_mem_roots_iff cs β

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F16.Glue.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F16.Glue.conj_eq_of_root_eq cs h

/-- the root reflection `s_β` acts as `v ↦ v - 2 B(β, v) β`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F16.Glue.geometricRepresentation_conj_apply cs w i v

/-- for finite `W` the canonical form is positive definite. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F16.Glue.geometricForm_pos cs v hv

/-- for finite `W` no label is `∞` (`0`). -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F16.Glue.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F16.Glue.coxeterGraph_isAcyclic cs

theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F16.Glue.exists_bipartition cs

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((∀ i, 0 ≤ β i) ∨ (∀ i, β i ≤ 0)) ∧ ¬ ((∀ i, 0 ≤ β i) ∧ (∀ i, β i ≤ 0)) :=
  F8.root_nonneg_or_nonpos cs

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    ∀ k, 0 ≤ CoxeterSystem.geometricRepresentation cs w (simpleRoot i) k :=
  F8.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ k, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) k ≤ 0 :=
  F8.nonpos_of_length_gt cs w i h

/-- every `x` has a `W`-translate in the closed chamber. -/
theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M :=
  F8.exists_mem_closedChamber cs x

/-- if `x` and `σ(w) x` both lie in the closed chamber, then `σ(w) x = x`. -/
theorem eq_of_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F8.eq_of_mem_closedChamber cs hx hwx

/-- for `x` in the closed chamber, `σ(w) x = x` iff
`w ∈ W_{J(x)}`, `J(x) = {i : -/
theorem fix_iff_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ closedChamber M) (w : W) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔
      w ∈ parabolic cs {i | CoxeterMatrix.geometricForm M (simpleRoot i) x = 0} :=
  F8.fix_iff_mem_parabolic cs hx w

theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x)
    (hwx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x)) : w = 1 :=
  F8.eq_one_of_mem_openChamber cs hx hwx

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F8.exists_isFundamentalWeights cs

theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') :
    ω = ω' :=
  F8.isFundamentalWeights_unique cs hω hω'

/-- the pointwise fixer of `{ω_t : t ∈ T}` is `W_{B \ T}`. -/
theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F8.fixer_fundamentalWeights cs hω T w

theorem perronFrobenius_symm {n : Type*} [Fintype n] [Nonempty n] (N : Matrix n n ℝ)
    (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j)
    (hirr : (SimpleGraph.fromRel fun i j => N i j ≠ 0).Connected) :
    ∃ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
      (∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ) ∧
      ∀ u : n → ℝ, N.mulVec u = μ • u → ∃ c : ℝ, u = c • v :=
  F8.perronFrobenius_symm N hsymm hnn hirr

/-! ### Two small new lemmas (proved here) -/

/-- Distinct non-adjacent nodes have orthogonal simple roots (`M i j = 2`, `-cos (π / 2) = 0`). -/
theorem geometricForm_simpleRoot_eq_zero_of_not_adj {i j : B} (hij : i ≠ j)
    (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  have h2 : M i j = 2 := by
    by_contra hne
    exact h ((coxeterGraph_adj_iff M i j).2 ⟨hij, hne⟩)
  rw [geometricForm_simpleRoot_simpleRoot, h2]
  norm_num

theorem geometricForm_simpleRoot_neg_of_adj [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) < 0 := by
  obtain ⟨hij, hm2⟩ := (coxeterGraph_adj_iff M i j).1 h
  have hm0 : M i j ≠ 0 := coxeterMatrix_ne_zero cs i j
  have hm1 : M i j ≠ 1 := M.off_diagonal i j hij
  have hm3 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i j)
  rw [geometricForm_simpleRoot_simpleRoot]
  have hpos : 0 < π / (M i j : ℝ) := div_pos Real.pi_pos (by linarith)
  have hlt : π / (M i j : ℝ) < π / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  linarith

end F8Lemmas

section F7Lemmas

/-- for a linear isometry `g` of a finite-dimensional real inner product
space `E`, `dim E - dim ker (g - 1) - dim ker (g + 1)` is even. -/
theorem parity_finrank_ker {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (g : E →ₗᵢ[ℝ] E) :
    Even ((Module.finrank ℝ E : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (g.toLinearMap - LinearMap.id)) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (g.toLinearMap + LinearMap.id)) : ℤ)) :=
  F7.parity_finrank_ker g

end F7Lemmas

open F1

section Cx

theorem stronglyConnected_of_links {V : Type*} [LinearOrder V] (Δ : Finset (Finset V))
    (hΔ : IsComplex Δ) (hpure : IsPure Δ) (hskel : SkeletonConnected Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → StronglyConnected (link Δ {v})) : StronglyConnected Δ :=
  F7.stronglyConnected_of_links Δ hΔ hpure hskel hlk

/-- for a complex `K`, `H~_0(K; -/
theorem deg0_homology_subsingleton_iff {V : Type} [LinearOrder V] [Fintype V] (K : Finset (Finset V))
    (hK : IsComplex K) : Subsingleton (homology K 0) ↔ SkeletonConnected K :=
  F15.deg0_homology_subsingleton_iff K hK

theorem alexander_duality {V : Type*} [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) (A : Finset V) (i : ℤ) :
    Nonempty (homology (induced Δ A) i ≃ₗ[ℤ] cohomology (induced Δ Aᶜ) (d - 1 - i)) :=
  F1.alexander_duality Δ d hΔ A i

end Cx

section SI

variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]

theorem simpIso_refl (X : Finset (Finset V)) (hX : IsComplex X) : SimpIso X X :=
  F16.Glue.simpIso_refl X hX

theorem simpIso_symm (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) : SimpIso Y X :=
  F16.Glue.simpIso_symm X Y h

theorem simpIso_trans (X : Finset (Finset V)) (Y : Finset (Finset W)) (Z : Finset (Finset U))
    (h₁ : SimpIso X Y) (h₂ : SimpIso Y Z) : SimpIso X Z :=
  F16.Glue.simpIso_trans X Y Z h₁ h₂

theorem simpIso_isComplex (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    IsComplex X ↔ IsComplex Y :=
  F16.Glue.simpIso_isComplex X Y h

end SI

end Glue

end F24
