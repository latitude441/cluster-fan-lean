/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Basic
public import Library.Base008.Main
public import Library.Base016.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25.Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F8.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F8 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F8.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F8 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F8.parabolic cs J := rfl

theorem isLongest_iff_F8 (cs : CoxeterSystem M W) (K : Set B) (u : W) :
    IsLongest cs K u ↔ F8.IsLongest cs K u := Iff.rfl

theorem simpleRoot_eq_F8 (i : B) : simpleRoot i = F8.simpleRoot i := rfl

theorem roots_eq_F8 (cs : CoxeterSystem M W) : roots cs = F8.roots cs := rfl

theorem isRootReflection_iff_F8 (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) :
    IsRootReflection cs β t ↔ F8.IsRootReflection cs β t := Iff.rfl

theorem coxeterGraph_eq_F8 (M : CoxeterMatrix B) : coxeterGraph M = F8.coxeterGraph M := rfl

theorem wallIndices_eq_F8 (M : CoxeterMatrix B) (x : B →₀ ℝ) : wallIndices M x = F8.wallIndices M x := rfl

theorem isFundamentalWeights_iff_F8 [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) :
    IsFundamentalWeights M ω ↔ F8.IsFundamentalWeights M ω := Iff.rfl

theorem closedChamberOn_univ_eq_F8 (M : CoxeterMatrix B) :
    closedChamberOn M Set.univ = F8.closedChamber M := by
  ext x
  exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

theorem geometricForm_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F16.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F16 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F16.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F16 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F16.parabolic cs J := rfl

theorem coxeterGraph_eq_F16 (M : CoxeterMatrix B) : coxeterGraph M = F16.coxeterGraph M := rfl

theorem simpleRoot_eq_F16 (i : B) : simpleRoot i = F16.simpleRoot i := rfl

theorem roots_eq_F16 (cs : CoxeterSystem M W) : roots cs = F16.roots cs := rfl

theorem isRootReflection_iff_F16 (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) :
    IsRootReflection cs β t ↔ F16.IsRootReflection cs β t := Iff.rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF16 {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF16_toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF16 (toF16 χ) = χ := rfl

theorem toF16_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF16 χ).colour = χ.colour := rfl

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

theorem coxElt_eq [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    coxElt χ = χ.prod true * χ.prod false := rfl

end Bridges

theorem xv_eq_F16 {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [Fintype B]
    (χ : Bicolouring cs) (a : B →₀ ℝ) : xv χ a = F16.xv (toF16 χ) a := rfl

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F8.Bridge.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F8.Bridge.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_simpleRoot cs i

/-- (I) `σ` preserves `B` (form invariance). -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F8.Bridge.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F8.Bridge.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F8.Bridge.geometricRepresentation_apply_injective cs w

/-- `B(σ(w) u, v) = B(u, σ(w⁻¹) v)` (adjoint form of the invariance). -/
theorem geometricForm_geometricRepresentation_left (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u) v =
      CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs w⁻¹ v) := by
  conv_lhs => rw [← geometricRepresentation_apply_inv_apply cs w v]
  exact geometricForm_geometricRepresentation cs w u _

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.Bridge.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- `B(σ w α_i, σ w α_i) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F8.Bridge.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F8.Bridge.simpleRoot_apply_self i

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := F8.Inv.simpleRoot_apply_of_ne h

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F8.Bridge.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F8.Bridge.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F8.Bridge.geometricRepresentation_mem_roots cs w hβ

/-- `-σ(w) α_i` is a root (it is `σ(w s_i) α_i`). -/
theorem neg_mem_roots_of (cs : CoxeterSystem M W) (w : W) (i : B) :
    -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs :=
  F8.Roots.neg_mem_roots_of cs w i

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F8.Bridge.simple_injective cs

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F8.Bridge.orderOf_simple_mul_simple cs i j

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F8.Bridge.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F8.Bridge.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F8.Bridge.simple_mem_parabolic_iff cs

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F8.Bridge.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F8.Bridge.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F8.Bridge.parabolic_le_iff cs

/-- `W_J ≤ W_K` for `J ⊆ K`. -/
theorem parabolic_mono (cs : CoxeterSystem M W) {J K : Set B} (h : J ⊆ K) : parabolic cs J ≤ parabolic cs K :=
  (parabolic_le_iff cs).2 fun _ hi => simple_mem_parabolic cs (h hi)

/-- `W_J` is the set of products of words in the letters of `J`. -/
theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F8.Bridge.mem_parabolic_iff_exists_wordProd_eq cs

theorem exists_isReduced_wordProd_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F8.Bridge.exists_isReduced_wordProd_eq_of_mem_parabolic cs hw

theorem existsUnique_isLongest [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    ∃! u : W, IsLongest cs K u :=
  F8.Bridge.existsUnique_isLongest cs K

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((∀ i, 0 ≤ β i) ∨ ∀ i, β i ≤ 0) ∧ ¬ ((∀ i, 0 ≤ β i) ∧ ∀ i, β i ≤ 0) :=
  F8.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F8.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    ∀ j, 0 ≤ CoxeterSystem.geometricRepresentation cs w (simpleRoot i) j :=
  F8.nonneg_of_length_lt cs w i h

/-- a right descent `i` of `w` makes `σ(w) α_i`
nonpositive. -/
theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ j, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) j ≤ 0 :=
  F8.nonpos_of_length_gt cs w i h

/-- `σ` is faithful. -/
theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F8.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F8.conj_eq_of_root_eq cs h

/-- `σ(w s_i w⁻¹)` is the reflection along `β = σ(w) α_i`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.geometricRepresentation_conj_apply cs w i v

/-- for finite `W`, `B(v, v) > 0` for `v ≠ 0`. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F8.geometricForm_pos cs v hv

/-- for finite `W` every entry of `M` is `≠ 0`. -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F8.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F8.coxeterGraph_isAcyclic cs

/-- a bipartition into two classes of pairwise commuting simple reflections. -/
theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F8.exists_bipartition cs

/-- every `x` has a `W`-translate in `C̄ = C̄_univ`. -/
theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M Set.univ := by
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber cs x
  exact ⟨w, fun i _ => hw i⟩

/-- if `x` and `σ(w) x` lie in `C̄`, then `σ(w) x = x`. -/
theorem eq_of_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M Set.univ)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M Set.univ) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F8.eq_of_mem_closedChamber cs (fun i => hx i (Set.mem_univ i)) (fun i => hwx i (Set.mem_univ i))

/-- Steinberg / Chevalley: for `x ∈ C̄`, `σ(w) x = x` iff `w ∈ W_{J(x)}`. -/
theorem fix_iff_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ closedChamberOn M Set.univ) (w : W) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (wallIndices M x) :=
  F8.fix_iff_mem_parabolic cs (fun i => hx i (Set.mem_univ i)) w

/-- `σ(w)` maps a point of the open chamber into the open chamber only for `w = 1`. -/
theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x)
    (hwx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x)) : w = 1 :=
  F8.eq_one_of_mem_openChamber cs hx hwx

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F8.exists_isFundamentalWeights cs

theorem isFundamentalWeights_unique [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω ω' : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hω' : IsFundamentalWeights M ω') : ω = ω' :=
  F8.isFundamentalWeights_unique cs hω hω'

/-- the pointwise fixer of `{ω_t : t ∈ T}` is `W_{B \ T}`. -/
theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ :=
  F8.fixer_fundamentalWeights cs hω T w

theorem form_self_of_mem_roots (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterMatrix.geometricForm M β β = 1 :=
  F8.Roots.form_self_of_mem_roots cs hβ

theorem eq_one_or_eq_neg_one_of_eq_smul (cs : CoxeterSystem M W) {β γ : B →₀ ℝ}
    (hβ : β ∈ roots cs) (hγ : γ ∈ roots cs) {c : ℝ} (h : β = c • γ) : c = 1 ∨ c = -1 :=
  F8.Roots.eq_one_or_eq_neg_one_of_eq_smul cs hβ hγ h

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : ∀ j, 0 ≤ β j) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i :=
  F8.Inv.eq_simpleRoot_of_support cs hβ hnn i hsupp

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v :=
  F8.Inv.simple_apply_simple_apply cs i v

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F8.Inv.simple_apply_apply_of_ne cs i v h

theorem simple_apply_of_form_eq_zero (cs : CoxeterSystem M W) {i : B} {x : B →₀ ℝ}
    (h : CoxeterMatrix.geometricForm M (simpleRoot i) x = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) x = x :=
  F8.CH.simple_apply_of_form_eq_zero cs h

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F8.CH.form_eq_sum (M := M) v x

theorem form_nonpos_of_nonpos {v x : B →₀ ℝ} (hv : ∀ i, v i ≤ 0) (hx : x ∈ closedChamberOn M Set.univ) :
    CoxeterMatrix.geometricForm M v x ≤ 0 :=
  F8.CH.form_nonpos_of_isNonpos hv (fun i => hx i (Set.mem_univ i))

theorem apply_coord_eq_sum (f : Module.End ℝ (B →₀ ℝ)) (v : B →₀ ℝ) (l : B) :
    f v l = ∑ k ∈ v.support, v k * f (simpleRoot k) l :=
  F8.Roots.apply_coord_eq_sum f v l

theorem geometricForm_sum_sum (S : Finset B) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) =
      ∑ k ∈ S, ∑ l ∈ S, -cos (π / M k l) :=
  F8.PD.geometricForm_sum_sum (M := M) S

theorem sum_simpleRoot_ne_zero {S : Finset B} {k : B} (hk : k ∈ S) :
    (∑ l ∈ S, simpleRoot l) ≠ 0 :=
  F8.PD.sum_simpleRoot_ne_zero hk

/-- if every vertex of `S` has two distinct neighbours in `S`, then
`B(Σ_S α, Σ_S α) ≤ 0`. -/
theorem geometricForm_sum_nonpos (S : Finset B)
    (hS : ∀ k ∈ S, ∃ x y : B, x ≠ y ∧ x ∈ S ∧ y ∈ S ∧
      (coxeterGraph M).Adj k x ∧ (coxeterGraph M).Adj k y) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) ≤ 0 :=
  F8.PD.geometricForm_sum_nonpos (M := M) S hS

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F8.PD.coxeterGraph_adj_iff

theorem gram_of_eq_zero {k l : B} (h : M k l = 0) : -cos (π / M k l) = -1 := F8.PD.gram_of_eq_zero h

theorem gram_diag (k : B) : -cos (π / M k k) = 1 := F8.PD.gram_diag k

theorem gram_nonpos {k l : B} (hkl : k ≠ l) : -cos (π / M k l) ≤ 0 := F8.PD.gram_nonpos hkl

theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) : -cos (π / M k l) ≤ -1 / 2 :=
  F8.PD.gram_le_neg_half hkl h2

end F8Lemmas

/-! ## 3. Small new lemmas (own proofs, or copied by text where marked) -/

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `C̄_J` membership, unfolded (FaithfulDefs `mem_chamberOn`). -/
theorem mem_closedChamberOn_iff (J : Set B) (x : B →₀ ℝ) :
    x ∈ closedChamberOn M J ↔ ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) x := Iff.rfl

/-- `C̄_∅ = V` (FaithfulDefs `chamberOn_empty`). -/
theorem closedChamberOn_empty : closedChamberOn M (∅ : Set B) = Set.univ := by
  ext x
  simp [closedChamberOn]

/-- `C̄_K ⊆ C̄_J` for `J ⊆ K`. -/
theorem closedChamberOn_anti {J K : Set B} (h : J ⊆ K) : closedChamberOn M K ⊆ closedChamberOn M J :=
  fun _ hx j hj => hx j (h hj)

/-- `W_J` moves only the coordinates in `J`: `(σ(w) v)_i = v_i` for `w ∈ W_J` and `i ∉ J`. -/
theorem parabolic_apply_apply_of_notMem (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) {i : B} (hi : i ∉ J) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w v i = v i := by
  have key : ∀ x ∈ parabolic cs J, ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs x v i = v i := by
    intro x hx
    refine Subgroup.closure_induction (p := fun x _ => ∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs x v i = v i) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩ v
      exact simple_apply_apply_of_ne cs j v (fun h => hi (h ▸ hj))
    · intro v
      rw [geometricRepresentation_one_apply]
    · intro x y _ _ hx hy v
      rw [geometricRepresentation_mul_apply, hx, hy]
    · intro x _ hx v
      have h := hx (CoxeterSystem.geometricRepresentation cs x⁻¹ v)
      rw [geometricRepresentation_apply_inv_apply] at h
      exact h.symm
  exact key w hw v

theorem apply_eq_self_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ}
    (hJ : ∀ j ∈ J, CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) {w : W} (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  (F8.CH.mem_fixSubgroup cs).1 (F8.CH.parabolic_le_fixSubgroup cs hJ hw)

/-- The `i`-th coordinate of `σ(s_i) v` is `v_i - 2 B(α_i, v)`. -/
theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  rw [geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot_apply_self,
    smul_eq_mul, mul_one]

/-- `M i j = 2` gives `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_of_eq_two {i j : B} (h : M i j = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  simp [Real.cos_pi_div_two]

/-- `M i j = 3` gives `B(α_i, α_j) = -1/2`. -/
theorem geometricForm_simpleRoot_of_eq_three {i j : B} (h : M i j = 3) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2) := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  push_cast
  rw [Real.cos_pi_div_three]

/-- Off the diagonal, `B(α_i, α_j) ≤ 0`. -/
theorem geometricForm_simpleRoot_nonpos {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_nonpos hij

/-- On an edge (`i ≠ j`, `M i j ≠ 2`), `B(α_i, α_j) ≤ -1/2`. -/
theorem geometricForm_simpleRoot_le_neg_half {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 := by
  rw [geometricForm_simpleRoot_simpleRoot]
  exact gram_le_neg_half hij h2

/-- Two distinct non-adjacent nodes have the label `2`. -/
theorem eq_two_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) : M i j = 2 := by
  by_contra h2
  exact h (coxeterGraph_adj_iff.mpr ⟨hij, h2⟩)

/-- Distinct non-adjacent nodes have orthogonal simple roots. -/
theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (eq_two_of_not_adj hij h)

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [(χ.comm i j h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd : M i j ∣ 2 := by
    rw [← orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact absurd h1 (M.off_diagonal i j hij)
  · exact h1

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (coxeterMatrix_eq_two_of_colour_eq χ hij h)

theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j := by
  intro hc
  have hij : i ≠ j := (coxeterGraph M).ne_of_adj h
  have h2 := coxeterMatrix_eq_two_of_colour_eq χ hij hc
  rcases (SimpleGraph.fromRel_adj _ i j).mp h with ⟨-, h' | h'⟩
  · exact h' h2
  · exact h' (by rw [M.symmetric]; exact h2)

theorem noncommProd_mul_self_of_forall {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f)) (hf : ∀ i ∈ s, f i * f i = 1) :
    s.noncommProd f comm * s.noncommProd f comm = 1 := by
  rw [← Finset.noncommProd_mul_distrib f f comm comm comm,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun x hx => by simpa using hf x hx), one_pow]

/-- A colour-class product is an involution: -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold Bicolouring.prod
  exact noncommProd_mul_self_of_forall _ _ _ (fun i _ => cs.simple_mul_simple_self i)

/-- `(χ.prod b)⁻¹ = χ.prod b`. -/
theorem prod_inv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (χ.prod b)⁻¹ = χ.prod b :=
  inv_eq_of_mul_eq_one_right (prod_mul_self χ b)

/-- `c⁻¹ = c_w c_b` for `c = coxElt χ = c_b c_w`. -/
theorem coxElt_inv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    (coxElt χ)⁻¹ = χ.prod false * χ.prod true := by
  rw [coxElt, mul_inv_rev, prod_inv, prod_inv]

/-- Auxiliary statement. -/
theorem noncommProd_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (S : Finset B) (hS : ∀ i ∈ S, χ.colour i = b)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have hS' : ∀ i ∈ S, χ.colour i = b := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h0 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have hcol : χ.colour a = χ.colour i :=
        (hS a (Finset.mem_insert_self a S)).trans (hS i (Finset.mem_insert_of_mem hi)).symm
      rw [map_smul, geometricForm_simpleRoot_eq_zero_of_colour_eq χ hai hcol, smul_zero]
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) =
          CoxeterMatrix.geometricForm M (simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, geometricRepresentation_mul_apply,
      ih hS', geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

/-- The class product formula: -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  unfold Bicolouring.prod
  exact noncommProd_apply cs χ b v _ (fun i hi => (Finset.mem_filter.mp hi).2) _

/-- The class product formula in coordinates: `(σ(χ.prod b) v)_j = v_j - 2 B(α_j, v)` if `j` has colour `b`, and
`v_j` otherwise. -/
theorem prod_apply_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (j : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v j =
      if χ.colour j = b then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  classical
  rw [prod_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  have h : ∀ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
      ((2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) j =
        if i = j then 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else 0 := by
    intro i _
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp [simpleRoot_apply_self]
    · simp [simpleRoot_apply_of_ne (Ne.symm hij), hij]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hj : χ.colour j = b
  · simp [Finset.mem_filter, hj]
  · simp [Finset.mem_filter, hj]

/-- `σ(χ.prod b)` is an involution on vectors. -/
theorem prod_apply_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b)
        (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v := by
  rw [← geometricRepresentation_mul_apply, prod_mul_self, geometricRepresentation_one_apply]

/-- `σ(c) v = σ(c_b) (σ(c_w) v)`: `c_w` is applied first. -/
theorem coxElt_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (coxElt χ) v =
      CoxeterSystem.geometricRepresentation cs (χ.prod true)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) :=
  geometricRepresentation_mul_apply cs _ _ v

/-- `ε_t = 1` on a black node (FaithfulDefs `colSign_black`). -/
theorem colSign_black {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (h : χ.colour t = true) :
    colSign χ t = 1 := by
  simp [colSign, h]

/-- `ε_t = -1` on a white node (FaithfulDefs `colSign_white`). -/
theorem colSign_white {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (h : χ.colour t = false) :
    colSign χ t = -1 := by
  simp [colSign, h]

/-- `ε_t² = 1` (FaithfulDefs `colSign_mul_self`). -/
theorem colSign_mul_self {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) :
    colSign χ t * colSign χ t = 1 := by
  unfold colSign
  split <;> norm_num

/-- `ε_t ≠ 0` (FaithfulDefs `colSign_ne_zero`). -/
theorem colSign_ne_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) : colSign χ t ≠ 0 := by
  unfold colSign
  split <;> norm_num

/-- `⟨v, ω_t⟩ = v t` (copied by text from
FaithfulDefs `form_omega`). -/
theorem form_omega [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) (t : B) : CoxeterMatrix.geometricForm M v (ω t) = v t := by
  have hv : v = v.sum (fun i a => a • simpleRoot i) := by
    simp only [simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.sum_single v).symm
  conv_lhs => rw [hv]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hω t, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- The weight of the empty walk is `1` (FaithfulDefs `pathWeight_nil`). -/
theorem pathWeight_nil (M : CoxeterMatrix B) (u : B) :
    pathWeight M (SimpleGraph.Walk.nil : (coxeterGraph M).Walk u u) = 1 := by
  simp [pathWeight]

/-- `pathWeight` along `cons` (FaithfulDefs `pathWeight_cons`). -/
theorem pathWeight_cons (M : CoxeterMatrix B) {u v w : B} (h : (coxeterGraph M).Adj u v)
    (p : (coxeterGraph M).Walk v w) :
    pathWeight M (SimpleGraph.Walk.cons h p) = 2 * Real.cos (Real.pi / (M u v : ℝ)) * pathWeight M p := by
  simp [pathWeight, SimpleGraph.Walk.darts_cons]

/-- A walk of length `0` has weight `1`. -/
theorem pathWeight_of_length_eq_zero (M : CoxeterMatrix B) {u v : B} (p : (coxeterGraph M).Walk u v)
    (hp : p.length = 0) : pathWeight M p = 1 := by
  have h : p.darts = [] := List.eq_nil_of_length_eq_zero (by rw [SimpleGraph.Walk.length_darts]; exact hp)
  simp [pathWeight, h]

/-- `pathWeight` along `concat` (the last edge `v - w`). -/
theorem pathWeight_concat (M : CoxeterMatrix B) {u v w : B} (p : (coxeterGraph M).Walk u v)
    (h : (coxeterGraph M).Adj v w) :
    pathWeight M (p.concat h) = pathWeight M p * (2 * Real.cos (Real.pi / (M v w : ℝ))) := by
  simp [pathWeight, SimpleGraph.Walk.darts_concat]

end New

end F25.Glue
