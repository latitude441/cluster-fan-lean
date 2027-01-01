/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base011.Main
public import Library.Base011.Master
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F9.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F9.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F9 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F9.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F9 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F9.parabolic cs J := rfl

theorem longest_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F9.longest cs K := rfl

theorem opp_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F9.opp cs K := rfl

theorem altProd_eq_F9 {G : Type*} [Monoid G] (x y : G) (k : ℕ) : altProd x y k = F9.altProd x y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [altProd, F9.altProd, ih]

theorem coxeterGraph_eq_F9 (M : CoxeterMatrix B) : coxeterGraph M = F9.coxeterGraph M := rfl

theorem simpleRoot_eq_F9 (i : B) : simpleRoot i = F9.simpleRoot i := rfl

theorem roots_eq_F9 (cs : CoxeterSystem M W) : roots cs = F9.roots cs := rfl

theorem isNonneg_iff_F9 (v : B →₀ ℝ) : IsNonneg v ↔ F9.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F9 (cs : CoxeterSystem M W) : positiveRoots cs = F9.positiveRoots cs := rfl

theorem isRootReflection_iff_F9 (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) :
    IsRootReflection cs β t ↔ F9.IsRootReflection cs β t := Iff.rfl

theorem isIrreducible_iff_F9 (M : CoxeterMatrix B) : IsIrreducible M ↔ F9.IsIrreducible M := Iff.rfl

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF9 {cs : CoxeterSystem M W} (χ : F9.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF9_toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF9 (toF9 χ) = χ := rfl

theorem toF9_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF9 χ).colour = χ.colour := rfl

theorem prod_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF9 χ).prod b := rfl

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

theorem awWord_iff_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.AWWord ↔ (toF9 χ).AWWord := by
  unfold Bicolouring.AWWord F9.Bicolouring.AWWord
  simp only [altProd_eq_F9]
  exact Iff.rfl

end Bridges

section BridgesF11

theorem joinFace_eq_F11 {V V' : Type*} [LinearOrder V] [LinearOrder V'] (s : Finset V) (t : Finset V') :
    joinFace s t = F11.joinFace s t := rfl

theorem join_eq_F11 {V V' : Type*} [LinearOrder V] [LinearOrder V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) : join K L = F11.join K L := rfl

theorem lowerVanishing_iff_F11 {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) :
    LowerVanishing Δ ↔ F11.LowerVanishing Δ := Iff.rfl

theorem homIso_iff_F11 {V V' : Type*} [LinearOrder V] [LinearOrder V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) : HomIso K L ↔ F11.HomIso K L := Iff.rfl

theorem verts_eq_F11 {V : Type*} [LinearOrder V] (X : Finset (Finset V)) : verts X = F11.verts X := rfl

theorem isSimpIsoMap_iff_F11 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (e : verts X ≃ verts Y) : IsSimpIsoMap X Y e ↔ F11.IsSimpIsoMap X Y e := Iff.rfl

theorem simpIso_iff_F11 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) : SimpIso X Y ↔ F11.SimpIso X Y := Iff.rfl

theorem imageFace_eq_F11 {V W : Type*} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (e : verts X ≃ verts Y) (s : Finset V) :
    imageFace X Y e s = F11.imageFace X Y e s := rfl

theorem joinIrreducible_iff_F11 {V : Type*} [LinearOrder V] (X : Finset (Finset V)) :
    JoinIrreducible X ↔ F11.JoinIrreducible X := Iff.rfl

section Fam

variable {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, Fintype (V i)]
  (X : ∀ i, Finset (Finset (V i)))

theorem famJoin_iff (S : I → Prop) (W : Type) [LinearOrder W] [Fintype W] (Γ : Finset (Finset W)) :
    FamJoin V X S W Γ ↔ F11.FamJoin V X S W Γ := by
  constructor
  · intro h
    induction h with
    | empty => exact F11.FamJoin.empty
    | mem j hj => exact F11.FamJoin.mem j hj
    | joinMem K L _ _ ihK ihL => exact F11.FamJoin.joinMem K L ihK ihL
  · intro h
    induction h with
    | empty => exact FamJoin.empty
    | mem j hj => exact FamJoin.mem j hj
    | joinMem K L _ _ ihK ihL => exact FamJoin.joinMem K L ihK ihL

theorem jLess_iff (r : I → ℕ) : JLess V X r ↔ F11.JLess V X r := by
  unfold JLess F11.JLess
  simp only [famJoin_iff]
  exact Iff.rfl

omit [∀ i, Fintype (V i)] in

theorem vLess_iff (r : I → ℕ) : VLess V X r ↔ F11.VLess V X r := Iff.rfl

end Fam

end BridgesF11

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F9.Glue.geometricForm_single_single (M := M) i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F9.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F9.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F9.Glue.geometricForm_simpleRoot_self (M := M) i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricReflection_apply (M := M) i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F9.Glue.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F9.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F9.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F9.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F9.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F9.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F9.Glue.geometricRepresentation_apply_injective cs w

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

/-- Every root has `B(β, β) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F9.Glue.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F9.Glue.simpleRoot_apply_self i

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F9.Glue.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F9.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F9.Glue.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F9.Glue.geometricRepresentation_mem_roots cs w hβ

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F9.Glue.simple_injective cs

/-- `orderOf (s_i s_j) = M i j`. -/
theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F9.Glue.orderOf_simple_mul_simple cs i j

theorem orderOf_simple (cs : CoxeterSystem M W) (i : B) : orderOf (cs.simple i) = 2 :=
  F9.Glue.orderOf_simple cs i

/-- A finite Coxeter group has a finite index set. -/
theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  F9.Glue.finite_index cs

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F9.Glue.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F9.Glue.simple_mem_parabolic_iff cs

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F9.Glue.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F9.Glue.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F9.Glue.parabolic_le_iff cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F9.Glue.mem_parabolic_iff_exists_wordProd_eq cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F9.Glue.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F9.Glue.nonneg_of_length_lt cs w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F9.Glue.geometricRepresentation_injective cs

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F9.Glue.conj_eq_of_root_eq cs h

/-- the root reflection `s_β` acts as `v ↦ v - 2 B(β, v) β`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_conj_apply cs w i v

/-- positive roots ↔ reflections. -/
theorem rootReflection_bijective (cs : CoxeterSystem M W) :
    (∀ β ∈ positiveRoots cs, ∃! t : W, IsRootReflection cs β t) ∧
      ∀ t : W, cs.IsReflection t → ∃! β : B →₀ ℝ, β ∈ positiveRoots cs ∧ IsRootReflection cs β t :=
  F9.Glue.rootReflection_bijective cs

/-- for finite `W` the canonical form is positive definite. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F9.Glue.geometricForm_pos cs v hv

/-- for finite `W` no label is `∞` (`0`). -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F9.Glue.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F9.Glue.coxeterGraph_isAcyclic cs

theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 :=
  F9.Glue.exists_bipartition cs

end F8Lemmas

section F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W`, the bipartite product `c = c_b c_w` fixes no nonzero vector. -/
theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) : v = 0 :=
  F9.lemma0_fix cs (toF9 χ) v hv

/-- Two distinct nodes of one colour have `M i j = 2`. -/
theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 :=
  F9.Glue.coxeterMatrix_eq_two_of_colour_eq (toF9 χ) hij h

/-- Distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F9.Glue.colour_ne_of_adj (toF9 χ) h

end F9Lemmas

open F1

section SI

variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]

theorem simpIso_refl (X : Finset (Finset V)) (hX : IsComplex X) : SimpIso X X :=
  F11.simpIso_refl X hX

theorem simpIso_symm (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) : SimpIso Y X :=
  F11.simpIso_symm X Y h

theorem simpIso_trans (X : Finset (Finset V)) (Y : Finset (Finset W)) (Z : Finset (Finset U))
    (h₁ : SimpIso X Y) (h₂ : SimpIso Y Z) : SimpIso X Z :=
  F11.simpIso_trans X Y Z h₁ h₂

theorem simpIso_isComplex (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    IsComplex X ↔ IsComplex Y :=
  F11.simpIso_isComplex X Y h

theorem simpIso_homIso (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) : HomIso X Y :=
  F11.simpIso_homIso X Y h

theorem simpIso_lowerVanishing (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    LowerVanishing X ↔ LowerVanishing Y :=
  F11.simpIso_lowerVanishing X Y h

theorem simpIso_isCM (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) : IsCM X ↔ IsCM Y :=
  F11.simpIso_isCM X Y h

end SI

section FL

variable {U : Type} [LinearOrder U]

/-- the link of a facet is `{∅}`. -/
theorem link_facet (Y : Finset (Finset U)) (hY : IsComplex Y) (t : Finset U) (ht : t ∈ facets Y) :
    link Y t = {∅} :=
  F11.link_facet Y hY t ht

/-- a complex other than `{∅}` has a nonempty facet. -/
theorem exists_nonempty_facet (Y : Finset (Finset U)) (hY : IsComplex Y) (hne : Y ≠ {∅}) :
    ∃ t ∈ facets Y, t.Nonempty :=
  F11.exists_nonempty_facet Y hY hne

/-- lower vanishing of the complex and of the links of its nonempty faces gives
Cohen-Macaulay. -/
theorem isCM_of_links (Δ : Finset (Finset U)) (hΔ : IsComplex Δ) (h0 : LowerVanishing Δ)
    (h : ∀ s ∈ Δ, s.Nonempty → LowerVanishing (link Δ s)) : IsCM Δ :=
  F11.Master.isCM_of_links Δ hΔ h0 h

end FL

/-- `dim {∅} = -1` (on any vertex type). -/
theorem dim_singleton_empty {V : Type*} [LinearOrder V] : dim ({∅} : Finset (Finset V)) = -1 := by
  simp [dim]

section M

variable {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, Fintype (V i)]
  (X : ∀ i, Finset (Finset (V i))) (r : I → ℕ)

theorem isCM_of_rankInduction (hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r) (hV : VLess V X r) :
    ∀ i, IsCM (X i) :=
  F11.isCM_of_rankInduction V X r hX ((jLess_iff V X r).1 hJ) hV

theorem vLess_of_isCM (hCM : ∀ i, IsCM (X i)) : VLess V X r :=
  F11.vLess_of_isCM V X r hCM

end M

end Glue

end F16
