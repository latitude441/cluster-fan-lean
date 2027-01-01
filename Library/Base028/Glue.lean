/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.Basic
public import Library.Base019.Main
public import Library.Base019.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

namespace Glue

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F19 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F19.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F19 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F19.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F19 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F19.CoxeterSystem.geometricRepresentation cs := rfl

theorem simpleRoot_eq_F19 (i : B) : simpleRoot i = F19.simpleRoot i := rfl

theorem roots_eq_F19 (cs : CoxeterSystem M W) : roots cs = F19.roots cs := rfl

theorem isNonneg_iff_F19 (v : B →₀ ℝ) : IsNonneg v ↔ F19.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F19 (cs : CoxeterSystem M W) : positiveRoots cs = F19.positiveRoots cs := rfl

theorem coxeterGraph_eq_F19 (M : CoxeterMatrix B) : coxeterGraph M = F19.coxeterGraph M := rfl

theorem isLabel3Path_iff_F19 {n : ℕ} (x : Fin n → B) : IsLabel3Path M x ↔ F19.IsLabel3Path M x := Iff.rfl

theorem tElt_eq_F19 [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) :
    tElt cs c e = F19.tElt cs c e := rfl

theorem aprRoots_eq_F19 (cs : CoxeterSystem M W) : aprRoots cs = F19.aprRoots cs := rfl

theorem tau_eq_F19 [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) :
    tau cs c e = F19.tau cs c e := rfl

theorem epsForm_eq_F19 [Fintype B] (c : B → Bool) : epsForm c = F19.epsForm c := rfl

theorem fzD_eq_F19 [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : fzD cs c = F19.fzD cs c := rfl

theorem b2I_eq_F19 {n : ℕ} (p : Fin n → B) : b2I p = F19.b2I p := rfl

theorem b2N_eq_F19 (M : CoxeterMatrix B) {n : ℕ} (p : Fin n → B) : b2N M p = F19.b2N M p := rfl

theorem b2cStar_eq_F19 {n : ℕ} (p : Fin n → B) : b2cStar p = F19.b2cStar p := rfl

theorem b2S_eq_F19 [Fintype B] (M : CoxeterMatrix B) {n : ℕ} (p : Fin n → B) : b2S M p = F19.b2S M p := rfl

theorem b2Fc_eq_F19 [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) {q : ℕ} (p : Fin (2 * q + 2) → B) :
    b2Fc cs c p = F19.b2Fc cs c p := rfl

/-- Membership in `Φ⁺`, unfolded. -/
theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

end Bridges

section Geometry

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F19.Glue.geometricForm_comm u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / M i j) :=
  F19.Glue.geometricForm_simpleRoot_simpleRoot i j

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F19.Glue.geometricForm_simpleRoot_self i

/-- `M i j = 3` gives `B(α_i, α_j) = -1/2`. -/
theorem geometricForm_simpleRoot_of_eq_three {i j : B} (h : M i j = 3) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2) :=
  F19.Glue.geometricForm_simpleRoot_of_eq_three h

/-- For a colouring with independent classes, distinct simple roots of one colour are orthogonal. -/
theorem geometricForm_simpleRoot_of_colour_eq {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    {i j : B} (hij : i ≠ j) (h : c i = c j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F19.Glue.geometricForm_simpleRoot_of_colour_eq hc hij h

/-- Expansion of `B` in its first argument over all of `B` (finite index set). -/
theorem form_eq_sum_univ [Fintype B] (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x = ∑ k, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F19.B2.form_eq_sum_univ v x

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F19.Glue.simpleRoot_apply_self i

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := F19.Glue.simpleRoot_apply_of_ne h

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F19.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F19.Glue.geometricRepresentation_one_apply cs v

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F19.Glue.geometricForm_geometricRepresentation cs w u v

/-- `α_i ∈ Φ⁺`. -/
theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ positiveRoots cs :=
  F19.Glue.simpleRoot_mem_positiveRoots cs i

end Geometry

section Graph

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Adjacency in the Coxeter graph. -/
theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F19.Glue.coxeterGraph_adj_iff

/-- for finite `W` every entry of `M` is `≠ 0`. -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F19.Glue.coxeterMatrix_ne_zero cs i j

/-- for finite `W` the Coxeter graph is a forest. -/
theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) : (coxeterGraph M).IsAcyclic :=
  F19.Glue.coxeterGraph_isAcyclic cs

/-- For a colouring with independent classes, adjacent nodes have different colours. -/
theorem colour_ne_of_adj {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {i j : B}
    (h : (coxeterGraph M).Adj i j) : c i ≠ c j :=
  F19.Glue.colour_ne_of_adj hc h

/-- `4 cos² (π / 3) = 1` at a label `3`. -/
theorem four_cos_sq_of_eq_three {i j : B} (h : M i j = 3) : 4 * Real.cos (Real.pi / M i j) ^ 2 = 1 :=
  F19.Glue.four_cos_sq_of_eq_three h

/-- Adjacency along a label-3 path: `x a ~ x b` iff `a` and `b` are consecutive. -/
theorem adj_iff_of_isLabel3Path {n : ℕ} {x : Fin n → B} (hx : IsLabel3Path M x) (a b : Fin n) :
    (coxeterGraph M).Adj (x a) (x b) ↔ ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) :=
  F19.Glue.adj_iff_of_isLabel3Path hx a b

/-- The Gram matrix on a label-3 path: `1` on the diagonal, `-1/2` on consecutive nodes, `0` otherwise. -/
theorem gram_of_isLabel3Path {n : ℕ} {x : Fin n → B} (hx : IsLabel3Path M x) (a b : Fin n) :
    CoxeterMatrix.geometricForm M (simpleRoot (x a)) (simpleRoot (x b)) =
      if (a : ℕ) = b then 1 else if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then -(1 / 2) else 0 :=
  F19.Glue.gram_of_isLabel3Path hx a b

/-- On a label-3 path with a colouring whose classes are independent, the colours alternate. -/
theorem alternation {n : ℕ} (x : Fin n → B) (hx : IsLabel3Path M x) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ (k : ℕ) (hk : k < n) (h0 : 0 < n), (c (x ⟨k, hk⟩) = c (x ⟨0, h0⟩) ↔ Even k) :=
  F19.Glue.alternation x hx c hc

end Graph

section TProd

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- every repetition-free enumeration of the colour class `e` has product `t_e`. -/
theorem wordProd_eq_tElt [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (l : List B) (hl : l.Nodup)
    (hmem : ∀ i, i ∈ l ↔ c i = e) : cs.wordProd l = tElt cs c e :=
  F19.TProd.wordProd_eq_tElt cs c hc e l hl hmem

/-- `(σ(t_e) v)_j = v_j - 2 B(α_j, v)` for `c j = e`, and `v_j` otherwise. -/
theorem tElt_apply [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) (j : B) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
      if c j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j :=
  F19.TProd.tElt_apply cs c hc e v j

/-- `t_e² = 1`. -/
theorem tElt_mul_self [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) : tElt cs c e * tElt cs c e = 1 :=
  F19.TProd.tElt_mul_self cs c hc e

/-- `σ(t_e)` is an involution of `V`. -/
theorem tElt_apply_apply [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e)
        (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) = v :=
  F19.TProd.tElt_apply_apply cs c hc e v

/-- `σ(t_e)` leaves the coordinates outside the colour class `e` unchanged. -/
theorem tElt_apply_of_ne [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {e : Bool} (v : B →₀ ℝ) {j : B} (hj : c j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j = v j :=
  F19.TProd.tElt_apply_of_ne cs c hc v hj

/-- `σ(t_e) α_i = -α_i` for `c i = e`. -/
theorem tElt_apply_simpleRoot [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {e : Bool} {i : B} (hi : c i = e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) (simpleRoot i) = -simpleRoot i :=
  F19.TProd.tElt_apply_simpleRoot cs c hc hi

end TProd

section Eps

variable {B : Type*} [Fintype B]

theorem epsForm_comm (c : B → Bool) (u v : B →₀ ℝ) : epsForm c u v = epsForm c v u :=
  F19.FZ.epsForm_comm c u v

theorem epsForm_neg_left (c : B → Bool) (u v : B →₀ ℝ) : epsForm c (-u) v = -epsForm c u v :=
  F19.FZ.epsForm_neg_left c u v

theorem epsForm_add_left (c : B → Bool) (u u' v : B →₀ ℝ) :
    epsForm c (u + u') v = epsForm c u v + epsForm c u' v :=
  F19.TProd.epsForm_add_left c u u' v

theorem epsForm_add_right (c : B → Bool) (u v v' : B →₀ ℝ) :
    epsForm c u (v + v') = epsForm c u v + epsForm c u v' :=
  F19.TProd.epsForm_add_right c u v v'

theorem epsForm_simpleRoot_left (c : B → Bool) (i : B) (v : B →₀ ℝ) :
    epsForm c (simpleRoot i) v = (if c i then (1 : ℝ) else -1) * v i :=
  F19.FZ.epsForm_simpleRoot_left c i v

end Eps

section FZ

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_aprRoots_iff (cs : CoxeterSystem M W) {β : B →₀ ℝ} :
    β ∈ aprRoots cs ↔ β ∈ positiveRoots cs ∨ ∃ k, β = -simpleRoot k :=
  F19.FZ.mem_aprRoots_iff cs

theorem neg_simpleRoot_mem_aprRoots (cs : CoxeterSystem M W) (k : B) : -simpleRoot k ∈ aprRoots cs :=
  F19.FZ.neg_simpleRoot_mem_aprRoots cs k

theorem mem_aprRoots_of_mem_positiveRoots (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) :
    β ∈ aprRoots cs :=
  F19.FZ.mem_aprRoots_of_mem_positiveRoots cs hβ

/-- `⟨⟨u, t_e v⟩⟩ = -⟨⟨t_{-e} u, v⟩⟩` (no finiteness). -/
theorem fz_b [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (u v : B →₀ ℝ) :
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v :=
  F19.fz_b cs c hc e u v

theorem fz_c [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
      fzD cs c α β =
        max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 :=
  F19.fz_c cs c hc

/-- `D(-α_i, β) = max (β_i, 0)` on `Φ≥-1`. -/
theorem fz_d [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (i : B) :
    ∀ β ∈ aprRoots cs, fzD cs c (-simpleRoot i) β = max (β i) 0 :=
  F19.fz_d cs c hc i

/-- `D` is symmetric and `τ_±`-invariant on `Φ≥-1`. -/
theorem fz_e [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
      fzD cs c α β = fzD cs c β α ∧ ∀ e, fzD cs c (tau cs c e α) (tau cs c e β) = fzD cs c α β :=
  F19.fz_e cs c hc

/-- `D` is symmetric on all of `V` (from the definition; no finiteness). -/
theorem fzD_comm [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (α β : B →₀ ℝ) :
    fzD cs c α β = fzD cs c β α :=
  F19.FZ.fzD_comm cs c α β

/-- `τ_e β = σ(t_e) β` for `β ∈ Φ⁺` (a positive root is never `-α_i`: its `i`-th coordinate is `≥ 0`). -/
theorem tau_of_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool)
    {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) :
    tau cs c e β = CoxeterSystem.geometricRepresentation cs (tElt cs c e) β := by
  unfold tau
  split_ifs with h
  · exfalso
    obtain ⟨i, -, rfl⟩ := h
    have h' := hβ.2 i
    rw [Finsupp.neg_apply, simpleRoot_apply_self] at h'
    linarith
  · rfl

/-- the class `e` of `fun i => !c i` is the class `!e` of `c`. -/
theorem filter_not_eq [Fintype B] (c : B → Bool) (e : Bool) :
    Finset.univ.filter (fun i => (!c i) = e) = Finset.univ.filter (fun i => c i = !e) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases c i <;> cases e <;> simp

end FZ

section PathRoots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `c*_{p a} = 1` (the path is injective). -/
theorem cStar_apply_self {n : ℕ} {p : Fin n → B} (hinj : Function.Injective p) (a : Fin n) :
    b2cStar p (p a) = 1 :=
  F19.B2.cStar_apply_self hinj a

/-- `c (p a) = c (p 0) ↔ a` even. -/
theorem colour_iff {q : ℕ} {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (a : Fin (2 * q + 2)) :
    c (p a) = c (p 0) ↔ Even (a : ℕ) :=
  F19.B2.colour_iff hp hc a

/-- The second node of the path has the other colour. -/
theorem colour_one_ne {q : ℕ} {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    c (p ⟨1, by omega⟩) ≠ c (p 0) :=
  F19.B2.colour_one_ne hp hc

/-- `Fc*_j = c*_j` off the colour `c (p 0)` (the formula (C)). -/
theorem Fc_apply_of_ne [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {j : B} (hj : c j ≠ c (p 0)) :
    b2Fc cs c p j = b2cStar p j :=
  F19.B2.Fc_apply_of_ne cs ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩ hj

/-- the forest property: every
`k ∈ N'` has the colour of `p 0` and exactly one neighbour `p s` on the path, `s` odd. -/
theorem ncLocalA [Finite W] (cs : CoxeterSystem M W) {q : ℕ} (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ k ∈ b2N M p, c k = c (p 0) ∧
      ∃ s : Fin (2 * q + 2), Odd (s : ℕ) ∧ (coxeterGraph M).Adj (p s) k ∧
        ∀ t : Fin (2 * q + 2), (coxeterGraph M).Adj (p t) k → t = s :=
  F19.NCLocal.ncLocalA cs p hp c hc

theorem cStar_mem_positiveRoots (cs : CoxeterSystem M W) {q : ℕ} (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) : b2cStar p ∈ positiveRoots cs :=
  F19.B2.cStar_mem_positiveRoots cs (F19.Path.wP_apply cs p hp)

theorem Fc_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    b2Fc cs c p ∈ positiveRoots cs :=
  F19.B2.Fc_mem_positiveRoots cs hp hc ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (F19.Path.wP_apply cs p hp)

theorem form_cStar_Fc [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) = (1 - b2S M p) / 2 :=
  F19.B2.form_cStar_Fc cs hp hc ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (F19.NCLocal.ncLocalA cs p hp c hc) (F19.Path.wP_apply cs p hp)

open Classical in
/-- `Fc* = c* - α_{p 0} + ∑` over the
`I`-`N'` edges of `2 cos (π / m) α_k`. -/
theorem b2Fc_formula [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    b2Fc cs c p = b2cStar p - simpleRoot (p 0) +
      (∑ s : Fin (2 * q + 2), ∑ k : B,
        if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
          (2 * Real.cos (Real.pi / M (p s) k)) • simpleRoot k
        else 0) :=
  (F19.b2_form cs q p hp c hc).2.1

end PathRoots

end Glue

end F28
