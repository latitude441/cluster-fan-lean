/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Base016.Glue
public import Library.Steps.D1
public import Library.Steps.D2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3TAU

open F16 Classical

/-- `θ = -w₀` on the root space. -/
noncomputable def thetaV {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : B →₀ ℝ) : B →₀ ℝ :=
  -(CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) x)

/-- The colour of `K₀`: `true` (`K₀ = J'`) if `θ = 1` (every node fixed), `false` (`K₀ = J`) otherwise. -/
noncomputable def k0col {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Bool :=
  if (∀ i : B, thetaV cs (simpleRoot i) = simpleRoot i) then true else false

/-- `K₀`, the colour class of colour `k0col`. -/
noncomputable def K0 {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Finset B :=
  Finset.univ.filter (fun i => χ.colour i = k0col cs)

/-- `c_K`: the product of the simple reflections `s_k`, `k ∈ K` of colour `c` (they commute). -/
noncomputable def cK {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool)
    (K : Finset B) : W :=
  (K.filter (fun i => χ.colour i = c)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

/-- `τ_A x = σ(c_{K₀ \ A}) (θ x)`. -/
noncomputable def tauA {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (A : Finset B) (x : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (cK χ (k0col cs) (K0 χ \ A)) (thetaV cs x)

/-- The number of neighbours of `i` in the Coxeter graph inside `S`. -/
noncomputable def deg {B : Type} [Fintype B] (M : CoxeterMatrix B) (S : Finset B) (i : B) : ℕ :=
  (S.filter (fun j => (coxeterGraph M).Adj i j)).card

/-- `Q` is a component of `I \ A`. -/
def IsCompOff {B : Type} (M : CoxeterMatrix B) (A Q : Finset B) : Prop :=
  Q.Nonempty ∧ Disjoint Q A ∧ (∀ i ∈ Q, ∀ j : B, j ∉ A → (coxeterGraph M).Adj i j → j ∈ Q) ∧
    ((coxeterGraph M).induce (Q : Set B)).Connected

/-- `x` is a simple root `α_k` with `k ∈ A`. -/
def IsSA {B : Type} (A : Finset B) (x : B →₀ ℝ) : Prop := ∃ k ∈ A, x = simpleRoot k

/-- `x` has the coefficient `0` at every node of `A` unless it is a simple root `α_k` with `k ∈ A`. -/
def OnA {B : Type} (A : Finset B) (x : B →₀ ℝ) : Prop := IsSA A x ∨ ∀ k ∈ A, x k = 0

/-- (c): on a path component of fixed nodes, at most one positive root fixed by `τ_A`. -/
def FFC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → (∃ b : B, 3 ≤ deg M Finset.univ b) → ∀ (χ : Bicolouring cs) (A Q : Finset B), A ⊆ K0 χ →
      IsCompOff M A Q → (∀ i ∈ Q, deg M Q i ≤ 2) → (∀ i ∈ Q, thetaV cs (simpleRoot i) = simpleRoot i) →
        ∀ x ∈ positiveRoots cs, ∀ y ∈ positiveRoots cs, tauA χ A x = x → tauA χ A y = y →
          x.support ⊆ Q → y.support ⊆ Q → x = y

/-- (d): even coefficients at the fixed nodes of `Q` outside `K₀`. -/
def FFD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (b : B), 3 ≤ deg M Finset.univ b → ∀ (χ : Bicolouring cs), χ.colour b = false →
      ∀ (A Q : Finset B), A ⊆ K0 χ → IsCompOff M A Q → b ∈ Q →
        ((¬ ∀ i : B, thetaV cs (simpleRoot i) = simpleRoot i) ∨
          ∃ l ∈ Q, (coxeterGraph M).Adj b l ∧ deg M Finset.univ l = 1) →
        ∀ x ∈ positiveRoots cs, tauA χ A x = x → x.support ⊆ Q →
          ∀ i ∈ Q, thetaV cs (simpleRoot i) = simpleRoot i → i ∉ K0 χ → ∃ n : ℤ, x i = 2 * n

/-- The claw lemma. -/
def CLAW : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (b : B), 3 ≤ deg M Finset.univ b → ∀ (χ : Bicolouring cs) (A : Finset B), A ⊆ K0 χ →
      ∀ y ∈ positiveRoots cs, ∀ z₁ ∈ positiveRoots cs, ∀ z₂ ∈ positiveRoots cs, ∀ z₃ ∈ positiveRoots cs,
        tauA χ A y = y → tauA χ A z₁ = z₁ → tauA χ A z₂ = z₂ → tauA χ A z₃ = z₃ →
        2 * CoxeterMatrix.geometricForm M y z₁ = -1 → 2 * CoxeterMatrix.geometricForm M y z₂ = -1 →
        2 * CoxeterMatrix.geometricForm M y z₃ = -1 →
        CoxeterMatrix.geometricForm M z₁ z₂ = 0 → CoxeterMatrix.geometricForm M z₁ z₃ = 0 →
        CoxeterMatrix.geometricForm M z₂ z₃ = 0 →
        OnA A y → OnA A z₁ → OnA A z₂ → OnA A z₃ →
        (IsSA A y ↔ ¬ IsSA A z₁) → (IsSA A y ↔ ¬ IsSA A z₂) → (IsSA A y ↔ ¬ IsSA A z₃) →
          (IsSA A y ↔ χ.colour b = true)

def UNIT_P3TAU : Prop := FFC ∧ FFD ∧ CLAW

end P3TAU

namespace HXP3TAUAux

open F16 P3TAU Classical
open scoped BigOperators

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

noncomputable section

local notation "G" => coxeterGraph
local notation "form" => CoxeterMatrix.geometricForm
local notation "σ" => CoxeterSystem.geometricRepresentation

private abbrev neighbors {B : Type} (M : CoxeterMatrix B) (S : Finset B) (i : B) : Finset B :=
  @Finset.filter B (fun j => (G M).Adj i j) (Classical.decPred _) S

private theorem mem_neighbors {B : Type} {M : CoxeterMatrix B} {S : Finset B} {i j : B} :
    j ∈ neighbors M S i ↔ j ∈ S ∧ (G M).Adj i j := Finset.mem_filter

private theorem ncard_neighbors {B : Type} [Fintype B] (M : CoxeterMatrix B) (b : B) :
    ((G M).neighborSet b).ncard = deg M Finset.univ b := by
  classical
  have h : (↑(neighbors M Finset.univ b) : Set B) = (G M).neighborSet b := by
    ext j
    simp [SimpleGraph.mem_neighborSet]
  rw [← h, Set.ncard_coe_finset]
  rfl

private theorem branch_iff {B : Type} [Fintype B] (M : CoxeterMatrix B) (b : B) :
    D1.IsBranch M b ↔ 3 ≤ deg M Finset.univ b := by
  change 3 ≤ ((G M).neighborSet b).ncard ↔ _
  rw [ncard_neighbors]

section Coxeter

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}

private theorem edge_label [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {b : B}
    (hb : 3 ≤ deg M Finset.univ b) :
    ∀ i j, (G M).Adj i j → M i j = 3 :=
  (D1.unitProof_D1 B W M cs ((F26.Glue.isIrreducible_iff_F16 M).2 hirr)).1.2.2.2 b
    ((branch_iff M b).2 hb)

private theorem branch_degree [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {b : B}
    (hb : 3 ≤ deg M Finset.univ b) : deg M Finset.univ b = 3 := by
  rw [← ncard_neighbors]
  exact (D1.unitProof_D1 B W M cs hirr).1.2.2.1 b ((branch_iff M b).2 hb)

private theorem degree_off_branch [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {b : B}
    (hb : 3 ≤ deg M Finset.univ b) {i : B} (hi : i ≠ b) :
    deg M Finset.univ i ≤ 2 := by
  by_contra! hn
  exact hi ((D1.unitProof_D1 B W M cs hirr).1.2.1 i b
    ((branch_iff M i).2 (by omega)) ((branch_iff M b).2 hb))

end Coxeter

private theorem twice_pairing {B : Type} [Fintype B] {M : CoxeterMatrix B}
    (hlabel : ∀ i j, (coxeterGraph M).Adj i j → M i j = 3) (i : B) (v : B →₀ ℝ) :
    2 * CoxeterMatrix.geometricForm M (simpleRoot i) v =
      2 * v i - ∑ j ∈ Finset.univ.filter (fun j => (coxeterGraph M).Adj i j), v j := by
  have hform : CoxeterMatrix.geometricForm M (simpleRoot i) v =
      ∑ j : B, v j * (-Real.cos (Real.pi / (M i j : ℝ))) := by
    unfold CoxeterMatrix.geometricForm simpleRoot
    rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply]
    simpa only [smul_eq_mul] using
      (Finsupp.sum_fintype v (fun j (a : ℝ) => a • (-Real.cos (Real.pi / (M i j : ℝ))))
        (by intro j; simp))
  have hdiag : (∑ j : B, if j = i then 2 * v j else 0) = 2 * v i := by simp
  calc
    2 * CoxeterMatrix.geometricForm M (simpleRoot i) v =
        ∑ j : B, ((if j = i then 2 * v j else 0) -
          (if (coxeterGraph M).Adj i j then v j else 0)) := by
      rw [hform, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        norm_num [Real.cos_pi]
      · by_cases hadj : (coxeterGraph M).Adj i j
        · norm_num [hji, hadj, hlabel i j hadj, Real.cos_pi_div_three]
          ring
        · have htwo : M i j = 2 := by
            by_contra hne
            exact hadj ((SimpleGraph.fromRel_adj (fun a b => M a b ≠ 2) i j).2
              ⟨Ne.symm hji, Or.inl hne⟩)
          norm_num [hji, hadj, htwo, Real.cos_pi_div_two]
    _ = _ := by rw [Finset.sum_sub_distrib, hdiag, Finset.sum_filter]

private theorem root_coordinates_integral {B W : Type} [Fintype B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (hlabel : ∀ i j, (coxeterGraph M).Adj i j → M i j = 3)
    {x : B →₀ ℝ} (hx : x ∈ roots cs) : ∀ j, ∃ n : ℤ, (n : ℝ) = x j := by
  obtain ⟨w, i, rfl⟩ := hx
  apply cs.simple_induction_left
    (p := fun g => ∀ j, ∃ n : ℤ, (n : ℝ) =
      CoxeterSystem.geometricRepresentation cs g (simpleRoot i) j) w
  · intro j
    rw [Glue.geometricRepresentation_one_apply]
    by_cases hij : i = j
    · subst j
      exact ⟨1, by simp [Glue.simpleRoot_apply_self]⟩
    · exact ⟨0, by simp [simpleRoot, hij]⟩
  · intro g k hg j
    let v := CoxeterSystem.geometricRepresentation cs g (simpleRoot i)
    choose z hz using hg
    have hcast : ((2 * z k - ∑ l ∈ Finset.univ.filter (fun l => (coxeterGraph M).Adj k l),
        z l : ℤ) : ℝ) = 2 * CoxeterMatrix.geometricForm M (simpleRoot k) v := by
      rw [twice_pairing hlabel]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, hz, v]
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_simple_apply]
    by_cases hkj : k = j
    · subst j
      refine ⟨z k - (2 * z k - ∑ l ∈ Finset.univ.filter (fun l => (coxeterGraph M).Adj k l),
        z l), ?_⟩
      rw [Int.cast_sub, hcast, hz k]
      simp [Finsupp.sub_apply, Finsupp.smul_apply, Glue.simpleRoot_apply_self, smul_eq_mul, v]
    · refine ⟨z j, ?_⟩
      rw [hz j]
      simp [Finsupp.sub_apply, simpleRoot, hkj]

private theorem unique_nonzero_of_sum_eq_one {B : Type} (s : Finset B) (z : B → ℤ)
    (hz : ∀ j, 0 ≤ z j) (hsum : (∑ j ∈ s, z j) = 1) :
    ∃ l ∈ s, z l = 1 ∧ ∀ j ∈ s, z j ≠ 0 → j = l := by
  obtain ⟨l, hl, hlne⟩ : ∃ l ∈ s, z l ≠ 0 := by
    by_contra h
    have hzero : (∑ j ∈ s, z j) = 0 :=
      Finset.sum_eq_zero fun j hj => not_not.mp (fun hne => h ⟨j, hj, hne⟩)
    omega
  have hlone : z l = 1 := by
    have hle := Finset.single_le_sum (fun j _ => hz j) hl
    have hnonneg := hz l
    omega
  refine ⟨l, hl, hlone, ?_⟩
  intro j hj hjne
  by_contra hne
  have hle := Finset.add_le_sum (fun i _ => hz i) hj hl hne
  have hnonneg := hz j
  omega

private theorem root_norm {B W : Type} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {x : B →₀ ℝ} (hx : x ∈ roots cs) : form M x x = 1 := by
  obtain ⟨w, k, rfl⟩ := hx
  exact Glue.geometricForm_root_self cs w k

section Coxeter

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}

local notation "opp₀" => F16.opp cs Set.univ

private theorem simpleRoot_injective : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  intro i j hij
  by_contra h
  have he := congrArg (fun v : B →₀ ℝ => v j) hij
  simp [simpleRoot, h] at he

private theorem theta_simple [Finite W] (i : B) :
    thetaV cs (simpleRoot i) = simpleRoot (opp₀ i) := by
  unfold thetaV
  change -(F9.CoxeterSystem.geometricRepresentation cs (F9.longest cs Set.univ)
    (F9.simpleRoot i)) = F9.simpleRoot (F9.opp cs Set.univ i)
  rw [F9.longest_simpleRoot, neg_neg]

private theorem theta_fixed_iff [Finite W] (i : B) :
    thetaV cs (simpleRoot i) = simpleRoot i ↔ opp₀ i = i := by
  rw [theta_simple]
  exact simpleRoot_injective.eq_iff

private theorem theta_apply [Finite W] (x : B →₀ ℝ) (i : B) :
    thetaV cs x i = x (opp₀ i) := by
  classical
  let f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := -(σ cs (longest cs Set.univ))
  have h (j : B) : f (simpleRoot j) = simpleRoot (opp₀ j) := theta_simple (cs := cs) j
  have hc (j : B) : Finsupp.single j (x j) = x j • simpleRoot j := by
    rw [simpleRoot, Finsupp.smul_single_one]
  change f x i = x (opp₀ i)
  conv_lhs => rw [← Finsupp.univ_sum_single x]
  simp only [hc, map_sum, map_smul, Finset.sum_apply',
    Finsupp.smul_apply, smul_eq_mul]
  change (∑ j : B, x j * f (simpleRoot j) i) = _
  simp only [h]
  simp only [simpleRoot, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  have hinv : Function.Involutive opp₀ := (F7.opp_univ_spec cs).1
  rw [Finset.sum_eq_single (opp₀ i)]
  · simp [hinv i]
  · intro j _ hj
    have hne : opp₀ j ≠ i := fun he => hj (hinv.injective (he.trans (hinv i).symm))
    simp [hne]
  · simp

private theorem mem_K0 {χ : Bicolouring cs} {i : B} :
    i ∈ K0 χ ↔ χ.colour i = k0col cs := by
  simp [K0]

private theorem adj_compl_color (χ : Bicolouring cs) {i j : B}
    (h : (G M).Adj i j) : i ∈ K0 χ ↔ j ∉ K0 χ := by
  have hne := Glue.colour_ne_of_adj χ h
  simp only [mem_K0]
  cases hi : χ.colour i <;> cases hj : χ.colour j <;> cases hc : k0col cs <;>
    simp_all

private theorem prod_coordinates (χ : Bicolouring cs) (c : Bool)
    (S : Finset B) (hc : ∀ i ∈ S, χ.colour i = c)
    (hcomm : Set.Pairwise (S : Set B) (fun i j => Commute (cs.simple i) (cs.simple j)))
    (x : B →₀ ℝ) :
    σ cs (S.noncommProd cs.simple hcomm) x =
      x - ∑ i ∈ S, (2 * form M (simpleRoot i) x) • simpleRoot i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hca := hc a (Finset.mem_insert_self a S)
    have hcS : ∀ i ∈ S, χ.colour i = c :=
      fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hs : Set.Pairwise (S : Set B) (fun i j => Commute (cs.simple i) (cs.simple j)) :=
      hcomm.mono fun _ hi => Finset.mem_insert_of_mem hi
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Glue.geometricRepresentation_mul_apply, ih hcS hs,
      Glue.geometricRepresentation_simple_apply, Finset.sum_insert ha]
    have hzero : form M (simpleRoot a)
        (∑ i ∈ S, (2 * form M (simpleRoot i) x) • simpleRoot i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [map_smul, Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ
        (show a ≠ i from fun e => ha (e.symm ▸ hi)) (hca.trans (hcS i hi).symm), smul_zero]
    rw [map_sub, hzero, sub_zero]
    abel

private theorem tau_coordinates (χ : Bicolouring cs) (A : Finset B) (x : B →₀ ℝ) (i : B) :
    tauA χ A x i = thetaV cs x i -
      (if i ∈ K0 χ ∧ i ∉ A then 2 * form M (simpleRoot i) (thetaV cs x) else 0) := by
  classical
  let S := (K0 χ \ A).filter (fun j => χ.colour j = k0col cs)
  have hs (j : B) : j ∈ S ↔ j ∈ K0 χ ∧ j ∉ A := by
    simp only [S, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨And.left, fun h => ⟨h, mem_K0.mp h.1⟩⟩
  have hprod : σ cs (cK χ (k0col cs) (K0 χ \ A)) (thetaV cs x) =
      thetaV cs x - ∑ j ∈ S, (2 * form M (simpleRoot j) (thetaV cs x)) • simpleRoot j := by
    unfold cK
    exact prod_coordinates χ (k0col cs) S (fun j hj => mem_K0.mp ((hs j).mp hj).1) _
      (thetaV cs x)
  unfold tauA
  rw [hprod, Finsupp.sub_apply, Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases h : i ∈ S
  · rw [ite_eq_left h, ite_eq_left ((hs i).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hs i).mpr h'))]

private theorem fixed_outside (χ : Bicolouring cs) {A : Finset B} {x : B →₀ ℝ}
    (hx : tauA χ A x = x) {i : B} (hi : i ∉ K0 χ) : thetaV cs x i = x i := by
  have h := congrArg (fun v : B →₀ ℝ => v i) hx
  simpa [tau_coordinates, hi] using h

private theorem fixed_balance [Finite W] (χ : Bicolouring cs)
    (hl : ∀ i j, (G M).Adj i j → M i j = 3) {A : Finset B} {x : B →₀ ℝ}
    (hx : tauA χ A x = x) {i : B} (hi : i ∈ K0 χ) (hiA : i ∉ A) (hfix : opp₀ i = i) :
    2 * x i = ∑ j ∈ neighbors M Finset.univ i, x j := by
  have hh := congrArg (fun v : B →₀ ℝ => v i) hx
  change tauA χ A x i = x i at hh
  rw [tau_coordinates, ite_eq_left ⟨hi, hiA⟩, twice_pairing hl] at hh
  have hs : (∑ j ∈ neighbors M Finset.univ i, thetaV cs x j) =
      ∑ j ∈ neighbors M Finset.univ i, x j :=
    Finset.sum_congr rfl fun j hj => fixed_outside χ hx
      ((adj_compl_color χ (mem_neighbors.mp hj).2).mp hi)
  change thetaV cs x i - (2 * thetaV cs x i -
    ∑ j ∈ neighbors M Finset.univ i, thetaV cs x j) = x i at hh
  rw [theta_apply, hfix, hs] at hh
  linarith only [hh]

end Coxeter

section Path

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

private def indicator (S : Finset B) : B →₀ ℝ := ∑ i ∈ S, simpleRoot i

private theorem indicator_apply (S : Finset B) (i : B) :
    indicator S i = if i ∈ S then 1 else 0 := by
  classical
  simp only [indicator, Finset.sum_apply', simpleRoot, Finsupp.single_apply,
    Finset.sum_ite_eq']

private theorem sum_supported_indicator (S : Finset B) (i : B) :
    (∑ j ∈ neighbors M Finset.univ i, indicator S j) = (deg M S i : ℝ) := by
  classical
  have hfilter : (neighbors M Finset.univ i).filter (fun j => j ∈ S) = neighbors M S i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  change _ = (↑(neighbors M S i).card : ℝ)
  simp only [indicator_apply, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private theorem twice_indicator_pair (hl : ∀ i j, (G M).Adj i j → M i j = 3)
    (S : Finset B) (i : B) :
    2 * form M (simpleRoot i) (indicator S) =
      2 * indicator S i - (deg M S i : ℝ) := by
  classical
  rw [twice_pairing hl]
  exact congrArg (fun t : ℝ => 2 * indicator S i - t) (sum_supported_indicator S i)

private theorem indicator_norm_integral (hl : ∀ i j, (G M).Adj i j → M i j = 3)
    (S : Finset B) : ∃ n : ℤ, form M (indicator S) (indicator S) = (n : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [indicator]⟩
  | insert i S hi ih =>
    obtain ⟨n, hn⟩ := ih
    have h := twice_indicator_pair hl S i
    rw [indicator_apply, ite_eq_right hi, mul_zero, zero_sub] at h
    have he : indicator (insert i S) = simpleRoot i + indicator S := Finset.sum_insert hi
    refine ⟨1 + n - (deg M S i : ℤ), ?_⟩
    rw [he]
    simp only [map_add, LinearMap.add_apply, Glue.geometricForm_simpleRoot_self,
      Glue.geometricForm_comm (M := M) (indicator S) (simpleRoot i), hn, Int.cast_sub,
      Int.cast_add, Int.cast_one, Int.cast_natCast]
    linarith only [h]

private theorem deg_mono {S T : Finset B} (h : S ⊆ T) (i : B) :
    deg M S i ≤ deg M T i :=
  Finset.card_le_card (fun _ hj =>
    mem_neighbors.mpr ⟨h (mem_neighbors.mp hj).1, (mem_neighbors.mp hj).2⟩)

private theorem component_boundary {A Q : Finset B} (hQ : IsCompOff M A Q)
    {P : Finset B} {i j : B} (hiQ : i ∈ Q) (hjQ : j ∈ Q) (hi : i ∈ P) (hj : j ∉ P) :
    ∃ u ∈ Q, u ∈ P ∧ ∃ v ∈ Q, v ∉ P ∧ (G M).Adj u v := by
  obtain ⟨u, hu, v, hv, huv⟩ := D1Aux.boundary ((G M).induce (Q : Set B))
    (S := {a | a.1 ∈ P}) (x := ⟨i, hiQ⟩) (y := ⟨j, hjQ⟩) hi hj
    (hQ.2.2.2.preconnected ⟨i, hiQ⟩ ⟨j, hjQ⟩)
  exact ⟨u.1, u.2, hu, v.1, v.2, hv, huv⟩

-- With degree at most two on the support, the pairing of its indicator with each
-- supported simple root is nonnegative. Positive definiteness then forces x to equal it.
private theorem root_indicator {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hl : ∀ i j, (G M).Adj i j → M i j = 3) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (hd : ∀ i ∈ x.support, deg M x.support i ≤ 2) : x = indicator x.support := by
  classical
  let p := indicator x.support
  have hp : p ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (Glue.root_ne_zero cs hx.1)
    intro h
    have hh := congrArg (fun v : B →₀ ℝ => v i) h
    simp [p, indicator_apply, hi] at hh
  obtain ⟨n, hn⟩ := indicator_norm_integral hl x.support
  have hnp : 0 < (n : ℝ) := hn ▸ Glue.geometricForm_pos cs p hp
  have hn1 : (1 : ℝ) ≤ n := by
    have hn0 : (0 : ℤ) < n := by exact_mod_cast hnp
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have hineq : form M p p ≤ form M x p := by
    rw [F8.PD.bilin_expand _ p p, F8.PD.bilin_expand _ x p]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ x.support
    · have hxi : 1 ≤ x i := by
        obtain ⟨z, hz⟩ := root_coordinates_integral cs hl hx.1 i
        have hxpos := lt_of_le_of_ne (hx.2 i) (Ne.symm (Finsupp.mem_support_iff.mp hi))
        have hzpos : (0 : ℤ) < z := by exact_mod_cast (hz.symm ▸ hxpos)
        rw [← hz]
        exact_mod_cast (show (1 : ℤ) ≤ z by omega)
      have hd' : (deg M x.support i : ℝ) ≤ 2 := by exact_mod_cast hd i hi
      have hf := twice_indicator_pair hl x.support i
      rw [indicator_apply, ite_eq_left hi] at hf
      have hnneg : 0 ≤ form M (simpleRoot i) p := by
        change 0 ≤ form M (simpleRoot i) (indicator x.support)
        linarith only [hd', hf]
      have hpi : p i = 1 := by simp [p, indicator_apply, hi]
      rw [hpi]
      exact mul_le_mul_of_nonneg_right hxi hnneg
    · simp [p, indicator_apply, hi, Finsupp.notMem_support_iff.mp hi]
  by_contra hne
  have hh := Glue.geometricForm_pos cs (x - p) (sub_ne_zero.mpr hne)
  simp only [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm (M := M) p x,
    root_norm hx.1] at hh
  change form M p p = (n : ℝ) at hn
  linarith only [hh, hn, hn1, hineq]

private theorem fixed_path_root {W : Type} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hl : ∀ i j, (G M).Adj i j → M i j = 3) (χ : Bicolouring cs) {A Q : Finset B}
    (hQ : IsCompOff M A Q) (hd : ∀ i ∈ Q, deg M Q i ≤ 2)
    (hfixed : ∀ i ∈ Q, thetaV cs (simpleRoot i) = simpleRoot i)
    {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (ht : tauA χ A x = x)
    (hs : x.support ⊆ Q) : x = indicator Q := by
  classical
  have hi := root_indicator cs hl hx (fun i hi => (deg_mono hs i).trans (hd i (hs hi)))
  suffices he : x.support = Q by rwa [← he]
  apply Finset.Subset.antisymm hs
  intro j hj
  by_contra hjs
  obtain ⟨i, his⟩ := Finsupp.support_nonempty_iff.mpr (Glue.root_ne_zero cs hx.1)
  obtain ⟨u, huQ, hu, v, hvQ, hv, hadj⟩ := component_boundary hQ (hs his) hj his hjs
  have balance (k : B) (hkQ : k ∈ Q) (hk : k ∈ K0 χ) :
      2 * x k = (deg M x.support k : ℝ) := by
    have hka : k ∉ A := fun h => (Finset.disjoint_left.mp hQ.2.1) hkQ h
    have eqn := fixed_balance χ hl ht hk hka ((theta_fixed_iff k).mp (hfixed k hkQ))
    rw [hi, sum_supported_indicator] at eqn
    exact (congrArg (fun x' : B →₀ ℝ => 2 * x' k) hi).trans eqn
  by_cases hvK : v ∈ K0 χ
  · have h := balance v hvQ hvK
    rw [Finsupp.notMem_support_iff.mp hv, mul_zero] at h
    have hpos : 0 < deg M x.support v := Finset.card_pos.mpr
      ⟨u, mem_neighbors.mpr ⟨hu, hadj.symm⟩⟩
    exact (ne_of_gt (show (0 : ℝ) < (deg M x.support v : ℝ) by exact_mod_cast hpos)) h.symm
  · have h := balance u huQ ((adj_compl_color χ hadj).mpr hvK)
    have hxu : x u = 1 := by rw [hi, indicator_apply, ite_eq_left hu]
    rw [hxu] at h
    have hlt : deg M x.support u < deg M Q u := by
      apply Finset.card_lt_card
      change neighbors M x.support u ⊂ neighbors M Q u
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha =>
        mem_neighbors.mpr ⟨hs (mem_neighbors.mp ha).1, (mem_neighbors.mp ha).2⟩, ?_⟩
      intro he
      have hmem : v ∈ neighbors M Q u := mem_neighbors.mpr ⟨hvQ, hadj⟩
      rw [← he] at hmem
      exact hv (mem_neighbors.mp hmem).1
    have h2 : (deg M x.support u : ℝ) < 2 := by exact_mod_cast (hlt.trans_le (hd u huQ))
    linarith only [h, h2]

theorem pathUniqueness : FFC := by
  classical
  intro B W _ _ M _ _ cs hirr hb χ A Q _ hQ hd hf x hx y hy hxt hyt hxs hys
  obtain ⟨b, hb⟩ := hb
  have hl := edge_label (cs := cs) hirr hb
  exact (fixed_path_root hl χ hQ hd hf hx hxt hxs).trans
    (fixed_path_root hl χ hQ hd hf hy hyt hys).symm

end Path

section Parity

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "opp₀" => F16.opp cs Set.univ
local notation "N" => neighbors M Finset.univ

private theorem neighbors_two {a u v : B} (hu : (G M).Adj a u) (hv : (G M).Adj a v)
    (hne : u ≠ v) (hd : deg M Finset.univ a ≤ 2) : N a = {u, v} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hu, hv]
  · rw [Finset.card_pair hne]
    exact hd

private theorem neighbors_one {a u : B} (hu : (G M).Adj a u)
    (hd : deg M Finset.univ a = 1) : N a = {u} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [hu]
  · rw [Finset.card_singleton]
    exact hd.le

private theorem three_neighbors_le {a u v w : B} (hu : (G M).Adj a u) (hv : (G M).Adj a v)
    (hw : (G M).Adj a w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    3 ≤ deg M Finset.univ a := by
  classical
  have h : ({u, v, w} : Finset B) ⊆ N a := by
    simp [Finset.insert_subset_iff, hu, hv, hw]
  have hc : ({u, v, w} : Finset B).card = 3 := Finset.card_eq_three.mpr
    ⟨u, v, w, huv, huw, hvw, rfl⟩
  exact hc ▸ Finset.card_le_card h

private theorem lift_path {S : Set B} (hS : ((G M).induce S).Preconnected)
    {u v : B} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : (G M).Walk u v, p.IsPath ∧ ∀ j ∈ p.support, j ∈ S := by
  obtain ⟨p, hp⟩ := hS.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  let f : (G M).induce S →g G M := ⟨Subtype.val, fun h => h⟩
  refine ⟨p.map f, hp.map Subtype.val_injective, ?_⟩
  intro j hj
  rw [SimpleGraph.Walk.support_map] at hj
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  exact i.2

private theorem opp_adj {u v : B} (h : (G M).Adj u v) : (G M).Adj (opp₀ u) (opp₀ v) := by
  have hs := F7.opp_univ_spec cs
  obtain ⟨hne, hm⟩ := (D1Aux.adj_iff M u v).mp h
  exact (D1Aux.adj_iff M _ _).mpr ⟨hs.1.injective.ne hne, (hs.2.2 u v).symm ▸ hm⟩

private theorem opp_branch (hirr : IsIrreducible M) {b : B} (hb : 3 ≤ deg M Finset.univ b) :
    opp₀ b = b := by
  classical
  let T := (N b).image opp₀
  have ht : T ⊆ N (opp₀ b) := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    exact mem_neighbors.mpr ⟨Finset.mem_univ _, opp_adj (mem_neighbors.mp hv).2⟩
  have hc : T.card = deg M Finset.univ b :=
    Finset.card_image_of_injective _ (F7.opp_univ_spec cs).1.injective
  have hb' : 3 ≤ deg M Finset.univ (opp₀ b) :=
    hb.trans (hc ▸ Finset.card_le_card ht)
  exact (D1.unitProof_D1 B W M cs hirr).1.2.1 _ b
    ((branch_iff M _).2 hb') ((branch_iff M b).2 hb)

private theorem fixed_neighbors_of_fixed_edge {u v : B} (h : (G M).Adj u v)
    (hu : opp₀ u = u) (hv : opp₀ v = v) (hd : deg M Finset.univ v ≤ 2) :
    ∀ w, (G M).Adj v w → opp₀ w = w := by
  intro w hw
  by_contra hmove
  have hwu : u ≠ w := fun he => hmove (he ▸ hu)
  have huopp : u ≠ opp₀ w := fun he =>
    hwu ((F7.opp_univ_spec cs).1.injective (hu.trans he))
  have hwopp : (G M).Adj v (opp₀ w) := by simpa only [hv] using opp_adj (cs := cs) hw
  have h3 := three_neighbors_le h.symm hw hwopp hwu huopp (fun e => hmove e.symm)
  omega

private theorem all_fixed_from_branch (hirr : IsIrreducible M) {b : B} (hb : 3 ≤ deg M Finset.univ b)
    (hnb : ∀ j, (G M).Adj b j → opp₀ j = j) : ∀ j, opp₀ j = j := by
  let S : Set B := {u | opp₀ u = u ∧ ∀ v, (G M).Adj u v → opp₀ v = v}
  have hbS : b ∈ S := ⟨opp_branch hirr hb, hnb⟩
  intro j
  by_contra hj
  obtain ⟨u, hu, v, hv, huv⟩ := D1Aux.boundary (G M) hbS
    (show j ∉ S from fun h => hj h.1) (hirr.2.preconnected b j)
  have hvb : v ≠ b := fun h => hv (h.symm ▸ hbS)
  exact hv ⟨hu.2 v huv, fixed_neighbors_of_fixed_edge huv hu.1 (hu.2 v huv)
    (degree_off_branch cs hirr hb hvb)⟩

private theorem moved_branch_neighbors (hirr : IsIrreducible M) {b : B}
    (hb : 3 ≤ deg M Finset.univ b) (hn : ¬ ∀ i : B, opp₀ i = i) :
    ∃ r s : B, (G M).Adj b r ∧ (G M).Adj b s ∧ (G M).Adj b (opp₀ s) ∧
      opp₀ r = r ∧ r ≠ s ∧ r ≠ opp₀ s ∧ s ≠ opp₀ s ∧ N b = {r, s, opp₀ s} := by
  classical
  obtain ⟨s, hs, hm⟩ : ∃ s, (G M).Adj b s ∧ opp₀ s ≠ s := by
    by_contra h
    push Not at h
    exact hn (all_fixed_from_branch hirr hb h)
  have hbs' : (G M).Adj b (opp₀ s) := by
    simpa only [opp_branch hirr hb] using opp_adj (cs := cs) hs
  let U : Finset B := {s, opp₀ s}
  have hu : U ⊆ N b := by simp [U, Finset.insert_subset_iff, hs, hbs']
  have hc : (N b \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hu, Finset.card_pair hm.symm]
    exact congrArg (fun n : ℕ => n - 2) (branch_degree cs hirr hb)
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
  have hrn : r ∈ N b \ U := by rw [hr]; simp
  obtain ⟨hra, hrU⟩ := Finset.mem_sdiff.mp hrn
  have hrs : r ≠ s := by simpa [U] using (fun h : r = s => hrU (h ▸ Finset.mem_insert_self s {opp₀ s}))
  have hrs' : r ≠ opp₀ s := fun h => hrU (by simp [U, h])
  have hbr := (mem_neighbors.mp hra).2
  have hbr' : (G M).Adj b (opp₀ r) := by
    simpa only [opp_branch hirr hb] using opp_adj (cs := cs) hbr
  have hinv : Function.Involutive opp₀ := (F7.opp_univ_spec cs).1
  have hrf : opp₀ r = r := by
    have hob : opp₀ r ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hrs' (hinv.injective (h.trans (hinv s).symm)), hinv.injective.ne hrs⟩
    have hmem : opp₀ r ∈ N b \ U := Finset.mem_sdiff.mpr
      ⟨mem_neighbors.mpr ⟨Finset.mem_univ _, hbr'⟩, hob⟩
    simpa only [hr, Finset.mem_singleton] using hmem
  refine ⟨r, s, hbr, hs, hbs', hrf, hrs, hrs', hm.symm, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hbr, hs, hbs']
  · rw [Finset.card_eq_three.mpr ⟨r, s, opp₀ s, hrs, hrs', hm.symm, rfl⟩]
    exact (branch_degree cs hirr hb).le

private theorem fixed_list {f : B → B} (l : List B) (h : l.map f = l) :
    ∀ i ∈ l, f i = i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.1
    · exact ih h.2 i hi

private theorem fixed_path_vertices {u v : B} (p : (G M).Walk u v) (hp : p.IsPath)
    (hu : opp₀ u = u) (hv : opp₀ v = v) :
    ∀ i ∈ p.support, opp₀ i = i := by
  let f : G M →g G M := ⟨opp₀, opp_adj (cs := cs)⟩
  let q := (p.map f).copy hu hv
  have hq : q.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp.map (F7.opp_univ_spec cs).1.injective)
  have hpaths := ((Glue.coxeterGraph_isAcyclic cs).subsingleton_path u v).elim ⟨q, hq⟩ ⟨p, hp⟩
  have he : q.support = p.support :=
    congrArg (fun e : (G M).Path u v => e.val.support) hpaths
  rw [show q.support = p.support.map opp₀ by
    simp only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]; rfl] at he
  exact fixed_list p.support he

private theorem parity_along (χ : Bicolouring cs) {x : B →₀ ℝ}
    (hz : ∀ i, ∃ z : ℤ, (z : ℝ) = x i)
    {u v : B} (p : (G M).Walk u v) (hp : p.IsPath)
    (hlocal : ∀ k ∈ p.support, k ∈ K0 χ →
      deg M Finset.univ k ≤ 2 ∧ 2 * x k = ∑ j ∈ N k, x j)
    (hu : u ∉ K0 χ) (hv : v ∉ K0 χ) : ∃ n : ℤ, x v = x u + 2 * n := by
  classical
  -- At a vertex of K₀ the incoming neighbour supplies the coefficient to compare.
  suffices h :
      (u ∉ K0 χ → ∃ n : ℤ, x v = x u + 2 * n) ∧
      (u ∈ K0 χ → ∀ t, (G M).Adj u t → t ∉ p.support →
        ∃ n : ℤ, x v = x t + 2 * n) by exact h.1 hu
  clear hu
  induction p with
  | nil =>
    exact ⟨fun _ => ⟨0, by simp⟩, fun hu => (hv hu).elim⟩
  | @cons u k v huk p =>
    rename_i ih
    obtain ⟨hp', hnot⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    have htail := ih hp' (fun j hj => hlocal j (List.mem_cons_of_mem _ hj)) hv
    constructor
    · intro hu
      exact htail.2 ((adj_compl_color χ huk.symm).mpr hu) u huk.symm hnot
    · intro hu t hut ht
      have htk : t ≠ k := fun e => ht (e.symm ▸ List.mem_cons_of_mem _ p.start_mem_support)
      obtain ⟨hd, eqn⟩ := hlocal u (List.mem_cons_self ..) hu
      rw [neighbors_two hut huk htk hd, Finset.sum_insert (by simpa using htk),
        Finset.sum_singleton] at eqn
      obtain ⟨zt, hzt⟩ := hz t
      obtain ⟨zu, hzu⟩ := hz u
      obtain ⟨n, hn⟩ := htail.1 ((adj_compl_color χ huk).mp hu)
      refine ⟨n + zu - zt, ?_⟩
      push_cast
      linarith only [hn, eqn, hzt, hzu]

private theorem trivial_parity (hirr : IsIrreducible M) {b : B} (hb : 3 ≤ deg M Finset.univ b)
    (χ : Bicolouring cs) (hbcol : χ.colour b = false)
    (hf : ∀ i : B, thetaV cs (simpleRoot i) = simpleRoot i)
    {A Q : Finset B} (hQ : IsCompOff M A Q) {x : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) (ht : tauA χ A x = x)
    {u v : B} (hu : u ∈ Q) (hv : v ∈ Q) (huK : u ∉ K0 χ) (hvK : v ∉ K0 χ) :
    ∃ n : ℤ, x v = x u + 2 * n := by
  have hl := edge_label cs hirr hb
  obtain ⟨p, hp, hmem⟩ := lift_path hQ.2.2.2.preconnected hu hv
  have hbK : b ∉ K0 χ := by simp [mem_K0, k0col, hf, hbcol]
  apply parity_along χ (root_coordinates_integral cs hl hx.1) p hp ?_ huK hvK
  intro k hk hkK
  have hkb : k ≠ b := fun e => hbK (e ▸ hkK)
  exact ⟨degree_off_branch cs hirr hb hkb, fixed_balance χ hl ht hkK
    (fun h => Finset.disjoint_left.mp hQ.2.1 (hmem k hk) h) ((theta_fixed_iff k).mp (hf k))⟩

theorem evenCoefficients : FFD := by
  classical
  intro B W _ _ M _ _ cs hirr b hb χ hbc A Q _ hQ hbQ hcond x hx ht _ i hi hif hiK
  have hl := edge_label cs hirr hb
  have hz := root_coordinates_integral cs hl hx.1
  by_cases hall : ∀ j : B, thetaV cs (simpleRoot j) = simpleRoot j
  · obtain ⟨l, hlQ, hbl, hd⟩ := hcond.resolve_left (not_not.mpr hall)
    have hbK : b ∉ K0 χ := by simp [mem_K0, k0col, hall, hbc]
    have hlK : l ∈ K0 χ := (adj_compl_color χ hbl.symm).mpr hbK
    have eqn := fixed_balance χ hl ht hlK
      (fun h => Finset.disjoint_left.mp hQ.2.1 hlQ h) ((theta_fixed_iff l).mp (hall l))
    rw [neighbors_one hbl.symm hd, Finset.sum_singleton] at eqn
    obtain ⟨m, hm⟩ := hz l
    obtain ⟨n, hn⟩ := trivial_parity hirr hb χ hbc hall hQ hx ht hbQ hi hbK hiK
    refine ⟨m + n, ?_⟩
    push_cast
    linarith only [hm, hn, eqn]
  · have hn : ¬ ∀ j : B, F16.opp cs Set.univ j = j :=
      fun h => hall (fun j => (theta_fixed_iff (cs := cs) j).mpr (h j))
    obtain ⟨r, s, hbr, hbs, _, hr, hrs, hrs', hss', hN⟩ := moved_branch_neighbors hirr hb hn
    have hbK : b ∈ K0 χ := mem_K0.mpr (hbc.trans (show k0col cs = false from ite_eq_right hall).symm)
    have hsK : s ∉ K0 χ := (adj_compl_color χ hbs).mp hbK
    have hsx := fixed_outside χ ht hsK
    rw [theta_apply] at hsx
    have he := fixed_balance χ hl ht hbK
      (fun h => Finset.disjoint_left.mp hQ.2.1 hbQ h) (opp_branch hirr hb)
    rw [hN, Finset.sum_insert (by simp [hrs, hrs']), Finset.sum_insert (by simp [hss']),
      Finset.sum_singleton] at he
    have hrK : r ∉ K0 χ := (adj_compl_color χ hbr).mp hbK
    obtain ⟨p, hp, hmem⟩ := lift_path hQ.2.2.2.preconnected hbQ hi
    have hfv := fixed_path_vertices p hp (opp_branch hirr hb) ((theta_fixed_iff i).mp hif)
    cases p with
    | nil => exact (hiK hbK).elim
    | @cons b a i hba q =>
      have hna : a ∈ neighbors M Finset.univ b := mem_neighbors.mpr ⟨Finset.mem_univ _, hba⟩
      rw [hN] at hna
      have haf := hfv a (List.mem_cons_of_mem _ q.start_mem_support)
      have har : a = r := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hna
        rcases hna with h | rfl | rfl
        · exact h
        · exact (hss' haf.symm).elim
        · exact (hss' (((F7.opp_univ_spec cs).1 s).symm.trans haf)).elim
      subst a
      obtain ⟨hq, hnot⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
      obtain ⟨n, hni⟩ := parity_along χ hz q hq
        (fun k hk hkK => ⟨degree_off_branch cs hirr hb (fun e => hnot (e ▸ hk)),
          fixed_balance χ hl ht hkK
            (fun h => Finset.disjoint_left.mp hQ.2.1 (hmem k (List.mem_cons_of_mem _ hk)) h)
            (hfv k (List.mem_cons_of_mem _ hk))⟩) hrK hiK
      obtain ⟨m, hm⟩ := hz b
      obtain ⟨k, hk⟩ := hz s
      refine ⟨m - k + n, ?_⟩
      push_cast
      linarith only [he, hni, hm, hk, hsx]

end Parity

section Claw

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "opp₀" => F16.opp cs Set.univ
local notation "N" => neighbors M Finset.univ

private theorem leaf_at_branch (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {b : B}
    (hb : 3 ≤ deg M Finset.univ b) :
    ∃ l : B, (G M).Adj b l ∧ deg M Finset.univ l = 1 := by
  classical
  obtain ⟨C, hC⟩ := (D1.unitProof_D1 B W M cs hirr).2.1 b ((branch_iff M b).mpr hb)
  obtain ⟨l, hl⟩ := Set.ncard_eq_one.mp hC
  have hls : l ∈ C.supp := by rw [hl]; simp
  have hlb : l.val ≠ b := Set.mem_compl_singleton_iff.mp l.property
  have hn (j : B) (hj : (G M).Adj l.val j) : j = b := by
    by_contra h
    let u : ↥({b}ᶜ : Set B) := ⟨j, Set.mem_compl_singleton_iff.mpr h⟩
    have hs := C.mem_supp_of_adj_mem_supp hls
      (show (D1Aux.Hb M b).Adj l u from hj)
    rw [hl] at hs
    have he : u = l := Set.mem_singleton_iff.mp hs
    exact hj.ne (congrArg Subtype.val he.symm)
  obtain ⟨j, hj⟩ := (hirr.2.preconnected l.val b).nonempty_neighborSet_left hlb
  change (G M).Adj l.val j at hj
  have hbl : (G M).Adj l.val b := (hn j hj) ▸ hj
  refine ⟨l.val, hbl.symm, ?_⟩
  have he : N l.val = {b} := by
    ext j
    simp only [Finset.mem_singleton, mem_neighbors, Finset.mem_univ, true_and]
    exact ⟨hn j, fun h => h.symm ▸ hbl⟩
  exact (congrArg Finset.card he).trans (Finset.card_singleton b)

private theorem supported_component {A : Finset B} {x : B →₀ ℝ} (hx : x ∈ roots cs)
    (ha : ∀ i ∈ A, x i = 0) : ∃ Q, IsCompOff M A Q ∧ x.support ⊆ Q := by
  classical
  have hV : x ∈ D2.VK ((A : Set B)ᶜ) := by
    rw [D2.VK, Finsupp.mem_supported']
    intro i hi
    exact ha i (not_not.mp hi)
  obtain ⟨c, hc⟩ := D2Aux.support_one_comp' cs (A : Set B) x hx hV
  let S := D2.nodes c
  let Q := (Set.toFinite S).toFinset
  have hmem (i : B) : i ∈ Q ↔ i ∈ S := Set.Finite.mem_toFinset _
  have hs : x.support ⊆ Q := fun i hi => (hmem i).mpr ((Finsupp.mem_supported ℝ x).mp hc hi)
  have hne : Q.Nonempty := (Finsupp.support_nonempty_iff.mpr (Glue.root_ne_zero cs hx)).mono hs
  have hd : Disjoint Q A := Finset.disjoint_left.mpr fun i hi ha =>
    (D2Aux.nodes_sub c ((hmem i).mp hi)) ha
  refine ⟨Q, ⟨hne, hd, ?_, ?_⟩, hs⟩
  · intro i hi j hja hij
    obtain ⟨hiA, hic⟩ := (D2Aux.mem_nodes_iff c i).mp ((hmem i).mp hi)
    have hjA : j ∈ (A : Set B)ᶜ := hja
    have hh : ((G M).induce ((A : Set B)ᶜ)).Adj ⟨i, hiA⟩ ⟨j, hjA⟩ := hij
    exact (hmem j).mpr ((D2Aux.mem_nodes_iff c j).mpr
      ⟨hjA, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hh).symm.trans hic⟩)
  · let hNonempty : Nonempty (↥(Q : Set B)) := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨⟨i, hi⟩⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hNonempty
    intro i j
    let f : (G M).induce S →g (G M).induce (Q : Set B) :=
      ⟨fun i => ⟨i.1, (hmem i.1).mpr i.2⟩, fun h => h⟩
    obtain ⟨p⟩ := D2Aux.nodes_connected c ⟨i.1, (hmem i.1).mp i.2⟩ ⟨j.1, (hmem j.1).mp j.2⟩
    exact ⟨p.map f⟩

private theorem component_eq {A Q T : Finset B} (hQ : IsCompOff M A Q) (hT : IsCompOff M A T)
    {l : B} (hlQ : l ∈ Q) (hlT : l ∈ T) : Q = T := by
  have sub {Q T : Finset B} (hQ : IsCompOff M A Q) (hT : IsCompOff M A T)
      (hlQ : l ∈ Q) (hlT : l ∈ T) : Q ⊆ T := by
    intro j hj
    by_contra h
    obtain ⟨u, _, hu, v, hv, hvT, hadj⟩ := component_boundary hQ hlQ hj hlT h
    exact hvT (hT.2.2.1 u hu v (fun h => Finset.disjoint_left.mp hQ.2.1 hv h) hadj)
  exact Finset.Subset.antisymm (sub hQ hT hlQ hlT) (sub hT hQ hlT hlQ)

private theorem simple_fixed_node (χ : Bicolouring cs) {A : Finset B} {k : B} (hk : k ∈ A)
    (ht : tauA χ A (simpleRoot k) = simpleRoot k) : opp₀ k = k := by
  have he := congrArg (fun v : B →₀ ℝ => v k) ht
  change tauA χ A (simpleRoot k) k = simpleRoot k k at he
  rw [tau_coordinates, ite_eq_right (fun h : k ∈ K0 χ ∧ k ∉ A => h.2 hk),
    sub_zero, theta_apply] at he
  by_contra hh
  simp [simpleRoot, hh] at he

private theorem contact (hl : ∀ i j, (G M).Adj i j → M i j = 3)
    {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) {k : B} (hk : x k = 0)
    (h : 2 * form M (simpleRoot k) x = -1) :
    ∃ l, (G M).Adj k l ∧ x l = 1 ∧ ∀ j, (G M).Adj k j → x j ≠ 0 → j = l := by
  classical
  choose z hz using root_coordinates_integral cs hl hx.1
  have hz0 (i : B) : 0 ≤ z i := by exact_mod_cast (show (0 : ℝ) ≤ z i from (hz i).symm ▸ hx.2 i)
  rw [twice_pairing hl, hk, mul_zero, zero_sub, neg_inj] at h
  have hcast : (↑(∑ j ∈ N k, z j) : ℝ) = 1 := by
    simpa only [Int.cast_sum, hz] using h
  have hs : ∑ j ∈ N k, z j = 1 := by exact_mod_cast hcast
  obtain ⟨l, hln, hlz, hu⟩ := unique_nonzero_of_sum_eq_one (N k) z hz0 hs
  exact ⟨l, (mem_neighbors.mp hln).2, (hz l).symm.trans (by simp [hlz]),
    fun j hj hjx => hu j (mem_neighbors.mpr ⟨Finset.mem_univ _, hj⟩)
      (fun e => hjx ((hz j).symm.trans (by simp [e])))⟩

private theorem fixed_contact (χ : Bicolouring cs) (hl : ∀ i j, (G M).Adj i j → M i j = 3)
    {A : Finset B} {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (ht : tauA χ A x = x)
    {k : B} (hk : k ∈ K0 χ) (hkf : opp₀ k = k) (hkx : x k = 0)
    (h : 2 * form M (simpleRoot k) x = -1) :
    ∃ l, (G M).Adj k l ∧ x l = 1 ∧ opp₀ l = l := by
  obtain ⟨l, hadj, h1, hu⟩ := contact hl hx hkx h
  have ho := fixed_outside χ ht ((adj_compl_color χ hadj).mp hk)
  rw [theta_apply, h1] at ho
  refine ⟨l, hadj, h1, hu _ ?_ (ho.trans_ne one_ne_zero)⟩
  simpa only [hkf] using opp_adj (cs := cs) hadj

private theorem fixed_component_off_branch (hirr : IsIrreducible M) {b : B}
    (hb : 3 ≤ deg M Finset.univ b) {A Q : Finset B} (hQ : IsCompOff M A Q) (hbQ : b ∉ Q)
    {l : B} (hl : l ∈ Q) (hlf : opp₀ l = l) :
    ∀ i ∈ Q, thetaV cs (simpleRoot i) = simpleRoot i := by
  have hlb : l ≠ b := fun e => hbQ (e ▸ hl)
  obtain ⟨p, hp⟩ := hirr.2.exists_isPath l b
  have hfp := fixed_path_vertices p hp hlf (opp_branch hirr hb)
  let S : Finset B := Q.filter fun j => opp₀ j = j ∧ ∀ i, (G M).Adj j i → opp₀ i = i
  have hlS : l ∈ S := by
    cases p with
    | nil => exact (hlb rfl).elim
    | @cons l v b hlv q =>
      have hv := hfp v (List.mem_cons_of_mem _ q.start_mem_support)
      exact Finset.mem_filter.mpr ⟨hl, hlf, fixed_neighbors_of_fixed_edge hlv.symm hv hlf
        (degree_off_branch cs hirr hb hlb)⟩
  intro i hi
  apply (theta_fixed_iff i).mpr
  by_contra h
  have hiS : i ∉ S := fun hs => h (Finset.mem_filter.mp hs).2.1
  obtain ⟨u, _, huS, v, hvQ, hvS, hadj⟩ := component_boundary hQ hl hi hlS hiS
  have hu := (Finset.mem_filter.mp huS).2
  have hv := hu.2 v hadj
  exact hvS (Finset.mem_filter.mpr ⟨hvQ, hv, fixed_neighbors_of_fixed_edge hadj hu.1 hv
    (degree_off_branch cs hirr hb (fun e => hbQ (e ▸ hvQ)))⟩)

private theorem leaf_avoids_path {l : B} (hd : deg M Finset.univ l = 1) {u v : B}
    (p : (G M).Walk u v) (hp : p.IsPath) (hu : u ≠ l) (hv : v ≠ l) : l ∉ p.support := by
  induction p with
  | nil => simpa using hu.symm
  | @cons u w v huw p ih =>
    obtain ⟨hp', hnot⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    have hw : w ≠ l := by
      intro he
      subst w
      cases p with
      | nil => exact hv rfl
      | @cons l a v hla q =>
        have ha : a ∈ N l := mem_neighbors.mpr ⟨Finset.mem_univ _, hla⟩
        rw [neighbors_one huw.symm hd, Finset.mem_singleton] at ha
        exact hnot (List.mem_cons_of_mem _ (ha ▸ q.start_mem_support))
    exact fun h => (List.mem_cons.mp h).elim hu.symm (ih hp' hw hv)

private theorem path_to_outside {S : Finset B} (hS : ((G M).induce (S : Set B)).Connected)
    {u v k : B} (hu : u ∈ S) (hv : v ∈ S) (hk : k ∉ S) (hkv : (G M).Adj k v) :
    ∃ p : (G M).Walk u k, p.IsPath ∧ ∀ j ∈ p.support, j ∈ S ∨ j = k := by
  obtain ⟨p, hp, hmem⟩ := lift_path hS.preconnected hu hv
  let q := SimpleGraph.Walk.cons hkv p.reverse
  have hq : q.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
    ⟨(p.isPath_reverse_iff).mpr hp, fun h => hk (hmem k (by simpa only
      [SimpleGraph.Walk.support_reverse, List.mem_reverse] using h))⟩
  refine ⟨q.reverse, (q.isPath_reverse_iff).mpr hq, ?_⟩
  intro j hj
  simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse, q, SimpleGraph.Walk.support_cons,
    List.mem_cons] at hj
  exact hj.elim Or.inr (fun h => Or.inl (hmem j h))

-- At the first divergence the previous vertex and the two successors are distinct neighbours.
private theorem path_fork {S : Set B} {u a c prev : B} (p : (G M).Walk u a) (q : (G M).Walk u c)
    (hp : p.IsPath) (hq : q.IsPath) (ha : a ∉ q.support) (hc : c ∉ p.support)
    (hu : (G M).Adj u prev) (hpp : prev ∉ p.support) (hqp : prev ∉ q.support) (hs : prev ∈ S)
    (hpS : ∀ i ∈ p.support, i ∈ S) (hqS : ∀ i ∈ q.support, i ∈ S) :
    ∃ b ∈ S, ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, (G M).Adj b i ∧ (G M).Adj b j ∧
      (G M).Adj b k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  induction p generalizing c prev with
  | nil => exact (ha q.start_mem_support).elim
  | @cons u j a huj p ih =>
    cases q with
    | nil => exact (hc (List.mem_cons_self ..)).elim
    | @cons u k c huk q =>
      obtain ⟨hp', hu'⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
      obtain ⟨hq', hu''⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hq
      have huS := hpS u (List.mem_cons_self ..)
      by_cases hjk : j = k
      · subst k
        exact ih q hp' hq' (fun h => ha (List.mem_cons_of_mem _ h))
          (fun h => hc (List.mem_cons_of_mem _ h)) huj.symm hu' hu'' huS
          (fun i hi => hpS i (List.mem_cons_of_mem _ hi))
          (fun i hi => hqS i (List.mem_cons_of_mem _ hi))
      · exact ⟨u, huS, prev, hs, j, hpS j (List.mem_cons_of_mem _ p.start_mem_support),
          k, hqS k (List.mem_cons_of_mem _ q.start_mem_support), hu, huj, huk,
          fun h => hpp (List.mem_cons_of_mem _ (h.symm ▸ p.start_mem_support)),
          fun h => hqp (List.mem_cons_of_mem _ (h.symm ▸ q.start_mem_support)), hjk⟩

private theorem neighbors_three {b i j k : B} (hd : deg M Finset.univ b = 3)
    (hi : (G M).Adj b i) (hj : (G M).Adj b j) (hk : (G M).Adj b k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : N b = {i, j, k} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hi, hj, hk]
  · rw [Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩]
    exact hd.le

private theorem outer_simple_case (hirr : IsIrreducible M) {b : B} (hb : 3 ≤ deg M Finset.univ b)
    (χ : Bicolouring cs) {A : Finset B} (hA : A ⊆ K0 χ)
    {y : B →₀ ℝ} (hy : y ∈ positiveRoots cs) (hya : ∀ i ∈ A, y i = 0)
    {k₁ k₂ k₃ : B} (hA₁ : k₁ ∈ A) (hA₂ : k₂ ∈ A) (hA₃ : k₃ ∈ A)
    (hf₁ : opp₀ k₁ = k₁) (hf₂ : opp₀ k₂ = k₂) (hf₃ : opp₀ k₃ = k₃)
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₂₃ : k₂ ≠ k₃)
    (hp₁ : 2 * form M (simpleRoot k₁) y = -1) (hp₂ : 2 * form M (simpleRoot k₂) y = -1)
    (hp₃ : 2 * form M (simpleRoot k₃) y = -1) : χ.colour b = false := by
  classical
  have hl := edge_label cs hirr hb
  obtain ⟨Q, hQ, hys⟩ := supported_component hy.1 hya
  have hout {k : B} (hk : k ∈ A) : k ∉ Q := fun h => Finset.disjoint_left.mp hQ.2.1 h hk
  obtain ⟨l₁, hkl₁, hy₁, _⟩ := contact hl hy (hya k₁ hA₁) hp₁
  obtain ⟨l₂, hkl₂, hy₂, _⟩ := contact hl hy (hya k₂ hA₂) hp₂
  obtain ⟨l₃, hkl₃, hy₃, _⟩ := contact hl hy (hya k₃ hA₃) hp₃
  have hlin {l : B} (h : y l = 1) : l ∈ Q := hys (Finsupp.mem_support_iff.mpr (h.trans_ne one_ne_zero))
  obtain ⟨p, hp, hpS⟩ := path_to_outside hQ.2.2.2 (hlin hy₁) (hlin hy₂) (hout hA₂) hkl₂
  obtain ⟨q, hq, hqS⟩ := path_to_outside hQ.2.2.2 (hlin hy₁) (hlin hy₃) (hout hA₃) hkl₃
  let S : Set B := {i | i = k₁ ∨ i ∈ p.support ∨ i ∈ q.support}
  have hnp : k₁ ∉ p.support := fun h => (hpS _ h).elim (hout hA₁) h₁₂
  have hnq : k₁ ∉ q.support := fun h => (hqS _ h).elim (hout hA₁) h₁₃
  obtain ⟨d, _, u, huS, v, hvS, w, hwS, hdu, hdv, hdw, huv, huw, hvw⟩ :=
    path_fork (S := S) p q hp hq
      (fun h => (hqS _ h).elim (hout hA₂) h₂₃)
      (fun h => (hpS _ h).elim (hout hA₃) h₂₃.symm)
      hkl₁.symm hnp hnq (Or.inl rfl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
  have hd := three_neighbors_le hdu hdv hdw huv huw hvw
  have he : d = b := (D1.unitProof_D1 B W M cs hirr).1.2.1 d b
    ((branch_iff M d).mpr hd) ((branch_iff M b).mpr hb)
  subst d
  have hp₀ : (SimpleGraph.Walk.cons hkl₁ p).IsPath := hp.cons hnp
  have hq₀ : (SimpleGraph.Walk.cons hkl₁ q).IsPath := hq.cons hnq
  have hSfixed : ∀ i ∈ S, opp₀ i = i := by
    intro i hi
    rcases hi with rfl | hi | hi
    · exact hf₁
    · exact fixed_path_vertices _ hp₀ hf₁ hf₂ i (List.mem_cons_of_mem _ hi)
    · exact fixed_path_vertices _ hq₀ hf₁ hf₃ i (List.mem_cons_of_mem _ hi)
  have hN := neighbors_three (branch_degree cs hirr hb) hdu hdv hdw huv huw hvw
  have hNS (i : B) (hi : (G M).Adj b i) : i ∈ S := by
    have hin : i ∈ N b := mem_neighbors.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hN] at hin
    simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    rcases hin with rfl | rfl | rfl <;> assumption
  have hall : ∀ i : B, thetaV cs (simpleRoot i) = simpleRoot i :=
    fun i => (theta_fixed_iff i).mpr (all_fixed_from_branch hirr hb
      (fun j hj => hSfixed j (hNS j hj)) i)
  by_contra hfalse
  have htrue : χ.colour b = true := Bool.eq_true_of_not_eq_false hfalse
  have hbK : b ∈ K0 χ := mem_K0.mpr (htrue.trans (show k0col cs = true from ite_eq_left hall).symm)
  obtain ⟨l, hbl, hdl⟩ := leaf_at_branch cs hirr hb
  have hlK := (adj_compl_color χ hbl).mp hbK
  have hne {k : B} (hk : k ∈ A) : k ≠ l := fun e => hlK (e ▸ hA hk)
  have hS := hNS l hbl
  rcases hS with h | h | h
  · exact hne hA₁ h.symm
  · exact leaf_avoids_path hdl _ hp₀ (hne hA₁) (hne hA₂) (List.mem_cons_of_mem _ h)
  · exact leaf_avoids_path hdl _ hq₀ (hne hA₁) (hne hA₃) (List.mem_cons_of_mem _ h)

private theorem no_shared_contact (hirr : IsIrreducible M) {b : B} (hb : 3 ≤ deg M Finset.univ b)
    (χ : Bicolouring cs) (hbc : χ.colour b = false) {A : Finset B} (hA : A ⊆ K0 χ)
    {k l : B} (hkA : k ∈ A) (hkl : (G M).Adj k l) (hlf : opp₀ l = l)
    {x y : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs)
    (hxt : tauA χ A x = x) (hyt : tauA χ A y = y)
    (hxA : ∀ a ∈ A, x a = 0) (hyA : ∀ a ∈ A, y a = 0)
    (hxk : 2 * form M (simpleRoot k) x = -1) (hyk : 2 * form M (simpleRoot k) y = -1)
    (hxl : x l = 1) (hyl : y l = 1) (hxy : form M x y = 0) : False := by
  classical
  have hlK : l ∉ K0 χ := (adj_compl_color χ hkl).mp (hA hkA)
  obtain ⟨Q, hQ, hxs⟩ := supported_component hx.1 hxA
  obtain ⟨T, hT, hys⟩ := supported_component hy.1 hyA
  have hlQ := hxs (Finsupp.mem_support_iff.mpr (hxl.trans_ne one_ne_zero))
  have hlT := hys (Finsupp.mem_support_iff.mpr (hyl.trans_ne one_ne_zero))
  have hQT := component_eq hQ hT hlQ hlT
  have hyQ : y.support ⊆ Q := hQT.symm ▸ hys
  clear hQT hys hT hlT
  have uniq (hd : ∀ i ∈ Q, deg M Q i ≤ 2)
      (hf : ∀ i ∈ Q, thetaV cs (simpleRoot i) = simpleRoot i) : False := by
    have he := pathUniqueness B W M cs hirr ⟨b, hb⟩ χ A Q hA hQ hd hf x hx y hy hxt hyt hxs hyQ
    rw [he, root_norm hy.1] at hxy
    exact one_ne_zero hxy
  have hd (i : B) (hi : i ≠ b) : deg M Q i ≤ 2 :=
    (deg_mono (Finset.subset_univ Q) i).trans (degree_off_branch cs hirr hb hi)
  by_cases hbQ : b ∈ Q
  · by_cases hcondition : (¬ ∀ i : B, thetaV cs (simpleRoot i) = simpleRoot i) ∨
        ∃ j ∈ Q, (G M).Adj b j ∧ deg M Finset.univ j = 1
    · obtain ⟨n, hn⟩ := evenCoefficients B W M cs hirr b hb χ hbc A Q hA hQ hbQ
        hcondition x hx hxt hxs l hlQ ((theta_fixed_iff l).mpr hlf) hlK
      rw [hxl] at hn
      have hn' : (1 : ℤ) = 2 * n := by exact_mod_cast hn
      omega
    · have hall : ∀ i : B, thetaV cs (simpleRoot i) = simpleRoot i :=
        not_not.mp (fun h => hcondition (Or.inl h))
      have no_leaf (j : B) (hj : (G M).Adj b j) (hj1 : deg M Finset.univ j = 1) : j ∉ Q :=
        fun hjQ => hcondition (Or.inr ⟨j, hjQ, hj, hj1⟩)
      have no_other (a : B) (ha : a ∈ A) (hak : a ≠ k) (j : B) (hjQ : j ∈ Q)
          (haj : (G M).Adj a j) : False := by
        have hjK : j ∉ K0 χ := (adj_compl_color χ haj).mp (hA ha)
        have coeff (z : B →₀ ℝ) (hz : z ∈ positiveRoots cs) (hzt : tauA χ A z = z)
            (hzl : z l = 1) : 1 ≤ z j := by
          obtain ⟨n, hn⟩ := trivial_parity hirr hb χ hbc hall hQ hz hzt hlQ hjQ hlK hjK
          rw [hzl] at hn
          have h₀ := hz.2 j
          rw [hn] at h₀
          have h₀' : (0 : ℤ) ≤ 1 + 2 * n := by exact_mod_cast h₀
          have hn' : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
          linarith only [hn, hn']
        have pair (z : B →₀ ℝ) (hz : z ∈ positiveRoots cs) (hz0 : z a = 0)
            (h1 : 1 ≤ z j) : 2 * form M (simpleRoot a) z ≤ -1 := by
          have hjN : j ∈ N a := mem_neighbors.mpr ⟨Finset.mem_univ _, haj⟩
          have le := Finset.single_le_sum (f := fun i => z i) (fun i _ => hz.2 i)
            hjN
          rw [twice_pairing (edge_label cs hirr hb), hz0, mul_zero, zero_sub]
          linarith only [le, h1]
        have hpX := pair x hx (hxA a ha) (coeff x hx hxt hxl)
        have hpY := pair y hy (hyA a ha) (coeff y hy hyt hyl)
        have hka := Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hak.symm
          ((mem_K0.mp (hA hkA)).trans (mem_K0.mp (hA ha)).symm)
        have hne : simpleRoot k + simpleRoot a + x + y ≠ 0 := by
          intro h
          have he := congrArg (fun z : B →₀ ℝ => z k) h
          simp [Finsupp.add_apply, simpleRoot, hak, hxA k hkA, hyA k hkA] at he
        have hpos := Glue.geometricForm_pos cs _ hne
        simp only [map_add, LinearMap.add_apply, Glue.geometricForm_simpleRoot_self,
          Glue.geometricForm_comm (M := M) (simpleRoot a) (simpleRoot k),
          Glue.geometricForm_comm (M := M) x (simpleRoot k),
          Glue.geometricForm_comm (M := M) y (simpleRoot k),
          Glue.geometricForm_comm (M := M) x (simpleRoot a),
          Glue.geometricForm_comm (M := M) y (simpleRoot a),
          Glue.geometricForm_comm (M := M) y x, hka, root_norm hx.1, root_norm hy.1, hxy] at hpos
        linarith only [hpos, hpX, hpY, hxk, hyk]
      obtain ⟨j, hbj, hjd⟩ := leaf_at_branch cs hirr hb
      have hjA : j ∈ A := by
        by_contra h
        exact no_leaf j hbj hjd (hQ.2.2.1 b hbQ j h hbj)
      have hjk : j = k := by
        by_contra h
        exact no_other j hjA h b hbQ hbj.symm
      subst j
      have hkQ : k ∉ Q := fun h => Finset.disjoint_left.mp hQ.2.1 h hkA
      have hdB : deg M Q b ≤ 2 := by
        have hlt : deg M Q b < deg M Finset.univ b := by
          change (neighbors M Q b).card < (N b).card
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha =>
            mem_neighbors.mpr ⟨Finset.mem_univ _, (mem_neighbors.mp ha).2⟩, ?_⟩
          intro e
          have hkN : k ∈ N b := mem_neighbors.mpr ⟨Finset.mem_univ _, hbj⟩
          rw [← e] at hkN
          exact hkQ (mem_neighbors.mp hkN).1
        have h3 := branch_degree cs hirr hb
        omega
      exact uniq (fun i _ => if h : i = b then h.symm ▸ hdB else hd i h) (fun i _ => hall i)
  · exact uniq (fun i hi => hd i (fun h => hbQ (h ▸ hi)))
      (fixed_component_off_branch hirr hb hQ hbQ hlQ hlf)

theorem claw : CLAW := by
  classical
  intro B W _ _ M _ _ cs hirr b hb χ A hA y hy z₁ hz₁ z₂ hz₂ z₃ hz₃
    hyt ht₁ ht₂ ht₃ hy₁ hy₂ hy₃ h₁₂ h₁₃ h₂₃ hya ha₁ ha₂ ha₃ he₁ he₂ he₃
  by_cases hyS : IsSA A y
  · refine iff_of_true hyS ?_
    by_contra hbc
    have hfalse : χ.colour b = false := Bool.eq_false_of_not_eq_true hbc
    obtain ⟨k, hk, rfl⟩ := hyS
    have hkf := simple_fixed_node χ hk hyt
    have hzero₁ := ha₁.resolve_left (he₁.mp ⟨k, hk, rfl⟩)
    have hzero₂ := ha₂.resolve_left (he₂.mp ⟨k, hk, rfl⟩)
    have hzero₃ := ha₃.resolve_left (he₃.mp ⟨k, hk, rfl⟩)
    have hl := edge_label cs hirr hb
    obtain ⟨l₁, hkl₁, hl₁, hf₁⟩ := fixed_contact χ hl hz₁ ht₁ (hA hk) hkf (hzero₁ k hk) hy₁
    obtain ⟨l₂, hkl₂, hl₂, hf₂⟩ := fixed_contact χ hl hz₂ ht₂ (hA hk) hkf (hzero₂ k hk) hy₂
    obtain ⟨l₃, hkl₃, hl₃, hf₃⟩ := fixed_contact χ hl hz₃ ht₃ (hA hk) hkf (hzero₃ k hk) hy₃
    by_cases h12 : l₁ = l₂
    · exact no_shared_contact hirr hb χ hfalse hA hk hkl₁ hf₁ hz₁ hz₂ ht₁ ht₂ hzero₁ hzero₂
        hy₁ hy₂ hl₁ (h12.symm ▸ hl₂) h₁₂
    by_cases h13 : l₁ = l₃
    · exact no_shared_contact hirr hb χ hfalse hA hk hkl₁ hf₁ hz₁ hz₃ ht₁ ht₃ hzero₁ hzero₃
        hy₁ hy₃ hl₁ (h13.symm ▸ hl₃) h₁₃
    by_cases h23 : l₂ = l₃
    · exact no_shared_contact hirr hb χ hfalse hA hk hkl₂ hf₂ hz₂ hz₃ ht₂ ht₃ hzero₂ hzero₃
        hy₂ hy₃ hl₂ (h23.symm ▸ hl₃) h₂₃
    have h3 := three_neighbors_le hkl₁ hkl₂ hkl₃ h12 h13 h23
    have hkb := (D1.unitProof_D1 B W M cs hirr).1.2.1 k b
      ((branch_iff M k).mpr h3) ((branch_iff M b).mpr hb)
    subst k
    have hN := neighbors_three (branch_degree cs hirr hb) hkl₁ hkl₂ hkl₃ h12 h13 h23
    have hfix : ∀ i : B, thetaV cs (simpleRoot i) = simpleRoot i := by
      intro i
      apply (theta_fixed_iff i).mpr
      apply all_fixed_from_branch hirr hb ?_ i
      intro j hj
      have hmem : j ∈ neighbors M Finset.univ b := mem_neighbors.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hN] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> assumption
    have hbc' := mem_K0.mp (hA hk)
    rw [hfalse, show k0col cs = true from ite_eq_left hfix] at hbc'
    contradiction
  · refine iff_of_false hyS ?_
    have hzero := hya.resolve_left hyS
    obtain ⟨k₁, hk₁, rfl⟩ := not_not.mp (fun h => hyS (he₁.mpr h))
    obtain ⟨k₂, hk₂, rfl⟩ := not_not.mp (fun h => hyS (he₂.mpr h))
    obtain ⟨k₃, hk₃, rfl⟩ := not_not.mp (fun h => hyS (he₃.mpr h))
    have hne {i j : B} (h : form M (simpleRoot i) (simpleRoot j) = 0) : i ≠ j := by
      rintro rfl
      rw [Glue.geometricForm_simpleRoot_self] at h
      exact one_ne_zero h
    have hfalse := outer_simple_case hirr hb χ hA hy hzero hk₁ hk₂ hk₃
      (simple_fixed_node χ hk₁ ht₁) (simple_fixed_node χ hk₂ ht₂) (simple_fixed_node χ hk₃ ht₃)
      (hne h₁₂) (hne h₁₃) (hne h₂₃)
      (by rwa [Glue.geometricForm_comm]) (by rwa [Glue.geometricForm_comm])
      (by rwa [Glue.geometricForm_comm])
    simp [hfalse]

end Claw

end
end HXP3TAUAux

theorem P3TAU.unitProof_P3TAU : P3TAU.UNIT_P3TAU := by
  exact ⟨HXP3TAUAux.pathUniqueness, HXP3TAUAux.evenCoefficients, HXP3TAUAux.claw⟩
