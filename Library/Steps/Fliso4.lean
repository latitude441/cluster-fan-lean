/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clends
public import Library.Steps.Clnum
public import Library.Steps.Clslice2
public import Library.Steps.Clbase
public import Library.Steps.Fliso1
public import Library.Steps.Reduce

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLENDS (glue extend divide exp_small)
open CLORTH (PP)
open CLHREAL (TD)

/-- no two nodes of `K` are joined in the diagram -/
class CK {B : Type} (M : CoxeterMatrix B) (K : Finset B) : Prop where
  out : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → M k l = 2

section Sb
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- `p` is a basis of Proposition VI.8: solutions on the tube `C + iV`, continuous on its closure, with `p_j(ω_j) > 0` and `p_j(ω_i) = 0` for `i ≠ j`. -/
def IsSB (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) : Prop :=
  (∀ j, CLBOUND.BV cs χ (tube M) (p j)) ∧ ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ i j, p j (cv (ω i)) = if i = j then (s j : ℂ) else 0

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ}

theorem IsSB.edge (hp : IsSB cs χ ω p) : ∃ (s : B → ℝ) (e : B → (B → ℂ) → ℂ), (∀ j, 0 < s j) ∧ CLORTH.IsEdgeBasis cs χ ω e ∧ ∀ j z, p j z = s j * e j z := by
  obtain ⟨h1, s, hs, h2⟩ := hp
  have hsc : ∀ j, (s j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hs j).ne'
  refine ⟨s, fun j z => (s j : ℂ)⁻¹ * p j z, hs, ⟨fun j => ⟨fun z hz => ?_, continuousOn_const.mul (h1 j).2⟩, fun i j => ?_⟩, fun j z => (mul_inv_cancel_left₀ (hsc j) _).symm⟩
  · refine CLSOL.isSol_congr cs χ (Eventually.of_forall fun z => ?_) (CLSOL.isSol_lin cs χ ((h1 j).1 z hz) ((h1 j).1 z hz) (s j : ℂ)⁻¹ 0).1
    simp
  · show (s j : ℂ)⁻¹ * p j (cv (ω i)) = _
    rw [h2]
    split_ifs
    · exact inv_mul_cancel₀ (hsc j)
    · exact mul_zero _

theorem PP_sc {s : B → ℝ} {e : B → (B → ℂ) → ℂ} (h : ∀ j z, p j z = s j * e j z) (x : B → ℝ) (j : B) : PP p x j = s j * PP e x j := by
  show (p j (re2c x)).re = _
  rw [h, Complex.re_ofReal_mul]; rfl

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p)
include hM hω hp

theorem edge_real {x : B → ℝ} (hx : x ∈ cCh M) (j : B) : p j (re2c x) = ((PP p x j : ℝ) : ℂ) := by
  obtain ⟨s, e, hs, he, h⟩ := hp.edge cs χ
  rw [h, CLORTH.edge_real cs hM hω he hx, PP_sc h]; push_cast; rfl

theorem PP_sign {x : B → ℝ} (hx : x ∈ cCh M) (j : B) : 0 ≤ PP p x j ∧ (PP p x j = 0 ↔ prR M (simpleRoot j) x = 0) := by
  obtain ⟨s, e, hs, he, h⟩ := hp.edge cs χ
  have h1 := CLORTH.PP_sign cs hM hω he hx j
  rw [PP_sc h]
  exact ⟨mul_nonneg (hs j).le h1.1, by rw [mul_eq_zero, or_iff_right (hs j).ne']; exact h1.2⟩

theorem PP_open {x : B → ℝ} (hx : x ∈ cCh M) : x ∈ oCh M ↔ ∀ j, 0 < PP p x j :=
  ⟨fun h j => lt_of_le_of_ne (PP_sign cs χ hM hω hp hx j).1 fun h0 => (h j).ne' ((PP_sign cs χ hM hω hp hx j).2.1 h0.symm),
    fun h j => lt_of_le_of_ne (hx j) fun h0 => (h j).ne' ((PP_sign cs χ hM hω hp hx j).2.2 h0.symm)⟩

theorem PP_onto {y : B → ℝ} (hy : ∀ j, 0 ≤ y j) : ∃ x ∈ cCh M, PP p x = y := by
  obtain ⟨s, e, hs, he, h⟩ := hp.edge cs χ
  obtain ⟨x, hx, h1⟩ := CLORTH.PP_onto cs hM hω he (y := fun j => (s j)⁻¹ * y j) fun j => mul_nonneg (inv_pos.2 (hs j)).le (hy j)
  exact ⟨x, hx, funext fun j => by rw [PP_sc h, h1, mul_inv_cancel_left₀ (hs j).ne']⟩

theorem PP_inj : Set.InjOn (PP p) (cCh M) := fun x hx y hy h => by
  obtain ⟨s, e, hs, he, h1⟩ := hp.edge cs χ
  exact CLORTH.PP_inj cs hM hω he hx hy (funext fun j => by have := congrFun h j; rw [PP_sc h1, PP_sc h1] at this; exact mul_left_cancel₀ (hs j).ne' this)

theorem PP_cont : ContinuousOn (PP p) (cCh M) := by
  obtain ⟨s, e, hs, he, h⟩ := hp.edge cs χ
  have h1 : PP p = fun x j => s j * PP e x j := funext fun x => funext fun j => PP_sc h x j
  rw [h1]
  exact continuousOn_pi.2 fun j => continuousOn_const.mul (continuousOn_pi.1 (CLORTH.PP_cont cs hM hω he) j)

theorem PP_hom {x : B → ℝ} (hx : x ∈ cCh M) {t : ℝ} (ht : 0 < t) : PP p (t • x) = t ^ (((χ.order : ℝ) + 2) / 2) • PP p x := by
  obtain ⟨s, e, hs, he, h⟩ := hp.edge cs χ
  funext j
  rw [Pi.smul_apply, PP_sc h, PP_sc h, CLORTH.PP_hom cs hM hω he hx ht, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- a point of the closed chamber with values near those of `x₀` is near `x₀` -/
theorem PP_near' {x₀ : B → ℝ} (hx : x₀ ∈ cCh M) {U : Set (B → ℝ)} (hU : U ∈ 𝓝 x₀) : ∃ ε > 0, ∀ x ∈ cCh M, (∀ j, |PP p x j - PP p x₀ j| < ε) → x ∈ U := by
  obtain ⟨s, e, hs, he, h⟩ := hp.edge cs χ
  obtain ⟨ε, hε, h1⟩ := CLENDS.PP_near cs χ hM hω he hx hU
  have hvm : ∃ r > 0, ∀ j, r ≤ s j := by
    by_cases hB : Nonempty B
    · obtain ⟨j, hj⟩ := Finite.exists_min s
      exact ⟨s j, hs j, hj⟩
    · exact ⟨1, one_pos, fun j => (hB ⟨j⟩).elim⟩
  obtain ⟨r, hr, hrs⟩ := hvm
  refine ⟨r * ε, mul_pos hr hε, fun x hxc h2 => h1 x hxc fun j => ?_⟩
  have h3 := h2 j
  rw [PP_sc h, PP_sc h, ← mul_sub, abs_mul, abs_of_pos (hs j)] at h3
  exact lt_of_mul_lt_mul_left (h3.trans_le (mul_le_mul_of_nonneg_right (hrs j) hε.le)) (hs j).le

theorem IsSB.frame {z : B → ℂ} (hz : z ∈ tube M) : (fderiv ℂ (fun y i => p i y) z).IsInvertible := by
  obtain ⟨s, e, hs, he, h⟩ := hp.edge cs χ
  refine CLBOUND.frame_tube cs χ hM hp.1 (fun F hF => ⟨fun i => F (cv (ω i)) * (s i : ℂ)⁻¹, fun z hz => ?_⟩) hz
  rw [CLBOUND.expand cs χ hM hω he.1 he.2 hF z hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, mul_assoc, inv_mul_cancel_left₀ (by exact_mod_cast (hs i).ne')]
end Sb

/-- the edge basis with its real values on the closed chamber -/
structure ES {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (q : B → (B → ℝ) → ℝ) : Prop where
  sb : IsSB cs χ ω p
  bv : ∀ j, CLBOUND.BV cs χ (OBEDGE.tube M) (p j)
  re : ∀ j, ∀ x ∈ cCh M, p j (re2c x) = ((q j x : ℝ) : ℂ)
  wall : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q j x = 0
  pos : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < q j x

theorem ES.of {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ}
    (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p) : ES cs χ ω p fun j x => PP p x j :=
  ⟨hp, hp.1, fun j x hx => edge_real cs χ hM hω hp hx j, fun j x hx h => (PP_sign cs χ hM hω hp hx j).2.2 h, fun j x hx h => lt_of_le_of_ne (PP_sign cs χ hM hω hp hx j).1 fun h0 => h ((PP_sign cs χ hM hω hp hx j).2.1 h0.symm)⟩

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
/-- the set `K`, with the group as a silent argument -/
def Kc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) : Finset B := K

/-- membership, as a predicate of its own -/
def inK (K : Finset B) (i : B) : Prop := i ∈ K
instance (K : Finset B) : DecidablePred (inK K) := fun i => inferInstanceAs (Decidable (i ∈ K))

/-- the values that belong to the parameter `t`: `e^(t_k)` at the nodes `k` of the colour `c`, `t_i` at the other nodes -/
noncomputable def Vt {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (t : B → ℂ) : B → ℂ := fun j => if j ∈ K then Complex.exp (t j) else t j

/-- the parameters near a face: `Re t_k < m` and `|Im t_k| < A` at the nodes of the colour `c`, `t_i` near the real number `v_i` at the other nodes -/
def JDom {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (v : B → ℝ) (m A δ : ℝ) : Set (B → ℂ) := {t | ∀ j, if j ∈ K then (t j).re < m ∧ |(t j).im| < A else ‖t j - v j‖ < δ}

/-- The open face of the chamber for the colour `c`: the real points `x` of the closed chamber with `(α_j, x) = 0` exactly for the nodes `j` of the colour `c`. -/
def Face {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) : Set (B → ℝ) := {x | x ∈ cCh M ∧ ∀ j, prR M (simpleRoot j) x = 0 ↔ j ∈ K}

/-- `U_c`: the points `z` of `V_ℂ` with `Re (b, z) > 0` for each positive root `b` that is not a simple root of the colour `c`. There is no condition on `(α_k, z)`, `k` of the colour `c`. The set is open and convex and contains the tube `C + iV` and the open face; of the mirrors only `H_k`, `k` of the colour `c`, meet it. -/
def Star (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) : Set (B → ℂ) := {z | ∀ u : Lbl cs, IsNonneg u.1 → (∀ k ∈ Kc χ K, u.1 ≠ simpleRoot k) → 0 < (pr M u.1 z).re}

/-- The frame in the coordinates `Φ`, with the logarithms `τ_k` of `Φ_k²` at a point: `g_k = Φ_k²` for the nodes `k` of the colour `c`, and `g_i = Φ_i + ∑_k (d_ki / 2π) Φ_k² log Φ_k²` for the other nodes, where `log Φ_k²` is the branch near the point with the value `τ_k` there. -/
noncomputable def Frm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (d : B → B → ℝ) (Φ : (B → ℂ) → B → ℂ) (τ : B → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if j ∈ K then Φ z j ^ 2 else Φ z j + ∑ k ∈ Kc χ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Φ z k ^ 2 * (τ k + Complex.log (Φ z k ^ 2 / Complex.exp (τ k))))

theorem gf_two {k l : B} (h : k ≠ l) (h2 : M k l = 2) : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot l) = 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h2]; simp

theorem dK (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K] {p : B → (B → ℂ) → ℂ} {d : B → B → ℝ} (D : TD cs χ p d) {l k : B} (hl : l ∈ Kc χ K) (hk : k ∈ Kc χ K) : d l k = 0 := by
  by_cases h : l = k
  · subst h; exact D.diag l
  · exact D.two l k (CK.out (K := K) l hl k hk h)
end Def
end FLFACE

section
/-! ## Part RFL: the commuting reflections of one colour and the star of the one-colour face -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLHREAL (PR mem_PR wC wC_ptt wC_mul wC_one wC_sj ptt ptt_surj pr_ptt pr_cv pr_sj pr_sj_self sj_PR simple_PR re_pos mem_Dj Dj wa_eq pr_sum gf_sum)

section Rfl
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

theorem mem_Kc {k : B} : k ∈ Kc χ K ↔ k ∈ K := Iff.rfl

theorem gf_K {k l : B} (hk : k ∈ Kc χ K) (hl : l ∈ Kc χ K) (h : k ≠ l) : gf (simpleRoot k) (simpleRoot l) = 0 :=
  gf_two h (CK.out (K := K) k hk l hl h)

theorem al_K {k l : B} (hk : k ∈ Kc χ K) (hl : l ∈ Kc χ K) (h : k ≠ l) : al M k (cv (simpleRoot l)) = 0 := by rw [al, pr_cv, gf_K cs χ K hk hl h]; simp

theorem al_sj {k l : B} (hk : k ∈ Kc χ K) (hl : l ∈ Kc χ K) (h : l ≠ k) (z : B → ℂ) : al M l (wC cs (cs.simple k) z) = al M l z := by
  rw [wC_simple, map_sub, map_smul, al_K cs χ K hl hk h, smul_zero, sub_zero]

theorem al_rf_in {J : Finset B} (hJ : J ⊆ Kc χ K) {k : B} (hk : k ∈ J) (z : B → ℂ) : al M k (rf M J z) = -al M k z := by
  rw [rf_apply, map_sub, map_sum, Finset.sum_eq_single_of_mem k hk fun l hl hlk => by rw [map_smul, al_K cs χ K (hJ hk) (hJ hl) hlk.symm, smul_zero], map_smul, al_self]
  simp only [smul_eq_mul]; ring

theorem al_rf_out {J : Finset B} (hJ : J ⊆ Kc χ K) {k : B} (hk : k ∈ Kc χ K) (hkJ : k ∉ J) (z : B → ℂ) : al M k (rf M J z) = al M k z := by
  rw [rf_apply, map_sub, map_sum, Finset.sum_eq_zero fun l hl => by rw [map_smul, al_K cs χ K hk (hJ hl) fun h => hkJ (h ▸ hl), smul_zero], sub_zero]

theorem rf_insert {J : Finset B} (hJ : J ⊆ Kc χ K) {k : B} (hk : k ∈ Kc χ K) (hkJ : k ∉ J) (z : B → ℂ) : rf M (insert k J) z = wC cs (cs.simple k) (rf M J z) := by
  rw [wC_simple, al_rf_out cs χ K hJ hk hkJ, rf_apply, rf_apply, Finset.sum_insert hkJ]
  abel

theorem rf_sj_out {J : Finset B} (hJ : J ⊆ Kc χ K) {k : B} (hk : k ∈ Kc χ K) (hkJ : k ∉ J) (z : B → ℂ) : rf M J (wC cs (cs.simple k) z) = rf M (insert k J) z := by
  rw [rf_apply, rf_apply, Finset.sum_insert hkJ, Finset.sum_congr rfl fun l hl => by rw [al_sj cs χ K hk (hJ hl) fun h => hkJ (h ▸ hl)], wC_simple]
  abel

theorem rf_sj_in {J : Finset B} (hJ : J ⊆ Kc χ K) {k : B} (hkJ : k ∈ J) (z : B → ℂ) : rf M J (wC cs (cs.simple k) z) = rf M (J.erase k) z := by
  have h := rf_sj_out cs χ K ((Finset.erase_subset k J).trans hJ) (hJ hkJ) (Finset.notMem_erase k J) (wC cs (cs.simple k) z)
  rw [Finset.insert_erase hkJ, wC_sj] at h
  exact h.symm

/-- induction over the products of the reflections -/
theorem rf_ind {P : (B → ℂ) → Prop} (hP : ∀ k ∈ Kc χ K, ∀ z, P z → P (wC cs (cs.simple k) z)) {J : Finset B} (hJ : J ⊆ Kc χ K) : ∀ z, P z → P (rf M J z) := by
  induction J using Finset.induction_on with
  | empty => intro z hz; rwa [rf_empty]
  | insert k J hk ih =>
    intro z hz
    have hJ' := (Finset.insert_subset_iff.1 hJ)
    rw [rf_insert cs χ K hJ'.2 hJ'.1 hk]
    exact hP k hJ'.1 _ (ih hJ'.2 z hz)

theorem rf_mem {J : Finset B} (hJ : J ⊆ Kc χ K) : ∃ g ∈ Subgroup.closure {g : W | ∃ k ∈ Kc χ K, g = cs.simple k}, ∀ z, rf M J z = wC cs g z := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, fun z => by rw [rf_empty, wC_one]⟩
  | insert k J hk ih =>
    have hJ' := (Finset.insert_subset_iff.1 hJ)
    obtain ⟨g, h1, h2⟩ := ih hJ'.2
    exact ⟨cs.simple k * g, Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k, hJ'.1, rfl⟩) h1, fun z => by rw [rf_insert cs χ K hJ'.2 hJ'.1 hk, h2, wC_mul]⟩

theorem rf_rf {J : Finset B} (hJ : J ⊆ Kc χ K) (z : B → ℂ) : rf M J (rf M J z) = z := by
  rw [rf_apply J (rf M J z), Finset.sum_congr rfl fun k hk => by rw [al_rf_in cs χ K hJ hk], rf_apply, sub_sub, ← Finset.sum_add_distrib, Finset.sum_eq_zero, sub_zero]
  intro k _
  rw [← add_smul]
  simp

/-! ### the star -/
theorem mem_Star {z : B → ℂ} : z ∈ Star cs χ K ↔ ∀ b ∈ PR cs, (∀ k ∈ Kc χ K, b ≠ simpleRoot k) → 0 < (pr M b z).re := by
  classical
  refine ⟨fun h b hb => ?_, fun h u hu => ?_⟩
  · exact h ⟨b, (Finset.mem_filter.1 hb).1⟩ (Finset.mem_filter.1 hb).2
  · exact h u.1 (Finset.mem_filter.2 ⟨u.2, hu⟩)

theorem Star_eq : Star cs χ K = ⋂ b : {b // b ∈ PR cs ∧ ∀ k ∈ Kc χ K, b ≠ simpleRoot k}, {z : B → ℂ | 0 < 1 * (pr M b.1 z).re} := by
  ext z
  rw [mem_Star]
  simp

theorem isOpen_Star : IsOpen (Star cs χ K) := by
  rw [Star_eq]
  have : Finite {b // b ∈ PR cs ∧ ∀ k ∈ Kc χ K, b ≠ simpleRoot k} := Finite.of_injective (β := {b // b ∈ PR cs}) (fun b => ⟨b.1, b.2.1⟩) fun a b h => Subtype.ext (by simpa using h)
  exact isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_re.comp (pr M b.1).continuous))

theorem convex_Star : Convex ℝ (Star cs χ K) := by rw [Star_eq]; exact convex_iInter fun b => CLHREAL.convex_re _ _

theorem Star_sj {k : B} (hk : k ∈ Kc χ K) {z : B → ℂ} (hz : z ∈ Star cs χ K) : wC cs (cs.simple k) z ∈ Star cs χ K := by
  rw [mem_Star] at hz ⊢
  intro b hb hbk
  rw [pr_sj]
  refine hz _ (sj_PR cs k hb (hbk k hk)) fun l hl h => ?_
  have h1 : b = σ (cs.simple k) (simpleRoot l) := by
    rw [← h, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  by_cases hlk : l = k
  · subst hlk
    rw [F16.Glue.geometricRepresentation_simple_simpleRoot] at h1
    have h2 := ((mem_PR cs).1 hb).2 l
    rw [h1, Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h2
    linarith
  · rw [F16.Glue.geometricRepresentation_simple_apply, gf_K cs χ K hk hl (Ne.symm hlk), mul_zero, zero_smul, sub_zero] at h1
    exact hbk l hl h1

theorem Star_rf {J : Finset B} (hJ : J ⊆ Kc χ K) {z : B → ℂ} (hz : z ∈ Star cs χ K) : rf M J z ∈ Star cs χ K :=
  rf_ind cs χ K (P := fun z => z ∈ Star cs χ K) (fun k hk z hz => Star_sj cs χ K hk hz) hJ z hz

theorem tube_Star : tube M ⊆ Star cs χ K := fun z hz => (mem_Star cs χ K).2 fun b hb _ => re_pos cs hb hz

theorem out_K {i : B} (hi : i ∉ Kc χ K) : ∀ k ∈ Kc χ K, (simpleRoot i : B →₀ ℝ) ≠ simpleRoot k := fun k hk h => hi (by
  have h1 : (simpleRoot i : B →₀ ℝ) i = simpleRoot k i := by rw [h]
  rw [F16.Glue.simpleRoot_apply_self] at h1
  by_cases hik : k = i
  · exact hik ▸ hk
  · unfold simpleRoot at h1; rw [Finsupp.single_apply, ite_eq_right hik] at h1; norm_num at h1)

theorem Star_out {z : B → ℂ} (hz : z ∈ Star cs χ K) {i : B} (hi : i ∉ Kc χ K) : 0 < (al M i z).re := (mem_Star cs χ K).1 hz _ (simple_PR cs i) (out_K cs χ K hi)

theorem tube_iff {z : B → ℂ} (hz : z ∈ Star cs χ K) : z ∈ tube M ↔ ∀ k ∈ Kc χ K, 0 < (al M k z).re :=
  ⟨fun h k _ => h k, fun h j => if hj : j ∈ Kc χ K then h j hj else Star_out cs χ K hz hj⟩

theorem Dj_of {z : B → ℂ} (hz : z ∈ Star cs χ K) {k : B} (hk : k ∈ Kc χ K) {s : ℝ} (h1 : ∀ l ∈ Kc χ K, l ≠ k → 0 < (al M l z).re) (h2 : 0 < s * (al M k z).im) : z ∈ Dj cs s k := by
  refine (mem_Dj cs).2 ⟨fun b hb hbk => ?_, h2⟩
  by_cases h : ∀ l ∈ Kc χ K, b ≠ simpleRoot l
  · exact (mem_Star cs χ K).1 hz b hb h
  · push Not at h
    obtain ⟨l, hl, rfl⟩ := h
    exact h1 l hl fun h => hbk (h ▸ rfl)

/-- a positive root that is not a simple root of the colour has a positive coordinate at a node of the other colour -/
theorem ex_out {b : B →₀ ℝ} (hb : b ∈ PR cs) (hbk : ∀ k ∈ Kc χ K, b ≠ simpleRoot k) : ∃ i, i ∉ Kc χ K ∧ 0 < b i := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := (mem_PR cs).1 hb
  have h0 : ∀ i, i ∉ Kc χ K → b i = 0 := fun i hi => le_antisymm (hc i hi) (h2 i)
  have h3 : ∀ k ∈ Kc χ K, b k = 0 := fun k hk => by
    have h4 : gf (simpleRoot k) b = b k := by
      rw [show gf (simpleRoot k) b = gf b (simpleRoot k) from F16.Glue.geometricForm_comm _ _, gf_sum, Finset.sum_eq_single k]
      · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
      · intro l _ hl
        by_cases hlK : l ∈ Kc χ K
        · rw [gf_K cs χ K hlK hk hl, mul_zero]
        · rw [h0 l hlK, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    have h5 := ((mem_PR cs).1 (sj_PR cs k hb (hbk k hk))).2 k
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, h4, smul_eq_mul, mul_one] at h5
    linarith [h2 k]
  refine CLHREAL.ne_PR cs hb ?_
  ext i
  by_cases hi : i ∈ Kc χ K
  · exact h3 i hi
  · exact h0 i hi

theorem Face_Star {x : B → ℝ} (hx : x ∈ Face χ K) : re2c x ∈ Star cs χ K := by
  refine (mem_Star cs χ K).2 fun b hb hbk => ?_
  obtain ⟨i, hi, h1⟩ := ex_out cs χ K hb hbk
  have h2 : ∀ j, (pr M (simpleRoot j) (re2c x)).re = prR M (simpleRoot j) x := fun j => by rw [pr_re2c, Complex.ofReal_re]
  rw [pr_sum, Complex.re_sum]
  simp only [Complex.re_ofReal_mul, h2]
  exact Finset.sum_pos' (fun l _ => mul_nonneg (((mem_PR cs).1 hb).2 l) (hx.1 l)) ⟨i, Finset.mem_univ i, mul_pos h1 (lt_of_le_of_ne (hx.1 i) fun h => hi ((mem_Kc cs χ K).2 ((hx.2 i).1 h.symm)))⟩

theorem Face_al {x : B → ℝ} (hx : x ∈ Face χ K) {k : B} (hk : k ∈ Kc χ K) : al M k (re2c x) = 0 := by rw [al, pr_re2c, (hx.2 k).2 ((mem_Kc cs χ K).1 hk), Complex.ofReal_zero]
end Rfl
end FLFACE
end

section
/-! ## Part INV: a function on the tube whose half turns at the mirrors of one colour are trivial, and which is bounded near the face, extends to the star -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLHREAL (PR mem_PR wC wC_ptt wC_mul wC_one wC_sj ptt ptt_surj pr_ptt pr_cv pr_sj pr_sj_self sj_PR simple_PR re_pos mem_Dj Dj wa_eq pr_sum gf_sum isOpen_Dj)

section Inv
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]

/-- the points off the real walls `Re (α_k, z) = 0` -/
def RK {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) : Set (B → ℂ) := {z | ∀ k ∈ Kc χ K, (al M k z).re ≠ 0}
/-- the points on a mirror or on two real walls -/
def ZK {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) : Set (B → ℂ) := {z | (∃ k ∈ Kc χ K, al M k z = 0) ∨ ∃ k ∈ Kc χ K, ∃ l ∈ Kc χ K, k ≠ l ∧ (al M k z).re = 0 ∧ (al M l z).re = 0}
open Classical in
/-- the nodes with a negative real part -/
noncomputable def Jn {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (z : B → ℂ) : Finset B := (Kc χ K).filter fun k => (al M k z).re < 0

theorem mem_Jn {z : B → ℂ} {k : B} : k ∈ Jn χ K z ↔ k ∈ Kc χ K ∧ (al M k z).re < 0 := by classical exact Finset.mem_filter
theorem Jn_sub (z : B → ℂ) : Jn χ K z ⊆ Kc χ K := by classical exact Finset.filter_subset _ _

theorem isClosed_ZK : IsClosed (ZK χ K) := by
  have h : ZK χ K = (⋃ k ∈ Kc χ K, {z | al M k z = 0}) ∪ ⋃ k ∈ Kc χ K, ⋃ l ∈ Kc χ K, ({z | k ≠ l} ∩ ({z | (al M k z).re = 0} ∩ {z | (al M l z).re = 0})) := by
    ext z; simp only [ZK, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, exists_prop]
  rw [h]
  refine IsClosed.union (isClosed_biUnion_finset fun k _ => isClosed_eq (al M k).continuous continuous_const) (isClosed_biUnion_finset fun k _ => isClosed_biUnion_finset fun l _ => ?_)
  exact isClosed_const.inter ((isClosed_eq (al_re_cont k) continuous_const).inter (isClosed_eq (al_re_cont l) continuous_const))

theorem tube_RK {z : B → ℂ} (hz : z ∈ tube M) : z ∈ RK χ K := fun k _ => (hz k).ne'
theorem RK_ZK {z : B → ℂ} (hz : z ∈ RK χ K) : z ∉ ZK χ K := by
  rintro (⟨k, hk, h⟩ | ⟨k, hk, l, hl, _, h, _⟩)
  · exact hz k hk (by rw [h]; rfl)
  · exact hz k hk h

theorem al_sumK {k : B} (hk : k ∈ Kc χ K) (a : B → ℂ) : al M k (∑ l ∈ Kc χ K, a l • cv (simpleRoot l)) = a k := by
  rw [map_sum, Finset.sum_eq_single_of_mem k hk fun l hl hlk => by rw [map_smul, al_K cs χ K hk hl hlk.symm, smul_zero], map_smul, al_self, smul_eq_mul, mul_one]

theorem RK_neBot (z : B → ℂ) : (𝓝[RK χ K] z).NeBot := by
  set w : B → ℂ := ∑ l ∈ Kc χ K, (1 : ℂ) • cv (simpleRoot l) with hw
  have h2 : Tendsto (fun t : ℝ => z + (t : ℂ) • w) (𝓝[>] 0) (𝓝[RK χ K] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun t : ℝ => z + (t : ℂ) • w := by fun_prop
      have h4 := h3.tendsto 0
      simp only [Complex.ofReal_zero, zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · refine (Filter.eventually_all_finset (Kc χ K)).2 fun k hk => ?_
      have h5 : ∀ t : ℝ, (al M k (z + (t : ℂ) • w)).re = (al M k z).re + t := fun t => by
        rw [map_add, map_smul, hw, al_sumK cs χ K hk (fun _ => 1)]; simp
      simp only [h5]
      by_cases h0 : (al M k z).re = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h0, zero_add]; exact (Set.mem_Ioi.1 ht).ne'
      · have h6 : Continuous fun t : ℝ => (al M k z).re + t := by fun_prop
        have h7 : ∀ᶠ t : ℝ in 𝓝 0, (al M k z).re + t ≠ 0 := h6.continuousAt.eventually_ne (by simpa using h0)
        exact mem_nhdsWithin_of_mem_nhds h7
  exact h2.neBot

theorem rf_tube {z : B → ℂ} (hz : z ∈ Star cs χ K) (h : z ∈ RK χ K) : rf M (Jn χ K z) z ∈ tube M := by
  refine (tube_iff cs χ K (Star_rf cs χ K (Jn_sub cs χ K z) hz)).2 fun k hk => ?_
  by_cases hJ : k ∈ Jn χ K z
  · rw [al_rf_in cs χ K (Jn_sub cs χ K z) hJ, Complex.neg_re]
    linarith [((mem_Jn cs χ K).1 hJ).2]
  · rw [al_rf_out cs χ K (Jn_sub cs χ K z) hk hJ]
    exact lt_of_le_of_ne (not_lt.1 fun h' => hJ ((mem_Jn cs χ K).2 ⟨hk, h'⟩)) (h k hk).symm

theorem star_eqOn {F G : (B → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F (Star cs χ K)) (hG : AnalyticOnNhd ℂ G (Star cs χ K)) (h : ∀ z ∈ tube M, F z = G z) : ∀ z ∈ Star cs χ K, F z = G z := by
  obtain ⟨z₀, h0⟩ := tube_ne cs
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_Star cs χ K).isPreconnected (tube_Star cs χ K h0) (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds h0] with z hz; exact h z hz)

variable {f : (B → ℂ) → ℂ}

theorem inv_ext (hf : ∀ z ∈ tube M, AnalyticAt ℂ f z)
    (hT : ∀ k ∈ Kc χ K, ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ g : (B → ℂ) → ℂ, (∀ z ∈ Dj cs s k, AnalyticAt ℂ g z) ∧ (∀ z ∈ tube M, z ∈ Dj cs s k → g z = f z) ∧
      ∀ z ∈ tube M, wC cs (cs.simple k) z ∈ Dj cs s k → g (wC cs (cs.simple k) z) = f z)
    (hb : ∀ z₀ ∈ closure (tube M), z₀ ∈ Star cs χ K → ∃ C, ∀ᶠ z in 𝓝 z₀, z ∈ tube M → ‖f z‖ ≤ C) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ K) ∧ (∀ z ∈ tube M, F z = f z) ∧ ∀ k ∈ Kc χ K, ∀ z ∈ Star cs χ K, F (wC cs (cs.simple k) z) = F z := by
  have hO : IsOpen (Star cs χ K \ ZK χ K) := (isOpen_Star cs χ K).sdiff (isClosed_ZK cs χ K)
  -- local extensions
  have hloc : ∀ z ∈ Star cs χ K \ ZK χ K, ∃ g : (B → ℂ) → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ y in 𝓝[RK χ K] z, f (rf M (Jn χ K y) y) = g y := by
    rintro z ⟨hz, hzZ⟩
    set J := Jn χ K z with hJd
    have hJ := Jn_sub cs χ K z
    have hcr : Tendsto (rf M J) (𝓝 z) (𝓝 (rf M J z)) := (rf M J).continuous.tendsto z
    have hsg : ∀ k ∈ Kc χ K, (al M k z).re ≠ 0 → ∀ᶠ y in 𝓝 z, ((al M k y).re < 0 ↔ (al M k z).re < 0) := fun k _ h0 => by
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · filter_upwards [(al_re_cont k).continuousAt.eventually (gt_mem_nhds h1)] with y hy; exact ⟨fun _ => h1, fun _ => hy⟩
      · filter_upwards [(al_re_cont k).continuousAt.eventually (lt_mem_nhds h1)] with y hy; exact ⟨fun h => absurd h (not_lt.2 hy.le), fun h => absurd h (not_lt.2 h1.le)⟩
    by_cases hR : ∀ k ∈ Kc χ K, (al M k z).re ≠ 0
    · refine ⟨fun y => f (rf M J y), (hf _ (rf_tube cs χ K hz hR)).comp ((rf M J).analyticAt z), mem_nhdsWithin_of_mem_nhds ?_⟩
      filter_upwards [(Filter.eventually_all_finset (Kc χ K)).2 fun k hk => hsg k hk (hR k hk)] with y hy
      have : Jn χ K y = J := by
        ext k; rw [hJd, mem_Jn, mem_Jn]
        exact and_congr_right fun hk => hy k hk
      change f (rf M (Jn χ K y) y) = f (rf M J y)
      rw [this]
    · push Not at hR
      obtain ⟨k₀, hk₀, h0⟩ := hR
      have hne : ∀ l ∈ Kc χ K, l ≠ k₀ → (al M l z).re ≠ 0 := fun l hl hlk h1 => hzZ (Or.inr ⟨l, hl, k₀, hk₀, hlk, h1, h0⟩)
      have him : (al M k₀ z).im ≠ 0 := fun h1 => hzZ (Or.inl ⟨k₀, hk₀, Complex.ext h0 h1⟩)
      have hkJ : k₀ ∉ J := fun h => by have := ((mem_Jn cs χ K).1 h).2; rw [h0] at this; exact lt_irrefl _ this
      obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (al M k₀ z).im := by
        rcases lt_or_gt_of_ne him with h1 | h1
        · exact ⟨-1, Or.inr rfl, by linarith⟩
        · exact ⟨1, Or.inl rfl, by linarith⟩
      have hD : rf M J z ∈ Dj cs s k₀ := Dj_of cs χ K (Star_rf cs χ K hJ hz) hk₀ (fun l hl hlk => by
        by_cases hlJ : l ∈ J
        · rw [al_rf_in cs χ K hJ hlJ, Complex.neg_re]; linarith [((mem_Jn cs χ K).1 hlJ).2]
        · rw [al_rf_out cs χ K hJ hl hlJ]
          exact lt_of_le_of_ne (not_lt.1 fun h' => hlJ ((mem_Jn cs χ K).2 ⟨hl, h'⟩)) (hne l hl hlk).symm) (by rw [al_rf_out cs χ K hJ hk₀ hkJ]; exact hs0)
      obtain ⟨g, g1, g2, g3⟩ := hT k₀ hk₀ s hs
      refine ⟨fun y => g (rf M J y), (g1 _ hD).comp ((rf M J).analyticAt z), ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((Filter.eventually_all_finset ((Kc χ K).erase k₀)).2 fun k hk => hsg k (Finset.mem_of_mem_erase hk) (hne k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))),
        mem_nhdsWithin_of_mem_nhds (hcr.eventually ((isOpen_Dj cs s k₀).mem_nhds hD)), mem_nhdsWithin_of_mem_nhds ((isOpen_Star cs χ K).mem_nhds hz), self_mem_nhdsWithin] with y hy hyD hyS hyR
      have ht := rf_tube cs χ K hyS hyR
      rcases lt_or_gt_of_ne (hyR k₀ hk₀) with h1 | h1
      · have hJy : Jn χ K y = insert k₀ J := by
          ext k; rw [Finset.mem_insert, hJd, mem_Jn, mem_Jn]
          by_cases hk : k = k₀
          · subst hk; simp [hk₀, h1]
          · simp only [hk, false_or]
            exact and_congr_right fun hk' => hy k (Finset.mem_erase.2 ⟨hk, hk'⟩)
        rw [hJy, rf_insert cs χ K hJ hk₀ hkJ] at ht ⊢
        have h2 := g3 _ ht
        rw [wC_sj] at h2
        exact (h2 hyD).symm
      · have hJy : Jn χ K y = J := by
          ext k; rw [hJd, mem_Jn, mem_Jn]
          by_cases hk : k = k₀
          · subst hk; simp [h0, not_lt.2 h1.le]
          · exact and_congr_right fun hk' => hy k (Finset.mem_erase.2 ⟨hk, hk'⟩)
        rw [hJy] at ht ⊢
        exact (g2 _ ht hyD).symm
  obtain ⟨F₁, a1, a2⟩ := CLENDS.glue (f := fun y => f (rf M (Jn χ K y) y)) hO (fun z _ => RK_neBot cs χ K z) hloc
  have a3 : ∀ z ∈ Star cs χ K, z ∈ RK χ K → F₁ z = f (rf M (Jn χ K z) z) := fun z hz hzR => by
    have hzO : z ∈ Star cs χ K \ ZK χ K := ⟨hz, RK_ZK cs χ K hzR⟩
    obtain ⟨g, g1, g2⟩ := hloc z hzO
    exact ((a2 z hzO g g1 g2).self_of_nhds).trans (g2.self_of_nhdsWithin hzR).symm
  -- the second step: extension over `ZK`
  set nn : B → ℕ := fun k => (Fintype.equivFin B k).val with hnn
  have hni : ∀ k l, nn k = nn l → k = l := fun k l h => (Fintype.equivFin B).injective (Fin.ext h)
  set w : B → ℂ := ∑ l ∈ Kc χ K, ((1 : ℂ) + (nn l : ℂ) * Complex.I) • cv (simpleRoot l) with hw
  have hal : ∀ k ∈ Kc χ K, ∀ z ζ, al M k (z + ζ • w) = al M k z + ζ * (1 + (nn k : ℂ) * Complex.I) := fun k hk z ζ => by
    rw [map_add, map_smul, hw, al_sumK cs χ K hk (fun l => (1 : ℂ) + (nn l : ℂ) * Complex.I), smul_eq_mul]
  have hfin : ∀ z, {ζ : ℂ | z + ζ • w ∈ ZK χ K}.Finite := fun z => by
    have h1 : ∀ k ∈ Kc χ K, {ζ : ℂ | al M k (z + ζ • w) = 0}.Finite := fun k hk => Set.Subsingleton.finite fun ζ hζ ζ' hζ' => by
      simp only [Set.mem_setOf_eq, hal k hk] at hζ hζ'
      have h2 : (1 + (nn k : ℂ) * Complex.I) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
      exact mul_right_cancel₀ h2 (add_left_cancel (hζ.trans hζ'.symm))
    have h2 : ∀ k ∈ Kc χ K, ∀ l ∈ Kc χ K, {ζ : ℂ | k ≠ l ∧ (al M k (z + ζ • w)).re = 0 ∧ (al M l (z + ζ • w)).re = 0}.Finite := fun k hk l hl => Set.Subsingleton.finite fun ζ hζ ζ' hζ' => by
      obtain ⟨hkl, e1, e2⟩ := hζ
      obtain ⟨-, e3, e4⟩ := hζ'
      rw [hal k hk] at e1 e3
      rw [hal l hl] at e2 e4
      simp at e1 e2 e3 e4
      have h3 : ((nn k : ℝ) - nn l) ≠ 0 := sub_ne_zero.2 fun h => hkl (hni k l (by exact_mod_cast h))
      have h4 : ζ.im = ζ'.im := by
        refine mul_left_cancel₀ h3 ?_
        linarith [mul_comm ζ.im (nn k : ℝ), mul_comm ζ.im (nn l : ℝ), mul_comm ζ'.im (nn k : ℝ), mul_comm ζ'.im (nn l : ℝ)]
      refine Complex.ext ?_ h4
      rw [h4] at e1
      linarith
    refine ((Set.Finite.biUnion (Finset.finite_toSet (Kc χ K)) h1).union (Set.Finite.biUnion (Finset.finite_toSet (Kc χ K)) fun k hk => Set.Finite.biUnion (Finset.finite_toSet (Kc χ K)) (h2 k hk))).subset ?_
    rintro ζ (⟨k, hk, h⟩ | ⟨k, hk, l, hl, hkl, h, h'⟩)
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨k, hk, h⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, Set.mem_iUnion₂.2 ⟨l, hl, hkl, h, h'⟩⟩)
  have hbd : ∀ z₀ ∈ Star cs χ K, ∃ C, ∀ᶠ z in 𝓝 z₀, z ∉ ZK χ K → ‖F₁ z‖ ≤ C := fun z₀ hz₀ => by
    have h1 : ∀ J ∈ (Kc χ K).powerset, ∃ C, ∀ᶠ z in 𝓝 z₀, rf M J z ∈ tube M → ‖f (rf M J z)‖ ≤ C := fun J hJ => by
      have hJ' := Finset.mem_powerset.1 hJ
      have hcr : Tendsto (rf M J) (𝓝 z₀) (𝓝 (rf M J z₀)) := (rf M J).continuous.tendsto z₀
      by_cases h2 : rf M J z₀ ∈ closure (tube M)
      · obtain ⟨C, hC⟩ := hb _ h2 (Star_rf cs χ K hJ' hz₀)
        exact ⟨C, hcr.eventually hC⟩
      · refine ⟨0, ?_⟩
        filter_upwards [hcr.eventually (isClosed_closure.isOpen_compl.mem_nhds h2)] with z hz hz'
        exact absurd (subset_closure hz') hz
    choose! C hC using h1
    refine ⟨∑ J ∈ (Kc χ K).powerset, |C J|, ?_⟩
    filter_upwards [((Filter.eventually_all_finset _).2 hC).eventually_nhds, (isOpen_Star cs χ K).mem_nhds hz₀] with z hz hzS hzZ
    have h3 : Tendsto (fun y => ‖F₁ y‖) (𝓝[RK χ K] z) (𝓝 ‖F₁ z‖) := (a1 z ⟨hzS, hzZ⟩).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    haveI := RK_neBot cs χ K z
    refine le_of_tendsto h3 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hz, mem_nhdsWithin_of_mem_nhds ((isOpen_Star cs χ K).mem_nhds hzS), self_mem_nhdsWithin] with y h4 h5 h6
    rw [a3 y h5 h6]
    have h7 : Jn χ K y ∈ (Kc χ K).powerset := Finset.mem_powerset.2 (Jn_sub cs χ K y)
    exact ((h4 _ h7 (rf_tube cs χ K h5 h6)).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun J => |C J|) (fun _ _ => abs_nonneg _) h7)
  obtain ⟨F, b1, b2⟩ := CLENDS.extend (isOpen_Star cs χ K) (isClosed_ZK cs χ K) hfin (h := F₁) (fun z hz hzZ => a1 z ⟨hz, hzZ⟩) hbd
  have b3 : ∀ z ∈ Star cs χ K, z ∈ RK χ K → F z = f (rf M (Jn χ K z) z) := fun z hz hzR => (b2 z hz (RK_ZK cs χ K hzR)).trans (a3 z hz hzR)
  have b4 : ∀ z ∈ tube M, F z = f z := fun z hz => by
    rw [b3 z (tube_Star cs χ K hz) (tube_RK cs χ K hz)]
    have : Jn χ K z = ∅ := by
      ext k; rw [mem_Jn]; simp only [Finset.notMem_empty, iff_false, not_and, not_lt]; exact fun _ => (hz k).le
    rw [this, rf_empty]
  refine ⟨F, b1, b4, fun k hk => star_eqOn cs χ K (F := fun z => F (wC cs (cs.simple k) z)) (fun z hz => (b1 _ (Star_sj cs χ K hk hz)).comp ((wC cs (cs.simple k)).analyticAt z)) b1 fun z hz => ?_⟩
  have hsk : ∀ l ∈ Kc χ K, al M l (wC cs (cs.simple k) z) = if l = k then -al M k z else al M l z := fun l hl => by
    split_ifs with h
    · rw [h]; exact pr_sj_self cs k z
    · exact al_sj cs χ K hk hl h z
  have hJ1 : Jn χ K (wC cs (cs.simple k) z) = {k} := by
    ext l; rw [mem_Jn, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h
      rw [hsk l h1, ite_eq_right h] at h2
      exact absurd h2 (not_lt.2 (hz l).le)
    · rintro rfl
      refine ⟨hk, ?_⟩
      rw [hsk l hk, ite_eq_left rfl, Complex.neg_re]; linarith [hz l]
  change F (wC cs (cs.simple k) z) = F z
  rw [b3 _ (Star_sj cs χ K hk (tube_Star cs χ K hz)) (fun l hl => ?_), hJ1, rf_sj_in cs χ K (Finset.singleton_subset_iff.2 hk) (Finset.mem_singleton_self k), Finset.erase_singleton, rf_empty, b4 z hz]
  rw [hsk l hl]
  split_ifs with h
  · rw [Complex.neg_re]; exact neg_ne_zero.2 (hz k).ne'
  · exact (hz l).ne'
end Inv
end FLFACE
end

section
/-! ## Part NFM: the normal form on the star: `p_k = (α_k, z)² u_k`, `p_i = H_i + ∑ (d_ki / π) p_k log (α_k, z)` -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLHREAL (PR mem_PR wC wC_sj pr_sj_self mem_Dj Dj wa_eq IsTurn TD)

section Nfm
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ}

/-- `p_k` extends to the star, and it is invariant -/
theorem ext_k (E : ES cs χ ω p q) (D : TD cs χ p d) {k : B} (hk : k ∈ Kc χ K) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ K) ∧ (∀ z ∈ tube M, F z = p k z) ∧ ∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, F (wC cs (cs.simple l) z) = F z := by
  refine inv_ext cs χ K (fun z hz => ((E.bv k).1 z hz).1) (fun l hl s hs => ?_) fun z₀ hz₀ _ => ?_
  · obtain ⟨F, h1, h2, h3⟩ := D.turn s hs l k
    refine ⟨F, fun z hz => (h1 z hz).1, h2, fun z hz hz' => ?_⟩
    rw [← wa_eq] at hz' ⊢
    rw [← h3 z hz hz', dK cs χ K D hl hk]
    simp
  · exact bd_of_cont (fun z => ‖p k z‖) (((E.bv k).2 z₀ hz₀).norm.mono subset_closure) fun z _ => le_rfl

theorem cl_eq {F G : (B → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F (Star cs χ K)) (hG : ContinuousOn G (closure (tube M))) (h : ∀ z ∈ tube M, F z = G z) {z : B → ℂ} (hz : z ∈ Star cs χ K) (hz' : z ∈ closure (tube M)) : F z = G z := by
  haveI : (𝓝[tube M] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz'
  have h1 : Tendsto F (𝓝[tube M] z) (𝓝 (F z)) := (hF z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto G (𝓝[tube M] z) (𝓝 (G z)) := (hG z hz').mono_left (nhdsWithin_mono _ subset_closure)
  exact tendsto_nhds_unique (h1.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact h y hy)) h2

theorem inv_rf {F : (B → ℂ) → ℂ} (h : ∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, F (wC cs (cs.simple l) z) = F z) {J : Finset B} (hJ : J ⊆ Kc χ K) {z : B → ℂ} (hz : z ∈ Star cs χ K) : F (rf M J z) = F z :=
  (rf_ind cs χ K (P := fun y => y ∈ Star cs χ K ∧ F y = F z) (fun k hk y hy => ⟨Star_sj cs χ K hk hy.1, (h k hk y hy.1).trans hy.2⟩) hJ z ⟨hz, rfl⟩).2

/-- the extension of `p_k` is zero on the mirror `H_k` -/
theorem ext_zero (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : ES cs χ ω p q) {k : B} (hk : k ∈ Kc χ K) {F : (B → ℂ) → ℂ} (h1 : AnalyticOnNhd ℂ F (Star cs χ K)) (h2 : ∀ z ∈ tube M, F z = p k z)
    (h3 : ∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, F (wC cs (cs.simple l) z) = F z) {z : B → ℂ} (hz : z ∈ Star cs χ K) (h0 : al M k z = 0) : F z = 0 := by
  have hJ := Jn_sub cs χ K z
  have hy := Star_rf cs χ K hJ hz
  have hcl : rf M (Jn χ K z) z ∈ closure (tube M) := by
    rw [CLBOUND.closure_tube cs χ hM]
    intro j
    by_cases hj : j ∈ Kc χ K
    · by_cases hJ' : j ∈ Jn χ K z
      · have := al_rf_in cs χ K hJ hJ' z
        change 0 ≤ (al M j _).re
        rw [this, Complex.neg_re]; linarith [((mem_Jn cs χ K).1 hJ').2]
      · have := al_rf_out cs χ K hJ hj hJ' z
        change 0 ≤ (al M j _).re
        rw [this]; exact not_lt.1 fun h' => hJ' ((mem_Jn cs χ K).2 ⟨hj, h'⟩)
    · exact (Star_out cs χ K hy hj).le
  have h4 : al M k (rf M (Jn χ K z) z) = 0 := by
    by_cases hJ' : k ∈ Jn χ K z
    · rw [al_rf_in cs χ K hJ hJ', h0, neg_zero]
    · rw [al_rf_out cs χ K hJ hk hJ', h0]
  rw [← inv_rf cs χ K h3 hJ hz, cl_eq cs χ K h1 (E.bv k).2 h2 hy hcl]
  exact CLBOUND.wall_zero cs χ hM hω (E.bv k) (fun x hx hx0 => by rw [E.re k x hx, E.wall k x hx hx0, Complex.ofReal_zero]) _ hcl h4

/-- `p_k = (α_k, z)² u_k` -/
theorem ext_u (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : ES cs χ ω p q) (D : TD cs χ p d) {k : B} (hk : k ∈ Kc χ K) :
    ∃ u : (B → ℂ) → ℂ, AnalyticOnNhd ℂ u (Star cs χ K) ∧ (∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, u (wC cs (cs.simple l) z) = u z) ∧ ∀ z ∈ tube M, p k z = al M k z ^ 2 * u z := by
  obtain ⟨F, h1, h2, h3⟩ := ext_k cs χ K E D hk
  obtain ⟨v, v1, v2⟩ := CLENDS.divide (isOpen_Star cs χ K) (al_self (M := M) k) h1 fun z hz h0 => ext_zero cs χ K hM hω E hk h1 h2 h3 hz h0
  have v3 : ∀ z ∈ Star cs χ K, v (wC cs (cs.simple k) z) = -v z := star_eqOn cs χ K (F := fun z => v (wC cs (cs.simple k) z)) (G := fun z => -v z) (fun z hz => (v1 _ (Star_sj cs χ K hk hz)).comp ((wC cs (cs.simple k)).analyticAt z)) (fun z hz => (v1 z hz).neg) fun z hz => by
      have hzS := tube_Star cs χ K hz
      have h4 := h3 k hk z hzS
      rw [v2 _ (Star_sj cs χ K hk hzS), v2 z hzS, show al M k (wC cs (cs.simple k) z) = -al M k z from pr_sj_self cs k z] at h4
      exact mul_left_cancel₀ (al_ne hz k) (by linear_combination -h4)
  obtain ⟨u, u1, u2⟩ := CLENDS.divide (isOpen_Star cs χ K) (al_self (M := M) k) v1 fun z hz h0 => by
    have h4 := v3 z hz
    rw [wC_simple, h0, mul_zero, zero_smul, sub_zero] at h4
    exact self_eq_neg.1 h4
  have u3 : ∀ z ∈ tube M, p k z = al M k z ^ 2 * u z := fun z hz => by
    have hzS := tube_Star cs χ K hz
    rw [← h2 z hz, v2 z hzS, u2 z hzS]; ring
  refine ⟨u, u1, fun l hl => star_eqOn cs χ K (F := fun z => u (wC cs (cs.simple l) z)) (fun z hz => (u1 _ (Star_sj cs χ K hl hz)).comp ((wC cs (cs.simple l)).analyticAt z)) u1 fun z hz => ?_, u3⟩
  have hzS := tube_Star cs χ K hz
  have h4 := h3 l hl z hzS
  have hzl := Star_sj cs χ K hl hzS
  rw [v2 _ hzl, u2 _ hzl, v2 z hzS, u2 z hzS] at h4
  have h5 : al M k (wC cs (cs.simple l) z) * al M k (wC cs (cs.simple l) z) = al M k z * al M k z := by
    by_cases h : k = l
    · subst h; rw [show al M k (wC cs (cs.simple k) z) = -al M k z from pr_sj_self cs k z]; ring
    · rw [al_sj cs χ K hl hk h]
  rw [← mul_assoc, ← mul_assoc, h5] at h4
  exact mul_left_cancel₀ (mul_ne_zero (al_ne hz k) (al_ne hz k)) h4

/-- **the normal form** -/
structure NF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) : Prop where
  ua : ∀ k ∈ Kc χ K, AnalyticOnNhd ℂ (u k) (Star cs χ K)
  ui : ∀ k ∈ Kc χ K, ∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, u k (wC cs (cs.simple l) z) = u k z
  ha : ∀ i, i ∉ Kc χ K → AnalyticOnNhd ℂ (H i) (Star cs χ K)
  hi : ∀ i, i ∉ Kc χ K → ∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, H i (wC cs (cs.simple l) z) = H i z
  pk : ∀ k ∈ Kc χ K, ∀ z ∈ tube M, p k z = pr M (simpleRoot k) z ^ 2 * u k z
  pi : ∀ i, i ∉ Kc χ K → ∀ z ∈ tube M, p i z = H i z + ∑ k ∈ Kc χ K, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (pr M (simpleRoot k) z))

theorem ext_h (E : ES cs χ ω p q) (D : TD cs χ p d) {u : B → (B → ℂ) → ℂ} (hu : ∀ k ∈ Kc χ K, AnalyticOnNhd ℂ (u k) (Star cs χ K)) (hpu : ∀ k ∈ Kc χ K, ∀ z ∈ tube M, p k z = al M k z ^ 2 * u k z) (i : B) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ K) ∧ (∀ z ∈ tube M, F z = p i z - ∑ k ∈ Kc χ K, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z))) ∧ ∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, F (wC cs (cs.simple l) z) = F z := by
  have hlog : ∀ k, ∀ z, al M k z ∈ Complex.slitPlane → AnalyticAt ℂ (fun z => Complex.log (al M k z)) z := fun k z hz => ((al M k).analyticAt z).clog hz
  refine inv_ext cs χ K (fun z hz => ?_) (fun l hl s hs => ?_) fun z₀ hz₀ hz₀S => ?_
  · refine ((E.bv i).1 z hz).1.sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((E.bv k).1 z hz).1.mul (hlog k z (Or.inl (hz k)))))
  · choose F h1 h2 h3 using fun j => D.turn s hs l j
    refine ⟨fun z => F i z - ∑ k ∈ Kc χ K, ((d k i / Real.pi : ℝ) : ℂ) * (F k z * Complex.log (al M k z)), fun z hz => ?_, fun z hz hzD => ?_, fun z hz hzD => ?_⟩
    · obtain ⟨h4, h5⟩ := Dj_al cs hz
      refine (h1 i z hz).1.sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((h1 k z hz).1.mul (hlog k z ?_)))
      by_cases hkl : k = l
      · subst hkl; exact Or.inr fun h => by rw [h, mul_zero] at h5; exact lt_irrefl _ h5
      · exact Or.inl (h4 k hkl)
    · simp only [h2 _ z hz hzD]
    · have h4 : ∀ j, F j (wC cs (cs.simple l) z) = p j z + s * Complex.I * d l j * p l z := fun j => by
        rw [← wa_eq] at hzD ⊢; exact (h3 j z hz hzD).symm
      have h5 : al M l (wC cs (cs.simple l) z) = -al M l z := pr_sj_self cs l z
      have h6 := (Dj_al cs hzD).2
      rw [h5] at h6
      have h7 : ∀ k ∈ Kc χ K, ((d k i / Real.pi : ℝ) : ℂ) * (F k (wC cs (cs.simple l) z) * Complex.log (al M k (wC cs (cs.simple l) z))) =
          ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z)) + if k = l then s * Complex.I * d l i * p l z else 0 := fun k hk => by
        rw [h4 k, dK cs χ K D hl hk]
        split_ifs with hkl
        · subst hkl
          rw [h5, log_neg hs h6]
          have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast; field_simp; ring
        · rw [al_sj cs χ K hl hk hkl]; push_cast; ring
      simp only []
      rw [Finset.sum_congr rfl h7, Finset.sum_add_distrib, Finset.sum_ite_eq' (Kc χ K) l, ite_eq_left hl, h4 i]
      ring
  · refine bd_of_cont (fun z => ‖p i z‖ + ∑ k ∈ Kc χ K, |d k i / Real.pi| * (‖u k z‖ * (‖al M k z‖ ^ 3 + ‖al M k z‖ + Real.pi * ‖al M k z‖ ^ 2))) ?_ fun z hz => ?_
    · refine (((E.bv i).2 z₀ hz₀).norm.mono subset_closure).add (ContinuousAt.continuousWithinAt ?_)
      refine tendsto_finsetSum _ fun k hk => ?_
      have h1 := (hu k hk z₀ hz₀S).continuousAt.norm
      have h2 : Continuous fun z => ‖al M k z‖ ^ 3 + ‖al M k z‖ + Real.pi * ‖al M k z‖ ^ 2 := by fun_prop
      exact (h1.mul h2.continuousAt).const_mul _
    · refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hpu k hk z hz, show al M k z ^ 2 * u k z * Complex.log (al M k z) = u k z * (al M k z ^ 2 * Complex.log (al M k z)) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sq_log_bound _) (norm_nonneg _)) (abs_nonneg _)

theorem nf_ex (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : ES cs χ ω p q) (D : TD cs χ p d) : ∃ u H, NF cs χ K p d u H := by
  choose! u u1 u2 u3 using fun k (hk : k ∈ Kc χ K) => ext_u cs χ K hM hω E D hk
  choose H h1 h2 h3 using ext_h cs χ K E D u1 u3
  exact ⟨u, H, ⟨u1, u2, fun i _ => h1 i, fun i _ => h3 i, u3, fun i _ z hz => by rw [h2 i z hz]; exact (sub_add_cancel _ _).symm⟩⟩
end Nfm
end FLFACE
end

section
/-! ## Part JAC: the Jacobian of the normal form is a constant, not 0, times the product of the other positive roots -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLHREAL (PR mem_PR TD simple_PR)

section Jac
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the reduced Jacobian matrix -/
noncomputable def Lm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (z : B → ℂ) : Matrix B B ℂ := Matrix.of fun j m =>
  if j ∈ Kc χ K then 2 * u j z * al M j (Pi.single m 1) + al M j z * fderiv ℂ (u j) z (Pi.single m 1)
  else fderiv ℂ (H j) z (Pi.single m 1) + ∑ k ∈ Kc χ K, ((d k j / Real.pi : ℝ) : ℂ) * (al M k z * u k z * al M k (Pi.single m 1))

/-- the triangular factor -/
noncomputable def Tm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (d : B → B → ℝ) (z : B → ℂ) : Matrix B B ℂ := Matrix.of fun i j =>
  if i ∈ Kc χ K then (if i = j then al M i z else 0) else (if i = j then 1 else 0) + if j ∈ Kc χ K then ((d j i / Real.pi : ℝ) : ℂ) * (al M j z * Complex.log (al M j z)) else 0

theorem det_Tm (z : B → ℂ) : (Tm χ K d z).det = ∏ k ∈ Kc χ K, al M k z := by
  rw [Matrix.twoBlockTriangular_det' (Tm χ K d z) (fun i => inK K i) fun i hi j hj => by
    simp only [Tm, Matrix.of_apply, ite_eq_left ((mem_Kc cs χ K).2 hi)]; exact ite_eq_right (fun h : i = j => hj (h ▸ hi))]
  have h1 : (Tm χ K d z).toSquareBlockProp (fun i => inK K i) = Matrix.diagonal fun i => al M i.1 z := by
    ext i j
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.diagonal_apply]
    simp only [Tm, Matrix.of_apply, ite_eq_left ((mem_Kc cs χ K).2 i.2), Subtype.ext_iff]
  have h2 : (Tm χ K d z).toSquareBlockProp (fun i => ¬ inK K i) = 1 := by
    ext i j
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply]
    simp only [Tm, Matrix.of_apply, ite_eq_right fun h => i.2 ((mem_Kc cs χ K).1 h), ite_eq_right fun h => j.2 ((mem_Kc cs χ K).1 h), add_zero, Subtype.ext_iff]
  rw [h1, h2, Matrix.det_one, mul_one, Matrix.det_diagonal]
  exact (Finset.prod_subtype (Kc χ K) (fun _ => mem_Kc cs χ K) fun k => al M k z).symm

theorem nf_mat (N : NF cs χ K p d u H) {z : B → ℂ} (hz : z ∈ tube M) : CLSOL.Jm p z = Tm χ K d z * Lm χ K d u H z := by
  have hzS := tube_Star cs χ K hz
  have hal : ∀ k, HasFDerivAt (fun z => al M k z) (al M k) z := fun k => (al M k).hasFDerivAt
  have hK : ∀ k ∈ Kc χ K, HasFDerivAt (p k) (al M k z ^ 2 • fderiv ℂ (u k) z + u k z • ((2 * al M k z) • al M k)) z := fun k hk => by
    have h1 : HasFDerivAt (fun z => al M k z ^ 2 * u k z) (al M k z ^ 2 • fderiv ℂ (u k) z + u k z • ((2 * al M k z) • al M k)) z := by
      have h2 := (hal k).pow 2
      have h3 := h2.mul (N.ua k hk z hzS).differentiableAt.hasFDerivAt
      refine h3.congr_fderiv ?_
      ext v; simp
    exact h1.congr_of_eventuallyEq (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hz] with y hy; exact N.pk k hk y hy)
  ext i m
  rw [Matrix.mul_apply]
  simp only [CLSOL.Jm, Matrix.of_apply]
  by_cases hi : i ∈ Kc χ K
  · rw [(hK i hi).fderiv, Finset.sum_eq_single i (fun j _ hj => by simp [Tm, hi, hj.symm]) fun h => absurd (Finset.mem_univ i) h]
    simp only [Tm, Lm, Matrix.of_apply, ite_eq_left hi, ↓reduceIte]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · have h1 : HasFDerivAt (fun z => H i z + ∑ k ∈ Kc χ K, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z)))
        (fderiv ℂ (H i) z + ∑ k ∈ Kc χ K, ((d k i / Real.pi : ℝ) : ℂ) • (p k z • ((al M k z)⁻¹ • al M k) + Complex.log (al M k z) • (al M k z ^ 2 • fderiv ℂ (u k) z + u k z • ((2 * al M k z) • al M k)))) z :=
      (N.ha i hi z hzS).differentiableAt.hasFDerivAt.add (HasFDerivAt.fun_sum fun k hk => ((hK k hk).mul ((hal k).clog (Or.inl (hz k)))).const_mul _)
    have h2 := h1.congr_of_eventuallyEq (f₁ := p i) (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hz] with y hy; exact N.pi i hi y hy)
    rw [h2.fderiv]
    have h3 : ∀ j, Tm χ K d z i j * Lm χ K d u H z j m = (if i = j then Lm χ K d u H z j m else 0) + if j ∈ Kc χ K then ((d j i / Real.pi : ℝ) : ℂ) * (al M j z * Complex.log (al M j z)) * Lm χ K d u H z j m else 0 := fun j => by
      simp only [Tm, Matrix.of_apply, ite_eq_right hi, add_mul, ite_mul, one_mul, zero_mul]
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Lm, Matrix.of_apply, ite_eq_right hi]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left hk]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [N.pk k hk z hz]
    have h4 : al M k z ≠ 0 := al_ne hz k
    change ((d k i / Real.pi : ℝ) : ℂ) * (al M k z ^ 2 * u k z * ((al M k z)⁻¹ * _) + _) = _
    field_simp
    ring

open Classical in
/-- the product of the positive roots that are not simple roots of the colour -/
noncomputable def Rp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (z : B → ℂ) : ℂ := ∏ b ∈ PR cs \ (Kc χ K).image (fun k => simpleRoot k), pr M b z

theorem prodF_split (z : B → ℂ) : CLSOL.prodF cs z = (∏ k ∈ Kc χ K, al M k z) * Rp cs χ K z := by
  classical
  have h1 : CLSOL.prodF cs z = ∏ b ∈ PR cs, pr M b z := prod_PR cs fun b => pr M b z
  have h2 : (Kc χ K).image (fun k => (simpleRoot k : B →₀ ℝ)) ⊆ PR cs := fun b hb => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hb; exact simple_PR cs k
  rw [h1, ← Finset.prod_sdiff h2, Finset.prod_image fun a _ b _ h => CLENDS.simple_inj h, mul_comm]
  unfold Rp
  congr!

theorem Rp_ne {z : B → ℂ} (hz : z ∈ Star cs χ K) : Rp cs χ K z ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.2 fun b hb h => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
  have h3 := (mem_Star cs χ K).1 hz b h1 fun k hk he => h2 (Finset.mem_image.2 ⟨k, hk, he.symm⟩)
  rw [h] at h3; exact lt_irrefl _ h3

theorem jac (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : ES cs χ ω p q) (N : NF cs χ K p d u H) {z : B → ℂ} (hz : z ∈ Star cs χ K) : (Lm χ K d u H z).det ≠ 0 := by
  obtain ⟨C, hC⟩ := CLSOL.det_const cs χ (OBEDGE.isOpen_tube) (OBEDGE.convex_tube) (OBEDGE.noMirror_tube cs) (p := p) fun i z hz => (E.bv i).1 z hz
  have h1 : ∀ z ∈ tube M, (Lm χ K d u H z).det = C * Rp cs χ K z := fun z hz => by
    have h2 := hC z hz
    rw [nf_mat cs χ K N hz, Matrix.det_mul, det_Tm, prodF_split cs χ K] at h2
    have h3 : (∏ k ∈ Kc χ K, al M k z) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => al_ne hz k
    exact mul_left_cancel₀ h3 (by linear_combination h2)
  have h2 : AnalyticOnNhd ℂ (fun z => (Lm χ K d u H z).det) (Star cs χ K) := fun z hz => by
    simp only [Matrix.det_apply]
    refine Finset.analyticAt_fun_sum _ fun τ _ => AnalyticAt.const_smul (Finset.analyticAt_fun_prod _ fun m _ => ?_)
    simp only [Lm, Matrix.of_apply]
    split_ifs with h
    · exact ((analyticAt_const.mul (N.ua _ h z hz)).mul analyticAt_const).add (((al M _).analyticAt z).mul (fd_an (N.ua _ h z hz) _))
    · exact (fd_an (N.ha _ h z hz) _).add (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((((al M k).analyticAt z).mul (N.ua k hk z hz)).mul analyticAt_const))
  have h3 : AnalyticOnNhd ℂ (fun z => C * Rp cs χ K z) (Star cs χ K) := fun z hz => analyticAt_const.mul (by
    classical exact Finset.analyticAt_fun_prod _ fun b _ => (pr M b).analyticAt z)
  have hC0 : C ≠ 0 := by
    rintro rfl
    obtain ⟨z₀, h0⟩ := tube_ne cs
    have h4 := hC z₀ h0
    rw [zero_mul] at h4
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h4
    have hda : DifferentiableAt ℂ (fun z i => p i z) z₀ := differentiableAt_pi.2 fun i => ((E.bv i).1 z₀ h0).1.differentiableAt
    obtain ⟨e, he⟩ := E.sb.frame cs χ hM hω h0
    refine hv ((e : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)).map_eq_zero_iff.1 ?_)
    change (e : (B → ℂ) →L[ℂ] (B → ℂ)) v = 0
    rw [he]
    funext i
    have h5 := congrFun hv0 i
    rw [fderiv_pi fun i => ((E.bv i).1 z₀ h0).1.differentiableAt]
    simp only [ContinuousLinearMap.pi_apply]
    rw [lin_sum]
    exact h5
  rw [star_eqOn cs χ K h2 h3 h1 z hz]
  exact mul_ne_zero hC0 (Rp_ne cs χ K hz)
end Jac
end FLFACE
end

section
/-! ## Part PHI: the coordinates `Φ_k = (α_k, z) √u_k`, `Φ_i = H_i - ∑ (d_ki / 2π) p_k log u_k` near the open face -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLHREAL (PR mem_PR wC wC_sj pr_sj_self TD simple_PR)

section Phi
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the coordinates -/
noncomputable def Ph {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ K then al M j z * Complex.exp (1 / 2 * Complex.log (u j z)) else H j z - ∑ k ∈ Kc χ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (al M k z ^ 2 * u k z * Complex.log (u k z))

/-- the points of the star at which all `u_k` have a positive real part -/
def Gd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (u : B → (B → ℂ) → ℂ) : Set (B → ℂ) := {z | z ∈ Star cs χ K ∧ ∀ k ∈ Kc χ K, 0 < (u k z).re}

theorem ph_in {z : B → ℂ} {k : B} (hk : k ∈ Kc χ K) : Ph χ K d u H z k = al M k z * Complex.exp (1 / 2 * Complex.log (u k z)) := ite_eq_left hk
theorem ph_out {z : B → ℂ} {i : B} (hi : i ∉ Kc χ K) : Ph χ K d u H z i = H i z - ∑ k ∈ Kc χ K, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (al M k z ^ 2 * u k z * Complex.log (u k z)) := ite_eq_right hi

variable (N : NF cs χ K p d u H)
include N

theorem isOpen_Gd : IsOpen (Gd cs χ K u) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  filter_upwards [(isOpen_Star cs χ K).mem_nhds hz.1, (Filter.eventually_all_finset (Kc χ K)).2 fun k hk => (Complex.continuous_re.continuousAt.comp (N.ua k hk z hz.1).continuousAt).eventually (lt_mem_nhds (hz.2 k hk))] with y h1 h2
  exact ⟨h1, h2⟩

theorem Gd_sj {k : B} (hk : k ∈ Kc χ K) {z : B → ℂ} (hz : z ∈ Gd cs χ K u) : wC cs (cs.simple k) z ∈ Gd cs χ K u :=
  ⟨Star_sj cs χ K hk hz.1, fun l hl => by rw [N.ui l hl k hk z hz.1]; exact hz.2 l hl⟩

theorem u_ne {z : B → ℂ} (hz : z ∈ Gd cs χ K u) {k : B} (hk : k ∈ Kc χ K) : u k z ≠ 0 := fun h => by have := hz.2 k hk; rw [h] at this; exact lt_irrefl _ this

theorem ph_an {z : B → ℂ} (hz : z ∈ Gd cs χ K u) : AnalyticAt ℂ (Ph χ K d u H) z := by
  have hl : ∀ k ∈ Kc χ K, AnalyticAt ℂ (fun z => Complex.log (u k z)) z := fun k hk => (N.ua k hk z hz.1).clog (Or.inl (hz.2 k hk))
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold Ph
  split_ifs with hj
  · exact ((al M j).analyticAt z).mul (analyticAt_const.mul (hl j hj)).cexp
  · exact (N.ha j hj z hz.1).sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((((al M k).analyticAt z).pow 2).mul (N.ua k hk z hz.1)).mul (hl k hk)))

theorem ph_sq {z : B → ℂ} (hz : z ∈ Gd cs χ K u) {k : B} (hk : k ∈ Kc χ K) : Ph χ K d u H z k ^ 2 = al M k z ^ 2 * u k z := by
  rw [ph_in cs χ K hk, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  rw [show ((2 : ℕ) : ℂ) * (1 / 2 * Complex.log (u k z)) = Complex.log (u k z) by push_cast; ring, Complex.exp_log (u_ne cs χ K N hz hk)]

theorem al_sq_sj {k l : B} (hk : k ∈ Kc χ K) (hl : l ∈ Kc χ K) (z : B → ℂ) : al M l (wC cs (cs.simple k) z) ^ 2 = al M l z ^ 2 := by
  by_cases h : l = k
  · subst h; rw [show al M l (wC cs (cs.simple l) z) = -al M l z from pr_sj_self cs l z]; ring
  · rw [al_sj cs χ K hk hl h]

theorem ph_sj {k : B} (hk : k ∈ Kc χ K) {z : B → ℂ} (hz : z ∈ Gd cs χ K u) : Ph χ K d u H (wC cs (cs.simple k) z) = Function.update (Ph χ K d u H z) k (-Ph χ K d u H z k) := by
  funext j
  by_cases hj : j ∈ Kc χ K
  · rw [ph_in cs χ K hj, N.ui j hj k hk z hz.1]
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, ph_in cs χ K hj, show al M j (wC cs (cs.simple j) z) = -al M j z from pr_sj_self cs j z]; ring
    · rw [Function.update_of_ne hjk, ph_in cs χ K hj, al_sj cs χ K hk hj hjk]
  · rw [Function.update_of_ne (fun h : j = k => hj (h ▸ hk)), ph_out cs χ K hj, ph_out cs χ K hj, N.hi j hj k hk z hz.1]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [al_sq_sj cs χ K N hk hl, N.ui l hl k hk z hz.1]

theorem ph_zero {z : B → ℂ} {k : B} (hk : k ∈ Kc χ K) : Ph χ K d u H z k = 0 ↔ al M k z = 0 := by
  rw [ph_in cs χ K hk, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

theorem ph_log {z : B → ℂ} (hz : z ∈ Gd cs χ K u) (hzt : z ∈ tube M) {k : B} (hk : k ∈ Kc χ K) : 2 * Complex.log (Ph χ K d u H z k) = 2 * Complex.log (al M k z) + Complex.log (u k z) := by
  have ha : al M k z ≠ 0 := al_ne hzt k
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hzt k : 0 < (al M k z).re))
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hz.2 k hk))
  have h3 : Ph χ K d u H z k = Complex.exp (Complex.log (al M k z) + 1 / 2 * Complex.log (u k z)) := by rw [ph_in cs χ K hk, Complex.exp_add, Complex.exp_log ha]
  have h4 : (Complex.log (al M k z) + 1 / 2 * Complex.log (u k z)).im = Complex.arg (al M k z) + Complex.arg (u k z) / 2 := by
    rw [Complex.add_im, Complex.log_im, show (1 / 2 : ℂ) * Complex.log (u k z) = ((1 / 2 : ℝ) : ℂ) * Complex.log (u k z) by push_cast; ring, Complex.im_ofReal_mul, Complex.log_im]; ring
  rw [abs_lt] at h1 h2
  rw [h3, Complex.log_exp (by rw [h4]; linarith [Real.pi_pos]) (by rw [h4]; linarith [Real.pi_pos])]
  ring

theorem ph_pi {z : B → ℂ} (hz : z ∈ Gd cs χ K u) (hzt : z ∈ tube M) {i : B} (hi : i ∉ Kc χ K) :
    p i z = Ph χ K d u H z i + ∑ k ∈ Kc χ K, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (p k z * (2 * Complex.log (al M k z) + Complex.log (u k z))) := by
  rw [N.pi i hi z hzt, ph_out cs χ K hi, sub_add, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [N.pk k hk z hzt]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp; ring

omit N in
/-- an invariant holomorphic function on the star that is real on the chamber is real at all real points -/
theorem real_ext {F : (B → ℂ) → ℂ} (h1 : AnalyticOnNhd ℂ F (Star cs χ K)) (h3 : ∀ l ∈ Kc χ K, ∀ z ∈ Star cs χ K, F (wC cs (cs.simple l) z) = F z) (h : ∀ x ∈ oCh M, (F (re2c x)).im = 0)
    {x : B → ℝ} (hx : re2c x ∈ Star cs χ K) : (F (re2c x)).im = 0 := by
  set w : B → ℝ := ∑ l ∈ Kc χ K, (simpleRoot l : B → ℝ) with hw
  have hwc : re2c w = ∑ l ∈ Kc χ K, (1 : ℂ) • cv (simpleRoot l) := by
    funext i; simp [re2c, cv, hw, Finset.sum_apply]
  have h4 : ∀ t : ℝ, re2c (x + t • w) = re2c x + (t : ℂ) • re2c w := fun t => by funext i; simp [re2c]
  have h5 : Tendsto (fun t : ℝ => re2c (x + t • w)) (𝓝[>] 0) (𝓝 (re2c x)) := by
    simp only [h4]
    have h6 : Continuous fun t : ℝ => re2c x + (t : ℂ) • re2c w := by fun_prop
    have h7 := h6.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  have h6 : ∀ᶠ t : ℝ in 𝓝[>] 0, re2c (x + t • w) ∈ RK χ K := by
    refine (Filter.eventually_all_finset (Kc χ K)).2 fun k hk => ?_
    have h5 : ∀ t : ℝ, (al M k (re2c (x + t • w))).re = (al M k (re2c x)).re + t := fun t => by
      rw [h4, map_add, map_smul, hwc, al_sumK cs χ K hk (fun _ => 1)]; simp
    simp only [h5]
    by_cases h0 : (al M k (re2c x)).re = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h0, zero_add]; exact (Set.mem_Ioi.1 ht).ne'
    · have h6 : Continuous fun t : ℝ => (al M k (re2c x)).re + t := by fun_prop
      exact mem_nhdsWithin_of_mem_nhds (h6.continuousAt.eventually_ne (by simpa using h0))
  have h7 : ∀ᶠ t : ℝ in 𝓝[>] 0, (F (re2c (x + t • w))).im = 0 := by
    filter_upwards [h6, h5.eventually ((isOpen_Star cs χ K).mem_nhds hx)] with t ht htS
    obtain ⟨y, hy⟩ := rf_real (M := M) (Jn χ K (re2c (x + t • w))) (x + t • w)
    have h8 := rf_tube cs χ K htS ht
    rw [← inv_rf cs χ K h3 (Jn_sub cs χ K (re2c (x + t • w))) htS, hy]
    rw [hy] at h8
    exact h y (re2c_tube.1 h8)
  have h8 : Tendsto (fun t : ℝ => (F (re2c (x + t • w))).im) (𝓝[>] 0) (𝓝 (F (re2c x)).im) := (Complex.continuous_im.continuousAt.comp (h1 _ hx).continuousAt).tendsto.comp h5
  exact tendsto_nhds_unique (h8.congr' h7) tendsto_const_nhds

theorem u_chamber (E : ES cs χ ω p q) {k : B} (hk : k ∈ Kc χ K) {x : B → ℝ} (hx : x ∈ oCh M) : ∃ r : ℝ, 0 < r ∧ u k (re2c x) = r := by
  have h1 := N.pk k hk (re2c x) (re2c_tube.2 hx)
  have hx' : x ∈ cCh M := fun j => (hx j).le
  rw [E.re k x hx', pr_re2c] at h1
  have h2 := hx k
  refine ⟨q k x / prR M (simpleRoot k) x ^ 2, div_pos (E.pos k x hx' h2.ne') (by positivity), ?_⟩
  have h3 : ((prR M (simpleRoot k) x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  push_cast
  rw [h1]; field_simp

theorem u_real (E : ES cs χ ω p q) {k : B} (hk : k ∈ Kc χ K) {x : B → ℝ} (hx : re2c x ∈ Star cs χ K) : (u k (re2c x)).im = 0 :=
  real_ext cs χ K (N.ua k hk) (fun l hl => N.ui k hk l hl) (fun y hy => by obtain ⟨r, _, h⟩ := u_chamber cs χ K N E hk hy; rw [h, Complex.ofReal_im]) hx

theorem h_real (E : ES cs χ ω p q) {i : B} (hi : i ∉ Kc χ K) {x : B → ℝ} (hx : re2c x ∈ Star cs χ K) : (H i (re2c x)).im = 0 := by
  refine real_ext cs χ K (N.ha i hi) (fun l hl => N.hi i hi l hl) (fun y hy => ?_) hx
  have h1 := N.pi i hi (re2c y) (re2c_tube.2 hy)
  have hy' : y ∈ cCh M := fun j => (hy j).le
  have h2 : H i (re2c y) = ((q i y - ∑ k ∈ Kc χ K, d k i / Real.pi * (q k y * Real.log (prR M (simpleRoot k) y)) : ℝ) : ℂ) := by
    rw [E.re i y hy'] at h1
    push_cast
    rw [h1, eq_sub_iff_add_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [E.re k y hy', pr_re2c, Complex.ofReal_log (hy k).le]; push_cast; ring
  rw [h2, Complex.ofReal_im]

/-- at a point of the open face `u_k > 0` -/
theorem face_Gd (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : ES cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ K) : re2c x₀ ∈ Gd cs χ K u := by
  have hS := Face_Star cs χ K hx
  refine ⟨hS, fun k hk => ?_⟩
  have h0 : u k (re2c x₀) ≠ 0 := fun h => by
    refine jac cs χ K hM hω E N hS (Matrix.det_eq_zero_of_row_eq_zero k fun m => ?_)
    simp only [Lm, Matrix.of_apply, ite_eq_left hk]
    rw [h, Face_al cs χ K hx hk]; ring
  have h1 : 0 ≤ (u k (re2c x₀)).re := by
    have h2 : x₀ ∈ closure (oCh M) := by
      obtain ⟨φ, hφ⟩ := ex_model cs
      rw [closure_oCh cs hφ hM hω χ]; exact hx.1
    haveI : (𝓝[oCh M] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    have h3 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
    have h4 : Tendsto (fun x => (u k (re2c x)).re) (𝓝[oCh M] x₀) (𝓝 (u k (re2c x₀)).re) :=
      ((Complex.continuous_re.continuousAt.comp (N.ua k hk _ hS).continuousAt).tendsto.comp h3.continuousAt).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨r, hr, h⟩ := u_chamber cs χ K N E hk hy
    rw [h, Complex.ofReal_re]; exact hr.le
  exact lt_of_le_of_ne h1 fun h => h0 (Complex.ext h.symm (u_real cs χ K N E hk hS))

/-- at a point of the open face the derivative of `Φ` is invertible -/
theorem ph_inv (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : ES cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ K) : (fderiv ℂ (Ph χ K d u H) (re2c x₀)).IsInvertible := by
  have hG := face_Gd cs χ K N hM hω E hx
  have hda : ∀ j, DifferentiableAt ℂ (fun z => Ph χ K d u H z j) (re2c x₀) := fun j => (analyticAt_pi_iff.1 (ph_an cs χ K N hG) j).differentiableAt
  have hal : ∀ k, HasFDerivAt (fun z => al M k z) (al M k) (re2c x₀) := fun k => (al M k).hasFDerivAt
  refine inv_of_ker fun v hv => ?_
  have hv' : ∀ j, fderiv ℂ (fun z => Ph χ K d u H z j) (re2c x₀) v = 0 := fun j => by
    have h1 := congrFun hv j
    rw [show Ph χ K d u H = fun z j => Ph χ K d u H z j from rfl, fderiv_pi hda] at h1
    exact h1
  have hk0 : ∀ k ∈ Kc χ K, al M k v = 0 := fun k hk => by
    have h1 := hv' k
    simp only [ph_in cs χ K hk] at h1
    have h2 : DifferentiableAt ℂ (fun z => Complex.exp (1 / 2 * Complex.log (u k z))) (re2c x₀) := (analyticAt_const.mul ((N.ua k hk _ hG.1).clog (Or.inl (hG.2 k hk)))).cexp.differentiableAt
    rw [((hal k).fun_mul h2.hasFDerivAt).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Face_al cs χ K hx hk, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.exp_ne_zero _)
  have hi0 : ∀ i, i ∉ Kc χ K → fderiv ℂ (H i) (re2c x₀) v = 0 := fun i hi => by
    have h1 := hv' i
    simp only [ph_out cs χ K hi] at h1
    have h2 : ∀ k ∈ Kc χ K, HasFDerivAt (fun z => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (al M k z ^ 2 * u k z * Complex.log (u k z))) (0 : (B → ℂ) →L[ℂ] ℂ) (re2c x₀) := fun k hk => by
      have h3 : DifferentiableAt ℂ (fun z => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (al M k z * (u k z * Complex.log (u k z)))) (re2c x₀) :=
        (analyticAt_const.mul (((al M k).analyticAt _).mul ((N.ua k hk _ hG.1).mul ((N.ua k hk _ hG.1).clog (Or.inl (hG.2 k hk)))))).differentiableAt
      have h4 := (hal k).mul h3.hasFDerivAt
      have h5 := h4.congr_fderiv (g' := (0 : (B → ℂ) →L[ℂ] ℂ)) (by ext v; simp [Face_al cs χ K hx hk])
      exact h5.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    have h3 := (N.ha i hi _ hG.1).differentiableAt.hasFDerivAt.sub (HasFDerivAt.fun_sum h2)
    rw [Finset.sum_const_zero, sub_zero] at h3
    rw [← h3.fderiv]; exact h1
  by_contra hne
  refine jac cs χ K hM hω E N hG.1 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hne, ?_⟩)
  funext j
  change ∑ m, Lm χ K d u H (re2c x₀) j m * v m = 0
  by_cases hj : j ∈ Kc χ K
  · have h1 := hk0 j hj
    rw [lin_sum] at h1
    simp only [Lm, Matrix.of_apply, ite_eq_left hj, Face_al cs χ K hx hj, zero_mul, add_zero, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h1, mul_zero, mul_zero]
  · have h1 := hi0 j hj
    rw [lin_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Lm, Matrix.of_apply, ite_eq_right hj]
    rw [Finset.sum_eq_zero fun k hk => by rw [Face_al cs χ K hx hk]; ring, add_zero]
end Phi
end FLFACE
end

section
/-! ## Part FRM: the solutions in the coordinates `Φ` -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLHREAL (PR mem_PR wC wC_sj pr_sj_self TD simple_PR)

section Frm
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the frame with the logarithms `t_k` of `Φ_k²` at the point -/
noncomputable def Fg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (t : B → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ K then Ph χ K d u H z j ^ 2 else Ph χ K d u H z j + ∑ k ∈ Kc χ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ K d u H z k ^ 2 * (t k + Complex.log (Ph χ K d u H z k ^ 2 / Complex.exp (t k))))

theorem fg_in {t z : B → ℂ} {k : B} (hk : k ∈ Kc χ K) : Fg χ K d u H t z k = Ph χ K d u H z k ^ 2 := ite_eq_left hk
theorem fg_out {t z : B → ℂ} {i : B} (hi : i ∉ Kc χ K) : Fg χ K d u H t z i = Ph χ K d u H z i + ∑ k ∈ Kc χ K, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ K d u H z k ^ 2 * (t k + Complex.log (Ph χ K d u H z k ^ 2 / Complex.exp (t k)))) := ite_eq_right hi

variable (N : NF cs χ K p d u H)
include N

/-- `Φ_k²` near the point is in the right half plane, relative to its value at the point -/
theorem ph_near {t z₁ : B → ℂ} (hz : z₁ ∈ Gd cs χ K u) (ht : ∀ k ∈ Kc χ K, Ph χ K d u H z₁ k ^ 2 = Complex.exp (t k)) : ∀ᶠ z in 𝓝 z₁, z ∈ Gd cs χ K u ∧ ∀ k ∈ Kc χ K, Ph χ K d u H z k ^ 2 / Complex.exp (t k) ∈ Complex.slitPlane := by
  refine Filter.Eventually.and ((isOpen_Gd cs χ K N).mem_nhds hz) ((Filter.eventually_all_finset (Kc χ K)).2 fun k hk => ?_)
  have h1 : ContinuousAt (fun z => Ph χ K d u H z k ^ 2 / Complex.exp (t k)) z₁ := (((analyticAt_pi_iff.1 (ph_an cs χ K N hz) k).pow 2).continuousAt).div_const _
  refine h1.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
  show Ph χ K d u H z₁ k ^ 2 / Complex.exp (t k) ∈ Complex.slitPlane
  rw [ht k hk, div_self (Complex.exp_ne_zero _)]; exact Complex.one_mem_slitPlane

theorem fg_an {t z : B → ℂ} (hz : z ∈ Gd cs χ K u) (h : ∀ k ∈ Kc χ K, Ph χ K d u H z k ^ 2 / Complex.exp (t k) ∈ Complex.slitPlane) : AnalyticAt ℂ (Fg χ K d u H t) z := by
  have hp := analyticAt_pi_iff.1 (ph_an cs χ K N hz)
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold Fg
  split_ifs with hj
  · exact (hp j).pow 2
  · exact (hp j).add (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((hp k).pow 2).mul (analyticAt_const.add ((((hp k).pow 2).div analyticAt_const (Complex.exp_ne_zero _)).clog (h k hk)))))

/-- **the functions `g_j` are solutions** -/
theorem fg_sol (E : ES cs χ ω p q) {t z₁ : B → ℂ} (hz : z₁ ∈ Gd cs χ K u) (ht : ∀ k ∈ Kc χ K, Ph χ K d u H z₁ k ^ 2 = Complex.exp (t k)) (j : B) : IsSol cs χ (fun z => Fg χ K d u H t z j) z₁ := by
  have hne : ∀ k ∈ Kc χ K, al M k z₁ ≠ 0 := fun k hk h => by
    have h1 := ht k hk
    rw [(ph_zero cs χ K N hk).2 h] at h1
    exact Complex.exp_ne_zero _ (by rw [← h1]; ring)
  have hreg : ∀ b ∈ PR cs, pr M b z₁ ≠ 0 := fun b hb => by
    by_cases h : ∃ k ∈ Kc χ K, b = simpleRoot k
    · obtain ⟨k, hk, rfl⟩ := h; exact hne k hk
    · push_neg at h
      intro h0
      have := (mem_Star cs χ K).1 hz.1 b hb h
      rw [h0] at this; exact lt_irrefl _ this
  have hN := ph_near cs χ K N hz ht
  have hNe : ∀ᶠ z in 𝓝 z₁, ∀ k ∈ Kc χ K, al M k z ≠ 0 := (Filter.eventually_all_finset (Kc χ K)).2 fun k hk => (al M k).continuous.continuousAt.eventually_ne (hne k hk)
  refine sol_dense cs χ (analyticAt_pi_iff.1 (fg_an cs χ K N hz hN.self_of_nhds.2) j) hreg (S := RK χ K) (RK_neBot cs χ K) ?_
  filter_upwards [hN.eventually_nhds, hNe] with z hzN hzne hzR
  have hzG : z ∈ Gd cs χ K u := hzN.self_of_nhds.1
  set J := Jn χ K z with hJ
  have hJK : J ⊆ Kc χ K := Jn_sub cs χ K z
  obtain ⟨g, -, hg⟩ := rf_mem cs χ K hJK
  have hzt : rf M J z ∈ tube M := rf_tube cs χ K hzG.1 hzR
  have hwt : ∀ᶠ w in 𝓝 z, rf M J w ∈ tube M := (rf M J).continuous.continuousAt.eventually ((isOpen_tube).mem_nhds hzt)
  have hps : ∀ i, IsSol cs χ (fun w => p i (rf M J w)) z := fun i => by
    have h1 := CLHREAL.sol_act cs χ g (f := p i) (z₀ := z) (by rw [← hg]; exact (E.bv i).1 _ hzt)
    simpa only [hg] using h1
  have hGr : ∀ {w}, w ∈ Gd cs χ K u → rf M J w ∈ Gd cs χ K u := fun {w} hw => rf_ind cs χ K (P := fun w => w ∈ Gd cs χ K u) (fun k hk z hz => Gd_sj cs χ K N hk hz) hJK w hw
  have hur : ∀ k ∈ Kc χ K, ∀ w ∈ Star cs χ K, u k (rf M J w) = u k w := fun k hk w hw => inv_rf cs χ K (N.ui k hk) hJK hw
  have hasq : ∀ k ∈ Kc χ K, ∀ w, al M k (rf M J w) ^ 2 = al M k w ^ 2 := fun k hk w => by
    by_cases h : k ∈ J
    · rw [al_rf_in cs χ K hJK h]; ring
    · rw [al_rf_out cs χ K hJK hk h]
  have hpk : ∀ k ∈ Kc χ K, ∀ᶠ w in 𝓝 z, Ph χ K d u H w k ^ 2 = p k (rf M J w) := fun k hk => by
    filter_upwards [hwt, hzN] with w h1 h2
    rw [ph_sq cs χ K N h2.1 hk, N.pk k hk _ h1, hur k hk w h2.1.1]
    show _ = al M k (rf M J w) ^ 2 * _
    rw [hasq k hk]
  by_cases hj : j ∈ Kc χ K
  · refine CLSOL.isSol_congr cs χ ?_ (hps j)
    filter_upwards [hpk j hj] with w h1
    rw [fg_in cs χ K hj, h1]
  · -- the logarithms
    let L : B → (B → ℂ) → ℂ := fun k w => t k + Complex.log (Ph χ K d u H w k ^ 2 / Complex.exp (t k)) - (2 * Complex.log (al M k (rf M J w)) + Complex.log (u k w))
    have hL : ∀ k ∈ Kc χ K, ∀ᶠ w in 𝓝 z, L k w = L k z := fun k hk => by
      refine log_const ?_ ?_
      · have a1 : ContinuousAt (fun w => Complex.log (Ph χ K d u H w k ^ 2 / Complex.exp (t k))) z :=
          ((((analyticAt_pi_iff.1 (ph_an cs χ K N hzG) k).pow 2).div analyticAt_const (Complex.exp_ne_zero _)).clog (hzN.self_of_nhds.2 k hk)).continuousAt
        have a2 : ContinuousAt (fun w => Complex.log (al M k (rf M J w))) z :=
          (((al M k).analyticAt _).comp ((rf M J).analyticAt z)).clog (Or.inl (hzt k)) |>.continuousAt
        have a3 : ContinuousAt (fun w => Complex.log (u k w)) z := ((N.ua k hk z hzG.1).clog (Or.inl (hzG.2 k hk))).continuousAt
        exact (continuousAt_const.add a1).sub ((continuousAt_const.mul a2).add a3)
      · filter_upwards [hwt, hzN, hNe.self_of_nhds |> fun _ => (al M k).continuous.continuousAt.eventually_ne (hzne k hk)] with w h1 h2 h3
        have h4 : al M k (rf M J w) ≠ 0 := al_ne h1 k
        have h5 := u_ne cs χ K N h2.1 hk
        have h6 : Ph χ K d u H w k ^ 2 ≠ 0 := by rw [ph_sq cs χ K N h2.1 hk]; exact mul_ne_zero (pow_ne_zero _ h3) h5
        have h7 : Complex.exp (2 * Complex.log (al M k (rf M J w))) = al M k (rf M J w) ^ 2 := by
          rw [show (2 : ℂ) * Complex.log (al M k (rf M J w)) = ((2 : ℕ) : ℂ) * Complex.log (al M k (rf M J w)) by norm_num, Complex.exp_nat_mul, Complex.exp_log h4]
        show Complex.exp (t k + Complex.log (Ph χ K d u H w k ^ 2 / Complex.exp (t k)) - (2 * Complex.log (al M k (rf M J w)) + Complex.log (u k w))) = 1
        rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log (div_ne_zero h6 (Complex.exp_ne_zero _)), Complex.exp_log h5, mul_div_cancel₀ _ (Complex.exp_ne_zero _), h7, hasq k hk, ph_sq cs χ K N h2.1 hk]
        exact div_self (mul_ne_zero (pow_ne_zero _ h3) h5)
    have hpi : ∀ᶠ w in 𝓝 z, p j (rf M J w) + 1 * ∑ k ∈ Kc χ K, (((d k j / (2 * Real.pi) : ℝ) : ℂ) * L k z) * p k (rf M J w) = Fg χ K d u H t w j := by
      filter_upwards [hwt, hzN, (Filter.eventually_all_finset (Kc χ K)).2 hL, (Filter.eventually_all_finset (Kc χ K)).2 hpk] with w h1 h2 h3 h4
      rw [fg_out cs χ K hj, ph_pi cs χ K N (hGr h2.1) h1 hj]
      have h5 : Ph χ K d u H (rf M J w) j = Ph χ K d u H w j := by
        rw [ph_out cs χ K hj, ph_out cs χ K hj, inv_rf cs χ K (N.hi j hj) hJK h2.1.1]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hasq k hk, hur k hk w h2.1.1]
      rw [h5, one_mul, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← h3 k hk, h4 k hk, hur k hk w h2.1.1]
      show _ + _ * (t k + Complex.log (Ph χ K d u H w k ^ 2 / Complex.exp (t k)) - (2 * Complex.log (al M k (rf M J w)) + Complex.log (u k w))) * _ = _
      rw [h4 k hk]; ring
    refine CLSOL.isSol_congr cs χ (hpi.mono fun w h => ?_) (CLSOL.isSol_lin cs χ (hps j) (CLHREAL.sol_sum cs χ (Kc χ K) hps fun k => ((d k j / (2 * Real.pi) : ℝ) : ℂ) * L k z) 1 1).1
    show 1 * p j (rf M J w) + 1 * _ = _
    rw [one_mul]; exact h
end Frm
end FLFACE
end

section

open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLORTH (PP)
open CLHREAL (PR mem_PR wC wC_sj pr_sj_self TD simple_PR)

section Lift
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the turn of the parameter by `2πi` at the node `k` -/
noncomputable def sh {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (d : B → B → ℝ) (k : B) (t : B → ℂ) : B → ℂ := fun j =>
  if j = k then t k + 2 * Real.pi * Complex.I else if j ∈ K then t j else t j + Complex.I * d k j * Complex.exp (t k)

/-- the value of the coordinates `Φ` for the parameter `t` -/
noncomputable def ps {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Finset B) (d : B → B → ℝ) (t : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ K then Complex.exp (1 / 2 * t j) else t j - ∑ k ∈ Kc χ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k)

theorem ps_in {t : B → ℂ} {k : B} (hk : k ∈ Kc χ K) : ps χ K d t k = Complex.exp (1 / 2 * t k) := ite_eq_left hk
theorem ps_out {t : B → ℂ} {i : B} (hi : i ∉ Kc χ K) : ps χ K d t i = t i - ∑ k ∈ Kc χ K, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k) := ite_eq_right hi

theorem ps_sq {t : B → ℂ} {k : B} (hk : k ∈ Kc χ K) : ps χ K d t k ^ 2 = Complex.exp (t k) := by
  rw [ps_in cs χ K hk, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem ps_an (t : B → ℂ) : AnalyticAt ℂ (ps χ K d) t := by
  have hp : ∀ j : B, AnalyticAt ℂ (fun t : B → ℂ => t j) t := fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j).analyticAt t
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold ps
  split_ifs with hj
  · exact (analyticAt_const.mul (hp j)).cexp
  · exact (hp j).sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((hp k).cexp.mul (hp k)))

theorem ps_sh {t : B → ℂ} {k : B} (hk : k ∈ Kc χ K) : ps χ K d (sh χ K d k t) = Function.update (ps χ K d t) k (-ps χ K d t k) := by
  have h1 : ∀ l ∈ Kc χ K, l ≠ k → sh χ K d k t l = t l := fun l hl hlk => by
    unfold sh; rw [ite_eq_right hlk, ite_eq_left ((mem_Kc cs χ K).1 hl)]
  have h2 : sh χ K d k t k = t k + 2 * Real.pi * Complex.I := by unfold sh; rw [ite_eq_left rfl]
  funext j
  by_cases hj : j ∈ Kc χ K
  · rw [ps_in cs χ K hj]
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, ps_in cs χ K hj, h2, show (1 / 2 : ℂ) * (t j + 2 * Real.pi * Complex.I) = 1 / 2 * t j + Real.pi * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    · rw [Function.update_of_ne hjk, ps_in cs χ K hj, h1 j hj hjk]
  · have hjk : j ≠ k := fun h => hj (h ▸ hk)
    have h3 : sh χ K d k t j = t j + Complex.I * d k j * Complex.exp (t k) := by
      unfold sh; rw [ite_eq_right hjk, ite_eq_right fun h => hj ((mem_Kc cs χ K).2 h)]
    rw [Function.update_of_ne hjk, ps_out cs χ K hj, ps_out cs χ K hj, h3]
    rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ (fun k => ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k)) hk, h2, Complex.exp_add, Complex.exp_two_pi_mul_I]
    rw [Finset.sum_congr rfl fun l hl => by rw [h1 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)]]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring

theorem isOpen_JD (v : B → ℝ) (m A δ : ℝ) : IsOpen (JDom χ K v m A δ) := by
  have : JDom χ K v m A δ = ⋂ j, {t : B → ℂ | if j ∈ K then (t j).re < m ∧ |(t j).im| < A else ‖t j - v j‖ < δ} := by ext t; simp [JDom]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  have h0 : Continuous fun t : B → ℂ => t j := continuous_apply j
  by_cases hj : j ∈ K
  · simp only [hj, ite_true]
    exact (isOpen_lt (Complex.continuous_re.comp h0) continuous_const).inter (isOpen_lt (Complex.continuous_im.comp h0).abs continuous_const)
  · simp only [hj, ite_false]
    exact isOpen_lt (h0.sub continuous_const).norm continuous_const

/-- `Φ(z) = ψ(t')` gives the values `V(t')`, for `t'` near `t` -/
theorem fg_ps {t t' z : B → ℂ} (h : Ph χ K d u H z = ps χ K d t') (hn : ∀ k ∈ Kc χ K, |(t' k - t k).im| < Real.pi) : Fg χ K d u H t z = Vt χ K t' := by
  funext j
  have h1 : ∀ k ∈ Kc χ K, Complex.log (Complex.exp (t' k) / Complex.exp (t k)) = t' k - t k := fun k hk => by
    have h2 := abs_lt.1 (hn k hk)
    rw [← Complex.exp_sub, Complex.log_exp h2.1 h2.2.le]
  by_cases hj : j ∈ Kc χ K
  · rw [fg_in cs χ K hj, h, ps_sq cs χ K hj]; exact (ite_eq_left ((mem_Kc cs χ K).1 hj)).symm
  · rw [fg_out cs χ K hj, h, ps_out cs χ K hj, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, sub_zero]
    · exact (ite_eq_right fun h => hj ((mem_Kc cs χ K).2 h)).symm
    · rw [ps_sq cs χ K hk, h1 k hk]; ring

/-- the derivative of the values is one to one -/
theorem vc_ker {t v : B → ℂ} : DifferentiableAt ℂ (Vt χ K) t ∧ (fderiv ℂ (Vt χ K) t v = 0 → v = 0) := by
  have hp : ∀ j : B, HasFDerivAt (fun t : B → ℂ => t j) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j) t := fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j).hasFDerivAt
  have h1 : ∀ j, HasFDerivAt (fun t => Vt χ K t j) ((if j ∈ K then Complex.exp (t j) else 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j) t := fun j => by
    unfold Vt
    split_ifs with hj
    · exact (hp j).cexp
    · rw [one_smul]; exact hp j
  have h2 : HasFDerivAt (Vt χ K) (ContinuousLinearMap.pi fun j => (if j ∈ K then Complex.exp (t j) else 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j) t := hasFDerivAt_pi.2 h1
  refine ⟨h2.differentiableAt, fun h => ?_⟩
  rw [h2.fderiv] at h
  funext j
  have h3 : (if j ∈ K then Complex.exp (t j) else 1) * v j = 0 := congrFun h j
  refine (mul_eq_zero.1 h3).resolve_left ?_
  split_ifs
  · exact Complex.exp_ne_zero _
  · exact one_ne_zero

variable (N : NF cs χ K p d u H)

section Real
variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p)
include hM hω hp

/-- a point of the closed chamber with values near those of `x₀` is near `x₀` -/
theorem PP_near {x₀ : B → ℝ} (hx : x₀ ∈ cCh M) {U : Set (B → ℝ)} (hU : U ∈ 𝓝 x₀) : ∃ ε > 0, ∀ x ∈ cCh M, (∀ j, |PP p x j - PP p x₀ j| < ε) → x ∈ U := by
  exact PP_near' cs χ hM hω hp hx hU

/-- the point of the open face with given values at the nodes of the other colour -/
theorem face_ex {v : B → ℝ} (hv : ∀ j, 0 < v j) : ∃ x₀ ∈ Face χ K, ∀ j, PP p x₀ j = if j ∈ Kc χ K then 0 else v j := by
  obtain ⟨x, hx, h⟩ := PP_onto cs χ hM hω hp (y := fun j => if j ∈ Kc χ K then 0 else v j) (fun j => by split_ifs; exacts [le_rfl, (hv j).le])
  refine ⟨x, ⟨hx, fun j => ?_⟩, congrFun h⟩
  rw [← (PP_sign cs χ hM hω hp hx j).2, h, ← mem_Kc cs χ K]
  by_cases hj : j ∈ Kc χ K
  · simp [hj]
  · simp [hj, (hv j).ne']

include N

/-- the coordinates `Φ` at a point of the open chamber -/
theorem ph_ch (E : ES cs χ ω p q) {x : B → ℝ} (hx : x ∈ oCh M) (hG : re2c x ∈ Gd cs χ K u) :
    Ph χ K d u H (re2c x) = ps χ K d fun j => if j ∈ Kc χ K then ((Real.log (PP p x j) : ℝ) : ℂ) else ((PP p x j : ℝ) : ℂ) := by
  have hxc : x ∈ cCh M := fun j => (hx j).le
  have hzt : re2c x ∈ tube M := re2c_tube.2 hx
  have hP : ∀ j, 0 < PP p x j := (PP_open cs χ hM hω hp hxc).1 hx
  have hr : ∀ j, p j (re2c x) = ((PP p x j : ℝ) : ℂ) := fun j => edge_real cs χ hM hω hp hxc j
  -- the logarithm
  have hl : ∀ k ∈ Kc χ K, 2 * Complex.log (al M k (re2c x)) + Complex.log (u k (re2c x)) = ((Real.log (PP p x k) : ℝ) : ℂ) := fun k hk => by
    obtain ⟨r, hr0, hur⟩ := u_chamber cs χ K N E hk hx
    have h1 := N.pk k hk (re2c x) hzt
    rw [hr, pr_re2c, hur] at h1
    have h2 : PP p x k = prR M (simpleRoot k) x ^ 2 * r := by exact_mod_cast h1
    rw [show al M k (re2c x) = ((prR M (simpleRoot k) x : ℝ) : ℂ) from pr_re2c _ _, hur, ← Complex.ofReal_log (hx k).le, ← Complex.ofReal_log hr0.le, h2, Real.log_mul (pow_ne_zero _ (hx k).ne') hr0.ne', Real.log_pow]
    push_cast; ring
  funext j
  by_cases hj : j ∈ Kc χ K
  · rw [ps_in cs χ K hj, ite_eq_left hj, ← hl j hj, ph_in cs χ K hj, mul_add, Complex.exp_add]
    congr 1
    rw [show (1 / 2 : ℂ) * (2 * Complex.log (al M j (re2c x))) = Complex.log (al M j (re2c x)) by ring, Complex.exp_log (al_ne hzt j)]
  · rw [ps_out cs χ K hj, ite_eq_right hj, ← hr j, ph_pi cs χ K N hG hzt hj, add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, add_zero]
    rw [ite_eq_left hk, hl k hk, hr k, ← Complex.ofReal_exp, Real.exp_log (hP k)]; ring

/-- the coordinates `Φ` at a point of the open face -/
theorem ph_face (E : ES cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ K) : Ph χ K d u H (re2c x₀) = fun j => ((PP p x₀ j : ℝ) : ℂ) := by
  have hG := face_Gd cs χ K N hM hω E hx
  have hP0 : ∀ k ∈ Kc χ K, PP p x₀ k = 0 := fun k hk => (PP_sign cs χ hM hω hp hx.1 k).2.2 ((hx.2 k).2 ((mem_Kc cs χ K).1 hk))
  have h2 : x₀ ∈ closure (oCh M) := by
    obtain ⟨φ, hφ⟩ := ex_model cs
    rw [closure_oCh cs hφ hM hω χ]; exact hx.1
  haveI : (𝓝[oCh M] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
  have h3 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  have h4 : Tendsto re2c (𝓝[oCh M] x₀) (𝓝 (re2c x₀)) := h3.continuousAt.mono_left nhdsWithin_le_nhds
  have h5 : ∀ j, Tendsto (fun x => PP p x j) (𝓝[oCh M] x₀) (𝓝 (PP p x₀ j)) := fun j => (((continuousOn_pi.1 (PP_cont cs χ hM hω hp) j) x₀ hx.1).mono fun x hx j => (hx j).le)
  funext j
  by_cases hj : j ∈ Kc χ K
  · rw [(ph_zero cs χ K N hj).2 (Face_al cs χ K hx hj), hP0 j hj, Complex.ofReal_zero]
  · have h6 : Tendsto (fun x => Ph χ K d u H (re2c x) j) (𝓝[oCh M] x₀) (𝓝 (Ph χ K d u H (re2c x₀) j)) := (analyticAt_pi_iff.1 (ph_an cs χ K N hG) j).continuousAt.tendsto.comp h4
    have h7 : Tendsto (fun x => ((PP p x j - ∑ k ∈ Kc χ K, d k j / (2 * Real.pi) * (PP p x k * Real.log (PP p x k)) : ℝ) : ℂ)) (𝓝[oCh M] x₀) (𝓝 ((PP p x₀ j - ∑ k ∈ Kc χ K, d k j / (2 * Real.pi) * (PP p x₀ k * Real.log (PP p x₀ k)) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((h5 j).sub (tendsto_finsetSum _ fun k _ => ((Real.continuous_mul_log.tendsto _).comp (h5 k)).const_mul _))
    have h8 : (fun x => Ph χ K d u H (re2c x) j) =ᶠ[𝓝[oCh M] x₀] fun x => ((PP p x j - ∑ k ∈ Kc χ K, d k j / (2 * Real.pi) * (PP p x k * Real.log (PP p x k)) : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin, h4.eventually ((isOpen_Gd cs χ K N).mem_nhds hG)] with x h9 h10
      have hP : ∀ j, 0 < PP p x j := (PP_open cs χ hM hω hp fun j => (h9 j).le).1 h9
      rw [ph_ch cs χ K N hM hω hp E h9 h10, ps_out cs χ K hj, ite_eq_right hj]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left hk, ← Complex.ofReal_exp, Real.exp_log (hP k)]
    rw [tendsto_nhds_unique_of_eventuallyEq h6 h7 h8, Finset.sum_eq_zero fun k hk => by rw [hP0 k hk]; simp, sub_zero]
end Real
end Lift
end FLFACE
end

section
/-! ## Part JNT: the lift at the open face -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLORTH (PP)
open CLHREAL (PR mem_PR wC wC_sj pr_sj_self TD simple_PR)
open CLMAXI (IsFrame)

section Jnt
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}
variable (N : NF cs χ K p d u H) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p)
include N hM hω hp

/-- **the lift in `V_ℂ`**: a holomorphic map `Z` on the parameters with `Φ(Z(t)) = ψ(t)` -/
theorem lift_ex (E : ES cs χ ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (m δ : ℝ) (Z : (B → ℂ) → B → ℂ), 0 < δ ∧
    (∀ t ∈ JDom χ K v m A δ, Z t ∈ Gd cs χ K u ∧ AnalyticAt ℂ Z t ∧ Ph χ K d u H (Z t) = ps χ K d t) ∧
    (∀ t ∈ JDom χ K v m A δ, (∀ j, (t j).im = 0) → ∃ x ∈ oCh M, Z t = re2c x) ∧
    ∀ t ∈ JDom χ K v m A δ, ∀ k ∈ Kc χ K, sh χ K d k t ∈ JDom χ K v m A δ → Z (sh χ K d k t) = wC cs (cs.simple k) (Z t) := by
  obtain ⟨x₀, hx, hPx⟩ := face_ex cs χ K hM hω hp hv
  have hG := face_Gd cs χ K N hM hω E hx
  obtain ⟨e, he, hs, ha⟩ := CLORTH.loc_inv (ph_an cs χ K N hG) (ph_inv cs χ K N hM hω E hx)
  have hsy : e.symm (Ph χ K d u H (re2c x₀)) = re2c x₀ := by rw [← he]; exact e.left_inv hs
  have hGn := (isOpen_Gd cs χ K N).mem_nhds hG
  -- the good values
  have hO : ∀ᶠ y in 𝓝 (Ph χ K d u H (re2c x₀)), y ∈ e.target ∧ AnalyticAt ℂ e.symm y ∧ e.symm y ∈ Gd cs χ K u ∧ ∀ k ∈ Kc χ K, wC cs (cs.simple k) (e.symm y) ∈ e.source := by
    refine Filter.Eventually.and (e.open_target.mem_nhds (by rw [← he]; exact e.map_source hs)) (ha.eventually_analyticAt.and (Filter.Eventually.and (ha.continuousAt.eventually (by rw [hsy]; exact hGn)) ((Filter.eventually_all_finset (Kc χ K)).2 fun k hk => ?_)))
    have h1 : ContinuousAt (fun y => wC cs (cs.simple k) (e.symm y)) (Ph χ K d u H (re2c x₀)) := (wC cs (cs.simple k)).continuous.continuousAt.comp ha.continuousAt
    refine h1.eventually (e.open_source.mem_nhds ?_)
    show wC cs (cs.simple k) (e.symm (Ph χ K d u H (re2c x₀))) ∈ e.source
    rw [hsy, wC_simple, Face_al cs χ K hx hk, mul_zero, zero_smul, sub_zero]; exact hs
  -- the values `ψ(t)` in terms of the small terms
  let Ps : (B → ℂ) × (B → ℂ) → B → ℂ := fun a j => if j ∈ Kc χ K then a.1 j else a.1 j - ∑ k ∈ Kc χ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * a.2 k
  have hPs : Continuous Ps := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ Kc χ K
    · simp only [Ps, hj, ite_true]; fun_prop
    · simp only [Ps, hj, ite_false]; fun_prop
  have hP0 : Ps (fun j => if j ∈ Kc χ K then 0 else (v j : ℂ), 0) = Ph χ K d u H (re2c x₀) := by
    rw [ph_face cs χ K N hM hω hp E hx]
    funext j
    simp only [Ps, hPx j]
    by_cases hj : j ∈ Kc χ K
    · simp [hj]
    · simp [hj]
  have hPc : Tendsto Ps (𝓝 (fun j => if j ∈ Kc χ K then 0 else (v j : ℂ), 0)) (𝓝 (Ph χ K d u H (re2c x₀))) := by rw [← hP0]; exact hPs.tendsto _
  have h1 := hPc.eventually hO
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  -- the points of the chamber
  have h2 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  obtain ⟨ε₂, hε₂, h3⟩ := PP_near cs χ hM hω hp hx.1 (h2.continuousAt.preimage_mem_nhds (Filter.inter_mem hGn (e.open_source.mem_nhds hs)))
  -- the bounds
  obtain ⟨m, hm⟩ := CLENDS.exp_small A (lt_min hε₁ hε₂)
  have hvm : ∃ r > 0, ∀ j, r ≤ v j := by
    by_cases hB : Nonempty B
    · obtain ⟨j, hj⟩ := Finite.exists_min v
      exact ⟨v j, hv j, hj⟩
    · exact ⟨1, one_pos, fun j => (hB ⟨j⟩).elim⟩
  obtain ⟨r, hr, hrv⟩ := hvm
  refine ⟨m, min r (min ε₁ ε₂), fun t => e.symm (ps χ K d t), lt_min hr (lt_min hε₁ hε₂), ?_⟩
  have hK : ∀ t ∈ JDom χ K v m A (min r (min ε₁ ε₂)), ∀ k ∈ Kc χ K, ‖Complex.exp (1 / 2 * t k)‖ < min ε₁ ε₂ ∧ ‖Complex.exp (t k) * t k‖ < min ε₁ ε₂ ∧ Real.exp (t k).re < min ε₁ ε₂ := fun t ht k hk => by
    have h4 := ht k
    rw [ite_eq_left ((mem_Kc cs χ K).1 hk)] at h4
    exact hm _ h4.1 h4.2
  have hI : ∀ t ∈ JDom χ K v m A (min r (min ε₁ ε₂)), ∀ i, i ∉ Kc χ K → ‖t i - v i‖ < min r (min ε₁ ε₂) := fun t ht i hi => by
    have h4 := ht i
    rwa [ite_eq_right fun h => hi ((mem_Kc cs χ K).2 h)] at h4
  have hgood : ∀ t ∈ JDom χ K v m A (min r (min ε₁ ε₂)), ps χ K d t ∈ e.target ∧ AnalyticAt ℂ e.symm (ps χ K d t) ∧ e.symm (ps χ K d t) ∈ Gd cs χ K u ∧ ∀ k ∈ Kc χ K, wC cs (cs.simple k) (e.symm (ps χ K d t)) ∈ e.source := fun t ht => by
    have h4 : ps χ K d t = Ps (fun j => if j ∈ Kc χ K then Complex.exp (1 / 2 * t j) else t j, fun k => if k ∈ Kc χ K then Complex.exp (t k) * t k else 0) := by
      funext j
      by_cases hj : j ∈ Kc χ K
      · simp only [Ps, ps, hj, ite_true]
      · simp only [Ps, ps, hj, ite_false]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]
    rw [h4]
    refine h1 ?_
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε₁, dist_pi_lt_iff hε₁]
    refine ⟨fun j => ?_, fun k => ?_⟩
    · by_cases hj : j ∈ Kc χ K
      · simp only [hj, ite_true, dist_zero_right]; exact (hK t ht j hj).1.trans_le (min_le_left _ _)
      · simp only [hj, ite_false, dist_eq_norm]; exact (hI t ht j hj).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · by_cases hk : k ∈ Kc χ K
      · simp only [hk, ite_true, Pi.zero_apply, dist_zero_right]; exact (hK t ht k hk).2.1.trans_le (min_le_left _ _)
      · simp only [hk, ite_false, Pi.zero_apply, dist_self]; exact hε₁
  have hPhi : ∀ t ∈ JDom χ K v m A (min r (min ε₁ ε₂)), Ph χ K d u H (e.symm (ps χ K d t)) = ps χ K d t := fun t ht => by rw [← he]; exact e.right_inv (hgood t ht).1
  refine ⟨fun t ht => ⟨(hgood t ht).2.2.1, (hgood t ht).2.1.comp (ps_an cs χ K t), hPhi t ht⟩, fun t ht hre => ?_, fun t ht k hk hsh => ?_⟩
  · -- the real points
    have hre' : ∀ j, t j = (((t j).re : ℝ) : ℂ) := fun j => Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hre j)
    have hpos : ∀ i, i ∉ Kc χ K → 0 < (t i).re := fun i hi => by
      have h4 := (Complex.abs_re_le_norm _).trans_lt ((hI t ht i hi).trans_le (min_le_left _ _))
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h4
      linarith [hrv i, h4.1]
    obtain ⟨x, hxc, hxP⟩ := PP_onto cs χ hM hω hp (y := fun j => if j ∈ Kc χ K then Real.exp (t j).re else (t j).re) (fun j => by split_ifs with h; exacts [(Real.exp_pos _).le, (hpos j h).le])
    have hxP' := congrFun hxP
    have hxo : x ∈ oCh M := (PP_open cs χ hM hω hp hxc).2 fun j => by rw [hxP']; split_ifs with h; exacts [Real.exp_pos _, hpos j h]
    have h4 := h3 x hxc fun j => by
      rw [hxP', hPx]
      by_cases hj : j ∈ Kc χ K
      · simp only [hj, ite_true, sub_zero, abs_of_pos (Real.exp_pos _)]; exact (hK t ht j hj).2.2.trans_le (min_le_right _ _)
      · simp only [hj, ite_false]
        have h5 := (Complex.abs_re_le_norm _).trans_lt ((hI t ht j hj).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rwa [Complex.sub_re, Complex.ofReal_re] at h5
    refine ⟨x, hxo, ?_⟩
    have h5 : ps χ K d t = e (re2c x) := by
      rw [he, ph_ch cs χ K N hM hω hp E hxo h4.1]
      congr 1
      funext j
      rw [hxP']
      by_cases hj : j ∈ Kc χ K
      · simp only [hj, ite_true, Real.log_exp]; exact hre' j
      · simp only [hj, ite_false]; exact hre' j
    show e.symm (ps χ K d t) = _
    rw [h5]; exact e.left_inv h4.2
  · -- the turn
    show e.symm (ps χ K d (sh χ K d k t)) = _
    have h4 : e (wC cs (cs.simple k) (e.symm (ps χ K d t))) = ps χ K d (sh χ K d k t) := by
      rw [he, ph_sj cs χ K N hk (hgood t ht).2.2.1, hPhi t ht, ps_sh cs χ K hk]
    rw [← h4]; exact e.left_inv ((hgood t ht).2.2.2 k hk)

omit hM hω hp in
/-- a point `z` with `Φ_k(z) ≠ 0`, `k` of the colour `c`, is regular -/
theorem gd_reg {z : B → ℂ} (hz : z ∈ Gd cs χ K u) (h : ∀ k ∈ Kc χ K, Ph χ K d u H z k ≠ 0) : ∀ b ∈ PR cs, pr M b z ≠ 0 := fun b hb => by
  by_cases h1 : ∃ k ∈ Kc χ K, b = simpleRoot k
  · obtain ⟨k, hk, rfl⟩ := h1; exact fun h0 => h k hk ((ph_zero cs χ K N hk).2 h0)
  · push_neg at h1
    intro h0
    have := (mem_Star cs χ K).1 hz.1 b hb h1
    rw [h0] at this; exact lt_irrefl _ this

theorem joint_nf (E : ES cs χ ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (m δ : ℝ) (X : (B → ℂ) → Reg cs), 0 < δ ∧ ContinuousOn X (JDom χ K v m A δ) ∧
    (∀ t ∈ JDom χ K v m A δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ K t') ∧
    (∀ t ∈ JDom χ K v m A δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ K t' j) ∧
    ∀ t ∈ JDom χ K v m A δ, ∀ k, k ∈ K → sh χ K d k t ∈ JDom χ K v m A δ → oc cs (X (sh χ K d k t)) = oc cs (X t) := by
  classical
  obtain ⟨m, δ, Z, hδ, h1, h2, h3⟩ := lift_ex cs χ K N hM hω hp E hv A
  have hpsn : ∀ (t : B → ℂ), ∀ k ∈ Kc χ K, ps χ K d t k ≠ 0 := fun t k hk => by rw [ps_in cs χ K hk]; exact Complex.exp_ne_zero _
  have hX : ∀ t ∈ JDom χ K v m A δ, ∃ e : Reg cs, vc cs e.1 = Z t := fun t ht => CLRFUNIQ.reg_of cs (gd_reg cs χ K N (h1 t ht).1 fun k hk => by rw [(h1 t ht).2.2]; exact hpsn t k hk)
  obtain ⟨e₀⟩ : Nonempty (Reg cs) := by
    obtain ⟨φ, hφ⟩ := ex_model cs
    obtain ⟨x, hx⟩ := ex_point cs hφ hM hω χ
    obtain ⟨e, -⟩ := CLRFUNIQ.reg_of cs (z := re2c x) fun b hb h0 => by
      have := CLHREAL.re_pos cs hb (re2c_tube.2 hx); rw [h0] at this; exact lt_irrefl _ this
    exact ⟨e⟩
  let X : (B → ℂ) → Reg cs := fun t => if ht : t ∈ JDom χ K v m A δ then (hX t ht).choose else e₀
  have hXv : ∀ t ∈ JDom χ K v m A δ, vc cs (X t).1 = Z t := fun t ht => by
    show vc cs (dite _ _ _ : Reg cs).1 = _
    rw [dite_eq_left ht]; exact (hX t ht).choose_spec
  have hop := isOpen_JD cs χ K v m A δ
  refine ⟨m, δ, X, hδ, fun t ht => ?_, fun t ht => ?_, fun t ht hre => ⟨?_, ?_⟩, fun t ht k hk hsh => ?_⟩
  · refine (CLJOIN.vc_emb cs).continuousWithinAt_iff.2 ?_
    exact ((h1 t ht).2.1.continuousAt.continuousWithinAt).congr (fun t' ht' => hXv t' ht') (hXv t ht)
  · have hsq : ∀ k ∈ Kc χ K, Ph χ K d u H (Z t) k ^ 2 = Complex.exp (t k) := fun k hk => by rw [(h1 t ht).2.2, ps_sq cs χ K hk]
    have hev : ∀ᶠ t' in 𝓝 t, Fg χ K d u H t (Z t') = Vt χ K t' := by
      have h4 : ∀ᶠ t' in 𝓝 t, ∀ k ∈ Kc χ K, |(t' k - t k).im| < Real.pi := (Filter.eventually_all_finset (Kc χ K)).2 fun k hk => by
        have h5 : ContinuousAt (fun t' : B → ℂ => |(t' k - t k).im|) t := (Complex.continuous_im.comp ((continuous_apply k).sub continuous_const)).abs.continuousAt
        exact h5.eventually_lt continuousAt_const (by simp [Real.pi_pos])
      filter_upwards [h4, hop.mem_nhds ht] with t' h5 h6
      exact fg_ps cs χ K (h1 t' h6).2.2 h5
    refine ⟨Fg χ K d u H t, ⟨fun i => ?_, ?_⟩, ?_⟩
    · rw [hXv t ht]; exact fg_sol cs χ K N E (h1 t ht).1 hsq i
    · rw [hXv t ht]
      have hfa : AnalyticAt ℂ (Fg χ K d u H t) (Z t) := by
        have h4 := (ph_near cs χ K N (h1 t ht).1 hsq).self_of_nhds
        exact fg_an cs χ K N h4.1 h4.2
      have h4 : (fderiv ℂ (Fg χ K d u H t) (Z t)).comp (fderiv ℂ Z t) = fderiv ℂ (Vt χ K) t := by
        rw [← fderiv_comp t hfa.differentiableAt (h1 t ht).2.1.differentiableAt]
        exact Filter.EventuallyEq.fderiv_eq hev
      obtain ⟨L, hL⟩ := inv_of_ker (L := fderiv ℂ Z t) fun w hw => (vc_ker cs χ K (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, hw, map_zero])
      refine inv_of_ker fun w hw => ?_
      have h5 : fderiv ℂ Z t (L.symm w) = w := by rw [← hL]; exact L.apply_symm_apply w
      have h6 : L.symm w = 0 := (vc_ker cs χ K (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, h5, hw])
      rw [← h5, h6, map_zero]
    · filter_upwards [hev, hop.mem_nhds ht] with t' h5 h6
      rw [hXv t' h6]; exact h5
  · obtain ⟨x, hx, h4⟩ := h2 t ht hre
    exact ⟨x, hx, by rw [hXv t ht, h4]⟩
  · obtain ⟨x, hx, h4⟩ := h2 t ht hre
    have h5 : ∀ᶠ t' in 𝓝 t, Z t' ∈ tube M := (h1 t ht).2.1.continuousAt.eventually (isOpen_tube.mem_nhds (by rw [h4]; exact re2c_tube.2 hx))
    have h6 : ∀ᶠ t' in 𝓝 t, ∀ k ∈ Kc χ K, |(t' k).im| < Real.pi := (Filter.eventually_all_finset (Kc χ K)).2 fun k hk => by
      have h5 : ContinuousAt (fun t' : B → ℂ => |(t' k).im|) t := (Complex.continuous_im.comp (continuous_apply k)).abs.continuousAt
      exact h5.eventually_lt continuousAt_const (by rw [hre k]; simp [Real.pi_pos])
    filter_upwards [h5, h6, hop.mem_nhds ht] with t' h7 h8 h9
    obtain ⟨a1, -, a3⟩ := h1 t' h9
    have h10 : ∀ k ∈ Kc χ K, p k (Z t') = Complex.exp (t' k) := fun k hk => by rw [N.pk k hk _ h7, ← ps_sq cs χ K (d := d) hk, ← a3, ph_sq cs χ K N a1 hk]
    intro j
    rw [hXv t' h9]
    by_cases hj : j ∈ Kc χ K
    · rw [h10 j hj]; exact (ite_eq_left ((mem_Kc cs χ K).1 hj)).symm
    · rw [ph_pi cs χ K N a1 h7 hj, a3, ps_out cs χ K hj, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, sub_zero]
      · exact (ite_eq_right fun h => hj ((mem_Kc cs χ K).2 h)).symm
      · have h11 := abs_lt.1 (h8 k hk)
        have h12 : ((1 / 2 : ℂ) * t' k).im = (t' k).im / 2 := by
          rw [show (1 / 2 : ℂ) * t' k = ((1 / 2 : ℝ) : ℂ) * t' k by push_cast; ring, Complex.im_ofReal_mul]; ring
        rw [← ph_log cs χ K N a1 h7 hk, a3, ps_in cs χ K hk, Complex.log_exp (by rw [h12]; linarith [Real.pi_pos]) (by rw [h12]; linarith [Real.pi_pos]), h10 k hk]; ring
  · have hk' := (mem_Kc cs χ K).2 hk
    have h4 : X (sh χ K d k t) = cs.simple k • X t := CLJOIN.vc_inj cs (by
      rw [hXv _ hsh, h3 t ht k hk' hsh, ← hXv t ht]; exact CLHREAL.wC_vc cs _ _)
    rw [h4]; exact (oc_eq cs).2 ⟨_, rfl⟩
end Jnt
end FLFACE
end

section
/-! ## Part COR: the local coordinates at a point of the open face -/
open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLORTH (PP)
open CLHREAL (PR mem_PR wC wC_sj pr_sj_self TD simple_PR wa wa_eq IsTurn)
open CLMAXI (IsFrame)

section Cor
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

variable (N : NF cs χ K p d u H)
include N

theorem ph_real (E : ES cs χ ω p q) {x : B → ℝ} (hx : re2c x ∈ Gd cs χ K u) (j : B) : (Ph χ K d u H (re2c x) j).im = 0 := by
  have hu : ∀ k ∈ Kc χ K, ∃ r : ℝ, u k (re2c x) = r ∧ Complex.log (u k (re2c x)) = ((Real.log r : ℝ) : ℂ) := fun k hk => by
    have h1 := hx.2 k hk
    have h2 : u k (re2c x) = (((u k (re2c x)).re : ℝ) : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact u_real cs χ K N E hk hx.1)
    exact ⟨_, h2, by rw [Complex.ofReal_log h1.le, ← h2]⟩
  have ha : ∀ k, al M k (re2c x) = ((prR M (simpleRoot k) x : ℝ) : ℂ) := fun k => pr_re2c _ _
  by_cases hj : j ∈ Kc χ K
  · obtain ⟨r, -, h2⟩ := hu j hj
    rw [ph_in cs χ K hj, h2, ha, show (1 / 2 : ℂ) * ((Real.log r : ℝ) : ℂ) = ((1 / 2 * Real.log r : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [ph_out cs χ K hj, Complex.sub_im, h_real cs χ K N E hj hx.1, Complex.im_sum, Finset.sum_eq_zero, sub_zero]
    intro k hk
    obtain ⟨r, h1, h2⟩ := hu k hk
    rw [h2, h1, ha, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem ph_rf {J : Finset B} (hJ : J ⊆ Kc χ K) {z : B → ℂ} (hz : z ∈ Gd cs χ K u) (j : B) : Ph χ K d u H (rf M J z) j = if j ∈ J then -Ph χ K d u H z j else Ph χ K d u H z j := by
  have hur : ∀ k ∈ Kc χ K, u k (rf M J z) = u k z := fun k hk => inv_rf cs χ K (N.ui k hk) hJ hz.1
  have hasq : ∀ k ∈ Kc χ K, al M k (rf M J z) ^ 2 = al M k z ^ 2 := fun k hk => by
    by_cases h : k ∈ J
    · rw [al_rf_in cs χ K hJ h]; ring
    · rw [al_rf_out cs χ K hJ hk h]
  by_cases hj : j ∈ Kc χ K
  · rw [ph_in cs χ K hj, ph_in cs χ K hj, hur j hj]
    by_cases h : j ∈ J
    · rw [ite_eq_left h, al_rf_in cs χ K hJ h]; ring
    · rw [ite_eq_right h, al_rf_out cs χ K hJ hj h]
  · rw [ite_eq_right fun h => hj (hJ h), ph_out cs χ K hj, ph_out cs χ K hj, inv_rf cs χ K (N.hi j hj) hJ hz.1]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hasq k hk, hur k hk]

/-- **the solutions `g_j` are a frame** -/
theorem fg_frame (E : ES cs χ ω p q) {t : B → ℂ} {e : Reg cs} (hz : vc cs e.1 ∈ Gd cs χ K u) (ht : ∀ k ∈ Kc χ K, Ph χ K d u H (vc cs e.1) k ^ 2 = Complex.exp (t k)) (hi : (fderiv ℂ (Ph χ K d u H) (vc cs e.1)).IsInvertible) :
    IsFrame cs χ (Fg χ K d u H t) e := by
  refine ⟨fun j => fg_sol cs χ K N E hz ht j, inv_of_ker fun v hv => ?_⟩
  set z := vc cs e.1
  have hn := (ph_near cs χ K N hz ht).self_of_nhds
  have hda := fun j => (analyticAt_pi_iff.1 (ph_an cs χ K N hz) j).differentiableAt
  have hdg := fun j => (analyticAt_pi_iff.1 (fg_an cs χ K N hz hn.2) j).differentiableAt
  have hv' : ∀ j, fderiv ℂ (fun z => Fg χ K d u H t z j) z v = 0 := fun j => by
    have h1 := congrFun hv j
    rw [show Fg χ K d u H t = fun z j => Fg χ K d u H t z j from rfl, fderiv_pi hdg] at h1
    exact h1
  have hk0 : ∀ k ∈ Kc χ K, fderiv ℂ (fun z => Ph χ K d u H z k) z v = 0 := fun k hk => by
    have h1 := hv' k
    simp only [fg_in cs χ K hk] at h1
    have h2 : HasFDerivAt (fun z => Ph χ K d u H z k ^ 2) ((2 * Ph χ K d u H z k) • fderiv ℂ (fun z => Ph χ K d u H z k) z) z := by
      have h3 := comp_fd (F := fun w => w ^ 2) (f := fun z => Ph χ K d u H z k) (differentiableAt_id.pow 2) (hda k)
      have h4 : deriv (fun w : ℂ => w ^ 2) (Ph χ K d u H z k) = 2 * Ph χ K d u H z k := by simp
      rw [h4] at h3; exact h3
    rw [h2.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero fun h => Complex.exp_ne_zero (t k) ?_)
    rw [← ht k hk, h]; ring
  have h0 : fderiv ℂ (Ph χ K d u H) z v = 0 := by
    rw [show Ph χ K d u H = fun z j => Ph χ K d u H z j from rfl, fderiv_pi hda]
    funext i
    show fderiv ℂ (fun z => Ph χ K d u H z i) z v = 0
    by_cases hi : i ∈ Kc χ K
    · exact hk0 i hi
    · have h1 := hv' i
      simp only [fg_out cs χ K hi] at h1
      have h2 : ∀ k ∈ Kc χ K, ∃ a : ℂ, HasFDerivAt (fun z => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ K d u H z k ^ 2 * (t k + Complex.log (Ph χ K d u H z k ^ 2 / Complex.exp (t k))))) (a • fderiv ℂ (fun z => Ph χ K d u H z k) z) z := fun k hk => by
        have h3 : DifferentiableAt ℂ (fun w : ℂ => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (w ^ 2 * (t k + Complex.log (w ^ 2 / Complex.exp (t k))))) (Ph χ K d u H z k) := by
          have h4 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w ^ 2 / Complex.exp (t k))) (Ph χ K d u H z k) := ((differentiableAt_id.pow 2).div_const _).clog (hn.2 k hk)
          exact ((differentiableAt_id.pow 2).mul (h4.const_add _)).const_mul _
        exact ⟨_, comp_fd (F := fun w : ℂ => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (w ^ 2 * (t k + Complex.log (w ^ 2 / Complex.exp (t k))))) (f := fun z => Ph χ K d u H z k) h3 (hda k)⟩
      choose! a ha using h2
      have h3 := (hda i).hasFDerivAt.add (HasFDerivAt.fun_sum ha)
      have h4 : (fderiv ℂ (fun z => Ph χ K d u H z i) z + ∑ k ∈ Kc χ K, a k • fderiv ℂ (fun z => Ph χ K d u H z k) z) v = 0 := by rw [← h3.fderiv]; exact h1
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, Finset.sum_eq_zero fun k hk => by rw [ContinuousLinearMap.smul_apply, hk0 k hk, smul_zero], add_zero] at h4
      exact h4
  obtain ⟨L, hL⟩ := hi
  exact L.injective (by rw [map_zero, ← h0, ← hL]; rfl)

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p)
include hM hω hp
end Cor
end FLFACE
end
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter
namespace FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE
open CLORTH (PP)
open CLHREAL (PR mem_PR wC wC_sj pr_sj_self TD simple_PR wa wa_eq IsTurn)
open CLMAXI (IsFrame)

section Box
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the open polydisc with the centre `P(x₀)` -/
def Dsc (p : B → (B → ℂ) → ℂ) (x₀ : B → ℝ) (r : ℝ) : Set (B → ℂ) := {w | ∀ j, ‖w j - ((PP p x₀ j : ℝ) : ℂ)‖ < r}

theorem isOpen_Dsc (x₀ : B → ℝ) (r : ℝ) : IsOpen (Dsc p x₀ r) := by
  have : Dsc p x₀ r = ⋂ j, {w | ‖w j - ((PP p x₀ j : ℝ) : ℂ)‖ < r} := by ext w; simp [Dsc]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const

/-- the coordinates on the neighbourhood `U` of a point of the open face -/
structure Bx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (x₀ : B → ℝ) (S U : Set (B → ℂ)) (r : ℝ) (Ψ : (B → ℂ) → B → ℂ) : Prop where
  op : IsOpen U
  pos : 0 < r
  mem : re2c x₀ ∈ U
  sub : U ⊆ S
  gd : ∀ z ∈ U, z ∈ Gd cs χ K u
  ref : ∀ k ∈ K, ∀ z ∈ U, wC cs (cs.simple k) z ∈ U
  img : ∀ z ∈ U, Ph χ K d u H z ∈ Dsc p x₀ r
  lft : ∀ z ∈ U, Ψ (Ph χ K d u H z) = z
  rgt : ∀ w ∈ Dsc p x₀ r, Ψ w ∈ U ∧ Ph χ K d u H (Ψ w) = w
  an : AnalyticOnNhd ℂ Ψ (Dsc p x₀ r)
  inv : ∀ z ∈ U, (fderiv ℂ (Ph χ K d u H) z).IsInvertible
  real : ∀ w ∈ Dsc p x₀ r, (∀ j, (w j).im = 0) → (∀ k ∈ K, 0 < (w k).re) → ∃ x ∈ oCh M, Ψ w = re2c x

variable (N : NF cs χ K p d u H) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p)
include N hM hω hp

theorem box (E : ES cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ K) {S : Set (B → ℂ)} (hS : S ∈ 𝓝 (re2c x₀)) : ∃ U r Ψ, Bx cs χ K p d u H x₀ S U r Ψ := by
  classical
  have hG := face_Gd cs χ K N hM hω E hx
  obtain ⟨e, he, hs, ha⟩ := CLORTH.loc_inv (ph_an cs χ K N hG) (ph_inv cs χ K N hM hω E hx)
  have h1 : ∀ᶠ z in 𝓝 (re2c x₀), z ∈ Gd cs χ K u ∧ z ∈ e.source ∧ AnalyticAt ℂ e.symm (Ph χ K d u H z) ∧ z ∈ S :=
    Filter.Eventually.and ((isOpen_Gd cs χ K N).mem_nhds hG) (Filter.Eventually.and (e.open_source.mem_nhds hs) (((ph_an cs χ K N hG).continuousAt.eventually ha.eventually_analyticAt).and hS))
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 h1
  have hrx : ∀ J : Finset B, J ⊆ Kc χ K → rf M J (re2c x₀) = re2c x₀ := fun J hJ => by
    rw [rf_apply, Finset.sum_eq_zero fun k hk => by rw [Face_al cs χ K hx (hJ hk), mul_zero, zero_smul], sub_zero]
  let U : Set (B → ℂ) := {z | ∀ J ∈ (Kc χ K).powerset, rf M J z ∈ O}
  have hU : IsOpen U := by
    have : U = ⋂ J ∈ (Kc χ K).powerset, rf M J ⁻¹' O := by ext z; simp only [U, Set.mem_iInter]; rfl
    rw [this]; exact isOpen_biInter_finset fun J _ => hOo.preimage (rf M J).continuous
  have hUO : ∀ z ∈ U, z ∈ O := fun z hz => by have := hz ∅ (Finset.empty_mem_powerset _); rwa [rf_empty] at this
  have hUs : ∀ k ∈ Kc χ K, ∀ z ∈ U, wC cs (cs.simple k) z ∈ U := fun k hk z hz J' hJ' => by
    have hJ'' := Finset.mem_powerset.1 hJ'
    by_cases h : k ∈ J'
    · rw [rf_sj_in cs χ K hJ'' h]; exact hz _ (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hJ''))
    · rw [rf_sj_out cs χ K hJ'' hk h]; exact hz _ (Finset.mem_powerset.2 (Finset.insert_subset hk hJ''))
  have hxU : re2c x₀ ∈ U := fun J hJ => by rw [hrx J (Finset.mem_powerset.1 hJ)]; exact hxO
  have hPx := ph_face cs χ K N hM hω hp E hx
  have hP0 : ∀ k ∈ K, PP p x₀ k = 0 := fun k hk => (PP_sign cs χ hM hω hp hx.1 k).2.2 ((hx.2 k).2 hk)
  have hPj : ∀ j, j ∉ K → 0 < PP p x₀ j := fun j hj => lt_of_le_of_ne (PP_sign cs χ hM hω hp hx.1 j).1 fun h => hj ((hx.2 j).1 ((PP_sign cs χ hM hω hp hx.1 j).2.1 h.symm))
  have hinvU : ∀ z ∈ U, (fderiv ℂ (Ph χ K d u H) z).IsInvertible := fun z hz => by
    obtain ⟨g1, g2, g3, -⟩ := hO z (hUO z hz)
    refine inv_of_ker fun v hv => ?_
    have h2 : (e.symm ∘ Ph χ K d u H) =ᶠ[𝓝 z] id := by
      filter_upwards [e.open_source.mem_nhds g2] with w hw
      show e.symm (Ph χ K d u H w) = w
      rw [← he]; exact e.left_inv hw
    have h3 := h2.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp z g3.differentiableAt (ph_an cs χ K N g1).differentiableAt, fderiv_id] at h3
    have h4 : fderiv ℂ e.symm (Ph χ K d u H z) (fderiv ℂ (Ph χ K d u H) z v) = v := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L v) h3
    rw [← h4, hv, map_zero]
  -- the radius: the inverse is defined on the polydisc and maps it into `U`
  have hsy : e.symm (Ph χ K d u H (re2c x₀)) = re2c x₀ := by rw [← he]; exact e.left_inv hs
  have hr1 : ∀ᶠ w in 𝓝 (Ph χ K d u H (re2c x₀)), w ∈ e.target ∧ AnalyticAt ℂ e.symm w ∧ e.symm w ∈ U :=
    Filter.Eventually.and (e.open_target.mem_nhds (by rw [← he]; exact e.map_source hs)) (ha.eventually_analyticAt.and (ha.continuousAt.eventually (by rw [hsy]; exact hU.mem_nhds hxU)))
  rw [hPx] at hr1
  obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff.1 hr1
  -- the real points
  have hrc : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  obtain ⟨ε, hε, h3⟩ := PP_near' cs χ hM hω hp hx.1 (hrc.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
  let y : (B → ℝ) → B → ℝ := fun w j => if j ∈ K then w j ^ 2 else w j + ∑ k ∈ K, d k j / (2 * Real.pi) * (w k ^ 2 * Real.log (w k ^ 2))
  have hyc : Continuous y := continuous_pi fun j => by
    have hj : Continuous fun w : B → ℝ => w j := continuous_apply j
    by_cases h : j ∈ K
    · simp only [y, h, ite_true]; exact hj.pow 2
    · simp only [y, h, ite_false]
      exact hj.add (continuous_finsetSum _ fun k _ => continuous_const.mul (Real.continuous_mul_log.comp ((continuous_apply k).pow 2)))
  have hy0 : y (PP p x₀) = PP p x₀ := funext fun j => by
    by_cases h : j ∈ K
    · simp only [y, h, ite_true, hP0 j h]; norm_num
    · simp only [y, h, ite_false]
      rw [Finset.sum_eq_zero fun k hk => by rw [hP0 k hk]; simp, add_zero]
  have hr2 : ∀ᶠ w in 𝓝 (PP p x₀), (∀ j, |y w j - PP p x₀ j| < ε) ∧ ∀ j, j ∉ K → 0 < y w j := by
    have h4 : Tendsto y (𝓝 (PP p x₀)) (𝓝 (PP p x₀)) := by have := hyc.tendsto (PP p x₀); rwa [hy0] at this
    refine Filter.Eventually.and (eventually_all.2 fun j => ?_) (eventually_all.2 fun j => ?_)
    · have h5 := (tendsto_pi_nhds.1 h4 j).eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [h5] with w hw using hw
    · by_cases h : j ∈ K
      · exact .of_forall fun w hw => absurd h hw
      · filter_upwards [(tendsto_pi_nhds.1 h4 j).eventually (lt_mem_nhds (hPj j h))] with w hw _ using hw
  obtain ⟨r₂, hr₂, h4⟩ := Metric.eventually_nhds_iff.1 hr2
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hD1 : ∀ w ∈ Dsc p x₀ (min r₁ r₂), w ∈ e.target ∧ AnalyticAt ℂ e.symm w ∧ e.symm w ∈ U := fun w hw =>
    h2 ((dist_pi_lt_iff hr₁).2 fun j => by rw [dist_eq_norm]; exact (hw j).trans_le (min_le_left _ _))
  have hN : Continuous fun z : (B → ℂ) => z := continuous_id
  have hrgt : ∀ w ∈ Dsc p x₀ (min r₁ r₂), Ph χ K d u H (e.symm w) = w := fun w hw => by rw [← he]; exact e.right_inv (hD1 w hw).1
  have hlft : ∀ z ∈ U, e.symm (Ph χ K d u H z) = z := fun z hz => by rw [← he]; exact e.left_inv (hO z (hUO z hz)).2.1
  refine ⟨U ∩ Ph χ K d u H ⁻¹' Dsc p x₀ (min r₁ r₂), min r₁ r₂, e.symm, ?_, hr, ⟨hxU, ?_⟩, fun z hz => (hO z (hUO z hz.1)).2.2.2, fun z hz => (hO z (hUO z hz.1)).1, fun k hk z hz => ⟨hUs k hk z hz.1, ?_⟩, fun z hz => hz.2,
    fun z hz => hlft z hz.1, fun w hw => ⟨⟨(hD1 w hw).2.2, ?_⟩, hrgt w hw⟩, fun w hw => (hD1 w hw).2.1, fun z hz => hinvU z hz.1, fun w hw him hpos => ?_⟩
  · have hco : ContinuousOn (Ph χ K d u H) U := fun z hz => (ph_an cs χ K N (hO z (hUO z hz)).1).continuousAt.continuousWithinAt
    exact hco.isOpen_inter_preimage hU (isOpen_Dsc x₀ _)
  · intro j; rw [hPx]; simpa using hr
  · intro j
    rw [ph_sj cs χ K N hk (hO z (hUO z hz.1)).1]
    by_cases hj : j = k
    · subst hj
      have h5 := hz.2 j
      rw [hP0 j hk, Complex.ofReal_zero, sub_zero] at h5 ⊢
      rw [Function.update_self, norm_neg]; exact h5
    · rw [Function.update_of_ne hj]; exact hz.2 j
  · show Ph χ K d u H (e.symm w) ∈ Dsc p x₀ (min r₁ r₂)
    rw [hrgt w hw]; exact hw
  · -- a real point of the polydisc with positive coordinates on `K`
    let w' : B → ℝ := fun j => (w j).re
    have hw' : ∀ j, w j = ((w' j : ℝ) : ℂ) := fun j => Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact him j)
    obtain ⟨a1, a2⟩ := @h4 w' ((dist_pi_lt_iff hr₂).2 fun j => by
      have h5 := (hw j).trans_le (min_le_right _ _)
      rw [hw' j, ← Complex.ofReal_sub, Complex.norm_real] at h5
      rw [dist_eq_norm]; exact h5)
    have a3 : ∀ j, 0 < y w' j := fun j => by
      by_cases h : j ∈ K
      · simp only [y, h, ite_true]; exact pow_pos (hpos j h) 2
      · exact a2 j h
    obtain ⟨x, hxc, hxP⟩ := PP_onto cs χ hM hω hp fun j => (a3 j).le
    have hxo : x ∈ oCh M := (PP_open cs χ hM hω hp hxc).2 fun j => by rw [hxP]; exact a3 j
    have hxU' : re2c x ∈ U := h3 x hxc fun j => by rw [hxP]; exact a1 j
    refine ⟨x, hxo, ?_⟩
    have h5 : Ph χ K d u H (re2c x) = w := by
      rw [ph_ch cs χ K N hM hω hp E hxo (hO _ (hUO _ hxU')).1]
      funext j
      have hlog : ∀ k ∈ K, PP p x k = w' k ^ 2 := fun k hk => by rw [hxP]; simp only [y, hk, ite_true]
      by_cases h : j ∈ K
      · rw [ps_in cs χ K h, ite_eq_left (show j ∈ Kc χ K from h), hlog j h, Real.log_pow, hw' j]
        rw [show (1 / 2 : ℂ) * (((2 : ℕ) * Real.log (w' j) : ℝ) : ℂ) = ((Real.log (w' j) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Real.exp_log (hpos j h)]
      · rw [ps_out cs χ K h, ite_eq_right (show j ∉ Kc χ K from h)]
        change _ - ∑ k ∈ K, _ = _
        rw [Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (show k ∈ Kc χ K from hk), hlog k hk, ← Complex.ofReal_exp, Real.exp_log (pow_pos (hpos k hk) 2)], hxP, hw' j]
        simp only [y, h, ite_false]
        push_cast
        ring
    rw [← h5]; exact hlft _ hxU'
end Box

section Shift
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

theorem log_split {a t t₀ : ℂ} (h1 : a / Complex.exp t ∈ {b : ℂ | 0 < b.re}) (h2 : |(t - t₀).im| < Real.pi / 2) : t + Complex.log (a / Complex.exp t) = t₀ + Complex.log (a / Complex.exp t₀) := by
  have h3 : a / Complex.exp t ≠ 0 := fun h => by have h1' : 0 < (a / Complex.exp t).re := h1; rw [h] at h1'; exact lt_irrefl _ h1'
  have h4 : a / Complex.exp t₀ = Complex.exp (t - t₀ + Complex.log (a / Complex.exp t)) := by
    rw [Complex.exp_add, Complex.exp_log h3, Complex.exp_sub]
    field_simp
  have h5 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have h6 := abs_lt.1 h2
  have h7 : (t - t₀ + Complex.log (a / Complex.exp t)).im = (t - t₀).im + Complex.arg (a / Complex.exp t) := by rw [Complex.add_im, Complex.log_im]
  rw [h4, Complex.log_exp (by rw [h7]; linarith [h5.1, h6.1]) (by rw [h7]; linarith [h5.2, h6.2])]
  ring

variable (N : NF cs χ K p d u H)
include N

/-- the frame with the logarithms `t` is, near its point, the frame with near logarithms `t₀` -/
theorem fg_near {t t₀ z : B → ℂ} (hz : z ∈ Gd cs χ K u) (ht : ∀ k ∈ K, Ph χ K d u H z k ^ 2 = Complex.exp (t k)) (h : ∀ k ∈ K, |(t k - t₀ k).im| < Real.pi / 2) : Fg χ K d u H t =ᶠ[𝓝 z] Fg χ K d u H t₀ := by
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ k ∈ K, Ph χ K d u H z' k ^ 2 / Complex.exp (t k) ∈ {b : ℂ | 0 < b.re} := (Filter.eventually_all_finset K).2 fun k hk => by
    have h2 : ContinuousAt (fun z => Ph χ K d u H z k ^ 2 / Complex.exp (t k)) z := (((analyticAt_pi_iff.1 (ph_an cs χ K N hz) k).pow 2).continuousAt).div_const _
    refine h2.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_)
    show 0 < (Ph χ K d u H z k ^ 2 / Complex.exp (t k)).re
    rw [ht k hk, div_self (Complex.exp_ne_zero _)]; exact one_pos
  filter_upwards [h1] with z' h2
  funext j
  by_cases hj : j ∈ K
  · rw [fg_in cs χ K hj, fg_in cs χ K hj]
  · rw [fg_out cs χ K hj, fg_out cs χ K hj]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [log_split (h2 k hk) (h k hk)]

/-- the value of the frame at its point -/
theorem fg_val {t z : B → ℂ} (ht : ∀ k ∈ K, Ph χ K d u H z k ^ 2 = Complex.exp (t k)) (j : B) :
    Fg χ K d u H t z j = if j ∈ K then Complex.exp (t j) else Ph χ K d u H z j + ∑ k ∈ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k) := by
  by_cases hj : j ∈ K
  · rw [fg_in cs χ K hj, ht j hj, ite_eq_left hj]
  · rw [fg_out cs χ K hj, ite_eq_right hj]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [ht k hk, div_self (Complex.exp_ne_zero _), Complex.log_one, add_zero]

/-- on the tube the frame with the logarithms `2 log Φ_k` is `p` -/
theorem fg_tube {t z : B → ℂ} (hz : z ∈ Gd cs χ K u) (hzt : z ∈ tube M) (ht : ∀ k ∈ K, Ph χ K d u H z k ^ 2 = Complex.exp (t k)) (him : ∀ k ∈ K, |(2 * Complex.log (Ph χ K d u H z k) - t k).im| < Real.pi / 2) :
    Fg χ K d u H t =ᶠ[𝓝 z] fun z j => p j z := by
  have h0 : ∀ z ∈ Gd cs χ K u, z ∈ tube M → ∀ k ∈ K, Ph χ K d u H z k ≠ 0 := fun z _ hzt k hk h => al_ne hzt k ((ph_zero cs χ K N hk).1 h)
  have hsq : ∀ z ∈ Gd cs χ K u, z ∈ tube M → ∀ k ∈ K, Ph χ K d u H z k ^ 2 = Complex.exp (2 * Complex.log (Ph χ K d u H z k)) := fun z hz hzt k hk => by
    rw [show (2 : ℂ) * Complex.log (Ph χ K d u H z k) = ((2 : ℕ) : ℂ) * Complex.log (Ph χ K d u H z k) by norm_num, Complex.exp_nat_mul, Complex.exp_log (h0 z hz hzt k hk)]
  have h1 : ∀ᶠ z' in 𝓝 z, z' ∈ Gd cs χ K u ∧ z' ∈ tube M := ((isOpen_Gd cs χ K N).mem_nhds hz |> fun h => h) |> fun h => Filter.Eventually.and h (isOpen_tube.mem_nhds hzt)
  have h2 : ∀ᶠ z' in 𝓝 z, ∀ k ∈ K, |(2 * Complex.log (Ph χ K d u H z' k) - t k).im| < Real.pi / 2 := (Filter.eventually_all_finset K).2 fun k hk => by
    have h3 : ∀ᶠ z' in 𝓝 z, 2 * Complex.log (Ph χ K d u H z' k) = 2 * Complex.log (al M k z') + Complex.log (u k z') := h1.mono fun z' h => ph_log cs χ K N h.1 h.2 hk
    have h4 : ContinuousAt (fun z' => 2 * Complex.log (al M k z') + Complex.log (u k z')) z :=
      (continuousAt_const.mul (((al M k).continuous.continuousAt).clog (Or.inl (hzt k)))).add ((N.ua k hk z hz.1).continuousAt.clog (Or.inl (hz.2 k hk)))
    have h5 : ContinuousAt (fun z' => |(2 * Complex.log (al M k z') + Complex.log (u k z') - t k).im|) z := (Complex.continuous_im.continuousAt.comp (h4.sub continuousAt_const)).abs
    have h6 := h5.eventually_lt continuousAt_const (by rw [← h3.self_of_nhds]; exact him k hk)
    filter_upwards [h3, h6] with z' h7 h8; rw [h7]; exact h8
  filter_upwards [h1, h2] with z' h3 h4
  have h5 := (fg_near cs χ K N (t := fun k => 2 * Complex.log (Ph χ K d u H z' k)) (t₀ := t) h3.1 (hsq z' h3.1 h3.2) h4).self_of_nhds
  rw [← h5]
  funext j
  rw [fg_val cs χ K N (hsq z' h3.1 h3.2)]
  have h6 : ∀ k ∈ K, p k z' = Ph χ K d u H z' k ^ 2 := fun k hk => by rw [ph_sq cs χ K N h3.1 hk, N.pk k hk z' h3.2]
  by_cases hj : j ∈ K
  · rw [ite_eq_left hj, ← hsq z' h3.1 h3.2 j hj, h6 j hj]
  · rw [ite_eq_right hj, ph_pi cs χ K N h3.1 h3.2 hj]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [← hsq z' h3.1 h3.2 k hk, h6 k hk, ph_log cs χ K N h3.1 h3.2 hk]

/-- the turn by `2π` at the nodes of `J`: the frame at the point `s_J z` is a unipotent matrix times the frame at `z` -/
theorem fg_turn {J : Finset B} (hJ : J ⊆ K) {t t' : B → ℂ} (h1 : ∀ k ∈ J, t' k = t k + 2 * Real.pi * Complex.I) (h2 : ∀ k ∈ K, k ∉ J → t' k = t k) {z : B → ℂ} (hz : z ∈ Gd cs χ K u) (j : B) :
    Fg χ K d u H t' (rf M J z) j = Fg χ K d u H t z j + if j ∈ K then 0 else Complex.I * ∑ l ∈ J, (d l j : ℂ) * Fg χ K d u H t z l := by
  have hph := ph_rf cs χ K N hJ hz
  have hsq : ∀ k, Ph χ K d u H (rf M J z) k ^ 2 = Ph χ K d u H z k ^ 2 := fun k => by rw [hph]; split_ifs <;> ring
  by_cases hj : j ∈ K
  · rw [fg_in cs χ K hj, fg_in cs χ K hj, hsq, ite_eq_left hj, add_zero]
  · rw [fg_out cs χ K hj, fg_out cs χ K hj, ite_eq_right hj, hph, ite_eq_right fun h => hj (hJ h), add_assoc]
    congr 1
    have h3 : ∀ k ∈ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ K d u H (rf M J z) k ^ 2 * (t' k + Complex.log (Ph χ K d u H (rf M J z) k ^ 2 / Complex.exp (t' k)))) =
        ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ K d u H z k ^ 2 * (t k + Complex.log (Ph χ K d u H z k ^ 2 / Complex.exp (t k)))) + if k ∈ J then Complex.I * ((d k j : ℂ) * Ph χ K d u H z k ^ 2) else 0 := fun k hk => by
      rw [hsq]
      by_cases hkJ : k ∈ J
      · rw [h1 k hkJ, ite_eq_left hkJ, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast; field_simp; ring
      · rw [h2 k hk hkJ, ite_eq_right hkJ, add_zero]
    show ∑ k ∈ K, _ = ∑ k ∈ K, _ + _
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hJ, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [fg_in cs χ K (hJ hk)]
end Shift
end FLFACE
end

section
open Topology Filter Metric Set
namespace FLSECT
section
variable {E V : Type*} [TopologicalSpace E] [T2Space E] [NormedAddCommGroup V] [NormedSpace ℝ V] {v : E → V}

/-- `s` is an inverse map of `v` on the ball with the radius `ρ` round the value of `ξ`, through `ξ` -/
def Sec (v : E → V) (ξ : E) (ρ : ℝ) (s : V → E) : Prop := ContinuousOn s (ball (v ξ) ρ) ∧ s (v ξ) = ξ ∧ ∀ w ∈ ball (v ξ) ρ, v (s w) = w

variable (hv : IsLocalHomeomorph v)
include hv

theorem uniq {S : Set V} (hS : IsPreconnected S) {s s' : V → E} (h : ContinuousOn s S) (h' : ContinuousOn s' S) (e : ∀ w ∈ S, v (s w) = v (s' w)) {a : V} (ha : a ∈ S) (hsa : s a = s' a) : EqOn s s' S :=
  (T2Space.isSeparatedMap v).eqOn_of_comp_eqOn hv.isLocallyInjective hS h h' e ha hsa

theorem ex_small (ξ : E) : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ s, Sec v ξ ρ s := by
  obtain ⟨e, he, hve⟩ := hv ξ
  subst hve
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
  have hs : ball (e ξ) (min ρ 1) ⊆ e.target := (ball_subset_ball (min_le_left _ _)).trans h
  exact ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, e.symm, e.continuousOn_symm.mono hs, e.left_inv he, fun w hw => e.right_inv (hs hw)⟩

/-- the largest radius -/
theorem ex_max (ξ : E) : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ (∃ s, Sec v ξ ρ s) ∧ ∀ ρ', ρ' ≤ 1 → (∃ s, Sec v ξ ρ' s) → ρ' ≤ ρ := by
  classical
  obtain ⟨ρ₀, h0, h1, h2⟩ := ex_small hv ξ
  let R : Set ℝ := {ρ | ρ ≤ 1 ∧ ∃ s, Sec v ξ ρ s}
  have hR : BddAbove R := ⟨1, fun ρ h => h.1⟩
  have hne : R.Nonempty := ⟨ρ₀, h1, h2⟩
  have hr0 : 0 < sSup R := h0.trans_le (le_csSup hR ⟨h1, h2⟩)
  refine ⟨sSup R, hr0, csSup_le hne fun ρ h => h.1, ?_, fun ρ' h3 h4 => le_csSup hR ⟨h3, h4⟩⟩
  have hw : ∀ w ∈ ball (v ξ) (sSup R), ∃ ρ s, w ∈ ball (v ξ) ρ ∧ Sec v ξ ρ s := fun w hw => by
    obtain ⟨ρ, ⟨-, s, hs⟩, h⟩ := exists_lt_of_lt_csSup hne (mem_ball.1 hw)
    exact ⟨ρ, s, h, hs⟩
  let s : V → E := fun w => if h : w ∈ ball (v ξ) (sSup R) then (hw w h).choose_spec.choose w else ξ
  have hag : ∀ w ∈ ball (v ξ) (sSup R), ∀ ρ s', Sec v ξ ρ s' → w ∈ ball (v ξ) ρ → s w = s' w := fun w hwb ρ s' hs' hwρ => by
    have h3 := (hw w hwb).choose_spec.choose_spec
    have h4 : s w = (hw w hwb).choose_spec.choose w := by show dite _ _ _ = _; rw [dif_pos hwb]
    rw [h4]
    have hc : IsPreconnected (ball (v ξ) (hw w hwb).choose ∩ ball (v ξ) ρ) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    refine uniq hv hc (h3.2.1.mono inter_subset_left) (hs'.1.mono inter_subset_right) (fun y hy => by rw [h3.2.2.2 y hy.1, hs'.2.2 y hy.2]) (a := v ξ) ⟨?_, ?_⟩ (by rw [h3.2.2.1, hs'.2.1]) ⟨h3.1, hwρ⟩
    · exact mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 h3.1))
    · exact mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 hwρ))
  refine ⟨s, fun w hwb => ?_, ?_, fun w hwb => ?_⟩
  · obtain ⟨ρ, s', h3, h4⟩ := hw w hwb
    have h5 : ContinuousAt s' w := (h4.1 w h3).continuousAt (isOpen_ball.mem_nhds h3)
    refine (h5.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds h3, isOpen_ball.mem_nhds hwb] with y h6 h7 using (hag y h7 ρ s' h4 h6).symm
  · obtain ⟨s', hs'⟩ := h2
    rw [hag _ (mem_ball_self hr0) ρ₀ s' hs' (mem_ball_self h0)]; exact hs'.2.1
  · obtain ⟨ρ, s', h3, h4⟩ := hw w hwb
    rw [hag w hwb ρ s' h4 h3]; exact h4.2.2 w h3

/-- **local inverse maps on balls with a continuous radius** -/
theorem sect : ∃ (r : E → ℝ) (s : E → V → E), (∀ ξ, 0 < r ξ ∧ r ξ ≤ 1 ∧ Sec v ξ (r ξ) (s ξ) ∧ ∀ ρ, ρ ≤ 1 → (∃ s', Sec v ξ ρ s') → ρ ≤ r ξ) ∧ (∀ ξ s', Sec v ξ (r ξ) s' → EqOn s' (s ξ) (ball (v ξ) (r ξ))) ∧
    Continuous r ∧ ContinuousOn (fun q : E × V => s q.1 q.2) {q | q.2 ∈ ball (v q.1) (r q.1)} := by
  choose r h1 h2 h3 h4 using ex_max hv
  choose s hs using h3
  have hu : ∀ ξ s', Sec v ξ (r ξ) s' → EqOn s' (s ξ) (ball (v ξ) (r ξ)) := fun ξ s' h =>
    uniq hv (convex_ball _ _).isPreconnected h.1 (hs ξ).1 (fun w hw => by rw [h.2.2 w hw, (hs ξ).2.2 w hw]) (mem_ball_self (h1 ξ)) (by rw [h.2.1, (hs ξ).2.1])
  have hvc := hv.continuous
  -- the points near `ξ`
  have hnear : ∀ ξ, ∀ᶠ ξ' in 𝓝 ξ, v ξ' ∈ ball (v ξ) (r ξ) ∧ s ξ (v ξ') = ξ' := fun ξ => by
    obtain ⟨e, he, hve⟩ := hv ξ
    have h5 : ∀ᶠ ξ' in 𝓝 ξ, v ξ' ∈ ball (v ξ) (r ξ) := hvc.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self (h1 ξ)))
    have h6 : ContinuousAt (s ξ) (v ξ) := ((hs ξ).1 _ (mem_ball_self (h1 ξ))).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (h1 ξ)))
    have h7 : ContinuousAt (fun ξ' => s ξ (v ξ')) ξ := ContinuousAt.comp (f := v) h6 hvc.continuousAt
    have h8 : ∀ᶠ ξ' in 𝓝 ξ, s ξ (v ξ') ∈ e.source := h7.eventually (e.open_source.mem_nhds (by show s ξ (v ξ) ∈ _; rw [(hs ξ).2.1]; exact he))
    filter_upwards [h5, h8, e.open_source.mem_nhds he] with ξ' h9 h10 h11
    refine ⟨h9, e.injOn h10 h11 ?_⟩
    rw [← hve]; exact (hs ξ).2.2 _ h9
  have hrad : ∀ ξ ξ', v ξ' ∈ ball (v ξ) (r ξ) → s ξ (v ξ') = ξ' → r ξ - dist (v ξ') (v ξ) ≤ r ξ' := fun ξ ξ' h5 h6 => by
    have hsub : ball (v ξ') (r ξ - dist (v ξ') (v ξ)) ⊆ ball (v ξ) (r ξ) := ball_subset_ball' (by linarith)
    exact h4 ξ' _ (by linarith [h2 ξ, dist_nonneg (x := v ξ') (y := v ξ)]) ⟨s ξ, (hs ξ).1.mono hsub, h6, fun w hw => (hs ξ).2.2 w (hsub hw)⟩
  have hag : ∀ ξ ξ', v ξ' ∈ ball (v ξ) (r ξ) → s ξ (v ξ') = ξ' → ∀ w ∈ ball (v ξ) (r ξ), w ∈ ball (v ξ') (r ξ') → s ξ' w = s ξ w := fun ξ ξ' h5 h6 w h7 h8 =>
    uniq hv ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ((hs ξ').1.mono inter_subset_right) ((hs ξ).1.mono inter_subset_left) (fun y hy => by rw [(hs ξ').2.2 y hy.2, (hs ξ).2.2 y hy.1])
      (a := v ξ') ⟨h5, mem_ball_self (h1 ξ')⟩ (by rw [(hs ξ').2.1, h6]) ⟨h7, h8⟩
  have hd : ∀ ξ, Tendsto (fun ξ' => dist (v ξ') (v ξ)) (𝓝 ξ) (𝓝 0) := fun ξ => by
    have h : Continuous fun ξ' => dist (v ξ') (v ξ) := hvc.dist continuous_const
    have h' := h.tendsto ξ
    rwa [dist_self] at h'
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun ξ => by
    have h5 : ∀ᶠ ξ' in 𝓝 ξ, dist (r ξ') (r ξ) ≤ dist (v ξ') (v ξ) := by
      filter_upwards [hnear ξ, (hd ξ).eventually (gt_mem_nhds (half_pos (h1 ξ)))] with ξ' h6 h7
      have h8 := hrad ξ ξ' h6.1 h6.2
      have h9 : v ξ ∈ ball (v ξ') (r ξ') := by rw [mem_ball, dist_comm]; linarith
      have h10 : s ξ' (v ξ) = ξ := by rw [hag ξ ξ' h6.1 h6.2 _ (mem_ball_self (h1 ξ)) h9, (hs ξ).2.1]
      have h11 := hrad ξ' ξ h9 h10
      rw [dist_comm (v ξ) (v ξ')] at h11
      rw [Real.dist_eq, abs_le]; constructor <;> linarith
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) h5 (hd ξ))
  refine ⟨r, s, fun ξ => ⟨h1 ξ, h2 ξ, hs ξ, h4 ξ⟩, hu, hrc, ?_⟩
  rintro ⟨ξ, w⟩ hw
  have hw' : w ∈ ball (v ξ) (r ξ) := hw
  have h5 : ContinuousAt (fun q : E × V => s ξ q.2) (ξ, w) := ContinuousAt.comp (f := fun q : E × V => q.2) (((hs ξ).1 w hw').continuousAt (isOpen_ball.mem_nhds hw')) continuousAt_snd
  refine (h5.congr ?_).continuousWithinAt
  have h6 : ∀ᶠ q : E × V in 𝓝 (ξ, w), q.2 ∈ ball (v ξ) (r ξ) := continuousAt_snd.eventually (isOpen_ball.mem_nhds hw')
  have h7 : ∀ᶠ q : E × V in 𝓝 (ξ, w), dist q.2 (v q.1) < r q.1 :=
    ((continuous_snd.dist (hvc.comp continuous_fst)).continuousAt).eventually_lt (hrc.comp continuous_fst).continuousAt hw'
  filter_upwards [h6, h7, continuousAt_fst.eventually (hnear ξ)] with q h8 h9 h10
  exact (hag ξ q.1 h10.1 h10.2 q.2 h8 h9).symm
end
end FLSECT
end

section
set_option linter.all false
open Topology Filter
namespace FLFP
open FLISO1P (isFr_of_inv isFr_lin kp mvR vc_mvR mvR_cont mvR_zero mvR_add mvR_smul hom_loc scF isFr_sc)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

/-- **Lemma VI.21** for the space of the pairs `(x, f)`, for each norm on the value space -/
theorem sect_ut (hM : IsIrreducible M) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (A → ℂ) ≃ₜ V) : ∃ (r : UT cs χ A → ℝ) (s : UT cs χ A → V → UT cs χ A),
    (∀ ξ, 0 < r ξ ∧ r ξ ≤ 1 ∧ FLSECT.Sec (fun m => L (UT.val cs χ m)) ξ (r ξ) (s ξ) ∧ ∀ ρ, ρ ≤ 1 → (∃ s', FLSECT.Sec (fun m => L (UT.val cs χ m)) ξ ρ s') → ρ ≤ r ξ) ∧
    (∀ ξ s', FLSECT.Sec (fun m => L (UT.val cs χ m)) ξ (r ξ) s' → Set.EqOn s' (s ξ) (Metric.ball (L (UT.val cs χ ξ)) (r ξ))) ∧
    Continuous r ∧ ContinuousOn (fun q : UT cs χ A × V => s q.1 q.2) {q | q.2 ∈ Metric.ball (L (UT.val cs χ q.1)) (r q.1)} :=
  haveI := ut_t2 cs (χ := χ) (A := A) hM
  FLSECT.sect (L.isLocalHomeomorph.comp (val_loc cs hM))

/-- `M (e, f) = (e, M f)` -/
noncomputable def matU (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) : UT cs χ A → UT cs χ A :=
  Quotient.lift (fun q : FrPre cs χ A => mkU cs χ q.1.1 (fun z => L (q.1.2 z)) (isFr_lin cs hM L q.2)) fun q q' h => (mkU_eq cs).2 ⟨h.1, h.2.mono fun z hz => by
    show L _ = L _
    rw [hz]⟩

theorem matU_mk (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (e : Reg cs) (f : (B → ℂ) → A → ℂ) (h : IsFr cs χ f e) : matU cs hM L (mkU cs χ e f h) = mkU cs χ e (fun z => L (f z)) (isFr_lin cs hM L h) := rfl

/-- the action of an invertible matrix on `U_A` -/
noncomputable def matA (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) : UA cs χ A → UA cs χ A := Quotient.map (matU cs hM L) fun m m' ⟨g, hg⟩ => ⟨g, by
  have h1 : g • m' = m := hg
  subst h1
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m'
  rfl⟩

theorem matA_cl (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (m : UT cs χ A) : matA cs hM L (cl cs χ m) = cl cs χ (matU cs hM L m) := rfl

/-- two continuous lifts to `Ũ_A` over a preconnected space that agree at a point are equal -/
theorem lift_unique {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (hM : IsIrreducible M) {φ ψ : T → UT cs χ A} (h1 : Continuous φ) (h2 : Continuous ψ) (h : ∀ s, UT.pt cs χ (φ s) = UT.pt cs χ (ψ s)) (a : T) (ha : φ a = ψ a) : φ = ψ :=
  (pt_cov cs hM).eq_of_comp_eq h1 h2 (funext h) a ha
end Gen

section Fc
open FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- `p` is a frame at the points of the tube -/
theorem isFr_p (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p) {e : Reg cs} (he : vc cs e.1 ∈ tube M) : IsFr cs χ (fun z j => p j z) e :=
  isFr_of_inv cs (fun j => (hp.1 j).1 _ he) (IsSB.frame cs χ hM hω hp he)

/-- the frames with continuous logarithms form a continuous lift -/
theorem lift_fg (N : NF cs χ K p d u H) (E : ES cs χ ω p q) (hM : IsIrreducible M) {T : Type*} [TopologicalSpace T] {x : T → Reg cs} (hx : Continuous x) {t : T → B → ℂ} (ht : ∀ k ∈ K, Continuous fun s => t s k)
    (hG : ∀ s, vc cs (x s).1 ∈ Gd cs χ K u) (hi : ∀ s, (fderiv ℂ (Ph χ K d u H) (vc cs (x s).1)).IsInvertible) (he : ∀ s, ∀ k ∈ K, Ph χ K d u H (vc cs (x s).1) k ^ 2 = Complex.exp (t s k)) :
    ∃ h : ∀ s, IsFr cs χ (Fg χ K d u H (t s)) (x s), Continuous fun s => mkU cs χ (x s) (Fg χ K d u H (t s)) (h s) := by
  have h : ∀ s, IsFr cs χ (Fg χ K d u H (t s)) (x s) := fun s => by
    obtain ⟨h1, h2⟩ := fg_frame cs χ K N E (hG s) (he s) (hi s)
    exact isFr_of_inv cs h1 h2
  refine ⟨h, cont_iff cs hx fun s => ⟨Fg χ K d u H (t s), ?_⟩⟩
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ k ∈ K, |(t s' k - t s k).im| < Real.pi / 2 := (Filter.eventually_all_finset K).2 fun k hk => by
    have h2 : Continuous fun s' => |(t s' k - t s k).im| := (Complex.continuous_im.comp ((ht k hk).sub continuous_const)).abs
    exact h2.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos Real.pi_pos)
  filter_upwards [h1] with s' h2
  have h3 := fg_near cs χ K N (hG s') (he s') h2
  exact ⟨isFr_congr cs h3 (h s'), (mkU_eq cs).2 ⟨rfl, h3⟩⟩
end Fc
end FLFP
end

section
set_option linter.all false
open Topology Filter
namespace FLFACE4
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1
open CLORTH (PP)
open FLFACE (IsSB ES CK Dsc)

section St
variable {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]

/-- `Γ_jl = 2 cos(π/m_jl)`, and `0` on the diagonal -/
noncomputable def Gam (j l : B) : ℝ := if j = l then 0 else 2 * Real.cos (Real.pi / M j l)

variable {M} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the normalised functions `p_j`: the half turn of `p_k` at the wall `j` is `p_k ± i Γ_jk p_j` -/
def IsP (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) : Prop := IsSB cs χ ω p ∧ CLENDS.HalfNum cs χ p (Gam M)

def IsPt (p : B → (B → ℂ) → ℂ) (e : Reg cs) (m : UT cs χ B) : Prop := ∃ h : IsFr cs χ (fun z j => p j z) e, m = mkU cs χ e (fun z j => p j z) h

/-- `u' = T · u` in `U_A`: `u = [x, f]` and `u' = [x, T f]` -/
def IsAct {A : Type} [Fintype A] (T : (A → ℂ) → A → ℂ) (u u' : UA cs χ A) : Prop :=
  ∃ e f h h', u = cl cs χ (mkU cs χ e f h) ∧ u' = cl cs χ (mkU cs χ e (fun z => T (f z)) h')

/-- **Proposition VI.23 (1)**; `U z l = u_l(z)` for `l ∈ K` and `U z j = g_j(z)` for `j ∉ K` -/
def Face1 (K : Finset B) (p : B → (B → ℂ) → ℂ) (x₀ c : B → ℝ) (N : Set (B → ℂ)) (r₀ : ℝ) (U : (B → ℂ) → B → ℂ) : Prop :=
  IsOpen N ∧ re2c x₀ ∈ N ∧ 0 < r₀ ∧ (∀ l ∈ K, wC cs (cs.simple l) '' N = N) ∧
  AnalyticOnNhd ℂ U N ∧ Set.BijOn U N {w | ∀ j, ‖w j - (c j : ℂ)‖ < r₀} ∧ (∃ Ψ, AnalyticOnNhd ℂ Ψ {w | ∀ j, ‖w j - (c j : ℂ)‖ < r₀} ∧ ∀ z ∈ N, Ψ (U z) = z) ∧
  (∀ x, re2c x ∈ N → ∀ j, (U (re2c x) j).im = 0) ∧
  (∀ z ∈ N, (∃ x ∈ oCh M, z = re2c x) ↔ (∀ j, (U z j).im = 0) ∧ ∀ l ∈ K, 0 < (U z l).re) ∧
  (∀ z ∈ N, (∃ b : Lbl cs, IsNonneg b.1 ∧ pr M b.1 z = 0) ↔ ∏ l ∈ K, U z l = 0) ∧
  (∀ l ∈ K, ∀ z ∈ N, U (wC cs (cs.simple l) z) = Function.update (U z) l (-U z l)) ∧
  (∀ x ∈ oCh M, re2c x ∈ N → (∀ l ∈ K, p l (re2c x) = U (re2c x) l ^ 2 ∧ 0 < (p l (re2c x)).re ∧ (p l (re2c x)).im = 0) ∧
    ∀ j, j ∉ K → p j (re2c x) = U (re2c x) j + ∑ l ∈ K, ((Gam M j l / (2 * Real.pi) : ℝ) : ℂ) * (p l (re2c x) * (Real.log (p l (re2c x)).re : ℂ))) ∧
  ∀ γ : unitInterval → Reg cs, Continuous γ → (∀ s, vc cs (γ s).1 ∈ N) → (∃ x ∈ oCh M, vc cs (γ 0).1 = re2c x) →
    (∃ φ : unitInterval → UT cs χ B, Continuous φ ∧ (∀ s, UT.pt cs χ (φ s) = γ s) ∧ IsPt cs χ p (γ 0) (φ 0)) ∧
    ∀ φ : unitInterval → UT cs χ B, Continuous φ → (∀ s, UT.pt cs χ (φ s) = γ s) → IsPt cs χ p (γ 0) (φ 0) →
      ∃ L : unitInterval → B → ℂ, (∀ l ∈ K, Continuous fun s => L s l) ∧ (∀ l ∈ K, (L 0 l).im = 0) ∧
        (∀ s, ∀ l ∈ K, Complex.exp (L s l) = UT.val cs χ (φ s) l ∧ UT.val cs χ (φ s) l = U (vc cs (γ s).1) l ^ 2) ∧
        ∀ s, ∀ j, j ∉ K → UT.val cs χ (φ s) j = U (vc cs (γ s).1) j + ∑ l ∈ K, ((Gam M j l / (2 * Real.pi) : ℝ) : ℂ) * (UT.val cs χ (φ s) l * L s l)

/-- the set `Z_ε` -/
def Zs (K : Finset B) (c : B → ℝ) (ςm ε : ℝ) : Set ((B → ℂ) × (K → ℝ)) :=
  {q | (∀ l : K, 0 < ‖q.1 l‖ ∧ ‖q.1 l‖ < ε ∧ q.1 l = ‖q.1 l‖ * Complex.exp (Complex.I * q.2 l) ∧ |q.2 l| < ςm) ∧ ∀ j, j ∉ K → ‖q.1 j - (c j : ℂ)‖ < ε}

/-- the points of `Z_ε` with `ς = 0` and `z` real -/
def Zr (K : Finset B) (c : B → ℝ) (ςm ε : ℝ) (q : Zs K c ςm ε) : Prop := q.1.2 = 0 ∧ ∀ j, (q.1.1 j).im = 0

/-- **Proposition VI.23 (2)**; `F(z, ς) = (Y(z, ς), p)`, `p` continued along `Y` -/
def Face2 (K : Finset B) (p : B → (B → ℂ) → ℂ) (x₀ c : B → ℝ) (N : Set (B → ℂ)) (U : (B → ℂ) → B → ℂ) (ςm ε : ℝ) (Y : Zs K c ςm ε → Reg cs) (F : Zs K c ςm ε → UT cs χ B) : Prop :=
  Continuous Y ∧ (∀ q, vc cs (Y q).1 ∈ N) ∧
  (∀ᶠ x in 𝓝 x₀, x ∈ oCh M → ∃ h : ((fun j => p j (re2c x)), 0) ∈ Zs K c ςm ε, vc cs (Y ⟨_, h⟩).1 = re2c x) ∧
  Continuous F ∧ (∀ q, UT.pt cs χ (F q) = Y q) ∧ (∀ q, Zr K c ςm ε q → (∃ x ∈ oCh M, vc cs (Y q).1 = re2c x) ∧ IsPt cs χ p (Y q) (F q)) ∧ (∀ q, UT.val cs χ (F q) = q.1.1) ∧
  (∀ q, ∃ β : unitInterval → Zs K c ςm ε, Continuous β ∧ Zr K c ςm ε (β 0) ∧ β 1 = q) ∧
  (∀ β : unitInterval → Zs K c ςm ε, Continuous β → Zr K c ςm ε (β 0) → ∀ φ : unitInterval → UT cs χ B, Continuous φ → (∀ s, UT.pt cs χ (φ s) = Y (β s)) → IsPt cs χ p (Y (β 0)) (φ 0) → φ 1 = F (β 1)) ∧
  (Continuous fun q => cl cs χ (F q)) ∧ (∀ q, UA.val cs χ (cl cs χ (F q)) = q.1.1) ∧
  ∀ q, ∀ l : K, U (vc cs (Y q).1) l = (Real.sqrt ‖q.1.1 l‖ : ℂ) * Complex.exp (Complex.I * q.1.2 l / 2)

/-- the matrix `M` of (3) -/
noncomputable def Tw (M : CoxeterMatrix B) (K K' : Finset B) (z : B → ℂ) : B → ℂ := fun j => if j ∈ K then z j else z j + Complex.I * ∑ l ∈ K', (Gam M j l : ℂ) * z l

/-- **Proposition VI.23 (3)**; the product of the `s_l`, `l ∈ K'`, in each order -/
def Face3 (K : Finset B) (c : B → ℝ) (ςm ε : ℝ) (Y : Zs K c ςm ε → Reg cs) (F : Zs K c ςm ε → UT cs χ B) : Prop :=
  ∀ K' ⊆ K, ∀ q q' : Zs K c ςm ε, (∀ l : K, q'.1.2 l = q.1.2 l + if (l : B) ∈ K' then 2 * Real.pi else 0) → q'.1.1 = Tw M K K' q.1.1 →
    (∀ o : List B, o.Nodup → o.toFinset = K' → Y q' = (o.map cs.simple).prod • Y q) ∧ IsAct cs χ (Tw M K K') (cl cs χ (F q)) (cl cs χ (F q'))

/-- **Proposition VI.23** -/
def FaceAll (p : B → (B → ℂ) → ℂ) : Prop :=
  ∀ K : Finset B, K.Nonempty → (∀ k ∈ K, ∀ l ∈ K, k ≠ l → M k l = 2) → ∀ x₀ ∈ cCh M, (∀ j, prR M (simpleRoot j) x₀ = 0 ↔ j ∈ K) →
    ∃ c : B → ℝ, (∀ j, p j (re2c x₀) = (c j : ℂ)) ∧ (∀ j, j ∉ K → 0 < c j) ∧ (∀ l ∈ K, c l = 0) ∧
    ∃ N r₀ U, Face1 cs χ K p x₀ c N r₀ U ∧ ∀ ςm, 0 < ςm → ∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ Y F, Face2 cs χ K p x₀ c N U ςm ε Y F ∧ Face3 cs χ K c ςm ε Y F
end St

section Pf
open FLFACE FLFP
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open FLISO1P (isFr_of_inv isFr_lin kp mvR vc_mvR mvR_cont mvR_zero mvR_add mvR_smul hom_loc scF isFr_sc)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {u H : B → (B → ℂ) → ℂ}

theorem gam_symm (j l : B) : Gam M j l = Gam M l j := by
  unfold Gam; rw [M.symmetric l j]; by_cases h : j = l
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem lbl_PR (b : Lbl cs) (h : IsNonneg b.1) : b.1 ∈ PR cs := by
  classical
  unfold PR; exact Finset.mem_filter.2 ⟨b.2, h⟩

theorem PR_lbl {b : B →₀ ℝ} (h : b ∈ PR cs) : ∃ h' : b ∈ aPos cs, IsNonneg (⟨b, h'⟩ : Lbl cs).1 := by
  classical
  unfold PR at h; exact ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩

theorem isP_td (h : IsP cs χ ω p) : TD cs χ p (Gam M) := ⟨h.2.2, h.2.1, fun j k hjk => by
  unfold Gam; split_ifs
  · rfl
  · rw [hjk]; norm_num⟩

/-- the logarithms at a point of the chamber -/
noncomputable def tP (K : Finset B) (p : B → (B → ℂ) → ℂ) (x : B → ℝ) : B → ℂ := fun j => if j ∈ K then ((Real.log (PP p x j) : ℝ) : ℂ) else ((PP p x j : ℝ) : ℂ)

variable (N : NF cs χ K p (Gam M) u H) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p) (E : ES cs χ ω p q)
include N hM hω hp E

theorem ch_fg {x : B → ℝ} (hx : x ∈ oCh M) (hG : re2c x ∈ Gd cs χ K u) : Ph χ K (Gam M) u H (re2c x) = ps χ K (Gam M) (tP K p x) ∧ (∀ k ∈ K, Ph χ K (Gam M) u H (re2c x) k ^ 2 = Complex.exp (tP K p x k)) ∧
    (∀ k ∈ K, 0 < PP p x k) ∧ Fg χ K (Gam M) u H (tP K p x) =ᶠ[𝓝 (re2c x)] fun z j => p j z := by
  have h1 : Ph χ K (Gam M) u H (re2c x) = ps χ K (Gam M) (tP K p x) := ph_ch cs χ K N hM hω hp E hx hG
  have h2 : ∀ k ∈ K, Ph χ K (Gam M) u H (re2c x) k ^ 2 = Complex.exp (tP K p x k) := fun k hk => by rw [h1]; exact ps_sq cs χ K hk
  refine ⟨h1, h2, fun k hk => (PP_open cs χ hM hω hp fun j => (hx j).le).1 hx k, fg_tube cs χ K N hG (re2c_tube.2 hx) h2 fun k hk => ?_⟩
  have h3 : (2 * Complex.log (Ph χ K (Gam M) u H (re2c x) k) - tP K p x k).im = 0 := by
    rw [h1, ps_in cs χ K hk]
    simp only [tP, if_pos hk]
    rw [show (1 / 2 : ℂ) * ((Real.log (PP p x k) : ℝ) : ℂ) = ((1 / 2 * Real.log (PP p x k) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast; ring_nf; simp
  rw [h3, abs_zero]; exact half_pos Real.pi_pos

theorem face1 {x₀ : B → ℝ} (hx : x₀ ∈ FLFACE.Face χ K) {S U : Set (B → ℂ)} {r : ℝ} {Ψ : (B → ℂ) → B → ℂ} (X : Bx cs χ K p (Gam M) u H x₀ S U r Ψ) :
    Face1 cs χ K p x₀ (PP p x₀) U r (Ph χ K (Gam M) u H) := by
  classical
  have hal : ∀ z, ∀ k ∈ K, Ph χ K (Gam M) u H z k = 0 ↔ pr M (simpleRoot k) z = 0 := fun z k hk => ph_zero cs χ K N hk
  refine ⟨X.op, X.mem, X.pos, fun l hl => ?_, fun z hz => ph_an cs χ K N (X.gd z hz), ⟨X.img, fun a ha b hb hab => ?_, fun w hw => ⟨Ψ w, X.rgt w hw⟩⟩, ⟨Ψ, X.an, X.lft⟩,
    fun x hx' j => ph_real cs χ K N E (X.gd _ hx') j, fun z hz => ⟨?_, fun h => ?_⟩, fun z hz => ⟨?_, fun h => ?_⟩, fun l hl z hz => ph_sj cs χ K N hl (X.gd z hz), fun x hxo hxU => ?_, fun γ hγ hγU hγ0 => ?_⟩
  · refine Set.Subset.antisymm ?_ fun z hz => ⟨_, X.ref l hl z hz, wC_sj cs l z⟩
    rintro _ ⟨z, hz, rfl⟩; exact X.ref l hl z hz
  · rw [← X.lft a ha, ← X.lft b hb]; exact congrArg Ψ hab
  · rintro ⟨x, hxo, rfl⟩
    refine ⟨fun j => ph_real cs χ K N E (X.gd _ hz) j, fun l hl => ?_⟩
    rw [(ch_fg cs χ K N hM hω hp E hxo (X.gd _ hz)).1, ps_in cs χ K hl]
    simp only [tP, if_pos hl]
    rw [show (1 / 2 : ℂ) * ((Real.log (PP p x l) : ℝ) : ℂ) = ((1 / 2 * Real.log (PP p x l) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact Real.exp_pos _
  · obtain ⟨x, hxo, h1⟩ := X.real _ (X.img z hz) h.1 h.2
    exact ⟨x, hxo, by rw [← h1, X.lft z hz]⟩
  · rintro ⟨b, hb, hb0⟩
    by_contra hne
    rw [Finset.prod_eq_zero_iff] at hne
    push Not at hne
    exact gd_reg cs χ K N (X.gd z hz) hne b.1 (lbl_PR cs b hb) hb0
  · obtain ⟨k, hk, h1⟩ := Finset.prod_eq_zero_iff.1 h
    obtain ⟨h2, h3⟩ := PR_lbl cs (simple_PR cs k)
    exact ⟨⟨simpleRoot k, h2⟩, h3, (hal z k hk).1 h1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ch_fg cs χ K N hM hω hp E hxo (X.gd _ hxU)
    have h5 : ∀ j, p j (re2c x) = ((PP p x j : ℝ) : ℂ) := fun j => edge_real cs χ hM hω hp (fun j => (hxo j).le) j
    have h6 : ∀ l ∈ K, Complex.exp (tP K p x l) = p l (re2c x) := fun l hl => by
      simp only [tP, if_pos hl]; rw [← Complex.ofReal_exp, Real.exp_log (h3 l hl), h5]
    refine ⟨fun l hl => ⟨by rw [h2 l hl, h6 l hl], by rw [h5]; exact h3 l hl, by rw [h5]; exact Complex.ofReal_im _⟩, fun j hj => ?_⟩
    have h7 : Fg χ K (Gam M) u H (tP K p x) (re2c x) j = p j (re2c x) := congrFun h4.self_of_nhds j
    rw [fg_val cs χ K N h2, if_neg hj] at h7
    rw [← h7]; congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [h6 k hk, gam_symm j k, h5, Complex.ofReal_re]; simp only [tP, if_pos hk]
  · obtain ⟨x, hxo, hx0⟩ := hγ0
    have hG : ∀ s, vc cs (γ s).1 ∈ Gd cs χ K u := fun s => X.gd _ (hγU s)
    obtain ⟨h1, h2, h3, h4⟩ := ch_fg cs χ K N hM hω hp E hxo (by rw [← hx0]; exact hG 0)
    have hvc : Continuous fun s => vc cs (γ s).1 := (CLRFUNIQ.vc_cont cs).comp hγ
    have hPc : ∀ k, Continuous fun s => Ph χ K (Gam M) u H (vc cs (γ s).1) k := fun k => continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (f := fun s => vc cs (γ s).1) (analyticAt_pi_iff.1 (ph_an cs χ K N (hG s)) k).continuousAt hvc.continuousAt
    have hne : ∀ s, ∀ k ∈ K, Ph χ K (Gam M) u H (vc cs (γ s).1) k ^ 2 ≠ 0 := fun s k hk h => by
      obtain ⟨h5, h6⟩ := PR_lbl cs (simple_PR cs k)
      exact CLMAXI.reg_ne (γ s) ⟨simpleRoot k, h5⟩ h6 ((hal _ k hk).1 (pow_eq_zero_iff two_ne_zero |>.1 h))
    have hL : ∀ k : B, ∃ L : unitInterval → ℂ, k ∈ K → Continuous L ∧ L 0 = tP K p x k ∧ ∀ s, Complex.exp (L s) = Ph χ K (Gam M) u H (vc cs (γ s).1) k ^ 2 := fun k => by
      by_cases hk : k ∈ K
      · obtain ⟨Γ, h5, h6⟩ := Complex.isCoveringMap_exp.exists_path_lifts ⟨fun s => ⟨Ph χ K (Gam M) u H (vc cs (γ s).1) k ^ 2, hne s k hk⟩, Continuous.subtype_mk ((hPc k).pow 2) _⟩ (tP K p x k)
          (Subtype.ext (by show Ph χ K (Gam M) u H (vc cs (γ 0).1) k ^ 2 = _; rw [hx0, h2 k hk]))
        exact ⟨Γ, fun _ => ⟨Γ.continuous, h6, fun s => congrArg Subtype.val (congrFun h5 s)⟩⟩
      · exact ⟨fun _ => 0, fun h => absurd h hk⟩
    choose L hL using hL
    obtain ⟨h5, h6⟩ := lift_fg cs χ K N E hM hγ (t := fun s k => L k s) (fun k hk => (hL k hk).1) hG (fun s => X.inv _ (hγU s)) fun s k hk => ((hL k hk).2.2 s).symm
    have h7 : IsPt cs χ p (γ 0) (mkU cs χ (γ 0) (Fg χ K (Gam M) u H fun k => L k 0) (h5 0)) := by
      have h8 : Fg χ K (Gam M) u H (fun k => L k 0) = Fg χ K (Gam M) u H (tP K p x) := by
        funext z j
        by_cases hj : j ∈ K
        · rw [fg_in cs χ K hj, fg_in cs χ K hj]
        · rw [fg_out cs χ K hj, fg_out cs χ K hj]; congr 1
          exact Finset.sum_congr rfl fun k hk => by rw [(hL k hk).2.1]
      refine ⟨isFr_p cs χ hM hω hp (by rw [hx0]; exact re2c_tube.2 hxo), (mkU_eq cs).2 ⟨rfl, ?_⟩⟩
      rw [h8, hx0]; exact h4
    refine ⟨⟨_, h6, fun s => rfl, h7⟩, fun φ hφ hφp hφ0 => ⟨fun s k => L k s, fun l hl => (hL l hl).1, fun l hl => ?_, ?_⟩⟩
    · show (L l 0).im = 0
      rw [(hL l hl).2.1]; simp only [tP, if_pos hl]; exact Complex.ofReal_im _
    · have h8 : φ = fun s => mkU cs χ (γ s) (Fg χ K (Gam M) u H fun k => L k s) (h5 s) := lift_unique cs hM hφ h6 hφp 0 (by
        obtain ⟨a1, a2⟩ := hφ0; obtain ⟨b1, b2⟩ := h7; rw [a2]; exact b2.symm)
      subst h8
      have h9 : ∀ s, ∀ l ∈ K, Fg χ K (Gam M) u H (fun k => L k s) (vc cs (γ s).1) l = Ph χ K (Gam M) u H (vc cs (γ s).1) l ^ 2 := fun s l hl => fg_in cs χ K hl
      refine ⟨fun s l hl => ⟨((hL l hl).2.2 s).trans (h9 s l hl).symm, h9 s l hl⟩, fun s j hj => ?_⟩
      show Fg χ K (Gam M) u H (fun k => L k s) (vc cs (γ s).1) j = _
      rw [fg_val cs χ K N fun k hk => ((hL k hk).2.2 s).symm, if_neg hj]; congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      show _ = _ * (Fg χ K (Gam M) u H (fun k => L k s) (vc cs (γ s).1) k * L k s)
      rw [h9 s k hk, (hL k hk).2.2 s, gam_symm j k]
end Pf
end FLFACE4
end

section
set_option linter.all false
open Topology Filter
namespace FLFACE4
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1
open CLORTH (PP)
open FLFACE FLFP
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open FLISO1P (isFr_of_inv isFr_lin kp mvR vc_mvR mvR_cont mvR_zero mvR_add mvR_smul hom_loc scF isFr_sc)

theorem eps_ex {η : ℝ} (hη : 0 < η) (ςm : ℝ) : ∃ ε₀, 0 < ε₀ ∧ ∀ s, 0 < s → s < ε₀ → s * (|Real.log s| + |ςm|) < η := by
  have h1 : Continuous fun s : ℝ => |s * Real.log s| + s * |ςm| := Real.continuous_mul_log.abs.add (continuous_id.mul continuous_const)
  have h2 := h1.continuousAt.eventually_lt (x₀ := (0 : ℝ)) (continuousAt_const (y := η)) (by simpa using hη)
  obtain ⟨ε₀, h3, h4⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ε₀, h3, fun s hs hs' => ?_⟩
  have h5 := h4 (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hs')
  rw [abs_mul, abs_of_pos hs] at h5
  linarith [mul_add s |Real.log s| |ςm|]

section Pf
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) [CK M K]
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {u H : B → (B → ℂ) → ℂ}

include χ in
theorem rf_list {o : List B} (h : o.Nodup) (hK : ∀ k ∈ o, k ∈ K) (z : B → ℂ) : wC cs (o.map cs.simple).prod z = rf M o.toFinset z := by
  induction o with
  | nil => simp only [List.map_nil, List.prod_nil, List.toFinset_nil]; rw [wC_one, rf_empty]
  | cons k o ih =>
    rw [List.nodup_cons] at h
    have h1 : o.toFinset ⊆ Kc χ K := fun l hl => hK l (List.mem_cons_of_mem _ (List.mem_toFinset.1 hl))
    rw [List.map_cons, List.prod_cons, wC_mul, ih h.2 fun l hl => hK l (List.mem_cons_of_mem _ hl), List.toFinset_cons, rf_insert cs χ K h1 (hK k List.mem_cons_self) (by rw [List.mem_toFinset]; exact h.1)]

/-- the parameters that belong to `(z, ς)` -/
noncomputable def tt (K : Finset B) (q : (B → ℂ) × (K → ℝ)) : B → ℂ := fun j => if h : j ∈ K then ((Real.log ‖q.1 j‖ : ℝ) : ℂ) + Complex.I * (q.2 ⟨j, h⟩ : ℂ) else q.1 j

theorem tt_in {q : (B → ℂ) × (K → ℝ)} {l : B} (hl : l ∈ K) : tt K q l = ((Real.log ‖q.1 l‖ : ℝ) : ℂ) + Complex.I * (q.2 ⟨l, hl⟩ : ℂ) := dif_pos hl
theorem tt_out {q : (B → ℂ) × (K → ℝ)} {j : B} (hj : j ∉ K) : tt K q j = q.1 j := dif_neg hj

variable {c : B → ℝ} {ςm ε : ℝ}

theorem tt_exp {q : (B → ℂ) × (K → ℝ)} (hq : q ∈ Zs K c ςm ε) {l : B} (hl : l ∈ K) : Complex.exp (tt K q l) = q.1 l := by
  obtain ⟨h1, -, h2, -⟩ := hq.1 ⟨l, hl⟩
  rw [tt_in K hl, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h1]; exact h2.symm

theorem tt_cont : Continuous fun q : Zs K c ςm ε => tt K q.1 := continuous_pi fun j => by
  have h0 : Continuous fun q : Zs K c ςm ε => q.1.1 j := (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)
  by_cases hj : j ∈ K
  · simp only [tt_in K hj]
    refine (Complex.continuous_ofReal.comp (h0.norm.log fun q => (q.2.1 ⟨j, hj⟩).1.ne')).add (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    exact (continuous_apply (⟨j, hj⟩ : K)).comp (continuous_snd.comp continuous_subtype_val)
  · simp only [tt_out K hj]; exact h0

/-- for small `ε` the coordinates are in the polydisc -/
theorem small_ex (d : B → B → ℝ) (hc : ∀ l ∈ K, c l = 0) {r : ℝ} (hr : 0 < r) (ςm : ℝ) : ∃ ε₀, 0 < ε₀ ∧ ∀ ε, ε ≤ ε₀ → ∀ q ∈ Zs K c ςm ε, ∀ j, ‖ps χ K d (tt K q) j - (c j : ℂ)‖ < r := by
  let C : ℝ := ∑ j, ∑ k, |d k j / (2 * Real.pi)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨ε₁, h1, h2⟩ := eps_ex (η := r / (2 * (C + 1))) (by positivity) ςm
  refine ⟨min ε₁ (min (r / 2) (r ^ 2)), by positivity, fun ε hε q hq j => ?_⟩
  have e1 := hε.trans (min_le_left _ _)
  have e2 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hj : j ∈ K
  · obtain ⟨g1, g2, g3, g4⟩ := hq.1 ⟨j, hj⟩
    have g1' : 0 < ‖q.1 j‖ := g1
    have g2' : ‖q.1 j‖ < ε := g2
    rw [hc j hj, Complex.ofReal_zero, sub_zero]
    have h3 : ‖ps χ K d (tt K q) j‖ ^ 2 = ‖q.1 j‖ := by rw [← norm_pow, ps_sq cs χ K hj, tt_exp K hq hj]
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    rw [h3]; linarith
  · rw [ps_out cs χ K hj, tt_out K hj]
    have g := hq.2 j hj
    have h3 : ‖∑ k ∈ Kc χ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (tt K q k) * tt K q k)‖ ≤ C * (r / (2 * (C + 1))) := by
      refine (norm_sum_le _ _).trans ?_
      have h4 : ∀ k ∈ Kc χ K, ‖((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (tt K q k) * tt K q k)‖ ≤ |d k j / (2 * Real.pi)| * (r / (2 * (C + 1))) := fun k hk => by
        obtain ⟨g1, g2, g3, g4⟩ := hq.1 ⟨k, hk⟩
        have g1' : 0 < ‖q.1 k‖ := g1
        have g2' : ‖q.1 k‖ < ε := g2
        rw [norm_mul, norm_mul, tt_exp K hq hk, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (h2 _ g1' (by linarith)).le) (abs_nonneg _)
        rw [tt_in K (show k ∈ K from hk)]
        refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]) ?_)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact g4.le.trans (le_abs_self _)
      refine (Finset.sum_le_sum h4).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => abs_nonneg _).trans ?_
      exact Finset.single_le_sum (f := fun j => ∑ k, |d k j / (2 * Real.pi)|) (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h5 : C * (r / (2 * (C + 1))) < r / 2 := by
      rw [show C * (r / (2 * (C + 1))) = r / 2 * (C / (C + 1)) by field_simp]
      exact mul_lt_of_lt_one_right (half_pos hr) ((div_lt_one (by linarith)).2 (by linarith))
    calc _ = ‖(q.1 j - (c j : ℂ)) - ∑ k ∈ Kc χ K, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (tt K q k) * tt K q k)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < r := by linarith

/-- each point of `Z_ε` is the end of a path from a point with `ς = 0` and `z` real -/
theorem base_path (q : Zs K c ςm ε) : ∃ β : unitInterval → Zs K c ςm ε, Continuous β ∧ Zr K c ςm ε (β 0) ∧ β 1 = q := by
  obtain ⟨⟨z, ς⟩, hq⟩ := q
  let f : unitInterval → (B → ℂ) × (K → ℝ) := fun s => (fun j => if h : j ∈ K then (‖z j‖ : ℂ) * Complex.exp (Complex.I * ((s : ℝ) * ς ⟨j, h⟩ : ℝ)) else ((z j).re : ℂ) + ((s : ℝ) * (z j).im : ℝ) * Complex.I, fun l => (s : ℝ) * ς l)
  have hf : Continuous f := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun l => ?_)
    · by_cases h : j ∈ K
      · simp only [h, dif_pos]; fun_prop
      · simp only [h, dif_neg, not_false_eq_true]; fun_prop
    · fun_prop
  have hs : ∀ s : unitInterval, ∀ x : ℝ, |(s : ℝ) * x| ≤ |x| := fun s x => by
    rw [abs_mul, abs_of_nonneg s.2.1]; exact mul_le_of_le_one_left (abs_nonneg _) s.2.2
  have hn : ∀ (s : unitInterval) (l : K), ‖(f s).1 l‖ = ‖z l‖ := fun s l => by
    show ‖dite _ _ _‖ = _
    rw [dif_pos l.2, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  have hm : ∀ s, f s ∈ Zs K c ςm ε := fun s => ⟨fun l => ?_, fun j hj => ?_⟩
  · refine ⟨fun s => ⟨f s, hm s⟩, hf.subtype_mk _, ⟨?_, fun j => ?_⟩, Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun l => ?_))⟩
    · funext l; show ((0 : unitInterval) : ℝ) * ς l = 0; simp
    · show ((f 0).1 j).im = 0
      by_cases h : j ∈ K
      · simp [f, h]
      · simp [f, h]
    · show (f 1).1 j = z j
      by_cases h : j ∈ K
      · obtain ⟨-, -, g3, -⟩ := hq.1 ⟨j, h⟩
        simp only [f, h, dif_pos, Set.Icc.coe_one, one_mul]; exact g3.symm
      · simp only [f, h, dif_neg, not_false_eq_true, Set.Icc.coe_one, one_mul]; exact Complex.re_add_im _
    · show ((1 : unitInterval) : ℝ) * ς l = ς l; simp
  · obtain ⟨g1, g2, g3, g4⟩ := hq.1 l
    rw [hn]
    refine ⟨g1, g2, ?_, (hs s _).trans_lt g4⟩
    show dite _ _ _ = _
    rw [dif_pos l.2]
  · refine lt_of_le_of_lt ?_ (hq.2 j hj)
    show ‖dite _ _ _ - _‖ ≤ _
    rw [dif_neg hj]
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.normSq_apply, Complex.normSq_apply]
    have h1 : (((z j).re : ℂ) + ((s : ℝ) * (z j).im : ℝ) * Complex.I - (c j : ℂ)).re = (z j - (c j : ℂ)).re := by simp
    have h2 : (((z j).re : ℂ) + ((s : ℝ) * (z j).im : ℝ) * Complex.I - (c j : ℂ)).im = (s : ℝ) * (z j - (c j : ℂ)).im := by simp
    rw [h1, h2]
    have h3 := sq_le_sq.2 (hs s (z j - (c j : ℂ)).im)
    nlinarith [h3]

variable (N : NF cs χ K p (Gam M) u H) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p) (E : ES cs χ ω p q)
include N hM hω hp E

theorem face23 {x₀ : B → ℝ} (hx : x₀ ∈ FLFACE.Face χ K) {S U : Set (B → ℂ)} {r : ℝ} {Ψ : (B → ℂ) → B → ℂ} (X : Bx cs χ K p (Gam M) u H x₀ S U r Ψ) (ςm : ℝ) (hςm : 0 < ςm) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Y F, Face2 cs χ K p x₀ (PP p x₀) U (Ph χ K (Gam M) u H) ςm ε Y F ∧ Face3 cs χ K (PP p x₀) ςm ε Y F := by
  classical
  have hc0 : ∀ l ∈ K, PP p x₀ l = 0 := fun k hk => (PP_sign cs χ hM hω hp hx.1 k).2.2 ((hx.2 k).2 hk)
  obtain ⟨ε₀, h0, hsm⟩ := small_ex cs χ K (c := PP p x₀) (Gam M) hc0 X.pos ςm
  refine ⟨ε₀, h0, fun ε hε hε' => ?_⟩
  have hD : ∀ q : Zs K (PP p x₀) ςm ε, ps χ K (Gam M) (tt K q.1) ∈ Dsc p x₀ r := fun q => hsm ε hε' q.1 q.2
  have hex : ∀ q : Zs K (PP p x₀) ςm ε, ∃ e : Reg cs, vc cs e.1 = Ψ (ps χ K (Gam M) (tt K q.1)) := fun q => by
    refine CLRFUNIQ.reg_of cs (gd_reg cs χ K N (X.gd _ (X.rgt _ (hD q)).1) fun k hk => ?_)
    rw [(X.rgt _ (hD q)).2, ps_in cs χ K hk]; exact Complex.exp_ne_zero _
  choose Y hY using hex
  have hYU : ∀ q, vc cs (Y q).1 ∈ U := fun q => by rw [hY]; exact (X.rgt _ (hD q)).1
  have hYP : ∀ q, Ph χ K (Gam M) u H (vc cs (Y q).1) = ps χ K (Gam M) (tt K q.1) := fun q => by rw [hY]; exact (X.rgt _ (hD q)).2
  have hYc : Continuous Y := by
    rw [(vc_open cs).isInducing.continuous_iff]
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 : ContinuousAt (fun q : Zs K (PP p x₀) ςm ε => ps χ K (Gam M) (tt K q.1)) q := ContinuousAt.comp (f := fun q : Zs K (PP p x₀) ςm ε => tt K q.1) (ps_an cs χ K _).continuousAt (tt_cont K).continuousAt
    exact (ContinuousAt.comp (f := fun q : Zs K (PP p x₀) ςm ε => ps χ K (Gam M) (tt K q.1)) (X.an _ (hD q)).continuousAt h1).congr (.of_forall fun q => (hY q).symm)
  have hsq : ∀ q : Zs K (PP p x₀) ςm ε, ∀ k ∈ K, Ph χ K (Gam M) u H (vc cs (Y q).1) k ^ 2 = Complex.exp (tt K q.1 k) := fun q k hk => by rw [hYP]; exact ps_sq cs χ K hk
  obtain ⟨hfr, hF⟩ := lift_fg cs χ K N E hM hYc (t := fun q => tt K q.1) (fun k _ => (continuous_apply k).comp (tt_cont K)) (fun q => X.gd _ (hYU q)) (fun q => X.inv _ (hYU q)) hsq
  have hval : ∀ q : Zs K (PP p x₀) ςm ε, Fg χ K (Gam M) u H (tt K q.1) (vc cs (Y q).1) = q.1.1 := fun q => funext fun j => by
    rw [fg_val cs χ K N (hsq q)]
    by_cases hj : j ∈ K
    · rw [if_pos hj, tt_exp K q.2 hj]
    · rw [if_neg hj, hYP, ps_out cs χ K hj, tt_out K hj]; exact sub_add_cancel _ _
  have hbase : ∀ q : Zs K (PP p x₀) ςm ε, Zr K (PP p x₀) ςm ε q → (∃ x ∈ oCh M, vc cs (Y q).1 = re2c x) ∧ IsPt cs χ p (Y q) (mkU cs χ (Y q) (Fg χ K (Gam M) u H (tt K q.1)) (hfr q)) := fun q hq => by
    have him : ∀ k, (tt K q.1 k).im = 0 := fun k => by
      by_cases hk : k ∈ K
      · rw [tt_in K hk, hq.1]; simp
      · rw [tt_out K hk]; exact hq.2 k
    have hre : ∀ k ∈ K, ps χ K (Gam M) (tt K q.1) k = ((Real.exp (1 / 2 * (tt K q.1 k).re) : ℝ) : ℂ) := fun k hk => by
      rw [ps_in cs χ K hk, show tt K q.1 k = ((tt K q.1 k).re : ℂ) from Complex.ext (Complex.ofReal_re _).symm (by rw [him k, Complex.ofReal_im]), Complex.ofReal_re, Complex.ofReal_exp]; push_cast; rfl
    have hreal : ∀ j, (ps χ K (Gam M) (tt K q.1) j).im = 0 := fun j => by
      by_cases hj : j ∈ K
      · rw [hre j hj, Complex.ofReal_im]
      · have hr' : ∀ k, tt K q.1 k = ((tt K q.1 k).re : ℂ) := fun k => Complex.ext (Complex.ofReal_re _).symm (by rw [him k, Complex.ofReal_im])
        rw [ps_out cs χ K hj, Complex.sub_im, him j, Complex.im_sum, Finset.sum_eq_zero, sub_zero]
        intro k hk
        rw [hr' k, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
    obtain ⟨x, hxo, hx1⟩ := X.real _ (hD q) hreal fun k hk => by rw [hre k hk, Complex.ofReal_re]; exact Real.exp_pos _
    have hz : vc cs (Y q).1 = re2c x := by rw [hY, hx1]
    have hzt : vc cs (Y q).1 ∈ tube M := by rw [hz]; exact re2c_tube.2 hxo
    refine ⟨⟨x, hxo, hz⟩, isFr_p cs χ hM hω hp hzt, (mkU_eq cs).2 ⟨rfl, fg_tube cs χ K N (X.gd _ (hYU q)) hzt (hsq q) fun k hk => ?_⟩⟩
    rw [hYP, hre k hk, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.sub_im, him k]
    have : (2 * ((1 / 2 * (tt K q.1 k).re : ℝ) : ℂ)).im = 0 := by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [this, sub_zero, abs_zero]; exact half_pos Real.pi_pos
  refine ⟨Y, fun q => mkU cs χ (Y q) (Fg χ K (Gam M) u H (tt K q.1)) (hfr q), ⟨hYc, hYU, ?_, hF, fun q => rfl, hbase, hval, base_path K, fun β hβ hβ0 φ hφ hφp hφ0 => ?_, (cl_cont cs).comp hF, hval, fun q l => ?_⟩, ?_⟩
  · have hrc : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
    have h1 : ∀ j, ∀ᶠ x in 𝓝 x₀, x ∈ cCh M → |PP p x j - PP p x₀ j| < ε := fun j => by
      have h2 := (PP_cont cs χ hM hω hp) x₀ hx.1
      have h3 := (tendsto_pi_nhds.1 h2 j).eventually (Metric.ball_mem_nhds _ hε)
      exact (eventually_nhdsWithin_iff.1 h3).mono fun x hx' hxc => hx' hxc
    filter_upwards [eventually_all.2 h1, hrc.continuousAt.preimage_mem_nhds (X.op.mem_nhds X.mem)] with x h2 h3 hxo
    have hxc : x ∈ cCh M := fun j => (hxo j).le
    have h5 : ∀ j, p j (re2c x) = ((PP p x j : ℝ) : ℂ) := fun j => edge_real cs χ hM hω hp hxc j
    obtain ⟨g1, g2, g3, g4⟩ := ch_fg cs χ K N hM hω hp E hxo (X.gd _ h3)
    have h6 : ((fun j => p j (re2c x)), (0 : K → ℝ)) ∈ Zs K (PP p x₀) ςm ε := by
      refine ⟨fun l => ?_, fun j hj => ?_⟩
      · have h7 : ‖p l (re2c x)‖ = PP p x l := by rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (g3 l l.2)]
        show 0 < ‖p l (re2c x)‖ ∧ ‖p l (re2c x)‖ < ε ∧ p l (re2c x) = (‖p l (re2c x)‖ : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) ∧ |(0 : ℝ)| < ςm
        rw [h7]
        refine ⟨g3 l l.2, ?_, by rw [h5]; simp, by simpa using hςm⟩
        have h8 := h2 l hxc
        rw [hc0 l l.2, sub_zero, abs_of_pos (g3 l l.2)] at h8; exact h8
      · show ‖p j (re2c x) - _‖ < ε
        rw [h5, ← Complex.ofReal_sub, Complex.norm_real]; exact h2 j hxc
    refine ⟨h6, ?_⟩
    rw [hY]
    refine (congrArg Ψ ?_).trans (X.lft _ h3)
    rw [g1]
    congr 1
    funext j
    by_cases hj : j ∈ K
    · rw [tt_in K hj]
      show ((Real.log ‖p j (re2c x)‖ : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = _
      rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (g3 j hj)]; simp [tP, hj]
    · rw [tt_out K hj]
      show p j (re2c x) = _
      rw [h5]; simp [tP, hj]
  · have h1 : φ = fun s => mkU cs χ (Y (β s)) (Fg χ K (Gam M) u H (tt K (β s).1)) (hfr (β s)) := lift_unique cs hM hφ (hF.comp hβ) hφp 0 (by
      obtain ⟨a1, a2⟩ := hφ0; obtain ⟨-, b1, b2⟩ := hbase _ hβ0; rw [a2]; exact b2.symm)
    exact congrFun h1 1
  · obtain ⟨g1, -, -, -⟩ := q.2.1 l
    rw [hYP, ps_in cs χ K l.2, tt_in K l.2, Real.sqrt_eq_rpow, Real.rpow_def_of_pos g1, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · intro K' hK' q q' h1 h2
    have e1 : ∀ k ∈ K', tt K q'.1 k = tt K q.1 k + 2 * Real.pi * Complex.I := fun k hk => by
      rw [tt_in K (hK' hk), tt_in K (hK' hk), h1 ⟨k, hK' hk⟩, h2]
      simp only [Tw, if_pos (hK' hk), if_pos hk]; push_cast; ring
    have e2 : ∀ k ∈ K, k ∉ K' → tt K q'.1 k = tt K q.1 k := fun k hk hk' => by
      rw [tt_in K hk, tt_in K hk, h1 ⟨k, hk⟩, h2]
      simp only [Tw, if_pos hk, if_neg hk', add_zero]
    have hx1 : ∀ k ∈ K, q'.1.1 k = q.1.1 k := fun k hk => by rw [h2]; simp only [Tw, if_pos hk]
    have hps : ps χ K (Gam M) (tt K q'.1) = Ph χ K (Gam M) u H (rf M K' (vc cs (Y q).1)) := funext fun j => by
      rw [ph_rf cs χ K N hK' (X.gd _ (hYU q)), hYP]
      by_cases hj : j ∈ K
      · rw [ps_in cs χ K hj, ps_in cs χ K hj]
        by_cases hj' : j ∈ K'
        · rw [if_pos hj', e1 j hj', show (1 / 2 : ℂ) * (tt K q.1 j + 2 * Real.pi * Complex.I) = 1 / 2 * tt K q.1 j + Real.pi * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
        · rw [if_neg hj', e2 j hj hj']
      · rw [if_neg fun h => hj (hK' h), ps_out cs χ K hj, ps_out cs χ K hj, tt_out K hj, tt_out K hj, h2]
        simp only [Tw, if_neg hj]
        have h3 : ∀ k ∈ Kc χ K, ((Gam M k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (tt K q'.1 k) * tt K q'.1 k) = ((Gam M k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (tt K q.1 k) * tt K q.1 k) + if k ∈ K' then Complex.I * ((Gam M j k : ℂ) * q.1.1 k) else 0 := fun k hk => by
          rw [tt_exp K q'.2 hk, tt_exp K q.2 hk, hx1 k hk, gam_symm k j]
          by_cases hk' : k ∈ K'
          · rw [e1 k hk', if_pos hk']
            have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
            push_cast; field_simp
          · rw [e2 k hk hk', if_neg hk', add_zero]
        rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 (show K' ⊆ Kc χ K from hK'), Finset.mul_sum]
        ring
    have hrU : rf M K' (vc cs (Y q).1) ∈ U := rf_ind cs χ K (P := fun z => z ∈ U) (fun k hk z hz => X.ref k hk z hz) hK' _ (hYU q)
    have hYq : vc cs (Y q').1 = rf M K' (vc cs (Y q).1) := by rw [hY, hps, X.lft _ hrU]
    have hprod : ∀ o : List B, o.Nodup → o.toFinset = K' → ∀ z, wC cs (o.map cs.simple).prod z = rf M K' z := fun o ho hoK z => by
      rw [rf_list cs χ K ho (fun k hk => hK' (by rw [← hoK]; exact List.mem_toFinset.2 hk)), hoK]
    have hg : ∀ o : List B, o.Nodup → o.toFinset = K' → Y q' = (o.map cs.simple).prod • Y q := fun o ho hoK => (vc_open cs).injective (by
      show vc cs (Y q').1 = vc cs ((o.map cs.simple).prod • Y q).1
      rw [hYq, ← hprod o ho hoK, wC_vc]; rfl)
    refine ⟨hg, ?_⟩
    have ho : K'.toList.toFinset = K' := Finset.toList_toFinset K'
    set g := (K'.toList.map cs.simple).prod with hgdef
    have hYg := hg _ K'.nodup_toList ho
    have hge : (fun z => Fg χ K (Gam M) u H (tt K q'.1) (wC cs g z)) =ᶠ[𝓝 (vc cs (Y q).1)] fun z => Tw M K K' (Fg χ K (Gam M) u H (tt K q.1) z) := by
      filter_upwards [(isOpen_Gd cs χ K N).mem_nhds (X.gd _ (hYU q))] with z hz
      funext j
      rw [hprod _ K'.nodup_toList ho, fg_turn cs χ K N hK' e1 e2 hz]
      unfold Tw
      by_cases hj : j ∈ K
      · simp only [if_pos hj, add_zero]
      · simp only [if_neg hj]; congr 2
        exact Finset.sum_congr rfl fun k _ => by rw [gam_symm k j]
    have hback : g⁻¹ • Y q' = Y q := by rw [hYg, inv_smul_smul]
    have hfr2 : IsFr cs χ (fun z => Fg χ K (Gam M) u H (tt K q'.1) (wC cs g z)) (Y q) := by
      have := isFr_act cs g⁻¹ (hfr q')
      rw [inv_inv, hback] at this; exact this
    refine ⟨Y q, Fg χ K (Gam M) u H (tt K q.1), hfr q, isFr_congr cs hge hfr2, rfl, (FLISO1.cl_eq cs).2 ⟨g, ?_⟩⟩
    rw [smul_mk]
    refine (mkU_eq cs).2 ⟨hYg.symm, ?_⟩
    have t1 : Tendsto (fun z => wC cs g⁻¹ z) (𝓝 (vc cs (g • Y q).1)) (𝓝 (vc cs (Y q).1)) := by
      have h3 : wC cs g⁻¹ (vc cs (g • Y q).1) = vc cs (Y q).1 := by
        show wC cs g⁻¹ (vc cs (g • (Y q).1)) = _
        rw [← wC_vc, wC_inv]
      rw [← h3]; exact (LinearMap.continuous_of_finiteDimensional (wC cs g⁻¹ : (B → ℂ) →ₗ[ℂ] (B → ℂ))).tendsto _
    filter_upwards [t1.eventually hge] with z hz
    rw [← hz, wC_inv']
end Pf

theorem face_K {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    {p : B → (B → ℂ) → ℂ} (hp : IsP cs χ ω p) (K : Finset B) (hC : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → M k l = 2) (x₀ : B → ℝ) (hx0 : x₀ ∈ cCh M) (hxK : ∀ j, prR M (simpleRoot j) x₀ = 0 ↔ j ∈ K) :
    ∃ c : B → ℝ, (∀ j, p j (re2c x₀) = (c j : ℂ)) ∧ (∀ j, j ∉ K → 0 < c j) ∧ (∀ l ∈ K, c l = 0) ∧
    ∃ N r₀ U, Face1 cs χ K p x₀ c N r₀ U ∧ ∀ ςm, 0 < ςm → ∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ Y F, Face2 cs χ K p x₀ c N U ςm ε Y F ∧ Face3 cs χ K c ςm ε Y F := by
  haveI : CK M K := ⟨hC⟩
  have hx : x₀ ∈ FLFACE.Face χ K := ⟨hx0, hxK⟩
  have E := ES.of cs χ hM hω hp.1
  obtain ⟨u, H, N⟩ := nf_ex cs χ K hM hω E (isP_td cs χ hp)
  obtain ⟨U, r, Ψ, X⟩ := box cs χ K N hM hω hp.1 E hx (S := Set.univ) Filter.univ_mem
  refine ⟨PP p x₀, fun j => edge_real cs χ hM hω hp.1 hx0 j, fun j hj => lt_of_le_of_ne (PP_sign cs χ hM hω hp.1 hx0 j).1 fun h => hj ((hxK j).1 ((PP_sign cs χ hM hω hp.1 hx0 j).2.1 h.symm)),
    fun l hl => (PP_sign cs χ hM hω hp.1 hx0 l).2.2 ((hxK l).2 hl), U, r, Ph χ K (Gam M) u H, face1 cs χ K N hM hω hp.1 E hx X, fun ςm hs => face23 cs χ K N hM hω hp.1 E hx X ςm hs⟩
theorem face_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    {p : B → (B → ℂ) → ℂ} (hp : IsP cs χ ω p) : FaceAll cs χ p := fun K _ hC x₀ hx0 hxK => face_K cs χ hM hω hp K hC x₀ hx0 hxK
end FLFACE4
end

section
set_option linter.all false
open Topology Filter Set
namespace FLGLUE

/-- the half disc `Re λ ≥ 0`, `0 < |λ| < a` -/
def HD (a : ℝ) : Set ℂ := {l | 0 ≤ l.re ∧ 0 < ‖l‖ ∧ ‖l‖ < a}

theorem hd_conn (a : ℝ) : IsPreconnected (HD a) := by
  have h : HD a = (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 a ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    ext l; constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(‖l‖, Complex.arg l), ⟨⟨h2, h3⟩, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h1)⟩, Complex.norm_mul_exp_arg_mul_I l⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have h4 : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
      refine ⟨?_, by simp only [h4]; exact h1, by simp only [h4]; exact h2⟩
      show 0 ≤ ((r : ℂ) * Complex.exp (θ * Complex.I)).re
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg h1.le (Real.cos_nonneg_of_mem_Icc h3)
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_Icc).image _ (by fun_prop)

theorem hd_I {a s : ℝ} (h : 0 < s) (h' : s < a) : (s : ℂ) * Complex.I ∈ HD a := by
  refine ⟨by simp, ?_, ?_⟩ <;> rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h] <;> assumption

/-- the positive orthant -/
def Pos (B : Type) : Set (B → ℝ) := {v | ∀ j, 0 < v j}

variable {B E Y : Type} [Fintype B] [TopologicalSpace E] [T2Space E] [TopologicalSpace Y] {val : E → Y} (hv : IsLocalHomeomorph val) (Q : (B → ℝ) → ℂ → Y) (R : (B → ℝ) → ℝ → E → Prop)

/-- a local map near `v₀` -/
def Loc (val : E → Y) (Q : (B → ℝ) → ℂ → Y) (R : (B → ℝ) → ℝ → E → Prop) (V : Set (B → ℝ)) (a : ℝ) (G : (B → ℝ) × ℂ → E) : Prop :=
  ContinuousOn G {q | q.1 ∈ V ∧ q.1 ∈ Pos B ∧ q.2 ∈ HD a} ∧ ∀ v ∈ V, v ∈ Pos B → (∀ l ∈ HD a, val (G (v, l)) = Q v l) ∧ ∀ s : ℝ, 0 < s → s < a → R v s (G (v, s * Complex.I))

include hv in
theorem glue [Nonempty E] (hR : ∀ v ∈ Pos B, ∀ s m m', R v s m → R v s m' → m = m') (h : ∀ v ∈ Pos B, ∃ V ∈ 𝓝 v, ∃ a, 0 < a ∧ a < 1 ∧ ∃ G, Loc val Q R V a G) :
    ∃ (a : (B → ℝ) → ℝ) (G : (B → ℝ) × ℂ → E), ContinuousOn a (Pos B) ∧ (∀ v ∈ Pos B, 0 < a v ∧ a v < 1) ∧ ContinuousOn G {q | q.1 ∈ Pos B ∧ q.2 ∈ HD (a q.1)} ∧
      ∀ v ∈ Pos B, (∀ l ∈ HD (a v), val (G (v, l)) = Q v l) ∧ ∀ s : ℝ, 0 < s → s < a v → R v s (G (v, s * Complex.I)) := by
  classical
  let T : Pos B → Set ℝ := fun v => {a | 0 < a ∧ a < 1 ∧ ∃ V ∈ 𝓝 v.1, ∃ G, Loc val Q R V a G}
  have hmono : ∀ {V : Set (B → ℝ)} {a a' : ℝ} {G : (B → ℝ) × ℂ → E}, a' ≤ a → Loc val Q R V a G → Loc val Q R V a' G := fun {V a a' G} haa hL =>
    have hs : HD a' ⊆ HD a := fun l hl => ⟨hl.1, hl.2.1, hl.2.2.trans_le haa⟩
    ⟨hL.1.mono fun q hq => ⟨hq.1, hq.2.1, hs hq.2.2⟩, fun v hv' hv'' => ⟨fun l hl => (hL.2 v hv' hv'').1 l (hs hl), fun s h1 h2 => (hL.2 v hv' hv'').2 s h1 (h2.trans_le haa)⟩⟩
  have hT : ∀ v, Convex ℝ (T v) := fun v => by
    refine Set.OrdConnected.convex ⟨fun x hx y hy z hz => ?_⟩
    obtain ⟨V, hV, G, hG⟩ := hy.2.2
    exact ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2.1, V, hV, G, hmono hz.2 hG⟩
  obtain ⟨a, ha⟩ := exists_continuous_forall_mem_convex_of_local_const hT fun v => by
    obtain ⟨V, hV, a, h1, h2, G, hG⟩ := h v.1 v.2
    exact ⟨a, (continuous_subtype_val.continuousAt.eventually (eventually_mem_nhds_iff.2 hV)).mono fun y hy => ⟨h1, h2, V, hy, G, hG⟩⟩
  choose V hV G hG using fun v => (ha v).2.2
  -- two local maps agree
  have key : ∀ {v : B → ℝ} (hvp : v ∈ Pos B) {V V' : Set (B → ℝ)} {c c' : ℝ} {G G' : (B → ℝ) × ℂ → E}, Loc val Q R V c G → Loc val Q R V' c' G' → v ∈ V → v ∈ V' → ∀ l ∈ HD c, l ∈ HD c' → G (v, l) = G' (v, l) :=
    fun {v} hvp {V V' c c' G G'} hL hL' h1 h2 l hl hl' => by
      have hL1 := hmono (min_le_left c c') hL
      have hL2 := hmono (min_le_right c c') hL'
      have hm : 0 < min c c' := lt_min (hl.2.1.trans hl.2.2) (hl'.2.1.trans hl'.2.2)
      have hI := hd_I (half_pos hm) (half_lt_self hm)
      have hsec : ∀ {G : (B → ℝ) × ℂ → E} {V : Set (B → ℝ)}, v ∈ V → ContinuousOn G {q | q.1 ∈ V ∧ q.1 ∈ Pos B ∧ q.2 ∈ HD (min c c')} → ContinuousOn (fun l => G (v, l)) (HD (min c c')) := fun hvV hc =>
        hc.comp (Continuous.prodMk_right v).continuousOn fun l hl => ⟨hvV, hvp, hl⟩
      exact (T2Space.isSeparatedMap val).eqOn_of_comp_eqOn hv.isLocallyInjective (hd_conn _) (hsec h1 hL1.1) (hsec h2 hL2.1)
        (fun l hl => ((hL1.2 v h1 hvp).1 l hl).trans ((hL2.2 v h2 hvp).1 l hl).symm) hI
        (hR v hvp _ _ _ ((hL1.2 v h1 hvp).2 _ (half_pos hm) (half_lt_self hm)) ((hL2.2 v h2 hvp).2 _ (half_pos hm) (half_lt_self hm))) ⟨hl.1, hl.2.1, lt_min hl.2.2 hl'.2.2⟩
  let a' : (B → ℝ) → ℝ := fun v => if h : v ∈ Pos B then a ⟨v, h⟩ else 0
  let G' : (B → ℝ) × ℂ → E := fun q => if h : q.1 ∈ Pos B then G ⟨q.1, h⟩ q else Classical.arbitrary E
  have ea : ∀ v (h : v ∈ Pos B), a' v = a ⟨v, h⟩ := fun v h => dif_pos h
  have eG : ∀ v (h : v ∈ Pos B) l, G' (v, l) = G ⟨v, h⟩ (v, l) := fun v h l => dif_pos h
  have hac : ContinuousOn a' (Pos B) := by
    rw [continuousOn_iff_continuous_restrict]
    exact a.continuous.congr fun v => (ea v.1 v.2).symm
  refine ⟨a', G', hac, fun v hvp => by rw [ea v hvp]; exact ⟨(ha _).1, (ha _).2.1⟩, ?_, fun v hvp => ⟨fun l hl => ?_, fun s h1 h2 => ?_⟩⟩
  · rintro ⟨v, l⟩ ⟨hvp, hl⟩
    have hvp' : v ∈ Pos B := hvp
    have hl' : l ∈ HD (a ⟨v, hvp⟩) := by rw [← ea v hvp]; exact hl
    have hc := (hG ⟨v, hvp⟩).1 (v, l) ⟨mem_of_mem_nhds (hV ⟨v, hvp⟩), hvp, hl'⟩
    have hn : ∀ᶠ q : (B → ℝ) × ℂ in 𝓝 (v, l), q.1 ∈ V ⟨v, hvp⟩ ∧ ‖q.2‖ < a ⟨v, hvp⟩ :=
      (continuousAt_fst.eventually (show ∀ᶠ y in 𝓝 v, y ∈ V ⟨v, hvp⟩ from hV ⟨v, hvp⟩)).and (continuousAt_snd.norm.eventually_lt continuousAt_const hl'.2.2)
    have h3 : ContinuousWithinAt (G ⟨v, hvp⟩) {q | q.1 ∈ Pos B ∧ q.2 ∈ HD (a' q.1)} (v, l) := by
      refine hc.mono_of_mem_nhdsWithin ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with q h4 h5
      exact ⟨h4.1, h5.1, h5.2.1, h5.2.2.1, h4.2⟩
    refine h3.congr_of_eventuallyEq ?_ (eG v hvp l)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with q h4 h5
    obtain ⟨v', l'⟩ := q
    have h6 : v' ∈ Pos B := h5.1
    rw [eG v' h6]
    exact key h6 (hG _) (hG _) (mem_of_mem_nhds (hV ⟨v', h6⟩)) h4.1 l' (by have := h5.2; rw [← ea v' h6]; exact this) ⟨h5.2.1, h5.2.2.1, h4.2⟩
  · rw [eG v hvp]; exact ((hG ⟨v, hvp⟩).2 v (mem_of_mem_nhds (hV ⟨v, hvp⟩)) hvp).1 l (by rw [← ea v hvp]; exact hl)
  · rw [eG v hvp]; exact ((hG ⟨v, hvp⟩).2 v (mem_of_mem_nhds (hV ⟨v, hvp⟩)) hvp).2 s h1 (by rw [← ea v hvp]; exact h2)
end FLGLUE
end

section
set_option linter.all false
open Topology Filter
namespace FLFP
open FLISO1P (isFr_of_inv isFr_lin kp mvR vc_mvR mvR_cont mvR_zero mvR_add mvR_smul hom_loc scF isFr_sc)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1

section U
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {A : Type} [Fintype A]

/-! ### the scaling -/

/-- a map of `Ũ_A` given on the pairs -/
noncomputable def mapU {t : Reg cs → Reg cs} {Φ : ((B → ℂ) → A → ℂ) → (B → ℂ) → A → ℂ} (h1 : ∀ e f, IsFr cs χ f e → IsFr cs χ (Φ f) (t e))
    (h2 : ∀ e f f', IsFr cs χ f e → f =ᶠ[𝓝 (vc cs e.1)] f' → Φ f =ᶠ[𝓝 (vc cs (t e).1)] Φ f') : UT cs χ A → UT cs χ A :=
  Quotient.lift (fun q : FrPre cs χ A => mkU cs χ (t q.1.1) (Φ q.1.2) (h1 _ _ q.2)) fun q q' h => by
    obtain ⟨⟨e, f⟩, hf⟩ := q
    obtain ⟨⟨e', f'⟩, hf'⟩ := q'
    obtain ⟨h3, h4⟩ := h
    have h1' : e = e' := h3
    subst h1'
    exact (mkU_eq cs).2 ⟨rfl, h2 _ _ _ hf h4⟩

/-- `(e^t e, f)`, with `f` continued -/
noncomputable def scU (hM : IsIrreducible M) (t : ℂ) : UT cs χ A → UT cs χ A :=
  mapU cs (t := mvR cs t) (Φ := scF cs χ t) (fun e f h => isFr_sc cs hM t h) fun e f f' _ h => by
    have hz : Complex.exp (-t) • vc cs (mvR cs t e).1 = vc cs e.1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
    have t1 : Tendsto (fun z : B → ℂ => Complex.exp (-t) • z) (𝓝 (vc cs (mvR cs t e).1)) (𝓝 (vc cs e.1)) := by rw [← hz]; exact (continuous_const_smul _).tendsto _
    filter_upwards [t1.eventually h] with z hz
    funext a; simp only [scF, hz]

theorem pt_sc (hM : IsIrreducible M) (t : ℂ) (m : UT cs χ A) : UT.pt cs χ (scU cs hM t m) = mvR cs t (UT.pt cs χ m) := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem val_sc (hM : IsIrreducible M) (t : ℂ) (m : UT cs χ A) : UT.val cs χ (scU cs hM t m) = Complex.exp (kp cs χ * t) • UT.val cs χ m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  have hz : Complex.exp (-t) • vc cs (mvR cs t e).1 = vc cs e.1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
  funext a
  show Complex.exp (kp cs χ * t) * f (Complex.exp (-t) • vc cs (mvR cs t e).1) a = _
  rw [hz]; rfl
theorem pt_matU (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (m : UT cs χ A) : UT.pt cs χ (matU cs hM L m) = UT.pt cs χ m := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl
theorem val_matU (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) (m : UT cs χ A) : UT.val cs χ (matU cs hM L m) = L (UT.val cs χ m) := by obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m; rfl

theorem matU_cont (hM : IsIrreducible M) (L : (A → ℂ) ≃L[ℂ] (A → ℂ)) : Continuous (matU cs (χ := χ) hM L) := by
  refine cont_iff cs (by simp only [pt_matU]; exact pt_cont cs) fun m => ?_
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine ⟨fun z => L (f z), ?_⟩
  filter_upwards [val_near cs hM h] with m ⟨_, h', hm⟩
  exact ⟨by rw [pt_matU]; exact isFr_lin cs hM L h', (congrArg (matU cs hM L) hm).trans ((mkU_eq cs).2 ⟨(pt_matU cs hM L m).symm, .rfl⟩)⟩

theorem sc_cont (hM : IsIrreducible M) : Continuous fun q : ℂ × UT cs χ A => scU cs hM q.1 q.2 := by
  refine cont_iff cs (by simp only [pt_sc]; exact (mvR_cont cs).comp (continuous_fst.prodMk ((pt_cont cs).comp continuous_snd))) ?_
  rintro ⟨t₀, m⟩
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine ⟨scF cs χ t₀ f, ?_⟩
  -- `f` is homogeneous near `e`
  have h1 : ∀ᶠ q : ℂ × (B → ℂ) in 𝓝 (0, vc cs e.1), ∀ a, f (Complex.exp q.1 • q.2) a = Complex.exp (kp cs χ * q.1) * f q.2 a := eventually_all.2 fun a => hom_loc cs (h.1 a)
  have t1 : Tendsto (fun q : ℂ × UT cs χ A => ((q.1 - t₀, vc cs (UT.pt cs χ q.2).1) : ℂ × (B → ℂ))) (𝓝 (t₀, mkU cs χ e f h)) (𝓝 (0, vc cs e.1)) := by
    have : Continuous fun q : ℂ × UT cs χ A => ((q.1 - t₀, vc cs (UT.pt cs χ q.2).1) : ℂ × (B → ℂ)) := (continuous_fst.sub continuous_const).prodMk ((CLRFUNIQ.vc_cont cs).comp ((pt_cont cs).comp continuous_snd))
    have h2 : Tendsto _ _ (𝓝 ((t₀ - t₀, vc cs e.1) : ℂ × (B → ℂ))) := this.tendsto (t₀, mkU cs χ e f h)
    rwa [sub_self] at h2
  filter_upwards [t1.eventually h1.eventually_nhds, continuous_snd.continuousAt.eventually (val_near cs hM h)] with ⟨t, m⟩ h2 ⟨_, h3, h4⟩
  -- the two frames agree near the point `e^t e'`
  have h5 : scF cs χ t f =ᶠ[𝓝 (vc cs (mvR cs t (UT.pt cs χ m)).1)] scF cs χ t₀ f := by
    have hz : Complex.exp (-t) • vc cs (mvR cs t (UT.pt cs χ m)).1 = vc cs (UT.pt cs χ m).1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
    have t2 : Tendsto (fun y : B → ℂ => ((t - t₀, Complex.exp (-t) • y) : ℂ × (B → ℂ))) (𝓝 (vc cs (mvR cs t (UT.pt cs χ m)).1)) (𝓝 (t - t₀, vc cs (UT.pt cs χ m).1)) := by
      rw [← hz]; exact (Continuous.prodMk continuous_const (continuous_const_smul _)).tendsto _
    filter_upwards [t2.eventually h2] with y hy
    funext a
    have h6 := hy a
    simp only [smul_smul, ← Complex.exp_add] at h6
    simp only [scF]
    rw [show -t₀ = t - t₀ + -t by ring, h6, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have h4' : m = mkU cs χ (UT.pt cs χ m) f h3 := h4
  have h7 : scU cs hM t m = mkU cs χ (mvR cs t (UT.pt cs χ m)) (scF cs χ t f) (isFr_sc cs hM t h3) := congrArg (scU cs hM t) h4'
  have h8 := isFr_congr cs h5 (isFr_sc cs hM t h3)
  exact ⟨by show IsFr cs χ (scF cs χ t₀ f) (UT.pt cs χ (scU cs hM t m)); rw [pt_sc]; exact h8, h7.trans ((mkU_eq cs).2 ⟨(pt_sc cs hM t m).symm, h5⟩)⟩

end U
end FLFP
end

section
set_option linter.all false
open Topology Filter
namespace FLEND4
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1 FLFACE4
open CLORTH (PP)
open FLGLUE (HD Pos)

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the frame `p^O`: `p_i` for `i ∈ I_0` (colour `true`) and `i p_k` for `k ∈ I_1` -/
noncomputable def pO {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) : B → (B → ℂ) → ℂ := fun j z => (if χ.colour j = true then 1 else Complex.I) * p j z

/-- the point `(v_0, λ v_1)` -/
def vl {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : B → ℝ) (l : ℂ) : B → ℂ := fun j => if χ.colour j = true then (v j : ℂ) else l * v j

/-- `x = x(v, s)` -/
def IsX (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (s : ℝ) (x : B → ℝ) : Prop := x ∈ oCh M ∧ ∀ j, p j (re2c x) = if χ.colour j = true then (v j : ℂ) else ((s * v j : ℝ) : ℂ)

/-- `m = (x, p^O)` -/
def IsPtO (p : B → (B → ℂ) → ℂ) (x : B → ℝ) (m : UT cs χ B) : Prop := ∃ e : Reg cs, vc cs e.1 = re2c x ∧ IsPt cs χ (pO χ p) e m

/-- **Lemma VI.24**, with the points `x(v, s)` -/
def EndsAll (p : B → (B → ℂ) → ℂ) : Prop :=
  ∃ X : (B → ℝ) → ℝ → B → ℝ, (∀ v ∈ Pos B, ∀ s, 0 < s → ∀ x, IsX cs χ p v s x ↔ x = X v s) ∧ ContinuousOn (fun q : (B → ℝ) × ℝ => X q.1 q.2) {q | q.1 ∈ Pos B ∧ 0 < q.2} ∧
  ∃ (a b : (B → ℝ) → ℝ) (E₀ Ei : (B → ℝ) × ℂ → UT cs χ B),
    ContinuousOn a (Pos B) ∧ (∀ v ∈ Pos B, 0 < a v ∧ a v < 1) ∧ ContinuousOn b (Pos B) ∧ (∀ v ∈ Pos B, 1 < b v) ∧
    ContinuousOn E₀ {q | q.1 ∈ Pos B ∧ 0 ≤ q.2.re ∧ 0 < ‖q.2‖ ∧ ‖q.2‖ < a q.1} ∧
    ContinuousOn Ei {q | q.1 ∈ Pos B ∧ 0 ≤ q.2.re ∧ b q.1 < ‖q.2‖} ∧
    (∀ v ∈ Pos B, ∀ l : ℂ, 0 ≤ l.re → 0 < ‖l‖ → ‖l‖ < a v → UT.val cs χ (E₀ (v, l)) = vl χ v l) ∧
    (∀ v ∈ Pos B, ∀ l : ℂ, 0 ≤ l.re → b v < ‖l‖ → UT.val cs χ (Ei (v, l)) = vl χ v l) ∧
    (∀ v ∈ Pos B, ∀ s : ℝ, 0 < s → s < a v → IsPtO cs χ p (X v s) (E₀ (v, s * Complex.I))) ∧
    ∀ v ∈ Pos B, ∀ s : ℝ, b v < s → IsPtO cs χ p (X v s) (Ei (v, s * Complex.I))
end St

section Pf
open FLFACE FLFP
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open FLISO1P (isFr_of_inv isFr_lin kp mvR vc_mvR mvR_cont mvR_zero mvR_add mvR_smul hom_loc scF isFr_sc)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ}

/-- `r v_k e^{iς}` at the nodes of `K`, `v_j` at the others -/
noncomputable def zz (K : Finset B) (q : (B → ℝ) × ℝ × ℝ) : B → ℂ := fun j => if j ∈ K then ((q.2.1 * q.1 j : ℝ) : ℂ) * Complex.exp (Complex.I * q.2.2) else (q.1 j : ℂ)

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsP cs χ ω p)
include hM hω hp

theorem ut_ne : Nonempty (UT cs χ B) := by
  obtain ⟨x, hx, h⟩ := PP_onto cs χ hM hω hp.1 (y := fun _ => 1) fun _ => zero_le_one
  have hxo : x ∈ oCh M := (PP_open cs χ hM hω hp.1 hx).2 fun j => by rw [h]; exact one_pos
  obtain ⟨e, he⟩ := CLRFUNIQ.reg_of cs (z := re2c x) fun b hb => ne_of_apply_ne Complex.re (by rw [Complex.zero_re]; exact (re_pos cs hb (re2c_tube.2 hxo)).ne')
  exact ⟨mkU cs χ e _ (isFr_p cs χ hM hω hp.1 (by rw [he]; exact re2c_tube.2 hxo))⟩

/-- the local lift at a face -/
theorem loc (K : Finset B) (hC : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → M k l = 2) {v₀ : B → ℝ} (hv : v₀ ∈ Pos B) : ∃ V ∈ 𝓝 v₀, ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ G : (B → ℝ) × ℝ × ℝ → UT cs χ B,
    ContinuousOn G {q | q.1 ∈ V ∧ q.1 ∈ Pos B ∧ (0 < q.2.1 ∧ q.2.1 < a) ∧ |q.2.2| ≤ Real.pi} ∧
    ∀ q : (B → ℝ) × ℝ × ℝ, q.1 ∈ V → q.1 ∈ Pos B → 0 < q.2.1 → q.2.1 < a → |q.2.2| ≤ Real.pi → UT.val cs χ (G q) = zz K q ∧
      (q.2.2 = 0 → ∃ x ∈ oCh M, (∀ j, p j (re2c x) = zz K q j) ∧ ∃ e, vc cs e.1 = re2c x ∧ IsPt cs χ p e (G q)) := by
  classical
  haveI : CK M K := ⟨hC⟩
  haveI := ut_ne cs χ hM hω hp
  obtain ⟨x₀, hx, hPx⟩ := face_ex cs χ K hM hω hp.1 hv
  obtain ⟨c, hc, -, -, N, r₀, U, -, h2⟩ := face_K cs χ hM hω hp K hC x₀ hx.1 hx.2
  have hcP : ∀ j, c j = if j ∈ K then 0 else v₀ j := fun j => by
    have h3 := hc j
    rw [edge_real cs χ hM hω hp.1 hx.1 j, hPx] at h3
    exact (Complex.ofReal_injective h3).symm
  obtain ⟨ε, hε, h3⟩ := h2 (2 * Real.pi) (by positivity)
  obtain ⟨Y, F, ⟨f1, f2, f3, f4, f5, f6, f7, -⟩, -⟩ := h3 ε hε le_rfl
  let C : ℝ := 1 + ∑ j, v₀ j
  have hC1 : ∀ j, v₀ j + 1 ≤ C := fun j => by
    have := Finset.single_le_sum (f := v₀) (fun j _ => (hv j).le) (Finset.mem_univ j)
    simp only [C]; linarith
  have hC0 : 0 < C := by have : 0 ≤ ∑ j, v₀ j := Finset.sum_nonneg fun j _ => (hv j).le
                         simp only [C]; linarith
  let V : Set (B → ℝ) := {v | ∀ j, |v j - v₀ j| < min ε 1}
  have hV : V ∈ 𝓝 v₀ := by
    have : ∀ᶠ v in 𝓝 v₀, ∀ j, |v j - v₀ j| < min ε 1 := eventually_all.2 fun j => by
      have h4 : ∀ᶠ v : B → ℝ in 𝓝 v₀, v j ∈ Metric.ball (v₀ j) (min ε 1) := (continuous_apply j).continuousAt.eventually (Metric.ball_mem_nhds (v₀ j) (lt_min hε one_pos))
      exact h4.mono fun v hv => hv
    exact this
  have hmem : ∀ q : (B → ℝ) × ℝ × ℝ, q.1 ∈ V → q.1 ∈ Pos B → 0 < q.2.1 → q.2.1 < min (1 / 2) (ε / C) → |q.2.2| ≤ Real.pi → (zz K q, fun _ => q.2.2) ∈ Zs K c (2 * Real.pi) ε := fun q h1 h2 h3 h4 h5 => by
    refine ⟨fun l => ?_, fun j hj => ?_⟩
    · have h6 : ‖zz K q l‖ = q.2.1 * q.1 l := by
        show ‖ite _ _ _‖ = _
        rw [if_pos l.2, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos h3 (h2 l))]
      refine ⟨by show 0 < ‖zz K q l‖; rw [h6]; exact mul_pos h3 (h2 l), ?_, ?_, h5.trans_lt (by linarith [Real.pi_pos])⟩
      · show ‖zz K q l‖ < ε
        rw [h6]
        have h7 : q.1 l < C := by have := (abs_lt.1 (h1 l)).2; linarith [hC1 l, min_le_right ε 1]
        calc q.2.1 * q.1 l ≤ q.2.1 * C := mul_le_mul_of_nonneg_left h7.le h3.le
          _ < ε / C * C := mul_lt_mul_of_pos_right (h4.trans_le (min_le_right _ _)) hC0
          _ = ε := div_mul_cancel₀ _ hC0.ne'
      · show zz K q l = ((‖zz K q l‖ : ℝ) : ℂ) * _
        rw [h6]; show ite _ _ _ = _; rw [if_pos l.2]
    · show ‖zz K q j - _‖ < ε
      rw [hcP, if_neg hj]; show ‖ite _ _ _ - _‖ < ε
      rw [if_neg hj, ← Complex.ofReal_sub, Complex.norm_real]
      exact (h1 j).trans_le (min_le_left _ _)
  let G : (B → ℝ) × ℝ × ℝ → UT cs χ B := fun q => if h : (zz K q, fun _ => q.2.2) ∈ Zs K c (2 * Real.pi) ε then F ⟨_, h⟩ else Classical.arbitrary _
  have hGe : ∀ q, ∀ h : (zz K q, fun _ => q.2.2) ∈ Zs K c (2 * Real.pi) ε, G q = F ⟨_, h⟩ := fun q h => dif_pos h
  refine ⟨V, hV, min (1 / 2) (ε / C), lt_min (by norm_num) (div_pos hε hC0), (min_le_left _ _).trans_lt (by norm_num), G, ?_, fun q h1 h2 h3 h4 h5 => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun q : {q : (B → ℝ) × ℝ × ℝ | q.1 ∈ V ∧ q.1 ∈ Pos B ∧ (0 < q.2.1 ∧ q.2.1 < min (1 / 2) (ε / C)) ∧ |q.2.2| ≤ Real.pi} =>
        F ⟨(zz K q.1, fun _ => q.1.2.2), hmem q.1 q.2.1 q.2.2.1 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2⟩ := by
      refine f4.comp (Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun j => ?_) (by fun_prop)) _)
      by_cases hj : j ∈ K
      · simp only [zz, if_pos hj]; fun_prop
      · simp only [zz, if_neg hj]; fun_prop
    refine h1.congr fun q => ?_
    show _ = G q.1
    exact (hGe q.1 (hmem q.1 q.2.1 q.2.2.1 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2)).symm
  · have h6 := hmem q h1 h2 h3 h4 h5
    have h7 : G q = F ⟨_, h6⟩ := dif_pos h6
    rw [h7]
    refine ⟨f7 _, fun h0 => ?_⟩
    obtain ⟨⟨x, hx1, hx2⟩, h8⟩ := f6 ⟨_, h6⟩ ⟨funext fun _ => h0, fun j => by
      show (zz K q j).im = 0
      unfold zz; rw [h0]; split_ifs <;> simp⟩
    refine ⟨x, hx1, fun j => ?_, _, hx2, h8⟩
    obtain ⟨a1, a2⟩ := h8
    have h9 := f7 ⟨_, h6⟩
    rw [a2] at h9
    have h10 := congrFun h9 j
    rw [← hx2]; exact h10

omit hM hω hp in
theorem hd_slit {a : ℝ} {l : ℂ} (h : l ∈ HD a) : l ∈ Complex.slitPlane := by
  rcases h.1.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · refine Or.inr fun h2 => ?_
    have : l = 0 := Complex.ext h1.symm h2
    have h3 := h.2.1
    rw [this, norm_zero] at h3; exact lt_irrefl _ h3

omit hM hω hp in
theorem hd_arg {a : ℝ} {l : ℂ} (h : l ∈ HD a) : |Complex.arg l| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 h.1

/-- the diagonal matrix that maps `p` to `p^O` -/
noncomputable def Dg {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (B → ℂ) ≃L[ℂ] (B → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun j => ContinuousLinearEquiv.smulLeft (Units.mk0 (if χ.colour j = true then (1 : ℂ) else Complex.I) (by split_ifs; exacts [one_ne_zero, Complex.I_ne_zero]))

omit hM hω hp in
theorem Dg_apply (z : B → ℂ) (j : B) : Dg χ z j = (if χ.colour j = true then 1 else Complex.I) * z j := rfl

theorem pt_dg {e : Reg cs} {m : UT cs χ B} (h : IsPt cs χ p e m) : IsPt cs χ (pO χ p) e (matU cs hM (Dg χ) m) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨isFr_lin cs hM (Dg χ) h1, rfl⟩

/-- the points `x(v, s)` -/
theorem ex_X : ∃ X : (B → ℝ) → ℝ → B → ℝ, (∀ v ∈ Pos B, ∀ s, 0 < s → ∀ x, IsX cs χ p v s x ↔ x = X v s) ∧ ContinuousOn (fun q : (B → ℝ) × ℝ => X q.1 q.2) {q | q.1 ∈ Pos B ∧ 0 < q.2} := by
  classical
  let y : (B → ℝ) → ℝ → B → ℝ := fun v s j => if χ.colour j = true then v j else s * v j
  have hy : ∀ v ∈ Pos B, ∀ s, 0 < s → ∀ j, 0 < y v s j := fun v hv s hs j => by
    simp only [y]; split_ifs; exacts [hv j, mul_pos hs (hv j)]
  have h1 : ∀ q : (B → ℝ) × ℝ, ∃ x, q.1 ∈ Pos B → 0 < q.2 → x ∈ cCh M ∧ PP p x = y q.1 q.2 := fun q => by
    by_cases h : q.1 ∈ Pos B ∧ 0 < q.2
    · obtain ⟨x, hx⟩ := PP_onto cs χ hM hω hp.1 fun j => (hy q.1 h.1 q.2 h.2 j).le
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose X hX using h1
  refine ⟨fun v s => X (v, s), fun v hv s hs x => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hX (v, s) hv hs
    refine PP_inj cs χ hM hω hp.1 (fun j => (h.1 j).le) h1 ?_
    rw [h2]; funext j
    show (p j (re2c x)).re = _
    rw [h.2 j]; simp only [y]; split_ifs <;> exact Complex.ofReal_re _
  · rintro rfl
    obtain ⟨h1, h2⟩ := hX (v, s) hv hs
    refine ⟨(PP_open cs χ hM hω hp.1 h1).2 fun j => by rw [h2]; exact hy v hv s hs j, fun j => ?_⟩
    rw [edge_real cs χ hM hω hp.1 h1, h2]; simp only [y]; split_ifs <;> rfl
  · rintro q ⟨hq1, hq2⟩ V hV
    obtain ⟨h1, h2⟩ := hX q hq1 hq2
    obtain ⟨ε, hε, h3⟩ := PP_near' cs χ hM hω hp.1 h1 (U := V) hV
    have h4 : Continuous fun q : (B → ℝ) × ℝ => y q.1 q.2 := continuous_pi fun j => by
      by_cases hj : χ.colour j = true
      · simp only [y, if_pos hj]; fun_prop
      · simp only [y, if_neg hj]; fun_prop
    have h5 : ∀ᶠ q' in 𝓝 q, ∀ j, |y q'.1 q'.2 j - y q.1 q.2 j| < ε := eventually_all.2 fun j => ((continuous_apply j).comp h4).continuousAt.eventually (Metric.ball_mem_nhds _ hε)
    show ∀ᶠ q' in 𝓝[{q | q.1 ∈ Pos B ∧ 0 < q.2}] q, X (q'.1, q'.2) ∈ V
    filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin] with q' h6 h7
    obtain ⟨h8, h9⟩ := hX q' h7.1 h7.2
    exact h3 _ h8 fun j => by rw [h9, h2]; exact h6 j

omit hM hω hp in
theorem col_two {k l : B} (h : χ.colour k = χ.colour l) (hkl : k ≠ l) : M k l = 2 := F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hkl h

omit hM hω hp in
theorem exp_arg {l : ℂ} (hl : l ≠ 0) : ((‖l‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg l - Real.pi / 2 : ℝ) : ℂ)) = -Complex.I * l := by
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I l]
  rw [show Complex.I * ((Complex.arg l - Real.pi / 2 : ℝ) : ℂ) = Complex.arg l * Complex.I + -(Real.pi / 2 * Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring

/-- the local map at the small end -/
theorem loc_small {X : (B → ℝ) → ℝ → B → ℝ} (hX : ∀ v ∈ Pos B, ∀ s, 0 < s → ∀ x, IsX cs χ p v s x ↔ x = X v s) {v₀ : B → ℝ} (hv : v₀ ∈ Pos B) :
    ∃ V ∈ 𝓝 v₀, ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ G, FLGLUE.Loc (UT.val cs χ) (vl χ) (fun v s m => IsPtO cs χ p (X v s) m) V a G := by
  obtain ⟨V, hV, a, h0, h1, G, hG, h2⟩ := loc cs χ hM hω hp (Finset.univ.filter fun j => χ.colour j = false) (fun k hk l hl hkl => col_two cs χ (by rw [(Finset.mem_filter.1 hk).2, (Finset.mem_filter.1 hl).2]) hkl) hv
  have harg : ∀ {l : ℂ}, l ∈ HD a → |Complex.arg l - Real.pi / 2| ≤ Real.pi := fun hl => by
    have := abs_le.1 (hd_arg hl); rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  refine ⟨V, hV, a, h0, h1, fun q => matU cs hM (Dg χ) (G (q.1, ‖q.2‖, Complex.arg q.2 - Real.pi / 2)), (matU_cont cs hM (Dg χ)).comp_continuousOn (hG.comp ?_ fun q hq => ⟨hq.1, hq.2.1, hq.2.2.2, harg hq.2.2⟩), fun v hvV hvp => ⟨fun l hl => ?_, fun s hs hsa => ?_⟩⟩
  · refine continuousOn_fst.prodMk (continuousOn_snd.norm.prodMk (ContinuousOn.sub (fun q hq => ?_) continuousOn_const))
    exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (f := fun q : (B → ℝ) × ℂ => q.2) (Complex.continuousAt_arg (hd_slit hq.2.2)) continuousAt_snd)
  · rw [val_matU, (h2 (v, ‖l‖, Complex.arg l - Real.pi / 2) hvV hvp hl.2.1 hl.2.2 (harg hl)).1]
    funext j
    rw [Dg_apply]
    by_cases hj : χ.colour j = true
    · simp [zz, vl, hj]
    · have hl0 : l ≠ 0 := norm_pos_iff.1 hl.2.1
      have hj' : j ∈ Finset.univ.filter fun j => χ.colour j = false := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hj⟩
      simp only [zz, if_pos hj', vl, if_neg hj]
      rw [Complex.ofReal_mul, mul_right_comm, exp_arg hl0]
      linear_combination (-(l * (v j : ℂ))) * Complex.I_mul_I
  · have hn : ‖(s : ℂ) * Complex.I‖ = s := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have ha : Complex.arg ((s : ℂ) * Complex.I) = Real.pi / 2 := by rw [Complex.arg_real_mul _ hs, Complex.arg_I]
    show IsPtO cs χ p (X v s) (matU cs hM (Dg χ) (G (v, ‖(s : ℂ) * Complex.I‖, Complex.arg ((s : ℂ) * Complex.I) - Real.pi / 2)))
    rw [hn, ha, sub_self]
    obtain ⟨x, hx1, hx2, e, he, hm⟩ := (h2 (v, s, 0) hvV hvp hs hsa (by simp [Real.pi_pos.le])).2 rfl
    have hxX : x = X v s := (hX v hvp s hs x).1 ⟨hx1, fun j => by
      rw [hx2]
      by_cases hj : χ.colour j = true
      · simp [zz, hj]
      · simp [zz, hj]⟩
    rw [← hxX]
    exact ⟨e, he, pt_dg cs χ hM hω hp hm⟩

omit hM hω hp in
theorem tube_sc {z : B → ℂ} (hz : z ∈ tube M) {τ : ℝ} (h : 0 < τ) : (τ : ℂ) • z ∈ tube M := fun j => by
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos h (hz j)

/-- scaling a pair `(x', p^O)` -/
theorem pt_sc_real {e : Reg cs} {x : B → ℝ} (hx : x ∈ oCh M) (he : vc cs e.1 = re2c x) {m : UT cs χ B} (h : IsPt cs χ (pO χ p) e m) (t : ℝ) :
    Real.exp t • x ∈ oCh M ∧ (∀ j, p j (re2c (Real.exp t • x)) = Complex.exp (kp cs χ * t) * p j (re2c x)) ∧ IsPtO cs χ p (Real.exp t • x) (scU cs hM t m) := by
  obtain ⟨h1, rfl⟩ := h
  have hr : re2c (Real.exp t • x) = Complex.exp t • re2c x := by
    funext j; show ((Real.exp t * x j : ℝ) : ℂ) = Complex.exp t * (x j : ℂ); push_cast; rfl
  have hzt : re2c x ∈ tube M := re2c_tube.2 hx
  have ho : Real.exp t • x ∈ oCh M := re2c_tube.1 (by rw [hr, ← Complex.ofReal_exp]; exact tube_sc hzt (Real.exp_pos t))
  have hhom : ∀ z ∈ tube M, ∀ j, p j (Complex.exp t • z) = Complex.exp (kp cs χ * t) * p j z := fun z hz j =>
    CLRK2HOL.hom_tube (fun z hz => (hp.1.1 j).1 z hz) hz (by rw [← Complex.ofReal_exp]; exact tube_sc hz (Real.exp_pos t)) (by rw [Complex.ofReal_im, abs_zero]; exact Real.pi_pos)
  have hpt : vc cs (mvR cs (t : ℂ) e).1 = re2c (Real.exp t • x) := by rw [vc_mvR, he, hr]
  have hev : scF cs χ (t : ℂ) (fun z j => pO χ p j z) =ᶠ[𝓝 (vc cs (mvR cs (t : ℂ) e).1)] fun z j => pO χ p j z := by
    filter_upwards [isOpen_tube.mem_nhds (show vc cs (mvR cs (t : ℂ) e).1 ∈ tube M by rw [hpt]; exact re2c_tube.2 ho)] with z hz
    funext j
    have hz' : Complex.exp (-(t : ℂ)) • z ∈ tube M := by rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; exact tube_sc hz (Real.exp_pos _)
    have h2 := hhom _ hz' j
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul] at h2
    show Complex.exp (kp cs χ * t) * ((if χ.colour j = true then 1 else Complex.I) * p j (Complex.exp (-(t : ℂ)) • z)) = (if χ.colour j = true then 1 else Complex.I) * p j z
    rw [h2]; ring
  exact ⟨ho, fun j => by rw [hr]; exact hhom _ hzt j, mvR cs (t : ℂ) e, hpt, isFr_congr cs hev (isFr_sc cs hM t h1), (mkU_eq cs).2 ⟨rfl, hev⟩⟩

/-- the local map at the large end, in the coordinate `μ = 1/conj λ` -/
theorem loc_large {X : (B → ℝ) → ℝ → B → ℝ} (hX : ∀ v ∈ Pos B, ∀ s, 0 < s → ∀ x, IsX cs χ p v s x ↔ x = X v s) {v₀ : B → ℝ} (hv : v₀ ∈ Pos B) :
    ∃ V ∈ 𝓝 v₀, ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ G, FLGLUE.Loc (UT.val cs χ) (fun v m => vl χ v ((starRingEnd ℂ) m)⁻¹) (fun v s m => IsPtO cs χ p (X v s⁻¹) m) V a G := by
  obtain ⟨V, hV, a, h0, h1, G, hG, h2⟩ := loc cs χ hM hω hp (Finset.univ.filter fun j => χ.colour j = true) (fun k hk l hl hkl => col_two cs χ (by rw [(Finset.mem_filter.1 hk).2, (Finset.mem_filter.1 hl).2]) hkl) hv
  have harg : ∀ {l : ℂ}, l ∈ HD a → |Real.pi / 2 - Complex.arg l| ≤ Real.pi := fun hl => by
    have := abs_le.1 (hd_arg hl); rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  have hk : kp cs χ ≠ 0 := CLRK2HOL.kap_ne
  let t : ℂ → ℂ := fun m => (((-Real.log ‖m‖ : ℝ) : ℂ) + Complex.I * ((Complex.arg m - Real.pi / 2 : ℝ) : ℂ)) / kp cs χ
  have hkt : ∀ m, kp cs χ * t m = ((-Real.log ‖m‖ : ℝ) : ℂ) + Complex.I * ((Complex.arg m - Real.pi / 2 : ℝ) : ℂ) := fun m => mul_div_cancel₀ _ hk
  have ht : ContinuousOn t (HD a) := fun m hm => ContinuousAt.continuousWithinAt (by
    have h3 : ContinuousAt (fun m : ℂ => ((-Real.log ‖m‖ : ℝ) : ℂ)) m := Complex.continuous_ofReal.continuousAt.comp ((continuousAt_id.norm.log hm.2.1.ne').neg)
    have h4 : ContinuousAt (fun m : ℂ => ((Complex.arg m - Real.pi / 2 : ℝ) : ℂ)) m := Complex.continuous_ofReal.continuousAt.comp ((Complex.continuousAt_arg (hd_slit hm)).sub continuousAt_const)
    exact (h3.add (continuousAt_const.mul h4)).div_const _)
  refine ⟨V, hV, a, h0, h1, fun q => scU cs hM (t q.2) (matU cs hM (Dg χ) (G (q.1, ‖q.2‖, Real.pi / 2 - Complex.arg q.2))), ?_, fun v hvV hvp => ⟨fun l hl => ?_, fun s hs hsa => ?_⟩⟩
  · let S : Set ((B → ℝ) × ℂ) := {q | q.1 ∈ V ∧ q.1 ∈ Pos B ∧ q.2 ∈ HD a}
    have c1 : ContinuousOn (fun q : (B → ℝ) × ℂ => t q.2) S := ht.comp continuousOn_snd fun q hq => hq.2.2
    have c0 : ContinuousOn (fun q : (B → ℝ) × ℂ => Complex.arg q.2) S := fun q hq =>
      ContinuousAt.continuousWithinAt (ContinuousAt.comp (f := fun q : (B → ℝ) × ℂ => q.2) (Complex.continuousAt_arg (hd_slit hq.2.2)) continuousAt_snd)
    have c2 : ContinuousOn (fun q : (B → ℝ) × ℂ => (q.1, ‖q.2‖, Real.pi / 2 - Complex.arg q.2)) S := continuousOn_fst.prodMk (continuousOn_snd.norm.prodMk (continuousOn_const.sub c0))
    have c3 : ContinuousOn (fun q : (B → ℝ) × ℂ => matU cs hM (Dg χ) (G (q.1, ‖q.2‖, Real.pi / 2 - Complex.arg q.2))) S :=
      (matU_cont cs hM (Dg χ)).comp_continuousOn (hG.comp c2 fun q hq => ⟨hq.1, hq.2.1, hq.2.2.2, harg hq.2.2⟩)
    exact (sc_cont cs hM).comp_continuousOn (c1.prodMk c3)
  · show UT.val cs χ (scU cs hM (t l) (matU cs hM (Dg χ) (G (v, ‖l‖, Real.pi / 2 - Complex.arg l)))) = _
    have hl0 : l ≠ 0 := norm_pos_iff.1 hl.2.1
    have hn0 : ((‖l‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.2.1.ne'
    rw [val_sc, val_matU, (h2 (v, ‖l‖, Real.pi / 2 - Complex.arg l) hvV hvp hl.2.1 hl.2.2 (harg hl)).1, hkt]
    have he : Complex.exp (((-Real.log ‖l‖ : ℝ) : ℂ) + Complex.I * ((Complex.arg l - Real.pi / 2 : ℝ) : ℂ)) = ((‖l‖ : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((Complex.arg l - Real.pi / 2 : ℝ) : ℂ)) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hl.2.1, Complex.ofReal_inv]
    rw [he]
    funext j
    rw [Pi.smul_apply, smul_eq_mul, Dg_apply]
    by_cases hj : χ.colour j = true
    · have hj' : j ∈ Finset.univ.filter fun j => χ.colour j = true := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
      simp only [zz, if_pos hj', vl, if_pos hj]
      have h5 : Complex.exp (Complex.I * ((Complex.arg l - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((Real.pi / 2 - Complex.arg l : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]; simp
      rw [Complex.ofReal_mul]
      calc _ = (((‖l‖ : ℝ) : ℂ)⁻¹ * ((‖l‖ : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((Complex.arg l - Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((Real.pi / 2 - Complex.arg l : ℝ) : ℂ))) * (v j : ℂ) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hn0, h5, one_mul, one_mul]
    · have hj' : j ∉ Finset.univ.filter fun j => χ.colour j = true := fun h => hj (Finset.mem_filter.1 h).2
      simp only [zz, if_neg hj', vl, if_neg hj]
      have h5 := exp_arg hl0
      have h6 : Complex.exp (Complex.I * ((Complex.arg l - Real.pi / 2 : ℝ) : ℂ)) = ((‖l‖ : ℝ) : ℂ)⁻¹ * (-Complex.I * l) := by rw [← h5, inv_mul_cancel_left₀ hn0]
      have hcl : (starRingEnd ℂ) l ≠ 0 := (map_ne_zero _).2 hl0
      have h7 : l * (starRingEnd ℂ) l = ((‖l‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' l
      have h8 : ((starRingEnd ℂ) l)⁻¹ = ((‖l‖ : ℝ) : ℂ)⁻¹ * ((‖l‖ : ℝ) : ℂ)⁻¹ * l := by
        field_simp; linear_combination -h7
      rw [h6, h8]
      linear_combination (-(((‖l‖ : ℝ) : ℂ)⁻¹ * ((‖l‖ : ℝ) : ℂ)⁻¹ * l * (v j : ℂ))) * Complex.I_mul_I
  · have hn : ‖(s : ℂ) * Complex.I‖ = s := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have ha : Complex.arg ((s : ℂ) * Complex.I) = Real.pi / 2 := by rw [Complex.arg_real_mul _ hs, Complex.arg_I]
    let κ : ℝ := ((χ.order : ℝ) + 2) / 2
    have hκ : kp cs χ = (κ : ℂ) := by show ((χ.order : ℂ) + 2) / 2 = _; simp only [κ]; push_cast; rfl
    have hts : t ((s : ℂ) * Complex.I) = ((-Real.log s / κ : ℝ) : ℂ) := by simp only [t]; rw [hn, ha, hκ, sub_self]; push_cast; simp
    show IsPtO cs χ p (X v s⁻¹) (scU cs hM (t ((s : ℂ) * Complex.I)) (matU cs hM (Dg χ) (G (v, ‖(s : ℂ) * Complex.I‖, Real.pi / 2 - Complex.arg ((s : ℂ) * Complex.I)))))
    rw [hts, hn, ha, sub_self]
    obtain ⟨x, hx1, hx2, e, he, hm⟩ := (h2 (v, s, 0) hvV hvp hs hsa (by simp [Real.pi_pos.le])).2 rfl
    obtain ⟨g1, g2, g3⟩ := pt_sc_real cs χ hM hω hp hx1 he (pt_dg cs χ hM hω hp hm) (-Real.log s / κ)
    have hks : Complex.exp (kp cs χ * ((-Real.log s / κ : ℝ) : ℂ)) = ((s⁻¹ : ℝ) : ℂ) := by
      have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; exact hk (by rw [hκ, Complex.ofReal_zero])
      rw [hκ, ← Complex.ofReal_mul, mul_div_cancel₀ _ hκ0, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hs]
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hxX : Real.exp (-Real.log s / κ) • x = X v s⁻¹ := (hX v hvp s⁻¹ (inv_pos.2 hs) _).1 ⟨g1, fun j => by
      rw [g2, hks, hx2]
      by_cases hj : χ.colour j = true
      · simp [zz, hj, hs0]
      · simp [zz, hj]⟩
    rw [← hxX]; exact g3

/-- **Lemma VI.24** -/
theorem ends_all : EndsAll cs χ p := by
  obtain ⟨X, hX, hXc⟩ := ex_X cs χ hM hω hp
  haveI := ut_ne cs χ hM hω hp
  haveI := ut_t2 cs (χ := χ) (A := B) hM
  have huniq : ∀ (x : B → ℝ) (m m' : UT cs χ B), IsPtO cs χ p x m → IsPtO cs χ p x m' → m = m' := by
    rintro x _ _ ⟨e, he, h, rfl⟩ ⟨e', he', h', rfl⟩
    exact (mkU_eq cs).2 ⟨(vc_open cs).injective (he.trans he'.symm), .rfl⟩
  obtain ⟨a, E₀, a1, a2, a3, a4⟩ := FLGLUE.glue (val_loc cs (χ := χ) (A := B) hM) (vl χ) (fun v s m => IsPtO cs χ p (X v s) m) (fun v _ s m m' => huniq _ m m') fun v hv => loc_small cs χ hM hω hp hX hv
  obtain ⟨b, E, b1, b2, b3, b4⟩ := FLGLUE.glue (val_loc cs (χ := χ) (A := B) hM) (fun v m => vl χ v ((starRingEnd ℂ) m)⁻¹) (fun v s m => IsPtO cs χ p (X v s⁻¹) m) (fun v _ s m m' => huniq _ m m') fun v hv => loc_large cs χ hM hω hp hX hv
  have hinv : ∀ v ∈ Pos B, ∀ l : ℂ, 0 ≤ l.re → (b v)⁻¹ < ‖l‖ → l ≠ 0 ∧ ((starRingEnd ℂ) l)⁻¹ ∈ HD (b v) := fun v hv l h1 h2 => by
    have h3 : 0 < ‖l‖ := (inv_pos.2 (b2 v hv).1).trans h2
    refine ⟨norm_pos_iff.1 h3, ?_, ?_, ?_⟩
    · rw [Complex.inv_re, Complex.conj_re]; exact div_nonneg h1 (Complex.normSq_nonneg _)
    · rw [norm_inv, Complex.norm_conj]; exact inv_pos.2 h3
    · rw [norm_inv, Complex.norm_conj]; exact inv_lt_of_inv_lt₀ (b2 v hv).1 h2
  refine ⟨X, hX, hXc, a, fun v => (b v)⁻¹, E₀, fun q => E (q.1, ((starRingEnd ℂ) q.2)⁻¹), a1, a2, b1.inv₀ fun v hv => (b2 v hv).1.ne', fun v hv => (one_lt_inv₀ (b2 v hv).1).2 (b2 v hv).2, ?_, ?_,
    fun v hv l h1 h2 h3 => (a4 v hv).1 l ⟨h1, h2, h3⟩, fun v hv l h1 h2 => ?_, fun v hv s h1 h2 => (a4 v hv).2 s h1 h2, fun v hv s h1 => ?_⟩
  · exact a3.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  · refine b3.comp (continuousOn_fst.prodMk ?_) fun q hq => ⟨hq.1, (hinv q.1 hq.1 q.2 hq.2.1 hq.2.2).2⟩
    exact (Complex.continuous_conj.comp_continuousOn continuousOn_snd).inv₀ fun q hq => (map_ne_zero _).2 (hinv q.1 hq.1 q.2 hq.2.1 hq.2.2).1
  · rw [(b4 v hv).1 _ (hinv v hv l h1 h2).2, map_inv₀, Complex.conj_conj, inv_inv]
  · have hs : 0 < s := (inv_pos.2 (b2 v hv).1).trans h1
    have h2 := (b4 v hv).2 s⁻¹ (inv_pos.2 hs) (inv_lt_of_inv_lt₀ (b2 v hv).1 h1)
    rw [inv_inv] at h2
    have h3 : ((starRingEnd ℂ) ((s : ℂ) * Complex.I))⁻¹ = ((s⁻¹ : ℝ) : ℂ) * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_inv, inv_neg, Complex.inv_I, neg_neg, Complex.ofReal_inv]
    show IsPtO cs χ p (X v s) (E (v, ((starRingEnd ℂ) ((s : ℂ) * Complex.I))⁻¹))
    rw [h3]; exact h2
end Pf
end FLEND4
end

section
set_option linter.all false
open Topology Filter
namespace FLRANK4
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL
open FLFACE (IsSB)

/-- **Lemma VI.26**. `W` has exactly two nodes `b` (index `0`) and `w` (index `1`) with `m_wb ≥ 3`; `f_0 = p b`, `f_1 = p w` -/
def RankTwoAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w b : B), χ.colour w = false → χ.colour b = true → (∀ i, i = w ∨ i = b) → 3 ≤ M w b →
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∃ p, IsSB cs χ ω p ∧ ∀ z ∈ tube M, p b (fun i => z (Equiv.swap w b i)) = p w z) ∧
      ∀ p : B → (B → ℂ) → ℂ, IsSB cs χ ω p → (∀ z ∈ tube M, p b (fun i => z (Equiv.swap w b i)) = p w z) →
      ∃ n : ℂ → B → ℂ, ContinuousOn n Complex.slitPlane ∧ (∀ l ∈ Complex.slitPlane, n l ∈ tube M ∧ p b (n l) ≠ 0 ∧ Complex.I * p w (n l) = l * p b (n l)) ∧ (∀ s : ℝ, 0 < s → ∃ x ∈ oCh M, n (s * Complex.I) = re2c x) ∧
        ∃ L : ℂ → ℂ, ContinuousOn L Complex.slitPlane ∧ (∀ l ∈ Complex.slitPlane, Complex.exp (L l) = p b (n l)) ∧ ∀ s : ℝ, 0 < s → (L (s * Complex.I)).im = 0

theorem ranktwo_all : RankTwoAll := by
  intro B W _ _ M _ _ cs χ w b hw hb hall h3 ω hω
  have hne : w ≠ b := fun h => by rw [h, hb] at hw; exact Bool.noConfusion hw
  have r : CLRANK2.R2 χ w b := ⟨CLRK2HOL.irr_two hne hall h3, hw, hb, hall⟩
  have hM := r.irr
  refine ⟨?_, fun p hp hsw => ?_⟩
  · obtain ⟨e, he⟩ := (CLBASE.unitProof_BASEALL B W M cs hM (Fintype.one_lt_card_iff.2 ⟨w, b, hne⟩) χ ω hω).1
    exact ⟨e, ⟨he.1, fun _ => 1, fun _ => one_pos, fun i j => by rw [he.2 i j]; simp⟩, fun z hz => CLRK2HOL.p_sg' r hω he (subset_closure hz)⟩
  obtain ⟨s, e, hs, he, hpe⟩ := hp.edge cs χ
  obtain ⟨n, xi, A, N, hreal⟩ := CLSLICE.nmap_real r hω he
  obtain ⟨La, L⟩ := CLRK2HOL.logn_ex r hω he N
  have hI : ∀ s : ℝ, 0 < s → (s : ℂ) * Complex.I ∈ Complex.slitPlane := fun s hs => Or.inr (by simpa using hs.ne')
  -- the two scalings are equal
  have hsb : s b = s w := by
    obtain ⟨x, hx, hnx⟩ := hreal 1 one_pos
    have hz : n (Complex.I * (1 : ℝ)) ∈ tube M := by rw [hnx]; exact re2c_tube.2 hx
    have h1 := hsw _ hz
    rw [hpe, hpe] at h1
    have h2 : e b (CLRK2HOL.sg w b (n (Complex.I * (1 : ℝ)))) = e w (n (Complex.I * (1 : ℝ))) := CLRK2HOL.p_sg' r hω he (subset_closure hz)
    have h3 : e b (fun i => n (Complex.I * (1 : ℝ)) (Equiv.swap w b i)) = e w (n (Complex.I * (1 : ℝ))) := h2
    rw [h3] at h1
    have h4 : e w (n (Complex.I * (1 : ℝ))) ≠ 0 := by
      rw [hnx, CLORTH.edge_real cs hM hω he (fun j => (hx j).le)]
      have h5 := CLORTH.PP_sign cs hM hω he (fun j => (hx j).le) w
      exact_mod_cast fun h => (hx w).ne' (h5.2.1 h)
    exact_mod_cast mul_right_cancel₀ h4 h1
  have hsc : (s b : ℂ) ≠ 0 := by exact_mod_cast (hs b).ne'
  refine ⟨n, N.cont, fun l hl => ⟨N.tube l hl, ?_, ?_⟩, fun σ hσ => ?_, fun l => La l + ((Real.log (s b) : ℝ) : ℂ), L.cont.add continuousOn_const, fun l hl => ?_, fun σ hσ => ?_⟩
  · rw [hpe]; exact mul_ne_zero hsc (N.ratio l hl).1
  · rw [hpe, hpe, ← hsb]; linear_combination (s b : ℂ) * (N.ratio l hl).2
  · obtain ⟨x, hx, h⟩ := hreal σ hσ
    exact ⟨x, hx, by rw [mul_comm]; exact h⟩
  · rw [Complex.exp_add, L.exp l hl, ← Complex.ofReal_exp, Real.exp_log (hs b), hpe]; ring
  · -- the logarithm is real on the whole ray
    have hU : ∀ y ∈ Set.Ioi (0 : ℝ), ∃ U : ℝ, 0 < U ∧ e b (n ((y : ℂ) * Complex.I)) = U := fun y hy => by rw [mul_comm]; exact N.real y hy
    have hc : ContinuousOn (fun y : ℝ => (y : ℂ) * Complex.I) (Set.Ioi 0) := by fun_prop
    have h1 : ContinuousOn (fun y : ℝ => La ((y : ℂ) * Complex.I)) (Set.Ioi 0) := L.cont.comp hc fun y hy => hI y hy
    have h2 : ContinuousOn (fun y : ℝ => ((Real.log (e b (n ((y : ℂ) * Complex.I))).re : ℝ) : ℂ)) (Set.Ioi 0) := by
      have h3 : ContinuousOn (fun y : ℝ => e b (n ((y : ℂ) * Complex.I))) (Set.Ioi 0) := fun y hy =>
        ContinuousAt.comp_continuousWithinAt (f := fun y : ℝ => n ((y : ℂ) * Complex.I)) ((he.1 b).1 _ (N.tube _ (hI y hy))).1.continuousAt ((N.cont.comp hc fun y hy => hI y hy) y hy)
      refine Complex.continuous_ofReal.comp_continuousOn ((Complex.continuous_re.comp_continuousOn h3).log fun y hy => ?_)
      obtain ⟨U, hU, h⟩ := hU y hy
      show (e b (n ((y : ℂ) * Complex.I))).re ≠ 0
      rw [h, Complex.ofReal_re]; exact hU.ne'
    have h3 : ∀ y ∈ Set.Ioi (0 : ℝ), Complex.exp (La ((y : ℂ) * Complex.I)) = Complex.exp ((Real.log (e b (n ((y : ℂ) * Complex.I))).re : ℝ) : ℂ) := fun y hy => by
      obtain ⟨U, hU, h⟩ := hU y hy
      rw [L.exp _ (hI y hy), h, Complex.ofReal_re, ← Complex.ofReal_exp, Real.exp_log hU]
    have h4 : La (((1 : ℝ) : ℂ) * Complex.I) = ((Real.log (e b (n (((1 : ℝ) : ℂ) * Complex.I))).re : ℝ) : ℂ) := by
      have h5 := congrArg (fun z : ℂ => ‖z‖) (h3 1 (Set.mem_Ioi.2 one_pos))
      simp only [Complex.norm_exp, Complex.ofReal_re] at h5
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]; exact Real.exp_injective h5
      · rw [Complex.ofReal_im, Complex.ofReal_one, one_mul]; exact L.real
    have h5 := CLRK2HOL.log_uniq isPreconnected_Ioi h1 h2 h3 (Set.mem_Ioi.2 one_pos) h4 (Set.mem_Ioi.2 hσ)
    show (La ((σ : ℂ) * Complex.I) + ((Real.log (s b) : ℝ) : ℂ)).im = 0
    have h6 : La ((σ : ℂ) * Complex.I) = _ := h5
    rw [h6, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero]
end FLRANK4
end

section
set_option linter.all false
open Topology Filter
namespace FLPLANE4
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL
open FLFACE (IsSB)
open CLSLICE (nd IsPv Lr Lc)
local notation "gf" => F16.CoxeterMatrix.geometricForm
local notation "σ" => F16.CoxeterSystem.geometricRepresentation

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- a positive eigenvector of the matrix `Γ` with the eigenvalue `2 cos(π/h)` -/
def IsEv (ρ : B → ℝ) : Prop := (∀ j, 0 < ρ j) ∧ ∀ j, ∑ i, FLFACE4.Gam M j i * ρ i = 2 * Real.cos (Real.pi / χ.order) * ρ j

/-- `ω_(c) = ∑ ρ_i ω_i` over the nodes of the colour `c` -/
noncomputable def om (ρ : B → ℝ) (ω : B → B →₀ ℝ) (c : Bool) : B →₀ ℝ := ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c), ρ i • ω i

/-- the plane `E` -/
noncomputable def Pl (ρ : B → ℝ) (ω : B → B →₀ ℝ) : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ {om cs χ ρ ω true, om cs χ ρ ω false}

/-- `F` is a continuation of a period function along the path `γ` -/
def Cont (γ : unitInterval → B → ℂ) (F : unitInterval → (B → ℂ) → ℂ) : Prop := (∀ s, IsSol cs χ (F s) (γ s)) ∧ ∀ s, ∀ᶠ s' in 𝓝 s, F s' =ᶠ[𝓝 (γ s')] F s

/-- **Lemma VI.25** for one system `cs'` of type `I_2(h)` with the white node `w` and the black node `b`; `L` is the embedding of its space onto `E`, and `LC` is its complex linear extension.
The black class is `I_0`, so `c_0 = χ.prod true`, `ω_(0) = om true` and `f_0 = f b`. -/
def PlaneOn (ρ : B → ℝ) (ω : B → B →₀ ℝ) {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (w b : B')
    (L : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (LC : (B' → ℂ) →L[ℂ] (B → ℂ)) : Prop :=
  -- `L` is an isometry onto `E`
  (∀ u v, gf M (L u) (L v) = gf M' u v) ∧ LinearMap.range L = Pl cs χ ρ ω ∧ (∀ v, LC (cv v) = cv (L v)) ∧
  -- `c_0` and `c_1` act on `E` as the two simple reflections of the group `I_2(h)`
  (∀ v, σ cs (χ.prod true) (L v) = L (σ cs' (cs'.simple b) v)) ∧ (∀ v, σ cs (χ.prod false) (L v) = L (σ cs' (cs'.simple w) v)) ∧
  -- the chamber
  (∀ v, (∀ j, 0 < gf M (simpleRoot j) (L v)) ↔ ∀ j, 0 < gf M' (simpleRoot j) v) ∧
  -- the regular points
  (∀ z, (∀ u ∈ roots cs, pr M u (LC z) ≠ 0) ↔ ∀ u ∈ roots cs', pr M' u z ≠ 0) ∧
  -- the period functions
  (∀ γ : unitInterval → B' → ℂ, Continuous γ → (∀ s, ∀ u ∈ roots cs, pr M u (LC (γ s)) ≠ 0) → ∀ F, Cont cs χ (fun s => LC (γ s)) F → Cont cs' χ' γ fun s z => F s (LC z)) ∧
  -- the functions of the edges
  (∀ z, LC z ∈ tube M ↔ z ∈ tube M') ∧
  ∀ p, IsSB cs χ ω p → ∀ ω' f, IsFundamentalWeights M' ω' → IsSB cs' χ' ω' f → ∃ ρt : B → ℝ, (∀ j, 0 < ρt j) ∧
    ∀ z ∈ tube M', (∀ i, χ.colour i = true → p i (LC z) = (ρt i : ℂ) * f b z) ∧ ∀ k, χ.colour k = false → p k (LC z) = (ρt k : ℂ) * f w z

/-- **Lemma VI.25** -/
def PlaneAll : Prop :=
  3 ≤ χ.order ∧ (∃ ρ, IsEv cs χ ρ) ∧ ∀ ρ, IsEv cs χ ρ → ∀ ω, IsFundamentalWeights M ω →
    om cs χ ρ ω true ≠ 0 ∧ om cs χ ρ ω false ≠ 0 ∧ LinearIndependent ℝ ![om cs χ ρ ω true, om cs χ ρ ω false] ∧
    -- `c_0` and `c_1` keep `E`
    (∀ c, ∀ v ∈ Pl cs χ ρ ω, σ cs (χ.prod c) v ∈ Pl cs χ ρ ω) ∧
    -- `E ∩ V_+`
    (∀ v ∈ Pl cs χ ρ ω, (∀ j, 0 < gf M (simpleRoot j) v) ↔ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ v = s • om cs χ ρ ω true + t • om cs χ ρ ω false) ∧
    -- a group of type `I_2(h)` exists, and for each one the lemma holds
    (∃ M' : CoxeterMatrix Bool, M' false true = χ.order ∧ Finite M'.Group ∧ ∃ χ' : Bicolouring M'.toCoxeterSystem, χ'.colour false = false ∧ χ'.colour true = true) ∧
    ∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (w b : B'),
      χ'.colour w = false → χ'.colour b = true → (∀ i, i = w ∨ i = b) → M' w b = χ.order → ∃ L LC, PlaneOn cs χ ρ ω cs' χ' w b L LC ∧
        -- the rays of the two fundamental weights of `I_2(h)` are the rays of `ω_(0)` and `ω_(1)`
        ∀ ω', IsFundamentalWeights M' ω' → ∃ t : ℝ, 0 < t ∧ om cs χ ρ ω true = t • L (ω' b) ∧ om cs χ ρ ω false = t • L (ω' w)
end St

section Pf
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the colour class -/
def Kl (c : Bool) : Finset B := Finset.univ.filter fun i => χ.colour i = c

instance (c : Bool) : FLFACE.CK M (Kl cs χ c) := ⟨fun k hk l hl hkl => F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hkl (by rw [(Finset.mem_filter.1 hk).2, (Finset.mem_filter.1 hl).2])⟩

theorem ncp (c : Bool) (J : Finset B) (hJ : J ⊆ Kl cs χ c) (hc : (J : Set B).Pairwise (Function.onFun Commute cs.simple)) (z : B → ℂ) : wC cs (J.noncommProd cs.simple hc) z = CLENDS.rf M J z := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, wC_one, CLENDS.rf_empty]
  | insert k J hk ih =>
    have h1 := Finset.insert_subset_iff.1 hJ
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk, wC_mul, ih h1.2, FLFACE.rf_insert cs χ (Kl cs χ c) h1.2 h1.1 hk]

theorem prod_rf (c : Bool) (z : B → ℂ) : wC cs (χ.prod c) z = CLENDS.rf M (Kl cs χ c) z := ncp cs χ c (Kl cs χ c) (Finset.Subset.refl _) _ z

theorem cv_inj {u v : B →₀ ℝ} (h : cv u = cv v) : u = v := Finsupp.ext fun i => Complex.ofReal_injective (congrFun h i)

include cs in
theorem gf_nd {v : B →₀ ℝ} (h : ∀ j, gf M (simpleRoot j) v = 0) : v = 0 := by
  by_contra hv
  refine (F16.Glue.geometricForm_pos cs v hv).ne' ?_
  rw [gf_sum]; exact Finset.sum_eq_zero fun i _ => by rw [h, mul_zero]

variable {ρ : B → ℝ} {ω : B → B →₀ ℝ}

theorem gf_om (hω : IsFundamentalWeights M ω) (c : Bool) (j : B) : gf M (simpleRoot j) (om cs χ ρ ω c) = if χ.colour j = c then ρ j else 0 := by
  unfold om
  rw [map_sum]
  have h1 : ∀ i ∈ Finset.univ.filter (fun i => χ.colour i = c), gf M (simpleRoot j) (ρ i • ω i) = if j = i then ρ i else 0 := fun i _ => by
    rw [map_smul, smul_eq_mul, show gf M (simpleRoot j) (ω i) = if j = i then 1 else 0 from hω i j]; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
  simp

/-- the sums of the squares over the two colours are equal, so a multiple is normalised -/
theorem ev_pv (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (h : IsEv cs χ ρ) : ∃ (ρ₁ : B → ℝ) (t : ℝ), 0 < t ∧ IsPv χ ρ₁ ∧ ∀ j, ρ j = t * ρ₁ j := by
  obtain ⟨⟨h3, ⟨ρ', hρ'⟩, -⟩, -⟩ := CLSLICE.unitProof_CLSLICE2 B W M cs hM h2 χ
  have hc : 0 < Real.cos (Real.pi / χ.order) := by
    have h4 : (3 : ℝ) ≤ χ.order := by exact_mod_cast h3
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < χ.order)], ?_⟩
    exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have hg : ∀ j i, FLFACE4.Gam M j i = 2 * if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ)) := fun j i => by
    unfold FLFACE4.Gam; by_cases hji : j = i
    · rw [if_pos hji, if_pos hji.symm, mul_zero]
    · rw [if_neg hji, if_neg (Ne.symm hji)]
  have heig : ∀ j, ∑ i, (if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * ρ i = Real.cos (Real.pi / (χ.order : ℝ)) * ρ j := fun j => by
    have h5 := h.2 j
    simp only [hg, mul_assoc, ← Finset.mul_sum] at h5
    linarith
  -- the double sum
  let a : Bool → ℝ := fun c => ∑ j, if χ.colour j = c then ρ j ^ 2 else 0
  have hcol : ∀ i j, χ.colour i = χ.colour j → (if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) = 0 := fun i j hij => by
    by_cases h : i = j
    · rw [if_pos h]
    · rw [if_neg h, F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ (Ne.symm h) hij.symm]; norm_num
  have hS : ∀ c, Real.cos (Real.pi / χ.order) * a c = ∑ j, ∑ i, if χ.colour j = c ∧ χ.colour i = !c then ρ j * ((if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * ρ i) else 0 := fun c => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : χ.colour j = c
    · rw [if_pos hj, show Real.cos (Real.pi / χ.order) * ρ j ^ 2 = ρ j * (Real.cos (Real.pi / χ.order) * ρ j) by ring, ← heig j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : χ.colour i = !c
      · rw [if_pos (show χ.colour j = c ∧ χ.colour i = !c from ⟨hj, hi⟩)]
      · rw [if_neg (show ¬(χ.colour j = c ∧ χ.colour i = !c) from fun h => hi h.2), hcol i j (by rw [hj]; cases c <;> cases h : χ.colour i <;> simp_all), zero_mul, mul_zero]
    · rw [if_neg hj, mul_zero, Finset.sum_eq_zero fun i _ => if_neg fun h => hj h.1]
  have hEq : a true = a false := by
    refine mul_left_cancel₀ hc.ne' ?_
    rw [hS, hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : χ.colour i = true ∧ χ.colour j = false
    · rw [if_pos (show χ.colour i = true ∧ χ.colour j = !true from ⟨h1.1, by simpa using h1.2⟩), if_pos (show χ.colour j = false ∧ χ.colour i = !false from ⟨h1.2, by simpa using h1.1⟩), M.symmetric i j]
      by_cases hij : j = i
      · rw [if_pos hij, if_pos hij.symm]; ring
      · rw [if_neg hij, if_neg (Ne.symm hij)]; ring
    · rw [if_neg (show ¬(χ.colour i = true ∧ χ.colour j = !true) from fun h => h1 ⟨h.1, by simpa using h.2⟩), if_neg (show ¬(χ.colour j = false ∧ χ.colour i = !false) from fun h => h1 ⟨by simpa using h.2, h.1⟩)]
  have hne : ∃ j : B, True := by obtain ⟨j⟩ := hM.1; exact ⟨j, trivial⟩
  have hpos : 0 < a true := by
    obtain ⟨j, -⟩ := hne
    have h5 : 0 < a (χ.colour j) := Finset.sum_pos' (fun i _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) ⟨j, Finset.mem_univ j, by rw [if_pos rfl]; exact pow_pos (h.1 j) 2⟩
    cases hj : χ.colour j
    · rw [hj, ← hEq] at h5; exact h5
    · rw [hj] at h5; exact h5
  have ht := Real.sqrt_pos.2 hpos
  refine ⟨fun j => (Real.sqrt (a true))⁻¹ * ρ j, Real.sqrt (a true), ht, ⟨fun j => mul_pos (inv_pos.2 ht) (h.1 j), fun j => ?_, fun c => ?_⟩, fun j => (mul_inv_cancel_left₀ ht.ne' _).symm⟩
  · have := heig j
    calc _ = (Real.sqrt (a true))⁻¹ * ∑ i, (if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * ρ i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [this]; ring
  · have h5 : ∀ j, (if χ.colour j = c then ((Real.sqrt (a true))⁻¹ * ρ j) ^ 2 else 0) = (a true)⁻¹ * if χ.colour j = c then ρ j ^ 2 else 0 := fun j => by
      split_ifs
      · rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun j _ => h5 j, ← Finset.mul_sum]
    have h6 : (∑ j, if χ.colour j = c then ρ j ^ 2 else 0) = a true := by cases c; exacts [hEq.symm, rfl]
    rw [h6, inv_mul_cancel₀ hpos.ne']

theorem om_sc {ρ₁ : B → ℝ} {t : ℝ} (h : ∀ j, ρ j = t * ρ₁ j) (c : Bool) : om cs χ ρ ω c = t • om cs χ ρ₁ ω c := by
  unfold om; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [h, mul_smul]

section Two
variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') {w b : B'}

/-- the product of the reflections of one colour acts on the plane as one reflection -/
theorem act_L (r : CLRANK2.R2 χ' w b) (hh : M' w b = χ.order) (P : IsPv χ ρ) (c : Bool) (v : B' →₀ ℝ) : σ cs (χ.prod c) (Lr χ ρ w b v) = Lr χ ρ w b (σ cs' (cs'.simple (nd w b c)) v) := by
  refine cv_inj ?_
  have hwb := CLSLICE.wb_ne r
  rw [← wC_cv, prod_rf, CLENDS.rf_apply]
  funext j
  rw [Pi.sub_apply, Finset.sum_apply]
  have h1 : ∀ k ∈ Kl cs χ c, ((2 * CLENDS.al M k (cv (Lr χ ρ w b v))) • cv (simpleRoot k)) j = if j = k then ((2 * (ρ k * gf M' (simpleRoot (nd w b c)) v) : ℝ) : ℂ) else 0 := fun k hk => by
    have h2 : CLENDS.al M k (cv (Lr χ ρ w b v)) = ((ρ k * gf M' (simpleRoot (nd w b c)) v : ℝ) : ℂ) := by
      show pr M (simpleRoot k) _ = _
      rw [pr_cv, CLSLICE.form_L r hh P, (Finset.mem_filter.1 hk).2]
    rw [Pi.smul_apply, h2, cv_simple, Pi.single_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, F16.Glue.geometricRepresentation_simple_apply]
  show ((Lr χ ρ w b v j : ℝ) : ℂ) - _ = ((Lr χ ρ w b (v - (2 * gf M' (simpleRoot (nd w b c)) v) • simpleRoot (nd w b c)) j : ℝ) : ℂ)
  rw [CLSLICE.Lr_apply, CLSLICE.Lr_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  have h3 : (simpleRoot (nd w b c) : B' →₀ ℝ) (nd w b (χ.colour j)) = if χ.colour j = c then 1 else 0 := by
    unfold simpleRoot
    rw [Finsupp.single_apply]
    cases c <;> cases χ.colour j <;> simp [nd, hwb, hwb.symm]
  have h4 : j ∈ Kl cs χ c ↔ χ.colour j = c := by simp [Kl]
  rw [h3]
  by_cases hj : χ.colour j = c
  · rw [if_pos (h4.2 hj), if_pos hj]; push_cast; ring
  · rw [if_neg fun h => hj (h4.1 h), if_neg hj]; push_cast; ring

variable (hω : IsFundamentalWeights M ω)
include hω

theorem L_om (r : CLRANK2.R2 χ' w b) (hh : M' w b = χ.order) (P : IsPv χ ρ) {ω' : B' → B' →₀ ℝ} (hω' : IsFundamentalWeights M' ω') (c : Bool) : Lr χ ρ w b (ω' (nd w b c)) = om cs χ ρ ω c := by
  have hwb := CLSLICE.wb_ne r
  refine sub_eq_zero.1 (gf_nd cs fun j => ?_)
  rw [map_sub, gf_om cs χ hω, CLSLICE.form_L r hh P, show gf M' (simpleRoot (nd w b (χ.colour j))) (ω' (nd w b c)) = if nd w b (χ.colour j) = nd w b c then 1 else 0 from hω' _ _]
  cases c <;> cases χ.colour j <;> simp [nd, hwb, hwb.symm]

theorem range_L (r : CLRANK2.R2 χ' w b) (hh : M' w b = χ.order) (P : IsPv χ ρ) : LinearMap.range (Lr χ ρ w b) = Pl cs χ ρ ω := by
  obtain ⟨ω', hω'⟩ : ∃ ω', IsFundamentalWeights M' ω' := F9.Glue.exists_isFundamentalWeights cs'
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have h1 : v = gf M' (simpleRoot b) v • ω' b + gf M' (simpleRoot w) v • ω' w := by
      refine sub_eq_zero.1 (CLSLICE.gf_zero r ?_ ?_)
      · rw [map_sub, map_add, map_smul, map_smul, show gf M' (simpleRoot b) (ω' b) = _ from hω' _ _, show gf M' (simpleRoot b) (ω' w) = _ from hω' _ _, if_pos rfl, if_neg (CLSLICE.wb_ne r).symm]; simp
      · rw [map_sub, map_add, map_smul, map_smul, show gf M' (simpleRoot w) (ω' b) = _ from hω' _ _, show gf M' (simpleRoot w) (ω' w) = _ from hω' _ _, if_pos rfl, if_neg (CLSLICE.wb_ne r)]; simp
    rw [h1, map_add, map_smul, map_smul]
    have h2 := L_om cs χ cs' χ' hω r hh P hω' true
    have h3 := L_om cs χ cs' χ' hω r hh P hω' false
    rw [CLSLICE.nd_t] at h2; rw [CLSLICE.nd_f] at h3
    rw [h2, h3]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 ?_
    rintro _ (rfl | rfl)
    · exact ⟨_, L_om cs χ cs' χ' hω r hh P hω' true⟩
    · exact ⟨_, L_om cs χ cs' χ' hω r hh P hω' false⟩

theorem plane_on (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (r : CLRANK2.R2 χ' w b) (hh : M' w b = χ.order) (P : IsPv χ ρ) : PlaneOn cs χ ρ ω cs' χ' w b (Lr χ ρ w b) (Lc χ ρ w b) := by
  obtain ⟨-, hall, -⟩ := CLSLICE.unitProof_CLSLICE2 B W M cs hM h2 χ
  obtain ⟨-, c1, c2, c3, c4, c5, -, -, c8, c9, c10⟩ := hall B' W' M' cs' χ' w b r.hw r.hb r.all hh ρ P
  have hcol : ∀ c : Bool, ∃ j, χ.colour j = c := fun c => by
    by_contra h
    push Not at h
    have := P.norm c
    rw [Finset.sum_eq_zero fun j _ => if_neg (h j)] at this
    exact one_ne_zero this.symm
  have hnd : ∀ i : B', ∃ j, nd w b (χ.colour j) = i := fun i => by
    rcases r.all i with rfl | rfl
    · obtain ⟨j, hj⟩ := hcol false; exact ⟨j, by rw [hj]; rfl⟩
    · obtain ⟨j, hj⟩ := hcol true; exact ⟨j, by rw [hj]; rfl⟩
  have hreg : ∀ z, (∀ u ∈ roots cs, pr M u (Lc χ ρ w b z) ≠ 0) ↔ ∀ u ∈ roots cs', pr M' u z ≠ 0 := fun z => by
    refine ⟨fun h u' hu' h0 => ?_, fun h u hu h0 => ?_⟩
    · obtain ⟨g', i, rfl⟩ := hu'
      obtain ⟨g, hg⟩ := c4 g'
      obtain ⟨j, hj⟩ := hnd i
      refine h (σ cs g (simpleRoot j)) (F16.Glue.geometricRepresentation_mem_roots cs g (F16.Glue.simpleRoot_mem_roots cs j)) ?_
      -- the element `g` moves the points of the plane as `g'`
      have hgc : ∀ y : B' → ℂ, Lc χ ρ w b (wC cs' g' y) = wC cs g (Lc χ ρ w b y) := fun y => by
        obtain ⟨x, y, rfl⟩ := ptt_surj y
        unfold ptt
        simp only [map_add, map_smul, wC_cv, c2, hg]
      have e1 : z = wC cs' g' (wC cs' g'⁻¹ z) := (wC_inv' cs' g' z).symm
      have e2 : pr M (σ cs g (simpleRoot j)) (Lc χ ρ w b z) = pr M (simpleRoot j) (Lc χ ρ w b (wC cs' g'⁻¹ z)) := by
        conv_lhs => rw [e1, hgc, pr_wC, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [e2, c3, hj, pr_wC, inv_inv]
      exact mul_eq_zero_of_right _ h0
    · obtain ⟨u', hu', t, ht, h1⟩ := c5 u hu
      rw [h1] at h0
      exact h u' hu' ((mul_eq_zero.1 h0).resolve_left (by exact_mod_cast ht))
  refine ⟨c1, range_L cs χ cs' χ' hω r hh P, c2, act_L cs χ cs' χ' r hh P true, act_L cs χ cs' χ' r hh P false, fun v => ⟨fun h i => ?_, fun h j => ?_⟩, hreg, fun γ hγ hr F hF => ⟨fun s => c8 _ _ (hF.1 s), fun s => ?_⟩, fun z => ⟨fun h i => ?_, fun h => c9 z h⟩, fun p hp ω' f hω' hf => ?_⟩
  · obtain ⟨j, hj⟩ := hnd i
    have h3 := h j
    rw [CLSLICE.form_L r hh P, hj] at h3
    exact pos_of_mul_pos_right h3 (P.pos j).le
  · rw [CLSLICE.form_L r hh P]; exact mul_pos (P.pos j) (h _)
  · filter_upwards [hF.2 s] with s' h3
    exact (Lc χ ρ w b).continuous.continuousAt.eventually h3
  · obtain ⟨j, hj⟩ := hnd i
    have h3 : 0 < (pr M (simpleRoot j) (Lc χ ρ w b z)).re := h j
    rw [c3, hj, Complex.re_ofReal_mul] at h3
    exact pos_of_mul_pos_right h3 (P.pos j).le
  · obtain ⟨s, e, hs, he, hpe⟩ := hp.edge cs χ
    obtain ⟨s', e', hs', he', hfe⟩ := hf.edge cs' χ'
    obtain ⟨t, ht, h3⟩ := c10 ω e ω' e' hω he hω' he'
    have h4 : ∀ j, ∀ z ∈ tube M', p j (Lc χ ρ w b z) = ((s j * t j / s' (nd w b (χ.colour j)) : ℝ) : ℂ) * f (nd w b (χ.colour j)) z := fun j z hz => by
      have h5 : ((s' (nd w b (χ.colour j)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hs' _).ne'
      rw [hpe, h3 z (subset_closure hz) j, hfe]; push_cast; field_simp
    refine ⟨fun j => s j * t j / s' (nd w b (χ.colour j)), fun j => div_pos (mul_pos (hs j) (ht j)) (hs' _), fun z hz => ⟨fun i hi => ?_, fun k hk => ?_⟩⟩
    · have := h4 i z hz; simp only [hi] at this ⊢; exact this
    · have := h4 k z hz; simp only [hk] at this ⊢; exact this
end Two

theorem plane_all (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : PlaneAll cs χ := by
  obtain ⟨⟨h3, ⟨ρ₀, P₀⟩, h4⟩, -⟩ := CLSLICE.unitProof_CLSLICE2 B W M cs hM h2 χ
  refine ⟨h3, ⟨ρ₀, P₀.pos, fun j => ?_⟩, fun ρ hρ ω hω => ?_⟩
  · have h5 := P₀.eig j
    have hg : ∀ i, FLFACE4.Gam M j i = 2 * if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ)) := fun i => by
      unfold FLFACE4.Gam; by_cases hji : j = i
      · rw [if_pos hji, if_pos hji.symm, mul_zero]
      · rw [if_neg hji, if_neg (Ne.symm hji)]
    simp only [hg, mul_assoc, ← Finset.mul_sum]; rw [h5]
  obtain ⟨ρ₁, t, ht, P, hρ₁⟩ := ev_pv cs χ hM h2 hρ
  have hcol : ∀ c : Bool, ∃ j, χ.colour j = c := fun c => by
    by_contra h
    push Not at h
    have := P.norm c
    rw [Finset.sum_eq_zero fun j _ => if_neg (h j)] at this
    exact one_ne_zero this.symm
  have hne : ∀ c, om cs χ ρ ω c ≠ 0 := fun c h => by
    obtain ⟨j, hj⟩ := hcol c
    have h5 := gf_om cs χ (ρ := ρ) hω c j
    rw [h, map_zero, if_pos hj] at h5; exact (hρ.1 j).ne h5
  have hval : ∀ (s u : ℝ) j, gf M (simpleRoot j) (s • om cs χ ρ ω true + u • om cs χ ρ ω false) = (if χ.colour j = true then s else u) * ρ j := fun s u j => by
    rw [map_add, map_smul, map_smul, gf_om cs χ hω, gf_om cs χ hω]
    cases χ.colour j <;> simp
  have hPl : Pl cs χ ρ ω = Pl cs χ ρ₁ ω := by
    have h5 : ∀ c, om cs χ ρ ω c = t • om cs χ ρ₁ ω c := om_sc cs χ hρ₁
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ (rfl | rfl)
      · rw [h5]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [h5]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have h6 : ∀ c, om cs χ ρ₁ ω c = t⁻¹ • om cs χ ρ ω c := fun c => by rw [h5, inv_smul_smul₀ ht.ne']
      rintro _ (rfl | rfl)
      · rw [h6]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [h6]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hon : ∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (w b : B'),
      χ'.colour w = false → χ'.colour b = true → (∀ i, i = w ∨ i = b) → M' w b = χ.order → PlaneOn cs χ ρ ω cs' χ' w b (Lr χ ρ₁ w b) (Lc χ ρ₁ w b) ∧ ∀ ω', IsFundamentalWeights M' ω' → ∃ t : ℝ, 0 < t ∧ om cs χ ρ ω true = t • Lr χ ρ₁ w b (ω' b) ∧ om cs χ ρ ω false = t • Lr χ ρ₁ w b (ω' w) := fun B' W' _ _ M' _ _ cs' χ' w b hw hb hall hh => by
    have hwb : w ≠ b := fun h => by rw [h, hb] at hw; exact Bool.noConfusion hw
    have r : CLRANK2.R2 χ' w b := ⟨CLRK2HOL.irr_two hwb hall (by rw [hh]; exact h3), hw, hb, hall⟩
    have h5 := plane_on cs χ cs' χ' hω hM h2 r hh P
    refine ⟨⟨h5.1, h5.2.1.trans hPl.symm, h5.2.2⟩, fun ω' hω' => ⟨t, ht, ?_, ?_⟩⟩
    · have h6 := L_om cs χ cs' χ' hω r hh P hω' true
      rw [CLSLICE.nd_t] at h6; rw [h6]; exact om_sc cs χ hρ₁ true
    · have h6 := L_om cs χ cs' χ' hω r hh P hω' false
      rw [CLSLICE.nd_f] at h6; rw [h6]; exact om_sc cs χ hρ₁ false
  refine ⟨hne _, hne _, ?_, fun c v hv => ?_, fun v hv => ⟨fun h => ?_, ?_⟩, h4, fun B' W' _ _ M' _ _ cs' χ' w b hw hb hall hh => ⟨_, _, hon B' W' M' cs' χ' w b hw hb hall hh⟩⟩
  · rw [LinearIndependent.pair_iff]
    intro s u h
    obtain ⟨i, hi⟩ := hcol true
    obtain ⟨k, hk⟩ := hcol false
    have h5 := hval s u i
    have h6 := hval s u k
    rw [h, map_zero, if_pos hi] at h5
    rw [h, map_zero, hk, if_neg Bool.false_ne_true] at h6
    exact ⟨(mul_eq_zero.1 h5.symm).resolve_right (hρ.1 i).ne', (mul_eq_zero.1 h6.symm).resolve_right (hρ.1 k).ne'⟩
  · obtain ⟨M', hm, hfin, χ', hw, hb⟩ := h4
    haveI := hfin
    obtain ⟨⟨-, g2, -, g4, g5, -⟩, -⟩ := hon Bool M'.Group M' M'.toCoxeterSystem χ' false true hw hb (fun i => by cases i <;> simp) hm
    rw [← g2] at hv ⊢
    obtain ⟨y, rfl⟩ := hv
    cases c
    · exact ⟨_, (g5 y).symm⟩
    · exact ⟨_, (g4 y).symm⟩
  · obtain ⟨s, u, rfl⟩ := Submodule.mem_span_pair.1 hv
    obtain ⟨i, hi⟩ := hcol true
    obtain ⟨k, hk⟩ := hcol false
    have h5 := h i
    have h6 := h k
    rw [hval, if_pos hi] at h5
    rw [hval, hk, if_neg Bool.false_ne_true] at h6
    exact ⟨s, u, pos_of_mul_pos_left h5 (hρ.1 i).le, pos_of_mul_pos_left h6 (hρ.1 k).le, rfl⟩
  · rintro ⟨s, u, hs, hu, rfl⟩ j
    rw [hval]; refine mul_pos ?_ (hρ.1 j); split_ifs <;> assumption
end Pf
end FLPLANE4
end

section
set_option linter.all false
open Topology Filter
namespace FLBASE4
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1 FLFACE4 FLEND4
open CLORTH (PP)
open FLFACE (IsSB)
open REDUCE (TFrame HP)

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the product of the right half planes -/
def RH (B : Type) : Set (B → ℂ) := {w | ∀ j, 0 < (w j).re}

/-- `w = p^O(e^{-iε} x)` -/
noncomputable def st {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (x : B → ℝ) (ε : ℝ) : B → ℂ := fun j => pO χ p j (Complex.exp (-(Complex.I * ε)) • re2c x)

/-- `G(w) = [e^{-iε} x, p^O]` at `w = p^O(e^{-iε} x)`, for all `x ∈ V_+` and `0 < ε < π/L` -/
def Start (p : B → (B → ℂ) → ℂ) (G : (B → ℂ) → UA cs χ B) : Prop :=
  ∀ x ∈ oCh M, ∀ ε : ℝ, 0 < ε → ε < Real.pi / ((χ.order : ℝ) + 2) → st χ p x ε ∈ RH B ∧
    ∃ e : Reg cs, vc cs e.1 = Complex.exp (-(Complex.I * ε)) • re2c x ∧ ∃ m, IsPt cs χ (pO χ p) e m ∧ G (st χ p x ε) = cl cs χ m

/-- **Theorem VI.28**, without the word "real" -/
def BaseAll (p : B → (B → ℂ) → ℂ) : Prop :=
  ∃ G : (B → ℂ) → UA cs χ B, (IsFlatM cs χ (RH B) G ∧ Start cs χ p G) ∧ ∀ G', IsFlatM cs χ (RH B) G' → Start cs χ p G' → Set.EqOn G' G (RH B)
end St

section Up
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

theorem fr_cont {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : CLMAXI.IsFrame cs χ g e) : ContinuousAt (fun e : Reg cs => g (vc cs e.1)) e :=
  ContinuousAt.comp (f := fun e : Reg cs => vc cs e.1) (CLMAXI.frame_an h).continuousAt (CLRFUNIQ.vc_cont cs).continuousAt

/-- the lift of a flat map near one point -/
theorem loc_x (hM : IsIrreducible M) {Γ : (B → ℂ) → Orb cs} {N : Set (B → ℂ)} (hN : IsOpen N) (hΓ : ContinuousOn Γ N) {w : B → ℂ} (hw : w ∈ N) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFrame cs χ Γ w e g) :
    ∃ x : (B → ℂ) → Reg cs, x w = e ∧ ContinuousAt x w ∧ ∀ᶠ w' in 𝓝 w, Γ w' = oc cs (x w') ∧ TFrame cs χ Γ w' (x w') g ∧ g (vc cs (x w').1) = w' := by
  obtain ⟨q, he, hq⟩ := (CLDISC.oc_cov hM χ).isLocalHomeomorph e
  have hqe : ∀ e, q e = oc cs e := fun e => by rw [← hq]
  have h0 : q.symm (Γ w) = e := by rw [h.1, ← hqe]; exact q.left_inv he
  have hT : Γ w ∈ q.target := by rw [h.1, ← hqe]; exact q.map_source he
  have hc0 : ContinuousAt Γ w := hΓ.continuousAt (hN.mem_nhds hw)
  have hev : ∀ᶠ w' in 𝓝 w, w' ∈ N ∧ Γ w' ∈ q.target := (hN.eventually_mem hw).and (hc0.eventually (q.open_target.eventually_mem hT))
  have hcx : ∀ w', w' ∈ N ∧ Γ w' ∈ q.target → ContinuousAt (fun w => q.symm (Γ w)) w' := fun w' hw' => ContinuousAt.comp (f := Γ) (q.continuousAt_symm hw'.2) (hΓ.continuousAt (hN.mem_nhds hw'.1))
  have hx := hcx w ⟨hw, hT⟩
  have hx' : Tendsto (fun w => q.symm (Γ w)) (𝓝 w) (𝓝 e) := by rw [← h0]; exact hx
  refine ⟨fun w => q.symm (Γ w), h0, hx, ?_⟩
  have h2 : ∀ᶠ w' in 𝓝 w, CLMAXI.IsFrame cs χ g (q.symm (Γ w')) := hx'.eventually (CLMAXI.frame_ev h.2.1)
  have hp : Tendsto (fun w' => (w', q.symm (Γ w'))) (𝓝 w) (𝓝 (w, e)) := by rw [nhds_prod_eq]; exact tendsto_id.prodMk hx'
  have h3 := hp.eventually h.2.2.eventually_nhds
  filter_upwards [hev, h2, h3] with w' h4 h5 h6
  have h7 : Γ w' = oc cs (q.symm (Γ w')) := by rw [← hqe, q.right_inv h4.2]
  exact ⟨h7, ⟨h7, h5, h6⟩, h6.self_of_nhds h7⟩

/-- two frames of one flat map at one point give the same class -/
theorem cl_uniq (hM : IsIrreducible M) {Γ : (B → ℂ) → Orb cs} {N : Set (B → ℂ)} (hN : IsOpen N) (hΓ : ContinuousOn Γ N) {w : B → ℂ} (hw : w ∈ N) {e e' : Reg cs} {g g' : (B → ℂ) → B → ℂ} (h : TFrame cs χ Γ w e g) (h' : TFrame cs χ Γ w e' g')
    (hf : IsFr cs χ g e) (hf' : IsFr cs χ g' e') : cl cs χ (mkU cs χ e g hf) = cl cs χ (mkU cs χ e' g' hf') := by
  obtain ⟨a, ha⟩ := (oc_eq' cs).1 (h.1.symm.trans h'.1)
  refine (cl_eq cs).2 ⟨a, ?_⟩
  rw [smul_mk]
  refine (mkU_eq cs).2 ⟨ha, ?_⟩
  obtain ⟨x, hx0, hx, hev⟩ := loc_x cs hM hN hΓ hw h
  have hgw : g (vc cs e.1) = w := by have := hev.self_of_nhds.2.2; rwa [hx0] at this
  have hgc : Tendsto (fun e : Reg cs => g (vc cs e.1)) (𝓝 e) (𝓝 w) := by have := fr_cont cs h.2.1; rw [ContinuousAt, hgw] at this; exact this
  obtain ⟨H, hH, hHg⟩ := CLMAXI.frame_inv h.2.1
  have hs : ∀ᶠ e₁ in 𝓝 e, vc cs e₁.1 ∈ H.source := (CLRFUNIQ.vc_cont cs).continuousAt.eventually (H.open_source.eventually_mem hH)
  have hxt : Tendsto x (𝓝 w) (𝓝 e) := by have := hx; rwa [ContinuousAt, hx0] at this
  have key : ∀ᶠ e₁ in 𝓝 e, Γ (g (vc cs e₁.1)) = oc cs e₁ := by
    filter_upwards [hgc.eventually hev, hs, (hxt.comp hgc).eventually hs] with e₁ h1 h2 h3
    have h4 : x (g (vc cs e₁.1)) = e₁ := (vc_open cs).injective (H.injOn h3 h2 (by rw [hHg, hHg]; exact h1.2.2))
    rw [h1.1, h4]
  have hae : a⁻¹ • e = e' := by rw [← ha, inv_smul_smul]
  have hac : Tendsto (fun e₁ : Reg cs => (g (vc cs e₁.1), a⁻¹ • e₁)) (𝓝 e) (𝓝 (w, e')) := by
    rw [nhds_prod_eq]
    refine hgc.prodMk ?_
    have h1 : ContinuousAt (fun e₁ : Reg cs => a⁻¹ • e₁) e := (continuous_const_smul a⁻¹).continuousAt
    rwa [ContinuousAt, hae] at h1
  have h5 : ∀ᶠ e₁ in 𝓝 e, g' (wC cs a⁻¹ (CLMAXI.rv cs e₁)) = g (CLMAXI.rv cs e₁) := by
    filter_upwards [key, hac.eventually h'.2.2] with e₁ h1 h2
    have h3 := h2 (h1.trans ((oc_eq' cs).2 ⟨a, smul_inv_smul a e₁⟩))
    show g' (wC cs a⁻¹ (vc cs e₁.1)) = _
    rw [wC_vc]; exact h3
  have h6 := (CLMAXI.ev_iff (p := fun z => g' (wC cs a⁻¹ z) = g z)).1 h5
  rw [ha]; exact h6

/-- a flat map into the orbit space comes from a flat map into `U_A` -/
theorem up (hM : IsIrreducible M) [Nonempty (UT cs χ B)] {Γ : (B → ℂ) → Orb cs} {N : Set (B → ℂ)} (hN : IsOpen N) (hΓ : CLCROSS.FlatOn cs χ Γ N) :
    ∃ Φ : (B → ℂ) → UA cs χ B, IsFlatM cs χ N Φ ∧ ∀ w ∈ N, ∀ e g, TFrame cs χ Γ w e g → ∃ h, Φ w = cl cs χ (mkU cs χ e g h) := by
  classical
  have hex : ∀ w, ∃ u : UA cs χ B, w ∈ N → ∃ e g, TFrame cs χ Γ w e g ∧ ∃ h, u = cl cs χ (mkU cs χ e g h) := fun w => by
    by_cases hw : w ∈ N
    · obtain ⟨e, he⟩ := oc_surj cs (Γ w)
      obtain ⟨g, hg⟩ := hΓ.2 w hw e he.symm
      have h1 := FLISO1P.isFr_of_inv cs hg.2.1.1 hg.2.1.2
      exact ⟨cl cs χ (mkU cs χ e g h1), fun _ => ⟨e, g, hg, h1, rfl⟩⟩
    · exact ⟨cl cs χ (Classical.arbitrary _), fun h => absurd h hw⟩
  choose Φ hΦ using hex
  have hP : ∀ w ∈ N, ∀ e g, TFrame cs χ Γ w e g → ∃ h, Φ w = cl cs χ (mkU cs χ e g h) := fun w hw e g hg => by
    obtain ⟨e', g', hg', h', h1⟩ := hΦ w hw
    have h := FLISO1P.isFr_of_inv cs hg.2.1.1 hg.2.1.2
    exact ⟨h, by rw [h1]; exact cl_uniq cs hM hN hΓ.1 hw hg' hg h' h⟩
  refine ⟨Φ, ⟨fun w hw => ContinuousAt.continuousWithinAt ?_, fun w hw => ?_⟩, hP⟩
  · obtain ⟨e, g, hg, h, h1⟩ := hΦ w hw
    obtain ⟨x, hx0, hx, hev⟩ := loc_x cs hM hN hΓ.1 hw hg
    intro S hS
    rw [h1] at hS
    obtain ⟨T, hTS, hT, hmT⟩ := mem_nhds_iff.1 ((cl_cont cs).continuousAt.preimage_mem_nhds hS)
    have h2 : ∀ᶠ e' in 𝓝 e, ∀ h' : IsFr cs χ g e', mkU cs χ e' g h' ∈ T := hT e g h hmT
    have h3 : Tendsto x (𝓝 w) (𝓝 e) := by have := hx; rwa [ContinuousAt, hx0] at this
    show ∀ᶠ w' in 𝓝 w, Φ w' ∈ S
    filter_upwards [hev, h3.eventually h2, hN.eventually_mem hw] with w' h4 h5 h6
    obtain ⟨h7, h8⟩ := hP w' h6 _ _ h4.2.1
    rw [h8]; exact hTS (h5 h7)
  · obtain ⟨e, g, hg, h, h1⟩ := hΦ w hw
    obtain ⟨x, hx0, hx, hev⟩ := loc_x cs hM hN hΓ.1 hw hg
    have h2 := hev.self_of_nhds.2.2
    rw [hx0] at h2
    rw [h1]; exact h2
end Up

section Pf
open FLFP FLFACE
open CLENDS (al al_self wC_simple rf rf_apply rf_empty Dj_al al_re_cont tube_ne sol_an bd_of_cont al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR fd_an rf_real sol_dense log_const comp_fd)
open FLISO1P (isFr_of_inv isFr_lin kp mvR vc_mvR mvR_cont mvR_zero mvR_add mvR_smul hom_loc scF isFr_sc)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ}

theorem sc_smul (hM : IsIrreducible M) (t : ℂ) (g : W) (m : UT cs χ B) : scU cs hM t (g • m) = g • scU cs hM t m := by
  obtain ⟨e, f, h, rfl⟩ := mkU_surj cs m
  refine (mkU_eq cs).2 ⟨(mvR_smul cs g t e).symm, .of_forall fun z => funext fun a => ?_⟩
  show Complex.exp (kp cs χ * t) * f (wC cs g⁻¹ (Complex.exp (-t) • z)) a = Complex.exp (kp cs χ * t) * f (Complex.exp (-t) • wC cs g⁻¹ z) a
  rw [map_smul]

/-- the scaling on `U_A` -/
noncomputable def scA (hM : IsIrreducible M) (t : ℂ) : UA cs χ B → UA cs χ B := Quotient.map (scU cs hM t) fun m m' ⟨g, hg⟩ => ⟨g, by
  have h1 : g • m' = m := hg
  show g • scU cs hM t m' = scU cs hM t m
  rw [← sc_smul, h1]⟩

theorem scA_cl (hM : IsIrreducible M) (t : ℂ) (m : UT cs χ B) : scA cs χ hM t (cl cs χ m) = cl cs χ (scU cs hM t m) := rfl

theorem scA_cont (hM : IsIrreducible M) (t : ℂ) : Continuous (scA cs χ hM t) :=
  Continuous.quotient_map' ((sc_cont cs hM).comp (Continuous.prodMk_right t)) _

theorem val_scA (hM : IsIrreducible M) (t : ℂ) (u : UA cs χ B) : UA.val cs χ (scA cs χ hM t u) = Complex.exp (kp cs χ * t) • UA.val cs χ u := by
  obtain ⟨m, rfl⟩ := cl_surj cs u
  exact val_sc cs hM t m

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsSB cs χ ω p)

theorem turn_tube {x : B → ℝ} (hx : x ∈ oCh M) {θ : ℝ} (hθ : |θ| < Real.pi / 2) : Complex.exp ((θ : ℂ) * Complex.I) • re2c x ∈ tube M := fun j => by
  rw [map_smul, smul_eq_mul, pr_re2c, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_pos (hx j) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hθ))

include hp in
/-- turning the pair `(e, p^O)` inside the tube -/
theorem pt_turn {e : Reg cs} {m : UT cs χ B} (h : IsPt cs χ (pO χ p) e m) {t : ℂ} (ht : |t.im| < Real.pi) (h1 : vc cs e.1 ∈ tube M) (h2 : Complex.exp t • vc cs e.1 ∈ tube M) :
    IsPt cs χ (pO χ p) (mvR cs t e) (scU cs hM t m) := by
  obtain ⟨h3, rfl⟩ := h
  have hev : scF cs χ t (fun z j => pO χ p j z) =ᶠ[𝓝 (vc cs (mvR cs t e).1)] fun z j => pO χ p j z := by
    have hz0 : Complex.exp (-t) • vc cs (mvR cs t e).1 = vc cs e.1 := by rw [vc_mvR, smul_smul, ← Complex.exp_add]; simp
    have t1 : Tendsto (fun z : B → ℂ => Complex.exp (-t) • z) (𝓝 (vc cs (mvR cs t e).1)) (𝓝 (vc cs e.1)) := by rw [← hz0]; exact (continuous_const_smul _).tendsto _
    filter_upwards [isOpen_tube.mem_nhds (show vc cs (mvR cs t e).1 ∈ tube M by rw [vc_mvR]; exact h2), t1.eventually (isOpen_tube.mem_nhds h1)] with z hz hz'
    funext j
    have h4 := CLRK2HOL.hom_tube (cs := cs) (χ := χ) (s := t) (fun z hz => (hp.1 j).1 z hz) hz' (by rw [smul_smul, ← Complex.exp_add]; simpa using hz) ht
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul] at h4
    show Complex.exp (kp cs χ * t) * ((if χ.colour j = true then 1 else Complex.I) * p j (Complex.exp (-t) • z)) = (if χ.colour j = true then 1 else Complex.I) * p j z
    rw [h4, show CLRK2HOL.kap χ = kp cs χ from rfl]; ring
  exact ⟨isFr_congr cs hev (isFr_sc cs hM t h3), (mkU_eq cs).2 ⟨rfl, hev⟩⟩

include hM hω hp

theorem st_RH {x : B → ℝ} (hx : x ∈ oCh M) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < Real.pi / ((χ.order : ℝ) + 2)) : st χ p x ε ∈ RH B := by
  have hL : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  have h2 : ((χ.order : ℝ) + 2) / 2 * ε < Real.pi / 2 := by rw [lt_div_iff₀ hL] at h1; linarith
  have h3 : 0 < ((χ.order : ℝ) + 2) / 2 * ε := by positivity
  have h4 : ε < Real.pi / 2 := h1.trans_le (by
    refine div_le_div_of_nonneg_left Real.pi_pos.le two_pos ?_
    linarith [Nat.cast_nonneg (α := ℝ) χ.order])
  have he : Complex.exp (-(Complex.I * ε)) = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  intro j
  have hxc : x ∈ cCh M := fun j => (hx j).le
  have h5 : p j (Complex.exp (-(Complex.I * ε)) • re2c x) = Complex.exp (((-(((χ.order : ℝ) + 2) / 2 * ε) : ℝ) : ℂ) * Complex.I) * ((PP p x j : ℝ) : ℂ) := by
    rw [CLRK2HOL.hom_tube (cs := cs) (χ := χ) (fun z hz => (hp.1 j).1 z hz) (re2c_tube.2 hx) (by rw [he]; exact turn_tube hx (by rw [abs_neg, abs_of_pos h0]; exact h4)) (by simp [abs_of_pos h0]; linarith [Real.pi_pos]), edge_real cs χ hM hω hp hxc]
    congr 2; unfold CLRK2HOL.kap; push_cast; ring
  have hP := (PP_open cs χ hM hω hp hxc).1 hx j
  show 0 < ((if χ.colour j = true then 1 else Complex.I) * p j (Complex.exp (-(Complex.I * ε)) • re2c x)).re
  rw [h5, mul_comm (Complex.exp _)]
  split_ifs
  · rw [one_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact mul_pos hP (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)
  · rw [mul_left_comm, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
    exact mul_pos hP (Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [Real.pi_pos]))

theorem base_all (h2 : 2 ≤ Fintype.card B) : BaseAll cs χ p := by
  haveI := ut_t2 cs (χ := χ) (A := B) hM
  haveI := ua_t2 cs (χ := χ) (A := B) hM
  have hL : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  have hLc : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast hL.ne'
  obtain ⟨s, ed, hs, hed, hpe⟩ := hp.edge cs χ
  obtain ⟨Γ, hΓ, t, ht, x₀, hx₀, e₀, he₀, hT⟩ := ((CLBASE.unitProof_BASEALL B W M cs hM h2 χ ω hω).2 ed hed).1 s hs
  have hQ : CLORTH.QQ χ s ed = fun z j => pO χ p j z := by
    funext z j; show CLORTH.kc χ j * ((s j : ℂ) * ed j z) = (if χ.colour j = true then 1 else Complex.I) * p j z
    rw [hpe]; rfl
  rw [hQ] at hT
  -- the points `e^{iθ} x`
  have hreg : ∀ x ∈ oCh M, ∀ θ : ℝ, |θ| < Real.pi / 2 → ∃ e : Reg cs, vc cs e.1 = Complex.exp ((θ : ℂ) * Complex.I) • re2c x := fun x hx θ hθ =>
    CLRFUNIQ.reg_of cs fun b hb h => (re_pos cs hb (turn_tube hx hθ)).ne' (by rw [h, Complex.zero_re])
  have hfrO : ∀ {e : Reg cs}, vc cs e.1 ∈ tube M → IsFr cs χ (fun z j => pO χ p j z) e := fun {e} he => isFr_lin cs hM (Dg χ) (isFr_p cs χ hM hω hp he)
  haveI hneT : Nonempty (UT cs χ B) := by
    obtain ⟨e, he⟩ := hreg x₀ hx₀ 0 (by rw [abs_zero]; exact half_pos Real.pi_pos)
    exact ⟨mkU cs χ e _ (hfrO (by rw [he]; exact turn_tube hx₀ (by rw [abs_zero]; exact half_pos Real.pi_pos)))⟩
  have hHPo : IsOpen (HP B) := by
    have : HP B = ⋂ j, {w : B → ℂ | 0 < (w j).im} := by ext w; simp [REDUCE.HP]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply j))
  obtain ⟨Φ, hΦ, hΦT⟩ := up cs hM hHPo hΓ
  -- the turn by `-π/2`
  let T : ℂ := ((-(Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I
  have hTk : Complex.exp (kp cs χ * T) = -Complex.I := by
    have : kp cs χ * T = -(Real.pi / 2 * Complex.I) := by
      show ((χ.order : ℂ) + 2) / 2 * (((-(Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I) = _
      push_cast; field_simp
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hmap : ∀ w ∈ RH B, Complex.I • w ∈ HP B := fun w hw j => by
    show 0 < (Complex.I * w j).im
    rw [Complex.I_mul_im]; exact hw j
  let G : (B → ℂ) → UA cs χ B := fun w => scA cs χ hM T (Φ (Complex.I • w))
  have hG : IsFlatM cs χ (RH B) G := by
    refine ⟨(scA_cont cs χ hM T).comp_continuousOn (hΦ.1.comp (continuous_const_smul Complex.I).continuousOn hmap), fun w hw => ?_⟩
    show UA.val cs χ (scA cs χ hM T (Φ (Complex.I • w))) = w
    rw [val_scA, hΦ.2 _ (hmap w hw), hTk, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hπ2 : Real.pi / ((χ.order : ℝ) + 2) ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) χ.order])
  -- the connected space of the start points
  let X : Set ((B → ℝ) × ℝ) := oCh M ×ˢ Set.Ioo 0 (Real.pi / ((χ.order : ℝ) + 2))
  have hXc : IsPreconnected X := (CLCROSS.oCh_convex.isPreconnected).prod isPreconnected_Ioo
  have hθ : ∀ q ∈ X, |(-q.2)| < Real.pi / 2 := fun q hq => by rw [abs_neg, abs_of_pos hq.2.1]; exact hq.2.2.trans_le hπ2
  have hexp : ∀ ε : ℝ, Complex.exp (-(Complex.I * ε)) = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) := fun ε => by congr 1; push_cast; ring
  have hE : ∀ q : X, ∃ e : Reg cs, vc cs e.1 = Complex.exp (-(Complex.I * q.1.2)) • re2c q.1.1 := fun q => by rw [hexp]; exact hreg _ q.2.1 _ (hθ _ q.2)
  choose E hE using hE
  have hEt : ∀ q : X, vc cs (E q).1 ∈ tube M := fun q => by rw [hE, hexp]; exact turn_tube q.2.1 (hθ _ q.2)
  have hrc : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  have hEc : Continuous E := by
    rw [(vc_open cs).isInducing.continuous_iff]
    have h3 : Continuous fun q : X => Complex.exp (-(Complex.I * ((q.1.2 : ℝ) : ℂ))) • re2c q.1.1 := by
      have a1 : Continuous fun q : X => Complex.exp (-(Complex.I * ((q.1.2 : ℝ) : ℂ))) := by fun_prop
      have a2 : Continuous fun q : X => re2c q.1.1 := hrc.comp (continuous_fst.comp continuous_subtype_val)
      exact a1.smul a2
    exact h3.congr fun q => (hE q).symm
  let A₂ : X → UA cs χ B := fun q => cl cs χ (mkU cs χ (E q) _ (hfrO (hEt q)))
  have hA₂ : Continuous A₂ := (cl_cont cs).comp (sheet_cont cs hEc fun q => hfrO (hEt q))
  have hst : ∀ q : X, st χ p q.1.1 q.1.2 = UA.val cs χ (A₂ q) := fun q => by
    show _ = fun j => pO χ p j (vc cs (E q).1)
    rw [hE]; rfl
  have hstR : ∀ q : X, st χ p q.1.1 q.1.2 ∈ RH B := fun q => st_RH cs χ hM hω hp q.2.1 q.2.2.1 q.2.2.2
  have hstc : Continuous fun q : X => st χ p q.1.1 q.1.2 := by simp only [hst]; exact (uval_loc cs hM).continuous.comp hA₂

  have hκε : 2 * t / ((χ.order : ℝ) + 2) < Real.pi / ((χ.order : ℝ) + 2) := div_lt_div_of_pos_right (by linarith [ht.2]) hL
  have hκ0 : 0 < 2 * t / ((χ.order : ℝ) + 2) := by have := ht.1; positivity
  have hq₁ : (x₀, Real.pi / ((χ.order : ℝ) + 2) - 2 * t / ((χ.order : ℝ) + 2)) ∈ X := ⟨hx₀, sub_pos.2 hκε, sub_lt_self _ hκ0⟩
  let q₁ : X := ⟨_, hq₁⟩
  have he₀' : vc cs e₀.1 = Complex.exp (((2 * t / ((χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) • re2c x₀ := by
    rw [he₀]; congr 2; push_cast; ring
  have hta : |2 * t / ((χ.order : ℝ) + 2)| < Real.pi / 2 := by
    rw [abs_of_pos (by have := ht.1; positivity)]; exact hκε.trans_le hπ2
  have he₀t : vc cs e₀.1 ∈ tube M := by rw [he₀']; exact turn_tube hx₀ hta
  have hTe : Complex.exp T • vc cs e₀.1 = vc cs (E q₁).1 := by
    rw [hE, he₀', smul_smul, ← Complex.exp_add]
    congr 2
    show ((-(Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I + ((2 * t / ((χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I = -(Complex.I * ((Real.pi / ((χ.order : ℝ) + 2) - 2 * t / ((χ.order : ℝ) + 2) : ℝ) : ℂ))
    push_cast; ring
  have hTi : |T.im| < Real.pi := by
    have : T.im = -(Real.pi / ((χ.order : ℝ) + 2)) := by show (((-(Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I).im = _; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [this, abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hw₀ : (fun j => pO χ p j (vc cs e₀.1)) ∈ HP B := by
    -- the value at `e₀` is `i` times the value at the turned point
    have h3 : ∀ j, pO χ p j (vc cs (E q₁).1) = -Complex.I * pO χ p j (vc cs e₀.1) := fun j => by
      rw [← hTe]
      show (if χ.colour j = true then 1 else Complex.I) * p j (Complex.exp T • vc cs e₀.1) = -Complex.I * ((if χ.colour j = true then 1 else Complex.I) * p j (vc cs e₀.1))
      rw [CLRK2HOL.hom_tube (cs := cs) (χ := χ) (fun z hz => (hp.1 j).1 z hz) he₀t (by rw [hTe]; exact hEt q₁) hTi, show CLRK2HOL.kap χ = kp cs χ from rfl, hTk]; ring
    intro j
    have h4 := hstR q₁ j
    rw [hst] at h4
    have h5 : 0 < (pO χ p j (vc cs (E q₁).1)).re := h4
    rw [h3, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h5; exact h5
  obtain ⟨hf₀, hΦ₀⟩ := hΦT _ hw₀ e₀ _ hT
  have hG₁ : G (st χ p q₁.1.1 q₁.1.2) = A₂ q₁ := by
    have h3 : Complex.I • st χ p q₁.1.1 q₁.1.2 = fun j => pO χ p j (vc cs e₀.1) := by
      rw [hst]
      funext j
      show Complex.I * pO χ p j (vc cs (E q₁).1) = _
      rw [← hTe]
      show Complex.I * ((if χ.colour j = true then 1 else Complex.I) * p j (Complex.exp T • vc cs e₀.1)) = (if χ.colour j = true then 1 else Complex.I) * p j (vc cs e₀.1)
      rw [CLRK2HOL.hom_tube (cs := cs) (χ := χ) (fun z hz => (hp.1 j).1 z hz) he₀t (by rw [hTe]; exact hEt q₁) hTi, show CLRK2HOL.kap χ = kp cs χ from rfl, hTk]
      linear_combination (-((if χ.colour j = true then 1 else Complex.I) * p j (vc cs e₀.1))) * Complex.I_mul_I
    show scA cs χ hM T (Φ (Complex.I • st χ p q₁.1.1 q₁.1.2)) = _
    rw [h3, hΦ₀, scA_cl]
    obtain ⟨h4, h5⟩ := pt_turn cs χ hM hp ⟨hf₀, rfl⟩ hTi he₀t (by rw [hTe]; exact hEt q₁)
    rw [h5]
    exact congrArg (cl cs χ) ((mkU_eq cs).2 ⟨(vc_open cs).injective (by show vc cs (mvR cs T e₀).1 = _; rw [vc_mvR, hTe]), .rfl⟩)
  haveI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.1 hXc
  have hGA : (fun q : X => G (st χ p q.1.1 q.1.2)) = A₂ :=
    (T2Space.isSeparatedMap (UA.val cs χ (A := B))).eq_of_comp_eq (uval_loc cs hM).isLocallyInjective (hG.1.comp_continuous hstc hstR) hA₂
      (funext fun q => (hG.2 _ (hstR q)).trans (hst q)) q₁ hG₁
  refine ⟨G, ⟨hG, fun x hx ε h3 h4 => ⟨st_RH cs χ hM hω hp hx h3 h4, E ⟨(x, ε), hx, h3, h4⟩, hE _, _, ⟨hfrO (hEt _), rfl⟩, congrFun hGA ⟨(x, ε), hx, h3, h4⟩⟩⟩, fun G' hG' hS' => ?_⟩
  -- uniqueness
  have hconv : Convex ℝ (RH B) := by
    have : RH B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext w; simp [RH]
    rw [this]
    exact convex_iInter fun j => (convex_Ioi (0 : ℝ)).is_linear_preimage (f := fun w : B → ℂ => (w j).re) ⟨fun a b => by simp, fun a b => by simp⟩
  refine (T2Space.isSeparatedMap (UA.val cs χ (A := B))).eqOn_of_comp_eqOn (uval_loc cs hM).isLocallyInjective hconv.isPreconnected hG'.1 hG.1 (fun w hw => (hG'.2 w hw).trans (hG.2 w hw).symm) (hstR q₁) ?_
  obtain ⟨-, e, he, m, ⟨h3, rfl⟩, h4⟩ := hS' q₁.1.1 q₁.2.1 q₁.1.2 q₁.2.2.1 q₁.2.2.2
  rw [h4, hG₁]
  exact congrArg (cl cs χ) ((mkU_eq cs).2 ⟨(vc_open cs).injective (he.trans (hE q₁).symm), .rfl⟩)
end Pf
end FLBASE4
end

section
set_option linter.all false
open Topology Filter
namespace FLISO4
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL FLISO1

/-- the normalised functions `p_j` exist -/
theorem ex_p {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    ∃ p, FLFACE4.IsP cs χ ω p := by
  obtain ⟨e, he⟩ := (CLBASE.unitProof_BASEALL B W M cs hM h2 χ ω hω).1
  obtain ⟨d, hd, -⟩ := CLNUM.half_uniq hM h2 hω he
  obtain ⟨s, hs, hsd⟩ := CLNUM.num_all hM h2 hω he hd
  have hsc : ∀ j, (s j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hs j).ne'
  have hlin : ∀ {f : (B → ℂ) → ℂ} {z : B → ℂ} (c : ℂ), IsSol cs χ f z → IsSol cs χ (fun z => c * f z) z := fun {f z} c hf => by
    refine CLSOL.isSol_congr cs χ (Eventually.of_forall fun z => ?_) (CLSOL.isSol_lin cs χ hf hf c 0).1
    simp
  refine ⟨fun j z => (s j : ℂ) * e j z, ⟨fun j => ⟨fun z hz => hlin _ ((he.1 j).1 z hz), continuousOn_const.mul (he.1 j).2⟩, s, hs, fun i j => ?_⟩, fun j => if_pos rfl, fun t ht j k => ?_⟩
  · show (s j : ℂ) * e j (cv (ω i)) = _
    rw [he.2 i j]; split_ifs <;> simp
  · obtain ⟨F, h1, h3, h4⟩ := hd.2 t ht j k
    refine ⟨fun z => (s k : ℂ) * F z, fun z hz => hlin _ (h1 z hz), fun z hz hz' => ?_, fun z hz hz' => ?_⟩
    · show (s k : ℂ) * F z = (s k : ℂ) * e k z
      rw [h3 z hz hz']
    · show (s k : ℂ) * e k z + t * Complex.I * (FLFACE4.Gam M j k : ℝ) * ((s j : ℂ) * e j z) = (s k : ℂ) * F (wa cs (cs.simple j) z)
      rw [← h4 z hz hz']
      show _ = (s k : ℂ) * (e k z + t * Complex.I * d j k * e j z)
      have h5 : (s k : ℂ) * d j k = (FLFACE4.Gam M j k : ℝ) * s j := by
        unfold FLFACE4.Gam
        by_cases hjk : j = k
        · rw [if_pos hjk, hjk, hd.1 k]; simp
        · rw [if_neg hjk]; exact_mod_cast hsd j k hjk
      linear_combination (-(t * Complex.I * e j z)) * h5

def UNIT_FLISO4 : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∃ p, FLFACE4.IsP cs χ ω p) ∧
      ∀ p, FLFACE4.IsP cs χ ω p → FLFACE4.FaceAll cs χ p ∧ FLEND4.EndsAll cs χ p ∧ FLBASE4.BaseAll cs χ p) ∧
    FLPLANE4.PlaneAll cs χ ∧
    ∀ (A : Type) [Fintype A] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (A → ℂ) ≃ₜ V), ∃ (r : UT cs χ A → ℝ) (s : UT cs χ A → V → UT cs χ A),
      (∀ ξ, 0 < r ξ ∧ r ξ ≤ 1 ∧ FLSECT.Sec (fun m => L (UT.val cs χ m)) ξ (r ξ) (s ξ) ∧ ∀ ρ, ρ ≤ 1 → (∃ s', FLSECT.Sec (fun m => L (UT.val cs χ m)) ξ ρ s') → ρ ≤ r ξ) ∧
      (∀ ξ s', FLSECT.Sec (fun m => L (UT.val cs χ m)) ξ (r ξ) s' → Set.EqOn s' (s ξ) (Metric.ball (L (UT.val cs χ ξ)) (r ξ))) ∧
      Continuous r ∧ ContinuousOn (fun q : UT cs χ A × V => s q.1 q.2) {q | q.2 ∈ Metric.ball (L (UT.val cs χ q.1)) (r q.1)}) ∧
  FLRANK4.RankTwoAll

/-- Source: The statement is not a numbered one of the two present papers. It is a tool for the period
map of the paper on the geometry.

Hand proof: The theorem assembles seven theorems of this file. ex_p: the edge basis is multiplied by
positive numbers s_j such that the numbers of the half turns become 2 cos(pi/m_jk); this is possible
because the half-turn numbers d_jk satisfy s_k d_jk = 2 cos(pi/m_jk) s_j. sect_ut: the map that
sends a pair (point, frame) to its value is a local homeomorphism between suitable spaces. For such
a map the largest radius of a ball with a local inverse through the given point is a continuous
function, and the inverses depend continuously on the point. face_all: near an open face of the
chamber whose nodes K have one colour, p_k = (alpha_k,z)^2 u_k for k in K, and the other p_i are
holomorphic up to terms p_k log (alpha_k,z). With the square roots of the p_k, k in K, as
coordinates the Jacobian is not zero, and the lift near the face is found by inverting these
coordinates. ends_all: near each positive vector v the preceding statement gives a lift for small
lambda; two lifts agree because at lambda = i s both are the pair of the same point of the chamber,
and local lifts are glued to one with a continuous radius a(v). The large end is treated in the same
way with the face of the other colour, in the coordinate 1/conj(lambda) and after a scaling.
plane_all: this is the theorem on the slice by the plane of type I_2(h), rewritten for an
eigenvector that is not normalised; the two vectors differ by a positive factor. ranktwo_all: for
two nodes the normalised frame gives the lift, a logarithm of the scaling is chosen, and the
symmetry that exchanges the two nodes makes the two scalings equal. base_all: the flat map is
continued from the tube turned by small angles. Two continuations agree on the connected
intersection of their domains because they agree at one point and the map to the orbit space has
discrete fibres.

Fidelity: The formal statement was not compared with a printed text, because there is none in the
present papers. The text above is an outline for face_all and ends_all; their analytic estimates are
in the formal proof only. -/
theorem unitProof_FLISO4 : UNIT_FLISO4 := by
  refine ⟨fun B W _ _ M _ _ cs hM h2 χ => ⟨fun ω hω => ⟨ex_p cs χ hM h2 hω, fun p hp => ⟨FLFACE4.face_all cs χ hM hω hp, FLEND4.ends_all cs χ hM hω hp, FLBASE4.base_all cs χ hM hω hp.1 h2⟩⟩, FLPLANE4.plane_all cs χ hM h2, fun A _ V _ _ L => FLFP.sect_ut cs hM L⟩, FLRANK4.ranktwo_all⟩
end FLISO4
end
