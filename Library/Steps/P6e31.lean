/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6ju
public import Library.Steps.Sup1
public import Library.Steps.P6p34d

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6E31

open F1 F16 P6V P6HLAY
open scoped ModuleCat.Algebra

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

/-- The Euler pairing `<N, X>_h = sum_ij (dimv N)_i (dimv X)_j ev_ij` of two modules of the model. -/
def eulerPair (h : HerdModel χ) (N X : ModuleCat.{0} h.H) : ℤ :=
  ∑ i, ∑ j, (h.dimv N i : ℤ) * (h.dimv X j : ℤ) * h.ev i j

/-- `dim_k Hom(N, X)`. -/
noncomputable def homDim (h : HerdModel χ) (N X : ModuleCat.{0} h.H) : ℤ :=
  (Module.finrank h.k (N ⟶ X) : ℤ)

/-- `dim_k Ext^1(N, X) = dim_k Hom(N, X) - <N, X>_h` (the algebra is hereditary). -/
noncomputable def extDim (h : HerdModel χ) (N X : ModuleCat.{0} h.H) : ℤ :=
  homDim h N X - eulerPair h N X

/-- `D_h(N) = sum_i t_i (dimv N)_i alpha_i`: the dimension vector of `N` in the library scale. -/
noncomputable def Dh (h : HerdModel χ) (N : ModuleCat.{0} h.H) : B →₀ ℝ :=
  ∑ i, ((h.dimv N i : ℝ) * h.t i) • simpleRoot i

/-- (3.1): `2 s_b G(l_b, D_h N) = <N, X_b>_h` for every finite module `N` and every label `b`
(`X_b = M_b`, `s_b = lam b` for a module label; `X_b = I_(node b)[-1]`, `s_b = mu` for a last label). -/
def FACT31 (h : HerdModel χ) : Prop :=
  ∀ b ∈ aPos cs, ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
    (ModLab χ b →
      2 * h.lam b * F16.CoxeterMatrix.geometricForm M (lpt χ b) (Dh h N) = (eulerPair h N (h.Mo b) : ℝ)) ∧
    (LastLab χ b → ∀ μ : ℝ, 0 < μ → (∀ i, (h.dimv (h.Inj (h.node b)) i : ℝ) * h.t i = -(μ * dv χ b i)) →
      2 * μ * F16.CoxeterMatrix.geometricForm M (lpt χ b) (Dh h N) = -(eulerPair h N (h.Inj (h.node b)) : ℝ))

/-- (3.3): `2 (lam a) s_b [beta_a(l_b) - G(l_b, l_a)] = dim_k Hom(M_a, X_b[1])` for every module label `a` and every label `b`
(`dim_k Ext^1(M_a, M_b)` for a module label `b`, `dim_k Hom(M_a, I_(node b))` for a last label `b`). -/
def FACT33 (h : HerdModel χ) : Prop :=
  ∀ a, ModLab χ a → ∀ b ∈ aPos cs,
    (ModLab χ b →
      2 * h.lam a * h.lam b * (beta χ a b - F16.CoxeterMatrix.geometricForm M (lpt χ b) (lpt χ a))
        = (extDim h (h.Mo a) (h.Mo b) : ℝ)) ∧
    (LastLab χ b → ∀ μ : ℝ, 0 < μ → (∀ i, (h.dimv (h.Inj (h.node b)) i : ℝ) * h.t i = -(μ * dv χ b i)) →
      2 * h.lam a * μ * (beta χ a b - F16.CoxeterMatrix.geometricForm M (lpt χ b) (lpt χ a))
        = (homDim h (h.Mo a) (h.Inj (h.node b)) : ℝ))

/-- on every model of the hereditary algebra, the facts (3.1) and (3.3). -/
def UNIT_P6E31 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → ∀ (χ : Bicolouring cs) (h : HerdModel χ), FACT31 h ∧ FACT33 h

end P6E31

namespace HXP6E31Aux

open F1 F16 P6V P6HLAY P6E31 CategoryTheory
open scoped ModuleCat.Algebra

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem simple_finite (h : HerdModel χ) (i : B) : Module.Finite h.H (h.S i) := by
  let := h.simple_S i
  infer_instance

private theorem dimv_of_injective (h : HerdModel χ) {X Y : ModuleCat.{0} h.H}
    (hY : Module.Finite h.H Y) (f : X →ₗ[h.H] Y) (hf : Function.Injective f) (i : B) :
    h.dimv X i ≤ h.dimv Y i := by
  have hadd := h.dimv_add X Y (ModuleCat.of h.H (Y ⧸ LinearMap.range f)) hY f
    (LinearMap.range f).mkQ hf (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f)
  have hi := congrFun hadd i
  change h.dimv Y i = h.dimv X i + _ at hi
  omega

private theorem homDim_zero (h : HerdModel χ) {N X : ModuleCat.{0} h.H}
    (hz : HomZero N X) : homDim h N X = 0 := by
  let : Subsingleton (N ⟶ X) := ⟨fun f g => ModuleCat.hom_ext (by rw [hz f.hom, hz g.hom])⟩
  exact Int.natCast_eq_zero.mpr Module.finrank_zero_of_subsingleton

private theorem hom_simple_offdiag (h : HerdModel χ) {i j : B} (hij : i ≠ j) :
    HomZero (h.S i) (h.S j) := by
  let := h.simple_S i
  let := h.simple_S j
  intro f
  by_contra hf
  exact hij (h.inj_S i j ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).toModuleIso⟩)

private theorem hom_finrank (h : HerdModel χ) (N X : ModuleCat.{0} h.H) :
    Module.finrank h.k (N ⟶ X) = Module.finrank h.k (N →ₗ[h.H] X) :=
  (ModuleCat.homLinearEquiv (S := h.k)).finrank_eq

private theorem extDim_defect (h : HerdModel χ) {N X P : ModuleCat.{0} h.H}
    (hN : Module.Finite h.H N) (hX : Module.Finite h.H X)
    (hP : Module.Finite h.H P) (hp : Module.Projective h.H P)
    (g : P →ₗ[h.H] N) (hg : Function.Surjective g) :
    extDim h N X = (Module.finrank h.k (LinearMap.ker g →ₗ[h.H] X) : ℤ) -
      (Module.finrank h.k (LinearMap.range (LinearMap.lcomp h.k X (LinearMap.ker g).subtype)) : ℤ) := by
  let Q := ModuleCat.of h.H (LinearMap.ker g)
  let f : Q →ₗ[h.H] P := (LinearMap.ker g).subtype
  let u := LinearMap.lcomp h.k X g
  let v := LinearMap.lcomp h.k X f
  let : Module.Finite h.k X := Module.Finite.trans (R := h.k) h.H X
  let : Module.Finite h.k P := Module.Finite.trans (R := h.k) h.H P
  let : IsNoetherian h.H P :=
    isNoetherian_of_tower h.k (inferInstance : IsNoetherian h.k P)
  have hu : Function.Injective u := by
    intro x y hxy
    ext z
    obtain ⟨w, rfl⟩ := hg z
    exact DFunLike.congr_fun hxy w
  have huv : LinearMap.ker v = LinearMap.range u := by
    ext p
    constructor
    · intro hp
      have hker : LinearMap.ker g ≤ LinearMap.ker p := by
        intro x hx
        have hp' : v p = 0 := hp
        exact DFunLike.congr_fun hp' ⟨x, hx⟩
      exact ⟨g.liftOfSurjective hg ⟨p, hker⟩,
        LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hg hker⟩
    · rintro ⟨p', rfl⟩
      change v (u p') = 0
      apply LinearMap.ext
      intro w
      change p' (g w.1) = 0
      rw [show g w.1 = 0 from w.2, map_zero]
  have hv := v.finrank_range_add_finrank_ker
  rw [huv, LinearMap.finrank_range_of_inj hu] at hv
  have he := h.euler N X P Q hN hX hP (by infer_instance)
    hp (h.hered P (LinearMap.ker g)) f g
    Subtype.val_injective hg (LinearMap.exact_subtype_ker_map g)
  change _ - _ = eulerPair h N X at he
  rw [hom_finrank h P X, hom_finrank h Q X] at he
  unfold extDim homDim
  rw [hom_finrank h N X, ← he]
  change (Module.finrank h.k (N →ₗ[h.H] X) : ℤ) - _ =
    (Module.finrank h.k (Q →ₗ[h.H] X) : ℤ) - (Module.finrank h.k (LinearMap.range v) : ℤ)
  omega

private theorem extDim_free (h : HerdModel χ) {N X : ModuleCat.{0} h.H}
    (hN : Module.Finite h.H N) (hX : Module.Finite h.H X)
    {n : ℕ} (g : (Fin n → h.H) →ₗ[h.H] N) (hg : Function.Surjective g) :
    extDim h N X = (Module.finrank h.k (LinearMap.ker g →ₗ[h.H] X) : ℤ) -
      (Module.finrank h.k (LinearMap.range (LinearMap.lcomp h.k X (LinearMap.ker g).subtype)) : ℤ) :=
  extDim_defect (P := ModuleCat.of h.H (Fin n → h.H)) h hN hX inferInstance inferInstance g hg

theorem extDim_nonneg (h : HerdModel χ) {N X : ModuleCat.{0} h.H}
    (hN : Module.Finite h.H N) (hX : Module.Finite h.H X) : 0 ≤ extDim h N X := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' h.H N
  rw [extDim_free h hN hX g hg]
  let : Module.Finite h.k X := Module.Finite.trans (R := h.k) h.H X
  let : Module.Finite h.k (Fin n → h.H) := inferInstance
  let : Module.Finite h.k (LinearMap.ker g) :=
    inferInstanceAs (Module.Finite h.k ((LinearMap.ker g).restrictScalars h.k))
  let v := LinearMap.lcomp h.k X (LinearMap.ker g).subtype
  have hv : Module.finrank h.k v.range ≤ Module.finrank h.k (LinearMap.ker g →ₗ[h.H] X) :=
    LinearMap.finrank_le_finrank_of_injective (f := v.range.subtype) Subtype.val_injective
  exact sub_nonneg.mpr (by exact_mod_cast hv)

theorem eulerPair_of_injective (h : HerdModel χ) {N X : ModuleCat.{0} h.H}
    (hN : Module.Finite h.H N) (hX : Module.Finite h.H X) (hi : Module.Injective h.H X) :
    eulerPair h N X = homDim h N X := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' h.H N
  let v := LinearMap.lcomp h.k X (LinearMap.ker g).subtype
  have hv : Function.Surjective v :=
    fun p => Module.Injective.extension_property h.H X _ _
      (LinearMap.ker g).subtype Subtype.val_injective p
  have hr : LinearMap.range v = ⊤ := LinearMap.range_eq_top.mpr hv
  have he := extDim_free h hN hX g hg
  change extDim h N X = _ - (Module.finrank h.k (LinearMap.range v) : ℤ) at he
  rw [hr, finrank_top, sub_self] at he
  unfold extDim at he
  omega

private theorem euler_simple_left (h : HerdModel χ) (i : B) (X : ModuleCat.{0} h.H) :
    eulerPair h (h.S i) X = ∑ j, (h.dimv X j : ℤ) * h.ev i j := by
  classical
  simp [eulerPair, h.dimv_S, Pi.single_apply, eq_comm]

private theorem euler_simple (h : HerdModel χ) (i j : B) :
    eulerPair h (h.S i) (h.S j) = h.ev i j := by
  classical
  simp [euler_simple_left, h.dimv_S, Pi.single_apply, eq_comm]

theorem ev_offdiag_nonpos (h : HerdModel χ) {i j : B} (hij : i ≠ j) : h.ev i j ≤ 0 := by
  have hn := extDim_nonneg h (simple_finite h i) (simple_finite h j)
  rwa [extDim, homDim_zero h (hom_simple_offdiag h hij), euler_simple, zero_sub, neg_nonneg] at hn

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

omit [DecidableEq B] [Finite W] in
private theorem white_root {j : B} (hj : χ.colour j = false) :
    σ (χ.prod false) (simpleRoot j) = -simpleRoot j := by
  rw [F72.Prim.prod_eq_prodOn_univ]
  exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ j) hj

private theorem white_last {j : B} (hj : χ.colour j = false) : LastLab χ (simpleRoot j) := by
  refine ⟨(F44.Bridge.mem_aPos cs _).mpr (Or.inl ⟨Glue.simpleRoot_mem_roots cs j, ?_⟩), ?_⟩
  · intro k
    simp [simpleRoot, Finsupp.single_apply, apply_ite]
  · intro hp
    have hk := hp j
    rw [dv, white_root hj] at hk
    norm_num [Glue.simpleRoot_apply_self] at hk

private theorem ev_white_column (h : HerdModel χ) {i j : B} (hj : χ.colour j = false)
    (hij : i ≠ j) : h.ev i j = 0 := by
  let I := h.Inj (h.node (simpleRoot j))
  obtain ⟨μ, hμ, hd⟩ := h.dimv_Inj _ (white_last hj)
  have hz (k : B) (hk : k ≠ j) : h.dimv I k = 0 := by
    have he := hd k
    change (h.dimv I k : ℝ) * h.t k = _ at he
    rw [dv, white_root hj] at he
    simp [Finsupp.neg_apply, simpleRoot, Ne.symm hk] at he
    exact he.resolve_right (h.t_pos k).ne'
  have hj' : (h.dimv I j : ℤ) ≠ 0 := by
    have he := hd j
    rw [dv, white_root hj] at he
    simp [Finsupp.neg_apply, Glue.simpleRoot_apply_self] at he
    intro hz'
    have hz'' : (h.dimv I j : ℝ) = 0 := by exact_mod_cast hz'
    change (h.dimv I j : ℝ) * h.t j = μ at he
    rw [hz'', zero_mul] at he
    exact hμ.ne' he.symm
  have hHom : HomZero (h.S i) I := by
    let := h.simple_S i
    intro f
    by_contra hf
    have hle := dimv_of_injective h (h.fin_Inj _) f (LinearMap.injective_of_ne_zero hf) i
    change h.dimv (h.S i) i ≤ h.dimv I i at hle
    simp [h.dimv_S, hz i hij] at hle
  have he := eulerPair_of_injective h (simple_finite h i) (h.fin_Inj (h.node (simpleRoot j)))
    (h.injective_Inj _)
  change eulerPair h (h.S i) I = homDim h (h.S i) I at he
  rw [homDim_zero h hHom, euler_simple_left, Finset.sum_eq_single j] at he
  · exact (mul_eq_zero.mp he).resolve_left hj'
  · intro k _ hk
    simp [hz k hk]
  · simp

private theorem ev_diag (h : HerdModel χ) (i : B) : (h.ev i i : ℝ) = h.t i ^ 2 := by
  have hs := h.ev_sym i i
  rw [Int.cast_add, Glue.geometricForm_simpleRoot_self] at hs
  nlinarith

private theorem ev_black_row (h : HerdModel χ) {i j : B} (hi : χ.colour i = true)
    (hij : i ≠ j) : h.ev i j = 0 := by
  cases hj : χ.colour j
  · exact ev_white_column h hj hij
  · have hs := h.ev_sym i j
    rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hi.trans hj.symm), mul_zero] at hs
    have hz : h.ev i j + h.ev j i = 0 := by exact_mod_cast hs
    have h₁ := ev_offdiag_nonpos h hij
    have h₂ := ev_offdiag_nonpos h hij.symm
    omega

omit [Finite W] in
private theorem white_prod_coord (v : B →₀ ℝ) (i : B) :
    σ (χ.prod false) v i = v i - if χ.colour i = false then 2 * G (simpleRoot i) v else 0 := by
  rw [F44.Bridge.prod_apply, Finsupp.sub_apply, F72.Prim.sum_smul_simpleRoot_apply]
  simp

private theorem lpt_white (b : B →₀ ℝ) {i : B} (hi : χ.colour i = false) :
    2 * G (lpt χ b) (simpleRoot i) = 2 * G (simpleRoot i) (dv χ b) - dv χ b i := by
  have hback : σ (χ.prod false) (dv χ b) = b := by
    rw [dv, ← Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      Glue.geometricRepresentation_one_apply]
  have hc := white_prod_coord (χ := χ) (dv χ b) i
  rw [hback, ite_eq_left hi] at hc
  rw [lpt, F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false), white_root hi, map_neg,
    Glue.geometricForm_comm (xv χ b), (F44.form_xv cs χ b).1 i hi]
  linarith

private theorem lpt_black (b : B →₀ ℝ) {i : B} (hi : χ.colour i = true) :
    2 * G (lpt χ b) (simpleRoot i) = dv χ b i := by
  have hc := white_prod_coord (χ := χ) b i
  simp [hi] at hc
  rw [lpt, F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false),
    Glue.geometricForm_comm (xv χ b), (F44.form_xv cs χ b).2 i hi]
  exact (mul_div_cancel₀ _ (by norm_num)).trans hc.symm

theorem Dh_apply (h : HerdModel χ) (X : ModuleCat.{0} h.H) (i : B) :
    Dh h X i = (h.dimv X i : ℝ) * h.t i := by
  rw [Dh, F72.Prim.sum_smul_simpleRoot_apply, ite_eq_left (Finset.mem_univ i)]

theorem Dh_Mo (h : HerdModel χ) {a : B →₀ ℝ} (ha : ModLab χ a) :
    Dh h (h.Mo a) = h.lam a • dv χ a := by
  ext i
  rw [Dh_apply, Finsupp.smul_apply, smul_eq_mul, h.dimv_Mo a ha]

private theorem euler_row (h : HerdModel χ) (X : ModuleCat.{0} h.H) (b : B →₀ ℝ)
    (s : ℝ) (hd : ∀ j, (h.dimv X j : ℝ) * h.t j = s * dv χ b j) (i : B) :
    ∑ j, (h.dimv X j : ℝ) * (h.ev i j : ℝ) = 2 * s * h.t i * G (lpt χ b) (simpleRoot i) := by
  have hd' : Dh h X = s • dv χ b := Finsupp.ext fun j => (Dh_apply h X j).trans (hd j)
  have hdiag : (h.dimv X i : ℝ) * (h.ev i i : ℝ) = s * h.t i * dv χ b i := by
    rw [ev_diag]
    linear_combination h.t i * hd i
  cases hi : χ.colour i
  · have hcolumn : ∑ j, (h.dimv X j : ℝ) * (h.ev j i : ℝ) =
        s * h.t i * dv χ b i := by
      rw [Finset.sum_eq_single i, hdiag]
      · intro j _ hj
        simp [ev_white_column h hi hj]
      · simp
    have hsym : (∑ j, (h.dimv X j : ℝ) * (h.ev i j : ℝ)) +
        (∑ j, (h.dimv X j : ℝ) * (h.ev j i : ℝ)) = 2 * h.t i * G (simpleRoot i) (Dh h X) := by
      rw [← Finset.sum_add_distrib, Dh, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have he := h.ev_sym i j
      rw [Int.cast_add] at he
      rw [← mul_add, he, map_smul, smul_eq_mul]
      ring
    rw [hcolumn, hd', map_smul, smul_eq_mul] at hsym
    linear_combination hsym - s * h.t i * lpt_white b hi
  · rw [Finset.sum_eq_single i, hdiag]
    · linear_combination -s * h.t i * lpt_black b hi
    · intro j _ hj
      simp [ev_black_row h hi hj.symm]
    · simp

private theorem euler_real (h : HerdModel χ) (N X : ModuleCat.{0} h.H) (b : B →₀ ℝ)
    (s : ℝ) (hd : ∀ j, (h.dimv X j : ℝ) * h.t j = s * dv χ b j) :
    (eulerPair h N X : ℝ) = 2 * s * G (lpt χ b) (Dh h N) := by
  simp only [eulerPair, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Dh, map_sum,
    map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc, ← Finset.mul_sum, euler_row h X b s hd i]
  ring

theorem fact31 (h : HerdModel χ) : FACT31 h := by
  intro b _ N _
  constructor
  · intro hb
    exact (euler_real h N (h.Mo b) b (h.lam b) (h.dimv_Mo b hb)).symm
  · intro _ μ _ hd
    have he := euler_real h N (h.Inj (h.node b)) b (-μ) (by simpa [neg_mul] using hd)
    linarith

omit [DecidableEq B] in
private theorem column_data (hirr : IsIrreducible M) {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    col χ b ≤ χ.order + 1 ∧ b ∈ lev χ (col χ b) := by
  obtain ⟨p, ⟨hp, hbp⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 b hb
  exact ⟨(Nat.sInf_le (s := {j : ℕ | b ∈ lev χ j}) hbp).trans hp,
    Nat.sInf_mem (s := {j : ℕ | b ∈ lev χ j}) ⟨p, hbp⟩⟩

private theorem mod_column_lt (hirr : IsIrreducible M) {a : B →₀ ℝ} (ha : ModLab χ a) :
    col χ a < χ.order := by
  obtain ⟨hp, hal⟩ := column_data (χ := χ) hirr ha.1
  obtain ⟨hw, hb⟩ := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  by_contra! hc
  rcases (show col χ a = χ.order ∨ col χ a = χ.order + 1 by omega) with h | h
  · rw [h, hw] at hal
    obtain ⟨i, hi, rfl⟩ := hal
    exact (white_last hi).2 ha.2
  · rw [h, hb] at hal
    obtain ⟨i, hi, rfl⟩ := hal
    have hc' := white_prod_coord (χ := χ) (-simpleRoot i) i
    have hpos := ha.2 i
    change 0 ≤ σ (χ.prod false) (-simpleRoot i) i at hpos
    simp only [hi, Bool.true_eq_false, ite_false, sub_zero, Finsupp.neg_apply,
      Glue.simpleRoot_apply_self] at hc'
    linarith

private theorem mod_rot_col (hirr : IsIrreducible M) {a b : B →₀ ℝ}
    (ha : ModLab χ a) (hb : ModLab χ b) (hr : Rphi χ a = b) :
    col χ b = col χ a + 2 := by
  obtain ⟨hbl, hb'⟩ := column_data (χ := χ) hirr hb.1
  have hal := (column_data (χ := χ) hirr ha.1).2
  have hlt := mod_column_lt hirr ha
  have hr' := F72.Prim.Rphi_mem_lev χ hal
  rw [hr] at hr'
  exact F72.Lev.lev_unique cs hirr χ hb' hr' hbl (by omega)

private theorem pairing_sign (hirr : IsIrreducible M) {a b : B →₀ ℝ}
    (ha : ModLab χ a) (hb : b ∈ aPos cs) :
    (col χ b ≤ col χ a + 1 → 0 ≤ G (lpt χ b) (dv χ a)) ∧
    (col χ a + 1 ≤ col χ b → G (lpt χ b) (dv χ a) ≤ 0) := by
  obtain ⟨hbl, hb'⟩ := column_data (χ := χ) hirr hb
  have hal := (column_data (χ := χ) hirr ha.1).2
  simpa only [lpt, dv, Glue.geometricForm_geometricRepresentation] using
    HXSUP1Aux.pairing_sign hirr hal hb' (mod_column_lt hirr ha) hbl

private theorem beta_correction (hirr : IsIrreducible M) {a b : B →₀ ℝ}
    (ha : ModLab χ a) (hb : b ∈ aPos cs) :
    beta χ a b - G (lpt χ b) (lpt χ a) = max 0 (-G (lpt χ b) (dv χ a)) := by
  obtain ⟨hn, hp⟩ := pairing_sign hirr ha hb
  by_cases hfar : col χ a + 2 ≤ col χ b
  · have hlt := mod_column_lt hirr ha
    have hr := F48.Levels.Rphi_eq_of_mem_lev cs χ (F72.Rot.levelsL1_of cs hirr χ)
      (by omega : col χ a + 2 ≤ χ.order + 1) (column_data (χ := χ) hirr ha.1).2
    have hsub : σ (χ.prod true * χ.prod false) (xv χ a) = xv χ a - a := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact ((sub_eq_iff_eq_add).mp (F44.Bridge.xv_sub cs χ a)).symm
    have hl : lpt χ (Rphi χ a) = lpt χ a - dv χ a := by
      rw [lpt, hr, F44.Orth.xv_cox, hsub, map_sub]
      rfl
    rw [beta, ite_eq_left hfar, Glue.geometricForm_comm (lpt χ (Rphi χ a)), hl, map_sub,
      max_eq_right (neg_nonneg.mpr (hp (by omega)))]
    ring
  · rw [beta, ite_eq_right hfar, Glue.geometricForm_comm (lpt χ a), sub_self,
      max_eq_left (neg_nonpos.mpr (hn (by omega)))]

private theorem scaled_beta (h : HerdModel χ) (hirr : IsIrreducible M) {a b : B →₀ ℝ}
    (ha : ModLab χ a) (hb : b ∈ aPos cs) {s : ℝ} (hs : 0 ≤ s) :
    2 * h.lam a * s * (beta χ a b - G (lpt χ b) (lpt χ a)) =
      max 0 (-(2 * s * G (lpt χ b) (Dh h (h.Mo a)))) := by
  have hla := (h.lam_pos a ha).le
  rw [beta_correction hirr ha hb, mul_max_of_nonneg _ _ (by positivity), mul_zero, Dh_Mo h ha, map_smul,
    smul_eq_mul]
  congr 1
  ring

theorem fact33_last (h : HerdModel χ) (hirr : IsIrreducible M) {a b : B →₀ ℝ}
    (ha : ModLab χ a) (hb : LastLab χ b) (μ : ℝ) (hμ : 0 < μ)
    (hd : ∀ j, (h.dimv (h.Inj (h.node b)) j : ℝ) * h.t j = -(μ * dv χ b j)) :
    2 * h.lam a * μ * (beta χ a b - G (lpt χ b) (lpt χ a)) =
      (homDim h (h.Mo a) (h.Inj (h.node b)) : ℝ) := by
  have he := ((fact31 h) b hb.1 (h.Mo a) (h.fin_Mo a ha)).2 hb μ hμ hd
  rw [eulerPair_of_injective h (h.fin_Mo a ha) (h.fin_Inj _) (h.injective_Inj _)] at he
  rw [scaled_beta h hirr ha hb.1 hμ.le, he, neg_neg, max_eq_right]
  simp [homDim]

private theorem extends_kernel {R : Type} [Ring R] {N X : ModuleCat.{0} R}
    (he : ExtZero N X) {P : Type} [AddCommGroup P] [Module R P]
    {g : P →ₗ[R] N} (hg : Function.Surjective g) (f : g.ker →ₗ[R] X) :
    ∃ v : P →ₗ[R] X, v.comp g.ker.subtype = f := by
  let D := LinearMap.range (g.ker.subtype.prod (-f))
  let E := ModuleCat.of R ((P × X) ⧸ D)
  let left : P →ₗ[R] E := D.mkQ.comp (LinearMap.inl R P X)
  let right : X →ₗ[R] E := D.mkQ.comp (LinearMap.inr R P X)
  have hD : D ≤ (g.comp (LinearMap.fst R P X)).ker := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  let π : E →ₗ[R] N := D.liftQ _ hD
  have hm : Function.Injective right := by
    intro x y hxy
    change D.mkQ (0, x) = D.mkQ (0, y) at hxy
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hxy
    obtain ⟨z, hz⟩ := hxy
    have hzero : z = 0 := Subtype.ext (by simpa using congrArg Prod.fst hz)
    have hs : x - y = 0 := by simpa [hzero] using (congrArg Prod.snd hz).symm
    exact sub_eq_zero.mp hs
  have hs : Function.Surjective π := by
    intro x
    obtain ⟨p, rfl⟩ := hg x
    exact ⟨left p, rfl⟩
  have hex : Function.Exact right π := by
    intro e
    constructor
    · obtain ⟨⟨p, x⟩, rfl⟩ := D.mkQ_surjective e
      intro hp
      let z : g.ker := ⟨p, hp⟩
      refine ⟨x + f z, ?_⟩
      change D.mkQ (0, x + f z) = D.mkQ (p, x)
      symm
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z, by apply Prod.ext <;> simp [z]⟩
    · rintro ⟨x, rfl⟩
      exact map_zero g
  have hrel (z : g.ker) : left z = right (f z) := by
    change D.mkQ (z.1, 0) = D.mkQ (0, f z)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨z, by apply Prod.ext <;> simp⟩
  obtain ⟨r, hr⟩ := ((hex.split_tfae hm hs).out 1 2 rfl rfl).mp (he E right π hm hs hex)
  refine ⟨r.comp left, LinearMap.ext fun z => ?_⟩
  change r (left z) = f z
  rw [hrel]
  exact LinearMap.congr_fun hr (f z)

private theorem extDim_zero_of_extend (h : HerdModel χ) {N X P : ModuleCat.{0} h.H}
    (hN : Module.Finite h.H N) (hX : Module.Finite h.H X) (hP : Module.Finite h.H P)
    (hp : Module.Projective h.H P) {g : P →ₗ[h.H] N} (hg : Function.Surjective g)
    (he : ∀ f : g.ker →ₗ[h.H] X, ∃ v : P →ₗ[h.H] X, v.comp g.ker.subtype = f) :
    extDim h N X = 0 := by
  let v := LinearMap.lcomp h.k X g.ker.subtype
  have hv : Function.Surjective v := he
  have heq := extDim_defect h hN hX hP hp g hg
  change extDim h N X = _ - (Module.finrank h.k (LinearMap.range v) : ℤ) at heq
  rwa [LinearMap.range_eq_top.mpr hv, finrank_top, sub_self] at heq

private theorem extDim_zero_of_extZero (h : HerdModel χ) {N X : ModuleCat.{0} h.H}
    (hN : Module.Finite h.H N) (hX : Module.Finite h.H X) (he : ExtZero N X) :
    extDim h N X = 0 := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' h.H N
  exact extDim_zero_of_extend (P := ModuleCat.of h.H (Fin n → h.H)) h hN hX
    inferInstance inferInstance hg (extends_kernel he hg)

private theorem extZero_injective {R : Type} [Ring R] {N X : ModuleCat.{0} R}
    (hi : Module.Injective R X) : ExtZero N X := by
  intro E f g hf hg he
  exact ((he.split_tfae hf hg).out 2 1 rfl rfl).mp
    (Module.Injective.extension_property R X X E f hf LinearMap.id)

private theorem extDim_epimorphism (h : HerdModel χ) {X Y : ModuleCat.{0} h.H}
    (hX : Module.Finite h.H X) (hY : Module.Finite h.H Y) (he : ExtZero X X)
    (f : X →ₗ[h.H] Y) (hf : Function.Surjective f) : extDim h X Y = 0 := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' h.H X
  let : Module.Projective h.H g.ker := h.hered (Fin n → h.H) g.ker
  apply extDim_zero_of_extend (P := ModuleCat.of h.H (Fin n → h.H)) h hX hY
    inferInstance inferInstance hg
  intro p
  obtain ⟨q, hq⟩ := Module.projective_lifting_property f p hf
  obtain ⟨r, hr⟩ := extends_kernel he hg q
  exact ⟨f.comp r, by rw [LinearMap.comp_assoc, hr, hq]⟩

private theorem preimage_surj {R P Y : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Y] [Module R Y] (g : P →ₗ[R] Y) (hg : Function.Surjective g) (I : Submodule R Y) :
    Function.Surjective (g.restrict (p := I.comap g) (q := I) fun _ hx => hx) := by
  intro y
  obtain ⟨x, hx⟩ := hg y.1
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  change g x ∈ I
  rw [hx]
  exact y.property

private theorem extDim_monomorphism (h : HerdModel χ) {X Y : ModuleCat.{0} h.H}
    (hX : Module.Finite h.H X) (hY : Module.Finite h.H Y) (he : ExtZero Y Y)
    (f : X →ₗ[h.H] Y) (hf : Function.Injective f) : extDim h X Y = 0 := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' h.H Y
  let J := f.range.comap q
  let e := LinearEquiv.ofInjective f hf
  let g : J →ₗ[h.H] X := e.symm.toLinearMap.comp (q.restrict fun _ hx => hx)
  have hg : Function.Surjective g := e.symm.surjective.comp (preimage_surj q hq f.range)
  have hfg (x : J) : f (g x) = q x.1 := by
    change ((e (e.symm (q.restrict (p := J) (q := f.range) (fun _ hx => hx) x))) : Y) = q x.1
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hj : q.ker ≤ J := fun x hx => by
    change q x ∈ f.range
    rw [LinearMap.mem_ker.mp hx]
    exact f.range.zero_mem
  let incl : q.ker →ₗ[h.H] g.ker := (Submodule.inclusion hj).codRestrict g.ker (fun x => by
    apply LinearMap.mem_ker.mpr
    apply hf
    rw [hfg, map_zero]
    exact x.property)
  let : IsNoetherian h.H (Fin n → h.H) := isNoetherian_of_tower h.k
    (inferInstance : IsNoetherian h.k (Fin n → h.H))
  apply extDim_zero_of_extend (P := ModuleCat.of h.H J) h hX hY (by infer_instance)
    (h.hered (Fin n → h.H) J) (g := g) hg
  intro p
  obtain ⟨v, hv⟩ := extends_kernel he hq (p.comp incl)
  refine ⟨v.comp J.subtype, LinearMap.ext fun x => ?_⟩
  have hx : q x.1.1 = 0 := by rw [← hfg, LinearMap.mem_ker.mp x.property, map_zero]
  exact LinearMap.congr_fun hv ⟨x.1.1, hx⟩

private theorem fitting (h : HerdModel χ) {X : ModuleCat.{0} h.H}
    (hX : Module.Finite h.H X) (hi : IndecMod X) (f : Module.End h.H X) :
    IsNilpotent f ∨ Function.Bijective f := by
  let : Module.Finite h.k X := Module.Finite.trans (R := h.k) h.H X
  let : IsNoetherian h.H X := isNoetherian_of_tower h.k (inferInstance : IsNoetherian h.k X)
  let : IsArtinian h.H X := isArtinian_of_tower h.k (inferInstance : IsArtinian h.k X)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  have hc := hn (n + 1) (Nat.le_succ n)
  rcases hi.2 _ _ hc with hk | hr
  · have hs : LinearMap.range (f ^ (n + 1)) = ⊤ := by simpa [hk] using hc.sup_eq_top
    have hu := (Module.End.isUnit_iff (f ^ (n + 1))).mpr
      ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hs⟩
    exact Or.inr ((Module.End.isUnit_iff f).mp ((isUnit_pow_iff (Nat.succ_ne_zero n)).mp hu))
  · exact Or.inl ⟨n + 1, LinearMap.range_eq_bot.mp hr⟩

private theorem happel_ringel (h : HerdModel χ) {X Y : ModuleCat.{0} h.H}
    (hX : Module.Finite h.H X) (hY : Module.Finite h.H Y) (ix : IndecMod X) (iy : IndecMod Y)
    (he : ExtZero Y X) (f : X →ₗ[h.H] Y) (hf : f ≠ 0) :
    Function.Injective f ∨ Function.Surjective f := by
  by_cases hs : Function.Surjective f
  · exact Or.inr hs
  left
  by_contra hi
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' h.H Y
  let J := f.range.comap q
  let qJ : J →ₗ[h.H] f.range := q.restrict fun _ hx => hx
  have hsurj : Function.Surjective qJ := preimage_surj q hq f.range
  let : Module.Projective h.H J := h.hered (Fin n → h.H) J
  obtain ⟨r, hr⟩ := Module.projective_lifting_property f.rangeRestrict qJ f.surjective_rangeRestrict
  have hr' (z : J) : f (r z) = q z.1 := congrArg Subtype.val (LinearMap.congr_fun hr z)
  have hj : q.ker ≤ J := fun x hx => by
    change q x ∈ f.range
    rw [LinearMap.mem_ker.mp hx]
    exact f.range.zero_mem
  let k := Submodule.inclusion hj
  obtain ⟨v, hv⟩ := extends_kernel he hq (r.comp k)
  have hvker : q.ker ≤ (f.comp v).ker := by
    intro x hx
    have hv' : v x = r (k ⟨x, hx⟩) := LinearMap.congr_fun hv ⟨x, hx⟩
    exact (congrArg f hv').trans ((hr' (k ⟨x, hx⟩)).trans hx)
  let u : Module.End h.H Y := q.liftOfSurjective hq ⟨f.comp v, hvker⟩
  have hu (x : Fin n → h.H) : u (q x) = f (v x) := LinearMap.equivOfSurjective_apply hq hvker
  have hu_not : ¬ Function.Surjective u := by
    intro hh
    apply hs
    intro y
    obtain ⟨z, rfl⟩ := hh y
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨v x, (hu x).symm⟩
  have hnil := (fitting h hY iy u).resolve_right (fun hu' => hu_not hu'.2)
  have hu' : IsUnit (1 - u) := hnil.isUnit_one_sub
  let rv := r - v.comp J.subtype
  have hrv : qJ.ker ≤ rv.ker := by
    intro x hx
    have hx' : q x.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hv' : v x.1 = r x := LinearMap.congr_fun hv ⟨x.1, hx'⟩
    exact sub_eq_zero.mpr hv'.symm
  let t : f.range →ₗ[h.H] X := qJ.liftOfSurjective hsurj ⟨rv, hrv⟩
  let w : Module.End h.H X := t.comp f.rangeRestrict
  have hw (x : X) : f (w x) = (1 - u) (f x) := by
    obtain ⟨z, hz⟩ := hsurj (f.rangeRestrict x)
    have hz' : q z.1 = f x := congrArg Subtype.val hz
    have ht : t (qJ z) = rv z := LinearMap.equivOfSurjective_apply hsurj hrv
    change f (t (f.rangeRestrict x)) = f x - u (f x)
    rw [← hz, ht]
    change f (r z - v z.1) = f x - u (f x)
    rw [map_sub, hr', ← hu, hz']
  have hwn := (fitting h hX ix w).resolve_right (fun hb => hi (fun _ _ heq =>
    hb.1 (congrArg t (Subtype.ext heq))))
  obtain ⟨m, hm⟩ := hwn
  have hpow (j : ℕ) (x : X) : f ((w ^ j) x) = ((1 - u) ^ j) (f x) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, hw, ih, Module.End.mul_apply]
  have hinj := ((Module.End.isUnit_iff ((1 - u) ^ m)).mp (hu'.pow m)).1
  apply hf
  apply LinearMap.ext
  intro x
  apply hinj
  simp only [← hpow, hm, LinearMap.zero_apply, map_zero]

private theorem homDim_pos (h : HerdModel χ) {X Y : ModuleCat.{0} h.H}
    (hX : Module.Finite h.H X) (hY : Module.Finite h.H Y)
    (f : X →ₗ[h.H] Y) (hf : f ≠ 0) : 0 < homDim h X Y := by
  let : Module.Finite h.k X := Module.Finite.trans (R := h.k) h.H X
  let : Module.Finite h.k Y := Module.Finite.trans (R := h.k) h.H Y
  have hp : 0 < Module.finrank h.k (X →ₗ[h.H] Y) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩
  unfold homDim
  rw [hom_finrank h X Y]
  exact_mod_cast hp

theorem hom_from_earlier (h : HerdModel χ) (hirr : IsIrreducible M)
    {a b : B →₀ ℝ} (ha : ModLab χ a) (hb : ModLab χ b) (hab : col χ a < col χ b) :
    HomZero (h.Mo a) (h.Mo b) := by
  suffices aux : ∀ n (a b : B →₀ ℝ), col χ a = n → ModLab χ a → ModLab χ b →
      col χ a < col χ b → HomZero (h.Mo a) (h.Mo b) from aux _ a b rfl ha hb hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hcol ha hb hab f
    by_contra hf
    have hfa := h.fin_Mo a ha
    have hfb := h.fin_Mo b hb
    have hrev : ExtZero (h.Mo b) (h.Mo a) := by
      by_cases hprev : ∃ c, ModLab χ c ∧ Rphi χ c = a
      · obtain ⟨c, hc, hca⟩ := hprev
        have hcolc := mod_rot_col hirr hc ha hca
        exact (h.translate c a hc ha hca (h.Mo b) hfb).mpr
          (ih (col χ c) (by omega) c b rfl hc hb (by omega))
      · exact extZero_injective (h.injective_of_first a ha hprev)
    have hext : extDim h (h.Mo a) (h.Mo b) = 0 := by
      rcases happel_ringel h hfa hfb (h.indec_Mo a ha) (h.indec_Mo b hb) hrev f hf with hm | hm
      · exact extDim_monomorphism h hfa hfb (h.rigid b hb) f hm
      · exact extDim_epimorphism h hfa hfb (h.rigid a ha) f hm
    have hnonpos := (pairing_sign hirr ha hb.1).2 (by omega)
    have he := ((fact31 h) b hb.1 (h.Mo a) hfa).1 hb
    rw [Dh_Mo h ha, map_smul, smul_eq_mul] at he
    have hn : (eulerPair h (h.Mo a) (h.Mo b) : ℝ) ≤ 0 := by
      rw [← he]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (h.lam_pos b hb).le)
        (mul_nonpos_of_nonneg_of_nonpos (h.lam_pos a ha).le hnonpos)
    have hn' : eulerPair h (h.Mo a) (h.Mo b) ≤ 0 := by exact_mod_cast hn
    have hpos := homDim_pos h hfa hfb f hf
    unfold extDim at hext
    omega

private theorem extZero_near (h : HerdModel χ) (hirr : IsIrreducible M) {a b : B →₀ ℝ}
    (ha : ModLab χ a) (hb : ModLab χ b) (hnear : col χ b ≤ col χ a + 1) :
    ExtZero (h.Mo a) (h.Mo b) := by
  by_cases hprev : ∃ c, ModLab χ c ∧ Rphi χ c = b
  · obtain ⟨c, hc, hcb⟩ := hprev
    have hcolc := mod_rot_col hirr hc hb hcb
    exact (h.translate c b hc hb hcb (h.Mo a) (h.fin_Mo a ha)).mpr
      (hom_from_earlier h hirr hc ha (by omega))
  · exact extZero_injective (h.injective_of_first b hb hprev)

theorem fact33_mod (h : HerdModel χ) (hirr : IsIrreducible M) {a b : B →₀ ℝ}
    (ha : ModLab χ a) (hb : ModLab χ b) :
    2 * h.lam a * h.lam b * (beta χ a b - G (lpt χ b) (lpt χ a)) =
      (extDim h (h.Mo a) (h.Mo b) : ℝ) := by
  have hfa := h.fin_Mo a ha
  have hfb := h.fin_Mo b hb
  have he := ((fact31 h) b hb.1 (h.Mo a) hfa).1 hb
  rw [scaled_beta h hirr ha hb.1 (h.lam_pos b hb).le, he]
  by_cases hfar : col χ a + 2 ≤ col χ b
  · have hz := homDim_zero h (hom_from_earlier h hirr ha hb (by omega))
    have hExt := extDim_nonneg h hfa hfb
    unfold extDim at hExt ⊢
    rw [hz, zero_sub] at hExt ⊢
    rw [Int.cast_neg, max_eq_right]
    exact_mod_cast hExt
  · have hz := extDim_zero_of_extZero h hfa hfb (extZero_near h hirr ha hb (by omega))
    have hn : 0 ≤ eulerPair h (h.Mo a) (h.Mo b) := by
      unfold extDim at hz
      have hp : 0 ≤ homDim h (h.Mo a) (h.Mo b) := by simp [homDim]
      omega
    rw [hz, Int.cast_zero, max_eq_left (neg_nonpos.mpr (by exact_mod_cast hn))]

end HXP6E31Aux

theorem P6E31.unitProof_P6E31 : P6E31.UNIT_P6E31 := by
  intro B W _ _ M _ _ cs hirr hcr χ h
  constructor
  · exact HXP6E31Aux.fact31 h
  · unfold P6E31.FACT33
    intro a ha b hb
    constructor
    · exact fun hb' => HXP6E31Aux.fact33_mod h hirr ha hb'
    · exact fun hb' => HXP6E31Aux.fact33_last h hirr ha hb'
