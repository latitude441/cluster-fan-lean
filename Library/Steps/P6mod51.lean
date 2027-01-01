/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6p34d
public import Library.Steps.P6dom
public import Library.Steps.Sup1
public import Library.Steps.P6herdfull
public import Library.Steps.P6e31

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false

namespace P6MOD51W

open F1 F16 P6V

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] Classical.propDecidable

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M

section Wall
local notation "V" => (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "L" => lpt χ

private theorem cluster_of_full_face {C : Finset V} (hC : C ∈ gammaC χ)
    (hcard : C.card = Fintype.card B) : C ∈ clusters χ := by
  apply HXP6S3Aux.mem_clusters_iff.mpr
  exact ⟨hC, fun E hE hCE => Finset.eq_of_subset_of_card_le hCE
    (hcard ▸ (F60.gamma_pure cs χ E hE).1)⟩

private theorem wall_at_label {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ C) :
    ∃ D ∈ clusters χ, ∃ r : V, IsWall χ C D r ∧ C \ D = {a} := by
  classical
  have hface := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hcard := HXP6S3Aux.card_of_mem_clusters hC
  let S := C.erase a
  have hS : S ∈ gammaC χ :=
    (F16.CpfApi.gammaC_isComplex cs χ).2 C hface S (Finset.erase_subset a C)
  have hScard : S.card + 1 = Fintype.card B := by
    dsimp [S]
    have he := Finset.card_erase_of_mem ha
    have hp := Finset.card_pos.mpr (show C.Nonempty from ⟨a, ha⟩)
    omega
  let U := (gammaC χ).filter (fun E => S ⊆ E ∧ E.card = Fintype.card B)
  have hU : U.card = 2 := by
    dsimp only [U]
    convert F60.gamma_ridge2 cs χ S hS hScard using 2
  have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hface, Finset.erase_subset a C, hcard⟩
  have hE : (U.erase C).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hCU, hU]
    decide
  obtain ⟨D, hD⟩ := hE
  obtain ⟨hDC, hDU⟩ := Finset.mem_erase.mp hD
  obtain ⟨hDF, hSD, hDc⟩ := Finset.mem_filter.mp hDU
  have haD : a ∉ D := by
    intro haD
    apply hDC
    symm
    apply Finset.eq_of_subset_of_card_le _ (hDc.trans hcard.symm).le
    rw [← Finset.insert_erase ha]
    exact Finset.insert_subset haD hSD
  have hcap : C ∩ D = S := by
    ext b
    rw [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hbC, hbD⟩ => ⟨fun he => haD (he ▸ hbD), hbC⟩,
      fun ⟨hne, hbC⟩ => ⟨hbC, hSD (Finset.mem_erase.mpr ⟨hne, hbC⟩)⟩⟩
  have hoff : C \ D = {a} := by
    ext b
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hbC, hbD⟩
      exact by_contra fun hne => hbD (hSD (Finset.mem_erase.mpr ⟨hne, hbC⟩))
    · rintro rfl
      exact ⟨ha, haD⟩
  obtain ⟨t, ht, hfix⟩ := (F60.cluster_stab cs χ C hface hcard).2 a ha
  let u := χ.prod false
  obtain ⟨r, ⟨hr, hrt⟩, _⟩ :=
    (F16.Glue.rootReflection_bijective cs).2 (u * t * u⁻¹) (ht.conj u)
  refine ⟨D, cluster_of_full_face hDF hDc, r, ⟨hDC.symm, ?_, hr, ?_⟩, hoff⟩
  · calc
      (C ∩ D).card + 1 = S.card + 1 := congrArg (fun E : Finset V => E.card + 1) hcap
      _ = C.card := hScard.trans hcard.symm
  · intro b hb
    have hbe : b ∈ C.erase a := by
      change b ∈ S
      rw [← hcap]
      exact hb
    have hx := (hfix t).2 (Or.inr rfl) b hbe
    have hfb : σ (u * t * u⁻¹) (L b) = L b := by
      change σ (u * t * u⁻¹) (σ u (xv χ b)) = _
      simp only [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply, hx]
      rfl
    obtain ⟨w, i, hir, he⟩ := hrt
    rw [he, Glue.geometricRepresentation_conj_apply, hir, sub_eq_self] at hfb
    have hre := Glue.root_ne_zero cs hr.1
    exact (Glue.geometricForm_comm _ _).trans
      ((mul_eq_zero.mp ((smul_eq_zero.mp hfb).resolve_right hre)).resolve_left (by norm_num))

end Wall

/-- The wall root opposite to a label of `K` pairs positively with it. -/
theorem K_wall {C0 : Finset (B →₀ ℝ)} {k : B →₀ ℝ} (hk : k ∈ P6DOM.Kset χ C0) :
    ∃ D ∈ clusters χ, ∃ r : B →₀ ℝ, IsWall χ C0 D r ∧ k ∉ D ∧ 0 < G r (lpt χ k) :=
  (Finset.mem_filter.mp hk).2

theorem wall_data {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ) {b : B →₀ ℝ} (hb : b ∈ C0) :
    ∃ D ∈ clusters χ, ∃ r : B →₀ ℝ, IsWall χ C0 D r ∧ b ∉ D := by
  obtain ⟨D, hD, r, hw, hdiff⟩ := wall_at_label h0 hb
  refine ⟨D, hD, r, hw, ?_⟩
  have : b ∈ C0 \ D := by rw [hdiff]; exact Finset.mem_singleton_self b
  exact (Finset.mem_sdiff.mp this).2

theorem wall_perp {C0 D : Finset (B →₀ ℝ)} {r k b : B →₀ ℝ} (hw : IsWall χ C0 D r)
    (hk : k ∈ C0) (hkD : k ∉ D) (hb : b ∈ C0) (hbk : b ≠ k) : b ∈ D ∧ G (lpt χ b) r = 0 := by
  have hsub : C0 ∩ D ⊆ C0.erase k := fun x hx =>
    Finset.mem_erase.mpr ⟨fun e => hkD (e ▸ (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩
  have heq : C0 ∩ D = C0.erase k := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have h1 := Finset.card_erase_of_mem hk
    have h2 := hw.2.1
    omega
  have hbi : b ∈ C0 ∩ D := by rw [heq]; exact Finset.mem_erase.mpr ⟨hbk, hb⟩
  exact ⟨(Finset.mem_inter.mp hbi).2, hw.2.2.2 b hbi⟩

end P6MOD51W

/-!
## Displays (5.1) to (5.4) of the earlier paper on twisted integral duality as module statements
-/

open private HXP6E31Aux.extDim_zero_of_extZero HXP6E31Aux.homDim_zero HXP6E31Aux.euler_row from Library.Steps.P6e31

namespace P6MOD51

open F1 F16 P6V P6HLAY P6P34 P6E31 HXP6E31Aux P6MOD51W CategoryTheory
open scoped ModuleCat.Algebra
open Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M

/-! ### The statements -/

/-- `f : M → ⊕_(k ∈ U) M_k^(n k)` is a left `add M_U`-approximation: every map `M → M_k` (`k ∈ U`) factors through `f`. -/
def IsLeftApprox (h : HerdModel χ) (U : Finset (B →₀ ℝ)) (X : ModuleCat.{0} h.H) (n : (B →₀ ℝ) → ℕ)
    (f : X →ₗ[h.H] ((k : U) → Fin (n k.1) → h.Mo k.1)) : Prop :=
  ∀ k ∈ U, ∀ g : X →ₗ[h.H] h.Mo k,
    ∃ φ : ((k : U) → Fin (n k.1) → h.Mo k.1) →ₗ[h.H] h.Mo k, φ.comp f = g

/-- Display (5.1): -/
def EQ51 (h : HerdModel χ) (C0 : Finset (B →₀ ℝ)) : Prop :=
  (∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (TCl h C0 N ↔ TCl h (P6DOM.Kset χ C0) N)) ∧
  (∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (InF h C0 N ↔ SubU h (modC χ (P6DOM.Kset χ C0)) N)) ∧
  (∀ C ∈ clusters χ,
    (∀ k ∈ P6DOM.Kset χ C0, ModLab χ k → torRad h C (h.Mo k) = ⊥) ↔
      (∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → TCl h C N → TCl h C0 N))

/-- Display (5.2): for a label `a ∉ K` compatible with `K`: -/
def EQ52 (h : HerdModel χ) (C0 : Finset (B →₀ ℝ)) : Prop :=
  ∀ a ∈ aPos cs, a ∉ P6DOM.Kset χ C0 → insert a (P6DOM.Kset χ C0) ∈ gammaC χ →
    (ModLab χ a → (a ∈ C0 ↔ torRad h C0 (h.Mo a) = ⊥)) ∧ (LastLab χ a → a ∈ C0)

/-- Display (5.3): a left `add M_K`-approximation `f` of `M_a` exists; every one has kernel `t M_a`, and for every cluster `C`,
`dimv t_C M_a ≤ dimv t M_a + ∑_k n_ak dimv t_C M_k`. -/
def EQ53 (h : HerdModel χ) (C0 : Finset (B →₀ ℝ)) : Prop :=
  ∀ a, ModLab χ a →
    (∃ (n : (B →₀ ℝ) → ℕ)
        (f : h.Mo a →ₗ[h.H] ((k : modC χ (P6DOM.Kset χ C0)) → Fin (n k.1) → h.Mo k.1)),
      IsLeftApprox h (modC χ (P6DOM.Kset χ C0)) (h.Mo a) n f) ∧
    (∀ (n : (B →₀ ℝ) → ℕ)
        (f : h.Mo a →ₗ[h.H] ((k : modC χ (P6DOM.Kset χ C0)) → Fin (n k.1) → h.Mo k.1)),
      IsLeftApprox h (modC χ (P6DOM.Kset χ C0)) (h.Mo a) n f →
        LinearMap.ker f = torRad h C0 (h.Mo a) ∧
        ∀ C ∈ clusters χ, ∀ i : B,
          h.dimv (ModuleCat.of h.H (torRad h C (h.Mo a))) i ≤
            h.dimv (ModuleCat.of h.H (torRad h C0 (h.Mo a))) i +
              ∑ k ∈ modC χ (P6DOM.Kset χ C0), n k * h.dimv (ModuleCat.of h.H (torRad h C (h.Mo k))) i)

/-- Display (5.4):  In the library scale: -/
def EQ54 (h : HerdModel χ) (C0 : Finset (B →₀ ℝ)) : Prop :=
  ∀ a, ModLab χ a → a ∉ C0 → ∀ (n : (B →₀ ℝ) → ℕ)
    (f : h.Mo a →ₗ[h.H] ((k : modC χ (P6DOM.Kset χ C0)) → Fin (n k.1) → h.Mo k.1)),
    IsLeftApprox h (modC χ (P6DOM.Kset χ C0)) (h.Mo a) n f → Function.Surjective f →
      (∃ y : (B →₀ ℝ) → ℝ, gvec h C0 a = ∑ b ∈ C0, y b • lpt χ b) ∧
      ∀ y : (B →₀ ℝ) → ℝ, gvec h C0 a = ∑ b ∈ C0, y b • lpt χ b →
        ∀ k ∈ modC χ (P6DOM.Kset χ C0), (n k : ℝ) * h.lam k ≤ h.lam a * y k

/-- The four displays, for every finite irreducible Coxeter system, bicolouring, model and cluster. -/
def UNIT_P6MOD51 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (h : HerdModel χ), ∀ C0 ∈ clusters χ,
      EQ51 h C0 ∧ EQ52 h C0 ∧ EQ53 h C0 ∧ EQ54 h C0

/-! ### Modules of the model -/

variable (h : HerdModel χ)

private theorem noeth (N : ModuleCat.{0} h.H) [Module.Finite h.H N] : IsNoetherian h.H N := by
  let _ : Module.Finite h.k N := Module.Finite.trans h.H N
  exact isNoetherian_of_tower h.k inferInstance

private theorem finSub (N : ModuleCat.{0} h.H) [Module.Finite h.H N] (Q : Submodule h.H N) :
    Module.Finite h.H (ModuleCat.of h.H Q) := by
  let _ := noeth h N
  change Module.Finite h.H Q
  infer_instance

private theorem finQuot (N : ModuleCat.{0} h.H) [Module.Finite h.H N] (Q : Submodule h.H N) :
    Module.Finite h.H (ModuleCat.of h.H (N ⧸ Q)) :=
  Module.Finite.of_surjective Q.mkQ Q.mkQ_surjective

private theorem dimv_subsing (X : ModuleCat.{0} h.H) [Subsingleton X] (i : B) : h.dimv X i = 0 := by
  have hf : Module.Finite h.H X := inferInstance
  have e := h.dimv_add X X X hf (0 : X →ₗ[h.H] X) (0 : X →ₗ[h.H] X)
    (fun a b _ => Subsingleton.elim a b) (fun b => ⟨b, Subsingleton.elim _ _⟩)
    (fun y => ⟨fun _ => ⟨y, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩)
  have := congrFun e i
  simp only [Pi.add_apply] at this
  omega

private theorem dimv_split {X Y Z : ModuleCat.{0} h.H} [Module.Finite h.H Y] (f : X →ₗ[h.H] Y) (g : Y →ₗ[h.H] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g) (i : B) :
    h.dimv Y i = h.dimv X i + h.dimv Z i := by
  have := congrFun (h.dimv_add X Y Z inferInstance f g hf hg he) i
  simpa only [Pi.add_apply] using this

/-- Rank-nullity for dimension vectors. -/
private theorem dimv_ker_range {X Y : ModuleCat.{0} h.H} [Module.Finite h.H X] (f : X →ₗ[h.H] Y)
    (hf : Function.Surjective f) (i : B) :
    h.dimv X i = h.dimv (ModuleCat.of h.H (LinearMap.ker f)) i + h.dimv Y i :=
  dimv_split h (X := ModuleCat.of h.H (LinearMap.ker f)) (LinearMap.ker f).subtype f
    (LinearMap.ker f).subtype_injective hf f.exact_subtype_ker_map i

private theorem dimv_le_of_injective {X Y : ModuleCat.{0} h.H} [Module.Finite h.H Y] (f : X →ₗ[h.H] Y)
    (hf : Function.Injective f) (i : B) : h.dimv X i ≤ h.dimv Y i := by
  have e := dimv_split h (X := X) (Y := Y) (Z := ModuleCat.of h.H (Y ⧸ LinearMap.range f)) f
    (LinearMap.range f).mkQ hf (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f) i
  omega

private theorem dimv_equiv {X Y : ModuleCat.{0} h.H} [Module.Finite h.H X] [Module.Finite h.H Y]
    (e : X ≃ₗ[h.H] Y) (i : B) : h.dimv X i = h.dimv Y i :=
  le_antisymm (dimv_le_of_injective h e.toLinearMap e.injective i)
    (dimv_le_of_injective h e.symm.toLinearMap e.symm.injective i)

private theorem dimv_pi (i : B) (ι : Type) [Finite ι] :
    ∀ [Fintype ι] (X : ι → ModuleCat.{0} h.H) [∀ j, Module.Finite h.H (X j)],
      h.dimv (ModuleCat.of h.H ((j : ι) → X j)) i = ∑ j, h.dimv (X j) i := by
  refine Finite.induction_empty_option (P := fun ι : Type => ∀ [Fintype ι] (X : ι → ModuleCat.{0} h.H)
      [∀ j, Module.Finite h.H (X j)], h.dimv (ModuleCat.of h.H ((j : ι) → X j)) i = ∑ j, h.dimv (X j) i)
    ?_ ?_ ?_ ι
  · intro α β e ih _ X _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have he : h.dimv (ModuleCat.of h.H ((a : α) → X (e a))) i = h.dimv (ModuleCat.of h.H ((b : β) → X b)) i := by
      have : Module.Finite h.H (ModuleCat.of h.H ((a : α) → X (e a))) :=
        inferInstanceAs (Module.Finite h.H ((a : α) → X (e a)))
      have : Module.Finite h.H (ModuleCat.of h.H ((b : β) → X b)) :=
        inferInstanceAs (Module.Finite h.H ((b : β) → X b))
      exact dimv_equiv h (X := ModuleCat.of h.H ((a : α) → X (e a))) (Y := ModuleCat.of h.H ((b : β) → X b))
        (LinearEquiv.piCongrLeft h.H (fun b => (X b : Type)) e) i
    rw [← he, ih (fun a => X (e a))]
    exact Equiv.sum_comp e (fun b => h.dimv (X b) i)
  · intro _ X _
    have : Subsingleton (ModuleCat.of h.H ((j : PEmpty) → X j)) :=
      inferInstanceAs (Subsingleton ((j : PEmpty) → X j))
    rw [dimv_subsing h]
    simp
  · intro α _ ih _ X _
    have : Module.Finite h.H (ModuleCat.of h.H ((j : Option α) → X j)) :=
      inferInstanceAs (Module.Finite h.H ((j : Option α) → X j))
    have : Module.Finite h.H (ModuleCat.of h.H (X none × ((a : α) → X (some a)))) :=
      inferInstanceAs (Module.Finite h.H (X none × ((a : α) → X (some a))))
    have e := dimv_equiv h (X := ModuleCat.of h.H ((j : Option α) → X j))
      (Y := ModuleCat.of h.H (X none × ((a : α) → X (some a)))) (LinearEquiv.piOptionEquivProd h.H) i
    have s := dimv_split h (X := X none) (Y := ModuleCat.of h.H (X none × ((a : α) → X (some a))))
      (Z := ModuleCat.of h.H ((a : α) → X (some a)))
      (LinearMap.inl h.H (X none) ((a : α) → X (some a))) (LinearMap.snd h.H (X none) ((a : α) → X (some a)))
      LinearMap.inl_injective LinearMap.snd_surjective Function.Exact.inl_snd i
    rw [e, s, ih (fun a => X (some a))]
    convert (Fintype.sum_option (fun j => h.dimv (X j) i)).symm

private theorem dimv_approx (U : Finset (B →₀ ℝ)) (n : (B →₀ ℝ) → ℕ) (X : (B →₀ ℝ) → ModuleCat.{0} h.H)
    (hX : ∀ k ∈ U, Module.Finite h.H (X k)) (i : B) :
    h.dimv (ModuleCat.of h.H ((k : U) → Fin (n k.1) → X k.1)) i = ∑ k ∈ U, n k * h.dimv (X k) i := by
  have : ∀ k : U, Module.Finite h.H (X k.1) := fun k => hX k.1 k.2
  have : ∀ k : U, Module.Finite h.H (ModuleCat.of h.H (Fin (n k.1) → X k.1)) := fun k =>
    inferInstanceAs (Module.Finite h.H (Fin (n k.1) → X k.1))
  have e1 := dimv_pi h i U (fun k : U => ModuleCat.of h.H (Fin (n k.1) → X k.1))
  have e2 : ∀ k : U, h.dimv (ModuleCat.of h.H (Fin (n k.1) → X k.1)) i = n k.1 * h.dimv (X k.1) i := by
    intro k
    have := dimv_pi h i (Fin (n k.1)) (fun _ => X k.1)
    rw [this]
    simp
  refine e1.trans ?_
  rw [Finset.sum_congr rfl (fun k _ => e2 k)]
  exact Finset.sum_coe_sort U (fun k => n k * h.dimv (X k) i)

/-- A finitely generated module with zero dimension vector is zero. -/
private theorem subsingleton_of_Dh (N : ModuleCat.{0} h.H) [Module.Finite h.H N] (hz : Dh h N = 0) :
    Subsingleton N := by
  by_contra hn
  have hnt : Nontrivial N := not_subsingleton_iff_nontrivial.mp hn
  let _ : Module.Finite h.k N := Module.Finite.trans h.H N
  let _ : IsArtinian h.H N := isArtinian_of_tower h.k inferInstance
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule h.H N, IsAtom Q := by
    rcases eq_bot_or_exists_atom_le (⊤ : Submodule h.H N) with ht | ⟨Q, hQ, _⟩
    · exact absurd ht top_ne_bot
    · exact ⟨Q, hQ⟩
  have hs : IsSimpleModule h.H Q := isSimpleModule_iff_isAtom.mpr hQ
  obtain ⟨i, ⟨e⟩⟩ := h.all_S (ModuleCat.of h.H Q) hs
  have : Module.Finite h.H (h.S i) := by
    let := h.simple_S i
    infer_instance
  have h1 := dimv_le_of_injective h (X := h.S i) (Y := N) (Q.subtype.comp e.toLinearEquiv.symm.toLinearMap)
    (Q.subtype_injective.comp e.toLinearEquiv.symm.injective) i
  have h2 : h.dimv N i = 0 := by
    have := DFunLike.congr_fun hz i
    rw [Dh_apply] at this
    have ht := h.t_pos i
    have : (h.dimv N i : ℝ) = 0 := by
      rcases mul_eq_zero.mp (show (h.dimv N i : ℝ) * h.t i = 0 by simpa using this) with h0 | h0
      · exact h0
      · exact absurd h0 ht.ne'
    exact_mod_cast this
  rw [h.dimv_S i, h2, Pi.single_eq_same] at h1
  omega

variable {C : Finset (B →₀ ℝ)}

private theorem quotient_mem_of_kernel {N Y : ModuleCat.{0} h.H} [Module.Finite h.H N]
    (hF : IsTF h (InF h C)) (Q : Submodule h.H N)
    (hQ : InF h C (ModuleCat.of h.H (N ⧸ Q)))
    (hY : Module.Finite h.H Y) (hFY : InF h C Y) (f : Q →ₗ[h.H] Y) :
    InF h C (ModuleCat.of h.H (N ⧸ (LinearMap.ker f).map Q.subtype)) := by
  let P := (LinearMap.ker f).map Q.subtype
  have hPQ : P ≤ Q := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let K := ModuleCat.of h.H (Q ⧸ LinearMap.ker f)
  let E := ModuleCat.of h.H (N ⧸ P)
  let Z := ModuleCat.of h.H (N ⧸ Q)
  let i : K →ₗ[h.H] E := Submodule.mapQ _ P Q.subtype (fun x hx => ⟨x, hx, rfl⟩)
  let p : E →ₗ[h.H] Z := Submodule.mapQ P Q LinearMap.id hPQ
  let fbar : K →ₗ[h.H] Y := (LinearMap.ker f).liftQ f le_rfl
  have hbar : Function.Injective fbar := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨q, rfl⟩ := (LinearMap.ker f).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show q ∈ LinearMap.ker f from hx)
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨q, rfl⟩ := (LinearMap.ker f).mkQ_surjective x
    have hq : (q : N) ∈ P := (Submodule.Quotient.mk_eq_zero P).mp (LinearMap.mem_ker.mp hx)
    obtain ⟨r, hr, heq⟩ := hq
    have hrq : r = q := Subtype.ext heq
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hrq ▸ hr)
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨x, rfl⟩ := Q.mkQ_surjective z
    exact ⟨P.mkQ x, rfl⟩
  have he : Function.Exact i p := by
    intro y
    constructor
    · obtain ⟨x, rfl⟩ := P.mkQ_surjective y
      intro hx
      have hxQ : x ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hx
      exact ⟨(LinearMap.ker f).mkQ ⟨x, hxQ⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨q, rfl⟩ := (LinearMap.ker f).mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero Q).mpr q.property
  exact hF.2.2 K E Z i p hi hp he (Module.Finite.of_surjective P.mkQ P.mkQ_surjective)
    (hF.2.1 K Y fbar hbar hY hFY) hQ

private theorem radical (hc : C ∈ clusters χ) (N : ModuleCat.{0} h.H) [Module.Finite h.H N] :
    TCl h C (ModuleCat.of h.H (torRad h C N)) ∧ InF h C (ModuleCat.of h.H (N ⧸ torRad h C N)) := by
  have hh : PROP34 h := P6P34.on_every_model h
  let _ : Module.Finite h.k N := Module.Finite.trans h.H N
  let _ : IsNoetherian h.H N := isNoetherian_of_tower h.k inferInstance
  let _ : IsArtinian h.H N := isArtinian_of_tower h.k inferInstance
  obtain ⟨hF, hperp⟩ := hh.2.2.1 C hc
  let S : Set (Submodule h.H N) := {Q | InF h C (ModuleCat.of h.H (N ⧸ Q))}
  have top_mem : ⊤ ∈ S := by
    apply hF.1
    refine ⟨fun x y => ?_⟩
    obtain ⟨u, rfl⟩ := (⊤ : Submodule h.H N).mkQ_surjective x
    obtain ⟨v, rfl⟩ := (⊤ : Submodule h.H N).mkQ_surjective y
    exact ((Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top).trans
      ((Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top).symm
  obtain ⟨Q, hQ, hmin⟩ := WellFounded.has_min wellFounded_lt S ⟨⊤, top_mem⟩
  have hQT : TCl h C (ModuleCat.of h.H Q) := by
    apply (hperp _ (Module.Finite.of_injective Q.subtype Q.subtype_injective)).mpr
    intro Y hy hfy f
    ext x
    change f x = 0
    by_contra hx
    let P := (LinearMap.ker f).map Q.subtype
    have hp : P ∈ S := quotient_mem_of_kernel h hF Q hQ hy hfy f
    have hpq : P < Q := by
      refine lt_of_le_of_ne (fun _ ⟨z, _, he⟩ => he ▸ z.property) ?_
      intro e
      have hxP : (x : N) ∈ P := by simpa only [e] using x.property
      obtain ⟨z, hz, he⟩ := hxP
      have he' : z = x := Subtype.ext he
      exact hx (he' ▸ hz)
    exact hmin P hp hpq
  have heq : torRad h C N = Q := by
    apply le_antisymm
    · apply sSup_le
      intro R hR
      have hr := (hperp (ModuleCat.of h.H R)
        (Module.Finite.of_injective R.subtype R.subtype_injective)).mp hR
      have hzero := hr (ModuleCat.of h.H (N ⧸ Q))
        (Module.Finite.of_surjective Q.mkQ Q.mkQ_surjective) hQ (Q.mkQ.comp R.subtype)
      intro x hx
      exact (Submodule.Quotient.mk_eq_zero Q).mp (DFunLike.congr_fun hzero ⟨x, hx⟩)
    · exact le_sSup hQT
  rw [heq]
  exact ⟨hQT, hQ⟩

private theorem isTF (hc : C ∈ clusters χ) : IsTF h (InF h C) :=
  ((P6P34.on_every_model h).2.2.1 C hc).1

private theorem tcl_iff (hc : C ∈ clusters χ) (N : ModuleCat.{0} h.H) [Module.Finite h.H N] :
    TCl h C N ↔ ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → InF h C X → HomZero N X :=
  ((P6P34.on_every_model h).2.2.1 C hc).2 N inferInstance

private theorem subU_iff (hc : C ∈ clusters χ) (N : ModuleCat.{0} h.H) [Module.Finite h.H N] :
    SubU h (modC χ C) N ↔ InF h C N :=
  (P6P34.on_every_model h).2.1 C hc N inferInstance

private theorem zero_of_tors_free (hc : C ∈ clusters χ) (Q : ModuleCat.{0} h.H) [Module.Finite h.H Q]
    (ht : TCl h C Q) (hf : InF h C Q) : Subsingleton Q := by
  have hz := (tcl_iff h hc Q).mp ht Q inferInstance hf LinearMap.id
  exact ⟨fun x y => (DFunLike.congr_fun hz x).trans (DFunLike.congr_fun hz y).symm⟩

private theorem tor_bot_of_inF (hc : C ∈ clusters χ) (N : ModuleCat.{0} h.H) [Module.Finite h.H N]
    (hf : InF h C N) : torRad h C N = ⊥ := by
  have := finSub h N (torRad h C N)
  have hfq : InF h C (ModuleCat.of h.H (torRad h C N)) :=
    (isTF h hc).2.1 (ModuleCat.of h.H (torRad h C N)) N (torRad h C N).subtype
      (torRad h C N).subtype_injective inferInstance hf
  have hs : Subsingleton (torRad h C N) :=
    zero_of_tors_free h hc (ModuleCat.of h.H (torRad h C N)) (radical h hc N).1 hfq
  exact Submodule.eq_bot_of_subsingleton

private theorem inF_of_tor_bot (hc : C ∈ clusters χ) (N : ModuleCat.{0} h.H) [Module.Finite h.H N]
    (hb : torRad h C N = ⊥) : InF h C N := by
  have hq := (radical h hc N).2
  refine (isTF h hc).2.1 N (ModuleCat.of h.H (N ⧸ torRad h C N)) (torRad h C N).mkQ ?_
    (finQuot h N _) hq
  rw [← LinearMap.ker_eq_bot]
  exact (Submodule.ker_mkQ _).trans hb

/-! ### Signs of the pairing on torsion and torsion-free modules -/

private theorem sign_free (N : ModuleCat.{0} h.H) [Module.Finite h.H N] (hf : InF h C N)
    {b : B →₀ ℝ} (hb : b ∈ C) (hba : b ∈ aPos cs) : 0 ≤ G (lpt χ b) (Dh h N) := by
  have f31 := fact31 h b hba N inferInstance
  rcases P6P34.Dictionary.mod_or_last (χ := χ) hba with hm | hl
  · have e := f31.1 hm
    have hfb := h.fin_Mo b hm
    have hz := HXP6E31Aux.extDim_zero_of_extZero h (N := N) (X := h.Mo b) inferInstance hfb ((hf b hb).1 hm)
    have hn : (0 : ℝ) ≤ (eulerPair h N (h.Mo b) : ℝ) := by
      have hp : 0 ≤ homDim h N (h.Mo b) := by simp [homDim]
      unfold extDim at hz
      exact_mod_cast (show 0 ≤ eulerPair h N (h.Mo b) by omega)
    have hl := h.lam_pos b hm
    rw [← e] at hn
    nlinarith
  · obtain ⟨μ, hμ, hd⟩ := h.dimv_Inj b hl
    have e := f31.2 hl μ hμ hd
    rw [eulerPair_of_injective h inferInstance (h.fin_Inj _) (h.injective_Inj _)] at e
    have hz : homDim h N (h.Inj (h.node b)) = 0 := HXP6E31Aux.homDim_zero h ((hf b hb).2 hl)
    rw [hz] at e
    simp only [Int.cast_zero, neg_zero] at e
    rcases mul_eq_zero.mp e with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0.ge

private theorem sign_tors (N : ModuleCat.{0} h.H) [Module.Finite h.H N] (ht : TCl h C N)
    {b : B →₀ ℝ} (hb : b ∈ C) (hba : b ∈ aPos cs) : G (lpt χ b) (Dh h N) ≤ 0 := by
  have f31 := fact31 h b hba N inferInstance
  rcases P6P34.Dictionary.mod_or_last (χ := χ) hba with hm | hl
  · have e := f31.1 hm
    have hfb := h.fin_Mo b hm
    have hx := extDim_nonneg h (N := N) (X := h.Mo b) inferInstance hfb
    have hz : homDim h N (h.Mo b) = 0 := HXP6E31Aux.homDim_zero h (ht b hb hm)
    have hn : (eulerPair h N (h.Mo b) : ℝ) ≤ 0 := by
      unfold extDim at hx
      exact_mod_cast (show eulerPair h N (h.Mo b) ≤ 0 by omega)
    have hl := h.lam_pos b hm
    rw [← e] at hn
    nlinarith
  · obtain ⟨μ, hμ, hd⟩ := h.dimv_Inj b hl
    have e := f31.2 hl μ hμ hd
    rw [eulerPair_of_injective h inferInstance (h.fin_Inj _) (h.injective_Inj _)] at e
    have hn : (0 : ℝ) ≤ (homDim h N (h.Inj (h.node b)) : ℝ) := by
      have hp : 0 ≤ homDim h N (h.Inj (h.node b)) := by simp [homDim]
      exact_mod_cast hp
    nlinarith

/-! ### Walls of a cluster -/

private theorem labels_pos (hc : C ∈ clusters χ) : C ⊆ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hc).1).1

private theorem Kset_sub (C0 : Finset (B →₀ ℝ)) : P6DOM.Kset χ C0 ⊆ C0 := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

private theorem Dh_nonneg (N : ModuleCat.{0} h.H) (i : B) : 0 ≤ Dh h N i := by
  rw [Dh_apply]
  exact mul_nonneg (Nat.cast_nonneg _) (h.t_pos i).le

private theorem pair_sum (S : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (v : (B →₀ ℝ) → (B →₀ ℝ)) (x : B →₀ ℝ) :
    G x (∑ b ∈ S, c b • v b) = ∑ b ∈ S, c b * G x (v b) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun b _ => by rw [map_smul, smul_eq_mul])

/-- The core of (5.1): -/
private theorem vanish (hirr : IsIrreducible M) {C0 C1 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ)
    (hK : P6DOM.Kset χ C0 ⊆ C1) (N : ModuleCat.{0} h.H) [Module.Finite h.H N]
    (hf : InF h C0 N) (ht : TCl h C1 N) : Subsingleton N := by
  apply subsingleton_of_Dh h N
  have hpos := labels_pos (χ := χ) h0
  have hzero : ∀ k ∈ P6DOM.Kset χ C0, G (lpt χ k) (Dh h N) = 0 := fun k hk =>
    le_antisymm (sign_tors h N ht (hK hk) (hpos (Kset_sub C0 hk)))
      (sign_free h N hf (Kset_sub C0 hk) (hpos (Kset_sub C0 hk)))
  have hw : ∀ b ∈ C0, ∃ r : B →₀ ℝ, IsNonneg r ∧ (∀ c ∈ C0, c ≠ b → G (lpt χ c) r = 0) ∧
      G (lpt χ b) r ≠ 0 ∧ (b ∉ P6DOM.Kset χ C0 → G (lpt χ b) r ≤ 0) := by
    intro b hb
    obtain ⟨D, hD, r, hwall, hbD⟩ := wall_data h0 hb
    have hr : r ∈ positiveRoots cs := hwall.2.2.1
    refine ⟨r, hr.2, fun c hc hcb => (wall_perp hwall hb hbD hc hcb).2, ?_, ?_⟩
    · intro e
      have hr0 : r = 0 := by
        apply HXP6S3Aux.eq_of_cluster_pairings hirr h0
        intro c hc
        rw [map_zero, LinearMap.zero_apply, F16.Glue.geometricForm_comm]
        by_cases hcb : c = b
        · rw [hcb]; exact e
        · exact (wall_perp hwall hb hbD hc hcb).2
      exact F16.Glue.root_ne_zero cs hr.1 hr0
    · intro hbK
      by_contra hgt
      apply hbK
      refine Finset.mem_filter.mpr ⟨hb, D, hD, r, hwall, hbD, ?_⟩
      rw [F16.Glue.geometricForm_comm]
      exact lt_of_not_ge hgt
  choose! r hrpos hrperp hrne hrneg using hw
  let c : (B →₀ ℝ) → ℝ := fun b => G (lpt χ b) (Dh h N) / G (lpt χ b) (r b)
  have hc : ∀ b ∈ C0, c b ≤ 0 := by
    intro b hb
    by_cases hbK : b ∈ P6DOM.Kset χ C0
    · simp [c, hzero b hbK]
    · exact div_nonpos_of_nonneg_of_nonpos (sign_free h N hf hb (hpos hb))
        (hrneg b hb hbK)
  have hexp : Dh h N = ∑ b ∈ C0, c b • r b := by
    apply HXP6S3Aux.eq_of_cluster_pairings hirr h0
    intro b hb
    rw [F16.Glue.geometricForm_comm (Dh h N), F16.Glue.geometricForm_comm (∑ b ∈ C0, c b • r b), pair_sum,
      Finset.sum_eq_single b]
    · exact (div_mul_cancel₀ _ (hrne b hb)).symm
    · intro d hd hdb
      rw [hrperp d hd b hb (Ne.symm hdb), mul_zero]
    · exact fun hn => absurd hb hn
  ext i
  apply le_antisymm
  · rw [hexp]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply]
    exact Finset.sum_nonpos (fun b hb => mul_nonpos_of_nonpos_of_nonneg (hc b hb) (hrpos b hb i))
  · exact Dh_nonneg h N i

/-! ### Display (5.1) -/

private theorem subU_mono {U V : Finset (B →₀ ℝ)} (huv : U ⊆ V) (N : ModuleCat.{0} h.H) (hs : SubU h U N) :
    SubU h V N := by
  obtain ⟨m, f, hf⟩ := hs
  let e : (Fin m → (b : U) → h.Mo b.1) →ₗ[h.H] (Fin m → (b : V) → h.Mo b.1) :=
    LinearMap.pi (fun j => LinearMap.pi (fun b : V =>
      if hb : b.1 ∈ U then
        (LinearMap.proj (R := h.H) (φ := fun b : U => ↥(h.Mo b.1)) ⟨b.1, hb⟩).comp
          (LinearMap.proj (R := h.H) (φ := fun _ : Fin m => (b : U) → h.Mo b.1) j)
      else 0))
  have he : Function.Injective e := by
    intro x y hxy
    funext j b
    have := congrFun (congrFun hxy j) ⟨b.1, huv b.2⟩
    have hb : b.1 ∈ U := b.2
    simpa only [e, LinearMap.pi_apply, dif_pos hb, LinearMap.comp_apply, LinearMap.proj_apply] using this
  exact ⟨m, e.comp f, he.comp hf⟩

private theorem ext_of_sub {U : Finset (B →₀ ℝ)} {b : B →₀ ℝ} (hb : ModLab χ b)
    (hU : ∀ c ∈ U, ModLab χ c ∧ ExtZero (h.Mo c) (h.Mo b)) (X : ModuleCat.{0} h.H) [Module.Finite h.H X]
    (hs : SubU h U X) : ExtZero X (h.Mo b) := by
  apply (P6P34.Dictionary.ext_iff h b hb X inferInstance).mpr
  intro a ha hab
  refine P6P34.Dictionary.hom_sub h hs (fun c hc => ?_)
  exact (P6P34.Dictionary.ext_iff h b hb (h.Mo c) (h.fin_Mo c (hU c hc).1)).mp (hU c hc).2 a ha hab

private theorem subU_tf {U : Finset (B →₀ ℝ)}
    (hU : ∀ c ∈ U, ∀ b ∈ U, ModLab χ c ∧ ExtZero (h.Mo c) (h.Mo b)) (hmod : ∀ c ∈ U, ModLab χ c) :
    IsTF h (SubU h U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hz
    exact ⟨0, 0, fun x y _ => Subsingleton.elim x y⟩
  · intro X Y f hf _ hs
    exact P6P34.Dictionary.sub_pull h f hf hs
  · intro X Y Z f g hf hg he hY hx hz
    have : Module.Finite h.H Y := hY
    have : Module.Finite h.H Z := Module.Finite.of_surjective g hg
    obtain ⟨m, u, hu⟩ := hx
    have hext : ∀ j : Fin m, ∀ b : U, ∃ v : Y →ₗ[h.H] h.Mo b.1,
        ∀ z, v (f z) = u z j b := by
      intro j b
      have e : ExtZero Z (h.Mo b.1) :=
        ext_of_sub h (hmod b.1 b.2) (fun c hc => hU c hc b.1 b.2) Z hz
      exact P6P34.Dictionary.extends_of_ext e hf hg he
        (((LinearMap.proj (R := h.H) (φ := fun b : U => ↥(h.Mo b.1)) b).comp
          (LinearMap.proj (R := h.H) (φ := fun _ : Fin m => (b : U) → h.Mo b.1) j)).comp u)
    choose v hv using hext
    let V : Y →ₗ[h.H] (Fin m → (b : U) → h.Mo b.1) :=
      LinearMap.pi (fun j => LinearMap.pi (fun b => v j b))
    have hVu : ∀ z, V (f z) = u z := by
      intro z
      funext j b
      exact hv j b z
    have hself : SubU h U (ModuleCat.of h.H (Fin m → (b : U) → h.Mo b.1)) := ⟨m, LinearMap.id, fun _ _ e => e⟩
    have hprod := P6P34.Dictionary.sub_prod h hself hz
    refine P6P34.Dictionary.sub_pull h (X := Y)
      (Y := ModuleCat.of h.H ((Fin m → (b : U) → h.Mo b.1) × Z)) (V.prod g) ?_ hprod
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro y hy
    have h1 : V y = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hy)
    have h2 : g y = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hy)
    obtain ⟨z, rfl⟩ := (he y).mp h2
    rw [hVu] at h1
    have : z = 0 := hu (h1.trans (map_zero u).symm)
    rw [this, map_zero]
    exact Submodule.zero_mem _

private theorem compat_of_face {C : Finset (B →₀ ℝ)} (hc : C ∈ gammaC χ) {a b : B →₀ ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) : Compat χ a b :=
  ((F16.CpfApi.mem_gammaC_iff χ C).mp hc).2 a ha b hb hab

private theorem ext_face {C : Finset (B →₀ ℝ)} (hc : C ∈ gammaC χ) {a b : B →₀ ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (ma : ModLab χ a) (mb : ModLab χ b) : ExtZero (h.Mo a) (h.Mo b) := by
  by_cases e : a = b
  · rw [e]; exact h.rigid b mb
  · exact ((h.compat_mod a b ma mb e).mp
      ⟨compat_of_face hc ha hb e, compat_of_face hc hb ha (Ne.symm e)⟩).1

private theorem hom_face {C : Finset (B →₀ ℝ)} (hc : C ∈ gammaC χ) {a b : B →₀ ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (ma : ModLab χ a) (lb : LastLab χ b) : HomZero (h.Mo a) (h.Inj (h.node b)) := by
  have e : a ≠ b := fun e => lb.2 (e ▸ ma.2)
  exact (h.compat_last a b ma lb).mp ⟨compat_of_face hc ha hb e, compat_of_face hc hb ha (Ne.symm e)⟩

private theorem free_eq (hirr : IsIrreducible M) {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ)
    (N : ModuleCat.{0} h.H) [Module.Finite h.H N] :
    InF h C0 N ↔ SubU h (modC χ (P6DOM.Kset χ C0)) N := by
  have hface := (HXP6S3Aux.mem_clusters_iff.mp h0).1
  set K := P6DOM.Kset χ C0 with hKdef
  have hKC : K ⊆ C0 := Kset_sub C0
  have hKmod : ∀ c ∈ modC χ K, c ∈ C0 ∧ ModLab χ c := by
    intro c hc
    obtain ⟨cK, mc⟩ := (P6P34.Dictionary.mem_mod (χ := χ) K c).mp hc
    exact ⟨hKC cK, mc⟩
  have htf : IsTF h (SubU h (modC χ K)) :=
    subU_tf h (fun c hc b hb => ⟨(hKmod c hc).2,
      ext_face h hface (hKmod c hc).1 (hKmod b hb).1 (hKmod c hc).2 (hKmod b hb).2⟩)
      (fun c hc => (hKmod c hc).2)
  obtain ⟨C1, ⟨h1, he⟩, _⟩ := (P6P34.on_every_model h).2.2.2 _ htf
  have hPerp : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
      (SubU h (modC χ K) X ↔ PerpU h (modC χ C1) (nodeC h C1) X) := fun X hX =>
    (he X hX).trans (P6P34.Dictionary.perp_iff h C1 X hX).symm
  have hpair : IsPair h (modC χ C1) (nodeC h C1) := (P6P34.on_every_model h).1 C1 h1
  obtain ⟨eu, ej⟩ := P6P34.Dictionary.identify_pair h htf hpair hPerp
  have hKC1 : K ⊆ C1 := by
    intro k hk
    have hka : k ∈ aPos cs := labels_pos h0 (hKC hk)
    rcases P6P34.Dictionary.mod_or_last (χ := χ) hka with mk | lk
    · have hkm : k ∈ modC χ K := (P6P34.Dictionary.mem_mod (χ := χ) K k).mpr ⟨hk, mk⟩
      have hg : k ∈ P6P34.Dictionary.gens h (SubU h (modC χ K)) := by
        refine (P6P34.Dictionary.mem_gens h).mpr ⟨mk, P6P34.Dictionary.sub_label h hkm, ?_⟩
        intro X hX hs
        exact ext_of_sub h mk (fun c hc => ⟨(hKmod c hc).2,
          ext_face h hface (hKmod c hc).1 (hKC hk) (hKmod c hc).2 mk⟩) X hs
      rw [← eu] at hg
      exact ((P6P34.Dictionary.mem_mod (χ := χ) C1 k).mp hg).1
    · have hg : h.node k ∈ P6P34.Dictionary.absent h (SubU h (modC χ K)) := by
        refine (P6P34.Dictionary.mem_absent h).mpr (fun X hX hs => ?_)
        exact P6P34.Dictionary.hom_sub_inj h (h.injective_Inj _) hs
          (fun c hc => hom_face h hface (hKmod c hc).1 (hKC hk) (hKmod c hc).2 lk)
      rw [← ej] at hg
      obtain ⟨b, hb, lb, e⟩ := (P6P34.Dictionary.mem_node h C1 _).mp hg
      rw [← h.node_bij.2.1 lb lk e]
      exact hb
  have h10 : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → SubU h (modC χ K) X → InF h C0 X := by
    intro X hX hs
    have : SubU h (modC χ C0) X := subU_mono h (fun c hc =>
      (P6P34.Dictionary.mem_mod (χ := χ) C0 c).mpr (hKmod c hc)) X hs
    exact (subU_iff h h0 X).mp this
  constructor
  · intro hf
    have hr := radical h h1 N
    have := finSub h N (torRad h C1 N)
    have hQf : InF h C0 (ModuleCat.of h.H (torRad h C1 N)) :=
      (isTF h h0).2.1 (ModuleCat.of h.H (torRad h C1 N)) N (torRad h C1 N).subtype
        (torRad h C1 N).subtype_injective inferInstance hf
    have hs : Subsingleton (torRad h C1 N) :=
      vanish h hirr h0 hKC1 (ModuleCat.of h.H (torRad h C1 N)) hQf hr.1
    have hbot : torRad h C1 N = ⊥ := Submodule.eq_bot_of_subsingleton
    exact (he N inferInstance).mpr (inF_of_tor_bot h h1 N hbot)
  · exact fun hs => h10 N inferInstance hs

private theorem tors_eq (hirr : IsIrreducible M) {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ)
    (N : ModuleCat.{0} h.H) [Module.Finite h.H N] :
    TCl h C0 N ↔ TCl h (P6DOM.Kset χ C0) N := by
  constructor
  · intro ht b hb mb
    exact ht b (Kset_sub C0 hb) mb
  · intro ht
    refine (tcl_iff h h0 N).mpr (fun X hX fx => ?_)
    have hs := (free_eq h hirr h0 X).mp fx
    refine P6P34.Dictionary.hom_sub h hs (fun c hc => ?_)
    obtain ⟨cK, mc⟩ := (P6P34.Dictionary.mem_mod (χ := χ) _ c).mp hc
    exact ht c cK mc

theorem eq51 (hirr : IsIrreducible M) {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ) : EQ51 h C0 := by
  refine ⟨fun N hN => tors_eq h hirr h0 N, fun N hN => free_eq h hirr h0 N, fun C hC => ?_⟩
  constructor
  · intro hz N hN ht
    refine (tors_eq h hirr h0 N).mpr (fun k hk mk => ?_)
    have := h.fin_Mo k mk
    have hf : InF h C (h.Mo k) := inF_of_tor_bot h hC (h.Mo k) (hz k hk mk)
    exact (tcl_iff h hC N).mp ht (h.Mo k) inferInstance hf
  · intro hle k hk mk
    have := h.fin_Mo k mk
    have := finSub h (h.Mo k) (torRad h C (h.Mo k))
    have ht : TCl h C0 (ModuleCat.of h.H (torRad h C (h.Mo k))) := hle _ inferInstance (radical h hC (h.Mo k)).1
    have hfk : InF h C0 (h.Mo k) := (free_eq h hirr h0 (h.Mo k)).mpr
      (P6P34.Dictionary.sub_label h ((P6P34.Dictionary.mem_mod (χ := χ) _ k).mpr ⟨hk, mk⟩))
    have hf : InF h C0 (ModuleCat.of h.H (torRad h C (h.Mo k))) :=
      (isTF h h0).2.1 (ModuleCat.of h.H (torRad h C (h.Mo k))) (h.Mo k) (torRad h C (h.Mo k)).subtype
        (torRad h C (h.Mo k)).subtype_injective inferInstance hfk
    have hs : Subsingleton (torRad h C (h.Mo k)) :=
      zero_of_tors_free h h0 (ModuleCat.of h.H (torRad h C (h.Mo k))) ht hf
    exact Submodule.eq_bot_of_subsingleton

/-! ### Display (5.2) -/

theorem eq52 (hirr : IsIrreducible M) {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ) : EQ52 h C0 := by
  intro a ha haK hins
  have hface := (HXP6S3Aux.mem_clusters_iff.mp h0).1
  have hak : ∀ k ∈ P6DOM.Kset χ C0, a ≠ k := fun k hk e => haK (e ▸ hk)
  have hcak : ∀ k ∈ P6DOM.Kset χ C0, Compat χ a k ∧ Compat χ k a := fun k hk =>
    ⟨compat_of_face hins (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hk) (hak k hk),
     compat_of_face hins (Finset.mem_insert_of_mem hk) (Finset.mem_insert_self _ _) (Ne.symm (hak k hk))⟩
  have hmax : ∀ E : Finset (B →₀ ℝ), E ∈ gammaC χ → C0 ⊆ E → a ∈ E → a ∈ C0 := by
    intro E hE hCE haE
    have := (HXP6S3Aux.mem_clusters_iff.mp h0).2 E hE hCE
    rwa [this]
  constructor
  · intro ma
    have := h.fin_Mo a ma
    constructor
    · intro haC
      apply tor_bot_of_inF h h0 (h.Mo a)
      exact (subU_iff h h0 (h.Mo a)).mp
        (P6P34.Dictionary.sub_label h ((P6P34.Dictionary.mem_mod (χ := χ) C0 a).mpr ⟨haC, ma⟩))
    · intro hbot
      have hf : InF h C0 (h.Mo a) := inF_of_tor_bot h h0 (h.Mo a) hbot
      have hsK := (free_eq h hirr h0 (h.Mo a)).mp hf
      have hpair : IsPair h (modC χ C0) (nodeC h C0) := (P6P34.on_every_model h).1 C0 h0
      have htf : IsTF h (InF h C0) := isTF h h0
      have hPerp : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
          (InF h C0 X ↔ PerpU h (modC χ C0) (nodeC h C0) X) := fun X hX =>
        (P6P34.Dictionary.perp_iff h C0 X hX).symm
      obtain ⟨eu, _⟩ := P6P34.Dictionary.identify_pair h htf hpair hPerp
      have hg : a ∈ P6P34.Dictionary.gens h (InF h C0) := by
        refine (P6P34.Dictionary.mem_gens h).mpr ⟨ma, hf, ?_⟩
        intro X hX fx
        have hs := (free_eq h hirr h0 X).mp fx
        refine ext_of_sub h ma (fun c hc => ?_) X hs
        obtain ⟨cK, mc⟩ := (P6P34.Dictionary.mem_mod (χ := χ) _ c).mp hc
        exact ⟨mc, ((h.compat_mod c a mc ma (Ne.symm (hak c cK))).mp ⟨(hcak c cK).2, (hcak c cK).1⟩).1⟩
      rw [← eu] at hg
      exact ((P6P34.Dictionary.mem_mod (χ := χ) C0 a).mp hg).1
  · intro la
    have hpair : IsPair h (modC χ C0) (nodeC h C0) := (P6P34.on_every_model h).1 C0 h0
    have htf : IsTF h (InF h C0) := isTF h h0
    have hPerp : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
        (InF h C0 X ↔ PerpU h (modC χ C0) (nodeC h C0) X) := fun X hX =>
      (P6P34.Dictionary.perp_iff h C0 X hX).symm
    obtain ⟨_, ej⟩ := P6P34.Dictionary.identify_pair h htf hpair hPerp
    have hg : h.node a ∈ P6P34.Dictionary.absent h (InF h C0) := by
      refine (P6P34.Dictionary.mem_absent h).mpr (fun X hX fx => ?_)
      have hs := (free_eq h hirr h0 X).mp fx
      refine P6P34.Dictionary.hom_sub_inj h (h.injective_Inj _) hs (fun c hc => ?_)
      obtain ⟨cK, mc⟩ := (P6P34.Dictionary.mem_mod (χ := χ) _ c).mp hc
      exact (h.compat_last c a mc la).mp ⟨(hcak c cK).2, (hcak c cK).1⟩
    rw [← ej] at hg
    obtain ⟨b, hb, lb, e⟩ := (P6P34.Dictionary.mem_node h C0 _).mp hg
    rw [← h.node_bij.2.1 lb la e]
    exact hb

/-! ### Display (5.3) -/

private theorem hom_finite (X Y : ModuleCat.{0} h.H) [Module.Finite h.H X] [Module.Finite h.H Y] :
    Module.Finite h.k (X →ₗ[h.H] Y) := by
  let _ : Module.Finite h.k X := Module.Finite.trans h.H X
  let _ : Module.Finite h.k Y := Module.Finite.trans h.H Y
  exact Module.Finite.of_injective (LinearMap.restrictScalarsₗ h.k h.H X Y h.k)
    (LinearMap.restrictScalars_injective h.k)

private theorem approx_exists (U : Finset (B →₀ ℝ)) (hU : ∀ k ∈ U, ModLab χ k) (X : ModuleCat.{0} h.H)
    [Module.Finite h.H X] :
    ∃ (n : (B →₀ ℝ) → ℕ) (f : X →ₗ[h.H] ((k : U) → Fin (n k.1) → h.Mo k.1)), IsLeftApprox h U X n f := by
  have hfin : ∀ k ∈ U, ∃ m : ℕ, ∃ s : Fin m → (X →ₗ[h.H] h.Mo k), Submodule.span h.k (Set.range s) = ⊤ := by
    intro k hk
    have := h.fin_Mo k (hU k hk)
    have := hom_finite h X (h.Mo k)
    exact Module.Finite.exists_fin
  choose! n s hs using hfin
  refine ⟨n, LinearMap.pi (fun k : U => LinearMap.pi (fun j => s k.1 j)), ?_⟩
  intro k hk g
  have hg : g ∈ Submodule.span h.k (Set.range (s k)) := by rw [hs k hk]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun h.k).mp hg
  refine ⟨∑ j, c j • ((LinearMap.proj (R := h.H) (φ := fun _ : Fin (n k) => ↥(h.Mo k)) j).comp
    (LinearMap.proj (R := h.H) (φ := fun k : U => Fin (n k.1) → h.Mo k.1) ⟨k, hk⟩)), ?_⟩
  apply LinearMap.ext
  intro x
  rw [← hc]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.pi_apply,
    LinearMap.proj_apply]

private theorem approx_ker (hirr : IsIrreducible M) {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ)
    (a : B →₀ ℝ) (ma : ModLab χ a) (n : (B →₀ ℝ) → ℕ)
    (f : h.Mo a →ₗ[h.H] ((k : modC χ (P6DOM.Kset χ C0)) → Fin (n k.1) → h.Mo k.1))
    (hf : IsLeftApprox h (modC χ (P6DOM.Kset χ C0)) (h.Mo a) n f) :
    LinearMap.ker f = torRad h C0 (h.Mo a) := by
  have := h.fin_Mo a ma
  have hr := radical h h0 (h.Mo a)
  have := finSub h (h.Mo a) (torRad h C0 (h.Mo a))
  have := finQuot h (h.Mo a) (torRad h C0 (h.Mo a))
  apply le_antisymm
  · intro x hx
    have hs := (free_eq h hirr h0 (ModuleCat.of h.H (h.Mo a ⧸ torRad h C0 (h.Mo a)))).mp hr.2
    obtain ⟨m, e, he⟩ := hs
    have he0 : e ((torRad h C0 (h.Mo a)).mkQ x) = 0 := by
      funext j b
      let g : h.Mo a →ₗ[h.H] h.Mo b.1 :=
        ((LinearMap.proj (R := h.H) (φ := fun b : modC χ (P6DOM.Kset χ C0) => ↥(h.Mo b.1)) b).comp
          ((LinearMap.proj (R := h.H) (φ := fun _ : Fin m => (b : modC χ (P6DOM.Kset χ C0)) → h.Mo b.1) j).comp e)).comp
          (torRad h C0 (h.Mo a)).mkQ
      obtain ⟨φ, hφ⟩ := hf b.1 b.2 g
      have : g x = 0 := by
        rw [← hφ, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
      exact this
    have : (torRad h C0 (h.Mo a)).mkQ x = 0 := he (he0.trans (map_zero e).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  · intro x hx
    rw [LinearMap.mem_ker]
    funext k j
    obtain ⟨kK, mk⟩ := (P6P34.Dictionary.mem_mod (χ := χ) _ k.1).mp k.2
    have := (tors_eq h hirr h0 (ModuleCat.of h.H (torRad h C0 (h.Mo a)))).mp hr.1 k.1 kK mk
      (((LinearMap.proj (R := h.H) (φ := fun _ : Fin (n k.1) => ↥(h.Mo k.1)) j).comp
        ((LinearMap.proj (R := h.H)
          (φ := fun k : modC χ (P6DOM.Kset χ C0) => Fin (n k.1) → h.Mo k.1) k).comp f)).comp
        (torRad h C0 (h.Mo a)).subtype)
    exact DFunLike.congr_fun this ⟨x, hx⟩

private theorem map_mem_torRad (C : Finset (B →₀ ℝ)) {X Y : ModuleCat.{0} h.H} (g : X →ₗ[h.H] Y)
    (hX : TCl h C X) (x : X) : g x ∈ torRad h C Y := by
  have hR : TCl h C (ModuleCat.of h.H (LinearMap.range g)) := by
    intro b hb mb u
    apply LinearMap.ext
    rintro ⟨y, z, rfl⟩
    exact DFunLike.congr_fun (hX b hb mb (u.comp g.rangeRestrict)) z
  exact (le_sSup (show LinearMap.range g ∈ {Q : Submodule h.H Y | TCl h C (ModuleCat.of h.H Q)} from hR))
    ⟨x, rfl⟩

theorem eq53 (hirr : IsIrreducible M) {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ) : EQ53 h C0 := by
  intro a ma
  have := h.fin_Mo a ma
  set U := modC χ (P6DOM.Kset χ C0) with hUdef
  have hU : ∀ k ∈ U, ModLab χ k := fun k hk => ((P6P34.Dictionary.mem_mod (χ := χ) _ k).mp hk).2
  refine ⟨approx_exists h U hU (h.Mo a), fun n f hf => ?_⟩
  have hker := approx_ker h hirr h0 a ma n f hf
  refine ⟨hker, fun C hC i => ?_⟩
  set S := torRad h C (h.Mo a) with hSdef
  have hS : TCl h C (ModuleCat.of h.H S) := (radical h hC (h.Mo a)).1
  have := finSub h (h.Mo a) S
  have := finSub h (h.Mo a) (torRad h C0 (h.Mo a))
  have hfinT : ∀ k ∈ U, Module.Finite h.H (ModuleCat.of h.H (torRad h C (h.Mo k))) := by
    intro k hk
    have := h.fin_Mo k (hU k hk)
    exact finSub h (h.Mo k) _
  let q : (k : U) → Fin (n k.1) → (S →ₗ[h.H] torRad h C (h.Mo k.1)) := fun k j =>
    (((LinearMap.proj (R := h.H) (φ := fun _ : Fin (n k.1) => ↥(h.Mo k.1)) j).comp
      ((LinearMap.proj (R := h.H) (φ := fun k : U => Fin (n k.1) → h.Mo k.1) k).comp f)).comp
      S.subtype).codRestrict (torRad h C (h.Mo k.1)) (fun x =>
        map_mem_torRad h C (X := ModuleCat.of h.H S) (Y := h.Mo k.1) _ hS x)
  let g : S →ₗ[h.H] ((k : U) → Fin (n k.1) → torRad h C (h.Mo k.1)) :=
    LinearMap.pi (fun k => LinearMap.pi (fun j => q k j))
  have hg : ∀ x : S, g x = 0 → (x : h.Mo a) ∈ torRad h C0 (h.Mo a) := by
    intro x hx
    rw [← hker, LinearMap.mem_ker]
    funext k j
    exact congrArg Subtype.val (congrFun (congrFun hx k) j)
  have e := dimv_ker_range h (X := ModuleCat.of h.H S) (Y := ModuleCat.of h.H (LinearMap.range g))
    g.rangeRestrict g.surjective_rangeRestrict i
  have h1 : h.dimv (ModuleCat.of h.H (LinearMap.ker g.rangeRestrict)) i ≤
      h.dimv (ModuleCat.of h.H (torRad h C0 (h.Mo a))) i := by
    have mem : ∀ x : LinearMap.ker g.rangeRestrict, ((x : S) : h.Mo a) ∈ torRad h C0 (h.Mo a) := fun x =>
      hg x.1 (congrArg Subtype.val (LinearMap.mem_ker.mp x.2))
    exact dimv_le_of_injective h (X := ModuleCat.of h.H (LinearMap.ker g.rangeRestrict))
      (Y := ModuleCat.of h.H (torRad h C0 (h.Mo a)))
      ((S.subtype.comp (LinearMap.ker g.rangeRestrict).subtype).codRestrict _ mem)
      (fun x y hxy => Subtype.ext (Subtype.ext (congrArg Subtype.val hxy :))) i
  have h2 : h.dimv (ModuleCat.of h.H (LinearMap.range g)) i ≤
      ∑ k ∈ U, n k * h.dimv (ModuleCat.of h.H (torRad h C (h.Mo k))) i := by
    have : ∀ k : U, Module.Finite h.H (torRad h C (h.Mo k.1)) := fun k => hfinT k.1 k.2
    have : Module.Finite h.H (ModuleCat.of h.H ((k : U) → Fin (n k.1) → torRad h C (h.Mo k.1))) :=
      inferInstanceAs (Module.Finite h.H ((k : U) → Fin (n k.1) → torRad h C (h.Mo k.1)))
    refine (dimv_le_of_injective h (X := ModuleCat.of h.H (LinearMap.range g))
      (Y := ModuleCat.of h.H ((k : U) → Fin (n k.1) → torRad h C (h.Mo k.1)))
      (LinearMap.range g).subtype (LinearMap.range g).subtype_injective i).trans_eq ?_
    exact dimv_approx h U n (fun k => ModuleCat.of h.H (torRad h C (h.Mo k))) hfinT i
  exact e.le.trans (Nat.add_le_add h1 h2)

/-! ### Display (3.4): torsion classes increase across a wall -/

private theorem wall_module (hirr : IsIrreducible M) {C0 D : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ)
    (hD : D ∈ clusters χ) {r k : B →₀ ℝ} (hw : IsWall χ C0 D r) (hkC : k ∈ C0) (hkD : k ∉ D) (hk : 0 < G r (lpt χ k)) :
    ∃ U : ModuleCat.{0} h.H, Module.Finite h.H U ∧ InF h C0 U ∧ TCl h D U ∧ ∃ c : ℝ, 0 < c ∧ Dh h U = c • r := by
  have hpos := labels_pos (χ := χ) h0
  have hperp : ∀ b ∈ C0, b ≠ k → b ∈ D ∧ G (lpt χ b) r = 0 := fun b hb hbk => wall_perp hw hkC hkD hb hbk
  have hk' : 0 < G (lpt χ k) r := by rwa [F16.Glue.geometricForm_comm]
  have hridge : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → ∀ E E' : Finset (B →₀ ℝ),
      (∀ b ∈ C0, b ≠ k → b ∈ E) → (∀ b ∈ C0, b ≠ k → b ∈ E') → InF h E N → TCl h E' N →
      Dh h N = (G (lpt χ k) (Dh h N) / G (lpt χ k) r) • r := by
    intro N hN E E' hE hE' hf ht
    apply HXP6S3Aux.eq_of_cluster_pairings hirr h0
    intro b hb
    rw [F16.Glue.geometricForm_comm (Dh h N),
      F16.Glue.geometricForm_comm ((G (lpt χ k) (Dh h N) / G (lpt χ k) r) • r), map_smul, smul_eq_mul]
    by_cases hbk : b = k
    · rw [hbk, div_mul_cancel₀ _ hk'.ne']
    · rw [(hperp b hb hbk).2, mul_zero]
      exact le_antisymm (sign_tors h N ht (hE' b hb hbk) (hpos hb))
        (sign_free h N hf (hE b hb hbk) (hpos hb))
  have hC0 : ∀ b ∈ C0, b ≠ k → b ∈ C0 := fun b hb _ => hb
  have hCD : ∀ b ∈ C0, b ≠ k → b ∈ D := fun b hb hbk => (hperp b hb hbk).1

  have hzero : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → TCl h C0 N → InF h D N → Subsingleton N := by
    intro N hN ht hf
    apply subsingleton_of_Dh h N
    have e := hridge N hN D C0 hCD hC0 hf ht
    have h1 := sign_tors h N ht hkC (hpos hkC)
    have h2 : 0 ≤ G (lpt χ k) (Dh h N) / G (lpt χ k) r := by
      by_contra hlt
      have hlt := lt_of_not_ge hlt
      obtain ⟨i, hi⟩ : ∃ i, 0 < r i := by
        have hr0 : r ≠ 0 := fun e0 => by rw [e0, map_zero] at hk'; exact lt_irrefl _ hk'
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hr0
        exact ⟨i, lt_of_le_of_ne (hw.2.2.1.2 i) (Ne.symm hi)⟩
      have h3 := Dh_nonneg h N i
      rw [e, Finsupp.smul_apply, smul_eq_mul] at h3
      exact absurd h3 (not_le.mpr (mul_neg_of_neg_of_pos hlt hi))
    have h4 : G (lpt χ k) (Dh h N) = 0 := by
      have := mul_nonneg h2 hk'.le
      rw [div_mul_cancel₀ _ hk'.ne'] at this
      exact le_antisymm h1 this
    rw [e, h4, zero_div, zero_smul]
  have hle : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → TCl h C0 N → TCl h D N := by
    intro N hN ht
    have hr := radical h hD N
    have := finQuot h N (torRad h D N)
    have hQt : TCl h C0 (ModuleCat.of h.H (N ⧸ torRad h D N)) := by
      intro b hb mb u
      have e := ht b hb mb (u.comp (torRad h D N).mkQ)
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := (torRad h D N).mkQ_surjective x
      exact DFunLike.congr_fun e y
    have hs := hzero _ inferInstance hQt hr.2
    have hs' : Subsingleton (N ⧸ torRad h D N) := hs
    have htop : torRad h D N = ⊤ := Submodule.Quotient.subsingleton_iff.mp hs'
    intro b hb mb u
    apply LinearMap.ext
    intro x
    have hx : x ∈ torRad h D N := by rw [htop]; trivial
    exact DFunLike.congr_fun (hr.1 b hb mb (u.comp (torRad h D N).subtype)) ⟨x, hx⟩
  -- strictness
  have hstrict : ∃ Y : ModuleCat.{0} h.H, Module.Finite h.H Y ∧ TCl h D Y ∧ ¬ TCl h C0 Y := by
    by_contra hno
    have heq : ∀ Y : ModuleCat.{0} h.H, Module.Finite h.H Y → TCl h D Y → TCl h C0 Y := by
      intro Y hY ht
      by_contra hn
      exact hno ⟨Y, hY, ht, hn⟩
    have hFF : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (InF h C0 N ↔ InF h D N) := by
      intro N hN
      constructor
      · intro hf
        have hr := radical h hD N
        have := finSub h N (torRad h D N)
        have hQf : InF h C0 (ModuleCat.of h.H (torRad h D N)) :=
          (isTF h h0).2.1 (ModuleCat.of h.H (torRad h D N)) N (torRad h D N).subtype
            (torRad h D N).subtype_injective hN hf
        have hs : Subsingleton (torRad h D N) :=
          zero_of_tors_free h h0 (ModuleCat.of h.H (torRad h D N)) (heq _ inferInstance hr.1) hQf
        exact inF_of_tor_bot h hD N Submodule.eq_bot_of_subsingleton
      · intro hf
        have hr := radical h h0 N
        have := finSub h N (torRad h C0 N)
        have hQf : InF h D (ModuleCat.of h.H (torRad h C0 N)) :=
          (isTF h hD).2.1 (ModuleCat.of h.H (torRad h C0 N)) N (torRad h C0 N).subtype
            (torRad h C0 N).subtype_injective hN hf
        have hs : Subsingleton (torRad h C0 N) :=
          zero_of_tors_free h hD (ModuleCat.of h.H (torRad h C0 N)) (hle _ inferInstance hr.1) hQf
        exact inF_of_tor_bot h h0 N Submodule.eq_bot_of_subsingleton
    obtain ⟨C, _, huniq⟩ := (P6P34.on_every_model h).2.2.2 _ (isTF h h0)
    have e1 := huniq C0 ⟨h0, fun _ _ => Iff.rfl⟩
    have e2 := huniq D ⟨hD, hFF⟩
    exact hw.1 (e1.trans e2.symm)
  obtain ⟨Y, hY, hYD, hYC⟩ := hstrict
  have hr := radical h h0 Y
  have := finQuot h Y (torRad h C0 Y)
  let U := ModuleCat.of h.H (Y ⧸ torRad h C0 Y)
  have hUf : InF h C0 U := hr.2
  have hUt : TCl h D U := by
    intro b hb mb u
    have e := hYD b hb mb (u.comp (torRad h C0 Y).mkQ)
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (torRad h C0 Y).mkQ_surjective x
    exact DFunLike.congr_fun e y
  have hUfin : Module.Finite h.H U := finQuot h Y (torRad h C0 Y)
  refine ⟨U, hUfin, hUf, hUt, _, ?_, hridge U hUfin C0 D hC0 hCD hUf hUt⟩
  have h1 := sign_free h U hUf hkC (hpos hkC)
  refine lt_of_le_of_ne (div_nonneg h1 hk'.le) (fun e0 => ?_)
  have hD0 : Dh h U = 0 := by
    have := hridge U hUfin C0 D hC0 hCD hUf hUt
    rw [← e0, zero_smul] at this
    exact this
  have hs := subsingleton_of_Dh h U hD0
  have hs' : Subsingleton (Y ⧸ torRad h C0 Y) := hs
  have htop : torRad h C0 Y = ⊤ := Submodule.Quotient.subsingleton_iff.mp hs'
  apply hYC
  intro b hb mb u
  apply LinearMap.ext
  intro x
  have hx : x ∈ torRad h C0 Y := by rw [htop]; trivial
  exact DFunLike.congr_fun (hr.1 b hb mb (u.comp (torRad h C0 Y).subtype)) ⟨x, hx⟩

/-! ### Display (5.4) -/

private def row (X : ModuleCat.{0} h.H) (i : B) : ℝ := ∑ j, (h.dimv X j : ℝ) * (h.ev i j : ℝ)

private theorem row_label (a : B →₀ ℝ) (ma : ModLab χ a) (i : B) :
    row h (h.Mo a) i = 2 * h.lam a * h.t i * G (lpt χ a) (simpleRoot i) :=
  HXP6E31Aux.euler_row h (h.Mo a) a (h.lam a) (h.dimv_Mo a ma) i

private theorem pair_Dh (N : ModuleCat.{0} h.H) (v : B →₀ ℝ) :
    G (Dh h N) v = ∑ i, (h.dimv N i : ℝ) * h.t i * G (simpleRoot i) v := by
  rw [Dh, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul])

private theorem pair_row (N X : ModuleCat.{0} h.H) (v : B →₀ ℝ)
    (hv : ∀ i, 2 * h.t i * G v (simpleRoot i) = row h X i) :
    2 * G (Dh h N) v = (eulerPair h N X : ℝ) := by
  rw [pair_Dh, Finset.mul_sum]
  unfold eulerPair
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e := hv i
  rw [F16.Glue.geometricForm_comm v] at e
  unfold row at e
  calc 2 * ((h.dimv N i : ℝ) * h.t i * G (simpleRoot i) v)
      = (h.dimv N i : ℝ) * (2 * h.t i * G (simpleRoot i) v) := by ring
    _ = ∑ j, (h.dimv N i : ℝ) * (h.dimv X j : ℝ) * (h.ev i j : ℝ) := by
        rw [e, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem pair_Dh_Dh (N X : ModuleCat.{0} h.H) :
    2 * G (Dh h N) (Dh h X) = (eulerPair h N X : ℝ) + (eulerPair h X N : ℝ) := by
  have e1 : 2 * G (Dh h N) (Dh h X) =
      ∑ i, ∑ j, (h.dimv N i : ℝ) * (h.dimv X j : ℝ) * ((h.ev i j : ℝ) + (h.ev j i : ℝ)) := by
    rw [pair_Dh, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [F16.Glue.geometricForm_comm, pair_Dh, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e := h.ev_sym i j
    push_cast at e
    rw [F16.Glue.geometricForm_comm (simpleRoot j) (simpleRoot i), e]
    ring
  rw [e1]
  unfold eulerPair
  push_cast
  rw [Finset.sum_comm (γ := B) (f := fun i j => (h.dimv X i : ℝ) * (h.dimv N j : ℝ) * (h.ev i j : ℝ))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem eq54 (hirr : IsIrreducible M) {C0 : Finset (B →₀ ℝ)} (h0 : C0 ∈ clusters χ) : EQ54 h C0 := by
  intro a ma _ n f hf hsurj
  refine ⟨?_, fun y hy k hk => ?_⟩
  · have hm : gvec h C0 a ∈ Submodule.span ℝ (Set.range (fun b : C0 => lpt χ b)) := by
      rw [HXP6JUAux.span_lpt_of_cluster hirr h0]
      exact Submodule.mem_top
    have hm' : gvec h C0 a ∈ Submodule.span ℝ (lpt χ '' (C0 : Set (B →₀ ℝ))) := by
      rwa [Set.image_eq_range]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hm'
    exact ⟨c, hc.symm⟩
  obtain ⟨U, hUdef⟩ : ∃ U, U = modC χ (P6DOM.Kset χ C0) := ⟨_, rfl⟩
  have hker := approx_ker h hirr h0 a ma n f hf
  revert f hf hsurj hk hker
  rw [← hUdef]
  intro f _ hsurj hk hker
  have hU : ∀ k ∈ U, ModLab χ k ∧ k ∈ P6DOM.Kset χ C0 := fun k hk => by
    rw [hUdef] at hk
    exact ⟨((P6P34.Dictionary.mem_mod (χ := χ) _ k).mp hk).2, ((P6P34.Dictionary.mem_mod (χ := χ) _ k).mp hk).1⟩
  have := h.fin_Mo a ma
  obtain ⟨D, hD, r, hw, hkD, hpos⟩ := K_wall (hU k hk).2
  have hkC : k ∈ C0 := Kset_sub C0 (hU k hk).2
  obtain ⟨V, hVfin, hVf, hVt, c, hc, hDV⟩ := wall_module h hirr h0 hD hw hkC hkD hpos
  have := finSub h (h.Mo a) (torRad h C0 (h.Mo a))
  set T := ModuleCat.of h.H (torRad h C0 (h.Mo a)) with hTdef
  have hfinU : ∀ k ∈ U, Module.Finite h.H (h.Mo k) := fun k hk => h.fin_Mo k (hU k hk).1
  have hdim : ∀ j, h.dimv (h.Mo a) j = h.dimv T j + ∑ k ∈ U, n k * h.dimv (h.Mo k) j := by
    intro j
    have e := dimv_ker_range h (X := h.Mo a)
      (Y := ModuleCat.of h.H ((k : U) → Fin (n k.1) → h.Mo k.1)) f hsurj j
    have e2 := dimv_approx h U n h.Mo hfinU j
    have : Module.Finite h.H (ModuleCat.of h.H (LinearMap.ker f)) := finSub h (h.Mo a) _
    have : Module.Finite h.H T := finSub h (h.Mo a) _
    have e3 : h.dimv (ModuleCat.of h.H (LinearMap.ker f)) j = h.dimv T j :=
      dimv_equiv h (X := ModuleCat.of h.H (LinearMap.ker f)) (Y := T) (LinearEquiv.ofEq _ _ hker) j
    rw [e, e2, e3]
  let v : B →₀ ℝ := h.lam a • lpt χ a - ∑ k ∈ U, ((n k : ℝ) * h.lam k) • lpt χ k
  have hv : ∀ i, 2 * h.t i * G v (simpleRoot i) = row h T i := by
    intro i
    have hrow : row h (h.Mo a) i = row h T i + ∑ k ∈ U, (n k : ℝ) * row h (h.Mo k) i := by
      unfold row
      have : ∀ j, (h.dimv (h.Mo a) j : ℝ) * (h.ev i j : ℝ) =
          (h.dimv T j : ℝ) * (h.ev i j : ℝ) + ∑ k ∈ U, (n k : ℝ) * ((h.dimv (h.Mo k) j : ℝ) * (h.ev i j : ℝ)) := by
        intro j
        rw [hdim j]
        push_cast
        rw [add_mul, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl (fun k _ => by ring))
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum]))
    have hl : G v (simpleRoot i) = h.lam a * G (lpt χ a) (simpleRoot i) -
        ∑ k ∈ U, ((n k : ℝ) * h.lam k) * G (lpt χ k) (simpleRoot i) := by
      simp only [v, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
    have hs : ∑ k ∈ U, (n k : ℝ) * row h (h.Mo k) i =
        2 * h.t i * ∑ k ∈ U, ((n k : ℝ) * h.lam k) * G (lpt χ k) (simpleRoot i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [row_label h k (hU k hk).1]
      ring
    rw [row_label h a ma, hs] at hrow
    rw [hl]
    linear_combination hrow
  have hvr := pair_row h V T v hv
  have hDD := pair_Dh_Dh h V T
  have hTt : TCl h C0 T := (radical h h0 (h.Mo a)).1
  have hfinT : Module.Finite h.H T := finSub h (h.Mo a) _
  have hhom : homDim h T V = 0 :=
    HXP6E31Aux.homDim_zero h ((tcl_iff h h0 T).mp hTt V hVfin hVf)
  have hext := extDim_nonneg h (N := T) (X := V) hfinT hVfin
  have hTV : (eulerPair h T V : ℝ) ≤ 0 := by
    unfold extDim at hext
    exact_mod_cast (show eulerPair h T V ≤ 0 by omega)
  have hkey : 0 ≤ G (Dh h V) (v - Dh h T) := by
    rw [map_sub]
    linarith
  rw [hDV, map_smul, LinearMap.smul_apply, smul_eq_mul] at hkey
  have hkey' : 0 ≤ G r (v - Dh h T) := nonneg_of_mul_nonneg_right hkey hc
  have hg : h.lam a • gvec h C0 a = h.lam a • lpt χ a - Dh h T := by
    unfold gvec
    rw [ite_eq_left ma, smul_sub, smul_smul, mul_inv_cancel₀ (h.lam_pos a ma).ne', one_smul]
    rfl
  have hvD : v - Dh h T = h.lam a • gvec h C0 a - ∑ k ∈ U, ((n k : ℝ) * h.lam k) • lpt χ k := by
    rw [hg]
    simp only [v]
    abel
  have hr0 : ∀ b ∈ C0, b ≠ k → G r (lpt χ b) = 0 := by
    intro b hb hbk
    rw [F16.Glue.geometricForm_comm]
    exact (wall_perp hw hkC hkD hb hbk).2
  have h1 : G r (gvec h C0 a) = y k * G r (lpt χ k) := by
    rw [hy, pair_sum, Finset.sum_eq_single k]
    · intro b hb hbk
      rw [hr0 b hb hbk, mul_zero]
    · exact fun hn => absurd hkC hn
  have h2 : G r (∑ k ∈ U, ((n k : ℝ) * h.lam k) • lpt χ k) = ((n k : ℝ) * h.lam k) * G r (lpt χ k) := by
    rw [pair_sum, Finset.sum_eq_single k]
    · intro b hb hbk
      rw [hr0 b (Kset_sub C0 (hU b hb).2) hbk, mul_zero]
    · exact fun hn => absurd hk hn
  rw [hvD, map_sub, map_smul, smul_eq_mul, h1, h2] at hkey'
  have h3 : 0 ≤ (h.lam a * y k - (n k : ℝ) * h.lam k) * G r (lpt χ k) := by
    nlinarith
  have h4 := nonneg_of_mul_nonneg_left h3 hpos
  linarith

theorem unitProof_P6MOD51 : UNIT_P6MOD51 := by
  intro B W _ _ M _ _ cs hirr χ h C0 h0
  exact ⟨eq51 h hirr h0, eq52 h hirr h0, eq53 h hirr h0, eq54 h hirr h0⟩

theorem on_some_model (hirr : IsIrreducible M) (hcr : IsCryst M) (χ : Bicolouring cs) :
    ∃ h : HerdModel χ, ∀ C0 ∈ clusters χ, EQ51 h C0 ∧ EQ52 h C0 ∧ EQ53 h C0 ∧ EQ54 h C0 := by
  obtain ⟨h⟩ := P6HERDFULL.herdFull B W M cs hirr hcr χ
  exact ⟨h, fun C0 h0 => ⟨eq51 h hirr h0, eq52 h hirr h0, eq53 h hirr h0, eq54 h hirr h0⟩⟩

end P6MOD51
