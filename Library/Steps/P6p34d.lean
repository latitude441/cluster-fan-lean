/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6ju

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6HLAY

open F1 F16 P6V
open scoped ModuleCat.Algebra

attribute [local instance] F16.CPFVtx.linearOrder

/-! ### Labels -/

section Labels

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `d_a = c_w a`: the root of the label `a` in the normalisation of the dimension vectors. -/
noncomputable def dv (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (χ.prod false) a

/-- A module label: an almost positive root `a` whose `d_a` is a positive root (the labels not in the last set). -/
def ModLab (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop := a ∈ aPos cs ∧ IsNonneg (dv χ a)

/-- A last label: an almost positive root `a` with `d_a` not positive (then `d_a` is minus a dimension vector of an injective). -/
def LastLab (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop := a ∈ aPos cs ∧ ¬ IsNonneg (dv χ a)

end Labels

/-! ### Module-theoretic notions over a ring -/

section Modules

variable {H : Type} [Ring H]

/-- A ring is (left) hereditary if every submodule of a projective module is projective. -/
def IsHeredRing (H : Type) [Ring H] : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module H P] [Module.Projective H P] (Q : Submodule H P), Module.Projective H Q

/-- `Ext^1(N, X) = 0`: every short exact sequence `0 → X → E → N → 0` splits. -/
def ExtZero (N X : ModuleCat.{0} H) : Prop :=
  ∀ (E : ModuleCat.{0} H) (f : X →ₗ[H] E) (g : E →ₗ[H] N), Function.Injective f → Function.Surjective g →
    Function.Exact f g → ∃ s : N →ₗ[H] E, g.comp s = LinearMap.id

/-- `Hom(N, X) = 0`. -/
def HomZero (N X : ModuleCat.{0} H) : Prop := ∀ f : N →ₗ[H] X, f = 0

/-- A non-zero module with no non-trivial direct decomposition. -/
def IndecMod (N : ModuleCat.{0} H) : Prop :=
  Nontrivial N ∧ ∀ p q : Submodule H N, IsCompl p q → p = ⊥ ∨ q = ⊥

end Modules

/-! ### The model -/

section Model

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The hereditary algebra of `W`** with its modules on the labels of `χ` (the sixth paper, subsection "The hereditary algebra"
and (3.1), (3.2)). -/
structure HerdModel (χ : Bicolouring cs) where
  /-- the base field (algebraically closed for the simply laced types, finite for the species types) -/
  k : Type
  [fieldk : Field k]
  /-- the finite-dimensional hereditary algebra -/
  H : Type
  [ringH : Ring H]
  [algH : Algebra k H]
  [finH : Module.Finite k H]
  hered : IsHeredRing H
  /-- the module of a label (only the values on module labels are used) -/
  Mo : (B →₀ ℝ) → ModuleCat.{0} H
  fin_Mo : ∀ a, ModLab χ a → Module.Finite H (Mo a)
  indec_Mo : ∀ a, ModLab χ a → IndecMod (Mo a)
  inj_Mo : ∀ a b, ModLab χ a → ModLab χ b → Nonempty (Mo a ≅ Mo b) → a = b
  all_Mo : ∀ N : ModuleCat.{0} H, Module.Finite H N → IndecMod N → ∃ a, ModLab χ a ∧ Nonempty (N ≅ Mo a)
  /-- the simple modules, one for each node -/
  S : B → ModuleCat.{0} H
  simple_S : ∀ i, IsSimpleModule H (S i)
  inj_S : ∀ i j, Nonempty (S i ≅ S j) → i = j
  all_S : ∀ N : ModuleCat.{0} H, IsSimpleModule H N → ∃ i, Nonempty (N ≅ S i)
  /-- dimension vectors -/
  dimv : ModuleCat.{0} H → B → ℕ
  dimv_S : ∀ i, dimv (S i) = Pi.single i 1
  dimv_add : ∀ (X Y Z : ModuleCat.{0} H), Module.Finite H Y → ∀ (f : X →ₗ[H] Y) (g : Y →ₗ[H] Z),
    Function.Injective f → Function.Surjective g → Function.Exact f g → dimv Y = dimv X + dimv Z
  /-- the lengths of the crystallographic simple roots `t_i α_i` -/
  t : B → ℝ
  t_pos : ∀ i, 0 < t i
  t_sq : ∀ i, t i ^ 2 = (Module.finrank k (S i ⟶ S i) : ℝ)
  /-- the factor of the chain of a label (crystallographic `l_a` = `lam a` times the library `l_a`) -/
  lam : (B →₀ ℝ) → ℝ
  lam_pos : ∀ a, ModLab χ a → 0 < lam a
  dimv_Mo : ∀ a, ModLab χ a → ∀ i, (dimv (Mo a) i : ℝ) * t i = lam a * dv χ a i
  /-- the Euler form on the simple basis -/
  ev : B → B → ℤ
  euler : ∀ (N X P0 P1 : ModuleCat.{0} H), Module.Finite H N → Module.Finite H X → Module.Finite H P0 →
    Module.Finite H P1 → Module.Projective H P0 → Module.Projective H P1 → ∀ (f : P1 →ₗ[H] P0) (g : P0 →ₗ[H] N),
    Function.Injective f → Function.Surjective g → Function.Exact f g →
      (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
        = ∑ i, ∑ j, (dimv N i : ℤ) * (dimv X j : ℤ) * ev i j
  /-- the symmetrised Euler form is the crystallographic inner product -/
  ev_sym : ∀ i j, ((ev i j + ev j i : ℤ) : ℝ)
    = 2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)
  /-- the indecomposable injective modules, one for each node -/
  Inj : B → ModuleCat.{0} H
  fin_Inj : ∀ i, Module.Finite H (Inj i)
  injective_Inj : ∀ i, Module.Injective H (Inj i)
  indec_Inj : ∀ i, IndecMod (Inj i)
  soc_Inj : ∀ i, ∃ f : S i →ₗ[H] Inj i, Function.Injective f
  /-- the node of a last label `a` (`X_a = I_(node a)[-1]`) -/
  node : (B →₀ ℝ) → B
  node_bij : Set.BijOn node {a | LastLab χ a} Set.univ
  dimv_Inj : ∀ a, LastLab χ a → ∃ μ : ℝ, 0 < μ ∧ ∀ i, (dimv (Inj (node a)) i : ℝ) * t i = -(μ * dv χ a i)
  /-- `τ⁻ M_(Ra) = M_a` and the Auslander-Reiten formula `Ext^1(N, M_(Ra)) = 0 ↔ Hom(M_a, N) = 0` -/
  translate : ∀ a b, ModLab χ a → ModLab χ b → Rphi χ a = b → ∀ N : ModuleCat.{0} H, Module.Finite H N →
    (ExtZero N (Mo b) ↔ HomZero (Mo a) N)
  /-- a module label with no module label before it in its `R`-chain has an injective module (`τ⁻ M = 0`) -/
  injective_of_first : ∀ b, ModLab χ b → (¬ ∃ a, ModLab χ a ∧ Rphi χ a = b) → Module.Injective H (Mo b)
  /-- every indecomposable is exceptional: no self-extensions -/
  rigid : ∀ a, ModLab χ a → ExtZero (Mo a) (Mo a)
  /-- (3.2), two module labels -/
  compat_mod : ∀ a b, ModLab χ a → ModLab χ b → a ≠ b →
    ((Compat χ a b ∧ Compat χ b a) ↔ (ExtZero (Mo a) (Mo b) ∧ ExtZero (Mo b) (Mo a)))
  /-- (3.2), a module label and a last label -/
  compat_last : ∀ a b, ModLab χ a → LastLab χ b → ((Compat χ a b ∧ Compat χ b a) ↔ HomZero (Mo a) (Inj (node b)))
  /-- (3.2), any two last labels are compatible -/
  compat_lasts : ∀ a b, LastLab χ a → LastLab χ b → a ≠ b → Compat χ a b

attribute [instance] HerdModel.fieldk HerdModel.ringH HerdModel.algH HerdModel.finH

variable {χ : Bicolouring cs}

/-- `N` lies in the torsion class `T_C = {N : Hom(N, M_b) = 0 for b ∈ C}`. -/
def TCl (h : HerdModel χ) (C : Finset (B →₀ ℝ)) (N : ModuleCat.{0} h.H) : Prop :=
  ∀ b ∈ C, ModLab χ b → HomZero N (h.Mo b)

/-- The torsion radical `t_C X`: the largest submodule of `X` in `T_C`. -/
def torRad (h : HerdModel χ) (C : Finset (B →₀ ℝ)) (X : ModuleCat.{0} h.H) : Submodule h.H X :=
  sSup {Q : Submodule h.H X | TCl h C (ModuleCat.of h.H Q)}

open Classical in
/-- `g^C_a = l_a - dimv t_C M_a` (equation (3.3) of the text, written in the library normalisation of `l_a`);
`M_a = 0` for a last label. -/
noncomputable def gvec (h : HerdModel χ) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ModLab χ a then
    lpt χ a - (h.lam a)⁻¹ •
      ∑ i, ((h.dimv (ModuleCat.of h.H (torRad h C (h.Mo a))) i : ℝ) * h.t i) • simpleRoot i
  else lpt χ a

end Model

/-- for the simply laced types the path algebra: every finite
irreducible crystallographic Coxeter system with a bicolouring has a model. -/
def HERD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → ∀ (χ : Bicolouring cs), Nonempty (HerdModel χ)

end P6HLAY

namespace P6P34

open F1 F16 P6V P6HLAY

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

open Classical in
/-- The module labels of a set of labels: the summands of `M_C`. -/
noncomputable def modC (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) := C.filter (ModLab χ)

open Classical in
/-- The nodes of the last labels of a set of labels: the summands `I_i` of `I_C`. -/
noncomputable def nodeC (h : HerdModel χ) (C : Finset (B →₀ ℝ)) : Finset B := (C.filter (LastLab χ)).image h.node

/-- `(⊕_(a ∈ U) M_a, ⊕_(i ∈ J) I_i)` is a basic support `τ⁻`-tilting pair: `U` a set of module labels with `Hom(τ⁻M_b, M_c) = 0`
(`τ⁻M_b = M_a` when `R a = b`, else `0`), `Hom(M, I) = 0`, and `|U| + |J| = n`. -/
def IsPair (h : HerdModel χ) (U : Finset (B →₀ ℝ)) (J : Finset B) : Prop :=
  (∀ a ∈ U, ModLab χ a) ∧
  (∀ b ∈ U, ∀ a, ModLab χ a → Rphi χ a = b → ∀ c ∈ U, HomZero (h.Mo a) (h.Mo c)) ∧
  (∀ a ∈ U, ∀ i ∈ J, HomZero (h.Mo a) (h.Inj i)) ∧
  U.card + J.card = Fintype.card B

/-- `N ∈ Sub M_U`: `N` embeds into a finite power of `⊕_(b ∈ U) M_b`. -/
def SubU (h : HerdModel χ) (U : Finset (B →₀ ℝ)) (N : ModuleCat.{0} h.H) : Prop :=
  ∃ m : ℕ, ∃ f : N →ₗ[h.H] (Fin m → (b : U) → h.Mo b.1), Function.Injective f

/-- `N ∈ (τ⁻M_U)^⊥ ∩ ^⊥I_J`. -/
def PerpU (h : HerdModel χ) (U : Finset (B →₀ ℝ)) (J : Finset B) (N : ModuleCat.{0} h.H) : Prop :=
  (∀ b ∈ U, ∀ a, ModLab χ a → Rphi χ a = b → HomZero (h.Mo a) N) ∧ (∀ i ∈ J, HomZero N (h.Inj i))

/-- A torsion-free class of `mod H`: contains the zero modules, closed under submodules and extensions (finitely generated
modules; only those are in `mod H`). -/
def IsTF (h : HerdModel χ) (F : ModuleCat.{0} h.H → Prop) : Prop :=
  (∀ X : ModuleCat.{0} h.H, Subsingleton X → F X) ∧
  (∀ (X Y : ModuleCat.{0} h.H) (f : X →ₗ[h.H] Y), Function.Injective f → Module.Finite h.H Y → F Y → F X) ∧
  (∀ (X Y Z : ModuleCat.{0} h.H) (f : X →ₗ[h.H] Y) (g : Y →ₗ[h.H] Z), Function.Injective f → Function.Surjective g →
    Function.Exact f g → Module.Finite h.H Y → F X → F Z → F Y)

/-- **The cited dual lemma of `τ`-tilting theory** (Adachi-Iyama-Reiten, AIR-SUB, on this representation-finite algebra): for a
support `τ⁻`-tilting pair, `Sub M` is a torsion-free class and equals `(τ⁻M)^⊥ ∩ ^⊥I`; and every torsion-free class is `Sub M` for
exactly one basic support `τ⁻`-tilting pair. -/
def AIRSUB (h : HerdModel χ) : Prop :=
  (∀ U J, IsPair h U J → IsTF h (SubU h U) ∧
    ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (SubU h U N ↔ PerpU h U J N)) ∧
  (∀ F : ModuleCat.{0} h.H → Prop, IsTF h F →
    ∃! p : Finset (B →₀ ℝ) × Finset B, IsPair h p.1 p.2 ∧
      ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (F N ↔ SubU h p.1 N))

/-- `F_C = {N : Hom_D(N, X_b[1]) = 0 for b ∈ C}`: `Ext^1(N, M_b) = 0` at a module label, `Hom(N, I_(node b)) = 0` at a last label. -/
def InF (h : HerdModel χ) (C : Finset (B →₀ ℝ)) (N : ModuleCat.{0} h.H) : Prop :=
  ∀ b ∈ C, (ModLab χ b → ExtZero N (h.Mo b)) ∧ (LastLab χ b → HomZero N (h.Inj (h.node b)))

/-- Proposition 3.4 on a model `h`: the four clauses. -/
def PROP34 (h : HerdModel χ) : Prop :=
  (∀ C ∈ clusters χ, IsPair h (modC χ C) (nodeC h C)) ∧
  (∀ C ∈ clusters χ, ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (SubU h (modC χ C) N ↔ InF h C N)) ∧
  (∀ C ∈ clusters χ, IsTF h (InF h C) ∧ ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
    (TCl h C N ↔ ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → InF h C X → HomZero N X)) ∧
  (∀ F : ModuleCat.{0} h.H → Prop, IsTF h F →
    ∃! C : Finset (B →₀ ℝ), C ∈ clusters χ ∧
      ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (F N ↔ InF h C N))

/-- for every finite irreducible crystallographic bicoloured system and every model on which
the cited dual lemma holds, the four clauses of Proposition 3.4. -/
def UNIT_P6P34 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → ∀ (χ : Bicolouring cs) (h : HerdModel χ), AIRSUB h → PROP34 h

end P6P34

namespace P6P34.Dictionary

open F1 F16 P6V P6HLAY
open scoped ModuleCat.Algebra
open Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

section
variable {H : Type} [Ring H]

theorem extZero_injective (N X : ModuleCat.{0} H) (hi : Module.Injective H X) :
    ExtZero N X := by
  intro Y f g hf hg he
  letI : Module.Injective H X := hi
  obtain ⟨r, hr⟩ := Module.Injective.out f hf (LinearMap.id : X →ₗ[H] X)
  exact ((he.split_tfae hf hg).out 1 2 rfl rfl).mpr ⟨r, LinearMap.ext hr⟩

end

variable (h : HerdModel χ)

theorem ext_iff (b : B →₀ ℝ) (hb : ModLab χ b)
    (N : ModuleCat.{0} h.H) (hN : Module.Finite h.H N) :
    ExtZero N (h.Mo b) ↔
      ∀ a, ModLab χ a → Rphi χ a = b → HomZero (h.Mo a) N := by
  constructor
  · intro e a ha hab
    exact (h.translate a b ha hb hab N hN).mp e
  · intro e
    by_cases hp : ∃ a, ModLab χ a ∧ Rphi χ a = b
    · obtain ⟨a, ha, hab⟩ := hp
      exact (h.translate a b ha hb hab N hN).mpr (e a ha hab)
    · exact extZero_injective N _ (h.injective_of_first b hb hp)

theorem finite_sub {X Y : ModuleCat.{0} h.H} (f : X →ₗ[h.H] Y)
    (hf : Function.Injective f) (hy : Module.Finite h.H Y) : Module.Finite h.H X := by
  letI : Module.Finite h.H Y := hy
  letI : Module.Finite h.k Y := Module.Finite.trans h.H Y
  letI : IsNoetherian h.H Y := isNoetherian_of_tower h.k inferInstance
  exact Module.Finite.of_injective f hf

theorem tf_congr {F G : ModuleCat.{0} h.H → Prop}
    (eqv : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (F N ↔ G N))
    (hF : IsTF h F) : IsTF h G := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hz
    letI : Subsingleton N := hz
    exact (eqv N inferInstance).mp (hF.1 N hz)
  · intro X Y f hf hy gy
    exact (eqv X (finite_sub h f hf hy)).mp
      (hF.2.1 X Y f hf hy ((eqv Y hy).mpr gy))
  · intro X Y Z f g hf hg he hy gx gz
    letI : Module.Finite h.H Y := hy
    have hz : Module.Finite h.H Z := Module.Finite.of_surjective g hg
    exact (eqv Y hy).mp (hF.2.2 X Y Z f g hf hg he hy
      ((eqv X (finite_sub h f hf hy)).mpr gx) ((eqv Z hz).mpr gz))

theorem mem_mod (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) :
    a ∈ modC χ C ↔ a ∈ C ∧ ModLab χ a := by
  exact Finset.mem_filter

theorem mem_node (C : Finset (B →₀ ℝ)) (i : B) :
    i ∈ nodeC h C ↔ ∃ b ∈ C, LastLab χ b ∧ h.node b = i := by
  constructor
  · intro hi
    obtain ⟨b, hb, e⟩ := Finset.mem_image.mp hi
    exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, e⟩
  · rintro ⟨b, hb, lb, rfl⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, lb⟩, rfl⟩

theorem node_inj {a b : B →₀ ℝ} (ha : LastLab χ a) (hb : LastLab χ b)
    (e : h.node a = h.node b) : a = b :=
  h.node_bij.2.1 ha hb e

theorem mod_or_last {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ModLab χ a ∨ LastLab χ a := by
  by_cases hp : IsNonneg (dv χ a)
  · exact Or.inl ⟨ha, hp⟩
  · exact Or.inr ⟨ha, hp⟩

theorem count (C : Finset (B →₀ ℝ)) (hc : C ⊆ aPos cs) :
    (modC χ C).card + (nodeC h C).card = C.card := by
  have ei : (nodeC h C).card = (C.filter (LastLab χ)).card := by
    unfold nodeC
    apply Finset.card_image_iff.mpr
    intro a ha b hb e
    exact node_inj h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 e
  have ef : C.filter (LastLab χ) = C.filter (fun a => ¬ ModLab χ a) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, la⟩
      exact ⟨ha, fun ma => la.2 ma.2⟩
    · rintro ⟨ha, na⟩
      exact ⟨ha, (mod_or_last (χ := χ) (hc ha)).resolve_left na⟩
  rw [ei, ef]
  exact Finset.card_filter_add_card_filter_not (s := C) (ModLab χ)

noncomputable def labels (U : Finset (B →₀ ℝ)) (J : Finset B) : Finset (B →₀ ℝ) :=
  (aPos cs).filter (fun a => a ∈ U ∨ LastLab χ a ∧ h.node a ∈ J)

theorem labels_sub (U : Finset (B →₀ ℝ)) (J : Finset B) :
    labels h U J ⊆ aPos cs := Finset.filter_subset _ _

theorem labels_mod {U : Finset (B →₀ ℝ)} (J : Finset B)
    (mu : ∀ a ∈ U, ModLab χ a) : modC χ (labels h U J) = U := by
  ext a
  rw [mem_mod]
  constructor
  · rintro ⟨ha, ma⟩
    exact (Finset.mem_filter.mp ha).2.resolve_right (fun e => e.1.2 ma.2)
  · intro ha
    exact ⟨Finset.mem_filter.mpr ⟨(mu a ha).1, Or.inl ha⟩, mu a ha⟩

theorem labels_node {U : Finset (B →₀ ℝ)} (J : Finset B)
    (mu : ∀ a ∈ U, ModLab χ a) : nodeC h (labels h U J) = J := by
  ext i
  rw [mem_node]
  constructor
  · rintro ⟨a, ha, la, rfl⟩
    exact ((Finset.mem_filter.mp ha).2.resolve_left (fun hu => la.2 (mu a hu).2)).2
  · intro hi
    obtain ⟨b, hb, hbi⟩ := h.node_bij.2.2 (Set.mem_univ i)
    have lb : LastLab χ b := hb
    exact ⟨b, Finset.mem_filter.mpr ⟨lb.1, Or.inr ⟨lb, hbi.symm ▸ hi⟩⟩, lb, hbi⟩

theorem labels_filters (C : Finset (B →₀ ℝ)) (hc : C ⊆ aPos cs) :
    labels h (modC χ C) (nodeC h C) = C := by
  ext a
  constructor
  · intro ha
    rcases (Finset.mem_filter.mp ha).2 with hu | ⟨la, hi⟩
    · exact ((mem_mod (χ := χ) C a).mp hu).1
    · obtain ⟨b, hb, lb, he⟩ := (mem_node h C _).mp hi
      exact (node_inj h lb la he) ▸ hb
  · intro ha
    refine Finset.mem_filter.mpr ⟨hc ha, ?_⟩
    rcases mod_or_last (χ := χ) (hc ha) with ma | la
    · exact Or.inl ((mem_mod (χ := χ) C a).mpr ⟨ha, ma⟩)
    · exact Or.inr ⟨la, (mem_node h C _).mpr ⟨a, ha, la, rfl⟩⟩

def Good (U : Finset (B →₀ ℝ)) (J : Finset B) : Prop :=
  (∀ a ∈ U, ModLab χ a) ∧ ∀ a ∈ U, PerpU h U J (h.Mo a)

theorem pair_iff (U : Finset (B →₀ ℝ)) (J : Finset B) :
    IsPair h U J ↔ Good h U J ∧ U.card + J.card = Fintype.card B := by
  constructor
  · rintro ⟨mu, hh, hi, hn⟩
    exact ⟨⟨mu, fun a ha => ⟨fun b hb c mc e => hh b hb c mc e a ha, hi a ha⟩⟩, hn⟩
  · rintro ⟨⟨mu, pp⟩, hn⟩
    exact ⟨mu, fun b hb c mc e a ha => (pp a ha).1 b hb c mc e,
      fun a ha => (pp a ha).2, hn⟩

theorem face_good {C : Finset (B →₀ ℝ)} (hc : C ∈ gammaC χ) :
    Good h (modC χ C) (nodeC h C) := by
  have compatible := ((F16.CpfApi.mem_gammaC_iff χ C).mp hc).2
  refine ⟨fun a ha => ((mem_mod (χ := χ) C a).mp ha).2, ?_⟩
  intro c hc'
  obtain ⟨cc, mc⟩ := (mem_mod (χ := χ) C c).mp hc'
  constructor
  · intro b hb a ma e
    obtain ⟨cb, mb⟩ := (mem_mod (χ := χ) C b).mp hb
    apply (h.translate a b ma mb e _ (h.fin_Mo c mc)).mp
    by_cases hcb : c = b
    · subst c
      exact h.rigid b mb
    · exact ((h.compat_mod c b mc mb hcb).mp
        ⟨compatible c cc b cb hcb, compatible b cb c cc (Ne.symm hcb)⟩).1
  · intro i hi
    obtain ⟨b, cb, lb, rfl⟩ := (mem_node h C i).mp hi
    have hcb : c ≠ b := fun e => lb.2 ((show ModLab χ b from e ▸ mc).2)
    exact (h.compat_last c b mc lb).mp
      ⟨compatible c cc b cb hcb, compatible b cb c cc (Ne.symm hcb)⟩

theorem good_face {U : Finset (B →₀ ℝ)} {J : Finset B} (hu : Good h U J) :
    labels h U J ∈ gammaC χ := by
  have ee : ∀ a ∈ U, ∀ b ∈ U, ExtZero (h.Mo a) (h.Mo b) := by
    intro a ha b hb
    exact (ext_iff h b (hu.1 b hb) _ (h.fin_Mo a (hu.1 a ha))).mpr
      ((hu.2 a ha).1 b hb)
  refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨labels_sub h U J, ?_⟩
  intro a ha b hb hab
  rcases (Finset.mem_filter.mp ha).2 with ua | ⟨la, ia⟩ <;>
    rcases (Finset.mem_filter.mp hb).2 with ub | ⟨lb, ib⟩
  · exact ((h.compat_mod a b (hu.1 a ua) (hu.1 b ub) hab).mpr
      ⟨ee a ua b ub, ee b ub a ua⟩).1
  · exact ((h.compat_last a b (hu.1 a ua) lb).mpr ((hu.2 a ua).2 _ ib)).1
  · exact ((h.compat_last b a (hu.1 b ub) la).mpr ((hu.2 b ub).2 _ ia)).2
  · exact h.compat_lasts a b la lb hab

theorem cluster_iff (C : Finset (B →₀ ℝ)) :
    C ∈ clusters χ ↔ C ∈ gammaC χ ∧ C.card = Fintype.card B := by
  letI : LinearOrder (B →₀ ℝ) := P6V.rootOrder B
  change C ∈ F1.facets (gammaC χ) ↔ _
  rw [F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨gc, mx⟩
    obtain ⟨D, gd, cd, nd⟩ := (F60.gamma_pure cs χ C gc).2
    exact ⟨gc, (congrArg Finset.card (mx D gd cd)).trans nd⟩
  · rintro ⟨gc, nc⟩
    refine ⟨gc, ?_⟩
    intro D gd cd
    exact Finset.eq_of_subset_of_card_le cd
      ((F60.gamma_pure cs χ D gd).1.trans_eq nc.symm)

theorem pair_cluster {U : Finset (B →₀ ℝ)} {J : Finset B} (hp : IsPair h U J) :
    labels h U J ∈ clusters χ := by
  obtain ⟨hu, hn⟩ := (pair_iff h U J).mp hp
  refine (cluster_iff (χ := χ) _).mpr ⟨good_face h hu, ?_⟩
  rw [← count h _ (labels_sub h U J), labels_mod h J hu.1, labels_node h J hu.1, hn]

theorem cluster_pair {C : Finset (B →₀ ℝ)} (hc : C ∈ clusters χ) :
    IsPair h (modC χ C) (nodeC h C) := by
  obtain ⟨gc, nc⟩ := (cluster_iff (χ := χ) C).mp hc
  exact (pair_iff h _ _).mpr ⟨face_good h gc, (count h C
    ((F16.CpfApi.mem_gammaC_iff χ C).mp gc).1).trans nc⟩

theorem perp_iff (C : Finset (B →₀ ℝ)) (N : ModuleCat.{0} h.H)
    (hn : Module.Finite h.H N) :
    PerpU h (modC χ C) (nodeC h C) N ↔ InF h C N := by
  constructor
  · intro p b hb
    exact ⟨fun mb => (ext_iff h b mb N hn).mpr
      (p.1 b ((mem_mod (χ := χ) C b).mpr ⟨hb, mb⟩)),
      fun lb => p.2 _ ((mem_node h C _).mpr ⟨b, hb, lb, rfl⟩)⟩
  · intro p
    constructor
    · intro b hb
      obtain ⟨cb, mb⟩ := (mem_mod (χ := χ) C b).mp hb
      exact (ext_iff h b mb N hn).mp ((p b cb).1 mb)
    · intro i hi
      obtain ⟨b, hb, lb, rfl⟩ := (mem_node h C i).mp hi
      exact (p b hb).2 lb

theorem hom_sub {U : Finset (B →₀ ℝ)} {N X : ModuleCat.{0} h.H}
    (hs : SubU h U X) (hz : ∀ b ∈ U, HomZero N (h.Mo b)) : HomZero N X := by
  obtain ⟨m, f, hf⟩ := hs
  intro g
  apply LinearMap.ext
  intro x
  change g x = 0
  apply hf
  rw [map_zero]
  funext i b
  let u : N →ₗ[h.H] h.Mo b.1 :=
    (LinearMap.proj (R := h.H) (φ := fun b : U => ↥(h.Mo b.1)) b).comp
      ((LinearMap.proj (R := h.H) (φ := fun _ : Fin m => (b : U) → h.Mo b.1) i).comp (f.comp g))
  exact DFunLike.congr_fun (hz b.1 b.2 u) x

theorem torsion {C : Finset (B →₀ ℝ)} (hc : C ∈ clusters χ)
    (eqv : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
        (SubU h (modC χ C) N ↔ InF h C N)) (N : ModuleCat.{0} h.H) :
    TCl h C N ↔ ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → InF h C X → HomZero N X := by
  constructor
  · intro ht X hx fx
    apply hom_sub h ((eqv X hx).mpr fx)
    intro b hb
    obtain ⟨cb, mb⟩ := (mem_mod (χ := χ) C b).mp hb
    exact ht b cb mb
  · intro ht b cb mb
    have hg := face_good h ((cluster_iff (χ := χ) C).mp hc).1
    have ep := hg.2 b ((mem_mod (χ := χ) C b).mpr ⟨cb, mb⟩)
    exact ht _ (h.fin_Mo b mb) ((perp_iff h C _ (h.fin_Mo b mb)).mp ep)

theorem proposition_of_air (air : AIRSUB h) : PROP34 h := by
  have eqv : ∀ C ∈ clusters χ, ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
      (SubU h (modC χ C) N ↔ InF h C N) := by
    intro C hc N hn
    exact ((air.1 _ _ (cluster_pair h hc)).2 N hn).trans (perp_iff h C N hn)
  refine ⟨fun _ hc => cluster_pair h hc, eqv, ?_, ?_⟩
  · intro C hc
    exact ⟨tf_congr h (eqv C hc) (air.1 _ _ (cluster_pair h hc)).1,
      fun N _ => torsion h hc (eqv C hc) N⟩
  · intro F hf
    obtain ⟨⟨U, J⟩, pu, uniq⟩ := air.2 F hf
    have hp : IsPair h U J := pu.1
    have cl := pair_cluster h hp
    refine ⟨labels h U J, ⟨cl, ?_⟩, ?_⟩
    · intro N hn
      have e := eqv _ cl N hn
      rw [labels_mod h J hp.1] at e
      exact (pu.2 N hn).trans e
    · rintro C ⟨hc, ef⟩
      have e : (modC χ C, nodeC h C) = (U,J) :=
        uniq (modC χ C, nodeC h C) ⟨cluster_pair h hc,
          fun N hn => (ef N hn).trans (eqv C hc N hn).symm⟩
      have gc := ((cluster_iff (χ := χ) C).mp hc).1
      have sub := ((F16.CpfApi.mem_gammaC_iff χ C).mp gc).1
      have eu : modC χ C = U := congrArg Prod.fst e
      have ej : nodeC h C = J := congrArg Prod.snd e
      rw [← eu, ← ej]
      exact (labels_filters h C sub).symm

end P6P34.Dictionary

namespace P6P34.Dictionary

open F1 F16 P6V P6HLAY
open scoped ModuleCat.Algebra
open Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

section Maps

variable {H : Type} [Ring H]

def Lifts {A X I : Type} [AddCommGroup A] [Module H A] [AddCommGroup X] [Module H X]
    [AddCommGroup I] [Module H I] (f : A →ₗ[H] I) (g : X →ₗ[H] I) : Prop :=
  ∃ t : X →ₗ[H] A, ∀ x, f (t x) = g x

theorem descends {K Y X I : Type}
    [AddCommGroup K] [Module H K] [AddCommGroup Y] [Module H Y]
    [AddCommGroup X] [Module H X] [AddCommGroup I] [Module H I]
    {i : K →ₗ[H] Y} {p : Y →ₗ[H] X} (hp : Function.Surjective p)
    (he : Function.Exact i p) (v : Y →ₗ[H] I) (hv : ∀ z, v (i z) = 0) :
    ∃ u : X →ₗ[H] I, ∀ y, u (p y) = v y := by
  have hle : LinearMap.range i ≤ LinearMap.ker v := by
    rintro _ ⟨z, rfl⟩
    exact hv z
  refine ⟨((LinearMap.range i).liftQ v hle).comp
    (he.linearEquivOfSurjective hp).symm.toLinearMap, ?_⟩
  intro y
  change (LinearMap.range i).liftQ v hle ((he.linearEquivOfSurjective hp).symm (p y)) = v y
  rw [he.linearEquivOfSurjective_symm_apply hp] <;> rfl

variable {K Y X A I : ModuleCat.{0} H}

theorem push_ext {i : K →ₗ[H] Y} {p : Y →ₗ[H] X} (hi : Function.Injective i)
    (hp : Function.Surjective p) (he : Function.Exact i p)
    (k : K →ₗ[H] A) (u : A →ₗ[H] I) (hu : ∀ z, u (k z) = 0) :
    ∃ (E : ModuleCat.{0} H) (l : A →ₗ[H] E) (r : Y →ₗ[H] E)
      (q : E →ₗ[H] X) (v : E →ₗ[H] I),
      Function.Injective l ∧ Function.Surjective q ∧ Function.Exact l q ∧
      (∀ z, l (k z) = r (i z)) ∧ (∀ a, v (l a) = u a) ∧ (∀ y, v (r y) = 0) := by
  let D := LinearMap.range (k.prod (-i))
  let l := D.mkQ.comp (LinearMap.inl H A Y)
  let r := D.mkQ.comp (LinearMap.inr H A Y)
  let q₀ := p.comp (LinearMap.snd H A Y)
  let v₀ := u.comp (LinearMap.fst H A Y)
  have hq₀ : D ≤ LinearMap.ker q₀ := by
    rintro _ ⟨z, rfl⟩
    change p (-i z) = 0
    rw [map_neg, he.apply_apply_eq_zero z, neg_zero]
  have hv₀ : D ≤ LinearMap.ker v₀ := by
    rintro _ ⟨z, rfl⟩
    exact hu z
  let q := D.liftQ q₀ hq₀
  let v := D.liftQ v₀ hv₀
  have rel : ∀ z, l (k z) = r (i z) := by
    intro z
    change D.mkQ (k z, 0) = D.mkQ (0, i z)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨z, Prod.ext (sub_zero _).symm (zero_sub _).symm⟩
  have hl : Function.Injective l := by
    intro a b e
    change D.mkQ (a, 0) = D.mkQ (b, 0) at e
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e
    obtain ⟨z, hz⟩ := e
    have h₁ : k z = a - b := congrArg Prod.fst hz
    have h₂ : -i z = 0 - 0 := congrArg Prod.snd hz
    have hz0 : z = 0 := hi (by simpa using h₂)
    exact sub_eq_zero.mp (by simpa [hz0] using h₁.symm)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨y, rfl⟩ := hp x
    exact ⟨r y, rfl⟩
  have hes : Function.Exact l q := by
    intro e
    constructor
    · obtain ⟨⟨a, y⟩, rfl⟩ := D.mkQ_surjective e
      change p y = 0 → _
      intro hy
      obtain ⟨z, rfl⟩ := (he y).mp hy
      refine ⟨a + k z, ?_⟩
      rw [map_add, rel]
      change D.mkQ (a, 0) + D.mkQ (0, i z) = _
      rw [← map_add]
      exact congrArg D.mkQ (Prod.ext (add_zero _) (zero_add _))
    · rintro ⟨a, rfl⟩
      exact map_zero p
  exact ⟨ModuleCat.of H ((A × Y) ⧸ D), l, r, q, v, hl, hq, hes, rel,
    fun _ => rfl, fun _ => map_zero u⟩

theorem extends_of_ext (e : ExtZero X A) {i : K →ₗ[H] Y} {p : Y →ₗ[H] X}
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : Function.Exact i p)
    (k : K →ₗ[H] A) : ∃ v : Y →ₗ[H] A, ∀ z, v (i z) = k z := by
  obtain ⟨E, l, r, q, _, hl, hq, hes, rel, _, _⟩ :=
    push_ext hi hp he k (0 : A →ₗ[H] A) (fun _ => rfl)
  obtain ⟨d, hd⟩ := ((hes.split_tfae hl hq).out 1 2 rfl rfl).mp (e E l q hl hq hes)
  refine ⟨d.comp r, fun z => ?_⟩
  rw [LinearMap.comp_apply, ← rel]
  exact DFunLike.congr_fun hd (k z)

theorem ext_retract (e : ExtZero X A) (s : K →ₗ[H] A) (r : A →ₗ[H] K)
    (hs : ∀ z, r (s z) = z) : ExtZero X K := by
  intro E f p hf hp he
  obtain ⟨v, hv⟩ := extends_of_ext e hf hp he s
  apply ((he.split_tfae hf hp).out 1 2 rfl rfl).mpr
  exact ⟨r.comp v, LinearMap.ext fun z => (congrArg r (hv z)).trans (hs z)⟩

theorem ext_prod (e : ExtZero X A) (e' : ExtZero X I) :
    ExtZero X (ModuleCat.of H (A × I)) := by
  intro E f p hf hp he
  obtain ⟨v, hv⟩ := extends_of_ext e hf hp he (LinearMap.fst H A I)
  obtain ⟨w, hw⟩ := extends_of_ext e' hf hp he (LinearMap.snd H A I)
  apply ((he.split_tfae hf hp).out 1 2 rfl rfl).mpr
  exact ⟨v.prod w, LinearMap.ext fun z => Prod.ext (hv z) (hw z)⟩

theorem lifts_of_ext (e : ExtZero X K) {i : K →ₗ[H] A} {p : A →ₗ[H] Y}
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : Function.Exact i p)
    (g : X →ₗ[H] Y) : Lifts p g := by
  let D := LinearMap.ker (p.comp (LinearMap.fst H A X) - g.comp (LinearMap.snd H A X))
  have mem : ∀ a x, (a, x) ∈ D ↔ p a = g x := fun a x =>
    show p a - g x = 0 ↔ _ from sub_eq_zero
  let l : K →ₗ[H] D := (i.prod (0 : K →ₗ[H] X)).codRestrict D (fun z =>
    (mem (i z) 0).mpr ((he.apply_apply_eq_zero z).trans (map_zero g).symm))
  let q := (LinearMap.snd H A X).comp D.subtype
  have hl : Function.Injective l := by
    intro a b hab
    exact hi (congrArg (fun t : D => t.1.1) hab)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a, ha⟩ := hp (g x)
    exact ⟨⟨(a, x), (mem a x).mpr ha⟩, rfl⟩
  have hes : Function.Exact l q := by
    rintro ⟨⟨a, x⟩, hx⟩
    constructor
    · change x = 0 → _
      rintro rfl
      obtain ⟨z, rfl⟩ := (he a).mp (((mem a 0).mp hx).trans (map_zero g))
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact (congrArg q hz).symm
  obtain ⟨s, hs⟩ := e (ModuleCat.of H D) l q hl hq hes
  refine ⟨(LinearMap.fst H A X).comp (D.subtype.comp s), fun x => ?_⟩
  have hq' : (s x).1.2 = x := DFunLike.congr_fun hs x
  exact ((mem _ _).mp (s x).2).trans (congrArg g hq')

theorem injective_prod (ha : Module.Injective H A) (hi : Module.Injective H I) :
    Module.Injective H (ModuleCat.of H (A × I)) := by
  letI : Module.Injective H A := ha
  letI : Module.Injective H I := hi
  constructor
  intro U V _ _ _ _ f hf g
  obtain ⟨l, hl⟩ := Module.Injective.out f hf ((LinearMap.fst H A I).comp g)
  obtain ⟨r, hr⟩ := Module.Injective.out f hf ((LinearMap.snd H A I).comp g)
  exact ⟨l.prod r, fun x => Prod.ext (hl x) (hr x)⟩

theorem injective_quotient (her : IsHeredRing H) (hi : Module.Injective H I)
    {q : I →ₗ[H] Y} (hq : Function.Surjective q) : Module.Injective H Y := by
  letI : Module.Injective H I := hi
  apply Module.Baer.injective
  intro J g
  let L : Submodule H H := J
  letI : Module.Projective H L := her H L
  obtain ⟨a, ha⟩ := Module.projective_lifting_property q g hq
  obtain ⟨v, hv⟩ := Module.Injective.out L.subtype L.subtype_injective a
  refine ⟨q.comp v, fun x hx => ?_⟩
  exact (congrArg q (hv ⟨x, hx⟩)).trans (DFunLike.congr_fun ha ⟨x, hx⟩)

theorem hered_lifts (her : IsHeredRing H) {f : A →ₗ[H] I} {q : I →ₗ[H] Y}
    (hq : Function.Surjective q) (he : Function.Exact f q) (e : ExtZero X A)
    (g : X →ₗ[H] Y) : Lifts q g := by
  let P := ModuleCat.of H (X →₀ H)
  let p : P →ₗ[H] X := Finsupp.linearCombination H id
  have hp : Function.Surjective p := fun x => ⟨Finsupp.single x 1, by
    first
    | exact (Finsupp.linearCombination_single H (id : X → X) x (1 : H)).trans (one_smul H x)
    | (change Finsupp.linearCombination H (id : X → X) (Finsupp.single x 1) = x; simp)
    | (erw [Finsupp.linearCombination_single]; simp)⟩
  let D := LinearMap.ker p
  let K := ModuleCat.of H D
  let i : K →ₗ[H] P := D.subtype
  have hi : Function.Injective i := D.subtype_injective
  have hx : Function.Exact i p := LinearMap.exact_subtype_ker_map p
  letI : Module.Projective H P := by
    change Module.Projective H (X →₀ H)
    infer_instance
  letI : Module.Projective H K := her P D
  obtain ⟨t, ht⟩ := Module.projective_lifting_property q (g.comp p) hq
  have hmem : ∀ z : K, t (i z) ∈ LinearMap.range f := by
    intro z
    apply (he _).mp
    exact (DFunLike.congr_fun ht (i z)).trans
      ((congrArg g (hx.apply_apply_eq_zero z)).trans (map_zero g))
  let t₀ : K →ₗ[H] LinearMap.range f := (t.comp i).codRestrict _ hmem
  obtain ⟨a, ha⟩ := Module.projective_lifting_property f.rangeRestrict t₀
    f.surjective_rangeRestrict
  obtain ⟨b, hb⟩ := extends_of_ext e hi hp hx a
  have van : ∀ z : K, (t - f.comp b) (i z) = 0 := by
    intro z
    change t (i z) - f (b (i z)) = 0
    rw [hb]
    exact sub_eq_zero.mpr (congrArg Subtype.val (DFunLike.congr_fun ha z)).symm
  obtain ⟨u, hu⟩ := descends (K := K) (i := i) hp hx (t - f.comp b) van
  refine ⟨u, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := hp x
  rw [hu, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    he.apply_apply_eq_zero, sub_zero]
  exact DFunLike.congr_fun ht y

end Maps

/-!
### Finite decomposition and injectives

Hand proof. Induct on dimension over the central field. Split complementary submodules
for decomposition. For an embedding into a finite injective, send a simple submodule
into its prescribed injective, extend, and repeat on the smaller kernel. If a map into
an injective Q is nonzero, pick a simple in its image. Extend in both directions between
Q and the prescribed indecomposable injective. The composite fixes the simple and the
Fitting decomposition forces it to be injective. Thus testing the absent nodes suffices.
-/

variable (h : HerdModel χ)

theorem smaller_sub {X : ModuleCat.{0} h.H} (hx : Module.Finite h.H X)
    (S : Submodule h.H X) (hs : S ≠ ⊤) :
    Module.finrank h.k (ModuleCat.of h.H S) < Module.finrank h.k X := by
  let Y := ModuleCat.of h.H S
  let i : Y →ₗ[h.H] X := S.subtype
  letI : Module.Finite h.H X := hx
  letI : Module.Finite h.H Y := finite_sub h i S.subtype_injective hx
  letI : Module.Finite h.k X := Module.Finite.trans h.H X
  letI : Module.Finite h.k Y := Module.Finite.trans h.H Y
  have hi : Function.Injective (i.restrictScalars h.k) := S.subtype_injective
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi)
  intro eq
  have sur : Function.Surjective i :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  exact hs ((Submodule.range_subtype S).symm.trans (LinearMap.range_eq_top.mpr sur))

theorem finite_ind (P : ModuleCat.{0} h.H → Prop)
    (step : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
      (∀ S : Submodule h.H X, S ≠ ⊤ → P (ModuleCat.of h.H S)) → P X) :
    ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → P X := by
  suffices aux : ∀ n : ℕ, ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
      Module.finrank h.k X = n → P X from fun X hx => aux _ X hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hx hn
    apply step X hx
    intro S hs
    exact ih _ ((smaller_sub h hx S hs).trans_eq hn) _
      (finite_sub h (X := ModuleCat.of h.H S) S.subtype S.subtype_injective hx) rfl

theorem module_induction (P : ModuleCat.{0} h.H → Prop)
    (zero : ∀ X : ModuleCat.{0} h.H, Subsingleton X → P X)
    (one : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → IndecMod X → P X)
    (prod : ∀ X Y Z : ModuleCat.{0} h.H, Module.Finite h.H X → Module.Finite h.H Y →
      Module.Finite h.H Z → (X ≃ₗ[h.H] Y × Z) → P Y → P Z → P X) :
    ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → P X := by
  apply finite_ind h P
  intro X hx ih
  rcases subsingleton_or_nontrivial X with h0 | hn
  · exact zero X h0
  by_cases he : ∀ p q : Submodule h.H X, IsCompl p q → p = ⊥ ∨ q = ⊥
  · exact one X hx ⟨hn, he⟩
  obtain ⟨p, hp⟩ := not_forall.mp he
  obtain ⟨q, hq⟩ := not_forall.mp hp
  obtain ⟨hc, hz⟩ := not_imp.mp hq
  have ptop : p ≠ ⊤ := by
    intro eq
    apply hz
    exact Or.inr (by simpa [eq] using hc.disjoint.eq_bot)
  have qtop : q ≠ ⊤ := by
    intro eq
    apply hz
    exact Or.inl (by simpa [eq] using hc.disjoint.eq_bot)
  exact prod X (ModuleCat.of h.H p) (ModuleCat.of h.H q) hx
    (finite_sub h (X := ModuleCat.of h.H p) p.subtype p.subtype_injective hx)
    (finite_sub h (X := ModuleCat.of h.H q) q.subtype q.subtype_injective hx)
    (Submodule.prodEquivOfIsCompl p q hc).symm (ih p ptop) (ih q qtop)

theorem simple_map {X : ModuleCat.{0} h.H} {S : Submodule h.H X} (hs : IsAtom S) :
    ∃ (i : B) (f : S →ₗ[h.H] h.Inj i), Function.Injective f := by
  obtain ⟨i, ⟨e⟩⟩ := h.all_S (ModuleCat.of h.H S) (isSimpleModule_iff_isAtom.mpr hs)
  obtain ⟨u, hu⟩ := h.soc_Inj i
  exact ⟨i, u.comp e.toLinearEquiv.toLinearMap, hu.comp e.toLinearEquiv.injective⟩

theorem enough_finite :
    ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
      ∃ I : ModuleCat.{0} h.H, Module.Finite h.H I ∧ Module.Injective h.H I ∧
        ∃ u : X →ₗ[h.H] I, Function.Injective u := by
  apply finite_ind h
  intro X hx ih
  rcases subsingleton_or_nontrivial X with h0 | hn
  · letI : Subsingleton X := h0
    refine ⟨X, hx, ?_, LinearMap.id, Function.injective_id⟩
    constructor
    intro U V _ _ _ _ f hf g
    exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  letI : Nontrivial X := hn
  letI : Module.Finite h.H X := hx
  letI : Module.Finite h.k X := Module.Finite.trans h.H X
  letI : IsArtinian h.H X := isArtinian_of_tower h.k inferInstance
  obtain ⟨S, hs⟩ := IsAtomic.exists_atom (Submodule h.H X)
  obtain ⟨j, t, ht⟩ := simple_map h (X := X) hs
  letI : Module.Injective h.H (h.Inj j) := h.injective_Inj j
  obtain ⟨u, hu⟩ := Module.Injective.out S.subtype S.subtype_injective t
  have hu0 : LinearMap.ker u ≠ ⊤ := by
    intro hk
    apply hs.1
    apply eq_bot_iff.mpr
    intro x hx'
    have htx : t ⟨x, hx'⟩ = t 0 := by
      rw [← hu, LinearMap.ker_eq_top.mp hk, map_zero] <;> rfl
    exact congrArg Subtype.val (ht htx)
  let K := LinearMap.ker u
  obtain ⟨I, fI, iI, s, hs'⟩ := ih K hu0
  letI : Module.Injective h.H I := iI
  letI : Module.Finite h.H I := fI
  letI : Module.Finite h.H (h.Inj j) := h.fin_Inj j
  obtain ⟨v, hv⟩ := Module.Injective.out K.subtype K.subtype_injective s
  refine ⟨ModuleCat.of h.H (h.Inj j × I), ?_, injective_prod (h.injective_Inj j) iI,
    u.prod v, ?_⟩
  · change Module.Finite h.H (h.Inj j × I)
    infer_instance
  intro x y hxy
  have dx : x - y ∈ K := show u (x - y) = 0 from by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
  have sx : s ⟨x - y, dx⟩ = s 0 := by
    rw [← hv, map_zero]
    change v (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
  exact sub_eq_zero.mp (congrArg Subtype.val (hs' sx))

theorem fixes_mono (i : B) (v : h.Inj i →ₗ[h.H] h.Inj i) {z : h.Inj i}
    (hz : z ≠ 0) (hv : v z = z) : Function.Injective v := by
  letI : Module.Finite h.H (h.Inj i) := h.fin_Inj i
  letI : Module.Finite h.k (h.Inj i) := Module.Finite.trans h.H (h.Inj i)
  letI : IsArtinian h.H (h.Inj i) := isArtinian_of_tower h.k inferInstance
  letI : IsNoetherian h.H (h.Inj i) := isNoetherian_of_tower h.k inferInstance
  rcases (h.indec_Inj i).2 _ _ v.isCompl_iSup_ker_pow_iInf_range_pow with hker | hran
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rw [← hker]
    exact le_iSup_of_le 1 (by rw [pow_one])
  · have hz' : z ∈ ⨅ n : ℕ, LinearMap.range (v ^ n) := by
      apply (Submodule.mem_iInf _).mpr
      intro n
      refine ⟨z, ?_⟩
      induction n with
      | zero => rw [pow_zero] <;> rfl
      | succ n ih =>
        rw [pow_succ]
        change (v ^ n) (v z) = z
        rw [hv, ih]
    rw [hran] at hz'
    exact (hz hz').elim

theorem detect_injective {Q N : ModuleCat.{0} h.H} (fq : Module.Finite h.H Q)
    (iq : Module.Injective h.H Q) (test : ∀ (i : B) (r : h.Inj i →ₗ[h.H] Q),
      Function.Injective r → HomZero N (h.Inj i)) : HomZero N Q := by
  letI : Module.Finite h.H Q := fq
  letI : Module.Finite h.k Q := Module.Finite.trans h.H Q
  letI : IsArtinian h.H Q := isArtinian_of_tower h.k inferInstance
  letI : Module.Injective h.H Q := iq
  intro g
  rcases eq_bot_or_exists_atom_le (LinearMap.range g) with hg | ⟨S, hs, hle⟩
  · exact LinearMap.range_eq_bot.mp hg
  obtain ⟨i, t, ht⟩ := simple_map h (X := Q) hs
  letI : Module.Injective h.H (h.Inj i) := h.injective_Inj i
  obtain ⟨r, hr⟩ := Module.Injective.out t ht S.subtype
  obtain ⟨v, hv⟩ := Module.Injective.out S.subtype S.subtype_injective t
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs.1
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have nz : t x ≠ 0 := fun tx => hx (ht (tx.trans (map_zero t).symm))
  have fixed : (v.comp r) (t x) = t x := (congrArg v (hr x)).trans (hv x)
  have mono : Function.Injective r := fun _ _ eq =>
    fixes_mono h i (v.comp r) nz fixed (congrArg v eq)
  obtain ⟨y, hy⟩ := hle x.2
  have hz : v (g y) = 0 := DFunLike.congr_fun (test i r mono (v.comp g)) y
  exact (nz ((hv x).symm.trans ((congrArg v hy).symm.trans hz))).elim

variable {F : ModuleCat.{0} h.H → Prop}

theorem finite_prod {X Y : ModuleCat.{0} h.H}
    (hx : Module.Finite h.H X) (hy : Module.Finite h.H Y) :
    Module.Finite h.H (ModuleCat.of h.H (X × Y)) := by
  letI : Module.Finite h.H X := hx
  letI : Module.Finite h.H Y := hy
  change Module.Finite h.H (X × Y)
  infer_instance

theorem tf_prod (hf : IsTF h F) {X Y : ModuleCat.{0} h.H}
    (hx : Module.Finite h.H X) (hy : Module.Finite h.H Y) (fx : F X) (fy : F Y) :
    F (ModuleCat.of h.H (X × Y)) := by
  exact hf.2.2 X _ Y (LinearMap.inl h.H X Y) (LinearMap.snd h.H X Y)
    (fun _ _ e => congrArg Prod.fst e) (fun y => ⟨(0, y), rfl⟩)
    Function.Exact.inl_snd (finite_prod h hx hy) fx fy

theorem tf_factors (hf : IsTF h F) {X Y Z : ModuleCat.{0} h.H}
    (hx : Module.Finite h.H X) (e : X ≃ₗ[h.H] Y × Z) (fx : F X) : F Y ∧ F Z := by
  exact ⟨hf.2.1 Y X (e.symm.toLinearMap.comp (LinearMap.inl h.H Y Z))
      (fun _ _ hxy => congrArg Prod.fst (e.symm.injective hxy)) hx fx,
    hf.2.1 Z X (e.symm.toLinearMap.comp (LinearMap.inr h.H Y Z))
      (fun _ _ hxy => congrArg Prod.snd (e.symm.injective hxy)) hx fx⟩

theorem lifts_left {X Y Z I : ModuleCat.{0} h.H} {f : X →ₗ[h.H] I}
    (g : Y →ₗ[h.H] I) {v : Z →ₗ[h.H] I} (hv : Lifts f v) : Lifts (f.coprod g) v := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨(LinearMap.inl h.H X Y).comp u, fun z => ?_⟩
  change f (u z) + g 0 = v z
  rw [map_zero, add_zero, hu]

theorem lifts_right {X Y Z I : ModuleCat.{0} h.H} (f : X →ₗ[h.H] I)
    {g : Y →ₗ[h.H] I} {v : Z →ₗ[h.H] I} (hv : Lifts g v) : Lifts (f.coprod g) v := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨(LinearMap.inr h.H X Y).comp u, fun z => ?_⟩
  change f 0 + g (u z) = v z
  rw [map_zero, zero_add, hu]

theorem cover_maps (hf : IsTF h F) (X I : ModuleCat.{0} h.H)
    (hx : Module.Finite h.H X) (fx : F X) (s : Finset (X →ₗ[h.H] I)) :
    ∃ (A : ModuleCat.{0} h.H) (f : A →ₗ[h.H] I), Module.Finite h.H A ∧ F A ∧
      ∀ g ∈ s, Lifts f g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X, 0, hx, fx, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨A, f, ha, fa, hf'⟩ := ih
    refine ⟨ModuleCat.of h.H (A × X), f.coprod g, finite_prod h ha hx,
      tf_prod h hf ha hx fa fx, ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact lifts_right h f ⟨LinearMap.id, fun _ => rfl⟩
    · exact lifts_left h _ (hf' _ hv')

theorem cover_single (hf : IsTF h F) (X I : ModuleCat.{0} h.H)
    (hx : Module.Finite h.H X) (fx : F X) (fi : Module.Finite h.H I) :
    ∃ (A : ModuleCat.{0} h.H) (f : A →ₗ[h.H] I), Module.Finite h.H A ∧ F A ∧
      ∀ g : X →ₗ[h.H] I, Lifts f g := by
  letI : Module.Finite h.H X := hx
  letI : Module.Finite h.H I := fi
  letI : Module.Finite h.k X := Module.Finite.trans h.H X
  letI : Module.Finite h.k I := Module.Finite.trans h.H I
  have fin : Module.Finite h.k (X →ₗ[h.H] I) := by infer_instance
  obtain ⟨s, hs⟩ := fin.fg_top
  obtain ⟨A, f, ha, fa, cov⟩ := cover_maps h hf X I hx fx s
  refine ⟨A, f, ha, fa, ?_⟩
  intro g
  have hg : g ∈ Submodule.span h.k (↑s : Set (X →ₗ[h.H] I)) := by
    rw [hs]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun v _ => Lifts f v)
    (fun v hv => cov v hv) ⟨0, fun _ => map_zero f⟩ ?_ ?_ hg
  · rintro v w _ _ ⟨a, ha'⟩ ⟨b, hb'⟩
    refine ⟨a + b, ?_⟩
    intro x
    rw [LinearMap.add_apply, map_add, ha', hb', LinearMap.add_apply]
  · rintro c v _ ⟨a, ha'⟩
    refine ⟨c • a, ?_⟩
    intro x
    change f (c • a x) = c • v x
    exact (map_smul (f.restrictScalars h.k) c (a x)).trans (congrArg (c • ·) (ha' x))

theorem cover_labels (hf : IsTF h F) (I : ModuleCat.{0} h.H)
    (fi : Module.Finite h.H I) (s : Finset (B →₀ ℝ))
    (hs : ∀ a ∈ s, ModLab χ a ∧ F (h.Mo a)) :
    ∃ (A : ModuleCat.{0} h.H) (f : A →ₗ[h.H] I), Module.Finite h.H A ∧ F A ∧
      ∀ a ∈ s, ∀ g : h.Mo a →ₗ[h.H] I, Lifts f g := by
  induction s using Finset.induction_on with
  | empty =>
    let A := ModuleCat.of h.H (Fin 0 → h.H)
    letI : Subsingleton A := by
      change Subsingleton (Fin 0 → h.H)
      infer_instance
    exact ⟨A, 0, inferInstance, hf.1 A inferInstance, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨ma, fa⟩ := hs a (Finset.mem_insert_self _ _)
    obtain ⟨A, f, fA, hA, cf⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    obtain ⟨D, d, fD, hD, cd⟩ := cover_single h hf (h.Mo a) I (h.fin_Mo a ma) fa fi
    refine ⟨ModuleCat.of h.H (A × D), f.coprod d, finite_prod h fA fD,
      tf_prod h hf fA fD hA hD, ?_⟩
    intro b hb g
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact lifts_right h _ (cd g)
    · exact lifts_left h _ (cf _ hb' g)

def Approx (F : ModuleCat.{0} h.H → Prop) {A I : ModuleCat.{0} h.H}
    (f : A →ₗ[h.H] I) : Prop :=
  Module.Finite h.H A ∧ F A ∧
    ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → F X → ∀ g : X →ₗ[h.H] I, Lifts f g

theorem has_approx (hf : IsTF h F) (I : ModuleCat.{0} h.H)
    (fi : Module.Finite h.H I) :
    ∃ (A : ModuleCat.{0} h.H) (f : A →ₗ[h.H] I), Approx h F f := by
  let s := (aPos cs).filter (fun a => ModLab χ a ∧ F (h.Mo a))
  obtain ⟨A, f, ha, fa, cf⟩ := cover_labels h hf I fi s
    (fun _ hmem => (Finset.mem_filter.mp hmem).2)
  refine ⟨A, f, ha, fa, ?_⟩
  apply module_induction h (fun X => F X → ∀ g : X →ₗ[h.H] I, Lifts f g)
  · intro X hz _ g
    letI : Subsingleton X := hz
    exact ⟨0, fun x => (map_zero f).trans
      ((map_zero g).symm.trans (congrArg g (Subsingleton.elim 0 x)))⟩
  · intro X hx ind fx g
    obtain ⟨a, ma, ⟨u⟩⟩ := h.all_Mo X hx ind
    let e := u.toLinearEquiv
    have mem : a ∈ s := Finset.mem_filter.mpr ⟨ma.1, ma,
      hf.2.1 _ X e.symm.toLinearMap e.symm.injective hx fx⟩
    obtain ⟨l, hl⟩ := cf a mem (g.comp e.symm.toLinearMap)
    refine ⟨l.comp e.toLinearMap, fun x => ?_⟩
    exact (hl (e x)).trans (congrArg g (e.symm_apply_apply x))
  · intro X Y Z hx _ _ e ly lz fx g
    obtain ⟨fy, fz⟩ := tf_factors h hf hx e fx
    let t := g.comp e.symm.toLinearMap
    obtain ⟨u, hu⟩ := ly fy (t.comp (LinearMap.inl h.H Y Z))
    obtain ⟨v, hv⟩ := lz fz (t.comp (LinearMap.inr h.H Y Z))
    refine ⟨(u.coprod v).comp e.toLinearMap, fun x => ?_⟩
    change f (u (e x).1 + v (e x).2) = g x
    rw [map_add, hu, hv]
    change t ((e x).1, 0) + t (0, (e x).2) = g x
    rw [← map_add, show ((e x).1, (0 : Z)) + ((0 : Y), (e x).2) = e x
      from Prod.ext (add_zero _) (zero_add _)]
    exact congrArg g (e.symm_apply_apply x)

def RightMinimal {A I : ModuleCat.{0} h.H} (f : A →ₗ[h.H] I) : Prop :=
  ∀ g : A →ₗ[h.H] A, (∀ x, f (g x) = f x) → Function.Bijective g

theorem has_min_approx (hf : IsTF h F) (I : ModuleCat.{0} h.H)
    (fi : Module.Finite h.H I) :
    ∃ (A : ModuleCat.{0} h.H) (f : A →ₗ[h.H] I), Approx h F f ∧ RightMinimal h f := by
  let P := fun n : ℕ => ∃ (A : ModuleCat.{0} h.H) (f : A →ₗ[h.H] I),
    Approx h F f ∧ Module.finrank h.k A = n
  have ex : ∃ n, P n := by
    obtain ⟨A, f, a⟩ := has_approx h hf I fi
    exact ⟨_, A, f, a, rfl⟩
  obtain ⟨A, f, a, eq⟩ := Nat.find_spec ex
  refine ⟨A, f, a, ?_⟩
  intro g hg
  have sur : Function.Surjective g := by
    apply LinearMap.range_eq_top.mp
    by_contra ne
    let Y := ModuleCat.of h.H (LinearMap.range g)
    let i : Y →ₗ[h.H] A := (LinearMap.range g).subtype
    have hi : Function.Injective i := (LinearMap.range g).subtype_injective
    have small := (smaller_sub h a.1 (LinearMap.range g) ne).trans_eq eq
    apply Nat.find_min ex small
    refine ⟨Y, f.comp i, ⟨finite_sub h i hi a.1, hf.2.1 Y A i hi a.1 a.2.1, ?_⟩, rfl⟩
    intro X hx fx v
    obtain ⟨t, ht⟩ := a.2.2 X hx fx v
    exact ⟨g.rangeRestrict.comp t, fun x => (hg _).trans (ht x)⟩
  letI : Module.Finite h.H A := a.1
  letI : Module.Finite h.k A := Module.Finite.trans h.H A
  exact ⟨(LinearMap.injective_iff_surjective (f := g.restrictScalars h.k)).mpr sur, sur⟩

def EI (F : ModuleCat.{0} h.H → Prop) (A : ModuleCat.{0} h.H) : Prop :=
  F A ∧ ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → F X → ExtZero X A

theorem domain_ei (hf : IsTF h F) {A I : ModuleCat.{0} h.H}
    (ii : Module.Injective h.H I) {f : A →ₗ[h.H] I}
    (a : Approx h F f) (m : RightMinimal h f) : EI h F A := by
  refine ⟨a.2.1, ?_⟩
  intro X hx fx E l q hl hq he
  letI : Module.Finite h.H X := hx
  letI : Module.Finite h.H A := a.1
  letI : Module.Injective h.H I := ii
  have fe : Module.Finite h.H E := Module.Finite.of_exact he hq
  have fe' := hf.2.2 A E X l q hl hq he fe a.2.1 fx
  obtain ⟨v, hv⟩ := Module.Injective.out l hl f
  obtain ⟨d, hd⟩ := a.2.2 E fe fe' v
  let e := LinearEquiv.ofBijective (d.comp l)
    (m (d.comp l) (fun x => (hd _).trans (hv x)))
  apply ((he.split_tfae hl hq).out 1 2 rfl rfl).mpr
  exact ⟨e.symm.toLinearMap.comp d, LinearMap.ext (fun x => e.symm_apply_apply x)⟩

theorem kernel_ei (hf : IsTF h F) {A I : ModuleCat.{0} h.H}
    {f : A →ₗ[h.H] I} (a : Approx h F f) (m : RightMinimal h f) :
    EI h F (ModuleCat.of h.H (LinearMap.ker f)) := by
  let K := ModuleCat.of h.H (LinearMap.ker f)
  let k : K →ₗ[h.H] A := (LinearMap.ker f).subtype
  refine ⟨hf.2.1 K A k (LinearMap.ker f).subtype_injective a.1 a.2.1, ?_⟩
  intro X hx fx Y i p hi hp he
  letI : Module.Finite h.H X := hx
  letI : Module.Finite h.H A := a.1
  obtain ⟨E, l, r, q, v, hl, hq, hes, rel, vl, vr⟩ :=
    push_ext hi hp he k f (fun z => z.2)
  have fe : Module.Finite h.H E := Module.Finite.of_exact hes hq
  have fe' := hf.2.2 A E X l q hl hq hes fe a.2.1 fx
  obtain ⟨d, hd⟩ := a.2.2 E fe fe' v
  have same : ∀ x, f ((d.comp l) x) = f x := fun x => (hd _).trans (vl x)
  let e := LinearEquiv.ofBijective (d.comp l) (m (d.comp l) same)
  have same' : ∀ x, f (e.symm x) = f x := fun x =>
    (same (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
  let t := e.symm.toLinearMap.comp (d.comp r)
  have mem : ∀ y, t y ∈ LinearMap.ker f :=
    fun y => (same' _).trans ((hd _).trans (vr y))
  apply ((he.split_tfae hi hp).out 1 2 rfl rfl).mpr
  refine ⟨t.codRestrict _ mem, LinearMap.ext ?_⟩
  intro z
  apply Subtype.ext
  change e.symm (d (r (i z))) = k z
  rw [← rel]
  exact e.symm_apply_apply (k z)

noncomputable def gens (F : ModuleCat.{0} h.H → Prop) : Finset (B →₀ ℝ) :=
  (aPos cs).filter (fun b => ModLab χ b ∧ EI h F (h.Mo b))

noncomputable def absent (F : ModuleCat.{0} h.H → Prop) : Finset B :=
  Finset.univ.filter (fun i => ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
    F X → HomZero X (h.Inj i))

theorem mem_gens {b : B →₀ ℝ} :
    b ∈ gens h F ↔ ModLab χ b ∧ EI h F (h.Mo b) :=
  ⟨fun hb => (Finset.mem_filter.mp hb).2, fun hb => Finset.mem_filter.mpr ⟨hb.1.1, hb⟩⟩

theorem mem_absent {i : B} :
    i ∈ absent h F ↔ ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
      F X → HomZero X (h.Inj i) :=
  ⟨fun hi => (Finset.mem_filter.mp hi).2,
    fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem sub_pull {U : Finset (B →₀ ℝ)} {X Y : ModuleCat.{0} h.H}
    (f : X →ₗ[h.H] Y) (hf : Function.Injective f) (hy : SubU h U Y) : SubU h U X := by
  obtain ⟨m, v, hv⟩ := hy
  exact ⟨m, v.comp f, hv.comp hf⟩

theorem sub_label {U : Finset (B →₀ ℝ)} {b : B →₀ ℝ} (hb : b ∈ U) :
    SubU h U (h.Mo b) := by
  let s := LinearMap.single h.H (fun b : U => ↥(h.Mo b.1)) ⟨b, hb⟩
  have hs : Function.Injective s := LinearMap.ker_eq_bot.mp (LinearMap.ker_single _ _ _)
  refine ⟨1, LinearMap.pi (fun _ : Fin 1 => s), fun _ _ e => ?_⟩
  exact hs (congrFun e 0)

theorem sub_prod {U : Finset (B →₀ ℝ)} {X Y : ModuleCat.{0} h.H}
    (hx : SubU h U X) (hy : SubU h U Y) : SubU h U (ModuleCat.of h.H (X × Y)) := by
  obtain ⟨m, f, hf⟩ := hx
  obtain ⟨n, g, hg⟩ := hy
  let V := (b : U) → ↥(h.Mo b.1)
  let a := f.comp (LinearMap.fst h.H X Y)
  let b := g.comp (LinearMap.snd h.H X Y)
  let d : Fin m ⊕ Fin n → ((X × Y) →ₗ[h.H] V) :=
    Sum.elim (fun i => (LinearMap.proj (R := h.H) (φ := fun _ : Fin m => V) i).comp a)
      (fun j => (LinearMap.proj (R := h.H) (φ := fun _ : Fin n => V) j).comp b)
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  refine ⟨m + n, LinearMap.pi (fun i => d (e.symm i)), ?_⟩
  intro x y he
  have eq : ∀ t, d t x = d t y := by
    intro t
    have ht : d (e.symm (e t)) x = d (e.symm (e t)) y := congrFun he (e t)
    rwa [e.symm_apply_apply] at ht
  exact Prod.ext (hf (funext fun i => eq (Sum.inl i))) (hg (funext fun j => eq (Sum.inr j)))

theorem hom_sub_inj {U : Finset (B →₀ ℝ)} {X I : ModuleCat.{0} h.H}
    (ii : Module.Injective h.H I) (hs : SubU h U X)
    (hz : ∀ b ∈ U, HomZero (h.Mo b) I) : HomZero X I := by
  obtain ⟨m, f, hf⟩ := hs
  letI : Module.Injective h.H I := ii
  intro g
  obtain ⟨v, hv⟩ := Module.Injective.out f hf g
  have zero : v = 0 := by
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.pi_ext'
    intro b
    exact hz b.1 b.2 _
  apply LinearMap.ext
  intro x
  exact (hv x).symm.trans (DFunLike.congr_fun zero (f x))

theorem sub_perp {U : Finset (B →₀ ℝ)} {J : Finset B} (good : Good h U J)
    {X : ModuleCat.{0} h.H} (hs : SubU h U X) : PerpU h U J X :=
  ⟨fun b hb a ma ab => hom_sub h hs (fun c hc => (good.2 c hc).1 b hb a ma ab),
   fun i hi => hom_sub_inj h (h.injective_Inj i) hs (fun c hc => (good.2 c hc).2 i hi)⟩

theorem class_perp {X : ModuleCat.{0} h.H} (hx : Module.Finite h.H X) (fx : F X) :
    PerpU h (gens h F) (absent h F) X := by
  constructor
  · intro b hb
    obtain ⟨mb, _, eb⟩ := (mem_gens h).mp hb
    exact (ext_iff h b mb X hx).mp (eb X hx fx)
  · exact fun i hi => (mem_absent h).mp hi X hx fx

theorem class_good (F : ModuleCat.{0} h.H → Prop) : Good h (gens h F) (absent h F) := by
  refine ⟨fun _ hb => ((mem_gens h).mp hb).1, ?_⟩
  intro b hb
  obtain ⟨mb, fb, _⟩ := (mem_gens h).mp hb
  exact class_perp h (h.fin_Mo b mb) fb

theorem ei_decompose (hf : IsTF h F) :
    ∀ A : ModuleCat.{0} h.H, Module.Finite h.H A → EI h F A →
      SubU h (gens h F) A ∧
        ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
          PerpU h (gens h F) (absent h F) N → ExtZero N A := by
  apply module_induction h (fun A => EI h F A →
    SubU h (gens h F) A ∧ ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
      PerpU h (gens h F) (absent h F) N → ExtZero N A)
  · intro A ha _
    letI : Subsingleton A := ha
    refine ⟨⟨0, 0, Function.injective_of_subsingleton _⟩, ?_⟩
    intro N _ _
    apply extZero_injective
    constructor
    intro U V _ _ _ _ i hi g
    exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  · intro A ha ia ea
    obtain ⟨b, mb, ⟨u⟩⟩ := h.all_Mo A ha ia
    let e := u.toLinearEquiv
    have hb : b ∈ gens h F := by
      apply (mem_gens h).mpr
      exact ⟨mb, hf.2.1 _ _ e.symm.toLinearMap e.symm.injective ha ea.1,
        fun X hx fx => ext_retract (ea.2 X hx fx)
          e.symm.toLinearMap e.toLinearMap e.apply_symm_apply⟩
    refine ⟨sub_pull h e.toLinearMap e.injective (sub_label h hb), ?_⟩
    intro N hn p
    exact ext_retract ((ext_iff h b mb N hn).mpr (p.1 b hb))
      e.toLinearMap e.symm.toLinearMap e.symm_apply_apply
  · intro A Y Z ha _ _ e iy iz ea
    obtain ⟨fy, fz⟩ := tf_factors h hf ha e ea.1
    let l := e.symm.toLinearMap.comp (LinearMap.inl h.H Y Z)
    let r := e.symm.toLinearMap.comp (LinearMap.inr h.H Y Z)
    let p := (LinearMap.fst h.H Y Z).comp e.toLinearMap
    let q := (LinearMap.snd h.H Y Z).comp e.toLinearMap
    have pl : ∀ y, p (l y) = y := fun y => congrArg Prod.fst (e.apply_symm_apply (y, 0))
    have qr : ∀ z, q (r z) = z := fun z => congrArg Prod.snd (e.apply_symm_apply (0, z))
    obtain ⟨sy, ey⟩ := iy ⟨fy, fun X hx fx => ext_retract (ea.2 X hx fx) l p pl⟩
    obtain ⟨sz, ez⟩ := iz ⟨fz, fun X hx fx => ext_retract (ea.2 X hx fx) r q qr⟩
    refine ⟨sub_pull h e.toLinearMap e.injective (sub_prod h sy sz), ?_⟩
    intro N hn pn
    exact ext_retract (ext_prod (ey N hn pn) (ez N hn pn))
      e.toLinearMap e.symm.toLinearMap e.symm_apply_apply

theorem class_sub (hf : IsTF h F) {N : ModuleCat.{0} h.H}
    (hn : Module.Finite h.H N) (fn : F N) : SubU h (gens h F) N := by
  obtain ⟨I, fi, ii, u, hu⟩ := enough_finite h N hn
  obtain ⟨A, f, a, m⟩ := has_min_approx h hf I fi
  obtain ⟨s, hs⟩ := a.2.2 N hn fn u
  have mono : Function.Injective s := by
    intro x y eq
    exact hu ((hs x).symm.trans ((congrArg f eq).trans (hs y)))
  exact sub_pull h s mono (ei_decompose h hf A a.1 (domain_ei h hf ii a m)).1

theorem no_cokernel (hf : IsTF h F)
    {I A Q : ModuleCat.{0} h.H} (ii : Module.Injective h.H I)
    {f : A →ₗ[h.H] I} (a : Approx h F f) (m : RightMinimal h f)
    {q : I →ₗ[h.H] Q} (hq : Function.Surjective q) (he : Function.Exact f q)
    {X : ModuleCat.{0} h.H} (hx : Module.Finite h.H X) (fx : F X) :
    HomZero X Q := by
  intro g
  obtain ⟨u, hu⟩ := hered_lifts h.hered hq he
    ((domain_ei h hf ii a m).2 X hx fx) g
  obtain ⟨v, hv⟩ := a.2.2 X hx fx u
  exact LinearMap.ext fun x => (hu x).symm.trans
    ((congrArg q (hv x)).symm.trans (he.apply_apply_eq_zero (v x)))

theorem perp_class (hf : IsTF h F) {N : ModuleCat.{0} h.H}
    (hn : Module.Finite h.H N) (pn : PerpU h (gens h F) (absent h F) N) : F N := by
  obtain ⟨I, fi, ii, u, hu⟩ := enough_finite h N hn
  obtain ⟨A, f, a, m⟩ := has_min_approx h hf I fi
  let R := LinearMap.range f
  let Q := ModuleCat.of h.H (I ⧸ R)
  let q : I →ₗ[h.H] Q := R.mkQ
  have hq : Function.Surjective q := R.mkQ_surjective
  have he : Function.Exact f q := LinearMap.exact_map_mkQ_range f
  letI : Module.Finite h.H I := fi
  have fq : Module.Finite h.H Q := Module.Finite.of_surjective q hq
  have iq := injective_quotient h.hered ii hq
  have zero : HomZero N Q := by
    apply detect_injective h fq iq
    intro i r hr
    apply pn.2
    apply (mem_absent h).mpr
    intro X hx fx g
    have hz := no_cokernel h hf ii a m hq he hx fx (r.comp g)
    exact LinearMap.ext fun x => hr ((DFunLike.congr_fun hz x).trans (map_zero r).symm)
  have mem : ∀ x, u x ∈ R := fun x =>
    (he _).mp (DFunLike.congr_fun (zero (q.comp u)) x)
  let T := ModuleCat.of h.H R
  let v : N →ₗ[h.H] T := u.codRestrict R mem
  let K := ModuleCat.of h.H (LinearMap.ker f)
  let k : K →ₗ[h.H] A := (LinearMap.ker f).subtype
  let p : A →ₗ[h.H] T := f.rangeRestrict
  have hk : Function.Injective k := (LinearMap.ker f).subtype_injective
  have hp : Function.Surjective p := f.surjective_rangeRestrict
  have hek : Function.Exact k p := by
    intro x
    constructor
    · intro hpx
      exact ⟨⟨x, congrArg Subtype.val hpx⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact Subtype.ext z.2
  have fk : Module.Finite h.H K := finite_sub h k hk a.1
  have ek : ExtZero N K := (ei_decompose h hf K fk (kernel_ei h hf a m)).2 N hn pn
  obtain ⟨s, hs⟩ := lifts_of_ext ek hk hp hek v
  have mono : Function.Injective s := by
    intro x y eq
    exact hu (congrArg Subtype.val ((hs x).symm.trans ((congrArg p eq).trans (hs y))))
  exact hf.2.1 N A s mono a.1 a.2.1

theorem recover (hf : IsTF h F) (N : ModuleCat.{0} h.H) (hn : Module.Finite h.H N) :
    (F N ↔ SubU h (gens h F) N) ∧
    (F N ↔ PerpU h (gens h F) (absent h F) N) := by
  exact ⟨⟨class_sub h hf hn, fun sn =>
      perp_class h hf hn (sub_perp h (class_good h F) sn)⟩,
    ⟨class_perp h hn, perp_class h hf hn⟩⟩

theorem perp_tf (U : Finset (B →₀ ℝ)) (J : Finset B) : IsTF h (PerpU h U J) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hz
    letI : Subsingleton X := hz
    exact ⟨fun _ _ _ _ _ g => LinearMap.ext (fun _ => Subsingleton.elim _ _),
      fun _ _ g => LinearMap.ext (fun x =>
        (congrArg g (Subsingleton.elim x 0)).trans (map_zero g))⟩
  · intro X Y f hf _ py
    constructor
    · intro b hb a ma ab g
      have eq := py.1 b hb a ma ab (f.comp g)
      exact LinearMap.ext (fun x => hf ((DFunLike.congr_fun eq x).trans (map_zero f).symm))
    · intro i hi g
      letI : Module.Injective h.H (h.Inj i) := h.injective_Inj i
      obtain ⟨v, hv⟩ := Module.Injective.out f hf g
      exact LinearMap.ext fun x => (hv x).symm.trans (DFunLike.congr_fun (py.2 i hi v) (f x))
  · intro X Y Z f p hf hp he _ px pz
    constructor
    · intro b hb a ma ab g
      have zg := pz.1 b hb a ma ab (p.comp g)
      have mem : ∀ x, g x ∈ LinearMap.range f := fun x =>
        (he _).mp (DFunLike.congr_fun zg x)
      let e := LinearEquiv.ofInjective f hf
      let u := e.symm.toLinearMap.comp (g.codRestrict _ mem)
      have zu := px.1 b hb a ma ab u
      apply LinearMap.ext
      intro x
      have eq : f (u x) = g x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨g x, mem x⟩)
      exact eq.symm.trans ((congrArg f (DFunLike.congr_fun zu x)).trans (map_zero f))
    · intro i hi g
      obtain ⟨v, hv⟩ := descends hp he g
        (fun x => DFunLike.congr_fun (px.2 i hi (g.comp f)) x)
      exact LinearMap.ext fun y => (hv y).symm.trans
        (DFunLike.congr_fun (pz.2 i hi v) (p y))

theorem canonical_max (hf : IsTF h F) {U : Finset (B →₀ ℝ)} {J : Finset B}
    (good : Good h U J) (su : gens h F ⊆ U) (sj : absent h F ⊆ J) :
    U = gens h F ∧ J = absent h F := by
  constructor
  · apply Finset.Subset.antisymm _ su
    intro b hb
    have mb := good.1 b hb
    apply (mem_gens h).mpr
    refine ⟨mb, ?_, ?_⟩
    · apply perp_class h hf (h.fin_Mo b mb)
      exact ⟨fun c hc => (good.2 b hb).1 c (su hc),
        fun i hi => (good.2 b hb).2 i (sj hi)⟩
    · intro X hx fx
      apply (ext_iff h b mb X hx).mpr
      intro a ma ab
      exact hom_sub h (class_sub h hf hx fx)
        (fun c hc => (good.2 c (su hc)).1 b hb a ma ab)
  · apply Finset.Subset.antisymm _ sj
    intro i hi
    apply (mem_absent h).mpr
    intro X hx fx
    exact hom_sub_inj h (h.injective_Inj i) (class_sub h hf hx fx)
      (fun c hc => (good.2 c (su hc)).2 i hi)

theorem canonical_pair (hf : IsTF h F) : IsPair h (gens h F) (absent h F) := by
  have good := class_good h F
  have face := good_face h good
  obtain ⟨D, gd, sd, nd⟩ := (F60.gamma_pure cs χ _ face).2
  have su : gens h F ⊆ modC χ D := by
    rw [← labels_mod h (absent h F) good.1]
    intro a ha
    obtain ⟨ha', ma⟩ := (mem_mod (χ := χ) _ _).mp ha
    exact (mem_mod (χ := χ) D a).mpr ⟨sd ha', ma⟩
  have sj : absent h F ⊆ nodeC h D := by
    rw [← labels_node h (absent h F) good.1]
    intro i hi
    obtain ⟨a, ha, la, e⟩ := (mem_node h _ _).mp hi
    exact (mem_node h D i).mpr ⟨a, sd ha, la, e⟩
  obtain ⟨eu, ej⟩ := canonical_max h hf (face_good h gd) su sj
  have pd := cluster_pair h ((cluster_iff (χ := χ) D).mpr ⟨gd, nd⟩)
  rwa [eu, ej] at pd

theorem identify_pair (hf : IsTF h F) {U : Finset (B →₀ ℝ)} {J : Finset B}
    (hp : IsPair h U J) (eqv : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
      (F N ↔ PerpU h U J N)) : U = gens h F ∧ J = absent h F := by
  obtain ⟨good, n⟩ := (pair_iff h U J).mp hp
  have su : U ⊆ gens h F := by
    intro b hb
    have mb := good.1 b hb
    apply (mem_gens h).mpr
    exact ⟨mb, (eqv _ (h.fin_Mo b mb)).mpr (good.2 b hb),
      fun X hx fx => (ext_iff h b mb X hx).mpr (((eqv X hx).mp fx).1 b hb)⟩
  have sj : J ⊆ absent h F := by
    intro i hi
    exact (mem_absent h).mpr (fun X hx fx => ((eqv X hx).mp fx).2 i hi)
  have n' := ((pair_iff h _ _).mp (canonical_pair h hf)).2
  have cu := Finset.card_le_card su
  have cj := Finset.card_le_card sj
  exact ⟨Finset.eq_of_subset_of_card_le su (by omega),
    Finset.eq_of_subset_of_card_le sj (by omega)⟩

theorem pair_class {U : Finset (B →₀ ℝ)} {J : Finset B} (hp : IsPair h U J) :
    IsTF h (SubU h U) ∧ ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
      (SubU h U N ↔ PerpU h U J N) := by
  have hf := perp_tf h U J
  obtain ⟨eu, _⟩ := identify_pair h hf hp (fun _ _ => Iff.rfl)
  have eqv : ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N →
      (PerpU h U J N ↔ SubU h U N) := by
    intro N hn
    have e := (recover h hf N hn).1
    rwa [← eu] at e
  exact ⟨tf_congr h eqv hf, fun N hn => (eqv N hn).symm⟩

theorem air : AIRSUB h := by
  refine ⟨fun _ _ hp => pair_class h hp, ?_⟩
  intro F hf
  refine ⟨(gens h F, absent h F), ⟨canonical_pair h hf, fun N hn =>
    (recover h hf N hn).1⟩, ?_⟩
  rintro ⟨U, J⟩ ⟨hp, ef⟩
  have pair : IsPair h U J := hp
  obtain ⟨eu, ej⟩ := identify_pair h hf pair (fun N hn =>
    (ef N hn).trans ((pair_class h pair).2 N hn))
  exact Prod.ext eu ej

theorem dictionary : PROP34 h := proposition_of_air h (air h)

end P6P34.Dictionary

theorem P6P34.on_every_model {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    (h : P6HLAY.HerdModel χ) : P6P34.PROP34 h :=
  P6P34.Dictionary.dictionary h

theorem P6P34.unitProof_P6P34 : P6P34.UNIT_P6P34 := by
  intro B W _ _ M _ _ cs _ _ χ h _
  exact P6P34.on_every_model h
