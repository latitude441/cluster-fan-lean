/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base073.Main
public import Library.Base026.MainOpt
public import Library.Steps.Ori
public import Library.Base073.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FLATSUM

open Finset F16

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the hyperplanes `H' = U ∩ H_t` of `U`, `t` a reflection that does not fix each point of `U`; `H_t = b^⊥` for the root `b` of `t` -/
def Hyps (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) : Set (Submodule ℝ (B →₀ ℝ)) :=
  {H | ∃ b ∈ roots cs, b ∉ F73.rootsIn cs (F73.fixer cs U) ∧ H = U ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M b)}

/-- `C` is an irreducible component of the root system of `W_H` that is not in the root system of `W_U` -/
def OutComp (cs : CoxeterSystem M W) (U H : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) : Prop :=
  F73.IsRootComponent cs (F73.fixer cs H) C ∧ ¬ C ⊆ F73.rootsIn cs (F73.fixer cs U)

/-- the number `h(H)`: the number of the roots divided by the rank, for the component of `W_H` that is not in `W_U` -/
noncomputable def hNum (cs : CoxeterSystem M W) (U H : Submodule ℝ (B →₀ ℝ)) : ℝ :=
  ((⋃₀ {C | OutComp cs U H C}).ncard : ℝ) / (Module.finrank ℝ (Submodule.span ℝ (⋃₀ {C | OutComp cs U H C})) : ℝ)

end Defs

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation

/-- `W` finite irreducible, `h` = the order of a bipartite Coxeter element, `x = (x₁, x₂)` in `V × V`, `P = W_x`, `M' = V^P`, `m = dim M'`. The sum of the numbers
`h(H')` over the hyperplanes `H'` of `M'` is `m h`. -/
def UNIT_FLATSUM : Prop :=
  ∀ {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (_ : IsIrreducible M) (χ : Bicolouring cs)
    (x : (B →₀ ℝ) × (B →₀ ℝ)),
    -- the group `P`: the pointwise fixer of `M'` is the stabiliser of `x`
    (∀ t : W, t ∈ F73.fixer cs (ORI.flat cs x) ↔ ϱ cs t x.1 = x.1 ∧ ϱ cs t x.2 = x.2) ∧
    -- the hyperplanes `H'`: a finite set of subspaces of codimension 1 in `M'`
    (Hyps cs (ORI.flat cs x)).Finite ∧
    (∀ H ∈ Hyps cs (ORI.flat cs x), H ≤ ORI.flat cs x ∧ Module.finrank ℝ H + 1 = Module.finrank ℝ (ORI.flat cs x)) ∧
    -- exactly one irreducible component of `W_H'` is not in `P`
    (∀ H ∈ Hyps cs (ORI.flat cs x), ∃! C, OutComp cs (ORI.flat cs x) H C) ∧
    -- `h(H')` is the Coxeter number of this component
    (∀ H ∈ Hyps cs (ORI.flat cs x), ∀ C, OutComp cs (ORI.flat cs x) H C →
      ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (_ : IsIrreducible M') (χ' : Bicolouring cs')
        (φ : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)), Function.Injective φ → φ '' roots cs' = C → hNum cs (ORI.flat cs x) H = χ'.order) ∧
    -- the sum
    ∑ᶠ H ∈ Hyps cs (ORI.flat cs x), hNum cs (ORI.flat cs x) H = Module.finrank ℝ (ORI.flat cs x) * (χ.order : ℝ)

end FLATSUM

section PartA

/-! Part HA: finite root systems for a positive definite form; no Coxeter group here. -/

namespace FLATSUM

open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℝ V]

structure RS (g : LinearMap.BilinForm ℝ V) (R : Finset V) : Prop where
  symm : ∀ x y, g x y = g y x
  pos : ∀ x, x ≠ 0 → 0 < g x x
  one : ∀ b ∈ R, g b b = 1
  refl : ∀ b ∈ R, ∀ c ∈ R, c - (2 * g b c) • b ∈ R

def Irr (g : LinearMap.BilinForm ℝ V) (C : Finset V) : Prop :=
  C.Nonempty ∧ ∀ D ⊆ C, D.Nonempty → (∀ b ∈ D, ∀ c ∈ C, g b c ≠ 0 → c ∈ D) → D = C

variable {g : LinearMap.BilinForm ℝ V} {R C : Finset V}

theorem RS.neg (h : RS g R) {b : V} (hb : b ∈ R) : -b ∈ R := by
  have := h.refl b hb b hb
  rw [h.one b hb] at this
  convert this using 1; module

/-- each member of a closed set is an eigenvector of `y ↦ ∑ g(y, β) β` -/
theorem RS.eig (h : RS g R) (h1 : C ⊆ R) (hC : ∀ b ∈ C, ∀ c ∈ C, c - (2 * g b c) • b ∈ C) {a : V} (ha : a ∈ C) :
    ∑ b ∈ C, g a b • b = (∑ b ∈ C, g a b ^ 2) • a := by
  have hs : ∀ b, g a (b - (2 * g a b) • a) = -g a b := fun b => by
    rw [map_sub, map_smul, h.one a (h1 ha), smul_eq_mul]; ring
  have hinv : ∀ b, (b - (2 * g a b) • a) - (2 * g a (b - (2 * g a b) • a)) • a = b := fun b => by rw [hs]; module
  have h2 : ∑ b ∈ C, g a b • b = ∑ b ∈ C, -(g a b) • (b - (2 * g a b) • a) := by
    refine Finset.sum_nbij' (fun b => b - (2 * g a b) • a) (fun b => b - (2 * g a b) • a) (fun b hb => hC a ha b hb) (fun b hb => hC a ha b hb)
      (fun b _ => hinv b) (fun b _ => hinv b) fun b _ => ?_
    rw [hinv, hs, neg_neg]
  have h3 : ∑ b ∈ C, -(g a b) • (b - (2 * g a b) • a) = -(∑ b ∈ C, g a b • b) + (2 : ℝ) • (∑ b ∈ C, g a b ^ 2) • a := by
    rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by module
  rw [h3] at h2
  have h4 : (2 : ℝ) • ∑ b ∈ C, g a b • b = (2 : ℝ) • (∑ b ∈ C, g a b ^ 2) • a := by
    rw [two_smul]; nth_rewrite 1 [h2]; abel
  exact smul_right_injective V (two_ne_zero' ℝ) h4

theorem RS.eig_symm (h : RS g R) (h1 : C ⊆ R) (hC : ∀ b ∈ C, ∀ c ∈ C, c - (2 * g b c) • b ∈ C) {a d : V} (ha : a ∈ C) (hd : d ∈ C) (hn : g a d ≠ 0) :
    ∑ b ∈ C, g a b ^ 2 = ∑ b ∈ C, g d b ^ 2 := by
  have e1 := congrArg (fun v => g v d) (h.eig h1 hC ha)
  have e2 := congrArg (fun v => g a v) (h.eig h1 hC hd)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e1 e2
  have e3 : ∑ b ∈ C, g a b * g b d = ∑ b ∈ C, g d b * g a b := Finset.sum_congr rfl fun b _ => by rw [h.symm b d]; ring
  exact mul_right_cancel₀ hn (by rw [← e1, e3, e2])

theorem span_scal {c : ℝ} (hc : ∀ a ∈ C, ∑ b ∈ C, g a b • b = c • a) : ∀ y ∈ Submodule.span ℝ (C : Set V), ∑ b ∈ C, g y b • b = c • y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hc y hy
  | zero => simp
  | add y z _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, h1, h2, smul_add]
  | smul r y _ h1 => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h1]; rw [smul_comm]

/-- an irreducible closed set acts on its span by one number -/
theorem RS.scal (h : RS g R) (h1 : C ⊆ R) (hC : ∀ b ∈ C, ∀ c ∈ C, c - (2 * g b c) • b ∈ C) (hI : Irr g C) :
    ∃ c : ℝ, ∀ y ∈ Submodule.span ℝ (C : Set V), ∑ b ∈ C, g y b • b = c • y := by
  obtain ⟨⟨a0, ha0⟩, hD⟩ := hI
  have h2 := hD (C.filter fun d => ∑ b ∈ C, g d b ^ 2 = ∑ b ∈ C, g a0 b ^ 2) (Finset.filter_subset _ _) ⟨a0, Finset.mem_filter.2 ⟨ha0, rfl⟩⟩ fun b hb c hc hn => by
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨hc, by rw [← hb2]; exact (h.eig_symm h1 hC hb1 hc hn).symm⟩
  refine ⟨∑ b ∈ C, g a0 b ^ 2, span_scal fun a ha => ?_⟩
  rw [h.eig h1 hC ha]
  rw [← h2] at ha
  rw [(Finset.mem_filter.1 ha).2]

/-- the trace of `y ↦ ∑ g(y, β) p(β)` on `U` -/
theorem trace_eq [FiniteDimensional ℝ V] (U : Submodule ℝ V) (C : Finset V) (p : V → V) (hp : ∀ b ∈ C, p b ∈ U) (c : ℝ)
    (hT : ∀ y ∈ U, ∑ b ∈ C, g y b • p b = c • y) : ∑ b ∈ C, g (p b) b = c * Module.finrank ℝ U := by
  let f : U →ₗ[ℝ] U := ∑ b : C, ((LinearMap.flip g (b : V)) ∘ₗ U.subtype).smulRight ⟨p b, hp b b.2⟩
  have h1 : f = c • LinearMap.id := by
    ext y
    have h2 := hT y y.2
    rw [← Finset.sum_coe_sort C (fun b => g y b • p b)] at h2
    simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, Submodule.coe_sum, Submodule.coe_smul, LinearMap.comp_apply, LinearMap.flip_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact h2
  have h3 := congrArg (LinearMap.trace ℝ U) h1
  rw [map_smul, LinearMap.trace_id, smul_eq_mul] at h3
  rw [← h3]
  simp only [f, map_sum, LinearMap.trace_smulRight, LinearMap.comp_apply, LinearMap.flip_apply, Submodule.subtype_apply]
  exact (Finset.sum_coe_sort C (fun b => g (p b) b)).symm

/-- the orthogonal projection to a subspace -/
theorem RS.proj [FiniteDimensional ℝ V] (h : RS g R) (U : Submodule ℝ V) : ∃ p : V →ₗ[ℝ] V, (∀ v, p v ∈ U) ∧ ∀ v, ∀ y ∈ U, g (p v) y = g v y := by
  have hR : g.IsRefl := fun x y hxy => by rw [h.symm]; exact hxy
  have hn : (g.restrict U).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_contra h0
      exact (h.pos (x : V) fun h1 => h0 (Subtype.ext h1)).ne' (hx x)
    · by_contra h0
      exact (h.pos (x : V) fun h1 => h0 (Subtype.ext h1)).ne' (hx x)
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hR hn
  refine ⟨U.subtype ∘ₗ Submodule.linearProjOfIsCompl _ _ hc, fun v => Submodule.coe_mem _, fun v y hy => ?_⟩
  have hv : v ∈ U ⊔ g.orthogonal U := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  have h1 : Submodule.linearProjOfIsCompl _ _ hc (a + b) = ⟨a, ha⟩ := by
    have e1 := Submodule.linearProjOfIsCompl_apply_left hc ⟨a, ha⟩
    have e2 := Submodule.linearProjOfIsCompl_apply_right hc ⟨b, hb⟩
    rw [map_add]
    exact (congrArg₂ (· + ·) e1 e2).trans (add_zero _)
  rw [LinearMap.comp_apply, h1]
  have h2 : g y b = 0 := hb y hy
  change g a y = g (a + b) y
  rw [map_add, LinearMap.add_apply, h.symm b y, h2, add_zero]

end FLATSUM

end PartA

section PartB

/-! Part HB: the hyperplanes of a flat `U` and the components of their root systems. -/

namespace FLATSUM

open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V} {R C C' : Finset V} {U H : Submodule ℝ V}

/-- the members of `R` that are orthogonal to `H` -/
noncomputable def rt (g : LinearMap.BilinForm ℝ V) (R : Finset V) (H : Submodule ℝ V) : Finset V := R.filter fun b => ∀ y ∈ H, g b y = 0

/-- the hyperplane `U ∩ b^⊥` -/
def hyp (g : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) (b : V) : Submodule ℝ V := U ⊓ LinearMap.ker (g b)

/-- irreducible components of a finite set of vectors -/
def IsC (g : LinearMap.BilinForm ℝ V) (R C : Finset V) : Prop :=
  C.Nonempty ∧ C ⊆ R ∧ (∀ b ∈ C, ∀ c ∈ R, g b c ≠ 0 → c ∈ C) ∧ ∀ D ⊆ C, D.Nonempty → (∀ b ∈ D, ∀ c ∈ C, g b c ≠ 0 → c ∈ D) → D = C

theorem mem_rt {b : V} : b ∈ rt g R H ↔ b ∈ R ∧ ∀ y ∈ H, g b y = 0 := Finset.mem_filter

theorem mem_hyp {b y : V} : y ∈ hyp g U b ↔ y ∈ U ∧ g b y = 0 := Iff.rfl

theorem RS.sub (h : RS g R) (H : Submodule ℝ V) : RS g (rt g R H) :=
  ⟨h.symm, h.pos, fun b hb => h.one b (mem_rt.1 hb).1, fun b hb c hc => mem_rt.2 ⟨h.refl b (mem_rt.1 hb).1 c (mem_rt.1 hc).1, fun y hy => by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, (mem_rt.1 hb).2 y hy, (mem_rt.1 hc).2 y hy, smul_zero, sub_zero]⟩⟩

theorem RS.compRefl (h : RS g R) (hC : IsC g R C) : ∀ b ∈ C, ∀ c ∈ C, c - (2 * g b c) • b ∈ C := by
  intro b hb c hc
  by_cases h0 : g b c = 0
  · rw [h0, mul_zero, zero_smul, sub_zero]; exact hc
  · refine hC.2.2.1 b hb _ (h.refl b (hC.2.1 hb) c (hC.2.1 hc)) ?_
    rw [map_sub, map_smul, h.one b (hC.2.1 hb), smul_eq_mul]
    intro h1; exact h0 (by linarith)

theorem RS.compEx (h : RS g R) {b : V} (hb : b ∈ R) : ∃ C, IsC g R C ∧ b ∈ C := by
  let r : V → V → Prop := fun x y => x ∈ R ∧ y ∈ R ∧ g x y ≠ 0
  have hs : ∀ x y, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := fun x y hxy =>
    by
    induction hxy with
    | refl => exact .refl
    | tail _ h2 ih => exact (Relation.ReflTransGen.single ⟨h2.2.1, h2.1, by rw [h.symm]; exact h2.2.2⟩).trans ih
  refine ⟨R.filter fun c => Relation.ReflTransGen r b c, ⟨⟨b, Finset.mem_filter.2 ⟨hb, .refl⟩⟩, Finset.filter_subset _ _, fun x hx c hc hn => ?_, fun D hD hne hcl => ?_⟩, Finset.mem_filter.2 ⟨hb, .refl⟩⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hc, h2.tail ⟨h1, hc, hn⟩⟩
  · obtain ⟨d, hd⟩ := hne
    refine Finset.Subset.antisymm hD fun c hc => ?_
    have h1 : Relation.ReflTransGen r d c := (hs _ _ (Finset.mem_filter.1 (hD hd)).2).trans (Finset.mem_filter.1 hc).2
    have h2 : ∀ c, Relation.ReflTransGen r d c → c ∈ D := by
      intro c h3
      induction h3 with
      | refl => exact hd
      | tail _ h5 ih => exact hcl _ ih _ (Finset.mem_filter.2 ⟨h5.2.1, (Finset.mem_filter.1 (hD ih)).2.tail h5⟩) h5.2.2
    exact h2 c h1

theorem compEq (hC : IsC g R C) (hC' : IsC g R C') {x : V} (h1 : x ∈ C) (h2 : x ∈ C') : C = C' := by
  have e1 := hC.2.2.2 (C ∩ C') Finset.inter_subset_left ⟨x, Finset.mem_inter.2 ⟨h1, h2⟩⟩ fun b hb c hc hn =>
    Finset.mem_inter.2 ⟨hc, hC'.2.2.1 b (Finset.mem_inter.1 hb).2 c (hC.2.1 hc) hn⟩
  have e2 := hC'.2.2.2 (C ∩ C') Finset.inter_subset_right ⟨x, Finset.mem_inter.2 ⟨h1, h2⟩⟩ fun b hb c hc hn =>
    Finset.mem_inter.2 ⟨hC.2.2.1 b (Finset.mem_inter.1 hb).1 c (hC'.2.1 hc) hn, hc⟩
  exact e1.symm.trans e2

theorem span_orth {S : Set V} {x : V} (h : ∀ b ∈ S, g b x = 0) : ∀ y ∈ Submodule.span ℝ S, g y x = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul r y _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]

theorem subl (g : LinearMap.BilinForm ℝ V) (a b c : V) : g (a - b) c = g a c - g b c := by rw [map_sub]; rfl

/-- `U` is an intersection of hyperplanes `b^⊥`, `b ∈ R` -/
def Flat (g : LinearMap.BilinForm ℝ V) (R : Finset V) (U : Submodule ℝ V) : Prop := ∀ v, (∀ b ∈ rt g R U, g b v = 0) → v ∈ U

section Proj

variable [FiniteDimensional ℝ V] (h : RS g R) (hU : Flat g R U) {p : V →ₗ[ℝ] V} (hp : ∀ v, p v ∈ U) (hp2 : ∀ v, ∀ y ∈ U, g (p v) y = g v y)

include h in
theorem RS.eq_zero {x : V} (hx : g x x = 0) : x = 0 := by
  by_contra h0; exact (h.pos x h0).ne' hx

include h hp hp2 in
theorem proj_id {y : V} (hy : y ∈ U) : p y = y := by
  have h1 : p y - y = 0 := h.eq_zero (by
    rw [subl, hp2 y _ (U.sub_mem (hp y) hy), sub_self])
  exact sub_eq_zero.1 h1

include h hU hp hp2 in
/-- `v - p v` is in the span of the roots that are orthogonal to `U` -/
theorem sub_proj_mem (v : V) : v - p v ∈ Submodule.span ℝ (rt g R U : Set V) := by
  obtain ⟨q, hq, hq2⟩ := h.proj (Submodule.span ℝ (rt g R U : Set V))
  have h1 : ∀ y ∈ U, g (q (v - p v)) y = 0 := fun y hy => span_orth (fun b hb => (mem_rt.1 (Finset.mem_coe.1 hb)).2 y hy) _ (hq _)
  have h2 : ∀ y ∈ U, g (v - p v) y = 0 := fun y hy => by rw [map_sub, LinearMap.sub_apply, hp2 v y hy, sub_self]
  have h3 : (v - p v) - q (v - p v) ∈ U := hU _ fun b hb => by
    rw [map_sub, h.symm b, h.symm b, hq2 _ b (Submodule.subset_span hb), sub_self]
  have h4 : (v - p v) - q (v - p v) = 0 := h.eq_zero (by
    rw [subl, h2 _ h3, h1 _ h3, sub_zero])
  rw [sub_eq_zero.1 h4]; exact hq _

include h hU hp hp2 in
/-- the projection of a member of a component is in the span of the component -/
theorem proj_mem_comp {b : V} (hC : IsC g (rt g R H) C) (hH : H ≤ U) (hb : b ∈ C) : p b ∈ Submodule.span ℝ (C : Set V) := by
  have h1 := sub_proj_mem h hU hp hp2 b
  have h2 : (rt g R U : Set V) ⊆ (C : Set V) ∪ ((rt g R U).filter fun d => d ∉ C : Finset V) := fun d hd => by
    by_cases hdC : d ∈ C
    · exact Or.inl hdC
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hd, hdC⟩))
  have h3 := Submodule.span_mono (R := ℝ) h2 h1
  rw [Submodule.span_union] at h3
  obtain ⟨v1, hv1, v2, hv2, h4⟩ := Submodule.mem_sup.1 h3
  have h5 : p b + v2 = b - v1 := by
    have : v2 = b - p b - v1 := by rw [← h4]; abel
    rw [this]; abel
  have h6 : p b + v2 ∈ Submodule.span ℝ (C : Set V) := by rw [h5]; exact Submodule.sub_mem _ (Submodule.subset_span hb) hv1
  have h7 : ∀ y ∈ Submodule.span ℝ (C : Set V), g y v2 = 0 := span_orth fun c hc => by
    rw [h.symm]
    refine span_orth (S := (((rt g R U).filter fun d => d ∉ C : Finset V) : Set V)) (fun d hd => ?_) _ hv2
    obtain ⟨h8, h9⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
    by_contra h10
    exact h9 (hC.2.2.1 c hc d (mem_rt.2 ⟨(mem_rt.1 h8).1, fun y hy => (mem_rt.1 h8).2 y (hH hy)⟩) (by rw [h.symm]; exact h10))
  have h8 : g v2 (p b) = 0 := span_orth (S := (((rt g R U).filter fun d => d ∉ C : Finset V) : Set V)) (fun d hd => (mem_rt.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1).2 _ (hp b)) _ hv2
  have h9 := h7 _ h6
  rw [map_add, LinearMap.add_apply, h.symm (p b), h8, zero_add] at h9
  rw [h.eq_zero h9, add_zero] at h6
  exact h6

include h hp hp2 in
theorem proj_eq_zero_iff {b : V} (hb : b ∈ R) : p b = 0 ↔ b ∈ rt g R U := by
  rw [mem_rt]
  constructor
  · intro h1; exact ⟨hb, fun y hy => by rw [← hp2 b y hy, h1, map_zero, LinearMap.zero_apply]⟩
  · intro h1; exact h.eq_zero (by rw [hp2 b _ (hp b)]; exact h1.2 _ (hp b))

include h hp hp2 in
/-- the projection of a vector that is orthogonal to `U ∩ b^⊥` is a multiple of `p b` -/
theorem proj_line {b c : V} (hb : p b ≠ 0) (hc : ∀ y ∈ hyp g U b, g c y = 0) : ∃ r : ℝ, p c = r • p b := by
  have hn := (h.pos _ hb).ne'
  refine ⟨g (p b) (p c) / g (p b) (p b), sub_eq_zero.1 (h.eq_zero ?_)⟩
  set d := p c - (g (p b) (p c) / g (p b) (p b)) • p b with hd
  have h1 : d ∈ U := U.sub_mem (hp c) (U.smul_mem _ (hp b))
  have h2 : g (p b) d = 0 := by rw [hd, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  have h3 : g c d = 0 := hc d (mem_hyp.2 ⟨h1, by rw [← hp2 b d h1]; exact h2⟩)
  have h4 : g d d = g (p c) d - (g (p b) (p c) / g (p b) (p b)) * g (p b) d := by
    have h5 : ∀ e, g d e = g (p c) e - (g (p b) (p c) / g (p b) (p b)) * g (p b) e := fun e => by
      rw [hd, subl, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact h5 d
  rw [h4, h2, hp2 c d h1, h3, mul_zero, sub_zero]

end Proj

end FLATSUM

end PartB

section PartC

/-! Part HC: the sum over the hyperplanes of a flat. -/

namespace FLATSUM

open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V} {R C C' : Finset V} {U H : Submodule ℝ V}
variable [FiniteDimensional ℝ V] (h : RS g R) (hU : Flat g R U) {p : V →ₗ[ℝ] V} (hp : ∀ v, p v ∈ U) (hp2 : ∀ v, ∀ y ∈ U, g (p v) y = g v y)

theorem hyp_le (b : V) : hyp g U b ≤ U := inf_le_left

include h hp hp2 in
theorem hyp_eq {b c : V} {r : ℝ} (hr : r ≠ 0) (hc : p c = r • p b) : hyp g U c = hyp g U b := by
  ext y
  rw [mem_hyp, mem_hyp]
  refine and_congr_right fun hy => ?_
  rw [← hp2 c y hy, ← hp2 b y hy, hc, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hr]

include h hU hp hp2 in
/-- exactly one component of the roots orthogonal to `U ∩ b^⊥` is not orthogonal to `U` -/
theorem comp_uniq {b : V} (hC : IsC g (rt g R (hyp g U b)) C) (hbC : b ∈ C) (hbU : b ∉ rt g R U) (hC' : IsC g (rt g R (hyp g U b)) C') (hn : ¬ C' ⊆ rt g R U) :
    C' = C := by
  obtain ⟨c, hc, hcU⟩ := Finset.not_subset.1 hn
  have hbR := (mem_rt.1 (hC.2.1 hbC)).1
  have hcR := mem_rt.1 (hC'.2.1 hc)
  have hb0 : p b ≠ 0 := fun h0 => hbU ((proj_eq_zero_iff h hp hp2 hbR).1 h0)
  have hc0 : p c ≠ 0 := fun h0 => hcU ((proj_eq_zero_iff h hp hp2 hcR.1).1 h0)
  by_cases h1 : c ∈ C
  · exact compEq hC' hC hc h1
  · exfalso
    have h2 : g c (p b) = 0 := by
      rw [h.symm]
      refine span_orth (S := (C : Set V)) (fun d hd => ?_) _ (proj_mem_comp h hU hp hp2 hC (hyp_le b) hbC)
      by_contra h3
      exact h1 (hC.2.2.1 d hd c (hC'.2.1 hc) h3)
    obtain ⟨r, hr⟩ := proj_line h hp hp2 hb0 hcR.2
    have h3 : g (p c) (p c) = 0 := by
      have h4 : g (p c) (p c) = r * g (p c) (p b) := by
        conv_lhs => arg 2; rw [hr]
        rw [map_smul, smul_eq_mul]
      rw [h4, hp2 c _ (hp b), h2, mul_zero]
    exact hc0 (h.eq_zero h3)

include h hU hp hp2 in
/-- the part of the trace that belongs to one hyperplane -/
theorem fiber_sum {b : V} (hC : IsC g (rt g R (hyp g U b)) C) (hbC : b ∈ C) (hbU : b ∉ rt g R U) {c : ℝ}
    (hc : ∀ y ∈ Submodule.span ℝ (C : Set V), ∑ d ∈ C, g y d • d = c • y) :
    ∑ d ∈ (R.filter fun d => d ∉ rt g R U).filter (fun d => hyp g U d = hyp g U b), g (p d) d = c := by
  have hbR := (mem_rt.1 (hC.2.1 hbC)).1
  have hb0 : p b ≠ 0 := fun h0 => hbU ((proj_eq_zero_iff h hp hp2 hbR).1 h0)
  have h1 : (R.filter fun d => d ∉ rt g R U).filter (fun d => hyp g U d = hyp g U b) = C.filter fun d => d ∉ rt g R U := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      have h5 : d ∈ rt g R (hyp g U b) := mem_rt.2 ⟨h2, fun y hy => by rw [← h4] at hy; exact (mem_hyp.1 hy).2⟩
      obtain ⟨C', hC', hd⟩ := (h.sub _).compEx h5
      have h6 := comp_uniq h hU hp hp2 hC hbC hbU hC' (Finset.not_subset.2 ⟨d, hd, h3⟩)
      exact ⟨h6 ▸ hd, h3⟩
    · rintro ⟨h2, h3⟩
      have h4 := mem_rt.1 (hC.2.1 h2)
      obtain ⟨r, hr⟩ := proj_line h hp hp2 hb0 h4.2
      have hr0 : r ≠ 0 := fun h5 => h3 ((proj_eq_zero_iff h hp hp2 h4.1).1 (by rw [hr, h5, zero_smul]))
      exact ⟨⟨h4.1, h3⟩, hyp_eq h hp hp2 hr0 hr⟩
  rw [h1]
  have h2 : ∑ d ∈ C.filter (fun d => d ∉ rt g R U), g (p d) d = ∑ d ∈ C, g (p d) d := by
    refine Finset.sum_filter_of_ne fun d hd hn h3 => hn ?_
    rw [(proj_eq_zero_iff h hp hp2 (mem_rt.1 (hC.2.1 hd)).1).2 h3, map_zero, LinearMap.zero_apply]
  rw [h2]
  have h3 := trace_eq (g := g) (Submodule.span ℝ {p b}) C p (fun d hd => ?_) c fun y hy => ?_
  · rw [h3, finrank_span_singleton hb0, Nat.cast_one, mul_one]
  · obtain ⟨r, hr⟩ := proj_line h hp hp2 hb0 (mem_rt.1 (hC.2.1 hd)).2
    rw [hr]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have h4 : y ∈ Submodule.span ℝ (C : Set V) :=
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 (proj_mem_comp h hU hp hp2 hC (hyp_le b) hbC))) hy
    have h5 : y ∈ U := (Submodule.span_le.2 (Set.singleton_subset_iff.2 (hp b))) hy
    have h6 := congrArg p (hc y h4)
    rw [map_sum, map_smul, proj_id h hp hp2 h5] at h6
    rw [← h6]
    exact Finset.sum_congr rfl fun d _ => (map_smul _ _ _).symm

include h in
/-- the number of an irreducible closed set is `|C| / dim span C` -/
theorem RS.scal_card (hC : C ⊆ R) {c : ℝ} (hc : ∀ y ∈ Submodule.span ℝ (C : Set V), ∑ d ∈ C, g y d • d = c • y) :
    (C.card : ℝ) = c * Module.finrank ℝ (Submodule.span ℝ (C : Set V)) := by
  rw [← trace_eq (g := g) _ C id (fun d hd => Submodule.subset_span hd) c hc]
  simp only [id]
  rw [Finset.sum_congr rfl fun d hd => h.one d (hC hd), Finset.sum_const, nsmul_eq_mul, mul_one]

include h in
theorem RS.finrank_comp (hC : C ⊆ R) (hne : C.Nonempty) : (Module.finrank ℝ (Submodule.span ℝ (C : Set V)) : ℝ) ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  have ha0 : a ≠ 0 := fun h0 => by have := h.one a (hC ha); rw [h0, map_zero] at this; simp at this
  have : Nontrivial (Submodule.span ℝ (C : Set V)) := ⟨⟨a, Submodule.subset_span ha⟩, 0, fun h1 => ha0 (congrArg Subtype.val h1)⟩
  exact Nat.cast_ne_zero.2 (Module.finrank_pos).ne'

include h hU in
/-- **the sum over the hyperplanes** -/
theorem main_sum {c : ℝ} (hc : ∀ y ∈ U, ∑ d ∈ R, g y d • d = c • y) (hh : Submodule ℝ V → ℝ)
    (hhh : ∀ b ∈ R, b ∉ rt g R U → ∀ C, IsC g (rt g R (hyp g U b)) C → ¬ C ⊆ rt g R U →
      (C.card : ℝ) = hh (hyp g U b) * Module.finrank ℝ (Submodule.span ℝ (C : Set V))) :
    ∑ H ∈ (R.filter fun d => d ∉ rt g R U).image (hyp g U), hh H = c * Module.finrank ℝ U := by
  obtain ⟨p, hp, hp2⟩ := h.proj U
  have h1 := trace_eq (g := g) U R p (fun d _ => hp d) c fun y hy => by
    have h6 := congrArg p (hc y hy)
    rw [map_sum, map_smul, proj_id h hp hp2 hy] at h6
    rw [← h6]
    exact Finset.sum_congr rfl fun d _ => (map_smul _ _ _).symm
  rw [← h1]
  have h2 : ∑ d ∈ R.filter (fun d => d ∉ rt g R U), g (p d) d = ∑ d ∈ R, g (p d) d := by
    refine Finset.sum_filter_of_ne fun d hd hn h3 => hn ?_
    rw [(proj_eq_zero_iff h hp hp2 hd).2 h3, map_zero, LinearMap.zero_apply]
  rw [← h2, ← Finset.sum_fiberwise_of_maps_to (g := hyp g U) (t := (R.filter fun d => d ∉ rt g R U).image (hyp g U)) fun d hd => Finset.mem_image_of_mem _ hd]
  refine Finset.sum_congr rfl fun H hH => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
  obtain ⟨hbR, hbU⟩ := Finset.mem_filter.1 hb
  obtain ⟨C, hC, hbC⟩ := (h.sub (hyp g U b)).compEx (mem_rt.2 ⟨hbR, fun y hy => (mem_hyp.1 hy).2⟩)
  obtain ⟨e, he⟩ := (h.sub (hyp g U b)).scal hC.2.1 ((h.sub _).compRefl hC) ⟨hC.1, hC.2.2.2⟩
  rw [fiber_sum h hU hp hp2 hC hbC hbU he]
  have h3 := (h.sub _).scal_card hC.2.1 he
  rw [hhh b hbR hbU C hC (Finset.not_subset.2 ⟨b, hbC, hbU⟩)] at h3
  exact mul_right_cancel₀ ((h.sub _).finrank_comp hC.2.1 hC.1) h3

end FLATSUM

end PartC

section PartD

/-! Part HD: the flats of a finite irreducible Coxeter group. -/

namespace FLATSUM

open Finset F16
open scoped Classical

section Main
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation
local notation "gf" => F16.CoxeterMatrix.geometricForm

/-- the finite set of the roots -/
noncomputable def RR (cs : CoxeterSystem M W) : Finset (B →₀ ℝ) := (F73.RootApi.roots_finite cs).toFinset

theorem mem_RR (cs : CoxeterSystem M W) {b : B →₀ ℝ} : b ∈ RR cs ↔ b ∈ roots cs := Set.Finite.mem_toFinset _

theorem rsys (cs : CoxeterSystem M W) : RS (gf M) (RR cs) :=
  ⟨F16.Glue.geometricForm_comm, F16.Glue.geometricForm_pos cs, fun b hb => F73.RootApi.form_root_self cs ((mem_RR cs).1 hb), fun b hb c hc => by
    rw [mem_RR] at hb hc ⊢
    rw [← F73.RootApi.rootRefl_apply cs hb]
    exact F16.Glue.geometricRepresentation_mem_roots cs _ hc⟩

theorem exists_simple (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ RR cs) : ∃ i, gf M (simpleRoot i) b ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := F73.RootApi.form_eq_sum (M := M) b b
  rw [Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero], (rsys cs).one b hb] at h1
  exact one_ne_zero h1

theorem simple_RR (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ RR cs := (mem_RR cs).2 (F16.Glue.simpleRoot_mem_roots cs i)

/-- the root system of an irreducible group is irreducible -/
theorem irr (cs : CoxeterSystem M W) (hM : IsIrreducible M) : Irr (gf M) (RR cs) := by
  obtain ⟨⟨i0⟩, hconn⟩ := hM
  refine ⟨⟨_, simple_RR cs i0⟩, fun D hD ⟨b, hb⟩ hcl => Finset.Subset.antisymm hD fun c hc => ?_⟩
  obtain ⟨i, hi⟩ := exists_simple cs (hD hb)
  have h1 : simpleRoot i ∈ D := hcl b hb _ (simple_RR cs i) (by rw [F16.Glue.geometricForm_comm]; exact hi)
  have h2 : ∀ j, simpleRoot j ∈ D := by
    intro j
    obtain ⟨w⟩ := hconn.preconnected i j
    clear hi
    induction w with
    | nil => exact h1
    | @cons u v _ hadj _ ih =>
      refine ih (hcl _ h1 _ (simple_RR cs v) fun h3 => ?_)
      obtain ⟨hne, h4⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      have h5 := (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) u v hne).1 h3
      rcases h4 with h4 | h4
      · exact h4 h5
      · exact h4 (by rw [M.symmetric]; exact h5)
  obtain ⟨j, hj⟩ := exists_simple cs hc
  exact hcl _ (h2 j) c hc hj

theorem card_RR (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : (roots cs).ncard = Fintype.card B * χ.order := by
  let χ₁ : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  exact F26.coxnum cs hM χ₁

theorem span_RR (cs : CoxeterSystem M W) : Submodule.span ℝ (RR cs : Set (B →₀ ℝ)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← Finsupp.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Finsupp.smul_single_one i (v i)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (simple_RR cs i)))

/-- the sum of `g(y, b) b` over the roots is `h y` -/
theorem casimir (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (y : B →₀ ℝ) :
    ∑ b ∈ RR cs, gf M y b • b = (χ.order : ℝ) • y := by
  have S := rsys cs
  obtain ⟨c, hc⟩ := S.scal (Finset.Subset.refl _) S.refl (irr cs hM)
  have h1 := S.scal_card (Finset.Subset.refl _) hc
  have h2 : ((RR cs).card : ℝ) = Fintype.card B * χ.order := by
    rw [← Nat.cast_mul, ← card_RR cs hM χ, Set.ncard_eq_toFinset_card _ (F73.RootApi.roots_finite cs)]; rfl
  rw [span_RR, finrank_top, Module.finrank_finsupp_self, h2] at h1
  have h3 : (Fintype.card B : ℝ) ≠ 0 := by
    obtain ⟨⟨i0⟩, -⟩ := hM
    exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i0⟩).ne'
  have h4 : (χ.order : ℝ) = c := mul_left_cancel₀ h3 (by rw [h1, mul_comm])
  rw [h4]
  exact hc y (by rw [span_RR]; exact Submodule.mem_top)

theorem rootsIn_eq (cs : CoxeterSystem M W) (H : Submodule ℝ (B →₀ ℝ)) : F73.rootsIn cs (F73.fixer cs H) = (rt (gf M) (RR cs) H : Set (B →₀ ℝ)) := by
  ext b
  rw [F73.RootApi.mem_rootsIn_iff, Finset.mem_coe, mem_rt, mem_RR]
  exact and_congr_right fun hb => F73.RootApi.rootRefl_mem_fixer_iff cs hb H

theorem comp_iff (cs : CoxeterSystem M W) (H : Submodule ℝ (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) :
    F73.IsRootComponent cs (F73.fixer cs H) (C : Set (B →₀ ℝ)) ↔ IsC (gf M) (rt (gf M) (RR cs) H) C := by
  unfold F73.IsRootComponent IsC
  rw [rootsIn_eq]
  refine and_congr Finset.coe_nonempty (and_congr Finset.coe_subset (and_congr Iff.rfl ⟨fun h D hD hne hcl => ?_, fun h D hD hne hcl => ?_⟩))
  · exact Finset.coe_injective (h D (Finset.coe_subset.2 hD) (Finset.coe_nonempty.2 hne) hcl)
  · have hf : D.Finite := C.finite_toSet.subset hD
    have e : (hf.toFinset : Set (B →₀ ℝ)) = D := hf.coe_toFinset
    rw [← e] at hD hne hcl ⊢
    exact congrArg _ (h hf.toFinset (Finset.coe_subset.1 hD) (Finset.coe_nonempty.1 hne) hcl)

theorem outComp_iff (cs : CoxeterSystem M W) (U H : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) :
    OutComp cs U H C ↔ ∃ C0 : Finset (B →₀ ℝ), (C0 : Set (B →₀ ℝ)) = C ∧ IsC (gf M) (rt (gf M) (RR cs) H) C0 ∧ ¬ C0 ⊆ rt (gf M) (RR cs) U := by
  constructor
  · rintro ⟨h1, h2⟩
    have hf : C.Finite := (rt (gf M) (RR cs) H).finite_toSet.subset (by rw [← rootsIn_eq]; exact h1.2.1)
    have e : (hf.toFinset : Set (B →₀ ℝ)) = C := hf.coe_toFinset
    refine ⟨hf.toFinset, e, (comp_iff cs H _).1 (by rw [e]; exact h1), fun h3 => h2 ?_⟩
    rw [rootsIn_eq, ← e]; exact Finset.coe_subset.2 h3
  · rintro ⟨C0, rfl, h1, h2⟩
    exact ⟨(comp_iff cs H _).2 h1, fun h3 => h2 (by rw [rootsIn_eq] at h3; exact Finset.coe_subset.1 h3)⟩

theorem mem_flat (cs : CoxeterSystem M W) (x : (B →₀ ℝ) × (B →₀ ℝ)) (v : B →₀ ℝ) :
    v ∈ ORI.flat cs x ↔ ∀ t, ϱ cs t x.1 = x.1 → ϱ cs t x.2 = x.2 → ϱ cs t v = v := by
  unfold ORI.flat ROTCM.fixSet
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, Set.mem_setOf_eq, and_imp]

theorem mem_fixer_flat (cs : CoxeterSystem M W) (x : (B →₀ ℝ) × (B →₀ ℝ)) (t : W) :
    t ∈ F73.fixer cs (ORI.flat cs x) ↔ ϱ cs t x.1 = x.1 ∧ ϱ cs t x.2 = x.2 := by
  rw [F73.RootApi.mem_fixer_iff]
  exact ⟨fun h => ⟨h _ ((mem_flat cs x _).2 fun _ h1 _ => h1), h _ ((mem_flat cs x _).2 fun _ _ h2 => h2)⟩, fun h y hy => (mem_flat cs x y).1 hy t h.1 h.2⟩

/-- the flat of a point is an intersection of reflecting hyperplanes (Steinberg) -/
theorem flat_flat (cs : CoxeterSystem M W) (x : (B →₀ ℝ) × (B →₀ ℝ)) : Flat (gf M) (RR cs) (ORI.flat cs x) := by
  intro v hv
  rw [mem_flat]
  intro t h1 h2
  have h3 := (F73.Bridge.fixer_subspace cs (ORI.flat cs x) t).1 ((F73.RootApi.mem_fixer_iff cs _ t).1 ((mem_fixer_flat cs x t).2 ⟨h1, h2⟩))
  clear h1 h2
  induction h3 using Subgroup.closure_induction with
  | mem t ht =>
    obtain ⟨b, hb, h4, h5⟩ := ht
    rw [F73.RootApi.rootRefl_eq_of_isRootReflection cs h4, F73.RootApi.rootRefl_fix_iff cs hb]
    exact hv b (mem_rt.2 ⟨(mem_RR cs).2 hb, h5⟩)
  | one => exact F16.Glue.geometricRepresentation_one_apply cs v
  | mul a b _ _ ha hb => rw [F16.Glue.geometricRepresentation_mul_apply, hb, ha]
  | inv a _ ha =>
    have h6 := F16.Glue.geometricRepresentation_inv_apply_apply cs a v
    rw [ha] at h6; exact h6

end Main

end FLATSUM

end PartD

section PartE

namespace FLATSUM

open Finset F16
open scoped Classical

theorem hyp_dim' {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (g : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) (b : V)
    (hb : ¬ ∀ y ∈ U, g b y = 0) : Module.finrank ℝ (hyp g U b) + 1 = Module.finrank ℝ U := by
  have h1 : (g b) ∘ₗ U.subtype ≠ 0 := fun h0 => hb fun y hy => LinearMap.congr_fun h0 ⟨y, hy⟩
  have h2 : Module.finrank ℝ (LinearMap.ker ((g b) ∘ₗ U.subtype)) + 1 = Module.finrank ℝ U := Module.Dual.finrank_ker_add_one_of_ne_zero h1
  have h3 : Submodule.map U.subtype (LinearMap.ker ((g b) ∘ₗ U.subtype)) = hyp g U b := by
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype]; rfl
  rw [← h2, ← h3, Submodule.finrank_map_subtype_eq]

section Main
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation
local notation "gf" => F16.CoxeterMatrix.geometricForm

theorem hyps_eq (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) :
    Hyps cs U = (((RR cs).filter fun d => d ∉ rt (gf M) (RR cs) U).image (hyp (gf M) U) : Finset (Submodule ℝ (B →₀ ℝ))) := by
  ext H
  simp only [Hyps, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, rootsIn_eq, mem_RR]
  constructor
  · rintro ⟨b, h1, h2, h3⟩; exact ⟨b, ⟨h1, h2⟩, h3.symm⟩
  · rintro ⟨b, ⟨h1, h2⟩, h3⟩; exact ⟨b, h1, h2, h3.symm⟩

theorem hyp_dim (cs : CoxeterSystem M W) {U : Submodule ℝ (B →₀ ℝ)} {b : B →₀ ℝ} (hb : b ∈ RR cs) (hbU : b ∉ rt (gf M) (RR cs) U) :
    Module.finrank ℝ (hyp (gf M) U b) + 1 = Module.finrank ℝ U :=
  hyp_dim' (gf M) U b fun h => hbU (mem_rt.2 ⟨hb, h⟩)

theorem sUnion_uniq (cs : CoxeterSystem M W) {U H : Submodule ℝ (B →₀ ℝ)} {C : Set (B →₀ ℝ)} (hC : OutComp cs U H C) (hu : ∀ C', OutComp cs U H C' → C' = C) :
    ⋃₀ {C | OutComp cs U H C} = C := by
  have : {C | OutComp cs U H C} = {C} := Set.ext fun C' => ⟨fun h => hu C' h, fun h => by rw [Set.mem_singleton_iff.1 h]; exact hC⟩
  rw [this, Set.sUnion_singleton]

theorem out_unique (cs : CoxeterSystem M W) {U H : Submodule ℝ (B →₀ ℝ)} (hU : Flat (gf M) (RR cs) U) (hH : H ∈ Hyps cs U) :
    ∃ C, OutComp cs U H C ∧ ∀ C', OutComp cs U H C' → C' = C := by
  have S := rsys cs
  obtain ⟨p, hp, hp2⟩ := S.proj U
  rw [hyps_eq] at hH
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hH)
  obtain ⟨hbR, hbU⟩ := Finset.mem_filter.1 hb
  obtain ⟨C, hC, hbC⟩ := (S.sub (hyp (gf M) U b)).compEx (mem_rt.2 ⟨hbR, fun y hy => (mem_hyp.1 hy).2⟩)
  refine ⟨C, (outComp_iff cs _ _ _).2 ⟨C, rfl, hC, Finset.not_subset.2 ⟨b, hbC, hbU⟩⟩, fun C' hC' => ?_⟩
  obtain ⟨C0, rfl, h1, h2⟩ := (outComp_iff cs _ _ _).1 hC'
  rw [comp_uniq S hU hp hp2 hC hbC hbU h1 h2]

theorem hNum_order (cs : CoxeterSystem M W) {U H : Submodule ℝ (B →₀ ℝ)} (hU : Flat (gf M) (RR cs) U) (hH : H ∈ Hyps cs U) {C : Set (B →₀ ℝ)} (hC : OutComp cs U H C)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (hM' : IsIrreducible M') (χ' : Bicolouring cs')
    (φ : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hφ : Function.Injective φ) (him : φ '' roots cs' = C) : hNum cs U H = χ'.order := by
  obtain ⟨C1, _, h2⟩ := out_unique cs hU hH
  have h3 : ∀ C', OutComp cs U H C' → C' = C := fun C' h => (h2 C' h).trans (h2 C hC).symm
  unfold hNum
  rw [sUnion_uniq cs hC h3, ← him, Set.ncard_image_of_injective _ hφ, card_RR cs' hM' χ', ← Submodule.map_span]
  have h4 : Submodule.span ℝ (roots cs') = ⊤ := by
    rw [← span_RR cs']; congr 1; ext b; rw [Finset.mem_coe, mem_RR]
  have h5 : (Fintype.card B' : ℝ) ≠ 0 := by
    obtain ⟨⟨i0⟩, -⟩ := hM'
    exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i0⟩).ne'
  rw [← (Submodule.equivMapOfInjective φ hφ _).finrank_eq, h4, finrank_top, Module.finrank_finsupp_self, Nat.cast_mul, mul_div_cancel_left₀ _ h5]

theorem sum_hNum (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {U : Submodule ℝ (B →₀ ℝ)} (hU : Flat (gf M) (RR cs) U) :
    ∑ᶠ H ∈ Hyps cs U, hNum cs U H = Module.finrank ℝ U * (χ.order : ℝ) := by
  have S := rsys cs
  rw [hyps_eq, finsum_mem_coe_finset, mul_comm]
  refine (Finset.sum_congr (by ext H; simp only [Finset.mem_image, Finset.mem_filter]) fun _ _ => rfl).trans
    (main_sum S hU (fun y _ => casimir cs hM χ y) (hNum cs U) fun b hbR hbU C hC hn => ?_)
  have hH : hyp (gf M) U b ∈ Hyps cs U := by
    rw [hyps_eq]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hbR, hbU⟩))
  have h1 : OutComp cs U (hyp (gf M) U b) (C : Set (B →₀ ℝ)) := (outComp_iff cs _ _ _).2 ⟨C, rfl, hC, hn⟩
  obtain ⟨C1, _, h2⟩ := out_unique cs hU hH
  unfold hNum
  rw [sUnion_uniq cs h1 fun C' h => (h2 C' h).trans (h2 _ h1).symm, Set.ncard_coe_finset]
  exact (div_mul_cancel₀ _ ((S.sub _).finrank_comp hC.2.1 hC.1)).symm

end Main

section Unit
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation

theorem unitProof_FLATSUM : UNIT_FLATSUM := by
  intro B W _ _ _ M cs hM χ x
  have hU := flat_flat cs x
  refine ⟨mem_fixer_flat cs x, by rw [hyps_eq]; exact Finset.finite_toSet _, fun H hH => ?_, fun H hH => ?_, fun H hH C hC B' W' _ _ _ M' cs' hM' χ' φ hφ him => hNum_order cs hU hH hC cs' hM' χ' φ hφ him,
    sum_hNum cs hM χ hU⟩
  · rw [hyps_eq] at hH
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hH)
    obtain ⟨hbR, hbU⟩ := Finset.mem_filter.1 hb
    exact ⟨hyp_le b, hyp_dim cs hbR hbU⟩
  · obtain ⟨C, h1, h2⟩ := out_unique cs hU hH
    exact ⟨C, h1, h2⟩

end Unit

end FLATSUM

end PartE
