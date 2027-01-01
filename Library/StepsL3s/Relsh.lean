/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RELSH

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {V : Type*} [LinearOrder V]

/-- `U` is a complex, `O` a subcomplex; every `Fc i`
has `d + 1` vertices; `τ i` is a nonempty subset of `Fc i`; the faces of `Fc i` that are neither in `O` nor in an earlier `Fc j` are exactly
the sets `S` with `τ i ⊆ S ⊆ Fc i`; and `U` is `O` together with all faces of the `Fc i`. -/
def IsRelShelling (U O : Finset (Finset V)) (d : ℤ) (N : ℕ) (Fc τ : ℕ → Finset V) : Prop :=
  IsComplex U ∧ IsComplex O ∧ O ⊆ U ∧
    (∀ i < N, ((Fc i).card : ℤ) = d + 1 ∧ (τ i).Nonempty ∧ τ i ⊆ Fc i ∧
      ∀ S, S ⊆ Fc i → ((S ∉ O ∧ ∀ j < i, ¬ S ⊆ Fc j) ↔ τ i ⊆ S)) ∧
    ∀ S, S ∈ U ↔ (S ∈ O ∨ ∃ i < N, S ⊆ Fc i)

def RelShellable (U O : Finset (Finset V)) (d : ℤ) : Prop :=
  ∃ (N : ℕ) (Fc τ : ℕ → Finset V), IsRelShelling U O d N Fc τ

end Defs

/-- (A) a relatively shellable pair is a good step: `H_k(U, O; ℤ) = 0` for `k ≠ d` and `H_d(U, O; ℤ)` is free (any vertex type, any integer `d`;
`N = 0` is allowed). -/
def RELSH_A.{u} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (U O : Finset (Finset V)) (d : ℤ), RelShellable U O d → StepGood U O d

/-- (B) in dimension 1 every vertex of `U` is joined by a path of edges of `U` to a vertex of `O`. -/
def RELSH_B.{u} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (U O : Finset (Finset V)), RelShellable U O 1 →
    ∀ A, ({A} : Finset V) ∈ U →
      ∃ A', ({A'} : Finset V) ∈ O ∧ Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ U) A A'

/-- The premise at one factor `Q`: -/
def ShellAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 → NewFace Q F u 1 L tb b →
      RelShellable (Ublk Q F u 1 L b) (Oblk Q F u 1 L tb b) (dim (piece Q (some F) u 1))

def CoreNonOrthGe2At (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    2 ≤ dim (piece Q (some F) u 1) → CoreSel Q F u 1 L (fun _ z => z ≠ 1 ∧ ¬ IsOrth Q F L z)

def CoreOrthAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    CoreSel Q F u 1 L (fun _ z => z ≠ 1 ∧ IsOrth Q F L z)

def CoreNonFirstAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 → CoreSel Q F u 1 L (fun _ z => z ≠ 1)

/-- (V*) at `Q` in dimension 1: -/
def VStarD1At (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 → dim (piece Q (some F) u 1) = 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 →
      ¬ IsOrth Q F L z → NewFace Q F u 1 L tb b → VStarAt Q F u 1 L tb b

/-- (V*) in dimension 1; -/
def RELSH_C : Prop :=
  ∀ Q : CoxFactor, ShellAt Q → CoreNonFirstAt Q ∧ CoreNonOrthGe2At Q ∧ CoreOrthAt Q ∧ VStarD1At Q ∧ HXL3.OldVertexAt Q

def UNIT_RELSH.{u} : Prop :=
  RELSH_A.{u} ∧ RELSH_B.{u} ∧ RELSH_C

end RELSH

namespace HXRELSHAux

open F1 HXRF RELSH

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

theorem stepGood_of_subset {V : Type*} [LinearOrder V] (U O : Finset (Finset V)) (d : ℤ) (h : U ⊆ O) :
    StepGood U O d := by
  have hE : ∀ n : ℤ, IsEmpty (faces (U \ O) n) := by
    intro n
    refine ⟨fun x => ?_⟩
    have hx := x.2
    simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at hx
    exact hx.1.2 (h hx.1.1)
  have hS : ∀ n : ℤ, Subsingleton (relHomology U O n) := by
    intro n
    have := hE n
    have hC : Subsingleton (relChains U O n) := ⟨fun f g => funext fun x => (IsEmpty.false x).elim⟩
    have : Subsingleton (LinearMap.ker (relBd U O n (n - 1))) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim (x : relChains U O n) y)⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim x y]
  refine ⟨fun n _ => hS n, ?_⟩
  have := hS d
  infer_instance

theorem free_top (K : Finset (Finset V)) (d : ℤ) [IsEmpty (faces K (d+1))] :
    Module.Free ℤ (homology K d) := by
  have hr : LinearMap.range (bd K (d+1) d) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]
  have hb : (LinearMap.range (bd K (d+1) d)).comap (LinearMap.ker (bd K d (d-1))).subtype = ⊥ := by
    rw [hr, Submodule.comap_bot, Submodule.ker_subtype]
  obtain ⟨_, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (faces K d)) (LinearMap.ker (bd K d (d-1)))
  have := Module.Free.of_basis b
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hb).symm

/-- The complexes after successive facets of the shelling. -/
def stage (O : Finset (Finset V)) (F : ℕ → Finset V) : ℕ → Finset (Finset V)
  | 0 => O
  | i+1 => stage O F i ∪ (F i).powerset

theorem mem_stage {O : Finset (Finset V)} {F : ℕ → Finset V} (i : ℕ) (s : Finset V) :
    s ∈ stage O F i ↔ s ∈ O ∨ ∃ j < i, s ⊆ F j := by
  induction i with
  | zero => simp [stage]
  | succ i ih =>
    rw [stage, Finset.mem_union, Finset.mem_powerset, ih]
    constructor
    · rintro ((ho | ⟨j,hj,hs⟩) | hs)
      · exact Or.inl ho
      · exact Or.inr ⟨j,by omega,hs⟩
      · exact Or.inr ⟨i,by omega,hs⟩
    · rintro (ho | ⟨j,hj,hs⟩)
      · exact Or.inl (Or.inl ho)
      · by_cases e : j = i
        · exact Or.inr (e ▸ hs)
        · exact Or.inl (Or.inr ⟨j,by omega,hs⟩)

theorem stage_complex {O : Finset (Finset V)} (hO : IsComplex O) (F : ℕ → Finset V) (i : ℕ) :
    IsComplex (stage O F i) := by
  refine ⟨(mem_stage i _).2 (Or.inl hO.1), ?_⟩
  intro s hs t ht
  apply (mem_stage i t).2
  rcases (mem_stage i s).1 hs with ho | ⟨j,hj,hf⟩
  · exact Or.inl (hO.2 s ho t ht)
  · exact Or.inr ⟨j,hj,ht.trans hf⟩

theorem stage_new {U O : Finset (Finset V)} {d : ℤ} {N} {F τ : ℕ → Finset V}
    (h : IsRelShelling U O d N F τ) {i} (hi : i < N) {s} (hs : s ⊆ F i) :
    s ∉ stage O F i ↔ τ i ⊆ s := by
  simpa only [mem_stage, not_or, not_exists, not_and] using
    (h.2.2.2.1 i hi).2.2.2 s hs

section Finite
variable {V : Type} [LinearOrder V]

theorem rel_vanish_iff_inclusion (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) :
    Subsingleton (HXRF.relHomology B A n) ↔
      Function.Surjective (F40.inclHom A B n) ∧ Function.Injective (F40.inclHom A B (n - 1)) := by
  have base (i k : ℤ) (hik : i = k + 1) :
      LinearMap.range (F40.connHom B A i k) = LinearMap.ker (F40.inclHom A B k) := by
    subst i
    exact F40.Bridge.exact_at_base A B hA hB hAB k
  have hbase := base n (n - 1) (by omega)
  have htotal := F40.Bridge.exact_at_total A B hA hB hAB n
  have hrel := F40.Bridge.exact_at_rel A B hA hB hAB n
  constructor
  · intro h
    have : Subsingleton (F40.relHomology B A n) := h
    constructor
    · apply LinearMap.range_eq_top.mp
      rw [htotal]
      apply LinearMap.ker_eq_top.mpr
      ext x
      exact Subsingleton.elim _ _
    · apply LinearMap.ker_eq_bot.mp
      rw [← hbase]
      apply LinearMap.range_eq_bot.mpr
      apply LinearMap.ext
      intro x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
  · rintro ⟨hs, hi⟩
    have hz : F40.relProjHom B A n = 0 := LinearMap.ker_eq_top.mp
      (htotal.symm.trans (LinearMap.range_eq_top.mpr hs))
    have hc : F40.connHom B A n (n - 1) = 0 := LinearMap.range_eq_bot.mp
      (hbase.trans (LinearMap.ker_eq_bot.mpr hi))
    have hinj := LinearMap.ker_eq_bot.mp (hrel.symm.trans (LinearMap.range_eq_bot.mpr hz))
    exact ⟨fun x y => hinj (by rw [hc]; rfl)⟩

theorem incl_comp_apply (A B C : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (hBC : B ⊆ C) (n : ℤ) (x : homology A n) :
    F40.inclHom B C n (F40.inclHom A B n x) = F40.inclHom A C n x := by
  classical
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    have cyc {D E : Finset (Finset V)} (hD : IsComplex D) (hDE : D ⊆ E)
        (v : LinearMap.ker (bd D n (n - 1))) :
        F40.extZero D E n v ∈ LinearMap.ker (bd E n (n - 1)) := by
      change bd E n (n - 1) (F6.extZero D E n v) = 0
      rw [F6.bd_extZero hD.2 hDE, LinearMap.mem_ker.mp v.2, map_zero]
    rw [F40.Bridge.inclHom_mk _ _ hA hAB _ z (cyc hA hAB z),
      F40.Bridge.inclHom_mk _ _ hB hBC _ _ (cyc hB hBC _),
      F40.Bridge.inclHom_mk _ _ hA (hAB.trans hBC) _ _ (cyc hA (hAB.trans hBC) _)]
    congr 1
    apply Subtype.ext
    funext t
    by_cases h : t.val ∈ faces A n
    · have hB' : t.val ∈ faces B n := Finset.mem_filter.mpr
        ⟨hAB (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
      simp [F40.extZero, h, hB']
    · by_cases hB' : t.val ∈ faces B n <;> simp [F40.extZero, h, hB']

theorem filtration_vanish (X : ℕ → Finset (Finset V)) (k : ℕ) (n : ℤ)
    (hc : ∀ j, IsComplex (X j)) (hm : ∀ j, X j ⊆ X (j + 1))
    (hs : ∀ j < k, Subsingleton (HXRF.relHomology (X (j + 1)) (X j) n)) :
    Subsingleton (HXRF.relHomology (X k) (X 0) n) := by
  have h0 (j : ℕ) : X 0 ⊆ X j := by
    induction j with
    | zero => exact Finset.Subset.rfl
    | succ j hj => exact hj.trans (hm j)
  induction k with
  | zero => exact F40.Shared.relHomology_self_subsingleton _ _
  | succ k ih =>
    have hv := ih (fun j hj => hs j (by omega))
    obtain ⟨s₁, i₁⟩ := (rel_vanish_iff_inclusion _ _ (hc 0) (hc k) (h0 k) n).1 hv
    obtain ⟨s₂, i₂⟩ := (rel_vanish_iff_inclusion _ _ (hc k) (hc (k+1)) (hm k) n).1 (hs k (by omega))
    apply (rel_vanish_iff_inclusion _ _ (hc 0) (hc _) (h0 _) n).2
    constructor
    · intro y
      obtain ⟨v, rfl⟩ := s₂ y
      obtain ⟨w, rfl⟩ := s₁ v
      exact ⟨w, (incl_comp_apply _ _ _ (hc 0) (hc k) (h0 k) (hm k) n w).symm⟩
    · intro x y h
      apply i₁
      apply i₂
      simpa only [incl_comp_apply _ _ _ (hc 0) (hc k) (h0 k) (hm k)]

theorem cone_acyclic [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (a : V) (_ha : {a} ∈ K)
    (hcone : ∀ s ∈ K, insert a s ∈ K) (i : ℤ) : Subsingleton (homology K i) := by
  rw [F1.Bridge.vanish_iff K i hK]
  intro z hz hgz
  obtain ⟨hzK, hzg⟩ := Submodule.mem_inf.1 hz
  have hF := F5.Cone.coneFacts (V := V)
  set w : Finset V → ℤ := F5.capRestr a z with hw
  have hwa : ∀ t : Finset V, a ∈ t → w t = 0 := fun t ht => by
    rw [hw, F5.Cone.capRestr_apply, ite_eq_left ht]
  have hcw : F5.capCone a w = fun u => if a ∈ u then z u else 0 := by
    funext u
    rw [F5.Cone.capCone_apply]
    by_cases hu : a ∈ u
    · rw [ite_eq_left hu, ite_eq_left hu, hw, F5.Cone.capRestr_apply, ite_eq_right (Finset.notMem_erase a u),
        Finset.insert_erase hu, ← mul_assoc, F1.Chain.sign_mul_self, one_mul]
    · rw [ite_eq_right hu, ite_eq_right hu]
  have hcc : ∀ x : Finset V → ℤ, F5.capCone a (F5.capCone a x) = 0 := fun x => by
    funext u
    rw [F5.Cone.capCone_apply]
    by_cases hu : a ∈ u
    · rw [ite_eq_left hu, F5.Cone.capCone_apply, ite_eq_right (Finset.notMem_erase a u), mul_zero]
      rfl
    · rw [ite_eq_right hu]
      rfl
  set z0 : Finset V → ℤ := z - F5.capCone a w with hz0
  have hz0a : ∀ t : Finset V, a ∈ t → z0 t = 0 := fun t ht => by
    rw [hz0, Pi.sub_apply, hcw]
    show z t - (if a ∈ t then z t else 0) = 0
    rw [ite_eq_left ht, sub_self]
  have hz0g : z0 ∈ gradeC V i := by
    refine Submodule.sub_mem _ hzg ?_
    rw [hcw, F1.Chain.mem_gradeC]
    intro s hs
    show (if a ∈ s then z s else 0) = 0
    rw [(F1.Chain.mem_gradeC).1 hzg s hs, ite_self]
  refine ⟨F5.capCone a z0, Submodule.mem_inf.2 ⟨?_, hF.cone_grade a i z0 hz0g⟩, ?_⟩
  · rw [F1.Chain.mem_supp]
    intro u hu
    rw [F5.Cone.capCone_apply]
    by_cases hau : a ∈ u
    · rw [ite_eq_left hau]
      have hne : u.erase a ∉ K := fun h => hu (Finset.insert_erase hau ▸ hcone _ h)
      rw [hz0, Pi.sub_apply, hcw]
      show sign u a * (z (u.erase a) - (if a ∈ u.erase a then z (u.erase a) else 0)) = 0
      rw [ite_eq_right (Finset.notMem_erase a u), sub_zero, (F1.Chain.mem_supp).1 hzK _ hne, mul_zero]
    · rw [ite_eq_right hau]
  · have hg0 : gbd z0 = -(w - F5.capCone a (gbd w)) := by
      rw [hz0, map_sub, hgz, hF.cone_bd a w hwa, zero_sub]
    rw [hF.cone_bd a z0 hz0a, hg0, map_neg, map_sub, hcc, sub_zero, hz0]
    abel

/-- Excision identifies the relative chains of a step with those of its facet
modulo the old faces in that facet.  For a proper restriction face both complexes
are cones on any vertex outside the restriction face. -/
theorem facet_step [Fintype V] {U O : Finset (Finset V)} {N : ℕ} {d : ℤ}
    {F τ : ℕ → Finset V} (h : IsRelShelling U O d N F τ) {i : ℕ} (hi : i < N)
    {n : ℤ} (hn : n ≠ d) :
    Subsingleton (relHomology (stage O F (i+1)) (stage O F i) n) := by
  classical
  let K := (F i).powerset
  let P := K ∩ stage O F i
  have hK : IsComplex K :=
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ hs _ ht => Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs))⟩
  have hX := stage_complex h.2.1 F i
  have hP : IsComplex P := ⟨Finset.mem_inter.mpr ⟨hK.1,hX.1⟩,by
    intro s hs t ht
    obtain ⟨hk,hx⟩ := Finset.mem_inter.mp hs
    exact Finset.mem_inter.mpr ⟨hK.2 _ hk _ ht,hX.2 _ hx _ ht⟩⟩
  have hp (s : Finset V) (hs : s ⊆ F i) : s ∈ P ↔ ¬ τ i ⊆ s := by
    have e := stage_new h hi hs
    simp only [P, K, Finset.mem_inter, Finset.mem_powerset, hs, true_and]
    tauto
  have eqDiff : stage O F (i+1) \ stage O F i = K \ P := by
    ext s
    simp only [stage, P, K, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  change Subsingleton (homology (stage O F (i+1) \ stage O F i) n)
  rw [eqDiff]
  obtain ⟨hd,_,hτ,_⟩ := h.2.2.2.1 i hi
  by_cases he : τ i = F i
  · have : IsEmpty (faces (K \ P) n) := ⟨by
      rintro ⟨s,hs⟩
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hs
      obtain ⟨hk,hnp⟩ := Finset.mem_sdiff.mp hm
      have hsF := Finset.mem_powerset.mp hk
      have ht : τ i ⊆ s := by by_contra hno; exact hnp ((hp s hsF).2 hno)
      have eq := Finset.Subset.antisymm hsF (he ▸ ht)
      change (s.card : ℤ) = n+1 at hc
      rw [eq] at hc
      omega⟩
    exact F40.Shared.homology_subsingleton_of_isEmpty _ _
  · obtain ⟨v,hvF,hvτ⟩ : ∃ v ∈ F i, v ∉ τ i := by
      by_contra! hall
      exact he (Finset.Subset.antisymm hτ hall)
    have hconeK (s : Finset V) (hs : s ∈ K) : insert v s ∈ K :=
      Finset.mem_powerset.mpr (Finset.insert_subset hvF (Finset.mem_powerset.mp hs))
    have hconeP (s : Finset V) (hs : s ∈ P) : insert v s ∈ P := by
      have hsf := Finset.mem_powerset.mp (Finset.mem_inter.mp hs).1
      apply (hp _ (Finset.insert_subset hvF hsf)).2
      intro ht
      apply (hp s hsf).1 hs
      intro a ha
      exact (Finset.mem_insert.mp (ht ha)).resolve_left (fun e => hvτ (e ▸ ha))
    have := cone_acyclic K hK v (by simpa using hconeK ∅ hK.1) hconeK n
    have := cone_acyclic P hP v (by simpa using hconeP ∅ hP.1) hconeP (n-1)
    apply (rel_vanish_iff_inclusion P K hP hK Finset.inter_subset_left n).2
    exact ⟨F40.Shared.surjective_of_subsingleton_codomain _,
      F40.Shared.injective_of_subsingleton_domain _⟩

theorem finite_shell [Fintype V] {U O : Finset (Finset V)} {d : ℤ} {N}
    {F τ : ℕ → Finset V} (h : IsRelShelling U O d N F τ) : StepGood U O d := by
  classical
  have hlast : stage O F N = U := Finset.ext fun s => (mem_stage N s).trans (h.2.2.2.2 s).symm
  constructor
  · intro n hn
    rw [← hlast]
    exact filtration_vanish (stage O F) N n (stage_complex h.2.1 F)
      (fun _ => Finset.subset_union_left) (fun _ hi => facet_step h hi hn)
  · have : IsEmpty (faces (U \ O) (d+1)) := ⟨by
      rintro ⟨s,hs⟩
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hs
      obtain ⟨hu,ho⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨i,hi,hf⟩ := ((h.2.2.2.2 s).1 hu).resolve_left ho
      have hle := Finset.card_le_card hf
      have he := (h.2.2.2.1 i hi).1
      change (s.card : ℤ) = d+1+1 at hc
      omega⟩
    exact free_top _ _

end Finite

/-- Push a finite family of faces along an order embedding. -/
def push {W : Type*} [LinearOrder W] (f : W ↪o V) (K : Finset (Finset W)) :
    Finset (Finset V) := K.image (Finset.map f.toEmbedding)

/-- (suggested): `sign` is preserved by an order embedding. -/
theorem sign_map {W : Type*} [LinearOrder W] (f : W ↪o V) (s : Finset W) (v : W) :
    sign (s.map f.toEmbedding) (f v) = sign s v := by
  unfold sign
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  exact Finset.filter_congr (fun u _ => by simp)

/-! ## `push` along an order embedding (internal) -/

section PushAux

variable {W : Type*} [LinearOrder W]

/-- membership in `push f K`. -/
theorem mem_push_iff (f : W ↪o V) (K : Finset (Finset W)) (t : Finset V) :
    t ∈ push f K ↔ ∃ s ∈ K, s.map f.toEmbedding = t := by
  unfold push
  exact Finset.mem_image

/-- `f(s) ∈ push f K ↔ s ∈ K`. -/
theorem map_mem_push_iff (f : W ↪o V) (K : Finset (Finset W)) (s : Finset W) :
    s.map f.toEmbedding ∈ push f K ↔ s ∈ K := by
  rw [mem_push_iff]
  constructor
  · rintro ⟨s', hs', h⟩
    rw [Finset.map_inj] at h
    exact h ▸ hs'
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- `push` preserves and reflects being a complex. -/
theorem push_isComplex_iff (f : W ↪o V) (K : Finset (Finset W)) :
    IsComplex (push f K) ↔ IsComplex K := by
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨(map_mem_push_iff f K ∅).1 (by rw [Finset.map_empty]; exact h0), fun s hs t hts => ?_⟩
    exact (map_mem_push_iff f K t).1
      (hd _ ((map_mem_push_iff f K s).2 hs) _ (Finset.map_subset_map.2 hts))
  · rintro ⟨h0, hd⟩
    refine ⟨by rw [← Finset.map_empty f.toEmbedding]; exact (map_mem_push_iff f K ∅).2 h0,
      fun s' hs' t ht => ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K s').1 hs'
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 ht
    exact (map_mem_push_iff f K u).2 (hd s hs u hu)

/-- the image of an `n`-face is an `n`-face of the push. -/
theorem map_mem_faces_push (f : W ↪o V) {K : Finset (Finset W)} {n : ℤ} {s : Finset W}
    (hs : s ∈ faces K n) : s.map f.toEmbedding ∈ faces (push f K) n := by
  unfold faces at hs ⊢
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨(map_mem_push_iff f K s).2 hs.1, by rw [Finset.card_map]; exact hs.2⟩

/-- the faces of dimension `n` of `K` and of `push f K` correspond by `s ↦ f(s)`. -/
noncomputable def pfaceEquiv (f : W ↪o V) (K : Finset (Finset W)) (n : ℤ) :
    faces K n ≃ faces (push f K) n :=
  Equiv.ofBijective (fun s => ⟨(s : Finset W).map f.toEmbedding, map_mem_faces_push f s.2⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (Finset.map_inj.1 (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      have ht' := ht
      unfold faces at ht'
      rw [Finset.mem_filter] at ht'
      obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K t).1 ht'.1
      refine ⟨⟨s, ?_⟩, rfl⟩
      unfold faces
      rw [Finset.mem_filter]
      exact ⟨hs, by rw [Finset.card_map] at ht'; exact ht'.2⟩)

/-- the chain isomorphism `c ↦ c ∘ φ_n` (no sign twist: `f` preserves the order). -/
noncomputable def pchainEquiv (f : W ↪o V) (K : Finset (Finset W)) (n : ℤ) :
    Chains (push f K) n ≃ₗ[ℤ] Chains K n where
  toFun c s := c (pfaceEquiv f K n s)
  invFun d t := d ((pfaceEquiv f K n).symm t)
  map_add' c d := rfl
  map_smul' r c := rfl
  left_inv c := by
    funext t
    simp only [Equiv.apply_symm_apply]
  right_inv d := by
    funext s
    simp only [Equiv.symm_apply_apply]

/-- the boundary-matrix sum for `f(S)`, `f(T)` equals the one for `S`, `T`. -/
theorem bdSum_map (f : W ↪o V) (S T : Finset W) :
    (∑ v ∈ S.map f.toEmbedding,
        if (S.map f.toEmbedding).erase v = T.map f.toEmbedding then sign (S.map f.toEmbedding) v
        else 0) =
      ∑ v ∈ S, if S.erase v = T then sign S v else 0 := by
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← Finset.map_erase, Finset.map_inj]
  split_ifs
  · exact sign_map f S v
  · rfl

/-- the boundary matrix of `push f K` at `(f t, f s)` is that of `K` at `(t, s)`. -/
theorem bdMatrix_push (f : W ↪o V) (K : Finset (Finset W)) (m n : ℤ) (t : faces K n)
    (s : faces K m) :
    bdMatrix (push f K) m n (pfaceEquiv f K n t) (pfaceEquiv f K m s) = bdMatrix K m n t s := by
  unfold bdMatrix
  exact bdSum_map f (s : Finset W) (t : Finset W)

/-- the chain isomorphism commutes with the boundary, in every pair of degrees. -/
theorem bd_pchainEquiv (f : W ↪o V) (K : Finset (Finset W)) (m n : ℤ) (x : Chains (push f K) m) :
    pchainEquiv f K n (bd (push f K) m n x) = bd K m n (pchainEquiv f K m x) := by
  funext t
  show bd (push f K) m n x (pfaceEquiv f K n t) = _
  rw [F4.RelChain.bd_apply_sum, F4.RelChain.bd_apply_sum, ← (pfaceEquiv f K m).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [bdMatrix_push]
  rfl

/-- `push` preserves reduced homology, for every Finset `K`. -/
theorem push_homology_equiv (f : W ↪o V) (K : Finset (Finset W)) (i : ℤ) :
    Nonempty (homology (push f K) i ≃ₗ[ℤ] homology K i) :=
  F4.RelChain.homologyLike_equiv _ _ _ _ (pchainEquiv f K (i + 1)) (pchainEquiv f K i)
    (pchainEquiv f K (i - 1)) (fun x => bd_pchainEquiv f K (i + 1) i x)
    (fun y => bd_pchainEquiv f K i (i - 1) y)

end PushAux

/-- Restrict the shelling to the finite ordered set of vertices of its final complex.
The order embedding preserves the signs of all boundary coefficients. -/
theorem shell_A : RELSH_A := by
  intro V _ U O d hshell
  classical
  obtain ⟨N,F,τ,h⟩ := hshell
  let D := U.biUnion id
  let e := D.orderEmbOfFin rfl
  let pre (s : Finset V) : Finset (Fin D.card) := Finset.univ.filter (fun a => e a ∈ s)
  let pull (K : Finset (Finset V)) : Finset (Finset (Fin D.card)) :=
    Finset.univ.filter (fun s => s.map e.toEmbedding ∈ K)
  have supported {s : Finset V} (hs : s ∈ U) : s ⊆ D :=
    fun a ha => Finset.mem_biUnion.mpr ⟨s,hs,ha⟩
  have sub (s : Finset (Fin D.card)) (t : Finset V) :
      s ⊆ pre t ↔ s.map e.toEmbedding ⊆ t := by
    constructor
    · rintro hh _ hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp (hh ha)).2
    · intro hh a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh (Finset.mem_map_of_mem _ ha)⟩
  have recover (s : Finset V) (hs : s ⊆ D) : (pre s).map e.toEmbedding = s := by
    apply Finset.Subset.antisymm ((sub _ _).1 Finset.Subset.rfl)
    intro a ha
    have hm := hs ha
    rw [← D.map_orderEmbOfFin_univ rfl] at hm
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hm
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx ▸ ha⟩,hx⟩
  have memPull (K : Finset (Finset V)) (s : Finset (Fin D.card)) :
      s ∈ pull K ↔ s.map e.toEmbedding ∈ K := by simp [pull]
  have pushPull (K : Finset (Finset V)) (hk : K ⊆ U) : push e (pull K) = K := by
    ext s
    constructor
    · rintro hs
      obtain ⟨t,ht,rfl⟩ := (mem_push_iff e _ _).1 hs
      exact (memPull _ _).1 ht
    · intro hs
      have hh := recover s (supported (hk hs))
      exact (mem_push_iff e _ s).2 ⟨pre s,(memPull _ _).2 (by rwa [hh]),hh⟩
  have hfD (i) (hi : i < N) : F i ⊆ D :=
    supported ((h.2.2.2.2 _).2 (Or.inr ⟨i,hi,Finset.Subset.rfl⟩))
  have hsmall : IsRelShelling (pull U) (pull O) d N (fun i => pre (F i)) (fun i => pre (τ i)) := by
    refine ⟨(push_isComplex_iff e _).1 (by rw [pushPull _ Finset.Subset.rfl]; exact h.1),
      (push_isComplex_iff e _).1 (by rw [pushPull _ h.2.2.1]; exact h.2.1),
      fun s hs => (memPull _ _).2 (h.2.2.1 ((memPull _ _).1 hs)), ?_, ?_⟩
    · intro i hi
      obtain ⟨hd,ht,hτ,hr⟩ := h.2.2.2.1 i hi
      have hF := recover _ (hfD i hi)
      have hT := recover _ (hτ.trans (hfD i hi))
      have eqCard : (pre (F i)).card = (F i).card := by
        simpa only [Finset.card_map] using congrArg Finset.card hF
      refine ⟨by simpa only [eqCard] using hd, Finset.map_nonempty.mp (hT.symm ▸ ht),
        (sub _ _).2 (by rwa [hT]), ?_⟩
      intro s hs
      have tauSub : pre (τ i) ⊆ s ↔ τ i ⊆ s.map e.toEmbedding := by
        simpa only [hT] using (Finset.map_subset_map (f := e.toEmbedding)
          (s₁ := pre (τ i)) (s₂ := s)).symm
      simpa only [memPull, sub, tauSub] using
        (show ((s.map e.toEmbedding ∉ O ∧ ∀ j < i, ¬ s.map e.toEmbedding ⊆ F j) ↔
          τ i ⊆ s.map e.toEmbedding) from hr _ ((sub _ _).1 hs))
    · intro s
      simpa only [memPull, sub] using h.2.2.2.2 (s.map e.toEmbedding)
  have hs := finite_shell hsmall
  have diff : push e (pull U \ pull O) = U \ O := by
    ext s
    constructor
    · intro hsm
      obtain ⟨t,ht,rfl⟩ := (mem_push_iff e _ _).1 hsm
      simpa only [Finset.mem_sdiff,memPull] using ht
    · intro hsm
      obtain ⟨hu,ho⟩ := Finset.mem_sdiff.mp hsm
      have hh := recover s (supported hu)
      refine (mem_push_iff e _ _).2 ⟨pre s,?_,hh⟩
      simpa only [Finset.mem_sdiff,memPull,hh] using And.intro hu ho
  have equivH (k : ℤ) : Nonempty (relHomology U O k ≃ₗ[ℤ] relHomology (pull U) (pull O) k) := by
    change Nonempty (homology (U \ O) k ≃ₗ[ℤ] homology (pull U \ pull O) k)
    rw [← diff]
    exact push_homology_equiv e _ k
  constructor
  · intro n hn
    have := hs.1 n hn
    exact (equivH n).some.injective.subsingleton
  · have := hs.2
    exact Module.Free.of_equiv (equivH d).some.symm

theorem shell_B : RELSH_B := by
  intro V _ U O hshell
  classical
  obtain ⟨N,F,τ,h⟩ := hshell
  have walk : ∀ i ≤ N, ∀ a : V, {a} ∈ stage O F i →
      ∃ b, {b} ∈ O ∧ Relation.ReflTransGen (fun x y => ({x,y} : Finset V) ∈ U) a b := by
    intro i
    induction i with
    | zero =>
      intro _ a ha
      exact ⟨a,ha,.refl⟩
    | succ i ih =>
      intro hi a ha
      by_cases hold : {a} ∈ stage O F i
      · exact ih (by omega) a hold
      have hiN : i < N := by omega
      have hasub := Finset.mem_powerset.mp ((Finset.mem_union.mp ha).resolve_left hold)
      have hτ := (stage_new h hiN hasub).1 hold
      obtain ⟨hd,ht,_,_⟩ := h.2.2.2.1 i hiN
      obtain ⟨t,ht⟩ := ht
      have hta : t = a := Finset.mem_singleton.mp (hτ ht)
      subst t
      have hcard : (F i).card = 2 := by omega
      obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hcard
      have ham := hasub (Finset.mem_singleton_self a)
      rw [he, Finset.mem_insert, Finset.mem_singleton] at ham
      have other : ∃ b, a ≠ b ∧ F i = {a,b} := by
        rcases ham with rfl | rfl
        · exact ⟨y,hxy,he⟩
        · exact ⟨x,hxy.symm,he.trans (Finset.pair_comm _ _)⟩
      obtain ⟨b,hab,hf⟩ := other
      have hbsub : {b} ⊆ F i := by simp [hf]
      have hb : {b} ∈ stage O F i := by
        by_contra hb
        exact hab (Finset.mem_singleton.mp (((stage_new h hiN hbsub).1 hb) ht))
      obtain ⟨v,hv,hpath⟩ := ih (by omega) b hb
      have hedge : ({a,b} : Finset V) ∈ U := (h.2.2.2.2 _).2 (Or.inr ⟨i,hiN,hf ▸ Finset.Subset.rfl⟩)
      exact ⟨v,hv,.head hedge hpath⟩
  intro a ha
  exact walk N le_rfl a ((mem_stage N _).2 ((h.2.2.2.2 _).1 ha))

open F16 F18 HXT486
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem shell_C : RELSH_C := by
  intro Q h
  have allCore : CoreNonFirstAt Q := by
    intro F u L hnf hmix tb hord b z hz hc hn
    by_cases hnew : NewFace Q F u 1 L tb b
    · exact shell_A _ _ _ _ (h F u L hnf hmix tb hord b z hz hc hn hnew)
    · apply stepGood_of_subset
      intro s hs
      by_contra ho
      exact hnew ⟨s,hs,ho⟩
  have paths : VStarD1At Q := by
    intro F u L hnf hmix hd tb hord b z hz hc hn _ hnew
    have sh := h F u L hnf hmix tb hord b z hz hc hn hnew
    rw [hd] at sh
    exact shell_B _ _ _ sh
  refine ⟨allCore,?_,?_,paths,fun _ => paths⟩
  · intro F u L hf hm _ tb ht b z hz hc hs
    exact allCore F u L hf hm tb ht b z hz hc hs.1
  · intro F u L hf hm tb ht b z hz hc hs
    exact allCore F u L hf hm tb ht b z hz hc hs.1

end HXRELSHAux

theorem RELSH.unitProof_RELSH : RELSH.UNIT_RELSH := by
  exact ⟨HXRELSHAux.shell_A, HXRELSHAux.shell_B, HXRELSHAux.shell_C⟩
