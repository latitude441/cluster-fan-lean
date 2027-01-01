/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part8
public import Library.Tools486.Main
public import Library.Base040.Main
public import Library.Base044.MainOpt
public import Library.Base049.MainOpt
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Library.Base002.Main
public import Library.Base005.Main
public import Library.Base006.Main
public import Library.Base058.MainOpt
public import Library.Base025.Dom
public import Library.Base025.PFD
public import Library.Base047.MainOpt
public import Library.Base008.Main
public import Library.Base049.Main
public import Library.Base065.Main
public import Library.Base060.Main
public import Library.Base032.Main
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Library.Base044.Main
public import Library.Base060.Rot
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Library.Base011.Main
public import Library.Base001.Main
public import Library.Base016.MainOpt
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Library.Base009.Main
public import Library.Base020.Main
public import Library.Base026.Main
public import Library.Base016.Basic
public import Library.Base018.Basic
public import Library.Base010.Glueing
public import Library.Base011.Iso
public import Library.Base015.Cite
public import Library.Base016.CpfApi
public import Library.Base016.OrbitApi
public import Library.Base039.Disj
public import Library.Base039.SxSign
public import Library.Base024.Glue
public import Library.Base017.Glue
public import Library.Base072.Main
public import Library.Base073.Main
public import Library.Base073.RootApi
public import Library.Base073.Bridge
public import Library.Base016.Glue
public import Library.Base008.PD

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.all false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
namespace HXU06

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06oAux

section Homology

variable {V : Type} [LinearOrder V]

theorem stepGood_of_subset (U O : Finset (Finset V)) (h : U ⊆ O) (d : ℤ) :
    StepGood U O d := by
  have hz (n : ℤ) : Subsingleton (HXRF.relHomology U O n) := by
    have : IsEmpty (faces (U \ O) n) := ⟨by
      rintro ⟨s, hs⟩
      have hdiff := (Finset.mem_filter.mp hs).1
      exact (Finset.mem_sdiff.mp hdiff).2 (h (Finset.mem_sdiff.mp hdiff).1)⟩
    exact F40.Shared.homology_subsingleton_of_isEmpty (U \ O) n
  have := hz d
  exact ⟨fun n _ => hz n, inferInstance⟩

omit [LinearOrder V] in
theorem dim_mono {X Y : Finset (Finset V)} (h : X ⊆ Y) : dim X ≤ dim Y := by
  unfold dim
  have h' : X.sup Finset.card ≤ Y.sup Finset.card := Finset.sup_mono h
  omega

theorem top_free (X : Finset (Finset V)) (d : ℤ) (hd : dim X ≤ d) :
    Module.Free ℤ (homology X d) := by
  have := F40.Shared.isEmpty_faces_of_gt X (d + 1) (by omega)
  have hz : bd X (d + 1) d = 0 := by
    apply LinearMap.ext
    intro x
    have e : x = 0 := Subsingleton.elim _ _
    simp [e]
  unfold homology
  rw [hz, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ rfl).symm

theorem stepGood_of_lower (U O : Finset (Finset V)) (d : ℤ) (hd : dim U ≤ d)
    (hlo : ∀ n : ℤ, n < d → Subsingleton (HXRF.relHomology U O n)) :
    StepGood U O d := by
  have hle := (dim_mono (Finset.sdiff_subset : U \ O ⊆ U)).trans hd
  refine ⟨fun n hn => ?_, top_free (U \ O) d hle⟩
  rcases lt_or_gt_of_ne hn with h | h
  · exact hlo n h
  · exact F40.Shared.homology_subsingleton_of_gt _ _ (hle.trans_lt h)

end Homology
section Orthant

variable (Q : CoxFactor) (F : F16.Refl)

theorem cK_squared : cK Q F * cK Q F = 1 := by
  let s := Finset.univ.filter (fun i => Q.chi.colour i = !(jcol F))
  have comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) := by
    intro i hi j hj _
    exact Q.chi.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  calc
    _ = s.noncommProd (Q.cs.simple * Q.cs.simple) _ :=
      (Finset.noncommProd_mul_distrib Q.cs.simple Q.cs.simple comm comm comm).symm
    _ = 1 := Finset.noncommProd_induction _ _ _ (· = 1)
      (by rintro a b rfl rfl; exact one_mul _) rfl (fun i _ => Q.cs.simple_mul_simple_self i)

theorem cK_involutive : Function.Involutive (grp Q (cK Q F)) := by
  intro a
  change ((F16.CoxeterSystem.geometricRepresentation Q.cs) (cK Q F) *
    (F16.CoxeterSystem.geometricRepresentation Q.cs) (cK Q F)) a = a
  rw [← map_mul, cK_squared, map_one]
  rfl

theorem atomOf_cK (a : Q.B →₀ ℝ) : atomOf Q F (grp Q (cK Q F) a) = atomOf Q F a := by
  unfold atomOf
  rw [cK_involutive Q F a, Finset.pair_comm]

theorem omega_isComplex : IsComplex (Omega Q F) := by
  classical
  have hGamma := F16.gammaC_isComplex Q.cs Q.chi
  have emptyGamma := hGamma.1
  constructor
  · apply Finset.mem_image.mpr
    refine ⟨∅, Finset.mem_filter.mpr ⟨emptyGamma, emptyGamma, ?_, ?_⟩, by simp⟩ <;> simp
  rintro σ hσ τ hτσ
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hσ
  obtain ⟨hG, _, hpos, hfix⟩ := Finset.mem_filter.mp hT
  let R := T.filter (fun a => atomOf Q F a ∈ τ)
  have hRT : R ⊆ T := Finset.filter_subset ..
  have hRG : R ∈ gammaC Q.chi := hGamma.2 T hG R hRT
  have inT {a} (ha : a ∈ T) : grp Q (cK Q F) a ∈ T := hfix ▸ Finset.mem_image_of_mem _ ha
  have inR {a} (ha : a ∈ R) : grp Q (cK Q F) a ∈ R := by
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨inT h, (atomOf_cK Q F a).symm ▸ h'⟩
  have hfixR : R.image (grp Q (cK Q F)) = R := by
    ext a
    constructor
    · rintro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact inR hv
    · intro h
      exact Finset.mem_image.mpr ⟨_, inR h, cK_involutive Q F a⟩
  apply Finset.mem_image.mpr
  refine ⟨R, Finset.mem_filter.mpr ⟨hRG, hRG, fun a ha => hpos a (hRT ha), hfixR⟩, ?_⟩
  ext A
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp ha).2
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hτσ h)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩, rfl⟩

theorem AT_isComplex (q : Q.B →₀ ℝ) (T : Finset Q.B) (hq : (Nq Q q).Nonempty) :
    IsComplex (AT Q F q T) := by
  classical
  have hΩ := omega_isComplex Q F
  have pieceSub (r : Q.B →₀ ℝ) {σ τ} (hσ : σ ∈ OmPiece Q F r) (h : τ ⊆ σ) :
      τ ∈ OmPiece Q F r := by
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hΩ.2 σ hs τ h, fun A hA => hp A (h hA)⟩
  constructor
  · obtain ⟨r, hr⟩ := hq
    apply Finset.mem_filter.mpr
    refine ⟨hΩ.1, Or.inl (Finset.mem_filter.mpr ⟨hΩ.1, r, hr, ?_⟩)⟩
    exact Finset.mem_filter.mpr ⟨hΩ.1, by simp⟩
  · intro σ hσ τ h
    obtain ⟨hσΩ, hσA⟩ := Finset.mem_filter.mp hσ
    have hτ := hΩ.2 σ hσΩ τ h
    refine Finset.mem_filter.mpr ⟨hτ, ?_⟩
    rcases hσA with ho | ⟨j, hj, hp⟩
    · obtain ⟨_, r, hr, hp⟩ := Finset.mem_filter.mp ho
      exact Or.inl (Finset.mem_filter.mpr ⟨hτ, r, hr, pieceSub r hp h⟩)
    · exact Or.inr ⟨j, hj, pieceSub _ hp h⟩

end Orthant

section Chamber

variable {V : Type} [LinearOrder V]

theorem relative_of_acyclic (P A : Finset (Finset V)) (hP : IsComplex P) (hA : IsComplex A)
    (hsub : A ⊆ P) (hacyc : ∀ n, Subsingleton (homology P n)) (d : ℤ)
    (hlo : ∀ n : ℤ, n ≠ d - 1 → Subsingleton (homology A n))
    (hfree : Module.Free ℤ (homology A (d - 1))) :
    StepGood P A d := by
  have hbij (n : ℤ) : Function.Bijective (F40.connHom P A n (n - 1)) := by
    constructor
    · exact ((F40.Bridge.vanish_iff_conn A P hA hP hsub n).1 (hacyc n)).2
    · have sur (i k : ℤ) (hk : i = k + 1) : Function.Surjective (F40.connHom P A i k) := by
        subst i
        exact ((F40.Bridge.vanish_iff_conn A P hA hP hsub k).1 (hacyc k)).1
      exact sur _ _ (by omega)
  refine ⟨fun n hn => ?_, Module.Free.of_equiv (LinearEquiv.ofBijective _ (hbij d)).symm⟩
  have := hlo (n - 1) (by omega)
  exact F40.Shared.subsingleton_of_injective _ (hbij n).1

theorem chamberStep (hc : CPT_All) (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ)
    (hq : OrthDatum Q F q) (T : Finset Q.B) (hT : ∀ j ∈ T, InJ Q F j)
    (hacyc : ∀ n, Subsingleton (homology (Omega Q F) n)) :
    StepGood (Omega Q F) (AT Q F q T) ((mJ Q F : ℤ) - 1) := by
  obtain ⟨_, hv, hf⟩ := hc Q F q hq T hT
  apply relative_of_acyclic _ _ (omega_isComplex Q F) (AT_isComplex Q F q T hq.2.2) (Finset.filter_subset ..) hacyc
  · intro n hn
    exact hv n (by omega)
  · rwa [show (mJ Q F : ℤ) - 1 - 1 = (mJ Q F : ℤ) - 2 by omega]

end Chamber

section Blocks

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)

theorem earlierBlock (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1) :
    tb (cw Q)⁻¹ < tb b := by
  have hzero : kap Q L (cw Q)⁻¹ = 0 := by
    apply Nat.le_zero.mp
    apply Nat.sInf_le
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    simp
  apply ht.2
  rw [hzero, ← hz.2]
  exact Nat.pos_of_ne_zero (fun h => hne (Q.cs.length_eq_zero_iff.mp h))

theorem noNewEmpty (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1) :
    ∅ ∉ Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b := by
  classical
  intro h
  obtain ⟨hU, hO⟩ := Finset.mem_sdiff.mp h
  apply hO
  refine Finset.mem_filter.mpr ⟨hU, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).1, ?_⟩⟩
  exact ⟨(cw Q)⁻¹, earlierBlock Q L tb b z ht hz hne, 1, Subgroup.one_mem _, by simp [InSheet]⟩

theorem coreAt_of_lower (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1)
    (h : ∀ n : ℤ, 0 ≤ n → n < dim (piece Q (some F) u 1) →
      Subsingleton (HXRF.relHomology (Ublk Q F u 1 L b) (Oblk Q F u 1 L tb b) n)) :
    CoreAt Q F u 1 L tb b := by
  classical
  apply stepGood_of_lower
  · exact dim_mono (Finset.filter_subset ..)
  intro n hn
  by_cases h0 : 0 ≤ n
  · exact h n h0 hn
  let X := Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b
  have hX : ∅ ∉ X := noNewEmpty Q F u L tb b z ht hz hne
  have : IsEmpty (faces X n) := ⟨by
    rintro ⟨s, hs⟩
    obtain ⟨hs', he⟩ := Finset.mem_filter.mp hs
    have hcard : (s.card : ℤ) = n + 1 := he
    have : s.card = 0 := by omega
    exact hX ((Finset.card_eq_zero.mp this) ▸ hs')⟩
  exact F40.Shared.homology_subsingleton_of_isEmpty X n

end Blocks

section Filtration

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

end Filtration

section Sheets

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)

theorem memberComplex : IsComplex (piece Q (some F) u 1) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem inSheet_down {w : Q.G} {σ τ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : InSheet Q w σ) (ht : τ ⊆ σ) : InSheet Q w τ :=
  fun A hA => hs A (ht hA)

theorem inBlock_down {y : Q.G} {σ τ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : InBlock Q L y σ) (ht : τ ⊆ σ) : InBlock Q L y τ := by
  obtain ⟨g, hg, h⟩ := hs
  exact ⟨g, hg, inSheet_down Q h ht⟩

theorem oldComplex (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1) :
    IsComplex (Oblk Q F u 1 L tb b) := by
  classical
  have hK := memberComplex Q F u
  have emptyU : ∅ ∈ Ublk Q F u 1 L b :=
    Finset.mem_filter.mpr ⟨hK.1, 1, Subgroup.one_mem _, by simp [InSheet]⟩
  constructor
  · by_contra h
    exact noNewEmpty Q F u L tb b z ht hz hne (Finset.mem_sdiff.mpr ⟨emptyU, h⟩)
  · intro σ hσ τ h
    obtain ⟨hU, hB⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hKσ, hβ⟩ := Finset.mem_filter.mp hU
    obtain ⟨_, y, hy, hs⟩ := Finset.mem_filter.mp hB
    have hKτ := hK.2 σ hKσ τ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hKτ, inBlock_down Q L hβ h⟩,
      Finset.mem_filter.mpr ⟨hKτ, y, hy, inBlock_down Q L hs h⟩⟩

open Classical in
noncomputable def sheet (w : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u 1).filter (InSheet Q w)

theorem sheetComplex (w : Q.G) : IsComplex (sheet Q F u w) := by
  classical
  have hK := memberComplex Q F u
  refine ⟨Finset.mem_filter.mpr ⟨hK.1, by simp [InSheet]⟩, ?_⟩
  intro σ hσ τ h
  obtain ⟨hKσ, hs⟩ := Finset.mem_filter.mp hσ
  exact Finset.mem_filter.mpr ⟨hK.2 σ hKσ τ h, inSheet_down Q hs h⟩

end Sheets

section SheetFiltration

variable {V : Type} [LinearOrder V]

def stage (O : Finset (Finset V)) (S : ℕ → Finset (Finset V)) : ℕ → Finset (Finset V)
  | 0 => O
  | j + 1 => stage O S j ∪ S j

theorem mem_stage (O : Finset (Finset V)) (S : ℕ → Finset (Finset V)) (k : ℕ) (σ : Finset V) :
    σ ∈ stage O S k ↔ σ ∈ O ∨ ∃ i < k, σ ∈ S i := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    rw [stage, Finset.mem_union, ih]
    constructor
    · rintro ((h | ⟨i, hi, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
      · exact Or.inr ⟨k, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact Or.inl (Or.inr ⟨i, hlt, h⟩)
        · exact Or.inr h

theorem stage_complex (O : Finset (Finset V)) (S : ℕ → Finset (Finset V))
    (hO : IsComplex O) (hS : ∀ i, IsComplex (S i)) (k : ℕ) : IsComplex (stage O S k) := by
  refine ⟨(mem_stage ..).2 (Or.inl hO.1), ?_⟩
  intro σ hσ τ h
  rcases (mem_stage ..).1 hσ with ho | ⟨i, hi, hs⟩
  · exact (mem_stage ..).2 (Or.inl (hO.2 σ ho τ h))
  · exact (mem_stage ..).2 (Or.inr ⟨i, hi, (hS i).2 σ hs τ h⟩)

theorem stage_vanish (O : Finset (Finset V)) (S : ℕ → Finset (Finset V))
    (hO : IsComplex O) (hS : ∀ i, IsComplex (S i)) (k : ℕ) (n : ℤ)
    (h : ∀ i < k, Subsingleton (homology (S i \ stage O S i) n)) :
    Subsingleton (HXRF.relHomology (stage O S k) O n) := by
  apply filtration_vanish (stage O S) k n (stage_complex O S hO hS)
    (fun _ => Finset.subset_union_left)
  intro i hi
  change Subsingleton (homology ((stage O S i ∪ S i) \ stage O S i) n)
  have he : (stage O S i ∪ S i) \ stage O S i = S i \ stage O S i := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [he]
  exact h i hi

end SheetFiltration

section BlockFiltration

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G)

theorem last_stage (w : ℕ → Q.G) (k : ℕ) (hw : ∀ i < k, w i ∈ parabolic Q.cs ↑L)
    (hcover : ∀ g ∈ parabolic Q.cs ↑L, ∃ i < k, w i = g) :
    stage (Oblk Q F u 1 L tb b) (fun i => sheet Q F u (w i * b)) k = Ublk Q F u 1 L b := by
  classical
  ext σ
  rw [mem_stage]
  constructor
  · rintro (ho | ⟨i, hi, hs⟩)
    · exact (Finset.mem_filter.mp ho).1
    · obtain ⟨hK, h⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hK, w i, hw i hi, h⟩
  · intro h
    obtain ⟨hK, g, hg, hs⟩ := Finset.mem_filter.mp h
    obtain ⟨i, hi, hgi⟩ := hcover g hg
    exact Or.inr ⟨i, hi, Finset.mem_filter.mpr ⟨hK, hgi.symm ▸ hs⟩⟩

end BlockFiltration

theorem mJ_pos (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (z : Q.G)
    (hf : IsNF Q L u 1) (hm : Mixed Q u 1) (ho : IsOrth Q F L z) : 0 < mJ Q F := by
  by_contra! h
  have hL : L = ∅ := Finset.card_eq_zero.mp (le_antisymm (ho.2.le.trans h) (Nat.zero_le _))
  apply hm.2
  intro x hx
  have hx' := (hf.2.2 x).2 ⟨by simp [hL], by simp [dlin]⟩
  rw [hx'] at hx
  ext i
  have hi := congrArg (fun v : Q.B →₀ ℝ => v i) hx
  simp at hi
  change x i = 0
  linarith

section LabelMaps

theorem homology_image_embedding {V W : Type} [oV : LinearOrder V] [LinearOrder W]
    (f : V ↪ W) (X : Finset (Finset V)) (n : ℤ) :
    Nonempty (homology X n ≃ₗ[ℤ] homology (X.image (Finset.map f)) n) := by
  let o : LinearOrder V := LinearOrder.lift' f f.injective
  let e : V ↪o W := ⟨f, Iff.rfl⟩
  obtain ⟨a⟩ := @F4.RelChain.relabel_homology' V V oV o (Equiv.refl V) X n
  rw [F16.IsoCM.relabel_refl_eq] at a
  obtain ⟨b⟩ := F10.Stellar.push_homology_equiv e X n
  exact ⟨a.trans b.symm⟩

variable (Q : CoxFactor)

noncomputable def liftRoot (w : Q.G) : (Q.B →₀ ℝ) ↪ CPFVtx Q.B :=
  ⟨fun a => ⟨a, grp Q w (xv Q.chi a)⟩, fun _ _ h => congrArg CPFVtx.root h⟩

noncomputable def liftAtom (w : Q.G) : AtomOf (Q.B →₀ ℝ) ↪ AtomOf (CPFVtx Q.B) where
  toFun A := ⟨A.val.map (liftRoot Q w)⟩
  inj' := by
    rintro ⟨s⟩ ⟨t⟩ h
    exact congrArg AtomOf.mk (Finset.map_injective _ (congrArg AtomOf.val h))

open Classical in
noncomputable def labelAtom (A : AtomOf (CPFVtx Q.B)) : AtomOf (Q.B →₀ ℝ) :=
  ⟨A.val.image CPFVtx.root⟩

open Classical in
noncomputable def labels (X : Finset (Finset (AtomOf (CPFVtx Q.B)))) :
    Finset (Finset (AtomOf (Q.B →₀ ℝ))) := X.image (Finset.image (labelAtom Q))

theorem lift_labels (w : Q.G) (X : Finset (Finset (AtomOf (CPFVtx Q.B))))
    (hX : ∀ σ ∈ X, InSheet Q w σ) :
    (labels Q X).image (Finset.map (liftAtom Q w)) = X := by
  classical
  have recover {σ A} (hs : σ ∈ X) (hA : A ∈ σ) : liftAtom Q w (labelAtom Q A) = A := by
    apply (show Function.Injective (@AtomOf.val (CPFVtx Q.B)) from fun ⟨_⟩ ⟨_⟩ h => congrArg _ h)
    ext x
    change x ∈ (A.val.image CPFVtx.root).map (liftRoot Q w) ↔ x ∈ A.val
    have fix (y) (hy : y ∈ A.val) : liftRoot Q w y.root = y := by
      rcases y with ⟨r, p⟩
      exact congrArg (CPFVtx.mk r) (hX σ hs A hA _ hy).symm
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      rwa [fix _ hy]
    · intro h
      exact Finset.mem_map.mpr ⟨x.root, Finset.mem_image_of_mem _ h, fix _ h⟩
  have recoverFace {σ} (hs : σ ∈ X) : (σ.image (labelAtom Q)).map (liftAtom Q w) = σ := by
    ext A
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ha
      rwa [recover hs hB]
    · intro h
      exact Finset.mem_map.mpr ⟨_, Finset.mem_image_of_mem _ h, recover hs h⟩
  ext σ
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rwa [recoverFace ht]
  · intro h
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ h, recoverFace h⟩

theorem sheet_homology (w : Q.G) (X : Finset (Finset (AtomOf (CPFVtx Q.B))))
    (hX : ∀ σ ∈ X, InSheet Q w σ) (n : ℤ) :
    Nonempty (homology (labels Q X) n ≃ₗ[ℤ] homology X n) := by
  have h := homology_image_embedding (liftAtom Q w) (labels Q X) n
  rwa [lift_labels Q w X hX] at h

end LabelMaps

section ChamberLower

theorem chamber_vanish_below (hc : CPT_All) (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ)
    (hq : OrthDatum Q F q) (T : Finset Q.B) (hT : ∀ j ∈ T, InJ Q F j)
    (n : ℤ) (hn : n < (mJ Q F : ℤ) - 1) (hP : Subsingleton (homology (Omega Q F) n)) :
    Subsingleton (HXRF.relHomology (Omega Q F) (AT Q F q T) n) := by
  have h := (F40.Bridge.vanish_iff_conn _ _ (AT_isComplex Q F q T hq.2.2)
    (omega_isComplex Q F) (Finset.filter_subset ..) n).1 hP
  have := (hc Q F q hq T hT).2.1 (n - 1) (by omega)
  exact F40.Shared.subsingleton_of_injective _ h.2

end ChamberLower

section ChamberIdentification

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G)

noncomputable def newSheet (w : ℕ → Q.G) (i : ℕ) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  sheet Q F u (w i * b) \ stage (Oblk Q F u 1 L tb b) (fun j => sheet Q F u (w j * b)) i

theorem coreAt_of_labeled_chambers (hc : CPT_All) (z : Q.G)
    (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1)
    (hd : dim (piece Q (some F) u 1) ≤ (mJ Q F : ℤ) - 1)
    (q : Q.B →₀ ℝ) (hq : OrthDatum Q F q)
    (hacyc : ∀ n : ℤ, 0 ≤ n → n < dim (piece Q (some F) u 1) → Subsingleton (homology (Omega Q F) n))
    (w : ℕ → Q.G) (k : ℕ) (hw : ∀ i < k, w i ∈ parabolic Q.cs ↑L)
    (hcover : ∀ g ∈ parabolic Q.cs ↑L, ∃ i < k, w i = g)
    (hid : ∀ i < k, ∃ T : Finset Q.B, (∀ j ∈ T, InJ Q F j) ∧
      labels Q (newSheet Q F u L tb b w i) = Omega Q F \ AT Q F q T) :
    CoreAt Q F u 1 L tb b := by
  classical
  apply coreAt_of_lower Q F u L tb b z ht hz hne
  intro n h0 hn
  rw [← last_stage Q F u L tb b w k hw hcover]
  apply stage_vanish _ _ (oldComplex Q F u L tb b z ht hz hne) (fun i => sheetComplex Q F u _) k n
  intro i hi
  let X := newSheet Q F u L tb b w i
  change Subsingleton (homology X n)
  obtain ⟨T, hT, hlabels⟩ := hid i hi
  have eqv := sheet_homology Q (w i * b) X (fun _ hs => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2) n
  change labels Q X = _ at hlabels
  rw [hlabels] at eqv
  obtain ⟨e⟩ := eqv
  have H : Subsingleton (homology (Omega Q F \ AT Q F q T) n) :=
    chamber_vanish_below hc Q F q hq T hT n (by omega) (hacyc n h0 hn)
  exact ⟨fun x y => e.symm.injective (H.elim _ _)⟩

end ChamberIdentification

section SheetStabilizer

variable (Q : CoxFactor) (w v : Q.G)

theorem inSheet_lift_iff (σ : Finset (AtomOf (Q.B →₀ ℝ))) :
    InSheet Q v (σ.map (liftAtom Q w)) ↔
    ∀ A ∈ σ, ∀ a ∈ A.val, grp Q w (xv Q.chi a) = grp Q v (xv Q.chi a) := by
  constructor
  · intro h A hA a ha
    exact h _ (Finset.mem_map_of_mem _ hA) _ (Finset.mem_map_of_mem (liftRoot Q w) ha)
  · intro h B hB x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact h A hA a ha

theorem frame_fix_iff (a : Q.B →₀ ℝ) :
    grp Q w (xv Q.chi a) = grp Q v (xv Q.chi a) ↔
      grp Q ((v * (cw Q)⁻¹)⁻¹ * (w * (cw Q)⁻¹)) (HXRF.lam Q a) = HXRF.lam Q a := by
  let R := F16.CoxeterSystem.geometricRepresentation Q.cs
  have mul_act (g h : Q.G) (x : Q.B →₀ ℝ) : R g (R h x) = R (g * h) x := by rw [map_mul]; rfl
  change R w _ = R v _ ↔ R _ (R _ _) = R _ _
  constructor
  · intro h
    have h' := congrArg (fun x => R ((v * (cw Q)⁻¹)⁻¹) x) h
    simp only [mul_act] at h' ⊢
    convert h' using 2 <;> group
  · intro h
    have h' := congrArg (fun x => R (v * (cw Q)⁻¹) x) h
    simp only [mul_act] at h'
    convert h' using 2 <;> group

end SheetStabilizer

section Coordinates

variable (Q : CoxFactor)

theorem exterior_fixed (L : Finset Q.B) {w : Q.G} (hw : w ∈ parabolic Q.cs ↑L) :
    ∀ x : Q.B →₀ ℝ, ∀ k ∉ L, grp Q w x k = x k := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact fun x k hk => F8.Inv.simple_apply_apply_of_ne Q.cs i x (fun he => hk (he ▸ hi))
  | one => intro x k hk; simp [grp]
  | mul g h _ _ ig ih =>
    intro x k hk
    have eh : grp Q (g * h) x = grp Q g (grp Q h x) :=
      F8.Bridge.geometricRepresentation_mul_apply Q.cs g h x
    rw [eh, ig _ k hk, ih _ k hk]
  | inv g _ ih =>
    intro x k hk
    have h := ih (grp Q g⁻¹ x) k hk
    have he : grp Q g (grp Q g⁻¹ x) = x :=
      F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs g x
    rw [he] at h
    exact h.symm

theorem phiL_supported {L : Finset Q.B} {r : Q.B →₀ ℝ} (hr : r ∈ PhiL Q L) :
    r ∈ Finsupp.supported ℝ ℝ (L : Set Q.B) := by
  obtain ⟨w, hw, i, hi, rfl⟩ := hr
  apply (Finsupp.mem_supported' ℝ _).2
  intro k hk
  rw [exterior_fixed Q L hw _ k hk]
  exact Finsupp.single_eq_of_ne (fun h => hk (h ▸ hi))

theorem grp_injective (z : Q.G) : Function.Injective (grp Q z) :=
  (show Function.LeftInverse (grp Q z⁻¹) (grp Q z) from
    F8.Bridge.geometricRepresentation_inv_apply_apply Q.cs z).injective

theorem orth_support_map (F : F16.Refl) (L : Finset Q.B) (z : Q.G) (ho : IsOrth Q F L z) :
    (Finsupp.supported ℝ ℝ {j | InJ Q F j}).map (grp Q z) = Finsupp.supported ℝ ℝ (L : Set Q.B) := by
  classical
  let J : Finset Q.B := Finset.univ.filter (InJ Q F)
  have hset : (↑J : Set Q.B) = {j | InJ Q F j} := by ext; simp [J]
  have hdim (S : Finset Q.B) : Module.finrank ℝ (Finsupp.supported ℝ ℝ (S : Set Q.B)) = S.card := by
    rw [(Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (↑S : Set Q.B)).finrank_eq,
      Module.finrank_finsupp]
    simp
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.map_le_iff_le_comap, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact phiL_supported Q (ho.1 j hj)
  · rw [← hset, ← (Submodule.equivMapOfInjective (grp Q z) (grp_injective Q z) (Finsupp.supported ℝ ℝ (↑J : Set Q.B))).finrank_eq, hdim, hdim]
    exact ho.2.le

theorem exterior_image (F : F16.Refl) (L : Finset Q.B) (z : Q.G) (ho : IsOrth Q F L z)
    {r : Q.B →₀ ℝ} (hr : ∃ j, ¬ InJ Q F j ∧ r j ≠ 0) : ∃ k ∉ L, grp Q z r k ≠ 0 := by
  by_contra! h
  have hx := (Finsupp.mem_supported' (s := (L : Set Q.B)) ℝ (grp Q z r)).2 h
  rw [← orth_support_map Q F L z ho] at hx
  obtain ⟨v, hv, hzr⟩ := hx
  obtain rfl := grp_injective Q z hzr
  obtain ⟨j, hj, hne⟩ := hr
  exact hne ((Finsupp.mem_supported' ℝ _).1 hv j hj)

theorem restricted_point (F : F16.Refl) (L : Finset Q.B) (z : Q.G) (ho : IsOrth Q F L z)
    (hne : z ≠ 1) (hdes : ¬ JDescent Q F 1 z) :
    ∃ q : Q.B →₀ ℝ, IsRDatum Q F q ∧ (Nq Q q).Nonempty ∧
      ∀ r, gf Q r q = ∑ k ∈ Lᶜ, grp Q z r k := by
  classical
  obtain ⟨ω, hw⟩ := F8.exists_isFundamentalWeights Q.cs
  unfold F8.IsFundamentalWeights at hw
  let e := ∑ k ∈ Lᶜ, ω k
  let q := grp Q z⁻¹ e
  have coord (x : Q.B →₀ ℝ) (i : Q.B) : gf Q x (ω i) = x i := by
    change F8.CoxeterMatrix.geometricForm Q.M x (ω i) = x i
    rw [F8.CH.form_eq_sum]
    by_cases hi : i ∈ x.support
    · simp [hw, hi]
    · simp [hw, hi, Finsupp.notMem_support_iff.mp hi]
  have form (r : Q.B →₀ ℝ) : gf Q r q = ∑ k ∈ Lᶜ, grp Q z r k := by
    have he : grp Q z q = e := F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs z e
    calc
      _ = gf Q (grp Q z r) (grp Q z q) := (F8.Bridge.geometricForm_geometricRepresentation Q.cs z r q).symm
      _ = _ := by rw [he]; simp [e, map_sum, coord]
  have strict (x : Q.B →₀ ℝ) (hs : ∃ k ∉ L, x k ≠ 0) :
      (F8.IsNonneg x → 0 < ∑ k ∈ Lᶜ, x k) ∧ (F8.IsNonpos x → ∑ k ∈ Lᶜ, x k < 0) := by
    obtain ⟨i, hi, hx⟩ := hs
    exact ⟨fun h => Finset.sum_pos' (fun k _ => h k) ⟨i, Finset.mem_compl.mpr hi, (h i).lt_of_ne' hx⟩,
      fun h => Finset.sum_neg' (fun k _ => h k) ⟨i, Finset.mem_compl.mpr hi, (h i).lt_of_ne hx⟩⟩
  refine ⟨q, ⟨?_, ?_⟩, ?_, form⟩
  · intro j hj
    rw [form]
    have h := (Finsupp.mem_supported' ℝ _).1 (phiL_supported Q (ho.1 j hj))
    exact Finset.sum_eq_zero fun k hk => h k (Finset.mem_compl.mp hk)
  · intro r hr hs
    have h := strict _ (exterior_image Q F L z ho hs)
    rw [form]
    rcases (F8.root_nonneg_or_nonpos Q.cs _ (F8.Bridge.geometricRepresentation_mem_roots Q.cs z hr.1)).1 with hp | hn
    · exact (h.1 hp).ne'
    · exact (h.2 hn).ne
  · obtain ⟨k, hk⟩ := Q.cs.exists_rightDescent_of_ne_one hne
    have hJ : ¬ InJ Q F k := fun h => hdes ⟨k, h, hk, hk⟩
    have outside := exterior_image Q F L z ho (r := simpleRoot k) ⟨k, hJ, by simp [simpleRoot]⟩
    refine ⟨simpleRoot k, F8.Inv.simpleRoot_mem_positiveRoots Q.cs k, ?_⟩
    rw [form]
    exact (strict _ outside).2 (F8.nonpos_of_length_gt Q.cs z k hk)

end Coordinates

section SimpleSystems

variable (Q : CoxFactor)

theorem noLeftDescent (L : Finset Q.B) (b z : Q.G) (hz : IsBlockMin Q L b z)
    {i : Q.B} (hi : i ∈ L) :
    Q.cs.length z⁻¹ < Q.cs.length (z⁻¹ * Q.cs.simple i) := by
  have hsimple : Q.cs.simple i ∈ parabolic Q.cs (↑L) :=
    Subgroup.subset_closure ⟨i, hi, rfl⟩
  obtain ⟨⟨g, hg, he⟩, hlen⟩ := hz
  have hle : kap Q L b ≤ Q.cs.length (Q.cs.simple i * z) := by
    apply Nat.sInf_le
    exact ⟨Q.cs.simple i * g, Subgroup.mul_mem _ hsimple hg, by rw [he]; simp [mul_assoc]⟩
  have eqLen : Q.cs.length (z⁻¹ * Q.cs.simple i) = Q.cs.length (Q.cs.simple i * z) := by
    rw [← Q.cs.length_inv (z⁻¹ * Q.cs.simple i)]
    simp
  apply lt_of_le_of_ne _ (Q.cs.length_mul_simple_ne z⁻¹ i).symm
  simpa only [Q.cs.length_inv, eqLen, hlen] using hle

theorem noRightDescent (F : F16.Refl) (z : Q.G) (hn : ¬ JDescent Q F 1 z)
    {j : Q.B} (hj : InJ Q F j) :
    Q.cs.length z < Q.cs.length (z * Q.cs.simple j) := by
  have h1 : ¬ Q.cs.length (z * Q.cs.simple j) < Q.cs.length z := fun h => hn ⟨j, hj, h, h⟩
  exact lt_of_le_of_ne (le_of_not_gt h1) (Q.cs.length_mul_simple_ne z j).symm

theorem coord_sum (f : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (x : Q.B →₀ ℝ) (k : Q.B) :
    f x k = ∑ i ∈ x.support, x i * f (simpleRoot i) k := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply]
  rfl

theorem simple_image (F : F16.Refl) (L : Finset Q.B) (b z : Q.G) (hz : IsBlockMin Q L b z)
    (ho : IsOrth Q F L z) (hd : ¬ JDescent Q F 1 z) {j : Q.B} (hj : InJ Q F j) :
    ∃ i ∈ L, grp Q z (simpleRoot j) = simpleRoot i := by
  classical
  let x := grp Q z (simpleRoot j)
  have hpos : F8.IsNonneg x := F8.nonneg_of_length_lt Q.cs z j (noRightDescent Q F z hd hj)
  have hinv : grp Q z⁻¹ x = simpleRoot j := F8.Bridge.geometricRepresentation_inv_apply_apply Q.cs z _
  have hs : (x.support : Set Q.B) ⊆ ↑L := (Finsupp.mem_supported ℝ _).1 (phiL_supported Q (ho.1 j hj))
  have hx : x ≠ 0 := fun h => by
    have he := congrArg (fun v : Q.B →₀ ℝ => v j) hinv
    simp [h, simpleRoot] at he
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hip := (hpos i).lt_of_ne' (Finsupp.mem_support_iff.mp hi)
  have hback (l) (hl : l ∈ x.support) : F8.IsNonneg (grp Q z⁻¹ (simpleRoot l)) :=
    F8.nonneg_of_length_lt Q.cs z⁻¹ l (noLeftDescent Q L b z hz (hs hl))
  have hroot : grp Q z⁻¹ (simpleRoot i) ∈ F8.roots Q.cs :=
    F8.Bridge.geometricRepresentation_mem_roots Q.cs z⁻¹ (F8.Bridge.simpleRoot_mem_roots Q.cs i)
  have ei : grp Q z⁻¹ (simpleRoot i) = simpleRoot j := by
    apply F8.Inv.eq_simpleRoot_of_support Q.cs hroot (hback i hi)
    intro k hkj
    have hsum := coord_sum Q (grp Q z⁻¹) x k
    rw [hinv, show simpleRoot j k = 0 from Finsupp.single_eq_of_ne hkj] at hsum
    have hn (l) (hl : l ∈ x.support) : 0 ≤ x l * grp Q z⁻¹ (simpleRoot l) k := mul_nonneg (hpos l) (hback l hl k)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum.symm i hi
    exact (mul_eq_zero.mp hi0).resolve_left hip.ne'
  exact ⟨i, hs hi, grp_injective Q z⁻¹ (hinv.trans ei.symm)⟩

end SimpleSystems

section Transport

variable (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (b z : Q.G)

open Classical in
theorem simple_systems (hz : IsBlockMin Q L b z)
    (ho : IsOrth Q F L z) (hd : ¬ JDescent Q F 1 z) :
    (Finset.univ.filter (fun j => InJ Q F j)).image (fun j => grp Q z (simpleRoot j)) =
      L.image simpleRoot := by
  classical
  have hs : Function.Injective (@simpleRoot Q.B) := by
    intro i j h
    by_contra hn
    have e := congrArg (fun v : Q.B →₀ ℝ => v i) h
    simp [simpleRoot, hn] at e
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨i, hi, h⟩ := simple_image Q F L b z hz ho hd (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨i, hi, h.symm⟩
  · have hinj : Function.Injective (fun j => grp Q z (simpleRoot j)) := (grp_injective Q z).comp hs
    rw [Finset.card_image_of_injective _ hs, Finset.card_image_of_injective _ hinj]
    exact ho.2.le

theorem conj_parabolic (hz : IsBlockMin Q L b z)
    (ho : IsOrth Q F L z) (hd : ¬ JDescent Q F 1 z) :
    (parabolic Q.cs {j | InJ Q F j}).map (MulAut.conj z).toMonoidHom = parabolic Q.cs (↑L) := by
  classical
  have he := simple_systems Q F L b z hz ho hd
  have cg {i j : Q.B} (h : grp Q z (simpleRoot j) = simpleRoot i) :
      z * Q.cs.simple j * z⁻¹ = Q.cs.simple i := by
    have h1 : F8.CoxeterSystem.geometricRepresentation Q.cs z (F8.simpleRoot j) =
        F8.CoxeterSystem.geometricRepresentation Q.cs 1 (F8.simpleRoot i) := by
      rw [map_one]; exact h
    simpa using F8.conj_eq_of_root_eq Q.cs h1
  unfold parabolic
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨i, hi, h⟩ := simple_image Q F L b z hz ho hd hj
    exact ⟨i, hi, (cg h).symm⟩
  · rintro ⟨i, hi, rfl⟩
    have hm := he.symm ▸ Finset.mem_image_of_mem simpleRoot hi
    obtain ⟨j, hj, h⟩ := Finset.mem_image.mp hm
    exact ⟨Q.cs.simple j, ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩, cg h⟩

end Transport

section SignChanges

variable (Q : CoxFactor) (F : F16.Refl)

abbrev JIndex := {j : Q.B // InJ Q F j}

theorem j_colour (j : JIndex Q F) : Q.chi.colour j.1 = jcol F := by cases F <;> exact j.2

noncomputable def flip (I : Finset (JIndex Q F)) : Q.G :=
  I.noncommProd (fun j => Q.cs.simple j.1)
    (fun j _ k _ _ => Q.chi.comm _ _ ((j_colour Q F j).trans (j_colour Q F k).symm))

theorem flip_empty : flip Q F ∅ = 1 := Finset.noncommProd_empty ..

theorem flip_insert (I : Finset (JIndex Q F)) {j : JIndex Q F} (hj : j ∉ I) :
    flip Q F (insert j I) = Q.cs.simple j * flip Q F I :=
  Finset.noncommProd_insert_of_notMem I j _ _ hj

theorem flip_erase (I : Finset (JIndex Q F)) {j : JIndex Q F} (hj : j ∈ I) :
    flip Q F (I.erase j) * Q.cs.simple j = flip Q F I :=
  Finset.noncommProd_erase_mul I hj _ _

theorem flip_mem (I : Finset (JIndex Q F)) :
    flip Q F I ∈ parabolic Q.cs (↑(I.image Subtype.val)) := by
  classical
  apply Finset.noncommProd_induction _ _ _ (· ∈ parabolic Q.cs (↑(I.image Subtype.val)))
    (fun a b => Subgroup.mul_mem _) (Subgroup.one_mem _)
  intro j hj
  exact Subgroup.subset_closure ⟨j.1, Finset.mem_image_of_mem _ hj, rfl⟩

theorem flip_inv (I : Finset (JIndex Q F)) : flip Q F I = (flip Q F I)⁻¹ := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [flip_empty, inv_one]
  | @insert j I hj ih =>
    rw [flip_insert Q F I hj, mul_inv_rev, ← ih, Q.cs.inv_simple]
    apply Commute.eq
    exact Finset.noncommProd_commute _ _ _ _ (fun k _ => Q.chi.comm _ _
      ((j_colour Q F j).trans (j_colour Q F k).symm))

theorem flip_all (g : Q.G) (hg : g ∈ parabolic Q.cs {j | InJ Q F j}) :
    ∃ I : Finset (JIndex Q F), flip Q F I = g := by
  classical
  have left (j : JIndex Q F) (I : Finset (JIndex Q F)) :
      ∃ K, flip Q F K = Q.cs.simple j * flip Q F I := by
    by_cases hj : j ∈ I
    · refine ⟨I.erase j, ?_⟩
      have he := flip_insert Q F (I.erase j) (Finset.notMem_erase j I)
      rw [Finset.insert_erase hj] at he
      rw [he, ← mul_assoc, Q.cs.simple_mul_simple_self, one_mul]
    · exact ⟨insert j I, flip_insert Q F I hj⟩
  have mul' (I K : Finset (JIndex Q F)) : ∃ S, flip Q F S = flip Q F I * flip Q F K := by
    induction I using Finset.induction_on with
    | empty => exact ⟨K, by rw [flip_empty, one_mul]⟩
    | @insert j I hj ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨T, hT⟩ := left j S
      exact ⟨T, by rw [hT, hS, flip_insert Q F I hj, mul_assoc]⟩
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨{⟨j, hj⟩}, by simp [flip]⟩
  | one => exact ⟨∅, flip_empty Q F⟩
  | mul x y _ _ hx hy =>
    obtain ⟨I, rfl⟩ := hx
    obtain ⟨K, rfl⟩ := hy
    exact mul' I K
  | inv x _ hx =>
    obtain ⟨I, rfl⟩ := hx
    exact ⟨I, flip_inv Q F I⟩

theorem flip_coord (I : Finset (JIndex Q F)) (x : Q.B →₀ ℝ) (k : Q.B) :
    grp Q (flip Q F I) x k =
      if k ∈ I.image Subtype.val then grp Q (Q.cs.simple k) x k else x k := by
  classical
  split_ifs with hk
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have he := flip_erase Q F I hj
    rw [← he]
    have hm : grp Q (flip Q F (I.erase j) * Q.cs.simple j) x =
        grp Q (flip Q F (I.erase j)) (grp Q (Q.cs.simple j) x) :=
      F8.Bridge.geometricRepresentation_mul_apply Q.cs _ _ _
    rw [hm]
    apply exterior_fixed Q _ (flip_mem Q F (I.erase j))
    simp
  · exact exterior_fixed Q _ (flip_mem Q F I) _ k hk

theorem simple_coord_fixed (j : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple j) x j = x j ↔ gf Q x (simpleRoot j) = 0 := by
  have h := F8.Bridge.geometricRepresentation_simple_apply Q.cs j x
  change grp Q (Q.cs.simple j) x = x - (2 * gf Q (simpleRoot j) x) • simpleRoot j at h
  rw [h, show gf Q x (simpleRoot j) = gf Q (simpleRoot j) x from F8.Bridge.geometricForm_comm ..]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_eq_same,
    mul_one, sub_eq_self, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]

end SignChanges

section NormalForm

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b z : Q.G)

theorem mul_act (g h : Q.G) (x : Q.B →₀ ℝ) : grp Q (g * h) x = grp Q g (grp Q h x) :=
  F8.Bridge.geometricRepresentation_mul_apply Q.cs g h x

theorem inv_act (g : Q.G) (x : Q.B →₀ ℝ) : grp Q g⁻¹ (grp Q g x) = x :=
  F8.Bridge.geometricRepresentation_inv_apply_apply Q.cs g x

open Classical in
theorem normal_element (hnf : IsNF Q L u 1) (hz : IsBlockMin Q L b z)
    (ho : IsOrth Q F L z) (hd : ¬ JDescent Q F 1 z) :
    u = z * flip Q F Finset.univ * z⁻¹ := by
  classical
  obtain ⟨p, hp, hpu⟩ := (conj_parabolic Q F L b z hz ho hd) ▸ hnf.2.1
  obtain ⟨I, rfl⟩ := flip_all Q F p hp
  change z * flip Q F I * z⁻¹ = u at hpu
  suffices I = Finset.univ by rwa [← this, eq_comm]
  apply Finset.eq_univ_of_forall
  intro j
  by_contra hmiss
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights Q.cs
  let x := ω j.1
  have hfix : grp Q (flip Q F I) x = x := by
    apply (F8.CH.parabolic_le_fixSubgroup Q.cs (J := (↑(I.image Subtype.val))) (x := x) ?_) (flip_mem Q F I)
    intro k hk
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
    have hne : k'.val ≠ j.val := fun he => hmiss (Subtype.ext he ▸ hk')
    exact by simpa [hne] using hω j k'
  have hu : pLin Q u 1 (grp Q z x) = grp Q z x := by
    have hδ : dlin Q 1 (grp Q z x) = grp Q z x := by simp [dlin]
    change grp Q u (dlin Q 1 _) = _
    rw [hδ, ← hpu, mul_act, mul_act, inv_act, hfix]
  obtain ⟨i, hi, he⟩ := simple_image Q F L b z hz ho hd j.2
  have eql : z * Q.cs.simple j * z⁻¹ = Q.cs.simple i := by
    have h1 : F8.CoxeterSystem.geometricRepresentation Q.cs z (F8.simpleRoot j.val) =
        F8.CoxeterSystem.geometricRepresentation Q.cs 1 (F8.simpleRoot i) := by
      rw [map_one]; exact he
    simpa using F8.conj_eq_of_root_eq Q.cs h1
  have hi_fix := ((hnf.2.2 _).1 hu).1 i hi
  rw [← eql, mul_act, mul_act, inv_act] at hi_fix
  have hcoord := congrArg (fun v : Q.B →₀ ℝ => v j.1) (grp_injective Q z hi_fix)
  have ho' := (simple_coord_fixed Q j x).1 hcoord
  have hs : gf Q x (simpleRoot j) = gf Q (simpleRoot j) x := F8.Bridge.geometricForm_comm ..
  have hone : gf Q (simpleRoot j) x = 1 := (hω j j).trans (by simp)
  linarith

end NormalForm

section Facets

variable (Q : CoxFactor) (F : F16.Refl) (z : Q.G)

noncomputable def signedSheet (I : Finset (JIndex Q F)) : Q.G :=
  z * flip Q F I * cw Q

theorem lifted_on (I K : Finset (JIndex Q F)) (σ : Finset (AtomOf (Q.B →₀ ℝ))) :
    InSheet Q (signedSheet Q F z K) (σ.map (liftAtom Q (signedSheet Q F z I))) ↔
      ∀ A ∈ σ, ∀ a ∈ A.val, grp Q (flip Q F I) (HXRF.lam Q a) = grp Q (flip Q F K) (HXRF.lam Q a) := by
  rw [inSheet_lift_iff]
  simp only [signedSheet, mul_act, HXRF.lam, (grp_injective Q z).eq_iff]

theorem facet_of_overlap (I K : Finset (JIndex Q F)) {σ : Finset (AtomOf (Q.B →₀ ℝ))}
    (hσ : σ ∈ Omega Q F)
    (h : InSheet Q (signedSheet Q F z K) (σ.map (liftAtom Q (signedSheet Q F z I))))
    {j : JIndex Q F} (hj : j ∈ I) (hk : j ∉ K) : σ ∈ OmPiece Q F (simpleRoot j.val) := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨hσ, fun A hA a ha => ?_⟩
  have he := congrArg (fun x : Q.B →₀ ℝ => x j.val) ((lifted_on Q F z I K σ).1 h A hA a ha)
  change grp Q (flip Q F I) _ j.val = grp Q (flip Q F K) _ j.val at he
  have hI := Finset.mem_image_of_mem Subtype.val hj
  have hK : j.val ∉ K.image Subtype.val := by
    intro hh
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hh
    exact hk (Subtype.ext he ▸ hl)
  rw [flip_coord Q F I, flip_coord Q F K] at he
  simp only [hI, hK, ite_true, ite_false] at he
  exact (simple_coord_fixed Q j _).1 he

theorem overlap_erase (I : Finset (JIndex Q F)) (j : JIndex Q F) (σ : Finset (AtomOf (Q.B →₀ ℝ)))
    (hσ : σ ∈ OmPiece Q F (simpleRoot j.val)) :
    InSheet Q (signedSheet Q F z (I.erase j)) (σ.map (liftAtom Q (signedSheet Q F z I))) := by
  classical
  apply (lifted_on Q F z I (I.erase j) σ).2
  intro A hA a ha
  have h := (simple_coord_fixed Q j _).2 ((Finset.mem_filter.mp hσ).2 A hA a ha)
  ext k
  rw [flip_coord Q F I, flip_coord Q F (I.erase j)]
  by_cases hk : k = j.val
  · subst k
    split_ifs <;> first | exact h | exact h.symm | rfl
  · have he : k ∈ (I.erase j).image Subtype.val ↔ k ∈ I.image Subtype.val := by
      constructor
      · exact fun h => Finset.image_mono Subtype.val (Finset.erase_subset j I) h
      · intro h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨l, Finset.mem_erase.mpr ⟨fun hh => hk (congrArg Subtype.val hh), hl⟩, rfl⟩
    simp only [he]

end Facets

/-- Enumerate sign choices in increasing cardinality, with arbitrary ties. -/
theorem masks_ordered (α : Type) [Fintype α] :
    ∃ (k : ℕ) (mask : ℕ → Finset α), (∀ I, ∃ i < k, mask i = I) ∧
      (∀ i j, i < j → j < k → mask i ≠ mask j ∧ (mask i).card ≤ (mask j).card) := by
  classical
  let src := (Finset.univ : Finset (Finset α)).toList
  let cmp (I K : Finset α) := decide (I.card ≤ K.card)
  let l := src.mergeSort cmp
  have hp : l.Perm src := List.mergeSort_perm ..
  have hn : l.Nodup := hp.nodup_iff.mpr (Finset.nodup_toList _)
  have hs : l.Pairwise (fun a b => a.card ≤ b.card) := by
    simpa [l, cmp] using List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simpa [cmp] using (le_trans : a.card ≤ b.card → b.card ≤ c.card → a.card ≤ c.card))
      (by intro a b; simpa [cmp] using le_total a.card b.card) src
  let mask (i : ℕ) : Finset α := if h : i < l.length then l[i] else ∅
  refine ⟨l.length, mask, ?_, ?_⟩
  · intro I
    have h : I ∈ l := hp.mem_iff.mpr (by simp [src])
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, hi, by simpa [mask, hi] using he⟩
  · intro i j hij hj
    have hi : i < l.length := by omega
    simp only [mask, hi, hj, dite_true]
    exact ⟨fun he => (Nat.ne_of_lt hij) (congrArg Fin.val ((hn.get_inj_iff (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)).mp he)),
      hs.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij⟩

section SheetLabels

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G)

theorem project_lift (w : Q.G) (σ : Finset (AtomOf (Q.B →₀ ℝ))) :
    (σ.map (liftAtom Q w)).image (labelAtom Q) = σ := by
  classical
  have h (A : AtomOf (Q.B →₀ ℝ)) : labelAtom Q (liftAtom Q w A) = A := by
    rcases A with ⟨s⟩
    change AtomOf.mk ((s.map (liftRoot Q w)).image CPFVtx.root) = AtomOf.mk s
    congr 1
    ext a
    constructor
    · intro ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      exact hb
    · intro ha
      exact Finset.mem_image.mpr ⟨_, Finset.mem_map_of_mem (liftRoot Q w) ha, rfl⟩
  ext A
  constructor
  · intro hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hv
    rwa [h]
  · intro hA
    exact Finset.mem_image.mpr ⟨_, Finset.mem_map_of_mem _ hA, h A⟩

theorem mem_labels_iff (w : Q.G) (X : Finset (Finset (AtomOf (CPFVtx Q.B))))
    (hX : ∀ σ ∈ X, InSheet Q w σ) (σ : Finset (AtomOf (Q.B →₀ ℝ))) :
    σ ∈ labels Q X ↔ σ.map (liftAtom Q w) ∈ X := by
  classical
  constructor
  · intro h
    exact lift_labels Q w X hX ▸ Finset.mem_image_of_mem (Finset.map (liftAtom Q w)) h
  · intro h
    have he : (σ.map (liftAtom Q w)).image (labelAtom Q) ∈ labels Q X := Finset.mem_image_of_mem _ h
    rwa [project_lift] at he

theorem labels_succ (z : Q.G) (q : Q.B →₀ ℝ) (O : Finset (Finset (AtomOf (CPFVtx Q.B))))
    (mask : ℕ → Finset (JIndex Q F)) (k : ℕ) (hcover : ∀ I, ∃ i < k, mask i = I)
    (horder : ∀ i j, i < j → j < k → mask i ≠ mask j ∧ (mask i).card ≤ (mask j).card)
    (hregion : ∀ I, labels Q (sheet Q F u (signedSheet Q F z I)) = Omega Q F)
    (hold : ∀ I, ∀ σ ∈ Omega Q F,
      σ.map (liftAtom Q (signedSheet Q F z I)) ∈ O ↔ σ ∈ Oq Q F q)
    (i : ℕ) (hi : i < k) :
    labels Q (sheet Q F u (signedSheet Q F z (mask i)) \
      stage O (fun j => sheet Q F u (signedSheet Q F z (mask j))) i) =
      Omega Q F \ AT Q F q ((mask i).image Subtype.val) := by
  classical
  let S := fun j => sheet Q F u (signedSheet Q F z (mask j))
  let X := S i \ stage O S i
  have hs I : ∀ s ∈ sheet Q F u (signedSheet Q F z I), InSheet Q (signedSheet Q F z I) s :=
    fun _ h => (Finset.mem_filter.mp h).2
  have hx : ∀ s ∈ X, InSheet Q (signedSheet Q F z (mask i)) s :=
    fun _ h => hs _ _ (Finset.mem_sdiff.mp h).1
  ext σ
  let face := σ.map (liftAtom Q (signedSheet Q F z (mask i)))
  have hem : face ∈ S i ↔ σ ∈ Omega Q F := by
    rw [← hregion (mask i)]
    exact (mem_labels_iff Q _ _ (hs _) σ).symm
  rw [mem_labels_iff Q _ X hx, Finset.mem_sdiff, Finset.mem_sdiff]
  change (face ∈ S i ∧ face ∉ stage O S i) ↔ _
  rw [hem, and_congr_right_iff]
  intro hσ
  rw [not_congr]
  have hK := (Finset.mem_filter.mp (hem.2 hσ)).1
  rw [mem_stage, AT, Finset.mem_filter, and_iff_right hσ, hold _ σ hσ]
  apply or_congr_right
  constructor
  · rintro ⟨j, hj, hS⟩
    obtain ⟨hne, hle⟩ := horder j i hj hi
    have hnot : ¬ mask i ⊆ mask j := fun h => hne (Finset.eq_of_subset_of_card_le h hle).symm
    obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp hnot
    exact ⟨a.val, Finset.mem_image_of_mem _ ha, facet_of_overlap Q F z _ _ hσ ((hs _ _ hS)) ha hna⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l, hl, he⟩ := hcover ((mask i).erase j)
    have hlt : l < i := by
      have hcard : (mask l).card < (mask i).card := he ▸ Finset.card_erase_lt_of_mem hj
      rcases lt_trichotomy l i with h | rfl | h
      · exact h
      · omega
      · have := (horder i l h hl).2
        omega
    refine ⟨l, hlt, Finset.mem_filter.mpr ⟨hK, ?_⟩⟩
    rw [he]
    exact overlap_erase Q F z _ j σ hp

end SheetLabels

section OrthogonalBlocks

variable (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (b z : Q.G)

theorem block_coordinates (hz : IsBlockMin Q L b z) (ho : IsOrth Q F L z) (hd : ¬ JDescent Q F 1 z) :
    (∀ I, signedSheet Q F z I * b⁻¹ ∈ parabolic Q.cs ↑L) ∧
      ∀ g ∈ parabolic Q.cs ↑L, ∃ I, signedSheet Q F z I * b⁻¹ = g := by
  classical
  obtain ⟨g₀, hg₀, hz₀⟩ := hz.1
  have he := conj_parabolic Q F L b z hz ho hd
  have hcw : cw Q * cw Q = 1 := cK_squared Q .SR
  have hj : z * cw Q * b⁻¹ = g₀ := by
    rw [hz₀, mul_assoc (g₀ * b), hcw]; group
  have fact (t : Q.G) : z * t * cw Q * b⁻¹ = (z * t * z⁻¹) * g₀ := by rw [← hj]; group
  constructor
  · intro I
    have hJ : flip Q F I ∈ parabolic Q.cs {j | InJ Q F j} := by
      apply Subgroup.closure_mono (Set.image_mono ?_) (flip_mem Q F I)
      rintro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact k.2
    have hL : z * flip Q F I * z⁻¹ ∈ parabolic Q.cs ↑L := by
      rw [← he]
      exact ⟨flip Q F I, hJ, rfl⟩
    simpa only [signedSheet, fact] using Subgroup.mul_mem _ hL hg₀
  · intro g hg
    have hx : g * g₀⁻¹ ∈ parabolic Q.cs ↑L := Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hg₀)
    rw [← he] at hx
    obtain ⟨t, ht, heq⟩ := hx
    change z * t * z⁻¹ = g * g₀⁻¹ at heq
    obtain ⟨I, rfl⟩ := flip_all Q F t ht
    exact ⟨I, by rw [signedSheet, fact, heq]; group⟩

theorem restricted_inversions (ho : IsOrth Q F L z) (hd : ¬ JDescent Q F 1 z) (q : Q.B →₀ ℝ)
    (he : ∀ r, gf Q r q = ∑ k ∈ Lᶜ, grp Q z r k) :
    ∀ r, r ∈ Nq Q q ↔ r ∈ positiveRoots Q.cs ∧ ¬ IsNonneg (grp Q z r) := by
  classical
  intro r
  change (_ ∧ gf Q r q < 0) ↔ _
  rw [he, and_congr_right_iff]
  intro hr
  let x := grp Q z r
  change ∑ k ∈ Lᶜ, x k < 0 ↔ ¬ IsNonneg x
  constructor
  · exact fun h hp => (not_lt_of_ge (Finset.sum_nonneg (fun k _ => hp k))) h
  · intro h
    have hout : ∃ j, ¬ InJ Q F j ∧ r j ≠ 0 := by
      by_contra! hz
      apply h
      intro k
      rw [show x k = _ from coord_sum Q (grp Q z) r k]
      apply Finset.sum_nonneg
      intro j hj
      have hjJ : InJ Q F j := by
        by_contra hnot
        exact (Finsupp.mem_support_iff.mp hj) (hz j hnot)
      exact mul_nonneg (hr.2 j)
        (F8.nonneg_of_length_lt Q.cs z j (noRightDescent Q F z hd hjJ) k)
    obtain ⟨i, hi, hxi⟩ := exterior_image Q F L z ho hout
    have hn := (F8.root_nonneg_or_nonpos Q.cs _ (F8.Bridge.geometricRepresentation_mem_roots Q.cs z hr.1)).1.resolve_left h
    exact Finset.sum_neg' (fun k _ => hn k) ⟨i, Finset.mem_compl.mpr hi, (hn i).lt_of_ne hxi⟩

end OrthogonalBlocks

section EarlierSheets

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)

/-- Blocks preceding a lift are detected by elements fixing its label vectors. -/
theorem old_by_stabilizer (ht : IsBlockOrder Q L tb)
    {I : Finset (JIndex Q F)} (hpar : signedSheet Q F z I * b⁻¹ ∈ parabolic Q.cs ↑L)
    (σ : Finset (AtomOf (Q.B →₀ ℝ))) (hs : σ.map (liftAtom Q (signedSheet Q F z I)) ∈
      sheet Q F u (signedSheet Q F z I)) :
    σ.map (liftAtom Q (signedSheet Q F z I)) ∈ Oblk Q F u 1 L tb b ↔
      ∃ t : Q.G, tb (z * flip Q F I * t * cw Q) < tb b ∧
        ∀ A ∈ σ, ∀ a ∈ A.val, grp Q t (HXRF.lam Q a) = HXRF.lam Q a := by
  classical
  let w := signedSheet Q F z I
  let f := σ.map (liftAtom Q w)
  have hfix (v : Q.G) : InSheet Q v f ↔ ∀ A ∈ σ, ∀ a ∈ A.val,
      grp Q ((v * (cw Q)⁻¹)⁻¹ * (z * flip Q F I)) (HXRF.lam Q a) = HXRF.lam Q a := by
    rw [inSheet_lift_iff]
    have e : w * (cw Q)⁻¹ = z * flip Q F I := by simp [w, signedSheet]
    simp only [frame_fix_iff, e]
  have hU : f ∈ Ublk Q F u 1 L b := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hs).1, w * b⁻¹, hpar, by simpa using (Finset.mem_filter.mp hs).2⟩
  have left (g v : Q.G) (hg : g ∈ parabolic Q.cs ↑L) : tb (g * v) = tb v := by
    apply Eq.symm
    exact (ht.1 v (g * v)).2 (by simpa using hg)
  constructor
  · intro hold
    obtain ⟨_, hb⟩ := Finset.mem_filter.mp hold
    obtain ⟨_, y, hy, g, hg, hf⟩ := Finset.mem_filter.mp hb
    let t := ((g * y) * (cw Q)⁻¹)⁻¹ * (z * flip Q F I)
    refine ⟨t⁻¹, ?_, ?_⟩
    · have he : z * flip Q F I * t⁻¹ * cw Q = g * y := by dsimp [t]; group
      rwa [he, left g y hg]
    · intro A hA a ha
      have hh := (hfix (g * y)).1 hf A hA a ha
      change grp Q t (HXRF.lam Q a) = HXRF.lam Q a at hh
      exact (congrArg (grp Q t⁻¹) hh).symm.trans (inv_act Q t _)
  · rintro ⟨t, ht', hfixT⟩
    let v := z * flip Q F I * t * cw Q
    refine Finset.mem_filter.mpr ⟨hU, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, v, ht',
      1, Subgroup.one_mem _, ?_⟩⟩
    rw [one_mul, hfix]
    have he : (v * (cw Q)⁻¹)⁻¹ * (z * flip Q F I) = t⁻¹ := by dsimp [v]; group
    rw [he]
    intro A hA a ha
    exact (congrArg (grp Q t⁻¹) (hfixT A hA a ha)).symm.trans (inv_act Q t _)

theorem old_by_base_stabilizer (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (ho : IsOrth Q F L z) (hd : ¬ JDescent Q F 1 z) (I : Finset (JIndex Q F))
    (σ : Finset (AtomOf (Q.B →₀ ℝ))) (hs : σ.map (liftAtom Q (signedSheet Q F z I)) ∈
      sheet Q F u (signedSheet Q F z I)) :
    σ.map (liftAtom Q (signedSheet Q F z I)) ∈ Oblk Q F u 1 L tb b ↔
      ∃ t : Q.G, tb (z * t * cw Q) < tb b ∧
        ∀ A ∈ σ, ∀ a ∈ A.val, grp Q t (HXRF.lam Q a) = HXRF.lam Q a := by
  classical
  have hpar := (block_coordinates Q F L b z hz ho hd).1
  rw [old_by_stabilizer Q F u L tb b z ht (hpar I) σ hs]
  have h0 := hpar ∅
  simp only [signedSheet, flip_empty, mul_one] at h0
  have hprod := Subgroup.mul_mem _ (hpar I) (Subgroup.inv_mem _ h0)
  have he : signedSheet Q F z I * b⁻¹ * (z * cw Q * b⁻¹)⁻¹ = z * flip Q F I * z⁻¹ := by
    unfold signedSheet
    group
  rw [he] at hprod
  have htb (t : Q.G) : tb (z * t * cw Q) = tb (z * flip Q F I * t * cw Q) :=
    (ht.1 _ _).2 (by convert hprod using 1; group)
  simp only [← htb]

end EarlierSheets

section OrbitProjection

variable {V W : Type} [LinearOrder V] [LinearOrder W]

theorem project_atom (C : Finset (Finset V)) (D : Finset (Finset W)) (g : V → V)
    (h : W → W) (f : V → W) (hg : ∀ x, f (g x) = h (f x)) (hC : IsComplex C)
    (A : Finset V) (hA : A ∈ atoms C g) (hD : A.image f ∈ D) : A.image f ∈ atoms D h := by
  classical
  obtain ⟨hAC, hne, hfix, hmin⟩ := Finset.mem_filter.mp hA
  have hga : Set.InjOn g (↑A) := Finset.card_image_iff.mp (congrArg Finset.card hfix)
  apply Finset.mem_filter.mpr
  refine ⟨hD, hne.image f, ?_, ?_⟩
  · calc
      _ = (A.image g).image f := by simp only [Finset.image_image, Function.comp_def, hg]
      _ = _ := by rw [hfix]
  · intro s _ hs hsne hst
    let R := A.filter (fun a => f a ∈ s)
    have hRA : R ⊆ A := Finset.filter_subset ..
    have hRne : R.Nonempty := by
      obtain ⟨b, hb⟩ := hsne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hs hb)
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩⟩
    have hRfix : R.image g = R := by
      apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_iff.mpr (hga.mono hRA)).ge
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨hfix ▸ Finset.mem_image_of_mem _ (hRA ha), ?_⟩
      rw [hg]
      exact hst ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).2
    have he := hmin R (hC.2 A hAC R hRA) hRA hRne hRfix
    apply Finset.Subset.antisymm hs
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (show a ∈ R by rwa [he])).2

end OrbitProjection

section RootProjection

variable (Q : CoxFactor) (F : F16.Refl)

noncomputable def labelAction : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) :=
  match F with
  | .S => Sphi Q.chi
  | .SR => fun a => Sphi Q.chi (Rphi Q.chi a)

@[reducible] noncomputable def rootOrder : LinearOrder (Q.B →₀ ℝ) :=
  let o : LinearOrder (Q.B →₀ ℝ) := IsWellOrder.linearOrder WellOrderingRel
  let d : DecidableEq (Q.B →₀ ℝ) := inferInstance
  { o with
    toDecidableEq := d
    compare_eq_compareOfLessAndEq := fun a b => by
      have he : o.toDecidableEq = d := Subsingleton.elim _ _
      exact he ▸ o.compare_eq_compareOfLessAndEq a b }

noncomputable def rootOrbit : Finset (Finset (AtomOf (Q.B →₀ ℝ))) :=
  let _ : LinearOrder (Q.B →₀ ℝ) := rootOrder Q
  orbitC (gammaC Q.chi) (labelAction Q F)

theorem root_pieceT (u : Q.G) (v : CPFVtx Q.B) :
    (pieceT Q (some F) u 1 v).root = labelAction Q F v.root := by
  cases F <;> simp [pieceT, FxO, Fx, dact, act, Sx, SRx, Rx, labelAction]

theorem cpf_labels (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) :
    s.image CPFVtx.root ∈ gammaC Q.chi := by
  classical
  obtain ⟨⟨T, w⟩, hp, rfl⟩ := Finset.mem_image.mp hs
  convert (Finset.mem_product.mp hp).1 using 1
  simp [Finset.image_image, Function.comp_def]

theorem project_face (u : Q.G) {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ piece Q (some F) u 1) :
    σ.image (labelAtom Q) ∈ rootOrbit Q F ∧
      (σ.image (labelAtom Q)).card = σ.card := by
  classical
  let _ : LinearOrder (Q.B →₀ ℝ) := rootOrder Q
  obtain ⟨hσ, hU⟩ := Finset.mem_filter.mp hs
  have hface : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := hU
  have hatoms {A} (hA : A ∈ σ) : A.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hσ hA)
    have hv : a = A.val := congrArg AtomOf.val he
    exact hv ▸ ha
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      apply Finset.mem_map.mpr
      have h := hatoms hA
      exact ⟨_, project_atom _ _ _ _ CPFVtx.root (root_pieceT Q F u)
        (cpf_isComplex Q.cs Q.chi) A.val h (cpf_labels Q A.val (Finset.mem_filter.mp h).1), rfl⟩
    · have he : (σ.image (labelAtom Q)).biUnion AtomOf.val = (σ.biUnion AtomOf.val).image CPFVtx.root := by
        ext a
        simp [labelAtom]
        grind
      rw [he]
      exact cpf_labels Q _ hface
  · apply Finset.card_image_iff.mpr
    intro A hA B hB he
    have he' : A.val.image CPFVtx.root = B.val.image CPFVtx.root := congrArg AtomOf.val he
    have hu {A} (hA : A ∈ σ) {v} (hv : v ∈ A.val) : v ∈ σ.biUnion AtomOf.val :=
      Finset.mem_biUnion.mpr ⟨A, hA, hv⟩
    have sub {A B} (hA : A ∈ σ) (hB : B ∈ σ) (heq : A.val.image CPFVtx.root = B.val.image CPFVtx.root) :
        A.val ⊆ B.val := by
      intro v hv
      have hm := Finset.mem_image_of_mem CPFVtx.root hv
      rw [heq] at hm
      obtain ⟨v', hv', hroot⟩ := Finset.mem_image.mp hm
      exact (cpf_root_injOn Q.cs Q.chi _ hface v' (hu hB hv') v (hu hA hv) hroot) ▸ hv'
    cases A; cases B
    exact congrArg AtomOf.mk (Finset.Subset.antisymm (sub hA hB he') (sub hB hA he'.symm))

theorem member_dim_le_root_orbit (u : Q.G) :
    dim (piece Q (some F) u 1) ≤ dim (rootOrbit Q F) := by
  unfold dim
  have h : (piece Q (some F) u 1).sup Finset.card ≤
      (rootOrbit Q F).sup Finset.card := by
    apply Finset.sup_le
    intro σ hσ
    obtain ⟨hf, he⟩ := project_face Q F u hσ
    rw [← he]
    exact Finset.le_sup (f := Finset.card) hf
  omega

end RootProjection

section InversionReflections

variable (Q : CoxFactor)

theorem inversion_reflection_shortens (z w : Q.G) (i : Q.B) (hp : IsNonneg (grp Q w (simpleRoot i)))
    (hn : ¬ IsNonneg (grp Q z (grp Q w (simpleRoot i)))) :
    Q.cs.length (z * (w * Q.cs.simple i * w⁻¹)) < Q.cs.length z := by
  classical
  induction z using WellFounded.induction (measure Q.cs.length).wf generalizing w i with
  | h z ih =>
    have hne : z ≠ 1 := by rintro rfl; exact hn (by simpa [grp] using hp)
    obtain ⟨j, hj⟩ := Q.cs.exists_rightDescent_of_ne_one hne
    let s := Q.cs.simple j
    let r := grp Q w (simpleRoot i)
    by_cases he : r = simpleRoot j
    · have hw : F8.CoxeterSystem.geometricRepresentation Q.cs w (F8.simpleRoot i) =
          F8.CoxeterSystem.geometricRepresentation Q.cs 1 (F8.simpleRoot j) := by
        rw [map_one]; exact he
      have hc : w * Q.cs.simple i * w⁻¹ = s := by simpa [s] using F8.conj_eq_of_root_eq Q.cs hw
      rw [hc]
      exact hj
    · have hr : r ∈ F8.positiveRoots Q.cs := ⟨⟨w, i, rfl⟩, hp⟩
      have ht : F8.TitsFacts Q.cs := ⟨F8.nonneg_of_length_lt Q.cs, F8.nonpos_of_length_gt Q.cs,
        F8.root_nonneg_or_nonpos Q.cs⟩
      have hp' : IsNonneg (grp Q (s * w) (simpleRoot i)) := by
        rw [mul_act]
        exact (F8.Inv.simple_apply_mem_positiveRoots Q.cs ht j hr he).1.2
      have hs : s * s = 1 := Q.cs.simple_mul_simple_self j
      have hinv : s⁻¹ = s := Q.cs.inv_simple j
      have hl : Q.cs.length ((z * s) * ((s * w) * Q.cs.simple i * (s * w)⁻¹)) < Q.cs.length (z * s) := by
        apply ih (z * s) hj (s * w) i hp'
        rw [← mul_act, mul_assoc z s (s * w), ← mul_assoc s s w, hs, one_mul, mul_act]
        exact hn
      let v := z * (w * Q.cs.simple i * w⁻¹)
      have hev : (z * s) * ((s * w) * Q.cs.simple i * (s * w)⁻¹) = v * s := by
        dsimp [v]; rw [mul_inv_rev, hinv]
        simp only [mul_assoc, show ∀ a : Q.G, s * (s * a) = a by intro a; rw [← mul_assoc, hs, one_mul]]
      rw [hev] at hl
      have hsub := Q.cs.length_mul_le (v * s) s
      rw [mul_assoc, hs, mul_one, show Q.cs.length s = 1 from Q.cs.length_simple j] at hsub
      change Q.cs.length (z * s) < Q.cs.length z at hj
      change Q.cs.length v < Q.cs.length z
      omega

theorem root_witness_earlier (F : F16.Refl) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (Q.B →₀ ℝ))}
    (h : ∃ r ∈ positiveRoots Q.cs, ¬ IsNonneg (grp Q z r) ∧ σ ∈ OmPiece Q F r) :
    ∃ t : Q.G, tb (z * t * cw Q) < tb b ∧
      ∀ A ∈ σ, ∀ a ∈ A.val, grp Q t (HXRF.lam Q a) = HXRF.lam Q a := by
  classical
  obtain ⟨r, ⟨⟨w, i, rfl⟩, hp⟩, hneg, hpiece⟩ := h
  let t := w * Q.cs.simple i * w⁻¹
  have hcw : cw Q * cw Q = 1 := cK_squared Q .SR
  refine ⟨t, ht.2 _ _ ?_, ?_⟩
  · rw [← hz.2]
    apply lt_of_le_of_lt _ (inversion_reflection_shortens Q z w i hp hneg)
    apply Nat.sInf_le
    exact ⟨1, Subgroup.one_mem _, by rw [one_mul, mul_assoc (z * t), hcw, mul_one]⟩
  · intro A hA a ha
    have hperp := (Finset.mem_filter.mp hpiece).2 A hA a ha
    have hz' : gf Q (grp Q w (simpleRoot i)) (HXRF.lam Q a) = 0 :=
      (F8.Bridge.geometricForm_comm ..).trans hperp
    have hact := F8.geometricRepresentation_conj_apply Q.cs w i (HXRF.lam Q a)
    change grp Q t (HXRF.lam Q a) = HXRF.lam Q a -
      (2 * gf Q (grp Q w (simpleRoot i)) (HXRF.lam Q a)) • grp Q w (simpleRoot i) at hact
    rwa [hz', mul_zero, zero_smul, sub_zero] at hact

end InversionReflections

section Stabilizers

variable (Q : CoxFactor)

/-- A point in the span of the given vectors with their common stabilizer. -/
theorem joint_fixer (S : Set (Q.B →₀ ℝ)) :
    ∃ y : Q.B →₀ ℝ, ∀ g : Q.G, grp Q g y = y ↔ ∀ x ∈ S, grp Q g x = x := by
  classical
  let V := Submodule.span ℝ S
  let G := {g : Q.G // ∃ x ∈ S, grp Q g x ≠ x}
  let p (g : G) : Submodule ℝ V := LinearMap.ker (((grp Q g.1) - LinearMap.id).comp V.subtype)
  have hp (g : G) : p g ≠ ⊤ := by
    obtain ⟨x, hx, hn⟩ := g.2
    let v : V := ⟨x, Submodule.subset_span hx⟩
    intro he
    have hv : v ∈ p g := he ▸ Submodule.mem_top
    exact hn (sub_eq_zero.mp (show grp Q g.1 x - x = 0 from hv))
  obtain ⟨y, hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (ι := G) (K := ℝ) (M := V) p hp
  refine ⟨y, fun g => ⟨?_, ?_⟩⟩
  · intro hg x hx
    by_contra h
    exact hy ⟨g, x, hx, h⟩ (show grp Q g y - y = 0 from sub_eq_zero.mpr hg)
  · intro h
    have hle : V ≤ LinearMap.ker (grp Q g - LinearMap.id) :=
      Submodule.span_le.mpr (fun x hx => sub_eq_zero.mpr (h x hx))
    exact sub_eq_zero.mp (show grp Q g y - y = 0 from hle y.2)

theorem dominant_fixer (y : Q.B →₀ ℝ) :
    ∃ (v : Q.G) (x : Q.B →₀ ℝ) (P : Finset Q.B), grp Q v x = y ∧
      (∀ t : Q.G, grp Q t x = x ↔ t ∈ parabolic Q.cs ↑P) ∧
      (∀ j ∈ P, IsNonneg (grp Q v (simpleRoot j))) := by
  classical
  let _ : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber Q.cs y
  let x := grp Q w y
  let P : Finset Q.B := Finset.univ.filter (fun j => gf Q (simpleRoot j) x = 0)
  have hP : (↑P : Set Q.B) = F8.wallIndices Q.M x := by ext; simp [P, F8.wallIndices, gf, simpleRoot, F8.simpleRoot, F16.CoxeterMatrix.geometricForm, F8.CoxeterMatrix.geometricForm]
  have hfix (t : Q.G) : grp Q t x = x ↔ t ∈ parabolic Q.cs ↑P := by
    rw [hP]; exact F8.fix_iff_mem_parabolic Q.cs hw t
  let B := Finset.univ.filter (fun v : Q.G => grp Q v x = y)
  have hB : w⁻¹ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_act Q w y⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image B Q.cs.length ⟨_, hB⟩
  have hvx : grp Q v x = y := (Finset.mem_filter.mp hv).2
  refine ⟨v, x, P, hvx, hfix, ?_⟩
  intro j hj
  have hs : grp Q (Q.cs.simple j) x = x := (hfix _).2 (Subgroup.subset_closure ⟨j, hj, rfl⟩)
  have mem : v * Q.cs.simple j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_act, hs, hvx]⟩
  exact F8.nonneg_of_length_lt Q.cs _ j (lt_of_le_of_ne (hmin _ mem) (Q.cs.length_mul_simple_ne v j).symm)

theorem nonneg_image_of_support (v : Q.G) (P : Finset Q.B) (hv : ∀ j ∈ P, IsNonneg (grp Q v (simpleRoot j)))
    {r : Q.B →₀ ℝ} (hr : IsNonneg r) (hs : r.support ⊆ P) : IsNonneg (grp Q v r) := by
  intro k
  rw [coord_sum Q]
  exact Finset.sum_nonneg fun j hj => mul_nonneg (hr j) (hv j (hs hj) k)

theorem root_reflection_fixes_iff (w : Q.G) (j : Q.B) (a : Q.B →₀ ℝ) :
    grp Q (w * Q.cs.simple j * w⁻¹) a = a ↔ gf Q a (grp Q w (simpleRoot j)) = 0 := by
  have h := F8.geometricRepresentation_conj_apply Q.cs w j a
  change grp Q (w * Q.cs.simple j * w⁻¹) a = a - (2 * gf Q (grp Q w (simpleRoot j)) a) • grp Q w (simpleRoot j) at h
  rw [h, show gf Q a (grp Q w (simpleRoot j)) = gf Q (grp Q w (simpleRoot j)) a from F8.Bridge.geometricForm_comm ..]
  have hne : grp Q w (simpleRoot j) ≠ 0 := fun he => by
    have he' := grp_injective Q w (he.trans (map_zero _).symm)
    simp [simpleRoot] at he'
  simp [hne]

theorem dominant_face (L : Finset Q.B) :
    ∃ e : Q.B →₀ ℝ, (∀ x : Q.B →₀ ℝ, gf Q x e = ∑ k ∈ Lᶜ, x k) ∧
      ∀ g : Q.G, grp Q g e = e ↔ g ∈ parabolic Q.cs (↑L) := by
  classical
  obtain ⟨ω, hw⟩ := F8.exists_isFundamentalWeights Q.cs
  unfold F8.IsFundamentalWeights at hw
  let e := ∑ k ∈ Lᶜ, ω k
  have hc (x : Q.B →₀ ℝ) (i : Q.B) : gf Q x (ω i) = x i := by
    change F8.CoxeterMatrix.geometricForm Q.M x (ω i) = x i
    rw [F8.CH.form_eq_sum]
    by_cases hi : i ∈ x.support
    · simp [hw, hi]
    · simp [hw, hi, Finsupp.notMem_support_iff.mp hi]
  have hf (x : Q.B →₀ ℝ) : gf Q x e = ∑ k ∈ Lᶜ, x k := by simp [e, map_sum, hc]
  have hs (j : Q.B) : gf Q (simpleRoot j) e = if j ∈ L then 0 else 1 := by
    rw [hf]
    by_cases hj : j ∈ L <;> simp [simpleRoot, Finsupp.single_apply, hj]
  have he : e ∈ F8.closedChamber Q.M := by
    intro j
    change 0 ≤ gf Q (simpleRoot j) e
    rw [hs]; split <;> norm_num
  have hL : F8.wallIndices Q.M e = ↑L := by
    ext j
    change gf Q (simpleRoot j) e = 0 ↔ j ∈ L
    rw [hs]; split <;> simp_all only [one_ne_zero]
  exact ⟨e, hf, fun g => by rw [← hL]; exact F8.fix_iff_mem_parabolic Q.cs he g⟩

end Stabilizers

section BlockOrder

variable (Q : CoxFactor) (L : Finset Q.B) (tb : Q.G → ℕ)

theorem frameMin (a : Q.G) :
    ∃ g ∈ parabolic Q.cs ↑L, Q.cs.length (g * a) = kap Q L (a * cw Q) := by
  have hc : cw Q * cw Q = 1 := cK_squared Q .SR
  have h : ({n | ∃ g ∈ parabolic Q.cs (↑L), Q.cs.length (g * (a * cw Q) * cw Q) = n} : Set ℕ).Nonempty :=
    ⟨_, 1, Subgroup.one_mem _, rfl⟩
  obtain ⟨g, hg, hlen⟩ := Nat.sInf_mem h
  exact ⟨g, hg, by unfold kap; simpa only [mul_assoc, hc, mul_one] using hlen⟩

theorem frameMin_le (a g : Q.G) (hg : g ∈ parabolic Q.cs (↑L)) :
    kap Q L (a * cw Q) ≤ Q.cs.length (g * a) := by
  have hc : cw Q * cw Q = 1 := cK_squared Q .SR
  exact Nat.sInf_le ⟨g, hg, by simp only [mul_assoc, hc, mul_one]⟩

theorem reflection_monotone (ht : IsBlockOrder Q L tb) (a v : Q.G) (j : Q.B)
    (hr : IsNonneg (grp Q v (simpleRoot j))) (ha : IsNonneg (grp Q a (grp Q v (simpleRoot j)))) :
    tb (a * cw Q) ≤ tb (a * (v * Q.cs.simple j * v⁻¹) * cw Q) := by
  classical
  let r := grp Q v (simpleRoot j)
  let s := v * Q.cs.simple j * v⁻¹
  change tb (a * cw Q) ≤ tb (a * s * cw Q)
  by_cases h : ∀ k ∉ L, grp Q a r k = 0
  · obtain ⟨e, he, hf⟩ := dominant_face Q L
    have hv : gf Q e (grp Q (a * v) (simpleRoot j)) = 0 := by
      rw [show gf Q e (grp Q (a * v) (simpleRoot j)) = gf Q (grp Q (a * v) (simpleRoot j)) e
          from F8.Bridge.geometricForm_comm .., he, mul_act]
      exact Finset.sum_eq_zero fun k hk => h k (Finset.mem_compl.mp hk)
    have hm := (hf _).1 ((root_reflection_fixes_iff Q (a * v) j e).2 hv)
    apply le_of_eq ((ht.1 _ _).2 ?_)
    convert hm using 1
    dsimp [s]
    group
  · push Not at h
    obtain ⟨k, hk, hne⟩ := h
    obtain ⟨g, hg, hlen⟩ := frameMin Q L (a * s)
    have hneg : ¬ IsNonneg (grp Q (g * (a * s)) r) := by
      intro hn
      have hk' := hn k
      have hs : grp Q s r = -r := by
        dsimp [s,r]
        rw [mul_act, mul_act, inv_act]
        change grp Q v (F8.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple j) (F8.simpleRoot j)) = _
        rw [F8.Bridge.geometricRepresentation_simple_simpleRoot, map_neg]
        rfl
      rw [mul_act, exterior_fixed Q L hg _ _ hk, mul_act, hs, map_neg, Finsupp.neg_apply] at hk'
      exact hne (le_antisymm (by linarith) (ha k))
    have hh := inversion_reflection_shortens Q (g * (a * s)) v j hr hneg
    have eq : g * (a * s) * s = g * a := by
      dsimp [s]
      calc
        _ = g * a * v * (Q.cs.simple j * Q.cs.simple j) * v⁻¹ := by group
        _ = _ := by rw [Q.cs.simple_mul_simple_self]; group
    change Q.cs.length (g * (a * s) * s) < _ at hh
    rw [eq, hlen] at hh
    exact le_of_lt (ht.2 _ _ ((frameMin_le Q L a g hg).trans_lt hh))

end BlockOrder

section OldPart

variable (Q : CoxFactor) (L : Finset Q.B) (tb : Q.G → ℕ)

theorem no_earlier_of_positive (ht : IsBlockOrder Q L tb) (S : Set (Q.B →₀ ℝ)) (z : Q.G)
    (hp : ∀ r ∈ positiveRoots Q.cs, (∀ a ∈ S, gf Q a r = 0) → IsNonneg (grp Q z r))
    {t : Q.G} (htfix : ∀ a ∈ S, grp Q t a = a) :
    tb (z * cw Q) ≤ tb (z * t * cw Q) := by
  classical
  obtain ⟨y, hy⟩ := joint_fixer Q S
  obtain ⟨v, x, P, hvx, hfix, hv⟩ := dominant_fixer Q y
  have conjfix (g : Q.G) : grp Q (v * g * v⁻¹) y = y ↔ g ∈ parabolic Q.cs ↑P := by
    rw [← hvx, mul_act, mul_act, inv_act, (grp_injective Q v).eq_iff, hfix]
  have mono' (g : Q.G) (hg : g ∈ parabolic Q.cs ↑P) :
      tb (z * cw Q) ≤ tb (z * (v * g * v⁻¹) * cw Q) := by
    induction g using WellFounded.induction (measure Q.cs.length).wf with
    | h g ih =>
      by_cases hg₁ : g = 1
      · simp [hg₁]
      obtain ⟨j, hj⟩ := Q.cs.exists_rightDescent_of_ne_one hg₁
      have hneg := F8.nonpos_of_length_gt Q.cs g j hj
      have hjP : j ∈ P := by
        by_contra hnot
        have he := exterior_fixed Q P hg (simpleRoot j) j hnot
        have hh : grp Q g (simpleRoot j) j ≤ 0 := hneg j
        rw [he] at hh
        norm_num [simpleRoot] at hh
      let s := Q.cs.simple j
      let k := g * s
      have hsP : s ∈ parabolic Q.cs (↑P) := Subgroup.subset_closure ⟨j, hjP, rfl⟩
      have hkP : k ∈ parabolic Q.cs ↑P := Subgroup.mul_mem _ hg hsP
      have hk_root : IsNonneg (grp Q k (simpleRoot j)) := by
        apply F8.nonneg_of_length_lt Q.cs k j
        change Q.cs.length (g * s) < Q.cs.length (g * s * s)
        rwa [mul_assoc, show s * s = 1 from Q.cs.simple_mul_simple_self j, mul_one]
      have hsupp : (grp Q k (simpleRoot j)).support ⊆ P := by
        intro i hi
        by_contra hn
        have he := exterior_fixed Q P hkP (simpleRoot j) i hn
        exact (Finsupp.mem_support_iff.mp hi) (he.trans (Finsupp.single_eq_of_ne (fun e => hn (e ▸ hjP))))
      let r := grp Q (v * k) (simpleRoot j)
      have hr : r ∈ positiveRoots Q.cs := by
        refine ⟨⟨v * k, j, rfl⟩, ?_⟩
        dsimp only [r]
        rw [mul_act]
        exact nonneg_image_of_support Q v P hv hk_root hsupp
      have hxP : k * s * k⁻¹ ∈ parabolic Q.cs ↑P :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hkP hsP) (Subgroup.inv_mem _ hkP)
      have hconj : v * (k * s * k⁻¹) * v⁻¹ = (v * k) * s * (v * k)⁻¹ := by group
      have hf := (hy _).1 ((conjfix _).2 hxP)
      have hperp (a) (ha : a ∈ S) : gf Q a r = 0 := by
        apply (root_reflection_fixes_iff Q (v * k) j a).1
        rw [← hconj]
        exact hf a ha
      let a := z * (v * k * v⁻¹)
      have he : a * v = z * (v * k) := by dsimp [a]; group
      have hpos : IsNonneg (grp Q a (grp Q v (simpleRoot j))) := by
        rw [← mul_act, he, mul_act]
        exact hp r hr hperp
      have hstep := reflection_monotone Q L tb ht a v j (hv j hjP) hpos
      apply (ih k hj hkP).trans
      have eq : a * (v * s * v⁻¹) = z * (v * g * v⁻¹) := by
        dsimp [a,k]
        calc
          _ = z * (v * (g * (s * s)) * v⁻¹) := by group
          _ = _ := by rw [show s * s = 1 from Q.cs.simple_mul_simple_self j, mul_one]
      exact eq ▸ hstep
  let g := v⁻¹ * t * v
  have he : v * g * v⁻¹ = t := by dsimp [g]; group
  have hg := (conjfix g).1 (he ▸ (hy t).2 htfix)
  simpa only [he] using mono' g hg

theorem old_stabilizer_iff (ht : IsBlockOrder Q L tb) (F : F16.Refl) (b z : Q.G)
    (hz : IsBlockMin Q L b z) (σ : Finset (AtomOf (Q.B →₀ ℝ))) (hσ : σ ∈ Omega Q F) :
    (∃ t : Q.G, tb (z * t * cw Q) < tb b ∧
      ∀ A ∈ σ, ∀ a ∈ A.val, grp Q t (HXRF.lam Q a) = HXRF.lam Q a) ↔
        ∃ r ∈ positiveRoots Q.cs, ¬ IsNonneg (grp Q z r) ∧ σ ∈ OmPiece Q F r := by
  classical
  refine ⟨?_, root_witness_earlier Q F L tb b z ht hz⟩
  rintro ⟨t, ht', hfix⟩
  by_contra hnone
  let S : Set (Q.B →₀ ℝ) := {x | ∃ A ∈ σ, ∃ a ∈ A.val, x = HXRF.lam Q a}
  have hp (r) (hr : r ∈ positiveRoots Q.cs) (h : ∀ a ∈ S, gf Q a r = 0) : IsNonneg (grp Q z r) := by
    by_contra hneg
    exact hnone ⟨r, hr, hneg, Finset.mem_filter.mpr ⟨hσ, fun A hA a ha => h _ ⟨A,hA,a,ha,rfl⟩⟩⟩
  have hle := no_earlier_of_positive Q L tb ht S z hp (t := t) (by
    rintro _ ⟨A, hA, a, ha, rfl⟩
    exact hfix A hA a ha)
  have he : tb b = tb (z * cw Q) := by
    apply (ht.1 _ _).2
    obtain ⟨g, hg, he⟩ := hz.1
    rw [he, mul_assoc (g * b), show cw Q * cw Q = 1 from cK_squared Q .SR, mul_one]
    simpa using hg
  exact (not_lt_of_ge (he ▸ hle)) ht'

end OldPart

section OrthogonalConclusion

variable (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (b z : Q.G)

theorem coreAt_of_orthant (hc : CPT_All) (u : Q.G) (tb : Q.G → ℕ)
    (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hcore : IsCoreBlock Q F u 1 L b z)
    (hne : z ≠ 1) (ho : IsOrth Q F L z)
    (hdim : dim (piece Q (some F) u 1) ≤ (mJ Q F : ℤ) - 1)
    (hacyc : ∀ n : ℤ, 0 ≤ n → n < dim (piece Q (some F) u 1) → Subsingleton (homology (Omega Q F) n))
    (hregion : ∀ I, labels Q (sheet Q F u (signedSheet Q F z I)) = Omega Q F) :
    CoreAt Q F u 1 L tb b := by
  classical
  by_cases hm : 2 ≤ mJ Q F
  · obtain ⟨q, hq, hneg, hform⟩ := restricted_point Q F L z ho hne hcore.2
    have hn := restricted_inversions Q F L z ho hcore.2 q hform
    obtain ⟨k, mask, hcover, horder⟩ := masks_ordered (JIndex Q F)
    obtain ⟨hpar, he⟩ := block_coordinates Q F L b z hz ho hcore.2
    let w i := signedSheet Q F z (mask i) * b⁻¹
    have hw (i) : w i * b = signedSheet Q F z (mask i) := by simp [w]
    apply coreAt_of_labeled_chambers Q F u L tb b hc z ht hz hne hdim q ⟨hm, hq, hneg⟩ hacyc w k
      (fun i _ => hpar _)
    · intro g hg
      obtain ⟨I, hI⟩ := he g hg
      obtain ⟨i, hi, hi'⟩ := hcover I
      exact ⟨i, hi, by simpa only [w, hi'] using hI⟩
    · intro i hi
      refine ⟨(mask i).image Subtype.val, ?_, ?_⟩
      · intro j hj
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hj
        exact l.2
      · simp only [newSheet, hw]
        apply labels_succ Q F u z q _ mask k hcover horder hregion _ i hi
        intro I σ hσ
        have hs : σ.map (liftAtom Q (signedSheet Q F z I)) ∈ sheet Q F u (signedSheet Q F z I) :=
          (mem_labels_iff Q _ _ (fun _ h => (Finset.mem_filter.mp h).2) σ).1 (hregion I ▸ hσ)
        rw [old_by_base_stabilizer Q F u L tb b z ht hz ho hcore.2 I σ hs, old_stabilizer_iff Q L tb ht F b z hz σ hσ, Oq, Finset.mem_filter, and_iff_right hσ]
        simp only [hn]
        grind
  · apply coreAt_of_lower Q F u L tb b z ht hz hne
    intro n hn hd
    omega

end OrthogonalConclusion

section RootCoordinates

variable (Q : CoxFactor)

abbrev colour9 : F9.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩

noncomputable def edgeWeight (i j : Q.B) := 2 * F9.cosMatrix Q.M i j

theorem edge_nonneg (i j : Q.B) : 0 ≤ edgeWeight Q i j :=
  mul_nonneg (by norm_num) (F9.Plane.cosMatrix_nonneg Q.cs i j)

theorem edge_same {i j : Q.B} (h : Q.chi.colour i = Q.chi.colour j) : edgeWeight Q i j = 0 := by
  simp [edgeWeight, F9.Plane.cosMatrix_eq_zero_of_colour_eq (colour9 Q) h]

theorem edge_symm (i j : Q.B) : edgeWeight Q i j = edgeWeight Q j i := by
  exact congrArg (2 * ·) (congrFun (congrFun (F9.Plane.cosMatrix_isSymm (M := Q.M)) j) i)

theorem prod_coordinate_form (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod c) x i =
      if Q.chi.colour i = c then x i - 2 * gf Q (simpleRoot i) x else x i := by
  classical
  change F9.CoxeterSystem.geometricRepresentation Q.cs ((colour9 Q).prod c) x i = _
  rw [F9.Bic.prod_apply', Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, F9.simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  change x i - (if Q.chi.colour i = c then 2 * gf Q (simpleRoot i) x else 0) = _
  split_ifs <;> ring

theorem simple_form_expand (i : Q.B) (x : Q.B →₀ ℝ) :
    2 * gf Q (simpleRoot i) x = 2 * x i - ∑ j, edgeWeight Q i j * x j := by
  classical
  have hex (y : Q.B →₀ ℝ) : (∑ j : Q.B, y j • simpleRoot j) = y := by
    ext k
    simp [Finsupp.finsetSum_apply, simpleRoot, Finsupp.single_apply, mul_ite]
  conv_lhs => rw [← hex x]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  have h (j : Q.B) : 2 * (x j * gf Q (simpleRoot i) (simpleRoot j)) =
      (if j = i then 2 * x i else 0) - edgeWeight Q i j * x j := by
    by_cases hij : i = j
    · subst j
      have hd : gf Q (simpleRoot i) (simpleRoot i) = 1 := F8.Bridge.geometricForm_simpleRoot_self ..
      simp [hd, edge_same Q (i := i) rfl]
    · have hoff : gf Q (simpleRoot i) (simpleRoot j) = -F9.cosMatrix Q.M i j :=
        F9.Plane.form_simpleRoot_of_ne hij
      simp only [hoff, ite_eq_right (Ne.symm hij), zero_sub, edgeWeight]
      ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

theorem prod_coordinate (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod c) x i = if Q.chi.colour i = c then
      -x i + ∑ j, edgeWeight Q i j * x j else x i := by
  rw [prod_coordinate_form, simple_form_expand]
  split_ifs <;> ring

noncomputable def tau (c : Bool) (x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => if Q.chi.colour i = c then
    -x i + ∑ j, edgeWeight Q i j * max (x j) 0 else x i

theorem tau_apply (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    tau Q c x i = if Q.chi.colour i = c then
      -x i + ∑ j, edgeWeight Q i j * max (x j) 0 else x i := rfl

theorem tau_invol (c : Bool) : Function.Involutive (tau Q c) := by
  intro x
  ext i
  by_cases hi : Q.chi.colour i = c
  · rw [tau_apply, ite_eq_left hi, tau_apply, ite_eq_left hi]
    have h (j : Q.B) : edgeWeight Q i j * max (tau Q c x j) 0 = edgeWeight Q i j * max (x j) 0 := by
      by_cases hj : Q.chi.colour j = c
      · simp [edge_same Q (hi.trans hj.symm)]
      · rw [tau_apply, ite_eq_right hj]
    simp_rw [h]
    ring
  · simp [tau_apply, hi]

theorem tau_pos (c : Bool) (x : Q.B →₀ ℝ) (hx : IsNonneg x) :
    tau Q c x = grp Q (Q.chi.prod c) x := by
  ext i
  simp [tau_apply, prod_coordinate, max_eq_left (hx _)]

theorem tau_neg_simple (c : Bool) (i : Q.B) :
    tau Q c (-simpleRoot i) = if Q.chi.colour i = c then simpleRoot i else -simpleRoot i := by
  ext j
  have hz (k : Q.B) : max ((-simpleRoot i : Q.B →₀ ℝ) k) 0 = 0 := by
    apply max_eq_right
    simp [simpleRoot, Finsupp.single_apply, apply_ite]
    split_ifs <;> norm_num
  rw [tau_apply]
  simp only [Finsupp.neg_apply] at hz
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, Finsupp.neg_apply, neg_neg]
  by_cases hij : i = j
  · subst j
    split_ifs <;> rfl
  · split_ifs <;> simp [simpleRoot, Finsupp.single_apply, hij, Ne.symm hij]

theorem tau_simple_same (c : Bool) (i : Q.B) (hi : Q.chi.colour i = c) :
    tau Q c (simpleRoot i) = -simpleRoot i := by
  have h := tau_invol Q c (-simpleRoot i)
  rwa [tau_neg_simple, ite_eq_left hi] at h

theorem prod_positive (c : Bool) (x : Q.B →₀ ℝ) (hx : x ∈ positiveRoots Q.cs)
    (hns : ¬∃ i, Q.chi.colour i = c ∧ x = simpleRoot i) :
    grp Q (Q.chi.prod c) x ∈ positiveRoots Q.cs := by
  classical
  have hr := F8.Bridge.geometricRepresentation_mem_roots Q.cs (Q.chi.prod c) hx.1
  refine ⟨hr, ?_⟩
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hr).1 with hp | hn
  · exact hp
  exfalso
  have ho (j : Q.B) (hj : Q.chi.colour j ≠ c) : x j = 0 := by
    have h := hn j
    change grp Q (Q.chi.prod c) x j ≤ 0 at h
    rw [prod_coordinate, ite_eq_right hj] at h
    exact le_antisymm h (hx.2 j)
  have hnz : ∃ i : Q.B, x i ≠ 0 := by
    by_contra! h
    exact F8.Bridge.root_ne_zero Q.cs hx.1 (Finsupp.ext fun i => h i)
  obtain ⟨i,hi⟩ := hnz
  have hc : Q.chi.colour i = c := by_contra fun h => hi (ho i h)
  have hs : ∑ j, edgeWeight Q i j * x j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : Q.chi.colour j = c
    · simp [edge_same Q (hc.trans hj.symm)]
    · simp [ho j hj]
  have hsi : grp Q (Q.cs.simple i) x i = -x i := by
    have he := F8.Bridge.geometricRepresentation_simple_apply Q.cs i x
    change grp Q (Q.cs.simple i) x = x - (2 * gf Q (simpleRoot i) x) • simpleRoot i at he
    rw [he, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, simple_form_expand, hs]
    simp [simpleRoot]
    <;> ring
  have hrs := F8.Bridge.geometricRepresentation_mem_roots Q.cs (Q.cs.simple i) hx.1
  have hn' := (F8.root_nonneg_or_nonpos Q.cs _ hrs).1.resolve_left (by
    intro h
    have hh := h i
    change 0 ≤ grp Q (Q.cs.simple i) x i at hh
    rw [hsi] at hh
    exact hi (le_antisymm (by linarith) (hx.2 i)))
  apply hns
  refine ⟨i,hc,F8.Inv.eq_simpleRoot_of_support Q.cs hx.1 hx.2 i ?_⟩
  intro j hj
  have h := hn' j
  rw [F8.Inv.simple_apply_apply_of_ne Q.cs i x hj] at h
  exact le_antisymm h (hx.2 j)

theorem tau_ap (c : Bool) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : tau Q c x ∈ aPos Q.cs := by
  rw [mem_aPos] at hx ⊢
  rcases hx with hp | ⟨i,rfl⟩
  · by_cases h : ∃ i, Q.chi.colour i = c ∧ x = simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := h
      exact Or.inr ⟨i,tau_simple_same Q c i hi⟩
    · rw [tau_pos Q c x hp.2]
      exact Or.inl (prod_positive Q c x hp h)
  · rw [tau_neg_simple]
    split_ifs
    · left
      exact ⟨⟨1,i,by simp [F16.CoxeterSystem.geometricRepresentation]⟩, fun j => by
        simp [simpleRoot, Finsupp.single_apply, apply_ite]⟩
    · exact Or.inr ⟨_,rfl⟩

theorem rphi_tau {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    Rphi Q.chi x = tau Q true (tau Q false x) := by
  classical
  unfold Rphi
  split_ifs with hw hb
  · obtain ⟨i,hi,rfl⟩ := hw
    simp [tau_simple_same Q false i hi, tau_neg_simple, hi]
  · obtain ⟨i,hi,rfl⟩ := hb
    simp [tau_neg_simple, hi]
  · change grp Q (Q.chi.prod true * Q.chi.prod false) x = _
    rw [mul_act]
    rcases (mem_aPos Q.cs x).1 hx with hp | ⟨i,rfl⟩
    · rw [tau_pos Q false x hp.2, tau_pos Q true _ (prod_positive Q false x hp hw).2]
    · have hi : Q.chi.colour i = false := by
        cases he : Q.chi.colour i with
        | false => rfl
        | true => exact (hb ⟨i,he,rfl⟩).elim
      have hp : IsNonneg (simpleRoot i : Q.B →₀ ℝ) := fun j => by
        simp [simpleRoot, Finsupp.single_apply, apply_ite]
      have hrep : grp Q (Q.chi.prod false) (simpleRoot i) = -simpleRoot i :=
        (tau_pos Q false _ hp).symm.trans (tau_simple_same Q false i hi)
      simp [tau_neg_simple, hi, tau_pos Q true _ hp, hrep]

theorem sphi_tau {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : Sphi Q.chi x = tau Q true x := by
  classical
  unfold Sphi
  split_ifs with hw hb
  · obtain ⟨i,hi,rfl⟩ := hw
    simp [tau_neg_simple, hi]
  · obtain ⟨i,hi,h | h⟩ := hb
    · subst x
      exact (tau_simple_same Q true i hi).symm
    · subst x
      simp [tau_neg_simple, hi]
  · rcases (mem_aPos Q.cs x).1 hx with hp | ⟨i,rfl⟩
    · exact (tau_pos Q true x hp.2).symm
    · cases he : Q.chi.colour i
      · exact (hw ⟨i,he,rfl⟩).elim
      · exact (hb ⟨i,he,Or.inr rfl⟩).elim

theorem action_tau (F : F16.Refl) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    labelAction Q F x = tau Q (!(jcol F)) x := by
  cases F with
  | S => exact sphi_tau Q hx
  | SR =>
    change Sphi Q.chi (Rphi Q.chi x) = tau Q false x
    rw [rphi_tau Q hx, sphi_tau Q (tau_ap Q true (tau_ap Q false hx)), tau_invol]

noncomputable def signedDot (c : Bool) (x y : Q.B →₀ ℝ) :=
  ∑ i, if Q.chi.colour i = c then x i * y i else -(x i * y i)

theorem signedDot_comm (c : Bool) (x y : Q.B →₀ ℝ) : signedDot Q c x y = signedDot Q c y x := by
  simp only [signedDot, mul_comm]

def compatibleSign (c : Bool) (x y : Q.B →₀ ℝ) : Prop :=
  signedDot Q c x (tau Q c y) ≤ 0 ∧ signedDot Q c y (tau Q c x) ≤ 0

theorem sign_swap (c : Bool) (x y : Q.B →₀ ℝ) : compatibleSign Q c x y ↔ compatibleSign Q c y x :=
  and_comm

theorem sign_tau (c : Bool) (x y : Q.B →₀ ℝ) :
    compatibleSign Q c (tau Q c x) (tau Q c y) ↔ compatibleSign Q c x y := by
  unfold compatibleSign
  rw [tau_invol, tau_invol, signedDot_comm Q c (tau Q c x), signedDot_comm Q c (tau Q c y), and_comm]

theorem signedDot_simple (c : Bool) (i : Q.B) (y : Q.B →₀ ℝ) :
    signedDot Q c (simpleRoot i) y = if Q.chi.colour i = c then y i else -y i := by
  unfold signedDot
  rw [Finset.sum_eq_single i]
  · simp [simpleRoot]
  · intro j _ hj
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hj]
  · simp

theorem signedDot_neg (c : Bool) (x y : Q.B →₀ ℝ) :
    signedDot Q c (-x) y = -signedDot Q c x y := by
  simp only [signedDot, Finsupp.neg_apply, neg_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem sign_negative (c : Bool) (i : Q.B) (y : Q.B →₀ ℝ) :
    compatibleSign Q c (-simpleRoot i) y ↔ y i ≤ 0 := by
  unfold compatibleSign
  rw [signedDot_neg, signedDot_simple, signedDot_comm Q c y, tau_neg_simple]
  by_cases hi : Q.chi.colour i = c
  · simp only [ite_eq_left hi, signedDot_simple, tau_apply]
    have h : 0 ≤ ∑ j, edgeWeight Q i j * max (y j) 0 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (edge_nonneg Q i j) (le_max_right _ _))
    constructor
    · exact And.right
    · intro hy
      exact ⟨by linarith,hy⟩
  · simp [hi, signedDot_neg, signedDot_simple, tau_apply]

noncomputable def directedWeight (c : Bool) (i j : Q.B) :=
  if Q.chi.colour i = c then edgeWeight Q i j else 0

theorem directed_transpose (c : Bool) (i j : Q.B) :
    directedWeight Q c i j = directedWeight Q (!c) j i := by
  by_cases he : Q.chi.colour i = Q.chi.colour j
  · simp [directedWeight, edge_same Q he, edge_same Q he.symm]
  · have hc : Q.chi.colour i = c ↔ Q.chi.colour j = !c := by
      cases h : Q.chi.colour i <;> cases h' : Q.chi.colour j <;> cases c <;> simp_all
    simp only [directedWeight, hc, edge_symm Q i j]

theorem dot_expand (c : Bool) (x y : Q.B →₀ ℝ) :
    signedDot Q c x (tau Q c y) =
      -(∑ i, x i * y i) + ∑ i, ∑ j, x i * directedWeight Q c i j * max (y j) 0 := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Q.chi.colour i = c
  · simp only [tau_apply, ite_eq_left hi, directedWeight, mul_add, Finset.mul_sum, mul_neg, mul_assoc]
  · simp [tau_apply, hi, directedWeight]

theorem dot_transpose (c : Bool) (x y : Q.B →₀ ℝ) (hx : IsNonneg x) (hy : IsNonneg y) :
    signedDot Q c x (tau Q c y) = signedDot Q (!c) y (tau Q (!c) x) := by
  rw [dot_expand, dot_expand, Finset.sum_comm (f := fun i j => y i * directedWeight Q (!c) i j * max (x j) 0)]
  simp_rw [max_eq_left (hx _), max_eq_left (hy _)]
  congr 1
  · simp only [mul_comm]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [directed_transpose Q c i j]
    ring

theorem sign_colour (c : Bool) {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    compatibleSign Q c x y ↔ compatibleSign Q (!c) x y := by
  rcases (mem_aPos Q.cs x).1 hx with hp | ⟨i,rfl⟩
  · rcases (mem_aPos Q.cs y).1 hy with hq | ⟨j,rfl⟩
    · unfold compatibleSign
      rw [dot_transpose Q c x y hp.2 hq.2, dot_transpose Q c y x hq.2 hp.2, and_comm]
    · rw [sign_swap Q c, sign_swap Q (!c), sign_negative, sign_negative]
  · rw [sign_negative, sign_negative]

theorem sign_under_tau (c : Bool) {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    compatibleSign Q true (tau Q c x) (tau Q c y) ↔ compatibleSign Q true x y := by
  cases c with
  | true => exact sign_tau Q true x y
  | false =>
    rw [sign_colour Q true (tau_ap Q false hx) (tau_ap Q false hy), sign_colour Q true hx hy]
    exact sign_tau Q false x y

theorem rotate_ap {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : Rphi Q.chi x ∈ aPos Q.cs :=
  rphi_tau Q hx ▸ tau_ap Q true (tau_ap Q false hx)

theorem sign_rotate {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    compatibleSign Q true (Rphi Q.chi x) (Rphi Q.chi y) ↔ compatibleSign Q true x y := by
  rw [rphi_tau Q hx, rphi_tau Q hy, sign_under_tau Q true (tau_ap Q false hx) (tau_ap Q false hy),
    sign_under_tau Q false hx hy]

theorem rotate_facts (k : ℕ) {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    (Rphi Q.chi)^[k] x ∈ aPos Q.cs ∧ (Rphi Q.chi)^[k] y ∈ aPos Q.cs ∧
      (compatibleSign Q true ((Rphi Q.chi)^[k] x) ((Rphi Q.chi)^[k] y) ↔ compatibleSign Q true x y) := by
  induction k with
  | zero => exact ⟨hx,hy,Iff.rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨rotate_ap Q ih.1,rotate_ap Q ih.2.1,(sign_rotate Q ih.1 ih.2.1).trans ih.2.2⟩

theorem sign_of_compat {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs)
    (h : Compat Q.chi x y) : compatibleSign Q true x y := by
  obtain ⟨k,i,hxk,hyk⟩ := h
  apply (rotate_facts Q k hx hy).2.2.mp
  rw [hxk, sign_negative, hyk]

section FaceIndependence

variable {ι : Type} [Fintype ι]

structure RootFamily (x : ι → Q.B →₀ ℝ) : Prop where
  ap : ∀ a, x a ∈ aPos Q.cs
  inj : Function.Injective x
  sign : ∀ a b, a ≠ b → compatibleSign Q true (x a) (x b)

theorem RootFamily.flipped {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (c : Bool) :
    RootFamily Q (fun a => tau Q c (x a)) :=
  ⟨fun a => tau_ap Q c (h.ap a), (tau_invol Q c).injective.comp h.inj,
    fun a b hab => (sign_under_tau Q c (h.ap a) (h.ap b)).2 (h.sign a b hab)⟩

theorem RootFamily.rotated {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) :
    RootFamily Q (fun a => Rphi Q.chi (x a)) := by
  have he : (fun a => Rphi Q.chi (x a)) = fun a => tau Q true (tau Q false (x a)) :=
    funext fun a => rphi_tau Q (h.ap a)
  rw [he]
  exact (h.flipped Q false).flipped Q true

theorem RootFamily.coord_sign {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (i : Q.B) :
    (∀ a, 0 ≤ x a i) ∨ (∀ a, x a i ≤ 0) := by
  classical
  by_cases hp : ∀ a, 0 ≤ x a i
  · exact Or.inl hp
  · push_neg at hp
    obtain ⟨a, ha⟩ := hp
    rcases (mem_aPos Q.cs _).1 (h.ap a) with hr | ⟨j,hj⟩
    · exact ((not_lt_of_ge (hr.2 i)) ha).elim
    have hji : j = i := by
      by_contra hh
      simp [hj, simpleRoot, Finsupp.single_apply, hh] at ha
    subst j
    refine Or.inr (fun b => ?_)
    by_cases hab : a = b
    · subst b
      exact ha.le
    · have hs := h.sign a b hab
      rwa [hj, sign_negative] at hs

theorem RootFamily.max_sum_zero {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (v : ι → ℝ)
    (i : Q.B) (hn : ∑ a, v a * x a i = 0) : ∑ a, v a * max (x a i) 0 = 0 := by
  rcases h.coord_sign Q i with hp | hm
  · simpa only [max_eq_left (hp _)] using hn
  · simp [max_eq_right (hm _)]

theorem tau_sum (x : ι → Q.B →₀ ℝ) (v : ι → ℝ) (c : Bool) (i : Q.B) (hi : Q.chi.colour i = c) :
    ∑ a, v a * tau Q c (x a) i =
      -(∑ a, v a * x a i) + ∑ j, edgeWeight Q i j * ∑ a, v a * max (x a j) 0 := by
  simp only [tau_apply, ite_eq_left hi, mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem RootFamily.null_flipped {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (v : ι → ℝ)
    (hn : ∀ i, ∑ a, v a * x a i = 0) (c : Bool) (i : Q.B) :
    ∑ a, v a * tau Q c (x a) i = 0 := by
  by_cases hi : Q.chi.colour i = c
  · rw [tau_sum Q x v c i hi]
    simp [hn, h.max_sum_zero Q v _ (hn _)]
  · simpa only [tau_apply, ite_eq_right hi] using hn i

theorem RootFamily.null_iterate {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (v : ι → ℝ)
    (hn : ∀ i, ∑ a, v a * x a i = 0) (k : ℕ) :
    RootFamily Q (fun a => (Rphi Q.chi)^[k] (x a)) ∧
      ∀ i, ∑ a, v a * ((Rphi Q.chi)^[k] (x a)) i = 0 := by
  induction k with
  | zero => exact ⟨h,hn⟩
  | succ k ih =>
    let u := fun a => (Rphi Q.chi)^[k] (x a)
    have hu : RootFamily Q u := ih.1
    refine ⟨?_,?_⟩
    · simpa only [Function.iterate_succ_apply'] using hu.rotated Q
    · intro i
      have he := (hu.flipped Q false).null_flipped Q v (hu.null_flipped Q v ih.2 false) true i
      simp only [Function.iterate_succ_apply']
      change ∑ a, v a * (Rphi Q.chi (u a)) i = 0
      simpa only [rphi_tau Q (hu.ap _)] using he

theorem ap_ne_zero {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : x ≠ 0 := by
  rcases (mem_aPos Q.cs x).1 hx with hp | ⟨i,rfl⟩
  · exact F8.Bridge.root_ne_zero Q.cs hp.1
  · exact neg_ne_zero.mpr (F8.Bridge.simpleRoot_ne_zero i)

theorem face_null {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x)
    (hc : ∀ a b, a ≠ b → Compat Q.chi (x a) (x b)) (v : ι → ℝ)
    (hn : ∀ i, ∑ a, v a * x a i = 0) (a : ι) : v a = 0 := by
  classical
  by_cases hb : ∃ b : ι, a ≠ b
  · obtain ⟨b,hb⟩ := hb
    obtain ⟨k,i,hk,_⟩ := hc a b hb
    let u := fun b => (Rphi Q.chi)^[k] (x b)
    obtain ⟨hu,hnk⟩ := h.null_iterate Q v hn k
    change RootFamily Q u at hu
    change u a = -simpleRoot i at hk
    have h0 := hnk i
    change ∑ b, v b * u b i = 0 at h0
    rw [Finset.sum_eq_single a] at h0
    · simpa [hk, simpleRoot] using h0
    · intro b _ hba
      have hs := hu.sign a b (Ne.symm hba)
      rw [hk, sign_negative] at hs
      rcases (mem_aPos Q.cs _).1 (hu.ap b) with hp | ⟨j,hj⟩
      · rw [le_antisymm hs (hp.2 i), mul_zero]
      · have hji : j ≠ i := by
          rintro rfl
          exact hba (hu.inj (hj.trans hk.symm))
        simp [hj, simpleRoot, Finsupp.single_apply, hji]
    · simp
  · push_neg at hb
    by_contra hv
    apply ap_ne_zero Q (h.ap a)
    ext i
    have h0 := hn i
    rw [Finset.sum_eq_single a] at h0
    · exact (mul_eq_zero.mp h0).resolve_left hv
    · intro b _ hba
      exact (hba (hb b).symm).elim
    · simp

end FaceIndependence

theorem orbit_face_card (F : F16.Refl) (σ : Finset (AtomOf (Q.B →₀ ℝ)))
    (hσ : σ ∈ rootOrbit Q F) : σ.card ≤ mJ Q F := by
  classical
  let _ : LinearOrder (Q.B →₀ ℝ) := rootOrder Q
  let T := σ.biUnion AtomOf.val
  let D := labelAction Q F
  let c := !(jcol F)
  have hsf := F16.OrbitApi.mem_orbitC_iff.mp hσ
  have hT : T ∈ gammaC Q.chi := hsf.2
  have hparts : T ⊆ aPos Q.cs ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Compat Q.chi a b := by
    simpa only [gammaC, Finset.mem_filter, Finset.mem_powerset] using hT
  have hat (A : ↥σ) : A.val.val ∈ atoms (gammaC Q.chi) D := by
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp (hsf.1 A.prop)
    exact (congrArg AtomOf.val he : a = A.val.val) ▸ ha
  let ι := (A : ↥σ) × ↥A.val.val
  let x : ι → Q.B →₀ ℝ := fun t => t.2.val
  have hin (t : ι) : x t ∈ T := Finset.mem_biUnion.mpr ⟨t.1.val,t.1.prop,t.2.prop⟩
  have hx (t : ι) : x t ∈ aPos Q.cs := hparts.1 (hin t)
  have hxi : Function.Injective x := by
    rintro ⟨A,a⟩ ⟨B,b⟩ hab
    change a.val = b.val at hab
    have hAB := F16.OrbitApi.atom_eq_of_mem (gammaC_isComplex Q.cs Q.chi) (hat A) (hat B) a.prop (hab ▸ b.prop)
    have hAB' : A = B := Subtype.ext (by cases A; cases B; congr; exact congrArg AtomOf.mk hAB)
    subst B
    exact congrArg (Sigma.mk A) (Subtype.ext hab)
  have hc (a b : ι) (h : a ≠ b) : Compat Q.chi (x a) (x b) :=
    hparts.2 _ (hin a) _ (hin b) (fun he => h (hxi he))
  have hfamily : RootFamily Q x := ⟨hx,hxi,fun a b h => sign_of_compat Q (hx a) (hx b) (hc a b h)⟩
  let col : ↥σ → EJ Q F := fun A j => ∑ a : ↥A.val.val, a.val j.val
  have hcol : LinearIndependent ℝ col := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg A
    let v : ι → ℝ := fun t => g t.1
    have hJ (j : Q.B) (hj : InJ Q F j) : ∑ t, v t * x t j = 0 := by
      have hh := congrFun hg (⟨j,hj⟩ : JIndex Q F)
      rw [Fintype.sum_sigma]
      simpa [v, x, col, Finset.sum_apply, Finset.mul_sum] using hh
    have closed (A : ↥σ) (a : ↥A.val.val) : tau Q c a.val ∈ A.val.val := by
      have he := (F16.OrbitApi.mem_atoms_iff.mp (hat A)).2.2.1
      have h := F16.OrbitApi.mem_of_image_eq he a.prop
      exact action_tau Q F (hx ⟨A,a⟩) ▸ h
    let e (A : ↥σ) : ↥A.val.val ≃ ↥A.val.val := {
      toFun := fun a => ⟨_,closed A a⟩
      invFun := fun a => ⟨_,closed A a⟩
      left_inv := fun a => Subtype.ext (tau_invol Q c a.val)
      right_inv := fun a => Subtype.ext (tau_invol Q c a.val) }
    have hperm (i : Q.B) : ∑ t, v t * tau Q c (x t) i = ∑ t, v t * x t i := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro A _
      exact (e A).sum_comp (fun a => g A * a.val i)
    have hjiff (j : Q.B) : InJ Q F j ↔ Q.chi.colour j = jcol F := by cases F <;> rfl
    have hn (i : Q.B) : ∑ t, v t * x t i = 0 := by
      by_cases hi : InJ Q F i
      · exact hJ i hi
      · have hi' : Q.chi.colour i = c := by
          rw [hjiff] at hi
          exact (show ∀ {a b : Bool}, a ≠ b → a = !b by decide) hi
        have hcross (j : Q.B) : edgeWeight Q i j * (∑ t, v t * max (x t j) 0) = 0 := by
          by_cases hj : InJ Q F j
          · rw [hfamily.max_sum_zero Q v j (hJ j hj), mul_zero]
          · have he : Q.chi.colour i = Q.chi.colour j :=
              F9.Plane.bool_eq_of_ne_of_ne (mt (hjiff i).mpr hi) (mt (hjiff j).mpr hj)
            simp [edge_same Q he]
        have he := hperm i
        rw [tau_sum Q x v c i hi', Finset.sum_eq_zero (fun j _ => hcross j)] at he
        linarith
    obtain ⟨a,ha⟩ := (F16.OrbitApi.mem_atoms_iff.mp (hat A)).2.1
    exact face_null Q hfamily hc v hn ⟨A,⟨a,ha⟩⟩
  have hbound := hcol.fintype_card_le_finrank
  simpa [EJ, Module.finrank_pi, Fintype.card_subtype, mJ] using hbound

theorem root_orbit_dim (F : F16.Refl) : dim (rootOrbit Q F) ≤ (mJ Q F : ℤ) - 1 := by
  have h : (rootOrbit Q F).sup Finset.card ≤ mJ Q F := Finset.sup_le (orbit_face_card Q F)
  unfold dim
  omega

end RootCoordinates

section OrthantFan

variable (Q : CoxFactor)

def OnIndices (P : Finset Q.B) (x : Q.B →₀ ℝ) : Prop := ∀ i ∉ P, x i = 0

noncomputable def partProduct (P : Finset Q.B) (c : Bool) : Q.G :=
  (P.filter (fun i => Q.chi.colour i = c)).noncommProd Q.cs.simple
    (fun i hi j hj _ => Q.chi.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))

theorem part_coord (P : Finset Q.B) (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (partProduct Q P c) x i =
      if i ∈ P ∧ Q.chi.colour i = c then x i - 2 * gf Q (simpleRoot i) x else x i := by
  classical
  let s := P.filter (fun i => Q.chi.colour i = c)
  have he : grp Q (partProduct Q P c) x = x - ∑ j ∈ s, (2 * gf Q (simpleRoot j) x) • simpleRoot j :=
    F9.Bic.noncommProd_apply Q.cs (colour9 Q) c x s (fun j hj => (Finset.mem_filter.mp hj).2) _
  rw [he, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', s, Finset.mem_filter]
  split_ifs <;> ring

noncomputable def partTau (P : Finset Q.B) (c : Bool) (x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ P then tau Q c x i else x i

theorem partTau_apply (P : Finset Q.B) (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    partTau Q P c x i = if i ∈ P then tau Q c x i else x i := rfl

theorem partTau_on (P : Finset Q.B) (c : Bool) {x : Q.B →₀ ℝ} (hx : OnIndices Q P x) :
    OnIndices Q P (partTau Q P c x) := by
  intro i hi
  simpa [partTau_apply, hi] using hx i hi

theorem partTau_invol (P : Finset Q.B) (c : Bool) : Function.Involutive (partTau Q P c) := by
  intro x
  ext i
  by_cases hi : i ∈ P
  · by_cases hcol : Q.chi.colour i = c
    · have h (j : Q.B) : edgeWeight Q i j * max (partTau Q P c x j) 0 = edgeWeight Q i j * max (x j) 0 := by
        by_cases hj : Q.chi.colour j = c
        · simp [edge_same Q (hcol.trans hj.symm)]
        · simp [partTau_apply, tau_apply, hj]
      rw [partTau_apply, ite_eq_left hi, tau_apply, ite_eq_left hcol]
      simp_rw [h]
      simp [partTau_apply, tau_apply, hi, hcol]
    · simp [partTau_apply, tau_apply, hi, hcol]
  · simp [partTau_apply, hi]

theorem partTau_pos (P : Finset Q.B) (c : Bool) {x : Q.B →₀ ℝ} (hx : IsNonneg x) :
    partTau Q P c x = grp Q (partProduct Q P c) x := by
  ext i
  by_cases hi : i ∈ P
  · simp [partTau_apply, hi, tau_pos Q c x hx, prod_coordinate_form, part_coord]
  · simp [partTau_apply, hi, part_coord]

theorem partTau_neg (P : Finset Q.B) (c : Bool) (i : Q.B) :
    partTau Q P c (-simpleRoot i) =
      if i ∈ P ∧ Q.chi.colour i = c then simpleRoot i else -simpleRoot i := by
  ext j
  by_cases hij : i = j
  · subst j
    simp only [partTau_apply, tau_neg_simple]
    split_ifs <;> simp_all
  · simp only [partTau_apply, tau_neg_simple]
    split_ifs <;> simp [simpleRoot, hij]

theorem partTau_ap (P : Finset Q.B) (c : Bool) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    partTau Q P c x ∈ aPos Q.cs := by
  rw [mem_aPos] at hx ⊢
  rcases hx with hp | ⟨i,rfl⟩
  · rw [partTau_pos Q P c hp.2]
    have hr := F8.Bridge.geometricRepresentation_mem_roots Q.cs (partProduct Q P c) hp.1
    rcases (F8.root_nonneg_or_nonpos Q.cs _ hr).1 with h | h
    · exact Or.inl ⟨hr,h⟩
    have ho (j : Q.B) (hj : ¬(j ∈ P ∧ Q.chi.colour j = c)) : x j = 0 := by
      have h0 := h j
      change grp Q (partProduct Q P c) x j ≤ 0 at h0
      rw [part_coord, ite_eq_right hj] at h0
      exact le_antisymm h0 (hp.2 j)
    have hex : ∃ i, x i ≠ 0 := by
      by_contra! hh
      exact F8.Bridge.root_ne_zero Q.cs hp.1 (Finsupp.ext fun i => hh i)
    obtain ⟨i,hi⟩ := hex
    have hc : i ∈ P ∧ Q.chi.colour i = c := by_contra fun hh => hi (ho i hh)
    have hnp : ¬IsNonneg (grp Q (Q.chi.prod c) x) := by
      intro hn
      have he := hn i
      rw [prod_coordinate] at he
      have hzero (j : Q.B) : edgeWeight Q i j * x j = 0 := by
        by_cases hj : j ∈ P ∧ Q.chi.colour j = c
        · simp [edge_same Q (hc.2.trans hj.2.symm)]
        · simp [ho j hj]
      simp [hc.2,hzero] at he
      exact hi (le_antisymm he (hp.2 i))
    have hs : ∃ j, Q.chi.colour j = c ∧ x = simpleRoot j :=
      by_contra fun hh => hnp (prod_positive Q c x hp hh).2
    obtain ⟨j,hj,rfl⟩ := hs
    have hji : j = i := by
      by_contra hij
      simp [simpleRoot, hij] at hi
    subst j
    right
    refine ⟨i,?_⟩
    rw [← partTau_pos Q P c hp.2]
    have h := partTau_invol Q P c (-simpleRoot i)
    rwa [partTau_neg, ite_eq_left hc] at h
  · rw [partTau_neg]
    split_ifs
    · exact Or.inl ⟨⟨1,i,by simp [F16.CoxeterSystem.geometricRepresentation]⟩, fun j => by
        simp [simpleRoot, Finsupp.single_apply, apply_ite]⟩
    · exact Or.inr ⟨_,rfl⟩

theorem part_dot (P : Finset Q.B) (c : Bool) {x : Q.B →₀ ℝ} (hx : OnIndices Q P x) (y : Q.B →₀ ℝ) :
    signedDot Q c x (partTau Q P c y) = signedDot Q c x (tau Q c y) := by
  unfold signedDot
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ P
  · simp [partTau_apply, hi]
  · simp [partTau_apply, hi, hx i hi]

theorem part_sign (P : Finset Q.B) (c : Bool) {x y : Q.B →₀ ℝ} (hx : OnIndices Q P x)
    (hy : OnIndices Q P y) (hxa : x ∈ aPos Q.cs) (hya : y ∈ aPos Q.cs) :
    compatibleSign Q true (partTau Q P c x) (partTau Q P c y) ↔ compatibleSign Q true x y := by
  have col {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
      compatibleSign Q true x y ↔ compatibleSign Q c x y := by
    cases c with
    | false => exact sign_colour Q true hx hy
    | true => rfl
  rw [col (partTau_ap Q P c hxa) (partTau_ap Q P c hya), col hxa hya]
  unfold compatibleSign
  rw [← part_dot Q P c (partTau_on Q P c hx), ← part_dot Q P c (partTau_on Q P c hy),
    partTau_invol, partTau_invol, signedDot_comm Q c (partTau Q P c x),
    signedDot_comm Q c (partTau Q P c y), part_dot Q P c hy, part_dot Q P c hx, and_comm]

theorem colour_induction (P : Finset Q.B) (E : (Q.B →₀ ℝ) → Prop)
    (hzero : E 0) (hneg : ∀ y, OnIndices Q P y → ¬IsNonneg y → E y)
    (hflip : ∀ c y, OnIndices Q P y → E (partTau Q P c y) → E y) :
    ∀ y, OnIndices Q P y → E y := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  intro x hx
  by_contra he
  let Bad := fun y => OnIndices Q P y ∧ ¬E y
  have hp {y} (h : Bad y) : IsNonneg y := by_contra fun hh => h.2 (hneg y h.1 hh)
  have hs {y} (h : Bad y) (c : Bool) : Bad (grp Q (partProduct Q P c) y) := by
    rw [← partTau_pos Q P c (hp h)]
    exact ⟨partTau_on Q P c h.1, fun hh => h.2 (hflip c y h.1 hh)⟩
  let S := Finset.univ.filter fun t : Q.G => Bad (grp Q t x)
  have memS (t : Q.G) : t ∈ S ↔ Bad (grp Q t x) := by simp [S]
  have one : grp Q 1 x = x := by simp [grp]
  have h1 : (1 : Q.G) ∈ S := (memS 1).2 (by rw [one]; exact ⟨hx,he⟩)
  let y := ∑ t ∈ S, grp Q t x
  have hy (c : Bool) : grp Q (partProduct Q P c) y = y := by
    let w := partProduct Q P c
    have hi : Function.Injective (fun t : Q.G => w * t) := mul_right_injective w
    have hsub : S.image (fun t => w * t) ⊆ S := by
      intro t ht
      obtain ⟨s,hh,rfl⟩ := Finset.mem_image.mp ht
      apply (memS _).mpr
      rw [mul_act]
      exact hs ((memS s).mp hh) c
    have heq : S.image (fun t => w * t) = S := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hi])
    change grp Q w (∑ t ∈ S, grp Q t x) = ∑ t ∈ S, grp Q t x
    rw [map_sum]
    simp_rw [← mul_act]
    calc
      _ = ∑ t ∈ S.image (fun t => w * t), grp Q t x := (Finset.sum_image (fun _ _ _ _ hh => hi hh)).symm
      _ = _ := by rw [heq]
  have hyP : OnIndices Q P y := by
    intro i hi
    change (∑ t ∈ S, grp Q t x) i = 0
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun t ht => ((memS t).mp ht).1 i hi
  have hz : y = 0 := by
    by_contra hn
    have hpos : 0 < gf Q y y := F8.geometricForm_pos Q.cs y hn
    have horth (i : Q.B) (hi : i ∈ P) : gf Q (simpleRoot i) y = 0 := by
      have h0 := congrArg (fun a : Q.B →₀ ℝ => a i) (hy (Q.chi.colour i))
      change grp Q _ y i = y i at h0
      rw [part_coord, ite_eq_left ⟨hi,rfl⟩] at h0
      linarith
    change 0 < F8.CoxeterMatrix.geometricForm Q.M y y at hpos
    rw [F8.CH.form_eq_sum] at hpos
    apply (not_lt_of_ge (le_of_eq ?_)) hpos
    apply Finset.sum_eq_zero
    intro i hi
    have hiP : i ∈ P := by_contra fun h => (Finsupp.mem_support_iff.mp hi) (hyP i h)
    exact mul_eq_zero_of_right _ (horth i hiP)
  apply he
  suffices x = 0 from this ▸ hzero
  ext i
  have hh := congrArg (fun a : Q.B →₀ ℝ => a i) hz
  change (∑ t ∈ S, grp Q t x) i = 0 at hh
  rw [Finsupp.finsetSum_apply] at hh
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun t ht => hp ((memS t).mp ht) i)).1 hh 1 h1
  simpa only [one,Finsupp.zero_apply] using ht

def Expansion (P : Finset Q.B) (y : Q.B →₀ ℝ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → Q.B →₀ ℝ) (v : Fin n → ℝ), RootFamily Q x ∧
    (∀ a, OnIndices Q P (x a)) ∧ (∀ a, 0 < v a) ∧ ∀ i, y i = ∑ a, v a * x a i

theorem expansion_zero (P : Finset Q.B) : Expansion Q P 0 := by
  refine ⟨0,Fin.elim0,Fin.elim0,⟨fun a => Fin.elim0 a,fun a => Fin.elim0 a,fun a => Fin.elim0 a⟩,
    fun a => Fin.elim0 a,fun a => Fin.elim0 a,?_⟩
  simp

theorem weighted_tau {ι : Type} [Fintype ι] {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (v : ι → ℝ)
    (hv : ∀ a, 0 ≤ v a) {y : Q.B →₀ ℝ} (he : ∀ i, y i = ∑ a, v a * x a i) (c : Bool) (i : Q.B) :
    tau Q c y i = ∑ a, v a * tau Q c (x a) i := by
  by_cases hi : Q.chi.colour i = c
  · rw [tau_sum Q _ _ _ _ hi, tau_apply, ite_eq_left hi, he i]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rcases h.coord_sign Q j with hp | hn
    · have hh : 0 ≤ y j := (he j).symm ▸ Finset.sum_nonneg (fun a _ => mul_nonneg (hv a) (hp a))
      rw [max_eq_left hh,he j]
      simp only [max_eq_left (hp _)]
    · have hh : y j ≤ 0 := (he j).symm ▸ Finset.sum_nonpos (fun a _ => mul_nonpos_of_nonneg_of_nonpos (hv a) (hn a))
      simp [max_eq_right hh, max_eq_right (hn _)]
  · simpa only [tau_apply, ite_eq_right hi] using he i

theorem expansion_flip (P : Finset Q.B) (c : Bool) {y : Q.B →₀ ℝ} (h : Expansion Q P y) :
    Expansion Q P (partTau Q P c y) := by
  rcases h with ⟨n,x,v,hx,hP,hv,hy⟩
  let u := fun a => partTau Q P c (x a)
  refine ⟨n,u,v,⟨fun a => partTau_ap Q P c (hx.ap a), (partTau_invol Q P c).injective.comp hx.inj,
    fun a b hab => (part_sign Q P c (hP a) (hP b) (hx.ap a) (hx.ap b)).mpr (hx.sign a b hab)⟩,
    fun a => partTau_on Q P c (hP a),hv,?_⟩
  intro i
  by_cases hi : i ∈ P
  · simpa only [u, partTau_apply, ite_eq_left hi] using weighted_tau Q hx v (fun a => (hv a).le) hy c i
  · simpa only [u, partTau_apply, ite_eq_right hi] using hy i

theorem expansion_exists (P : Finset Q.B) : ∀ y, OnIndices Q P y → Expansion Q P y := by
  classical
  induction P using Finset.strongInductionOn
  case' _ P ih =>
    apply colour_induction Q P _ (expansion_zero Q P) _ (fun c y _ h =>
      (partTau_invol Q P c y) ▸ expansion_flip Q P c h)
    intro y hy hneg
    change ¬∀ i, 0 ≤ y i at hneg
    push Not at hneg
    obtain ⟨i,hi⟩ := hneg
    have hiP : i ∈ P := by_contra fun hh => hi.ne (hy i hh)
    let y' := y.erase i
    have hy' : OnIndices Q (P.erase i) y' := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [y']
      · have hjP : j ∉ P := fun h => hj (Finset.mem_erase.mpr ⟨hji,h⟩)
        simp [y',Finsupp.erase_ne hji,hy j hjP]
    obtain ⟨n,x,v,hx,hP,hv,hs⟩ := ih (P.erase i) (Finset.erase_ssubset hiP) y' hy'
    let u : Fin (n+1) → Q.B →₀ ℝ := Fin.cons (-simpleRoot i) x
    let w : Fin (n+1) → ℝ := Fin.cons (-y i) v
    have hz (a : Fin n) : x a i = 0 := hP a i (by simp)
    have hne (a : Fin n) : -simpleRoot i ≠ x a := by
      intro h
      have he := congrArg (fun z : Q.B →₀ ℝ => z i) h
      simpa [simpleRoot,hz] using he
    have hu : RootFamily Q u := by
      refine ⟨?_,?_,?_⟩
      · exact Fin.cases ((mem_aPos Q.cs _).mpr (Or.inr ⟨i,rfl⟩)) (fun a => hx.ap a)
      · intro a b
        refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
        · simp
        · exact fun h => (hne _ h).elim
        · exact fun h => (hne _ h.symm).elim
        · exact fun h => congrArg Fin.succ (hx.inj h)
      · intro a b
        refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
        · simp
        · exact fun _ => (sign_negative Q true i (x _)).mpr (hz _).le
        · intro _
          exact (sign_swap Q true _ _).2 ((sign_negative Q true i _).mpr (hz _).le)
        · exact fun h => hx.sign _ _ (fun he => h (congrArg Fin.succ he))
    refine ⟨n+1,u,w,hu,?_,Fin.cases (neg_pos.mpr hi) hv,?_⟩
    · refine Fin.cases ?_ (fun a j hj => hP a j (fun hh => hj (Finset.mem_of_mem_erase hh)))
      intro j hj
      have hji : i ≠ j := fun he => hj (he ▸ hiP)
      simp [u,simpleRoot,hji]
    · intro j
      rw [Fin.sum_univ_succ]
      change y j = (-y i) * (-simpleRoot i : Q.B →₀ ℝ) j + ∑ a, v a * x a j
      rw [← hs]
      by_cases hij : i = j
      · subst j
        simp [simpleRoot,y']
      · simp [simpleRoot,y',hij,Finsupp.erase_ne (Ne.symm hij)]

theorem rotate_hit {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    ∃ k : ℕ, ∃ i : Q.B, (Rphi Q.chi)^[k] x = -simpleRoot i := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  by_contra! h
  let g := Q.chi.prod true * Q.chi.prod false
  let u := fun k => (Rphi Q.chi)^[k] x
  have hp (k : ℕ) : u k ∈ positiveRoots Q.cs := by
    rcases (mem_aPos Q.cs _).mp (rotate_facts Q k hx hx).1 with h' | ⟨i,hi⟩
    · exact h'
    · exact (h k i hi).elim
  have hn (k : ℕ) : ¬∃ i, Q.chi.colour i = false ∧ u k = simpleRoot i := by
    rintro ⟨i,hi,he⟩
    apply h (k+1) i
    rw [Function.iterate_succ_apply']
    change Rphi Q.chi (u k) = _
    rw [he, Rphi, ite_eq_left ⟨i,hi,rfl⟩]
  have he (k : ℕ) : grp Q (g^k) x = u k := by
    induction k with
    | zero => simp [grp,u]
    | succ k ih =>
      rw [pow_succ', mul_act, ih]
      change grp Q g (u k) = (Rphi Q.chi)^[k+1] x
      rw [Function.iterate_succ_apply']
      rw [rphi_tau Q (rotate_facts Q k hx hx).1]
      change grp Q g (u k) = tau Q true (tau Q false (u k))
      rw [tau_pos Q false _ (hp k).2, tau_pos Q true _ (prod_positive Q false _ (hp k) (hn k)).2]
      exact mul_act Q _ _ _
  let S := Finset.univ.filter fun t : Q.G => ∃ k : ℕ, t = g^k
  have hs (t : Q.G) : t ∈ S ↔ ∃ k : ℕ, t = g^k := by simp [S]
  have h1 : 1 ∈ S := (hs _).2 ⟨0,(pow_zero _).symm⟩
  have hi : Function.Injective (fun t : Q.G => g*t) := mul_right_injective g
  have him : S.image (fun t => g*t) = S := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_image_of_injective _ hi])
    intro t ht
    obtain ⟨s,hh,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨k,rfl⟩ := (hs _).1 hh
    exact (hs _).2 ⟨k+1,(pow_succ' _ _).symm⟩
  let y := ∑ t ∈ S, grp Q t x
  have hy : grp Q g y = y := by
    change grp Q g (∑ t ∈ S, grp Q t x) = ∑ t ∈ S, grp Q t x
    rw [map_sum]
    simp_rw [← mul_act]
    calc
      _ = ∑ t ∈ S.image (fun t => g*t), grp Q t x := (Finset.sum_image (fun _ _ _ _ hh => hi hh)).symm
      _ = _ := by rw [him]
  have hz : y = 0 := by
    apply (F16.one_sub_cox_bijective Q.cs Q.chi).1.1
    change y - grp Q g y = 0 - grp Q g 0
    rw [hy,map_zero,sub_self,sub_self]
  have hnn (t : Q.G) (ht : t ∈ S) (i : Q.B) : 0 ≤ grp Q t x i := by
    obtain ⟨k,rfl⟩ := (hs _).mp ht
    rw [he]
    exact (hp k).2 i
  apply ap_ne_zero Q hx
  ext i
  have hh := congrArg (fun a : Q.B →₀ ℝ => a i) hz
  change (∑ t ∈ S, grp Q t x) i = 0 at hh
  rw [Finsupp.finsetSum_apply] at hh
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun t ht => hnn t ht i)).1 hh 1 h1
  simpa only [grp,map_one,Module.End.one_apply,Finsupp.zero_apply] using ht

theorem rotate_inj (k : ℕ) {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs)
    (he : (Rphi Q.chi)^[k] x = (Rphi Q.chi)^[k] y) : x = y := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      rphi_tau Q (rotate_facts Q k hx hx).1,rphi_tau Q (rotate_facts Q k hy hy).1] at he
    exact ih ((tau_invol Q false).injective ((tau_invol Q true).injective he))

theorem compat_of_sign {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) (hxy : x ≠ y)
    (h : compatibleSign Q true x y) : Compat Q.chi x y := by
  obtain ⟨k,i,he⟩ := rotate_hit Q hx
  obtain ⟨_,hyk,hs⟩ := rotate_facts Q k hx hy
  have hr := hs.mpr h
  rw [he, sign_negative] at hr
  refine ⟨k,i,he,?_⟩
  rcases (mem_aPos Q.cs _).mp hyk with hp | ⟨j,hj⟩
  · exact le_antisymm hr (hp.2 i)
  · have hji : j ≠ i := by
      rintro rfl
      exact hxy (rotate_inj Q k hx hy (he.trans hj.symm))
    simp [hj,simpleRoot,hji]

noncomputable def half : ℕ → (Q.B →₀ ℝ) → (Q.B →₀ ℝ)
  | 0 => id
  | n+1 => fun y => tau Q (decide (n % 2 = 1)) (half n y)

theorem half_family {ι : Type} [Fintype ι] {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (n : ℕ) :
    RootFamily Q (fun a => half Q n (x a)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.flipped Q _

theorem half_weight {ι : Type} [Fintype ι] {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x) (v : ι → ℝ)
    (hv : ∀ a, 0 ≤ v a) {y : Q.B →₀ ℝ} (he : ∀ i, y i = ∑ a, v a * x a i) (n : ℕ) :
    ∀ i, half Q n y i = ∑ a, v a * half Q n (x a) i := by
  induction n with
  | zero => exact he
  | succ n ih => exact weighted_tau Q (half_family Q h n) v hv ih _

theorem half_even (n : ℕ) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    half Q (2*n) x = (Rphi Q.chi)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,half,half]
    dsimp only
    rw [ih,Function.iterate_succ_apply',
      rphi_tau Q (rotate_facts Q n hx hx).1]
    simp [Nat.add_mod]

theorem negative_isolated {ι : Type} [Fintype ι] {x : ι → Q.B →₀ ℝ} (h : RootFamily Q x)
    {a : ι} {i : Q.B} (he : x a = -simpleRoot i) (b : ι) (hb : b ≠ a) : x b i = 0 := by
  have hs := h.sign a b hb.symm
  rw [he, sign_negative] at hs
  rcases (mem_aPos Q.cs _).mp (h.ap b) with hp | ⟨j,hj⟩
  · exact le_antisymm hs (hp.2 i)
  · have hji : j ≠ i := by rintro rfl; exact hb (h.inj (hj.trans he.symm))
    simp [hj,simpleRoot,hji]

theorem expansion_unique {ι κ : Type} [Fintype ι] [Fintype κ]
    {x : ι → Q.B →₀ ℝ} {z : κ → Q.B →₀ ℝ} (hx : RootFamily Q x) (hz : RootFamily Q z)
    (v : ι → ℝ) (w : κ → ℝ) (hv : ∀ a, 0 < v a) (hw : ∀ b, 0 < w b)
    {y : Q.B →₀ ℝ} (he : ∀ i, y i = ∑ a, v a * x a i) (hf : ∀ i, y i = ∑ b, w b * z b i) :
    ∀ a, ∃ b, z b = x a ∧ w b = v a := by
  classical
  intro a
  obtain ⟨k,i,hk⟩ := rotate_hit Q (hx.ap a)
  let t := 2*k
  have hxa : half Q t (x a) = -simpleRoot i := (half_even Q k (hx.ap a)).trans hk
  have hval {ι : Type} [Fintype ι] {x : ι → Q.B →₀ ℝ} (ht : RootFamily Q x)
      (d : ι → ℝ) (a : ι) (ha : half Q t (x a) = -simpleRoot i) :
      ∑ b, d b * half Q t (x b) i = -d a := by
    rw [Finset.sum_eq_single a]
    · simp [ha,simpleRoot]
    · intro b _ hb
      rw [negative_isolated Q (half_family Q ht t) ha b hb, mul_zero]
    · simp
  have hh := (half_weight Q hx v (fun a => (hv a).le) he t i).symm.trans
    (half_weight Q hz w (fun b => (hw b).le) hf t i)
  rw [hval hx v a hxa] at hh
  have hb : ∃ b, half Q t (z b) i < 0 := by
    by_contra! hn
    have hn' := Finset.sum_nonneg (s := Finset.univ) (fun b _ => mul_nonneg (hw b).le (hn b))
    linarith [hv a]
  obtain ⟨b,hb⟩ := hb
  rcases (mem_aPos Q.cs _).1 ((half_family Q hz t).ap b) with hp | ⟨j,hj⟩
  · exact (not_lt_of_ge (hp.2 i) hb).elim
  · change half Q t (z b) = _ at hj
    have hji : j = i := by
      by_contra hij
      simp [hj,simpleRoot,hij] at hb
    subst j
    rw [hval hz w b hj] at hh
    refine ⟨b,rotate_inj Q k (hz.ap b) (hx.ap a) ?_,by linarith⟩
    exact (half_even Q k (hz.ap b)).symm.trans (hj.trans hk.symm)

end OrthantFan
section ConvexHomology

variable {V : Type} [LinearOrder V]

theorem simplex_acyclic (S : Finset V) (hS : S.Nonempty) (n : ℤ) : Subsingleton (homology S.powerset n) := by
  classical
  obtain ⟨a,ha⟩ := hS
  let c : ↥S := ⟨a,ha⟩
  let K := (Finset.univ : Finset ↥S).powerset
  have hK : IsComplex K := ⟨by simp [K],by simp [K]⟩
  have hv : Subsingleton (homology K n) := by
    apply (F1.Bridge.vanish_iff K n hK).2
    intro z hZ hz
    let r := F5.capRestr c z
    let w := z - F5.capCone c r
    have hnr (t : Finset ↥S) (ht : c ∈ t) : r t = 0 := by simp [r,F5.Cone.capRestr_apply,ht]
    have hnw (t : Finset ↥S) (ht : c ∈ t) : w t = 0 := by
      simp [w,r,F5.Split.cone_restr_apply,ht]
    have cf := F5.Cone.coneFacts (V := ↥S)
    have hbr : F1.gbd r = 0 := by
      have hh := cf.restr_gbd c z
      rw [hz,map_zero] at hh
      exact neg_eq_zero.mp hh.symm
    have hbw : F1.gbd w = -r := by
      rw [show w = z - F5.capCone c r from rfl, map_sub, hz, cf.cone_bd c r hnr,hbr,map_zero]
      simp
    refine ⟨F5.capCone c w,⟨(F1.Bridge.mem_supp_iff _ _).2 (by simp [K]),cf.cone_grade c n w ?_⟩,?_⟩
    · apply (F1.Bridge.mem_gradeC_iff _ _).2
      intro t ht
      have h0 := (F1.Bridge.mem_gradeC_iff _ _).1 hZ.2 t ht
      simp [w,r,F5.Split.cone_restr_apply,h0]
    · rw [cf.cone_bd c w hnw,hbw,map_neg]
      dsimp [w]
      abel
  let f : ↥S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have him : K.image (Finset.map f) = S.powerset := by
    ext s
    simp only [K,Finset.mem_image,Finset.mem_powerset,Finset.subset_univ,true_and]
    constructor
    · rintro ⟨t,rfl⟩ _ hj
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
      exact j.prop
    · intro h
      exact ⟨s.subtype (· ∈ S), by ext v; simp [f]; grind⟩
  obtain ⟨e⟩ := homology_image_embedding f K n
  rw [← him]
  exact e.symm.injective.subsingleton

theorem union_acyclic (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (ha : ∀ n, Subsingleton (homology A n)) (hb : ∀ n, Subsingleton (homology B n))
    (hab : ∀ n, Subsingleton (homology (A ∩ B) n)) (n : ℤ) :
    Subsingleton (homology (A ∪ B) n) := by
  have hi : IsComplex (A ∩ B) := by
    refine ⟨Finset.mem_inter.mpr ⟨hA.1,hB.1⟩,?_⟩
    intro s hs t ht
    obtain ⟨as,bs⟩ := Finset.mem_inter.mp hs
    exact Finset.mem_inter.mpr ⟨hA.2 s as t ht,hB.2 s bs t ht⟩
  have hu : IsComplex (A ∪ B) := by
    refine ⟨Finset.mem_union_left _ hA.1,?_⟩
    intro s hs t ht
    rcases Finset.mem_union.mp hs with as | bs
    · exact Finset.mem_union_left _ (hA.2 s as t ht)
    · exact Finset.mem_union_right _ (hB.2 s bs t ht)
  apply F40.Shared.vanish_of_base_rel A _ hA hu Finset.subset_union_left n (ha n)
  have hr := (F40.Shared.vanish_iff_rel (A ∩ B) B hi hB Finset.inter_subset_right n (hab _) (hab _)).1 (hb n)
  have he : (A ∪ B) \ A = B \ (A ∩ B) := by ext; simp; tauto
  change Subsingleton (homology ((A ∪ B) \ A) n)
  rw [he]
  exact hr

variable {M : Type} [AddCommGroup M] [Module ℝ M]

def posReal (K : Finset (Finset V)) (p : V → M) : Set M :=
  {y | ∃ s ∈ K, s.Nonempty ∧ ∃ f : V → ℝ, (∀ a ∈ s, 0 < f a) ∧ y = ∑ a ∈ s, f a • p a}

theorem vertex_real (K : Finset (Finset V)) (p : V → M) {a : V} (ha : {a} ∈ K) :
    p a ∈ posReal K p :=
  ⟨{a},ha,Finset.singleton_nonempty _,fun _ => 1,fun _ _ => zero_lt_one,by simp⟩

def UniformOn (s : Finset V) (f : V → ℝ) : Prop :=
  (∀ a ∈ s, 0 ≤ f a) ∨ (∀ a ∈ s, f a ≤ 0)

theorem uniform_neg {s : Finset V} {f : V → ℝ} (h : UniformOn s f) :
    UniformOn s (fun a => -f a) :=
  h.elim (fun hh => Or.inr (fun a ha => neg_nonpos.mpr (hh a ha))) (fun hh => Or.inl (fun a ha => neg_nonneg.mpr (hh a ha)))

theorem cut_real (K : Finset (Finset V)) (p : V → M) (S : Finset V) (l : M →ₗ[ℝ] ℝ)
    (hu : ∀ s ∈ induced K S, UniformOn s (fun a => l (p a))) :
    posReal (induced K (S.filter fun a => 0 ≤ l (p a))) p =
      posReal (induced K S) p ∩ {y | 0 ≤ l y} := by
  classical
  ext y
  constructor
  · rintro ⟨s,hs,hn,f,hf,rfl⟩
    obtain ⟨hK,hS⟩ := (F1.Sphere.mem_induced ..).mp hs
    refine ⟨⟨s,(F1.Sphere.mem_induced ..).mpr ⟨hK,hS.trans (Finset.filter_subset ..)⟩,hn,f,hf,rfl⟩,?_⟩
    change 0 ≤ l _
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_nonneg fun a ha => mul_nonneg (hf a ha).le (Finset.mem_filter.mp (hS ha)).2
  · rintro ⟨⟨s,hs,hn,f,hf,rfl⟩,hy⟩
    obtain ⟨hK,hS⟩ := (F1.Sphere.mem_induced ..).mp hs
    have hl : ∀ a ∈ s, 0 ≤ l (p a) := by
      rcases hu s hs with hp | hm
      · exact hp
      · change 0 ≤ l _ at hy
        simp only [map_sum,map_smul,smul_eq_mul] at hy
        have hnon : ∀ a ∈ s, f a * l (p a) ≤ 0 := fun a ha => mul_nonpos_of_nonneg_of_nonpos (hf a ha).le (hm a ha)
        have hz := (Finset.sum_eq_zero_iff_of_nonpos hnon).1 (le_antisymm (Finset.sum_nonpos hnon) hy)
        intro a ha
        exact ((mul_eq_zero.mp (hz a ha)).resolve_left (hf a ha).ne').ge
    exact ⟨s,(F1.Sphere.mem_induced ..).mpr ⟨hK,fun a ha => Finset.mem_filter.mpr ⟨hS ha,hl a ha⟩⟩,hn,f,hf,rfl⟩

theorem convex_wall {C : Set M} (hC : Convex ℝ C) (l : M →ₗ[ℝ] ℝ) {x y : M}
    (hx : x ∈ C) (hy : y ∈ C) (hxp : 0 < l x) (hyn : l y < 0) : ∃ z ∈ C, l z = 0 := by
  let a := -l y / (l x - l y)
  let b := l x / (l x - l y)
  have hd : 0 < l x - l y := by linarith
  have hab : a+b = 1 := by dsimp [a,b]; field_simp; ring
  refine ⟨a • x + b • y,hC hx hy (div_nonneg (neg_nonneg.mpr hyn.le) hd.le) (div_nonneg hxp.le hd.le) hab,?_⟩
  simp only [map_add,map_smul,smul_eq_mul,a,b]
  field_simp
  ring

theorem cut_acyclic (K : Finset (Finset V)) (hK : IsComplex K) (p : V → M) (S₀ : Finset V)
    (hv : ∀ a ∈ S₀, ({a} : Finset V) ∈ K)
    (hcut : ∀ S ⊆ S₀, S ∉ K → ∃ l : M →ₗ[ℝ] ℝ,
      (∃ a ∈ S, 0 < l (p a)) ∧ (∃ b ∈ S, l (p b) < 0) ∧
      ∀ s ∈ induced K S, UniformOn s (fun a => l (p a))) :
    ∀ S ⊆ S₀, Convex ℝ (posReal (induced K S) p) → (posReal (induced K S) p).Nonempty →
      ∀ n : ℤ, Subsingleton (homology (induced K S) n) := by
  classical
  intro S
  induction S using Finset.strongInductionOn
  case' _ S ih =>
    intro hsub hcv hne n
    by_cases hS : S ∈ K
    · have he : induced K S = S.powerset := by
        ext s
        rw [F1.Sphere.mem_induced,Finset.mem_powerset]
        exact and_iff_right_of_imp (hK.2 S hS _)
      rw [he]
      apply simplex_acyclic
      obtain ⟨_,s,hs,⟨a,ha⟩,_⟩ := hne
      exact ⟨a,((F1.Sphere.mem_induced ..).mp hs).2 ha⟩
    · obtain ⟨l,⟨a,ha,hpa⟩,⟨b,hb,hnb⟩,hu⟩ := hcut S hsub hS
      let P := S.filter fun i => 0 ≤ l (p i)
      let N := S.filter fun i => l (p i) ≤ 0
      let Z := P.filter fun i => l (p i) ≤ 0
      have Psub : P ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun h => by
        exact (not_le_of_gt (show 0 > l (p b) from hnb)) (Finset.mem_filter.mp (show b ∈ P from h.symm ▸ hb)).2⟩
      have Nsub : N ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun h =>
        (not_le_of_gt hpa) (Finset.mem_filter.mp (show a ∈ N from h.symm ▸ ha)).2⟩
      have Zsub : Z ⊆ P := Finset.filter_subset ..
      have hpR := cut_real K p S l hu
      have hnR : posReal (induced K N) p = posReal (induced K S) p ∩ {y | l y ≤ 0} := by
        simpa [N] using cut_real K p S (-l) (fun s hs => uniform_neg (hu s hs))
      have hzR : posReal (induced K Z) p = posReal (induced K P) p ∩ {y | l y ≤ 0} := by
        apply Eq.trans _ rfl
        simpa [Z] using cut_real K p P (-l) (fun s hs => uniform_neg (hu s ((F1.Sphere.mem_induced ..).2
          ⟨((F1.Sphere.mem_induced ..).1 hs).1,((F1.Sphere.mem_induced ..).1 hs).2.trans Psub.subset⟩)))
      have hpos : Convex ℝ {y : M | 0 ≤ l y} := (convex_Ici 0).linear_preimage l
      have hneg : Convex ℝ {y : M | l y ≤ 0} := (convex_Iic 0).linear_preimage l
      have hr (i : V) (hi : i ∈ S) : p i ∈ posReal (induced K S) p :=
        vertex_real _ _ ((F1.Sphere.mem_induced ..).2 ⟨hv i (hsub hi),Finset.singleton_subset_iff.mpr hi⟩)
      have hpC : Convex ℝ (posReal (induced K P) p) := hpR.symm ▸ hcv.inter hpos
      have hcP := ih P Psub (Psub.subset.trans hsub) hpC (hpR.symm ▸ ⟨p a,hr a ha,hpa.le⟩)
      have hcN := ih N Nsub (Nsub.subset.trans hsub) (hnR.symm ▸ hcv.inter hneg) (hnR.symm ▸ ⟨p b,hr b hb,hnb.le⟩)
      obtain ⟨z,hz,he⟩ := convex_wall hcv l (hr a ha) (hr b hb) hpa hnb
      have hcZ := ih Z (Zsub.trans_ssubset Psub) ((Zsub.trans Psub.subset).trans hsub)
        (hzR.symm ▸ hpC.inter hneg) (hzR.symm ▸ ⟨z,hpR.symm ▸ ⟨hz,he.ge⟩,he.le⟩)
      have heI : induced K P ∩ induced K N = induced K Z := by
        ext s
        simp only [F1.Sphere.mem_induced,Finset.mem_inter,Finset.subset_iff,P,N,Z,Finset.mem_filter]
        constructor
        · rintro ⟨⟨h, hp⟩,_,hn⟩
          exact ⟨h,fun _ ha => ⟨hp ha,(hn ha).2⟩⟩
        · rintro ⟨h,hz⟩
          exact ⟨⟨h,fun _ ha => (hz ha).1⟩,h,fun _ ha => ⟨(hz ha).1.1,(hz ha).2⟩⟩
      have heU : induced K S = induced K P ∪ induced K N := by
        ext s
        rw [Finset.mem_union]
        constructor
        · intro hs
          obtain ⟨h₁,h₂⟩ := (F1.Sphere.mem_induced ..).mp hs
          rcases hu s hs with hp | hn
          · exact Or.inl ((F1.Sphere.mem_induced ..).mpr ⟨h₁,fun i hi => Finset.mem_filter.mpr ⟨h₂ hi,hp i hi⟩⟩)
          · exact Or.inr ((F1.Sphere.mem_induced ..).mpr ⟨h₁,fun i hi => Finset.mem_filter.mpr ⟨h₂ hi,hn i hi⟩⟩)
        · rintro (hh | hh)
          · exact (F1.Sphere.mem_induced ..).mpr ⟨((F1.Sphere.mem_induced ..).mp hh).1,((F1.Sphere.mem_induced ..).mp hh).2.trans Psub.subset⟩
          · exact (F1.Sphere.mem_induced ..).mpr ⟨((F1.Sphere.mem_induced ..).mp hh).1,((F1.Sphere.mem_induced ..).mp hh).2.trans Nsub.subset⟩
      rw [heU]
      exact union_acyclic _ _ (F1.Sphere.isComplex_induced _ _ hK) (F1.Sphere.isComplex_induced _ _ hK) hcP hcN (heI.symm ▸ hcZ) n

end ConvexHomology
section OmegaFan

variable (Q : CoxFactor) (F : F16.Refl)

noncomputable def atomSum (A : AtomOf (Q.B →₀ ℝ)) : Q.B →₀ ℝ := ∑ a ∈ A.val, a

theorem omega_spec {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ Omega Q F) :
    IsOmFace Q F (σ.biUnion AtomOf.val) ∧
    ∀ A ∈ σ, A.val.Nonempty ∧ ∀ a ∈ A.val, atomOf Q F a = A := by
  classical
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hs
  have ht : IsOmFace Q F T := (Finset.mem_filter.mp hT).2
  have hin {a} (ha : a ∈ T) : grp Q (cK Q F) a ∈ T := ht.2.2 ▸ Finset.mem_image_of_mem _ ha
  have he : (T.image (atomOf Q F)).biUnion AtomOf.val = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hA
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact hb
      · exact Finset.mem_singleton.mp h ▸ hin hb
    · intro ha
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ ha,Finset.mem_insert_self ..⟩
  refine ⟨he.symm ▸ ht,?_⟩
  intro A hA
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
  refine ⟨⟨a,Finset.mem_insert_self ..⟩,?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | h
  · rfl
  · exact Finset.mem_singleton.mp h ▸ atomOf_cK Q F a

theorem gamma_parts {T : Finset (Q.B →₀ ℝ)} : T ∈ gammaC Q.chi ↔
    T ⊆ aPos Q.cs ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Compat Q.chi a b := by
  simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]

theorem omega_family {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ Omega Q F) :
    RootFamily Q (fun a : ↥(σ.biUnion AtomOf.val) => a.val) := by
  obtain ⟨h₁,h₂⟩ := (gamma_parts Q).mp (omega_spec Q F hs).1.1
  exact ⟨fun a => h₁ a.prop,Subtype.val_injective,fun a b h => sign_of_compat Q (h₁ a.prop) (h₁ b.prop)
    (h₂ _ a.prop _ b.prop (fun he => h (Subtype.ext he)))⟩

theorem label_positive {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ Omega Q F)
    {A : AtomOf (Q.B →₀ ℝ)} (hA : A ∈ σ) {a : Q.B →₀ ℝ} (ha : a ∈ A.val) :
    a ∈ positiveRoots Q.cs := ((omega_spec Q F hs).1.2.1 _ (Finset.mem_biUnion.mpr ⟨A,hA,ha⟩)).1

theorem sum_atom_fixed {A : AtomOf (Q.B →₀ ℝ)} (hs : ({A} : Finset _) ∈ Omega Q F) :
    grp Q (cK Q F) (atomSum Q A) = atomSum Q A := by
  classical
  obtain ⟨⟨a,ha⟩,he⟩ := (omega_spec Q F hs).2 A (Finset.mem_singleton_self A)
  rw [← he a ha]
  by_cases h : a = grp Q (cK Q F) a
  · simp [atomSum,atomOf,← h]
  · simp [atomSum,atomOf,h,map_add,cK_involutive Q F a,add_comm]

theorem real_positive (y : Q.B →₀ ℝ) (hy : y ∈ posReal (Omega Q F) (atomSum Q)) :
    IsNonneg y ∧ grp Q (cK Q F) y = y ∧ y ≠ 0 := by
  classical
  obtain ⟨σ,hσ,⟨A,hA⟩,f,hf,rfl⟩ := hy
  have hn {A} (hA : A ∈ σ) (i : Q.B) : 0 ≤ atomSum Q A i := by
    unfold atomSum
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun a ha => (label_positive Q F hσ hA ha).2 i
  have hnn (i : Q.B) : ∀ A ∈ σ, 0 ≤ f A * atomSum Q A i := fun A hA => mul_nonneg (hf A hA).le (hn hA i)
  refine ⟨fun i => ?_,?_,?_⟩
  · simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (hnn i)
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro B hB
    have hsing := (omega_isComplex Q F).2 σ hσ {B} (Finset.singleton_subset_iff.mpr hB)
    rw [map_smul,sum_atom_fixed Q F hsing]
  · intro he
    obtain ⟨a,ha⟩ := ((omega_spec Q F hσ).2 A hA).1
    apply F8.Bridge.root_ne_zero Q.cs (label_positive Q F hσ hA ha).1
    ext i
    have hh := congrArg (fun v : Q.B →₀ ℝ => v i) he
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply] at hh
    have haz := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (hnn i)).mp hh A hA)).resolve_left (hf A hA).ne'
    unfold atomSum at haz
    rw [Finsupp.finsetSum_apply] at haz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => (label_positive Q F hσ hA hb).2 i)).mp haz a ha

theorem positive_real (y : Q.B →₀ ℝ) (hyn : IsNonneg y) (hyf : grp Q (cK Q F) y = y) (hy0 : y ≠ 0) :
    y ∈ posReal (Omega Q F) (atomSum Q) := by
  classical
  obtain ⟨n,x,v,hx,_,hv,he⟩ := expansion_exists Q Finset.univ y (fun _ h => (h (Finset.mem_univ _)).elim)
  let c := !(jcol F)
  have pos (a : Fin n) : x a ∈ positiveRoots Q.cs := by
    rcases (mem_aPos Q.cs _).mp (hx.ap a) with hp | ⟨i,hi⟩
    · exact hp
    · exfalso
      have hh := he i
      rw [Finset.sum_eq_single a] at hh
      · simp [hi,simpleRoot] at hh
        linarith [hyn i,hv a]
      · intro b _ hb
        rw [negative_isolated Q hx hi b hb, mul_zero]
      · simp
  have he' : ∀ i, y i = ∑ a, v a * tau Q c (x a) i := by
    intro i
    simpa only [tau_pos Q c y hyn, show Q.chi.prod c = cK Q F from rfl,hyf] using
      weighted_tau Q hx v (fun a => (hv a).le) he c i
  have closed (a : Fin n) : ∃ b, x b = grp Q (cK Q F) (x a) ∧ v b = v a := by
    simpa only [tau_pos Q c (x a) (pos a).2,show Q.chi.prod c = cK Q F from rfl] using expansion_unique Q (hx.flipped Q c) hx v v hv hv he' he a
  let T := Finset.univ.image x
  have hg : T ∈ gammaC Q.chi := by
    apply (gamma_parts Q).2
    constructor
    · intro r hr
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      exact hx.ap a
    · intro r hr s hs hne
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hs
      exact compat_of_sign Q (hx.ap a) (hx.ap b) hne (hx.sign a b (fun hh => hne (congrArg x hh)))
  have hB : ∀ r ∈ T, r ∈ positiveRoots Q.cs ∧ ∀ k, ¬ InJ Q F k → r ≠ simpleRoot k := by
    intro r hr
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
    refine ⟨pos a,?_⟩
    intro k hk hsimple
    have hc : Q.chi.colour k = c := by
      have h : Q.chi.colour k ≠ jcol F := by cases F <;> exact hk
      exact (show ∀ {a b : Bool}, a ≠ b → a = !b by decide) h
    obtain ⟨b,hb,_⟩ := closed a
    change x b = grp Q (Q.chi.prod c) (x a) at hb
    rw [← tau_pos Q c _ (pos a).2,hsimple,tau_simple_same Q c k hc] at hb
    have hn := (pos b).2 k
    simp [hb,simpleRoot] at hn
    norm_num at hn
  have hfix : T.image (grp Q (cK Q F)) = T := by
    have hs : ∀ r ∈ T, grp Q (cK Q F) r ∈ T := by
      intro r hr
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨b,hh,_⟩ := closed a
      exact hh ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
    ext r
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact hs v hv
    · exact fun h => Finset.mem_image.mpr ⟨_,hs r h,cK_involutive Q F r⟩
  let α := fun a => atomOf Q F (x a)
  let σ := Finset.univ.image α
  have hσ : σ ∈ Omega Q F := Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hg,hg,hB,hfix⟩, by
    simp [T,σ,α,Finset.image_image,Function.comp_def]⟩
  have hσn : σ.Nonempty := by
    by_contra! hh
    apply hy0
    ext i
    rw [he]
    have hn : IsEmpty (Fin n) := ⟨fun a => Finset.notMem_empty _ (hh ▸ (show α a ∈ σ from Finset.mem_image_of_mem α (Finset.mem_univ a)))⟩
    simp
  have hsame (a b : Fin n) (h : α a = α b) : v a = v b := by
    have hh : x a ∈ (α b).val := h ▸ (Finset.mem_insert_self .. : x a ∈ (α a).val)
    rcases Finset.mem_insert.mp hh with heq | heq
    · exact congrArg v (hx.inj heq)
    · obtain ⟨d,hd,hdv⟩ := closed b
      exact (congrArg v (hx.inj ((Finset.mem_singleton.mp heq).trans hd.symm))).trans hdv
  choose rep rep_h using (fun A : ↥σ => (Finset.mem_image.mp A.prop).imp (fun a h => h.2))
  let w := fun A => if h : A ∈ σ then v (rep ⟨A,h⟩) else 0
  have hw (a : Fin n) : w (α a) = v a := by
    have ha : α a ∈ σ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [w,dif_pos ha]
    exact hsame _ _ (rep_h ⟨_,ha⟩)
  refine ⟨σ,hσ,hσn,w,fun A ha => by simpa [w,ha] using hv (rep ⟨A,ha⟩),?_⟩
  have hval (A : AtomOf (Q.B →₀ ℝ)) (hA : A ∈ σ) :
      A.val = (Finset.univ.filter fun a : Fin n => α a = A).image x := by
    ext r
    constructor
    · intro hr
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hA
      rcases Finset.mem_insert.mp hr with hr | hr
      · exact Finset.mem_image.mpr ⟨b,by simp,hr.symm⟩
      · obtain ⟨a,ha,_⟩ := closed b
        have heq : α a = α b := by dsimp [α]; rw [ha,atomOf_cK]
        exact Finset.mem_image.mpr ⟨a,by simpa using heq,ha.trans (Finset.mem_singleton.mp hr).symm⟩
    · intro hr
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
      rw [← (Finset.mem_filter.mp hb).2]
      exact Finset.mem_insert_self ..
  have hatom (A : AtomOf (Q.B →₀ ℝ)) (hA : A ∈ σ) :
      w A • atomSum Q A = ∑ a : Fin n, if α a = A then v a • x a else 0 := by
    unfold atomSum
    rw [hval A hA, Finset.sum_image (fun _ _ _ _ h => hx.inj h), Finset.smul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← (Finset.mem_filter.mp ha).2,hw]
  calc
    y = ∑ a, v a • x a := by ext i; simpa [Finsupp.finsetSum_apply,Finsupp.smul_apply] using he i
    _ = ∑ A ∈ σ, w A • atomSum Q A := by
      symm
      rw [Finset.sum_congr rfl hatom,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_ite_eq]
      simp [σ]
theorem real_convex : Convex ℝ (posReal (Omega Q F) (atomSum Q)) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxn,hxf,hx0⟩ := real_positive Q F x hx
  obtain ⟨hyn,hyf,hy0⟩ := real_positive Q F y hy
  apply positive_real Q F
  · intro i
    exact add_nonneg (mul_nonneg ha (hxn i)) (mul_nonneg hb (hyn i))
  · simp [map_add,map_smul,hxf,hyf]
  · intro he
    have hz (i : Q.B) : a * x i + b * y i = 0 := congrArg (fun v : Q.B →₀ ℝ => v i) he
    by_cases h : a = 0
    · subst a
      simp at hab
      apply hy0
      ext i
      simpa [hab] using hz i
    · apply hx0
      ext i
      have hn : a * x i = 0 := le_antisymm (by linarith [hz i,mul_nonneg hb (hyn i)]) (mul_nonneg ha (hxn i))
      exact (mul_eq_zero.mp hn).resolve_left h

theorem omega_of_union (S : Finset (AtomOf (Q.B →₀ ℝ))) (hS : ∀ A ∈ S, {A} ∈ Omega Q F)
    (hg : S.biUnion AtomOf.val ∈ gammaC Q.chi) : S ∈ Omega Q F := by
  classical
  let T := S.biUnion AtomOf.val
  have spec (A) (hA : A ∈ S) := (omega_spec Q F (hS A hA)).2 A (Finset.mem_singleton_self A)
  have hB (r) (hr : r ∈ T) : r ∈ positiveRoots Q.cs ∧ ∀ k, ¬InJ Q F k → r ≠ simpleRoot k := by
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hr
    exact (omega_spec Q F (hS A hA)).1.2.1 _ (Finset.mem_biUnion.mpr ⟨A,Finset.mem_singleton_self _,ha⟩)
  have closed (r) (hr : r ∈ T) : grp Q (cK Q F) r ∈ T := by
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hr
    apply Finset.mem_biUnion.mpr
    refine ⟨A,hA,?_⟩
    rw [← (spec A hA).2 r ha]
    simp [atomOf]
  have hfix : T.image (grp Q (cK Q F)) = T := by
    ext r
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact closed _ ha
    · exact fun h => Finset.mem_image.mpr ⟨_,closed _ h,cK_involutive Q F _⟩
  refine Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hg,hg,hB,hfix⟩,?_⟩
  ext A
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨B,hB,hr⟩ := Finset.mem_biUnion.mp hr
    rwa [(spec B hB).2 r hr]
  · intro h
    obtain ⟨a,ha⟩ := (spec A h).1
    exact Finset.mem_image.mpr ⟨a,Finset.mem_biUnion.mpr ⟨A,h,ha⟩,(spec A h).2 a ha⟩

theorem half_linear (T : Finset (Q.B →₀ ℝ)) (t : ℕ)
    (hu : ∀ k < t, ∀ i, UniformOn T (fun a => half Q k a i)) :
    ∀ i, ∃ l : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ a ∈ T, l a = half Q t a i := by
  classical
  induction t with
  | zero => exact fun i => ⟨Finsupp.lapply i,fun _ _ => rfl⟩
  | succ t ih =>
    choose L hL using ih (fun k hk => hu k (by omega))
    let D (j : Q.B) : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ :=
      if ∀ a ∈ T, 0 ≤ half Q t a j then L j else 0
    have hd (j) (a) (ha : a ∈ T) : D j a = max (half Q t a j) 0 := by
      dsimp [D]
      split_ifs with h
      · rw [hL j a ha,max_eq_left (h a ha)]
      · rw [max_eq_right ((hu t (by omega) j).resolve_left h a ha)]
        rfl
    intro i
    by_cases hc : Q.chi.colour i = decide (t % 2 = 1)
    · refine ⟨-L i + ∑ j, edgeWeight Q i j • D j,?_⟩
      intro a ha
      simp [half,tau_apply,hc,LinearMap.sum_apply,hd _ a ha,hL i a ha]
    · exact ⟨L i,fun a ha => by simp [half,tau_apply,hc,hL i a ha]⟩

theorem face_uniform {s : Finset (AtomOf (Q.B →₀ ℝ))} (hs : s ∈ Omega Q F) (t : ℕ) (i : Q.B) :
    UniformOn (s.biUnion AtomOf.val) (fun a => half Q t a i) := by
  rcases (half_family Q (omega_family Q F hs) t).coord_sign Q i with hp | hn
  · exact Or.inl (fun a ha => hp ⟨a,ha⟩)
  · exact Or.inr (fun a ha => hn ⟨a,ha⟩)

theorem omega_cut (S : Finset (AtomOf (Q.B →₀ ℝ))) (hS : ∀ A ∈ S, {A} ∈ Omega Q F)
    (hn : S ∉ Omega Q F) :
    ∃ l : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ, (∃ A ∈ S, 0 < l (atomSum Q A)) ∧ (∃ A ∈ S, l (atomSum Q A) < 0) ∧
      ∀ s ∈ induced (Omega Q F) S, UniformOn s (fun A => l (atomSum Q A)) := by
  classical
  let T := S.biUnion AtomOf.val
  have hap (a) (ha : a ∈ T) : a ∈ aPos Q.cs := by
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp ha
    exact (mem_aPos Q.cs _).2 (Or.inl (label_positive Q F (hS A hA) (Finset.mem_singleton_self _) ha))
  let bad (t : ℕ) := ∃ i, ¬ UniformOn T (fun a => half Q t a i)
  have existsBad : ∃ t, bad t := by
    by_contra! hh
    apply hn (omega_of_union Q F S hS ((gamma_parts Q).2 ⟨fun a ha => hap a ha,?_⟩))
    intro a ha b hb hab
    obtain ⟨k,i,he⟩ := rotate_hit Q (hap a ha)
    have hu : UniformOn T (fun a => half Q (2*k) a i) := by_contra fun h => hh _ ⟨i,h⟩
    have hha : half Q (2*k) a i = -1 := by rw [half_even Q k (hap a ha),he]; simp [simpleRoot]
    have hm := hu.resolve_left (fun h => by have := h a ha; linarith)
    have hb' := hm b hb
    change half Q (2*k) b i ≤ 0 at hb'
    rw [half_even Q k (hap b hb)] at hb'
    refine ⟨k,i,he,?_⟩
    rcases (mem_aPos Q.cs _).1 (rotate_facts Q k (hap b hb) (hap b hb)).1 with hp | ⟨j,hj⟩
    · exact le_antisymm hb' (hp.2 i)
    · have hji : j ≠ i := by rintro rfl; exact hab (rotate_inj Q k (hap a ha) (hap b hb) (he.trans hj.symm))
      simp [hj,simpleRoot,hji]
  let t := Nat.find existsBad
  obtain ⟨i,hi⟩ := Nat.find_spec existsBad
  obtain ⟨l,hl⟩ := half_linear Q T t (fun k hk j => by
    by_contra h
    exact Nat.find_min existsBad hk ⟨j,h⟩) i
  have hs (A) (hA : A ∈ S) : l (atomSum Q A) = ∑ a ∈ A.val, half Q t a i := by
    unfold atomSum
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a ha => hl a (Finset.mem_biUnion.mpr ⟨A,hA,ha⟩))
  have hf (A) (hA : A ∈ S) : UniformOn A.val (fun a => half Q t a i) := by
    simpa using face_uniform Q F (hS A hA) t i
  change ¬((∀ a ∈ T, 0 ≤ half Q t a i) ∨ ∀ a ∈ T, half Q t a i ≤ 0) at hi
  push Not at hi
  obtain ⟨⟨a,ha,han⟩,⟨b,hb,hbp⟩⟩ := hi
  obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨B,hB,hb⟩ := Finset.mem_biUnion.mp hb
  refine ⟨l,⟨B,hB,?_⟩,⟨A,hA,?_⟩,?_⟩
  · rw [hs B hB]
    exact Finset.sum_pos' ((hf B hB).resolve_right (fun h => (h b hb).not_gt hbp)) ⟨b,hb,hbp⟩
  · rw [hs A hA]
    exact Finset.sum_neg' ((hf A hA).resolve_left (fun h => (h a ha).not_gt han)) ⟨a,ha,han⟩
  · intro s h
    obtain ⟨hΩ,hsub⟩ := (F1.Sphere.mem_induced ..).1 h
    rcases face_uniform Q F hΩ t i with hp | hm
    · left
      intro A ha
      change 0 ≤ l (atomSum Q A)
      rw [hs A (hsub ha)]
      exact Finset.sum_nonneg (fun a h => hp a (Finset.mem_biUnion.mpr ⟨A,ha,h⟩))
    · right
      intro A ha
      change l (atomSum Q A) ≤ 0
      rw [hs A (hsub ha)]
      exact Finset.sum_nonpos (fun a h => hm a (Finset.mem_biUnion.mpr ⟨A,ha,h⟩))

theorem omega_homology (n : ℤ) (hn : 0 ≤ n) : Subsingleton (homology (Omega Q F) n) := by
  classical
  let K := Omega Q F
  let S := K.biUnion id
  have hK := omega_isComplex Q F
  have hs (a) (ha : a ∈ S) : {a} ∈ K := by
    obtain ⟨s,hs,ha⟩ := Finset.mem_biUnion.mp ha
    exact hK.2 s hs _ (Finset.singleton_subset_iff.mpr ha)
  have he : induced K S = K := by
    ext s
    rw [F1.Sphere.mem_induced]
    exact and_iff_left_of_imp (fun h a ha => Finset.mem_biUnion.mpr ⟨s,h,ha⟩)
  by_cases hne : S.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have hr := cut_acyclic K hK (atomSum Q) S hs (fun T hT => omega_cut Q F T (fun a ha => hs a (hT ha)))
      S (Finset.Subset.refl S)
    rw [he] at hr
    exact hr (real_convex Q F) ⟨_,vertex_real _ _ (hs a ha)⟩ n
  · have hz : IsEmpty (faces K n) := ⟨by
      rintro ⟨s,hs⟩
      obtain ⟨hh,hcard⟩ := Finset.mem_filter.mp hs
      have hem : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => hne ⟨a,Finset.mem_biUnion.mpr ⟨s,hh,ha⟩⟩
      simp [hem] at hcard
      omega⟩
    exact F40.Shared.homology_subsingleton_of_isEmpty K n

end OmegaFan

section RootLevels

variable (Q : CoxFactor)

abbrev colour20 : F20.Bicolouring Q.cs := ⟨Q.chi.colour,Q.chi.comm⟩
abbrev colour26 : F26.Bicolouring Q.cs := ⟨Q.chi.colour,Q.chi.comm⟩

noncomputable def aw (e : Bool) (k : ℕ) := Q.cs.wordProd (F20.awList (colour20 Q) e k)
def nextColour (k : ℕ) : Bool := decide (k % 2 = 0)

theorem aw_zero (e : Bool) : aw Q e 0 = 1 := rfl

theorem aw_left (e : Bool) (k : ℕ) : aw Q e (k+1) = Q.chi.prod e * aw Q (!e) k := by
  change Q.cs.wordProd (F20.classList (colour20 Q) e ++ F20.awList (colour20 Q) (!e) k) = _
  rw [CoxeterSystem.wordProd_append,F20.Glue.wordProd_classList]
  rfl

theorem aw_right (k : ℕ) : aw Q true (k+1) = aw Q true k * Q.chi.prod (nextColour k) := by
  unfold aw
  rw [F20.PathApi.awList_succ',CoxeterSystem.wordProd_append,F20.Glue.wordProd_classList]
  by_cases h : k % 2 = 0 <;> simp [h,nextColour] <;> rfl

theorem aw_nonneg (e : Bool) (k : ℕ) (hk : k < Q.chi.order) (i : Q.B)
    (hi : (if k % 2 = 0 then e else !e) = Q.chi.colour i) :
    IsNonneg (grp Q (aw Q e k) (simpleRoot i)) := by
  apply F20.PathApi.prefix_nonneg_aux Q.cs (colour20 Q) _ i e k hk hi
  intro b
  have he (k : ℕ) (e : Bool) : F20.awList (colour20 Q) e k = F26.awList (colour26 Q) e k := by
    induction k generalizing e with
    | zero => rfl
    | succ k ih =>
      change F20.classList (colour20 Q) e ++ F20.awList (colour20 Q) (!e) k =
        F26.classList (colour26 Q) e ++ F26.awList (colour26 Q) (!e) k
      rw [ih]
      rfl
  rw [he]
  exact F26.hred Q.cs Q.irr (colour26 Q) b

theorem rot_level (k : ℕ) : lev Q.chi (k+2) = Rphi Q.chi '' lev Q.chi k := by
  unfold lev
  rw [show (k+2)%2 = k%2 by omega,show (k+2)/2 = k/2+1 by omega]
  split_ifs <;> rw [← Set.image_comp,Function.iterate_succ']

theorem level_prefix (k : ℕ) (hk : k < Q.chi.order) (a : Q.B →₀ ℝ) :
    a ∈ lev Q.chi (k+1) ↔ ∃ i, Q.chi.colour i = nextColour k ∧ grp Q (aw Q true k) (simpleRoot i) = a := by
  induction k using Nat.twoStepInduction generalizing a with
  | zero =>
    simp [lev,nextColour,aw_zero,grp]
    exact exists_congr fun i => and_congr_right fun _ => eq_comm
  | one =>
    rw [show 1+1=0+2 by rfl,rot_level]
    have lev0 : lev Q.chi 0 = {r | ∃ i, Q.chi.colour i = false ∧ r = -simpleRoot i} := by simp [lev]
    rw [lev0,aw_left,aw_zero,mul_one]
    constructor
    · rintro ⟨r,⟨i,hi,rfl⟩,rfl⟩
      refine ⟨i,hi,?_⟩
      have hp : IsNonneg (simpleRoot i : Q.B →₀ ℝ) := fun j => by simp [simpleRoot,Finsupp.single_apply,apply_ite]
      rw [rphi_tau Q ((mem_aPos Q.cs _).2 (Or.inr ⟨i,rfl⟩)),tau_neg_simple,ite_eq_left hi,tau_pos Q true _ hp]
    · rintro ⟨i,hi,rfl⟩
      change Q.chi.colour i = false at hi
      refine ⟨-simpleRoot i,⟨i,hi,rfl⟩,?_⟩
      have hp : IsNonneg (simpleRoot i : Q.B →₀ ℝ) := fun j => by simp [simpleRoot,Finsupp.single_apply,apply_ite]
      rw [rphi_tau Q ((mem_aPos Q.cs _).2 (Or.inr ⟨i,rfl⟩)),tau_neg_simple,ite_eq_left hi,tau_pos Q true _ hp]
  | more k ih _ =>
    have hc : nextColour (k+2) = nextColour k := by simp only [nextColour,show (k+2)%2 = k%2 by omega]
    have hf (i : Q.B) (hi : Q.chi.colour i = nextColour k) :
        Rphi Q.chi (grp Q (aw Q true k) (simpleRoot i)) = grp Q (aw Q true (k+2)) (simpleRoot i) := by
      let r := grp Q (aw Q true k) (simpleRoot i)
      have hp : IsNonneg r := aw_nonneg Q true k (by omega) i (by simpa [nextColour] using hi.symm)
      have hr : r ∈ aPos Q.cs := (mem_aPos Q.cs _).2 (Or.inl ⟨⟨_,i,rfl⟩,hp⟩)
      have hp' : IsNonneg (grp Q (Q.chi.prod false) r) := by
        have h : (if (k+1)%2 = 0 then false else !false) = Q.chi.colour i := by
          rw [hi]
          by_cases he : k%2 = 0
          · simp [nextColour,he,show (k+1)%2 ≠ 0 by omega]
          · simp [nextColour,he,show (k+1)%2 = 0 by omega]
        have hh := aw_nonneg Q false (k+1) (by omega) i h
        rw [aw_left,mul_act] at hh
        exact hh
      change Rphi Q.chi r = _
      rw [rphi_tau Q hr,tau_pos Q false _ hp,tau_pos Q true _ hp',aw_left,aw_left,mul_act,mul_act]
      rfl
    rw [show k+2+1 = (k+1)+2 by omega,rot_level,hc]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (ih (by omega) v).1 hv
      exact ⟨i,hi,(hf i hi).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,(ih (by omega) _).2 ⟨i,hi,rfl⟩,hf i hi⟩

theorem kappa_B (a : Q.B →₀ ℝ) (hp : a ∈ positiveRoots Q.cs)
    (hn : ¬∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) : kappa Q.chi a = rootRefl Q.cs a := by
  classical
  let y := fun k => grp Q (aw Q true k)⁻¹ a
  have hy0 : y 0 = a := by simp [y,aw_zero,grp]
  have hyr (k) : y k ∈ roots Q.cs := F8.Bridge.geometricRepresentation_mem_roots Q.cs _ hp.1
  have next (k) : y (k+1) = grp Q (Q.chi.prod (nextColour k)) (y k) := by
    simp only [y,aw_right,mul_inv_rev,mul_act]
    have hh : (Q.chi.prod (nextColour k))⁻¹ = Q.chi.prod (nextColour k) :=
      inv_eq_of_mul_eq_one_right (F9.Bic.prod_mul_self' Q.cs (colour9 Q) _)
    rw [hh]
  have lev0 : a ∉ lev Q.chi 0 := by
    simp only [lev,Nat.zero_mod,ite_true,Nat.zero_div,Function.iterate_zero,Set.image_id,Set.mem_setOf_eq]
    rintro ⟨i,_,hi⟩
    have h := hp.2 i
    norm_num [hi,simpleRoot] at h
  have hval (k : ℕ) (hk : k < Q.chi.order) :
      ((List.range (k+1)).map (lvlFactor Q.chi a)).prod =
        if IsNonneg (y k) then 1 else rootRefl Q.cs a := by
    induction k with
    | zero => simp [lvlFactor,lev0,hy0,hp.2]
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.prod_append,ih (by omega),List.map_singleton,List.prod_singleton]
      let c := nextColour k
      have hm : a ∈ lev Q.chi (k+1) ↔ ∃ i, Q.chi.colour i = c ∧ y k = simpleRoot i := by
        rw [level_prefix Q k (by omega)]
        constructor
        · rintro ⟨i,hi,ha⟩
          exact ⟨i,hi,by dsimp [y]; rw [← ha]; exact inv_act Q _ _⟩
        · rintro ⟨i,hi,ha⟩
          exact ⟨i,hi,by rw [← ha]; exact F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs _ a⟩
      by_cases hl : a ∈ lev Q.chi (k+1)
      · obtain ⟨i,hi,hki⟩ := hm.mp hl
        have hs : IsNonneg (y k) := by rw [hki]; intro j; simp [simpleRoot,Finsupp.single_apply,apply_ite]
        have hnext : ¬IsNonneg (y (k+1)) := by
          rw [next,← tau_pos Q c _ hs,hki,tau_simple_same Q c i hi]
          intro h
          have hh := h i
          norm_num [simpleRoot] at hh
        simp [lvlFactor,hl,hs,hnext]
      · have hstay : IsNonneg (y (k+1)) ↔ IsNonneg (y k) := by
          constructor
          · intro hnew
            by_contra hbad
            have hnp := (F8.root_nonneg_or_nonpos Q.cs _ (hyr k)).1.resolve_left hbad
            have hneg : -y k ∈ positiveRoots Q.cs := by
              exact ⟨(by obtain ⟨w,j,he⟩ := hyr k; exact he ▸ F8.Roots.neg_mem_roots_of Q.cs w j),fun i => neg_nonneg.mpr (hnp i)⟩
            have hh : ¬∃ i, Q.chi.colour i = c ∧ -y k = simpleRoot i := by
              rintro ⟨i,hi,h⟩
              have he : a = -grp Q (aw Q true k) (simpleRoot i) := by
                rw [← h,map_neg,neg_neg]
                exact (F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs _ a).symm
              have nn := aw_nonneg Q true k (by omega) i (by simpa [c,nextColour] using hi.symm)
              apply F8.Bridge.root_ne_zero Q.cs hp.1
              ext j
              exact le_antisymm (by rw [he,Finsupp.neg_apply]; exact neg_nonpos.mpr (nn j)) (hp.2 j)
            have p := (prod_positive Q c _ hneg hh).2
            have hnxt : ∀ i, y (k+1) i ≤ 0 := by
              intro i
              have hh := p i
              rw [map_neg,Finsupp.neg_apply] at hh
              rw [next]
              exact neg_nonneg.mp hh
            exact (F8.root_nonneg_or_nonpos Q.cs _ (hyr (k+1))).2 ⟨hnew,hnxt⟩
          · intro h
            rw [next]
            exact (prod_positive Q c _ ⟨hyr k,h⟩ (mt hm.mpr hl)).2
        simp [lvlFactor,hl,hstay]
  have hh : 0 < Q.chi.order := orderOf_pos _
  let k := Q.chi.order - 1
  have he : k+1 = Q.chi.order := by dsimp [k]; omega
  have hw : Q.chi.prod false * aw Q true k = F20.longest Q.cs Set.univ := by
    change Q.chi.prod false * aw Q (!false) k = _
    rw [← aw_left,he]
    exact F20.Glue.wordProd_awList_order Q.cs Q.irr (colour20 Q) false
  have hc : (Q.chi.prod false)⁻¹ = Q.chi.prod false := inv_eq_of_mul_eq_one_right (cK_squared Q .SR)
  have hw' : (aw Q true k)⁻¹ = F20.longest Q.cs Set.univ * Q.chi.prod false := by
    rw [← F20.Glue.longest_inv Q.cs,← hw,mul_inv_rev,hc,mul_assoc,show Q.chi.prod false * Q.chi.prod false = 1 from cK_squared Q .SR,mul_one]
  have hneg : ¬IsNonneg (y k) := by
    have hy : y k = grp Q (F20.longest Q.cs Set.univ) (grp Q (Q.chi.prod false) a) := by dsimp only [y]; rw [hw',mul_act]
    have hp' := prod_positive Q false _ hp hn
    have h : grp Q (F20.longest Q.cs Set.univ) (grp Q (Q.chi.prod false) a) ∈
        (fun r => grp Q (F20.longest Q.cs Set.univ) r) '' positiveRoots Q.cs := ⟨_,hp',rfl⟩
    have hnn : ∀ i, y k i ≤ 0 := by
      rw [hy]
      exact ((F20.Glue.longest_roots_univ Q.cs).1 ▸ h).2
    exact fun hy => (F8.root_nonneg_or_nonpos Q.cs _ (hyr k)).2 ⟨hy,hnn⟩
  change ((List.range Q.chi.order).map (lvlFactor Q.chi a)).prod = _
  rw [← he,hval k (by omega),ite_eq_right hneg]

end RootLevels
section LiftAction

variable (Q : CoxFactor)

theorem colour_sq (c : Bool) : Q.chi.prod c * Q.chi.prod c = 1 :=
  F9.Bic.prod_mul_self' Q.cs (colour9 Q) c

theorem xv_equation (a : Q.B →₀ ℝ) :
    xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a :=
  (F16.one_sub_cox_bijective Q.cs Q.chi).2 a

theorem xv_unique (a v : Q.B →₀ ℝ) (h : v - grp Q (Q.chi.prod true * Q.chi.prod false) v = a) :
    xv Q.chi a = v := (F16.one_sub_cox_bijective Q.cs Q.chi).1.1 ((xv_equation Q a).trans h.symm)

theorem xv_cox (a : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) a) =
      grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) := by
  apply xv_unique
  rw [← map_sub,xv_equation]

theorem xv_black (a : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true) a) = -grp Q (Q.chi.prod false) (xv Q.chi a) := by
  let b := Q.chi.prod true
  let w := Q.chi.prod false
  let x := xv Q.chi a
  apply xv_unique
  change -grp Q w x - grp Q (b*w) (-grp Q w x) = grp Q b a
  conv_rhs => rw [← xv_equation Q a]
  change _ = grp Q b (x - grp Q (b*w) x)
  rw [map_sub,map_neg,← mul_act,← mul_act,mul_assoc b w w,show w*w=1 from colour_sq Q false,
    ← mul_assoc b b w,show b*b=1 from colour_sq Q true,mul_one,one_mul]
  abel

theorem xv_white (a : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod false) a) =
      -grp Q (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) := by
  let b := Q.chi.prod true
  let w := Q.chi.prod false
  let x := xv Q.chi a
  have hg : (b*w)*(w*b*w)=w := by
    calc
      _ = b*(w*w)*b*w := by group
      _ = w := by rw [show w*w=1 from colour_sq Q false,mul_one,show b*b=1 from colour_sq Q true,one_mul]
  apply xv_unique
  change -grp Q (w*b*w) x - grp Q (b*w) (-grp Q (w*b*w) x) = grp Q w a
  conv_rhs => rw [← xv_equation Q a]
  change _ = grp Q w (x - grp Q (b*w) x)
  rw [map_sub,map_neg,← mul_act,← mul_act,hg,mul_assoc w b w]
  abel

theorem reflection_exchanges (a : Q.B →₀ ℝ) (hp : a ∈ positiveRoots Q.cs) :
    grp Q (rootRefl Q.cs a) (xv Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) a)) = xv Q.chi a := by
  classical
  let c := Q.chi.prod true * Q.chi.prod false
  let x := xv Q.chi a
  have ha : x - grp Q c x = a := xv_equation Q a
  have hroot : IsRootReflection Q.cs a (rootRefl Q.cs a) :=
    Classical.epsilon_spec ((F8.rootReflection_bijective Q.cs).1 a hp).exists
  obtain ⟨w,i,hwi,ht⟩ := hroot
  change grp Q w (simpleRoot i) = a at hwi
  have hu : gf Q a a = 1 := by
    rw [← hwi]
    exact (F8.Bridge.geometricForm_geometricRepresentation Q.cs w _ _).trans (F8.Bridge.geometricForm_simpleRoot_self ..)
  have hs : gf Q (grp Q c x) x = gf Q x (grp Q c x) := F8.Bridge.geometricForm_comm ..
  have he : gf Q (grp Q c x) (grp Q c x) = gf Q x x := F8.Bridge.geometricForm_geometricRepresentation ..
  have hcoeff : 2 * gf Q a (grp Q c x) = -1 := by
    rw [← ha] at hu ⊢
    simp only [map_sub,LinearMap.sub_apply] at hu ⊢
    linarith
  rw [xv_cox]
  change grp Q _ (grp Q c x) = x
  rw [ht]
  have hr := F8.geometricRepresentation_conj_apply Q.cs w i (grp Q c x)
  change grp Q _ _ = grp Q c x - (2 * gf Q (grp Q w (simpleRoot i)) (grp Q c x)) • grp Q w (simpleRoot i) at hr
  rw [hr,hwi,hcoeff,← ha]
  simp

theorem choose_point (a y : Q.B →₀ ℝ) (hy : ∃ w : Q.G, grp Q w (xv Q.chi a) = y) :
    grp Q (chooseU Q.chi a y) (xv Q.chi a) = y := Classical.epsilon_spec hy

theorem black_on_ap {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    (hn : ¬∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) :
    Sphi Q.chi a = grp Q (Q.chi.prod true) a := by
  rw [sphi_tau Q ha]
  rcases (mem_aPos Q.cs _).mp ha with hp | ⟨i,rfl⟩
  · exact tau_pos Q true a hp.2
  · have hi : Q.chi.colour i = true := by cases h : Q.chi.colour i with
        | false => exact (hn ⟨i,h,rfl⟩).elim
        | true => rfl
    have hp : IsNonneg (simpleRoot i : Q.B →₀ ℝ) := fun j => by simp [simpleRoot,Finsupp.single_apply,apply_ite]
    rw [tau_neg_simple,ite_eq_left hi,map_neg,← tau_pos Q true _ hp,tau_simple_same Q true i hi,neg_neg]

theorem S_point (v : CPFVtx Q.B) (ha : v.root ∈ aPos Q.cs)
    (hn : ¬∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i)
    (hy : ∃ w : Q.G, grp Q w (xv Q.chi v.root) = v.pt) :
    (Sx Q.chi v).pt = -v.pt := by
  have h0 : v.root ∉ lev Q.chi 0 := by simpa [lev] using hn
  have hlam : F16.lam Q.chi v.root = Q.chi.prod false := by simp [F16.lam,lvlFactor,h0]
  change grp Q (chooseU Q.chi v.root v.pt * F16.lam Q.chi v.root) (xv Q.chi (Sphi Q.chi v.root)) = _
  rw [hlam,black_on_ap Q ha hn,xv_black,mul_act,map_neg,← mul_act,colour_sq]
  simpa only [grp,map_one,Module.End.one_apply,map_neg] using congrArg Neg.neg (choose_point Q _ _ hy)

theorem B_action_pt (F : F16.Refl) (v : CPFVtx Q.B) (hp : v.root ∈ positiveRoots Q.cs)
    (hn : ∀ i, ¬InJ Q F i → v.root ≠ simpleRoot i) (hy : ∃ w : Q.G, grp Q w (xv Q.chi v.root) = v.pt) :
    (Fx Q.chi F v).pt = -v.pt := by
  have ha := (mem_aPos Q.cs v.root).2 (Or.inl hp)
  cases F with
  | S =>
    apply S_point Q v ha _ hy
    rintro ⟨i,_,hi⟩
    have h := hp.2 i
    norm_num [hi,simpleRoot] at h
  | SR =>
    have hw : ¬∃ i, Q.chi.colour i = false ∧ v.root = simpleRoot i := by
      rintro ⟨i,hi,h⟩
      exact hn i (by change Q.chi.colour i ≠ true; simp [hi]) h
    have hp' := prod_positive Q false _ hp hw
    have hR : Rphi Q.chi v.root = grp Q (Q.chi.prod true * Q.chi.prod false) v.root := by
      rw [rphi_tau Q ha,tau_pos Q false _ hp.2,tau_pos Q true _ hp'.2,mul_act]
    have hr : (Rx Q.chi v).root = Rphi Q.chi v.root := rfl
    have hRnw : ¬∃ i, Q.chi.colour i = false ∧ (Rx Q.chi v).root = -simpleRoot i := by
      rintro ⟨i,hi,he⟩
      rw [hr,rphi_tau Q ha,tau_pos Q false _ hp.2] at he
      have h := congrArg (tau Q true) he
      rw [tau_invol,tau_neg_simple,ite_eq_right (by simp [hi])] at h
      have hpos := hp'.2 i
      norm_num [h,simpleRoot] at hpos
    have hRy : ∃ w : Q.G, grp Q w (xv Q.chi (Rx Q.chi v).root) = (Rx Q.chi v).pt := ⟨_,rfl⟩
    change (Sx Q.chi (Rx Q.chi v)).pt = _
    rw [S_point Q _ (hr.symm ▸ rotate_ap Q ha) hRnw hRy]
    congr 1
    change grp Q (chooseU Q.chi v.root v.pt * kappa Q.chi v.root) (xv Q.chi (Rphi Q.chi v.root)) = v.pt
    rw [hR,kappa_B Q _ hp hw,mul_act,reflection_exchanges Q _ hp]
    exact choose_point Q _ _ hy

end LiftAction
section SheetAction

open Classical

variable (Q : CoxFactor) (F : F16.Refl)

theorem flip_colour : flip Q F Finset.univ = Q.chi.prod (jcol F) := by
  apply F8.geometricRepresentation_injective Q.cs
  apply LinearMap.ext
  intro x
  ext i
  change grp Q (flip Q F Finset.univ) x i = grp Q (Q.chi.prod (jcol F)) x i
  rw [flip_coord,prod_coordinate_form]
  have hu : i ∈ (Finset.univ : Finset (JIndex Q F)).image Subtype.val ↔ Q.chi.colour i = jcol F := by
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact j_colour Q F j
    · intro h
      have hi : InJ Q F i := by cases F <;> exact h
      exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  simp only [hu]
  split_ifs
  · have he := F8.Bridge.geometricRepresentation_simple_apply Q.cs i x
    change grp Q (Q.cs.simple i) x = x - (2 * gf Q (simpleRoot i) x) • simpleRoot i at he
    simp [he,simpleRoot]
  · rfl

theorem flip_comm (I J : Finset (JIndex Q F)) : Commute (flip Q F I) (flip Q F J) := by
  apply Finset.noncommProd_commute
  intro j _
  exact (Finset.noncommProd_commute _ _ _ _ (fun i _ => Q.chi.comm _ _
    ((j_colour Q F j).trans (j_colour Q F i).symm))).symm

theorem signed_normal (z : Q.G) (I : Finset (JIndex Q F)) :
    (z * flip Q F Finset.univ * z⁻¹) * signedSheet Q F z I =
      signedSheet Q F z I * ((Q.chi.prod false) * Q.chi.prod (jcol F) * Q.chi.prod false) := by
  let t := flip Q F I
  let j := flip Q F Finset.univ
  let w := Q.chi.prod false
  change z*j*z⁻¹*(z*t*w) = z*t*w*(w*Q.chi.prod (jcol F)*w)
  rw [← flip_colour Q F]
  change _ = z*t*w*(w*j*w)
  calc
    _ = z*(j*t)*w := by group
    _ = z*(t*j)*w := by rw [(flip_comm Q F Finset.univ I).eq]
    _ = z*t*w*(w*j*w) := by
      rw [show z*t*w*(w*j*w)=z*t*(w*w)*j*w by group,show w*w=1 from colour_sq Q false,mul_one]
      group

theorem B_sheet_action (z : Q.G) (I : Finset (JIndex Q F)) (a : Q.B →₀ ℝ)
    (hp : a ∈ positiveRoots Q.cs) (hn : ∀ i, ¬InJ Q F i → a ≠ simpleRoot i) :
    pieceT Q (some F) (z * flip Q F Finset.univ * z⁻¹) 1 (liftRoot Q (signedSheet Q F z I) a) =
      liftRoot Q (signedSheet Q F z I) (grp Q (cK Q F) a) := by
  let u := z * flip Q F Finset.univ * z⁻¹
  let w := signedSheet Q F z I
  let v : CPFVtx Q.B := ⟨a,grp Q (u*w) (xv Q.chi a)⟩
  have hv : pieceT Q (some F) u 1 (liftRoot Q w a) = Fx Q.chi F v := by
    simp [v,pieceT,FxO,dact,act,liftRoot,mul_act]
    rfl
  have hr : (pieceT Q (some F) u 1 (liftRoot Q w a)).root = grp Q (cK Q F) a := by
    rw [root_pieceT]
    change labelAction Q F a = _
    rw [action_tau Q F ((mem_aPos Q.cs _).2 (Or.inl hp)),tau_pos Q _ _ hp.2]
    rfl
  have hpt : (pieceT Q (some F) u 1 (liftRoot Q w a)).pt = grp Q w (xv Q.chi (grp Q (cK Q F) a)) := by
    rw [hv,B_action_pt Q F v hp hn ⟨_,rfl⟩]
    change -grp Q (u*w) (xv Q.chi a) = _
    rw [signed_normal Q F z I,mul_act]
    cases F with
    | S =>
      change -grp Q w (grp Q (Q.chi.prod false * Q.chi.prod false * Q.chi.prod false) _) = _
      rw [colour_sq,one_mul,show cK Q .S = Q.chi.prod true from rfl,xv_black,map_neg]
    | SR =>
      change -grp Q w (grp Q (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) _) =
        grp Q w (xv Q.chi (grp Q (Q.chi.prod false) a))
      rw [xv_white,map_neg]
  change pieceT Q (some F) u 1 (liftRoot Q w a) = ⟨_,_⟩
  cases he : pieceT Q (some F) u 1 (liftRoot Q w a) with
  | mk r p => rw [he] at hr hpt; exact congrArg₂ CPFVtx.mk hr hpt

theorem lift_cpf (w : Q.G) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    T.map (liftRoot Q w) ∈ cpf Q.cs Q.chi := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  apply Finset.mem_image.mpr
  refine ⟨⟨T,w⟩,Finset.mem_product.mpr ⟨hT,Finset.mem_univ _⟩,?_⟩
  ext v
  simp only [Finset.mem_image,Finset.mem_map]
  rfl

theorem pair_is_atom {V : Type} [LinearOrder V] (K : Finset (Finset V)) (f : V → V) (a b : V)
    (hf : {a,b} ∈ K) (ha : f a = b) (hb : f b = a) : {a,b} ∈ atoms K f := by
  classical
  apply F16.OrbitApi.mem_atoms_iff.mpr
  refine ⟨hf,⟨a,Finset.mem_insert_self ..⟩,by simp [ha,hb,Finset.pair_comm],?_⟩
  intro t _ hsub hn he
  apply Finset.Subset.antisymm hsub
  have hcl {x} (hx : x ∈ t) : f x ∈ t := he ▸ Finset.mem_image_of_mem _ hx
  obtain ⟨x,hx⟩ := hn
  have hboth : a ∈ t ∧ b ∈ t := by
    rcases Finset.mem_insert.mp (hsub hx) with h | h
    · subst x
      exact ⟨hx,ha ▸ hcl hx⟩
    · have h' := Finset.mem_singleton.mp h
      subst x
      exact ⟨hb ▸ hcl hx,hx⟩
  exact Finset.insert_subset hboth.1 (Finset.singleton_subset_iff.mpr hboth.2)

set_option maxHeartbeats 1200000 in
theorem omega_in_sheet (z : Q.G) (I : Finset (JIndex Q F)) (σ : Finset (AtomOf (Q.B →₀ ℝ)))
    (hs : σ ∈ Omega Q F) : σ.map (liftAtom Q (signedSheet Q F z I)) ∈
      sheet Q F (z * flip Q F Finset.univ * z⁻¹) (signedSheet Q F z I) := by
  classical
  let w := signedSheet Q F z I
  let u := z * flip Q F Finset.univ * z⁻¹
  have spec := omega_spec Q F hs
  let T := σ.biUnion AtomOf.val
  apply Finset.mem_filter.mpr
  refine ⟨?_,(inSheet_lift_iff Q w w σ).2 (fun _ _ _ _ => rfl)⟩
  change σ.map (liftAtom Q w) ∈ orbitC (cpf Q.cs Q.chi) (pieceT Q (some F) u 1)
  apply F16.OrbitApi.mem_orbitC_iff.mpr
  have hin {A} (hA : A ∈ σ) {a} (ha : a ∈ A.val) : a ∈ T := Finset.mem_biUnion.mpr ⟨_,hA,ha⟩
  have hact (a) (ha : a ∈ T) : pieceT Q (some F) u 1 (liftRoot Q w a) = liftRoot Q w (grp Q (cK Q F) a) :=
    B_sheet_action Q F z I a (spec.1.2.1 a ha).1 (spec.1.2.1 a ha).2
  constructor
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hB
    change (liftAtom Q w A) ∈ _
    apply Finset.mem_map.mpr
    refine ⟨A.val.map (liftRoot Q w),?_,rfl⟩
    obtain ⟨⟨a,ha⟩,he⟩ := spec.2 A hA
    have hpair : A.val = {a,grp Q (cK Q F) a} := congrArg AtomOf.val (he a ha).symm
    have hface : A.val ∈ gammaC Q.chi := (gammaC_isComplex Q.cs Q.chi).2 T spec.1.1 _ (fun _ h => hin hA h)
    have hback : grp Q (cK Q F) a ∈ T := hin hA (by rw [hpair]; simp)
    have hh := lift_cpf Q w _ hface
    rw [hpair,Finset.map_insert,Finset.map_singleton] at hh ⊢
    exact pair_is_atom _ _ _ _ hh (hact a (hin hA ha)) (by rw [hact _ hback,cK_involutive])
  · have he : (σ.map (liftAtom Q w)).biUnion AtomOf.val = T.map (liftRoot Q w) := by
      ext v
      constructor
      · intro h
        obtain ⟨B,hB,hv⟩ := Finset.mem_biUnion.mp h
        obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hB
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_map_of_mem _ (Finset.mem_biUnion.mpr ⟨A,hA,ha⟩)
      · intro h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
        obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp ha
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_map_of_mem _ hA,Finset.mem_map_of_mem (liftRoot Q w) ha⟩
    rw [he]
    exact lift_cpf Q w T spec.1.1

end SheetAction
section SheetLabelsFinal

open Classical

variable (Q : CoxFactor) (F : F16.Refl)

theorem orbit_pair_spec {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ rootOrbit Q F) :
    σ.biUnion AtomOf.val ∈ gammaC Q.chi ∧ ∀ A ∈ σ, A.val.Nonempty ∧
      ∀ r ∈ A.val, A.val = {r,labelAction Q F r} := by
  classical
  let _ : LinearOrder (Q.B →₀ ℝ) := rootOrder Q
  obtain ⟨hsub,hT⟩ := F16.OrbitApi.mem_orbitC_iff.mp hs
  refine ⟨hT,?_⟩
  intro A hA
  obtain ⟨s,hm,he⟩ := Finset.mem_map.mp (hsub hA)
  have ha : A.val ∈ atoms (gammaC Q.chi) (labelAction Q F) := (congrArg AtomOf.val he : s = A.val) ▸ hm
  obtain ⟨hf,hn,hfix,hmin⟩ := F16.OrbitApi.mem_atoms_iff.mp ha
  refine ⟨hn,?_⟩
  intro r hr
  let D := labelAction Q F
  have hD : D r ∈ A.val := F16.OrbitApi.mem_of_image_eq hfix hr
  have hap := (gamma_parts Q).1 hf |>.1 hr
  have hDa : D r ∈ aPos Q.cs := ((gamma_parts Q).1 hf).1 hD
  have hi : D (D r) = r := by
    change labelAction Q F (D r) = r
    rw [action_tau Q F hDa]
    change tau Q _ (labelAction Q F r) = _
    rw [action_tau Q F hap,tau_invol]
  have hle : {r,D r} ⊆ A.val := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hD)
  exact (hmin _ ((gammaC_isComplex Q.cs Q.chi).2 A.val hf _ hle) hle ⟨r,Finset.mem_insert_self ..⟩ (by
    change Finset.image D {r,D r} = _
    simp [hi,Finset.pair_comm])).symm

theorem pos_of_orbit_no_N {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ rootOrbit Q F)
    (hn : ∀ A ∈ σ, ∀ r ∈ A.val, ∀ j, InJ Q F j → r ≠ -simpleRoot j) :
    σ ∈ Omega Q F := by
  classical
  let T := σ.biUnion AtomOf.val
  obtain ⟨hΓ,hpair⟩ := orbit_pair_spec Q F hs
  obtain ⟨hap,hcompat⟩ := (gamma_parts Q).1 hΓ
  have hcj (j : Q.B) : ¬InJ Q F j → Q.chi.colour j = !(jcol F) := by
    intro h
    have hh : Q.chi.colour j ≠ jcol F := by cases F <;> exact h
    exact (show ∀ {a b : Bool}, a ≠ b → a = !b by decide) hh
  have closed (r) (hr : r ∈ T) : labelAction Q F r ∈ T := by
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hr
    apply Finset.mem_biUnion.mpr
    refine ⟨A,hA,?_⟩
    rw [(hpair A hA).2 r ha]
    simp
  have hp (r) (hr : r ∈ T) : r ∈ positiveRoots Q.cs := by
    rcases (mem_aPos Q.cs r).1 (hap hr) with h | ⟨j,hj⟩
    · exact h
    subst r
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hr
    have hnj : ¬InJ Q F j := fun hh => hn A hA _ ha j hh rfl
    have h := closed _ hr
    rw [action_tau Q F (hap hr),tau_neg_simple,ite_eq_left (hcj j hnj)] at h
    have hne : (-simpleRoot j : Q.B →₀ ℝ) ≠ simpleRoot j := by
      intro he
      have he' := congrArg (fun r : Q.B →₀ ℝ => r j) he
      norm_num [simpleRoot] at he'
    have hc := sign_of_compat Q (hap hr) (hap h) (hcompat _ hr _ h hne)
    rw [sign_negative] at hc
    norm_num [simpleRoot] at hc
  have hD (r) (hr : r ∈ T) : labelAction Q F r = grp Q (cK Q F) r :=
    (action_tau Q F (hap hr)).trans (tau_pos Q _ _ (hp r hr).2)
  have hB (r) (hr : r ∈ T) (j : Q.B) (hj : ¬InJ Q F j) : r ≠ simpleRoot j := by
    rintro rfl
    have h := closed _ hr
    rw [action_tau Q F (hap hr),tau_simple_same Q _ j (hcj j hj)] at h
    have hh := (hp _ h).2 j
    norm_num [simpleRoot] at hh
  have heq : T.image (grp Q (cK Q F)) = T := by
    have hcl (r) (hr : r ∈ T) := hD r hr ▸ closed r hr
    ext r
    constructor
    · intro hr
      obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp hr
      exact hcl s h
    · exact fun h => Finset.mem_image.mpr ⟨_,hcl r h,cK_involutive Q F _⟩
  refine Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hΓ,hΓ,fun r hr => ⟨hp r hr,hB r hr⟩,heq⟩,?_⟩
  have he (A) (hA : A ∈ σ) (r) (hr : r ∈ A.val) : atomOf Q F r = A := by
    have hh := (hpair A hA).2 r hr
    rw [hD r (Finset.mem_biUnion.mpr ⟨A,hA,hr⟩)] at hh
    exact congrArg AtomOf.mk hh.symm
  ext A
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨B,hB,hr⟩ := Finset.mem_biUnion.mp hr
    rwa [he B hB r hr]
  · intro h
    obtain ⟨r,hr⟩ := (hpair A h).1
    exact Finset.mem_image.mpr ⟨r,Finset.mem_biUnion.mpr ⟨A,h,hr⟩,he A h r hr⟩

set_option maxHeartbeats 1000000 in
theorem sheet_in_omega (u : Q.G) (L : Finset Q.B) (b w : Q.G) (hw : w*b⁻¹ ∈ parabolic Q.cs ↑L)
    (hn : Ablk Q F u 1 L b = ∅) :
    labels Q (sheet Q F u w) ⊆ Omega Q F := by
  classical
  intro σ hs
  obtain ⟨s,hSheet,heqσ⟩ := Finset.mem_image.mp hs
  subst σ
  change s ∈ sheet Q F u w at hSheet
  have hpiece : s ∈ piece Q (some F) u 1 := (Finset.mem_filter.mp hSheet).1
  have hsh : InSheet Q w s := (Finset.mem_filter.mp hSheet).2
  have hwb : w*b⁻¹*b = w := by group
  have hblk : s ∈ Ublk Q F u 1 L b := Finset.mem_filter.mpr ⟨hpiece,w*b⁻¹,hw,hwb.symm ▸ hsh⟩
  have hp : s.image (labelAtom Q) ∈ rootOrbit Q F := (project_face Q F u hpiece).1
  apply pos_of_orbit_no_N Q F hp
  intro B hB r hr j hj he
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨_,hpair⟩ := orbit_pair_spec Q F hp
  have hb := Finset.mem_image_of_mem (labelAtom Q) hA
  have hneg : labelAction Q F r = r := by
    subst r
    rw [action_tau Q F ((mem_aPos Q.cs _).2 (Or.inr ⟨j,rfl⟩)),tau_neg_simple,ite_eq_right]
    have hc := j_colour Q F ⟨j,hj⟩
    change Q.chi.colour j = jcol F at hc
    rw [hc]
    cases jcol F <;> decide
  have heq := (hpair _ hb).2 r hr
  rw [hneg,Finset.pair_eq_singleton] at heq
  have hN : IsNAtom Q F A := by
    obtain ⟨v,hv,_⟩ := Finset.mem_image.mp hr
    refine ⟨⟨v,hv⟩,?_⟩
    intro y hy
    have hr' : y.root ∈ (labelAtom Q A).val := Finset.mem_image_of_mem _ hy
    rw [heq,Finset.mem_singleton] at hr'
    exact ⟨j,hj,hr'.trans he⟩
  have hmem : A ∈ Ablk Q F u 1 L b := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s,hblk,hA⟩,hN⟩
  exact Finset.notMem_empty A (hn ▸ hmem)

theorem signed_labels (L : Finset Q.B) (b z : Q.G) (hz : IsBlockMin Q L b z) (ho : IsOrth Q F L z)
    (hcore : IsCoreBlock Q F (z * flip Q F Finset.univ * z⁻¹) 1 L b z) (I : Finset (JIndex Q F)) :
    labels Q (sheet Q F (z * flip Q F Finset.univ * z⁻¹) (signedSheet Q F z I)) = Omega Q F := by
  classical
  apply Finset.Subset.antisymm (sheet_in_omega Q F _ L b _ ((block_coordinates Q F L b z hz ho hcore.2).1 I) hcore.1)
  intro σ hs
  have h := Finset.mem_image_of_mem (Finset.image (labelAtom Q)) (omega_in_sheet Q F z I σ hs)
  rwa [project_lift] at h

end SheetLabelsFinal

end U06oAux

/--  Keep this theorem's first line exactly as it is; -/
theorem unitProof_ThmO : ThmO_rel := by
  classical
  intro hc Q F u L hnf hmix tb ht b z hz hb hs
  obtain ⟨hne, ho⟩ := hs
  by_cases hnew : NewFace Q F u 1 L tb b
  · by_cases hdim : dim (piece Q (some F) u 1) ≤ 0
    · apply U06oAux.coreAt_of_lower Q F u L tb b z ht hz hne
      intro n hn hd
      omega
    · have hu := U06oAux.normal_element Q F u L b z hnf hz ho hb.2
      subst u
      apply U06oAux.coreAt_of_orthant Q F L b z hc _ tb ht hz hb hne ho
      · exact (U06oAux.member_dim_le_root_orbit Q F _).trans (U06oAux.root_orbit_dim Q F)
      · exact fun n hn _ => U06oAux.omega_homology Q F n hn
      · exact U06oAux.signed_labels Q F L b z hz ho hb
  · apply U06oAux.stepGood_of_subset
    intro σ hσ
    by_contra h
    exact hnew ⟨σ, hσ, h⟩

end HXU06

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- A block with no new face (`U ⊆ O`) has zero step: no relative chains at all. -/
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
    haveI := hE n
    haveI hC : Subsingleton (relChains U O n) := ⟨fun f g => funext fun x => (IsEmpty.false x).elim⟩
    haveI : Subsingleton (LinearMap.ker (relBd U O n (n - 1))) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim (x : relChains U O n) y)⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim x y]
  refine ⟨fun n _ => hS n, ?_⟩
  haveI := hS d
  infer_instance

theorem coreUntw (hFirst : CoreFirst) (hOrth : CoreOrth) (hConv : ConvAll) (hD1 : CoreNonOrthD1)
    (hOb : ObetaVertex) (hOther : CoreNonOrthOther) (n : ℕ) : CoreUntwUpTo n := by
  intro Q F u L _ hnf hmix tb htb b z hz hcore _
  by_cases h1 : z = 1
  · exact hFirst Q F u L hnf hmix tb htb b z hz hcore h1
  by_cases ho : IsOrth Q F L z
  · exact hOrth Q F u L hnf hmix tb htb b z hz hcore ⟨h1, ho⟩
  by_cases hd : dim (piece Q (some F) u 1) = 1
  · by_cases hnew : NewFace Q F u 1 L tb b
    · exact hD1 Q F u L hnf hmix hd tb htb b z hz hcore h1 ho hnew
        (hOb Q (hConv Q) F u L hnf hmix hd tb htb b z hz hcore h1 ho hnew)
    · exact stepGood_of_subset _ _ _ fun σ hσ => by
        by_contra hc
        exact hnew ⟨σ, hσ, hc⟩
  · exact hOther Q F u L hnf hmix hd tb htb b z hz hcore ⟨h1, ho⟩

/-- N-face purity of the untwisted mixed members, from the two purity Props. -/
theorem pureUntw (hPureM : Pure_MinusOne) (hNo1 : Pure_NoMinusOne)
    (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (hnf : IsNF Q L u 1) (hmix : Mixed Q u 1) :
    NFacePure Q F (piece Q (some F) u 1) := by
  by_cases hm : HasMinusOne Q
  · exact hPureM Q F u L hnf hmix hm
  · exact hNo1 Q F u L hnf hmix hm

/-- Lower vanishing of every untwisted reflection member, from the 12 untwisted Props. -/
theorem lvUntw (hExt : R_Ext) (hNF : NF_Untw) (hC : ThmC_Untw) (h6 : Thm6_Untw)
    (hFirst : CoreFirst) (hOrth : CoreOrth) (hConv : ConvAll) (hD1 : CoreNonOrthD1) (hOb : ObetaVertex)
    (hOther : CoreNonOrthOther) (hPureM : Pure_MinusOne) (hNo1 : Pure_NoMinusOne) (Q : CoxFactor) (F : F16.Refl) (u : Q.G) :
    LowerVanishing (piece Q (some F) u 1) := by
  by_cases hx : FixTriv Q u 1 1 ∨ FixTriv Q u 1 (-1)
  · exact (hExt Q F u hx).1
  · have hmix : Mixed Q u 1 := ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
    obtain ⟨u', L, hnf, hmix', hiso⟩ := hNF Q F u hmix
    have hG := hC Q F u' L hnf hmix'
      (h6 Q F u' L hnf hmix' (coreUntw hFirst hOrth hConv hD1 hOb hOther _)
        (pureUntw hPureM hNo1 Q F u' L hnf hmix'))
    exact (F16.Glue.simpIso_lowerVanishing _ _ hiso).mp hG.1

theorem coreAll (hFirst : CoreFirst) (hOrth : CoreOrth) (hConv : ConvAll) (hD1 : CoreNonOrthD1)
    (hOb : ObetaVertex) (hOther : CoreNonOrthOther) (hCoreT : Core_Tw) (n : ℕ) : CoreAllUpTo n := by
  intro Q F u δ L hn hδ hδ2 hnf hmix
  by_cases h1 : δ = 1
  · subst h1
    exact coreUntw hFirst hOrth hConv hD1 hOb hOther n Q F u L hn hnf hmix
  · exact hCoreT Q F u δ L hδ hδ2 h1 hnf hmix

/--  Named
hypotheses in the order of section 4. -/
theorem pieceLV_refl_of_frame (hExt : R_Ext) (hNF : NF_Untw) (hC : ThmC_Untw) (h6 : Thm6_Untw)
    (hFirst : CoreFirst) (hOrth : CoreOrth) (hConv : ConvAll) (hD1 : CoreNonOrthD1) (hOb : ObetaVertex)
    (hOther : CoreNonOrthOther) (hPureM : Pure_MinusOne) (hNo1 : Pure_NoMinusOne) (hHalf : HalfRot_Iso)
    (hEsExt : EndSwap_Ext) (hNFt : NF_Tw) (hCt : ThmC_Tw)
    (h6t : Thm6_Tw) (hCoreT : Core_Tw) (hPureT : Pure_Tw) : PieceLV_refl := by
  intro Q F u δ hδ hδ2 _ _
  by_cases h1 : δ = 1
  · subst h1
    exact lvUntw hExt hNF hC h6 hFirst hOrth hConv hD1 hOb hOther hPureM hNo1 Q F u
  · by_cases hh : ∀ i, δ i = F16.opp Q.cs Set.univ i
    · obtain ⟨F', u', hiso⟩ := hHalf Q F u δ hδ hδ2 ⟨h1, hh⟩
      exact (F16.Glue.simpIso_lowerVanishing _ _ hiso).mp
        (lvUntw hExt hNF hC h6 hFirst hOrth hConv hD1 hOb hOther hPureM hNo1 Q F' u')
    · have hes : IsEndSwap Q δ := ⟨h1, hh⟩
      by_cases hm : Mixed Q u δ
      · obtain ⟨u', L, hnf, hmix', hiso⟩ := hNFt Q F u δ hδ hδ2 hes hm
        have hG := hCt Q F u' δ L hδ hδ2 hes hnf hmix'
          (h6t Q F u' δ L hδ hδ2 hes hnf hmix' (coreAll hFirst hOrth hConv hD1 hOb hOther hCoreT _)
            (hPureT Q F u' δ L hδ hδ2 hes hnf hmix'))
        exact (F16.Glue.simpIso_lowerVanishing _ _ hiso).mp hG.1
      · exact (hEsExt Q F u δ hδ hδ2 hes hm).1

theorem pure_rel_of_split (hInv : RhoInv) (hL : NLinkStep) (hT4 : DimLowerJL) (hS : DimStep) :
    Pure_MinusOne_rel ∧ Pure_NoMinusOne_rel := by
  have key : UB0 → ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
      NFacePure Q F (piece Q (some F) u 1) := by
    intro hUB0
    have hD : ∀ n, DimRhoBelow n := by
      intro n
      induction n with
      | zero => exact fun Q F u L h _ => absurd h (Nat.not_lt_zero _)
      | succ n ih => exact hS hUB0 hT4 (n + 1) (hL hInv n ih)
    intro Q F u L hnf A hA hN
    have h1 := hD (Fintype.card Q.B + 1) Q F u L (Nat.lt_succ_self _) hnf
    have h2 := hL hInv (Fintype.card Q.B) (hD _) Q F u L (Nat.lt_succ_self _) hnf A hA hN
    linarith
  exact ⟨fun hUB0 Q F u L hnf _ _ => key hUB0 Q F u L hnf, fun hUB0 Q F u L hnf _ _ => key hUB0 Q F u L hnf⟩

/-- A face of a sheet: subfaces stay on the sheet. -/
theorem inSheet_sub' {Q : CoxFactor} {g : Q.G} {σ τ : Finset (AtomOf (CPFVtx Q.B))} (h : InSheet Q g σ)
    (hs : τ ⊆ σ) : InSheet Q g τ :=
  fun A hA => h A (hs hA)

open Classical in

theorem ublk_sub' {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B} {L : Finset Q.B} {b : Q.G}
    {σ τ : Finset (AtomOf (CPFVtx Q.B))} (h : σ ∈ Ublk Q F u δ L b) (hs : τ ⊆ σ) : τ ∈ Ublk Q F u δ L b := by
  unfold Ublk at h ⊢
  rw [Finset.mem_filter] at h ⊢
  obtain ⟨hK, g, hg, hsh⟩ := h
  refine ⟨?_, g, hg, inSheet_sub' hsh hs⟩
  have hc : IsComplex (piece Q (some F) u δ) := by
    unfold piece
    exact F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)
  exact hc.2 σ hK τ hs

open Classical in

theorem obeta_of_split (hP : SheetPath) (hI : IsoOld) (hL2 : LineOldGe2) (hL1 : LineOldD1) : ObetaVertex := by
  intro Q hC F u L hnf hmix hd tb htb b z hmin hcore hz horth hnew A hA
  have hS : InScopeV Q F u L tb b z := ⟨hnf, hmix, hd, htb, hmin, hcore, hz, horth, hnew⟩
  by_cases hiso : ∀ B : AtomOf (CPFVtx Q.B), ({A, B} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b → B = A
  · exact ⟨A, hI Q hC F u L tb b z hS A hA hiso, Relation.ReflTransGen.refl⟩
  · push Not at hiso
    obtain ⟨B, hB, hBA⟩ := hiso
    have hblk : InBlock Q L b ({A, B} : Finset (AtomOf (CPFVtx Q.B))) := by
      unfold Ublk at hB
      exact (Finset.mem_filter.1 hB).2
    obtain ⟨g, hg, hsh⟩ := hblk
    have hLO : LineOldAt Q F u L tb b := by
      by_cases h1 : L.card + 1 = Fintype.card Q.B
      · exact hL1 Q hC F u L tb b z hS h1
      · exact hL2 Q hC F u L tb b z hS h1
    obtain ⟨C, hCO, hCS⟩ := hLO g hg A B (Ne.symm hBA) hB hsh
    have hCU : ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b := by
      unfold Oblk at hCO
      exact (Finset.mem_filter.1 hCO).1
    exact ⟨C, hCO, hP Q hC F u L tb b z hS g hg A C hA
      (inSheet_sub' hsh (Finset.singleton_subset_iff.2 (Finset.mem_insert_self A {B}))) hCU hCS⟩

open Classical in

theorem lineOldD1_of_split (hF : FixedEnd) (hN : New1U) (hii : Line1ii) : LineOldD1 := by
  intro Q hC F u L tb b z hS h1 g hg A B hAB hE hsh
  have key : ∀ f ∈ ({A, B} : Finset (AtomOf (CPFVtx Q.B))), IsFFixed Q f →
      ∃ C, ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b ∧ InSheet Q (g * b) {C} := by
    intro f hf hfF
    have hfS : InSheet Q (g * b) {f} := inSheet_sub' hsh (Finset.singleton_subset_iff.2 hf)
    by_cases hfO : ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b
    · exact ⟨f, hfO, hfS⟩
    · obtain ⟨C, hCf, hCF, hCU, hCS⟩ := hii Q hC F u L tb b z hS h1 g hg A B hAB hE hsh f hf hfF hfO
      by_cases hCO : ({C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b
      · exact ⟨C, hCO, hCS⟩
      · exfalso
        have hfU := ublk_sub' hE (Finset.singleton_subset_iff.2 hf)
        rcases hN Q hC F u L tb b z hS h1 g hg f C (Ne.symm hCf) hfF hCF hfU hfS hCU hCS with h | h
        · exact hfO h
        · exact hCO h
  rcases hF Q hC F u L tb b z hS h1 A B hAB hE with hA | hB
  · exact key A (Finset.mem_insert_self A {B}) hA
  · exact key B (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)) hB

theorem core_tw_of_split (hLe0 : CoreTwLe0_rel) (hD1 : CoreTwD1_rel) (hF0 : F0Tw) (hD1c : D1cTw) (hF1 : F1Tw)
    (hGe2 : CoreTwGe2) : Core_Tw := by
  intro Q F u δ L hcol hinv hne hnf hmix
  have hT : TwCtx Q u δ L := ⟨hcol, hinv, hne, hnf, hmix⟩
  by_cases h0 : dim (piece Q (some F) u δ) ≤ 0
  · exact hLe0 hF0 Q F u δ L hT h0
  · by_cases h1 : dim (piece Q (some F) u δ) = 1
    · exact hD1 hD1c hF1 Q F u δ L hT h1
    · exact hGe2 Q F u δ L hT (by omega)

/-- `Line1ii` on the crystallographic factors and outside them give `Line1ii`. -/
theorem line1ii_of_cryst (hC : Line1iiCr) (hN : Line1iiNC) : Line1ii := by
  intro Q
  by_cases h : IsCryst Q
  · exact hC Q h
  · exact hN Q h

end HXRF

namespace HXU06

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem u06_rel : U06_rel := by
  unfold U06_rel ShardConv_rel DownClosure_rel ThmR_rel ThmC_rel ThmO_rel
  intro h0 hc h1 h2 h3 h4 h5
  exact h5 (h4 (h3 (h1 h0 hc) (h2 (h1 h0 hc))))

end HXU06

namespace HXL3

open F1 F16 F18 HXT486 HXRF HXU06

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- No member of a factor of rank `≤ 1` is mixed. -/
theorem not_mixed_of_card_le_one (Q : CoxFactor) (h : Fintype.card Q.B ≤ 1) (u : Q.G) (δ : Equiv.Perm Q.B) :
    ¬ Mixed Q u δ := by
  rintro ⟨h1, h2⟩
  unfold FixTriv at h1 h2
  push Not at h1 h2
  obtain ⟨x, hx, hx0⟩ := h1
  obtain ⟨y, hy, hy0⟩ := h2
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx0
  have hi' : x i ≠ 0 := by simpa using hi
  have hyx : y = (y i / x i) • x := by
    ext j
    have hj : j = i := Fintype.card_le_one_iff.mp h j i
    subst hj
    simp [div_mul_cancel₀ _ hi']
  have hp : pLin Q u δ y = y := by
    conv_lhs => rw [hyx]
    rw [map_smul, hx, one_smul, ← hyx]
  rw [hp] at hy
  apply hy0
  ext j
  have hj := DFunLike.congr_fun hy j
  simp at hj
  simpa using (by linarith : y j = 0)

/-- `ObetaVertex` from its ranks `≥ 3` (rank `2` is vacuous by `Rank2Vac`, rank `≤ 1` has no mixed member). -/
theorem obetaVertex_of_ge3 (h2 : Rank2Vac) (h : OldVertexGe3) : ObetaVertex := by
  intro Q hC F u L hnf hmix hd
  by_cases h3 : 3 ≤ Fintype.card Q.B
  · exact h Q h3 hC F u L hnf hmix hd
  by_cases h1 : Fintype.card Q.B ≤ 1
  · exact absurd hmix (not_mixed_of_card_le_one Q h1 u 1)
  · have hle := h2 Q (by omega) F u
    rw [hd] at hle
    exact absurd hle (by norm_num)

/-- Sanity: `OldVertexGe3` is a consequence of `ObetaVertex` (so, by `obetaVertex_of_ge3`, equivalent to it). -/
theorem oldVertexGe3_of_obeta (h : ObetaVertex) : OldVertexGe3 :=
  fun Q _ => h Q

/-- Sanity: the five removed inputs give `OldVertexGe3` (the old route), so the new statement implies the old one. -/
theorem oldVertexGe3_of_five (hIso : HXRF.IsoOld) (hLG2 : HXRF.LineOldGe2) (hN1 : HXRF.New1U) (hTC : HXRF.TripleCr)
    (hTA : ∀ Q : CoxFactor, ¬ HXRF.IsCryst Q → 3 ≤ Fintype.card Q.B → HXRF.TripleAt Q) : OldVertexGe3 :=
  oldVertexGe3_of_obeta (HXRF.obeta_of_split HXRF.unitProof_SheetPath hIso hLG2
    (HXRF.lineOldD1_of_split HXRF.unitProof_FixedEnd hN1 (HXRF.line1ii_of_cryst
      (HXRF.unitProof_Line1ii_rel hTC HXRF.unitProof_EdgeFace HXRF.unitProof_QFrame HXRF.unitProof_SpanVertex)
      (HXRF.line1iiNC_of_rank2 HXRF.unitProof_Line1iiAt_rel HXRF.unitProof_Rank2Vac HXRF.unitProof_EdgeFace
        HXRF.unitProof_QFrame HXRF.unitProof_SpanVertex hTA))))

theorem pieceLV_refl_reglued
    (hFG : HXRF.FirstGood) (hFD : HXRF.FirstDim) (hGe2 : HXRF.CoreNonOrthGe2) (hUB0 : HXRF.UB0)
    (hRS : HXU06.RS313) (hCF : HXU06.CF91)
    (hOV : HXL3.OldVertexGe3)
    (h6t : HXRF.Thm6_Tw) (hF0 : HXRF.F0Tw) (hD1c : HXRF.D1cTw) (hF1 : HXRF.F1Tw) (hTGe2 : HXRF.CoreTwGe2)
    (hPureT : HXRF.Pure_Tw) : HXT486.PieceLV_refl := by
  have hPure := HXRF.pure_rel_of_split HXRF.unitProof_RhoInv HXRF.unitProof_NLinkStep HXRF.unitProof_DimLowerJL
    HXRF.unitProof_DimStep
  have hOrth : HXRF.CoreOrth := HXU06.u06_rel hRS hCF HXU06.unitProof_ShardConv HXU06.unitProof_DownClosure
    HXU06.unitProof_ThmR HXU06.unitProof_ThmC HXU06.unitProof_ThmO
  have hOb : HXRF.ObetaVertex := obetaVertex_of_ge3 HXRF.unitProof_Rank2Vac hOV
  have hCoreT : HXRF.Core_Tw := HXRF.core_tw_of_split HXRF.unitProof_CoreTwLe0_rel HXRF.unitProof_CoreTwD1_rel
    hF0 hD1c hF1 hTGe2
  exact HXRF.pieceLV_refl_of_frame HXRF.unitProof_R_Ext HXRF.unitProof_NF_Untw HXRF.unitProof_ThmC_Untw
    HXRF.unitProof_Thm6_Untw (HXRF.unitProof_CoreFirst_rel hFG hFD) hOrth HXRF.unitProof_ConvAll
    HXRF.unitProof_CoreNonOrthD1 hOb (HXRF.unitProof_CoreNonOrthOther_rel hGe2) (hPure.1 hUB0) (hPure.2 hUB0)
    HXRF.unitProof_HalfRot_Iso HXRF.unitProof_EndSwap_Ext HXRF.unitProof_NF_Tw HXRF.unitProof_ThmC_Tw h6t hCoreT hPureT

end HXL3

namespace HXRF.T6TWAux

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

theorem PURE (hp : IsPure (piece Q (some F) u δ)) : NFacePure Q F (piece Q (some F) u δ) :=
  fun _ hA _ => U04Aux.dim_pure_link (U04Aux.piece_complex Q F u δ) hp hA

theorem disjoint_A_of_M {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u δ L b) :
    Disjoint τ (Ablk Q F u δ L b) := by
  classical
  exact Finset.disjoint_left.mpr fun a ha hA =>
    (Finset.mem_filter.mp hτ).2 a ha (Finset.mem_filter.mp hA).2

/-- Oldness is tested on exactly the earlier blocks that contain the full negative face.
The equivalence also applies to the empty complementary face. -/
theorem old_link_iff {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u δ L b) :
    τ ∈ Mpblk Q F u δ L tb b ↔
      ∃ b', tb b' < tb b ∧ Ablk Q F u δ L b ∈ Ublk Q F u δ L b' ∧
        τ ∈ link (Ublk Q F u δ L b') (Ablk Q F u δ L b) := by
  classical
  let A := Ablk Q F u δ L b
  have hd := disjoint_A_of_M Q F u δ L b hτ
  constructor
  · intro h
    have hold := (Finset.mem_filter.mp h).2
    obtain ⟨hk,b',hlt,hblk⟩ := Finset.mem_filter.mp hold
    have hu : A ∪ τ ∈ Ublk Q F u δ L b' := Finset.mem_filter.mpr ⟨hk,hblk⟩
    refine ⟨b',hlt,U03Aux.block_down hu Finset.subset_union_left,Finset.mem_filter.mpr
      ⟨U03Aux.block_down hu Finset.subset_union_right,hd,?_⟩⟩
    simpa only [Finset.union_comm] using hu
  · rintro ⟨b', hlt, _, hlink⟩
    have hu : A ∪ τ ∈ Ublk Q F u δ L b' := by
      simpa only [Finset.union_comm] using (Finset.mem_filter.mp hlink).2.2
    obtain ⟨hk,hblk⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hτ,Finset.mem_filter.mpr ⟨hk,b',hlt,hblk⟩⟩

theorem link_in_M : link (Ublk Q F u δ L b) (Ablk Q F u δ L b) ⊆ Mblk Q F u δ L b := by
  classical
  intro τ hτ
  obtain ⟨hU,hdisj,_⟩ := Finset.mem_filter.mp hτ
  apply Finset.mem_filter.mpr
  refine ⟨hU,fun a ha hn => ?_⟩
  apply Finset.disjoint_left.mp hdisj ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ,hU,ha⟩,hn⟩

theorem nfree_pairs (ha : Ablk Q F u δ L b = ∅) :
    Mblk Q F u δ L b = Ublk Q F u δ L b ∧
    Mpblk Q F u δ L tb b = Oblk Q F u δ L tb b := by
  classical
  have hfree : ∀ σ ∈ Ublk Q F u δ L b, ∀ A ∈ σ, ¬ IsNAtom Q F A := by
    intro σ hσ A hA hN
    have : A ∈ Ablk Q F u δ L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ, hσ, hA⟩, hN⟩
    simp [ha] at this
  have hM : Mblk Q F u δ L b = Ublk Q F u δ L b := by
    ext σ
    exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, hfree σ h⟩⟩
  exact ⟨hM, by simp [Mpblk, Oblk, hM, ha]⟩

theorem full_face (hcol : IsColDiag Q δ) (hi : δ * δ = 1) (hn : IsNF Q L u δ)
    {τ} (hτ : τ ∈ Mblk Q F u δ L b) : Ablk Q F u δ L b ∪ τ ∈ Ublk Q F u δ L b := by
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  exact U18Aux.thm_Atw Q F u δ L hcol hi hn ω hw b Finset.Subset.rfl hτ

theorem block_link (hcol : IsColDiag Q δ) (hi : δ * δ = 1) (hn : IsNF Q L u δ) :
    Mblk Q F u δ L b = link (Ublk Q F u δ L b) (Ablk Q F u δ L b) := by
  classical
  apply Finset.Subset.antisymm _ (link_in_M Q F u δ L b)
  intro τ hτ
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, disjoint_A_of_M Q F u δ L b hτ, ?_⟩
  simpa only [Finset.union_comm] using full_face Q F u δ L b hcol hi hn hτ

theorem negative_face (hcol : IsColDiag Q δ) (hi : δ * δ = 1) (hn : IsNF Q L u δ) :
    Ablk Q F u δ L b ∈ piece Q (some F) u δ := by
  classical
  have hU : ∅ ∈ Ublk Q F u δ L b := Finset.mem_filter.mpr
    ⟨(U04Aux.piece_complex Q F u δ).1, 1, Subgroup.one_mem _, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  have hM : ∅ ∈ Mblk Q F u δ L b := Finset.mem_filter.mpr ⟨hU, by simp⟩
  have h := (Finset.mem_filter.mp (full_face Q F u δ L b hcol hi hn hM)).1
  simpa using h

theorem complementary_card_bound (hcol : IsColDiag Q δ) (hi : δ * δ = 1) (hn : IsNF Q L u δ)
    {σ} (hs : σ ∈ Mblk Q F u δ L b) :
    (σ.card : ℤ) ≤ dim (piece Q (some F) u δ) - (Ablk Q F u δ L b).card + 1 := by
  classical
  have hk := (Finset.mem_filter.mp (full_face Q F u δ L b hcol hi hn hs)).1
  have hmax := Finset.le_sup (f := Finset.card) hk
  rw [Finset.card_union_of_disjoint (disjoint_A_of_M Q F u δ L b hs).symm] at hmax
  unfold dim
  omega

theorem homology_below_neg_one {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (n : ℤ) (hn : n < -1) : Subsingleton (homology X n) := by
  haveI : IsEmpty (faces X n) := ⟨fun ⟨s,hs⟩ => by
    have h := (Finset.mem_filter.mp hs).2
    omega⟩
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  funext x
  exact isEmptyElim x

/-- The entire step follows from the lower homology of the joined new faces.
The equivalences here act on relative homology, so an arbitrary order of equal keys is allowed. -/
theorem JOIN {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (U O : ∀ j, Finset (Finset (V j))) (d : Fin r → ℤ)
    (hcol : IsColDiag Q δ) (hi : δ * δ = 1) (hn : IsNF Q L u δ)
    (hp : IsPure (piece Q (some F) u δ))
    (hd : dim (link (piece Q (some F) u δ) (Ablk Q F u δ L b)) = (∑ j, (d j + 1)) - 1)
    (hU : ∀ j, IsComplex (U j)) (hO : ∀ j, O j = ∅ ∨ IsComplex (O j))
    (hsub : ∀ j, O j ⊆ U j)
    (hfac : ∀ j, StepGood (U j) (O j) (d j))
    (hiso : ∀ i : ℤ, Nonempty (relHomology (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b) i ≃ₗ[ℤ]
      homology (F18.joinF (fun j => U j \ O j)) i)) :
    StepGood (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b)
      (dim (piece Q (some F) u δ) - (Ablk Q F u δ L b).card) := by
  rw [U04Aux.dim_pure_link (U04Aux.piece_complex Q F u δ) hp (negative_face Q F u δ L b hcol hi hn)] at hd
  apply (U04Aux.step_iff_below _ _ _ (fun _ hs => complementary_card_bound Q F u δ L b hcol hi hn hs)).2
  intro i hi'
  haveI := U04Aux.joinFamily_below U O d hU hO hsub (fun j k hk => (hfac j).1 k hk.ne)
    i (hi'.trans_eq hd)
  exact (Classical.choice (hiso i)).injective.subsingleton

noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M
noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

theorem form_nonneg {a x : Q.B →₀ ℝ} (ha : F8.IsNonneg a)
    (hx : x ∈ F8.closedChamber Q.M) : 0 ≤ form Q a x := by
  change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M a x
  rw [F8.CH.form_eq_sum]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hx k))

theorem form_move (g : Q.G) (a b : Q.B →₀ ℝ) :
    form Q (vec Q g⁻¹ a) b = form Q a (vec Q g b) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs g (vec Q g⁻¹ a) b
  change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs g
    (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ a)) (vec Q g b) = _ at h
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

theorem vec_mul (g h : Q.G) (v : Q.B →₀ ℝ) :
    vec Q (g*h) v = vec Q g (vec Q h v) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h v

theorem vec_inv (g : Q.G) (v : Q.B →₀ ℝ) : vec Q g⁻¹ (vec Q g v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply Q.cs g v

/-- A common label stabilizer producing a shorter frame places the whole face in an earlier block. -/
theorem old_of_shorter_frame {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u δ L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (v : Q.G) (hlen : Q.cs.length (z * v) < Q.cs.length z)
    (hfix : ∀ A ∈ σ, ∀ x ∈ A.val,
      grp Q (cw Q * v * (cw Q)⁻¹) (xv Q.chi x.root) = xv Q.chi x.root) :
    σ ∈ Kbefore Q F u δ L tb b := by
  classical
  let b' := z * v * (cw Q)⁻¹
  have hle : kap Q L b' ≤ Q.cs.length (z * v) := by
    apply Nat.sInf_le
    exact ⟨1, (F16.parabolic Q.cs ↑L).one_mem, by simp [b', mul_assoc]⟩
  have ht : tb b' < tb b := ho.2 _ _ (hle.trans_lt (hlen.trans_eq hz.2))
  obtain ⟨hpiece, g, hg, hsheet⟩ := Finset.mem_filter.mp hs
  obtain ⟨g₀, hg₀, hz₀⟩ := hz.1
  refine Finset.mem_filter.mpr ⟨hpiece, b', ht, g * g₀⁻¹,
    (F16.parabolic Q.cs ↑L).mul_mem hg ((F16.parabolic Q.cs ↑L).inv_mem hg₀), ?_⟩
  have hword : g * g₀⁻¹ * b' = (g * b) * (cw Q * v * (cw Q)⁻¹) := by
    simp [b', hz₀, mul_assoc]
  intro A hA x hx
  rw [hword]
  change x.pt = F16.CoxeterSystem.geometricRepresentation Q.cs _ _
  rw [map_mul]
  change x.pt = grp Q (g * b) (grp Q (cw Q * v * (cw Q)⁻¹) (xv Q.chi x.root))
  rw [hfix A hA x hx]
  exact hsheet A hA x hx

theorem old_of_orthogonal_inversion {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u δ L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (w : Q.G) (k : Q.B) (hp : F8.IsNonneg (grp Q w (simpleRoot k)))
    (hn : F8.IsNonpos (grp Q z (grp Q w (simpleRoot k))))
    (hortho : ∀ a ∈ σ, ∀ x ∈ a.val,
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot k)) (lam Q x.root) = 0) :
    σ ∈ Kbefore Q F u δ L tb b := by
  apply old_of_shorter_frame Q F u δ L tb b z hs ho hz (w * Q.cs.simple k * w⁻¹)
    (U04Aux.reflection_shortens Q z w k hp hn)
  intro a ha x hx
  have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  have hf : grp Q (w * Q.cs.simple k * w⁻¹) (lam Q x.root) = lam Q x.root := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_conj_apply]
    have hh := hortho a ha x hx
    unfold grp at hh
    rw [hh]
    simp
  have hh := (F49.OptStab.fix_conj_iff Q.cs (cw Q) (w * Q.cs.simple k * w⁻¹) (xv Q.chi x.root)).2 hf
  simpa only [grp,hc] using hh

theorem stabilizer_weight_le (U : Submodule ℝ (Q.B →₀ ℝ)) (q : Q.B →₀ ℝ)
    (g : Q.G) (hg : ∀ x ∈ U, vec Q g x = x)
    (hcone : ∀ r ∈ positiveRoots Q.cs, (∀ x ∈ U, form Q r x = 0) → 0 ≤ form Q r q)
    (ω : Q.B → Q.B →₀ ℝ)
    (hw : ∀ i j, form Q (simpleRoot j) (ω i) = if j = i then 1 else 0) (i : Q.B) :
    form Q (vec Q g q) (ω i) ≤ form Q q (ω i) := by
  obtain ⟨a,ha,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  apply U04Aux.stabilizer_pairing_le Q a (ω i) q g (hg a ha)
  have H (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) (hra : form Q r a = 0) :
      0 ≤ form Q r (ω i) * form Q r q := by
    apply mul_nonneg
    · rw [F44.Orth.form_weight hw]
      exact hr.2 i
    · apply hcone r hr
      obtain ⟨w,j,he⟩ := hr.1
      let t := w * Q.cs.simple j * w⁻¹
      have hact (x : Q.B →₀ ℝ) : vec Q t x = x - (2 * form Q r x) • r := by
        change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple j*w⁻¹) _ = _
        rw [F16.Glue.geometricRepresentation_conj_apply,he]
      have hh := hgen t ⟨w,j,rfl⟩ (by change vec Q t a = a; rw [hact,hra]; simp)
      intro x hx
      have he' := hh x hx
      change vec Q t x = x at he'
      rw [hact,sub_eq_self] at he'
      have hmul := (smul_eq_zero.mp he').resolve_right (F16.Glue.root_ne_zero Q.cs hr.1)
      linarith
  intro r hr h0
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with hrp | hrn
  · exact H _ ⟨hr,hrp⟩ h0
  · have hneg : -r ∈ positiveRoots Q.cs :=
      ⟨(F8.neg_mem_roots_iff Q.cs r).2 hr,fun j => neg_nonneg.mpr (hrn j)⟩
    have hh := H _ hneg (by simp [form,h0,show F16.CoxeterMatrix.geometricForm Q.M r a = 0 from h0])
    simpa only [form,map_neg,LinearMap.neg_apply,neg_mul_neg] using hh

theorem descent_pairing_neg (hz : IsBlockMin Q L b z) {k : Q.B} (hk : DR Q z k)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    form Q (simpleRoot k) (vec Q z⁻¹ E) < 0 := by
  have he : form Q (vec Q z (simpleRoot k)) E = form Q (simpleRoot k) (vec Q z⁻¹ E) := by
    simpa only [inv_inv] using form_move Q z⁻¹ (simpleRoot k) E
  rw [← he]
  have hh := F8.CH.form_nonpos_of_isNonpos (F8.nonpos_of_length_gt Q.cs z k hk) hc
  refine lt_of_le_of_ne hh ?_
  intro hzero
  let t := z * Q.cs.simple k * z⁻¹
  have ht : t ∈ parabolic Q.cs ↑L := (hE t).mp (by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (z*Q.cs.simple k*z⁻¹) E = E
    rw [F16.Glue.geometricRepresentation_conj_apply]
    unfold form vec grp at hzero
    rw [hzero]; simp)
  obtain ⟨g,hg,heq⟩ := hz.1
  have ht' : t*g ∈ parabolic Q.cs ↑L := (parabolic Q.cs ↑L).mul_mem ht hg
  have hle : kap Q L b ≤ Q.cs.length (z*Q.cs.simple k) := by
    apply Nat.sInf_le
    refine ⟨t*g,ht',?_⟩
    have he' : t*g*b*cw Q = z*Q.cs.simple k := by
      calc t*g*b*cw Q = t*z := by rw [heq]; group
           _ = _ := by dsimp [t]; group
    rw [he']
  change Q.cs.length (z*Q.cs.simple k) < Q.cs.length z at hk
  rw [← hz.2] at hle
  omega

noncomputable def labelSpan (σ : Finset (AtomOf (CPFVtx Q.B))) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ {y | ∃ a ∈ σ, ∃ x ∈ a.val, lam Q x.root = y}

theorem fix_labels_span {σ : Finset (AtomOf (CPFVtx Q.B))} {g : Q.G}
    (h : ∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) :
    ∀ v ∈ labelSpan Q σ, vec Q g v = v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,y,hy,rfl⟩ := hx
    exact h a ha y hy
  | zero => exact map_zero _
  | add x y _ _ hx hy => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | smul c x _ hx => exact (map_smul _ _ _).trans (congrArg (c • ·) hx)

def chamberOn (U : Submodule ℝ (Q.B →₀ ℝ)) (q : Q.B →₀ ℝ) : Prop :=
  ∀ r ∈ positiveRoots Q.cs, (∀ x ∈ U, form Q r x = 0) → 0 ≤ form Q r q

theorem new_chamber (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hu : σ ∈ Ublk Q F u δ L b) (hnew : σ ∉ Kbefore Q F u δ L tb b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M) : chamberOn Q (labelSpan Q σ) (vec Q z⁻¹ E) := by
  intro r hr horth
  obtain ⟨w,i,he⟩ := hr.1
  have hzr := F16.Glue.geometricRepresentation_mem_roots Q.cs z hr.1
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hzr).1 with hp | hn
  · have he' := form_move Q z⁻¹ r E
    rw [inv_inv] at he'
    exact he' ▸ form_nonneg Q hp hc
  · apply False.elim
    apply hnew
    apply old_of_orthogonal_inversion Q F u δ L tb b z hu ho hz w i
    · change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i))
      rw [he]
      exact hr.2
    · change F8.IsNonpos (grp Q z (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i)))
      rwa [he]
    · intro a ha x hx
      change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs w (simpleRoot i)) _ = 0
      rw [he]
      exact horth _ (Submodule.subset_span (show lam Q x.root ∈ {y | ∃ a ∈ σ, ∃ v ∈ a.val, lam Q v.root = y}
        from ⟨a,ha,x,hx,rfl⟩))

theorem chamber_unique {U : Submodule ℝ (Q.B →₀ ℝ)} {q q' : Q.B →₀ ℝ}
    {g : Q.G} (hg : ∀ x ∈ U, vec Q g x = x) (h : q' = vec Q g q)
    (hq : chamberOn Q U q) (hq' : chamberOn Q U q') : q' = q := by
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hginv (x) (hx : x ∈ U) : vec Q g⁻¹ x = x := by
    have hh := vec_inv Q g x
    rwa [hg x hx] at hh
  have h' : vec Q g⁻¹ q' = q := by rw [h,vec_inv]
  ext i
  have h₁ := stabilizer_weight_le Q U q g hg hq ω hw i
  have h₂ := stabilizer_weight_le Q U q' g⁻¹ hginv hq' ω hw i
  rw [← h] at h₁
  rw [h'] at h₂
  change F16.CoxeterMatrix.geometricForm Q.M q' (ω i) ≤ F16.CoxeterMatrix.geometricForm Q.M q (ω i) at h₁
  change F16.CoxeterMatrix.geometricForm Q.M q (ω i) ≤ F16.CoxeterMatrix.geometricForm Q.M q' (ω i) at h₂
  simpa only [F44.Orth.form_weight hw] using le_antisymm h₁ h₂

theorem exists_min_frame : ∃ z, IsBlockMin Q L b z := by
  let S : Set ℕ := {n | ∃ g ∈ parabolic Q.cs ↑L, Q.cs.length (g*b*cw Q) = n}
  have hS : S.Nonempty := ⟨_,1,(parabolic Q.cs ↑L).one_mem,rfl⟩
  obtain ⟨g,hg,hl⟩ := Nat.sInf_mem hS
  exact ⟨_,⟨g,hg,rfl⟩,hl⟩

theorem sheet_vector {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L)
    (hz : IsBlockMin Q L b z) (E : Q.B →₀ ℝ) (hE : ∀ h ∈ parabolic Q.cs ↑L, vec Q h E = E) :
    vec Q z⁻¹ E = vec Q (g*b*cw Q)⁻¹ E := by
  obtain ⟨h,hh,rfl⟩ := hz.1
  simp only [mul_inv_rev,vec_mul,hE g⁻¹ ((parabolic Q.cs ↑L).inv_mem hg),hE h⁻¹ ((parabolic Q.cs ↑L).inv_mem hh)]

/-- Newness is independent of ties in the block order. It says precisely that
the transverse vector lies in the chamber for the roots orthogonal to the face labels. -/
theorem new_iff_chamber (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u δ L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M) (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    σ ∉ Kbefore Q F u δ L tb b ↔ chamberOn Q (labelSpan Q σ) (vec Q z⁻¹ E) := by
  classical
  refine ⟨fun h => new_chamber Q F u δ L tb b z ho hz hσ h E hc,?_⟩
  intro hdom hold
  let pool := @Finset.univ Q.G (Fintype.ofFinite Q.G)
  have hm (g : Q.G) : g ∈ pool := @Finset.mem_univ Q.G (Fintype.ofFinite Q.G) g
  let blocks := pool.filter (fun v => σ ∈ Ublk Q F u δ L v)
  have hne : blocks.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hm _,hσ⟩⟩
  obtain ⟨b',hb',hmin⟩ := Finset.exists_min_image blocks tb hne
  have hσ' : σ ∈ Ublk Q F u δ L b' := (Finset.mem_filter.mp hb').2
  have hearly : tb b' < tb b := by
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp hold
    exact (hmin _ (Finset.mem_filter.mpr ⟨hm _,Finset.mem_filter.mpr ⟨hk,hB⟩⟩)).trans_lt hw
  have hnew : σ ∉ Kbefore Q F u δ L tb b' := by
    intro hh
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp hh
    exact (not_lt_of_ge (hmin _ (Finset.mem_filter.mpr ⟨hm _,Finset.mem_filter.mpr ⟨hk,hB⟩⟩))) hw
  obtain ⟨z',hz'⟩ := exists_min_frame Q L b'
  have hdom' := new_chamber Q F u δ L tb b' z' ho hz' hσ' hnew E hc
  obtain ⟨_,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  obtain ⟨_,g',hg',hs'⟩ := Finset.mem_filter.mp hσ'
  let s := g*b*cw Q
  let s' := g'*b'*cw Q
  have hq := sheet_vector Q L b z hg hz E (fun v hv => (hE v).2 hv)
  have hq' := sheet_vector Q L b' z' hg' hz' E (fun v hv => (hE v).2 hv)
  change vec Q z⁻¹ E = vec Q s⁻¹ E at hq
  change vec Q z'⁻¹ E = vec Q s'⁻¹ E at hq'
  rw [hq] at hdom
  rw [hq'] at hdom'
  let t := s'⁻¹*s
  have hcc : cw Q*cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hshift (k : Q.G) (a : Q.B →₀ ℝ) : vec Q (k*cw Q) (lam Q a) = vec Q k (xv Q.chi a) := by
    change vec Q (k*cw Q) (vec Q (cw Q) _) = _
    rw [← vec_mul,mul_assoc,hcc,mul_one]
  have ht : ∀ a ∈ σ, ∀ x ∈ a.val, vec Q t (lam Q x.root) = lam Q x.root := by
    intro a ha x hx
    have he : vec Q s (lam Q x.root) = vec Q s' (lam Q x.root) :=
      (hshift _ _).trans ((hs a ha x hx).symm.trans ((hs' a ha x hx).trans (hshift _ _).symm))
    dsimp only [t]
    rw [vec_mul,he,vec_inv]
  have heq : vec Q s'⁻¹ E = vec Q t (vec Q s⁻¹ E) := by
    rw [← vec_mul,show t*s⁻¹ = s'⁻¹ by dsimp [t]; group]
  have hsame := chamber_unique Q (fix_labels_span Q ht) heq hdom hdom'
  have hfix : vec Q (s'*s⁻¹) E = E := by
    rw [vec_mul,← hsame]
    exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs s' E
  let P := parabolic Q.cs (↑L : Set Q.B)
  have hsg := (hE _).1 hfix
  have hgrp : b'*b⁻¹ = g'⁻¹*(s'*s⁻¹)*g := by dsimp [s',s]; group
  have hb : tb b = tb b' := (ho.1 _ _).2 (by rw [hgrp]; exact P.mul_mem (P.mul_mem (P.inv_mem hg') hsg) hg)
  omega

/-- Newness is equivalent to coordinatewise maximality in the pointwise
stabilizer orbit of the face labels. This version compares product blocks
without making any choice of an ordering of ties. -/
theorem new_iff_stabilizer_max (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u δ L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    let q := vec Q z⁻¹ E
    σ ∉ Kbefore Q F u δ L tb b ↔
      ∀ g : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g q) i ≤ q i := by
  classical
  let q := vec Q z⁻¹ E
  dsimp only
  rw [new_iff_chamber Q F u δ L tb b z ho hz hσ E hc hE]
  constructor
  · intro h g hg i
    obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
    have hs := stabilizer_weight_le Q (labelSpan Q σ) q g (fix_labels_span Q hg) h ω hw i
    change F16.CoxeterMatrix.geometricForm Q.M (vec Q g q) (ω i) ≤
      F16.CoxeterMatrix.geometricForm Q.M q (ω i) at hs
    simpa only [F44.Orth.form_weight hw] using hs
  · intro hm r hr hrow
    obtain ⟨w,k,he⟩ := hr.1
    let g := w*Q.cs.simple k*w⁻¹
    have ha (x : Q.B →₀ ℝ) : vec Q g x = x - (2 * form Q r x) • r := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple k*w⁻¹) _ = _
      rw [F16.Glue.geometricRepresentation_conj_apply,he]
    have hg : ∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root := by
      intro a h x hx
      have hr₀ := hrow (lam Q x.root) (Submodule.subset_span (show lam Q x.root ∈
        {y | ∃ b ∈ σ, ∃ v ∈ b.val, lam Q v.root = y} from ⟨a,h,x,hx,rfl⟩))
      rw [ha,hr₀]
      simp
    obtain ⟨i,hi⟩ : ∃ i, 0 < r i := by
      by_contra! h
      exact F16.Glue.root_ne_zero Q.cs hr.1 (Finsupp.ext (fun i =>
        le_antisymm (h i) (hr.2 i)))
    have h := hm g hg i
    change (vec Q g q) i ≤ q i at h
    rw [ha] at h
    change q i - (2 * form Q r q) * r i ≤ q i at h
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos (show 2 * form Q r q < 0 by linarith) hi]

open U18Aux in
theorem B_sheet_action (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    {τ} (hτ : τ ∈ Mblk Q F u δ L b) {g : Q.G} (hτsheet : InSheet Q (g * b) τ)
    {B_at} (hB : B_at ∈ τ) {y} (hy : y ∈ B_at.val) :
    let z := g * b * cw Q
    pLin Q u δ (grp Q z (lam Q y.root)) = grp Q z (grp Q (cJ Q F) (dlin Q δ (lam Q y.root))) := by
  classical
  have hBverts := mem_piece_sub_verts (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hB
  have hBN := (Finset.mem_filter.mp hτ).2 B_at hB
  obtain ⟨hyB_notN, hTy_eq, _, _⟩ := (atom_two_step Q F u δ hcol hinv hBverts).2 hBN y hy
  have hTy_mem : pieceT Q (some F) u δ y ∈ B_at.val := by
    rw [← (verts_piece_sub_cpf Q F u δ hBverts).2.2.1]
    exact Finset.mem_image_of_mem _ hy
  have hcw2 : ∀ v, grp Q (cw Q) (grp Q (cw Q) v) = v := fun v => by
    simp only [grp, cw, ← F16.Glue.geometricRepresentation_mul_apply,
      F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply]
  let z : Q.G := g * b * cw Q
  have hz_pt : ∀ v : CPFVtx Q.B, v.pt = grp Q (g * b) (xv Q.chi v.root) →
      v.pt = grp Q z (lam Q v.root) := fun v hv => by
    rw [hv]
    calc grp Q (g * b) (xv Q.chi v.root)
        = grp Q (g * b) (grp Q (cw Q) (grp Q (cw Q) (xv Q.chi v.root))) := by rw [hcw2]
      _ = grp Q z (lam Q v.root) := by
          simp only [z, grp, lam, cw, F16.Glue.geometricRepresentation_mul_apply, mul_assoc]
  have hy_pt : y.pt = grp Q z (lam Q y.root) := hz_pt y (hτsheet B_at hB y hy)
  have hTy_pt : (pieceT Q (some F) u δ y).pt = grp Q z (lam Q (Fphi Q F (dlin Q δ y.root))) := by
    have h1 := hz_pt _ (hτsheet B_at hB _ hTy_mem)
    have hrt : (pieceT Q (some F) u δ y).root = Fphi Q F (dlin Q δ y.root) :=
      congrArg CPFVtx.root hTy_eq
    rw [hrt] at h1
    exact h1
  have hp_y : -pLin Q u δ y.pt = grp Q z (lam Q (Fphi Q F (dlin Q δ y.root))) := by
    have := congrArg CPFVtx.pt hTy_eq
    exact this.symm.trans hTy_pt
  have hy_aPos : y.root ∈ aPos Q.cs := by
    have hBcpf := (verts_piece_sub_cpf Q F u δ hBverts).1
    have hys : {y} ∈ cpf Q.cs Q.chi :=
      (F16.cpf_isComplex Q.cs Q.chi).2 B_at.val hBcpf {y} (Finset.singleton_subset_iff.mpr hy)
    exact ((F16.singleton_mem_cpf Q.cs Q.chi y).mp hys).1
  have hdy_aPos : dlin Q δ y.root ∈ aPos Q.cs :=
    F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs δ (fun i j => (hcol.1 i j).symm) y.root hy_aPos
  have hdy_notN : ¬ ∃ j, InJ Q F j ∧ dlin Q δ y.root = -simpleRoot j := by
    rintro ⟨j, hj, hdj⟩
    apply hyB_notN
    refine ⟨δ j, by simp only [InJ] at hj ⊢; rw [hcol.2, hj], ?_⟩
    have := congrArg (dlin Q δ) hdj
    rw [dlin_dlin Q δ hinv, map_neg] at this
    simpa [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single] using this
  rw [lam_Fphi_B Q F hdy_aPos hdy_notN, ← dlin_lam Q δ hcol, map_neg, hy_pt] at hp_y
  exact neg_injective hp_y

theorem dlin_eL (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hn : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hw : F8.IsFundamentalWeights Q.M ω) :
    dlin Q δ (U18Aux.eL Q L ω) = U18Aux.eL Q L ω := by
  classical
  unfold U18Aux.eL
  rw [map_sum]
  apply Finset.sum_bij' (fun i _ => δ i) (fun i _ => δ i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hi).2 ((hn.1 i).mpr h)⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hi).2 ((hn.1 i).mpr h)⟩
  · intro i _; exact U18Aux.perm_inv_apply δ hinv i
  · intro i _; exact U18Aux.perm_inv_apply δ hinv i
  · intro i _; exact U18Aux.dlin_omega Q δ hcol hinv ω hw i

/-- On an N-free face a pointwise label stabilizer takes the transverse vector
to the diagram image of its colour reflection. -/
theorem B_stabilizer (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hn : IsNF Q L u δ)
    (hz : IsBlockMin Q L b z) {τ} (hτ : τ ∈ Mblk Q F u δ L b)
    (E : Q.B →₀ ℝ) (hE : ∀ g ∈ parabolic Q.cs ↑L, grp Q g E = E) (hd : dlin Q δ E = E) :
    let q := grp Q z⁻¹ E
    ∃ t : Q.G, (∀ a ∈ τ, ∀ x ∈ a.val, grp Q t (lam Q x.root) = lam Q x.root) ∧
      grp Q t q = dlin Q δ (grp Q (U18Aux.cJ Q F) q) := by
  classical
  obtain ⟨_,g,hg,hsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1
  let p := g * b * cw Q
  let D := U17Aux.dGrp Q δ hcol
  let m := p⁻¹ * u * D p
  let c := U18Aux.cJ Q F
  have hc : c * c = 1 := by cases F <;> exact F44.Bridge.prod_mul_self Q.cs Q.chi _
  have hcon (x : Q.B →₀ ℝ) :
      grp Q m (dlin Q δ x) = grp Q p⁻¹ (pLin Q u δ (grp Q p x)) :=
    U17Aux.pLin_conj Q δ hcol u p x
  have hD (w : Q.G) (x : Q.B →₀ ℝ) :
      grp Q (D w) x = dlin Q δ (grp Q w (dlin Q δ x)) := by
    simpa only [U18Aux.dlin_dlin Q δ hinv] using U17Aux.grp_dGrp_dlin Q δ hcol w (dlin Q δ x)
  intro q
  refine ⟨D (c*m), ?_, ?_⟩
  · intro a ha x hx
    have h := B_sheet_action Q F u δ L b hcol hinv hτ hsh ha hx
    change pLin Q u δ (grp Q p (lam Q x.root)) = grp Q p (grp Q c (dlin Q δ (lam Q x.root))) at h
    rw [hD, U03Aux.grp_mul, hcon, h, ← U03Aux.grp_mul Q p⁻¹ p, inv_mul_cancel,
      U03Aux.grp_one, ← U03Aux.grp_mul, hc, U03Aux.grp_one]
    exact U18Aux.dlin_dlin Q δ hinv (lam Q x.root)
  · have hq : q = grp Q p⁻¹ E := sheet_vector Q L b z hg hz E hE
    have hp : grp Q p q = E := by rw [hq]; exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs p E
    have hu : pLin Q u δ E = E := by
      change grp Q u (dlin Q δ E) = E
      rw [hd, hE u hn.2.1]
    rw [hD, U03Aux.grp_mul, hcon, hp, hu, ← hq]

theorem B_old_of_J_descent (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hn : IsNF Q L u δ)
    (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hj : JDescent Q F δ z)
    {τ} (hτ : τ ∈ Mblk Q F u δ L b) : τ ∈ Kbefore Q F u δ L tb b := by
  classical
  by_contra hnew
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let E := U18Aux.eL Q L ω
  let q := grp Q z⁻¹ E
  obtain ⟨hc,_,hE⟩ := U18Aux.eL_mem_closedChamber Q L ω hw
  obtain ⟨t,ht,htq⟩ := B_stabilizer Q F u δ L b z hcol hinv hn hz hτ E (fun g hg => (hE g).2 hg)
    (dlin_eL Q u δ L hcol hinv hn ω hw)
  have hmax := (new_iff_stabilizer_max Q F u δ L tb b z ho hz (Finset.mem_filter.mp hτ).1 E hc hE).1 hnew t ht
  obtain ⟨k,hk,h1,h2⟩ := hj
  have hd1 := descent_pairing_neg Q L b z hz h1 E hc hE
  have hd2 := descent_pairing_neg Q L b z hz h2 E hc hE
  let c := U18Aux.cJ Q F
  have hsq : c*c = 1 := by cases F <;> exact F44.Bridge.prod_mul_self Q.cs Q.chi _
  have hbound (i : Q.B) (hi : InJ Q F i) :
      form Q q (ω i) - 2 * form Q (simpleRoot i) q ≤ form Q q (ω (δ i)) := by
    have h : form Q (dlin Q δ (grp Q c q)) (ω (δ i)) ≤ form Q q (ω (δ i)) := by
      rw [← htq]
      simpa only [form,F44.Orth.form_weight hw] using hmax (δ i)
    rw [← U18Aux.dlin_omega Q δ hcol hinv ω hw i] at h
    change F16.CoxeterMatrix.geometricForm Q.M (dlin Q δ _) (dlin Q δ _) ≤ _ at h
    rw [U18Aux.form_dlin_dlin Q δ hcol] at h
    have hself := F44.Orth.form_selfAdj Q.cs hsq q (ω i)
    have hcw : grp Q c (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
      cases F <;> exact F44.Orth.prod_weight_eq Q.cs Q.chi hw hi
    change form Q (grp Q c q) (ω i) = form Q q (grp Q c (ω i)) at hself
    change form Q (grp Q c q) (ω i) ≤ _ at h
    rw [hself,hcw,map_sub,map_smul,smul_eq_mul] at h
    rwa [show form Q q (simpleRoot i) = form Q (simpleRoot i) q from F16.Glue.geometricForm_comm _ _, U18Aux.dlin_omega Q δ hcol hinv ω hw i] at h
  have h3 := hbound k hk
  have h4 := hbound (δ k) (by simpa only [InJ,hcol.2] using hk)
  rw [U18Aux.perm_inv_apply δ hinv] at h4
  change form Q (simpleRoot k) q < 0 at hd1
  change form Q (simpleRoot (δ k)) q < 0 at hd2
  linarith

theorem mixed_nfree_step {n : ℕ} (hQ : Fintype.card Q.B ≤ n)
    (hc : CoreAllUpTo n) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (hn : IsNF Q L u δ) (hm : Mixed Q u δ) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hA : Ablk Q F u δ L b = ∅) : CoreAt Q F u δ L tb b := by
  classical
  by_cases hj : JDescent Q F δ z
  · have hM := (nfree_pairs Q F u δ L tb b hA).1
    have he : Oblk Q F u δ L tb b = Ublk Q F u δ L b := by
      apply Finset.Subset.antisymm (Finset.filter_subset _ _)
      intro τ hτ
      exact Finset.mem_filter.mpr ⟨hτ,B_old_of_J_descent Q F u δ L tb b z hcol hinv hn ho hz hj (hM.symm ▸ hτ)⟩
    unfold CoreAt
    rw [he]
    exact U04Aux.equal_step _ _
  · exact hc Q F u δ L hQ hcol hinv hn hm tb ho b z hz ⟨hA,hj⟩ trivial

theorem EMPTYA {n : ℕ} (hQ : Fintype.card Q.B ≤ n)
    (hc : CoreAllUpTo n) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    (hn : IsNF Q L u δ) (hm : Mixed Q u δ) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hA : Ablk Q F u δ L b = ∅) :
    StepGood (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b)
      (dim (piece Q (some F) u δ) - (Ablk Q F u δ L b).card) := by
  obtain ⟨hM,hO⟩ := nfree_pairs Q F u δ L tb b hA
  simpa only [CoreAt,hM,hO,hA,Finset.card_empty,Nat.cast_zero,sub_zero] using
    mixed_nfree_step Q F u δ L tb b z hQ hc hcol hinv hn hm ho hz hA

theorem negative_link (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) :
    link (piece Q (some F) u δ) (Ablk Q F u δ L b) =
    orbitC (link (cpf Q.cs Q.chi) ((Ablk Q F u δ L b).biUnion AtomOf.val)) (pieceT Q (some F) u δ) :=
  F43.link_orbitC _ _ (F16.cpf_isComplex Q.cs Q.chi) _ (negative_face Q F u δ L b hδ h2 hnf)

noncomputable abbrev underlying (σ : Finset (AtomOf (CPFVtx Q.B))) := σ.biUnion AtomOf.val

theorem sheet_at {s : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : InSheet Q s σ)
    {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) : x.pt = grp Q s (xv Q.chi x.root) := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  exact hs a ha _ hx

theorem cpf_union {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u δ) :
    underlying Q σ ∈ cpf Q.cs Q.chi := by
  classical
  exact (Finset.mem_filter.mp hk).2

noncomputable def negativeTypes : Finset Q.B := by
  classical
  exact Finset.univ.filter (fun i => ∃ A ∈ Ablk Q F u δ L b, HasType Q A i)

theorem mem_negativeTypes (i : Q.B) :
    i ∈ negativeTypes Q F u δ L b ↔ ∃ A ∈ Ablk Q F u δ L b, HasType Q A i := by
  classical
  simp [negativeTypes]

theorem neg_simple_inj {i j : Q.B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  by_contra hij
  have hh := congrArg (fun v : Q.B →₀ ℝ => v i) (neg_injective h)
  simp [simpleRoot, Ne.symm hij] at hh

noncomputable abbrev standardNegative (i : Q.B) : CPFVtx Q.B := ⟨-simpleRoot i,xv Q.chi (-simpleRoot i)⟩

theorem in_stab_negative {I : Finset Q.B} {h : Q.G} :
    h ∈ stabF Q.cs (I.image (standardNegative Q)) ↔
      ∀ i ∈ I, grp Q h (xv Q.chi (-simpleRoot i)) = xv Q.chi (-simpleRoot i) := by
  classical
  change (I.image (standardNegative Q)).image (act Q.cs h) = I.image (standardNegative Q) ↔ _
  constructor
  · intro he i hi
    have hx := Finset.mem_image_of_mem (act Q.cs h) (Finset.mem_image_of_mem (standardNegative Q) hi)
    rw [he] at hx
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hx
    have hji : j = i := neg_simple_inj Q (congrArg CPFVtx.root hij)
    subst j
    exact (congrArg CPFVtx.pt hij).symm
  · intro hf
    have hfix (x) (hx : x ∈ I.image (standardNegative Q)) : act Q.cs h x = x := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact congrArg (CPFVtx.mk (-simpleRoot i)) (hf i hi)
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rwa [hfix _ hy]
    · intro hx
      exact Finset.mem_image.mpr ⟨x,hx,hfix x hx⟩

theorem all_negative_sheets (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ)
    {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L) : InSheet Q (g*b) (Ablk Q F u δ L b) := by
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  exact fun A hA => U18Aux.inSheet_Ablk Q F u δ L hδ h2 hnf ω hw b hA hg A (Finset.mem_singleton_self A)

theorem base_sheet (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) :
    InSheet Q b (Ablk Q F u δ L b) := by
  simpa only [one_mul] using all_negative_sheets Q F u δ L b hδ h2 hnf (Subgroup.one_mem _)

theorem type_stable (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (i : Q.B) :
    i ∈ negativeTypes Q F u δ L b ↔ δ i ∈ negativeTypes Q F u δ L b := by
  classical
  have hf (i : Q.B) (hi : i ∈ negativeTypes Q F u δ L b) : δ i ∈ negativeTypes Q F u δ L b := by
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u δ L b i).mp hi
    obtain ⟨s,hs,has⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
    have hv := U18Aux.mem_piece_sub_verts (Finset.mem_filter.mp hs).1 has
    obtain ⟨k,_,hroot,hact,_,_⟩ := (U18Aux.atom_two_step Q F u δ hδ h2 hv).1 (Finset.mem_filter.mp ha).2 x hx
    have hki := neg_simple_inj Q (hroot.symm.trans hr)
    subst k
    refine (mem_negativeTypes Q F u δ L b _).mpr ⟨a,ha,pieceT Q (some F) u δ x,?_,congrArg CPFVtx.root hact⟩
    rw [← (U18Aux.verts_piece_sub_cpf Q F u δ hv).2.2.1]
    exact Finset.mem_image_of_mem _ hx
  exact ⟨hf i,fun h => U18Aux.perm_inv_apply δ h2 i ▸ hf (δ i) h⟩

/-- The complement carries the restricted diagram involution. -/
noncomputable def complementPerm (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) :
    Equiv.Perm ↥(Finset.univ \ negativeTypes Q F u δ L b) := by
  classical
  let e (x : ↥(Finset.univ \ negativeTypes Q F u δ L b)) : ↥(Finset.univ \ negativeTypes Q F u δ L b) :=
    ⟨δ x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp x.property).2
      ((type_stable Q F u δ L b hδ h2 x).mpr h)⟩⟩
  have hh (x) : e (e x) = x := Subtype.ext (U18Aux.perm_inv_apply δ h2 x.val)
  exact ⟨e,e,hh,hh⟩

theorem blocks_over_negative (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (b' : Q.G) :
    Ablk Q F u δ L b ∈ Ublk Q F u δ L b' ↔
    ∃ g ∈ parabolic Q.cs ↑L, ∃ h ∈ stabF Q.cs ((negativeTypes Q F u δ L b).image (standardNegative Q)),
      b' = g * b * h := by
  classical
  have hs := base_sheet Q F u δ L b hδ h2 hnf
  let P := parabolic Q.cs (↑L : Set Q.B)
  constructor
  · intro ha
    obtain ⟨_,g,hg,hs'⟩ := Finset.mem_filter.mp ha
    refine ⟨g⁻¹,P.inv_mem hg,b⁻¹*(g*b'),(in_stab_negative Q).2 ?_,by group⟩
    intro i hi
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u δ L b i).1 hi
    have he := (hs' a ha x hx).symm.trans (hs a ha x hx)
    rw [hr] at he
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_mul_apply]
    change grp Q b⁻¹ (grp Q (g*b') _) = _
    rw [he]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs _ _
  · rintro ⟨g,hg,h,hh,rfl⟩
    refine Finset.mem_filter.mpr ⟨negative_face Q F u δ L b hδ h2 hnf,g⁻¹,P.inv_mem hg,?_⟩
    have hcancel : g⁻¹ * (g*b*h) = b*h := by group
    intro a ha x hx
    obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hi := (mem_negativeTypes Q F u δ L b i).2 ⟨a,ha,x,hx,hr⟩
    rw [hcancel, hs a ha x hx,hr]
    change _ = F16.CoxeterSystem.geometricRepresentation Q.cs (b*h) _
    rw [F16.Glue.geometricRepresentation_mul_apply]
    change _ = grp Q b (grp Q h _)
    rw [(in_stab_negative Q).1 hh i hi]

theorem negative_double_coset (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (b' : Q.G) :
    Ablk Q F u δ L b ∈ Ublk Q F u δ L b' ↔
      ∃ g ∈ parabolic Q.cs ↑L, ∃ h ∈ parabolic Q.cs (↑(negativeTypes Q F u δ L b))ᶜ,
        b' * cw Q = g * (b * cw Q) * h := by
  rw [blocks_over_negative Q F u δ L b hδ h2 hnf,U04Aux.negative_stabilizer]
  constructor
  · rintro ⟨g,hg,v,⟨h,hh,rfl⟩,rfl⟩
    refine ⟨g,hg,h,hh,?_⟩
    simp [mul_assoc]
  · rintro ⟨g,hg,h,hh,he⟩
    refine ⟨g,hg,_,⟨h,hh,rfl⟩,?_⟩
    have hh' := congrArg (fun x : Q.G => x * (cw Q)⁻¹) he
    simpa [mul_assoc] using hh'

theorem negative_sheet_stab (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (h : Q.G) :
    InSheet Q (b*h) (Ablk Q F u δ L b) ↔
      h ∈ stabF Q.cs ((negativeTypes Q F u δ L b).image (standardNegative Q)) := by
  classical
  have hb := base_sheet Q F u δ L b hδ h2 hnf
  rw [in_stab_negative]
  constructor
  · intro hh i hi
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u δ L b i).1 hi
    have he := (hh a ha x hx).symm.trans (hb a ha x hx)
    rw [hr] at he
    change vec Q (b*h) _ = vec Q b _ at he
    rw [vec_mul] at he
    exact F16.Glue.geometricRepresentation_apply_injective Q.cs b he
  · intro hh a ha x hx
    obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hi := (mem_negativeTypes Q F u δ L b i).2 ⟨a,ha,x,hx,hr⟩
    rw [hb a ha x hx,hr]
    change vec Q b _ = vec Q (b*h) _
    rw [vec_mul,show vec Q h (xv Q.chi (-simpleRoot i)) = _ from hh i hi]

theorem old_iff_parabolic_sheet (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (ho : IsBlockOrder Q L tb)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u δ L b) :
    τ ∈ Mpblk Q F u δ L tb b ↔
      ∃ p ∈ parabolic Q.cs (↑(negativeTypes Q F u δ L b))ᶜ,
        let s := b * (cw Q * p * (cw Q)⁻¹)
        tb s < tb b ∧ InSheet Q s τ := by
  classical
  let A := Ablk Q F u δ L b
  let S := stabF Q.cs ((negativeTypes Q F u δ L b).image (standardNegative Q))
  have hjoin := (Finset.mem_filter.mp (full_face Q F u δ L b hδ h2 hnf hτ)).1
  constructor
  · intro h
    obtain ⟨_,b',he,g,hg,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).2
    let d := b⁻¹*(g*b')
    have hbd : b*d = g*b' := by dsimp only [d]; group
    have ha : InSheet Q (b*d) A := by
      rw [hbd]
      exact fun a ha => hs a (Finset.mem_union_left _ ha)
    have hd := (negative_sheet_stab Q F u δ L b hδ h2 hnf d).1 ha
    rw [U04Aux.negative_stabilizer] at hd
    obtain ⟨p,hp,hpd⟩ := hd
    change cw Q * p * (cw Q)⁻¹ = d at hpd
    refine ⟨p,hp,?_⟩
    dsimp only
    rw [hpd,hbd]
    have htime : tb b' = tb (g*b') :=
      (ho.1 _ _).2 (by simpa only [mul_assoc,mul_inv_cancel,mul_one] using hg)
    exact ⟨htime ▸ he,fun a ha => hs a (Finset.mem_union_right _ ha)⟩
  · rintro ⟨p,hp,he,hs⟩
    let d : Q.G := cw Q * p * (cw Q)⁻¹
    have hd : d ∈ S := by
      change d ∈ stabF _ _
      rw [U04Aux.negative_stabilizer]
      exact ⟨p,hp,rfl⟩
    have ha := (negative_sheet_stab Q F u δ L b hδ h2 hnf d).2 hd
    apply Finset.mem_filter.mpr
    refine ⟨hτ,Finset.mem_filter.mpr ⟨hjoin,b*d,he,1,(parabolic Q.cs ↑L).one_mem,?_⟩⟩
    rw [one_mul]
    intro a h
    exact (Finset.mem_union.mp h).elim (ha a) (hs a)

def jColour (F : F16.Refl) : Bool := match F with | .S => false | .SR => true

theorem negative_colour {i : Q.B} (hi : i ∈ negativeTypes Q F u δ L b) :
    Q.chi.colour i = jColour F := by
  classical
  obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u δ L b i).1 hi
  obtain ⟨j,hj,he⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
  exact (neg_simple_inj Q (he.symm.trans hr)) ▸ hj

theorem canonical_negative {g : Q.G} (hs : InSheet Q g (Ablk Q F u δ L b)) :
    underlying Q (Ablk Q F u δ L b) = ((negativeTypes Q F u δ L b).image (standardNegative Q)).image (act Q.cs g) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,hi,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hm := (mem_negativeTypes Q F u δ L b i).2 ⟨a,ha,x,hx,hr⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem (standardNegative Q) hm,?_⟩
    have hpt := hs a ha x hx
    rw [hr] at hpt
    cases x
    exact congrArg₂ CPFVtx.mk hr.symm hpt.symm
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u δ L b i).1 hi
    have hpt := hs a ha x hx
    rw [hr] at hpt
    have he : act Q.cs g (standardNegative Q i) = x := by
      cases x
      exact congrArg₂ CPFVtx.mk hr.symm hpt.symm
    rw [he]
    exact Finset.mem_biUnion.mpr ⟨a,ha,hx⟩

/-- On a translated sheet the canonical parabolic CPF map preserves labels
and sends each sheet of the stabilizer to the corresponding parabolic sheet. -/
theorem parabolic_link_sheets {B' G : Type} [Fintype B'] [Group G] [Finite G] {D : CoxeterMatrix B'}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (e : B' → Q.B) (he : Function.Injective e)
    (hrange : ∀ i, i ∉ negativeTypes Q F u δ L b ↔ ∃ j, e j = i) (hM : ∀ i j, D i j = Q.M (e i) (e j))
    (hc : ∀ i, χ.colour i = Q.chi.colour (e i)) (ι : G →* Q.G) (hι : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))
    (g : Q.G) (hs : InSheet Q g (Ablk Q F u δ L b)) :
    let I := negativeTypes Q F u δ L b
    let z := if jColour F then (1 : Q.G) else (I.toList.map Q.cs.simple).prod
    let φ := fun v => F58.psiJ0 Q.cs e I (jColour F) (act Q.cs g⁻¹ v)
    let X := link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u δ L b))
    Set.BijOn φ (↑(verts X)) (↑(verts (cpf cs χ))) ∧
    (∀ s ⊆ verts X, s ∈ X ↔ s.image φ ∈ cpf cs χ) ∧
    (∀ v ∈ verts X, Finsupp.mapDomain e (φ v).root = v.root) ∧
    ∀ q : G, ∀ a ∈ aPos cs, φ ⟨Finsupp.mapDomain e a,
        grp Q (g*(z*ι q*z⁻¹)) (xv Q.chi (Finsupp.mapDomain e a))⟩ =
      ⟨a,F16.CoxeterSystem.geometricRepresentation cs q (xv χ a)⟩ := by
  have hcol := fun i hi => negative_colour Q F u δ L b (i := i) hi
  have h := F58.psi_translate Q.cs Q.chi _ _ hcol cs χ e he hrange hM hc g
  have h' := (F58.psi_equiv Q.cs Q.chi _ _ hcol cs χ e he hrange hM hc ι hι).1
  rw [canonical_negative Q F u δ L b hs]
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro q a ha
  let v := Finsupp.mapDomain e a
  let I := negativeTypes Q F u δ L b
  let z : Q.G := if jColour F then 1 else (I.toList.map Q.cs.simple).prod
  have hcancel : act Q.cs g⁻¹ (⟨v, grp Q (g*(z*ι q*z⁻¹)) (xv Q.chi v)⟩ : CPFVtx Q.B) =
      ⟨v, grp Q (z*ι q*z⁻¹) (xv Q.chi v)⟩ := by
    change CPFVtx.mk v (vec Q g⁻¹ (vec Q (g*(z*ι q*z⁻¹)) _)) = _
    rw [vec_mul,vec_inv]
  dsimp only
  rw [hcancel]
  exact h' q a ha

theorem link_complex {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : IsComplex X) {t : Finset V} (ht : t ∈ X) : IsComplex (link X t) := by
  classical
  constructor
  · exact Finset.mem_filter.mpr ⟨hX.1, by simp, by simpa using ht⟩
  · intro s hs r hrs
    obtain ⟨hs,hd,hu⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hX.2 _ hs _ hrs,hd.mono_left hrs,
      hX.2 _ hu _ (Finset.union_subset_union hrs (Finset.Subset.refl _))⟩

theorem maps_face (hδ : IsColDiag Q δ) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (pieceT Q (some F) u δ) ∈ cpf Q.cs Q.chi := by
  classical
  have hd := (F18.isSimpAut_faces _ _ (F16.cpf_isComplex Q.cs Q.chi)
    (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1).1 s hs
  have ha := F16.act_mem_cpf Q.cs Q.chi _ hd u
  have h := (F18.isSimpAut_faces _ _ (F16.cpf_isComplex Q.cs Q.chi) (F44.jvtgt Q F).1).1 _ ha
  simpa only [pieceT, FxO, Finset.image_image, Function.comp_def] using h

theorem inj_on (hδ : IsColDiag Q δ) :
    Set.InjOn (pieceT Q (some F) u δ) (↑(verts (cpf Q.cs Q.chi))) := by
  intro x hx y hy he
  have d := (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1.1
  have h := (F44.jvtgt Q F).1.1.injOn (F44.Vert.act_mem_verts Q.cs Q.chi u (d.mapsTo hx))
    (F44.Vert.act_mem_verts Q.cs Q.chi u (d.mapsTo hy)) he
  exact d.injOn hx hy (F58.TransApi.act_injective Q.cs u h)

theorem negative_link_maps (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) :
    let t := underlying Q (Ablk Q F u δ L b)
    Set.MapsTo (pieceT Q (some F) u δ) (↑(verts (link (cpf Q.cs Q.chi) t))) (↑(verts (link (cpf Q.cs Q.chi) t))) := by
  classical
  dsimp only
  let t := underlying Q (Ablk Q F u δ L b)
  let T := pieceT Q (some F) u δ
  have ha := negative_face Q F u δ L b hδ h2 hnf
  have ht : t ∈ cpf Q.cs Q.chi := cpf_union Q F u δ ha
  have he : t.image T = t := by
    have him := Finset.mem_image_of_mem (fun a => a.biUnion AtomOf.val) ha
    unfold piece at him
    rw [(F16.orbitC_faces _ _ (F16.cpf_isComplex Q.cs Q.chi)).1] at him
    exact (Finset.mem_filter.mp him).2
  intro x hx
  have hx' := (F11.Iso.mem_verts _ x).mp hx
  obtain ⟨hx₁,hd,hu⟩ := Finset.mem_filter.mp hx'
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hx₁ (Finset.mem_singleton_self x)
  apply (F11.Iso.mem_verts _ _).mpr
  apply Finset.mem_filter.mpr
  have h₁ := maps_face Q F u δ hδ hx₁
  have h₂ := maps_face Q F u δ hδ hu
  change ({x} : Finset _).image T ∈ _ at h₁
  change (({x} : Finset _) ∪ t).image T ∈ _ at h₂
  rw [Finset.image_singleton] at h₁
  rw [Finset.image_union,Finset.image_singleton,he] at h₂
  refine ⟨h₁,?_,h₂⟩
  apply Finset.disjoint_singleton_left.mpr
  intro hmem
  change T x ∈ t at hmem
  rw [← he] at hmem
  obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hmem
  have hy' := F16.cpf_face_subset_verts Q.cs Q.chi _ ht hy
  have heq := inj_on Q F u δ hδ hy' hv hyx
  exact (Finset.disjoint_singleton_left.mp hd) (heq ▸ hy)

theorem smaller_link (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) :
    let A := Ablk Q F u δ L b
    let t := underlying Q A
    ∃ (pres : ParaPres Q.B Q.G) (T : PVtx pres → PVtx pres) (φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi t pres ∧ rankP pres + t.card = Fintype.card Q.B ∧
      SimpIso (link (piece Q (some F) u δ) A) (memberK pres T) ∧
      (∀ v ∈ verts (cpfP pres), φ (T v) = pieceT Q (some F) u δ (φ v)) ∧
      ∀ g, ∀ v ∈ verts (cpfP pres), φ (pact pres g v) = act Q.cs (pelt pres g) (φ v) := by
  classical
  let A := Ablk Q F u δ L b
  let t := underlying Q A
  have ht : t ∈ cpf Q.cs Q.chi := cpf_union Q F u δ (negative_face Q F u δ L b hδ h2 hnf)
  obtain ⟨pres,φ,hpres,hcard,hbij,hface,hact⟩ := F65.face_link_rev Q t ht
  have hp (v) (hv : v ∈ verts (cpfP pres)) : ∃ w ∈ verts (cpfP pres), φ w = pieceT Q (some F) u δ (φ v) :=
    hbij.surjOn (negative_link_maps Q F u δ L b hδ h2 hnf (hbij.mapsTo hv))
  let T (v : PVtx pres) := if hv : v ∈ verts (cpfP pres) then Classical.choose (hp v hv) else v
  have hT (v) (hv : v ∈ verts (cpfP pres)) : T v ∈ verts (cpfP pres) ∧ φ (T v) = pieceT Q (some F) u δ (φ v) := by
    simp only [T,dif_pos hv]
    exact Classical.choose_spec (hp v hv)
  refine ⟨pres,T,φ,hpres,hcard,?_,fun v hv => (hT v hv).2,hact⟩
  rw [negative_link Q F u δ L b hδ h2 hnf]
  apply F11.Iso.simpIso_symm
  exact F43.orbitC_transport (cpfP pres) (link (cpf Q.cs Q.chi) t) T _ φ (F18.cpfP_isComplex pres)
    (link_complex (F16.cpf_isComplex Q.cs Q.chi) ht) (fun x hx => (hT x hx).1) hbij hface (fun v hv => (hT v hv).2)

theorem M_in_ambient_link (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) {σ} (hs : σ ∈ Mblk Q F u δ L b) :
    σ ∈ link (piece Q (some F) u δ) (Ablk Q F u δ L b) := by
  classical
  obtain ⟨hu,hd,ha⟩ := Finset.mem_filter.mp (show σ ∈ link (Ublk Q F u δ L b) (Ablk Q F u δ L b) by
    rwa [← block_link Q F u δ L b hδ h2 hnf])
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,hd,(Finset.mem_filter.mp ha).1⟩

section PairTransport

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  (cs : CoxeterSystem N G) (χ : Bicolouring cs)
  (e : D → Q.B) (he : Function.Injective e)
  (hr : ∀ i, i ∉ negativeTypes Q F u δ L b ↔ ∃ k, e k = i)
  (hM : ∀ k l, N k l = Q.M (e k) (e l))
  (hc : ∀ k, χ.colour k = Q.chi.colour (e k))
  (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))

noncomputable abbrev twistWord : Q.G :=
  if jColour F then 1 else ((negativeTypes Q F u δ L b).toList.map Q.cs.simple).prod

noncomputable abbrev sheetIndex (q : G) : Q.G :=
  b * (twistWord Q F u δ L b * ι q * (twistWord Q F u δ L b)⁻¹)

noncomputable abbrev linkCoord (x : CPFVtx Q.B) : CPFVtx D :=
  F58.psiJ0 Q.cs e (negativeTypes Q F u δ L b) (jColour F) (act Q.cs b⁻¹ x)

def rawSheet (q : G) (t : Finset (AtomOf (CPFVtx D))) : Prop :=
  ∀ a ∈ t, ∀ y ∈ a.val, y.pt = F16.CoxeterSystem.geometricRepresentation cs q (xv χ y.root)

include he hr hM hc hi in
theorem projected_sheet_pt (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ)
    (q : G) (x : CPFVtx Q.B) (hx : x ∈ verts (link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u δ L b)))) :
    x.pt = grp Q (sheetIndex Q F u δ L b ι q) (xv Q.chi x.root) ↔
      let y := linkCoord Q F u δ L b e x
      y.pt = F16.CoxeterSystem.geometricRepresentation cs q (xv χ y.root) := by
  classical
  let I := negativeTypes Q F u δ L b
  let c := jColour F
  let k := twistWord Q F u δ L b
  let φ := linkCoord Q F u δ L b e
  let Y := link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u δ L b))
  let y := φ x
  let a := y.root
  let p : CPFVtx Q.B := ⟨Finsupp.mapDomain e a, grp Q (k*ι q*k⁻¹) (xv Q.chi (Finsupp.mapDomain e a))⟩
  let v := act Q.cs b p
  have hcol (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u δ L b h
  have hsheet := base_sheet Q F u δ L b hδ h2 hnf
  have H := parabolic_link_sheets Q F u δ L b cs χ e he hr hM hc ι hi b hsheet
  have ha : a ∈ aPos cs := ((F58.PsiApi.mem_verts_cpf_iff cs χ y).1 (H.1.mapsTo hx)).1
  have hroot : Finsupp.mapDomain e a = x.root := H.2.2.1 x hx
  have hv : v ∈ verts Y := by
    have hp := (F58.LinkDescApi.link_verts Q.cs Q.chi I c hcol cs χ e he hr hM hc ι hi p).2 ⟨a,ha,q,rfl⟩
    have ht := (F11.Iso.mem_verts _ _).1 hp
    have hlink := (F58.TransApi.link_image (cpf Q.cs Q.chi) (act Q.cs b) (F58.TransApi.act_injective Q.cs b)
      (fun t => by simpa only [inv_inv] using F58.TransApi.cpf_image_iff Q.cs Q.chi b⁻¹ t)
      (I.image (standardNegative Q)) {p}).1 ht
    rw [Finset.image_singleton] at hlink
    apply (F11.Iso.mem_verts _ _).2
    change {v} ∈ link _ _
    rw [canonical_negative Q F u δ L b hsheet]
    exact hlink
  have hv₁ : v = ⟨Finsupp.mapDomain e a,grp Q (sheetIndex Q F u δ L b ι q) (xv Q.chi (Finsupp.mapDomain e a))⟩ := by
    apply F58.ProjApi.cpfvtx_eq
    · rfl
    exact (vec_mul Q b (k*ι q*k⁻¹) _).symm
  have hφ : φ v = ⟨a,F16.CoxeterSystem.geometricRepresentation cs q (xv χ a)⟩ := by
    rw [hv₁]; exact H.2.2.2 q a ha
  change x.pt = _ ↔ y.pt = _
  constructor
  · intro h
    have hvx : v = x := by
      rw [hv₁]
      apply F58.ProjApi.cpfvtx_eq hroot
      simpa only [hroot] using h.symm
    rw [hvx] at hφ
    exact congrArg CPFVtx.pt hφ
  · intro h
    have hxv : x = v := H.1.injOn hx hv (by
      change φ x = φ v
      rw [hφ]
      exact F58.ProjApi.cpfvtx_eq rfl h)
    exact (congrArg CPFVtx.pt (hxv.trans hv₁)).trans (congrArg (fun r => grp Q _ (xv Q.chi r)) hroot)

theorem orbit_atom_raw_vertex {V : Type} [LinearOrder V] {X : Finset (Finset V)} {T : V → V}
    (hX : IsComplex X) {t : Finset (AtomOf V)} (ht : t ∈ orbitC X T)
    {a : AtomOf V} (ha : a ∈ t) {x : V} (hx : x ∈ a.val) : x ∈ verts X := by
  classical
  exact (F11.Iso.mem_verts _ _).2 (hX.2 _ (Finset.mem_filter.mp ht).2 _
    (Finset.singleton_subset_iff.2 (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)))

include he hr hM hc hi in
theorem projected_sheet_iff (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (q : G) {τ : Finset (AtomOf (CPFVtx Q.B))}
    (hτ : τ ∈ link (piece Q (some F) u δ) (Ablk Q F u δ L b)) :
    InSheet Q (sheetIndex Q F u δ L b ι q) τ ↔ rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u δ L b e))) := by
  classical
  let φ := linkCoord Q F u δ L b e
  rw [negative_link Q F u δ L b hδ h2 hnf] at hτ
  have hX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u δ (negative_face Q F u δ L b hδ h2 hnf))
  constructor
  · intro hs a ha y hy
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (projected_sheet_pt Q F u δ L b cs χ e he hr hM hc ι hi hδ h2 hnf q x
      (orbit_atom_raw_vertex hX hτ ha' hx)).1 (hs a' ha' x hx)
  · intro hs a ha x hx
    exact (projected_sheet_pt Q F u δ L b cs χ e he hr hM hc ι hi hδ h2 hnf q x
      (orbit_atom_raw_vertex hX hτ ha hx)).2
      (hs _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem φ hx))
include cs hr hi in
theorem sheetIndex_iff (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (s : Q.G) :
    InSheet Q s (Ablk Q F u δ L b) ↔ ∃ q : G, s = sheetIndex Q F u δ L b ι q := by
  classical
  let I := negativeTypes Q F u δ L b
  let c := jColour F
  let k := twistWord Q F u δ L b
  have hcol (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u δ L b h
  let d := b⁻¹*s
  have hbd : b*d = s := by simp [d]
  have h1 := negative_sheet_stab Q F u δ L b hδ h2 hnf d
  rw [hbd] at h1
  have h2 := F58.BaseApi.stab_sigma_iff Q.cs Q.chi I c hcol cs e hr ι hi d
  change d ∈ stabF Q.cs (I.image (standardNegative Q)) ↔ ∃ q : G, d = k*ι q*k⁻¹ at h2
  rw [h1,h2]
  exact exists_congr (fun q => by
    change b⁻¹*s = k*ι q*k⁻¹ ↔ s = b*(k*ι q*k⁻¹)
    exact inv_mul_eq_iff_eq_mul)

theorem block_at_time (ho : IsBlockOrder Q L tb) (τ : Finset (AtomOf (CPFVtx Q.B))) :
    InBlock Q L b τ ↔ ∃ s : Q.G, tb s = tb b ∧ InSheet Q s τ := by
  constructor
  · rintro ⟨g,hg,hs⟩
    exact ⟨g*b,((ho.1 _ _).2 (by simpa [mul_assoc] using hg)).symm,hs⟩
  · rintro ⟨s,he,hs⟩
    exact ⟨s*b⁻¹,(ho.1 _ _).1 he.symm,by simpa [mul_assoc] using hs⟩

include he hr hM hc hi in
theorem mem_M_time (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (ho : IsBlockOrder Q L tb)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ link (piece Q (some F) u δ) (Ablk Q F u δ L b)) :
    τ ∈ Mblk Q F u δ L b ↔ ∃ q : G, tb (sheetIndex Q F u δ L b ι q) = tb b ∧
      rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u δ L b e))) := by
  classical
  have H := sheetIndex_iff Q F u δ L b cs e hr ι hi hδ h2 hnf
  have Hq (q : G) := projected_sheet_iff Q F u δ L b cs χ e he hr hM hc ι hi hδ h2 hnf q hτ
  constructor
  · intro h
    obtain ⟨_,g,hg,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    obtain ⟨q,hq⟩ := (H (g*b)).1 (all_negative_sheets Q F u δ L b hδ h2 hnf hg)
    refine ⟨q,?_,(Hq q).1 (hq ▸ hs)⟩
    rw [← hq]
    exact ((ho.1 _ _).2 (by simpa [mul_assoc] using hg)).symm
  · rintro ⟨q,hb,hs⟩
    have hA := (H _).2 ⟨q,rfl⟩
    have hs' := (Hq q).2 hs
    obtain ⟨hK,hd,hU⟩ := Finset.mem_filter.mp hτ
    rw [block_link Q F u δ L b hδ h2 hnf]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hK,(block_at_time Q L tb b ho τ).2 ⟨_,hb,hs'⟩⟩,hd,
      Finset.mem_filter.mpr ⟨hU,(block_at_time Q L tb b ho _).2 ⟨_,hb,?_⟩⟩⟩
    intro a ha
    exact (Finset.mem_union.mp ha).elim (hs' a) (hA a)

include he hr hM hc hi in
theorem mem_Mp_time (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (ho : IsBlockOrder Q L tb)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u δ L b) :
    τ ∈ Mpblk Q F u δ L tb b ↔ ∃ q : G, tb (sheetIndex Q F u δ L b ι q) < tb b ∧
      rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u δ L b e))) := by
  classical
  have H := sheetIndex_iff Q F u δ L b cs e hr ι hi hδ h2 hnf
  have Hq (q : G) := projected_sheet_iff Q F u δ L b cs χ e he hr hM hc ι hi hδ h2 hnf q
    (M_in_ambient_link Q F u δ L b hδ h2 hnf hτ)
  constructor
  · intro h
    obtain ⟨_,s,ht,g,hg,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).2
    obtain ⟨q,hq⟩ := (H (g*s)).1 (fun a ha => hs a (Finset.mem_union_left _ ha))
    have htime : tb s = tb (g*s) := (ho.1 _ _).2 (by simpa [mul_assoc] using hg)
    refine ⟨q,by rwa [← hq,← htime],(Hq q).1 ?_⟩
    rw [← hq]
    exact fun a ha => hs a (Finset.mem_union_right _ ha)
  · rintro ⟨q,ht,hs⟩
    have hA := (H _).2 ⟨q,rfl⟩
    have hs' := (Hq q).2 hs
    have hjoin := (Finset.mem_filter.mp (full_face Q F u δ L b hδ h2 hnf hτ)).1
    apply Finset.mem_filter.mpr
    refine ⟨hτ,Finset.mem_filter.mpr ⟨hjoin,_,ht,1,(parabolic Q.cs ↑L).one_mem,?_⟩⟩
    rw [one_mul]
    intro a ha
    exact (Finset.mem_union.mp ha).elim (hA a) (hs' a)

theorem isoMap_of_vmap {V W : Type} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (hX : IsComplex X) (hY : IsComplex Y) (f : V → W)
    (h : Set.BijOn f (↑(verts X)) (↑(verts Y)))
    (hf : ∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y) :
    ∃ e : verts X ≃ verts Y, IsSimpIsoMap X Y e ∧
      ∀ s : Finset (verts X), (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) =
        (s.map (Function.Embedding.subtype (· ∈ verts X))).image f := by
  classical
  let g : verts X → verts Y := fun v => ⟨f v.1,h.mapsTo v.2⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun a b he => Subtype.ext (h.injOn a.2 b.2 (congrArg Subtype.val he))
    · rintro ⟨w,hw⟩
      obtain ⟨v,hv,rfl⟩ := h.surjOn hw
      exact ⟨⟨v,hv⟩,rfl⟩
  let e := Equiv.ofBijective g hg
  have hmap (s : Finset (verts X)) : (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) =
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image f := by
    ext w
    simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩; exact ⟨x.1,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨v,⟨x,hx,rfl⟩,rfl⟩; exact ⟨e x,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨e,⟨F18.JoinApi.face_subset_verts X hX,F18.JoinApi.face_subset_verts Y hY,fun s => ?_⟩,hmap⟩
  rw [hmap]
  apply hf
  rintro _ hmem
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hmem
  exact v.property

open Classical in
noncomputable def sheetLayer (Y : Finset (Finset (AtomOf (CPFVtx D)))) (select : G → Prop) :=
  Y.filter fun t => ∃ q, select q ∧ rawSheet cs χ q t

include he hr hM hc hi in
theorem parabolic_time_pair (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) (ho : IsBlockOrder Q L tb) (T : CPFVtx D → CPFVtx D)
    (hbij : let X := link (piece Q (some F) u δ) (Ablk Q F u δ L b)
      let Y := orbitC (cpf cs χ) T
      let f := F43.Shared.amap (linkCoord Q F u δ L b e)
      Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ (∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y)) :
    let X := link (piece Q (some F) u δ) (Ablk Q F u δ L b)
    let Y := orbitC (cpf cs χ) T
    let U := sheetLayer cs χ Y (fun q => tb (sheetIndex Q F u δ L b ι q) = tb b)
    let O := sheetLayer cs χ Y (fun q => tb (sheetIndex Q F u δ L b ι q) < tb b)
    SimpIso X Y ∧ ∀ i : ℤ, Nonempty (relHomology (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b) i ≃ₗ[ℤ] relHomology U O i) := by
  classical
  intro X Y U O
  let f := F43.Shared.amap (linkCoord Q F u δ L b e)
  have hX := link_complex (U04Aux.piece_complex Q F u δ) (negative_face Q F u δ L b hδ h2 hnf)
  have hY := F16.orbitC_isComplex _ T (F16.cpf_isComplex cs χ)
  obtain ⟨η,hη,hm⟩ := isoMap_of_vmap X Y hX hY f hbij.1 hbij.2
  refine ⟨⟨η,hη⟩,fun i => U04Aux.relative_homIso η (fun s hs => hη.1 _ (M_in_ambient_link Q F u δ L b hδ h2 hnf hs))
    (fun s hs => hη.2.1 s (Finset.mem_filter.mp hs).1) (fun s => ?_) i⟩
  rw [hm]
  let t := s.map (Function.Embedding.subtype (· ∈ verts X))
  have ht : t ⊆ verts X := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  change t ∈ Mblk Q F u δ L b \ Mpblk Q F u δ L tb b ↔ t.image f ∈ U \ O
  rw [Finset.mem_sdiff,Finset.mem_sdiff]
  by_cases htx : t ∈ X
  · have hty := (hbij.2 t ht).1 htx
    have hU : t ∈ Mblk Q F u δ L b ↔ t.image f ∈ U := by
      change _ ↔ t.image f ∈ Y.filter _
      rw [Finset.mem_filter,and_iff_right hty]
      exact mem_M_time Q F u δ L tb b cs χ e he hr hM hc ι hi hδ h2 hnf ho htx
    rw [← hU]
    apply and_congr_right
    intro h
    apply not_congr
    change _ ↔ t.image f ∈ Y.filter _
    rw [Finset.mem_filter,and_iff_right hty]
    exact mem_Mp_time Q F u δ L tb b cs χ e he hr hM hc ι hi hδ h2 hnf ho h
  · have hn : t ∉ Mblk Q F u δ L b := fun h => htx (M_in_ambient_link Q F u δ L b hδ h2 hnf h)
    have hn' : t.image f ∉ U := fun h => htx ((hbij.2 t ht).2 (Finset.mem_filter.mp h).1)
    simp [hn,hn']

include he hr hM hc hi in
theorem link_action_exists (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ) :
    let A := Ablk Q F u δ L b
    let X := link (piece Q (some F) u δ) A
    let φ := linkCoord Q F u δ L b e
    ∃ T : CPFVtx D → CPFVtx D,
      (∀ x ∈ verts (link (cpf Q.cs Q.chi) (A.biUnion AtomOf.val)), φ (pieceT Q (some F) u δ x) = T (φ x)) ∧
      let Y := orbitC (cpf cs χ) T
      Set.BijOn (F43.Shared.amap φ) (↑(verts X)) (↑(verts Y)) ∧
        ∀ s ⊆ verts X, s ∈ X ↔ s.image (F43.Shared.amap φ) ∈ Y := by
  classical
  dsimp only
  let A := Ablk Q F u δ L b
  let Z := link (cpf Q.cs Q.chi) (A.biUnion AtomOf.val)
  let φ := linkCoord Q F u δ L b e
  have H := parabolic_link_sheets Q F u δ L b cs χ e he hr hM hc ι hi b (base_sheet Q F u δ L b hδ h2 hn)
  have hb : Set.BijOn φ (↑(verts Z)) (↑(verts (cpf cs χ))) := H.1
  let T (y : CPFVtx D) := if h : ∃ x ∈ verts Z, φ x = y then
    φ (pieceT Q (some F) u δ (Classical.choose h)) else y
  have ht (x) (hx : x ∈ verts Z) : φ (pieceT Q (some F) u δ x) = T (φ x) := by
    have h : ∃ w ∈ verts Z, φ w = φ x := ⟨x,hx,rfl⟩
    have heq := hb.injOn (Classical.choose_spec h).1 hx (Classical.choose_spec h).2
    simp only [T,dif_pos h,heq]
  refine ⟨T,ht,?_⟩
  rw [negative_link Q F u δ L b hδ h2 hn]
  have htr := F43.Transport.vmap_orbitC Z (cpf cs χ) (pieceT Q (some F) u δ) T φ
    (link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u δ (negative_face Q F u δ L b hδ h2 hn)))
    (F16.cpf_isComplex cs χ) (negative_link_maps Q F u δ L b hδ h2 hn) hb H.2.1 ht
  exact ⟨htr.1,htr.2.1⟩

include he hr hM hc hi in
/-- Link and relative block correspondence using the induced parabolic action.
Both time comparisons use the original block order. -/
theorem LINK (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ) (ho : IsBlockOrder Q L tb) :
    let φ := linkCoord Q F u δ L b e
    let A := Ablk Q F u δ L b
    ∃ T : CPFVtx D → CPFVtx D,
      (∀ x ∈ verts (link (cpf Q.cs Q.chi) (A.biUnion AtomOf.val)), φ (pieceT Q (some F) u δ x) = T (φ x)) ∧
      let Y := orbitC (cpf cs χ) T
      let idx := sheetIndex Q F u δ L b ι
      SimpIso (link (piece Q (some F) u δ) A) Y ∧
        ∀ i : ℤ, Nonempty (relHomology (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b) i ≃ₗ[ℤ]
          relHomology (sheetLayer cs χ Y (fun q => tb (idx q) = tb b))
            (sheetLayer cs χ Y (fun q => tb (idx q) < tb b)) i) := by
  obtain ⟨T,ht,h⟩ := link_action_exists Q F u δ L b cs χ e he hr hM hc ι hi hδ h2 hn
  exact ⟨T,ht,parabolic_time_pair Q F u δ L tb b cs χ e he hr hM hc ι hi hδ h2 hn ho T h⟩

end PairTransport

theorem nodup_sum {α R : Type} [DecidableEq α] [AddCommMonoid R] (f : α → R) (l : List α)
    (hl : l.Nodup) : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    have ha : a ∉ l.toFinset := by simpa using hn
    simp [ih ht,ha]

theorem diagram_word (I : Finset Q.B) (c : Bool) (hδ : IsColDiag Q δ) (h2 : δ * δ = 1)
    (hI : ∀ i ∈ I, Q.chi.colour i = c) (hs : ∀ i, i ∈ I ↔ δ i ∈ I) :
    let k := if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod
    U17Aux.dGrp Q δ hδ k = k := by
  classical
  cases c with
  | true => exact map_one _
  | false =>
    let l := I.toList
    let l' := l.map δ
    have hl : l.Nodup := Finset.nodup_toList I
    have hl' : l'.Nodup := hl.map δ.injective
    have hm (i : Q.B) : i ∈ l' ↔ i ∈ I := by
      constructor
      · rintro hh
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
        exact (hs j).mp (Finset.mem_toList.mp hj)
      · intro hi
        exact List.mem_map.mpr ⟨δ i,Finset.mem_toList.mpr ((hs i).mp hi),U18Aux.perm_inv_apply δ h2 i⟩
    have he : l'.toFinset = l.toFinset := Finset.ext (fun i => by simpa only [List.mem_toFinset,Finset.mem_toList,l] using hm i)
    have hw : U17Aux.dGrp Q δ hδ (l.map Q.cs.simple).prod = (l'.map Q.cs.simple).prod := by
      simp only [map_list_prod,List.map_map,l']
      exact congrArg List.prod (List.map_congr_left (fun i _ => U17Aux.dGrp_simple Q δ hδ i))
    change U17Aux.dGrp Q δ hδ (l.map Q.cs.simple).prod = (l.map Q.cs.simple).prod
    rw [hw]
    apply F16.Glue.geometricRepresentation_injective Q.cs
    apply LinearMap.ext
    intro x
    rw [F58.BaseApi.list_apply Q.cs Q.chi false l' hl' (fun i hi => hI i ((hm i).mp hi)) x,
      F58.BaseApi.list_apply Q.cs Q.chi false l hl (fun i hi => hI i (Finset.mem_toList.mp hi)) x,
      nodup_sum _ _ hl',nodup_sum _ _ hl,he]

theorem twisted_negative_stab (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ) :
    b⁻¹ * u * U17Aux.dGrp Q δ hδ b ∈ stabF Q.cs ((negativeTypes Q F u δ L b).image (standardNegative Q)) := by
  classical
  apply (in_stab_negative Q).2
  intro i hi
  obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u δ L b (δ i)).1 ((type_stable Q F u δ L b hδ h2 i).1 hi)
  obtain ⟨s,hs,has⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  have hv := U18Aux.mem_piece_sub_verts (Finset.mem_filter.mp hs).1 has
  obtain ⟨k,_,hroot,hT,_,_⟩ := (U18Aux.atom_two_step Q F u δ hδ h2 hv).1 (Finset.mem_filter.mp ha).2 x hx
  have hk : k = δ i := neg_simple_inj Q (hroot.symm.trans hr)
  rw [hk,U18Aux.perm_inv_apply δ h2] at hT
  have hxs := base_sheet Q F u δ L b hδ h2 hn a ha x hx
  rw [hr] at hxs
  have hy : pieceT Q (some F) u δ x ∈ a.val := by
    rw [← (U18Aux.verts_piece_sub_cpf Q F u δ hv).2.2.1]
    exact Finset.mem_image_of_mem _ hx
  have hys := base_sheet Q F u δ L b hδ h2 hn a ha _ hy
  rw [hT] at hys
  change grp Q u (dlin Q δ x.pt) = grp Q b (xv Q.chi (-simpleRoot i)) at hys
  have hr' : dlin Q δ (-simpleRoot (δ i)) = -simpleRoot i := by
    rw [map_neg,show dlin Q δ (simpleRoot (δ i)) = simpleRoot (δ (δ i)) from Finsupp.mapDomain_single,
      U18Aux.perm_inv_apply δ h2]
  rw [hxs,← U17Aux.grp_dGrp_dlin Q δ hδ,U18Aux.dlin_xv Q δ hδ,hr'] at hys
  rw [mul_assoc,U03Aux.grp_mul,U03Aux.grp_mul,hys,← U03Aux.grp_mul,inv_mul_cancel,U03Aux.grp_one]

theorem point_projection {D G : Type} [Fintype D] [Group G] [Finite G] {M : CoxeterMatrix D}
    (cs : CoxeterSystem M G) (e : D → Q.B) (he : Function.Injective e)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    ∃ P : (Q.B →₀ ℝ) →ₗ[ℝ] (D →₀ ℝ),
      (∀ x k, F16.CoxeterMatrix.geometricForm M (simpleRoot k) (P x) = form Q (simpleRoot (e k)) x) ∧
    (∀ g x, P (vec Q (ι g) x) = F16.CoxeterSystem.geometricRepresentation cs g (P x)) ∧
      ∀ (I : Finset Q.B) (c : Bool) (x : CPFVtx Q.B),
        (F58.psiJ0 Q.cs e I c x).pt = P (vec Q (if c then 1 else (I.toList.map Q.cs.simple).prod) x.pt) := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights cs
  let P : (Q.B →₀ ℝ) →ₗ[ℝ] (D →₀ ℝ) := ∑ i, (form Q (simpleRoot (e i))).smulRight (ω i)
  let E := Finsupp.lmapDomain ℝ ℝ e
  have hp (x : Q.B →₀ ℝ) (k : D) : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (P x) =
      form Q (simpleRoot (e k)) x := by
    simp [P,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,form,hw]
  have hid (v : D →₀ ℝ) : P (E v) = v := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero cs
    intro k
    rw [map_sub,hp]
    exact sub_eq_zero.mpr (F49.BaseApi.form_mapDomain e hM k v)
  refine ⟨P,hp,?_,?_⟩
  · intro g x
    let n := x - E (P x)
    have ho (k : D) : form Q (simpleRoot (e k)) n = 0 := by
      dsimp only [n]; rw [map_sub]
      exact sub_eq_zero.mpr ((hp x k).symm.trans (F49.BaseApi.form_mapDomain e hM k (P x)).symm)
    have hf : vec Q (ι g) n = n := F49.BaseApi.transport_fix Q.cs cs e ι hi n ho g
    have hn : P n = 0 := by dsimp only [n]; rw [map_sub,hid,sub_self]
    have hh : E (P x) + n = x := by dsimp [n]; abel
    calc
      _ = P (grp Q (ι g) (E (P x) + n)) := congrArg (fun a => P (grp Q (ι g) a)) hh.symm
      _ = _ := by
        rw [map_add,show grp Q (ι g) n = n from hf,
          show grp Q (ι g) (E (P x)) = E (F16.CoxeterSystem.geometricRepresentation cs g (P x)) from
            F49.BaseApi.transport_apply Q.cs cs e hM ι hi g _,map_add,hid,hn,add_zero]
  · intro I c x
    apply F58.ProjApi.psi_pt Q.cs e he
    intro k
    rw [map_sub,F49.BaseApi.form_mapDomain e hM,hp]
    exact sub_self _

def colourNegative {B : Type} (c : B → Bool) (t : Bool) (a : B →₀ ℝ) : Prop :=
  ∃ i, c i = t ∧ a = -simpleRoot i

theorem colourNegative_map {B D : Type} (e : B → D) (he : Function.Injective e) (c : B → Bool)
    (c' : D → Bool) (hc : ∀ i, c i = c' (e i)) (t : Bool) (a : B →₀ ℝ) :
    colourNegative c' t (Finsupp.mapDomain e a) ↔ colourNegative c t a := by
  classical
  have hroot (i : B) : Finsupp.mapDomain e (-simpleRoot i) = -simpleRoot (e i) := by
    change Finsupp.lmapDomain ℝ ℝ e (-simpleRoot i) = _
    rw [map_neg]; exact congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e i).symm
  constructor
  · rintro ⟨i,hi,ha⟩
    have hre : ∃ k, e k = i := by
      by_contra hn
      have hh := congrArg (fun x : D →₀ ℝ => x i) ha
      have hz : (Finsupp.mapDomain e a) i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hn
      simp [hz,simpleRoot] at hh
    obtain ⟨k,rfl⟩ := hre
    exact ⟨k,(hc k).trans hi,Finsupp.mapDomain_injective he (ha.trans (hroot k).symm)⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨e k,(hc k).symm.trans hk,hroot k⟩

open Classical in
noncomputable def restrictedAction {B G : Type} [Fintype B] [Group G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (v : G) (c : Bool) (x : CPFVtx B) : CPFVtx B :=
  if colourNegative χ.colour c x.root then ⟨x.root,F16.CoxeterSystem.geometricRepresentation cs v x.pt⟩
  else ⟨F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!c)) x.root,
    -F16.CoxeterSystem.geometricRepresentation cs v x.pt⟩

def negLabel (a : Q.B →₀ ℝ) : Prop := ∃ i, InJ Q F i ∧ a = -simpleRoot i

open Classical in
/-- Point and root formulas for an untwisted reflection at an arbitrary CPF
vertex, including the exceptional negative simple labels. -/
theorem vertex_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    let T := pieceT Q (some F) u 1
    (T x).root = (if negLabel Q F x.root then x.root else vec Q (Q.chi.prod (!(jColour F))) x.root) ∧
    (T x).pt = (if negLabel Q F x.root then vec Q u x.pt else -(vec Q u x.pt)) := by
  classical
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have hd : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  by_cases hn : negLabel Q F x.root
  · obtain ⟨i,hi,hr⟩ := hn
    have hp : negLabel Q F x.root := ⟨i,hi,hr⟩
    simp only [if_pos hp]
    refine ⟨U04Aux.fixed_N_label Q F u i hi x hr,?_⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).pt = _
    rw [hd]
    cases F with
    | S => rw [Fx,F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨i,hi,hr⟩]; rfl
    | SR => rw [Fx,(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨i,hi,hr⟩]; rfl
  · simp only [if_neg hn]
    refine ⟨?_,(U04Aux.B_partner Q F u x hx hn).1⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).root = _
    rw [hd]
    cases F with
    | S =>
      change Sphi Q.chi x.root = _
      have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
        rintro ⟨i,hi,he⟩
        exact hn ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi,he⟩
      rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi,F32.tauC,if_neg hτ] <;> rfl
    | SR => exact F44.Vert.srphi_other Q.cs Q.chi ha hn

theorem action_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 x = restrictedAction Q.cs Q.chi u (jColour F) x := by
  classical
  obtain ⟨hr,hp⟩ := vertex_formula Q F u x hx
  have hn : negLabel Q F x.root ↔ colourNegative Q.chi.colour (jColour F) x.root := by
    cases F <;> rfl
  rw [hn] at hr hp
  unfold restrictedAction
  split <;> rename_i h <;> simp only [h,if_true,if_false] at hr hp <;> exact F58.ProjApi.cpfvtx_eq hr hp

theorem twisted_formula (hδ : IsColDiag Q δ) (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u δ x = restrictedAction Q.cs Q.chi u (jColour F) (dact δ x) := by
  rw [← action_formula Q F u (dact δ x) (U17Aux.dact_mem_verts Q δ hδ x hx)]
  change Fx Q.chi F (act Q.cs u (dact δ x)) = Fx Q.chi F (act Q.cs u (dact 1 (dact δ x)))
  rw [U15Aux.dact_one_v]

section TwistedParabolic

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  (cs : CoxeterSystem N G) (χ : Bicolouring cs)
  (e : D → Q.B) (he : Function.Injective e)
  (hr : ∀ i, i ∉ negativeTypes Q F u δ L b ↔ ∃ j, e j = i)
  (hM : ∀ i j, N i j = Q.M (e i) (e j))
  (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
  (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))
  (de : Equiv.Perm D) (hde : ∀ i, e (de i) = δ (e i))

include he hr hM hc hi hde in
theorem parabolic_action_link_data (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ) :
    let A := Ablk Q F u δ L b
    let I := negativeTypes Q F u δ L b
    let c := jColour F
    let k := if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod
    let φ := linkCoord Q F u δ L b e
    let X := link (piece Q (some F) u δ) A
    ∃ v : G, b⁻¹ * u * U17Aux.dGrp Q δ hδ b = k * ι v * k⁻¹ ∧
      let Y := orbitC (cpf cs χ) (fun y => restrictedAction cs χ v c (dact de y))
      Set.BijOn (F43.Shared.amap φ) (↑(verts X)) (↑(verts Y)) ∧
      ∀ s ⊆ verts X, s ∈ X ↔ s.image (F43.Shared.amap φ) ∈ Y := by
  classical
  let A := Ablk Q F u δ L b
  let I := negativeTypes Q F u δ L b
  let c := jColour F
  let k := if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod
  let dg := U17Aux.dGrp Q δ hδ
  let w := k * b⁻¹
  let φ := linkCoord Q F u δ L b e
  have hI (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u δ L b h
  obtain ⟨v,hv⟩ := (F58.BaseApi.stab_sigma_iff Q.cs Q.chi I c hI cs e hr ι hi _).1
    (twisted_negative_stab Q F u δ L b hδ h2 hn)
  change b⁻¹ * u * dg b = k * ι v * k⁻¹ at hv
  have hkk : k*k = 1 := F58.ProjApi.z_mul_self Q.cs Q.chi I c hI
  have hki : k⁻¹ = k := inv_eq_of_mul_eq_one_left hkk
  have hdk : dg k = k := diagram_word Q δ I c hδ h2 hI (type_stable Q F u δ L b hδ h2)
  have heq : w * u = ι v * dg w := by
    calc w*u = k * (b⁻¹*u*dg b) * (dg b)⁻¹ := by dsimp only [w]; group
         _ = ι v * dg w := by
           rw [hv]; dsimp only [w]; rw [map_mul,map_inv,hdk,hki]
           simp only [← mul_assoc,hkk,one_mul]
  obtain ⟨P,hform,hact,hpt⟩ := point_projection Q cs e he hM ι hi
  let dD := Finsupp.lmapDomain ℝ ℝ de
  have hdM (i j : D) : N i j = N (de i) (de j) := by
    rw [hM,hM (de i),hde,hde,hδ.1]
  have hPd (x) : P (dlin Q δ x) = dD (P x) := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero cs
    intro j
    obtain ⟨i,rfl⟩ := de.surjective j
    rw [map_sub,hform,hde,U17Aux.form_dlin_simple Q δ hδ]
    exact sub_eq_zero.mpr ((hform x i).symm.trans (F49.BaseApi.form_mapDomain de hdM i (P x)).symm)
  have hEd (a : D →₀ ℝ) : Finsupp.mapDomain e (dD a) = dlin Q δ (Finsupp.mapDomain e a) := by
    change Finsupp.mapDomain e (Finsupp.mapDomain de a) = Finsupp.mapDomain δ (Finsupp.mapDomain e a)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (fun f : D → Q.B => Finsupp.mapDomain f a) (funext hde)
  have H := parabolic_link_sheets Q F u δ L b cs χ e he hr hM hc ι hi b (base_sheet Q F u δ L b hδ h2 hn)
  have Hpt (x : CPFVtx Q.B) : (φ x).pt = P (vec Q w x.pt) := by
    change (F58.psiJ0 _ _ _ _ _).pt = _
    rw [hpt]; change P (vec Q k (vec Q b⁻¹ _)) = _
    rw [← vec_mul]
  have hp (a : D →₀ ℝ) : vec Q (Q.chi.prod (!c)) (Finsupp.mapDomain e a) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!c)) a) := by
    rw [show vec Q (Q.chi.prod (!c)) (Finsupp.mapDomain e a) = _ from
      F49.BaseApi.prod_mapDomain Q.cs Q.chi cs χ e he hM hc (!c) a]
    rw [Finset.sum_eq_zero,sub_zero]
    intro i h
    simp only [Finset.mem_filter] at h
    obtain ⟨_,hh,hi⟩ := h
    have hm : i ∈ I := by
      by_contra hn; obtain ⟨j,hj⟩ := (hr i).1 hn; exact hi j hj
    have hbad := (hI i hm).symm.trans hh
    cases hbc : c <;> simp [hbc] at hbad
  have hlin (x : CPFVtx Q.B) : P (vec Q w (pLin Q u δ x.pt)) =
      F16.CoxeterSystem.geometricRepresentation cs v (dD (φ x).pt) := by
    change P (vec Q w (vec Q u (dlin Q δ x.pt))) = _
    rw [← vec_mul,heq,vec_mul,hact,Hpt,← hPd]
    exact congrArg (fun y => F16.CoxeterSystem.geometricRepresentation cs v (P y))
      (U17Aux.grp_dGrp_dlin Q δ hδ w x.pt)
  let T := pieceT Q (some F) u δ
  let T' := fun y => restrictedAction cs χ v c (dact de y)
  refine ⟨v,hv,?_⟩
  rw [negative_link Q F u δ L b hδ h2 hn]
  have Hmap := negative_link_maps Q F u δ L b hδ h2 hn
  have htr := F43.Transport.vmap_orbitC (link (cpf Q.cs Q.chi) (underlying Q A)) (cpf cs χ) T T' φ
    (link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u δ (negative_face Q F u δ L b hδ h2 hn)))
    (F16.cpf_isComplex cs χ) Hmap H.1 H.2.1 (by
      intro x hx
      have hx' := (F11.Iso.mem_verts _ x).mp hx
      have hxv := F16.cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.mp hx').1 (Finset.mem_singleton_self x)
      have hrx := H.2.2.1 x hx
      have htx := H.2.2.1 (T x) (Hmap hx)
      change Finsupp.mapDomain e (φ x).root = x.root at hrx
      change Finsupp.mapDomain e (φ (T x)).root = (T x).root at htx
      have hrD : Finsupp.mapDomain e (dD (φ x).root) = dlin Q δ x.root := by rw [hEd,hrx]
      have hn' : colourNegative Q.chi.colour c (dlin Q δ x.root) ↔ colourNegative χ.colour c (dD (φ x).root) := by
        rw [← hrD]; exact colourNegative_map e he _ _ hc c _
      have hT := twisted_formula Q F u δ hδ x hxv
      change T x = restrictedAction Q.cs Q.chi u c (dact δ x) at hT
      change φ (T x) = restrictedAction cs χ v c (dact de (φ x))
      unfold restrictedAction at hT ⊢
      change T x = if colourNegative Q.chi.colour c (dlin Q δ x.root) then _ else _ at hT
      change φ (T x) = if colourNegative χ.colour c (dD (φ x).root) then _ else _
      by_cases hy : colourNegative Q.chi.colour c (dlin Q δ x.root)
      · rw [if_pos hy] at hT
        rw [if_pos (hn'.mp hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          exact htx.trans ((congrArg CPFVtx.root hT).trans hrD.symm)
        · rw [Hpt]; exact (congrArg (fun a => P (vec Q w a)) (congrArg CPFVtx.pt hT)).trans (hlin x)
      · rw [if_neg hy] at hT
        rw [if_neg (mt hn'.mpr hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          rw [htx,show (T x).root = vec Q (Q.chi.prod (!c)) (dlin Q δ x.root) from congrArg CPFVtx.root hT,← hrD,hp] <;> rfl
        · rw [Hpt,show (T x).pt = -pLin Q u δ x.pt from congrArg CPFVtx.pt hT]
          change P (grp Q w (-pLin Q u δ x.pt)) = _
          rw [map_neg,map_neg]; exact congrArg Neg.neg (hlin x))
  exact ⟨htr.1,htr.2.1⟩

include he hr hM hc hi hde in
theorem twisted_link_pair (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ) (ho : IsBlockOrder Q L tb) :
    let c := jColour F
    let k := twistWord Q F u δ L b
    let A := Ablk Q F u δ L b
    let idx := sheetIndex Q F u δ L b ι
    ∃ v : G, b⁻¹ * u * U17Aux.dGrp Q δ hδ b = k * ι v * k⁻¹ ∧
      let Y := orbitC (cpf cs χ) (fun y => restrictedAction cs χ v c (dact de y))
      SimpIso (link (piece Q (some F) u δ) A) Y ∧
        ∀ i : ℤ, Nonempty (relHomology (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b) i ≃ₗ[ℤ]
          relHomology (sheetLayer cs χ Y (fun q => tb (idx q) = tb b))
            (sheetLayer cs χ Y (fun q => tb (idx q) < tb b)) i) := by
  obtain ⟨v,hv,h⟩ := parabolic_action_link_data Q F u δ L b cs χ e he hr hM hc ι hi de hde hδ h2 hn
  exact ⟨v,hv,parabolic_time_pair Q F u δ L tb b cs χ e he hr hM hc ι hi hδ h2 hn ho _ h⟩

include he hr hM hc hi hde in
theorem identity_link_nfree (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (ho : IsBlockOrder Q L tb) (hin : Function.Injective ι) (v : G)
    (hv : b⁻¹ * u * U17Aux.dGrp Q δ hδ b = twistWord Q F u δ L b * ι v * (twistWord Q F u δ L b)⁻¹) :
    let Y := orbitC (cpf cs χ) (fun y => restrictedAction cs χ v (jColour F) (dact de y))
    ∀ a ∈ verts Y, rawSheet cs χ 1 {a} → ¬ (∀ x ∈ a.val, colourNegative χ.colour (jColour F) x.root) := by
  classical
  intro Y a ha hsh hN
  let X := link (piece Q (some F) u δ) (Ablk Q F u δ L b)
  let φ := linkCoord Q F u δ L b e
  let f := F43.Shared.amap φ
  obtain ⟨v',hv',hb,hf⟩ := parabolic_action_link_data Q F u δ L b cs χ e he hr hM hc ι hi de hde hδ h2 hn
  have hvv : v' = v := hin (mul_left_cancel (mul_right_cancel (hv'.symm.trans hv)))
  subst v'
  obtain ⟨d,hd,heq⟩ := hb.surjOn ha
  have hdx : {d} ∈ X := (F11.Iso.mem_verts _ _).1 hd
  have hraw : rawSheet cs χ (1 : G) (Finset.image f {d}) := by rw [Finset.image_singleton,show f d = a from heq]; exact hsh
  have hdM := (mem_M_time Q F u δ L tb b cs χ e he hr hM hc ι hi hδ h2 hn ho hdx).2
    ⟨1,by simp [sheetIndex],hraw⟩
  apply (Finset.mem_filter.mp hdM).2 d (Finset.mem_singleton_self _)
  have H := parabolic_link_sheets Q F u δ L b cs χ e he hr hM hc ι hi b (base_sheet Q F u δ L b hδ h2 hn)
  have hlink : {d} ∈ orbitC (link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u δ L b))) (pieceT Q (some F) u δ) := by
    rwa [← negative_link Q F u δ L b hδ h2 hn]
  have hX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u δ (negative_face Q F u δ L b hδ h2 hn))
  refine ⟨(F16.atoms_spec _ _ _ (F18.PieceFix.mem_atoms_of_mem_orbitC _ _ {d} hlink d (by simp))).2.1,fun x hx => ?_⟩
  have hroot : Finsupp.mapDomain e (φ x).root = x.root := H.2.2.1 x (orbit_atom_raw_vertex hX hlink
    (Finset.mem_singleton_self _) hx)
  have him : φ x ∈ (f d).val := Finset.mem_image_of_mem _ hx
  rw [show f d = a from heq] at him
  obtain ⟨i,hc',hr'⟩ := hN _ him
  refine ⟨e i,?_,?_⟩
  · change Q.chi.colour (e i) = jColour F
    rw [← hc]; exact hc'
  · rw [← hroot,hr']
    change Finsupp.lmapDomain ℝ ℝ e (-simpleRoot i) = _
    rw [map_neg]
    exact congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e i).symm

end TwistedParabolic

/-- The component-orbit calculation on the type-complement parabolic.
The block order on these sheets is the one induced by the ambient block order. -/
def OnParabolicSheets (P : ∀ (F : F16.Refl) (n : ℕ) {V : Type} [LinearOrder V],
    Finset (Finset V) → Finset (Finset V) → ℤ → Prop) : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B)
    (tb : Q.G → ℕ) (b z : Q.G) (hδ : IsColDiag Q δ) (h2 : δ * δ = 1),
    IsEndSwap Q δ → IsNF Q L u δ → Mixed Q u δ → CoreAllUpTo (Fintype.card Q.B) →
    IsPure (piece Q (some F) u δ) → IsBlockOrder Q L tb → IsBlockMin Q L b z →
    Rblk Q F u δ L b z = Ablk Q F u δ L b → (Ablk Q F u δ L b).Nonempty →
    let I := negativeTypes Q F u δ L b
    let D := ↥(Finset.univ \ I)
    let de := complementPerm Q F u δ L b hδ h2
    ∀ (G : Type) [Group G] [Finite G] (N : CoxeterMatrix D) (cs : CoxeterSystem N G)
      (χ : Bicolouring cs) (ι : G →* Q.G),
      (∀ i j : D, N i j = Q.M i.val j.val) → (∀ i : D, χ.colour i = Q.chi.colour i.val) →
      (∀ i : D, ι (cs.simple i) = Q.cs.simple i.val) → Function.Injective ι →
      ι.range = parabolic Q.cs (↑I)ᶜ →
      ∀ v : G, b⁻¹ * u * U17Aux.dGrp Q δ hδ b =
          twistWord Q F u δ L b * ι v * (twistWord Q F u δ L b)⁻¹ →
        let Y := orbitC (cpf cs χ) (fun y => restrictedAction cs χ v (jColour F) (dact de y))
        let idx := sheetIndex Q F u δ L b ι
        let U := sheetLayer cs χ Y (fun q => tb (idx q) = tb b)
        let O := sheetLayer cs χ Y (fun q => tb (idx q) < tb b)
        0 ≤ dim Y → ¬ U ⊆ O → P F (Fintype.card Q.B) U O (dim Y)

def ParabolicFactorStep : Prop :=
  OnParabolicSheets (fun _ _ {_} [_] U O d => ∀ i < d, Subsingleton (relHomology U O i))

theorem of_parabolic_factor_step (hfactor : ParabolicFactorStep) : HXT6.T6TW := by
  classical
  intro Q F u δ L hδ h2 hend hn hm core hp tb ho b z hz hr
  by_cases hA : Ablk Q F u δ L b = ∅
  · exact EMPTYA Q F u δ L tb b z le_rfl core hδ h2 hn hm ho hz hA
  let A := Ablk Q F u δ L b
  let K := piece Q (some F) u δ
  let M := Mblk Q F u δ L b
  let M' := Mpblk Q F u δ L tb b
  apply (U04Aux.step_iff_below M M' (dim K - A.card)
    (fun _ hs => complementary_card_bound Q F u δ L b hδ h2 hn hs)).2
  by_cases hd : dim K - A.card ≤ -1
  · exact fun i hi => homology_below_neg_one (M \ M') i (hi.trans_le hd)
  let I := negativeTypes Q F u δ L b
  let D := Finset.univ \ I
  obtain ⟨G,inst,N,cs,χ,ι,hM,hχ,hi,hin,hrange⟩ := U04Aux.restrict_types Q I
  letI : Group G := inst
  letI : Finite G := Finite.of_injective ι hin
  let e : D → Q.B := Subtype.val
  have hcom (i : Q.B) : i ∉ I ↔ ∃ j : D, e j = i := by
    constructor
    · intro h
      exact ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact (Finset.mem_sdiff.mp j.property).2
  let de := complementPerm Q F u δ L b hδ h2
  have heδ (j : D) : e (de j) = δ (e j) := rfl
  obtain ⟨v,hv,hiso,hpair⟩ := twisted_link_pair Q F u δ L tb b cs χ e Subtype.val_injective
    hcom hM hχ ι hi de heδ hδ h2 hn ho
  let Y := orbitC (cpf cs χ) (fun y => restrictedAction cs χ v (jColour F) (dact de y))
  let idx := sheetIndex Q F u δ L b ι
  let U := sheetLayer cs χ Y (fun q => tb (idx q) = tb b)
  let O := sheetLayer cs χ Y (fun q => tb (idx q) < tb b)
  have hdim : dim K - A.card = dim Y := by
    rw [← U04Aux.dim_pure_link (U04Aux.piece_complex Q F u δ) hp (negative_face Q F u δ L b hδ h2 hn)]
    exact (F11.simpIso_homIso _ _ hiso).1
  intro i hit
  haveI hsub : Subsingleton (relHomology U O i) := by
    by_cases h : U ⊆ O
    · change Subsingleton (homology (U \ O) i)
      rw [Finset.sdiff_eq_empty_iff_subset.mpr h]
      letI : IsEmpty (faces (∅ : Finset (Finset (AtomOf (CPFVtx D)))) i) :=
        ⟨fun x => Finset.notMem_empty x.val (Finset.mem_filter.mp x.property).1⟩
      infer_instance
    · exact hfactor Q F u δ L tb b z hδ h2 hend hn hm core hp ho hz hr
        (Finset.nonempty_iff_ne_empty.mpr hA) G N cs χ ι hM hχ hi hin hrange v hv
        (show 0 ≤ dim Y by omega) h i (hit.trans_eq hdim)
  exact (Classical.choice (hpair i)).injective.subsingleton

open U16Aux in
theorem restricted_extreme (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ*δ=1)
    (s : ℝ) (hs : s*s=1) (ht : FixTriv Q u δ (-s)) :
    LowerVanishing (restrictedFaces Q F u δ s) := by
  classical
  by_cases hodd : s ≠ 1 ∧ ¬ Even Q.chi.order
  · exact restricted_odd Q F u δ hδ s hodd.1 hodd.2
  by_cases hdim : dim (restrictedFaces Q F u δ s) ≤ 0
  · exact lower_dim_zero _ (restricted_complex Q F u δ s) hdim
  by_cases hrank : Module.finrank ℝ (LinearMap.ker (pLin Q u δ - s • LinearMap.id)) ≤ 1
  · exact restricted_vanishing_rank_one Q F u δ s hrank
  obtain ⟨v,L,hflat⟩ := standard_eigenspace Q u δ hδ hd s hs ht
  letI : Fintype (F2.CoxVertex Q.cs) := Fintype.ofFinite _
  letI : LinearOrder (F2.CoxVertex Q.cs) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨e,hiso⟩ := restricted_cox_iso Q F u δ hδ hd s hs ht (by tauto) v L hflat
  apply (F11.simpIso_lowerVanishing _ _ hiso).mp
  apply local_colour_vanishing
  intro w hw i hi k hk hlen hx hsub j hj hnj
  exact exchange_colour Q u δ hδ s hs ht v L hflat w k hw hx i j hk hsub hj hnj

theorem good_of_fixPlus (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hp : FixTriv Q u δ 1) :
    GoodG (piece Q (some F) u δ) := by
  have ht : FixTriv Q u δ (-(-1 : ℝ)) := by simpa using hp
  exact (U16Aux.restricted_faces_iff Q F u δ hδ h2 (-1) (by norm_num) ht).mpr
    (restricted_extreme Q F u δ hδ h2 (-1) (by norm_num) ht)

theorem full_parabolic_of_fixPlus (hδ : IsColDiag Q δ) (h2 : δ * δ = 1)
    (hn : IsNF Q L u δ) (hp : FixTriv Q u δ 1) : L = Finset.univ := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  obtain ⟨_,hwall,hstab⟩ := U18Aux.eL_mem_closedChamber Q L ω hw
  have hzero : U18Aux.eL Q L ω = 0 := by
    apply hp
    change grp Q u (dlin Q δ (U18Aux.eL Q L ω)) = _
    rw [dlin_eL Q u δ L hδ h2 hn ω hw,(hstab u).mpr hn.2.1,one_smul]
  apply Finset.eq_univ_of_forall
  intro i
  change i ∈ (↑L : Set Q.B)
  rw [← hwall,hzero]
  change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) 0 = 0
  exact map_zero _

theorem single_block (hfull : L = Finset.univ) (ho : IsBlockOrder Q L tb) :
    Ublk Q F u δ L b = piece Q (some F) u δ ∧ Oblk Q F u δ L tb b = ∅ := by
  classical
  subst L
  have hP : parabolic Q.cs (↑(Finset.univ : Finset Q.B)) = ⊤ := by
    rw [Finset.coe_univ,F16.Glue.parabolic_univ]
  constructor
  · ext σ
    constructor
    · exact fun hs => (Finset.mem_filter.mp hs).1
    · intro hs
      obtain ⟨f,hf,w,hw⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mp (cpf_union Q F u δ hs)
      refine Finset.mem_filter.mpr ⟨hs,w*b⁻¹,?_,?_⟩
      · rw [hP]; trivial
      · rw [mul_assoc,inv_mul_cancel,mul_one]
        intro a ha x hx
        obtain ⟨r,hr,heq⟩ := (hw x).mp (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
        rw [← heq]
        rfl
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro σ hs
    obtain ⟨_,b',hlt,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).2
    have he : tb b = tb b' := (ho.1 _ _).mpr (by rw [hP]; trivial)
    omega

theorem empty_in_block : ∅ ∈ Ublk Q F u δ L b := by
  classical
  refine Finset.mem_filter.mpr ⟨(U04Aux.piece_complex Q F u δ).1,1,(parabolic Q.cs ↑L).one_mem,?_⟩
  simp [InSheet]

theorem empty_old (he : ∃ b', tb b' < tb b)
    (h : ∅ ∈ Ublk Q F u δ L b) : ∅ ∈ Kbefore Q F u δ L tb b := by
  classical
  obtain ⟨b', hb'⟩ := he
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, b', hb', 1,
    (F16.parabolic Q.cs ↑L).one_mem, ?_⟩
  simp [InSheet]

theorem nfree_block_of_fixMinus (hδ : IsColDiag Q δ) (h2 : δ * δ = 1)
    (hm : FixTriv Q u δ (-1)) (hA : Ablk Q F u δ L b = ∅) :
    Ublk Q F u δ L b = {∅} := by
  classical
  ext σ
  rw [Finset.mem_singleton]
  constructor
  · intro hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hav := U18Aux.mem_piece_sub_verts (Finset.mem_filter.mp hs).1 ha
    have hxv := U18Aux.verts_piece_sub_cpf Q F u δ hav
    have hraw : a.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) := by
      rw [piece,F16.verts_orbitC,Finset.mem_map] at hav
      obtain ⟨t,ht,rfl⟩ := hav
      exact ht
    have hn : IsNAtom Q F a := by
      refine ⟨hxv.2.1,?_⟩
      intro y hy
      have hfix := U16Aux.points_fixed_on_atom Q F u δ hδ h2 1 (by norm_num) hm hraw hy
      have hret := ((U16Aux.fixed_iff_retained Q F u δ hδ h2 1 (by norm_num) hm y
        (hxv.2.2.2 y hy)).mp hfix).2
      exact (show (∃ i, InJ Q F i ∧ y.root = -simpleRoot i) ∧ dlin Q δ y.root = y.root
        from by simpa [U16Aux.retainedLabel] using hret).1
    have hab : a ∈ Ablk Q F u δ L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,hs,ha⟩,hn⟩
    exact Finset.notMem_empty a (hA ▸ hab)
  · rintro rfl
    exact empty_in_block Q F u δ L b

theorem FACTOR (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hnf : IsNF Q L u δ) {n : ℕ} (hrank : Fintype.card Q.B ≤ n)
    (hc : CoreAllUpTo n) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hA : Ablk Q F u δ L b = ∅)
    (hminus : FixTriv Q u δ (-1) → (¬ ∃ b', tb b' < tb b) → dim (piece Q (some F) u δ) ≤ -1) :
    CoreAt Q F u δ L tb b := by
  classical
  by_cases hm : Mixed Q u δ
  · exact mixed_nfree_step Q F u δ L tb b z hrank hc hδ h2 hnf hm ho hz hA
  unfold CoreAt
  apply (U04Aux.step_iff_below _ _ _ ?_).2
  · by_cases hp : FixTriv Q u δ 1
    · obtain ⟨hU,hO⟩ := single_block Q F u δ L tb b (full_parabolic_of_fixPlus Q u δ L hδ h2 hnf hp) ho
      rw [hU,hO]
      intro i hi
      change Subsingleton (homology (piece Q (some F) u δ \ ∅) i)
      simpa only [Finset.sdiff_empty] using (good_of_fixPlus Q F u δ hδ h2 hp).1 i hi
    · have hn : FixTriv Q u δ (-1) := by by_contra hx; exact hm ⟨hp,hx⟩
      by_cases he : ∃ b', tb b' < tb b
      · have hO : Oblk Q F u δ L tb b = Ublk Q F u δ L b := by
          ext τ
          refine ⟨fun h => (Finset.mem_filter.mp h).1, fun ht => Finset.mem_filter.mpr ⟨ht,?_⟩⟩
          have hτ := ht
          rw [nfree_block_of_fixMinus Q F u δ L b hδ h2 hn hA,Finset.mem_singleton] at hτ
          subst τ
          exact empty_old Q F u δ L tb b he ht
        rw [hO]
        exact fun i hi => (U04Aux.equal_step _ (dim (piece Q (some F) u δ))).1 i hi.ne
      · exact fun i hi => homology_below_neg_one _ i (hi.trans_le (hminus hn he))
  · intro τ ht
    have h := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mp ht).1
    unfold dim
    omega

local instance boolPairOrder : LinearOrder (Bool × Bool) :=
  LinearOrder.lift' (fun x : Bool × Bool => (toLex x : Bool ×ₗ Bool)) toLex.injective

local instance boolTripleOrder : LinearOrder (Bool × (Bool × Bool)) :=
  LinearOrder.lift' (fun x : Bool × (Bool × Bool) => (toLex x : Bool ×ₗ (Bool × Bool))) toLex.injective

/-- In the rank-one sheet coordinates the first bit denotes a negative simple label and
the second bit the sheet. This is the vertex paired with it on the opposite end. -/
def swappedRightVertex (inJ : Bool) (x : Bool × Bool) : Bool × Bool :=
  if inJ then (x.1, if x.1 then x.2 else !x.2) else (!x.1,x.2)

def swappedSheetVertices (inJ : Bool) (s : Bool × Bool) : Finset (Bool × Bool) :=
  Finset.univ.filter fun x => x.2 = s.1 ∧ (swappedRightVertex inJ x).2 = s.2

def swappedSheet (inJ : Bool) (s : Bool × Bool) : Finset (Finset (Bool × Bool)) :=
  (swappedSheetVertices inJ s).powerset.filter fun t => t.card ≤ 1

open Classical in
noncomputable def swappedOld (inJ : Bool) (tb : Bool × Bool → ℕ) (s : Bool × Bool) :=
  (swappedSheet inJ s).filter fun t => ∃ s', tb s' < tb s ∧ t ∈ swappedSheet inJ s'

theorem swapped_sheet_table (j l r n : Bool) :
    (n,l) ∈ swappedSheetVertices j (l,r) ↔
      if j then (if n then l = r else (!l) = r) else l = r := by
  cases j <;> cases n <;> simp [swappedSheetVertices,swappedRightVertex]

theorem swapped_old_table (j : Bool) (tb : Bool × Bool → ℕ) (s : Bool × Bool) :
    swappedOld j tb s = if ∃ s', tb s' < tb s then {∅} else ∅ := by
  classical
  have he (t : Bool × Bool) : ∅ ∈ swappedSheet j t := by simp [swappedSheet]
  ext t
  by_cases h : ∃ s', tb s' < tb s
  · rw [if_pos h,Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨hs,s',hlt,hs'⟩ := Finset.mem_filter.mp ht
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h1 := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hx)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs').1 hx)).2
      have eq : s = s' := Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
      exact (ne_of_lt hlt) (congrArg tb eq.symm)
    · rintro rfl
      obtain ⟨s',hlt⟩ := h
      exact Finset.mem_filter.mpr ⟨he s,s',hlt,he s'⟩
  · rw [if_neg h]
    exact ⟨fun ht => by obtain ⟨_,s',hlt,_⟩ := Finset.mem_filter.mp ht; exact (h ⟨s',hlt⟩).elim,
      fun ht => (Finset.notMem_empty _ ht).elim⟩

/-- The four-sheet relative calculation for exchanged rank-one components. Either colour
of the two ends is allowed, and the equal-key sheets may occur in either order. -/
theorem SWAP (j : Bool) (tb : Bool × Bool → ℕ) (s : Bool × Bool)
    (hfirst : (¬ ∃ s', tb s' < tb s) → s.1 = s.2) :
    StepGood (swappedSheet j s) (swappedOld j tb s) 0 := by
  classical
  let U := swappedSheet j s
  have hsize (t) (ht : t ∈ U) : t.card ≤ 1 := (Finset.mem_filter.mp ht).2
  have hcx : IsComplex U := by
    refine ⟨by simp [U,swappedSheet],?_⟩
    intro t ht f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hf.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)),(Finset.card_le_card hf).trans (hsize t ht)⟩
  apply (U04Aux.step_iff_below U _ 0 (by intro t ht; have := hsize t ht; omega)).2
  intro i hi
  change Subsingleton (homology (U \ swappedOld j tb s) i)
  rw [swapped_old_table]
  by_cases h : ∃ s', tb s' < tb s
  · rw [if_pos h]
    letI : IsEmpty (faces (U \ {∅}) i) := ⟨by
      rintro ⟨t,ht⟩
      obtain ⟨ht,hcard⟩ := Finset.mem_filter.mp ht
      have he : t = ∅ := Finset.card_eq_zero.mp (by omega)
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_singleton.mpr he)⟩
    infer_instance
  · rw [if_neg h,Finset.sdiff_empty]
    have hx : (true,s.1) ∈ swappedSheetVertices j s := by
      obtain ⟨l,r⟩ := s
      cases j <;> simp_all [swappedSheetVertices,swappedRightVertex]
    have hv : {(true,s.1)} ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),by simp⟩
    have hsup := Finset.le_sup (f := Finset.card) hv
    have hupper : U.sup Finset.card ≤ 1 := Finset.sup_le hsize
    have hdim : dim U = 0 := by
      rw [Finset.card_singleton] at hsup
      unfold dim
      omega
    exact U16Aux.lower_dim_zero U hcx hdim.le i (hi.trans_eq hdim.symm)

theorem minus_flat (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (hm : FixTriv Q u δ (-1)) (x : Q.B →₀ ℝ) :
    pLin Q u δ x = x ↔ ∀ k ∈ parabolic Q.cs ↑L, grp Q k x = x := by
  constructor
  · intro h k hk
    exact U04Aux.parabolic_fixes Q L ((hn.2.2 x).1 h).1 hk
  · intro hfix
    have hsimple (j) (hj : j ∈ L) := hfix _ (F2.CoxLinks.simple_mem_parabolic Q.cs hj)
    have hd (j) (hj : j ∈ L) : grp Q (Q.cs.simple j) (dlin Q δ x) = dlin Q δ x := by
      have h := U17Aux.grp_dGrp_dlin Q δ hδ (Q.cs.simple (δ j)) x
      rw [U17Aux.dGrp_simple,U17Aux.perm_inv_apply δ h2,hsimple _ ((hn.1 j).mp hj)] at h
      exact h
    have hu := U04Aux.parabolic_fixes Q L hd hn.2.1
    have he : x - dlin Q δ x = 0 := by
      apply hm
      change grp Q u (dlin Q δ (x - dlin Q δ x)) = _
      rw [map_sub,U17Aux.dlin_dlin Q δ h2,map_sub,hu,hfix _ hn.2.1]
      simp only [neg_one_smul,neg_sub]
    exact (hn.2.2 x).2 ⟨hsimple,(sub_eq_zero.mp he).symm⟩

open U16Aux in
/-- A selected chamber ray yields a selected type at the standard chamber. -/
theorem first_retained_type (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (hm : FixTriv Q u δ (-1)) (w : Q.G) (i : Q.B) (hi : InJ Q F i)
    (hf : ∀ k ∈ parabolic Q.cs ↑L, grp Q k (grp Q w (weight Q i)) = grp Q w (weight Q i)) :
    ∃ j, InJ Q F j ∧ j ∉ L := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  letI : Fintype (F2.CoxVertex Q.cs) := Fintype.ofFinite _
  letI : LinearOrder (F2.CoxVertex Q.cs) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : DecidableEq (F2.CoxVertex Q.cs) := (inferInstance : LinearOrder (F2.CoxVertex Q.cs)).toDecidableEq
  let c := jColour F
  have hflat (y) : pLin Q u δ y = (1:ℝ) • y ↔
      ∀ k ∈ parabolic Q.cs ↑L, grp Q k (grp Q 1 y) = grp Q 1 y := by
    simpa only [one_smul,grp,map_one,Module.End.one_apply] using minus_flat Q u δ L hδ h2 hn hm y
  have hcount : ∀ p q : Q.G, adapted Q ↑L p → adapted Q ↑L q →
      (retainedTypes Q ↑L c p).card = (retainedTypes Q ↑L c q).card := by
    apply retained_count_descent
    intro t ht a ha k hk hlen hx hsub
    exact retained_card_exchange Q ↑L c t _ a ht hx hsub
      (fun j hj hj' => exchange_colour Q u δ hδ 1 (by norm_num) hm 1 ↑L hflat t k ht hx a j hk hsub hj hj')
  let ray : F2.CoxVertex Q.cs := ⟨i,(w : Q.G ⧸ F2.maxParabolic Q.cs i)⟩
  have hr : ray ∈ selectedRays Q ↑L c :=
    (selectedRays_iff Q ↑L c ray).2 ⟨hi,by simpa only [ray,rayPoint_mk] using hf⟩
  have hrw : ray ∈ F2.chamber Q.cs w := F2.CoxLinks.mk_mem_chamber Q.cs w i
  have hface := F2.CoxLinks.mem_of_subset_chamber Q.cs (Finset.singleton_subset_iff.mpr hrw)
  obtain ⟨t,_,hdesc,hsub⟩ := (chamber_partition Q).cover {ray} hface
  have ht := adapted_minimal Q ↑L c {ray} t (Finset.singleton_subset_iff.mpr hr) hsub hdesc
  have hmem : ray ∈ F2.chamber Q.cs t ∩ selectedRays Q ↑L c :=
    Finset.mem_inter.mpr ⟨hsub (Finset.mem_singleton_self _),hr⟩
  have hpos := Finset.card_pos.mpr ⟨ray,hmem⟩
  have hbase : adapted Q ↑L (1 : Q.G) := fun j _ => ⟨j,by simp⟩
  rw [adapted_card Q ↑L c t ht,hcount t 1 ht hbase] at hpos
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨_,hc,hout⟩ := Finset.mem_filter.mp hj
  exact ⟨j,hc,fun hjL => hout ⟨j,hjL,by simp⟩⟩

theorem first_type_of_face (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (hm : FixTriv Q u δ (-1)) {σ} (hσ : σ ∈ piece Q (some F) u δ) (hne : σ.Nonempty) :
    ∃ j, InJ Q F j ∧ j ∉ L := by
  classical
  obtain ⟨a,ha⟩ := hne
  have hav := U18Aux.mem_piece_sub_verts hσ ha
  have hcpf := U18Aux.verts_piece_sub_cpf Q F u δ hav
  obtain ⟨y,hy⟩ := hcpf.2.1
  have hyV := hcpf.2.2.2 y hy
  rw [piece,F16.verts_orbitC,Finset.mem_map] at hav
  obtain ⟨t,ht,rfl⟩ := hav
  have hyfix := U16Aux.points_fixed_on_atom Q F u δ hδ h2 1 (by norm_num) hm ht hy
  obtain ⟨hpt,hret⟩ := (U16Aux.fixed_iff_retained Q F u δ hδ h2 1 (by norm_num) hm y hyV).mp hyfix
  obtain ⟨⟨i,hi,hr⟩,_⟩ := (show (∃ i, InJ Q F i ∧ y.root = -simpleRoot i) ∧ dlin Q δ y.root = y.root
    from by simpa [U16Aux.retainedLabel] using hret)
  obtain ⟨_,g,hg⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi y).1 hyV
  have hw : y.pt = grp Q (g * (cw Q)⁻¹) (lam Q (-simpleRoot i)) := by
    rw [hg,hr]
    simp only [lam,grp,map_mul,Module.End.mul_apply,Representation.inv_self_apply]
  apply first_retained_type Q F u δ L hδ h2 hn hm (g * (cw Q)⁻¹) i hi
  intro k hk
  have h := (minus_flat Q u δ L hδ h2 hn hm y.pt).mp (by simpa only [one_smul] using hpt) k hk
  rw [hw] at h
  cases hc : Q.chi.colour i
  · simpa only [U16Aux.weight,U16Aux.baseLabel,hc,Bool.false_eq_true,if_false] using h
  · rw [HXU06.U06sAux.lam_neg,map_neg,map_neg] at h
    simpa only [U16Aux.weight,U16Aux.baseLabel,hc,if_true] using neg_injective h

theorem first_negative_atom (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (hm : FixTriv Q u δ (-1)) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (he : ¬ ∃ w, tb w < tb b) (i : Q.B) (hi : InJ Q F i) (hout : i ∉ L) :
    (Ablk Q F u δ L b).Nonempty := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hgen (j) (hj : j ∈ L) : grp Q (Q.cs.simple j) (ω i) = ω i := by
    have hji : j ≠ i := fun hh => hout (hh ▸ hj)
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,hw i j,if_neg hji]
    simp
  have hω := (minus_flat Q u δ L hδ h2 hn hm (ω i)).2
    (fun _ hk => U04Aux.parabolic_fixes Q L hgen hk)
  have hωδ := ((hn.2.2 _).1 hω).2
  rw [U18Aux.dlin_omega Q δ hδ h2 ω hw] at hωδ
  have hδi : δ i = i := by
    by_contra hh
    have h := hw (δ i) i
    rw [hωδ,hw i i,if_pos rfl,if_neg (Ne.symm hh)] at h
    norm_num at h
  let x : CPFVtx Q.B := ⟨-simpleRoot i,lam Q (-simpleRoot i)⟩
  have hv : x ∈ verts (cpf Q.cs Q.chi) := (F44.Vert.mem_verts_cpf Q.cs Q.chi x).2
    ⟨F44.Vert.neg_simpleRoot_mem_aPos Q.cs i,cw Q,rfl⟩
  have hroot : dlin Q δ x.root = x.root := by
    change dlin Q δ (-simpleRoot i) = -simpleRoot i
    rw [map_neg,show dlin Q δ (simpleRoot i) = simpleRoot (δ i) from Finsupp.mapDomain_single,hδi]
  have hfix : pieceT Q (some F) u δ x = x := by
    apply (U16Aux.fixed_iff_retained Q F u δ hδ h2 1 (by norm_num) hm x hv).2
    constructor
    · change pLin Q u δ (lam Q (-simpleRoot i)) = (1:ℝ) • lam Q (-simpleRoot i)
      rw [U18Aux.lam_neg_simpleRoot Q F ω hw i hi,map_smul,hω,one_smul]
    · simpa [U16Aux.retainedLabel] using
        (show (∃ j, InJ Q F j ∧ x.root = -simpleRoot j) ∧ dlin Q δ x.root = x.root from ⟨⟨i,hi,rfl⟩,hroot⟩)
  let a : AtomOf (CPFVtx Q.B) := ⟨{x}⟩
  have hcpf := (Finset.mem_filter.mp hv).2
  have hat : {x} ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) := by
    refine Finset.mem_filter.mpr ⟨hcpf,Finset.singleton_nonempty _,by simp [hfix],?_⟩
    intro t _ ht htne _
    obtain ⟨y,hy⟩ := htne
    exact Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (ht hy)) ▸ hy))
  have hk : {a} ∈ piece Q (some F) u δ := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨{x},hat,rfl⟩)),?_⟩
    simpa [a] using hcpf
  obtain ⟨g,hg,hgz⟩ := hz.1
  have h1 := U04Aux.Extreme.first_min_one Q L tb b z ho hz he
  have hc : cw Q * cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hb : g*b = cw Q := by
    calc g*b = (g*b*cw Q)*cw Q := by rw [mul_assoc,hc,mul_one]
         _ = cw Q := by rw [← hgz,h1,one_mul]
  have hub : {a} ∈ Ublk Q F u δ L b := by
    refine Finset.mem_filter.mpr ⟨hk,g,hg,?_⟩
    intro a' ha' y hy
    obtain rfl := Finset.mem_singleton.mp ha'
    obtain rfl := Finset.mem_singleton.mp hy
    rw [hb]
    rfl
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{a},hub,Finset.mem_singleton_self _⟩,?_⟩⟩
  refine ⟨Finset.singleton_nonempty _,fun y hy => ?_⟩
  obtain rfl := Finset.mem_singleton.mp hy
  exact ⟨i,hi,rfl⟩

theorem minus_first_dimension (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (hm : FixTriv Q u δ (-1)) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hA : Ablk Q F u δ L b = ∅) (he : ¬ ∃ w, tb w < tb b) :
    dim (piece Q (some F) u δ) ≤ -1 := by
  have hbound : (piece Q (some F) u δ).sup Finset.card ≤ 0 := by
    apply Finset.sup_le
    intro σ hσ
    by_contra! hpos
    obtain ⟨i,hi,hout⟩ := first_type_of_face Q F u δ L hδ h2 hn hm hσ (Finset.card_pos.mp hpos)
    exact (Finset.nonempty_iff_ne_empty.mp (first_negative_atom Q F u δ L tb b z hδ h2 hn hm ho hz he i hi hout)) hA
  unfold dim
  omega

theorem irreducible_factor_step (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    {n : ℕ} (hrank : Fintype.card Q.B ≤ n) (hc : CoreAllUpTo n)
    (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hA : Ablk Q F u δ L b = ∅) :
    CoreAt Q F u δ L tb b := by
  apply FACTOR Q F u δ L tb b z hδ h2 hn hrank hc ho hz hA
  intro hm he
  exact minus_first_dimension Q F u δ L tb b z hδ h2 hn hm ho hz hA he

/-- An N-free block on an irreducible component fixed by the diagram involution. -/
structure StableBlock (F : F16.Refl) (n : ℕ) where
  C : CoxFactor
  v : C.G
  d : Equiv.Perm C.B
  J : Finset C.B
  t : C.G → ℕ
  a : C.G
  z : C.G
  rank_le : Fintype.card C.B ≤ n
  colour : IsColDiag C d
  involution : d * d = 1
  normal : IsNF C J v d
  order : IsBlockOrder C J t
  minimum : IsBlockMin C J a z
  nfree : Ablk C F v d J a = ∅

/-- The two possible component-orbit blocks in the link. -/
inductive OrbitBlock (F : F16.Refl) (n : ℕ) where
  | stable (B : StableBlock F n)
  | swapped (inJ : Bool) (t : Bool × Bool → ℕ) (s : Bool × Bool)
      (first : (¬ ∃ s', t s' < t s) → s.1 = s.2)
  | swappedEmpty

variable {F' : F16.Refl} {n : ℕ}

def orbitVertex : OrbitBlock F' n → Type
  | .stable B => AtomOf (CPFVtx B.C.B)
  | .swapped .. => Bool × Bool
  | .swappedEmpty => Bool × Bool

noncomputable instance orbitVertexOrder (B : OrbitBlock F' n) : LinearOrder (orbitVertex B) := by
  cases B <;> dsimp only [orbitVertex] <;> infer_instance

noncomputable def orbitUpper (B : OrbitBlock F' n) : Finset (Finset (orbitVertex B)) :=
  match B with
  | .stable C => Ublk C.C F' C.v C.d C.J C.a
  | .swapped j _ s _ => swappedSheet j s
  | .swappedEmpty => {∅}

noncomputable def orbitOld (B : OrbitBlock F' n) : Finset (Finset (orbitVertex B)) :=
  match B with
  | .stable C => Oblk C.C F' C.v C.d C.J C.t C.a
  | .swapped j t s _ => swappedOld j t s
  | .swappedEmpty => ∅

noncomputable def orbitDegree : OrbitBlock F' n → ℤ
  | .stable C => dim (piece C.C (some F') C.v C.d)
  | .swapped .. => 0
  | .swappedEmpty => -1

theorem orbit_block_step (core : CoreAllUpTo n) (B : OrbitBlock F' n) :
    StepGood (orbitUpper B) (orbitOld B) (orbitDegree B) := by
  cases B with
  | stable C =>
    exact irreducible_factor_step C.C F' C.v C.d C.J C.t C.a C.z
      C.colour C.involution C.normal C.rank_le core C.order C.minimum C.nfree
  | swapped j t s hf => exact SWAP j t s hf
  | swappedEmpty =>
    change StepGood ({∅} : Finset (Finset (Bool × Bool))) ∅ (-1)
    apply (U04Aux.step_iff_below _ _ _ (by rintro t ht; obtain rfl := Finset.mem_singleton.mp ht; simp)).2
    intro i hi
    letI : IsEmpty (faces (({∅} : Finset (Finset (Bool × Bool))) \ ∅) i) := ⟨by
      rintro ⟨t,ht⟩
      have h := (Finset.mem_filter.mp ht).2
      omega⟩
    change Subsingleton (homology (({∅} : Finset (Finset (Bool × Bool))) \ ∅) i)
    infer_instance

theorem old_block_down {t s : Finset (AtomOf (CPFVtx Q.B))}
    (ht : t ∈ Oblk Q F u δ L tb b) (hs : s ⊆ t) : s ∈ Oblk Q F u δ L tb b := by
  classical
  rw [Oblk,Finset.mem_filter] at ht ⊢
  exact ⟨U03Aux.block_down ht.1 hs,U03Aux.before_down Q F u δ L tb b t ht.2 s hs⟩

theorem orbit_block_complex (B : OrbitBlock F' n) :
    IsComplex (orbitUpper B) ∧ (orbitOld B = ∅ ∨ IsComplex (orbitOld B)) ∧ orbitOld B ⊆ orbitUpper B := by
  classical
  suffices H : IsComplex (orbitUpper B) ∧
      (∀ t ∈ orbitOld B, ∀ s ⊆ t, s ∈ orbitOld B) ∧ orbitOld B ⊆ orbitUpper B by
    refine ⟨H.1,?_,H.2.2⟩
    rcases (orbitOld B).eq_empty_or_nonempty with h | ⟨s,hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨H.2.1 s hs ∅ (Finset.empty_subset _),H.2.1⟩
  cases B with
  | stable C =>
    change IsComplex (Ublk C.C F' C.v C.d C.J C.a) ∧ _ ∧ _
    refine ⟨⟨empty_in_block C.C F' C.v C.d C.J C.a,fun _ h _ hh => U03Aux.block_down h hh⟩,?_,?_⟩
    · intro t ht s hs
      exact old_block_down C.C F' C.v C.d C.J C.t C.a ht hs
    · exact Finset.filter_subset _ _
  | swapped j t s hf =>
    have hdown (p : Bool × Bool) {v w : Finset (Bool × Bool)} (hv : v ∈ swappedSheet j p) (hw : w ⊆ v) :
        w ∈ swappedSheet j p := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (hw.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hv).1)),
          (Finset.card_le_card hw).trans (Finset.mem_filter.mp hv).2⟩
    change IsComplex (swappedSheet j s) ∧ (∀ t' ∈ swappedOld j t s, ∀ q ⊆ t', q ∈ swappedOld j t s) ∧
      swappedOld j t s ⊆ swappedSheet j s
    refine ⟨⟨by simp [swappedSheet],fun _ h _ hh => hdown s h hh⟩,?_,Finset.filter_subset _ _⟩
    intro a ha q hq
    simp only [swappedOld,Finset.mem_filter] at ha ⊢
    obtain ⟨hu,s',hh,hold⟩ := ha
    exact ⟨hdown s hu hq,s',hh,hdown s' hold hq⟩
  | swappedEmpty =>
    change IsComplex ({∅} : Finset (Finset (Bool × Bool))) ∧
      (∀ t ∈ (∅ : Finset (Finset (Bool × Bool))), ∀ s ⊆ t, s ∈ (∅ : Finset (Finset (Bool × Bool)))) ∧ _
    refine ⟨⟨Finset.mem_singleton_self _,?_⟩,by simp,Finset.empty_subset _⟩
    rintro t ht s hs
    obtain rfl := Finset.mem_singleton.mp ht
    exact Finset.mem_singleton.mpr (Finset.subset_empty.mp hs)

/-- The remaining geometric input identifies the new faces in the parabolic step
with the join of the new faces of its component orbits, with the link dimension. -/
def ComponentOrbitDecomposition : Prop :=
  OnParabolicSheets (fun F n {_} [_] U O d =>
    ∃ (r : ℕ) (B : Fin r → OrbitBlock F n), d = (∑ j, (orbitDegree (B j) + 1)) - 1 ∧
      ∀ i : ℤ, Nonempty (relHomology U O i ≃ₗ[ℤ]
        homology (joinF (fun j => orbitUpper (B j) \ orbitOld (B j))) i))

theorem of_component_orbits (hgeo : ComponentOrbitDecomposition) : HXT6.T6TW := by
  apply of_parabolic_factor_step
  intro Q F u δ L tb b z hδ h2 hend hn hm core hp ho hz hr ha
  dsimp only
  intro G inst fin N cs χ ι hM hχ hi hin hrange v hv hd hne i hit
  obtain ⟨r,B,hdegree,hiso⟩ := hgeo Q F u δ L tb b z hδ h2 hend hn hm core hp ho hz hr ha
    G N cs χ ι hM hχ hi hin hrange v hv hd hne
  haveI := U04Aux.joinFamily_below (fun j => orbitUpper (B j)) (fun j => orbitOld (B j))
    (fun j => orbitDegree (B j)) (fun j => (orbit_block_complex (B j)).1)
    (fun j => (orbit_block_complex (B j)).2.1) (fun j => (orbit_block_complex (B j)).2.2)
    (fun j k hk => (orbit_block_step core (B j)).1 k hk.ne) i (hit.trans_eq hdegree)
  exact (Classical.choice (hiso i)).injective.subsingleton

/-- A single orbit of nodes in the normal-form parabolic cannot be both nonempty
and proper. A nonzero fixed vector excludes the full parabolic. -/
theorem swapped_normal_form {D G : Type} [Fintype D] [Group G] [Finite G] {M : CoxeterMatrix D}
    (cs : CoxeterSystem M G) (de : Equiv.Perm D) (v : G) (L : Finset D)
    (htwo : ∀ i j, j = i ∨ j = de i) (hstable : ∀ i, i ∈ L ↔ de i ∈ L)
    (hv : v ∈ parabolic cs ↑L)
    (hx : ∃ x : D →₀ ℝ, x ≠ 0 ∧ ∀ i ∈ L, F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x = x) :
    L = ∅ ∧ v = 1 := by
  classical
  have he : L = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hall (j : D) : j ∈ L := (htwo i j).elim (fun h => h.symm ▸ hi)
      (fun h => h.symm ▸ (hstable i).1 hi)
    obtain ⟨x,hne,hfix⟩ := hx
    apply hne
    apply F58.BaseApi.form_eq_zero cs
    intro j
    have hj := hfix j (hall j)
    rw [F16.Glue.geometricRepresentation_simple_apply] at hj
    have h := congrArg (fun y : D →₀ ℝ => y j) hj
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
      F16.Glue.simpleRoot_apply_self,mul_one] at h
    linarith
  refine ⟨he,?_⟩
  simpa only [he,Finset.coe_empty,F16.Glue.parabolic_empty,Subgroup.mem_bot] using hv

/-- Hamming length of a rank-one product sheet in the frame based at (c,c). -/
def swappedLength (c : Bool) (s : Bool × Bool) : ℕ :=
  (if s.1 = c then 0 else 1) + (if s.2 = c then 0 else 1)

theorem swapped_step_of_order (j c : Bool) (t : Bool × Bool → ℕ) (s : Bool × Bool)
    (ho : ∀ p q, swappedLength c p < swappedLength c q → t p < t q) :
    StepGood (swappedSheet j s) (swappedOld j t s) 0 := by
  apply SWAP
  intro h
  by_contra hne
  apply h
  refine ⟨(c,c),ho _ _ ?_⟩
  obtain ⟨l,r⟩ := s
  cases c <;> cases l <;> cases r <;> simp_all [swappedLength]

open Classical in
/-- Faces in the join of the two discrete four-vertex rank-one complexes. -/
noncomputable def swappedRawFaces : Finset (Finset (Bool × (Bool × Bool))) :=
  Finset.univ.powerset.filter fun t => ∀ x ∈ t, ∀ y ∈ t, x.1 = y.1 → x = y

def swappedAction (j : Bool) (x : Bool × (Bool × Bool)) : Bool × (Bool × Bool) :=
  (!x.1,swappedRightVertex j x.2)

def swappedAtom (j : Bool) (x : Bool × Bool) : AtomOf (Bool × (Bool × Bool)) :=
  ⟨{(false,x),(true,swappedRightVertex j x)}⟩

theorem swappedRight_twice (j : Bool) (x : Bool × Bool) :
    swappedRightVertex j (swappedRightVertex j x) = x := by
  obtain ⟨n,s⟩ := x
  cases j <;> cases n <;> cases s <;> rfl

theorem swapped_faces_iff (t : Finset (Bool × (Bool × Bool))) :
    t ∈ swappedRawFaces ↔ ∀ x ∈ t, ∀ y ∈ t, x.1 = y.1 → x = y := by
  classical
  simp [swappedRawFaces]

theorem swapped_pair_raw_face (j : Bool) (x : Bool × Bool) : (swappedAtom j x).val ∈ swappedRawFaces := by
  apply (swapped_faces_iff _).2
  intro a ha b hb hh
  simp only [swappedAtom,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem all_atom_conditions {V : Type} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) (a : Finset V) :
    a ∈ atoms X T ↔ a ∈ X ∧ a.Nonempty ∧ a.image T = a ∧
      ∀ t ∈ X, t ⊆ a → t.Nonempty → t.image T = t → t = a := by
  classical
  exact @Finset.mem_filter _ _ _ _ _

theorem swapped_atoms_iff (j : Bool) (a : Finset (Bool × (Bool × Bool))) :
    a ∈ atoms swappedRawFaces (swappedAction j) ↔ ∃ x, a = (swappedAtom j x).val := by
  classical
  have next {t : Finset (Bool × (Bool × Bool))} (ht : t.image (swappedAction j) = t) {p} (hp : p ∈ t) :
      swappedAction j p ∈ t := ht ▸ Finset.mem_image_of_mem _ hp
  constructor
  · intro ha
    obtain ⟨hf,⟨⟨s,x⟩,hx⟩,hstay,_⟩ := (all_atom_conditions _ _ _).1 ha
    have hleft : ∃ p : Bool × Bool, (false,p) ∈ a := by
      cases s with
      | false => exact ⟨x,hx⟩
      | true => exact ⟨swappedRightVertex j x,next hstay hx⟩
    obtain ⟨p,hp⟩ := hleft
    have hq : (true,swappedRightVertex j p) ∈ a := next hstay hp
    refine ⟨p,Finset.Subset.antisymm ?_ (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))⟩
    rintro ⟨s,y⟩ hy
    cases s with
    | false => exact Finset.mem_insert.mpr (Or.inl ((swapped_faces_iff a).1 hf _ hy _ hp rfl))
    | true => exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((swapped_faces_iff a).1 hf _ hy _ hq rfl)))
  · rintro ⟨p,rfl⟩
    apply (all_atom_conditions _ _ _).2
    refine ⟨swapped_pair_raw_face j p,Finset.insert_nonempty ..,?_,?_⟩
    · simp only [swappedAtom,Finset.image_insert,Finset.image_singleton,swappedAction,
        Bool.not_false,Bool.not_true,swappedRight_twice]
      exact Finset.pair_comm _ _
    · intro t _ hsub htne hstable
      obtain ⟨y,hy⟩ := htne
      have h := hsub hy
      simp only [swappedAtom,Finset.mem_insert,Finset.mem_singleton] at h
      have hleft : (false,p) ∈ t := by
        rcases h with rfl | rfl
        · exact hy
        · simpa only [swappedAction,Bool.not_true,swappedRight_twice] using next hstable hy
      exact Finset.Subset.antisymm hsub (Finset.insert_subset hleft
        (Finset.singleton_subset_iff.mpr (next hstable hleft)))

theorem swapped_member_faces (j : Bool) (s : Finset (Bool × Bool)) :
    s.image (swappedAtom j) ∈ orbitC swappedRawFaces (swappedAction j) ↔ s.card ≤ 1 := by
  classical
  constructor
  · intro h
    have hraw := (swapped_faces_iff _).1 (Finset.mem_filter.mp h).2
    have hv (x) (hx : x ∈ s) : (false,x) ∈ (s.image (swappedAtom j)).biUnion AtomOf.val :=
      Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hx,Finset.mem_insert_self ..⟩
    exact Finset.card_le_one.mpr fun x hx y hy => congrArg Prod.snd (hraw _ (hv x hx) _ (hv y hy) rfl)
  · intro hs
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_map.mpr ⟨(swappedAtom j p).val,(swapped_atoms_iff _ _).2 ⟨p,rfl⟩,rfl⟩
    · rcases s.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
      · simp [swappedRawFaces]
      · have he : s = {p} := Finset.Subset.antisymm
          (fun y hy => Finset.mem_singleton.mpr (Finset.card_le_one.mp hs y hy p hp))
          (Finset.singleton_subset_iff.mpr hp)
        simpa only [he,Finset.image_singleton,Finset.singleton_biUnion] using swapped_pair_raw_face j p

theorem swapped_sheet_faces (j : Bool) (b : Bool × Bool) (s : Finset (Bool × Bool)) :
    s ∈ swappedSheet j b ↔ s.image (swappedAtom j) ∈ orbitC swappedRawFaces (swappedAction j) ∧
      ∀ x ∈ (s.image (swappedAtom j)).biUnion AtomOf.val, x.2.2 = (if x.1 then b.2 else b.1) := by
  classical
  rw [swapped_member_faces]
  constructor
  · intro h
    obtain ⟨hu,hcard⟩ := Finset.mem_filter.mp h
    refine ⟨hcard,?_⟩
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have hb := (Finset.mem_filter.mp (Finset.mem_powerset.mp hu hp)).2
    simp only [swappedAtom,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hb.1
    · exact hb.2
  · rintro ⟨hc,hs⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,hc⟩
    intro p hp
    have h (x) (hx : x ∈ (swappedAtom j p).val) := hs x
      (Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hp,hx⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ (Finset.mem_insert_self ..),
      h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem form_label (a : Q.B →₀ ℝ) (i : Q.B) :
    form Q (simpleRoot i) (lam Q a) = if Q.chi.colour i then a i / 2 else -(a i / 2) := by
  have H := F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false) (simpleRoot i) (xv Q.chi a)
  change form Q (vec Q (cw Q) (simpleRoot i)) (xv Q.chi a) = form Q (simpleRoot i) (lam Q a) at H
  rw [← H]
  cases hi : Q.chi.colour i with
  | true => exact (F44.form_xv Q.cs Q.chi a).2 i hi
  | false =>
    have hw : vec Q (cw Q) (simpleRoot i) = -simpleRoot i := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (simpleRoot i) = _
      rw [F44.Bridge.prod_apply,Finset.sum_eq_single i]
      · rw [F16.Glue.geometricForm_simpleRoot_self]
        module
      · intro j hj hji
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hji
          ((Finset.mem_filter.mp hj).2.trans hi.symm)]
        simp
      · simp [hi]
    rw [hw]
    change F16.CoxeterMatrix.geometricForm Q.M (-simpleRoot i) (xv Q.chi a) = -(a i / 2)
    rw [map_neg,LinearMap.neg_apply,(F44.form_xv Q.cs Q.chi a).1 i hi]

section ProductCoordinates

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (e : D → Q.B) (he : Function.Injective e) (hM : ∀ i j, N i j = Q.M (e i) (e j))
  (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))

noncomputable abbrev combineVec (v : ∀ j, (P.Q j).B →₀ ℝ) : D →₀ ℝ :=
  ∑ j, (Finsupp.lmapDomain ℝ ℝ (P.e j)) (v j)

include hP in
theorem combineVec_apply (v : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r) (i : (P.Q j).B) :
    combineVec P v (P.e j i) = v j i := by
  classical
  change (∑ k, Finsupp.mapDomain (P.e k) (v k)) (P.e j i) = _
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single j]
  · exact Finsupp.mapDomain_apply_of_injective (hP.e_inj j) _ _
  · intro k _ hkj
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a,ha⟩ => (hP.e_ne hkj a i) ha)
  · simp

include hP in
theorem combineVec_form (v : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r) (i : (P.Q j).B) :
    F16.CoxeterMatrix.geometricForm N (simpleRoot (P.e j i)) (combineVec P v) =
      form (P.Q j) (simpleRoot i) (v j) := by
  classical
  unfold combineVec
  rw [map_sum,Finset.sum_eq_single j]
  · exact F49.BaseApi.form_mapDomain (P.e j) (hP.mat j) i _
  · intro k _ hkj
    exact F49.ProdApiAuxBlock.form_cross hP (Ne.symm hkj) _ _
  · simp

include hP hM hi in
theorem product_displacement (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (t : ∀ j, (P.Q j).G) :
    vec Q (ι (pelt P t)) q - q = Finsupp.mapDomain e
      (combineVec P (fun j => vec (P.Q j) (t j) (y j)) - combineVec P y) := by
  classical
  let E := Finsupp.lmapDomain ℝ ℝ e
  let Y := combineVec P y
  let g := pelt P t
  let n := q - E Y
  have ho (k : D) : form Q (simpleRoot (e k)) n = 0 := by
    obtain ⟨j,i,rfl⟩ := hP.cov k
    change form Q _ (q-E Y) = 0
    rw [map_sub,hy]
    exact sub_eq_zero.mpr ((combineVec_form P hP y j i).symm.trans (F49.BaseApi.form_mapDomain e hM (P.e j i) Y).symm)
  have hn : vec Q (ι g) n = n := F49.BaseApi.transport_fix Q.cs cs e ι hi _ ho g
  have ha : F16.CoxeterSystem.geometricRepresentation cs g Y = combineVec P (fun j => vec (P.Q j) (t j) (y j)) := by
    change F16.CoxeterSystem.geometricRepresentation cs g (∑ j, Finsupp.mapDomain (P.e j) (y j)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => F49.ProdApiAuxBlock.pelt_act hP t j (y j))
  have hq : E Y + n = q := by dsimp [n]; abel
  calc
    _ = grp Q (ι g) (E Y + n) - (E Y + n) := by rw [hq]
    _ = E (F16.CoxeterSystem.geometricRepresentation cs g Y) - E Y := by
      rw [map_add,show grp Q (ι g) n = n from hn,
        show grp Q (ι g) (E Y) = E (F16.CoxeterSystem.geometricRepresentation cs g Y) from
          F49.BaseApi.transport_apply Q.cs cs e hM ι hi g Y]
      abel
    _ = _ := by rw [ha,← map_sub]; rfl

include hP he hM hi in
theorem product_max_iff (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (t : ∀ j, (P.Q j).G) :
    (∀ i, (vec Q (ι (pelt P t)) q) i ≤ q i) ↔
      ∀ j i, (vec (P.Q j) (t j) (y j)) i ≤ y j i := by
  have hd := product_displacement Q P hP e hM ι hi q y hy t
  have heq (j : Fin P.r) (i : (P.Q j).B) := congrArg (fun x : Q.B →₀ ℝ => x (e (P.e j i))) hd
  simp only [Finsupp.sub_apply,Finsupp.mapDomain_apply_of_injective he,combineVec_apply P hP] at heq
  constructor
  · intro h j i
    exact sub_nonpos.mp ((heq j i) ▸ sub_nonpos.mpr (h _))
  · intro h i
    by_cases hmem : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hmem
      obtain ⟨j,a,rfl⟩ := hP.cov k
      exact sub_nonpos.mp ((heq j a).symm ▸ sub_nonpos.mpr (h j a))
    · have hz := congrArg (fun x : Q.B →₀ ℝ => x i) hd
      change (vec Q (ι (pelt P t)) q) i - q i = (Finsupp.mapDomain e _) i at hz
      rw [Finsupp.mapDomain_of_notMem_range _ _ hmem] at hz
      exact sub_nonpos.mp hz.le

open Classical in
noncomputable def faceRoots {B : Type} (t : Finset (AtomOf (CPFVtx B))) : Finset (B →₀ ℝ) :=
  (t.biUnion AtomOf.val).image CPFVtx.root

theorem mem_faceRoots {B : Type} (s : Finset (AtomOf (CPFVtx B))) (r : B →₀ ℝ) :
    r ∈ faceRoots s ↔ ∃ a ∈ s, ∃ x ∈ a.val, x.root = r := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨a,ha,x,hx,rfl⟩
  · rintro ⟨a,ha,x,hx,rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)

def fixesRoots (g : Q.G) (rs : Finset (Q.B →₀ ℝ)) : Prop :=
  ∀ r ∈ rs, vec Q g (lam Q r) = lam Q r

theorem fixes_faceRoots (g : Q.G) (t : Finset (AtomOf (CPFVtx Q.B))) :
    fixesRoots Q g (faceRoots t) ↔ ∀ a ∈ t, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root := by
  constructor
  · exact fun h a ha x hx => h _ ((mem_faceRoots _ _).2 ⟨a,ha,x,hx,rfl⟩)
  · intro h r hr
    obtain ⟨a,ha,x,hx,rfl⟩ := (mem_faceRoots _ _).1 hr
    exact h a ha x hx

theorem fixes_negative_iff (g : Q.G) :
    fixesRoots Q g (faceRoots (Ablk Q F u δ L b)) ↔ g ∈ parabolic Q.cs (↑(negativeTypes Q F u δ L b))ᶜ := by
  classical
  let I := negativeTypes Q F u δ L b
  have heq : fixesRoots Q g (faceRoots (Ablk Q F u δ L b)) ↔
      ∀ i ∈ I, vec Q g (lam Q (-simpleRoot i)) = lam Q (-simpleRoot i) := by
    rw [fixes_faceRoots]
    constructor
    · intro h i hi
      obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u δ L b i).1 hi
      simpa only [← hr] using h a ha x hx
    · intro h a ha x hx
      obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
      rw [hr]
      exact h i ((mem_negativeTypes Q F u δ L b i).2 ⟨a,ha,x,hx,hr⟩)
  rw [heq]
  let c := cw Q
  have hstab := in_stab_negative Q (I := I) (h := c*g*c⁻¹)
  rw [U04Aux.negative_stabilizer,F49.OptStab.mem_map_conj] at hstab
  have h1 : c⁻¹*(c*g*c⁻¹)*c = g := by group
  change (c⁻¹*(c*g*c⁻¹)*c ∈ parabolic Q.cs (↑I)ᶜ ↔ _) at hstab
  rw [h1] at hstab
  rw [hstab]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  change vec Q g (vec Q c _) = vec Q c _ ↔ vec Q (c*g*c⁻¹) _ = _
  have hc : c⁻¹ = c := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  rw [vec_mul,vec_mul,hc]
  constructor
  · intro h
    rw [h,← vec_mul,show c*c = 1 from F44.Bridge.prod_mul_self Q.cs Q.chi false]
    simp [vec,grp]
  · intro h
    have hh := congrArg (vec Q c⁻¹) h
    rw [vec_inv,hc] at hh
    exact hh

def maximalFor (q : Q.B →₀ ℝ) (rs : Finset (Q.B →₀ ℝ)) : Prop :=
  ∀ g, fixesRoots Q g rs → ∀ i, (vec Q g q) i ≤ q i

theorem new_iff_maximalFor (ho : IsBlockOrder Q L tb)
    {s : Finset (AtomOf (CPFVtx Q.B))} (hs : s ∈ Ublk Q F u δ L b) (E : Q.B →₀ ℝ)
    (hdom : E ∈ F8.closedChamber Q.M) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    s ∉ Kbefore Q F u δ L tb b ↔ maximalFor Q (vec Q (b*cw Q)⁻¹ E) (faceRoots s) := by
  classical
  obtain ⟨z,hz⟩ := exists_min_frame Q L b
  refine (new_iff_stabilizer_max Q F u δ L tb b z ho hz hs E hdom hE).trans ?_
  have h := sheet_vector Q L b z (g := 1) (parabolic Q.cs ↑L).one_mem hz E (fun v hv => (hE v).2 hv)
  simp only [one_mul] at h
  change (∀ g, _ → ∀ i, (vec Q g (vec Q z⁻¹ E)) i ≤ (vec Q z⁻¹ E) i) ↔ _
  rw [h]
  exact forall_congr' (fun g => imp_congr_left (fixes_faceRoots Q g s).symm)

include hP he hM hi in
theorem product_fixes_iff (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (t : ∀ j, (P.Q j).G) :
    vec Q (ι (pelt P t)) q = q ↔ ∀ j, vec (P.Q j) (t j) (y j) = y j := by
  have hd := product_displacement Q P hP e hM ι hi q y hy t
  constructor
  · intro h j
    rw [h,sub_self,eq_comm] at hd
    have H : combineVec P (fun j => vec (P.Q j) (t j) (y j)) - combineVec P y = 0 :=
      Finsupp.mapDomain_injective he (by rwa [Finsupp.mapDomain_zero])
    ext i
    have h'' := congrArg (fun x : D →₀ ℝ => x (P.e j i)) H
    simpa only [Finsupp.sub_apply,combineVec_apply P hP,Finsupp.zero_apply,sub_eq_zero] using h''
  · intro h
    rw [show (fun j => vec (P.Q j) (t j) (y j)) = y from funext h,sub_self,Finsupp.mapDomain_zero] at hd
    exact sub_eq_zero.mp hd

include hP he hM hi in
theorem product_fixes_label (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (t : ∀ j, (P.Q j).G) (j : Fin P.r) (r : (P.Q j).B →₀ ℝ) :
    vec Q (ι (pelt P t)) (lam Q (Finsupp.mapDomain (e ∘ P.e j) r)) =
      lam Q (Finsupp.mapDomain (e ∘ P.e j) r) ↔ vec (P.Q j) (t j) (lam (P.Q j) r) = lam (P.Q j) r := by
  classical
  let y := Function.update (fun k : Fin P.r => (0 : (P.Q k).B →₀ ℝ)) j (lam (P.Q j) r)
  have he' : Function.Injective (e ∘ P.e j) := he.comp (hP.e_inj j)
  have hy (k : Fin P.r) (i : (P.Q k).B) :
      form Q (simpleRoot (e (P.e k i))) (lam Q (Finsupp.mapDomain (e ∘ P.e j) r)) =
      form (P.Q k) (simpleRoot i) (y k) := by
    by_cases hh : k = j
    · subst k
      simp only [y,Function.update_self,form_label,hP.col,hc]
      exact congrArg (fun x : ℝ => if Q.chi.colour (e (P.e j i)) then x/2 else -(x/2))
        (Finsupp.mapDomain_apply_of_injective he' r i)
    · have hz : (Finsupp.mapDomain (e ∘ P.e j) r) (e (P.e k i)) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a,ha⟩ => hP.e_ne (Ne.symm hh) a i (he ha))
      simp [y,Function.update_of_ne hh,form_label,hz] <;> split <;> norm_num <;> exact hz
  rw [product_fixes_iff Q P hP e he hM ι hi _ y hy t]
  constructor
  · exact fun h => by simpa [y] using h j
  · intro h k
    by_cases hh : k = j
    · subst k; simpa [y] using h
    · simp [y,Function.update_of_ne hh,vec]

theorem fixes_union_iff (g : Q.G) (a b : Finset (AtomOf (CPFVtx Q.B))) :
    fixesRoots Q g (faceRoots (a ∪ b)) ↔ fixesRoots Q g (faceRoots a) ∧ fixesRoots Q g (faceRoots b) := by
  classical
  simp only [fixes_faceRoots,Finset.mem_union]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx),fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

include hP he hM hi in
theorem product_face_max (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (hrange : ι.range = parabolic Q.cs (↑(negativeTypes Q F u δ L b))ᶜ)
    (hsur : Function.Surjective (pelt P))
    (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (τ : Finset (AtomOf (CPFVtx Q.B))) (rs : ∀ j, Finset ((P.Q j).B →₀ ℝ))
    (hlabels : ∀ r, r ∈ faceRoots τ ↔ ∃ j, ∃ s ∈ rs j, Finsupp.mapDomain (e ∘ P.e j) s = r) :
    maximalFor Q q (faceRoots (Ablk Q F u δ L b ∪ τ)) ↔ ∀ j, maximalFor (P.Q j) (y j) (rs j) := by
  classical
  have hfix (t : ∀ j, (P.Q j).G) :
      fixesRoots Q (ι (pelt P t)) (faceRoots τ) ↔ ∀ j, fixesRoots (P.Q j) (t j) (rs j) := by
    constructor
    · intro H j r hr
      apply (product_fixes_label Q P hP e he hM ι hi hc t j r).1
      exact H _ ((hlabels _).2 ⟨j,r,hr,rfl⟩)
    · intro H r hr
      obtain ⟨j,s,hs,rfl⟩ := (hlabels _).1 hr
      exact (product_fixes_label Q P hP e he hM ι hi hc t j s).2 (H j s hs)
  constructor
  · intro H j g hfixj
    let t := Function.update (fun k : Fin P.r => (1 : (P.Q k).G)) j g
    have hneg : fixesRoots Q (ι (pelt P t)) (faceRoots (Ablk Q F u δ L b)) := by
      rw [fixes_negative_iff,← hrange]; exact ⟨_,rfl⟩
    have hbody : ∀ k, fixesRoots (P.Q k) (t k) (rs k) := by
      intro k
      by_cases hh : k = j
      · subst k; simpa [t] using hfixj
      · intro r hr
        simp [t,Function.update_of_ne hh,vec,grp]
    have hh := H _ ((fixes_union_iff Q _ _ _).2 ⟨hneg,(hfix t).2 hbody⟩)
    simpa [t] using (product_max_iff Q P hP e he hM ι hi q y hy t).1 hh j
  · intro H g hg
    obtain ⟨hneg,hbody⟩ := (fixes_union_iff Q _ _ _).1 hg
    rw [fixes_negative_iff,← hrange] at hneg
    obtain ⟨g',rfl⟩ := hneg
    obtain ⟨t,rfl⟩ := hsur g'
    exact (product_max_iff Q P hP e he hM ι hi q y hy t).2
      (fun j => H j (t j) ((hfix t).1 hbody j))
include hP he hM hi in
theorem factorwise_new_iff (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (ho : IsBlockOrder Q L tb) (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (hrange : ι.range = parabolic Q.cs (↑(negativeTypes Q F u δ L b))ᶜ) (hsur : Function.Surjective (pelt P))
    (E : Q.B →₀ ℝ) (hdom : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g, grp Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (grp Q (b*cw Q)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j))
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u δ L b)
    (rs : ∀ j, Finset ((P.Q j).B →₀ ℝ))
    (hlabels : ∀ r, r ∈ faceRoots τ ↔ ∃ j, ∃ s ∈ rs j, Finsupp.mapDomain (e ∘ P.e j) s = r) :
    τ ∉ Mpblk Q F u δ L tb b ↔ ∀ j, maximalFor (P.Q j) (y j) (rs j) := by
  classical
  change ¬ τ ∈ (Mblk Q F u δ L b).filter _ ↔ _
  rw [Finset.mem_filter,and_iff_right hτ]
  exact (new_iff_maximalFor Q F u δ L tb b ho (full_face Q F u δ L b hδ h2 hn hτ) E hdom hE).trans
    (product_face_max Q F u δ L b P hP e he hM ι hi hc hrange hsur _ y hy τ rs hlabels)

include hP he hM hi in
theorem component_frame_vectors (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (hr : ∀ i, i ∉ negativeTypes Q F u δ L b ↔ ∃ j, e j = i) (E : Q.B →₀ ℝ) :
    ∃ y : ∀ j, (P.Q j).B →₀ ℝ,
      (∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u δ L b)⁻¹ E) =
        form (P.Q j) (simpleRoot i) (y j)) ∧
      ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*cw Q)⁻¹ E) =
        form (P.Q j) (simpleRoot i) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) := by
  classical
  let k := twistWord Q F u δ L b
  let s := b*k
  let embed (j : Fin P.r) := e ∘ P.e j
  have hm (j : Fin P.r) (a d : (P.Q j).B) : (P.Q j).M a d = Q.M (embed j a) (embed j d) :=
    (hP.mat j a d).trans (hM _ _)
  have hg (j : Fin P.r) (a : (P.Q j).B) : (ι.comp (P.iota j)) ((P.Q j).cs.simple a) = Q.cs.simple (embed j a) := by
    change ι (P.iota j _) = _
    rw [hP.gen,hi]; rfl
  have H (j : Fin P.r) : ∃ y : (P.Q j).B →₀ ℝ, ∀ i, form (P.Q j) (simpleRoot i) y =
      form Q (simpleRoot (embed j i)) (vec Q s⁻¹ E) := by
    obtain ⟨p,hp,_⟩ := point_projection Q (P.Q j).cs (embed j) (he.comp (hP.e_inj j)) (hm j)
      (ι.comp (P.iota j)) (hg j)
    exact ⟨p _,hp _⟩
  choose y hy using H
  have hw : cw Q = k*ι (χ.prod false) := U04Aux.parabolic_white_word Q cs χ e he _ _
    (fun i h => negative_colour Q F u δ L b (i := i) h) hr hc ι hi
  have hword : s⁻¹*(b*cw Q) = ι (χ.prod false) := by rw [hw]; dsimp [s]; group
  refine ⟨y,fun j i => (hy j i).symm,?_⟩
  intro j i
  rw [show (cw (P.Q j))⁻¹ = cw (P.Q j) from inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self _ _ false)]
  symm
  apply U04Aux.component_frame_pairing Q (P.Q j) (embed j) s (b*cw Q) E (y j) (hy j) _ i
  intro a
  rw [hword]
  change vec Q (ι (χ.prod false)) (Finsupp.mapDomain (e ∘ P.e j) a) =
    Finsupp.mapDomain (e ∘ P.e j) _
  simp only [Finsupp.mapDomain_comp]
  exact (F49.BaseApi.transport_apply Q.cs cs e hM ι hi (χ.prod false) _).trans
    (congrArg (Finsupp.mapDomain e) (F49.ProdApiAuxBlock.prod_block hP j false a))

include hP he hM hi in
theorem time_equal_iff (ho : IsBlockOrder Q L tb) (E : Q.B →₀ ℝ)
    (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u δ L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j)) (t : ∀ j, (P.Q j).G) :
    tb (sheetIndex Q F u δ L b ι (pelt P t)) = tb b ↔ ∀ j, vec (P.Q j) (t j) (y j) = y j := by
  let s := b*twistWord Q F u δ L b
  let g := ι (pelt P t)
  have heq : sheetIndex Q F u δ L b ι (pelt P t) * b⁻¹ = s*g*s⁻¹ := by unfold sheetIndex; dsimp [s,g]; group
  have hmove : vec Q (s*g*s⁻¹) E = E ↔ vec Q g (vec Q s⁻¹ E) = vec Q s⁻¹ E := by
    rw [mul_assoc,vec_mul Q s (g*s⁻¹),vec_mul Q g s⁻¹]
    constructor
    · intro h
      simpa only [vec_inv] using congrArg (vec Q s⁻¹) h
    · intro h
      rw [h]
      exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs s E
  rw [eq_comm,ho.1,heq,← hE,hmove]
  exact product_fixes_iff Q P hP e he hM ι hi _ y hy t

include hP in
theorem product_sheet (t : ∀ j, (P.Q j).G) (s : Finset (AtomOf (PVtx P))) :
    rawSheet cs χ (pelt P t) (s.image (F43.Shared.amap (F49.ProdApi.iotaMap P))) ↔
      ∀ j, ∀ x : CPFVtx (P.Q j).B, (toLex ⟨j,x⟩ : PVtx P) ∈ s.biUnion AtomOf.val →
        x.pt = grp (P.Q j) (t j) (xv (P.Q j).chi x.root) := by
  classical
  let m := F49.ProdApi.iotaMap P
  have hpt (j) (x : CPFVtx (P.Q j).B) :
      (m (toLex ⟨j,x⟩)).pt = F16.CoxeterSystem.geometricRepresentation cs (pelt P t)
        (xv χ (m (toLex ⟨j,x⟩)).root) ↔ x.pt = grp (P.Q j) (t j) (xv (P.Q j).chi x.root) := by
    change Finsupp.mapDomain (P.e j) x.pt = F16.CoxeterSystem.geometricRepresentation cs (pelt P t)
      (xv χ (Finsupp.mapDomain (P.e j) x.root)) ↔ _
    rw [F49.ProdApiAuxBlock.xv_block hP,F49.ProdApiAuxBlock.pelt_act hP]
    exact (Finsupp.mapDomain_injective (hP.e_inj j)).eq_iff
  constructor
  · intro H j x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact (hpt j x).1 (H _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem m hx))
  · intro H a ha x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,z,rfl⟩ := F49.ProdApi.exists_toLex z
    exact (hpt j z).2 (H j z (Finset.mem_biUnion.mpr ⟨c,hc,hz⟩))

include he hP hM hi in
theorem current_sheet_by_component (ho : IsBlockOrder Q L tb) (E : Q.B →₀ ℝ)
    (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u δ L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j)) (hsur : Function.Surjective (pelt P))
    (Y : Finset (Finset (AtomOf (CPFVtx D)))) (s : Finset (AtomOf (PVtx P)))
    (hY : s.image (F43.Shared.amap (F49.ProdApi.iotaMap P)) ∈ Y) :
    s.image (F43.Shared.amap (F49.ProdApi.iotaMap P)) ∈ sheetLayer cs χ Y
      (fun g => tb (sheetIndex Q F u δ L b ι g) = tb b) ↔
      ∀ j, ∃ a : (P.Q j).G, vec (P.Q j) a (y j) = y j ∧ ∀ x : CPFVtx (P.Q j).B,
        (toLex ⟨j,x⟩ : PVtx P) ∈ s.biUnion AtomOf.val → x.pt = grp (P.Q j) a (xv (P.Q j).chi x.root) := by
  classical
  rw [sheetLayer,Finset.mem_filter,and_iff_right hY]
  constructor
  · rintro ⟨g,ht,hsh⟩
    obtain ⟨t,rfl⟩ := hsur g
    exact fun j => ⟨t j,(time_equal_iff Q F u δ L tb b P hP e he hM ι hi ho E hE y hy t).1 ht j,
      (product_sheet P hP t s).1 hsh j⟩
  · intro h
    choose t ht hs using h
    exact ⟨pelt P t,(time_equal_iff Q F u δ L tb b P hP e he hM ι hi ho E hE y hy t).2 ht,
      (product_sheet P hP t s).2 hs⟩

include hP in
theorem stable_identity_nfree (T : PVtx P → PVtx P) (Y : Finset (Finset (AtomOf (CPFVtx D))))
    (hm : Set.MapsTo (F43.Shared.amap (F49.ProdApi.iotaMap P)) (↑(verts (memberK P T))) (↑(verts Y)))
    (hY : ∀ a ∈ verts Y, rawSheet cs χ 1 {a} → ¬ (∀ x ∈ a.val, colourNegative χ.colour (jColour F) x.root))
    (j : Fin P.r) (v : (P.Q j).G) (d : Equiv.Perm (P.Q j).B)
    (hT : ∀ x ∈ verts (cpf (P.Q j).cs (P.Q j).chi), T (F18.PieceFix.pfib P j x) =
      F18.PieceFix.pfib P j (pieceT (P.Q j) (some F) v d x))
    (a : AtomOf (CPFVtx (P.Q j).B)) (ha : {a} ∈ piece (P.Q j) (some F) v d)
    (hsh : InSheet (P.Q j) 1 {a}) : ¬ IsNAtom (P.Q j) F a := by
  classical
  let E := F18.PieceFix.pfib P j
  let m := F49.ProdApi.iotaMap P
  let c : AtomOf (PVtx P) := ⟨a.val.map E⟩
  let b := F43.Shared.amap m c
  have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ((F11.Iso.mem_verts _ _).2 ha)
  have hv := F18.JoinApi.face_subset_verts _ (F16.cpf_isComplex _ _) a.val (F16.atoms_spec _ _ _ hat).1
  have hct : c ∈ verts (memberK P T) := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).2
    ((F18.JoinApi.map_mem_atoms_iff _ _ _ _ E (F18.PieceFix.fib_face_iff P j) hT hv).2 hat)
  have mem {x} (hx : x ∈ b.val) : ∃ y ∈ a.val, m (E y) = x := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨y,hy,rfl⟩
  have hs : rawSheet cs χ (1:G) {b} := by
    intro c' hc' x hx
    obtain rfl := Finset.mem_singleton.mp hc'
    obtain ⟨y,hy,rfl⟩ := mem hx
    have hy' := hsh a (Finset.mem_singleton_self _) y hy
    change Finsupp.mapDomain (P.e j) y.pt = F16.CoxeterSystem.geometricRepresentation cs 1
      (xv χ (Finsupp.mapDomain (P.e j) y.root))
    simpa only [grp,F16.Glue.geometricRepresentation_one_apply,F49.ProdApiAuxBlock.xv_block hP] using
      congrArg (Finsupp.mapDomain (P.e j)) hy'
  intro hn
  apply hY b (hm hct) hs
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem hx
  exact (colourNegative_map _ (hP.e_inj j) _ _ (hP.col j) (jColour F) y.root).2 (hn.2 y hy)

include hP hM hi in
theorem stable_component_intertwines (hδ : IsColDiag Q δ) (s : Q.G) (vs : ∀ j, (P.Q j).G)
    (hvs : u * U17Aux.dGrp Q δ hδ s = s * ι (pelt P vs))
    (j : Fin P.r) (d : Equiv.Perm (P.Q j).B) (hd : ∀ i, (e ∘ P.e j) (d i) = δ ((e ∘ P.e j) i))
    (a : (P.Q j).B →₀ ℝ) :
    grp Q s (Finsupp.mapDomain (e ∘ P.e j) (pLin (P.Q j) (vs j) d a)) =
      pLin Q u δ (grp Q s (Finsupp.mapDomain (e ∘ P.e j) a)) := by
  let emb := e ∘ P.e j
  have hmap : Finsupp.mapDomain emb (dlin (P.Q j) d a) = dlin Q δ (Finsupp.mapDomain emb a) := by
    change Finsupp.mapDomain emb (Finsupp.mapDomain d a) = Finsupp.mapDomain δ (Finsupp.mapDomain emb a)
    simp only [← Finsupp.mapDomain_comp]
    exact congrArg (fun f : (P.Q j).B → Q.B => Finsupp.mapDomain f a) (funext hd)
  have hact (x : (P.Q j).B →₀ ℝ) : grp Q (ι (pelt P vs)) (Finsupp.mapDomain emb x) =
      Finsupp.mapDomain emb (grp (P.Q j) (vs j) x) := by
    dsimp only [emb]
    simp only [Finsupp.mapDomain_comp]
    exact (F49.BaseApi.transport_apply Q.cs cs e hM ι hi (pelt P vs) _).trans
      (congrArg (Finsupp.mapDomain e) (F49.ProdApiAuxBlock.pelt_act hP vs j x))
  change grp Q s (Finsupp.mapDomain emb (grp (P.Q j) (vs j) (dlin (P.Q j) d a))) =
    grp Q u (dlin Q δ (grp Q s (Finsupp.mapDomain emb a)))
  rw [← hact,hmap,← U17Aux.grp_dGrp_dlin Q δ hδ,← U03Aux.grp_mul,← U03Aux.grp_mul,hvs]

theorem chart_conjugacy (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (g : Q.G)
    (hv : b⁻¹ * u * U17Aux.dGrp Q δ hδ b = twistWord Q F u δ L b * g * (twistWord Q F u δ L b)⁻¹) :
    u * U17Aux.dGrp Q δ hδ (b * twistWord Q F u δ L b) = (b * twistWord Q F u δ L b) * g := by
  let k := twistWord Q F u δ L b
  let D := U17Aux.dGrp Q δ hδ
  have hk : D k = k := diagram_word Q δ _ (jColour F) hδ h2
    (fun i h => negative_colour Q F u δ L b h) (type_stable Q F u δ L b hδ h2)
  change u * D (b*k) = b*k*g
  change b⁻¹ * u * D b = k * g * k⁻¹ at hv
  rw [map_mul,hk]
  calc
    u * (D b * k) = b*(b⁻¹*u*D b)*k := by group
    _ = _ := by rw [hv]; group

open Classical in
noncomputable def fibreRoots (s : Finset (AtomOf (PVtx P))) (j : Fin P.r) : Finset ((P.Q j).B →₀ ℝ) :=
  ((s.biUnion AtomOf.val).preimage (F18.PieceFix.pfib P j) (F18.PieceFix.pfib P j).injective.injOn).image CPFVtx.root

theorem mem_fibreRoots (s : Finset (AtomOf (PVtx P))) (j : Fin P.r) (r : (P.Q j).B →₀ ℝ) :
    r ∈ fibreRoots P s j ↔ ∃ x : CPFVtx (P.Q j).B, (toLex ⟨j,x⟩ : PVtx P) ∈ s.biUnion AtomOf.val ∧ x.root = r := by
  classical
  simp only [fibreRoots,Finset.mem_image,Finset.mem_preimage] <;> rfl

theorem product_chart_roots (s : Finset (AtomOf (PVtx P))) (r : D →₀ ℝ) :
    r ∈ faceRoots (s.image (F43.Shared.amap (F49.ProdApi.iotaMap P))) ↔
      ∃ j, ∃ a ∈ fibreRoots P s j, Finsupp.mapDomain (P.e j) a = r := by
  classical
  rw [mem_faceRoots]
  constructor
  · rintro ⟨b,hb,x,hx,rfl⟩
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,z,rfl⟩ := F49.ProdApi.exists_toLex z
    exact ⟨j,z.root,(mem_fibreRoots P s j _).2 ⟨z,Finset.mem_biUnion.mpr ⟨c,hc,hz⟩,rfl⟩,rfl⟩
  · rintro ⟨j,a,ha,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (mem_fibreRoots P s j _).1 ha
    obtain ⟨c,hc,hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨_,Finset.mem_image_of_mem _ hc,_,Finset.mem_image_of_mem (F49.ProdApi.iotaMap P) hx,rfl⟩

theorem preimageFace {V W : Type} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hY : IsComplex Y) (f : V → W) (hb : Set.BijOn f (↑(verts X)) (↑(verts Y)))
    (hf : ∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y) {t : Finset W} (ht : t ∈ Y) :
    ∃ s ∈ X, s.image f = t := by
  classical
  let s := (verts X).filter (fun a => f a ∈ t)
  have hall : s ⊆ verts X := Finset.filter_subset _ _
  have hh : s.image f = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp ha).2
    · intro hy
      obtain ⟨a,ha,rfl⟩ := hb.surjOn (F18.JoinApi.face_subset_verts _ hY t ht hy)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hy⟩)
  exact ⟨s,(hf s hall).2 (by rwa [hh]),hh⟩

theorem amap_roots {B₀ B₁ : Type} (φ : CPFVtx B₀ → CPFVtx B₁) (e : B₁ → B₀) (s : Finset (AtomOf (CPFVtx B₀)))
    (hr : ∀ a ∈ s, ∀ x ∈ a.val, Finsupp.mapDomain e (φ x).root = x.root) (r : B₀ →₀ ℝ) :
    r ∈ faceRoots s ↔ ∃ q ∈ faceRoots (s.image (F43.Shared.amap φ)), Finsupp.mapDomain e q = r := by
  classical
  constructor
  · intro H
    obtain ⟨a,ha,x,hx,rfl⟩ := (mem_faceRoots _ _).1 H
    exact ⟨_,(mem_faceRoots _ _).2 ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem φ hx,rfl⟩,hr a ha x hx⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨a,ha,x,hx,rfl⟩ := (mem_faceRoots _ _).1 hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_faceRoots _ _).2 ⟨d,hd,y,hy,(hr d hd y hy).symm⟩

include hP he hM hi in
theorem product_new_face_iff (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (ho : IsBlockOrder Q L tb) (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (hr : ∀ i, i ∉ negativeTypes Q F u δ L b ↔ ∃ j, e j = i)
    (hrange : ι.range = parabolic Q.cs (↑(negativeTypes Q F u δ L b))ᶜ) (hsur : Function.Surjective (pelt P))
    (E : Q.B →₀ ℝ) (hdom : E ∈ F8.closedChamber Q.M) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u δ L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j))
    (hframe : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*cw Q)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)))
    (Y : Finset (Finset (AtomOf (CPFVtx D)))) (hY : IsComplex Y)
    (hmap : let X := link (piece Q (some F) u δ) (Ablk Q F u δ L b)
      let f := F43.Shared.amap (linkCoord Q F u δ L b e)
      Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ ∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y)
    (s : Finset (AtomOf (PVtx P))) (hs : s.image (F43.Shared.amap (F49.ProdApi.iotaMap P)) ∈ Y) :
    let idx := sheetIndex Q F u δ L b ι
    let s' := s.image (F43.Shared.amap (F49.ProdApi.iotaMap P))
    s' ∈ sheetLayer cs χ Y (fun g => tb (idx g) = tb b) \ sheetLayer cs χ Y (fun g => tb (idx g) < tb b) ↔
      ∀ j, (∃ g, vec (P.Q j) g (y j) = y j ∧ ∀ x : CPFVtx (P.Q j).B, (toLex ⟨j,x⟩ : PVtx P) ∈ s.biUnion AtomOf.val →
        x.pt = grp (P.Q j) g (xv (P.Q j).chi x.root)) ∧ maximalFor (P.Q j) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) (fibreRoots P s j) := by
  classical
  intro idx s'
  let X := link (piece Q (some F) u δ) (Ablk Q F u δ L b)
  let φ := linkCoord Q F u δ L b e
  obtain ⟨τ,hτ,heq⟩ := preimageFace X Y hY (F43.Shared.amap φ) hmap.1 hmap.2 hs
  have ht := current_sheet_by_component Q F u δ L tb b P hP e he hM ι hi ho E hE y hy hsur Y s hs
  let U := sheetLayer cs χ Y (fun g => tb (idx g) = tb b)
  let O := sheetLayer cs χ Y (fun g => tb (idx g) < tb b)
  have hU : s' ∈ U ↔ τ ∈ Mblk Q F u δ L b := by
    rw [mem_M_time Q F u δ L tb b cs χ e he hr hM hc ι hi hδ h2 hn ho hτ]
    change s' ∈ Y.filter _ ↔ ∃ g : G, _ ∧ rawSheet cs χ g (τ.image (F43.Shared.amap φ))
    rw [Finset.mem_filter,and_iff_right hs,heq]
  have hO (h : τ ∈ Mblk Q F u δ L b) : s' ∈ O ↔ τ ∈ Mpblk Q F u δ L tb b := by
    rw [mem_Mp_time Q F u δ L tb b cs χ e he hr hM hc ι hi hδ h2 hn ho h]
    change s' ∈ Y.filter _ ↔ ∃ g : G, _ ∧ rawSheet cs χ g (τ.image (F43.Shared.amap φ))
    rw [Finset.mem_filter,and_iff_right hs,heq]
  have labels (r) : r ∈ faceRoots τ ↔ ∃ j, ∃ a ∈ fibreRoots P s j, Finsupp.mapDomain (e ∘ P.e j) a = r := by
    have H := parabolic_link_sheets Q F u δ L b cs χ e he hr hM hc ι hi b (base_sheet Q F u δ L b hδ h2 hn)
    have hl : τ ∈ orbitC (link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u δ L b))) (pieceT Q (some F) u δ) := by
      rwa [← negative_link Q F u δ L b hδ h2 hn]
    have hx := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u δ (negative_face Q F u δ L b hδ h2 hn))
    rw [amap_roots φ e τ (fun a ha x hv => H.2.2.1 x (orbit_atom_raw_vertex hx hl ha hv)) r,heq]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨j,a,ha,rfl⟩ := (product_chart_roots P s v).1 hv
      exact ⟨j,a,ha,Finsupp.mapDomain_comp ..⟩
    · rintro ⟨j,a,ha,rfl⟩
      exact ⟨_,(product_chart_roots P s _).2 ⟨j,a,ha,rfl⟩,(Finsupp.mapDomain_comp ..).symm⟩
  have hnew (h : τ ∈ Mblk Q F u δ L b) := factorwise_new_iff Q F u δ L tb b P hP e he hM ι hi hδ h2 hn ho hc
    hrange hsur E hdom hE _ hframe h (fibreRoots P s) labels
  change s' ∈ U \ O ↔ _
  rw [Finset.mem_sdiff,forall_and]
  constructor
  · rintro ⟨h,hold⟩
    exact ⟨ht.1 h,(hnew (hU.1 h)).1 (fun ho' => hold ((hO (hU.1 h)).2 ho'))⟩
  · rintro ⟨hh,hn'⟩
    have h := ht.2 hh
    exact ⟨h,fun ho' => (hnew (hU.1 h)).2 hn' ((hO (hU.1 h)).1 ho')⟩

end ProductCoordinates

theorem nonempty_types (hA : (Ablk Q F u δ L b).Nonempty) : (negativeTypes Q F u δ L b).Nonempty := by
  classical
  obtain ⟨a,ha⟩ := hA
  have hN : IsNAtom Q F a := (Finset.mem_filter.mp ha).2
  obtain ⟨x,hx⟩ := hN.1
  obtain ⟨i,_,hr⟩ := hN.2 x hx
  exact ⟨i,(mem_negativeTypes Q F u δ L b i).2 ⟨a,ha,x,hx,hr⟩⟩

theorem complementary_rank_lt (hA : (Ablk Q F u δ L b).Nonempty) :
    Fintype.card ↥(Finset.univ \ negativeTypes Q F u δ L b) < Fintype.card Q.B := by
  classical
  let I := negativeTypes Q F u δ L b
  obtain ⟨i,hi⟩ := nonempty_types Q F u δ L b hA
  have hlt : Finset.univ \ I ⊂ (Finset.univ : Finset Q.B) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
    intro h
    have hx : i ∈ Finset.univ \ I := h.symm ▸ Finset.mem_univ i
    exact (Finset.mem_sdiff.mp hx).2 hi
  simpa only [Fintype.card_coe,Finset.card_univ] using Finset.card_lt_card hlt

/-- For a transposition, any exchanged pair of disjoint nonempty component supports
consists of its two individual moved nodes. This statement is invariant under relabelling. -/
theorem swapped_component_support {D : Type} [DecidableEq D] (d : Equiv.Perm D) (p q : D) (hpq : p ≠ q)
    (hperm : d = Equiv.swap p q) (S : Finset D) (hne : S.Nonempty) (hdis : Disjoint S (S.image d)) :
    (S = {p} ∧ S.image d = {q}) ∨ (S = {q} ∧ S.image d = {p}) := by
  classical
  subst d
  have moves (i : D) (hi : i ∈ S) : i = p ∨ i = q := by
    by_contra! h
    have hf := Equiv.swap_apply_of_ne_of_ne h.1 h.2
    exact Finset.disjoint_left.mp hdis hi (hf ▸ Finset.mem_image_of_mem (Equiv.swap p q) hi)
  have exclusive (hp : p ∈ S) (hq : q ∈ S) : False := by
    apply Finset.disjoint_left.mp hdis hq
    simpa using Finset.mem_image_of_mem (Equiv.swap p q) hp
  rcases hne with ⟨i,hi⟩
  rcases moves i hi with hip | hiq
  · have hp : p ∈ S := hip ▸ hi
    have he : S = {p} := Finset.Subset.antisymm (fun j hj =>
      Finset.mem_singleton.mpr ((moves j hj).resolve_right (fun eq => exclusive hp (eq ▸ hj))))
      (Finset.singleton_subset_iff.mpr hp)
    exact Or.inl ⟨he,by simp [he]⟩
  · have hq : q ∈ S := hiq ▸ hi
    have he : S = {q} := Finset.Subset.antisymm (fun j hj =>
      Finset.mem_singleton.mpr ((moves j hj).resolve_left (fun eq => exclusive (eq ▸ hj) hq)))
      (Finset.singleton_subset_iff.mpr hq)
    exact Or.inr ⟨he,by simp [he]⟩

open U17Aux in
theorem normalize_at_twisted_vector (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (y : Q.B →₀ ℝ)
    (hy_fix : pLin Q u δ y = y)
    (hygen : ∀ r, Q.cs.IsReflection r → grp Q r y = y →
      ∀ x, pLin Q u δ x = x → grp Q r x = x) :
    ∃ t : Q.G, ∃ L : Finset Q.B, grp Q t⁻¹ y ∈ F8.closedChamber Q.M ∧
      (∀ g, grp Q g (grp Q t⁻¹ y) = grp Q t⁻¹ y ↔ g ∈ parabolic Q.cs ↑L) ∧
      IsNF Q L (t⁻¹ * u * dGrp Q δ hcol t) δ := by
  classical
  let E : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (pLin Q u δ - LinearMap.id)
  obtain ⟨g, hg⟩ := F8.exists_mem_closedChamber Q.cs y
  let t : Q.G := g⁻¹
  let u' : Q.G := t⁻¹ * u * dGrp Q δ hcol t
  let y' : Q.B →₀ ℝ := grp Q g y
  have hy'_eq : y' = grp Q t⁻¹ y := by simp [y', t]
  have hty' : grp Q t y' = y := by
    simp [y', t, grp]
  have hy'_cc : y' ∈ F8.closedChamber Q.M := hg
  have hdlin_cc : dlin Q δ y' ∈ F8.closedChamber Q.M := by
    intro i
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (dlin Q δ y')
    have hsr : simpleRoot i = simpleRoot (δ (δ i)) :=
      congrArg simpleRoot (perm_inv_apply δ hinv i).symm
    rw [hsr, form_dlin_simple Q δ hcol (δ i) y']
    exact hy'_cc (δ i)
  have hu'_y' : pLin Q u' δ y' = y' := by
    rw [pLin_conj Q δ hcol u t y', hty', hy_fix, ← hy'_eq]
  have hu'_dlin : grp Q u' (dlin Q δ y') = y' := hu'_y'
  have hu'_eq_dlin : grp Q u' (dlin Q δ y') = dlin Q δ y' := by
    change F8.CoxeterSystem.geometricRepresentation Q.cs u' (dlin Q δ y') = dlin Q δ y'
    apply F8.eq_of_mem_closedChamber Q.cs hdlin_cc
    change grp Q u' (dlin Q δ y') ∈ F8.closedChamber Q.M
    rw [hu'_dlin]
    exact hy'_cc
  have hdlin_y' : dlin Q δ y' = y' := hu'_eq_dlin.symm.trans hu'_dlin
  have hgrp_u'_y' : grp Q u' y' = y' := by
    conv_lhs => rw [← hdlin_y']
    exact hu'_dlin
  let L : Finset Q.B := Finset.univ.filter fun i =>
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y' = 0
  have hL_wall : (↑L : Set Q.B) = F8.wallIndices Q.M y' := by
    ext i
    simp [L, F8.wallIndices]
    rfl
  have hu'_para : u' ∈ F16.parabolic Q.cs ↑L := by
    change u' ∈ F8.parabolic Q.cs ↑L
    rw [hL_wall, ← F8.fix_iff_mem_parabolic Q.cs hy'_cc u']
    exact hgrp_u'_y'
  have hstab (z : Q.G) : grp Q z y' = y' ↔ z ∈ F16.parabolic Q.cs ↑L := by
    rw [hL_wall]
    exact F8.fix_iff_mem_parabolic Q.cs hy'_cc z
  refine ⟨t,L,hy'_eq ▸ hy'_cc,hy'_eq ▸ hstab,?_,hu'_para,?_⟩
  · intro i
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      rw [← hdlin_y', form_dlin_simple Q δ hcol i y']
      exact hi
    · intro hdi
      have hsr : simpleRoot i = simpleRoot (δ (δ i)) :=
        congrArg simpleRoot (perm_inv_apply δ hinv i).symm
      rw [← hdlin_y', hsr, form_dlin_simple Q δ hcol (δ i) y']
      exact hdi
  · intro x
    constructor
    · intro hx
      have hxE : grp Q t x ∈ E := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        have h1 := congrArg (grp Q t) hx
        rw [pLin_conj Q δ hcol u t x] at h1
        simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply] using h1
      have hfixL : ∀ i ∈ L, grp Q (Q.cs.simple i) x = x := by
        intro i hi
        have hi0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y' = 0 :=
          (Finset.mem_filter.mp hi).2
        have hsi_y' : grp Q (Q.cs.simple i) y' = y' := by
          simp only [grp, F16.Glue.geometricRepresentation_simple_apply, hi0, mul_zero, zero_smul,
            sub_zero]
        have hrefl : Q.cs.IsReflection (t * Q.cs.simple i * t⁻¹) := ⟨t, i, rfl⟩
        have hfix_y : grp Q (t * Q.cs.simple i * t⁻¹) y = y := by
          rw [← hty']
          simp only [grp, map_mul, Module.End.mul_apply,
            F16.Glue.geometricRepresentation_inv_apply_apply]
          rw [show F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) y' = y' from hsi_y']
        have hfix_tx := hygen (t * Q.cs.simple i * t⁻¹) hrefl hfix_y (grp Q t x) (by
          simpa only [E,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero] using hxE)
        have h2 := congrArg (grp Q t⁻¹) hfix_tx
        simpa [grp, map_mul, Module.End.mul_apply,
          F16.Glue.geometricRepresentation_inv_apply_apply] using h2
      have hfix_u' : grp Q u' x = x := by
        refine F49.OptStab.closure_fix Q.cs (Q.cs.simple '' ↑L) (Set.singleton x) ?_ u' hu'_para x
          (Set.mem_singleton x)
        rintro _ ⟨i, hi, rfl⟩ _ rfl
        exact hfixL i hi
      have hfix_u'_inv : grp Q u'⁻¹ x = x := by
        have h1 := congrArg (grp Q u'⁻¹) hfix_u'
        simpa [grp] using h1.symm
      refine ⟨hfixL, ?_⟩
      calc dlin Q δ x = grp Q u'⁻¹ (grp Q u' (dlin Q δ x)) := by
            simp [grp]
        _ = grp Q u'⁻¹ (pLin Q u' δ x) := rfl
        _ = grp Q u'⁻¹ x := by rw [hx]
        _ = x := hfix_u'_inv
    · rintro ⟨hfixL, hfixd⟩
      have hfix_u' : grp Q u' x = x := by
        refine F49.OptStab.closure_fix Q.cs (Q.cs.simple '' ↑L) (Set.singleton x) ?_ u' hu'_para x
          (Set.mem_singleton x)
        rintro _ ⟨i, hi, rfl⟩ _ rfl
        exact hfixL i hi
      change grp Q u' (dlin Q δ x) = x
      rw [hfixd, hfix_u']

theorem stable_projected_nf (hn : IsNF Q L u δ) (C : CoxFactor) (v : C.G) (d : Equiv.Perm C.B)
    (hc : IsColDiag C d) (h2 : d * d = 1) (q : C.B →₀ ℝ) (hq : pLin C v d q = q)
    (j : (C.B →₀ ℝ) → (Q.B →₀ ℝ)) (hj : Function.Injective j)
    (ι : C.G →* Q.G) (ha : ∀ g x, j (grp C g x) = grp Q (ι g) (j x))
    (hu : ∀ x, j (pLin C v d x) = pLin Q u δ (j x))
    (hs : ∀ r, C.cs.IsReflection r → grp C r q = q → ι r ∈ parabolic Q.cs ↑L) :
    ∃ t : C.G, ∃ S : Finset C.B, grp C t⁻¹ q ∈ F8.closedChamber C.M ∧
      (∀ g, grp C g (grp C t⁻¹ q) = grp C t⁻¹ q ↔ g ∈ parabolic C.cs ↑S) ∧
      IsNF C S (t⁻¹ * v * U17Aux.dGrp C d hc t) d := by
  apply normalize_at_twisted_vector C v d hc h2 q hq
  intro r hr hf x hx
  apply hj
  rw [ha]
  have he : pLin Q u δ (j x) = j x := (hu x).symm.trans (congrArg j hx)
  exact U04Aux.parabolic_fixes Q L ((hn.2.2 (j x)).1 he).1 (hs r hr hf)

/-- The restriction of a diagram involution permutes the components of the
parabolic presentation, carrying each node embedding to the matching one. -/
theorem parabolic_diagram_components {D G : Type} [Fintype D] [Group G] [Finite G]
    {N : CoxeterMatrix D} {cs : CoxeterSystem N G} {χ : Bicolouring cs}
    (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
    (de : Equiv.Perm D) (hd : ∀ i, de (de i) = i)
    (hM : ∀ i k, N (de i) (de k) = N i k) :
    ∃ π : Equiv.Perm (Fin P.r), (∀ j, π (π j) = j) ∧
      ∀ j, ∃ f : (P.Q j).B ≃ (P.Q (π j)).B, ∀ i, P.e _ (f i) = de (P.e j i) := by
  classical
  let idx (i : D) := (hP.cov i).choose
  have cover (i : D) : ∃ a, P.e (idx i) a = i := (hP.cov i).choose_spec
  have uniq {j k : Fin P.r} {a : (P.Q j).B} {b : (P.Q k).B} (h : P.e j a = P.e k b) : j = k :=
    congrArg Sigma.fst (hP.inj (show (fun t : Σ l, (P.Q l).B => P.e t.1 t.2) ⟨j,a⟩ =
      (fun t : Σ l, (P.Q l).B => P.e t.1 t.2) ⟨k,b⟩ from h))
  have idx_e (j) (a : (P.Q j).B) : idx (P.e j a) = j := uniq (cover _).choose_spec
  have step (j) {a b : (P.Q j).B} (h : (coxeterGraph (P.Q j).M).Adj a b) :
      idx (de (P.e j a)) = idx (de (P.e j b)) := by
    by_contra hne
    obtain ⟨x,hx⟩ := cover (de (P.e j a))
    obtain ⟨y,hy⟩ := cover (de (P.e j b))
    have ht := hP.cross _ _ x y hne
    rw [hx,hy,hM,← hP.mat j] at ht
    rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨_,h|h⟩
    · exact h ht
    · exact h (((P.Q j).M.symmetric b a).trans ht)
  let r (j : Fin P.r) := Classical.choice (P.Q j).irr.1
  let k (j : Fin P.r) := idx (de (P.e j (r j)))
  have idx_d (j) (a : (P.Q j).B) : idx (de (P.e j a)) = k j := by
    obtain ⟨w⟩ := (P.Q j).irr.2.preconnected a (r j)
    have hw {i l : (P.Q j).B} (t : (coxeterGraph (P.Q j).M).Walk i l) :
        idx (de (P.e j i)) = idx (de (P.e j l)) := by
      induction t with
      | nil => rfl
      | cons edge _ ih => exact (step j edge).trans ih
    exact hw w
  have H (j) (i : (P.Q j).B) : ∃ a, P.e (k j) a = de (P.e j i) := idx_d j i ▸ cover (de (P.e j i))
  choose f hf using H
  have kk (j) : k (k j) = j := by
    have h := idx_d (k j) (f j (r j))
    rwa [hf,hd,idx_e,eq_comm] at h
  let π : Equiv.Perm (Fin P.r) := ⟨k,k,kk,kk⟩
  refine ⟨π,kk,fun j => ?_⟩
  have hinj : Function.Injective (f j) := fun x y h =>
    (hP.e_inj j) (de.injective ((hf j x).symm.trans ((congrArg (P.e (k j)) h).trans (hf j y))))
  have hsur : Function.Surjective (f j) := by
    intro y
    obtain ⟨l,a,ha⟩ := hP.cov (de (P.e (k j) y))
    have h : P.e (k l) (f l a) = P.e (k j) y := by rw [hf,ha,hd]
    obtain rfl : l = j := π.injective (uniq h)
    exact ⟨a,(hP.e_inj _) h⟩
  exact ⟨Equiv.ofBijective (f j) ⟨hinj,hsur⟩,hf j⟩

theorem stable_component_diagram {D G : Type} [Fintype D] [Group G] [Finite G]
    {N : CoxeterMatrix D} {cs : CoxeterSystem N G} {χ : Bicolouring cs}
    (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
    (de : Equiv.Perm D) (hd : ∀ i, de (de i) = i)
    (hM : ∀ i k, N (de i) (de k) = N i k) (hc : ∀ i, χ.colour (de i) = χ.colour i)
    (j : Fin P.r) (f : Equiv.Perm (P.Q j).B) (hf : ∀ i, P.e j (f i) = de (P.e j i)) :
    IsColDiag (P.Q j) f ∧ f * f = 1 := by
  constructor
  · constructor
    · intro a b
      simpa only [hP.mat,hf] using hM (P.e j a) (P.e j b)
    · intro a
      rw [hP.col,hP.col,hf,hc]
  · ext i
    apply hP.e_inj j
    change P.e j (f (f i)) = P.e j i
    rw [hf,hf,hd]

section PermutedProduct

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (de : Equiv.Perm D) (π : Equiv.Perm (Fin P.r))
  (f : ∀ j, (P.Q j).B ≃ (P.Q (π j)).B) (hf : ∀ j i, P.e _ (f j i) = de (P.e j i))
  (vs : ∀ j, (P.Q j).G)

include hP in
theorem product_inj_at_vertex {x y : PVtx P} (hx : x ∈ verts (cpfP P))
    (he : F49.ProdApi.iotaMap P x = F49.ProdApi.iotaMap P y) : x = y := by
  obtain ⟨j,a,rfl⟩ := F49.ProdApi.exists_toLex x
  obtain ⟨k,b,rfl⟩ := F49.ProdApi.exists_toLex y
  have hr : Finsupp.mapDomain (P.e j) a.root = Finsupp.mapDomain (P.e k) b.root := congrArg CPFVtx.root he
  by_cases hjk : j = k
  · subst k
    have ha := F58.ProjApi.cpfvtx_eq ((Finsupp.mapDomain_injective (hP.e_inj j)) hr)
      ((Finsupp.mapDomain_injective (hP.e_inj j)) (congrArg CPFVtx.pt he))
    exact congrArg (fun v => toLex (⟨j,v⟩ : Σ j, CPFVtx (P.Q j).B)) ha
  · have ha := (F49.ProdApi.mem_verts_cpfP j a).1 hx
    have hroot := (F44.Vert.mem_verts_cpf (P.Q j).cs (P.Q j).chi a).1 ha
    apply False.elim
    apply U01Aux.aPos_ne_zero (P.Q j) hroot.1
    ext i
    have hh := congrArg (fun l : D →₀ ℝ => l (P.e j i)) hr
    rw [Finsupp.mapDomain_apply_of_injective (hP.e_inj j),
      Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨t,ht⟩ => hP.e_ne (Ne.symm hjk) t i ht)] at hh
    exact hh

noncomputable def renameVertex (j : Fin P.r) (a : CPFVtx (P.Q j).B) : CPFVtx (P.Q (π j)).B :=
  ⟨Finsupp.mapDomain (f j) a.root,Finsupp.mapDomain (f j) a.pt⟩

include hf in
theorem rename_embeds (j : Fin P.r) (x : CPFVtx (P.Q j).B) :
    F49.ProdApi.iotaMap P (toLex ⟨π j,renameVertex P π f j x⟩) =
      dact de (F49.ProdApi.iotaMap P (toLex ⟨j,x⟩)) := by
  have hh (a : (P.Q j).B →₀ ℝ) : Finsupp.mapDomain (P.e (π j)) (Finsupp.mapDomain (f j) a) =
      Finsupp.mapDomain de (Finsupp.mapDomain (P.e j) a) := by
    simp only [← Finsupp.mapDomain_comp]
    exact congrArg (fun g : (P.Q j).B → D => Finsupp.mapDomain g a) (funext (hf j))
  exact F58.ProjApi.cpfvtx_eq (hh _) (hh _)

include hP hf in
theorem rename_vertex_mem (hM : ∀ i k, N (de i) (de k) = N i k) (hc : ∀ i, χ.colour (de i) = χ.colour i)
    (j) (x : CPFVtx (P.Q j).B) (hx : x ∈ verts (cpf (P.Q j).cs (P.Q j).chi)) :
    renameVertex P π f j x ∈ verts (cpf (P.Q (π j)).cs (P.Q (π j)).chi) := by
  obtain ⟨hb,_,_⟩ := F49.prod_cpf cs χ P hP.gen hP.mat hP.col hP.inj hP.cross hP.cov
  have hv := hb.mapsTo ((F49.ProdApi.mem_verts_cpfP j x).2 hx)
  have hd := (F47.diag_cpf cs χ de hM hc).2.1.1.1 hv
  obtain ⟨y,hy,he⟩ := hb.surjOn hd
  have hh := product_inj_at_vertex P hP hy (he.trans (rename_embeds P de π f hf j x).symm)
  rw [hh] at hy
  exact (F49.ProdApi.mem_verts_cpfP _ _).1 hy

noncomputable def productAction (x : PVtx P) : PVtx P :=
  toLex ⟨π (ofLex x).1,
    pieceT (P.Q (π (ofLex x).1)) (some F) (vs (π (ofLex x).1)) 1
      (renameVertex P π f (ofLex x).1 (ofLex x).2)⟩

include hP hf in
theorem component_action_chart (hM : ∀ i k, N (de i) (de k) = N i k) (hc : ∀ i, χ.colour (de i) = χ.colour i) :
    let T := productAction F P π f vs
    let S := fun y => restrictedAction cs χ (pelt P vs) (jColour F) (dact de y)
    let m := F49.ProdApi.iotaMap P
    Set.BijOn (F43.Shared.amap m) (↑(verts (memberK P T))) (↑(verts (orbitC (cpf cs χ) S))) ∧
      ∀ t ⊆ verts (memberK P T), t ∈ memberK P T ↔ t.image (F43.Shared.amap m) ∈ orbitC (cpf cs χ) S := by
  classical
  intro T S m
  obtain ⟨hm,hfc,_⟩ := F49.prod_cpf cs χ P hP.gen hP.mat hP.col hP.inj hP.cross hP.cov
  have hT (x) (hx : x ∈ verts (cpfP P)) : T x ∈ verts (cpfP P) := by
    obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
    have hv := rename_vertex_mem P hP de π f hf hM hc j y ((F49.ProdApi.mem_verts_cpfP j y).1 hx)
    have hh := maps_face (P.Q (π j)) F (vs (π j)) 1
      (show IsColDiag (P.Q (π j)) 1 from ⟨fun _ _ => rfl,fun _ => rfl⟩) ((F11.Iso.mem_verts _ _).1 hv)
    rw [Finset.image_singleton] at hh
    exact (F49.ProdApi.mem_verts_cpfP _ _).2 ((F11.Iso.mem_verts _ _).2 hh)
  have h := F43.Transport.vmap_orbitC (cpfP P) (cpf cs χ) T S m (F18.cpfP_isComplex P)
    (F16.cpf_isComplex cs χ) hT hm hfc (by
      intro x hx
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
      let a := renameVertex P π f j y
      have hv := rename_vertex_mem P hP de π f hf hM hc j y ((F49.ProdApi.mem_verts_cpfP j y).1 hx)
      dsimp only [S]
      rw [← rename_embeds P de π f hf j y]
      let C := P.Q (π j)
      let e := P.e (π j)
      change CPFVtx.mk (Finsupp.mapDomain e (pieceT C (some F) (vs (π j)) 1 a).root)
        (Finsupp.mapDomain e (pieceT C (some F) (vs (π j)) 1 a).pt) = restrictedAction cs χ (pelt P vs)
          (jColour F) ⟨Finsupp.mapDomain e a.root,Finsupp.mapDomain e a.pt⟩
      rw [action_formula C F _ a hv]
      unfold restrictedAction
      dsimp only
      rw [colourNegative_map e (hP.e_inj _) C.chi.colour χ.colour (hP.col _) (jColour F) a.root]
      split
      · rw [F49.ProdApiAuxBlock.pelt_act hP]
      · rw [F49.ProdApiAuxBlock.prod_block hP,F49.ProdApiAuxBlock.pelt_act hP]
        apply congrArg (CPFVtx.mk _)
        exact map_neg (Finsupp.lmapDomain ℝ ℝ e) _)
  exact ⟨h.1,h.2.1⟩

include hf in
theorem fixed_fibre_action (j : Fin P.r) (hj : π j = j) :
    ∃ d : Equiv.Perm (P.Q j).B, (∀ i, P.e j (d i) = de (P.e j i)) ∧
      ∀ x, productAction F P π f vs (F18.PieceFix.pfib P j x) =
        F18.PieceFix.pfib P j (pieceT (P.Q j) (some F) (vs j) d x) := by
  have H (k : Fin P.r) (hk : k = j) (g : (P.Q j).B ≃ (P.Q k).B)
      (hg : ∀ i, P.e k (g i) = de (P.e j i)) :
      ∃ d : Equiv.Perm (P.Q j).B, (∀ i, P.e j (d i) = de (P.e j i)) ∧
        ∀ x : CPFVtx (P.Q j).B,
          toLex (⟨k,pieceT (P.Q k) (some F) (vs k) 1
            ⟨Finsupp.mapDomain g x.root,Finsupp.mapDomain g x.pt⟩⟩ : Σ k, CPFVtx (P.Q k).B) =
          toLex ⟨j,pieceT (P.Q j) (some F) (vs j) d x⟩ := by
    subst k
    refine ⟨g,hg,fun x => ?_⟩
    apply congrArg (fun a => toLex (⟨j,a⟩ : Σ k, CPFVtx (P.Q k).B))
    change Fx _ F (act _ _ (dact 1 (dact g x))) = Fx _ F (act _ _ (dact g x))
    rw [U03Aux.dact_id]
  obtain ⟨d,hd,he⟩ := H (π j) hj (f j) (hf j)
  exact ⟨d,hd,he⟩

include hf in
theorem fixed_orbit_member (j : Fin P.r) (hj : π j = j) :
    ∃ d : Equiv.Perm (P.Q j).B, (∀ i, P.e j (d i) = de (P.e j i)) ∧
      SimpIso (orbPart P (productAction F P π f vs) π j) (piece (P.Q j) (some F) (vs j) d) := by
  obtain ⟨d,hd,he⟩ := fixed_fibre_action F P de π f hf vs j hj
  exact ⟨d,hd,(F18.orbPart_fixed P (productAction F P π f vs) π j hj (some F) (vs j) d
    (fun x _ => he x)).1⟩

include hP hf in
theorem exchanged_component_rank_one (j : Fin P.r) (hj : π j ≠ j)
    (e : D → Q.B) (he : Function.Injective e) (hd : ∀ i, e (de i) = δ (e i))
    (p q : Q.B) (hpq : p ≠ q) (ht : δ = Equiv.swap p q) :
    Fintype.card (P.Q j).B = 1 ∧ Fintype.card (P.Q (π j)).B = 1 := by
  classical
  let S := Finset.univ.image (e ∘ P.e j)
  obtain ⟨a⟩ := (P.Q j).irr.1
  have hS : S.Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hdis : Disjoint S (S.image δ) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hx
    change e (P.e j w) = δ (e (P.e j v)) at hw
    rw [← hd,← hf] at hw
    exact (hP.e_ne (Ne.symm hj) w (f j v)) (he hw)
  have hc : S.card = 1 := by
    rcases swapped_component_support δ p q hpq ht S hS hdis with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [h]
  have h1 : Fintype.card (P.Q j).B = 1 := by
    simpa only [S,Finset.card_image_of_injective _ (he.comp (hP.e_inj j)),Finset.card_univ] using hc
  exact ⟨h1,(Fintype.card_congr (f j)).symm.trans h1⟩

end PermutedProduct

/-- A full-member chart and its restriction to the new faces suffice for the
dimension and relative-homology comparisons, including the empty product. -/
theorem join_step_of_face_chart {W : Type} [LinearOrder W] {r : ℕ} {V : Fin r → Type}
    [∀ j, LinearOrder (V j)] (K N : ∀ j, Finset (Finset (V j)))
    (hK : ∀ j, IsComplex (K j)) (hn : ∀ j, N j ⊆ K j)
    (Y U O : Finset (Finset W)) (hY : IsComplex Y) (hu : U ⊆ Y)
    (f : (Σₗ j, V j) → W) (hb : Set.BijOn f (↑(verts (joinF K))) (↑(verts Y)))
    (hf : ∀ t ⊆ verts (joinF K), t ∈ joinF K ↔ t.image f ∈ Y)
    (hs : ∀ t ⊆ verts (joinF K), t ∈ joinF N ↔ t.image f ∈ U \ O) :
    dim Y = (∑ j, (dim (K j) + 1)) - 1 ∧ ∀ i : ℤ,
      Nonempty (relHomology U O i ≃ₗ[ℤ] homology (joinF N) i) := by
  classical
  have hk := F18.joinF_isComplex K hK
  obtain ⟨e,he,heq⟩ := isoMap_of_vmap (joinF K) Y hk hY f hb hf
  have hsub : joinF N ⊆ joinF K := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨a,Fintype.mem_piFinset.mpr (fun j => hn j (Fintype.mem_piFinset.mp ha j)),rfl⟩
  refine ⟨(F11.simpIso_homIso _ _ ⟨e,he⟩).1.symm.trans (U04Aux.dim_joinFamily K hK),fun i => ?_⟩
  have h := U04Aux.relative_homIso (U := joinF N) (O := ∅) (P := U) (D := O) e
    (fun t ht => he.1 _ (hsub ht)) (fun t ht => he.2.1 _ (hu ht))
    (fun t => by
      rw [Finset.sdiff_empty,heq]
      apply hs
      rintro _ hx
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hx
      exact x.property) i
  change Nonempty (homology (joinF N \ ∅) i ≃ₗ[ℤ] relHomology U O i) at h
  rw [Finset.sdiff_empty] at h
  exact ⟨(Classical.choice h).symm⟩

noncomputable abbrev twistedConj (hδ : IsColDiag Q δ) (w : Q.G) := w*u*(U17Aux.dGrp Q δ hδ w)⁻¹

theorem move_member (hδ : IsColDiag Q δ) (w : Q.G) {s} (hs : s ∈ piece Q (some F) u δ) :
    U04Aux.moveFace Q w s ∈ piece Q (some F) (twistedConj Q u δ hδ w) δ := by
  classical
  let X := cpf Q.cs Q.chi
  let T := pieceT Q (some F) u δ
  let v := twistedConj Q u δ hδ w
  let dg := U17Aux.dGrp Q δ hδ
  have hcancel : w⁻¹ * v * dg w = u := by dsimp only [v,twistedConj,dg]; group
  have ht : Set.MapsTo T (↑(verts X)) (↑(verts X)) := by
    intro a ha
    have hm := maps_face Q F u δ hδ ((F11.Iso.mem_verts X a).1 ha)
    rw [Finset.image_singleton] at hm
    exact (F11.Iso.mem_verts X _).2 hm
  have hb : Set.BijOn (act Q.cs w) (↑(verts X)) (↑(verts X)) := by
    refine ⟨fun a ha => U17Aux.act_mem_verts Q w a ha,(F58.TransApi.act_injective Q.cs w).injOn,?_⟩
    intro a ha
    refine ⟨act Q.cs w⁻¹ a,U17Aux.act_mem_verts Q w⁻¹ a ha,?_⟩
    cases a; simp [act]
  have hm := F43.Transport.vmap_orbitC X X T (pieceT Q (some F) v δ) (act Q.cs w)
    (F16.cpf_isComplex Q.cs Q.chi) (F16.cpf_isComplex Q.cs Q.chi) ht hb
    (fun s _ => ⟨fun h => F16.act_mem_cpf Q.cs Q.chi s h w,fun h => by
      have h' := F16.act_mem_cpf Q.cs Q.chi _ h w⁻¹
      simpa only [Finset.image_image,show act Q.cs w⁻¹ ∘ act Q.cs w = id from
        funext (fun x => by cases x; simp [act]),Finset.image_id] using h'⟩)
    (fun x hx => by
      have h := U17Aux.act_pieceT_conj Q F v w δ hδ x hx
      change act Q.cs w (pieceT Q (some F) (w⁻¹ * v * dg w) δ x) = _ at h
      rwa [hcancel] at h)
  exact (hm.2.1 s (F18.JoinApi.face_subset_verts _ (U04Aux.piece_complex Q F u δ) s hs)).1 hs

theorem move_member_iff (hδ : IsColDiag Q δ) (w : Q.G) (s) :
    U04Aux.moveFace Q w s ∈ piece Q (some F) (twistedConj Q u δ hδ w) δ ↔ s ∈ piece Q (some F) u δ := by
  refine ⟨fun hs => ?_,move_member Q F u δ hδ w⟩
  have h := move_member Q F _ δ hδ w⁻¹ hs
  have he : twistedConj Q (twistedConj Q u δ hδ w) δ hδ w⁻¹ = u := by
    unfold twistedConj
    rw [map_inv,inv_inv]
    group
  have hinv : U04Aux.moveFace Q w⁻¹ (U04Aux.moveFace Q w s) = s := by
    unfold U04Aux.moveFace
    rw [Finset.image_image]
    have ha (a : AtomOf (CPFVtx Q.B)) :
        F43.Shared.amap (act Q.cs w⁻¹) (F43.Shared.amap (act Q.cs w) a) = a := by
      cases a with
      | mk t =>
        apply congrArg AtomOf.mk
        change (t.image (act Q.cs w)).image (act Q.cs w⁻¹) = t
        rw [Finset.image_image,show act Q.cs w⁻¹ ∘ act Q.cs w = id from
          funext (fun x => by cases x; simp [act]),Finset.image_id]
    simpa only [show F43.Shared.amap (act Q.cs w⁻¹) ∘ F43.Shared.amap (act Q.cs w) = id from funext ha,
      Finset.image_id]
  rwa [he,hinv] at h

theorem moved_new_faces_iff (hδ : IsColDiag Q δ) (w : Q.G) (q : Q.B →₀ ℝ)
    (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) (s : Finset (AtomOf (CPFVtx Q.B))) :
    let v := twistedConj Q u δ hδ w
    let τ := U04Aux.moveFace Q w s
    τ ∈ Ublk Q F v δ L w \ Oblk Q F v δ L tb w ↔
      (s ∈ piece Q (some F) u δ ∧ ∃ g : Q.G, vec Q g q = q ∧ InSheet Q g s) ∧
        maximalFor Q (vec Q (cw Q)⁻¹ q) (faceRoots s) := by
  classical
  intro v τ
  have hstab (g : Q.G) : w*g*w⁻¹ ∈ parabolic Q.cs ↑L ↔ vec Q g q = q := by
    rw [← hst,mul_assoc,vec_mul,vec_mul,vec_inv]
    exact (F16.Glue.geometricRepresentation_apply_injective Q.cs w).eq_iff
  have hu : τ ∈ Ublk Q F v δ L w ↔ s ∈ piece Q (some F) u δ ∧
        ∃ g : Q.G, vec Q g q = q ∧ InSheet Q g s := by
    rw [Ublk,Finset.mem_filter,move_member_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨a,ha,hs⟩
      let g := w⁻¹*a*w
      have hg : w*g = a*w := by dsimp [g]; group
      refine ⟨g,(hstab g).1 ?_,(U04Aux.moveFace_sheet Q w g s).1 (hg ▸ hs)⟩
      rwa [hg,mul_assoc,mul_inv_cancel,mul_one]
    · rintro ⟨g,hg,hs⟩
      refine ⟨w*g*w⁻¹,(hstab g).2 hg,?_⟩
      rw [show w*g*w⁻¹*w = w*g by group]
      exact (U04Aux.moveFace_sheet Q w g s).2 hs
  rw [Finset.mem_sdiff,← hu]
  apply and_congr_right
  intro hs
  change _ ∉ (Ublk Q F v δ L w).filter _ ↔ _
  rw [Finset.mem_filter,and_iff_right hs,new_iff_maximalFor Q F v δ L tb w ho hs (vec Q w q) hw hst,
    mul_inv_rev,vec_mul,vec_inv]
  exact forall_congr' (fun g => imp_congr_left ((fixes_faceRoots Q g τ).trans
    ((U04Aux.moveFace_label_fixer Q w g s).trans (fixes_faceRoots Q g s).symm)))

/-- Minimal invariant faces lie in the component orbit of each of their vertices. -/
theorem atom_fibre_orbit {V I : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (T : V → V) (tag : V → I) (π : Equiv.Perm I)
    (hπ : ∀ i, π (π i) = i) (hT : ∀ x, tag (T x) = π (tag x))
    {a : Finset V} (ha : a ∈ atoms X T) {x : V} (hx : x ∈ a) :
    ∀ y ∈ a, tag y = tag x ∨ tag y = π (tag x) := by
  classical
  let p (y : V) := tag y = tag x ∨ tag y = π (tag x)
  have hp (y) : p (T y) ↔ p y := by
    dsimp only [p]
    rw [hT]
    constructor
    · rintro (h | h)
      · exact Or.inr ((hπ (tag y)).symm.trans (congrArg π h))
      · exact Or.inl (π.injective h)
    · rintro (h | h)
      · exact Or.inr (congrArg π h)
      · exact Or.inl ((congrArg π h).trans (hπ _))
  obtain ⟨hf,_,hstay,hmin⟩ := (all_atom_conditions X T a).1 ha
  have hsub := Finset.filter_subset p a
  have hstable : (a.filter p).image T = a.filter p := by
    ext y
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha,hp'⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hstay ▸ Finset.mem_image_of_mem _ ha,(hp z).2 hp'⟩
    · intro h
      obtain ⟨ha,hp'⟩ := Finset.mem_filter.mp h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hstay.symm ▸ ha : y ∈ a.image T)
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,(hp z).1 hp'⟩,rfl⟩
  have he := hmin _ (hX.2 _ hf _ hsub) hsub ⟨x,Finset.mem_filter.mpr ⟨hx,Or.inl rfl⟩⟩ hstable
  intro y hy
  exact (Finset.mem_filter.mp (he.symm ▸ hy : y ∈ a.filter p)).2

/-- A product-member face is determined by its restrictions to the component
orbits, even when an individual atom has vertices in two different components. -/
theorem component_orbit_faces {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (hπ : ∀ j, π (π j) = j) (T : PVtx P → PVtx P) (hT : ∀ x, (ofLex (T x)).1 = π (ofLex x).1)
    (s : Finset (AtomOf (PVtx P))) (hs : s ⊆ verts (memberK P T)) :
    s ∈ memberK P T ↔ ∀ j, s.filter (fun a => ∀ x ∈ a.val, (ofLex x).1 = j ∨ (ofLex x).1 = π j)
      ∈ memberK P T := by
  classical
  let cut (j : Fin P.r) := s.filter (fun a => ∀ x ∈ a.val, (ofLex x).1 = j ∨ (ofLex x).1 = π j)
  have hA {a} (ha : a ∈ s) := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 (hs ha)
  constructor
  · exact fun h j => (F16.orbitC_isComplex _ T (F18.cpfP_isComplex P)).2 _ h _ (Finset.filter_subset _ _)
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (fun a ha => ?_),?_⟩
    · cases a with
      | mk v => exact Finset.mem_map.mpr ⟨v,hA ha,rfl⟩
    · apply (F18.mem_joinF_iff _ _).2
      intro j
      have hraw : (cut j).biUnion AtomOf.val ∈ cpfP P := (Finset.mem_filter.mp (h j)).2
      obtain ⟨t,ht,hslice⟩ := (F18.mem_joinF_iff _ _).1 hraw j
      refine ⟨t,ht,fun x => Iff.trans ?_ (hslice x)⟩
      constructor
      · intro hh
        obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hh
        exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,atom_fibre_orbit _ (F18.cpfP_isComplex P) T
          (fun y : PVtx P => (ofLex y).1) π hπ hT (hA ha) hx⟩,hx⟩
      · intro hh
        obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hh
        exact Finset.mem_biUnion.mpr ⟨a,(Finset.mem_filter.mp ha).1,hx⟩

theorem pLin_isometry (hδ : IsColDiag Q δ) (a b : Q.B →₀ ℝ) :
    form Q (pLin Q u δ a) (pLin Q u δ b) = form Q a b :=
  (F16.Glue.geometricForm_geometricRepresentation Q.cs u (dlin Q δ a) (dlin Q δ b)).trans
    (U18Aux.form_dlin_dlin Q δ hδ a b)

/-- Normalizing the projected transverse vector on a stable component gives
a normal-form factor with the stabilizer of the selected local sheets. -/
theorem stable_nf_at_sheet (hδ : IsColDiag Q δ) (hn : IsNF Q L u δ) (C : CoxFactor)
    (d : Equiv.Perm C.B) (hc : IsColDiag C d) (h2 : d*d = 1) (v : C.G) (s : Q.G)
    (e : C.B → Q.B) (he : Function.Injective e) (hM : ∀ i j, C.M i j = Q.M (e i) (e j))
    (ι : C.G →* Q.G) (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i))
    (hu : ∀ x, grp Q s (Finsupp.mapDomain e (pLin C v d x)) =
      pLin Q u δ (grp Q s (Finsupp.mapDomain e x)))
    (E : Q.B →₀ ℝ) (hfix : pLin Q u δ E = E) (hE : ∀ g, grp Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (q : C.B →₀ ℝ) (hy : ∀ i, form C (simpleRoot i) q = form Q (simpleRoot (e i)) (grp Q s⁻¹ E)) :
    ∃ t : C.G, ∃ S : Finset C.B, grp C t⁻¹ q ∈ F8.closedChamber C.M ∧
      (∀ g, grp C g (grp C t⁻¹ q) = grp C t⁻¹ q ↔ g ∈ parabolic C.cs ↑S) ∧
      IsNF C S (t⁻¹ * v * U17Aux.dGrp C d hc t) d := by
  let j := (grp Q s).comp (Finsupp.lmapDomain ℝ ℝ e)
  let f := (MulAut.conj s).toMonoidHom.comp ι
  have hsimple (k) : form C (simpleRoot k) q = form Q (j (simpleRoot k)) E := by
    rw [hy]
    change _ = form Q (vec Q s (Finsupp.mapDomain e (simpleRoot k))) E
    rw [← F58.XjApi.simpleRoot_mapDomain e k]
    exact (form_move Q s⁻¹ _ _).symm.trans (by rw [inv_inv])
  have hpair (a) : form C a q = form Q (j a) E := by
    change F8.CoxeterMatrix.geometricForm C.M a q = _
    rw [F8.CH.form_eq_sum]
    conv_rhs => rw [← Finsupp.sum_single a]
    unfold Finsupp.sum
    rw [map_sum,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    change a k * form C (simpleRoot k) q = form Q (j (Finsupp.single k (a k))) E
    rw [hsimple,← Finsupp.smul_single_one,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have hq : pLin C v d q = q := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero C.cs
    intro k
    let a := dlin C d (grp C v⁻¹ (simpleRoot k))
    have hk : pLin C v d a = simpleRoot k := by
      change grp C v (dlin C d (dlin C d _)) = _
      rw [U18Aux.dlin_dlin C d h2]
      exact F16.Glue.geometricRepresentation_apply_inv_apply _ _ _
    rw [map_sub]
    apply sub_eq_zero.mpr
    change form C (simpleRoot k) _ = _
    rw [← hk,pLin_isometry C v d hc,hpair,hpair]
    change _ = form Q (grp Q s (Finsupp.mapDomain e (pLin C v d a))) E
    rw [hu]
    exact (pLin_isometry Q u δ hδ (j a) E).symm.trans (by rw [hfix] <;> rfl)
  refine stable_projected_nf Q u δ L hn C v d hc h2 q hq j
    ((F16.Glue.geometricRepresentation_apply_injective Q.cs s).comp (Finsupp.mapDomain_injective he)) f
    (fun g x => ?_) hu (fun g _ hg => ?_)
  · change vec Q s _ = vec Q (s*ι g*s⁻¹) (vec Q s _)
    rw [mul_assoc,vec_mul,vec_mul,vec_inv]
    exact congrArg (vec Q s) (F49.BaseApi.transport_apply Q.cs C.cs e hM ι hi g x).symm
  · apply (hE _).1
    have hh := U04Aux.projected_displacement Q C e hM ι hi (vec Q s⁻¹ E) q (fun k => (hy k).symm) g
    change vec C g q = q at hg
    change vec Q (ι g) (vec Q s⁻¹ E) - vec Q s⁻¹ E = Finsupp.mapDomain e (vec C g q - q) at hh
    rw [hg,sub_self,Finsupp.mapDomain_zero] at hh
    change vec Q (s*ι g*s⁻¹) E = E
    rw [mul_assoc,vec_mul,vec_mul,sub_eq_zero.mp hh]
    exact F16.Glue.geometricRepresentation_apply_inv_apply _ _ _

theorem rank_one_group (i : Q.B) (hi : ∀ j, j = i) (g : Q.G) :
    g = 1 ∨ g = Q.cs.simple i := by
  induction g using CoxeterSystem.simple_induction_left Q.cs with
  | one => exact Or.inl rfl
  | mul_simple_left g j ih =>
    rw [hi j]
    rcases ih with rfl | rfl
    · exact Or.inr (mul_one _)
    · exact Or.inl (Q.cs.simple_mul_simple_self _)

theorem rank_one_neg (i : Q.B) (hi : ∀ j, j = i) (a : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) a = -a := by
  have he : a = (a i) • simpleRoot i := by
    ext j
    rw [hi j]
    simp [simpleRoot]
  have hn : grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_self]
    module
  calc
    _ = grp Q (Q.cs.simple i) ((a i) • simpleRoot i) := congrArg _ he
    _ = -((a i) • simpleRoot i) := by rw [map_smul,hn,smul_neg]
    _ = -a := congrArg Neg.neg he.symm

noncomputable def rankOneVertex (i : Q.B) (p : Bool × Bool) : CPFVtx Q.B :=
  let a := if p.1 then -simpleRoot i else simpleRoot i
  ⟨a,grp Q (if p.2 then Q.cs.simple i else 1) (xv Q.chi a)⟩

theorem rank_one_root (i : Q.B) (hi : ∀ j, j = i) {a : Q.B →₀ ℝ}
    (ha : a ∈ aPos Q.cs) : a = simpleRoot i ∨ a = -simpleRoot i := by
  rcases (F44.Bridge.mem_aPos Q.cs a).1 ha with hp | ⟨j,rfl⟩
  · obtain ⟨w,j,rfl⟩ := hp.1
    rw [hi j]
    rcases rank_one_group Q i hi w with rfl | rfl
    · exact Or.inl (U03Aux.grp_one Q _)
    · exact Or.inr (rank_one_neg Q i hi _)
  · exact Or.inr (by rw [hi j])

theorem rank_one_vertices (i : Q.B) (hi : ∀ j, j = i) (x : CPFVtx Q.B) :
    x ∈ verts (cpf Q.cs Q.chi) ↔ ∃ p, rankOneVertex Q i p = x := by
  constructor
  · intro hx
    obtain ⟨hr,w,hp⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi x).1 hx
    rcases rank_one_root Q i hi hr with h | h <;> rcases rank_one_group Q i hi w with rfl | rfl
    · exact ⟨(false,false),F58.ProjApi.cpfvtx_eq h.symm (by simpa [rankOneVertex,grp,h] using hp.symm)⟩
    · exact ⟨(false,true),F58.ProjApi.cpfvtx_eq h.symm (by simpa [rankOneVertex,grp,h] using hp.symm)⟩
    · exact ⟨(true,false),F58.ProjApi.cpfvtx_eq h.symm (by simpa [rankOneVertex,grp,h] using hp.symm)⟩
    · exact ⟨(true,true),F58.ProjApi.cpfvtx_eq h.symm (by simpa [rankOneVertex,grp,h] using hp.symm)⟩
  · rintro ⟨⟨n,s⟩,rfl⟩
    apply (F44.Vert.mem_verts_cpf Q.cs Q.chi _).2
    refine ⟨?_,if s then Q.cs.simple i else 1,rfl⟩
    cases n
    · exact (F44.Bridge.mem_aPos Q.cs _).2 (Or.inl (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i))
    · exact F44.Vert.neg_simpleRoot_mem_aPos Q.cs i

theorem rank_one_faces (i : Q.B) (hi : ∀ j, j = i) (s : Finset (CPFVtx Q.B)) :
    s ∈ cpf Q.cs Q.chi ↔ s.card ≤ 1 ∧ ∀ x ∈ s, ∃ p, rankOneVertex Q i p = x := by
  classical
  constructor
  · intro h
    refine ⟨?_,fun x hx => (rank_one_vertices Q i hi x).1 (F18.JoinApi.face_subset_verts _
      (F16.cpf_isComplex Q.cs Q.chi) s h hx)⟩
    obtain ⟨f,hf,g,hsh⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi s).1 h
    let vertex (a : Q.B →₀ ℝ) : CPFVtx Q.B := ⟨a,grp Q g (xv Q.chi a)⟩
    have he : s = f.image vertex := Finset.ext fun x => (hsh x).trans Finset.mem_image.symm
    have hcard : Fintype.card Q.B = 1 := Fintype.card_eq_one_iff.mpr ⟨i,hi⟩
    rw [he,← hcard]
    exact Finset.card_image_le.trans (F60.gamma_pure Q.cs Q.chi f hf).1
  · rintro ⟨hcard,hs⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact (F16.cpf_isComplex Q.cs Q.chi).1
    · have he : s = {x} := Finset.Subset.antisymm
        (fun y hy => Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard y hy x hx))
        (Finset.singleton_subset_iff.mpr hx)
      rw [he]
      exact (F11.Iso.mem_verts _ _).1 ((rank_one_vertices Q i hi x).2 (hs x hx))

end T6TWAux
end HXRF
