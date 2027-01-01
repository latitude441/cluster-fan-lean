/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part1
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
namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U03Aux

theorem face_in_sheet {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u δ) :
    ∃ b, InSheet Q b σ := by
  classical
  have hc := (Finset.mem_filter.mp hσ).2
  obtain ⟨⟨f, b⟩, _, hfb⟩ := Finset.mem_image.mp hc
  refine ⟨b, ?_⟩
  intro A hA x hx
  have hx' : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  rw [← hfb] at hx'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
  rfl

theorem face_in_block {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    (L : Finset Q.B) {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u δ) :
    ∃ b, σ ∈ Ublk Q F u δ L b := by
  classical
  obtain ⟨b, hb⟩ := face_in_sheet hσ
  exact ⟨b, Finset.mem_filter.mpr ⟨hσ, 1, (parabolic Q.cs ↑L).one_mem, by simpa using hb⟩⟩

theorem inBlock_of_same {Q : CoxFactor} {L : Finset Q.B} {a b : Q.G}
    (h : a * b⁻¹ ∈ parabolic Q.cs (↑L)) {σ} (hs : InBlock Q L a σ) : InBlock Q L b σ := by
  obtain ⟨g, hg, hs⟩ := hs
  refine ⟨g * (a * b⁻¹), (parabolic Q.cs ↑L).mul_mem hg h, ?_⟩
  simpa [mul_assoc] using hs

open Classical in
noncomputable def stage (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (n : ℕ) :=
  (piece Q (some F) u δ).filter fun σ => ∃ b, tb b < n ∧ InBlock Q L b σ

theorem stage_zero (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) : stage Q F u δ L tb 0 = ∅ := by
  classical
  simp [stage]

theorem stage_covers (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) : ∃ n, stage Q F u δ L tb n = piece Q (some F) u δ := by
  classical
  letI := Fintype.ofFinite Q.G
  refine ⟨Finset.univ.sup tb + 1, ?_⟩
  ext σ
  simp only [stage, Finset.mem_filter, and_iff_left_iff_imp]
  intro hs
  obtain ⟨b, hb⟩ := face_in_block L hs
  exact ⟨b, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b)), (Finset.mem_filter.mp hb).2⟩

theorem stage_succ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (ht : IsBlockOrder Q L tb) (b : Q.G) :
    stage Q F u δ L tb (tb b + 1) = Kbefore Q F u δ L tb b ∪ Ublk Q F u δ L b := by
  classical
  ext σ
  simp only [stage, Kbefore, Ublk, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hs, a, hlt, ha⟩
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt)) with h | h
    · exact Or.inl ⟨hs, a, h, ha⟩
    · exact Or.inr ⟨hs, inBlock_of_same ((ht.1 b a).mp h.symm) ha⟩
  · rintro (⟨hs, a, h, ha⟩ | ⟨hs, hb⟩)
    · exact ⟨hs, a, Nat.lt_succ_of_lt h, ha⟩
    · exact ⟨hs, b, Nat.lt_succ_self _, hb⟩

theorem stage_excision (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (ht : IsBlockOrder Q L tb) (b : Q.G) :
    stage Q F u δ L tb (tb b + 1) \ stage Q F u δ L tb (tb b) =
      Ublk Q F u δ L b \ Oblk Q F u δ L tb b := by
  classical
  rw [stage_succ Q F u δ L tb ht b]
  change (_ ∪ _) \ Kbefore Q F u δ L tb b = _
  ext σ
  simp only [Oblk, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
  tauto

theorem kap_congr {Q : CoxFactor} {L : Finset Q.B} {a b : Q.G}
    (h : a*b⁻¹ ∈ parabolic Q.cs ↑L) : kap Q L a = kap Q L b := by
  let P := parabolic Q.cs ↑L
  have incl (x y : Q.G) (hxy : x*y⁻¹ ∈ P) (n : ℕ)
      (hn : ∃ g ∈ P, Q.cs.length (g*x*cw Q) = n) :
      ∃ g ∈ P, Q.cs.length (g*y*cw Q) = n := by
    obtain ⟨g, hg, hn⟩ := hn
    exact ⟨g*(x*y⁻¹), P.mul_mem hg hxy, by simpa [mul_assoc] using hn⟩
  unfold kap
  congr 1
  ext n
  exact ⟨incl a b h n, incl b a (by simpa using P.inv_mem h) n⟩

theorem blockMin_exists (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) :
    ∃ z, IsBlockMin Q L b z := by
  let s : Set ℕ := {n | ∃ g ∈ parabolic Q.cs ↑L, Q.cs.length (g*b*cw Q) = n}
  have hn : s.Nonempty := ⟨_, 1, (parabolic Q.cs ↑L).one_mem, rfl⟩
  obtain ⟨g, hg, hlen⟩ := Nat.sInf_mem hn
  exact ⟨g*b*cw Q, ⟨g, hg, rfl⟩, hlen⟩

theorem blockOrder_exists (Q : CoxFactor) (L : Finset Q.B) : ∃ tb, IsBlockOrder Q L tb := by
  classical
  letI := Fintype.ofFinite Q.G
  let P := parabolic Q.cs ↑L
  let C (b : Q.G) := Finset.univ.filter fun a : Q.G => a * b⁻¹ ∈ P
  have heq (a b : Q.G) : C a = C b ↔ b*a⁻¹ ∈ P := by
    have mem (a b : Q.G) : a ∈ C b ↔ a*b⁻¹ ∈ P := by simp [C]
    have sub (a b : Q.G) (h : a*b⁻¹ ∈ P) : C a ⊆ C b := by
      intro x hx
      apply (mem _ _).mpr
      simpa [mul_assoc] using P.mul_mem ((mem _ _).mp hx) h
    constructor
    · intro hab
      apply (mem b a).mp
      rw [hab, mem]
      simp
    · intro h
      exact Finset.Subset.antisymm (sub a b (by simpa using P.inv_mem h)) (sub b a h)
  let m := Fintype.card (Finset Q.G)
  let e := Fintype.equivFin (Finset Q.G)
  let tb (b : Q.G) := kap Q L b * m + (e (C b)).val
  have hlt (a b : Q.G) (h : kap Q L a < kap Q L b) : tb a < tb b := by
    change _ * m + (e (C a)).val < _ * m + (e (C b)).val
    calc
      _ < kap Q L a * m + m := Nat.add_lt_add_left (e (C a)).isLt _
      _ = (kap Q L a + 1) * m := by simp [Nat.add_mul]
      _ ≤ kap Q L b * m := Nat.mul_le_mul_right m h
      _ ≤ _ := Nat.le_add_right _ _
  refine ⟨tb, ?_, hlt⟩
  intro a b
  constructor
  · intro ht
    have hk : kap Q L a = kap Q L b := by
      rcases lt_trichotomy (kap Q L a) (kap Q L b) with h | h | h
      · exact False.elim ((hlt a b h).ne ht)
      · exact h
      · exact False.elim ((hlt b a h).ne ht.symm)
    change kap Q L a*m + _ = kap Q L b*m + _ at ht
    rw [hk] at ht
    exact (heq a b).mp (e.injective (Fin.ext (Nat.add_left_cancel ht)))
  · intro h
    have hc := (heq a b).mpr h
    have hk := kap_congr (Q := Q) (L := L) h
    simp only [tb, hc, hk]

theorem stage_gap (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (n : ℕ) (h : ∀ b, tb b ≠ n) :
    stage Q F u δ L tb (n+1) = stage Q F u δ L tb n := by
  classical
  ext σ
  simp only [stage, Finset.mem_filter]
  apply and_congr_right'
  constructor
  · rintro ⟨b, hb, hs⟩
    exact ⟨b, lt_of_le_of_ne (Nat.le_of_lt_succ hb) (h b), hs⟩
  · rintro ⟨b, hb, hs⟩
    exact ⟨b, Nat.lt_succ_of_lt hb, hs⟩

theorem stage_mono (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) {n m : ℕ} (h : n ≤ m) :
    stage Q F u δ L tb n ⊆ stage Q F u δ L tb m := by
  classical
  intro σ hs
  obtain ⟨hσ, b, hb, hi⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hσ, b, lt_of_lt_of_le hb h, hi⟩

theorem stage_complex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (n : ℕ)
    (hK : IsComplex (piece Q (some F) u δ)) (hne : (stage Q F u δ L tb n).Nonempty) :
    IsComplex (stage Q F u δ L tb n) := by
  classical
  have down : ∀ σ ∈ stage Q F u δ L tb n, ∀ τ, τ ⊆ σ → τ ∈ stage Q F u δ L tb n := by
    intro σ hs τ hsub
    obtain ⟨hσ, b, hb, g, hg, hs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr
      ⟨hK.2 _ hσ _ hsub, b, hb, g, hg, fun A hA => hs A (hsub hA)⟩
  obtain ⟨σ, hσ⟩ := hne
  exact ⟨down σ hσ _ (Finset.empty_subset _), down⟩

theorem empty_homology {V : Type} [LinearOrder V] (n : ℤ) :
    Subsingleton (homology (∅ : Finset (Finset V)) n) := by
  classical
  haveI : IsEmpty (faces (∅ : Finset (Finset V)) n) := ⟨by
    rintro ⟨s, hs⟩
    simpa [faces] using hs⟩
  infer_instance

theorem coreAt_of_no_new {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {tb : Q.G → ℕ} {b : Q.G} (h : ¬ NewFace Q F u δ L tb b) :
    CoreAt Q F u δ L tb b := by
  classical
  have ho : Oblk Q F u δ L tb b = Ublk Q F u δ L b := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro σ hσ
    exact Classical.byContradiction fun hn => h ⟨σ, hσ, hn⟩
  have hz (i : ℤ) : Subsingleton (relHomology (Ublk Q F u δ L b) (Oblk Q F u δ L tb b) i) := by
    change Subsingleton (homology (_ \ _) i)
    simpa [ho] using (empty_homology (V := AtomOf (CPFVtx Q.B)) i)
  refine ⟨fun i _ => hz i, ?_⟩
  letI := hz (dim (piece Q (some F) u δ))
  infer_instance

theorem lower_of_steps (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (ht : IsBlockOrder Q L tb)
    (hK : IsComplex (piece Q (some F) u δ)) (hc : ∀ b, CoreAt Q F u δ L tb b) :
    F16.LowerVanishing (piece Q (some F) u δ) := by
  classical
  let S := stage Q F u δ L tb
  have hv (k : ℕ) (i : ℤ) (hi : i < dim (piece Q (some F) u δ)) : Subsingleton (homology (S k) i) := by
    induction k generalizing i with
    | zero => simpa only [S, stage_zero] using (empty_homology (V := AtomOf (CPFVtx Q.B)) i)
    | succ k ih =>
      by_cases hk : ∃ b, tb b = k
      · obtain ⟨b, hb⟩ := hk
        have hr : Subsingleton (relHomology (S (k+1)) (S k) i) := by
          change Subsingleton (homology (S (k+1) \ S k) i)
          rw [← hb, show S (tb b + 1) \ S (tb b) = _ from stage_excision Q F u δ L tb ht b]
          exact (hc b).1 i (ne_of_lt hi)
        by_cases hem : S k = ∅
        · change Subsingleton (homology (S (k+1) \ S k) i) at hr
          simpa only [hem, Finset.sdiff_empty] using hr
        · have hne := Finset.nonempty_iff_ne_empty.mpr hem
          have sub := stage_mono Q F u δ L tb (Nat.le_succ k)
          exact (F40.Shared.vanish_iff_rel _ _ (stage_complex Q F u δ L tb k hK hne)
            (stage_complex Q F u δ L tb (k+1) hK (hne.mono sub)) sub i (ih i hi)
            (ih (i - 1) (by omega))).mpr hr
      · have hgap := stage_gap Q F u δ L tb k (not_exists.mp hk)
        simpa only [S, hgap] using ih i hi
  obtain ⟨n, hn⟩ := stage_covers Q F u δ L tb
  intro i hi
  simpa only [S, hn] using hv n i hi

theorem piece_complex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem block_down {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {b : Q.G} {f t : Finset (AtomOf (CPFVtx Q.B))}
    (hf : f ∈ Ublk Q F u δ L b) (ht : t ⊆ f) : t ∈ Ublk Q F u δ L b := by
  classical
  obtain ⟨hk, g, hg, hs⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨(piece_complex Q F u δ).2 _ hk _ ht,
    g, hg, fun A hA => hs A (ht hA)⟩

theorem join_of_full_faces {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {b : Q.G}
    (hfull : ∀ t ∈ Mblk Q F u δ L b, Ablk Q F u δ L b ∪ t ∈ Ublk Q F u δ L b) (f) :
    f ∈ Ublk Q F u δ L b ↔ ∃ a ⊆ Ablk Q F u δ L b, ∃ t ∈ Mblk Q F u δ L b, f = a ∪ t := by
  classical
  constructor
  · intro hf
    let a := f.filter (IsNAtom Q F)
    let t := f.filter (fun v => ¬IsNAtom Q F v)
    have ha : a ⊆ Ablk Q F u δ L b := by
      intro v hv
      obtain ⟨hv, hN⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hf, hv⟩, hN⟩
    have ht : t ∈ Mblk Q F u δ L b :=
      Finset.mem_filter.mpr ⟨block_down hf (Finset.filter_subset _ _),
        fun v hv => (Finset.mem_filter.mp hv).2⟩
    refine ⟨a, ha, t, ht, ?_⟩
    ext v
    simp only [a, t, Finset.mem_union, Finset.mem_filter]
    tauto
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact block_down (hfull t ht) (Finset.union_subset_union ha Finset.Subset.rfl)

theorem disjoint_parts {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {b : Q.G} {v : AtomOf (CPFVtx Q.B)} (hv : v ∈ Ablk Q F u δ L b)
    (t) (ht : t ∈ Mblk Q F u δ L b) : v ∉ t := by
  classical
  exact fun h => (Finset.mem_filter.mp ht).2 v h (Finset.mem_filter.mp hv).2

theorem full_restriction_faces {V : Type} [DecidableEq V] {A R : Finset V}
    {U O M M' : Finset (Finset V)} (hRA : R = A)
    (hjoin : ∀ f, f ∈ U ↔ ∃ a ⊆ A, ∃ t ∈ M, f = a ∪ t)
    (hold : ∀ a ⊆ A, ∀ t ∈ M, a ∪ t ∈ O ↔ ¬ R ⊆ a ∨ t ∈ M') :
    U \ O = (M \ M').image (fun t => A ∪ t) := by
  classical
  subst R
  ext f
  constructor
  · intro hf
    obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨a, ha, t, ht, rfl⟩ := (hjoin _).mp hu
    have hnew := mt ((hold a ha t ht).mpr) hn
    have he : a = A := Finset.Subset.antisymm ha (by tauto)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_sdiff.mpr ⟨ht, by tauto⟩, by rw [he]⟩
  · intro hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp ht
    refine Finset.mem_sdiff.mpr ⟨(hjoin _).mpr ⟨A, Finset.Subset.rfl, t, hm, rfl⟩, ?_⟩
    simpa [hold A Finset.Subset.rfl t hm] using hn

theorem partial_restriction_toggle {V : Type} [DecidableEq V] {A R : Finset V}
    {U O M M' : Finset (Finset V)} (v : V) (hv : v ∈ A) (hn : v ∉ R)
    (hm : ∀ t ∈ M, v ∉ t)
    (hjoin : ∀ f, f ∈ U ↔ ∃ a ⊆ A, ∃ t ∈ M, f = a ∪ t)
    (hold : ∀ a ⊆ A, ∀ t ∈ M, a ∪ t ∈ O ↔ ¬ R ⊆ a ∨ t ∈ M')
    (f : Finset V) (hf : f ∈ U \ O) : insert v f ∈ U \ O ∧ f.erase v ∈ U \ O := by
  classical
  obtain ⟨hU, hO⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨a, ha, t, ht, rfl⟩ := (hjoin f).mp hU
  have hnew := mt ((hold a ha t ht).mpr) hO
  have hR : R ⊆ a := by tauto
  have ht' : t ∉ M' := by tauto
  have make (b : Finset V) (hb : b ⊆ A) (hR' : R ⊆ b) : b ∪ t ∈ U \ O := by
    exact Finset.mem_sdiff.mpr ⟨(hjoin _).mpr ⟨b, hb, t, ht, rfl⟩,
      fun ho => ((hold b hb t ht).mp ho).elim (fun h => h hR') ht'⟩
  constructor
  · rw [← Finset.insert_union]
    refine make _ ?_ (hR.trans (Finset.subset_insert _ _))
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hv
    · exact ha hj
  · have hvt := hm t ht
    have he : (a ∪ t).erase v = a.erase v ∪ t := by ext x; simp; grind
    rw [he]
    exact make _ ((Finset.erase_subset ..).trans ha)
      (fun j hj => Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), hR hj⟩)

theorem coreAt_of_empty {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {tb : Q.G → ℕ} {b z : Q.G}
    (h : P2star Q F u δ L) (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hA : Ablk Q F u δ L b = ∅) : CoreAt Q F u δ L tb b := by
  classical
  have hR : Rblk Q F u δ L b z = Ablk Q F u δ L b := by simp [Rblk, hA]
  have hM : Mblk Q F u δ L b = Ublk Q F u δ L b := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro σ hσ
    refine Finset.mem_filter.mpr ⟨hσ, ?_⟩
    intro A hmem hN
    have ha : A ∈ Ablk Q F u δ L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ, hσ, hmem⟩, hN⟩
    simpa [hA] using ha
  simpa [CoreAt, Mpblk, Oblk, hA, hM] using h tb ht b z hz hR

theorem free_top {V : Type} [LinearOrder V] (K : Finset (Finset V)) :
    Module.Free ℤ (homology K (dim K)) := by
  classical
  haveI : IsEmpty (faces K (dim K + 1)) := by
    constructor
    rintro ⟨s, hs⟩
    obtain ⟨hs, hcard⟩ := Finset.mem_filter.mp hs
    have hle := Finset.le_sup (f := Finset.card) hs
    unfold dim at hcard
    omega
  have hb : bd K (dim K + 1) (dim K) = 0 := by
    apply LinearMap.ext
    intro c
    rw [Subsingleton.elim c 0, map_zero, map_zero]
  unfold homology
  rw [hb, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ rfl).symm

section Cone
variable {V : Type} [LinearOrder V]

theorem hom_ss_of_boundaries (K : Finset (Finset V)) (n : ℤ)
    (h : ∀ c : Chains K n, bd K n (n-1) c = 0 → ∃ d, bd K (n+1) n d = c) :
    Subsingleton (homology K n) := by
  have hz (q : homology K n) : q = 0 := by
    induction q using Submodule.Quotient.induction_on with
    | _ c =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact h c.val c.property
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem point_acyclic (v : V) (i : ℤ) : Subsingleton (homology ({v} : Finset V).powerset i) := by
  classical
  let K := ({v} : Finset V).powerset
  let p : faces K 0 := ⟨{v}, by simp [faces,K]⟩
  let e : faces K (-1) := ⟨∅, by simp [faces,K]⟩
  have face_cases {j : ℤ} (s : faces K j) : s.val = ∅ ∨ s.val = {v} :=
    Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp s.property).1)
  have eqp (s : faces K 0) : s = p := by
    have hc := (Finset.mem_filter.mp s.property).2
    rcases face_cases s with hs | hs
    · simp [hs] at hc
    · exact Subtype.ext hs
  have eqe (s : faces K (-1)) : s = e := by
    have hc := (Finset.mem_filter.mp s.property).2
    rcases face_cases s with hs | hs
    · exact Subtype.ext hs
    · simp [hs] at hc
  haveI : Subsingleton (faces K 0) := ⟨fun s t => (eqp s).trans (eqp t).symm⟩
  have hbd (c : Chains K 0) (s : faces K (-1)) : bd K 0 (-1) c s = c p := by
    rw [eqe s]
    change ∑ t : faces K 0, bdMatrix K 0 (-1) e t * c t = c p
    rw [Fintype.sum_subsingleton _ p]
    have hfil : ({v} : Finset V).filter (· < v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      simp
    simp [bdMatrix,p,e,sign,hfil]
  change Subsingleton (homology K i)
  apply hom_ss_of_boundaries
  intro c hc
  by_cases h0 : i = 0
  · subst i
    have h := congrFun hc e
    change bd K 0 (-1) c e = 0 at h
    rw [hbd] at h
    refine ⟨0, ?_⟩
    rw [map_zero]
    funext s
    change (0 : ℤ) = c s
    rw [eqp s]
    exact h.symm
  by_cases hm : i = -1
  · subst i
    refine ⟨fun _ => c e, ?_⟩
    funext s
    change bd K 0 (-1) _ s = c s
    rw [hbd, eqe s]
  · refine ⟨0, ?_⟩
    funext s
    have hs := (Finset.mem_filter.mp s.property).2
    rcases face_cases s with h | h <;> simp [h] at hs <;> omega

theorem cone_acyclic (K : Finset (Finset V)) (hK : IsComplex K) (v : V)
    (hc : ∀ f ∈ K, insert v f ∈ K) (i : ℤ) : Subsingleton (homology K i) := by
  classical
  let C := (K.biUnion id).erase v
  apply F40.filt_vanish K C hK i
  intro τ hτ hτC
  have hlink : F40.capLink K C τ = ({v} : Finset V).powerset := by
    ext f
    constructor
    · intro hf
      apply Finset.mem_powerset.mpr
      intro w hw
      by_contra hn
      have hne : w ≠ v := by simpa using hn
      obtain ⟨hl, hD⟩ := Finset.mem_filter.mp hf
      have hm : w ∈ K.biUnion id := Finset.mem_biUnion.mpr ⟨f, (Finset.mem_filter.mp hl).1, hw⟩
      have hwC : w ∈ C := Finset.mem_erase.mpr ⟨hne, hm⟩
      exact Finset.disjoint_left.mp hD hw hwC
    · intro hf
      have hsub := Finset.mem_powerset.mp hf
      rcases Finset.subset_singleton_iff.mp hsub with he | he
      · subst f
        simp [F40.capLink, link, hK.1, hτ]
      · subst f
        have hn : v ∉ τ := fun h => (Finset.notMem_erase v _) (hτC h)
        simp [F40.capLink, link, C, hn, hc τ hτ, show {v} ∈ K by simpa using hc ∅ hK.1]
  rw [hlink]
  exact point_acyclic _ _

def Down (K : Finset (Finset V)) : Prop :=
  ∀ f ∈ K, ∀ t, t ⊆ f → t ∈ K

theorem complex_of_nonempty {K : Finset (Finset V)} (hd : Down K) (hn : K.Nonempty) :
    IsComplex K := by
  obtain ⟨s, hs⟩ := hn
  exact ⟨hd s hs ∅ (Finset.empty_subset s), hd⟩

def coneOn (v : V) (K : Finset (Finset V)) : Finset (Finset V) :=
  K ∪ K.image (insert v)

theorem mem_coneOn {v : V} {K : Finset (Finset V)} {s : Finset V} (h : Down K) :
    s ∈ coneOn v K ↔ s.erase v ∈ K := by
  classical
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hk | hi
    · exact h s hk _ (Finset.erase_subset _ _)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.erase_insert_eq_erase]
      exact h t ht _ (Finset.erase_subset _ _)
  · intro hs
    by_cases hv : v ∈ s
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hs, Finset.insert_erase hv⟩)
    · exact Finset.mem_union_left _ (by simpa [Finset.erase_eq_of_notMem hv] using hs)

theorem cone_down (v : V) {K : Finset (Finset V)} (hd : Down K) : Down (coneOn v K) := by
  intro s hs t ht
  exact (mem_coneOn hd).mpr <| hd _ ((mem_coneOn hd).mp hs) _ (Finset.erase_subset_erase _ ht)

theorem cone_insert (v : V) (K : Finset (Finset V)) (s : Finset V) (hs : s ∈ coneOn v K) :
    insert v s ∈ coneOn v K := by
  rcases Finset.mem_union.mp hs with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    simpa only [Finset.insert_idem] using (show insert v t ∈ coneOn v K from
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))

theorem union_down {K M : Finset (Finset V)} (hk : Down K) (hm : Down M) : Down (K ∪ M) := by
  intro s hs t ht
  rcases Finset.mem_union.mp hs with h | h
  · exact Finset.mem_union_left _ (hk _ h _ ht)
  · exact Finset.mem_union_right _ (hm _ h _ ht)

theorem rel_cones_vanish (K M : Finset (Finset V)) (hK : IsComplex K) (hM : Down M)
    (hsub : M ⊆ K) (v : V) (hk : ∀ s ∈ K, insert v s ∈ K)
    (hm : ∀ s ∈ M, insert v s ∈ M) (n : ℤ) : Subsingleton (relHomology K M n) := by
  classical
  by_cases hem : M = ∅
  · change Subsingleton (homology (K \ M) n)
    simpa [hem] using cone_acyclic K hK v hk n
  · have hmC := complex_of_nonempty hM (Finset.nonempty_iff_ne_empty.mpr hem)
    exact (F40.Shared.vanish_iff_rel M K hmC hK hsub n (cone_acyclic M hmC v hm n)
      (cone_acyclic M hmC v hm (n-1))).mp (cone_acyclic K hK v hk n)

theorem cone_step_faces {K M : Finset (Finset V)} (hM : Down M) (v : V) (hab : ∀ f ∈ K, v ∉ f) :
    coneOn v K \ (K ∪ coneOn v M) = (K \ M).image (insert v) := by
  ext f
  constructor
  · intro hf
    obtain ⟨hu, ho⟩ := Finset.mem_sdiff.mp hf
    rcases Finset.mem_union.mp hu with h | h
    · exact False.elim (ho (Finset.mem_union_left _ h))
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hs, fun hm =>
        ho (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)))⟩, rfl⟩
  · intro hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hs, hnm⟩ := Finset.mem_sdiff.mp hs
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs), ?_⟩
    intro ho
    rcases Finset.mem_union.mp ho with h | h
    · exact hab _ h (Finset.mem_insert_self ..)
    · have he := (mem_coneOn hM).mp h
      exact hnm (by simpa [Finset.erase_eq_of_notMem (hab s hs)] using he)

theorem cone_pair_step {K M : Finset (Finset V)} (hK : IsComplex K) (hM : Down M)
    (hsub : M ⊆ K) (v : V) (hab : ∀ f ∈ K, v ∉ f) (n : ℤ)
    (hvan : Subsingleton (homology (K \ M) (n-1))) :
    Subsingleton (homology ((K \ M).image (insert v)) n) := by
  classical
  let U := coneOn v K
  let C := coneOn v M
  let O := K ∪ C
  have hKU : K ⊆ U := Finset.subset_union_left
  have hKC : IsComplex U := ⟨hKU hK.1, cone_down v hK.2⟩
  have hKO : IsComplex O := ⟨Finset.mem_union_left _ hK.1, union_down hK.2 (cone_down v hM)⟩
  have hOU : O ⊆ U := by
    apply Finset.union_subset hKU
    intro f hf
    exact (mem_coneOn hK.2).mpr (hsub ((mem_coneOn hM).mp hf))
  have hKdiff : O \ C = K \ M := by
    ext f
    simp only [Finset.mem_sdiff, O, Finset.mem_union]
    have hkc (hf : f ∈ K) : f ∈ C ↔ f ∈ M := by
      simpa [C, Finset.erase_eq_of_notMem (hab f hf)] using
        (mem_coneOn (v := v) (s := f) hM)
    constructor
    · rintro ⟨hk | hc, hn⟩
      · exact ⟨hk, fun hm => hn ((hkc hk).mpr hm)⟩
      · exact (hn hc).elim
    · rintro ⟨hk, hn⟩
      exact ⟨Or.inl hk, fun hc => hn ((hkc hk).mp hc)⟩
  have hvO : Subsingleton (homology O (n-1)) := by
    by_cases he : C = ∅
    · simpa [he] using (hKdiff ▸ hvan : Subsingleton (homology (O \ C) (n-1)))
    · have hC := complex_of_nonempty (cone_down v hM) (Finset.nonempty_iff_ne_empty.mpr he)
      apply (F40.Shared.vanish_iff_rel C O hC hKO Finset.subset_union_right (n-1)
        (cone_acyclic C hC v (cone_insert v M) _)
        (cone_acyclic C hC v (cone_insert v M) _)).mpr
      change Subsingleton (homology (O \ C) (n-1))
      rw [hKdiff]
      exact hvan
  have hrest : U \ O = (K \ M).image (insert v) := cone_step_faces hM v hab
  rw [← hrest]
  letI := hvO
  exact (F40.Bridge.vanish_iff_conn O U hKO hKC hOU n |>.mp
    (cone_acyclic U hKC v (cone_insert v K) n)).2.subsingleton

theorem prefix_vanish (A : Finset V) : ∀ (K M : Finset (Finset V)), IsComplex K → Down M → M ⊆ K →
    (∀ v ∈ A, ∀ f ∈ K, v ∉ f) → ∀ n : ℤ, Subsingleton (homology (K \ M) (n - A.card)) →
    Subsingleton (homology ((K \ M).image (fun t => A ∪ t)) n) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro K M hk hm hsub hdis n hh
    simpa using hh
  | @insert v A hv ih =>
    intro K M hk hm hsub hdis n hh
    let U := coneOn v K
    let O := K ∪ coneOn v M
    have hab := hdis v (Finset.mem_insert_self ..)
    have hU : IsComplex U :=
      ⟨Finset.mem_union_left _ hk.1, cone_down v hk.2⟩
    have hO : Down O := union_down hk.2 (cone_down v hm)
    have hOU : O ⊆ U := by
      apply Finset.union_subset Finset.subset_union_left
      intro f hf
      exact (mem_coneOn hk.2).mpr (hsub ((mem_coneOn hm).mp hf))
    have he : U \ O = (K \ M).image (insert v) := cone_step_faces hm v hab
    have hdis' : ∀ w ∈ A, ∀ f ∈ U, w ∉ f := by
      intro w hw f hf
      have ha := hdis w (Finset.mem_insert_of_mem hw)
      rcases Finset.mem_union.mp hf with hf | hf
      · exact ha f hf
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
        exact fun h => (Finset.mem_insert.mp h).elim (fun e => hv (e ▸ hw)) (ha g hg)
    have hmid : Subsingleton (homology (U \ O) (n - (A.card : ℤ))) := by
      rw [he]
      apply cone_pair_step hk hm hsub v hab
      have eqn : n - (A.card : ℤ) - 1 = n - ((insert v A).card : ℤ) := by
        rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
        omega
      rw [eqn]
      exact hh
    have h := ih U O hU hO hOU hdis' n hmid
    simpa only [he, Finset.image_image, Function.comp_def, Finset.union_insert, Finset.insert_union] using h

end Cone

theorem old_of_vertical_steps {V : Type} [DecidableEq V] {A R : Finset V}
    {M O : Finset (Finset V)} (hO : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O)
    (hdesc : ∀ a ⊆ A, ∀ t ∈ M, ¬ R ⊆ a → a ∪ t ∈ O)
    (hasc : ∀ a ⊆ A, ∀ t ∈ M, ∀ v ∈ A, v ∉ R → a ∪ t ∈ O → insert v a ∪ t ∈ O)
    {a t : Finset V} (ha : a ⊆ A) (ht : t ∈ M) :
    a ∪ t ∈ O ↔ ¬R ⊆ a ∨ A ∪ t ∈ O := by
  classical
  constructor
  · intro ho
    by_cases hR : R ⊆ a
    · right
      have add (b : Finset V) (hb : b ⊆ A \ a) : (b ∪ a) ∪ t ∈ O := by
        induction b using Finset.induction_on with
        | empty => simpa using ho
        | @insert v b hv ih =>
          have hsub : b ⊆ A \ a := (Finset.subset_insert _ _).trans hb
          have hm := Finset.mem_sdiff.mp (hb (Finset.mem_insert_self ..))
          have hi := hasc (b ∪ a) (Finset.union_subset (hsub.trans Finset.sdiff_subset) ha) t ht v hm.1
            (fun hx => hm.2 (hR hx)) (ih hsub)
          simpa only [Finset.insert_union] using hi
      have eqA : (A \ a) ∪ a = A := Finset.sdiff_union_of_subset ha
      simpa only [eqA] using add (A \ a) Finset.Subset.rfl
    · exact Or.inl hR
  · rintro (h | h)
    · exact hdesc a ha t ht h
    · exact hO _ h _ (Finset.union_subset_union ha Finset.Subset.rfl)

theorem before_down (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G) : Down (Kbefore Q F u δ L tb b) := by
  classical
  intro s hs t ht
  obtain ⟨hk, b', hlt, g, hg, hsheet⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨(piece_complex Q F u δ).2 _ hk _ ht, b', hlt, g, hg,
    fun a ha => hsheet a (ht ha)⟩

theorem block_vanish_of_form (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b z : Q.G)
    (hz : IsBlockMin Q L b z) (hp : P2star Q F u δ L)
    (hfull : ∀ t ∈ Mblk Q F u δ L b, Ablk Q F u δ L b ∪ t ∈ Ublk Q F u δ L b)
    (hold : ∀ a ⊆ Ablk Q F u δ L b, ∀ t ∈ Mblk Q F u δ L b,
      a ∪ t ∈ Oblk Q F u δ L tb b ↔ ¬Rblk Q F u δ L b z ⊆ a ∨ t ∈ Mpblk Q F u δ L tb b)
    (i : ℤ) (hi : i < dim (piece Q (some F) u δ)) :
    Subsingleton (relHomology (Ublk Q F u δ L b) (Oblk Q F u δ L tb b) i) := by
  classical
  let U := Ublk Q F u δ L b
  let O := Oblk Q F u δ L tb b
  let A := Ablk Q F u δ L b
  let R := Rblk Q F u δ L b z
  let M := Mblk Q F u δ L b
  let M' := Mpblk Q F u δ L tb b
  have hU0 : ∅ ∈ U := Finset.mem_filter.mpr ⟨(piece_complex Q F u δ).1, 1,
    (parabolic Q.cs ↑L).one_mem, by intro a ha; simp at ha⟩
  have hU : IsComplex U := ⟨hU0, fun _ hs _ ht => block_down hs ht⟩
  have hO : Down O := by
    intro s hs t ht
    obtain ⟨hu, ho⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨block_down hu ht, before_down Q F u δ L tb b _ ho _ ht⟩
  have hM : IsComplex M := by
    refine ⟨Finset.mem_filter.mpr ⟨hU0, by simp⟩, ?_⟩
    intro s hs t ht
    obtain ⟨hu, hfree⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨block_down hu ht, fun a ha => hfree a (ht ha)⟩
  have hMp : Down M' := by
    intro s hs t ht
    obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hM.2 _ hm _ ht,
      before_down Q F u δ L tb b _ ho _ (Finset.union_subset_union Finset.Subset.rfl ht)⟩
  have hjoin := join_of_full_faces hfull
  by_cases hRA : R = A
  · have hm := hp tb htb b z hz hRA
    have he := full_restriction_faces hRA hjoin hold
    change Subsingleton (homology (U \ O) i)
    rw [show U \ O = (M \ M').image (fun t => A ∪ t) from he]
    apply prefix_vanish A M M' hM hMp (Finset.filter_subset _ _) (fun _ hv => disjoint_parts hv) i
    apply hm.1
    intro h
    change i - (A.card : ℤ) = dim (piece Q (some F) u δ) - (A.card : ℤ) at h
    omega
  · have hsub : R ⊆ A := Finset.filter_subset _ _
    obtain ⟨v, hv, hnv⟩ : ∃ v ∈ A, v ∉ R := by
      by_contra! h
      exact hRA (Finset.Subset.antisymm hsub h)
    have hOU : O ⊆ U := Finset.filter_subset _ _
    have hconeU (s : Finset _) (hs : s ∈ U) : insert v s ∈ U := by
      obtain ⟨a, ha, t, ht, rfl⟩ := (hjoin s).mp hs
      rw [← Finset.insert_union]
      exact (hjoin _).mpr ⟨insert v a, Finset.insert_subset hv ha, t, ht, rfl⟩
    have toggle := partial_restriction_toggle v hv hnv (disjoint_parts hv) hjoin hold
    apply rel_cones_vanish U O hU hO hOU v hconeU _ i
    intro s hs
    by_cases hvs : v ∈ s
    · simpa [Finset.insert_eq_of_mem hvs] using hs
    · by_contra hn
      have hnew : insert v s ∈ U \ O := Finset.mem_sdiff.mpr ⟨hconeU s (hOU hs), hn⟩
      have hf := (toggle _ hnew).2
      have hso : s ∉ O := (Finset.mem_sdiff.mp (by
        simpa [Finset.erase_eq_of_notMem hvs] using hf : s ∈ U \ O)).2
      exact hso hs

theorem above_vanish {V : Type} [LinearOrder V] (X : Finset (Finset V)) (n : ℤ) (h : dim X < n) :
    Subsingleton (homology X n) := by
  classical
  haveI : IsEmpty (faces X n) := ⟨by
    rintro ⟨f, hf⟩
    obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hf
    have hle := Finset.le_sup (f := Finset.card) hf
    unfold dim at h
    omega⟩
  infer_instance

theorem step_of_below {V : Type} [LinearOrder V] {U O K : Finset (Finset V)} (hu : U ⊆ K)
    (h : ∀ i < dim K, Subsingleton (relHomology U O i)) : StepGood U O (dim K) := by
  classical
  let X := U \ O
  have hle : X.sup Finset.card ≤ K.sup Finset.card :=
    Finset.sup_le fun f hf => Finset.le_sup (hu (Finset.mem_sdiff.mp hf).1)
  have hdim : dim X ≤ dim K := by unfold dim; omega
  constructor
  · intro n hn
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact h n hl
    · exact above_vanish X n (hdim.trans_lt hg)
  · change Module.Free ℤ (homology X (dim K))
    rcases lt_or_eq_of_le hdim with hl | he
    · letI := above_vanish X (dim K) hl
      infer_instance
    · rw [← he]
      exact free_top X

theorem good_of_product_attachments (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hp : P2star Q F u δ L)
    (hfull : ∀ b, Ablk Q F u δ L b ≠ ∅ →
      ∀ t ∈ Mblk Q F u δ L b, Ablk Q F u δ L b ∪ t ∈ Ublk Q F u δ L b)
    (hold : ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z →
      Ablk Q F u δ L b ≠ ∅ → NewFace Q F u δ L tb b →
      ∀ a ⊆ Ablk Q F u δ L b, ∀ t ∈ Mblk Q F u δ L b, a ∪ t ∈ Oblk Q F u δ L tb b ↔
        ¬Rblk Q F u δ L b z ⊆ a ∨ t ∈ Mpblk Q F u δ L tb b) :
    GoodG (piece Q (some F) u δ) := by
  classical
  obtain ⟨tb, ht⟩ := blockOrder_exists Q L
  refine ⟨lower_of_steps Q F u δ L tb ht (piece_complex ..) ?_, free_top _⟩
  intro b
  obtain ⟨z, hz⟩ := blockMin_exists Q L b
  by_cases he : Ablk Q F u δ L b = ∅
  · exact coreAt_of_empty hp ht hz he
  by_cases hn : NewFace Q F u δ L tb b
  · exact step_of_below (Finset.filter_subset _ _)
      (block_vanish_of_form Q F u δ L tb ht b z hz hp (hfull b he) (hold tb ht b z hz he hn))
  · exact coreAt_of_no_new hn

section Sheets
variable (Q : CoxFactor)

theorem grp_mul (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a*b) x = grp Q a (grp Q b x) := by simp [grp, Module.End.mul_apply]

@[simp] theorem grp_one (x : Q.B →₀ ℝ) : grp Q 1 x = x := by simp [grp]

@[simp] theorem pLin_id (u : Q.G) (x : Q.B →₀ ℝ) : pLin Q u 1 x = grp Q u x := by
  change grp Q u (Finsupp.mapDomain id x) = grp Q u x
  simp

@[simp] theorem dact_id (x : CPFVtx Q.B) : dact 1 x = x := by
  cases x with
  | mk r p =>
    change CPFVtx.mk (Finsupp.mapDomain id r) (Finsupp.mapDomain id p) = _
    simp

theorem fix_parabolic {L : Finset Q.B} {u : Q.G} (hn : IsNF Q L u 1) {x : Q.B →₀ ℝ}
    (hx : grp Q u x = x) (g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) : grp Q g x = x := by
  have hs := ((hn.2.2 x).mp (by simpa only [pLin_id] using hx)).1
  change g ∈ Subgroup.closure (Q.cs.simple '' (L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact hs i hi
  | one => simp
  | mul a b _ _ ha hb => rw [grp_mul, hb, ha]
  | inv a _ ha =>
    have h := congrArg (grp Q a⁻¹) ha
    simpa [← grp_mul] using h.symm

theorem fx_fix_N (F : F16.Refl) (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi))
    (k : Q.B) (hk : InJ Q F k) (hr : x.root = -simpleRoot k) : Fx Q.chi F x = x := by
  classical
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    change Sx Q.chi x = x
    rw [F44.SLift.slift Q.cs Q.chi x hx, ite_eq_left ⟨k, hk, hr⟩]
    exact congrArg (fun a => CPFVtx.mk a x.pt)
      (by rw [hr, F44.Vert.sphi_white Q.chi hk] : Sphi Q.chi x.root = x.root)
  | SR =>
    change Q.chi.colour k = true at hk
    change SRx Q.chi x = x
    rw [(F44.RLift.rlift Q.cs Q.chi (F44.levels_L1 Q) x hx).2, ite_eq_left ⟨k, hk, hr⟩]
    exact congrArg (fun a => CPFVtx.mk a x.pt)
      (by rw [hr, F44.Vert.srphi_neg_black Q.chi hk] : Sphi Q.chi (Rphi Q.chi x.root) = x.root)

theorem point_of_atom_face {F : F16.Refl} {u : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ piece Q (some F) u 1) {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ σ)
    {x : CPFVtx Q.B} (hx : x ∈ A.val) : x ∈ verts (cpf Q.cs Q.chi) := by
  classical
  have hface := (Finset.mem_filter.mp hσ).2
  have hmem : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hface, hmem⟩,
    (F16.cpf_isComplex Q.cs Q.chi).2 _ hface _ (Finset.singleton_subset_iff.mpr hmem)⟩

theorem on_atom {F : F16.Refl} {u : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ piece Q (some F) u 1) {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ σ)
    {x : CPFVtx Q.B} (hx : x ∈ A.val) : pieceT Q (some F) u 1 x ∈ A.val := by
  classical
  have hmap := (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1) hA
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hmap
  have he := (Finset.mem_filter.mp ha).2.2.1
  change pieceT Q (some F) u 1 x ∈ a
  rw [← he]
  exact Finset.mem_image_of_mem _ hx

theorem shared_N {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    (A : AtomOf (CPFVtx Q.B)) (hA : A ∈ Ablk Q F u 1 L b)
    (x : CPFVtx Q.B) (hx : x ∈ A.val) (g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) :
    x.pt = grp Q (g*b) (xv Q.chi x.root) := by
  classical
  obtain ⟨hs, hN⟩ := Finset.mem_filter.mp hA
  obtain ⟨s, hs, ha⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨hK, a, hpa, hsh⟩ := Finset.mem_filter.mp hs
  obtain ⟨k, hk, hr⟩ := hN.2 x hx
  have hv := point_of_atom_face Q hK ha hx
  have hfx := fx_fix_N Q F x hv k hk hr
  have hT : pieceT Q (some F) u 1 x = act Q.cs u x := by
    simpa [pieceT, FxO, hfx] using (F44.jvtgt Q F).2.1 u x hv
  have hact := on_atom Q hK ha hx
  rw [hT] at hact
  have hpt := hsh A ha x hx
  have hpt' := hsh A ha _ hact
  have hf : grp Q u x.pt = x.pt := hpt'.trans hpt.symm
  have hi := fix_parabolic Q hn hf a⁻¹ ((parabolic Q.cs ↑L).inv_mem hpa)
  have eqb : grp Q b (xv Q.chi x.root) = x.pt := by
    calc
      _ = grp Q a⁻¹ (grp Q (a*b) (xv Q.chi x.root)) := by simp [← grp_mul]
      _ = x.pt := by rw [← hpt, hi]
  rw [grp_mul, eqb, fix_parabolic Q hn hf g hg]

end Sheets
section Labels
variable (Q : CoxFactor)

noncomputable def labels (σ : Finset (AtomOf (CPFVtx Q.B))) : Finset (Q.B →₀ ℝ) :=
  (σ.biUnion AtomOf.val).image CPFVtx.root

theorem mem_labels {σ : Finset (AtomOf (CPFVtx Q.B))} {a : Q.B →₀ ℝ} :
    a ∈ labels Q σ ↔ ∃ A ∈ σ, ∃ x ∈ A.val, x.root = a := by
  classical
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨A, hA, x, hx, rfl⟩
  · rintro ⟨A, hA, x, hx, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨A, hA, hx⟩)

theorem labels_piece {F : F16.Refl} {u : Q.G} {σ} (h : σ ∈ piece Q (some F) u 1) :
    labels Q σ ∈ gammaC Q.chi := by
  classical
  have hm := (Finset.mem_filter.mp h).2
  obtain ⟨⟨f, g⟩, hg, he⟩ := Finset.mem_image.mp hm
  rw [labels, ← he, Finset.image_image]
  simpa [Function.comp_def] using (Finset.mem_product.mp hg).1

theorem union_labels (a b : Finset (AtomOf (CPFVtx Q.B))) :
    labels Q (a ∪ b) = labels Q a ∪ labels Q b := by
  classical
  ext x
  simp only [Finset.mem_union, mem_labels]
  constructor
  · rintro ⟨A, ha | hb, y, hy, rfl⟩
    · exact Or.inl ⟨A, ha, y, hy, rfl⟩
    · exact Or.inr ⟨A, hb, y, hy, rfl⟩
  · rintro (⟨A, ha, y, hy, rfl⟩ | ⟨A, hb, y, hy, rfl⟩)
    · exact ⟨A, Or.inl ha, y, hy, rfl⟩
    · exact ⟨A, Or.inr hb, y, hy, rfl⟩

theorem labels_N {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} {r : Q.B →₀ ℝ}
    (h : r ∈ labels Q (Ablk Q F u 1 L b)) : ∃ k, InJ Q F k ∧ r = -simpleRoot k := by
  classical
  obtain ⟨A, hA, x, hx, rfl⟩ := (mem_labels Q).mp h
  exact (Finset.mem_filter.mp hA).2.2 x hx

theorem labels_N_face {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} :
    labels Q (Ablk Q F u 1 L b) ∈ gammaC Q.chi := by
  apply (F16.CpfApi.mem_gammaC_iff ..).mpr
  constructor
  · intro a ha
    obtain ⟨k, _, rfl⟩ := labels_N Q ha
    exact (F16.mem_aPos Q.cs _).mpr (Or.inr ⟨k, rfl⟩)
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := labels_N Q ha
    obtain ⟨j, _, rfl⟩ := labels_N Q hb
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact ⟨0, i, rfl, F44.JvS.neg_simpleRoot_apply_ne hij⟩

theorem cpf_of_labels_sheet {σ : Finset (AtomOf (CPFVtx Q.B))} {g : Q.G}
    (hl : labels Q σ ∈ gammaC Q.chi) (hsh : InSheet Q g σ) :
    σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
  classical
  letI := Fintype.ofFinite Q.G
  refine Finset.mem_image.mpr ⟨(labels Q σ, g), Finset.mem_product.mpr ⟨hl, Finset.mem_univ _⟩, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨A, hA, y, hy, rfl⟩ := (mem_labels Q).mp ha
    have he := hsh A hA y hy
    obtain ⟨r,p⟩ := y
    change p = grp Q g (xv Q.chi r) at he
    change CPFVtx.mk r (grp Q g (xv Q.chi r)) ∈ σ.biUnion AtomOf.val
    rw [← he]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hy⟩
  · intro hx
    obtain ⟨A, hA, hAx⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_image.mpr ⟨x.root, (mem_labels Q).mpr ⟨A, hA, x, hAx, rfl⟩, ?_⟩
    cases x with
    | mk r p => exact congrArg (CPFVtx.mk r) (hsh A hA _ hAx).symm

theorem full_of_cross_compat {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    (t : Finset (AtomOf (CPFVtx Q.B))) (ht : t ∈ Mblk Q F u 1 L b)
    (hcross : ∀ a ∈ labels Q (Ablk Q F u 1 L b), ∀ r ∈ labels Q t, a ≠ r →
      Compat Q.chi a r ∧ Compat Q.chi r a) : Ablk Q F u 1 L b ∪ t ∈ Ublk Q F u 1 L b := by
  classical
  let A := Ablk Q F u 1 L b
  have hU := (Finset.mem_filter.mp ht).1
  obtain ⟨hK, g, hg, hsh⟩ := Finset.mem_filter.mp hU
  have hs : InSheet Q (g*b) (A ∪ t) := by
    intro a ha x hx
    rcases Finset.mem_union.mp ha with ha | ha
    · exact shared_N Q hn a ha x hx g hg
    · exact hsh a ha x hx
  have hN := (F16.CpfApi.mem_gammaC_iff ..).mp (labels_N_face (Q := Q) (F := F) (u := u) (b := b) (L := L))
  have hB := (F16.CpfApi.mem_gammaC_iff ..).mp (labels_piece Q hK)
  have hLab : labels Q (A ∪ t) ∈ gammaC Q.chi := by
    rw [union_labels]
    apply (F16.CpfApi.mem_gammaC_iff ..).mpr
    refine ⟨Finset.union_subset hN.1 hB.1, ?_⟩
    intro a ha r hr hne
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hr with hr | hr
    · exact hN.2 a ha r hr hne
    · exact (hcross a ha r hr hne).1
    · exact (hcross r hr a ha hne.symm).2
    · exact hB.2 a ha r hr hne
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
    cpf_of_labels_sheet Q hLab hs⟩, g, hg, hs⟩
  intro a ha
  rcases Finset.mem_union.mp ha with hn | ht
  · obtain ⟨f, hf, ha⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hn).1
    exact (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1) ha
  · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1) ht

theorem singleton_of_N_label {Q : CoxFactor} {F : F16.Refl} {u g : Q.G}
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u 1) (hs : InSheet Q g σ)
    {A : AtomOf (CPFVtx Q.B)} (ha : A ∈ σ) {x : CPFVtx Q.B} (hx : x ∈ A.val)
    {k : Q.B} (hk : InJ Q F k) (hr : x.root = -simpleRoot k) : {x} = A.val := by
  classical
  have hv := point_of_atom_face Q hσ ha hx
  have hef := fx_fix_N Q F x hv k hk hr
  have hT : pieceT Q (some F) u 1 x = act Q.cs u x := by
    simpa [pieceT, FxO, hef] using (F44.jvtgt Q F).2.1 u x hv
  have hmem := on_atom Q hσ ha hx
  rw [hT] at hmem
  have hp := (hs A ha (act Q.cs u x) hmem).trans (hs A ha x hx).symm
  have hfixed : pieceT Q (some F) u 1 x = x := by
    rw [hT]
    cases x
    exact congrArg (CPFVtx.mk _) hp
  have hatom := (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1) ha
  obtain ⟨a, hAtom, rfl⟩ := Finset.mem_map.mp hatom
  exact (Finset.mem_filter.mp hAtom).2.2.2 {x} (Finset.mem_filter.mp hv).2
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _) (by simp [hfixed])

theorem root_of_Nfree {Q : CoxFactor} {F : F16.Refl} {u b : Q.G} {L : Finset Q.B}
    {t : Finset (AtomOf (CPFVtx Q.B))} (ht : t ∈ Mblk Q F u 1 L b)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ t) {x : CPFVtx Q.B} (hx : x ∈ A.val)
    {k : Q.B} (hk : InJ Q F k) : x.root ≠ -simpleRoot k := by
  classical
  intro hr
  obtain ⟨hu, hfree⟩ := Finset.mem_filter.mp ht
  obtain ⟨hK, g, _, hs⟩ := Finset.mem_filter.mp hu
  have he := singleton_of_N_label hK hs hA hx hk hr
  apply hfree A hA
  refine ⟨⟨x, hx⟩, ?_⟩
  intro y hy
  rw [← he] at hy
  simpa only [Finset.mem_singleton.mp hy] using (show ∃ j, InJ Q F j ∧ x.root = -simpleRoot j from ⟨k, hk, hr⟩)

end Labels

section Compatibility

variable (Q : CoxFactor)

noncomputable def qAct (F : F16.Refl) : Q.G :=
  match F with
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod false * Q.chi.prod true * Q.chi.prod false

theorem qAct_sq (F : F16.Refl) : qAct Q F * qAct Q F = 1 := by
  cases F with
  | S => exact F44.Bridge.prod_mul_self Q.cs Q.chi false
  | SR => exact F44.JvSR.cwcbcw_mul_self Q.cs Q.chi

theorem sphi_nonN {a : Q.B →₀ ℝ}
    (h : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) :
    xv Q.chi (Sphi Q.chi a) = -grp Q (Q.chi.prod false) (xv Q.chi a) := by
  by_cases hb : ∃ i, Q.chi.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
  · obtain ⟨i, hi, ha⟩ := hb
    have hz : ∀ j, Q.chi.colour j = false → a j = 0 := by
      intro j hj
      have hji : j ≠ i := fun hh => Bool.false_ne_true (hj.symm.trans (hh ▸ hi))
      rcases ha with rfl | rfl
      · exact F44.JvS.simpleRoot_apply_ne hji
      · exact F44.JvS.neg_simpleRoot_apply_ne hji
    have hs : Sphi Q.chi a = -a := by
      rcases ha with rfl | rfl
      · exact F44.Vert.sphi_black_pos Q.chi hi
      · rw [F44.Vert.sphi_black_neg Q.chi hi, neg_neg]
    rw [hs, F44.Orth.xv_neg]
    exact congrArg Neg.neg (F44.Orth.cw_fix Q.cs Q.chi a hz).symm
  · rw [F44.Vert.sphi_other Q.chi h hb]
    exact (F44.Bridge.x_comm Q.cs Q.chi a).1

theorem fx_nonN (F : F16.Refl) {x : CPFVtx Q.B} (hv : x ∈ verts (cpf Q.cs Q.chi))
    (h : ¬ ∃ i, InJ Q F i ∧ x.root = -simpleRoot i) :
    (Fx Q.chi F x).pt = -x.pt ∧
      xv Q.chi (Fx Q.chi F x).root = -grp Q (qAct Q F) (xv Q.chi x.root) := by
  cases F with
  | S =>
    change ¬ ∃ i, Q.chi.colour i = false ∧ x.root = -simpleRoot i at h
    change (Sx Q.chi x).pt = _ ∧ xv Q.chi (Sx Q.chi x).root = _
    rw [F44.SLift.slift Q.cs Q.chi x hv, ite_eq_right h]
    exact ⟨rfl, sphi_nonN Q h⟩
  | SR =>
    change ¬ ∃ i, Q.chi.colour i = true ∧ x.root = -simpleRoot i at h
    change (SRx Q.chi x).pt = _ ∧ xv Q.chi (SRx Q.chi x).root = _
    rw [(F44.RLift.rlift Q.cs Q.chi (F44.levels_L1 Q) x hv).2, ite_eq_right h]
    refine ⟨rfl, ?_⟩
    change xv Q.chi (Sphi Q.chi (Rphi Q.chi x.root)) = _
    rw [F44.Vert.srphi_other Q.cs Q.chi ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hv).1 h]
    exact (F44.Bridge.x_comm Q.cs Q.chi x.root).2

theorem coefficient_eq_zero (F : F16.Refl) (k : Q.B) (hk : InJ Q F k) (r : Q.B →₀ ℝ)
    (h : F16.CoxeterMatrix.geometricForm Q.M
        (grp Q (qAct Q F) (xv Q.chi (-simpleRoot k))) (xv Q.chi r) =
      F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi (-simpleRoot k)) (xv Q.chi r)) : r k = 0 := by
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    unfold qAct grp at h
    rw [F44.Orth.cw_xv_neg_white Q.cs Q.chi hk, map_add, LinearMap.add_apply,
      (F44.Orth.orth Q.cs Q.chi r).1 k hk] at h
    linarith
  | SR =>
    change Q.chi.colour k = true at hk
    unfold qAct grp at h
    rw [F44.Orth.cwcbcw_xv_neg_black Q.cs Q.chi hk, map_add, LinearMap.add_apply,
      (F44.Orth.orth Q.cs Q.chi r).2 k hk] at h
    linarith

theorem same_pairing (g u q : Q.G) (hq : q*q = 1) (v x : Q.B →₀ ℝ)
    (hfix : grp Q u (grp Q g v) = grp Q g v)
    (hx : grp Q u (grp Q g x) = grp Q g (grp Q q x)) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q q v) x =
      F16.CoxeterMatrix.geometricForm Q.M v x := by
  let P := F16.CoxeterMatrix.geometricForm Q.M
  have hi (a : Q.G) (p t : Q.B →₀ ℝ) : P (grp Q a p) (grp Q a t) = P p t :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs a p t
  calc
    P (grp Q q v) x = P v (grp Q q x) := F44.Orth.form_selfAdj Q.cs hq v x
    _ = P (grp Q g v) (grp Q g (grp Q q x)) := (hi g _ _).symm
    _ = P (grp Q u (grp Q g v)) (grp Q u (grp Q g x)) := by rw [hfix, hx]
    _ = P (grp Q g v) (grp Q g x) := hi u _ _
    _ = P v x := hi g _ _

theorem cross_zero {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ Ablk Q F u 1 L b) {v : CPFVtx Q.B}
    (hv : v ∈ A.val) {k : Q.B} (hk : InJ Q F k) (hvk : v.root = -simpleRoot k)
    {t : Finset (AtomOf (CPFVtx Q.B))} (ht : t ∈ Mblk Q F u 1 L b)
    {D : AtomOf (CPFVtx Q.B)} (hD : D ∈ t) {x : CPFVtx Q.B} (hx : x ∈ D.val) :
    x.root k = 0 := by
  classical
  obtain ⟨htK, g, hg, hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
  have hxV := point_of_atom_face Q htK hD hx
  have hN : ¬ ∃ i, InJ Q F i ∧ x.root = -simpleRoot i := by
    rintro ⟨i, hi, hr⟩
    exact root_of_Nfree ht hD hx hi hr
  obtain ⟨hpt, hroot⟩ := fx_nonN Q F hxV hN
  have hComm : pieceT Q (some F) u 1 x = act Q.cs u (Fx Q.chi F x) := by
    simpa [pieceT, FxO] using (F44.jvtgt Q F).2.1 u x hxV
  have ho := on_atom Q htK hD hx
  rw [hComm] at ho
  have he := hs D hD _ ho
  change grp Q u (Fx Q.chi F x).pt = grp Q (g*b) (xv Q.chi (Fx Q.chi F x).root) at he
  rw [hpt, hroot, map_neg, map_neg, neg_inj] at he
  have hu : grp Q u (grp Q (g*b) (xv Q.chi x.root)) = grp Q (g*b) (grp Q (qAct Q F) (xv Q.chi x.root)) := by
    rw [← hs D hD x hx]
    exact he
  have hvfix : grp Q u (grp Q (g*b) (xv Q.chi (-simpleRoot k))) =
      grp Q (g*b) (xv Q.chi (-simpleRoot k)) := by
    rw [← hvk, ← grp_mul, ← mul_assoc]
    exact (shared_N Q hn A hA v hv (u*g) ((parabolic Q.cs ↑L).mul_mem hn.2.1 hg)).symm.trans
      (shared_N Q hn A hA v hv g hg)
  exact coefficient_eq_zero Q F k hk x.root
    (same_pairing Q (g*b) u _ (qAct_sq Q F) _ _ hvfix hu)

theorem full_faces {F : F16.Refl} {u b : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    (t : Finset (AtomOf (CPFVtx Q.B))) (ht : t ∈ Mblk Q F u 1 L b) :
    Ablk Q F u 1 L b ∪ t ∈ Ublk Q F u 1 L b := by
  classical
  apply full_of_cross_compat Q hn t ht
  intro a ha r hr hne
  obtain ⟨A, hA, v, hv, rfl⟩ := (mem_labels Q).mp ha
  obtain ⟨k, hk, hvr⟩ := (Finset.mem_filter.mp hA).2.2 v hv
  obtain ⟨D, hD, x, hx, rfl⟩ := (mem_labels Q).mp hr
  have hc : Compat Q.chi v.root x.root := by
    exact ⟨0, k, hvr, cross_zero Q hn hA hv hk hvr ht hD hx⟩
  have hva : v.root ∈ aPos Q.cs := (F44.Bridge.mem_aPos Q.cs _).mpr (Or.inr ⟨k, hvr⟩)
  obtain ⟨hK, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
  have hxa := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp (point_of_atom_face Q hK hD hx)).1
  exact ⟨hc, (F44.Bridge.compat_symm Q.cs Q.irr Q.chi hva hxa hne).mp hc⟩

end Compatibility

theorem old_iff_stabilizing_sheet {Q : CoxFactor} {F : F16.Refl} {u b : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {tb : Q.G → ℕ} (ht : IsBlockOrder Q L tb)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Ublk Q F u δ L b) :
    σ ∈ Oblk Q F u δ L tb b ↔ ∃ t : Q.G, tb (b*t) < tb b ∧
      ∀ A ∈ σ, ∀ x ∈ A.val, grp Q t (xv Q.chi x.root) = xv Q.chi x.root := by
  classical
  obtain ⟨hσ, a, ha, hsheet⟩ := Finset.mem_filter.mp hs
  constructor
  · intro ho
    obtain ⟨_, b', hlt, c, hc, hcsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ho).2
    let t := (a*b)⁻¹ * (c*b')
    have he : (b*t)*b'⁻¹ = a⁻¹*c := by dsimp [t]; group
    have ht' : tb b' = tb (b*t) := (ht.1 _ _).mpr (he ▸
      (parabolic Q.cs ↑L).mul_mem ((parabolic Q.cs ↑L).inv_mem ha) hc)
    refine ⟨t, ht' ▸ hlt, ?_⟩
    intro A hA x hx
    have heq := (hcsh A hA x hx).symm.trans (hsheet A hA x hx)
    change grp Q ((a*b)⁻¹*(c*b')) _ = _
    rw [grp_mul, heq, ← grp_mul, inv_mul_cancel, grp_one]
  · rintro ⟨t, hlt, hfix⟩
    have hsheet' : InSheet Q (a*(b*t)) σ := by
      intro A hA x hx
      rw [← mul_assoc, grp_mul Q (a*b) t, hfix A hA x hx]
      exact hsheet A hA x hx
    exact Finset.mem_filter.mpr ⟨hs, Finset.mem_filter.mpr ⟨hσ, b*t, hlt, a, ha, hsheet'⟩⟩

theorem old_of_shorter_sheet {Q : CoxFactor} {F : F16.Refl} {u b z : Q.G} {δ : Equiv.Perm Q.B}
    {L : Finset Q.B} {tb : Q.G → ℕ} (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Ublk Q F u δ L b) (t : Q.G)
    (hlen : Q.cs.length (z*t) < Q.cs.length z)
    (hfix : ∀ A ∈ σ, ∀ x ∈ A.val, grp Q (cw Q * t * (cw Q)⁻¹) (xv Q.chi x.root) = xv Q.chi x.root) :
    σ ∈ Oblk Q F u δ L tb b := by
  classical
  obtain ⟨⟨g, hg, hzg⟩, hmin⟩ := hz
  let t' := cw Q*t*(cw Q)⁻¹
  have hk : kap Q L (b*t') ≤ Q.cs.length (z*t) := by
    apply Nat.sInf_le
    refine ⟨g, hg, ?_⟩
    congr 1
    dsimp [t']
    rw [hzg]
    group
  exact (old_iff_stabilizing_sheet ht hs).mpr ⟨t', ht.2 _ _ (hk.trans_lt (hlen.trans_eq hmin)), hfix⟩

theorem frame_simple_fixes {Q : CoxFactor} {k : Q.B} (r : Q.B →₀ ℝ) (hr : r k = 0) :
    grp Q (cw Q * Q.cs.simple k * (cw Q)⁻¹) (xv Q.chi r) = xv Q.chi r := by
  cases hk : Q.chi.colour k with
  | true =>
    have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self Q.cs Q.chi false)
    rw [hc]
    exact F44.Orth.conj_fix_black Q.cs Q.chi r hk hr
  | false =>
    let p := xv Q.chi (-simpleRoot k)
    have h : grp Q (cw Q) p = p + simpleRoot k := F44.Orth.cw_xv_neg_white Q.cs Q.chi hk
    have hd : grp Q (cw Q) (grp Q (cw Q) p) = p := by
      rw [← grp_mul, show cw Q * cw Q = 1 from F44.Bridge.prod_mul_self Q.cs Q.chi false, grp_one]
    have h' := congrArg (grp Q (cw Q)) h
    rw [hd, map_add, h] at h'
    have hs : grp Q (cw Q) (simpleRoot k) = -simpleRoot k := by
      calc
        _ = (p + simpleRoot k + grp Q (cw Q) (simpleRoot k)) - p - simpleRoot k := by abel
        _ = _ := by rw [← h']; abel
    unfold grp
    rw [F16.Glue.geometricRepresentation_conj_apply]
    change _ - (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) (simpleRoot k)) _) •
      grp Q (cw Q) (simpleRoot k) = _
    rw [hs, map_neg, LinearMap.neg_apply, (F44.Orth.orth Q.cs Q.chi r).1 k hk, hr]
    simp

theorem missing_descent_old {Q : CoxFactor} {F : F16.Refl} {u b z : Q.G}
    {L : Finset Q.B} {tb : Q.G → ℕ} (hn : IsNF Q L u 1) (htb : IsBlockOrder Q L tb)
    (hz : IsBlockMin Q L b z) {a t : Finset (AtomOf (CPFVtx Q.B))}
    (ha : a ⊆ Ablk Q F u 1 L b) (ht : t ∈ Mblk Q F u 1 L b) (hR : ¬Rblk Q F u 1 L b z ⊆ a) :
    a ∪ t ∈ Oblk Q F u 1 L tb b := by
  classical
  obtain ⟨A, hA, hna⟩ := Finset.not_subset.mp hR
  obtain ⟨hA, k, ⟨v, hv, hvr⟩, hk⟩ := Finset.mem_filter.mp hA
  obtain ⟨j, hj, hjr⟩ := (Finset.mem_filter.mp hA).2.2 v hv
  have he : simpleRoot k = simpleRoot j := neg_injective (hvr.symm.trans hjr)
  have hjk : k = j := F44.Vert.simpleRoot_injective he
  subst j
  have hf := full_faces Q hn t ht
  have hu := block_down hf (Finset.union_subset_union ha Finset.Subset.rfl)
  obtain ⟨hK, g, _, hs⟩ := Finset.mem_filter.mp hf
  have hA' := Finset.mem_union_left t hA
  have hAs := singleton_of_N_label hK hs hA' hv hj hvr
  apply old_of_shorter_sheet htb hz hu (Q.cs.simple k) hk
  intro D hD x hx
  apply frame_simple_fixes
  rcases Finset.mem_union.mp hD with hd | hd
  · obtain ⟨l, hl, hxl⟩ := (Finset.mem_filter.mp (ha hd)).2.2 x hx
    have hkl : k ≠ l := by
      rintro rfl
      have hD' := Finset.mem_union_left t (ha hd)
      have hDs := singleton_of_N_label hK hs hD' hx hl hxl
      have heq := F16.cpf_root_injOn Q.cs Q.chi _ (Finset.mem_filter.mp hK).2 _ (Finset.mem_biUnion.mpr ⟨_, hD', hx⟩)
        _ (Finset.mem_biUnion.mpr ⟨_, hA', hv⟩) (hxl.trans hvr.symm)
      have hval : D.val = A.val := hDs.symm.trans ((congrArg (fun y : CPFVtx Q.B => ({y} : Finset _)) heq).trans hAs)
      have hDA : D = A := by cases D; cases A; congr
      exact hna (hDA ▸ hd)
    rw [hxl]
    exact F44.JvS.neg_simpleRoot_apply_ne hkl
  · exact cross_zero Q hn hA hv hj hvr ht hd hx

theorem frame_weight {Q : CoxFactor} (F : F16.Refl) {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {k : Q.B} (hk : InJ Q F k) :
    ∃ c : ℝ, c ≠ 0 ∧ xv Q.chi (-simpleRoot k) = c • grp Q (cw Q) (ω k) := by
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    exact ⟨1/2, by norm_num, by
      change xv Q.chi (-simpleRoot k) = (1 / 2 : ℝ) •
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω k)
      rw [F44.Orth.prod_weight_eq Q.cs Q.chi hω hk]
      exact F49.OptStab.xv_white Q.cs Q.chi ω hω k hk⟩
  | SR =>
    change Q.chi.colour k = true at hk
    refine ⟨-(1/2), by norm_num, ?_⟩
    change xv Q.chi (-simpleRoot k) = (-(1 / 2) : ℝ) •
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω k)
    rw [F44.Orth.prod_weight_ne Q.cs Q.chi hω (by rw [hk]; decide : Q.chi.colour k ≠ false)]
    exact F49.OptStab.xv_black Q.cs Q.chi ω hω k hk

section Flats
variable (Q : CoxFactor)

def CAgreement (f : Finset (Q.B →₀ ℝ)) : Prop :=
  ∃ w : Q.G, (∀ a ∈ f, grp Q w (xv Q.chi a) = grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) ∧
    ∀ y, (∀ a ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) a y = 0) → grp Q w y = y

theorem root_agree (a : Q.B →₀ ℝ) (ha : a ∈ roots Q.cs) :
    grp Q (rootRefl Q.cs a) (xv Q.chi a) = grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) := by
  have hh := F44.Bridge.xv_sub Q.cs Q.chi a
  change xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a at hh
  change F16.CoxeterSystem.geometricRepresentation Q.cs (rootRefl Q.cs a) _ = _
  rw [F44.Vert.rootRefl_apply Q.cs ha, F44.Orth.form_xv_self]
  obtain ⟨w, i, hi⟩ := ha
  have hu : (F16.CoxeterMatrix.geometricForm Q.M) a a = 1 := hi ▸ F16.Glue.geometricForm_root_self Q.cs w i
  rw [hu]
  norm_num
  calc
    _ = xv Q.chi a - (xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) :=
      congrArg (fun v => xv Q.chi a - v) hh.symm
    _ = _ := by abel

theorem extend_agreement (f : Finset (Q.B →₀ ℝ)) (a : Q.B →₀ ℝ) (ha : a ∈ roots Q.cs)
    (h : CAgreement Q f)
    (he : (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) r (xv Q.chi a) = 0) ∧ (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) a (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r)) = 0) ∨
      (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) r (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) = 0) ∧ (∀ r ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) a (xv Q.chi r) = 0)) :
    CAgreement Q (insert a f) := by
  classical
  obtain ⟨w, hw, hfix⟩ := h
  let s := rootRefl Q.cs a
  have hr {y : Q.B →₀ ℝ} (hp : (F16.CoxeterMatrix.geometricForm Q.M) a y = 0) : grp Q s y = y := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (rootRefl Q.cs a) _ = _
    rw [F44.Vert.rootRefl_apply Q.cs ha, hp]
    simp
  rcases he with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · refine ⟨s*w, ?_, ?_⟩
    · intro r h
      rw [grp_mul]
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [hfix _ hleft]
        exact root_agree Q _ ha
      · rw [hw _ h, hr (hright _ h)]
    · intro y h
      rw [grp_mul, hfix _ (fun r hr => h _ (Finset.mem_insert_of_mem hr)), hr (h _ (Finset.mem_insert_self ..))]
  · refine ⟨w*s, ?_, ?_⟩
    · intro r h
      rw [grp_mul]
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [show grp Q s (xv Q.chi r) = _ from root_agree Q _ ha, hfix _ hleft]
      · rw [hr (hright _ h), hw _ h]
    · intro y h
      rw [grp_mul, hr (h _ (Finset.mem_insert_self ..)), hfix _ (fun r hr => h _ (Finset.mem_insert_of_mem hr))]

theorem pairing_mul (g : Q.G) (a b : Q.B →₀ ℝ) : (F16.CoxeterMatrix.geometricForm Q.M) (grp Q g a) (grp Q g b) = (F16.CoxeterMatrix.geometricForm Q.M) a b :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g a b

theorem coeff_cx_black (k : Q.B) (hk : Q.chi.colour k = true) (r : Q.B →₀ ℝ) :
    (F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot k) (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r)) = -r k / 2 := by
  have hc : grp Q (Q.chi.prod true) (simpleRoot k) = -simpleRoot k := by
    rw [grp, F44.Bridge.prod_apply, F49.OptStab.sum_single Q.chi true _ k 1, ite_eq_left hk]
    · module
    · intro i hi
      split_ifs with he
      · subst i
        exact F16.Glue.geometricForm_simpleRoot_self k
      · exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi he (hi.trans hk.symm)
  have hsa (b : Bool) (v w : Q.B →₀ ℝ) :
      F16.CoxeterMatrix.geometricForm Q.M v (grp Q (Q.chi.prod b) w) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.chi.prod b) v) w :=
    (F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi b) v w).symm
  rw [grp_mul, hsa, hc, map_neg, LinearMap.neg_apply, hsa]
  have h := (F44.Orth.orth Q.cs Q.chi r).2 k hk
  change F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.chi.prod false) (simpleRoot k)) (xv Q.chi r) = r k / 2 at h
  rw [h]
  ring

theorem extend_negative (f : Finset (Q.B →₀ ℝ)) (i : Q.B) (hf : f ∈ gammaC Q.chi)
    (hi : -simpleRoot i ∈ f) (ht : CAgreement Q (f.erase (-simpleRoot i))) : CAgreement Q f := by
  classical
  let a : Q.B →₀ ℝ := -simpleRoot i
  let E := f.erase a
  have ha := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  have hz (r : Q.B →₀ ℝ) (hr : r ∈ E) : r i = 0 := by
    have he := Finset.mem_erase.mp hr
    exact (F49.C1Api.compat_neg_simple Q.cs Q.chi i r (ha.1 he.2)).mp
      (ha.2 a hi r he.2 he.1.symm)
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have he : insert a E = f := Finset.insert_erase hi
  rw [← he]
  apply extend_agreement Q E a (F44.Vert.mem_roots_of_mem_aPos Q.cs (ha.1 hi)) ht
  cases hc : Q.chi.colour i with
  | false =>
    right
    have hcx : grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = (1/2 : ℝ) • ω i := by
      have hw := F44.Bridge.xv_sub Q.cs Q.chi a
      change xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = -simpleRoot i at hw
      calc
        _ = xv Q.chi a - (xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) := by abel
        _ = _ := by rw [hw, show xv Q.chi a = _ from F49.OptStab.xv_white Q.cs Q.chi ω hω i hc]; module
    constructor
    · intro r hr
      rw [hcx, map_smul, smul_eq_mul, F44.Orth.form_weight hω, hz r hr, mul_zero]
    · intro r hr
      dsimp only [a]
      rw [map_neg, LinearMap.neg_apply, (F44.Orth.orth Q.cs Q.chi r).1 i hc, hz r hr]
      norm_num
  | true =>
    left
    constructor
    · intro r hr
      rw [show xv Q.chi a = _ from F49.OptStab.xv_black Q.cs Q.chi ω hω i hc, map_smul, smul_eq_mul,
        F44.Orth.form_weight hω, hz r hr, mul_zero]
    · intro r hr
      dsimp only [a]
      rw [map_neg, LinearMap.neg_apply, coeff_cx_black Q i hc, hz r hr]
      norm_num

theorem cx_white {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, (F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {i : Q.B} (hi : Q.chi.colour i = false) :
    grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi (simpleRoot i)) = (-(1/2) : ℝ) • ω i := by
  have h := F44.Bridge.xv_sub Q.cs Q.chi (simpleRoot i)
  change xv Q.chi (simpleRoot i) - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi (simpleRoot i)) = simpleRoot i at h
  have hx := F44.Orth.xv_neg Q.cs Q.chi (simpleRoot i)
  rw [F49.OptStab.xv_white Q.cs Q.chi ω hω i hi] at hx
  linear_combination (norm := module) -h + hx

theorem xv_cox_grp (r : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) r) =
      grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r) := F44.Orth.xv_cox Q.cs Q.chi r

theorem extend_white_pos (f : Finset (Q.B →₀ ℝ)) (i : Q.B) (hc : Q.chi.colour i = false)
    (hf : f ∈ gammaC Q.chi) (hi : simpleRoot i ∈ f) (hn : ∀ j, -simpleRoot j ∉ f)
    (ht : CAgreement Q (f.erase (simpleRoot i))) : CAgreement Q f := by
  classical
  let a : Q.B →₀ ℝ := simpleRoot i
  let E := f.erase a
  have hs := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hz (r : Q.B →₀ ℝ) (hr : r ∈ E) : (grp Q (Q.chi.prod true * Q.chi.prod false) r) i = 0 := by
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    by_cases hw : ∃ j, Q.chi.colour j = false ∧ r = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hw
      have hij : i ≠ j := fun he => hne (by rw [← he])
      have hh := (F44.Orth.orth Q.cs Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) (simpleRoot j))).1 i hc
      rw [xv_cox_grp Q, cx_white Q hω hj, map_smul, smul_eq_mul, hω, ite_eq_right hij, mul_zero] at hh
      linarith
    · have hb : ¬ ∃ j, Q.chi.colour j = true ∧ r = -simpleRoot j := by
        rintro ⟨j, _, rfl⟩
        exact hn j hr
      have he := F49.C1Api.rphi_eq_c Q.chi r hw hb
      have hr' := (F44.Bridge.rphi_bijOn Q.cs Q.chi).1 (hs.1 hr)
      have hcompat := (F44.Bridge.compat_rphi Q.cs Q.irr Q.chi (hs.1 hi) (hs.1 hr) hne.symm).mpr
        (hs.2 _ hi _ hr hne.symm)
      rw [F44.Vert.rphi_white Q.chi hc] at hcompat
      exact he ▸ (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ hr').mp hcompat
  have he : insert a E = f := Finset.insert_erase hi
  rw [← he]
  apply extend_agreement Q E a (F16.Glue.simpleRoot_mem_roots Q.cs i) ht
  left
  constructor
  · intro r hr
    rw [← pairing_mul Q (Q.chi.prod true * Q.chi.prod false), cx_white Q hω hc, map_smul, smul_eq_mul, F44.Orth.form_weight hω, hz r hr, mul_zero]
  · intro r hr
    change (F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot i) _ = _
    rw [← xv_cox_grp Q r, (F44.Orth.orth Q.cs Q.chi _).1 i hc, hz r hr]
    norm_num

theorem rotate_back_agreement (f : Finset (Q.B →₀ ℝ))
    (hreg : ∀ a ∈ f, Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a)
    (h : CAgreement Q (f.image (Rphi Q.chi))) : CAgreement Q f := by
  classical
  obtain ⟨w, hw, hy⟩ := h
  refine ⟨(Q.chi.prod true * Q.chi.prod false)⁻¹*w*(Q.chi.prod true * Q.chi.prod false), ?_, ?_⟩
  · intro a ha
    have hh := hw _ (Finset.mem_image_of_mem _ ha)
    rw [hreg a ha, xv_cox_grp Q] at hh
    rw [grp_mul, grp_mul, hh, ← grp_mul, inv_mul_cancel, grp_one]
  · intro y hperp
    have hh : grp Q w (grp Q (Q.chi.prod true * Q.chi.prod false) y) = grp Q (Q.chi.prod true * Q.chi.prod false) y := by
      apply hy
      intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      rw [hreg a ha, pairing_mul, hperp a ha]
    rw [grp_mul, grp_mul, hh, ← grp_mul, inv_mul_cancel, grp_one]

theorem rotated_face (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi) : f.image (Rphi Q.chi) ∈ gammaC Q.chi := by
  classical
  obtain ⟨ha, hh⟩ := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  apply (F44.Bridge.mem_gammaC_iff ..).mpr
  constructor
  · intro r hr
    obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp hr
    exact (F44.Bridge.rphi_bijOn Q.cs Q.chi).1 (ha h)
  · intro r hr s hs hne
    obtain ⟨a, h1, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b, h2, rfl⟩ := Finset.mem_image.mp hs
    have hab : a ≠ b := fun e => hne (congrArg _ e)
    exact (F44.Bridge.compat_rphi Q.cs Q.irr Q.chi (ha h1) (ha h2) hab).mpr (hh _ h1 _ h2 hab)

theorem agreement_on_face : ∀ f ∈ gammaC Q.chi, CAgreement Q f := by
  classical
  intro f hf
  generalize hd : f.card = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases hem : f = ∅
    · subst f
      exact ⟨1, by simp, by simp⟩
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    obtain ⟨m, i, hit⟩ := (F49.rot_neg Q.cs Q.chi).1 a (((F44.Bridge.mem_gammaC_iff ..).mp hf).1 ha)
    have small (g : Finset (Q.B →₀ ℝ)) (hg : g.card < f.card) (hgf : g ∈ gammaC Q.chi) : CAgreement Q g := by
      exact ih g.card (hg.trans_eq hd) g hgf rfl
    suffices aux : ∀ n (g : Finset (Q.B →₀ ℝ)), g.card ≤ f.card → g ∈ gammaC Q.chi →
        ∀ r ∈ g, (Rphi Q.chi)^[n] r = -simpleRoot i → CAgreement Q g by
      exact aux m f le_rfl hf a ha hit
    intro n
    induction n with
    | zero =>
      intro g hg hgf r hr hri
      change r = -simpleRoot i at hri
      subst r
      apply extend_negative Q g i hgf hr
      exact small _ ((Finset.card_erase_lt_of_mem hr).trans_le hg)
        ((F16.gammaC_isComplex Q.cs Q.chi).2 _ hgf _ (Finset.erase_subset _ _))
    | succ n ih' =>
      intro g hg hgf r hr hn
      by_cases hneg : ∃ j, -simpleRoot j ∈ g
      · obtain ⟨j, hj⟩ := hneg
        apply extend_negative Q g j hgf hj
        exact small _ ((Finset.card_erase_lt_of_mem hj).trans_le hg)
          ((F16.gammaC_isComplex Q.cs Q.chi).2 _ hgf _ (Finset.erase_subset _ _))
      by_cases hpos : ∃ j, Q.chi.colour j = false ∧ simpleRoot j ∈ g
      · obtain ⟨j, hc, hj⟩ := hpos
        apply extend_white_pos Q g j hc hgf hj (fun j hj => hneg ⟨j,hj⟩)
        exact small _ ((Finset.card_erase_lt_of_mem hj).trans_le hg)
          ((F16.gammaC_isComplex Q.cs Q.chi).2 _ hgf _ (Finset.erase_subset _ _))
      apply rotate_back_agreement Q g
      · intro a ha
        exact F49.C1Api.rphi_eq_c Q.chi a
          (by rintro ⟨j,h,rfl⟩; exact hpos ⟨j,h,ha⟩) (by rintro ⟨j,_,rfl⟩; exact hneg ⟨j,ha⟩)
      · apply ih' _ (Finset.card_image_le.trans hg) (rotated_face Q g hgf) _ (Finset.mem_image_of_mem _ hr)
        simpa only [Function.iterate_succ_apply] using hn

theorem annihilates_fixed {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    (y p : Q.B →₀ ℝ)
    (hy : ∀ g : Q.G, (∀ a ∈ f, grp Q g (xv Q.chi a) = xv Q.chi a) → grp Q g y = y)
    (hp : ∀ a ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) p (xv Q.chi a) = 0) :
    (F16.CoxeterMatrix.geometricForm Q.M) p y = 0 := by
  let cox := Q.chi.prod true * Q.chi.prod false
  let P := F16.CoxeterMatrix.geometricForm Q.M
  let v := -grp Q cox (xv Q.chi p)
  have hx (a : Q.B →₀ ℝ) : xv Q.chi a - grp Q cox (xv Q.chi a) = a := F44.Bridge.xv_sub Q.cs Q.chi a
  have adj (x : Q.B →₀ ℝ) : P p x = P v x - P v (grp Q cox x) := by
    have h₁ := congrArg (fun r => P r x) (hx p)
    change P (xv Q.chi p - grp Q cox (xv Q.chi p)) x = P p x at h₁
    rw [map_sub, LinearMap.sub_apply] at h₁
    dsimp only [v]
    rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, pairing_mul]
    linarith
  obtain ⟨w, hw, horth⟩ := agreement_on_face Q f hf
  have hv : grp Q w v = v := by
    apply horth
    intro a ha
    have h₁ := adj (xv Q.chi a)
    rw [hp _ ha] at h₁
    rw [F16.Glue.geometricForm_comm, ← hx a, map_sub]
    exact h₁.symm
  have hag (a : Q.B →₀ ℝ) (ha : a ∈ f) : grp Q (cox⁻¹*w) (xv Q.chi a) = xv Q.chi a := by
    rw [grp_mul, hw _ ha, ← grp_mul, show cox⁻¹ * (Q.chi.prod true * Q.chi.prod false) = 1 from inv_mul_cancel _, grp_one]
  have he := congrArg (grp Q cox) (hy _ hag)
  rw [← grp_mul, mul_inv_cancel_left] at he
  have he' := pairing_mul Q w v y
  rw [hv, he] at he'
  rw [adj]
  exact sub_eq_zero.mpr he'.symm

theorem annihilates_frame {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (y p : Q.B →₀ ℝ)
    (hy : ∀ g : Q.G, (∀ a ∈ f, grp Q g (lam Q a) = lam Q a) → grp Q g y = y)
    (hp : ∀ a ∈ f, (F16.CoxeterMatrix.geometricForm Q.M) p (lam Q a) = 0) :
    (F16.CoxeterMatrix.geometricForm Q.M) p y = 0 := by
  let d := cw Q
  have self : d*d=1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hd (x : Q.B →₀ ℝ) : grp Q d (grp Q d x) = x := by rw [← grp_mul, self, grp_one]
  rw [← pairing_mul Q d p y]
  apply annihilates_fixed Q hf _ _
  · intro w hw
    have H := hy (d*w*d) (by
      intro a ha
      change grp Q (d*w*d) (grp Q d (xv Q.chi a)) = grp Q d (xv Q.chi a)
      rw [grp_mul, hd, grp_mul, hw _ ha])
    have hh := congrArg (grp Q d) H
    rw [grp_mul, grp_mul] at hh
    change grp Q d (grp Q d (grp Q w (grp Q d y))) = _ at hh
    simpa only [hd] using hh
  · intro a ha
    exact (F44.Orth.form_selfAdj Q.cs self p (xv Q.chi a)).trans (hp a ha)

end Flats

section CosetSteps

variable (Q : CoxFactor)

theorem image_simple_root (w : Q.G) (i : Q.B) : grp Q w (simpleRoot i) ∈ roots Q.cs :=
  ⟨w, i, rfl⟩

theorem parabolic_preserves_coord {L : Finset Q.B} {j : Q.B} (hj : j ∉ L)
    (p : Q.G) (hp : p ∈ parabolic Q.cs ↑L) (v : Q.B →₀ ℝ) : (grp Q p v) j = v j := by
  change p ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hp
  induction hp using Subgroup.closure_induction generalizing v with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact F8.Inv.simple_apply_apply_of_ne Q.cs i v (fun he => hj (he ▸ hi))
  | one => rw [grp_one]
  | mul p q _ _ hp hq => rw [grp_mul, hp, hq]
  | inv p _ h =>
    have he := h (grp Q p⁻¹ v)
    rw [← grp_mul, mul_inv_cancel, grp_one] at he
    exact he.symm

theorem short_reflection (r : Q.G) (j : Q.B) (hpos : IsNonneg (grp Q r (simpleRoot j)))
    (y : Q.G) (hneg : ¬ IsNonneg (grp Q (y*r) (simpleRoot j))) :
    Q.cs.length (y*(r*Q.cs.simple j*r⁻¹)) < Q.cs.length y := by
  classical
  let t := r*Q.cs.simple j*r⁻¹
  have cut (l : List Q.B) (hn : ¬IsNonneg (grp Q (Q.cs.wordProd l*r) (simpleRoot j))) :
      Q.cs.length (Q.cs.wordProd l*t) < l.length := by
    induction l with
    | nil => simp [Q.cs.wordProd_nil, hpos] at hn
    | cons i l ih =>
      by_cases htail : IsNonneg (grp Q (Q.cs.wordProd l*r) (simpleRoot j))
      · let q := Q.cs.wordProd l * r
        have he : grp Q q (simpleRoot j) = simpleRoot i := by
          by_contra hn'
          have hT : F8.TitsFacts Q.cs :=
            ⟨F8.nonneg_of_length_lt Q.cs, F8.nonpos_of_length_gt Q.cs, F8.root_nonneg_or_nonpos Q.cs⟩
          have hroot := (F8.Inv.simple_apply_mem_positiveRoots Q.cs hT i
            ⟨image_simple_root Q q j, htail⟩ hn').1.2
          apply hn
          rw [Q.cs.wordProd_cons, mul_assoc, grp_mul]
          exact hroot
        have hq : q * Q.cs.simple j * q⁻¹ = Q.cs.simple i := by
          have he' : grp Q q (simpleRoot j) = grp Q 1 (simpleRoot i) := by simpa using he
          simpa using (F16.Glue.conj_eq_of_root_eq Q.cs he')
        have h : Q.cs.wordProd (i::l)*t = Q.cs.wordProd l := by
          rw [Q.cs.wordProd_cons]
          calc
            _ = Q.cs.simple i * (q * Q.cs.simple j * q⁻¹) * Q.cs.wordProd l := by dsimp [q,t]; group
            _ = _ := by rw [hq, Q.cs.simple_mul_simple_self, one_mul]
        rw [h, List.length_cons]
        exact Nat.lt_succ_of_le (Q.cs.length_wordProd_le l)
      · have hcut := ih htail
        rw [Q.cs.wordProd_cons, mul_assoc, List.length_cons]
        have hle := Q.cs.length_mul_le (Q.cs.simple i) (Q.cs.wordProd l*t)
        rw [Q.cs.length_simple] at hle
        omega
  obtain ⟨l, hl, rfl⟩ := Q.cs.exists_isReduced y
  rw [hl.eq]
  exact cut l hneg

theorem monotone_reflection {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (y r : Q.G) (j : Q.B) (hr : IsNonneg (grp Q r (simpleRoot j)))
    (hm : IsNonneg (grp Q (y*r) (simpleRoot j))) :
    tb (y*(cw Q)⁻¹) ≤ tb (y*(r*Q.cs.simple j*r⁻¹)*(cw Q)⁻¹) := by
  classical
  let t := r*Q.cs.simple j*r⁻¹
  let b := y*(cw Q)⁻¹
  let b' := y*t*(cw Q)⁻¹
  change tb b ≤ tb b'
  by_cases hs : ∃ k ∉ L, (grp Q (y*r) (simpleRoot j)) k ≠ 0
  · obtain ⟨k, hk, hnz⟩ := hs
    have hp : 0 < (grp Q (y*r) (simpleRoot j)) k := lt_of_le_of_ne (hm k) hnz.symm
    obtain ⟨z', ⟨a, ha, hzz⟩, hh⟩ := blockMin_exists Q L b'
    have hy' : z' = a*y*t := by rw [hzz]; dsimp [b']; group
    have hr' : grp Q (z'*r) (simpleRoot j) = -grp Q a (grp Q (y*r) (simpleRoot j)) := by
      have he : z'*r = a*(y*r)*Q.cs.simple j := by rw [hy']; dsimp [t]; group
      rw [he, grp_mul, show grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j from
        F16.Glue.geometricRepresentation_simple_simpleRoot Q.cs j, map_neg, grp_mul]
    have hn : ¬IsNonneg (grp Q (z'*r) (simpleRoot j)) := by
      intro h
      have hc := h k
      rw [hr', Finsupp.neg_apply, parabolic_preserves_coord Q hk a ha] at hc
      linarith
    have hlt := short_reflection Q r j hr z' hn
    have hold : kap Q L b ≤ Q.cs.length (z'*t) := by
      apply Nat.sInf_le
      refine ⟨a, ha, ?_⟩
      congr 1
      rw [hy']
      have h2 : t*t = 1 := by
        calc
          _ = r*(Q.cs.simple j*Q.cs.simple j)*r⁻¹ := by dsimp [t]; group
          _ = _ := by rw [Q.cs.simple_mul_simple_self]; group
      dsimp only [b]
      rw [mul_assoc (a*y) t t, h2, mul_one]
      group
    exact (htb.2 _ _ (hold.trans_lt (hlt.trans_eq hh))).le
  · push Not at hs
    obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights Q.cs
    have hcon : (y*r)*Q.cs.simple j*(y*r)⁻¹ ∈ parabolic Q.cs ↑L := by
      have hfin := F20.Glue.fixer_fundamentalWeights Q.cs hω (↑L : Set Q.B)ᶜ ((y*r)*Q.cs.simple j*(y*r)⁻¹)
      rw [compl_compl] at hfin
      apply hfin.mp
      intro k hk
      change F16.CoxeterSystem.geometricRepresentation Q.cs ((y*r)*Q.cs.simple j*(y*r)⁻¹) (ω k) = ω k
      rw [F16.Glue.geometricRepresentation_conj_apply, F44.Orth.form_weight hω]
      change ω k - (2 * (grp Q (y*r) (simpleRoot j)) k) • _ = _
      rw [hs k hk]
      simp
    have he : b'*b⁻¹ = (y*r)*Q.cs.simple j*(y*r)⁻¹ := by dsimp [b,b',t]; group
    exact ((htb.1 _ _).mpr (he ▸ hcon)).le

theorem monotone_parabolic {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (z r : Q.G) (J : Set Q.B) (hr : ∀ j ∈ J, IsNonneg (grp Q r (simpleRoot j)))
    (hz : F7.IsMinRep Q.cs J (z*r)) (w : Q.G) (hw : w ∈ parabolic Q.cs J) :
    tb (z*(cw Q)⁻¹) ≤ tb (z*(r*w*r⁻¹)*(cw Q)⁻¹) := by
  classical
  let Bx := fun x : Q.G => z*(r*x*r⁻¹)*(cw Q)⁻¹
  have path (l : List Q.B) (hj : ∀ i ∈ l, i ∈ J) (x : Q.G) (hx : x ∈ parabolic Q.cs J)
      (hred : Q.cs.length (x*Q.cs.wordProd l) = Q.cs.length x + l.length) :
      tb (Bx x) ≤ tb (Bx (x*Q.cs.wordProd l)) := by
    induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      have hi := hj i (by simp)
      have hx' := (parabolic Q.cs J).mul_mem hx (F9.Glue.simple_mem_parabolic Q.cs hi)
      have hjoin := Q.cs.length_mul_le (x*Q.cs.simple i) (Q.cs.wordProd l)
      have hlen := Q.cs.length_mul_le x (Q.cs.simple i)
      rw [Q.cs.length_simple] at hlen
      have hword := Q.cs.length_wordProd_le l
      rw [Q.cs.wordProd_cons, ← mul_assoc] at hred ⊢
      rw [List.length_cons] at hred
      have hab : Q.cs.length x < Q.cs.length (x*Q.cs.simple i) := by omega
      have hstep : Q.cs.length ((z*r)*x) < Q.cs.length (((z*r)*x)*Q.cs.simple i) := by
        rw [mul_assoc (z*r) x (Q.cs.simple i), F2.CoxParabolic.length_mul_of_isMinimalCosetRep Q.cs hz hx,
          F2.CoxParabolic.length_mul_of_isMinimalCosetRep Q.cs hz hx']
        omega
      have hpos := F16.Glue.nonneg_of_length_lt Q.cs _ i hstep
      let y := z*(r*x*r⁻¹)
      have hy : y*r = z*r*x := by dsimp [y]; group
      have h1 := monotone_reflection Q htb y r i (hr i hi) (hy ▸ hpos)
      have hId : y*(r*Q.cs.simple i*r⁻¹) = z*(r*(x*Q.cs.simple i)*r⁻¹) := by dsimp [y]; group
      rw [hId] at h1
      exact h1.trans (ih (fun j hj' => hj j (List.mem_cons_of_mem i hj')) _ hx' (by omega))
  obtain ⟨l, hl, hJ, he⟩ := F8.Bridge.exists_isReduced_wordProd_eq_of_mem_parabolic Q.cs hw
  have h := path l hJ 1 (parabolic Q.cs J).one_mem (by simp [hl.eq])
  simpa [Bx, he] using h

end CosetSteps

section Chamber

variable (Q : CoxFactor)

theorem canonical_fixers (f : Finset (Q.B →₀ ℝ)) :
    ∃ r : Q.G, ∃ J : Set Q.B, F7.IsMinRep Q.cs J r ∧
      ∀ w : Q.G, (∀ a ∈ f, grp Q w (lam Q a) = lam Q a) ↔ r⁻¹*w*r ∈ parabolic Q.cs J := by
  classical
  let U := Submodule.span ℝ ((lam Q) '' (f : Set (Q.B →₀ ℝ)))
  have hall (w : Q.G) :
      (∀ a ∈ f, grp Q w (lam Q a) = lam Q a) ↔ ∀ x ∈ U, grp Q w x = x := by
    constructor
    · intro h
      have hker : U ≤ LinearMap.ker (grp Q w - LinearMap.id) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a, ha, rfl⟩
        change grp Q w (lam Q a) - lam Q a = 0
        exact sub_eq_zero.mpr (h a ha)
      intro x hx
      exact sub_eq_zero.mp (show grp Q w x - x = 0 from hker hx)
    · intro h a ha
      exact h _ (Submodule.subset_span ⟨a,ha,rfl⟩)
  obtain ⟨x, hx, hgen⟩ := F49.OptStab.exists_generic Q.cs U
  have hgeneric (w : Q.G) : (∀ a ∈ f, grp Q w (lam Q a) = lam Q a) ↔ grp Q w x = x := by
    rw [hall]
    constructor
    · exact fun h => h x hx
    · intro h
      apply (F49.stab_subspace Q.cs U w).mpr
      have incl : {s : Q.G | Q.cs.IsReflection s ∧ grp Q s x = x} ⊆
          {s : Q.G | Q.cs.IsReflection s ∧ ∀ y ∈ U, grp Q s y = y} :=
        fun _ h => ⟨h.1, hgen _ h.1 h.2⟩
      exact Subgroup.closure_mono incl (F49.OptStab.fix_point Q.cs x w h)
  obtain ⟨t, ht⟩ := F9.Glue.exists_mem_closedChamber Q.cs x
  let J := F9.wallIndices Q.M (grp Q t x)
  obtain ⟨a, ha, m, he, hm, _⟩ := F7.exists_mul_minRepLeft Q.cs J t
  have hai := (F9.Glue.fix_iff_mem_parabolic Q.cs ht a⁻¹).mpr ((parabolic Q.cs J).inv_mem ha)
  have heq : grp Q m x = grp Q t x := by
    calc
      _ = grp Q a⁻¹ (grp Q t x) := by rw [he, ← grp_mul, inv_mul_cancel_left]
      _ = _ := hai
  refine ⟨m⁻¹, J, (F7.Bridge.isMinRepLeft_iff_inv ..).mp hm, ?_⟩
  intro w
  rw [hgeneric, inv_inv]
  have hfix := F9.Glue.fix_iff_mem_parabolic Q.cs ht (m*w*m⁻¹)
  change grp Q (m*w*m⁻¹) (grp Q t x) = grp Q t x ↔ m*w*m⁻¹ ∈ parabolic Q.cs J at hfix
  rw [← hfix, ← heq]
  have H := F49.OptStab.fix_conj_iff Q.cs m (m*w*m⁻¹) x
  rwa [show m⁻¹*(m*w*m⁻¹)*m=w by group] at H

theorem positive_basis {r : Q.G} {J : Set Q.B} (hmin : F7.IsMinRep Q.cs J r)
    {j : Q.B} (hj : j ∈ J) : IsNonneg (grp Q r (simpleRoot j)) := by
  have hle := hmin (Q.cs.simple j) (F9.Glue.simple_mem_parabolic Q.cs hj)
  apply F16.Glue.nonneg_of_length_lt
  rcases Q.cs.length_mul_simple r j with h | h <;> omega

theorem canonical_contains_simple {r : Q.G} {J : Set Q.B} (hmin : F7.IsMinRep Q.cs J r)
    {k : Q.B} (h : r⁻¹*Q.cs.simple k*r ∈ parabolic Q.cs J) :
    ∃ j ∈ J, grp Q r (simpleRoot j) = simpleRoot k := by
  classical
  obtain h' | ⟨j, hj, he⟩ := F7.DC.deodhar Q.cs J r hmin k
  · exfalso
    have h1 := hmin _ h
    have h2 := h' _ ((parabolic Q.cs J).inv_mem h)
    have he : r*(r⁻¹*Q.cs.simple k*r) = Q.cs.simple k*r := by group
    rw [he] at h1
    have he' : (Q.cs.simple k*r)*(r⁻¹*Q.cs.simple k*r)⁻¹ = r := by group
    rw [he'] at h2
    rcases Q.cs.length_simple_mul r k with h3 | h3 <;> omega
  · refine ⟨j,hj,?_⟩
    have he' : Q.cs.simple k = r*Q.cs.simple j*r⁻¹ :=
      calc
        _ = (Q.cs.simple k*r)*r⁻¹ := by group
        _ = _ := by rw [he]
    have hT : F8.TitsFacts Q.cs :=
      ⟨F8.nonneg_of_length_lt Q.cs,F8.nonpos_of_length_gt Q.cs,F8.root_nonneg_or_nonpos Q.cs⟩
    apply F8.Roots.eq_of_isRootReflection Q.cs hT (t := Q.cs.simple k)
      (F8.Inv.simpleRoot_mem_positiveRoots Q.cs k)
      (show grp Q r (simpleRoot j) ∈ F8.positiveRoots Q.cs from ⟨image_simple_root Q r j, positive_basis Q hmin hj⟩)
    · exact ⟨1,k,by simp,by simp⟩
    · exact ⟨r,j,rfl,he'⟩

theorem conjugate_fixes_iff (r : Q.G) (j : Q.B) (v : Q.B →₀ ℝ) :
    grp Q (r*Q.cs.simple j*r⁻¹) v = v ↔ F16.CoxeterMatrix.geometricForm Q.M (grp Q r (simpleRoot j)) v = 0 := by
  rw [grp,F16.Glue.geometricRepresentation_conj_apply]
  change v - (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q r (simpleRoot j)) v) •
    grp Q r (simpleRoot j) = v ↔ _
  have hne := F9.Glue.root_ne_zero Q.cs (image_simple_root Q r j)
  simp [sub_eq_self, smul_eq_zero, hne]

theorem weight_fixed_on_positive_wall {J : Set Q.B} {g : Q.G} (hg : g ∈ parabolic Q.cs J)
    {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (v : Q.B →₀ ℝ) (hfix : grp Q g v = v)
    (hv : ∀ i ∈ J, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v)
    (j : Q.B) (hj : j ∈ J) (hpos : 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) v) :
    grp Q g (ω j) = ω j := by
  classical
  let P := F16.CoxeterMatrix.geometricForm Q.M
  let d (i : Q.B) := if i ∈ J then (0 : ℝ) else |P (simpleRoot i) v| + 1
  let x := v + ∑ i, d i • ω i
  have gall : ∀ i ∈ Jᶜ, grp Q g (ω i) = ω i := by
    apply (F20.Glue.fixer_fundamentalWeights Q.cs hω Jᶜ g).mpr
    rw [compl_compl]
    exact hg
  have hfx : grp Q g x = x := by
    dsimp only [x]
    rw [map_add, hfix, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · simp [d, hi]
    · rw [map_smul, gall i hi]
  have coord (i : Q.B) : P (simpleRoot i) x = P (simpleRoot i) v + d i := by
    simp [x, map_sum, map_smul, P, hω, smul_eq_mul]
  have hclosed : x ∈ F9.closedChamber Q.M := by
    intro i
    change 0 ≤ P (simpleRoot i) x
    rw [coord]
    by_cases hi : i ∈ J
    · simpa [d, hi] using hv i hi
    · simp only [d, if_neg hi]
      linarith [neg_abs_le (P (simpleRoot i) v)]
  let T := F9.wallIndices Q.M x
  have hmem : g ∈ parabolic Q.cs T := (F9.Glue.fix_iff_mem_parabolic Q.cs hclosed _).mp hfx
  have hall := (F20.Glue.fixer_fundamentalWeights Q.cs hω Tᶜ g).mpr (by rw [compl_compl]; exact hmem)
  apply hall j
  change P (simpleRoot j) x ≠ 0
  rw [coord, show d j = 0 from if_pos hj, add_zero]
  exact ne_of_gt hpos

end Chamber

section Ascent
variable (Q : CoxFactor)

theorem ascent_reflection {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (z : Q.G) (f : Finset (Q.B →₀ ℝ)) (k : Q.B)
    (hf : insert (-simpleRoot k) f ∈ gammaC Q.chi) (hnd : ¬DR Q z k)
    (hfix : ∀ a ∈ f, grp Q (Q.cs.simple k) (lam Q a) = lam Q a)
    (ω : Q.B → Q.B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (t : ℝ) (ht : t ≠ 0) (hweight : lam Q (-simpleRoot k) = t • ω k)
    (hmove : ∃ w : Q.G, tb (z*w*(cw Q)⁻¹) < tb (z*(cw Q)⁻¹) ∧
      ∀ a ∈ f, grp Q w (lam Q a) = lam Q a) :
    ∃ s : Q.G, Q.cs.length (z*s) < Q.cs.length z ∧
      ∀ a ∈ insert (-simpleRoot k) f, grp Q s (lam Q a) = lam Q a := by
  classical
  let P := F16.CoxeterMatrix.geometricForm Q.M
  obtain ⟨r, J, hmin, hH⟩ := canonical_fixers Q f
  let β (j : Q.B) := grp Q r (simpleRoot j)
  let ω' (j : Q.B) := grp Q r (ω j)
  have hβ (i j : Q.B) : P (β i) (ω' j) = if i=j then 1 else 0 :=
    (pairing_mul Q r _ _).trans (hω j i)
  have hperp {i : Q.B} (hi : i ∈ J) {a : Q.B →₀ ℝ} (ha : a ∈ f) : P (β i) (lam Q a) = 0 := by
    have hsi := (hH (r*Q.cs.simple i*r⁻¹)).mpr (by
      rw [show r⁻¹*(r*Q.cs.simple i*r⁻¹)*r = Q.cs.simple i by group]
      exact F9.Glue.simple_mem_parabolic Q.cs hi)
    exact (conjugate_fixes_iff Q r i _).mp (hsi a ha)
  obtain ⟨i, hi, his⟩ := canonical_contains_simple Q hmin ((hH _).mp hfix)
  change β i = simpleRoot k at his
  have hwall (j : Q.B) (hj : j ∈ J) (hji : j ≠ i) : β j k = 0 := by
    by_contra hne
    have hpos : 0 < β j k := lt_of_le_of_ne (positive_basis Q hmin hj k) (Ne.symm (show β j k ≠ 0 from hne))
    let v := grp Q r⁻¹ (ω k)
    have hval (l : Q.B) : P (simpleRoot l) v = β l k := by
      rw [← pairing_mul Q r]
      change P (β l) (grp Q r (grp Q r⁻¹ (ω k))) = _
      rw [← grp_mul, mul_inv_cancel, grp_one, F44.Orth.form_weight hω]
    have hy (g : Q.G) (hg : ∀ a ∈ insert (-simpleRoot k) f, grp Q g (lam Q a) = lam Q a) :
        grp Q g (ω' j) = ω' j := by
      have hgJ := (hH g).mp (fun a ha => hg a (Finset.mem_insert_of_mem ha))
      have hωk := hg _ (Finset.mem_insert_self ..)
      rw [hweight] at hωk
      have hgw : grp Q g (ω k) = ω k := (F49.OptStab.fix_smul_iff Q.cs g t ht _).mp hωk
      have hv : grp Q (r⁻¹*g*r) v = v := by
        dsimp [v]; rw [grp_mul, ← grp_mul Q r r⁻¹, mul_inv_cancel, grp_one, grp_mul, hgw]
      have h := weight_fixed_on_positive_wall Q hgJ hω v hv
        (fun l hl => (hval l).symm ▸ positive_basis Q hmin hl k) j hj ((hval j).symm ▸ hpos)
      exact (F49.OptStab.fix_conj_iff Q.cs r g (ω j)).mp h
    let p := β j - (β j k) • β i
    have hp (a : Q.B →₀ ℝ) (ha : a ∈ insert (-simpleRoot k) f) : P p (lam Q a) = 0 := by
      dsimp only [p]
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [hweight, map_smul, map_smul, smul_eq_mul, smul_eq_mul, F44.Orth.form_weight hω, his, hω, if_pos rfl]
        ring
      · rw [hperp hj ha, hperp hi ha]
        ring
    have H := annihilates_frame Q hf (ω' j) p hy hp
    change P (β j - (β j k) • β i) (ω' j) = 0 at H
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hβ j j, hβ i j, if_pos rfl, if_neg hji.symm] at H
    norm_num at H
  have hnm : ¬ F7.IsMinRep Q.cs J (z*r) := by
    intro h
    obtain ⟨w, hlt, hw⟩ := hmove
    have ht' := monotone_parabolic Q htb z r J (fun j hj => positive_basis Q hmin hj) h
      (r⁻¹*w*r) ((hH w).mp hw)
    have he : r*(r⁻¹*w*r)*r⁻¹=w := by group
    rw [he] at ht'
    exact (not_lt_of_ge ht') hlt
  rw [F7.DC.isMinRep_iff] at hnm
  push Not at hnm
  obtain ⟨j, hj, hd⟩ := hnm
  have hroot := image_simple_root Q (z*r) j
  have hn : ¬ IsNonneg (grp Q (z*r) (simpleRoot j)) := fun h =>
    (F9.Glue.root_nonneg_or_nonpos Q.cs _ hroot).2 ⟨h,F9.Glue.nonpos_of_length_gt Q.cs _ j hd⟩
  have hji : j ≠ i := by
    rintro rfl
    apply hn
    rw [grp_mul, show grp Q r (simpleRoot j) = _ from his]
    apply F16.Glue.nonneg_of_length_lt
    change ¬Q.cs.length (z*Q.cs.simple k) < Q.cs.length z at hnd
    rcases Q.cs.length_mul_simple z k with H | H <;> omega
  let s := r*Q.cs.simple j*r⁻¹
  refine ⟨s, short_reflection Q r j (positive_basis Q hmin hj) z hn, ?_⟩
  intro a ha
  apply (conjugate_fixes_iff Q r j _).mpr
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rw [hweight,map_smul,smul_eq_mul,F44.Orth.form_weight hω,hwall j hj hji,mul_zero]
  · exact hperp hj ha

end Ascent

theorem frame_fix_iff (Q : CoxFactor) (s : Q.G) (r : Q.B →₀ ℝ) :
    grp Q s (lam Q r) = lam Q r ↔
      grp Q (cw Q*s*(cw Q)⁻¹) (xv Q.chi r) = xv Q.chi r := by
  have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  simpa only [lam, grp, hc] using (F49.OptStab.fix_conj_iff Q.cs (cw Q) s (xv Q.chi r)).symm

theorem order_coset {Q : CoxFactor} {L : Finset Q.B} {tb : Q.G → ℕ} (htb : IsBlockOrder Q L tb)
    (a b : Q.G) (ha : a ∈ parabolic Q.cs ↑L) : tb (a*b) = tb b := by
  apply Eq.symm
  apply (htb.1 _ _).mpr
  simpa [mul_assoc] using ha

theorem ascent_step {Q : CoxFactor} {F : F16.Refl} {u b z : Q.G} {L : Finset Q.B}
    {tb : Q.G → ℕ} (hn : IsNF Q L u 1) (htb : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {a t : Finset (AtomOf (CPFVtx Q.B))} (ha : a ⊆ Ablk Q F u 1 L b) (ht : t ∈ Mblk Q F u 1 L b)
    {v : AtomOf (CPFVtx Q.B)} (hv : v ∈ Ablk Q F u 1 L b) (hnv : v ∉ Rblk Q F u 1 L b z)
    (hold : a ∪ t ∈ Oblk Q F u 1 L tb b) : insert v a ∪ t ∈ Oblk Q F u 1 L tb b := by
  classical
  by_cases hva : v ∈ a
  · simpa only [Finset.insert_eq_of_mem hva] using hold
  let A := Ablk Q F u 1 L b
  let f := labels Q (a ∪ t)
  obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp hv).2.1
  obtain ⟨k, hk, hvk⟩ := (Finset.mem_filter.mp hv).2.2 v₀ hv₀
  have hnd : ¬DR Q z k := fun h => hnv (Finset.mem_filter.mpr ⟨hv,k,⟨v₀,hv₀,hvk⟩,h⟩)
  have hfull := full_faces Q hn t ht
  obtain ⟨hK,g,_,hsh⟩ := Finset.mem_filter.mp hfull
  have hsv := singleton_of_N_label hK hsh (Finset.mem_union_left t hv) hv₀ hk hvk
  have hsub : a ∪ t ⊆ A ∪ t := Finset.union_subset_union ha Finset.Subset.rfl
  have hu := block_down hfull (Finset.union_subset_union (Finset.insert_subset hv ha) (show t ⊆ t from Finset.Subset.rfl))
  have hΓ : insert (-simpleRoot k) f ∈ gammaC Q.chi := by
    apply (F16.gammaC_isComplex Q.cs Q.chi).2 _ (labels_piece Q hK) _
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact (mem_labels Q).mpr ⟨v, Finset.mem_union_left _ hv, v₀, hv₀, hvk⟩
    · obtain ⟨D,hD,x,hx,rfl⟩ := (mem_labels Q).mp hr
      exact (mem_labels Q).mpr ⟨D,hsub hD,x,hx,rfl⟩
  have hsk : ∀ r ∈ f, grp Q (Q.cs.simple k) (lam Q r) = lam Q r := by
    intro r hr
    obtain ⟨D,hD,x,hx,rfl⟩ := (mem_labels Q).mp hr
    apply (frame_fix_iff Q _ _).mpr
    apply frame_simple_fixes
    rcases Finset.mem_union.mp hD with hD | hD
    · obtain ⟨j,hj,hrj⟩ := (Finset.mem_filter.mp (ha hD)).2.2 x hx
      have hkj : k ≠ j := by
        rintro rfl
        have hD' := Finset.mem_union_left t (ha hD)
        have hsD := singleton_of_N_label hK hsh hD' hx hj hrj
        have he := F16.cpf_root_injOn Q.cs Q.chi _ (Finset.mem_filter.mp hK).2 _
          (Finset.mem_biUnion.mpr ⟨D,hD',hx⟩) _
          (Finset.mem_biUnion.mpr ⟨v,Finset.mem_union_left _ hv,hv₀⟩) (hrj.trans hvk.symm)
        have hval : D.val = v.val := hsD.symm.trans ((congrArg (fun y : CPFVtx Q.B => ({y} : Finset _)) he).trans hsv)
        have heq : D = v := by cases D; cases v; exact congrArg AtomOf.mk hval
        exact hva (heq ▸ hD)
      rw [hrj]
      exact F44.JvS.neg_simpleRoot_apply_ne hkj
    · exact cross_zero Q hn hv hv₀ hk hvk ht hD hx
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  obtain ⟨c,hc,hxv⟩ := frame_weight F hω hk
  have hweight : lam Q (-simpleRoot k) = c • ω k := by
    rw [lam,hxv,map_smul,← grp_mul, show cw Q*cw Q=1 from F44.Bridge.prod_mul_self Q.cs Q.chi false,grp_one]
  have hmove : ∃ w : Q.G, tb (z*w*(cw Q)⁻¹) < tb (z*(cw Q)⁻¹) ∧
      ∀ r ∈ f, grp Q w (lam Q r) = lam Q r := by
    obtain ⟨p,hp,he⟩ := hz.1
    obtain ⟨w,hw,hfix⟩ := (old_iff_stabilizing_sheet htb (Finset.mem_filter.mp hold).1).mp hold
    let w' := (cw Q)⁻¹*w*cw Q
    refine ⟨w', ?_, ?_⟩
    · have ht' : z*w'*(cw Q)⁻¹ = p*(b*w) := by rw [he]; dsimp [w']; group
      have h0 : z*(cw Q)⁻¹ = p*b := by rw [he]; group
      rwa [ht',h0,order_coset htb p _ hp,order_coset htb p _ hp]
    · intro r hr
      obtain ⟨D,hD,x,hx,rfl⟩ := (mem_labels Q).mp hr
      apply (frame_fix_iff Q w' _).mpr
      rw [show cw Q*w'*(cw Q)⁻¹=w by dsimp [w']; group]
      exact hfix D hD x hx
  obtain ⟨s,hlen,hfix⟩ := ascent_reflection Q htb z f k hΓ hnd hsk ω hω c hc hweight hmove
  apply old_of_shorter_sheet htb hz hu s hlen
  intro D hD x hx
  apply (frame_fix_iff Q s _).mp
  apply hfix
  rcases Finset.mem_union.mp hD with hd | hd
  · rcases Finset.mem_insert.mp hd with rfl | hd
    · rw [← hsv, Finset.mem_singleton] at hx
      rw [hx,hvk]
      exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem ((mem_labels Q).mpr ⟨D,Finset.mem_union_left _ hd,x,hx,rfl⟩)
  · exact Finset.mem_insert_of_mem ((mem_labels Q).mpr ⟨D,Finset.mem_union_right _ hd,x,hx,rfl⟩)

theorem good_of_ascent {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {L : Finset Q.B}
    (hn : IsNF Q L u 1) (hp : P2star Q F u 1 L)
    (hadd : ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z →
      Ablk Q F u 1 L b ≠ ∅ → NewFace Q F u 1 L tb b →
      ∀ a ⊆ Ablk Q F u 1 L b, ∀ t ∈ Mblk Q F u 1 L b,
      ∀ v ∈ Ablk Q F u 1 L b, v ∉ Rblk Q F u 1 L b z →
      a ∪ t ∈ Oblk Q F u 1 L tb b → insert v a ∪ t ∈ Oblk Q F u 1 L tb b) :
    GoodG (piece Q (some F) u 1) := by
  classical
  apply good_of_product_attachments Q F u 1 L hp (fun _ _ t ht => full_faces Q hn t ht)
  intro tb htb b z hz hA hnew a ha t ht
  have ho : Down (Oblk Q F u 1 L tb b) := by
    intro s hs t hsub
    obtain ⟨hu, hbefore⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨block_down hu hsub, before_down Q F u 1 L tb b _ hbefore _ hsub⟩
  have h := old_of_vertical_steps ho (fun _ ha _ ht h => missing_descent_old hn htb hz ha ht h)
    (hadd tb htb b z hz hA hnew) ha ht
  have hfull := full_faces Q hn t ht
  simpa only [Oblk, Mpblk, Finset.mem_filter, hfull, ht, true_and] using h

end U03Aux

theorem unitProof_ThmC_Untw : ThmC_Untw := by
  classical
  intro Q F u L hn _ hp
  apply U03Aux.good_of_ascent hn hp
  intro tb htb b z hz _ _ a ha t ht v hv hnv hold
  exact U03Aux.ascent_step hn htb hz ha ht hv hnv hold

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

theorem piece_complex (δ : Equiv.Perm Q.B) : IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem block_down {σ τ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    (hτσ : τ ⊆ σ) : τ ∈ Ublk Q F u 1 L b := by
  classical
  obtain ⟨hK,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  exact Finset.mem_filter.mpr ⟨(piece_complex Q F u 1).2 σ hK τ hτσ,
    g,hg,fun a ha => hs a (hτσ ha)⟩

theorem disjoint_A_of_M {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u 1 L b) :
    Disjoint τ (Ablk Q F u 1 L b) := by
  classical
  exact Finset.disjoint_left.mpr fun a ha hA =>
    (Finset.mem_filter.mp hτ).2 a ha (Finset.mem_filter.mp hA).2

/-- Oldness is tested on exactly the earlier blocks that contain the full negative face.
The equivalence also applies to the empty complementary face. -/
theorem old_link_iff {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u 1 L b) :
    τ ∈ Mpblk Q F u 1 L tb b ↔
      ∃ b', tb b' < tb b ∧ Ablk Q F u 1 L b ∈ Ublk Q F u 1 L b' ∧
        τ ∈ link (Ublk Q F u 1 L b') (Ablk Q F u 1 L b) := by
  classical
  let A := Ablk Q F u 1 L b
  have hd := disjoint_A_of_M Q F u L b hτ
  constructor
  · intro h
    have hold := (Finset.mem_filter.mp h).2
    obtain ⟨hk,b',hlt,hblk⟩ := Finset.mem_filter.mp hold
    have hu : A ∪ τ ∈ Ublk Q F u 1 L b' := Finset.mem_filter.mpr ⟨hk,hblk⟩
    refine ⟨b',hlt,block_down Q F u L b' hu Finset.subset_union_left,Finset.mem_filter.mpr
      ⟨block_down Q F u L b' hu Finset.subset_union_right,hd,?_⟩⟩
    simpa only [Finset.union_comm] using hu
  · rintro ⟨b', hlt, _, hlink⟩
    have hu : A ∪ τ ∈ Ublk Q F u 1 L b' := by
      simpa only [Finset.union_comm] using (Finset.mem_filter.mp hlink).2.2
    obtain ⟨hk,hblk⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hτ,Finset.mem_filter.mpr ⟨hk,b',hlt,hblk⟩⟩

theorem link_in_M : link (Ublk Q F u 1 L b) (Ablk Q F u 1 L b) ⊆ Mblk Q F u 1 L b := by
  classical
  intro τ hτ
  obtain ⟨hU,hdisj,_⟩ := Finset.mem_filter.mp hτ
  apply Finset.mem_filter.mpr
  refine ⟨hU,fun a ha hn => ?_⟩
  apply Finset.disjoint_left.mp hdisj ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ,hU,ha⟩,hn⟩

theorem nfree_pairs (ha : Ablk Q F u 1 L b = ∅) :
    Mblk Q F u 1 L b = Ublk Q F u 1 L b ∧
    Mpblk Q F u 1 L tb b = Oblk Q F u 1 L tb b := by
  classical
  have hfree : ∀ σ ∈ Ublk Q F u 1 L b, ∀ A ∈ σ, ¬ IsNAtom Q F A := by
    intro σ hσ A hA hN
    have : A ∈ Ablk Q F u 1 L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ, hσ, hA⟩, hN⟩
    simp [ha] at this
  have hM : Mblk Q F u 1 L b = Ublk Q F u 1 L b := by
    ext σ
    exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, hfree σ h⟩⟩
  exact ⟨hM, by simp [Mpblk, Oblk, hM, ha]⟩

theorem nfree_core_step (hnf : IsNF Q L u 1) (hm : Mixed Q u 1)
    (hc : CoreUntwUpTo (Fintype.card Q.B)) (ho : IsBlockOrder Q L tb)
    (hz : IsBlockMin Q L b z) (hcore : IsCoreBlock Q F u 1 L b z) :
    StepGood (Mblk Q F u 1 L b) (Mpblk Q F u 1 L tb b)
      (dim (piece Q (some F) u 1) - (Ablk Q F u 1 L b).card) := by
  obtain ⟨hM, hP⟩ := nfree_pairs Q F u L tb b hcore.1
  simpa only [CoreAt, hM, hP, hcore.1, Finset.card_empty, Nat.cast_zero, sub_zero] using
    hc Q F u L le_rfl hnf hm tb ho b z hz hcore trivial

theorem equal_step {V : Type*} [LinearOrder V] (U : Finset (Finset V)) (d : ℤ) :
    StepGood U U d := by
  classical
  have h (i : ℤ) : Subsingleton (relHomology U U i) := by
    haveI : IsEmpty (faces (U \ U) i) := by simp [faces]; infer_instance
    constructor
    intro a b
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    congr 1
    apply Subtype.ext
    funext x
    exact isEmptyElim x
  exact ⟨fun i _ => h i, by letI := h d; infer_instance⟩

theorem earlier_of_descent (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {k : Q.B} (hk : DR Q z k) :
    ∃ b', tb b' < tb b := by
  let b' : Q.G := z * Q.cs.simple k * (cw Q)⁻¹
  have hle : kap Q L b' ≤ Q.cs.length (z * Q.cs.simple k) := by
    apply Nat.sInf_le
    exact ⟨1, (F16.parabolic Q.cs ↑L).one_mem, by simp [b', mul_assoc]⟩
  change Q.cs.length (z * Q.cs.simple k) < Q.cs.length z at hk
  exact ⟨b', ho.2 _ _ (hle.trans_lt (hk.trans_eq hz.2))⟩

/-- A common label stabilizer producing a shorter frame places the whole face in an earlier block. -/
theorem old_of_shorter_frame {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (v : Q.G) (hlen : Q.cs.length (z * v) < Q.cs.length z)
    (hfix : ∀ A ∈ σ, ∀ x ∈ A.val,
      grp Q (cw Q * v * (cw Q)⁻¹) (xv Q.chi x.root) = xv Q.chi x.root) :
    σ ∈ Kbefore Q F u 1 L tb b := by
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

theorem empty_old (he : ∃ b', tb b' < tb b)
    (h : ∅ ∈ Ublk Q F u 1 L b) : ∅ ∈ Kbefore Q F u 1 L tb b := by
  classical
  obtain ⟨b', hb'⟩ := he
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, b', hb', 1,
    (F16.parabolic Q.cs ↑L).one_mem, ?_⟩
  simp [InSheet]

theorem descent_step_of_nonempty_old (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (ha : Ablk Q F u 1 L b = ∅) (hj : JDescent Q F 1 z)
    (hold : ∀ σ ∈ Ublk Q F u 1 L b, σ.Nonempty → σ ∈ Kbefore Q F u 1 L tb b) :
    StepGood (Mblk Q F u 1 L b) (Mpblk Q F u 1 L tb b)
      (dim (piece Q (some F) u 1) - (Ablk Q F u 1 L b).card) := by
  classical
  obtain ⟨k, _, hk, _⟩ := hj
  have he := earlier_of_descent Q L tb b z ho hz hk
  obtain ⟨hM, hP⟩ := nfree_pairs Q F u L tb b ha
  have hO : Oblk Q F u 1 L tb b = Ublk Q F u 1 L b := by
    ext σ
    refine ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, ?_⟩⟩
    rcases σ.eq_empty_or_nonempty with rfl | hs
    · exact empty_old Q F u L tb b he h
    · exact hold σ h hs
  rw [hM, hP, hO]
  exact equal_step _ _

theorem nonempty_has_earlier (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (ha : (Ablk Q F u 1 L b).Nonempty) (hr : Rblk Q F u 1 L b z = Ablk Q F u 1 L b) :
    ∃ b', tb b' < tb b := by
  classical
  obtain ⟨A, hA⟩ := ha
  rw [← hr] at hA
  obtain ⟨k, _, hk⟩ := (Finset.mem_filter.mp hA).2
  exact earlier_of_descent Q L tb b z ho hz hk

theorem parabolic_fixes {y : Q.B →₀ ℝ} (hy : ∀ i ∈ L, grp Q (Q.cs.simple i) y = y)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) : grp Q g y = y := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact hy i hi
  | one => simp [grp]
  | mul a b _ _ ia ib =>
    change F16.CoxeterSystem.geometricRepresentation Q.cs (a * b) y = y
    rw [map_mul]
    change grp Q a (grp Q b y) = y
    rw [ib, ia]
  | inv a _ ia =>
    calc
      grp Q a⁻¹ y = grp Q a⁻¹ (grp Q a y) := congrArg (grp Q a⁻¹) ia.symm
      _ = grp Q (a⁻¹ * a) y := by simp only [grp, map_mul] <;> rfl
      _ = y := by simp [grp]

theorem neg_simple_ne_simple (i j : Q.B) : -simpleRoot i ≠ simpleRoot j := by
  intro h
  have hi := congrArg (fun a : Q.B →₀ ℝ => a i) h
  by_cases hij : i = j
  · subst j
    norm_num [simpleRoot] at hi
  · simp [simpleRoot, hij, Ne.symm hij] at hi

theorem fixed_N_label (k : Q.B) (hk : InJ Q F k) (x : CPFVtx Q.B) (hx : x.root = -simpleRoot k) :
    (pieceT Q (some F) u 1 x).root = x.root := by
  have hd : (dact (1 : Equiv.Perm Q.B) x).root = x.root := by
    change Finsupp.mapDomain id x.root = x.root
    simp
  cases F with
  | S =>
    change Sphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root = x.root
    rw [hd, hx, Sphi, if_pos ⟨k, hk, rfl⟩]
  | SR =>
    change Sphi Q.chi (Rphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root) = x.root
    have h₁ : ¬ ∃ i, Q.chi.colour i = false ∧ -simpleRoot k = simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q k i hi
    have h₂ : ¬ ∃ i, Q.chi.colour i = false ∧ simpleRoot k = -simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q i k hi.symm
    rw [hd, hx, Rphi, if_neg h₁, if_pos ⟨k, hk, rfl⟩, neg_neg, Sphi, if_neg h₂,
      if_pos ⟨k, hk, Or.inl rfl⟩]

theorem N_point (A : AtomOf (CPFVtx Q.B)) (ha : A ∈ Ablk Q F u 1 L b) (x : CPFVtx Q.B) (hx : x ∈ A.val) :
    (pieceT Q (some F) u 1 x).pt = pLin Q u 1 x.pt := by
  classical
  obtain ⟨σ,hσ,hA⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  have hm := (Finset.mem_filter.mp hσ).1
  have hc : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hm).2
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hc (Finset.mem_biUnion.mpr ⟨A,hA,hx⟩)
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hv
  obtain ⟨k,hk,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F A).2 x hx
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).pt =
    grp Q u (Finsupp.mapDomain id x.pt)
  rw [hid, Finsupp.mapDomain_id]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _
    rw [F44.sx_eq Q.cs Q.chi _ hy, if_pos ⟨k,hk,hr⟩] <;> rfl
  | SR =>
    change (SRx Q.chi _).pt = _
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_pos ⟨k,hk,hr⟩] <;> rfl

noncomputable def complementWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod false * Q.chi.prod true * Q.chi.prod false

theorem complementWord_sq : complementWord Q F * complementWord Q F = 1 := by
  have hw := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hb := F44.Bridge.prod_mul_self Q.cs Q.chi true
  cases F with
  | S => exact hw
  | SR =>
    let w := Q.chi.prod false
    let g := Q.chi.prod true
    change w*g*w*(w*g*w) = 1
    calc
      _ = w*(g*(w*w)*g)*w := by group
      _ = 1 := by change w*(g*(w*w)*g)*w = 1; rw [show w*w=1 from hw,mul_one,show g*g=1 from hb,mul_one,hw]

theorem complement_pairing (k : Q.B) (hk : InJ Q F k) (a : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q (complementWord Q F) (xv Q.chi (-simpleRoot k))) (xv Q.chi a) =
    F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi (-simpleRoot k)) (xv Q.chi a) + a k / 2 := by
  cases F with
  | S =>
    change F16.CoxeterMatrix.geometricForm Q.M (F16.CoxeterSystem.geometricRepresentation Q.cs
      (Q.chi.prod false) (xv Q.chi (-simpleRoot k))) _ = _
    rw [F44.Orth.cw_xv_neg_white Q.cs Q.chi hk, map_add, LinearMap.add_apply, (F44.form_xv Q.cs Q.chi a).1 k hk]
  | SR =>
    change F16.CoxeterMatrix.geometricForm Q.M (F16.CoxeterSystem.geometricRepresentation Q.cs
      (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) (xv Q.chi (-simpleRoot k))) _ = _
    rw [F44.Orth.cwcbcw_xv_neg_black Q.cs Q.chi hk, map_add, LinearMap.add_apply, (F44.form_xv Q.cs Q.chi a).2 k hk]

theorem B_partner (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi))
    (hB : ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k) :
    let t := pieceT Q (some F) u 1 x
    t.pt = -grp Q u x.pt ∧ xv Q.chi t.root = -grp Q (complementWord Q F) (xv Q.chi x.root) := by
  classical
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  change (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).pt = _ ∧
    xv Q.chi (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).root = _
  rw [hid]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi x.root) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = false ∧ (act Q.cs u x).root = -simpleRoot i := hB
    have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
      rintro ⟨i,hi,he⟩
      exact hB ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi, he⟩
    constructor
    · rw [F44.sx_eq Q.cs Q.chi _ hy, if_neg h₀] <;> rfl
    · rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi, F32.tauC, if_neg hτ]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).1
  | SR =>
    change (SRx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi (Rphi Q.chi x.root)) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = true ∧ (act Q.cs u x).root = -simpleRoot i := hB
    constructor
    · rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_neg h₀] <;> rfl
    · rw [F44.Vert.srphi_other Q.cs Q.chi ha hB]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).2

theorem coefficient_zero (k : Q.B) (hk : InJ Q F k) (s : Q.G) (a : Q.B →₀ ℝ)
    (hN : grp Q u (grp Q s (xv Q.chi (-simpleRoot k))) = grp Q s (xv Q.chi (-simpleRoot k)))
    (hB : grp Q u (grp Q s (xv Q.chi a)) = grp Q s (grp Q (complementWord Q F) (xv Q.chi a))) :
    a k = 0 := by
  let G := F16.CoxeterMatrix.geometricForm Q.M
  let n := xv Q.chi (-simpleRoot k)
  let v := xv Q.chi a
  have hu := F16.Glue.geometricForm_geometricRepresentation Q.cs u (grp Q s n) (grp Q s v)
  change G (grp Q u (grp Q s n)) (grp Q u (grp Q s v)) = G (grp Q s n) (grp Q s v) at hu
  rw [hN,hB] at hu
  have Hs (p q) : G (grp Q s p) (grp Q s q) = G p q :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs s p q
  rw [Hs,Hs] at hu
  have hcomp := complement_pairing Q F k hk a
  have ha := F44.Orth.form_selfAdj Q.cs (complementWord_sq Q F) n v
  change G (grp Q (complementWord Q F) n) v = G n (grp Q (complementWord Q F) v) at ha
  change G (grp Q (complementWord Q F) n) v = G n v + a k / 2 at hcomp
  linarith

theorem fixed_N_of_vertex_formula
    (hN : ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val,
      (pieceT Q (some F) u 1 x).pt = pLin Q u 1 x.pt) :
    ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val, pLin Q u 1 x.pt = x.pt := by
  classical
  intro A ha x hx
  obtain ⟨σ, hσ, haσ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  obtain ⟨hK, g, hg, hsheet⟩ := Finset.mem_filter.mp hσ
  have has := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1 haσ
  obtain ⟨v, hv, hev⟩ := Finset.mem_map.mp has
  have heq : v = A.val := congrArg AtomOf.val hev
  have hinv : A.val.image (pieceT Q (some F) u 1) = A.val := by
    rw [← heq]
    exact (Finset.mem_filter.mp hv).2.2.1
  have hx' : pieceT Q (some F) u 1 x ∈ A.val := by
    rw [← hinv]
    exact Finset.mem_image_of_mem _ hx
  obtain ⟨k, hk, hroot⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F A).2 x hx
  have hr := fixed_N_label Q F u k hk x hroot
  have hy := hN A ha x hx
  rw [← hy, hsheet A haσ _ hx', hr, ← hsheet A haσ _ hx]

theorem common_sheet_of_fixed_N (hnf : IsNF Q L u 1)
    (hfix : ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val, pLin Q u 1 x.pt = x.pt) :
    InSheet Q b (Ablk Q F u 1 L b) := by
  classical
  intro A hA x hx
  obtain ⟨σ, hσ, haσ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hA).1
  obtain ⟨g, hg, hsheet⟩ := (Finset.mem_filter.mp hσ).2
  have hstab := (hnf.2.2 x.pt).mp (hfix A hA x hx)
  have hinv := parabolic_fixes Q L hstab.1 ((F16.parabolic Q.cs ↑L).inv_mem hg)
  calc
    x.pt = grp Q g⁻¹ x.pt := hinv.symm
    _ = grp Q g⁻¹ (grp Q (g * b) (xv Q.chi x.root)) :=
      congrArg (grp Q g⁻¹) (hsheet A haσ x hx)
    _ = grp Q (g⁻¹ * (g * b)) (xv Q.chi x.root) := by simp only [grp, map_mul] <;> rfl
    _ = grp Q b (xv Q.chi x.root) := by simp

theorem negative_simple_face (f : Finset (Q.B →₀ ℝ))
    (hf : ∀ a ∈ f, ∃ i, a = -simpleRoot i) : f ∈ gammaC Q.chi := by
  classical
  apply (F44.Bridge.mem_gammaC_iff _ _).mpr
  constructor
  · intro a ha
    obtain ⟨i, rfl⟩ := hf a ha
    exact F44.Vert.neg_simpleRoot_mem_aPos Q.cs i
  · intro a ha b hb hab
    obtain ⟨i, rfl⟩ := hf a ha
    obtain ⟨j, rfl⟩ := hf b hb
    have hij : i ≠ j := by rintro rfl; exact hab rfl
    refine ⟨0, i, rfl, ?_⟩
    simp [simpleRoot, hij, Ne.symm hij]

/-- A common sheet for the negative atoms suffices to make their union a face of the member. -/
theorem A_face_of_common_sheet (w : Q.G) (hS : InSheet Q w (Ablk Q F u 1 L b)) :
    Ablk Q F u 1 L b ∈ piece Q (some F) u 1 := by
  classical
  let A := Ablk Q F u 1 L b
  let V := A.biUnion AtomOf.val
  let rootsOf := V.image CPFVtx.root
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro a han
    obtain ⟨σ, hσ, ha⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp han).1
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).1
    exact Finset.mem_powerset.mp hm ha
  · have hf : rootsOf ∈ gammaC Q.chi := by
      apply negative_simple_face
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨k, _, hk⟩ := ((Finset.mem_filter.mp hm).2 : IsNAtom Q F m).2 x hxm
      exact ⟨k, hk⟩
    have hcoord (x : CPFVtx Q.B) (hx : x ∈ V) :
        (⟨x.root, grp Q w (xv Q.chi x.root)⟩ : CPFVtx Q.B) = x := by
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
      cases x with
      | mk r y => simp only [CPFVtx.mk.injEq, true_and]; exact (hS m hm _ hxm).symm
    change V ∈ cpf Q.cs Q.chi
    apply (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mpr
    refine ⟨rootsOf, hf, w, fun x => ⟨fun hx => ⟨x.root, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hcoord x hx⟩, ?_⟩⟩
    rintro ⟨r, hr, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    change (⟨y.root, grp Q w (xv Q.chi y.root)⟩ : CPFVtx Q.B) ∈ V
    rw [hcoord y hy]
    exact hy

/-- In untwisted normal form the full set of negative atoms is a face. -/
theorem negative_face (hnf : IsNF Q L u 1) :
    Ablk Q F u 1 L b ∈ piece Q (some F) u 1 := by
  have hfix := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b)
  exact A_face_of_common_sheet Q F u L b b (common_sheet_of_fixed_N Q F u L b hnf hfix)

/-- Identify the ambient link in the orbit complex before passing to the parabolic. -/
theorem negative_link (hnf : IsNF Q L u 1) :
    link (piece Q (some F) u 1) (Ablk Q F u 1 L b) =
    orbitC (link (cpf Q.cs Q.chi) ((Ablk Q F u 1 L b).biUnion AtomOf.val)) (pieceT Q (some F) u 1) :=
  F43.link_orbitC _ _ (F16.cpf_isComplex Q.cs Q.chi) _ (negative_face Q F u L b hnf)

noncomputable abbrev underlying (σ : Finset (AtomOf (CPFVtx Q.B))) := σ.biUnion AtomOf.val

theorem sheet_at {s : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : InSheet Q s σ)
    {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) : x.pt = grp Q s (xv Q.chi x.root) := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  exact hs a ha _ hx

theorem cpf_union {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1) :
    underlying Q σ ∈ cpf Q.cs Q.chi := by
  classical
  exact (Finset.mem_filter.mp hk).2

theorem partner_mem {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1)
    {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) : pieceT Q (some F) u 1 x ∈ underlying Q σ := by
  classical
  have hs := Finset.mem_image_of_mem (fun T => T.biUnion AtomOf.val) hk
  unfold piece at hs
  rw [(F16.orbitC_faces _ _ (F16.cpf_isComplex Q.cs Q.chi)).1] at hs
  have h := (Finset.mem_filter.mp hs).2
  change (underlying Q σ).image (pieceT Q (some F) u 1) = underlying Q σ at h
  rw [← h]
  exact Finset.mem_image_of_mem _ hx

theorem nfree_excludes_N_label {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) :
    ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k := by
  classical
  rintro ⟨k,hj,hr⟩
  obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hσ
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hu
  have has := Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1 hA
  obtain ⟨a,ha,hAtom⟩ := Finset.mem_map.mp has
  have he : a = A.val := congrArg AtomOf.val hAtom
  rw [← he] at hxA
  obtain ⟨haY,hane,hainv,hmin⟩ := Finset.mem_filter.mp ha
  have htx : pieceT Q (some F) u 1 x ∈ a := by
    rw [← hainv]
    exact Finset.mem_image_of_mem _ hxA
  have hfx := F16.cpf_root_injOn Q.cs Q.chi a haY _ htx x hxA (fixed_N_label Q F u k hj x hr)
  have hsing : ({x} : Finset (CPFVtx Q.B)) = a := hmin _ ((F16.cpf_isComplex Q.cs Q.chi).2 a haY _
        (Finset.singleton_subset_iff.mpr hxA)) (Finset.singleton_subset_iff.mpr hxA)
        (Finset.singleton_nonempty _) (by simp [hfx])
  apply hn A hA
  rw [IsNAtom, ← he, ← hsing]
  exact ⟨Finset.singleton_nonempty _,fun y hy => (Finset.mem_singleton.mp hy) ▸ ⟨k,hj,hr⟩⟩

noncomputable def jWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod true

theorem frame_complement : cw Q * jWord Q F * (cw Q)⁻¹ = complementWord Q F := by
  have h := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hinv : (Q.chi.prod false)⁻¹ = Q.chi.prod false := inv_eq_of_mul_eq_one_left h
  cases F <;> simp [cw, jWord, complementWord, hinv, h]

theorem B_old_of_colour_drop (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hlen : Q.cs.length (z*jWord Q F) < Q.cs.length z) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) : σ ∈ Kbefore Q F u 1 L tb b := by
  classical
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
  obtain ⟨g₀,hg₀,hz₀⟩ := hz.1
  let b' := z*jWord Q F*(cw Q)⁻¹
  have hle : kap Q L b' ≤ Q.cs.length (z*jWord Q F) := by
    apply Nat.sInf_le
    exact ⟨1, (parabolic Q.cs ↑L).one_mem, by simp [b', mul_assoc]⟩
  have htb := ho.2 _ _ (hle.trans_lt (hlen.trans_eq hz.2))
  let P := parabolic Q.cs (↑L : Set Q.B)
  refine Finset.mem_filter.mpr ⟨hk,b',htb,u⁻¹ * g * g₀⁻¹,
    P.mul_mem (P.mul_mem (P.inv_mem hnf.2.1) hg) (P.inv_mem hg₀),?_⟩
  intro A hA x hx
  have hxU : x ∈ underlying Q σ := Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  have hxv := F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u hk) hxU
  obtain ⟨hpt,hr⟩ := B_partner Q F u x hxv (nfree_excludes_N_label Q F u L b hσ hxU)
  have hpart := sheet_at Q hs (partner_mem Q F u hk hxU)
  rw [hr, map_neg] at hpart
  have h : grp Q u x.pt = grp Q (g*b) (grp Q (complementWord Q F) (xv Q.chi x.root)) :=
    neg_injective (hpt.symm.trans hpart)
  have hw : u⁻¹*g*g₀⁻¹*b' = u⁻¹*((g*b)*complementWord Q F) := by
    dsimp [b']
    rw [hz₀, ← frame_complement Q F]
    group
  rw [hw]
  change x.pt = F16.CoxeterSystem.geometricRepresentation Q.cs _ _
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  change x.pt = grp Q u⁻¹ (grp Q (g*b) (grp Q (complementWord Q F) _))
  rw [← h]
  exact (F16.Glue.geometricRepresentation_inv_apply_apply Q.cs u x.pt).symm

theorem simple_fixes_label (k : Q.B) (a : Q.B →₀ ℝ) (h : a k = 0) :
    grp Q (cw Q * Q.cs.simple k * (cw Q)⁻¹) (xv Q.chi a) = xv Q.chi a := by
  classical
  have hi : (Q.chi.prod false)⁻¹ = Q.chi.prod false :=
    inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  cases hk : Q.chi.colour k with
  | true => simpa only [grp, cw, hi] using F44.Orth.conj_fix_black Q.cs Q.chi a hk h
  | false =>
    have hw : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (simpleRoot k) =
        -simpleRoot k := by
      rw [F44.Bridge.prod_apply, Finset.sum_eq_single k]
      · rw [F16.Glue.geometricForm_simpleRoot_self]
        module
      · intro j hj hjk
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hjk
          ((Finset.mem_filter.mp hj).2.trans hk.symm)]
        simp
      · simp [hk]
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_conj_apply]
    unfold cw
    rw [hw, map_neg, LinearMap.neg_apply, (F44.form_xv Q.cs Q.chi a).1 k hk, h]
    simp

theorem old_of_missing_coordinate {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (k : Q.B) (hk : DR Q z k) (hzero : ∀ A ∈ σ, ∀ x ∈ A.val, x.root k = 0) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  exact old_of_shorter_frame Q F u L tb b z hs ho hz (Q.cs.simple k) hk
    (fun A hA x hx => simple_fixes_label Q k x.root (hzero A hA x hx))

noncomputable def negativeTypes : Finset Q.B := by
  classical
  exact Finset.univ.filter (fun i => ∃ A ∈ Ablk Q F u 1 L b, HasType Q A i)

theorem mem_negativeTypes (i : Q.B) :
    i ∈ negativeTypes Q F u L b ↔ ∃ A ∈ Ablk Q F u 1 L b, HasType Q A i := by
  classical
  simp [negativeTypes]

theorem neg_simple_inj {i j : Q.B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  by_contra hij
  have hh := congrArg (fun v : Q.B →₀ ℝ => v i) (neg_injective h)
  simp [simpleRoot, Ne.symm hij] at hh

theorem negative_singleton (hnf : IsNF Q L u 1) {a : AtomOf (CPFVtx Q.B)}
    (ha : a ∈ Ablk Q F u 1 L b) (x : CPFVtx Q.B) (hx : x ∈ a.val) : a.val = {x} := by
  classical
  obtain ⟨σ,hσ,hσa⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp hσ
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1 hσa)
  have he' : t = a.val := congrArg AtomOf.val he
  obtain ⟨k,hk',hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
  have hroot := fixed_N_label Q F u k hk' x hr
  have hpt := (N_point Q F u L b a ha x hx).trans
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b) a ha x hx)
  have hfix : pieceT Q (some F) u 1 x = x := by
    cases h : pieceT Q (some F) u 1 x with
    | mk r p =>
      rw [h] at hroot hpt
      exact congrArg₂ CPFVtx.mk hroot hpt
  rw [← he'] at hx ⊢
  obtain ⟨hface,_,_,hmin⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.singleton_subset_iff.mpr hx
  exact (hmin {x} ((F16.cpf_isComplex Q.cs Q.chi).2 _ hface _ hsub) hsub
    (Finset.singleton_nonempty _) (by simp [hfix])).symm

theorem negativeTypes_card (hnf : IsNF Q L u 1) :
    (negativeTypes Q F u L b).card = (Ablk Q F u 1 L b).card := by
  classical
  let A := Ablk Q F u 1 L b
  let I := negativeTypes Q F u L b
  have existsType (a : A) : ∃ i, HasType Q a.val i := by
    have hn : IsNAtom Q F a.val := (Finset.mem_filter.mp a.property).2
    obtain ⟨x,hx⟩ := hn.1
    obtain ⟨i,_,hr⟩ := hn.2 x hx
    exact ⟨i,x,hx,hr⟩
  let f (a : A) : I := ⟨Classical.choose (existsType a), (mem_negativeTypes Q F u L b _).2
    ⟨a.val,a.property,Classical.choose_spec (existsType a)⟩⟩
  have hf (a : A) : HasType Q a.val (f a).val := Classical.choose_spec (existsType a)
  have hs := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have hinj : Function.Injective f := by
    intro a a' he
    obtain ⟨x,hx,hr⟩ := hf a
    obtain ⟨y,hy,hr'⟩ := hf a'
    have hroot := hr.trans ((congrArg (fun i : I => -simpleRoot i.val) he).trans hr'.symm)
    have hpt := (hs a a.property x hx).trans ((congrArg (fun r => grp Q b (xv Q.chi r)) hroot).trans
      (hs a' a'.property y hy).symm)
    have hexy : x = y := by cases x; cases y; exact congrArg₂ CPFVtx.mk hroot hpt
    apply Subtype.ext
    apply congrArg AtomOf.mk
    rw [negative_singleton Q F u L b hnf a.property x hx,
      negative_singleton Q F u L b hnf a'.property y hy, hexy]
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i.val).1 i.property
    let v : A := ⟨a,ha⟩
    obtain ⟨y,hy,hr'⟩ := hf v
    change y ∈ a.val at hy
    rw [negative_singleton Q F u L b hnf ha x hx, Finset.mem_singleton] at hy
    refine ⟨v,Subtype.ext (neg_simple_inj Q (hr'.symm.trans ?_))⟩
    rwa [hy]
  simpa [A,I] using (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).symm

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

/-- The blocks containing the entire negative simplex form one double coset.
The right subgroup is given by the canonical negative face in the identity sheet. -/
theorem blocks_over_negative (hnf : IsNF Q L u 1) (b' : Q.G) :
    Ablk Q F u 1 L b ∈ Ublk Q F u 1 L b' ↔
    ∃ g ∈ parabolic Q.cs ↑L, ∃ h ∈ stabF Q.cs ((negativeTypes Q F u L b).image (standardNegative Q)),
      b' = g * b * h := by
  classical
  have hs := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  let P := parabolic Q.cs (↑L : Set Q.B)
  constructor
  · intro ha
    obtain ⟨_,g,hg,hs'⟩ := Finset.mem_filter.mp ha
    refine ⟨g⁻¹,P.inv_mem hg,b⁻¹*(g*b'),(in_stab_negative Q).2 ?_,by group⟩
    intro i hi
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
    have he := (hs' a ha x hx).symm.trans (hs a ha x hx)
    rw [hr] at he
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_mul_apply]
    change grp Q b⁻¹ (grp Q (g*b') _) = _
    rw [he]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs _ _
  · rintro ⟨g,hg,h,hh,rfl⟩
    refine Finset.mem_filter.mpr ⟨negative_face Q F u L b hnf,g⁻¹,P.inv_mem hg,?_⟩
    have hcancel : g⁻¹ * (g*b*h) = b*h := by group
    intro a ha x hx
    obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hi := (mem_negativeTypes Q F u L b i).2 ⟨a,ha,x,hx,hr⟩
    rw [hcancel, hs a ha x hx,hr]
    change _ = F16.CoxeterSystem.geometricRepresentation Q.cs (b*h) _
    rw [F16.Glue.geometricRepresentation_mul_apply]
    change _ = grp Q b (grp Q h _)
    rw [(in_stab_negative Q).1 hh i hi]

theorem negative_stabilizer (I : Finset Q.B) :
    stabF Q.cs (I.image (standardNegative Q)) =
      (parabolic Q.cs (↑I)ᶜ).map (MulAut.conj (cw Q)).toMonoidHom := by
  classical
  obtain ⟨ω,hω⟩ := F20.Glue.exists_isFundamentalWeights Q.cs
  have hw : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  ext v
  rw [in_stab_negative,F49.OptStab.mem_map_conj]
  change _ ↔ _ ∈ F20.parabolic Q.cs (↑I : Set Q.B)ᶜ
  rw [← F20.Glue.fixer_fundamentalWeights Q.cs hω (↑I : Set Q.B) _]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  change _ ↔ F16.CoxeterSystem.geometricRepresentation Q.cs ((cw Q)⁻¹*v*cw Q) (ω i) = ω i
  rw [F49.OptStab.fix_conj_iff]
  unfold cw
  change F16.CoxeterSystem.geometricRepresentation Q.cs v (xv Q.chi (-simpleRoot i)) = _ ↔ _
  cases hi : Q.chi.colour i with
  | false =>
    rw [F49.OptStab.xv_white Q.cs Q.chi ω hw i hi,
      ← F44.Orth.prod_weight_eq Q.cs Q.chi hw hi, F49.OptStab.fix_smul_iff Q.cs v _ (by norm_num)]
  | true =>
    have hn : Q.chi.colour i ≠ false := by simp [hi]
    rw [F49.OptStab.xv_black Q.cs Q.chi ω hw i hi,
      F49.OptStab.fix_smul_iff Q.cs v _ (by norm_num)]
    change _ ↔ F16.CoxeterSystem.geometricRepresentation Q.cs v
      (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω i)) = _
    rw [F44.Orth.prod_weight_ne Q.cs Q.chi hw hn]

/-- In frame coordinates the set of blocks containing the simplex is exactly
the double coset of the left normal-form parabolic and the right type-complement parabolic. -/
theorem negative_double_coset (hnf : IsNF Q L u 1) (b' : Q.G) :
    Ablk Q F u 1 L b ∈ Ublk Q F u 1 L b' ↔
      ∃ g ∈ parabolic Q.cs ↑L, ∃ h ∈ parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ,
        b' * cw Q = g * (b * cw Q) * h := by
  rw [blocks_over_negative Q F u L b hnf,negative_stabilizer]
  constructor
  · rintro ⟨g,hg,v,⟨h,hh,rfl⟩,rfl⟩
    refine ⟨g,hg,h,hh,?_⟩
    simp [mul_assoc]
  · rintro ⟨g,hg,h,hh,he⟩
    refine ⟨g,hg,_,⟨h,hh,rfl⟩,?_⟩
    have hh' := congrArg (fun x : Q.G => x * (cw Q)⁻¹) he
    simpa [mul_assoc] using hh'

noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M
noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

theorem form_nonneg {a x : Q.B →₀ ℝ} (ha : F8.IsNonneg a)
    (hx : x ∈ F8.closedChamber Q.M) : 0 ≤ form Q a x := by
  change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M a x
  rw [F8.CH.form_eq_sum]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hx k))

theorem chamber_le {x y : Q.B →₀ ℝ}
    (hx : x ∈ F8.closedChamber Q.M) (hy : y ∈ F8.closedChamber Q.M) (v : Q.G) :
    form Q (vec Q v y) x ≤ form Q y x := by
  suffices H : ∀ n w, Q.cs.length w = n → form Q (vec Q w y) x ≤ form Q y x by
    exact H _ v rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl := Q.cs.length_eq_zero_iff.mp hw
    simp [vec,grp]
  | succ n ih =>
    intro w hw
    obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one (show w ≠ 1 by
      rintro rfl; rw [Q.cs.length_one] at hw; omega)
    let p := w * Q.cs.simple i
    have hp : Q.cs.length p + 1 = Q.cs.length w := Q.cs.isRightDescent_iff.mp hi
    have he : p * Q.cs.simple i = w := by dsimp [p]; rw [Q.cs.simple_mul_simple_cancel_right]
    have hnn := F8.nonneg_of_length_lt Q.cs p i (show Q.cs.length p < Q.cs.length (p * Q.cs.simple i) by
      rw [he]; omega)
    have hco := form_nonneg Q hnn hx
    have hval := ih p (by omega)
    rw [← he]
    change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs (p * Q.cs.simple i) y) x ≤ _
    rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_simple_apply,map_sub,map_smul]
    unfold form
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hy i)) hco)).trans hval

theorem form_move (g : Q.G) (a b : Q.B →₀ ℝ) :
    form Q (vec Q g⁻¹ a) b = form Q a (vec Q g b) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs g (vec Q g⁻¹ a) b
  change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs g
    (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ a)) (vec Q g b) = _ at h
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

/-- Two vectors on the same side of each reflecting hyperplane maximize their
pairing at the identity, including points on the hyperplanes. -/
theorem aligned_le {x y : Q.B →₀ ℝ}
    (h : ∀ a ∈ roots Q.cs, 0 ≤ form Q a x * form Q a y) (g : Q.G) :
    form Q (vec Q g y) x ≤ form Q y x := by
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs (x+y)
  have hboth (i : Q.B) : 0 ≤ form Q (simpleRoot i) (vec Q w x) ∧
      0 ≤ form Q (simpleRoot i) (vec Q w y) := by
    have hsum := hw i
    change 0 ≤ form Q (simpleRoot i) (grp Q w (x+y)) at hsum
    rw [map_add,map_add] at hsum
    have hs := h (vec Q w⁻¹ (simpleRoot i)) ⟨w⁻¹,i,rfl⟩
    rw [form_move,form_move] at hs
    rcases (mul_nonneg_iff.mp hs) with h | h
    · exact h
    · constructor <;> linarith [h.1,h.2]
  have hh := chamber_le Q (fun i => (hboth i).1) (fun i => (hboth i).2) (w*g*w⁻¹)
  have he : vec Q (w*g*w⁻¹) (vec Q w y) = vec Q w (vec Q g y) := by
    simp only [vec,grp,map_mul,Module.End.mul_apply,F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [he] at hh
  simpa only [form,vec,grp,F16.Glue.geometricForm_geometricRepresentation] using hh

/-- Comparing two vectors under a point stabilizer only requires consistent
signs on the roots orthogonal to the fixed point. -/
theorem stabilizer_pairing_le (a x y : Q.B →₀ ℝ) (g : Q.G) (hg : vec Q g a = a)
    (h : ∀ r ∈ roots Q.cs, form Q r a = 0 → 0 ≤ form Q r x * form Q r y) :
    form Q (vec Q g y) x ≤ form Q y x := by
  classical
  letI := Fintype.ofFinite Q.G
  let root (p : Q.G × Q.B) := vec Q p.1 (simpleRoot p.2)
  let bound (r : Q.B →₀ ℝ) := (|form Q r x| + |form Q r y| + 1) / |form Q r a|
  let c : ℝ := 1 + ∑ p : Q.G × Q.B, bound (root p)
  have hb (p : Q.G × Q.B) : 0 ≤ bound (root p) := by dsimp [bound]; positivity
  have hc (p : Q.G × Q.B) : bound (root p) < c := by
    have hh := Finset.single_le_sum (f := fun j => bound (root j)) (fun j _ => hb j) (Finset.mem_univ p)
    dsimp only [c]
    linarith
  have halign : ∀ r ∈ roots Q.cs, 0 ≤ form Q r (c • a + x) * form Q r (c • a + y) := by
    intro r hr
    simp only [map_add,map_smul,smul_eq_mul]
    by_cases hzero : form Q r a = 0
    · simpa only [hzero,mul_zero,zero_add] using (h r hr hzero)
    obtain ⟨w,i,hw⟩ := hr
    have hh := hc (w,i)
    change bound (vec Q w (simpleRoot i)) < c at hh
    change vec Q w (simpleRoot i) = r at hw
    rw [hw] at hh
    have hs := (div_lt_iff₀ (abs_pos.mpr hzero)).mp hh
    rcases lt_or_gt_of_ne hzero with hneg | hpos
    · rw [abs_of_neg hneg] at hs
      apply mul_nonneg_of_nonpos_of_nonpos <;>
        linarith [le_abs_self (form Q r x),le_abs_self (form Q r y),abs_nonneg (form Q r x),abs_nonneg (form Q r y)]
    · rw [abs_of_pos hpos] at hs
      apply mul_nonneg <;>
        linarith [neg_abs_le (form Q r x),neg_abs_le (form Q r y),abs_nonneg (form Q r x),abs_nonneg (form Q r y)]
  have hh := aligned_le Q halign g
  have hx := F16.Glue.geometricForm_geometricRepresentation Q.cs g y a
  change form Q (vec Q g y) (vec Q g a) = form Q y a at hx
  rw [hg] at hx
  have hgy : vec Q g (c • a + y) = c • a + vec Q g y := by
    change grp Q g (c • a + y) = _
    rw [map_add,map_smul,show grp Q g a = a from hg]
  rw [hgy] at hh
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hh
  dsimp only [form] at hx
  change F16.CoxeterMatrix.geometricForm Q.M (vec Q g y) x ≤ _
  unfold form at hh
  rw [hx] at hh
  linarith

theorem vec_mul (g h : Q.G) (v : Q.B →₀ ℝ) :
    vec Q (g*h) v = vec Q g (vec Q h v) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h v

theorem vec_inv (g : Q.G) (v : Q.B →₀ ℝ) : vec Q g⁻¹ (vec Q g v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply Q.cs g v

theorem jWord_sq : jWord Q F * jWord Q F = 1 := by
  cases F <;> exact F44.Bridge.prod_mul_self Q.cs Q.chi _

/-- On a B-face the colour product carries the transverse chamber vector to a
point in the orbit of its pointwise label stabilizer. -/
theorem colour_stabilizer_orbit (hnf : IsNF Q L u 1) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Mblk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hE : ∀ g ∈ parabolic Q.cs ↑L, vec Q g E = E) :
    ∃ t : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q t (lam Q x.root) = lam Q x.root) ∧
      vec Q t (vec Q z⁻¹ E) = vec Q (jWord Q F) (vec Q z⁻¹ E) := by
  classical
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
  obtain ⟨g₀,hg₀,hz₀⟩ := hz.1
  let s := g*b
  let p := s*cw Q
  let t := p⁻¹*u*p
  have hc : cw Q * cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hci : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left hc
  have hlam (a) : vec Q p (lam Q a) = vec Q s (xv Q.chi a) := by
    change vec Q (s*cw Q) (vec Q (cw Q) (xv Q.chi a)) = _
    rw [← vec_mul, mul_assoc,hc,mul_one]
  have hjlam (a) : vec Q p (vec Q (jWord Q F) (lam Q a)) =
        vec Q s (vec Q (complementWord Q F) (xv Q.chi a)) := by
    change vec Q (s*cw Q) (vec Q (jWord Q F) (vec Q (cw Q) _)) = _
    rw [← frame_complement Q F,hci,← vec_mul,← vec_mul,← vec_mul]
    simp only [mul_assoc]
  have ht (a) (ha : a ∈ σ) (x) (hx : x ∈ a.val) :
      vec Q t (lam Q x.root) = vec Q (jWord Q F) (lam Q x.root) := by
    have hx' : x ∈ underlying Q σ := Finset.mem_biUnion.mpr ⟨a,ha,hx⟩
    have hB := B_partner Q F u x (F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u hk) hx')
      (nfree_excludes_N_label Q F u L b hs hx')
    have hp := sheet_at Q hsh (partner_mem Q F u hk hx')
    rw [hB.2,map_neg] at hp
    have he := neg_injective (hB.1.symm.trans hp)
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs p
    change vec Q p (vec Q t _) = vec Q p (vec Q (jWord Q F) _)
    rw [← vec_mul,show p*t = u*p by dsimp [t]; group, vec_mul,hlam,hjlam]
    exact (congrArg (vec Q u) (hsh a ha x hx).symm).trans he
  have hpz : p = (g*g₀⁻¹)*z := by dsimp [p,s]; rw [hz₀]; group
  have hEq : vec Q z⁻¹ E = vec Q p⁻¹ E := by
    rw [hpz,mul_inv_rev,vec_mul]
    have hgg : (g*g₀⁻¹)⁻¹ ∈ parabolic Q.cs ↑L :=
      (parabolic Q.cs ↑L).inv_mem ((parabolic Q.cs ↑L).mul_mem hg ((parabolic Q.cs ↑L).inv_mem hg₀))
    rw [hE _ hgg]
  refine ⟨jWord Q F * t,?_,?_⟩
  · intro a ha x hx
    rw [vec_mul,ht a ha x hx, ← vec_mul,jWord_sq]
    exact F16.Glue.geometricRepresentation_one_apply _ _
  · rw [hEq,vec_mul]
    congr 1
    rw [← vec_mul,show t*p⁻¹ = p⁻¹*u by dsimp [t]; group,vec_mul,hE u hnf.2.1]

/-- A positive root sent to the negative cone gives a strict length decrease
under right multiplication by its reflection. -/
theorem reflection_shortens (w : Q.G) (k : Q.B)
    (hp : F8.IsNonneg (grp Q w (simpleRoot k)))
    (hn : F8.IsNonpos (grp Q z (grp Q w (simpleRoot k)))) :
    Q.cs.length (z * (w * Q.cs.simple k * w⁻¹)) < Q.cs.length z := by
  let α := grp Q w (simpleRoot k)
  let t := w * Q.cs.simple k * w⁻¹
  have hr : α ∈ roots Q.cs := ⟨w,k,rfl⟩
  have hT : F8.TitsFacts Q.cs :=
    ⟨fun w i h => F8.nonneg_of_length_lt Q.cs w i h,
      fun w i h => F8.nonpos_of_length_gt Q.cs w i h, F8.root_nonneg_or_nonpos Q.cs⟩
  suffices H : ∀ n v, Q.cs.length v = n → F8.IsNonpos (grp Q v α) →
      Q.cs.length (v*t) < Q.cs.length v by exact H _ z rfl hn
  intro n
  induction n with
  | zero =>
    intro v hv hnv
    obtain rfl := Q.cs.length_eq_zero_iff.mp hv
    have hα : F8.IsNonpos α := by simpa only [grp,map_one,Module.End.one_apply] using hnv
    exact False.elim ((F8.root_nonneg_or_nonpos Q.cs α hr).2 ⟨hp,hα⟩)
  | succ n ih =>
    intro v hv hnv
    obtain ⟨i,hi⟩ := Q.cs.exists_leftDescent_of_ne_one (show v ≠ 1 by
      rintro rfl; rw [Q.cs.length_one] at hv; omega)
    let p := Q.cs.simple i * v
    have hpv : Q.cs.length p + 1 = Q.cs.length v := Q.cs.isLeftDescent_iff.mp hi
    have hvp : Q.cs.simple i * p = v := by dsimp [p]; rw [Q.cs.simple_mul_simple_cancel_left]
    have hpr := F16.Glue.geometricRepresentation_mem_roots Q.cs p hr
    by_cases he : grp Q p α = simpleRoot i
    · have he' : F16.CoxeterSystem.geometricRepresentation Q.cs (p*w) (simpleRoot k) =
          F16.CoxeterSystem.geometricRepresentation Q.cs 1 (simpleRoot i) := by
        rw [F16.Glue.geometricRepresentation_mul_apply,map_one,Module.End.one_apply]
        exact he
      have het := F16.Glue.conj_eq_of_root_eq Q.cs he'
      have hcon : p*t*p⁻¹ = Q.cs.simple i := by simpa [t,mul_assoc] using het
      have heq : v*t = p := by
        calc v*t = Q.cs.simple i * (p*t*p⁻¹) * p := by rw [← hvp]; group
             _ = p := by rw [hcon,mul_assoc,Q.cs.simple_mul_simple_cancel_left]
      rw [heq]
      omega
    · have hnegp : F8.IsNonpos (grp Q p α) := by
        rcases (F8.root_nonneg_or_nonpos Q.cs _ hpr).1 with hnn | hh
        · have hh := (F8.Inv.simple_apply_mem_positiveRoots Q.cs hT i ⟨hpr,hnn⟩ he).1.2
          change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i)
            (F16.CoxeterSystem.geometricRepresentation Q.cs p α)) at hh
          rw [← F16.Glue.geometricRepresentation_mul_apply,hvp] at hh
          exact False.elim ((F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs v hr)).2 ⟨hh,hnv⟩)
        · exact hh
      have hlt := ih p (by omega) hnegp
      have hle := Q.cs.length_mul_le (Q.cs.simple i) (p*t)
      rw [← mul_assoc,hvp,Q.cs.length_simple] at hle
      omega

theorem old_of_orthogonal_inversion {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (w : Q.G) (k : Q.B) (hp : F8.IsNonneg (grp Q w (simpleRoot k)))
    (hn : F8.IsNonpos (grp Q z (grp Q w (simpleRoot k))))
    (hortho : ∀ a ∈ σ, ∀ x ∈ a.val,
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot k)) (lam Q x.root) = 0) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  apply old_of_shorter_frame Q F u L tb b z hs ho hz (w * Q.cs.simple k * w⁻¹)
    (reflection_shortens Q z w k hp hn)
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
  apply stabilizer_pairing_le Q a (ω i) q g (hg a ha)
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

theorem parabolic_vector :
    ∃ E : Q.B →₀ ℝ, E ∈ F8.closedChamber Q.M ∧
      ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let E := ∑ i ∈ (Finset.univ \ L), ω i
  have hE (j : Q.B) : form Q (simpleRoot j) E = if j ∈ L then 0 else 1 := by
    dsimp only [E]
    rw [map_sum]
    simp only [hw]
    by_cases hj : j ∈ L <;> simp [hj]
  have hc : E ∈ F8.closedChamber Q.M := by
    intro j
    change 0 ≤ form Q (simpleRoot j) E
    rw [hE]
    split <;> norm_num
  refine ⟨E,hc,fun g => ?_⟩
  have he : F9.wallIndices Q.M E = (↑L : Set Q.B) := by
    ext j
    change form Q (simpleRoot j) E = 0 ↔ j ∈ L
    rw [hE]
    by_cases hj : j ∈ L <;> simp [hj]
  have hh := F9.Glue.fix_iff_mem_parabolic Q.cs hc g
  rwa [he] at hh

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
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hu : σ ∈ Ublk Q F u 1 L b) (hnew : σ ∉ Kbefore Q F u 1 L tb b)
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
    apply old_of_orthogonal_inversion Q F u L tb b z hu ho hz w i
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
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M) (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    σ ∉ Kbefore Q F u 1 L tb b ↔ chamberOn Q (labelSpan Q σ) (vec Q z⁻¹ E) := by
  classical
  refine ⟨fun h => new_chamber Q F u L tb b z ho hz hσ h E hc,?_⟩
  intro hdom hold
  let pool := @Finset.univ Q.G (Fintype.ofFinite Q.G)
  have hm (g : Q.G) : g ∈ pool := @Finset.mem_univ Q.G (Fintype.ofFinite Q.G) g
  let blocks := pool.filter (fun v => σ ∈ Ublk Q F u 1 L v)
  have hne : blocks.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hm _,hσ⟩⟩
  obtain ⟨b',hb',hmin⟩ := Finset.exists_min_image blocks tb hne
  have hσ' : σ ∈ Ublk Q F u 1 L b' := (Finset.mem_filter.mp hb').2
  have hearly : tb b' < tb b := by
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp hold
    exact (hmin _ (Finset.mem_filter.mpr ⟨hm _,Finset.mem_filter.mpr ⟨hk,hB⟩⟩)).trans_lt hw
  have hnew : σ ∉ Kbefore Q F u 1 L tb b' := by
    intro hh
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp hh
    exact (not_lt_of_ge (hmin _ (Finset.mem_filter.mpr ⟨hm _,Finset.mem_filter.mpr ⟨hk,hB⟩⟩))) hw
  obtain ⟨z',hz'⟩ := exists_min_frame Q L b'
  have hdom' := new_chamber Q F u L tb b' z' ho hz' hσ' hnew E hc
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
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    let q := vec Q z⁻¹ E
    σ ∉ Kbefore Q F u 1 L tb b ↔
      ∀ g : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g q) i ≤ q i := by
  classical
  let q := vec Q z⁻¹ E
  dsimp only
  rw [new_iff_chamber Q F u L tb b z ho hz hσ E hc hE]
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

theorem B_old_of_J_descent (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hJ : JDescent Q F 1 z) {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Mblk Q F u 1 L b) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  classical
  by_contra hnew
  obtain ⟨E,hc,hE⟩ := parabolic_vector Q L
  let q := vec Q z⁻¹ E
  let U := labelSpan Q σ
  obtain ⟨t,ht,hq⟩ := colour_stabilizer_orbit Q F u L b z hnf hz hs E (fun g hg => (hE g).2 hg)
  have htU := fix_labels_span Q ht
  have hdom := new_chamber Q F u L tb b z ho hz (Finset.mem_filter.mp hs).1 hnew E hc
  obtain ⟨k,hjk,hdk,_⟩ := hJ
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hle := stabilizer_weight_le Q U q t htU hdom ω hw k
  have hneg := descent_pairing_neg Q L b z hz hdk E hc hE
  have hjw : vec Q (jWord Q F) (ω k) = ω k - (2 : ℝ) • simpleRoot k := by
    cases F <;> exact F44.Orth.prod_weight_eq Q.cs Q.chi hw hjk
  change vec Q t q = vec Q (jWord Q F) q at hq
  rw [hq] at hle
  have hself := F44.Orth.form_selfAdj Q.cs (jWord_sq Q F) q (ω k)
  change form Q (vec Q (jWord Q F) q) (ω k) = form Q q (vec Q (jWord Q F) (ω k)) at hself
  rw [hself,hjw,map_sub,map_smul,smul_eq_mul] at hle
  have hsym : form Q q (simpleRoot k) = form Q (simpleRoot k) q := F16.Glue.geometricForm_comm _ _
  rw [hsym] at hle
  change form Q (simpleRoot k) q < 0 at hneg
  linarith

theorem negative_sheet (hnf : IsNF Q L u 1) {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L) :
    InSheet Q (g*b) (Ablk Q F u 1 L b) := by
  have hfix := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b)
  have hbase := common_sheet_of_fixed_N Q F u L b hnf hfix
  intro A hA x hx
  have h := parabolic_fixes Q L ((hnf.2.2 x.pt).mp (hfix A hA x hx)).1 hg
  change x.pt = F16.CoxeterSystem.geometricRepresentation Q.cs (g*b) _
  rw [F16.Glue.geometricRepresentation_mul_apply]
  change x.pt = grp Q g (grp Q b (xv Q.chi x.root))
  rw [← hbase A hA x hx]
  exact h.symm

theorem negative_compatible (hnf : IsNF Q L u 1)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    {x y : CPFVtx Q.B} (hx : x ∈ underlying Q (Ablk Q F u 1 L b)) (hy : y ∈ underlying Q σ)
    (hne : x.root ≠ y.root) : Compat Q.chi x.root y.root := by
  classical
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,hi,hroot⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hxa
  by_cases hn : ∃ j, InJ Q F j ∧ y.root = -simpleRoot j
  · obtain ⟨j,_,hj⟩ := hn
    rw [hroot,hj]
    apply F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi
    rintro rfl
    exact hne (hroot.trans hj.symm)
  let s := g*b
  have hnx := negative_sheet Q F u L b hnf hg a ha x hxa
  rw [hroot] at hnx
  have hfix := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b) a ha x hxa
  change grp Q u (Finsupp.mapDomain id x.pt) = x.pt at hfix
  rw [Finsupp.mapDomain_id] at hfix
  have hxfix : grp Q u (grp Q s (xv Q.chi (-simpleRoot i))) = grp Q s (xv Q.chi (-simpleRoot i)) := by
    rwa [← hnx]
  have hyv := F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u hk) hy
  obtain ⟨hpt,hlabel⟩ := B_partner Q F u y hyv hn
  have hsy := sheet_at Q hs hy
  have hst := sheet_at Q hs (partner_mem Q F u hk hy)
  have hb : grp Q u (grp Q s (xv Q.chi y.root)) =
      grp Q s (grp Q (complementWord Q F) (xv Q.chi y.root)) := by
    rw [← hsy]
    change grp Q u y.pt = grp Q (g*b) _
    rw [hlabel, map_neg] at hst
    exact neg_injective (hpt.symm.trans hst)
  rw [hroot]
  exact ⟨0,i,rfl,coefficient_zero Q F u i hi s y.root hxfix hb⟩

theorem labels_face {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image CPFVtx.root ∈ gammaC Q.chi := by
  classical
  obtain ⟨f,hf,w,h⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).mp hs
  have he : s.image CPFVtx.root = f := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r,hr,rfl⟩ := (h x).mp hx
      exact hr
    · intro ha
      exact Finset.mem_image.mpr ⟨_,(h _).mpr ⟨a,ha,rfl⟩,rfl⟩
  rwa [he]

theorem no_antipodes {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    {a : Q.B →₀ ℝ} (ha : a ∈ f) (hna : -a ∈ f) : False := by
  have hc := (F44.Bridge.mem_gammaC_iff Q.chi f).mp hf
  have hn (i : Q.B) (h₁ : -simpleRoot i ∈ f) (h₂ : simpleRoot i ∈ f) : False := by
    have hpos : simpleRoot i ∈ positiveRoots Q.cs := F8.Inv.simpleRoot_mem_positiveRoots Q.cs i
    have he := (F44.Bridge.compat_neg_simpleRoot Q.cs Q.irr Q.chi i hpos).mp
      (hc.2 _ h₁ _ h₂ (neg_simple_ne_simple Q i i))
    rw [F16.Glue.simpleRoot_apply_self] at he
    norm_num at he
  rcases (F44.Bridge.mem_aPos Q.cs a).mp (hc.1 ha) with hp | ⟨i,hi⟩
  · rcases (F44.Bridge.mem_aPos Q.cs (-a)).mp (hc.1 hna) with hnp | ⟨i,hi⟩
    · apply F16.Glue.root_ne_zero Q.cs hp.1
      ext i
      exact le_antisymm (neg_nonneg.mp (hnp.2 i)) (hp.2 i)
    · rw [neg_inj.mp hi] at ha hna
      exact hn i hna ha
  · rw [hi, neg_neg] at hna
    rw [hi] at ha
    exact hn i ha hna

theorem untwisted_twice {x : CPFVtx Q.B} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 (pieceT Q (some F) u 1 x) = act Q.cs u (act Q.cs u x) := by
  have ht (y : CPFVtx Q.B) : pieceT Q (some F) u 1 y = Fx Q.chi F (act Q.cs u y) := by
    have he : dact (1 : Equiv.Perm Q.B) y = y := by cases y; simp [dact]
    change Fx Q.chi F (act Q.cs u _) = _
    rw [he]
  rw [ht,ht]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  rw [(F44.jvtgt Q F).2.1 u _ ((F44.jvtgt Q F).1.1.mapsTo hy), (F44.jvtgt Q F).2.2 _ hy]

/-- A factor with trivial minus eigenspace has no nonempty B-only face. -/
theorem M_empty_faces_of_fixMinus (hm : FixTriv Q u 1 (-1)) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Mblk Q F u 1 L b) : σ = ∅ := by
  classical
  by_contra hne
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1 ha)
  have he' : t = a.val := congrArg AtomOf.val he
  obtain ⟨x,hxt⟩ := (Finset.mem_filter.mp ht).2.1
  have hx : x ∈ underlying Q σ := Finset.mem_biUnion.mpr ⟨a,ha,he' ▸ hxt⟩
  have hcpf := cpf_union Q F u hk
  have hV := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf hx
  let y := pieceT Q (some F) u 1 x
  have hy : y ∈ underlying Q σ := partner_mem Q F u hk hx
  have hyy := partner_mem Q F u hk hy
  have h2 := untwisted_twice Q F u hV
  change pieceT Q (some F) u 1 y = _ at h2
  have hroot := congrArg CPFVtx.root h2
  change (pieceT Q (some F) u 1 y).root = x.root at hroot
  have hxx := F16.cpf_root_injOn Q.cs Q.chi _ hcpf _ hyy x hx hroot
  have hvv : grp Q u (grp Q u x.pt) = x.pt := congrArg CPFVtx.pt (h2.symm.trans hxx)
  have hfix : grp Q u x.pt = x.pt := by
    have hd : pLin Q u 1 (grp Q u x.pt - x.pt) = (-1 : ℝ) • (grp Q u x.pt - x.pt) := by
      change grp Q u (Finsupp.mapDomain id _) = _
      rw [Finsupp.mapDomain_id,map_sub,hvv,neg_one_smul,neg_sub]
    exact sub_eq_zero.mp (hm _ hd)
  have hpt := (B_partner Q F u x hV (nfree_excludes_N_label Q F u L b hs hx)).1
  change y.pt = -grp Q u x.pt at hpt
  rw [hfix, sheet_at Q hsh hy, sheet_at Q hsh hx, ← map_neg] at hpt
  have hxv : xv Q.chi y.root = -xv Q.chi x.root := by
    have hh := congrArg (grp Q (g*b)⁻¹) hpt
    simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply] using hh
  have hroot : y.root = -x.root := by
    rw [← F44.Bridge.xv_sub Q.cs Q.chi y.root,hxv,map_neg,neg_sub_neg]
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg (F44.Bridge.xv_sub Q.cs Q.chi x.root))
  apply no_antipodes Q (labels_face Q hcpf) (Finset.mem_image_of_mem _ hx)
  rw [← hroot]
  exact Finset.mem_image_of_mem _ hy

theorem empty_in_block : ∅ ∈ Ublk Q F u 1 L b := by
  classical
  refine Finset.mem_filter.mpr ⟨(piece_complex Q F u 1).1,1,(parabolic Q.cs ↑L).one_mem,?_⟩
  simp [InSheet]

theorem nfree_block_of_fixMinus (hm : FixTriv Q u 1 (-1)) (hA : Ablk Q F u 1 L b = ∅) :
    Ublk Q F u 1 L b = {∅} := by
  classical
  have hM := (nfree_pairs Q F u L (fun _ => 0) b hA).1
  ext σ
  rw [Finset.mem_singleton]
  constructor
  · intro hs
    exact M_empty_faces_of_fixMinus Q F u L b hm (by rwa [hM])
  · rintro rfl
    exact empty_in_block Q F u L b

theorem adjoin_negative (hnf : IsNF Q L u 1) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Ublk Q F u 1 L b) : Ablk Q F u 1 L b ∪ σ ∈ Ublk Q F u 1 L b := by
  classical
  let A := Ablk Q F u 1 L b
  let X := underlying Q A
  let Y := underlying Q σ
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  have han := negative_face Q F u L b hnf
  have hsn := negative_sheet Q F u L b hnf hg
  have hX := (F44.Bridge.mem_gammaC_iff Q.chi _).mp (labels_face Q (cpf_union Q F u han))
  have hY := (F44.Bridge.mem_gammaC_iff Q.chi _).mp (labels_face Q (cpf_union Q F u hk))
  let f := (X.image CPFVtx.root) ∪ Y.image CPFVtx.root
  have hcross {a b' : Q.B →₀ ℝ} (ha : a ∈ X.image CPFVtx.root) (hb : b' ∈ Y.image CPFVtx.root)
      (hne : a ≠ b') : Compat Q.chi a b' := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact negative_compatible Q F u L b hnf hσ hx hy hne
  have hf : f ∈ gammaC Q.chi := by
    apply (F44.Bridge.mem_gammaC_iff Q.chi _).mpr
    refine ⟨Finset.union_subset hX.1 hY.1, ?_⟩
    intro a ha a' ha' hne
    rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp ha' with h' | h'
    · exact hX.2 _ h _ h' hne
    · exact hcross h h' hne
    · exact ((F44.Bridge.compat_symm Q.cs Q.irr Q.chi (hY.1 h) (hX.1 h') hne).2 (hcross h' h hne.symm))
    · exact hY.2 _ h _ h' hne
  have hsall : InSheet Q (g*b) (A ∪ σ) := by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (hsn a) (hs a)
  refine Finset.mem_filter.mpr ⟨?_,g,hg,hsall⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp han).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1)),?_⟩
  apply (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mpr
  refine ⟨f,hf,g*b,?_⟩
  have he : (underlying Q (A ∪ σ)).image CPFVtx.root = f := by
    change ((A ∪ σ).biUnion AtomOf.val).image CPFVtx.root =
      (A.biUnion AtomOf.val).image CPFVtx.root ∪ (σ.biUnion AtomOf.val).image CPFVtx.root
    have hh : (A ∪ σ).biUnion AtomOf.val = A.biUnion AtomOf.val ∪ σ.biUnion AtomOf.val := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_biUnion,Finset.mem_union]
      constructor
      · rintro ⟨a,ha | ha,hx⟩
        · exact Or.inl ⟨a,ha,hx⟩
        · exact Or.inr ⟨a,ha,hx⟩
      · rintro (⟨a,ha,hx⟩ | ⟨a,ha,hx⟩)
        · exact ⟨a,Or.inl ha,hx⟩
        · exact ⟨a,Or.inr ha,hx⟩
    rw [hh,Finset.image_union]
  intro x
  constructor
  · intro hx
    refine ⟨x.root, he ▸ Finset.mem_image_of_mem _ hx, ?_⟩
    cases x with
    | mk r y => exact congrArg (CPFVtx.mk r) (sheet_at Q hsall hx).symm
  · rintro ⟨r,hr,rfl⟩
    rw [← he] at hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    cases y with
    | mk r y =>
      have hh := sheet_at Q hsall hy
      change y = grp Q (g*b) (xv Q.chi r) at hh
      change (⟨r,grp Q (g*b) (xv Q.chi r)⟩ : CPFVtx Q.B) ∈ _
      rwa [← hh]

/-- A sheet contains the whole negative simplex precisely when its displacement
from the base sheet stabilizes the canonical negative vertices. -/
theorem negative_sheet_stab (hnf : IsNF Q L u 1) (h : Q.G) :
    InSheet Q (b*h) (Ablk Q F u 1 L b) ↔
      h ∈ stabF Q.cs ((negativeTypes Q F u L b).image (standardNegative Q)) := by
  classical
  have hb := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  rw [in_stab_negative]
  constructor
  · intro hh i hi
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
    have he := (hh a ha x hx).symm.trans (hb a ha x hx)
    rw [hr] at he
    change vec Q (b*h) _ = vec Q b _ at he
    rw [vec_mul] at he
    exact F16.Glue.geometricRepresentation_apply_injective Q.cs b he
  · intro hh a ha x hx
    obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hi := (mem_negativeTypes Q F u L b i).2 ⟨a,ha,x,hx,hr⟩
    rw [hb a ha x hx,hr]
    change vec Q b _ = vec Q (b*h) _
    rw [vec_mul,show vec Q h (xv Q.chi (-simpleRoot i)) = _ from hh i hi]

/-- Exact old-face criterion in the restricted group. It includes the empty
face and compares the original block order on the actual supporting sheets. -/
theorem old_iff_parabolic_sheet (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u 1 L b) :
    τ ∈ Mpblk Q F u 1 L tb b ↔
      ∃ p ∈ parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ,
        let s := b * (cw Q * p * (cw Q)⁻¹)
        tb s < tb b ∧ InSheet Q s τ := by
  classical
  let A := Ablk Q F u 1 L b
  let S := stabF Q.cs ((negativeTypes Q F u L b).image (standardNegative Q))
  have hjoin := (Finset.mem_filter.mp (adjoin_negative Q F u L b hnf (Finset.mem_filter.mp hτ).1)).1
  constructor
  · intro h
    obtain ⟨_,b',he,g,hg,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).2
    let d := b⁻¹*(g*b')
    have hbd : b*d = g*b' := by dsimp only [d]; group
    have ha : InSheet Q (b*d) A := by
      rw [hbd]
      exact fun a ha => hs a (Finset.mem_union_left _ ha)
    have hd := (negative_sheet_stab Q F u L b hnf d).1 ha
    rw [negative_stabilizer] at hd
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
      rw [negative_stabilizer]
      exact ⟨p,hp,rfl⟩
    have ha := (negative_sheet_stab Q F u L b hnf d).2 hd
    apply Finset.mem_filter.mpr
    refine ⟨hτ,Finset.mem_filter.mpr ⟨hjoin,b*d,he,1,(parabolic Q.cs ↑L).one_mem,?_⟩⟩
    rw [one_mul]
    intro a h
    exact (Finset.mem_union.mp h).elim (ha a) (hs a)

theorem link_eq_M (hnf : IsNF Q L u 1) :
    link (Ublk Q F u 1 L b) (Ablk Q F u 1 L b) = Mblk Q F u 1 L b := by
  classical
  apply Finset.Subset.antisymm (link_in_M Q F u L b)
  intro σ hs
  have hu := (Finset.mem_filter.mp hs).1
  exact Finset.mem_filter.mpr ⟨hu,disjoint_A_of_M Q F u L b hs,
    by simpa only [Finset.union_comm] using adjoin_negative Q F u L b hnf hu⟩

theorem M_in_ambient_link (hnf : IsNF Q L u 1) {σ} (hs : σ ∈ Mblk Q F u 1 L b) :
    σ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b) := by
  classical
  obtain ⟨hu,hd,ha⟩ := Finset.mem_filter.mp (show σ ∈ link (Ublk Q F u 1 L b) (Ablk Q F u 1 L b) by
    rwa [link_eq_M Q F u L b hnf])
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,hd,(Finset.mem_filter.mp ha).1⟩

theorem complementary_card_bound (hnf : IsNF Q L u 1) {σ} (hs : σ ∈ Mblk Q F u 1 L b) :
    (σ.card : ℤ) ≤ dim (piece Q (some F) u 1) - (Ablk Q F u 1 L b).card + 1 := by
  classical
  have hu := adjoin_negative Q F u L b hnf (Finset.mem_filter.mp hs).1
  have hk := (Finset.mem_filter.mp hu).1
  have hmax := Finset.le_sup (f := Finset.card) hk
  rw [Finset.card_union_of_disjoint (disjoint_A_of_M Q F u L b hs).symm] at hmax
  unfold dim
  omega

/-- Bounding the sizes of new faces settles freeness and every degree above the bound.
Concentration is thus equivalent to vanishing only below the bound. -/
theorem step_iff_below {V : Type} [LinearOrder V] (U O : Finset (Finset V)) (d : ℤ)
    (hcard : ∀ s ∈ U, (s.card : ℤ) ≤ d+1) :
    StepGood U O d ↔ ∀ i < d, Subsingleton (relHomology U O i) := by
  classical
  have nofaces (i : ℤ) (hi : d < i) : IsEmpty (faces (U \ O) i) := by
    constructor
    rintro ⟨s,hs⟩
    obtain ⟨hs,hdeg⟩ := Finset.mem_filter.mp hs
    have h := hcard s (Finset.mem_sdiff.mp hs).1
    omega
  have above (i : ℤ) (hi : d < i) : Subsingleton (relHomology U O i) := by
    haveI := nofaces i hi
    constructor
    intro a b
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    congr 1
    apply Subtype.ext
    funext x
    exact isEmptyElim x
  refine ⟨fun h i hi => h.1 i hi.ne, fun h => ⟨fun i hi => (lt_or_gt_of_ne hi).elim (h i) (above i), ?_⟩⟩
  haveI := nofaces (d+1) (by omega)
  have hzero : relBd U O (d+1) d = 0 := by
    apply LinearMap.ext
    intro c
    have hc : c = 0 := funext (fun i => isEmptyElim i)
    rw [hc,map_zero,LinearMap.zero_apply]
  let K := LinearMap.ker (relBd U O d (d-1))
  let B := (LinearMap.range (relBd U O (d+1) d)).comap K.subtype
  have hB : B = ⊥ := by
    ext a
    simp [B, hzero]
  change Module.Free ℤ (K ⧸ B)
  letI : Module.Free ℤ (relChains U O d) := by unfold relChains Chains; infer_instance
  letI : Module.Finite ℤ (relChains U O d) := by unfold relChains Chains; infer_instance
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot B hB).symm

abbrev restrictFaces {V : Type} [LinearOrder V] (S : Finset V) (D : Finset (Finset V)) :=
  D.image (fun s => s.subtype (· ∈ S))

theorem mem_restrictFaces {V : Type} [LinearOrder V] {S : Finset V} {D : Finset (Finset V)}
    (hS : ∀ s ∈ D, s ⊆ S) (s : Finset S) :
    s ∈ restrictFaces S D ↔ s.map (Function.Embedding.subtype (· ∈ S)) ∈ D := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    rwa [F11.Iso.map_subtype_of_subset (hS _ ht)]
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,F11.Iso.subtype_map_sub s⟩

theorem push_restrictFaces {V : Type} [LinearOrder V] {S : Finset V} {D : Finset (Finset V)}
    (hS : ∀ s ∈ D, s ⊆ S) :
    F10.push (OrderEmbedding.subtype (fun v => v ∈ S)) (restrictFaces S D) = D := by
  ext t
  rw [F10.Stellar.mem_push_iff]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact (mem_restrictFaces hS s).mp hs
  · intro ht
    exact ⟨_,Finset.mem_image_of_mem _ ht,F11.Iso.map_subtype_of_subset (hS t ht)⟩

/-- A relabelling of the new faces in the vertex sets of two ambient complexes
induces the relative homology equivalence, including when the old part is void. -/
theorem relative_homIso {V W : Type} [LinearOrder V] [LinearOrder W]
    {S : Finset V} {T : Finset W} {U O : Finset (Finset V)} {P D : Finset (Finset W)}
    (e : S ≃ T) (hS : ∀ s ∈ U, s ⊆ S) (hT : ∀ s ∈ P, s ⊆ T)
    (h : ∀ s : Finset S, s.map (Function.Embedding.subtype (· ∈ S)) ∈ U \ O ↔
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ T)) ∈ P \ D)
    (i : ℤ) : Nonempty (relHomology U O i ≃ₗ[ℤ] relHomology P D i) := by
  classical
  have hs : ∀ s ∈ U \ O, s ⊆ S := fun s h => hS s (Finset.mem_sdiff.mp h).1
  have ht : ∀ s ∈ P \ D, s ⊆ T := fun s h => hT s (Finset.mem_sdiff.mp h).1
  have he : F4.relabel e (restrictFaces S (U \ O)) = restrictFaces T (P \ D) := by
    apply F4.RelPreds.relabel_ext e
    intro s
    rw [F4.RelPreds.mem_relabel_map,mem_restrictFaces hs,mem_restrictFaces ht]
    exact h s
  have a := F11.Iso.homIso_push (OrderEmbedding.subtype (fun x => x ∈ S)) (restrictFaces S (U \ O))
  have b := F11.Iso.homIso_push (OrderEmbedding.subtype (fun y => y ∈ T)) (restrictFaces T (P \ D))
  rw [push_restrictFaces hs] at a
  rw [push_restrictFaces ht] at b
  have c := F11.Iso.homIso_relabel e (restrictFaces S (U \ O))
  rw [he] at c
  exact (F11.Iso.homIso_trans' a (F11.Iso.homIso_trans' c (F11.Iso.homIso_symm' b))).2 i

def Acyclic {V : Type} [LinearOrder V] (X : Finset (Finset V)) : Prop :=
  ∀ n : ℤ, Subsingleton (homology X n)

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

theorem rel_vanish_acyclic {V : Type} [LinearOrder V] {X C : Finset (Finset V)}
    (hX : IsComplex X) (hC : IsComplex C) (hCX : C ⊆ X) (hc : Acyclic C) (n : ℤ) :
    Subsingleton (homology X n) ↔ Subsingleton (relHomology X C n) := by
  haveI := hc n
  haveI := hc (n-1)
  rw [F6.vanish_iff_conn C X hC hX hCX n]
  constructor
  · intro h
    exact h.2.subsingleton
  · intro h
    exact ⟨fun x => ⟨0,Subsingleton.elim _ _⟩,fun x y _ => h.elim x y⟩

theorem union_complex {V : Type} [LinearOrder V] {X Y : Finset (Finset V)}
    (hX : IsComplex X) (hY : IsComplex Y) : IsComplex (X ∪ Y) := by
  classical
  refine ⟨Finset.mem_union_left _ hX.1,fun s hs t ht => ?_⟩
  exact (Finset.mem_union.mp hs).elim (fun h => Finset.mem_union_left _ (hX.2 s h t ht))
    (fun h => Finset.mem_union_right _ (hY.2 s h t ht))

theorem acyclic_union {V : Type} [LinearOrder V] {X Y : Finset (Finset V)}
    (hX : IsComplex X) (hY : IsComplex Y) (hx : Acyclic X) (hy : Acyclic Y)
    (hc : Acyclic (X ∩ Y)) : Acyclic (X ∪ Y) := by
  classical
  have hXY : IsComplex (X ∩ Y) := ⟨Finset.mem_inter.mpr ⟨hX.1,hY.1⟩,fun s hs t ht =>
    Finset.mem_inter.mpr ⟨hX.2 _ (Finset.mem_inter.mp hs).1 _ ht,hY.2 _ (Finset.mem_inter.mp hs).2 _ ht⟩⟩
  have he : (X ∪ Y) \ X = Y \ (X ∩ Y) := by ext s; simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]; tauto
  intro n
  apply (rel_vanish_acyclic (union_complex hX hY) hX Finset.subset_union_left hx n).2
  change Subsingleton (homology ((X ∪ Y) \ X) n)
  rw [he]
  exact (rel_vanish_acyclic hY hXY Finset.inter_subset_right hc n).1 (hy n)

abbrev coneFaces {V : Type} [LinearOrder V] [Fintype V] (p : V) (O : Finset (Finset V)) :=
  Finset.univ.filter (fun s : Finset V => s.erase p ∈ O)

theorem cone_mem {V : Type} [LinearOrder V] [Fintype V] {p : V} {O : Finset (Finset V)} {s} :
    s ∈ coneFaces p O ↔ s.erase p ∈ O := by simp [coneFaces]

theorem cone_complex {V : Type} [LinearOrder V] [Fintype V] {p : V} {O : Finset (Finset V)}
    (ho : IsComplex O) : IsComplex (coneFaces p O) := by
  refine ⟨cone_mem.mpr (by simpa using ho.1),?_⟩
  intro s hs t ht
  exact cone_mem.mpr (ho.2 _ (cone_mem.mp hs) _ (Finset.erase_subset_erase _ ht))

theorem cone_acyclic {V : Type} [LinearOrder V] [Fintype V] (p : V) (O : Finset (Finset V))
    (ho : IsComplex O) (hf : ∀ s ∈ O, p ∉ s) : Acyclic (coneFaces p O) := by
  classical
  let C := coneFaces p O
  let edge (s : Finset V) := (s,insert p s)
  let M := O.image edge
  have hm : F2.IsMatching C M := by
    constructor
    · intro a ha
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
      have hp := hf s hs
      refine ⟨cone_mem.mpr (by simpa [edge, Finset.erase_eq_of_notMem hp] using hs),
        cone_mem.mpr (by simpa [edge, Finset.erase_insert hp] using hs),Finset.subset_insert _ _,?_⟩
      exact Finset.card_insert_of_notMem hp
    · intro x hx
      let s := x.erase p
      have he : M.filter (fun e => e.1 = x ∨ e.2 = x) ⊆ {edge s} := by
        intro e he
        obtain ⟨hem,hx'⟩ := Finset.mem_filter.mp he
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hem
        apply Finset.mem_singleton.mpr
        apply congrArg edge
        change y = x ∨ insert p y = x at hx'
        rcases hx' with rfl | rfl
        · exact (Finset.erase_eq_of_notMem (hf _ hy)).symm
        · exact (Finset.erase_insert (hf _ hy)).symm
      exact (Finset.card_le_card he).trans_eq (Finset.card_singleton _)
  let rank (s : Finset V) : ℤ := (if p ∈ s then Fintype.card V + 2 else 0 : ℤ) - s.card
  have inc {s t} (h : F2.HasseEdge C M s t) : rank s < rank t := by
    obtain ⟨hs,ht,hm | hd⟩ := h
    · obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hm.2
      have h₁ : r = s := congrArg Prod.fst he
      have h₂ : insert p r = t := congrArg Prod.snd he
      subst s
      subst t
      simp only [rank,if_neg (hf r hr),Finset.mem_insert_self,if_true,Finset.card_insert_of_notMem (hf r hr),
        Nat.cast_add,Nat.cast_one]
      omega
    · obtain ⟨⟨hsub,hcard⟩,hne⟩ := hd
      have hp : p ∈ s ↔ p ∈ t := by
        refine ⟨fun hps => ?_,fun hpt => hsub hpt⟩
        by_contra hpt
        have hsub' : t ⊆ s.erase p := fun j hj => Finset.mem_erase.mpr ⟨fun e => hpt (e ▸ hj),hsub hj⟩
        have he : t = s.erase p := Finset.eq_of_subset_of_card_le hsub' (by rw [Finset.card_erase_of_mem hps]; omega)
        apply hne
        exact Finset.mem_image.mpr ⟨s.erase p,cone_mem.mp hs,by simp [edge,he,Finset.insert_erase hps]⟩
      unfold rank
      by_cases hh : p ∈ s
      · simp only [if_pos hh,if_pos (hp.mp hh)]; omega
      · simp only [if_neg hh,if_neg (mt hp.mpr hh)]; omega
  have hacy : F2.IsAcyclic C M := by
    intro x h
    have hpath {s t} (hp : Relation.TransGen (F2.HasseEdge C M) s t) : rank s < rank t := by
      induction hp with
      | single e => exact inc e
      | tail _ e ih => exact ih.trans (inc e)
    exact (lt_irrefl _) (hpath h)
  intro n
  apply (F2.morse_homology C (cone_complex ho) M hm hacy (n+1) ?_).1 n (by omega)
  intro s hs
  obtain ⟨hC,hn⟩ := Finset.mem_filter.mp hs
  have hpair := hn (edge (s.erase p)) (Finset.mem_image_of_mem _ (cone_mem.mp hC))
  by_cases hp : p ∈ s
  · exact (hpair.2 (Finset.insert_erase hp)).elim
  · exact (hpair.1 (Finset.erase_eq_of_notMem hp)).elim

theorem cone_new_faces {V : Type} [LinearOrder V] [Fintype V] {p : V} {X O : Finset (Finset V)}
    (hf : ∀ s ∈ X, p ∉ s) :
    (X ∪ coneFaces p O) \ coneFaces p O = X \ O := by
  ext s
  simp only [Finset.mem_sdiff,Finset.mem_union,cone_mem]
  constructor
  · rintro ⟨hs | hs,hn⟩
    · exact ⟨hs,by rwa [Finset.erase_eq_of_notMem (hf s hs)] at hn⟩
    · exact False.elim (hn hs)
  · rintro ⟨hs,hn⟩
    exact ⟨Or.inl hs,by rwa [Finset.erase_eq_of_notMem (hf s hs)]⟩

theorem acyclic_join_left {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} (hX : IsComplex X) (hY : IsComplex Y)
    (hx : Acyclic X) : Acyclic (F16.join X Y) := by
  intro n
  exact F5.join_vanish X Y (n+1) (-1) hX hY (fun i _ => hx i)
    (fun i hi => homology_below_neg_one Y i hi) n (by omega)

theorem acyclic_join_right {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} (hX : IsComplex X) (hY : IsComplex Y)
    (hy : Acyclic Y) : Acyclic (F16.join X Y) := by
  intro n
  exact F5.join_vanish X Y (-1) (n+1) hX hY (fun i hi => homology_below_neg_one X i hi)
    (fun i _ => hy i) n (by omega)

theorem join_old_acyclic {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
    {X C : Finset (Finset V)} {Y D : Finset (Finset W)}
    (hX : IsComplex X) (hY : IsComplex Y) (hC : IsComplex C) (hD : IsComplex D)
    (hCX : C ⊆ X) (hDY : D ⊆ Y) (hc : Acyclic C) (hd : Acyclic D) :
    Acyclic (F16.join C Y ∪ F16.join X D) := by
  classical
  apply acyclic_union (F2.JoinChain.isComplex_join C Y hC hY) (F2.JoinChain.isComplex_join X D hX hD)
    (acyclic_join_left hC hY hc) (acyclic_join_right hX hD hd)
  have he : F2.join C Y ∩ F2.join X D = F2.join C D := by
    ext t
    simp only [Finset.mem_inter,F2.JoinChain.mem_join]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,hDY h.2⟩,hCX h.1,h.2⟩⟩
  change Acyclic (F2.join C Y ∩ F2.join X D)
  rw [he]
  exact acyclic_join_left hC hD hc

/-- A two-factor product attachment has exactly the joins of the new faces of
its two factors, including the case of a void old part. -/
theorem product_new_faces {V W : Type} [LinearOrder V] [LinearOrder W]
    (U O : Finset (Finset V)) (P D : Finset (Finset W)) :
    F16.join U P \ (F16.join O P ∪ F16.join U D) = F16.join (U \ O) (P \ D) := by
  classical
  change F2.join U P \ (F2.join O P ∪ F2.join U D) = F2.join (U \ O) (P \ D)
  ext t
  simp only [Finset.mem_sdiff, Finset.mem_union, F2.JoinChain.mem_join]
  tauto

def AcyclicOld {V : Type} [LinearOrder V] (C : Finset (Finset V)) : Prop :=
  C = ∅ ∨ IsComplex C ∧ Acyclic C

theorem abs_rel_acyclic_old {V : Type} [LinearOrder V] {X C : Finset (Finset V)}
    (hX : IsComplex X) (hCX : C ⊆ X) (hc : AcyclicOld C) (n : ℤ) :
    Subsingleton (homology X n) ↔ Subsingleton (relHomology X C n) := by
  rcases hc with rfl | ⟨hC,hc⟩
  · change _ ↔ Subsingleton (homology (X \ ∅) n)
    rw [Finset.sdiff_empty]
  · exact rel_vanish_acyclic hX hC hCX hc n

theorem cone_model {V : Type} [LinearOrder V] [Fintype V] (p : V) {X O : Finset (Finset V)}
    (hX : IsComplex X) (hO : O = ∅ ∨ IsComplex O) (hOX : O ⊆ X) (hf : ∀ s ∈ X, p ∉ s)
    {d : ℤ} (hstep : ∀ i < d, Subsingleton (relHomology X O i)) :
    ∃ K C : Finset (Finset V), IsComplex K ∧ C ⊆ K ∧ AcyclicOld C ∧ K \ C = X \ O ∧
      ∀ i < d, Subsingleton (homology K i) := by
  rcases hO with rfl | hO
  · refine ⟨X,∅,hX,Finset.empty_subset _,Or.inl rfl,rfl,fun i hi => ?_⟩
    exact (abs_rel_acyclic_old hX (Finset.empty_subset _) (Or.inl rfl) i).2 (hstep i hi)
  · let C := coneFaces p O
    have hC : IsComplex C := cone_complex hO
    have hac : AcyclicOld C := Or.inr ⟨hC,cone_acyclic p O hO (fun s hs => hf s (hOX hs))⟩
    have hK := union_complex hX hC
    have he : (X ∪ C) \ C = X \ O := cone_new_faces hf
    refine ⟨X ∪ C,C,hK,Finset.subset_union_right,hac,he,fun i hi => ?_⟩
    apply (abs_rel_acyclic_old hK Finset.subset_union_right hac i).2
    change Subsingleton (homology ((X ∪ C) \ C) i)
    rw [he]
    exact hstep i hi

theorem product_old {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
    {X C : Finset (Finset V)} {Y D : Finset (Finset W)} (hX : IsComplex X) (hY : IsComplex Y)
    (hCX : C ⊆ X) (hDY : D ⊆ Y) (hc : AcyclicOld C) (hd : AcyclicOld D) :
    AcyclicOld (F16.join C Y ∪ F16.join X D) := by
  rcases hc with rfl | ⟨hC,hc⟩ <;> rcases hd with rfl | ⟨hD,hd⟩
  · left
    simp [F16.join]
  · have he : F16.join (∅ : Finset (Finset V)) Y = ∅ := by simp [F16.join]
    rw [he,Finset.empty_union]
    exact Or.inr ⟨F2.isComplex_join X D hX hD,acyclic_join_right hX hD hd⟩
  · have he : F16.join X (∅ : Finset (Finset W)) = ∅ := by simp [F16.join]
    rw [he,Finset.union_empty]
    exact Or.inr ⟨F2.isComplex_join C Y hC hY,acyclic_join_left hC hY hc⟩
  · exact Or.inr ⟨union_complex (F2.isComplex_join C Y hC hY) (F2.isComplex_join X D hX hD),
      join_old_acyclic hX hY hC hD hCX hDY hc hd⟩

/-- Lower vanishing of the relative product step on finite label sets with a
spare cone vertex in each. The two old parts can be void independently. -/
theorem product_step_below {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
    (p : V) (r : W) {X O : Finset (Finset V)} {Y D : Finset (Finset W)}
    (hX : IsComplex X) (hY : IsComplex Y) (hO : O = ∅ ∨ IsComplex O) (hD : D = ∅ ∨ IsComplex D)
    (hOX : O ⊆ X) (hDY : D ⊆ Y) (hf : ∀ s ∈ X, p ∉ s) (hg : ∀ t ∈ Y, r ∉ t)
    {a b : ℤ} (hx : ∀ i < a, Subsingleton (relHomology X O i)) (hy : ∀ j < b, Subsingleton (relHomology Y D j))
    (n : ℤ) (hn : n < a+b+1) :
    Subsingleton (relHomology (F16.join X Y) (F16.join O Y ∪ F16.join X D) n) := by
  obtain ⟨X',C,hX',hCX,hc,he,hx'⟩ := cone_model p hX hO hOX hf hx
  obtain ⟨Y',E,hY',hEY,hd,he',hy'⟩ := cone_model r hY hD hDY hg hy
  have hsub : F16.join C Y' ∪ F16.join X' E ⊆ F16.join X' Y' := by
    intro t ht
    apply (F2.JoinChain.mem_join _ _ _).mpr
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨hs,hk⟩ := (F2.JoinChain.mem_join _ _ _).mp ht
      exact ⟨hCX hs,hk⟩
    · obtain ⟨hs,hk⟩ := (F2.JoinChain.mem_join _ _ _).mp ht
      exact ⟨hs,hEY hk⟩
  have h := (abs_rel_acyclic_old (F2.isComplex_join _ _ hX' hY') hsub (product_old hX' hY' hCX hEY hc hd) n).1
    (F5.join_vanish X' Y' a b hX' hY' hx' hy' n hn)
  change Subsingleton (homology (F16.join X' Y' \ (F16.join C Y' ∪ F16.join X' E)) n) at h
  change Subsingleton (homology (F16.join X Y \ (F16.join O Y ∪ F16.join X D)) n)
  rw [product_new_faces,he,he'] at h
  rwa [product_new_faces]

/-- Trivial fixed space in normal form forces the full left parabolic. -/
theorem full_parabolic_of_fixPlus (hnf : IsNF Q L u 1) (he : FixTriv Q u 1 1) :
    L = Finset.univ := by
  classical
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hi
  have hgen : ∀ j ∈ L, grp Q (Q.cs.simple j) (ω i) = ω i := by
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,hω i j,if_neg hji]
    simp
  have hd : dlin Q (1 : Equiv.Perm Q.B) (ω i) = ω i := by
    change Finsupp.mapDomain id _ = _
    rw [Finsupp.mapDomain_id]
  have hzero := he (ω i) (by simpa only [one_smul] using (hnf.2.2 _).2 ⟨hgen,hd⟩)
  have hh := hω i i
  rw [hzero] at hh
  simpa using hh

/-- At full left parabolic the unique block is the entire piece, with void old part. -/
theorem single_block (hfull : L = Finset.univ) (ho : IsBlockOrder Q L tb) :
    Ublk Q F u 1 L b = piece Q (some F) u 1 ∧ Oblk Q F u 1 L tb b = ∅ := by
  classical
  subst L
  have hP : parabolic Q.cs (↑(Finset.univ : Finset Q.B)) = ⊤ := by
    rw [Finset.coe_univ,F16.Glue.parabolic_univ]
  constructor
  · ext σ
    constructor
    · exact fun hs => (Finset.mem_filter.mp hs).1
    · intro hs
      obtain ⟨f,hf,w,hw⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mp (cpf_union Q F u hs)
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

theorem fixed_conj (g w : Q.G) (x : Q.B →₀ ℝ) :
    vec Q (w⁻¹*g*w) x = x ↔ vec Q g (vec Q w x) = vec Q w x := by
  rw [mul_assoc,vec_mul,vec_mul]
  constructor
  · intro h
    calc
      vec Q g (vec Q w x) = vec Q w (vec Q w⁻¹ (vec Q g (vec Q w x))) :=
        (F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w _).symm
      _ = vec Q w x := congrArg (vec Q w) h
  · intro h
    rw [h,vec_inv]

/-- A component is put in normal form by moving its transverse vector into
the closed dominant chamber. The same parabolic is the stabilizer used to
index its blocks. -/
theorem normalize_at_vector (v : Q.G) (q : Q.B →₀ ℝ) (hv : vec Q v q = q)
    (hfix : ∀ x, vec Q v x = x → ∀ g : Q.G, vec Q g q = q → vec Q g x = x) :
    ∃ w : Q.G, ∃ S : Finset Q.B,
      IsNF Q S (w*v*w⁻¹) 1 ∧
      (∀ g : Q.G, g ∈ parabolic Q.cs ↑S ↔ vec Q (w⁻¹*g*w) q = q) := by
  classical
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs q
  let S := (F9.wallIndices Q.M (vec Q w q)).toFinset
  have hstab (g : Q.G) : g ∈ parabolic Q.cs ↑S ↔ vec Q g (vec Q w q) = vec Q w q := by
    have h := F9.Glue.fix_iff_mem_parabolic Q.cs hw g
    change g ∈ F9.parabolic Q.cs (↑S) ↔ _
    rw [show (↑S : Set Q.B) = F9.wallIndices Q.M (vec Q w q) by simp [S]]
    exact h.symm
  have hv' : w*v*w⁻¹ ∈ parabolic Q.cs ↑S := by
    apply (hstab _).2
    rw [mul_assoc,vec_mul,vec_mul,vec_inv,hv]
  refine ⟨w,S,⟨fun _ => Iff.rfl,hv',?_⟩,fun g => (hstab g).trans (fixed_conj Q g w q).symm⟩
  intro x
  have hd : dlin Q (1 : Equiv.Perm Q.B) x = x := by
    change Finsupp.mapDomain id x = x
    rw [Finsupp.mapDomain_id]
  change vec Q (w*v*w⁻¹) (dlin Q 1 x) = x ↔ _
  rw [hd]
  constructor
  · intro h
    refine ⟨?_,rfl⟩
    have hx : vec Q v (vec Q w⁻¹ x) = vec Q w⁻¹ x :=
      (fixed_conj Q v w⁻¹ x).1 (by simpa only [inv_inv] using h)
    intro i hi
    let g := Q.cs.simple i
    have hg : g ∈ parabolic Q.cs ↑S :=
      Subgroup.subset_closure ⟨i,hi,rfl⟩
    have hh := hfix _ hx (w⁻¹*g*w) ((fixed_conj Q g w q).2 ((hstab g).1 hg))
    have hwx : vec Q w (vec Q w⁻¹ x) = x :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
    simpa only [hwx] using (fixed_conj Q g w (vec Q w⁻¹ x)).1 hh
  · rintro ⟨hs,_⟩
    exact parabolic_fixes Q S hs hv'

/-- Transfer the fixed-space condition from the parent to a component through
its linear inclusion and the stabilizer of the restricted transverse vector. -/
theorem normalize_component (hnf : IsNF Q L u 1) (C : CoxFactor)
    (v : C.G) (q : C.B →₀ ℝ) (hv : vec C v q = q)
    (j : (C.B →₀ ℝ) → (Q.B →₀ ℝ)) (hj : Function.Injective j)
    (ι : C.G →* Q.G) (ha : ∀ g x, j (vec C g x) = vec Q (ι g) (j x))
    (hu : ∀ x, j (vec C v x) = vec Q u (j x))
    (hs : ∀ g, vec C g q = q → ι g ∈ parabolic Q.cs ↑L) :
    ∃ w : C.G, ∃ S : Finset C.B, IsNF C S (w*v*w⁻¹) 1 ∧
      (∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ vec C (w⁻¹*g*w) q = q) := by
  apply normalize_at_vector C v q hv
  intro x hx g hg
  have h : pLin Q u 1 (j x) = j x := by
    change vec Q u (Finsupp.mapDomain id (j x)) = _
    rw [Finsupp.mapDomain_id,← hu,hx]
  apply hj
  rw [ha]
  exact parabolic_fixes Q L ((hnf.2.2 _).1 h).1 (hs g hg)

theorem eq_of_pairings (x y : Q.B →₀ ℝ) (h : ∀ a, form Q a x = form Q a y) : x = y := by
  by_contra hn
  have hp := F8.geometricForm_pos Q.cs (x-y) (sub_ne_zero.mpr hn)
  change 0 < form Q (x-y) (x-y) at hp
  rw [map_sub,h (x-y),sub_self] at hp
  exact (lt_irrefl _ hp)

/-- Represent restriction of the ambient transverse functional by a vector
in the geometric representation of the component. -/
theorem restricted_vector (C : CoxFactor) (j : (C.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (E : Q.B →₀ ℝ) :
    ∃ q : C.B →₀ ℝ, ∀ a, form C a q = form Q (j a) E := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights C.cs
  let q := ∑ i, form Q (j (simpleRoot i)) E • ω i
  have hq (k : C.B) : form C (simpleRoot k) q = form Q (j (simpleRoot k)) E := by
    dsimp only [q]
    rw [map_sum]
    simp [form,hw,smul_eq_mul]
  refine ⟨q,fun a => ?_⟩
  change F8.CoxeterMatrix.geometricForm C.M a q = _
  rw [F8.CH.form_eq_sum]
  conv_rhs => rw [← Finsupp.sum_single a]
  unfold Finsupp.sum
  rw [map_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change a k * form C (simpleRoot k) q = form Q (j (Finsupp.single k (a k))) E
  rw [hq,← Finsupp.smul_single_one,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

/-- If the simple reflections move vectors only inside the component
subspace, then so does its entire embedded group. -/
theorem displacement (C : CoxFactor) (ι : C.G →* Q.G) (D : Submodule ℝ (Q.B →₀ ℝ))
    (h : ∀ i E, vec Q (ι (C.cs.simple i)) E - E ∈ D) (g : C.G) :
    ∀ E, vec Q (ι g) E - E ∈ D := by
  have hg : g ∈ Subgroup.closure (Set.range C.cs.simple) := by
    rw [C.cs.subgroup_closure_range_simple]; trivial
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact h i
  | one => intro E; simp [vec,grp]
  | mul a b _ _ ha hb =>
    intro E
    rw [map_mul,vec_mul]
    convert D.add_mem (ha (vec Q (ι b) E)) (hb E) using 1 <;> abel
  | inv a _ ha =>
    intro E
    rw [map_inv]
    have he := D.neg_mem (ha (vec Q (ι a)⁻¹ E))
    have hinv : vec Q (ι a) (vec Q (ι a)⁻¹ E) = E :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs _ _
    simpa only [hinv,neg_sub] using he

/-- Restriction of normal form to an irreducible component, including a
dominant choice of base frame and the induced parabolic subgroup. -/
theorem restricted_normal_form (hnf : IsNF Q L u 1) (C : CoxFactor) (v : C.G)
    (j : (C.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (hj : Function.Injective j)
    (ι : C.G →* Q.G) (ha : ∀ g x, j (vec C g x) = vec Q (ι g) (j x))
    (hu : ∀ x, j (vec C v x) = vec Q u (j x))
    (hdisp : ∀ i E, vec Q (ι (C.cs.simple i)) E - E ∈ j.range) :
    ∃ w : C.G, ∃ S : Finset C.B, IsNF C S (w*v*w⁻¹) 1 ∧
      ∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ ι (w⁻¹*g*w) ∈ parabolic Q.cs ↑L := by
  classical
  obtain ⟨E,_hdom,hE⟩ := parabolic_vector Q L
  obtain ⟨q,hq⟩ := restricted_vector Q C j E
  have he := (hE u).2 hnf.2.1
  have hf (g : C.G) : vec C g q = q ↔ ι g ∈ parabolic Q.cs ↑L := by
    rw [← hE]
    have h (a : C.B →₀ ℝ) : form C a (vec C g q) = form Q (j a) (vec Q (ι g) E) := by
      rw [← form_move,hq,ha,map_inv,form_move]
    constructor
    · intro hg
      let t := vec Q (ι g) E - E
      obtain ⟨a,hat⟩ := displacement Q C ι j.range hdisp g E
      change j a = t at hat
      by_contra hn
      have hpos := F8.geometricForm_pos Q.cs t (sub_ne_zero.mpr hn)
      change 0 < form Q t (vec Q (ι g) E - E) at hpos
      rw [← hat,map_sub,← h,hg,hq,sub_self] at hpos
      exact (lt_irrefl _ hpos)
    · intro hg
      exact eq_of_pairings C _ _ (fun a => by rw [h,hg,hq])
  have hv : vec C v q = q := by
    apply eq_of_pairings C
    intro a
    have ht := hu (vec C v⁻¹ a)
    rw [show vec C v (vec C v⁻¹ a) = a from
      F16.Glue.geometricRepresentation_apply_inv_apply C.cs v a] at ht
    calc
      form C a (vec C v q) = form C (vec C v⁻¹ a) q := (form_move C v a q).symm
      _ = form Q (j (vec C v⁻¹ a)) E := hq _
      _ = form Q (vec Q u (j (vec C v⁻¹ a))) (vec Q u E) :=
        (F16.Glue.geometricForm_geometricRepresentation Q.cs u _ _).symm
      _ = form C a q := by rw [he,← ht,hq]
  obtain ⟨w,S,hn,hs⟩ := normalize_component Q u L hnf C v q hv j hj ι ha hu (fun g h => (hf g).1 h)
  exact ⟨w,S,hn,fun g => (hs g).trans (hf _)⟩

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

/-- The change of an ambient vector under the parabolic action is the
extension by zero of the change of its orthogonal projection. -/
theorem projected_displacement (C : CoxFactor) (e : C.B → Q.B)
    (hM : ∀ i j, C.M i j = Q.M (e i) (e j)) (ι : C.G →* Q.G)
    (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i))
    (q : Q.B →₀ ℝ) (y : C.B →₀ ℝ)
    (hy : ∀ k, form Q (simpleRoot (e k)) q = form C (simpleRoot k) y) (g : C.G) :
    vec Q (ι g) q - q = Finsupp.mapDomain e (vec C g y - y) := by
  let j := Finsupp.lmapDomain ℝ ℝ e
  let n := q - j y
  have hn (k : C.B) : form Q (simpleRoot (e k)) n = 0 := by
    dsimp only [n]
    rw [map_sub,hy]
    change _ - F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (e k)) (Finsupp.mapDomain e y) = 0
    rw [F49.BaseApi.form_mapDomain e hM,sub_self]
  have hf : vec Q (ι g) n = n := F49.BaseApi.transport_fix Q.cs C.cs e ι hi n hn g
  have ht : vec Q (ι g) (j y) = j (vec C g y) := F49.BaseApi.transport_apply Q.cs C.cs e hM ι hi g y
  change vec Q (ι g) q - q = j (vec C g y - y)
  have hde : q = j y + n := by dsimp [n]; abel
  calc
    _ = vec Q (ι g) (j y + n) - (j y + n) := congrArg (fun a => vec Q (ι g) a - a) hde
    _ = _ := by
      change grp Q (ι g) (j y + n) - (j y + n) = _
      rw [map_add,show grp Q (ι g) (j y) = j (vec C g y) from ht,
        show grp Q (ι g) n = n from hf,map_sub j]
      abel

/-- On a component, the pointwise stabilizer of an embedded frame label is
the pointwise stabilizer of its parabolic label. -/
theorem projected_label_fixer (C : CoxFactor) (e : C.B → Q.B) (he : Function.Injective e)
    (hM : ∀ i j, C.M i j = Q.M (e i) (e j)) (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i))
    (ι : C.G →* Q.G) (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i))
    (a : C.B →₀ ℝ) (g : C.G) :
    vec Q (ι g) (lam Q (Finsupp.mapDomain e a)) = lam Q (Finsupp.mapDomain e a) ↔
      vec C g (lam C a) = lam C a := by
  have hh := projected_displacement Q C e hM ι hi (lam Q (Finsupp.mapDomain e a)) (lam C a)
    (fun k => by rw [form_label,form_label,hc,Finsupp.mapDomain_apply_of_injective he]) g
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply Finsupp.mapDomain_injective he
    rw [← hh,h,sub_self,Finsupp.mapDomain_zero]
  · intro h
    apply sub_eq_zero.mp
    rw [hh,h,sub_self,Finsupp.mapDomain_zero]

/-- The coordinatewise inequality detecting a new face restricts to the
component and is an equality on all omitted coordinates. -/
theorem projected_coordinates (C : CoxFactor) (e : C.B → Q.B) (he : Function.Injective e)
    (hM : ∀ i j, C.M i j = Q.M (e i) (e j)) (ι : C.G →* Q.G)
    (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i))
    (q : Q.B →₀ ℝ) (y : C.B →₀ ℝ)
    (hy : ∀ k, form Q (simpleRoot (e k)) q = form C (simpleRoot k) y) (g : C.G) :
    (∀ k, (vec Q (ι g) q) k ≤ q k) ↔ ∀ k, (vec C g y) k ≤ y k := by
  have hh := projected_displacement Q C e hM ι hi q y hy g
  have h (k : C.B) := congrArg (fun x : Q.B →₀ ℝ => x (e k)) hh
  simp only [Finsupp.sub_apply,Finsupp.mapDomain_apply_of_injective he] at h
  constructor
  · intro hle k
    exact sub_nonpos.mp ((h k) ▸ sub_nonpos.mpr (hle (e k)))
  · intro hle k
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i,rfl⟩ := hk
      exact sub_nonpos.mp ((h i).symm ▸ sub_nonpos.mpr (hle i))
    · have hz := congrArg (fun x : Q.B →₀ ℝ => x k) hh
      change (vec Q (ι g) q) k - q k = (Finsupp.mapDomain e (vec C g y - y)) k at hz
      rw [Finsupp.mapDomain_of_notMem_range _ _ (show k ∉ Set.range e from hk)] at hz
      exact sub_nonpos.mp hz.le

/-- Linear orthogonal projection to a component. On the translated link
this is exactly the point coordinate of the canonical CPF map. -/
theorem component_projection (C : CoxFactor) (e : C.B → Q.B) (he : Function.Injective e)
    (hM : ∀ i j, C.M i j = Q.M (e i) (e j)) (ι : C.G →* Q.G)
    (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i)) :
    ∃ P : (Q.B →₀ ℝ) →ₗ[ℝ] (C.B →₀ ℝ),
      (∀ x k, form C (simpleRoot k) (P x) = form Q (simpleRoot (e k)) x) ∧
      (∀ x, P (Finsupp.mapDomain e x) = x) ∧
      (∀ g x, P (vec Q (ι g) x) = vec C g (P x)) ∧
      ∀ (I : Finset Q.B) (c : Bool) (x : CPFVtx Q.B),
        (F58.psiJ0 Q.cs e I c x).pt =
          P (vec Q (if c then 1 else (I.toList.map Q.cs.simple).prod) x.pt) := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights C.cs
  let P : (Q.B →₀ ℝ) →ₗ[ℝ] (C.B →₀ ℝ) :=
    ∑ i, (form Q (simpleRoot (e i))).smulRight (ω i)
  have hp (x : Q.B →₀ ℝ) (k : C.B) : form C (simpleRoot k) (P x) = form Q (simpleRoot (e k)) x := by
    simp [P,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,form,hw]
  have hid (x : C.B →₀ ℝ) : P (Finsupp.mapDomain e x) = x := by
    apply eq_of_pairings C
    intro a
    change F8.CoxeterMatrix.geometricForm C.M a _ = F8.CoxeterMatrix.geometricForm C.M a _
    rw [F8.CH.form_eq_sum,F8.CH.form_eq_sum (M := C.M) a x]
    apply Finset.sum_congr rfl
    intro k _
    change a k * form C (simpleRoot k) _ = _
    rw [hp,F49.BaseApi.form_mapDomain e hM]
    rfl
  refine ⟨P,hp,hid,?_,?_⟩
  · intro g x
    have h := congrArg P (projected_displacement Q C e hM ι hi x (P x) (fun k => (hp x k).symm) g)
    rw [map_sub,hid] at h
    simpa only [sub_add_cancel] using congrArg (fun t => t + P x) h
  · intro I c x
    apply F58.ProjApi.psi_pt Q.cs e he
    intro k
    change form Q (simpleRoot (e k)) (_ - _) = 0
    rw [map_sub,F49.BaseApi.form_mapDomain e hM,hp]
    exact sub_self _

/-- Normal form and the left cosets for a standard component inside a
translated parabolic, in the coordinates of its Coxeter matrix. -/
theorem parabolic_component_nf (hnf : IsNF Q L u 1) (C : CoxFactor) (e : C.B → Q.B)
    (hein : Function.Injective e) (hM : ∀ i j, C.M i j = Q.M (e i) (e j))
    (ι : C.G →* Q.G) (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i)) (z : Q.G) (v : C.G)
    (hv : ∀ a, vec Q (z⁻¹*u*z) (Finsupp.mapDomain e a) = Finsupp.mapDomain e (vec C v a)) :
    ∃ w : C.G, ∃ S : Finset C.B, IsNF C S (w*v*w⁻¹) 1 ∧
      ∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ z * ι (w⁻¹*g*w) * z⁻¹ ∈ parabolic Q.cs ↑L := by
  let j := (grp Q z).comp (Finsupp.lmapDomain ℝ ℝ e)
  let f := (MulAut.conj z).toMonoidHom.comp ι
  have hj : Function.Injective j := (F16.Glue.geometricRepresentation_apply_injective Q.cs z).comp
    (Finsupp.mapDomain_injective hein)
  have cancel (g : Q.G) (a : Q.B →₀ ℝ) :
      vec Q (z*g*z⁻¹) (vec Q z a) = vec Q z (vec Q g a) := by
    rw [mul_assoc,vec_mul,vec_mul,vec_inv]
  have ha (g : C.G) (a : C.B →₀ ℝ) : j (vec C g a) = vec Q (f g) (j a) := by
    change vec Q z _ = vec Q (z*ι g*z⁻¹) (vec Q z _)
    rw [cancel]
    exact congrArg (vec Q z) (F49.BaseApi.transport_apply Q.cs C.cs e hM ι hi g a).symm
  have hu (a : C.B →₀ ℝ) : j (vec C v a) = vec Q u (j a) := by
    change vec Q z (Finsupp.mapDomain e (vec C v a)) = vec Q u (vec Q z _)
    rw [← hv,← vec_mul,← vec_mul,show z*(z⁻¹*u*z) = u*z by group] <;> rfl
  have hd (i : C.B) (E : Q.B →₀ ℝ) : vec Q (f (C.cs.simple i)) E - E ∈ j.range := by
    let H := vec Q z⁻¹ E
    let c := -(2 * form Q (simpleRoot (e i)) H)
    refine ⟨c • simpleRoot i,?_⟩
    change vec Q z (Finsupp.mapDomain e (c • simpleRoot i)) = vec Q (z*ι (C.cs.simple i)*z⁻¹) E - E
    rw [hi,mul_assoc,vec_mul,vec_mul]
    change vec Q z (Finsupp.mapDomain e (c • simpleRoot i)) = vec Q z (vec Q (Q.cs.simple (e i)) H) - E
    have hroot : Finsupp.mapDomain e (c • simpleRoot i) = c • simpleRoot (e i) := by
      change Finsupp.lmapDomain ℝ ℝ e (c • simpleRoot i) = _
      rw [map_smul]
      exact congrArg (c • ·) (F58.XjApi.simpleRoot_mapDomain e i).symm
    have hh : vec Q z H = E := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z E
    rw [hroot,show vec Q (Q.cs.simple (e i)) H = H - (2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i) from
      F16.Glue.geometricRepresentation_simple_apply Q.cs _ _,show vec Q z (H - (2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) =
      vec Q z H - vec Q z ((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) from map_sub _ _ _,hh]
    dsimp only [c]
    rw [neg_smul,show vec Q z (-((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i))) =
      -vec Q z ((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) from map_neg _ _]
    abel
  exact restricted_normal_form Q u L hnf C v j hj f ha hu hd

/-- The N-free block step of a mixed factor, at any allowed rank. -/
theorem mixed_nfree_step (hnf : IsNF Q L u 1) (hm : Mixed Q u 1) {n : ℕ}
    (hrank : Fintype.card Q.B ≤ n) (hc : CoreUntwUpTo n) (ho : IsBlockOrder Q L tb)
    (hz : IsBlockMin Q L b z) (hA : Ablk Q F u 1 L b = ∅) : CoreAt Q F u 1 L tb b := by
  classical
  by_cases hJ : JDescent Q F 1 z
  · have hstep := descent_step_of_nonempty_old Q F u L tb b z ho hz hA hJ (by
      intro σ hs _
      apply B_old_of_J_descent Q F u L tb b z hnf ho hz hJ
      rwa [(nfree_pairs Q F u L tb b hA).1])
    obtain ⟨hM,hO⟩ := nfree_pairs Q F u L tb b hA
    simpa only [CoreAt,hM,hO,hA,Finset.card_empty,Nat.cast_zero,sub_zero] using hstep
  · exact hc Q F u L hrank hnf hm tb ho b z hz ⟨hA,hJ⟩ trivial

/-- A factor step at an N-free block. The exceptional inputs are needed
only for a unique block with trivial plus space or a first block with
trivial minus space. -/
theorem nfree_factor_step (hnf : IsNF Q L u 1) {n : ℕ} (hrank : Fintype.card Q.B ≤ n)
    (hc : CoreUntwUpTo n) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (hA : Ablk Q F u 1 L b = ∅)
    (hplus : FixTriv Q u 1 1 → LowerVanishing (piece Q (some F) u 1))
    (hminus : FixTriv Q u 1 (-1) → (¬ ∃ b', tb b' < tb b) → dim (piece Q (some F) u 1) ≤ -1) :
    CoreAt Q F u 1 L tb b := by
  classical
  by_cases hm : Mixed Q u 1
  · exact mixed_nfree_step Q F u L tb b z hnf hm hrank hc ho hz hA
  unfold CoreAt
  apply (step_iff_below _ _ _ ?_).2
  · by_cases hp : FixTriv Q u 1 1
    · obtain ⟨hU,hO⟩ := single_block Q F u L tb b (full_parabolic_of_fixPlus Q u L hnf hp) ho
      rw [hU,hO]
      intro i hi
      change Subsingleton (homology (piece Q (some F) u 1 \ ∅) i)
      simpa only [Finset.sdiff_empty] using hplus hp i hi
    · have hn : FixTriv Q u 1 (-1) := by by_contra hx; exact hm ⟨hp,hx⟩
      by_cases he : ∃ b', tb b' < tb b
      · have hO : Oblk Q F u 1 L tb b = Ublk Q F u 1 L b := by
          ext τ
          refine ⟨fun h => (Finset.mem_filter.mp h).1, fun ht => Finset.mem_filter.mpr ⟨ht,?_⟩⟩
          have hτ := ht
          rw [nfree_block_of_fixMinus Q F u L b hn hA,Finset.mem_singleton] at hτ
          subst τ
          exact empty_old Q F u L tb b he ht
        rw [hO]
        exact fun i hi => (equal_step _ (dim (piece Q (some F) u 1))).1 i hi.ne
      · exact fun i hi => homology_below_neg_one _ i (hi.trans_le (hminus hn he))
  · intro τ ht
    have h := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mp ht).1
    unfold dim
    omega

/-- On every sheet containing the negative simplex, the conjugated element
belongs to the standard parabolic on the remaining types. -/
theorem element_in_complement (hnf : IsNF Q L u 1) {s : Q.G}
    (hs : InSheet Q s (Ablk Q F u 1 L b)) :
    (s*cw Q)⁻¹*u*(s*cw Q) ∈ parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ := by
  classical
  let w := s⁻¹*u*s
  have hw : w ∈ stabF Q.cs ((negativeTypes Q F u L b).image (standardNegative Q)) := by
    apply (in_stab_negative Q).2
    intro i hi
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
    have hpt := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b) a ha x hx
    change grp Q u (Finsupp.mapDomain id x.pt) = x.pt at hpt
    rw [Finsupp.mapDomain_id,hs a ha x hx,hr] at hpt
    change vec Q (s⁻¹*u*s) _ = _
    rw [mul_assoc,vec_mul,vec_mul,show vec Q u (vec Q s (xv Q.chi (-simpleRoot i))) = vec Q s _ from hpt,vec_inv]
  rw [negative_stabilizer,F49.OptStab.mem_map_conj] at hw
  simpa only [w,mul_inv_rev,mul_assoc] using hw

/-- Existence of the restricted Coxeter system with inherited colours and an
injective inclusion onto the type-complement parabolic. -/
theorem restrict_types (I : Finset Q.B) :
    let C := Finset.univ \ I
    ∃ (G : Type) (_ : Group G) (M : CoxeterMatrix C) (cs : CoxeterSystem M G)
      (χ : Bicolouring cs) (ι : G →* Q.G),
      (∀ i j, M i j = Q.M i.val j.val) ∧ (∀ i, χ.colour i = Q.chi.colour i.val) ∧
      (∀ i, ι (cs.simple i) = Q.cs.simple i.val) ∧ Function.Injective ι ∧
      ι.range = parabolic Q.cs (↑I)ᶜ := by
  classical
  let C : Finset Q.B := Finset.univ \ I
  obtain ⟨G,inst,M,cs,ι,hM,hs,hinj⟩ := F53.EmbApi.restrict_embed Q.cs C
  let χ : Bicolouring cs :=
    { colour := fun i => Q.chi.colour i.val
      comm := fun i j h => by
        change cs.simple i * cs.simple j = cs.simple j * cs.simple i
        apply hinj
        rw [map_mul,map_mul,hs,hs]
        exact (Q.chi.comm i.val j.val h).eq }
  refine ⟨G,inst,M,cs,χ,ι,hM,fun _ => rfl,hs,hinj,?_⟩
  have he : ι '' Set.range cs.simple = Q.cs.simple '' (↑I : Set Q.B)ᶜ := by
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i.val,(Finset.mem_sdiff.mp i.property).2,(hs i).symm⟩
    · rintro ⟨j,hj,rfl⟩
      let i : C := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact ⟨_,⟨i,rfl⟩,hs i⟩
  change ι.range = Subgroup.closure _
  rw [← he,← MonoidHom.map_closure,cs.subgroup_closure_range_simple,MonoidHom.range_eq_map]

/-- Split an arbitrary restricted Coxeter system into irreducible factors,
with the standard embedding on each factor and an explicit CPF join map. -/
theorem component_presentation {B G : Type} [Fintype B] [DecidableEq B] [Group G] [Finite G]
    {D : CoxeterMatrix B} (cs : CoxeterSystem D G) (χ : Bicolouring cs) :
    ∃ P : ParaPres B G,
      F49.ProdApiAuxBlock.PD cs χ P ∧ Function.Bijective (pelt P) ∧
      rankP P = Fintype.card B ∧
      let f : PVtx P → CPFVtx B := fun x =>
        ⟨Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.root,
         Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.pt⟩
      Set.BijOn f ↑(verts (cpfP P)) ↑(verts (cpf cs χ)) ∧
      (∀ t ⊆ verts (cpfP P), t ∈ cpfP P ↔ t.image f ∈ cpf cs χ) ∧
      (∀ g, ∀ x ∈ verts (cpfP P), f (pact P g x) = act cs (pelt P g) (f x)) := by
  classical
  have hh : stabF cs (∅ : Finset (CPFVtx B)) =
      (parabolic cs (↑(Finset.univ : Finset B))).map (MulAut.conj (1 : G)).toMonoidHom := by
    rw [Finset.coe_univ,F16.Glue.parabolic_univ]
    ext g
    constructor
    · intro _
      exact ⟨g,Subgroup.mem_top _,by simp⟩
    · intro _
      change Finset.image (act cs g) ∅ = ∅
      exact Finset.image_empty _
  obtain ⟨R,hR,hr⟩ := F53.PresApi.pres_core cs χ ∅ 1 Finset.univ hh
  obtain ⟨hg,hm,hc,hin,hcross,hι,_⟩ := hR
  let P : ParaPres B G :=
    { R with
      y := 1
      iota := fun j => (MulAut.conj R.y⁻¹).toMonoidHom.comp (R.iota j) }
  have hg' (j) (i : (P.Q j).B) : P.iota j ((P.Q j).cs.simple i) = cs.simple (P.e j i) := by
    change R.y⁻¹ * R.iota j ((R.Q j).cs.simple i) * (R.y⁻¹)⁻¹ = cs.simple (R.e j i)
    rw [hg]; group
  have hr' : rankP P = Fintype.card B := by simpa only [P,rankP,Finset.card_univ] using hr
  let f := fun p : Σ j, (P.Q j).B => P.e p.1 p.2
  have all : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (show Function.Injective f from hin),Finset.card_univ,
      Finset.card_univ,Fintype.card_sigma]
    exact hr'.ge
  have hsur (i : B) : ∃ p, f p = i := by
    have h : i ∈ Finset.univ.image f := all ▸ Finset.mem_univ _
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    exact ⟨p,hp⟩
  have hcov (i : B) : ∃ j k, P.e j k = i := by
    obtain ⟨⟨j,k⟩,hh⟩ := hsur i
    exact ⟨j,k,hh⟩
  have hp : IsParaPres cs χ ∅ P := by
    refine ⟨?_,hm,hc,hin,hcross,?_,?_⟩
    · intro j i
      change P.iota j _ = (1 : G) * _ * 1⁻¹
      simpa only [one_mul,inv_one,mul_one] using hg' j i
    · intro j
      exact (MulAut.conj R.y⁻¹).injective.comp (hι j)
    · have heq : (⋃ j, Set.range (P.e j)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro i
        obtain ⟨j,k,hk⟩ := hcov i
        exact Set.mem_iUnion.mpr ⟨j,k,hk⟩
      rw [heq]
      simpa only [Finset.coe_univ] using hh
  have hsurG (g : G) : ∃ t, pelt P t = g := by
    change g ∈ Set.range (pelt P)
    rw [F53.Shared.range_pelt cs χ ∅ P hp]
    change Finset.image (act cs g) ∅ = ∅
    exact Finset.image_empty _
  exact ⟨P,⟨hg',hm,hc,hin,hcross,hcov⟩,⟨F53.Shared.pelt_injective cs χ ∅ P hp,hsurG⟩,hr',
    F49.prod_cpf cs χ P hg' hm hc hin hcross hcov⟩

def jColour (F : F16.Refl) : Bool := match F with | .S => false | .SR => true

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
    refine ⟨fixed_N_label Q F u i hi x hr,?_⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).pt = _
    rw [hd]
    cases F with
    | S => rw [Fx,F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨i,hi,hr⟩]; rfl
    | SR => rw [Fx,(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨i,hi,hr⟩]; rfl
  · simp only [if_neg hn]
    refine ⟨?_,(B_partner Q F u x hx hn).1⟩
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

theorem negLabel_embed (C : CoxFactor) (e : C.B → Q.B) (he : Function.Injective e)
    (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i)) (a : C.B →₀ ℝ) :
    negLabel Q F (Finsupp.mapDomain e a) ↔ negLabel C F a := by
  classical
  constructor
  · rintro ⟨i,hi,ha⟩
    have hre : ∃ k, e k = i := by
      by_contra hn
      have hh := congrArg (fun x : Q.B →₀ ℝ => x i) ha
      have hz : (Finsupp.mapDomain e a) i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hn
      simp [hz,simpleRoot] at hh
    obtain ⟨k,rfl⟩ := hre
    refine ⟨k,?_,Finsupp.mapDomain_injective he ?_⟩
    · simpa [InJ,hc] using hi
    · change Finsupp.mapDomain e a = Finsupp.lmapDomain ℝ ℝ e (-simpleRoot k)
      rw [map_neg]; exact ha.trans (congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e k))
  · rintro ⟨k,hk,rfl⟩
    refine ⟨e k,by simpa [InJ,hc] using hk,?_⟩
    change Finsupp.lmapDomain ℝ ℝ e (-simpleRoot k) = -simpleRoot (e k)
    rw [map_neg]; exact congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e k).symm

/-- A linear point map intertwines the reflection on CPF vertices when it
intertwines the group element on points and the opposite-colour product on
root labels. -/
theorem component_vertex_action (C : CoxFactor) (v : C.G) (e : C.B → Q.B) (he : Function.Injective e)
    (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i))
    (j : (C.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
    (hu : ∀ a, j (vec C v a) = vec Q u (j a))
    (hcol : ∀ a, Finsupp.mapDomain e (vec C (C.chi.prod (!(jColour F))) a) =
      vec Q (Q.chi.prod (!(jColour F))) (Finsupp.mapDomain e a))
    (x : CPFVtx C.B) (hx : x ∈ verts (cpf C.cs C.chi))
    (hx' : (⟨Finsupp.mapDomain e x.root,j x.pt⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi)) :
    let y := pieceT C (some F) v 1 x
    (⟨Finsupp.mapDomain e y.root,j y.pt⟩ : CPFVtx Q.B) =
      pieceT Q (some F) u 1 ⟨Finsupp.mapDomain e x.root,j x.pt⟩ := by
  classical
  have h := vertex_formula C F v x hx
  have h' := vertex_formula Q F u _ hx'
  apply F58.ProjApi.cpfvtx_eq
  · rw [h'.1]
    change Finsupp.mapDomain e _ = if negLabel Q F (Finsupp.mapDomain e x.root) then _ else _
    rw [h.1,negLabel_embed Q F C e he hc]
    split <;> first | rfl | exact hcol _
  · rw [h'.2]
    change j _ = if negLabel Q F (Finsupp.mapDomain e x.root) then _ else _
    rw [h.2,negLabel_embed Q F C e he hc]
    split <;> simp only [map_neg,hu]

/-- Restrict a colour product to a component. Simple roots of this colour
outside the component pair to zero with its root space. -/
theorem restrict_colour_product (C : CoxFactor) (e : C.B → Q.B) (he : Function.Injective e)
    (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i)) (hM : ∀ i j, C.M i j = Q.M (e i) (e j))
    (c : Bool) (hout : ∀ k, Q.chi.colour k = c → k ∉ Set.range e →
      ∀ a : C.B →₀ ℝ, form Q (simpleRoot k) (Finsupp.mapDomain e a) = 0) (a : C.B →₀ ℝ) :
    Finsupp.mapDomain e (vec C (C.chi.prod c) a) = vec Q (Q.chi.prod c) (Finsupp.mapDomain e a) := by
  classical
  let j := Finsupp.lmapDomain ℝ ℝ e
  let J := Finset.univ.filter (fun i : C.B => C.chi.colour i = c)
  let K := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = c)
  let f := fun i : Q.B => (2 * form Q (simpleRoot i) (j a)) • simpleRoot i
  have hJK : J.image e ⊆ K := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc k).symm.trans (Finset.mem_filter.mp hk).2⟩
  have hsum : ∑ i ∈ J.image e, f i = ∑ i ∈ K, f i := by
    apply Finset.sum_subset hJK
    intro i hi hn
    have hcol := (Finset.mem_filter.mp hi).2
    have hne : i ∉ Set.range e := by
      rintro ⟨k,rfl⟩
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc k).trans hcol⟩))
    change (2 * form Q (simpleRoot i) (Finsupp.mapDomain e a)) • simpleRoot i = 0
    rw [hout i hcol hne a]; simp
  change j (F16.CoxeterSystem.geometricRepresentation C.cs _ a) =
    F16.CoxeterSystem.geometricRepresentation Q.cs _ (j a)
  rw [F44.Bridge.prod_apply,F44.Bridge.prod_apply,map_sub,map_sum]
  change j a - ∑ i ∈ J, j ((2 * form C (simpleRoot i) a) • simpleRoot i) = j a - ∑ i ∈ K, f i
  rw [← hsum,Finset.sum_image (fun _ _ _ _ h => he h)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [map_smul]
  change _ • Finsupp.mapDomain e (simpleRoot i) = (_ * form Q _ (Finsupp.mapDomain e a)) • _
  rw [← F58.XjApi.simpleRoot_mapDomain,F49.BaseApi.form_mapDomain e hM]

/-- On an ambient link vertex whose label belongs to this component, the
translated CPF projection intertwines the two untwisted reflection actions. -/
theorem projected_vertex_action (C : CoxFactor) (v : C.G) (e : C.B → Q.B) (he : Function.Injective e)
    (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i)) (I : Finset Q.B) (c : Bool) (s : Q.G)
    (P : (Q.B →₀ ℝ) →ₗ[ℝ] (C.B →₀ ℝ))
    (hP : ∀ x : CPFVtx Q.B, (F58.psiJ0 Q.cs e I c x).pt =
      P (vec Q (if c then 1 else (I.toList.map Q.cs.simple).prod) x.pt))
    (hu : ∀ a, let w : Q.G := (if c then 1 else (I.toList.map Q.cs.simple).prod) * s⁻¹
      P (vec Q w (vec Q u a)) = vec C v (P (vec Q w a)))
    (hcol : ∀ a, Finsupp.mapDomain e (vec C (C.chi.prod (!(jColour F))) a) =
      vec Q (Q.chi.prod (!(jColour F))) (Finsupp.mapDomain e a))
    (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    let φ := fun y => F58.psiJ0 Q.cs e I c (act Q.cs s⁻¹ y)
    φ x ∈ verts (cpf C.cs C.chi) → Finsupp.mapDomain e (φ x).root = x.root →
      φ (pieceT Q (some F) u 1 x) = pieceT C (some F) v 1 (φ x) := by
  classical
  intro φ hy hr
  let y := φ x
  let T := pieceT Q (some F) u 1
  let T' := pieceT C (some F) v 1
  let w : Q.G := (if c then 1 else (I.toList.map Q.cs.simple).prod) * s⁻¹
  have H (t : CPFVtx Q.B) : (φ t).pt = P (vec Q w t.pt) := by
    change (F58.psiJ0 _ _ _ _ _).pt = _
    rw [hP]
    change P (vec Q _ (vec Q s⁻¹ t.pt)) = _
    rw [← vec_mul]
  have hq := vertex_formula Q F u x hx
  have hp := vertex_formula C F v y hy
  have hn : negLabel Q F x.root ↔ negLabel C F y.root := by
    rw [← hr]; exact negLabel_embed Q F C e he hc _
  apply F58.ProjApi.cpfvtx_eq
  · apply F58.ProjApi.psi_root Q.cs e he
    change Finsupp.mapDomain e (T' y).root = (T x).root
    rw [hq.1,hp.1]
    by_cases h : negLabel Q F x.root
    · simpa only [if_pos h,if_pos (hn.1 h)] using hr
    · simp only [if_neg h,if_neg (mt hn.2 h)]
      rw [hcol,hr]
  · change (φ (T x)).pt = (T' y).pt
    rw [H,hq.2,hp.2]
    change P (vec Q w (if negLabel Q F x.root then _ else _)) =
      if negLabel C F y.root then _ else _
    have hh : P (vec Q w (vec Q u x.pt)) = vec C v y.pt := by rw [hu,H]
    by_cases h : negLabel Q F x.root
    · simpa only [if_pos h,if_pos (hn.1 h)] using hh
    · simp only [if_neg h,if_neg (mt hn.2 h),vec,map_neg]
      exact congrArg Neg.neg hh

theorem negative_colour {i : Q.B} (hi : i ∈ negativeTypes Q F u L b) :
    Q.chi.colour i = jColour F := by
  classical
  obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
  obtain ⟨j,hj,he⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
  exact (neg_simple_inj Q (he.symm.trans hr)) ▸ hj

theorem canonical_negative {g : Q.G} (hs : InSheet Q g (Ablk Q F u 1 L b)) :
    underlying Q (Ablk Q F u 1 L b) = ((negativeTypes Q F u L b).image (standardNegative Q)).image (act Q.cs g) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,hi,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    have hm := (mem_negativeTypes Q F u L b i).2 ⟨a,ha,x,hx,hr⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem (standardNegative Q) hm,?_⟩
    have hpt := hs a ha x hx
    rw [hr] at hpt
    cases x
    exact congrArg₂ CPFVtx.mk hr.symm hpt.symm
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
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
    (hrange : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ j, e j = i) (hM : ∀ i j, D i j = Q.M (e i) (e j))
    (hc : ∀ i, χ.colour i = Q.chi.colour (e i)) (ι : G →* Q.G) (hι : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))
    (g : Q.G) (hs : InSheet Q g (Ablk Q F u 1 L b)) :
    let I := negativeTypes Q F u L b
    let z := if jColour F then (1 : Q.G) else (I.toList.map Q.cs.simple).prod
    let φ := fun v => F58.psiJ0 Q.cs e I (jColour F) (act Q.cs g⁻¹ v)
    let X := link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b))
    Set.BijOn φ (↑(verts X)) (↑(verts (cpf cs χ))) ∧
    (∀ s ⊆ verts X, s ∈ X ↔ s.image φ ∈ cpf cs χ) ∧
    (∀ v ∈ verts X, Finsupp.mapDomain e (φ v).root = v.root) ∧
    ∀ q : G, ∀ a ∈ aPos cs, φ ⟨Finsupp.mapDomain e a,
        grp Q (g*(z*ι q*z⁻¹)) (xv Q.chi (Finsupp.mapDomain e a))⟩ =
      ⟨a,F16.CoxeterSystem.geometricRepresentation cs q (xv χ a)⟩ := by
  have hcol := fun i hi => negative_colour Q F u L b (i := i) hi
  have h := F58.psi_translate Q.cs Q.chi _ _ hcol cs χ e he hrange hM hc g
  have h' := (F58.psi_equiv Q.cs Q.chi _ _ hcol cs χ e he hrange hM hc ι hι).1
  rw [canonical_negative Q F u L b hs]
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro q a ha
  let v := Finsupp.mapDomain e a
  let I := negativeTypes Q F u L b
  let z : Q.G := if jColour F then 1 else (I.toList.map Q.cs.simple).prod
  have hcancel : act Q.cs g⁻¹ (⟨v, grp Q (g*(z*ι q*z⁻¹)) (xv Q.chi v)⟩ : CPFVtx Q.B) =
      ⟨v, grp Q (z*ι q*z⁻¹) (xv Q.chi v)⟩ := by
    change CPFVtx.mk v (vec Q g⁻¹ (vec Q (g*(z*ι q*z⁻¹)) _)) = _
    rw [vec_mul,vec_inv]
  dsimp only
  rw [hcancel]
  exact h' q a ha

theorem untwisted_T (x : CPFVtx Q.B) :
    pieceT Q (some F) u 1 x = Fx Q.chi F (act Q.cs u x) := by
  have he : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change Fx Q.chi F (act Q.cs u _) = _
  rw [he]

theorem untwisted_maps_face {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (pieceT Q (some F) u 1) ∈ cpf Q.cs Q.chi := by
  have he : pieceT Q (some F) u 1 = Fx Q.chi F ∘ act Q.cs u := funext (untwisted_T Q F u)
  rw [he, ← Finset.image_image]
  exact (F18.isSimpAut_faces _ _ (F16.cpf_isComplex Q.cs Q.chi) (F44.jvtgt Q F).1).1 _ (F16.act_mem_cpf Q.cs Q.chi _ hs u)

theorem untwisted_injOn : Set.InjOn (pieceT Q (some F) u 1) (↑(verts (cpf Q.cs Q.chi))) := by
  intro x hx y hy he
  rw [untwisted_T,untwisted_T] at he
  have hxy := (F44.jvtgt Q F).1.1.injOn (F44.Vert.act_mem_verts Q.cs Q.chi _ hx)
    (F44.Vert.act_mem_verts Q.cs Q.chi _ hy) he
  have hr := congrArg CPFVtx.root hxy
  change x.root = y.root at hr
  have hp := F16.Glue.geometricRepresentation_apply_injective Q.cs u (congrArg CPFVtx.pt hxy)
  cases x; cases y
  exact congrArg₂ CPFVtx.mk hr hp

theorem link_complex {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : IsComplex X) {t : Finset V} (ht : t ∈ X) : IsComplex (link X t) := by
  classical
  constructor
  · exact Finset.mem_filter.mpr ⟨hX.1, by simp, by simpa using ht⟩
  · intro s hs r hrs
    obtain ⟨hs,hd,hu⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hX.2 _ hs _ hrs,hd.mono_left hrs,
      hX.2 _ hu _ (Finset.union_subset_union hrs (Finset.Subset.refl _))⟩

theorem negative_link_maps (hnf : IsNF Q L u 1) :
    let t := underlying Q (Ablk Q F u 1 L b)
    Set.MapsTo (pieceT Q (some F) u 1) (↑(verts (link (cpf Q.cs Q.chi) t))) (↑(verts (link (cpf Q.cs Q.chi) t))) := by
  classical
  dsimp only
  let t := underlying Q (Ablk Q F u 1 L b)
  let T := pieceT Q (some F) u 1
  have ha := negative_face Q F u L b hnf
  have ht : t ∈ cpf Q.cs Q.chi := cpf_union Q F u ha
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
  have h₁ := untwisted_maps_face Q F u hx₁
  have h₂ := untwisted_maps_face Q F u hu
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
  have heq := untwisted_injOn Q F u hy' hv hyx
  exact (Finset.disjoint_singleton_left.mp hd) (heq ▸ hy)

/-- The ambient negative link is an orbit complex on a smaller parabolic
presentation. The CPF vertex map also intertwines the whole parabolic action. -/
theorem smaller_link (hnf : IsNF Q L u 1) :
    let A := Ablk Q F u 1 L b
    let t := underlying Q A
    ∃ (pres : ParaPres Q.B Q.G) (T : PVtx pres → PVtx pres) (φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi t pres ∧ rankP pres + t.card = Fintype.card Q.B ∧
      SimpIso (link (piece Q (some F) u 1) A) (memberK pres T) ∧
      (∀ v ∈ verts (cpfP pres), φ (T v) = pieceT Q (some F) u 1 (φ v)) ∧
      ∀ g, ∀ v ∈ verts (cpfP pres), φ (pact pres g v) = act Q.cs (pelt pres g) (φ v) := by
  classical
  let A := Ablk Q F u 1 L b
  let t := underlying Q A
  have ht : t ∈ cpf Q.cs Q.chi := cpf_union Q F u (negative_face Q F u L b hnf)
  obtain ⟨pres,φ,hpres,hcard,hbij,hface,hact⟩ := F65.face_link_rev Q t ht
  have hp (v) (hv : v ∈ verts (cpfP pres)) : ∃ w ∈ verts (cpfP pres), φ w = pieceT Q (some F) u 1 (φ v) :=
    hbij.surjOn (negative_link_maps Q F u L b hnf (hbij.mapsTo hv))
  let T (v : PVtx pres) := if hv : v ∈ verts (cpfP pres) then Classical.choose (hp v hv) else v
  have hT (v) (hv : v ∈ verts (cpfP pres)) : T v ∈ verts (cpfP pres) ∧ φ (T v) = pieceT Q (some F) u 1 (φ v) := by
    simp only [T,dif_pos hv]
    exact Classical.choose_spec (hp v hv)
  refine ⟨pres,T,φ,hpres,hcard,?_,fun v hv => (hT v hv).2,hact⟩
  rw [negative_link Q F u L b hnf]
  apply F11.Iso.simpIso_symm
  exact F43.orbitC_transport (cpfP pres) (link (cpf Q.cs Q.chi) t) T _ φ (F18.cpfP_isComplex pres)
    (link_complex (F16.cpf_isComplex Q.cs Q.chi) ht) (fun x hx => (hT x hx).1) hbij hface (fun v hv => (hT v hv).2)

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

theorem action_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 x = restrictedAction Q.cs Q.chi u (jColour F) x := by
  classical
  obtain ⟨hr,hp⟩ := vertex_formula Q F u x hx
  have hn : negLabel Q F x.root ↔ colourNegative Q.chi.colour (jColour F) x.root := by
    cases F <;> rfl
  rw [hn] at hr hp
  unfold restrictedAction
  split <;> rename_i h <;> simp only [h,if_true,if_false] at hr hp <;> exact F58.ProjApi.cpfvtx_eq hr hp

noncomputable def factorActions {B G : Type} [Group G] (P : ParaPres B G) (F : F16.Refl)
    (v : ∀ j, (P.Q j).G) (x : PVtx P) : PVtx P :=
  toLex ⟨(ofLex x).1,pieceT (P.Q (ofLex x).1) (some F) (v (ofLex x).1) 1 (ofLex x).2⟩

/-- The restricted action of a reducible parabolic splits into the
untwisted actions on all of its irreducible factors. -/
theorem split_component_vmap {B G : Type} [Fintype B] [Group G] [Finite G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (P : ParaPres B G)
    (h : F49.ProdApiAuxBlock.PD cs χ P) (v : ∀ j, (P.Q j).G) :
    let X := memberK P (factorActions P F v)
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))
    let f := F43.Shared.amap (F49.ProdApi.iotaMap P)
    Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧
      (∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y) := by
  classical
  let m := F49.ProdApi.iotaMap P
  obtain ⟨hm,hfc,_⟩ := F49.prod_cpf cs χ P h.gen h.mat h.col h.inj h.cross h.cov
  let H := F43.Transport.vmap_orbitC (cpfP P) (cpf cs χ) (factorActions P F v)
    (restrictedAction cs χ (pelt P v) (jColour F)) m (F18.cpfP_isComplex P) (F16.cpf_isComplex cs χ)
    (by
      intro x hx
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
      have hy := (F49.ProdApi.mem_verts_cpfP j y).1 hx
      let C := P.Q j
      have hy' := untwisted_maps_face C F (v j) ((F11.Iso.mem_verts _ y).mp hy)
      rw [Finset.image_singleton] at hy'
      exact (F49.ProdApi.mem_verts_cpfP j _).2 ((F11.Iso.mem_verts _ _).mpr hy')
    ) hm hfc (by
      intro x hx
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
      have hy := (F49.ProdApi.mem_verts_cpfP j y).1 hx
      let C := P.Q j
      let e := P.e j
      change CPFVtx.mk (Finsupp.mapDomain e (pieceT C (some F) (v j) 1 y).root)
          (Finsupp.mapDomain e (pieceT C (some F) (v j) 1 y).pt) =
        restrictedAction cs χ (pelt P v) (jColour F)
          ⟨Finsupp.mapDomain e y.root,Finsupp.mapDomain e y.pt⟩
      rw [action_formula C F (v j) y hy]
      unfold restrictedAction
      have hn := colourNegative_map e (h.e_inj j) C.chi.colour χ.colour (h.col j) (jColour F) y.root
      dsimp only
      rw [hn]
      split
      · rw [F49.ProdApiAuxBlock.pelt_act h]
      · rw [F49.ProdApiAuxBlock.prod_block h,F49.ProdApiAuxBlock.pelt_act h]
        apply congrArg (CPFVtx.mk _)
        exact map_neg (Finsupp.lmapDomain ℝ ℝ e) _)
  exact ⟨H.1,H.2.1⟩

theorem split_component_action {B G : Type} [Fintype B] [Group G] [Finite G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (P : ParaPres B G)
    (h : F49.ProdApiAuxBlock.PD cs χ P) (v : ∀ j, (P.Q j).G) :
    SimpIso (memberK P (factorActions P F v))
      (orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))) := by
  obtain ⟨hb,hf⟩ := split_component_vmap F cs χ P h v
  exact F43.Shared.simpIso_of_vmap _ _ (F16.orbitC_isComplex _ _ (F18.cpfP_isComplex P))
    (F16.orbitC_isComplex _ _ (F16.cpf_isComplex cs χ)) _ hb hf

/-- The point part of the translated CPF map is linear also when the
complement has several irreducible components. -/
theorem point_projection {D G : Type} [Fintype D] [Group G] [Finite G] {M : CoxeterMatrix D}
    (cs : CoxeterSystem M G) (e : D → Q.B) (he : Function.Injective e)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    ∃ P : (Q.B →₀ ℝ) →ₗ[ℝ] (D →₀ ℝ),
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
  refine ⟨P,?_,?_⟩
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

/-- Restriction of the ambient reflection to a negative link for an
arbitrary complementary system, including reducible and empty complements. -/
theorem parabolic_action_link_data (hnf : IsNF Q L u 1) {D G : Type} [Fintype D] [Group G] [Finite G]
    {M : CoxeterMatrix D} (cs : CoxeterSystem M G) (χ : Bicolouring cs) (e : D → Q.B)
    (he : Function.Injective e) (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    let A := Ablk Q F u 1 L b
    let I := negativeTypes Q F u L b
    let c := jColour F
    let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
    let X := link (piece Q (some F) u 1) A
    ∃ v : G, (b⁻¹*u*b = (if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod) * ι v *
      (if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod)⁻¹) ∧ let Y := orbitC (cpf cs χ) (restrictedAction cs χ v c)
      Set.BijOn (F43.Shared.amap φ) (↑(verts X)) (↑(verts Y)) ∧
      (∀ τ ⊆ verts X, τ ∈ X ↔ τ.image (F43.Shared.amap φ) ∈ Y) := by
  classical
  let A := Ablk Q F u 1 L b
  let I := negativeTypes Q F u L b
  let c := jColour F
  let k : Q.G := if c then 1 else (I.toList.map Q.cs.simple).prod
  have hI (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u L b h
  have hs : InSheet Q b A := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have hs' : InSheet Q (u*b) A := negative_sheet Q F u L b hnf hnf.2.1
  have hh := (negative_sheet_stab Q F u L b hnf (b⁻¹*u*b)).1 (by
    rw [show b*(b⁻¹*u*b) = u*b by group]; exact hs')
  obtain ⟨v,hv⟩ := (F58.BaseApi.stab_sigma_iff Q.cs Q.chi I c hI cs e hr ι hi _).1 hh
  change b⁻¹*u*b = k*ι v*k⁻¹ at hv
  have hkk : k*k = 1 := F58.ProjApi.z_mul_self Q.cs Q.chi I c hI
  have hki : k⁻¹ = k := inv_eq_of_mul_eq_one_left hkk
  let w := k*b⁻¹
  have heq : w*u = ι v*w := by
    calc w*u = k*(b⁻¹*u*b)*b⁻¹ := by dsimp [w]; group
         _ = (k*k)*(ι v*(k*b⁻¹)) := by rw [hv,hki]; group
         _ = ι v*w := by rw [hkk,one_mul]
  obtain ⟨P,hact,hpt⟩ := point_projection Q cs e he hM ι hi
  let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
  have H := parabolic_link_sheets Q F u L b cs χ e he hr hM hc ι hi b hs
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
  dsimp only
  refine ⟨v,hv,?_⟩
  rw [negative_link Q F u L b hnf]
  let T := pieceT Q (some F) u 1
  have ht := cpf_union Q F u (negative_face Q F u L b hnf)
  have htr := F43.Transport.vmap_orbitC (link (cpf Q.cs Q.chi) (underlying Q A)) (cpf cs χ)
    T (restrictedAction cs χ v c) φ (link_complex (F16.cpf_isComplex Q.cs Q.chi) ht)
    (F16.cpf_isComplex cs χ) (negative_link_maps Q F u L b hnf) H.1 H.2.1 (by
      intro x hx
      have hx' := (F11.Iso.mem_verts _ x).mp hx
      have hxv := F16.cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.mp hx').1 (Finset.mem_singleton_self x)
      have hrx : Finsupp.mapDomain e (φ x).root = x.root := H.2.2.1 x hx
      have htx : Finsupp.mapDomain e (φ (T x)).root = (T x).root :=
        H.2.2.1 _ (negative_link_maps Q F u L b hnf hx)
      have hn : colourNegative Q.chi.colour c x.root ↔ colourNegative χ.colour c (φ x).root := by
        rw [← hrx]; exact colourNegative_map e he _ _ hc c _
      have hlin : P (vec Q w (vec Q u x.pt)) = F16.CoxeterSystem.geometricRepresentation cs v (φ x).pt := by
        rw [Hpt,← vec_mul,heq,vec_mul,hact]
      have hT : T x = restrictedAction Q.cs Q.chi u c x := action_formula Q F u x hxv
      unfold restrictedAction at hT ⊢
      by_cases hy : colourNegative Q.chi.colour c x.root
      · rw [if_pos hy] at hT
        rw [if_pos (hn.mp hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          exact htx.trans ((congrArg CPFVtx.root hT).trans hrx.symm)
        · rw [Hpt]; exact (congrArg (fun a => P (vec Q w a)) (congrArg CPFVtx.pt hT)).trans hlin
      · rw [if_neg hy] at hT
        rw [if_neg (mt hn.mpr hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          rw [htx,show (T x).root = vec Q (Q.chi.prod (!c)) x.root from congrArg CPFVtx.root hT,← hrx,hp]
        · rw [Hpt,show (T x).pt = -vec Q u x.pt from congrArg CPFVtx.pt hT]
          change P (grp Q w (-vec Q u x.pt)) = _
          rw [map_neg,map_neg]
          exact congrArg Neg.neg hlin)
  exact ⟨htr.1,htr.2.1⟩

theorem parabolic_action_link (hnf : IsNF Q L u 1) {D G : Type} [Fintype D] [Group G] [Finite G]
    {M : CoxeterMatrix D} (cs : CoxeterSystem M G) (χ : Bicolouring cs) (e : D → Q.B)
    (he : Function.Injective e) (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    let A := Ablk Q F u 1 L b
    let I := negativeTypes Q F u L b
    let c := jColour F
    let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
    let X := link (piece Q (some F) u 1) A
    ∃ v : G, let Y := orbitC (cpf cs χ) (restrictedAction cs χ v c)
      Set.BijOn (F43.Shared.amap φ) (↑(verts X)) (↑(verts Y)) ∧
      (∀ τ ⊆ verts X, τ ∈ X ↔ τ.image (F43.Shared.amap φ) ∈ Y) := by
  obtain ⟨v,_,hv⟩ := parabolic_action_link_data Q F u L b hnf cs χ e he hr hM hc ι hi
  exact ⟨v,hv⟩

/-- If the complementary standard parabolic is irreducible, its reflected
member is the entire ambient link. The isomorphism on atoms is the image
under the translated parabolic CPF map. -/
theorem irreducible_link (hnf : IsNF Q L u 1) (C : CoxFactor) (e : C.B → Q.B)
    (he : Function.Injective e) (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
    (hM : ∀ i j, C.M i j = Q.M (e i) (e j)) (hc : ∀ i, C.chi.colour i = Q.chi.colour (e i))
    (ι : C.G →* Q.G) (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i)) :
    let A := Ablk Q F u 1 L b
    let I := negativeTypes Q F u L b
    let φ := fun x => F58.psiJ0 Q.cs e I (jColour F) (act Q.cs b⁻¹ x)
    let X := link (piece Q (some F) u 1) A
    ∃ v : C.G, let Y := piece C (some F) v 1
      Set.BijOn (F43.Shared.amap φ) (↑(verts X)) (↑(verts Y)) ∧
      (∀ τ ⊆ verts X, τ ∈ X ↔ τ.image (F43.Shared.amap φ) ∈ Y) := by
  classical
  let A := Ablk Q F u 1 L b
  let I := negativeTypes Q F u L b
  let c := jColour F
  let k : Q.G := if c then 1 else (I.toList.map Q.cs.simple).prod
  have hI (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u L b h
  have hs : InSheet Q b A := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have hs' : InSheet Q (u*b) A := negative_sheet Q F u L b hnf hnf.2.1
  have hh := (negative_sheet_stab Q F u L b hnf (b⁻¹*u*b)).1 (by
    rw [show b*(b⁻¹*u*b) = u*b by group]
    exact hs')
  obtain ⟨v,hv⟩ := (F58.BaseApi.stab_sigma_iff Q.cs Q.chi I c hI C.cs e hr ι hi _).1 hh
  change b⁻¹*u*b = k*ι v*k⁻¹ at hv
  have hkk : k*k = 1 := F58.ProjApi.z_mul_self Q.cs Q.chi I c hI
  have hki : k⁻¹ = k := inv_eq_of_mul_eq_one_left hkk
  have heq : (k*b⁻¹)*u = ι v*(k*b⁻¹) := by
    calc (k*b⁻¹)*u = k*(b⁻¹*u*b)*b⁻¹ := by group
         _ = (k*k)*(ι v*(k*b⁻¹)) := by rw [hv,hki]; group
         _ = ι v*(k*b⁻¹) := by rw [hkk,one_mul]
  obtain ⟨P,_,_,hact,hpt⟩ := component_projection Q C e he hM ι hi
  have hprod := restrict_colour_product Q C e he hc hM (!c) (by
    intro i hcol hnr
    have hmem : i ∈ I := by by_contra h; exact hnr ((hr i).1 h)
    have hcontra := (hI i hmem).symm.trans hcol
    cases hbc : c <;> simp [hbc] at hcontra)
  let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
  have H := parabolic_link_sheets Q F u L b C.cs C.chi e he hr hM hc ι hi b hs
  dsimp only
  refine ⟨v,?_⟩
  rw [negative_link Q F u L b hnf]
  have ht := cpf_union Q F u (negative_face Q F u L b hnf)
  have htr := F43.Transport.vmap_orbitC (link (cpf Q.cs Q.chi) (underlying Q A)) (cpf C.cs C.chi)
    (pieceT Q (some F) u 1) (pieceT C (some F) v 1) φ
    (link_complex (F16.cpf_isComplex Q.cs Q.chi) ht) (F16.cpf_isComplex C.cs C.chi)
    (negative_link_maps Q F u L b hnf) H.1 H.2.1 (by
      intro x hx
      have hx' := (F11.Iso.mem_verts _ x).mp hx
      have hxv := F16.cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.mp hx').1 (Finset.mem_singleton_self x)
      apply projected_vertex_action Q F u C v e he hc I c b P (hpt I c) _ hprod x hxv
      · exact H.1.mapsTo hx
      · exact H.2.2.1 x hx
      · intro a
        change P (vec Q (k*b⁻¹) (vec Q u a)) = vec C v (P (vec Q (k*b⁻¹) a))
        rw [← vec_mul,heq,vec_mul,hact])
  exact ⟨htr.1,htr.2.1⟩

theorem bij_on_finite {V : Type} [DecidableEq V] (A : Finset V) (f : V → V)
    (hm : Set.MapsTo f ↑A ↑A) (hi : Set.InjOn f ↑A) : Set.BijOn f ↑A ↑A := by
  classical
  have he : A.image f = A := Finset.eq_of_subset_of_card_le
    (fun _ h => by obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h; exact hm ha)
    (by rw [Finset.card_image_iff.mpr hi])
  refine ⟨hm,hi,fun y hy => ?_⟩
  exact Finset.mem_image.mp (he.symm ▸ hy : y ∈ A.image f)

theorem aut_of_injective_face_map {V : Type} [LinearOrder V]
    (X : Finset (Finset V)) (hX : IsComplex X) (T : V → V)
    (hf : ∀ s ∈ X, s.image T ∈ X) (hi : Set.InjOn T ↑(verts X)) : IsSimpAut X T := by
  classical
  have hm : Set.MapsTo T ↑(verts X) ↑(verts X) := by
    intro x hx
    have h := hf _ ((F11.Iso.mem_verts _ x).mp hx)
    rw [Finset.image_singleton] at h
    exact (F11.Iso.mem_verts _ _).mpr h
  have hin {s t : Finset V} (hs : s ⊆ verts X) (ht : t ⊆ verts X) (h : s.image T = t.image T) : s = t := by
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem T ha)
      exact hi (ht hb) (hs ha) hba ▸ hb
    · intro a ha
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem T ha)
      exact hi (hs hb) (ht ha) hba ▸ hb
  have hall := bij_on_finite X (Finset.image T) (fun _ hs => hf _ hs) (fun _ hs _ ht he =>
    hin (F18.JoinApi.face_subset_verts X hX _ hs) (F18.JoinApi.face_subset_verts X hX _ ht) he)
  refine ⟨bij_on_finite _ _ hm hi,fun s hs => ⟨hf s,?_⟩⟩
  intro ht
  obtain ⟨t,hti,he⟩ := hall.surjOn ht
  exact hin (F18.JoinApi.face_subset_verts X hX _ hti) hs he ▸ hti

theorem factor_slice {B G : Type} [Group G] (P : ParaPres B G)
    (v : ∀ j, (P.Q j).G) (σ : Finset (PVtx P)) (j : Fin P.r) (y : CPFVtx (P.Q j).B) :
    toLex (⟨j,y⟩ : Σ j, CPFVtx (P.Q j).B) ∈ σ.image (factorActions P F v) ↔
      ∃ x, toLex (⟨j,x⟩ : Σ j, CPFVtx (P.Q j).B) ∈ σ ∧ pieceT (P.Q j) (some F) (v j) 1 x = y := by
  classical
  constructor
  · intro hy
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hy
    obtain ⟨i,x,rfl⟩ := F49.ProdApi.exists_toLex a
    have hij := congrArg (fun z : PVtx P => (ofLex z).1) he
    change i = j at hij
    subst i
    refine ⟨x,ha,?_⟩
    have hs := congrArg ofLex he
    exact Sigma.mk.inj_iff.mp hs |>.2 |> eq_of_heq
  · rintro ⟨x,hx,rfl⟩
    exact Finset.mem_image.mpr ⟨_,hx,rfl⟩

/-- Faces of the product member are independent choices of faces of
the irreducible members. Each part carries the ordinary component piece. -/
theorem factor_partition {B G : Type} [Group G] (P : ParaPres B G) (v : ∀ j, (P.Q j).G) :
    let T := factorActions P F v
    let K := memberK P T
    (∀ a ∈ atoms (cpfP P) T, ∃ j, fibIdx a ⊆ {j, (1 : Equiv.Perm (Fin P.r)) j}) ∧
    (∀ s ⊆ verts K, s ∈ K ↔ ∀ j, s.filter (fun a => fibIdx a.val ⊆ {j, (1 : Equiv.Perm (Fin P.r)) j}) ∈
      orbPart P T 1 j) ∧
    ∀ j, SimpIso (orbPart P T 1 j) (piece (P.Q j) (some F) (v j) 1) := by
  classical
  let T := factorActions P F v
  have hf (s : Finset (PVtx P)) (hs : s ∈ cpfP P) : s.image T ∈ cpfP P := by
    apply (F18.mem_joinF_iff _ _).2
    intro j
    obtain ⟨t,ht,hh⟩ := (F18.mem_joinF_iff _ _).1 hs j
    refine ⟨t.image (pieceT (P.Q j) (some F) (v j) 1),untwisted_maps_face _ _ _ ht,fun y => ?_⟩
    rw [factor_slice,Finset.mem_image]
    exact exists_congr (fun x => and_congr_left (fun _ => hh x))
  have hi : Set.InjOn T (↑(verts (cpfP P))) := by
    intro a ha b hb he
    obtain ⟨j,x,rfl⟩ := F49.ProdApi.exists_toLex a
    obtain ⟨i,y,rfl⟩ := F49.ProdApi.exists_toLex b
    have hej := congrArg (fun z : PVtx P => (ofLex z).1) he
    change j = i at hej
    subst i
    have hs := congrArg ofLex he
    have hxy := untwisted_injOn (P.Q j) F (v j)
      ((F49.ProdApi.mem_verts_cpfP j x).1 ha) ((F49.ProdApi.mem_verts_cpfP j y).1 hb)
      (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)
    rw [hxy]
  have hauto := aut_of_injective_face_map _ (F18.cpfP_isComplex P) T hf hi
  have h₀ (x : PVtx P) (_ : x ∈ verts (cpfP P)) : (ofLex (T x)).1 = (1 : Equiv.Perm (Fin P.r)) (ofLex x).1 := rfl
  have h₂ (x : PVtx P) (hx : x ∈ verts (cpfP P)) : T (T x) = pact P (fun j => v j * v j) x := by
    obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
    have ht := untwisted_twice (P.Q j) F (v j) ((F49.ProdApi.mem_verts_cpfP j y).1 hx)
    exact congrArg (fun a => toLex (⟨j,a⟩ : Σ j, CPFVtx (P.Q j).B))
      (ht.trans (F58.TransApi.act_act _ _ _ _))
  exact ⟨(F18.memberK_orbit_join P T 1 _ hauto h₀ h₂).1,(F18.memberK_orbit_join P T 1 _ hauto h₀ h₂).2,fun j =>
    (F18.orbPart_fixed P T 1 j rfl (some F) (v j) 1 (fun _ _ => rfl)).1⟩

theorem factor_member_parts {B G : Type} [Group G] (P : ParaPres B G) (v : ∀ j, (P.Q j).G) :
    let T := factorActions P F v
    let K := memberK P T
    (∀ s ⊆ verts K, s ∈ K ↔ ∀ j, s.filter (fun a => fibIdx a.val ⊆ {j, (1 : Equiv.Perm (Fin P.r)) j}) ∈
      orbPart P T 1 j) ∧
    ∀ j, SimpIso (orbPart P T 1 j) (piece (P.Q j) (some F) (v j) 1) := (factor_partition F P v).2

/-- The link of the negative simplex is the orbit complex of the product
parabolic with untwisted component actions. Its rank drops by the number
of negative atoms. -/
theorem product_link_model (hnf : IsNF Q L u 1) :
    let A := Ablk Q F u 1 L b
    let J := Finset.univ \ negativeTypes Q F u L b
    ∃ (G : Type) (_ : Group G) (P : ParaPres J G) (v : ∀ j, (P.Q j).G),
      rankP P + A.card = Fintype.card Q.B ∧
      SimpIso (link (piece Q (some F) u 1) A) (memberK P (factorActions P F v)) := by
  classical
  let A := Ablk Q F u 1 L b
  let I := negativeTypes Q F u L b
  let J := Finset.univ \ I
  obtain ⟨G,inst,M,cs,χ,ι,hM,hc,hi,hin,_⟩ := restrict_types Q I
  letI : Group G := inst
  letI : Finite G := Finite.of_injective ι hin
  let e : J → Q.B := Subtype.val
  have hr (i) : i ∉ I ↔ ∃ j : J, e j = i := by
    constructor
    · intro hj; exact ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact (Finset.mem_sdiff.mp j.property).2
  obtain ⟨P,hP,hbij,hcard,_⟩ := component_presentation cs χ
  obtain ⟨q,hV,hS⟩ := parabolic_action_link Q F u L b hnf cs χ e Subtype.val_injective hr hM hc ι hi
  obtain ⟨v,rfl⟩ := hbij.2 q
  let X := link (piece Q (some F) u 1) A
  let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))
  have hX : IsComplex X := link_complex (piece_complex Q F u 1) (negative_face Q F u L b hnf)
  have hY : IsComplex Y := F16.orbitC_isComplex _ _ (F16.cpf_isComplex cs χ)
  have hXY := F43.Shared.simpIso_of_vmap X Y hX hY _ hV hS
  refine ⟨G,inst,P,v,?_,F11.Iso.simpIso_trans hXY (F11.Iso.simpIso_symm _ _ (split_component_action F cs χ P hP v))⟩
  have ht := negativeTypes_card Q F u L b hnf
  change I.card = A.card at ht
  change rankP P = Fintype.card J at hcard
  rw [hcard,Fintype.card_coe,← ht]
  exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)

/-- Purity gives the degree shift of the entire parabolic link. -/
theorem dim_pure_link {V : Type*} [LinearOrder V] {X : Finset (Finset V)}
    {A : Finset V} (hX : IsComplex X) (hp : IsPure X) (hA : A ∈ X) :
    dim (link X A) = dim X - A.card := by
  classical
  let above := X.filter (A ⊆ ·)
  have hne : above.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, fun _ h => h⟩⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image above Finset.card hne
  obtain ⟨hCX, hAC⟩ := Finset.mem_filter.mp hC
  have hfac : C ∈ facets X := by
    refine Finset.mem_filter.mpr ⟨hCX, ?_⟩
    intro t ht hCt
    exact Finset.eq_of_subset_of_card_le hCt (hmax t (Finset.mem_filter.mpr ⟨ht, hAC.trans hCt⟩))
  have htop := hp C hfac
  have hlink : C \ A ∈ link X A := by
    apply Finset.mem_filter.mpr
    refine ⟨hX.2 C hCX _ (fun _ h => (Finset.mem_sdiff.mp h).1),
      Finset.disjoint_left.mpr (fun _ h ha => (Finset.mem_sdiff.mp h).2 ha), ?_⟩
    simpa only [Finset.sdiff_union_of_subset hAC] using hCX
  have hlo := Finset.le_sup (f := Finset.card) hlink
  rw [Finset.card_sdiff_of_subset hAC] at hlo
  have hhi : (link X A).sup Finset.card ≤ X.sup Finset.card - A.card := by
    apply Finset.sup_le
    intro t ht
    obtain ⟨_, hd, hu⟩ := Finset.mem_filter.mp ht
    have hh := Finset.le_sup (f := Finset.card) hu
    rw [Finset.card_union_of_disjoint hd] at hh
    omega
  have hsmall := Finset.card_le_card hAC
  unfold dim at *
  omega

/-- Transfer a parabolic block step at its own degree. Purity identifies that degree
with the one required by the ambient block. -/
theorem step_of_link_pair {V W : Type} [LinearOrder V] [LinearOrder W]
    {X M M' : Finset (Finset V)} {A : Finset V} {P U O : Finset (Finset W)}
    (hX : IsComplex X) (hp : IsPure X) (hA : A ∈ X)
    (hlink : SimpIso (link X A) P)
    (hpair : ∀ i : ℤ, Nonempty (relHomology M M' i ≃ₗ[ℤ] relHomology U O i))
    (hstep : StepGood U O (dim P)) : StepGood M M' (dim X - A.card) := by
  classical
  have hd := (F11.simpIso_homIso (link X A) P hlink).1
  rw [dim_pure_link hX hp hA] at hd
  rw [hd]
  constructor
  · intro i hi
    letI := hstep.1 i hi
    exact (Classical.choice (hpair i)).injective.subsingleton
  · letI := hstep.2
    exact Module.Free.of_equiv (Classical.choice (hpair (dim P))).symm

section PairTransport

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  (cs : CoxeterSystem N G) (χ : Bicolouring cs)
  (e : D → Q.B) (he : Function.Injective e)
  (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
  (hM : ∀ k l, N k l = Q.M (e k) (e l))
  (hc : ∀ k, χ.colour k = Q.chi.colour (e k))
  (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))

noncomputable abbrev twistWord : Q.G :=
  if jColour F then 1 else ((negativeTypes Q F u L b).toList.map Q.cs.simple).prod

noncomputable abbrev sheetIndex (q : G) : Q.G :=
  b * (twistWord Q F u L b * ι q * (twistWord Q F u L b)⁻¹)

noncomputable abbrev linkCoord (x : CPFVtx Q.B) : CPFVtx D :=
  F58.psiJ0 Q.cs e (negativeTypes Q F u L b) (jColour F) (act Q.cs b⁻¹ x)

def rawSheet (q : G) (t : Finset (AtomOf (CPFVtx D))) : Prop :=
  ∀ a ∈ t, ∀ y ∈ a.val, y.pt = F16.CoxeterSystem.geometricRepresentation cs q (xv χ y.root)

include he hr hM hc hi in
theorem projected_sheet_pt (hnf : IsNF Q L u 1)
    (q : G) (x : CPFVtx Q.B) (hx : x ∈ verts (link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b)))) :
    x.pt = grp Q (sheetIndex Q F u L b ι q) (xv Q.chi x.root) ↔
      let y := linkCoord Q F u L b e x
      y.pt = F16.CoxeterSystem.geometricRepresentation cs q (xv χ y.root) := by
  classical
  let I := negativeTypes Q F u L b
  let c := jColour F
  let k := twistWord Q F u L b
  let φ := linkCoord Q F u L b e
  let Y := link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b))
  let y := φ x
  let a := y.root
  let p : CPFVtx Q.B := ⟨Finsupp.mapDomain e a, grp Q (k*ι q*k⁻¹) (xv Q.chi (Finsupp.mapDomain e a))⟩
  let v := act Q.cs b p
  have hcol (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u L b h
  have hsheet := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have H := parabolic_link_sheets Q F u L b cs χ e he hr hM hc ι hi b hsheet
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
    rw [canonical_negative Q F u L b hsheet]
    exact hlink
  have hv₁ : v = ⟨Finsupp.mapDomain e a,grp Q (sheetIndex Q F u L b ι q) (xv Q.chi (Finsupp.mapDomain e a))⟩ := by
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
theorem projected_sheet_iff (hnf : IsNF Q L u 1) (q : G) {τ : Finset (AtomOf (CPFVtx Q.B))}
    (hτ : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b)) :
    InSheet Q (sheetIndex Q F u L b ι q) τ ↔ rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u L b e))) := by
  classical
  let φ := linkCoord Q F u L b e
  rw [negative_link Q F u L b hnf] at hτ
  have hX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u (negative_face Q F u L b hnf))
  constructor
  · intro hs a ha y hy
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (projected_sheet_pt Q F u L b cs χ e he hr hM hc ι hi hnf q x
      (orbit_atom_raw_vertex hX hτ ha' hx)).1 (hs a' ha' x hx)
  · intro hs a ha x hx
    exact (projected_sheet_pt Q F u L b cs χ e he hr hM hc ι hi hnf q x
      (orbit_atom_raw_vertex hX hτ ha hx)).2
      (hs _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem φ hx))
include cs hr hi in
theorem sheetIndex_iff (hnf : IsNF Q L u 1) (s : Q.G) :
    InSheet Q s (Ablk Q F u 1 L b) ↔ ∃ q : G, s = sheetIndex Q F u L b ι q := by
  classical
  let I := negativeTypes Q F u L b
  let c := jColour F
  let k := twistWord Q F u L b
  have hcol (i) (h : i ∈ I) : Q.chi.colour i = c := negative_colour Q F u L b h
  let d := b⁻¹*s
  have hbd : b*d = s := by simp [d]
  have h1 := negative_sheet_stab Q F u L b hnf d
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
theorem mem_M_time (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b)) :
    τ ∈ Mblk Q F u 1 L b ↔ ∃ q : G, tb (sheetIndex Q F u L b ι q) = tb b ∧
      rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u L b e))) := by
  classical
  have H := sheetIndex_iff Q F u L b cs e hr ι hi hnf
  have Hq (q : G) := projected_sheet_iff Q F u L b cs χ e he hr hM hc ι hi hnf q hτ
  constructor
  · intro h
    obtain ⟨_,g,hg,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    obtain ⟨q,hq⟩ := (H (g*b)).1 (negative_sheet Q F u L b hnf hg)
    refine ⟨q,?_,(Hq q).1 (hq ▸ hs)⟩
    rw [← hq]
    exact ((ho.1 _ _).2 (by simpa [mul_assoc] using hg)).symm
  · rintro ⟨q,hb,hs⟩
    have hA := (H _).2 ⟨q,rfl⟩
    have hs' := (Hq q).2 hs
    obtain ⟨hK,hd,hU⟩ := Finset.mem_filter.mp hτ
    rw [← link_eq_M Q F u L b hnf]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hK,(block_at_time Q L tb b ho τ).2 ⟨_,hb,hs'⟩⟩,hd,
      Finset.mem_filter.mpr ⟨hU,(block_at_time Q L tb b ho _).2 ⟨_,hb,?_⟩⟩⟩
    intro a ha
    exact (Finset.mem_union.mp ha).elim (hs' a) (hA a)

include he hr hM hc hi in
theorem mem_Mp_time (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u 1 L b) :
    τ ∈ Mpblk Q F u 1 L tb b ↔ ∃ q : G, tb (sheetIndex Q F u L b ι q) < tb b ∧
      rawSheet cs χ q (τ.image (F43.Shared.amap (linkCoord Q F u L b e))) := by
  classical
  have H := sheetIndex_iff Q F u L b cs e hr ι hi hnf
  have Hq (q : G) := projected_sheet_iff Q F u L b cs χ e he hr hM hc ι hi hnf q
    (M_in_ambient_link Q F u L b hnf hτ)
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
    have hjoin := (Finset.mem_filter.mp (adjoin_negative Q F u L b hnf (Finset.mem_filter.mp hτ).1)).1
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
theorem parabolic_time_pair (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb) (v : G)
    (hbij : let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
      let Y := orbitC (cpf cs χ) (restrictedAction cs χ v (jColour F))
      let f := F43.Shared.amap (linkCoord Q F u L b e)
      Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ (∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y)) :
    let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ v (jColour F))
    let U := sheetLayer cs χ Y (fun q => tb (sheetIndex Q F u L b ι q) = tb b)
    let O := sheetLayer cs χ Y (fun q => tb (sheetIndex Q F u L b ι q) < tb b)
    SimpIso X Y ∧ ∀ i : ℤ, Nonempty (relHomology (Mblk Q F u 1 L b) (Mpblk Q F u 1 L tb b) i ≃ₗ[ℤ] relHomology U O i) := by
  classical
  intro X Y U O
  let f := F43.Shared.amap (linkCoord Q F u L b e)
  have hX := link_complex (piece_complex Q F u 1) (negative_face Q F u L b hnf)
  have hY := F16.orbitC_isComplex _ (restrictedAction cs χ v (jColour F)) (F16.cpf_isComplex cs χ)
  obtain ⟨η,hη,hm⟩ := isoMap_of_vmap X Y hX hY f hbij.1 hbij.2
  refine ⟨⟨η,hη⟩,fun i => relative_homIso η (fun s hs => hη.1 _ (M_in_ambient_link Q F u L b hnf hs))
    (fun s hs => hη.2.1 s (Finset.mem_filter.mp hs).1) (fun s => ?_) i⟩
  rw [hm]
  let t := s.map (Function.Embedding.subtype (· ∈ verts X))
  have ht : t ⊆ verts X := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  change t ∈ Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b ↔ t.image f ∈ U \ O
  rw [Finset.mem_sdiff,Finset.mem_sdiff]
  by_cases htx : t ∈ X
  · have hty := (hbij.2 t ht).1 htx
    have hU : t ∈ Mblk Q F u 1 L b ↔ t.image f ∈ U := by
      change _ ↔ t.image f ∈ Y.filter _
      rw [Finset.mem_filter,and_iff_right hty]
      exact mem_M_time Q F u L tb b cs χ e he hr hM hc ι hi hnf ho htx
    rw [← hU]
    apply and_congr_right
    intro h
    apply not_congr
    change _ ↔ t.image f ∈ Y.filter _
    rw [Finset.mem_filter,and_iff_right hty]
    exact mem_Mp_time Q F u L tb b cs χ e he hr hM hc ι hi hnf ho h
  · have hn : t ∉ Mblk Q F u 1 L b := fun h => htx (M_in_ambient_link Q F u L b hnf h)
    have hn' : t.image f ∉ U := fun h => htx ((hbij.2 t ht).2 (Finset.mem_filter.mp h).1)
    simp [hn,hn']

end PairTransport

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
    fixesRoots Q g (faceRoots (Ablk Q F u 1 L b)) ↔ g ∈ parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ := by
  classical
  let I := negativeTypes Q F u L b
  have heq : fixesRoots Q g (faceRoots (Ablk Q F u 1 L b)) ↔
      ∀ i ∈ I, vec Q g (lam Q (-simpleRoot i)) = lam Q (-simpleRoot i) := by
    rw [fixes_faceRoots]
    constructor
    · intro h i hi
      obtain ⟨a,ha,x,hx,hr⟩ := (mem_negativeTypes Q F u L b i).1 hi
      simpa only [← hr] using h a ha x hx
    · intro h a ha x hx
      obtain ⟨i,_,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
      rw [hr]
      exact h i ((mem_negativeTypes Q F u L b i).2 ⟨a,ha,x,hx,hr⟩)
  rw [heq]
  let c := cw Q
  have hstab := in_stab_negative Q (I := I) (h := c*g*c⁻¹)
  rw [negative_stabilizer,F49.OptStab.mem_map_conj] at hstab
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
    {s : Finset (AtomOf (CPFVtx Q.B))} (hs : s ∈ Ublk Q F u 1 L b) (E : Q.B →₀ ℝ)
    (hdom : E ∈ F8.closedChamber Q.M) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    s ∉ Kbefore Q F u 1 L tb b ↔ maximalFor Q (vec Q (b*cw Q)⁻¹ E) (faceRoots s) := by
  classical
  obtain ⟨z,hz⟩ := exists_min_frame Q L b
  refine (new_iff_stabilizer_max Q F u L tb b z ho hz hs E hdom hE).trans ?_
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
    (hrange : ι.range = parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ)
    (hsur : Function.Surjective (pelt P))
    (q : Q.B →₀ ℝ) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) q = form (P.Q j) (simpleRoot i) (y j))
    (τ : Finset (AtomOf (CPFVtx Q.B))) (rs : ∀ j, Finset ((P.Q j).B →₀ ℝ))
    (hlabels : ∀ r, r ∈ faceRoots τ ↔ ∃ j, ∃ s ∈ rs j, Finsupp.mapDomain (e ∘ P.e j) s = r) :
    maximalFor Q q (faceRoots (Ablk Q F u 1 L b ∪ τ)) ↔ ∀ j, maximalFor (P.Q j) (y j) (rs j) := by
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
    have hneg : fixesRoots Q (ι (pelt P t)) (faceRoots (Ablk Q F u 1 L b)) := by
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

end ProductCoordinates

section FactorChart

variable {D G : Type} [Group G] (P : ParaPres D G) (v : ∀ j, (P.Q j).G)

def familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) : Finset (Σₗ j, V j) := (Finset.univ.sigma s).map toLex.toEmbedding

theorem mem_familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) (j : Fin r) (x : V j) :
    toLex (⟨j,x⟩ : Σ j, V j) ∈ familyPack s ↔ x ∈ s j := by
  change toLex.toEmbedding ⟨j,x⟩ ∈ (Finset.univ.sigma s).map toLex.toEmbedding ↔ _
  rw [Finset.mem_map']
  simp

theorem familyPack_mem_iff {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (s : ∀ j, Finset (V j)) :
    familyPack s ∈ joinF K ↔ ∀ j, s j ∈ K j := by
  rw [F18.mem_joinF_iff]
  constructor
  · intro h j
    obtain ⟨t,ht,hh⟩ := h j
    rwa [show s j = t from Finset.ext (fun x => (mem_familyPack s j x).symm.trans (hh x))]
  · exact fun h j => ⟨s j,h j,mem_familyPack s j⟩

noncomputable abbrev atomTag (x : Σₗ j, AtomOf (CPFVtx (P.Q j).B)) : AtomOf (PVtx P) :=
  ⟨(ofLex x).2.val.map (F18.PieceFix.pfib P (ofLex x).1)⟩

theorem tag_mem_verts (j : Fin P.r) (a : AtomOf (CPFVtx (P.Q j).B))
    (ha : a ∈ verts (piece (P.Q j) (some F) (v j) 1)) :
    atomTag P (toLex ⟨j,a⟩) ∈ verts (memberK P (factorActions P F v)) := by
  have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
  have hv := F18.JoinApi.face_subset_verts _ (F16.cpf_isComplex _ _) a.val (F16.atoms_spec _ _ _ hat).1
  exact (F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 ((F18.JoinApi.map_mem_atoms_iff _ _ _ _
    (F18.PieceFix.pfib P j) (F18.PieceFix.fib_face_iff P j) (fun _ _ => rfl) hv).2 hat)

theorem factor_tag_bij :
    let K := fun j => piece (P.Q j) (some F) (v j) 1
    let Y := memberK P (factorActions P F v)
    Set.BijOn (atomTag P) (↑(verts (joinF K))) (↑(verts Y)) := by
  classical
  intro K Y
  have hK (j) : IsComplex (K j) := piece_complex _ F _ 1
  constructor
  · rintro ⟨j,a⟩ h
    exact tag_mem_verts F P v j a ((F18.mem_verts_joinF K hK _ _).1 h)
  constructor
  · rintro ⟨j,a⟩ ha ⟨k,d⟩ hd heq
    obtain ⟨x,hx⟩ := (F16.atoms_spec _ _ _ ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).1
      ((F18.mem_verts_joinF K hK _ _).1 ha))).2.1
    have He : a.val.map (F18.PieceFix.pfib P j) = d.val.map (F18.PieceFix.pfib P k) := congrArg AtomOf.val heq
    have hx' := Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx
    rw [He] at hx'
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx'
    have hjk : k = j := congrArg (fun s : PVtx P => (ofLex s).1) he
    subst k
    obtain rfl : a = d := by cases a; cases d; exact congrArg AtomOf.mk (Finset.map_injective _ He)
    rfl
  · intro a ha
    have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
    obtain ⟨j,hj⟩ := (factor_partition F P v).1 _ hat
    let S := verts (cpf (P.Q j).cs (P.Q j).chi)
    let E := F18.PieceFix.pfib P j
    have hv := F18.JoinApi.face_subset_verts _ (F18.cpfP_isComplex P) a.val (F16.atoms_spec _ _ _ hat).1
    have hsub : a.val ⊆ S.map E := (F18.PieceFix.subset_map_iff_fibIdx P 1 j rfl _ hv).2 hj
    let s := a.val.preimage E E.injective.injOn
    have hm : s.map E = a.val := F18.JoinApi.map_preimage_of_subset E hsub
    have hs : s ⊆ S := by
      intro x hx
      exact (Finset.mem_map' E).1 (hsub (Finset.mem_preimage.mp hx))
    have hact : ∀ x ∈ S, factorActions P F v (E x) = E (pieceT (P.Q j) (some F) (v j) 1 x) :=
      fun _ _ => rfl
    have hs' := (F18.JoinApi.map_mem_atoms_iff _ _ _ _ E (F18.PieceFix.fib_face_iff P j) hact hs).1
      (by rw [hm]; exact hat)
    exact ⟨toLex ⟨j,⟨s⟩⟩,(F18.mem_verts_joinF K hK _ _).2 ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 hs'),
      by cases a; exact congrArg AtomOf.mk hm⟩

theorem pack_union (t : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) :
    ((familyPack t).image (atomTag P)).biUnion AtomOf.val = familyPack (fun j => (t j).biUnion AtomOf.val) := by
  classical
  ext z
  obtain ⟨j,x,rfl⟩ := F49.ProdApi.exists_toLex z
  rw [mem_familyPack]
  constructor
  · intro hz
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨⟨k,c⟩,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    have hkj : k = j := congrArg (fun z : PVtx P => (ofLex z).1) he
    subst k
    have hyx : y = x := (F18.PieceFix.pfib P j).injective he
    exact Finset.mem_biUnion.mpr ⟨c,(mem_familyPack t j c).1 hc,hyx ▸ hy⟩
  · intro hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (atomTag P) ((mem_familyPack t j a).2 ha),
      Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx⟩

theorem orbit_face_of_supported {V : Type} [LinearOrder V] {X : Finset (Finset V)} {T : V → V}
    {t : Finset (AtomOf V)} (ht : t ⊆ verts (orbitC X T)) :
    t ∈ orbitC X T ↔ t.biUnion AtomOf.val ∈ X := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun a ha => ?_),h⟩
    exact Finset.mem_map.mpr ⟨a.val,(F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 (ht ha),by cases a; rfl⟩

theorem factor_tag_faces :
    let K := fun j => piece (P.Q j) (some F) (v j) 1
    let Y := memberK P (factorActions P F v)
    ∀ t ⊆ verts (joinF K), t ∈ joinF K ↔ t.image (atomTag P) ∈ Y := by
  classical
  intro K Y t ht
  let emb (j : Fin P.r) : AtomOf (CPFVtx (P.Q j).B) ↪ (Σₗ j, AtomOf (CPFVtx (P.Q j).B)) :=
    ⟨fun a => toLex ⟨j,a⟩,fun _ _ he => F18.JoinApi.toLex_mk_inj_same.mp he⟩
  let ts (j : Fin P.r) := t.preimage (emb j) (emb j).injective.injOn
  have hp : t = familyPack ts := by
    ext ⟨j,a⟩
    exact (Finset.mem_preimage (f := emb j)).symm.trans (mem_familyPack ts j a).symm
  have hs (j) : ts j ⊆ verts (K j) := fun a ha =>
    (F18.mem_verts_joinF K (fun k => piece_complex _ F _ 1) j a).1 (ht ((Finset.mem_preimage (f := emb j)).mp ha))
  have hm : t.image (atomTag P) ⊆ verts Y := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact (factor_tag_bij F P v).mapsTo (ht hx)
  refine Iff.trans ?_ (orbit_face_of_supported hm).symm
  rw [hp,familyPack_mem_iff]
  have fac := forall_congr' (fun j => orbit_face_of_supported (hs j))
  refine fac.trans ((familyPack_mem_iff (fun j => cpf (P.Q j).cs (P.Q j).chi) _).symm.trans ?_)
  apply Iff.of_eq
  apply congrArg (fun q => q ∈ cpfP P)
  refine (pack_union P ts).symm.trans ?_
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_image]

end FactorChart

section JointChart

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (v : ∀ j, (P.Q j).G)

noncomputable abbrev chartMap (p : Σₗ j, AtomOf (CPFVtx (P.Q j).B)) : AtomOf (CPFVtx D) :=
  F43.Shared.amap (F49.ProdApi.iotaMap P) (atomTag P p)

include hP in
theorem joint_chart :
    let K := joinF (fun j => piece (P.Q j) (some F) (v j) 1)
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))
    Set.BijOn (chartMap P) (↑(verts K)) (↑(verts Y)) ∧ (∀ t ⊆ verts K, t ∈ K ↔ t.image (chartMap P) ∈ Y) := by
  intro K Y
  obtain ⟨hbij,hface⟩ := split_component_vmap F cs χ P hP v
  have htag := factor_tag_bij F P v
  refine ⟨hbij.comp htag,fun t ht => ?_⟩
  rw [factor_tag_faces F P v t ht,hface]
  · rw [Finset.image_image]; rfl
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact htag.mapsTo (ht hx)

noncomputable abbrev cpfInc (j : Fin P.r) (x : CPFVtx (P.Q j).B) : CPFVtx D :=
  ⟨Finsupp.mapDomain (P.e j) x.root,Finsupp.mapDomain (P.e j) x.pt⟩

theorem chartMap_mem (j : Fin P.r) (a : AtomOf (CPFVtx (P.Q j).B)) (y : CPFVtx D) :
    y ∈ (chartMap P (toLex ⟨j,a⟩)).val ↔ ∃ x ∈ a.val, cpfInc P j x = y := by
  classical
  constructor
  · intro hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact Finset.mem_image_of_mem (F49.ProdApi.iotaMap P) (Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx)

include hP in
theorem chart_pt (t : ∀ j, (P.Q j).G) (j : Fin P.r) (x : CPFVtx (P.Q j).B) :
    (cpfInc P j x).pt = F16.CoxeterSystem.geometricRepresentation cs (pelt P t) (xv χ (cpfInc P j x).root) ↔
      x.pt = grp (P.Q j) (t j) (xv (P.Q j).chi x.root) := by
  change Finsupp.mapDomain (P.e j) x.pt = F16.CoxeterSystem.geometricRepresentation cs (pelt P t) (xv χ (Finsupp.mapDomain (P.e j) x.root)) ↔ _
  rw [F49.ProdApiAuxBlock.xv_block hP,F49.ProdApiAuxBlock.pelt_act hP]
  exact (Finsupp.mapDomain_injective (hP.e_inj j)).eq_iff

include hP in
theorem chart_sheet_iff (t : ∀ j, (P.Q j).G) (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) :
    rawSheet cs χ (pelt P t) ((familyPack as).image (chartMap P)) ↔ ∀ j, InSheet (P.Q j) (t j) (as j) := by
  classical
  constructor
  · intro H j a ha x hx
    apply (chart_pt P hP t j x).1
    exact H _ (Finset.mem_image_of_mem _ ((mem_familyPack as j a).2 ha)) _
      ((chartMap_mem P j a _).2 ⟨x,hx,rfl⟩)
  · intro H a ha y hy
    obtain ⟨⟨j,d⟩,hd,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := (chartMap_mem P j d _).1 hy
    exact (chart_pt P hP t j x).2 (H j d ((mem_familyPack as j d).1 hd) x hx)

theorem chart_roots (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) (r : D →₀ ℝ) :
    r ∈ faceRoots ((familyPack as).image (chartMap P)) ↔
      ∃ j, ∃ a ∈ faceRoots (as j), Finsupp.mapDomain (P.e j) a = r := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs,y,hy,rfl⟩ := (mem_faceRoots _ _).1 h
    obtain ⟨⟨j,c⟩,hc,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨x,hx,rfl⟩ := (chartMap_mem P j c _).1 hy
    exact ⟨j,x.root,(mem_faceRoots _ _).2 ⟨c,(mem_familyPack as j c).1 hc,x,hx,rfl⟩,rfl⟩
  · rintro ⟨j,r,hr,rfl⟩
    obtain ⟨c,hc,x,hx,rfl⟩ := (mem_faceRoots _ _).1 hr
    exact (mem_faceRoots _ _).2 ⟨_,Finset.mem_image_of_mem _ ((mem_familyPack as j c).2 hc),_,
      (chartMap_mem P j c _).2 ⟨x,hx,rfl⟩,rfl⟩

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

end JointChart

section ComponentProofs

def mapFaces {V W : Type} [DecidableEq W] (f : V → W) (X : Finset (Finset V)) :
    Finset (Finset W) := X.image (Finset.image f)

theorem faces_image_inj {V W : Type} [LinearOrder V] [LinearOrder W] {S : Finset V}
    (f : V → W) (hf : Set.InjOn f ↑S) {s t : Finset V} (hs : s ⊆ S) (ht : t ⊆ S)
    (he : s.image f = t.image f) : s = t := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,hab⟩ := Finset.mem_image.mp (he ▸ Finset.mem_image_of_mem f ha)
    rwa [← hf (ht hb) (hs ha) hab]
  · intro ha
    obtain ⟨b,hb,hab⟩ := Finset.mem_image.mp (he.symm ▸ Finset.mem_image_of_mem f ha)
    rwa [← hf (hs hb) (ht ha) hab]

theorem in_mapFaces {V W : Type} [LinearOrder V] [LinearOrder W] {S : Finset V}
    (f : V → W) (hf : Set.InjOn f ↑S) {U : Finset (Finset V)} (hU : ∀ s ∈ U, s ⊆ S)
    {s : Finset V} (hs : s ⊆ S) : s.image f ∈ mapFaces f U ↔ s ∈ U := by
  refine ⟨fun h => ?_,Finset.mem_image_of_mem _⟩
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
  rwa [← faces_image_inj f hf (hU t ht) hs he]

theorem homIso_mapFaces {V W : Type} [LinearOrder V] [LinearOrder W] {S : Finset V}
    (f : V → W) (hf : Set.InjOn f ↑S) {U O : Finset (Finset V)}
    (hU : ∀ s ∈ U, s ⊆ S) (hO : O ⊆ U) (n : ℤ) :
    Nonempty (relHomology U O n ≃ₗ[ℤ] relHomology (mapFaces f U) (mapFaces f O) n) := by
  classical
  let g : S → S.image f := fun x => ⟨f x,Finset.mem_image_of_mem _ x.property⟩
  let e := Equiv.ofBijective g ⟨fun a b h => Subtype.ext (hf a.property b.property (congrArg Subtype.val h)),
    fun y => by
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩⟩
  apply relative_homIso e hU
  · rintro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.image_mono f (hU s hs)
  · intro s
    let t := s.map (Function.Embedding.subtype (· ∈ S))
    have ht : t ⊆ S := by
      intro a ha
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
      exact a.property
    have eqn : (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ S.image f)) = t.image f := by
      simp only [t,Finset.map_map,Finset.map_eq_image,Finset.image_image]
      rfl
    rw [eqn,Finset.mem_sdiff,Finset.mem_sdiff,in_mapFaces f hf hU ht,
      in_mapFaces f hf (fun _ h => hU _ (hO h)) ht]

theorem mapFaces_cplx {V W : Type} [LinearOrder V] [LinearOrder W] (f : V → W)
    {U : Finset (Finset V)} (hU : IsComplex U) : IsComplex (mapFaces f U) := by
  classical
  refine ⟨?_,?_⟩
  · simpa [mapFaces] using Finset.mem_image_of_mem (Finset.image f) hU.1
  · intro s hs t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    let b := a.filter (fun x => f x ∈ t)
    refine Finset.mem_image.mpr ⟨b,hU.2 a ha b (Finset.filter_subset _ _),?_⟩
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (ht hx)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,hx⟩)

def zipSum {V W X Y : Type} (f : V → X) (g : W → Y) (t : V ⊕ₗ W) : X ⊕ₗ Y :=
  toLex (Sum.map f g (ofLex t))

theorem zip_joinFace {V W X Y : Type} [LinearOrder X] [LinearOrder Y]
    (f : V → X) (g : W → Y) (s : Finset V) (t : Finset W) :
    (F2.joinFace s t).image (zipSum f g) = F2.joinFace (s.image f) (t.image g) := by
  classical
  unfold F2.joinFace
  simp only [Finset.map_eq_image,Finset.image_image]
  change (s.disjSum t).image (toLex ∘ Sum.map f g) = _
  rw [← Finset.image_image]
  congr 1
  ext v
  rcases v with x|y <;> simp [Finset.mem_image,Sum.exists]

theorem mapFaces_join {V W X Y : Type} [LinearOrder V] [LinearOrder W]
    [LinearOrder X] [LinearOrder Y] (f : V → X) (g : W → Y)
    (U : Finset (Finset V)) (Z : Finset (Finset W)) :
    mapFaces (zipSum f g) (F16.join U Z) = F16.join (mapFaces f U) (mapFaces g Z) := by
  classical
  ext a
  change a ∈ mapFaces _ (F2.join U Z) ↔ a ∈ F2.join _ _
  constructor
  · intro ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨s,v⟩,hm,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hs,hv⟩ := Finset.mem_product.mp hm
    exact Finset.mem_image.mpr ⟨(s.image f,v.image g),Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hs,Finset.mem_image_of_mem _ hv⟩,(zip_joinFace f g s v).symm⟩
  · intro ha
    obtain ⟨⟨s,v⟩,hm,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hs,hv⟩ := Finset.mem_product.mp hm
    change s ∈ mapFaces f U at hs
    change v ∈ mapFaces g Z at hv
    obtain ⟨s',hs',rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v',hv',rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨(s',v'),Finset.mem_product.mpr ⟨hs',hv'⟩,rfl⟩,zip_joinFace f g s' v'⟩

def padVertex {V : Type} [LinearOrder V] (S : Finset V) (x : V) : WithTop S :=
  if h : x ∈ S then (⟨x,h⟩ : S) else ⊤

theorem pad_inj {V : Type} [LinearOrder V] (S : Finset V) : Set.InjOn (padVertex S) ↑S := by
  intro x hx y hy he
  change x ∈ S at hx
  change y ∈ S at hy
  simpa only [padVertex,dif_pos hx,dif_pos hy,WithTop.coe_eq_coe,Subtype.mk.injEq] using he

theorem mapFaces_diff {V W : Type} [LinearOrder V] [LinearOrder W] {S : Finset V} (f : V → W)
    (hf : Set.InjOn f ↑S) {U O : Finset (Finset V)} (hU : ∀ s ∈ U, s ⊆ S) (hO : O ⊆ U) :
    mapFaces f (U \ O) = mapFaces f U \ mapFaces f O := by
  ext t
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hu,ho⟩ := Finset.mem_sdiff.mp hs
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hu,
      fun h => ho ((in_mapFaces f hf (fun _ h => hU _ (hO h)) (hU s hu)).1 h)⟩
  · intro ht
    obtain ⟨hu,ho⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hs,fun h => ho (Finset.mem_image_of_mem _ h)⟩)

theorem mapFaces_dec {A B : Type} (d e : DecidableEq B) (f : A → B) (K : Finset (Finset A)) :
    @mapFaces _ _ d f K = @mapFaces _ _ e f K :=
  congrArg (fun i => @mapFaces _ _ i f K) (Subsingleton.elim d e)

set_option maxHeartbeats 450000 in
theorem padded_product {V W : Type} [LinearOrder V] [LinearOrder W]
    {X O : Finset (Finset V)} {Y D : Finset (Finset W)}
    (hX : IsComplex X) (hY : IsComplex Y) (hO : O = ∅ ∨ IsComplex O) (hD : D = ∅ ∨ IsComplex D)
    (hOX : O ⊆ X) (hDY : D ⊆ Y)
    {a b : ℤ} (hx : ∀ i < a, Subsingleton (relHomology X O i)) (hy : ∀ i < b, Subsingleton (relHomology Y D i))
    (n : ℤ) (hn : n < a+b+1) : Subsingleton (homology (F16.join (X \ O) (Y \ D)) n) := by
  classical
  let S := X.biUnion id
  let T := Y.biUnion id
  letI : Fintype (WithTop S) := inferInstanceAs (Fintype (Option S))
  letI : Fintype (WithTop T) := inferInstanceAs (Fintype (Option T))
  let f := padVertex S
  let g := padVertex T
  have hs (s : Finset V) (h : s ∈ X) : s ⊆ S := fun _ hh => Finset.mem_biUnion.mpr ⟨s,h,hh⟩
  have ht (t : Finset W) (h : t ∈ Y) : t ⊆ T := fun _ hh => Finset.mem_biUnion.mpr ⟨t,h,hh⟩
  have emptyOld {A B : Type} [LinearOrder A] [LinearOrder B] (q : A → B) {E : Finset (Finset A)}
      (h : E = ∅ ∨ IsComplex E) : mapFaces q E = ∅ ∨ IsComplex (mapFaces q E) := by
    rcases h with rfl|h
    · left; simp [mapFaces]
    · exact Or.inr (mapFaces_cplx q h)
  have incl {A B : Type} [LinearOrder A] [LinearOrder B] (q : A → B) {E Z : Finset (Finset A)} (h : E ⊆ Z) :
      mapFaces q E ⊆ mapFaces q Z := Finset.image_mono _ h
  have fresh {A : Type} [LinearOrder A] {Z : Finset (Finset A)} (R : Finset A) (h : ∀ s ∈ Z, s ⊆ R)
      (t : Finset (WithTop R)) (ht : t ∈ @mapFaces _ _ (LinearOrder.toDecidableEq (α := WithTop R)) (padVertex R) Z) : ⊤ ∉ t := by
    letI : DecidableEq (WithTop R) := LinearOrder.toDecidableEq
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    intro he
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
    simpa [padVertex,h s hs hx] using he
  have hh := product_step_below (⊤ : WithTop S) (⊤ : WithTop T)
    (mapFaces_cplx f hX) (mapFaces_cplx g hY) (emptyOld f hO) (emptyOld g hD) (incl f hOX) (incl g hDY)
    (fresh S hs) (fresh T ht) (a := a) (b := b)
    (fun i hi => by
      haveI := hx i hi
      exact (Classical.choice (homIso_mapFaces f (pad_inj S) hs hOX i)).symm.injective.subsingleton)
    (fun i hi => by
      haveI := hy i hi
      exact (Classical.choice (homIso_mapFaces g (pad_inj T) ht hDY i)).symm.injective.subsingleton) n hn
  have transRel {A : Type} [LinearOrder A] (U O N : Finset (Finset A))
      (h : ∀ s, s ∈ U ∧ s ∉ O ↔ s ∈ N) (hs : Subsingleton (relHomology U O n)) :
      Subsingleton (homology N n) := by
    have eqn : U \ O = N := Finset.ext (fun s => Finset.mem_sdiff.trans (h s))
    change Subsingleton (homology (U \ O) n) at hs
    rwa [eqn] at hs
  let Z := F16.join (X \ O) (Y \ D)
  have jEq := mapFaces_join f g (X \ O) (Y \ D)
  have peq := congrArg₂ F16.join (mapFaces_diff f (pad_inj S) hs hOX) (mapFaces_diff g (pad_inj T) ht hDY)
  have mapped := (mapFaces_dec (LinearOrder.toDecidableEq (α := WithTop S ⊕ₗ WithTop T)) _ (zipSum f g) Z).trans (jEq.trans peq)
  have hh' := transRel _ _ (@mapFaces _ _ (LinearOrder.toDecidableEq (α := WithTop S ⊕ₗ WithTop T)) (zipSum f g) Z) (by
    intro t
    rw [mapped]
    have jj {A B : Type} [LinearOrder A] [LinearOrder B] (U : Finset (Finset A)) (Y : Finset (Finset B)) :
        F16.join U Y = F2.join U Y := rfl
    simp only [jj,F2.JoinChain.mem_join,Finset.mem_union,Finset.mem_sdiff]
    tauto) hh

  let ST := F2.joinFace S T
  have hST : ∀ t ∈ Z, t ⊆ ST := by
    intro t htt
    obtain ⟨⟨s,v⟩,hm,rfl⟩ := Finset.mem_image.mp htt
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    intro x h
    have hh := (F2.JoinChain.mem_joinFace s v x).1 h
    apply (F2.JoinChain.mem_joinFace S T x).2
    rcases Finset.mem_disjSum.mp hh with ⟨a,ha,he⟩ | ⟨a,ha,he⟩
    · exact Finset.mem_disjSum.mpr (Or.inl ⟨a,hs s (Finset.mem_sdiff.mp hx).1 ha,he⟩)
    · exact Finset.mem_disjSum.mpr (Or.inr ⟨a,ht v (Finset.mem_sdiff.mp hy).1 ha,he⟩)
  have hfg : Set.InjOn (zipSum f g) ↑ST := by
    intro x hx y hy h
    have ax := (F2.JoinChain.mem_joinFace S T x).1 hx
    have ay := (F2.JoinChain.mem_joinFace S T y).1 hy
    change Sum.map f g (ofLex x) = Sum.map f g (ofLex y) at h
    apply ofLex.injective
    generalize ofLex x = xx at ax h ⊢
    generalize ofLex y = yy at ay h ⊢
    cases xx with
    | inl a =>
      cases yy with
      | inl b => exact congrArg Sum.inl (pad_inj S (by simpa using ax) (by simpa using ay) (Sum.inl.inj h))
      | inr b => contradiction
    | inr a =>
      cases yy with
      | inl b => contradiction
      | inr b => exact congrArg Sum.inr (pad_inj T (by simpa using ax) (by simpa using ay) (Sum.inr.inj h))
  have e := homIso_mapFaces (zipSum f g) hfg hST (Finset.empty_subset Z) n
  have liftAbs {A B : Type} [LinearOrder A] [LinearOrder B] {q : A → B} {K : Finset (Finset A)}
      (e : Nonempty (relHomology K ∅ n ≃ₗ[ℤ] relHomology (mapFaces q K) (mapFaces q ∅) n))
      (h : Subsingleton (homology (mapFaces q K) n)) : Subsingleton (homology K n) := by
    change Nonempty (homology (K \ ∅) n ≃ₗ[ℤ] homology (mapFaces q K \ mapFaces q ∅) n) at e
    rw [show mapFaces q ∅ = ∅ by simp [mapFaces],Finset.sdiff_empty,Finset.sdiff_empty] at e
    exact (Classical.choice e).injective.subsingleton
  exact liftAbs (q:=zipSum f g) (K:=Z) e hh'

/-- Dimension of a finite family join, including the empty family. -/
theorem dim_joinFamily {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (hK : ∀ j, IsComplex (K j)) :
    dim (F18.joinF K) = (∑ j, (dim (K j) + 1)) - 1 := by
  classical
  have hsup : (F18.joinF K).sup Finset.card = ∑ j, (K j).sup Finset.card := by
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.card_map,Finset.card_sigma]
      exact Finset.sum_le_sum (fun j _ => Finset.le_sup (f := Finset.card) (Fintype.mem_piFinset.mp ht j))
    · have top (j : Fin r) : ∃ t ∈ K j, (K j).sup Finset.card = t.card := by
        obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (K j) Finset.card ⟨∅,(hK j).1⟩
        exact ⟨t,ht,le_antisymm (Finset.sup_le hm) (Finset.le_sup ht)⟩
      choose t ht hcard using top
      have hm : (Finset.univ.sigma t).map toLex.toEmbedding ∈ F18.joinF K :=
        Finset.mem_image.mpr ⟨t,Fintype.mem_piFinset.mpr ht,rfl⟩
      have hh := Finset.le_sup (f := Finset.card) hm
      simpa only [Finset.card_map,Finset.card_sigma,hcard] using hh
  simp [dim,hsup]

def splitJoin {r : ℕ} (V : Fin (r+1) → Type) :
    (V 0 ⊕ₗ (Σₗ j : Fin r, V j.succ)) ≃ (Σₗ j, V j) where
  toFun := fun t => match ofLex t with
    | .inl x => toLex ⟨0,x⟩
    | .inr y => toLex ⟨(ofLex y).1.succ,(ofLex y).2⟩
  invFun := fun t => Fin.cases (motive := fun j => V j → V 0 ⊕ₗ (Σₗ k : Fin r, V k.succ))
    (fun x => toLex (.inl x)) (fun k y => toLex (.inr (toLex ⟨k,y⟩))) (ofLex t).1 (ofLex t).2
  left_inv := by
    rintro (x | ⟨j,y⟩)
    · rfl
    · rfl
  right_inv := by
    rintro ⟨j,y⟩
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl

theorem splitJoin_map {r : ℕ} {V : Fin (r+1) → Type} [∀ j, LinearOrder (V j)]
    (s : Finset (V 0 ⊕ₗ (Σₗ j : Fin r, V j.succ))) :
    (∀ x, toLex (⟨0,x⟩ : Σ j,V j) ∈ s.map (splitJoin V).toEmbedding ↔ x ∈ F2.joinL s) ∧
    ∀ (j : Fin r) x, toLex (⟨j.succ,x⟩ : Σ j,V j) ∈ s.map (splitJoin V).toEmbedding ↔
      toLex (⟨j,x⟩ : Σ j : Fin r,V j.succ) ∈ F2.joinR s := by
  constructor
  · intro x
    change (splitJoin V) (toLex (.inl x)) ∈ s.map (splitJoin V).toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    change toLex (.inl x) ∈ s ↔ _
    rw [← F2.JoinChain.joinFace_joinL_joinR s]
    simp [F2.JoinChain.mem_joinFace,F2.JoinChain.joinL_joinFace]
  · intro j x
    change (splitJoin V) (toLex (.inr (toLex (⟨j,x⟩ : Σ k : Fin r,V k.succ)))) ∈ s.map (splitJoin V).toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    change toLex (.inr (toLex (⟨j,x⟩ : Σ k : Fin r,V k.succ))) ∈ s ↔ _
    rw [← F2.JoinChain.joinFace_joinL_joinR s]
    simp [F2.JoinChain.mem_joinFace,F2.JoinChain.joinR_joinFace]

theorem splitJoin_relabel {r : ℕ} {V : Fin (r+1) → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) :
    F4.relabel (splitJoin V) (F16.join (K 0) (F18.joinF (fun j : Fin r => K j.succ))) = F18.joinF K := by
  classical
  apply F4.RelPreds.relabel_ext
  intro s
  rw [F4.RelPreds.mem_relabel_map,F18.mem_joinF_iff]
  change s ∈ F2.join (K 0) (F18.joinF (fun j : Fin r => K j.succ)) ↔ _
  rw [F2.JoinChain.mem_join,F18.mem_joinF_iff]
  obtain ⟨h0,hs⟩ := splitJoin_map s
  constructor
  · rintro ⟨h,h'⟩ j
    induction j using Fin.cases with
    | zero => exact ⟨_,h,h0⟩
    | succ j =>
      obtain ⟨t,ht,he⟩ := h' j
      exact ⟨t,ht,fun x => (hs j x).trans (he x)⟩
  · intro h
    obtain ⟨t,ht,he⟩ := h 0
    have hEq : F2.joinL s = t := by ext x; exact (h0 x).symm.trans (he x)
    refine ⟨hEq ▸ ht,fun j => ?_⟩
    obtain ⟨t,ht,he⟩ := h j.succ
    exact ⟨t,ht,fun x => (hs j x).symm.trans (he x)⟩

noncomputable def famSlice {r : ℕ} {V : Fin r → Type} (j : Fin r) (t : Finset (Σₗ j,V j)) : Finset (V j) :=
  t.preimage (fun x => toLex (⟨j,x⟩ : Σ k,V k)) (fun _ _ _ _ h => F18.JoinApi.toLex_mk_inj_same.mp h)

theorem mem_join_family {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j,V j)) :
    s ∈ F18.joinF K ↔ ∀ j, famSlice j s ∈ K j := by
  rw [F18.mem_joinF_iff]
  constructor
  · intro h j
    obtain ⟨t,ht,he⟩ := h j
    have eqn : famSlice j s = t := by ext v; exact Finset.mem_preimage.trans (he v)
    rwa [eqn]
  · intro h j
    exact ⟨_,h j,fun x => (Finset.mem_preimage (f := fun x : V j => toLex (⟨j,x⟩ : Σ k,V k))).symm⟩

theorem family_old_data {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (U O : ∀ j, Finset (Finset (V j))) (hU : ∀ j, IsComplex (U j)) (hO : ∀ j, O j = ∅ ∨ IsComplex (O j))
    (hsub : ∀ j, O j ⊆ U j) :
    let X := F18.joinF U
    let N := F18.joinF (fun j => U j \ O j)
    let E := X \ N
    (E = ∅ ∨ IsComplex E) ∧ E ⊆ X ∧ X \ E = N := by
  classical
  dsimp only
  let X := F18.joinF U
  let N := F18.joinF (fun j => U j \ O j)
  change ((X \ N) = ∅ ∨ IsComplex (X \ N)) ∧ (X \ N) ⊆ X ∧ X \ (X \ N) = N
  have hn : N ⊆ X := by
    intro s hs
    apply (mem_join_family U s).2
    intro j
    exact (Finset.mem_sdiff.mp ((mem_join_family _ s).1 hs j)).1
  have down (s : Finset (Σₗ j,V j)) (hs : s ∈ X \ N) (t : Finset (Σₗ j,V j)) (ht : t ⊆ s) :
      t ∈ X \ N := by
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hs
    have htX := (F18.joinF_isComplex U hU).2 s hs t ht
    refine Finset.mem_sdiff.mpr ⟨htX,fun htN => hn ?_⟩
    apply (mem_join_family _ s).2
    intro j
    refine Finset.mem_sdiff.mpr ⟨(mem_join_family U s).1 hs j,fun hOface => ?_⟩
    have ho := (Finset.mem_sdiff.mp ((mem_join_family _ t).1 htN j)).2
    apply ho
    rcases hO j with he|hc
    · simp [he] at hOface
    · exact hc.2 _ hOface _ (fun _ h => Finset.mem_preimage.mpr (ht ((Finset.mem_preimage (f := fun x : V j => toLex (⟨j,x⟩ : Σ k,V k))).mp h)))
  refine ⟨?_,Finset.sdiff_subset,?_⟩
  · by_cases h : X \ N = ∅
    · exact Or.inl h
    · obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr h
      exact Or.inr ⟨down _ hs ∅ (Finset.empty_subset _),down⟩
  · ext s
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨hs,hh⟩ => Classical.byContradiction (fun h => hh ⟨hs,h⟩),fun h => ⟨hn h,fun h' => h'.2 h⟩⟩

set_option maxHeartbeats 800000 in
/-- The new faces of a product of relative pairs are the join of the new faces.
This estimate uses augmented relative homology and includes a void old part. -/
theorem joinFamily_below : ∀ {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (U O : ∀ j, Finset (Finset (V j))) (d : Fin r → ℤ),
    (∀ j, IsComplex (U j)) → (∀ j, O j = ∅ ∨ IsComplex (O j)) → (∀ j, O j ⊆ U j) →
    (∀ j i, i < d j → Subsingleton (relHomology (U j) (O j) i)) →
    ∀ n < (∑ j, (d j + 1)) - 1, Subsingleton (homology (F18.joinF (fun j => U j \ O j)) n) := by
  classical
  intro r
  induction r with
  | zero =>
    intro V inst U O d hU hO hsub hfac n hn
    exact homology_below_neg_one _ n (by simpa using hn)
  | succ r ih =>
    intro V inst U O d hU hO hsub hfac n hn
    let U' := fun j : Fin r => U j.succ
    let O' := fun j : Fin r => O j.succ
    let X := F18.joinF U'
    let N := F18.joinF (fun j => U' j \ O' j)
    let E := X \ N
    obtain ⟨hc,hEX,he⟩ := family_old_data U' O' (fun j => hU j.succ) (fun j => hO j.succ) (fun j => hsub j.succ)
    let b := (∑ j : Fin r, (d j.succ + 1)) - 1
    have van := @ih (fun j : Fin r => V j.succ) _ U' O' (fun j => d j.succ)
      (fun j => hU j.succ) (fun j => hO j.succ) (fun j => hsub j.succ) (fun j => hfac j.succ)
    have hstep (i : ℤ) (hi : i < b) : Subsingleton (relHomology X E i) := by
      change Subsingleton (homology (X \ E) i)
      rw [show X \ E = N from he]
      exact van i hi
    have hh := padded_product (hU 0) (F18.joinF_isComplex U' (fun j => hU j.succ)) (hO 0) hc (hsub 0) hEX
      (hfac 0) hstep n (by rw [Fin.sum_univ_succ] at hn; dsimp [b]; omega)
    change Subsingleton (homology (F16.join (U 0 \ O 0) (X \ E)) n) at hh
    rw [show X \ E = N from he] at hh
    let K := fun j => U j \ O j
    have eqn := splitJoin_relabel (V:=V) K
    have iso := (F11.Iso.homIso_relabel (splitJoin V) (F16.join (K 0) (F18.joinF (fun j : Fin r => K j.succ)))).2 n
    rw [eqn] at iso
    haveI := hh
    exact (Classical.choice iso).symm.injective.subsingleton

theorem normalize_at_vector_dom (v : Q.G) (q : Q.B →₀ ℝ) (hv : vec Q v q = q)
    (hfix : ∀ x, vec Q v x = x → ∀ g : Q.G, vec Q g q = q → vec Q g x = x) :
    ∃ w : Q.G, ∃ S : Finset Q.B,
      vec Q w q ∈ F8.closedChamber Q.M ∧ IsNF Q S (w*v*w⁻¹) 1 ∧
      (∀ g : Q.G, g ∈ parabolic Q.cs ↑S ↔ vec Q (w⁻¹*g*w) q = q) := by
  classical
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs q
  let S := (F9.wallIndices Q.M (vec Q w q)).toFinset
  have hstab (g : Q.G) : g ∈ parabolic Q.cs ↑S ↔ vec Q g (vec Q w q) = vec Q w q := by
    have h := F9.Glue.fix_iff_mem_parabolic Q.cs hw g
    change g ∈ F9.parabolic Q.cs (↑S) ↔ _
    rw [show (↑S : Set Q.B) = F9.wallIndices Q.M (vec Q w q) by simp [S]]
    exact h.symm
  have hv' : w*v*w⁻¹ ∈ parabolic Q.cs ↑S := by
    apply (hstab _).2
    rw [mul_assoc,vec_mul,vec_mul,vec_inv,hv]
  refine ⟨w,S,hw,⟨fun _ => Iff.rfl,hv',?_⟩,fun g => (hstab g).trans (fixed_conj Q g w q).symm⟩
  intro x
  have hd : dlin Q (1 : Equiv.Perm Q.B) x = x := by
    change Finsupp.mapDomain id x = x
    rw [Finsupp.mapDomain_id]
  change vec Q (w*v*w⁻¹) (dlin Q 1 x) = x ↔ _
  rw [hd]
  constructor
  · intro h
    refine ⟨?_,rfl⟩
    have hx : vec Q v (vec Q w⁻¹ x) = vec Q w⁻¹ x :=
      (fixed_conj Q v w⁻¹ x).1 (by simpa only [inv_inv] using h)
    intro i hi
    let g := Q.cs.simple i
    have hg : g ∈ parabolic Q.cs ↑S :=
      Subgroup.subset_closure ⟨i,hi,rfl⟩
    have hh := hfix _ hx (w⁻¹*g*w) ((fixed_conj Q g w q).2 ((hstab g).1 hg))
    have hwx : vec Q w (vec Q w⁻¹ x) = x :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
    simpa only [hwx] using (fixed_conj Q g w (vec Q w⁻¹ x)).1 hh
  · rintro ⟨hs,_⟩
    exact parabolic_fixes Q S hs hv'

/-- A block admits a numerical tie-breaking order on its left parabolic cosets. -/
theorem exists_block_order : ∃ tb : Q.G → ℕ, IsBlockOrder Q L tb := by
  classical
  letI := Fintype.ofFinite Q.G
  let H := parabolic Q.cs (↑L : Set Q.B)
  let D (x : Q.G) := Finset.univ.filter (fun y : Q.G => y*x⁻¹ ∈ H)
  have memD (x y : Q.G) : y ∈ D x ↔ y*x⁻¹ ∈ H := by simp [D]
  have same (x y : Q.G) : D x = D y ↔ y*x⁻¹ ∈ H := by
    constructor
    · intro h
      apply (memD x y).1
      rw [h]
      exact (memD y y).2 (by simp)
    · intro hy
      ext v
      rw [memD,memD]
      constructor
      · intro hv
        have ht := H.mul_mem hv (H.inv_mem hy)
        simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using ht
      · intro hv
        have ht := H.mul_mem hv hy
        simpa only [mul_assoc,inv_mul_cancel_left] using ht
  have hkap_le (x y : Q.G) (h : y*x⁻¹ ∈ H) : kap Q L x ≤ kap Q L y := by
    obtain ⟨z,⟨g,hg,hz⟩,hm⟩ := exists_min_frame Q L y
    rw [← hm]
    apply Nat.sInf_le
    exact ⟨g*(y*x⁻¹),H.mul_mem hg h, congrArg Q.cs.length (by rw [hz]; group)⟩
  let M := Fintype.card (Finset Q.G)
  let key (x : Q.G) := Fintype.equivFin (Finset Q.G) (D x)
  let tb (x : Q.G) := kap Q L x * M + (key x).val
  have hlt (x y : Q.G) (h : kap Q L x < kap Q L y) : tb x < tb y := by
    calc
      tb x < (kap Q L x + 1)*M := by
        dsimp only [tb]
        rw [Nat.add_mul,one_mul]
        exact Nat.add_lt_add_left (key x).isLt _
      _ ≤ kap Q L y * M := Nat.mul_le_mul_right M h
      _ ≤ tb y := Nat.le_add_right _ _
  refine ⟨tb,fun x y => ?_,hlt⟩
  constructor
  · intro he
    have hk : kap Q L x = kap Q L y := le_antisymm
      (le_of_not_gt (fun h => (hlt y x h).ne he.symm)) (le_of_not_gt (fun h => (hlt x y h).ne he))
    apply (same x y).1
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    change (key x).val = (key y).val
    change kap Q L x * M + _ = kap Q L y * M + _ at he
    rw [hk] at he
    exact Nat.add_left_cancel he
  · intro hy
    have hk := le_antisymm (hkap_le x y hy) (hkap_le y x (by
      simpa only [mul_inv_rev,inv_inv] using H.inv_mem hy))
    dsimp only [tb,key]
    rw [hk,(same x y).2 hy]

/-- The transverse vector can be evaluated at the frame of any sheet
representative in a block. -/
theorem new_iff_sheet_max (ho : IsBlockOrder Q L tb)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hc : E ∈ F8.closedChamber Q.M)
    (hE : ∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    let q := vec Q (b*cw Q)⁻¹ E
    σ ∉ Kbefore Q F u 1 L tb b ↔
      ∀ g : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g q) i ≤ q i := by
  obtain ⟨z,hz⟩ := exists_min_frame Q L b
  have hq := sheet_vector Q L b z ((parabolic Q.cs ↑L).one_mem) hz E (fun g hg => (hE g).2 hg)
  simp only [one_mul] at hq
  simpa only [hq] using (new_iff_stabilizer_max Q F u L tb b z ho hz hσ E hc hE)

theorem normalize_component_dom (hnf : IsNF Q L u 1) (C : CoxFactor)
    (v : C.G) (q : C.B →₀ ℝ) (hv : vec C v q = q)
    (j : (C.B →₀ ℝ) → (Q.B →₀ ℝ)) (hj : Function.Injective j)
    (ι : C.G →* Q.G) (ha : ∀ g x, j (vec C g x) = vec Q (ι g) (j x))
    (hu : ∀ x, j (vec C v x) = vec Q u (j x))
    (hs : ∀ g, vec C g q = q → ι g ∈ parabolic Q.cs ↑L) :
    ∃ w : C.G, ∃ S : Finset C.B, vec C w q ∈ F8.closedChamber C.M ∧ IsNF C S (w*v*w⁻¹) 1 ∧
      (∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ vec C (w⁻¹*g*w) q = q) := by
  apply normalize_at_vector_dom C v q hv
  intro x hx g hg
  have h : pLin Q u 1 (j x) = j x := by
    change vec Q u (Finsupp.mapDomain id (j x)) = _
    rw [Finsupp.mapDomain_id,← hu,hx]
  apply hj
  rw [ha]
  exact parabolic_fixes Q L ((hnf.2.2 _).1 h).1 (hs g hg)

theorem restricted_normal_form_at (hnf : IsNF Q L u 1) (C : CoxFactor) (v : C.G)
    (j : (C.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (hj : Function.Injective j)
    (ι : C.G →* Q.G) (ha : ∀ g x, j (vec C g x) = vec Q (ι g) (j x))
    (hu : ∀ x, j (vec C v x) = vec Q u (j x))
    (hdisp : ∀ i E, vec Q (ι (C.cs.simple i)) E - E ∈ j.range) :
    ∀ (E : Q.B →₀ ℝ) (q : C.B →₀ ℝ),
    (∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) →
    (∀ a, form C a q = form Q (j a) E) →
    ∃ w : C.G, ∃ S : Finset C.B, vec C w q ∈ F8.closedChamber C.M ∧ IsNF C S (w*v*w⁻¹) 1 ∧
      (∀ g : C.G, vec C g (vec C w q) = vec C w q ↔ g ∈ parabolic C.cs ↑S) ∧
      ∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ ι (w⁻¹*g*w) ∈ parabolic Q.cs ↑L := by
  classical
  intro E q hE hq
  have he := (hE u).2 hnf.2.1
  have hf (g : C.G) : vec C g q = q ↔ ι g ∈ parabolic Q.cs ↑L := by
    rw [← hE]
    have h (a : C.B →₀ ℝ) : form C a (vec C g q) = form Q (j a) (vec Q (ι g) E) := by
      rw [← form_move,hq,ha,map_inv,form_move]
    constructor
    · intro hg
      let t := vec Q (ι g) E - E
      obtain ⟨a,hat⟩ := displacement Q C ι j.range hdisp g E
      change j a = t at hat
      by_contra hn
      have hpos := F8.geometricForm_pos Q.cs t (sub_ne_zero.mpr hn)
      change 0 < form Q t (vec Q (ι g) E - E) at hpos
      rw [← hat,map_sub,← h,hg,hq,sub_self] at hpos
      exact (lt_irrefl _ hpos)
    · intro hg
      exact eq_of_pairings C _ _ (fun a => by rw [h,hg,hq])
  have hv : vec C v q = q := by
    apply eq_of_pairings C
    intro a
    have ht := hu (vec C v⁻¹ a)
    rw [show vec C v (vec C v⁻¹ a) = a from
      F16.Glue.geometricRepresentation_apply_inv_apply C.cs v a] at ht
    calc
      form C a (vec C v q) = form C (vec C v⁻¹ a) q := (form_move C v a q).symm
      _ = form Q (j (vec C v⁻¹ a)) E := hq _
      _ = form Q (vec Q u (j (vec C v⁻¹ a))) (vec Q u E) :=
        (F16.Glue.geometricForm_geometricRepresentation Q.cs u _ _).symm
      _ = form C a q := by rw [he,← ht,hq]
  obtain ⟨w,S,hw,hn,hs⟩ := normalize_component_dom Q u L hnf C v q hv j hj ι ha hu (fun g h => (hf g).1 h)
  exact ⟨w,S,hw,hn,fun g => (fixed_conj C g w q).symm.trans (hs g).symm,
    fun g => (hs g).trans (hf _)⟩

theorem parabolic_component_nf_at (hnf : IsNF Q L u 1) (C : CoxFactor) (e : C.B → Q.B)
    (hein : Function.Injective e) (hM : ∀ i j, C.M i j = Q.M (e i) (e j))
    (ι : C.G →* Q.G) (hi : ∀ i, ι (C.cs.simple i) = Q.cs.simple (e i)) (z : Q.G) (v : C.G)
    (hv : ∀ a, vec Q (z⁻¹*u*z) (Finsupp.mapDomain e a) = Finsupp.mapDomain e (vec C v a)) :
    ∀ (E : Q.B →₀ ℝ) (q : C.B →₀ ℝ),
    (∀ g : Q.G, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) →
    (∀ k, form C (simpleRoot k) q = form Q (simpleRoot (e k)) (vec Q z⁻¹ E)) →
    ∃ w : C.G, ∃ S : Finset C.B, vec C w q ∈ F8.closedChamber C.M ∧ IsNF C S (w*v*w⁻¹) 1 ∧
      (∀ g : C.G, vec C g (vec C w q) = vec C w q ↔ g ∈ parabolic C.cs ↑S) ∧
      ∀ g : C.G, g ∈ parabolic C.cs ↑S ↔ z * ι (w⁻¹*g*w) * z⁻¹ ∈ parabolic Q.cs ↑L := by
  classical
  intro E q hE hpair
  let j := (grp Q z).comp (Finsupp.lmapDomain ℝ ℝ e)
  let f := (MulAut.conj z).toMonoidHom.comp ι
  have hj : Function.Injective j := (F16.Glue.geometricRepresentation_apply_injective Q.cs z).comp
    (Finsupp.mapDomain_injective hein)
  have cancel (g : Q.G) (a : Q.B →₀ ℝ) :
      vec Q (z*g*z⁻¹) (vec Q z a) = vec Q z (vec Q g a) := by
    rw [mul_assoc,vec_mul,vec_mul,vec_inv]
  have ha (g : C.G) (a : C.B →₀ ℝ) : j (vec C g a) = vec Q (f g) (j a) := by
    change vec Q z _ = vec Q (z*ι g*z⁻¹) (vec Q z _)
    rw [cancel]
    exact congrArg (vec Q z) (F49.BaseApi.transport_apply Q.cs C.cs e hM ι hi g a).symm
  have hu (a : C.B →₀ ℝ) : j (vec C v a) = vec Q u (j a) := by
    change vec Q z (Finsupp.mapDomain e (vec C v a)) = vec Q u (vec Q z _)
    rw [← hv,← vec_mul,← vec_mul,show z*(z⁻¹*u*z) = u*z by group] <;> rfl
  have hd (i : C.B) (E : Q.B →₀ ℝ) : vec Q (f (C.cs.simple i)) E - E ∈ j.range := by
    let H := vec Q z⁻¹ E
    let c := -(2 * form Q (simpleRoot (e i)) H)
    refine ⟨c • simpleRoot i,?_⟩
    change vec Q z (Finsupp.mapDomain e (c • simpleRoot i)) = vec Q (z*ι (C.cs.simple i)*z⁻¹) E - E
    rw [hi,mul_assoc,vec_mul,vec_mul]
    change vec Q z (Finsupp.mapDomain e (c • simpleRoot i)) = vec Q z (vec Q (Q.cs.simple (e i)) H) - E
    have hroot : Finsupp.mapDomain e (c • simpleRoot i) = c • simpleRoot (e i) := by
      change Finsupp.lmapDomain ℝ ℝ e (c • simpleRoot i) = _
      rw [map_smul]
      exact congrArg (c • ·) (F58.XjApi.simpleRoot_mapDomain e i).symm
    have hh : vec Q z H = E := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z E
    rw [hroot,show vec Q (Q.cs.simple (e i)) H = H - (2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i) from
      F16.Glue.geometricRepresentation_simple_apply Q.cs _ _,show vec Q z (H - (2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) =
      vec Q z H - vec Q z ((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) from map_sub _ _ _,hh]
    dsimp only [c]
    rw [neg_smul,show vec Q z (-((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i))) =
      -vec Q z ((2 * form Q (simpleRoot (e i)) H) • simpleRoot (e i)) from map_neg _ _]
    abel
  apply restricted_normal_form_at Q u L hnf C v j hj f ha hu hd E q hE
  have hsimple (k : C.B) : form C (simpleRoot k) q = form Q (j (simpleRoot k)) E := by
    rw [hpair]
    change _ = form Q (vec Q z (Finsupp.mapDomain e (simpleRoot k))) E
    rw [← F58.XjApi.simpleRoot_mapDomain e k]
    exact (form_move Q z⁻¹ _ _).symm.trans (by rw [inv_inv])
  intro a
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

/-- After moving the projected transverse vector into the dominant chamber, the
new-face criterion uses its unshifted projection acted on by the white word. -/
theorem new_iff_normalized_projection
    (v w : Q.G) (q : Q.B →₀ ℝ) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F (w*v*w⁻¹) 1 L w) :
    σ ∉ Kbefore Q F (w*v*w⁻¹) 1 L tb w ↔
      ∀ g : Q.G, (∀ a ∈ σ, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g (vec Q (cw Q) q)) i ≤ vec Q (cw Q) q i := by
  have h := new_iff_sheet_max Q F (w*v*w⁻¹) L tb w ho hs (vec Q w q) hw hst
  have hinv : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  simpa only [mul_inv_rev,vec_mul,vec_inv,hinv] using h

/-- Translation of all points, including both points of a paired atom. -/
noncomputable def moveFace (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    Finset (AtomOf (CPFVtx Q.B)) :=
  s.image (F43.Shared.amap (act Q.cs w))

theorem act_inverse (w : Q.G) (x : CPFVtx Q.B) : act Q.cs w⁻¹ (act Q.cs w x) = x := by
  apply F58.ProjApi.cpfvtx_eq
  · rfl
  · exact vec_inv Q w x.pt

theorem moveFace_inv (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w⁻¹ (moveFace Q w s) = s := by
  classical
  have h (a : AtomOf (CPFVtx Q.B)) :
      F43.Shared.amap (act Q.cs w⁻¹) (F43.Shared.amap (act Q.cs w) a) = a := by
    cases a with
    | mk v =>
      apply congrArg AtomOf.mk
      change (v.image (act Q.cs w)).image (act Q.cs w⁻¹) = v
      simp [Finset.image_image,Function.comp_def,act_inverse]
  simp [moveFace,Finset.image_image,Function.comp_def,h]

theorem moveFace_mem (w : Q.G) {s : Finset (AtomOf (CPFVtx Q.B))} (hs : s ∈ piece Q (some F) u 1) :
    moveFace Q w s ∈ piece Q (some F) (w*u*w⁻¹) 1 := by
  classical
  let X := cpf Q.cs Q.chi
  let T := pieceT Q (some F) u 1
  let T' := pieceT Q (some F) (w*u*w⁻¹) 1
  let f := act Q.cs w
  have hX := F16.cpf_isComplex Q.cs Q.chi
  have hA : IsSimpAut X f := aut_of_injective_face_map X hX f
    (fun s hs => F16.act_mem_cpf Q.cs Q.chi s hs w)
    (fun _ _ _ _ he => by simpa only [f,act_inverse] using congrArg (act Q.cs w⁻¹) he)
  have ht : Set.MapsTo T ↑(verts X) ↑(verts X) := by
    intro x hx
    rw [show T x = Fx Q.chi F (act Q.cs u x) from untwisted_T Q F u x]
    exact (F44.jvtgt Q F).1.1.mapsTo (F44.Vert.act_mem_verts Q.cs Q.chi u hx)
  have hcomm (x : CPFVtx Q.B) (hx : x ∈ verts X) : f (T x) = T' (f x) := by
    change act Q.cs w (pieceT Q (some F) u 1 x) = pieceT Q (some F) (w*u*w⁻¹) 1 (act Q.cs w x)
    rw [untwisted_T,untwisted_T,← (F44.jvtgt Q F).2.1 w _ (F44.Vert.act_mem_verts Q.cs Q.chi u hx),
      F58.TransApi.act_act,F58.TransApi.act_act,show w*u*w⁻¹*w = w*u by group]
  exact ((F43.Transport.vmap_orbitC X X T T' f hX hX ht hA.1 hA.2 hcomm).2.1 s
    (F18.JoinApi.face_subset_verts _ (piece_complex Q F u 1) s hs)).1 hs

theorem moveFace_piece (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w s ∈ piece Q (some F) (w*u*w⁻¹) 1 ↔ s ∈ piece Q (some F) u 1 := by
  refine ⟨fun hs => ?_, moveFace_mem Q F u w⟩
  have h := moveFace_mem Q F (w*u*w⁻¹) w⁻¹ hs
  simpa only [moveFace_inv,inv_inv,show w⁻¹*(w*u*w⁻¹)*w = u by group] using h

/-- Sheet membership of a translated face, with the point coordinate
transformed and root labels preserved. -/
theorem moveFace_sheet (w t : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    InSheet Q (w*t) (moveFace Q w s) ↔ InSheet Q t s := by
  classical
  constructor
  · intro h a ha x hx
    have he := h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem (act Q.cs w) hx)
    change vec Q w x.pt = vec Q (w*t) (xv Q.chi x.root) at he
    rw [vec_mul] at he
    exact F16.Glue.geometricRepresentation_apply_injective Q.cs w he
  · intro h a ha x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    change vec Q w y.pt = vec Q (w*t) (xv Q.chi y.root)
    rw [vec_mul,h c hc y hy]

theorem moveFace_block (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w s ∈ Ublk Q F (w*u*w⁻¹) 1 L w ↔
      s ∈ piece Q (some F) u 1 ∧ ∃ g : Q.G, w*g*w⁻¹ ∈ parabolic Q.cs ↑L ∧ InSheet Q g s := by
  classical
  rw [Ublk, Finset.mem_filter,moveFace_piece]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,hh,hs⟩
    refine ⟨w⁻¹*h*w,?_,(moveFace_sheet Q w _ s).1 ?_⟩
    · rwa [show w*(w⁻¹*h*w)*w⁻¹ = h by group]
    · rwa [show w*(w⁻¹*h*w) = h*w by group]
  · rintro ⟨g,hg,hs⟩
    refine ⟨w*g*w⁻¹,hg,?_⟩
    rw [show w*g*w⁻¹*w = w*g by group]
    exact (moveFace_sheet Q w g s).2 hs

theorem moveAtom_negative (w : Q.G) (a : AtomOf (CPFVtx Q.B)) :
    IsNAtom Q F (F43.Shared.amap (act Q.cs w) a) ↔ IsNAtom Q F a := by
  classical
  change ((a.val.image (act Q.cs w)).Nonempty ∧ _) ↔ _
  rw [Finset.image_nonempty]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    exact h (act Q.cs w x) (Finset.mem_image_of_mem _ hx)
  · intro h x hx
    obtain ⟨y,hm,rfl⟩ := Finset.mem_image.mp hx
    exact h y hm

/-- The point translation used in normal form leaves all lambda labels
and their pointwise stabilizer fixed. -/
theorem moveFace_label_fixer (w g : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    (∀ a ∈ moveFace Q w s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) ↔
       ∀ a ∈ s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root := by
  classical
  constructor
  · intro h a ha x hx
    exact h _ (Finset.mem_image_of_mem _ ha) (act Q.cs w x) (Finset.mem_image_of_mem (act Q.cs w) hx)
  · intro h d hd x hx
    obtain ⟨a,hm,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact h a hm y hy

/-- A normalized new face is characterized entirely by the raw face,
the stabilizer of its sheet, and its projected frame vector. -/
theorem moveFace_new (w : Q.G) (q : Q.B →₀ ℝ) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) (s : Finset (AtomOf (CPFVtx Q.B))) :
    moveFace Q w s ∈ Ublk Q F (w*u*w⁻¹) 1 L w \ Oblk Q F (w*u*w⁻¹) 1 L tb w ↔
      (s ∈ piece Q (some F) u 1 ∧ ∃ g : Q.G, vec Q g q = q ∧ InSheet Q g s) ∧
      ∀ g : Q.G, (∀ a ∈ s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
        ∀ i, (vec Q g (vec Q (cw Q) q)) i ≤ vec Q (cw Q) q i := by
  classical
  have hstab (g : Q.G) : w*g*w⁻¹ ∈ parabolic Q.cs ↑L ↔ vec Q g q = q := by
    rw [← hst,← fixed_conj]
    rw [show w⁻¹*(w*g*w⁻¹)*w = g by group]
  have hmem := moveFace_block Q F u L w s
  simp only [hstab] at hmem
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hs,ho'⟩
    refine ⟨hmem.1 hs,?_⟩
    have hnew : moveFace Q w s ∉ Kbefore Q F (w*u*w⁻¹) 1 L tb w :=
      fun h => ho' (Finset.mem_filter.mpr ⟨hs,h⟩)
    exact fun g hg => (new_iff_normalized_projection Q F L tb u w q hw hst ho hs).1 hnew g
      ((moveFace_label_fixer Q w g s).2 hg)
  · rintro ⟨h₁,h₂⟩
    have hs := hmem.2 h₁
    refine ⟨hs,fun h => ?_⟩
    apply (new_iff_normalized_projection Q F L tb u w q hw hst ho hs).2 _ ((Finset.mem_filter.mp h).2)
    exact fun g hg => h₂ g ((moveFace_label_fixer Q w g s).1 hg)

/-- To check that the normalized component block contains no negative atom,
it suffices to check singleton faces on the raw identity sheet. -/
theorem normalized_nfree_of_sheet (w : Q.G) (hnf : IsNF Q L (w*u*w⁻¹) 1)
    (h : ∀ a : AtomOf (CPFVtx Q.B), {a} ∈ piece Q (some F) u 1 →
      InSheet Q 1 {a} → ¬ IsNAtom Q F a) :
    Ablk Q F (w*u*w⁻¹) 1 L w = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  let v := w*u*w⁻¹
  let A := Ablk Q F v 1 L w
  have hh := negative_face Q F v L w hnf
  have hsub : {a} ⊆ A := Finset.singleton_subset_iff.mpr ha
  have hs := (piece_complex Q F v 1).2 A hh {a} hsub
  have hA := common_sheet_of_fixed_N Q F v L w hnf
    (fixed_N_of_vertex_formula Q F v L w (N_point Q F v L w))
  have ht : InSheet Q w {a} := fun t hm => hA t (hsub hm)
  let a' := F43.Shared.amap (act Q.cs w⁻¹) a
  have hm : moveFace Q w⁻¹ {a} = {a'} := Finset.image_singleton _ _
  have hp := moveFace_mem Q F v w⁻¹ hs
  rw [hm,inv_inv,show w⁻¹*v*w = u by dsimp [v]; group] at hp
  have hs' := (moveFace_sheet Q w⁻¹ w {a}).2 ht
  rw [hm,inv_mul_cancel] at hs'
  exact h a' hp hs' ((moveAtom_negative Q F w⁻¹ a).2 (Finset.mem_filter.mp ha).2)

theorem nodup_sum {α R : Type} [DecidableEq α] [AddCommMonoid R] (f : α → R) (l : List α)
    (hl : l.Nodup) : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    have ha : a ∉ l.toFinset := by simpa using hn
    simp [ih ht,ha]

/-- The product of a colour class is the simple word in any enumeration
of its vertices. -/
theorem colour_word_list {D G : Type} [Fintype D] [Group G] {N : CoxeterMatrix D}
    (cs : CoxeterSystem N G) (χ : Bicolouring cs) (c : Bool) (l : List D) (hnd : l.Nodup)
    (hmem : ∀ i, i ∈ l ↔ χ.colour i = c) :
    χ.prod c = (l.map cs.simple).prod := by
  classical
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro x
  have he : l.toFinset = Finset.univ.filter (fun i => χ.colour i = c) := by
    ext i
    simpa using hmem i
  rw [F49.BaseApi.prod_apply16 cs χ c x,
    F58.BaseApi.list_apply cs χ c l hnd (fun i hi => (hmem i).1 hi) x,nodup_sum _ _ hnd,he]

/-- The parent white word splits as the missing-white twist and the image
of the full complementary parabolic's white word. -/
theorem parabolic_white_word {D G : Type} [Fintype D] [Group G] {N : CoxeterMatrix D}
    (cs : CoxeterSystem N G) (χ : Bicolouring cs) (e : D → Q.B) (he : Function.Injective e)
    (I : Finset Q.B) (c : Bool) (hi : ∀ i ∈ I, Q.chi.colour i = c)
    (hr : ∀ i, i ∉ I ↔ ∃ j, e j = i) (hc : ∀ j, χ.colour j = Q.chi.colour (e j))
    (ι : G →* Q.G) (hι : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    cw Q = (if c then 1 else (I.toList.map Q.cs.simple).prod) * ι (χ.prod false) := by
  classical
  let p : List Q.B := if c then [] else I.toList
  let t := (Finset.univ.filter (fun j => χ.colour j = false)).toList
  have hpm (i : Q.B) : i ∈ p ↔ i ∈ I ∧ c = false := by
    cases c <;> simp [p]
  have htm (j : D) : j ∈ t ↔ χ.colour j = false := by simp [t]
  have hpn : p.Nodup := by cases c <;> simp [p,Finset.nodup_toList]
  have htn : t.Nodup := Finset.nodup_toList _
  have dis (i : Q.B) (hp : i ∈ p) : i ∉ t.map e := by
    rintro hit
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hit
    exact (hr i).2 ⟨j,hji⟩ ((hpm i).1 hp).1
  have hnd : (p ++ t.map e).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨hpn,htn.map he,fun a ha b hb hab => dis a ha (hab ▸ hb)⟩
  have hmem (i : Q.B) : i ∈ p ++ t.map e ↔ Q.chi.colour i = false := by
    rw [List.mem_append]
    constructor
    · rintro (hp|ht)
      · obtain ⟨hm,hh⟩ := (hpm i).1 hp
        exact (hi i hm).trans hh
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
        exact (hc j).symm.trans ((htm j).1 hj)
    · intro hw
      by_cases hI : i ∈ I
      · exact Or.inl ((hpm i).2 ⟨hI,(hi i hI).symm.trans hw⟩)
      · obtain ⟨j,rfl⟩ := (hr i).1 hI
        exact Or.inr (List.mem_map.mpr ⟨j,(htm j).2 ((hc j).trans hw),rfl⟩)
  have hpre : (p.map Q.cs.simple).prod = if c then 1 else (I.toList.map Q.cs.simple).prod := by
    cases c <;> simp [p]
  change Q.chi.prod false = _
  rw [colour_word_list Q.cs Q.chi false _ hnd hmem,colour_word_list cs χ false t htn htm,
    List.map_append,List.prod_append,hpre]
  congr 1
  simp only [map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun i _ => (hι i).symm))

/-- In a connected-component presentation a colour word acts as the same
colour word in every factor. -/
theorem component_colour_word {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
    (cs : CoxeterSystem N G) (χ : Bicolouring cs) (P : ParaPres D G)
    (h : F49.ProdApiAuxBlock.PD cs χ P) (c : Bool) :
    χ.prod c = pelt P (fun j => (P.Q j).chi.prod c) := by
  classical
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← Finsupp.sum_single x]
  conv_rhs => rw [← Finsupp.sum_single x]
  unfold Finsupp.sum
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨j,k,rfl⟩ := h.cov i
  rw [← Finsupp.mapDomain_single (f := P.e j)]
  exact (F49.ProdApiAuxBlock.prod_block h j c _).trans
    (F49.ProdApiAuxBlock.pelt_act h (fun j => (P.Q j).chi.prod c) j _).symm

/-- Passing from the sheet vector to the frame vector adds the child white
word. The two frames differ by the product of all child white words. -/
theorem component_frame_pairing (C : CoxFactor) (e : C.B → Q.B) (s t : Q.G)
    (E : Q.B →₀ ℝ) (q : C.B →₀ ℝ)
    (hy : ∀ k, form C (simpleRoot k) q = form Q (simpleRoot (e k)) (vec Q s⁻¹ E))
    (hword : ∀ a, vec Q (s⁻¹*t) (Finsupp.mapDomain e a) = Finsupp.mapDomain e (vec C (cw C) a)) :
    ∀ k, form C (simpleRoot k) (vec C (cw C) q) = form Q (simpleRoot (e k)) (vec Q t⁻¹ E) := by
  classical
  let j := Finsupp.lmapDomain ℝ ℝ e
  have hy' (a : C.B →₀ ℝ) : form C a q = form Q (j a) (vec Q s⁻¹ E) := by
    change F8.CoxeterMatrix.geometricForm C.M a q = _
    rw [F8.CH.form_eq_sum]
    conv_rhs => rw [← Finsupp.sum_single a]
    unfold Finsupp.sum
    rw [map_sum,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    change a k * form C (simpleRoot k) q = form Q (j (Finsupp.single k (a k))) _
    rw [hy,← Finsupp.smul_single_one,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change _ = _ * form Q (Finsupp.mapDomain e (simpleRoot k)) _
    rw [← F58.XjApi.simpleRoot_mapDomain]
  intro k
  have hc : (cw C)⁻¹ = cw C := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self C.cs C.chi false)
  have hh := form_move C (cw C) (simpleRoot k) q
  rw [hc] at hh
  rw [← hh,hy']
  change form Q (Finsupp.mapDomain e (vec C (cw C) (simpleRoot k))) _ = _
  have hm := form_move Q (t⁻¹*s) (simpleRoot (e k)) (vec Q s⁻¹ E)
  rw [mul_inv_rev,inv_inv] at hm
  rw [← hword,← F58.XjApi.simpleRoot_mapDomain,hm,← vec_mul,show t⁻¹*s*s⁻¹ = t⁻¹ by group]

open Classical in
/-- Raw component block before moving its transverse vector into the dominant chamber. -/
noncomputable def rawBlockAt (q : Q.B →₀ ℝ) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u 1).filter (fun s => ∃ g : Q.G, vec Q g q = q ∧ InSheet Q g s)

/-- The pointwise stabilizer of the face labels makes the framed vector coordinatewise maximal. -/
def maximalLabels (q : Q.B →₀ ℝ) (s : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ g : Q.G, (∀ a ∈ s, ∀ x ∈ a.val, vec Q g (lam Q x.root) = lam Q x.root) →
    ∀ i, (vec Q g q) i ≤ q i

open Classical in
noncomputable def rawOldAt (q : Q.B →₀ ℝ) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (rawBlockAt Q F u q).filter (fun s => ¬ maximalLabels Q (vec Q (cw Q)⁻¹ q) s)

theorem rawBlock_complex (q : Q.B →₀ ℝ) : IsComplex (rawBlockAt Q F u q) := by
  classical
  constructor
  · refine Finset.mem_filter.mpr ⟨(piece_complex Q F u 1).1,1,?_,?_⟩
    · simp [vec,grp]
    · simp [InSheet]
  · intro s hs t ht
    obtain ⟨hk,g,hg,hts⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨(piece_complex Q F u 1).2 s hk t ht,g,hg,fun a ha => hts a (ht ha)⟩

theorem rawOld_complex (q : Q.B →₀ ℝ) :
    rawOldAt Q F u q = ∅ ∨ IsComplex (rawOldAt Q F u q) := by
  classical
  by_cases he : rawOldAt Q F u q = ∅
  · exact Or.inl he
  right
  have hdown {s t : Finset (AtomOf (CPFVtx Q.B))} (hs : s ∈ rawOldAt Q F u q) (ht : t ⊆ s) :
      t ∈ rawOldAt Q F u q := by
    obtain ⟨hb,hn⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨(rawBlock_complex Q F u q).2 s hb t ht,fun h => hn ?_⟩
    exact fun g hg => h g (fun a ha => hg a (ht ha))
  obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr he
  exact ⟨hdown hs (Finset.empty_subset s),fun _ ht _ hsub => hdown ht hsub⟩

theorem rawOld_subset (q : Q.B →₀ ℝ) : rawOldAt Q F u q ⊆ rawBlockAt Q F u q :=
  by classical exact fun _ hs => (Finset.mem_filter.mp hs).1

theorem moveAtom_inv (w : Q.G) (a : AtomOf (CPFVtx Q.B)) :
    F43.Shared.amap (act Q.cs w⁻¹) (F43.Shared.amap (act Q.cs w) a) = a := by
  have hh := moveFace_inv Q w {a}
  simpa only [moveFace,Finset.image_singleton,Finset.singleton_inj] using hh

theorem moveAtom_verts (w : Q.G) (a : AtomOf (CPFVtx Q.B)) :
    a ∈ verts (piece Q (some F) u 1) ↔
      F43.Shared.amap (act Q.cs w) a ∈ verts (piece Q (some F) (w*u*w⁻¹) 1) := by
  change a ∈ F11.verts _ ↔ _ ∈ F11.verts _
  rw [F11.Iso.mem_verts,F11.Iso.mem_verts]
  simpa only [moveFace,Finset.image_singleton] using (moveFace_piece Q F u w {a}).symm

theorem raw_pair_new (w : Q.G) (q : Q.B →₀ ℝ) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) (s : Finset (AtomOf (CPFVtx Q.B))) :
    s ∈ rawBlockAt Q F u q \ rawOldAt Q F u q ↔
      moveFace Q w s ∈ Ublk Q F (w*u*w⁻¹) 1 L w \ Oblk Q F (w*u*w⁻¹) 1 L tb w := by
  classical
  rw [moveFace_new Q F u L tb w q hw hst ho s]
  have hinv : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  have hb : s ∈ rawBlockAt Q F u q ↔ s ∈ piece Q (some F) u 1 ∧ ∃ g, vec Q g q = q ∧ InSheet Q g s :=
    Finset.mem_filter
  have hold : s ∈ rawOldAt Q F u q ↔ s ∈ rawBlockAt Q F u q ∧ ¬ maximalLabels Q (vec Q (cw Q) q) s := by
    simp only [rawOldAt, Finset.mem_filter, hinv]
  change _ ↔ _ ∧ maximalLabels Q (vec Q (cw Q) q) s
  rw [Finset.mem_sdiff,hold,←hb]
  exact ⟨fun ⟨hb,hn⟩ => ⟨hb,Classical.byContradiction (fun h => hn ⟨hb,h⟩)⟩,
    fun ⟨hb,hm⟩ => ⟨hb,fun h => h.2 hm⟩⟩

/-- Simultaneous dimension and relative homology transport, for each
block order on the normalized component. -/
theorem raw_pair_transport (w : Q.G) (q : Q.B →₀ ℝ)
    (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (ho : IsBlockOrder Q L tb) :
    dim (piece Q (some F) u 1) = dim (piece Q (some F) (w*u*w⁻¹) 1) ∧
    ∀ i, Nonempty (relHomology (rawBlockAt Q F u q) (rawOldAt Q F u q) i ≃ₗ[ℤ]
      relHomology (Ublk Q F (w*u*w⁻¹) 1 L w) (Oblk Q F (w*u*w⁻¹) 1 L tb w) i) := by
  classical
  let X := piece Q (some F) u 1
  let Y := piece Q (some F) (w*u*w⁻¹) 1
  let f := F43.Shared.amap (act Q.cs w)
  let v := w*u*w⁻¹
  let f' := F43.Shared.amap (act Q.cs w⁻¹)
  have hm (a) : a ∈ verts X ↔ f a ∈ verts Y := moveAtom_verts Q F u w a
  have hleft (a) : f' (f a) = a := moveAtom_inv Q w a
  have hright (a) : f (f' a) = a := by simpa only [inv_inv] using moveAtom_inv Q w⁻¹ a
  let e : verts X ≃ verts Y :=
    { toFun := fun a => ⟨f a.val,(hm a.val).1 a.property⟩
      invFun := fun a => ⟨f' a.val,(hm _).2 (by rw [hright]; exact a.property)⟩
      left_inv := fun a => Subtype.ext (hleft a.val)
      right_inv := fun a => Subtype.ext (hright a.val) }
  have hbij : Set.BijOn f (↑(verts X)) (↑(verts Y)) :=
    ⟨fun a h => (hm a).1 h,fun _ _ _ _ h => by simpa only [hleft] using congrArg f' h,
      fun a h => ⟨f' a,(hm _).2 (by rwa [hright]),hright a⟩⟩
  have hIso := F43.Shared.simpIso_of_vmap X Y (piece_complex Q F u 1) (piece_complex Q F v 1) f hbij
    (fun s _ => (moveFace_piece Q F u w s).symm)
  have hd := (F11.simpIso_homIso X Y hIso).1
  refine ⟨hd,?_⟩
  intro i
  have heq (t : Finset (verts X)) :
      (t.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) =
        moveFace Q w (t.map (Function.Embedding.subtype (· ∈ verts X))) := by
    simp only [Finset.map_eq_image,moveFace,Finset.image_image]
    rfl
  have hpair := relative_homIso (U := rawBlockAt Q F u q) (O := rawOldAt Q F u q)
    (P := Ublk Q F v 1 L w) (D := Oblk Q F v 1 L tb w) e
    (fun s hs => F18.JoinApi.face_subset_verts X (piece_complex Q F u 1) s (Finset.mem_filter.mp hs).1)
    (fun s hs => F18.JoinApi.face_subset_verts Y (piece_complex Q F v 1) s (Finset.mem_filter.mp hs).1)
    (fun t => by rw [heq]; exact raw_pair_new Q F u L tb w q hw hst ho _) i
  exact hpair

theorem raw_factor_below (w : Q.G) (q : Q.B →₀ ℝ)
    (hnf : IsNF Q L (w*u*w⁻¹) 1) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g : Q.G, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (hN : ∀ a : AtomOf (CPFVtx Q.B), {a} ∈ piece Q (some F) u 1 →
      InSheet Q 1 {a} → ¬ IsNAtom Q F a)
    {n : ℕ} (hrank : Fintype.card Q.B ≤ n) (hc : CoreUntwUpTo n)
    (hplus : FixTriv Q (w*u*w⁻¹) 1 1 → LowerVanishing (piece Q (some F) (w*u*w⁻¹) 1))
    (hminus : ∀ tb, IsBlockOrder Q L tb → FixTriv Q (w*u*w⁻¹) 1 (-1) →
      (¬ ∃ b', tb b' < tb w) → dim (piece Q (some F) (w*u*w⁻¹) 1) ≤ -1) :
    ∀ i < dim (piece Q (some F) u 1), Subsingleton (relHomology (rawBlockAt Q F u q) (rawOldAt Q F u q) i) := by
  classical
  obtain ⟨tb,ho⟩ := exists_block_order Q L
  obtain ⟨z,hz⟩ := exists_min_frame Q L w
  have hA := normalized_nfree_of_sheet Q F u L w hnf hN
  have hstep := nfree_factor_step Q F (w*u*w⁻¹) L tb w z hnf hrank hc ho hz hA hplus (hminus tb ho)
  obtain ⟨hd,hpair⟩ := raw_pair_transport Q F u L tb w q hw hst ho
  intro i hi
  haveI := hstep.1 i (hi.trans_eq hd).ne
  exact (Classical.choice (hpair i)).injective.subsingleton

end ComponentProofs

section Assembly

variable {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
  {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
  (e : D → Q.B) (he : Function.Injective e) (hr : ∀ i, i ∉ negativeTypes Q F u L b ↔ ∃ k, e k = i)
  (hM : ∀ i j, N i j = Q.M (e i) (e j)) (hcol : ∀ k, χ.colour k = Q.chi.colour (e k))
  (ι : G →* Q.G) (hi : ∀ k, ι (cs.simple k) = Q.cs.simple (e k))

theorem nestedDomains {B C D : Type} (f : B → C) (g : C → D) (x : B →₀ ℝ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f x) = Finsupp.mapDomain (g ∘ f) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add,ha,hb]
  | single i c => simp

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

include he hr hM hcol hi in
theorem chart_face_roots (hnf : IsNF Q L u 1)
    (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) (τ : Finset (AtomOf (CPFVtx Q.B)))
    (ht : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b))
    (hm : τ.image (F43.Shared.amap (linkCoord Q F u L b e)) = (familyPack as).image (chartMap P)) (r : Q.B →₀ ℝ) :
    r ∈ faceRoots τ ↔ ∃ j, ∃ a ∈ faceRoots (as j), Finsupp.mapDomain (e ∘ P.e j) a = r := by
  classical
  have hsheet := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have H := parabolic_link_sheets Q F u L b cs χ e he hr hM hcol ι hi b hsheet
  rw [negative_link Q F u L b hnf] at ht
  have hX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u (negative_face Q F u L b hnf))
  rw [amap_roots (linkCoord Q F u L b e) e τ
    (fun a ha x hx => H.2.2.1 x (orbit_atom_raw_vertex hX ht ha hx)) r,hm]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨j,a,ha,rfl⟩ := (chart_roots P as q).1 hq
    exact ⟨j,a,ha,(nestedDomains _ _ _).symm⟩
  · rintro ⟨j,a,ha,rfl⟩
    exact ⟨_,(chart_roots P as _).2 ⟨j,a,ha,rfl⟩,nestedDomains _ _ _⟩

include hP he hr hM hcol hi in
theorem identity_fiber_nfree (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    (vs : ∀ j, (P.Q j).G)
    (hmap : let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
      let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
      let f := F43.Shared.amap (linkCoord Q F u L b e)
      Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ (∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y)) :
    ∀ j, ∀ a : AtomOf (CPFVtx (P.Q j).B), {a} ∈ piece (P.Q j) (some F) (vs j) 1 →
      InSheet (P.Q j) 1 {a} → ¬ IsNAtom (P.Q j) F a := by
  classical
  intro j a ha hsheet hN
  let K := fun j => piece (P.Q j) (some F) (vs j) 1
  let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
  let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
  let f := F43.Shared.amap (linkCoord Q F u L b e)
  let p : Σₗ j, AtomOf (CPFVtx (P.Q j).B) := toLex ⟨j,a⟩
  have hp : p ∈ verts (joinF K) := (F18.mem_verts_joinF K (fun j => piece_complex _ F _ 1) j a).2
    ((F11.Iso.mem_verts _ _).2 ha)
  have HY := joint_chart F P hP vs
  obtain ⟨d,hd,hfd⟩ := hmap.1.surjOn (HY.1.mapsTo hp)
  have hdx : {d} ∈ X := (F11.Iso.mem_verts _ _).1 hd
  have hraw : rawSheet cs χ (1 : G) (Finset.image f {d}) := by
    rw [Finset.image_singleton,show f d = chartMap P p from hfd]
    intro c hc y hy
    rw [Finset.mem_singleton] at hc
    subst c
    obtain ⟨x,hx,rfl⟩ := (chartMap_mem P j a _).1 hy
    change Finsupp.mapDomain _ x.pt = _
    have hx₁ := hsheet a (Finset.mem_singleton_self _) x hx
    change x.pt = vec (P.Q j) 1 _ at hx₁
    simpa only [vec,grp,F16.Glue.geometricRepresentation_one_apply,F49.ProdApiAuxBlock.xv_block hP] using
      congrArg (Finsupp.mapDomain (P.e j)) hx₁
  have hdM := (mem_M_time Q F u L tb b cs χ e he hr hM hcol ι hi hnf ho hdx).2
    ⟨1,by simp [sheetIndex],hraw⟩
  apply (Finset.mem_filter.mp hdM).2 d (Finset.mem_singleton_self _)
  have hcf := common_sheet_of_fixed_N Q F u L b hnf
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b))
  have HH := parabolic_link_sheets Q F u L b cs χ e he hr hM hcol ι hi b hcf
  have hlink : {d} ∈ orbitC (link (cpf Q.cs Q.chi) (underlying Q (Ablk Q F u 1 L b))) (pieceT Q (some F) u 1) := by
    rwa [← negative_link Q F u L b hnf]
  have hXX := link_complex (F16.cpf_isComplex Q.cs Q.chi) (cpf_union Q F u (negative_face Q F u L b hnf))
  have hne := (F16.atoms_spec _ _ _ (F18.PieceFix.mem_atoms_of_mem_orbitC _ _ {d} hlink d (by simp))).2.1
  refine ⟨hne,fun x hx => ?_⟩
  let φ := linkCoord Q F u L b e
  have hroot : Finsupp.mapDomain e (φ x).root = x.root :=
    HH.2.2.1 x (orbit_atom_raw_vertex hXX hlink (Finset.mem_singleton_self d) hx)
  have him : φ x ∈ (f d).val := Finset.mem_image_of_mem _ hx
  rw [show f d = chartMap P p from hfd] at him
  obtain ⟨y,hy,hinc⟩ := (chartMap_mem P j a _).1 him
  have hfull : Finsupp.mapDomain (e ∘ P.e j) y.root = x.root :=
    (nestedDomains _ _ _).symm.trans ((congrArg (Finsupp.mapDomain e) (congrArg CPFVtx.root hinc)).trans hroot)
  rw [← hfull]
  exact (negLabel_embed Q F (P.Q j) (e ∘ P.e j) (he.comp (hP.e_inj j))
    (fun i => (hP.col j i).trans (hcol _)) y.root).2 (hN.2 y hy)

include hP he hM hi in
theorem time_equal_iff (ho : IsBlockOrder Q L tb) (E : Q.B →₀ ℝ)
    (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j)) (t : ∀ j, (P.Q j).G) :
    tb (sheetIndex Q F u L b ι (pelt P t)) = tb b ↔ ∀ j, vec (P.Q j) (t j) (y j) = y j := by
  let s := b*twistWord Q F u L b
  let g := ι (pelt P t)
  have heq : sheetIndex Q F u L b ι (pelt P t) * b⁻¹ = s*g*s⁻¹ := by unfold sheetIndex; dsimp [s,g]; group
  rw [eq_comm,ho.1,heq,← hE]
  rw [show s*g*s⁻¹ = (s⁻¹)⁻¹*g*s⁻¹ by rw [inv_inv],fixed_conj]
  exact product_fixes_iff Q P hP e he hM ι hi (vec Q s⁻¹ E) y hy t

theorem mem_raw_new (C : CoxFactor) (F' : F16.Refl) (v : C.G) (q : C.B →₀ ℝ)
    (a : Finset (AtomOf (CPFVtx C.B))) :
    a ∈ rawBlockAt C F' v q \ rawOldAt C F' v q ↔
      a ∈ rawBlockAt C F' v q ∧ maximalFor C (vec C (cw C)⁻¹ q) (faceRoots a) := by
  classical
  have he : maximalLabels C (vec C (cw C)⁻¹ q) a ↔ maximalFor C (vec C (cw C)⁻¹ q) (faceRoots a) :=
    forall_congr' (fun g => imp_congr_left (fixes_faceRoots C g a).symm)
  simp only [Finset.mem_sdiff,rawOldAt,Finset.mem_filter,he]
  tauto

include hP he hr hM hcol hi in
theorem chart_new_iff (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    (hι : ι.range = parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ) (hsur : Function.Surjective (pelt P))
    (E : Q.B →₀ ℝ) (hdom : E ∈ F8.closedChamber Q.M) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j))
    (hframe : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*cw Q)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)))
    (vs : ∀ j, (P.Q j).G) (as : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B)))
    (has : ∀ j, as j ∈ piece (P.Q j) (some F) (vs j) 1)
    (τ : Finset (AtomOf (CPFVtx Q.B))) (ht : τ ∈ link (piece Q (some F) u 1) (Ablk Q F u 1 L b))
    (hm : τ.image (F43.Shared.amap (linkCoord Q F u L b e)) = (familyPack as).image (chartMap P)) :
    τ ∈ Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b ↔
      ∀ j, as j ∈ rawBlockAt (P.Q j) F (vs j) (y j) \ rawOldAt (P.Q j) F (vs j) (y j) := by
  classical
  have hB : τ ∈ Mblk Q F u 1 L b ↔ ∀ j, as j ∈ rawBlockAt (P.Q j) F (vs j) (y j) := by
    rw [mem_M_time Q F u L tb b cs χ e he hr hM hcol ι hi hnf ho ht,hm]
    constructor
    · rintro ⟨g,hg,hs⟩
      obtain ⟨t,rfl⟩ := hsur g
      have H := (time_equal_iff Q F u L tb b P hP e he hM ι hi ho E hE y hy t).1 hg
      have T := (chart_sheet_iff P hP t as).1 hs
      exact fun j => Finset.mem_filter.mpr ⟨has j,t j,H j,T j⟩
    · intro H
      have h (j) := (Finset.mem_filter.mp (H j)).2
      choose t htf hts using h
      exact ⟨pelt P t,(time_equal_iff Q F u L tb b P hP e he hM ι hi ho E hE y hy t).2 htf,
        (chart_sheet_iff P hP t as).2 hts⟩
  have hN (hU : τ ∈ Mblk Q F u 1 L b) : τ ∉ Mpblk Q F u 1 L tb b ↔
      ∀ j, maximalFor (P.Q j) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) (faceRoots (as j)) := by
    let A := Ablk Q F u 1 L b
    have hu := adjoin_negative Q F u L b hnf (Finset.mem_filter.mp hU).1
    have hr' := chart_face_roots Q F u L b P e he hr hM hcol ι hi hnf as τ ht hm
    have hn : τ ∉ Mpblk Q F u 1 L tb b ↔ A ∪ τ ∉ Kbefore Q F u 1 L tb b := by
      change ¬τ ∈ (Mblk Q F u 1 L b).filter _ ↔ _
      rw [Finset.mem_filter,and_iff_right hU]
    rw [hn,new_iff_maximalFor Q F u L tb b ho hu E hdom hE]
    exact product_face_max Q F u L b P hP e he hM ι hi hcol hι hsur _ _ hframe τ (fun j => faceRoots (as j)) hr'
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hU,hn⟩ j
    exact (mem_raw_new _ _ _ _ _).2 ⟨hB.1 hU j,(hN hU).1 hn j⟩
  · intro H
    have hb := hB.2 (fun j => ((mem_raw_new _ _ _ _ _).1 (H j)).1)
    exact ⟨hb,(hN hb).2 (fun j => ((mem_raw_new _ _ _ _ _).1 (H j)).2)⟩

include hP he hr hM hcol hi in
theorem tuple_step_iso (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    (hι : ι.range = parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ) (hsur : Function.Surjective (pelt P))
    (E : Q.B →₀ ℝ) (hdom : E ∈ F8.closedChamber Q.M) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (y : ∀ j, (P.Q j).B →₀ ℝ)
    (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (y j))
    (hframe : ∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*cw Q)⁻¹ E) =
      form (P.Q j) (simpleRoot i) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)))
    (vs : ∀ j, (P.Q j).G)
    (hmap : let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
      let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
      let f := F43.Shared.amap (linkCoord Q F u L b e)
      Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ (∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y)) :
    let K := joinF (fun j => piece (P.Q j) (some F) (vs j) 1)
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
    let Nf := joinF (fun j => rawBlockAt (P.Q j) F (vs j) (y j) \ rawOldAt (P.Q j) F (vs j) (y j))
    let U := sheetLayer cs χ Y (fun g => tb (sheetIndex Q F u L b ι g) = tb b)
    let O := sheetLayer cs χ Y (fun g => tb (sheetIndex Q F u L b ι g) < tb b)
    dim K = dim Y ∧ ∀ i : ℤ, Nonempty (homology Nf i ≃ₗ[ℤ] relHomology U O i) := by
  classical
  intro K Y Nf U O
  let f := F43.Shared.amap (linkCoord Q F u L b e)
  let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
  let Kf (j : Fin P.r) := piece (P.Q j) (some F) (vs j) 1
  let N₁ (j : Fin P.r) := rawBlockAt (P.Q j) F (vs j) (y j) \ rawOldAt (P.Q j) F (vs j) (y j)
  have hK := F18.joinF_isComplex Kf (fun j => piece_complex _ F _ 1)
  have hY := F16.orbitC_isComplex _ (restrictedAction cs χ (pelt P vs) (jColour F)) (F16.cpf_isComplex cs χ)
  have hchart := joint_chart F P hP vs
  obtain ⟨η,hη,himg⟩ := isoMap_of_vmap K Y hK hY _ hchart.1 hchart.2
  have hsub : Nf ⊆ K := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨a,Fintype.mem_piFinset.mpr (fun j =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp ha j)).1).1),rfl⟩
  have hcorr (t : Finset _) (ht : t ⊆ verts K) :
      t ∈ Nf ↔ t.image (chartMap P) ∈ U \ O := by
    by_cases hk : t ∈ K
    · obtain ⟨as,has,hpack⟩ := Finset.mem_image.mp hk
      change familyPack as = t at hpack
      have hty := (hchart.2 t ht).1 hk
      obtain ⟨τ,hτ,hτeq⟩ := preimageFace X Y hY f hmap.1 hmap.2 hty
      have hn := chart_new_iff Q F u L tb b P hP e he hr hM hcol ι hi hnf ho hι hsur E hdom hE y hy hframe
        vs as (Fintype.mem_piFinset.mp has) τ hτ (hpack.symm ▸ hτeq)
      have htM := mem_M_time Q F u L tb b cs χ e he hr hM hcol ι hi hnf ho hτ
      change _ ↔ ∃ q : G, _ ∧ rawSheet cs χ q (τ.image f) at htM
      rw [hτeq] at htM
      rw [← hpack,familyPack_mem_iff,← hn,hpack,Finset.mem_sdiff,Finset.mem_sdiff]
      have hU : t.image (chartMap P) ∈ U ↔ τ ∈ Mblk Q F u 1 L b := by
        change t.image _ ∈ Y.filter _ ↔ _
        rw [Finset.mem_filter,and_iff_right hty]; exact htM.symm
      rw [hU]
      apply and_congr_right
      intro h
      apply not_congr
      have hO := mem_Mp_time Q F u L tb b cs χ e he hr hM hcol ι hi hnf ho h
      change _ ↔ ∃ q : G, _ ∧ rawSheet cs χ q (τ.image f) at hO
      rw [hτeq] at hO
      change _ ↔ t.image _ ∈ Y.filter _
      rw [Finset.mem_filter,and_iff_right hty]; exact hO
    · have hn : t ∉ Nf := fun h => hk (hsub h)
      have hu : t.image (chartMap P) ∉ U := fun h => hk ((hchart.2 t ht).2 (Finset.mem_filter.mp h).1)
      simp [hn,hu]
  refine ⟨(F11.simpIso_homIso _ _ ⟨η,hη⟩).1,fun i => ?_⟩
  have h := relative_homIso (U := Nf) (O := ∅) (P := U) (D := O) η
    (fun s hs => hη.1 _ (hsub hs)) (fun s hs => hη.2.1 _ (Finset.mem_filter.mp hs).1)
    (fun s => by
      rw [Finset.sdiff_empty,himg]
      apply hcorr
      rintro _ hm
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hm
      exact a.2) i
  change Nonempty (homology (Nf \ ∅) i ≃ₗ[ℤ] relHomology U O i) at h
  rwa [Finset.sdiff_empty] at h

include hP he hr hM hcol hi in
theorem component_data (hnf : IsNF Q L u 1) (vs : ∀ j, (P.Q j).G)
    (hv : b⁻¹*u*b = twistWord Q F u L b * ι (pelt P vs) * (twistWord Q F u L b)⁻¹)
    (E : Q.B →₀ ℝ) (hE : ∀ g, vec Q g E = E ↔ g ∈ parabolic Q.cs ↑L) :
    ∃ y : ∀ j, (P.Q j).B →₀ ℝ,
      (∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*twistWord Q F u L b)⁻¹ E) =
        form (P.Q j) (simpleRoot i) (y j)) ∧
      (∀ j i, form Q (simpleRoot (e (P.e j i))) (vec Q (b*cw Q)⁻¹ E) =
        form (P.Q j) (simpleRoot i) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j))) ∧
      ∀ j, ∃ w : (P.Q j).G, ∃ S : Finset (P.Q j).B, IsNF (P.Q j) S (w*vs j*w⁻¹) 1 ∧
        vec (P.Q j) w (y j) ∈ F8.closedChamber (P.Q j).M ∧
        ∀ g, vec (P.Q j) g (vec (P.Q j) w (y j)) = vec (P.Q j) w (y j) ↔ g ∈ parabolic (P.Q j).cs ↑S := by
  classical
  let k := twistWord Q F u L b
  let s := b*k
  let embed (j : Fin P.r) := e ∘ P.e j
  let incl (j : Fin P.r) := ι.comp (P.iota j)
  have hm (j : Fin P.r) (a d : (P.Q j).B) : (P.Q j).M a d = Q.M (embed j a) (embed j d) :=
    (hP.mat j a d).trans (hM _ _)
  have hgen (j : Fin P.r) (a : (P.Q j).B) :
      incl j ((P.Q j).cs.simple a) = Q.cs.simple (embed j a) := by
    change ι (P.iota j _) = _
    rw [hP.gen,hi]; rfl
  have hvec (j : Fin P.r) : ∃ y : (P.Q j).B →₀ ℝ, ∀ i, form (P.Q j) (simpleRoot i) y =
      form Q (simpleRoot (embed j i)) (vec Q s⁻¹ E) := by
    obtain ⟨y,hy⟩ := restricted_vector Q (P.Q j) (Finsupp.lmapDomain ℝ ℝ (embed j)) (vec Q s⁻¹ E)
    refine ⟨y,fun i => ?_⟩
    exact (hy _).trans (congrArg (fun r => form Q r (vec Q s⁻¹ E)) (F58.XjApi.simpleRoot_mapDomain (embed j) i).symm)
  choose y hy using hvec
  have hD : s⁻¹*u*s = ι (pelt P vs) := by
    calc s⁻¹*u*s = k⁻¹*(b⁻¹*u*b)*k := by dsimp [s]; group
         _ = _ := by rw [hv]; change k⁻¹*(k*_*k⁻¹)*k = _; group
  have hword : cw Q = k*ι (χ.prod false) := parabolic_white_word Q cs χ e he _ _
    (fun i h => negative_colour Q F u L b (i := i) h) hr hcol ι hi
  have hw : s⁻¹*(b*cw Q) = ι (χ.prod false) := by rw [hword]; dsimp [s]; group
  have act (j : Fin P.r) (g : G) (g' : (P.Q j).G)
      (h : ∀ r : (P.Q j).B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain (P.e j) r) =
        Finsupp.mapDomain (P.e j) (vec (P.Q j) g' r)) (r : (P.Q j).B →₀ ℝ) :
      vec Q (ι g) (Finsupp.mapDomain (embed j) r) = Finsupp.mapDomain (embed j) (vec (P.Q j) g' r) := by
    change vec Q (ι g) (Finsupp.mapDomain (e ∘ P.e j) r) = Finsupp.mapDomain (e ∘ P.e j) _
    rw [← nestedDomains,← nestedDomains]
    exact (F49.BaseApi.transport_apply Q.cs cs e hM ι hi g _).trans (congrArg (Finsupp.mapDomain e) (h _))
  refine ⟨y,fun j i => (hy j i).symm,?_,?_⟩
  · intro j i
    have hcwinv : (cw (P.Q j))⁻¹ = cw (P.Q j) := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self _ _ false)
    rw [hcwinv]
    symm
    apply component_frame_pairing Q (P.Q j) (embed j) s (b*cw Q) E (y j) (hy j) _ i
    intro r
    rw [hw]
    exact act j _ _ (F49.ProdApiAuxBlock.prod_block hP j false) r
  · intro j
    have ha (r : (P.Q j).B →₀ ℝ) : vec Q (s⁻¹*u*s) (Finsupp.mapDomain (embed j) r) =
        Finsupp.mapDomain (embed j) (vec (P.Q j) (vs j) r) := by
      rw [hD]
      exact act j _ _ (F49.ProdApiAuxBlock.pelt_act hP vs j) r
    obtain ⟨w,S,hdom,hn,hs,_⟩ := parabolic_component_nf_at Q u L hnf (P.Q j) (embed j)
      (he.comp (hP.e_inj j)) (hm j) (incl j) (hgen j) s (vs j) ha E (y j) hE (hy j)
    exact ⟨w,S,hn,hdom,hs⟩

include hP he hr hM hcol hi in
theorem sheet_step_of_extreme_factors (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    (hι : ι.range = parabolic Q.cs (↑(negativeTypes Q F u L b))ᶜ) (hsur : Function.Surjective (pelt P))
    (vs : ∀ j, (P.Q j).G)
    (hv : b⁻¹*u*b = twistWord Q F u L b * ι (pelt P vs) * (twistWord Q F u L b)⁻¹)
    (hmap : let X := link (piece Q (some F) u 1) (Ablk Q F u 1 L b)
      let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
      let f := F43.Shared.amap (linkCoord Q F u L b e)
      Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ (∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y))
    (hrank : ∀ j, Fintype.card (P.Q j).B ≤ Fintype.card Q.B) (hcore : CoreUntwUpTo (Fintype.card Q.B))
    (hplus : ∀ j (w : (P.Q j).G), let v := w*vs j*w⁻¹
      FixTriv (P.Q j) v 1 1 → LowerVanishing (piece (P.Q j) (some F) v 1))
    (hminus : ∀ j (w : (P.Q j).G) (S : Finset (P.Q j).B), let v := w*vs j*w⁻¹
      IsNF (P.Q j) S v 1 → Ablk (P.Q j) F v 1 S w = ∅ →
      ∀ t, IsBlockOrder (P.Q j) S t → FixTriv (P.Q j) v 1 (-1) → (¬ ∃ b', t b' < t w) →
        dim (piece (P.Q j) (some F) v 1) ≤ -1) :
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P vs) (jColour F))
    let U := sheetLayer cs χ Y (fun g => tb (sheetIndex Q F u L b ι g) = tb b)
    let O := sheetLayer cs χ Y (fun g => tb (sheetIndex Q F u L b ι g) < tb b)
    ∀ i < dim Y, Subsingleton (relHomology U O i) := by
  classical
  intro Y U O
  obtain ⟨E,hdom,hE⟩ := parabolic_vector Q L
  obtain ⟨y,hy,hframe,hn⟩ := component_data Q F u L b P hP e he hr hM hcol ι hi hnf vs hv E hE
  have hN := identity_fiber_nfree Q F u L tb b P hP e he hr hM hcol ι hi hnf ho vs hmap
  have H (j : Fin P.r) : ∀ i < dim (piece (P.Q j) (some F) (vs j) 1),
      Subsingleton (relHomology (rawBlockAt (P.Q j) F (vs j) (y j)) (rawOldAt (P.Q j) F (vs j) (y j)) i) := by
    obtain ⟨w,S,hNF,hw,hs⟩ := hn j
    have HA := normalized_nfree_of_sheet (P.Q j) F (vs j) S w hNF (hN j)
    exact raw_factor_below (P.Q j) F (vs j) S w (y j) hNF hw hs (hN j) (hrank j) hcore
      (hplus j w) (hminus j w S hNF HA)
  obtain ⟨hd,hiso⟩ := tuple_step_iso Q F u L tb b P hP e he hr hM hcol ι hi hnf ho hι hsur
    E hdom hE y hy hframe vs hmap
  intro i hi'
  rw [← hd,dim_joinFamily _ (fun j => piece_complex (P.Q j) F (vs j) 1)] at hi'
  haveI := joinFamily_below (fun j => rawBlockAt (P.Q j) F (vs j) (y j))
    (fun j => rawOldAt (P.Q j) F (vs j) (y j)) (fun j => dim (piece (P.Q j) (some F) (vs j) 1))
    (fun j => rawBlock_complex _ _ _ _) (fun j => rawOld_complex _ _ _ _) (fun j => rawOld_subset _ _ _ _) H i hi'
  exact (Classical.choice (hiso i)).symm.injective.subsingleton

end Assembly

theorem simple_of_supported_positive (z : Q.G) (i : Q.B) (J : Set Q.B)
    (hpos : ∀ k ∈ J, F8.IsNonneg (vec Q z (simpleRoot k)))
    (hβ : F8.IsNonneg (vec Q z⁻¹ (simpleRoot i)))
    (hs : ∀ k, (vec Q z⁻¹ (simpleRoot i)) k ≠ 0 → k ∈ J) :
    ∃ k ∈ J, vec Q z (simpleRoot k) = simpleRoot i := by
  classical
  let β := vec Q z⁻¹ (simpleRoot i)
  have hzβ : vec Q z β = simpleRoot i := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
  have hne : β ≠ 0 := by
    intro h
    rw [h] at hzβ
    have hh := congrArg (fun v : Q.B →₀ ℝ => v i) hzβ
    simpa [vec,grp,simpleRoot] using hh
  obtain ⟨k,hk⟩ : ∃ k, β k ≠ 0 := by
    by_contra! H
    exact hne (Finsupp.ext fun k => H k)
  have hkJ := hs k hk
  have hkpos : 0 < β k := lt_of_le_of_ne (hβ k) (Ne.symm hk)
  have ex : vec Q z β = ∑ j ∈ β.support, β j • vec Q z (simpleRoot j) := by
    calc vec Q z β = grp Q z (β.sum fun j c => Finsupp.single j c) :=
           congrArg (grp Q z) (Finsupp.sum_single β).symm
         _ = _ := by
           unfold Finsupp.sum
           rw [map_sum]
           apply Finset.sum_congr rfl
           intro j _
           change grp Q z (Finsupp.single j (β j)) = _
           rw [← Finsupp.smul_single_one,map_smul]
           rfl
  have hrow (m : Q.B) : ∑ j ∈ β.support, β j * (vec Q z (simpleRoot j)) m = (simpleRoot i : Q.B →₀ ℝ) m := by
    have ht := congrArg (fun a : Q.B →₀ ℝ => a m) (ex.symm.trans hzβ)
    simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] using ht
  let α := vec Q z (simpleRoot k)
  have hz (m : Q.B) (hm : m ≠ i) : α m = 0 := by
    have hbound := Finset.single_le_sum (s := β.support) (f := fun j => β j * (vec Q z (simpleRoot j)) m)
      (fun j hj => mul_nonneg (hβ j) (hpos j (hs j (Finsupp.mem_support_iff.mp hj)) m))
      (Finsupp.mem_support_iff.mpr hk)
    rw [hrow] at hbound
    have him : (simpleRoot i : Q.B →₀ ℝ) m = 0 := by simp [simpleRoot,Ne.symm hm,hm]
    rw [him] at hbound
    exact le_antisymm (nonpos_of_mul_nonpos_right hbound hkpos) (hpos k hkJ m)
  have heq : α = (α i) • simpleRoot i := by
    ext m
    by_cases hm : m = i
    · subst m; simp [simpleRoot]
    · simp [simpleRoot,hz m hm,hm,Ne.symm hm]
  have hnorm : form Q α α = 1 :=
    (F16.Glue.geometricForm_geometricRepresentation Q.cs z (simpleRoot k) (simpleRoot k)).trans
      (F16.Glue.geometricForm_simpleRoot_self (M := Q.M) k)
  have H : form Q ((α i) • simpleRoot i) ((α i) • simpleRoot i) = 1 := by
    calc _ = form Q α α := congrArg₂ (fun a b => form Q a b) heq.symm heq.symm
         _ = 1 := hnorm
  unfold form at H
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,F16.Glue.geometricForm_simpleRoot_self,mul_one] at H
  have hc : α i = 1 := by nlinarith [hpos k hkJ i]
  exact ⟨k,hkJ,heq.trans (by rw [hc,one_smul])⟩

theorem positive_of_min_length (z : Q.G) (k : Q.B) (h : Q.cs.length z ≤ Q.cs.length (z*Q.cs.simple k)) :
    F8.IsNonneg (vec Q z (simpleRoot k)) := by
  rcases (F8.root_nonneg_or_nonpos Q.cs _ ⟨z,k,rfl⟩).1 with hp | hn
  · exact hp
  · have hs := (F8.Inv.simpleRoot_mem_positiveRoots Q.cs k).2
    have hs' : F8.IsNonneg (grp Q 1 (simpleRoot k)) := by
      simp only [grp,map_one,Module.End.one_apply]; exact hs
    have hn' : F8.IsNonpos (grp Q z (grp Q 1 (simpleRoot k))) := by
      simp only [grp,map_one,Module.End.one_apply]; exact hn
    have hbad := reflection_shortens Q z 1 k hs' hn'
    exact False.elim ((not_lt_of_ge h) (by simpa using hbad))

theorem minimal_left_positive (hz : IsBlockMin Q L b z) (l : L) :
    F8.IsNonneg (vec Q z⁻¹ (simpleRoot l.val)) := by
  apply positive_of_min_length
  obtain ⟨g,hg,hgb⟩ := hz.1
  have hle : kap Q L b ≤ Q.cs.length (Q.cs.simple l.val*z) := by
    apply Nat.sInf_le
    refine ⟨Q.cs.simple l.val*g,(parabolic Q.cs ↑L).mul_mem (Subgroup.subset_closure ⟨l.val,l.property,rfl⟩) hg,?_⟩
    rw [hgb]; simp only [mul_assoc]
  have hInv : (Q.cs.simple l.val*z)⁻¹ = z⁻¹*Q.cs.simple l.val := by simp
  rwa [Q.cs.length_inv,← hInv,Q.cs.length_inv,hz.2]

open Classical in
/-- At a contributing Boolean block the simple roots of the normal-form
parabolic are the images of simple roots, and the retained types are the
complement of their indices in the selected colour class. -/
theorem contributing_types (hz : IsBlockMin Q L b z) (I : Finset Q.B)
    (hI : ∀ k, k ∈ I ↔ InJ Q F k ∧ ∀ l : L, (vec Q z⁻¹ (simpleRoot l.val)) k = 0)
    (hdes : ∀ k, k ∉ I → ¬ DR Q z k) :
    ∃ f : L → Q.B, Function.Injective f ∧ (∀ a, vec Q z (simpleRoot (f a)) = simpleRoot a.val) ∧
      I = Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ Set.range f) := by
  classical
  have hh (l : L) : ∃ k, k ∉ I ∧ vec Q z (simpleRoot k) = simpleRoot l.val :=
    simple_of_supported_positive Q z l.val (↑I)ᶜ
      (fun k h => positive_of_min_length Q z k (le_of_not_gt (hdes k h))) (minimal_left_positive Q L b z hz l)
      (fun k hk hI' => hk (((hI k).1 hI').2 l))
  choose f hf he using hh
  have hin : Function.Injective f := by
    intro a b hab
    have eqn : (simpleRoot a.val : Q.B →₀ ℝ) = simpleRoot b.val := (he a).symm.trans
      ((congrArg (fun k => vec Q z (simpleRoot k)) hab).trans (he b))
    exact Subtype.ext (neg_simple_inj Q (congrArg Neg.neg eqn))
  refine ⟨f,hin,he,?_⟩
  ext k
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hI]
  apply and_congr_right
  intro _
  have hβ (l : L) : vec Q z⁻¹ (simpleRoot l.val) = simpleRoot (f l) := by
    rw [← he,vec_inv]
  constructor
  · rintro H ⟨l,rfl⟩
    have h := H l
    rw [hβ,F16.Glue.simpleRoot_apply_self] at h
    norm_num at h
  · intro H l
    have hn : f l ≠ k := fun h => H ⟨l,h⟩
    rw [hβ]; simp [simpleRoot,hn,Ne.symm hn]

section OppositionTransport

/-- The diagram action of a signed Weyl group element fixes a standard subspace
pointwise whenever that subspace lies in the negative eigenspace. -/
theorem opposition_on_orthogonal (D : Equiv.Perm Q.B) (w : Q.G)
    (hw : ∀ i, vec Q w (simpleRoot i) = -simpleRoot (D i))
    (S : Finset Q.B) (v : Q.G)
    (hv : ∀ x, (∀ i ∈ S, form Q (simpleRoot i) x = 0) → vec Q v x = -x) :
    w*v ∈ parabolic Q.cs ↑S ∧ (∀ i ∉ S, D i = i) ∧
    ∀ x, (∀ i ∈ S, form Q (simpleRoot i) x = 0) → vec Q w x = -x := by
  classical
  obtain ⟨ω,hω⟩ := F20.Glue.exists_isFundamentalWeights Q.cs
  have wt : ∀ i j, form Q (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  have hd (i : Q.B) (x : Q.B →₀ ℝ) :
      form Q (simpleRoot (D i)) (-vec Q w x) = form Q (simpleRoot i) x := by
    have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs w (simpleRoot i) x
    change form Q (vec Q w (simpleRoot i)) (vec Q w x) = _ at hh
    rw [hw i] at hh
    simpa only [form,map_neg,LinearMap.neg_apply] using hh
  have hωS (i : Q.B) (hi : i ∉ S) : ∀ j ∈ S, form Q (simpleRoot j) (ω i) = 0 := by
    intro j hj
    exact (wt i j).trans (if_neg (fun (h : j = i) => hi (h ▸ hj)))
  have fixw (i : Q.B) (hi : i ∉ S) : vec Q (w*v) (ω i) = ω i := by
    have hr : vec Q (w*v) (ω i) = -vec Q w (ω i) := by
      rw [vec_mul,hv _ (hωS i hi)]
      exact map_neg (grp Q w) _
    have base : ω i ∈ F8.closedChamber Q.M := by
      intro j
      change 0 ≤ form Q (simpleRoot j) _
      rw [wt]; split <;> norm_num
    have dest : vec Q (w*v) (ω i) ∈ F8.closedChamber Q.M := by
      intro j
      obtain ⟨a,rfl⟩ := D.surjective j
      change 0 ≤ form Q (simpleRoot (D a)) _
      rw [hr,hd]
      exact base a
    apply chamber_unique Q (U:=⊥) (q:=ω i) (q':=vec Q (w*v) (ω i)) (g:=w*v) ?_ rfl ?_ ?_
    · intro x hx
      rw [(Submodule.mem_bot ℝ).1 hx]
      exact map_zero _
    · intro r hr _
      exact form_nonneg Q hr.2 base
    · intro r hr _
      exact form_nonneg Q hr.2 dest
  have hk : w*v ∈ parabolic Q.cs ↑S := by
    have HH := (F20.Glue.fixer_fundamentalWeights Q.cs hω (↑S : Set Q.B)ᶜ (w*v)).1
      (fun i hi => fixw i hi)
    change w*v ∈ F20.parabolic Q.cs (↑S : Set Q.B)
    simpa only [compl_compl] using HH
  have hpoint (x : Q.B →₀ ℝ) (hx : ∀ i ∈ S, form Q (simpleRoot i) x = 0) :
      vec Q w x = -x := by
    have HH := parabolic_fixes Q S (y:=x) (fun i hi => by
      change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
      rw [F16.Glue.geometricRepresentation_simple_apply,show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 from hx i hi]
      simp) hk
    change vec Q (w*v) x = x at HH
    rw [vec_mul,hv x hx] at HH
    change grp Q w (-x) = x at HH
    rw [map_neg] at HH
    exact neg_eq_iff_eq_neg.mp HH
  refine ⟨hk,?_,hpoint⟩
  intro i hi
  have hh := hd i (ω i)
  rw [hpoint _ (hωS i hi),neg_neg,wt,wt,if_pos rfl] at hh
  by_contra h
  rw [if_neg h] at hh
  norm_num at hh

/-- A triple of standard parabolics and simple-root transporters commutes
with opposition on the negative eigenspace of a Weyl group element. -/
theorem opposition_transport (D : Equiv.Perm Q.B) (w : Q.G)
    (hw : ∀ i, vec Q w (simpleRoot i) = -simpleRoot (D i))
    (z : Q.G) (f : L → Q.B)
    (hf : ∀ l, vec Q z (simpleRoot (f l)) = simpleRoot l.val)
    (hu : ∀ x, (∀ i ∈ L, form Q (simpleRoot i) x = 0) → vec Q u x = -x) :
    (∀ i ∉ L, D i = i) ∧ (∀ i, i ∉ Set.range f → D i = i) ∧
    ∀ a b : L, D a.val = b.val → D (f a) = f b := by
  classical
  let T := Finset.univ.image f
  have hT (j : Q.B) : j ∈ T ↔ ∃ a, f a = j := by simp [T]
  have back (a : L) : vec Q z⁻¹ (simpleRoot a.val) = simpleRoot (f a) := by rw [← hf a,vec_inv]
  have horth (x : Q.B →₀ ℝ) :
      (∀ i ∈ L, form Q (simpleRoot i) (vec Q z x) = 0) ↔
        (∀ i ∈ T, form Q (simpleRoot i) x = 0) := by
    constructor
    · intro h j hj
      obtain ⟨a,rfl⟩ := (hT j).1 hj
      rw [← back a,form_move]
      exact h a.val a.property
    · intro h i hi
      let a : L := ⟨i,hi⟩
      rw [← form_move]
      change form Q (vec Q z⁻¹ (simpleRoot a.val)) x = 0
      rw [back a]
      exact h _ ((hT _).2 ⟨_,rfl⟩)
  obtain ⟨_,hDL,hL⟩ := opposition_on_orthogonal Q D w hw L u hu
  obtain ⟨_,hDT,hTC⟩ := opposition_on_orthogonal Q D w hw T (z⁻¹*u*z) (by
    intro x hx
    rw [vec_mul,vec_mul,hu _ ((horth x).2 hx)]
    change grp Q z⁻¹ (-vec Q z x) = _
    exact (map_neg (grp Q z⁻¹) _).trans (congrArg Neg.neg (vec_inv Q z x)))
  refine ⟨hDL,fun i hi => hDT i (fun h => hi ((hT i).1 h)),?_⟩
  let s := w*z*w⁻¹*z⁻¹
  have sroot (i : L) : ∃ a : Q.B, vec Q s (simpleRoot i.val) = simpleRoot a := by
    let j := D.symm (f i)
    have hj : j ∈ T := by
      by_contra hn
      have eqn := hDT j hn
      have hji : D j = f i := D.apply_symm_apply _
      have hiT : f i ∈ T := (hT _).2 ⟨i,rfl⟩
      rw [← hji,eqn] at hiT
      exact hn hiT
    obtain ⟨a,ha⟩ := (hT j).1 hj
    have hh : vec Q w⁻¹ (simpleRoot (f i)) = -simpleRoot (f a) := by
      have he : D (f a) = f i := by rw [ha]; exact D.apply_symm_apply _
      have hh := congrArg (vec Q w⁻¹) (hw (f a))
      rw [he,vec_inv] at hh
      change _ = grp Q w⁻¹ (-simpleRoot (f i)) at hh
      rw [map_neg] at hh
      exact neg_eq_iff_eq_neg.mp hh.symm
    refine ⟨D a.val,?_⟩
    dsimp only [s]
    rw [vec_mul,vec_mul,vec_mul,back i,hh]
    change grp Q w (grp Q z (-simpleRoot (f a))) = _
    rw [map_neg,show grp Q z (simpleRoot (f a)) = _ from hf a,map_neg,
      show grp Q w (simpleRoot a.val) = _ from hw a.val,neg_neg]
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have sweight (i : Q.B) (hi : i ∉ L) : vec Q s (ω i) = ω i := by
    have hωi : ∀ j ∈ L, form Q (simpleRoot j) (ω i) = 0 := by
      intro j hj
      change F16.CoxeterMatrix.geometricForm Q.M _ _ = _
      rw [hω]; exact if_neg (fun (e : j=i) => hi (e ▸ hj))
    have hw₁ := hL _ hωi
    have hzω : vec Q z (vec Q z⁻¹ (ω i)) = ω i :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
    have hw₂ := hTC (vec Q z⁻¹ (ω i)) ((horth _).1 (by rwa [hzω]))
    have hw₂' : vec Q w⁻¹ (vec Q z⁻¹ (ω i)) = -vec Q z⁻¹ (ω i) := by
      have h := congrArg (vec Q w⁻¹) hw₂
      rw [vec_inv] at h
      change _ = grp Q w⁻¹ (-_) at h
      rw [map_neg] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    dsimp only [s]
    rw [vec_mul,vec_mul,vec_mul,hw₂']
    change grp Q w (grp Q z (-_)) = _
    rw [map_neg,show grp Q z (vec Q z⁻¹ (ω i)) = _ from hzω,map_neg,show grp Q w (ω i) = _ from hw₁,neg_neg]
  have hs : s = 1 := by
    by_contra hn
    obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one hn
    have H := F8.nonpos_of_length_gt Q.cs s i hi
    by_cases hmem : i ∈ L
    · obtain ⟨j,hj⟩ := sroot ⟨i,hmem⟩
      have hh := H j
      change (vec Q s (simpleRoot i)) j ≤ 0 at hh
      rw [hj,F16.Glue.simpleRoot_apply_self] at hh
      norm_num at hh
    · have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs s (simpleRoot i) (ω i)
      change F16.CoxeterMatrix.geometricForm Q.M (vec Q s _) (vec Q s _) = _ at hh
      rw [sweight i hmem,F44.Orth.form_weight hω,F44.Orth.form_weight hω,F16.Glue.simpleRoot_apply_self] at hh
      have h := H i
      change (vec Q s (simpleRoot i)) i ≤ 0 at h
      linarith
  have hcomm : w*z = z*w := by
    have hh := congrArg (fun g : Q.G => g*z*w) hs
    dsimp only [s] at hh
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using hh
  intro a b hab
  have he := congrArg (fun g : Q.G => vec Q g (simpleRoot (f a))) hcomm
  simp only [vec_mul,hf,hw] at he
  change -simpleRoot (D a.val) = grp Q z (-simpleRoot (D (f a))) at he
  rw [hab,map_neg,neg_inj] at he
  have hh := congrArg (vec Q z⁻¹) he
  rw [back b,vec_inv] at hh
  exact (neg_simple_inj Q (congrArg Neg.neg hh)).symm

theorem square_normal_negative (hn : IsNF Q L (u*u) 1) (hp : FixTriv Q u 1 1) :
    ∀ x, (∀ i ∈ L, form Q (simpleRoot i) x = 0) → vec Q u x = -x := by
  intro x hx
  have hδ : dlin Q (1 : Equiv.Perm Q.B) x = x := by
    change Finsupp.mapDomain id x = x
    rw [Finsupp.mapDomain_id]
  have h := (hn.2.2 x).2 ⟨fun i hi => by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,show F16.CoxeterMatrix.geometricForm Q.M _ _ = 0 from hx i hi]
    simp,hδ⟩
  change vec Q (u*u) (Finsupp.mapDomain id _) = _ at h
  rw [Finsupp.mapDomain_id,vec_mul] at h
  have hzero := hp (vec Q u x + x) (by
    change grp Q u (Finsupp.mapDomain id _) = _
    rw [Finsupp.mapDomain_id,map_add,one_smul]
    change vec Q u (vec Q u x) + vec Q u x = _
    rw [h,add_comm])
  exact eq_neg_of_add_eq_zero_left hzero

theorem opposition_split (D : Equiv.Perm Q.B) (w : Q.G)
    (hw : ∀ i, vec Q w (simpleRoot i) = -simpleRoot (D i))
    (hd : ∀ x, vec Q w x = -Finsupp.mapDomain D x)
    (hn : IsNF Q L (u*u) 1) (hp : FixTriv Q u 1 1) :
    ∃ k ∈ parabolic Q.cs ↑L,
      (∀ x, grp Q u x = -(grp Q k (Finsupp.mapDomain D x))) ∧
      (∀ x, grp Q u x = -x → ∀ a ∈ L, grp Q (Q.cs.simple a) x=x) := by
  classical
  have hh := square_normal_negative Q u L hn hp
  obtain ⟨_,_,hW⟩ := opposition_on_orthogonal Q D w hw L u hh
  let k := u*w⁻¹
  obtain ⟨ω,hω⟩ := F20.Glue.exists_isFundamentalWeights Q.cs
  have hk : k ∈ parabolic Q.cs ↑L := by
    suffices H : ∀ i ∈ (↑L : Set Q.B)ᶜ, vec Q k (ω i) = ω i by
      have HH := (F20.Glue.fixer_fundamentalWeights Q.cs hω (↑L : Set Q.B)ᶜ k).1 H
      change k ∈ F20.parabolic Q.cs (↑L : Set Q.B)
      simpa only [compl_compl] using HH
    intro i hi
    have base : ∀ j ∈ L, form Q (simpleRoot j) (ω i) = 0 := by
      intro j hj
      change F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot j) (ω i) = 0
      rw [hω]; exact if_neg (fun (e : j=i) => hi (e ▸ hj))
    have hw' := congrArg (vec Q w⁻¹) (hW _ base)
    rw [vec_inv] at hw'
    change ω i = grp Q w⁻¹ (-ω i) at hw'
    rw [map_neg] at hw'
    have hw'' : vec Q w⁻¹ (ω i) = -ω i := neg_eq_iff_eq_neg.mp hw'.symm
    change vec Q (u*w⁻¹) (ω i) = _
    rw [vec_mul,hw'']
    change grp Q u (-ω i) = _
    rw [map_neg,show grp Q u (ω i) = _ from hh _ base,neg_neg]
  refine ⟨k,hk,?_,?_⟩
  · intro x
    have h := hd x
    have he : Finsupp.mapDomain D x = -vec Q w x := neg_eq_iff_eq_neg.mp h.symm
    rw [he,map_neg,neg_neg]
    change vec Q u x = vec Q (u*w⁻¹) (vec Q w x)
    rw [vec_mul,vec_inv]
  · intro x hx
    apply ((hn.2.2 x).1 ?_).1
    change vec Q (u*u) (Finsupp.mapDomain id x) = x
    change vec Q u x = -x at hx
    rw [Finsupp.mapDomain_id,vec_mul,hx]
    change grp Q u (-x) = x
    rw [map_neg,show grp Q u x = -x from hx,neg_neg]

end OppositionTransport

theorem even_without_real_eigenvectors {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (m : Module.End ℝ E) (hn : ∀ (t : ℝ) x, m x = t • x → x = 0) : Even (Module.finrank ℝ E) := by
  classical
  by_contra h
  have hodd : Odd (Module.finrank ℝ E) := Nat.not_even_iff_odd.mp h
  have ho : Odd m.charpoly.natDegree := (LinearMap.charpoly_natDegree m).symm ▸ hodd
  obtain ⟨t,ht⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  have hv := (Module.End.hasEigenvalue_iff_isRoot_charpoly m t).2 ht
  obtain ⟨x,hx⟩ := hv.exists_hasEigenvector
  exact hx.2 (hn t x (Module.End.mem_eigenspace_iff.mp hx.1))

theorem geom_orth_of_two {i j : Q.B} (hm : Q.M i j = 2) :
    form Q (simpleRoot i) (simpleRoot j) = 0 := by
  unfold form
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,hm]
  norm_num [Real.cos_pi_div_two]

noncomputable abbrev coordSpace (A : Finset Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  (Finsupp.lmapDomain ℝ ℝ (Subtype.val : A → Q.B)).range

theorem coordSpace_coeff {A : Finset Q.B} {x : Q.B →₀ ℝ} (hx : x ∈ coordSpace Q A)
    {i : Q.B} (hi : i ∉ A) : x i = 0 := by
  obtain ⟨y,rfl⟩ := hx
  exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a,ha⟩ => hi (ha ▸ a.property))

theorem separated_span_pres (A : Finset Q.B) (hsep : ∀ i ∈ A, ∀ j ∈ L, j ∉ A → Q.M i j = 2)
    (g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) :
    ∀ x ∈ coordSpace Q A, grp Q g x ∈ coordSpace Q A := by
  classical
  let D := coordSpace Q A
  have root_mem (i : A) : simpleRoot i.val ∈ D := by
    exact ⟨simpleRoot i,(F58.XjApi.simpleRoot_mapDomain (Subtype.val : A → Q.B) i).symm⟩
  have single_pres (i : Q.B) (hiL : i ∈ L) (x : Q.B →₀ ℝ) (hx : x ∈ D) : vec Q (Q.cs.simple i) x ∈ D := by
    rw [show vec Q (Q.cs.simple i) x = x - (2 * form Q (simpleRoot i) x) • simpleRoot i from
      F16.Glue.geometricRepresentation_simple_apply Q.cs i x]
    by_cases hiA : i ∈ A
    · exact D.sub_mem hx (D.smul_mem _ (root_mem ⟨i,hiA⟩))
    · have hz : form Q (simpleRoot i) x = 0 := by
        have hsym : form Q (simpleRoot i) x = form Q x (simpleRoot i) := F16.Glue.geometricForm_comm _ _
        rw [hsym]
        change F8.CoxeterMatrix.geometricForm Q.M x (simpleRoot i) = 0
        rw [F8.CH.form_eq_sum]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k ∈ A
        · rw [show F8.CoxeterMatrix.geometricForm Q.M (F8.simpleRoot k) (simpleRoot i) = 0 from
            geom_orth_of_two Q (hsep k hk i hiL hiA),mul_zero]
        · rw [coordSpace_coeff Q hx hk,zero_mul]
      simpa [hz] using hx
  let keeps (g : Q.G) := ∀ x ∈ D, vec Q g x ∈ D
  have pres {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L) : keeps g ∧ keeps g⁻¹ := by
    change g ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hg
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i,hiL,rfl⟩ := ha
      have hinv : (Q.cs.simple i)⁻¹ = Q.cs.simple i := by simp
      rw [hinv]
      exact ⟨single_pres i hiL,single_pres i hiL⟩
    | one =>
      have hh : keeps 1 := by intro x hx; simpa [vec,grp] using hx
      simpa using And.intro hh hh
    | mul a b _ _ ha hb =>
      constructor
      · intro x hx
        rw [vec_mul]
        exact ha.1 _ (hb.1 x hx)
      · intro x hx
        rw [mul_inv_rev,vec_mul]
        exact hb.2 _ (ha.2 x hx)
    | inv a _ ha => simpa using And.intro ha.2 ha.1
  exact (pres hg).1

theorem supported_fixed_zero (A : Finset Q.B) (hAL : A ⊆ L) (x : Q.B →₀ ℝ)
    (hx : x ∈ coordSpace Q A) (hf : ∀ k ∈ L, grp Q (Q.cs.simple k) x = x) : x = 0 := by
  classical
  by_contra hne
  have hzero : form Q x x = 0 := by
    change F8.CoxeterMatrix.geometricForm Q.M x x = 0
    rw [F8.CH.form_eq_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ A
    · have h := hf k (hAL hk)
      rw [show grp Q (Q.cs.simple k) x = x - (2 * form Q (simpleRoot k) x) • simpleRoot k from
        F16.Glue.geometricRepresentation_simple_apply Q.cs k x] at h
      have hh := congrArg (fun z : Q.B →₀ ℝ => z k) h
      simp [F16.simpleRoot] at hh
      have he : form Q (simpleRoot k) x = 0 := hh
      exact mul_eq_zero.mpr (Or.inr he)
    · exact mul_eq_zero.mpr (Or.inl (coordSpace_coeff Q hx hk))
  exact (F8.geometricForm_pos Q.cs x hne).ne' hzero

end U04Aux
end HXRF
