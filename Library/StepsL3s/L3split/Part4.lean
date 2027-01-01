/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part3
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

namespace U16Aux
variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
theorem aboveDim (K : Finset (Finset V)) {n : ℤ} (hn : dim K < n) :
    IsEmpty (faces K n) := by
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  obtain ⟨hsK, heq⟩ := Finset.mem_filter.mp hs
  have hle : s.card ≤ K.sup Finset.card := Finset.le_sup hsK
  unfold dim at hn
  omega

theorem topFree (K : Finset (Finset V)) : Module.Free ℤ (homology K (dim K)) := by
  classical
  let d := dim K
  let : IsEmpty (faces K (d + 1)) := aboveDim K (by dsimp [d]; omega)
  have hz : bd K (d + 1) d = 0 := by
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  let Z := LinearMap.ker (bd K d (d - 1))
  have hbot : (LinearMap.range (bd K (d + 1) d)).comap Z.subtype = ⊥ := by
    rw [LinearMap.range_eq_bot.mpr hz, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have : Module.Free ℤ (Chains K d) := inferInstance
  have : Module.Finite ℤ (Chains K d) := inferInstance
  have : Module.Free ℤ Z := inferInstance
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hbot).symm

theorem goodG_iff (K : Finset (Finset V)) : GoodG K ↔ LowerVanishing K :=
  ⟨And.left, fun h => ⟨h, topFree K⟩⟩

theorem squareFixed {Q : CoxFactor} {u : Q.G} {δ : Equiv.Perm Q.B} {s : ℝ}
    (hs : s * s = 1) (ht : FixTriv Q u δ (-s)) {x : Q.B →₀ ℝ}
    (hx : pLin Q u δ (pLin Q u δ x) = x) : pLin Q u δ x = s • x := by
  let p := pLin Q u δ
  change p (p x) = x at hx
  have h : p (p x - s • x) = (-s) • (p x - s • x) := by
    rw [map_sub, map_smul, hx, smul_sub, neg_smul, neg_smul, smul_smul, hs, one_smul]
    abel
  exact sub_eq_zero.mp (ht _ h)

theorem goodG_iso {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : Finset (Finset V)} {L : Finset (Finset W)} (h : SimpIso K L) :
    GoodG K ↔ GoodG L := by
  rw [goodG_iff, goodG_iff]
  exact F11.simpIso_lowerVanishing K L h

theorem selectedSphere {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V]
    {X : Finset (Finset W)} {S : Finset (Finset V)} {d : ℤ}
    (C : Finset V) {k : ℕ} (hs : IsHomologySphere S d)
    (hc : ∀ f ∈ facets S, (f ∩ C).card = k)
    (hi : SimpIso (induced S C) X) : GoodG X := by
  apply (goodG_iso hi).mp
  apply (goodG_iff _).mpr
  have hcm := F2.induced_isCM_of_const S d C k hs hc
  have hem := hcm.2 ∅ hcm.1.1
  have hl : link (induced S C) ∅ = induced S C := by ext; simp [link]
  rwa [hl] at hem

theorem diag_square (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hd : δ * δ = 1)
    (x : Q.B →₀ ℝ) : dlin Q δ (dlin Q δ x) = x := by
  change Finsupp.mapDomain δ (Finsupp.mapDomain δ x) = x
  rw [← Finsupp.mapDomain_comp]
  have h : δ ∘ δ = id := congrArg (fun e : Equiv.Perm Q.B => (e : Q.B → Q.B)) hd
  rw [h, Finsupp.mapDomain_id]

theorem square_in_group (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) :
    ∃ w : Q.G, ∀ x, grp Q w x = pLin Q u δ (pLin Q u δ x) := by
  obtain ⟨l, hl⟩ := Q.cs.wordProd_surjective u
  let v := Q.cs.wordProd (l.map δ)
  have hv := F20.L0Api.thetaV_word Q.cs δ hδ.1 l
  rw [hl] at hv
  refine ⟨u * v, fun x => ?_⟩
  have hdiag (y : Q.B →₀ ℝ) : dlin Q δ y = F20.thetaV δ y := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single i a => simp [dlin, F20.L0Api.thetaV_single]
  change grp Q (u * v) x = grp Q u (dlin Q δ (grp Q u (dlin Q δ x)))
  have heq (z) : dlin Q δ (grp Q u z) = grp Q v (dlin Q δ z) := by
    rw [hdiag, hdiag]
    exact hv z
  rw [heq, diag_square Q δ hd]
  exact DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) u v) x

theorem square_fixed_flat (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (x : Q.B →₀ ℝ) :
    pLin Q u δ (pLin Q u δ x) = x ↔
      ∀ t : Q.G, Q.cs.IsReflection t →
        (∀ y, pLin Q u δ (pLin Q u δ y) = y → grp Q t y = y) → grp Q t x = x := by
  refine ⟨fun hx t _ ht => ht x hx, fun hx => ?_⟩
  obtain ⟨w, hw⟩ := square_in_group Q u δ hδ hd
  let E := LinearMap.ker ((pLin Q u δ).comp (pLin Q u δ) - LinearMap.id)
  have hE (y) : y ∈ E ↔ pLin Q u δ (pLin Q u δ y) = y := sub_eq_zero
  have hm := (F49.stab_subspace Q.cs E w).mp (fun y hy => (hw y).trans ((hE y).mp hy))
  rw [← hw]
  clear hw
  induction hm using Subgroup.closure_induction with
  | mem t ht => exact hx t ht.1 (fun y hy => ht.2 y ((hE y).mpr hy))
  | one => exact DFunLike.congr_fun (map_one (F16.CoxeterSystem.geometricRepresentation Q.cs)) x
  | mul a b _ _ ha hb =>
    change F16.CoxeterSystem.geometricRepresentation Q.cs (a * b) x = x
    rw [map_mul, Module.End.mul_apply]
    change grp Q a (grp Q b x) = x
    rw [hb, ha]
  | inv a _ ha =>
    change F16.CoxeterSystem.geometricRepresentation Q.cs a⁻¹ x = x
    conv_lhs => rw [← ha]
    exact Representation.inv_self_apply _ _ _

theorem act_mem (Q : CoxFactor) (u : Q.G) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs u v ∈ verts (cpf Q.cs Q.chi) := by
  exact F52.Shared.act_mem_verts Q u hv

theorem diag_fx (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ)
    (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    dact δ (Fx Q.chi F v) = Fx Q.chi F (dact δ v) := by
  have h := F47.diag_rx_sx Q.cs Q.chi δ hδ.1 hδ.2
  cases F with
  | S => exact h.1 v hv
  | SR =>
    change dact δ (Sx Q.chi (Rx Q.chi v)) = Sx Q.chi (Rx Q.chi (dact δ v))
    rw [h.1 _ (F52.Shared.rx_mem_verts Q hv), h.2 (F44.levels_L1 Q) _ hv]

theorem piece_square (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1)
    (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u δ (pieceT Q (some F) u δ v) =
      ⟨v.root, pLin Q u δ (pLin Q u δ v.pt)⟩ := by
  let A := fun v => act Q.cs u (dact δ v)
  have hmem (y) (hy : y ∈ verts (cpf Q.cs Q.chi)) : dact δ y ∈ verts (cpf Q.cs Q.chi) :=
    (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1.1.1 hy
  obtain ⟨_, hcomm, hinv⟩ := F44.jvtgt Q F
  have hc (y) (hy : y ∈ verts (cpf Q.cs Q.chi)) :
      A (Fx Q.chi F y) = Fx Q.chi F (A y) := by
    dsimp [A]
    rw [diag_fx Q F δ hδ y hy, hcomm _ _ (hmem y hy)]
  have ha : A v ∈ verts (cpf Q.cs Q.chi) := act_mem Q _ _ (hmem v hv)
  change Fx Q.chi F (A (Fx Q.chi F (A v))) = _
  rw [hc _ ha, hinv _ (act_mem Q _ _ (hmem (A v) ha))]
  cases v with
  | mk a y =>
    change CPFVtx.mk (dlin Q δ (dlin Q δ a)) _ = _
    rw [diag_square Q δ hd a]
    rfl

theorem cpf_root_inj (Q : CoxFactor) {f : Finset (CPFVtx Q.B)} (hf : f ∈ cpf Q.cs Q.chi) :
    Set.InjOn CPFVtx.root (f : Set (CPFVtx Q.B)) := by
  obtain ⟨⟨g, u⟩, _, rfl⟩ := Finset.mem_image.mp hf
  intro x hx y hy h
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  change a = b at h
  subst b
  rfl

theorem point_ne_zero (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    v.pt ≠ 0 := by
  classical
  let : DecidableEq Q.B := fun a b => Classical.propDecidable (a = b)
  have inject0 (w : Q.G) {x : Q.B →₀ ℝ} (h : grp Q w x = 0) : x = 0 := by
    have he := Representation.inv_self_apply (F16.CoxeterSystem.geometricRepresentation Q.cs) w x
    change grp Q w⁻¹ (grp Q w x) = x at he
    simpa [h] using he.symm
  obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1
  obtain ⟨⟨f, w⟩, hf, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  intro hz
  have hx := inject0 w hz
  have ha0 := (F16.one_sub_cox_bijective Q.cs Q.chi).2 a
  rw [hx, map_zero, sub_zero] at ha0
  have haPos := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hf).1).1 ha
  have hn (i : Q.B) : simpleRoot i ≠ 0 := by
    simp [simpleRoot]
  rcases Finset.mem_union.mp haPos with h | h
  · obtain ⟨⟨g, j⟩, _, hg⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact hn j (inject0 g (hg.trans ha0.symm))
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hn i (neg_eq_zero.mp (hi.trans ha0.symm))

theorem fixed_on_atom (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1)
    {A : Finset (CPFVtx Q.B)} (hA : A ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ))
    {v : CPFVtx Q.B} (hv : v ∈ A) : pLin Q u δ (pLin Q u δ v.pt) = v.pt := by
  obtain ⟨hf, _, himg, _⟩ := Finset.mem_filter.mp hA
  have step {z} (hz : z ∈ A) : pieceT Q (some F) u δ z ∈ A :=
    himg ▸ Finset.mem_image_of_mem _ hz
  have hvertex : v ∈ verts (cpf Q.cs Q.chi) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hf, hv⟩,
      (cpf_isComplex Q.cs Q.chi).2 _ hf _ (Finset.singleton_subset_iff.mpr hv)⟩
  have ht := step (step hv)
  rw [piece_square Q F u δ hδ hd v hvertex] at ht
  exact congrArg CPFVtx.pt (cpf_root_inj Q hf ht hv rfl)

/-- Discarding vertices outside the retained atoms does not change the orbit complex. -/
theorem orbit_filter {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (P : V → Prop) [DecidablePred P] (h : ∀ A ∈ atoms Y T, ∀ v ∈ A, P v) :
    orbitC Y T = orbitC (Y.filter fun f => ∀ v ∈ f, P v) T := by
  classical
  let Y' := Y.filter fun f => ∀ v ∈ f, P v
  have hf {f} : f ∈ Y' ↔ f ∈ Y ∧ ∀ v ∈ f, P v := Finset.mem_filter
  have ha : atoms Y T = atoms Y' T := by
    ext A
    constructor
    · intro hA
      obtain ⟨hm, hn, hT, hmin⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hf.mpr ⟨hm, h _ hA⟩, hn, hT,
        fun t ht => hmin t (hf.mp ht).1⟩
    · intro hA
      obtain ⟨hm, hn, hT, hmin⟩ := Finset.mem_filter.mp hA
      obtain ⟨hy, hp⟩ := hf.mp hm
      exact Finset.mem_filter.mpr ⟨hy, hn, hT, fun t ht hsub =>
        hmin t (hf.mpr ⟨ht, fun v hv => hp v (hsub hv)⟩) hsub⟩
  change orbitC Y T = orbitC Y' T
  ext σ
  simp only [orbitC, ← ha, Finset.mem_filter, Finset.mem_powerset, hf]
  refine ⟨fun ⟨hσ, hY⟩ => ⟨hσ, hY, ?_⟩, fun ⟨hσ,hY,_⟩ => ⟨hσ,hY⟩⟩
  intro v hv
  obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hσ hA)
  exact h a ha v hv

theorem piece_on_eigenspace (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1)
    (ht : FixTriv Q u δ (-s)) :
    piece Q (some F) u δ =
      orbitC ((cpf Q.cs Q.chi).filter fun f => ∀ v ∈ f, pLin Q u δ v.pt = s • v.pt)
        (pieceT Q (some F) u δ) := by
  apply orbit_filter
  exact fun A hA v hv => squareFixed hs ht (fixed_on_atom Q F u δ hδ hd hA hv)

theorem noEigen_good (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1)
    (hp : FixTriv Q u δ 1) (hm : FixTriv Q u δ (-1)) : GoodG (piece Q (some F) u δ) := by
  classical
  have he : atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hf, hne, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨v, hv⟩ := hne
    have hvertex : v ∈ verts (cpf Q.cs Q.chi) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hf, hv⟩,
        (cpf_isComplex Q.cs Q.chi).2 _ hf _ (Finset.singleton_subset_iff.mpr hv)⟩
    exact point_ne_zero Q v hvertex (hp _ (squareFixed (s := 1) (by norm_num) hm
      (fixed_on_atom Q F u δ hδ hd hA hv)))
  have hem : (∅ : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (cpf_isComplex _ _).1
  have hpiece : piece Q (some F) u δ = {∅} := by simp [piece, orbitC, he, hem]
  apply (goodG_iff _).mpr
  rw [hpiece]
  intro n hn
  simp [dim] at hn
  have : IsEmpty (faces ({∅} : Finset (Finset (AtomOf (CPFVtx Q.B)))) n) := by
    refine ⟨fun ⟨s, hs⟩ => ?_⟩
    have heq := (Finset.mem_filter.mp hs).2
    omega
  infer_instance

/-- If just one eigenvalue of sign ±1 survives, its eigenspace is a conjugate of
the fixed subspace of a standard parabolic. -/
theorem standard_eigenspace (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1)
    (ht : FixTriv Q u δ (-s)) :
    ∃ (v : Q.G) (L : Set Q.B), ∀ x, pLin Q u δ x = s • x ↔
      ∀ k ∈ F16.parabolic Q.cs L, grp Q k (grp Q v x) = grp Q v x := by
  classical
  obtain ⟨w, hw⟩ := square_in_group Q u δ hδ hd
  let E := LinearMap.ker (grp Q w - LinearMap.id)
  have hE (x) : x ∈ E ↔ grp Q w x = x := sub_eq_zero
  have he (x) : pLin Q u δ x = s • x ↔ x ∈ E := by
    rw [hE, hw]
    refine ⟨fun h => ?_, squareFixed hs ht⟩
    rw [h, map_smul, h, smul_smul, hs, one_smul]
  obtain ⟨S, hS⟩ : E.FG := IsNoetherian.noetherian E
  have hP : F25.Defs.PFDFacts Q.cs :=
    ⟨F25.PFD.pfd_exists Q.cs, fun _ _ _ => F25.PFD.pfd_unique Q.cs,
      fun _ _ _ => F25.PFD.pfd_stab Q.cs⟩
  obtain ⟨v,L,hv⟩ := F25.Dom.stabFin Q.cs S hP
  have fix (g : Q.G) : (∀ x ∈ E, grp Q g x = x) ↔ v*g*v⁻¹ ∈ F16.parabolic Q.cs L := by
    refine ⟨fun hg => (hv g).mp (fun x hx => hg x ?_), fun hg => ?_⟩
    · rw [← hS]
      exact Submodule.subset_span hx
    · have hh := (hv g).mpr hg
      have incl : E ≤ LinearMap.ker (grp Q g - LinearMap.id) := by
        rw [← hS, Submodule.span_le]
        exact fun x hx => sub_eq_zero.mpr (hh x hx)
      exact fun x hx => sub_eq_zero.mp (incl hx)
  refine ⟨v,L,fun x => ?_⟩
  rw [he]
  constructor
  · intro hx k hk
    let g := v⁻¹*k*v
    have heq : v*g*v⁻¹ = k := by dsimp [g]; group
    rw [← heq] at hk ⊢
    exact (F25.Dom.conj_fix_iff Q.cs v g x).mpr ((fix g).mpr hk x hx)
  · intro hx
    apply (hE x).mpr
    apply (F25.Dom.conj_fix_iff Q.cs v w x).mp
    exact hx _ ((fix w).mp (fun y hy => (hE y).mp hy))

open Classical in
theorem piece_on_standard_flat (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1)
    (ht : FixTriv Q u δ (-s)) :
    ∃ (v : Q.G) (L : Set Q.B), (∀ x, pLin Q u δ x = s • x ↔
      ∀ k ∈ F16.parabolic Q.cs L, grp Q k (grp Q v x) = grp Q v x) ∧
      piece Q (some F) u δ =
      orbitC ((cpf Q.cs Q.chi).filter fun f =>
        ∀ z ∈ f, ∀ k ∈ F16.parabolic Q.cs L, grp Q k (grp Q v z.pt) = grp Q v z.pt)
        (pieceT Q (some F) u δ) := by
  obtain ⟨v,L,hv⟩ := standard_eigenspace Q u δ hδ hd s hs ht
  refine ⟨v,L,hv,?_⟩
  rw [piece_on_eigenspace Q F u δ hδ hd s hs ht]
  congr 1
  apply Finset.filter_congr
  intro f _
  exact forall₂_congr (fun z _ => hv z.pt)

theorem face_coord_sign (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (i : Q.B) :
    (∀ a ∈ f, 0 ≤ a i) ∨ (∀ a ∈ f, a i ≤ 0) := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  obtain ⟨hpos, hcompat⟩ := Finset.mem_filter.mp hf
  have hsub := Finset.mem_powerset.mp hpos
  by_cases h : ∀ a ∈ f, 0 ≤ a i
  · exact Or.inl h
  push Not at h
  obtain ⟨a, ha, hneg⟩ := h
  have hea : a = -simpleRoot i := by
    rcases Finset.mem_union.mp (hsub ha) with hp | hn
    · exact False.elim ((not_lt_of_ge ((Finset.mem_filter.mp hp).2 i)) hneg)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
      by_contra hij
      have hj : j ≠ i := fun he => hij (he ▸ rfl)
      simp [simpleRoot, hj] at hneg
  right
  intro b hb
  by_cases he : a = b
  · simpa [← he] using hneg.le
  · exact le_of_eq ((F49.C1Api.compat_neg_simple Q.cs Q.chi i b (hsub hb)).mp (hea ▸ hcompat a ha b hb he))

theorem face_points (Q : CoxFactor) {f : Finset (CPFVtx Q.B)} (hf : f ∈ cpf Q.cs Q.chi)
    {v z : CPFVtx Q.B} (hv : v ∈ f) (hz : z ∈ f)
    (he : v.pt = z.pt ∨ v.pt = -z.pt) : v = z := by
  obtain ⟨⟨g, w⟩, hg, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
  let c := Q.chi.prod true * Q.chi.prod false
  let D := (LinearMap.id - grp Q c).comp (grp Q w⁻¹)
  have label (x : Q.B →₀ ℝ) : D (grp Q w (xv Q.chi x)) = x := by
    change grp Q w⁻¹ (grp Q w (xv Q.chi x)) - grp Q c (grp Q w⁻¹ (grp Q w (xv Q.chi x))) = x
    rw [show grp Q w⁻¹ (grp Q w (xv Q.chi x)) = xv Q.chi x from Representation.inv_self_apply _ _ _]
    exact (F16.one_sub_cox_bijective Q.cs Q.chi).2 _
  change grp Q w (xv Q.chi a) = grp Q w (xv Q.chi b) ∨ grp Q w (xv Q.chi a) = -grp Q w (xv Q.chi b) at he
  suffices hab : a = b by subst b; rfl
  rcases he with he | he
  · simpa only [label] using congrArg D he
  · have hab : a = -b := by simpa only [map_neg,label] using congrArg D he
    ext j
    have hc : a j = -b j := by rw [hab]; rfl
    rcases face_coord_sign Q (Finset.mem_product.mp hg).1 j with h | h <;> linarith [h a ha, h b hb]

theorem fx_sign (Q : CoxFactor) (F : Refl) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Fx Q.chi F v).pt = v.pt ∨ (Fx Q.chi F v).pt = -v.pt := by
  have sx {z} (hz : z ∈ verts (cpf Q.cs Q.chi)) :
      (Sx Q.chi z).pt = z.pt ∨ (Sx Q.chi z).pt = -z.pt := by
    have h := F47.OptApi.sx_lift Q.cs Q.chi z hz
    by_cases hl : z.root ∈ lev Q.chi 0
    · exact Or.inl (by rw [h.1 hl])
    · exact Or.inr (by rw [h.2 hl])
  cases F with
  | S => exact sx hv
  | SR =>
    change (Sx Q.chi (Rx Q.chi v)).pt = _ ∨ (Sx Q.chi (Rx Q.chi v)).pt = _
    have ht := sx (F47.OptApi.rx_mem_verts Q.cs Q.chi hv)
    have h := F47.OptApi.rx_lift Q.cs Q.chi (F44.levels_L1 Q) v hv
    by_cases hl : v.root ∈ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1)
    · have he := congrArg CPFVtx.pt (h.1 hl)
      change (Rx Q.chi v).pt = -v.pt at he
      simpa only [he, neg_neg, or_comm] using ht
    · have he := congrArg CPFVtx.pt (h.2 hl)
      change (Rx Q.chi v).pt = v.pt at he
      simpa only [he] using ht

theorem points_fixed_on_atom (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1) (ht : FixTriv Q u δ (-s))
    {A : Finset (CPFVtx Q.B)} (hA : A ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ))
    {v : CPFVtx Q.B} (hv : v ∈ A) : pieceT Q (some F) u δ v = v := by
  obtain ⟨hf, _, himg, _⟩ := Finset.mem_filter.mp hA
  have hv' : v ∈ verts (cpf Q.cs Q.chi) :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hf, hv⟩,
      (cpf_isComplex Q.cs Q.chi).2 _ hf _ (Finset.singleton_subset_iff.mpr hv)⟩
  have hT : pieceT Q (some F) u δ v ∈ A := himg ▸ Finset.mem_image_of_mem _ hv
  apply face_points Q hf hT hv
  have him := (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1.1.1 hv'
  have hfsgn := fx_sign Q F _ (act_mem Q u _ him)
  change (pieceT Q (some F) u δ v).pt = pLin Q u δ v.pt ∨
    (pieceT Q (some F) u δ v).pt = -(pLin Q u δ v.pt) at hfsgn
  have heig := squareFixed hs ht (fixed_on_atom Q F u δ hδ hd hA hv)
  have hsign : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hsign with rfl | rfl <;> simpa [heig, or_comm] using hfsgn

theorem atom_singleton (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1) (ht : FixTriv Q u δ (-s))
    {A : Finset (CPFVtx Q.B)} (hA : A ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)) :
    ∃ v, A = {v} ∧ pieceT Q (some F) u δ v = v := by
  obtain ⟨hf, ⟨v,hv⟩, _, hmin⟩ := Finset.mem_filter.mp hA
  have htv := points_fixed_on_atom Q F u δ hδ hd s hs ht hA hv
  have hsub : {v} ⊆ A := Finset.singleton_subset_iff.mpr hv
  exact ⟨v,(hmin _ ((cpf_isComplex Q.cs Q.chi).2 _ hf _ hsub) hsub
    (Finset.singleton_nonempty _) (by simp [htv])).symm,htv⟩

def singleEmb (V : Type) : V ↪ AtomOf V where
  toFun x := ⟨{x}⟩
  inj' _ _ h := Finset.singleton_inj.mp (congrArg AtomOf.val h)

open Classical in
def fixedFaces {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) :=
  Y.filter (fun f => ∀ x ∈ f, T x = x)

theorem single_eq {V : Type} {x : V} {A : AtomOf V} (he : A.val = {x}) : singleEmb V x = A := by
  cases A
  exact congrArg AtomOf.mk he.symm

theorem orbit_single_image {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (hY : IsComplex Y) (hs : ∀ A ∈ atoms Y T, ∃ x, A = {x} ∧ T x = x) :
    orbitC Y T = (fixedFaces Y T).image (Finset.map (singleEmb V)) := by
  classical
  have hu (f : Finset V) : (f.map (singleEmb V)).biUnion AtomOf.val = f := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_map, exists_exists_and_eq_and]
    change (∃ a ∈ f, x ∈ ({a} : Finset V)) ↔ x ∈ f
    simp
  ext σ
  constructor
  · intro hσ
    obtain ⟨hsub,hf⟩ := Finset.mem_filter.mp hσ
    have hA {A : AtomOf V} (h : A ∈ σ) : A.val ∈ atoms Y T := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hsub h)
      exact ha
    let f := σ.biUnion AtomOf.val
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨A,hAσ,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨v,he,ht⟩ := hs _ (hA hAσ)
      rw [he, Finset.mem_singleton] at hx
      rwa [hx]
    · ext A
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
        obtain ⟨B,hB,hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨y,he,_⟩ := hs _ (hA hB)
        rw [he,Finset.mem_singleton] at hx
        rwa [hx, single_eq he]
      · intro h
        obtain ⟨x,he,_⟩ := hs _ (hA h)
        have hx : x ∈ A.val := by simp [he]
        exact Finset.mem_map.mpr ⟨x,Finset.mem_biUnion.mpr ⟨A,h,hx⟩,single_eq he⟩
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by simpa only [hu] using hm⟩
    intro A hA
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hA
    apply Finset.mem_map.mpr
    refine ⟨{x}, Finset.mem_filter.mpr ⟨hY.2 _ hm _ (Finset.singleton_subset_iff.mpr hx),
      Finset.singleton_nonempty _, by simp [ht x hx], ?_⟩,rfl⟩
    intro t _ hsub ht _
    obtain ⟨y,hy⟩ := ht
    have hxy := Finset.mem_singleton.mp (hsub hy)
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hxy ▸ hy))

theorem mapped_iso {V W : Type} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (e : V ↪ W) (hX : IsComplex X) : SimpIso X (X.image (Finset.map e)) := by

  classical
  let Y := X.image (Finset.map e)
  have vx {f : Finset V} (hf : f ∈ X) {x} (hx : x ∈ f) : x ∈ verts X :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,hf,hx⟩,
      hX.2 _ hf _ (Finset.singleton_subset_iff.mpr hx)⟩
  have vy {y} : y ∈ verts Y ↔ ∃ x ∈ verts X, e x = y := by
    constructor
    · intro h
      obtain ⟨g,hg,hy⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x,vx hf hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have hs := (Finset.mem_filter.mp hx).2
      have he : {e x} ∈ Y := Finset.mem_image.mpr ⟨{x}, hs, Finset.map_singleton _ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,he,Finset.mem_singleton_self _⟩,he⟩
  let E : ↥(verts X) → ↥(verts Y) := fun x => ⟨e x,vy.mpr ⟨x,x.2,rfl⟩⟩
  have hbij : Function.Bijective E := by
    constructor
    · exact fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro y
      obtain ⟨x,hx,he⟩ := vy.mp y.2
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  let b := Equiv.ofBijective E hbij
  refine ⟨b, fun f hf x hx => vx hf hx, ?_, ?_⟩
  · intro f hf y hy
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact vy.mpr ⟨x,vx hg hx,rfl⟩
  · intro t
    let t' := t.map (Function.Embedding.subtype (· ∈ verts X))
    have hm : (t.map b.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) = t'.map e := by
      simp only [t',Finset.map_map]
      rfl
    rw [hm]
    change t' ∈ X ↔ t'.map e ∈ Y
    constructor
    · exact fun h => Finset.mem_image_of_mem _ h
    · intro h
      obtain ⟨g,hg,he⟩ := Finset.mem_image.mp h
      rwa [← Finset.map_injective e he]

theorem fixedFaces_complex {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (hY : IsComplex Y) : IsComplex (fixedFaces Y T) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨hY.1, by simp⟩, ?_⟩
  intro f hf g hg
  have hh := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨hY.2 _ hh.1 _ hg, fun x hx => hh.2 x (hg hx)⟩

theorem fixed_complex_iso (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1)
    (ht : FixTriv Q u δ (-s)) :
    SimpIso (fixedFaces (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)) (piece Q (some F) u δ) := by
  classical
  let Y := cpf Q.cs Q.chi
  let T := pieceT Q (some F) u δ
  have hY := cpf_isComplex Q.cs Q.chi
  change SimpIso (fixedFaces Y T) (orbitC Y T)
  rw [orbit_single_image Y T hY (fun _ h => atom_singleton Q F u δ hδ hd s hs ht h)]
  exact mapped_iso _ _ (fixedFaces_complex Y T hY)

theorem restricted_iff (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1)
    (ht : FixTriv Q u δ (-s)) :
    GoodG (piece Q (some F) u δ) ↔
      LowerVanishing (fixedFaces (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)) := by
  rw [← goodG_iff]
  exact (goodG_iso (fixed_complex_iso Q F u δ hδ hd s hs ht)).symm

def positiveLift (Q : CoxFactor) (F : Refl) (a : Q.B →₀ ℝ) : Prop :=
  match F with
  | .S => a ∈ lev Q.chi 0
  | .SR => a ∈ lev Q.chi (Q.chi.order + 1)

theorem rotated_zero (Q : CoxFactor) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    Rphi Q.chi a ∈ lev Q.chi 0 ↔ a ∈ lev Q.chi Q.chi.order := by
  let h := Q.chi.order
  have H := F44.levels_L1 Q
  obtain ⟨l, ⟨hl, hal⟩, huniq⟩ := H.2.1 a ha
  have hm : Rphi Q.chi a ∈ lev Q.chi ((l+2)%(h+2)) := H.2.2 l hl ▸ Set.mem_image_of_mem _ hal
  have hroot := H.1 _ (by have := Nat.mod_lt (l+2) (by omega : 0<h+2); omega) hm
  obtain ⟨j,_,hj⟩ := H.2.1 _ hroot
  have hiff : Rphi Q.chi a ∈ lev Q.chi 0 ↔ (l+2)%(h+2) = 0 := by
    refine ⟨fun h0 => (hj _ ⟨by have := Nat.mod_lt (l+2) (by omega : 0<h+2); omega,hm⟩).trans
      (hj _ ⟨by omega,h0⟩).symm, fun e => e ▸ hm⟩
  rw [hiff]
  have hl' : l ≤ h + 1 := hl
  change _ ↔ a ∈ lev Q.chi h
  have heq : (l+2)%(h+2) = 0 ↔ l = h := by
    by_cases h₁ : l < h
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases e : l = h
      · simp [e]
      · have el : l = h + 1 := by omega
        rw [el, show h+1+2=1+(h+2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  rw [heq]
  exact ⟨fun e => e ▸ hal, fun hm => (huniq _ ⟨by omega,hm⟩).symm⟩

open Classical in
theorem fx_point (Q : CoxFactor) (F : Refl) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Fx Q.chi F v).pt = if positiveLift Q F v.root then v.pt else -v.pt := by
  cases F with
  | S =>
    have h := F47.OptApi.sx_lift Q.cs Q.chi v hv
    change (Sx Q.chi v).pt = _
    by_cases he : v.root ∈ lev Q.chi 0
    · simpa [positiveLift,he] using congrArg CPFVtx.pt (h.1 he)
    · simpa [positiveLift,he] using congrArg CPFVtx.pt (h.2 he)
  | SR =>
    have ha := ((F47.OptApi.mem_verts_iff Q.cs Q.chi v).mp hv).1
    have h := F47.OptApi.rx_lift Q.cs Q.chi (F44.levels_L1 Q) v hv
    have h' := F47.OptApi.sx_lift Q.cs Q.chi (Rx Q.chi v) (F47.OptApi.rx_mem_verts Q.cs Q.chi hv)
    have hh : (Rx Q.chi v).root ∈ lev Q.chi 0 ↔ v.root ∈ lev Q.chi Q.chi.order := rotated_zero Q _ ha
    change (Sx Q.chi (Rx Q.chi v)).pt = _
    by_cases hlast : v.root ∈ lev Q.chi (Q.chi.order + 1)
    · obtain ⟨_,_,hu⟩ := (F44.levels_L1 Q).2.1 v.root ha
      have hn : v.root ∉ lev Q.chi Q.chi.order := by
        intro he
        have e := (hu _ ⟨by omega,he⟩).trans (hu _ ⟨le_rfl,hlast⟩).symm
        omega
      rw [h'.2 (fun e => hn (hh.mp e)), h.1 (Or.inr hlast)]
      simp [positiveLift, hlast]
    · by_cases htop : v.root ∈ lev Q.chi Q.chi.order
      · rw [h'.1 (hh.mpr htop), h.1 (Or.inl htop)]
        simp [positiveLift, hlast]
      · rw [h'.2 (fun e => htop (hh.mp e)), h.2 (fun e => e.elim htop hlast)]
        simp [positiveLift, hlast]

theorem positiveLift_iff (Q : CoxFactor) (F : Refl) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    positiveLift Q F a ↔ ∃ i, InJ Q F i ∧ a = -simpleRoot i := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  cases F with
  | S =>
    change a ∈ (Rphi Q.chi)^[0] '' {x | ∃ i, Q.chi.colour i = false ∧ x = -simpleRoot i} ↔ _
    simp [InJ, Function.iterate_zero]
  | SR =>
    let R := Rphi Q.chi
    let h := Q.chi.order
    have H := F44.levels_L1 Q
    have hr : R '' lev Q.chi (h+1) = lev Q.chi 1 := by
      rw [H.2.2 (h+1) le_rfl, show h+1+2 = 1+(h+2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hi {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) (he : R x = R y) : x = y := by
      have hper := (F47.rot_order_gamma Q.cs Q.chi H).1
      rw [← hper x hx, ← hper y hy]
      exact congrArg (R^[h+1]) he
    have hs (i : Q.B) (hc : Q.chi.colour i = true) : R (-simpleRoot i) = simpleRoot i := by
      change Rphi Q.chi (-simpleRoot i) = _
      unfold Rphi
      split
      · exact neg_neg _
      · rw [if_pos ⟨i,hc,rfl⟩, neg_neg]
    have hb (i : Q.B) : -simpleRoot i ∈ aPos Q.cs := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hl (x) : x ∈ lev Q.chi 1 ↔ ∃ i, Q.chi.colour i = true ∧ x = simpleRoot i := by
      change x ∈ (Rphi Q.chi)^[0] '' {y | ∃ i, Q.chi.colour i = true ∧ y = simpleRoot i} ↔ _
      simp
    change a ∈ lev Q.chi (h+1) ↔ _
    constructor
    · intro hx
      obtain ⟨i,hc,he⟩ := (hl _).mp (hr ▸ Set.mem_image_of_mem R hx)
      exact ⟨i,hc,hi ha (hb _) (he.trans (hs _ hc).symm)⟩
    · rintro ⟨i,hc,rfl⟩
      have hm : R (-simpleRoot i) ∈ R '' lev Q.chi (h+1) := by rw [hr, hs _ hc]; exact (hl _).mpr ⟨i,hc,rfl⟩
      obtain ⟨x,hx,he⟩ := hm
      exact hi (H.1 _ le_rfl hx) ha he ▸ hx

noncomputable def reflLabel (Q : CoxFactor) : Refl → (Q.B →₀ ℝ) → (Q.B →₀ ℝ)
  | .S => Sphi Q.chi
  | .SR => Sphi Q.chi ∘ Rphi Q.chi

theorem reflLabel_negative (Q : CoxFactor) (F : Refl) (i : Q.B) (hc : InJ Q F i) :
    reflLabel Q F (-simpleRoot i) = -simpleRoot i := by
  cases F with
  | S => exact if_pos ⟨i,hc,rfl⟩
  | SR =>
    have hR : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
      unfold Rphi
      split
      · exact neg_neg _
      · rw [if_pos ⟨i,hc,rfl⟩, neg_neg]
    change Sphi Q.chi (Rphi Q.chi (-simpleRoot i)) = _
    rw [hR]
    unfold Sphi
    split
    · rename_i he
      obtain ⟨j,_,he⟩ := he
      have h := congrArg (fun x : Q.B →₀ ℝ => x i) he
      by_cases hj : j = i <;> norm_num [simpleRoot,hj] at h
    · rw [if_pos ⟨i,hc,Or.inl rfl⟩]

open Classical in
def retainedLabel (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (s : ℝ) (a : Q.B →₀ ℝ) : Prop :=
  if s = 1 then (∃ i, InJ Q F i ∧ a = -simpleRoot i) ∧ dlin Q δ a = a
  else ¬positiveLift Q F (dlin Q δ a) ∧ reflLabel Q F (dlin Q δ a) = a

theorem fixed_iff_retained (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1)
    (ht : FixTriv Q u δ (-s)) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u δ v = v ↔
      pLin Q u δ v.pt = s • v.pt ∧ retainedLabel Q F δ s v.root := by
  classical
  let y := act Q.cs u (dact δ v)
  let t := pieceT Q (some F) u δ v
  have hy : y ∈ verts (cpf Q.cs Q.chi) := act_mem Q u _ ((F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1.1.1 hv)
  have hp := fx_point Q F y hy
  change t.pt = (if positiveLift Q F (dlin Q δ v.root) then pLin Q u δ v.pt else -(pLin Q u δ v.pt)) at hp
  have hr : t.root = reflLabel Q F (dlin Q δ v.root) := by cases F <;> rfl
  have hap : dlin Q δ v.root ∈ aPos Q.cs := ((F47.OptApi.mem_verts_iff Q.cs Q.chi y).mp hy).1
  have hn : -v.pt ≠ v.pt := by
    intro he
    apply point_ne_zero Q v hv
    ext i
    have h := congrArg (fun x : Q.B →₀ ℝ => x i) he
    change -v.pt i = v.pt i at h
    change v.pt i = 0
    linarith
  have hpositive (hl : positiveLift Q F (dlin Q δ v.root)) :
      reflLabel Q F (dlin Q δ v.root) = dlin Q δ v.root := by
    obtain ⟨i,hi,he⟩ := (positiveLift_iff Q F _ hap).mp hl
    rw [he,reflLabel_negative Q F i hi]
  have hcases : s = 1 ∨ s = -1 := by
    have e : (s-1)*(s+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp e with h | h
    · left; linarith
    · right; linarith
  change t = v ↔ _
  constructor
  · intro h
    have e := piece_square Q F u δ hδ hd v hv
    change pieceT Q (some F) u δ t = _ at e
    rw [h] at e
    change t = _ at e
    rw [h] at e
    have heig := squareFixed hs ht (congrArg CPFVtx.pt e).symm
    refine ⟨heig, ?_⟩
    rw [h] at hr hp
    rcases hcases with rfl | rfl
    · simp only [retainedLabel,if_pos rfl]
      have hl : positiveLift Q F (dlin Q δ v.root) := by
        by_contra nh
        rw [if_neg nh,heig,one_smul] at hp
        exact hn hp.symm
      have he := hr.trans (hpositive hl)
      exact ⟨he.symm ▸ (positiveLift_iff Q F _ hap).mp hl,he.symm⟩
    · simp only [retainedLabel,show (-1:ℝ) ≠ 1 by norm_num, if_false]
      refine ⟨fun hl => hn ?_,hr.symm⟩
      rw [if_pos hl,heig,neg_one_smul] at hp
      exact hp.symm
  · rintro ⟨heig,hl⟩
    apply (show ∀ y z : CPFVtx Q.B, y.root = z.root → y.pt = z.pt → y = z from by
      rintro ⟨a,p⟩ ⟨b,q⟩ h k
      cases h; cases k; rfl)
    · rcases hcases with rfl | rfl
      · obtain ⟨⟨i,hi,he⟩,hd'⟩ := (show (∃ i, InJ Q F i ∧ v.root = -simpleRoot i) ∧ dlin Q δ v.root = v.root from by simpa [retainedLabel] using hl)
        rw [hr,hd',he,reflLabel_negative Q F i hi]
      · change retainedLabel Q F δ (-1) v.root at hl
        rw [retainedLabel,if_neg (by norm_num : (-1:ℝ) ≠ 1)] at hl
        exact hr.trans hl.2
    · rcases hcases with rfl | rfl
      · obtain ⟨hJ,hd'⟩ := (show (∃ i, InJ Q F i ∧ v.root = -simpleRoot i) ∧ dlin Q δ v.root = v.root from by simpa [retainedLabel] using hl)
        have hg := (positiveLift_iff Q F _ hap).mpr (hd'.symm ▸ hJ)
        rw [hp,if_pos hg,heig,one_smul]
      · rw [retainedLabel,if_neg (by norm_num : (-1:ℝ) ≠ 1)] at hl
        have hneg := hl.1
        rw [hp,if_neg hneg,heig,neg_one_smul,neg_neg]

open Classical in
noncomputable def restrictedFaces (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (s : ℝ) :=
  (cpf Q.cs Q.chi).filter fun f => ∀ v ∈ f, pLin Q u δ v.pt = s • v.pt ∧ retainedLabel Q F δ s v.root

theorem restricted_faces_iff (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ * δ = 1) (s : ℝ) (hs : s * s = 1) (ht : FixTriv Q u δ (-s)) :
    GoodG (piece Q (some F) u δ) ↔ LowerVanishing (restrictedFaces Q F u δ s) := by
  classical
  rw [restricted_iff Q F u δ hδ hd s hs ht]
  apply Iff.of_eq
  apply congrArg LowerVanishing
  unfold fixedFaces restrictedFaces
  apply Finset.filter_congr
  intro f hf
  refine forall₂_congr fun v hv => fixed_iff_retained Q F u δ hδ hd s hs ht v ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hf,hv⟩,
    (cpf_isComplex Q.cs Q.chi).2 _ hf _ (Finset.singleton_subset_iff.mpr hv)⟩

theorem lower_dim_zero {V : Type} [LinearOrder V] (K : Finset (Finset V)) (hK : IsComplex K)
    (hd : dim K ≤ 0) : LowerVanishing K := by
  classical
  intro n hn
  by_cases hlow : n < -1
  · have : IsEmpty (faces K n) := ⟨fun ⟨f,hf⟩ => by
      have hh := (Finset.mem_filter.mp hf).2
      omega⟩
    infer_instance
  have en : n = -1 := by omega
  subst n
  have hv : ∃ v : V, {v} ∈ K := by
    by_contra! hh
    have hsup : K.sup Finset.card ≤ 0 := Finset.sup_le fun f hf => by
      by_contra! hpos
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
      exact hh v (hK.2 _ hf _ (Finset.singleton_subset_iff.mpr hv))
    unfold dim at hn
    omega
  obtain ⟨v,hv⟩ := hv
  let A : ↥(faces K 0) := ⟨{v},Finset.mem_filter.mpr ⟨hv,by simp⟩⟩
  let E : ↥(faces K (-1)) := ⟨∅,Finset.mem_filter.mpr ⟨hK.1,by simp⟩⟩
  have he (e : ↥(faces K (-1))) : e = E := by
    apply Subtype.ext
    have hh := (Finset.mem_filter.mp e.2).2
    exact Finset.card_eq_zero.mp (by omega)
  have hr : Function.Surjective (bd K 0 (-1)) := by
    intro y
    refine ⟨Pi.single A (y E), ?_⟩
    funext e
    rw [he e]
    simp [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      bdMatrix, A, E, F1.sign, Finset.filter_singleton]
  have htop : LinearMap.range (bd K ((-1:ℤ)+1) (-1)) = ⊤ :=
    LinearMap.range_eq_top.mpr (by simpa using hr)
  change Subsingleton (_ ⧸ (LinearMap.range (bd K ((-1:ℤ)+1) (-1))).comap _)
  rw [htop, Submodule.comap_top]
  infer_instance

open Classical in
noncomputable def survivingLevel (Q : CoxFactor) (F : Refl) (s : ℝ) : ℕ :=
  match F with
  | .S => if s = 1 then 0 else (Q.chi.order+2)/2
  | .SR => if s = 1 then Q.chi.order+1 else Q.chi.order/2

theorem retained_level (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ)
    (s : ℝ) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hret : retainedLabel Q F δ s a) :
    a ∈ lev Q.chi (survivingLevel Q F s) ∧ (s ≠ 1 → Even Q.chi.order) := by
  classical
  by_cases hs : s = 1
  · have hp : positiveLift Q F a := (positiveLift_iff Q F a ha).mpr (by simpa [retainedLabel,hs] using
        (show (∃ i, InJ Q F i ∧ a = -simpleRoot i) ∧ dlin Q δ a = a from by simpa [retainedLabel,hs] using hret).1)
    refine ⟨?_,fun hn => (hn hs).elim⟩
    cases F <;> simpa [survivingLevel,hs,positiveLift] using hp
  have hneg : ¬positiveLift Q F (dlin Q δ a) ∧ reflLabel Q F (dlin Q δ a) = a := by
    simpa [retainedLabel,hs] using hret
  let h := Q.chi.order
  have H := F44.levels_L1 Q
  obtain ⟨l,⟨hl,hal⟩,hu⟩ := H.2.1 a ha
  have hdl : dlin Q δ a ∈ lev Q.chi l :=
    (F47.diag_gamma Q.cs Q.chi δ hδ.1 hδ.2).1 l ▸ Set.mem_image_of_mem _ hal
  have hle : l ≤ h+1 := hl
  have hS (j) (hj : j ≤ h+1) (x) (hx : x ∈ lev Q.chi j) :
      Sphi Q.chi x ∈ lev Q.chi ((h+2-j)%(h+2)) :=
    (F47.blocks_lev Q.cs Q.chi H).2.2 j hj ▸ Set.mem_image_of_mem _ hx
  have hmod (n : ℕ) : n%(h+2) ≤ h+1 := by have := Nat.mod_lt n (by omega : 0<h+2); omega
  cases F with
  | S =>
    have hn : l ≠ 0 := fun he => hneg.1 (by change _ ∈ lev Q.chi 0; rwa [← he])
    have hsm := hS _ hl _ hdl
    rw [Nat.mod_eq_of_lt (by omega)] at hsm
    have he : Sphi Q.chi (dlin Q δ a) = a := hneg.2
    have el := hu _ ⟨by omega, he ▸ hsm⟩
    change h+2-l = l at el
    refine ⟨?_,fun _ => ⟨l-1,by dsimp [h] at el; omega⟩⟩
    change a ∈ lev Q.chi (if s = 1 then 0 else (h+2)/2)
    rwa [if_neg hs, show (h+2)/2 = l by omega]
  | SR =>
    have hn : l ≠ h+1 := fun he => hneg.1 (by change _ ∈ lev Q.chi (h+1); rwa [← he])
    have hr : Rphi Q.chi (dlin Q δ a) ∈ lev Q.chi ((l+2)%(h+2)) := H.2.2 l hl ▸ Set.mem_image_of_mem _ hdl
    have hsm := hS _ (hmod (l+2)) _ hr
    have em : (h+2-((l+2)%(h+2)))%(h+2) = h-l := by
      by_cases hlh : l = h
      · simp [hlh]
      · rw [Nat.mod_eq_of_lt (show l+2<h+2 by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [em] at hsm
    have he : Sphi Q.chi (Rphi Q.chi (dlin Q δ a)) = a := hneg.2
    have el := hu _ ⟨by omega, he ▸ hsm⟩
    change h-l = l at el
    refine ⟨?_,fun _ => ⟨l,by dsimp [h] at el hle hn; omega⟩⟩
    change a ∈ lev Q.chi (if s = 1 then h+1 else h/2)
    rwa [if_neg hs,show h/2 = l by omega]

theorem restricted_odd (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (s : ℝ) (hs : s ≠ 1) (ho : ¬ Even Q.chi.order) :
    LowerVanishing (restrictedFaces Q F u δ s) := by
  classical
  have hem : restrictedFaces Q F u δ s = {∅} := by
    ext f
    constructor
    · intro hf
      obtain ⟨hcpf,hall⟩ := Finset.mem_filter.mp hf
      apply Finset.mem_singleton.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hver : v ∈ verts (cpf Q.cs Q.chi) := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,hcpf,hv⟩,
        (cpf_isComplex Q.cs Q.chi).2 _ hcpf _ (Finset.singleton_subset_iff.mpr hv)⟩
      have ha := ((F47.OptApi.mem_verts_iff Q.cs Q.chi v).mp hver).1
      exact ho ((retained_level Q F δ hδ s ha (hall v hv).2).2 hs)
    · intro hf
      rw [Finset.mem_singleton.mp hf]
      exact Finset.mem_filter.mpr ⟨(cpf_isComplex _ _).1,by simp⟩
  rw [hem]
  apply lower_dim_zero
  · simp [IsComplex]
  · simp [dim]

theorem level_face (Q : CoxFactor) (l : ℕ) (hl : l ≤ Q.chi.order+1)
    (f : Finset (Q.B →₀ ℝ)) (hf : ∀ a ∈ f, a ∈ lev Q.chi l) : f ∈ gammaC Q.chi := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  let R := Rphi Q.chi
  let N := Q.chi.order+2
  let m := l/2 + if l%2=0 then 0 else 1
  have hm : m ≤ N := by dsimp [m,N]; split <;> omega
  have hrepr (a) (ha : a ∈ f) : ∃ i : Q.B, R^[m] (-simpleRoot i) = a := by
    have h := hf a ha
    unfold lev at h
    split at h
    · rename_i hh
      obtain ⟨_,⟨i,_,rfl⟩,he⟩ := h
      exact ⟨i,by simpa [m,hh,R] using he⟩
    · rename_i hh
      obtain ⟨_,⟨i,hc,rfl⟩,he⟩ := h
      have hr : R (-simpleRoot i) = simpleRoot i := by
        unfold R Rphi
        split
        · exact neg_neg _
        · rw [if_pos ⟨i,hc,rfl⟩,neg_neg]
      exact ⟨i, by simpa [m,hh,Function.iterate_succ_apply,hr,R] using he⟩
  have hback (i : Q.B) : R^[N-m] (R^[m] (-simpleRoot i)) = -simpleRoot i := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hm]
    exact (F47.rot_order_gamma Q.cs Q.chi (F44.levels_L1 Q)).1 _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun a ha => (F44.levels_L1 Q).1 l hl (hf a ha)),?_⟩
  intro a ha b hb hne
  obtain ⟨i,rfl⟩ := hrepr a ha
  obtain ⟨j,rfl⟩ := hrepr b hb
  have hij : j ≠ i := by rintro rfl; exact hne rfl
  exact ⟨N-m,i,hback i,by change (R^[N-m] (R^[m] (-simpleRoot j))) i = 0; rw [hback]; simp [simpleRoot,hij]⟩

noncomputable def sheetVertex (Q : CoxFactor) (w : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, grp Q w (xv Q.chi a)⟩

theorem restricted_complex (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (s : ℝ) :
    IsComplex (restrictedFaces Q F u δ s) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨(cpf_isComplex _ _).1,by simp⟩,?_⟩
  intro f hf t ht
  have hh := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨(cpf_isComplex _ _).2 _ hh.1 _ ht,fun v hv => hh.2 _ (ht hv)⟩

theorem level_chamber (Q : CoxFactor) (l : ℕ) (hl : l ≤ Q.chi.order+1) :
    ∃ (e : Bool) (g : Q.G), Commute g (Q.chi.prod true * Q.chi.prod false) ∧
      ∀ a, a ∈ lev Q.chi l ↔ ∃ i, Q.chi.colour i = e ∧
        a = grp Q g (if e then simpleRoot i else -simpleRoot i) := by
  let c := Q.chi.prod true * Q.chi.prod false
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hbase : l ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbase with rfl | rfl
      · refine ⟨false,1,Commute.one_left _,?_⟩
        intro a
        change a ∈ (Rphi Q.chi)^[0] '' {x | ∃ i, Q.chi.colour i = false ∧ x = -simpleRoot i} ↔ _
        simp [grp]
      · refine ⟨true,1,Commute.one_left _,?_⟩
        intro a
        change a ∈ (Rphi Q.chi)^[0] '' {x | ∃ i, Q.chi.colour i = true ∧ x = simpleRoot i} ↔ _
        simp [grp]
    · let m := l-2
      have hm : m ≤ Q.chi.order := by dsimp [m]; omega
      obtain ⟨e,g,hg,hin⟩ := ih m (by dsimp [m]; omega) (by omega)
      obtain ⟨hb,hw,_⟩ := F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)
      have hmid : 1 ≤ Q.chi.order - m := by dsimp [m]; omega
      have hfinal : Q.chi.order + 2 - (Q.chi.order-m) = l := by dsimp [m]; omega
      have hstep : grp Q c '' lev Q.chi m = lev Q.chi l := by
        rw [← hfinal,← hb _ hmid (by omega),← hw _ hm,Set.image_image]
        simp only [c,grp,map_mul,Module.End.mul_apply,Function.comp_def]
      refine ⟨e,c*g,(Commute.refl c).mul_left hg, fun a => ?_⟩
      rw [← hstep]
      constructor
      · rintro ⟨b,hb,rfl⟩
        obtain ⟨i,hi,rfl⟩ := (hin b).mp hb
        exact ⟨i,hi,(DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) c g) _).symm⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨_,(hin _).mpr ⟨i,hi,rfl⟩,(DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) c g) _).symm⟩

theorem chamber_xv (Q : CoxFactor) {g : Q.G} (hg : Commute g (Q.chi.prod true * Q.chi.prod false))
    (a : Q.B →₀ ℝ) : xv Q.chi (grp Q g a) = grp Q g (xv Q.chi a) := by
  let c := Q.chi.prod true * Q.chi.prod false
  have hcomm (z) : grp Q g (grp Q c z) = grp Q c (grp Q g z) := by
    change (grp Q g * grp Q c) z = (grp Q c * grp Q g) z
    rw [show grp Q g * grp Q c = grp Q (g*c) from (map_mul _ _ _).symm,
      show grp Q c * grp Q g = grp Q (c*g) from (map_mul _ _ _).symm, hg.eq]
  apply (F20.Glue.xv_eq_iff Q.cs ⟨Q.chi.colour,Q.chi.comm⟩ _ _).mpr
  change grp Q g (xv Q.chi a) - grp Q c (grp Q g (xv Q.chi a)) = grp Q g a
  rw [← hcomm,← map_sub]
  exact congrArg (grp Q g) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)

/-- The point vectors of a CPF face are linearly independent.  A reflection
in the stabilizer of each deleted ray detects its coefficient. -/
theorem independent_points (Q : CoxFactor) (f : Finset (CPFVtx Q.B)) (hf : f ∈ cpf Q.cs Q.chi) :
    LinearIndependent ℝ (fun z : ↥f => z.1.pt) := by
  classical
  obtain ⟨⟨g,w⟩,hg,rfl⟩ := Finset.mem_image.mp hf
  let vert := sheetVertex Q w
  change LinearIndependent ℝ (fun z : ↥(g.image vert) => z.1.pt)
  obtain ⟨_,C,hC,hgC,hcard⟩ := F60.gamma_pure Q.cs Q.chi g (Finset.mem_product.mp hg).1
  have hst := F60.cluster_stab Q.cs Q.chi C hC hcard
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum z
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp z.2
  obtain ⟨t,ht,hfix⟩ := hst.2 a (hgC ha)
  have ht1 : t ≠ 1 := by
    obtain ⟨u,i,rfl⟩ := ht
    intro h
    have heq : Q.cs.simple i = 1 := by
      calc Q.cs.simple i = u⁻¹ * (u * Q.cs.simple i * u⁻¹) * u := by group
           _ = 1 := by rw [h]; group
    have hh := congrArg Q.cs.length heq
    simp at hh
  let A := (grp Q t - LinearMap.id).comp (grp Q w⁻¹)
  have hcoord (b : Q.B →₀ ℝ) : A (vert b).pt = grp Q t (xv Q.chi b) - xv Q.chi b := by
    change grp Q t (grp Q w⁻¹ (grp Q w _)) - grp Q w⁻¹ (grp Q w _) = _
    rw [show grp Q w⁻¹ (grp Q w (xv Q.chi b)) = xv Q.chi b from Representation.inv_self_apply _ _ _]
  have hz : A z.1.pt ≠ 0 := by
    rw [← he,hcoord]
    intro hh
    apply ht1
    apply hst.1 t
    intro b hb
    by_cases e : b = a
    · subst b; exact sub_eq_zero.mp hh
    · apply (hfix t).mpr (Or.inr rfl) b
      simpa only [Finset.mem_erase] using And.intro e hb
  have h := congrArg A hsum
  rw [map_sum,map_zero,Finset.sum_eq_single z] at h
  · simpa [hz] using h
  · intro k _ hk
    obtain ⟨b,hb,he'⟩ := Finset.mem_image.mp k.2
    have hba : b ≠ a := by rintro rfl; exact hk (Subtype.ext (he'.symm.trans he))
    have hb' : grp Q t (xv Q.chi b) = xv Q.chi b := (hfix t).mpr (Or.inr rfl) b (by
      simpa only [Finset.mem_erase] using And.intro hba (hgC hb))
    rw [map_smul,← he',hcoord,hb',sub_self,smul_zero]
  · simp

theorem restricted_vanishing_rank_one (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (s : ℝ)
    (hE : Module.finrank ℝ (LinearMap.ker (pLin Q u δ - s • LinearMap.id)) ≤ 1) :
    LowerVanishing (restrictedFaces Q F u δ s) := by
  classical
  let E := LinearMap.ker (pLin Q u δ - s • LinearMap.id)
  apply lower_dim_zero _ (restricted_complex Q F u δ s)
  have hsup : (restrictedFaces Q F u δ s).sup Finset.card ≤ 1 := Finset.sup_le fun f hf => by
    obtain ⟨hcpf,hret⟩ := Finset.mem_filter.mp hf
    let incl (z : ↥f) : E := ⟨z.1.pt,sub_eq_zero.mpr (hret _ z.2).1⟩
    have hli : LinearIndependent ℝ incl := by
      apply LinearIndependent.of_comp E.subtype
      exact independent_points Q f hcpf
    have hk := hli.fintype_card_le_finrank
    simpa [E] using hk.trans hE
  unfold dim
  omega

theorem block_coord (Q : CoxFactor) (e : Bool) (v : Q.B →₀ ℝ) (i : Q.B) :
    (grp Q (Q.chi.prod e) v) i =
      if Q.chi.colour i = e then v i - 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v else v i := by
  classical
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hv := congrArg (fun z : Q.B →₀ ℝ => z i) (F20.Glue.prod_apply Q.cs χ e v)
  change grp Q (Q.chi.prod e) v i =
    (v - ∑ j ∈ Finset.univ.filter (fun j => Q.chi.colour j = e),
      (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) v) • simpleRoot j) i at hv
  rw [hv, Finsupp.sub_apply]
  change v i - (Finsupp.applyAddHom i) _ = _
  rw [map_sum]
  by_cases hi : Q.chi.colour i = e <;>
    simp [hi, simpleRoot, Finsupp.single_apply]

theorem lam_coord (Q : CoxFactor) (a : Q.B →₀ ℝ) (i : Q.B) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (simpleRoot i) =
      if Q.chi.colour i = true then a i else -a i := by
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hw : Q.chi.prod false * Q.chi.prod false = 1 := F20.Glue.prod_mul_self Q.cs χ false
  let y := HXRF.lam Q a
  have h1 : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.CoxeterSystem.geometricRepresentation Q.cs _ _) = _
    rw [← Module.End.mul_apply, ← map_mul, cw, hw, map_one, Module.End.one_apply]
  have h2 := (F16.one_sub_cox_bijective Q.cs Q.chi).2 a
  rw [map_mul, Module.End.mul_apply] at h2
  change xv Q.chi a - grp Q (Q.chi.prod true) y = a at h2
  rw [← h1] at h2
  have h := congrArg (fun z : Q.B →₀ ℝ => z i) h2
  change grp Q (Q.chi.prod false) y i - grp Q (Q.chi.prod true) y i = a i at h
  rw [block_coord, block_coord] at h
  have hc : F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (simpleRoot i) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y := F20.Glue.geometricForm_comm _ _
  rw [hc]
  cases he : Q.chi.colour i <;> simp [he] at h ⊢ <;> linarith

theorem all_parabolic (Q : CoxFactor) (w : Q.G) : w ∈ parabolic Q.cs Set.univ := by
  obtain ⟨l,rfl⟩ := Q.cs.wordProd_surjective w
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons j l ih =>
    rw [CoxeterSystem.wordProd_cons]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨j,Set.mem_univ _,rfl⟩) ih

theorem base_pair (Q : CoxFactor) (e : Bool) {i : Q.B} (hi : Q.chi.colour i = e) (k : Q.B) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (if e then simpleRoot i else -simpleRoot i))
      (simpleRoot k) = if i = k then 1 else 0 := by
  rw [lam_coord]
  by_cases he : i = k
  · subst k; cases e <;> simp [hi,simpleRoot]
  · cases e <;> simp [simpleRoot,he]

theorem base_orbit_injective (Q : CoxFactor) (e : Bool) {i j : Q.B} (hi : Q.chi.colour i = e)
    (hj : Q.chi.colour j = e) (w w' : Q.G)
    (hpt : grp Q w (xv Q.chi (if e then simpleRoot i else -simpleRoot i)) =
      grp Q w' (xv Q.chi (if e then simpleRoot j else -simpleRoot j))) : i = j := by
  let a (k : Q.B) := if e then simpleRoot k else -simpleRoot k
  let v := cw Q * w'⁻¹ * w * (cw Q)⁻¹
  have he : grp Q v (HXRF.lam Q (a i)) = HXRF.lam Q (a j) := by
    change grp Q (cw Q * w'⁻¹ * w * (cw Q)⁻¹) (grp Q (cw Q) _) = grp Q (cw Q) _
    simp only [grp,map_mul,Module.End.mul_apply,Representation.inv_self_apply]
    change grp Q (cw Q) (grp Q w'⁻¹ (grp Q w _)) = grp Q (cw Q) _
    rw [hpt,show grp Q w'⁻¹ (grp Q w' (xv Q.chi (a j))) = xv Q.chi (a j) from Representation.inv_self_apply _ _ _]
  have dom (k) (hk : Q.chi.colour k = e) : HXRF.lam Q (a k) ∈ F25.closedChamberOn Q.M Set.univ := by
    apply (F25.Glue.mem_closedChamberOn_iff _ _).2
    intro t _
    change 0 ≤ F20.CoxeterMatrix.geometricForm Q.M (simpleRoot t) (HXRF.lam Q (a k))
    rw [F20.Glue.geometricForm_comm]
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (a k)) (simpleRoot t)
    have eq := base_pair Q e hk t
    change 2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (a k)) _ = _ at eq
    split at eq <;> linarith
  have h := F25.PFD.pfd_unique Q.cs (w := v) (dom i hi) (all_parabolic Q v) (by change grp Q v _ ∈ _; rw [he]; exact dom j hj)
  change grp Q v _ = _ at h
  rw [he] at h
  by_contra hne
  have h₁ := base_pair Q e hi i
  have h₂ := base_pair Q e hj i
  change HXRF.lam Q (if e then simpleRoot j else -simpleRoot j) =
    HXRF.lam Q (if e then simpleRoot i else -simpleRoot i) at h
  rw [h] at h₂
  simp [Ne.symm hne] at h₁ h₂
  linarith

theorem same_level_point (Q : CoxFactor) (l : ℕ) (hl : l ≤ Q.chi.order+1) (z z' : CPFVtx Q.B)
    (hz : z ∈ verts (cpf Q.cs Q.chi)) (hz' : z' ∈ verts (cpf Q.cs Q.chi))
    (hm : z.root ∈ lev Q.chi l) (hm' : z'.root ∈ lev Q.chi l) (he : z.pt = z'.pt) : z = z' := by
  obtain ⟨e,g,hg,hlev⟩ := level_chamber Q l hl
  obtain ⟨i,hi,hi'⟩ := (hlev _).mp hm
  obtain ⟨j,hj,hj'⟩ := (hlev _).mp hm'
  obtain ⟨_,w,hw⟩ := (F47.OptApi.mem_verts_iff Q.cs Q.chi z).mp hz
  obtain ⟨_,w',hw'⟩ := (F47.OptApi.mem_verts_iff Q.cs Q.chi z').mp hz'
  rw [hi',chamber_xv Q hg] at hw
  rw [hj',chamber_xv Q hg] at hw'
  have hij := base_orbit_injective Q e hi hj (w*g) (w'*g) (by
    simpa only [grp,map_mul,Module.End.mul_apply] using hw.symm.trans (he.trans hw'))
  have hr := hi'.trans (hij ▸ hj'.symm)
  cases z
  cases z'
  cases hr
  cases he
  rfl

theorem diagonal_level (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (l : ℕ)
    {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi l) : dlin Q δ a ∈ lev Q.chi l :=
  (F47.diag_gamma Q.cs Q.chi δ hδ.1 hδ.2).1 l ▸ Set.mem_image_of_mem _ ha

theorem reflect_level (Q : CoxFactor) (F : Refl) (s : ℝ) (hs : s = 1 ∨ Even Q.chi.order)
    {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi (survivingLevel Q F s)) :
    reflLabel Q F a ∈ lev Q.chi (survivingLevel Q F s) := by
  classical
  let h := Q.chi.order
  let N := h+2
  let l := survivingLevel Q F s
  have hl : l ≤ h+1 := by by_cases e : s = 1 <;> cases F <;> simp [l,h,survivingLevel,e] <;> omega
  have S (j) (hj : j ≤ h+1) (v) (hv : v ∈ lev Q.chi j) : Sphi Q.chi v ∈ lev Q.chi ((N-j)%N) :=
    (F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)).2.2 j hj ▸ Set.mem_image_of_mem _ hv
  have R (j) (hj : j ≤ h+1) (v) (hv : v ∈ lev Q.chi j) : Rphi Q.chi v ∈ lev Q.chi ((j+2)%N) :=
    (F44.levels_L1 Q).2.2 j hj ▸ Set.mem_image_of_mem _ hv
  cases F with
  | S =>
    have H := S l hl a ha
    change Sphi Q.chi a ∈ lev Q.chi l
    suffices e : (N-l)%N = l from e ▸ H
    by_cases he : s = 1
    · simp [l,survivingLevel,he]
    · obtain ⟨k,hk⟩ := hs.resolve_left he
      have hl' : l = (h+2)/2 := by simp [l,h,survivingLevel,he]
      change h = k+k at hk
      rw [Nat.mod_eq_of_lt (by dsimp [N]; omega)]
      dsimp [N]; omega
  | SR =>
    have hmod : (l+2)%N < N := Nat.mod_lt _ (by dsimp [N]; omega)
    have HL : (l+2)%N ≤ h+1 := by change (l+2)%N < h+2 at hmod; omega
    have H := S _ HL _ (R l hl a ha)
    change Sphi Q.chi (Rphi Q.chi a) ∈ lev Q.chi l
    suffices e : (N-((l+2)%N))%N = l from e ▸ H
    by_cases he : s = 1
    · have el : l = h+1 := by simp [l,h,survivingLevel,he]
      rw [el,show h+1+2=1+N by dsimp [N]; omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (show 1 < N by dsimp [N]; omega),
        Nat.mod_eq_of_lt (show N-1 < N by dsimp [N]; omega)]
      simp [N]
    · obtain ⟨k,hk⟩ := hs.resolve_left he
      have el : l = h/2 := by simp [l,h,survivingLevel,he]
      change h = k+k at hk
      by_cases hz : h = 0
      · simp [el,N,hz]
      · rw [Nat.mod_eq_of_lt (show l+2<N by dsimp [N]; omega),Nat.mod_eq_of_lt (by dsimp [N]; omega)]
        dsimp [N]; omega

theorem lift_sign_on_level (Q : CoxFactor) (F : Refl) (s : ℝ) {a : Q.B →₀ ℝ}
    (ha : a ∈ lev Q.chi (survivingLevel Q F s)) : positiveLift Q F a ↔ s = 1 := by
  classical
  have hl : survivingLevel Q F s ≤ Q.chi.order+1 := by by_cases e : s = 1 <;> cases F <;> simp [survivingLevel,e] <;> omega
  have H := F44.levels_L1 Q
  obtain ⟨j,_,hj⟩ := H.2.1 a (H.1 _ hl ha)
  have hu := hj _ ⟨hl,ha⟩
  by_cases he : s = 1
  · cases F <;> simpa [survivingLevel,positiveLift,he] using ha
  · simp only [he,iff_false]
    intro hp
    cases F with
    | S =>
      have eq := hu.trans (hj 0 ⟨by omega,hp⟩).symm
      simp [survivingLevel,he] at eq <;> omega
    | SR =>
      have eq := hu.trans (hj (Q.chi.order+1) ⟨by omega,hp⟩).symm
      simp [survivingLevel,he] at eq <;> omega

theorem level_eigen_fixed (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (s : ℝ) (hs : s*s=1) (hpar : s = 1 ∨ Even Q.chi.order)
    {z : CPFVtx Q.B} (hz : z ∈ verts (cpf Q.cs Q.chi)) (hl : z.root ∈ lev Q.chi (survivingLevel Q F s))
    (he : pLin Q u δ z.pt = s • z.pt) : pieceT Q (some F) u δ z = z := by
  classical
  let a := act Q.cs u (dact δ z)
  have ha : a ∈ verts (cpf Q.cs Q.chi) := act_mem Q u _ ((F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.1.1.1 hz)
  have hal : a.root ∈ lev Q.chi (survivingLevel Q F s) := diagonal_level Q δ hδ _ hl
  have hl' : (Fx Q.chi F a).root ∈ lev Q.chi (survivingLevel Q F s) := by
    have H := reflect_level Q F s hpar hal
    cases F <;> exact H
  have hle : survivingLevel Q F s ≤ Q.chi.order+1 := by by_cases e : s = 1 <;> cases F <;> simp [survivingLevel,e] <;> omega
  have hv := (F44.jvtgt Q F).1.1.1 ha
  apply same_level_point Q _ hle _ _ hv hz hl' hl
  rw [fx_point Q F a ha]
  have ha' : a.pt = s • z.pt := he
  rw [ha']
  by_cases e : s = 1
  · simp [e,(lift_sign_on_level Q F s hal).mpr e]
  · have en : s = -1 := by
      have e₁ : (s-1)*(s+1)=0 := by nlinarith
      rcases mul_eq_zero.mp e₁ with h | h
      · exact (e (by linarith)).elim
      · linarith
    rw [if_neg (fun h => e ((lift_sign_on_level Q F s hal).mp h)),en,neg_one_smul,neg_neg]

open Classical in
theorem restricted_eq_level (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ*δ=1) (s : ℝ) (hs : s*s=1) (ht : FixTriv Q u δ (-s))
    (hpar : s = 1 ∨ Even Q.chi.order) :
    restrictedFaces Q F u δ s = (cpf Q.cs Q.chi).filter (fun f => ∀ z ∈ f,
      z.root ∈ lev Q.chi (survivingLevel Q F s) ∧ pLin Q u δ z.pt = s • z.pt) := by
  classical
  apply Finset.filter_congr
  intro f hf
  refine forall₂_congr fun z hz => ?_
  have hv : z ∈ verts (cpf Q.cs Q.chi) := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,hf,hz⟩,
    (cpf_isComplex Q.cs Q.chi).2 _ hf _ (Finset.singleton_subset_iff.mpr hz)⟩
  have hap := ((F47.OptApi.mem_verts_iff Q.cs Q.chi z).mp hv).1
  exact ⟨fun h => ⟨(retained_level Q F δ hδ s hap h.2).1,h.1⟩,fun h =>
    (fixed_iff_retained Q F u δ hδ hd s hs ht z hv).mp (level_eigen_fixed Q F u δ hδ s hs hpar hv h.1 h.2)⟩

theorem longest_of_negative_simples (Q : CoxFactor) (w : Q.G)
    (h : ∀ i : Q.B, ∃ j, grp Q w (simpleRoot i) = -simpleRoot j) :
    w = longest Q.cs Set.univ := by
  apply F20.Glue.longest_unique
  intro i
  obtain ⟨j,hj⟩ := h i
  rcases Q.cs.length_mul_simple w i with hl | hl
  · exfalso
    have hh := F20.Glue.nonneg_of_length_lt Q.cs w i (by omega)
    change IsNonneg (grp Q w (simpleRoot i)) at hh
    rw [hj] at hh
    have hn := hh j
    norm_num [simpleRoot] at hn
  · omega

theorem no_endSwap_scalar (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hd : δ * δ = 1) (hswap : IsEndSwap Q δ) (s : ℝ) (hs : s*s=1)
    (he : ∀ x, pLin Q u δ x = s • x) : False := by
  have hdd (i : Q.B) : δ (δ i) = i := congrArg (fun f : Equiv.Perm Q.B => f i) hd
  have hdlin (i : Q.B) : dlin Q δ (simpleRoot i) = simpleRoot (δ i) :=
    Finsupp.mapDomain_single
  have hsim (i : Q.B) : grp Q u (simpleRoot i) = s • simpleRoot (δ i) := by
    have hh := he (simpleRoot (δ i))
    change grp Q u (dlin Q δ _) = _ at hh
    rwa [hdlin,hdd] at hh
  have inj {i j : Q.B} (h : simpleRoot i = simpleRoot j) : i = j := by
    by_contra hne
    have hval := congrArg (fun y : Q.B →₀ ℝ => y i) h
    simp [simpleRoot,Finsupp.single_apply,Ne.symm hne] at hval
  have hz : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · have h₁ : s = 1 := by linarith
    let w₀ := longest Q.cs Set.univ
    have hw₀ : w₀ * u = w₀ := longest_of_negative_simples Q _ (fun i => by
      refine ⟨opp Q.cs Set.univ (δ i), ?_⟩
      change (F16.CoxeterSystem.geometricRepresentation Q.cs (w₀*u)) (simpleRoot i) = _
      rw [map_mul,Module.End.mul_apply]
      change grp Q w₀ (grp Q u (simpleRoot i)) = _
      rw [hsim,h₁,one_smul]
      exact F20.Glue.longest_simpleRoot Q.cs _)
    have hu : u = 1 := mul_left_cancel (hw₀.trans (mul_one w₀).symm)
    apply hswap.1
    ext i
    have hh := hsim i
    simpa [grp,hu,h₁] using (show δ i = i from inj (by simpa [grp,hu,h₁] using hh.symm))
  · have h₁ : s = -1 := by linarith
    have hu : u = longest Q.cs Set.univ := longest_of_negative_simples Q _ (fun i =>
      ⟨δ i,by simpa [h₁] using hsim i⟩)
    apply hswap.2
    intro i
    have hh := hsim i
    rw [hu,h₁,neg_one_smul] at hh
    have hlong := F20.Glue.longest_simpleRoot Q.cs i
    exact inj (neg_inj.mp (hh.symm.trans hlong))

theorem induced_partition {V ι : Type} [LinearOrder V] [DecidableEq ι]
    {X : Finset (Finset V)} {I : Finset ι} {C R : ι → Finset V} {rk : ι → ℕ}
    (S : F2.ShellingPartition X I C R rk) (A : Finset V) :
    F2.ShellingPartition (induced X A) (I.filter fun i => R i ⊆ A)
      (fun i => C i ∩ A) R rk := by
  constructor
  · intro i hi
    exact Finset.subset_inter (S.sub _ (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2
  · intro i hi G hR hC
    exact Finset.mem_filter.mpr ⟨S.mem _ (Finset.mem_filter.mp hi).1 _ hR (hC.trans Finset.inter_subset_left),
      hC.trans Finset.inter_subset_right⟩
  · intro G hG
    obtain ⟨hG,hA⟩ := Finset.mem_filter.mp hG
    obtain ⟨i,hi,hR,hC⟩ := S.cover G hG
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hR.trans hA⟩,hR,Finset.subset_inter hC hA⟩
  · intro i hi j hj G hiR hiC hjR hjC
    exact S.unique _ (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hj).1 _
      hiR (hiC.trans Finset.inter_subset_left) hjR (hjC.trans Finset.inter_subset_left)
  · intro i hi j hj G hiR hiC z hz hjR hjC
    exact S.drop _ (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hj).1 _
      hiR (hiC.trans Finset.inter_subset_left) z hz hjR (hjC.trans Finset.inter_subset_left)

theorem lower_of_critical_intersections {V ι : Type} [LinearOrder V] [Fintype V] [DecidableEq ι]
    {X : Finset (Finset V)} {I : Finset ι} {C R : ι → Finset V} {rk : ι → ℕ}
    (hX : IsComplex X) (S : F2.ShellingPartition X I C R rk) (A : Finset V)
    (hcard : ∀ i ∈ I, R i = C i ∩ A → ((R i).card : ℤ) = dim (induced X A) + 1) :
    LowerVanishing (induced X A) := by
  classical
  have hc : IsComplex (induced X A) := by
    refine ⟨Finset.mem_filter.mpr ⟨hX.1,Finset.empty_subset _⟩,?_⟩
    intro x hx y hy
    obtain ⟨hx,hA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hX.2 _ hx _ hy,hy.trans hA⟩
  obtain ⟨M,hm,ha,hcrit⟩ := F2.MorseComb.shellMatchProp ι _ _ _ _ _ hc (induced_partition S A)
  apply fun i hi => (F2.morse_homology _ hc M hm ha _ ?_).1 i (ne_of_lt hi)
  intro f hf
  rw [hcrit] at hf
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact he ▸ hcard i (Finset.mem_filter.mp hi).1 he

noncomputable def baseLabel (Q : CoxFactor) (i : Q.B) : Q.B →₀ ℝ :=
  if Q.chi.colour i then simpleRoot i else -simpleRoot i

noncomputable def weight (Q : CoxFactor) (i : Q.B) := HXRF.lam Q (baseLabel Q i)

theorem weight_pair (Q : CoxFactor) (i j : Q.B) :
    2 * F25.CoxeterMatrix.geometricForm Q.M (F25.simpleRoot j) (weight Q i) = if i = j then 1 else 0 := by
  change 2 * F20.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (weight Q i) = _
  rw [F20.Glue.geometricForm_comm]
  exact base_pair Q _ rfl j

theorem weight_stab (Q : CoxFactor) (i : Q.B) (w : Q.G) :
    grp Q w (weight Q i) = weight Q i ↔ w ∈ F2.maxParabolic Q.cs i := by
  have hd : weight Q i ∈ F25.closedChamberOn Q.M Set.univ := by
    apply (F25.Glue.mem_closedChamberOn_iff _ _).2
    intro t _
    have h := weight_pair Q i t
    split at h <;> linarith
  have hwall : Set.univ ∩ F25.wallIndices Q.M (weight Q i) = {i}ᶜ := by
    ext t
    change (_ ∧ F25.CoxeterMatrix.geometricForm Q.M (F25.simpleRoot t) (weight Q i) = 0) ↔ t ≠ i
    have h := weight_pair Q i t
    by_cases eq : i = t
    · subst t; simp at h; simp; linarith
    · simp [eq] at h; simp [Ne.symm eq]; linarith
  have h := F25.PFD.pfd_stab Q.cs (w := w) hd (all_parabolic Q w)
  rw [hwall] at h
  exact h

theorem coset_weight_eq (Q : CoxFactor) (i : Q.B) (v w : Q.G) :
    grp Q v (weight Q i) = grp Q w (weight Q i) ↔
      (v : Q.G ⧸ F2.maxParabolic Q.cs i) = (w : Q.G ⧸ F2.maxParabolic Q.cs i) := by
  rw [QuotientGroup.eq,← weight_stab]
  change _ ↔ F16.CoxeterSystem.geometricRepresentation Q.cs (v⁻¹*w) _ = _
  rw [map_mul,Module.End.mul_apply]
  constructor
  · intro h
    change grp Q v⁻¹ (grp Q w (weight Q i)) = _
    rw [← h]; exact Representation.inv_self_apply _ _ _
  · intro h
    have hh := congrArg (grp Q v) h
    change grp Q v (grp Q v⁻¹ (grp Q w _)) = grp Q v _ at hh
    rw [show grp Q v (grp Q v⁻¹ (grp Q w (weight Q i))) = grp Q w (weight Q i) from
      Representation.self_inv_apply _ _ _] at hh
    exact hh.symm

noncomputable def rayPoint (Q : CoxFactor) (z : F2.CoxVertex Q.cs) :=
  grp Q z.2.out (weight Q z.1)

theorem rayPoint_mk (Q : CoxFactor) (w : Q.G) (i : Q.B) :
    rayPoint Q ⟨i,(w : Q.G ⧸ F2.maxParabolic Q.cs i)⟩ = grp Q w (weight Q i) :=
  (coset_weight_eq Q i _ w).mpr (Quotient.out_eq _)

theorem label_injective (Q : CoxFactor) : Function.Injective (baseLabel Q) := by
  intro i j h
  by_contra hn
  have he := congrArg (fun v : Q.B →₀ ℝ => v i) h
  cases hi : Q.chi.colour i <;> cases hj : Q.chi.colour j <;>
    simp [baseLabel,hi,hj,simpleRoot,Ne.symm hn] at he

noncomputable def chamberEmb (Q : CoxFactor) (g v : Q.G) : F2.CoxVertex Q.cs ↪ CPFVtx Q.B where
  toFun z := ⟨grp Q g (baseLabel Q z.1),grp Q v⁻¹ (rayPoint Q z)⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hl := congrArg CPFVtx.root h
    change grp Q g (baseLabel Q i) = grp Q g (baseLabel Q j) at hl
    have hL := congrArg (grp Q g⁻¹) hl
    change F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹
      (F16.CoxeterSystem.geometricRepresentation Q.cs g _) = _ at hL
    simp only [grp,Representation.inv_self_apply] at hL
    obtain rfl := label_injective Q hL
    have hp := congrArg CPFVtx.pt h
    change grp Q v⁻¹ (rayPoint Q ⟨i,x⟩) = grp Q v⁻¹ (rayPoint Q ⟨i,y⟩) at hp
    have hP := congrArg (grp Q v) hp
    change grp Q v (grp Q v⁻¹ _) = grp Q v (grp Q v⁻¹ _) at hP
    simp only [grp,Representation.self_inv_apply] at hP
    have hxy := (coset_weight_eq Q i x.out y.out).mp hP
    have eqx : (x.out : Q.G ⧸ F2.maxParabolic Q.cs i) = x := Quotient.out_eq _
    have eqy : (y.out : Q.G ⧸ F2.maxParabolic Q.cs i) = y := Quotient.out_eq _
    exact congrArg (Sigma.mk i) (eqx.symm.trans (hxy.trans eqy))

theorem chamberEmb_mk (Q : CoxFactor) (g v w : Q.G) (i : Q.B) :
    chamberEmb Q g v ⟨i,(w : Q.G ⧸ F2.maxParabolic Q.cs i)⟩ =
      ⟨grp Q g (baseLabel Q i), grp Q v⁻¹ (grp Q w (weight Q i))⟩ := by
  change (⟨_,grp Q v⁻¹ (rayPoint Q ⟨i,(w : Q.G ⧸ F2.maxParabolic Q.cs i)⟩)⟩ : CPFVtx Q.B) = _
  rw [rayPoint_mk]

theorem coxFace_iff (Q : CoxFactor) (f : Finset (F2.CoxVertex Q.cs)) :
    f ∈ F2.coxeterComplex Q.cs ↔ ∃ w : Q.G, ∀ z ∈ f, (w : Q.G ⧸ F2.maxParabolic Q.cs z.1) = z.2 := by
  exact F2.CoxLinks.mem_coxeterComplex_iff_common Q.cs f

open Classical in
noncomputable def selectedRays (Q : CoxFactor) (L : Set Q.B) (e : Bool) :
    Finset (F2.CoxVertex Q.cs) :=
  letI : Fintype (F2.CoxVertex Q.cs) := Fintype.ofFinite _
  Finset.univ.filter (fun z => Q.chi.colour z.1 = e ∧ ∀ k ∈ parabolic Q.cs L,
    grp Q k (rayPoint Q z) = rayPoint Q z)

theorem selectedRays_iff (Q : CoxFactor) (L : Set Q.B) (e : Bool) (z : F2.CoxVertex Q.cs) :
    z ∈ selectedRays Q L e ↔ Q.chi.colour z.1 = e ∧
      ∀ k ∈ parabolic Q.cs L, grp Q k (rayPoint Q z) = rayPoint Q z := by
  classical
  simp [selectedRays]

theorem mem_induced_iff {V : Type} [LinearOrder V] {X : Finset (Finset V)} {A f : Finset V} :
    f ∈ induced X A ↔ f ∈ X ∧ f ⊆ A := Finset.mem_filter

theorem selected_image_iff (Q : CoxFactor) [LinearOrder (F2.CoxVertex Q.cs)] (L : Set Q.B) (e : Bool)
    (g v : Q.G) (f : Finset (CPFVtx Q.B)) :
    f ∈ (induced (F2.coxeterComplex Q.cs) (selectedRays Q L e)).image (Finset.map (chamberEmb Q g v)) ↔
      ∃ w : Q.G, ∀ z ∈ f, ∃ i : Q.B, Q.chi.colour i = e ∧
        (∀ k ∈ parabolic Q.cs L, grp Q k (grp Q w (weight Q i)) = grp Q w (weight Q i)) ∧
        chamberEmb Q g v ⟨i,(w : Q.G ⧸ F2.maxParabolic Q.cs i)⟩ = z := by
  classical
  constructor
  · intro hf
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hY,hsel⟩ := mem_induced_iff.mp hY
    obtain ⟨w,hw⟩ := (coxFace_iff Q Y).mp hY
    refine ⟨w,?_⟩
    intro z hz
    obtain ⟨⟨i,x⟩,hi,rfl⟩ := Finset.mem_map.mp hz
    have eqx := hw _ hi
    change (w : Q.G ⧸ F2.maxParabolic Q.cs i) = x at eqx
    subst x
    obtain ⟨hc,hfix⟩ := (selectedRays_iff Q L e _).mp (hsel hi)
    exact ⟨i,hc,by simpa only [rayPoint_mk] using hfix,rfl⟩
  · rintro ⟨w,hw⟩
    have hsub : f ⊆ (F2.chamber Q.cs w).map (chamberEmb Q g v) := by
      intro z hz
      obtain ⟨i,_,_,he⟩ := hw z hz
      exact Finset.mem_map.mpr ⟨_,F2.CoxLinks.mk_mem_chamber Q.cs w i,he⟩
    obtain ⟨Y,hY,rfl⟩ := Finset.subset_map_iff.mp hsub
    refine Finset.mem_image.mpr ⟨Y,mem_induced_iff.mpr ⟨
      (F2.coxeterComplex_isComplex Q.cs).2 _ (F2.CoxLinks.chamber_mem Q.cs w) Y hY,?_⟩,rfl⟩
    intro x hx
    obtain ⟨i,hi,hfix,he⟩ := hw _ (Finset.mem_map_of_mem _ hx)
    have eqx := (chamberEmb Q g v).injective he
    rw [← eqx,selectedRays_iff,rayPoint_mk]
    exact ⟨hi,hfix⟩

theorem restricted_cox_iso (Q : CoxFactor) [LinearOrder (F2.CoxVertex Q.cs)] (F : Refl) (u : Q.G)
    (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hd : δ*δ=1) (s : ℝ) (hs : s*s=1)
    (ht : FixTriv Q u δ (-s)) (hpar : s = 1 ∨ Even Q.chi.order)
    (v : Q.G) (L : Set Q.B) (hflat : ∀ x, pLin Q u δ x = s • x ↔
      ∀ k ∈ parabolic Q.cs L, grp Q k (grp Q v x) = grp Q v x) :
    ∃ e : Bool, SimpIso (induced (F2.coxeterComplex Q.cs) (selectedRays Q L e))
      (restrictedFaces Q F u δ s) := by
  classical
  let l := survivingLevel Q F s
  have hl : l ≤ Q.chi.order+1 := by by_cases eq : s = 1 <;> cases F <;> simp [l,survivingLevel,eq] <;> omega
  obtain ⟨e,g,comm,hlev⟩ := level_chamber Q l hl
  let C := induced (F2.coxeterComplex Q.cs) (selectedRays Q L e)
  have hC : IsComplex C := by
    have hc := F2.coxeterComplex_isComplex Q.cs
    refine ⟨mem_induced_iff.mpr ⟨hc.1,Finset.empty_subset _⟩,?_⟩
    intro x hx y hy
    obtain ⟨hx,hA⟩ := mem_induced_iff.mp hx
    exact mem_induced_iff.mpr ⟨hc.2 _ hx _ hy,hy.trans hA⟩
  refine ⟨e,?_⟩
  suffices eq : restrictedFaces Q F u δ s = C.image (Finset.map (chamberEmb Q g v)) by
    rw [eq]; exact mapped_iso C _ hC
  rw [restricted_eq_level Q F u δ hδ hd s hs ht hpar]
  ext f
  rw [selected_image_iff]
  have hvw (w : Q.G) (x : Q.B →₀ ℝ) :
      grp Q v⁻¹ (grp Q (v*w*g*(cw Q)⁻¹) (grp Q (cw Q) x)) = grp Q w (grp Q g x) := by
    simp only [grp,map_mul,Module.End.mul_apply,Representation.inv_self_apply]
  have hfull (w : Q.G) (x : Q.B →₀ ℝ) :
      grp Q (v*w*g*(cw Q)⁻¹) (grp Q (cw Q) x) = grp Q v (grp Q w (grp Q g x)) := by
    simp only [grp,map_mul,Module.End.mul_apply,Representation.inv_self_apply]
  constructor
  · intro hf
    obtain ⟨hcpf,hsat⟩ := Finset.mem_filter.mp hf
    obtain ⟨⟨b,w⟩,hw,rfl⟩ := Finset.mem_image.mp hcpf
    refine ⟨v*w*g*(cw Q)⁻¹,?_⟩
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hl',heig⟩ := hsat _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨i,hi,he⟩ := (hlev _).mp hl'
    have he' : a = grp Q g (baseLabel Q i) := by simpa only [baseLabel,hi] using he
    subst a
    have hpt := chamber_xv Q comm (baseLabel Q i)
    refine ⟨i,hi,?_,?_⟩
    · change ∀ k ∈ _, grp Q k (grp Q _ (grp Q (cw Q) _)) = grp Q (v*w*g*(cw Q)⁻¹) (grp Q (cw Q) _)
      rw [hfull,← hpt]
      exact (hflat _).mp heig
    · rw [chamberEmb_mk]
      congr 1
      change grp Q v⁻¹ (grp Q _ (grp Q (cw Q) _)) = grp Q w _
      rw [hvw,hpt]
  · rintro ⟨w,hw⟩
    let w' := v⁻¹*w*cw Q*g⁻¹
    have hx {z : CPFVtx Q.B} (hz : z ∈ f) :
        z.root ∈ lev Q.chi l ∧ pLin Q u δ z.pt = s • z.pt ∧ z.pt = grp Q w' (xv Q.chi z.root) := by
      obtain ⟨i,hi,hfix,rfl⟩ := hw z hz
      rw [chamberEmb_mk]
      refine ⟨(hlev _).mpr ⟨i,hi,by simp [baseLabel,hi]⟩,(hflat _).mpr ?_,?_⟩
      · simpa only [grp,Representation.self_inv_apply] using hfix
      · change grp Q v⁻¹ (grp Q w (grp Q (cw Q) (xv Q.chi _))) = grp Q w' (xv Q.chi _)
        rw [chamber_xv Q comm]
        simp only [w',grp,map_mul,Module.End.mul_apply,Representation.inv_self_apply]
    refine Finset.mem_filter.mpr ⟨?_,fun z hz => ⟨(hx hz).1,(hx hz).2.1⟩⟩
    let b := f.image CPFVtx.root
    have hb : b ∈ gammaC Q.chi := level_face Q l hl b (by
      intro a ha; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha; exact (hx hz).1)
    letI : Fintype Q.G := Fintype.ofFinite _
    refine Finset.mem_image.mpr ⟨(b,w'),Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,?_⟩
    change (f.image CPFVtx.root).image (sheetVertex Q w') = f
    rw [Finset.image_image]
    have eqf : f.image (sheetVertex Q w' ∘ CPFVtx.root) = f.image id := by
      apply Finset.image_congr
      rintro ⟨a,p⟩ hz
      exact congrArg (CPFVtx.mk a) (hx hz).2.2.symm
    simpa only [Finset.image_id] using eqf

open Classical in
noncomputable def descFace (Q : CoxFactor) (w : Q.G) : Finset (F2.CoxVertex Q.cs) :=
  (F2.chamber Q.cs w).filter (fun z => DR Q w z.1)

theorem minRep_criterion (Q : CoxFactor) (w : Q.G) (U : Finset (F2.CoxVertex Q.cs))
    (hU : U ⊆ F2.chamber Q.cs w) :
    F2.IsMinRep Q.cs (F2.CoxLinks.freeCol Q.cs U) w ↔ descFace Q w ⊆ U := by
  classical
  let P := F2.CoxParabolic.parabolicFacts Q.cs (F2.CoxGeom.simple_injective Q.cs)
  rw [P.minRep_iff]
  constructor
  · intro h z hz
    obtain ⟨hC,hD⟩ := Finset.mem_filter.mp hz
    by_contra hn
    have hf : z.1 ∈ F2.CoxLinks.freeCol Q.cs U := by
      intro y hy he
      exact hn ((F2.CoxLinks.eq_of_mem_chamber Q.cs w hC (hU hy) he).symm ▸ hy)
    exact (not_lt_of_gt (h _ hf)) hD
  · intro h j hj
    rcases Q.cs.length_mul_simple w j with hlt | hgt
    · omega
    · have hz : (⟨j,↑w⟩ : F2.CoxVertex Q.cs) ∈ descFace Q w :=
        Finset.mem_filter.mpr ⟨F2.CoxLinks.mk_mem_chamber Q.cs w j,by change Q.cs.length (w * Q.cs.simple j) < Q.cs.length w; omega⟩
      exact (hj _ (h hz) rfl).elim

theorem chamber_partition (Q : CoxFactor) [LinearOrder (F2.CoxVertex Q.cs)] [Fintype Q.G] :
    F2.ShellingPartition (F2.coxeterComplex Q.cs) Finset.univ (F2.chamber Q.cs) (descFace Q) Q.cs.length := by
  classical
  letI : DecidableEq (F2.CoxVertex Q.cs) := (inferInstance : LinearOrder (F2.CoxVertex Q.cs)).toDecidableEq
  let P := F2.CoxParabolic.parabolicFacts Q.cs (F2.CoxGeom.simple_injective Q.cs)
  have diff {G : Finset (F2.CoxVertex Q.cs)} {v w : Q.G}
      (hv : G ⊆ F2.chamber Q.cs v) (hw : G ⊆ F2.chamber Q.cs w) :
      v⁻¹*w ∈ F2.parabolic Q.cs (F2.CoxLinks.freeCol Q.cs G) :=
    (F2.CoxLinks.isCommon_iff Q.cs P _ (F2.CoxLinks.isCommon_of_subset_chamber Q.cs hv) _).mp
      (F2.CoxLinks.isCommon_of_subset_chamber Q.cs hw)
  constructor
  · exact fun _ _ => Finset.filter_subset _ _
  · exact fun _ _ _ _ h => F2.CoxLinks.mem_of_subset_chamber Q.cs h
  · intro G hG
    obtain ⟨v,hv⟩ := (coxFace_iff Q G).mp hG
    obtain ⟨k,hk,hmin⟩ := P.exists_minRep (F2.CoxLinks.freeCol Q.cs G) v
    have hh : F2.CoxLinks.IsCommon Q.cs G (v*k) :=
      (F2.CoxLinks.isCommon_iff Q.cs P G hv _).mpr (by simpa using hk)
    have hsub := F2.CoxLinks.subset_chamber Q.cs G _ hh
    exact ⟨v*k,Finset.mem_univ _,(minRep_criterion Q _ _ hsub).mp hmin,hsub⟩
  · intro v _ w _ G hr hc hr' hc'
    exact P.minRep_unique _ _ _ ((minRep_criterion Q _ _ hc).mpr hr)
      ((minRep_criterion Q _ _ hc').mpr hr') (diff hc hc')
  · intro v _ w _ G hr hc z hz hr' hc'
    have hd : DR Q v z.1 := (Finset.mem_filter.mp hz).2
    have hfree : z.1 ∈ F2.CoxLinks.freeCol Q.cs (G.erase z) := by
      intro y hy he
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      exact hne (F2.CoxLinks.eq_of_mem_chamber Q.cs v (hc hy) (hc (hr hz)) he.symm)
    have hsim := F2.CoxLinks.simple_mem_parabolic Q.cs hfree
    have hcomm := F2.CoxLinks.isCommon_of_subset_chamber Q.cs ((Finset.erase_subset z G).trans hc)
    have hcomm' : F2.CoxLinks.IsCommon Q.cs (G.erase z) (v * Q.cs.simple z.1) :=
      (F2.CoxLinks.isCommon_iff Q.cs P _ hcomm _).mpr (by simpa using hsim)
    have hsub := F2.CoxLinks.subset_chamber Q.cs _ _ hcomm'
    have hmin := (minRep_criterion Q _ _ hc').mpr hr'
    have hle := hmin _ (diff hc' hsub)
    exact lt_of_le_of_lt (by simpa using hle) hd

theorem cox_vanishing_criterion (Q : CoxFactor) [LinearOrder (F2.CoxVertex Q.cs)] (A : Finset (F2.CoxVertex Q.cs))
    (h : ∀ w, descFace Q w = F2.chamber Q.cs w ∩ A →
      ∀ v, (F2.chamber Q.cs v ∩ A).card ≤ (descFace Q w).card) :
    LowerVanishing (induced (F2.coxeterComplex Q.cs) A) := by
  classical
  letI : DecidableEq (F2.CoxVertex Q.cs) := (inferInstance : LinearOrder (F2.CoxVertex Q.cs)).toDecidableEq
  letI : Fintype Q.G := Fintype.ofFinite _
  letI : Fintype (F2.CoxVertex Q.cs) := Fintype.ofFinite _
  apply lower_of_critical_intersections (F2.coxeterComplex_isComplex Q.cs) (chamber_partition Q)
  intro w _ he
  have hle : (induced (F2.coxeterComplex Q.cs) A).sup Finset.card ≤ (descFace Q w).card := by
    apply Finset.sup_le
    intro G hG
    obtain ⟨hG,hGA⟩ := mem_induced_iff.mp hG
    obtain ⟨v,hv⟩ := (coxFace_iff Q G).mp hG
    exact (Finset.card_le_card (Finset.subset_inter (F2.CoxLinks.subset_chamber Q.cs G v hv) hGA)).trans (h w he v)
  have hmem : descFace Q w ∈ induced (F2.coxeterComplex Q.cs) A :=
    mem_induced_iff.mpr ⟨F2.CoxLinks.mem_of_subset_chamber Q.cs (he ▸ Finset.inter_subset_left),
      he ▸ Finset.inter_subset_right⟩
  have eqn := le_antisymm hle (Finset.le_sup hmem)
  unfold dim
  omega

theorem grp_mul (Q : CoxFactor) (g h : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (g*h) x = grp Q g (grp Q h x) :=
  DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) g h) x

theorem min_simple_conj (Q : CoxFactor) (K : Set Q.B) (w : Q.G) (j : Q.B)
    (hmin : F2.IsMinRep Q.cs K w) (hc : w⁻¹*(Q.cs.simple j*w) ∈ F2.parabolic Q.cs K) :
    ∃ i ∈ K, Q.cs.simple j*w = w*Q.cs.simple i := by
  classical
  let P := F2.CoxParabolic.parabolicFacts Q.cs (F2.CoxGeom.simple_injective Q.cs)
  let t := Q.cs.simple j*w
  change w⁻¹*t ∈ _ at hc
  have hle : Q.cs.length w ≤ Q.cs.length t := by simpa using hmin _ hc
  have hleft := Q.cs.length_simple_mul w j
  change Q.cs.length t = Q.cs.length w + 1 ∨ Q.cs.length t + 1 = Q.cs.length w at hleft
  have htl : Q.cs.length t = Q.cs.length w+1 := by omega
  have hnot : ¬ F2.IsMinRep Q.cs K t := by
    intro h
    have hh := h _ ((F2.parabolic Q.cs K).inv_mem hc)
    have hle' : Q.cs.length t ≤ Q.cs.length w := by simpa [mul_assoc] using hh
    omega
  rw [P.minRep_iff] at hnot
  push_neg at hnot
  obtain ⟨i,hi,hlen⟩ := hnot
  have hlen' := Q.cs.length_mul_simple t i
  have hlenw : Q.cs.length (t*Q.cs.simple i) = Q.cs.length w := by omega
  have hc' : w⁻¹*(t*Q.cs.simple i) ∈ F2.parabolic Q.cs K := by
    rw [← mul_assoc]
    exact (F2.parabolic Q.cs K).mul_mem hc (F2.CoxLinks.simple_mem_parabolic Q.cs hi)
  have hmin' : F2.IsMinRep Q.cs K (t*Q.cs.simple i) := by
    intro z hz
    rw [hlenw]
    simpa [mul_assoc] using hmin _ ((F2.parabolic Q.cs K).mul_mem hc' hz)
  have hw := P.minRep_unique K w (t*Q.cs.simple i) hmin hmin' hc'
  refine ⟨i,hi,?_⟩
  calc t = t * Q.cs.simple i * Q.cs.simple i := by simp [mul_assoc]
       _ = w * Q.cs.simple i := by rw [← hw]

def adapted (Q : CoxFactor) (L : Set Q.B) (w : Q.G) : Prop :=
  ∀ j ∈ L, ∃ i, Q.cs.simple j*w = w*Q.cs.simple i

theorem adapted_minimal (Q : CoxFactor) (L : Set Q.B) (e : Bool) (G : Finset (F2.CoxVertex Q.cs)) (w : Q.G)
    (hA : G ⊆ selectedRays Q L e) (hw : G ⊆ F2.chamber Q.cs w) (hr : descFace Q w ⊆ G) :
    adapted Q L w := by
  let P := F2.CoxParabolic.parabolicFacts Q.cs (F2.CoxGeom.simple_injective Q.cs)
  have hcommon := F2.CoxLinks.isCommon_of_subset_chamber Q.cs hw
  have hmin := (minRep_criterion Q w G hw).mpr hr
  intro j hj
  have hc : F2.CoxLinks.IsCommon Q.cs G (Q.cs.simple j*w) := by
    rintro ⟨i,x⟩ hx
    have eqx := hcommon _ hx
    change (w : Q.G ⧸ F2.maxParabolic Q.cs i) = x at eqx
    subst x
    obtain ⟨_,hfix⟩ := (selectedRays_iff Q L e _).mp (hA hx)
    apply (coset_weight_eq Q i _ _).mp
    rw [grp_mul]
    simpa only [rayPoint_mk] using hfix _ (F2.CoxLinks.simple_mem_parabolic Q.cs hj)
  obtain ⟨i,_,he⟩ := min_simple_conj Q _ w j hmin ((F2.CoxLinks.isCommon_iff Q.cs P _ hcommon _).mp hc)
  exact ⟨i,he⟩

def transportedTypes (Q : CoxFactor) (L : Set Q.B) (w : Q.G) : Set Q.B :=
  {i | ∃ j ∈ L, Q.cs.simple j*w = w*Q.cs.simple i}

open Classical in
noncomputable def retainedTypes (Q : CoxFactor) (L : Set Q.B) (e : Bool) (w : Q.G) :=
  Finset.univ.filter (fun i => Q.chi.colour i = e ∧ i ∉ transportedTypes Q L w)

theorem simple_weight (Q : CoxFactor) (i j : Q.B) :
    grp Q (Q.cs.simple j) (weight Q i) = weight Q i ↔ j ≠ i := by
  have ref : grp Q (Q.cs.simple j) (weight Q i) = weight Q i -
      (2 * F25.CoxeterMatrix.geometricForm Q.M (F25.simpleRoot j) (weight Q i)) • simpleRoot j :=
    F20.Glue.geometricRepresentation_simple_apply Q.cs j _
  rw [ref,weight_pair]
  by_cases hij : i=j
  · subst j; simp [simpleRoot]
  · simp [hij,Ne.symm hij]

theorem ray_fixed_at_adapted (Q : CoxFactor) (L : Set Q.B) (w : Q.G) (hw : adapted Q L w) (i : Q.B) :
    (∀ k ∈ parabolic Q.cs L, grp Q k (grp Q w (weight Q i)) = grp Q w (weight Q i)) ↔
      i ∉ transportedTypes Q L w := by
  constructor
  · intro h
    rintro ⟨j,hj,he⟩
    have eq := h _ (F2.CoxLinks.simple_mem_parabolic Q.cs hj)
    rw [← grp_mul,he,grp_mul] at eq
    have inj := Representation.apply_bijective (F16.CoxeterSystem.geometricRepresentation Q.cs) w
    exact (simple_weight Q i i).mp (inj.1 eq) rfl
  · intro h k hk
    have fix (j) (hj : j ∈ L) : grp Q (Q.cs.simple j) (grp Q w (weight Q i)) = grp Q w (weight Q i) := by
      obtain ⟨t,he⟩ := hw j hj
      have hne : t ≠ i := fun eq => h ⟨j,hj,eq ▸ he⟩
      rw [← grp_mul,he,grp_mul,(simple_weight Q i t).mpr hne]
    induction hk using Subgroup.closure_induction with
    | mem y hy => obtain ⟨j,hj,rfl⟩ := hy; exact fix j hj
    | one => exact DFunLike.congr_fun (map_one (F16.CoxeterSystem.geometricRepresentation Q.cs)) _
    | mul x y _ _ hx hy => rw [grp_mul,hy,hx]
    | inv x _ hx =>
      conv_lhs => arg 2; rw [← hx]
      exact Representation.inv_self_apply _ _ _

theorem adapted_card (Q : CoxFactor) [LinearOrder (F2.CoxVertex Q.cs)] (L : Set Q.B) (e : Bool)
    (w : Q.G) (hw : adapted Q L w) :
    (F2.chamber Q.cs w ∩ selectedRays Q L e).card = (retainedTypes Q L e w).card := by
  classical
  letI : DecidableEq (F2.CoxVertex Q.cs) := (inferInstance : LinearOrder (F2.CoxVertex Q.cs)).toDecidableEq
  let emb : Q.B ↪ F2.CoxVertex Q.cs := ⟨fun i => ⟨i,↑w⟩,fun _ _ h => congrArg Sigma.fst h⟩
  suffices eq : F2.chamber Q.cs w ∩ selectedRays Q L e = (retainedTypes Q L e w).map emb by rw [eq,Finset.card_map]
  ext v
  constructor
  · intro hv
    obtain ⟨hC,hA⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hC
    obtain ⟨hc,hfix⟩ := (selectedRays_iff Q L e _).mp hA
    change ∀ k ∈ _, grp Q k (rayPoint Q ⟨i,↑w⟩) = rayPoint Q ⟨i,↑w⟩ at hfix
    rw [rayPoint_mk] at hfix
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,(ray_fixed_at_adapted Q L w hw i).mp hfix⟩,rfl⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨_,hc,hfix⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_inter.mpr ⟨F2.CoxLinks.mk_mem_chamber Q.cs w i,(selectedRays_iff Q L e _).mpr
      ⟨hc,by change ∀ k ∈ _, grp Q k (rayPoint Q ⟨i,↑w⟩) = rayPoint Q ⟨i,↑w⟩; rw [rayPoint_mk]; exact (ray_fixed_at_adapted Q L w hw i).mpr hfix⟩⟩

theorem selected_vanishing (Q : CoxFactor) [LinearOrder (F2.CoxVertex Q.cs)] (L : Set Q.B) (e : Bool)
    (hcount : ∀ x y, adapted Q L x → adapted Q L y →
      (retainedTypes Q L e x).card = (retainedTypes Q L e y).card) :
    LowerVanishing (induced (F2.coxeterComplex Q.cs) (selectedRays Q L e)) := by
  classical
  letI : DecidableEq (F2.CoxVertex Q.cs) := (inferInstance : LinearOrder (F2.CoxVertex Q.cs)).toDecidableEq
  letI : Fintype Q.G := Fintype.ofFinite _
  apply cox_vanishing_criterion
  intro w he y
  let A := selectedRays Q L e
  let G := F2.chamber Q.cs y ∩ A
  have hface := F2.CoxLinks.mem_of_subset_chamber Q.cs (show G ⊆ F2.chamber Q.cs y from Finset.inter_subset_left)
  obtain ⟨x,_,hr,hx⟩ := (chamber_partition Q).cover G hface
  have hw := adapted_minimal Q L e _ w (he ▸ Finset.inter_subset_right) (he ▸ Finset.inter_subset_left) (Finset.Subset.refl _)
  have hxa := adapted_minimal Q L e G x Finset.inter_subset_right hx hr
  rw [he,adapted_card Q L e w hw,← hcount x w hxa hw,← adapted_card Q L e x hxa]
  exact Finset.card_le_card (Finset.subset_inter hx Finset.inter_subset_right)

theorem right_descent_exists (Q : CoxFactor) (w : Q.G) (hw : w ≠ 1) : ∃ i, DR Q w i := by
  let P := F2.CoxParabolic.parabolicFacts Q.cs (F2.CoxGeom.simple_injective Q.cs)
  by_contra! hn
  have hm : F2.IsMinRep Q.cs Set.univ w := (P.minRep_iff _ w).mpr (by
    intro i _
    rcases Q.cs.length_mul_simple w i with hl | hl
    · omega
    · have h := hn i
      unfold DR at h
      omega)
  have hle := hm _ (all_parabolic Q w⁻¹)
  exact hw (by simpa using hle)

theorem parabolic_shorter (Q : CoxFactor) (L : Set Q.B) (w : Q.G) (hw : adapted Q L w)
    (i : Q.B) (hi : DR Q w i) :
    ∃ k ∈ F2.parabolic Q.cs (insert i (transportedTypes Q L w)),
      Q.cs.length (w*k) < Q.cs.length w ∧ adapted Q L (w*k) ∧
      transportedTypes Q L (w*k) ⊆ insert i (transportedTypes Q L w) := by
  classical
  let P := F2.CoxParabolic.parabolicFacts Q.cs (F2.CoxGeom.simple_injective Q.cs)
  let M := insert i (transportedTypes Q L w)
  let H := F2.parabolic Q.cs M
  obtain ⟨k,hk,hmin⟩ := P.exists_minRep M w
  have hsi : Q.cs.simple i ∈ H := F2.CoxLinks.simple_mem_parabolic Q.cs (Set.mem_insert _ _)
  have hle := hmin _ (H.mul_mem (H.inv_mem hk) hsi)
  have hlen : Q.cs.length (w*k) < Q.cs.length w :=
    lt_of_le_of_lt (by simpa [mul_assoc] using hle) hi
  have hconj (j) (hj : j ∈ L) : ∃ t ∈ M, Q.cs.simple j*(w*k) = w*k*Q.cs.simple t := by
    obtain ⟨t,he⟩ := hw j hj
    have ht : t ∈ M := Set.mem_insert_of_mem _ ⟨j,hj,he⟩
    have hh : (w*k)⁻¹*(Q.cs.simple j*(w*k)) = k⁻¹*Q.cs.simple t*k := by
      rw [← mul_assoc (Q.cs.simple j),he]; group
    apply min_simple_conj Q M (w*k) j hmin
    rw [hh]
    exact H.mul_mem (H.mul_mem (H.inv_mem hk) (F2.CoxLinks.simple_mem_parabolic Q.cs ht)) hk
  refine ⟨k,hk,hlen,fun j hj => (hconj j hj).imp (fun t h => h.2),?_⟩
  rintro t ⟨j,hj,he⟩
  obtain ⟨t',ht',he'⟩ := hconj j hj
  have eq := F2.CoxGeom.simple_injective Q.cs (mul_left_cancel (he.symm.trans he'))
  exact eq.symm ▸ ht'

noncomputable def transportEquiv (Q : CoxFactor) (L : Set Q.B) (w : Q.G) (hw : adapted Q L w) :
    L ≃ transportedTypes Q L w := by
  classical
  let f (j : L) := (hw j j.2).choose
  have h (j : L) : Q.cs.simple j * w = w * Q.cs.simple (f j) := (hw j j.2).choose_spec
  let g (j : L) : transportedTypes Q L w := ⟨f j,j,j.2,h j⟩
  apply Equiv.ofBijective g
  constructor
  · intro a b eq
    have ef : f a = f b := congrArg Subtype.val eq
    apply Subtype.ext
    apply F2.CoxGeom.simple_injective Q.cs
    apply mul_right_cancel (b := w)
    rw [h,h,ef]
  · rintro ⟨t,j,hj,he⟩
    refine ⟨⟨j,hj⟩,Subtype.ext ?_⟩
    exact F2.CoxGeom.simple_injective Q.cs (mul_left_cancel ((h ⟨j,hj⟩).symm.trans he))

theorem retained_count_descent (Q : CoxFactor) (L : Set Q.B) (e : Bool)
    (hlocal : ∀ w, adapted Q L w → ∀ i, DR Q w i →
      ∀ k ∈ F2.parabolic Q.cs (insert i (transportedTypes Q L w)),
        Q.cs.length (w*k) < Q.cs.length w → adapted Q L (w*k) →
        transportedTypes Q L (w*k) ⊆ insert i (transportedTypes Q L w) →
        (retainedTypes Q L e (w*k)).card = (retainedTypes Q L e w).card) :
    ∀ x y, adapted Q L x → adapted Q L y →
      (retainedTypes Q L e x).card = (retainedTypes Q L e y).card := by
  have h (w : Q.G) (hw : adapted Q L w) :
      (retainedTypes Q L e w).card = (retainedTypes Q L e 1).card := by
    generalize hn : Q.cs.length w = n
    induction n using Nat.strong_induction_on generalizing w with
    | h n ih =>
      by_cases he : w = 1
      · rw [he]
      obtain ⟨i,hi⟩ := right_descent_exists Q w he
      obtain ⟨k,hk,hlen,hkw,hsub⟩ := parabolic_shorter Q L w hw i hi
      rw [← hlocal w hw i hi k hk hlen hkw hsub]
      exact ih _ (hn ▸ hlen) _ hkw rfl
  exact fun x y hx hy => (h x hx).trans (h y hy).symm

theorem retained_card_exchange (Q : CoxFactor) (L : Set Q.B) (e : Bool) (w x : Q.G) (i : Q.B)
    (hw : adapted Q L w) (hx : adapted Q L x)
    (hsub : transportedTypes Q L x ⊆ insert i (transportedTypes Q L w))
    (hcol : ∀ j ∈ transportedTypes Q L w, j ∉ transportedTypes Q L x → Q.chi.colour j = Q.chi.colour i) :
    (retainedTypes Q L e x).card = (retainedTypes Q L e w).card := by
  classical
  let T := (transportedTypes Q L w).toFinset
  let U := (transportedTypes Q L x).toFinset
  have hTU : T.card = U.card := by
    have h := Fintype.card_congr ((transportEquiv Q L w hw).symm.trans (transportEquiv Q L x hx))
    simpa only [T,U,Set.toFinset_card] using h
  have hUM : U ⊆ insert i T := by
    intro j hj
    rcases hsub (Set.mem_toFinset.mp hj) with hij | h
    · exact Finset.mem_insert.mpr (Or.inl hij)
    · exact Finset.mem_insert_of_mem (Set.mem_toFinset.mpr h)
  have H : ∀ d : Bool, d ≠ Q.chi.colour i →
      (U.filter (fun j => Q.chi.colour j = d)) = T.filter (fun j => Q.chi.colour j = d) := by
    intro d hd
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj,rfl⟩
      rcases Finset.mem_insert.mp (hUM hj) with hk | hk
      · exact (hd (congrArg Q.chi.colour hk)).elim
      · exact ⟨hk,rfl⟩
    · rintro ⟨hj,rfl⟩
      refine ⟨?_,rfl⟩
      by_contra hn
      exact hd (hcol j (Set.mem_toFinset.mp hj) (by simpa [U] using hn))
  have split (F : Finset Q.B) (d : Bool) :
      (F.filter (fun j => Q.chi.colour j = d)).card + (F.filter (fun j => Q.chi.colour j = !d)).card = F.card := by
    have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun j => Q.chi.colour j = d)
    convert h using 3
    ext j
    cases h : Q.chi.colour j <;> cases d <;> simp [h]
  have hct : (U.filter (fun j => Q.chi.colour j = e)).card = (T.filter (fun j => Q.chi.colour j = e)).card := by
    by_cases he : e = Q.chi.colour i
    · have hi := congrArg Finset.card (H (!e) (by simp [he]))
      have sU := split U e
      have sT := split T e
      omega
    · exact congrArg Finset.card (H e he)
  let A := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = e)
  have H' (y : Q.G) (V : Finset Q.B) (hV : V = (transportedTypes Q L y).toFinset) :
      (retainedTypes Q L e y).card + (V.filter (fun j => Q.chi.colour j = e)).card = A.card := by
    have eq1 : retainedTypes Q L e y = A.filter (fun j => j ∉ V) := by
      ext j; simp [retainedTypes,A,hV,and_comm]
    have eq2 : V.filter (fun j => Q.chi.colour j = e) = A.filter (fun j => j ∈ V) := by
      ext j; simp [A,and_comm]
    rw [eq1,eq2,add_comm]
    exact Finset.card_filter_add_card_filter_not (fun j => j ∈ V)
  have hx' := H' x U rfl
  have hw' := H' w T rfl
  omega

theorem local_colour_vanishing (Q : CoxFactor) [LinearOrder (F2.CoxVertex Q.cs)] (L : Set Q.B) (e : Bool)
    (h : ∀ (w : Q.G), adapted Q L w → ∀ i, DR Q w i →
      ∀ k ∈ F2.parabolic Q.cs (insert i (transportedTypes Q L w)),
      Q.cs.length (w*k) < Q.cs.length w → adapted Q L (w*k) →
      transportedTypes Q L (w*k) ⊆ insert i (transportedTypes Q L w) →
      ∀ j ∈ transportedTypes Q L w, j ∉ transportedTypes Q L (w*k) → Q.chi.colour j = Q.chi.colour i) :
    LowerVanishing (induced (F2.coxeterComplex Q.cs) (selectedRays Q L e)) := by
  apply selected_vanishing Q L e
  apply retained_count_descent Q L e
  intro w hw i hi k hk hlen hx hsub
  exact retained_card_exchange Q L e w _ i hw hx hsub (h w hw i hi k hk hlen hx hsub)

theorem form_invariant (Q : CoxFactor) (w : Q.G) (x y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q w x) (grp Q w y) =
      F16.CoxeterMatrix.geometricForm Q.M x y := by
  obtain ⟨l, rfl⟩ := Q.cs.wordProd_surjective w
  induction l with
  | nil => simp [grp]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons]
    change F20.CoxeterMatrix.geometricForm Q.M
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ x)
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ y) = _
    rw [F20.Glue.geometricRepresentation_mul_apply, F20.Glue.geometricRepresentation_mul_apply,
      F20.Glue.geometricRepresentation_simple_apply, F20.Glue.geometricRepresentation_simple_apply]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      F20.Glue.geometricForm_simpleRoot_self, mul_one]
    rw [F20.Glue.geometricForm_comm (F20.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.wordProd l) x)
      (F20.simpleRoot i)]
    convert ih using 1
    ring_nf
    rfl

theorem root_action (Q : CoxFactor) (w : Q.G) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
    grp Q w r ∈ roots Q.cs := by
  obtain ⟨g, i, rfl⟩ := hr
  exact ⟨w * g, i, DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) w g) _⟩

theorem weight_coord (Q : CoxFactor) (i : Q.B) (z : Q.B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (weight Q i) z = z i := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mul_add,hx,hy]
  | single j x =>
    have h : Finsupp.single j x = x • simpleRoot j := by simp [simpleRoot,Finsupp.smul_single]
    rw [h,map_smul,smul_eq_mul,mul_left_comm]
    change x * (2 * F16.CoxeterMatrix.geometricForm Q.M (weight Q i) (simpleRoot j)) = _
    have hh := base_pair Q _ (show Q.chi.colour i = Q.chi.colour i from rfl) j
    change 2 * F16.CoxeterMatrix.geometricForm Q.M (weight Q i) (simpleRoot j) = _ at hh
    rw [hh]
    by_cases he : i=j <;> simp [he,simpleRoot,Ne.symm]

noncomputable def chart (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (a : Q.G) :=
  (grp Q a⁻¹).comp ((pLin Q u δ).comp (grp Q a))

theorem chart_eigen (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (a : Q.G) (s : ℝ) (x : Q.B →₀ ℝ) :
    chart Q u δ a x = s • x ↔ pLin Q u δ (grp Q a x) = s • grp Q a x := by
  change grp Q a⁻¹ (pLin Q u δ (grp Q a x)) = _ ↔ _
  constructor
  · intro h
    have he := congrArg (grp Q a) h
    change grp Q a (grp Q a⁻¹ _) = grp Q a (s • x) at he
    simpa only [grp,Representation.self_inv_apply,map_smul] using he
  · intro h
    rw [h,map_smul]
    simp only [grp,Representation.inv_self_apply]

theorem dlin_thetaV (Q : CoxFactor) (δ : Equiv.Perm Q.B) (x : Q.B →₀ ℝ) :
    dlin Q δ x = F20.thetaV δ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single i a => simp [dlin,F20.L0Api.thetaV_single]

theorem chart_form (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (a : Q.G)
    (x y : Q.B →₀ ℝ) : F16.CoxeterMatrix.geometricForm Q.M (chart Q u δ a x) (chart Q u δ a y) =
      F16.CoxeterMatrix.geometricForm Q.M x y := by
  change F16.CoxeterMatrix.geometricForm Q.M (grp Q a⁻¹ (grp Q u (dlin Q δ (grp Q a x))))
    (grp Q a⁻¹ (grp Q u (dlin Q δ (grp Q a y)))) = _
  rw [form_invariant,form_invariant,dlin_thetaV,dlin_thetaV]
  calc F16.CoxeterMatrix.geometricForm Q.M _ _ = F16.CoxeterMatrix.geometricForm Q.M (grp Q a x) (grp Q a y) :=
         F20.L0Api.form_thetaV δ hδ.1 _ _
       _ = _ := form_invariant Q a x y

theorem chart_root (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (a : Q.G)
    (x : Q.B →₀ ℝ) (hx : x ∈ roots Q.cs) : chart Q u δ a x ∈ roots Q.cs := by
  apply root_action Q a⁻¹
  apply root_action Q u
  rw [dlin_thetaV]
  exact F20.L0Api.thetaV_mem_roots Q.cs δ hδ.1 (root_action Q a _ hx)

theorem chart_flat_outside (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (s : ℝ)
    (v : Q.G) (L : Set Q.B) (hflat : ∀ x, pLin Q u δ x = s • x ↔
      ∀ k ∈ parabolic Q.cs L, grp Q k (grp Q v x) = grp Q v x)
    (w : Q.G) (hw : adapted Q L w) (i : Q.B) (hi : i ∉ transportedTypes Q L w) :
    chart Q u δ (v⁻¹*w) (weight Q i) = s • weight Q i := by
  apply (chart_eigen Q u δ _ s _).mpr
  apply (hflat _).mpr
  rw [← grp_mul, mul_inv_cancel_left]
  exact (ray_fixed_at_adapted Q L w hw i).mpr hi

theorem chart_coord_outside (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ)
    (a : Q.G) (s : ℝ) (hs : s*s=1) {i : Q.B}
    (hi : chart Q u δ a (weight Q i) = s • weight Q i) (x : Q.B →₀ ℝ) :
    chart Q u δ a x i = s * x i := by
  have h := chart_form Q u δ hδ a (weight Q i) x
  rw [hi,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  have h1 := weight_coord Q i (chart Q u δ a x)
  have h2 := weight_coord Q i x
  linear_combination -h1 + s*h2 + 2*s*h - 2 * F16.CoxeterMatrix.geometricForm Q.M (weight Q i) (chart Q u δ a x) * hs

theorem exchange_opposition (Q : CoxFactor) (L : Set Q.B) (w k : Q.G) (i j : Q.B)
    (hk : k ∈ F2.parabolic Q.cs (insert i (transportedTypes Q L w)))
    (hx : adapted Q L (w*k)) (hj : j ∈ transportedTypes Q L w)
    (hnj : j ∉ transportedTypes Q L (w*k)) :
    F7.opp Q.cs (insert i (transportedTypes Q L w)) j = i := by
  let M := insert i (transportedTypes Q L w)
  let y := grp Q k (weight Q j)
  let a := F7.longest Q.cs M
  have hlong := F7.longest_spec Q.cs M inferInstance
  have haa : a*a=1 := hlong.2.2.2.2.1
  have ha : F25.IsLongest Q.cs M a := ⟨hlong.1,hlong.2.1⟩
  have hf (t) (ht : t ∈ transportedTypes Q L w) : grp Q (Q.cs.simple t) y = y := by
    obtain ⟨l,hl,hlt⟩ := ht
    obtain ⟨z,hz⟩ := hx l hl
    have hzj : z ≠ j := fun h => hnj ⟨l,hl,h ▸ hz⟩
    have he : Q.cs.simple t * k = k * Q.cs.simple z := by
      apply mul_left_cancel (a := w)
      rw [← mul_assoc,← hlt,mul_assoc,hz,mul_assoc]
    change grp Q (Q.cs.simple t) (grp Q k _) = _
    rw [← grp_mul,he,grp_mul,(simple_weight Q j z).mpr hzj]
  have hz (t) (ht : t ∈ transportedTypes Q L w) :
      F25.CoxeterMatrix.geometricForm Q.M (F25.simpleRoot t) y = 0 := by
    have eq1 := congrArg (fun z : Q.B →₀ ℝ => z t) (hf t ht)
    have ref : grp Q (Q.cs.simple t) y = y - (2 * F25.CoxeterMatrix.geometricForm Q.M (F25.simpleRoot t) y) • simpleRoot t :=
      F20.Glue.geometricRepresentation_simple_apply Q.cs t y
    change (grp Q (Q.cs.simple t) y) t = y t at eq1
    rw [ref] at eq1
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,simpleRoot,Finsupp.single_eq_same,mul_one] at eq1
    linarith
  have hd : weight Q j ∈ F25.closedChamberOn Q.M M := by
    apply (F25.Glue.mem_closedChamberOn_iff _ _).mpr
    intro t ht
    have hp := weight_pair Q j t
    split at hp <;> linarith
  have hneg : ¬ 0 ≤ F25.CoxeterMatrix.geometricForm Q.M (F25.simpleRoot i) y := by
    intro hp
    have hy : y ∈ F25.closedChamberOn Q.M M := by
      apply (F25.Glue.mem_closedChamberOn_iff _ _).mpr
      rintro t (rfl|ht)
      · exact hp
      · exact (hz t ht).ge
    have eq1 : y = weight Q j := F25.PFD.pfd_unique Q.cs hd hk hy
    have eq2 := hz j hj
    rw [eq1] at eq2
    have pos := weight_pair Q j j
    simp at pos
    linarith
  have hy : -y ∈ F25.closedChamberOn Q.M M := by
    apply (F25.Glue.mem_closedChamberOn_iff _ _).mpr
    rintro t (rfl|ht)
    · rw [map_neg]; linarith
    · rw [map_neg,hz t ht,neg_zero]
  have hb : -grp Q a (weight Q j) ∈ F25.closedChamberOn Q.M M := by
    apply (F25.Glue.mem_closedChamberOn_iff _ _).mpr
    intro t ht
    rw [map_neg]
    exact neg_nonneg.mpr (F25.PFD.pfd_longest Q.cs ha hd ht)
  have he : grp Q (a*k⁻¹) (-y) = -grp Q a (weight Q j) := by
    rw [map_neg,grp_mul]
    simp only [y,grp,Representation.inv_self_apply]
  have hb' := F25.PFD.pfd_unique Q.cs hy (Subgroup.mul_mem _ ha.1 (Subgroup.inv_mem _ hk)) (he.symm ▸ hb)
  change grp Q (a*k⁻¹) (-y) = -y at hb'
  rw [he] at hb'
  have hay : grp Q a (weight Q j) = y := neg_injective hb'
  have hspec := (F7.opp_spec Q.cs M inferInstance).1 j (Set.mem_insert_of_mem i hj)
  rcases hspec.1 with hi | ht
  · exact hi
  · exfalso
    have hfix := hf _ ht
    rw [← hay,← grp_mul,← hspec.2,mul_assoc _ a a,haa,mul_one,grp_mul] at hfix
    exact ((simple_weight Q j j).mp ((Representation.apply_bijective
      (F16.CoxeterSystem.geometricRepresentation Q.cs) a).1 hfix)) rfl

def component (Q : CoxFactor) (M : Set Q.B) (i : Q.B) : Set Q.B :=
  {t | ∀ P : Q.B → Prop, P i →
    (∀ a b, a ∈ M → b ∈ M → (F19.coxeterGraph Q.M).Adj a b → P a → P b) → P t}

theorem component_self (Q : CoxFactor) (M : Set Q.B) (i : Q.B) : i ∈ component Q M i :=
  fun _ hi _ => hi

theorem component_sub (Q : CoxFactor) {M : Set Q.B} {i : Q.B} (hi : i ∈ M) : component Q M i ⊆ M :=
  fun _ ht => ht (· ∈ M) hi (fun _ _ _ hb _ _ => hb)

theorem component_step (Q : CoxFactor) {M : Set Q.B} {i a b : Q.B}
    (ha : a ∈ M) (hb : b ∈ M) (hab : (F19.coxeterGraph Q.M).Adj a b)
    (hc : a ∈ component Q M i) : b ∈ component Q M i :=
  fun P h0 step => step a b ha hb hab (hc P h0 step)

theorem along_reachable {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (h : ∀ {a b}, G.Adj a b → P a → P b) {a b : V} (hr : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | cons edge p ih => exact ih (h edge ha)

theorem root_component (Q : CoxFactor) (M : Set Q.B) (i : Q.B) {x : Q.B →₀ ℝ}
    (hx : x ∈ roots Q.cs) (hm : (x.support : Set Q.B) ⊆ M)
    {a : Q.B} (ha : a ∈ x.support) (hc : a ∈ component Q M i) :
    (x.support : Set Q.B) ⊆ component Q M i := by
  intro b hb
  have h := (F19.supp_b Q.cs x hx).preconnected (⟨a,ha⟩ : (x.support : Set Q.B)) ⟨b,hb⟩
  exact along_reachable (P := fun t : (x.support : Set Q.B) => t.val ∈ component Q M i)
    (fun {c d} hcd ht => component_step Q (hm c.property) (hm d.property) hcd ht) h hc

theorem components_orthogonal (Q : CoxFactor) {M : Set Q.B} {i : Q.B} (hi : i ∈ M)
    {x y : Q.B →₀ ℝ} (hx : (x.support : Set Q.B) ⊆ component Q M i)
    (hy : (y.support : Set Q.B) ⊆ M \ component Q M i) :
    F19.CoxeterMatrix.geometricForm Q.M x y = 0 := by
  rw [F19.Glue.form_eq_sum]
  apply Finset.sum_eq_zero
  intro a ha
  apply mul_eq_zero_of_right
  rw [F19.Glue.geometricForm_comm,F19.Glue.form_eq_sum]
  apply Finset.sum_eq_zero
  intro b hb
  apply mul_eq_zero_of_right
  have hca := hx ha
  have hmb := hy hb
  apply F19.Glue.geometricForm_simpleRoot_of_not_adj
  · exact fun e => hmb.2 (e ▸ hca)
  · exact fun e => hmb.2 (component_step Q (component_sub Q hi hca) hmb.1 e.symm hca)

theorem supports_of_simple_images (Q : CoxFactor) (A : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (S : Set Q.B)
    (h : ∀ i ∈ S, ((A (simpleRoot i)).support : Set Q.B) ⊆ S) :
    ∀ x ∈ Finsupp.supported ℝ ℝ S, A x ∈ Finsupp.supported ℝ ℝ S := by
  change Finsupp.supported ℝ ℝ S ≤ Submodule.comap A (Finsupp.supported ℝ ℝ S)
  conv_lhs => rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change A (simpleRoot i) ∈ Finsupp.supported ℝ ℝ S
  exact (Finsupp.mem_supported ℝ _).mpr (h i hi)

theorem chart_component (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (hd : IsColDiag Q δ)
    (a : Q.G) (s : ℝ) (hs : s*s=1) (T : Set Q.B) (i : Q.B) (hi : i ∉ T)
    (hc : ∀ t ∉ T, ∀ x, chart Q u δ a x t = s*x t) :
    ∀ x ∈ Finsupp.supported ℝ ℝ (component Q (insert i T) i),
      chart Q u δ a x ∈ Finsupp.supported ℝ ℝ (component Q (insert i T) i) := by
  classical
  let A := chart Q u δ a
  let M := insert i T
  let C := component Q M i
  let z := fun t => A (simpleRoot t)
  have ht0 : i ∈ M := Set.mem_insert _ _
  have hroot (t) : z t ∈ roots Q.cs := chart_root Q u δ hd a _ ⟨1,t,by simp [grp]⟩
  have hM (t) (ht : t ∈ M) : ((z t).support : Set Q.B) ⊆ M := by
    intro p hp
    by_contra hn
    have hnt : p ∉ T := fun h => hn (Set.mem_insert_of_mem i h)
    have hne : t ≠ p := fun e => hn (e ▸ ht)
    have hz := hc p hnt (simpleRoot t)
    exact (Finsupp.mem_support_iff.mp hp) (by simpa [z,A,simpleRoot,hne] using hz)
  have hbase : ((z i).support : Set Q.B) ⊆ C := by
    apply root_component Q M i (hroot _) (hM _ ht0) (a := i) _ (component_self Q M i)
    apply Finsupp.mem_support_iff.mpr
    have eqn := hc i hi (simpleRoot i)
    change z i i ≠ 0
    change z i i = _ at eqn
    simp [simpleRoot] at eqn
    rw [eqn]
    intro h; rw [h] at hs; norm_num at hs
  apply supports_of_simple_images
  intro t ht
  apply ht (fun b => ((z b).support : Set Q.B) ⊆ C) hbase
  intro b c hb hm hbc hS
  by_contra hn
  have hD : ((z c).support : Set Q.B) ⊆ M \ C := by
    intro p hp
    exact ⟨hM c hm hp,fun h => hn (root_component Q M i (hroot _) (hM c hm) hp h)⟩
  have hzero := components_orthogonal Q ht0 hS hD
  have hform := chart_form Q u δ hd a (simpleRoot b) (simpleRoot c)
  change F19.CoxeterMatrix.geometricForm Q.M (z b) (z c) =
    F19.CoxeterMatrix.geometricForm Q.M (F19.simpleRoot b) (F19.simpleRoot c) at hform
  rw [hzero] at hform
  have hh := F19.Glue.coxeterGraph_adj_iff.mp hbc
  linarith [F19.Glue.geometricForm_simpleRoot_le_neg_half hh.1 hh.2]

theorem simple_supported (Q : CoxFactor) {S : Set Q.B} {i : Q.B} (hi : i ∈ S) :
    simpleRoot i ∈ Finsupp.supported ℝ ℝ S := by
  apply (Finsupp.mem_supported' _ _).mpr
  intro t ht
  have h : i ≠ t := fun e => ht (e ▸ hi)
  simp [simpleRoot,h]

theorem outside_fixes_component (Q : CoxFactor) {M : Set Q.B} {i t : Q.B}
    (hi : i ∈ M) (ht : t ∈ M) (hnt : t ∉ component Q M i) {x : Q.B →₀ ℝ}
    (hx : x ∈ Finsupp.supported ℝ ℝ (component Q M i)) : grp Q (Q.cs.simple t) x = x := by
  have ht' := simple_supported Q (S := M \ component Q M i) (i := t) ⟨ht,hnt⟩
  have orth := components_orthogonal Q hi ((Finsupp.mem_supported _ _).mp hx)
    ((Finsupp.mem_supported _ _).mp ht')
  have hzero : F19.CoxeterMatrix.geometricForm Q.M (F19.simpleRoot t) x = 0 :=
    (F19.Glue.geometricForm_comm _ _).trans orth
  have ref : grp Q (Q.cs.simple t) x = x -
      (2 * F19.CoxeterMatrix.geometricForm Q.M (F19.simpleRoot t) x) • simpleRoot t :=
    F20.Glue.geometricRepresentation_simple_apply Q.cs t x
  rw [ref,hzero,mul_zero,zero_smul,sub_zero]

theorem group_component (Q : CoxFactor) {M : Set Q.B} {i : Q.B} (hi : i ∈ M)
    {g : Q.G} (hg : g ∈ F7.parabolic Q.cs M) {x : Q.B →₀ ℝ}
    (hx : x ∈ Finsupp.supported ℝ ℝ (component Q M i)) :
    grp Q g x ∈ Finsupp.supported ℝ ℝ (component Q M i) := by
  let S := Finsupp.supported ℝ ℝ (component Q M i)
  let P := fun g : Q.G => ∀ z ∈ S, grp Q g z ∈ S
  have mulP {g h : Q.G} (p : P g) (q : P h) : P (g*h) := fun z hz => grp_mul Q g h z ▸ p _ (q z hz)
  have hg' : P g ∧ P g⁻¹ := by
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨t,ht,rfl⟩ := ha
      have h : P (Q.cs.simple t) := by
        intro z hz
        by_cases hc : t ∈ component Q M i
        · have ref : grp Q (Q.cs.simple t) z = z -
              (2 * F19.CoxeterMatrix.geometricForm Q.M (F19.simpleRoot t) z) • simpleRoot t :=
            F20.Glue.geometricRepresentation_simple_apply Q.cs t z
          rw [ref]
          exact S.sub_mem hz (S.smul_mem _ (simple_supported Q hc))
        · rw [outside_fixes_component Q hi ht hc hz]
          exact hz
      exact ⟨h,by simpa using h⟩
    | one =>
      have h : P 1 := fun z hz => by simpa [grp] using hz
      exact ⟨h,by simpa using h⟩
    | mul a b _ _ ha hb => exact ⟨mulP ha.1 hb.1,by simpa using mulP hb.2 ha.2⟩
    | inv a _ ha => exact ⟨ha.2,by simpa using ha.1⟩
  exact hg'.1 _ hx

theorem opposition_component (Q : CoxFactor) {M : Set Q.B} {i t : Q.B}
    (hi : i ∈ M) (ht : t ∈ component Q M i) : F7.opp Q.cs M t ∈ component Q M i := by
  let a := F7.longest Q.cs M
  have hlong := F7.longest_spec Q.cs M inferInstance
  have haa : a*a=1 := hlong.2.2.2.2.1
  have ha : a ∈ F7.parabolic Q.cs M := hlong.1
  have hspec := (F7.opp_spec Q.cs M inferInstance).1 t (component_sub Q hi ht)
  by_contra hn
  have hz := outside_fixes_component Q hi hspec.1 hn
    (group_component Q hi ha (simple_supported Q ht))
  rw [← grp_mul,← hspec.2,mul_assoc _ a a,haa,mul_one,grp_mul] at hz
  have hfix := (Representation.apply_bijective (F16.CoxeterSystem.geometricRepresentation Q.cs) a).1 hz
  change grp Q (Q.cs.simple t) (simpleRoot t) = simpleRoot t at hfix
  have ref : grp Q (Q.cs.simple t) (simpleRoot t) = simpleRoot t -
      (2 * F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot t) (F20.simpleRoot t)) • simpleRoot t :=
    F20.Glue.geometricRepresentation_simple_apply Q.cs t _
  rw [ref,F20.Glue.geometricForm_simpleRoot_self] at hfix
  have h := congrArg (fun z : Q.B →₀ ℝ => z t) hfix
  norm_num [simpleRoot] at h

theorem descent_outside (Q : CoxFactor) (L : Set Q.B) (w x : Q.G) (hw : adapted Q L w) (hx : adapted Q L x)
    {i j : Q.B} (hsub : transportedTypes Q L x ⊆ insert i (transportedTypes Q L w))
    (hj : j ∈ transportedTypes Q L w) (hnj : j ∉ transportedTypes Q L x) : i ∉ transportedTypes Q L w := by
  classical
  intro hi
  rw [Set.insert_eq_of_mem hi] at hsub
  have card := Fintype.card_congr ((transportEquiv Q L w hw).symm.trans (transportEquiv Q L x hx))
  have hle : (transportedTypes Q L x).toFinset ⊆ (transportedTypes Q L w).toFinset :=
    fun t ht => Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp ht))
  have heq := Finset.eq_of_subset_of_card_le hle (by simpa [Set.toFinset_card] using card.le)
  exact hnj (Set.mem_toFinset.mp (heq ▸ Set.mem_toFinset.mpr hj))

theorem chart_no_sign_on_types (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (s : ℝ)
    (hs : s*s=1) (ht : FixTriv Q u δ (-s)) (v : Q.G) (L : Set Q.B)
    (hflat : ∀ x, pLin Q u δ x = s • x ↔ ∀ k ∈ parabolic Q.cs L, grp Q k (grp Q v x) = grp Q v x)
    (w : Q.G) {z : Q.B →₀ ℝ} (hz : (z.support : Set Q.B) ⊆ transportedTypes Q L w)
    (r : ℝ) (hr : r*r=1) (he : chart Q u δ (v⁻¹*w) z = r • z) : z=0 := by
  let a := v⁻¹*w
  have hy := (chart_eigen Q u δ a r z).mp he
  by_cases h : r=s
  · subst r
    have hfix := (hflat _).mp hy
    change ∀ k ∈ _, grp Q k (grp Q v (grp Q (v⁻¹*w) z)) = grp Q v (grp Q (v⁻¹*w) z) at hfix
    rw [← grp_mul Q v (v⁻¹*w),mul_inv_cancel_left] at hfix
    have orth (t) (htz : t ∈ z.support) : F19.CoxeterMatrix.geometricForm Q.M (F19.simpleRoot t) z = 0 := by
      obtain ⟨l,hl,heq⟩ := hz htz
      have eq1 := hfix (Q.cs.simple l) (F2.CoxLinks.simple_mem_parabolic Q.cs hl)
      rw [← grp_mul,heq,grp_mul] at eq1
      have eq2 := (Representation.apply_bijective (F16.CoxeterSystem.geometricRepresentation Q.cs) w).1 eq1
      change grp Q (Q.cs.simple t) z = z at eq2
      have ref : grp Q (Q.cs.simple t) z = z - (2 * F19.CoxeterMatrix.geometricForm Q.M (F19.simpleRoot t) z) • simpleRoot t :=
        F20.Glue.geometricRepresentation_simple_apply Q.cs t z
      have eq3 := congrArg (fun x : Q.B →₀ ℝ => x t) (ref.symm.trans eq2)
      change (z - _ • simpleRoot t) t = z t at eq3
      simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,simpleRoot,Finsupp.single_eq_same,mul_one] at eq3
      linarith
    by_contra hn
    have hp := F19.Glue.geometricForm_pos Q.cs z hn
    rw [F19.Glue.form_eq_sum] at hp
    have H : (∑ t ∈ z.support, z t * F19.CoxeterMatrix.geometricForm Q.M (F19.simpleRoot t) z) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [orth t ht,mul_zero]
    linarith
  · have hneg : r = -s := by rcases mul_self_eq_one_iff.mp hs with h1|h1 <;> rcases mul_self_eq_one_iff.mp hr with h2|h2 <;> grind
    rw [hneg] at hy
    have hh := ht _ hy
    exact (Representation.apply_bijective (F16.CoxeterSystem.geometricRepresentation Q.cs) a).1 (hh.trans (map_zero _).symm)

theorem even_supported (Q : CoxFactor) (S : Set Q.B) [Fintype S]
    (A : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
    (hA : ∀ x ∈ Finsupp.supported ℝ ℝ S, A x ∈ Finsupp.supported ℝ ℝ S)
    (hform : ∀ x y, F19.CoxeterMatrix.geometricForm Q.M (A x) (A y) = F19.CoxeterMatrix.geometricForm Q.M x y)
    (hzero : ∀ x ∈ Finsupp.supported ℝ ℝ S, ∀ r : ℝ, r*r=1 → A x = r • x → x=0) : Even (Fintype.card S) := by
  classical
  let E := ↥(Finsupp.supported ℝ ℝ S)
  let g : E →ₗ[ℝ] E := A.restrict hA
  let B := F19.CoxeterMatrix.geometricForm Q.M
  have hcard : Module.finrank ℝ E = Fintype.card S :=
    (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) S).finrank_eq.trans (Module.finrank_finsupp_self ℝ)
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => B x.val y.val
      conj_inner_symm := fun x y => by
        change (starRingEnd ℝ) (B y.val x.val) = B x.val y.val
        rw [conj_trivial]
        exact F19.Glue.geometricForm_comm _ _
      re_inner_nonneg := fun x => by
        change 0 ≤ RCLike.re (B x.val x.val)
        rw [RCLike.re_to_real]
        by_cases h : x.val=0
        · simp [h]
        · exact (F19.Glue.geometricForm_pos Q.cs _ h).le
      add_left := fun x y z => LinearMap.map_add₂ B x.val y.val z.val
      smul_left := fun x y r => by
        change B (r • x.val) y.val = (starRingEnd ℝ) r * B x.val y.val
        rw [conj_trivial]
        exact LinearMap.map_smul₂ B r x.val y.val
      definite := fun x hx => by
        apply Subtype.ext
        by_contra h
        exact (F19.Glue.geometricForm_pos Q.cs x.val h).ne' hx }
  let iN : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℝ E _ _ _ core
  let iI : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  let f : E →ₗᵢ[ℝ] E := LinearMap.isometryOfInner g (fun x y => hform x.val y.val)
  have hp : LinearMap.ker (f.toLinearMap - LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact hzero x.val x.property 1 (by norm_num) (by
      rw [one_smul]; exact congrArg Subtype.val (sub_eq_zero.mp hx))
  have hn : LinearMap.ker (f.toLinearMap + LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact hzero x.val x.property (-1) (by norm_num) (by
      rw [neg_one_smul]; exact congrArg Subtype.val (eq_neg_of_add_eq_zero_left hx))
  have h := F7.parity_finrank_ker f
  rw [hp,hn,finrank_bot,Nat.cast_zero,sub_zero,sub_zero,hcard] at h
  obtain ⟨k,hk⟩ := h
  exact ⟨k.toNat,by omega⟩

theorem component_odd (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (s : ℝ)
    (hs : s*s=1) (ht : FixTriv Q u δ (-s)) (v : Q.G) (L : Set Q.B)
    (hflat : ∀ x, pLin Q u δ x = s • x ↔ ∀ k ∈ parabolic Q.cs L, grp Q k (grp Q v x) = grp Q v x)
    (w : Q.G) (hw : adapted Q L w) (i : Q.B) (hi : i ∉ transportedTypes Q L w) :
    Odd (Nat.card (component Q (insert i (transportedTypes Q L w)) i)) := by
  classical
  let T := transportedTypes Q L w
  let C := component Q (insert i T) i
  let S := C ∩ T
  let a := v⁻¹*w
  let A := chart Q u δ a
  have hc (t) (hnt : t ∉ T) (x : Q.B →₀ ℝ) : A x t = s*x t :=
    chart_coord_outside Q u δ hδ a s hs (chart_flat_outside Q u δ s v L hflat w hw t hnt) x
  have stable : ∀ x ∈ Finsupp.supported ℝ ℝ S, A x ∈ Finsupp.supported ℝ ℝ S := by
    intro x hx
    have hxS := (Finsupp.mem_supported _ _).mp hx
    have hC : (x.support : Set Q.B) ⊆ C := fun t h => (hxS h).1
    have hAC := (Finsupp.mem_supported _ _).mp
      (chart_component Q u δ hδ a s hs T i hi hc x ((Finsupp.mem_supported _ _).mpr hC))
    apply (Finsupp.mem_supported _ _).mpr
    intro t hat
    refine ⟨hAC hat,?_⟩
    by_contra hn
    have hz : x t = 0 := by
      by_contra h
      exact hn (hxS (Finsupp.mem_support_iff.mpr h)).2
    exact Finsupp.mem_support_iff.mp hat ((hc t hn x).trans (by rw [hz,mul_zero]))
  have hev := even_supported Q S A stable (chart_form Q u δ hδ a) (by
    intro x hx r hr hrx
    exact chart_no_sign_on_types Q u δ s hs ht v L hflat w
      (fun t h => ((Finsupp.mem_supported _ _).mp hx h).2) r hr hrx)
  have hcard : S.toFinset = C.toFinset.erase i := by
    ext t
    simp only [Set.mem_toFinset, Finset.mem_erase,Set.mem_inter_iff,S]
    constructor
    · rintro ⟨hC,hT⟩; exact ⟨fun e => hi (e ▸ hT),hC⟩
    · rintro ⟨hne,hC⟩
      exact ⟨hC,((component_sub Q (Set.mem_insert i T) hC).resolve_left hne)⟩
  have hc0 : i ∈ C.toFinset := Set.mem_toFinset.mpr (component_self Q _ i)
  have hn := Finset.card_erase_add_one hc0
  rw [← hcard,Set.toFinset_card,Set.toFinset_card] at hn
  change Odd (Nat.card C)
  rw [Nat.card_eq_fintype_card, ← hn]
  exact hev.add_one

theorem same_colour_entry (Q : CoxFactor) {i j : Q.B} (hn : i ≠ j)
    (he : Q.chi.colour i = Q.chi.colour j) : Q.M i j = 2 := by
  let si := Q.cs.simple i
  let sj := Q.cs.simple j
  let ai : Q.B →₀ ℝ := simpleRoot i
  let aj : Q.B →₀ ℝ := simpleRoot j
  let B := F16.CoxeterMatrix.geometricForm Q.M
  have ref (k : Q.B) (x) : grp Q (Q.cs.simple k) x = x - (2 * B (simpleRoot k) x) • simpleRoot k :=
    F20.Glue.geometricRepresentation_simple_apply Q.cs k x
  have hii : grp Q si ai = -ai := by
    rw [ref,show B (simpleRoot i) ai = 1 from F20.Glue.geometricForm_simpleRoot_self i]
    simp [ai,two_smul]
  have hcomm : si * sj = sj * si := Q.chi.comm i j he
  have hv : grp Q si (grp Q sj ai) = -grp Q sj ai := by
    calc grp Q si (grp Q sj ai) = grp Q (si*sj) ai :=
            (DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) si sj) _).symm
         _ = grp Q sj (grp Q si ai) := by rw [hcomm]; exact DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) sj si) _
         _ = _ := by rw [hii,map_neg]
  let z := grp Q sj ai
  change grp Q (Q.cs.simple i) z = -z at hv
  rw [ref] at hv
  have hc := congrArg (fun x : Q.B →₀ ℝ => x j) hv
  change z j - (2 * B _ z) * (simpleRoot i) j = -(z j) at hc
  simp [simpleRoot,hn] at hc
  have hz : z j = 0 := by linarith
  change (grp Q (Q.cs.simple j) ai) j = 0 at hz
  rw [ref] at hz
  have horth : B aj ai = 0 := by simpa [aj,ai,simpleRoot,hn] using hz
  have hcos : Real.cos (Real.pi / (Q.M i j : ℝ)) = 0 := by
    have horth' : F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) (F20.simpleRoot j) = 0 :=
      (F20.Glue.geometricForm_comm _ _).trans horth
    simpa [F20.Glue.geometricForm_simpleRoot_simpleRoot] using horth'
  have hpos : 0 < Q.M i j := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    simp [hz] at hcos
  have hle : (1 : ℝ) ≤ Q.M i j := by exact_mod_cast hpos
  have harg := Real.arccos_cos (x := Real.pi / (Q.M i j : ℝ)) (by positivity)
    (div_le_self Real.pi_pos.le hle)
  rw [hcos,Real.arccos_zero] at harg
  have hne : (Q.M i j : ℝ) ≠ 0 := by positivity
  field_simp at harg
  exact_mod_cast harg

theorem opposition_colour (Q : CoxFactor) (M : Set Q.B) (i : Q.B)
    (hi : i ∈ M) (hodd : Odd (Nat.card (component Q M i))) :
    Q.chi.colour (F7.opp Q.cs M i) = Q.chi.colour i := by
  classical
  let C := component Q M i
  let f := F7.opp Q.cs M
  let c := Q.chi.colour
  have spec := F7.opp_spec Q.cs M inferInstance
  have hc {a b : Q.B} (h : (F19.coxeterGraph Q.M).Adj a b) : c a ≠ c b := by
    have hh := F19.Glue.coxeterGraph_adj_iff.mp h
    exact fun eq => hh.2 (same_colour_entry Q hh.1 eq)
  have hop {a b : Q.B} (ha : a ∈ M) (hb : b ∈ M) (e : (F19.coxeterGraph Q.M).Adj a b) :
      (F19.coxeterGraph Q.M).Adj (f a) (f b) := by
    have hh := F19.Glue.coxeterGraph_adj_iff.mp e
    apply F19.Glue.coxeterGraph_adj_iff.mpr
    constructor
    · intro h
      exact hh.1 ((spec.2.1 a ha).symm.trans ((congrArg f h).trans (spec.2.1 b hb)))
    · rw [spec.2.2 a ha b hb]
      exact hh.2
  by_contra hn
  have flip (t) (ht : t ∈ C) : c (f t) ≠ c t := by
    apply ht (fun b => c (f b) ≠ c b) hn
    intro a b ha hb e h
    have hn1 := hc e
    have hn2 := hc (hop ha hb e)
    cases h1 : c a <;> cases h2 : c b <;> cases h3 : c (f a) <;> cases h4 : c (f b) <;>
      simp_all only [ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,not_true_eq_false]
  let o (x : C) : C := ⟨f x.val,opposition_component Q hi x.property⟩
  have hoo (x : C) : o (o x) = x := Subtype.ext (spec.2.1 _ (component_sub Q hi x.property))
  let p := fun x : C => c x.val = true
  have hflip (x : C) : p (o x) ↔ ¬ p x := by
    have h := flip x.val x.property
    change c (f x.val) = true ↔ ¬ c x.val = true
    cases h1 : c x.val <;> cases h2 : c (f x.val) <;> simp_all
  let equiv : {x : C // p x} ≃ {x : C // ¬ p x} :=
    { toFun := fun x => ⟨o x.val,fun h => (hflip x.val).mp h x.property⟩
      invFun := fun x => ⟨o x.val,(hflip x.val).mpr x.property⟩
      left_inv := fun x => Subtype.ext (hoo _)
      right_inv := fun x => Subtype.ext (hoo _) }
  have hn := Fintype.card_congr equiv
  have hsum := Fintype.card_subtype_compl p
  change Odd (Nat.card C) at hodd
  rw [Nat.card_eq_fintype_card] at hodd
  have hle := Fintype.card_subtype_le p
  obtain ⟨d,hd⟩ := hodd
  omega

theorem exchange_colour (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (s : ℝ)
    (hs : s*s=1) (ht : FixTriv Q u δ (-s)) (v : Q.G) (L : Set Q.B)
    (hflat : ∀ x, pLin Q u δ x = s • x ↔ ∀ k ∈ parabolic Q.cs L, grp Q k (grp Q v x) = grp Q v x)
    (w k : Q.G) (hw : adapted Q L w) (hx : adapted Q L (w*k)) (i j : Q.B)
    (hk : k ∈ F2.parabolic Q.cs (insert i (transportedTypes Q L w)))
    (hsub : transportedTypes Q L (w*k) ⊆ insert i (transportedTypes Q L w))
    (hj : j ∈ transportedTypes Q L w) (hnj : j ∉ transportedTypes Q L (w*k)) : Q.chi.colour j = Q.chi.colour i := by
  let M := insert i (transportedTypes Q L w)
  have hi := descent_outside Q L w (w*k) hw hx hsub hj hnj
  have hpar := component_odd Q u δ hδ s hs ht v L hflat w hw i hi
  have hcol := opposition_colour Q M i (Set.mem_insert _ _) hpar
  have he : F7.opp Q.cs M j = i := exchange_opposition Q L w k i j hk hx hj hnj
  have hback := (F7.opp_spec Q.cs M inferInstance).2.1 j (Set.mem_insert_of_mem i hj)
  rw [he] at hback
  rwa [hback] at hcol

theorem restricted_vanishing (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (hd : δ*δ=1) (hswap : IsEndSwap Q δ)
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

end U16Aux

theorem unitProof_EndSwap_Ext : EndSwap_Ext := by
  intro Q F u δ hδ hd hswap hnot
  have transfer (s : ℝ) (hs : s*s=1) (ht : FixTriv Q u δ (-s)) :=
    (U16Aux.restricted_faces_iff Q F u δ hδ hd s hs ht).mpr
      (U16Aux.restricted_vanishing Q F u δ hδ hd hswap s hs ht)
  by_cases hn : FixTriv Q u δ (-1)
  · exact transfer 1 (by norm_num) hn
  · have hp : FixTriv Q u δ 1 := by
      by_contra h
      exact hnot ⟨h,hn⟩
    exact transfer (-1) (by norm_num) (by simpa using hp)

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U17Aux

/-- Group automorphism lifting a colour-preserving diagram automorphism `δ`. -/
noncomputable def dGrp (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ) : Q.G →* Q.G :=
  (F49.BaseApi.exists_lift Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm)).choose

theorem dGrp_simple (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ) (i : Q.B) :
    dGrp Q δ hcol (Q.cs.simple i) = Q.cs.simple (δ i) :=
  (F49.BaseApi.exists_lift Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm)).choose_spec i

theorem perm_inv_apply {α : Type*} (δ : Equiv.Perm α) (hinv : δ * δ = 1) (i : α) :
    δ (δ i) = i := by
  have h := Equiv.Perm.ext_iff.mp hinv i
  simpa [Equiv.Perm.mul_apply] using h

theorem dlin_dlin (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hinv : δ * δ = 1) (x : Q.B →₀ ℝ) :
    dlin Q δ (dlin Q δ x) = x := by
  simp only [dlin, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  have hcomp : δ ∘ δ = id := funext (perm_inv_apply δ hinv)
  rw [hcomp, Finsupp.mapDomain_id]

theorem grp_dGrp_dlin (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (w : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (dGrp Q δ hcol w) (dlin Q δ x) = dlin Q δ (grp Q w x) := by
  simp only [grp, dlin, Finsupp.lmapDomain_apply]
  exact F49.BaseApi.transport_apply Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm)
    (dGrp Q δ hcol) (dGrp_simple Q δ hcol) w x

theorem form_dlin_simple (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (i : Q.B) (x : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) (dlin Q δ x) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x := by
  simp only [dlin, Finsupp.lmapDomain_apply]
  exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) i x

theorem pLin_conj (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (u t : Q.G) (x : Q.B →₀ ℝ) :
    pLin Q (t⁻¹ * u * dGrp Q δ hcol t) δ x =
      grp Q t⁻¹ (pLin Q u δ (grp Q t x)) := by
  simp only [pLin, LinearMap.comp_apply, grp]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  congr 1
  congr 1
  exact grp_dGrp_dlin Q δ hcol t x

theorem mixed_conj (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (u t : Q.G) (hmix : Mixed Q u δ) :
    Mixed Q (t⁻¹ * u * dGrp Q δ hcol t) δ := by
  have hrel : ∀ (s : ℝ) (x : Q.B →₀ ℝ),
      pLin Q (t⁻¹ * u * dGrp Q δ hcol t) δ x = s • x ↔
        pLin Q u δ (grp Q t x) = s • (grp Q t x) := by
    intro s x
    rw [pLin_conj Q δ hcol u t x]
    constructor
    · intro h
      have h' := congrArg (grp Q t) h
      simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply, map_smul] using h'
    · intro h
      have h' := congrArg (grp Q t⁻¹) h
      simpa [grp, F16.Glue.geometricRepresentation_inv_apply_apply, map_smul] using h'
  refine ⟨?_, ?_⟩
  · intro htriv
    apply hmix.1
    intro y hy
    have h0 : grp Q t⁻¹ y = 0 := htriv (grp Q t⁻¹ y) ((hrel 1 (grp Q t⁻¹ y)).2 (by
      simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply] using hy))
    have h1 := congrArg (grp Q t) h0
    simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply] using h1
  · intro htriv
    apply hmix.2
    intro y hy
    have h0 : grp Q t⁻¹ y = 0 := htriv (grp Q t⁻¹ y) ((hrel (-1) (grp Q t⁻¹ y)).2 (by
      simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply] using hy))
    have h1 := congrArg (grp Q t) h0
    simpa [grp, F16.Glue.geometricRepresentation_apply_inv_apply] using h1

theorem exists_twisted_nf (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) :
    ∃ (t : Q.G) (L : Finset Q.B), IsNF Q L (t⁻¹ * u * dGrp Q δ hcol t) δ := by
  classical
  let E : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (pLin Q u δ - LinearMap.id)
  obtain ⟨y, hyE, hygen⟩ := F49.OptStab.exists_generic Q.cs E
  have hy_fix : pLin Q u δ y = y := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hyE
    exact hyE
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
  refine ⟨t, L, ?_, hu'_para, ?_⟩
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
        have hfix_tx := hygen (t * Q.cs.simple i * t⁻¹) hrefl hfix_y (grp Q t x) hxE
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

theorem prod_dlin (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (b : Bool) (v : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod b) (dlin Q δ v) = dlin Q δ (grp Q (Q.chi.prod b) v) := by
  simp only [grp, F49.BaseApi.prod_apply16, map_sub, map_sum, map_smul]
  congr 1
  refine Finset.sum_bij (fun i _ => δ.symm i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hcol.2 (δ.symm i), δ.apply_symm_apply]
    exact hi.2
  · intro i _ j _ h
    exact δ.symm.injective h
  · intro i hi
    refine ⟨δ i, ?_, δ.symm_apply_apply i⟩
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by rw [hcol.2, hi.2]⟩
  · intro i _
    congr 1
    · congr 1
      have hsr : simpleRoot i = simpleRoot (δ (δ.symm i)) := by rw [δ.apply_symm_apply]
      conv_lhs => rw [hsr]
      exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) (δ.symm i) v
    · have hsr : dlin Q δ (simpleRoot (δ.symm i)) = simpleRoot i := by
        simp [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single]
      exact hsr.symm

theorem dlin_xv (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ) (a : Q.B →₀ ℝ) :
    dlin Q δ (xv Q.chi a) = xv Q.chi (dlin Q δ a) := by
  symm
  rw [F49.BaseApi.xv_eq_iff16 Q.cs Q.chi]
  have hc : grp Q (Q.chi.prod true * Q.chi.prod false) (dlin Q δ (xv Q.chi a)) =
      dlin Q δ (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) := by
    simp only [grp, map_mul, Module.End.mul_apply]
    change grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (dlin Q δ (xv Q.chi a))) =
      dlin Q δ (grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (xv Q.chi a)))
    rw [prod_dlin Q δ hcol false, prod_dlin Q δ hcol true]
  have hxv : xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a :=
    (F49.BaseApi.xv_eq_iff16 Q.cs Q.chi a (xv Q.chi a)).mp rfl
  change dlin Q δ (xv Q.chi a) - grp Q (Q.chi.prod true * Q.chi.prod false) (dlin Q δ (xv Q.chi a)) =
    dlin Q δ a
  rw [hc, ← LinearMap.map_sub, hxv]

theorem dact_mem_verts (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    dact δ v ∈ verts (cpf Q.cs Q.chi) := by
  have hv_sing : {v} ∈ cpf Q.cs Q.chi := by
    unfold verts at hv
    exact (Finset.mem_filter.mp hv).2
  obtain ⟨ha, w, hw⟩ := (F16.singleton_mem_cpf Q.cs Q.chi v).mp hv_sing
  have ha' : Finsupp.mapDomain δ v.root ∈ aPos Q.cs :=
    F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm) v.root ha
  have hw' : (dact δ v).pt =
      F16.CoxeterSystem.geometricRepresentation Q.cs (dGrp Q δ hcol w) (xv Q.chi (dact δ v).root) := by
    change dlin Q δ v.pt = grp Q (dGrp Q δ hcol w) (xv Q.chi (dlin Q δ v.root))
    rw [hw]
    change dlin Q δ (grp Q w (xv Q.chi v.root)) = grp Q (dGrp Q δ hcol w) (xv Q.chi (dlin Q δ v.root))
    rw [← grp_dGrp_dlin Q δ hcol w (xv Q.chi v.root), dlin_xv Q δ hcol v.root]
  have hsing' : {dact δ v} ∈ cpf Q.cs Q.chi :=
    (F16.singleton_mem_cpf Q.cs Q.chi (dact δ v)).mpr ⟨ha', dGrp Q δ hcol w, hw'⟩
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨{dact δ v}, hsing', Finset.mem_singleton_self _⟩, hsing'⟩

theorem act_mem_verts (Q : CoxFactor) (w : Q.G) (v : CPFVtx Q.B)
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs w v ∈ verts (cpf Q.cs Q.chi) := by
  have hv_sing : {v} ∈ cpf Q.cs Q.chi := by
    unfold verts at hv
    exact (Finset.mem_filter.mp hv).2
  have hsing' : {act Q.cs w v} ∈ cpf Q.cs Q.chi := by
    simpa [Finset.image_singleton] using F16.act_mem_cpf Q.cs Q.chi {v} hv_sing w
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨{act Q.cs w v}, hsing', Finset.mem_singleton_self _⟩, hsing'⟩

theorem act_pieceT_conj (Q : CoxFactor) (F : F16.Refl) (u t : Q.G) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs t (pieceT Q (some F) (t⁻¹ * u * dGrp Q δ hcol t) δ v) =
      pieceT Q (some F) u δ (act Q.cs t v) := by
  have hdv : dact δ v ∈ verts (cpf Q.cs Q.chi) := dact_mem_verts Q δ hcol v hv
  have hadv : act Q.cs (t⁻¹ * u * dGrp Q δ hcol t) (dact δ v) ∈ verts (cpf Q.cs Q.chi) :=
    act_mem_verts Q _ _ hdv
  have hjv := (F44.jvtgt Q F).2.1 t _ hadv
  simp only [pieceT, FxO, Function.comp_apply]
  rw [← hjv]
  congr 1
  have h1 : act Q.cs t (act Q.cs (t⁻¹ * u * dGrp Q δ hcol t) (dact δ v)) =
      act Q.cs u (act Q.cs (dGrp Q δ hcol t) (dact δ v)) := by
    have hmul : t * (t⁻¹ * u * dGrp Q δ hcol t) = u * dGrp Q δ hcol t := by group
    simp only [act, ← F16.Glue.geometricRepresentation_mul_apply, hmul]
  have h2 : act Q.cs (dGrp Q δ hcol t) (dact δ v) = dact δ (act Q.cs t v) := by
    simp only [act, dact]
    congr 1
    exact grp_dGrp_dlin Q δ hcol t v.pt
  rw [h1, h2]

theorem simpIso_orbitC_of_conj {V : Type*} [LinearOrder V]
    (Y : Finset (Finset V)) (hY : IsComplex Y) (T' T : V → V)
    (φ : Equiv.Perm V) (hφ : ∀ s, s ∈ Y ↔ s.image φ ∈ Y)
    (hT : ∀ v ∈ verts Y, φ (T' v) = T (φ v)) :
    SimpIso (orbitC Y T') (orbitC Y T) := by
  classical
  have h_sub_verts : ∀ s ∈ Y, s ⊆ verts Y := by
    intro s hs v hv
    unfold verts
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨s, hs, hv⟩, hY.2 s hs {v} (Finset.singleton_subset_iff.mpr hv)⟩
  have himage_T : ∀ s ⊆ verts Y, (s.image φ).image T = (s.image T').image φ := by
    intro s hs
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v hv => (hT v (hs hv)).symm
  have hatoms : ∀ s, s ∈ atoms Y T' ↔ s.image φ ∈ atoms Y T := by
    intro s
    rw [F16.OrbitApi.mem_atoms_iff, F16.OrbitApi.mem_atoms_iff]
    constructor
    · rintro ⟨hsY, hsne, hsT', hmin⟩
      have hsv := h_sub_verts s hsY
      refine ⟨(hφ s).1 hsY, hsne.image φ, ?_, ?_⟩
      · rw [himage_T s hsv, hsT']
      · intro t' ht'Y ht'sub ht'ne ht'T
        let t : Finset V := t'.image φ.symm
        have ht_im : t.image φ = t' := by
          simp [t, Finset.image_image]
        have htY : t ∈ Y := (hφ t).2 (by rw [ht_im]; exact ht'Y)
        have htsub : t ⊆ s := by
          rw [← Finset.image_subset_image_iff φ.injective, ht_im]
          exact ht'sub
        have htne : t.Nonempty := ht'ne.image _
        have htv := h_sub_verts t htY
        have htT' : t.image T' = t := by
          apply Finset.image_injective φ.injective
          rw [← himage_T t htv, ht_im]
          exact ht'T
        have hts := hmin t htY htsub htne htT'
        rw [← ht_im, hts]
    · rintro ⟨hsY', hsne', hsT, hmin⟩
      have hsY : s ∈ Y := (hφ s).2 hsY'
      have hsv := h_sub_verts s hsY
      refine ⟨hsY, ?_, ?_, ?_⟩
      · obtain ⟨y, hy⟩ := hsne'
        obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
        exact ⟨x, hx⟩
      · apply Finset.image_injective φ.injective
        rw [← himage_T s hsv]
        exact hsT
      · intro t htY htsub htne htT'
        have htv := h_sub_verts t htY
        have ht_eq := hmin (t.image φ) ((hφ t).1 htY) (Finset.image_subset_image htsub)
          (htne.image φ) (by rw [himage_T t htv, htT'])
        exact Finset.image_injective φ.injective ht_eq
  let fAtom : AtomOf V → AtomOf V := fun A => ⟨A.val.image φ⟩
  have hfAtom_mem : ∀ A ∈ verts (orbitC Y T'), fAtom A ∈ verts (orbitC Y T) := by
    intro A hA
    rw [F16.verts_orbitC, Finset.mem_map] at hA ⊢
    obtain ⟨a, ha, rfl⟩ := hA
    exact ⟨a.image φ, (hatoms a).1 ha, rfl⟩
  let gAtom : AtomOf V → AtomOf V := fun B => ⟨B.val.image φ.symm⟩
  have hgAtom_mem : ∀ B ∈ verts (orbitC Y T), gAtom B ∈ verts (orbitC Y T') := by
    intro B hB
    rw [F16.verts_orbitC, Finset.mem_map] at hB ⊢
    obtain ⟨b, hb, rfl⟩ := hB
    have hb_im : (b.image φ.symm).image φ = b := by simp [Finset.image_image]
    refine ⟨b.image φ.symm, (hatoms _).2 (by rw [hb_im]; exact hb), rfl⟩
  let e : verts (orbitC Y T') ≃ verts (orbitC Y T) :=
    { toFun := fun A => ⟨fAtom A.1, hfAtom_mem A.1 A.2⟩
      invFun := fun B => ⟨gAtom B.1, hgAtom_mem B.1 B.2⟩
      left_inv := fun ⟨⟨val⟩, _⟩ => Subtype.ext (congrArg AtomOf.mk (by
        simp [fAtom, Finset.image_image]))
      right_inv := fun ⟨⟨val⟩, _⟩ => Subtype.ext (congrArg AtomOf.mk (by
        simp [gAtom, Finset.image_image])) }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro s hs
    rw [F16.OrbitApi.mem_orbitC_iff] at hs
    rw [F16.verts_orbitC]
    exact hs.1
  · intro t ht
    rw [F16.OrbitApi.mem_orbitC_iff] at ht
    rw [F16.verts_orbitC]
    exact ht.1
  · intro s
    let s1 : Finset (AtomOf V) := s.map (Function.Embedding.subtype (· ∈ verts (orbitC Y T')))
    let s2 : Finset (AtomOf V) :=
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts (orbitC Y T)))
    have hs1_sub : s1 ⊆ verts (orbitC Y T') := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    have hs2_sub : s2 ⊆ verts (orbitC Y T) := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    have hs2_eq : s2 = s1.image fAtom := by
      ext x
      simp only [s2, s1, Finset.mem_map, Finset.mem_image, Function.Embedding.coe_subtype,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨B, ⟨A, hA, rfl⟩, rfl⟩
        exact ⟨A.1, ⟨A, hA, rfl⟩, rfl⟩
      · rintro ⟨x0, ⟨A, hA, rfl⟩, rfl⟩
        exact ⟨e A, ⟨A, hA, rfl⟩, rfl⟩
    have hbiUnion : s2.biUnion AtomOf.val = (s1.biUnion AtomOf.val).image φ := by
      rw [hs2_eq]
      ext v
      constructor
      · intro hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨A, hA, hvA⟩ := hv
        rw [Finset.mem_image] at hA
        obtain ⟨a, ha, rfl⟩ := hA
        change v ∈ a.val.image φ at hvA
        rw [Finset.mem_image] at hvA
        obtain ⟨u, hu, rfl⟩ := hvA
        exact Finset.mem_image_of_mem φ (Finset.mem_biUnion.mpr ⟨a, ha, hu⟩)
      · intro hv
        rw [Finset.mem_image] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        rw [Finset.mem_biUnion] at hu
        obtain ⟨a, ha, hua⟩ := hu
        exact Finset.mem_biUnion.mpr ⟨fAtom a, Finset.mem_image_of_mem fAtom ha, Finset.mem_image_of_mem φ hua⟩
    rw [F16.OrbitApi.mem_orbitC_iff, F16.OrbitApi.mem_orbitC_iff, hbiUnion, ← hφ]
    rw [← F16.verts_orbitC Y T', ← F16.verts_orbitC Y T]
    exact ⟨fun ⟨_, h⟩ => ⟨hs2_sub, h⟩, fun ⟨_, h⟩ => ⟨hs1_sub, h⟩⟩

theorem simpIso_piece_conj (Q : CoxFactor) (F : F16.Refl) (u t : Q.G) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) :
    SimpIso (piece Q (some F) (t⁻¹ * u * dGrp Q δ hcol t) δ) (piece Q (some F) u δ) := by
  let φ : Equiv.Perm (CPFVtx Q.B) :=
    { toFun := act Q.cs t
      invFun := act Q.cs t⁻¹
      left_inv := fun v => by
        cases v with | mk r p =>
          simp [act]
      right_inv := fun v => by
        cases v with | mk r p =>
          simp [act] }
  apply simpIso_orbitC_of_conj (cpf Q.cs Q.chi) (F16.cpf_isComplex Q.cs Q.chi)
    (pieceT Q (some F) (t⁻¹ * u * dGrp Q δ hcol t) δ) (pieceT Q (some F) u δ) φ
  · intro s
    constructor
    · intro hs
      exact F16.act_mem_cpf Q.cs Q.chi s hs t
    · intro hs
      have hback := F16.act_mem_cpf Q.cs Q.chi (s.image φ) hs t⁻¹
      have him : (s.image φ).image (act Q.cs t⁻¹) = s := by
        rw [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := s)]
        exact Finset.image_congr (fun v _ => φ.left_inv v)
      rwa [him] at hback
  · intro v hv
    exact act_pieceT_conj Q F u t δ hcol v hv

end U17Aux

theorem unitProof_NF_Tw : NF_Tw := by
  intro Q F u δ hcol hinv _ hmix
  obtain ⟨t, L, hnf⟩ := U17Aux.exists_twisted_nf Q u δ hcol hinv
  refine ⟨t⁻¹ * u * U17Aux.dGrp Q δ hcol t, L, hnf, ?_, ?_⟩
  · exact U17Aux.mixed_conj Q δ hcol u t hmix
  · exact U17Aux.simpIso_piece_conj Q F u t δ hcol

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U18Aux

section SectionA

theorem perm_inv_apply {α : Type*} (δ : Equiv.Perm α) (hinv : δ * δ = 1) (i : α) :
    δ (δ i) = i := by
  have h := Equiv.Perm.ext_iff.mp hinv i
  simpa [Equiv.Perm.mul_apply] using h

theorem dlin_dlin (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hinv : δ * δ = 1) (x : Q.B →₀ ℝ) :
    dlin Q δ (dlin Q δ x) = x := by
  simp only [dlin, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  have hcomp : δ ∘ δ = id := funext (perm_inv_apply δ hinv)
  rw [hcomp, Finsupp.mapDomain_id]

theorem form_dlin_simple (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (i : Q.B) (x : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) (dlin Q δ x) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x := by
  simp only [dlin, Finsupp.lmapDomain_apply]
  exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) i x

theorem form_dlin_dlin (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (x y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (dlin Q δ x) (dlin Q δ y) =
      F16.CoxeterMatrix.geometricForm Q.M x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single i a =>
    simp only [dlin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have h1 : Finsupp.single (δ i) a = a • Finsupp.single (δ i) (1 : ℝ) :=
      (Finsupp.smul_single_one (a := δ i) (b := a)).symm
    have h2 : Finsupp.single i a = a • Finsupp.single i (1 : ℝ) :=
      (Finsupp.smul_single_one (a := i) (b := a)).symm
    rw [h1, h2, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) i y

theorem finset_sum_apply_f {ι B : Type*} (s : Finset ι) (f : ι → B →₀ ℝ) (k : B) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

theorem grp_conj_apply (Q : CoxFactor) (w : Q.G) (i : Q.B) (v : Q.B →₀ ℝ) :
    grp Q (w * Q.cs.simple i * w⁻¹) v =
      v - (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot i)) v) • grp Q w (simpleRoot i) :=
  F8.geometricRepresentation_conj_apply Q.cs w i v

theorem prod_dlin (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (b : Bool) (v : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod b) (dlin Q δ v) = dlin Q δ (grp Q (Q.chi.prod b) v) := by
  simp only [grp, F49.BaseApi.prod_apply16, map_sub, map_sum, map_smul]
  congr 1
  refine Finset.sum_bij (fun i _ => δ.symm i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hcol.2 (δ.symm i), δ.apply_symm_apply]
    exact hi.2
  · intro i _ j _ h
    exact δ.symm.injective h
  · intro i hi
    refine ⟨δ i, ?_, δ.symm_apply_apply i⟩
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by rw [hcol.2, hi.2]⟩
  · intro i _
    congr 1
    · congr 1
      have hsr : simpleRoot i = simpleRoot (δ (δ.symm i)) := by rw [δ.apply_symm_apply]
      conv_lhs => rw [hsr]
      exact F49.BaseApi.form_mapDomain δ (fun k l => (hcol.1 k l).symm) (δ.symm i) v
    · have hsr : dlin Q δ (simpleRoot (δ.symm i)) = simpleRoot i := by
        simp [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single]
      exact hsr.symm

theorem dlin_xv (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ) (a : Q.B →₀ ℝ) :
    dlin Q δ (xv Q.chi a) = xv Q.chi (dlin Q δ a) := by
  symm
  rw [F49.BaseApi.xv_eq_iff16 Q.cs Q.chi]
  have hc : grp Q (Q.chi.prod true * Q.chi.prod false) (dlin Q δ (xv Q.chi a)) =
      dlin Q δ (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) := by
    simp only [grp, map_mul, Module.End.mul_apply]
    change grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (dlin Q δ (xv Q.chi a))) =
      dlin Q δ (grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (xv Q.chi a)))
    rw [prod_dlin Q δ hcol false, prod_dlin Q δ hcol true]
  have hxv : xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a :=
    (F49.BaseApi.xv_eq_iff16 Q.cs Q.chi a (xv Q.chi a)).mp rfl
  change dlin Q δ (xv Q.chi a) - grp Q (Q.chi.prod true * Q.chi.prod false) (dlin Q δ (xv Q.chi a)) =
    dlin Q δ a
  rw [hc, ← LinearMap.map_sub, hxv]

theorem dlin_lam (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ) (a : Q.B →₀ ℝ) :
    dlin Q δ (lam Q a) = lam Q (dlin Q δ a) := by
  simp only [lam, cw]
  rw [← prod_dlin Q δ hcol false, dlin_xv Q δ hcol a]

theorem dlin_comm_Rphi (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (hinv : δ * δ = 1) (a : Q.B →₀ ℝ) :
    dlin Q δ (Rphi Q.chi a) = Rphi Q.chi (dlin Q δ a) := by
  have hsr : ∀ i : Q.B, dlin Q δ (simpleRoot i) = simpleRoot (δ i) := fun i => by
    simp [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single]
  have hnsr : ∀ i : Q.B, dlin Q δ (-simpleRoot i) = -simpleRoot (δ i) := fun i => by
    rw [map_neg, hsr]
  have h1 : (∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) ↔
      (∃ i, Q.chi.colour i = false ∧ dlin Q δ a = simpleRoot i) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨δ i, by rw [hcol.2, hi], hsr i⟩
    · rintro ⟨i, hi, hda⟩
      refine ⟨δ i, by rw [hcol.2, hi], ?_⟩
      have h := congrArg (dlin Q δ) hda
      rw [dlin_dlin Q δ hinv, hsr] at h
      exact h
  have h2 : (∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i) ↔
      (∃ i, Q.chi.colour i = true ∧ dlin Q δ a = -simpleRoot i) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨δ i, by rw [hcol.2, hi], hnsr i⟩
    · rintro ⟨i, hi, hda⟩
      refine ⟨δ i, by rw [hcol.2, hi], ?_⟩
      have h := congrArg (dlin Q δ) hda
      rw [dlin_dlin Q δ hinv, hnsr] at h
      exact h
  unfold Rphi
  by_cases hc1 : ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i
  · rw [ite_eq_left hc1, ite_eq_left (h1.mp hc1), map_neg]
  · rw [ite_eq_right hc1, ite_eq_right (fun h => hc1 (h1.mpr h))]
    by_cases hc2 : ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i
    · rw [ite_eq_left hc2, ite_eq_left (h2.mp hc2), map_neg]
    · rw [ite_eq_right hc2, ite_eq_right (fun h => hc2 (h2.mpr h))]
      simp only [map_mul, Module.End.mul_apply]
      change dlin Q δ (grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) a)) =
        grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (dlin Q δ a))
      rw [prod_dlin Q δ hcol false, prod_dlin Q δ hcol true]

theorem dlin_comm_Sphi (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (hinv : δ * δ = 1) (a : Q.B →₀ ℝ) :
    dlin Q δ (Sphi Q.chi a) = Sphi Q.chi (dlin Q δ a) := by
  have hsr : ∀ i : Q.B, dlin Q δ (simpleRoot i) = simpleRoot (δ i) := fun i => by
    simp [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single]
  have hnsr : ∀ i : Q.B, dlin Q δ (-simpleRoot i) = -simpleRoot (δ i) := fun i => by
    rw [map_neg, hsr]
  have h1 : (∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) ↔
      (∃ i, Q.chi.colour i = false ∧ dlin Q δ a = -simpleRoot i) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨δ i, by rw [hcol.2, hi], hnsr i⟩
    · rintro ⟨i, hi, hda⟩
      refine ⟨δ i, by rw [hcol.2, hi], ?_⟩
      have h := congrArg (dlin Q δ) hda
      rw [dlin_dlin Q δ hinv, hnsr] at h
      exact h
  have h2 : (∃ i, Q.chi.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)) ↔
      (∃ i, Q.chi.colour i = true ∧ (dlin Q δ a = simpleRoot i ∨ dlin Q δ a = -simpleRoot i)) := by
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      · exact ⟨δ i, by rw [hcol.2, hi], Or.inl (hsr i)⟩
      · exact ⟨δ i, by rw [hcol.2, hi], Or.inr (hnsr i)⟩
    · rintro ⟨i, hi, hda | hda⟩
      · refine ⟨δ i, by rw [hcol.2, hi], Or.inl ?_⟩
        have h := congrArg (dlin Q δ) hda
        rw [dlin_dlin Q δ hinv, hsr] at h
        exact h
      · refine ⟨δ i, by rw [hcol.2, hi], Or.inr ?_⟩
        have h := congrArg (dlin Q δ) hda
        rw [dlin_dlin Q δ hinv, hnsr] at h
        exact h
  unfold Sphi
  by_cases hc1 : ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i
  · rw [ite_eq_left hc1, ite_eq_left (h1.mp hc1)]
  · rw [ite_eq_right hc1, ite_eq_right (fun h => hc1 (h1.mpr h))]
    by_cases hc2 : ∃ i, Q.chi.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · rw [ite_eq_left hc2, ite_eq_left (h2.mp hc2), map_neg]
    · rw [ite_eq_right hc2, ite_eq_right (fun h => hc2 (h2.mpr h))]
      exact (prod_dlin Q δ hcol true a).symm

noncomputable def Fphi (Q : CoxFactor) (F : F16.Refl) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  match F with
  | F16.Refl.S => Sphi Q.chi a
  | F16.Refl.SR => Sphi Q.chi (Rphi Q.chi a)

noncomputable def cJ (Q : CoxFactor) (F : F16.Refl) : Q.G :=
  match F with
  | F16.Refl.S => Q.chi.prod false
  | F16.Refl.SR => Q.chi.prod true

noncomputable def eF (F : F16.Refl) : ℝ :=
  match F with
  | F16.Refl.S => 1 / 2
  | F16.Refl.SR => -(1 / 2)

theorem dlin_comm_Fphi (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (a : Q.B →₀ ℝ) :
    dlin Q δ (Fphi Q F a) = Fphi Q F (dlin Q δ a) := by
  cases F with
  | S => exact dlin_comm_Sphi Q δ hcol hinv a
  | SR =>
    simp only [Fphi]
    rw [dlin_comm_Sphi Q δ hcol hinv, dlin_comm_Rphi Q δ hcol hinv]

theorem Fphi_mem_aPos (Q : CoxFactor) (F : F16.Refl) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    Fphi Q F a ∈ aPos Q.cs := by
  have ht := F49.BaseApi.tau_eq16 Q.cs Q.chi
  have haPos := (F49.BaseApi.tau_aPos16 Q.cs Q.chi).1
  cases F with
  | S =>
    simp only [Fphi, ht.1 a]
    exact haPos true a ha
  | SR =>
    simp only [Fphi, ht.2.2.1 a ha]
    exact haPos false a ha

theorem Fphi_Fphi (Q : CoxFactor) (F : F16.Refl) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    Fphi Q F (Fphi Q F a) = a := by
  have ht := F49.BaseApi.tau_eq16 Q.cs Q.chi
  have ha' := Fphi_mem_aPos Q F ha
  cases F with
  | S =>
    simp only [Fphi, ht.1]
    exact ht.2.2.2 true a ha
  | SR =>
    have h1 : Fphi Q F16.Refl.SR a = F49.tauC Q.chi false a := by
      simp only [Fphi]; exact ht.2.2.1 a ha
    have h2 : Fphi Q F16.Refl.SR (Fphi Q F16.Refl.SR a) = F49.tauC Q.chi false (Fphi Q F16.Refl.SR a) := by
      simp only [Fphi]; exact ht.2.2.1 _ ha'
    rw [h2, h1, ht.2.2.2 false a ha]

theorem Fphi_not_N (Q : CoxFactor) (F : F16.Refl) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    (hB : ¬ ∃ k, InJ Q F k ∧ a = -simpleRoot k) :
    ¬ ∃ k, InJ Q F k ∧ Fphi Q F a = -simpleRoot k := by
  rintro ⟨k, hk, heq⟩
  apply hB
  refine ⟨k, hk, ?_⟩
  have h1 := congrArg (Fphi Q F) heq
  rw [Fphi_Fphi Q F ha] at h1
  have hfix : Fphi Q F (-simpleRoot k) = -simpleRoot k := by
    have ht := F49.BaseApi.tau_eq16 Q.cs Q.chi
    cases F with
    | S =>
      simp only [Fphi, ht.1]
      unfold F49.tauC
      exact ite_eq_left ⟨k, by simp [InJ] at hk; simp [hk], rfl⟩
    | SR =>
      have hk_mem : -simpleRoot k ∈ aPos Q.cs := (F16.mem_aPos Q.cs _).2 (Or.inr ⟨k, rfl⟩)
      simp only [Fphi, ht.2.2.1 _ hk_mem]
      unfold F49.tauC
      exact ite_eq_left ⟨k, by simp [InJ] at hk; simp [hk], rfl⟩
  rw [hfix] at h1
  exact h1

theorem form_omega_eq_apply (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) (v : Q.B →₀ ℝ) (k : Q.B) :
    F16.CoxeterMatrix.geometricForm Q.M v (ω k) = v k := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single j a =>
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hkj : F16.CoxeterMatrix.geometricForm Q.M (Finsupp.single j (1 : ℝ)) (ω k) =
        if j = k then 1 else 0 := hω k j
    rw [hkj, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]

theorem dlin_omega (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hcol : IsColDiag Q δ)
    (hinv : δ * δ = 1) (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω) (k : Q.B) :
    dlin Q δ (ω k) = ω (δ k) := by
  let ω' : Q.B → Q.B →₀ ℝ := fun i => dlin Q δ (ω (δ i))
  have hω' : F8.IsFundamentalWeights Q.M ω' := by
    intro i j
    have hj : j = δ (δ j) := (perm_inv_apply δ hinv j).symm
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (dlin Q δ (ω (δ i))) =
      if j = i then 1 else 0
    conv_lhs => rw [congrArg simpleRoot hj, form_dlin_simple Q δ hcol (δ j) (ω (δ i))]
    have h1 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ j)) (ω (δ i)) =
        if δ j = δ i then 1 else 0 := hω (δ i) (δ j)
    rw [h1]
    simp [δ.injective.eq_iff]
  have heq : ω' = ω := F8.isFundamentalWeights_unique Q.cs hω' hω
  have h2 := congrFun heq (δ k)
  simpa [ω', perm_inv_apply δ hinv k] using h2

theorem lam_neg_simpleRoot (Q : CoxFactor) (F : F16.Refl) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) (k : Q.B) (hk : InJ Q F k) :
    lam Q (-simpleRoot k) = eF F • ω k := by
  simp only [lam, cw]
  cases F with
  | S =>
    have hcol : Q.chi.colour k = false := hk
    have hxv := F49.OptStab.xv_white Q.cs Q.chi ω hω k hcol
    rw [hxv, map_smul, map_sub, map_smul]
    have hprod_om : grp Q (Q.chi.prod false) (ω k) = ω k - (2 : ℝ) • simpleRoot k := by
      simp only [grp, F49.BaseApi.prod_apply16]
      rw [F49.OptStab.sum_single Q.chi false (ω k) k 1 (fun j _ => hω k j), ite_eq_left hcol]
      simp
    have hprod_sr : grp Q (Q.chi.prod false) (simpleRoot k) = -simpleRoot k := by
      simp only [grp, F49.BaseApi.prod_apply16]
      have hB : ∀ j, Q.chi.colour j = false →
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot k) =
            if j = k then 1 else 0 := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [F16.Glue.geometricForm_simpleRoot_self]
        · rw [ite_eq_right hjk]
          exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hjk (hj.trans hcol.symm)
      rw [F49.OptStab.sum_single Q.chi false (simpleRoot k) k 1 hB, ite_eq_left hcol]
      module
    change (1 / 2 : ℝ) • (grp Q (Q.chi.prod false) (ω k) - (2 : ℝ) • grp Q (Q.chi.prod false) (simpleRoot k)) =
      eF F16.Refl.S • ω k
    rw [hprod_om, hprod_sr]
    simp [eF]
  | SR =>
    have hcol : Q.chi.colour k = true := hk
    have hxv := F49.OptStab.xv_black Q.cs Q.chi ω hω k hcol
    rw [hxv, map_smul]
    have hprod_om : grp Q (Q.chi.prod false) (ω k) = ω k := by
      simp only [grp, F49.BaseApi.prod_apply16]
      rw [F49.OptStab.sum_single Q.chi false (ω k) k 1 (fun j _ => hω k j)]
      have hcne : Q.chi.colour k ≠ false := by rw [hcol]; decide
      rw [ite_eq_right hcne, sub_zero]
    change (-(1 / 2 : ℝ)) • grp Q (Q.chi.prod false) (ω k) = eF F16.Refl.SR • ω k
    rw [hprod_om]
    simp [eF]

theorem form_simpleRoot_lam (Q : CoxFactor) (a : Q.B →₀ ℝ) (k : Q.B) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (lam Q a) =
      if Q.chi.colour k = false then -(a k / 2) else a k / 2 := by
  have hform := F44.form_xv Q.cs Q.chi a
  simp only [lam, cw]
  split_ifs with hcol
  · have h1 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k)
        (grp Q (Q.chi.prod false) (xv Q.chi a)) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.chi.prod false) (simpleRoot k)) (xv Q.chi a) := by
      have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (Q.chi.prod false)
        (grp Q (Q.chi.prod false) (simpleRoot k)) (xv Q.chi a)
      simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply,
        F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply] at hm
      exact hm
    have hsr : grp Q (Q.chi.prod false) (simpleRoot k) = -simpleRoot k := by
      simp only [grp, F49.BaseApi.prod_apply16]
      have hB : ∀ j, Q.chi.colour j = false →
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot k) =
            if j = k then 1 else 0 := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [F16.Glue.geometricForm_simpleRoot_self]
        · rw [ite_eq_right hjk]
          exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hjk (hj.trans hcol.symm)
      rw [F49.OptStab.sum_single Q.chi false (simpleRoot k) k 1 hB, ite_eq_left hcol]
      module
    rw [h1, hsr, map_neg, LinearMap.neg_apply, hform.1 k hcol]
  · have hcol' : Q.chi.colour k = true := Bool.eq_true_of_not_eq_false hcol
    have h1 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k)
        (grp Q (Q.chi.prod false) (xv Q.chi a)) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.chi.prod false) (simpleRoot k)) (xv Q.chi a) := by
      have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (Q.chi.prod false)
        (grp Q (Q.chi.prod false) (simpleRoot k)) (xv Q.chi a)
      simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply,
        F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply] at hm
      exact hm
    rw [h1]
    exact hform.2 k hcol'

theorem lam_Fphi_B (Q : CoxFactor) (F : F16.Refl) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    (hB : ¬ ∃ k, InJ Q F k ∧ a = -simpleRoot k) :
    lam Q (Fphi Q F a) = -grp Q (cJ Q F) (lam Q a) := by
  have ht := F49.BaseApi.tau_eq16 Q.cs Q.chi
  have hcw2 : ∀ y, grp Q (Q.chi.prod false) (grp Q (Q.chi.prod false) y) = y := fun y => by
    simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply,
      F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply]
  have hcb2 : ∀ y, grp Q (Q.chi.prod true) (grp Q (Q.chi.prod true) y) = y := fun y => by
    simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply,
      F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply]
  cases F with
  | S =>
    have hF : Fphi Q F16.Refl.S a = grp Q (Q.chi.prod true) a := by
      simp only [Fphi, ht.1 a]
      unfold F49.tauC
      exact ite_eq_right fun ⟨k, hk, hak⟩ => hB ⟨k, by simpa [InJ] using hk, hak⟩
    have hxv : xv Q.chi (Fphi Q F16.Refl.S a) = -grp Q (Q.chi.prod false) (xv Q.chi a) := by
      rw [F49.BaseApi.xv_eq_iff16 Q.cs Q.chi, hF]
      have hx : xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a :=
        (F49.BaseApi.xv_eq_iff16 Q.cs Q.chi a (xv Q.chi a)).mp rfl
      calc -grp Q (Q.chi.prod false) (xv Q.chi a) -
            grp Q (Q.chi.prod true * Q.chi.prod false) (-grp Q (Q.chi.prod false) (xv Q.chi a))
          = -grp Q (Q.chi.prod false) (xv Q.chi a) +
              grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (grp Q (Q.chi.prod false) (xv Q.chi a))) := by
            simp only [grp, map_neg, map_mul, Module.End.mul_apply]; abel
        _ = grp Q (Q.chi.prod true) (xv Q.chi a -
              grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) := by
            rw [hcw2, map_sub]
            simp only [grp, map_mul, Module.End.mul_apply]
            have hcb2' : ∀ y, F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true)
                (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) y) = y := hcb2
            rw [hcb2']
            abel
        _ = grp Q (Q.chi.prod true) a := by rw [hx]
    simp only [lam, cw, cJ, hxv, map_neg]
  | SR =>
    have hF : Fphi Q F16.Refl.SR a = grp Q (Q.chi.prod false) a := by
      simp only [Fphi, ht.2.2.1 a ha]
      unfold F49.tauC
      exact ite_eq_right fun ⟨k, hk, hak⟩ => hB ⟨k, by simpa [InJ] using hk, hak⟩
    have hxv : xv Q.chi (Fphi Q F16.Refl.SR a) =
        -grp Q (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) := by
      rw [F49.BaseApi.xv_eq_iff16 Q.cs Q.chi, hF]
      have hx : xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a :=
        (F49.BaseApi.xv_eq_iff16 Q.cs Q.chi a (xv Q.chi a)).mp rfl
      have hmul : (Q.chi.prod true * Q.chi.prod false) * (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) =
          Q.chi.prod false := by
        calc (Q.chi.prod true * Q.chi.prod false) * (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false)
            = Q.chi.prod true * (Q.chi.prod false * Q.chi.prod false) * Q.chi.prod true * Q.chi.prod false := by
                simp only [mul_assoc]
          _ = (Q.chi.prod true * Q.chi.prod true) * Q.chi.prod false := by
              rw [F49.BaseApi.prod_mul_self16, mul_one, mul_assoc]
          _ = Q.chi.prod false := by rw [F49.BaseApi.prod_mul_self16, one_mul]
      calc -grp Q (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) -
            grp Q (Q.chi.prod true * Q.chi.prod false)
              (-grp Q (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) (xv Q.chi a))
          = -grp Q (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) +
              grp Q (Q.chi.prod false) (xv Q.chi a) := by
            simp only [grp, map_neg, ← F16.Glue.geometricRepresentation_mul_apply, hmul]; abel
        _ = grp Q (Q.chi.prod false) (xv Q.chi a -
              grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) := by
            rw [map_sub]
            simp only [grp, map_mul, Module.End.mul_apply]
            abel
        _ = grp Q (Q.chi.prod false) a := by rw [hx]
    have hmul2 : Q.chi.prod false * (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false) =
        Q.chi.prod true * Q.chi.prod false := by
      calc Q.chi.prod false * (Q.chi.prod false * Q.chi.prod true * Q.chi.prod false)
          = (Q.chi.prod false * Q.chi.prod false) * (Q.chi.prod true * Q.chi.prod false) := by
              simp only [mul_assoc]
        _ = Q.chi.prod true * Q.chi.prod false := by rw [F49.BaseApi.prod_mul_self16, one_mul]
    simp only [lam, cw, cJ, hxv, map_neg, grp, ← F16.Glue.geometricRepresentation_mul_apply, hmul2]

open Classical in
theorem pieceT_apply (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u δ v =
      if ∃ k, InJ Q F k ∧ v.root = -simpleRoot k then
        ⟨dlin Q δ v.root, pLin Q u δ v.pt⟩
      else
        ⟨Fphi Q F (dlin Q δ v.root), -pLin Q u δ v.pt⟩ := by
  have hv_sing : {v} ∈ cpf Q.cs Q.chi := by
    unfold verts at hv
    exact (Finset.mem_filter.mp hv).2
  obtain ⟨ha, w, hw⟩ := (F16.singleton_mem_cpf Q.cs Q.chi v).mp hv_sing
  have hdv_mem : dact δ v ∈ verts (cpf Q.cs Q.chi) := by
    have ha' : Finsupp.mapDomain δ v.root ∈ aPos Q.cs :=
      F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm) v.root ha
    obtain ⟨dGrp, hdGrp⟩ := F49.BaseApi.exists_lift Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm)
    have htr : ∀ x, grp Q (dGrp w) (dlin Q δ x) = dlin Q δ (grp Q w x) := fun x =>
      F49.BaseApi.transport_apply Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm) dGrp hdGrp w x
    have hsing' : {dact δ v} ∈ cpf Q.cs Q.chi := by
      rw [F16.singleton_mem_cpf]
      refine ⟨ha', dGrp w, ?_⟩
      change dlin Q δ v.pt = grp Q (dGrp w) (xv Q.chi (dlin Q δ v.root))
      rw [hw, ← dlin_xv Q δ hcol v.root]
      exact (htr (xv Q.chi v.root)).symm
    unfold verts
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨{dact δ v}, hsing', Finset.mem_singleton_self _⟩, hsing'⟩
  have hudv_mem : act Q.cs u (dact δ v) ∈ verts (cpf Q.cs Q.chi) := by
    have hv_s : {dact δ v} ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hdv_mem).2
    have hs' : {act Q.cs u (dact δ v)} ∈ cpf Q.cs Q.chi := by
      simpa [Finset.image_singleton] using F16.act_mem_cpf Q.cs Q.chi {dact δ v} hv_s u
    unfold verts
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨{act Q.cs u (dact δ v)}, hs', Finset.mem_singleton_self _⟩, hs'⟩
  have hiff_N : (∃ k, InJ Q F k ∧ v.root = -simpleRoot k) ↔
      (∃ k, InJ Q F k ∧ dlin Q δ v.root = -simpleRoot k) := by
    constructor
    · rintro ⟨k, hk, hvk⟩
      refine ⟨δ k, ?_, ?_⟩
      · simp only [InJ] at hk ⊢; rw [hcol.2, hk]
      · rw [hvk, map_neg]
        simp [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single]
    · rintro ⟨k, hk, hdk⟩
      refine ⟨δ.symm k, ?_, ?_⟩
      · simp only [InJ] at hk ⊢; rw [← hcol.2 (δ.symm k), δ.apply_symm_apply]; exact hk
      · have h := congrArg (dlin Q δ.symm) hdk
        have hcomp : dlin Q δ.symm (dlin Q δ v.root) = v.root := by
          simp [dlin, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        rw [hcomp, map_neg] at h
        simpa [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single] using h
  have hroot : (act Q.cs u (dact δ v)).root = dlin Q δ v.root := rfl
  have hpt : (act Q.cs u (dact δ v)).pt = pLin Q u δ v.pt := rfl
  have hdv_aPos : dlin Q δ v.root ∈ aPos Q.cs :=
    F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm) v.root ha
  simp only [pieceT, FxO, Function.comp_apply]
  cases F with
  | S =>
    change Sx Q.chi (act Q.cs u (dact δ v)) = _
    have hiff_S : (∃ k, InJ Q F16.Refl.S k ∧ v.root = -simpleRoot k) ↔
        (∃ i, Q.chi.colour i = false ∧ dlin Q δ v.root = -simpleRoot i) := by
      simpa [InJ] using hiff_N
    rw [F44.sx_eq Q.cs Q.chi _ hudv_mem, hroot, hpt]
    rcases Classical.em (∃ i, Q.chi.colour i = false ∧ dlin Q δ v.root = -simpleRoot i) with h1 | h1
    · rw [ite_eq_left h1, ite_eq_left (hiff_S.mpr h1)]
      have hsphi : Sphi Q.chi (dlin Q δ v.root) = dlin Q δ v.root := by
        rw [(F49.BaseApi.tau_eq16 Q.cs Q.chi).1 (dlin Q δ v.root)]
        unfold F49.tauC
        obtain ⟨i, hcol_i, hroot_i⟩ := h1
        exact ite_eq_left ⟨i, by simp [hcol_i], hroot_i⟩
      rw [hsphi]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff_S.mp h1)]
      rfl
  | SR =>
    change SRx Q.chi (act Q.cs u (dact δ v)) = _
    have hiff_SR : (∃ k, InJ Q F16.Refl.SR k ∧ v.root = -simpleRoot k) ↔
        (∃ i, Q.chi.colour i = true ∧ dlin Q δ v.root = -simpleRoot i) := by
      simpa [InJ] using hiff_N
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hudv_mem).2, hroot, hpt]
    rcases Classical.em (∃ i, Q.chi.colour i = true ∧ dlin Q δ v.root = -simpleRoot i) with h1 | h1
    · rw [ite_eq_left h1, ite_eq_left (hiff_SR.mpr h1)]
      have hsrphi : Sphi Q.chi (Rphi Q.chi (dlin Q δ v.root)) = dlin Q δ v.root := by
        rw [(F49.BaseApi.tau_eq16 Q.cs Q.chi).2.2.1 (dlin Q δ v.root) hdv_aPos]
        unfold F49.tauC
        obtain ⟨i, hcol_i, hroot_i⟩ := h1
        exact ite_eq_left ⟨i, by simp [hcol_i], hroot_i⟩
      rw [hsrphi]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff_SR.mp h1)]
      rfl

theorem verts_piece_sub_cpf (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ verts (piece Q (some F) u δ)) :
    A.val ∈ cpf Q.cs Q.chi ∧ A.val.Nonempty ∧ A.val.image (pieceT Q (some F) u δ) = A.val ∧
      ∀ v ∈ A.val, v ∈ verts (cpf Q.cs Q.chi) := by
  rw [piece, F16.verts_orbitC, Finset.mem_map] at hA
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨hcpf, hne, him⟩ := F16.atoms_spec (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) a ha
  exact ⟨hcpf, hne, him, fun v hv => F16.cpf_face_subset_verts Q.cs Q.chi a hcpf hv⟩

theorem atom_two_step (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hcol : IsColDiag Q δ) (hinv : δ * δ = 1)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ verts (piece Q (some F) u δ)) :
    (IsNAtom Q F A →
      ∀ x ∈ A.val, ∃ k, InJ Q F k ∧ x.root = -simpleRoot k ∧
        pieceT Q (some F) u δ x = ⟨-simpleRoot (δ k), pLin Q u δ x.pt⟩ ∧
        pLin Q u δ (pLin Q u δ x.pt) = x.pt ∧
        A.val = {x, pieceT Q (some F) u δ x}) ∧
    (¬ IsNAtom Q F A →
      ∀ x ∈ A.val, (¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k) ∧
        pieceT Q (some F) u δ x = ⟨Fphi Q F (dlin Q δ x.root), -pLin Q u δ x.pt⟩ ∧
        pLin Q u δ (pLin Q u δ x.pt) = x.pt ∧
        A.val = {x, pieceT Q (some F) u δ x}) := by
  classical
  have hspec := verts_piece_sub_cpf Q F u δ hA
  obtain ⟨hcpf, hne, him, hverts⟩ := hspec
  rw [piece, F16.verts_orbitC, Finset.mem_map] at hA
  obtain ⟨a, ha, hae⟩ := hA
  have ha_val : A.val = a := (congrArg AtomOf.val hae).symm
  have hmin : ∀ t ∈ cpf Q.cs Q.chi, t ⊆ A.val → t.Nonempty →
      t.image (pieceT Q (some F) u δ) = t → t = A.val := by
    intro t ht hts htne htim
    rw [ha_val] at hts ⊢
    exact (F16.OrbitApi.mem_atoms_iff.mp ha).2.2.2 t ht hts htne htim
  have hN_step : ∀ x ∈ A.val, ∀ k, InJ Q F k → x.root = -simpleRoot k →
      pieceT Q (some F) u δ x = ⟨-simpleRoot (δ k), pLin Q u δ x.pt⟩ ∧
      pLin Q u δ (pLin Q u δ x.pt) = x.pt ∧
      A.val = {x, pieceT Q (some F) u δ x} := by
    intro x hx k hk hxk
    have hTx_mem : pieceT Q (some F) u δ x ∈ A.val := by
      rw [← him]; exact Finset.mem_image_of_mem _ hx
    have hTx_eq : pieceT Q (some F) u δ x = ⟨-simpleRoot (δ k), pLin Q u δ x.pt⟩ := by
      rw [pieceT_apply Q F u δ hcol (hverts x hx)]
      split_ifs with h
      · rw [hxk, map_neg]
        simp [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single]
      · exact absurd ⟨k, hk, hxk⟩ h
    have hdk : InJ Q F (δ k) := by simp only [InJ] at hk ⊢; rw [hcol.2, hk]
    have hTTx_eq : pieceT Q (some F) u δ (pieceT Q (some F) u δ x) =
        ⟨-simpleRoot k, pLin Q u δ (pLin Q u δ x.pt)⟩ := by
      rw [pieceT_apply Q F u δ hcol (hverts _ hTx_mem), hTx_eq]
      split_ifs with h
      · have hsr : dlin Q δ (-simpleRoot (δ k)) = -simpleRoot k := by
          rw [map_neg]
          simp [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single,
            perm_inv_apply δ hinv k]
        rw [hsr]
      · exact absurd ⟨δ k, hdk, rfl⟩ h
    have hTTx_mem : pieceT Q (some F) u δ (pieceT Q (some F) u δ x) ∈ A.val := by
      rw [← him]; exact Finset.mem_image_of_mem _ hTx_mem
    have hTTx_id : pieceT Q (some F) u δ (pieceT Q (some F) u δ x) = x :=
      F16.cpf_root_injOn Q.cs Q.chi A.val hcpf _ hTTx_mem x hx (by rw [hTTx_eq, hxk])
    have hp2 : pLin Q u δ (pLin Q u δ x.pt) = x.pt := by
      have := congrArg CPFVtx.pt hTTx_id
      rw [hTTx_eq] at this
      exact this
    have hsub : {x, pieceT Q (some F) u δ x} ⊆ A.val := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.mp hz]; exact hTx_mem
    have hinv2 : ({x, pieceT Q (some F) u δ x} : Finset (CPFVtx Q.B)).image (pieceT Q (some F) u δ) =
        {x, pieceT Q (some F) u δ x} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨w, hw | hw, rfl⟩
        · rw [hw]; exact Or.inr rfl
        · rw [hw, hTTx_id]; exact Or.inl rfl
      · rintro (hz | hz)
        · exact ⟨pieceT Q (some F) u δ x, Or.inr rfl, hz ▸ hTTx_id⟩
        · exact ⟨x, Or.inl rfl, hz.symm⟩
    have hpair_eq := hmin {x, pieceT Q (some F) u δ x}
      ((F16.cpf_isComplex Q.cs Q.chi).2 A.val hcpf _ hsub) hsub
      ⟨x, Finset.mem_insert_self _ _⟩ hinv2
    exact ⟨hTx_eq, hp2, hpair_eq.symm⟩
  constructor
  · intro hN x hx
    obtain ⟨k, hk, hxk⟩ := hN.2 x hx
    exact ⟨k, hk, hxk, hN_step x hx k hk hxk⟩
  · intro hnotN
    have hexB : ∃ x0 ∈ A.val, ¬ ∃ k, InJ Q F k ∧ x0.root = -simpleRoot k := by
      by_contra hcon
      apply hnotN
      refine ⟨hne, fun x hx => ?_⟩
      by_contra hx'
      exact hcon ⟨x, hx, hx'⟩
    obtain ⟨x0, hx0, hx0B⟩ := hexB
    have hB_step : ∀ y ∈ A.val, (¬ ∃ k, InJ Q F k ∧ y.root = -simpleRoot k) →
        pieceT Q (some F) u δ y = ⟨Fphi Q F (dlin Q δ y.root), -pLin Q u δ y.pt⟩ ∧
        pLin Q u δ (pLin Q u δ y.pt) = y.pt ∧
        A.val = {y, pieceT Q (some F) u δ y} := by
      intro y hy hyB
      have hy_sing : {y} ∈ cpf Q.cs Q.chi :=
        (F16.cpf_isComplex Q.cs Q.chi).2 A.val hcpf _ (Finset.singleton_subset_iff.mpr hy)
      have hya : y.root ∈ aPos Q.cs := ((F16.singleton_mem_cpf Q.cs Q.chi y).mp hy_sing).1
      have hTy_mem : pieceT Q (some F) u δ y ∈ A.val := by
        rw [← him]; exact Finset.mem_image_of_mem _ hy
      have hTy_eq : pieceT Q (some F) u δ y = ⟨Fphi Q F (dlin Q δ y.root), -pLin Q u δ y.pt⟩ := by
        rw [pieceT_apply Q F u δ hcol (hverts y hy), ite_eq_right hyB]
      have hdy_mem : dlin Q δ y.root ∈ aPos Q.cs :=
        F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm) y.root hya
      have hdyB : ¬ ∃ k, InJ Q F k ∧ dlin Q δ y.root = -simpleRoot k := by
        rintro ⟨k, hk, hdk⟩
        apply hyB
        refine ⟨δ k, by simp only [InJ] at hk ⊢; rw [hcol.2, hk], ?_⟩
        have := congrArg (dlin Q δ) hdk
        rw [dlin_dlin Q δ hinv, map_neg] at this
        simpa [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single] using this
      have hTy_B : ¬ ∃ k, InJ Q F k ∧ (pieceT Q (some F) u δ y).root = -simpleRoot k := by
        rw [hTy_eq]
        exact Fphi_not_N Q F hdy_mem hdyB
      have hTTy_eq : pieceT Q (some F) u δ (pieceT Q (some F) u δ y) =
          ⟨y.root, pLin Q u δ (pLin Q u δ y.pt)⟩ := by
        rw [pieceT_apply Q F u δ hcol (hverts _ hTy_mem), ite_eq_right hTy_B, hTy_eq]
        simp only [map_neg, neg_neg]
        congr 1
        rw [← dlin_comm_Fphi Q F δ hcol hinv, Fphi_Fphi Q F hdy_mem, dlin_dlin Q δ hinv]
      have hTTy_mem : pieceT Q (some F) u δ (pieceT Q (some F) u δ y) ∈ A.val := by
        rw [← him]; exact Finset.mem_image_of_mem _ hTy_mem
      have hTTy_id : pieceT Q (some F) u δ (pieceT Q (some F) u δ y) = y :=
        F16.cpf_root_injOn Q.cs Q.chi A.val hcpf _ hTTy_mem y hy (by rw [hTTy_eq])
      have hp2 : pLin Q u δ (pLin Q u δ y.pt) = y.pt := by
        have := congrArg CPFVtx.pt hTTy_id
        rw [hTTy_eq] at this
        exact this
      have hsub : {y, pieceT Q (some F) u δ y} ⊆ A.val := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        · rw [Finset.mem_singleton.mp hz]; exact hTy_mem
      have hinv2 : ({y, pieceT Q (some F) u δ y} : Finset (CPFVtx Q.B)).image (pieceT Q (some F) u δ) =
          {y, pieceT Q (some F) u δ y} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨w, hw | hw, rfl⟩
          · rw [hw]; exact Or.inr rfl
          · rw [hw, hTTy_id]; exact Or.inl rfl
        · rintro (hz | hz)
          · exact ⟨pieceT Q (some F) u δ y, Or.inr rfl, hz ▸ hTTy_id⟩
          · exact ⟨y, Or.inl rfl, hz.symm⟩
      have hpair_eq := hmin {y, pieceT Q (some F) u δ y}
        ((F16.cpf_isComplex Q.cs Q.chi).2 A.val hcpf _ hsub) hsub
        ⟨y, Finset.mem_insert_self _ _⟩ hinv2
      exact ⟨hTy_eq, hp2, hpair_eq.symm⟩
    obtain ⟨hTx0, _, hAeq⟩ := hB_step x0 hx0 hx0B
    have hnoN : ∀ x ∈ A.val, ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k := by
      intro x hx
      rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hx0B
      · rw [hTx0]
        have hx0_sing : {x0} ∈ cpf Q.cs Q.chi :=
          (F16.cpf_isComplex Q.cs Q.chi).2 A.val hcpf _ (Finset.singleton_subset_iff.mpr hx0)
        have hx0a : x0.root ∈ aPos Q.cs := ((F16.singleton_mem_cpf Q.cs Q.chi x0).mp hx0_sing).1
        have hdx0 : dlin Q δ x0.root ∈ aPos Q.cs :=
          F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs δ (fun k l => (hcol.1 k l).symm) x0.root hx0a
        have hdx0B : ¬ ∃ k, InJ Q F k ∧ dlin Q δ x0.root = -simpleRoot k := by
          rintro ⟨k, hk, hdk⟩
          apply hx0B
          refine ⟨δ k, by simp only [InJ] at hk ⊢; rw [hcol.2, hk], ?_⟩
          have := congrArg (dlin Q δ) hdk
          rw [dlin_dlin Q δ hinv, map_neg] at this
          simpa [dlin, Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single] using this
        exact Fphi_not_N Q F hdx0 hdx0B
    intro x hx
    exact ⟨hnoN x hx, hB_step x hx (hnoN x hx)⟩

end SectionA

section SectionB

theorem mem_piece_sub_verts {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u δ)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ σ) :
    A ∈ verts (piece Q (some F) u δ) := by
  have hcomp := F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
    (F16.cpf_isComplex Q.cs Q.chi)
  have hsing : {A} ∈ piece Q (some F) u δ :=
    hcomp.2 σ hσ {A} (Finset.singleton_subset_iff.mpr hA)
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨{A}, hsing, Finset.mem_singleton_self A⟩, hsing⟩

theorem lemma_PA (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ verts (piece Q (some F) u δ)) (hN : IsNAtom Q F A)
    {x : CPFVtx Q.B} (hx : x ∈ A.val) {q : Q.G} (hq : q ∈ F16.parabolic Q.cs ↑L) :
    grp Q q x.pt = x.pt := by
  obtain ⟨hcpf, -, -, -⟩ := verts_piece_sub_cpf Q F u δ hA
  obtain ⟨k, hk, hxk, hTx, hp2, -⟩ := (atom_two_step Q F u δ hcol hinv hA).1 hN x hx
  rw [F16.CpfApi.mem_cpf_iff] at hcpf
  obtain ⟨f, -, b, hb⟩ := hcpf
  have hTx_mem : pieceT Q (some F) u δ x ∈ A.val := by
    have := (verts_piece_sub_cpf Q F u δ hA).2.2.1
    rw [← this]; exact Finset.mem_image_of_mem _ hx
  obtain ⟨a1, -, ha1⟩ := (hb x).1 hx
  obtain ⟨a2, -, ha2⟩ := (hb (pieceT Q (some F) u δ x)).1 hTx_mem
  have ha1_root : a1 = -simpleRoot k := by
    have := congrArg CPFVtx.root ha1; rw [hxk] at this; exact this
  have ha2_root : a2 = -simpleRoot (δ k) := by
    have := congrArg CPFVtx.root ha2; rw [hTx] at this; exact this
  have hcw2 : ∀ y, grp Q (cw Q) (grp Q (cw Q) y) = y := fun y => by
    simp only [grp, cw, ← F16.Glue.geometricRepresentation_mul_apply,
      F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply]
  let z : Q.G := b * cw Q
  have hx_pt : x.pt = eF F • grp Q z (ω k) := by
    have h1 := congrArg CPFVtx.pt ha1
    rw [ha1_root] at h1
    calc x.pt = grp Q b (xv Q.chi (-simpleRoot k)) := h1.symm
      _ = grp Q b (grp Q (cw Q) (grp Q (cw Q) (xv Q.chi (-simpleRoot k)))) := by rw [hcw2]
      _ = grp Q (b * cw Q) (lam Q (-simpleRoot k)) := by
          simp only [grp, lam, cw, F16.Glue.geometricRepresentation_mul_apply]
      _ = grp Q z (eF F • ω k) := by rw [lam_neg_simpleRoot Q F ω hω k hk]
      _ = eF F • grp Q z (ω k) := map_smul _ _ _
  have hdk : InJ Q F (δ k) := by simp only [InJ] at hk ⊢; rw [hcol.2, hk]
  have hTx_pt : (pieceT Q (some F) u δ x).pt = eF F • grp Q z (ω (δ k)) := by
    have h1 := congrArg CPFVtx.pt ha2
    rw [ha2_root] at h1
    calc (pieceT Q (some F) u δ x).pt = grp Q b (xv Q.chi (-simpleRoot (δ k))) := h1.symm
      _ = grp Q b (grp Q (cw Q) (grp Q (cw Q) (xv Q.chi (-simpleRoot (δ k))))) := by rw [hcw2]
      _ = grp Q (b * cw Q) (lam Q (-simpleRoot (δ k))) := by
          simp only [grp, lam, cw, F16.Glue.geometricRepresentation_mul_apply]
      _ = grp Q z (eF F • ω (δ k)) := by rw [lam_neg_simpleRoot Q F ω hω (δ k) hdk]
      _ = eF F • grp Q z (ω (δ k)) := map_smul _ _ _
  have hp_Tx : pLin Q u δ x.pt = eF F • grp Q z (ω (δ k)) := by
    have h1 := congrArg CPFVtx.pt hTx
    exact h1.symm.trans hTx_pt
  let m : Q.B →₀ ℝ := x.pt + pLin Q u δ x.pt
  have hm_fix_p : pLin Q u δ m = m := by
    simp only [m, map_add, hp2, add_comm]
  have hm_fix_L : ∀ i ∈ L, grp Q (Q.cs.simple i) m = m := ((hNF.2.2 m).1 hm_fix_p).1
  have hm_fix_q : grp Q q m = m := by
    refine F49.OptStab.closure_fix Q.cs (Q.cs.simple '' ↑L) (Set.singleton m) ?_ q hq m
      (Set.mem_singleton m)
    rintro _ ⟨i, hi, rfl⟩ _ rfl
    exact hm_fix_L i hi
  have hm_eq : m = eF F • grp Q z (ω k + ω (δ k)) := by
    dsimp only [m]
    rw [hp_Tx, hx_pt, map_add, smul_add]
  have heF_ne : eF F ≠ 0 := by cases F <;> simp [eF]
  have hfix_sum : grp Q (z⁻¹ * q * z) (ω k + ω (δ k)) = ω k + ω (δ k) := by
    have h1 : grp Q q (grp Q z (ω k + ω (δ k))) = grp Q z (ω k + ω (δ k)) := by
      apply smul_right_injective (Q.B →₀ ℝ) heF_ne
      dsimp only
      rw [← map_smul (grp Q q), ← hm_eq, hm_fix_q]
    have h1' : F16.CoxeterSystem.geometricRepresentation Q.cs q
        (F16.CoxeterSystem.geometricRepresentation Q.cs z (ω k + ω (δ k))) =
        F16.CoxeterSystem.geometricRepresentation Q.cs z (ω k + ω (δ k)) := h1
    simp only [grp, map_mul, Module.End.mul_apply]
    rw [h1', F16.Glue.geometricRepresentation_inv_apply_apply]
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  have hcc : ω k + ω (δ k) ∈ F8.closedChamber Q.M := by
    intro j
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω k + ω (δ k))
    rw [map_add, hω' k j, hω' (δ k) j]
    split_ifs <;> norm_num
  have hzqz_para : z⁻¹ * q * z ∈ F16.parabolic Q.cs (F8.wallIndices Q.M (ω k + ω (δ k))) := by
    change z⁻¹ * q * z ∈ F8.parabolic Q.cs (F8.wallIndices Q.M (ω k + ω (δ k)))
    exact (F8.fix_iff_mem_parabolic Q.cs hcc (z⁻¹ * q * z)).1 hfix_sum
  have hzqz_fix_omk : grp Q (z⁻¹ * q * z) (ω k) = ω k := by
    refine F49.OptStab.closure_fix Q.cs (Q.cs.simple '' F8.wallIndices Q.M (ω k + ω (δ k)))
      (Set.singleton (ω k)) ?_ (z⁻¹ * q * z) hzqz_para (ω k) (Set.mem_singleton _)
    rintro _ ⟨j, hj, rfl⟩ _ rfl
    have hj0 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω k + ω (δ k)) = 0 := hj
    rw [map_add, hω' k j, hω' (δ k) j] at hj0
    have hjk : j ≠ k := by
      intro h
      subst h
      rw [ite_eq_left rfl] at hj0
      split_ifs at hj0 <;> linarith
    simp only [F16.Glue.geometricRepresentation_simple_apply, hω' k j, ite_eq_right hjk, mul_zero,
      zero_smul, sub_zero]
  have hq_omk : grp Q q (grp Q z (ω k)) = grp Q z (ω k) := by
    have h1 := congrArg (grp Q z) hzqz_fix_omk
    simp only [grp, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply] at h1
    simpa [grp, map_mul, Module.End.mul_apply] using h1
  rw [hx_pt, map_smul, hq_omk]

theorem inSheet_Ablk (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω) (b : Q.G)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ Ablk Q F u δ L b)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) :
    InSheet Q (g * b) {A} := by
  classical
  unfold Ablk at hA
  rw [Finset.mem_filter, Finset.mem_biUnion] at hA
  obtain ⟨⟨φ, hφ, hAφ⟩, hN⟩ := hA
  unfold Ublk at hφ
  rw [Finset.mem_filter] at hφ
  obtain ⟨hφK, g0, hg0, hsheet⟩ := hφ
  have hAverts := mem_piece_sub_verts hφK hAφ
  intro A' hA' x hx
  rw [Finset.mem_singleton.mp hA'] at hx
  have hx0 := hsheet A hAφ x hx
  have h1 : grp Q g x.pt = x.pt := lemma_PA Q F u δ L hcol hinv hNF ω hω hAverts hN hx hg
  have h2 : grp Q g0⁻¹ x.pt = x.pt :=
    lemma_PA Q F u δ L hcol hinv hNF ω hω hAverts hN hx (Subgroup.inv_mem _ hg0)
  calc x.pt = grp Q g x.pt := h1.symm
    _ = grp Q g (grp Q g0⁻¹ x.pt) := by rw [h2]
    _ = grp Q g (grp Q g0⁻¹ (grp Q (g0 * b) (xv Q.chi x.root))) := by rw [hx0]
    _ = grp Q (g * b) (xv Q.chi x.root) := by
      simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply]
      have heq : g * (g0⁻¹ * (g0 * b)) = g * b := by group
      rw [heq]

theorem B_transp_and_compat (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω) (b : Q.G)
    {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ Ablk Q F u δ L b) {k : Q.B} (hk : HasType Q A k)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u δ L b)
    {B_at : AtomOf (CPFVtx Q.B)} (hB : B_at ∈ τ) {y : CPFVtx Q.B} (hy : y ∈ B_at.val) :
    y.root k = 0 ∧ y.root (δ k) = 0 ∧
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (lam Q y.root) = 0 := by
  classical
  have hAN : IsNAtom Q F A := by
    unfold Ablk at hA; exact (Finset.mem_filter.mp hA).2
  have hA_verts : A ∈ verts (piece Q (some F) u δ) := by
    unfold Ablk at hA
    obtain ⟨φ, hφ, hAφ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hA).1
    unfold Ublk at hφ
    exact mem_piece_sub_verts (Finset.mem_filter.mp hφ).1 hAφ
  obtain ⟨xA, hxA, hxAk⟩ := hk
  have hkJ : InJ Q F k := by
    obtain ⟨j, hj, hxj⟩ := hAN.2 xA hxA
    have heq : -simpleRoot k = -simpleRoot j := hxAk.symm.trans hxj
    have hkj : k = j := by
      have h1 := congrArg (fun v : Q.B →₀ ℝ => (-v) k) heq
      simp only [neg_neg, simpleRoot, Finsupp.single_apply] at h1
      by_contra hne
      simp [Ne.symm hne] at h1
    rwa [hkj]
  have hdkJ : InJ Q F (δ k) := by simp only [InJ] at hkJ ⊢; rw [hcol.2, hkJ]
  unfold Mblk at hτ
  obtain ⟨hτU, hτM⟩ := Finset.mem_filter.mp hτ
  unfold Ublk at hτU
  obtain ⟨hτK, g, hg, hτsheet⟩ := Finset.mem_filter.mp hτU
  have hAsheet := inSheet_Ablk Q F u δ L hcol hinv hNF ω hω b hA hg
  have hBverts := mem_piece_sub_verts hτK hB
  have hBN : ¬ IsNAtom Q F B_at := hτM B_at hB
  obtain ⟨k', -, hxAk', hTxA_eq', hp2A, -⟩ := (atom_two_step Q F u δ hcol hinv hA_verts).1 hAN xA hxA
  have hk'_eq : k' = k := by
    have heq : -simpleRoot k' = -simpleRoot k := hxAk'.symm.trans hxAk
    have h1 := congrArg (fun v : Q.B →₀ ℝ => (-v) k) heq
    simp only [neg_neg, simpleRoot, Finsupp.single_apply] at h1
    by_contra hne
    simp [hne] at h1
  have hTxA_eq : pieceT Q (some F) u δ xA = ⟨-simpleRoot (δ k), pLin Q u δ xA.pt⟩ := by
    rwa [← hk'_eq]
  have hTxA_mem : pieceT Q (some F) u δ xA ∈ A.val := by
    have := (verts_piece_sub_cpf Q F u δ hA_verts).2.2.1
    rw [← this]; exact Finset.mem_image_of_mem _ hxA
  obtain ⟨hyB_notN, hTy_eq, hp2B, -⟩ := (atom_two_step Q F u δ hcol hinv hBverts).2 hBN y hy
  have hTy_mem : pieceT Q (some F) u δ y ∈ B_at.val := by
    have := (verts_piece_sub_cpf Q F u δ hBverts).2.2.1
    rw [← this]; exact Finset.mem_image_of_mem _ hy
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
  have hxA_pt : xA.pt = eF F • grp Q z (ω k) := by
    rw [hz_pt xA (hAsheet A (Finset.mem_singleton_self A) xA hxA), hxAk,
      lam_neg_simpleRoot Q F ω hω k hkJ, map_smul]
  have hTxA_pt : (pieceT Q (some F) u δ xA).pt = eF F • grp Q z (ω (δ k)) := by
    rw [hz_pt _ (hAsheet A (Finset.mem_singleton_self A) _ hTxA_mem)]
    have hrt : (pieceT Q (some F) u δ xA).root = -simpleRoot (δ k) := by
      have := congrArg CPFVtx.root hTxA_eq
      exact this
    rw [hrt, lam_neg_simpleRoot Q F ω hω (δ k) hdkJ, map_smul]
  have hp_xA : pLin Q u δ xA.pt = eF F • grp Q z (ω (δ k)) := by
    have := congrArg CPFVtx.pt hTxA_eq
    exact this.symm.trans hTxA_pt
  let vA : Q.B →₀ ℝ := xA.pt + pLin Q u δ xA.pt
  have hvA_fix : pLin Q u δ vA = vA := by
    simp only [vA, map_add, hp2A, add_comm]
  have hvA_eq : vA = eF F • grp Q z (ω k + ω (δ k)) := by
    dsimp only [vA]
    rw [hp_xA, hxA_pt, map_add, smul_add]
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
  let vB : Q.B →₀ ℝ := y.pt - pLin Q u δ y.pt
  have hvB_neg : pLin Q u δ vB = -vB := by
    simp only [vB, map_sub, hp2B]
    abel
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
  have hvB_eq : vB = grp Q z (lam Q y.root - grp Q (cJ Q F) (dlin Q δ (lam Q y.root))) := by
    change y.pt - pLin Q u δ y.pt = grp Q z (lam Q y.root - grp Q (cJ Q F) (dlin Q δ (lam Q y.root)))
    rw [sub_eq_add_neg, hp_y, hy_pt, lam_Fphi_B Q F hdy_aPos hdy_notN, dlin_lam Q δ hcol,
      ← map_add, ← sub_eq_add_neg]
  have hp_pres : ∀ a b, F16.CoxeterMatrix.geometricForm Q.M (pLin Q u δ a) (pLin Q u δ b) =
      F16.CoxeterMatrix.geometricForm Q.M a b := fun a b => by
    simp only [pLin, LinearMap.comp_apply, grp]
    rw [F16.Glue.geometricForm_geometricRepresentation, form_dlin_dlin Q δ hcol]
  have hvAB_zero : F16.CoxeterMatrix.geometricForm Q.M vA vB = 0 := by
    have h1 := hp_pres vA vB
    rw [hvA_fix, hvB_neg, map_neg] at h1
    linarith
  rw [hvA_eq, hvB_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at hvAB_zero
  simp only [grp, F16.Glue.geometricForm_geometricRepresentation] at hvAB_zero
  have heF_ne : eF F ≠ 0 := by cases F <;> simp [eF] <;> norm_num
  have hform0 : F16.CoxeterMatrix.geometricForm Q.M (ω k + ω (δ k))
      (lam Q y.root - grp Q (cJ Q F) (dlin Q δ (lam Q y.root))) = 0 :=
    (mul_eq_zero.mp hvAB_zero).resolve_left heF_ne
  have hcJ_om : ∀ j, InJ Q F j → grp Q (cJ Q F) (ω j) = ω j - (2 : ℝ) • simpleRoot j := by
    intro j hj
    simp only [InJ] at hj
    cases F with
    | S =>
      simp only [cJ, grp, F49.BaseApi.prod_apply16]
      rw [F49.OptStab.sum_single Q.chi false (ω j) j 1 (fun i _ => hω j i), ite_eq_left hj]
      simp
    | SR =>
      simp only [cJ, grp, F49.BaseApi.prod_apply16]
      rw [F49.OptStab.sum_single Q.chi true (ω j) j 1 (fun i _ => hω j i), ite_eq_left hj]
      simp
  have hcJ_symm : ∀ a b,
      F16.CoxeterMatrix.geometricForm Q.M a (grp Q (cJ Q F) b) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q (cJ Q F) a) b := fun a b => by
    have h2 : F16.CoxeterSystem.geometricRepresentation Q.cs (cJ Q F)
        (F16.CoxeterSystem.geometricRepresentation Q.cs (cJ Q F) b) = b := by
      cases F <;> simp only [cJ, ← F16.Glue.geometricRepresentation_mul_apply,
        F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply]
    have h1 := F16.Glue.geometricForm_geometricRepresentation Q.cs (cJ Q F) a
      (F16.CoxeterSystem.geometricRepresentation Q.cs (cJ Q F) b)
    change F16.CoxeterMatrix.geometricForm Q.M (F16.CoxeterSystem.geometricRepresentation Q.cs (cJ Q F) a)
        (F16.CoxeterSystem.geometricRepresentation Q.cs (cJ Q F)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (cJ Q F) b)) =
        F16.CoxeterMatrix.geometricForm Q.M a (F16.CoxeterSystem.geometricRepresentation Q.cs (cJ Q F) b) at h1
    rw [h2] at h1
    exact h1.symm
  have hd_sum : dlin Q δ (ω k + ω (δ k)) = ω k + ω (δ k) := by
    rw [map_add, dlin_omega Q δ hcol hinv ω hω k, dlin_omega Q δ hcol hinv ω hω (δ k),
      perm_inv_apply δ hinv k, add_comm]
  have hcancel : F16.CoxeterMatrix.geometricForm Q.M (ω k + ω (δ k)) (dlin Q δ (lam Q y.root)) =
      F16.CoxeterMatrix.geometricForm Q.M (ω k + ω (δ k)) (lam Q y.root) := by
    conv_lhs => rw [← hd_sum, form_dlin_dlin Q δ hcol]
  rw [map_sub, hcJ_symm, map_add (grp Q (cJ Q F)), hcJ_om k hkJ, hcJ_om (δ k) hdkJ] at hform0
  have hsimp : (ω k - (2 : ℝ) • simpleRoot k) + (ω (δ k) - (2 : ℝ) • simpleRoot (δ k)) =
      (ω k + ω (δ k)) - (2 : ℝ) • (simpleRoot k + simpleRoot (δ k)) := by module
  rw [hsimp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hcancel] at hform0
  have hsr_sum : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k + simpleRoot (δ k))
      (dlin Q δ (lam Q y.root)) = 0 := by linarith
  rw [map_add, LinearMap.add_apply, form_dlin_simple Q δ hcol,
    show simpleRoot k = simpleRoot (δ (δ k)) from congrArg simpleRoot (perm_inv_apply δ hinv k).symm,
    form_dlin_simple Q δ hcol (δ k), ← show simpleRoot k = simpleRoot (δ (δ k)) from
      congrArg simpleRoot (perm_inv_apply δ hinv k).symm, add_comm] at hsr_sum
  rw [form_simpleRoot_lam Q y.root k, form_simpleRoot_lam Q y.root (δ k)] at hsr_sum
  have hcol_eq : Q.chi.colour (δ k) = Q.chi.colour k := hcol.2 k
  have hy_sum0 : y.root k + y.root (δ k) = 0 := by
    rw [hcol_eq] at hsr_sum
    split_ifs at hsr_sum <;> linarith
  have hy_nn : 0 ≤ y.root k ∧ 0 ≤ y.root (δ k) := by
    rw [F16.mem_aPos] at hy_aPos
    rcases hy_aPos with ⟨_, hnn⟩ | ⟨j, hj⟩
    · exact ⟨hnn k, hnn (δ k)⟩
    · have hjk : j ≠ k := by
        intro rfl; exact hyB_notN ⟨j, hkJ, hj⟩
      have hjdk : j ≠ δ k := by
        intro rfl; exact hyB_notN ⟨δ k, hdkJ, hj⟩
      rw [hj]
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hjk, Ne.symm hjdk]
  have hyk0 : y.root k = 0 := by linarith
  have hydk0 : y.root (δ k) = 0 := by linarith
  refine ⟨hyk0, hydk0, ?_⟩
  rw [form_simpleRoot_lam Q y.root k, hyk0]
  split_ifs <;> ring

open Classical in
theorem thm_Atw (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω) (b : Q.G)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ⊆ Ablk Q F u δ L b)
    {τ : Finset (AtomOf (CPFVtx Q.B))} (hτ : τ ∈ Mblk Q F u δ L b) :
    σ ∪ τ ∈ Ublk Q F u δ L b := by
  have hτU : τ ∈ Ublk Q F u δ L b := (Finset.mem_filter.mp hτ).1
  have hτK : τ ∈ piece Q (some F) u δ := (Finset.mem_filter.mp hτU).1
  obtain ⟨g, hg, hτsheet⟩ := (Finset.mem_filter.mp hτU).2
  have hsub_verts : ∀ A ∈ σ ∪ τ, A ∈ verts (piece Q (some F) u δ) := by
    intro A hA
    rcases Finset.mem_union.mp hA with hAσ | hAτ
    · have hAblk := hσ hAσ
      unfold Ablk at hAblk
      obtain ⟨φ, hφ, hAφ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hAblk).1
      exact mem_piece_sub_verts (Finset.mem_filter.mp hφ).1 hAφ
    · exact mem_piece_sub_verts hτK hAτ
  have hsheet_union : InSheet Q (g * b) (σ ∪ τ) := by
    intro A hA x hx
    rcases Finset.mem_union.mp hA with hAσ | hAτ
    · exact inSheet_Ablk Q F u δ L hcol hinv hNF ω hω b (hσ hAσ) hg A (Finset.mem_singleton_self A) x hx
    · exact hτsheet A hAτ x hx
  have hTinv : ((σ ∪ τ).biUnion AtomOf.val).image (pieceT Q (some F) u δ) =
      (σ ∪ τ).biUnion AtomOf.val := by
    ext v
    simp only [Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨w, ⟨A, hA, hwA⟩, rfl⟩
      have hA_atoms := hsub_verts A hA
      rw [piece, F16.verts_orbitC, Finset.mem_map] at hA_atoms
      obtain ⟨a, ha, hae⟩ := hA_atoms
      have ha_eq : A.val = a := (congrArg AtomOf.val hae).symm
      have him := (F16.atoms_spec _ _ a ha).2.2
      have hmem : pieceT Q (some F) u δ w ∈ A.val := by
        rw [ha_eq, ← him]; exact Finset.mem_image_of_mem _ (ha_eq ▸ hwA)
      exact ⟨A, hA, hmem⟩
    · rintro ⟨A, hA, hvA⟩
      have hA_atoms := hsub_verts A hA
      rw [piece, F16.verts_orbitC, Finset.mem_map] at hA_atoms
      obtain ⟨a, ha, hae⟩ := hA_atoms
      have ha_eq : A.val = a := (congrArg AtomOf.val hae).symm
      have him := (F16.atoms_spec _ _ a ha).2.2
      have hv_im : v ∈ a.image (pieceT Q (some F) u δ) := by rw [him, ← ha_eq]; exact hvA
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv_im
      exact ⟨w, ⟨A, hA, ha_eq ▸ hw⟩, hwv⟩
  -- Check that the biUnion of `σ ∪ τ` lies in `cpf Q.cs Q.chi`
  let s := (σ ∪ τ).biUnion AtomOf.val
  let f : Finset (Q.B →₀ ℝ) := s.image CPFVtx.root
  have hf_aPos : f ⊆ aPos Q.cs := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
    have hAcpf := (verts_piece_sub_cpf Q F u δ (hsub_verts A hA)).1
    have hxs : {x} ∈ cpf Q.cs Q.chi :=
      (F16.cpf_isComplex Q.cs Q.chi).2 A.val hAcpf {x} (Finset.singleton_subset_iff.mpr hxA)
    exact ((F16.singleton_mem_cpf Q.cs Q.chi x).mp hxs).1
  have hCompat_pair : ∀ r1 ∈ f, ∀ r2 ∈ f, r1 ≠ r2 → Compat Q.chi r1 r2 := by
    intro r1 hr1 r2 hr2 hne
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hr2
    obtain ⟨A1, hA1, hx1A⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨A2, hA2, hx2A⟩ := Finset.mem_biUnion.mp hx2
    have compat_N_B : ∀ {A : AtomOf (CPFVtx Q.B)} {x : CPFVtx Q.B}
        {B_at : AtomOf (CPFVtx Q.B)} {y : CPFVtx Q.B},
        A ∈ σ → x ∈ A.val → B_at ∈ τ → y ∈ B_at.val → Compat Q.chi x.root y.root := by
      intro A x B_at y hAs hxA hBt hyB
      have hAN : IsNAtom Q F A := (Finset.mem_filter.mp (hσ hAs)).2
      obtain ⟨k, _, hxk⟩ := hAN.2 x hxA
      have hy0 := (B_transp_and_compat Q F u δ L hcol hinv hNF ω hω b (hσ hAs) ⟨x, hxA, hxk⟩ hτ hBt hyB).1
      rw [hxk]
      exact ⟨0, k, rfl, hy0⟩
    rcases Finset.mem_union.mp hA1 with hA1σ | hA1τ <;>
      rcases Finset.mem_union.mp hA2 with hA2σ | hA2τ
    · have hA1N : IsNAtom Q F A1 := (Finset.mem_filter.mp (hσ hA1σ)).2
      have hA2N : IsNAtom Q F A2 := (Finset.mem_filter.mp (hσ hA2σ)).2
      obtain ⟨k1, _, hxk1⟩ := hA1N.2 x1 hx1A
      obtain ⟨k2, _, hxk2⟩ := hA2N.2 x2 hx2A
      have hk12 : k1 ≠ k2 := by intro rfl; exact hne (hxk1.trans hxk2.symm)
      rw [hxk1, hxk2]
      refine ⟨0, k1, rfl, ?_⟩
      simp [simpleRoot, hk12]
    · exact compat_N_B hA1σ hx1A hA2τ hx2A
    · have hc := compat_N_B hA2σ hx2A hA1τ hx1A
      exact (F49.compat_c1 Q.cs Q.chi).1 x2.root (hf_aPos (Finset.mem_image_of_mem _ hx2))
        x1.root (hf_aPos (Finset.mem_image_of_mem _ hx1)) |>.mp hc
    · have hτ_cpf : τ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
        have := (F16.orbitC_faces (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
          (F16.cpf_isComplex Q.cs Q.chi)).1
        have hmem : τ.biUnion AtomOf.val ∈ (piece Q (some F) u δ).image (fun A => A.biUnion AtomOf.val) :=
          Finset.mem_image_of_mem _ hτK
        rw [piece, this] at hmem
        exact (Finset.mem_filter.mp hmem).1
      rw [F16.CpfApi.mem_cpf_iff] at hτ_cpf
      obtain ⟨fτ, hfτ, bτ, hfτ_eq⟩ := hτ_cpf
      rw [F16.CpfApi.mem_gammaC_iff] at hfτ
      have hx1τ : x1 ∈ τ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A1, hA1τ, hx1A⟩
      have hx2τ : x2 ∈ τ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A2, hA2τ, hx2A⟩
      obtain ⟨a1, ha1, ha1eq⟩ := (hfτ_eq x1).1 hx1τ
      obtain ⟨a2, ha2, ha2eq⟩ := (hfτ_eq x2).1 hx2τ
      have hr1eq : x1.root = a1 := by rw [← ha1eq]
      have hr2eq : x2.root = a2 := by rw [← ha2eq]
      rw [hr1eq, hr2eq]
      exact hfτ.2 a1 ha1 a2 ha2 (hr1eq ▸ hr2eq ▸ hne)
  have hf_gamma : f ∈ gammaC Q.chi :=
    (F16.CpfApi.mem_gammaC_iff Q.chi f).mpr ⟨hf_aPos, hCompat_pair⟩
  have hs_cpf : s ∈ cpf Q.cs Q.chi := by
    rw [F16.CpfApi.mem_cpf_iff]
    refine ⟨f, hf_gamma, g * b, fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
      refine ⟨v.root, Finset.mem_image_of_mem _ hv, ?_⟩
      have hpt := (hsheet_union A hA v hvA).symm
      cases v; simp only [CPFVtx.mk.injEq, true_and]; simpa [grp] using hpt
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
      have hpt : F16.CoxeterSystem.geometricRepresentation Q.cs (g * b) (xv Q.chi v.root) = v.pt :=
        (hsheet_union A hA v hvA).symm
      have heq : ({ root := v.root, pt := F16.CoxeterSystem.geometricRepresentation Q.cs (g * b) (xv Q.chi v.root) } :
          CPFVtx Q.B) = v := by
        cases v; simp only [CPFVtx.mk.injEq, true_and]; exact hpt
      rw [heq]
      exact Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
  have hmemK : σ ∪ τ ∈ piece Q (some F) u δ := by
    rw [piece, F16.OrbitApi.mem_orbitC_iff]
    refine ⟨?_, hs_cpf⟩
    intro A hA
    rw [← F16.verts_orbitC]
    exact hsub_verts A hA
  exact Finset.mem_filter.mpr ⟨hmemK, g, hg, hsheet_union⟩

open Classical in
theorem Ublk_iff_split (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω) (b : Q.G)
    (φ : Finset (AtomOf (CPFVtx Q.B))) :
    φ ∈ Ublk Q F u δ L b ↔
      (φ.filter (IsNAtom Q F) ⊆ Ablk Q F u δ L b) ∧
      (φ.filter (fun A => ¬ IsNAtom Q F A) ∈ Mblk Q F u δ L b) := by
  constructor
  · intro hφ
    refine ⟨?_, ?_⟩
    · intro A hA
      obtain ⟨hAφ, hAN⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨φ, hφ, hAφ⟩, hAN⟩
    · have hcomp := F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
        (F16.cpf_isComplex Q.cs Q.chi)
      obtain ⟨hφK, g, hg, hsheet⟩ := Finset.mem_filter.mp hφ
      have hτK : φ.filter (fun A => ¬ IsNAtom Q F A) ∈ piece Q (some F) u δ :=
        hcomp.2 φ hφK _ (Finset.filter_subset _ φ)
      have hτU : φ.filter (fun A => ¬ IsNAtom Q F A) ∈ Ublk Q F u δ L b :=
        Finset.mem_filter.mpr ⟨hτK, g, hg, fun A hA => hsheet A (Finset.mem_filter.mp hA).1⟩
      exact Finset.mem_filter.mpr ⟨hτU, fun A hA => (Finset.mem_filter.mp hA).2⟩
  · rintro ⟨hσ, hτ⟩
    have hsplit : φ = φ.filter (IsNAtom Q F) ∪ φ.filter (fun A => ¬ IsNAtom Q F A) := by
      ext A
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hsplit]
    exact thm_Atw Q F u δ L hcol hinv hNF ω hω b hσ hτ

end SectionB

section SectionC

noncomputable def HT (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) : Subgroup Q.G where
  carrier := {w | ∀ a ∈ T, grp Q w (lam Q a) = lam Q a}
  one_mem' := fun a _ => by simp [grp]
  mul_mem' := fun {x y} hx hy a haT => by
    simp only [grp, F16.Glue.geometricRepresentation_mul_apply]
    change grp Q x (grp Q y (lam Q a)) = lam Q a
    rw [hy a haT, hx a haT]
  inv_mem' := fun {x} hx a haT => by
    have h1 := congrArg (grp Q x⁻¹) (hx a haT)
    simpa [grp, F16.Glue.geometricRepresentation_inv_apply_apply] using h1.symm

def PsiT (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ) :=
  {β ∈ roots Q.cs | ∀ a ∈ T, F16.CoxeterMatrix.geometricForm Q.M β (lam Q a) = 0}

theorem exists_para_HT (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    ∃ (J : Finset Q.B) (g1 : Q.G),
      J.card + T.card = Fintype.card Q.B ∧
      (∀ w : Q.G, w ∈ HT Q T ↔ g1⁻¹ * w * g1 ∈ F16.parabolic Q.cs ↑J) ∧
      (∀ j ∈ J, grp Q g1 (simpleRoot j) ∈ positiveRoots Q.cs ∧ grp Q g1 (simpleRoot j) ∈ PsiT Q T) ∧
      (∀ β ∈ PsiT Q T ∩ positiveRoots Q.cs,
        ∃ c : Q.B → ℝ, (∀ j ∈ J, 0 ≤ c j) ∧
          β = ∑ j ∈ J, c j • grp Q g1 (simpleRoot j)) ∧
      (∀ β ∈ PsiT Q T, β ∈ Submodule.span ℝ (Set.range fun j : J => grp Q g1 (simpleRoot j.1))) := by
  classical
  let t : Finset (CPFVtx Q.B) := T.image fun a => ⟨a, xv Q.chi a⟩
  have ht_cpf : t ∈ cpf Q.cs Q.chi := by
    rw [F16.CpfApi.mem_cpf_iff]
    refine ⟨T, hT, 1, fun v => ?_⟩
    simp only [t, Finset.mem_image, map_one, Module.End.one_apply]
  have ht_card : t.card = T.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact congrArg CPFVtx.root hab
  obtain ⟨pres, Φ, hP, hrank, -, -, -⟩ := F65.face_link_rev Q t ht_cpf
  let J : Finset Q.B := Finset.univ.biUnion fun j : Fin pres.r => Finset.univ.image (pres.e j)
  have hJ_card : J.card = rankP pres := by
    have hinj := hP.2.2.2.1
    rw [Finset.card_biUnion]
    · unfold rankP
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun i i' h => by
        have hpair := hinj (a₁ := ⟨j, i⟩) (a₂ := ⟨j, i'⟩) h
        exact eq_of_heq (Sigma.ext_iff.mp hpair).2), Finset.card_univ]
    · intro j _ j' _ hjne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb hb'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i', _, heq⟩ := Finset.mem_image.mp hb'
      have hpair := hinj (a₁ := ⟨j', i'⟩) (a₂ := ⟨j, i⟩) heq
      exact hjne (congrArg Sigma.fst hpair).symm
  have hJ_set : (↑J : Set Q.B) = ⋃ j, Set.range (pres.e j) := by
    ext b
    simp [J]
  let g0 : Q.G := cw Q * pres.y
  have hcw2 : ∀ y, grp Q (cw Q) (grp Q (cw Q) y) = y := fun y => by
    simp only [grp, cw, ← F16.Glue.geometricRepresentation_mul_apply,
      F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply]
  have hHT_g0 : ∀ w : Q.G, w ∈ HT Q T ↔ g0⁻¹ * w * g0 ∈ F16.parabolic Q.cs ↑J := by
    intro w
    have hstab := hP.2.2.2.2.2.2
    have hmem_stab : (cw Q)⁻¹ * w * cw Q ∈ stabF Q.cs t ↔
        (cw Q)⁻¹ * w * cw Q ∈ (F16.parabolic Q.cs ↑J).map (MulAut.conj pres.y).toMonoidHom := by
      rw [hJ_set, ← hstab]
    rw [F49.OptStab.mem_map_conj] at hmem_stab
    have hconj : pres.y⁻¹ * ((cw Q)⁻¹ * w * cw Q) * pres.y = g0⁻¹ * w * g0 := by
      simp only [g0, mul_inv_rev, mul_assoc]
    rw [hconj] at hmem_stab
    rw [← hmem_stab, F18.mem_stabF_iff Q.cs Q.chi t ht_cpf]
    constructor
    · intro hw v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      change CPFVtx.mk a (grp Q ((cw Q)⁻¹ * w * cw Q) (xv Q.chi a)) = ⟨a, xv Q.chi a⟩
      congr 1
      have hlam := hw a ha
      rw [lam] at hlam
      have h1 := congrArg (grp Q (cw Q)⁻¹) hlam
      simp only [grp, cw, map_mul, Module.End.mul_apply] at h1 ⊢
      have hcw_inv : (Q.chi.prod false)⁻¹ = Q.chi.prod false := by
        rw [inv_eq_iff_mul_eq_one, F49.BaseApi.prod_mul_self16]
      rw [hcw_inv] at h1 ⊢
      have hcw2' : ∀ y, F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) y) = y := hcw2
      rw [hcw2'] at h1
      exact h1
    · intro hstab_w a ha
      have hv := hstab_w ⟨a, xv Q.chi a⟩ (Finset.mem_image_of_mem _ ha)
      have hpt := congrArg CPFVtx.pt hv
      change grp Q ((cw Q)⁻¹ * w * cw Q) (xv Q.chi a) = xv Q.chi a at hpt
      have h1 := congrArg (grp Q (cw Q)) hpt
      simp only [lam, grp, cw, map_mul, Module.End.mul_apply,
        F16.Glue.geometricRepresentation_apply_inv_apply] at h1 ⊢
      exact h1
  let v0 : Q.B →₀ ℝ := ∑ i : Q.B, ω i
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  have hv0_form : ∀ i : Q.B, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v0 = 1 := by
    intro i
    simp only [v0, map_sum]
    have hsum : ∑ x : Q.B, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (ω x) =
        ∑ x : Q.B, if i = x then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun x _ => hω' x i
    rw [hsum]
    simp
  have hv0_pos : ∀ β ∈ positiveRoots Q.cs, 0 < F16.CoxeterMatrix.geometricForm Q.M β v0 := by
    intro β hβ
    have hβ0 : β ≠ 0 := F16.Glue.root_ne_zero Q.cs hβ.1
    have hsum : F16.CoxeterMatrix.geometricForm Q.M β v0 = ∑ i : Q.B, β i := by
      have h1 : β = ∑ i : Q.B, β i • simpleRoot i := by
        ext k
        rw [finset_sum_apply_f]
        rw [Finset.sum_eq_single k]
        · simp [simpleRoot]
        · intro i _ hik; simp [simpleRoot, hik.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      conv_lhs => rw [h1]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hv0_form, mul_one]
    rw [hsum]
    obtain ⟨i0, hi0⟩ := Finsupp.support_nonempty_iff.mpr hβ0
    have hpos0 : 0 < β i0 := lt_of_le_of_ne (hβ.2 i0) (Ne.symm (Finsupp.mem_support_iff.mp hi0))
    have hle : β i0 ≤ ∑ i : Q.B, β i :=
      Finset.single_le_sum (f := fun i => β i) (fun i _ => hβ.2 i) (Finset.mem_univ i0)
    linarith
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let P_fin : Finset Q.G := Finset.univ.filter (· ∈ F16.parabolic Q.cs ↑J)
  have hP_ne : P_fin.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.one_mem _⟩⟩
  let obj : Q.G → ℝ := fun w =>
    F16.CoxeterMatrix.geometricForm Q.M (grp Q w (grp Q g0⁻¹ v0)) v0
  obtain ⟨w_opt, hw_opt_mem, hw_opt_max⟩ := Finset.exists_max_image P_fin obj hP_ne
  have hw_opt_para : w_opt ∈ F16.parabolic Q.cs ↑J := (Finset.mem_filter.mp hw_opt_mem).2
  let g1 : Q.G := g0 * w_opt⁻¹
  have hg1_HT : ∀ w : Q.G, w ∈ HT Q T ↔ g1⁻¹ * w * g1 ∈ F16.parabolic Q.cs ↑J := by
    intro w
    rw [hHT_g0 w]
    have hconj : g1⁻¹ * w * g1 = w_opt * (g0⁻¹ * w * g0) * w_opt⁻¹ := by
      simp only [g1, mul_inv_rev, inv_inv, mul_assoc]
    rw [hconj]
    constructor
    · intro h
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hw_opt_para h) (Subgroup.inv_mem _ hw_opt_para)
    · intro h
      have h' : w_opt⁻¹ * (w_opt * (g0⁻¹ * w * g0) * w_opt⁻¹) * w_opt = g0⁻¹ * w * g0 := by group
      rw [← h']
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hw_opt_para) h) hw_opt_para
  have h_simple_pos : ∀ j ∈ J, grp Q g1 (simpleRoot j) ∈ positiveRoots Q.cs := by
    intro j hj
    have hmem' : Q.cs.simple j * w_opt ∈ P_fin := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic Q.cs hj) hw_opt_para⟩
    have hle := hw_opt_max (Q.cs.simple j * w_opt) hmem'
    let q1 : Q.B →₀ ℝ := grp Q g1⁻¹ v0
    have hq1_eq : q1 = grp Q w_opt (grp Q g0⁻¹ v0) := by
      simp only [q1, g1, mul_inv_rev, inv_inv, grp, F16.Glue.geometricRepresentation_mul_apply]
    have hle' : F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.cs.simple j) q1) v0 ≤
        F16.CoxeterMatrix.geometricForm Q.M q1 v0 := by
      simpa [obj, hq1_eq, grp, F16.Glue.geometricRepresentation_mul_apply] using hle
    rw [show grp Q (Q.cs.simple j) q1 =
        q1 - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) q1) • simpleRoot j from
      F16.Glue.geometricRepresentation_simple_apply Q.cs j q1] at hle'
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hv0_form j, mul_one] at hle'
    have hform_nn : 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) v0 := by
      have hsymm : F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) v0 =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) q1 := by
        have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs g1 (simpleRoot j) q1
        simpa [grp, q1, F16.Glue.geometricRepresentation_apply_inv_apply] using hm
      rw [hsymm]
      linarith
    have hroot : grp Q g1 (simpleRoot j) ∈ roots Q.cs := ⟨g1, j, rfl⟩
    rcases (F8.root_nonneg_or_nonpos Q.cs (grp Q g1 (simpleRoot j)) hroot).1 with hnn | hnp
    · exact ⟨hroot, hnn⟩
    · exfalso
      have hneg_pos : -grp Q g1 (simpleRoot j) ∈ positiveRoots Q.cs :=
        ⟨(F8.neg_mem_roots_iff Q.cs _).mpr hroot, fun k => by simp [hnp k]⟩
      have hpos := hv0_pos _ hneg_pos
      rw [map_neg, LinearMap.neg_apply] at hpos
      linarith
  have h_simple_Psi : ∀ j ∈ J, grp Q g1 (simpleRoot j) ∈ PsiT Q T := by
    intro j hj
    refine ⟨⟨g1, j, rfl⟩, fun a ha => ?_⟩
    have hrefl_mem : g1 * Q.cs.simple j * g1⁻¹ ∈ HT Q T := by
      rw [hg1_HT]
      have hconj : g1⁻¹ * (g1 * Q.cs.simple j * g1⁻¹) * g1 = Q.cs.simple j := by group
      rw [hconj]
      exact F16.Glue.simple_mem_parabolic Q.cs hj
    have hfix := hrefl_mem a ha
    rw [show grp Q (g1 * Q.cs.simple j * g1⁻¹) (lam Q a) =
        lam Q a - (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) (lam Q a)) •
          grp Q g1 (simpleRoot j) from
      F8.geometricRepresentation_conj_apply Q.cs g1 j (lam Q a)] at hfix
    have hsm0' : (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) (lam Q a)) •
        grp Q g1 (simpleRoot j) = 0 := by
      have := sub_eq_zero.mpr hfix
      simpa [sub_eq_add_neg] using this
    rcases smul_eq_zero.mp hsm0' with h2 | hzero
    · linarith
    · exact absurd hzero (F16.Glue.root_ne_zero Q.cs ⟨g1, j, rfl⟩)
  have h_coords : ∀ β ∈ PsiT Q T, ∀ k, k ∉ J → (grp Q g1⁻¹ β) k = 0 := by
    intro β hβ k hk
    obtain ⟨⟨w, i, hwi⟩, hperp⟩ := hβ
    let tβ : Q.G := w * Q.cs.simple i * w⁻¹
    have htβ_HT : tβ ∈ HT Q T := by
      intro a ha
      have hwi' : grp Q w (simpleRoot i) = β := hwi
      simp only [tβ]
      rw [grp_conj_apply, hwi', hperp a ha]
      simp
    have htβ_para : g1⁻¹ * tβ * g1 ∈ F16.parabolic Q.cs ↑J := (hg1_HT tβ).1 htβ_HT
    have hfix_om : grp Q (g1⁻¹ * tβ * g1) (ω k) = ω k := by
      refine F49.OptStab.closure_fix Q.cs (Q.cs.simple '' ↑J) (Set.singleton (ω k)) ?_
        (g1⁻¹ * tβ * g1) htβ_para (ω k) (Set.mem_singleton _)
      rintro _ ⟨j, hj, rfl⟩ _ rfl
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp only [F16.Glue.geometricRepresentation_simple_apply, hω' k j, ite_eq_right hjk, mul_zero,
        zero_smul, sub_zero]
    have hconj : g1⁻¹ * tβ * g1 = (g1⁻¹ * w) * Q.cs.simple i * (g1⁻¹ * w)⁻¹ := by
      simp only [tβ, mul_inv_rev, inv_inv, mul_assoc]
    rw [hconj, grp_conj_apply] at hfix_om
    have hγ_eq : grp Q (g1⁻¹ * w) (simpleRoot i) = grp Q g1⁻¹ β := by
      rw [← hwi]
      simp only [grp, F16.Glue.geometricRepresentation_mul_apply]
    rw [hγ_eq] at hfix_om
    have hsm0 : (2 * F16.CoxeterMatrix.geometricForm Q.M (grp Q g1⁻¹ β) (ω k)) • grp Q g1⁻¹ β = 0 := by
      have := sub_eq_zero.mpr hfix_om
      simpa using this
    rcases smul_eq_zero.mp hsm0 with h2 | hzero
    · rw [← form_omega_eq_apply Q ω hω (grp Q g1⁻¹ β) k]
      linarith
    · exact absurd hzero (F16.Glue.root_ne_zero Q.cs ⟨g1⁻¹ * w, i, hγ_eq⟩)
  refine ⟨J, g1, by rw [hJ_card, ← ht_card, hrank], hg1_HT,
    fun j hj => ⟨h_simple_pos j hj, h_simple_Psi j hj⟩, ?_, ?_⟩
  · rintro β ⟨hβPsi, hβpos⟩
    let γ : Q.B →₀ ℝ := grp Q g1⁻¹ β
    have hγ_root : γ ∈ roots Q.cs := F16.Glue.geometricRepresentation_mem_roots Q.cs g1⁻¹ hβpos.1
    have hβ_eq : β = ∑ j ∈ J, γ j • grp Q g1 (simpleRoot j) := by
      have hγ_eq : γ = ∑ j ∈ J, γ j • simpleRoot j := by
        ext k
        rw [finset_sum_apply_f]
        by_cases hk : k ∈ J
        · rw [Finset.sum_eq_single k]
          · simp [simpleRoot]
          · intro j _ hjk; simp [simpleRoot, hjk.symm]
          · intro hk'; exact absurd hk hk'
        · rw [h_coords β hβPsi k hk, Finset.sum_eq_zero]
          intro j hj
          have hjk : k ≠ j := fun h => hk (h ▸ hj)
          simp [simpleRoot, hjk]
      calc β = grp Q g1 γ := by simp [γ, grp, F16.Glue.geometricRepresentation_apply_inv_apply]
        _ = grp Q g1 (∑ j ∈ J, γ j • simpleRoot j) := by rw [← hγ_eq]
        _ = ∑ j ∈ J, γ j • grp Q g1 (simpleRoot j) := by simp [map_sum, map_smul]
    have hγ_nn : IsNonneg γ := by
      rcases (F8.root_nonneg_or_nonpos Q.cs γ hγ_root).1 with hnn | hnp
      · exact hnn
      · exfalso
        have hv0_le : F16.CoxeterMatrix.geometricForm Q.M β v0 ≤ 0 := by
          have hsm : F16.CoxeterMatrix.geometricForm Q.M (∑ j ∈ J, γ j • grp Q g1 (simpleRoot j)) v0 =
              ∑ j ∈ J, γ j * F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) v0 := by
            simp [map_sum, map_smul]
          rw [hβ_eq, hsm]
          refine Finset.sum_nonpos fun j hj =>
            mul_nonpos_of_nonpos_of_nonneg (hnp j) (hv0_pos _ (h_simple_pos j hj)).le
        have hv0_gt := hv0_pos β hβpos
        linarith
    exact ⟨γ, fun j _ => hγ_nn j, hβ_eq⟩
  · intro β hβPsi
    let γ : Q.B →₀ ℝ := grp Q g1⁻¹ β
    have hγ_eq : γ = ∑ j ∈ J, γ j • simpleRoot j := by
      ext k
      rw [finset_sum_apply_f]
      by_cases hk : k ∈ J
      · rw [Finset.sum_eq_single k]
        · simp [simpleRoot]
        · intro j _ hjk; simp [simpleRoot, hjk.symm]
        · intro hk'; exact absurd hk hk'
      · rw [h_coords β hβPsi k hk, Finset.sum_eq_zero]
        intro j hj
        have hjk : k ≠ j := fun h => hk (h ▸ hj)
        simp [simpleRoot, hjk]
    have hβ_eq : β = ∑ j ∈ J, γ j • grp Q g1 (simpleRoot j) := by
      calc β = grp Q g1 γ := by simp [γ, grp, F16.Glue.geometricRepresentation_apply_inv_apply]
        _ = grp Q g1 (∑ j ∈ J, γ j • simpleRoot j) := by rw [← hγ_eq]
        _ = ∑ j ∈ J, γ j • grp Q g1 (simpleRoot j) := by simp [map_sum, map_smul]
    rw [hβ_eq]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨j, hj⟩, rfl⟩

open Classical in
noncomputable def posRootsFinset (Q : CoxFactor) : Finset (Q.B →₀ ℝ) :=
  (aPos Q.cs).filter IsNonneg

open Classical in
theorem mem_posRootsFinset (Q : CoxFactor) (β : Q.B →₀ ℝ) :
    β ∈ posRootsFinset Q ↔ β ∈ positiveRoots Q.cs := by
  unfold posRootsFinset
  rw [Finset.mem_filter, F16.mem_aPos]
  constructor
  · rintro ⟨h | ⟨i, rfl⟩, hnn⟩
    · exact h
    · exfalso; exact F8.Inv.not_isNonneg_neg_simpleRoot i hnn
  · intro h
    exact ⟨Or.inl h, h.2⟩

open Classical in
noncomputable def nNeg (Q : CoxFactor) (q : Q.B →₀ ℝ) : ℕ :=
  ((posRootsFinset Q).filter fun γ => F16.CoxeterMatrix.geometricForm Q.M γ q < 0).card

noncomputable def eL (Q : CoxFactor) (L : Finset Q.B) (ω : Q.B → Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  ∑ j ∈ Finset.univ.filter (· ∉ L), ω j

theorem eL_mem_closedChamber (Q : CoxFactor) (L : Finset Q.B) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) :
    eL Q L ω ∈ F8.closedChamber Q.M ∧
    F8.wallIndices Q.M (eL Q L ω) = ↑L ∧
    (∀ w : Q.G, grp Q w (eL Q L ω) = eL Q L ω ↔ w ∈ F16.parabolic Q.cs ↑L) := by
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  have hform : ∀ i, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (eL Q L ω) =
      if i ∉ L then 1 else 0 := by
    intro i
    simp only [eL, map_sum]
    rw [Finset.sum_congr rfl (fun j _ => hω' j i)]
    by_cases hi : i ∈ L
    · rw [ite_eq_right (not_not.mpr hi)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjL : j ∉ L := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h => hjL (h ▸ hi)
      simp [hij]
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hni; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hni
  have hcc : eL Q L ω ∈ F8.closedChamber Q.M := by
    intro i
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (eL Q L ω)
    rw [hform i]; split_ifs <;> norm_num
  have hwall : F8.wallIndices Q.M (eL Q L ω) = ↑L := by
    ext i
    simp only [F8.wallIndices, Set.mem_ofPred_eq, Finset.mem_coe]
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (eL Q L ω) = 0 ↔ i ∈ L
    rw [hform i]; split_ifs <;> simp_all
  refine ⟨hcc, hwall, fun w => ?_⟩
  change F8.CoxeterSystem.geometricRepresentation Q.cs w (eL Q L ω) = eL Q L ω ↔
    w ∈ F8.parabolic Q.cs ↑L
  rw [F8.fix_iff_mem_parabolic Q.cs hcc w, hwall]

theorem form_eL_nonneg (Q : CoxFactor) (L : Finset Q.B) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) {γ : Q.B →₀ ℝ} (hγ : γ ∈ positiveRoots Q.cs) :
    0 ≤ F16.CoxeterMatrix.geometricForm Q.M γ (eL Q L ω) ∧
      (F16.CoxeterMatrix.geometricForm Q.M γ (eL Q L ω) = 0 ↔ ∀ j ∉ L, γ j = 0) := by
  have hsum : F16.CoxeterMatrix.geometricForm Q.M γ (eL Q L ω) =
      ∑ j ∈ Finset.univ.filter (· ∉ L), γ j := by
    simp only [eL, map_sum]
    exact Finset.sum_congr rfl fun j _ => form_omega_eq_apply Q ω hω γ j
  rw [hsum]
  refine ⟨Finset.sum_nonneg fun j _ => hγ.2 j, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hγ.2 j)]
  simp

theorem nNeg_eq_length_of_min (Q : CoxFactor) (L : Finset Q.B) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) {y0 : Q.G}
    (hmin : ∀ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length y0 ≤ Q.cs.length (g * y0)) :
    nNeg Q (grp Q y0⁻¹ (eL Q L ω)) = Q.cs.length y0 := by
  classical
  have hinv_card := F8.inversionRoots_finite_ncard Q.cs y0⁻¹
  have hfin : (F8.inversionRoots Q.cs y0⁻¹).Finite := hinv_card.1
  have hncard : (F8.inversionRoots Q.cs y0⁻¹).ncard = Q.cs.length y0 := by
    rw [hinv_card.2, Q.cs.length_inv]
  have hL_nn : ∀ i ∈ L, IsNonneg (grp Q y0⁻¹ (simpleRoot i)) := by
    intro i hi
    apply F8.nonneg_of_length_lt Q.cs y0⁻¹ i
    have hle := hmin (Q.cs.simple i) (F16.Glue.simple_mem_parabolic Q.cs hi)
    have hne : Q.cs.length (y0⁻¹ * Q.cs.simple i) ≠ Q.cs.length y0⁻¹ :=
      Q.cs.length_mul_simple_ne y0⁻¹ i
    have hlinv : Q.cs.length (Q.cs.simple i * y0) = Q.cs.length (y0⁻¹ * Q.cs.simple i) := by
      rw [← Q.cs.length_inv (y0⁻¹ * Q.cs.simple i), mul_inv_rev, inv_inv, Q.cs.inv_simple]
    rw [Q.cs.length_inv, ← hlinv]
    omega
  have hset_eq : (↑((posRootsFinset Q).filter fun γ =>
      F16.CoxeterMatrix.geometricForm Q.M γ (grp Q y0⁻¹ (eL Q L ω)) < 0) : Set (Q.B →₀ ℝ)) =
      F8.inversionRoots Q.cs y0⁻¹ := by
    ext γ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_posRootsFinset]
    constructor
    · rintro ⟨hγpos, hlt⟩
      refine ⟨hγpos, ?_⟩
      have hsymm : F16.CoxeterMatrix.geometricForm Q.M (grp Q y0 γ) (eL Q L ω) < 0 := by
        have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs y0 γ (grp Q y0⁻¹ (eL Q L ω))
        have hinv_app : F16.CoxeterSystem.geometricRepresentation Q.cs y0 (grp Q y0⁻¹ (eL Q L ω)) =
            eL Q L ω := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs y0 (eL Q L ω)
        rw [hinv_app] at hm
        change F16.CoxeterMatrix.geometricForm Q.M (grp Q y0 γ) (eL Q L ω) =
          F16.CoxeterMatrix.geometricForm Q.M γ (grp Q y0⁻¹ (eL Q L ω)) at hm
        linarith
      have hroot' := F16.Glue.geometricRepresentation_mem_roots Q.cs y0 hγpos.1
      rcases (F8.root_nonneg_or_nonpos Q.cs _ hroot').1 with hnn | hnp
      · exfalso
        have hge := (form_eL_nonneg Q L ω hω ⟨hroot', hnn⟩).1
        simp only [grp] at hsymm
        linarith
      · change F8.IsNonpos (grp Q y0⁻¹⁻¹ γ)
        simp only [inv_inv]
        exact hnp
    · rintro ⟨hγpos, hnp⟩
      refine ⟨hγpos, ?_⟩
      have hβ : -grp Q y0 γ ∈ positiveRoots Q.cs := by
        refine ⟨(F8.neg_mem_roots_iff Q.cs _).mpr (F16.Glue.geometricRepresentation_mem_roots Q.cs y0 hγpos.1),
          fun k => ?_⟩
        have hk : F8.CoxeterSystem.geometricRepresentation Q.cs y0 γ k ≤ 0 := by
          simpa [inv_inv] using hnp k
        simp only [Finsupp.neg_apply, grp]
        exact neg_nonneg.mpr hk
      have hge := (form_eL_nonneg Q L ω hω hβ).1
      have hne0 : F16.CoxeterMatrix.geometricForm Q.M (-grp Q y0 γ) (eL Q L ω) ≠ 0 := by
        intro h0
        have hj0 := (form_eL_nonneg Q L ω hω hβ).2.mp h0
        have hβ_sum : -grp Q y0 γ = ∑ i ∈ L, (-grp Q y0 γ) i • simpleRoot i := by
          ext k
          rw [finset_sum_apply_f]
          by_cases hk : k ∈ L
          · rw [Finset.sum_eq_single k]
            · simp [simpleRoot]
            · intro i _ hik; simp [simpleRoot, hik.symm]
            · intro hk'; exact absurd hk hk'
          · rw [hj0 k hk, Finset.sum_eq_zero]
            intro i hi
            have hik : k ≠ i := fun h => hk (h ▸ hi)
            simp [simpleRoot, hik]
        have hneg_γ : -γ = ∑ i ∈ L, (-grp Q y0 γ) i • grp Q y0⁻¹ (simpleRoot i) := by
          calc -γ = grp Q y0⁻¹ (-grp Q y0 γ) := by
                rw [map_neg]
                simp [grp]
            _ = grp Q y0⁻¹ (∑ i ∈ L, (-grp Q y0 γ) i • simpleRoot i) := by rw [← hβ_sum]
            _ = ∑ i ∈ L, (-grp Q y0 γ) i • grp Q y0⁻¹ (simpleRoot i) := by simp [map_sum, map_smul]
        have hγ_np : F8.IsNonpos γ := fun k => by
          have hk0 : 0 ≤ (-γ) k := by
            rw [hneg_γ, finset_sum_apply_f]
            refine Finset.sum_nonneg fun i hi => ?_
            rw [Finsupp.smul_apply, smul_eq_mul]
            exact mul_nonneg (hβ.2 i) (hL_nn i hi k)
          simpa using hk0
        exact (F8.root_nonneg_or_nonpos Q.cs γ hγpos.1).2 ⟨hγpos.2, hγ_np⟩
      have hpos : 0 < F16.CoxeterMatrix.geometricForm Q.M (-grp Q y0 γ) (eL Q L ω) :=
        lt_of_le_of_ne hge (Ne.symm hne0)
      have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs y0 γ (grp Q y0⁻¹ (eL Q L ω))
      have hinv_app : F16.CoxeterSystem.geometricRepresentation Q.cs y0 (grp Q y0⁻¹ (eL Q L ω)) =
          eL Q L ω := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs y0 (eL Q L ω)
      rw [hinv_app] at hm
      change F16.CoxeterMatrix.geometricForm Q.M (grp Q y0 γ) (eL Q L ω) =
        F16.CoxeterMatrix.geometricForm Q.M γ (grp Q y0⁻¹ (eL Q L ω)) at hm
      rw [← hm]
      rw [map_neg, LinearMap.neg_apply] at hpos
      linarith
  rw [← hncard, ← hset_eq, Set.ncard_coe_finset]
  rfl

theorem nNeg_refl_gt (Q : CoxFactor) {p : Q.B →₀ ℝ} {t : Q.G} (hp : p ∈ positiveRoots Q.cs)
    (ht : F16.IsRootReflection Q.cs p t) {q : Q.B →₀ ℝ}
    (hpq : 0 < F16.CoxeterMatrix.geometricForm Q.M p q) :
    nNeg Q q < nNeg Q (grp Q t q) := by
  classical
  obtain ⟨w, i, hwi, rfl⟩ := ht
  have ht_apply : ∀ v, grp Q (w * Q.cs.simple i * w⁻¹) v =
      v - (2 * F16.CoxeterMatrix.geometricForm Q.M p v) • p := fun v => by
    rw [← hwi]
    exact F8.geometricRepresentation_conj_apply Q.cs w i v
  have ht_inv : (w * Q.cs.simple i * w⁻¹) * (w * Q.cs.simple i * w⁻¹) = 1 := by
    calc (w * Q.cs.simple i * w⁻¹) * (w * Q.cs.simple i * w⁻¹)
        = w * (Q.cs.simple i * Q.cs.simple i) * w⁻¹ := by group
      _ = 1 := by rw [Q.cs.simple_mul_simple_self, mul_one, mul_inv_cancel]
  have ht2 : ∀ v, grp Q (w * Q.cs.simple i * w⁻¹) (grp Q (w * Q.cs.simple i * w⁻¹) v) = v := fun v => by
    simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply, ht_inv,
      F16.Glue.geometricRepresentation_one_apply]
  have ht2' : ∀ v, F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹)
      (F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹) v) = v := ht2
  let Np := (posRootsFinset Q).filter fun γ => F8.IsNonpos (grp Q (w * Q.cs.simple i * w⁻¹) γ)
  let A0 := (posRootsFinset Q).filter fun γ => F16.CoxeterMatrix.geometricForm Q.M γ q < 0
  let A1 := (posRootsFinset Q).filter fun γ =>
    F16.CoxeterMatrix.geometricForm Q.M γ (grp Q (w * Q.cs.simple i * w⁻¹) q) < 0
  have hsplit0 : A0.card = (A0.filter (· ∈ Np)).card + (A0.filter (· ∉ Np)).card :=
    (Finset.card_filter_add_card_filter_not (s := A0) (p := (· ∈ Np))).symm
  have hsplit1 : A1.card = (A1.filter (· ∈ Np)).card + (A1.filter (· ∉ Np)).card :=
    (Finset.card_filter_add_card_filter_not (s := A1) (p := (· ∈ Np))).symm
  have hout_eq : (A0.filter (· ∉ Np)).card = (A1.filter (· ∉ Np)).card := by
    refine Finset.card_bij (fun γ _ => grp Q (w * Q.cs.simple i * w⁻¹) γ) ?_ ?_ ?_
    · intro γ hγ
      rw [Finset.mem_filter, Finset.mem_filter] at hγ
      obtain ⟨⟨hγpos, hγq⟩, hnotNp⟩ := hγ
      rw [mem_posRootsFinset] at hγpos
      have hγ'root : grp Q (w * Q.cs.simple i * w⁻¹) γ ∈ roots Q.cs :=
        F16.Glue.geometricRepresentation_mem_roots Q.cs _ hγpos.1
      have hnot_np : ¬ F8.IsNonpos (grp Q (w * Q.cs.simple i * w⁻¹) γ) := by
        intro hnp
        apply hnotNp
        exact Finset.mem_filter.mpr ⟨(mem_posRootsFinset Q γ).mpr hγpos, hnp⟩
      have hγ'nn : IsNonneg (grp Q (w * Q.cs.simple i * w⁻¹) γ) :=
        ((F8.root_nonneg_or_nonpos Q.cs _ hγ'root).1).resolve_right hnot_np
      have hγ'pos : grp Q (w * Q.cs.simple i * w⁻¹) γ ∈ positiveRoots Q.cs := ⟨hγ'root, hγ'nn⟩
      have hγ'notNp : grp Q (w * Q.cs.simple i * w⁻¹) γ ∉ Np := by
        intro hmem
        have hnp := (Finset.mem_filter.mp hmem).2
        rw [ht2] at hnp
        exact (F8.root_nonneg_or_nonpos Q.cs γ hγpos.1).2 ⟨hγpos.2, hnp⟩
      have hγ'q : F16.CoxeterMatrix.geometricForm Q.M (grp Q (w * Q.cs.simple i * w⁻¹) γ)
          (grp Q (w * Q.cs.simple i * w⁻¹) q) < 0 := by
        simpa [grp, F16.Glue.geometricForm_geometricRepresentation] using hγq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_posRootsFinset Q _).mpr hγ'pos, hγ'q⟩, hγ'notNp⟩
    · intro a _ b _ hab
      exact F16.Glue.geometricRepresentation_apply_injective Q.cs _ hab
    · intro γ' hγ'
      rw [Finset.mem_filter, Finset.mem_filter] at hγ'
      obtain ⟨⟨hγ'pos, hγ'q⟩, hnotNp⟩ := hγ'
      rw [mem_posRootsFinset] at hγ'pos
      have hγroot : grp Q (w * Q.cs.simple i * w⁻¹) γ' ∈ roots Q.cs :=
        F16.Glue.geometricRepresentation_mem_roots Q.cs _ hγ'pos.1
      have hnot_np : ¬ F8.IsNonpos (grp Q (w * Q.cs.simple i * w⁻¹) γ') := by
        intro hnp
        apply hnotNp
        exact Finset.mem_filter.mpr ⟨(mem_posRootsFinset Q γ').mpr hγ'pos, hnp⟩
      have hγnn : IsNonneg (grp Q (w * Q.cs.simple i * w⁻¹) γ') :=
        ((F8.root_nonneg_or_nonpos Q.cs _ hγroot).1).resolve_right hnot_np
      refine ⟨grp Q (w * Q.cs.simple i * w⁻¹) γ', ?_, ht2 γ'⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨(mem_posRootsFinset Q _).mpr ⟨hγroot, hγnn⟩, ?_⟩, ?_⟩
      · have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹)
          (grp Q (w * Q.cs.simple i * w⁻¹) γ') q
        simp only [grp] at hm hγ'q ⊢
        rw [ht2'] at hm
        linarith
      · intro hmem
        have hnp := (Finset.mem_filter.mp hmem).2
        rw [ht2] at hnp
        exact (F8.root_nonneg_or_nonpos Q.cs γ' hγ'pos.1).2 ⟨hγ'pos.2, hnp⟩
  have hin_ssub : A0.filter (· ∈ Np) ⊂ A1.filter (· ∈ Np) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro γ hγ
      rw [Finset.mem_filter, Finset.mem_filter] at hγ
      obtain ⟨⟨hγpos, hγq⟩, hγNp⟩ := hγ
      have hγpos' := (mem_posRootsFinset Q γ).mp hγpos
      have hγnp : F8.IsNonpos (grp Q (w * Q.cs.simple i * w⁻¹) γ) := (Finset.mem_filter.mp hγNp).2
      let γ' : Q.B →₀ ℝ := -grp Q (w * Q.cs.simple i * w⁻¹) γ
      have hsum : γ + γ' = (2 * F16.CoxeterMatrix.geometricForm Q.M p γ) • p := by
        simp only [γ', ht_apply]; module
      have hsum_nn : IsNonneg (γ + γ') := fun k => by
        rw [Finsupp.add_apply]
        have h1 := hγpos'.2 k
        have h2 : 0 ≤ γ' k := by simpa [γ'] using hγnp k
        linarith
      have hsum_ne : γ + γ' ≠ 0 := by
        intro h0
        have hγeq : γ = -γ' := eq_neg_of_add_eq_zero_left h0
        have hγ_np : F8.IsNonpos γ := fun k => by
          rw [hγeq, Finsupp.neg_apply]
          have h2 : 0 ≤ γ' k := by simpa [γ'] using hγnp k
          linarith
        exact (F8.root_nonneg_or_nonpos Q.cs γ hγpos'.1).2 ⟨hγpos'.2, hγ_np⟩
      have hpγ_pos : 0 < F16.CoxeterMatrix.geometricForm Q.M p γ := by
        by_contra hle
        rw [not_lt] at hle
        obtain ⟨k0, hk0⟩ := Finsupp.support_nonempty_iff.mpr hsum_ne
        have h1 : 0 < (γ + γ') k0 :=
          lt_of_le_of_ne (hsum_nn k0) (Ne.symm (Finsupp.mem_support_iff.mp hk0))
        rw [hsum, Finsupp.smul_apply, smul_eq_mul] at h1
        have h2 : (2 * F16.CoxeterMatrix.geometricForm Q.M p γ) * p k0 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp.2 k0)
        linarith
      have hγ'_pos : 0 < F16.CoxeterMatrix.geometricForm Q.M γ' q := by
        have hsum_q : F16.CoxeterMatrix.geometricForm Q.M (γ + γ') q =
            (2 * F16.CoxeterMatrix.geometricForm Q.M p γ) *
              F16.CoxeterMatrix.geometricForm Q.M p q := by
          rw [hsum, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [map_add, LinearMap.add_apply] at hsum_q
        have hprod : 0 < (2 * F16.CoxeterMatrix.geometricForm Q.M p γ) *
            F16.CoxeterMatrix.geometricForm Q.M p q := mul_pos (by linarith) hpq
        linarith
      have hγ'_neg : F16.CoxeterMatrix.geometricForm Q.M γ (grp Q (w * Q.cs.simple i * w⁻¹) q) < 0 := by
        have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹)
          (grp Q (w * Q.cs.simple i * w⁻¹) γ) q
        simp only [grp] at hm ⊢
        rw [ht2'] at hm
        have hneg : F16.CoxeterMatrix.geometricForm Q.M (grp Q (w * Q.cs.simple i * w⁻¹) γ) q =
            -F16.CoxeterMatrix.geometricForm Q.M γ' q := by
          simp only [γ', map_neg, LinearMap.neg_apply, neg_neg]
        simp only [grp] at hneg
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hγpos, hγ'_neg⟩, hγNp⟩
    · intro heq
      have hp_mem : p ∈ A1.filter (· ∈ Np) := by
        have htp : grp Q (w * Q.cs.simple i * w⁻¹) p = -p := by
          have hself : F16.CoxeterMatrix.geometricForm Q.M p p = 1 :=
            F8.Roots.form_self_of_mem_roots Q.cs hp.1
          rw [ht_apply p, hself]
          module
        have hp_Np : p ∈ Np := by
          refine Finset.mem_filter.mpr ⟨(mem_posRootsFinset Q p).mpr hp, fun k => ?_⟩
          rw [htp, Finsupp.neg_apply]
          linarith [hp.2 k]
        have hp_A1 : p ∈ A1 := by
          refine Finset.mem_filter.mpr ⟨(mem_posRootsFinset Q p).mpr hp, ?_⟩
          have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹)
            (grp Q (w * Q.cs.simple i * w⁻¹) p) q
          simp only [grp] at hm ⊢
          rw [ht2', show F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹) p = -p from htp,
            map_neg, LinearMap.neg_apply] at hm
          linarith
        exact Finset.mem_filter.mpr ⟨hp_A1, hp_Np⟩
      rw [← heq] at hp_mem
      have hp_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_mem).1).2
      linarith
  have hlt := Finset.card_lt_card hin_ssub
  change A0.card < A1.card
  omega

theorem length_mul_rootRefl_lt (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) (z : Q.G) {β : Q.B →₀ ℝ} (hβ : β ∈ positiveRoots Q.cs)
    (t : Q.G) (ht : F16.IsRootReflection Q.cs β t)
    (hneg : F8.IsNonpos (grp Q z β)) :
    Q.cs.length (z * t) < Q.cs.length z := by
  have hmin0 : ∀ (y : Q.G), ∀ g ∈ F16.parabolic Q.cs (∅ : Set Q.B),
      Q.cs.length y ≤ Q.cs.length (g * y) := by
    intro y g hg
    rw [F16.Glue.parabolic_empty, Subgroup.mem_bot] at hg
    subst hg
    simp
  have h1 := nNeg_eq_length_of_min Q ∅ ω hω (y0 := z) (by simpa using hmin0 z)
  have h2 := nNeg_eq_length_of_min Q ∅ ω hω (y0 := z * t) (by simpa using hmin0 (z * t))
  have hβ' : -grp Q z β ∈ positiveRoots Q.cs := by
    refine ⟨(F8.neg_mem_roots_iff Q.cs _).mpr (F16.Glue.geometricRepresentation_mem_roots Q.cs z hβ.1),
      fun k => ?_⟩
    simpa [grp] using hneg k
  have hpos_e : 0 < F16.CoxeterMatrix.geometricForm Q.M (-grp Q z β) (eL Q ∅ ω) := by
    have hge := (form_eL_nonneg Q ∅ ω hω hβ').1
    have hne0 : F16.CoxeterMatrix.geometricForm Q.M (-grp Q z β) (eL Q ∅ ω) ≠ 0 := by
      intro h0
      have hj0 := (form_eL_nonneg Q ∅ ω hω hβ').2.mp h0
      have h0vec : -grp Q z β = 0 := by
        ext k
        exact hj0 k (Finset.notMem_empty k)
      exact F16.Glue.root_ne_zero Q.cs hβ'.1 h0vec
    exact lt_of_le_of_ne hge (Ne.symm hne0)
  have hgt_e : 0 < F16.CoxeterMatrix.geometricForm Q.M β (grp Q (z * t)⁻¹ (eL Q ∅ ω)) := by
    obtain ⟨w, i, hwi, rfl⟩ := ht
    have hinv_t : (w * Q.cs.simple i * w⁻¹)⁻¹ = w * Q.cs.simple i * w⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, Q.cs.inv_simple, mul_assoc]
    have hact' : grp Q (z * (w * Q.cs.simple i * w⁻¹)) β = -grp Q z β := by
      have hrefl : grp Q (w * Q.cs.simple i * w⁻¹) β = -β := by
        rw [← hwi, grp_conj_apply]
        simp only [grp]
        rw [F16.Glue.geometricForm_root_self Q.cs w i]
        module
      change F16.CoxeterSystem.geometricRepresentation Q.cs (z * (w * Q.cs.simple i * w⁻¹)) β = -grp Q z β
      rw [F16.Glue.geometricRepresentation_mul_apply]
      have hrefl' : F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹) β = -β := hrefl
      rw [hrefl', map_neg]
      rfl
    have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs
      (z * (w * Q.cs.simple i * w⁻¹)) β (grp Q (z * (w * Q.cs.simple i * w⁻¹))⁻¹ (eL Q ∅ ω))
    have hinv_app : F16.CoxeterSystem.geometricRepresentation Q.cs (z * (w * Q.cs.simple i * w⁻¹))
        (grp Q (z * (w * Q.cs.simple i * w⁻¹))⁻¹ (eL Q ∅ ω)) = eL Q ∅ ω :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs (z * (w * Q.cs.simple i * w⁻¹)) (eL Q ∅ ω)
    rw [hinv_app] at hm
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q (z * (w * Q.cs.simple i * w⁻¹)) β) (eL Q ∅ ω) =
      F16.CoxeterMatrix.geometricForm Q.M β (grp Q (z * (w * Q.cs.simple i * w⁻¹))⁻¹ (eL Q ∅ ω)) at hm
    rw [← hm, hact']
    exact hpos_e
  have hgt := nNeg_refl_gt Q hβ ht hgt_e
  have hmul_eq : grp Q t (grp Q (z * t)⁻¹ (eL Q ∅ ω)) = grp Q z⁻¹ (eL Q ∅ ω) := by
    obtain ⟨w, i, _, rfl⟩ := ht
    have hinv_t : (w * Q.cs.simple i * w⁻¹)⁻¹ = w * Q.cs.simple i * w⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, Q.cs.inv_simple, mul_assoc]
    have ht_sq : (w * Q.cs.simple i * w⁻¹) * (w * Q.cs.simple i * w⁻¹) = 1 := by
      calc (w * Q.cs.simple i * w⁻¹) * (w * Q.cs.simple i * w⁻¹)
          = w * (Q.cs.simple i * Q.cs.simple i) * w⁻¹ := by group
        _ = 1 := by rw [Q.cs.simple_mul_simple_self, mul_one, mul_inv_cancel]
    have heq : (w * Q.cs.simple i * w⁻¹) * (z * (w * Q.cs.simple i * w⁻¹))⁻¹ = z⁻¹ := by
      calc (w * Q.cs.simple i * w⁻¹) * (z * (w * Q.cs.simple i * w⁻¹))⁻¹
          = (w * Q.cs.simple i * w⁻¹) * ((w * Q.cs.simple i * w⁻¹)⁻¹ * z⁻¹) := by rw [mul_inv_rev]
        _ = (w * Q.cs.simple i * w⁻¹) * ((w * Q.cs.simple i * w⁻¹) * z⁻¹) := by rw [hinv_t]
        _ = ((w * Q.cs.simple i * w⁻¹) * (w * Q.cs.simple i * w⁻¹)) * z⁻¹ := (mul_assoc _ _ _).symm
        _ = z⁻¹ := by rw [ht_sq, one_mul]
    simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply, heq]
  rw [hmul_eq] at hgt
  omega

theorem lemma_DC (Q : CoxFactor) (L : Finset Q.B) (ω : Q.B → Q.B →₀ ℝ)
    (hω : F8.IsFundamentalWeights Q.M ω) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi)
    (x : Q.G) (hxmin : ∀ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length x ≤ Q.cs.length (g * x))
    (hxpos : ∀ β ∈ PsiT Q T ∩ positiveRoots Q.cs, grp Q x β ∈ positiveRoots Q.cs)
    (h : Q.G) (hh : h ∈ HT Q T) (y0 : Q.G) (hy0 : ∃ g ∈ F16.parabolic Q.cs ↑L, y0 = g * x * h)
    (hy0min : ∀ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length y0 ≤ Q.cs.length (g * y0))
    (hne : y0 * x⁻¹ ∉ F16.parabolic Q.cs ↑L) :
    Q.cs.length x < Q.cs.length y0 := by
  classical
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  obtain ⟨J, g1, _, hg1_HT, hg1_pos, _, _⟩ := exists_para_HT Q ω hω T hT
  obtain ⟨gL, hgL, rfl⟩ := hy0
  have hlen_x := nNeg_eq_length_of_min Q L ω hω hxmin
  have hlen_y0 := nNeg_eq_length_of_min Q L ω hω hy0min
  have hy0_inv : grp Q (gL * x * h)⁻¹ (eL Q L ω) = grp Q h⁻¹ (grp Q x⁻¹ (eL Q L ω)) := by
    have hgL_fix : grp Q gL⁻¹ (eL Q L ω) = eL Q L ω :=
      (eL_mem_closedChamber Q L ω hω).2.2 gL⁻¹ |>.mpr (Subgroup.inv_mem _ hgL)
    calc grp Q (gL * x * h)⁻¹ (eL Q L ω)
        = grp Q (h⁻¹ * (x⁻¹ * gL⁻¹)) (eL Q L ω) := by simp only [mul_inv_rev, mul_assoc]
      _ = grp Q h⁻¹ (grp Q x⁻¹ (grp Q gL⁻¹ (eL Q L ω))) := by
          simp only [grp, F16.Glue.geometricRepresentation_mul_apply]
      _ = grp Q h⁻¹ (grp Q x⁻¹ (eL Q L ω)) := by rw [hgL_fix]
  let q0 : Q.B →₀ ℝ := grp Q x⁻¹ (eL Q L ω)
  let r0 : Q.B →₀ ℝ := grp Q g1⁻¹ q0
  have hr0_nn : ∀ j ∈ J, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0 := by
    intro j hj
    have hsymm : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0 =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q x (grp Q g1 (simpleRoot j))) (eL Q L ω) := by
      have h1 := F16.Glue.geometricForm_geometricRepresentation Q.cs g1 (simpleRoot j) r0
      have h1_app : F16.CoxeterSystem.geometricRepresentation Q.cs g1 r0 = q0 :=
        F16.Glue.geometricRepresentation_apply_inv_apply Q.cs g1 q0
      rw [h1_app] at h1
      have h2 := F16.Glue.geometricForm_geometricRepresentation Q.cs x (grp Q g1 (simpleRoot j)) q0
      have h2_app : F16.CoxeterSystem.geometricRepresentation Q.cs x q0 = eL Q L ω :=
        F16.Glue.geometricRepresentation_apply_inv_apply Q.cs x (eL Q L ω)
      rw [h2_app] at h2
      change F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) q0 =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0 at h1
      change F16.CoxeterMatrix.geometricForm Q.M (grp Q x (grp Q g1 (simpleRoot j))) (eL Q L ω) =
        F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) q0 at h2
      rw [h2, h1]
    rw [hsymm]
    exact (form_eL_nonneg Q L ω hω (hxpos _ ⟨(hg1_pos j hj).2, (hg1_pos j hj).1⟩)).1
  have hq_ne : grp Q h⁻¹ q0 ≠ q0 := by
    intro heq
    apply hne
    have hfix_eL : grp Q ((gL * x * h) * x⁻¹) (eL Q L ω) = eL Q L ω := by
      have h1 : grp Q h (grp Q h⁻¹ q0) = grp Q h q0 := congrArg (grp Q h) heq
      simp only [grp, F16.Glue.geometricRepresentation_apply_inv_apply] at h1
      have h2 : grp Q x (grp Q h q0) = grp Q x q0 := congrArg (grp Q x) h1.symm
      simp only [grp, q0, F16.Glue.geometricRepresentation_apply_inv_apply] at h2
      have hgL_fix : grp Q gL (eL Q L ω) = eL Q L ω :=
        (eL_mem_closedChamber Q L ω hω).2.2 gL |>.mpr hgL
      have h3 : grp Q ((gL * x * h) * x⁻¹) (eL Q L ω) =
          grp Q gL (grp Q x (grp Q h (grp Q x⁻¹ (eL Q L ω)))) := by
        simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc]
      rw [h3, show grp Q x (grp Q h (grp Q x⁻¹ (eL Q L ω))) = eL Q L ω from h2, hgL_fix]
    exact ((eL_mem_closedChamber Q L ω hω).2.2 _).mp hfix_eL
  let nJ : (Q.B →₀ ℝ) → ℕ := fun r =>
    ((posRootsFinset Q).filter fun γ => (∀ i ∉ J, γ i = 0) ∧
      F16.CoxeterMatrix.geometricForm Q.M γ r < 0).card
  have hclaim : ∀ m : ℕ, ∀ k ∈ F16.parabolic Q.cs ↑J,
      nJ (grp Q k⁻¹ r0) ≤ m → grp Q k⁻¹ r0 ≠ r0 →
        nNeg Q q0 < nNeg Q (grp Q (g1 * k⁻¹ * g1⁻¹) q0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k hk hm hkne
      let r : Q.B →₀ ℝ := grp Q k⁻¹ r0
      have hex_j : ∃ j ∈ J, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r < 0 := by
        by_contra hcon
        push Not at hcon
        let eJ : Q.B →₀ ℝ := eL Q J ω
        have heJ_fix : grp Q k⁻¹ eJ = eJ :=
          ((eL_mem_closedChamber Q J ω hω).2.2 k⁻¹).mpr (Subgroup.inv_mem _ hk)
        -- Choose C large enough so r0 + C • eJ and r + C • eJ lie in closedChamber
        let C : ℝ := (∑ i : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r0| +
          ∑ i : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r|) + 1
        have hC_pos : 0 < C := by
          have : 0 ≤ ∑ i : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r0| +
              ∑ i : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r| :=
            add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          linarith
        have h_le_C : ∀ (v : Q.B →₀ ℝ) (i : Q.B),
            (∀ j ∈ J, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) v) →
            (∀ x : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot x) v| ≤ C) →
            0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (v + C • eJ) := by
          intro v i hvJ hvC
          rw [map_add, map_smul, smul_eq_mul]
          have heJi : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) eJ =
              if i ∉ J then 1 else 0 := by
            simp only [eJ, eL, map_sum]
            rw [Finset.sum_congr rfl (fun j _ => hω' j i)]
            by_cases hi : i ∈ J
            · rw [ite_eq_right (not_not.mpr hi)]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjJ : j ∉ J := (Finset.mem_filter.mp hj).2
              simp [show i ≠ j from fun h => hjJ (h ▸ hi)]
            · rw [ite_eq_left hi, Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji])
                (fun hni => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hni)]
              simp
          rw [heJi]
          split_ifs with hi
          · linarith [hvJ i hi]
          · have h1 := neg_le_abs (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v)
            have h2 := hvC i
            linarith
        have hr0_C : r0 + C • eJ ∈ F8.closedChamber Q.M := by
          intro i
          apply h_le_C r0 i hr0_nn
          intro x
          have h1 : |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot x) r0| ≤
              ∑ j : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0| :=
            Finset.single_le_sum (f := fun j => |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ x)
          have h2 : 0 ≤ ∑ j : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
        have hr_C : r + C • eJ ∈ F8.closedChamber Q.M := by
          intro i
          apply h_le_C r i hcon
          intro x
          have h1 : |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot x) r| ≤
              ∑ j : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r| :=
            Finset.single_le_sum (f := fun j => |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ x)
          have h2 : 0 ≤ ∑ j : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
        have hact_C : grp Q k⁻¹ (r0 + C • eJ) = r + C • eJ := by
          rw [map_add, map_smul, heJ_fix]
        have hact_C' : F8.CoxeterSystem.geometricRepresentation Q.cs k⁻¹ (r0 + C • eJ) = r + C • eJ :=
          hact_C
        have heq_C := F8.eq_of_mem_closedChamber Q.cs hr0_C (by rw [hact_C']; exact hr_C)
        rw [hact_C'] at heq_C
        exact hkne (add_right_cancel heq_C)
      obtain ⟨j, hjJ, hjr⟩ := hex_j
      let k1 : Q.G := k * Q.cs.simple j
      have hk1 : k1 ∈ F16.parabolic Q.cs ↑J :=
        Subgroup.mul_mem _ hk (F16.Glue.simple_mem_parabolic Q.cs hjJ)
      let r1 : Q.B →₀ ℝ := grp Q k1⁻¹ r0
      have hr1_eq : r1 = grp Q (Q.cs.simple j) r := by
        simp only [r1, r, k1, mul_inv_rev, Q.cs.inv_simple, grp,
          F16.Glue.geometricRepresentation_mul_apply]
      have hsr_nJ : nJ r1 + 1 ≤ nJ r := by
        let S1 := (posRootsFinset Q).filter fun γ => (∀ i ∉ J, γ i = 0) ∧
          F16.CoxeterMatrix.geometricForm Q.M γ r1 < 0
        let S0 := (posRootsFinset Q).filter fun γ => (∀ i ∉ J, γ i = 0) ∧
          F16.CoxeterMatrix.geometricForm Q.M γ r < 0
        have hsub : S1.image (grp Q (Q.cs.simple j)) ⊆ S0.erase (simpleRoot j) := by
          intro γ' hγ'
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
          rw [Finset.mem_filter] at hγ
          obtain ⟨hγpos, hγJ, hγr1⟩ := hγ
          rw [mem_posRootsFinset] at hγpos
          have hγ_ne_j : γ ≠ simpleRoot j := by
            intro rfl
            have h1 : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r1 =
                -F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r := by
              rw [hr1_eq]
              have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (Q.cs.simple j)
                (simpleRoot j) r
              simp only [F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg,
                LinearMap.neg_apply] at hm
              simp only [grp] at hm ⊢
              linarith
            linarith
          have hinv_γ : grp Q (Q.cs.simple j) γ ∈ positiveRoots Q.cs ∧
              grp Q (Q.cs.simple j) γ ≠ simpleRoot j := by
            have hT : F8.TitsFacts Q.cs :=
              ⟨fun w i h => F8.nonneg_of_length_lt Q.cs w i h,
               fun w i h => F8.nonpos_of_length_gt Q.cs w i h,
               F8.root_nonneg_or_nonpos Q.cs⟩
            exact F8.Inv.simple_apply_mem_positiveRoots Q.cs hT j hγpos hγ_ne_j
          rw [Finset.mem_erase]
          refine ⟨hinv_γ.2, Finset.mem_filter.mpr ⟨(mem_posRootsFinset Q _).mpr hinv_γ.1, ?_, ?_⟩⟩
          · intro l hl
            have hlj : l ≠ j := fun h => hl (h ▸ hjJ)
            change (F8.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple j) γ) l = 0
            rw [F8.Inv.simple_apply_apply_of_ne Q.cs j γ hlj]
            exact hγJ l hl
          · have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (Q.cs.simple j) γ r1
            have hsj2 : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple j) r1 = r := by
              rw [hr1_eq]
              simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply,
                Q.cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
            rw [hsj2] at hm
            change F16.CoxeterMatrix.geometricForm Q.M (grp Q (Q.cs.simple j) γ) r =
              F16.CoxeterMatrix.geometricForm Q.M γ r1 at hm
            rw [hm]
            exact hγr1
        have hmem_j : simpleRoot j ∈ S0 := by
          refine Finset.mem_filter.mpr ⟨(mem_posRootsFinset Q _).mpr
            ⟨F16.Glue.simpleRoot_mem_roots Q.cs j, F8.Inv.isNonneg_simpleRoot j⟩, ?_, hjr⟩
          intro l hl
          have hlj : l ≠ j := fun h => hl (h ▸ hjJ)
          simp [simpleRoot, hlj]
        have hcard1 := Finset.card_le_card hsub
        change (Finset.image (⇑(F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple j))) S1).card ≤
          (S0.erase (simpleRoot j)).card at hcard1
        rw [Finset.card_image_of_injective S1
          (F16.Glue.geometricRepresentation_apply_injective Q.cs (Q.cs.simple j)),
          Finset.card_erase_of_mem hmem_j] at hcard1
        have hS0pos : 0 < S0.card := Finset.card_pos.mpr ⟨simpleRoot j, hmem_j⟩
        change S1.card + 1 ≤ S0.card
        omega
      have hpj := (hg1_pos j hjJ).1
      let tp : Q.G := g1 * Q.cs.simple j * g1⁻¹
      have htp : F16.IsRootReflection Q.cs (grp Q g1 (simpleRoot j)) tp := ⟨g1, j, rfl, rfl⟩
      have hq_step : nNeg Q (grp Q (g1 * k1⁻¹ * g1⁻¹) q0) < nNeg Q (grp Q (g1 * k⁻¹ * g1⁻¹) q0) := by
        have hact : grp Q tp (grp Q (g1 * k1⁻¹ * g1⁻¹) q0) = grp Q (g1 * k⁻¹ * g1⁻¹) q0 := by
          simp only [tp, grp, ← F16.Glue.geometricRepresentation_mul_apply]
          have heq : (g1 * Q.cs.simple j * g1⁻¹) * (g1 * k1⁻¹ * g1⁻¹) = g1 * k⁻¹ * g1⁻¹ := by
            simp only [k1, mul_inv_rev, Q.cs.inv_simple]
            calc g1 * Q.cs.simple j * g1⁻¹ * (g1 * (Q.cs.simple j * k⁻¹) * g1⁻¹)
                = g1 * (Q.cs.simple j * Q.cs.simple j) * k⁻¹ * g1⁻¹ := by group
              _ = g1 * k⁻¹ * g1⁻¹ := by rw [Q.cs.simple_mul_simple_self, mul_one]
          rw [heq]
        rw [← hact]
        apply nNeg_refl_gt Q hpj htp
        have hsymm : F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j))
            (grp Q (g1 * k1⁻¹ * g1⁻¹) q0) =
            F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r1 := by
          have h1 : grp Q (g1 * k1⁻¹ * g1⁻¹) q0 = grp Q g1 r1 := by
            simp only [r1, r0, grp, ← F16.Glue.geometricRepresentation_mul_apply]
            have heq : g1 * k1⁻¹ * g1⁻¹ = g1 * (k1⁻¹ * g1⁻¹) := by group
            rw [heq]
          rw [h1]
          exact F16.Glue.geometricForm_geometricRepresentation Q.cs g1 (simpleRoot j) r1
        rw [hsymm, hr1_eq]
        have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs (Q.cs.simple j)
          (simpleRoot j) r
        simp only [F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg,
          LinearMap.neg_apply] at hm
        simp only [grp] at hm ⊢
        linarith
      by_cases hr1_eq_r0 : r1 = r0
      · have hq1_eq : grp Q (g1 * k1⁻¹ * g1⁻¹) q0 = q0 := by
          have h1 : grp Q (g1 * k1⁻¹ * g1⁻¹) q0 = grp Q g1 r1 := by
            simp only [r1, r0, grp, ← F16.Glue.geometricRepresentation_mul_apply]
            group
          rw [h1, hr1_eq_r0]
          dsimp only [r0]
          simp [grp]
        rw [hq1_eq] at hq_step
        exact hq_step
      · have hlt_nJ : nJ r1 < m := by dsimp only [r] at hsr_nJ; omega
        have ih_step := ih (nJ r1) hlt_nJ k1 hk1 le_rfl hr1_eq_r0
        exact lt_trans ih_step hq_step
  have hk : g1⁻¹ * h * g1 ∈ F16.parabolic Q.cs ↑J := (hg1_HT h).mp hh
  have hkne : grp Q (g1⁻¹ * h * g1)⁻¹ r0 ≠ r0 := by
    intro heq
    apply hq_ne
    have h1 := congrArg (grp Q g1) heq
    have hl : grp Q g1 (grp Q (g1⁻¹ * h * g1)⁻¹ r0) = grp Q h⁻¹ q0 := by
      simp only [r0, grp, ← F16.Glue.geometricRepresentation_mul_apply]
      have heq' : g1 * ((g1⁻¹ * h * g1)⁻¹ * g1⁻¹) = h⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv]; group
      rw [heq']
    have hr : grp Q g1 r0 = q0 := by
      simp [r0, grp]
    rw [hl, hr] at h1
    exact h1
  have hfinal := hclaim (nJ (grp Q (g1⁻¹ * h * g1)⁻¹ r0)) (g1⁻¹ * h * g1) hk le_rfl hkne
  have hconj_h : g1 * (g1⁻¹ * h * g1)⁻¹ * g1⁻¹ = h⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv]; group
  rw [hconj_h, ← hy0_inv] at hfinal
  change nNeg Q q0 = Q.cs.length x at hlen_x
  omega

theorem lemma_4tw (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b z0 : Q.G) (hz0 : IsBlockMin Q L b z0)
    {Φ : Finset (AtomOf (CPFVtx Q.B))} (hΦ : Φ ∈ Ublk Q F u δ L b) (hΦne : Φ.Nonempty) :
    Φ ∉ Kbefore Q F u δ L tb b ↔
      ∀ β ∈ PsiT Q ((Φ.biUnion AtomOf.val).image CPFVtx.root) ∩ positiveRoots Q.cs,
        grp Q z0 β ∈ positiveRoots Q.cs := by
  classical
  let T : Finset (Q.B →₀ ℝ) := (Φ.biUnion AtomOf.val).image CPFVtx.root
  obtain ⟨hΦK, g0, hg0, hΦsheet⟩ := Finset.mem_filter.mp hΦ
  obtain ⟨⟨gz0, hgz0, hz0eq⟩, hkap⟩ := hz0
  have hz0_min : ∀ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length z0 ≤ Q.cs.length (g * z0) := by
    intro g hg
    have hmem : Q.cs.length (g * z0) ∈ {n | ∃ g' ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g' * b * cw Q) = n} :=
      ⟨g * gz0, Subgroup.mul_mem _ hg hgz0, by rw [hz0eq]; group⟩
    rw [hkap]
    exact Nat.sInf_le hmem
  have hT_gamma : T ∈ gammaC Q.chi := by
    have hΦcpf : Φ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
      have := (F16.orbitC_faces (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
        (F16.cpf_isComplex Q.cs Q.chi)).1
      have hm : Φ.biUnion AtomOf.val ∈ (piece Q (some F) u δ).image (fun A => A.biUnion AtomOf.val) :=
        Finset.mem_image_of_mem _ hΦK
      rw [piece, this] at hm
      exact (Finset.mem_filter.mp hm).1
    rw [F16.CpfApi.mem_cpf_iff] at hΦcpf
    obtain ⟨f, hf, b_w, hf_eq⟩ := hΦcpf
    have hTf : T = f := by
      ext r
      simp only [T, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨a, ha, haeq⟩ := (hf_eq v).1 hv
        rwa [show v.root = a from by rw [← haeq]]
      · intro hr
        refine ⟨_, (hf_eq _).2 ⟨r, hr, rfl⟩, rfl⟩
    rwa [hTf]
  have hcw2 : ∀ y, grp Q (cw Q) (grp Q (cw Q) y) = y := fun y => by
    simp only [grp, cw, ← F16.Glue.geometricRepresentation_mul_apply,
      F49.BaseApi.prod_mul_self16, F16.Glue.geometricRepresentation_one_apply]
  -- (5.1) blocks containing Φ are Q_L z0 h (cw Q)⁻¹ with h ∈ HT Q T
  have hΦ_blocks : ∀ b', InBlock Q L b' Φ ↔ ∃ h ∈ HT Q T, ∃ g ∈ F16.parabolic Q.cs ↑L,
      b' * cw Q = g * z0 * h := by
    intro b'
    constructor
    · rintro ⟨g', hg', hsheet'⟩
      have hcw_eq : ∀ v ∈ Φ.biUnion AtomOf.val,
          grp Q (g' * b' * cw Q) (lam Q v.root) = grp Q (g0 * b * cw Q) (lam Q v.root) := by
        intro v hv
        obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
        have h1 := hsheet' A hA v hvA
        have h2 := hΦsheet A hA v hvA
        have heq : grp Q (g' * b') (xv Q.chi v.root) = grp Q (g0 * b) (xv Q.chi v.root) :=
          h1.symm.trans h2
        have hcw2' : ∀ y, F16.CoxeterSystem.geometricRepresentation Q.cs (cw Q)
            (F16.CoxeterSystem.geometricRepresentation Q.cs (cw Q) y) = y := hcw2
        change F16.CoxeterSystem.geometricRepresentation Q.cs (g' * b' * cw Q) (lam Q v.root) =
          F16.CoxeterSystem.geometricRepresentation Q.cs (g0 * b * cw Q) (lam Q v.root)
        simp only [grp, F16.Glue.geometricRepresentation_mul_apply] at heq
        simp only [lam, grp, F16.Glue.geometricRepresentation_mul_apply, hcw2']
        exact heq
      let h : Q.G := z0⁻¹ * (gz0 * g0⁻¹) * (g' * b' * cw Q)
      have hh : h ∈ HT Q T := by
        intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
        have hv' := hcw_eq v hv
        have hz0g0 : z0 = (gz0 * g0⁻¹) * (g0 * b * cw Q) := by rw [hz0eq]; group
        have h1 := congrArg (grp Q (z0⁻¹ * (gz0 * g0⁻¹))) hv'
        simp only [grp, ← F16.Glue.geometricRepresentation_mul_apply] at h1 ⊢
        have hL : z0⁻¹ * (gz0 * g0⁻¹) * (g' * b' * cw Q) = h := by simp [h, mul_assoc]
        have hR : z0⁻¹ * (gz0 * g0⁻¹) * (g0 * b * cw Q) = 1 := by
          rw [hz0eq]; group
        rw [hL, hR, F16.Glue.geometricRepresentation_one_apply] at h1
        exact h1
      refine ⟨h, hh, g'⁻¹ * g0 * gz0⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ hg') hg0) (Subgroup.inv_mem _ hgz0), ?_⟩
      simp only [h]; group
    · rintro ⟨h, hh, g', hg', hbcw⟩
      refine ⟨g0 * gz0⁻¹ * g'⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg0
        (Subgroup.inv_mem _ hgz0)) (Subgroup.inv_mem _ hg'), ?_⟩
      intro A hA x hx
      have hxT : x.root ∈ T := Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨A, hA, hx⟩)
      have hx_pt := hΦsheet A hA x hx
      have hhx := hh x.root hxT
      have hcw2' : ∀ y, F16.CoxeterSystem.geometricRepresentation Q.cs (cw Q)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (cw Q) y) = y := hcw2
      have h1 : grp Q ((g0 * gz0⁻¹ * g'⁻¹) * b') (xv Q.chi x.root) =
          grp Q (g0 * gz0⁻¹ * g'⁻¹ * b' * cw Q) (lam Q x.root) := by
        simp only [lam, grp, F16.Glue.geometricRepresentation_mul_apply, hcw2']
      have hmul : g0 * gz0⁻¹ * g'⁻¹ * b' * cw Q = (g0 * b * cw Q) * h := by
        calc g0 * gz0⁻¹ * g'⁻¹ * b' * cw Q
            = g0 * gz0⁻¹ * g'⁻¹ * (g' * z0 * h) := by rw [← hbcw]; group
          _ = g0 * gz0⁻¹ * z0 * h := by group
          _ = g0 * gz0⁻¹ * (gz0 * b * cw Q) * h := by rw [hz0eq]
          _ = (g0 * b * cw Q) * h := by group
      rw [h1, hmul]
      simp only [grp, F16.Glue.geometricRepresentation_mul_apply]
      have hhx' : F16.CoxeterSystem.geometricRepresentation Q.cs h (lam Q x.root) = lam Q x.root := hhx
      rw [hhx']
      calc x.pt = grp Q (g0 * b) (xv Q.chi x.root) := hx_pt
        _ = grp Q (g0 * b * cw Q) (lam Q x.root) := by
            simp only [lam, grp, F16.Glue.geometricRepresentation_mul_apply, hcw2']
        _ = grp Q g0 (grp Q b (grp Q (cw Q) (lam Q x.root))) := by
            simp only [grp, F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro hnot
    by_contra hcon
    push Not at hcon
    obtain ⟨β, hβ, hβnot⟩ := hcon
    have hβroot : grp Q z0 β ∈ roots Q.cs :=
      F16.Glue.geometricRepresentation_mem_roots Q.cs z0 hβ.2.1
    have hβnp : F8.IsNonpos (grp Q z0 β) :=
      ((F8.root_nonneg_or_nonpos Q.cs _ hβroot).1).resolve_left fun hnn => hβnot ⟨hβroot, hnn⟩
    obtain ⟨t, ht, -⟩ := (F8.rootReflection_bijective Q.cs).1 β hβ.2
    have hlt : Q.cs.length (z0 * t) < Q.cs.length z0 :=
      length_mul_rootRefl_lt Q ω hω z0 hβ.2 t ht hβnp
    have ht_HT : t ∈ HT Q T := by
      obtain ⟨w, i, hwi, rfl⟩ := ht
      intro a ha
      have hwi' : grp Q w (simpleRoot i) = β := hwi
      rw [grp_conj_apply, hwi', hβ.1.2 a ha]
      simp
    let b' : Q.G := z0 * t * cw Q
    have hb'_in : InBlock Q L b' Φ := (hΦ_blocks b').2 ⟨t, ht_HT, 1, Subgroup.one_mem _, by
      simp only [b', one_mul, mul_assoc, hcw2]
      have : cw Q * cw Q = 1 := by rw [cw]; exact F49.BaseApi.prod_mul_self16 Q.cs Q.chi false
      rw [this, mul_one]⟩
    have hkap' : kap Q L b' < kap Q L b := by
      have hle : kap Q L b' ≤ Q.cs.length (1 * b' * cw Q) :=
        Nat.sInf_le ⟨1, Subgroup.one_mem _, rfl⟩
      have h1 : 1 * b' * cw Q = z0 * t := by
        simp only [b', one_mul, mul_assoc]
        have : cw Q * cw Q = 1 := by rw [cw]; exact F49.BaseApi.prod_mul_self16 Q.cs Q.chi false
        rw [this, mul_one]
      rw [h1] at hle
      omega
    exact hnot (Finset.mem_filter.mpr ⟨hΦK, b', htb.2 b' b hkap', hb'_in⟩)
  · intro hpos hmem
    obtain ⟨-, b', htb', hb'in⟩ := Finset.mem_filter.mp hmem
    obtain ⟨h, hh, g', hg', hbcw⟩ := (hΦ_blocks b').1 hb'in
    letI : Fintype Q.G := Fintype.ofFinite Q.G
    let cosetB : Finset Q.G := Finset.univ.filter fun g => g ∈ F16.parabolic Q.cs ↑L
    have hcoset_ne : (cosetB.image fun g => g * b' * cw Q).Nonempty :=
      ⟨1 * b' * cw Q, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subgroup.one_mem _⟩)⟩
    obtain ⟨y0, hy0_mem, hy0_min_im⟩ := Finset.exists_min_image
      (cosetB.image fun g => g * b' * cw Q) Q.cs.length hcoset_ne
    obtain ⟨g'', hg''_mem, hy0_eq⟩ := Finset.mem_image.mp hy0_mem
    have hg'' : g'' ∈ F16.parabolic Q.cs ↑L := (Finset.mem_filter.mp hg''_mem).2
    have hy0_min : ∀ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length y0 ≤ Q.cs.length (g * y0) := by
      intro g hg
      apply hy0_min_im
      refine Finset.mem_image.mpr ⟨g * g'', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subgroup.mul_mem _ hg hg''⟩, ?_⟩
      rw [← hy0_eq]; group
    have hy0_kap : Q.cs.length y0 = kap Q L b' := by
      unfold kap
      apply le_antisymm
      · refine le_csInf ⟨Q.cs.length (1 * b' * cw Q), ⟨1, Subgroup.one_mem _, rfl⟩⟩ ?_
        rintro _ ⟨g, hg, rfl⟩
        exact hy0_min_im _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
      · exact Nat.sInf_le ⟨g'', hg'', congrArg Q.cs.length hy0_eq⟩
    have hy0_z0 : y0 * z0⁻¹ ∉ F16.parabolic Q.cs ↑L := by
      intro hmemL
      have hb'b : b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L := by
        have h1 : y0 * z0⁻¹ = (g'' * (b' * b⁻¹)) * gz0⁻¹ := by
          rw [← hy0_eq, hz0eq]; group
        rw [h1] at hmemL
        have h2 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg'') hmemL) hgz0
        have heq : g''⁻¹ * (g'' * (b' * b⁻¹) * gz0⁻¹) * gz0 = b' * b⁻¹ := by group
        rwa [heq] at h2
      have htbeq := (htb.1 b b').mpr hb'b
      omega
    have hlt := lemma_DC Q L ω hω T hT_gamma z0 hz0_min hpos h hh y0
      ⟨g'' * g', Subgroup.mul_mem _ hg'' hg', by rw [← hy0_eq, mul_assoc g'' b' (cw Q), hbcw]; group⟩
      hy0_min hy0_z0
    have hkap_lt : kap Q L b < kap Q L b' := by omega
    have htb_lt := htb.2 b b' hkap_lt
    omega

theorem lemma_5tw (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b z0 : Q.G) (hz0 : IsBlockMin Q L b z0)
    {Φ : Finset (AtomOf (CPFVtx Q.B))} (hΦ : Φ ∈ Ublk Q F u δ L b)
    (hnew : Φ ∉ Kbefore Q F u δ L tb b)
    {α : AtomOf (CPFVtx Q.B)} (hα : α ∈ Φ) (hαN : IsNAtom Q F α)
    (hαnotR : α ∉ Rblk Q F u δ L b z0) (hΦ'ne : (Φ.erase α).Nonempty) :
    Φ.erase α ∉ Kbefore Q F u δ L tb b := by
  classical
  let Φ' := Φ.erase α
  have hΦK : Φ ∈ piece Q (some F) u δ := (Finset.mem_filter.mp hΦ).1
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  have hcomp := F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
    (F16.cpf_isComplex Q.cs Q.chi)
  have hΦ'U : Φ' ∈ Ublk Q F u δ L b := by
    obtain ⟨-, g, hg, hsheet⟩ := Finset.mem_filter.mp hΦ
    exact Finset.mem_filter.mpr ⟨hcomp.2 Φ hΦK Φ' (Finset.erase_subset α Φ), g, hg,
      fun A hA => hsheet A (Finset.erase_subset α Φ hA)⟩
  let T : Finset (Q.B →₀ ℝ) := (Φ.biUnion AtomOf.val).image CPFVtx.root
  let T' : Finset (Q.B →₀ ℝ) := (Φ'.biUnion AtomOf.val).image CPFVtx.root
  have hget_gamma : ∀ ψ ∈ piece Q (some F) u δ,
      ((ψ.biUnion AtomOf.val).image CPFVtx.root) ∈ gammaC Q.chi ∧
      ψ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
    intro ψ hψ
    have hψcpf : ψ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
      have := (F16.orbitC_faces (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
        (F16.cpf_isComplex Q.cs Q.chi)).1
      have hm : ψ.biUnion AtomOf.val ∈ (piece Q (some F) u δ).image (fun A => A.biUnion AtomOf.val) :=
        Finset.mem_image_of_mem _ hψ
      rw [piece, this] at hm
      exact (Finset.mem_filter.mp hm).1
    have hψ' := hψcpf
    rw [F16.CpfApi.mem_cpf_iff] at hψ'
    obtain ⟨f, hf, b_w, hf_eq⟩ := hψ'
    have hTf : (ψ.biUnion AtomOf.val).image CPFVtx.root = f := by
      ext r
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨a, ha, haeq⟩ := (hf_eq v).1 hv
        rwa [show v.root = a from by rw [← haeq]]
      · intro hr
        refine ⟨_, (hf_eq _).2 ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨hTf ▸ hf, hψcpf⟩
  obtain ⟨hT_gamma, hΦ_cpf⟩ := hget_gamma Φ hΦK
  obtain ⟨hT'_gamma, -⟩ := hget_gamma Φ' (Finset.mem_filter.mp hΦ'U).1
  let Kα : Finset Q.B := Finset.univ.filter (HasType Q α)
  have hα_blk : α ∈ Ablk Q F u δ L b :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Φ, hΦ, hα⟩, hαN⟩
  have hα_not_DR : ∀ k ∈ Kα, InJ Q F k ∧ ¬ DR Q z0 k := by
    intro k hk
    have hkt : HasType Q α k := (Finset.mem_filter.mp hk).2
    have hkt' := hkt
    obtain ⟨x, hx, hxk⟩ := hkt'
    obtain ⟨j, hj, hxj⟩ := hαN.2 x hx
    have hkj : k = j := by
      have h1 := congrArg (fun v : Q.B →₀ ℝ => (-v) k) (hxk.symm.trans hxj)
      simp only [neg_neg, simpleRoot, Finsupp.single_apply] at h1
      by_contra hne; simp [Ne.symm hne] at h1
    refine ⟨hkj ▸ hj, fun hdr => hαnotR ?_⟩
    exact Finset.mem_filter.mpr ⟨hα_blk, k, hkt, hdr⟩
  have hT_split : T = (Kα.image fun k => -simpleRoot k) ∪ T' ∧
      Disjoint (Kα.image fun k => -simpleRoot k) T' := by
    have hdisj : Disjoint (Kα.image fun k => -simpleRoot k) T' := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr1
      obtain ⟨x, hx, hxk⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp hr2
      obtain ⟨B_at, hB_at, hyB⟩ := Finset.mem_biUnion.mp hy
      have hxΦ : x ∈ Φ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨α, hα, hx⟩
      have hyΦ : y ∈ Φ.biUnion AtomOf.val :=
        Finset.mem_biUnion.mpr ⟨B_at, Finset.erase_subset α Φ hB_at, hyB⟩
      have hxy : x = y := F16.cpf_root_injOn Q.cs Q.chi _ hΦ_cpf x hxΦ y hyΦ (hxk.trans hyk.symm)
      have hα_atom : α.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) := by
        have hv := mem_piece_sub_verts hΦK hα
        rw [piece, F16.verts_orbitC, Finset.mem_map] at hv
        obtain ⟨a, ha, hae⟩ := hv
        have heq : a = α.val := congrArg AtomOf.val hae
        rwa [heq] at ha
      have hB_atom : B_at.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) := by
        have hv := mem_piece_sub_verts hΦK (Finset.erase_subset α Φ hB_at)
        rw [piece, F16.verts_orbitC, Finset.mem_map] at hv
        obtain ⟨a, ha, hae⟩ := hv
        have heq : a = B_at.val := congrArg AtomOf.val hae
        rwa [heq] at ha
      have heq_val : α.val = B_at.val :=
        F16.OrbitApi.atom_eq_of_mem (F16.cpf_isComplex Q.cs Q.chi) hα_atom hB_atom hx (hxy ▸ hyB)
      have heq : α = B_at := by cases α; cases B_at; simp only [AtomOf.mk.injEq]; exact heq_val
      exact (Finset.mem_erase.mp hB_at).1 heq.symm
    refine ⟨?_, hdisj⟩
    ext r
    simp only [T, T', Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Φ']
    constructor
    · rintro ⟨x, ⟨A, hA, hxA⟩, rfl⟩
      by_cases hAα : A = α
      · subst hAα
        obtain ⟨k, _, hxk⟩ := hαN.2 x hxA
        left
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxA, hxk⟩, hxk.symm⟩
      · right
        exact ⟨x, ⟨A, Finset.mem_erase.mpr ⟨hAα, hA⟩, hxA⟩, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨x, ⟨A, hA, hxA⟩, rfl⟩)
      · obtain ⟨x, hxA, hxk⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨x, ⟨α, hα, hxA⟩, hxk⟩
      · exact ⟨x, ⟨A, Finset.erase_subset α Φ hA, hxA⟩, rfl⟩
  have hKα_card : (Kα.image fun k => -simpleRoot k).card = Kα.card := by
    apply Finset.card_image_of_injective
    intro k1 k2 h
    have h1 := congrArg (fun v : Q.B →₀ ℝ => (-v) k1) h
    simp only [neg_neg, simpleRoot, Finsupp.single_apply] at h1
    by_contra hne; simp [Ne.symm hne] at h1
  have hT_card : T.card = Kα.card + T'.card := by
    rw [hT_split.1, Finset.card_union_of_disjoint hT_split.2, hKα_card]
  obtain ⟨J', g1, hJ'card, hg1_HT, hg1_pos, hg1_cone, _⟩ := exists_para_HT Q ω hω T' hT'_gamma
  obtain ⟨JT, gT, hJTcard, hgT_HT, hgT_pos, _, hgT_span⟩ := exists_para_HT Q ω hω T hT_gamma
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  have hsr_in_PsiT' : ∀ k ∈ Kα, simpleRoot k ∈ PsiT Q T' ∩ positiveRoots Q.cs := by
    intro k hk
    have hkJ := (hα_not_DR k hk).1
    refine ⟨⟨F16.Glue.simpleRoot_mem_roots Q.cs k, fun a ha => ?_⟩,
      ⟨F16.Glue.simpleRoot_mem_roots Q.cs k, F8.Inv.isNonneg_simpleRoot k⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B_at, hB_at, hyB⟩ := Finset.mem_biUnion.mp hy
    by_cases hBN : IsNAtom Q F B_at
    · obtain ⟨k', hk', hyk'⟩ := hBN.2 y hyB
      have hne : k ≠ k' := by
        intro rfl
        have hy_not_T' : -simpleRoot k ∉ T' :=
          (Finset.disjoint_left.mp hT_split.2) (Finset.mem_image_of_mem _ hk)
        exact hy_not_T' (hyk' ▸ Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨B_at, hB_at, hyB⟩))
      rw [hyk', lam_neg_simpleRoot Q F ω hω k' hk', map_smul, smul_eq_mul,
        hω' k' k, ite_eq_right hne, mul_zero]
    · have hΦ'M : Φ'.filter (fun A => ¬ IsNAtom Q F A) ∈ Mblk Q F u δ L b :=
        ((Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b Φ').mp hΦ'U).2
      have hB_mem_M : B_at ∈ Φ'.filter (fun A => ¬ IsNAtom Q F A) :=
        Finset.mem_filter.mpr ⟨hB_at, hBN⟩
      exact (B_transp_and_compat Q F u δ L hcol hinv hNF ω hω b hα_blk
        (Finset.mem_filter.mp hk).2 hΦ'M hB_mem_M hyB).2.2
  have hsr_in_S : ∀ k ∈ Kα, ∃ j ∈ J', grp Q g1 (simpleRoot j) = simpleRoot k := by
    intro k hk
    obtain ⟨c, hc_nn, hc_eq⟩ := hg1_cone (simpleRoot k) (hsr_in_PsiT' k hk)
    have hex_j : ∃ j ∈ J', 0 < c j := by
      by_contra hcon
      push Not at hcon
      have hc0 : ∀ j ∈ J', c j = 0 := fun j hj => le_antisymm (hcon j hj) (hc_nn j hj)
      have hsr0 : simpleRoot k = (0 : Q.B →₀ ℝ) := by
        rw [hc_eq]
        exact Finset.sum_eq_zero fun j hj => by rw [hc0 j hj, zero_smul]
      exact F16.Glue.simpleRoot_ne_zero k hsr0
    obtain ⟨j, hj, hcj⟩ := hex_j
    have hpos_j := (hg1_pos j hj).1
    have hsupp : ∀ l, l ≠ k → (grp Q g1 (simpleRoot j)) l = 0 := by
      intro l hlk
      have h1 := congrArg (fun v : Q.B →₀ ℝ => v l) hc_eq
      rw [finset_sum_apply_f] at h1
      simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hlk.symm,
        Finsupp.smul_apply, smul_eq_mul] at h1
      have hterms : ∀ j' ∈ J', 0 ≤ c j' * (grp Q g1 (simpleRoot j')) l := fun j' hj' =>
        mul_nonneg (hc_nn j' hj') ((hg1_pos j' hj').1.2 l)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp h1.symm j hj
      exact (mul_eq_zero.mp hj0).resolve_left hcj.ne'
    exact ⟨j, hj, F8.Inv.eq_simpleRoot_of_support Q.cs hpos_j.1 hpos_j.2 k hsupp⟩
  let J0 := J'.filter fun j => ∀ k ∈ Kα,
    F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) (ω k) = 0
  let J1 := J'.filter fun j => ∃ k ∈ Kα,
    F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) (ω k) ≠ 0
  have hJ0_sub_PsiT : ∀ j ∈ J0, grp Q g1 (simpleRoot j) ∈ PsiT Q T := by
    intro j hj
    have hjJ' := (Finset.mem_filter.mp hj).1
    have hj0 := (Finset.mem_filter.mp hj).2
    refine ⟨(hg1_pos j hjJ').2.1, fun a ha => ?_⟩
    rw [hT_split.1, Finset.mem_union] at ha
    rcases ha with ha_K | ha_T'
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha_K
      rw [lam_neg_simpleRoot Q F ω hω k (hα_not_DR k hk).1, map_smul,
        smul_eq_mul, hj0 k hk, mul_zero]
    · exact (hg1_pos j hjJ').2.2 a ha_T'
  have hJ0_card_le : J0.card ≤ JT.card := by
    have hli : LinearIndependent ℝ (fun j : J0 => grp Q g1 (simpleRoot j.1)) := by
      have hsr_li : LinearIndependent ℝ (fun j : J0 => (simpleRoot j.1 : Q.B →₀ ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h1 := congrArg (fun v : Q.B →₀ ℝ => v i.1) hg
        rw [finset_sum_apply_f] at h1
        simp only [Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_apply] at h1
        rw [Finset.sum_eq_single i] at h1
        · simpa using h1
        · intro j _ hji
          rw [ite_eq_right (fun e => hji (Subtype.ext e)), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hsr_li.map' (grp Q g1) (LinearMap.ker_eq_bot_of_injective
        (F16.Glue.geometricRepresentation_apply_injective Q.cs g1))
    have hspan_le : Submodule.span ℝ (Set.range fun j : J0 => grp Q g1 (simpleRoot j.1)) ≤
        Submodule.span ℝ (Set.range fun j : JT => grp Q gT (simpleRoot j.1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact hgT_span _ (hJ0_sub_PsiT j hj)
    have h1 : Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : J0 => grp Q g1 (simpleRoot j.1))) = Fintype.card J0 :=
      finrank_span_eq_card hli
    have h2 := Submodule.finrank_mono hspan_le
    have h3 : Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : JT => grp Q gT (simpleRoot j.1))) ≤ Fintype.card JT :=
      (finrank_span_le_card (Set.range fun j : JT => grp Q gT (simpleRoot j.1))).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le)
    simp only [Fintype.card_coe] at h1 h3
    omega
  have hKα_card_le : Kα.card ≤ J1.card := by
    choose f hfJ' hfeq using hsr_in_S
    let f' : Kα → J1 := fun k => ⟨f k.1 k.2, Finset.mem_filter.mpr ⟨hfJ' k.1 k.2, k.1, k.2, by
      rw [hfeq k.1 k.2, hω' k.1 k.1, ite_eq_left rfl]
      norm_num⟩⟩
    have hf'_inj : Function.Injective f' := by
      intro k1 k2 h
      have hval : f k1.1 k1.2 = f k2.1 k2.2 := congrArg Subtype.val h
      have hsr := congrArg (fun j => grp Q g1 (simpleRoot j)) hval
      rw [hfeq k1.1 k1.2, hfeq k2.1 k2.2] at hsr
      have h1 := congrArg (fun v : Q.B →₀ ℝ => v k1.1) hsr
      by_contra hne
      have hk12 : k1.1 ≠ k2.1 := fun e => hne (Subtype.ext e)
      rw [simpleRoot, simpleRoot, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk12] at h1
      exact one_ne_zero h1
    have hcard := Fintype.card_le_of_injective f' hf'_inj
    simpa [Fintype.card_coe] using hcard
  have hJ'_split : J'.card = J0.card + J1.card := by
    have heq : J1 = J'.filter (fun j => ¬ ∀ k ∈ Kα,
        F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) (ω k) = 0) := by
      ext j; simp [J1]
    rw [heq]
    exact (Finset.card_filter_add_card_filter_not (s := J') _).symm
  have hJT_card_le_J0 : JT.card ≤ J0.card := by
    have hHT_sub : ∀ w ∈ HT Q T, w ∈ HT Q T' := fun w hw a ha =>
      hw a (hT_split.1 ▸ Finset.mem_union_right _ ha)
    let vK : Q.B →₀ ℝ := ∑ k ∈ Kα, ω k
    let r0 : Q.B →₀ ℝ := grp Q g1⁻¹ vK
    have heF_ne : eF F ≠ 0 := by cases F <;> simp [eF]
    have hHT_fix_vK : ∀ w ∈ HT Q T, grp Q w vK = vK := by
      intro w hw
      have hfix_om : ∀ k ∈ Kα, grp Q w (ω k) = ω k := by
        intro k hk
        have hkT : -simpleRoot k ∈ T := by
          rw [hT_split.1]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)
        have hfix_lam := hw (-simpleRoot k) hkT
        rw [lam_neg_simpleRoot Q F ω hω k (hα_not_DR k hk).1, map_smul] at hfix_lam
        exact smul_right_injective (Q.B →₀ ℝ) heF_ne hfix_lam
      simp only [vK, map_sum]
      exact Finset.sum_congr rfl fun k hk => hfix_om k hk
    have hr0_J' : ∀ j ∈ J', 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0 ∧
        (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0 = 0 ↔ j ∈ J0) := by
      intro j hj
      have hform : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0 =
          ∑ k ∈ Kα, F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) (ω k) := by
        have hm := F16.Glue.geometricForm_geometricRepresentation Q.cs g1 (simpleRoot j) r0
        have hinv_app : F16.CoxeterSystem.geometricRepresentation Q.cs g1 r0 = vK :=
          F16.Glue.geometricRepresentation_apply_inv_apply Q.cs g1 vK
        rw [hinv_app] at hm
        change F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) vK =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0 at hm
        rw [← hm, map_sum]
      rw [hform]
      have hnn : ∀ k ∈ Kα, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (grp Q g1 (simpleRoot j)) (ω k) := by
        intro k _
        rw [form_omega_eq_apply Q ω hω]
        exact (hg1_pos j hj).1.2 k
      refine ⟨Finset.sum_nonneg hnn, ?_⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
      simp only [J0, Finset.mem_filter]
      exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
    let C : ℝ := (∑ i : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r0|) + 1
    let w1 : Q.B →₀ ℝ := r0 + C • eL Q J' ω
    have heL_form : ∀ i, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (eL Q J' ω) =
        if i ∉ J' then 1 else 0 := by
      intro i
      simp only [eL, map_sum]
      rw [Finset.sum_congr rfl fun j _ => hω' j i]
      by_cases hi : i ∈ J'
      · rw [ite_eq_right (not_not.mpr hi)]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjJ' : j ∉ J' := (Finset.mem_filter.mp hj).2
        have hij : i ≠ j := fun h => hjJ' (h ▸ hi)
        simp [hij]
      · rw [ite_eq_left hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hni; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hni
    have hw1_form : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w1 ∧
        (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w1 = 0 ↔ i ∈ J0) := by
      intro i
      have hfi : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w1 =
          F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r0 +
            C * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (eL Q J' ω) := by
        simp only [w1, map_add, map_smul, smul_eq_mul]
      rw [hfi, heL_form i]
      by_cases hi : i ∈ J'
      · rw [ite_eq_right (not_not.mpr hi), mul_zero, add_zero]
        exact hr0_J' i hi
      · rw [ite_eq_left hi, mul_one]
        have h_le : |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r0| ≤
            ∑ j : Q.B, |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0| :=
          Finset.single_le_sum (f := fun j => |F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) r0|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        have h_abs := neg_le_abs (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r0)
        have hpos : 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) r0 + C := by linarith
        refine ⟨hpos.le, ?_⟩
        constructor
        · intro h0; linarith
        · intro hi0; exact absurd (Finset.mem_filter.mp hi0).1 hi
    have hw1_cc : w1 ∈ F8.closedChamber Q.M := fun i => (hw1_form i).1
    have hw1_wall : F8.wallIndices Q.M w1 = ↑J0 := by
      ext i
      simp only [F8.wallIndices, Set.mem_ofPred_eq, Finset.mem_coe]
      change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) w1 = 0 ↔ i ∈ J0
      exact (hw1_form i).2
    have hHT_J0 : ∀ w ∈ HT Q T, g1⁻¹ * w * g1 ∈ F16.parabolic Q.cs ↑J0 := by
      intro w hw
      have huJ' : g1⁻¹ * w * g1 ∈ F16.parabolic Q.cs ↑J' := (hg1_HT w).1 (hHT_sub w hw)
      have hu_r0 : grp Q (g1⁻¹ * w * g1) r0 = r0 := by
        simp only [r0, grp, ← F16.Glue.geometricRepresentation_mul_apply]
        have heq : (g1⁻¹ * w * g1) * g1⁻¹ = g1⁻¹ * w := by group
        rw [heq, F16.Glue.geometricRepresentation_mul_apply]
        have hfix : F16.CoxeterSystem.geometricRepresentation Q.cs w vK = vK := hHT_fix_vK w hw
        rw [hfix]
      have hu_eL : grp Q (g1⁻¹ * w * g1) (eL Q J' ω) = eL Q J' ω :=
        ((eL_mem_closedChamber Q J' ω hω).2.2 (g1⁻¹ * w * g1)).mpr huJ'
      have hu_w1 : F8.CoxeterSystem.geometricRepresentation Q.cs (g1⁻¹ * w * g1) w1 = w1 := by
        change grp Q (g1⁻¹ * w * g1) w1 = w1
        simp only [w1, map_add, map_smul, hu_r0, hu_eL]
      change g1⁻¹ * w * g1 ∈ F8.parabolic Q.cs ↑J0
      rw [← hw1_wall]
      exact (F8.fix_iff_mem_parabolic Q.cs hw1_cc (g1⁻¹ * w * g1)).1 hu_w1
    have hsub_span : ∀ j ∈ JT, grp Q (g1⁻¹ * gT) (simpleRoot j) ∈
        Submodule.span ℝ (Set.range fun i : J0 => simpleRoot i.1) := by
      intro j hj
      have hw_HT : gT * Q.cs.simple j * gT⁻¹ ∈ HT Q T := by
        rw [hgT_HT]
        have heq : gT⁻¹ * (gT * Q.cs.simple j * gT⁻¹) * gT = Q.cs.simple j := by group
        rw [heq]
        exact F16.Glue.simple_mem_parabolic Q.cs hj
      have hu_J0 : (g1⁻¹ * gT) * Q.cs.simple j * (g1⁻¹ * gT)⁻¹ ∈ F16.parabolic Q.cs ↑J0 := by
        have heq : (g1⁻¹ * gT) * Q.cs.simple j * (g1⁻¹ * gT)⁻¹ =
            g1⁻¹ * (gT * Q.cs.simple j * gT⁻¹) * g1 := by group
        rw [heq]
        exact hHT_J0 _ hw_HT
      have hcoords : ∀ k ∉ J0, (grp Q (g1⁻¹ * gT) (simpleRoot j)) k = 0 := by
        intro k hk
        have hfix : grp Q ((g1⁻¹ * gT) * Q.cs.simple j * (g1⁻¹ * gT)⁻¹) (ω k) = ω k := by
          refine F49.OptStab.closure_fix Q.cs (Q.cs.simple '' ↑J0) (Set.singleton (ω k)) ?_
            _ hu_J0 (ω k) (Set.mem_singleton _)
          rintro _ ⟨i, hi, rfl⟩ _ rfl
          have hik : i ≠ k := fun h => hk (h ▸ hi)
          simp only [F16.Glue.geometricRepresentation_simple_apply, hω' k i, ite_eq_right hik,
            mul_zero, zero_smul, sub_zero]
        rw [grp_conj_apply] at hfix
        have hsm0 : (2 * F16.CoxeterMatrix.geometricForm Q.M
            (grp Q (g1⁻¹ * gT) (simpleRoot j)) (ω k)) •
            grp Q (g1⁻¹ * gT) (simpleRoot j) = 0 := by
          simpa using sub_eq_zero.mpr hfix
        rcases smul_eq_zero.mp hsm0 with h2 | hzero
        · rw [← form_omega_eq_apply Q ω hω]
          linarith
        · exact absurd hzero (F16.Glue.root_ne_zero Q.cs ⟨g1⁻¹ * gT, j, rfl⟩)
      have hsum : grp Q (g1⁻¹ * gT) (simpleRoot j) =
          ∑ i ∈ J0, (grp Q (g1⁻¹ * gT) (simpleRoot j)) i • simpleRoot i := by
        ext k
        rw [finset_sum_apply_f]
        by_cases hk : k ∈ J0
        · rw [Finset.sum_eq_single k]
          · simp [simpleRoot]
          · intro i _ hik; simp [simpleRoot, hik.symm]
          · intro hk'; exact absurd hk hk'
        · rw [hcoords k hk, Finset.sum_eq_zero]
          intro i hi
          have hik : k ≠ i := fun h => hk (h ▸ hi)
          simp [simpleRoot, hik]
      rw [hsum]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    have hli_JT : LinearIndependent ℝ (fun j : JT => grp Q (g1⁻¹ * gT) (simpleRoot j.1)) := by
      have hsr_li : LinearIndependent ℝ (fun j : JT => (simpleRoot j.1 : Q.B →₀ ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h1 := congrArg (fun v : Q.B →₀ ℝ => v i.1) hg
        rw [finset_sum_apply_f] at h1
        simp only [Finsupp.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_apply] at h1
        rw [Finset.sum_eq_single i] at h1
        · simpa using h1
        · intro j _ hji
          rw [ite_eq_right (fun e => hji (Subtype.ext e)), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hsr_li.map' (grp Q (g1⁻¹ * gT)) (LinearMap.ker_eq_bot_of_injective
        (F16.Glue.geometricRepresentation_apply_injective Q.cs (g1⁻¹ * gT)))
    have hspan_le : Submodule.span ℝ (Set.range fun j : JT => grp Q (g1⁻¹ * gT) (simpleRoot j.1)) ≤
        Submodule.span ℝ (Set.range fun i : J0 => simpleRoot i.1) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact hsub_span j hj
    have h1 : Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun j : JT => grp Q (g1⁻¹ * gT) (simpleRoot j.1))) = Fintype.card JT :=
      finrank_span_eq_card hli_JT
    have h2 := Submodule.finrank_mono hspan_le
    have h3 : Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i : J0 => simpleRoot i.1)) ≤ Fintype.card J0 :=
      (finrank_span_le_card (Set.range fun i : J0 => simpleRoot i.1)).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le)
    simp only [Fintype.card_coe] at h1 h3
    omega
  have hJ1_eq_Kα : J1.card = Kα.card := by omega

  have hJ1_mem : ∀ j ∈ J1, ∃ k ∈ Kα, grp Q g1 (simpleRoot j) = simpleRoot k := by
    choose f hfJ' hfeq using hsr_in_S
    let f' : Kα → J1 := fun k => ⟨f k.1 k.2, Finset.mem_filter.mpr ⟨hfJ' k.1 k.2, k.1, k.2, by
      rw [hfeq k.1 k.2, hω' k.1 k.1, ite_eq_left rfl]
      norm_num⟩⟩
    have hf'_inj : Function.Injective f' := by
      intro k1 k2 h
      have hval : f k1.1 k1.2 = f k2.1 k2.2 := congrArg Subtype.val h
      have hsr := congrArg (fun j => grp Q g1 (simpleRoot j)) hval
      rw [hfeq k1.1 k1.2, hfeq k2.1 k2.2] at hsr
      have h1 := congrArg (fun v : Q.B →₀ ℝ => v k1.1) hsr
      by_contra hne
      have hk12 : k1.1 ≠ k2.1 := fun e => hne (Subtype.ext e)
      rw [simpleRoot, simpleRoot, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk12] at h1
      exact one_ne_zero h1
    have hf'_surj : Function.Surjective f' :=
      (Fintype.bijective_iff_injective_and_card f').mpr ⟨hf'_inj, by
        simp only [Fintype.card_coe]; exact hJ1_eq_Kα.symm⟩ |>.2
    intro j hj
    obtain ⟨k, hk⟩ := hf'_surj ⟨j, hj⟩
    have hval : f k.1 k.2 = j := congrArg Subtype.val hk
    exact ⟨k.1, k.2, by rw [← hval, hfeq k.1 k.2]⟩
  -- Every j ∈ J' has grp Q z0 (grp Q g1 (simpleRoot j)) ∈ positiveRoots Q.cs
  have hz0_J' : ∀ j ∈ J', grp Q z0 (grp Q g1 (simpleRoot j)) ∈ positiveRoots Q.cs := by
    intro j hj
    by_cases hj0 : j ∈ J0
    · have hΦ_pos := (lemma_4tw Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 hΦ
        (Finset.nonempty_of_ne_empty (Finset.ne_empty_of_mem hα))).mp hnew
      exact hΦ_pos _ ⟨hJ0_sub_PsiT j hj0, (hg1_pos j hj).1⟩
    · have hj1 : j ∈ J1 := by
        rw [Finset.mem_filter] at hj0 ⊢
        push Not at hj0
        exact ⟨hj, hj0 hj⟩
      obtain ⟨k, hk, hsrk⟩ := hJ1_mem j hj1
      rw [hsrk]
      have hnot_dr := (hα_not_DR k hk).2
      have hlt : Q.cs.length z0 < Q.cs.length (z0 * Q.cs.simple k) := by
        have hle : Q.cs.length z0 ≤ Q.cs.length (z0 * Q.cs.simple k) :=
          not_lt.mp hnot_dr
        exact lt_of_le_of_ne hle (Q.cs.length_mul_simple_ne z0 k).symm
      exact ⟨F16.Glue.geometricRepresentation_mem_roots Q.cs z0 (F16.Glue.simpleRoot_mem_roots Q.cs k),
        F8.nonneg_of_length_lt Q.cs z0 k hlt⟩
  rw [lemma_4tw Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 hΦ'U hΦ'ne]
  rintro β ⟨hβPsi, hβpos⟩
  obtain ⟨c, hc_nn, hc_eq⟩ := hg1_cone β ⟨hβPsi, hβpos⟩
  refine ⟨F16.Glue.geometricRepresentation_mem_roots Q.cs z0 hβpos.1, fun l => ?_⟩
  rw [hc_eq, map_sum, finset_sum_apply_f]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (hc_nn j hj) ((hz0_J' j hj).2 l)

open Classical in
theorem thm_Btw_of_notR (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b z0 : Q.G) (hz0 : IsBlockMin Q L b z0)
    (φ : Finset (AtomOf (CPFVtx Q.B))) (hφ : φ ∈ Ublk Q F u δ L b) (hφ_ne : φ.Nonempty)
    (hnotR : ¬ Rblk Q F u δ L b z0 ⊆ φ) :
    φ ∈ Oblk Q F u δ L tb b := by
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  have hsplit := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφ
  refine Finset.mem_filter.mpr ⟨hφ, ?_⟩
  rw [Finset.not_subset] at hnotR
  obtain ⟨α, hαR, hαnotφ⟩ := hnotR
  obtain ⟨hαA, k, hkt, hdr⟩ := Finset.mem_filter.mp hαR
  have hαN : IsNAtom Q F α := (Finset.mem_filter.mp hαA).2
  have hkt' := hkt
  obtain ⟨xα, hxα, hxαk⟩ := hkt'
  have hkJ : InJ Q F k := by
    obtain ⟨j, hj, hxj⟩ := hαN.2 xα hxα
    have hkj : k = j := by
      have h1 := congrArg (fun v : Q.B →₀ ℝ => (-v) k) (hxαk.symm.trans hxj)
      simp only [neg_neg, simpleRoot, Finsupp.single_apply] at h1
      by_contra hne; simp [Ne.symm hne] at h1
    exact hkj ▸ hj
  have hPsi : simpleRoot k ∈
      PsiT Q ((φ.biUnion AtomOf.val).image CPFVtx.root) ∩ positiveRoots Q.cs := by
    refine ⟨⟨F16.Glue.simpleRoot_mem_roots Q.cs k, fun a ha => ?_⟩,
      ⟨F16.Glue.simpleRoot_mem_roots Q.cs k, F8.Inv.isNonneg_simpleRoot k⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B_at, hB_at, hyB⟩ := Finset.mem_biUnion.mp hy
    by_cases hBN : IsNAtom Q F B_at
    · obtain ⟨j, hj, hyj⟩ := hBN.2 y hyB
      have hjk : j ≠ k := by
        intro h
        subst h
        have hB_blk : B_at ∈ Ablk Q F u δ L b :=
          hsplit.1 (Finset.mem_filter.mpr ⟨hB_at, hBN⟩)
        have hx_pt := inSheet_Ablk Q F u δ L hcol hinv hNF ω hω b hαA (Subgroup.one_mem _)
          α (Finset.mem_singleton_self α) xα hxα
        have hy_pt := inSheet_Ablk Q F u δ L hcol hinv hNF ω hω b hB_blk (Subgroup.one_mem _)
          B_at (Finset.mem_singleton_self B_at) y hyB
        have hxy_pt : xα.pt = y.pt := by rw [hx_pt, hy_pt, hxαk, hyj]
        have hxy : xα = y := by
          cases xα; cases y
          simp only [CPFVtx.mk.injEq]
          exact ⟨hxαk.trans hyj.symm, hxy_pt⟩
        have hα_atom : α.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) := by
          have hα_K : α ∈ verts (piece Q (some F) u δ) := by
            unfold Ablk at hαA
            obtain ⟨ψ, hψ, hαψ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hαA).1
            exact mem_piece_sub_verts (Finset.mem_filter.mp hψ).1 hαψ
          rw [piece, F16.verts_orbitC, Finset.mem_map] at hα_K
          obtain ⟨a, ha, hae⟩ := hα_K
          have heq : a = α.val := congrArg AtomOf.val hae
          rwa [heq] at ha
        have hB_atom : B_at.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) := by
          have hB_K := mem_piece_sub_verts (Finset.mem_filter.mp hφ).1 hB_at
          rw [piece, F16.verts_orbitC, Finset.mem_map] at hB_K
          obtain ⟨a, ha, hae⟩ := hB_K
          have heq : a = B_at.val := congrArg AtomOf.val hae
          rwa [heq] at ha
        have heq_val := F16.OrbitApi.atom_eq_of_mem (F16.cpf_isComplex Q.cs Q.chi)
          hα_atom hB_atom hxα (hxy ▸ hyB)
        have heq : α = B_at := by cases α; cases B_at; simp only [AtomOf.mk.injEq]; exact heq_val
        exact hαnotφ (heq ▸ hB_at)
      rw [hyj, lam_neg_simpleRoot Q F ω hω j hj, map_smul, smul_eq_mul,
        hω' j k, ite_eq_right hjk.symm, mul_zero]
    · exact (B_transp_and_compat Q F u δ L hcol hinv hNF ω hω b hαA hkt hsplit.2
        (Finset.mem_filter.mpr ⟨hB_at, hBN⟩) hyB).2.2
  have hnp : F8.IsNonpos (grp Q z0 (simpleRoot k)) := F8.nonpos_of_length_gt Q.cs z0 k hdr
  have hnotpos : grp Q z0 (simpleRoot k) ∉ positiveRoots Q.cs := by
    intro hpos
    exact (F8.root_nonneg_or_nonpos Q.cs _ hpos.1).2 ⟨hpos.2, hnp⟩
  by_contra hnotK
  have h4 := (lemma_4tw Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 hφ hφ_ne).mp hnotK
  exact hnotpos (h4 _ hPsi)

open Classical in
theorem thm_Btw_of_Mp (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b : Q.G)
    (φ : Finset (AtomOf (CPFVtx Q.B))) (hφ : φ ∈ Ublk Q F u δ L b)
    (hMp : φ.filter (fun A => ¬ IsNAtom Q F A) ∈ Mpblk Q F u δ L tb b) :
    φ ∈ Oblk Q F u δ L tb b := by
  have hcomp := F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
    (F16.cpf_isComplex Q.cs Q.chi)
  have hsplit := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφ
  refine Finset.mem_filter.mpr ⟨hφ, ?_⟩
  have hA_K : Ablk Q F u δ L b ∪ φ.filter (fun A => ¬ IsNAtom Q F A) ∈ Kbefore Q F u δ L tb b :=
    (Finset.mem_filter.mp hMp).2
  have hφ_sub : φ ⊆ Ablk Q F u δ L b ∪ φ.filter (fun A => ¬ IsNAtom Q F A) := by
    intro A hA
    by_cases hAN : IsNAtom Q F A
    · exact Finset.mem_union_left _ (hsplit.1 (Finset.mem_filter.mpr ⟨hA, hAN⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hAN⟩)
  obtain ⟨hσK, b', htb', g', hg', hsheet⟩ := Finset.mem_filter.mp hA_K
  exact Finset.mem_filter.mpr ⟨hcomp.2 _ hσK φ hφ_sub, b', htb', g', hg',
    fun A hA => hsheet A (hφ_sub hA)⟩

open Classical in
theorem thm_Btw_of_Rsub (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b z0 : Q.G) (hz0 : IsBlockMin Q L b z0)
    (hz0ne : z0 ≠ 1) (φ : Finset (AtomOf (CPFVtx Q.B))) (hφ : φ ∈ Ublk Q F u δ L b)
    (hφK : φ ∈ Kbefore Q F u δ L tb b) (hR : Rblk Q F u δ L b z0 ⊆ φ) :
    φ.filter (fun A => ¬ IsNAtom Q F A) ∈ Mpblk Q F u δ L tb b := by
  have hω' : ∀ (a b : Q.B), F16.CoxeterMatrix.geometricForm Q.M (simpleRoot b) (ω a) =
      if b = a then 1 else 0 := hω
  have hcomp := F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
    (F16.cpf_isComplex Q.cs Q.chi)
  have hsplit := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφ
  let τ := φ.filter (fun A => ¬ IsNAtom Q F A)
  refine Finset.mem_filter.mpr ⟨hsplit.2, ?_⟩
  by_cases hφ_empty : φ = ∅
  · have hR_empty : Rblk Q F u δ L b z0 = ∅ :=
      Finset.subset_empty.mp (hφ_empty ▸ hR)
    have hτ_empty : τ = ∅ := by simp [τ, hφ_empty]
    dsimp only [τ] at hτ_empty
    rw [hτ_empty, Finset.union_empty]
    by_cases hA_empty : Ablk Q F u δ L b = ∅
    · rw [hA_empty]
      exact hφ_empty ▸ hφK
    · have hA_ne : (Ablk Q F u δ L b).Nonempty := Finset.nonempty_of_ne_empty hA_empty
      have hA_U : Ablk Q F u δ L b ∈ Ublk Q F u δ L b := by
        have h := thm_Atw Q F u δ L hcol hinv hNF ω hω b (Finset.Subset.refl _)
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨hcomp.1, 1, Subgroup.one_mem _, fun A hA => absurd hA (Finset.notMem_empty A)⟩,
            fun A hA => absurd hA (Finset.notMem_empty A)⟩)
        rwa [Finset.union_empty] at h
      obtain ⟨k, hk⟩ := Q.cs.exists_rightDescent_of_ne_one hz0ne
      have hnot_type : ∀ A ∈ Ablk Q F u δ L b, ¬ HasType Q A k := by
        intro A hA hkt
        have hAR : A ∈ Rblk Q F u δ L b z0 := Finset.mem_filter.mpr ⟨hA, k, hkt, hk⟩
        rw [hR_empty] at hAR
        exact Finset.notMem_empty A hAR
      have hPsi : simpleRoot k ∈
          PsiT Q (((Ablk Q F u δ L b).biUnion AtomOf.val).image CPFVtx.root) ∩ positiveRoots Q.cs := by
        refine ⟨⟨F16.Glue.simpleRoot_mem_roots Q.cs k, fun a ha => ?_⟩,
          ⟨F16.Glue.simpleRoot_mem_roots Q.cs k, F8.Inv.isNonneg_simpleRoot k⟩⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
        have hAN : IsNAtom Q F A := (Finset.mem_filter.mp hA).2
        obtain ⟨j, hj, hxj⟩ := hAN.2 x hxA
        have hjk : j ≠ k := by
          intro h
          subst h
          exact hnot_type A hA ⟨x, hxA, hxj⟩
        rw [hxj, lam_neg_simpleRoot Q F ω hω j hj, map_smul, smul_eq_mul,
          hω' j k, ite_eq_right hjk.symm, mul_zero]
      have hnp : F8.IsNonpos (grp Q z0 (simpleRoot k)) := F8.nonpos_of_length_gt Q.cs z0 k hk
      have hnotpos : grp Q z0 (simpleRoot k) ∉ positiveRoots Q.cs := by
        intro hpos
        exact (F8.root_nonneg_or_nonpos Q.cs _ hpos.1).2 ⟨hpos.2, hnp⟩
      by_contra hnotK
      have h4 := (lemma_4tw Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 hA_U hA_ne).mp hnotK
      exact hnotpos (h4 _ hPsi)
  · have hφ_ne : φ.Nonempty := Finset.nonempty_of_ne_empty hφ_empty
    by_contra hnotK
    let S_rem := Ablk Q F u δ L b \ (φ.filter (IsNAtom Q F))
    have hstep : ∀ S : Finset (AtomOf (CPFVtx Q.B)), S ⊆ S_rem →
        ((Ablk Q F u δ L b \ S) ∪ τ) ∈ Ublk Q F u δ L b ∧
        ((Ablk Q F u δ L b \ S) ∪ τ) ∉ Kbefore Q F u δ L tb b := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sdiff_empty]
        exact ⟨thm_Atw Q F u δ L hcol hinv hNF ω hω b (Finset.Subset.refl _) hsplit.2, hnotK⟩
      | @insert α S hαS ih =>
        intro hSub
        have hSub' : S ⊆ S_rem := (Finset.subset_insert α S).trans hSub
        obtain ⟨hU_S, hnot_S⟩ := ih hSub'
        have hα_Srem : α ∈ S_rem := hSub (Finset.mem_insert_self α S)
        have hα_A : α ∈ Ablk Q F u δ L b := (Finset.mem_sdiff.mp hα_Srem).1
        have hα_notφ : α ∉ φ := by
          intro hαφ
          apply (Finset.mem_sdiff.mp hα_Srem).2
          exact Finset.mem_filter.mpr ⟨hαφ, (Finset.mem_filter.mp hα_A).2⟩
        have hα_notτ : α ∉ τ := fun h => hα_notφ (Finset.filter_subset _ φ h)
        have hα_mem_S : α ∈ (Ablk Q F u δ L b \ S) ∪ τ :=
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hα_A, hαS⟩)
        have hα_notR : α ∉ Rblk Q F u δ L b z0 := fun h => hα_notφ (hR h)
        have h_erase_eq : ((Ablk Q F u δ L b \ S) ∪ τ).erase α =
            (Ablk Q F u δ L b \ insert α S) ∪ τ := by
          ext A
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hAα, ⟨hAA, hAS⟩ | hAτ⟩
            · left; exact ⟨hAA, by rintro (rfl | h); exact hAα rfl; exact hAS h⟩
            · right; exact hAτ
          · rintro (⟨hAA, hAS⟩ | hAτ)
            · refine ⟨?_, Or.inl ⟨hAA, fun h => hAS (Or.inr h)⟩⟩
              rintro rfl
              exact hAS (Or.inl rfl)
            · refine ⟨?_, Or.inr hAτ⟩
              rintro rfl
              exact hα_notτ hAτ
        have hφ_sub : φ ⊆ (Ablk Q F u δ L b \ insert α S) ∪ τ := by
          intro A hA
          rw [Finset.mem_union]
          by_cases hAN : IsNAtom Q F A
          · left
            rw [Finset.mem_sdiff]
            refine ⟨hsplit.1 (Finset.mem_filter.mpr ⟨hA, hAN⟩), fun h => ?_⟩
            exact (Finset.mem_sdiff.mp (hSub h)).2 (Finset.mem_filter.mpr ⟨hA, hAN⟩)
          · right
            exact Finset.mem_filter.mpr ⟨hA, hAN⟩
        have hne_erased : (((Ablk Q F u δ L b \ S) ∪ τ).erase α).Nonempty := by
          rw [h_erase_eq]
          exact hφ_ne.mono hφ_sub
        have h5 := lemma_5tw Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 hU_S hnot_S
          hα_mem_S (Finset.mem_filter.mp hα_A).2 hα_notR hne_erased
        rw [h_erase_eq] at h5
        have hU' : (Ablk Q F u δ L b \ insert α S) ∪ τ ∈ Ublk Q F u δ L b :=
          thm_Atw Q F u δ L hcol hinv hNF ω hω b Finset.sdiff_subset hsplit.2
        exact ⟨hU', h5⟩
    have hfinal := (hstep S_rem (Finset.Subset.refl _)).2
    have hφ_eq : (Ablk Q F u δ L b \ S_rem) ∪ τ = φ := by
      ext A
      simp only [Finset.mem_union, Finset.mem_sdiff, S_rem, Finset.mem_filter, τ]
      constructor
      · rintro (⟨hAA, hnot⟩ | ⟨hAφ, _⟩)
        · by_contra hAφ
          apply hnot
          exact ⟨hAA, fun h => hAφ h.1⟩
        · exact hAφ
      · intro hAφ
        by_cases hAN : IsNAtom Q F A
        · left
          exact ⟨hsplit.1 (Finset.mem_filter.mpr ⟨hAφ, hAN⟩), fun h => h.2 ⟨hAφ, hAN⟩⟩
        · right; exact ⟨hAφ, hAN⟩
    rw [hφ_eq] at hfinal
    exact hfinal hφK

open Classical in
theorem thm_Btw (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b z0 : Q.G) (hz0 : IsBlockMin Q L b z0)
    (hz0ne : z0 ≠ 1) :
    (∅ : Finset (AtomOf (CPFVtx Q.B))) ∈ Kbefore Q F u δ L tb b ∧
      ∀ φ ∈ Ublk Q F u δ L b,
        (φ ∈ Oblk Q F u δ L tb b ↔
          (¬ Rblk Q F u δ L b z0 ⊆ φ) ∨
          (φ.filter (fun A => ¬ IsNAtom Q F A) ∈ Mpblk Q F u δ L tb b)) := by
  have hcomp := F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
    (F16.cpf_isComplex Q.cs Q.chi)
  have hkap_pos : 0 < kap Q L b := by
    rw [← hz0.2]
    exact Nat.pos_of_ne_zero fun h => hz0ne (Q.cs.length_eq_zero_iff.mp h)
  have hempty_Kbefore : (∅ : Finset (AtomOf (CPFVtx Q.B))) ∈ Kbefore Q F u δ L tb b := by
    let b0 : Q.G := cw Q
    have hkap0 : kap Q L b0 = 0 := by
      unfold kap
      apply Nat.eq_zero_of_le_zero
      refine Nat.sInf_le ⟨1, Subgroup.one_mem _, ?_⟩
      have h1 : 1 * b0 * cw Q = 1 := by
        simp only [b0, one_mul, cw, F49.BaseApi.prod_mul_self16]
      rw [h1, Q.cs.length_one]
    have htb0 : tb b0 < tb b := htb.2 b0 b (by omega)
    exact Finset.mem_filter.mpr ⟨hcomp.1, b0, htb0, 1, Subgroup.one_mem _,
      fun A hA => absurd hA (Finset.notMem_empty A)⟩
  refine ⟨hempty_Kbefore, fun φ hφ => ?_⟩
  constructor
  · intro hφO
    have hφK : φ ∈ Kbefore Q F u δ L tb b := (Finset.mem_filter.mp hφO).2
    by_cases hR : Rblk Q F u δ L b z0 ⊆ φ
    · right
      exact thm_Btw_of_Rsub Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 hz0ne φ hφ hφK hR
    · left; exact hR
  · rintro (hnotR | hMp)
    · by_cases hφ_empty : φ = ∅
      · refine Finset.mem_filter.mpr ⟨hφ, ?_⟩
        rw [hφ_empty]; exact hempty_Kbefore
      · exact thm_Btw_of_notR Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 φ hφ
          (Finset.nonempty_of_ne_empty hφ_empty) hnotR
    · exact thm_Btw_of_Mp Q F u δ L hcol hinv hNF ω hω tb htb b φ hφ hMp

end SectionC

section SectionD

theorem sign_insert_erase {V : Type*} [LinearOrder V] (s : Finset V) (a0 w : V)
    (ha0 : a0 ∉ s) (hw : w ∈ s) :
    sign (insert a0 s) w * sign (insert a0 s) a0 +
      sign (insert a0 (s.erase w)) a0 * sign s w = 0 := by
  have hne : w ≠ a0 := fun h => ha0 (h ▸ hw)
  have hc1 : ((insert a0 s).filter (· < a0)).card = (s.filter (· < a0)).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h | hx, hlt⟩
      · exact absurd (h ▸ hlt) (lt_irrefl a0)
      · exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨Or.inr hx, hlt⟩
  have hc2 : ((insert a0 (s.erase w)).filter (· < a0)).card =
      ((s.erase w).filter (· < a0)).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h | hx, hlt⟩
      · exact absurd (h ▸ hlt) (lt_irrefl a0)
      · exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨Or.inr hx, hlt⟩
  rcases lt_trichotomy w a0 with hwa | rfl | haw
  · -- w < a0
    have hs1 : (insert a0 s).filter (· < w) = s.filter (· < w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | hx, hlt⟩
        · exact absurd (lt_trans (h ▸ hlt) hwa) (lt_irrefl a0)
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    have hs2 : ((s.erase w).filter (· < a0)).card + 1 = (s.filter (· < a0)).card := by
      have heq : (s.erase w).filter (· < a0) = (s.filter (· < a0)).erase w := by
        ext x; simp [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw, hwa⟩)]
      have hpos : 0 < (s.filter (· < a0)).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwa⟩⟩
      omega
    simp only [sign, hs1, hc1, hc2, ← hs2]
    rw [pow_add, pow_one]
    ring
  · exact absurd rfl hne
  · -- a0 < w
    have hs1 : ((insert a0 s).filter (· < w)).card = (s.filter (· < w)).card + 1 := by
      have heq : (insert a0 s).filter (· < w) = insert a0 (s.filter (· < w)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hlt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hlt⟩
        · rintro (rfl | ⟨hx, hlt⟩)
          · exact ⟨Or.inl rfl, haw⟩
          · exact ⟨Or.inr hx, hlt⟩
      rw [heq, Finset.card_insert_of_notMem (fun h => ha0 (Finset.mem_filter.mp h).1)]
    have hs2 : (s.erase w).filter (· < a0) = s.filter (· < a0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        refine ⟨⟨fun h => absurd (lt_trans haw (h ▸ hlt)) (lt_irrefl a0), hx⟩, hlt⟩
    simp only [sign, hs1, hc1, hc2, hs2]
    rw [pow_add, pow_one]
    ring

theorem relHomology_subsingleton_of_cone {V : Type*} [LinearOrder V]
    (D : Finset (Finset V)) (a0 : V)
    (hins : ∀ s ∈ D, insert a0 s ∈ D) (her : ∀ s ∈ D, s.erase a0 ∈ D)
    (n : ℤ) :
    Subsingleton (homology D n) := by
  classical
  let mkH : ∀ (m1 m2 : ℤ), m2 = m1 + 1 → Chains D m1 →ₗ[ℤ] Chains D m2 := fun m1 m2 hm =>
    { toFun := fun c s =>
        if ha : a0 ∈ s.1 then
          have hmem : s.1.erase a0 ∈ faces D m1 := by
            have hs := s.2
            unfold faces at hs ⊢
            rw [Finset.mem_filter] at hs ⊢
            refine ⟨her s.1 hs.1, ?_⟩
            have hcard := Finset.card_erase_add_one ha
            omega
          sign s.1 a0 * c ⟨s.1.erase a0, hmem⟩
        else 0
      map_add' := fun a b => by
        funext s
        by_cases ha : a0 ∈ s.1 <;> simp [ha, mul_add]
      map_smul' := fun r a => by
        funext s
        by_cases ha : a0 ∈ s.1 <;> simp [ha]; ring }
  let h0 : Chains D n →ₗ[ℤ] Chains D (n + 1) := mkH n (n + 1) rfl
  let h1 : Chains D (n - 1) →ₗ[ℤ] Chains D n := mkH (n - 1) n (by ring)
  have hhom : ∀ c : Chains D n,
      bd D (n + 1) n (h0 c) + h1 (bd D n (n - 1) c) = c := by
    intro c
    have hc_sum : c = ∑ t0 : faces D n, c t0 • Pi.single t0 (1 : ℤ) := by
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single t]
      · simp
      · intro b _ hbt; rw [ite_eq_right hbt.symm, mul_zero]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [hc_sum]
    simp only [map_sum, map_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t0 _ => ?_
    rw [← smul_add]
    congr 1
    funext t
    simp only [Pi.add_apply, Pi.single_apply]
    have ht0D : t0.1 ∈ faces D n := t0.2
    have htD : t.1 ∈ faces D n := t.2
    unfold faces at ht0D htD
    rw [Finset.mem_filter] at ht0D htD
    by_cases ha0_t0 : a0 ∈ t0.1
    · have hh1 : bd D (n + 1) n (h0 (Pi.single t0 1)) t = 0 := by
        simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs_zero : h0 (Pi.single t0 1) s = 0 := by
          simp only [h0, mkH, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with ha
          · simp only [Pi.single_apply]
            split_ifs with heq
            · exfalso
              have := congrArg (a0 ∈ ·) (congrArg Subtype.val heq)
              simp only [Finset.notMem_erase, ha0_t0] at this
              exact Bool.false_ne_true (by simpa using this)
            · simp
          · rfl
        rw [hs_zero, mul_zero]
      have hh2 : h1 (bd D n (n - 1) (Pi.single t0 1)) t = if t0 = t then 1 else 0 := by
        simp only [h1, mkH, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases ha0_t : a0 ∈ t.1
        · rw [dif_pos ha0_t]
          simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix, Pi.single_apply]
          rw [Finset.sum_eq_single t0]
          · rw [ite_eq_left (rfl : t0 = t0), mul_one]
            by_cases hteq : t0 = t
            · subst hteq
              rw [ite_eq_left rfl, Finset.sum_eq_single a0]
              · rw [ite_eq_left rfl]
                simp [sign, ← pow_add, ← two_mul, pow_mul]
              · intro v _ hva0
                rw [ite_eq_right]
                intro heq
                have ha0_er : a0 ∈ t0.1.erase v := Finset.mem_erase.mpr ⟨hva0.symm, ha0_t⟩
                rw [heq] at ha0_er
                exact Finset.notMem_erase a0 t0.1 ha0_er
              · intro ha0_mem; exact absurd ha0_t ha0_mem
            · rw [ite_eq_right hteq]
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv => ?_)
              rw [ite_eq_right]
              intro heq
              by_cases hva0 : v = a0
              · rw [hva0] at heq
                apply hteq
                apply Subtype.ext
                ext x
                by_cases hxa : x = a0
                · subst hxa; exact ⟨fun _ => ha0_t, fun _ => ha0_t0⟩
                · have hx := congrArg (x ∈ ·) heq
                  simp only [Finset.mem_erase, hxa, ne_eq, not_false_eq_true, true_and] at hx
                  exact iff_of_eq hx
              · have ha0_er : a0 ∈ t0.1.erase v := Finset.mem_erase.mpr ⟨Ne.symm hva0, ha0_t0⟩
                rw [heq] at ha0_er
                exact Finset.notMem_erase a0 t.1 ha0_er
          · intro b _ hbt0
            rw [ite_eq_right hbt0, mul_zero]
          · intro ht0u; exact absurd (Finset.mem_univ t0) ht0u
        · rw [dif_neg ha0_t]
          by_cases hteq : t0 = t
          · exact absurd (hteq ▸ ha0_t0) ha0_t
          · simp [hteq]
      rw [hh1, hh2, zero_add]
      exact if_congr eq_comm rfl rfl
    · -- a0 ∉ t0.1
      have hs0_mem : insert a0 t0.1 ∈ faces D (n + 1) := by
        unfold faces
        rw [Finset.mem_filter]
        refine ⟨hins t0.1 ht0D.1, ?_⟩
        rw [Finset.card_insert_of_notMem ha0_t0]
        omega
      let s0 : faces D (n + 1) := ⟨insert a0 t0.1, hs0_mem⟩
      have hh1 : bd D (n + 1) n (h0 (Pi.single t0 1)) t =
          (∑ v ∈ s0.1, if s0.1.erase v = t.1 then sign s0.1 v else 0) * sign s0.1 a0 := by
        simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix]
        rw [Finset.sum_eq_single s0]
        · simp only [h0, mkH, LinearMap.coe_mk, AddHom.coe_mk]
          have ha0_s0 : a0 ∈ s0.1 := Finset.mem_insert_self a0 t0.1
          rw [dif_pos ha0_s0]
          have hmem : s0.1.erase a0 ∈ faces D n := by
            rw [Finset.erase_insert ha0_t0]
            exact t0.2
          have heq : (⟨s0.1.erase a0, hmem⟩ : faces D n) = t0 :=
            Subtype.ext (Finset.erase_insert ha0_t0)
          rw [heq, Pi.single_eq_same, mul_one]
        · intro s _ hss0
          have hz : h0 (Pi.single t0 1) s = 0 := by
            simp only [h0, mkH, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with ha0_s
            · rw [Pi.single_apply, ite_eq_right]
              · simp
              · intro heq
                apply hss0
                apply Subtype.ext
                have h_ins := congrArg (insert a0 ·) (congrArg Subtype.val heq)
                simpa [Finset.insert_erase ha0_s, s0] using h_ins
            · rfl
          rw [hz, mul_zero]
        · intro hs0u; exact absurd (Finset.mem_univ s0) hs0u
      have hh2 : h1 (bd D n (n - 1) (Pi.single t0 1)) t =
          if ha : a0 ∈ t.1 then
            sign t.1 a0 * ∑ v ∈ t0.1, if t0.1.erase v = t.1.erase a0 then sign t0.1 v else 0
          else 0 := by
        simp only [h1, mkH, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases ha0_t : a0 ∈ t.1
        · rw [dif_pos ha0_t, dif_pos ha0_t]
          congr 1
          simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix, Pi.single_apply]
          rw [Finset.sum_eq_single t0]
          · simp
          · intro b _ hbt0; rw [ite_eq_right hbt0, mul_zero]
          · intro ht0u; exact absurd (Finset.mem_univ t0) ht0u
        · rw [dif_neg ha0_t, dif_neg ha0_t]
      by_cases ht_eq : t0 = t
      · subst ht_eq
        rw [ite_eq_left rfl, hh2, dif_neg ha0_t0, add_zero, hh1]
        rw [Finset.sum_eq_single a0]
        · rw [ite_eq_left (Finset.erase_insert ha0_t0)]
          simp [sign, ← pow_add, ← two_mul, pow_mul]
        · intro v hvs hvne
          rw [ite_eq_right]
          intro heq
          have := congrArg (a0 ∈ ·) heq
          have ha0_er : a0 ∈ s0.1.erase v := Finset.mem_erase.mpr ⟨hvne.symm, Finset.mem_insert_self a0 t0.1⟩
          rw [this] at ha0_er
          exact ha0_t0 ha0_er
        · intro ha0s; exact absurd (Finset.mem_insert_self a0 t0.1) ha0s
      · rw [ite_eq_right (Ne.symm ht_eq)]
        by_cases ha0_t : a0 ∈ t.1
        · by_cases hex : ∃ w ∈ t0.1, t.1 = insert a0 (t0.1.erase w)
          · obtain ⟨w, hw_t0, htw⟩ := hex
            have hwa0 : w ≠ a0 := fun h => ha0_t0 (h ▸ hw_t0)
            have ht1_sum : (∑ v ∈ s0.1, if s0.1.erase v = t.1 then sign s0.1 v else 0) =
                sign s0.1 w := by
              rw [Finset.sum_eq_single w]
              · rw [ite_eq_left]
                ext x
                simp only [s0, Finset.mem_erase, Finset.mem_insert, htw]
                constructor
                · rintro ⟨hxw, rfl | hx⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxw, hx⟩
                · rintro (rfl | ⟨hxw, hx⟩)
                  · exact ⟨hwa0.symm, Or.inl rfl⟩
                  · exact ⟨hxw, Or.inr hx⟩
              · intro v hvs hvw
                rw [ite_eq_right]
                intro heq
                apply hvw
                have hvs' : v ∈ s0.1 := hvs
                have hvt : v ∉ t.1 := by
                  intro hvt
                  have := congrArg (v ∈ ·) heq
                  simp [Finset.mem_erase, hvt] at this
                rw [htw] at hvt
                rcases Finset.mem_insert.mp hvs' with hv_eq | hvt0
                · exact False.elim (hvt (hv_eq ▸ Finset.mem_insert_self a0 (t0.1.erase w)))
                · by_contra hvw'
                  exact hvt (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw', hvt0⟩))
              · intro hws; exact absurd (Finset.mem_insert_of_mem hw_t0) hws
            have ht2_sum : (∑ v ∈ t0.1, if t0.1.erase v = t.1.erase a0 then sign t0.1 v else 0) =
                sign t0.1 w := by
              rw [Finset.sum_eq_single w]
              · rw [ite_eq_left]
                rw [htw, Finset.erase_insert (fun h => ha0_t0 (Finset.erase_subset w t0.1 h))]
              · intro v hvt0 hvw
                rw [ite_eq_right]
                intro heq
                apply hvw
                have h_eq : t0.1.erase v = t0.1.erase w := by
                  rw [heq, htw, Finset.erase_insert (fun h => ha0_t0 (Finset.erase_subset w t0.1 h))]
                have hv_not : v ∉ t0.1.erase w := by
                  intro hmem
                  have := congrArg (v ∈ ·) h_eq
                  simp [Finset.mem_erase, hmem] at this
                exact absurd hvt0 (fun h => hv_not (Finset.mem_erase.mpr ⟨hvw, h⟩))
              · intro hw'; exact absurd hw_t0 hw'
            rw [hh1, hh2, dif_pos ha0_t, ht1_sum, ht2_sum, htw]
            exact sign_insert_erase t0.1 a0 w ha0_t0 hw_t0
          · -- neither `w` exists, so both sums are 0
            have ht1_sum : (∑ v ∈ s0.1, if s0.1.erase v = t.1 then sign s0.1 v else 0) = 0 := by
              refine Finset.sum_eq_zero fun v hv => ?_
              rw [ite_eq_right]
              intro heq
              rcases Finset.mem_insert.mp hv with hv_eq | hvt0
              · apply ht_eq
                apply Subtype.ext
                rw [← heq, hv_eq]
                exact (Finset.erase_insert ha0_t0).symm
              · apply hex
                refine ⟨v, hvt0, ?_⟩
                rw [← heq]
                ext x
                simp only [s0, Finset.mem_insert, Finset.mem_erase]
                have hva0 : v ≠ a0 := fun h => ha0_t0 (h ▸ hvt0)
                constructor
                · rintro ⟨hxv, rfl | hx⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxv, hx⟩
                · rintro (rfl | ⟨hxv, hx⟩)
                  · exact ⟨hva0.symm, Or.inl rfl⟩
                  · exact ⟨hxv, Or.inr hx⟩
            have ht2_sum : (∑ v ∈ t0.1, if t0.1.erase v = t.1.erase a0 then sign t0.1 v else 0) = 0 := by
              refine Finset.sum_eq_zero fun v hv => ?_
              rw [ite_eq_right]
              intro heq
              apply hex
              refine ⟨v, hv, ?_⟩
              rw [← Finset.insert_erase ha0_t, ← heq]
            rw [hh1, hh2, dif_pos ha0_t, ht1_sum, ht2_sum, zero_mul, mul_zero, add_zero]
        · -- a0 ∉ t.1 and t0 ≠ t
          have ht1_sum : (∑ v ∈ s0.1, if s0.1.erase v = t.1 then sign s0.1 v else 0) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            rw [ite_eq_right]
            intro heq
            rcases Finset.mem_insert.mp hv with hv_eq | hvt0
            · exact ht_eq (Subtype.ext (by rw [← heq, hv_eq]; exact (Finset.erase_insert ha0_t0).symm))
            · have ha0_er : a0 ∈ s0.1.erase v :=
                Finset.mem_erase.mpr ⟨fun h => ha0_t0 (h ▸ hvt0), Finset.mem_insert_self a0 t0.1⟩
              rw [heq] at ha0_er
              exact ha0_t ha0_er
          rw [hh1, hh2, dif_neg ha0_t, ht1_sum, zero_mul, add_zero]
  constructor
  intro x y
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  rename_i x y
  have hzero : ∀ z : LinearMap.ker (bd D n (n - 1)), Submodule.Quotient.mk z =
      (0 : homology D n) := by
    intro z
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.mem_range]
    refine ⟨h0 z.1, ?_⟩
    have hz := hhom z.1
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at hz
    exact hz
  exact (hzero x).trans (hzero y).symm

def invCard {V : Type*} [LinearOrder V] (A τ : Finset V) : ℕ :=
  ((A ×ˢ τ).filter fun p => p.1 < p.2).card

def twist {V : Type*} [LinearOrder V] (A τ : Finset V) : ℤ :=
  (-1) ^ invCard A τ

theorem twist_mul_sign {V : Type*} [LinearOrder V] (A τ : Finset V)
    (hdisj : Disjoint A τ) {v : V} (hv : v ∈ τ) :
    twist A τ * sign (A ∪ τ) v = twist A (τ.erase v) * sign τ v := by
  have hsign : sign (A ∪ τ) v = (-1) ^ (A.filter (· < v)).card * sign τ v := by
    have heq : (A ∪ τ).filter (· < v) = A.filter (· < v) ∪ τ.filter (· < v) := by
      ext x; simp [Finset.mem_filter, Finset.mem_union]; tauto
    have hdj : Disjoint (A.filter (· < v)) (τ.filter (· < v)) :=
      hdisj.mono (Finset.filter_subset _ A) (Finset.filter_subset _ τ)
    simp only [sign, heq, Finset.card_union_of_disjoint hdj, pow_add]
  have hinv : invCard A τ = invCard A (τ.erase v) + (A.filter (· < v)).card := by
    unfold invCard
    have hsplit : (A ×ˢ τ).filter (fun p => p.1 < p.2) =
        (A ×ˢ (τ.erase v)).filter (fun p => p.1 < p.2) ∪
        ((A.filter (· < v)).map ⟨fun a => (a, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbv : b = v
        · right; refine ⟨a, ⟨ha, hbv ▸ hab⟩, ?_⟩; subst hbv; rfl
        · left; exact ⟨⟨ha, hbv, hb⟩, hab⟩
      · rintro (⟨⟨ha, _, hb⟩, hab⟩ | ⟨a', ⟨ha', hlt⟩, heq⟩)
        · exact ⟨⟨ha, hb⟩, hab⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨ha', hv⟩, hlt⟩
    have hdj : Disjoint ((A ×ˢ (τ.erase v)).filter (fun p => p.1 < p.2))
        ((A.filter (· < v)).map ⟨fun a => (a, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h1
      obtain ⟨⟨_, hbv, _⟩, _⟩ := h1
      obtain ⟨a', _, heq⟩ := Finset.mem_map.mp h2
      exact hbv (Prod.mk.inj heq).2.symm
    rw [hsplit, Finset.card_union_of_disjoint hdj, Finset.card_map]
  simp only [twist, hinv, hsign, pow_add]
  calc ((-1 : ℤ) ^ invCard A (τ.erase v) * (-1) ^ (A.filter (· < v)).card) *
        ((-1) ^ (A.filter (· < v)).card * sign τ v)
      = (-1) ^ invCard A (τ.erase v) *
          (((-1) ^ (A.filter (· < v)).card * (-1) ^ (A.filter (· < v)).card) * sign τ v) := by ring
    _ = (-1) ^ invCard A (τ.erase v) * (1 * sign τ v) := by
        have hsq : ((-1 : ℤ) ^ (A.filter (· < v)).card) * (-1) ^ (A.filter (· < v)).card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hsq]
    _ = (-1) ^ invCard A (τ.erase v) * sign τ v := by ring

theorem relHomology_shift_of_join {V : Type*} [LinearOrder V]
    (D1 D2 : Finset (Finset V)) (A : Finset V)
    (hdisj : ∀ τ ∈ D1, Disjoint A τ)
    (hD2 : ∀ s, s ∈ D2 ↔ A ⊆ s ∧ s \ A ∈ D1) (n : ℤ) :
    Nonempty (homology D1 n ≃ₗ[ℤ] homology D2 (n + (A.card : ℤ))) := by
  classical
  let k : ℤ := A.card
  have hmem_sdiff : ∀ (m : ℤ) (s : faces D2 (m + k)), s.1 \ A ∈ faces D1 m := by
    intro m s
    have hs := s.2
    unfold faces at hs ⊢
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨hAsub, hsD1⟩ := (hD2 s.1).mp hs.1
    refine ⟨hsD1, ?_⟩
    have hle := Finset.card_le_card hAsub
    rw [Finset.card_sdiff_of_subset hAsub]
    omega
  have hmem_union : ∀ (m : ℤ) (τ : faces D1 m), A ∪ τ.1 ∈ faces D2 (m + k) := by
    intro m τ
    have hτ := τ.2
    unfold faces at hτ ⊢
    rw [Finset.mem_filter] at hτ ⊢
    have hdj := hdisj τ.1 hτ.1
    refine ⟨(hD2 (A ∪ τ.1)).mpr ⟨Finset.subset_union_left, by
      rw [Finset.union_sdiff_cancel_left hdj]; exact hτ.1⟩, ?_⟩
    rw [Finset.card_union_of_disjoint hdj]
    omega
  have htwist2 : ∀ τ : Finset V, twist A τ * twist A τ = 1 := fun τ => by
    simp only [twist, ← pow_add, ← two_mul, pow_mul]; norm_num
  let Φ : ∀ m : ℤ, Chains D1 m ≃ₗ[ℤ] Chains D2 (m + k) := fun m =>
    { toFun := fun c s => twist A (s.1 \ A) * c ⟨s.1 \ A, hmem_sdiff m s⟩
      invFun := fun d τ => twist A τ.1 * d ⟨A ∪ τ.1, hmem_union m τ⟩
      map_add' := fun a b => by funext s; simp [mul_add]
      map_smul' := fun r a => by funext s; simp; ring
      left_inv := fun c => by
        funext τ
        have hdj := hdisj τ.1 (Finset.mem_filter.mp τ.2).1
        have heq : (A ∪ τ.1) \ A = τ.1 := Finset.union_sdiff_cancel_left hdj
        simp only
        have hsub : (⟨(A ∪ τ.1) \ A, hmem_sdiff m ⟨A ∪ τ.1, hmem_union m τ⟩⟩ : faces D1 m) = τ :=
          Subtype.ext heq
        rw [hsub, heq, ← mul_assoc, htwist2, one_mul]
      right_inv := fun d => by
        funext s
        obtain ⟨hAsub, _⟩ := (hD2 s.1).mp (Finset.mem_filter.mp s.2).1
        have heq : A ∪ (s.1 \ A) = s.1 := Finset.union_sdiff_of_subset hAsub
        simp only
        have hsub : (⟨A ∪ (s.1 \ A), hmem_union m ⟨s.1 \ A, hmem_sdiff m s⟩⟩ : faces D2 (m + k)) = s :=
          Subtype.ext heq
        rw [hsub, ← mul_assoc, htwist2, one_mul] }
  have hbd_comm : ∀ (m n : ℤ) (c : Chains D1 m),
      bd D2 (m + k) (n + k) (Φ m c) = Φ n (bd D1 m n c) := by
    intro m n c
    funext t
    obtain ⟨hAt, htD1⟩ := (hD2 t.1).mp (Finset.mem_filter.mp t.2).1
    have ht_dj : Disjoint A (t.1 \ A) :=
      Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
    simp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, bd,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s _ => ⟨s.1 \ A, hmem_sdiff m s⟩) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_univ _
    · intro s1 _ s2 _ h
      have h1 := (hD2 s1.1).mp (Finset.mem_filter.mp s1.2).1 |>.1
      have h2 := (hD2 s2.1).mp (Finset.mem_filter.mp s2.2).1 |>.1
      have h' : s1.1 \ A = s2.1 \ A := congrArg Subtype.val h
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h']
    · intro τ _
      exact ⟨⟨A ∪ τ.1, hmem_union m τ⟩, Finset.mem_univ _,
        Subtype.ext (Finset.union_sdiff_cancel_left (hdisj τ.1 (Finset.mem_filter.mp τ.2).1))⟩
    · intro s _
      obtain ⟨hAs, hsD1⟩ := (hD2 s.1).mp (Finset.mem_filter.mp s.2).1
      have hsdj : Disjoint A (s.1 \ A) :=
        Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
      have hs_eq : s.1 = A ∪ (s.1 \ A) := (Finset.union_sdiff_of_subset hAs).symm
      have hsum_eq : (∑ v ∈ s.1, if s.1.erase v = t.1 then sign s.1 v else 0) *
            twist A (s.1 \ A) =
          twist A (t.1 \ A) *
            (∑ v ∈ s.1 \ A, if (s.1 \ A).erase v = t.1 \ A then sign (s.1 \ A) v else 0) := by
        have hsplit : ∑ v ∈ s.1, (if s.1.erase v = t.1 then sign s.1 v else 0) =
            ∑ v ∈ s.1 \ A, (if s.1.erase v = t.1 then sign s.1 v else 0) := by
          rw [← Finset.sum_sdiff hAs]
          have hA0 : ∑ v ∈ A, (if s.1.erase v = t.1 then sign s.1 v else 0) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            rw [ite_eq_right]
            intro heq
            have hv_not : v ∉ s.1.erase v := Finset.notMem_erase v s.1
            rw [heq] at hv_not
            exact hv_not (hAt hv)
          rw [hA0, add_zero]
        rw [hsplit, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hiff : s.1.erase v = t.1 ↔ (s.1 \ A).erase v = t.1 \ A := by
          have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
          constructor
          · intro h
            rw [← h, Finset.erase_sdiff_comm]
          · intro h
            have h1 := congrArg (A ∪ ·) h
            rw [Finset.union_sdiff_of_subset hAt] at h1
            have h2 : A ∪ (s.1 \ A).erase v = s.1.erase v := by
              ext x
              simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
              constructor
              · rintro (hxA | ⟨hxv, hxs, _⟩)
                · exact ⟨fun hx => hvA (hx ▸ hxA), hAs hxA⟩
                · exact ⟨hxv, hxs⟩
              · rintro ⟨hxv, hxs⟩
                by_cases hxA : x ∈ A
                · exact Or.inl hxA
                · exact Or.inr ⟨hxv, hxs, hxA⟩
            rw [← h2, h1]
        by_cases hcond : s.1.erase v = t.1
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
          have h_er_eq : (s.1 \ A).erase v = t.1 \ A := hiff.mp hcond
          rw [← h_er_eq]
          have h1 := twist_mul_sign A (s.1 \ A) hsdj hv
          rw [← hs_eq] at h1
          rw [mul_comm]
          exact h1
        · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h)), zero_mul, mul_zero]
      rw [← mul_assoc, hsum_eq, mul_assoc]
  have heq_sub : ∀ c : Chains D1 n,
      (c ∈ LinearMap.ker (bd D1 n (n - 1)) ↔ Φ n c ∈ LinearMap.ker (bd D2 (n + k) (n + k - 1))) ∧
      (c ∈ LinearMap.range (bd D1 (n + 1) n) ↔
        Φ n c ∈ LinearMap.range (bd D2 (n + k + 1) (n + k))) := by
    intro c
    constructor
    · rw [LinearMap.mem_ker, LinearMap.mem_ker, show n + k - 1 = (n - 1) + k by ring,
        hbd_comm n (n - 1) c]
      constructor
      · intro h; rw [h, map_zero]
      · intro h; exact (Φ (n - 1)).injective (by rw [h, map_zero])
    · rw [LinearMap.mem_range, LinearMap.mem_range, show n + k + 1 = (n + 1) + k by ring]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨Φ (n + 1) y, hbd_comm (n + 1) n y⟩
      · rintro ⟨y, hy⟩
        refine ⟨(Φ (n + 1)).symm y, ?_⟩
        apply (Φ n).injective
        rw [← hbd_comm (n + 1) n, LinearEquiv.apply_symm_apply, hy]
  let eKer : LinearMap.ker (bd D1 n (n - 1)) ≃ₗ[ℤ] LinearMap.ker (bd D2 (n + k) (n + k - 1)) :=
    { toFun := fun z => ⟨Φ n z.1, (heq_sub z.1).1.mp z.2⟩
      invFun := fun w => ⟨(Φ n).symm w.1, (heq_sub ((Φ n).symm w.1)).1.mpr (by simp)⟩
      map_add' := fun a b => Subtype.ext ((Φ n).map_add a.1 b.1)
      map_smul' := fun r a => Subtype.ext ((Φ n).map_smul r a.1)
      left_inv := fun z => Subtype.ext ((Φ n).left_inv z.1)
      right_inv := fun w => Subtype.ext ((Φ n).right_inv w.1) }
  refine ⟨Submodule.Quotient.equiv _ _ eKer ?_⟩
  ext z
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (heq_sub w.1).2.mp hw
  · intro hz
    exact ⟨eKer.symm z, (heq_sub (eKer.symm z).1).2.mpr (by simpa [eKer] using hz),
      eKer.apply_symm_apply z⟩

open Classical in
theorem stepGood_of_block (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (ω : Q.B → Q.B →₀ ℝ) (hω : F8.IsFundamentalWeights Q.M ω)
    (hP2 : P2star Q F u δ L) (tb : Q.G → ℕ) (htb : IsBlockOrder Q L tb) (b : Q.G) :
    StepGood (Ublk Q F u δ L b) (Oblk Q F u δ L tb b) (dim (piece Q (some F) u δ)) := by
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let P_coset : Finset Q.G := Finset.univ.filter fun g => g ∈ F16.parabolic Q.cs ↑L
  have hcoset_ne : (P_coset.image fun g => g * b * cw Q).Nonempty :=
    ⟨1 * b * cw Q, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subgroup.one_mem _⟩)⟩
  obtain ⟨z0, hz0_mem, hz0_min⟩ := Finset.exists_min_image
    (P_coset.image fun g => g * b * cw Q) Q.cs.length hcoset_ne
  obtain ⟨gz0, hgz0_mem, hz0_eq⟩ := Finset.mem_image.mp hz0_mem
  have hz0 : IsBlockMin Q L b z0 := by
    refine ⟨⟨gz0, (Finset.mem_filter.mp hgz0_mem).2, hz0_eq.symm⟩, ?_⟩
    unfold kap
    apply le_antisymm
    · refine le_csInf ⟨Q.cs.length (1 * b * cw Q), ⟨1, Subgroup.one_mem _, rfl⟩⟩ ?_
      rintro _ ⟨g, hg, rfl⟩
      exact hz0_min _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
    · exact Nat.sInf_le ⟨gz0, (Finset.mem_filter.mp hgz0_mem).2, congrArg Q.cs.length hz0_eq⟩
  by_cases hz01 : z0 = 1
  · -- First block: O_β = ∅
    have hkap0 : kap Q L b = 0 := by rw [← hz0.2, hz01, Q.cs.length_one]
    have hO_empty : Oblk Q F u δ L tb b = ∅ := by
      ext φ
      simp only [Oblk, Kbefore, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ _ ⟨b', htb', _⟩
      have hkap_le : kap Q L b ≤ kap Q L b' := by rw [hkap0]; exact Nat.zero_le _
      by_cases hlt : kap Q L b < kap Q L b'
      · exact absurd htb' (not_lt.mpr (htb.2 b b' hlt).le)
      · have hkeq : kap Q L b' = 0 := by omega
        -- Wait: any block with kap = 0 has tb b' = tb b? No! Wait: ties can be in any order!

        have hb'_coset : b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L := by
          let P' := Finset.univ.filter fun g => g ∈ F16.parabolic Q.cs ↑L
          have hne' : (P'.image fun g => g * b' * cw Q).Nonempty :=
            ⟨1 * b' * cw Q, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Subgroup.one_mem _⟩)⟩
          obtain ⟨z', hz'_mem, hz'_min⟩ := Finset.exists_min_image
            (P'.image fun g => g * b' * cw Q) Q.cs.length hne'
          obtain ⟨gz', hgz'_mem, hz'_eq⟩ := Finset.mem_image.mp hz'_mem
          have hlen' : Q.cs.length z' = 0 := by
            rw [← hkeq]
            unfold kap
            apply le_antisymm
            · refine le_csInf ⟨Q.cs.length (1 * b' * cw Q), ⟨1, Subgroup.one_mem _, rfl⟩⟩ ?_
              rintro _ ⟨g, hg, rfl⟩
              exact hz'_min _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
            · exact Nat.sInf_le ⟨gz', (Finset.mem_filter.mp hgz'_mem).2, congrArg Q.cs.length hz'_eq⟩
          have hz'1 : z' = 1 := Q.cs.length_eq_zero_iff.mp hlen'
          have h1 : gz' * b' * cw Q = gz0 * b * cw Q := by rw [hz'_eq, hz0_eq, hz'1, hz01]
          have hb'b : b' * b⁻¹ = gz'⁻¹ * gz0 := by
            have h2 := congrArg (fun x => x * (cw Q)⁻¹) h1
            simp only [mul_assoc, mul_inv_cancel, mul_one] at h2
            calc b' * b⁻¹ = gz'⁻¹ * (gz' * b') * b⁻¹ := by group
              _ = gz'⁻¹ * (gz0 * b) * b⁻¹ := by rw [h2]
              _ = gz'⁻¹ * gz0 := by group
          rw [hb'b]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Finset.mem_filter.mp hgz'_mem).2)
            (Finset.mem_filter.mp hgz0_mem).2
        have heq_tb := (htb.1 b b').mpr hb'_coset
        omega
    by_cases hA_empty : Ablk Q F u δ L b = ∅
    · have hR_empty : Rblk Q F u δ L b z0 = Ablk Q F u δ L b := by
        ext A; simp [Rblk, hA_empty]
      have hP2_b := hP2 tb htb b z0 hz0 hR_empty
      have hUM : Mblk Q F u δ L b = Ublk Q F u δ L b := by
        ext φ
        simp only [Mblk, Finset.mem_filter, and_iff_left_iff_imp]
        intro hφ A hA hAN
        have hmem : A ∈ Ablk Q F u δ L b :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨φ, hφ, hA⟩, hAN⟩
        rw [hA_empty] at hmem
        exact Finset.notMem_empty A hmem
      have hMp_empty : Mpblk Q F u δ L tb b = ∅ := by
        ext τ
        simp only [Mpblk, Kbefore, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro _ _ ⟨b', htb', _⟩
        have hkap_le : kap Q L b ≤ kap Q L b' := by rw [hkap0]; exact Nat.zero_le _
        by_cases hlt : kap Q L b < kap Q L b'
        · exact absurd htb' (not_lt.mpr (htb.2 b b' hlt).le)
        · have hkeq : kap Q L b' = 0 := by omega
          have hb'_coset : b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L := by
            let P' := Finset.univ.filter fun g => g ∈ F16.parabolic Q.cs ↑L
            have hne' : (P'.image fun g => g * b' * cw Q).Nonempty :=
              ⟨1 * b' * cw Q, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Subgroup.one_mem _⟩)⟩
            obtain ⟨z', hz'_mem, hz'_min⟩ := Finset.exists_min_image
              (P'.image fun g => g * b' * cw Q) Q.cs.length hne'
            obtain ⟨gz', hgz'_mem, hz'_eq⟩ := Finset.mem_image.mp hz'_mem
            have hlen' : Q.cs.length z' = 0 := by
              rw [← hkeq]
              unfold kap
              apply le_antisymm
              · refine le_csInf ⟨Q.cs.length (1 * b' * cw Q), ⟨1, Subgroup.one_mem _, rfl⟩⟩ ?_
                rintro _ ⟨g, hg, rfl⟩
                exact hz'_min _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
              · exact Nat.sInf_le ⟨gz', (Finset.mem_filter.mp hgz'_mem).2, congrArg Q.cs.length hz'_eq⟩
            have hz'1 : z' = 1 := Q.cs.length_eq_zero_iff.mp hlen'
            have h1 : gz' * b' * cw Q = gz0 * b * cw Q := by rw [hz'_eq, hz0_eq, hz'1, hz01]
            have hb'b : b' * b⁻¹ = gz'⁻¹ * gz0 := by
              have h2 := congrArg (fun x => x * (cw Q)⁻¹) h1
              simp only [mul_assoc, mul_inv_cancel, mul_one] at h2
              calc b' * b⁻¹ = gz'⁻¹ * (gz' * b') * b⁻¹ := by group
                _ = gz'⁻¹ * (gz0 * b) * b⁻¹ := by rw [h2]
                _ = gz'⁻¹ * gz0 := by group
            rw [hb'b]
            exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Finset.mem_filter.mp hgz'_mem).2)
              (Finset.mem_filter.mp hgz0_mem).2
          have heq_tb := (htb.1 b b').mpr hb'_coset
          omega
      rw [hUM, hMp_empty] at hP2_b
      rw [hO_empty]
      simpa [hA_empty] using hP2_b
    · -- Ablk ≠ ∅, O_β = ∅: Ublk is a cone over a0 ∈ Ablk
      obtain ⟨a0, ha0⟩ := Finset.nonempty_of_ne_empty hA_empty
      have ha0N : IsNAtom Q F a0 := (Finset.mem_filter.mp ha0).2
      have hcone : ∀ n : ℤ, Subsingleton (relHomology (Ublk Q F u δ L b) (Oblk Q F u δ L tb b) n) := by
        intro n
        apply relHomology_subsingleton_of_cone (Ublk Q F u δ L b \ Oblk Q F u δ L tb b) a0
        · intro φ hφ
          rw [Finset.mem_sdiff, hO_empty] at hφ ⊢
          refine ⟨?_, Finset.notMem_empty _⟩
          have hsp := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφ.1
          rw [Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b]
          refine ⟨?_, ?_⟩
          · intro A hA
            rw [Finset.mem_filter, Finset.mem_insert] at hA
            rcases hA.1 with rfl | hAφ
            · exact ha0
            · exact hsp.1 (Finset.mem_filter.mpr ⟨hAφ, hA.2⟩)
          · have hfeq : (insert a0 φ).filter (fun A => ¬ IsNAtom Q F A) =
                φ.filter (fun A => ¬ IsNAtom Q F A) := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hAφ, hnot⟩
                · exact absurd ha0N hnot
                · exact ⟨hAφ, hnot⟩
              · rintro ⟨hAφ, hnot⟩
                exact ⟨Or.inr hAφ, hnot⟩
            rw [hfeq]; exact hsp.2
        · intro φ hφ
          rw [Finset.mem_sdiff, hO_empty] at hφ ⊢
          refine ⟨?_, Finset.notMem_empty _⟩
          have hsp := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφ.1
          rw [Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b]
          refine ⟨?_, ?_⟩
          · intro A hA
            rw [Finset.mem_filter, Finset.mem_erase] at hA
            exact hsp.1 (Finset.mem_filter.mpr ⟨hA.1.2, hA.2⟩)
          · have hfeq : (φ.erase a0).filter (fun A => ¬ IsNAtom Q F A) =
                φ.filter (fun A => ¬ IsNAtom Q F A) := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hAφ⟩, hnot⟩; exact ⟨hAφ, hnot⟩
              · rintro ⟨hAφ, hnot⟩; exact ⟨⟨fun h => hnot (h ▸ ha0N), hAφ⟩, hnot⟩
            rw [hfeq]; exact hsp.2
      exact ⟨fun n _ => hcone n, @Module.Free.of_subsingleton ℤ _ _ _ _ (hcone _)⟩
  · -- Non-first block: z0 ≠ 1
    have hB := thm_Btw Q F u δ L hcol hinv hNF ω hω tb htb b z0 hz0 hz01
    by_cases hRA : Rblk Q F u δ L b z0 = Ablk Q F u δ L b
    · have hP2_b := hP2 tb htb b z0 hz0 hRA
      have hshift : ∀ n : ℤ, Nonempty (relHomology (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b) n ≃ₗ[ℤ]
          relHomology (Ublk Q F u δ L b) (Oblk Q F u δ L tb b)
            (n + ((Ablk Q F u δ L b).card : ℤ))) := by
        intro n
        apply relHomology_shift_of_join
        · intro τ hτ
          rw [Finset.mem_sdiff] at hτ
          have hτM := (Finset.mem_filter.mp hτ.1).2
          rw [Finset.disjoint_left]
          intro A hAA hAτ
          exact hτM A hAτ (Finset.mem_filter.mp hAA).2
        · intro φ
          rw [Finset.mem_sdiff, Finset.mem_sdiff]
          constructor
          · rintro ⟨hφU, hφnotO⟩
            have hsp := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφU
            have hB_not : (¬ Rblk Q F u δ L b z0 ⊆ φ) ∨
                φ.filter (fun A => ¬ IsNAtom Q F A) ∈ Mpblk Q F u δ L tb b → False :=
              fun h => hφnotO ((hB.2 φ hφU).mpr h)
            have hRsub : Rblk Q F u δ L b z0 ⊆ φ := by
              by_contra hn; exact hB_not (Or.inl hn)
            have hAsub : Ablk Q F u δ L b ⊆ φ := hRA ▸ hRsub
            have hnotMp : φ.filter (fun A => ¬ IsNAtom Q F A) ∉ Mpblk Q F u δ L tb b :=
              fun hm => hB_not (Or.inr hm)
            have hsdiff_eq : φ \ Ablk Q F u δ L b = φ.filter (fun A => ¬ IsNAtom Q F A) := by
              ext A
              simp only [Finset.mem_sdiff, Finset.mem_filter]
              constructor
              · rintro ⟨hAφ, hnotA⟩
                exact ⟨hAφ, fun hAN => hnotA (hsp.1 (Finset.mem_filter.mpr ⟨hAφ, hAN⟩))⟩
              · rintro ⟨hAφ, hnotN⟩
                exact ⟨hAφ, fun hAA => hnotN (Finset.mem_filter.mp hAA).2⟩
            rw [hsdiff_eq]
            exact ⟨hAsub, hsp.2, hnotMp⟩
          · rintro ⟨hAsub, hsdM, hsdNotMp⟩
            have hsdiff_eq : φ \ Ablk Q F u δ L b = φ.filter (fun A => ¬ IsNAtom Q F A) := by
              ext A
              simp only [Finset.mem_sdiff, Finset.mem_filter]
              have hsdM' := (Finset.mem_filter.mp hsdM).2
              constructor
              · rintro ⟨hAφ, hnotA⟩
                exact ⟨hAφ, hsdM' A (Finset.mem_sdiff.mpr ⟨hAφ, hnotA⟩)⟩
              · rintro ⟨hAφ, hnotN⟩
                exact ⟨hAφ, fun hAA => hnotN (Finset.mem_filter.mp hAA).2⟩
            have hφU : φ ∈ Ublk Q F u δ L b := by
              rw [Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b]
              refine ⟨?_, hsdiff_eq ▸ hsdM⟩
              intro A hA
              have hA_filt := Finset.mem_filter.mp hA
              -- Wait: why is an N-atom of φ in Ablk b?
              -- Because φ \ Ablk b ∈ Mblk b has NO N-atoms!
              by_contra hnotA
              exact (Finset.mem_filter.mp hsdM).2 A (Finset.mem_sdiff.mpr ⟨hA_filt.1, hnotA⟩) hA_filt.2
            refine ⟨hφU, fun hφO => ?_⟩
            rcases (hB.2 φ hφU).mp hφO with hnotR | hMp
            · exact hnotR (hRA.symm ▸ hAsub)
            · exact hsdNotMp (hsdiff_eq ▸ hMp)
      refine ⟨?_, ?_⟩
      · intro n hnd
        let m : ℤ := n - (Ablk Q F u δ L b).card
        have hm_ne : m ≠ dim (piece Q (some F) u δ) - (Ablk Q F u δ L b).card := by
          intro h; apply hnd; omega
        obtain ⟨e⟩ := hshift m
        have heq : m + ((Ablk Q F u δ L b).card : ℤ) = n := by simp [m]
        rw [heq] at e
        have hsub := hP2_b.1 m hm_ne
        haveI := hsub
        exact e.toEquiv.surjective.subsingleton
      · let m : ℤ := dim (piece Q (some F) u δ) - (Ablk Q F u δ L b).card
        obtain ⟨e⟩ := hshift m
        have heq : m + ((Ablk Q F u δ L b).card : ℤ) = dim (piece Q (some F) u δ) := by simp [m]
        rw [heq] at e
        haveI : Module.Free ℤ (relHomology (Mblk Q F u δ L b) (Mpblk Q F u δ L tb b) m) := hP2_b.2
        exact Module.Free.of_equiv e
    · -- Rblk ≠ Ablk: pick a0 ∈ Ablk \ Rblk, cone on Ublk \ Oblk
      have hssub : Rblk Q F u δ L b z0 ⊂ Ablk Q F u δ L b :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hRA⟩
      obtain ⟨a0, ha0A, ha0notR⟩ := Finset.exists_of_ssubset hssub
      have ha0N : IsNAtom Q F a0 := (Finset.mem_filter.mp ha0A).2
      have hcone : ∀ n : ℤ, Subsingleton (relHomology (Ublk Q F u δ L b) (Oblk Q F u δ L tb b) n) := by
        intro n
        apply relHomology_subsingleton_of_cone (Ublk Q F u δ L b \ Oblk Q F u δ L tb b) a0
        · intro φ hφ
          rw [Finset.mem_sdiff] at hφ ⊢
          have hsp := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφ.1
          have hφU' : insert a0 φ ∈ Ublk Q F u δ L b := by
            rw [Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b]
            refine ⟨?_, ?_⟩
            · intro A hA
              rw [Finset.mem_filter, Finset.mem_insert] at hA
              rcases hA.1 with rfl | hAφ
              · exact ha0A
              · exact hsp.1 (Finset.mem_filter.mpr ⟨hAφ, hA.2⟩)
            · have hfeq : (insert a0 φ).filter (fun A => ¬ IsNAtom Q F A) =
                  φ.filter (fun A => ¬ IsNAtom Q F A) := by
                ext A
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hAφ, hnot⟩
                  · exact absurd ha0N hnot
                  · exact ⟨hAφ, hnot⟩
                · rintro ⟨hAφ, hnot⟩
                  exact ⟨Or.inr hAφ, hnot⟩
              rw [hfeq]; exact hsp.2
          refine ⟨hφU', fun hφO => hφ.2 ((hB.2 φ hφ.1).mpr ?_)⟩
          rcases (hB.2 (insert a0 φ) hφU').mp hφO with hnotR | hMp
          · left
            intro hRsub
            apply hnotR
            exact hRsub.trans (Finset.subset_insert a0 φ)
          · right
            have hfeq : (insert a0 φ).filter (fun A => ¬ IsNAtom Q F A) =
                φ.filter (fun A => ¬ IsNAtom Q F A) := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hAφ, hnot⟩
                · exact absurd ha0N hnot
                · exact ⟨hAφ, hnot⟩
              · rintro ⟨hAφ, hnot⟩
                exact ⟨Or.inr hAφ, hnot⟩
            rwa [hfeq] at hMp
        · intro φ hφ
          rw [Finset.mem_sdiff] at hφ ⊢
          have hsp := (Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b φ).mp hφ.1
          have hφU' : φ.erase a0 ∈ Ublk Q F u δ L b := by
            rw [Ublk_iff_split Q F u δ L hcol hinv hNF ω hω b]
            refine ⟨?_, ?_⟩
            · intro A hA
              rw [Finset.mem_filter, Finset.mem_erase] at hA
              exact hsp.1 (Finset.mem_filter.mpr ⟨hA.1.2, hA.2⟩)
            · have hfeq : (φ.erase a0).filter (fun A => ¬ IsNAtom Q F A) =
                  φ.filter (fun A => ¬ IsNAtom Q F A) := by
                ext A
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, hAφ⟩, hnot⟩; exact ⟨hAφ, hnot⟩
                · rintro ⟨hAφ, hnot⟩; exact ⟨⟨fun h => hnot (h ▸ ha0N), hAφ⟩, hnot⟩
              rw [hfeq]; exact hsp.2
          refine ⟨hφU', fun hφO => hφ.2 ((hB.2 φ hφ.1).mpr ?_)⟩
          rcases (hB.2 (φ.erase a0) hφU').mp hφO with hnotR | hMp
          · left
            intro hRsub
            apply hnotR
            intro A hAR
            exact Finset.mem_erase.mpr ⟨fun h => ha0notR (h ▸ hAR), hRsub hAR⟩
          · right
            have hfeq : (φ.erase a0).filter (fun A => ¬ IsNAtom Q F A) =
                φ.filter (fun A => ¬ IsNAtom Q F A) := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hAφ⟩, hnot⟩; exact ⟨hAφ, hnot⟩
              · rintro ⟨hAφ, hnot⟩; exact ⟨⟨fun h => hnot (h ▸ ha0N), hAφ⟩, hnot⟩
            rwa [hfeq] at hMp
      exact ⟨fun n _ => hcone n, @Module.Free.of_subsingleton ℤ _ _ _ _ (hcone _)⟩

end SectionD

section SectionE

open Classical in
theorem exists_blockOrder (Q : CoxFactor) (L : Finset Q.B) :
    ∃ tb : Q.G → ℕ, IsBlockOrder Q L tb := by
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let coset : Q.G → Finset Q.G := fun b =>
    Finset.univ.filter fun b' => b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L
  have hcoset_iff : ∀ b1 b2 : Q.G, coset b1 = coset b2 ↔ b2 * b1⁻¹ ∈ F16.parabolic Q.cs ↑L := by
    intro b1 b2
    constructor
    · intro heq
      have hmem : b2 ∈ coset b2 := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro hmem
      ext x
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have : x * b2⁻¹ = (x * b1⁻¹) * (b2 * b1⁻¹)⁻¹ := by group
        rw [this]
        exact Subgroup.mul_mem _ hx (Subgroup.inv_mem _ hmem)
      · intro hx
        have : x * b1⁻¹ = (x * b2⁻¹) * (b2 * b1⁻¹) := by group
        rw [this]
        exact Subgroup.mul_mem _ hx hmem
  let Csets : Finset (Finset Q.G) := Finset.univ.image coset
  let e : Csets ≃ Fin (Fintype.card Csets) := Fintype.equivFin Csets
  let M : ℕ := Fintype.card Csets + 1
  let tb : Q.G → ℕ := fun b =>
    kap Q L b * M + (e ⟨coset b, Finset.mem_image_of_mem coset (Finset.mem_univ b)⟩).val
  refine ⟨tb, ?_, ?_⟩
  · intro b1 b2
    have hlt1 : (e ⟨coset b1, Finset.mem_image_of_mem coset (Finset.mem_univ b1)⟩).val < M := by
      have := (e ⟨coset b1, Finset.mem_image_of_mem coset (Finset.mem_univ b1)⟩).isLt; omega
    have hlt2 : (e ⟨coset b2, Finset.mem_image_of_mem coset (Finset.mem_univ b2)⟩).val < M := by
      have := (e ⟨coset b2, Finset.mem_image_of_mem coset (Finset.mem_univ b2)⟩).isLt; omega
    constructor
    · intro heq
      dsimp only [tb] at heq
      have hdiv : kap Q L b1 = kap Q L b2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      have hmod : (e ⟨coset b1, Finset.mem_image_of_mem coset (Finset.mem_univ b1)⟩).val =
          (e ⟨coset b2, Finset.mem_image_of_mem coset (Finset.mem_univ b2)⟩).val := by
        rw [hdiv] at heq; omega
      have he_eq : (⟨coset b1, Finset.mem_image_of_mem coset (Finset.mem_univ b1)⟩ : Csets) =
          ⟨coset b2, Finset.mem_image_of_mem coset (Finset.mem_univ b2)⟩ :=
        e.injective (Fin.ext hmod)
      exact (hcoset_iff b1 b2).mp (congrArg Subtype.val he_eq)
    · intro hmem
      have hce := (hcoset_iff b1 b2).mpr hmem
      have hkap_eq : kap Q L b1 = kap Q L b2 := by
        have hset : {n | ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g * b1 * cw Q) = n} =
            {n | ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g * b2 * cw Q) = n} := by
          ext n
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨g, hg, rfl⟩
            refine ⟨g * (b2 * b1⁻¹)⁻¹, Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hmem), ?_⟩
            congr 1; group
          · rintro ⟨g, hg, rfl⟩
            refine ⟨g * (b2 * b1⁻¹), Subgroup.mul_mem _ hg hmem, ?_⟩
            congr 1; group
        simp only [kap, hset]
      simp only [tb, hkap_eq, hce]
  · intro b1 b2 hlt
    have hlt1 : (e ⟨coset b1, Finset.mem_image_of_mem coset (Finset.mem_univ b1)⟩).val < M := by
      have := (e ⟨coset b1, Finset.mem_image_of_mem coset (Finset.mem_univ b1)⟩).isLt; omega
    dsimp only [tb]
    nlinarith

theorem free_of_ses {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Free R A]
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module.Free R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) :
    Module.Free R B := by
  classical
  let ι := Module.Free.ChooseBasisIndex R C
  let bC : Module.Basis ι R C := Module.Free.chooseBasis R C
  choose sec_vec hsec_vec using fun i : ι => hg (bC i)
  let sec : C →ₗ[R] B :=
    { toFun := fun c => (bC.repr c).sum fun i r => r • sec_vec i
      map_add' := fun x y => by
        simp only [map_add]
        exact Finsupp.sum_add_index' (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _)
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, map_smul]
        rw [Finsupp.sum_smul_index' (fun i => zero_smul R (sec_vec i)), Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [smul_eq_mul, mul_smul] }
  have hg_sec : g.comp sec = LinearMap.id := by
    apply bC.ext
    intro i
    simp [sec, hsec_vec i]
  have hg_sec_apply : ∀ c : C, g (sec c) = c := fun c =>
    LinearMap.congr_fun hg_sec c
  have hmem_range : ∀ b : B, b - sec (g b) ∈ LinearMap.range f := by
    intro b
    rw [hex, LinearMap.mem_ker, map_sub, hg_sec_apply, sub_self]
  choose ret hret using fun b : B => hmem_range b
  let e : (A × C) ≃ₗ[R] B :=
    { toFun := fun p => f p.1 + sec p.2
      invFun := fun b => (ret b, g b)
      map_add' := fun p q => by simp [map_add]; abel
      map_smul' := fun r p => by simp [RingHom.id_apply, map_smul, smul_add]
      left_inv := fun ⟨a, c⟩ => by
        apply Prod.ext
        · apply hf
          have h1 : f (ret (f a + sec c)) = (f a + sec c) - sec (g (f a + sec c)) :=
            hret (f a + sec c)
          have hfa : g (f a) = 0 := by
            rw [← LinearMap.mem_ker, ← hex]
            exact LinearMap.mem_range_self f a
          rw [map_add, hfa, zero_add, hg_sec_apply] at h1
          simpa using h1
        · have hfa : g (f a) = 0 := by
            rw [← LinearMap.mem_ker, ← hex]
            exact LinearMap.mem_range_self f a
          simp [map_add, hfa, hg_sec_apply]
      right_inv := fun b => by
        simp only
        rw [hret b]
        abel }
  exact Module.Free.of_equiv e

theorem good_step {V : Type} [LinearOrder V]
    (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (d : ℤ)
    (hstep : StepGood B A d)
    (hAlv : ∀ i : ℤ, i < d → Subsingleton (homology A i))
    (hAfree : Module.Free ℤ (homology A d)) :
    (∀ i : ℤ, i < d → Subsingleton (homology B i)) ∧ Module.Free ℤ (homology B d) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hrel0 : Subsingleton (F6.relHomology B A i) := hstep.1 i (ne_of_lt hi)
    have hsurj : Function.Surjective (F6.inclHom A B i) := by
      intro y
      have hker : F6.relProjHom B A i y = 0 := Subsingleton.elim _ _
      have hy_ker : y ∈ LinearMap.ker (F6.relProjHom B A i) := hker
      rw [← F6.exact_at_total A B hA hB hAB i] at hy_ker
      exact hy_ker
    haveI := hAlv i hi
    constructor
    intro b1 b2
    obtain ⟨a1, rfl⟩ := hsurj b1
    obtain ⟨a2, rfl⟩ := hsurj b2
    rw [Subsingleton.elim a1 a2]
  · have hrel_d1 : Subsingleton (F6.relHomology B A (d + 1)) := hstep.1 (d + 1) (by omega)
    have hA_dm1 : Subsingleton (homology A (d - 1)) := hAlv (d - 1) (by omega)
    have hinj : Function.Injective (F6.inclHom A B d) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have ha_ker : a ∈ LinearMap.ker (F6.inclHom A B d) := ha
      rw [← F6.exact_at_base A B hA hB hAB d] at ha_ker
      obtain ⟨z, rfl⟩ := ha_ker
      have hz0 : z = 0 := @Subsingleton.elim _ hrel_d1 z 0
      rw [hz0, map_zero]
    have hsurj : Function.Surjective (F6.relProjHom B A d) := by
      intro z
      have hker : F6.connHom B A d (d - 1) z = 0 := @Subsingleton.elim _ hA_dm1 _ 0
      have hz_ker : z ∈ LinearMap.ker (F6.connHom B A d (d - 1)) := hker
      rw [← F6.exact_at_rel A B hA hB hAB d] at hz_ker
      exact hz_ker
    have hex := F6.exact_at_total A B hA hB hAB d
    haveI : Module.Free ℤ (F6.relHomology B A d) := hstep.2
    exact free_of_ses (F6.inclHom A B d) (F6.relProjHom B A d) hinj hsurj hex

theorem stepGood_of_sdiff_eq {V : Type*} [LinearOrder V] {U1 O1 U2 O2 : Finset (Finset V)} {d : ℤ}
    (h : U1 \ O1 = U2 \ O2) (hSG : StepGood U2 O2 d) : StepGood U1 O1 d := by
  have hfn : ∀ (D1 D2 : Finset (Finset V)), D1 = D2 →
      (∀ n : ℤ, n ≠ d → Subsingleton (homology D1 n)) ∧ Module.Free ℤ (homology D1 d) →
      (∀ n : ℤ, n ≠ d → Subsingleton (homology D2 n)) ∧ Module.Free ℤ (homology D2 d) := by
    rintro D1 D2 rfl hp; exact hp
  exact hfn (U2 \ O2) (U1 \ O1) h.symm hSG

theorem good_of_stepGood_empty {V : Type*} [LinearOrder V] {U : Finset (Finset V)} {d : ℤ}
    (hSG : StepGood U ∅ d) :
    (∀ i : ℤ, i ≠ d → Subsingleton (homology U i)) ∧ Module.Free ℤ (homology U d) := by
  have hfn : ∀ (D1 D2 : Finset (Finset V)), D1 = D2 →
      (∀ n : ℤ, n ≠ d → Subsingleton (homology D1 n)) ∧ Module.Free ℤ (homology D1 d) →
      (∀ n : ℤ, n ≠ d → Subsingleton (homology D2 n)) ∧ Module.Free ℤ (homology D2 d) := by
    rintro D1 D2 rfl hp; exact hp
  exact hfn (U \ ∅) U Finset.sdiff_empty hSG

open Classical in
theorem thmC_tw_proof (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (hcol : IsColDiag Q δ) (hinv : δ * δ = 1) (hNF : IsNF Q L u δ)
    (hP2 : P2star Q F u δ L) :
    GoodG (piece Q (some F) u δ) := by
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights Q.cs
  obtain ⟨tb, htb⟩ := exists_blockOrder Q L
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let K := piece Q (some F) u δ
  have hK_comp : IsComplex K :=
    F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) (F16.cpf_isComplex Q.cs Q.chi)
  let d : ℤ := dim K
  let b0 : Q.G := cw Q
  have hkap0 : kap Q L b0 = 0 := by
    unfold kap
    apply Nat.eq_zero_of_le_zero
    refine Nat.sInf_le ⟨1, Subgroup.one_mem _, ?_⟩
    have h1 : 1 * b0 * cw Q = 1 := by
      simp only [b0, one_mul, cw, F49.BaseApi.prod_mul_self16]
    rw [h1, Q.cs.length_one]
  have htb0_le : ∀ b : Q.G, tb b0 ≤ tb b := by
    intro b
    by_cases hpos : 0 < kap Q L b
    · exact (htb.2 b0 b (by omega)).le
    · have hkap_b : kap Q L b = 0 := by omega
      let P' := Finset.univ.filter fun g => g ∈ F16.parabolic Q.cs ↑L
      have hne' : (P'.image fun g => g * b * cw Q).Nonempty :=
        ⟨1 * b * cw Q, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Subgroup.one_mem _⟩)⟩
      obtain ⟨z', hz'_mem, hz'_min⟩ := Finset.exists_min_image
        (P'.image fun g => g * b * cw Q) Q.cs.length hne'
      obtain ⟨gz', hgz'_mem, hz'_eq⟩ := Finset.mem_image.mp hz'_mem
      have hlen' : Q.cs.length z' = 0 := by
        rw [← hkap_b]
        unfold kap
        apply le_antisymm
        · refine le_csInf ⟨Q.cs.length (1 * b * cw Q), ⟨1, Subgroup.one_mem _, rfl⟩⟩ ?_
          rintro _ ⟨g, hg, rfl⟩
          exact hz'_min _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
        · exact Nat.sInf_le ⟨gz', (Finset.mem_filter.mp hgz'_mem).2, congrArg Q.cs.length hz'_eq⟩
      have hz'1 : z' = 1 := Q.cs.length_eq_zero_iff.mp hlen'
      have hb_b0 : b * b0⁻¹ ∈ F16.parabolic Q.cs ↑L := by
        have h1 : gz' * b * cw Q = 1 := by rw [hz'_eq, hz'1]
        have h2 : b * b0⁻¹ = gz'⁻¹ := by
          have h3 := congrArg (fun x => x * (cw Q)⁻¹) h1
          simp only [mul_assoc, mul_inv_cancel, mul_one, one_mul] at h3
          have hcw_inv : b0⁻¹ = cw Q := by
            simp only [b0, cw]; rw [inv_eq_iff_mul_eq_one, F49.BaseApi.prod_mul_self16]
          calc b * b0⁻¹ = gz'⁻¹ * (gz' * b * cw Q) := by rw [hcw_inv]; group
            _ = gz'⁻¹ := by rw [h1, mul_one]
        rw [h2]
        exact Subgroup.inv_mem _ (Finset.mem_filter.mp hgz'_mem).2
      exact (htb.1 b0 b).mpr hb_b0 |>.le
  let stage : ℕ → Finset (Finset (AtomOf (CPFVtx Q.B))) := fun t =>
    K.filter fun σ => ∃ b, tb b ≤ t ∧ InBlock Q L b σ
  have hstage_comp : ∀ t, tb b0 ≤ t → IsComplex (stage t) := fun t ht => by
    refine ⟨Finset.mem_filter.mpr ⟨hK_comp.1, b0, ht, 1, Subgroup.one_mem _,
      fun A hA => absurd hA (Finset.notMem_empty A)⟩, fun s hs s' hs' => ?_⟩
    obtain ⟨hsK, b, htb_b, g, hg, hsheet⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hK_comp.2 s hsK s' hs', b, htb_b, g, hg,
      fun A hA => hsheet A (hs' hA)⟩
  have hinv_nat : ∀ n : ℕ,
      (∀ i : ℤ, i < d → Subsingleton (homology (stage (tb b0 + n)) i)) ∧
      Module.Free ℤ (homology (stage (tb b0 + n)) d) := by
    intro n
    induction n with
    | zero =>
      rw [add_zero]
      have hst : stage (tb b0) = Ublk Q F u δ L b0 := by
        ext σ
        simp only [stage, Ublk, Finset.mem_filter]
        constructor
        · rintro ⟨hσK, b, hle, hin⟩
          have heq : tb b = tb b0 := le_antisymm hle (htb0_le b)
          have hbb0 : b * b0⁻¹ ∈ F16.parabolic Q.cs ↑L := (htb.1 b0 b).mp heq.symm
          obtain ⟨g, hg, hsheet⟩ := hin
          refine ⟨hσK, g * (b * b0⁻¹), Subgroup.mul_mem _ hg hbb0, ?_⟩
          have : g * (b * b0⁻¹) * b0 = g * b := by group
          rwa [this]
        · rintro ⟨hσK, hin⟩
          exact ⟨hσK, b0, le_rfl, hin⟩
      have hO : Oblk Q F u δ L tb b0 = ∅ := by
        ext σ
        simp only [Oblk, Kbefore, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro _ _ ⟨b', htb', _⟩
        exact absurd htb' (not_lt.mpr (htb0_le b'))
      have hSG := stepGood_of_block Q F u δ L hcol hinv hNF ω hω hP2 tb htb b0
      rw [hO] at hSG
      have hSG' := good_of_stepGood_empty hSG
      rw [hst]
      exact ⟨fun i hi => hSG'.1 i (ne_of_lt hi), hSG'.2⟩
    | succ n ih =>
      let t := tb b0 + n
      by_cases hex : ∃ b : Q.G, tb b = t + 1
      · obtain ⟨b, htb_b⟩ := hex
        have hsub : stage t ⊆ stage (t + 1) := by
          intro σ hσ
          obtain ⟨hσK, b', hle, hin⟩ := Finset.mem_filter.mp hσ
          exact Finset.mem_filter.mpr ⟨hσK, b', by omega, hin⟩
        have hst_t : stage t = Kbefore Q F u δ L tb b := by
          ext σ
          simp only [stage, K, Kbefore, Finset.mem_filter, htb_b, Nat.lt_succ_iff]
        have hst_succ : stage (t + 1) = stage t ∪ Ublk Q F u δ L b := by
          ext σ
          simp only [stage, Ublk, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hσK, b', hle, hin⟩
            rcases Nat.lt_or_eq_of_le hle with hlt | heq
            · left; exact ⟨hσK, b', Nat.lt_succ_iff.mp hlt, hin⟩
            · right
              have hbb' : b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L := (htb.1 b b').mp (htb_b.trans heq.symm)
              obtain ⟨g, hg, hsheet⟩ := hin
              refine ⟨hσK, g * (b' * b⁻¹), Subgroup.mul_mem _ hg hbb', ?_⟩
              have : g * (b' * b⁻¹) * b = g * b' := by group
              rwa [this]
          · rintro (⟨hσK, b', hle, hin⟩ | ⟨hσK, hin⟩)
            · exact ⟨hσK, b', by omega, hin⟩
            · exact ⟨hσK, b, htb_b.le, hin⟩
        have hsdiff_eq : stage (t + 1) \ stage t = Ublk Q F u δ L b \ Oblk Q F u δ L tb b := by
          rw [hst_succ, hst_t]
          ext σ
          simp only [Finset.mem_sdiff, Finset.mem_union, Oblk, Finset.mem_filter]
          constructor
          · rintro ⟨h | h, hnot⟩
            · exact absurd h hnot
            · exact ⟨h, fun ⟨_, hk⟩ => hnot hk⟩
          · rintro ⟨hU, hnot⟩
            refine ⟨Or.inr hU, fun hK => hnot ⟨hU, hK⟩⟩
        have hSG := stepGood_of_block Q F u δ L hcol hinv hNF ω hω hP2 tb htb b
        have hstep : StepGood (stage (t + 1)) (stage t) d := stepGood_of_sdiff_eq hsdiff_eq hSG
        have hgood := good_step (stage t) (stage (t + 1))
          (hstage_comp t (by omega)) (hstage_comp (t + 1) (by omega)) hsub d hstep ih.1 ih.2
        have hEq : tb b0 + (n + 1) = t + 1 := by omega
        rwa [hEq]
      · have heq : stage (t + 1) = stage t := by
          ext σ
          simp only [stage, Finset.mem_filter]
          constructor
          · rintro ⟨hσK, b', hle, hin⟩
            have hlt : tb b' < t + 1 := lt_of_le_of_ne hle (fun h => hex ⟨b', h⟩)
            exact ⟨hσK, b', Nat.lt_succ_iff.mp hlt, hin⟩
          · rintro ⟨hσK, b', hle, hin⟩
            exact ⟨hσK, b', Nat.le_succ_of_le hle, hin⟩
        change (∀ i : ℤ, i < d → Subsingleton (homology (stage (t + 1)) i)) ∧
          Module.Free ℤ (homology (stage (t + 1)) d)
        rw [heq]
        exact ih
  let N : ℕ := Finset.univ.sup tb
  have hK_eq : stage (tb b0 + N) = K := by
    ext σ
    simp only [stage, Finset.mem_filter, and_iff_left_iff_imp]
    intro hσK
    have hσ_cpf : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
      have := (F16.orbitC_faces (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)
        (F16.cpf_isComplex Q.cs Q.chi)).1
      have hm : σ.biUnion AtomOf.val ∈ K.image (fun A => A.biUnion AtomOf.val) :=
        Finset.mem_image_of_mem _ hσK
      rw [show K = orbitC (cpf Q.cs Q.chi) (pieceT Q (some F) u δ) from rfl, this] at hm
      exact (Finset.mem_filter.mp hm).1
    rw [F16.CpfApi.mem_cpf_iff] at hσ_cpf
    obtain ⟨f, -, u0, hu0⟩ := hσ_cpf
    refine ⟨u0, ?_, 1, Subgroup.one_mem _, ?_⟩
    · have hle : tb u0 ≤ N := Finset.le_sup (Finset.mem_univ u0)
      omega
    · intro A hA x hx
      have hx' : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
      obtain ⟨a, -, hax⟩ := (hu0 x).1 hx'
      have har : x.root = a := by rw [← hax]
      have hpt : x.pt = grp Q u0 (xv Q.chi a) := by rw [← hax]; rfl
      rw [one_mul, har, hpt]
  have hfinal := hinv_nat N
  rw [hK_eq] at hfinal
  exact hfinal

end SectionE

end U18Aux

theorem unitProof_ThmC_Tw : ThmC_Tw := by
  intro Q F u δ L hcol hinv _ hNF _ hP2
  exact U18Aux.thmC_tw_proof Q F u δ L hcol hinv hNF hP2

end HXRF

