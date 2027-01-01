/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part6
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

--     labels lambda_c = c_w x_c) whose atoms satisfy the sheet condition (P_c in E', g M_c in E^-); a vertex `{A}` on the
--     sheet is `({c}, g H_c)` with c the root set of A.

--     give the sheet condition on W; so the sheet's faces form a connected subcomplex of dimension <= 1 (d = 1).
--  3. A connected graph of dimension <= 1 whose vertices are the sheet's vertices: any two are joined by its edges, which
--     are edges of `U_beta` (`ReflTransGen` on 2-faces of `Ublk`).
--  Lean plan: (i) characterise `{A} ∈ Ublk` with `InSheet Q (g*b) {A}` by the root set of A; (ii) prove the convexity

namespace U09pAux

variable (Q : CoxFactor)

abbrev Label := Q.B →₀ ℝ

noncomputable def liftV (w : Q.G) (a : Label Q) : CPFVtx Q.B :=
  ⟨a, grp Q w (xv Q.chi a)⟩

noncomputable def liftAtom (w : Q.G) (s : Finset (Label Q)) : AtomOf (CPFVtx Q.B) :=
  ⟨s.image (liftV Q w)⟩

noncomputable def labels (A : AtomOf (CPFVtx Q.B)) : Finset (Label Q) :=
  A.val.image CPFVtx.root

@[simp] theorem labels_lift (w : Q.G) (s : Finset (Label Q)) :
    labels Q (liftAtom Q w s) = s := by
  classical
  simp [labels, liftAtom, Finset.image_image, liftV, Function.comp_def]

theorem lift_labels (w : Q.G) (A : AtomOf (CPFVtx Q.B)) (h : InSheet Q w {A}) :
    liftAtom Q w (labels Q A) = A := by
  classical
  apply AtomOf.mk.injEq _ _ |>.mpr
  change (A.val.image CPFVtx.root).image (liftV Q w) = A.val
  rw [Finset.image_image]
  refine Eq.trans (Finset.image_congr (g := id) ?_) Finset.image_id
  intro x hx
  obtain ⟨r, p⟩ := x
  exact congrArg (CPFVtx.mk r) (h A (by simp) ⟨r, p⟩ hx).symm

theorem lifts_inSheet (w : Q.G) (s : Finset (Label Q)) :
    InSheet Q w {liftAtom Q w s} := by
  classical
  intro A hA
  obtain rfl := Finset.mem_singleton.mp hA
  rintro v hv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
  rfl

theorem lift_mem_cpf (w : Q.G) (s : Finset (Label Q)) :
    (liftAtom Q w s).val ∈ cpf Q.cs Q.chi ↔ s ∈ gammaC Q.chi := by
  classical
  let _ := Fintype.ofFinite Q.G
  constructor
  · intro hs
    obtain ⟨⟨s', v⟩, hm, he⟩ := Finset.mem_image.mp hs
    have eq : s' = s := by
      have := congrArg (Finset.image CPFVtx.root) he
      simpa [liftAtom, liftV, Finset.image_image, Function.comp_def] using this
    exact eq ▸ (Finset.mem_product.mp hm).1
  · intro hs
    exact Finset.mem_image.mpr ⟨(s, w), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩

theorem mem_orbit_iff {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (S : Finset (AtomOf V)) :
    S ∈ orbitC Y T ↔ (∀ A ∈ S, A.val ∈ atoms Y T) ∧ S.biUnion AtomOf.val ∈ Y := by
  classical
  rw [orbitC, Finset.mem_filter, Finset.mem_powerset]
  have hm (A : AtomOf V) : A ∈ (atoms Y T).map (AtomOf.emb V) ↔ A.val ∈ atoms Y T := by
    obtain ⟨a⟩ := A
    exact Finset.mem_map' (AtomOf.emb V)
  exact and_congr_left fun _ => ⟨fun h A ha => (hm A).mp (h ha),
    fun h A ha => (hm A).mpr (h A ha)⟩

theorem sheet_singleton_iff (F : Refl) (u : Q.G) (L : Finset Q.B) (b g : Q.G)
    (hg : g ∈ parabolic Q.cs ↑L) (A : AtomOf (CPFVtx Q.B)) :
    ({A} ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {A}) ↔
      ∃ s : Finset (Label Q), A = liftAtom Q (g * b) s ∧
        (liftAtom Q (g * b) s).val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
  classical
  constructor
  · rintro ⟨ha, h⟩
    have e := lift_labels Q _ _ h
    refine ⟨labels Q A, e.symm, ?_⟩
    rw [e]
    exact ((mem_orbit_iff _ _ _).mp (Finset.mem_filter.mp ha).1).1 A (by simp)
  · rintro ⟨s, rfl, ha⟩
    have h := lifts_inSheet Q (g * b) s
    refine ⟨Finset.mem_filter.mpr ⟨(mem_orbit_iff _ _ _).mpr ⟨?_, ?_⟩, g, hg, h⟩, h⟩
    · simpa using ha
    · simpa using (atoms_spec _ _ _ ha).1

theorem lift_edge_iff (F : Refl) (u : Q.G) (L : Finset Q.B) (b g : Q.G)
    (hg : g ∈ parabolic Q.cs ↑L) (s t : Finset (Label Q))
    (hs : (liftAtom Q (g * b) s).val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1))
    (ht : (liftAtom Q (g * b) t).val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1)) :
    {liftAtom Q (g * b) s, liftAtom Q (g * b) t} ∈ Ublk Q F u 1 L b ↔
      s ∪ t ∈ gammaC Q.chi := by
  classical
  have heq : ({liftAtom Q (g * b) s, liftAtom Q (g * b) t} :
      Finset _).biUnion AtomOf.val = (liftAtom Q (g * b) (s ∪ t)).val := by
    simp [Finset.biUnion_insert, liftAtom, Finset.image_union]
  constructor
  · intro h
    have hy := ((mem_orbit_iff _ _ _).mp (Finset.mem_filter.mp h).1).2
    exact (lift_mem_cpf Q _ _).mp (heq ▸ hy)
  · intro h
    refine Finset.mem_filter.mpr ⟨(mem_orbit_iff _ _ _).mpr ⟨?_, ?_⟩, g, hg, ?_⟩
    · simp [hs, ht]
    · rw [heq]
      exact (lift_mem_cpf Q _ _).mpr h
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact lifts_inSheet Q _ s _ (by simp)
      · exact lifts_inSheet Q _ t _ hA

noncomputable def reflectLabel (F : Refl) (a : Label Q) : Label Q :=
  match F with
  | .S => Sphi Q.chi a
  | .SR => Sphi Q.chi (Rphi Q.chi a)

theorem pieceT_root (F : Refl) (u : Q.G) (v : CPFVtx Q.B) :
    (pieceT Q (some F) u 1 v).root = reflectLabel Q F v.root := by
  cases F <;> simp [pieceT, FxO, Fx, SRx, Sx, Rx, act, dact, reflectLabel]

def Agrees (F : Refl) (u w : Q.G) (a : Label Q) : Prop :=
  pieceT Q (some F) u 1 (liftV Q w a) = liftV Q w (reflectLabel Q F a)

theorem lift_invariant_iff (F : Refl) (u w : Q.G) (s : Finset (Label Q)) :
    (liftAtom Q w s).val.image (pieceT Q (some F) u 1) = (liftAtom Q w s).val ↔
      s.image (reflectLabel Q F) = s ∧ ∀ a ∈ s, Agrees Q F u w a := by
  classical
  let T := pieceT Q (some F) u 1
  let f := reflectLabel Q F
  let e := liftV Q w
  change (s.image e).image T = s.image e ↔ _
  have rootT (a : Label Q) : (T (e a)).root = f a := pieceT_root Q F u _
  constructor
  · intro h
    constructor
    · have hr := congrArg (Finset.image CPFVtx.root) h
      simpa [Finset.image_image, Function.comp_def, rootT, e, liftV, T, pieceT_root] using hr
    · intro a ha
      have hm : T (e a) ∈ s.image e := h ▸ Finset.mem_image_of_mem T (Finset.mem_image_of_mem e ha)
      obtain ⟨b, _, he⟩ := Finset.mem_image.mp hm
      have hb : b = f a := (congrArg CPFVtx.root he).trans (rootT a)
      exact he.symm.trans (congrArg e hb)
  · rintro ⟨hf, h⟩
    calc
      (s.image e).image T = s.image (e ∘ f) := by
        rw [Finset.image_image]
        exact Finset.image_congr (fun a ha => h a ha)
      _ = s.image e := by rw [← Finset.image_image, hf]

open Classical in
noncomputable def rootAtoms (F : Refl) : Finset (Finset (Label Q)) :=
  (gammaC Q.chi).filter fun s =>
    s.Nonempty ∧ s.image (reflectLabel Q F) = s ∧
      ∀ t ∈ gammaC Q.chi, t ⊆ s → t.Nonempty →
        t.image (reflectLabel Q F) = t → t = s

theorem lift_atoms_iff (F : Refl) (u w : Q.G) (s : Finset (Label Q)) :
    (liftAtom Q w s).val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) ↔
      s ∈ rootAtoms Q F ∧ ∀ a ∈ s, Agrees Q F u w a := by
  classical
  let e := liftV Q w
  have inj : Function.Injective e := fun _ _ h => congrArg CPFVtx.root h
  constructor
  · intro ha
    obtain ⟨hc, hne, hi, hmin⟩ := Finset.mem_filter.mp ha
    obtain ⟨hf, hag⟩ := (lift_invariant_iff Q F u w s).mp hi
    refine ⟨Finset.mem_filter.mpr ⟨(lift_mem_cpf Q w s).mp hc, ?_, hf, ?_⟩, hag⟩
    · exact Finset.image_nonempty.mp hne
    · intro t ht hts htne hti
      have h := hmin (liftAtom Q w t).val ((lift_mem_cpf Q w t).mpr ht)
        (Finset.image_subset_image hts) (htne.image e)
        ((lift_invariant_iff Q F u w t).mpr ⟨hti, fun a ha => hag a (hts ha)⟩)
      exact Finset.image_injective inj h
  · rintro ⟨ht, hag⟩
    obtain ⟨hc, hne, hi, hmin⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨(lift_mem_cpf Q w s).mpr hc, hne.image e,
      (lift_invariant_iff Q F u w s).mpr ⟨hi, hag⟩, ?_⟩
    intro v hv hvs hvne hvi
    obtain ⟨t, hts, he⟩ : ∃ t ⊆ s, t.image e = v := Finset.subset_image_iff.mp hvs
    subst v
    have ht := hmin t ((lift_mem_cpf Q w t).mp hv) hts (Finset.image_nonempty.mp hvne)
      ((lift_invariant_iff Q F u w t).mp hvi).1
    rw [ht]
    rfl

open Classical in
noncomputable def sheetLabels (F : Refl) (u w : Q.G) : Finset (Finset (Label Q)) :=
  (rootAtoms Q F).filter fun s => ∀ a ∈ s, Agrees Q F u w a

theorem mem_sheetLabels (F : Refl) (u w : Q.G) (s : Finset (Label Q)) :
    s ∈ sheetLabels Q F u w ↔
      (liftAtom Q w s).val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) :=
  by classical rw [sheetLabels, Finset.mem_filter, lift_atoms_iff]

section EdgeRealization

variable {ι X : Type*} [TopologicalSpace X]

def edgeUnion (E : Finset (ι × ι)) (cell : ι × ι → Set X) : Set X :=
  ⋃ e ∈ E, cell e

omit [TopologicalSpace X] in
theorem mem_edgeUnion {E : Finset (ι × ι)} {cell : ι × ι → Set X} {x : X} :
    x ∈ edgeUnion E cell ↔ ∃ e ∈ E, x ∈ cell e := by
  simp only [edgeUnion, Set.mem_iUnion, exists_prop]

/-- A finite closed cover indexed by graph edges. Intersecting cells must have a common
endpoint. Preconnectedness then forces all nonempty vertex cells into one component. -/
theorem path_of_realization (E : Finset (ι × ι)) (cell : ι × ι → Set X)
    (closed : ∀ e ∈ E, IsClosed (cell e)) (conn : IsPreconnected (edgeUnion E cell))
    (meet : ∀ e ∈ E, ∀ f ∈ E, (cell e ∩ cell f).Nonempty →
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2)
    (a b : ι) (ha : (a,a) ∈ E) (hb : (b,b) ∈ E)
    (xa : (cell (a,a)).Nonempty) (xb : (cell (b,b)).Nonempty) :
    Relation.ReflTransGen (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E) a b := by
  classical
  let P := Relation.ReflTransGen (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E) a
  change P b
  by_contra hn
  let E₁ := E.filter fun e => P e.1
  let E₂ := E.filter fun e => ¬ P e.1
  have hclosed (D : Finset (ι × ι)) (hd : D ⊆ E) : IsClosed (edgeUnion D cell) :=
    isClosed_biUnion_finset fun e he => closed e (hd he)
  have hc₁ := hclosed E₁ (Finset.filter_subset _ _)
  have hc₂ := hclosed E₂ (Finset.filter_subset _ _)
  have hcov : edgeUnion E cell ⊆ edgeUnion E₁ cell ∪ edgeUnion E₂ cell := by
    intro x hx
    obtain ⟨e, he, hx⟩ := mem_edgeUnion.mp hx
    by_cases h : P e.1
    · exact Or.inl (mem_edgeUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he,h⟩, hx⟩)
    · exact Or.inr (mem_edgeUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he,h⟩, hx⟩)
  obtain ⟨x, hx⟩ := xa
  obtain ⟨y, hy⟩ := xb
  have h₁ : (edgeUnion E cell ∩ edgeUnion E₁ cell).Nonempty :=
    ⟨x, mem_edgeUnion.mpr ⟨_, ha, hx⟩,
      mem_edgeUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩, hx⟩⟩
  have h₂ : (edgeUnion E cell ∩ edgeUnion E₂ cell).Nonempty :=
    ⟨y, mem_edgeUnion.mpr ⟨_, hb, hy⟩,
      mem_edgeUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hb, hn⟩, hy⟩⟩
  obtain ⟨v, _, hv₁, hv₂⟩ := isPreconnected_closed_iff.mp conn _ _ hc₁ hc₂ hcov h₁ h₂
  obtain ⟨e, he, hve⟩ := mem_edgeUnion.mp hv₁
  obtain ⟨f, hf, hvf⟩ := mem_edgeUnion.mp hv₂
  obtain ⟨heE, heP⟩ := Finset.mem_filter.mp he
  obtain ⟨hfE, hfP⟩ := Finset.mem_filter.mp hf
  have heP' : P e.2 := heP.tail (Or.inl heE)
  apply hfP
  rcases meet e heE f hfE ⟨v, hve, hvf⟩ with h | h | h | h
  · exact h ▸ heP
  · exact (h ▸ heP : P f.2).tail (Or.inr hfE)
  · exact h ▸ heP'
  · exact (h ▸ heP' : P f.2).tail (Or.inr hfE)

end EdgeRealization

noncomputable def radius (s : Finset (Label Q)) : ℝ :=
  ∑ j, |(∑ a ∈ s, HXRF.lam Q a) j|

noncomputable def chartScale (s : Finset (Label Q)) : ℝ :=
  if radius Q s = 0 then 1 else radius Q s

theorem chartScale_pos (s : Finset (Label Q)) : 0 < chartScale Q s := by
  unfold chartScale
  split
  · norm_num
  · exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm ‹_›)

/-- Barycentre of the lambda labels, normalized onto the affine section of the orthant.
The sum and the average give the same normalized ray, including for a fixed label. -/
noncomputable def position (s : Finset (Label Q)) : Q.B → ℝ :=
  (chartScale Q s)⁻¹ • (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B) (∑ a ∈ s, HXRF.lam Q a)

open Classical in
noncomputable def sheetEdges (F : Refl) (u w : Q.G) :
    Finset (Finset (Label Q) × Finset (Label Q)) :=
  ((sheetLabels Q F u w) ×ˢ (sheetLabels Q F u w)).filter
    fun e => e.1 ∪ e.2 ∈ gammaC Q.chi

noncomputable def edgeSegment (e : Finset (Label Q) × Finset (Label Q)) : Set (Q.B → ℝ) :=
  segment ℝ (position Q e.1) (position Q e.2)

theorem loop_mem_edges (F : Refl) (u w : Q.G) {s : Finset (Label Q)}
    (hs : s ∈ sheetLabels Q F u w) : (s,s) ∈ sheetEdges Q F u w := by
  classical
  have ha : s ∈ rootAtoms Q F := (Finset.mem_filter.mp hs).1
  have hc := (Finset.mem_filter.mp ha).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,hs⟩, by simpa using hc⟩

theorem lift_of_edge (F : Refl) (u : Q.G) (L : Finset Q.B) (b g : Q.G)
    (hg : g ∈ parabolic Q.cs ↑L) {s t : Finset (Label Q)}
    (he : (s,t) ∈ sheetEdges Q F u (g * b)) :
    {liftAtom Q (g*b) s, liftAtom Q (g*b) t} ∈ Ublk Q F u 1 L b := by
  obtain ⟨hst, hc⟩ := Finset.mem_filter.mp he
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
  exact (lift_edge_iff Q F u L b g hg s t ((mem_sheetLabels Q F u _ s).mp hs)
    ((mem_sheetLabels Q F u _ t).mp ht)).mpr hc

/-- The geometric assertion in the orthant chart. Degenerate segments record individual
vertices. The second clause is the intersection property of the fan subdivision. -/
def SheetSubdivision : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : Refl) (u : Q.G) (L : Finset Q.B)
    (tb : Q.G → ℕ) (b z : Q.G), InScopeV Q F u L tb b z →
    ∀ g ∈ parabolic Q.cs ↑L,
      let E := sheetEdges Q F u (g*b)
      Convex ℝ (edgeUnion E (edgeSegment Q)) ∧
      ∀ e ∈ E, ∀ f ∈ E, (edgeSegment Q e ∩ edgeSegment Q f).Nonempty →
        e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

theorem sheetPath_of_subdivision (h : SheetSubdivision) : SheetPath := by
  classical
  intro Q hQ F u L tb b z hscope g hg A B hA hAs hB hBs
  obtain ⟨s, rfl, hs⟩ := (sheet_singleton_iff Q F u L b g hg A).mp ⟨hA,hAs⟩
  obtain ⟨t, rfl, ht⟩ := (sheet_singleton_iff Q F u L b g hg B).mp ⟨hB,hBs⟩
  obtain ⟨conv, meet⟩ := h Q hQ F u L tb b z hscope g hg
  have cl (e : Finset (Label Q) × Finset (Label Q)) : IsClosed (edgeSegment Q e) := by
    unfold edgeSegment
    rw [segment_eq_image]
    apply IsCompact.isClosed
    apply IsCompact.image isCompact_Icc
    fun_prop
  have p := path_of_realization _ _ (fun e _ => cl e) conv.isPreconnected meet s t
    (loop_mem_edges Q F u _ ((mem_sheetLabels Q F u _ s).mpr hs))
    (loop_mem_edges Q F u _ ((mem_sheetLabels Q F u _ t).mpr ht))
    ⟨_, left_mem_segment ℝ _ _⟩ ⟨_, left_mem_segment ℝ _ _⟩
  clear ht hB hBs
  induction p with
  | refl => exact .refl
  | tail p edge ih =>
    apply ih.tail
    rcases edge with he | he
    · exact lift_of_edge Q F u L b g hg he
    · simpa [Finset.pair_comm] using lift_of_edge Q F u L b g hg he

theorem card_of_sheet_face (F : Refl) (u w : Q.G) (hd : dim (piece Q (some F) u 1) = 1)
    {T : Finset (Finset (Label Q))} (hT : ∀ s ∈ T, s ∈ sheetLabels Q F u w)
    (hc : T.biUnion id ∈ gammaC Q.chi) : T.card ≤ 2 := by
  classical
  have hinj : Function.Injective (liftAtom Q w) := fun s t he => by
    simpa using congrArg (labels Q) he
  have horb : T.image (liftAtom Q w) ∈ piece Q (some F) u 1 := by
    refine (mem_orbit_iff _ _ _).mpr ⟨?_, ?_⟩
    · rintro _ hm
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
      exact (mem_sheetLabels Q F u w s).mp (hT s hs)
    · have he : (T.image (liftAtom Q w)).biUnion AtomOf.val = (liftAtom Q w (T.biUnion id)).val := by
        simp [Finset.image_biUnion, liftAtom, Finset.biUnion_image]
      rw [he]
      exact (lift_mem_cpf Q w _).mpr hc
  have hm := Finset.le_sup (f := Finset.card) horb
  rw [Finset.card_image_of_injective _ hinj] at hm
  unfold dim at hd
  omega

/-- Atoms of the ambient orthant are the reflection orbits consisting entirely of B-labels. -/
def OrthantAtom (F : Refl) (s : Finset (Label Q)) : Prop :=
  s ∈ rootAtoms Q F ∧ ∀ a ∈ s, ∀ k, InJ Q F k → a ≠ -simpleRoot k

theorem simple_ne_neg (i j : Q.B) : simpleRoot i ≠ -simpleRoot j := by
  intro h
  have he := congrArg (fun v : Label Q => v i) h
  by_cases hij : j = i
  · subst j
    norm_num [simpleRoot] at he
  · simp [simpleRoot, hij] at he

theorem reflectLabel_N (F : Refl) (k : Q.B) (hk : InJ Q F k) :
    reflectLabel Q F (-simpleRoot k) = -simpleRoot k := by
  classical
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    have h : ∃ i, Q.chi.colour i = false ∧ -simpleRoot k = -simpleRoot i := ⟨k,hk,rfl⟩
    rw [reflectLabel, Sphi, ite_eq_left h]
  | SR =>
    change Q.chi.colour k = true at hk
    have hn : ¬∃ i, Q.chi.colour i = false ∧ -simpleRoot k = simpleRoot i :=
      fun ⟨i, _, hi⟩ => simple_ne_neg Q i k hi.symm
    have h₁ : ∃ i, Q.chi.colour i = true ∧ -simpleRoot k = -simpleRoot i := ⟨k,hk,rfl⟩
    have h₂ : ∃ i, Q.chi.colour i = true ∧ (simpleRoot k = simpleRoot i ∨ simpleRoot k = -simpleRoot i) :=
      ⟨k,hk,Or.inl rfl⟩
    have hn' : ¬∃ i, Q.chi.colour i = false ∧ simpleRoot k = -simpleRoot i :=
      fun ⟨i, _, hi⟩ => simple_ne_neg Q k i hi
    have hr : Rphi Q.chi (-simpleRoot k) = simpleRoot k := by
      rw [Rphi, ite_eq_right hn, ite_eq_left h₁, neg_neg]
    rw [reflectLabel, hr, Sphi, ite_eq_right hn', ite_eq_left h₂]

/-- A root orbit on a core sheet cannot contain any N-label: that label is fixed, so
minimality would give a singleton N-atom of the block. -/
theorem orthant_of_sheet {F : Refl} {u : Q.G} {L : Finset Q.B} {b z g : Q.G}
    (core : IsCoreBlock Q F u 1 L b z) (hg : g ∈ parabolic Q.cs ↑L)
    {s : Finset (Label Q)} (hs : s ∈ sheetLabels Q F u (g*b)) : OrthantAtom Q F s := by
  classical
  have hat : s ∈ rootAtoms Q F := (Finset.mem_filter.mp hs).1
  refine ⟨hat, ?_⟩
  intro a ha k hk he
  subst a
  obtain ⟨hc, _, _, hmin⟩ := Finset.mem_filter.mp hat
  have hsub : {-simpleRoot k} ⊆ s := Finset.singleton_subset_iff.mpr ha
  have heq := hmin {-simpleRoot k} ((gammaC_isComplex Q.cs Q.chi).2 s hc _ hsub) hsub
    (Finset.singleton_nonempty _) (by simp [reflectLabel_N Q F k hk])
  subst s
  let A := liftAtom Q (g*b) {-simpleRoot k}
  have hmem : {A} ∈ Ublk Q F u 1 L b :=
    ((sheet_singleton_iff Q F u L b g hg A).mpr
      ⟨_, rfl, (mem_sheetLabels Q F u _ _).mp hs⟩).1
  have hNA : IsNAtom Q F A := by
    constructor
    · exact (Finset.singleton_nonempty _).image _
    · intro x hx
      have hxe : x = liftV Q (g*b) (-simpleRoot k) := by
        simpa [A,liftAtom] using hx
      exact ⟨k, hk, hxe ▸ rfl⟩
  have hA : A ∈ Ablk Q F u 1 L b := Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨{A}, hmem, Finset.mem_singleton_self _⟩, hNA⟩
  rw [core.1] at hA
  exact Finset.notMem_empty _ hA

/-- Sum of the absolute-root supports after normalization of the orbit sum. -/
noncomputable def height (R s : Finset (Label Q)) : ℝ :=
  (∑ a ∈ s, ∑ r ∈ R, |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r|) /
    chartScale Q s

theorem height_nonneg (R s : Finset (Label Q)) : 0 ≤ height Q R s := by
  unfold height
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact (chartScale_pos Q s).le

theorem height_zero (R s : Finset (Label Q)) :
    height Q R s = 0 ↔ ∀ a ∈ s, ∀ r ∈ R, F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r = 0 := by
  classical
  have hd := (chartScale_pos Q s).ne'
  simp only [height, div_eq_zero_iff, hd, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
    (fun r (_ : r ∈ R) => abs_nonneg (F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r)))]
  apply forall_congr' fun a => forall_congr' fun _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ => abs_nonneg
    (F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r))]
  simp

/-- The epigraph over the ambient orthant triangulation. Positive barycentric coordinates
select the carrier face. The last coordinate can range upwards from its interpolated height. -/
def upperOrthant (F : Refl) (R : Finset (Label Q)) : Set ((Q.B → ℝ) × ℝ) :=
  {p | ∃ (T : Finset (Finset (Label Q))) (c : Finset (Label Q) → ℝ),
    T.biUnion id ∈ gammaC Q.chi ∧ (∀ s ∈ T, OrthantAtom Q F s ∧ 0 < c s) ∧
    ∑ s ∈ T, c s = 1 ∧ p.1 = ∑ s ∈ T, c s • position Q s ∧
    ∑ s ∈ T, c s * height Q R s ≤ p.2}

/-- The Coxeter geometry needed before taking the zero slice: a root-flat test for
admissibility, the convex epigraph of the root heights, and the fan intersection property. -/
def RootFlatGeometry : Prop :=
  ∀ (Q : CoxFactor), CONV Q → ∀ (F : Refl) (u : Q.G) (L : Finset Q.B)
    (tb : Q.G → ℕ) (b z : Q.G), InScopeV Q F u L tb b z →
    ∀ g ∈ parabolic Q.cs ↑L, ∃ R : Finset (Label Q),
      (∀ r ∈ R, r ∈ roots Q.cs) ∧
      (∀ s, s ∈ sheetLabels Q F u (g*b) ↔ OrthantAtom Q F s ∧ height Q R s = 0) ∧
      Convex ℝ (upperOrthant Q F R) ∧
      ∀ e ∈ sheetEdges Q F u (g*b), ∀ f ∈ sheetEdges Q F u (g*b),
        (edgeSegment Q e ∩ edgeSegment Q f).Nonempty →
          e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

theorem subdivision_of_rootFlat (h : RootFlatGeometry) : SheetSubdivision := by
  classical
  intro Q hQ F u L tb b z hscope g hg
  obtain ⟨R, _, hflat, hc, hmeet⟩ := h Q hQ F u L tb b z hscope g hg
  refine ⟨?_, hmeet⟩
  let S := {x : Q.B → ℝ | (x, (0 : ℝ)) ∈ upperOrthant Q F R}
  have hcv : Convex ℝ S :=
    hc.linear_preimage ((LinearMap.id : (Q.B → ℝ) →ₗ[ℝ] (Q.B → ℝ)).prod 0)
  suffices he : edgeUnion (sheetEdges Q F u (g*b)) (edgeSegment Q) = S by
    rw [he]
    exact hcv
  have hv {s} (hs : s ∈ sheetLabels Q F u (g*b)) : position Q s ∈ S := by
    obtain ⟨ho, hz⟩ := (hflat s).mp hs
    refine ⟨{s}, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (Finset.mem_filter.mp ho.1).1
    · simpa using ho
    · simp
    · simp
    · simp [hz]
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hx⟩ := mem_edgeUnion.mp hx
    obtain ⟨he', _⟩ := Finset.mem_filter.mp he
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp he'
    exact (convex_iff_segment_subset.mp hcv (hv hs) (hv ht)) hx
  · rintro ⟨T, c, hcompat, hT, hsum, hx, hzero⟩
    have hn s (hs : s ∈ T) := mul_nonneg (hT s hs).2.le (height_nonneg Q R s)
    have heq := le_antisymm hzero (Finset.sum_nonneg hn)
    have had (s) (hs : s ∈ T) : s ∈ sheetLabels Q F u (g*b) := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hn).mp heq s hs
      exact (hflat s).mpr ⟨(hT s hs).1, (mul_eq_zero.mp this).resolve_left (hT s hs).2.ne'⟩
    have hcard := card_of_sheet_face Q F u (g*b) hscope.2.2.1 had hcompat
    have hne : T ≠ ∅ := by rintro rfl; simp at hsum
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    rcases (by omega : T.card = 1 ∨ T.card = 2) with h₁ | h₂
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h₁
      have hc₁ : c s = 1 := by simpa using hsum
      have hx' : x = position Q s := by simpa [hc₁] using hx
      exact mem_edgeUnion.mpr ⟨(s,s), loop_mem_edges Q F u _ (had s (by simp)),
        hx' ▸ left_mem_segment ℝ _ _⟩
    · obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp h₂
      have he : (s,t) ∈ sheetEdges Q F u (g*b) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨had s (by simp), had t (by simp)⟩, ?_⟩
        simpa [Finset.biUnion_insert] using hcompat
      refine mem_edgeUnion.mpr ⟨(s,t), he, c s, c t, (hT s (by simp)).2.le,
        (hT t (by simp)).2.le, ?_, ?_⟩
      · simpa [Finset.sum_pair hst] using hsum
      · simpa [Finset.sum_pair hst] using hx.symm

noncomputable def rayCost (R : Finset (Label Q)) (a : Label Q) : ℝ :=
  ∑ r ∈ R, |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r|

/-- A gallery crossing oriented towards the destination ray. The outgoing ray has a
nonnegative coefficient in the expression for the destination modulo the common wall. -/
def Crossing (v : Label Q) (C D : Finset (Label Q)) : Prop :=
  ∃ W a b, C = insert a W ∧ D = insert b W ∧ a ∉ W ∧ b ∉ W ∧ a ≠ b ∧
    IsCluster Q C ∧ IsCluster Q D ∧
    ∃ (m n k : ℝ) (c d : Label Q → ℝ), 0 < m ∧ 0 < n ∧ 0 ≤ k ∧
      m • HXRF.lam Q a + n • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w ∧
      HXRF.lam Q v = k • HXRF.lam Q b + ∑ w ∈ W, d w • HXRF.lam Q w

def DirectedGalleries : Prop :=
  ∀ C, IsCluster Q C → ∀ v ∈ aPos Q.cs,
    ∃ D, IsCluster Q D ∧ v ∈ D ∧ Relation.ReflTransGen (Crossing Q v) C D

def ClusterInterpolation : Prop :=
  ∀ C, IsCluster Q C → ∀ f : Label Q → ℝ,
    ∃ l : Label Q →ₗ[ℝ] ℝ, ∀ a ∈ C, l (HXRF.lam Q a) = f a

theorem cost_wall (hc : CONV Q) {R : Finset (Label Q)} (hR : ∀ r ∈ R, r ∈ roots Q.cs)
    {W : Finset (Label Q)} {a b : Label Q} (ha : a ∉ W) (hb : b ∉ W) (hab : a ≠ b)
    (hC : IsCluster Q (insert a W)) (hD : IsCluster Q (insert b W))
    {m n : ℝ} {c : Label Q → ℝ} (hm : 0 < m) (hn : 0 < n)
    (eqn : m • HXRF.lam Q a + n • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ∑ w ∈ W, c w * rayCost Q R w ≤ m * rayCost Q R a + n * rayCost Q R b := by
  unfold rayCost
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.sum_comm]
  exact Finset.sum_le_sum fun r hr => hc r (hR r hr) W a b ha hb hab hC hD m n c hm hn eqn

theorem crossing_mono (hc : CONV Q) {R : Finset (Label Q)} (hR : ∀ r ∈ R, r ∈ roots Q.cs)
    (l : Finset (Label Q) → Label Q →ₗ[ℝ] ℝ)
    (hl : ∀ C, IsCluster Q C → ∀ a ∈ C, l C (HXRF.lam Q a) = rayCost Q R a)
    {v C D} (crosses : Crossing Q v C D) :
    l C (HXRF.lam Q v) ≤ l D (HXRF.lam Q v) := by
  obtain ⟨W, a, b, rfl, rfl, ha, hb, hab, hC, hD, m, n, k, c, d, hm, hn, hk, rel, hv⟩ := crosses
  have evalWall (j : Label Q) (hj : IsCluster Q (insert j W)) (p : Label Q → ℝ) :
      l (insert j W) (∑ w ∈ W, p w • HXRF.lam Q w) = ∑ w ∈ W, p w * rayCost Q R w := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [map_smul, hl _ hj w (Finset.mem_insert_of_mem hw)]
    rfl
  have hrel := congrArg (l (insert a W)) rel
  rw [map_add, map_smul, map_smul, hl _ hC a (Finset.mem_insert_self ..), evalWall a hC] at hrel
  have hwall := cost_wall Q hc hR ha hb hab hC hD hm hn rel
  have hbound : l (insert a W) (HXRF.lam Q b) ≤ rayCost Q R b := by
    exact (mul_le_mul_iff_right₀ hn).mp (le_of_add_le_add_left (hrel.trans_le hwall))
  rw [hv, map_add, map_add, map_smul, map_smul, evalWall a hC, evalWall b hD,
    hl _ hD b (Finset.mem_insert_self ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left hbound hk) le_rfl

/-- Straight galleries extend a cluster's linear interpolant to a supporting linear form. -/
theorem supporting_forms (hc : CONV Q) {R : Finset (Label Q)} (hR : ∀ r ∈ R, r ∈ roots Q.cs)
    (charts : ClusterInterpolation Q) (galleries : DirectedGalleries Q) :
    ∀ C, IsCluster Q C → ∃ l : Label Q →ₗ[ℝ] ℝ,
      (∀ a ∈ C, l (HXRF.lam Q a) = rayCost Q R a) ∧
      (∀ a ∈ aPos Q.cs, l (HXRF.lam Q a) ≤ rayCost Q R a) := by
  classical
  let ls (C : Finset (Label Q)) : Label Q →ₗ[ℝ] ℝ :=
    if h : IsCluster Q C then Classical.choose (charts C h (rayCost Q R)) else 0
  have hv C (h : IsCluster Q C) : ∀ a ∈ C, ls C (HXRF.lam Q a) = rayCost Q R a := by
    simpa only [ls, dite_eq_left h] using Classical.choose_spec (charts C h (rayCost Q R))
  intro C hC
  refine ⟨ls C, hv C hC, ?_⟩
  intro a ha
  obtain ⟨D, hD, had, hp⟩ := galleries C hC a ha
  rw [← hv D hD a had]
  clear hD had
  induction hp with
  | refl => rfl
  | tail _ hx ih => exact le_trans ih (crossing_mono Q hc hR ls hv hx)

theorem extend_to_cluster {s : Finset (Label Q)} (hs : s ∈ gammaC Q.chi) :
    ∃ C, IsCluster Q C ∧ s ⊆ C := by
  classical
  let candidates := (gammaC Q.chi).filter (s ⊆ ·)
  obtain ⟨C, hC, hm⟩ := candidates.exists_max_image Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.refl _⟩⟩
  obtain ⟨hc, hsc⟩ := Finset.mem_filter.mp hC
  refine ⟨C, ⟨hc, ?_⟩, hsc⟩
  intro D hD hCD
  exact Finset.eq_of_subset_of_card_le hCD (hm D (Finset.mem_filter.mpr ⟨hD,hsc.trans hCD⟩))

def chartHull (F : Refl) : Set (Q.B → ℝ) :=
  convexHull ℝ {x | ∃ s, OrthantAtom Q F s ∧ position Q s = x}

/-- The normalized orbit simplices cover their convex hull. Positive coefficients specify
a face in whose relative interior the point lies. -/
def OrthantCoverage (F : Refl) : Prop :=
  ∀ x ∈ chartHull Q F, ∃ (T : Finset (Finset (Label Q))) (c : Finset (Label Q) → ℝ),
    T.biUnion id ∈ gammaC Q.chi ∧ (∀ s ∈ T, OrthantAtom Q F s ∧ 0 < c s) ∧
    ∑ s ∈ T, c s = 1 ∧ x = ∑ s ∈ T, c s • position Q s

noncomputable def coordForm (l : Label Q →ₗ[ℝ] ℝ) : (Q.B → ℝ) →ₗ[ℝ] ℝ :=
  l.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap

theorem coordForm_position (l : Label Q →ₗ[ℝ] ℝ) (s : Finset (Label Q)) :
    coordForm Q l (position Q s) = (∑ a ∈ s, l (HXRF.lam Q a)) / chartScale Q s := by
  simp [coordForm, position, map_sum, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem pos_in_hull {F s} (hs : OrthantAtom Q F s) : position Q s ∈ chartHull Q F :=
  subset_convexHull ℝ _ ⟨s, hs, rfl⟩

theorem fst_in_hull {F R p} (hp : p ∈ upperOrthant Q F R) : p.1 ∈ chartHull Q F := by
  obtain ⟨T, c, _, hT, hsum, hx, _⟩ := hp
  rw [hx]
  exact (convex_convexHull ℝ _).sum_mem (fun s hs => (hT s hs).2.le) hsum
    fun s hs => pos_in_hull Q (hT s hs).1

theorem upper_support {F R p} (hp : p ∈ upperOrthant Q F R)
    (l : Label Q →ₗ[ℝ] ℝ) (hsupp : ∀ a ∈ aPos Q.cs, l (HXRF.lam Q a) ≤ rayCost Q R a) :
    coordForm Q l p.1 ≤ p.2 := by
  classical
  obtain ⟨T, c, _, hT, hsum, hx, hheight⟩ := hp
  rw [hx, map_sum]
  apply le_trans _ hheight
  apply Finset.sum_le_sum
  intro s hs
  rw [map_smul, coordForm_position, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (hT s hs).2.le
  apply div_le_div_of_nonneg_right _ (chartScale_pos Q s).le
  have hroot : s ∈ rootAtoms Q F := (hT s hs).1.1
  have hgamma : s ∈ gammaC Q.chi := (Finset.mem_filter.mp hroot).1
  apply Finset.sum_le_sum
  intro a ha
  apply hsupp
  have hc := (gammaC_isComplex Q.cs Q.chi).2 s hgamma {a} (Finset.singleton_subset_iff.mpr ha)
  have hv := (lift_mem_cpf Q 1 {a}).mpr hc
  exact ((singleton_mem_cpf Q.cs Q.chi (liftV Q 1 a)).mp (by simpa [liftAtom] using hv)).1

theorem upper_convex (hQ : CONV Q) (F : Refl) {R : Finset (Label Q)} (hR : ∀ r ∈ R, r ∈ roots Q.cs)
    (charts : ClusterInterpolation Q) (galleries : DirectedGalleries Q) (cover : OrthantCoverage Q F) :
    Convex ℝ (upperOrthant Q F R) := by
  intro p hp q hq m n hm hn hmn
  have hxy : m • p.1 + n • q.1 ∈ chartHull Q F :=
    (convex_convexHull ℝ _) (fst_in_hull Q hp) (fst_in_hull Q hq) hm hn hmn
  obtain ⟨T, c, hcomp, hT, hsum, hx⟩ := cover _ hxy
  obtain ⟨C, hC, hTC⟩ := extend_to_cluster Q hcomp
  obtain ⟨l, hl, hsupp⟩ := supporting_forms Q hQ hR charts galleries C hC
  refine ⟨T, c, hcomp, hT, hsum, hx, ?_⟩
  have hs (s) (hs : s ∈ T) : coordForm Q l (position Q s) = height Q R s := by
    rw [coordForm_position]
    congr 1
    exact Finset.sum_congr rfl fun a ha => hl a (hTC (Finset.mem_biUnion.mpr ⟨s, hs, ha⟩))
  have evalxy := congrArg (coordForm Q l) hx
  rw [map_add, map_smul, map_smul, map_sum] at evalxy
  calc
    ∑ s ∈ T, c s * height Q R s = ∑ s ∈ T, coordForm Q l (c s • position Q s) := by
      apply Finset.sum_congr rfl
      intro s ht
      rw [map_smul, hs s ht]; rfl
    _ = _ := evalxy.symm
    _ ≤ (m • p + n • q).2 := add_le_add
      (mul_le_mul_of_nonneg_left (upper_support Q hp l hsupp) hm)
      (mul_le_mul_of_nonneg_left (upper_support Q hq l hsupp) hn)

/-- A linear inverse to the lambda label map, from the defining equation for xv. -/
noncomputable def fromLambda : Label Q →ₗ[ℝ] Label Q :=
  (LinearMap.id - grp Q (Q.chi.prod true * Q.chi.prod false)).comp (grp Q (cw Q)⁻¹)

theorem fromLambda_lam (a : Label Q) : fromLambda Q (HXRF.lam Q a) = a := by
  change grp Q (cw Q)⁻¹ (grp Q (cw Q) (xv Q.chi a)) -
    grp Q (Q.chi.prod true * Q.chi.prod false) (grp Q (cw Q)⁻¹ (grp Q (cw Q) (xv Q.chi a))) = a
  simp only [grp, Representation.inv_self_apply]
  exact (F16.one_sub_cox_bijective Q.cs Q.chi).2 a

def ClusterBases : Prop :=
  ∀ C, IsCluster Q C → ∃ b : Module.Basis (↑C) ℝ (Label Q), ∀ i : ↑C, b i = i.val

theorem interpolation_of_bases (h : ClusterBases Q) : ClusterInterpolation Q := by
  intro C hC f
  obtain ⟨b, hb⟩ := h C hC
  let l := b.constr ℝ (fun i => f i.val)
  refine ⟨l.comp (fromLambda Q), ?_⟩
  intro a ha
  rw [LinearMap.comp_apply, fromLambda_lam]
  calc
    l a = l (b ⟨a,ha⟩) := congrArg l (hb ⟨a,ha⟩).symm
    _ = f a := b.constr_basis ℝ _ _

/-- Fan geometry prior to the wall inequalities. A crossing records which side of the wall
contains the destination. All clauses concern the unweighted fan or identification of its
root-flat subcomplex; none assumes a path or convexity of the selected sheet. -/
def SheetFanModel : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G),
    InScopeV Q F u L tb b z → ∀ g ∈ parabolic Q.cs ↑L,
    ClusterBases Q ∧ DirectedGalleries Q ∧ OrthantCoverage Q F ∧
    (∃ R : Finset (Label Q), (∀ r ∈ R, r ∈ roots Q.cs) ∧
      ∀ s, OrthantAtom Q F s → ((∀ a ∈ s, Agrees Q F u (g*b) a) ↔
        ∀ a ∈ s, ∀ r ∈ R, F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r = 0)) ∧
    ∀ e ∈ sheetEdges Q F u (g*b), ∀ f ∈ sheetEdges Q F u (g*b),
      (edgeSegment Q e ∩ edgeSegment Q f).Nonempty →
        e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

theorem sheetPath_of_fanModel (model : SheetFanModel) : SheetPath := by
  apply sheetPath_of_subdivision
  apply subdivision_of_rootFlat
  intro Q hQ F u L tb b z hscope g hg
  obtain ⟨charts, galleries, cover, ⟨R, hR, hflat⟩, hmeet⟩ := model Q F u L tb b z hscope g hg
  refine ⟨R, hR, ?_, upper_convex Q hQ F hR (interpolation_of_bases Q charts) galleries cover, hmeet⟩
  classical
  intro s
  rw [height_zero]
  constructor
  · intro hs
    have ho := orthant_of_sheet Q hscope.2.2.2.2.2.1 hg hs
    exact ⟨ho, (hflat _ ho).mp (Finset.mem_filter.mp hs).2⟩
  · rintro ⟨ho, hz⟩
    exact Finset.mem_filter.mpr ⟨ho.1, (hflat _ ho).mpr hz⟩

-- Fixed-space description of a sheet.

theorem grp_one (v : Label Q) : grp Q 1 v = v := by
  simp [grp]

theorem grp_mul (x y : Q.G) (v : Label Q) : grp Q (x*y) v = grp Q x (grp Q y v) := by
  simp [grp, Module.End.mul_apply]

theorem grp_inj (w : Q.G) : Function.Injective (grp Q w) := by
  intro a b h
  have := congrArg (grp Q w⁻¹) h
  simpa [grp, Representation.inv_self_apply] using this

theorem col_prod_sq (b : Bool) : (Q.chi.prod b)^2 = 1 := by
  classical
  have aux (s : Finset Q.B) (h : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      (s.noncommProd Q.cs.simple h)^2 = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      rw [Commute.mul_pow, Q.cs.simple_sq, ih, one_mul]
      apply Finset.noncommProd_commute
      exact fun j hj => h (by simp) (by simp [hj]) (fun hij => hi (hij ▸ hj))
  exact aux _ _

theorem prod_twice (b : Bool) (x : Label Q) :
    grp Q (Q.chi.prod b) (grp Q (Q.chi.prod b) x) = x := by
  rw [← grp_mul, ← pow_two, col_prod_sq, grp_one]

theorem simple_action (i : Q.B) (x : Label Q) :
    grp Q (Q.cs.simple i) x = x - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x) • simpleRoot i := by
  simp [grp, F16.CoxeterSystem.geometricRepresentation, F16.CoxeterMatrix.geometricReflection,
    simpleRoot, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]

theorem simple_act_self (i : Q.B) : grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [simple_action]
  have hh : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 := by
    simp [simpleRoot, F16.CoxeterMatrix.geometricForm]
  rw [hh, mul_one, two_smul]
  abel

theorem commuting_simple_fixes (i j : Q.B) (hij : i ≠ j)
    (hcomm : Commute (Q.cs.simple i) (Q.cs.simple j)) :
    grp Q (Q.cs.simple j) (simpleRoot i) = simpleRoot i := by
  let v := grp Q (Q.cs.simple j) (simpleRoot i)
  have hv : grp Q (Q.cs.simple i) v = -v := by
    change grp Q (Q.cs.simple i) (grp Q (Q.cs.simple j) _) = -_
    rw [← grp_mul, hcomm.eq, grp_mul, simple_act_self, map_neg]
  have hcoord : v i = 1 := by
    dsimp [v]
    rw [simple_action]
    simp [simpleRoot, hij]
  rw [simple_action] at hv
  ext k
  change v k = simpleRoot i k
  by_cases hk : k = i
  · subst k
    simpa [simpleRoot] using hcoord
  · have hk' := congrArg (fun x : Label Q => x k) hv
    simp [simpleRoot, hk] at hk' ⊢
    linarith

theorem col_prod_negates (b : Bool) (i : Q.B) (hc : Q.chi.colour i = b) :
    grp Q (Q.chi.prod b) (simpleRoot i) = -simpleRoot i := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = b)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have step (p : (↑(s.erase i) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      grp Q ((s.erase i).noncommProd Q.cs.simple p) (simpleRoot i) = simpleRoot i := by
    apply Finset.noncommProd_induction (p := fun v => grp Q v (simpleRoot i) = simpleRoot i)
    · intro x y hx hy
      rw [grp_mul, hy, hx]
    · exact grp_one Q _
    · intro j hj
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
      apply commuting_simple_fixes Q i j (Ne.symm hji)
      exact Q.chi.comm i j (hc.trans (Finset.mem_filter.mp hjs).2.symm)
  unfold F16.Bicolouring.prod
  generalize_proofs hp
  change grp Q (s.noncommProd Q.cs.simple hp) _ = _
  have finish (t : Finset Q.B) (ht : t = insert i (s.erase i))
      (p : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      grp Q (t.noncommProd Q.cs.simple p) (simpleRoot i) = -simpleRoot i := by
    subst t
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase _ _), grp_mul, step,
      simple_act_self]
  exact finish s (Finset.insert_erase hi).symm hp

theorem xv_black (a : Label Q) :
    xv Q.chi (grp Q (Q.chi.prod true) a) = -grp Q (cw Q) (xv Q.chi a) := by
  obtain ⟨bij, eqn⟩ := F16.one_sub_cox_bijective Q.cs Q.chi
  change ∀ t, xv Q.chi t - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi t) = t at eqn
  apply bij.1
  change xv Q.chi _ - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi _) =
    -grp Q (cw Q) (xv Q.chi a) - grp Q (Q.chi.prod true * Q.chi.prod false) (-grp Q (cw Q) (xv Q.chi a))
  rw [eqn, map_neg, grp_mul]
  change grp Q (Q.chi.prod true) a = -grp Q (Q.chi.prod false) (xv Q.chi a) -
    -grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (grp Q (Q.chi.prod false) (xv Q.chi a)))
  rw [prod_twice]
  have he := congrArg (grp Q (Q.chi.prod true)) (eqn a)
  change grp Q (Q.chi.prod true) (xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) = _ at he
  rw [map_sub, grp_mul, prod_twice] at he
  rw [← he]
  abel

theorem Sphi_black {a : Label Q} (h : ∀ k, InJ Q .S k → a ≠ -simpleRoot k) :
    Sphi Q.chi a = grp Q (Q.chi.prod true) a := by
  classical
  have hn : ¬∃ k, Q.chi.colour k = false ∧ a = -simpleRoot k :=
    fun ⟨k, hk, ea⟩ => h k hk ea
  rw [Sphi, ite_eq_right hn]
  split
  · obtain ⟨i, hi, ha | ha⟩ := ‹∃ _, _›
    · subst a
      exact (col_prod_negates Q true i hi).symm
    · subst a
      rw [map_neg, col_prod_negates Q true i hi]
  · rfl

theorem S_lift_factor {a : Label Q} (h : ∀ k, InJ Q .S k → a ≠ -simpleRoot k) :
    F16.lam Q.chi a = cw Q := by
  classical
  have hn : a ∉ lev Q.chi 0 := by
    simpa [lev] using (show ¬∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i from
      fun ⟨k, hk, ea⟩ => h k hk ea)
  simp [F16.lam, lvlFactor, hn, cw]

theorem Sx_lift_point (w : Q.G) (a : Label Q) (h : ∀ k, InJ Q .S k → a ≠ -simpleRoot k) :
    (Sx Q.chi (liftV Q w a)).pt = -grp Q w (xv Q.chi a) := by
  let q := chooseU Q.chi a (grp Q w (xv Q.chi a))
  have hq : grp Q q (xv Q.chi a) = grp Q w (xv Q.chi a) := by
    apply Classical.epsilon_spec (p := fun y : Q.G => grp Q y (xv Q.chi a) = grp Q w (xv Q.chi a))
    exact ⟨w, rfl⟩
  change grp Q (q * F16.lam Q.chi a) (xv Q.chi (Sphi Q.chi a)) = _
  rw [S_lift_factor Q h, Sphi_black Q h, xv_black, grp_mul, map_neg, map_neg]
  change -grp Q q (grp Q (Q.chi.prod false) (grp Q (Q.chi.prod false) (xv Q.chi a))) = _
  rw [prod_twice, hq]

theorem agrees_S_fixed (u w : Q.G) (a : Label Q) (h : ∀ k, InJ Q .S k → a ≠ -simpleRoot k) :
    Agrees Q .S u w a ↔ grp Q (w⁻¹ * u * w * (cw Q)⁻¹) (HXRF.lam Q a) = HXRF.lam Q a := by
  have he : act Q.cs u (dact (1 : Equiv.Perm Q.B) (liftV Q w a)) = liftV Q (u*w) a := by
    simp [dact, act, liftV, grp]
  have hf : xv Q.chi (Sphi Q.chi a) = -grp Q (cw Q) (xv Q.chi a) := by
    rw [Sphi_black Q h, xv_black]
  change Sx Q.chi (act Q.cs u (dact 1 (liftV Q w a))) = liftV Q w (Sphi Q.chi a) ↔ _
  rw [he]
  have hpts : Sx Q.chi (liftV Q (u*w) a) = liftV Q w (Sphi Q.chi a) ↔
      (Sx Q.chi (liftV Q (u*w) a)).pt = grp Q w (xv Q.chi (Sphi Q.chi a)) := by
    constructor
    · exact congrArg CPFVtx.pt
    · intro hp
      exact CPFVtx.mk.injEq _ _ _ _ |>.mpr ⟨rfl, hp⟩
  rw [hpts, Sx_lift_point Q (u*w) a h, hf, map_neg, neg_inj, grp_mul, grp_mul, grp_mul]
  unfold HXRF.lam
  rw [show grp Q (cw Q)⁻¹ (grp Q (cw Q) (xv Q.chi a)) = xv Q.chi a from
    Representation.inv_self_apply _ _ _]
  rw [grp_mul]
  constructor
  · intro hh
    rw [hh]
    exact Representation.inv_self_apply _ _ _
  · intro hh
    have hh' := congrArg (grp Q w) hh
    simpa only [grp, Representation.self_inv_apply] using hh'

/-- The ambient root set is finite, so the separating roots can be chosen simultaneously. -/
noncomputable def allRoots : Finset (Label Q) :=
  let _ := Fintype.ofFinite Q.G
  (Finset.univ : Finset (Q.G × Q.B)).image fun p => grp Q p.1 (simpleRoot p.2)

theorem mem_allRoots {r : Label Q} : r ∈ allRoots Q ↔ r ∈ roots Q.cs := by
  classical
  let _ := Fintype.ofFinite Q.G
  constructor
  · intro h
    obtain ⟨⟨w,i⟩, _, he⟩ := Finset.mem_image.mp h
    exact ⟨w, i, he⟩
  · rintro ⟨w, i, rfl⟩
    unfold allRoots
    exact Finset.mem_image.mpr ⟨(w,i), Finset.mem_univ _, rfl⟩

theorem generic_point {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (U : Submodule ℝ V) (T : Finset I) (f : I → V →ₗ[ℝ] ℝ) :
    ∃ x ∈ U, ∀ i ∈ T, (∃ y ∈ U, f i y ≠ 0) → f i x ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, U.zero_mem, by simp⟩
  | insert i T hi ih =>
    obtain ⟨x, hx, hgood⟩ := ih
    by_cases need : ∃ y ∈ U, f i y ≠ 0
    · obtain ⟨y, hy, hfy⟩ := need
      let bad := (insert i T).image fun j => -f j x / f j y
      obtain ⟨t, ht⟩ := Finset.exists_notMem bad
      refine ⟨x + t • y, U.add_mem hx (U.smul_mem t hy), ?_⟩
      intro j hj hyj
      rw [map_add, map_smul, smul_eq_mul]
      by_cases h0 : f j y = 0
      · have hj' : j ∈ T := (Finset.mem_insert.mp hj).resolve_left (fun e => hfy (e ▸ h0))
        simpa [h0] using hgood j hj' hyj
      · intro hz
        apply ht
        apply Finset.mem_image.mpr
        refine ⟨j, hj, (div_eq_iff h0).mpr ?_⟩
        linarith
    · refine ⟨x, hx, ?_⟩
      intro j hj h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (need h).elim
      · exact hgood j hj h

noncomputable abbrev form (a x : Label Q) := F16.CoxeterMatrix.geometricForm Q.M a x

theorem form_symm (x y : Label Q) : form Q x y = form Q y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [form]
  | add x x' ih ih' => simp [form, map_add, ih, ih']
  | single i s =>
    induction y using Finsupp.induction_linear with
    | zero => simp [form]
    | add y y' ih ih' => simp [form, map_add, ih, ih']
    | single j t =>
      simp [form, F16.CoxeterMatrix.geometricForm, Q.M.symmetric i j, mul_left_comm]

theorem form_preserved_simple (i : Q.B) (x y : Label Q) :
    form Q (grp Q (Q.cs.simple i) x) (grp Q (Q.cs.simple i) y) = form Q x y := by
  have hu : form Q (simpleRoot i) (simpleRoot i) = 1 := by
    simp [form, simpleRoot, F16.CoxeterMatrix.geometricForm]
  rw [simple_action, simple_action]
  simp only [form, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  change form Q x y - _ * form Q (simpleRoot i) y -
    _ * (form Q x (simpleRoot i) - _ * form Q (simpleRoot i) (simpleRoot i)) = _
  rw [form_symm Q x (simpleRoot i), hu]
  ring

theorem chamber_representative (x : Label Q) :
    ∃ g : Q.G, ∀ i : Q.B, 0 ≤ form Q (simpleRoot i) (grp Q g x) := by
  classical
  let _ := Fintype.ofFinite Q.G
  let ht (g : Q.G) : ℝ := ∑ i, (grp Q g x) i
  obtain ⟨g, _, hm⟩ := Finset.univ.exists_max_image ht Finset.univ_nonempty
  refine ⟨g, fun i => ?_⟩
  have he := hm (Q.cs.simple i * g) (Finset.mem_univ _)
  simp only [ht, grp_mul, simple_action, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  have hsum : ∑ j, (simpleRoot i) j = 1 := by simp [simpleRoot, Finsupp.single_apply]
  rw [hsum, mul_one] at he
  change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (grp Q g x)
  linarith

theorem form_preserved (g : Q.G) (x y : Label Q) :
    form Q (grp Q g x) (grp Q g y) = form Q x y := by
  induction g using Q.cs.simple_induction generalizing x y with
  | simple i => exact form_preserved_simple Q i x y
  | one => simp only [grp_one]
  | mul u v hu hv => rw [grp_mul, grp_mul, hu, hv]

def SignDescent : Prop :=
  ∀ w : Q.G, w ≠ 1 → ∃ i : Q.B,
    Q.cs.length (w * Q.cs.simple i) < Q.cs.length w ∧
      IsNonneg (-grp Q w (simpleRoot i))

theorem signDescent : SignDescent Q := by
  intro w hw
  obtain ⟨l, hred, rfl⟩ := Q.cs.exists_isReduced w
  cases l using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton l i =>
    have he : Q.cs.wordProd (l ++ [i]) * Q.cs.simple i = Q.cs.wordProd l := by
      simp [CoxeterSystem.wordProd_append, mul_assoc]
    have hl : Q.cs.length (Q.cs.wordProd (l ++ [i]) * Q.cs.simple i) <
        Q.cs.length (Q.cs.wordProd (l ++ [i])) := by
      rw [he, show Q.cs.length (Q.cs.wordProd (l ++ [i])) = (l ++ [i]).length from hred]
      simpa using Nat.lt_succ_of_le (Q.cs.length_wordProd_le l)
    have hd : F8.DihFacts Q.cs := ⟨fun _ _ hij _ hω hW =>
      F8.reducedWord_eq_alternatingWord Q.cs hij hω hW,
      fun _ _ hij k => F8.isReduced_alternatingWord_iff Q.cs hij k⟩
    have hn := (F8.Tits.titsFacts' Q.cs hd).2.1 _ _ hl
    change ∀ j, (grp Q (Q.cs.wordProd (l ++ [i])) (simpleRoot i)) j ≤ 0 at hn
    refine ⟨i, hl, fun j => ?_⟩
    simpa only [Finsupp.neg_apply, Left.nonneg_neg_iff] using hn j

theorem form_nonneg {x p : Label Q} (h : ∀ i, 0 ≤ form Q (simpleRoot i) x)
    (hp : IsNonneg p) : 0 ≤ form Q p x := by
  classical
  have hex : p = ∑ i, p i • simpleRoot i := by
    ext j
    simp [simpleRoot]
  rw [hex]
  change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M _ x
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (h i)

theorem dominant_transfer
    (hd : SignDescent Q)
    (iso : ∀ g x y, form Q (grp Q g x) (grp Q g y) = form Q x y)
    {x y : Label Q} (dom : ∀ i, 0 ≤ form Q (simpleRoot i) x)
    (hy : ∀ i, form Q (simpleRoot i) x = 0 → form Q (simpleRoot i) y = 0)
    (w : Q.G) (hw : grp Q w x = x) : grp Q w y = y := by
  induction hwlen : Q.cs.length w using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases one : w = 1
    · simpa [one] using grp_one Q y
    obtain ⟨i, hi, hn⟩ := hd w one
    have hpair := iso w (simpleRoot i) x
    rw [hw] at hpair
    have hp := form_nonneg Q dom hn
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (-grp Q w (simpleRoot i)) x at hp
    rw [map_neg, LinearMap.neg_apply] at hp
    have hz : form Q (simpleRoot i) x = 0 := le_antisymm
      (hpair ▸ (show form Q (grp Q w (simpleRoot i)) x ≤ 0 by linarith)) (dom i)
    have fix_s (p : Label Q) (hh : form Q (simpleRoot i) p = 0) : grp Q (Q.cs.simple i) p = p := by
      rw [simple_action, show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) p = 0 from hh]
      simp
    have hx' : grp Q (w * Q.cs.simple i) x = x := by rw [grp_mul, fix_s x hz, hw]
    have hy' := ih (Q.cs.length (w * Q.cs.simple i)) (hwlen ▸ hi) (w * Q.cs.simple i) hx' rfl
    simpa only [grp_mul, fix_s y (hy i hz)] using hy'

/-- The pointwise fixed space is the common zero set of a finite set of ambient roots. -/
def FixedByRoots (v : Q.G) : Prop :=
  ∃ R : Finset (Label Q), (∀ r ∈ R, r ∈ roots Q.cs) ∧
    ∀ p : Label Q, grp Q v p = p ↔ ∀ r ∈ R, form Q p r = 0

theorem fixedByRoots (v : Q.G) :
    FixedByRoots Q v := by
  classical
  let U := LinearMap.ker (grp Q v - LinearMap.id)
  have memU (y : Label Q) : y ∈ U ↔ grp Q v y = y := by
    simp [U, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  let f (r : Label Q) := (F16.CoxeterMatrix.geometricForm Q.M).flip r
  obtain ⟨x, hx, hgen⟩ := generic_point U (allRoots Q) f
  let R := (allRoots Q).filter fun r => form Q x r = 0
  refine ⟨R, fun r hr => (mem_allRoots Q).mp (Finset.mem_filter.mp hr).1, ?_⟩
  intro y
  constructor
  · intro hv r hr
    obtain ⟨hr', he⟩ := Finset.mem_filter.mp hr
    by_contra hh
    exact hgen r hr' ⟨y,(memU y).mpr hv,hh⟩ he
  · intro hr
    obtain ⟨g, hg⟩ := chamber_representative Q x
    let h := g*v*g⁻¹
    have conj (p : Label Q) : grp Q h (grp Q g p) = grp Q g (grp Q v p) := by
      simp only [h, grp_mul]
      rw [show grp Q g⁻¹ (grp Q g p) = p from Representation.inv_self_apply _ _ _]
    have hhy (i : Q.B) (hi : form Q (simpleRoot i) (grp Q g x) = 0) :
        form Q (simpleRoot i) (grp Q g y) = 0 := by
      let r := grp Q g⁻¹ (simpleRoot i)
      have hroot : r ∈ allRoots Q := (mem_allRoots Q).mpr ⟨g⁻¹,i,rfl⟩
      have hgri : grp Q g r = simpleRoot i := Representation.self_inv_apply _ _ _
      have ev (p : Label Q) : form Q (simpleRoot i) (grp Q g p) = form Q p r := by
        rw [form_symm Q (simpleRoot i), ← hgri, form_preserved]
      rw [ev] at hi ⊢
      exact hr r (Finset.mem_filter.mpr ⟨hroot, hi⟩)
    have hfix : grp Q h (grp Q g x) = grp Q g x := by rw [conj, (memU x).mp hx]
    have := dominant_transfer Q (signDescent Q) (form_preserved Q) hg hhy h hfix
    rw [conj] at this
    exact grp_inj Q g this

theorem root_sign_cases (g : Q.G) (i : Q.B) :
    IsNonneg (grp Q g (simpleRoot i)) ∨ IsNonneg (-grp Q g (simpleRoot i)) := by
  have hroot : grp Q g (simpleRoot i) ∈ F8.roots Q.cs := ⟨g,i,rfl⟩
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hroot).1 with h | h
  · exact Or.inl h
  · exact Or.inr fun j => by simpa only [Finsupp.neg_apply, Left.nonneg_neg_iff] using h j

theorem simple_norm (i : Q.B) : form Q (simpleRoot i) (simpleRoot i) = 1 := by
  simp [form, simpleRoot, F16.CoxeterMatrix.geometricForm]

def RootClause (F : Refl) (u w : Q.G) : Prop :=
  ∃ R : Finset (Label Q), (∀ r ∈ R, r ∈ roots Q.cs) ∧
    ∀ s, OrthantAtom Q F s → ((∀ a ∈ s, Agrees Q F u w a) ↔
      ∀ a ∈ s, ∀ r ∈ R, form Q (HXRF.lam Q a) r = 0)

theorem rootClauseS_of_fixed (u w : Q.G) (hf : FixedByRoots Q (w⁻¹ * u * w * (cw Q)⁻¹)) :
    RootClause Q .S u w := by
  obtain ⟨R, hR, h⟩ := hf
  refine ⟨R, hR, ?_⟩
  intro s hs
  exact forall_congr' fun a => forall_congr' fun ha =>
    (agrees_S_fixed Q u w a (hs.2 a ha)).trans (h (HXRF.lam Q a))

theorem rootClauseS (u w : Q.G) : RootClause Q .S u w :=
  rootClauseS_of_fixed Q u w (fixedByRoots Q _)

/-- The finite separation condition is also necessary. A counterexample to the root-flat
clause must exhibit a nonagreeing orthant orbit undetected by every root common to the
agreeing orbits. -/
theorem rootClause_iff_separates (F : Refl) (u w : Q.G) :
    RootClause Q F u w ↔ ∀ s, OrthantAtom Q F s → ¬ (∀ a ∈ s, Agrees Q F u w a) →
      ∃ r ∈ roots Q.cs,
        (∀ t, OrthantAtom Q F t → (∀ a ∈ t, Agrees Q F u w a) →
          ∀ a ∈ t, form Q (HXRF.lam Q a) r = 0) ∧
        ∃ a ∈ s, form Q (HXRF.lam Q a) r ≠ 0 := by
  classical
  constructor
  · rintro ⟨R, hR, hh⟩ s hs hn
    have hnot := mt (hh s hs).mpr hn
    push Not at hnot
    obtain ⟨a, ha, r, hr, he⟩ := hnot
    exact ⟨r, hR r hr, fun t ht hgood a ha => (hh t ht).mp hgood a ha r hr, a, ha, he⟩
  · intro sep
    let R := (allRoots Q).filter fun r =>
      ∀ t, OrthantAtom Q F t → (∀ a ∈ t, Agrees Q F u w a) → ∀ a ∈ t, form Q (HXRF.lam Q a) r = 0
    refine ⟨R, fun r hr => (mem_allRoots Q).mp (Finset.mem_filter.mp hr).1, ?_⟩
    intro s hs
    constructor
    · intro hh a ha r hr
      exact (Finset.mem_filter.mp hr).2 s hs hh a ha
    · intro hh
      by_contra hn
      obtain ⟨r, hr, hgood, a, ha, he⟩ := sep s hs hn
      exact he (hh a ha r (Finset.mem_filter.mpr ⟨(mem_allRoots Q).mpr hr, hgood⟩))

theorem colour_coeff_away (b : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ b) (x : Label Q) :
    (grp Q (Q.chi.prod b) x) i = x i := by
  unfold F16.Bicolouring.prod
  refine (Finset.noncommProd_induction _ _ _ (fun g => ∀ v, (grp Q g v) i = v i) ?_ ?_ ?_) x
  · intro g h hg hh v
    rw [grp_mul, hg, hh]
  · intro v
    rw [grp_one]
  · intro j hj v
    have hij : j ≠ i := fun e => hi (e ▸ (Finset.mem_filter.mp hj).2)
    rw [simple_action]
    simp [simpleRoot, Ne.symm hij]

theorem colour_coeff_at (b : Bool) (i : Q.B) (hc : Q.chi.colour i = b) (x : Label Q) :
    (grp Q (Q.chi.prod b) x) i = (grp Q (Q.cs.simple i) x) i := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = b)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have step (p : (↑(s.erase i) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      ∀ v, (grp Q ((s.erase i).noncommProd Q.cs.simple p) v) i = v i := by
    apply Finset.noncommProd_induction _ _ _ (fun g => ∀ v, (grp Q g v) i = v i)
    · intro u v hu hv y
      rw [grp_mul, hu, hv]
    · intro y
      rw [grp_one]
    · intro j hj y
      have hji := (Finset.mem_erase.mp hj).1
      rw [simple_action]
      simp [simpleRoot, Ne.symm hji]
  have comm (p : (↑(s.erase i) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      Commute (Q.cs.simple i) ((s.erase i).noncommProd Q.cs.simple p) := by
    apply Finset.noncommProd_commute
    intro j hj
    exact Q.chi.comm i j (hc.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2.symm)
  unfold F16.Bicolouring.prod
  generalize_proofs hp
  have finish (t : Finset Q.B) (ht : t = insert i (s.erase i))
      (p : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      (grp Q (t.noncommProd Q.cs.simple p) x) i = (grp Q (Q.cs.simple i) x) i := by
    subst t
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase _ _), (comm _).eq, grp_mul, step]
  exact finish s (Finset.insert_erase hi).symm hp

theorem SRphi_white {a : Label Q} (ha : a ∈ aPos Q.cs)
    (hn : ∀ k, InJ Q .SR k → a ≠ -simpleRoot k) :
    reflectLabel Q .SR a = grp Q (cw Q) a := by
  classical
  have hblack : ¬∃ k, Q.chi.colour k = true ∧ a = -simpleRoot k :=
    fun ⟨k,hk,he⟩ => hn k hk he
  by_cases hwhite : ∃ k, Q.chi.colour k = false ∧ a = simpleRoot k
  · obtain ⟨k,hk,rfl⟩ := hwhite
    have hR : Rphi Q.chi (simpleRoot k) = -simpleRoot k := by
      rw [Rphi, ite_eq_left (show ∃ i, Q.chi.colour i = false ∧ simpleRoot k = simpleRoot i from ⟨k,hk,rfl⟩)]
    change Sphi Q.chi (Rphi Q.chi (simpleRoot k)) = _
    rw [hR, show Sphi Q.chi (-simpleRoot k) = -simpleRoot k from reflectLabel_N Q .S k hk]
    exact (col_prod_negates Q false k hk).symm
  have hR : Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a := by
    rw [Rphi, ite_eq_right hwhite, ite_eq_right hblack]; rfl
  have black_nonneg (j : Q.B) (hj : Q.chi.colour j = true) : 0 ≤ a j := by
    rcases (mem_aPos Q.cs a).mp ha with h | ⟨k,he⟩
    · exact h.2 j
    · have hkj : k ≠ j := fun hk => hn j hj (hk ▸ he)
      simp [he, simpleRoot, Ne.symm hkj]
  have notN (k : Q.B) (hk : InJ Q .S k) : Rphi Q.chi a ≠ -simpleRoot k := by
    change Q.chi.colour k = false at hk
    intro he
    rw [hR, grp_mul] at he
    have he' := congrArg (grp Q (Q.chi.prod true)) he
    rw [prod_twice, map_neg] at he'
    have hbfix : grp Q (Q.chi.prod true) (simpleRoot k) = simpleRoot k := by
      ext j
      cases hj : Q.chi.colour j
      · exact colour_coeff_away Q true j (by simp [hj]) _
      · have hjk : j ≠ k := fun h => by simp [h, hk] at hj
        have hle := congrArg (fun v : Label Q => v j) he'
        rw [colour_coeff_away Q false j (by simp [hj])] at hle
        have hnn := black_nonneg j hj
        have hk' : (grp Q (Q.chi.prod true) (simpleRoot k)) k = 1 := by
          rw [colour_coeff_away Q true k (by simp [hk])]
          simp [simpleRoot]
        have hβ : IsNonneg (grp Q (Q.chi.prod true) (simpleRoot k)) := by
          rcases root_sign_cases Q (Q.chi.prod true) k with h | h
          · exact h
          · have := h k
            norm_num [hk'] at this
        have hnn' := hβ j
        rw [show (simpleRoot k : Label Q) j = 0 by simp [simpleRoot, hjk]]
        simp only [Finsupp.neg_apply] at hle
        linarith
    rw [hbfix] at he'
    have back := congrArg (grp Q (Q.chi.prod false)) he'
    rw [prod_twice, map_neg, col_prod_negates Q false k hk, neg_neg] at back
    exact hwhite ⟨k,hk,back⟩
  change Sphi Q.chi (Rphi Q.chi a) = _
  rw [Sphi_black Q notN, hR, grp_mul, prod_twice]
  rfl

theorem xv_neg (a : Label Q) : xv Q.chi (-a) = -xv Q.chi a := by
  let d := (LinearMap.id - grp Q (Q.chi.prod true * Q.chi.prod false))
  obtain ⟨bij,eqn⟩ := F16.one_sub_cox_bijective Q.cs Q.chi
  have h (t : Label Q) : d (xv Q.chi t) = t := eqn t
  apply bij.1
  change d (xv Q.chi (-a)) = d (-xv Q.chi a)
  rw [map_neg,h,h]

theorem xv_cox (a : Label Q) :
    xv Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) a) =
      grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) := by
  let C := grp Q (Q.chi.prod true * Q.chi.prod false)
  obtain ⟨bij,eqn⟩ := F16.one_sub_cox_bijective Q.cs Q.chi
  change ∀ t, xv Q.chi t - C (xv Q.chi t) = t at eqn
  apply bij.1
  change xv Q.chi (C a) - C (xv Q.chi (C a)) = C (xv Q.chi a) - C (C (xv Q.chi a))
  rw [eqn, ← map_sub, eqn]

theorem xv_white (a : Label Q) :
    xv Q.chi (grp Q (cw Q) a) = -grp Q (cw Q) (grp Q (Q.chi.prod true) (grp Q (cw Q) (xv Q.chi a))) := by
  have he : grp Q (cw Q) a = grp Q (Q.chi.prod true) (grp Q (Q.chi.prod true * Q.chi.prod false) a) := by
    rw [grp_mul, prod_twice]; rfl
  rw [he, xv_black, xv_cox, grp_mul]
  rfl

theorem rootRefl_action {a : Label Q} (ha : a ∈ roots Q.cs) (x : Label Q) :
    grp Q (rootRefl Q.cs a) x = x - (2 * form Q a x) • a := by
  have hex : ∃ t, IsRootReflection Q.cs a t := by
    obtain ⟨w, i, he⟩ := ha
    exact ⟨_, w, i, he, rfl⟩
  have htr : IsRootReflection Q.cs a (rootRefl Q.cs a) := Classical.epsilon_spec hex
  obtain ⟨v, i, he, ht⟩ := htr
  change grp Q v (simpleRoot i) = a at he
  have hx : grp Q v (grp Q v⁻¹ x) = x := Representation.self_inv_apply _ _ _
  have hB := form_preserved Q v (simpleRoot i) (grp Q v⁻¹ x)
  rw [he,hx] at hB
  rw [ht, grp_mul, grp_mul, simple_action, map_sub, map_smul, hx, he]
  change x - (2 * form Q (simpleRoot i) (grp Q v⁻¹ x)) • a = _
  rw [hB]

theorem xv_cw_at_negative (k : Q.B) (hk : Q.chi.colour k = false) :
    grp Q (cw Q) (xv Q.chi (-simpleRoot k)) = grp Q (Q.cs.simple k) (xv Q.chi (-simpleRoot k)) := by
  let x := xv Q.chi (-simpleRoot k)
  have eqn : x - grp Q (Q.chi.prod true) (grp Q (cw Q) x) = -simpleRoot k := by
    rw [← grp_mul]; exact (F16.one_sub_cox_bijective Q.cs Q.chi).2 _
  ext i
  by_cases hi : i = k
  · subst i
    exact colour_coeff_at Q false k hk x
  · have hR : grp Q (Q.cs.simple k) x i = x i := by
      rw [simple_action]; simp [simpleRoot, hi]
    change grp Q (Q.chi.prod false) x i = grp Q (Q.cs.simple k) x i
    rw [hR]
    cases hc : Q.chi.colour i
    · have hh := congrArg (fun v : Label Q => v i) eqn
      simp only [Finsupp.sub_apply, Finsupp.neg_apply, colour_coeff_away Q true i (by simp [hc])] at hh
      change grp Q (cw Q) x i = x i
      simp [simpleRoot, hi] at hh
      linarith
    · exact colour_coeff_away Q false i (by simp [hc]) x

theorem Sx_lift_N (w : Q.G) (k : Q.B) (hk : Q.chi.colour k = false) :
    (Sx Q.chi (liftV Q w (-simpleRoot k))).pt = grp Q w (xv Q.chi (-simpleRoot k)) := by
  let a : Label Q := -simpleRoot k
  have hlev : a ∈ lev Q.chi 0 := by simp [lev, a]; exact ⟨k,hk,rfl⟩
  have hl : F16.lam Q.chi a = rootRefl Q.cs a * cw Q := by simp [F16.lam,lvlFactor,hlev,cw]
  have root : a ∈ roots Q.cs := ⟨Q.cs.simple k, k, simple_act_self Q k⟩
  have href (y : Label Q) : grp Q (rootRefl Q.cs a) y = grp Q (Q.cs.simple k) y := by
    rw [rootRefl_action Q root, simple_action]
    simp [a, form]
  let q := chooseU Q.chi a (grp Q w (xv Q.chi a))
  have hq : grp Q q (xv Q.chi a) = grp Q w (xv Q.chi a) :=
    Classical.epsilon_spec (show ∃ t : Q.G, grp Q t (xv Q.chi a) = grp Q w (xv Q.chi a) from ⟨w,rfl⟩)
  change grp Q (q * F16.lam Q.chi a) (xv Q.chi (Sphi Q.chi a)) = _
  rw [show Sphi Q.chi a = a from reflectLabel_N Q .S k hk, hl, grp_mul, grp_mul, href,
    xv_cw_at_negative Q k hk, ← grp_mul Q (Q.cs.simple k) (Q.cs.simple k),
    Q.cs.simple_mul_simple_self, grp_one, hq]

theorem xv_reflected_cox {a : Label Q} (ha : a ∈ roots Q.cs) :
    grp Q (rootRefl Q.cs a) (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) = xv Q.chi a := by
  let g := Q.chi.prod true * Q.chi.prod false
  let y := grp Q g (xv Q.chi a)
  have hy : xv Q.chi a = a + y := eq_add_of_sub_eq ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  have unit : form Q a a = 1 := by
    obtain ⟨w,i,rfl⟩ := ha
    exact (form_preserved Q w _ _).trans (simple_norm Q i)
  have n : form Q y y = form Q (xv Q.chi a) (xv Q.chi a) := form_preserved Q g _ _
  rw [hy] at n
  change form Q y y = _ at n
  simp only [form, map_add, LinearMap.add_apply] at n
  change form Q y y = (form Q a a + form Q y a) + (form Q a y + form Q y y) at n
  rw [unit, form_symm Q y a] at n
  have hcoef : 2 * form Q a y = -1 := by linarith
  change grp Q (rootRefl Q.cs a) y = _
  rw [rootRefl_action Q ha, hcoef, neg_one_smul, sub_neg_eq_add, hy, add_comm]

def RotationFactors : Prop :=
  ∀ a ∈ aPos Q.cs, (∀ k, InJ Q .SR k → a ≠ -simpleRoot k) →
    ((∃ k, Q.chi.colour k = false ∧ a = simpleRoot k) → kappa Q.chi a = 1) ∧
    ((¬∃ k, Q.chi.colour k = false ∧ a = simpleRoot k) → kappa Q.chi a = rootRefl Q.cs a)

theorem apos_root {a : Label Q} (ha : a ∈ aPos Q.cs) : a ∈ roots Q.cs := by
  rcases (mem_aPos Q.cs a).mp ha with pos | ⟨i, rfl⟩
  · exact pos.1
  · exact ⟨Q.cs.simple i, i, simple_act_self Q i⟩

theorem SRx_lift_point (rot : RotationFactors Q) (w : Q.G) {a : Label Q}
    (ha : a ∈ aPos Q.cs) (hn : ∀ k, InJ Q .SR k → a ≠ -simpleRoot k) :
    (SRx Q.chi (liftV Q w a)).pt = -grp Q w (xv Q.chi a) := by
  let q := chooseU Q.chi a (grp Q w (xv Q.chi a))
  have hq : grp Q q (xv Q.chi a) = grp Q w (xv Q.chi a) :=
    Classical.epsilon_spec (show ∃ t : Q.G, grp Q t (xv Q.chi a) = grp Q w (xv Q.chi a) from ⟨w,rfl⟩)
  change (Sx Q.chi (liftV Q (q * kappa Q.chi a) (Rphi Q.chi a))).pt = _
  by_cases ex : ∃ k, Q.chi.colour k = false ∧ a = simpleRoot k
  · rw [Rphi, ite_eq_left ex, (rot a ha hn).1 ex, mul_one]
    obtain ⟨k,hk,he⟩ := ex
    rw [show (Sx Q.chi (liftV Q q (-a))).pt = grp Q q (xv Q.chi (-a)) by
      simpa only [he] using Sx_lift_N Q q k hk, xv_neg, map_neg, hq]
  · have hnotN : ∀ k, InJ Q .S k → Rphi Q.chi a ≠ -simpleRoot k := by
      intro k hk hr
      have he := SRphi_white Q ha hn
      change Sphi Q.chi (Rphi Q.chi a) = grp Q (cw Q) a at he
      rw [hr, show Sphi Q.chi (-simpleRoot k) = -simpleRoot k from reflectLabel_N Q .S k hk] at he
      have back := congrArg (grp Q (Q.chi.prod false)) he
      change grp Q (Q.chi.prod false) (-simpleRoot k) =
        grp Q (Q.chi.prod false) (grp Q (Q.chi.prod false) a) at back
      rw [map_neg, col_prod_negates Q false k hk, neg_neg, prod_twice] at back
      exact ex ⟨k,hk,back.symm⟩
    have hex : ¬∃ k, Q.chi.colour k = true ∧ a = -simpleRoot k :=
      fun ⟨k,hk,he⟩ => hn k hk he
    have hr : Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a := by
      rw [Rphi, ite_eq_right ex, ite_eq_right hex]; rfl
    rw [Sx_lift_point Q _ _ hnotN, (rot a ha hn).2 ex, grp_mul, hr, xv_cox,
      xv_reflected_cox Q (apos_root Q ha), hq]

theorem compare_actions (a b : Q.G) (p : Label Q) :
    grp Q a p = grp Q b p ↔ grp Q (b⁻¹*a) p = p := by
  rw [grp_mul]
  constructor
  · intro h
    rw [h]
    exact Representation.inv_self_apply _ _ _
  · intro h
    have hh := congrArg (grp Q b) h
    simpa only [grp, Representation.self_inv_apply] using hh

theorem rootClauseSR_of_rotation (rot : RotationFactors Q) (u w : Q.G) : RootClause Q .SR u w := by
  let m := cw Q * Q.chi.prod true * cw Q
  let d := u*w*(cw Q)⁻¹
  let e := w*m*(cw Q)⁻¹
  obtain ⟨R,hR,hr⟩ := fixedByRoots Q (e⁻¹*d)
  refine ⟨R,hR,?_⟩
  intro s hs
  classical
  have hgam : s ∈ gammaC Q.chi := (Finset.mem_filter.mp hs.1).1
  have ha (a) (has : a ∈ s) : a ∈ aPos Q.cs := by
    have hh := (gammaC_isComplex Q.cs Q.chi).2 s hgam {a} (Finset.singleton_subset_iff.mpr has)
    have hv := (lift_mem_cpf Q 1 {a}).mpr hh
    rw [liftAtom, Finset.image_singleton] at hv
    exact ((singleton_mem_cpf Q.cs Q.chi _).mp hv).1
  apply forall_congr' fun a => forall_congr' fun has => ?_
  rw [← hr, ← compare_actions]
  have he : act Q.cs u (dact (1 : Equiv.Perm Q.B) (liftV Q w a)) = liftV Q (u*w) a := by
    simp [dact, act, liftV, grp]
  have hx : xv Q.chi (reflectLabel Q .SR a) = -grp Q m (xv Q.chi a) := by
    rw [SRphi_white Q (ha a has) (hs.2 a has), xv_white]
    simp [m, grp_mul]
  change SRx Q.chi (act Q.cs u (dact 1 (liftV Q w a))) = liftV Q w (reflectLabel Q .SR a) ↔ _
  rw [he]
  have hp : SRx Q.chi (liftV Q (u*w) a) = liftV Q w (reflectLabel Q .SR a) ↔
      (SRx Q.chi (liftV Q (u*w) a)).pt = grp Q w (xv Q.chi (reflectLabel Q .SR a)) := by
    constructor
    · exact congrArg CPFVtx.pt
    · intro h
      exact CPFVtx.mk.injEq _ _ _ _ |>.mpr ⟨rfl, h⟩
  rw [hp, SRx_lift_point Q rot (u*w) (ha a has) (hs.2 a has), hx, map_neg, neg_inj]
  simp only [d, e, HXRF.lam, grp, map_mul, Module.End.mul_apply, Representation.inv_self_apply]

/-- The parabolic gallery acts within its root subsystem and its complement. -/
theorem phiL_translate {L : Finset Q.B} {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L)
    (a : Label Q) : grp Q g a ∈ PhiL Q L ↔ a ∈ PhiL Q L := by
  constructor
  · rintro ⟨w, hw, i, hi, h⟩
    refine ⟨g⁻¹ * w, (parabolic Q.cs ↑L).mul_mem ((parabolic Q.cs ↑L).inv_mem hg) hw, i, hi, ?_⟩
    rw [grp_mul, h]
    exact Representation.inv_self_apply _ _ _
  · rintro ⟨w, hw, i, hi, rfl⟩
    exact ⟨g * w, (parabolic Q.cs ↑L).mul_mem hg hw, i, hi, grp_mul Q _ _ _⟩

theorem simple_positive_away (i : Q.B) {a : Label Q} (ha : a ∈ positiveRoots Q.cs)
    (hne : a ≠ simpleRoot i) : grp Q (Q.cs.simple i) a ∈ positiveRoots Q.cs := by
  obtain ⟨⟨w,j,hw⟩, hp⟩ := ha
  change grp Q w (simpleRoot j) = a at hw
  have hm : grp Q (Q.cs.simple i * w) (simpleRoot j) = grp Q (Q.cs.simple i) a := by
    rw [grp_mul, hw]
  refine ⟨⟨_, _, hm⟩, ?_⟩
  rcases root_sign_cases Q (Q.cs.simple i * w) j with h | h
  · exact hm ▸ h
  · exfalso
    apply hne
    have hz (k : Q.B) (hk : i ≠ k) : a k = 0 := by
      specialize h k
      rw [hm, simple_action] at h
      simp [simpleRoot, hk] at h
      exact le_antisymm h (hp k)
    have heq : a = a i • simpleRoot i := by
      ext k
      by_cases hk : i = k
      · subst k; simp [simpleRoot]
      · simp [simpleRoot, hk, hz k hk]
    have hunit : form Q a a = 1 := by
      rw [← hw]
      exact (form_preserved Q w _ _).trans (simple_norm Q j)
    have he : form Q (a i • simpleRoot i) (a i • simpleRoot i) = 1 := heq ▸ hunit
    simp only [form, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 from simple_norm Q i,
      mul_one] at he
    have hai := hp i
    have hai' : a i = 1 := by nlinarith
    simpa [hai'] using heq

/-- Every step in the parabolic preserves the sign of each positive root outside the subsystem. -/
theorem parabolic_positive_away {L : Finset Q.B} {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L)
    {a : Label Q} (ha : a ∈ positiveRoots Q.cs) (ho : a ∉ PhiL Q L) :
    grp Q g a ∈ positiveRoots Q.cs ∧ grp Q g a ∉ PhiL Q L := by
  let P (x : Label Q) := x ∈ positiveRoots Q.cs ∧ x ∉ PhiL Q L
  have stable : ∀ y ∈ parabolic Q.cs ↑L, ∀ x, P (grp Q y x) ↔ P x := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      have s_mem : Q.cs.simple i ∈ parabolic Q.cs ↑L := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have step (x : Label Q) (hx : P x) : P (grp Q (Q.cs.simple i) x) := by
        refine ⟨simple_positive_away Q i hx.1 ?_, fun h => hx.2 ((phiL_translate Q s_mem x).mp h)⟩
        rintro rfl
        exact hx.2 ⟨1, (parabolic Q.cs ↑L).one_mem, i, hi, grp_one Q _⟩
      intro x
      refine ⟨fun hx => ?_, step x⟩
      have hh := step _ hx
      rwa [← grp_mul, Q.cs.simple_mul_simple_self, grp_one] at hh
    | one => simp only [grp_one, iff_self, forall_const]
    | mul v w _ _ hv hw => intro x; rw [grp_mul, hv, hw]
    | inv v _ hv =>
      intro x
      have hh := hv (grp Q v⁻¹ x)
      rw [show grp Q v (grp Q v⁻¹ x) = x from Representation.self_inv_apply _ _ _] at hh
      exact hh.symm
  exact (stable g hg a).mpr ⟨ha, ho⟩

theorem outsideRoot_gallery {F : Refl} {u b z : Q.G} {L : Finset Q.B} {j : Q.B}
    (hc : IsCoreBlock Q F u 1 L b z) (hj : InJ Q F j)
    (hout : grp Q z (simpleRoot j) ∉ PhiL Q L) {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L) :
    grp Q (g*z) (simpleRoot j) ∈ positiveRoots Q.cs ∧ grp Q (g*z) (simpleRoot j) ∉ PhiL Q L := by
  have hn : ¬ DR Q z j := fun h => hc.2 ⟨j, hj, h, h⟩
  have hlt : Q.cs.length z < Q.cs.length (z * Q.cs.simple j) :=
    lt_of_le_of_ne (Nat.le_of_not_lt hn) (Q.cs.length_mul_simple_ne z j).symm
  rw [grp_mul]
  exact parabolic_positive_away Q hg ⟨⟨z,j,rfl⟩, F8.nonneg_of_length_lt Q.cs z j hlt⟩ hout

open Classical in
noncomputable def levelCount (a : Label Q) : ℕ :=
  (List.range Q.chi.order).countP fun i => decide (a ∈ lev Q.chi i)

theorem kappa_eq_pow (a : Label Q) : kappa Q.chi a = rootRefl Q.cs a ^ levelCount Q a := by
  classical
  have aux (xs : List ℕ) : (xs.map (lvlFactor Q.chi a)).prod =
      rootRefl Q.cs a ^ (xs.countP fun i => decide (a ∈ lev Q.chi i)) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : a ∈ lev Q.chi x
      · simp [lvlFactor, hx, ih, pow_succ']
      · simp [lvlFactor, hx, ih]
  exact aux _

theorem rootRefl_order {a : Label Q} (ha : a ∈ roots Q.cs) : orderOf (rootRefl Q.cs a) = 2 := by
  have hex : ∃ t, IsRootReflection Q.cs a t := by
    obtain ⟨w,i,he⟩ := ha
    exact ⟨_, w,i,he,rfl⟩
  obtain ⟨w,i,_,ht⟩ := (Classical.epsilon_spec hex : IsRootReflection Q.cs a (rootRefl Q.cs a))
  change rootRefl Q.cs a = w * Q.cs.simple i * w⁻¹ at ht
  rw [ht]
  have h := F16.Glue.orderOf_simple Q.cs i
  have hc : (MulAut.conj w) (Q.cs.simple i) = w * Q.cs.simple i * w⁻¹ := rfl
  rw [← hc]
  simpa only [MulEquiv.orderOf_eq] using h

def RotationParity : Prop :=
  ∀ a ∈ aPos Q.cs, (∀ k, InJ Q .SR k → a ≠ -simpleRoot k) →
    (levelCount Q a % 2 = 0 ↔ ∃ k, Q.chi.colour k = false ∧ a = simpleRoot k)

theorem rotationFactors_iff_parity : RotationFactors Q ↔ RotationParity Q := by
  classical
  have kpow (a : Label Q) (ha : a ∈ aPos Q.cs) :
      kappa Q.chi a = rootRefl Q.cs a ^ (levelCount Q a % 2) := by
    rw [← rootRefl_order Q (apos_root Q ha), pow_mod_orderOf, kappa_eq_pow]
  constructor
  · intro rot a ha hn
    have hne : rootRefl Q.cs a ≠ 1 := by
      intro h
      have hz := rootRefl_order Q (apos_root Q ha)
      simp [h] at hz
    obtain ⟨hw, hb⟩ := rot a ha hn
    constructor
    · intro h
      by_contra hx
      have := hb hx
      rw [kpow a ha, h, pow_zero] at this
      exact hne this.symm
    · intro hw'
      rcases Nat.mod_two_eq_zero_or_one (levelCount Q a) with h | h
      · exact h
      · have := hw hw'
        rw [kpow a ha, h, pow_one] at this
        exact (hne this).elim
  · intro parity a ha hn
    have hp := parity a ha hn
    constructor
    · intro h
      rw [kpow a ha, hp.mpr h, pow_zero]
    · intro h
      rcases Nat.mod_two_eq_zero_or_one (levelCount Q a) with he | ho
      · exact (h (hp.mp he)).elim
      · rw [kpow a ha, ho, pow_one]

noncomputable def eulerEntry (d : Bool) (i j : Q.B) : ℝ :=
  if i = j then 1 else if Q.chi.colour i = d ∧ Q.chi.colour j ≠ d then
    2 * form Q (simpleRoot i) (simpleRoot j) else 0

noncomputable def euler (d : Bool) (x y : Label Q) : ℝ :=
  ∑ i, x i * ∑ j, eulerEntry Q d i j * y j

theorem euler_swap (d : Bool) (x y : Label Q) : euler Q (!d) y x = euler Q d x y := by
  have h (i j : Q.B) : eulerEntry Q (!d) j i = eulerEntry Q d i j := by
    unfold eulerEntry
    by_cases hij : i = j
    · subst j; simp
    · simp only [hij, Ne.symm hij, ite_false, form_symm Q (simpleRoot j) (simpleRoot i)]
      cases d <;> cases hi : Q.chi.colour i <;> cases hj : Q.chi.colour j <;> simp
  unfold euler
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  ring

theorem form_as_sum (i : Q.B) (y : Label Q) :
    form Q (simpleRoot i) y = ∑ j, form Q (simpleRoot i) (simpleRoot j) * y j := by
  have hex : y = ∑ j, y j • simpleRoot j := by ext j; simp [simpleRoot]
  calc
    _ = form Q (simpleRoot i) (∑ j, y j • simpleRoot j) := congrArg _ hex
    _ = _ := by
      simp only [form, map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem euler_row (d : Bool) (i : Q.B) (y : Label Q) :
    ∑ j, eulerEntry Q d i j * y j =
      if Q.chi.colour i = d then 2 * form Q (simpleRoot i) y - y i else y i := by
  classical
  by_cases hi : Q.chi.colour i = d
  · rw [ite_eq_left hi, form_as_sum, Finset.mul_sum]
    have hsum : ∑ j, eulerEntry Q d i j * y j =
        ∑ j, (2 * (form Q (simpleRoot i) (simpleRoot j) * y j) - (if i = j then y j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j; simp [eulerEntry, simple_norm, form]; ring
      · by_cases hj : Q.chi.colour j = d
        · have hz : form Q (simpleRoot i) (simpleRoot j) = 0 :=
            F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij (hi.trans hj.symm)
          simp [eulerEntry, hij, hj, hz]
        · simp [eulerEntry, hij, hi, hj, mul_assoc]
    simpa [Finset.sum_sub_distrib] using hsum
  · simp [eulerEntry, hi]

theorem euler_coord (d : Bool) (x y : Label Q) : euler Q d x y =
    ∑ i, x i * (if Q.chi.colour i = d then -(grp Q (Q.chi.prod d) y) i else y i) := by
  unfold euler
  apply Finset.sum_congr rfl
  intro i _
  rw [euler_row]
  by_cases hi : Q.chi.colour i = d
  · rw [ite_eq_left hi, ite_eq_left hi, colour_coeff_at Q d i hi, simple_action]
    simp [simpleRoot, form]
  · simp [hi]

theorem euler_simple (d : Bool) (i : Q.B) (y : Label Q) : euler Q d (simpleRoot i) y =
    if Q.chi.colour i = d then -(grp Q (Q.chi.prod d) y) i else y i := by
  rw [euler_coord, Finset.sum_eq_single i]
  · simp [simpleRoot]
  · intro j _ h; simp [simpleRoot, h]
  · simp

theorem euler_colour (d : Bool) (x y : Label Q) :
    euler Q d (grp Q (Q.chi.prod d) x) (grp Q (Q.chi.prod d) y) = euler Q d y x := by
  rw [euler_coord, euler_coord, prod_twice]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Q.chi.colour i = d
  · simp [hi, mul_comm]
  · rw [ite_eq_right hi, ite_eq_right hi, colour_coeff_away Q d i hi, colour_coeff_away Q d i hi, mul_comm]

def Supported (K : Finset Q.B) (x : Label Q) : Prop := ∀ i, i ∉ K → x i = 0

def Allowed (K : Finset Q.B) (x : Label Q) : Prop := x ∈ aPos Q.cs ∧ Supported Q K x

theorem monoComm (T : Finset Q.B) (d : Bool) (h : ∀ i ∈ T, Q.chi.colour i = d) :
    (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
  fun i hi j hj _ => Q.chi.comm i j ((h i hi).trans (h j hj).symm)

theorem filtComm (K : Finset Q.B) (d : Bool) :
    (↑(K.filter (fun j => Q.chi.colour j = d)) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
  monoComm Q _ d (fun _ hi => (Finset.mem_filter.mp hi).2)

noncomputable def partialProd (K : Finset Q.B) (d : Bool) : Q.G :=
  (K.filter (fun i => Q.chi.colour i = d)).noncommProd Q.cs.simple
    (filtComm Q K d)

theorem partial_splits (d : Bool) :
    ∀ (T : Finset Q.B) (_h : ∀ i ∈ T, Q.chi.colour i = d)
      (p : (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)),
    (∀ i ∉ T, ∀ x : Label Q, (grp Q (T.noncommProd Q.cs.simple p) x) i = x i) ∧
    (∀ i ∈ T, ∀ x : Label Q, (grp Q (T.noncommProd Q.cs.simple p) x) i = (grp Q (Q.cs.simple i) x) i) ∧
    (∀ i, Q.chi.colour i = d → i ∉ T → grp Q (T.noncommProd Q.cs.simple p) (simpleRoot i) = simpleRoot i) ∧
    (∀ i ∈ T, grp Q (T.noncommProd Q.cs.simple p) (simpleRoot i) = -simpleRoot i) ∧
    (∀ x ∈ positiveRoots Q.cs, (∀ i ∈ T, x ≠ simpleRoot i) →
      grp Q (T.noncommProd Q.cs.simple p) x ∈ positiveRoots Q.cs) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => simp [grp_one]
  | insert t T ht ih =>
    intro h p
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ht]
    have hc := h t (Finset.mem_insert_self ..)
    have hT i (hi : i ∈ T) := h i (Finset.mem_insert_of_mem hi)
    obtain ⟨away, atNode, fix, neg, pos⟩ := ih hT (monoComm Q T d hT)
    have comm : Commute (Q.cs.simple t) (T.noncommProd Q.cs.simple (monoComm Q T d hT)) := by
      apply Finset.noncommProd_commute
      intro i hi
      exact Q.chi.comm t i (hc.trans (hT i hi).symm)
    have simpleAway (i) (hi : i ≠ t) (x : Label Q) : (grp Q (Q.cs.simple t) x) i = x i := by
      rw [simple_action]; simp [simpleRoot, hi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi x
      rw [Finset.mem_insert] at hi
      rw [grp_mul, simpleAway i (fun e => hi (Or.inl e)), away i (fun hh => hi (Or.inr hh))]
    · intro i hi x
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [comm.eq, grp_mul, away _ ht]
      · rw [grp_mul, simpleAway i (fun e => ht (e ▸ hi)), atNode i hi]
    · intro i hd hnot
      have hn : i ≠ t ∧ i ∉ T := by simpa only [Finset.mem_insert, not_or] using hnot
      rw [grp_mul, fix i hd hn.2]
      exact commuting_simple_fixes Q i t hn.1 (Q.chi.comm i t (hd.trans hc.symm))
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [grp_mul, fix _ hc ht, simple_act_self]
      · rw [grp_mul, neg _ hi, map_neg, commuting_simple_fixes Q i t (fun e => ht (e ▸ hi))
          (Q.chi.comm i t ((hT i hi).trans hc.symm))]
    · intro x hx hne
      rw [grp_mul]
      apply simple_positive_away Q t (pos _ hx (fun i hi => hne i (Finset.mem_insert_of_mem hi)))
      intro he
      apply hne t (Finset.mem_insert_self ..)
      exact grp_inj Q _ (he.trans (fix t hc ht).symm)

theorem partial_coordinate (K : Finset Q.B) (d : Bool) (i : Q.B) (x : Label Q) :
    (grp Q (partialProd Q K d) x) i =
      if i ∈ K then (grp Q (Q.chi.prod d) x) i else x i := by
  classical
  obtain ⟨h0,h1,_⟩ := partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
    (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)
  unfold partialProd
  by_cases hi : i ∈ K
  · rw [ite_eq_left hi]
    by_cases hd : Q.chi.colour i = d
    · rw [h1 _ (Finset.mem_filter.mpr ⟨hi,hd⟩), colour_coeff_at Q d i hd]
    · rw [h0 i (by simp [hd]), colour_coeff_away Q d i hd]
  · rw [ite_eq_right hi, h0 i (by simp [hi])]

theorem partial_invol (K : Finset Q.B) (d : Bool) (x : Label Q) :
    grp Q (partialProd Q K d) (grp Q (partialProd Q K d) x) = x := by
  have aux (T : Finset Q.B) (p : (↑T : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      (T.noncommProd Q.cs.simple p)^2 = 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      rw [Commute.mul_pow, Q.cs.simple_sq, ih, one_mul]
      apply Finset.noncommProd_commute
      intro j hj
      exact p (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
  rw [← grp_mul, ← sq, partialProd, aux _ (filtComm Q K d), grp_one]

theorem partial_support (K : Finset Q.B) (d : Bool) {x : Label Q} (hx : Supported Q K x) :
    Supported Q K (grp Q (partialProd Q K d) x) := by
  intro i hi
  rw [partial_coordinate, ite_eq_right hi, hx i hi]

theorem supported_pair_turn (K : Finset Q.B) (d : Bool) {x y : Label Q}
    (hx : Supported Q K x) (hy : Supported Q K y) :
    euler Q d (grp Q (partialProd Q K d) x) (grp Q (partialProd Q K d) y) = euler Q d y x := by
  rw [euler_coord, euler_coord]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ K
  · have step (z : Label Q) := partial_coordinate Q K d i z
    simp only [hi, ite_true] at step
    by_cases hd : Q.chi.colour i = d
    · rw [ite_eq_left hd, ite_eq_left hd, ← step (grp Q (partialProd Q K d) y), partial_invol, step]
      ring
    · rw [ite_eq_right hd, ite_eq_right hd, step, step, colour_coeff_away Q d i hd, colour_coeff_away Q d i hd]
      ring
  · rw [partial_coordinate, ite_eq_right hi, hx i hi, hy i hi, zero_mul, zero_mul]

def Linked (x y : Label Q) : Prop :=
  (IsNonneg x ∧ IsNonneg y ∧ ∀ d, 0 ≤ euler Q d x y) ∨
    (∃ i, x = -simpleRoot i ∧ y i = 0) ∨ (∃ i, y = -simpleRoot i ∧ x i = 0)

theorem linked_comm (x y : Label Q) : Linked Q x y ↔ Linked Q y x := by
  suffices h : ∀ x y, Linked Q x y → Linked Q y x from ⟨h _ _, h _ _⟩
  intro u v h
  rcases h with ⟨hu,hv,h⟩ | h | h
  · refine Or.inl ⟨hv,hu,fun d => ?_⟩
    have he := euler_swap Q (!d) u v
    simp only [Bool.not_not] at he
    rw [he]
    exact h _
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem nonneg_ne_neg {y : Label Q} (hy : IsNonneg y) (i : Q.B) : y ≠ -simpleRoot i := by
  intro h
  have hh := hy i
  norm_num [h, simpleRoot] at hh

theorem linked_negative (i : Q.B) (y : Label Q) : Linked Q (-simpleRoot i) y ↔ y i = 0 := by
  constructor
  · rintro (⟨h,_,_⟩ | ⟨j,he,hj⟩ | ⟨j,rfl,hj⟩)
    · exact (nonneg_ne_neg Q h i rfl).elim
    · have hj' : i = j := by
        by_contra hh
        have ev := congrArg (fun z : Label Q => z i) he
        simp [simpleRoot, hh] at ev
      simpa [hj'] using hj
    · by_cases h : i = j
      · subst j; exact hj
      · simp [simpleRoot, h]
  · intro h
    exact Or.inr (Or.inl ⟨i,rfl,h⟩)

theorem linked_positive {x y : Label Q} (hx : IsNonneg x) (hy : IsNonneg y) :
    Linked Q x y ↔ ∀ d, 0 ≤ euler Q d x y := by
  constructor
  · rintro (⟨_,_,h⟩ | ⟨i,h,_⟩ | ⟨i,h,_⟩)
    · exact h
    · exact (nonneg_ne_neg Q hx i h).elim
    · exact (nonneg_ne_neg Q hy i h).elim
  · exact fun h => Or.inl ⟨hx,hy,h⟩

open Classical in
noncomputable def halfTurn (K : Finset Q.B) (d : Bool) (x : Label Q) : Label Q :=
  if ∃ i, Q.chi.colour i ≠ d ∧ x = -simpleRoot i then x else grp Q (partialProd Q K d) x

theorem half_pos (K : Finset Q.B) (d : Bool) {x : Label Q} (hx : IsNonneg x) :
    halfTurn Q K d x = grp Q (partialProd Q K d) x := by
  apply ite_eq_right
  exact fun ⟨i,_,he⟩ => nonneg_ne_neg Q hx i he

theorem half_negative (K : Finset Q.B) (d : Bool) {i : Q.B} (hi : i ∈ K) :
    halfTurn Q K d (-simpleRoot i) = if Q.chi.colour i = d then simpleRoot i else -simpleRoot i := by
  classical
  by_cases hd : Q.chi.colour i = d
  · have hex : ¬ ∃ j, Q.chi.colour j ≠ d ∧ (-simpleRoot i : Label Q) = -simpleRoot j := by
      rintro ⟨j,hj,he⟩
      have hij : i ≠ j := fun h => hj (h ▸ hd)
      have ev := congrArg (fun y : Label Q => y i) he
      simp [simpleRoot, hij] at ev
    rw [halfTurn, ite_eq_right hex, ite_eq_left hd, map_neg]
    obtain ⟨_,_,_,neg,_⟩ := partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
      (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)
    rw [partialProd, neg i (Finset.mem_filter.mpr ⟨hi,hd⟩), neg_neg]
  · rw [halfTurn, ite_eq_left ⟨i,hd,rfl⟩, ite_eq_right hd]

theorem half_simple (K : Finset Q.B) (d : Bool) {i : Q.B} (hi : i ∈ K) (hd : Q.chi.colour i = d) :
    halfTurn Q K d (simpleRoot i) = -simpleRoot i := by
  have hnn : IsNonneg (simpleRoot i : Label Q) := by intro j; simp [simpleRoot, Finsupp.single_apply]; split <;> norm_num
  rw [half_pos Q K d hnn]
  exact (partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
    (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)).2.2.2.1 i (Finset.mem_filter.mpr ⟨hi,hd⟩)

theorem allowed_neg_index {K : Finset Q.B} {i : Q.B} (h : Allowed Q K (-simpleRoot i)) : i ∈ K := by
  by_contra hi
  have := h.2 i hi
  norm_num [simpleRoot] at this

theorem simple_positive (i : Q.B) : (simpleRoot i : Label Q) ∈ positiveRoots Q.cs := by
  refine ⟨⟨1,i,grp_one Q _⟩,fun j => ?_⟩
  simp [simpleRoot, Finsupp.single_apply]
  split <;> norm_num

theorem half_pos_or_simple (K : Finset Q.B) (d : Bool) {x : Label Q} (hx : x ∈ positiveRoots Q.cs) :
    halfTurn Q K d x ∈ positiveRoots Q.cs ∨
      ∃ i ∈ K, Q.chi.colour i = d ∧ x = simpleRoot i ∧ halfTurn Q K d x = -simpleRoot i := by
  classical
  by_cases hex : ∃ i ∈ K, Q.chi.colour i = d ∧ x = simpleRoot i
  · obtain ⟨i,hi,hd,rfl⟩ := hex
    exact Or.inr ⟨i,hi,hd,rfl,half_simple Q K d hi hd⟩
  · left
    rw [half_pos Q K d hx.2]
    apply (partial_splits Q d (K.filter (fun j => Q.chi.colour j = d))
      (fun j hj => (Finset.mem_filter.mp hj).2) (filtComm Q K d)).2.2.2.2 x hx
    intro i hi he
    exact hex ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,he⟩

theorem half_allowed {K : Finset Q.B} (d : Bool) {x : Label Q} (hx : Allowed Q K x) :
    Allowed Q K (halfTurn Q K d x) := by
  refine ⟨?_,?_⟩
  · apply (mem_aPos ..).mpr
    rcases (mem_aPos ..).mp hx.1 with hp | ⟨i,rfl⟩
    · rcases half_pos_or_simple Q K d hp with hp | ⟨i,_,_,_,h⟩
      · exact Or.inl hp
      · exact Or.inr ⟨i,h⟩
    · rw [half_negative Q K d (allowed_neg_index Q hx)]
      split
      · exact Or.inl (simple_positive Q i)
      · exact Or.inr ⟨i,rfl⟩
  · unfold halfTurn
    split
    · exact hx.2
    · exact partial_support Q K d hx.2

theorem half_invol {K : Finset Q.B} (d : Bool) {x : Label Q} (hx : Allowed Q K x) :
    halfTurn Q K d (halfTurn Q K d x) = x := by
  rcases (mem_aPos ..).mp hx.1 with hp | ⟨i,rfl⟩
  · rcases half_pos_or_simple Q K d hp with hp' | ⟨i,hi,hd,rfl,he⟩
    · rw [half_pos Q K d hp'.2, half_pos Q K d hp.2, partial_invol]
    · rw [he, half_negative Q K d hi, ite_eq_left hd]
  · have hi := allowed_neg_index Q hx
    by_cases hd : Q.chi.colour i = d
    · rw [half_negative Q K d hi, ite_eq_left hd, half_simple Q K d hi hd]
    · rw [half_negative Q K d hi, ite_eq_right hd, half_negative Q K d hi, ite_eq_right hd]

theorem half_away (K : Finset Q.B) {d : Bool} {i : Q.B} (hd : Q.chi.colour i ≠ d)
    (x : Label Q) : halfTurn Q K d x i = x i := by
  unfold halfTurn
  split
  · rfl
  · rw [partial_coordinate, colour_coeff_away Q d i hd, ite_self]

theorem coeff_nonneg_away {K : Finset Q.B} {y : Label Q} (hy : Allowed Q K y)
    {i : Q.B} (hne : y ≠ -simpleRoot i) : 0 ≤ y i := by
  rcases (mem_aPos ..).mp hy.1 with hp | ⟨j,rfl⟩
  · exact hp.2 i
  · have hij : i ≠ j := fun e => hne (e ▸ rfl)
    simp [simpleRoot, hij]

theorem half_link_simple {K : Finset Q.B} {d : Bool} {i : Q.B} (hi : i ∈ K) (hd : Q.chi.colour i = d)
    {y : Label Q} (hy : Allowed Q K y) (hp : IsNonneg y) (hne : simpleRoot i ≠ y)
    (h : 0 ≤ euler Q d (simpleRoot i) y) : Linked Q (-simpleRoot i) (halfTurn Q K d y) := by
  rw [linked_negative]
  have hy' := half_allowed Q d hy
  have hne' : halfTurn Q K d y ≠ -simpleRoot i := by
    intro e
    have he := congrArg (halfTurn Q K d) e
    rw [half_invol Q d hy, half_negative Q K d hi, ite_eq_left hd] at he
    exact hne he.symm
  apply le_antisymm _ (coeff_nonneg_away Q hy' hne')
  rw [euler_simple, ite_eq_left hd] at h
  rwa [half_pos Q K d hp, partial_coordinate, ite_eq_left hi, ← neg_nonneg]

theorem half_link_negative {K : Finset Q.B} {d : Bool} {i : Q.B} (hi : i ∈ K)
    {y : Label Q} (hy : Allowed Q K y) (hy0 : y i = 0) :
    Linked Q (halfTurn Q K d (-simpleRoot i)) (halfTurn Q K d y) := by
  rw [half_negative Q K d hi]
  by_cases hd : Q.chi.colour i = d
  · rw [ite_eq_left hd]
    have hy' := half_allowed Q d hy
    rcases (mem_aPos ..).mp hy'.1 with hp | ⟨j,hj⟩
    · apply (linked_positive Q (simple_positive Q i).2 hp.2).mpr
      intro b
      rw [euler_simple]
      by_cases he : b = d
      · subst b
        rw [ite_eq_left hd, ← partial_coordinate Q K d i (halfTurn Q K d y) |>.trans (ite_eq_left hi)]
        rw [← half_pos Q K d hp.2, half_invol Q d hy, hy0, neg_zero]
      · rw [ite_eq_right (fun h => he (h.symm.trans hd))]
        exact hp.2 i
    · rw [hj, linked_comm, linked_negative]
      have hji : j ≠ i := by
        rintro rfl
        have hb := congrArg (halfTurn Q K d) hj
        rw [half_invol Q d hy, half_negative Q K d hi, ite_eq_left hd] at hb
        simp [hb,simpleRoot] at hy0
      simp [simpleRoot, hji]
  · rw [ite_eq_right hd, linked_negative, half_away Q K hd, hy0]

theorem half_link_forward {K : Finset Q.B} (d : Bool) {x y : Label Q}
    (hx : Allowed Q K x) (hy : Allowed Q K y) (hne : x ≠ y) (h : Linked Q x y) :
    Linked Q (halfTurn Q K d x) (halfTurn Q K d y) := by
  rcases h with ⟨px,py,ineq⟩ | ⟨i,rfl,hy0⟩ | ⟨j,rfl,hx0⟩
  · rcases half_pos_or_simple Q K d ⟨apos_root Q hx.1,px⟩ with hx' | ⟨i,hi,hd,rfl,he⟩
    · rcases half_pos_or_simple Q K d ⟨apos_root Q hy.1,py⟩ with hy' | ⟨j,hj,hd,rfl,he⟩
      · apply (linked_positive Q hx'.2 hy'.2).mpr
        rw [half_pos Q K d px, half_pos Q K d py]
        intro b
        by_cases hb : b = d
        · subst b
          rw [supported_pair_turn Q K d hx.2 hy.2, ← euler_swap Q d y x]
          exact ineq _
        · have hd : b = !d := by cases b <;> cases d <;> simp_all
          rw [hd, euler_swap, supported_pair_turn Q K d hy.2 hx.2]
          exact ineq _
      · rw [he, linked_comm]
        apply half_link_simple Q hj hd hx px (Ne.symm hne)
        rw [← euler_swap Q d]
        exact ineq _
    · rw [he]
      exact half_link_simple Q hi hd hy py hne (ineq d)
  · exact half_link_negative Q (allowed_neg_index Q hx) hy hy0
  · exact (linked_comm Q _ _).mpr (half_link_negative Q (allowed_neg_index Q hy) hx hx0)

theorem half_inj {K : Finset Q.B} (d : Bool) {x y : Label Q}
    (hx : Allowed Q K x) (hy : Allowed Q K y) (h : halfTurn Q K d x = halfTurn Q K d y) : x = y := by
  have e := congrArg (halfTurn Q K d) h
  rwa [half_invol Q d hx, half_invol Q d hy] at e

theorem half_link {K : Finset Q.B} (d : Bool) {x y : Label Q}
    (hx : Allowed Q K x) (hy : Allowed Q K y) (hne : x ≠ y) :
    Linked Q (halfTurn Q K d x) (halfTurn Q K d y) ↔ Linked Q x y := by
  constructor
  · intro h
    have h' := half_link_forward Q d (half_allowed Q d hx) (half_allowed Q d hy)
      (fun e => hne (half_inj Q d hx hy e)) h
    rwa [half_invol Q d hx, half_invol Q d hy] at h'
  · exact half_link_forward Q d hx hy hne

noncomputable def doubleTurn (K : Finset Q.B) (x : Label Q) :=
  halfTurn Q K true (halfTurn Q K false x)

theorem double_allowed {K : Finset Q.B} {x : Label Q} (hx : Allowed Q K x) :
    Allowed Q K (doubleTurn Q K x) := half_allowed Q true (half_allowed Q false hx)

theorem turns_allowed {K : Finset Q.B} {x : Label Q} (hx : Allowed Q K x) (n : ℕ) :
    Allowed Q K ((doubleTurn Q K)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact double_allowed Q ih

theorem double_linear {K : Finset Q.B} {x : Label Q} (hx : x ∈ positiveRoots Q.cs)
    (hd : IsNonneg (doubleTurn Q K x)) :
    doubleTurn Q K x = grp Q (partialProd Q K true * partialProd Q K false) x := by
  unfold doubleTurn at *
  rcases half_pos_or_simple Q K false hx with hp | ⟨i,hi,hc,_,he⟩
  · rw [half_pos Q K true hp.2, half_pos Q K false hx.2, grp_mul]
  · rw [he, half_negative Q K true hi, ite_eq_right (by simp [hc])] at hd
    exact (nonneg_ne_neg Q hd i rfl).elim

theorem partial_fixed_zero (K : Finset Q.B) {x : Label Q} (hs : Supported Q K x)
    (hf : grp Q (partialProd Q K true * partialProd Q K false) x = x) : x = 0 := by
  have eq := congrArg (grp Q (partialProd Q K true)) hf
  rw [grp_mul, partial_invol] at eq
  have orth (i : Q.B) (hi : i ∈ K) : form Q (simpleRoot i) x = 0 := by
    have ev := congrArg (fun z : Label Q => z i) eq
    change (grp Q (partialProd Q K false) x) i = (grp Q (partialProd Q K true) x) i at ev
    rw [partial_coordinate, partial_coordinate, ite_eq_left hi, ite_eq_left hi] at ev
    have hsimp : (grp Q (Q.cs.simple i) x) i = x i := by
      cases hd : Q.chi.colour i
      · rwa [colour_coeff_at Q false i hd, colour_coeff_away Q true i (by simp [hd])] at ev
      · rw [colour_coeff_at Q true i hd, colour_coeff_away Q false i (by simp [hd])] at ev
        exact ev.symm
    rw [simple_action] at hsimp
    simp [simpleRoot] at hsimp
    exact hsimp
  by_contra hn
  have heq : x = ∑ j, x j • simpleRoot j := by ext j; simp [simpleRoot]
  have hh : form Q x x = 0 := calc
    _ = form Q (∑ j, x j • simpleRoot j) x := congrArg (fun z => form Q z x) heq
    _ = 0 := by
      simp only [form, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ K
      · exact mul_eq_zero_of_right _ (orth i hi)
      · rw [hs i hi, zero_mul]
  exact (F16.Glue.geometricForm_pos Q.cs x hn).ne' hh

theorem rotate_to_negative {K : Finset Q.B} {x : Label Q} (hx : Allowed Q K x) :
    ∃ n i, (doubleTurn Q K)^[n] x = -simpleRoot i := by
  classical
  by_contra! hn
  let c := partialProd Q K true * partialProd Q K false
  have pos (n : ℕ) : (doubleTurn Q K)^[n] x ∈ positiveRoots Q.cs := by
    rcases (mem_aPos ..).mp (turns_allowed Q hx n).1 with hp | ⟨i,he⟩
    · exact hp
    · exact (hn n i he).elim
  have lin (n : ℕ) : (doubleTurn Q K)^[n] x = grp Q (c^n) x := by
    induction n with
    | zero => simp [grp_one]
    | succ n ih =>
      have h := (pos (n+1)).2
      rw [Function.iterate_succ_apply'] at h ⊢
      rw [double_linear Q (pos n) h, ih, pow_succ']
      exact (grp_mul Q c (c^n) x).symm
  let t : ℕ → Label Q := fun n => grp Q (c^n) x
  let v := ∑ k ∈ Finset.range (orderOf c), t k
  have atSum (S : Finset ℕ) (i : Q.B) : (∑ j ∈ S, t j) i = ∑ j ∈ S, t j i := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp [hj]
  have hv : Supported Q K v := by
    intro i hi
    rw [show v i = _ from atSum _ i]
    exact Finset.sum_eq_zero fun k _ => (lin k ▸ (turns_allowed Q hx k).2) i hi
  have step (n : ℕ) : grp Q c (t n) = t (n+1) := by simp only [t,pow_succ',grp_mul]
  have hfix : grp Q c v = v := by
    dsimp only [v]
    rw [map_sum]
    simp_rw [step]
    have h1 := Finset.sum_range_succ' t (orderOf c)
    have h2 := Finset.sum_range_succ t (orderOf c)
    have hz : t (orderOf c) = t 0 := by simp [t,pow_orderOf_eq_one]
    rw [hz] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have vz := partial_fixed_zero Q K hv hfix
  have hpos : 0 < orderOf c := orderOf_pos c
  have hnz : x ≠ 0 := by
    obtain ⟨w,i,he⟩ := apos_root Q hx.1
    change grp Q w (simpleRoot i) = x at he
    intro h
    have hzero : (simpleRoot i : Label Q) = 0 := grp_inj Q w (he.trans (h.trans (map_zero _).symm))
    have := congrArg (fun z : Label Q => z i) hzero
    simp [simpleRoot] at this
  apply hnz
  ext i
  have hval := congrArg (fun z : Label Q => z i) vz
  change v i = 0 at hval
  rw [show v i = _ from atSum _ i] at hval
  have hle : t 0 i ≤ ∑ j ∈ Finset.range (orderOf c), t j i :=
    Finset.single_le_sum (fun j _ => lin j ▸ (pos j).2 i) (Finset.mem_range.mpr hpos)
  rw [hval] at hle
  exact le_antisymm (by simpa [t,grp_one] using hle) ((pos 0).2 i)

theorem univ_turn {x : Label Q} (hx : x ∈ aPos Q.cs) : doubleTurn Q Finset.univ x = Rphi Q.chi x := by
  classical
  have prod (d : Bool) : partialProd Q Finset.univ d = Q.chi.prod d := rfl
  have allowed : Allowed Q Finset.univ x := ⟨hx,by simp [Supported]⟩
  unfold doubleTurn Rphi
  by_cases hw : ∃ i, Q.chi.colour i = false ∧ x = simpleRoot i
  · rw [ite_eq_left hw]
    obtain ⟨i,hi,rfl⟩ := hw
    rw [half_simple Q _ false (Finset.mem_univ _) hi, half_negative Q _ true (Finset.mem_univ _),
      ite_eq_right (by simp [hi])]
  · rw [ite_eq_right hw]
    by_cases hb : ∃ i, Q.chi.colour i = true ∧ x = -simpleRoot i
    · rw [ite_eq_left hb]
      obtain ⟨i,hi,rfl⟩ := hb
      rw [half_negative Q _ false (Finset.mem_univ _), ite_eq_right (by simp [hi]),
        half_negative Q _ true (Finset.mem_univ _), ite_eq_left hi, neg_neg]
    · rw [ite_eq_right hb]
      have hwhite : halfTurn Q Finset.univ false x = grp Q (Q.chi.prod false) x := by
        unfold halfTurn
        rw [ite_eq_right, prod]
        rintro ⟨i,hi,he⟩
        exact hb ⟨i,by simpa using hi,he⟩
      have hpos : halfTurn Q Finset.univ false x ∈ positiveRoots Q.cs := by
        rcases (mem_aPos ..).mp hx with hp | ⟨i,rfl⟩
        · rcases half_pos_or_simple Q Finset.univ false hp with h | ⟨i,_,hi,he,_⟩
          · exact h
          · exact (hw ⟨i,hi,he⟩).elim
        · have hi : Q.chi.colour i = false := by
            cases hd : Q.chi.colour i
            · rfl
            · exact (hb ⟨i,hd,rfl⟩).elim
          rw [half_negative Q _ false (Finset.mem_univ _), ite_eq_left hi]
          exact simple_positive Q i
      rw [half_pos Q _ true hpos.2, hwhite, prod]
      exact (grp_mul Q _ _ _).symm

theorem compat_iff_linked {x y : Label Q} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) (hne : x ≠ y) :
    Compat Q.chi x y ↔ Linked Q x y := by
  let f := doubleTurn Q Finset.univ
  have allow {a : Label Q} (h : a ∈ aPos Q.cs) : Allowed Q Finset.univ a := ⟨h,by simp [Supported]⟩
  have rotate {a : Label Q} (ha : a ∈ aPos Q.cs) (n : ℕ) : f^[n] a = (Rphi Q.chi)^[n] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact univ_turn Q (turns_allowed Q (allow ha) n).1
  have pair (n : ℕ) : f^[n] x ≠ f^[n] y ∧ (Linked Q (f^[n] x) (f^[n] y) ↔ Linked Q x y) := by
    induction n with
    | zero => exact ⟨hne,Iff.rfl⟩
    | succ n ih =>
      have ax := turns_allowed Q (allow hx) n
      have ay := turns_allowed Q (allow hy) n
      have ne := fun e => ih.1 (half_inj Q false ax ay e)
      have ax' := half_allowed Q false ax
      have ay' := half_allowed Q false ay
      simp only [Function.iterate_succ_apply']
      exact ⟨fun e => ne (half_inj Q true ax' ay' e), (half_link Q true ax' ay' ne).trans
        ((half_link Q false ax ay ih.1).trans ih.2)⟩
  constructor
  · rintro ⟨n,i,he,hj⟩
    rw [← rotate hx] at he
    rw [← rotate hy] at hj
    exact (pair n).2.mp (he ▸ (linked_negative Q i _).mpr hj)
  · intro h
    obtain ⟨n,i,he⟩ := rotate_to_negative Q (allow hx)
    have hv := (pair n).2.mpr h
    change f^[n] x = -simpleRoot i at he
    rw [he, linked_negative] at hv
    exact ⟨n,i,(rotate hx n).symm.trans he,by rwa [← rotate hy]⟩

def MaxFace (K : Finset Q.B) (C : Finset (Label Q)) : Prop :=
  (∀ x ∈ C, Allowed Q K x) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Linked Q x y) ∧
    ∀ x, Allowed Q K x → (∀ y ∈ C, x ≠ y → Linked Q x y) → x ∈ C

theorem gamma_spec (C : Finset (Label Q)) : C ∈ gammaC Q.chi ↔
    C ⊆ aPos Q.cs ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Compat Q.chi x y := by
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

theorem maxFace_of_cluster {C : Finset (Label Q)} (hc : IsCluster Q C) : MaxFace Q Finset.univ C := by
  classical
  obtain ⟨hC,hm⟩ := hc
  obtain ⟨hv,hpair⟩ := (gamma_spec Q C).mp hC
  refine ⟨fun x hh => ⟨hv hh, by simp [Supported]⟩, ?_, ?_⟩
  · intro x hx y hy hn
    exact (compat_iff_linked Q (hv hx) (hv hy) hn).mp (hpair x hx y hy hn)
  · intro x hx h
    have hi : insert x C ∈ gammaC Q.chi := by
      apply (gamma_spec Q _).mpr
      refine ⟨Finset.insert_subset hx.1 hv, ?_⟩
      intro a ha b hb hn
      rcases Finset.mem_insert.mp ha with rfl | hac
      · have hb' := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hn)
        exact (compat_iff_linked Q hx.1 (hv hb') hn).mpr (h b hb' hn)
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (compat_iff_linked Q (hv hac) hx.1 hn).mpr ((linked_comm Q _ _).mp (h a hac hn.symm))
        · exact hpair a hac b hb hn
    rw [hm _ hi (Finset.subset_insert ..)]
    exact Finset.mem_insert_self ..

theorem maxFace_half {K : Finset Q.B} {C : Finset (Label Q)} (h : MaxFace Q K C) (d : Bool) :
    MaxFace Q K (C.image (halfTurn Q K d)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact half_allowed Q d (h.1 x hx)
  · intro z hz t ht hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have hne : x ≠ y := fun e => hn (congrArg _ e)
    exact half_link_forward Q d (h.1 _ hx) (h.1 _ hy) hne (h.2.1 _ hx _ hy hne)
  · intro z hz hpair
    have hrev := half_allowed Q d hz
    refine Finset.mem_image.mpr ⟨halfTurn Q K d z, h.2.2 _ hrev ?_, half_invol Q d hz⟩
    intro y hy hn
    have hne : z ≠ halfTurn Q K d y := by
      intro he
      apply hn
      rw [he, half_invol Q d (h.1 _ hy)]
    have hh := half_link_forward Q d hz (half_allowed Q d (h.1 _ hy)) hne
      (hpair _ (Finset.mem_image_of_mem _ hy) hne)
    rwa [half_invol Q d (h.1 _ hy)] at hh

def FullRank (K : Finset Q.B) (C : Finset (Label Q)) : Prop :=
  C.card = K.card ∧ ∀ x, Supported Q K x → x ∈ Submodule.span ℝ (↑C : Set (Label Q))

theorem rank_before_half {K : Finset Q.B} {C : Finset (Label Q)} (h : MaxFace Q K C) (d : Bool)
    (pos : ∀ x ∈ C, IsNonneg x) (h' : FullRank Q K (C.image (halfTurn Q K d))) : FullRank Q K C := by
  classical
  have hc : (C.image (halfTurn Q K d)).card = C.card :=
    Finset.card_image_of_injOn (fun _ hx _ hy => half_inj Q d (h.1 _ hx) (h.1 _ hy))
  refine ⟨hc.symm.trans h'.1, ?_⟩
  intro x hx
  have sub : Submodule.span ℝ (↑(C.image (halfTurn Q K d)) : Set (Label Q)) ≤
      (Submodule.span ℝ (↑C : Set (Label Q))).comap (grp Q (partialProd Q K d)) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    change grp Q (partialProd Q K d) (halfTurn Q K d a) ∈ Submodule.span ℝ (↑C : Set (Label Q))
    rw [half_pos Q K d (pos _ ha), partial_invol]
    exact Submodule.subset_span ha
  have hh := sub (h'.2 _ (partial_support Q K d hx))
  change grp Q (partialProd Q K d) (grp Q (partialProd Q K d) x) ∈ Submodule.span ℝ (↑C : Set (Label Q)) at hh
  rwa [partial_invol] at hh

theorem rank_at_negative {K : Finset Q.B} {C : Finset (Label Q)} (h : MaxFace Q K C)
    {i : Q.B} (hm : -simpleRoot i ∈ C)
    (smaller : ∀ D, MaxFace Q (K.erase i) D → FullRank Q (K.erase i) D) : FullRank Q K C := by
  classical
  let D := C.erase (-simpleRoot i)
  have hi := allowed_neg_index Q (h.1 _ hm)
  have allowedD (y : Label Q) (hy : y ∈ D) : Allowed Q (K.erase i) y := by
    obtain ⟨hn,hy'⟩ := Finset.mem_erase.mp hy
    refine ⟨(h.1 _ hy').1, ?_⟩
    intro j hj
    by_cases he : j = i
    · subst j
      exact (linked_negative Q i y).mp (h.2.1 _ hm _ hy' hn.symm)
    · exact (h.1 _ hy').2 j (fun hk => hj (Finset.mem_erase.mpr ⟨he,hk⟩))
  have md : MaxFace Q (K.erase i) D := by
    refine ⟨allowedD, fun x hx y hy hn =>
      h.2.1 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hn, ?_⟩
    intro x hx hpair
    have zeroI := hx.2 i (Finset.notMem_erase i K)
    have hne : x ≠ -simpleRoot i := by
      intro he
      simp [he,simpleRoot] at zeroI
    have hxK : Allowed Q K x := ⟨hx.1,fun j hj => hx.2 j (fun he => hj (Finset.mem_of_mem_erase he))⟩
    apply Finset.mem_erase.mpr
    refine ⟨hne, h.2.2 x hxK ?_⟩
    intro y hy hxy
    by_cases he : y = -simpleRoot i
    · rw [he, linked_comm, linked_negative]
      exact zeroI
    · exact hpair y (Finset.mem_erase.mpr ⟨he,hy⟩) hxy
  obtain ⟨hcard,spanD⟩ := smaller D md
  refine ⟨?_,?_⟩
  · have h1 := Finset.card_erase_add_one hm
    have h2 := Finset.card_erase_add_one hi
    change (C.erase (-simpleRoot i)).card = (K.erase i).card at hcard
    omega
  · intro x hx
    let y := x - x i • simpleRoot i
    have hy : Supported Q (K.erase i) y := by
      intro j hj
      by_cases he : i = j
      · subst j; simp [y,simpleRoot]
      · have hjk : j ∉ K := fun hk => hj (Finset.mem_erase.mpr ⟨Ne.symm he,hk⟩)
        simp [y,simpleRoot,he,hx j hjk]
    have he : y ∈ Submodule.span ℝ (↑C : Set (Label Q)) :=
      (Submodule.span_mono (show (↑D : Set (Label Q)) ⊆ ↑C from fun _ hz => Finset.mem_of_mem_erase hz)) (spanD y hy)
    have hv : simpleRoot i ∈ Submodule.span ℝ (↑C : Set (Label Q)) := by
      simpa only [neg_neg] using (Submodule.span ℝ (↑C : Set (Label Q))).neg_mem (Submodule.subset_span hm)
    have had := (Submodule.span ℝ (↑C : Set (Label Q))).add_mem he
      ((Submodule.span ℝ (↑C : Set (Label Q))).smul_mem (x i) hv)
    simpa only [y,sub_add_cancel] using had

theorem maxFace_fullRank (K : Finset Q.B) (C : Finset (Label Q)) (hc : MaxFace Q K C) :
    FullRank Q K C := by
  classical
  induction n : K.card using Nat.strong_induction_on generalizing K C with
  | h n ih =>
    have rankNeg {D : Finset (Label Q)} (hd : MaxFace Q K D) {i} (hi : -simpleRoot i ∈ D) :
        FullRank Q K D := by
      apply rank_at_negative Q hd hi
      intro T hT
      exact ih (K.erase i).card (n ▸ Finset.card_erase_lt_of_mem (allowed_neg_index Q (hd.1 _ hi))) _ _ hT rfl
    by_contra nr
    have allpos {D : Finset (Label Q)} (hd : MaxFace Q K D) (hr : ¬FullRank Q K D) :
        ∀ x ∈ D, IsNonneg x := by
      intro x hx
      rcases (mem_aPos ..).mp (hd.1 x hx).1 with hp | ⟨i,rfl⟩
      · exact hp.2
      · exact (hr (rankNeg hd hx)).elim
    have badTurn {D : Finset (Label Q)} (d : Bool) (hd : MaxFace Q K D) (hr : ¬FullRank Q K D) :
        MaxFace Q K (D.image (halfTurn Q K d)) ∧ ¬FullRank Q K (D.image (halfTurn Q K d)) :=
      ⟨maxFace_half Q hd d, fun h => hr (rank_before_half Q hd d (allpos hd hr) h)⟩
    have ex : C.Nonempty := by
      by_contra hempty
      have emp : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      subst C
      have ke : K = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have ha : Allowed Q K (-simpleRoot i) :=
          ⟨(mem_aPos ..).mpr (Or.inr ⟨i,rfl⟩),fun j hj => by
            have he : j ≠ i := fun e => hj (e ▸ hi)
            simp [simpleRoot,he]⟩
        exact Finset.notMem_empty _ (hc.2.2 _ ha (by simp))
      subst K
      apply nr
      refine ⟨rfl,fun x hx => ?_⟩
      have hz : x = 0 := by ext i; exact hx i (Finset.notMem_empty i)
      rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨a,ha⟩ := ex
    obtain ⟨k,i,he⟩ := rotate_to_negative Q (hc.1 a ha)
    have badOrbit (b : ℕ) : ∃ D, MaxFace Q K D ∧ ¬FullRank Q K D ∧ (doubleTurn Q K)^[b] a ∈ D := by
      induction b with
      | zero => exact ⟨C,hc,nr,ha⟩
      | succ b h =>
        obtain ⟨D,hd,hr,hm⟩ := h
        obtain ⟨hw,rw'⟩ := badTurn false hd hr
        obtain ⟨hb,rb⟩ := badTurn true hw rw'
        exact ⟨_,hb,rb,by rw [Function.iterate_succ_apply']; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm)⟩
    obtain ⟨D,hd,hr,hm⟩ := badOrbit k
    exact hr (rankNeg hd (he ▸ hm))

theorem clusterBases (Q : CoxFactor) : ClusterBases Q := by
  classical
  intro C hc
  obtain ⟨hcard,hspan⟩ := maxFace_fullRank Q Finset.univ C (maxFace_of_cluster Q hc)
  let v : (↑C) → Label Q := Subtype.val
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    have hr : Set.range v = (↑C : Set (Label Q)) := Subtype.range_coe
    rw [hr]
    exact hspan x (by simp [Supported])
  have hsize : Fintype.card (↑C) = Module.finrank ℝ (Label Q) := by
    simpa [Label, Module.finrank_finsupp_self] using hcard
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v hv.ge hsize, fun i => by simp [v]⟩

def FaceOn (K : Finset Q.B) (S : Finset (Label Q)) : Prop :=
  (∀ a ∈ S, Allowed Q K a) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Linked Q a b)

theorem face_half {K : Finset Q.B} {S : Finset (Label Q)} (h : FaceOn Q K S) (d : Bool) :
    FaceOn Q K (S.image (halfTurn Q K d)) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact half_allowed Q d (h.1 x hx)
  · intro z hz t ht hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have hne : x ≠ y := fun e => hn (congrArg _ e)
    exact half_link_forward Q d (h.1 _ hx) (h.1 _ hy) hne (h.2 _ hx _ hy hne)

noncomputable def negCoords (d : Bool) (x : Label Q) : Label Q :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm fun i => if Q.chi.colour i = d then 0 else min (x i) 0

theorem negCoords_apply (d : Bool) (x : Label Q) (i : Q.B) :
    negCoords Q d x i = if Q.chi.colour i = d then 0 else min (x i) 0 := by
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).apply_symm_apply
    (fun j => if Q.chi.colour j = d then 0 else min (x j) 0)) i

noncomputable def tropical (K : Finset Q.B) (d : Bool) (x : Label Q) : Label Q :=
  grp Q (partialProd Q K d) (x - negCoords Q d x) + negCoords Q d x

theorem negCoords_nonnegative (d : Bool) {x : Label Q} (h : IsNonneg x) : negCoords Q d x = 0 := by
  ext i
  simp [negCoords_apply, min_eq_right (h i)]

theorem tropical_label {K : Finset Q.B} (d : Bool) {x : Label Q} (h : Allowed Q K x) :
    tropical Q K d x = halfTurn Q K d x := by
  rcases (mem_aPos ..).mp h.1 with hp | ⟨i,rfl⟩
  · rw [half_pos Q K d hp.2, tropical, negCoords_nonnegative Q d hp.2, sub_zero, add_zero]
  · rw [half_negative Q K d (allowed_neg_index Q h)]
    by_cases hd : Q.chi.colour i = d
    · have hz : negCoords Q d (-simpleRoot i) = 0 := by
        ext j
        by_cases hij : i = j
        · subst j; simp [negCoords_apply, hd]
        · simp [negCoords_apply, simpleRoot, hij]
      rw [tropical, hz, sub_zero, add_zero, map_neg, ite_eq_left hd]
      have hh := half_simple Q K d (allowed_neg_index Q h) hd
      rw [half_pos Q K d (simple_positive Q i).2] at hh
      rw [hh, neg_neg]
    · have hz : negCoords Q d (-simpleRoot i) = -simpleRoot i := by
        ext j
        by_cases hij : i = j
        · subst j; simp [negCoords_apply, hd, simpleRoot]
        · simp [negCoords_apply, simpleRoot, hij]
      rw [tropical, hz, sub_self, map_zero, zero_add, ite_eq_right hd]

theorem coeff_sum {ι : Type*} (S : Finset ι) (z : ι → Label Q) (i : Q.B) :
    (∑ a ∈ S, z a) i = ∑ a ∈ S, z a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,ih]

theorem negCoords_sum {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    (t : Label Q → ℝ) (ht : ∀ a ∈ S, 0 ≤ t a) :
    negCoords Q d (∑ a ∈ S, t a • a) = ∑ a ∈ S, t a • negCoords Q d a := by
  classical
  ext i
  simp only [negCoords_apply, coeff_sum, Finsupp.smul_apply, smul_eq_mul]
  by_cases hd : Q.chi.colour i = d
  · simp [hd]
  · simp only [hd, ite_false]
    by_cases hn : -simpleRoot i ∈ S
    · have hle (a) (ha : a ∈ S) : a i ≤ 0 := by
        by_cases eq : -simpleRoot i = a
        · rw [← eq]; simp [simpleRoot]
        · exact le_of_eq ((linked_negative Q i _).mp (hs.2 _ hn _ ha eq))
      rw [min_eq_left (Finset.sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (ht a ha) (hle a ha))]
      exact Finset.sum_congr rfl fun a ha => by rw [min_eq_left (hle a ha)]
    · have hnn (a) (ha : a ∈ S) : 0 ≤ a i :=
        coeff_nonneg_away Q (hs.1 a ha) (fun eq => hn (eq ▸ ha))
      rw [min_eq_right (Finset.sum_nonneg fun a ha => mul_nonneg (ht a ha) (hnn a ha))]
      symm
      exact Finset.sum_eq_zero fun a ha => by rw [min_eq_right (hnn a ha),mul_zero]

theorem tropical_sum {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    (t : Label Q → ℝ) (ht : ∀ a ∈ S, 0 ≤ t a) :
    tropical Q K d (∑ a ∈ S, t a • a) = ∑ a ∈ S, t a • halfTurn Q K d a := by
  unfold tropical
  rw [negCoords_sum Q hs d t ht, ← Finset.sum_sub_distrib, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← smul_sub, map_smul, ← smul_add]
  exact congrArg _ (tropical_label Q d (hs.1 a ha))

def ConePoint (S : Finset (Label Q)) (x : Label Q) : Prop :=
  ∃ t : Label Q → ℝ, (∀ a ∈ S, 0 ≤ t a) ∧ x = ∑ a ∈ S, t a • a

theorem conePoint_half {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    {x : Label Q} (hx : Allowed Q K x) (hc : ConePoint Q S x) :
    ConePoint Q (S.image (halfTurn Q K d)) (halfTurn Q K d x) := by
  classical
  obtain ⟨t,ht,he⟩ := hc
  refine ⟨fun a => t (halfTurn Q K d a), ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    simpa only [half_invol Q d (hs.1 _ hb)] using ht b hb
  · rw [← tropical_label Q d hx, he, tropical_sum Q hs d t ht, Finset.sum_image]
    · exact Finset.sum_congr rfl fun a ha => by simp only [half_invol Q d (hs.1 _ ha)]
    · intro a ha b hb he
      exact half_inj Q d (hs.1 _ ha) (hs.1 _ hb) he

theorem root_in_cone {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S)
    {x : Label Q} (hx : Allowed Q K x) (hc : ConePoint Q S x) : x ∈ S := by
  classical
  by_contra hm
  obtain ⟨n,i,he⟩ := rotate_to_negative Q hx
  have advance (d : Bool) {T : Finset (Label Q)} (hT : FaceOn Q K T) {y : Label Q}
      (hy : Allowed Q K y) (hcT : ConePoint Q T y) (hn : y ∉ T) :
      FaceOn Q K (T.image (halfTurn Q K d)) ∧ ConePoint Q (T.image (halfTurn Q K d)) (halfTurn Q K d y) ∧
        halfTurn Q K d y ∉ T.image (halfTurn Q K d) := by
    refine ⟨face_half Q hT d,conePoint_half Q hT d hy hcT, ?_⟩
    intro he
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp he
    exact hn (half_inj Q d (hT.1 _ hb) hy eq ▸ hb)
  have orb (k : ℕ) : ∃ T, FaceOn Q K T ∧ ConePoint Q T ((doubleTurn Q K)^[k] x) ∧ (doubleTurn Q K)^[k] x ∉ T := by
    induction k with
    | zero => exact ⟨S,hs,hc,hm⟩
    | succ k ih =>
      obtain ⟨T,hT,hp,hn⟩ := ih
      have ha := turns_allowed Q hx k
      obtain ⟨hD,hd,hdn⟩ := advance false hT ha hp hn
      rw [Function.iterate_succ_apply']
      exact ⟨_,advance true hD (half_allowed Q false ha) hd hdn⟩
  obtain ⟨T,hT,hp,hn⟩ := orb n
  rw [he] at hp hn
  obtain ⟨t,ht,htot⟩ := hp
  have hz := congrArg (fun z : Label Q => z i) htot
  change (-simpleRoot i : Label Q) i = (∑ a ∈ T, t a • a) i at hz
  rw [coeff_sum] at hz
  have hnn : 0 ≤ ∑ a ∈ T, (t a • a) i :=
    Finset.sum_nonneg fun a ha => mul_nonneg (ht a ha) (coeff_nonneg_away Q (hT.1 _ ha) (fun e => hn (e ▸ ha)))
  rw [← hz] at hnn
  norm_num [simpleRoot] at hnn

/-- A compatible sum in which the distinguished label occurs with positive weight. -/
def UsesLabel (S : Finset (Label Q)) (a x : Label Q) : Prop :=
  a ∈ S ∧ ∃ t : Label Q → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ 0 < t a ∧ x = ∑ b ∈ S, t b • b

theorem cone_tropical {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    {x : Label Q} (hc : ConePoint Q S x) :
    ConePoint Q (S.image (halfTurn Q K d)) (tropical Q K d x) := by
  classical
  obtain ⟨t,ht,he⟩ := hc
  refine ⟨fun a => t (halfTurn Q K d a), ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    simpa only [half_invol Q d (hs.1 _ hb)] using ht b hb
  · rw [he, tropical_sum Q hs d t ht, Finset.sum_image (fun a ha b hb e => half_inj Q d (hs.1 a ha) (hs.1 b hb) e)]
    exact Finset.sum_congr rfl fun a ha => by simp only [half_invol Q d (hs.1 _ ha)]

theorem uses_tropical {K : Finset Q.B} {S : Finset (Label Q)} (hs : FaceOn Q K S) (d : Bool)
    {a x : Label Q} (h : UsesLabel Q S a x) :
    UsesLabel Q (S.image (halfTurn Q K d)) (halfTurn Q K d a) (tropical Q K d x) := by
  classical
  obtain ⟨ha,t,ht,htpos,he⟩ := h
  refine ⟨Finset.mem_image_of_mem _ ha, fun b => t (halfTurn Q K d b), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    simpa only [half_invol Q d (hs.1 _ hb)] using ht b hb
  · simpa only [half_invol Q d (hs.1 _ ha)] using htpos
  · rw [he,tropical_sum Q hs d t ht, Finset.sum_image (fun a ha b hb e => half_inj Q d (hs.1 a ha) (hs.1 b hb) e)]
    exact Finset.sum_congr rfl fun b hb => by simp only [half_invol Q d (hs.1 _ hb)]

theorem support_in_other_cone {K : Finset Q.B} {S T : Finset (Label Q)}
    (hs : FaceOn Q K S) (ht : FaceOn Q K T) {a x : Label Q}
    (h : UsesLabel Q S a x) (hc : ConePoint Q T x) : a ∈ T := by
  classical
  by_contra hm
  let bad (z : Label Q) := ∃ (S T : Finset (Label Q)) (v : Label Q),
    FaceOn Q K S ∧ FaceOn Q K T ∧ UsesLabel Q S z v ∧ ConePoint Q T v ∧ z ∉ T
  have step (d : Bool) (z : Label Q) (hb : bad z) : bad (halfTurn Q K d z) := by
    obtain ⟨S,T,v,hS,hT,hu,hp,hn⟩ := hb
    refine ⟨_,_,_,face_half Q hS d,face_half Q hT d,uses_tropical Q hS d hu,cone_tropical Q hT d hp,?_⟩
    intro mem
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp mem
    exact hn (half_inj Q d (hT.1 _ hb) (hS.1 _ hu.1) he ▸ hb)
  have orb (n : ℕ) : bad ((doubleTurn Q K)^[n] a) := by
    induction n with
    | zero => exact ⟨S,T,x,hs,ht,h,hc,hm⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact step true _ (step false _ ih)
  obtain ⟨n,i,he⟩ := rotate_to_negative Q (hs.1 _ h.1)
  obtain ⟨U,V,v,hU,hV,hu,hv,hn⟩ := (he ▸ orb n : bad (-simpleRoot i))
  obtain ⟨hi,c,hc0,hcp,ec⟩ := hu
  obtain ⟨p,hp0,ep⟩ := hv
  have h1 : v i = -c (-simpleRoot i) := by
    rw [ec,coeff_sum,Finset.sum_eq_single (-simpleRoot i)]
    · simp [simpleRoot]
    · intro b hb hbi
      simp [((linked_negative Q i b).mp (hU.2 _ hi b hb hbi.symm))]
    · exact fun hni => (hni hi).elim
  have h2 : 0 ≤ v i := by
    rw [ep,coeff_sum]
    exact Finset.sum_nonneg fun b hb => mul_nonneg (hp0 b hb) (coeff_nonneg_away Q (hV.1 _ hb) (fun e => hn (e ▸ hb)))
  linarith

theorem tropical_invol (K : Finset Q.B) (d : Bool) (x : Label Q) :
    tropical Q K d (tropical Q K d x) = x := by
  have hn : negCoords Q d (tropical Q K d x) = negCoords Q d x := by
    ext i
    rw [negCoords_apply,negCoords_apply]
    by_cases hi : Q.chi.colour i = d
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      have h : tropical Q K d x i = x i := by
        simp only [tropical,Finsupp.add_apply,partial_coordinate,colour_coeff_away Q d i hi,ite_self,Finsupp.sub_apply]
        ring
      rw [h]
  change grp Q (partialProd Q K d) (tropical Q K d x - negCoords Q d (tropical Q K d x)) + negCoords Q d (tropical Q K d x) = x
  rw [hn]
  simp only [tropical,add_sub_cancel_right,partial_invol,sub_add_cancel]

theorem tropical_supported {K : Finset Q.B} (d : Bool) {x : Label Q} (hx : Supported Q K x) :
    Supported Q K (tropical Q K d x) := by
  intro i hi
  simp only [tropical,Finsupp.add_apply,partial_coordinate,ite_eq_right hi,Finsupp.sub_apply,sub_add_cancel]
  exact hx i hi

theorem positiveOrbit_zero (K : Finset Q.B) (x : Label Q)
    (hp : ∀ n : ℕ, IsNonneg (grp Q ((partialProd Q K true * partialProd Q K false)^n) x))
    (hs : Supported Q K x) : x = 0 := by
  classical
  let c := partialProd Q K true * partialProd Q K false
  let t (n : ℕ) := grp Q (c^n) x
  let v := ∑ j ∈ Finset.range (orderOf c), t j
  have hs' (n : ℕ) : Supported Q K (t n) := by
    induction n with
    | zero => simpa [t,grp_one] using hs
    | succ n ih =>
      have e : t (n+1) = grp Q (partialProd Q K true) (grp Q (partialProd Q K false) (t n)) := by
        simp only [t,pow_succ',grp_mul,c]
      rw [e]
      exact partial_support Q K true (partial_support Q K false ih)
  have hv : Supported Q K v := by
    intro i hi
    rw [show v i = _ from coeff_sum Q _ _ i]
    exact Finset.sum_eq_zero fun j _ => hs' j i hi
  have step (n : ℕ) : grp Q c (t n) = t (n+1) := by simp only [t,pow_succ',grp_mul]
  have hf : grp Q c v = v := by
    dsimp only [v]
    rw [map_sum]
    simp_rw [step]
    have h1 := Finset.sum_range_succ' t (orderOf c)
    have h2 := Finset.sum_range_succ t (orderOf c)
    rw [show t (orderOf c) = t 0 by simp [t,pow_orderOf_eq_one]] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have vz := partial_fixed_zero Q K hv hf
  ext i
  have hval := congrArg (fun z : Label Q => z i) vz
  change v i = 0 at hval
  rw [show v i = _ from coeff_sum Q _ _ i] at hval
  have hle : t 0 i ≤ ∑ j ∈ Finset.range (orderOf c), t j i :=
    Finset.single_le_sum (fun j _ => hp j i) (Finset.mem_range.mpr (orderOf_pos c))
  rw [hval] at hle
  exact le_antisymm (by simpa [t,grp_one] using hle) (by simpa [grp_one] using hp 0 i)

theorem coneCover (K : Finset Q.B) (x : Label Q) (hx : Supported Q K x) :
    ∃ S, FaceOn Q K S ∧ ConePoint Q S x := by
  classical
  induction n : K.card using Nat.strong_induction_on generalizing K x with
  | h n ih =>
    let covered (z : Label Q) := ∃ S, FaceOn Q K S ∧ ConePoint Q S z
    have zeroCovered : covered 0 := ⟨∅,⟨by simp,by simp⟩,0,by simp,by simp⟩
    have negCovered (z : Label Q) (hz : Supported Q K z) (i : Q.B) (hneg : z i < 0) : covered z := by
      have hi : i ∈ K := by by_contra hn; exact hneg.ne (hz i hn)
      let y := z - z i • simpleRoot i
      have hy : Supported Q (K.erase i) y := by
        intro j hj
        by_cases hij : i = j
        · subst j; simp [y,simpleRoot]
        · have hjk : j ∉ K := fun hk => hj (Finset.mem_erase.mpr ⟨Ne.symm hij,hk⟩)
          simp [y,simpleRoot,hij,hz j hjk]
      obtain ⟨D,hD,t,ht,he⟩ := ih (K.erase i).card (by have hlt := Finset.card_erase_lt_of_mem hi; omega) _ _ hy rfl
      have hn : -simpleRoot i ∉ D := fun hb => Finset.notMem_erase i K (allowed_neg_index Q (hD.1 _ hb))
      have ha : Allowed Q K (-simpleRoot i) := ⟨(mem_aPos ..).mpr (Or.inr ⟨i,rfl⟩),
        fun j hj => by have hji : j ≠ i := fun e => hj (e ▸ hi); simp [simpleRoot,hji]⟩
      have face : FaceOn Q K (insert (-simpleRoot i) D) := by
        refine ⟨?_,?_⟩
        · intro a h
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact ha
          · exact ⟨(hD.1 _ h').1,fun j hj => (hD.1 _ h').2 j (fun he => hj (Finset.mem_of_mem_erase he))⟩
        · intro a h1 b h2 hab
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rw [linked_negative]
            exact (hD.1 _ ((Finset.mem_insert.mp h2).resolve_left hab.symm)).2 i (Finset.notMem_erase i K)
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · rw [linked_comm,linked_negative]
              exact (hD.1 _ h1').2 i (Finset.notMem_erase i K)
            · exact hD.2 _ h1' _ h2' hab
      refine ⟨_, face, fun a => if a = -simpleRoot i then -z i else t a, ?_, ?_⟩
      · intro a h
        rcases Finset.mem_insert.mp h with rfl | h'
        · simp [le_of_lt hneg]
        · simpa [show a ≠ -simpleRoot i from fun e => hn (e ▸ h')] using ht a h'
      · rw [Finset.sum_insert hn]
        simp only [ite_true,neg_smul,smul_neg,neg_neg]
        have eq : (∑ a ∈ D, (if a = -simpleRoot i then -z i else t a) • a) = y := by
          rw [he]
          apply Finset.sum_congr rfl
          intro a ha
          rw [ite_eq_right (show a ≠ -simpleRoot i from fun e => hn (e ▸ ha))]
        rw [eq]
        dsimp [y]
        abel
    change covered x
    apply Classical.byContradiction
    intro hbad
    have nonneg {z : Label Q} (hs : Supported Q K z) (hn : ¬covered z) : IsNonneg z :=
      fun i => le_of_not_gt (fun h => hn (negCovered z hs i h))
    have badNext (z : Label Q) (d : Bool) (hbad : ¬covered z) : ¬covered (tropical Q K d z) := by
      rintro ⟨S,hS,hc⟩
      have hh := cone_tropical Q hS d hc
      rw [tropical_invol] at hh
      exact hbad ⟨_,face_half Q hS d,hh⟩
    have aux (n : ℕ) : let z := grp Q ((partialProd Q K true * partialProd Q K false)^n) x
        Supported Q K z ∧ ¬covered z := by
      induction n with
      | zero => simpa [grp_one] using And.intro hx hbad
      | succ n ih =>
        let z := grp Q ((partialProd Q K true * partialProd Q K false)^n) x
        have hw := badNext z false ih.2
        have sw := tropical_supported Q false ih.1
        have hb := badNext _ true hw
        have sb := tropical_supported Q true sw
        have hlin {d : Bool} {w : Label Q} (hp : IsNonneg w) :
            tropical Q K d w = grp Q (partialProd Q K d) w := by
          rw [tropical,negCoords_nonnegative Q d hp,sub_zero,add_zero]
        have he : tropical Q K true (tropical Q K false z) =
            grp Q ((partialProd Q K true * partialProd Q K false)^(n+1)) x := by
          rw [hlin (nonneg sw hw), hlin (nonneg ih.1 ih.2), pow_succ',grp_mul,grp_mul]
        exact he ▸ And.intro sb hb
    exact hbad ((positiveOrbit_zero Q K x (fun n => nonneg (aux n).1 (aux n).2) hx) ▸ zeroCovered)

open Classical in
noncomputable def chambers : Finset (Finset (Label Q)) := (gammaC Q.chi).filter (IsCluster Q)

abbrev Chamber : Type := ↥(chambers Q)

theorem chamber_cluster (D : Chamber Q) : IsCluster Q D.val := by
  classical
  exact (Finset.mem_filter.mp D.prop).2

noncomputable def chartBasis (D : Chamber Q) : Module.Basis (↑D.val) ℝ (Label Q) :=
  Classical.choose (clusterBases Q D.val (chamber_cluster Q D))

theorem chart_ray (D : Chamber Q) (i : ↑D.val) : chartBasis Q D i = i.val :=
  Classical.choose_spec (clusterBases Q D.val (chamber_cluster Q D)) i

noncomputable def coord (D : Chamber Q) (a : Label Q) : Label Q →ₗ[ℝ] ℝ := by
  classical
  exact if h : a ∈ D.val then (chartBasis Q D).coord ⟨a,h⟩ else 0

theorem coord_basis (D : Chamber Q) {a : Label Q} (ha : a ∈ D.val) {b : Label Q} (hb : b ∈ D.val) :
    coord Q D a b = if a = b then 1 else 0 := by
  classical
  rw [coord, dite_eq_left ha]
  change (chartBasis Q D).coord ⟨a,ha⟩ (⟨b,hb⟩ : ↑D.val).val = _
  conv_lhs => arg 2; rw [← chart_ray]
  by_cases he : a = b
  · subst b; simp
  · have hh : (⟨b,hb⟩ : ↑D.val) ≠ ⟨a,ha⟩ := fun h => he (congrArg Subtype.val h).symm
    simp [he,Ne.symm hh,Module.Basis.coord_apply]

theorem expand_chart (D : Chamber Q) (x : Label Q) : ∑ a ∈ D.val, coord Q D a x • a = x := by
  classical
  have e := (chartBasis Q D).sum_repr x
  rw [← Finset.sum_attach]
  convert e using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [coord,dite_eq_left a.prop,chart_ray]
  rfl

theorem chamber_face (D : Chamber Q) : FaceOn Q Finset.univ D.val := by
  have h := maxFace_of_cluster Q (chamber_cluster Q D)
  exact ⟨h.1,h.2.1⟩

theorem chamber_cover (x : Label Q) : ∃ D : Chamber Q, ∀ a ∈ D.val, 0 ≤ coord Q D a x := by
  classical
  obtain ⟨S,hS,t,ht,he⟩ := coneCover Q Finset.univ x (by simp [Supported])
  have hg : S ∈ gammaC Q.chi := by
    apply (gamma_spec Q S).mpr
    refine ⟨fun _ ha => (hS.1 _ ha).1, ?_⟩
    intro a ha b hb hn
    exact (compat_iff_linked Q (hS.1 _ ha).1 (hS.1 _ hb).1 hn).mpr (hS.2 _ ha _ hb hn)
  obtain ⟨C,hC,hsC⟩ := extend_to_cluster Q hg
  let D : Chamber Q := ⟨C,Finset.mem_filter.mpr ⟨hC.1,hC⟩⟩
  refine ⟨D,?_⟩
  intro a ha
  rw [he,map_sum]
  apply Finset.sum_nonneg
  intro b hb
  rw [map_smul, coord_basis Q D ha (hsC hb), smul_eq_mul]
  exact mul_nonneg (ht _ hb) (by split <;> norm_num)

theorem chamber_detect (D : Chamber Q) {v : Label Q} (hv : v ∈ aPos Q.cs)
    (hc : ∀ a ∈ D.val, 0 ≤ coord Q D a v) : v ∈ D.val :=
  root_in_cone Q (chamber_face Q D) ⟨hv,by simp [Supported]⟩
    ⟨fun a => coord Q D a v,hc,(expand_chart Q D v).symm⟩

theorem chamber_common (C D : Chamber Q) (x : Label Q)
    (hc : ∀ a ∈ C.val, 0 ≤ coord Q C a x) (hd : ∀ a ∈ D.val, 0 ≤ coord Q D a x)
    {w : Label Q} (hw : w ∈ C.val) (hp : 0 < coord Q C w x) : w ∈ D.val :=
  support_in_other_cone Q (chamber_face Q C) (chamber_face Q D)
    ⟨hw,fun a => coord Q C a x,hc,hp,(expand_chart Q C x).symm⟩
    ⟨fun a => coord Q D a x,hd,(expand_chart Q D x).symm⟩

theorem exists_pos_avoiding {I : Type*} (T : Finset I) (C : Chamber Q)
    (f : I → Label Q →ₗ[ℝ] ℝ) :
    ∃ x : Label Q, (∀ a ∈ C.val, 0 < coord Q C a x) ∧
      ∀ i ∈ T, (∃ y, f i y ≠ 0) → f i x ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∑ a ∈ C.val, a, ?_,by simp⟩
    intro a ha
    rw [map_sum,Finset.sum_eq_single a]
    · simp [coord_basis Q C ha ha]
    · intro b hb hba
      simp [coord_basis Q C ha hb,Ne.symm hba]
    · exact fun h => (h ha).elim
  | insert i T hi ih =>
    obtain ⟨x,hx,hold⟩ := ih
    by_cases hnon : ∃ y, f i y ≠ 0
    · obtain ⟨y,hy⟩ := hnon
      have hex : ∃ a ∈ C.val, f i a ≠ 0 := by
        by_contra! allz
        apply hy
        rw [← expand_chart Q C y, map_sum]
        exact Finset.sum_eq_zero fun a ha => by rw [map_smul,allz a ha,smul_zero]
      obtain ⟨a,ha,hn⟩ := hex
      let bad := (insert i T).image fun j => -f j x / f j a
      let t := |bad.max' ((Finset.insert_nonempty i T).image _)| + 1
      have ht : 0 < t := by dsimp [t]; positivity
      have havoid (j : I) (hj : j ∈ insert i T) :
          -f j x / f j a < t := by
        let m := bad.max' ((Finset.insert_nonempty i T).image _)
        have hm : -f j x / f j a ≤ m :=
          Finset.le_max' bad _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
        have ht' := le_abs_self m
        change _ < |m| + 1
        linarith
      refine ⟨x + t • a, ?_, ?_⟩
      · intro b hb
        rw [map_add,map_smul,coord_basis Q C hb ha,smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (hx b hb) (mul_nonneg ht.le (by split <;> norm_num))
      · intro j hj hnon
        rw [map_add,map_smul,smul_eq_mul]
        by_cases h0 : f j a = 0
        · rw [h0,mul_zero,add_zero]
          exact hold j ((Finset.mem_insert.mp hj).resolve_left (fun h => hn (h ▸ h0))) hnon
        · intro eqn
          have he : -f j x / f j a = t := (div_eq_iff h0).mpr (by linarith)
          exact (havoid j hj).ne he
    · refine ⟨x,hx,?_⟩
      intro j hj hnon'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hnon hnon').elim
      · exact hold _ hj hnon'

def InGeneralPosition (x v : Label Q) : Prop :=
  (∀ D : Chamber Q, ∀ a ∈ D.val, coord Q D a x ≠ 0) ∧
  ∀ D : Chamber Q, ∀ a ∈ D.val, ∀ b ∈ D.val, a ≠ b → coord Q D a v ≠ 0 →
    coord Q D a v * coord Q D b x ≠ coord Q D b v * coord Q D a x

theorem generic_start (C : Chamber Q) (v : Label Q) :
    ∃ x, (∀ a ∈ C.val, 0 < coord Q C a x) ∧ InGeneralPosition Q x v := by
  classical
  let P := (D : Chamber Q) × (↑D.val × ↑D.val)
  let f : P → Label Q →ₗ[ℝ] ℝ := fun p =>
    if p.2.1 = p.2.2 then coord Q p.1 p.2.1 else
      (coord Q p.1 p.2.1 v) • coord Q p.1 p.2.2 - (coord Q p.1 p.2.2 v) • coord Q p.1 p.2.1
  obtain ⟨x,hpos,hgen⟩ := exists_pos_avoiding Q (Finset.univ : Finset P) C f
  refine ⟨x,hpos,?_,?_⟩
  · intro D a ha
    let A : ↑D.val := ⟨a,ha⟩
    have h := hgen ⟨D,A,A⟩ (Finset.mem_univ _) ⟨a,by simp [f,A,coord_basis Q D ha ha]⟩
    simpa [f,A] using h
  · intro D a ha b hb hn hv
    let A : ↑D.val := ⟨a,ha⟩
    let B : ↑D.val := ⟨b,hb⟩
    have ne : A ≠ B := fun e => hn (congrArg Subtype.val e)
    have h := hgen ⟨D,A,B⟩ (Finset.mem_univ _) ⟨b,by
      simpa [f,ne,A,B,LinearMap.smul_apply,smul_eq_mul,coord_basis Q D ha hb,coord_basis Q D hb hb,hn] using hv⟩
    simpa only [f,ite_eq_right ne,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_ne_zero] using h

noncomputable def hitTime (x v : Label Q) (D : Chamber Q) (a : Label Q) : ℝ :=
  -coord Q D a x / coord Q D a v

noncomputable def times (x v : Label Q) : Finset ℝ :=
  Finset.univ.biUnion fun D : Chamber Q => D.val.image (hitTime Q x v D)

theorem mem_times (x v : Label Q) (D : Chamber Q) {a : Label Q} (ha : a ∈ D.val) :
    hitTime Q x v D a ∈ times Q x v :=
  Finset.mem_biUnion.mpr ⟨D,Finset.mem_univ _,Finset.mem_image_of_mem _ ha⟩

theorem at_hit (x v : Label Q) (D : Chamber Q) {a : Label Q} (hne : coord Q D a v ≠ 0) :
    coord Q D a (x + hitTime Q x v D a • v) = 0 := by
  simp only [hitTime, map_add,map_smul,smul_eq_mul]
  field_simp
  ring

theorem time_gap (E : Finset ℝ) (r : ℝ) : ∃ s : ℝ, r < s ∧ ∀ z ∈ E, r < z → s < z := by
  classical
  let H := E.filter (r < ·)
  by_cases hh : H.Nonempty
  · let z := H.min' hh
    have hz : z ∈ H := Finset.min'_mem H hh
    have hr := (Finset.mem_filter.mp hz).2
    obtain ⟨s,hs,hs'⟩ := exists_between hr
    exact ⟨s,hs,fun y hy hr' => hs'.trans_le (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,hr'⟩))⟩
  · exact ⟨r+1,by linarith,fun z hz hr => (hh ⟨z,Finset.mem_filter.mpr ⟨hz,hr⟩⟩).elim⟩

theorem chamber_exit {x v : Label Q} (reg : InGeneralPosition Q x v) (C : Chamber Q) (t : ℝ)
    (inside : ∀ a ∈ C.val, 0 < coord Q C a (x+t • v))
    (neg : ∃ a ∈ C.val, coord Q C a v < 0) :
    ∃ a ∈ C.val, ∃ r ∈ times Q x v, t < r ∧ coord Q C a v < 0 ∧ coord Q C a (x+r • v) = 0 ∧
      ∀ j ∈ C.val, j ≠ a → 0 < coord Q C j (x+r • v) := by
  classical
  let N := C.val.filter fun a => coord Q C a v < 0
  obtain ⟨a0,ha0,hn0⟩ := neg
  obtain ⟨a,ha,hm⟩ := N.exists_min_image (hitTime Q x v C) ⟨a0,Finset.mem_filter.mpr ⟨ha0,hn0⟩⟩
  obtain ⟨hC,hn⟩ := Finset.mem_filter.mp ha
  let r := hitTime Q x v C a
  have hz := at_hit Q x v C hn.ne
  change coord Q C a (x + r • v) = 0 at hz
  have ht : t < r := by
    have hp := inside a hC
    simp only [map_add,map_smul,smul_eq_mul] at hz hp
    by_contra! hh
    linarith [mul_le_mul_of_nonpos_right hh hn.le]
  refine ⟨a,hC,r,mem_times Q x v C hC,ht,hn,hz,?_⟩
  intro j hj hja
  have hnn : 0 ≤ coord Q C j (x+r • v) := by
    by_cases hnj : coord Q C j v < 0
    · have hm' := hm j (Finset.mem_filter.mpr ⟨hj,hnj⟩)
      change r ≤ hitTime Q x v C j at hm'
      have h0 := at_hit Q x v C hnj.ne
      simp only [map_add,map_smul,smul_eq_mul] at h0 ⊢
      linarith [mul_le_mul_of_nonpos_right hm' hnj.le]
    · have hp := inside j hj
      simp only [map_add,map_smul,smul_eq_mul] at hp ⊢
      linarith [mul_le_mul_of_nonneg_right ht.le (le_of_not_gt hnj)]
  refine lt_of_le_of_ne hnn ?_
  intro he
  have hreg := reg.2 C a hC j hj (Ne.symm hja) hn.ne
  simp only [map_add,map_smul,smul_eq_mul] at hz he
  apply hreg
  linear_combination (coord Q C a v) * (-he) - (coord Q C j v) * hz

theorem after_exit {x v : Label Q} (reg : InGeneralPosition Q x v) {r s : ℝ} (hrs : r < s)
    (gap : ∀ z ∈ times Q x v, r < z → s < z) :
    ∃ D : Chamber Q, (∀ a ∈ D.val, 0 < coord Q D a (x+s • v)) ∧
      ∀ a ∈ D.val, 0 ≤ coord Q D a (x+r • v) := by
  obtain ⟨D,hD⟩ := chamber_cover Q (x + s • v)
  refine ⟨D,?_,?_⟩
  · intro a ha
    refine lt_of_le_of_ne (hD _ ha) ?_
    intro he
    simp only [map_add,map_smul,smul_eq_mul] at he
    by_cases hz : coord Q D a v = 0
    · exact reg.1 D a ha (by simpa [hz] using he.symm)
    · have ht : hitTime Q x v D a = s := (div_eq_iff hz).mpr (by linarith)
      have := gap _ (mem_times Q x v D ha) (ht ▸ hrs)
      linarith
  · intro a ha
    by_contra! hh
    have hs := hD a ha
    simp only [map_add,map_smul,smul_eq_mul] at hh hs
    have hpos : 0 < coord Q D a v := by
      by_contra! h
      linarith [mul_le_mul_of_nonpos_right hrs.le h]
    have ht : r < hitTime Q x v D a := (lt_div_iff₀ hpos).mpr (by linarith)
    have hz : hitTime Q x v D a ≤ s := (div_le_iff₀ hpos).mpr (by linarith)
    exact (gap _ (mem_times Q x v D ha) ht).not_ge hz

theorem chart_split (C : Chamber Q) {W : Finset (Label Q)} {a : Label Q}
    (he : C.val = insert a W) (ha : a ∉ W) (x : Label Q) :
    coord Q C a x • a + ∑ w ∈ W, coord Q C w x • w = x := by
  have hh := expand_chart Q C x
  calc
    _ = ∑ j ∈ insert a W, coord Q C j x • j := (Finset.sum_insert ha).symm
    _ = ∑ j ∈ C.val, coord Q C j x • j := congrArg (fun T => ∑ j ∈ T, coord Q C j x • j) he.symm
    _ = x := hh

theorem fromLambda_injective : Function.Injective (fromLambda Q) := by
  intro x y h
  apply grp_inj Q (cw Q)⁻¹
  exact (F16.one_sub_cox_bijective Q.cs Q.chi).1.1 h

set_option maxHeartbeats 1500000 in
theorem directed_step {x v : Label Q} (reg : InGeneralPosition Q x v) (C : Chamber Q) (t : ℝ)
    (hc : ∀ a ∈ C.val, 0 < coord Q C a (x + t • v)) (neg : ∃ a ∈ C.val, coord Q C a v < 0) :
    ∃ (D : Chamber Q) (s : ℝ), Crossing Q v C.val D.val ∧
      (∀ b ∈ D.val, 0 < coord Q D b (x + s • v)) ∧
      ((times Q x v).filter (s < ·)).card < ((times Q x v).filter (t < ·)).card := by
  classical
  obtain ⟨a,ha,r,hr,htr,hn,ha0,hrest⟩ := chamber_exit Q reg C t hc neg
  obtain ⟨s,hrs,hgap⟩ := time_gap (times Q x v) r
  obtain ⟨D,hDs,hDr⟩ := after_exit Q reg hrs hgap
  let W := C.val.erase a
  have han : a ∉ W := Finset.notMem_erase a _
  have hC : C.val = insert a W := (Finset.insert_erase ha).symm
  have hnn (j) (hj : j ∈ C.val) : 0 ≤ coord Q C j (x + r • v) := by
    by_cases e : j = a
    · simp [e,ha0]
    · exact (hrest j hj e).le
  have hWD : W ⊆ D.val := by
    intro w hw
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hw
    exact chamber_common Q C D _ hnn hDr hm (hrest w hm hne)
  have card (E : Chamber Q) : E.val.card = (Finset.univ : Finset Q.B).card :=
    (maxFace_fullRank Q _ _ (maxFace_of_cluster Q (chamber_cluster Q E))).1
  have cardW : W.card < D.val.card := by rw [← (card C).trans (card D).symm]; exact Finset.card_erase_lt_of_mem ha
  have ex : ∃ b ∈ D.val, b ∉ W := by
    by_contra! h
    exact cardW.not_ge (Finset.card_le_card h)
  obtain ⟨b,hb,hbn⟩ := ex
  have hD : D.val = insert b W := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hb hWD)
    have hn' := Finset.card_erase_add_one ha
    change W.card + 1 = C.val.card at hn'
    rw [Finset.card_insert_of_notMem hbn,hn',card,card]
  have eq (z : Label Q) : coord Q C a z = coord Q D b z * coord Q C a b := by
    have hh := congrArg (coord Q C a) (chart_split Q D hD hbn z)
    rw [map_add,map_smul,map_sum] at hh
    have hzero : (∑ w ∈ W, coord Q C a (coord Q D w z • w)) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hw
      rw [map_smul,coord_basis Q C ha hmem,ite_eq_right (Ne.symm hne),smul_zero]
    rw [hzero,add_zero,smul_eq_mul] at hh
    exact hh.symm
  have hsneg : coord Q C a (x+s • v) < 0 := by
    simp only [map_add,map_smul,smul_eq_mul] at ha0 ⊢
    linarith [mul_lt_mul_of_neg_right hrs hn]
  have hbneg : coord Q C a b < 0 := by
    rw [eq _] at hsneg
    by_contra! hh
    exact hsneg.not_ge (mul_nonneg (hDs b hb).le hh)
  have hab : a ≠ b := by
    rintro rfl
    norm_num [coord_basis Q C ha ha] at hbneg
  have hvb : 0 < coord Q D b v := by
    rw [eq v] at hn
    by_contra! h
    exact hn.not_ge (mul_nonneg_of_nonpos_of_nonpos h hbneg.le)
  refine ⟨D,s,?_,hDs,?_⟩
  · refine ⟨W,a,b,hC,hD,han,hbn,hab,chamber_cluster Q C,chamber_cluster Q D,
      -coord Q C a b,1,coord Q D b v,fun w => coord Q C w b,fun w => coord Q D w v,neg_pos.mpr hbneg,one_pos,hvb.le,?_,?_⟩
    · apply fromLambda_injective Q
      simp only [map_add,map_smul,map_sum,fromLambda_lam,one_smul,neg_smul,map_neg]
      have hh := chart_split Q C hC han b
      calc
        _ = -(coord Q C a b • a) + (coord Q C a b • a + ∑ w ∈ W, coord Q C w b • w) := congrArg (fun z : Label Q => -(coord Q C a b • a) + z) hh.symm
        _ = _ := neg_add_cancel_left _ _
    · apply fromLambda_injective Q
      simp only [map_add,map_smul,map_sum,fromLambda_lam]
      exact (chart_split Q D hD hbn v).symm
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      htr.trans (hrs.trans (Finset.mem_filter.mp hj).2)⟩, ?_⟩
    intro h
    have hh : r ∈ (times Q x v).filter (t < ·) := Finset.mem_filter.mpr ⟨hr,htr⟩
    rw [← h] at hh
    exact (Finset.mem_filter.mp hh).2.not_ge hrs.le

theorem directedGalleries : DirectedGalleries Q := by
  classical
  intro C hC v hv
  let A : Chamber Q := ⟨C,Finset.mem_filter.mpr ⟨hC.1,hC⟩⟩
  obtain ⟨x,hx,reg⟩ := generic_start Q A v
  have walk (D : Chamber Q) (t : ℝ) (hpos : ∀ a ∈ D.val, 0 < coord Q D a (x+t • v)) :
      ∃ E, IsCluster Q E ∧ v ∈ E ∧ Relation.ReflTransGen (Crossing Q v) D.val E := by
    induction n : ((times Q x v).filter (t < ·)).card using Nat.strong_induction_on generalizing D t with
    | h n ih =>
      by_cases hh : v ∈ D.val
      · exact ⟨D.val,chamber_cluster Q D,hh,.refl⟩
      · have hn : ∃ a ∈ D.val, coord Q D a v < 0 := by
          by_contra! h
          exact hh (chamber_detect Q D hv h)
        obtain ⟨E,s,he,hs,hlt⟩ := directed_step Q reg D t hpos hn
        obtain ⟨P,hP,hm,hpath⟩ := ih _ (by omega) E s hs rfl
        exact ⟨P,hP,hm,(Relation.ReflTransGen.single he).trans hpath⟩
  exact walk A 0 (by simpa using hx)

def activeColour (k : ℕ) : Bool := decide (Even k)

noncomputable def prefixWord (d : Bool) (k : ℕ) : Q.G :=
  F9.altProd (Q.chi.prod d) (Q.chi.prod (!d)) k

theorem prefix_right (k : ℕ) :
    prefixWord Q true (k+1) = prefixWord Q true k * Q.chi.prod (activeColour k) := by
  rw [prefixWord,F9.Word.altProd_succ_right]
  by_cases h : Even k <;> simp [activeColour,h,prefixWord]

theorem prefix_longest : prefixWord Q true Q.chi.order = F9.longest Q.cs Set.univ :=
  (F9.lemmaAW_word Q.cs Q.irr (F16.Glue.toF9 Q.chi)).1

def InWallLayer (k : ℕ) (r : Label Q) : Prop :=
  ∃ i, Q.chi.colour i = activeColour k ∧ grp Q (prefixWord Q true k) (simpleRoot i) = r

theorem move_colour (d : Bool) (x y : Label Q) :
    form Q x (grp Q (Q.chi.prod d) y) = form Q (grp Q (Q.chi.prod d) x) y := by
  have hh := form_preserved Q (Q.chi.prod d) (grp Q (Q.chi.prod d) x) y
  rwa [prod_twice] at hh

def SamePlaneCoords (a b x y : Label Q) (t : ℝ) : Prop :=
  form Q a x = t * form Q a y ∧ form Q b x = t * form Q b y

theorem plane_colour {a b : Label Q} {μ : ℝ}
    (p : F9.IsPlane Q.cs (F16.Glue.toF9 Q.chi) a b μ) (d : Bool) {x y : Label Q} {t : ℝ}
    (h : SamePlaneCoords Q a b x y t) :
    SamePlaneCoords Q a b (grp Q (Q.chi.prod d) x) (grp Q (Q.chi.prod d) y) t := by
  obtain ⟨ha,hb⟩ := h
  unfold SamePlaneCoords
  simp only [move_colour]
  cases d
  · have h1 : grp Q (Q.chi.prod false) a = a + (2 * μ) • b := p.white_a
    have h2 : grp Q (Q.chi.prod false) b = -b := p.white_b
    rw [h1,h2]
    simp only [form,map_add,map_smul,map_neg,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul]
    change form Q a x + 2 * μ * form Q b x = _ ∧ -form Q b x = _
    rw [ha,hb]
    constructor <;> ring
  · have h1 : grp Q (Q.chi.prod true) a = -a := p.black_a
    have h2 : grp Q (Q.chi.prod true) b = b + (2 * μ) • a := p.black_b
    rw [h1,h2]
    simp only [form,map_add,map_smul,map_neg,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul]
    change -form Q a x = _ ∧ form Q b x + 2 * μ * form Q a x = _
    rw [ha,hb]
    constructor <;> ring

theorem plane_prefix {a b : Label Q} {μ : ℝ}
    (p : F9.IsPlane Q.cs (F16.Glue.toF9 Q.chi) a b μ) (k : ℕ) (d : Bool) {x y : Label Q} {t : ℝ}
    (h : SamePlaneCoords Q a b x y t) :
    SamePlaneCoords Q a b (grp Q (prefixWord Q d k) x) (grp Q (prefixWord Q d k) y) t := by
  induction k generalizing d with
  | zero => simpa [prefixWord,F9.altProd,grp_one] using h
  | succ n ih =>
    have he : prefixWord Q d (n+1) = Q.chi.prod d * prefixWord Q (!d) n := by simp [prefixWord,F9.altProd]
    rw [he,grp_mul,grp_mul]
    exact plane_colour Q p d (ih (!d))

theorem plane_simple {a b : Label Q} {μ : ℝ}
    (p : F9.IsPlane Q.cs (F16.Glue.toF9 Q.chi) a b μ) (i : Q.B) :
    ∃ t : ℝ, 0 < t ∧ SamePlaneCoords Q a b (simpleRoot i)
      (if Q.chi.colour i = true then a else b) t := by
  have aa : form Q a a = 1 := p.form_aa
  have bb : form Q b b = 1 := p.form_bb
  have ab : form Q a b = -μ := p.form_ab
  have ba := (form_symm Q b a).trans ab
  have hdom : 0 < form Q (simpleRoot i) (a+b) := F9.Word.add_mem_openChamber Q.cs _ p i
  rw [form_symm Q (simpleRoot i) (a+b)] at hdom
  simp only [form,map_add,LinearMap.add_apply] at hdom
  have hmu := p.mu_lt_one
  cases hc : Q.chi.colour i
  · have h1 := form_preserved Q (Q.chi.prod false) a (simpleRoot i)
    rw [show grp Q (Q.chi.prod false) a = a + (2*μ) • b from p.white_a, col_prod_negates Q false i hc] at h1
    simp only [form,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_neg,smul_eq_mul] at h1
    have hn : form Q a (simpleRoot i) = -μ * form Q b (simpleRoot i) := by linarith
    have hpos : 0 < form Q b (simpleRoot i) := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmu.le) h]
    refine ⟨_,hpos,?_⟩
    simp [SamePlaneCoords,bb,ab,hn,mul_comm]
  · have h1 := form_preserved Q (Q.chi.prod true) b (simpleRoot i)
    rw [show grp Q (Q.chi.prod true) b = b + (2*μ) • a from p.black_b, col_prod_negates Q true i hc] at h1
    simp only [form,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_neg,smul_eq_mul] at h1
    have hn : form Q b (simpleRoot i) = -μ * form Q a (simpleRoot i) := by linarith
    have hpos : 0 < form Q a (simpleRoot i) := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmu.le) h]
    refine ⟨_,hpos,?_⟩
    simp [SamePlaneCoords,aa,ba,hn,mul_comm]

theorem seq_sum_positive {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) :
    0 < F9.planeSeq (Real.cos (Real.pi / m)) (k+1) + F9.planeSeq (Real.cos (Real.pi / m)) k := by
  let θ := Real.pi / m
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos (by linarith)
  have ep : (m : ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hθπ : θ < Real.pi := by nlinarith [mul_pos (sub_pos.mpr hm') hθ]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have lo (j : ℕ) (hj : j ≤ m) : 0 ≤ F9.planeSeq (Real.cos θ) j := by
    have h1 : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
    have hh := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg j) hθ.le)
      (le_trans (mul_le_mul_of_nonneg_right h1 hθ.le) ep.le)
    rw [← F9.PlaneAlg.planeSeq_mul_sin' θ j] at hh
    exact nonneg_of_mul_nonneg_left hh hsin
  change 0 < F9.planeSeq (Real.cos θ) (k+1) + F9.planeSeq (Real.cos θ) k
  by_cases h0 : k = 0
  · subst k; simp [F9.planeSeq]
  · have hk' : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hθ)
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hk' hθ) ep.le)
    rw [← F9.PlaneAlg.planeSeq_mul_sin' θ k] at hs
    exact add_pos_of_nonneg_of_pos (lo _ hk) (pos_of_mul_pos_left hs hsin.le)

theorem wall_layer_positive {k : ℕ} (hk : k < Q.chi.order) {r : Label Q} (hr : InWallLayer Q k r) :
    r ∈ positiveRoots Q.cs := by
  obtain ⟨i,hi,rfl⟩ := hr
  refine ⟨⟨_,i,rfl⟩,?_⟩
  let χ := F16.Glue.toF9 Q.chi
  rcases F9.Plane.exists_plane' Q.cs Q.irr χ with one | ⟨a,b,μ,p,_⟩
  · have hh : Q.chi.order = 2 := (F9.Word.awWord_rank_one' Q.cs χ one).2
    rw [hh] at hk
    obtain ⟨j,hj⟩ := one
    have hprod (d : Bool) : Q.chi.prod d = if Q.chi.colour i = d then Q.cs.simple i else 1 :=
      F9.Word.prod_eq_of_unique Q.cs χ (fun k => (hj k).trans (hj i).symm) d
    interval_cases k
    · simpa [prefixWord,F9.altProd,grp_one] using (simple_positive Q i).2
    · have hc : Q.chi.colour i = false := by simpa [activeColour] using hi
      simpa [prefixWord,F9.altProd,hprod,hc,grp_one] using (simple_positive Q i).2
  · obtain ⟨m,hm,rfl⟩ := F9.Angle.angle' Q.cs χ p
    have hh : Q.chi.order = m := (F9.Word.awWord_of_plane' Q.cs χ p).2
    obtain ⟨t,ht,hp⟩ := plane_simple Q p i
    have he : (if Q.chi.colour i = true then a else b) = (if Even k then a else b) := by
      by_cases h : Even k <;> simp [hi,activeColour,h]
    rw [he] at hp
    obtain ⟨hA,hB⟩ := plane_prefix Q p k true hp
    have hX : grp Q (prefixWord Q true k) (if Even k then a else b) =
        F9.planeSeq (Real.cos (Real.pi / m)) (k+1) • a + F9.planeSeq (Real.cos (Real.pi / m)) k • b :=
      F9.PlaneAlg.altProd_apply_black' Q.cs χ p k
    rw [hX] at hA hB
    have aa : form Q a a = 1 := p.form_aa
    have bb : form Q b b = 1 := p.form_bb
    have ab : form Q a b = -Real.cos (Real.pi / m) := p.form_ab
    have ba := (form_symm Q b a).trans ab
    have hmμ := p.mu_lt_one
    have hs := seq_sum_positive hm (hh ▸ hk)
    have hp' : 0 < form Q (grp Q (prefixWord Q true k) (simpleRoot i)) (a+b) := by
      rw [form_symm]
      simp only [form,map_add,LinearMap.add_apply]
      change 0 < form Q a _ + form Q b _
      rw [hA,hB]
      simp only [form,map_smul,map_add,smul_eq_mul] at aa bb ab ba ⊢
      rw [aa,bb,ab,ba]
      nlinarith [mul_pos ht (mul_pos (sub_pos.mpr hmμ) hs)]
    rcases root_sign_cases Q (prefixWord Q true k) i with hn | hn
    · exact hn
    · have hz := form_nonneg Q (fun j => (F9.Word.add_mem_openChamber Q.cs χ p j).le) hn
      change 0 ≤ form Q (-grp Q (prefixWord Q true k) (simpleRoot i)) (a+b) at hz
      simp only [form,map_neg,LinearMap.neg_apply] at hz
      exact (hp'.not_ge (neg_nonneg.mp hz)).elim

theorem root_ne_zero {x : Label Q} (hx : x ∈ roots Q.cs) : x ≠ 0 := by
  obtain ⟨g,i,h⟩ := hx
  change grp Q g (simpleRoot i) = x at h
  intro e
  have hz := grp_inj Q g (h.trans (e.trans (map_zero _).symm))
  have he := congrArg (fun z : Label Q => z i) hz
  simp [simpleRoot] at he

theorem neg_not_nonnegative {x : Label Q} (hp : x ∈ positiveRoots Q.cs) : ¬ IsNonneg (-x) := by
  intro hn
  apply root_ne_zero Q hp.1
  ext i
  change x i = 0
  exact le_antisymm (by simpa only [Finsupp.neg_apply,neg_nonneg] using hn i) (hp.2 i)

theorem translated_root (g : Q.G) {x : Label Q} (hx : x ∈ roots Q.cs) :
    grp Q g x ∈ roots Q.cs := by
  obtain ⟨w,i,h⟩ := hx
  change grp Q w (simpleRoot i) = x at h
  exact ⟨g*w,i,(grp_mul Q g w _).trans (congrArg _ h)⟩

theorem sign_root {x : Label Q} (hr : x ∈ roots Q.cs) :
    x ∈ positiveRoots Q.cs ∨ -x ∈ positiveRoots Q.cs := by
  obtain ⟨g,i,h⟩ := hr
  change grp Q g (simpleRoot i) = x at h
  rcases root_sign_cases Q g i with hp | hn
  · exact Or.inl ⟨⟨g,i,h⟩,h ▸ hp⟩
  · refine Or.inr ⟨⟨g*Q.cs.simple i,i,?_⟩, h ▸ hn⟩
    change grp Q (g * Q.cs.simple i) (simpleRoot i) = -x
    rw [grp_mul,simple_act_self,map_neg,h]

theorem colour_positive_except {x : Label Q} (d : Bool) (hx : x ∈ positiveRoots Q.cs)
    (hne : ∀ i, Q.chi.colour i = d → x ≠ simpleRoot i) :
    grp Q (Q.chi.prod d) x ∈ positiveRoots Q.cs := by
  have he : halfTurn Q Finset.univ d x = grp Q (Q.chi.prod d) x := half_pos Q _ d hx.2
  rcases half_pos_or_simple Q Finset.univ d hx with hp | ⟨i,_,hi,h,_⟩
  · exact he ▸ hp
  · exact (hne i hi h).elim

theorem white_simple_black_pos {i : Q.B} (hi : Q.chi.colour i = false) :
    grp Q (Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs := by
  apply colour_positive_except Q true (simple_positive Q i)
  intro j hj he
  have hij : i ≠ j := fun e => by simp [e,hj] at hi
  have hh := congrArg (fun z : Label Q => z i) he
  simp [simpleRoot,hij] at hh

theorem level_zero (a : Label Q) : a ∈ lev Q.chi 0 ↔ ∃ j, Q.chi.colour j = false ∧ a = -simpleRoot j := by
  simp [lev]

theorem level_step (k : ℕ) : lev Q.chi (k+2) = Rphi Q.chi '' lev Q.chi k := by
  have hm : (k+2)%2 = k%2 := by omega
  have hd : (k+2)/2 = k/2+1 := by omega
  unfold lev
  rw [hm,hd,Function.iterate_succ',Set.image_comp,Set.image_comp]
  split <;> rfl

theorem layer_step (k : ℕ) (a : Label Q) : InWallLayer Q (k+2) a ↔
    ∃ b, InWallLayer Q k b ∧ grp Q (Q.chi.prod true * Q.chi.prod false) b = a := by
  have hp : prefixWord Q true (k+2) = (Q.chi.prod true * Q.chi.prod false) * prefixWord Q true k := by
    rw [show k+2 = 2+k by omega,prefixWord,F9.Word.altProd_add]
    simp [prefixWord,F9.altProd]
  have hc : activeColour (k+2) = activeColour k := by simp [activeColour,Nat.even_add]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨_,⟨i,hc ▸ hi,rfl⟩,by rwa [hp,grp_mul] at he⟩
  · rintro ⟨b,⟨i,hi,rfl⟩,he⟩
    exact ⟨i,hc ▸ hi,by rwa [hp,grp_mul]⟩

theorem in_level_succ (k : ℕ) (hk : k < Q.chi.order) (a : Label Q) :
    a ∈ lev Q.chi (k+1) ↔ InWallLayer Q k a := by
  classical
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    match k with
    | 0 =>
      simp [lev,InWallLayer,activeColour,prefixWord,F9.altProd,grp_one]
      exact exists_congr fun i => and_congr_right fun _ => eq_comm
    | 1 =>
      rw [show 1+1 = 0+2 by decide,level_step]
      have e (i : Q.B) (hi : Q.chi.colour i = false) :
          Rphi Q.chi (-simpleRoot i) = grp Q (Q.chi.prod true) (simpleRoot i) := by
        rw [← univ_turn Q ((mem_aPos ..).mpr (Or.inr ⟨i,rfl⟩)),doubleTurn,half_negative Q _ false (Finset.mem_univ _),
          ite_eq_left hi,half_pos Q _ true (simple_positive Q i).2]
        rfl
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,hi,rfl⟩ := (level_zero Q _).mp hx
        exact ⟨i,by simpa [activeColour] using hi,by simp [prefixWord,F9.altProd,e i hi]⟩
      · rintro ⟨i,hi,rfl⟩
        have hd : Q.chi.colour i = false := by simpa [activeColour] using hi
        exact ⟨_,(level_zero Q _).mpr ⟨i,hd,rfl⟩,by simp [prefixWord,F9.altProd,e i hd]⟩
    | k+2 =>
      have hlin {b} (hb : InWallLayer Q k b) : Rphi Q.chi b = grp Q (Q.chi.prod true * Q.chi.prod false) b := by
        have hp := wall_layer_positive Q (by omega) hb
        have hp' := wall_layer_positive Q hk ((layer_step Q k _).mpr ⟨b,hb,rfl⟩)
        have h1 : ¬∃ i, Q.chi.colour i = false ∧ b = simpleRoot i := by
          rintro ⟨i,hi,rfl⟩
          have he := hp'.2
          change IsNonneg (grp Q (Q.chi.prod true * Q.chi.prod false) (simpleRoot i)) at he
          rw [grp_mul,col_prod_negates Q false i hi,map_neg] at he
          exact neg_not_nonnegative Q (white_simple_black_pos Q hi) he
        have h2 : ¬∃ i, Q.chi.colour i = true ∧ b = -simpleRoot i := fun ⟨i,_,he⟩ => nonneg_ne_neg Q hp.2 i he
        rw [Rphi,ite_eq_right h1,ite_eq_right h2]; rfl
      rw [show k+2+1=k+1+2 by omega,level_step,layer_step]
      constructor
      · rintro ⟨b,hb,he⟩
        have hw := (ih k (by omega) (by omega) b).mp hb
        exact ⟨b,hw,(hlin hw).symm.trans he⟩
      · rintro ⟨b,hb,he⟩
        exact ⟨b,(ih k (by omega) (by omega) b).mpr hb,(hlin hb).trans he⟩

theorem longest_nonpos {a : Label Q} (ha : a ∈ positiveRoots Q.cs) :
    ¬ IsNonneg (grp Q (F9.longest Q.cs Set.univ)⁻¹ a) := by
  rw [F9.Glue.longest_inv]
  let w := F9.longest Q.cs Set.univ
  have hn : IsNonneg (-(grp Q w a)) := by
    have ex : a = ∑ j, a j • simpleRoot j := by ext j; simp [simpleRoot]
    intro i
    have h (j : Q.B) : grp Q w (simpleRoot j) = -simpleRoot (F9.opp Q.cs Set.univ j) := F9.longest_simpleRoot Q.cs j
    rw [congrArg (fun v : Label Q => (-grp Q w v) i) ex]
    simp only [map_sum,map_smul,h,Finsupp.neg_apply,coeff_sum,Finsupp.smul_apply,smul_eq_mul,neg_nonneg]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha.2 j) (by simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num)
  intro hp
  exact neg_not_nonnegative Q ⟨translated_root Q w ha.1,hp⟩ hn

open Classical in
noncomputable def wallCount (a : Label Q) (n : ℕ) := (List.range n).countP fun k => decide (InWallLayer Q k a)

open Classical in
theorem wallCount_step (a : Label Q) (n : ℕ) :
    wallCount Q a (n+1) = wallCount Q a n + (if InWallLayer Q n a then 1 else 0) := by
  simp [wallCount,List.range_succ]

open Classical in
theorem wallCount_sign (a : Label Q) (ha : a ∈ positiveRoots Q.cs) (n : ℕ) (hn : n ≤ Q.chi.order) :
    wallCount Q a n = if IsNonneg (grp Q (prefixWord Q true n)⁻¹ a) then 0 else 1 := by
  induction n with
  | zero => simp [wallCount,prefixWord,F9.altProd,grp_one,ha.2]
  | succ n ih =>
    let w := prefixWord Q true n
    let y := grp Q w⁻¹ a
    let d := activeColour n
    have back : grp Q w y = a := Representation.self_inv_apply _ _ _
    have hr := translated_root Q w⁻¹ ha.1
    have hw : InWallLayer Q n a ↔ ∃ i, Q.chi.colour i = d ∧ y = simpleRoot i := by
      constructor
      · rintro ⟨i,hi,he⟩
        exact ⟨i,hi,grp_inj Q w (back.trans he.symm)⟩
      · rintro ⟨i,hi,he⟩
        exact ⟨i,hi,he ▸ back⟩
    have hid : (Q.chi.prod d)⁻¹ = Q.chi.prod d := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using col_prod_sq Q d)
    have he : grp Q (prefixWord Q true (n+1))⁻¹ a = grp Q (Q.chi.prod d) y := by
      rw [prefix_right,mul_inv_rev,grp_mul]; rw [show (Q.chi.prod (activeColour n))⁻¹ = _ from hid]
    rw [wallCount_step,ih (by omega),he]
    change (if IsNonneg y then 0 else 1) + (if InWallLayer Q n a then 1 else 0) = _
    rcases sign_root Q hr with hp | hm
    · change y ∈ positiveRoots Q.cs at hp
      rw [ite_eq_left hp.2]
      by_cases ex : InWallLayer Q n a
      · obtain ⟨i,hi,hy⟩ := hw.mp ex
        rw [ite_eq_left ex,hy,col_prod_negates Q d i hi,ite_eq_right (neg_not_nonnegative Q (simple_positive Q i))]
      · have hpos := colour_positive_except Q d hp (fun i hi h => ex (hw.mpr ⟨i,hi,h⟩))
        rw [ite_eq_right ex,ite_eq_left hpos.2]
    · change -y ∈ positiveRoots Q.cs at hm
      have hny : ¬ IsNonneg y := by simpa only [neg_neg] using neg_not_nonnegative Q hm
      have hnot : ¬ InWallLayer Q n a := by
        rintro hex
        obtain ⟨i,_,he⟩ := hw.mp hex
        exact hny (he ▸ (simple_positive Q i).2)
      have hpos := colour_positive_except Q d hm (by
        intro i hi he
        have hy : y = -simpleRoot i := neg_eq_iff_eq_neg.mp he
        have hw' := wall_layer_positive Q (show n < Q.chi.order by omega)
          (show InWallLayer Q n (grp Q w (simpleRoot i)) from ⟨i,hi,rfl⟩)
        rw [hy,map_neg] at back
        exact neg_not_nonnegative Q hw' (back ▸ ha.2))
      rw [map_neg] at hpos
      have hn' : ¬IsNonneg (grp Q (Q.chi.prod d) y) := by simpa only [neg_neg] using neg_not_nonnegative Q hpos
      rw [ite_eq_right hny,ite_eq_right hnot,ite_eq_right hn']

theorem active_last {n : ℕ} (hh : n+1 = Q.chi.order) (i : Q.B) :
    Q.chi.colour i = activeColour n ↔ Q.chi.colour (F9.opp Q.cs Set.univ i) = false := by
  let χ := F16.Glue.toF9 Q.chi
  have he := F9.lemmaCC Q.cs Q.irr χ
  by_cases hx : Even n
  · have ho : Odd χ.order := by change Odd Q.chi.order; rw [← hh]; exact hx.add_one
    have h := he.2.1.mp ho i
    change Q.chi.colour (F9.opp Q.cs Set.univ i) ≠ Q.chi.colour i at h
    cases ha : Q.chi.colour i <;> cases hb : Q.chi.colour (F9.opp Q.cs Set.univ i) <;> simp_all [activeColour]
  · have hoe : Even χ.order := by change Even Q.chi.order; rw [← hh]; exact Nat.even_add_one.mpr hx
    have h := he.1.mp hoe i
    change Q.chi.colour (F9.opp Q.cs Set.univ i) = Q.chi.colour i at h
    simp [h,activeColour,hx]

theorem last_layer_white {n : ℕ} (hh : n+1 = Q.chi.order) (a : Label Q) :
    InWallLayer Q n a ↔ ∃ j, Q.chi.colour j = false ∧ a = simpleRoot j := by
  let opp := F9.opp Q.cs Set.univ
  have eq (i) (hd : Q.chi.colour i = activeColour n) :
      grp Q (prefixWord Q true n) (simpleRoot i) = simpleRoot (opp i) := by
    have h := F9.longest_simpleRoot Q.cs i
    change grp Q (F9.longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot (opp i) at h
    rw [← prefix_longest Q, ← hh, prefix_right,grp_mul,col_prod_negates Q _ i hd,map_neg,neg_inj] at h
    exact h
  constructor
  · rintro ⟨i,hd,h⟩
    exact ⟨opp i,(active_last Q hh i).mp hd,h.symm.trans (eq i hd)⟩
  · rintro ⟨j,hj,rfl⟩
    have hjj : opp (opp j) = j := (F9.opp_univ_involutive Q.cs).1 j
    have hd : Q.chi.colour (opp j) = activeColour n := (active_last Q hh (opp j)).mpr (show Q.chi.colour (opp (opp j)) = false by rw [hjj]; exact hj)
    exact ⟨opp j,hd,(eq _ hd).trans (congrArg simpleRoot hjj)⟩

open Classical in
theorem levelCount_split (a : Label Q) (n : ℕ) (hn : n ≤ Q.chi.order) :
    ((List.range (n+1)).countP fun k => decide (a ∈ lev Q.chi k)) =
      (if a ∈ lev Q.chi 0 then 1 else 0) + wallCount Q a n := by
  induction n with
  | zero => simp [wallCount,List.range_succ]
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih (by omega),wallCount_step]
    have he := in_level_succ Q n (show n < Q.chi.order by omega) a
    by_cases hw : InWallLayer Q n a <;> simp [he,hw,Nat.add_assoc]

theorem rotationParity : RotationParity Q := by
  classical
  let n := Q.chi.order-1
  have hord : 0 < Q.chi.order := orderOf_pos _
  have hh : n+1 = Q.chi.order := by dsimp [n]; omega
  intro a ha hex
  have count : levelCount Q a = (if a ∈ lev Q.chi 0 then 1 else 0) + wallCount Q a n := by
    unfold levelCount
    rw [← hh]
    exact levelCount_split Q a n (by omega)
  rcases (mem_aPos ..).mp ha with hp | ⟨i,rfl⟩
  · have hzero : a ∉ lev Q.chi 0 := by
      intro hz
      obtain ⟨i,_,he⟩ := (level_zero Q a).mp hz
      exact nonneg_ne_neg Q hp.2 i he
    have hall := wallCount_sign Q a hp Q.chi.order le_rfl
    rw [prefix_longest,ite_eq_right (longest_nonpos Q hp),← hh,wallCount_step] at hall
    rw [count,ite_eq_right hzero,zero_add,← last_layer_white Q hh]
    by_cases hw : InWallLayer Q n a <;> simp_all
    all_goals omega
  · have hi : Q.chi.colour i = false := by
      cases he : Q.chi.colour i
      · rfl
      · exact (hex i he rfl).elim
    have hz := (level_zero Q (-simpleRoot i)).mpr ⟨i,hi,rfl⟩
    have w0 : wallCount Q (-simpleRoot i) n = 0 := by
      apply List.countP_eq_zero.mpr
      intro k hk
      change ¬decide (InWallLayer Q k (-simpleRoot i)) = true
      rw [decide_eq_true_eq]
      intro hw
      have hkn := List.mem_range.mp hk
      have hpos := wall_layer_positive Q (show k < Q.chi.order by omega) hw
      exact nonneg_ne_neg Q hpos.2 i rfl
    rw [count,ite_eq_left hz,w0]
    have hno : ¬ ∃ j, Q.chi.colour j = false ∧ -simpleRoot i = simpleRoot j := by
      rintro ⟨j,_,he⟩
      exact simple_ne_neg Q j i he.symm
    simp [hno]

def turnColour : Refl → Bool
  | .S => true
  | .SR => false

theorem inJ_iff (F : Refl) (i : Q.B) : InJ Q F i ↔ Q.chi.colour i ≠ turnColour F := by
  cases F <;> cases hi : Q.chi.colour i <;> simp [InJ,turnColour,hi]

theorem reflected_linear {F : Refl} {a : Label Q} (ha : a ∈ aPos Q.cs)
    (hB : ∀ i, InJ Q F i → a ≠ -simpleRoot i) :
    reflectLabel Q F a = grp Q (Q.chi.prod (turnColour F)) a := by
  cases F with
  | S => exact Sphi_black Q hB
  | SR => exact SRphi_white Q ha hB

theorem reflected_half {F : Refl} {a : Label Q} (ha : a ∈ aPos Q.cs) :
    reflectLabel Q F a = halfTurn Q Finset.univ (turnColour F) a := by
  classical
  by_cases h : ∃ i, Q.chi.colour i ≠ turnColour F ∧ a = -simpleRoot i
  · obtain ⟨i,hi,rfl⟩ := h
    rw [reflectLabel_N Q F i ((inJ_iff Q F i).mpr hi),half_negative Q _ _ (Finset.mem_univ _),ite_eq_right hi]
  · rw [reflected_linear Q ha (fun i hi he => h ⟨i,(inJ_iff Q F i).mp hi,he⟩),halfTurn,ite_eq_right h]
    rfl

theorem reflected_apos {F : Refl} {a : Label Q} (ha : a ∈ aPos Q.cs) : reflectLabel Q F a ∈ aPos Q.cs := by
  rw [reflected_half Q ha]
  exact (half_allowed Q _ ⟨ha,by simp [Supported]⟩).1

theorem reflected_invol {F : Refl} {a : Label Q} (ha : a ∈ aPos Q.cs) :
    reflectLabel Q F (reflectLabel Q F a) = a := by
  rw [reflected_half Q (reflected_apos Q ha),reflected_half Q ha]
  exact half_invol Q _ ⟨ha,by simp [Supported]⟩

noncomputable def labelPair (F : Refl) (a : Label Q) : Finset (Label Q) := {a,reflectLabel Q F a}

theorem pair_image {F : Refl} {a : Label Q} (ha : a ∈ aPos Q.cs) :
    (labelPair Q F a).image (reflectLabel Q F) = labelPair Q F a := by
  simp [labelPair,reflected_invol Q ha,Finset.pair_comm]

theorem pair_subset {F : Refl} {S : Finset (Label Q)} {a : Label Q}
    (hinv : S.image (reflectLabel Q F) = S) (ha : a ∈ S) : labelPair Q F a ⊆ S :=
  Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (hinv ▸ Finset.mem_image_of_mem _ ha))

theorem atom_pair {F : Refl} {s : Finset (Label Q)} (hs : s ∈ rootAtoms Q F) {a} (ha : a ∈ s) :
    labelPair Q F a = s := by
  classical
  obtain ⟨hface,_,hinv,hmin⟩ := Finset.mem_filter.mp hs
  have hsub := pair_subset Q hinv ha
  exact hmin _ ((gammaC_isComplex Q.cs Q.chi).2 _ hface _ hsub) hsub (Finset.insert_nonempty ..)
    (pair_image Q ((gamma_spec Q _).mp hface |>.1 ha))

theorem pair_atom {F : Refl} {a : Label Q} (h : labelPair Q F a ∈ gammaC Q.chi) :
    labelPair Q F a ∈ rootAtoms Q F := by
  classical
  have ha := ((gamma_spec Q _).mp h).1 (Finset.mem_insert_self ..)
  refine Finset.mem_filter.mpr ⟨h,Finset.insert_nonempty ..,pair_image Q ha,?_⟩
  intro t _ hsub ht hinv
  obtain ⟨z,hz⟩ := ht
  have haz : a ∈ t := by
    rcases Finset.mem_insert.mp (hsub hz) with he | he
    · exact he ▸ hz
    · have he' := Finset.mem_singleton.mp he
      have hc := hinv ▸ Finset.mem_image_of_mem (reflectLabel Q F) hz
      rwa [he',reflected_invol Q ha] at hc
  exact Finset.Subset.antisymm hsub (pair_subset Q hinv haz)

noncomputable def rootPoint : (Q.B → ℝ) →ₗ[ℝ] Label Q :=
  (fromLambda Q).comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap

theorem rootPoint_injective : Function.Injective (rootPoint Q) :=
  (fromLambda_injective Q).comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.injective

theorem rootPoint_position (s : Finset (Label Q)) :
    rootPoint Q (position Q s) = (chartScale Q s)⁻¹ • ∑ a ∈ s, a := by
  simp [rootPoint,position,map_sum,fromLambda_lam]

theorem face_from_gamma {S : Finset (Label Q)} (h : S ∈ gammaC Q.chi) : FaceOn Q Finset.univ S := by
  obtain ⟨hs,hp⟩ := (gamma_spec Q S).mp h
  refine ⟨fun a ha => ⟨hs ha,by simp [Supported]⟩,fun a ha b hb hn =>
    (compat_iff_linked Q (hs ha) (hs hb) hn).mp (hp a ha b hb hn)⟩

theorem gamma_from_face {S : Finset (Label Q)} (h : FaceOn Q Finset.univ S) : S ∈ gammaC Q.chi := by
  apply (gamma_spec Q _).mpr
  exact ⟨fun _ ha => (h.1 _ ha).1,fun a ha b hb hn =>
    (compat_iff_linked Q (h.1 _ ha).1 (h.1 _ hb).1 hn).mpr (h.2 _ ha _ hb hn)⟩

theorem union_sum (s t : Finset (Label Q)) (u v : ℝ) :
    (∑ a ∈ s ∪ t, ((if a ∈ s then u else 0) + (if a ∈ t then v else 0)) • a) =
      u • ∑ a ∈ s, a + v • ∑ a ∈ t, a := by
  classical
  simp_rw [add_smul]
  rw [Finset.sum_add_distrib,Finset.smul_sum,Finset.smul_sum]
  congr 1
  · rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := t)) (fun a ha h => by rw [ite_eq_right h,zero_smul])]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
  · rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s)) (fun a ha h => by rw [ite_eq_right h,zero_smul])]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]

theorem segment_weights (s t : Finset (Label Q)) {p : Q.B → ℝ}
    (hp : p ∈ segment ℝ (position Q s) (position Q t)) :
    ∃ c : Label Q → ℝ, (∀ a ∈ s ∪ t, 0 ≤ c a) ∧
      rootPoint Q p = ∑ a ∈ s ∪ t, c a • a ∧ ((∀ a ∈ s, 0 < c a) ∨ (∀ a ∈ t, 0 < c a)) := by
  classical
  obtain ⟨m,n,hm,hn,h1,rfl⟩ := hp
  let u := m * (chartScale Q s)⁻¹
  let v := n * (chartScale Q t)⁻¹
  have hu : 0 ≤ u := mul_nonneg hm (inv_pos.mpr (chartScale_pos Q s)).le
  have hv : 0 ≤ v := mul_nonneg hn (inv_pos.mpr (chartScale_pos Q t)).le
  refine ⟨fun a => (if a ∈ s then u else 0) + (if a ∈ t then v else 0), ?_, ?_, ?_⟩
  · intro a _
    exact add_nonneg (ite_nonneg hu le_rfl) (ite_nonneg hv le_rfl)
  · rw [map_add,map_smul,map_smul,rootPoint_position,rootPoint_position,smul_smul,smul_smul,union_sum]
  · by_cases hp : 0 < m
    · left; intro a ha
      dsimp only
      rw [ite_eq_left ha]
      exact add_pos_of_pos_of_nonneg (mul_pos hp (inv_pos.mpr (chartScale_pos Q s))) (ite_nonneg hv le_rfl)
    · right; intro a ha
      dsimp only
      rw [ite_eq_left ha]
      exact add_pos_of_nonneg_of_pos (ite_nonneg hu le_rfl) (mul_pos (by linarith) (inv_pos.mpr (chartScale_pos Q t)))

theorem edge_incidence (F : Refl) (u w : Q.G) :
    ∀ e ∈ sheetEdges Q F u w, ∀ f ∈ sheetEdges Q F u w,
    (edgeSegment Q e ∩ edgeSegment Q f).Nonempty →
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 := by
  classical
  intro e he f hf
  rintro ⟨p,hp,hp'⟩
  obtain ⟨em,eg⟩ := Finset.mem_filter.mp he
  obtain ⟨fm,fg⟩ := Finset.mem_filter.mp hf
  obtain ⟨es,et⟩ := Finset.mem_product.mp em
  obtain ⟨fs,ft⟩ := Finset.mem_product.mp fm
  have E1 : e.1 ∈ rootAtoms Q F := (Finset.mem_filter.mp es).1
  have E2 : e.2 ∈ rootAtoms Q F := (Finset.mem_filter.mp et).1
  have F1' : f.1 ∈ rootAtoms Q F := (Finset.mem_filter.mp fs).1
  have F2' : f.2 ∈ rootAtoms Q F := (Finset.mem_filter.mp ft).1
  obtain ⟨c,hc,ec,pe⟩ := segment_weights Q e.1 e.2 hp
  obtain ⟨d,hd,ed,_⟩ := segment_weights Q f.1 f.2 hp'
  have glue {s : Finset (Label Q)} (hat : s ∈ rootAtoms Q F) (hsub : s ⊆ e.1 ∪ e.2)
      (hpos : ∀ a ∈ s, 0 < c a) : s = f.1 ∨ s = f.2 := by
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hat).2.1
    have hm := support_in_other_cone Q (face_from_gamma Q eg) (face_from_gamma Q fg)
      (show UsesLabel Q (e.1 ∪ e.2) a (rootPoint Q p) from ⟨hsub ha,c,hc,hpos _ ha,ec⟩) ⟨d,hd,ed⟩
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact Or.inl ((atom_pair Q hat ha).symm.trans (atom_pair Q F1' h1))
    · exact Or.inr ((atom_pair Q hat ha).symm.trans (atom_pair Q F2' h2))
  rcases pe with pe | pe
  · exact (glue E1 Finset.subset_union_left pe).imp_right Or.inl
  · exact (glue E2 Finset.subset_union_right pe).elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))

def ortSign : Refl → ℝ
  | .S => -1
  | .SR => 1

open Classical in
theorem pair_lam_coord {F : Refl} {a : Label Q} (ha : a ∈ aPos Q.cs)
    (hb : ∀ i, InJ Q F i → a ≠ -simpleRoot i) (i : Q.B) :
    ortSign F * (HXRF.lam Q a i + HXRF.lam Q (reflectLabel Q F a) i) =
      if InJ Q F i then a i else 0 := by
  classical
  obtain ⟨_,eqn⟩ := F16.one_sub_cox_bijective Q.cs Q.chi
  have hx := congrArg (fun z : Label Q => z i) (eqn a)
  change (xv Q.chi a) i - (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) i = a i at hx
  rw [grp_mul] at hx
  cases F with
  | S =>
    rw [show reflectLabel Q .S a = grp Q (Q.chi.prod true) a from Sphi_black Q hb]
    simp only [HXRF.lam]
    rw [xv_black,map_neg]
    simp only [cw,prod_twice,Finsupp.neg_apply,ortSign]
    cases hi : Q.chi.colour i with
    | false =>
      rw [colour_coeff_away Q true i (by simp [hi])] at hx
      simp [InJ,hi]; linarith
    | true =>
      rw [colour_coeff_away Q false i (by simp [hi])]
      simp [InJ,hi]
  | SR =>
    rw [SRphi_white Q ha hb]
    simp only [HXRF.lam]
    rw [xv_white,map_neg]
    simp only [cw,prod_twice,Finsupp.neg_apply,ortSign,one_mul]
    cases hi : Q.chi.colour i with
    | false =>
      rw [colour_coeff_away Q true i (by simp [hi])]
      simp [InJ,hi]
    | true =>
      rw [colour_coeff_away Q false i (by simp [hi]) (xv Q.chi a)]
      simp [InJ,hi]; linarith

theorem signed_sum_nonneg {F : Refl} {s : Finset (Label Q)} (hs : OrthantAtom Q F s) (i : Q.B) :
    0 ≤ ortSign F * (∑ a ∈ s, HXRF.lam Q a) i := by
  classical
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hs.1).2.1
  have hga := (gamma_spec Q _).mp (Finset.mem_filter.mp hs.1).1 |>.1 ha
  have e := pair_lam_coord Q hga (hs.2 a ha) i
  have hn : 0 ≤ ortSign F * (HXRF.lam Q a i + HXRF.lam Q (reflectLabel Q F a) i) := by
    rw [e]
    split_ifs with hi
    · exact coeff_nonneg_away Q (K := Finset.univ) ⟨hga,by simp [Supported]⟩ (hs.2 a ha i hi)
    · exact le_rfl
  rw [← atom_pair Q hs.1 ha]
  by_cases h : a = reflectLabel Q F a
  · rw [← h] at hn
    simp only [labelPair,← h,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton]
    linarith [mul_add (ortSign F) (HXRF.lam Q a i) (HXRF.lam Q a i)]
  · simpa [labelPair,h] using hn

theorem nonzero_lam_sum {F : Refl} {s : Finset (Label Q)} (hs : OrthantAtom Q F s) :
    (∑ a ∈ s, HXRF.lam Q a) ≠ 0 := by
  classical
  intro he
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hs.1).2.1
  have ez := congrArg (fromLambda Q) he
  simp only [map_sum,fromLambda_lam,map_zero] at ez
  have hface := face_from_gamma Q (Finset.mem_filter.mp hs.1).1
  have empty : FaceOn Q Finset.univ ∅ := ⟨by simp,by simp⟩
  have h := support_in_other_cone Q hface empty
    (show UsesLabel Q s a 0 from ⟨ha,fun _ => 1,by simp,zero_lt_one,by simpa using ez.symm⟩)
    (show ConePoint Q ∅ 0 from ⟨fun _ => 0,by simp,by simp⟩)
  exact Finset.notMem_empty _ h

noncomputable def chartTotal (F : Refl) : (Q.B → ℝ) →ₗ[ℝ] ℝ :=
  ortSign F • ∑ i : Q.B, LinearMap.proj i

theorem chartTotal_apply (F : Refl) (x : Q.B → ℝ) : chartTotal Q F x = ∑ i, ortSign F * x i := by
  simp [chartTotal,Finset.mul_sum,LinearMap.sum_apply,LinearMap.proj_apply]

theorem atom_total {F : Refl} {s : Finset (Label Q)} (hs : OrthantAtom Q F s) :
    chartTotal Q F (position Q s) = 1 := by
  classical
  let l := ∑ a ∈ s, HXRF.lam Q a
  have e (i : Q.B) : ortSign F * l i = |l i| := by
    have hn := signed_sum_nonneg Q hs i
    change 0 ≤ ortSign F * l i at hn
    cases F with
    | S =>
      change -1 * l i = |l i|
      change 0 ≤ -1 * l i at hn
      rw [abs_of_nonpos (by linarith : l i ≤ 0)]; ring
    | SR =>
      change 1 * l i = |l i|
      change 0 ≤ 1 * l i at hn
      rw [abs_of_nonneg (by linarith : 0 ≤ l i),one_mul]
  have hr : radius Q s ≠ 0 := by
    intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun (i : Q.B) _ => abs_nonneg (l i))).mp h
    apply nonzero_lam_sum Q hs
    ext i
    exact abs_eq_zero.mp (hz i (Finset.mem_univ _))
  rw [position,map_smul,chartTotal_apply]
  change (chartScale Q s)⁻¹ * (∑ i, ortSign F * l i) = 1
  simp_rw [e]
  change (chartScale Q s)⁻¹ * radius Q s = 1
  rw [chartScale,ite_eq_right hr,inv_mul_cancel₀ hr]

def chartData (F : Refl) (x : Q.B → ℝ) : Prop :=
  grp Q (Q.chi.prod (turnColour F)) (rootPoint Q x) = rootPoint Q x ∧
    (∀ i, InJ Q F i → 0 ≤ (rootPoint Q x) i) ∧ chartTotal Q F x = 1

theorem reflect_inj {F : Refl} {a b : Label Q} (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs)
    (h : reflectLabel Q F a = reflectLabel Q F b) : a = b := by
  simpa only [reflected_invol Q ha,reflected_invol Q hb] using congrArg (reflectLabel Q F) h

theorem atom_data {F : Refl} {s : Finset (Label Q)} (hs : OrthantAtom Q F s) : chartData Q F (position Q s) := by
  classical
  have hs' := Finset.mem_filter.mp hs.1
  have hpos := ((gamma_spec Q _).mp hs'.1).1
  refine ⟨?_,?_,atom_total Q hs⟩
  · rw [rootPoint_position,map_smul,map_sum]
    congr 1
    calc
      _ = ∑ a ∈ s, reflectLabel Q F a := Finset.sum_congr rfl fun a ha => (reflected_linear Q (hpos ha) (hs.2 a ha)).symm
      _ = ∑ a ∈ s.image (reflectLabel Q F), a := by
        rw [Finset.sum_image (fun a ha b hb he => reflect_inj Q (hpos ha) (hpos hb) he)]
      _ = _ := by rw [hs'.2.2.1]
  · intro i hi
    rw [rootPoint_position,Finsupp.smul_apply,smul_eq_mul,coeff_sum]
    apply mul_nonneg (inv_pos.mpr (chartScale_pos Q s)).le
    exact Finset.sum_nonneg fun a ha => coeff_nonneg_away Q (K := Finset.univ) ⟨hpos ha,by simp [Supported]⟩ (hs.2 a ha i hi)

theorem hull_data {F : Refl} {x : Q.B → ℝ} (hx : x ∈ chartHull Q F) : chartData Q F x := by
  apply convexHull_min (t := {x | chartData Q F x}) _ _ hx
  · rintro _ ⟨s,hs,rfl⟩
    exact atom_data Q hs
  · intro p hp q hq a b ha hb hab
    obtain ⟨ep,np,tp⟩ := hp
    obtain ⟨eq,nq,tq⟩ := hq
    change chartData Q F (a • p + b • q)
    unfold chartData
    simp only [map_add,map_smul,ep,eq,tp,tq,smul_eq_mul,mul_one,hab,Finsupp.add_apply,Finsupp.smul_apply]
    refine ⟨trivial,?_,trivial⟩
    intro i hi
    exact add_nonneg (mul_nonneg ha (np i hi)) (mul_nonneg hb (nq i hi))

theorem orthant_support {F : Refl} {z : Label Q}
    (hfix : grp Q (Q.chi.prod (turnColour F)) z = z) (hn : ∀ i, InJ Q F i → 0 ≤ z i) :
    ∃ (S : Finset (Label Q)) (t : Label Q → ℝ), FaceOn Q Finset.univ S ∧
      (∀ a ∈ S, ∀ i, InJ Q F i → a ≠ -simpleRoot i) ∧ (∀ a ∈ S, 0 < t a) ∧
      z = ∑ a ∈ S, t a • a ∧ S.image (reflectLabel Q F) = S ∧
      ∀ a ∈ S, t (reflectLabel Q F a) = t a := by
  classical
  obtain ⟨D,hD⟩ := chamber_cover Q z
  let t := fun a => coord Q D a z
  let S := D.val.filter (fun a => 0 < t a)
  have sub : S ⊆ D.val := Finset.filter_subset _ _
  have pos (a) (ha : a ∈ S) : 0 < t a := (Finset.mem_filter.mp ha).2
  have face : FaceOn Q Finset.univ S := ⟨fun a ha => (chamber_face Q D).1 a (sub ha),
    fun a ha b hb => (chamber_face Q D).2 a (sub ha) b (sub hb)⟩
  have ez : z = ∑ a ∈ S, t a • a := by
    calc
      z = ∑ a ∈ D.val, t a • a := (expand_chart Q D z).symm
      _ = _ := (Finset.sum_subset sub fun a ha hm => by
        have h := hD a ha
        have ht : ¬ 0 < t a := fun h' => hm (Finset.mem_filter.mpr ⟨ha,h'⟩)
        rw [le_antisymm (le_of_not_gt ht) h,zero_smul]).symm
  have good (a) (ha : a ∈ S) (i) (hi : InJ Q F i) : a ≠ -simpleRoot i := by
    rintro rfl
    have e := congrArg (fun v : Label Q => v i) ez
    simp only [coeff_sum,Finsupp.smul_apply,smul_eq_mul] at e
    rw [Finset.sum_eq_single_of_mem (-simpleRoot i) ha] at e
    · simp [simpleRoot] at e
      change z i = -t (-simpleRoot i) at e
      linarith only [e,pos _ ha,hn i hi]
    · intro b hb hne
      rw [(linked_negative Q i b).mp (face.2 _ ha _ hb hne.symm),mul_zero]
  let f := reflectLabel Q F
  have inv (a) (ha : a ∈ S) : f (f a) = a := reflected_invol Q (face.1 _ ha).1
  have lin (a) (ha : a ∈ S) : f a = grp Q (Q.chi.prod (turnColour F)) a :=
    reflected_linear Q (face.1 _ ha).1 (good _ ha)
  have inj : Set.InjOn f ↑S := fun _ ha _ hb he => reflect_inj Q (face.1 _ ha).1 (face.1 _ hb).1 he
  have fi : FaceOn Q Finset.univ (S.image f) := by
    have eh : S.image f = S.image (halfTurn Q Finset.univ (turnColour F)) :=
      Finset.image_congr (fun a ha => reflected_half Q (face.1 _ ha).1)
    rw [eh]; exact face_half Q face _
  have e' : z = ∑ b ∈ S.image f, t (f b) • b := by
    calc
      z = grp Q (Q.chi.prod (turnColour F)) z := hfix.symm
      _ = ∑ a ∈ S, t a • grp Q (Q.chi.prod (turnColour F)) a := by
        conv_lhs => rw [ez,map_sum]; simp only [map_smul]
      _ = _ := by
        rw [Finset.sum_image inj]
        exact Finset.sum_congr rfl fun a ha => by rw [inv a ha,lin a ha]
  have cp : ConePoint Q S z := ⟨t,fun a ha => (pos a ha).le,ez⟩
  have ipos (b) (hb : b ∈ S.image f) : 0 < t (f b) := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [inv _ ha]; exact pos _ ha
  have stable (a) (ha : a ∈ S) : f a ∈ S := by
    have hm := Finset.mem_image_of_mem f ha
    exact support_in_other_cone Q fi face ⟨hm,fun b => t (f b),fun b hb => (ipos b hb).le,ipos _ hm,e'⟩ cp
  have eqS : S.image f = S := Finset.Subset.antisymm
    (Finset.image_subset_iff.mpr stable) (fun a ha => Finset.mem_image.mpr ⟨f a,stable _ ha,inv _ ha⟩)
  refine ⟨S,t,face,good,pos,ez,eqS,?_⟩
  rw [eqS] at e'
  intro a ha
  have ec := congrArg (coord Q D a) e'
  simp only [map_sum,map_smul,smul_eq_mul] at ec
  rw [Finset.sum_eq_single_of_mem a ha] at ec
  · rw [coord_basis Q D (sub ha) (sub ha),ite_eq_left rfl,mul_one] at ec
    exact ec.symm
  · intro b hb hne
    rw [coord_basis Q D (sub ha) (sub hb),ite_eq_right hne.symm,mul_zero]

theorem orthantCoverage (F : Refl) : OrthantCoverage Q F := by
  classical
  intro x hx
  obtain ⟨fix,nn,total⟩ := hull_data Q hx
  obtain ⟨S,t,face,good,pos,ez,inv,ct⟩ := orthant_support Q fix nn
  let T := S.image (labelPair Q F)
  have hgamma := gamma_from_face Q face
  have sub (s) (hs : s ∈ T) : s ⊆ S := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    exact pair_subset Q inv ha
  have hT (s) (hs : s ∈ T) : OrthantAtom Q F s := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    have hsub := pair_subset Q inv ha
    exact ⟨pair_atom Q ((gammaC_isComplex Q.cs Q.chi).2 _ hgamma _ hsub),fun b hb => good b (hsub hb)⟩
  have cover : T.biUnion id = S := by
    ext a
    constructor
    · intro h
      obtain ⟨s,hs,ha⟩ := Finset.mem_biUnion.mp h
      exact sub s hs ha
    · intro ha
      exact Finset.mem_biUnion.mpr ⟨labelPair Q F a,Finset.mem_image_of_mem _ ha,Finset.mem_insert_self ..⟩
  have disj : ∀ s ∈ T, ∀ v ∈ T, s ≠ v → Disjoint (id s) (id v) := by
    intro s hs v hv hne
    exact Finset.disjoint_left.mpr fun a ha hb =>
      hne ((atom_pair Q (hT s hs).1 ha).symm.trans (atom_pair Q (hT v hv).1 hb))
  let weight (s : Finset (Label Q)) : ℝ := if h : s.Nonempty then t h.choose else 0
  have wc (s) (hs : s ∈ T) (a) (ha : a ∈ s) : weight s = t a := by
    have hn : s.Nonempty := ⟨a,ha⟩
    dsimp only [weight]
    rw [dif_pos hn]
    have hp := atom_pair Q (hT s hs).1 hn.choose_spec
    rw [← hp] at ha
    rcases Finset.mem_insert.mp ha with h | h
    · rw [h]
    · rw [Finset.mem_singleton.mp h,ct _ (sub _ hs hn.choose_spec)]
  let c := fun s => weight s * chartScale Q s
  have hsum : x = ∑ s ∈ T, c s • position Q s := by
    apply rootPoint_injective Q
    rw [map_sum,ez,← cover,Finset.sum_biUnion disj]
    refine Finset.sum_congr rfl fun s hs => ?_
    change (∑ a ∈ s, t a • a) = _
    rw [map_smul,rootPoint_position,smul_smul]
    have he : c s * (chartScale Q s)⁻¹ = weight s := by
      dsimp [c]; rw [mul_assoc,mul_inv_cancel₀ (chartScale_pos Q s).ne',mul_one]
    rw [he,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [wc s hs a ha]
  refine ⟨T,c,cover ▸ hgamma,?_,?_,hsum⟩
  · intro s hs
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp (hT s hs).1).2.1
    exact ⟨hT s hs,mul_pos (by rw [wc s hs a ha]; exact pos a (sub _ hs ha)) (chartScale_pos Q s)⟩
  · calc
      ∑ s ∈ T, c s = ∑ s ∈ T, chartTotal Q F (c s • position Q s) := Finset.sum_congr rfl fun s hs => by
        rw [map_smul,atom_total Q (hT s hs),smul_eq_mul,mul_one]
      _ = chartTotal Q F x := by rw [← map_sum,← hsum]
      _ = 1 := total

theorem sheetFanModel : SheetFanModel := by
  intro Q F u L tb b z hscope g hg
  refine ⟨clusterBases Q, directedGalleries Q, orthantCoverage Q F, ?_, edge_incidence Q F u (g*b)⟩
  cases F with
  | S => exact rootClauseS Q u (g*b)
  | SR => exact rootClauseSR_of_rotation Q ((rotationFactors_iff_parity Q).mpr (rotationParity Q)) u (g*b)

end U09pAux

theorem unitProof_SheetPath : SheetPath := by
  exact U09pAux.sheetPath_of_fanModel U09pAux.sheetFanModel

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

--  2. Lemma 2: for a face of Omega with f F-fixed and m moved atoms, the f + 2m labels span a space of dimension f + 2m
--     inside span{M_c : c in T} + span{P_c : c moved}, of dimension <= (f + m) + m; equality forces the P_c of the moved
--     atoms to be independent.  For a face of U_beta the P_c lie in E' (the sheet condition).
--  3. dim E' = n - |L| = 1 (the hypothesis `L.card + 1 = Fintype.card Q.B`): an edge of U_beta has at most one moved atom,
--     so one end is F-fixed (`IsFFixed`: its vertices carry one root).
--  Lean plan: (i) from `{A, B} ∈ Ublk` on a sheet, read the roots of A, B as cluster labels; (ii) if both ends have two
--  roots, produce two independent vectors P_A, P_B in a 1-dimensional E' (contradiction via `finrank`).

namespace U09fAux

/-- The stabilizer of the other vertices of a CPF face moves the chosen point. -/
theorem separate (Q : CoxFactor) (s : Finset (CPFVtx Q.B))
    (hs : s ∈ cpf Q.cs Q.chi) (x : CPFVtx Q.B) (hx : x ∈ s) :
    ∃ w : Q.G, grp Q w x.pt ≠ x.pt ∧
      ∀ y ∈ s, y ≠ x → grp Q w y.pt = y.pt := by
  classical
  let t := s.erase x
  have ht : t ∈ cpf Q.cs Q.chi :=
    (cpf_isComplex Q.cs Q.chi).2 s hs t (Finset.erase_subset _ _)
  have hsx := (cpf_isComplex Q.cs Q.chi).2 s hs {x} (Finset.singleton_subset_iff.mpr hx)
  have hl : {x} ∈ link (cpf Q.cs Q.chi) t := by
    apply Finset.mem_filter.mpr
    exact ⟨hsx, by simp [t], by simpa [t, Finset.insert_erase hx] using hs⟩
  have hxlink : x ∈ verts (link (cpf Q.cs Q.chi) t) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{x}, hl, by simp⟩, hl⟩
  obtain ⟨P, Φ, hP, _, hΦ, _, heq⟩ := F65.face_link_rev Q t ht
  obtain ⟨⟨j, v⟩, hv, hvx⟩ := hΦ.surjOn hxlink
  let g : ∀ i, (P.Q i).G := fun i => (P.Q i).chi.prod true * (P.Q i).chi.prod false
  let p : PVtx P := toLex ⟨j, v⟩
  have hvp : p ∈ verts (cpfP P) := hv
  have he := heq g p hvp
  have hmove : pact P g p ≠ p := by
    intro hh
    have h : (Sigma.mk j (act (P.Q j).cs (g j) v) : Σ i, CPFVtx (P.Q i).B) = ⟨j, v⟩ :=
      congrArg ofLex hh
    exact F67.Fix.act_cox_ne (P.Q j) v ((F50.Common.mem_verts_cpfP P j v).1 hvp)
      (eq_of_heq (Sigma.mk.inj h).2)
  have hp : Φ p = x := hvx
  rw [hp] at he
  refine ⟨pelt P g, ?_, ?_⟩
  · intro hfix
    have ha : act Q.cs (pelt P g) x = x := by
      cases x
      exact congrArg _ hfix
    exact hmove (hΦ.injOn (F50.Common.pact_mem_verts P g p hvp) hvp (he.trans (ha.trans hp.symm)))
  · intro y hy hyx
    have hy' : y ∈ t := Finset.mem_erase.mpr ⟨hyx, hy⟩
    exact congrArg CPFVtx.pt ((mem_stabF_iff Q.cs Q.chi t ht _).mp
      (F50.Common.mem_stabF_pelt Q.cs Q.chi t P hP g) y hy')

noncomputable def rootAction (Q : CoxFactor) : F16.Refl → (Q.B →₀ ℝ) → (Q.B →₀ ℝ)
  | .S => Sphi Q.chi
  | .SR => Sphi Q.chi ∘ Rphi Q.chi

theorem piece_action (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (v : CPFVtx Q.B) :
    pieceT Q (some F) u 1 v = Fx Q.chi F (act Q.cs u v) := by
  have hd : dact (1 : Equiv.Perm Q.B) v = v := by
    cases v with
    | mk a y => change CPFVtx.mk (Finsupp.mapDomain id a) (Finsupp.mapDomain id y) = _
                simp only [Finsupp.mapDomain_id]
  simp only [pieceT, Function.comp_apply, hd, FxO]

theorem piece_root (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (v : CPFVtx Q.B) :
    (pieceT Q (some F) u 1 v).root = rootAction Q F v.root := by
  rw [piece_action]
  cases F <;> rfl

theorem piece_pt (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (v : CPFVtx Q.B)
    (hv : v ∈ verts (cpf Q.cs Q.chi)) (hm : rootAction Q F v.root ≠ v.root) :
    (pieceT Q (some F) u 1 v).pt = -grp Q u v.pt := by
  classical
  rw [piece_action]
  have hv' := F18.OptApi.act_mem_verts Q.cs Q.chi u v hv
  cases F with
  | S =>
    have hn : ¬ ∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i := by
      intro h
      apply hm
      simp [rootAction, Sphi, h]
    change (Sx _ _).pt = _
    rw [F44.sx_eq Q.cs Q.chi _ hv']
    split_ifs with h
    · exact (hn h).elim
    · rfl
  | SR =>
    have hn : ¬ ∃ i, Q.chi.colour i = true ∧ v.root = -simpleRoot i := by
      rintro ⟨i, hi, hv⟩
      apply hm
      simpa only [rootAction, Function.comp_apply, hv] using F44.Vert.srphi_neg_black Q.chi hi
    change (SRx _ _).pt = _
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hv').2]
    split_ifs with h
    · exact (hn h).elim
    · rfl

/-- In a moved atom a vertex and its image are distinct, and their point difference is fixed. -/
theorem movedPair (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (A : AtomOf (CPFVtx Q.B))
    (ha : A.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1)) (hm : ¬ IsFFixed Q A) :
    ∃ x ∈ A.val, ∃ y ∈ A.val, x ≠ y ∧ grp Q u (x.pt - y.pt) = x.pt - y.pt := by
  classical
  let T := pieceT Q (some F) u 1
  obtain ⟨haF, ⟨x, hx⟩, hi⟩ := atoms_spec _ _ _ ha
  have hmem (v) (hv : v ∈ A.val) : T v ∈ A.val := by
    rw [← hi]
    exact Finset.mem_image_of_mem _ hv
  have hx' : T x ∈ A.val := hmem _ hx
  have hxv := cpf_face_subset_verts Q.cs Q.chi _ haF hx
  have hxv' := cpf_face_subset_verts Q.cs Q.chi _ haF hx'
  have hne : T x ≠ x := by
    intro h
    have hsx := (cpf_isComplex Q.cs Q.chi).2 _ haF {x} (Finset.singleton_subset_iff.mpr hx)
    have he : {x} = A.val := (Finset.mem_filter.mp ha).2.2.2 _ hsx
      (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _) (by change Finset.image T {x} = {x}; simp [h])
    apply hm
    simp [IsFFixed, ← he]
  have hneRoot : rootAction Q F x.root ≠ x.root := fun h =>
    hne (cpf_root_injOn Q.cs Q.chi _ haF _ hx' _ hx ((piece_root ..).trans h))
  have hroot2 : rootAction Q F (T x).root = x.root := by
    have haPos := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).1 hxv).1
    rw [show (T x).root = rootAction Q F x.root from piece_root ..]
    cases F
    · exact F44.Bridge.sphi_sphi Q.cs Q.chi haPos
    · exact F44.Bridge.srphi_srphi Q.cs Q.chi haPos
  have h2 : T (T x) = x := cpf_root_injOn Q.cs Q.chi _ haF _ (hmem _ hx') _ hx
    ((piece_root ..).trans hroot2)
  have hneRoot' : rootAction Q F (T x).root ≠ (T x).root := by
    rw [hroot2, show (T x).root = rootAction Q F x.root from piece_root ..]
    exact Ne.symm hneRoot
  have hp : (T x).pt = -grp Q u x.pt := piece_pt Q F u x hxv hneRoot
  have hp' : (T (T x)).pt = -grp Q u (T x).pt := piece_pt Q F u (T x) hxv' hneRoot'
  rw [h2] at hp'
  refine ⟨x, hx, T x, hx', hne.symm, ?_⟩
  rw [map_sub]
  calc
    _ = -grp Q u (T x).pt - (-grp Q u x.pt) := by abel
    _ = _ := congrArg₂ (· - ·) hp'.symm hp.symm

/-- For a fixed vector of a corank-one normal form, the remaining simple pairing detects zero. -/
theorem fixed_detect (Q : CoxFactor) (L : Finset Q.B) (u : Q.G) (hn : IsNF Q L u 1)
    (k : Q.B) (hk : ∀ i, i ∉ L → i = k) (v : Q.B →₀ ℝ)
    (hv : grp Q u v = v) (hz : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) v = 0) : v = 0 := by
  have hd : dlin Q 1 v = v := by
    change Finsupp.mapDomain id v = v
    exact Finsupp.mapDomain_id
  have hp : pLin Q u 1 v = v := by
    simpa only [pLin, LinearMap.comp_apply, hd] using hv
  have hnode (i : Q.B) : grp Q (Q.cs.simple i) v = v := by
    by_cases hi : i ∈ L
    · exact ((hn.2.2 v).mp hp).1 i hi
    · rw [hk i hi, grp, F16.Glue.geometricRepresentation_simple_apply, hz]
      simp
  have hall (w : Q.G) : grp Q w v = v := by
    apply Q.cs.simple_induction (p := fun w => grp Q w v = v) w hnode
    · exact F16.Glue.geometricRepresentation_one_apply Q.cs v
    · intro a b ha hb
      rw [grp, F16.Glue.geometricRepresentation_mul_apply]
      change grp Q a (grp Q b v) = v
      rw [hb, ha]
  exact F16.Glue.lemma0_fix Q.cs Q.chi v (hall _)

theorem fixed_multiple (Q : CoxFactor) (L : Finset Q.B) (u : Q.G) (hn : IsNF Q L u 1)
    (hc : L.card + 1 = Fintype.card Q.B) {v w : Q.B →₀ ℝ} (hv0 : v ≠ 0)
    (hv : grp Q u v = v) (hw : grp Q u w = w) : ∃ c : ℝ, w = c • v := by
  classical
  have hcard : Lᶜ.card = 1 := by rw [Finset.card_compl]; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  have hout (i : Q.B) (hi : i ∉ L) : i = k := by
    have hmem : i ∈ Lᶜ := Finset.mem_compl.mpr hi
    simpa only [hk, Finset.mem_singleton] using hmem
  let f := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k)
  have hden : f v ≠ 0 := fun h => hv0 (fixed_detect Q L u hn k hout v hv h)
  refine ⟨f w / f v, sub_eq_zero.mp (fixed_detect Q L u hn k hout _ ?_ ?_)⟩
  · rw [map_sub, map_smul, hw, hv]
  · change f (w - (f w / f v) • v) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hden, sub_self]

theorem fixedEnd_of_edge (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
    (hn : IsNF Q L u 1) (hc : L.card + 1 = Fintype.card Q.B)
    (A B : AtomOf (CPFVtx Q.B)) (hne : A ≠ B)
    (he : {A, B} ∈ piece Q (some F) u 1) : IsFFixed Q A ∨ IsFFixed Q B := by
  classical
  by_contra! h
  let T := pieceT Q (some F) u 1
  let Y := cpf Q.cs Q.chi
  change {A, B} ∈ orbitC Y T at he
  obtain ⟨hsub, hface⟩ := Finset.mem_filter.mp he
  have hat (C : AtomOf (CPFVtx Q.B)) (hC : C ∈ ({A, B} : Finset _)) : C.val ∈ atoms Y T := by
    obtain ⟨s, hs, heq⟩ := Finset.mem_map.mp ((Finset.mem_powerset.mp hsub) hC)
    have heq' : s = C.val := congrArg AtomOf.val heq
    rwa [← heq']
  have hA := hat A (by simp)
  have hB := hat B (by simp)
  have hd := Finset.disjoint_left.mp (F43.atoms_disjoint Y T (cpf_isComplex Q.cs Q.chi) hA hB
    (fun heq => hne (by cases A; cases B; congr)))
  let s := A.val ∪ B.val
  have hs : s ∈ Y := by simpa [s] using hface
  obtain ⟨a, ha, a', ha', haa, hda⟩ := movedPair Q F u A hA h.1
  obtain ⟨b, hb, b', hb', hbb, hdb⟩ := movedPair Q F u B hB h.2
  have hsa : a ∈ s := Finset.mem_union_left _ ha
  have hsa' : a' ∈ s := Finset.mem_union_left _ ha'
  have hsb : b ∈ s := Finset.mem_union_right _ hb
  have hsb' : b' ∈ s := Finset.mem_union_right _ hb'
  have hda0 : a.pt - a'.pt ≠ 0 := by
    obtain ⟨g, hga, hga'⟩ := separate Q s hs a hsa
    intro hzero
    have hp := sub_eq_zero.mp hzero
    apply hga
    rw [hp, hga' a' hsa' haa.symm]
  obtain ⟨c, hrel⟩ := fixed_multiple Q L u hn hc hda0 hda hdb
  obtain ⟨g, hgb, hfix⟩ := separate Q s hs b hsb
  have hga := hfix a hsa (fun eq => hd ha (eq.symm ▸ hb))
  have hga' := hfix a' hsa' (fun eq => hd ha' (eq.symm ▸ hb))
  have hgb' := hfix b' hsb' hbb.symm
  have hh := congrArg (grp Q g) hrel
  simp only [map_sub, map_smul, hga, hga', hgb'] at hh
  exact hgb (sub_left_inj.mp (hh.trans hrel.symm))

end U09fAux

theorem unitProof_FixedEnd : FixedEnd := by
  classical
  intro Q _ F u L tb b z hscope hc A B hAB hedge
  exact U09fAux.fixedEnd_of_edge Q F u L hscope.1 hc A B hAB (Finset.mem_filter.mp hedge).1

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

--  0. `d = dim K <= 0`, so every face of K (hence of U_beta and O_beta) has at most one atom.
--  1. Non-first block (z != 1): kap(b) > 0 = kap(c_w^-1), so `tb` puts the block of `c_w⁻¹` earlier; the empty face lies in
--     it, hence in O_beta.  With the empty face old, the relative chains of (U, O) live in degree 0 only, free; so
--     H_*(U, O) is free and zero outside degree 0, and degree 0 = d when d = 0 (when d = -1, U = O = {∅}: all zero).

--  2. First block (z = 1): no block precedes (kap = 0 is the least value and `tb` is constant only on the coset), so O_beta
--     is empty (void) and the step is the augmented homology of U_beta: d = -1: U = {∅}, H_(-1) = ℤ free in degree d;

--     surjection onto ℤ that splits): zero outside degree 0.

--  chain complex of a 0-dimensional complex.

namespace U20aAux

theorem piece_isComplex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem empty_inBlock (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) :
    InBlock Q L b ∅ :=
  ⟨1, Subgroup.one_mem _, by simp [InSheet]⟩

theorem empty_mem_old (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) (htb : IsBlockOrder Q L tb)
    (hmin : IsBlockMin Q L b z) (hz : z ≠ 1) :
    ∅ ∈ Oblk Q F u δ L tb b := by
  classical
  let b₁ := (cw Q)⁻¹
  have hfirst : kap Q L b₁ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact ⟨1, Subgroup.one_mem _, by simp [b₁]⟩
  have hpos : 0 < kap Q L b := by
    rw [← hmin.2]
    apply Nat.pos_of_ne_zero
    exact fun hlen => hz (Q.cs.length_eq_zero_iff.mp hlen)
  have hbefore : tb b₁ < tb b := htb.2 b₁ b (hfirst ▸ hpos)
  have hK := (piece_isComplex Q F u δ).1
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨hK, empty_inBlock Q L b⟩,
    Finset.mem_filter.mpr ⟨hK, b₁, hbefore, empty_inBlock Q L b₁⟩⟩

variable {V : Type*} [LinearOrder V]

/-- A pair `(U, O)` with the empty face old and every face of `U` of card at most `d + 1 ≤ 1` has a free step
concentrated in degree `d`. -/
theorem step_le0 (U O : Finset (Finset V)) (hOld : ∅ ∈ O) (d : ℤ) (hd : d ≤ 0)
    (size : ∀ s ∈ U, (s.card : ℤ) ≤ d + 1) : StepGood U O d := by
  classical
  have hE : ∀ n : ℤ, n ≠ d → IsEmpty (faces (U \ O) n) := by
    intro n hn
    constructor
    intro t
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
    obtain ⟨hu, ho⟩ := Finset.mem_sdiff.mp ht
    have hs := size _ hu
    have hne : t.val.card ≠ 0 := by
      intro h
      exact ho ((Finset.card_eq_zero.mp h) ▸ hOld)
    omega
  constructor
  · intro n hn
    let _ := hE n hn
    infer_instance
  · let _ := hE (d + 1) (by omega)
    have hb : relBd U O (d + 1) d = 0 := by
      apply LinearMap.ext
      intro c
      calc
        relBd U O (d + 1) d c = relBd U O (d + 1) d 0 :=
          congrArg _ (Subsingleton.elim c 0)
        _ = 0 := map_zero _
    let Z := LinearMap.ker (relBd U O d (d - 1))
    have hB : (LinearMap.range (relBd U O (d + 1) d)).comap Z.subtype = ⊥ := by
      rw [LinearMap.range_eq_bot.mpr hb, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
    exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hB).symm

/-- The minimum of the first block has length zero, and every block of length zero
is in the same coset. -/
theorem old_eq_empty_of_first (Q : CoxFactor) (F : F16.Refl) (u : Q.G)
    (δ : Equiv.Perm Q.B) (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G)
    (htb : IsBlockOrder Q L tb) (hmin : IsBlockMin Q L b 1) :
    Oblk Q F u δ L tb b = ∅ := by
  classical
  have hb0 : kap Q L b = 0 := hmin.2.symm.trans (by simp)
  have noEarlier (c : Q.G) : ¬ tb c < tb b := by
    intro hc
    have hc0 : kap Q L c = 0 := by
      by_contra h
      exact (not_lt_of_ge hc.le) (htb.2 b c (hb0 ▸ Nat.pos_of_ne_zero h))
    have hw : ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g * c * cw Q) = 0 := by
      let S : Set ℕ := {n | ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g * c * cw Q) = n}
      have hS : S.Nonempty := ⟨_, 1, Subgroup.one_mem _, rfl⟩
      have hs := Nat.sInf_mem hS
      change sInf S = 0 at hc0
      rw [hc0] at hs
      exact hs
    obtain ⟨gb, hgb, heqb⟩ := hmin.1
    obtain ⟨gc, hgc, hlen⟩ := hw
    have heqc := Q.cs.length_eq_zero_iff.mp hlen
    have repr (a g : Q.G) (h : g * a * cw Q = 1) : a = g⁻¹ * (cw Q)⁻¹ := by
      calc
        a = g⁻¹ * (g * a * cw Q) * (cw Q)⁻¹ := by simp [mul_assoc]
        _ = _ := by simp [h]
    have hcoset : c * b⁻¹ ∈ F16.parabolic Q.cs ↑L := by
      have hprod : c * b⁻¹ = gc⁻¹ * gb := by
        rw [repr c gc heqc, repr b gb heqb.symm]
        simp [mul_assoc]
      rw [hprod]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hgc) hgb
    exact (ne_of_lt hc) ((htb.1 b c).2 hcoset).symm
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨c, hc, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
  exact noEarlier c hc

/-- A vertex supplies a coefficient-one preimage of the empty face under augmentation. -/
theorem augmentation_surjective (U : Finset (Finset V)) (hEmpty : ∅ ∈ U)
    (v : V) (hv : {v} ∈ U) : Function.Surjective (relBd U ∅ 0 (-1)) := by
  classical
  let s₀ : faces (U \ ∅) 0 := ⟨{v}, by simp [faces, hv]⟩
  let t₀ : faces (U \ ∅) (-1) := ⟨∅, by simp [faces, hEmpty]⟩
  intro z
  refine ⟨Pi.single s₀ (z t₀), ?_⟩
  funext t
  have ht : t = t₀ := by
    apply Subtype.ext
    exact Finset.card_eq_zero.mp (by simpa using (Finset.mem_filter.mp t.property).2)
  subst t
  change ((bdMatrix (U \ ∅) 0 (-1)).mulVec (Pi.single s₀ (z t₀))) t₀ = z t₀
  rw [Matrix.mulVec_single]
  have hfilter : ({v} : Finset V).filter (fun w => w < v) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwv, hlt⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_singleton.mp hwv with rfl
    exact (lt_irrefl _) hlt
  simp [bdMatrix, sign, s₀, t₀, hfilter]

/-- With void old part, the only extra chain group to account for is in degree `-1`. -/
theorem step_void_le0 (U : Finset (Finset V)) (hEmpty : ∅ ∈ U) (d : ℤ)
    (hd : d ≤ 0) (size : ∀ s ∈ U, (s.card : ℤ) ≤ d + 1)
    (vertex : d = 0 → ∃ v : V, ({v} : Finset V) ∈ U) : StepGood U ∅ d := by
  classical
  have noFaces (n : ℤ) (hn : n < -1 ∨ d < n) : IsEmpty (faces (U \ ∅) n) := by
    constructor
    intro t
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
    have hs := size _ (Finset.mem_sdiff.mp ht).1
    omega
  constructor
  · intro n hn
    by_cases h : n < -1 ∨ d < n
    · let _ := noFaces n h
      infer_instance
    · have hd0 : d = 0 := by omega
      have hn1 : n = -1 := by omega
      subst d
      subst n
      obtain ⟨v, hv⟩ := vertex rfl
      have hB : LinearMap.range (relBd U ∅ ((-1 : ℤ) + 1) (-1)) = ⊤ :=
        LinearMap.range_eq_top.mpr (augmentation_surjective U hEmpty v hv)
      change Subsingleton (_ ⧸ _)
      rw [hB, Submodule.comap_top]
      infer_instance
  · let _ := noFaces (d + 1) (Or.inr (by omega))
    have hb : relBd U ∅ (d + 1) d = 0 := by
      apply LinearMap.ext
      intro c
      calc
        relBd U ∅ (d + 1) d c = relBd U ∅ (d + 1) d 0 :=
          congrArg _ (Subsingleton.elim c 0)
        _ = 0 := map_zero _
    let Z := LinearMap.ker (relBd U ∅ d (d - 1))
    have hB : (LinearMap.range (relBd U ∅ (d + 1) d)).comap Z.subtype = ⊥ := by
      rw [LinearMap.range_eq_bot.mpr hb, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
    exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hB).symm

end U20aAux

theorem unitProof_CoreTwLe0_rel : CoreTwLe0_rel := by
  classical
  intro hF0 Q F u δ L hTw hd tb htb b z hmin hcore _
  have size : ∀ s ∈ Ublk Q F u δ L b, (s.card : ℤ) ≤ dim (piece Q (some F) u δ) + 1 := by
    intro s hs
    have hm := (Finset.mem_filter.mp hs).1
    have hle := Finset.le_sup (f := Finset.card) hm
    unfold dim
    omega
  unfold CoreAt
  by_cases hz : z = 1
  · subst z
    rw [U20aAux.old_eq_empty_of_first Q F u δ L tb b htb hmin]
    have hEmpty : ∅ ∈ Ublk Q F u δ L b :=
      Finset.mem_filter.mpr ⟨(U20aAux.piece_isComplex Q F u δ).1, U20aAux.empty_inBlock Q L b⟩
    exact U20aAux.step_void_le0 _ hEmpty _ hd size
      (fun hd0 => hF0 Q F u δ L hTw hd0 b hmin hcore)
  · exact U20aAux.step_le0 _ _ (U20aAux.empty_mem_old Q F u δ L tb b z htb hmin hz) _ hd size

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

--  0. d = 1: every face of U_beta has at most two atoms; O_beta is a subcomplex of U_beta (InBlock is closed under subsets).
--  1. H_i(U, O) = 0 for i >= 2 (no faces) and H_1(U, O) = ker(C_1 -> C_0) is a submodule of a free ℤ-module of finite
--     rank, hence free.

--  Lean plan: one lemma 'graph pair': for U a complex of dimension <= 1 and O a subcomplex with ∅ ∈ O and a vertex of O on
--  every component, StepGood U O 1; one lemma for O = ∅ with U connected and nonempty.

namespace U20bAux

variable {V : Type*} [LinearOrder V]

/-- The coordinate chain of a vertex, restricted to the relative faces. -/
def vertex (D : Finset (Finset V)) (x : V) : Chains D 0 :=
  fun t => if t.val = {x} then 1 else 0

theorem edge_column (D : Finset (Finset V)) {x y : V} (hxy : x < y)
    (h : ({x, y} : Finset V) ∈ D) :
    vertex D y - vertex D x ∈ LinearMap.range (bd D 1 0) := by
  classical
  have hne := ne_of_lt hxy
  let e : faces D 1 := ⟨{x, y}, Finset.mem_filter.mpr ⟨h, by simp [hne]⟩⟩
  refine ⟨fun j => if j = e then 1 else 0, ?_⟩
  funext t
  change (∑ j : faces D 1, bdMatrix D 1 0 t j * (if j = e then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∑ v ∈ ({x, y} : Finset V),
    if ({x, y} : Finset V).erase v = t.val then sign {x, y} v else 0) = _
  have sx : sign {x, y} x = 1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, hxy.not_gt]
  have sy : sign {x, y} y = -1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, hxy]
  have ex : ({x, y} : Finset V).erase x = {y} := Finset.erase_insert (by simpa using hne)
  have ey : ({x, y} : Finset V).erase y = {x} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using hne.symm)]
  simp only [Finset.sum_insert (show x ∉ ({y} : Finset V) by simpa using hne),
    Finset.sum_singleton, sx, sy, ex, ey, Pi.sub_apply, vertex,
    eq_comm (a := ({y} : Finset V)) (b := t.val),
    eq_comm (a := ({x} : Finset V)) (b := t.val)]
  split_ifs <;> decide

theorem vertex_old (U O : Finset (Finset V)) {x : V} (hx : {x} ∈ O) :
    vertex (U \ O) x = 0 := by
  funext t
  have hn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp t.property).1).2
  have hne : t.val ≠ {x} := fun he => hn (he ▸ hx)
  simp [vertex, hne]

theorem edge_difference (U O : Finset (Finset V))
    (down : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O) {x y : V} (h : {x, y} ∈ U) :
    vertex (U \ O) y - vertex (U \ O) x ∈ LinearMap.range (bd (U \ O) 1 0) := by
  classical
  by_cases ho : ({x, y} : Finset V) ∈ O
  · have hx := vertex_old U O (down _ ho {x} (by simp))
    have hy := vertex_old U O (down _ ho {y} (by simp))
    simp [hx, hy]
  have he := Finset.mem_sdiff.mpr ⟨h, ho⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact edge_column _ hxy he
  · simp
  · have hh := edge_column (U \ O) hyx (by rw [Finset.pair_comm]; exact he)
    simpa only [neg_sub] using (LinearMap.range (bd (U \ O) 1 0)).neg_mem hh

theorem all_boundaries (U O : Finset (Finset V))
    (down : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O)
    (paths : ∀ x, {x} ∈ U → ∃ y, {y} ∈ O ∧
      Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ U) x y) :
    LinearMap.range (bd (U \ O) 1 0) = ⊤ := by
  classical
  let D := U \ O
  let R := LinearMap.range (bd D 1 0)
  have pathDiff {x y : V} (hp : Relation.ReflTransGen
      (fun a b : V => ({a, b} : Finset V) ∈ U) x y) :
      vertex D y - vertex D x ∈ R := by
    induction hp with
    | refl => simp
    | @tail y z _ h ih =>
      have hz : vertex D z - vertex D y ∈ R := edge_difference U O down h
      simpa only [sub_add_sub_cancel] using R.add_mem hz ih
  have hVertex (x : V) (hx : {x} ∈ U) : vertex D x ∈ R := by
    obtain ⟨y, hy, hp⟩ := paths x hx
    have h := pathDiff hp
    change vertex (U \ O) y - vertex D x ∈ R at h
    rw [vertex_old U O hy, zero_sub] at h
    simpa only [neg_neg] using R.neg_mem h
  have single (t : faces D 0) : (fun i : faces D 0 => if i = t then (1 : ℤ) else 0) ∈ R := by
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
    have hc1 : t.val.card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    have hu := (Finset.mem_sdiff.mp ht).1
    rw [hx] at hu
    convert hVertex x hu using 1
    funext i
    simp only [vertex, ← hx, Subtype.ext_iff]
  apply top_unique
  intro c _
  have h := R.sum_mem (t := Finset.univ) (fun t _ => R.smul_mem (c t) (single t))
  convert h using 1
  funext i
  simp [Finset.sum_apply, mul_ite]

theorem empty_faces (U O : Finset (Finset V)) (hOld : ∅ ∈ O)
    (size : ∀ s ∈ U, s.card ≤ 2) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    IsEmpty (faces (U \ O) n) := by
  constructor
  intro t
  obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
  obtain ⟨hu, ho⟩ := Finset.mem_sdiff.mp ht
  have hs := size _ hu
  have hn : t.val.card ≠ 0 := by
    intro h
    exact ho ((Finset.card_eq_zero.mp h) ▸ hOld)
  omega

theorem top_free (U O : Finset (Finset V)) (size : ∀ s ∈ U, s.card ≤ 2) :
    Module.Free ℤ (relHomology U O 1) := by
  classical
  let _ : IsEmpty (faces (U \ O) (1 + 1)) := by
    constructor
    intro t
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
    have hs := size _ (Finset.mem_sdiff.mp ht).1
    omega
  have hb : relBd U O (1 + 1) 1 = 0 := by
    apply LinearMap.ext
    intro c
    calc
      relBd U O (1 + 1) 1 c = relBd U O (1 + 1) 1 0 :=
        congrArg _ (Subsingleton.elim c 0)
      _ = 0 := map_zero _
  let Z := LinearMap.ker (relBd U O 1 (1 - 1))
  have hB : (LinearMap.range (relBd U O (1 + 1) 1)).comap Z.subtype = ⊥ := by
    rw [LinearMap.range_eq_bot.mpr hb, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hB).symm

/-- In a graph pair, paths to old vertices kill degree zero. In degree one
the homology is the cycle submodule itself because there are no two-faces. -/
theorem graph_step (U O : Finset (Finset V))
    (hOld : ∅ ∈ O) (down : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O)
    (size : ∀ s ∈ U, s.card ≤ 2)
    (paths : ∀ x, {x} ∈ U → ∃ y, {y} ∈ O ∧
      Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ U) x y) :
    StepGood U O 1 := by
  classical
  constructor
  · intro n hn
    by_cases h0 : n = 0
    · subst n
      apply Submodule.Quotient.subsingleton_iff.mpr
      have hr : LinearMap.range (relBd U O (0 + 1) 0) = ⊤ := all_boundaries U O down paths
      rw [hr, Submodule.comap_top]
    · let _ := empty_faces U O hOld size n h0 hn
      infer_instance
  · exact top_free U O size

theorem downBlock (Q : CoxFactor) (L : Finset Q.B) (b : Q.G)
    {s t : Finset (AtomOf (CPFVtx Q.B))} (h : InBlock Q L b s) (ht : t ⊆ s) :
    InBlock Q L b t := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨g, hg, fun A hA => hs A (ht hA)⟩

theorem downOld (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B)
    (tb : Q.G → ℕ) (b : Q.G) {s t : Finset (AtomOf (CPFVtx Q.B))}
    (h : s ∈ Oblk Q F u δ L tb b) (ht : t ⊆ s) : t ∈ Oblk Q F u δ L tb b := by
  classical
  simp only [Oblk, Kbefore, Ublk, Finset.mem_filter] at h ⊢
  obtain ⟨⟨hs, hb⟩, _, b', hlt, hb'⟩ := h
  have hc := F16.orbitC_isComplex _ (pieceT Q (some F) u δ) (F16.cpf_isComplex Q.cs Q.chi)
  have htK := hc.2 s hs t ht
  exact ⟨⟨htK, downBlock Q L b hb ht⟩, htK, b', hlt, downBlock Q L b' hb' ht⟩

theorem piece_isComplex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem empty_inBlock (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) :
    InBlock Q L b ∅ :=
  ⟨1, Subgroup.one_mem _, by simp [InSheet]⟩

theorem empty_mem_old (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) (htb : IsBlockOrder Q L tb)
    (hmin : IsBlockMin Q L b z) (hz : z ≠ 1) :
    ∅ ∈ Oblk Q F u δ L tb b := by
  classical
  let b₁ := (cw Q)⁻¹
  have hfirst : kap Q L b₁ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact ⟨1, Subgroup.one_mem _, by simp [b₁]⟩
  have hpos : 0 < kap Q L b := by
    rw [← hmin.2]
    apply Nat.pos_of_ne_zero
    exact fun hlen => hz (Q.cs.length_eq_zero_iff.mp hlen)
  have hbefore : tb b₁ < tb b := htb.2 b₁ b (hfirst ▸ hpos)
  have hK := (piece_isComplex Q F u δ).1
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨hK, empty_inBlock Q L b⟩,
    Finset.mem_filter.mpr ⟨hK, b₁, hbefore, empty_inBlock Q L b₁⟩⟩

theorem first_old_void (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G) (htb : IsBlockOrder Q L tb)
    (hmin : IsBlockMin Q L b 1) : Oblk Q F u δ L tb b = ∅ := by
  classical
  obtain ⟨⟨g, hg, he⟩, hlen⟩ := hmin
  have hk : kap Q L b = 0 := hlen.symm.trans (Q.cs.length_eq_zero_iff.mpr rfl)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨b', hlt, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
  by_cases hk' : kap Q L b' = 0
  · have hn : ({n | ∃ a ∈ F16.parabolic Q.cs ↑L, Q.cs.length (a * b' * cw Q) = n} : Set ℕ).Nonempty :=
      ⟨_, 1, Subgroup.one_mem _, rfl⟩
    obtain ⟨a, ha, hlen'⟩ := Nat.sInf_mem hn
    change Q.cs.length (a * b' * cw Q) = kap Q L b' at hlen'
    have ha' := Q.cs.length_eq_zero_iff.mp (hlen'.trans hk')
    have hab : a * b' = g * b := mul_right_cancel (ha'.trans he)
    have heq : b' * b⁻¹ = a⁻¹ * g := by
      calc
        b' * b⁻¹ = a⁻¹ * (a * b') * b⁻¹ := by group
        _ = a⁻¹ * g := by rw [hab]; group
    exact hlt.ne ((htb.1 b b').mpr (heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hg)).symm
  · exact (not_lt_of_gt (htb.2 b b' (by omega))) hlt

omit [LinearOrder V] in
theorem empty_face_value (D : Finset (Finset V)) (t : faces D (-1)) :
    t.val = ∅ := by
  obtain ⟨_, h⟩ := Finset.mem_filter.mp t.property
  apply Finset.card_eq_zero.mp
  omega

theorem augmentation (D : Finset (Finset V)) (c : Chains D 0) (t : faces D (-1)) :
    bd D 0 (-1) c t = ∑ s, c s := by
  classical
  change (∑ s : faces D 0, bdMatrix D 0 (-1) t s * c s) = _
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨_, hs⟩ := Finset.mem_filter.mp s.property
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show s.val.card = 1 by omega)
  simp [bdMatrix, hx, empty_face_value D t, sign, Finset.filter_singleton]

omit [LinearOrder V] in
theorem vertex_face (D : Finset (Finset V)) (t : faces D 0) :
    ∃ x : V, t.val = {x} := by
  obtain ⟨_, h⟩ := Finset.mem_filter.mp t.property
  exact Finset.card_eq_one.mp (by omega)

theorem connected_zero (D : Finset (Finset V)) (hEmpty : ∅ ∈ D)
    (v : V)
    (paths : ∀ x, {x} ∈ D → Relation.ReflTransGen
      (fun a b : V => ({a, b} : Finset V) ∈ D) v x) :
    Subsingleton (homology D 0) := by
  classical
  let R := LinearMap.range (bd D 1 0)
  have pathDiff {x : V} (hp : Relation.ReflTransGen
      (fun a b : V => ({a, b} : Finset V) ∈ D) v x) :
      vertex D x - vertex D v ∈ R := by
    induction hp with
    | refl => simp
    | @tail y z _ h ih =>
      have hz : vertex D z - vertex D y ∈ R := by
        rcases lt_trichotomy y z with hyz | rfl | hzy
        · exact edge_column D hyz h
        · simp
        · have hd := edge_column D hzy (by rw [Finset.pair_comm]; exact h)
          simpa only [neg_sub] using R.neg_mem hd
      simpa only [sub_add_sub_cancel] using R.add_mem hz ih
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro c _
  change c.val ∈ R
  let e : faces D (-1) := ⟨∅, Finset.mem_filter.mpr ⟨hEmpty, by simp⟩⟩
  have hc : ∑ s, c.val s = 0 := by
    have hz : bd D 0 (-1) c.val = 0 := c.property
    simpa only [augmentation, Pi.zero_apply] using congrFun hz e
  have singleDiff (t : faces D 0) :
      (fun i : faces D 0 => if i = t then (1 : ℤ) else 0) - vertex D v ∈ R := by
    obtain ⟨x, hx⟩ := vertex_face D t
    have ht := (Finset.mem_filter.mp t.property).1
    rw [hx] at ht
    have heq : (fun i : faces D 0 => if i = t then (1 : ℤ) else 0) = vertex D x := by
      funext i
      simp only [vertex, ← hx, Subtype.ext_iff]
    rw [heq]
    exact pathDiff (paths x ht)
  have h := R.sum_mem (t := Finset.univ) (fun t _ => R.smul_mem (c.val t) (singleDiff t))
  convert h using 1
  funext i
  simp [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, ← Finset.sum_mul]
  change c.val i = c.val i - (∑ j, c.val j) * vertex D v i
  rw [hc, zero_mul, sub_zero]

theorem nonempty_neg_one (D : Finset (Finset V)) (hEmpty : ∅ ∈ D) (v : V) (hv : {v} ∈ D) :
    Subsingleton (homology D (-1)) := by
  classical
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro c _
  change c.val ∈ LinearMap.range (bd D 0 (-1))
  let q : faces D 0 := ⟨{v}, Finset.mem_filter.mpr ⟨hv, by simp⟩⟩
  let e : faces D (-1) := ⟨∅, Finset.mem_filter.mpr ⟨hEmpty, by simp⟩⟩
  refine ⟨fun i => if i = q then c.val e else 0, ?_⟩
  funext i
  have hi : i = e := Subtype.ext (empty_face_value D i)
  simp [augmentation, hi]

theorem first_graph_step (U : Finset (Finset V)) (hEmpty : ∅ ∈ U)
    (size : ∀ s ∈ U, s.card ≤ 2) (v : V) (hv : {v} ∈ U)
    (paths : ∀ x, {x} ∈ U → Relation.ReflTransGen
      (fun a b : V => ({a, b} : Finset V) ∈ U) v x) :
    StepGood U ∅ 1 := by
  classical
  refine ⟨?_, top_free U ∅ size⟩
  intro n hn
  change Subsingleton (homology (U \ ∅) n)
  rw [Finset.sdiff_empty]
  by_cases h0 : n = 0
  · subst n
    exact connected_zero U hEmpty v paths
  by_cases hm : n = -1
  · subst n
    exact nonempty_neg_one U hEmpty v hv
  let _ : IsEmpty (faces U n) := by
    constructor
    intro t
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
    have hs := size _ ht
    omega
  infer_instance

end U20bAux

theorem unitProof_CoreTwD1_rel : CoreTwD1_rel := by
  classical
  intro hD hF Q F u δ L hctx hd tb htb b z hmin hcore _
  have size : ∀ s ∈ Ublk Q F u δ L b, s.card ≤ 2 := by
    intro s hs
    have hm := (Finset.mem_filter.mp hs).1
    have hle := Finset.le_sup (f := Finset.card) hm
    unfold dim at hd
    omega
  unfold CoreAt
  rw [hd]
  by_cases hz : z = 1
  · subst z
    obtain ⟨⟨v, hv⟩, paths⟩ := hF Q F u δ L hctx hd b hmin hcore
    rw [U20bAux.first_old_void Q F u δ L tb b htb hmin]
    have hEmpty : ∅ ∈ Ublk Q F u δ L b :=
      Finset.mem_filter.mpr ⟨(U20bAux.piece_isComplex Q F u δ).1, U20bAux.empty_inBlock Q L b⟩
    exact U20bAux.first_graph_step _ hEmpty size v hv (fun x hx => paths v x hv hx)
  · have down : ∀ s ∈ Oblk Q F u δ L tb b, ∀ t, t ⊆ s → t ∈ Oblk Q F u δ L tb b :=
      fun _ hs _ ht => U20bAux.downOld Q F u δ L tb b hs ht
    exact U20bAux.graph_step _ _ (U20bAux.empty_mem_old Q F u δ L tb b z htb hmin hz)
      down size (hD Q F u δ L hctx hd tb htb b z hmin hcore hz)

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09iiRAux

theorem inSheet_sub {Q : CoxFactor} {g : Q.G} {σ τ : Finset (AtomOf (CPFVtx Q.B))} (h : InSheet Q g σ)
    (hs : τ ⊆ σ) : InSheet Q g τ :=
  fun A hA => h A (hs hA)

open Classical in
theorem ublk_sub {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B} {L : Finset Q.B} {b : Q.G}
    {σ τ : Finset (AtomOf (CPFVtx Q.B))} (h : σ ∈ Ublk Q F u δ L b) (hs : τ ⊆ σ) : τ ∈ Ublk Q F u δ L b := by
  unfold Ublk at h ⊢
  rw [Finset.mem_filter] at h ⊢
  obtain ⟨hK, g, hg, hsh⟩ := h
  refine ⟨?_, g, hg, inSheet_sub hsh hs⟩
  have hc : IsComplex (piece Q (some F) u δ) := by
    unfold piece
    exact F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)
  exact hc.2 σ hK τ hs

open Classical in
theorem ffixed_root {Q : CoxFactor} {f : AtomOf (CPFVtx Q.B)} (h : IsFFixed Q f) :
    ∃ a, HasRoot Q f a ∧ ∀ a', HasRoot Q f a' → a' = a := by
  unfold IsFFixed at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  refine ⟨a, ?_, ?_⟩
  · have hm : a ∈ f.val.image CPFVtx.root := by rw [ha]; exact Finset.mem_singleton_self a
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 hm
    exact ⟨x, hx, hxa⟩
  · rintro a' ⟨x, hx, rfl⟩
    have hm : x.root ∈ f.val.image CPFVtx.root := Finset.mem_image_of_mem _ hx
    rw [ha] at hm
    exact Finset.mem_singleton.1 hm

end U09iiRAux

open Classical in
theorem unitProof_Line1ii_rel : Line1ii_rel := by
  intro hT hE hQ hSV Q hcr hC F u L tb b z hS h1 g hg A B hAB hAB2 hsh f hf hfF hfO
  obtain ⟨c, hcf, hpair⟩ : ∃ c, c ≠ f ∧ ({f, c} : Finset (AtomOf (CPFVtx Q.B))) = {A, B} := by
    rcases Finset.mem_insert.1 hf with rfl | h
    · exact ⟨B, Ne.symm hAB, rfl⟩
    · rw [Finset.mem_singleton] at h
      subst h
      exact ⟨A, hAB, Finset.pair_comm _ _⟩
  have hedge : ({f, c} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b := hpair ▸ hAB2
  have hshfc : InSheet Q (g * b) ({f, c} : Finset (AtomOf (CPFVtx Q.B))) := hpair ▸ hsh
  have hfsub : ({f} : Finset (AtomOf (CPFVtx Q.B))) ⊆ {f, c} :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self f {c})
  have hcsub : ({c} : Finset (AtomOf (CPFVtx Q.B))) ⊆ {f, c} :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hfU := U09iiRAux.ublk_sub hedge hfsub
  have hcU := U09iiRAux.ublk_sub hedge hcsub
  have hfS := U09iiRAux.inSheet_sub hshfc hfsub
  have hcS := U09iiRAux.inSheet_sub hshfc hcsub
  by_cases hcF : IsFFixed Q c
  · exact ⟨c, hcf, hcF, hcU, hcS⟩
  obtain ⟨a, hfa, hfa1⟩ := U09iiRAux.ffixed_root hfF
  obtain ⟨haA, r, hcr1, hcr2, hrne, hface⟩ :=
    hE Q hC F u L tb b z hS h1 f c (Ne.symm hcf) hedge hfF hcF a hfa
  obtain ⟨hpos, hsupp, hp1, hf1, hsign, hp2⟩ := hT Q hcr F a r haA hrne hface
  obtain ⟨q, hnewq, hqc⟩ := hQ Q hC F u L tb b z hS h1
  obtain ⟨⟨σ, hσ, hq1, hq2⟩, hone⟩ := hqc c hcU hcF r hcr1 hcr2 hrne
  have old : ∀ ρ, IsPosRoot Q ρ → bf Q ρ (partJ Q F a) = 0 → bf Q ρ q < 0 → False :=
    fun ρ hρ h0 hneg => hfO (hnewq f hfU hfF a hfa ⟨ρ, hρ, h0, hneg⟩)
  rcases hsupp with h1s | h2s
  · exfalso
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1s
    obtain ⟨ρ, -, hρ, hρk, hρ0⟩ := hp1 k hk
    have hρpos : 0 < ρ k := lt_of_le_of_ne (hρ.2 k) (Ne.symm hρk)
    exact old ρ hρ hρ0 ((hone k hk ρ hρ).2 hρpos)
  · by_cases hx : (bf Q r (partJ Q F a) = 0 ↔ bf Q (cKb Q F r) (partJ Q F a) ≠ 0)
    · obtain ⟨a2, ha2A, ha2ne, hspan⟩ := hp2 h2s hx
      obtain ⟨C, hCF, hCa2, hCU, hCS⟩ :=
        hSV Q hC F u L tb b z hS h1 g hg f c hfU hfS hfF hcU hcS hcF a r a2 hfa hcr1 ha2A hspan
      refine ⟨C, ?_, hCF, hCU, hCS⟩
      rintro rfl
      exact ha2ne (hfa1 a2 hCa2)
    · exfalso
      have hb0 : bf Q r (partJ Q F a) = 0 ∧ bf Q (cKb Q F r) (partJ Q F a) = 0 := by
        rcases hf1 with h | h
        · exact ⟨h, by_contra fun h' => hx ⟨fun _ => h', fun _ => h⟩⟩
        · exact ⟨by_contra fun h' => hx ⟨fun h'' => absurd h'' h', fun h'' => absurd h h''⟩, h⟩
      obtain ⟨hs1, hs2⟩ := hsign h2s
      rcases lt_or_gt_of_ne hσ with hneg | hposσ
      · exact old r hpos.1 hb0.1 (by rw [hq1]; exact mul_neg_of_neg_of_pos hneg hs1)
      · exact old (cKb Q F r) hpos.2 hb0.2 (by rw [hq2, neg_mul]; exact neg_neg_of_pos (mul_pos hposσ hs2))

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

--  Notation: T = pieceT Q (some F) u 1; its root map phi = Sphi chi (F = S) or Sphi chi o Rphi chi (F = SR); c_K = cK Q F.
--  0. (T v).root = phi v.root (pieceT, FxO, act keeps the root, dact 1 = id by Finsupp.mapDomain_id, root_Rx_Sx).
--  1. {f, c} in Ublk, so in piece = orbitC (cpf ..) T: f.val, c.val are atoms (nonempty, T-stable, minimal faces of cpf),
--     X = f.val ∪ c.val ∈ cpf; mem_cpf_iff: X = {(rho, w x_rho) : rho ∈ R}, R ∈ gammaC; one vertex per root (cpf_root_injOn).
--  2. InScopeV has IsCoreBlock, so Ablk = ∅ and f is not an N-atom: a ≠ -alpha_k for every k with InJ Q F k.
--  3. The vertex of f with root a is mapped into f: phi a = a; root lemma FIX gives InA Q F a.
--  4. Some x ∈ c has phi x.root ≠ x.root (else T x = x, {x} is a T-stable face, c.val = {x} by minimality, c F-fixed);

--  5. {a, r, c_K r} ⊆ R, so it lies in gammaC (gammaC_isComplex).
--  FIX: a ∈ aPos, phi a = a, a not an N-label -> positive root with B(a, alpha_k) = 0 for k in K.

--  (same-colour simple reflections commute, so M i j = 2 and B(alpha_i, alpha_j) = 0), and c_P * c_P = 1.
--  Lean plan: mem_cpf_iff, cpf_root_injOn, cpf_isComplex, gammaC_isComplex, mem_aPos, root_Rx_Sx, Finset.card_eq_one.

namespace U09b1Aux

variable (Q : CoxFactor)

noncomputable abbrev colAct (p : Bool) := grp Q (Q.chi.prod p)

lemma grp_mul (g h : Q.G) (v : Q.B →₀ ℝ) :
    grp Q (g*h) v = grp Q g (grp Q h v) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h v

lemma simple_coord (i k : Q.B) (v : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) v k = v k - 2 * bf Q (simpleRoot i) v * (if i = k then 1 else 0) := by
  classical
  unfold grp bf
  rw [F16.Glue.geometricRepresentation_simple_apply]
  simp [Finsupp.sub_apply, simpleRoot, Finsupp.single_apply]

lemma outside_coord (s : Finset Q.B)
    (comm : (s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
    (k : Q.B) (hk : k ∉ s) (v : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) v k = v k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact congrArg (fun t : Q.B →₀ ℝ => t k) (F16.Glue.geometricRepresentation_one_apply Q.cs v)
  | @insert i s hi ih =>
    have hki : i ≠ k := by rintro rfl; exact hk (Finset.mem_insert_self ..)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, grp_mul, simple_coord]
    simpa [hki] using ih _ (fun h => hk (Finset.mem_insert_of_mem h))

lemma col_coord (p : Bool) (v : Q.B →₀ ℝ) (k : Q.B) :
    colAct Q p v k = if Q.chi.colour k = p then v k - 2 * bf Q (simpleRoot k) v else v k := by
  classical
  let s := Finset.univ.filter (fun i => Q.chi.colour i = p)
  have comm : (s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi j hj _ => Q.chi.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  change grp Q (s.noncommProd Q.cs.simple comm) v k = _
  split_ifs with hc
  · have hk : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have c' : ((s.erase k : Finset Q.B) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun _ hx _ hy => comm (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
    calc
      _ = grp Q ((s.erase k).noncommProd Q.cs.simple c') (grp Q (Q.cs.simple k) v) k := by
        rw [← grp_mul, Finset.noncommProd_erase_mul s hk Q.cs.simple comm c']
      _ = grp Q (Q.cs.simple k) v k := outside_coord Q _ c' k (by simp) _
      _ = _ := by simp [simple_coord]
  · exact outside_coord Q s comm k (fun h => hc (Finset.mem_filter.mp h).2) v

lemma product_sq (s : Finset Q.B)
    (comm : (s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
    s.noncommProd Q.cs.simple comm * s.noncommProd Q.cs.simple comm = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    have comm' : (s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun x hx y hy => comm (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
    let b := s.noncommProd Q.cs.simple comm'
    let a := Q.cs.simple i
    have hc : Commute a b := Finset.noncommProd_commute s Q.cs.simple comm' (Q.cs.simple i)
      (fun j hj => comm (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj)))
    change (a * b) * (a * b) = 1
    have ha : a*a = 1 := Q.cs.simple_mul_simple_self i
    have hb : b*b = 1 := ih comm'
    rw [← mul_assoc (a*b) a b, mul_assoc a b a, ← hc.eq, ← mul_assoc a a b, mul_assoc (a*a) b b, ha, hb, one_mul]

lemma col_twice (p : Bool) (v : Q.B →₀ ℝ) :
    colAct Q p (colAct Q p v) = v := by
  rw [show colAct Q p (colAct Q p v) = grp Q (Q.chi.prod p * Q.chi.prod p) v from (grp_mul ..).symm]
  have hs : Q.chi.prod p * Q.chi.prod p = 1 := product_sq Q _ _
  rw [hs]
  exact F16.Glue.geometricRepresentation_one_apply Q.cs v

lemma col_simple (p : Bool) (i : Q.B) (hi : Q.chi.colour i = p) :
    colAct Q p (simpleRoot i) = -simpleRoot i := by
  classical
  ext k
  rw [col_coord]
  by_cases hki : k = i
  · subst k
    norm_num [hi, bf, F16.Glue.geometricForm_simpleRoot_self, F16.Glue.simpleRoot_apply_self]
  · by_cases hk : Q.chi.colour k = p
    · have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hki (hk.trans hi.symm)
      rw [ite_eq_left hk, bf, h0]
      simp [simpleRoot, Ne.symm hki]
    · simp [hk, simpleRoot, Ne.symm hki]

abbrev negLabel (p : Bool) (r : Q.B →₀ ℝ) : Prop :=
  ∃ i, Q.chi.colour i = p ∧ r = -simpleRoot i

abbrev posLabel (p : Bool) (r : Q.B →₀ ℝ) : Prop :=
  ∃ i, Q.chi.colour i = p ∧ r = simpleRoot i

lemma simple_ne_neg (i j : Q.B) : simpleRoot i ≠ -simpleRoot j := by
  classical
  intro h
  have e := congrArg (fun v : Q.B →₀ ℝ => v i) h
  by_cases hji : j = i <;> norm_num [simpleRoot, hji] at e

lemma S_linear (r : Q.B →₀ ℝ) (hn : ¬negLabel Q false r) :
    Sphi Q.chi r = colAct Q true r := by
  classical
  unfold Sphi
  rw [ite_eq_right hn]
  split
  · rename_i h
    obtain ⟨i, hi, he | he⟩ := h
    · subst r
      exact (col_simple Q true i hi).symm
    · subst r
      rw [map_neg, col_simple Q true i hi]
  · rfl

lemma S_fix_neg (i : Q.B) (hi : Q.chi.colour i = false) :
    Sphi Q.chi (-simpleRoot i) = -simpleRoot i := by
  unfold Sphi
  exact ite_eq_left ⟨i, hi, rfl⟩

/-- In the linear branch of the rotation, an almost positive root cannot land on a
negative white simple root. The black coordinates of its white reflection are
nonnegative, while those of the inverse image under the black reflection are nonpositive. -/
lemma rotation_avoids (r : Q.B →₀ ℝ) (hr : r ∈ aPos Q.cs)
    (hw : ¬posLabel Q false r) (hb : ¬negLabel Q true r) :
    ¬negLabel Q false (colAct Q true (colAct Q false r)) := by
  classical
  rintro ⟨j, hj, he⟩
  have hpre : colAct Q false r = colAct Q true (-simpleRoot j) := by
    rw [← he, col_twice]
  have noNeg (k : Q.B) (hk : Q.chi.colour k = true) : 0 ≤ r k := by
    rcases (mem_aPos Q.cs r).mp hr with hpos | ⟨i, hi⟩
    · exact hpos.2 k
    · have hik : i ≠ k := by rintro rfl; exact hb ⟨i, hk, hi⟩
      simp [hi, simpleRoot, hik]
  have hpre' : colAct Q false r = -simpleRoot j := by
    ext k
    by_cases hk : Q.chi.colour k = true
    · have hkf : Q.chi.colour k ≠ false := by simp [hk]
      have hkj : k ≠ j := by rintro rfl; simp [hk] at hj
      have hzero : simpleRoot j k = 0 := by simp [simpleRoot, Ne.symm hkj]
      have hB : bf Q (simpleRoot k) (simpleRoot j) ≤ 0 :=
        F13.Glue.geometricForm_simpleRoot_nonpos (M := Q.M) hkj
      have hcoord := congrArg (fun v : Q.B →₀ ℝ => v k) hpre
      rw [map_neg] at hcoord
      change colAct Q false r k = -(colAct Q true (simpleRoot j) k) at hcoord
      rw [col_coord, ite_eq_right hkf, col_coord, ite_eq_left hk, hzero] at hcoord
      rw [col_coord, ite_eq_right hkf]
      change r k = -(simpleRoot j k)
      rw [hzero]
      linarith [noNeg k hk]
    · rw [hpre, col_coord, ite_eq_right hk]
  apply hw
  refine ⟨j, hj, ?_⟩
  calc
    r = colAct Q false (colAct Q false r) := (col_twice ..).symm
    _ = simpleRoot j := by rw [hpre', map_neg, col_simple Q false j hj, neg_neg]

noncomputable def phi (F : F16.Refl) (r : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  match F with
  | .S => Sphi Q.chi r
  | .SR => Sphi Q.chi (Rphi Q.chi r)

def NLabel (F : F16.Refl) (r : Q.B →₀ ℝ) : Prop :=
  ∃ i, InJ Q F i ∧ r = -simpleRoot i

lemma fixed_N (F : F16.Refl) (r : Q.B →₀ ℝ) (h : NLabel Q F r) : phi Q F r = r := by
  obtain ⟨i, hi, rfl⟩ := h
  cases F with
  | S => exact S_fix_neg Q i hi
  | SR =>
    change Q.chi.colour i = true at hi
    have hb : negLabel Q true (-simpleRoot i) := ⟨i, hi, rfl⟩
    have hnot : ¬posLabel Q false (-simpleRoot i) := by
      rintro ⟨j, -, h⟩
      exact simple_ne_neg Q j i h.symm
    have hn : ¬negLabel Q false (simpleRoot i) := by
      rintro ⟨j, -, h⟩
      exact simple_ne_neg Q i j h
    change Sphi Q.chi (Rphi Q.chi (-simpleRoot i)) = _
    rw [Rphi, ite_eq_right hnot, ite_eq_left hb, neg_neg, S_linear Q _ hn, col_simple Q true i hi]

lemma linear_off_N (F : F16.Refl) (r : Q.B →₀ ℝ) (hr : r ∈ aPos Q.cs)
    (hN : ¬NLabel Q F r) : phi Q F r = cKb Q F r := by
  classical
  cases F with
  | S => exact S_linear Q r hN
  | SR =>
    change Sphi Q.chi (Rphi Q.chi r) = colAct Q false r
    by_cases hw : posLabel Q false r
    · obtain ⟨i, hi, he⟩ := hw
      have h : posLabel Q false r := ⟨i, hi, he⟩
      rw [Rphi, ite_eq_left h, he, S_fix_neg Q i hi, col_simple Q false i hi]
    · have hb : ¬negLabel Q true r := hN
      rw [Rphi, ite_eq_right hw, ite_eq_right hb, F16.Glue.geometricRepresentation_mul_apply]
      change Sphi Q.chi (colAct Q true (colAct Q false r)) = _
      rw [S_linear Q _ (rotation_avoids Q r hr hw hb), col_twice]

lemma root_fixed (F : F16.Refl) (r : Q.B →₀ ℝ) (hr : r ∈ aPos Q.cs)
    (hn : ¬NLabel Q F r) (hf : phi Q F r = r) : InA Q F r := by
  let p := match F with | F16.Refl.S => true | F16.Refl.SR => false
  have hcol {k : Q.B} (hk : ¬ InJ Q F k) : Q.chi.colour k = p := by
    cases F <;> cases hc : Q.chi.colour k <;> simp_all [InJ, p]
  have hfix : colAct Q p r = r := (linear_off_N Q F r hr hn).symm.trans hf
  constructor
  · rcases (mem_aPos Q.cs r).mp hr with hp | ⟨i, hi⟩
    · exact hp
    · have hni : ¬InJ Q F i := fun h => hn ⟨i, h, hi⟩
      rw [hi, map_neg, col_simple Q p i (hcol hni), neg_neg] at hfix
      exact (simple_ne_neg Q i i hfix).elim
  · intro k hk
    have h := congrArg (fun v : Q.B →₀ ℝ => v k) hfix
    change colAct Q p r k = r k at h
    rw [col_coord, ite_eq_left (hcol hk)] at h
    rw [bf, F16.Glue.geometricForm_comm]
    change bf Q (simpleRoot k) r = 0
    linarith

lemma piece_root (F : F16.Refl) (u : Q.G) (v : CPFVtx Q.B) :
    (pieceT Q (some F) u 1 v).root = phi Q F v.root := by
  cases F with
  | S =>
    change Sphi Q.chi (Finsupp.mapDomain id v.root) = _
    rw [Finsupp.mapDomain_id]
    rfl
  | SR =>
    change Sphi Q.chi (Rphi Q.chi (Finsupp.mapDomain id v.root)) = _
    rw [Finsupp.mapDomain_id]
    rfl

lemma atom_mem {Y : Finset (Finset (CPFVtx Q.B))} {T : CPFVtx Q.B → CPFVtx Q.B}
    {e : Finset (AtomOf (CPFVtx Q.B))} (he : e ∈ orbitC Y T)
    {d : AtomOf (CPFVtx Q.B)} (hd : d ∈ e) : d.val ∈ atoms Y T := by
  classical
  unfold orbitC at he
  have hm := Finset.mem_powerset.mp (Finset.mem_filter.mp he).1 hd
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hm
  exact hs

lemma stable_mem {Y : Finset (Finset (CPFVtx Q.B))} {T : CPFVtx Q.B → CPFVtx Q.B}
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ atoms Y T) {x : CPFVtx Q.B} (hx : x ∈ s) : T x ∈ s := by
  have h := (atoms_spec Y T s hs).2.2
  exact h ▸ Finset.mem_image_of_mem T hx

lemma moved_vertex {T : CPFVtx Q.B → CPFVtx Q.B} (c : AtomOf (CPFVtx Q.B))
    (hc : c.val ∈ atoms (cpf Q.cs Q.chi) T) (hn : ¬IsFFixed Q c) :
    ∃ x ∈ c.val, (T x).root ≠ x.root := by
  classical
  by_contra! hall
  obtain ⟨hcface, hne, -⟩ := atoms_spec _ T _ hc
  obtain ⟨x, hx⟩ := hne
  have hTx := cpf_root_injOn Q.cs Q.chi c.val hcface (T x) (stable_mem Q hc hx) x hx (hall x hx)
  have hsub : {x} ⊆ c.val := Finset.singleton_subset_iff.mpr hx
  have hsingleton := (cpf_isComplex Q.cs Q.chi).2 _ hcface _ hsub
  unfold atoms at hc
  have heq := (Finset.mem_filter.mp hc).2.2.2 {x} hsingleton hsub (Finset.singleton_nonempty _) (by simp [hTx])
  apply hn
  unfold IsFFixed
  rw [← heq]
  simp

end U09b1Aux

open U09b1Aux in
theorem unitProof_EdgeFace : EdgeFace := by
  classical
  intro Q _ F u L tb b z hscope _ f c _ hedge hf hc a ha
  let T := pieceT Q (some F) u 1
  let Y := cpf Q.cs Q.chi
  let e : Finset (AtomOf (CPFVtx Q.B)) := {f,c}
  have hfe : f ∈ e := by simp [e]
  have hce : c ∈ e := by simp [e]
  have he : e ∈ orbitC Y T := (Finset.mem_filter.mp hedge).1
  have hfa := atom_mem Q he hfe
  have hca := atom_mem Q he hce
  let X := e.biUnion AtomOf.val
  have hX : X ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp he).2
  obtain ⟨R, hR, w, hlabels⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi X).mp hX
  have hmem {d : AtomOf (CPFVtx Q.B)} (hd : d ∈ e) {v : CPFVtx Q.B} (hv : v ∈ d.val) :
      v.root ∈ R := by
    obtain ⟨r, hr, heq⟩ := (hlabels v).mp (Finset.mem_biUnion.mpr ⟨d, hd, hv⟩)
    exact (congrArg CPFVtx.root heq) ▸ hr
  have hapos := ((F16.CpfApi.mem_gammaC_iff Q.chi R).mp hR).1
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨a₀, hsingle⟩ := Finset.card_eq_one.mp hf
  have uniqueRoot {v : CPFVtx Q.B} (hv : v ∈ f.val) : v.root = a₀ := by
    have h := Finset.mem_image_of_mem CPFVtx.root hv
    rw [hsingle, Finset.mem_singleton] at h
    exact h
  have hfixed : phi Q F x.root = x.root :=
    (piece_root Q F u x).symm.trans ((uniqueRoot (stable_mem Q hfa hx)).trans (uniqueRoot hx).symm)
  have hn : ¬NLabel Q F x.root := by
    rintro ⟨i, hi, hi'⟩
    have hN : IsNAtom Q F f :=
      ⟨⟨x,hx⟩, fun v hv => ⟨i, hi, (uniqueRoot hv).trans ((uniqueRoot hx).symm.trans hi')⟩⟩
    have hfA : f ∈ Ablk Q F u 1 L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, hedge, hfe⟩, hN⟩
    rw [hscope.2.2.2.2.2.1.1] at hfA
    exact Finset.notMem_empty _ hfA
  refine ⟨root_fixed Q F _ (hapos (hmem hfe hx)) hn hfixed, ?_⟩
  obtain ⟨v, hv, hm⟩ := moved_vertex Q c hca hc
  have hrmap : (T v).root = phi Q F v.root := piece_root Q F u v
  have hvN : ¬NLabel Q F v.root := fun h => hm (hrmap.trans (fixed_N Q F _ h))
  have hTv := stable_mem Q hca hv
  have hlin := hrmap.trans (linear_off_N Q F _ (hapos (hmem hce hv)) hvN)
  refine ⟨v.root, ⟨v, hv, rfl⟩, ⟨T v, hTv, hlin⟩, fun h => hm (hlin.trans h), ?_⟩
  apply (gammaC_isComplex Q.cs Q.chi).2 R hR
  exact Finset.insert_subset_iff.mpr ⟨hmem hfe hx, Finset.insert_subset_iff.mpr
    ⟨hmem hce hv, Finset.singleton_subset_iff.mpr (hlin ▸ hmem hce hTv)⟩⟩

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

--  0. Witness q = qv Q L z (z^-1 e_L); qFrame_of_at (section 4Q, proved) reduces QFrame to QFrameAt.

--     definite, so IsOmega has a solution; then eL_pair).  E = R omega_k0, E' = R q, q != 0.
--  2. Clause 1 (newness): clause1_of_newness (proved) from Newness, LamTie and a in A (FIX: the root map fixes a, a not an

--     x - c x = a (c_w = -1 on span alpha_J, c_K fixes a), and 1 - c is invertible, so xv = x and lam a = lamFix a.
--     Newness: a vertex is old iff some gamma in N(z0) is orthogonal to its lambda, N(z0) = {gamma > 0 : (gamma, q) < 0}.
--  3. Clause 2 (Lemma 1): P_c in E' (face model), P_c != 0, so q = tau P_c; P_c = (eps_K/2) sum_k <b, alpha_k^vee> omega_k
--     gives (gamma, q) = sigma (b, gamma_K) with sigma = tau eps_K / 2; with F b (P = -P_c) the second identity.
--  4. Clause 3 (Lemma 2): supp b = {k}: q = t omega_k; t > 0 makes q dominant, so q = omega_k0 and z = 1 (first block, excluded
--     by InScopeV); so t < 0 and (gamma, q) < 0 iff gamma_k > 0.
--

namespace U09b2Aux

open F16.Glue

/-! ## The colour products and the coordinates of the frame weights -/

variable (Q : CoxFactor)

theorem pair_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x :=
  geometricForm_comm _ _

theorem group_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, geometricRepresentation_simple_apply, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [geometricForm_comm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem colour_invol (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  let s := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = d)
  have gen (t : Finset Q.B) (hc : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      t.noncommProd Q.cs.simple hc * t.noncommProd Q.cs.simple hc = 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have ht : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
        fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hc' : Commute (Q.cs.simple i) (t.noncommProd Q.cs.simple ht) := by
        apply Finset.noncommProd_induction
        · exact fun _ _ => Commute.mul_right
        · exact Commute.one_right _
        · exact fun j hj => hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
      calc
        _ = (Q.cs.simple i * Q.cs.simple i) * (t.noncommProd Q.cs.simple ht * t.noncommProd Q.cs.simple ht) := by
          rw [mul_assoc, ← mul_assoc (t.noncommProd _ ht), ← hc'.eq]; group
        _ = 1 := by rw [ih, Q.cs.simple_mul_simple_self, one_mul]
  exact gen s _

theorem lam_pair (a : Q.B →₀ ℝ) (i : Q.B) :
    bf Q (lam Q a) (simpleRoot i) = (if Q.chi.colour i = true then 1 else -1) * a i / 2 := by
  let y := lam Q a
  have hw : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change grp Q _ (grp Q _ _) = _
    rw [← group_mul, cw, colour_invol]; simp [grp]
  have h := congrArg (fun x : Q.B →₀ ℝ => x i) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  change (xv Q.chi a) i - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) i = a i at h
  rw [group_mul] at h
  change (xv Q.chi a) i - grp Q (Q.chi.prod true) y i = a i at h
  rw [← hw, colour_act, colour_act] at h
  change bf Q y _ = _
  cases hi : Q.chi.colour i <;> simp [hi] at h ⊢ <;> linarith

theorem pair_ext {x y : Q.B →₀ ℝ} (h : ∀ i, bf Q x (simpleRoot i) = bf Q y (simpleRoot i)) : x = y := by
  have e : F16.CoxeterMatrix.geometricForm Q.M x = F16.CoxeterMatrix.geometricForm Q.M y :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext h
  by_contra hn
  have hp := geometricForm_pos Q.cs (x - y) (sub_ne_zero.mpr hn)
  rw [show F16.CoxeterMatrix.geometricForm Q.M (x - y) = 0 by rw [map_sub, e, sub_self]] at hp
  exact lt_irrefl 0 hp

theorem omega_exists (m : Q.B) : ∃ x, IsOmega Q m x := by
  refine ⟨((if Q.chi.colour m = true then 2 else -2 : ℝ)) • lam Q (simpleRoot m), ?_⟩
  intro i
  unfold bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ * bf Q _ _ = _
  rw [lam_pair]
  by_cases hi : i = m
  · subst i; cases hc : Q.chi.colour m <;> simp [hc, simpleRoot] <;> norm_num
  · simp [simpleRoot, Finsupp.single_apply, hi, Ne.symm hi]

theorem omega_pair (i : Q.B) (x : Q.B →₀ ℝ) : bf Q x (omegaV Q i) = x i := by
  rw [pair_comm]
  have e : F16.CoxeterMatrix.geometricForm Q.M (omegaV Q i) = Finsupp.lapply (R := ℝ) i := by
    apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
    intro j
    change bf Q (omegaV Q i) (simpleRoot j) = (simpleRoot j : Q.B →₀ ℝ) i
    rw [omegaV_spec Q i (omega_exists Q i) j]
    simp [simpleRoot, Finsupp.single_apply]
  exact LinearMap.congr_fun e x

/-! ## The parabolic fixed line in codimension one -/

theorem singleton_compl (L : Finset Q.B) (hn : L.card + 1 = Fintype.card Q.B) :
    ∃ k, Lᶜ = {k} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_compl]; omega

theorem eL_eq (L : Finset Q.B) {k : Q.B} (hk : Lᶜ = {k}) : eL Q L = omegaV Q k := by
  classical
  have ec : Finset.univ.filter (fun j : Q.B => j ∉ L) = Lᶜ := by ext; simp
  simp [eL, ec, hk]

theorem simple_fix (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x ↔ bf Q x (simpleRoot i) = 0 := by
  rw [grp, geometricRepresentation_simple_apply, ← geometricForm_comm x (simpleRoot i)]
  simp [bf, simpleRoot_ne_zero, sub_eq_self]

theorem el_line (L : Finset Q.B) {k : Q.B} (hk : Lᶜ = {k}) {x : Q.B →₀ ℝ} (hx : x ∈ EL Q L) :
    x = bf Q x (simpleRoot k) • eL Q L := by
  apply pair_ext
  intro i
  unfold bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change bf Q x _ = _ * bf Q (eL Q L) _
  rw [eL_pair Q L (omega_exists Q)]
  by_cases hi : i ∈ L
  · simp [hi, (simple_fix Q i x).mp ((mem_EL Q L x).mp hx i hi)]
  · have h : i ∈ Lᶜ := Finset.mem_compl.mpr hi
    rw [hk, Finset.mem_singleton] at h
    subst i; simp [hi,bf]

theorem q_line (L : Finset Q.B) (z : Q.G) (hn : L.card + 1 = Fintype.card Q.B)
    {x : Q.B →₀ ℝ} (hx : x ∈ Eprime Q L z) (hnx : x ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ qv Q L z = t • x := by
  obtain ⟨k,hk⟩ := singleton_compl Q L hn
  have h := el_line Q L hk (x := grp Q z x) hx
  let t := bf Q (grp Q z x) (simpleRoot k)
  have e : x = t • qv Q L z := by
    simpa [qv, grp, geometricRepresentation_inv_apply_apply, t] using congrArg (grp Q z⁻¹) h
  have ht : t ≠ 0 := fun ht => hnx (by simpa [ht] using e)
  exact ⟨t⁻¹, inv_ne_zero ht, by conv_rhs => rw [e]; simp [smul_smul,ht]⟩

theorem lam_inj : Function.Injective (lam Q) := by
  intro x y h
  have h' := geometricRepresentation_apply_injective Q.cs (cw Q) h
  have a := (F16.one_sub_cox_bijective Q.cs Q.chi).2
  exact (a x).symm.trans (by rw [h']; exact a y)

theorem pv_ne (F : F16.Refl) {r : Q.B →₀ ℝ} (hr : cKb Q F r ≠ r) : Pv Q F r ≠ 0 := by
  simpa [Pv, smul_eq_zero, sub_eq_zero, (lam_inj Q).eq_iff, eq_comm] using hr

/-! ## The fixed and moved parts of a root label -/

theorem expand_pair (x y : Q.B →₀ ℝ) :
    bf Q x y = ∑ i, y i * bf Q x (simpleRoot i) := by
  have e : ∑ i, (y i) • (simpleRoot i : Q.B →₀ ℝ) = y := by
    exact (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr y
  conv_lhs => rw [← e]
  simp [bf, map_sum, smul_eq_mul]

open Classical in
theorem k_act (F : F16.Refl) (r : Q.B →₀ ℝ) (i : Q.B) :
    cKb Q F r i = r i - (if InJ Q F i then 0 else 2 * bf Q r (simpleRoot i)) := by
  unfold cKb cK
  rw [colour_act]
  cases F <;> cases hi : Q.chi.colour i <;> simp [InJ,hi]

theorem k_twice (F : F16.Refl) (r : Q.B →₀ ℝ) : cKb Q F (cKb Q F r) = r := by
  unfold cKb cK
  rw [← group_mul, colour_invol]
  simp [grp]

theorem pv_pair (F : F16.Refl) (r γ : Q.B →₀ ℝ) :
    bf Q γ (Pv Q F r) = (-epsJ F / 2) * bf Q r (partK Q F γ) := by
  rw [pair_comm, expand_pair, expand_pair Q r, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold Pv bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply]
  change _ * (_ * (bf Q (lam Q r) _ - bf Q (lam Q (cKb Q F r)) _)) = _
  rw [lam_pair, lam_pair, k_act]
  unfold partK
  rw [Finsupp.filter_apply]
  cases F <;> cases hc : Q.chi.colour i <;> simp [InJ, hc, epsJ, bf] <;> ring

theorem pv_other (F : F16.Refl) (r : Q.B →₀ ℝ) : Pv Q F (cKb Q F r) = -Pv Q F r := by
  unfold Pv
  rw [k_twice, ← smul_neg, neg_sub]

theorem colour_filter_pair (d : Bool) (a : Q.B →₀ ℝ) {i : Q.B} (hi : Q.chi.colour i = d) :
    bf Q (a.filter (fun j => Q.chi.colour j = d)) (simpleRoot i) = a i := by
  classical
  rw [pair_comm, expand_pair]
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.filter_apply,hi,bf,geometricForm_simpleRoot_self]
  · intro j _ hji
    by_cases hj : Q.chi.colour j = d
    · simp [bf, geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hji.symm (hi.trans hj.symm)]
    · simp [Finsupp.filter_apply,hj]
  · simp

theorem partJ_same (F : F16.Refl) (a : Q.B →₀ ℝ) (i : Q.B) (hi : InJ Q F i) :
    bf Q (partJ Q F a) (simpleRoot i) = a i := by
  cases F with
  | S =>
    have e : partJ Q .S a = a.filter (fun j => Q.chi.colour j = false) := by ext j; cases hj : Q.chi.colour j <;> simp [partJ,InJ,Finsupp.filter_apply,hj]
    rw [e]; exact colour_filter_pair Q false a hi
  | SR =>
    have e : partJ Q .SR a = a.filter (fun j => Q.chi.colour j = true) := by ext j; cases hj : Q.chi.colour j <;> simp [partJ,InJ,Finsupp.filter_apply,hj]
    rw [e]; exact colour_filter_pair Q true a hi

theorem partK_same (F : F16.Refl) (a : Q.B →₀ ℝ) (i : Q.B) (hi : ¬InJ Q F i) :
    bf Q (partK Q F a) (simpleRoot i) = a i := by
  cases F with
  | S => simpa only [partK, InJ, Bool.not_eq_false] using colour_filter_pair Q true a (i := i) (by simpa [InJ] using hi)
  | SR => simpa only [partK, InJ, Bool.not_eq_true] using colour_filter_pair Q false a (i := i) (by simpa [InJ] using hi)

theorem lam_fixed (F : F16.Refl) (a : Q.B →₀ ℝ) (h : ∀ i, ¬InJ Q F i → bf Q a (simpleRoot i) = 0) :
    lam Q a = lamFix Q F a := by
  classical
  have sum : partJ Q F a + partK Q F a = a := by
    ext i
    by_cases hi : InJ Q F i <;> simp [partJ,partK,hi,Finsupp.filter_apply]
  apply pair_ext
  intro i
  rw [lam_pair]
  unfold lamFix bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ = _ * bf Q (partJ Q F a) _
  by_cases hi : InJ Q F i
  · rw [partJ_same Q F a i hi]
    cases F <;> cases hc : Q.chi.colour i <;> simp [InJ,hc] at hi <;> simp [hc,epsJ] <;> ring
  · have hk := partK_same Q F a i hi
    have zero := h i hi
    have hz : bf Q (partJ Q F a) (simpleRoot i) + bf Q (partK Q F a) (simpleRoot i) = 0 := by
      simpa only [bf, map_add, LinearMap.add_apply] using (sum.symm ▸ zero : bf Q (partJ Q F a + partK Q F a) (simpleRoot i) = 0)
    rw [hk] at hz
    cases F <;> cases hc : Q.chi.colour i <;> simp [InJ,hc] at hi <;> simp [hc,epsJ] <;> linarith

theorem lamTie : LamTie := fun Q F a h => lam_fixed Q F a h.2

/-! ## A left descent detects the sign on a one-node support -/

theorem exists_negative_pair (L : Finset Q.B) {b z : Q.G} (hm : IsBlockMin Q L b z) (hz : z ≠ 1) :
    ∃ γ, IsPosRoot Q γ ∧ bf Q γ (qv Q L z) < 0 := by
  obtain ⟨i, hi⟩ := Q.cs.exists_rightDescent_of_ne_one (inv_ne_one.mpr hz)
  change Q.cs.length (z⁻¹ * Q.cs.simple i) < Q.cs.length z⁻¹ at hi
  have hl : Q.cs.length (Q.cs.simple i * z) < Q.cs.length z := by
    rw [← Q.cs.length_inv (Q.cs.simple i * z), mul_inv_rev, Q.cs.inv_simple, ← Q.cs.length_inv z]; exact hi
  have hout : i ∉ L := by
    intro hiL
    obtain ⟨g,hg,hzg⟩ := hm.1
    have le : kap Q L b ≤ Q.cs.length (Q.cs.simple i * z) := Nat.sInf_le
      ⟨Q.cs.simple i * g, Subgroup.mul_mem _ (simple_mem_parabolic Q.cs hiL) hg, by rw [hzg]; group⟩
    rw [← hm.2] at le
    omega
  let w := z⁻¹ * Q.cs.simple i
  let γ := grp Q w (simpleRoot i)
  refine ⟨γ, ⟨⟨w,i,rfl⟩, nonneg_of_length_lt Q.cs w i ?_⟩, ?_⟩
  · simpa [w, mul_assoc,Q.cs.simple_mul_simple_self] using hi
  · have hγ : γ = grp Q z⁻¹ (-(simpleRoot i)) := by
      dsimp [γ,w]; rw [group_mul]; exact congrArg _ (geometricRepresentation_simple_simpleRoot Q.cs i)
    rw [hγ]
    unfold qv bf grp
    rw [geometricForm_geometricRepresentation, geometricForm_comm, map_neg]
    change -(bf Q (eL Q L) (simpleRoot i)) < 0
    rw [eL_pair Q L (omega_exists Q)]
    simp [hout]

theorem moved_clauses (F : F16.Refl) (L : Finset Q.B) {b z : Q.G}
    (hm : IsBlockMin Q L b z) (hz : z ≠ 1) (hn : L.card + 1 = Fintype.card Q.B)
    (r : Q.B →₀ ℝ) (hr : cKb Q F r ≠ r) (hx : Pv Q F r ∈ Eprime Q L z) :
    (∃ σ : ℝ, σ ≠ 0 ∧ bf Q r (qv Q L z) = σ * bf Q r (partK Q F r) ∧
      bf Q (cKb Q F r) (qv Q L z) = -σ * bf Q (cKb Q F r) (partK Q F (cKb Q F r))) ∧
    ∀ k, suppK Q F r = {k} → ∀ γ, IsPosRoot Q γ → (bf Q γ (qv Q L z) < 0 ↔ 0 < γ k) := by
  classical
  obtain ⟨t,ht,he⟩ := q_line Q L z hn hx (pv_ne Q F hr)
  let σ := t * (-epsJ F / 2)
  have hs : σ ≠ 0 := mul_ne_zero ht (by simpa [neg_div] using neg_ne_zero.mpr (epsJ_half_ne_zero F))
  have formula (γ : Q.B →₀ ℝ) : bf Q γ (qv Q L z) = σ * bf Q r (partK Q F γ) := by
    rw [he]; unfold bf; rw [map_smul, smul_eq_mul]
    change t * bf Q γ (Pv Q F r) = _
    rw [pv_pair]; dsimp [σ,bf]; ring
  constructor
  · refine ⟨σ, hs, formula _, ?_⟩
    have hev : qv Q L z = (-t) • Pv Q F (cKb Q F r) := by rw [pv_other]; simpa using he
    rw [hev]; unfold bf; rw [map_smul, smul_eq_mul]
    change -t * bf Q _ (Pv Q F _) = _
    rw [pv_pair]; dsimp [σ,bf]; ring
  · intro k hk
    have kt : ∀ γ : Q.B →₀ ℝ, bf Q γ (qv Q L z) = (σ * bf Q r (simpleRoot k)) * γ k := by
      intro γ
      rw [formula, expand_pair Q r, Finset.sum_eq_single k]
      · have hk' : k ∈ suppK Q F r := hk ▸ Finset.mem_singleton_self _
        have hj := (Finset.mem_filter.mp hk').2.1
        simp [partK,Finsupp.filter_apply,hj]; ring
      · intro j _ hj
        have hnj : j ∉ suppK Q F r := by simpa [hk] using hj
        by_cases hJ : InJ Q F j
        · simp [partK,Finsupp.filter_apply,hJ]
        · have h0 : bf Q r (simpleRoot j) = 0 := by simpa [suppK,hJ] using hnj
          simp [h0]
      · simp
    obtain ⟨γ,hp,hneg⟩ := exists_negative_pair Q L hm hz
    rw [kt] at hneg
    have hlt : σ * bf Q r (simpleRoot k) < 0 := lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg h (hp.2 k))) hneg)
    intro δ _
    rw [kt, mul_neg_iff]
    simp [hlt, not_lt_of_gt hlt]

/-! ## A root inverted by a frame gives an earlier sheet -/

theorem sign_root {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) :
    (∀ i, 0 ≤ γ i) ∨ (∀ i, γ i ≤ 0) := by
  obtain ⟨w,i,rfl⟩ := hr
  rcases Q.cs.length_mul_simple w i with h | h
  · left; apply nonneg_of_length_lt Q.cs w i; omega
  · right
    have hp := nonneg_of_length_lt Q.cs (w * Q.cs.simple i) i (by
      rw [mul_assoc,Q.cs.simple_mul_simple_self,mul_one]; omega)
    rw [geometricRepresentation_mul_simple_simpleRoot] at hp
    intro j; simpa using hp j

theorem crossing (i : Q.B) {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) (hp : ∀ j, 0 ≤ γ j)
    (hn : ∀ j, grp Q (Q.cs.simple i) γ j ≤ 0) : γ = simpleRoot i := by
  have he : γ = γ i • simpleRoot i := by
    ext j; by_cases hij : i = j
    · subst j; simp [simpleRoot,Finsupp.smul_apply]
    · have h := hn j
      simp [grp,geometricRepresentation_simple_apply,simpleRoot,Finsupp.single_apply,hij,Finsupp.smul_apply] at h ⊢
      exact le_antisymm h (hp j)
  have norm : bf Q γ γ = 1 := by
    obtain ⟨w,k,hk⟩ := hr
    rw [← hk]; exact geometricForm_root_self Q.cs w k
  conv at norm => lhs; rw [he]
  have hn' : γ i * (γ i) = 1 := by
    simpa [bf,smul_eq_mul,geometricForm_simpleRoot_self] using norm
  have h := hp i
  have h1 : γ i = 1 := by nlinarith
  conv_lhs => rw [he,h1,one_smul]

theorem short_refl (w : Q.G) (j : Q.B) (hp : ∀ i, 0 ≤ grp Q w (simpleRoot j) i)
    (z : Q.G) (hn : ∀ i, grp Q (z*w) (simpleRoot j) i ≤ 0) :
    Q.cs.length (z * (w * Q.cs.simple j * w⁻¹)) < Q.cs.length z := by
  classical
  by_cases hz : z = 1
  · subst z
    simp only [one_mul] at hn
    have hz' : grp Q w (simpleRoot j) = 0 := Finsupp.ext fun i => le_antisymm (hn i) (hp i)
    exact False.elim (root_ne_zero' Q ⟨w,j,rfl⟩ hz')
  obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one (inv_ne_one.mpr hz)
  let y := Q.cs.simple i * z
  have hy : Q.cs.length y < Q.cs.length z := by
    change Q.cs.length (z⁻¹ * Q.cs.simple i) < Q.cs.length z⁻¹ at hi
    rw [← Q.cs.length_inv y, ← Q.cs.length_inv z]; simpa only [y,mul_inv_rev,Q.cs.inv_simple] using hi
  have hzy : Q.cs.simple i * y = z := by simp [y,← mul_assoc,Q.cs.simple_mul_simple_self]
  rcases sign_root Q (γ := grp Q (y*w) (simpleRoot j)) ⟨y*w,j,rfl⟩ with h' | h'
  · have e := crossing Q i (γ := grp Q (y*w) (simpleRoot j)) ⟨y*w,j,rfl⟩ h' (by
      rw [← group_mul, ← mul_assoc, hzy]; exact hn)
    have e' : (y*w) * Q.cs.simple j * (y*w)⁻¹ = Q.cs.simple i := by
      simpa using conj_eq_of_root_eq Q.cs (w := y*w) (w' := 1) (i := j) (j := i) (by simpa [grp] using e)
    have eq : z * (w * Q.cs.simple j * w⁻¹) = y := by
      calc
        _ = Q.cs.simple i * ((y*w) * Q.cs.simple j * (y*w)⁻¹) * y := by rw [← hzy]; group
        _ = y := by rw [e',Q.cs.simple_mul_simple_self,one_mul]
    rwa [eq]
  · have hlt := short_refl w j hp y h'
    have hle := Q.cs.length_mul_le (Q.cs.simple i) (y * (w * Q.cs.simple j * w⁻¹))
    rw [← mul_assoc, hzy] at hle
    rw [Q.cs.length_simple] at hle
    omega
termination_by Q.cs.length z

theorem earlier_of_old (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (ho : IsBlockOrder Q L tb) (hm : IsBlockMin Q L b z) (f : AtomOf (CPFVtx Q.B))
    (hU : {f} ∈ Ublk Q F u 1 L b) (hold : OldAtQ Q (qv Q L z) f) : {f} ∈ Oblk Q F u 1 L tb b := by
  classical
  obtain ⟨ρ,⟨⟨w,j,hw⟩,hp⟩,horth,hn⟩ := hold
  subst ρ
  let t := w * Q.cs.simple j * w⁻¹
  have neg : bf Q (grp Q (z*w) (simpleRoot j)) (eL Q L) < 0 := by
    rw [group_mul, ← grp_inv_apply Q z (eL Q L)]
    exact (geometricForm_geometricRepresentation Q.cs z _ _).trans_lt hn
  have hle : ∀ i, grp Q (z*w) (simpleRoot j) i ≤ 0 := by
    rcases sign_root Q (γ := grp Q (z*w) (simpleRoot j)) ⟨z*w,j,rfl⟩ with hp' | h
    · rw [pair_comm,expand_pair] at neg
      exfalso; apply (not_lt_of_ge _ neg)
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hp' i) (by rw [eL_pair Q L (omega_exists Q)]; split <;> norm_num)
    · exact h
  have hlt := short_refl Q w j hp z hle
  let b' := z * t * cw Q
  have hw2 : cw Q * cw Q = 1 := colour_invol Q false
  have hb' : b' * cw Q = z*t := by simp [b',mul_assoc,hw2]
  have hbefore : tb b' < tb b := ho.2 _ _ (lt_of_le_of_lt
    (Nat.sInf_le (show ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g*b'*cw Q) = Q.cs.length (z*t) from
      ⟨1,Subgroup.one_mem _,by rw [one_mul,hb']⟩)) (hm.2 ▸ hlt))
  obtain ⟨hmem,g,hg,hS⟩ := Finset.mem_filter.mp hU
  obtain ⟨g₀,hg₀,hz⟩ := hm.1
  refine Finset.mem_filter.mpr ⟨hU,Finset.mem_filter.mpr ⟨hmem,b',hbefore,g*g₀⁻¹,
    Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hg₀),?_⟩⟩
  intro A hA x hx
  have hv := hS A hA x hx
  obtain rfl := Finset.mem_singleton.mp hA
  have ht : grp Q t (lam Q x.root) = lam Q x.root := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple j * w⁻¹) _ = _
    rw [geometricRepresentation_conj_apply]
    change lam Q x.root - (2 * bf Q _ _) • _ = _
    rw [horth x hx]; simp
  rw [hv]
  change grp Q (g*b) _ = grp Q (g*g₀⁻¹ * (z*t*cw Q)) _
  rw [group_mul Q (g*g₀⁻¹), group_mul Q (z*t)]
  change _ = grp Q _ (grp Q (z*t) (lam Q x.root))
  rw [group_mul Q z t, ht, lam, ← group_mul Q z (cw Q), ← group_mul Q (g*g₀⁻¹), hz]
  have eg : g*g₀⁻¹ * (g₀*b*cw Q*cw Q) = g*b := by rw [mul_assoc (g₀*b),hw2,mul_one]; group
  rw [eg]

/-! ## Fixed atoms carry positive roots perpendicular to the opposite colour -/

theorem own_colour_neg (i : Q.B) : grp Q (Q.chi.prod (Q.chi.colour i)) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [colour_act]
  by_cases hj : i = j
  · subst j; simp [bf, geometricForm_simpleRoot_self,simpleRoot_apply_self] <;> norm_num
  · by_cases hc : Q.chi.colour j = Q.chi.colour i
    · rw [if_pos hc, show bf Q (simpleRoot i) (simpleRoot j) = 0 from geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hj hc.symm]
      simp [simpleRoot,hj]
    · simp [hc, simpleRoot,Finsupp.single_apply,hj]

theorem Sroot (a : Q.B →₀ ℝ)
    (h : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) :
    Sphi Q.chi a = grp Q (Q.chi.prod true) a := by
  unfold Sphi
  rw [if_neg h]
  split
  · rename_i h'
    obtain ⟨i,hi,e | e⟩ := h'
    · subst a; simpa [hi] using (own_colour_neg Q i).symm
    · subst a; rw [map_neg, ← hi, own_colour_neg]
  · rfl

theorem label_fixed (F : F16.Refl) (a : Q.B →₀ ℝ)
    (hn : ¬∃ i, InJ Q F i ∧ a = -simpleRoot i) (ha : a ∈ aPos Q.cs)
    (hf : (match F with | .S => Sphi Q.chi a | .SR => Sphi Q.chi (Rphi Q.chi a)) = a) :
    InA Q F a := by
  classical
  have hfix : cKb Q F a = a := by
    cases F with
    | S => exact (Sroot Q a hn).symm.trans hf
    | SR =>
      change Sphi Q.chi (Rphi Q.chi a) = a at hf
      by_cases ew : ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i
      · obtain ⟨i,hi,rfl⟩ := ew
        have hw : ∃ j, Q.chi.colour j = false ∧ (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j := ⟨i,hi,rfl⟩
        have hneg : ∃ j, Q.chi.colour j = false ∧ -(simpleRoot i : Q.B →₀ ℝ) = -simpleRoot j := ⟨i,hi,rfl⟩
        rw [Rphi,if_pos hw,Sphi,if_pos hneg] at hf
        change grp Q (Q.chi.prod false) (simpleRoot i) = simpleRoot i
        rw [← hi,own_colour_neg]; exact hf
      · have hR : Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a := by
          change ¬∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i at hn
          unfold Rphi; rw [if_neg ew, if_neg hn]; rfl
        by_cases hN : ∃ i, Q.chi.colour i = false ∧ Rphi Q.chi a = -simpleRoot i
        · have hsame : Rphi Q.chi a = a := by simpa only [Sphi,if_pos hN] using hf
          have az := lemma0_fix Q.cs Q.chi a (hR.symm.trans hsame)
          rw [az]; exact map_zero _
        · rw [Sroot Q _ hN,hR,group_mul,← group_mul,colour_invol] at hf
          simpa [grp,cKb,cK] using hf
  have horth (i : Q.B) (hi : ¬ InJ Q F i) : bf Q a (simpleRoot i) = 0 := by
    have h := congrArg (fun x : Q.B →₀ ℝ => x i) hfix
    change cKb Q F a i = a i at h
    rw [k_act,if_neg hi] at h; linarith
  refine ⟨?_,horth⟩
  rcases (F16.mem_aPos Q.cs a).mp ha with h | ⟨i,rfl⟩
  · exact h
  · have hi : ¬ InJ Q F i := fun he => hn ⟨i,he,rfl⟩
    have e := horth i hi
    simp [bf,geometricForm_simpleRoot_self] at e

theorem atom_data (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G)
    (f : AtomOf (CPFVtx Q.B)) (hU : {f} ∈ Ublk Q F u 1 L b) :
    f.val ∈ cpf Q.cs Q.chi ∧ f.val.image (pieceT Q (some F) u 1) = f.val := by
  classical
  have hpiece := (Finset.mem_filter.mp hU).1
  change {f} ∈ ((atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1)).map _).powerset.filter _ at hpiece
  have hm := (Finset.mem_powerset.mp (Finset.mem_filter.mp hpiece).1) (Finset.mem_singleton_self f)
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hm
  have h := F16.atoms_spec _ _ _ hs
  exact ⟨h.1,h.2.2⟩

theorem fixed_A (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b z : Q.G) (hc : IsCoreBlock Q F u 1 L b z)
    (f : AtomOf (CPFVtx Q.B)) (hU : {f} ∈ Ublk Q F u 1 L b) (hf : IsFFixed Q f)
    (a : Q.B →₀ ℝ) (ha : HasRoot Q f a) : InA Q F a := by
  classical
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hf
  have same (y) (hy : y ∈ f.val) : y.root = x.root := by
    have h₁ := Finset.mem_image_of_mem CPFVtx.root hy
    have h₂ := Finset.mem_image_of_mem CPFVtx.root hx
    rw [hr,Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm
  obtain ⟨hfcpf,hT⟩ := atom_data Q F u L b f hU
  have hat := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mp hfcpf
  obtain ⟨s,hs,w,hsw⟩ := hat
  obtain ⟨a,ha,hax⟩ := (hsw x).1 hx
  have hpos := ((F16.CpfApi.mem_gammaC_iff Q.chi _).mp hs).1 ha
  have hxa : a = x.root := congrArg CPFVtx.root hax
  have memT : pieceT Q (some F) u 1 x ∈ f.val := hT ▸ Finset.mem_image_of_mem _ hx
  refine label_fixed Q F x.root ?_ ?_ ?_
  · rintro ⟨i,hi,he⟩
    have hN : IsNAtom Q F f := ⟨⟨x,hx⟩, fun y hy => ⟨i,hi,(same y hy).trans he⟩⟩
    have hA : f ∈ Ablk Q F u 1 L b := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨{f},hU,Finset.mem_singleton_self _⟩,hN⟩
    simpa [hc.1] using hA
  · exact hxa ▸ hpos
  · have e := same _ memT
    cases F <;> simpa [pieceT,FxO,Fx,SRx,Sx,Rx,act,dact,Finsupp.mapDomain_id] using e

/-! ## The signed action on both endpoints places their difference on the fixed line -/

theorem point_parabolic (L : Finset Q.B) {p : Q.B →₀ ℝ} (hp : p ∈ EL Q L)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) : grp Q g p = p := by
  let H : Subgroup Q.G := {
    carrier := {w | grp Q w p = p}
    one_mem' := by simp [grp]
    mul_mem' := fun {a b} ha hb => show grp Q (a*b) p = p by rw [group_mul,hb,ha]
    inv_mem' := fun {a} ha => by
      change grp Q a p = p at ha
      change grp Q a⁻¹ p = p
      conv_lhs => arg 2; rw [← ha]
      exact geometricRepresentation_inv_apply_apply Q.cs a p }
  have inc : F16.parabolic Q.cs ↑L ≤ H :=
    (parabolic_le_iff Q.cs).mpr (fun i hi => (mem_EL Q L p).mp hp i hi)
  exact inc hg

theorem signed_to_frame (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b z : Q.G)
    (hn : IsNF Q L u 1) (hm : IsBlockMin Q L b z) (c : AtomOf (CPFVtx Q.B)) (hU : {c} ∈ Ublk Q F u 1 L b)
    (x y : CPFVtx Q.B) (hx : x ∈ c.val) (hy : y ∈ c.val) (he : y.root = cKb Q F x.root)
    (hxy : grp Q u x.pt = -y.pt) (hyx : grp Q u y.pt = -x.pt) : Pv Q F x.root ∈ Eprime Q L z := by
  classical
  obtain ⟨g,hg,hS⟩ := (Finset.mem_filter.mp hU).2
  obtain ⟨g₀,hg₀,hz⟩ := hm.1
  let p := (1/2 : ℝ) • (x.pt - y.pt)
  have hfix : p ∈ EL Q L := by
    apply (mem_EL Q L p).mpr
    apply ((hn.2.2 p).mp ?_).1
    have hd : dlin Q 1 p = p := by change Finsupp.mapDomain (1 : Equiv.Perm Q.B) p = p; exact Finsupp.mapDomain_id
    rw [pLin,LinearMap.comp_apply,hd]
    simp [p,hxy,hyx,smul_sub,sub_eq_add_neg,add_comm]
  have hrep : grp Q (g*b*cw Q) (Pv Q F x.root) = p := by
    have hw : ∀ a, grp Q (cw Q) (lam Q a) = xv Q.chi a := by
      intro a
      unfold lam
      rw [← group_mul, show cw Q * cw Q = 1 from colour_invol Q false]
      simp [grp]
    rw [group_mul]
    unfold Pv
    simp only [map_smul,map_sub,hw,← he,p,hS c (Finset.mem_singleton_self _) x hx,
      hS c (Finset.mem_singleton_self _) y hy]
  have hz' : z = (g₀*g⁻¹)*(g*b*cw Q) := by rw [hz]; group
  change grp Q z (Pv Q F x.root) ∈ EL Q L
  rw [hz',group_mul,hrep,point_parabolic Q L hfix (Subgroup.mul_mem _ hg₀ (Subgroup.inv_mem _ hg))]
  exact hfix

theorem root_unique (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G) (c : AtomOf (CPFVtx Q.B))
    (hU : {c} ∈ Ublk Q F u 1 L b) (x y : CPFVtx Q.B) (hx : x ∈ c.val) (hy : y ∈ c.val)
    (h : x.root = y.root) : x = y :=
  F16.cpf_root_injOn Q.cs Q.chi _ (atom_data Q F u L b c hU).1 _ hx _ hy h

theorem choose_eq (a p : Q.B →₀ ℝ) (hp : ∃ w, grp Q w (xv Q.chi a) = p) :
    grp Q (chooseU Q.chi a p) (xv Q.chi a) = p := Classical.epsilon_spec hp

theorem xv_colour (d : Bool) (r : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod d) r) =
    -(grp Q (Q.chi.prod d) (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r))) := by
  let C := Q.chi.prod true * Q.chi.prod false
  let s := Q.chi.prod d
  have e : C * s * C = s := by
    cases d <;> dsimp [C,s] <;> simp only [mul_assoc, ← mul_assoc (Q.chi.prod false) (Q.chi.prod false),
      colour_invol,one_mul,← mul_assoc (Q.chi.prod true) (Q.chi.prod true),mul_one]
  have h := (F16.one_sub_cox_bijective Q.cs Q.chi)
  apply h.1.1
  change xv Q.chi _ - grp Q C (xv Q.chi _) = -(grp Q s _) - grp Q C (-(grp Q s _))
  have sol (a) : xv Q.chi a - grp Q C (xv Q.chi a) = a := h.2 a
  change xv Q.chi (grp Q s r) - grp Q C _ = -(grp Q s (grp Q C (xv Q.chi r))) - grp Q C (-(grp Q s (grp Q C (xv Q.chi r))))
  rw [sol,map_neg,← group_mul Q C s, ← group_mul Q (C*s), e]
  rw [neg_sub_neg,← map_sub, sol]

/-! ## The two clauses at the frame vector, given the signed SR lift -/

theorem root_ap (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G)
    (c : AtomOf (CPFVtx Q.B)) (hU : {c} ∈ Ublk Q F u 1 L b) (x : CPFVtx Q.B) (hx : x ∈ c.val) :
    x.root ∈ aPos Q.cs := by
  obtain ⟨s,hs,w,H⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mp (atom_data Q F u L b c hU).1
  obtain ⟨a,ha,e⟩ := (H x).mp hx
  have ex : a = x.root := congrArg CPFVtx.root e
  exact ex ▸ ((F16.CpfApi.mem_gammaC_iff Q.chi _).mp hs).1 ha

theorem moved_nonN (F : F16.Refl) (r : Q.B →₀ ℝ) (ha : cKb Q F r ∈ aPos Q.cs) (hm : cKb Q F r ≠ r) :
    ¬ ∃ i, InJ Q F i ∧ r = -simpleRoot i := by
  rintro ⟨i,hi,e⟩
  have hneg : cKb Q F r i = -1 := by rw [k_act,if_pos hi,sub_zero,e]; simp [simpleRoot]
  rcases (F16.mem_aPos Q.cs _).mp ha with h | ⟨j,hj⟩
  · have hp := h.2 i; rw [hneg] at hp; norm_num at hp
  · have he : i = j := by
      by_contra hh; simp [hj,simpleRoot,Finsupp.single_apply] at hneg; exact hh hneg.symm
    exact hm (hj.trans (he ▸ e.symm))

theorem s_signed (u : Q.G) (x : CPFVtx Q.B) (hN : ¬ ∃ i, InJ Q .S i ∧ x.root = -simpleRoot i)
    (hpt : ∃ w, grp Q w (xv Q.chi x.root) = x.pt) :
    (pieceT Q (some .S) u 1 x).root = cKb Q .S x.root ∧
    (pieceT Q (some .S) u 1 x).pt = -grp Q u x.pt := by
  let p := grp Q u x.pt
  have T : pieceT Q (some .S) u 1 x = Sx Q.chi ⟨x.root,p⟩ := by
    simp [pieceT,FxO,Fx,act,dact,Finsupp.mapDomain_id,p,grp]
  rw [T]
  refine ⟨Sroot Q _ hN,?_⟩
  have hchoose : grp Q (chooseU Q.chi x.root p) (xv Q.chi x.root) = p := by
    obtain ⟨w,hw⟩ := hpt
    exact choose_eq Q _ _ ⟨u*w,by rw [group_mul,hw]⟩
  have lv : x.root ∉ lev Q.chi 0 := by
    simpa [lev,InJ] using hN
  have hlam : F16.lam Q.chi x.root = Q.chi.prod false := by simp [F16.lam,lvlFactor,lv]
  change grp Q (chooseU Q.chi x.root p * F16.lam Q.chi x.root) (xv Q.chi (Sphi Q.chi x.root)) = -p
  rw [hlam, Sroot Q _ hN, xv_colour, group_mul, map_neg, map_neg, ← group_mul Q (Q.chi.prod false),
    ← group_mul Q (Q.chi.prod false * Q.chi.prod true)]
  have he : (Q.chi.prod false * Q.chi.prod true) * (Q.chi.prod true * Q.chi.prod false) = 1 := by
    rw [← mul_assoc, mul_assoc (Q.chi.prod false),colour_invol,mul_one,colour_invol]
  rw [he, show ∀ v, grp Q 1 v = v from geometricRepresentation_one_apply Q.cs,hchoose]

def SRLift : Prop := ∀ (Q : CoxFactor) (u : Q.G) (x : CPFVtx Q.B),
  x.root ∈ aPos Q.cs → (¬ ∃ i, InJ Q .SR i ∧ x.root = -simpleRoot i) →
  (∃ w, grp Q w (xv Q.chi x.root) = x.pt) →
  (pieceT Q (some .SR) u 1 x).root = cKb Q .SR x.root ∧
  (pieceT Q (some .SR) u 1 x).pt = -grp Q u x.pt

theorem complete_of_sr (hSR : SRLift) : QFrame := by
  classical
  apply qFrame_of_at
  intro Q _ F u L tb b z hs hn
  obtain ⟨hnf,_,_,ho,hm,hc,hz,_,_⟩ := hs
  constructor
  · rintro f hfU hf a ha ⟨ρ,hpos,horth,hneg⟩
    exact earlier_of_old Q F u L tb b z ho hm f hfU
      (oldAtQ_of_fixed Q F lamTie _ f hf a ha (fixed_A Q F u L b z hc f hfU hf a ha) ρ hpos horth hneg)
  · rintro c hU _ r ⟨x,hx,hrx⟩ ⟨y,hy,hry⟩ hne
    subst r
    have he : cKb Q F y.root = x.root := by rw [hry,k_twice]
    have e2 : cKb Q F y.root ≠ y.root := by rw [he,hry]; exact Ne.symm hne
    obtain ⟨g,hg,hS⟩ := (Finset.mem_filter.mp hU).2
    have img := (atom_data Q F u L b c hU).2
    have both (v w : CPFVtx Q.B) (hv : v ∈ c.val) (hw : w ∈ c.val) (eqw : w.root = cKb Q F v.root)
        (hne' : cKb Q F v.root ≠ v.root) : grp Q u v.pt = -w.pt := by
      have hmvd := moved_nonN Q F v.root (eqw ▸ root_ap Q F u L b c hU w hw) hne'
      have hp : ∃ g, grp Q g (xv Q.chi v.root) = v.pt := ⟨g*b,(hS _ (Finset.mem_singleton_self _) _ hv).symm⟩
      have hap := root_ap Q F u L b c hU v hv
      have ht : (pieceT Q (some F) u 1 v).root = cKb Q F v.root ∧
          (pieceT Q (some F) u 1 v).pt = -grp Q u v.pt := by
        cases F with
        | S => exact s_signed Q u v hmvd hp
        | SR => exact hSR Q u v hap hmvd hp
      have hv' : pieceT Q (some F) u 1 v ∈ c.val := img ▸ Finset.mem_image_of_mem _ hv
      have e := root_unique Q F u L b c hU _ w hv' hw (ht.1.trans eqw.symm)
      have eqpt := ht.2; rw [e] at eqpt
      rw [eqpt, neg_neg]
    exact moved_clauses Q F L hm hz hn _ hne (signed_to_frame Q F u L b z hnf hm c hU x y hx hy hry
      (both x y hx hy hry hne) (both y x hy hx he.symm e2))

/-! ## The effect of the rotation factor on root coordinates and points -/

theorem xv_cox (r : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) r) =
      grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r) := by
  let C := Q.chi.prod true * Q.chi.prod false
  have h := F16.one_sub_cox_bijective Q.cs Q.chi
  have sol (a) : xv Q.chi a - grp Q C (xv Q.chi a) = a := h.2 a
  apply h.1.1
  change xv Q.chi _ - grp Q C (xv Q.chi _) = grp Q C (xv Q.chi r) - grp Q C (grp Q C (xv Q.chi r))
  rw [sol,← map_sub,sol]

theorem xv_neg' (r : Q.B →₀ ℝ) : xv Q.chi (-r) = -xv Q.chi r := by
  have h := F16.one_sub_cox_bijective Q.cs Q.chi
  apply h.1.1
  simp only [LinearMap.sub_apply,LinearMap.id_apply,map_neg,h.2]

theorem refl_apply (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) (x : Q.B →₀ ℝ) :
    grp Q (rootRefl Q.cs r) x = x - (2 * bf Q r x) • r := by
  obtain ⟨w,i,hw⟩ := hr
  have hex : ∃ t, IsRootReflection Q.cs r t := ⟨_,w,i,hw,rfl⟩
  obtain ⟨v,j,hv,he⟩ := (Classical.epsilon_spec hex : IsRootReflection Q.cs r (rootRefl Q.cs r))
  change rootRefl Q.cs r = _ at he
  rw [he,← hv]; exact geometricRepresentation_conj_apply Q.cs v j x

theorem refl_cox_xv (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
    grp Q (rootRefl Q.cs r) (grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r)) = xv Q.chi r := by
  let C := Q.chi.prod true * Q.chi.prod false
  let x := xv Q.chi r
  let y := grp Q C x
  have e : x - y = r := (F16.one_sub_cox_bijective Q.cs Q.chi).2 r
  have norm : bf Q y y = bf Q x x := geometricForm_geometricRepresentation Q.cs C x x
  have nr : bf Q r r = 1 := by obtain ⟨w,i,hw⟩ := hr; rw [← hw]; exact geometricForm_root_self Q.cs w i
  have h : 2 * bf Q r y = -1 := by
    rw [← e] at nr ⊢
    unfold bf at norm nr ⊢
    simp only [map_sub,LinearMap.sub_apply] at nr ⊢
    rw [geometricForm_comm y x] at nr
    linarith
  change grp Q _ y = x
  rw [refl_apply Q r hr, h, neg_one_smul,sub_neg_eq_add,← e]; abel

theorem sr_regular_R (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs)
    (hb : ¬ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i)
    (hw : ¬ ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) :
    Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a ∧
    ¬ ∃ i, Q.chi.colour i = false ∧ Rphi Q.chi a = -simpleRoot i := by
  have hR : Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a := by
    unfold Rphi; rw [if_neg hw, if_neg hb]; rfl
  refine ⟨hR,?_⟩
  rintro ⟨i,hi,hei⟩
  let v := grp Q (Q.chi.prod false) a
  have he : grp Q (Q.chi.prod true) v = -simpleRoot i := by simpa only [hR,group_mul,v] using hei
  have hr : a ∈ roots Q.cs := by
    rcases (F16.mem_aPos Q.cs a).mp ha with h | ⟨j,rfl⟩
    · exact h.1
    · exact (neg_mem_roots_iff Q.cs _).mpr (simpleRoot_mem_roots Q.cs j)
  have hi' := congrArg (fun x : Q.B →₀ ℝ => x i) he
  change grp Q (Q.chi.prod true) v i = -(simpleRoot i i) at hi'
  rw [colour_act,hi] at hi'
  simp [simpleRoot] at hi'
  have hvn : ∀ j, v j ≤ 0 := (sign_root Q (geometricRepresentation_mem_roots Q.cs (Q.chi.prod false) hr)).resolve_left
    (fun hp => by have := hp i; change 0 ≤ v i at this; linarith)
  have v_eq : v = -simpleRoot i := by
    ext j
    cases hj : Q.chi.colour j with
    | false =>
      have e := congrArg (fun x : Q.B →₀ ℝ => x j) he
      change grp Q (Q.chi.prod true) v j = _ at e
      simpa [colour_act,hj] using e
    | true =>
      have hij : i ≠ j := fun h => by rw [h,hj] at hi; contradiction
      have h0 : 0 ≤ a j := by
        rcases (F16.mem_aPos Q.cs a).mp ha with h | ⟨k,ek⟩
        · exact h.2 j
        · have hk : k ≠ j := fun h => hb ⟨j,hj,h ▸ ek⟩
          simp [ek,simpleRoot,Finsupp.single_apply,hk]
      have hvj : v j = a j := by simp [v,colour_act,hj]
      simp [simpleRoot,Finsupp.single_apply,hij]
      exact le_antisymm (hvn j) (hvj ▸ h0)
  apply hw
  refine ⟨i,hi,?_⟩
  have ee := congrArg (grp Q (Q.chi.prod false)) v_eq
  change grp Q (Q.chi.prod false) (grp Q (Q.chi.prod false) a) = grp Q (Q.chi.prod false) (-simpleRoot i) at ee
  rw [← group_mul,colour_invol, map_neg, ← hi,own_colour_neg,neg_neg] at ee
  simpa [grp] using ee

open Classical in
def KappaOnB : Prop := ∀ (Q : CoxFactor) (a : Q.B →₀ ℝ), a ∈ aPos Q.cs →
  (¬∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i) →
  kappa Q.chi a = if ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i then 1 else rootRefl Q.cs a

/-! ## The SR lift from the rotation product -/

theorem vertex_ext {v w : CPFVtx Q.B} (hr : v.root = w.root) (hp : v.pt = w.pt) : v = w := by
  cases v; cases w; congr

theorem s_on_neg_white (i : Q.B) (hi : Q.chi.colour i = false) (p : Q.B →₀ ℝ)
    (hp : ∃ w, grp Q w (xv Q.chi (-simpleRoot i)) = p) :
    Sx Q.chi ⟨-simpleRoot i,p⟩ = ⟨-simpleRoot i,p⟩ := by
  classical
  let a : Q.B →₀ ℝ := -simpleRoot i
  have hn : ∃ j, Q.chi.colour j = false ∧ a = -simpleRoot j := ⟨i,hi,rfl⟩
  have lv : a ∈ lev Q.chi 0 := by simpa [lev] using hn
  have hs : Sphi Q.chi a = a := by unfold Sphi; rw [if_pos hn]
  have hroot : a ∈ roots Q.cs := (neg_mem_roots_iff Q.cs _).mpr (simpleRoot_mem_roots Q.cs i)
  have hcw : grp Q (cw Q) (lam Q a) = xv Q.chi a := by
    unfold lam; rw [← group_mul, show cw Q * cw Q = 1 from colour_invol Q false]; simp [grp]
  have e : grp Q (rootRefl Q.cs a) (lam Q a) = grp Q (cw Q) (lam Q a) := by
    rw [refl_apply Q a hroot, pair_comm Q a]
    ext j
    change _ = grp Q (Q.chi.prod false) (lam Q a) j
    rw [colour_act]
    have hneg : bf Q (lam Q a) a = -bf Q (lam Q a) (simpleRoot i) := by simp [a,bf]
    simp only [hneg, Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,lam_pair]
    by_cases he : i = j
    · subst j; simp [a,hi,simpleRoot]
    · cases hj : Q.chi.colour j <;> simp [a,hi,hj,simpleRoot,Finsupp.single_apply,he]
  have hp' := choose_eq Q a p hp
  change Sx Q.chi ⟨a,p⟩ = ⟨a,p⟩
  apply vertex_ext Q
  · exact hs
  · change grp Q (chooseU Q.chi a p * F16.lam Q.chi a) (xv Q.chi (Sphi Q.chi a)) = p
    rw [hs,F16.lam,lvlFactor,if_pos lv,group_mul,group_mul]
    change grp Q _ (grp Q _ (lam Q a)) = _
    rw [e,hcw,hp']

theorem sr_of_kappa (hκ : KappaOnB) : SRLift := by
  classical
  intro Q u x ha hn hx
  let a := x.root
  let p := grp Q u x.pt
  let v : CPFVtx Q.B := ⟨a,p⟩
  have hp : ∃ w, grp Q w (xv Q.chi a) = p := by
    obtain ⟨w,hw⟩ := hx
    exact ⟨u*w,by rw [group_mul,hw]⟩
  have hch := choose_eq Q a p hp
  have hT : pieceT Q (some .SR) u 1 x = Sx Q.chi (Rx Q.chi v) := by
    simp [v,a,p,pieceT,FxO,Fx,SRx,act,dact,Finsupp.mapDomain_id,grp]
  rw [hT]
  change ¬∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i at hn
  have hk := hκ Q a ha hn
  change (Sx Q.chi (Rx Q.chi v)).root = grp Q (Q.chi.prod false) a ∧ (Sx Q.chi (Rx Q.chi v)).pt = -p
  by_cases he : ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i
  · obtain ⟨i,hi,hai⟩ := he
    have hex : ∃ j, Q.chi.colour j = false ∧ a = simpleRoot j := ⟨i,hi,hai⟩
    rw [if_pos hex] at hk
    have hR : Rphi Q.chi a = -a := by unfold Rphi; rw [if_pos hex]
    have hRx : Rx Q.chi v = ⟨-simpleRoot i,-p⟩ := by
      apply vertex_ext Q
      · exact hR.trans (congrArg Neg.neg hai)
      · change grp Q (chooseU Q.chi a p * kappa Q.chi a) (xv Q.chi (Rphi Q.chi a)) = -p
        rw [hk,mul_one,hR,xv_neg',map_neg,hch]
    have hp' : ∃ w, grp Q w (xv Q.chi (-simpleRoot i)) = -p :=
      ⟨chooseU Q.chi a p, by rw [← hai,xv_neg',map_neg,hch]⟩
    rw [hRx,s_on_neg_white Q i hi _ hp',hai,← hi,own_colour_neg]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hR, hN⟩ := sr_regular_R Q a ha hn he
    have hr : a ∈ roots Q.cs := by
      rcases (F16.mem_aPos Q.cs a).mp ha with h | ⟨i,e⟩
      · exact h.1
      · exact e ▸ (neg_mem_roots_iff Q.cs _).mpr (simpleRoot_mem_roots Q.cs i)
    have hRx : Rx Q.chi v = ⟨Rphi Q.chi a,p⟩ := by
      apply vertex_ext Q
      · rfl
      · change grp Q (chooseU Q.chi a p * kappa Q.chi a) (xv Q.chi (Rphi Q.chi a)) = p
        rw [hk,if_neg he,hR,xv_cox,group_mul,refl_cox_xv Q a hr,hch]
    have hRy : ∃ w, grp Q w (xv Q.chi (Rphi Q.chi a)) = p :=
      ⟨chooseU Q.chi a p * kappa Q.chi a,congrArg CPFVtx.pt hRx⟩
    have e := s_signed Q 1 ⟨Rphi Q.chi a,p⟩ hN hRy
    have es : pieceT Q (some .S) 1 1 ⟨Rphi Q.chi a,p⟩ = Sx Q.chi ⟨Rphi Q.chi a,p⟩ := by
      simp [pieceT,FxO,Fx,act,dact,Finsupp.mapDomain_id]
    rw [es] at e
    rw [hRx]
    refine ⟨e.1.trans ?_,by simpa [grp] using e.2⟩
    change grp Q (Q.chi.prod true) (Rphi Q.chi a) = _
    rw [hR,group_mul,← group_mul,colour_invol]; simp [grp]

/-! ## An alternating sequence of chambers on the Coxeter plane -/

def stepColour (n : ℕ) : Bool := decide (n % 2 = 1)

theorem colour_step (n : ℕ) : stepColour (n+1) = !(stepColour n) := by
  unfold stepColour
  by_cases h : n % 2 = 1
  · simp [h,show (n+1)%2 ≠ 1 by omega]
  · simp [h,show (n+1)%2 = 1 by omega]

noncomputable def prefixW (Q : CoxFactor) : ℕ → Q.G
  | 0 => 1
  | n+1 => prefixW Q n * Q.chi.prod (stepColour n)

theorem prefix_two (n : ℕ) :
    prefixW Q (n+2) = (Q.chi.prod false * Q.chi.prod true) * prefixW Q n := by
  induction n with
  | zero => simp [prefixW,stepColour]
  | succ n ih =>
    change prefixW Q (n+2) * Q.chi.prod (stepColour (n+2)) = _ * (prefixW Q n * _)
    rw [ih]; simp [colour_step,mul_assoc]

structure Sweep (Q : CoxFactor) where
  v : ℕ → Q.B →₀ ℝ
  initial : ∀ i, 0 < bf Q (v 0) (simpleRoot i)
  advance : ∀ n, n < Q.chi.order → v (n+1) = grp Q (Q.chi.prod (stepColour n)) (v n)
  active : ∀ n, n < Q.chi.order → ∀ i, Q.chi.colour i = stepColour n → 0 < bf Q (v n) (simpleRoot i)
  last : v Q.chi.order = -v 0

theorem colour_off (d : Bool) (i : Q.B) (h : ∀ j, Q.chi.colour j ≠ d) :
    grp Q (Q.chi.prod d) (simpleRoot i) = simpleRoot i := by
  ext j; simp [colour_act,h]

theorem rank_one_sweep (i : Q.B) (hi : ∀ j : Q.B, j = i) (hh : Q.chi.order = 2) :
    Nonempty (Sweep Q) := by
  let x : Q.B →₀ ℝ := simpleRoot i
  let v (n : ℕ) := if n = 0 then x else if n = 1 then grp Q (Q.chi.prod false) x else -x
  have same : ∀ d j, Q.chi.colour i ≠ d → Q.chi.colour j ≠ d := fun d j e => hi j ▸ e
  have flip : grp Q (Q.chi.prod (Q.chi.colour i)) x = -x := own_colour_neg Q i
  refine ⟨⟨v,?_,?_,?_,?_⟩⟩
  · intro j; rw [hi j]; simp [v,x,bf,geometricForm_simpleRoot_self]
  · intro n hn
    rw [hh] at hn
    interval_cases n
    · simp [v,stepColour]
    · change -x = grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) x)
      cases hc : Q.chi.colour i with
      | false =>
        have he : grp Q (Q.chi.prod true) x = x := colour_off Q true i (fun j => same true j (by simp [hc]))
        rw [hc] at flip; rw [flip,map_neg,he]
      | true =>
        have he : grp Q (Q.chi.prod false) x = x := colour_off Q false i (fun j => same false j (by simp [hc]))
        rw [he,← hc,flip]
  · intro n hn j hj
    rw [hh] at hn
    rw [hi j] at hj ⊢
    interval_cases n
    · simp [v,x,bf,geometricForm_simpleRoot_self]
    · have hc : Q.chi.colour i = true := hj
      have he : grp Q (Q.chi.prod false) x = x := colour_off Q false i (fun j => same false j (by simp [hc]))
      simp [v,he,x,bf,geometricForm_simpleRoot_self]
  · simp [v,hh]

theorem plane_sweep (a b : Q.B →₀ ℝ) {p : ℕ} (hp : 2 ≤ p) (hh : Q.chi.order = p)
    (hP : F9.IsPlane Q.cs (F16.Glue.toF9 Q.chi) a b (Real.cos (Real.pi / p))) :
    Nonempty (Sweep Q) := by
  let θ := Real.pi / (p : ℝ)
  let μ := Real.cos θ
  have hpp : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hscale : (p:ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hθπ : θ < Real.pi := by nlinarith [mul_lt_mul_of_pos_right hpp hθ]
  let A (n : ℕ) := ((n:ℝ)+1/2)*θ
  let D (n : ℕ) := Real.cos (A n)
  let U (n : ℕ) := Real.cos (A n - θ)
  let v (n : ℕ) := if stepColour n then U n • a + D n • b else D n • a + U n • b
  have hc0 : 0 < Real.cos (θ/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have hzero : v 0 = Real.cos (θ/2) • (a+b) := by
    have hA0 : A 0 = θ / 2 := by simp [A]; ring
    change D 0 • a + U 0 • b = _
    rw [show D 0 = Real.cos (θ/2) from congrArg Real.cos hA0,show U 0 = Real.cos (θ/2) by
      dsimp [U]; rw [hA0,show θ/2-θ = -(θ/2) by ring,Real.cos_neg],smul_add]
  have chamber : ∀ i, 0 < bf Q (a+b) (simpleRoot i) := fun i =>
    (pair_comm Q (simpleRoot i) (a+b)) ▸ (F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) hP i)
  have hA (n : ℕ) : A (n+1) = A n + θ := by simp [A]; ring
  have hU (n : ℕ) : U (n+1) = D n := by simp [U,D,hA]
  have hD (n : ℕ) : D (n+1) = 2*μ*D n - U n := by
    simp [D,U,hA,μ,Real.cos_add,Real.cos_sub]; ring
  have activeCoeff (n : ℕ) (hn : n < p) : 0 < U n - μ * D n := by
    have hn' : (n:ℝ)+1 ≤ p := by exact_mod_cast hn
    have hAng : A n < Real.pi := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hn' hθ.le]
    have pos : 0 < A n := by dsimp [A]; positivity
    simp [U,D,μ,Real.cos_sub]
    linarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi pos hAng) (Real.sin_pos_of_pos_of_lt_pi hθ hθπ)]
  have hwa : grp Q (Q.chi.prod false) a = a+(2*μ) • b := hP.white_a
  have hwb : grp Q (Q.chi.prod false) b = -b := hP.white_b
  have hba : grp Q (Q.chi.prod true) a = -a := hP.black_a
  have hbb : grp Q (Q.chi.prod true) b = b+(2*μ) • a := hP.black_b
  refine ⟨⟨v,?_,?_,?_,?_⟩⟩
  · intro i; rw [hzero]; simpa [bf,smul_eq_mul,mul_add] using mul_pos hc0 (chamber i)
  · intro n _
    cases h : stepColour n <;> simp only [v,colour_step,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,hD,hU,map_add,map_smul,hwa,hwb,hba,hbb] <;> module
  · intro n hn i hi
    have hneg : grp Q (Q.chi.prod (stepColour n)) (simpleRoot i) = -simpleRoot i := by
      rw [← hi]; exact own_colour_neg Q i
    have ch := chamber i
    change 0 < F16.CoxeterMatrix.geometricForm Q.M (a+b) (simpleRoot i) at ch
    simp only [map_add, LinearMap.add_apply] at ch
    have delta := activeCoeff n (hh ▸ hn)
    have hm : μ < 1 := hP.mu_lt_one
    cases h : stepColour n with
    | false =>
      have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod false) a (simpleRoot i)
      change bf Q (grp Q _ a) (grp Q _ _) = bf Q a _ at inv
      rw [h] at hneg
      rw [hwa,hneg] at inv
      simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv
      have e : bf Q a (simpleRoot i) = - μ * bf Q b (simpleRoot i) := by unfold bf; linarith
      have hpos : 0 < bf Q b (simpleRoot i) := by
        change 0 < bf Q a _ + bf Q b _ at ch; rw [e] at ch
        by_contra! hbad; nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) hbad]
      simp only [v,h,Bool.false_eq_true,ite_false,bf,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      change 0 < D n * bf Q a _ + U n * bf Q b _
      rw [e]; nlinarith [mul_pos delta hpos]
    | true =>
      have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod true) b (simpleRoot i)
      change bf Q (grp Q _ b) (grp Q _ _) = bf Q b _ at inv
      rw [h] at hneg
      rw [hbb,hneg] at inv
      simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv
      have e : bf Q b (simpleRoot i) = - μ * bf Q a (simpleRoot i) := by unfold bf; linarith
      have hpos : 0 < bf Q a (simpleRoot i) := by
        change 0 < bf Q a _ + bf Q b _ at ch; rw [e] at ch
        by_contra! hbad; nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) hbad]
      simp only [v,h,ite_true,bf,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      change 0 < U n * bf Q a _ + D n * bf Q b _
      rw [e]; nlinarith [mul_pos delta hpos]
  · have eD : D p = - Real.cos (θ/2) := by
      unfold D A
      rw [show ((p:ℝ)+1/2)*θ = Real.pi + θ/2 by linarith [show ((p:ℝ)+1/2)*θ = (p:ℝ)*θ + θ/2 by ring]]
      simp [Real.cos_add]
    have eU : U p = - Real.cos (θ/2) := by
      unfold U A
      rw [show ((p:ℝ)+1/2)*θ-θ = Real.pi - θ/2 by linarith [show ((p:ℝ)+1/2)*θ-θ = (p:ℝ)*θ - θ/2 by ring]]
      simp [Real.cos_sub]
    rw [hh,hzero]; cases h : stepColour p <;> simp [v,h,eD,eU,smul_add,add_comm]

theorem sweep_exists : Nonempty (Sweep Q) := by
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨a,b,μ,hP,_⟩
  · exact rank_one_sweep Q i hi (F9.Word.awWord_rank_one' Q.cs (toF9 Q.chi) ⟨i,hi⟩).2
  · obtain ⟨p,hp,he⟩ := F9.Angle.angle' Q.cs (toF9 Q.chi) hP
    subst μ
    exact plane_sweep Q a b hp (F9.Word.awWord_of_plane' Q.cs (toF9 Q.chi) hP).2 hP

/-! ## Rotation levels as crossings of the walls of these chambers -/

theorem travel (s : Sweep Q) (n : ℕ) (hn : n ≤ Q.chi.order) :
    grp Q (prefixW Q n) (s.v n) = s.v 0 := by
  induction n with
  | zero => simp [prefixW,grp]
  | succ n ih =>
    rw [prefixW,group_mul,s.advance n (by omega),← group_mul Q (Q.chi.prod _), colour_invol,
      show ∀ x, grp Q 1 x = x from geometricRepresentation_one_apply Q.cs]
    exact ih (by omega)

theorem positive_pair (x : Q.B →₀ ℝ) (hx : ∀ i, 0 < bf Q x (simpleRoot i))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) : 0 < bf Q x r := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! hz; exact root_ne_zero' Q hr.1 (Finsupp.ext hz)
  rw [expand_pair]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr.2 j) (hx j).le)
    ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hr.2 i) (Ne.symm hi)) (hx i)⟩

theorem prefix_positive (s : Sweep Q) (n : ℕ) (hn : n < Q.chi.order) (i : Q.B)
    (hi : Q.chi.colour i = stepColour n) : IsPosRoot Q (grp Q (prefixW Q n) (simpleRoot i)) := by
  let r := grp Q (prefixW Q n) (simpleRoot i)
  have hroot : r ∈ roots Q.cs := ⟨_,i,rfl⟩
  refine ⟨hroot,(sign_root Q hroot).resolve_right ?_⟩
  intro hneg
  have hpos : 0 < bf Q (s.v 0) r := by
    rw [← travel Q s n hn.le]
    change 0 < F16.CoxeterMatrix.geometricForm Q.M _ (F16.CoxeterSystem.geometricRepresentation Q.cs (prefixW Q n) (simpleRoot i))
    unfold grp; rw [geometricForm_geometricRepresentation]; exact s.active n hn i hi
  rw [expand_pair] at hpos
  exact (not_lt_of_ge (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j) (s.initial j).le)) hpos

theorem product_cross (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (hc : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (s.noncommProd Q.cs.simple hc) r i) :
    ∃ i ∈ s, r = simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (hn (by simpa [grp] using hr.2))
  | @insert i s hi ih =>
    have hc' : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    let w := s.noncommProd Q.cs.simple hc'
    have hs' := fun j (hj : j ∈ s) => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,group_mul] at hn
    have hroot : grp Q w r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs w hr.1
    by_cases hpos : ∀ j, 0 ≤ grp Q w r j
    · have hneg := (sign_root Q (geometricRepresentation_mem_roots Q.cs (Q.cs.simple i) hroot)).resolve_left hn
      have eq := crossing Q i hroot hpos hneg
      have hfix : grp Q w (simpleRoot i) = simpleRoot i := by
        rw [show grp Q w (simpleRoot i) = _ from colour_sum Q d s hs' hc' _]
        have hz (j) (hj : j ∈ s) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun h => hi (h ▸ hj))
            ((hs i (Finset.mem_insert_self ..)).trans (hs' j hj).symm)
        simp [Finset.sum_eq_zero (fun j hj => show (2*bf Q (simpleRoot i) (simpleRoot j)) • simpleRoot j = 0 by rw [hz j hj]; simp)]
      exact ⟨i,Finset.mem_insert_self ..,geometricRepresentation_apply_injective Q.cs w (eq.trans hfix.symm)⟩
    · obtain ⟨j,hj,e⟩ := ih hs' hc' hpos
      exact ⟨j,Finset.mem_insert_of_mem hj,e⟩

theorem colour_cross (d : Bool) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (Q.chi.prod d) r i) : ∃ i, Q.chi.colour i = d ∧ r = simpleRoot i := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  obtain ⟨i,hi,e⟩ := product_cross Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ r hr hn
  exact ⟨i,(Finset.mem_filter.mp hi).2,e⟩

def Layer (Q : CoxFactor) (n : ℕ) (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, Q.chi.colour i = stepColour n ∧ a = grp Q (cw Q) (grp Q (prefixW Q n) (simpleRoot i))

theorem undo_white (x : Q.B →₀ ℝ) : grp Q (cw Q) (grp Q (cw Q) x) = x := by
  rw [← group_mul,show cw Q * cw Q = 1 from colour_invol Q false]; simp [grp]

theorem linear_step (s : Sweep Q) {n : ℕ} (hn : n < Q.chi.order) {a : Q.B →₀ ℝ} (h : Layer Q n a) :
    Rphi Q.chi a = grp Q (Q.chi.prod true * Q.chi.prod false) a := by
  obtain ⟨i,hi,e⟩ := h
  let β := grp Q (prefixW Q n) (simpleRoot i)
  have hp : IsPosRoot Q β := prefix_positive Q s n hn i hi
  have hβ : grp Q (cw Q) a = β := by rw [e,undo_white]
  have hW : ¬∃ j, Q.chi.colour j = false ∧ a = simpleRoot j := by
    rintro ⟨j,hj,ej⟩
    rw [ej,cw,← hj,own_colour_neg] at hβ
    have nh := hp.2 j; rw [← hβ] at nh; norm_num [simpleRoot] at nh
  have hB : ¬∃ j, Q.chi.colour j = true ∧ a = -simpleRoot j := by
    rintro ⟨j,hj,ej⟩
    have nh := hp.2 j
    rw [← hβ,ej,cw,colour_act,hj] at nh; norm_num [simpleRoot] at nh
  unfold Rphi; rw [if_neg hW,if_neg hB]; rfl

theorem lev_plus_two (a : Q.B →₀ ℝ) (n : ℕ) :
    a ∈ lev Q.chi (n+2) ↔ ∃ y ∈ lev Q.chi n, Rphi Q.chi y = a := by
  unfold lev
  have h2 : (n+2) / 2 = n / 2 + 1 := by omega
  simp only [h2,show (n+2)%2 = n%2 by omega,Function.iterate_succ_apply']
  split <;> simp only [Set.mem_image,Set.mem_setOf_eq] <;> aesop

theorem levels (s : Sweep Q) (n : ℕ) (hn : n < Q.chi.order) (a : Q.B →₀ ℝ) :
    a ∈ lev Q.chi n ↔ Layer Q n a := by
  induction n using Nat.twoStepInduction generalizing a with
  | zero =>
    simp [lev,Layer,stepColour,prefixW,show ∀ x, grp Q 1 x = x from geometricRepresentation_one_apply Q.cs,cw]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨i,hi,by rw [← hi,own_colour_neg];exact e⟩
    · rintro ⟨i,hi,e⟩
      exact ⟨i,hi,by rw [← hi,own_colour_neg] at e;exact e⟩
  | one =>
    have e : prefixW Q 1 = cw Q := by simp [prefixW,stepColour,cw]
    simp [lev,Layer,stepColour,e,undo_white]
  | more n ih _ =>
    rw [lev_plus_two]
    have hs (i : Q.B) : grp Q (cw Q) (grp Q (prefixW Q (n+2)) (simpleRoot i)) =
        grp Q (Q.chi.prod true * Q.chi.prod false)
          (grp Q (cw Q) (grp Q (prefixW Q n) (simpleRoot i))) := by
      rw [prefix_two]
      simp only [group_mul]
      change grp Q (cw Q) (grp Q (cw Q) _) = grp Q _ (grp Q (cw Q) (grp Q (cw Q) _))
      rw [undo_white,undo_white]
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hl := (ih (by omega) v).mp hv
      obtain ⟨i,hi,he⟩ := hl
      refine ⟨i,by simpa [colour_step] using hi,?_⟩
      rw [linear_step Q s (by omega : n < Q.chi.order) ⟨i,hi,he⟩,he,hs]
    · rintro ⟨i,hi,rfl⟩
      have hy : Layer Q n (grp Q (cw Q) (grp Q (prefixW Q n) (simpleRoot i))) := ⟨i,by simpa [colour_step] using hi,rfl⟩
      exact ⟨_,(ih (by omega) _).mpr hy, (linear_step Q s (by omega) hy).trans (hs i).symm⟩

/-! ## A positive root crosses once in the alternating sequence -/

noncomputable def transported (Q : CoxFactor) (n : ℕ) (r : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (prefixW Q n)⁻¹ r

theorem prod_inv (d : Bool) : (Q.chi.prod d)⁻¹ = Q.chi.prod d :=
  inv_eq_of_mul_eq_one_right (colour_invol Q d)

theorem transport_succ (n : ℕ) (r : Q.B →₀ ℝ) :
    transported Q (n+1) r = grp Q (Q.chi.prod (stepColour n)) (transported Q n r) := by
  simp [transported,prefixW,mul_inv_rev,prod_inv,group_mul]

theorem untransport (n : ℕ) {r y : Q.B →₀ ℝ} :
    transported Q n r = y ↔ r = grp Q (prefixW Q n) y := by
  constructor
  · intro h; rw [← h]; exact (grp_inv_apply Q _ _).symm
  · rintro rfl; exact geometricRepresentation_inv_apply_apply Q.cs _ _

theorem window_layer (n : ℕ) (a : Q.B →₀ ℝ) :
    Layer Q n a ↔ ∃ i, Q.chi.colour i = stepColour n ∧
      transported Q n (grp Q (cw Q) a) = simpleRoot i := by
  constructor
  · rintro ⟨i,hi,e⟩; exact ⟨i,hi,(untransport Q n).mpr (by rw [e,undo_white])⟩
  · rintro ⟨i,hi,e⟩; refine ⟨i,hi,?_⟩
    rw [← (untransport Q n).mp e,undo_white]

theorem no_return (s : Sweep Q) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (n : ℕ) (hn : n < Q.chi.order) (h₀ : ¬ F16.IsNonneg (transported Q n r)) :
    ¬ F16.IsNonneg (transported Q (n+1) r) := by
  intro h₁
  have hroot : transported Q n r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs _ hr.1
  have hneg := (sign_root Q hroot).resolve_left h₀
  have hp : IsPosRoot Q (-transported Q n r) := ⟨(neg_mem_roots_iff Q.cs _).mpr hroot,fun i => by simpa using hneg i⟩
  obtain ⟨i,hi,he⟩ := colour_cross Q (stepColour n) _ hp (by
    intro hall
    have hz : transported Q (n+1) r = 0 := by
      ext j
      have hj := hall j
      rw [map_neg,← transport_succ] at hj
      exact le_antisymm (by simpa using hj) (h₁ j)
    exact root_ne_zero' Q (geometricRepresentation_mem_roots Q.cs (prefixW Q (n+1))⁻¹ hr.1) hz)
  have he' : transported Q n r = -(simpleRoot i) := neg_eq_iff_eq_neg.mp he
  have h := (untransport Q n).mp he'
  rw [map_neg] at h
  have hpre := (prefix_positive Q s n hn i hi).2
  exact root_ne_zero' Q hr.1 (Finsupp.ext fun j => le_antisymm
    (by simpa [h] using hpre j) (hr.2 j))

theorem cross_iff (s : Sweep Q) (a : Q.B →₀ ℝ) (r : Q.B →₀ ℝ) (he : grp Q (cw Q) a = r)
    (hr : IsPosRoot Q r) (n : ℕ) (hn : n < Q.chi.order) :
    a ∈ lev Q.chi n ↔ F16.IsNonneg (transported Q n r) ∧ ¬ F16.IsNonneg (transported Q (n+1) r) := by
  rw [levels Q s n hn,window_layer,he]
  constructor
  · rintro ⟨i,hi,e⟩
    constructor
    · rw [e]; intro j; simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num
    · rw [transport_succ,e,←hi,own_colour_neg]; intro h; have := h i; norm_num [simpleRoot] at this
  · rintro ⟨hp,hneg⟩
    rw [transport_succ] at hneg
    exact colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ hr.1,hp⟩ hneg

theorem last_negative (s : Sweep Q) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) :
    ¬ F16.IsNonneg (transported Q Q.chi.order r) := by
  intro h
  let g := prefixW Q Q.chi.order
  let y := transported Q Q.chi.order r
  have hy : IsPosRoot Q y := ⟨geometricRepresentation_mem_roots Q.cs _ hr.1,h⟩
  have hypos := positive_pair Q _ s.initial _ hy
  have hrpos := positive_pair Q _ s.initial _ hr
  have e := geometricForm_geometricRepresentation Q.cs g (s.v Q.chi.order) y
  change bf Q (grp Q g (s.v Q.chi.order)) (grp Q g (grp Q g⁻¹ r)) = bf Q (s.v Q.chi.order) y at e
  rw [grp_inv_apply,travel Q s _ le_rfl,s.last] at e
  have en : bf Q (-s.v 0) y = -bf Q (s.v 0) y := by simp [bf]
  rw [en] at e; linarith

open Classical in
theorem level_product (s : Sweep Q) (a : Q.B →₀ ℝ) (r : Q.B →₀ ℝ) (he : grp Q (cw Q) a = r)
    (hr : IsPosRoot Q r) (n : ℕ) (hn : n ≤ Q.chi.order) :
    ((List.range n).map (lvlFactor Q.chi a)).prod =
      (if F16.IsNonneg (transported Q n r) then 1 else rootRefl Q.cs a) := by
  classical
  induction n with
  | zero =>
    have hp : F16.IsNonneg (transported Q 0 r) := by
      rw [show transported Q 0 r = r by simp [transported,prefixW,grp]]
      exact hr.2
    simp [hp]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.prod_append,ih (by omega)]
    have hc := cross_iff Q s a r he hr n (by omega)
    by_cases h : F16.IsNonneg (transported Q n r)
    · by_cases h' : F16.IsNonneg (transported Q (n+1) r)
      · have hn' : a ∉ lev Q.chi n := fun hh => (hc.mp hh).2 h'
        simp [h,h',lvlFactor,hn']
      · simp [h,h',lvlFactor,hc.mpr ⟨h,h'⟩]
    · have h' := no_return Q s r hr n (by omega) h
      have hn' : a ∉ lev Q.chi n := fun hh => h (hc.mp hh).1
      simp [h,h',lvlFactor,hn']

theorem kappaOnB : KappaOnB := by
  classical
  intro Q a ha hn
  obtain ⟨s⟩ := sweep_exists Q
  by_cases hw : ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i
  · rw [if_pos hw]
    obtain ⟨i,hi,rfl⟩ := hw
    have none (n : ℕ) (hn : n < Q.chi.order) : simpleRoot i ∉ lev Q.chi n := by
      intro hl
      obtain ⟨j,hj,e⟩ := (levels Q s n hn _).mp hl
      have he := congrArg (grp Q (cw Q)) e
      rw [undo_white, cw,←hi,own_colour_neg] at he
      have hp := (prefix_positive Q s n hn j hj).2 i
      rw [← he] at hp; norm_num [simpleRoot] at hp
    unfold kappa
    have step (n : ℕ) (h : n ≤ Q.chi.order) :
        ((List.range n).map (lvlFactor Q.chi (simpleRoot i))).prod = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.range_succ,ih (by omega),lvlFactor,none n (by omega)]
    exact step _ le_rfl
  · rw [if_neg hw]
    have hr : IsPosRoot Q (grp Q (cw Q) a) := by
      rcases (F16.mem_aPos Q.cs a).mp ha with hp | ⟨i,rfl⟩
      · refine ⟨geometricRepresentation_mem_roots Q.cs _ hp.1,?_⟩
        by_contra h
        exact hw (colour_cross Q false a hp h)
      · cases hi : Q.chi.colour i with
        | true => exact False.elim (hn ⟨i,hi,rfl⟩)
        | false =>
          rw [map_neg,cw,←hi,own_colour_neg,neg_neg]
          refine ⟨simpleRoot_mem_roots Q.cs _,?_⟩
          intro j; simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num
    have e := level_product Q s a _ rfl hr _ le_rfl
    simpa [kappa,last_negative Q s _ hr] using e

end U09b2Aux

theorem unitProof_QFrame : QFrame := by
  exact U09b2Aux.complete_of_sr (U09b2Aux.sr_of_kappa U09b2Aux.kappaOnB)

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

--  C := the singleton atom of (a2, grp (g * b) (xv a2)); frame z0 = the block minimum, g' = z0^-1 * (g * b) * cw Q.

--     grp g' (lam Q a) in EpMinus Q u z0 (a T-stable nonempty singleton cpf face is an atom; T's point from Sx/SRx).

namespace U09b3Aux
variable (Q : CoxFactor)
theorem mul_apply (u v : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (u * v) x = grp Q u (grp Q v x) :=
  F16.Glue.geometricRepresentation_mul_apply _ _ _ _

theorem one_apply (x : Q.B →₀ ℝ) : grp Q 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply _ _

noncomputable abbrev col (d : Bool) := grp Q (Q.chi.prod d)

theorem prod_sq (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 :=
  F50.LemmaD.prod_mul_self_eq Q.chi d

theorem outside (d : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ d) (x : Q.B →₀ ℝ) :
    col Q d x i = x i :=
  F61.RankApi.IndepAux.prodX_coord_other Q.cs Q.chi d x hi

theorem xv_eqn (x : Q.B →₀ ℝ) :
    xv Q.chi x - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi x) = x :=
  (F16.one_sub_cox_bijective Q.cs Q.chi).2 x

theorem col_fix (d : Bool) (x : Q.B →₀ ℝ)
    (h : ∀ i, Q.chi.colour i = d → grp Q (Q.cs.simple i) x = x) : col Q d x = x := by
  apply Finset.noncommProd_induction _ _ _ (fun g => grp Q g x = x)
  · intro u v hu hv
    rw [mul_apply, hv, hu]
  · exact one_apply Q x
  · intro i hi
    exact h i (Finset.mem_filter.mp hi).2
theorem col_col (d : Bool) (x : Q.B →₀ ℝ) : col Q d (col Q d x) = x := by
  rw [← mul_apply, prod_sq, one_apply]

/-- In the frame coordinates, the defining equation for the vertex point is a difference of colour actions. -/
theorem lam_equation (x : Q.B →₀ ℝ) :
    col Q false (lam Q x) - col Q true (lam Q x) = x := by
  unfold lam cw
  rw [col_col]
  simpa only [mul_apply] using xv_eqn Q x

theorem lam_unique (a y : Q.B →₀ ℝ) (h : col Q false y - col Q true y = a) :
    lam Q a = y := by
  have he := (lam_equation Q a).trans h.symm
  let d := lam Q a - y
  have hd : col Q false d = col Q true d := by
    dsimp [d]
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_add_eq_add.mp he |> fun e => by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa [add_comm, add_left_comm, add_assoc] using e
  have hzero := F16.Glue.lemma0_fix Q.cs Q.chi d (by
    change grp Q (_ * _) d = d
    rw [mul_apply, hd, col_col])
  exact sub_eq_zero.mp hzero

theorem lam_cKb (F : Refl) (x : Q.B →₀ ℝ) :
    lam Q (cKb Q F x) = - col Q (match F with | .S => false | .SR => true) (lam Q x) := by
  apply lam_unique
  cases F <;> simp only [cKb, cK, map_neg]
  · change -(col Q false (col Q false _)) - -(col Q true (col Q false _)) = col Q true x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel
  · change -(col Q false (col Q true _)) - -(col Q true (col Q true _)) = col Q false x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel
/-- Taking one colour of simple-root coordinates in the frame equation computes the average weight. -/
theorem Mv_eq (F : Refl) (a : Q.B →₀ ℝ) : Mv Q F a = lamFix Q F a := by
  classical
  have he := lam_equation Q a
  unfold Mv lamFix
  rw [lam_cKb]
  ext i
  have ei := congrArg (fun v : Q.B →₀ ℝ => v i) he
  simp only [Finsupp.sub_apply] at ei
  cases hc : Q.chi.colour i with
  | false =>
    have hd := outside Q true i (by simp [hc]) (lam Q a)
    cases F <;> unfold partJ InJ epsJ <;> simp [hc, Finsupp.smul_apply, smul_eq_mul, hd] at ei ⊢
    linarith
  | true =>
    have hd := outside Q false i (by simp [hc]) (lam Q a)
    cases F <;> unfold partJ InJ epsJ <;> simp [hc, Finsupp.smul_apply, smul_eq_mul, hd] at ei ⊢
    linarith

theorem cKb_fixed (F : Refl) {a : Q.B →₀ ℝ} (ha : InA Q F a) : cKb Q F a = a := by
  apply col_fix Q _ a
  intro i hi
  change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) a = a
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_comm]
  have h := ha.2 i (by cases F <;> simp_all [InJ])
  unfold bf at h
  simp [h]

theorem lam_tie (F : Refl) {a : Q.B →₀ ℝ} (ha : InA Q F a) :
    lam Q a = lamFix Q F a := by
  rw [← Mv_eq, Mv, cKb_fixed Q F ha, ← two_smul ℝ, smul_smul]
  norm_num

theorem fix_span (F : Refl) (s t : ℝ) (a r a2 : Q.B →₀ ℝ)
    (h : partJ Q F a2 = s • partJ Q F a + t • partJ Q F r) :
    lamFix Q F a2 = s • lamFix Q F a + t • lamFix Q F r := by
  simp only [lamFix, h, smul_add, smul_comm (epsJ F / 2) s, smul_comm (epsJ F / 2) t]

noncomputable def sheetV (w : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, grp Q w (xv Q.chi a)⟩

def NLabel (F : Refl) (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, InJ Q F i ∧ a = -simpleRoot i

theorem no_neg_simple (i j : Q.B) : simpleRoot i ≠ -simpleRoot j := by
  intro h
  have e := congrArg (fun x : Q.B →₀ ℝ => x j) h
  change (simpleRoot i) j = -((simpleRoot j) j) at e
  rw [F16.Glue.simpleRoot_apply_self] at e
  by_cases hij : i = j
  · subst i
    rw [F16.Glue.simpleRoot_apply_self] at e
    linarith
  · simp [simpleRoot, Ne.symm hij] at e

theorem dact_id (v : CPFVtx Q.B) : F18.dact 1 v = v := by
  cases v
  simp [F18.dact, Finsupp.mapDomain_id]

theorem root_N (F : Refl) (u : Q.G) (v : CPFVtx Q.B) (h : NLabel Q F v.root) :
    (pieceT Q (some F) u 1 v).root = v.root := by
  obtain ⟨i, hi, hv⟩ := h
  unfold pieceT
  rw [Function.comp_apply, Function.comp_apply, dact_id]
  cases F with
  | S =>
    change Sphi Q.chi v.root = _
    unfold Sphi
    exact ite_eq_left ⟨i, hi, hv⟩
  | SR =>
    change Sphi Q.chi (Rphi Q.chi v.root) = _
    have h₁ : ¬ ∃ j, Q.chi.colour j = false ∧ v.root = simpleRoot j := by
      rintro ⟨j, _, hj⟩
      exact no_neg_simple Q j i (hj.symm.trans hv)
    have hr : Rphi Q.chi v.root = simpleRoot i := by
      rw [Rphi, ite_eq_right h₁, ite_eq_left ⟨i, hi, hv⟩, hv, neg_neg]
    have h₂ : ¬ ∃ j, Q.chi.colour j = false ∧ simpleRoot i = -simpleRoot j := by
      rintro ⟨j, _, hj⟩
      exact no_neg_simple Q i j hj
    rw [hr, Sphi, ite_eq_right h₂, ite_eq_left ⟨i, hi, Or.inl rfl⟩, hv]

theorem atom_mem {F : Refl} {u b : Q.G} {L : Finset Q.B} {A : AtomOf (CPFVtx Q.B)}
    (h : {A} ∈ Ublk Q F u 1 L b) : A.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
  classical
  have hp := (Finset.mem_filter.mp h).1
  change {A} ∈ orbitC _ _ at hp
  have hm := Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1 (Finset.mem_singleton_self A)
  obtain ⟨s, hs, eq⟩ := Finset.mem_map.mp hm
  exact (congrArg AtomOf.val eq) ▸ hs

theorem stays {F : Refl} {u b : Q.G} {L : Finset Q.B} {A : AtomOf (CPFVtx Q.B)}
    (h : {A} ∈ Ublk Q F u 1 L b) {v : CPFVtx Q.B} (hv : v ∈ A.val) :
    pieceT Q (some F) u 1 v ∈ A.val := by
  classical
  exact (atoms_spec _ _ _ (atom_mem Q h)).2.2 ▸ Finset.mem_image_of_mem _ hv

/-- An N-labelled vertex in an atom forces the entire atom to be its singleton, excluded at a core block. -/
theorem off_N {F : Refl} {u b z : Q.G} {L : Finset Q.B} {A : AtomOf (CPFVtx Q.B)}
    (hcore : IsCoreBlock Q F u 1 L b z) (h : {A} ∈ Ublk Q F u 1 L b)
    {v : CPFVtx Q.B} (hv : v ∈ A.val) : ¬ NLabel Q F v.root := by
  classical
  intro hn
  let T := pieceT Q (some F) u 1
  let Y := cpf Q.cs Q.chi
  have hm := atom_mem Q h
  have hY := (atoms_spec _ _ _ hm).1
  have hfix : T v = v :=
    cpf_root_injOn _ _ _ hY _ (stays Q h hv) _ hv (root_N Q F u v hn)
  have hsing : ({v} : Finset _) = A.val :=
    (Finset.mem_filter.mp hm).2.2.2 {v}
      ((cpf_isComplex _ _).2 _ hY _ (Finset.singleton_subset_iff.mpr hv))
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
      (by change Finset.image T {v} = {v}; simp [hfix])
  have ha : IsNAtom Q F A := by
    refine ⟨⟨v, hv⟩, ?_⟩
    intro x hx
    rw [← hsing, Finset.mem_singleton] at hx
    exact hx ▸ hn
  have hh : A ∈ Ablk Q F u 1 L b :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{A}, h, Finset.mem_singleton_self _⟩, ha⟩
  simp [hcore.1] at hh

theorem singleton_build (F : Refl) (u b g : Q.G) (L : Finset Q.B)
    (hg : g ∈ parabolic Q.cs ↑L) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs)
    (hT : pieceT Q (some F) u 1 (sheetV Q (g * b) a) = sheetV Q (g * b) a) :
    ∃ C, IsFFixed Q C ∧ HasRoot Q C a ∧ {C} ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {C} := by
  classical
  let v := sheetV Q (g * b) a
  let C : AtomOf (CPFVtx Q.B) := ⟨{v}⟩
  have hY : {v} ∈ cpf Q.cs Q.chi :=
    (singleton_mem_cpf _ _ _).mpr ⟨ha, g * b, rfl⟩
  have hm : {v} ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
    apply Finset.mem_filter.mpr
    refine ⟨hY, Finset.singleton_nonempty _, ?_, ?_⟩
    · simpa only [Finset.image_singleton, Finset.singleton_inj] using hT
    · intro t _ ht hne _
      exact Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr (by
        obtain ⟨x, hx⟩ := hne
        exact (Finset.mem_singleton.mp (ht hx)) ▸ hx))
  have hsheet : InSheet Q (g * b) {C} := by
    intro A hA x hx
    obtain rfl := Finset.mem_singleton.mp hA
    obtain rfl := Finset.mem_singleton.mp hx
    rfl
  refine ⟨C, by simp [IsFFixed, C], ⟨v, Finset.mem_singleton_self _, rfl⟩, ?_, hsheet⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ?_), ?_⟩,
    g, hg, hsheet⟩
  · exact Finset.mem_map.mpr ⟨{v}, hm, rfl⟩
  · simpa [C] using hY

def BAction (F : Refl) : Prop :=
  ∀ (w : Q.G) (a : Q.B →₀ ℝ), a ∈ aPos Q.cs → ¬ NLabel Q F a →
    Fx Q.chi F (sheetV Q w a) = ⟨cKb Q F a, -(grp Q w (xv Q.chi a))⟩

theorem sheet_action {F : Refl} (hB : BAction Q F) (w u : Q.G) {v : CPFVtx Q.B}
    (hp : v.pt = grp Q w (xv Q.chi v.root)) (ha : v.root ∈ aPos Q.cs)
    (hn : ¬ NLabel Q F v.root) :
    pieceT Q (some F) u 1 v = ⟨cKb Q F v.root, -(grp Q u v.pt)⟩ := by
  unfold pieceT
  rw [Function.comp_apply, Function.comp_apply, dact_id]
  have e : act Q.cs u v = sheetV Q (u * w) v.root := by
    cases v
    simp_all [act, sheetV, grp]
  rw [e]
  change Fx Q.chi F _ = _
  rw [hB _ _ ha hn, mul_apply, ← hp]

theorem transport (w z : Q.G) (a : Q.B →₀ ℝ) :
    grp Q (z⁻¹ * w * cw Q) (lam Q a) = grp Q z⁻¹ (grp Q w (xv Q.chi a)) := by
  simp only [mul_apply, lam, cw, col_col]

theorem minus_iff (u z : Q.G) (x : Q.B →₀ ℝ) :
    grp Q z⁻¹ x ∈ EpMinus Q u z ↔ grp Q u x = -x := by
  change grp Q (z⁻¹ * u * z) (grp Q z⁻¹ x) + grp Q z⁻¹ x = 0 ↔ _
  rw [mul_apply, grp_inv_apply, mul_apply, ← map_add]
  have hi : Function.Injective (grp Q z⁻¹) :=
    F16.Glue.geometricRepresentation_apply_injective _ _
  rw [map_eq_zero_iff _ hi, add_eq_zero_iff_eq_neg]

theorem cKb_twice (F : Refl) (a : Q.B →₀ ℝ) : cKb Q F (cKb Q F a) = a := by
  cases F <;> exact col_col Q _ a

/-- On the sheet, applying the piece map twice restores the root and hence the point.
The average of the two points therefore belongs to the negative eigenspace. -/
theorem rootMinus {F : Refl} (hB : BAction Q F) {u b z w : Q.G} {L : Finset Q.B}
    (hcore : IsCoreBlock Q F u 1 L b z) {A : AtomOf (CPFVtx Q.B)}
    (h : {A} ∈ Ublk Q F u 1 L b) (hs : InSheet Q w {A}) {a : Q.B →₀ ℝ}
    (ha : HasRoot Q A a) : grp Q (z⁻¹ * w * cw Q) (lamFix Q F a) ∈ EpMinus Q u z := by
  classical
  obtain ⟨v, hv, rfl⟩ := ha
  let T := pieceT Q (some F) u 1
  have rule (x : CPFVtx Q.B) (hx : x ∈ A.val) :
      T x = ⟨cKb Q F x.root, -grp Q u x.pt⟩ := by
    apply sheet_action Q hB w u (hs A (Finset.mem_singleton_self _) x hx)
    · exact ((singleton_mem_cpf _ _ _).mp ((cpf_isComplex _ _).2 _ (atoms_spec _ _ _ (atom_mem Q h)).1
        _ (Finset.singleton_subset_iff.mpr hx))).1
    · exact off_N Q hcore h hx
  have hv' : T v ∈ A.val := stays Q h hv
  have hv'' : T (T v) ∈ A.val := stays Q h hv'
  have hr : (T v).root = cKb Q F v.root := congrArg CPFVtx.root (rule _ hv)
  have hr' : (T (T v)).root = v.root := by
    rw [show (T (T v)).root = cKb Q F (T v).root from congrArg CPFVtx.root (rule _ hv'), hr, cKb_twice]
  have hp := hs A (Finset.mem_singleton_self _) v hv
  have hp' := hs A (Finset.mem_singleton_self _) (T v) hv'
  rw [hr] at hp'
  have he : (T (T v)).pt = v.pt := by
    rw [hs A (Finset.mem_singleton_self _) _ hv'', hr', hp]
  have huv : grp Q u v.pt = -(T v).pt := neg_eq_iff_eq_neg.mp (congrArg CPFVtx.pt (rule _ hv)).symm
  have huv' : grp Q u (T v).pt = -v.pt := by
    have h := congrArg CPFVtx.pt (rule _ hv')
    change (T (T v)).pt = -(grp Q u (T v).pt) at h
    rw [he] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  rw [← Mv_eq, Mv, map_smul, map_add, transport, transport, ← hp, ← hp', ← map_add, ← map_smul, minus_iff]
  simp only [map_smul, map_add, huv, huv', ← neg_add, ← smul_neg, add_comm (T v).pt v.pt]

theorem from_action {F : Refl} (hB : BAction Q F) (u : Q.G) (L : Finset Q.B)
    (b z g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) (hcore : IsCoreBlock Q F u 1 L b z)
    {f c : AtomOf (CPFVtx Q.B)} (hf : {f} ∈ Ublk Q F u 1 L b) (hfs : InSheet Q (g * b) {f})
    (hc : {c} ∈ Ublk Q F u 1 L b) (hcs : InSheet Q (g * b) {c}) {a r a2 : Q.B →₀ ℝ}
    (hfa : HasRoot Q f a) (hcr : HasRoot Q c r) (ha : InA Q F a2)
    {s t : ℝ} (hh : partJ Q F a2 = s • partJ Q F a + t • partJ Q F r) :
    ∃ C, IsFFixed Q C ∧ HasRoot Q C a2 ∧ {C} ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {C} := by
  have h1 := rootMinus Q hB hcore hf hfs hfa
  have h2 := rootMinus Q hB hcore hc hcs hcr
  have he : grp Q (z⁻¹ * (g*b) * cw Q) (lam Q a2) ∈ EpMinus Q u z := by
    rw [lam_tie Q F ha, fix_span Q F s t a r a2 hh, map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  rw [transport, minus_iff] at he
  have ha' : a2 ∈ aPos Q.cs := (mem_aPos _ _).mpr (.inl ha.1)
  have hn : ¬ NLabel Q F a2 := by
    rintro ⟨i, _, e⟩
    have h := ha.1.2 i
    rw [e, Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h
    linarith
  apply singleton_build Q F u b g L hg a2 ha'
  rw [sheet_action Q hB (g * b) u rfl ha' hn]
  simp only [sheetV, cKb_fixed Q F ha]
  rw [he, neg_neg]

theorem choose_on (w : Q.G) (a : Q.B →₀ ℝ) :
    grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a))) (xv Q.chi a) = grp Q w (xv Q.chi a) :=
  Classical.epsilon_spec (p := fun u : Q.G => grp Q u (xv Q.chi a) = grp Q w (xv Q.chi a)) ⟨w, rfl⟩

theorem s_lam_group (a : Q.B →₀ ℝ) (hn : ¬ NLabel Q .S a) :
    F16.lam Q.chi a = cw Q := by
  have h : a ∉ lev Q.chi 0 := by
    simpa [lev, NLabel, InJ] using hn
  simp [F16.lam, lvlFactor, h, cw]

theorem s_root {a : Q.B →₀ ℝ} (hn : ¬ NLabel Q .S a) : Sphi Q.chi a = cKb Q .S a := by
  change ¬∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i at hn
  unfold Sphi
  rw [ite_eq_right hn]
  split
  · rename_i h
    obtain ⟨i, hi, h | h⟩ := h
    · subst a
      exact (F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi true hi).symm
    · subst a
      change - -simpleRoot i = col Q true (-simpleRoot i)
      rw [map_neg]
      exact congrArg Neg.neg (F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi true hi).symm
  · rfl

theorem actionS : BAction Q .S := by
  intro w a ha hn
  change (CPFVtx.mk (Sphi Q.chi a) (grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a)) * F16.lam Q.chi a)
    (xv Q.chi (Sphi Q.chi a)))) = _
  rw [s_root Q hn, s_lam_group Q a hn, mul_apply]
  have hl := lam_cKb Q .S a
  change grp Q (cw Q) (xv Q.chi (cKb Q .S a)) = -(col Q false (col Q false (xv Q.chi a))) at hl
  rw [col_col] at hl
  rw [hl, map_neg, choose_on]

theorem prod_at {G : Type*} [Group G] (t : G) (j : ℕ) (l : List ℕ) (hn : l.Nodup) :
    (l.map (fun i => if i = j then t else 1)).prod = if j ∈ l then t else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := List.nodup_cons.mp hn
    by_cases hi : i = j
    · subst i
      simp [ih h.2, h.1]
    · simp [hi, Ne.symm hi, ih h.2]

theorem kappa_at {a : Q.B →₀ ℝ} {j : ℕ} (hj : j < Q.chi.order) (ha : a ∈ lev Q.chi j)
    (hu : ∀ i < Q.chi.order, a ∈ lev Q.chi i → i = j) : kappa Q.chi a = rootRefl Q.cs a := by
  classical
  unfold kappa
  have e : (List.range Q.chi.order).map (lvlFactor Q.chi a) =
      (List.range Q.chi.order).map (fun i => if i = j then rootRefl Q.cs a else 1) := by
    apply List.map_congr_left
    intro i hi
    unfold lvlFactor
    by_cases e : i = j
    · simp [e, ha]
    · have hnot : a ∉ lev Q.chi i := fun hh => e (hu i (List.mem_range.mp hi) hh)
      simp [e, hnot]
  rw [e, prod_at _ _ _ List.nodup_range, ite_eq_left (List.mem_range.mpr hj)]

/-- The two points joined by the root displacement have equal norm. The root reflection exchanges them. -/
theorem refl_cox {a : Q.B →₀ ℝ} (ha : a ∈ roots Q.cs) :
    grp Q (rootRefl Q.cs a) (grp Q (Q.chi.prod true * cw Q) (xv Q.chi a)) = xv Q.chi a := by
  let x := xv Q.chi a
  let c := Q.chi.prod true * cw Q
  let y := grp Q c x
  have hxy : x - y = a := xv_eqn Q a
  obtain ⟨v, i, hv⟩ := ha
  have ht : IsRootReflection Q.cs a (rootRefl Q.cs a) :=
    Classical.epsilon_spec (p := IsRootReflection Q.cs a) ⟨_, v, i, hv, rfl⟩
  obtain ⟨w, j, hw, htw⟩ := ht
  have hunit : bf Q a a = 1 := hw ▸ F16.Glue.geometricForm_root_self Q.cs w j
  have hnorm : bf Q y y = bf Q x x := F16.Glue.geometricForm_geometricRepresentation Q.cs c x x
  have hsym : bf Q x y = bf Q y x := F16.Glue.geometricForm_comm _ _
  have hscale : 2 * bf Q a y = -1 := by
    rw [← hxy] at hunit ⊢
    unfold bf at *
    simp only [map_sub, LinearMap.sub_apply] at hunit ⊢
    linarith
  change grp Q (rootRefl Q.cs a) y = x
  rw [htw]
  change F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple j * w⁻¹) y = x
  rw [F16.Glue.geometricRepresentation_conj_apply, hw]
  change y - (2 * bf Q a y) • a = x
  rw [hscale, neg_one_smul, ← hxy]
  abel

theorem xv_cox (a : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true * cw Q) a) =
      grp Q (Q.chi.prod true * cw Q) (xv Q.chi a) := by
  apply (F16.one_sub_cox_bijective Q.cs Q.chi).1.1
  change xv Q.chi _ - grp Q _ (xv Q.chi _) = grp Q _ (xv Q.chi _) - grp Q _ (grp Q _ (xv Q.chi _))
  unfold cw
  rw [xv_eqn, ← map_sub, xv_eqn]

theorem aPos_root {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : a ∈ roots Q.cs := by
  rcases (mem_aPos _ _).mp ha with hp | ⟨i, rfl⟩
  · exact hp.1
  · exact (F16.Glue.neg_mem_roots_iff _ _).mpr (F16.Glue.simpleRoot_mem_roots _ _)

def whiteSimple (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i

theorem s_on_N (w : Q.G) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (hn : NLabel Q .S a) :
    Sx Q.chi (sheetV Q w a) = sheetV Q w a := by
  have hlev : a ∈ lev Q.chi 0 := by simpa [lev, NLabel, InJ] using hn
  have hroot : Sphi Q.chi a = a := ite_eq_left hn
  have hlam : F16.lam Q.chi a = rootRefl Q.cs a * cw Q := by simp [F16.lam, lvlFactor, cw, hlev]
  have eqw : col Q false (xv Q.chi a) = grp Q (Q.chi.prod true * cw Q) (xv Q.chi a) := by
    have e := xv_eqn Q a
    rw [mul_apply] at e
    obtain ⟨i, hi, hi'⟩ := hn
    change Q.chi.colour i = false at hi
    ext j
    by_cases h : Q.chi.colour j = true
    · have hij : i ≠ j := by rintro rfl; simp_all
      have ej := congrArg (fun v : Q.B →₀ ℝ => v j) e
      change (xv Q.chi a) j - (col Q true (col Q false (xv Q.chi a))) j = a j at ej
      rw [outside Q false j (by simp [h]) (xv Q.chi a), mul_apply]
      have hz : a j = 0 := by rw [hi']; simp [simpleRoot, Ne.symm hij]
      exact sub_eq_zero.mp (ej.trans hz)
    · rw [mul_apply]
      exact (outside Q true j h _).symm
  change CPFVtx.mk (Sphi Q.chi a) (grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a)) * F16.lam Q.chi a)
    (xv Q.chi (Sphi Q.chi a))) = _
  rw [hroot, hlam, mul_apply, mul_apply]
  change CPFVtx.mk a (grp Q _ (grp Q _ (col Q false (xv Q.chi a)))) = _
  rw [eqw, refl_cox Q (aPos_root Q ha), choose_on]
  rfl

open Classical in
theorem actionSR_of_kappa
    (hκ : ∀ a ∈ aPos Q.cs, ¬ NLabel Q .SR a →
      kappa Q.chi a = if _ : whiteSimple Q a then 1 else rootRefl Q.cs a) : BAction Q .SR := by
  classical
  intro w a ha hn
  let v := sheetV Q w a
  let p := chooseU Q.chi a v.pt * kappa Q.chi a
  have rx : Rx Q.chi v = sheetV Q p (Rphi Q.chi a) := rfl
  have ha' := F47.Shared.rphi_mem_aPos Q.cs Q.chi ha
  have sr := F47.Shared.sr_of_not_negBlack Q.cs Q.chi ha hn
  change Sx Q.chi (Rx Q.chi v) = _
  rw [rx]
  by_cases h : whiteSimple Q a
  · have hk : kappa Q.chi a = 1 := by simpa [h] using hκ a ha hn
    obtain ⟨i, hi, hia⟩ := h
    have hr : Rphi Q.chi a = -a := ite_eq_left ⟨i, hi, hia⟩
    have hn' : NLabel Q .S (Rphi Q.chi a) := ⟨i, hi, by rw [hr, hia]⟩
    rw [s_on_N Q p _ ha' hn']
    have e : Rphi Q.chi a = cKb Q .SR a := by
      rw [← show Sphi Q.chi (Rphi Q.chi a) = Rphi Q.chi a from ite_eq_left hn']
      exact sr
    change CPFVtx.mk (Rphi Q.chi a) (grp Q p (xv Q.chi (Rphi Q.chi a))) = _
    congr 1
    simp [p, hk, hr, F48.XApi.xv_neg, v, sheetV, choose_on]
  · have hk : kappa Q.chi a = rootRefl Q.cs a := by simpa [h] using hκ a ha hn
    have hr : Rphi Q.chi a = grp Q (Q.chi.prod true * cw Q) a := by
      change ¬∃ i, Q.chi.colour i = false ∧ a = simpleRoot i at h
      change ¬∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i at hn
      simp [Rphi, h, hn, grp, cw]
    have hn' : ¬ NLabel Q .S (Rphi Q.chi a) := by
      intro hneg
      have e : Sphi Q.chi (Rphi Q.chi a) = Rphi Q.chi a := ite_eq_left hneg
      obtain ⟨i, hi, hei⟩ := hneg
      have he : col Q false a = -simpleRoot i := sr.symm.trans (e.trans hei)
      apply h
      refine ⟨i, hi, ?_⟩
      have hh := congrArg (col Q false) he
      rw [col_col, map_neg] at hh
      have hs : col Q false (simpleRoot i) = -simpleRoot i :=
        F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi false hi
      simpa [hs] using hh
    have hs := actionS Q p _ ha' hn'
    change Sx Q.chi _ = _ at hs
    rw [hs]
    have er : cKb Q .S (Rphi Q.chi a) = cKb Q .SR a := (s_root Q hn').symm.trans sr
    rw [er, hr, xv_cox, show p = chooseU Q.chi a v.pt * rootRefl Q.cs a by simp [p, hk], mul_apply,
      refl_cox Q (aPos_root Q ha)]
    change CPFVtx.mk _ (-grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a))) (xv Q.chi a)) = _
    rw [choose_on]

def side (t : Q.B) (k : ℕ) : Bool :=
  if k % 2 = 0 then Q.chi.colour t else !(Q.chi.colour t)

theorem level_iff (a : Q.B →₀ ℝ) (k : ℕ) : a ∈ lev Q.chi k ↔
    ∃ t, side Q t k = false ∧ F20.qWalk (F44.Bridge.to20 Q.chi) t k = a :=
  F44.OptApi.l1_mem_lev_iff Q.cs Q.chi k a

theorem mirrorSide (t : Q.B) {k j : ℕ} (hk : k + j = Q.chi.order + 1) :
    side Q (opp Q.cs Set.univ t) j = !(side Q t k) := by
  unfold side
  rw [F44.OptApi.l1_colour_opp Q.cs Q.irr Q.chi t]
  split_ifs <;> cases Q.chi.colour t <;> simp_all <;> omega

theorem mirrorWalk (t : Q.B) {k j : ℕ} (hk : k + j = Q.chi.order + 1) :
    F20.qWalk (F44.Bridge.to20 Q.chi) t k =
      F20.qWalk (F44.Bridge.to20 Q.chi) (opp Q.cs Set.univ t) j :=
  (F44.OptApi.l1_walk_eq_iff Q.cs Q.irr Q.chi _ _ _ _ (by omega) (by omega)).mpr (.inr ⟨rfl, hk⟩)

open Classical in
/-- Paired root-walk entries have opposite colours. Exactly one is in the level table,
and its index lies in the multiplier product except at a terminal label. -/
theorem levels_kappa (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (hn : ¬ NLabel Q .SR a) :
    kappa Q.chi a = if _ : whiteSimple Q a then 1 else rootRefl Q.cs a := by
  classical
  have uniqueLevel {k j : ℕ} (hk : k ≤ Q.chi.order + 1) (hj : j ≤ Q.chi.order + 1)
      (h1 : a ∈ lev Q.chi k) (h2 : a ∈ lev Q.chi j) : k = j := by
    obtain ⟨t, ht, he⟩ := (level_iff Q a k).mp h1
    obtain ⟨t', ht', he'⟩ := (level_iff Q a j).mp h2
    rcases (F44.OptApi.l1_walk_eq_iff Q.cs Q.irr Q.chi t t' k j hk hj).mp (he.trans he'.symm) with
      ⟨_, h⟩ | ⟨rfl, h⟩
    · exact h
    · simp [mirrorSide Q t h, ht] at ht'
  by_cases hw : whiteSimple Q a
  · rw [dite_eq_left hw]
    obtain ⟨t, ht, he⟩ := hw
    have hsum : 1 + Q.chi.order = Q.chi.order + 1 := by omega
    have hlevel : a ∈ lev Q.chi Q.chi.order := by
      apply (level_iff Q a _).mpr
      refine ⟨opp Q.cs Set.univ t, ?_, ?_⟩
      · rw [mirrorSide Q t hsum]
        simp [side, ht]
      · rw [← mirrorWalk Q t hsum, F44.OptApi.l1_walk_one, he]
    unfold kappa
    have e : ∀ i ∈ List.range Q.chi.order, lvlFactor Q.chi a i = 1 := by
      intro i hi
      have hil := List.mem_range.mp hi
      have hnlev : a ∉ lev Q.chi i := fun hh => (Nat.ne_of_lt hil)
        (uniqueLevel (by omega) (by omega) hh hlevel)
      simp [lvlFactor, hnlev]
    apply List.prod_eq_one
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact e i hi
  · rw [dite_eq_right hw]
    obtain ⟨t, j, hj1, hj2, he⟩ := F44.OptApi.l1_walk_cover Q.cs Q.irr Q.chi a ha
    let k := j - 1
    have hk : k ≤ Q.chi.order + 1 := by dsimp [k]; omega
    have ht : ∃ n ≤ Q.chi.order + 1, a ∈ lev Q.chi n := by
      cases hs : side Q t k with
      | false => exact ⟨k, hk, (level_iff Q a k).mpr ⟨t, hs, he⟩⟩
      | true =>
        let n := Q.chi.order + 1 - k
        have hsum : k + n = Q.chi.order + 1 := by dsimp [n]; omega
        refine ⟨n, by dsimp [n]; omega, (level_iff Q a n).mpr ⟨opp Q.cs Set.univ t, ?_, ?_⟩⟩
        · simp [mirrorSide Q t hsum, hs]
        · exact (mirrorWalk Q t hsum).symm.trans he
    obtain ⟨n, hnB, hmem⟩ := ht
    have hnlo : n < Q.chi.order := by
      by_contra! h
      obtain ⟨i, hi, e⟩ := (level_iff Q a n).mp hmem
      rcases (by omega : n = Q.chi.order ∨ n = Q.chi.order + 1) with heq | heq
      · subst n
        have hsum : Q.chi.order + 1 = Q.chi.order + 1 := rfl
        have hp := (mirrorWalk Q i hsum).symm.trans e
        rw [F44.OptApi.l1_walk_one] at hp
        have hc' := (mirrorSide Q i hsum).trans (congrArg Bool.not hi)
        apply hw
        exact ⟨_, by simpa [side] using hc', hp.symm⟩
      · subst n
        have hsum : Q.chi.order + 1 + 0 = Q.chi.order + 1 := by omega
        have hp := (mirrorWalk Q i hsum).symm.trans e
        rw [F44.OptApi.l1_walk_zero] at hp
        have hc' := (mirrorSide Q i hsum).trans (congrArg Bool.not hi)
        apply hn
        exact ⟨_, by simpa [side, InJ] using hc', hp.symm⟩
    exact kappa_at Q hnlo hmem (fun i hi hh => uniqueLevel (by omega) hnB hh hmem)
end U09b3Aux

theorem unitProof_SpanVertex : SpanVertex := by
  intro Q _ F u L tb b z hs _ g hg f c hf hfs _ hc hcs _ a r a2 hfa hcr ha hspan
  obtain ⟨s, t, hst⟩ := hspan
  have hB : U09b3Aux.BAction Q F := by
    cases F with
    | S => exact U09b3Aux.actionS Q
    | SR => exact U09b3Aux.actionSR_of_kappa Q (U09b3Aux.levels_kappa Q)
  exact U09b3Aux.from_action Q hB u L b z g hg hs.2.2.2.2.2.1 hf hfs hc hcs hfa hcr ha hst

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

-- lemmas and return the split if stuck).

--     or a positive root with B(a, alpha_k) = 0.

--     both nonnegative: equal.  So {a1, a2} = {-alpha_j, rho}, rho positive, rho_j != 0.

--

namespace U09r2Aux

open F16.Glue

variable {Q : CoxFactor}

/-- A walk to a distinct node has a first edge. -/
theorem neighbour {B : Type*} {G : SimpleGraph B} {x y : B}
    (h : G.Reachable x y) (hne : x ≠ y) : ∃ z, G.Adj x z := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact (hne rfl).elim
  | cons ha _ => exact ⟨_, ha⟩

theorem nodes (h2 : Fintype.card Q.B = 2) :
    ∃ b w : Q.B, b ≠ w ∧ Q.chi.colour b = true ∧ Q.chi.colour w = false ∧
      ∀ i, i = b ∨ i = w := by
  classical
  obtain ⟨x, y, hxy, hU⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset Q.B).card = 2 from h2)
  have cover (i : Q.B) : i = x ∨ i = y := by
    have hi := Finset.mem_univ i
    rw [hU] at hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  obtain ⟨z, hz⟩ := neighbour (Q.irr.2.preconnected x y) hxy
  have hz' : z = y := (cover z).resolve_left hz.ne.symm
  subst z
  have hc := colour_ne_of_adj Q.chi hz
  cases hx : Q.chi.colour x <;> cases hy : Q.chi.colour y
  · exact (hc (hx.trans hy.symm)).elim
  · exact ⟨y, x, hxy.symm, hy, hx, fun i => (cover i).symm⟩
  · exact ⟨x, y, hxy, hx, hy, cover⟩
  · exact (hc (hx.trans hy.symm)).elim

theorem colour_prod {i : Q.B} {c : Bool}
    (hc : ∀ l, Q.chi.colour l = c ↔ l = i) : Q.chi.prod c = Q.cs.simple i := by
  classical
  have he : Finset.univ.filter (fun l => Q.chi.colour l = c) = {i} := by
    ext l
    simpa using hc l
  unfold Bicolouring.prod
  simp [he]

theorem simple_action_neg {i : Q.B} {a : Q.B →₀ ℝ}
    (ha : a = simpleRoot i ∨ a = -simpleRoot i) :
    grp Q (Q.cs.simple i) a = -a := by
  rcases ha with rfl | rfl
  · exact geometricRepresentation_simple_simpleRoot Q.cs i
  · rw [map_neg, neg_neg, show grp Q (Q.cs.simple i) (simpleRoot i) = -simpleRoot i from
      geometricRepresentation_simple_simpleRoot Q.cs i, neg_neg]

theorem S_action {b w : Q.B}
    (hb : ∀ l, Q.chi.colour l = true ↔ l = b) (hw : ∀ l, Q.chi.colour l = false ↔ l = w)
    (a : Q.B →₀ ℝ) :
    Sphi Q.chi a = if a = -simpleRoot w then a else grp Q (Q.cs.simple b) a := by
  classical
  unfold Sphi
  have wh : (∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) ↔ a = -simpleRoot w := by
    constructor
    · rintro ⟨i, hi, h⟩
      simpa [(hw i).mp hi] using h
    · exact fun h => ⟨w, (hw w).mpr rfl, h⟩
  by_cases hw' : a = -simpleRoot w
  · rw [ite_eq_left (wh.mpr hw'), ite_eq_left hw']
  · rw [ite_eq_right (fun h => hw' (wh.mp h)), ite_eq_right hw']
    split
    · rename_i h
      obtain ⟨i, hi, ha⟩ := h
      rw [((hb i).mp hi)] at ha
      exact (simple_action_neg ha).symm
    · rw [colour_prod hb]
      rfl

theorem fixed_simple {i : Q.B} {a : Q.B →₀ ℝ}
    (h : grp Q (Q.cs.simple i) a = a) : bf Q (simpleRoot i) a = 0 := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) a = a at h
  rw [geometricRepresentation_simple_apply] at h
  have hv := congrArg (fun x : Q.B →₀ ℝ => x i) h
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, simpleRoot_apply_self, mul_one] at hv
  unfold bf
  linarith

theorem two_expansion {j k : Q.B} (hne : j ≠ k) (hall : ∀ i, i = j ∨ i = k)
    (x : Q.B →₀ ℝ) :
    x = x j • simpleRoot j + x k • simpleRoot k := by
  classical
  ext i
  rcases hall i with rfl | rfl <;> simp [simpleRoot, hne, hne.symm]

theorem perp_line {j k : Q.B} (hne : j ≠ k) (hall : ∀ i, i = j ∨ i = k)
    {x : Q.B →₀ ℝ} (h : bf Q (simpleRoot k) x = 0) :
    x = x j • (simpleRoot j - bf Q (simpleRoot k) (simpleRoot j) • simpleRoot k) := by
  have hx := two_expansion hne hall x
  have hh := congrArg (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k)) hx
  change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) x = 0 at h
  rw [h, map_add, map_smul, map_smul, geometricForm_simpleRoot_self] at hh
  simp only [smul_eq_mul, mul_one] at hh
  calc
    x = x j • simpleRoot j + x k • simpleRoot k := hx
    _ = _ := by
      rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      unfold bf
      linarith

theorem norm_one {a : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs) : bf Q a a = 1 := by
  obtain ⟨w, i, he⟩ := ha.1
  rw [← he]
  exact geometricForm_root_self Q.cs w i

theorem perp_coord_ne {j k : Q.B} (hne : j ≠ k) (hall : ∀ i, i = j ∨ i = k)
    {a : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs) (hp : bf Q (simpleRoot k) a = 0) :
    a j ≠ 0 := by
  intro hz
  have he := perp_line hne hall hp
  rw [hz, zero_smul] at he
  exact root_ne_zero Q.cs ha.1 he

theorem perp_unique {j k : Q.B} (hne : j ≠ k) (hall : ∀ i, i = j ∨ i = k)
    {a b : Q.B →₀ ℝ} (ha : a ∈ positiveRoots Q.cs) (hb : b ∈ positiveRoots Q.cs)
    (hap : bf Q (simpleRoot k) a = 0) (hbp : bf Q (simpleRoot k) b = 0) : a = b := by
  let d := simpleRoot j - bf Q (simpleRoot k) (simpleRoot j) • simpleRoot k
  have ea : a = a j • d := perp_line hne hall hap
  have eb : b = b j • d := perp_line hne hall hbp
  have norm (r : ℝ) : bf Q (r • d) (r • d) = r ^ 2 * bf Q d d := by
    simp [bf, smul_eq_mul, pow_two, mul_assoc]
  have na := norm_one ha
  have nb := norm_one hb
  rw [ea, norm] at na
  rw [eb, norm] at nb
  have hd : bf Q d d ≠ 0 := by intro hz; simp [hz] at na
  have hh := mul_right_cancel₀ hd (na.trans nb.symm)
  have hab : a j = b j := by nlinarith [ha.2 j, hb.2 j, sq_nonneg (a j - b j)]
  exact ea.trans ((congrArg (fun r : ℝ => r • d) hab).trans eb.symm)

noncomputable def rootMap (Q : CoxFactor) : F16.Refl → (Q.B →₀ ℝ) → (Q.B →₀ ℝ)
  | .S, a => Sphi Q.chi a
  | .SR, a => Sphi Q.chi (Rphi Q.chi a)

theorem rootMap_of_fixed {F : F16.Refl} {u : Q.G} {v : CPFVtx Q.B}
    (hv : pieceT Q (some F) u 1 v = v) : rootMap Q F v.root = v.root := by
  have hd : dact (1 : Equiv.Perm Q.B) v = v := by
    cases v with
    | mk a y =>
      change CPFVtx.mk (Finsupp.mapDomain id a) (Finsupp.mapDomain id y) = _
      simp [Finsupp.mapDomain_id]
  change Fx Q.chi F (act Q.cs u (dact 1 v)) = v at hv
  rw [hd] at hv
  cases F <;> exact congrArg CPFVtx.root hv

theorem sr_fixed {b w : Q.B} (hne : b ≠ w)
    (hb : ∀ l, Q.chi.colour l = true ↔ l = b) (hw : ∀ l, Q.chi.colour l = false ↔ l = w)
    {a : Q.B →₀ ℝ} (hfix : rootMap Q .SR a = a) :
    a = -simpleRoot b ∨ grp Q (Q.cs.simple w) a = a := by
  classical
  by_cases hn : a = -simpleRoot b
  · exact Or.inl hn
  right
  change Sphi Q.chi (Rphi Q.chi a) = a at hfix
  rw [S_action hb hw] at hfix
  have hwhite : (∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) ↔ a = simpleRoot w := by
    constructor
    · rintro ⟨i, hi, he⟩
      simpa [(hw i).mp hi] using he
    · exact fun he => ⟨w, (hw w).mpr rfl, he⟩
  have hblack : ¬ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i := by
    rintro ⟨i, hi, he⟩
    exact hn (by simpa [(hb i).mp hi] using he)
  by_cases hwpos : a = simpleRoot w
  · have hr : Rphi Q.chi a = -simpleRoot w := by
      rw [Rphi, ite_eq_left (hwhite.mpr hwpos), hwpos]
    rw [hr, ite_eq_left rfl] at hfix
    exact (simple_action_neg (Or.inl hwpos)).trans ((congrArg Neg.neg hwpos).trans hfix)
  have hR : Rphi Q.chi a = grp Q (Q.cs.simple b) (grp Q (Q.cs.simple w) a) := by
    rw [Rphi, ite_eq_right (fun he => hwpos (hwhite.mp he)), ite_eq_right hblack, colour_prod hb, colour_prod hw,
      geometricRepresentation_mul_apply]
    rfl
  split at hfix
  · rename_i he
    have ha : a = -simpleRoot w := hfix.symm.trans he
    have hr := hR.symm.trans he
    rw [ha, map_neg, show grp Q (Q.cs.simple w) (simpleRoot w) = -simpleRoot w from
      geometricRepresentation_simple_simpleRoot Q.cs w, neg_neg] at hr
    change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple b) (simpleRoot w) = _ at hr
    rw [geometricRepresentation_simple_apply] at hr
    have bad := congrArg (fun x : Q.B →₀ ℝ => x w) hr
    norm_num [simpleRoot, hne, hne.symm] at bad
  · rw [hR] at hfix
    have cancel (y : Q.B →₀ ℝ) : grp Q (Q.cs.simple b) (grp Q (Q.cs.simple b) y) = y := by
      unfold grp
      rw [← geometricRepresentation_mul_apply, Q.cs.simple_mul_simple_self, geometricRepresentation_one_apply]
    rwa [cancel] at hfix

theorem classify (h2 : Fintype.card Q.B = 2) (F : F16.Refl) :
    ∃ j k : Q.B, j ≠ k ∧ (∀ i, i = j ∨ i = k) ∧
      ∀ a ∈ aPos Q.cs, rootMap Q F a = a →
        a = -simpleRoot j ∨ (a ∈ positiveRoots Q.cs ∧ bf Q (simpleRoot k) a = 0) := by
  obtain ⟨b, w, hbw, hb, hw, hall⟩ := nodes h2
  have cb (l : Q.B) : Q.chi.colour l = true ↔ l = b := by
    rcases hall l with rfl | rfl <;> simp [hb, hw, hbw.symm]
  have cw' (l : Q.B) : Q.chi.colour l = false ↔ l = w := by
    rcases hall l with rfl | rfl <;> simp [hb, hw, hbw]
  have finish (j k : Q.B) (cover : ∀ i, i = j ∨ i = k) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs)
      (h : a = -simpleRoot j ∨ grp Q (Q.cs.simple k) a = a) :
      a = -simpleRoot j ∨ (a ∈ positiveRoots Q.cs ∧ bf Q (simpleRoot k) a = 0) := by
    rcases h with he | he
    · exact Or.inl he
    have hp := fixed_simple he
    rcases (mem_aPos Q.cs a).mp ha with pos | ⟨i, rfl⟩
    · exact Or.inr ⟨pos, hp⟩
    rcases cover i with rfl | rfl
    · exact Or.inl rfl
    · simp [bf, geometricForm_simpleRoot_self] at hp
  cases F with
  | S =>
    refine ⟨w, b, hbw.symm, fun i => (hall i).symm, fun a ha hfix => finish w b (fun i => (hall i).symm) a ha ?_⟩
    change Sphi Q.chi a = a at hfix
    rw [S_action cb cw'] at hfix
    split at hfix
    · exact Or.inl (by assumption)
    · exact Or.inr hfix
  | SR =>
    exact ⟨b, w, hbw, hall, fun a ha hfix => finish b w hall a ha (sr_fixed hbw cb cw' hfix)⟩

theorem compatible_fixed_equal (h2 : Fintype.card Q.B = 2) (F : F16.Refl)
    {a b : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs)
    (hfa : rootMap Q F a = a) (hfb : rootMap Q F b = b)
    (hab : Compat Q.chi a b) (hba : Compat Q.chi b a) : a = b := by
  obtain ⟨j, k, hne, hall, classif⟩ := classify h2 F
  have mixed {v : Q.B →₀ ℝ} (hv : v ∈ positiveRoots Q.cs)
      (hp : bf Q (simpleRoot k) v = 0) (hc : Compat Q.chi (-simpleRoot j) v) : False := by
    let χ : F32.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
    have hz := ((F32.ifr22_fzDC Q.cs Q.irr χ).2.1 j v hv).mp hc
    exact perp_coord_ne hne hall hv hp hz
  rcases classif a ha hfa with rfl | ⟨hpa, hka⟩ <;>
    rcases classif b hb hfb with rfl | ⟨hpb, hkb⟩
  · rfl
  · exact (mixed hpb hkb hab).elim
  · exact (mixed hpa hka hba).elim
  · exact perp_unique hne hall hpa hpb hka hkb

theorem atom_mem {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V}
    {A : Finset (AtomOf V)} (hA : A ∈ orbitC Y T) {s : AtomOf V} (hs : s ∈ A) :
    s.val ∈ atoms Y T := by
  have hs' := (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs'
  exact ht

/-- Each of two distinct minimal invariant faces is proper in their common union. -/
theorem singleton_of_two_atoms {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V}
    {s t U : Finset V} (hs : s ∈ atoms Y T) (ht : t ∈ atoms Y T) (hne : s ≠ t)
    (hsU : s ⊆ U) (htU : t ⊆ U) (hU : U.card ≤ 2) : ∃ v, s = {v} ∧ T v = v := by
  obtain ⟨_, hsn, hsi, hmin⟩ := Finset.mem_filter.mp hs
  obtain ⟨htY, htn, hti⟩ := atoms_spec Y T t ht
  have hproper : s ≠ U := by
    rintro rfl
    exact hne (hmin t htY htU htn hti).symm
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsU, hproper⟩)
  have hpos := Finset.card_pos.mpr hsn
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  refine ⟨v, hv, ?_⟩
  rw [hv] at hsi
  simpa using hsi

theorem face_bound (h2 : Fintype.card Q.B = 2) (F : F16.Refl) (u : Q.G)
    {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ piece Q (some F) u 1) : A.card ≤ 1 := by
  classical
  let U := A.biUnion AtomOf.val
  have hU : U ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hA).2
  obtain ⟨f, hf, g, hsheet⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi U).mp hU
  let vertex (a : Q.B →₀ ℝ) : CPFVtx Q.B := ⟨a, grp Q g (xv Q.chi a)⟩
  have himg : U = f.image vertex := by
    ext v
    exact (hsheet v).trans Finset.mem_image.symm
  have hcard : U.card ≤ 2 := calc
    U.card = (f.image vertex).card := congrArg Finset.card himg
    _ ≤ f.card := Finset.card_image_le
    _ ≤ Fintype.card Q.B := (F60.gamma_pure Q.cs Q.chi f hf).1
    _ = 2 := h2
  have subU (s : AtomOf (CPFVtx Q.B)) (hs : s ∈ A) : s.val ⊆ U :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨s, hs, hx⟩
  have root_mem (v : CPFVtx Q.B) (hv : v ∈ U) : v.root ∈ f := by
    obtain ⟨a, ha, rfl⟩ := (hsheet v).mp hv
    exact ha
  apply Finset.card_le_one.mpr
  intro s hs t ht
  by_contra hst
  have hval : s.val ≠ t.val := by
    intro he
    apply hst
    cases s
    cases t
    congr
  have hsa := atom_mem (Y := cpf Q.cs Q.chi) (T := pieceT Q (some F) u 1) hA hs
  have hta := atom_mem (Y := cpf Q.cs Q.chi) (T := pieceT Q (some F) u 1) hA ht
  obtain ⟨v, hvs, hvfix⟩ := singleton_of_two_atoms hsa hta hval (subU s hs) (subU t ht) hcard
  obtain ⟨w, hwt, hwfix⟩ := singleton_of_two_atoms hta hsa hval.symm (subU t ht) (subU s hs) hcard
  have hvU := subU s hs (hvs ▸ Finset.mem_singleton_self v)
  have hwU := subU t ht (hwt ▸ Finset.mem_singleton_self w)
  have hne : v ≠ w := by
    rintro rfl
    exact hval (hvs.trans hwt.symm)
  have hinj := cpf_root_injOn Q.cs Q.chi U hU v hvU w hwU
  have hroots : v.root ≠ w.root := fun e => hne (hinj e)
  have hg := (F16.CpfApi.mem_gammaC_iff Q.chi f).mp hf
  have hvr := root_mem v hvU
  have hwr := root_mem w hwU
  exact hroots (compatible_fixed_equal h2 F (hg.1 hvr) (hg.1 hwr)
    (rootMap_of_fixed hvfix) (rootMap_of_fixed hwfix)
    (hg.2 _ hvr _ hwr hroots) (hg.2 _ hwr _ hvr hroots.symm))

end U09r2Aux

theorem unitProof_Rank2Vac : Rank2Vac := by
  intro Q h2 F u
  have h : (piece Q (some F) u 1).sup Finset.card ≤ 1 :=
    Finset.sup_le (fun _ hA => U09r2Aux.face_bound h2 F u hA)
  unfold dim
  omega

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09iiAAux

theorem inSheet_sub {Q : CoxFactor} {g : Q.G} {σ τ : Finset (AtomOf (CPFVtx Q.B))} (h : InSheet Q g σ)
    (hs : τ ⊆ σ) : InSheet Q g τ :=
  fun A hA => h A (hs hA)

open Classical in
theorem ublk_sub {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B} {L : Finset Q.B} {b : Q.G}
    {σ τ : Finset (AtomOf (CPFVtx Q.B))} (h : σ ∈ Ublk Q F u δ L b) (hs : τ ⊆ σ) : τ ∈ Ublk Q F u δ L b := by
  unfold Ublk at h ⊢
  rw [Finset.mem_filter] at h ⊢
  obtain ⟨hK, g, hg, hsh⟩ := h
  refine ⟨?_, g, hg, inSheet_sub hsh hs⟩
  have hc : IsComplex (piece Q (some F) u δ) := by
    unfold piece
    exact F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)
  exact hc.2 σ hK τ hs

open Classical in
theorem ffixed_root {Q : CoxFactor} {f : AtomOf (CPFVtx Q.B)} (h : IsFFixed Q f) :
    ∃ a, HasRoot Q f a ∧ ∀ a', HasRoot Q f a' → a' = a := by
  unfold IsFFixed at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  refine ⟨a, ?_, ?_⟩
  · have hm : a ∈ f.val.image CPFVtx.root := by rw [ha]; exact Finset.mem_singleton_self a
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 hm
    exact ⟨x, hx, hxa⟩
  · rintro a' ⟨x, hx, rfl⟩
    have hm : x.root ∈ f.val.image CPFVtx.root := Finset.mem_image_of_mem _ hx
    rw [ha] at hm
    exact Finset.mem_singleton.1 hm

end U09iiAAux

open Classical in
theorem unitProof_Line1iiAt_rel : Line1iiAt_rel := by
  intro Q hT hE hQ hSV hC F u L tb b z hS h1 g hg A B hAB hAB2 hsh f hf hfF hfO
  obtain ⟨c, hcf, hpair⟩ : ∃ c, c ≠ f ∧ ({f, c} : Finset (AtomOf (CPFVtx Q.B))) = {A, B} := by
    rcases Finset.mem_insert.1 hf with rfl | h
    · exact ⟨B, Ne.symm hAB, rfl⟩
    · rw [Finset.mem_singleton] at h
      subst h
      exact ⟨A, hAB, Finset.pair_comm _ _⟩
  have hedge : ({f, c} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b := hpair ▸ hAB2
  have hshfc : InSheet Q (g * b) ({f, c} : Finset (AtomOf (CPFVtx Q.B))) := hpair ▸ hsh
  have hfsub : ({f} : Finset (AtomOf (CPFVtx Q.B))) ⊆ {f, c} :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self f {c})
  have hcsub : ({c} : Finset (AtomOf (CPFVtx Q.B))) ⊆ {f, c} :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hfU := U09iiAAux.ublk_sub hedge hfsub
  have hcU := U09iiAAux.ublk_sub hedge hcsub
  have hfS := U09iiAAux.inSheet_sub hshfc hfsub
  have hcS := U09iiAAux.inSheet_sub hshfc hcsub
  by_cases hcF : IsFFixed Q c
  · exact ⟨c, hcf, hcF, hcU, hcS⟩
  obtain ⟨a, hfa, hfa1⟩ := U09iiAAux.ffixed_root hfF
  obtain ⟨haA, r, hcr1, hcr2, hrne, hface⟩ :=
    hE Q hC F u L tb b z hS h1 f c (Ne.symm hcf) hedge hfF hcF a hfa
  obtain ⟨hpos, hsupp, hp1, hf1, hsign, hp2⟩ := hT F a r haA hrne hface
  obtain ⟨q, hnewq, hqc⟩ := hQ Q hC F u L tb b z hS h1
  obtain ⟨⟨σ, hσ, hq1, hq2⟩, hone⟩ := hqc c hcU hcF r hcr1 hcr2 hrne
  have old : ∀ ρ, IsPosRoot Q ρ → bf Q ρ (partJ Q F a) = 0 → bf Q ρ q < 0 → False :=
    fun ρ hρ h0 hneg => hfO (hnewq f hfU hfF a hfa ⟨ρ, hρ, h0, hneg⟩)
  rcases hsupp with h1s | h2s
  · exfalso
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1s
    obtain ⟨ρ, -, hρ, hρk, hρ0⟩ := hp1 k hk
    have hρpos : 0 < ρ k := lt_of_le_of_ne (hρ.2 k) (Ne.symm hρk)
    exact old ρ hρ hρ0 ((hone k hk ρ hρ).2 hρpos)
  · by_cases hx : (bf Q r (partJ Q F a) = 0 ↔ bf Q (cKb Q F r) (partJ Q F a) ≠ 0)
    · obtain ⟨a2, ha2A, ha2ne, hspan⟩ := hp2 h2s hx
      obtain ⟨C, hCF, hCa2, hCU, hCS⟩ :=
        hSV Q hC F u L tb b z hS h1 g hg f c hfU hfS hfF hcU hcS hcF a r a2 hfa hcr1 ha2A hspan
      refine ⟨C, ?_, hCF, hCU, hCS⟩
      rintro rfl
      exact ha2ne (hfa1 a2 hCa2)
    · exfalso
      have hb0 : bf Q r (partJ Q F a) = 0 ∧ bf Q (cKb Q F r) (partJ Q F a) = 0 := by
        rcases hf1 with h | h
        · exact ⟨h, by_contra fun h' => hx ⟨fun _ => h', fun _ => h⟩⟩
        · exact ⟨by_contra fun h' => hx ⟨fun h'' => absurd h'' h', fun h'' => absurd h h''⟩, h⟩
      obtain ⟨hs1, hs2⟩ := hsign h2s
      rcases lt_or_gt_of_ne hσ with hneg | hposσ
      · exact old r hpos.1 hb0.1 (by rw [hq1]; exact mul_neg_of_neg_of_pos hneg hs1)
      · exact old (cKb Q F r) hpos.2 hb0.2 (by rw [hq2, neg_mul]; exact neg_neg_of_pos (mul_pos hposσ hs2))

end HXRF

namespace HXU06

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06sAux

/-- Root evaluation on the function space carrying the fan. -/
noncomputable def auxRootForm (Q : CoxFactor) (r : Q.B →₀ ℝ) : (Q.B → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((gf Q r).comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap)

lemma auxRootForm_coe (Q : CoxFactor) (r a : Q.B →₀ ℝ) :
    auxRootForm Q r (⇑a) = gf Q r a := by
  change gf Q r ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B) a)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma sigmaT_subset_ker (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    SigmaT Q r ⊆ {y | auxRootForm Q r y = 0} := by
  classical
  rintro y ⟨T, _, hT, c, _, rfl⟩
  change auxRootForm Q r _ = 0
  rw [auxRootForm_coe, map_sum]
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  simp [hT a ha]

lemma convex_component_empty (Q : CoxFactor) (y : Q.B → ℝ) :
    Convex ℝ (connectedComponentIn (ZN Q ∅)ᶜ y) := by
  have he : ZN Q ∅ = ∅ := by ext; simp [ZN]
  rw [he, Set.compl_empty]
  have hh : (Set.univ : Set (Q.B → ℝ)) ⊆ connectedComponentIn Set.univ y :=
    (convex_univ (𝕜 := ℝ)).isPreconnected.subset_connectedComponentIn (Set.mem_univ y) (by rfl)
  rw [Set.Subset.antisymm (Set.subset_univ _) hh]
  exact convex_univ

lemma grp_mul_apply (Q : CoxFactor) (u v : Q.G) (z : Q.B →₀ ℝ) :
    grp Q (u * v) z = grp Q u (grp Q v z) := by
  simp only [grp, map_mul, Module.End.mul_apply]

lemma color_prod_coord (Q : CoxFactor) (i : Q.B) (b : Bool) (z : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod b) z i =
      if Q.chi.colour i = b then z i - 2 * gf Q (simpleRoot i) z else z i := by
  classical
  rw [grp, F50.LemmaD.prod_apply_eq, Finsupp.sub_apply, Finset.sum_apply']
  by_cases h : Q.chi.colour i = b <;> simp [F16.simpleRoot, Finsupp.single_apply, gf, h]

lemma lam_pair_simple (Q : CoxFactor) (a : Q.B →₀ ℝ) (i : Q.B) :
    2 * gf Q (simpleRoot i) (lam Q a) = if Q.chi.colour i then a i else -(a i) := by
  let x := xv Q.chi a
  let v := lam Q a
  have hwhite : grp Q (Q.chi.prod false) v = x := by
    change grp Q _ (grp Q (Q.chi.prod false) x) = x
    rw [← grp_mul_apply, F50.LemmaD.prod_mul_self_eq]
    simp [grp]
  have hdiff : grp Q (Q.chi.prod false) v - grp Q (Q.chi.prod true) v = a := by
    rw [hwhite]
    have h := (F16.one_sub_cox_bijective Q.cs Q.chi).2 a
    change x - grp Q (Q.chi.prod true * Q.chi.prod false) x = a at h
    rw [grp_mul_apply] at h
    exact h
  have hi := DFunLike.congr_fun hdiff i
  change grp Q (Q.chi.prod false) v i - grp Q (Q.chi.prod true) v i = a i at hi
  simp only [color_prod_coord] at hi
  change 2 * gf Q (simpleRoot i) v = _
  cases hb : Q.chi.colour i <;> simp [hb] at hi ⊢ <;> linarith

/-- Adding the shard at one root preserves convexity when every segment in its
hyperplane from the shard to its exterior meets the previously inserted shards. -/
lemma convex_component_insert (Q : CoxFactor) (N : Set (Q.B →₀ ℝ)) (r : Q.B →₀ ℝ)
    (hold : ∀ y ∉ ZN Q N, Convex ℝ (connectedComponentIn (ZN Q N)ᶜ y))
    (hcut : ∀ u ∈ SigmaT Q r, ∀ v : Q.B → ℝ, auxRootForm Q r v = 0 → v ∉ SigmaT Q r →
      ∃ z ∈ segment ℝ u v, z ∈ ZN Q N)
    (y : Q.B → ℝ) (hy : y ∉ ZN Q (insert r N)) :
    Convex ℝ (connectedComponentIn (ZN Q (insert r N))ᶜ y) := by
  classical
  let A := ZN Q N
  let B := SigmaT Q r
  let C := connectedComponentIn Aᶜ y
  let D := connectedComponentIn (ZN Q (insert r N))ᶜ y
  let f := auxRootForm Q r
  have hz : ZN Q (insert r N) = B ∪ A := by ext; simp [A, B, ZN]
  have hyA : y ∉ A := fun h => hy (hz ▸ Or.inr h)
  have hyC : y ∈ C := mem_connectedComponentIn hyA
  have hyD : y ∈ D := mem_connectedComponentIn hy
  have hCA : C ⊆ Aᶜ := connectedComponentIn_subset _ _
  have hDA : D ⊆ (ZN Q (insert r N))ᶜ := connectedComponentIn_subset _ _
  have hDC : D ⊆ C :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hyD
      (fun x hx ha => hDA hx (hz ▸ Or.inr ha))
  have hcv : Convex ℝ C := hold y hyA
  by_cases hit : (C ∩ B).Nonempty
  · obtain ⟨u, huC, huB⟩ := hit
    have hfull (v : Q.B → ℝ) (hv : v ∈ C) (hf : f v = 0) : v ∈ B := by
      by_contra he
      obtain ⟨z, hzseg, hzA⟩ := hcut u huB v hf he
      exact hCA (hcv.segment_subset huC hv hzseg) hzA
    have hnz (x : Q.B → ℝ) (hx : x ∈ D) : f x ≠ 0 :=
      fun h => hDA hx (hz ▸ Or.inl (hfull x (hDC hx) h))
    have hside : D ⊆ {x | f x < 0} ∨ D ⊆ {x | 0 < f x} :=
      IsPreconnected.subset_or_subset (isOpen_lt f.continuous continuous_const)
        (isOpen_lt continuous_const f.continuous)
        (Set.disjoint_left.mpr (fun {x} (hx : f x < 0) (hx' : 0 < f x) => lt_asymm hx hx'))
        (fun x hx => lt_or_gt_of_ne (hnz x hx)) isPreconnected_connectedComponentIn
    have hrestrict (S : Set (Q.B → ℝ)) (hS : Convex ℝ S) (hDS : D ⊆ S)
        (hsB : ∀ x ∈ S, f x ≠ 0) : Convex ℝ D := by
      have hCS : Convex ℝ (C ∩ S) := hcv.inter hS
      have hEq : D = C ∩ S := Set.Subset.antisymm (fun x hx => ⟨hDC hx, hDS hx⟩)
        (hCS.isPreconnected.subset_connectedComponentIn ⟨hyC, hDS hyD⟩ (by
          intro x hx hxZ
          rcases hz ▸ hxZ with hxB | hxA
          · exact hsB x hx.2 (sigmaT_subset_ker Q r hxB)
          · exact hCA hx.1 hxA))
      simpa only [hEq] using hCS
    rcases hside with hn | hp
    · exact hrestrict _ (convex_halfSpace_lt f.toLinearMap.isLinear 0) hn (fun _ h => ne_of_lt h)
    · exact hrestrict _ (convex_halfSpace_gt f.toLinearMap.isLinear 0) hp (fun _ h => ne_of_gt h)
  · have hCD : C ⊆ D := hcv.isPreconnected.subset_connectedComponentIn hyC (by
      intro x hx hxZ
      rcases hz ▸ hxZ with hxB | hxA
      · exact hit ⟨x, hx, hxB⟩
      · exact hCA hx hxA)
    change Convex ℝ D
    rwa [Set.Subset.antisymm hDC hCD]

def inversions (Q : CoxFactor) (w : Q.G) : Set (Q.B →₀ ℝ) :=
  {r | r ∈ positiveRoots Q.cs ∧ ¬ IsNonneg (grp Q w r)}

lemma grp_mem_roots (Q : CoxFactor) (w : Q.G) {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) :
    grp Q w r ∈ roots Q.cs := by
  obtain ⟨u, j, rfl⟩ := hr
  exact ⟨w * u, j, grp_mul_apply Q w u _⟩

lemma grp_injective (Q : CoxFactor) (w : Q.G) : Function.Injective (grp Q w) := by
  exact F8.Bridge.geometricRepresentation_apply_injective Q.cs w

lemma inversions_eq (Q : CoxFactor) (w : Q.G) : inversions Q w = F8.inversionRoots Q.cs w⁻¹ := by
  ext r
  change (_ ∧ ¬ IsNonneg (grp Q w r)) ↔ (_ ∧ F8.IsNonpos (grp Q (w⁻¹)⁻¹ r))
  rw [inv_inv]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, ((F8.root_nonneg_or_nonpos Q.cs _ (grp_mem_roots Q w hr.1)).1).resolve_left h⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun hp => (F8.root_nonneg_or_nonpos Q.cs _ (grp_mem_roots Q w hr.1)).2 ⟨hp, h⟩⟩

lemma inversions_simple_mul (Q : CoxFactor) (w : Q.G) (i : Q.B)
    (hw : Q.cs.length w + 1 = Q.cs.length (Q.cs.simple i * w)) :
    inversions Q (Q.cs.simple i * w) =
      insert (grp Q w⁻¹ (simpleRoot i)) (inversions Q w) := by
  classical
  have hT : F8.TitsFacts Q.cs := ⟨F8.nonneg_of_length_lt _, F8.nonpos_of_length_gt _,
    F8.root_nonneg_or_nonpos _⟩
  have hcard (v : Q.G) : (inversions Q v).Finite ∧ (inversions Q v).ncard = Q.cs.length v := by
    rw [inversions_eq, ← Q.cs.length_inv v]
    exact F8.inversionRoots_finite_ncard Q.cs v⁻¹
  apply Set.eq_of_subset_of_ncard_le _ _ ((hcard w).1.insert _)
  · intro a ha
    by_cases hp : IsNonneg (grp Q w a)
    · left
      by_contra hne
      have hne' : grp Q w a ≠ simpleRoot i := by
        intro he
        apply hne
        apply grp_injective Q w
        rw [← grp_mul_apply, mul_inv_cancel]
        simpa [grp] using he
      have ha' : grp Q w a ∈ F8.positiveRoots Q.cs := ⟨grp_mem_roots Q w ha.1.1, hp⟩
      apply ha.2
      rw [grp_mul_apply]
      exact (F8.Inv.simple_apply_mem_positiveRoots Q.cs hT i ha' hne').1.2
    · exact Or.inr ⟨ha.1, hp⟩
  · rw [(hcard _).2, ← hw, ← (hcard w).2]
    exact Set.ncard_insert_le _ _

/-- If w carries a positive root to a simple root, a genuine positive split of
that root has at least one summand already inverted by w. -/
lemma prior_inversion_of_split (Q : CoxFactor) (w : Q.G) (i : Q.B)
    {r a b : Q.B →₀ ℝ} (hr : grp Q w r = simpleRoot i)
    (ha : a ∈ positiveRoots Q.cs) (hb : b ∈ positiveRoots Q.cs) (hne : a ≠ r)
    {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (he : r = c • a + d • b) :
    a ∈ inversions Q w ∨ b ∈ inversions Q w := by
  by_cases h : IsNonneg (grp Q w a)
  · right
    refine ⟨hb, fun h' => hne (grp_injective Q w ?_)⟩
    rw [hr]
    apply F8.Inv.eq_simpleRoot_of_support Q.cs (grp_mem_roots Q w ha.1) h
    intro j hj
    have hx := hr
    rw [he, map_add, map_smul, map_smul] at hx
    have hjx := DFunLike.congr_fun hx j
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, F16.simpleRoot,
      Finsupp.single_eq_of_ne hj] at hjx
    exact le_antisymm (le_of_not_gt fun hp => (ne_of_gt (add_pos_of_pos_of_nonneg
      (mul_pos hc hp) (mul_nonneg hd (h' j)))) hjx) (h j)
  · exact Or.inl ⟨ha, h⟩

/-- Geometric boundary property for a positive root. In a rank-two cut the
non-basic root is a positive combination of the two basic roots. -/
def ShardBoundary (Q : CoxFactor) : Prop :=
  ∀ r ∈ positiveRoots Q.cs, ∀ u ∈ SigmaT Q r, ∀ v : Q.B → ℝ,
    auxRootForm Q r v = 0 → v ∉ SigmaT Q r →
    ∃ z ∈ segment ℝ u v, ∃ a ∈ positiveRoots Q.cs, ∃ b ∈ positiveRoots Q.cs,
      a ≠ r ∧ (∃ c d : ℝ, 0 < c ∧ 0 ≤ d ∧ r = c • a + d • b) ∧
        z ∈ SigmaT Q a ∧ z ∈ SigmaT Q b

lemma convex_of_root_cuts (Q : CoxFactor)
    (hc : ∀ (w : Q.G) (i : Q.B), let r := grp Q w⁻¹ (simpleRoot i)
      r ∈ positiveRoots Q.cs → ∀ u ∈ SigmaT Q r, ∀ v : Q.B → ℝ,
      auxRootForm Q r v = 0 → v ∉ SigmaT Q r → ∃ z ∈ segment ℝ u v, z ∈ ZN Q (inversions Q w))
    (w : Q.G) :
    ∀ y ∉ ZN Q (inversions Q w), Convex ℝ (connectedComponentIn (ZN Q (inversions Q w))ᶜ y) := by
  classical
  induction w using (measure (fun u => Q.cs.length u)).wf.induction with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      have he : inversions Q 1 = ∅ := by
        ext a
        constructor
        · rintro ⟨ha, h⟩
          exact h (by simpa only [grp, map_one, Module.End.one_apply] using ha.2)
        · simp
      rw [he]
      exact fun y _ => convex_component_empty Q y
    · obtain ⟨i, hi⟩ := Q.cs.exists_leftDescent_of_ne_one hw
      let w' := Q.cs.simple i * w
      have hw' : Q.cs.length w' + 1 = Q.cs.length w := Q.cs.isLeftDescent_iff.mp hi
      have hback : Q.cs.simple i * w' = w := Q.cs.simple_mul_simple_cancel_left i
      let r := grp Q w'⁻¹ (simpleRoot i)
      have he : inversions Q w = insert r (inversions Q w') := by
        exact hback ▸ inversions_simple_mul Q w' i (by rwa [hback])
      have hpos : r ∈ positiveRoots Q.cs := (he ▸ Set.mem_insert r _ : r ∈ inversions Q w).1
      rw [he]
      apply convex_component_insert Q (inversions Q w') r (ih w' (by change Q.cs.length w' < Q.cs.length w; omega))
      exact hc w' i hpos

lemma convex_of_shardBoundary (Q : CoxFactor) (hB : ShardBoundary Q) (w : Q.G) :
    ∀ y ∉ ZN Q (inversions Q w), Convex ℝ (connectedComponentIn (ZN Q (inversions Q w))ᶜ y) := by
  apply convex_of_root_cuts Q _ w
  intro w' i r hpos u hu v hv hn
  have him : grp Q w' r = simpleRoot i := by
    change grp Q w' (grp Q w'⁻¹ _) = _
    rw [← grp_mul_apply, mul_inv_cancel]
    simp [grp]
  obtain ⟨z, hz, a, ha, b, hb, hne, ⟨c,d,hc,hd,hs⟩, hza, hzb⟩ := hB r hpos u hu v hv hn
  refine ⟨z, hz, ?_⟩
  rcases prior_inversion_of_split Q w' i him ha hb hne hc hd hs with hl | hr
  · exact ⟨a, hl, hza⟩
  · exact ⟨b, hr, hzb⟩

/-- A generator of a face in a root hyperplane belongs to the corresponding shard. -/
lemma generator_mem_sigma (Q : CoxFactor) {r : Q.B →₀ ℝ} {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (hker : ∀ a ∈ T, gf Q r (lam Q a) = 0)
    {a : Q.B →₀ ℝ} (ha : a ∈ T) : (⇑(lam Q a)) ∈ SigmaT Q r := by
  classical
  have hsub := (F16.gammaC_isComplex Q.cs Q.chi).2 T hT {a} (Finset.singleton_subset_iff.mpr ha)
  refine ⟨{a}, hsub, ?_, fun _ => 1, fun _ => zero_le_one, ?_⟩
  · simpa using hker a ha
  · simp

/-- Removing the zero coefficients leaves a subface with the same point. -/
lemma mem_sigma_of_support (Q : CoxFactor) {a : Q.B →₀ ℝ} {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (c : (Q.B →₀ ℝ) → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hp : ∀ v ∈ T.image (lam Q), 0 < c v → gf Q a v = 0) :
    (⇑(∑ v ∈ T.image (lam Q), c v • v)) ∈ SigmaT Q a := by
  classical
  let S := T.filter (fun l => 0 < c (lam Q l))
  refine ⟨S, (F16.gammaC_isComplex Q.cs Q.chi).2 T hT _ (Finset.filter_subset _ _), ?_, c, hc, ?_⟩
  · intro l hl
    obtain ⟨ht, hpos⟩ := Finset.mem_filter.mp hl
    exact hp _ (Finset.mem_image_of_mem _ ht) hpos
  · have hsub : S.image (lam Q) ⊆ T.image (lam Q) :=
      Finset.image_mono _ (Finset.filter_subset _ _)
    apply congrArg DFunLike.coe
    symm
    apply Finset.sum_subset hsub
    intro v hv hn
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
    have hle : ¬ 0 < c (lam Q l) := fun h => hn
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl, h⟩))
    simp [le_antisymm (le_of_not_gt hle) (hc _)]

noncomputable def auxSignedForm (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) :
    (Q.B → ℝ) →L[ℝ] ℝ := if p.2 then auxRootForm Q p.1 else -(auxRootForm Q p.1)

lemma auxSignedForm_eq_zero (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) (y : Q.B → ℝ) :
    auxSignedForm Q p y = 0 ↔ auxRootForm Q p.1 y = 0 := by
  cases h : p.2 <;> simp [auxSignedForm, h]

/-- On the boundary of a supporting halfspace the positive generators all lie
in its kernel. The root relation places those generators in both cutting hyperplanes. -/
lemma mem_cutting_shards (Q : CoxFactor) {r b : Q.B →₀ ℝ} (p : (Q.B →₀ ℝ) × Bool)
    {k l : ℝ} (hl : 0 < l) (hr : r = k • p.1 + l • b)
    (hside : ∀ z ∈ SigmaT Q r, 0 ≤ auxSignedForm Q p z)
    {z : Q.B → ℝ} (hz : z ∈ SigmaT Q r) (hzp : auxSignedForm Q p z = 0) :
    z ∈ SigmaT Q p.1 ∧ z ∈ SigmaT Q b := by
  classical
  obtain ⟨T, hT, hker, c, hc, rfl⟩ := hz
  let S := T.image (lam Q)
  let f := (auxSignedForm Q p).toLinearMap.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap
  have hs (v) (hv : v ∈ S) : 0 ≤ f v := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact hside _ (generator_mem_sigma Q hT hker ha)
  have hsum : f (∑ v ∈ S, c v • v) = 0 := hzp
  rw [map_sum] at hsum
  simp only [map_smul, smul_eq_mul] at hsum
  have hterm (v) (hv : v ∈ S) (hp : 0 < c v) : gf Q p.1 v = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hc j) (hs j hj))).mp hsum v hv
    have hf : auxSignedForm Q p (⇑v) = 0 := (mul_eq_zero.mp h0).resolve_left hp.ne'
    simpa only [auxRootForm_coe] using (auxSignedForm_eq_zero Q p (⇑v)).mp hf
  refine ⟨mem_sigma_of_support Q hT c hc hterm, mem_sigma_of_support Q hT c hc ?_⟩
  intro v hv hp
  have ha := hterm v hv hp
  obtain ⟨a, hTa, rfl⟩ := Finset.mem_image.mp hv
  have h0 := hker a hTa
  rw [hr, map_add, map_smul, map_smul] at h0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero, zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left hl.ne'

/-- Halfspace description of one closed shard inside its root hyperplane.
Each supporting wall comes from a rank-two subsystem in which r is non-basic. -/
def IsRootShard (Q : CoxFactor) (r : Q.B →₀ ℝ) : Prop :=
  ∃ cuts : Finset ((Q.B →₀ ℝ) × Bool),
    (∀ p ∈ cuts, p.1 ∈ positiveRoots Q.cs ∧ p.1 ≠ r ∧
      ∃ b ∈ positiveRoots Q.cs, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • p.1 + l • b) ∧
    ∀ z, z ∈ SigmaT Q r ↔ auxRootForm Q r z = 0 ∧ ∀ p ∈ cuts, 0 ≤ auxSignedForm Q p z

lemma boundary_of_root_shards (Q : CoxFactor) (h : ∀ r ∈ positiveRoots Q.cs, IsRootShard Q r) :
    ShardBoundary Q := by
  classical
  intro r hpos u hu v hv hn
  obtain ⟨P, hp, hmem⟩ := h r hpos
  let G : Set (Q.B → ℝ) := ⋂ p ∈ P, {x | 0 < auxSignedForm Q p x}
  let B : Set (Q.B → ℝ) := ⋃ p ∈ P, {x | auxSignedForm Q p x < 0}
  have hGo : IsOpen G :=
    P.finite_toSet.isOpen_biInter fun p _ => isOpen_lt continuous_const (auxSignedForm Q p).continuous
  have hBo : IsOpen B := isOpen_iUnion fun p => isOpen_iUnion fun _ =>
    isOpen_lt (auxSignedForm Q p).continuous continuous_const
  have hdis : Disjoint G B := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hb
    obtain ⟨p, hp, hlt⟩ := Set.mem_iUnion₂.mp hb
    exact lt_asymm (show 0 < auxSignedForm Q p x from Set.mem_iInter₂.mp hx p hp)
      (show auxSignedForm Q p x < 0 from hlt)
  have hker : segment ℝ u v ⊆ {x | auxRootForm Q r x = 0} := by
    intro x hx
    obtain ⟨c, d, _, _, _, rfl⟩ := hx
    change auxRootForm Q r _ = 0
    simp only [map_add, map_smul, (hmem u).mp hu |>.1, hv, smul_zero, zero_add]
  have hex : ∃ z ∈ segment ℝ u v, z ∉ G ∪ B := by
    by_contra! hall
    have hcover : segment ℝ u v ⊆ G ∪ B := hall
    rcases IsPreconnected.subset_or_subset hGo hBo hdis hcover
        (convex_segment u v).isPreconnected with hg | hb
    · apply hn ((hmem v).mpr ⟨hv, fun p hp => le_of_lt
        (Set.mem_iInter₂.mp (hg (right_mem_segment ℝ u v)) p hp)⟩)
    · obtain ⟨p, hp, hneg⟩ := Set.mem_iUnion₂.mp (hb (left_mem_segment ℝ u v))
      exact (not_lt_of_ge ((hmem u).mp hu |>.2 p hp)) hneg
  obtain ⟨z, hz, hzb⟩ := hex
  have hnon (p) (hm : p ∈ P) : 0 ≤ auxSignedForm Q p z :=
    le_of_not_gt fun hn => hzb (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hm, hn⟩))
  have hactive : ∃ p ∈ P, auxSignedForm Q p z = 0 := by
    by_contra! hne
    exact hzb (Or.inl (Set.mem_iInter₂.mpr fun p hp => lt_of_le_of_ne (hnon p hp) (Ne.symm (hne p hp))))
  obtain ⟨p, hpm, hp0⟩ := hactive
  obtain ⟨hpos', hne, b, hb, k, l, hk, hl, he⟩ := hp p hpm
  have hcut := mem_cutting_shards Q p hl he (fun x hx => (hmem x).mp hx |>.2 p hpm)
    ((hmem z).mpr ⟨hker hz, hnon⟩) hp0
  exact ⟨z, hz, p.1, hpos', b, hb, hne, ⟨k, l, hk, hl.le, he⟩, hcut⟩

/-- In at most two dimensions the hyperplane of a nonzero form has at most
one dimension, so a nonzero vector in that hyperplane spans it. -/
lemma multiple_in_kernel (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2)
    {r : Q.B →₀ ℝ} (hr : r ∈ positiveRoots Q.cs)
    {u v : Q.B → ℝ} (hu : auxRootForm Q r u = 0) (hv : auxRootForm Q r v = 0) (hu0 : u ≠ 0) :
    ∃ t : ℝ, t • u = v := by
  let f := (auxRootForm Q r).toLinearMap
  have hr0 : r ≠ 0 := by
    intro h
    apply (F8.root_nonneg_or_nonpos Q.cs r hr.1).2
    subst r
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have hf : f.range ≠ ⊥ := by
    intro hb
    have hm : f (⇑r) ∈ f.range := ⟨_, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    change auxRootForm Q r (⇑r) = 0 at hm
    rw [auxRootForm_coe] at hm
    exact (F8.geometricForm_pos Q.cs r hr0).ne' hm
  have hd := f.finrank_range_add_finrank_ker
  have hfr : 0 < Module.finrank ℝ f.range := by
    by_contra! hz
    have hzero := Nat.eq_zero_of_le_zero hz
    apply hf
    exact Submodule.finrank_eq_zero.mp hzero
  have hdim : Module.finrank ℝ (Q.B → ℝ) = Fintype.card Q.B := by simp
  have hker : Module.finrank ℝ f.ker ≤ 1 := by omega
  have hspan : Submodule.span ℝ {u} = f.ker :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
      (by simpa only [finrank_span_singleton hu0] using hker)
  have hvm : v ∈ f.ker := hv
  rw [← hspan] at hvm
  exact Submodule.mem_span_singleton.mp hvm

lemma zero_mem_sigma (Q : CoxFactor) (r : Q.B →₀ ℝ) : 0 ∈ SigmaT Q r := by
  classical
  refine ⟨∅, (F16.gammaC_isComplex Q.cs Q.chi).1, by simp, fun _ => 0, fun _ => le_rfl, ?_⟩
  simp

lemma smul_mem_sigma (Q : CoxFactor) (r : Q.B →₀ ℝ) {u : Q.B → ℝ} (hu : u ∈ SigmaT Q r)
    {t : ℝ} (ht : 0 ≤ t) : t • u ∈ SigmaT Q r := by
  classical
  obtain ⟨T, hT, hker, c, hc, rfl⟩ := hu
  refine ⟨T, hT, hker, fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  change (⇑(t • ∑ v ∈ T.image (lam Q), c v • v)) = _
  rw [Finset.smul_sum]
  simp only [smul_smul]

lemma line_shard_cut (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2)
    {r : Q.B →₀ ℝ} (hr : r ∈ positiveRoots Q.cs)
    {u v : Q.B → ℝ} (hu : u ∈ SigmaT Q r) (hv : auxRootForm Q r v = 0)
    (hn : v ∉ SigmaT Q r) : (0 : Q.B → ℝ) ∈ segment ℝ u v := by
  by_cases hu0 : u = 0
  · rw [hu0]
    exact left_mem_segment _ _ _
  obtain ⟨t, rfl⟩ := multiple_in_kernel Q hQ hr (sigmaT_subset_ker Q r hu) hv hu0
  have ht : t < 0 := lt_of_not_ge (fun ht => hn (smul_mem_sigma Q r hu ht))
  have hp : 0 < 1 - t := by linarith
  refine ⟨-t / (1-t), 1 / (1-t), div_nonneg (by linarith) hp.le,
    div_nonneg zero_le_one hp.le, ?_, ?_⟩
  · field_simp
    ring
  · rw [smul_smul, ← add_smul]
    have he : -t / (1-t) + 1 / (1-t) * t = 0 := by field_simp; ring
    rw [he, zero_smul]

lemma lam_neg (Q : CoxFactor) (a : Q.B →₀ ℝ) : lam Q (-a) = -lam Q a := by
  let f := LinearMap.id - grp Q (Q.chi.prod true * Q.chi.prod false)
  have hx (v : Q.B →₀ ℝ) : f (xv Q.chi v) = v := (F16.one_sub_cox_bijective Q.cs Q.chi).2 v
  have hinj : Function.Injective f := (F16.one_sub_cox_bijective Q.cs Q.chi).1.1
  have hn : xv Q.chi (-a) = -xv Q.chi a := hinj (by rw [hx, map_neg, hx])
  simp only [HXRF.lam, hn, map_neg]

lemma simple_kernel_in_rank_two (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2) (i : Q.B)
    (y : Q.B → ℝ) (hy : auxRootForm Q (simpleRoot i) y = 0) : y ∈ SigmaT Q (simpleRoot i) := by
  classical
  by_cases ex : ∃ j : Q.B, j ≠ i
  · obtain ⟨j, hj⟩ := ex
    have hvertex (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (hz : a i = 0) :
        (⇑(lam Q a)) ∈ SigmaT Q (simpleRoot i) := by
      have hf : {a} ∈ gammaC Q.chi := by simp [gammaC, ha]
      have hev := lam_pair_simple Q a i
      rw [hz] at hev
      have hker : gf Q (simpleRoot i) (lam Q a) = 0 := by
        cases Q.chi.colour i <;> simp_all
      exact generator_mem_sigma Q hf (by simpa using hker) (Finset.mem_singleton_self _)
    have hj0 : (simpleRoot j : Q.B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne (Ne.symm hj)
    have hp := hvertex (simpleRoot j)
      ((F16.mem_aPos _ _).mpr (Or.inl (F8.Inv.simpleRoot_mem_positiveRoots Q.cs j))) hj0
    have hm := hvertex (-simpleRoot j) ((F16.mem_aPos _ _).mpr (Or.inr ⟨j,rfl⟩)) (by simp [hj0])
    have hu : (⇑(lam Q (simpleRoot j))) ≠ (0 : Q.B → ℝ) := by
      intro h
      have h0 : lam Q (simpleRoot j) = 0 := DFunLike.coe_injective h
      have hh := lam_pair_simple Q (simpleRoot j) j
      rw [h0, map_zero, mul_zero] at hh
      cases hcol : Q.chi.colour j <;> norm_num [hcol, simpleRoot] at hh
    obtain ⟨t, he⟩ := multiple_in_kernel Q hQ (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i)
      (sigmaT_subset_ker Q _ hp) hy hu
    rw [← he]
    rcases le_total 0 t with ht | ht
    · exact smul_mem_sigma Q _ hp ht
    · have h := smul_mem_sigma Q _ hm (neg_nonneg.mpr ht)
      simpa only [lam_neg, Finsupp.coe_neg, neg_smul, smul_neg, neg_neg] using h
  · push Not at ex
    have he : y = y i • (⇑(simpleRoot i) : Q.B → ℝ) := by
      ext j
      rw [ex j]
      simp [simpleRoot]
    have hi := hy
    rw [he, map_smul, auxRootForm_coe] at hi
    have hdiag : gf Q (simpleRoot i) (simpleRoot i) = 1 := F8.Bridge.geometricForm_simpleRoot_self _
    simp only [hdiag, smul_eq_mul, mul_one] at hi
    rw [he, hi, zero_smul]
    exact zero_mem_sigma Q _

lemma convex_component_rank_two (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2) (w : Q.G) :
    ∀ y ∉ ZN Q (inversions Q w), Convex ℝ (connectedComponentIn (ZN Q (inversions Q w))ᶜ y) := by
  apply convex_of_root_cuts Q _ w
  intro w i r hr u hu v hv hn
  by_cases hw : w = 1
  · subst w
    have hr1 : r = simpleRoot i := by
      change grp Q (1 : Q.G)⁻¹ (simpleRoot i) = simpleRoot i
      simp [grp]
    rw [hr1] at hv hn
    exact False.elim (hn (simple_kernel_in_rank_two Q hQ i v hv))
  · have hne : (inversions Q w).Nonempty := by
      by_contra hn
      have he := Set.not_nonempty_iff_eq_empty.mp hn
      have h := (F8.inversionRoots_finite_ncard Q.cs w⁻¹).2
      rw [← inversions_eq, he, Set.ncard_empty, Q.cs.length_inv] at h
      exact hw (Q.cs.length_eq_zero_iff.mp h.symm)
    obtain ⟨a, ha⟩ := hne
    exact ⟨0, line_shard_cut Q hQ hr hu hv hn, a, ha, zero_mem_sigma Q a⟩

/-- A potential cut can be checked on the individual almost-positive
root labels. The sign bit chooses its closed side. -/
def AuxSupportsShard (Q : CoxFactor) (r : Q.B →₀ ℝ) (p : (Q.B →₀ ℝ) × Bool) : Prop :=
  p.1 ∈ positiveRoots Q.cs ∧ p.1 ≠ r ∧
    (∃ b ∈ positiveRoots Q.cs, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • p.1 + l • b) ∧
    ∀ a ∈ aPos Q.cs, gf Q r (lam Q a) = 0 → 0 ≤ auxSignedForm Q p (⇑(lam Q a))

lemma nonneg_of_supportsShard (Q : CoxFactor) {r : Q.B →₀ ℝ} {p : (Q.B →₀ ℝ) × Bool}
    (hs : AuxSupportsShard Q r p) {z : Q.B → ℝ} (hz : z ∈ SigmaT Q r) :
    0 ≤ auxSignedForm Q p z := by
  classical
  obtain ⟨T, hT, hker, c, hc, rfl⟩ := hz
  let f := (auxSignedForm Q p).toLinearMap.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap
  change 0 ≤ f (∑ v ∈ T.image (lam Q), c v • v)
  rw [map_sum]
  apply Finset.sum_nonneg
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  rw [map_smul, smul_eq_mul]
  apply mul_nonneg (hc _)
  have hsub := ((F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT).1
  exact hs.2.2.2 a (hsub ha) (hker a ha)

lemma rootShard_iff_separation (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    IsRootShard Q r ↔ ∀ z, auxRootForm Q r z = 0 → z ∉ SigmaT Q r →
      ∃ p, AuxSupportsShard Q r p ∧ auxSignedForm Q p z < 0 := by
  classical
  constructor
  · rintro ⟨P, hP, hmem⟩ z hz hn
    have he : ¬ ∀ p ∈ P, 0 ≤ auxSignedForm Q p z := fun h => hn ((hmem z).mpr ⟨hz,h⟩)
    push Not at he
    obtain ⟨p, hp, hneg⟩ := he
    obtain ⟨ha, hne, hsplit⟩ := hP p hp
    refine ⟨p, ⟨ha, hne, hsplit, ?_⟩, hneg⟩
    intro v hv h0
    have hsingle : {v} ∈ gammaC Q.chi := by simp [gammaC, hv]
    have hker : ∀ a ∈ ({v} : Finset _), gf Q r (lam Q a) = 0 := by simpa using h0
    exact ((hmem _).mp (generator_mem_sigma Q hsingle hker (Finset.mem_singleton_self v))).2 p hp
  · intro h
    let P := ((aPos Q.cs) ×ˢ (Finset.univ : Finset Bool)).filter (AuxSupportsShard Q r)
    have hp (p) : p ∈ P ↔ AuxSupportsShard Q r p := by
      refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨?_, hp⟩⟩
      exact Finset.mem_product.mpr ⟨(F16.mem_aPos _ _).mpr (Or.inl hp.1), Finset.mem_univ _⟩
    refine ⟨P, fun p hm => ⟨((hp p).mp hm).1, ((hp p).mp hm).2.1, ((hp p).mp hm).2.2.1⟩, ?_⟩
    intro z
    refine ⟨fun hz => ⟨sigmaT_subset_ker Q r hz, fun p hm => nonneg_of_supportsShard Q ((hp p).mp hm) hz⟩, ?_⟩
    rintro ⟨hz, hside⟩
    by_contra hn
    obtain ⟨p, hP, hneg⟩ := h z hz hn
    exact (not_lt_of_ge (hside p ((hp p).mpr hP))) hneg

lemma shardConv_of_separation
    (h : ∀ (Q : CoxFactor), 2 < Fintype.card Q.B → ∀ r ∈ positiveRoots Q.cs,
      ∀ z, auxRootForm Q r z = 0 → z ∉ SigmaT Q r →
        ∃ p, AuxSupportsShard Q r p ∧ auxSignedForm Q p z < 0) : ShardConv := by
  intro Q N hN
  obtain ⟨w, hw⟩ := hN
  have he : N = inversions Q w := Set.ext hw
  rw [he]
  by_cases hQ : Fintype.card Q.B ≤ 2
  · exact convex_component_rank_two Q hQ w
  · exact convex_of_shardBoundary Q (boundary_of_root_shards Q fun r hr =>
      (rootShard_iff_separation Q r).mpr (h Q (lt_of_not_ge hQ) r hr)) w

/-- The part of the root hyperplane satisfying every signed rank-two inequality
that holds on its orthogonal almost-positive generators. -/
def auxCutRegion (Q : CoxFactor) (r : Q.B →₀ ℝ) : Set (Q.B → ℝ) :=
  {z | auxRootForm Q r z = 0 ∧ ∀ p, AuxSupportsShard Q r p → 0 ≤ auxSignedForm Q p z}

lemma sigmaT_subset_cutRegion (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    SigmaT Q r ⊆ auxCutRegion Q r := by
  intro z hz
  exact ⟨sigmaT_subset_ker Q r hz, fun _ hp => nonneg_of_supportsShard Q hp hz⟩

/-- The reverse inclusion supplies exactly the geometric input for the finite
cut description. An exterior point in the hyperplane violates a supporting cut. -/
lemma rootShard_iff_cutRegion_subset (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    IsRootShard Q r ↔ auxCutRegion Q r ⊆ SigmaT Q r := by
  rw [rootShard_iff_separation]
  constructor
  · intro hsep z hz
    by_contra hout
    obtain ⟨p, hp, hneg⟩ := hsep z hz.1 hout
    exact (not_lt_of_ge (hz.2 p hp)) hneg
  · intro hsub z hz hout
    have hfail : ¬ ∀ p, AuxSupportsShard Q r p → 0 ≤ auxSignedForm Q p z :=
      fun hall => hout (hsub ⟨hz, hall⟩)
    push Not at hfail
    exact hfail

/-- Each cut has a positive rank-two root decomposition, and the
inequalities describe the concrete union of λ-cones in the root hyperplane. -/
def WhiteFirstShardBridge : Prop :=
  RS313 → ∀ (Q : CoxFactor), 2 < Fintype.card Q.B →
    ∀ r ∈ positiveRoots Q.cs, IsRootShard Q r

theorem shardConv_rel_of_bridge (bridge : WhiteFirstShardBridge) : RS313 → ShardConv := by
  intro hRS
  apply shardConv_of_separation
  intro Q hdim r hr
  exact (rootShard_iff_separation Q r).mp (bridge hRS Q hdim r hr)

/-- Outside a standard parabolic's index set, each coordinate is fixed by the subgroup. -/
lemma parabolic_fixes_coord (Q : CoxFactor) (J : Finset Q.B) {i : Q.B} (hi : i ∉ J)
    {x : Q.G} (hx : x ∈ F16.parabolic Q.cs (↑J)) :
    ∀ a : Q.B →₀ ℝ, grp Q x a i = a i := by
  change x ∈ Subgroup.closure (Q.cs.simple '' (J : Set Q.B)) at hx
  induction hx using Subgroup.closure_induction with
  | mem _ hs =>
    obtain ⟨j, hj, rfl⟩ := hs
    exact fun a => F8.Inv.simple_apply_apply_of_ne Q.cs j a (fun e => hi (e ▸ hj))
  | one => intro a; simp [grp]
  | mul x y _ _ hx hy => intro a; rw [grp_mul_apply, hx, hy]
  | inv x _ hx =>
    intro a
    have he := hx (grp Q x⁻¹ a)
    rw [← grp_mul_apply, mul_inv_cancel] at he
    simpa [grp] using he.symm

lemma no_left_descent_outside (Q : CoxFactor) (J : Finset Q.B) {i : Q.B} (hi : i ∉ J)
    {x : Q.G} (hx : x ∈ F16.parabolic Q.cs (↑J)) :
    ¬ Q.cs.length (Q.cs.simple i * x) < Q.cs.length x := by
  intro h
  have hlen : Q.cs.length (x⁻¹ * Q.cs.simple i) < Q.cs.length x⁻¹ := by
    simpa only [← F8.Inv.inv_simple_mul, Q.cs.length_inv] using h
  have hb := F8.nonpos_of_length_gt Q.cs x⁻¹ i hlen i
  change grp Q x⁻¹ (simpleRoot i) i ≤ 0 at hb
  rw [parabolic_fixes_coord Q J hi ((F16.parabolic Q.cs (↑J)).inv_mem hx)] at hb
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1))
    (by simpa only [F16.simpleRoot, Finsupp.single_eq_same] using hb)

/-- Every greedy pass on a parabolic element skips the letters outside J. -/
lemma passC_parabolic (Q : CoxFactor) (J : Finset Q.B) (c : List Q.B)
    {x : Q.G} (hx : x ∈ F16.parabolic Q.cs (↑J)) :
    passC Q.cs c x = passC Q.cs (c.filter (fun j => decide (j ∈ J))) x ∧
      (passC Q.cs c x).2 ∈ F16.parabolic Q.cs (↑J) := by
  let P := F16.parabolic Q.cs (↑J)
  let step (p : Finset Q.B × Q.G) (s : Q.B) :=
    if Q.cs.length (Q.cs.simple s * p.2) < Q.cs.length p.2 then
      (insert s p.1, Q.cs.simple s * p.2) else p
  have hpass (d : List Q.B) (p : Finset Q.B × Q.G) (hp : p.2 ∈ P) :
      d.foldl step p = (d.filter (fun j => decide (j ∈ J))).foldl step p ∧
        (d.foldl step p).2 ∈ P := by
    induction d generalizing p with
    | nil => exact ⟨rfl, hp⟩
    | cons i d ih =>
      by_cases hi : i ∈ J
      · have hgen : Q.cs.simple i ∈ P := Subgroup.subset_closure ⟨i, hi, rfl⟩
        have hstep : (step p i).2 ∈ P := by
          dsimp only [step]
          split_ifs
          · exact P.mul_mem hgen hp
          · exact hp
        simpa only [List.filter_cons_of_pos (p := fun j => decide (j ∈ J)) (by simpa using hi : decide (i ∈ J) = true),
          List.foldl_cons] using ih (step p i) hstep
      · have hstep : step p i = p := by simp [step, no_left_descent_outside Q J hi hp]
        simpa only [List.filter_cons_of_neg (p := fun j => decide (j ∈ J)) (by simpa using hi : ¬ decide (i ∈ J) = true),
          List.foldl_cons, hstep] using ih p hp
  exact hpass c (∅, x) hx

lemma sortable_parabolic_iff (Q : CoxFactor) (J : Finset Q.B) (c : List Q.B)
    {x : Q.G} (hx : x ∈ F16.parabolic Q.cs (↑J)) :
    CSortable Q.cs c x ↔ CSortable Q.cs (c.filter (fun j => decide (j ∈ J))) x := by
  let d := c.filter (fun j => decide (j ∈ J))
  have hrem (k : ℕ) (g : Q.G) (hg : g ∈ F16.parabolic Q.cs (↑J)) :
      remC Q.cs c k g = remC Q.cs d k g ∧ remC Q.cs c k g ∈ F16.parabolic Q.cs (↑J) := by
    induction k generalizing g with
    | zero => exact ⟨rfl, hg⟩
    | succ k ih =>
      obtain ⟨he, hm⟩ := passC_parabolic Q J c hg
      have hp : passC Q.cs c g = passC Q.cs d g := he
      simpa only [remC, ← hp] using ih (passC Q.cs c g).2 hm
  have hblock (k : ℕ) : blockC Q.cs c k x = blockC Q.cs d k x := by
    obtain ⟨he, hm⟩ := hrem k x hx
    change (passC Q.cs c (remC Q.cs c k x)).1 = (passC Q.cs d (remC Q.cs d k x)).1
    rw [← he]
    exact congrArg Prod.fst (passC_parabolic Q J c hm).1
  change CSortable Q.cs c x ↔ CSortable Q.cs d x
  simp only [CSortable, hblock]

/-- Projecting to any standard parabolic factor preserves ambient sortability.
This form allows the original Coxeter word to be used again at the next step. -/
lemma sortable_parabolic_step (rs : RS313) (Q : CoxFactor) (c : List Q.B) (hc : IsCoxWord c)
    (J : Finset Q.B) {v x : Q.G} (hv : CSortable Q.cs c v) (hp : IsParFactor Q.cs (↑J) v x) :
    CSortable Q.cs c x := by
  apply (sortable_parabolic_iff Q J c hp.1).mpr
  exact rs Q.B Q.G Q.M Q.cs c hc J v x hv hp

lemma sortable_parabolic_chain (rs : RS313) (Q : CoxFactor) (c : List Q.B) (hc : IsCoxWord c)
    {v x : Q.G} (hv : CSortable Q.cs c v)
    (chain : Relation.ReflTransGen
      (fun a b => ∃ J : Finset Q.B, IsParFactor Q.cs (↑J) a b) v x) :
    CSortable Q.cs c x := by
  induction chain with
  | refl => exact hv
  | tail _ hp ih =>
    obtain ⟨J, hJ⟩ := hp
    exact sortable_parabolic_step rs Q c hc J ih hJ

/-- A full-support root cannot be obtained from a simple root of a proper
standard parabolic using elements of that parabolic. -/
lemma parabolic_eq_univ_of_full_support (Q : CoxFactor) (J : Finset Q.B)
    {x : Q.G} (hx : x ∈ F16.parabolic Q.cs (↑J)) {j : Q.B} (hj : j ∈ J)
    (hfull : ∀ i, grp Q x (simpleRoot j) i ≠ 0) : J = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hi
  exact hfull i ((parabolic_fixes_coord Q J hi hx _).trans
    (Finsupp.single_eq_of_ne (fun e : i = j => hi (e ▸ hj))))

lemma simple_has_no_supporting_cut (Q : CoxFactor) (i : Q.B) (p : (Q.B →₀ ℝ) × Bool) :
    ¬ AuxSupportsShard Q (simpleRoot i) p := by
  rintro ⟨ha, hne, ⟨b, hb, c, d, hc, hd, he⟩, _⟩
  have h := prior_inversion_of_split Q 1 i (r := simpleRoot i) (by simp [grp])
    ha hb hne hc hd.le he
  have hn (v : Q.B →₀ ℝ) : v ∉ inversions Q 1 :=
    fun ⟨hp, hn⟩ => hn (by simpa only [grp, map_one, Module.End.one_apply] using hp.2)
  exact h.elim (hn _) (hn _)

lemma rootShard_simple_iff_wall_covered (Q : CoxFactor) (i : Q.B) :
    IsRootShard Q (simpleRoot i) ↔ ∀ z, auxRootForm Q (simpleRoot i) z = 0 →
      z ∈ SigmaT Q (simpleRoot i) := by
  rw [rootShard_iff_cutRegion_subset]
  exact ⟨fun h z hz => h ⟨hz, fun p hp => (simple_has_no_supporting_cut Q i p hp).elim⟩,
    fun h z hz => h z hz.1⟩

/-- At a simple root the wall must be covered by ambient compatible faces
whose labels have zero coefficient on that simple index. -/
lemma rootShard_simple_iff_parabolic_cover (Q : CoxFactor) (i : Q.B) :
    IsRootShard Q (simpleRoot i) ↔
      ∀ z, auxRootForm Q (simpleRoot i) z = 0 →
        ∃ T ∈ gammaC Q.chi, (∀ a ∈ T, a i = 0) ∧ z ∈ coneF Q (T.image (lam Q)) := by
  have hker (a : Q.B →₀ ℝ) : gf Q (simpleRoot i) (lam Q a) = 0 ↔ a i = 0 := by
    have h := lam_pair_simple Q a i
    cases hcol : Q.chi.colour i <;> simp [hcol] at h <;> constructor <;> intro h0 <;> linarith
  rw [rootShard_simple_iff_wall_covered]
  constructor
  · intro h z hz
    obtain ⟨T, hT, ht, hm⟩ := h z hz
    exact ⟨T, hT, fun a ha => (hker a).mp (ht a ha), hm⟩
  · intro h z hz
    obtain ⟨T, hT, ht, hm⟩ := h z hz
    exact ⟨T, hT, fun a ha => (hker a).mpr (ht a ha), hm⟩

/-- Checks the proposed geometric input as a local theorem parameter. -/
lemma bridge_of_geometric_cover
    (cover : ∀ (Q : CoxFactor), 2 < Fintype.card Q.B → ∀ r ∈ positiveRoots Q.cs,
      ∀ z ∈ auxCutRegion Q r, ∃ T ∈ gammaC Q.chi,
        (∀ a ∈ T, gf Q r (lam Q a) = 0) ∧ z ∈ coneF Q (T.image (lam Q))) :
    WhiteFirstShardBridge := by
  intro _ Q hdim r hr
  apply (rootShard_iff_cutRegion_subset Q r).mpr
  intro z hz
  exact cover Q hdim r hr z hz

end U06sAux

lemma cf91ctl_sf (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) (y : Q.B → ℝ) :
    U06sAux.auxSignedForm Q p y = signedForm Q p y := by
  rcases p with ⟨p, _ | _⟩ <;> rfl

lemma cf91ctl_cut (Q : CoxFactor) (r : Q.B →₀ ℝ) (z : Q.B → ℝ)
    (hz : z ∈ U06sAux.auxCutRegion Q r) : z ∈ rankTwoCutRegion Q r := by
  obtain ⟨h0, h1⟩ := hz
  refine ⟨h0, fun p hp => ?_⟩
  rw [← cf91ctl_sf]
  refine h1 p ⟨hp.1, hp.2.1, hp.2.2.1, fun a ha hr => ?_⟩
  rw [cf91ctl_sf]
  exact hp.2.2.2 a ha hr

/--  Keep this theorem's first line exactly as it is; -/
theorem unitProof_ShardConv : ShardConv_rel := by
  intro hRS hCF
  exact U06sAux.shardConv_rel_of_bridge
    (U06sAux.bridge_of_geometric_cover fun Q hQ r hr z hz => hCF Q hQ r hr z (cf91ctl_cut Q r z hz)) hRS

end HXU06

