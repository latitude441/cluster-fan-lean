/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part9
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
import all Mathlib.GroupTheory.Coxeter.Length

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
namespace T6TWAux
open F1 F16 F18 HXT486
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite
attribute [local instance] boolPairOrder boolTripleOrder
variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)
variable {F' : F16.Refl} {n : ℕ}
theorem twisted_component_presentation (hδ : IsColDiag Q δ) (h2 : δ * δ = 1)
    (ha : (Ablk Q F u δ L b).Nonempty)
    {G : Type} [Group G] [Finite G]
    {N : CoxeterMatrix ↥(Finset.univ \ negativeTypes Q F u δ L b)} (cs : CoxeterSystem N G)
    (χ : Bicolouring cs) (v : G) (hM : ∀ i k, N i k = Q.M i.val k.val)
    (hc : ∀ i, χ.colour i = Q.chi.colour i.val) :
    let de := complementPerm Q F u δ L b hδ h2
    let Y := orbitC (cpf cs χ) (fun x => restrictedAction cs χ v (jColour F) (dact de x))
    ∃ P : ParaPres _ G, F49.ProdApiAuxBlock.PD cs χ P ∧ Function.Bijective (pelt P) ∧
      (∀ j, Fintype.card (P.Q j).B < Fintype.card Q.B) ∧
      ∃ (vs : ∀ j, (P.Q j).G) (π : Equiv.Perm (Fin P.r)) (f : ∀ j, (P.Q j).B ≃ (P.Q (π j)).B),
      pelt P vs = v ∧ (∀ j, π (π j) = j) ∧ (∀ j i, P.e _ (f j i) = de (P.e j i)) ∧
      let T := productAction F P π f vs
      let m := F43.Shared.amap (F49.ProdApi.iotaMap P)
      Set.BijOn m (↑(verts (memberK P T))) (↑(verts Y)) ∧
        (∀ s ⊆ verts (memberK P T), s ∈ memberK P T ↔ s.image m ∈ Y) ∧
        ∀ j, π j = j → ∃ d : Equiv.Perm (P.Q j).B, IsColDiag (P.Q j) d ∧ d*d = 1 ∧
          (∀ i, P.e j (d i) = de (P.e j i)) ∧ SimpIso (orbPart P T π j) (piece (P.Q j) (some F) (vs j) d) := by
  classical
  intro de Y
  obtain ⟨P,hP,hbij,hcard,_⟩ := U04Aux.component_presentation cs χ
  obtain ⟨vs,hvs⟩ := hbij.2 v
  have hde (i) : de (de i) = i := Subtype.ext (U18Aux.perm_inv_apply δ h2 i.val)
  have hmd (i k) : N (de i) (de k) = N i k := (hM _ _).trans ((hδ.1 i.val k.val).trans (hM i k).symm)
  have hcd (i) : χ.colour (de i) = χ.colour i := (hc _).trans ((hδ.2 i.val).trans (hc i).symm)
  obtain ⟨π,hπ,hf⟩ := parabolic_diagram_components P hP de hde hmd
  choose f hf using hf
  have hmap := component_action_chart F P hP de π f hf vs hmd hcd
  rw [hvs] at hmap
  refine ⟨P,hP,hbij,fun j => ?_,vs,π,f,hvs,hπ,hf,hmap.1,hmap.2,?_⟩
  · calc
      _ ≤ rankP P := Finset.single_le_sum (fun (k : Fin P.r) _ => Nat.zero_le (Fintype.card (P.Q k).B)) (Finset.mem_univ j)
      _ = _ := hcard
      _ < _ := complementary_rank_lt Q F u δ L b ha
  · intro j hj
    obtain ⟨d,hd,his⟩ := fixed_orbit_member F P de π f hf vs j hj
    have he := stable_component_diagram P hP de hde hmd hcd j d hd
    exact ⟨d,he.1,he.2,hd,his⟩

def swappedMember : Finset (Finset (Bool × Bool)) :=
  (Finset.univ : Finset (Bool × Bool)).powerset.filter fun s => s.card ≤ 1

noncomputable def orbitMember (B : OrbitBlock F' n) : Finset (Finset (orbitVertex B)) := by
  cases B with
  | stable C => exact piece C.C (some F') C.v C.d
  | swapped j t s hf => exact swappedMember
  | swappedEmpty => exact {∅}

theorem orbit_member_data (B : OrbitBlock F' n) :
    IsComplex (orbitMember B) ∧ orbitUpper B ⊆ orbitMember B ∧ dim (orbitMember B) = orbitDegree B := by
  classical
  cases B with
  | stable C => exact ⟨U04Aux.piece_complex ..,Finset.filter_subset _ _,rfl⟩
  | swapped j t s hf =>
    change IsComplex swappedMember ∧ swappedSheet j s ⊆ swappedMember ∧ dim swappedMember = 0
    have hmem (a : Finset (Bool × Bool)) : a ∈ swappedMember ↔ a.card ≤ 1 := by simp [swappedMember]
    refine ⟨⟨(hmem _).2 (by simp),fun a ha b hba => (hmem b).2 ((Finset.card_le_card hba).trans ((hmem _).1 ha))⟩,
      fun a ha => (hmem a).2 (Finset.mem_filter.mp ha).2,?_⟩
    have hup : swappedMember.sup Finset.card ≤ 1 := Finset.sup_le (fun a ha => (hmem _).1 ha)
    have hlo := Finset.le_sup (f := Finset.card) ((hmem {(true,true)}).2 (by simp))
    rw [Finset.card_singleton] at hlo
    unfold dim
    omega
  | swappedEmpty =>
    change IsComplex ({∅} : Finset (Finset (Bool × Bool))) ∧ ({∅} : Finset (Finset (Bool × Bool))) ⊆ {∅} ∧ dim ({∅} : Finset (Finset (Bool × Bool))) = -1
    refine ⟨(orbit_block_complex (.swappedEmpty : OrbitBlock F' n)).1,Finset.Subset.rfl,by simp [dim]⟩

theorem from_orbit_chart {W : Type} [LinearOrder W] (Y U O : Finset (Finset W))
    (hY : IsComplex Y) (hu : U ⊆ Y) (F : Refl) (n : ℕ)
    (H : ∃ (r : ℕ) (B : Fin r → OrbitBlock F n) (f : (Σₗ j, orbitVertex (B j)) → W),
      let K := joinF (fun j => orbitMember (B j))
      let N := joinF (fun j => orbitUpper (B j) \ orbitOld (B j))
      Set.BijOn f (↑(verts K)) (↑(verts Y)) ∧ (∀ t ⊆ verts K, t ∈ K ↔ t.image f ∈ Y) ∧
        ∀ t ⊆ verts K, t ∈ N ↔ t.image f ∈ U \ O) :
    ∃ (r : ℕ) (B : Fin r → OrbitBlock F n), dim Y = (∑ j, (orbitDegree (B j) + 1)) - 1 ∧
      ∀ i : ℤ, Nonempty (relHomology U O i ≃ₗ[ℤ] homology (joinF (fun j => orbitUpper (B j) \ orbitOld (B j))) i) := by
  obtain ⟨r,B,f,hb,hf,hs⟩ := H
  obtain ⟨hd,hh⟩ := join_step_of_face_chart (fun j => orbitMember (B j))
    (fun j => orbitUpper (B j) \ orbitOld (B j)) (fun j => (orbit_member_data (B j)).1)
    (fun j => Finset.sdiff_subset.trans (orbit_member_data (B j)).2.1) Y U O hY hu f hb hf hs
  refine ⟨r,B,?_,hh⟩
  simpa only [fun j => (orbit_member_data (B j)).2.2] using hd

theorem rank_one_prod (i : Q.B) (hi : ∀ j, j = i) (c : Bool) :
    Q.chi.prod c = if Q.chi.colour i = c then Q.cs.simple i else 1 := by
  have hn : (simpleRoot i : Q.B →₀ ℝ) ≠ -simpleRoot i := U09pAux.simple_ne_neg Q i i
  by_cases h : Q.chi.colour i = c
  · rw [if_pos h]
    rcases rank_one_group Q i hi (Q.chi.prod c) with h1 | he
    · have hh := U09b2Aux.own_colour_neg Q i
      rw [h,h1,U03Aux.grp_one] at hh
      exact (hn hh).elim
    · exact he
  · rw [if_neg h]
    rcases rank_one_group Q i hi (Q.chi.prod c) with he | h1
    · exact he
    · have hh := U09b2Aux.colour_off Q c i (fun j => hi j ▸ h)
      rw [h1,rank_one_neg Q i hi] at hh
      exact (hn hh.symm).elim

theorem rank_one_coordinate_injective (i : Q.B) (hi : ∀ j, j = i) :
    Function.Injective (rankOneVertex Q i) := by
  rintro ⟨a,l⟩ ⟨b,r⟩ h
  have hr := congrArg CPFVtx.root h
  have hp := congrArg CPFVtx.pt h
  have hn := U09pAux.simple_ne_neg Q i i
  have hne := U01Aux.xv_ne_zero_of_mem_aPos Q ((F44.Bridge.mem_aPos Q.cs _).2
    (Or.inl (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i)))
  have hs : xv Q.chi (simpleRoot i) ≠ -xv Q.chi (simpleRoot i) := by
    intro hh
    apply hne
    ext j
    have h' := congrArg (fun v : Q.B →₀ ℝ => v j) hh
    change (xv Q.chi (simpleRoot i)) j = -(xv Q.chi (simpleRoot i)) j at h'
    change (xv Q.chi (simpleRoot i)) j = 0
    linarith
  cases a <;> cases b <;> cases l <;> cases r <;>
    simp_all [rankOneVertex,U03Aux.grp_one,rank_one_neg Q i hi,F44.Orth.xv_neg]

theorem rank_one_reflection_action (i : Q.B) (hi : ∀ j, j = i) (p : Bool × Bool) :
    pieceT Q (some F) 1 1 (rankOneVertex Q i p) =
      rankOneVertex Q i (swappedRightVertex (Q.chi.colour i == jColour F) p) := by
  classical
  have hp : ¬ colourNegative Q.chi.colour (jColour F) (simpleRoot i) := by
    rintro ⟨k,_,he⟩
    exact U09pAux.simple_ne_neg Q i k he
  have hn : colourNegative Q.chi.colour (jColour F) (-simpleRoot i) ↔ Q.chi.colour i = jColour F := by
    constructor
    · rintro ⟨k,hk,_⟩
      rwa [hi k] at hk
    · exact fun h => ⟨i,h,rfl⟩
  rw [action_formula Q F 1 _ ((rank_one_vertices Q i hi _).2 ⟨p,rfl⟩)]
  obtain ⟨n,s⟩ := p
  have hr := rank_one_prod Q i hi (!(jColour F))
  have flip (x : Q.B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) x = -x :=
    rank_one_neg Q i hi x
  cases hcol : Q.chi.colour i <;> cases hc : jColour F <;> cases n <;> cases s <;>
    simp_all [restrictedAction,rankOneVertex,swappedRightVertex,F44.Orth.xv_neg,grp,
      F16.Glue.geometricRepresentation_one_apply,flip]

theorem rank_one_sheet_coordinate (i : Q.B) (hi : ∀ j, j = i) (p : Bool × Bool) (s : Bool) :
    (rankOneVertex Q i p).pt = grp Q (if s then Q.cs.simple i else 1) (xv Q.chi (rankOneVertex Q i p).root)
      ↔ p.2 = s := by
  obtain ⟨n,l⟩ := p
  change _ = (rankOneVertex Q i (n,s)).pt ↔ l = s
  refine ⟨fun h => congrArg Prod.snd ((rank_one_coordinate_injective Q i hi)
    (show rankOneVertex Q i (n,l) = rankOneVertex Q i (n,s) from F58.ProjApi.cpfvtx_eq rfl h)),?_⟩
  rintro rfl
  rfl

theorem rank_one_xv (i : Q.B) (hi : ∀ j, j = i) (a : Q.B →₀ ℝ) :
    xv Q.chi a = (1/2 : ℝ) • a := by
  have hcox : Q.chi.prod true * Q.chi.prod false = Q.cs.simple i := by
    rw [rank_one_prod Q i hi true,rank_one_prod Q i hi false]
    cases Q.chi.colour i <;> simp
  have h := (F16.one_sub_cox_bijective Q.cs Q.chi).2 a
  change xv Q.chi a - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) = a at h
  rw [hcox,rank_one_neg Q i hi] at h
  ext j
  have h' := congrArg (fun x : Q.B →₀ ℝ => x j) h
  change (xv Q.chi a) j - -(xv Q.chi a) j = a j at h'
  change (xv Q.chi a) j = (1/2:ℝ) * a j
  linarith

theorem rank_one_rename (C : CoxFactor) (i : Q.B) (hi : ∀ j, j = i) (f : Q.B ≃ C.B) (p : Bool × Bool) :
    CPFVtx.mk (Finsupp.mapDomain f (rankOneVertex Q i p).root) (Finsupp.mapDomain f (rankOneVertex Q i p).pt) =
      rankOneVertex C (f i) p := by
  have hc (k : C.B) : k = f i := by obtain ⟨k,rfl⟩ := f.surjective k; rw [hi k]
  have hroot : Finsupp.mapDomain f (simpleRoot i : Q.B →₀ ℝ) = simpleRoot (f i) :=
    (F58.XjApi.simpleRoot_mapDomain f i).symm
  have hmapneg (v : Q.B →₀ ℝ) : Finsupp.mapDomain f (-v) = -Finsupp.mapDomain f v :=
    map_neg (Finsupp.lmapDomain ℝ ℝ f) v
  have hmapmul (c : ℝ) (v : Q.B →₀ ℝ) : Finsupp.mapDomain f (c • v) = c • Finsupp.mapDomain f v :=
    map_smul (Finsupp.lmapDomain ℝ ℝ f) c v
  obtain ⟨n,s⟩ := p
  cases n <;> cases s <;> apply F58.ProjApi.cpfvtx_eq <;>
    simp [rankOneVertex,U03Aux.grp_one,rank_one_neg Q i hi,rank_one_neg C (f i) hc,rank_one_xv Q i hi,
      rank_one_xv C (f i) hc,hmapmul,hmapneg,hroot]

theorem normalized_nfree_of_identity (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (w : Q.G)
    (hn : IsNF Q L (twistedConj Q u δ hδ w) δ)
    (h : ∀ a : AtomOf (CPFVtx Q.B), {a} ∈ piece Q (some F) u δ → InSheet Q 1 {a} → ¬ IsNAtom Q F a) :
    Ablk Q F (twistedConj Q u δ hδ w) δ L w = ∅ := by
  classical
  let v := twistedConj Q u δ hδ w
  let A := Ablk Q F v δ L w
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hsub : {a} ⊆ A := Finset.singleton_subset_iff.mpr ha
  have hf := (U04Aux.piece_complex Q F v δ).2 _ (negative_face Q F v δ L w hδ h2 hn) {a} hsub
  have hs : InSheet Q w {a} := fun t ht => base_sheet Q F v δ L w hδ h2 hn t (hsub ht)
  let d := F43.Shared.amap (act Q.cs w⁻¹) a
  have hm : U04Aux.moveFace Q w⁻¹ {a} = {d} := Finset.image_singleton _ _
  have he : twistedConj Q v δ hδ w⁻¹ = u := by dsimp [v,twistedConj]; rw [map_inv]; group
  have hp := move_member Q F v δ hδ w⁻¹ hf
  rw [hm,he] at hp
  have hs' := (U04Aux.moveFace_sheet Q w⁻¹ w {a}).2 hs
  rw [hm,inv_mul_cancel] at hs'
  exact h d hp hs' ((U04Aux.moveAtom_negative Q F w⁻¹ a).2 (Finset.mem_filter.mp ha).2)

theorem stable_block_at_projection (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (w : Q.G)
    (q : Q.B →₀ ℝ) (hw : vec Q w q ∈ F8.closedChamber Q.M)
    (hst : ∀ g, vec Q g (vec Q w q) = vec Q w q ↔ g ∈ parabolic Q.cs ↑L)
    (hn : IsNF Q L (twistedConj Q u δ hδ w) δ)
    (hN : ∀ a : AtomOf (CPFVtx Q.B), {a} ∈ piece Q (some F) u δ → InSheet Q 1 {a} → ¬ IsNAtom Q F a)
    :
    ∃ (t : Q.G → ℕ) (a : Q.G), IsBlockOrder Q L t ∧ IsBlockMin Q L w a ∧
      Ablk Q F (twistedConj Q u δ hδ w) δ L w = ∅ ∧
      ∀ s, U04Aux.moveFace Q w s ∈ Ublk Q F (twistedConj Q u δ hδ w) δ L w \
          Oblk Q F (twistedConj Q u δ hδ w) δ L t w ↔
        (s ∈ piece Q (some F) u δ ∧ ∃ g, vec Q g q = q ∧ InSheet Q g s) ∧
          maximalFor Q (vec Q (cw Q)⁻¹ q) (faceRoots s) := by
  obtain ⟨t,ht⟩ := U03Aux.blockOrder_exists Q L
  obtain ⟨a,ha⟩ := U03Aux.blockMin_exists Q L w
  exact ⟨t,a,ht,ha,normalized_nfree_of_identity Q F u δ L hδ h2 w hn hN,
    moved_new_faces_iff Q F u δ L t hδ w q hw hst ht⟩

def HasOrbitBlockChart {V W : Type} [LinearOrder V] [LinearOrder W] (F : Refl) (n : ℕ)
    (Z : Finset (Finset V)) (U O : Finset (Finset W)) (m : V → W) : Prop :=
  ∃ (r : ℕ) (B : Fin r → OrbitBlock F n) (f : (Σₗ j, orbitVertex (B j)) → V),
    let K := joinF (fun j => orbitMember (B j))
    let N := joinF (fun j => orbitUpper (B j) \ orbitOld (B j))
    Set.BijOn f (↑(verts K)) (↑(verts Z)) ∧ (∀ t ⊆ verts K, t ∈ K ↔ t.image f ∈ Z) ∧
      ∀ t ⊆ verts K, t ∈ N ↔ (t.image f).image m ∈ U \ O

theorem from_product_orbit_chart {V W : Type} [LinearOrder V] [LinearOrder W] {F : Refl} {n : ℕ}
    {Y U O : Finset (Finset W)} {Z : Finset (Finset V)} {m : V → W}
    (hY : IsComplex Y) (hu : U ⊆ Y) (hb : Set.BijOn m (↑(verts Z)) (↑(verts Y)))
    (hm : ∀ t ⊆ verts Z, t ∈ Z ↔ t.image m ∈ Y) (H : HasOrbitBlockChart F n Z U O m) :
    ∃ (r : ℕ) (B : Fin r → OrbitBlock F n), dim Y = (∑ j, (orbitDegree (B j) + 1)) - 1 ∧
      ∀ i : ℤ, Nonempty (relHomology U O i ≃ₗ[ℤ] homology (joinF (fun j => orbitUpper (B j) \ orbitOld (B j))) i) := by
  classical
  apply from_orbit_chart Y U O hY hu
  obtain ⟨r,B,f,hf,hK,hnew⟩ := H
  refine ⟨r,B,m ∘ f,hb.comp hf,fun t ht => ?_,fun t ht => ?_⟩
  · have hs : t.image f ⊆ verts Z := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact hf.mapsTo (ht hy)
    simpa only [Finset.image_image] using (hK t ht).trans (hm _ hs)
  · simpa only [Finset.image_image] using hnew t ht

/-- The stable component of a contributing parabolic presentation supplies a
normal-form N-free irreducible block and the criterion for each of its new faces. -/
theorem stable_orbit_block (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ)
    (ho : IsBlockOrder Q L tb) {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
    (cs : CoxeterSystem N G) (χ : Bicolouring cs) (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
    (e : D → Q.B) (he : Function.Injective e) (hr : ∀ i, i ∉ negativeTypes Q F u δ L b ↔ ∃ j, e j = i)
    (hM : ∀ i k, N i k = Q.M (e i) (e k)) (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) (hin : Function.Injective ι)
    (de : Equiv.Perm D) (hde : ∀ i, e (de i) = δ (e i)) (π : Equiv.Perm (Fin P.r))
    (f : ∀ j, (P.Q j).B ≃ (P.Q (π j)).B) (hf : ∀ j i, P.e _ (f j i) = de (P.e j i))
    (vs : ∀ j, (P.Q j).G)
    (hv : b⁻¹ * u * U17Aux.dGrp Q δ hδ b = twistWord Q F u δ L b * ι (pelt P vs) * (twistWord Q F u δ L b)⁻¹)
    (E : Q.B →₀ ℝ) (hfix : pLin Q u δ E = E) (hE : ∀ g, grp Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (j : Fin P.r) (hj : π j = j) (q : (P.Q j).B →₀ ℝ)
    (hq : ∀ i, form Q (simpleRoot (e (P.e j i))) (grp Q (b*twistWord Q F u δ L b)⁻¹ E) =
      form (P.Q j) (simpleRoot i) q) :
    let C := P.Q j
    ∃ (d : Equiv.Perm C.B) (hd : IsColDiag C d) (w : C.G) (S : Finset C.B) (t : C.G → ℕ) (z : C.G),
      let v := twistedConj C (vs j) d hd w
      d*d = 1 ∧ IsNF C S v d ∧ IsBlockOrder C S t ∧ IsBlockMin C S w z ∧
        Ablk C F v d S w = ∅ ∧ (∀ i, P.e j (d i) = de (P.e j i)) ∧
        (∀ x, productAction F P π f vs (F18.PieceFix.pfib P j x) = F18.PieceFix.pfib P j (pieceT C (some F) (vs j) d x)) ∧
        ∀ s, U04Aux.moveFace C w s ∈ Ublk C F v d S w \ Oblk C F v d S t w ↔
          (s ∈ piece C (some F) (vs j) d ∧ ∃ g, vec C g q = q ∧ InSheet C g s) ∧
            maximalFor C (vec C (cw C)⁻¹ q) (faceRoots s) := by
  classical
  intro C
  let s := b * twistWord Q F u δ L b
  let Y := orbitC (cpf cs χ) (fun x => restrictedAction cs χ (pelt P vs) (jColour F) (dact de x))
  have hid (a) : de (de a) = a := he (by rw [hde,hde,U18Aux.perm_inv_apply δ h2])
  have hmd (i k) : N (de i) (de k) = N i k := (hM _ _).trans (by rw [hde,hde,hδ.1,hM])
  have hcd (i) : χ.colour (de i) = χ.colour i := (hc _).trans (by rw [hde,hδ.2,hc])
  obtain ⟨d,hfd,hact⟩ := fixed_fibre_action F P de π f hf vs j hj
  obtain ⟨hd,hdd⟩ := stable_component_diagram P hP de hid hmd hcd j d hfd
  have hphi := component_action_chart F P hP de π f hf vs hmd hcd
  have hN := identity_link_nfree Q F u δ L tb b cs χ e he hr hM hc ι hi de hde hδ h2 hn ho hin _ hv
  have hN' := stable_identity_nfree F P hP (productAction F P π f vs) Y hphi.1.mapsTo hN j (vs j) d (fun x _ => hact x)
  have hh := chart_conjugacy Q F u δ L b hδ h2 _ hv
  have H := stable_component_intertwines Q u δ P hP e hM ι hi hδ s vs hh j d
    (fun i => (congrArg e (hfd i)).trans (hde (P.e j i)))
  have hm (a k) : C.M a k = Q.M ((e ∘ P.e j) a) ((e ∘ P.e j) k) := (hP.mat j a k).trans (hM _ _)
  have hg (i : C.B) : (ι.comp (P.iota j)) (C.cs.simple i) = Q.cs.simple ((e ∘ P.e j) i) := by
    change ι (P.iota j _) = _
    rw [hP.gen,hi]; rfl
  obtain ⟨a,S,hw,hs,hnf⟩ := stable_nf_at_sheet Q u δ L hδ hn C d hd hdd (vs j) s (e ∘ P.e j)
    (he.comp (hP.e_inj j)) hm (ι.comp (P.iota j)) hg H E hfix hE q (fun i => (hq i).symm)
  have hnv : IsNF C S (twistedConj C (vs j) d hd a⁻¹) d := by
    simpa only [twistedConj,map_inv,inv_inv] using hnf
  obtain ⟨t,z,ht,hz,hempty,hnew⟩ := stable_block_at_projection C F (vs j) d S hd hdd a⁻¹ q hw hs hnv hN'
  exact ⟨d,hd,a⁻¹,S,t,z,hdd,hnv,ht,hz,hempty,hfd,hact,hnew⟩

section TwoEndChart

variable {D G : Type} [Group G] (P : ParaPres D G) (j k : Fin P.r) (hjk : j ≠ k)
  (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)

noncomputable def twoEndVertex (x : Bool × (Bool × Bool)) : PVtx P :=
  if x.1 then toLex ⟨k,rankOneVertex (P.Q k) q x.2⟩ else toLex ⟨j,rankOneVertex (P.Q j) p x.2⟩

include hjk hp hq in
theorem twoEndVertex_injective : Function.Injective (twoEndVertex P j k p q) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  have ht := congrArg (fun z : PVtx P => (ofLex z).1) h
  cases b <;> cases c
  · have hv := eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg ofLex h)).2)
    exact congrArg (Prod.mk false) (rank_one_coordinate_injective (P.Q j) p hp hv)
  · exact (hjk ht).elim
  · exact (hjk ht.symm).elim
  · have hv := eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg ofLex h)).2)
    exact congrArg (Prod.mk true) (rank_one_coordinate_injective (P.Q k) q hq hv)

def side (s : Finset (Bool × (Bool × Bool))) (b : Bool) :=
  (s.filter (fun x => x.1 = b)).image Prod.snd

theorem mem_side (s : Finset (Bool × (Bool × Bool))) (b : Bool) (x : Bool × Bool) :
    x ∈ side s b ↔ (b,x) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨b',x'⟩,hh,he⟩ := Finset.mem_image.mp h
    obtain ⟨hh,hb⟩ := Finset.mem_filter.mp hh
    change b' = b at hb
    change x' = x at he
    rwa [hb,he] at hh
  · intro h
    exact Finset.mem_image.mpr ⟨(b,x),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem side_card (s : Finset (Bool × (Bool × Bool))) :
    s ∈ swappedRawFaces ↔ ∀ b, (side s b).card ≤ 1 := by
  rw [swapped_faces_iff]
  constructor
  · intro h b
    exact Finset.card_le_one.mpr (fun x hx y hy => congrArg Prod.snd
      (h _ ((mem_side s b x).1 hx) _ ((mem_side s b y).1 hy) rfl))
  · rintro h ⟨b,x⟩ hx ⟨c,y⟩ hy hc
    change b=c at hc
    subst c
    rw [Finset.card_le_one.mp (h b) x ((mem_side _ _ _).2 hx) y ((mem_side _ _ _).2 hy)]

include hjk hp hq in
theorem two_end_cpf_faces (s : Finset (Bool × (Bool × Bool))) :
    s ∈ swappedRawFaces ↔ s.image (twoEndVertex P j k p q) ∈ cpfP P := by
  classical
  let f := twoEndVertex P j k p q
  let A := (side s false).image (rankOneVertex (P.Q j) p)
  let B := (side s true).image (rankOneVertex (P.Q k) q)
  have hA (x) : (toLex ⟨j,x⟩ : PVtx P) ∈ s.image f ↔ x ∈ A := by
    constructor
    · intro h
      obtain ⟨⟨b,y⟩,hy,he⟩ := Finset.mem_image.mp h
      cases b
      · exact Finset.mem_image.mpr ⟨y,(mem_side _ _ _).2 hy,eq_of_heq (Sigma.mk.inj_iff.mp (congrArg ofLex he)).2⟩
      · exact (hjk (congrArg (fun z : PVtx P => (ofLex z).1) he).symm).elim
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem f ((mem_side _ _ _).1 hy)
  have hB (x) : (toLex ⟨k,x⟩ : PVtx P) ∈ s.image f ↔ x ∈ B := by
    constructor
    · intro h
      obtain ⟨⟨b,y⟩,hy,he⟩ := Finset.mem_image.mp h
      cases b
      · exact (hjk (congrArg (fun z : PVtx P => (ofLex z).1) he)).elim
      · exact Finset.mem_image.mpr ⟨y,(mem_side _ _ _).2 hy,eq_of_heq (Sigma.mk.inj_iff.mp (congrArg ofLex he)).2⟩
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem f ((mem_side _ _ _).1 hy)
  rw [side_card]
  change _ ↔ s.image f ∈ joinF (fun i => cpf (P.Q i).cs (P.Q i).chi)
  rw [F18.mem_joinF_iff]
  constructor
  · intro h i
    by_cases hij : i = j
    · subst i
      exact ⟨A,(rank_one_faces _ p hp _).2 ⟨Finset.card_image_le.trans (h false),
        fun _ hx => by obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hx; exact ⟨y,hy⟩⟩,hA⟩
    by_cases hik : i = k
    · subst i
      exact ⟨B,(rank_one_faces _ q hq _).2 ⟨Finset.card_image_le.trans (h true),
        fun _ hx => by obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hx; exact ⟨y,hy⟩⟩,hB⟩
    refine ⟨∅,(F16.cpf_isComplex _ _).1,fun x => ?_⟩
    constructor
    · intro h'
      obtain ⟨⟨b,y⟩,_,he⟩ := Finset.mem_image.mp h'
      have ht := congrArg (fun z : PVtx P => (ofLex z).1) he
      cases b
      · exact (hij ht.symm).elim
      · exact (hik ht.symm).elim
    · exact fun h' => (Finset.notMem_empty _ h').elim
  · intro h b
    cases b
    · obtain ⟨t,ht,he⟩ := h j
      have hAt : A = t := Finset.ext (fun x => (hA x).symm.trans (he x))
      have hcard := ((rank_one_faces _ p hp _).1 ht).1
      rwa [← hAt,show A.card = _ from Finset.card_image_of_injective _ (rank_one_coordinate_injective _ p hp)] at hcard
    · obtain ⟨t,ht,he⟩ := h k
      have hBt : B = t := Finset.ext (fun x => (hB x).symm.trans (he x))
      have hcard := ((rank_one_faces _ q hq _).1 ht).1
      rwa [← hBt,show B.card = _ from Finset.card_image_of_injective _ (rank_one_coordinate_injective _ q hq)] at hcard

end TwoEndChart

section RankOneProductAction

variable {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
  (f : ∀ j, (P.Q j).B ≃ (P.Q (π j)).B) (vs : ∀ j, (P.Q j).G)

theorem act_rank_one_tag (j : Fin P.r) (i : (P.Q j).B) (hi : ∀ a, a = i)
    (hv : vs (π j) = 1) (x : Bool × Bool) :
    productAction F P π f vs (toLex ⟨j,rankOneVertex (P.Q j) i x⟩) =
      toLex ⟨π j,rankOneVertex (P.Q (π j)) (f j i)
        (swappedRightVertex ((P.Q (π j)).chi.colour (f j i) == jColour F) x)⟩ := by
  have hq (b : (P.Q (π j)).B) : b = f j i := by obtain ⟨b,rfl⟩ := (f j).surjective b; rw [hi b]
  have hh := rank_one_rename (P.Q j) (P.Q (π j)) i hi (f j) x
  apply congrArg (fun a => toLex (⟨π j,a⟩ : Σ l, CPFVtx (P.Q l).B))
  change pieceT (P.Q (π j)) _ (vs (π j)) 1 _ = _
  rw [hv]
  change pieceT (P.Q (π j)) (some F) 1 1 (CPFVtx.mk _ _) = _
  exact (congrArg (pieceT (P.Q (π j)) (some F) 1 1) hh).trans (rank_one_reflection_action _ F _ hq x)

theorem two_end_action (j k : Fin P.r) (h1 : π j = k) (h2 : π k = j)
    (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)
    (hvj : vs j = 1) (hvk : vs k = 1) (hcol : (P.Q j).chi.colour p = (P.Q k).chi.colour q)
    (x : Bool × (Bool × Bool)) :
    productAction F P π f vs (twoEndVertex P j k p q x) = twoEndVertex P j k p q
      (swappedAction ((P.Q j).chi.colour p == jColour F) x) := by
  have step (a b : Fin P.r) (h : π a = b) (i : (P.Q a).B) (l : (P.Q b).B)
      (hi : ∀ v, v = i) (hl : ∀ v, v = l) (hv : vs b = 1) (y : Bool × Bool) :
      productAction F P π f vs (toLex ⟨a,rankOneVertex (P.Q a) i y⟩) =
        toLex ⟨b,rankOneVertex (P.Q b) l (swappedRightVertex ((P.Q b).chi.colour l == jColour F) y)⟩ := by
    subst b
    simpa only [hl (f a i)] using act_rank_one_tag F P π f vs a i hi hv y
  obtain ⟨b,y⟩ := x
  cases b
  · exact (step j k h1 p q hp hq hvk y).trans (by rw [hcol]; rfl)
  · exact step k j h2 q p hq hp hvj y

end RankOneProductAction

theorem two_end_atoms {D G : Type} [Group G] (P : ParaPres D G) (j k : Fin P.r) (hjk : j ≠ k)
    (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)
    (T : PVtx P → PVtx P) (c : Bool) (hT : ∀ x,
      T (twoEndVertex P j k p q x) = twoEndVertex P j k p q (swappedAction c x)) (s : Finset (Bool × (Bool × Bool))) :
    s.image (twoEndVertex P j k p q) ∈ atoms (cpfP P) T ↔ ∃ x, s = (swappedAtom c x).val := by
  classical
  let e : (Bool × (Bool × Bool)) ↪ PVtx P := ⟨twoEndVertex P j k p q,twoEndVertex_injective P j k hjk p q hp hq⟩
  have hv (x : Bool × (Bool × Bool)) : x ∈ verts swappedRawFaces := (F11.Iso.mem_verts _ _).2
    ((swapped_faces_iff _).2 (by intro v hv y hy _; exact (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hy).symm))
  have hh (t : Finset (Bool × (Bool × Bool))) : t.map e ∈ cpfP P ↔ t ∈ swappedRawFaces := by
    rw [Finset.map_eq_image]; exact (two_end_cpf_faces P j k hjk p q hp hq t).symm
  rw [← swapped_atoms_iff]
  have h := F18.JoinApi.map_mem_atoms_iff swappedRawFaces (swappedAction c) (cpfP P) T e
    (by first | exact hh | exact fun t => (hh t).symm | exact fun t _ => hh t | exact fun t _ => (hh t).symm)
    (fun x _ => hT x) (show s ⊆ verts swappedRawFaces from fun x _ => hv x)
  rw [Finset.map_eq_image] at h; exact h

/-- Assemble the vertex charts on the component orbits. The old-face condition
is imposed on the single union of their images, so ties may be arbitrary. -/
theorem chart_of_orbit_restrictions {V W : Type} [LinearOrder V] [LinearOrder W]
    (F : Refl) (n : ℕ) (Z : Finset (Finset V)) (U O : Finset (Finset W)) (m : V → W)
    (r : ℕ) (B : Fin r → OrbitBlock F n) (tag : V → Fin r) (f : ∀ j, orbitVertex (B j) → V)
    (hbij : ∀ j, Set.BijOn (f j) (↑(verts (orbitMember (B j)))) {v | v ∈ verts Z ∧ tag v = j})
    (hlocal : ∀ t : ∀ j, Finset (orbitVertex (B j)), (∀ j, t j ⊆ verts (orbitMember (B j))) →
      let s := Finset.univ.biUnion (fun j => (t j).image (f j))
      ((∀ j, t j ∈ orbitMember (B j)) ↔ s ∈ Z) ∧
        ((∀ j, t j ∈ orbitUpper (B j) \ orbitOld (B j)) ↔ s.image m ∈ U \ O)) :
    HasOrbitBlockChart F n Z U O m := by
  classical
  let K (j : Fin r) := orbitMember (B j)
  have hk (j) : IsComplex (K j) := (orbit_member_data (B j)).1
  let g (p : Σₗ j, orbitVertex (B j)) := f (ofLex p).1 (ofLex p).2
  have H {t : Finset (Σₗ j, orbitVertex (B j))} (ht : t ⊆ verts (joinF K)) :
      ∃ s : ∀ j, Finset (orbitVertex (B j)), (∀ j, s j ⊆ verts (K j)) ∧
        (∀ A : ∀ j, Finset (Finset (orbitVertex (B j))), t ∈ joinF A ↔ ∀ j, s j ∈ A j) ∧
        t.image g = Finset.univ.biUnion (fun j => (s j).image (f j)) := by
    let s (j : Fin r) := (verts (K j)).filter (fun x => (toLex ⟨j,x⟩ : Σₗ j, orbitVertex (B j)) ∈ t)
    have hm (j) (x : orbitVertex (B j)) : x ∈ s j ↔ (toLex ⟨j,x⟩ : Σₗ j, orbitVertex (B j)) ∈ t :=
      ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(F18.mem_verts_joinF K hk j x).1 (ht h),h⟩⟩
    refine ⟨s,fun j => Finset.filter_subset _ _,fun A => ?_,?_⟩
    · rw [F18.mem_joinF_iff]
      constructor
      · intro h j
        obtain ⟨a,ha,he⟩ := h j
        rwa [show s j = a from Finset.ext fun x => (hm j x).trans (he x)]
      · exact fun h j => ⟨s j,h j,fun x => (hm j x).symm⟩
    · ext v
      constructor
      · intro h
        obtain ⟨⟨j,x⟩,hx,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image_of_mem _ ((hm j x).2 hx)⟩
      · intro h
        obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image_of_mem g ((hm j a).1 ha)
  refine ⟨r,B,g,?_,fun t ht => ?_,fun t ht => ?_⟩
  · refine ⟨?_,?_,?_⟩
    · rintro ⟨j,x⟩ hx
      exact ((hbij j).mapsTo ((F18.mem_verts_joinF K hk j x).1 hx)).1
    · rintro ⟨j,x⟩ hx ⟨k,y⟩ hy he
      have hx' := (F18.mem_verts_joinF K hk j x).1 hx
      have hy' := (F18.mem_verts_joinF K hk k y).1 hy
      have hjk : j = k := ((hbij j).mapsTo hx').2.symm.trans ((congrArg tag he).trans ((hbij k).mapsTo hy').2)
      subst k
      obtain rfl := (hbij j).injOn hx' hy' he
      rfl
    · intro v hv
      obtain ⟨a,ha,hv'⟩ := (hbij (tag v)).surjOn (show v ∈ {v' | v' ∈ verts Z ∧ tag v' = tag v} from ⟨hv,rfl⟩)
      exact ⟨toLex ⟨tag v,a⟩,(F18.mem_verts_joinF K hk _ _).2 ha,hv'⟩
  · obtain ⟨s,hs,hmem,he⟩ := H ht
    rw [hmem,he]
    exact (hlocal s hs).1
  · obtain ⟨s,hs,hmem,he⟩ := H ht
    rw [hmem,he]
    exact (hlocal s hs).2

theorem neg_eq_self_zero (x : Q.B →₀ ℝ) (h : -x = x) : x = 0 := by
  ext i
  have hh := congrArg (fun v : Q.B →₀ ℝ => v i) h
  change -(x i) = x i at hh
  change x i = 0
  linarith

theorem rank_one_maximal (i : Q.B) (hi : ∀ j, j = i) (y : Q.B →₀ ℝ) (rs : Finset (Q.B →₀ ℝ))
    (hr : ∀ r ∈ rs, r ∈ aPos Q.cs) :
    maximalFor Q y rs ↔ rs.Nonempty ∨ 0 ≤ y i := by
  classical
  constructor
  · intro h
    by_cases hn : rs.Nonempty
    · exact Or.inl hn
    have hg : fixesRoots Q (Q.cs.simple i) rs := fun r h => (hn ⟨r,h⟩).elim
    have hh := h _ hg i
    change (grp Q (Q.cs.simple i) y) i ≤ y i at hh
    rw [rank_one_neg Q i hi] at hh
    change -(y i) ≤ y i at hh
    exact Or.inr (by linarith)
  · intro h g hg j
    rcases rank_one_group Q i hi g with rfl | rfl
    · change (grp Q 1 y) j ≤ y j
      rw [U03Aux.grp_one]
    · rcases h with ⟨r,hr'⟩ | h
      · have ha := hg r hr'
        change grp Q (Q.cs.simple i) (lam Q r) = lam Q r at ha
        rw [rank_one_neg Q i hi] at ha
        have hz := neg_eq_self_zero Q _ ha
        have he : xv Q.chi r = 0 := by
          have hh := congrArg (grp Q (cw Q)⁻¹) hz
          change grp Q (cw Q)⁻¹ (grp Q (cw Q) _) = grp Q (cw Q)⁻¹ 0 at hh
          rwa [← U03Aux.grp_mul,inv_mul_cancel,U03Aux.grp_one,map_zero] at hh
        exact (U01Aux.xv_ne_zero_of_mem_aPos Q (hr r hr') he).elim
      · change (grp Q (Q.cs.simple i) y) j ≤ y j
        rw [hi j,rank_one_neg Q i hi]
        change -(y i) ≤ y i
        linarith

def toggleSheet (b : Bool) (p : Bool × Bool) : Bool × Bool := (p.1, if b then !p.2 else p.2)

theorem rank_one_translate (i : Q.B) (hi : ∀ j, j = i) (b : Bool) (p : Bool × Bool) :
    act Q.cs (if b then Q.cs.simple i else 1) (rankOneVertex Q i p) = rankOneVertex Q i (toggleSheet b p) := by
  obtain ⟨n,s⟩ := p
  cases b <;> cases s <;> apply F58.ProjApi.cpfvtx_eq
  all_goals first | rfl | change grp Q _ (grp Q _ _) = grp Q _ _
  all_goals simp [toggleSheet,U03Aux.grp_one,rank_one_neg Q i hi]

theorem restricted_group_action (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 x = act Q.cs u (pieceT Q (some F) 1 1 x) := by
  rw [action_formula Q F u x hx,action_formula Q F 1 x hx]
  unfold restrictedAction
  split <;> apply F58.ProjApi.cpfvtx_eq <;> simp [act]

theorem rank_one_twisted_reflection (i : Q.B) (hi : ∀ j, j = i) (b : Bool) (p : Bool × Bool) :
    pieceT Q (some F) (if b then Q.cs.simple i else 1) 1 (rankOneVertex Q i p) =
      rankOneVertex Q i (toggleSheet b (swappedRightVertex (Q.chi.colour i == jColour F) p)) := by
  rw [restricted_group_action Q F _ _ ((rank_one_vertices Q i hi _).2 ⟨p,rfl⟩),rank_one_reflection_action Q F i hi,
    rank_one_translate Q i hi]

def gaugeEnd (c : Bool) (p : Bool × (Bool × Bool)) : Bool × (Bool × Bool) :=
  (p.1,toggleSheet (p.1 && c) p.2)

def signedSwap (j l r : Bool) (p : Bool × (Bool × Bool)) : Bool × (Bool × Bool) :=
  (!p.1,toggleSheet (if p.1 then l else r) (swappedRightVertex j p.2))

theorem gauge_twice (c : Bool) (p : Bool × (Bool × Bool)) : gaugeEnd c (gaugeEnd c p) = p := by
  obtain ⟨a,n,s⟩ := p
  cases c <;> cases a <;> cases n <;> cases s <;> rfl

theorem signed_same (j c : Bool) (p : Bool × (Bool × Bool)) :
    signedSwap j c c (gaugeEnd c p) = gaugeEnd c (swappedAction j p) := by
  obtain ⟨a,n,s⟩ := p
  cases j <;> cases c <;> cases a <;> cases n <;> cases s <;> rfl

theorem signed_opposite_no_atoms (j l r : Bool) (h : l ≠ r) :
    atoms swappedRawFaces (signedSwap j l r) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hf,⟨x,hx⟩,hs,_⟩ := (all_atom_conditions _ _ _).1 ha
  let T := signedSwap j l r
  have ht {p} (hp : p ∈ a) : T p ∈ a := hs ▸ Finset.mem_image_of_mem T hp
  have he := (swapped_faces_iff _).1 hf _ (ht (ht hx)) _ hx (by exact Bool.not_not _)
  obtain ⟨b,n,s⟩ := x
  cases j <;> cases l <;> cases r <;> cases b <;> cases n <;> cases s <;> contradiction

theorem gauge_faces (c : Bool) (t : Finset (Bool × (Bool × Bool))) :
    t.image (gaugeEnd c) ∈ swappedRawFaces ↔ t ∈ swappedRawFaces := by
  rw [swapped_faces_iff,swapped_faces_iff]
  constructor
  · intro h a ha b hb he
    have hh := congrArg (gaugeEnd c) (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) he)
    simpa only [gauge_twice] using hh
  · intro h a ha b hb he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (gaugeEnd c) (h _ hx _ hy he)

theorem signed_same_atoms (j c : Bool) (t : Finset (Bool × (Bool × Bool))) :
    t.image (gaugeEnd c) ∈ atoms swappedRawFaces (signedSwap j c c) ↔ ∃ x, t = (swappedAtom j x).val := by
  classical
  let e : (Bool × (Bool × Bool)) ↪ (Bool × (Bool × Bool)) := ⟨gaugeEnd c,Function.LeftInverse.injective (gauge_twice c)⟩
  have hv (x : Bool × (Bool × Bool)) : x ∈ verts swappedRawFaces := (F11.Iso.mem_verts _ _).2
    ((swapped_faces_iff _).2 (by intro v hv y hy _; exact (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hy).symm))
  have hh (s : Finset (Bool × (Bool × Bool))) : s.map e ∈ swappedRawFaces ↔ s ∈ swappedRawFaces := by
    rw [Finset.map_eq_image]; exact gauge_faces c s
  rw [← swapped_atoms_iff]
  have H := F18.JoinApi.map_mem_atoms_iff swappedRawFaces (swappedAction j) swappedRawFaces (signedSwap j c c) e
    (by first | exact hh | exact fun s => (hh s).symm | exact fun s _ => hh s | exact fun s _ => (hh s).symm)
    (fun x _ => signed_same j c x) (show t ⊆ verts swappedRawFaces from fun x _ => hv x)
  rw [Finset.map_eq_image] at H; exact H

section SignedPair

variable {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
  (f : ∀ j, (P.Q j).B ≃ (P.Q (π j)).B) (vs : ∀ j, (P.Q j).G)

theorem signed_step (j k : Fin P.r) (h : π j = k) (p : (P.Q j).B) (q : (P.Q k).B)
    (hp : ∀ v, v = p) (hq : ∀ v, v = q) (c : Bool) (hv : vs k = if c then (P.Q k).cs.simple q else 1)
    (y : Bool × Bool) :
    productAction F P π f vs (toLex ⟨j,rankOneVertex (P.Q j) p y⟩) =
      toLex ⟨k,rankOneVertex (P.Q k) q (toggleSheet c (swappedRightVertex ((P.Q k).chi.colour q == jColour F) y))⟩ := by
  subst k
  have hh := rank_one_rename (P.Q j) (P.Q (π j)) p hp (f j) y
  have he := hq (f j p)
  rw [he] at hh
  change toLex (⟨π j,pieceT (P.Q (π j)) (some F) (vs (π j)) 1 _⟩ : Σ k, CPFVtx (P.Q k).B) = _
  apply congrArg (fun x => toLex (⟨π j,x⟩ : Σ k, CPFVtx (P.Q k).B))
  change pieceT (P.Q (π j)) (some F) (vs (π j)) 1 (CPFVtx.mk _ _) = _
  rw [hv]
  exact (congrArg (pieceT (P.Q (π j)) (some F) _ 1) hh).trans (rank_one_twisted_reflection _ F q hq c y)

theorem two_end_signed_action (j k : Fin P.r) (h1 : π j = k) (h2 : π k = j)
    (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)
    (hcol : (P.Q j).chi.colour p = (P.Q k).chi.colour q) :
    ∃ l r : Bool, (vs j = if l then (P.Q j).cs.simple p else 1) ∧ (vs k = if r then (P.Q k).cs.simple q else 1) ∧
      ∀ x, productAction F P π f vs (twoEndVertex P j k p q x) = twoEndVertex P j k p q
        (signedSwap ((P.Q j).chi.colour p == jColour F) l r x) := by
  have H (C : CoxFactor) (i : C.B) (h : ∀ a, a = i) (v : C.G) :
      ∃ l : Bool, v = if l then C.cs.simple i else 1 := by
    rcases rank_one_group C i h v with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨l,hl⟩ := H _ p hp (vs j)
  obtain ⟨r,hr⟩ := H _ q hq (vs k)
  refine ⟨l,r,hl,hr,?_⟩
  rintro ⟨b,y⟩
  cases b
  · exact (signed_step F P π f vs j k h1 p q hp hq r hr y).trans (by rw [hcol]; rfl)
  · exact signed_step F P π f vs k j h2 q p hq hp l hl y

end SignedPair

/-- A chart can be assembled using only the chart on each single fibre of the
atom partition and the restrictions of the tests for a new face. -/
theorem chart_of_tagged_blocks {V W : Type} [LinearOrder V] [LinearOrder W]
    (F : Refl) (n : ℕ) (Z : Finset (Finset V)) (U O : Finset (Finset W)) (m : V → W)
    (r : ℕ) (tag : V → Fin r) (test : Fin r → Finset V → Prop)
    (hz : ∀ s ⊆ verts Z, s ∈ Z ↔ ∀ j, s.filter (fun x => tag x = j) ∈ Z)
    (hn : ∀ s ⊆ verts Z, s.image m ∈ U \ O ↔ ∀ j, test j (s.filter (fun x => tag x = j)))
    (hl : ∀ j, ∃ (B : OrbitBlock F n) (f : orbitVertex B → V),
      Set.BijOn f (↑(verts (orbitMember B))) {v | v ∈ verts Z ∧ tag v = j} ∧
      ∀ a ⊆ verts (orbitMember B), (a ∈ orbitMember B ↔ a.image f ∈ Z) ∧
        (a ∈ orbitUpper B \ orbitOld B ↔ test j (a.image f))) :
    HasOrbitBlockChart F n Z U O m := by
  classical
  choose B f hb he using hl
  apply chart_of_orbit_restrictions F n Z U O m r B tag f hb
  intro t ht
  let s := Finset.univ.biUnion (fun j => (t j).image (f j))
  have hv : s ⊆ verts Z := by
    intro x hx
    obtain ⟨j,_,hh⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
    exact ((hb j).mapsTo (ht j hy)).1
  have hcut (j) : s.filter (fun x => tag x = j) = (t j).image (f j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hh,heq⟩ := Finset.mem_filter.mp hx
      obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
      have hkj := ((hb k).mapsTo (ht k hy)).2.symm.trans heq
      rw [← hkj]
      exact Finset.mem_image_of_mem (f k) hy
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image_of_mem _ hy⟩,
        ((hb j).mapsTo (ht j hy)).2⟩
  change ((∀ j, t j ∈ orbitMember (B j)) ↔ s ∈ Z) ∧ _
  refine ⟨?_,?_⟩
  · rw [hz s hv]
    exact forall_congr' (fun j => (he j _ (ht j)).1.trans (by rw [hcut]))
  · change (∀ j, t j ∈ orbitUpper (B j) \ orbitOld (B j)) ↔ s.image m ∈ U \ O
    rw [hn s hv]
    exact forall_congr' (fun j => (he j _ (ht j)).2.trans (by rw [hcut]))

section SheetOrbitAssembly

variable {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
  (T : PVtx P → PVtx P)

def orbitSupported (j : Fin P.r) (a : AtomOf (PVtx P)) : Prop :=
  ∀ x ∈ a.val, (ofLex x).1 = j ∨ (ofLex x).1 = π j

open Classical in
noncomputable def orbitCut (s : Finset (AtomOf (PVtx P))) (j : Fin P.r) :=
  s.filter (orbitSupported P π j)

def componentTest (y : ∀ j, (P.Q j).B →₀ ℝ) (s : Finset (AtomOf (PVtx P))) (j : Fin P.r) : Prop :=
  (∃ g, vec (P.Q j) g (y j) = y j ∧ ∀ x : CPFVtx (P.Q j).B,
    (toLex ⟨j,x⟩ : PVtx P) ∈ s.biUnion AtomOf.val → x.pt = grp (P.Q j) g (xv (P.Q j).chi x.root)) ∧
    maximalFor (P.Q j) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) (fibreRoots P s j)

variable [Fintype D] [Finite G]

theorem componentTest_congr (y : ∀ j, (P.Q j).B →₀ ℝ) (s t : Finset (AtomOf (PVtx P))) (j : Fin P.r)
    (hh : ∀ x : CPFVtx (P.Q j).B, (toLex ⟨j,x⟩ : PVtx P) ∈ s.biUnion AtomOf.val ↔
      (toLex ⟨j,x⟩ : PVtx P) ∈ t.biUnion AtomOf.val) : componentTest P y s j ↔ componentTest P y t j := by
  have he : fibreRoots P s j = fibreRoots P t j := by
    apply Finset.ext
    intro r
    rw [mem_fibreRoots,mem_fibreRoots]
    exact exists_congr (fun x => and_congr_left' (hh x))
  unfold componentTest
  simp only [he,hh]

theorem orbitCut_test (hπ : ∀ j, π (π j) = j) (hT : ∀ x, (ofLex (T x)).1 = π (ofLex x).1)
    (y : ∀ j, (P.Q j).B →₀ ℝ) (s : Finset (AtomOf (PVtx P))) (hs : s ⊆ verts (memberK P T))
    (j k : Fin P.r) (hk : k = j ∨ k = π j) :
    componentTest P y (orbitCut P π s j) k ↔ componentTest P y s k := by
  classical
  apply componentTest_congr
  intro x
  constructor
  · intro h
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨a,(Finset.mem_filter.mp ha).1,hx⟩
  · intro h
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp h
    have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 (hs ha)
    have H := atom_fibre_orbit _ (F18.cpfP_isComplex P) T (fun z => (ofLex z).1) π hπ hT hat hx
    refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,hx⟩
    intro z hz
    have hh : (ofLex z).1 = k ∨ (ofLex z).1 = π k := H z hz
    rcases hk with rfl | rfl
    · exact hh
    · rw [hπ] at hh
      exact hh.symm

def LocalOrbitChart (F : Refl) (n : ℕ) (y : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r) : Prop :=
  let Z := memberK P T
  ∃ (B : OrbitBlock F n) (f : orbitVertex B → AtomOf (PVtx P)),
    Set.BijOn f (↑(verts (orbitMember B))) {a | a ∈ verts Z ∧ orbitSupported P π j a} ∧
    ∀ s ⊆ verts (orbitMember B), (s ∈ orbitMember B ↔ s.image f ∈ Z) ∧
      (s ∈ orbitUpper B \ orbitOld B ↔ s.image f ∈ Z ∧
        componentTest P y (s.image f) j ∧ componentTest P y (s.image f) (π j))

theorem pair_min (hπ : ∀ j, π (π j) = j) (i j : Fin P.r) :
    min i (π i) = min j (π j) ↔ i = j ∨ i = π j := by
  constructor
  · intro h
    rcases le_total i (π i) with hi | hi <;> rcases le_total j (π j) with hj | hj
    · exact Or.inl (by simpa only [min_eq_left hi,min_eq_left hj] using h)
    · exact Or.inr (by simpa only [min_eq_left hi,min_eq_right hj] using h)
    · have hh : π i = j := by simpa only [min_eq_right hi,min_eq_left hj] using h
      exact Or.inr (by rw [← hh,hπ])
    · exact Or.inl (π.injective (by simpa only [min_eq_right hi,min_eq_right hj] using h))
  · rintro (rfl | rfl)
    · rfl
    · rw [hπ,min_comm]

theorem assemble_sheet_orbits {W : Type} [LinearOrder W] (F : Refl) (n : ℕ)
    (y : ∀ j, (P.Q j).B →₀ ℝ) (hπ : ∀ j, π (π j) = j) (hT : ∀ x, (ofLex (T x)).1 = π (ofLex x).1)
    (U O : Finset (Finset W)) (m : AtomOf (PVtx P) → W) (hrep : Nonempty (Fin P.r))
    (hnew : ∀ s ⊆ verts (memberK P T), s.image m ∈ U \ O ↔ s ∈ memberK P T ∧ ∀ j, componentTest P y s j)
    (hloc : ∀ j, j ≤ π j → LocalOrbitChart P π T F n y j) :
    HasOrbitBlockChart F n (memberK P T) U O m := by
  classical
  let I := {j : Fin P.r // j ≤ π j}
  let rep (j : Fin P.r) : I := ⟨min j (π j),by
    rcases le_total j (π j) with h | h
    · simpa only [min_eq_left h] using h
    · simpa only [min_eq_right h,hπ] using h⟩
  let e := Fintype.equivFin I
  let sel (a : AtomOf (PVtx P)) : Fin P.r := if h : a.val.Nonempty then (ofLex h.choose).1 else hrep.some
  let tag (a : AtomOf (PVtx P)) := e (rep (sel a))
  let cut (s : Finset (AtomOf (PVtx P))) (j : Fin P.r) := orbitCut P π s j
  let cond (l : Fin (Fintype.card I)) (t : Finset (AtomOf (PVtx P))) :=
    t ∈ memberK P T ∧ componentTest P y t (e.symm l).val ∧ componentTest P y t (π (e.symm l).val)
  have heq (j : Fin P.r) (a : AtomOf (PVtx P)) (ha : a ∈ verts (memberK P T)) :
      tag a = e (rep j) ↔ orbitSupported P π j a := by
    have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
    have hv := (F16.atoms_spec _ _ _ hat).2.1
    have hspec : sel a = (ofLex hv.choose).1 := dif_pos hv
    change e (rep (sel a)) = e (rep j) ↔ _
    rw [e.injective.eq_iff,Subtype.ext_iff]
    change min (sel a) (π (sel a)) = min j (π j) ↔ _
    rw [pair_min P π hπ,hspec]
    constructor
    · intro h x hx
      have hh := atom_fibre_orbit _ (F18.cpfP_isComplex P) T (fun z => (ofLex z).1) π hπ hT hat hv.choose_spec x hx
      rcases h with h | h <;> rw [h] at hh
      · exact hh
      · rw [hπ] at hh; exact hh.symm
    · exact fun h => h _ hv.choose_spec
  have er (l : Fin (Fintype.card I)) : e (rep (e.symm l).val) = l := by
    have he : rep (e.symm l).val = e.symm l := Subtype.ext (min_eq_left (e.symm l).property)
    rw [he,e.apply_symm_apply]
  have cut_eq (s : Finset (AtomOf (PVtx P))) (hs : s ⊆ verts (memberK P T)) (j : Fin P.r) :
      s.filter (fun a => tag a = e (rep j)) = cut s j := by
    exact Finset.filter_congr (fun a ha => heq j a (hs ha))
  have cut_l (s : Finset (AtomOf (PVtx P))) (hs : s ⊆ verts (memberK P T)) (l : Fin (Fintype.card I)) :
      s.filter (fun a => tag a = l) = cut s (e.symm l).val := by
    simpa only [er] using cut_eq s hs (e.symm l).val
  have hZ (s : Finset (AtomOf (PVtx P))) (hs : s ⊆ verts (memberK P T)) :
      s ∈ memberK P T ↔ ∀ l, s.filter (fun a => tag a = l) ∈ memberK P T := by
    have hh (j) : cut s j = s.filter (fun a => ∀ x ∈ a.val, (ofLex x).1 = j ∨ (ofLex x).1 = π j) := by
      ext a
      simp only [cut,orbitCut,Finset.mem_filter,orbitSupported]
    rw [component_orbit_faces P π hπ T hT s hs]
    constructor
    · intro h l; rw [cut_l s hs l,hh]; exact h _
    · intro h j; have ht := h (e (rep j)); rwa [cut_eq s hs j,hh] at ht
  apply chart_of_tagged_blocks F n _ U O m _ tag cond hZ
  · intro s hs
    rw [hnew _ hs,hZ s hs]
    constructor
    · rintro ⟨hp,ht⟩ l
      refine ⟨hp l,?_,?_⟩
      · rw [cut_l s hs l]; exact (orbitCut_test P π T hπ hT y s hs _ _ (Or.inl rfl)).2 (ht _)
      · rw [cut_l s hs l]; exact (orbitCut_test P π T hπ hT y s hs _ _ (Or.inr rfl)).2 (ht _)
    · intro h
      refine ⟨fun l => (h l).1,fun j => ?_⟩
      let l := e (rep j)
      have hk : j = (e.symm l).val ∨ j = π (e.symm l).val := by
        change j = (e.symm (e (rep j))).val ∨ _
        rw [e.symm_apply_apply]
        rcases le_total j (π j) with h | h
        · exact Or.inl (min_eq_left h).symm
        · exact Or.inr (by change j = π (min j (π j)); rw [min_eq_right h,hπ])
      have he := h l
      dsimp only [cond] at he
      rw [cut_l s hs l] at he
      apply (orbitCut_test P π T hπ hT y s hs _ j hk).1
      rcases hk with h | h
      · exact (congrArg (componentTest P y (cut s (e.symm l).val)) h).mpr he.2.1
      · exact (congrArg (componentTest P y (cut s (e.symm l).val)) h).mpr he.2.2
  · intro l
    obtain ⟨B,f,hb,hf⟩ := hloc (e.symm l).val (e.symm l).property
    refine ⟨B,f,?_,hf⟩
    have hh : {a | a ∈ verts (memberK P T) ∧ orbitSupported P π (e.symm l).val a} =
        {a | a ∈ verts (memberK P T) ∧ tag a = l} := by
      ext a
      change (_ ∧ _) ↔ (_ ∧ _)
      apply and_congr_right
      intro ha
      simpa only [er] using (heq (e.symm l).val a ha).symm
    rwa [← hh]

end SheetOrbitAssembly

theorem raw_union_image {V W : Type} [LinearOrder V] [LinearOrder W] (e : V → W) (s : Finset (AtomOf V)) :
    (s.image (F43.Shared.amap e)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image e := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem e (Finset.mem_biUnion.mpr ⟨b,hb,hx⟩)
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hb,Finset.mem_image_of_mem e hx⟩

theorem supported_orbit_face {V : Type} [LinearOrder V] (X : Finset (Finset V)) (T : V → V)
    (t : Finset (AtomOf V)) (ht : t ⊆ verts (orbitC X T)) :
    t ∈ orbitC X T ↔ t.biUnion AtomOf.val ∈ X := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun hh => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hh⟩⟩
  intro a ha
  exact Finset.mem_map.mpr ⟨a.val,(F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 (ht ha),by cases a; rfl⟩

theorem embedded_orbit_chart {V W : Type} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (hX : IsComplex X) (S : V → V) (T : W → W) (e : V ↪ W)
    (hf : ∀ t, t.map e ∈ Y ↔ t ∈ X) (ha : ∀ x ∈ verts X, T (e x) = e (S x)) :
    let f := F43.Shared.amap e
    Set.BijOn f (↑(verts (orbitC X S))) {a | a ∈ verts (orbitC Y T) ∧ a.val ⊆ (verts X).map e} ∧
    ∀ t ⊆ verts (orbitC X S), t ∈ orbitC X S ↔ t.image f ∈ orbitC Y T := by
  classical
  intro f
  have raw (a : AtomOf V) : (f a).val = a.val.map e := (Finset.map_eq_image _ _).symm
  have H (t : Finset V) (h : t ⊆ verts X) : t.map e ∈ atoms Y T ↔ t ∈ atoms X S :=
    F18.JoinApi.map_mem_atoms_iff X S Y T e (by first | exact hf | exact fun s => (hf s).symm | exact fun s _ => hf s | exact fun s _ => (hf s).symm) ha h
  have hb : Set.BijOn f (↑(verts (orbitC X S))) {a | a ∈ verts (orbitC Y T) ∧ a.val ⊆ (verts X).map e} := by
    refine ⟨?_,?_,?_⟩
    · intro a h
      have hh := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 h
      have hv := F18.JoinApi.face_subset_verts _ hX a.val (F16.atoms_spec _ _ _ hh).1
      refine ⟨(F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 (by rw [raw]; exact (H _ hv).2 hh),?_⟩
      rw [raw]
      exact Finset.map_subset_map.mpr hv
    · intro a _ b _ he
      have hh := congrArg AtomOf.val he
      rw [raw,raw] at hh
      cases a; cases b; exact congrArg AtomOf.mk (Finset.map_injective _ hh)
    · rintro a ⟨hat,hs⟩
      let t := a.val.preimage e e.injective.injOn
      have hm : t.map e = a.val := F18.JoinApi.map_preimage_of_subset e hs
      have ht : t ⊆ verts X := fun x hx => (Finset.mem_map' e).1 (hs (Finset.mem_preimage.mp hx))
      have h : t.map e ∈ atoms Y T := by rw [hm]; exact (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 hat
      refine ⟨⟨t⟩,(F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 ((H _ ht).1 h),?_⟩
      have hh : (f ⟨t⟩).val = a.val := (raw _).trans hm
      cases a; exact congrArg AtomOf.mk hh
  refine ⟨hb,?_⟩
  intro t ht
  have hs : t.image f ⊆ verts (orbitC Y T) := by
    intro c hc; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc; exact (hb.mapsTo (ht ha)).1
  rw [supported_orbit_face _ _ _ ht,supported_orbit_face _ _ _ hs]
  change _ ↔ (t.image (F43.Shared.amap e)).biUnion AtomOf.val ∈ Y
  rw [raw_union_image,← Finset.map_eq_image,hf]

theorem point_move_inverse (w : Q.G) (a : AtomOf (CPFVtx Q.B)) :
    F43.Shared.amap (act Q.cs w⁻¹) (F43.Shared.amap (act Q.cs w) a) = a := by
  cases a with
  | mk t =>
    apply congrArg AtomOf.mk
    change (t.image (act Q.cs w)).image (act Q.cs w⁻¹) = t
    rw [Finset.image_image,show act Q.cs w⁻¹ ∘ act Q.cs w = id from funext fun x => by cases x; simp [act],
      Finset.image_id]

theorem normalized_member_chart (hδ : IsColDiag Q δ) (w : Q.G) :
    let v := twistedConj Q u δ hδ w
    let f := F43.Shared.amap (act Q.cs w⁻¹)
    let X := piece Q (some F) v δ
    let Y := piece Q (some F) u δ
    Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧ (∀ s, s ∈ X ↔ s.image f ∈ Y) ∧
      ∀ s, U04Aux.moveFace Q w (s.image f) = s := by
  classical
  intro v f X Y
  let g := F43.Shared.amap (act Q.cs w)
  have inv (a) : g (f a) = a := by simpa only [inv_inv] using point_move_inverse Q w⁻¹ a
  have hinv (a) : f (g a) = a := point_move_inverse Q w a
  have undo (s : Finset (AtomOf (CPFVtx Q.B))) : U04Aux.moveFace Q w (s.image f) = s := by
    change (s.image f).image g = s
    rw [Finset.image_image,show g ∘ f = id from funext inv,Finset.image_id]
  have hm (s) : s ∈ X ↔ s.image f ∈ Y := by
    have h := move_member_iff Q F u δ hδ w (s.image f)
    rwa [undo] at h
  refine ⟨⟨?_,(Function.LeftInverse.injective inv).injOn,?_⟩,hm,undo⟩
  · intro a ha
    apply (F11.Iso.mem_verts _ _).2
    simpa only [Finset.image_singleton] using (hm {a}).1 ((F11.Iso.mem_verts _ _).1 ha)
  · intro a ha
    refine ⟨g a,(F11.Iso.mem_verts _ _).2 ((hm _).2 ?_),hinv a⟩
    simpa only [Finset.image_singleton,hinv] using (F11.Iso.mem_verts _ _).1 ha

theorem stable_local_chart {D G : Type} [Fintype D] [Group G] [Finite G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (T : PVtx P → PVtx P) (n : ℕ) (y : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r) (hj : π j = j)
    (v : (P.Q j).G) (d : Equiv.Perm (P.Q j).B) (hd : IsColDiag (P.Q j) d) (h2 : d*d = 1)
    (w : (P.Q j).G) (S : Finset (P.Q j).B) (t : (P.Q j).G → ℕ) (z : (P.Q j).G) (hrank : Fintype.card (P.Q j).B ≤ n)
    (hn : IsNF (P.Q j) S (twistedConj (P.Q j) v d hd w) d) (ho : IsBlockOrder (P.Q j) S t)
    (hz : IsBlockMin (P.Q j) S w z) (hA : Ablk (P.Q j) F (twistedConj (P.Q j) v d hd w) d S w = ∅)
    (hT : ∀ x, T (F18.PieceFix.pfib P j x) = F18.PieceFix.pfib P j (pieceT (P.Q j) (some F) v d x))
    (hnew : ∀ s, U04Aux.moveFace (P.Q j) w s ∈ Ublk (P.Q j) F (twistedConj (P.Q j) v d hd w) d S w \
        Oblk (P.Q j) F (twistedConj (P.Q j) v d hd w) d S t w ↔
      (s ∈ piece (P.Q j) (some F) v d ∧ ∃ g, vec (P.Q j) g (y j) = y j ∧ InSheet (P.Q j) g s) ∧
      maximalFor (P.Q j) (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) (faceRoots s)) :
    LocalOrbitChart P π T F n y j := by
  classical
  let C := P.Q j
  let B : StableBlock F n := ⟨C,twistedConj C v d hd w,d,S,t,w,z,hrank,hd,h2,hn,ho,hz,hA⟩
  let X := piece C (some F) v d
  let Z := memberK P T
  let E := F18.PieceFix.pfib P j
  let g := F43.Shared.amap E
  let f := F43.Shared.amap (act C.cs w⁻¹)
  obtain ⟨hm,hfm,undo⟩ := normalized_member_chart C F v d hd w
  have hfaces (a : Finset (CPFVtx C.B)) : a.map E ∈ cpfP P ↔ a ∈ cpf C.cs C.chi := by
    first | exact F18.PieceFix.fib_face_iff P j a | exact (F18.PieceFix.fib_face_iff P j a).symm
  obtain ⟨hb,hf⟩ := embedded_orbit_chart (cpf C.cs C.chi) (cpfP P) (F16.cpf_isComplex _ _) (pieceT C (some F) v d) T
    E hfaces (fun x _ => hT x)
  have htarget : {a | a ∈ verts Z ∧ a.val ⊆ (verts (cpf C.cs C.chi)).map E} =
      {a | a ∈ verts Z ∧ orbitSupported P π j a} := by
    ext a
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro ha
    have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
    have hv := F18.JoinApi.face_subset_verts _ (F18.cpfP_isComplex P) a.val (F16.atoms_spec _ _ _ hat).1
    constructor
    · intro h x hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp (h hx)
      exact Or.inl rfl
    · intro h x hx
      obtain ⟨k,v,rfl⟩ := F49.ProdApi.exists_toLex x
      have he : k = j := (h _ hx).elim id (fun h => h.trans hj)
      subst k
      exact Finset.mem_map_of_mem E ((F18.mem_verts_joinF (fun k => cpf (P.Q k).cs (P.Q k).chi)
        (fun k => F16.cpf_isComplex _ _) j v).1 (hv hx))
  have htest (s : Finset (AtomOf (CPFVtx C.B))) :
      componentTest P y (s.image g) j ↔ (∃ a, vec C a (y j) = y j ∧ InSheet C a s) ∧
        maximalFor C (vec C (cw C)⁻¹ (y j)) (faceRoots s) := by
    have hh (x : CPFVtx C.B) : (toLex ⟨j,x⟩ : PVtx P) ∈ (s.image g).biUnion AtomOf.val ↔ x ∈ s.biUnion AtomOf.val := by
      constructor
      · intro h
        obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
        exact Finset.mem_biUnion.mpr ⟨a,ha,E.injective he ▸ hz⟩
      · intro h
        obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨g a,Finset.mem_image_of_mem g ha,Finset.mem_image_of_mem E hx⟩
    have hr : fibreRoots P (s.image g) j = faceRoots s := by
      ext r
      rw [mem_fibreRoots,mem_faceRoots]
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨a,ha,hx'⟩ := Finset.mem_biUnion.mp ((hh x).1 hx)
        exact ⟨a,ha,x,hx',rfl⟩
      · rintro ⟨a,ha,x,hx,rfl⟩
        exact ⟨x,(hh x).2 (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩),rfl⟩
    unfold componentTest
    rw [hr]
    apply and_congr_left'
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    constructor
    · exact fun h b hb x hx => h x ((hh x).2 (Finset.mem_biUnion.mpr ⟨b,hb,hx⟩))
    · intro h x hx
      obtain ⟨b,hb,hx'⟩ := Finset.mem_biUnion.mp ((hh x).1 hx)
      exact h b hb x hx'
  refine ⟨.stable B,g ∘ f,?_,?_⟩
  · rw [← htarget]
    exact hb.comp hm
  · intro (a : Finset (AtomOf (CPFVtx C.B))) ha
    have hs : a.image f ⊆ verts X := by
      intro p hp; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp; exact hm.mapsTo (ha hb)
    have he := hf (a.image f) hs
    have hmem := (hfm a).trans he
    have hh := hnew (a.image f)
    have hui : U04Aux.moveFace (P.Q j) w (a.image f) = a := undo a
    rw [hui] at hh
    change (a ∈ piece C (some F) (twistedConj C v d hd w) d ↔ a.image (g ∘ f) ∈ Z) ∧
      (a ∈ Ublk C F (twistedConj C v d hd w) d S w \ Oblk C F (twistedConj C v d hd w) d S t w ↔ _)
    have hei : a.image (g ∘ f) = (a.image f).image g := Finset.image_image.symm
    erw [hei]
    refine ⟨hmem,?_⟩
    simp only [hj,and_self,← he,htest]
    exact hh.trans ⟨fun h => ⟨he.mp h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨he.mpr h.1,h.2.1⟩,h.2.2⟩⟩

theorem raw_ends_complex : IsComplex swappedRawFaces := by
  refine ⟨(swapped_faces_iff _).2 (by simp),?_⟩
  intro a ha b hb
  exact (swapped_faces_iff _).2 (fun x hx y hy => (swapped_faces_iff _).1 ha _ (hb hx) _ (hb hy))

theorem swap_atom_bijection (j : Bool) : Set.BijOn (swappedAtom j) Set.univ
    (↑(verts (orbitC swappedRawFaces (swappedAction j)))) := by
  classical
  refine ⟨fun p _ => (F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 ((swapped_atoms_iff _ _).2 ⟨p,rfl⟩),?_,?_⟩
  · intro p _ q _ h
    have hp : (false,p) ∈ (swappedAtom j q).val := h ▸ Finset.mem_insert_self ..
    simp only [swappedAtom,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Bool.false_ne_true,
      false_and,true_and,or_false] at hp
    simpa using hp
  · intro a ha
    obtain ⟨p,hp⟩ := (swapped_atoms_iff _ _).1 ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha)
    exact ⟨p,Set.mem_univ _,by cases a; exact congrArg AtomOf.mk hp.symm⟩

theorem exchanged_raw_chart {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (j k : Fin P.r) (hj : π j = k) (hne : j ≠ k)
    (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)
    (T : PVtx P → PVtx P) (c : Bool) (S : (Bool × (Bool × Bool)) → (Bool × (Bool × Bool)))
    (hT : ∀ x, T (twoEndVertex P j k p q (gaugeEnd c x)) = twoEndVertex P j k p q (gaugeEnd c (S x))) :
    let raw := twoEndVertex P j k p q ∘ gaugeEnd c
    let f := F43.Shared.amap raw
    Set.BijOn f (↑(verts (orbitC swappedRawFaces S))) {a | a ∈ verts (memberK P T) ∧ orbitSupported P π j a} ∧
      ∀ t ⊆ verts (orbitC swappedRawFaces S), t ∈ orbitC swappedRawFaces S ↔ t.image f ∈ memberK P T := by
  classical
  intro raw f
  let E : (Bool × (Bool × Bool)) ↪ PVtx P :=
    ⟨raw,(twoEndVertex_injective P j k hne p q hp hq).comp (Function.LeftInverse.injective (gauge_twice c))⟩
  have hc (s : Finset (Bool × (Bool × Bool))) : s.map E ∈ cpfP P ↔ s ∈ swappedRawFaces := by
    rw [Finset.map_eq_image]
    change s.image (twoEndVertex P j k p q ∘ gaugeEnd c) ∈ cpfP P ↔ _
    rw [← Finset.image_image,← two_end_cpf_faces P j k hne p q hp hq,gauge_faces]
  obtain ⟨hb,hf⟩ := embedded_orbit_chart swappedRawFaces (cpfP P) raw_ends_complex S T E hc (fun x _ => hT x)
  have hmem (x : Bool × (Bool × Bool)) : x ∈ verts swappedRawFaces := (F11.Iso.mem_verts _ _).2
    ((swapped_faces_iff _).2 (by intro v hv y hy _; exact (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hy).symm))
  have hraw (v : PVtx P) (hv : v ∈ verts (cpfP P)) :
      v ∈ (verts swappedRawFaces).map E ↔ (ofLex v).1 = j ∨ (ofLex v).1 = k := by
    constructor
    · intro h
      obtain ⟨⟨b,y⟩,_,rfl⟩ := Finset.mem_map.mp h
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨l,z,rfl⟩ := F49.ProdApi.exists_toLex v
      have hv' : z ∈ verts (cpf (P.Q l).cs (P.Q l).chi) :=
        (F18.mem_verts_joinF (fun j => cpf (P.Q j).cs (P.Q j).chi) (fun j => F16.cpf_isComplex _ _) l z).1 hv
      change l = j ∨ l = k → _
      rintro (rfl | rfl)
      · obtain ⟨x,rfl⟩ := (rank_one_vertices _ p hp z).1 hv'
        refine Finset.mem_map.mpr ⟨gaugeEnd c (false,x),hmem _,?_⟩
        change twoEndVertex P _ _ p q (gaugeEnd c (gaugeEnd c (false,x))) = _
        rw [gauge_twice]; rfl
      · obtain ⟨x,rfl⟩ := (rank_one_vertices _ q hq z).1 hv'
        refine Finset.mem_map.mpr ⟨gaugeEnd c (true,x),hmem _,?_⟩
        change twoEndVertex P _ _ p q (gaugeEnd c (gaugeEnd c (true,x))) = _
        rw [gauge_twice]; rfl
  have htar : {a | a ∈ verts (memberK P T) ∧ a.val ⊆ (verts swappedRawFaces).map E} =
      {a | a ∈ verts (memberK P T) ∧ orbitSupported P π j a} := by
    ext a
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro ha
    have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
    have hv := F18.JoinApi.face_subset_verts _ (F18.cpfP_isComplex P) a.val (F16.atoms_spec _ _ _ hat).1
    unfold orbitSupported
    rw [hj]
    exact ⟨fun h x hx => (hraw x (hv hx)).1 (h hx),fun h x hx => (hraw x (hv hx)).2 (h x hx)⟩
  rw [← htar]
  exact ⟨hb,hf⟩

theorem exchanged_member_chart {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (j k : Fin P.r) (hj : π j = k) (hne : j ≠ k)
    (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)
    (T : PVtx P → PVtx P) (inJ c : Bool)
    (hT : ∀ x, T (twoEndVertex P j k p q x) = twoEndVertex P j k p q (signedSwap inJ c c x)) :
    let raw := twoEndVertex P j k p q ∘ gaugeEnd c
    let f := F43.Shared.amap raw ∘ swappedAtom inJ
    Set.BijOn f Set.univ {a | a ∈ verts (memberK P T) ∧ orbitSupported P π j a} ∧
      ∀ t : Finset (Bool × Bool), t.image f ∈ memberK P T ↔ t.card ≤ 1 := by
  classical
  intro raw f
  have ht (x) := (hT (gaugeEnd c x)).trans (congrArg (twoEndVertex P j k p q) (signed_same inJ c x))
  obtain ⟨hb,hf⟩ := exchanged_raw_chart P π j k hj hne p q hp hq T c (swappedAction inJ) ht
  refine ⟨?_,?_⟩
  · exact hb.comp (swap_atom_bijection inJ)
  · intro t
    have hs : t.image (swappedAtom inJ) ⊆ verts (orbitC swappedRawFaces (swappedAction inJ)) := by
      intro a h; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h; exact (swap_atom_bijection inJ).mapsTo (Set.mem_univ _)
    have he := (hf _ hs).symm.trans (swapped_member_faces inJ t)
    simpa only [Finset.image_image] using he

theorem rank_one_stabilizer (i : Q.B) (hi : ∀ j, j = i) (y : Q.B →₀ ℝ) (hy : y ≠ 0) (a : Q.G) :
    vec Q a y = y ↔ a = 1 := by
  constructor
  · intro h
    rcases rank_one_group Q i hi a with h1 | rfl
    · exact h1
    · change grp Q (Q.cs.simple i) y = y at h
      rw [rank_one_neg Q i hi] at h
      exact (hy (neg_eq_self_zero Q y h)).elim
  · rintro rfl; exact U03Aux.grp_one Q y

theorem swapped_first_order (s : Bool × Bool) (first : Prop) [Decidable first] :
    ∃ t : Bool × Bool → ℕ, (¬ ∃ a, t a < t s) ↔ first := by
  classical
  by_cases h : first
  · exact ⟨fun _ => 0,by simp [h]⟩
  · let t (a : Bool × Bool) : ℕ := if a = s then 1 else 0
    have he : (!s.1,s.2) ≠ s := by rcases s with ⟨a,b⟩; cases a <;> simp
    exact ⟨t,iff_of_false (fun H => H ⟨(!s.1,s.2),by simp [t,he]⟩) h⟩

/-- A nonempty face of a swapped sheet determines both sheet coordinates.
The remaining oldness datum is whether the empty face is new. -/
theorem swapped_new_of_first (j : Bool) (s : Bool × Bool) (first : Prop)
    (hfirst : first → s.1 = s.2) :
    ∃ t : Bool × Bool → ℕ, ((¬ ∃ a, t a < t s) → s.1 = s.2) ∧
      ∀ a, a ∈ swappedSheet j s \ swappedOld j t s ↔ a ∈ swappedSheet j s ∧ (a.Nonempty ∨ first) := by
  classical
  obtain ⟨t,ht⟩ := swapped_first_order s first
  refine ⟨t,fun h => hfirst (ht.1 h),?_⟩
  intro a
  rw [swapped_old_table,Finset.mem_sdiff]
  by_cases h : ∃ b, t b < t s
  · rw [if_pos h]
    have hf : ¬ first := fun hf => ht.2 hf h
    simp only [Finset.mem_singleton,hf,or_false,Finset.nonempty_iff_ne_empty]
  · simp only [if_neg h,Finset.notMem_empty,not_false_eq_true,and_true,ht.1 h,or_true]

theorem swapped_local_chart_of_sheet {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (T : PVtx P → PVtx P) (n : ℕ) (y : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r)
    (c : Bool) (s : Bool × Bool) (first : Prop) (hf : first → s.1 = s.2)
    (f : Bool × Bool → AtomOf (PVtx P))
    (hb : Set.BijOn f Set.univ {a | a ∈ verts (memberK P T) ∧ orbitSupported P π j a})
    (hk : ∀ t : Finset (Bool × Bool), t.image f ∈ memberK P T ↔ t.card ≤ 1)
    (ht : ∀ t, (t.image f ∈ memberK P T ∧ componentTest P y (t.image f) j ∧ componentTest P y (t.image f) (π j))
      ↔ t ∈ swappedSheet c s ∧ (t.Nonempty ∨ first)) :
    LocalOrbitChart P π T F n y j := by
  classical
  obtain ⟨o,ho,he⟩ := swapped_new_of_first c s first hf
  refine ⟨.swapped c o s ho,f,?_,?_⟩
  · have hu : (↑(verts swappedMember) : Set (Bool × Bool)) = Set.univ := by
      ext x
      have h : {x} ∈ swappedMember := by simp [swappedMember]
      exact ⟨fun _ => Set.mem_univ x,fun _ => (F11.Iso.mem_verts _ _).2 h⟩
    change Set.BijOn f (↑(verts swappedMember)) _
    rwa [hu]
  · intro (t : Finset (Bool × Bool)) _
    change (t ∈ swappedMember ↔ t.image f ∈ memberK P T) ∧ _
    exact ⟨(show t ∈ swappedMember ↔ t.card ≤ 1 from by simp [swappedMember]).trans (hk t).symm,
      (he t).trans (ht t).symm⟩

theorem coordinate_component_test {D G : Type} [Fintype D] [Group G] [Finite G] (P : ParaPres D G)
    (y : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r) (i : (P.Q j).B) (hi : ∀ a, a = i) (hy : y j ≠ 0)
    (s : Finset (AtomOf (PVtx P))) (t : Finset (Bool × Bool)) (φ : Bool × Bool → Bool × Bool)
    (hl : ∀ x : CPFVtx (P.Q j).B, (toLex ⟨j,x⟩ : PVtx P) ∈ s.biUnion AtomOf.val ↔
      ∃ a ∈ t, rankOneVertex (P.Q j) i (φ a) = x) :
    componentTest P y s j ↔ (∀ a ∈ t, (φ a).2 = false) ∧
      (t.Nonempty ∨ 0 ≤ (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) i) := by
  classical
  let C := P.Q j
  have hv (r) (hr : r ∈ fibreRoots P s j) : r ∈ aPos C.cs := by
    obtain ⟨x,hx,rfl⟩ := (mem_fibreRoots P s j r).1 hr
    obtain ⟨a,ha,rfl⟩ := (hl x).1 hx
    exact ((F44.Vert.mem_verts_cpf C.cs C.chi _).1 ((rank_one_vertices C i hi _).2 ⟨_,rfl⟩)).1
  have hr : (fibreRoots P s j).Nonempty ↔ t.Nonempty := by
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨x,hx,_⟩ := (mem_fibreRoots P s j r).1 hr
      obtain ⟨a,ha,_⟩ := (hl x).1 hx
      exact ⟨a,ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨_,(mem_fibreRoots P s j _).2 ⟨_,(hl _).2 ⟨a,ha,rfl⟩,rfl⟩⟩
  unfold componentTest
  rw [rank_one_maximal _ i hi _ _ hv,hr]
  apply and_congr_left'
  constructor
  · rintro ⟨g,hg,hs⟩ a ha
    obtain rfl := (rank_one_stabilizer C i hi _ hy g).1 hg
    exact (rank_one_sheet_coordinate C i hi (φ a) false).1 (hs _ ((hl _).2 ⟨a,ha,rfl⟩))
  · intro h
    refine ⟨1,U03Aux.grp_one C _,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (hl x).1 hx
    exact (rank_one_sheet_coordinate C i hi _ false).2 (h a ha)

theorem exchanged_local_chart {D G : Type} [Fintype D] [Group G] [Finite G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (T : PVtx P → PVtx P) (n : ℕ) (y : ∀ j, (P.Q j).B →₀ ℝ) (j k : Fin P.r) (hj : π j = k) (hne : j ≠ k)
    (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)
    (inJ c : Bool) (hT : ∀ x, T (twoEndVertex P j k p q x) = twoEndVertex P j k p q (signedSwap inJ c c x))
    (hyj : y j ≠ 0) (hyk : y k ≠ 0)
    (hfirst : 0 ≤ (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) p → 0 ≤ (vec (P.Q k) (cw (P.Q k))⁻¹ (y k)) q → c = false) :
    LocalOrbitChart P π T F n y j := by
  classical
  let left (a : Bool × Bool) : PVtx P := toLex ⟨j,rankOneVertex (P.Q j) p a⟩
  let ψ (a : Bool × Bool) := toggleSheet c (swappedRightVertex inJ a)
  let right (a : Bool × Bool) : PVtx P := toLex ⟨k,rankOneVertex (P.Q k) q (ψ a)⟩
  let f := F43.Shared.amap (twoEndVertex P j k p q ∘ gaugeEnd c) ∘ swappedAtom inJ
  have hv (a : Bool × Bool) : (f a).val = {left a,right a} := by
    change (({(false,a),(true,swappedRightVertex inJ a)} : Finset _).image _) = _
    rw [Finset.image_insert,Finset.image_singleton]
    rfl
  have raw (t : Finset (Bool × Bool)) (x : PVtx P) : x ∈ (t.image f).biUnion AtomOf.val ↔ ∃ a ∈ t, left a = x ∨ right a = x := by
    simp only [Finset.mem_biUnion,Finset.mem_image]
    constructor
    · rintro ⟨b,⟨a,ha,rfl⟩,hx⟩
      simpa only [hv,Finset.mem_insert,Finset.mem_singleton,eq_comm] using
        (show ∃ a ∈ t, x ∈ (f a).val from ⟨a,ha,hx⟩)
    · rintro ⟨a,ha,hh⟩
      refine ⟨f a,⟨a,ha,rfl⟩,?_⟩
      rw [hv]
      rcases hh with rfl | rfl
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hl (t : Finset (Bool × Bool)) (x : CPFVtx (P.Q j).B) :
      (toLex ⟨j,x⟩ : PVtx P) ∈ (t.image f).biUnion AtomOf.val ↔ ∃ a ∈ t, rankOneVertex (P.Q j) p a = x := by
    rw [raw]
    apply exists_congr; intro a; apply and_congr_right; intro _
    exact ⟨fun h => h.elim (fun hh => (F18.PieceFix.pfib P j).injective hh)
      (fun hh => (hne (congrArg (fun z : PVtx P => (ofLex z).1) hh).symm).elim),
      fun hh => Or.inl (congrArg (F18.PieceFix.pfib P j) hh)⟩
  have hr (t : Finset (Bool × Bool)) (x : CPFVtx (P.Q k).B) :
      (toLex ⟨k,x⟩ : PVtx P) ∈ (t.image f).biUnion AtomOf.val ↔ ∃ a ∈ t, rankOneVertex (P.Q k) q (ψ a) = x := by
    rw [raw]
    apply exists_congr; intro a; apply and_congr_right; intro _
    exact ⟨fun h => h.elim (fun hh => (hne (congrArg (fun z : PVtx P => (ofLex z).1) hh)).elim)
      (fun hh => (F18.PieceFix.pfib P k).injective hh),fun hh => Or.inr (congrArg (F18.PieceFix.pfib P k) hh)⟩
  obtain ⟨hb,hk⟩ := exchanged_member_chart P π j k hj hne p q hp hq T inJ c hT
  apply swapped_local_chart_of_sheet F P π T n y j inJ (false,c)
    (0 ≤ (vec (P.Q j) (cw (P.Q j))⁻¹ (y j)) p ∧ 0 ≤ (vec (P.Q k) (cw (P.Q k))⁻¹ (y k)) q)
    (fun h => (hfirst h.1 h.2).symm) f hb hk
  intro t
  have ht (a : Bool × Bool) : (ψ a).2 = false ↔ (swappedRightVertex inJ a).2 = c := by
    change (toggleSheet c _).2 = false ↔ _
    cases c <;> cases hs : (swappedRightVertex inJ a).2 <;> simp [toggleSheet,hs]
  have hm : t ∈ swappedSheet inJ (false,c) ↔ t.card ≤ 1 ∧ (∀ a ∈ t, a.2 = false) ∧ ∀ a ∈ t, (ψ a).2 = false := by
    simp only [swappedSheet,swappedSheetVertices,Finset.mem_filter,Finset.mem_powerset,Finset.subset_iff,
      Finset.mem_univ,true_and,ht]
    grind
  rw [hj,hk,coordinate_component_test P y j p hp hyj _ t id (hl t),coordinate_component_test P y k q hq hyk _ t ψ (hr t),hm]
  simp only [id_eq]
  tauto

theorem empty_exchange_chart {D G : Type} [Fintype D] [Group G] [Finite G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (T : PVtx P → PVtx P) (n : ℕ) (y : ∀ j, (P.Q j).B →₀ ℝ) (j : Fin P.r)
    (hπ : ∀ k, π (π k) = k) (hT : ∀ x, (ofLex (T x)).1 = π (ofLex x).1)
    (hem : ∀ a ∈ verts (memberK P T), ¬ orbitSupported P π j a)
    (hs : ∃ s ∈ memberK P T, ∀ k, componentTest P y s k) : LocalOrbitChart P π T F n y j := by
  classical
  obtain ⟨s,hs,hh⟩ := hs
  have hv := F18.JoinApi.face_subset_verts _ (F16.orbitC_isComplex _ T (F18.cpfP_isComplex P)) s hs
  have hc : orbitCut P π s j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun a ha => hem a (hv (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2)
  have he (k : Fin P.r) (hk : k = j ∨ k = π j) : componentTest P y ∅ k := by
    simpa only [hc] using (orbitCut_test P π T hπ hT y s hv j k hk).2 (hh k)
  let f (_ : Bool × Bool) : AtomOf (PVtx P) := ⟨∅⟩
  have hnull : verts ({∅} : Finset (Finset (Bool × Bool))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := Finset.mem_singleton.mp ((F11.Iso.mem_verts _ _).1 hx)
    exact Finset.singleton_ne_empty x h
  refine ⟨.swappedEmpty,f,?_,?_⟩
  · have he' {x : Bool × Bool} (hh : x ∈ verts ({∅} : Finset (Finset (Bool × Bool)))) : False :=
      Finset.singleton_ne_empty x (Finset.mem_singleton.mp ((F11.Iso.mem_verts _ _).1 hh))
    exact ⟨fun x hx => (he' hx).elim,fun x hx _ _ _ => (he' hx).elim,fun a ha => (hem a ha.1 ha.2).elim⟩
  · intro (a : Finset (Bool × Bool)) ha
    have ha : a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx =>
      Finset.singleton_ne_empty x (Finset.mem_singleton.mp ((F11.Iso.mem_verts _ _).1 (ha hx))))
    subst a
    change (∅ ∈ ({∅} : Finset (Finset (Bool × Bool))) ↔ _) ∧ (∅ ∈ ({∅} : Finset (Finset (Bool × Bool))) \ ∅ ↔ _)
    have hmap : (∅ : Finset (Bool × Bool)).image f = ∅ := Finset.image_empty f
    erw [hmap]
    have hz : ∅ ∈ memberK P T := (F16.orbitC_isComplex _ T (F18.cpfP_isComplex P)).1
    exact ⟨iff_of_true (Finset.mem_singleton_self _) hz,
      iff_of_true (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _,Finset.notMem_empty _⟩) ⟨hz,he j (Or.inl rfl),he (π j) (Or.inr rfl)⟩⟩

theorem odd_exchange_no_vertices {D G : Type} [Group G] (P : ParaPres D G) (π : Equiv.Perm (Fin P.r))
    (T : PVtx P → PVtx P) (j k : Fin P.r) (hj : π j = k) (hne : j ≠ k)
    (p : (P.Q j).B) (q : (P.Q k).B) (hp : ∀ i, i = p) (hq : ∀ i, i = q)
    (inJ l r : Bool) (hodd : l ≠ r)
    (hT : ∀ x, T (twoEndVertex P j k p q x) = twoEndVertex P j k p q (signedSwap inJ l r x)) :
    ∀ a ∈ verts (memberK P T), ¬ orbitSupported P π j a := by
  have hid (x : Bool × (Bool × Bool)) : gaugeEnd false x = x := by rcases x with ⟨b,n,s⟩; cases b <;> rfl
  have ht (x) : T (twoEndVertex P j k p q (gaugeEnd false x)) =
      twoEndVertex P j k p q (gaugeEnd false (signedSwap inJ l r x)) := by rw [hid,hid]; exact hT x
  obtain ⟨hb,_⟩ := exchanged_raw_chart P π j k hj hne p q hp hq T false (signedSwap inJ l r) ht
  intro a ha hs
  obtain ⟨x,hx,_⟩ := hb.surjOn (show a ∈ {a | a ∈ verts (memberK P T) ∧ orbitSupported P π j a} from ⟨ha,hs⟩)
  have h := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 hx
  rw [signed_opposite_no_atoms inJ l r hodd] at h
  exact Finset.notMem_empty _ h

/-- Equivariance between the two distinct simple-root fibres at a component
moved by the parabolic diagram permutation. -/
theorem permuted_root_action {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
    {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G) (hP : F49.ProdApiAuxBlock.PD cs χ P)
    (e : D → Q.B) (hM : ∀ i k, N i k = Q.M (e i) (e k))
    (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))
    (hδ : IsColDiag Q δ) (s : Q.G) (vs : ∀ j, (P.Q j).G) (hv : u * U17Aux.dGrp Q δ hδ s = s * ι (pelt P vs))
    (j k : Fin P.r) (p : (P.Q j).B) (q : (P.Q k).B) (hnode : δ (e (P.e j p)) = e (P.e k q))
    (hq : ∀ i, i = q) (c : Bool) (hg : vs k = if c then (P.Q k).cs.simple q else 1) :
    let a := grp Q s (simpleRoot (e (P.e j p)))
    let b := grp Q s (simpleRoot (e (P.e k q)))
    pLin Q u δ a = if c then -b else b := by
  classical
  intro a b
  have he (x : (P.Q k).B →₀ ℝ) : grp Q (ι (pelt P vs)) (Finsupp.mapDomain (e ∘ P.e k) x) =
      Finsupp.mapDomain (e ∘ P.e k) (grp (P.Q k) (vs k) x) := by
    simp only [Finsupp.mapDomain_comp]
    exact (F49.BaseApi.transport_apply Q.cs cs e hM ι hi (pelt P vs) _).trans
      (congrArg (Finsupp.mapDomain e) (F49.ProdApiAuxBlock.pelt_act hP vs k x))
  have hsr : dlin Q δ (simpleRoot (e (P.e j p))) = simpleRoot (e (P.e k q)) := by
    change Finsupp.mapDomain δ (simpleRoot _) = _
    rw [← F58.XjApi.simpleRoot_mapDomain,hnode]
  have hw := he (simpleRoot q)
  rw [← F58.XjApi.simpleRoot_mapDomain,hg] at hw
  change grp Q u (dlin Q δ (grp Q s _)) = _
  rw [← U17Aux.grp_dGrp_dlin Q δ hδ,← U03Aux.grp_mul,hv,U03Aux.grp_mul,hsr]
  change grp Q s (grp Q (ι (pelt P vs)) (simpleRoot ((e ∘ P.e k) q))) = _
  rw [hw]
  cases c
  · change grp Q s (Finsupp.mapDomain (e ∘ P.e k) (grp (P.Q k) 1 _)) = b
    rw [U03Aux.grp_one,← F58.XjApi.simpleRoot_mapDomain]; rfl
  · change grp Q s (Finsupp.mapDomain (e ∘ P.e k) (grp (P.Q k) ((P.Q k).cs.simple q) _)) = -b
    rw [rank_one_neg _ q hq,show Finsupp.mapDomain (e ∘ P.e k) (-(simpleRoot q : (P.Q k).B →₀ ℝ)) =
      -Finsupp.mapDomain (e ∘ P.e k) (simpleRoot q) from map_neg (Finsupp.lmapDomain ℝ ℝ _) _,
      ← F58.XjApi.simpleRoot_mapDomain,map_neg]; rfl

theorem form_rank_one (i : Q.B) (hi : ∀ a, a = i) (x : Q.B →₀ ℝ) :
    form Q (simpleRoot i) x = x i := by
  have he : x = (x i) • simpleRoot i := by
    ext j; rw [hi j]; simp [simpleRoot]
  conv_lhs => rw [he]
  unfold form
  rw [map_smul,F16.Glue.geometricForm_simpleRoot_self,smul_eq_mul,mul_one]

theorem rank_one_white (i : Q.B) (hi : ∀ a, a = i) (x : Q.B →₀ ℝ) :
    (vec Q (cw Q)⁻¹ x) i = if Q.chi.colour i = false then -(x i) else x i := by
  have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self _ _ false)
  rw [hc]
  change (grp Q (Q.chi.prod false) x) i = _
  rw [rank_one_prod Q i hi]
  split
  · rw [rank_one_neg Q i hi]; rfl
  · rw [U03Aux.grp_one]

theorem paired_projection (hδ : IsColDiag Q δ) (hn : IsNF Q L u δ) (s : Q.G) (i k : Q.B)
    (hm : Q.M i k = 2) (E : Q.B →₀ ℝ) (hfix : pLin Q u δ E = E)
    (hE : ∀ g, grp Q g E = E ↔ g ∈ parabolic Q.cs ↑L) (c : Bool)
    (A B : Q.B →₀ ℝ) (hA : A = grp Q s (simpleRoot i)) (hB : B = grp Q s (simpleRoot k))
    (ha : pLin Q u δ A = if c then -B else B) (hb : pLin Q u δ B = if c then -A else A) :
    form Q A E ≠ 0 ∧ form Q B E ≠ 0 ∧ (form Q A E = if c then -(form Q B E) else form Q B E) := by
  have hp := pLin_isometry Q u δ hδ A E
  rw [ha,hfix] at hp
  have hpair : form Q A E = if c then -(form Q B E) else form Q B E := by
    cases c
    · exact hp.symm
    · simpa [form] using hp.symm
  have orth : form Q (simpleRoot i) (simpleRoot k) = 0 := by
    unfold form; rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,hm]; norm_num [Real.cos_pi_div_two]
  have ha0 : form Q A E ≠ 0 := by
    intro zero
    have hw : form Q (simpleRoot i) (grp Q s⁻¹ E) = 0 := by
      have hh := form_move Q s⁻¹ (simpleRoot i) E
      rw [inv_inv] at hh
      rw [hA] at zero
      exact hh.symm.trans zero
    let g := s * Q.cs.simple i * s⁻¹
    have hg {x : Q.B →₀ ℝ} : grp Q g (grp Q s x) = grp Q s (grp Q (Q.cs.simple i) x) := by
      dsimp only [g]; rw [U03Aux.grp_mul,U03Aux.grp_mul,show grp Q s⁻¹ (grp Q s x) = x from vec_inv Q s x]
    have hgE : g ∈ parabolic Q.cs ↑L := by
      apply (hE g).1
      have hh := hg (x := grp Q s⁻¹ E)
      rw [show grp Q s (grp Q s⁻¹ E) = E from F16.Glue.geometricRepresentation_apply_inv_apply _ _ _] at hh
      rw [hh]
      change grp Q s (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) _) = E
      rw [F16.Glue.geometricRepresentation_simple_apply,hw]
      simp only [mul_zero,zero_smul,sub_zero]
      exact F16.Glue.geometricRepresentation_apply_inv_apply _ _ _
    have hgA : grp Q g A = -A := by
      rw [hA,hg]
      change grp Q s (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) _) = _
      rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_self]
      rw [show (simpleRoot i : Q.B →₀ ℝ) - (2 * (1:ℝ)) • simpleRoot i = -simpleRoot i from by module,map_neg]
    have hgB : grp Q g B = B := by
      rw [hB,hg]
      change grp Q s (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) _) = _
      rw [F16.Glue.geometricRepresentation_simple_apply,orth]; simp
    let X := A + (if c then -B else B)
    have hX : pLin Q u δ X = X := by cases c <;> simp_all only [X,Bool.false_eq_true,if_false,if_true,map_add,map_neg,neg_neg,add_comm]
    have hR := U04Aux.parabolic_fixes Q L ((hn.2.2 X).1 hX).1 hgE
    change grp Q g X = X at hR
    have he : -A = A := by
      cases c <;> simp only [X,Bool.false_eq_true,if_false,if_true,map_add,map_neg,hgA,hgB] at hR <;> exact add_right_cancel hR
    have he0 := neg_eq_self_zero Q A he
    rw [hA] at he0
    have hi : (simpleRoot i : Q.B →₀ ℝ) = 0 :=
      (F16.Glue.geometricRepresentation_apply_injective Q.cs s) (he0.trans (map_zero (grp Q s)).symm)
    exact U09pAux.simple_ne_neg Q i i (by rw [hi,neg_zero])
  exact ⟨ha0,fun he => ha0 (by rw [hpair,he]; split <;> simp),hpair⟩

theorem exchanged_chart_at_projection {D G : Type} [Fintype D] [Group G] [Finite G]
    {N : CoxeterMatrix D} {cs : CoxeterSystem N G} {χ : Bicolouring cs} (P : ParaPres D G)
    (hP : F49.ProdApiAuxBlock.PD cs χ P) (e : D → Q.B) (hM : ∀ i k, N i k = Q.M (e i) (e k))
    (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i))
    (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (hn : IsNF Q L u δ) (s : Q.G) (vs : ∀ j, (P.Q j).G)
    (hv : u * U17Aux.dGrp Q δ hδ s = s * ι (pelt P vs))
    (π : Equiv.Perm (Fin P.r)) (f : ∀ j, (P.Q j).B ≃ (P.Q (π j)).B) (hπ : ∀ j, π (π j) = j)
    (hf : ∀ j i, δ (e (P.e j i)) = e (P.e _ (f j i)))
    (hcol : ∀ j i, (P.Q j).chi.colour i = (P.Q (π j)).chi.colour (f j i))
    (E : Q.B →₀ ℝ) (hfixed : pLin Q u δ E = E) (hE : ∀ g, grp Q g E = E ↔ g ∈ parabolic Q.cs ↑L)
    (y : ∀ j, (P.Q j).B →₀ ℝ) (hy : ∀ j i, form Q (simpleRoot (e (P.e j i))) (grp Q s⁻¹ E) = form (P.Q j) (simpleRoot i) (y j))
    (hx : ∃ t ∈ memberK P (productAction F P π f vs), ∀ k, componentTest P y t k)
    (n : ℕ) (j : Fin P.r) (hj : π j ≠ j) (p : (P.Q j).B) (hp : ∀ a, a = p) :
    LocalOrbitChart P π (productAction F P π f vs) F n y j := by
  classical
  let k := π j
  let q := f j p
  let cj := (P.Q j).chi.colour p == jColour F
  let T := productAction F P π f vs
  have hq (a : (P.Q k).B) : a = q := by obtain ⟨a,rfl⟩ := (f j).surjective a; rw [hp a]
  have hcol' : (P.Q j).chi.colour p = (P.Q k).chi.colour q := hcol j p
  obtain ⟨l,r,hl,hr,hT⟩ := two_end_signed_action F P π f vs j k rfl (hπ j) p q hp hq hcol'
  by_cases h : l = r
  · subst r
    let i := e (P.e j p)
    let i' := e (P.e k q)
    let A := grp Q s (simpleRoot i)
    let B := grp Q s (simpleRoot i')
    have hb : δ i' = i := by rw [← show δ i = i' from hf j p]; exact U18Aux.perm_inv_apply δ h2 i
    have hA := permuted_root_action Q u δ P hP e hM ι hi hδ s vs hv j k p q (hf j p) hq l hr
    have hB := permuted_root_action Q u δ P hP e hM ι hi hδ s vs hv k j q p hb hp l hl
    have hm : Q.M i i' = 2 := (hM _ _).symm.trans (hP.cross _ _ p q (Ne.symm hj))
    obtain ⟨hA0,hB0,hpair⟩ := paired_projection Q u δ L hδ hn s i i' hm E hfixed hE l A B rfl rfl hA hB
    have coord (a : Fin P.r) (v : (P.Q a).B) (hall : ∀ i, i = v) :
        form Q (grp Q s (simpleRoot (e (P.e a v)))) E = (y a) v := by
      have ht := form_move Q s⁻¹ (simpleRoot (e (P.e a v))) E
      rw [inv_inv] at ht
      exact ht.trans ((hy a v).trans (form_rank_one _ v hall _))
    have hα : form Q A E = (y j) p := coord j p hp
    have hβ : form Q B E = (y k) q := coord k q hq
    rw [hα] at hA0 hpair
    rw [hβ] at hB0 hpair
    apply exchanged_local_chart F P π T n y j k rfl (Ne.symm hj) p q hp hq cj l hT
    · exact fun hy => hA0 (by rw [hy]; rfl)
    · exact fun hy => hB0 (by rw [hy]; rfl)
    · rw [rank_one_white _ p hp,rank_one_white _ q hq,← hcol']
      cases l
      · exact fun _ _ => rfl
      · change (y j) p = -((y k) q) at hpair
        intro h₁ h₂
        exfalso
        apply hA0
        by_cases hc : (P.Q j).chi.colour p = false
        · rw [if_pos hc] at h₁ h₂; linarith
        · rw [if_neg hc] at h₁ h₂; linarith
  · apply empty_exchange_chart F P π T n y j hπ (fun _ => rfl) _ hx
    exact odd_exchange_no_vertices P π T j k rfl (Ne.symm hj) p q hp hq cj l r h hT

/-- For integral Cartan entries the coroot-integral weights keep every
simple-root coordinate modulo the root lattice under the Weyl group action. -/
theorem integral_weight_translate
    (hC : ∀ i k, ∃ a : ℤ, 2 * form Q (simpleRoot i) (simpleRoot k) = (a : ℝ))
    (x : Q.B →₀ ℝ) (hx : ∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) x = (a : ℝ)) (w : Q.G) :
    (∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) (grp Q w x) = (a : ℝ)) ∧
      ∀ i, ∃ a : ℤ, (grp Q w x) i = x i + (a : ℝ) := by
  induction w using CoxeterSystem.simple_induction_left Q.cs with
  | one =>
    rw [U03Aux.grp_one]
    exact ⟨hx,fun i => ⟨0,by simp⟩⟩
  | mul_simple_left w k ih =>
    obtain ⟨a,ha⟩ := ih.1 k
    rw [U03Aux.grp_mul]
    change (∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple k) _) = _) ∧ _
    have hs : grp Q (Q.cs.simple k) (grp Q w x) = grp Q w x - (a : ℝ) • simpleRoot k := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple k) _ = _
      rw [F16.Glue.geometricRepresentation_simple_apply]
      exact congrArg (fun c : ℝ => grp Q w x - c • simpleRoot k) ha
    constructor
    · intro i
      obtain ⟨b,hb⟩ := ih.1 i
      obtain ⟨d,hd⟩ := hC i k
      refine ⟨b-a*d,?_⟩
      change 2 * form Q (simpleRoot i) (grp Q (Q.cs.simple k) _) = _
      rw [hs]; unfold form at hb hd ⊢
      rw [map_sub,map_smul,smul_eq_mul,Int.cast_sub,Int.cast_mul]
      nlinarith [congrArg (fun v : ℝ => (a:ℝ)*v) hd]
    · intro i
      obtain ⟨b,hb⟩ := ih.2 i
      rw [hs,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
      by_cases hi : i = k
      · subst i; exact ⟨b-a,by simp [hb,simpleRoot,Finsupp.single_apply]; ring⟩
      · exact ⟨b,by simp [hi,Ne.symm hi,hb,simpleRoot,Finsupp.single_apply]⟩

theorem simply_laced_integral (h : ∀ i k, i ≠ k → Q.M i k = 2 ∨ Q.M i k = 3) (i k : Q.B) :
    ∃ a : ℤ, 2 * form Q (simpleRoot i) (simpleRoot k) = (a : ℝ) := by
  by_cases he : i = k
  · subst k; exact ⟨2,by simp [form,F16.Glue.geometricForm_simpleRoot_self]⟩
  unfold form
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  rcases h i k he with h | h
  · exact ⟨0,by rw [h]; norm_num [Real.cos_pi_div_two]⟩
  · exact ⟨-1,by rw [h]; norm_num [Real.cos_pi_div_three]⟩

theorem opposition_residues
    (hC : ∀ i k, ∃ a : ℤ, 2 * form Q (simpleRoot i) (simpleRoot k) = (a : ℝ))
    (x : Q.B →₀ ℝ) (hx : ∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) x = (a : ℝ)) (i : Q.B) :
    ∃ a : ℤ, x i + x (F16.opp Q.cs Set.univ i) = (a : ℝ) := by
  let op := U01Aux.oppPerm Q
  have h2 : op*op = 1 := Equiv.ext ((F9.opp_univ_involutive Q.cs).1)
  have hw := U01Aux.grp_longest_comp_dlin_opp Q (dlin Q op x)
  change grp Q (longest Q.cs Set.univ) (dlin Q op (dlin Q op x)) = _ at hw
  rw [U18Aux.dlin_dlin Q op h2] at hw
  obtain ⟨a,ha⟩ := (integral_weight_translate Q hC x hx (longest Q.cs Set.univ)).2 (op i)
  rw [hw,Finsupp.neg_apply] at ha
  change -((Finsupp.mapDomain op x) (op i)) = _ at ha
  rw [Finsupp.mapDomain_apply_of_injective op.injective] at ha
  refine ⟨-a,?_⟩
  change x i + x (op i) = _
  rw [Int.cast_neg]; linarith

theorem opposition_of_residues
    (h : ∀ i k, i ≠ k → Q.M i k = 2 ∨ Q.M i k = 3)
    (x : Q.B →₀ ℝ) (hx : ∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) x = (a : ℝ))
    (hs : ∀ (σ : Equiv.Perm Q.B), (∀ i k, Q.M (σ i) (σ k) = Q.M i k) →
      (∀ i, ∃ a : ℤ, x i + x (σ i) = (a : ℝ)) → σ = δ) : ∀ i, δ i = F16.opp Q.cs Set.univ i := by
  have he := hs (U01Aux.oppPerm Q) (F9.opp_univ_involutive Q.cs).2 (opposition_residues Q (simply_laced_integral Q h) x hx)
  exact fun i => (Equiv.congr_fun he i).symm

theorem end_swap_of_single_moved_pair (h2 : δ * δ = 1) (p : Q.B) (hp : δ p ≠ p)
    (h : ∀ q, δ q ≠ q → q = p ∨ q = δ p) :
    ∃ a b : Q.B, a ≠ b ∧ δ = Equiv.swap a b := by
  classical
  refine ⟨p,δ p,hp.symm,?_⟩
  ext q
  by_cases hq : q = p
  · subst q; simp
  by_cases hq' : q = δ p
  · subst q; rw [Equiv.swap_apply_right,U18Aux.perm_inv_apply δ h2]
  rw [Equiv.swap_apply_of_ne_of_ne hq hq']
  exact Classical.byContradiction (fun hf => (h q hf).elim hq hq')

def EndSwapClassification : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → IsEndSwap Q δ →
    ∃ p q : Q.B, p ≠ q ∧ δ = Equiv.swap p q

theorem classify_by_moved_pairs
    (H : ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 →
      ∀ p q, δ p ≠ p → δ q ≠ q → q ≠ p → q ≠ δ p → ∀ i, δ i = F16.opp Q.cs Set.univ i) :
    EndSwapClassification := by
  classical
  intro Q δ hδ h2 he
  have hp : ∃ p, δ p ≠ p := by
    by_contra! hall
    exact he.1 (Equiv.ext hall)
  obtain ⟨p,hp⟩ := hp
  apply end_swap_of_single_moved_pair Q δ h2 p hp
  intro q hq
  by_contra! h
  exact he.2 (H Q δ hδ h2 p q hp hq h.1 h.2)

theorem component_orbits_of_classification (hclass : EndSwapClassification) : ComponentOrbitDecomposition := by
  classical
  intro Q F u δ L tb b z hδ h2 hes hn hm core hp ho hz hr hA
  dsimp only
  intro G inst fin N cs χ ι hM hχ hi hin hrange v hv hd hne
  obtain ⟨P,hP,hbij,hrank,vs,π,f,hv',hπ,hf,hb,hfaces,hfixed⟩ :=
    HXRF.T6TWAux.twisted_component_presentation Q F u δ L b hδ h2 hA cs χ v hM hχ
  let I := negativeTypes Q F u δ L b
  let D := ↥(Finset.univ \ I)
  let e : D → Q.B := Subtype.val
  let de := complementPerm Q F u δ L b hδ h2
  let Y := orbitC (cpf cs χ) (fun y => restrictedAction cs χ v (jColour F) (dact de y))
  let m := F43.Shared.amap (F49.ProdApi.iotaMap P)
  let idx := sheetIndex Q F u δ L b ι
  let U := sheetLayer cs χ Y (fun q => tb (idx q) = tb b)
  let O := sheetLayer cs χ Y (fun q => tb (idx q) < tb b)
  let T := productAction F P π f vs
  let Z := memberK P T
  have hcom (i : Q.B) : i ∉ I ↔ ∃ j : D, e j = i := by
    constructor
    · intro h; exact ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩; exact (Finset.mem_sdiff.mp j.property).2
  have heδ (j : D) : e (de j) = δ (e j) := rfl
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let E := U18Aux.eL Q L ω
  obtain ⟨hdom,_,hE⟩ := U18Aux.eL_mem_closedChamber Q L ω hw
  have hfixedE : pLin Q u δ E = E := by
    change grp Q u (dlin Q δ (U18Aux.eL Q L ω)) = _
    rw [dlin_eL Q u δ L hδ h2 hn ω hw,(hE u).2 hn.2.1]
  obtain ⟨y,hy,hw'⟩ := component_frame_vectors Q F u δ L b P hP e Subtype.val_injective hM ι hi hχ hcom E
  have hstab (j : Fin P.r) (hj : π j = j) := stable_orbit_block Q F u δ L tb b hδ h2 hn ho cs χ P hP
    e Subtype.val_injective hcom hM hχ ι hi hin de heδ π f hf vs (by rwa [hv']) E hfixedE hE j hj (y j) (hy j)
  obtain ⟨v',hvcon,hbl,hfl⟩ := parabolic_action_link_data Q F u δ L b cs χ e Subtype.val_injective hcom
    hM hχ ι hi de heδ hδ h2 hn
  have he : v' = v := hin (mul_left_cancel (mul_right_cancel (hvcon.symm.trans hv)))
  subst v'
  have hY : IsComplex Y := F16.orbitC_isComplex _ _ (F16.cpf_isComplex cs χ)
  have hnew (s : Finset (AtomOf (PVtx P))) (hs : s ⊆ verts Z) :
      s.image m ∈ U \ O ↔ s ∈ Z ∧ ∀ j, componentTest P y s j := by
    have hf' := hfaces s hs
    by_cases he : s ∈ Z
    · rw [and_iff_right he]
      exact product_new_face_iff Q F u δ L tb b P hP e Subtype.val_injective hM ι hi hδ h2 hn ho hχ hcom
        hrange hbij.surjective E hdom hE y hy hw' Y hY ⟨hbl,hfl⟩ s (hf'.1 he)
    · exact iff_of_false (fun h => he (hf'.2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1))
        (fun h => he h.1)
  have hrep : Nonempty (Fin P.r) := by
    by_contra h
    have hempty : verts Y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨c,hc,_⟩ := hb.surjOn ha
      obtain ⟨x,_⟩ := (F16.atoms_spec _ _ _ ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 hc)).2.1
      exact h ⟨(ofLex x).1⟩
    have hh : Y.sup Finset.card = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le (fun a ha => by
      have hi := F18.JoinApi.face_subset_verts _ hY a ha
      rw [hempty,Finset.subset_empty] at hi
      simp [hi]))
    change 0 ≤ ((Y.sup Finset.card : ℕ) : ℤ) - 1 at hd
    rw [hh] at hd
    norm_num at hd
  apply from_product_orbit_chart hY (Finset.filter_subset _ _) hb hfaces
  apply assemble_sheet_orbits P π T F _ y hπ (fun _ => rfl) U O m hrep hnew
  intro j hj
  by_cases he : π j = j
  · obtain ⟨d,hc,w,S,t,z,h2',hn',ho',hz',hA',_,hT',hnew'⟩ := hstab j he
    exact stable_local_chart F P π T _ y j he (vs j) d hc h2' w S t z (hrank j).le hn' ho' hz' hA' hT' hnew'
  · obtain ⟨a,b',hab,hδab⟩ := hclass Q δ hδ h2 hes
    have H := exchanged_component_rank_one Q δ P hP de π f hf j he e Subtype.val_injective heδ a b' hab hδab
    obtain ⟨p,hp⟩ := Fintype.card_eq_one_iff.mp H.1
    have hc (j : Fin P.r) (a : (P.Q j).B) : (P.Q j).chi.colour a = (P.Q (π j)).chi.colour (f j a) := by
      rw [hP.col,hP.col,hf,hχ,hχ]
      exact (hδ.2 _).symm
    obtain ⟨a,ha,hao⟩ := Finset.not_subset.mp hne
    obtain ⟨σ,hσ,hmap⟩ := preimageFace Z Y hY m hb hfaces (Finset.mem_filter.mp ha).1
    have hsσ := F18.JoinApi.face_subset_verts _ (F16.orbitC_isComplex _ _ (F18.cpfP_isComplex P)) σ hσ
    have hσ' := ((hnew σ hsσ).1 (by rw [hmap]; exact Finset.mem_sdiff.mpr ⟨ha,hao⟩)).2
    exact exchanged_chart_at_projection Q F u δ L P hP e hM ι hi hδ h2 hn (b * twistWord Q F u δ L b)
      vs (chart_conjugacy Q F u δ L b hδ h2 _ (by rwa [hv'])) π f hπ
      (fun j i => (heδ _).symm.trans (congrArg e (hf j i)).symm) hc E hfixedE hE y hy
      ⟨σ,hσ,hσ'⟩ _ j he p hp

/-- The opposition negates the labels of an integral Cartan null vector
modulo its modulus. -/
theorem opposition_labels (C : Q.B → Q.B → ℤ)
    (hC : ∀ i j, 2 * form Q (simpleRoot i) (simpleRoot j) = (C i j : ℝ))
    (m : ℕ) (hm : 0 < m) (x : Q.B → ℤ) (hx : ∀ i, (m : ℤ) ∣ ∑ j, C i j * x j) (i : Q.B) :
    (m : ℤ) ∣ x i + x (F16.opp Q.cs Set.univ i) := by
  classical
  let y := ∑ j, ((x j : ℝ) / (m : ℝ)) • (simpleRoot j : Q.B →₀ ℝ)
  have hy (j) : y j = (x j : ℝ) / m := by
    simp [y,simpleRoot,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hw (a) : ∃ k : ℤ, 2 * form Q (simpleRoot a) y = (k:ℝ) := by
    obtain ⟨k,hk⟩ := hx a
    have hk' : (∑ j, (C a j : ℝ) * (x j : ℝ)) = m * (k:ℝ) := by exact_mod_cast hk
    refine ⟨k,?_⟩
    change 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot a) (∑ j, _ • _) = _
    rw [map_sum,Finset.mul_sum]
    calc
      _ = (∑ j, (C a j : ℝ) * (x j : ℝ)) / m := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul,smul_eq_mul,← hC]
        unfold form; ring
      _ = _ := by rw [hk']; field_simp
  obtain ⟨z,hz⟩ := opposition_residues Q (fun a b => ⟨C a b,hC a b⟩) y hw i
  rw [hy,hy,← add_div,div_eq_iff hm'] at hz
  refine ⟨z,?_⟩
  rw [mul_comm]
  exact_mod_cast hz

def pathCartan {n : ℕ} (i j : Fin n) : ℤ :=
  (if i = j then 2 else 0) - (if i.val+1 = j.val then 1 else 0) - (if j.val+1 = i.val then 1 else 0)

theorem path_row_mod {n : ℕ} (i : Fin n) :
    ((n:ℤ)+1) ∣ ∑ j : Fin n, pathCartan i j * (j.val+1 : ℤ) := by
  classical
  simp only [pathCartan,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have h1 : (∑ j : Fin n, if i.val+1=j.val then (j.val+1 : ℤ) else 0) =
      (if i.val+1<n then (i.val+2:ℤ) else 0) := by
    split_ifs with h
    · let k : Fin n := ⟨i.val+1,h⟩
      simp only [show ∀ j : Fin n, i.val+1 = j.val ↔ k = j from fun j => (show k.val = j.val ↔ k = j from Fin.ext_iff.symm),Finset.sum_ite_eq,
        Finset.mem_univ,if_true]
      dsimp [k]; omega
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega : ¬ i.val+1 = j.val)]
  have h2 : (∑ j : Fin n, if j.val+1=i.val then (j.val+1 : ℤ) else 0) = (i.val : ℤ) := by
    by_cases h : i.val = 0
    · rw [h]; simp
    · let k : Fin n := ⟨i.val-1,by omega⟩
      have hh (j : Fin n) : j.val+1 = i.val ↔ j = k := by rw [Fin.ext_iff]; dsimp [k]; omega
      simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,if_true]; dsimp [k]; omega
  simp only [one_mul,h1,h2]
  split_ifs with h
  · convert dvd_zero ((n:ℤ)+1) using 1 <;> omega
  · convert dvd_refl ((n:ℤ)+1) using 1 <;> omega

theorem path_opposition {n : ℕ} (e : Fin n ≃ Q.B)
    (hm : ∀ i j, Q.M (e i) (e j) = if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)
    (i : Fin n) : i.val + (e.symm (F16.opp Q.cs Set.univ (e i))).val + 1 = n := by
  classical
  let C (a b : Q.B) := pathCartan (e.symm a) (e.symm b)
  have hC (a b) : 2*form Q (simpleRoot a) (simpleRoot b) = (C a b : ℝ) := by
    obtain ⟨a,rfl⟩ := e.surjective a; obtain ⟨b,rfl⟩ := e.surjective b
    simp only [C,e.symm_apply_apply,pathCartan]
    by_cases h : a = b
    · subst b
      simp [form,F16.Glue.geometricForm_simpleRoot_self]
    · unfold form
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,hm,if_neg h]
      by_cases h1 : a.val+1=b.val <;> by_cases h2 : b.val+1=a.val <;>
        simp_all [Real.cos_pi_div_three,Real.cos_pi_div_two] <;> norm_num <;> omega
  let x (a : Q.B) : ℤ := (e.symm a).val+1
  have hw (a) : ((n+1 : ℕ) : ℤ) ∣ ∑ j, C a j * x j := by
    rw [← Equiv.sum_comp e]
    simpa only [C,x,e.symm_apply_apply,Nat.cast_add,Nat.cast_one] using path_row_mod (e.symm a)
  obtain ⟨k,hk⟩ := opposition_labels Q C hC (n+1) (by omega) x hw (e i)
  simp only [x,e.symm_apply_apply,Nat.cast_add,Nat.cast_one] at hk
  let j := e.symm (F16.opp Q.cs Set.univ (e i))
  change ((i.val:ℤ)+1) + ((j.val:ℤ)+1) = ((n:ℤ)+1)*k at hk
  have hi := i.isLt; have hj := j.isLt
  have hk1 : k = 1 := by
    by_contra h
    by_cases hh : k < 1
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n:ℤ)+1) (show k≤0 by omega)]
    · nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℤ)+1) (show 0≤k-2 by omega),
        (show (i.val:ℤ)<n by exact_mod_cast hi),(show (j.val:ℤ)<n by exact_mod_cast hj)]
  rw [hk1,mul_one] at hk
  change i.val + j.val + 1 = n
  omega

theorem path_rigidity {n : ℕ} (g : Equiv.Perm (Fin n))
    (hs : ∀ i j, i.val+1 = j.val → (g i).val+1 = (g j).val ∨ (g j).val+1 = (g i).val) :
    (∀ i, g i = i) ∨ ∀ i, (g i).val + i.val + 1 = n := by
  cases n with
  | zero => exact Or.inl (fun i => i.elim0)
  | succ n =>
    have climb (a : Fin (n+1)) (t : ℕ) (ha : a.val ≤ t) (ht : t < n+1) :
        (g ⟨t,ht⟩).val+a.val ≤ (g a).val+t ∧ (g a).val+a.val ≤ (g ⟨t,ht⟩).val+t := by
      induction t,ha using Nat.le_induction with
      | base => exact ⟨le_rfl,le_rfl⟩
      | succ t ha ih =>
        have hl : t < n+1 := by omega
        have hh := ih hl
        have h := hs ⟨t,hl⟩ ⟨t+1,ht⟩ rfl
        omega
    have dist (a b : Fin (n+1)) (h : a.val ≤ b.val) := climb a b.val h b.isLt
    let o : Fin (n+1) := 0
    let z : Fin (n+1) := Fin.last n
    let a := g.symm o
    let b := g.symm z
    have ha : g a = o := g.apply_symm_apply _
    have hb : g b = z := g.apply_symm_apply _
    have ho : o.val = 0 := rfl
    have hz : z.val = n := rfl
    rcases le_total a.val b.val with h | h
    · have hh := dist a b h
      change (g b).val+a.val ≤ (g a).val+b.val ∧ (g a).val+a.val ≤ (g b).val+b.val at hh
      rw [ha,hb,ho,hz] at hh
      have hao : a = o := Fin.ext (by have := b.isLt; omega)
      have hbz : b = z := Fin.ext (by have := b.isLt; omega)
      rw [hao] at ha; rw [hbz] at hb
      apply Or.inl
      intro i
      apply Fin.ext
      have h1 := (dist o i (by omega)).1; have h2 := (dist i z (by have := i.isLt; omega)).1
      change (g i).val+o.val ≤ (g o).val+i.val at h1
      change (g z).val+i.val ≤ (g i).val+z.val at h2
      rw [ha,ho] at h1; rw [hb,hz] at h2
      omega
    · have hh := dist b a h
      change (g a).val+b.val ≤ (g b).val+a.val ∧ (g b).val+b.val ≤ (g a).val+a.val at hh
      rw [ha,hb,ho,hz] at hh
      have haz : a = z := Fin.ext (by have := a.isLt; omega)
      have hbo : b = o := Fin.ext (by have := a.isLt; omega)
      rw [haz] at ha; rw [hbo] at hb
      apply Or.inr
      intro i
      have h1 := (dist o i (by omega)).2; have h2 := (dist i z (by have := i.isLt; omega)).2
      change (g o).val+o.val ≤ (g i).val+i.val at h1
      change (g i).val+i.val ≤ (g z).val+z.val at h2
      rw [hb,hz,ho] at h1; rw [ha,hz,ho] at h2
      omega

theorem path_diagram_opposition {n : ℕ} (e : Fin n ≃ Q.B)
    (hm : ∀ i j, Q.M (e i) (e j) = if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)
    (hδ : IsColDiag Q δ) (hn : δ ≠ 1) : ∀ i, δ i = F16.opp Q.cs Set.univ i := by
  classical
  let g := (e.trans δ).trans e.symm
  have he (i) : e (g i) = δ (e i) := e.apply_symm_apply _
  have hs (i j) (h : i.val+1=j.val) : (g i).val+1=(g j).val ∨ (g j).val+1=(g i).val := by
    have hne : i ≠ j := fun heq => by subst j; omega
    have H := hδ.1 (e i) (e j)
    rw [← he,← he,hm,hm,if_neg hne,if_neg (g.injective.ne hne),if_pos (Or.inl h)] at H
    split at H
    · assumption
    · contradiction
  rcases path_rigidity g hs with hf | hr
  · apply False.elim
    apply hn
    ext a
    obtain ⟨i,rfl⟩ := e.surjective a
    exact (he i).symm.trans (congrArg e (hf i))
  · intro a
    obtain ⟨i,rfl⟩ := e.surjective a
    have h1 := hr i
    have h2 := path_opposition Q e hm i
    have h := Fin.ext (show (g i).val = (e.symm (F16.opp Q.cs Set.univ (e i))).val by omega)
    exact (he i).symm.trans ((congrArg e h).trans (e.apply_symm_apply _))

namespace EndDiagram

open U22iAux.Diagram

theorem dgCount {V : Type} (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    by_cases h : p a <;> simp [h,ha,ih]

open Classical in

theorem dgOffDiag (Q : CoxFactor) (i j : Q.B) (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤
       (if (coxeterGraph Q.M).Adj i j then -(1/2:ℝ) else 0) := by
  classical
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases h2 : Q.M i j = 2
  · have hn : ¬ (coxeterGraph Q.M).Adj i j := by
      intro ha
      rcases (SimpleGraph.fromRel_adj _ i j).mp ha with ⟨_,h|h⟩
      · exact h h2
      · exact h (by rw [Q.M.symmetric]; exact h2)
    rw [if_neg hn,h2]
    norm_num [Real.cos_pi_div_two]
  · have ha : (coxeterGraph Q.M).Adj i j := (SimpleGraph.fromRel_adj _ i j).mpr ⟨hij,Or.inl h2⟩
    have h0 := F16.Glue.coxeterMatrix_ne_zero Q.cs i j
    have h1 := Q.M.off_diagonal i j hij
    have h3 : (3:ℝ) ≤ Q.M i j := by exact_mod_cast (show 3 ≤ Q.M i j by omega)
    have hpos : (0:ℝ) < Q.M i j := by linarith
    have hθ : Real.pi / (Q.M i j : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
    have hπ := Real.pi_pos
    have hcos := Real.strictAntiOn_cos.antitoneOn
      (show Real.pi / (Q.M i j : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩)
      (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩) hθ
    rw [Real.cos_pi_div_three] at hcos
    rw [if_pos ha]
    linarith

theorem leaf_exists {Q : CoxFactor} (a : Q.B) :
    ∃ i : Q.B, (dgNbrs (coxeterGraph Q.M) i).card ≤ 1 := by
  classical
  let G := coxeterGraph Q.M
  let A (i j : Q.B) := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j)
  let e (i j : Q.B) : ℝ := if G.Adj i j then 1 else 0
  have hE (i : Q.B) : (∑ j, e i j) = ((dgNbrs G i).card : ℝ) := by
    change (∑ j, if G.Adj i j then (1:ℝ) else 0) = _
    exact_mod_cast (dgCount (Finset.univ : Finset Q.B) (G.Adj i)).symm
  have bound (i j : Q.B) : 2*A i j ≤ (if i=j then 2 else 0) - e i j := by
    by_cases hij : i=j
    · subst j
      have hn : ¬G.Adj i i := fun h => G.ne_of_adj h rfl
      simp [A,e,F16.Glue.geometricForm_simpleRoot_self,hn]
    · have hh := dgOffDiag Q i j (hij)
      change A i j ≤ (if G.Adj i j then _ else _) at hh
      by_cases hed : G.Adj i j <;> simp [hij,e,hed] at hh ⊢ <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hE,← Finset.mul_sum] at hsum
  let w := ∑ i : Q.B, (simpleRoot i : Q.B →₀ ℝ)
  have hw : w a = 1 := by
    simp [w,simpleRoot,Finsupp.finsetSum_apply,Finsupp.single_apply]
  have hp := F16.Glue.geometricForm_pos Q.cs w (by intro hz; rw [hz] at hw; norm_num at hw)
  change 0 < F16.CoxeterMatrix.geometricForm Q.M w w at hp
  simp only [w,map_sum,LinearMap.sum_apply] at hp
  by_contra! h
  have lo : (∑ _ : Q.B, (2:ℝ)) ≤ ∑ i : Q.B, ((dgNbrs G i).card : ℝ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast (show 2 ≤ (dgNbrs G i).card from h i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
  dsimp only [A] at hsum
  rw [Finset.sum_comm] at hp
  linarith

theorem at_most_two {V : Type} [Fintype V] (G : SimpleGraph V) {a b c x : V}
    (hd : (dgNbrs G a).card ≤ 2) (hb : G.Adj a b) (hc : G.Adj a c) (hx : G.Adj a x)
    (hne : b ≠ c) : x = b ∨ x = c := by
  classical
  by_contra! hn
  have hs : ({x,b,c} : Finset V) ⊆ dgNbrs G a := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp_all [dgNbrs]
  have h := Finset.card_le_card hs
  simp [hn.1,hn.2,hne] at h
  omega

theorem at_most_one {V : Type} [Fintype V] (G : SimpleGraph V) {a b x : V}
    (hd : (dgNbrs G a).card ≤ 1) (hb : G.Adj a b) (hx : G.Adj a x) : x = b := by
  classical
  by_contra hn
  have hs : ({x,b} : Finset V) ⊆ dgNbrs G a := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp_all [dgNbrs]
  have h := Finset.card_le_card hs
  simp [hn] at h
  omega

def Enumeration {V : Type} (G : SimpleGraph V) (a : V) (n : ℕ) (f : Fin n → V) :=
  Function.Injective f ∧ (∀ i, i.val = 0 → f i = a) ∧ ∀ i j, i.val + 1 = j.val → G.Adj (f i) (f j)

theorem extend_enum {V : Type} {G : SimpleGraph V} {a b : V} {m : ℕ} {f : Fin (m+1) → V}
    (hf : Enumeration G a (m+1) f) (hb : G.Adj (f (Fin.last m)) b)
    (hn : b ∉ Set.range f) : ∃ g, Enumeration G a (m+2) g := by
  let g (i : Fin (m+2)) := if h : i.val < m+1 then f ⟨i.val,h⟩ else b
  have ne (i : Fin (m+1)) : f i ≠ b := fun h => hn ⟨i,h⟩
  refine ⟨g,?_,?_,?_⟩
  · intro i j hij
    by_cases hi : i.val < m+1 <;> by_cases hj : j.val < m+1 <;> simp only [g,hi,hj,dif_pos,dif_neg] at hij
    · exact Fin.ext (congrArg (fun a : Fin (m+1) => a.val) (hf.1 hij))
    · exact (ne _ hij).elim
    · exact (ne _ hij.symm).elim
    · exact Fin.ext (by omega)
  · intro i hi
    have hlt : i.val < m+1 := by omega
    exact (dif_pos hlt).trans (hf.2.1 _ hi)
  · intro i j hij
    have hi : i.val < m+1 := by omega
    by_cases hj : j.val < m+1
    · simpa only [g,dif_pos hi,dif_pos hj] using hf.2.2 ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    · have he : (⟨i.val,hi⟩ : Fin (m+1)) = Fin.last m := Fin.ext (by simp; omega)
      simpa only [g,dif_pos hi,dif_neg hj,he] using hb

theorem path_enum {V : Type} [Fintype V] (G : SimpleGraph V) (a : V)
    (hc : G.Preconnected) (hleaf : (dgNbrs G a).card ≤ 1) (hdeg : ∀ v, (dgNbrs G v).card ≤ 2) :
    ∃ n, ∃ f : Fin n ≃ V, ∀ i j, G.Adj (f i) (f j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by
  classical
  let S := (Finset.range (Fintype.card V+1)).filter fun n => ∃ f, Enumeration G a n f
  have mem {n} {f : Fin n → V} (h : Enumeration G a n f) : n ∈ S := by
    have hn := Fintype.card_le_of_injective _ h.1
    rw [Fintype.card_fin] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),f,h⟩
  have ho : Enumeration G a 1 (fun _ => a) :=
    ⟨fun i j _ => Subsingleton.elim i j,fun _ _ => rfl,fun i j hij => by omega⟩
  obtain ⟨n,hm,htop⟩ := Finset.exists_max_image S id ⟨1,mem ho⟩
  obtain ⟨f,hf⟩ := (Finset.mem_filter.mp hm).2
  have hn : 1 ≤ n := htop _ (mem ho)
  obtain _ | m := n
  · omega
  let first : Fin (m+1) := 0
  have ha : f first = a := hf.2.1 first rfl
  have hnext {i : Fin (m+1)} (h : i.val < m) {x : V} (hx : G.Adj (f i) x) :
      x = f ⟨i.val+1,by omega⟩ ∨ ∃ j, x = f j ∧ j.val + 1 = i.val := by
    let k : Fin (m+1) := ⟨i.val+1,by omega⟩
    have hk := hf.2.2 i k rfl
    by_cases hi : i.val = 0
    · have hi' := hf.2.1 i hi
      exact Or.inl (at_most_one G (hi' ▸ hleaf) hk hx)
    · let j : Fin (m+1) := ⟨i.val-1,by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have hj' := (hf.2.2 j i hj).symm
      have hne : f k ≠ f j := by
        intro h'
        have hh := congrArg Fin.val (hf.1 h')
        dsimp [k,j] at hh
        omega
      rcases at_most_two G (hdeg _) hk hj' hx hne with hh | hh
      · exact Or.inl hh
      · exact Or.inr ⟨j,hh,hj⟩
  have closed {i : Fin (m+1)} {x : V} (h : G.Adj (f i) x) : x ∈ Set.range f := by
    by_cases hi : i.val < m
    · rcases hnext hi h with rfl | ⟨j,rfl,_⟩ <;> exact ⟨_,rfl⟩
    · have he : i = Fin.last m := Fin.ext (by simp; omega)
      by_contra hn
      obtain ⟨g,hg⟩ := extend_enum hf (he ▸ h) hn
      have hh : m+2 ≤ m+1 := htop _ (mem hg)
      omega
  have all {u v : V} (p : G.Walk u v) (h : u ∈ Set.range f) : v ∈ Set.range f := by
    induction p with
    | nil => exact h
    | cons e _ ih => obtain ⟨i,rfl⟩ := h; exact ih (closed e)
  have sur (x : V) : x ∈ Set.range f := all (hc a x).some ⟨first,ha⟩
  let e := Equiv.ofBijective f ⟨hf.1,sur⟩
  refine ⟨m+1,e,?_⟩
  intro i j
  change G.Adj (f i) (f j) ↔ _
  have ord {i j : Fin (m+1)} (hij : i.val < j.val) (h : G.Adj (f i) (f j)) : i.val+1 = j.val := by
    rcases hnext (by omega : i.val < m) h with h' | ⟨k,h',hk⟩
    · exact (congrArg Fin.val (hf.1 h')).symm
    · have hh := congrArg Fin.val (hf.1 h')
      omega
  constructor
  · intro h
    rcases lt_trichotomy i.val j.val with hh | hh | hh
    · exact Or.inl (ord hh h)
    · exact (G.ne_of_adj h (congrArg f (Fin.ext hh))).elim
    · exact Or.inr (ord hh h.symm)
  · rintro (h | h)
    · exact hf.2.2 _ _ h
    · exact (hf.2.2 _ _ h).symm

theorem heavy_bound (Q : CoxFactor) (i j : Q.B) (h : 4 ≤ Q.M i j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤ -(Real.sqrt 2 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hh : (4:ℝ) ≤ Q.M i j := by exact_mod_cast h
  have hp : (0:ℝ) < Q.M i j := by linarith
  have ha : Real.pi / (Q.M i j : ℝ) ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hh
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi / (Q.M i j : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith [Real.pi_pos]⟩)
    (show Real.pi / 4 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith [Real.pi_pos]⟩) ha
  rw [Real.cos_pi_div_four] at hc
  linarith

theorem gram_obstruction {V : Type} [Fintype V] [DecidableEq V] (Q : CoxFactor)
    (f : V → Q.B) (hf : Function.Injective f) (c : V → ℝ) (hp : ∀ i, 0 < c i) (a : V)
    (hr : ∀ i, ∑ j, c j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j)) ≤ 0) :
    False := by
  classical
  let x := ∑ j, c j • simpleRoot (f j)
  have hx : x (f a) = c a := by
    simp [x,simpleRoot,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply,hf.eq_iff]
  have ha := hp a
  have hne : x ≠ 0 := by intro hh; rw [hh] at hx; change 0 = c a at hx; linarith
  have H := F16.Glue.geometricForm_pos Q.cs x hne
  change 0 < F16.CoxeterMatrix.geometricForm Q.M x x at H
  have h : F16.CoxeterMatrix.geometricForm Q.M x x ≤ 0 := by
    dsimp only [x]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_nonpos
    intro i _
    have hr' := hr i
    simp only [F16.Glue.geometricForm_comm (simpleRoot (f i))] at hr'
    exact mul_nonpos_of_nonneg_of_nonpos (hp i).le hr'
  linarith

theorem row_cut {V : Type} [Fintype V] [DecidableEq V] (Q : CoxFactor) (f : V → Q.B)
    (hf : Function.Injective f) (c : V → ℝ) (hc : ∀ j, 0 ≤ c j) (i : V) (S : Finset V) (hi : i ∈ S) :
    ∑ j, c j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j)) ≤
      ∑ j ∈ S, c j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j)) := by
  apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
  intro j _ hj
  exact mul_nonpos_of_nonneg_of_nonpos (hc j) (U22iAux.Diagram.gram_nonpos (hf.ne (fun he => hj (he ▸ hi))))

theorem no_two_heavy {Q : CoxFactor} (n : ℕ) (f : Fin (n+3) → Q.B) (hf : Function.Injective f)
    (hpath : ∀ i j, i.val+1=j.val → (coxeterGraph Q.M).Adj (f i) (f j))
    (hL : 4 ≤ Q.M (f 0) (f 1))
    (hR : 4 ≤ Q.M (f ⟨n+1,by omega⟩) (f (Fin.last (n+2)))) : False := by
  classical
  let N := n+2
  let c (i : Fin (n+3)) : ℝ := if i.val = 0 ∨ i.val = N then 1 else Real.sqrt 2
  let B (i j : Fin (n+3)) := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j))
  have cp (i) : 0 < c i := by dsimp [c]; split <;> positivity
  have hdiag (i) : B i i = 1 := F16.Glue.geometricForm_simpleRoot_self _
  have hs (i j) : B i j = B j i := F16.Glue.geometricForm_comm _ _
  have hl := heavy_bound Q _ _ hL
  have hr := heavy_bound Q _ _ hR
  let last : Fin (n+3) := Fin.last (n+2)
  let prev : Fin (n+3) := ⟨n+1,by omega⟩
  change B 0 1 ≤ _ at hl
  change B prev last ≤ _ at hr
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rootpos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  have hsmall {i j : Fin (n+3)} (hi : i.val+1=j.val) : B i j ≤ -(1/2:ℝ) := by
    have ha := hpath i j hi
    have h := dgOffDiag Q (f i) (f j) ((coxeterGraph Q.M).ne_of_adj ha)
    rwa [if_pos ha] at h
  apply gram_obstruction Q f hf c cp 0
  intro i
  change ∑ j, c j * B i j ≤ 0
  by_cases hi0 : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    have h := row_cut Q f hf c (fun i => (cp i).le) 0 ({0,1} : Finset (Fin (n+3))) (by simp)
    change ∑ j, c j * B 0 j ≤ _ at h
    have hz : (0 : Fin (n+3)) ≠ 1 := by intro he; have hh := congrArg Fin.val he; simp at hh
    have c0 : c 0 = 1 := by simp [c]
    have c1 : c 1 = Real.sqrt 2 := by simp [c,N]
    apply h.trans
    change ∑ j ∈ ({0,1} : Finset (Fin (n+3))), c j * B 0 j ≤ 0
    simp only [Finset.sum_insert (by simp : (0 : Fin (n+3)) ∉ ({1} : Finset (Fin (n+3)))), Finset.sum_singleton,hdiag,c0,c1]
    nlinarith [mul_le_mul_of_nonneg_left hl rootpos.le]
  by_cases hiN : i.val = N
  · obtain rfl : i = last := Fin.ext hiN
    have hne : last ≠ prev := by intro he; have hh := congrArg Fin.val he; dsimp [prev,last] at hh; omega
    have h := row_cut Q f hf c (fun i => (cp i).le) last ({last,prev} : Finset _) (by simp)
    apply h.trans
    change ∑ j ∈ ({last,prev} : Finset _), c j * B last j ≤ 0
    have cN : c last = 1 := by simp [c,last,N]
    have cpv : c prev = Real.sqrt 2 := by simp [c,prev,N]
    simp only [Finset.sum_insert (by simpa using hne : last ∉ ({prev} : Finset _)),Finset.sum_singleton,hdiag,cN,cpv]
    rw [hs last prev]
    nlinarith [mul_le_mul_of_nonneg_left hr rootpos.le]
  · let j : Fin (n+3) := ⟨i.val-1,by omega⟩
    let k : Fin (n+3) := ⟨i.val+1,by dsimp [N] at hiN; omega⟩
    have hj : j.val+1=i.val := by dsimp [j]; omega
    have hk : i.val+1=k.val := rfl
    have cij : i ≠ j := fun he => by have hh := congrArg Fin.val he; omega
    have cik : i ≠ k := fun he => by have hh := congrArg Fin.val he; omega
    have cjk : j ≠ k := fun he => by have hh := congrArg Fin.val he; omega
    have ci : c i = Real.sqrt 2 := if_neg (not_or.mpr ⟨hi0,hiN⟩)
    have bleft : c j * B i j ≤ -(Real.sqrt 2/2) := by
      rw [hs i j]
      by_cases h0 : j.val = 0
      · have hj0 : j = (0 : Fin (n+3)) := Fin.ext h0
        have hi : i = 1 := Fin.ext (by rw [h0] at hj; simpa using hj.symm)
        rw [hj0,hi]; simpa [c] using hl
      · have hn : j.val ≠ N := by dsimp [N]; omega
        rw [show c j = Real.sqrt 2 from if_neg (not_or.mpr ⟨h0,hn⟩)]
        linarith [mul_le_mul_of_nonneg_left (hsmall hj) rootpos.le]
    have bright : c k * B i k ≤ -(Real.sqrt 2/2) := by
      by_cases hN : k.val = N
      · have hk2 : k = last := Fin.ext hN
        have hip : i = prev := Fin.ext (by dsimp [N] at hN; dsimp [prev]; omega)
        rw [hk2,hip]; simpa [c,last,N] using hr
      · have h0 : k.val ≠ 0 := by omega
        rw [show c k = Real.sqrt 2 from if_neg (not_or.mpr ⟨h0,hN⟩)]
        linarith [mul_le_mul_of_nonneg_left (hsmall hk) rootpos.le]
    have h := row_cut Q f hf c (fun i => (cp i).le) i ({i,j,k} : Finset _) (by simp)
    apply h.trans
    change ∑ a ∈ ({i,j,k} : Finset _), c a * B i a ≤ 0
    simp only [Finset.sum_insert (by simp [cij,cik] : i ∉ ({j,k} : Finset _)),
      Finset.sum_insert (by simp [cjk] : j ∉ ({k} : Finset _)),Finset.sum_singleton,ci,hdiag]
    linarith

theorem uniq_heavy {Q : CoxFactor} {n : ℕ} (f : Fin n → Q.B) (hf : Function.Injective f)
    (ha : ∀ i j, i.val+1=j.val → (coxeterGraph Q.M).Adj (f i) (f j))
    {i j k l : Fin n} (hij : i.val+1=j.val) (hkl : k.val+1=l.val)
    (h₁ : 4 ≤ Q.M (f i) (f j)) (h₂ : 4 ≤ Q.M (f k) (f l)) : i = k := by
  have ordered {i j k l : Fin n} (hi : i.val+1=j.val) (hk : k.val+1=l.val)
      (hm : i.val < k.val) (h₁ : 4 ≤ Q.M (f i) (f j)) (h₂ : 4 ≤ Q.M (f k) (f l)) : False := by
    let t := k.val-i.val-1
    have ht : i.val+t+1 = k.val := by dsimp [t]; omega
    let shift (p : Fin (t+3)) : Fin n := ⟨i.val + p.val,by omega⟩
    have inj : Function.Injective shift := by intro a b h; have he := congrArg Fin.val h; dsimp [shift] at he; omega
    have hi0 : shift 0 = i := Fin.ext (by simp [shift])
    have hi1 : shift 1 = j := Fin.ext (by simpa [shift] using hi)
    have hk1 : shift ⟨t+1,by omega⟩ = k := Fin.ext (by dsimp [shift]; omega)
    have hk2 : shift (Fin.last (t+2)) = l := Fin.ext (by dsimp [shift]; omega)
    apply no_two_heavy t (f ∘ shift) (hf.comp inj)
    · intro a b h
      apply ha
      change i.val + a.val + 1 = i.val + b.val
      omega
    · simpa only [Function.comp_apply,hi0,hi1] using h₁
    · simpa only [Function.comp_apply,hk1,hk2] using h₂
  apply Fin.ext
  rcases lt_trichotomy i.val k.val with h | h | h
  · exact (ordered hij hkl h h₁ h₂).elim
  · exact h
  · exact (ordered hkl hij h h₂ h₁).elim

theorem adj_iff_ne_two {i j : Q.B} (hne : i ≠ j) :
    (coxeterGraph Q.M).Adj i j ↔ Q.M i j ≠ 2 := by
  exact ⟨fun h => (F19.Glue.coxeterGraph_adj_iff.mp h).2,fun h => F19.Glue.coxeterGraph_adj_iff.mpr ⟨hne,h⟩⟩

theorem diagram_adj {i j : Q.B} (hδ : IsColDiag Q δ) (h : (coxeterGraph Q.M).Adj i j) :
    (coxeterGraph Q.M).Adj (δ i) (δ j) := by
  have hi := (coxeterGraph Q.M).ne_of_adj h
  exact (adj_iff_ne_two Q (δ.injective.ne hi)).2 ((hδ.1 i j) ▸ (adj_iff_ne_two Q hi).1 h)

theorem unbranched_opposition (hδ : IsColDiag Q δ) (hn : δ ≠ 1)
    (hd : ∀ a, (dgNbrs (coxeterGraph Q.M) a).card ≤ 2) : ∀ i, δ i = F16.opp Q.cs Set.univ i := by
  classical
  obtain ⟨a⟩ := Q.irr.1
  obtain ⟨v,hv⟩ := leaf_exists (Q := Q) a
  obtain ⟨n,e,he⟩ := path_enum (coxeterGraph Q.M) v Q.irr.2.preconnected hv hd
  let g := (e.trans δ).trans e.symm
  have hg (i) : e (g i) = δ (e i) := e.apply_symm_apply _
  have hpath i j (h : i.val+1=j.val) := (he i j).2 (Or.inl h)
  have hs (i j) (h : i.val+1=j.val) : (g i).val+1=(g j).val ∨ (g j).val+1=(g i).val := by
    apply (he _ _).1
    rw [hg,hg]
    exact diagram_adj Q δ hδ (hpath i j h)
  have ht (i j) : Q.M (e (g i)) (e (g j)) = Q.M (e i) (e j) := by rw [hg,hg,hδ.1]
  rcases path_rigidity g hs with h | hrev
  · exact (hn (Equiv.ext fun a => by obtain ⟨i,rfl⟩ := e.surjective a; exact (hg i).symm.trans (congrArg e (h i)))).elim
  have hedge (i j : Fin n) (h : i.val+1=j.val) : Q.M (e i) (e j) = 3 := by
    have hadj := hpath i j h
    have hne := (coxeterGraph Q.M).ne_of_adj hadj
    have h2 := (adj_iff_ne_two Q hne).1 hadj
    have h1 := Q.M.off_diagonal (e i) (e j) hne
    have h0 := F16.Glue.coxeterMatrix_ne_zero Q.cs (e i) (e j)
    by_contra h3
    have h4 : 4 ≤ Q.M (e i) (e j) := by omega
    have hstep : (g j).val+1=(g i).val := by have := hrev i; have := hrev j; omega
    have hgi := uniq_heavy (e : Fin n → Q.B) e.injective hpath hstep h
      (by rw [Q.M.symmetric,ht]; exact h4) h4
    have hgj : g i = j := Fin.ext (by have := congrArg Fin.val hgi; omega)
    have hcol := hδ.2 (e i)
    rw [← hg,hgj] at hcol
    exact (F16.Glue.colour_ne_of_adj Q.chi hadj) hcol.symm
  apply path_diagram_opposition Q δ e _ hδ hn
  intro i j
  by_cases hij : i = j
  · subst j; simp
  rw [if_neg hij]
  split_ifs with h
  · rcases h with h | h
    · exact hedge i j h
    · rw [Q.M.symmetric]; exact hedge j i h
  · exact Classical.byContradiction (fun hm => h ((he i j).1 ((adj_iff_ne_two Q (e.injective.ne hij)).2 hm)))

theorem diagram_weights (hδ : IsColDiag Q δ) : ∃ w : Q.B → ℝ, (∀ i, 0 < w i) ∧
    (∀ i, w (δ i) = w i) ∧
    (∀ i (S : Finset Q.B), i ∉ S → ∑ j ∈ S, (-2*form Q (simpleRoot i) (simpleRoot j))*w j < 2*w i) := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let x := ∑ j, ω j
  have hx (i : Q.B) : form Q (simpleRoot i) x = 1 := by
    dsimp only [x,form]
    rw [map_sum]; simp only [hw,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have fixed (σ : Equiv.Perm Q.B) (hs : ∀ i j, Q.M (σ i) (σ j) = Q.M i j) : dlin Q σ x = x := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero Q.cs
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [map_sub]
    change form Q (simpleRoot (σ j)) (Finsupp.mapDomain σ x) - form Q (simpleRoot (σ j)) x = 0
    have H := F49.BaseApi.form_mapDomain σ (fun a b => (hs a b).symm) j x
    exact sub_eq_zero.mpr (H.trans ((hx j).trans (hx (σ j)).symm))
  let w₀ := longest Q.cs Set.univ
  have hneg : grp Q w₀ x = -x := by
    have h := U01Aux.grp_longest_comp_dlin_opp Q x
    rwa [fixed _ (F9.opp_univ_involutive Q.cs).2] at h
  have hp (i) : 0 < x i := by
    let g := Q.cs.simple i * w₀
    have hh := stabilizer_weight_le Q ⊥ x g (fun z hz => by rw [(Submodule.mem_bot ℝ).1 hz]; exact map_zero (grp Q g))
      (fun r hr _ => form_nonneg Q hr.2 (fun j => (by change 0 ≤ form Q (simpleRoot j) x; rw [hx]; norm_num))) ω hw i
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q g x) (ω i) ≤ F16.CoxeterMatrix.geometricForm Q.M x (ω i) at hh
    rw [F44.Orth.form_weight hw,F44.Orth.form_weight hw] at hh
    change (grp Q (Q.cs.simple i * w₀) x) i ≤ x i at hh
    rw [U03Aux.grp_mul,hneg,map_neg] at hh
    change -(F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) x i) ≤ x i at hh
    rw [F16.Glue.geometricRepresentation_simple_apply,show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 1 from hx i] at hh
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,F16.Glue.simpleRoot_apply_self,mul_one] at hh
    linarith
  refine ⟨x,hp,?_,?_⟩
  · intro i
    have h := congrArg (fun z : Q.B →₀ ℝ => z (δ i)) (fixed δ hδ.1)
    change (Finsupp.mapDomain δ x) (δ i) = x (δ i) at h
    rwa [Finsupp.mapDomain_apply_of_injective δ.injective,eq_comm] at h
  · intro i S hi
    have he : (∑ j, x j • (simpleRoot j : Q.B →₀ ℝ)) = x := by
      ext k; simp [simpleRoot,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply]
    have hh := row_cut Q id Function.injective_id (fun j => x j) (fun j => (hp j).le) i (insert i S) (Finset.mem_insert_self ..)
    have H := hx i
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 1 at H
    rw [← he] at H
    simp only [map_sum,map_smul,smul_eq_mul] at H
    simp only [id_eq,Finset.sum_insert hi,F16.Glue.geometricForm_simpleRoot_self,mul_one,H] at hh
    have ha : (∑ j ∈ S, -2 * form Q (simpleRoot i) (simpleRoot j) * x j) =
        -2*(∑ j ∈ S, x j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; unfold form; ring
    rw [ha]; linarith

theorem nbr_card_perm (σ : Equiv.Perm Q.B) (hm : ∀ i j, Q.M (σ i) (σ j) = Q.M i j) (a : Q.B) :
    (dgNbrs (coxeterGraph Q.M) (σ a)).card = (dgNbrs (coxeterGraph Q.M) a).card := by
  classical
  suffices H : dgNbrs (coxeterGraph Q.M) (σ a) = (dgNbrs (coxeterGraph Q.M) a).image σ by
    rw [H,Finset.card_image_of_injective _ σ.injective]
  ext b
  obtain ⟨i,rfl⟩ := σ.surjective b
  simp only [dgNbrs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  have he : (∃ k, (coxeterGraph Q.M).Adj a k ∧ σ k = σ i) ↔ (coxeterGraph Q.M).Adj a i :=
    ⟨by rintro ⟨k,h,he⟩; exact σ.injective he ▸ h,fun h => ⟨i,h,rfl⟩⟩
  rw [he]
  by_cases h : a = i
  · subst i; exact ⟨fun h => ((coxeterGraph Q.M).ne_of_adj h rfl).elim,fun h => ((coxeterGraph Q.M).ne_of_adj h rfl).elim⟩
  · rw [adj_iff_ne_two Q (σ.injective.ne h),adj_iff_ne_two Q h,hm]

theorem propagate_from_branch (hδ : IsColDiag Q δ) (a : Q.B) (ha : 3 ≤ (dgNbrs (coxeterGraph Q.M) a).card)
    (hA : δ a = a) (M : Finset Q.B)
    (hM : ∀ v ∈ M, ∀ z, (coxeterGraph Q.M).Adj v z → z = a)
    (hh : ∀ z, (coxeterGraph Q.M).Adj a z → z ∈ M ∨ δ z = z) :
    ∀ z, z ∈ M ∨ δ z = z := by
  classical
  let G := coxeterGraph Q.M
  let P (v : Q.B) := v ∈ M ∨ (δ v = v ∧ ∀ z, G.Adj v z → z ∈ M ∨ δ z = z)
  have h0 : P a := Or.inr ⟨hA,hh⟩
  have step (v z : Q.B) (h : G.Adj v z) (hv : P v) : P z := by
    by_cases hz : z = a
    · exact hz ▸ h0
    rcases hv with hv | ⟨hfix,hnb⟩
    · exact (hz (hM v hv z h)).elim
    rcases hnb z h with hh | he
    · exact Or.inl hh
    refine Or.inr ⟨he,?_⟩
    intro k hk
    by_cases hc : k = v
    · exact Or.inr (hc ▸ hfix)
    have hdeg : (dgNbrs G z).card ≤ 2 := by
      by_contra! h
      exact hz (U22iAux.Diagram.dgBranch_unique Q (show 3 ≤ (dgNbrs G z).card by omega) ha)
    have hne : δ k ≠ v := fun hh => hc (δ.injective (hh.trans hfix.symm))
    have hh := diagram_adj Q δ hδ hk
    rw [he] at hh
    exact Or.inr ((at_most_two G hdeg h.symm hk hh (Ne.symm hc)).resolve_left hne)
  have walk {v z : Q.B} (p : G.Walk v z) : P v → P z := by
    induction p with
    | nil => exact id
    | cons h w ih => exact fun hv => ih (step _ _ h hv)
  intro z
  exact (walk (Q.irr.2.preconnected a z).some h0).imp_right And.left

theorem affine_arm_lengths {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) (hw : ∀ i (S : Finset V), (∀ z ∈ S, G.Adj i z) → ∑ z ∈ S, w z < 2*w i)
    (a t u b x : V) (h3 : t ≠ u ∧ t ≠ b ∧ u ≠ b) (hxa : x ≠ a)
    (hat : G.Adj a t) (hau : G.Adj a u) (hab : G.Adj a b) (htx : G.Adj t x) (heq : w t = w u) :
    (∀ z, G.Adj x z → z = t) ∧ (∀ z, G.Adj b z → z = a) := by
  classical
  have one (i k) (hi : G.Adj i k) : w k < 2*w i := by simpa using hw i {k} (by simpa using hi)
  have two (i k l : V) (hne : k ≠ l) (h : G.Adj i k) (h' : G.Adj i l) : w k+w l < 2*w i := by
    simpa [hne] using hw i {k,l} (by simpa using And.intro h h')
  have H : w t+w u+w b < 2*w a := by
    simpa [h3.1,h3.2.1,h3.2.2,add_assoc] using hw a {t,u,b} (by simpa using And.intro hat (And.intro hau hab))
  have Ht := two t a x hxa.symm hat.symm htx
  have Hx := one x t htx.symm
  have Hb := one b a hab.symm
  constructor
  · intro z hz
    by_contra he
    linarith [two x t z (Ne.symm he) htx.symm hz,one z x hz.symm]
  · intro z hz
    by_contra he
    linarith [two b a z (Ne.symm he) hab.symm hz,one z b hz.symm]

/-- The square of twice a bond value of order at least four is at least two. -/
theorem heavy_square (Q : CoxFactor) (i j : Q.B) (h : 4 ≤ Q.M i j) :
    2 ≤ (-2 * form Q (simpleRoot i) (simpleRoot j)) ^ 2 := by
  have hh : form Q (simpleRoot i) (simpleRoot j) ≤ -(Real.sqrt 2 / 2) := heavy_bound Q i j h
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2:ℝ)
  nlinarith

/-- **Two exchanged arms of length two.** Let `S` and `T` be linear maps with `S p = -p`, `S q = q + p`, `T q = -q`,
`T p = p + q` (the two reflections of the plane of `p` and `q`). Then `(S T)^3` and `(T S)^3` fix `p`. -/
theorem plane_cube {V : Type} [AddCommGroup V] [Module ℝ V] (S T : V →ₗ[ℝ] V) {p q : V}
    (h1 : S p = -p) (h2 : S q = q + p) (h3 : T q = -q) (h4 : T p = p + q) :
    S (T (S (T (S (T p))))) = p ∧ T (S (T (S (T (S p))))) = p := by
  constructor <;> simp only [map_add,map_neg,h1,h2,h3,h4] <;> abel

theorem fixed_pow (g : Q.G) {p : Q.B →₀ ℝ} (h : grp Q g p = p) (n : ℕ) : grp Q (g^n) p = p := by
  induction n with
  | zero => rw [pow_zero,U03Aux.grp_one]
  | succ n ih => rw [pow_succ,U03Aux.grp_mul,h,ih]

set_option maxHeartbeats 1800000 in
/-- A diagram involution `δ` with two moved pairs is the opposition involution `P` (branch case; no list of diagrams, no table).
 Let `a` be the branch node. It is the only branch node, so `δ` and `P` fix it. Since `P a = a`, the Coxeter number
`h` is even, `P` keeps the colours, and the longest element is `w = c^(h/2)`, where `c` is the bipartite Coxeter element.
(1) `δ` moves a neighbour `t` of `a`; put `u = δ t`, and let `b` be the third neighbour, so `δ b = b`. If `t` were a leaf, then
`{t, u}` would be the only moved pair. So `t` has a second neighbour `x`; put `y = δ x`.
(2) There is a positive weight `w_i`, constant on `δ`-orbits, with `sum_(j in S) k_ij w_j < 2 w_i` for each `S` that does not hold
`i`, where `k_ij = -2 (α_i, α_j)`. It follows that `x`, `y` and `b` are leaves. The bond `k = k_tx` satisfies
`w_a + k w_x < 2 w_t`, `k w_t < 2 w_x`, `2 w_t + w_b < 2 w_a` and `w_a < 2 w_b`. If the order of the bond is at least 4, then
`k^2 >= 2`, so `2 w_t <= k^2 w_t <= 2 k w_x < 4 w_t - 2 w_a`, so `w_a < w_t`. But `4 w_t < 3 w_a`. So the bond is simple.
(3) Put `v = α_t - α_u` and `z = α_x - α_y`. The two colour products act on the plane of `v` and `z` by `v -> -v, z -> z + v` and by
`z -> -z, v -> v + z`. So `c^3 v = v`.
(4) `P` maps the neighbours of `a` to neighbours of `a`, and `t` and `u` do not go to the leaf `b`. If `P t = t`, then `P u = u`, so
`w v = -v` and `w^3 v = -v`. But `w^3 = (c^3)^(h/2)` fixes `v`, and `v` is not 0. Contradiction.
(5) So `P t = u`, `P u = t` and `P b = b`. The colour-preserving automorphism `δ P` fixes `a` and all its neighbours. All other nodes
have at most two neighbours, so `δ P` fixes each node of the connected diagram. Hence `P = δ`. -/
theorem branched_opposition (hδ : IsColDiag Q δ) (h2 : δ*δ=1)
    (p q : Q.B) (hp : δ p ≠ p) (hq : δ q ≠ q) (hqp : q ≠ p) (hqs : q ≠ δ p)
    (a : Q.B) (ha : 3 ≤ (dgNbrs (coxeterGraph Q.M) a).card) : ∀ i, δ i = F16.opp Q.cs Set.univ i := by
  classical
  let G := coxeterGraph Q.M
  have hA : δ a = a := U22iAux.Diagram.dgBranch_unique Q (by rw [nbr_card_perm Q δ hδ.1]; exact ha) ha
  have inv (i) : δ (δ i) = i := U18Aux.perm_inv_apply δ h2 i
  have H : ∃ t, G.Adj a t ∧ δ t ≠ t := by
    by_contra! hall
    have h := propagate_from_branch Q δ hδ a ha hA ∅ (by simp) (fun z hz => Or.inr (hall _ hz)) p
    exact hp (h.resolve_left (Finset.notMem_empty _))
  obtain ⟨t,hat,ht⟩ := H
  let u := δ t
  have htu : t ≠ u := Ne.symm ht
  have hu : δ u = t := inv t
  have hau : G.Adj a u := by simpa only [hA] using diagram_adj Q δ hδ hat
  have mem (z) : z ∈ dgNbrs G a ↔ G.Adj a z := by simp [dgNbrs]
  obtain ⟨b,hab,hbt,hbu⟩ : ∃ b, G.Adj a b ∧ b ≠ t ∧ b ≠ u := by
    by_contra! h
    have hsub : dgNbrs G a ⊆ {t,u} := by
      intro z hz; by_cases he : z = t
      · simp [he]
      · simp [h z ((mem z).1 hz) he]
    have hh := Finset.card_le_card hsub
    simp [htu] at hh
    exact (by have H : 3 ≤ (dgNbrs G a).card := ha; omega)
  have sub : ({t,u,b} : Finset Q.B) ⊆ dgNbrs G a :=
    Finset.insert_subset ((mem _).2 hat) (Finset.insert_subset ((mem _).2 hau) (Finset.singleton_subset_iff.mpr ((mem _).2 hab)))
  have hN : ({t,u,b} : Finset Q.B) = dgNbrs G a :=
    Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_insert_of_notMem (by simp [htu,hbt.symm]),Finset.card_insert_of_notMem (by simp [hbu.symm]),Finset.card_singleton]
      exact U04Aux.dgDegree_le_three Q a)
  have hrowa (z) : G.Adj a z ↔ z = t ∨ z = u ∨ z = b := by rw [← mem,← hN]; simp
  have hb : δ b = b := by
    have hh := (hrowa _).1 (show G.Adj a (δ b) by simpa only [hA] using diagram_adj Q δ hδ hab)
    exact (hh.resolve_left (fun h => hbu (δ.injective (h.trans hu.symm)))).resolve_left (fun h => hbt (δ.injective h))
  have htbranch : ∃ x, G.Adj t x ∧ x ≠ a := by
    by_contra! hn
    have hnu (z) (h : G.Adj u z) : z = a := by
      have hh := diagram_adj Q δ hδ h
      rw [hu] at hh
      exact δ.injective ((hn _ hh).trans hA.symm)
    have HM (v) (hv : v ∈ ({t,u} : Finset Q.B)) (z) (hz : G.Adj v z) : z = a := by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hn _ hz
      · obtain rfl := Finset.mem_singleton.mp hv
        exact hnu _ hz
    have HH := propagate_from_branch Q δ hδ a ha hA {t,u} HM (fun z hz => by
      rcases (hrowa z).1 hz with rfl|rfl|rfl <;> simp [hb])
    have p' := (HH p).resolve_right hp
    have q' := (HH q).resolve_right hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at p' q'
    rcases p' with h | h <;> rcases q' with h' | h'
    · exact hqp (h'.trans h.symm)
    · exact hqs (by rw [h',h])
    · exact hqs (by rw [h',h,hu])
    · exact hqp (h'.trans h.symm)
  obtain ⟨x,htx,hxa⟩ := htbranch
  let y := δ x
  have huy : G.Adj u y := diagram_adj Q δ hδ htx
  have hy : δ y = x := inv x
  have hya : y ≠ a := fun h => hxa (δ.injective (h.trans hA.symm))
  obtain ⟨w,hpW,hW,hbound⟩ := diagram_weights Q δ hδ
  have hsum (i : Q.B) (S : Finset Q.B) (hs : ∀ z ∈ S, G.Adj i z) : ∑ z ∈ S, w z < 2*w i := by
    have hn : i ∉ S := fun h => G.ne_of_adj (hs i h) rfl
    apply lt_of_le_of_lt _ (hbound i S hn)
    apply Finset.sum_le_sum
    intro z hz
    have hh := dgOffDiag Q i z (G.ne_of_adj (hs z hz))
    rw [if_pos (hs z hz)] at hh
    change _ ≤ (-2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot z)) * _
    nlinarith [mul_nonneg (show 0 ≤ -2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot z) - 1 by linarith) (hpW z).le]
  obtain ⟨hxend,hbend⟩ := affine_arm_lengths G w hsum a t u b x ⟨htu,hbt.symm,hbu.symm⟩ hxa hat hau hab htx (hW t).symm
  have hyend (z) (h : G.Adj y z) : z = u := by
    have hh := diagram_adj Q δ hδ h; rw [hy] at hh
    exact δ.injective ((hxend _ hh).trans hu.symm)
  have hxy : x ≠ y := fun he => htu (hxend _ (by simpa only [he] using huy.symm)).symm
  have deg (z : Q.B) (hz : G.Adj a z) : (dgNbrs G z).card ≤ 2 := by
    by_contra! h; exact G.ne_of_adj hz (U22iAux.Diagram.dgBranch_unique Q ha (show 3 ≤ (dgNbrs G z).card by omega))
  have hrowt (z) : G.Adj t z ↔ z=a ∨ z=x :=
    ⟨fun h => at_most_two G (deg t hat) hat.symm htx h hxa.symm,by rintro (rfl|rfl); exact hat.symm; exact htx⟩
  have hrowu (z) : G.Adj u z ↔ z=a ∨ z=y :=
    ⟨fun h => at_most_two G (deg u hau) hau.symm huy h hya.symm,by rintro (rfl|rfl); exact hau.symm; exact huy⟩
  have hrowx (z) : G.Adj x z ↔ z=t := ⟨hxend z,fun h => h ▸ htx.symm⟩
  have hrowy (z) : G.Adj y z ↔ z=u := ⟨hyend z,fun h => h ▸ huy.symm⟩
  have hrowb (z) : G.Adj b z ↔ z=a := ⟨hbend z,fun h => h ▸ hab.symm⟩
  let P := U01Aux.oppPerm Q
  have hPM : ∀ i j, Q.M (P i) (P j) = Q.M i j := (F9.opp_univ_involutive Q.cs).2
  have hPP : ∀ i, P (P i) = i := (F9.opp_univ_involutive Q.cs).1
  have hPa : P a = a := U22iAux.Diagram.dgBranch_unique Q (by rw [nbr_card_perm Q P hPM]; exact ha) ha
  have hEven : Even Q.chi.order := by
    by_contra ho
    exact (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 (Nat.not_even_iff_odd.mp ho) a hPa
  have hPcol : ∀ i, Q.chi.colour (P i) = Q.chi.colour i :=
    (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).1.mp hEven
  have hPd : IsColDiag Q P := ⟨hPM,hPcol⟩
  have hPadj {i j : Q.B} (h : G.Adj i j) : G.Adj (P i) (P j) := diagram_adj Q P hPd h
  have hPt : P t ≠ b := by
    intro he
    have h := hPadj htx
    rw [he] at h
    exact hxa (P.injective ((hbend _ h).trans hPa.symm))
  have hPu : P u ≠ b := by
    intro he
    have h := hPadj huy
    rw [he] at h
    exact hya (P.injective ((hbend _ h).trans hPa.symm))
  have hPt' : P t = t ∨ P t = u := by
    have h := (hrowa _).1 (show G.Adj a (P t) by simpa only [hPa] using hPadj hat)
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hPt h).elim
  have hPu' : P u = t ∨ P u = u := by
    have h := (hrowa _).1 (show G.Adj a (P u) by simpa only [hPa] using hPadj hau)
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hPu h).elim
  rcases hPt' with hPt' | hPt'
  · -- the opposition fixes both neighbours: contradiction
    exfalso
    have hPuu : P u = u := hPu'.resolve_left (fun h => htu (P.injective (hPt'.trans h.symm)))
    have symm (i j : Q.B) : form Q (simpleRoot i) (simpleRoot j) = form Q (simpleRoot j) (simpleRoot i) :=
      F16.Glue.geometricForm_comm _ _
    have dinv (i j : Q.B) : form Q (simpleRoot (δ i)) (simpleRoot (δ j)) = form Q (simpleRoot i) (simpleRoot j) := by
      unfold form
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,F16.Glue.geometricForm_simpleRoot_simpleRoot,hδ.1]
    have zero {i j : Q.B} (hne : i ≠ j) (h : ¬ G.Adj i j) : form Q (simpleRoot i) (simpleRoot j) = 0 := by
      have hm : Q.M i j = 2 := by
        by_contra hh
        exact h ((adj_iff_ne_two Q hne).2 hh)
      unfold form
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,hm]
      norm_num [Real.cos_pi_div_two]
    -- the bond between `t` and `x` is simple
    have htx3 : Q.M t x = 3 := by
      have hne := G.ne_of_adj htx
      have h0 := F16.Glue.coxeterMatrix_ne_zero Q.cs t x
      have h1 := Q.M.off_diagonal t x hne
      have h2' := (adj_iff_ne_two Q hne).1 htx
      by_contra hn
      have hk := heavy_square Q t x (by omega)
      set k := -2 * form Q (simpleRoot t) (simpleRoot x) with hkdef
      have hk0 : 0 ≤ k := by
        have hh := dgOffDiag Q t x hne
        rw [if_pos htx] at hh
        change form Q (simpleRoot t) (simpleRoot x) ≤ _ at hh
        rw [hkdef]; linarith
      have hta : 1 ≤ -2 * form Q (simpleRoot t) (simpleRoot a) := by
        have hh := dgOffDiag Q t a hat.symm.ne
        rw [if_pos hat.symm] at hh
        change form Q (simpleRoot t) (simpleRoot a) ≤ _ at hh
        linarith
      have r1 := hbound t {a,x} (by simp [hat.symm.ne,hne])
      rw [Finset.sum_pair (Ne.symm hxa),← hkdef] at r1
      have r2 := hbound x {t} (by simpa using hne.symm)
      rw [Finset.sum_singleton,symm x t,← hkdef] at r2
      have r3 := hsum a {t,u,b} (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; exact (hrowa z).2 hz)
      rw [Finset.sum_insert (by simp [htu,hbt.symm]),Finset.sum_pair hbu.symm] at r3
      have r4 := hsum b {a} (by simpa using hab.symm)
      rw [Finset.sum_singleton] at r4
      have hwt : w u = w t := hW t
      have wa := hpW a
      have wt := hpW t
      have m1 : w a ≤ (-2 * form Q (simpleRoot t) (simpleRoot a)) * w a := by nlinarith
      have m2 : k * (k * w t) ≤ k * (2 * w x) := mul_le_mul_of_nonneg_left r2.le hk0
      have m3 : 2 * w t ≤ k ^ 2 * w t := mul_le_mul_of_nonneg_right hk wt.le
      nlinarith
    have ftx : form Q (simpleRoot t) (simpleRoot x) = -(1/2) := by
      unfold form
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,htx3]
      norm_num [Real.cos_pi_div_three]
    have fuy : form Q (simpleRoot u) (simpleRoot y) = -(1/2) := (dinv t x).trans ftx
    have flip {i j : Q.B} (h : G.Adj i j) : Q.chi.colour j = !Q.chi.colour i := by
      have hh := F16.Glue.colour_ne_of_adj Q.chi h
      cases h1 : Q.chi.colour i <;> cases h2 : Q.chi.colour j <;> simp_all
    let d := Q.chi.colour t
    have ct : Q.chi.colour t = d := rfl
    have cu : Q.chi.colour u = d := hδ.2 t
    have cx : Q.chi.colour x = !d := flip htx
    have cy : Q.chi.colour y = !d := (hδ.2 x).trans cx
    have hdd : (!d) ≠ d := by cases d <;> decide
    have hty : ¬ G.Adj t y := fun h => htu (hyend _ h.symm)
    have hux : ¬ G.Adj u x := fun h => htu (hxend _ h.symm).symm
    have nty : t ≠ y := fun h => hdd (cy.symm.trans ((congrArg Q.chi.colour h).symm.trans ct))
    have nux : u ≠ x := fun h => hdd (cx.symm.trans ((congrArg Q.chi.colour h).symm.trans cu))
    let v : Q.B →₀ ℝ := simpleRoot t - simpleRoot u
    let z : Q.B →₀ ℝ := simpleRoot x - simpleRoot y
    let S := grp Q (Q.chi.prod d)
    let T := grp Q (Q.chi.prod (!d))
    have own (i : Q.B) (e : Bool) (h : Q.chi.colour i = e) :
        grp Q (Q.chi.prod e) (simpleRoot i) = -simpleRoot i := h ▸ U09b2Aux.own_colour_neg Q i
    have e1 : S v = -v := by
      change grp Q _ (simpleRoot t - simpleRoot u) = -(simpleRoot t - simpleRoot u)
      rw [map_sub,own t d ct,own u d cu]; abel
    have e3 : T z = -z := by
      change grp Q _ (simpleRoot x - simpleRoot y) = -(simpleRoot x - simpleRoot y)
      rw [map_sub,own x _ cx,own y _ cy]; abel
    have bsub (r s j : Q.B) : bf Q (simpleRoot r - simpleRoot s) (simpleRoot j) =
        form Q (simpleRoot r) (simpleRoot j) - form Q (simpleRoot s) (simpleRoot j) := by
      unfold bf form
      rw [map_sub,LinearMap.sub_apply]
    have e2 : S z = z + v := by
      ext j
      change grp Q (Q.chi.prod d) z j = _
      rw [U09b2Aux.colour_act,Finsupp.add_apply,bsub]
      by_cases hj : Q.chi.colour j = d
      · rw [if_pos hj]
        have njx : x ≠ j := fun h => hdd (cx.symm.trans ((congrArg Q.chi.colour h).trans hj))
        have njy : y ≠ j := fun h => hdd (cy.symm.trans ((congrArg Q.chi.colour h).trans hj))
        by_cases hjt : j = t
        · subst hjt
          rw [symm x j,ftx,symm y j,zero nty hty]
          simp [v,simpleRoot,Finsupp.single_apply,Ne.symm htu] <;> ring
        by_cases hju : j = u
        · subst hju
          rw [symm y _,fuy,symm x _,zero nux hux]
          simp [v,simpleRoot,Finsupp.single_apply,htu] <;> ring
        rw [zero njx (fun h => hjt (hxend _ h)),zero njy (fun h => hju (hyend _ h))]
        simp [v,simpleRoot,Finsupp.single_apply,Ne.symm hjt,Ne.symm hju]
      · rw [if_neg hj]
        have njt : t ≠ j := fun h => hj ((congrArg Q.chi.colour h).symm.trans ct)
        have nju : u ≠ j := fun h => hj ((congrArg Q.chi.colour h).symm.trans cu)
        simp [v,simpleRoot,Finsupp.single_apply,njt,nju]
    have e4 : T v = v + z := by
      ext j
      change grp Q (Q.chi.prod (!d)) v j = _
      rw [U09b2Aux.colour_act,Finsupp.add_apply,bsub]
      by_cases hj : Q.chi.colour j = !d
      · rw [if_pos hj]
        have njt : t ≠ j := fun h => hdd (hj.symm.trans ((congrArg Q.chi.colour h).symm.trans ct))
        have nju : u ≠ j := fun h => hdd (hj.symm.trans ((congrArg Q.chi.colour h).symm.trans cu))
        by_cases hjx : j = x
        · subst hjx
          rw [ftx,zero nux hux]
          simp [z,simpleRoot,Finsupp.single_apply,Ne.symm hxy] <;> ring
        by_cases hjy : j = y
        · subst hjy
          rw [fuy,zero nty hty]
          simp [z,simpleRoot,Finsupp.single_apply,hxy] <;> ring
        have same : form Q (simpleRoot t) (simpleRoot j) = form Q (simpleRoot u) (simpleRoot j) := by
          by_cases hja : j = a
          · subst hja
            have h := dinv t j
            rw [hA] at h
            exact h.symm
          · rw [zero njt (fun h => ((hrowt _).1 h).elim hja hjx),zero nju (fun h => ((hrowu _).1 h).elim hja hjy)]
        rw [same]
        simp [z,simpleRoot,Finsupp.single_apply,Ne.symm hjx,Ne.symm hjy]
      · rw [if_neg hj]
        have njx : x ≠ j := fun h => hj ((congrArg Q.chi.colour h).symm.trans cx)
        have njy : y ≠ j := fun h => hj ((congrArg Q.chi.colour h).symm.trans cy)
        simp [z,simpleRoot,Finsupp.single_apply,njx,njy]
    obtain ⟨k1,k2⟩ := plane_cube S T e1 e2 e3 e4
    let c := Q.chi.prod true * Q.chi.prod false
    have hc : grp Q (c^3) v = v := by
      have hh : grp Q (c^3) v = grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (grp Q (Q.chi.prod true)
          (grp Q (Q.chi.prod false) (grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) v))))) := by
        rw [show c^3 = c*(c*c) by rw [pow_succ',pow_two]]
        simp only [c,U03Aux.grp_mul]
      rw [hh]
      cases hd : d
      · simpa only [S,T,hd,Bool.not_false] using k2
      · simpa only [S,T,hd,Bool.not_true] using k1
    obtain ⟨m,hm⟩ := hEven
    have hlong : longest Q.cs Set.univ = c^m := U04Aux.Extreme.HalfTurn.longest_power Q (by omega)
    have hneg : grp Q (longest Q.cs Set.univ) v = -v := by
      have hs (i : Q.B) : grp Q (longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot (P i) :=
        F9.longest_simpleRoot Q.cs i
      change grp Q _ (simpleRoot t - simpleRoot u) = -(simpleRoot t - simpleRoot u)
      rw [map_sub,hs,hs,hPt',hPuu]; abel
    have hcube : grp Q ((c^m)^3) v = -v := by
      rw [← hlong,show (longest Q.cs Set.univ)^3 = longest Q.cs Set.univ * (longest Q.cs Set.univ * longest Q.cs Set.univ) by
        rw [pow_succ',pow_two],U03Aux.grp_mul,U03Aux.grp_mul]
      simp only [hneg,map_neg,neg_neg]
    rw [← pow_mul,mul_comm,pow_mul,fixed_pow Q _ hc] at hcube
    have H := congrArg (fun f : Q.B →₀ ℝ => f t) hcube
    simp [v,simpleRoot,Finsupp.single_apply,Ne.symm htu] at H
    norm_num at H
  · -- the opposition exchanges `t` and `u`: it agrees with `δ`
    have hPut : P u = t := by rw [← hPt',hPP]
    have hPb : P b = b := by
      have h := (hrowa _).1 (show G.Adj a (P b) by simpa only [hPa] using hPadj hab)
      rcases h with h | h | h
      · exact (hbu (P.injective (h.trans hPut.symm))).elim
      · exact (hbt (P.injective (h.trans hPt'.symm))).elim
      · exact h
    let σ : Equiv.Perm Q.B := P.trans δ
    have hσ : IsColDiag Q σ := ⟨fun i j => (hδ.1 (P i) (P j)).trans (hPM i j),fun i => (hδ.2 (P i)).trans (hPcol i)⟩
    have hσa : σ a = a := (congrArg δ hPa).trans hA
    have h := propagate_from_branch Q σ hσ a ha hσa ∅ (by simp) (fun i hi => Or.inr (by
      rcases (hrowa i).1 hi with rfl | rfl | rfl
      · exact (congrArg δ hPt').trans hu
      · exact congrArg δ hPut
      · exact (congrArg δ hPb).trans hb))
    intro i
    have hi : δ (P i) = i := (h i).resolve_left (Finset.notMem_empty _)
    have hh := congrArg δ hi
    rw [inv] at hh
    exact hh.symm

end EndDiagram

theorem component_orbits : ComponentOrbitDecomposition := by
  apply component_orbits_of_classification
  apply classify_by_moved_pairs
  intro Q δ hδ h2 p q hp hq hqp hqδp i
  by_cases hd : ∀ a, (U22iAux.Diagram.dgNbrs (coxeterGraph Q.M) a).card ≤ 2
  · exact EndDiagram.unbranched_opposition Q δ hδ (fun he => hp (he ▸ rfl)) hd i
  · push_neg at hd
    obtain ⟨a,ha⟩ := hd
    exact EndDiagram.branched_opposition Q δ hδ h2 p q hp hq hqp hqδp a (by omega) i

end HXRF.T6TWAux

theorem unitProof_T6TW : HXT6.T6TW := HXRF.T6TWAux.of_component_orbits HXRF.T6TWAux.component_orbits

namespace HXRF.FDRELAux

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

theorem ONEBLOCK (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G)
    (hb : IsBlockMin Q L b 1) :
    Ublk Q F u 1 L b = Ublk Q F u 1 L (cw Q)⁻¹ := by
  classical
  obtain ⟨g, hg, he⟩ := hb.1
  have hgb : g * b = (cw Q)⁻¹ := calc
    g * b = (g * b * cw Q) * (cw Q)⁻¹ := by group
    _ = (cw Q)⁻¹ := by rw [← he, one_mul]
  rw [← hgb]
  ext σ
  simp only [Ublk, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h, hh, hs⟩
    refine ⟨h * g⁻¹, (parabolic Q.cs ↑L).mul_mem hh ((parabolic Q.cs ↑L).inv_mem hg), ?_⟩
    rwa [show h * g⁻¹ * (g * b) = h * b by group]
  · rintro ⟨h, hh, hs⟩
    exact ⟨h * g, (parabolic Q.cs ↑L).mul_mem hh hg, by rwa [mul_assoc]⟩

theorem JINL (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G)
    (hn : IsNF Q L u 1) (hb : IsBlockMin Q L b 1) (hc : IsCoreBlock Q F u 1 L b 1) :
    ∀ k, InJ Q F k → k ∈ L := by
  classical
  intro k hk
  by_contra hout
  have hneg := (U04Aux.Extreme.negativeTypes_coordinates Q F u L b 1 hn hb k).2
    ⟨hk, fun i => by
      have hne : i.val ≠ k := fun e => hout (e ▸ i.property)
      simp [U22sAux.grp_one, simpleRoot, hne, Ne.symm hne]⟩
  simpa [U04Aux.negativeTypes, hc.1] using hneg

theorem DIMEQ (hub : UB0) (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (hn : IsNF Q L u 1) : dim (piece Q (some F) u 1) + 1 = (rhoL Q F L u : ℤ) := by
  have hD : ∀ n, DimRhoBelow n := by
    intro n
    induction n with
    | zero => exact fun Q F u L h _ => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      exact unitProof_DimStep hub unitProof_DimLowerJL (n + 1)
        (unitProof_NLinkStep unitProof_RhoInv n ih)
  exact hD (Fintype.card Q.B + 1) Q F u L (Nat.lt_succ_self _) hn

theorem full_block (Q : CoxFactor) (F : Refl) (u b : Q.G) :
    Ublk Q F u 1 Finset.univ b = piece Q (some F) u 1 := by
  classical
  ext σ
  constructor
  · exact fun hs => (Finset.mem_filter.mp hs).1
  · intro hs
    obtain ⟨w, hw⟩ := U03Aux.face_in_sheet hs
    refine Finset.mem_filter.mpr ⟨hs, w * b⁻¹, ?_, ?_⟩
    · rw [Finset.coe_univ, F16.Glue.parabolic_univ]
      exact Subgroup.mem_top _
    · simpa [mul_assoc] using hw

/-- Conjugation by a parabolic element carries a face to the same block in
the conjugate member and preserves its number of atoms. -/
theorem move_block_face (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b w : Q.G) (hw : w ∈ parabolic Q.cs ↑L) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Ublk Q F u 1 L b) :
    ∃ τ ∈ Ublk Q F (w * u * w⁻¹) 1 L b, τ.card = σ.card := by
  classical
  obtain ⟨hK, h, hh, hs⟩ := Finset.mem_filter.mp hσ
  refine ⟨U04Aux.moveFace Q w σ, Finset.mem_filter.mpr ⟨
    (U04Aux.moveFace_piece Q F u w σ).2 hK, w * h,
    (parabolic Q.cs ↑L).mul_mem hw hh, ?_⟩, ?_⟩
  · rw [mul_assoc]
    exact (U04Aux.moveFace_sheet Q w (h * b) σ).2 hs
  · unfold U04Aux.moveFace
    apply Finset.card_image_of_injective
    exact (U02Aux.atomEquiv (U02Aux.actEquiv Q w)).injective

theorem LOWER (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (hn : IsNF Q L u 1) (hj : ∀ j, InJ Q F j → j ∈ L) :
    ∃ σ ∈ Ublk Q F u 1 L (cw Q)⁻¹, rhoL Q F L u ≤ σ.card := by
  classical
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image (Ublk Q F u 1 L (cw Q)⁻¹) Finset.card
    ⟨∅, U04Aux.empty_in_block Q F u L (cw Q)⁻¹⟩
  refine ⟨σ, hσ, ?_⟩
  by_cases hL : L = Finset.univ
  · subst L
    rw [full_block] at hmax
    have hsup : (piece Q (some F) u 1).sup Finset.card ≤ σ.card := Finset.sup_le hmax
    have hd := unitProof_DimLowerJL Q F u Finset.univ hn hj
    unfold dim at hd
    omega
  have hempty : (Finset.univ.filter (fun j => InJ Q F j ∧ j ∉ L)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j h
    obtain ⟨hy, hno⟩ := (Finset.mem_filter.mp h).2
    exact hno (hj j hy)
  rw [rhoL, hempty, Finset.card_empty, zero_add, NstarL]
  apply csSup_le
  · exact ⟨_, 1, (parabolic Q.cs ↑L).one_mem, rfl⟩
  · rintro n ⟨g, hg, rfl⟩
    let P := parabolic Q.cs (↑L : Set Q.B)
    have hy : g * u * g⁻¹ ∈ P := P.mul_mem (P.mul_mem hg hn.2.1) (P.inv_mem hg)
    have carrier : U22tAux.ParabolicRootCarrier3 :=
      U22tAux.parabolicRootCarrier3_of_restriction U22tAux.rootFanCarriers3
        (U22tAux.rootConeRestriction3_of_nodeDeletion U22tAux.rootFanCarriers3
          (U22tAux.nodeDeletionCompat3_of_positive
            (U22tAux.positiveNodeDeletion3_of_cluster_congruence4 U22tAux.clusterChamberCongruence5)))
    obtain ⟨s, hs, hcount⟩ := U22tAux.counted_firstBlock_of_rootCarrier3 carrier Q F L _ hy hj hL
    obtain ⟨t, ht, heq⟩ := move_block_face Q F _ L (cw Q)⁻¹ g⁻¹ (P.inv_mem hg) hs
    rw [show g⁻¹ * (g * u * g⁻¹) * (g⁻¹)⁻¹ = u by group] at ht
    exact hcount.trans (heq ▸ hmax t ht)

theorem firstDim_of_ub0 (hub : UB0) : FirstDim := by
  classical
  intro Q F u L hn _ b hb hc
  obtain ⟨σ, hσ, hcount⟩ := LOWER Q F u L hn (JINL Q F u L b hn hb hc)
  rw [← ONEBLOCK Q F u L b hb] at hσ
  have hlow : rhoL Q F L u ≤ (Ublk Q F u 1 L b).sup Finset.card := hcount.trans (Finset.le_sup hσ)
  have hupp : (Ublk Q F u 1 L b).sup Finset.card ≤ (piece Q (some F) u 1).sup Finset.card :=
    Finset.sup_mono (Finset.filter_subset _ _)
  have hd := DIMEQ hub Q F u L hn
  unfold dim at hd ⊢
  omega

end HXRF.FDRELAux

theorem unitProof_FDREL : HXFD.FDREL := by
  exact HXRF.FDRELAux.firstDim_of_ub0

namespace LD1Aux

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem cdim_mono {V : Type*} {X Y : Finset (Finset V)} (h : X ⊆ Y) :
    TWC.cdim X ≤ TWC.cdim Y := by
  unfold TWC.cdim
  gcongr

theorem DIMS_le {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (v : W)
    (D : Equiv.Perm B) (L : Finset B) :
    TWC.cdim (TWF.Ufirst cs χ F v D L) ≤ TWC.cdim (TWM.Ktw cs χ F v D) :=
  by
    classical
    exact cdim_mono (Finset.filter_subset _ _)

section FirstBlock

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (v : W)
variable (D : Equiv.Perm B) (L : Finset B)

theorem compat_neg_of_coord_zero (h : B) (a : B →₀ ℝ) (ha : a h = 0) :
    F16.Compat χ (-F16.simpleRoot h) a :=
  ⟨0, h, rfl, ha⟩

theorem mem_Ufirst_iff (Φ : Finset (F16.AtomOf (F16.CPFVtx B))) :
    Φ ∈ TWF.Ufirst cs χ F v D L ↔
      Φ ∈ TWM.Ktw cs χ F v D ∧
      ∃ z ∈ F16.parabolic cs ↑L, ∀ A ∈ Φ, ∀ x ∈ A.val, TWF.AtFrame cs χ z x := by
  classical
  exact Finset.mem_filter

theorem isComplex_Ufirst :
    F1.IsComplex (TWF.Ufirst cs χ F v D L) := by
  classical
  constructor
  · exact (mem_Ufirst_iff ..).2 ⟨(F16.OrbitApi.orbitC_isComplex _ _ (F16.CpfApi.cpf_isComplex cs χ)).1, 1, Subgroup.one_mem _, by simp⟩
  · intro Φ hΦ Ψ hΨ
    obtain ⟨hΦ', z, hz, hf⟩ := (mem_Ufirst_iff ..).1 hΦ
    have h := F16.OrbitApi.orbitC_isComplex _ (TWM.twT cs χ F v D) (F16.CpfApi.cpf_isComplex cs χ)
    exact (mem_Ufirst_iff ..).2 ⟨h.2 _ hΦ' _ hΨ, z, hz, fun A hA => hf A (hΨ hA)⟩

end FirstBlock

/- A vertex map with an inverse on the active vertices suffices even when the two ambient vertex types differ. -/
section Split

variable {V U : Type} [LinearOrder V] [LinearOrder U]

theorem mem_verts {X : Finset (Finset V)} {x : V} :
    x ∈ F16.verts X ↔ {x} ∈ X := by
  classical
  constructor
  · exact fun hx => (Finset.mem_filter.mp hx).2
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{x}, hx, by simp⟩, hx⟩

theorem face_vertices {X : Finset (Finset V)} (hX : F1.IsComplex X)
    {s : Finset V} (hs : s ∈ X) : s ⊆ F16.verts X := fun _ hx =>
  mem_verts.mpr (hX.2 _ hs _ (Finset.singleton_subset_iff.mpr hx))

theorem simpIso_of_face_maps {X : Finset (Finset V)} {Y : Finset (Finset U)}
    (hX : F1.IsComplex X) (hY : F1.IsComplex Y) (f : V → U) (g : U → V)
    (hf : ∀ s ∈ X, s.image f ∈ Y) (hg : ∀ s ∈ Y, s.image g ∈ X)
    (hgf : ∀ v ∈ F16.verts X, g (f v) = v) (hfg : ∀ u ∈ F16.verts Y, f (g u) = u) :
    F16.SimpIso X Y := by
  classical
  let e : F16.verts X ≃ F16.verts Y := {
    toFun := fun v => ⟨f v, mem_verts.mpr (by simpa using hf _ (mem_verts.mp v.2))⟩
    invFun := fun u => ⟨g u, mem_verts.mpr (by simpa using hg _ (mem_verts.mp u.2))⟩
    left_inv := fun v => Subtype.ext (hgf _ v.2)
    right_inv := fun u => Subtype.ext (hfg _ u.2) }
  refine ⟨e, fun _ => face_vertices hX, fun _ => face_vertices hY, ?_⟩
  intro s
  rw [Finset.map_eq_image, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
  change s.image Subtype.val ∈ X ↔ (s.image fun x => f x.val) ∈ Y
  constructor
  · intro hs
    simpa only [Finset.image_image, Function.comp_def] using hf _ hs
  · intro hs
    have hi : ((s.image fun x => f x.val).image g) = s.image Subtype.val := by
      rw [Finset.image_image]
      exact Finset.image_congr fun x _ => hgf _ x.2
    exact hi ▸ hg _ hs

theorem simplex_split {X Y : Finset (Finset V)} (hX : F1.IsComplex X) (hY : F1.IsComplex Y)
    (H : Finset V) (r : ℕ) (e : H ≃ Fin r)
    (hdisj : ∀ t ∈ Y, Disjoint t H) (hfaces : ∀ t : Finset V, t ∈ X ↔ t \ H ∈ Y) :
    F16.SimpIso X (F16.join (TWF.simplexC r) Y) := by
  classical
  let f : V → Fin r ⊕ₗ V := fun v => if h : v ∈ H then toLex (.inl (e ⟨v,h⟩)) else toLex (.inr v)
  let g : Fin r ⊕ₗ V → V := fun u => (ofLex u).elim (fun i => (e.symm i).val) id
  have hsimplex : F1.IsComplex (TWF.simplexC r) := by
    constructor <;> simp [TWF.simplexC]
  have hj : F1.IsComplex (F16.join (TWF.simplexC r) Y) := F2.isComplex_join _ _ hsimplex hY
  apply simpIso_of_face_maps hX hj f g
  · intro t ht
    let I : Finset (Fin r) := Finset.univ.filter fun i => (e.symm i).val ∈ t
    have hI : I ∈ TWF.simplexC r := by simp [TWF.simplexC]
    apply Finset.mem_image.mpr
    refine ⟨(I, t \ H), Finset.mem_product.mpr ⟨hI, (hfaces t).mp ht⟩, ?_⟩
    ext u
    obtain ⟨w, rfl⟩ := toLex.surjective u
    cases w with
    | inl i =>
      simp only [F16.joinFace, Finset.mem_map_equiv, Equiv.symm_apply_apply,
        Finset.inl_mem_disjSum, Finset.mem_image]
      change (i ∈ I) ↔ _
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        exact ⟨_, hi, by simp [f, (e.symm i).property]⟩
      · rintro ⟨a, ha, he⟩
        by_cases h : a ∈ H <;> simp [f, h] at he
        rw [← he]
        simpa using ha
    | inr v =>
      simp only [F16.joinFace, Finset.mem_map_equiv, Equiv.symm_apply_apply,
        Finset.inr_mem_disjSum, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hv, hH⟩
        exact ⟨v, hv, by simp [f, hH]⟩
      · rintro ⟨a, ha, he⟩
        by_cases h : a ∈ H <;> simp [f, h] at he
        subst a
        exact ⟨ha, h⟩
  · intro t ht
    obtain ⟨⟨I,a⟩, hIa, rfl⟩ := Finset.mem_image.mp ht
    have ha := (Finset.mem_product.mp hIa).2
    apply (hfaces _).mpr
    suffices heq : ((F16.joinFace I a).image g) \ H = a by rwa [heq]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_image, F16.joinFace, Finset.mem_map]
    constructor
    · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hv⟩
      cases w with
      | inl i => exact (hv (e.symm i).property).elim
      | inr v => simpa [g] using hw
    · intro hv
      refine ⟨⟨_, ⟨.inr v, by simpa using hv, rfl⟩, rfl⟩, ?_⟩
      exact Finset.disjoint_left.mp (hdisj a ha) hv
  · intro v _
    by_cases h : v ∈ H <;> simp [f, g, h]
  · intro u hu
    obtain ⟨⟨I,a⟩, hIa, heq⟩ := Finset.mem_image.mp (mem_verts.mp hu)
    have hm : u ∈ F16.joinFace I a := by rw [show F16.joinFace I a = {u} from heq]; simp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hm
    cases w with
    | inl i => simp [g, f, (e.symm i).property]
    | inr v =>
      have hv : v ∈ a := by simpa using hw
      have hvH := Finset.disjoint_left.mp (hdisj a (Finset.mem_product.mp hIa).2) hv
      simp [g, f, hvH]

theorem simplex_split_filter {X : Finset (Finset V)} (hX : F1.IsComplex X) (P : V → Prop)
    [DecidablePred P] (r : ℕ)
    (hc : ((F16.verts X).filter fun v => ¬ P v).card = r)
    (hcone : ∀ v ∈ F16.verts X, ¬ P v → ∀ t ∈ X, insert v t ∈ X) :
    F16.SimpIso X (F16.join (TWF.simplexC r) (X.filter fun t => ∀ v ∈ t, P v)) := by
  classical
  let H := (F16.verts X).filter fun v => ¬ P v
  let Y := X.filter fun t => ∀ v ∈ t, P v
  have hY : F1.IsComplex Y :=
    ⟨Finset.mem_filter.mpr ⟨hX.1, by simp⟩, by
      intro s hs t ht
      obtain ⟨hs',hp⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hX.2 _ hs' _ ht, fun v hv => hp v (ht hv)⟩⟩
  apply simplex_split hX hY H r (Fintype.equivFinOfCardEq (by simpa [H] using hc))
  · intro t ht
    exact Finset.disjoint_left.mpr fun v hv hvH =>
      (Finset.mem_filter.mp hvH).2 ((Finset.mem_filter.mp ht).2 v hv)
  · intro t
    constructor
    · intro ht
      apply Finset.mem_filter.mpr
      refine ⟨hX.2 _ ht _ (Finset.sdiff_subset), ?_⟩
      intro v hv
      by_contra hp
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr
        ⟨face_vertices hX ht (Finset.mem_sdiff.mp hv).1, hp⟩)
    · intro ht
      have h (u : Finset V) (hu : u ⊆ H) : u ∪ (t \ H) ∈ X := by
        induction u using Finset.induction_on with
        | empty => simpa using (Finset.mem_filter.mp ht).1
        | insert a s ha ih =>
          have haH := Finset.mem_filter.mp (hu (Finset.mem_insert_self _ _))
          rw [Finset.insert_union]
          exact hcone a haH.1 haH.2 _ (ih ((Finset.subset_insert a s).trans hu))
      have hs := h (t ∩ H) Finset.inter_subset_right
      have eq : (t ∩ H) ∪ (t \ H) = t := by ext v; by_cases hv : v ∈ H <;> simp [hv]
      rwa [eq] at hs

end Split

section SplitFirst

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (v : W)
variable (D : Equiv.Perm B) (L : Finset B)

def AtomFree (A : F16.AtomOf (F16.CPFVtx B)) : Prop :=
  ∀ x ∈ A.val, ∀ j : B, χ.colour j = TWM.jcol F → x.root ≠ -F16.simpleRoot j

open Classical in
theorem SPLIT_of_NAtoms
    (hc : ((F16.verts (TWF.Ufirst cs χ F v D L)).filter fun A => ¬ AtomFree cs χ F A).card =
      TWM.orbCount D (TWC.jSet χ F \ L))
    (hext : ∀ A ∈ F16.verts (TWF.Ufirst cs χ F v D L), ¬ AtomFree cs χ F A →
      ∀ t ∈ TWF.Ufirst cs χ F v D L, insert A t ∈ TWF.Ufirst cs χ F v D L) :
    F16.SimpIso (TWF.Ufirst cs χ F v D L)
      (F16.join (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWF.UNfree cs χ F v D L)) := by
  let X := TWF.Ufirst cs χ F v D L
  have eq : TWF.UNfree cs χ F v D L = X.filter (fun t => ∀ a ∈ t, AtomFree cs χ F a) := by
    ext t
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
      fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  rw [eq]
  apply simplex_split_filter (isComplex_Ufirst cs χ F v D L) (AtomFree cs χ F)
  · simpa only [Finset.filter_congr_decidable] using hc
  · exact hext

theorem isComplex_UNfree : F1.IsComplex (TWF.UNfree cs χ F v D L) := by
  classical
  have h := isComplex_Ufirst cs χ F v D L
  constructor
  · exact Finset.mem_filter.mpr ⟨h.1, by simp⟩
  · intro t ht s hs
    obtain ⟨ht',hn⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h.2 _ ht' _ hs, fun A hA => hn A (hs hA)⟩

end SplitFirst

theorem sup_join {V V' : Type*} [LinearOrder V] [LinearOrder V']
    {X : Finset (Finset V)} {Y : Finset (Finset V')} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (F16.join X Y).sup Finset.card = X.sup Finset.card + Y.sup Finset.card := by
  classical
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    simpa [F16.joinFace] using Nat.add_le_add (Finset.le_sup (f := Finset.card) ha)
      (Finset.le_sup (f := Finset.card) hb)
  · obtain ⟨a, ha, ea⟩ := X.exists_mem_eq_sup hX Finset.card
    obtain ⟨b, hb, eb⟩ := Y.exists_mem_eq_sup hY Finset.card
    have hm : F16.joinFace a b ∈ F16.join X Y :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    simpa [ea, eb, F16.joinFace] using (Finset.le_sup (f := Finset.card) hm)

theorem simplex_sup (r : ℕ) : (TWF.simplexC r).sup Finset.card = r := by
  apply le_antisymm
  · exact Finset.sup_le fun s _ => by simpa using s.card_le_univ
  · have hm : (Finset.univ : Finset (Fin r)) ∈ TWF.simplexC r := by simp [TWF.simplexC]
    simpa using Finset.le_sup (f := Finset.card) hm

theorem cross_sup (s : ℕ) : (TWF.crossC s).sup Finset.card = s := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    simp only [Finset.card_map, Finset.card_sigma]
    have h (i : Fin s) : (t i).card ≤ 1 := by
      have hi := Fintype.mem_piFinset.mp ht i
      simp only [TWF.sphere0, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with he | he | he <;> simp [he]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s))) (fun i _ => h i)
  · let t := fun _ : Fin s => ({false} : Finset Bool)
    have ht : t ∈ Fintype.piFinset (fun _ : Fin s => TWF.sphere0) :=
      Fintype.mem_piFinset.mpr (fun _ => by simp [t, TWF.sphere0])
    have hm : (Finset.univ.sigma t).map toLex.toEmbedding ∈ TWF.crossC s :=
      Finset.mem_image.mpr ⟨t, ht, rfl⟩
    simpa [Finset.card_sigma, t] using Finset.le_sup (f := Finset.card) hm

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem empty_KR {B W : Type} [Group W] (pres : F18.ParaPres B W) (F : F16.Refl)
    (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
    (g : ∀ j, (pres.Q j).G) : ∅ ∈ TWR.KR pres F π δ g := by
  classical
  apply F16.OrbitApi.mem_orbitC_iff.mpr
  refine ⟨Finset.empty_subset _, ?_⟩
  simp only [Finset.biUnion_empty]
  apply Finset.mem_image.mpr
  refine ⟨fun _ => ∅, Fintype.mem_piFinset.mpr fun j => ?_, by simp⟩
  apply (F16.CpfApi.mem_cpf_iff ..).2
  exact ⟨∅, by simp [F16.gammaC], 1, by simp⟩

theorem cdim_model {U : Type} [LinearOrder U] (Y : Finset (Finset U)) (r s : ℕ) (hY : Y.Nonempty) :
    TWC.cdim (F16.join (F16.join (TWF.simplexC r) Y) (TWF.crossC s)) =
      TWC.cdim Y + (r : ℤ) + (s : ℤ) := by
  have hs : (TWF.simplexC r).Nonempty := ⟨∅, by simp [TWF.simplexC]⟩
  have hj : (F16.join (TWF.simplexC r) Y).Nonempty := (hs.product hY).image _
  have hc : (TWF.crossC s).Nonempty := by
    refine ⟨∅, Finset.mem_image.mpr ⟨fun _ => ∅, Fintype.mem_piFinset.mpr fun _ => ?_, ?_⟩⟩
    · simp [TWF.sphere0]
    · simp
  unfold TWC.cdim
  rw [sup_join hj hc, sup_join hs hY, simplex_sup, cross_sup]
  change ((r + Y.sup Finset.card + s : ℕ) : ℤ) - 1 = ((Y.sup Finset.card : ℕ) : ℤ) - 1 + r + s
  omega

theorem DIMS_of_homIso {V U : Type} [LinearOrder V] [LinearOrder U]
    (X : Finset (Finset V)) (Y : Finset (Finset U)) (r s : ℕ) (hY : Y.Nonempty)
    (h : F16.HomIso X (F16.join (F16.join (TWF.simplexC r) Y) (TWF.crossC s))) :
    TWC.cdim X = TWC.cdim Y + (r : ℤ) + (s : ℤ) := h.1.trans (cdim_model Y r s hY)

theorem joinF_complex {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (X : (j : Fin r) → Finset (Finset (V j))) (hc : ∀ j, F1.IsComplex (X j)) :
    F1.IsComplex (F18.joinF X) := by
  classical
  constructor
  · exact Finset.mem_image.mpr ⟨fun _ => ∅, Fintype.mem_piFinset.mpr fun j => (hc j).1, by simp⟩
  · intro s hs b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    let f (j : Fin r) := fun x : V j => toLex (Sigma.mk j x)
    have hf (j : Fin r) : Function.Injective (f j) := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj (toLex.injective h)).2
    let a (j : Fin r) := b.preimage (f j) (hf j).injOn
    apply Finset.mem_image.mpr
    refine ⟨a, Fintype.mem_piFinset.mpr (fun j => (hc j).2 _ (Fintype.mem_piFinset.mp ht j) _ ?_), ?_⟩
    · intro v hv
      have hm := hb (Finset.mem_preimage.mp hv)
      simpa [f] using hm
    · ext u
      obtain ⟨⟨j,x⟩, rfl⟩ := toLex.surjective u
      simp [a, f]

theorem isComplex_cross (s : ℕ) : F1.IsComplex (TWF.crossC s) := by
  apply joinF_complex
  intro _
  unfold F1.IsComplex TWF.sphere0
  decide

theorem isComplex_KR {B W : Type} [Group W] (pres : F18.ParaPres B W) (F : F16.Refl)
    (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
    (g : ∀ j, (pres.Q j).G) : F1.IsComplex (TWR.KR pres F π δ g) :=
  F16.OrbitApi.orbitC_isComplex _ _ (joinF_complex _ fun j =>
    F16.CpfApi.cpf_isComplex (pres.Q j).cs (pres.Q j).chi)

section Cones

variable {V U : Type} [LinearOrder V] [LinearOrder U]

theorem cone_acyclic {X : Finset (Finset V)} (hc : F1.IsComplex X) (a : V)
    (cone : ∀ s ∈ X, insert a s ∈ X) (i : ℤ) : Subsingleton (F1.homology X i) := by
  classical
  have ha : a ∈ F16.verts X := mem_verts.mpr (by simpa using cone _ hc.1)
  letI : DecidableEq ↥(F16.verts X) := LinearOrder.toDecidableEq
  let f : V → F16.verts X := fun v => if hv : v ∈ F16.verts X then ⟨v,hv⟩ else ⟨a,ha⟩
  let g : F16.verts X → V := Subtype.val
  let Y := X.image (Finset.image f)
  have hgf {s : Finset V} (hs : s ∈ X) {v} (hv : v ∈ s) : g (f v) = v := by
    simp [f, g, face_vertices hc hs hv]
  have hfg (u : F16.verts X) : f (g u) = u := by simp [g, f, u.2]
  have fg (t : Finset (F16.verts X)) : (t.image g).image f = t := by simp [Finset.image_image, Function.comp_def, hfg]
  have gf {s : Finset V} (hs : s ∈ X) : (s.image f).image g = s := by
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) fun v hv => hgf hs hv).trans Finset.image_id
  have hy : F1.IsComplex Y := by
    constructor
    · exact Finset.mem_image.mpr ⟨∅, hc.1, by simp⟩
    · intro s hs t ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      apply Finset.mem_image.mpr
      refine ⟨t.image g, hc.2 _ hb _ ?_, fg t⟩
      simpa only [gf hb] using Finset.image_subset_image (f := g) ht
  have hiso : F16.SimpIso X Y := by
    apply simpIso_of_face_maps hc hy f g (fun s hs => Finset.mem_image.mpr ⟨s,hs,rfl⟩)
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
      rwa [gf hb]
    · intro v hv
      simp [g, f, hv]
    · exact fun u _ => hfg u
  have hcone (t) (ht : t ∈ Y) : insert (f a) t ∈ Y := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨insert a b, cone _ hb, by simp⟩
  haveI : Subsingleton (F1.homology Y i) :=
    F10.Glueing.cone_acyclic Y hy (f a) (by simpa using hcone _ hy.1) hcone i
  exact (F11.simpIso_homIso _ _ hiso).2 i |>.elim fun e => e.injective.subsingleton

theorem join_cone_left {X : Finset (Finset V)} {Y : Finset (Finset U)} {a : V}
    (ha : ∀ s ∈ X, insert a s ∈ X) :
    ∀ t ∈ F16.join X Y, insert (toLex (.inl a)) t ∈ F16.join X Y := by
  classical
  intro t ht
  obtain ⟨⟨b,c⟩, hbc, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
  exact Finset.mem_image.mpr ⟨(insert a b, c), Finset.mem_product.mpr ⟨ha _ hb, hc⟩,
    by
      ext u
      obtain ⟨w,rfl⟩ := toLex.surjective u
      cases w <;> simp [F16.joinFace]⟩

theorem HOMOLOGY_pos {V' : Type} [LinearOrder V']
    (X : Finset (Finset V)) (N : Finset (Finset U)) (Y : Finset (Finset V'))
    (r s : ℕ) (hr : 0 < r) (hN : F1.IsComplex N) (hY : F1.IsComplex Y)
    (hC : F1.IsComplex (TWF.crossC s))
    (hsplit : F16.SimpIso X (F16.join (TWF.simplexC r) N))
    (hd : TWC.cdim X = TWC.cdim Y + (r : ℤ) + (s : ℤ)) :
    F16.HomIso X (F16.join (F16.join (TWF.simplexC r) Y) (TWF.crossC s)) := by
  classical
  let a : Fin r := ⟨0,hr⟩
  have hS : F1.IsComplex (TWF.simplexC r) := by constructor <;> simp [TWF.simplexC]
  have hs (t) (_ : t ∈ TWF.simplexC r) : insert a t ∈ TWF.simplexC r := by simp [TWF.simplexC]
  have hSY : F1.IsComplex (F16.join (TWF.simplexC r) Y) := F2.isComplex_join _ _ hS hY
  have he := F11.simpIso_homIso _ _ hsplit
  constructor
  · exact hd.trans (cdim_model Y r s ⟨∅, hY.1⟩).symm
  · intro i
    haveI : Subsingleton (F1.homology (F16.join (TWF.simplexC r) N) i) :=
      cone_acyclic (F2.isComplex_join _ _ hS hN) _ (join_cone_left hs) i
    haveI : Subsingleton (F1.homology X i) := (he.2 i).elim fun e => e.injective.subsingleton
    haveI : Subsingleton (F1.homology (F16.join (F16.join (TWF.simplexC r) Y) (TWF.crossC s)) i) :=
      cone_acyclic (F2.isComplex_join _ _ hSY hC) _ (join_cone_left (join_cone_left hs)) i
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end Cones

section Weights

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

theorem gram_symm (x y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M x y = F16.CoxeterMatrix.geometricForm M y x := by
  exact F16.Glue.geometricForm_comm x y

theorem gram_diag (i : B) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot i) = 1 := by
  simp [F16.CoxeterMatrix.geometricForm, F16.simpleRoot]

include cs in
open Classical in
theorem weight_spec (i j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (TWM.fundW M i) =
      if j = i then 1 else 0 := by
  have spec : ∃ x : B →₀ ℝ, ∀ k : B, TWM.corootPair M x k = if k = i then 1 else 0 := by
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    refine ⟨(2 : ℝ)⁻¹ • ω i, fun k => ?_⟩
    unfold TWM.corootPair
    rw [gram_diag, div_one, gram_symm]
    have hk : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (ω i) =
        if k = i then 1 else 0 := hω i k
    simp [hk]
  have hj := Classical.epsilon_spec spec j
  change TWM.corootPair M (TWM.fundW M i) j = _ at hj
  rw [TWM.corootPair, gram_diag, div_one, gram_symm] at hj
  exact hj

theorem simple_action (i : B) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x =
      x - (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x) • F16.simpleRoot i := by
  unfold F16.CoxeterSystem.geometricRepresentation
  rw [cs.lift_apply_simple]
  simp [F16.CoxeterMatrix.geometricReflection, F16.simpleRoot, two_mul]

theorem lam_pair (x : B →₀ ℝ) (j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (TWU.lamV χ x) =
      x j * TWU.epsCol χ j := by
  classical
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * F16.CoxeterMatrix.geometricForm M
          (F16.simpleRoot j) (TWM.fundW M i)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [weight_spec cs]

theorem parabolic_outside {L : Finset B} {z : W} (hz : z ∈ F16.parabolic cs ↑L) (h : B)
    (hh : h ∉ L) (x : B →₀ ℝ) : (F16.CoxeterSystem.geometricRepresentation cs z x) h = x h := by
  classical
  revert x
  induction hz using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    intro x
    have hne : i ≠ h := fun e => hh (e ▸ hi)
    simp [simple_action, F16.simpleRoot, Finsupp.single_apply, hne, Ne.symm hne]
  | one => simp
  | mul u w _ _ hu hw =>
    intro x
    simpa [map_mul, Module.End.mul_apply] using (hu _).trans (hw x)
  | inv u _ hu =>
    intro x
    have hh' := hu (F16.CoxeterSystem.geometricRepresentation cs u⁻¹ x)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hh'
    exact hh'.symm

theorem prod_mem (A : Finset B) (hc : (A : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    A.noncommProd cs.simple hc ∈ F16.parabolic cs ↑A :=
  Finset.noncommProd_induction A _ hc _ (fun _ _ => Subgroup.mul_mem _) (Subgroup.one_mem _)
    fun i hi => Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem colour_action_coord (b : Bool) (x : B →₀ ℝ) (i : B) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) x) i =
      x i - (if χ.colour i = b then
        2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x else 0) := by
  classical
  let A := Finset.univ.filter fun k => χ.colour k = b
  have hc : (A : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro j hj k hk _
    exact χ.comm j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  change (F16.CoxeterSystem.geometricRepresentation cs (A.noncommProd cs.simple hc) x) i = _
  by_cases hi : χ.colour i = b
  · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hc' : (↑(A.erase i) : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      hc.mono (Finset.erase_subset i A)
    rw [← A.noncommProd_erase_mul hiA cs.simple hc hc', map_mul, Module.End.mul_apply]
    trans (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x) i
    · exact parabolic_outside cs (prod_mem cs (A.erase i) hc') i (Finset.notMem_erase i A) _
    · simp [simple_action, F16.simpleRoot, hi]
  · rw [if_neg hi, sub_zero]
    exact parabolic_outside cs (prod_mem cs A hc) i (by simpa [A] using hi) x

theorem SUPPORT_chart {L : Finset B} {q : W} (hq : q ∈ F16.parabolic cs ↑L)
    (b : Bool) (a : B →₀ ℝ) (he : F16.CoxeterSystem.geometricRepresentation cs q (TWU.lamV χ a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (TWU.lamV χ a))
    (j : B) (hj : χ.colour j = b) (hjL : j ∉ L) : a j = 0 := by
  have hc := congrArg (fun x : B →₀ ℝ => x j) he
  change (F16.CoxeterSystem.geometricRepresentation cs q (TWU.lamV χ a)) j =
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (TWU.lamV χ a)) j at hc
  rw [parabolic_outside cs hq j hjL, colour_action_coord, if_pos hj, lam_pair] at hc
  have hz : a j * TWU.epsCol χ j = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_right (by unfold TWU.epsCol; split <;> norm_num)

theorem weight_fixed_outside {L : Finset B} (i : B) (hi : i ∉ L) {z : W}
    (hz : z ∈ F16.parabolic cs ↑L) :
    F16.CoxeterSystem.geometricRepresentation cs z (TWM.fundW M i) = TWM.fundW M i := by
  classical
  induction hz using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨k, hk, rfl⟩ := hu
    have hki : k ≠ i := fun e => hi (e ▸ hk)
    simp [simple_action, weight_spec cs, hki]
  | one => simp
  | mul _ _ _ _ h₁ h₂ => simp [Module.End.mul_apply, h₁, h₂]
  | inv u _ hu =>
    calc
      _ = F16.CoxeterSystem.geometricRepresentation cs u⁻¹
            (F16.CoxeterSystem.geometricRepresentation cs u (TWM.fundW M i)) := by rw [hu]
      _ = _ := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

include cs in
theorem gram_ext {x y : B →₀ ℝ}
    (h : ∀ i, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x =
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y) : x = y := by
  apply sub_eq_zero.mp
  have hz (i : B) : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (x-y) = 0 := by simp [h]
  have hall (z : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M z (x-y) = 0 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single i t =>
      have he : Finsupp.single i t = t • F16.simpleRoot i := by simp [F16.simpleRoot]
      rw [he]; simp [hz]
  ext j
  have coords (z : B →₀ ℝ) :
      2 * F16.CoxeterMatrix.geometricForm M z (TWM.fundW M j) = z j := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simpa [mul_add, ha, hb]
    | single i t =>
      have he : Finsupp.single i t = t • F16.simpleRoot i := by simp [F16.simpleRoot]
      rw [he]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finsupp.smul_apply]
      rw [mul_left_comm, weight_spec cs]
      by_cases hij : i = j <;> simp [F16.simpleRoot, hij, Ne.symm, *]
  have hc := coords (x-y)
  rw [gram_symm, hall, mul_zero] at hc
  simpa using hc.symm

theorem colour_sq (b : Bool) : χ.prod b * χ.prod b = 1 :=
  F39.SxSign.prod_mul_self cs χ b

theorem colour_twice (b : Bool) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, colour_sq, map_one]
  rfl

theorem lam_eq_cw_xv (a : B →₀ ℝ) :
    TWU.lamV χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ a) := by
  apply gram_ext cs
  intro k
  have hl := lam_pair cs χ a k
  cases hk : χ.colour k with
  | true =>
    have h := congrArg (fun t : B →₀ ℝ => t k) (F39.SxSign.xv_spec cs χ a)
    simp only [Finsupp.sub_apply, map_mul, Module.End.mul_apply] at h
    rw [colour_action_coord, if_pos hk, F39.SxSign.cw_xv_black cs χ a k hk] at h
    simp [TWU.epsCol, hk] at hl
    linarith
  | false =>
    have h := congrArg (fun t : B →₀ ℝ => t k) (colour_twice cs χ false (F16.xv χ a))
    change (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ a))) k = _ at h
    rw [colour_action_coord, if_pos hk, F39.SxSign.cw_xv_white cs χ a k hk] at h
    simp [TWU.epsCol, hk] at hl
    linarith

theorem gram_mapDomain {D : Equiv.Perm B} (hM : ∀ i j, M (D i) (D j) = M i j)
    (x y : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M (Finsupp.mapDomain D x) (Finsupp.mapDomain D y)
      = F16.CoxeterMatrix.geometricForm M x y := by
  let dm := Finsupp.mapDomain.addMonoidHom (M := ℝ) (D : B → B)
  change F16.CoxeterMatrix.geometricForm M (dm x) (dm y) = _
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i u =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single j v => simp [dm, F16.CoxeterMatrix.geometricForm, Finsupp.mapDomain_single, hM]

theorem lam_diagram (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D) (a : B →₀ ℝ) :
    TWU.lamV χ (Finsupp.mapDomain D a) = Finsupp.mapDomain D (TWU.lamV χ a) := by
  apply gram_ext cs
  intro k
  obtain ⟨i, rfl⟩ := D.surjective k
  have hroot : Finsupp.mapDomain D (F16.simpleRoot i) = F16.simpleRoot (D i) := Finsupp.mapDomain_single
  have hgram := gram_mapDomain hd.1 (F16.simpleRoot i) (TWU.lamV χ a)
  rw [hroot] at hgram
  rw [hgram]
  have h₁ := lam_pair cs χ (Finsupp.mapDomain D a) (D i)
  have h₂ := lam_pair cs χ a i
  simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply, TWU.epsCol, hd.2.1] at h₁
  unfold TWU.epsCol at h₂
  linarith

theorem mem_full_span (x : B →₀ ℝ) :
    x ∈ Submodule.span ℝ (F16.simpleRoot '' (↑(Finset.univ : Finset B) : Set B)) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | single i t =>
    have hi : F16.simpleRoot i ∈
        Submodule.span ℝ (F16.simpleRoot '' (↑(Finset.univ : Finset B) : Set B)) :=
      Submodule.subset_span ⟨i, Finset.mem_univ _, rfl⟩
    simpa [F16.simpleRoot] using Submodule.smul_mem _ t hi

theorem NF_fixed_pair {L : Finset B} {D : Equiv.Perm B} {v z : W}
    (hn : TWM.IsTwNF cs D Finset.univ L v) (hz : z ∈ F16.parabolic cs ↑L)
    (a : B →₀ ℝ)
    (hf : F16.CoxeterSystem.geometricRepresentation cs v
        (Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ a))) =
      F16.CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ a))
    (i : B) (hi : i ∈ L) : a i = 0 := by
  have hall := ((hn.2.2.2 _ (mem_full_span _)).mp hf).1
  have hz' := hall z⁻¹ ((F16.parabolic cs ↑L).inv_mem hz)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at hz'
  change TWU.lamV χ a = _ at hz'
  have h := hall (cs.simple i) (Subgroup.subset_closure ⟨i, hi, rfl⟩)
  rw [← hz', simple_action, lam_pair] at h
  have he := congrArg (fun t : B →₀ ℝ => t i) h
  simp [F16.simpleRoot] at he
  exact he.resolve_right (by unfold TWU.epsCol; split <;> norm_num)

theorem xv_unique (a x : B →₀ ℝ)
    (hx : x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) :
    x = F16.xv χ a := by
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - ρ (χ.prod true * χ.prod false)
  have surj : Function.Surjective f := fun y => ⟨F16.xv χ y, F39.SxSign.xv_spec cs χ y⟩
  exact (LinearMap.injective_iff_surjective.mpr surj) (hx.trans (F39.SxSign.xv_spec cs χ a).symm)

theorem lam_colour (b : Bool) (a : B →₀ ℝ) :
    TWU.lamV χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!b)) a) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (TWU.lamV χ a) := by
  let act := F16.CoxeterSystem.geometricRepresentation cs
  let x := F16.xv χ a
  have hx : a = x - act (χ.prod true) (act (χ.prod false) x) := by
    simpa [x, act, Module.End.mul_apply] using (F39.SxSign.xv_spec cs χ a).symm
  rw [lam_eq_cw_xv, lam_eq_cw_xv]
  cases b with
  | false =>
    have h : -act (χ.prod false) x = F16.xv χ (act (χ.prod true) a) := by
      apply xv_unique cs χ
      rw [hx]
      simp [act, Module.End.mul_apply, colour_twice, sub_eq_add_neg, add_comm]
    change act (χ.prod false) (F16.xv χ (act (χ.prod true) a)) = _
    rw [← h, map_neg]
  | true =>
    have h : -act (χ.prod false) (act (χ.prod true) (act (χ.prod false) x)) =
        F16.xv χ (act (χ.prod false) a) := by
      apply xv_unique cs χ
      rw [hx]
      simp [act, Module.End.mul_apply, colour_twice, sub_eq_add_neg, add_comm]
    change act (χ.prod false) (F16.xv χ (act (χ.prod false) a)) = _
    rw [← h, map_neg]
    simp [act, colour_twice, x]

theorem cpf_at_frame_iff (z : W) (s : Finset (F16.CPFVtx B))
    (hf : ∀ x ∈ s, TWF.AtFrame cs χ z x) :
    s ∈ F16.cpf cs χ ↔ s.image F16.CPFVtx.root ∈ F16.gammaC χ := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨f, hf', u, hu⟩
    suffices heq : s.image F16.CPFVtx.root = f by rwa [heq]
    ext a
    constructor
    · rintro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b,hb,rfl⟩ := (hu _).1 hx
      exact hb
    · intro ha
      exact Finset.mem_image.mpr ⟨_, (hu _).2 ⟨a,ha,rfl⟩, rfl⟩
  · intro ha
    refine ⟨_, ha, z * χ.prod false, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      refine ⟨x.root, Finset.mem_image_of_mem _ hx, ?_⟩
      have h := hf x hx
      rw [TWF.AtFrame, lam_eq_cw_xv, ← Module.End.mul_apply, ← map_mul] at h
      cases x
      simp_all
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      have h := hf x hx
      rw [TWF.AtFrame, lam_eq_cw_xv, ← Module.End.mul_apply, ← map_mul] at h
      have eq : (⟨x.root, F16.CoxeterSystem.geometricRepresentation cs (z * χ.prod false)
          (F16.xv χ x.root)⟩ : F16.CPFVtx B) = x := by cases x; congr; exact h.symm
      rwa [eq]

theorem negative_face (H : Finset B) :
    H.image (fun j => -F16.simpleRoot j) ∈ F16.gammaC χ := by
  apply (F16.CpfApi.mem_gammaC_iff _ _).2
  constructor
  · intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    simp only [F16.aPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨j, rfl⟩
  · intro a ha b hb hab
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
    apply compat_neg_of_coord_zero
    have hjk : j ≠ k := by rintro rfl; exact hab rfl
    simp [F16.simpleRoot, hjk]

noncomputable def negVertex (j : B) : F16.CPFVtx B :=
  ⟨-F16.simpleRoot j, TWU.lamV χ (-F16.simpleRoot j)⟩

theorem lam_neg_simple (j : B) :
    TWU.lamV χ (-F16.simpleRoot j) = (-TWU.epsCol χ j) • TWM.fundW M j := by
  unfold TWU.lamV
  rw [show -F16.simpleRoot j = Finsupp.single j (-1 : ℝ) by simp [F16.simpleRoot],
    Finsupp.sum_single_index (by simp)]
  simp

theorem negVertex_frame {L : Finset B} {z : W} (hz : z ∈ F16.parabolic cs ↑L) (j : B)
    (hj : j ∉ L) : TWF.AtFrame cs χ z (negVertex cs χ j) := by
  change TWU.lamV χ (-F16.simpleRoot j) = _
  simp [negVertex, lam_neg_simple, weight_fixed_outside cs j hj hz]

theorem negVertex_cpf (H : Finset B) : H.image (negVertex cs χ) ∈ F16.cpf cs χ := by
  apply (cpf_at_frame_iff cs χ 1 _ ?_).mpr
  · simpa [Finset.image_image, Function.comp_def, negVertex] using negative_face cs χ H
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    simp [TWF.AtFrame, negVertex]

theorem diagram_twice {D : Equiv.Perm B} (hd : TWM.IsColDiagInv cs χ D) (j : B) : D (D j) = j :=
  congrArg (fun p : Equiv.Perm B => p j) hd.2.2

theorem SUPPORT_of_action {D : Equiv.Perm B} {L : Finset B} {v z : W}
    (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hz : z ∈ F16.parabolic cs ↑L) (F : F16.Refl) (x : F16.CPFVtx B)
    (hf : TWF.AtFrame cs χ z x) (hf' : TWF.AtFrame cs χ z (TWM.twT cs χ F v D x))
    (hr : (TWM.twT cs χ F v D x).root = F16.CoxeterSystem.geometricRepresentation cs
      (χ.prod (!TWM.jcol F)) (Finsupp.mapDomain D x.root))
    (hp : (TWM.twT cs χ F v D x).pt =
      -F16.CoxeterSystem.geometricRepresentation cs v (Finsupp.mapDomain D x.pt))
    (i : B) (hi : χ.colour i = TWM.jcol F) (hiL : i ∉ L) : x.root i = 0 := by
  have hdi : D i ∉ L := fun h => hiL (diagram_twice cs χ hd i ▸ hn.2.1 _ h)
  have he := hf'
  rw [TWF.AtFrame, hp, hr, lam_colour, map_neg, neg_inj] at he
  have hc := congrArg (fun t : B →₀ ℝ => t (D i)) he
  change (F16.CoxeterSystem.geometricRepresentation cs v (Finsupp.mapDomain D x.pt)) (D i) = _ at hc
  rw [parabolic_outside cs hn.2.2.1 _ hdi, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply,
    hf, parabolic_outside cs hz _ hiL, parabolic_outside cs hz _ hdi,
    colour_action_coord, if_pos ((hd.2.1 i).trans hi), lam_pair, lam_diagram cs χ D hd,
    Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply, Finsupp.mapDomain_equiv_apply,
    Equiv.symm_apply_apply] at hc
  have hz₀ : x.root i * TWU.epsCol χ (D i) = 0 := by linarith
  exact (mul_eq_zero.mp hz₀).resolve_right (by unfold TWU.epsCol; split <;> norm_num)

theorem lam_add (x y : B →₀ ℝ) : TWU.lamV χ (x+y) = TWU.lamV χ x + TWU.lamV χ y := by
  apply gram_ext cs
  intro j
  have h := lam_pair cs χ (x+y) j
  rw [Finsupp.add_apply, add_mul, ← lam_pair cs χ x, ← lam_pair cs χ y] at h
  rw [map_add]
  linarith

theorem vertex_eq_of_root {z : W} {x y : F16.CPFVtx B} (hx : TWF.AtFrame cs χ z x)
    (hy : TWF.AtFrame cs χ z y) (he : x.root = y.root) : x = y := by
  have hpt : x.pt = y.pt := hx.trans ((congrArg _ (congrArg (TWU.lamV χ) he)).trans hy.symm)
  cases x; cases y; congr

theorem negVertex_injective : Function.Injective (negVertex cs χ) := by
  intro i j hij
  have he := congrArg F16.CPFVtx.root hij
  change -F16.simpleRoot i = -F16.simpleRoot j at he
  by_contra h
  have hc := congrArg (fun t : B →₀ ℝ => t j) (neg_injective he)
  simp [F16.simpleRoot, Ne.symm h] at hc

theorem atom_pair {V : Type} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} {x y : V}
    (ht : T x = y) (hu : T y = x) (hxy : {x,y} ∈ Y) : {x,y} ∈ F16.atoms Y T := by
  classical
  refine F16.OrbitApi.mem_atoms_iff.mpr ⟨hxy, by simp, by simp [ht,hu,Finset.pair_comm], ?_⟩
  intro t _ hs hne hinv
  have hmap {a} (ha : a ∈ t) : T a ∈ t := hinv ▸ Finset.mem_image_of_mem T ha
  obtain ⟨a,ha⟩ := hne
  have ha' := hs ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
  apply Finset.Subset.antisymm hs
  rcases ha' with rfl | rfl
  · simpa [Finset.insert_subset_iff, ha, ← ht] using hmap ha
  · simpa [Finset.insert_subset_iff, ha, ← hu] using hmap ha

theorem diag_simple_action (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D)
    (i : B) (x : B →₀ ℝ) :
    Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x) =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple (D i)) (Finsupp.mapDomain D x) := by
  have he : Finsupp.mapDomain D (F16.simpleRoot i) = F16.simpleRoot (D i) := Finsupp.mapDomain_single
  have h := gram_mapDomain hd.1 (F16.simpleRoot i) x
  rw [he] at h
  rw [simple_action, simple_action]
  change (Finsupp.mapDomain.addMonoidHom (M := ℝ) D) (_ - _) = _
  rw [map_sub]
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_smul, he, h]

theorem diag_parabolic_action {L : Finset B} (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D)
    {z : W} (hz : z ∈ F16.parabolic cs ↑L) :
    ∃ w : W, ∀ x : B →₀ ℝ, Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs z x) =
      F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain D x) := by
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i,_,rfl⟩ := hz
    exact ⟨cs.simple (D i), diag_simple_action cs χ D hd i⟩
  | one => exact ⟨1, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨u*w, by simp [Module.End.mul_apply, hu, hw]⟩
  | inv a _ ha =>
    obtain ⟨u,hu⟩ := ha
    use u⁻¹
    intro x
    have h := hu (F16.CoxeterSystem.geometricRepresentation cs a⁻¹ x)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
    change Finsupp.mapDomain D x = _ at h
    rw [h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl

theorem diagram_lift_point (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D)
    {L : Finset B} {z : W} (hz : z ∈ F16.parabolic cs ↑L) (v : W) (x : F16.CPFVtx B)
    (hf : TWF.AtFrame cs χ z x) :
    ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ (Finsupp.mapDomain D x.root)) =
      F16.CoxeterSystem.geometricRepresentation cs v (Finsupp.mapDomain D x.pt) := by
  obtain ⟨w,hw⟩ := diag_parabolic_action cs χ D hd hz
  refine ⟨v*w*χ.prod false, ?_⟩
  rw [hf, hw, ← lam_diagram cs χ D hd, lam_eq_cw_xv]
  simp [Module.End.mul_apply]

theorem geometry_invariant (w : W) (x y : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M
    (F16.CoxeterSystem.geometricRepresentation cs w x) (F16.CoxeterSystem.geometricRepresentation cs w y) =
      F16.CoxeterMatrix.geometricForm M x y := by
  exact F16.Glue.geometricForm_geometricRepresentation cs w x y

theorem rootRefl_neg_action (i : B) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs (-F16.simpleRoot i)) x =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x := by
  have hs : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (F16.simpleRoot i) =
      -F16.simpleRoot i := by rw [simple_action, gram_diag]; module
  have hex : ∃ t, F16.IsRootReflection cs (-F16.simpleRoot i) t := ⟨_, cs.simple i, i, hs, rfl⟩
  have h := Classical.epsilon_spec hex
  change F16.IsRootReflection cs (-F16.simpleRoot i) (F16.rootRefl cs (-F16.simpleRoot i)) at h
  obtain ⟨w,j,hw,ht⟩ := h
  have hinv : F16.CoxeterSystem.geometricRepresentation cs w
        (F16.CoxeterSystem.geometricRepresentation cs w⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hg := geometry_invariant cs w (F16.simpleRoot j) (F16.CoxeterSystem.geometricRepresentation cs w⁻¹ x)
  rw [hw, hinv] at hg
  rw [ht]
  simp only [map_mul, Module.End.mul_apply, simple_action, map_sub, map_smul, hw, hinv, ← hg]
  simp

theorem white_fixed (i : B) (hi : χ.colour i = false) (y : B →₀ ℝ)
    (hy : ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ (-F16.simpleRoot i)) = y) :
    F16.Sx χ ⟨-F16.simpleRoot i,y⟩ = ⟨-F16.simpleRoot i,y⟩ := by
  have hs : F16.Sphi χ (-F16.simpleRoot i) = -F16.simpleRoot i := by
    rw [F16.Sphi, if_pos ⟨i,hi,rfl⟩]
  have hl : -F16.simpleRoot i ∈ F16.lev χ 0 := by
    simpa [F16.lev] using (show ∃ j, χ.colour j = false ∧ F16.simpleRoot i = F16.simpleRoot j from ⟨i,hi,rfl⟩)
  have hu := Classical.epsilon_spec hy
  change F16.CoxeterSystem.geometricRepresentation cs (F16.chooseU χ (-F16.simpleRoot i) y)
    (F16.xv χ (-F16.simpleRoot i)) = y at hu
  have he (x : B →₀ ℝ) (hx : x = TWU.lamV χ (-F16.simpleRoot i)) :
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) x := by
    subst x
    ext j
    rw [colour_action_coord, simple_action, lam_pair, lam_pair]
    by_cases h : i = j
    · subst j; simp [F16.simpleRoot, hi]
    · simp [F16.simpleRoot, Finsupp.single_apply, h, Ne.symm h]
  have hpt := he _ (lam_eq_cw_xv cs χ (-F16.simpleRoot i)).symm
  rw [colour_twice] at hpt
  simp only [F16.Sx, hs, F16.lam, F16.lvlFactor, if_pos hl, map_mul, Module.End.mul_apply]
  rw [rootRefl_neg_action, hpt, hu]

/- In a common frame, the root determines the point. An orbit that contains a negative J-simple therefore has at most two vertices once its action on these labels is known. -/
section NegativeOrbits

variable {D : Equiv.Perm B} {L : Finset B} {F : F16.Refl} {v : W}

noncomputable def orbitAtom (p : Finset B) : F16.AtomOf (F16.CPFVtx B) :=
  ⟨p.image (negVertex cs χ)⟩

def NegAction : Prop :=
  ∀ (i : B), χ.colour i = TWM.jcol F → ∀ z ∈ F16.parabolic cs ↑L, ∀ x : F16.CPFVtx B,
    TWF.AtFrame cs χ z x → x.root = -F16.simpleRoot i →
    (TWM.twT cs χ F v D x).root = -F16.simpleRoot (D i) ∧
      (TWM.twT cs χ F v D x).pt = F16.CoxeterSystem.geometricRepresentation cs v
        (Finsupp.mapDomain D x.pt)

theorem atom_in_face {φ : Finset (F16.AtomOf (F16.CPFVtx B))}
    (hφ : φ ∈ TWM.Ktw cs χ F v D) {A : F16.AtomOf (F16.CPFVtx B)} (ha : A ∈ φ) :
    A.val ∈ F16.atoms (F16.cpf cs χ) (TWM.twT cs χ F v D) := by
  obtain ⟨s, hs, he⟩ := Finset.mem_map.mp ((F16.OrbitApi.mem_orbitC_iff.mp hφ).1 ha)
  exact (congrArg F16.AtomOf.val he) ▸ hs

open Classical in
theorem neg_orbit_first (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hN : NegAction cs χ (D := D) (L := L) (F := F) (v := v))
    {i : B} (hi : χ.colour i = TWM.jcol F) (hiL : i ∉ L) :
    {orbitAtom cs χ {i,D i}} ∈ TWF.Ufirst cs χ F v D L := by
  classical
  let n := negVertex cs χ
  let T := TWM.twT cs χ F v D
  have hstep (j : B) (hj : χ.colour j = TWM.jcol F) (hL : j ∉ L) : T (n j) = n (D j) := by
    have hDj : D j ∉ L := fun h => hL (diagram_twice cs χ hd j ▸ hn.2.1 _ h)
    obtain ⟨hr,hp⟩ := hN j hj 1 (Subgroup.one_mem _) (n j)
      (negVertex_frame cs χ (Subgroup.one_mem _) j hL) rfl
    have he : Finsupp.mapDomain D (-F16.simpleRoot j) = -F16.simpleRoot (D j) := by
      change Finsupp.mapDomain.addMonoidHom (M := ℝ) D (-F16.simpleRoot j) = _
      rw [map_neg]
      exact congrArg Neg.neg Finsupp.mapDomain_single
    change (T (n j)).pt = F16.CoxeterSystem.geometricRepresentation cs v
      (Finsupp.mapDomain D (TWU.lamV χ (-F16.simpleRoot j))) at hp
    rw [← lam_diagram cs χ D hd, he] at hp
    have ht := negVertex_frame cs χ hn.2.2.1 (D j) hDj
    have hpt : (T (n j)).pt = (n (D j)).pt := hp.trans ht.symm
    cases hv : T (n j)
    rw [show n (D j) = ⟨-F16.simpleRoot (D j), TWU.lamV χ (-F16.simpleRoot (D j))⟩ by rfl]
    simp_all [T, n, negVertex]
  have hdi := (hd.2.1 i).trans hi
  have hdiL : D i ∉ L := fun h => hiL (diagram_twice cs χ hd i ▸ hn.2.1 _ h)
  have hs : T (n (D i)) = n i := by simpa [diagram_twice cs χ hd] using hstep (D i) hdi hdiL
  have hv : (orbitAtom cs χ {i,D i}).val = {n i,n (D i)} := by simp [orbitAtom,n]
  have hcpf : {n i,n (D i)} ∈ F16.cpf cs χ := by
    simpa [n] using negVertex_cpf cs χ {i,D i}
  have ha := atom_pair (hstep i hi hiL) hs hcpf
  apply (mem_Ufirst_iff ..).mpr
  constructor
  · apply F16.OrbitApi.mem_orbitC_iff.mpr
    constructor
    · apply Finset.singleton_subset_iff.mpr
      exact Finset.mem_map.mpr ⟨(orbitAtom cs χ {i,D i}).val, by rw [hv]; exact ha, rfl⟩
    · simpa [hv] using hcpf
  · refine ⟨1, Subgroup.one_mem _, ?_⟩
    intro A hA x hx
    obtain rfl := Finset.mem_singleton.mp hA
    rw [hv] at hx
    rcases Finset.mem_insert.mp hx with rfl | hh
    · exact negVertex_frame cs χ (Subgroup.one_mem _) _ hiL
    · obtain rfl := Finset.mem_singleton.mp hh
      exact negVertex_frame cs χ (Subgroup.one_mem _) _ hdiL

open Classical in
theorem neg_atom_in_first (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hN : NegAction cs χ (D := D) (L := L) (F := F) (v := v))
    {φ : Finset (F16.AtomOf (F16.CPFVtx B))} (hφ : φ ∈ TWF.Ufirst cs χ F v D L)
    {A : F16.AtomOf (F16.CPFVtx B)} (ha : A ∈ φ) {x : F16.CPFVtx B} (hx : x ∈ A.val)
    {i : B} (hi : χ.colour i = TWM.jcol F) (hr : x.root = -F16.simpleRoot i) :
    i ∉ L ∧ A = orbitAtom cs χ {i,D i} := by
  classical
  obtain ⟨hK,z,hz,hf⟩ := (mem_Ufirst_iff ..).mp hφ
  have hA := F16.OrbitApi.mem_atoms_iff.mp (atom_in_face cs χ hK ha)
  let T := TWM.twT cs χ F v D
  have ht {w} (hw : w ∈ A.val) : T w ∈ A.val := hA.2.2.1 ▸ Finset.mem_image_of_mem T hw
  have hfr := hf A ha
  obtain ⟨hr', hp⟩ := hN i hi z hz x (hfr x hx) hr
  obtain ⟨hr'', hp'⟩ := hN (D i) ((hd.2.1 i).trans hi) z hz (T x) (hfr _ (ht hx)) hr'
  have h₂ : T (T x) = x := vertex_eq_of_root cs χ (hfr _ (ht (ht hx))) (hfr _ hx)
    (hr''.trans (by rw [diagram_twice cs χ hd, hr]))
  have hsum : F16.CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ (x.root + (T x).root)) =
      x.pt + (T x).pt := by rw [lam_add, map_add, ← hfr x hx, ← hfr _ (ht hx)]
  have hfix : F16.CoxeterSystem.geometricRepresentation cs v
      (Finsupp.mapDomain D (x.pt + (T x).pt)) = x.pt + (T x).pt := by
    change F16.CoxeterSystem.geometricRepresentation cs v
      ((Finsupp.mapDomain.addMonoidHom (M := ℝ) D) (x.pt + (T x).pt)) = _
    rw [map_add, map_add]
    change F16.CoxeterSystem.geometricRepresentation cs v (Finsupp.mapDomain D x.pt) +
      F16.CoxeterSystem.geometricRepresentation cs v (Finsupp.mapDomain D (T x).pt) = _
    change (T x).pt = _ at hp
    change (T (T x)).pt = _ at hp'
    rw [← hp, ← hp', h₂, add_comm]
  have hiL : i ∉ L := by
    intro hiL
    have h := NF_fixed_pair cs χ hn hz (x.root + (T x).root) (by rwa [hsum]) i hiL
    change (T x).root = _ at hr'
    rw [Finsupp.add_apply, hr, hr'] at h
    by_cases he : D i = i <;> simp [F16.simpleRoot, Finsupp.single_apply, he, Ne.symm, *] at h
  have hdiL : D i ∉ L := fun h => hiL (diagram_twice cs χ hd i ▸ hn.2.1 _ h)
  have ex := vertex_eq_of_root cs χ (hfr _ hx) (negVertex_frame cs χ hz i hiL) hr
  have ey := vertex_eq_of_root cs χ (hfr _ (ht hx)) (negVertex_frame cs χ hz _ hdiL) hr'
  have hs : {x,T x} ⊆ A.val := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr (ht hx))
  have hface := (F16.CpfApi.cpf_isComplex cs χ).2 _ hA.1 _ hs
  have he := hA.2.2.2 _ hface hs (by simp) (by change Finset.image T {x,T x} = _; simp [h₂, Finset.pair_comm])
  refine ⟨hiL, ?_⟩
  cases A with
  | mk a =>
    congr 1
    simpa [orbitAtom, ← ex, ← ey] using he.symm

open Classical in
theorem NATOMS_of_action (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hN : NegAction cs χ (D := D) (L := L) (F := F) (v := v)) :
    ((F16.verts (TWF.Ufirst cs χ F v D L)).filter fun A => ¬ AtomFree cs χ F A).card =
      TWM.orbCount D (TWC.jSet χ F \ L) := by
  classical
  let O := (TWC.jSet χ F \ L).image fun i => ({i,D i} : Finset B)
  have he : ((F16.verts (TWF.Ufirst cs χ F v D L)).filter fun A => ¬ AtomFree cs χ F A) =
      O.image (orbitAtom cs χ) := by
    ext A
    constructor
    · intro hA
      obtain ⟨hU,hbad⟩ := Finset.mem_filter.mp hA
      unfold AtomFree at hbad
      push_neg at hbad
      obtain ⟨x,hx,i,hi,hr⟩ := hbad
      obtain ⟨hiL, eq⟩ := neg_atom_in_first cs χ hd hn hN (mem_verts.mp hU)
        (Finset.mem_singleton_self _) hx hi hr
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨i,
        Finset.mem_sdiff.mpr ⟨by simpa [TWC.jSet] using hi, hiL⟩, rfl⟩, eq.symm⟩
    · intro hA
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hiJ,hiL⟩ := Finset.mem_sdiff.mp hi
      have hc : χ.colour i = TWM.jcol F := by simpa [TWC.jSet] using hiJ
      refine Finset.mem_filter.mpr ⟨mem_verts.mpr (neg_orbit_first cs χ hd hn hN hc hiL), ?_⟩
      intro hf
      exact hf _ (Finset.mem_image.mpr ⟨i, by simp, rfl⟩) i hc rfl
  rw [he, Finset.card_image_of_injective]
  · rfl
  · intro p q hpq
    exact Finset.image_injective (negVertex_injective cs χ) (congrArg F16.AtomOf.val hpq)

theorem neg_map (D : Equiv.Perm B) (i : B) :
    Finsupp.mapDomain D (-F16.simpleRoot i) = -F16.simpleRoot (D i) := by
  change Finsupp.mapDomain.addMonoidHom (M := ℝ) D (-F16.simpleRoot i) = _
  rw [map_neg]
  exact congrArg Neg.neg Finsupp.mapDomain_single

theorem own_simple_neg (b : Bool) (i : B) (hi : χ.colour i = b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (F16.simpleRoot i) = -F16.simpleRoot i := by
  have he : F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (TWM.fundW M i) =
      TWM.fundW M i - F16.simpleRoot i := by
    ext j
    rw [colour_action_coord, weight_spec cs]
    by_cases h : j = i
    · subst j; simp [F16.simpleRoot, hi]
    · simp [F16.simpleRoot, Finsupp.single_apply, h, Ne.symm h]
  have h := colour_twice cs χ b (TWM.fundW M i)
  rw [he, map_sub, he] at h
  linear_combination (norm := abel) -h

theorem S_nonneg_action (a y : B →₀ ℝ)
    (hn : ¬ ∃ i, χ.colour i = false ∧ a = -F16.simpleRoot i)
    (hy : ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ a) = y) :
    (F16.Sx χ ⟨a,y⟩).root = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a ∧
    (F16.Sx χ ⟨a,y⟩).pt = -y := by
  have hroot : F16.Sphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
    rw [F16.Sphi, if_neg hn]
    split
    · obtain ⟨i,hi,rfl | rfl⟩ := ‹∃ _, _› <;> simp [own_simple_neg cs χ true i hi]
    · rfl
  have hlev : a ∉ F16.lev χ 0 := by simpa [F16.lev] using hn
  have hu := Classical.epsilon_spec hy
  change F16.CoxeterSystem.geometricRepresentation cs (F16.chooseU χ a y) (F16.xv χ a) = y at hu
  refine ⟨hroot, ?_⟩
  simp only [F16.Sx, F16.lam, F16.lvlFactor, if_neg hlev, one_mul, map_mul, Module.End.mul_apply]
  rw [← lam_eq_cw_xv, hroot]
  have hl := lam_colour cs χ false a
  change TWU.lamV χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a) = _ at hl
  rw [hl, lam_eq_cw_xv, colour_twice, map_neg, hu]

theorem negAction_S {D : Equiv.Perm B} {L : Finset B} {v : W} (hd : TWM.IsColDiagInv cs χ D) :
    NegAction cs χ (F := F16.Refl.S) (D := D) (L := L) (v := v) := by
  intro i hi z hz x hf hr
  have he : Finsupp.mapDomain D x.root = -F16.simpleRoot (D i) := hr ▸ neg_map D i
  have hy := diagram_lift_point cs χ D hd hz v x hf
  rw [he] at hy
  have h := white_fixed cs χ (D i) ((hd.2.1 i).trans hi) _ hy
  change (F16.Sx χ ⟨Finsupp.mapDomain D x.root,_⟩).root = _ ∧
    (F16.Sx χ ⟨Finsupp.mapDomain D x.root,_⟩).pt = _
  simp only [F18.dact, he, h, and_self]

theorem SUPPORT_S {D : Equiv.Perm B} {L : Finset B} {v : W} (hd : TWM.IsColDiagInv cs χ D)
    (hn : TWM.IsTwNF cs D Finset.univ L v)
    {φ : Finset (F16.AtomOf (F16.CPFVtx B))} (hφ : φ ∈ TWF.Ufirst cs χ .S v D L)
    {A : F16.AtomOf (F16.CPFVtx B)} (ha : A ∈ φ) {x : F16.CPFVtx B} (hx : x ∈ A.val)
    (hN : ∀ j, χ.colour j = false → x.root ≠ -F16.simpleRoot j)
    (i : B) (hi : χ.colour i = false) (hiL : i ∉ L) : x.root i = 0 := by
  obtain ⟨hK,z,hz,hf⟩ := (mem_Ufirst_iff ..).mp hφ
  have inv := (F16.OrbitApi.mem_atoms_iff.mp (atom_in_face cs χ hK ha)).2.2.1
  have hx' : TWM.twT cs χ .S v D x ∈ A.val := inv ▸ Finset.mem_image_of_mem _ hx
  have hnon : ¬ ∃ j, χ.colour j = false ∧ Finsupp.mapDomain D x.root = -F16.simpleRoot j := by
    rintro ⟨j,hj,he⟩
    obtain ⟨k,rfl⟩ := D.surjective j
    apply hN k ((hd.2.1 k).symm.trans hj)
    rw [← neg_map D] at he
    ext t
    simpa only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply] using
      congrArg (fun a : B →₀ ℝ => a (D t)) he
  have hh := S_nonneg_action cs χ _ _ hnon (diagram_lift_point cs χ D hd hz v x (hf _ ha _ hx))
  exact SUPPORT_of_action cs χ hd hn hz .S x (hf _ ha _ hx) (hf _ ha _ hx') hh.1 hh.2 i hi hiL

def SupportAt {D : Equiv.Perm B} {L : Finset B} {v : W} (F : F16.Refl) : Prop :=
  ∀ φ ∈ TWF.Ufirst cs χ F v D L, ∀ A ∈ φ, ∀ x ∈ A.val,
    (∀ k, χ.colour k = TWM.jcol F → x.root ≠ -F16.simpleRoot k) →
    ∀ j, χ.colour j = TWM.jcol F → j ∉ L → x.root j = 0

open Classical in
theorem SPLIT_of_label_laws (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hN : NegAction cs χ (D := D) (L := L) (F := F) (v := v))
    (hs : SupportAt cs χ (D := D) (L := L) (v := v) F)
    (hrev : ∀ a ∈ F16.aPos cs, ∀ j : B, a j = 0 → F16.Compat χ a (-F16.simpleRoot j)) :
    F16.SimpIso (TWF.Ufirst cs χ F v D L) (F16.join
      (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWF.UNfree cs χ F v D L)) := by
  classical
  letI : DecidableEq (B →₀ ℝ) := FunLike.toDecidableEq
  apply SPLIT_of_NAtoms cs χ F v D L (NATOMS_of_action cs χ hd hn hN)
  intro A hA hbad t ht
  have hA' := mem_verts.mp hA
  unfold AtomFree at hbad
  push_neg at hbad
  obtain ⟨x,hx,i,hi,hr⟩ := hbad
  obtain ⟨hiL,eA⟩ := neg_atom_in_first cs χ hd hn hN hA' (Finset.mem_singleton_self _) hx hi hr
  obtain ⟨htK,z,hz,hft⟩ := (mem_Ufirst_iff ..).mp ht
  have hJ {j : B} (hj : j ∈ ({i,D i} : Finset B)) : χ.colour j = TWM.jcol F ∧ j ∉ L := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨hi,hiL⟩
    · obtain rfl := Finset.mem_singleton.mp hj
      exact ⟨(hd.2.1 i).trans hi, fun h => hiL (diagram_twice cs χ hd i ▸ hn.2.1 _ h)⟩
  have hverts {u : F16.CPFVtx B} (hu : u ∈ A.val) : ∃ j ∈ ({i,D i} : Finset B), negVertex cs χ j = u := by
    rw [eA] at hu
    exact Finset.mem_image.mp hu
  have hfa (u) (hu : u ∈ A.val) : TWF.AtFrame cs χ z u := by
    obtain ⟨j,hj,rfl⟩ := hverts hu
    exact negVertex_frame cs χ hz _ (hJ hj).2
  have hfu : ∀ a ∈ insert A t, ∀ u ∈ a.val, TWF.AtFrame cs χ z u := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact hfa
    · exact hft _ h
  apply (mem_Ufirst_iff ..).mpr
  refine ⟨F16.OrbitApi.mem_orbitC_iff.mpr ⟨?_, ?_⟩, z,hz,hfu⟩
  · exact Finset.insert_subset
      ((F16.OrbitApi.mem_orbitC_iff.mp ((mem_Ufirst_iff ..).mp hA').1).1 (Finset.mem_singleton_self _))
      (F16.OrbitApi.mem_orbitC_iff.mp htK).1
  · let old := t.biUnion F16.AtomOf.val
    have htF (u) (hu : u ∈ old) : TWF.AtFrame cs χ z u := by
      obtain ⟨a,ha,hua⟩ := Finset.mem_biUnion.mp hu
      exact hft a ha u hua
    have hold := (cpf_at_frame_iff cs χ z old htF).mp (F16.OrbitApi.mem_orbitC_iff.mp htK).2
    have hnew := (cpf_at_frame_iff cs χ z A.val hfa).mp (F16.OrbitApi.mem_atoms_iff.mp
      (atom_in_face cs χ ((mem_Ufirst_iff ..).mp hA').1 (Finset.mem_singleton_self _))).1
    have hzero {b} (hb : b ∈ old.image F16.CPFVtx.root) {j : B} (hj : j ∈ ({i,D i} : Finset B))
        (hdiff : b ≠ -F16.simpleRoot j) : b j = 0 := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨a,ha,hua⟩ := Finset.mem_biUnion.mp hu
      by_cases hn' : ∀ k, χ.colour k = TWM.jcol F → u.root ≠ -F16.simpleRoot k
      · exact hs t ht a ha u hua hn' j (hJ hj).1 (hJ hj).2
      · push_neg at hn'
        obtain ⟨k,_,he⟩ := hn'
        have hkj : k ≠ j := fun h => hdiff (h ▸ he)
        simp [he,F16.simpleRoot,Ne.symm hkj]
    rw [Finset.biUnion_insert]
    change A.val ∪ old ∈ _
    apply (cpf_at_frame_iff cs χ z _ (fun u hu => (Finset.mem_union.mp hu).elim (hfa u) (htF u))).mpr
    rw [Finset.image_union]
    obtain ⟨ha₁,ha₂⟩ := (F16.CpfApi.mem_gammaC_iff ..).mp hnew
    obtain ⟨hb₁,hb₂⟩ := (F16.CpfApi.mem_gammaC_iff ..).mp hold
    apply (F16.CpfApi.mem_gammaC_iff ..).mpr
    refine ⟨Finset.union_subset ha₁ hb₁, ?_⟩
    have hneg {a} (ha : a ∈ A.val.image F16.CPFVtx.root) :
        ∃ j ∈ ({i,D i} : Finset B), a = -F16.simpleRoot j := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := hverts hu
      exact ⟨j,hj,rfl⟩
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact ha₂ _ ha _ hb hab
    · obtain ⟨j,hj,rfl⟩ := hneg ha
      exact compat_neg_of_coord_zero cs χ j b (hzero hb hj hab.symm)
    · obtain ⟨j,hj,rfl⟩ := hneg hb
      exact hrev a (hb₁ ha) j (hzero ha hj hab)
    · exact hb₂ _ ha _ hb hab

theorem xv_neg (a : B →₀ ℝ) : F16.xv χ (-a) = -F16.xv χ a := by
  symm
  apply xv_unique cs χ
  rw [map_neg]
  linear_combination (norm := abel) -(F39.SxSign.xv_spec cs χ a)

theorem negAction_SR_of_kappa {D : Equiv.Perm B} {L : Finset B} {v : W}
    (hd : TWM.IsColDiagInv cs χ D) (hk : ∀ j, χ.colour j = true → F16.kappa χ (-F16.simpleRoot j) = 1) :
    NegAction cs χ (F := F16.Refl.SR) (D := D) (L := L) (v := v) := by
  intro i hi z hz x hf hr
  let j := D i
  let y := F16.CoxeterSystem.geometricRepresentation cs v (Finsupp.mapDomain D x.pt)
  have hj : χ.colour j = true := (hd.2.1 i).trans hi
  have hroot : Finsupp.mapDomain D x.root = -F16.simpleRoot j := hr ▸ neg_map D i
  have hy := diagram_lift_point cs χ D hd hz v x hf
  rw [hroot] at hy
  have hu := Classical.epsilon_spec hy
  change F16.CoxeterSystem.geometricRepresentation cs (F16.chooseU χ (-F16.simpleRoot j) y)
      (F16.xv χ (-F16.simpleRoot j)) = y at hu
  have hneq (k : B) : -F16.simpleRoot j ≠ F16.simpleRoot k := by
    intro he
    have h := congrArg (fun a : B →₀ ℝ => a j) he
    by_cases hk : k = j <;> simp [F16.simpleRoot, Finsupp.single_apply, hk, *] at h <;> norm_num at h
  have hp : F16.Rphi χ (-F16.simpleRoot j) = F16.simpleRoot j := by
    rw [F16.Rphi, if_neg (fun ⟨k,_,he⟩ => hneq k he), if_pos ⟨j,hj,rfl⟩, neg_neg]
  have hn : ¬∃ k, χ.colour k = false ∧ F16.simpleRoot j = -F16.simpleRoot k := by
    rintro ⟨k,_,he⟩
    exact hneq k (by rw [he,neg_neg])
  rw [xv_neg, map_neg, neg_eq_iff_eq_neg] at hu
  have hRx : F16.Rx χ ⟨-F16.simpleRoot j,y⟩ = ⟨F16.simpleRoot j,-y⟩ := by
    simp [F16.Rx, hp, hk j hj, hu]
  have hS := S_nonneg_action cs χ (F16.simpleRoot j) (-y) hn ⟨_,hu⟩
  change (F16.Sx χ (F16.Rx χ ⟨Finsupp.mapDomain D x.root,y⟩)).root = _ ∧
    (F16.Sx χ (F16.Rx χ ⟨Finsupp.mapDomain D x.root,y⟩)).pt = y
  rw [hroot, hRx]
  exact ⟨hS.1.trans (own_simple_neg cs χ true j hj), hS.2.trans (neg_neg y)⟩

open Classical in
theorem NATOMS_S (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v) :
    ((F16.verts (TWF.Ufirst cs χ .S v D L)).filter fun A => ¬ AtomFree cs χ .S A).card =
      TWM.orbCount D (TWC.jSet χ .S \ L) :=
  NATOMS_of_action cs χ hd hn (negAction_S cs χ hd)

open Classical in
theorem SPLIT_S (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hrev : ∀ a ∈ F16.aPos cs, ∀ j : B, a j = 0 → F16.Compat χ a (-F16.simpleRoot j)) :
    F16.SimpIso (TWF.Ufirst cs χ .S v D L) (F16.join
      (TWF.simplexC (TWM.orbCount D (TWC.jSet χ .S \ L))) (TWF.UNfree cs χ .S v D L)) :=
  SPLIT_of_label_laws cs χ hd hn (negAction_S cs χ hd)
    (fun _ hφ _ ha _ hx => SUPPORT_S cs χ hd hn hφ ha hx) hrev

theorem full_diag_action (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D) (w : W) :
    ∃ u : W, ∀ x : B →₀ ℝ, Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs w x) =
      F16.CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain D x) := by
  induction w using cs.simple_induction with
  | simple i => exact ⟨cs.simple (D i), diag_simple_action cs χ D hd i⟩
  | one => exact ⟨1, by simp⟩
  | mul w v hw hv =>
    obtain ⟨u,hu⟩ := hw
    obtain ⟨p,hp⟩ := hv
    exact ⟨u*p, by simp [Module.End.mul_apply, hu, hp]⟩

theorem diagram_aPos (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D)
    {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) : Finsupp.mapDomain D a ∈ F16.aPos cs := by
  classical
  simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists] at ha ⊢
  rcases ha with ⟨⟨w,j,rfl⟩,hpos⟩ | ⟨j,rfl⟩
  · obtain ⟨u,hu⟩ := full_diag_action cs χ D hd w
    refine Or.inl ⟨⟨u, D j, ?_⟩, ?_⟩
    · rw [hu, show Finsupp.mapDomain D (F16.simpleRoot j) = F16.simpleRoot (D j) from Finsupp.mapDomain_single]
    · intro k
      rw [Finsupp.mapDomain_equiv_apply]
      exact hpos _
  · exact Or.inr ⟨D j, (neg_map D j).symm⟩

theorem root_of_aPos (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) :
    ∃ (w : W) (i : B), F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i) = a := by
  classical
  simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists] at ha
  rcases ha with ⟨h,_⟩ | ⟨i,rfl⟩
  · exact h
  · exact ⟨cs.simple i, i, by rw [simple_action, gram_diag]; module⟩

theorem reflect_xv (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs a) (F16.xv χ a) =
      F16.xv χ a - a := by
  obtain ⟨u,i,hu⟩ := root_of_aPos cs a ha
  have hex : ∃ t, F16.IsRootReflection cs a t := ⟨_,u,i,hu,rfl⟩
  obtain ⟨w,j,hw,he⟩ := Classical.epsilon_spec hex
  change F16.rootRefl cs a = w * cs.simple j * w⁻¹ at he
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let x := F16.xv χ a
  have hw' : ρ w (ρ w⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hg := geometry_invariant cs w (F16.simpleRoot j) (ρ w⁻¹ x)
  change F16.CoxeterMatrix.geometricForm M (ρ w (F16.simpleRoot j)) (ρ w (ρ w⁻¹ x)) = _ at hg
  rw [hw', hw] at hg
  have hn : F16.CoxeterMatrix.geometricForm M a a = 1 := by
    rw [← hu, geometry_invariant, gram_diag]
  let c := χ.prod true * χ.prod false
  have hx : ρ c x = x - a := by
    have h := F39.SxSign.xv_spec cs χ a
    change x - ρ c x = a at h
    linear_combination (norm := abel) -h
  have hB := geometry_invariant cs c x x
  change F16.CoxeterMatrix.geometricForm M (ρ c x) (ρ c x) = _ at hB
  rw [hx] at hB
  simp only [map_sub, LinearMap.sub_apply, hn] at hB
  have hp : 2 * F16.CoxeterMatrix.geometricForm M a x = 1 := by linarith [gram_symm (M := M) a x]
  change ρ (F16.rootRefl cs a) x = x - a
  rw [he, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    show ρ (cs.simple j) (ρ w⁻¹ x) = _ from simple_action cs j (ρ w⁻¹ x), map_sub, map_smul,
    hw', ← hg, hp, one_smul, hw]

theorem xv_coxeter (a : B →₀ ℝ) : F16.xv χ
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (F16.xv χ a) := by
  symm
  apply xv_unique cs χ
  rw [← map_sub, F39.SxSign.xv_spec]

theorem Rx_regular {a y : B →₀ ℝ} (ha : a ∈ F16.aPos cs)
    (hy : ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ a) = y)
    (hw : ¬∃ i, χ.colour i = false ∧ a = F16.simpleRoot i)
    (hb : ¬∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i)
    (hk : F16.kappa χ a = F16.rootRefl cs a) :
    (F16.Rx χ ⟨a,y⟩).pt = y := by
  have hr : F16.Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
    rw [F16.Rphi, if_neg hw, if_neg hb]
  have hs := F39.SxSign.xv_spec cs χ a
  have hx : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (F16.xv χ a) =
      F16.xv χ a - a := by linear_combination (norm := abel) -hs
  have h := reflect_xv cs χ a ha
  have hsq : F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs a)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs a) (F16.xv χ a)) = F16.xv χ a := by
    obtain ⟨w,i,hi⟩ := root_of_aPos cs a ha
    obtain ⟨z,k,_,ht⟩ := Classical.epsilon_spec (show ∃ t, F16.IsRootReflection cs a t from ⟨_,w,i,hi,rfl⟩)
    change F16.rootRefl cs a = _ at ht
    rw [← Module.End.mul_apply, ← map_mul, ht]
    have e : (z * cs.simple k * z⁻¹) * (z * cs.simple k * z⁻¹) = 1 := by
      group; simp [cs.simple_mul_simple_self]
    rw [e, map_one]; rfl
  have hu := Classical.epsilon_spec hy
  change F16.CoxeterSystem.geometricRepresentation cs (F16.chooseU χ a y) (F16.xv χ a) = y at hu
  change F16.CoxeterSystem.geometricRepresentation cs (F16.chooseU χ a y * F16.kappa χ a)
    (F16.xv χ (F16.Rphi χ a)) = y
  rw [hr, xv_coxeter, hx, ← h, hk, map_mul, Module.End.mul_apply, hsq, hu]

def KappaSpec : Prop :=
  (∀ i, χ.colour i = false → F16.kappa χ (F16.simpleRoot i) = 1) ∧
  (∀ i, χ.colour i = true → F16.kappa χ (-F16.simpleRoot i) = 1) ∧
  ∀ a ∈ F16.aPos cs, (¬∃ i, χ.colour i = false ∧ a = F16.simpleRoot i) →
    (¬∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i) → F16.kappa χ a = F16.rootRefl cs a

open Classical in
noncomputable def levelCount (a : B →₀ ℝ) : ℕ :=
  ((List.range χ.order).filter fun n => decide (a ∈ F16.lev χ n)).length

theorem kappa_eq_pow (a : B →₀ ℝ) :
    F16.kappa χ a = (F16.rootRefl cs a) ^ levelCount cs χ a := by
  classical
  unfold F16.kappa levelCount
  generalize List.range χ.order = ns
  induction ns with
  | nil => simp
  | cons n ns ih =>
    by_cases hn : a ∈ F16.lev χ n <;> simp [F16.lvlFactor, hn, ih, pow_succ']

theorem refl_sq (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) : F16.rootRefl cs a ^ 2 = 1 := by
  obtain ⟨u,i,hu⟩ := root_of_aPos cs a ha
  obtain ⟨w,j,_,he⟩ := Classical.epsilon_spec (show ∃ t, F16.IsRootReflection cs a t from ⟨_,u,i,hu,rfl⟩)
  change F16.rootRefl cs a = _ at he
  rw [he, pow_two]
  group; simp [cs.simple_mul_simple_self]

theorem kappa_even (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) (he : Even (levelCount cs χ a)) :
    F16.kappa χ a = 1 := by
  obtain ⟨k,hk⟩ := he
  rw [kappa_eq_pow, hk, ← two_mul, pow_mul, refl_sq cs a ha, one_pow]

theorem kappa_odd (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) (he : Odd (levelCount cs χ a)) :
    F16.kappa χ a = F16.rootRefl cs a := by
  obtain ⟨k,hk⟩ := he
  rw [kappa_eq_pow, hk, pow_succ, pow_mul, refl_sq cs a ha, one_pow, one_mul]

theorem kappaSpec_of_levels
    (hw : ∀ i, χ.colour i = false → Even (levelCount cs χ (F16.simpleRoot i)))
    (hb : ∀ i, χ.colour i = true → Even (levelCount cs χ (-F16.simpleRoot i)))
    (hreg : ∀ a ∈ F16.aPos cs, (¬∃ i, χ.colour i = false ∧ a = F16.simpleRoot i) →
      (¬∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i) → Odd (levelCount cs χ a)) :
    KappaSpec cs χ := by
  classical
  constructor
  · intro i hi
    apply kappa_even cs χ _ _ (hw i hi)
    simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.exists]
    exact Or.inl ⟨⟨1,i,by simp⟩,fun j => by simp [F16.simpleRoot, Finsupp.single_apply]; positivity⟩
  constructor
  · intro i hi
    apply kappa_even cs χ _ _ (hb i hi)
    simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨i,rfl⟩
  · intro a ha hw hb
    exact kappa_odd cs χ a ha (hreg a ha hw hb)

theorem SR_action_of_kappa (hk : KappaSpec cs χ) {a y : B →₀ ℝ} (ha : a ∈ F16.aPos cs)
    (hy : ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ a) = y)
    (hb : ¬∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i)
    (hn : (¬∃ i, χ.colour i = false ∧ a = F16.simpleRoot i) →
      ¬∃ i, χ.colour i = false ∧ F16.Rphi χ a = -F16.simpleRoot i) :
    (F16.SRx χ ⟨a,y⟩).root = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a ∧
      (F16.SRx χ ⟨a,y⟩).pt = -y := by
  by_cases hw : ∃ i, χ.colour i = false ∧ a = F16.simpleRoot i
  · obtain ⟨i,hi,rfl⟩ := hw
    have hu := Classical.epsilon_spec hy
    change F16.CoxeterSystem.geometricRepresentation cs (F16.chooseU χ (F16.simpleRoot i) y)
      (F16.xv χ (F16.simpleRoot i)) = y at hu
    have hr : F16.Rphi χ (F16.simpleRoot i) = -F16.simpleRoot i := by rw [F16.Rphi, if_pos ⟨i,hi,rfl⟩]
    have hh : F16.Rx χ ⟨F16.simpleRoot i,y⟩ = ⟨-F16.simpleRoot i, -y⟩ := by
      simp [F16.Rx, hr, hk.1 i hi, xv_neg, hu]
    have hneg := white_fixed cs χ i hi (-y)
      ⟨F16.chooseU χ (F16.simpleRoot i) y, by simp [xv_neg,hu]⟩
    simp only [F16.SRx, hh, hneg, own_simple_neg cs χ false i hi, and_self]
  · have hr : F16.Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
      rw [F16.Rphi, if_neg hw, if_neg hb]
    have hp := Rx_regular cs χ ha hy hw hb (hk.2.2 _ ha hw hb)
    have hh : F16.Rx χ ⟨a,y⟩ = ⟨F16.Rphi χ a,y⟩ := by
      change F16.CPFVtx.mk _ _ = _
      congr 1
    have he : ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ (F16.Rphi χ a)) = y :=
      ⟨F16.chooseU χ a y * F16.kappa χ a, hp⟩
    have hh' := S_nonneg_action cs χ _ y (hn hw) he
    unfold F16.SRx
    rw [hh]
    refine ⟨hh'.1.trans ?_, hh'.2⟩
    simp [hr, Module.End.mul_apply, colour_twice]

theorem gram_offdiag {i j : B} (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j) ≤ 0 := by
  simp only [F16.simpleRoot, F16.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single,
    one_smul, neg_nonpos]
  by_cases hz : M i j = 0
  · simp [hz]
  · have htwo : 2 ≤ M i j := by have h := M.off_diagonal i j hij; omega
    have htwo' : (2 : ℝ) ≤ M i j := by exact_mod_cast htwo
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · exact le_trans (by linarith [Real.pi_pos]) (div_nonneg Real.pi_pos.le (by positivity))
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) htwo'

theorem rotation_regular {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs)
    (hb : ¬∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i)
    (hw : ¬∃ i, χ.colour i = false ∧ a = F16.simpleRoot i) :
    ¬∃ i, χ.colour i = false ∧ F16.Rphi χ a = -F16.simpleRoot i := by
  classical
  rintro ⟨i,hi,he⟩
  rw [F16.Rphi, if_neg hw, if_neg hb, map_mul, Module.End.mul_apply] at he
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  have hca : ρ (χ.prod false) a = -ρ (χ.prod true) (F16.simpleRoot i) := by
    calc
      _ = ρ (χ.prod true) (ρ (χ.prod true) (ρ (χ.prod false) a)) := (colour_twice cs χ true _).symm
      _ = ρ (χ.prod true) (-F16.simpleRoot i) := congrArg _ he
      _ = _ := map_neg _ _
  have hpos {k} (hk : χ.colour k = true) : 0 ≤ a k := by
    simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at ha
    rcases ha with ⟨_,hp⟩ | ⟨j,heq⟩
    · exact hp k
    · have hne : j ≠ k := by rintro rfl; exact hb ⟨_,hk,heq.symm⟩
      rw [← heq]
      simp [F16.simpleRoot, Ne.symm hne]
  have hc : ρ (χ.prod true) (F16.simpleRoot i) = F16.simpleRoot i := by
    ext k
    cases hk : χ.colour k with
    | false => simp [ρ, colour_action_coord, hk]
    | true =>
      have hki : k ≠ i := by rintro rfl; simp [hk] at hi
      have h := congrArg (fun t : B →₀ ℝ => t k) hca
      change (ρ (χ.prod false) a) k = -(ρ (χ.prod true) (F16.simpleRoot i)) k at h
      simp only [ρ, colour_action_coord, hk, Bool.true_eq_false, if_false, if_true, sub_zero] at h ⊢
      have hzero : F16.simpleRoot i k = 0 := by simp [F16.simpleRoot, hki]
      linarith [gram_offdiag (M := M) hki, hpos hk]
  rw [hc] at hca
  have eq : a = F16.simpleRoot i := calc
    _ = ρ (χ.prod false) (ρ (χ.prod false) a) := (colour_twice cs χ false _).symm
    _ = _ := by rw [hca, map_neg, show ρ (χ.prod false) (F16.simpleRoot i) = _ from own_simple_neg cs χ false i hi, neg_neg]
  exact hw ⟨i,hi,eq⟩

theorem SUPPORT_SR_of_kappa {D : Equiv.Perm B} {L : Finset B} {v : W}
    (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hk : KappaSpec cs χ) :
    SupportAt cs χ (D := D) (L := L) (v := v) .SR := by
  intro φ hφ A ha x hx hN i hi hiL
  obtain ⟨hK,z,hz,hf⟩ := (mem_Ufirst_iff ..).mp hφ
  have hats := F16.OrbitApi.mem_atoms_iff.mp (atom_in_face cs χ hK ha)
  have hx' : TWM.twT cs χ .SR v D x ∈ A.val := hats.2.2.1 ▸ Finset.mem_image_of_mem _ hx
  have hnon : ¬∃ j, χ.colour j = true ∧ Finsupp.mapDomain D x.root = -F16.simpleRoot j := by
    rintro ⟨j,hj,he⟩
    obtain ⟨k,rfl⟩ := D.surjective j
    apply hN k ((hd.2.1 k).symm.trans hj)
    rw [← neg_map D] at he
    ext t
    simpa only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply] using
      congrArg (fun a : B →₀ ℝ => a (D t)) he
  have hxAP : x.root ∈ F16.aPos cs := (F16.CpfApi.mem_gammaC_iff ..).mp
    ((cpf_at_frame_iff cs χ z _ (hf A ha)).mp hats.1) |>.1 (Finset.mem_image_of_mem _ hx)
  have hap := diagram_aPos cs χ D hd hxAP
  have hh := SR_action_of_kappa cs χ hk hap (diagram_lift_point cs χ D hd hz v x (hf _ ha _ hx))
    hnon (rotation_regular cs χ hap hnon)
  exact SUPPORT_of_action cs χ hd hn hz .SR x (hf _ ha _ hx) (hf _ ha _ hx') hh.1 hh.2 i hi hiL

theorem negAction (hd : TWM.IsColDiagInv cs χ D)
    (hk : F = .SR → KappaSpec cs χ) : NegAction cs χ (F := F) (D := D) (L := L) (v := v) := by
  cases F with
  | S => exact negAction_S cs χ hd
  | SR => exact negAction_SR_of_kappa cs χ hd (hk rfl).2.1

open Classical in
theorem NATOMS (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hk : F = .SR → KappaSpec cs χ) :
    ((F16.verts (TWF.Ufirst cs χ F v D L)).filter fun A => ¬ AtomFree cs χ F A).card =
      TWM.orbCount D (TWC.jSet χ F \ L) :=
  NATOMS_of_action cs χ hd hn (negAction cs χ hd hk)

theorem SUPPORT (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hk : F = .SR → KappaSpec cs χ) :
    SupportAt cs χ (D := D) (L := L) (v := v) F := by
  cases F with
  | S => exact fun _ hφ _ ha _ hx => SUPPORT_S cs χ hd hn hφ ha hx
  | SR => exact SUPPORT_SR_of_kappa cs χ hd hn (hk rfl)

open Classical in
theorem SPLIT (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hk : F = .SR → KappaSpec cs χ)
    (hrev : ∀ a ∈ F16.aPos cs, ∀ j : B, a j = 0 → F16.Compat χ a (-F16.simpleRoot j)) :
    F16.SimpIso (TWF.Ufirst cs χ F v D L) (F16.join
      (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWF.UNfree cs χ F v D L)) :=
  SPLIT_of_label_laws cs χ hd hn (negAction cs χ hd hk) (SUPPORT cs χ hd hn hk) hrev

end NegativeOrbits

end Weights

theorem homology_above {V : Type} [LinearOrder V] (X : Finset (Finset V)) (i : ℤ)
    (hi : TWC.cdim X < i) : Subsingleton (F1.homology X i) := by
  haveI : IsEmpty ↥(F1.faces X i) := ⟨fun t => by
    have h := Finset.mem_filter.mp t.property
    have hc := Finset.le_sup (f := Finset.card) h.1
    change ((X.sup Finset.card : ℕ) : ℤ) - 1 < i at hi
    omega⟩
  unfold F1.homology
  infer_instance

theorem homology_on_range {V U : Type} [LinearOrder V] [LinearOrder U]
    {X : Finset (Finset V)} {Y : Finset (Finset U)} (hd : TWC.cdim X = TWC.cdim Y)
    (hh : ∀ i : ℤ, -1 ≤ i → i ≤ TWC.cdim X →
      Nonempty (F1.homology X i ≃ₗ[ℤ] F1.homology Y i)) :
    ∀ i : ℤ, Nonempty (F1.homology X i ≃ₗ[ℤ] F1.homology Y i) := by
  intro i
  by_cases hlo : -1 ≤ i
  · by_cases hhi : i ≤ TWC.cdim X
    · exact hh i hlo hhi
    · have := homology_above X i (lt_of_not_ge hhi)
      have := homology_above Y i (hd ▸ lt_of_not_ge hhi)
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have := F15.Cite.homology_subsingleton_of_lt X i (lt_of_not_ge hlo)
    have := F15.Cite.homology_subsingleton_of_lt Y i (lt_of_not_ge hlo)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

open Classical in
theorem homology_of_chart {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (v : W)
    (D : Equiv.Perm B) (L : Finset B) (pres : F18.ParaPres B W)
    (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
    (g : ∀ j, (pres.Q j).G)
    (hsp : F16.SimpIso (TWF.Ufirst cs χ F v D L)
      (F16.join (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWF.UNfree cs χ F v D L)))
    (hdim : TWC.cdim (TWF.Ufirst cs χ F v D L) = TWC.cdim (TWR.KR pres F π δ g) +
      (TWM.orbCount D (TWC.jSet χ F \ L) : ℤ) + (TWM.swK χ F D Finset.univ L : ℤ))
    (hzero : TWM.orbCount D (TWC.jSet χ F \ L) = 0 → ∀ i : ℤ,
      -1 ≤ i → i ≤ TWC.cdim (TWF.Ufirst cs χ F v D L) → Nonempty (F1.homology (TWF.Ufirst cs χ F v D L) i ≃ₗ[ℤ]
        F1.homology (F16.join (F16.join (TWF.simplexC 0) (TWR.KR pres F π δ g))
          (TWF.crossC (TWM.swK χ F D Finset.univ L))) i)) :
    F16.HomIso (TWF.Ufirst cs χ F v D L)
      (F16.join (F16.join (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWR.KR pres F π δ g))
        (TWF.crossC (TWM.swK χ F D Finset.univ L))) := by
  let r := TWM.orbCount D (TWC.jSet χ F \ L)
  by_cases hr : r = 0
  · refine ⟨hdim.trans (cdim_model _ _ _ ⟨∅, empty_KR pres F π δ g⟩).symm, ?_⟩
    change ∀ i : ℤ, Nonempty (F1.homology _ i ≃ₗ[ℤ]
      F1.homology (F16.join (F16.join (TWF.simplexC r) (TWR.KR pres F π δ g))
        (TWF.crossC (TWM.swK χ F D Finset.univ L))) i)
    rw [hr]
    apply homology_on_range _ (hzero hr)
    have he := hdim.trans (cdim_model (TWR.KR pres F π δ g) r _ ⟨∅, empty_KR pres F π δ g⟩).symm
    change TWC.cdim _ = TWC.cdim (F16.join (F16.join (TWF.simplexC r) _) _) at he
    rwa [hr] at he
  · exact HOMOLOGY_pos _ _ _ r _ (Nat.pos_of_ne_zero hr) (isComplex_UNfree cs χ F v D L)
      (isComplex_KR pres F π δ g) (isComplex_cross _) hsp hdim

theorem DIMS_split {V U : Type} [LinearOrder V] [LinearOrder U]
    {X : Finset (Finset V)} {Y : Finset (Finset U)} {r : ℕ} (hY : Y.Nonempty)
    (hs : F16.SimpIso X (F16.join (TWF.simplexC r) Y)) :
    TWC.cdim X = TWC.cdim Y + (r : ℤ) := by
  have hsimplex : (TWF.simplexC r).Nonempty := ⟨∅, by simp [TWF.simplexC]⟩
  have hd := (F11.simpIso_homIso _ _ hs).1
  change F1.dim X = _
  rw [hd]
  change (((F16.join (TWF.simplexC r) Y).sup Finset.card : ℕ) : ℤ) - 1 =
    ((Y.sup Finset.card : ℕ) : ℤ) - 1 + r
  rw [sup_join hsimplex hY, simplex_sup]
  omega

open Classical in
theorem finish {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (F : F16.Refl) (D : Equiv.Perm B)
    (L : Finset B) (v : W) (pres : F18.ParaPres B W)
    (π : Equiv.Perm (Fin pres.r)) (δ : ∀ j, (pres.Q j).B → (pres.Q (π j)).B)
    (g : ∀ j, (pres.Q j).G)
    (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v)
    (hk : F = .SR → KappaSpec cs χ)
    (hrev : ∀ a ∈ F16.aPos cs, ∀ j : B, a j = 0 → F16.Compat χ a (-F16.simpleRoot j))
    (hdimN : TWC.cdim (TWF.UNfree cs χ F v D L) = TWC.cdim (TWR.KR pres F π δ g) +
      (TWM.swK χ F D Finset.univ L : ℤ))
    (hzero : TWM.orbCount D (TWC.jSet χ F \ L) = 0 → ∀ i : ℤ,
      -1 ≤ i → i ≤ TWC.cdim (TWF.Ufirst cs χ F v D L) → Nonempty (F1.homology (TWF.Ufirst cs χ F v D L) i ≃ₗ[ℤ]
        F1.homology (F16.join (F16.join (TWF.simplexC 0) (TWR.KR pres F π δ g))
          (TWF.crossC (TWM.swK χ F D Finset.univ L))) i)) :
    F16.SimpIso (TWF.Ufirst cs χ F v D L)
        (F16.join (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWF.UNfree cs χ F v D L)) ∧
      F16.HomIso (TWF.Ufirst cs χ F v D L)
        (F16.join (F16.join (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWR.KR pres F π δ g))
          (TWF.crossC (TWM.swK χ F D Finset.univ L))) ∧
      TWC.cdim (TWF.Ufirst cs χ F v D L) = TWC.cdim (TWR.KR pres F π δ g) +
        (TWM.orbCount D (TWC.jSet χ F \ L) : ℤ) + (TWM.swK χ F D Finset.univ L : ℤ) ∧
      TWC.cdim (TWF.Ufirst cs χ F v D L) ≤ TWC.cdim (TWM.Ktw cs χ F v D) := by
  have hsp := SPLIT cs χ hd hn hk hrev
  have hds := DIMS_split ⟨∅, (isComplex_UNfree cs χ F v D L).1⟩ hsp
  have hdim : TWC.cdim (TWF.Ufirst cs χ F v D L) = TWC.cdim (TWR.KR pres F π δ g) +
      (TWM.orbCount D (TWC.jSet χ F \ L) : ℤ) + (TWM.swK χ F D Finset.univ L : ℤ) := by omega
  exact ⟨hsp, homology_of_chart cs χ F v D L pres π δ g hsp hdim hzero, hdim, DIMS_le cs χ F v D L⟩

section Reverse

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

open Classical in
noncomputable def halfTurn (b : Bool) (x : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ k, χ.colour k ≠ b ∧ x = -F16.simpleRoot k then x
  else F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) x

noncomputable def pairForm (u w : B →₀ ℝ) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M (TWU.lamV χ u) w

def compatibleIneq (b : Bool) (u w : B →₀ ℝ) : Prop :=
  (if b then (1 : ℝ) else -1) * pairForm cs χ u (halfTurn cs χ b w) ≤ 0 ∧
  (if b then (1 : ℝ) else -1) * pairForm cs χ w (halfTurn cs χ b u) ≤ 0

theorem pairForm_symm (u w : B →₀ ℝ) : pairForm cs χ u w = pairForm cs χ w u := by
  have coord (x y : B →₀ ℝ) : pairForm cs χ x y = ∑ i, x i * TWU.epsCol χ i * y i := by
    induction y using Finsupp.induction_linear with
    | zero => simp [pairForm]
    | add y z hy hz =>
      unfold pairForm at *
      simp only [map_add, mul_add, Finsupp.add_apply, Finset.sum_add_distrib, hy, hz]
    | single j t =>
      classical
      rw [show Finsupp.single j t = t • F16.simpleRoot j by simp [F16.simpleRoot]]
      unfold pairForm
      simp only [map_smul, smul_eq_mul, Finsupp.smul_apply]
      rw [gram_symm, mul_left_comm, lam_pair]
      simp [F16.simpleRoot, Finsupp.single_apply, mul_ite, mul_comm]
  rw [coord, coord]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pairForm_root (x : B →₀ ℝ) (j : B) :
    pairForm cs χ x (F16.simpleRoot j) = x j * TWU.epsCol χ j ∧
    pairForm cs χ x (-F16.simpleRoot j) = -(x j * TWU.epsCol χ j) := by
  unfold pairForm
  rw [map_neg, mul_neg, gram_symm, lam_pair]
  exact ⟨rfl, rfl⟩

theorem ht_negative (b : Bool) (j : B) :
    halfTurn cs χ b (-F16.simpleRoot j) =
      if χ.colour j = b then F16.simpleRoot j else -F16.simpleRoot j := by
  classical
  by_cases h : χ.colour j = b
  · have no : ¬ ∃ k, χ.colour k ≠ b ∧ -F16.simpleRoot j = -F16.simpleRoot k := by
      rintro ⟨k, hk, he⟩
      have e := Finsupp.single_left_inj (b := (1 : ℝ)) one_ne_zero |>.mp (neg_injective he)
      exact hk (e ▸ h)
    rw [halfTurn, if_neg no, if_pos h, map_neg, own_simple_neg cs χ b j h, neg_neg]
  · simp only [halfTurn, if_pos (show ∃ k, χ.colour k ≠ b ∧ -F16.simpleRoot j = -F16.simpleRoot k from ⟨j,h,rfl⟩), if_neg h]

theorem ht_nonneg {a : B →₀ ℝ} (ha : F16.IsNonneg a) (b : Bool) :
    halfTurn cs χ b a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a := by
  rw [halfTurn, if_neg]
  rintro ⟨j,_,rfl⟩
  have hj := ha j
  norm_num [F16.simpleRoot] at hj

theorem ht_twice (b : Bool) {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    halfTurn cs χ b (halfTurn cs χ b a) = a := by
  classical
  unfold halfTurn
  split
  · rfl
  · rename_i hn
    rw [if_neg, colour_twice]
    rintro ⟨k,hkb,hk⟩
    have h := congrArg (fun t : B →₀ ℝ => t k) hk
    change (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a) k = _ at h
    rw [colour_action_coord, if_neg hkb] at h
    simp [F16.simpleRoot] at h
    simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨_, hp⟩ | ⟨j, rfl⟩
    · linarith [hp k]
    · by_cases hj : j = k
      · subst j; exact hn ⟨k,hkb,rfl⟩
      · simp [F16.simpleRoot, Ne.symm hj] at h

theorem ht_full {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    F16.Rphi χ a = halfTurn cs χ true (halfTurn cs χ false a) := by
  classical
  by_cases hw : ∃ j, χ.colour j = false ∧ a = F16.simpleRoot j
  · obtain ⟨j,hj,rfl⟩ := hw
    have hp : F16.IsNonneg (F16.simpleRoot j) := by
      intro k; simp [F16.simpleRoot,Finsupp.single_apply]; positivity
    rw [F16.Rphi, if_pos ⟨j,hj,rfl⟩, ht_nonneg cs χ hp, own_simple_neg cs χ false j hj, ht_negative]
    simp [hj]
  · rw [F16.Rphi, if_neg hw]
    by_cases hb : ∃ j, χ.colour j = true ∧ a = -F16.simpleRoot j
    · obtain ⟨j,hj,rfl⟩ := hb
      rw [if_pos ⟨j,hj,rfl⟩, ht_negative, if_neg (by simp [hj]), ht_negative, if_pos hj, neg_neg]
    · rw [if_neg hb]
      have hw' : ¬ ∃ j, χ.colour j ≠ false ∧ a = -F16.simpleRoot j := by simpa using hb
      rw [halfTurn, show halfTurn cs χ false a = _ from if_neg hw']
      rw [if_neg, map_mul, Module.End.mul_apply]
      rintro ⟨j,hj,he⟩
      have hwhite : χ.colour j = false := by simpa using hj
      apply hw
      refine ⟨j,hwhite,?_⟩
      calc
        a = _ := (colour_twice cs χ false a).symm
        _ = _ := by rw [he, map_neg, own_simple_neg cs χ false j hwhite, neg_neg]

theorem coord_nonneg_except {v : B →₀ ℝ} (hv : v ∈ F16.aPos cs)
    {i : B} (hne : v ≠ -F16.simpleRoot i) : 0 ≤ v i := by
  classical
  simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨_,h⟩ | ⟨j,rfl⟩
  · exact h i
  · have hji : j ≠ i := by rintro rfl; exact hne rfl
    simp [F16.simpleRoot, Ne.symm hji]

theorem ineq_negative (b : Bool) (i : B) {w : B →₀ ℝ} (hw : w ∈ F16.aPos cs)
    (hw' : halfTurn cs χ b w ∈ F16.aPos cs) (hne : w ≠ -F16.simpleRoot i) :
    compatibleIneq cs χ b (-F16.simpleRoot i) w ↔ w i = 0 := by
  have e₁ : (if b then (1 : ℝ) else -1) * pairForm cs χ (-F16.simpleRoot i) (halfTurn cs χ b w) =
      if χ.colour i = b then -(halfTurn cs χ b w) i else (halfTurn cs χ b w) i := by
    rw [pairForm_symm cs χ, (pairForm_root cs χ _ _).2]
    cases b <;> cases h : χ.colour i <;> simp [TWU.epsCol, h]
  have e₂ : (if b then (1 : ℝ) else -1) * pairForm cs χ w (halfTurn cs χ b (-F16.simpleRoot i)) = w i := by
    rw [ht_negative]
    cases b <;> cases h : χ.colour i <;> simp [TWU.epsCol, (pairForm_root cs χ w i).1,
      (pairForm_root cs χ w i).2, h]
  rw [compatibleIneq, e₁, e₂]
  constructor
  · exact fun h => le_antisymm h.2 (coord_nonneg_except cs hw hne)
  · intro hi
    refine ⟨?_,hi.le⟩
    by_cases h : χ.colour i = b
    · rw [if_pos h, neg_nonpos]
      apply coord_nonneg_except cs hw'
      intro eq
      have h' := ht_twice cs χ b hw
      rw [eq, ht_negative, if_pos h] at h'
      rw [← h'] at hi
      norm_num [F16.simpleRoot] at hi
    · rw [if_neg h, halfTurn]
      split
      · exact hi.le
      · rw [colour_action_coord, if_neg h, sub_zero]; exact hi.le

theorem ineq_switch
    (hclosed : ∀ b a, a ∈ F16.aPos cs → halfTurn cs χ b a ∈ F16.aPos cs)
    (b : Bool) {u w : B →₀ ℝ} (hu : u ∈ F16.aPos cs) (hw : w ∈ F16.aPos cs) (hne : u ≠ w) :
    compatibleIneq cs χ b u w ↔ compatibleIneq cs χ (!b) u w := by
  classical
  by_cases hun : ∃ i, u = -F16.simpleRoot i
  · obtain ⟨i,rfl⟩ := hun
    exact (ineq_negative cs χ b i hw (hclosed _ _ hw) hne.symm).trans
      (ineq_negative cs χ (!b) i hw (hclosed _ _ hw) hne.symm).symm
  by_cases hwn : ∃ i, w = -F16.simpleRoot i
  · obtain ⟨i,rfl⟩ := hwn
    have he := (ineq_negative cs χ b i hu (hclosed _ _ hu) hne).trans
      (ineq_negative cs χ (!b) i hu (hclosed _ _ hu) hne).symm
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_comm.trans (he.trans and_comm)
  have pos {x : B →₀ ℝ} (hx : x ∈ F16.aPos cs) (hn : ¬∃ i, x = -F16.simpleRoot i) :
      F16.IsNonneg x := fun i => coord_nonneg_except cs hx (fun e => hn ⟨i,e⟩)
  have he (t : Bool) (a d : B →₀ ℝ) :
      pairForm cs χ a (F16.CoxeterSystem.geometricRepresentation cs (χ.prod t) d) =
        -pairForm cs χ d (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!t)) a) := by
    rw [pairForm_symm cs χ d, pairForm, pairForm, lam_colour]
    have hg := geometry_invariant cs (χ.prod t) (TWU.lamV χ a)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod t) d)
    rw [colour_twice] at hg
    simp [hg]
  unfold compatibleIneq
  simp only [ht_nonneg cs χ (pos hu hun), ht_nonneg cs χ (pos hw hwn)]
  rw [he b u w, he b w u]
  cases b <;> simp [and_comm]

theorem ineq_half (b : Bool) {u w : B →₀ ℝ} (hu : u ∈ F16.aPos cs) (hw : w ∈ F16.aPos cs) :
    compatibleIneq cs χ b u w ↔ compatibleIneq cs χ b (halfTurn cs χ b u) (halfTurn cs χ b w) := by
  unfold compatibleIneq
  rw [ht_twice cs χ b hu, ht_twice cs χ b hw, pairForm_symm cs χ (halfTurn cs χ b u) w,
    pairForm_symm cs χ (halfTurn cs χ b w) u, and_comm]

theorem reach_negative
    (hR : ∀ x, x ∈ F16.aPos cs → F16.Rphi χ x ∈ F16.aPos cs) {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    ∃ n : ℕ, ∃ i, (F16.Rphi χ)^[n] a = -F16.simpleRoot i := by
  classical
  by_contra hn
  let O := (F16.aPos cs).filter fun x => ∃ n : ℕ, (F16.Rphi χ)^[n] a = x
  have hO : O.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,0,rfl⟩⟩
  let q := fun x : B →₀ ℝ => ∑ i, F16.xv χ x i
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image O q hO
  obtain ⟨hAP,n,hnv⟩ := Finset.mem_filter.mp hv
  have hn' : (F16.Rphi χ)^[n+1] a = F16.Rphi χ v := by rw [Function.iterate_succ_apply', hnv]
  have hv' : F16.Rphi χ v ∈ O := Finset.mem_filter.mpr ⟨hR _ hAP, n+1, hn'⟩
  have ha₀ (i : B) : 0 ≤ v i := coord_nonneg_except cs hAP fun e => hn ⟨n,i,hnv.trans e⟩
  have hpos : ∃ j, 0 < v j := by
    by_contra! h
    have vz : v = 0 := by ext j; exact le_antisymm (h j) (ha₀ j)
    obtain ⟨w,j,hw⟩ := root_of_aPos cs v hAP
    have eg := geometry_invariant cs w (F16.simpleRoot j) (F16.simpleRoot j)
    rw [hw,vz,gram_diag] at eg
    norm_num at eg
  have hw : ¬∃ j, χ.colour j = false ∧ v = F16.simpleRoot j := by
    rintro ⟨j,hj,rfl⟩
    apply hn
    exact ⟨n+1,j,hn'.trans (by rw [F16.Rphi, if_pos ⟨j,hj,rfl⟩])⟩
  have hb : ¬∃ j, χ.colour j = true ∧ v = -F16.simpleRoot j := fun ⟨j,_,he⟩ => hn ⟨n,j,hnv.trans he⟩
  have hstep : F16.xv χ (F16.Rphi χ v) = F16.xv χ v - v := by
    rw [F16.Rphi, if_neg hw, if_neg hb, xv_coxeter]
    linear_combination (norm := abel) -(F39.SxSign.xv_spec cs χ v)
  have hlt := hmin _ hv'
  change (∑ i, F16.xv χ v i) ≤ ∑ i, F16.xv χ (F16.Rphi χ v) i at hlt
  rw [hstep] at hlt
  simp only [Finsupp.sub_apply, Finset.sum_sub_distrib] at hlt
  obtain ⟨j,hj⟩ := hpos
  have := Finset.sum_pos' (fun i (_ : i ∈ (Finset.univ : Finset B)) => ha₀ i) ⟨j,Finset.mem_univ _,hj⟩
  linarith

theorem reverse_compat_of_half_closed
    (hC : ∀ b x, x ∈ F16.aPos cs → halfTurn cs χ b x ∈ F16.aPos cs)
    (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) (j : B) (hj : a j = 0) :
    F16.Compat χ a (-F16.simpleRoot j) := by
  classical
  let R := F16.Rphi χ
  let w := -F16.simpleRoot j
  have hw : w ∈ F16.aPos cs := by
    simp only [F16.aPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ,true_and]
    exact Or.inr ⟨j,rfl⟩
  have hr {x : B →₀ ℝ} (hx : x ∈ F16.aPos cs) : R x ∈ F16.aPos cs := by
    rw [show R x = _ from ht_full cs χ hx]
    exact hC _ _ (hC _ _ hx)
  have hinj (b : Bool) {x y : B →₀ ℝ} (hx : x ∈ F16.aPos cs) (hy : y ∈ F16.aPos cs) (hne : x ≠ y) :
      halfTurn cs χ b x ≠ halfTurn cs χ b y := by
    intro he
    exact hne ((ht_twice cs χ b hx).symm.trans ((congrArg (halfTurn cs χ b) he).trans (ht_twice cs χ b hy)))
  have init : a ≠ w := by
    intro he
    rw [he] at hj
    norm_num [w,F16.simpleRoot] at hj
  have hi : compatibleIneq cs χ false a w := ((ineq_negative cs χ false j ha (hC _ _ ha) init).mpr hj).symm
  have inv (n : ℕ) : (R^[n] a) ∈ F16.aPos cs ∧ (R^[n] w) ∈ F16.aPos cs ∧
      (R^[n] a) ≠ (R^[n] w) ∧ compatibleIneq cs χ false (R^[n] a) (R^[n] w) := by
    induction n with
    | zero => exact ⟨ha,hw,init,hi⟩
    | succ n ih =>
      obtain ⟨hx,hy,hne,hh⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨hr hx,hr hy,?_,?_⟩ <;> rw [show R (R^[n] a) = _ from ht_full cs χ hx,
        show R (R^[n] w) = _ from ht_full cs χ hy]
      · exact hinj true (hC _ _ hx) (hC _ _ hy) (hinj false hx hy hne)
      · have h₁ := (ineq_half cs χ false hx hy).mp hh
        have h₂ := (ineq_switch cs χ hC false (hC _ _ hx) (hC _ _ hy) (hinj false hx hy hne)).mp h₁
        have h₃ := (ineq_half cs χ true (hC _ _ hx) (hC _ _ hy)).mp h₂
        exact (ineq_switch cs χ hC true (hC _ _ (hC _ _ hx)) (hC _ _ (hC _ _ hy))
          (hinj true (hC _ _ hx) (hC _ _ hy) (hinj false hx hy hne))).mp h₃
  obtain ⟨n,i,hn⟩ := reach_negative cs χ (fun x hx => hr hx) ha
  obtain ⟨_,hy,hne,hh⟩ := inv n
  change R^[n] a = _ at hn
  rw [hn] at hne hh
  exact ⟨n,i,hn,(ineq_negative cs χ false i hy (hC _ _ hy) hne.symm).mp hh⟩

theorem half_closed_of_root_sign
    (hsign : ∀ (w : W) (i : B), F16.IsNonneg (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) ∨
      F16.IsNonneg (-F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i))) :
    ∀ b x, x ∈ F16.aPos cs → halfTurn cs χ b x ∈ F16.aPos cs := by
  classical
  intro b x hx
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  have negmem (i : B) : -F16.simpleRoot i ∈ F16.aPos cs := by
    simp only [F16.aPos, Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    exact Or.inr ⟨i,rfl⟩
  have mempos {a : B →₀ ℝ} {w : W} {k : B} (he : ρ w (F16.simpleRoot k) = a) (hp : F16.IsNonneg a) :
      a ∈ F16.aPos cs := by
    simp only [F16.aPos,Finset.mem_union,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    exact Or.inl ⟨⟨(w,k),he⟩,hp⟩
  by_cases hn : ∃ i, x = -F16.simpleRoot i
  · obtain ⟨i,rfl⟩ := hn
    rw [ht_negative]
    split
    · apply mempos (w := 1) (k := i) (by simp [ρ])
      intro k; simp [F16.simpleRoot,Finsupp.single_apply]; positivity
    · exact negmem i
  have hp : F16.IsNonneg x := fun i => coord_nonneg_except cs hx (fun h => hn ⟨i,h⟩)
  obtain ⟨w,k,hw⟩ := root_of_aPos cs x hx
  rw [ht_nonneg cs χ hp]
  have root (v : W) : ρ (v*w) (F16.simpleRoot k) = ρ v x := by simp [ρ, Module.End.mul_apply, hw]
  by_cases hpos : F16.IsNonneg (ρ (χ.prod b) x)
  · exact mempos (root _) hpos
  obtain ⟨i,hi⟩ : ∃ i, (ρ (χ.prod b) x) i < 0 := by simpa [F16.IsNonneg] using hpos
  have hcol : χ.colour i = b := by
    by_contra h
    have h' := colour_action_coord cs χ b x i
    rw [if_neg h, sub_zero] at h'
    exact (not_lt_of_ge (hp i)) (h' ▸ hi)
  have hi' : (ρ (cs.simple i) x) i < 0 := by
    change (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) x) i < 0 at hi
    rw [colour_action_coord, if_pos hcol] at hi
    simpa [ρ, simple_action, F16.simpleRoot] using hi
  have hd := hsign (cs.simple i*w) k
  change F16.IsNonneg (ρ _ _) ∨ F16.IsNonneg (-(ρ _ _)) at hd
  rw [root] at hd
  have hnp := hd.resolve_left fun h => (not_lt_of_ge (h i)) hi'
  have he : x = x i • F16.simpleRoot i := by
    ext j
    by_cases hij : i = j
    · subst j; simp [F16.simpleRoot]
    · have hh := hnp j
      simp [ρ, simple_action, F16.simpleRoot, Ne.symm hij] at hh ⊢
      exact le_antisymm hh (hp j)
  have norm := geometry_invariant cs w (F16.simpleRoot k) (F16.simpleRoot k)
  rw [hw, gram_diag, he] at norm
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, gram_diag, mul_one] at norm
  have h1 : x i = 1 := by nlinarith [hp i]
  rw [h1, one_smul] at he
  rw [he, own_simple_neg cs χ b i hcol]
  exact negmem i

noncomputable def dq (m n : ℕ) : ℝ :=
  if m = 0 then n else Real.sin ((n : ℝ) * (Real.pi / m)) / Real.sin (Real.pi / m)

theorem dq_rules {m : ℕ} (hm : m ≠ 1) :
    dq m 0 = 0 ∧ dq m 1 = 1 ∧
    (∀ n, dq m (n+2) = (2 * Real.cos (Real.pi / m)) * dq m (n+1) - dq m n) ∧
    ∀ n, (m = 0 ∨ n ≤ m) → 0 ≤ dq m n := by
  by_cases hz : m = 0
  · subst m
    refine ⟨by simp [dq], by simp [dq], fun n => ?_, fun n _ => by simp [dq]⟩
    simp [dq]; ring
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  let θ := Real.pi / m
  have hp : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hlt : θ < Real.pi := (div_lt_iff₀ (by linarith : (0:ℝ) < m)).mpr (by nlinarith [Real.pi_pos])
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hlt
  refine ⟨by simp [dq], by simpa [dq,hz] using div_self (ne_of_gt hs), ?_, ?_⟩
  · intro n
    let t : ℝ := ((n:ℝ)+1) * θ
    have h₁ : ((n:ℝ)+2)*θ = t + θ := by dsimp [t]; ring
    have h₂ : (n:ℝ)*θ = t - θ := by dsimp [t]; ring
    simp only [dq, if_neg hz, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    change Real.sin (((n:ℝ)+2)*θ) / _ = _ * (Real.sin t / _) - Real.sin ((n:ℝ)*θ) / _
    rw [h₁,h₂,Real.sin_add,Real.sin_sub]
    ring
  · rintro n (h | h)
    · exact (hz h).elim
    · suffices (n:ℝ)*θ ≤ Real.pi by
        rw [dq,if_neg hz]
        exact div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg (by positivity) hp.le,this⟩) hs.le
      calc (n:ℝ)*θ ≤ (m:ℝ)*θ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp.le
           _ = _ := by dsimp [θ]; field_simp

abbrev alt (i j : B) (n : ℕ) : W := cs.wordProd (CoxeterSystem.alternatingWord i j n)

theorem alt_root {i j : B} (hij : i ≠ j) (n : ℕ) :
    F16.CoxeterSystem.geometricRepresentation cs (alt cs i j n) (F16.simpleRoot i) =
    if Even n then dq (M i j) (n+1) • F16.simpleRoot i + dq (M i j) n • F16.simpleRoot j
    else dq (M i j) n • F16.simpleRoot i + dq (M i j) (n+1) • F16.simpleRoot j := by
  classical
  have hq := dq_rules (M.off_diagonal _ _ hij)
  let d := 2 * Real.cos (Real.pi / M i j)
  have simpAct (k l : B) : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) (F16.simpleRoot l) =
      F16.simpleRoot l + (2 * Real.cos (Real.pi / M k l)) • F16.simpleRoot k := by
    rw [simple_action]
    simp [F16.CoxeterMatrix.geometricForm,F16.simpleRoot,sub_eq_add_neg]
  have self (k : B) : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) (F16.simpleRoot k) =
      -F16.simpleRoot k := by rw [simple_action, gram_diag]; module
  induction n with
  | zero => simp [alt,CoxeterSystem.alternatingWord,hq.1,hq.2.1]
  | succ n ih =>
    have hrec : dq (M i j) (n+2) = d * dq (M i j) (n+1) - dq (M i j) n := hq.2.2.1 n
    change F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd (CoxeterSystem.alternatingWord i j (n+1))) _ = _
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, map_mul, Module.End.mul_apply, ih]
    by_cases h : Even n
    · simp only [h,if_true,Nat.even_add_one,not_true_eq_false,if_false,map_add,map_smul,self,simpAct,
        M.symmetric j i, hrec, d]
      module
    · simp only [h,if_false,Nat.even_add_one,not_false_eq_true,if_true,map_add,map_smul,self,simpAct,
        hrec, d]
      module

theorem shortest_word (w : W) : ∃ l : List B, cs.wordProd l = w ∧ l.length = cs.length w := by
  classical
  unfold CoxeterSystem.length
  generalize_proofs h
  have hs := Nat.find_spec h
  obtain ⟨l,h₁,h₂⟩ := hs
  exact ⟨l,by first | exact h₁ | exact h₂ | exact h₁.symm | exact h₂.symm,
    by first | exact h₁ | exact h₂ | exact h₁.symm | exact h₂.symm⟩

theorem right_descent {w : W} (hw : w ≠ 1) : ∃ j, cs.length (w*cs.simple j) + 1 = cs.length w := by
  obtain ⟨l,hl,hℓ⟩ := shortest_word cs w
  induction l using List.reverseRecOn with
  | nil => exact (hw (by simpa using hl.symm)).elim
  | append_singleton l j _ =>
    refine ⟨j,?_⟩
    have he : w * cs.simple j = cs.wordProd l := by rw [← hl, cs.wordProd_append]; simp [mul_assoc]
    have hle := cs.length_wordProd_le l
    have hlr := cs.length_mul_simple w j
    rw [he] at hlr ⊢
    simp at hℓ
    omega

theorem alt_braid_bound {i j : B} (hm : M i j ≠ 0) (d : ℕ) (hd : M i j ≤ d) (u : W) :
    cs.length (u * alt cs i j d * cs.simple i) + 1 ≤ cs.length u + d := by
  induction d, hd using Nat.le_induction generalizing u with
  | base =>
    have hh := cs.wordProd_braidWord_eq i j
    unfold CoxeterSystem.braidWord at hh
    rw [M.symmetric j i] at hh
    generalize he : M i j = m at *
    cases m with
    | zero => contradiction
    | succ n =>
      unfold alt
      rw [hh, CoxeterSystem.alternatingWord_succ, List.concat_eq_append, cs.wordProd_append]
      simp only [CoxeterSystem.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self, mul_one]
      have h := cs.length_mul_le u (alt cs i j n)
      have hb := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j n)
      rw [CoxeterSystem.length_alternatingWord] at hb
      change cs.length (u * alt cs i j n) + 1 ≤ _
      change cs.length (alt cs i j n) ≤ n at hb
      omega
  | succ n hn ih =>
    unfold alt
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, ← mul_assoc u]
    have h := ih (u * cs.simple (if Even n then j else i))
    have hl := cs.length_mul_simple u (if Even n then j else i)
    unfold alt at h
    omega

theorem geometric_ascent (w : W) (i : B) (hi : cs.length w < cs.length (w * cs.simple i)) :
    F16.IsNonneg (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) := by
  classical
  generalize e : cs.length w = n at *
  induction n using Nat.strong_induction_on generalizing w i with
  | h n ih =>
    by_cases hw : w = 1
    · subst w; intro t; simp [F16.simpleRoot,Finsupp.single_apply]; positivity
    obtain ⟨j,hj⟩ := right_descent cs hw
    have hij : i ≠ j := by rintro rfl; omega
    let P (d : ℕ) := ∃ u, w = u * alt cs i j d ∧ cs.length u + d = n
    have h₁ : P 1 := by
      refine ⟨w * cs.simple j, ?_, by omega⟩
      simp [alt, CoxeterSystem.alternatingWord, mul_assoc]
    let d := Nat.findGreatest P n
    have hd1 : 1 ≤ d := Nat.le_findGreatest (by omega) h₁
    obtain ⟨u,hu,hud⟩ := Nat.findGreatest_spec (by omega : 1 ≤ n) h₁
    change w = u * alt cs i j d at hu
    change cs.length u + d = n at hud
    have hnext : ¬P (d+1) := by
      intro hh
      have ⟨v,_,hv⟩ := hh
      have := Nat.le_findGreatest (by omega : d+1 ≤ n) hh
      change d+1 ≤ d at this
      omega
    have bound (v : W) (d : ℕ) : cs.length (v * alt cs i j d) ≤ cs.length v + d := by
      have he := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j d)
      rw [CoxeterSystem.length_alternatingWord] at he
      exact le_trans (cs.length_mul_le ..) (Nat.add_le_add_left he _)
    have hasc_next : cs.length u < cs.length (u * cs.simple (if Even d then j else i)) := by
      rcases cs.length_mul_simple u (if Even d then j else i) with h | h
      · omega
      · exfalso
        apply hnext
        refine ⟨u * cs.simple (if Even d then j else i), ?_, by omega⟩
        rw [hu]
        change u * alt cs i j d = (u * cs.simple (if Even d then j else i)) *
          cs.wordProd (CoxeterSystem.alternatingWord i j (d+1))
        rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons]
        simp only [mul_assoc, ← mul_assoc (cs.simple _), cs.simple_mul_simple_self, one_mul]
    obtain ⟨d₀,hd₀⟩ : ∃ d₀, d = d₀+1 := ⟨d-1,by omega⟩
    have hasc_prev : cs.length u < cs.length (u * cs.simple (if Even d₀ then j else i)) := by
      have he : w = (u * cs.simple (if Even d₀ then j else i)) * alt cs i j d₀ := by
        rw [hu,hd₀]
        simp only [alt,CoxeterSystem.alternatingWord_succ',cs.wordProd_cons,mul_assoc]
      have le := bound (u * cs.simple (if Even d₀ then j else i)) d₀
      rw [← he] at le
      omega
    simp only [hd₀, Nat.even_add_one] at hasc_next
    have hau : cs.length u < n := by omega
    have hai : cs.length u < cs.length (u * cs.simple i) := by
      by_cases hp : Even d₀ <;> simp [hp] at hasc_next hasc_prev <;> assumption
    have haj : cs.length u < cs.length (u * cs.simple j) := by
      by_cases hp : Even d₀ <;> simp [hp] at hasc_next hasc_prev <;> assumption
    have hposi := ih (cs.length u) hau u i rfl hai
    have hposj := ih (cs.length u) hau u j rfl haj
    have hm : M i j = 0 ∨ d < M i j := by
      by_contra! h
      have le := alt_braid_bound cs h.1 d h.2 u
      rw [← hu] at le
      omega
    have q := (dq_rules (M.off_diagonal _ _ hij)).2.2.2
    have h₀ := q d (hm.imp_right Nat.le_of_lt)
    have h₁' := q (d+1) (hm.imp_right fun hh => by omega)
    intro k
    rw [hu, map_mul, Module.End.mul_apply, alt_root cs hij d]
    split <;> simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] <;>
      exact add_nonneg (mul_nonneg (by assumption) (hposi k)) (mul_nonneg (by assumption) (hposj k))

theorem geometric_root_sign (w : W) (i : B) :
    F16.IsNonneg (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) ∨
      F16.IsNonneg (-F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) := by
  rcases cs.length_mul_simple w i with h | h
  · exact Or.inl (geometric_ascent cs w i (by omega))
  · have he : w * cs.simple i * cs.simple i = w := by simp [mul_assoc]
    have h' := geometric_ascent cs (w * cs.simple i) i (by rw [he]; omega)
    rw [map_mul, Module.End.mul_apply, simple_action cs i, gram_diag] at h'
    have hs : F16.simpleRoot i - (2 * (1:ℝ)) • F16.simpleRoot i = -F16.simpleRoot i := by module
    rw [hs, map_neg] at h'
    exact Or.inr h'

theorem reverse_compat (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) (j : B) (hj : a j = 0) :
    F16.Compat χ a (-F16.simpleRoot j) :=
  reverse_compat_of_half_closed cs χ (half_closed_of_root_sign cs χ (geometric_root_sign cs)) a ha j hj

end Reverse

section Levels

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

noncomputable abbrev rep := F16.CoxeterSystem.geometricRepresentation cs
noncomputable abbrev cox := χ.prod true * χ.prod false
noncomputable abbrev G := F16.CoxeterMatrix.geometricForm M
abbrev dom (x : B →₀ ℝ) := ∀ j, 0 ≤ G (M := M) (F16.simpleRoot j) x

theorem dom_pair {u x : B →₀ ℝ} (hu : F16.IsNonneg u) (hx : dom (M := M) x) :
    0 ≤ G (M := M) u x := by
  classical
  have he : u = ∑ i, u i • F16.simpleRoot i := by
    ext j
    simp [F16.simpleRoot,Finsupp.single_apply,Finset.sum_apply,Finsupp.finsetSum_apply,mul_ite]
  rw [he, map_sum, LinearMap.sum_apply]
  exact Finset.sum_nonneg (fun i _ => by simpa using mul_nonneg (hu i) (hx i))

theorem chamber_unique {w : W} {x y : B →₀ ℝ} (hx : dom (M := M) x) (hy : dom (M := M) y)
    (he : rep cs w x = y) :
    x = y ∧ ∀ j, 0 < G (M := M) (F16.simpleRoot j) x → rep cs w (TWM.fundW M j) = TWM.fundW M j := by
  generalize e : cs.length w = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h : w = 1
    · subst w; simpa using he
    obtain ⟨i,hi⟩ := right_descent cs h
    have ec : w * cs.simple i * cs.simple i = w := by simp [mul_assoc]
    have hneg := geometric_ascent cs (w * cs.simple i) i (by rw [ec]; omega)
    have si : rep cs (cs.simple i) (F16.simpleRoot i) = -F16.simpleRoot i := by rw [simple_action,gram_diag]; module
    change F16.IsNonneg (rep cs (w * cs.simple i) (F16.simpleRoot i)) at hneg
    rw [map_mul,Module.End.mul_apply,si,map_neg] at hneg
    have hle := dom_pair hneg hy
    have hiso := geometry_invariant cs w (F16.simpleRoot i) x
    change G (M := M) (rep cs w (F16.simpleRoot i)) (rep cs w x) = _ at hiso
    rw [he] at hiso
    change 0 ≤ G (M := M) (-(rep cs w (F16.simpleRoot i))) y at hle
    rw [map_neg, LinearMap.neg_apply, hiso] at hle
    have hz : G (M := M) (F16.simpleRoot i) x = 0 := by linarith [hx i]
    have hfix : rep cs (cs.simple i) x = x := by rw [simple_action,hz]; simp
    have h' : rep cs (w * cs.simple i) x = y := by rw [map_mul,Module.End.mul_apply,hfix,he]
    obtain ⟨hxy,hfix'⟩ := ih _ (by omega) h' rfl
    refine ⟨hxy, fun j hj => ?_⟩
    have hij : i ≠ j := by rintro rfl; linarith
    have hsj : rep cs (cs.simple i) (TWM.fundW M j) = TWM.fundW M j := by rw [simple_action,weight_spec cs,if_neg hij]; simp
    have h := hfix' j hj
    rwa [map_mul,Module.End.mul_apply,hsj] at h

include cs in
theorem dom_weight (i : B) : dom (M := M) (TWM.fundW M i) := by
  classical
  intro j
  have h := weight_spec cs i j
  split at h <;> linarith

theorem colour_weight (b : Bool) (i : B) :
    rep cs (χ.prod b) (TWM.fundW M i) =
      if χ.colour i = b then TWM.fundW M i - F16.simpleRoot i else TWM.fundW M i := by
  classical
  ext j
  rw [colour_action_coord,weight_spec cs]
  by_cases h : χ.colour i = b <;> by_cases hji : j = i <;> simp [hji,h,F16.simpleRoot,Finsupp.single_apply, *]

theorem colour_inv (b : Bool) : (χ.prod b)⁻¹ = χ.prod b := inv_eq_of_mul_eq_one_right (colour_sq cs χ b)

theorem fix_simple_of_weight {w : W} (hc : Commute w (cox cs χ)) {i : B}
    (hi : rep cs w (TWM.fundW M i) = TWM.fundW M i) :
    rep cs w (F16.simpleRoot i) = F16.simpleRoot i := by
  have H (c : W) (hw : Commute w c) (hh : rep cs c (TWM.fundW M i) = TWM.fundW M i - F16.simpleRoot i) :
      rep cs w (F16.simpleRoot i) = F16.simpleRoot i := by
    have he := congrArg (fun p : W => rep cs p (TWM.fundW M i)) hw.eq
    simp only [map_mul, Module.End.mul_apply] at he
    rw [hi,hh,map_sub,hi] at he
    exact sub_right_inj.mp he
  cases h : χ.colour i with
  | true =>
    apply H _ hc
    simp [cox,Module.End.mul_apply,colour_weight cs χ,h]
  | false =>
    apply H _ hc.inv_right
    simp [cox,Module.End.mul_apply,colour_inv,colour_weight cs χ,h]

theorem edge_negative {i j : B} (he : (F16.coxeterGraph M).Adj i j) :
    G (M := M) (F16.simpleRoot j) (F16.simpleRoot i) < 0 := by
  have h : M i j ≠ 2 := by
    rcases he.2 with h | h
    · exact h
    · rwa [M.symmetric i j]
  have hne : i ≠ j := he.1
  have hm := M.off_diagonal _ _ hne
  simp only [G,F16.simpleRoot,F16.CoxeterMatrix.geometricForm,Finsupp.linearCombination_single,one_smul,
    M.symmetric j i,neg_lt_zero]
  by_cases hz : M i j = 0
  · simp [hz]
  · have ht : (2:ℝ) < M i j := by exact_mod_cast (show 2 < M i j by omega)
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [div_pos Real.pi_pos (by positivity : 0 < (M i j : ℝ)), Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) ht

theorem centralizer_weight_free (hir : F16.IsIrreducible M) {w : W} (hc : Commute w (cox cs χ))
    (i : B) (hi : rep cs w (TWM.fundW M i) = TWM.fundW M i) : w = 1 := by
  classical
  let P := fun j => rep cs w (TWM.fundW M j) = TWM.fundW M j
  have step {j k : B} (hj : P j) (he : (F16.coxeterGraph M).Adj j k) : P k := by
    let x := (2:ℝ) • TWM.fundW M j - F16.simpleRoot j
    have hfix : rep cs w x = x := by
      dsimp [x]; rw [map_sub,map_smul,show rep cs w _ = _ from hj,fix_simple_of_weight cs χ hc hj]
    have pair (l : B) : G (M := M) (F16.simpleRoot l) x =
        (if l = j then 1 else 0) - G (M := M) (F16.simpleRoot l) (F16.simpleRoot j) := by
      dsimp [x]
      rw [map_sub,map_smul,smul_eq_mul,weight_spec cs]
    have hx : dom (M := M) x := by
      intro l
      rw [pair]
      by_cases h : l = j
      · subst l; simp [gram_diag]
      · simpa [h] using gram_offdiag (M := M) h
    apply (chamber_unique cs hx hx hfix).2 k
    rw [pair,if_neg he.1.symm]
    linarith [edge_negative he]
  have hw {j k : B} (p : (F16.coxeterGraph M).Walk j k) : P j → P k := by
    induction p with
    | nil => exact id
    | cons he _ ih => exact fun hj => ih (step hj he)
  have hall (j : B) : P j := (hir.2.preconnected i j).elim fun p => hw p hi
  by_contra h
  obtain ⟨j,hj⟩ := right_descent cs h
  have he : w * cs.simple j * cs.simple j = w := by simp [mul_assoc]
  have hneg := geometric_ascent cs (w*cs.simple j) j (by rw [he]; omega)
  have hs : rep cs (cs.simple j) (F16.simpleRoot j) = -F16.simpleRoot j := by rw [simple_action,gram_diag]; module
  change F16.IsNonneg (rep cs (w * cs.simple j) _) at hneg
  rw [map_mul,Module.End.mul_apply,hs,map_neg,fix_simple_of_weight cs χ hc (hall j)] at hneg
  have := hneg j
  norm_num [F16.simpleRoot] at this

abbrev bit {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) : ℤ := if χ.colour i then 1 else 0

theorem wt_period (hir : F16.IsIrreducible M) (i : B) {p q : ℤ}
    (he : rep cs ((cox cs χ)^p) (TWM.fundW M i) = rep cs ((cox cs χ)^q) (TWM.fundW M i)) :
    (orderOf (cox cs χ) : ℤ) ∣ p-q := by
  apply orderOf_dvd_iff_zpow_eq_one.mpr
  apply centralizer_weight_free cs χ hir ((Commute.refl _).zpow_left _) i
  rw [show p-q = -q+p by omega, zpow_add, map_mul,Module.End.mul_apply,he,
    ← Module.End.mul_apply,← map_mul,← zpow_add,neg_add_cancel,zpow_zero,map_one]
  rfl

theorem wt_same (i j : B) (p : ℤ)
    (he : rep cs ((cox cs χ)^p) (TWM.fundW M i) = TWM.fundW M j) : i=j := by
  classical
  have hh := (chamber_unique cs (dom_weight cs i) (dom_weight cs j) he).1
  by_contra h
  have hi := weight_spec cs i i
  rw [hh,weight_spec cs j i,if_neg h] at hi
  simpa using hi

theorem flip_weight (i j : B) :
    rep cs (χ.prod (!χ.colour i)) (TWM.fundW M j) =
      rep cs ((cox cs χ) ^ (bit χ j - bit χ i)) (TWM.fundW M j) := by
  cases hi : χ.colour i <;> cases hj : χ.colour j <;>
    simp [bit,hi,hj,cox,Module.End.mul_apply,colour_inv,colour_weight cs χ]

theorem antipode_clock (hir : F16.IsIrreducible M) (i j : B) (p : ℤ)
    (he : rep cs ((cox cs χ)^p) (TWM.fundW M i) = -TWM.fundW M j) :
    (orderOf (cox cs χ) : ℤ) ∣ 2*p + bit χ j - bit χ i := by
  let c := cox cs χ
  let f := χ.prod (!χ.colour i)
  have hf : SemiconjBy f c c⁻¹ := by
    cases hi : χ.colour i
    · simp [SemiconjBy,f,c,cox,hi,colour_inv,← mul_assoc,colour_sq,mul_assoc (χ.prod false),colour_sq]
    · simp [SemiconjBy,f,c,cox,hi,colour_inv,mul_assoc,colour_sq]
  have hfp := (hf.zpow_right p).eq
  have hfi : rep cs f (TWM.fundW M i) = TWM.fundW M i := by
    cases hi : χ.colour i <;> simp [f,hi,colour_weight cs χ]
  change rep cs (c ^ p) _ = _ at he
  have h1 : rep cs (c ^ (-p)) (TWM.fundW M i) =
      rep cs (c ^ (bit χ j - bit χ i + p)) (TWM.fundW M i) := by
    calc
      _ = rep cs f (rep cs (c ^ p) (TWM.fundW M i)) := by
        rw [← Module.End.mul_apply,← map_mul,hfp,map_mul,Module.End.mul_apply,hfi]
        simp
      _ = -rep cs f (TWM.fundW M j) := by rw [he,map_neg]
      _ = _ := by rw [show rep cs f _ = _ from flip_weight cs χ i j,zpow_add,map_mul,Module.End.mul_apply,he,map_neg]
  have hd := wt_period cs χ hir i h1.symm
  convert hd using 1 <;> ring

noncomputable def seed {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) : B →₀ ℝ :=
  if χ.colour i then F16.simpleRoot i else -F16.simpleRoot i

abbrev exceptional {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (a : B →₀ ℝ) := ∃ j, a = -seed χ j

theorem no_exception {a : B →₀ ℝ} : ¬ exceptional χ a ↔
    (¬∃ j, χ.colour j = false ∧ a = F16.simpleRoot j) ∧
    (¬∃ j, χ.colour j = true ∧ a = -F16.simpleRoot j) := by
  constructor
  · intro h
    constructor <;> rintro ⟨j,hj,rfl⟩ <;> apply h <;> exact ⟨j,by simp [seed,hj]⟩
  · rintro ⟨hw,hb⟩ ⟨j,rfl⟩
    cases hj : χ.colour j
    · exact hw ⟨j,hj,by simp [seed,hj]⟩
    · exact hb ⟨j,hj,by simp [seed,hj]⟩

theorem seed_mem (i : B) : seed χ i ∈ F16.aPos cs := by
  classical
  simp only [F16.aPos,Finset.mem_union,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  cases hi : χ.colour i
  · exact Or.inr ⟨i,by simp [seed,hi]⟩
  · refine Or.inl ⟨⟨(1,i),by simp [seed,hi]⟩,?_⟩
    intro l; simp [seed,hi,F16.simpleRoot,Finsupp.single_apply]; positivity

theorem seed_regular (i : B) : ¬ exceptional χ (seed χ i) := by
  rintro ⟨j,h⟩
  have hij : j=i := by
    by_contra hn
    have e := congrArg (fun t : B →₀ ℝ => t i) h
    cases hi : χ.colour i <;> cases hj : χ.colour j <;> norm_num [seed,hi,hj,F16.simpleRoot,hn] at e
  subst j
  have e := congrArg (fun t : B →₀ ℝ => t i) h
  cases hi : χ.colour i <;> norm_num [seed,hi,F16.simpleRoot] at e

theorem rotation_closed {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) : F16.Rphi χ a ∈ F16.aPos cs := by
  have hc := half_closed_of_root_sign cs χ (geometric_root_sign cs)
  rw [ht_full cs χ ha]
  exact hc _ _ (hc _ _ ha)

theorem regular_rotation {a : B →₀ ℝ} (ha : ¬ exceptional χ a) :
    F16.Rphi χ a = rep cs (cox cs χ) a := by
  obtain ⟨hw,hb⟩ := (no_exception cs χ).mp ha
  rw [F16.Rphi,if_neg hw,if_neg hb]

theorem reach_exception {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    ∃ n : ℕ, exceptional χ ((F16.Rphi χ)^[n] a) := by
  let R := F16.Rphi χ
  have hr : ∀ x ∈ F16.aPos cs, R x ∈ F16.aPos cs := fun _ => rotation_closed cs χ
  obtain ⟨n,i,h⟩ := reach_negative cs χ hr (hr _ ha)
  have hh : R (R^[n] a) = -F16.simpleRoot i := by
    exact ((Function.iterate_succ_apply' R n a).symm.trans (Function.iterate_succ_apply R n a)).trans h
  by_cases hn : exceptional χ (R^[n] a)
  · exact ⟨n,hn⟩
  have hap (l : ℕ) : R^[l] a ∈ F16.aPos cs := by
    induction l with
    | zero => exact ha
    | succ m ih => rw [Function.iterate_succ_apply']; exact hr _ ih
  obtain ⟨hw,hb⟩ := (no_exception cs χ).mp hn
  cases hi : χ.colour i
  · exact False.elim (rotation_regular cs χ (hap n) hb hw ⟨i,hi,hh⟩)
  · exact ⟨n+1,i,by rw [Function.iterate_succ_apply']; simpa [seed,hi] using hh⟩

theorem xv_seed (i : B) : F16.xv χ (seed χ i) =
    rep cs ((cox cs χ)^(bit χ i - 1)) (TWM.fundW M i) := by
  symm
  apply xv_unique cs χ
  cases hi : χ.colour i
  · simp [bit,seed,hi,cox,Module.End.mul_apply,colour_inv,colour_weight cs χ,map_sub,own_simple_neg cs χ false i hi]
  · simp [bit,seed,hi,cox,Module.End.mul_apply,colour_weight cs χ]

noncomputable abbrev raw (i : B) (k : ℕ) := rep cs ((cox cs χ)^k) (seed χ i)

theorem xv_raw (i : B) (k : ℕ) : F16.xv χ (raw cs χ i k) =
    rep cs ((cox cs χ)^((k : ℤ) + bit χ i - 1)) (TWM.fundW M i) := by
  induction k with
  | zero => simpa [raw] using xv_seed cs χ i
  | succ k ih =>
    change F16.xv χ (rep cs ((cox cs χ)^(k+1)) (seed χ i)) = _
    rw [pow_succ',map_mul,Module.End.mul_apply,xv_coxeter,show F16.xv χ (raw cs χ i k) = _ from ih]
    rw [show (↑(k+1 : ℕ) : ℤ)+bit χ i-1 = 1+((k:ℤ)+bit χ i-1) by push_cast; omega,zpow_add,zpow_one]
    simp only [cox,map_mul,Module.End.mul_apply]

theorem raw_exception_clock (hir : F16.IsIrreducible M) (i j : B) (k : ℕ)
    (he : raw cs χ i k = -seed χ j) :
    (orderOf (cox cs χ) : ℤ) ∣ 2*(k:ℤ)+bit χ i-bit χ j := by
  have hh := congrArg (F16.xv χ) he
  rw [xv_raw,xv_neg,xv_seed] at hh
  let c := cox cs χ
  have eq : rep cs (c^((k:ℤ)+bit χ i-bit χ j)) (TWM.fundW M i) = -TWM.fundW M j := by
    rw [show (k:ℤ)+bit χ i-bit χ j = -(bit χ j-1)+((k:ℤ)+bit χ i-1) by omega,zpow_add,map_mul,Module.End.mul_apply,hh,map_neg,
      ← Module.End.mul_apply,← map_mul,← zpow_add,neg_add_cancel,zpow_zero,map_one]
    rfl
  have h := antipode_clock cs χ hir i j _ eq
  convert h using 1 <;> ring

theorem clock_window (hir : F16.IsIrreducible M) (i j : B) (k : ℕ)
    (hk : k < orderOf (cox cs χ)) (he : raw cs χ i k = -seed χ j) :
    2*(k:ℤ)+bit χ i = (orderOf (cox cs χ) : ℤ) + bit χ j := by
  have hk₀ : k ≠ 0 := by
    rintro rfl
    exact seed_regular cs χ i ⟨j,by simpa [raw] using he⟩
  have h := raw_exception_clock cs χ hir i j k he
  let d : ℤ := 2*(k:ℤ)+bit χ i-bit χ j
  let m : ℤ := orderOf (cox cs χ)
  have bi : bit χ i = 0 ∨ bit χ i = 1 := by cases hi : χ.colour i <;> simp [bit,hi]
  have bj : bit χ j = 0 ∨ bit χ j = 1 := by cases hj : χ.colour j <;> simp [bit,hj]
  have hpos : 0 < d := by dsimp [d]; omega
  have hupper : d < 2*m := by dsimp [d,m]; omega
  have hm : m ∣ d := h
  by_contra hne
  have hle := Int.le_of_dvd hpos hm
  have hgap : 0 < d-m := by dsimp [d,m] at *; omega
  have := Int.le_of_dvd hgap (dvd_sub hm (dvd_refl m))
  omega

theorem first_exception (hir : F16.IsIrreducible M) (i : B) :
    ∃ k < orderOf (cox cs χ), ∃ j, raw cs χ i k = -seed χ j ∧
      2*(k:ℤ)+bit χ i = (orderOf (cox cs χ) : ℤ)+bit χ j := by
  classical
  let R := F16.Rphi χ
  let c := cox cs χ
  have hh := reach_exception cs χ (seed_mem cs χ i)
  let k := Nat.find hh
  have hraw (l : ℕ) (hl : l ≤ k) : R^[l] (seed χ i) = raw cs χ i l := by
    induction l with
    | zero => simp [raw]
    | succ l ih =>
      have reg : ¬ exceptional χ (R^[l] (seed χ i)) := Nat.find_min hh (by omega : l < k)
      rw [Function.iterate_succ_apply',show R _ = _ from regular_rotation cs χ reg,ih (by omega)]
      simp [raw,pow_succ',Module.End.mul_apply]
  obtain ⟨j,hj⟩ := Nat.find_spec hh
  change R^[k] (seed χ i) = -seed χ j at hj
  rw [hraw k le_rfl] at hj
  let n := k % orderOf c
  have hmod : raw cs χ i n = -seed χ j := by simpa [raw,n,c,pow_mod_orderOf] using hj
  have hn : n < orderOf c := Nat.mod_lt _ (orderOf_pos c)
  exact ⟨n,hn,j,hmod,clock_window cs χ hir i j n hn hmod⟩

theorem bit_cases (i : B) : bit χ i = 0 ∨ bit χ i = 1 := by
  cases hi : χ.colour i <;> simp [bit,hi]

theorem raw_regular (hir : F16.IsIrreducible M) (i : B) (k : ℕ)
    (ht : 2*(k:ℤ)+bit χ i < χ.order) : ¬ exceptional χ (raw cs χ i k) := by
  rintro ⟨j,hj⟩
  change 2*(k:ℤ)+bit χ i < (orderOf (cox cs χ) : ℤ) at ht
  have hk := bit_cases cs χ i
  have h := clock_window cs χ hir i j k (by omega) hj
  rcases bit_cases cs χ j with h' | h' <;> omega

theorem iterate_seed (hir : F16.IsIrreducible M) (i : B) (k : ℕ)
    (ht : 2*(k:ℤ)+bit χ i < (χ.order:ℤ)+2) :
    (F16.Rphi χ)^[k] (seed χ i) = raw cs χ i k := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    push_cast at ht
    have hk := raw_regular cs χ hir i k (by omega)
    rw [Function.iterate_succ_apply',ih (by omega),regular_rotation cs χ hk]
    simp only [raw,pow_succ',map_mul,Module.End.mul_apply]

theorem level_iff (hir : F16.IsIrreducible M) {a : B →₀ ℝ} (t : ℕ) (ht : t < χ.order) :
    a ∈ F16.lev χ t ↔ ∃ i, ∃ k : ℕ, 2*(k:ℤ)+bit χ i = t ∧ a = raw cs χ i k := by
  classical
  rw [F16.lev]
  by_cases he : t%2=0
  · rw [if_pos he]
    constructor
    · rintro ⟨x,⟨i,hi,rfl⟩,rfl⟩
      have hc : bit χ i = 0 := by simp [bit,hi]
      refine ⟨i,t/2,by omega,?_⟩
      simpa [seed,hi] using iterate_seed cs χ hir i (t/2) (by omega)
    · rintro ⟨i,k,h,rfl⟩
      have hi : χ.colour i = false := by
        cases hh : χ.colour i
        · rfl
        · simp [bit,hh] at h; omega
      have hc : bit χ i = 0 := by simp [bit,hi]
      have hk : t/2=k := by omega
      exact ⟨seed χ i,⟨i,hi,by simp [seed,hi]⟩,hk ▸ iterate_seed cs χ hir i k (by omega)⟩
  · rw [if_neg he]
    constructor
    · rintro ⟨x,⟨i,hi,rfl⟩,rfl⟩
      have hc : bit χ i = 1 := by simp [bit,hi]
      refine ⟨i,t/2,by omega,?_⟩
      simpa [seed,hi] using iterate_seed cs χ hir i (t/2) (by omega)
    · rintro ⟨i,k,h,rfl⟩
      have hi : χ.colour i = true := by
        cases hh : χ.colour i
        · simp [bit,hh] at h; omega
        · rfl
      have hc : bit χ i = 1 := by simp [bit,hi]
      have hk : t/2=k := by omega
      exact ⟨seed χ i,⟨i,hi,by simp [seed,hi]⟩,hk ▸ iterate_seed cs χ hir i k (by omega)⟩

theorem level_unique (hir : F16.IsIrreducible M) {a : B →₀ ℝ} {t u : ℕ}
    (ht : t < χ.order) (hu : u < χ.order) (hat : a ∈ F16.lev χ t) (hau : a ∈ F16.lev χ u) : t=u := by
  obtain ⟨i,k,hk,he⟩ := (level_iff cs χ hir t ht).mp hat
  obtain ⟨j,l,hl,hf⟩ := (level_iff cs χ hir u hu).mp hau
  have hh := congrArg (F16.xv χ) (he.symm.trans hf)
  rw [xv_raw,xv_raw] at hh
  let c := cox cs χ
  have eq : rep cs (c^(((k:ℤ)+bit χ i-1)-((l:ℤ)+bit χ j-1))) (TWM.fundW M i) = TWM.fundW M j := by
    rw [show ((k:ℤ)+bit χ i-1)-((l:ℤ)+bit χ j-1) = -((l:ℤ)+bit χ j-1)+((k:ℤ)+bit χ i-1) by omega,
      zpow_add,map_mul,Module.End.mul_apply,hh,← Module.End.mul_apply,← map_mul,← zpow_add,neg_add_cancel,zpow_zero,map_one]
    rfl
  have hij := wt_same cs χ i j _ eq
  subst j
  have hd := wt_period cs χ hir i hh
  have hd' : (χ.order:ℤ) ∣ (k:ℤ)-l := by
    change (orderOf (cox cs χ) : ℤ) ∣ (k:ℤ)-l
    convert hd using 1 <;> omega
  have hbit := bit_cases cs χ i
  rcases lt_trichotomy k l with h | h | h
  · have hh' := dvd_neg.mpr hd'
    have hh₁ : 0 < -((k:ℤ)-l) := by omega
    have := Int.le_of_dvd hh₁ hh'
    omega
  · omega
  · have := Int.le_of_dvd (show 0 < (k:ℤ)-l by omega) hd'
    omega

theorem no_special_level (hir : F16.IsIrreducible M) {a : B →₀ ℝ} {t : ℕ}
    (ht : t < χ.order) (hat : a ∈ F16.lev χ t) : ¬ exceptional χ a := by
  obtain ⟨i,k,hk,rfl⟩ := (level_iff cs χ hir t ht).mp hat
  exact raw_regular cs χ hir i k (by omega)

theorem order_gt_one (hir : F16.IsIrreducible M) : 1 < χ.order := by
  have hp := orderOf_pos (cox cs χ)
  change 1 < orderOf (cox cs χ)
  by_contra h
  have h1 : orderOf (cox cs χ) = 1 := by omega
  have hc : cox cs χ = 1 := orderOf_eq_one_iff.mp h1
  obtain ⟨i⟩ := hir.1
  have hh := F39.SxSign.xv_spec cs χ (F16.simpleRoot i)
  change _ - rep cs (cox cs χ) _ = _ at hh
  rw [hc,map_one] at hh
  have := congrArg (fun t : B →₀ ℝ => t i) hh
  simpa [F16.simpleRoot] using this

theorem rotate_special (i : B) : F16.Rphi χ (-seed χ i) = seed χ i := by
  cases hi : χ.colour i
  · simp only [seed,hi,Bool.false_eq_true,if_false,neg_neg]
    rw [F16.Rphi,if_pos ⟨i,hi,rfl⟩]
  · have hn : ¬∃ j, χ.colour j = false ∧ -F16.simpleRoot i = F16.simpleRoot j := by
      rintro ⟨j,_,h⟩
      have hh := congrArg (fun t : B →₀ ℝ => t i) h
      by_cases hji : j=i <;> norm_num [F16.simpleRoot,Finsupp.single_apply,hji] at hh
    simp only [seed,hi,if_true]
    rw [F16.Rphi,if_neg hn,if_pos ⟨i,hi,rfl⟩,neg_neg]

theorem level_cover (hir : F16.IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs)
    (hreg : ¬ exceptional χ a) : ∃ t < χ.order, a ∈ F16.lev χ t := by
  classical
  let R := F16.Rphi χ
  let Good := fun x => exceptional χ x ∨ ∃ i, ∃ k : ℕ, 2*(k:ℤ)+bit χ i < χ.order ∧ x = raw cs χ i k
  have step {x} (hx : Good x) : Good (R x) := by
    rcases hx with ⟨i,rfl⟩ | ⟨i,k,hk,rfl⟩
    · right
      refine ⟨i,0,?_,?_⟩
      · have := bit_cases cs χ i; have := order_gt_one cs χ hir; omega
      · simpa [R,raw] using rotate_special cs χ i
    · have hr := regular_rotation cs χ (raw_regular cs χ hir i k hk)
      have he : R (raw cs χ i k) = raw cs χ i (k+1) := by simpa only [R,raw,pow_succ',map_mul,Module.End.mul_apply] using hr
      by_cases hk' : 2*((k:ℤ)+1)+bit χ i < χ.order
      · exact Or.inr ⟨i,k+1,by push_cast; exact hk',he⟩
      obtain ⟨l,_,j,hj,hl⟩ := first_exception cs χ hir i
      change 2*(l:ℤ)+bit χ i = (χ.order:ℤ)+bit χ j at hl
      have hb := bit_cases cs χ j
      have hl' : l=k+1 := by omega
      exact Or.inl ⟨j,he.trans (hl' ▸ hj)⟩
  let A := ↥(F16.aPos cs)
  let ht (b : Bool) : A ≃ A := {
    toFun := fun x => ⟨halfTurn cs χ b x.1,half_closed_of_root_sign cs χ (geometric_root_sign cs) b x.1 x.2⟩
    invFun := fun x => ⟨halfTurn cs χ b x.1,half_closed_of_root_sign cs χ (geometric_root_sign cs) b x.1 x.2⟩
    left_inv := fun x => Subtype.ext (ht_twice cs χ b x.2)
    right_inv := fun x => Subtype.ext (ht_twice cs χ b x.2) }
  let e := (ht false).trans (ht true)
  have ev (x : A) : (e x).val = R x.val := (ht_full cs χ x.2).symm
  have evn (x : A) (n : ℕ) : ((e^n) x).val = R^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ev,Function.iterate_succ_apply',ih]
  let a' : A := ⟨a,ha⟩
  obtain ⟨n,hn⟩ := reach_exception cs χ ha
  have hg : Good (((e^n) a').val) := Or.inl (by rwa [evn])
  have hiter (l : ℕ) : Good (((e^l) ((e^n) a')).val) := by
    induction l with
    | zero => exact hg
    | succ l ih => rw [pow_succ',Equiv.Perm.mul_apply,ev]; exact step ih
  let m := orderOf e
  have hn' : n ≤ m*n := Nat.le_mul_of_pos_left _ (orderOf_pos e)
  have hall := hiter (m*n-n)
  rw [← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel hn',pow_mul,pow_orderOf_eq_one,one_pow] at hall
  change Good a at hall
  obtain ⟨i,k,hk,he⟩ := hall.resolve_left hreg
  let t := 2*k + (if χ.colour i then 1 else 0)
  have ht' : 2*(k:ℤ)+bit χ i = t := by cases hi : χ.colour i <;> simp [t,bit,hi]
  refine ⟨t,by omega,(level_iff cs χ hir t (by omega)).mpr ⟨i,k,ht',he⟩⟩

theorem level_count_exact (hir : F16.IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    (exceptional χ a → levelCount cs χ a = 0) ∧ (¬ exceptional χ a → levelCount cs χ a = 1) := by
  classical
  let ns := (List.range χ.order).filter fun n => decide (a ∈ F16.lev χ n)
  have hn (t : ℕ) : t ∈ ns.toFinset ↔ t < χ.order ∧ a ∈ F16.lev χ t := by simp [ns]
  have hc : ns.toFinset.card = levelCount cs χ a := List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← hc]
  constructor
  · intro he
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun t h => (no_special_level cs χ hir (hn t |>.mp h).1 (hn t |>.mp h).2) he
  · intro hr
    obtain ⟨t,ht,hat⟩ := level_cover cs χ hir ha hr
    apply Finset.card_eq_one.mpr
    refine ⟨t,?_⟩
    ext u
    rw [hn,Finset.mem_singleton]
    constructor
    · rintro ⟨hu,hau⟩
      exact level_unique cs χ hir hu ht hau hat
    · rintro rfl; exact ⟨ht,hat⟩

theorem kappaSpec_irreducible (hir : F16.IsIrreducible M) : KappaSpec cs χ := by
  classical
  apply kappaSpec_of_levels
  · intro i hi
    have hem : exceptional χ (F16.simpleRoot i) := ⟨i,by simp [seed,hi]⟩
    have ha : F16.simpleRoot i ∈ F16.aPos cs := by
      simp only [F16.aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,true_and]
      exact Or.inl ⟨⟨(1,i),by simp⟩,fun j => by simp [F16.simpleRoot, Finsupp.single_apply]; positivity⟩
    rw [(level_count_exact cs χ hir ha).1 hem]
    exact ⟨0,rfl⟩
  · intro i hi
    have hem : exceptional χ (-F16.simpleRoot i) := ⟨i,by simp [seed,hi]⟩
    have ha : -F16.simpleRoot i ∈ F16.aPos cs := by
      simp only [F16.aPos, Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
      exact Or.inr ⟨i,rfl⟩
    rw [(level_count_exact cs χ hir ha).1 hem]
    exact ⟨0,rfl⟩
  · intro a ha hw hb
    rw [(level_count_exact cs χ hir ha).2 ((no_exception cs χ).mpr ⟨hw,hb⟩)]
    exact odd_one

open Classical in
theorem SPLIT_irreducible (hir : F16.IsIrreducible M) (F : F16.Refl) {D : Equiv.Perm B} {L : Finset B} {v : W}
    (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v) :
    F16.SimpIso (TWF.Ufirst cs χ F v D L) (F16.join
      (TWF.simplexC (TWM.orbCount D (TWC.jSet χ F \ L))) (TWF.UNfree cs χ F v D L)) :=
  SPLIT cs χ hd hn (fun _ => kappaSpec_irreducible cs χ hir) (reverse_compat cs χ)

open Classical in
theorem cdim_first_unfree (hir : F16.IsIrreducible M) (F : F16.Refl) {D : Equiv.Perm B} {L : Finset B} {v : W}
    (hd : TWM.IsColDiagInv cs χ D) (hn : TWM.IsTwNF cs D Finset.univ L v) :
    TWC.cdim (TWF.Ufirst cs χ F v D L) = TWC.cdim (TWF.UNfree cs χ F v D L) +
      (TWM.orbCount D (TWC.jSet χ F \ L) : ℤ) :=
  DIMS_split ⟨∅, (isComplex_UNfree cs χ F v D L).1⟩ (SPLIT_irreducible cs χ hir F hd hn)

end Levels

section Dimension

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

theorem rep_inj (z : W) : Function.Injective (rep cs z) := by
  intro x y h
  have he := congrArg (rep cs z⁻¹) h
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] using he

theorem common_frame (F : F16.Refl) (v : W) {s : Finset (F16.AtomOf (F16.CPFVtx B))}
    (hs : s ∈ TWM.Ktw cs χ F v 1) :
    ∃ z : W, ∀ A ∈ s, ∀ x ∈ A.val, TWF.AtFrame cs χ z x := by
  obtain ⟨f,hf,p,hp⟩ := (F16.CpfApi.mem_cpf_iff cs χ _).mp (F16.OrbitApi.mem_orbitC_iff.mp hs).2
  refine ⟨p * χ.prod false, ?_⟩
  intro A hA x hx
  obtain ⟨a,ha,rfl⟩ := (hp x).1 (Finset.mem_biUnion.mpr ⟨A,hA,hx⟩)
  change rep cs p (F16.xv χ a) = rep cs (p * χ.prod false) (TWU.lamV χ a)
  rw [lam_eq_cw_xv, map_mul, Module.End.mul_apply, colour_twice]

theorem ident_diag : TWM.IsColDiagInv cs χ 1 := ⟨fun _ _ => rfl, fun _ => rfl, one_mul _⟩

theorem all_para (z : W) : z ∈ F16.parabolic cs (↑(Finset.univ : Finset B)) := by
  induction z using cs.simple_induction with
  | one => exact Subgroup.one_mem _
  | simple j => exact Subgroup.subset_closure ⟨j, Finset.mem_univ _, rfl⟩
  | mul a b ha hb => exact Subgroup.mul_mem _ ha hb

theorem diag_one (a : B →₀ ℝ) : Finsupp.mapDomain (1 : Equiv.Perm B) a = a := by
  ext i
  simp [Finsupp.mapDomain_equiv_apply]

theorem b_step (hir : F16.IsIrreducible M) (F : F16.Refl) (v z : W)
    (x : F16.CPFVtx B) (hf : TWF.AtFrame cs χ z x) (ha : x.root ∈ F16.aPos cs)
    (hn : ¬∃ j, χ.colour j = TWM.jcol F ∧ x.root = -F16.simpleRoot j) :
    (TWM.twT cs χ F v 1 x).root = rep cs (χ.prod (!(TWM.jcol F))) x.root ∧
    (TWM.twT cs χ F v 1 x).pt = -rep cs v x.pt := by
  have hy : ∃ u, rep cs u (F16.xv χ x.root) = rep cs v x.pt := by
    refine ⟨v*z*χ.prod false, ?_⟩
    rw [hf, lam_eq_cw_xv]
    simp [Module.End.mul_apply]
  cases F with
  | S =>
    simpa only [TWM.twT, Function.comp_apply, F18.dact, F16.act, diag_one, F16.Fx, TWM.jcol, Bool.not_true, Bool.not_false] using
      S_nonneg_action cs χ x.root (rep cs v x.pt) hn hy
  | SR =>
    simpa only [TWM.twT, Function.comp_apply, F18.dact, F16.act, diag_one, F16.Fx, TWM.jcol, Bool.not_true, Bool.not_false] using
      SR_action_of_kappa cs χ (kappaSpec_irreducible cs χ hir) ha hy hn (rotation_regular cs χ ha hn)

theorem frame_eq (z v : W) {a b : B →₀ ℝ} (h : rep cs v (rep cs z a) = rep cs z b) :
    rep cs (z⁻¹*v*z) a = b := by
  apply rep_inj cs z
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, ← mul_assoc,
    mul_inv_cancel, one_mul] using h

theorem step_mem (F : F16.Refl) (v : W) {s : Finset (F16.AtomOf (F16.CPFVtx B))}
    (hs : s ∈ TWM.Ktw cs χ F v 1) {A} (hA : A ∈ s) {x : F16.CPFVtx B} (hx : x ∈ A.val) :
    TWM.twT cs χ F v 1 x ∈ A.val :=
  (F16.OrbitApi.mem_atoms_iff.mp (atom_in_face cs χ hs hA)).2.2.1 ▸ Finset.mem_image_of_mem _ hx

theorem pair_minimal {Y : Finset (Finset (F16.CPFVtx B))} (hY : F1.IsComplex Y)
    (T : F16.CPFVtx B → F16.CPFVtx B) {A : Finset (F16.CPFVtx B)} (hA : A ∈ F16.atoms Y T)
    {x} (hx : x ∈ A) (ht : T (T x) = x) : A = {x,T x} := by
  classical
  obtain ⟨hf,_,hi,hm⟩ := F16.OrbitApi.mem_atoms_iff.mp hA
  have htx := hi ▸ Finset.mem_image_of_mem T hx
  have hsub : {x,T x} ⊆ A := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr htx)
  exact (hm _ (hY.2 _ hf _ hsub) hsub (by simp) (by simp [ht, Finset.pair_comm])).symm

theorem FRAMES (hir : F16.IsIrreducible M) (F : F16.Refl) (v z : W)
    {s : Finset (F16.AtomOf (F16.CPFVtx B))} (hs : s ∈ TWM.Ktw cs χ F v 1)
    (hf : ∀ A ∈ s, ∀ x ∈ A.val, TWF.AtFrame cs χ z x)
    {A} (hA : A ∈ s) {x} (hx : x ∈ A.val) :
    (∃ j, χ.colour j = TWM.jcol F ∧ x.root = -F16.simpleRoot j ∧ A.val = {x} ∧
        rep cs (z⁻¹*v*z) (TWM.fundW M j) = TWM.fundW M j) ∨
    (let T := TWM.twT cs χ F v 1
     A.val = {x,T x} ∧ (T x).root = rep cs (χ.prod (!(TWM.jcol F))) x.root ∧
       rep cs (z⁻¹*v*z) (TWU.lamV χ x.root) = -TWU.lamV χ (T x).root ∧
       rep cs (z⁻¹*v*z) (TWU.lamV χ (T x).root) = -TWU.lamV χ x.root) := by
  classical
  let T := TWM.twT cs χ F v 1
  have hat := atom_in_face cs χ hs hA
  have hframe := hf A hA
  have stab {y} (hy : y ∈ A.val) : T y ∈ A.val := step_mem cs χ F v hs hA hy
  have ap {y} (hy : y ∈ A.val) : y.root ∈ F16.aPos cs := by
    obtain ⟨f,hh,p,hm⟩ := (F16.CpfApi.mem_cpf_iff cs χ _).mp (F16.OrbitApi.mem_atoms_iff.mp hat).1
    obtain ⟨a,ha,rfl⟩ := (hm y).1 hy
    exact ((F16.CpfApi.mem_gammaC_iff χ f).mp hh).1 ha
  have ns {y} (hy : y ∈ A.val) (j) (hc : χ.colour j = TWM.jcol F) (hr : y.root = -F16.simpleRoot j) :
      (T y).root = y.root ∧ (T y).pt = rep cs v y.pt := by
    have hn := negAction cs χ (D := 1) (L := Finset.univ) (F := F) (v := v) (ident_diag cs χ)
      (fun _ => kappaSpec_irreducible cs χ hir) j hc z (all_para cs z) y (hframe _ hy) hr
    simpa only [T, hr, Equiv.Perm.one_apply, diag_one] using hn
  by_cases hn : ∃ j, χ.colour j = TWM.jcol F ∧ x.root = -F16.simpleRoot j
  · obtain ⟨j,hc,hr⟩ := hn
    obtain ⟨hr',hp⟩ := ns hx j hc hr
    have he : T x = x := vertex_eq_of_root cs χ (hframe _ (stab hx)) (hframe _ hx) hr'
    have hpair := pair_minimal (F16.CpfApi.cpf_isComplex cs χ) T hat hx (by rw [he,he])
    rw [he] at hp hpair
    refine Or.inl ⟨j,hc,hr,by simpa using hpair,?_⟩
    rw [hframe _ hx,hr] at hp
    have hw := frame_eq cs z v hp.symm
    rw [lam_neg_simple, map_smul] at hw
    cases hcol : χ.colour j <;> simpa [TWU.epsCol,hcol] using hw
  · obtain ⟨hr,hp⟩ := b_step cs χ hir F v z x (hframe _ hx) (ap hx) hn
    change (T x).root = _ at hr
    change (T x).pt = _ at hp
    have hn' : ¬∃ j, χ.colour j = TWM.jcol F ∧ (T x).root = -F16.simpleRoot j := by
      rintro ⟨j,hj,he⟩
      have he' : T (T x) = T x := vertex_eq_of_root cs χ (hframe _ (stab (stab hx)))
        (hframe _ (stab hx)) (ns (stab hx) j hj he).1
      have himg := (F16.OrbitApi.mem_atoms_iff.mp hat).2.2.1
      have hmin := pair_minimal (F16.CpfApi.cpf_isComplex cs χ) T hat (stab hx) (by rw [he',he'])
      simp only [he',Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at hmin
      have ex : x = T x := Finset.mem_singleton.mp (hmin ▸ hx)
      exact hn ⟨j,hj,ex ▸ he⟩
    obtain ⟨hr',hp'⟩ := b_step cs χ hir F v z (T x) (hframe _ (stab hx)) (ap (stab hx)) hn'
    change (T (T x)).root = _ at hr'
    change (T (T x)).pt = _ at hp'
    rw [hr,colour_twice] at hr'
    have he := vertex_eq_of_root cs χ (hframe _ (stab (stab hx))) (hframe _ hx) hr'
    change T (T x) = x at he
    rw [he] at hp'
    rw [hframe _ (stab hx),hframe _ hx] at hp hp'
    exact Or.inr ⟨pair_minimal (F16.CpfApi.cpf_isComplex cs χ) T hat hx he,hr,
      frame_eq cs z v (by rw [map_neg, hp, neg_neg]), frame_eq cs z v (by rw [map_neg, hp', neg_neg])⟩

end Dimension

section Counting

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

theorem paired_li {I K : Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    {f : I → V} (hf : LinearIndependent ℝ f) (p q : K → I)
    (hp : Function.Injective p) (hq : ∀ i j, i ≠ j → q i ≠ p j) :
    LinearIndependent ℝ (fun j => f (p j) + f (q j)) := by
  classical
  let v (j : K) := Finsupp.single (p j) (1 : ℝ) + Finsupp.single (q j) 1
  have hv : LinearIndependent ℝ v := by
    apply linearIndependent_iff'.2
    intro t g h j hj
    have he := congrArg (fun a : I →₀ ℝ => a (p j)) h
    change (∑ i ∈ t, g i • v i) (p j) = 0 at he
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j] at he
    · by_cases hqp : q j = p j <;> simpa [v,Finsupp.single_apply,hqp] using he
    · intro k hk hkj
      simp [v,Finsupp.single_apply,hp.ne hkj,hq k j hkj]
    · exact fun hn => (hn hj).elim
  let L := Finsupp.linearCombination ℝ f
  have h := hv.map' L (linearIndependent_iff_ker.mp hf)
  simpa [L,v,Function.comp_def] using h

include cs in
theorem weight_coord (j : B) (v : B →₀ ℝ) :
    2 * G (M := M) (TWM.fundW M j) v = v j := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,mul_add,Finsupp.add_apply,hx,hy]
  | single i t =>
    rw [show Finsupp.single i t = t • F16.simpleRoot i by simp [F16.simpleRoot]]
    rw [map_smul,smul_eq_mul,mul_left_comm,gram_symm,weight_spec cs]
    simp [F16.simpleRoot,Finsupp.single_apply,mul_ite]

theorem neg_fixed_coord (w : W) {v : B →₀ ℝ} {j : B}
    (hv : rep cs w v = -v) (hj : rep cs w (TWM.fundW M j) = TWM.fundW M j) : v j = 0 := by
  have h := geometry_invariant cs w (TWM.fundW M j) v
  change G (M := M) (rep cs w _) (rep cs w v) = _ at h
  rw [hj,hv,map_neg] at h
  linarith [weight_coord cs j v]

theorem pair_vec_coord (b : Bool) (a : B →₀ ℝ) (j : B) :
    (TWU.lamV χ a + TWU.lamV χ (rep cs (χ.prod (!b)) a)) j =
      if χ.colour j = b then a j * TWU.epsCol χ j else 0 := by
  rw [lam_colour, Finsupp.add_apply,Finsupp.neg_apply,colour_action_coord,lam_pair]
  split <;> ring

theorem pair_eigen (w : W) {x y : B →₀ ℝ}
    (h₁ : rep cs w x = -y) (h₂ : rep cs w y = -x) :
    rep cs w (x+y) = -(x+y) := by rw [map_add,h₁,h₂]; abel

theorem support_span (A : Finset B) (x : B →₀ ℝ) (h : ∀ j ∉ A, x j = 0) :
    x ∈ Submodule.span ℝ (F16.simpleRoot '' (↑A : Set B)) := by
  classical
  have he : x = ∑ i ∈ A, x i • F16.simpleRoot i := by
    ext j
    by_cases hj : j ∈ A <;> simp [Finsupp.finsetSum_apply,F16.simpleRoot,Finsupp.single_apply,
      mul_ite,hj,h j]
  rw [he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

end Counting

section FaceBound

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

theorem lam_indep {f : Finset (B →₀ ℝ)} (hir : F16.IsIrreducible M) (hf : f ∈ F16.gammaC χ) :
    LinearIndependent ℝ (fun a : f => TWU.lamV χ a.val) := by
  classical
  have h := (F72.full_face_fix cs hir χ f hf).1
  simpa only [Function.comp_def, ← lam_eq_cw_xv] using
    h.map' (rep cs (χ.prod false)) (LinearMap.ker_eq_bot.mpr (rep_inj cs _))

theorem disjoint_mem (F : F16.Refl) (v : W) {s : Finset (F16.AtomOf (F16.CPFVtx B))}
    (hs : s ∈ TWM.Ktw cs χ F v 1) {a b : s} {x : F16.CPFVtx B}
    (ha : x ∈ a.val.val) (hb : x ∈ b.val.val) : a = b := by
  have h₁ := atom_in_face cs χ hs a.property
  have h₂ := atom_in_face cs χ hs b.property
  have he : a.val.val = b.val.val := by
    exact F16.OrbitApi.atom_eq_of_mem (F16.CpfApi.cpf_isComplex cs χ) h₁ h₂ ha hb
  apply Subtype.ext
  cases a with | mk a ha =>
    cases b with | mk b hb =>
      cases a; cases b; congr

theorem face_pair_li (F : F16.Refl) (v z : W) (hir : F16.IsIrreducible M)
    {s : Finset (F16.AtomOf (F16.CPFVtx B))} (hs : s ∈ TWM.Ktw cs χ F v 1)
    (hf : ∀ A ∈ s, ∀ x ∈ A.val, TWF.AtFrame cs χ z x)
    (x y : s → F16.CPFVtx B) (hx : ∀ A, x A ∈ A.val.val) (hy : ∀ A, y A ∈ A.val.val) :
    LinearIndependent ℝ (fun A => TWU.lamV χ (x A).root + TWU.lamV χ (y A).root) := by
  classical
  let t := s.biUnion F16.AtomOf.val
  have hfr {u} (hu : u ∈ t) : TWF.AtFrame cs χ z u := by
    obtain ⟨A,hA,hu⟩ := Finset.mem_biUnion.mp hu
    exact hf _ hA _ hu
  obtain ⟨f,hcluster,p,hm⟩ := (F16.CpfApi.mem_cpf_iff cs χ t).mp (F16.OrbitApi.mem_orbitC_iff.mp hs).2
  let lab (u : F16.CPFVtx B) (hu : u ∈ t) : f := ⟨u.root, by
    obtain ⟨a,ha,rfl⟩ := (hm u).1 hu
    exact ha⟩
  have mem {a : s} {u} (hu : u ∈ a.val.val) : u ∈ t := Finset.mem_biUnion.mpr ⟨_,a.property,hu⟩
  have unq {a b : s} {u v : F16.CPFVtx B} (hu : u ∈ a.val.val) (hv : v ∈ b.val.val)
      (he : u.root = v.root) : a = b := by
    obtain rfl := vertex_eq_of_root cs χ (hfr (mem hu)) (hfr (mem hv)) he
    exact disjoint_mem cs χ F _ hs hu hv
  exact paired_li (lam_indep cs χ hir hcluster) (fun a => lab _ (mem (hx a)))
    (fun a => lab _ (mem (hy a))) (fun a b he => unq (hx a) (hx b) (congrArg Subtype.val he))
    (fun a b hn he => hn (unq (hy a) (hx b) (congrArg Subtype.val he)))

open Classical in
/-- The pointwise frame constraints supplied by equality in the cardinality bound. -/
theorem bound_and_frame (F : F16.Refl) (v : W) (hir : F16.IsIrreducible M)
    {s : Finset (F16.AtomOf (F16.CPFVtx B))} (hs : s ∈ TWM.Ktw cs χ F v 1) :
    s.card ≤ (TWC.jSet χ F).card ∧ (s.card = (TWC.jSet χ F).card →
      ∃ (z : W) (H : Finset B), H ⊆ TWC.jSet χ F ∧
        (∀ j ∈ H, rep cs (z⁻¹*v*z) (TWM.fundW M j) = TWM.fundW M j) ∧
        ∀ j ∈ TWC.jSet χ F \ H, rep cs (z⁻¹*v*z) (F16.simpleRoot j) = -F16.simpleRoot j) := by
  classical
  obtain ⟨z,hf⟩ := common_frame cs χ F v hs
  let w := z⁻¹*v*z
  let T := TWM.twT cs χ F v 1
  let J := TWC.jSet χ F
  have hnemp (a : s) := (F16.OrbitApi.mem_atoms_iff.mp (atom_in_face cs χ hs a.property)).2.1
  let x (a : s) := (hnemp a).choose
  have hx (a : s) : x a ∈ a.val.val := (hnemp a).choose_spec
  let y (a : s) := T (x a)
  have hy (a : s) : y a ∈ a.val.val := step_mem cs χ F v hs a.property (hx a)
  let V (a : s) := TWU.lamV χ (x a).root + TWU.lamV χ (y a).root
  have hli : LinearIndependent ℝ V := face_pair_li cs χ F v z hir hs hf x y hx hy
  let N (a : s) := ∃ j ∈ J, (x a).root = -F16.simpleRoot j
  let n := Finset.univ.filter N
  let b := Finset.univ.filter (fun a : s => ¬N a)
  have nprop (a : n) : N a.val := (Finset.mem_filter.mp a.property).2
  let node (a : n) := (nprop a).choose
  have nj (a : n) : node a ∈ J := (nprop a).choose_spec.1
  have nr (a : n) : (x a.val).root = -F16.simpleRoot (node a) := (nprop a).choose_spec.2
  have node_inj : Function.Injective node := by
    intro a b he
    have eqx := vertex_eq_of_root cs χ (hf _ a.val.property _ (hx a.val))
      (hf _ b.val.property _ (hx b.val)) ((nr a).trans ((congrArg (fun j => -F16.simpleRoot j) he).trans (nr b).symm))
    exact Subtype.ext (disjoint_mem cs χ F v hs (eqx ▸ hx a.val) (hx b.val))
  let H := Finset.univ.image node
  have hH : H ⊆ J := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    exact nj a
  have hcard : H.card = n.card := by
    simp [H,Finset.card_image_of_injective _ node_inj]
  have hfix : ∀ j ∈ H, rep cs w (TWM.fundW M j) = TWM.fundW M j := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    have hr := nr a
    have hc : χ.colour (node a) = TWM.jcol F := (Finset.mem_filter.mp (nj a)).2
    have hn := negAction cs χ (D := 1) (L := Finset.univ) (F := F) (v := v) (ident_diag cs χ)
      (fun _ => kappaSpec_irreducible cs χ hir) (node a) hc z (all_para cs z) (x a.val)
      (hf _ a.val.property _ (hx _)) hr
    have hroot : (y a.val).root = (x a.val).root := hn.1.trans hr.symm
    have heq := vertex_eq_of_root cs χ (hf _ a.val.property _ (hy _)) (hf _ a.val.property _ (hx _)) hroot
    have hp : (y a.val).pt = rep cs v (x a.val).pt := by simpa only [diag_one] using hn.2
    rw [heq,hf _ a.val.property _ (hx _),hr] at hp
    have hw := frame_eq cs z v hp.symm
    rw [lam_neg_simple,map_smul] at hw
    cases hcol : χ.colour (node a) <;> simpa [TWU.epsCol,hcol,w] using hw
  let L := J \ H
  let E := Submodule.span ℝ (F16.simpleRoot '' (↑L : Set B))
  have hb (a : b) : V a.val ∈ E ∧ rep cs w (V a.val) = -V a.val := by
    have hna : ¬N a.val := (Finset.mem_filter.mp a.property).2
    rcases FRAMES cs χ hir F v z hs hf a.val.property (hx a.val) with h | h
    · obtain ⟨j,hj,hr,_⟩ := h
      exact (hna ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hr⟩).elim
    · obtain ⟨_,hr,h₁,h₂⟩ := h
      have hw : rep cs w (V a.val) = -V a.val := pair_eigen cs w h₁ h₂
      refine ⟨support_span L (V a.val) ?_,hw⟩
      intro j hj
      by_cases hh : j ∈ H
      · exact neg_fixed_coord cs w hw (hfix _ hh)
      · have hnj : χ.colour j ≠ TWM.jcol F := fun e => hj (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,hh⟩)
        change (TWU.lamV χ (x a.val).root + TWU.lamV χ (T (x a.val)).root) j = _
        rw [hr,pair_vec_coord,if_neg hnj]
  let R := Submodule.span ℝ (Set.range fun a : b => V a.val)
  have hincl : R ≤ E := Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact (hb a).1)
  have hrank : b.card ≤ Module.finrank ℝ R := by
    have hi := hli.comp (fun a : b => a.val) Subtype.val_injective
    let f (a : b) : R := ⟨V a.val,Submodule.subset_span ⟨a,rfl⟩⟩
    have hi' : LinearIndependent ℝ f := by
      apply LinearIndependent.of_comp R.subtype
      exact hi
    simpa using hi'.fintype_card_le_finrank
  have hedim : Module.finrank ℝ E ≤ L.card := by
    have h : E = Submodule.span ℝ (↑(L.image F16.simpleRoot) : Set (B →₀ ℝ)) := by simp [E]
    rw [h]
    exact (finrank_span_finset_le_card ..).trans Finset.card_image_le
  have hbr : b.card ≤ L.card := hrank.trans ((Submodule.finrank_mono hincl).trans hedim)
  have hsum : n.card + b.card = s.card := by
    simpa [n,b] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset s)) N
  have hjcard : L.card = J.card - H.card := Finset.card_sdiff_of_subset hH
  have hle := Finset.card_le_card hH
  change s.card ≤ J.card ∧ _
  refine ⟨by omega, ?_⟩
  intro eqc
  change s.card = J.card at eqc
  have heq : R = E := Submodule.eq_of_le_of_finrank_le hincl (by omega)
  refine ⟨z,H,hH,hfix,?_⟩
  intro j hj
  have hmem : F16.simpleRoot j ∈ R := heq ▸ (Submodule.subset_span ⟨j,hj,rfl⟩ : F16.simpleRoot j ∈ E)
  have hker : R ≤ LinearMap.ker (rep cs w + LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    simp [LinearMap.mem_ker,(hb a).2]
  have hj' := hker hmem
  change rep cs w (F16.simpleRoot j) + F16.simpleRoot j = 0 at hj'
  exact eq_neg_of_add_eq_zero_left hj'

theorem cardinal_bound (Q : F18.CoxFactor) (F : F16.Refl) (v : Q.G)
    {s : Finset (F16.AtomOf (F16.CPFVtx Q.B))} (hs : s ∈ F18.piece Q (some F) v 1) :
    s.card ≤ (TWC.jSet Q.chi F).card := (bound_and_frame Q.cs Q.chi F v Q.irr hs).1

end FaceBound

section Equality

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

theorem comm_closure {S : Set W} {w : W} (h : ∀ x ∈ S, Commute w x) {y} (hy : y ∈ Subgroup.closure S) :
    Commute w y := by
  induction hy using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact Commute.one_right _
  | mul a b _ _ ha hb => exact ha.mul_right hb
  | inv a _ ha => exact ha.inv_right

theorem closure_square {S : Set W} (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (hs : ∀ x ∈ S, x*x=1) {w} (hw : w ∈ Subgroup.closure S) : w*w=1 := by
  have comm {a b : W} (ha : a ∈ Subgroup.closure S) (hb : b ∈ Subgroup.closure S) : Commute a b :=
    comm_closure (fun i hi => (comm_closure (hc i hi) ha).symm) hb
  induction hw using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp
  | mul a b ha hb ea eb =>
    calc
      a*b*(a*b) = a*(b*a)*b := by group
      _ = 1 := by rw [(comm ha hb).symm.eq]; simpa only [← mul_assoc,ea,one_mul] using eb
  | inv a _ ea => simpa only [mul_inv_rev,inv_one] using congrArg Inv.inv ea

theorem rep_faithful : Function.Injective (rep cs) := by
  have hone : ∀ w, rep cs w = 1 → w = 1 := by
    intro w he
    by_contra hw
    obtain ⟨i,hi⟩ := right_descent cs hw
    have ec : w * cs.simple i * cs.simple i = w := by simp [mul_assoc]
    have hp := geometric_ascent cs (w * cs.simple i) i (by rw [ec]; omega)
    change F16.IsNonneg (rep cs (w * cs.simple i) (F16.simpleRoot i)) at hp
    have si : rep cs (cs.simple i) (F16.simpleRoot i) = -F16.simpleRoot i := by rw [simple_action,gram_diag]; module
    rw [map_mul,Module.End.mul_apply,si,he] at hp
    have := hp i
    norm_num [F16.simpleRoot] at this
  intro v w he
  apply inv_mul_eq_one.mp
  apply hone
  rw [map_mul, ← he, ← map_mul, inv_mul_cancel, map_one]

theorem commute_simple_neg {w : W} {i : B} (h : rep cs w (F16.simpleRoot i) = -F16.simpleRoot i) :
    Commute w (cs.simple i) := by
  apply rep_faithful cs
  apply LinearMap.ext
  intro x
  have e := geometry_invariant cs w (F16.simpleRoot i) x
  change G (M := M) (rep cs w _) (rep cs w x) = _ at e
  rw [h,map_neg,LinearMap.neg_apply] at e
  simp only [map_mul,Module.End.mul_apply,simple_action,map_sub,map_smul,h]
  rw [← e]
  module

theorem DIMEQ_reduction (b : Bool) (H L : Finset B) (hdis : Disjoint H L)
    (hcol : ∀ i ∈ L, χ.colour i = b) (w : W)
    (hwH : ∀ i ∈ H, rep cs w (TWM.fundW M i) = TWM.fundW M i)
    (hwL : ∀ i ∈ L, rep cs w (F16.simpleRoot i) = -F16.simpleRoot i)
    (hperp : ∀ t : W, (∀ i ∈ H, rep cs t (TWM.fundW M i) = TWM.fundW M i) →
      (∀ i ∈ L, rep cs t (F16.simpleRoot i) = F16.simpleRoot i) → t*t=1) : w*w=1 := by
  classical
  let hc : (L : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun i hi j hj _ => χ.comm i j ((hcol _ hi).trans (hcol _ hj).symm)
  let d := L.noncommProd cs.simple hc
  have hd : d ∈ F16.parabolic cs ↑L := prod_mem cs L hc
  have hd2 : d*d=1 := by
    apply closure_square (S := cs.simple '' (L : Set B)) _ _ hd
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      exact χ.comm i j ((hcol _ hi).trans (hcol _ hj).symm)
    · rintro _ ⟨i,_,rfl⟩
      exact cs.simple_mul_simple_self i
  have cwd : Commute w d := comm_closure (S := cs.simple '' (L : Set B))
    (by rintro _ ⟨i,hi,rfl⟩; exact commute_simple_neg cs (hwL i hi)) hd
  have negL (i : B) (hi : i ∈ L) : rep cs d (F16.simpleRoot i) = -F16.simpleRoot i := by
    let hr := hc.mono (Finset.erase_subset i L)
    let p := (L.erase i).noncommProd cs.simple hr
    have hpi : rep cs p (TWM.fundW M i) = TWM.fundW M i :=
      weight_fixed_outside cs i (Finset.notMem_erase i L) (prod_mem cs (L.erase i) hr)
    have hcp : Commute (cs.simple i) p := comm_closure (S := cs.simple '' (↑(L.erase i) : Set B))
      (by rintro _ ⟨j,hj,rfl⟩; exact χ.comm i j ((hcol _ hi).trans
        (hcol _ (Finset.mem_of_mem_erase hj)).symm)) (prod_mem cs (L.erase i) hr)
    have he : d = cs.simple i * p := (L.noncommProd_erase_mul hi cs.simple hc hr).symm.trans hcp.symm.eq
    have ha : rep cs d (TWM.fundW M i) = TWM.fundW M i - F16.simpleRoot i := by
      rw [he,map_mul,Module.End.mul_apply,hpi,simple_action,weight_spec cs]; simp
    have sq : rep cs d (rep cs d (TWM.fundW M i)) = TWM.fundW M i := by
      rw [← Module.End.mul_apply,← map_mul,hd2,map_one]; rfl
    rw [ha,map_sub,ha] at sq
    linear_combination (norm := abel) -sq
  have ht := hperp (d*w) (fun i hi => by
    rw [map_mul,Module.End.mul_apply,hwH _ hi]
    exact weight_fixed_outside cs i (Finset.disjoint_left.mp hdis hi) hd)
    (fun i hi => by rw [map_mul,Module.End.mul_apply,hwL _ hi,map_neg,negL _ hi,neg_neg])
  calc
    w*w = d*(d*(w*w)) := by rw [← mul_assoc,hd2,one_mul]
    _ = d*(d*w)*w := by group
    _ = d*(w*d)*w := by rw [cwd.symm.eq]
    _ = d*w*(d*w) := by group
    _ = 1 := ht

end Equality

section ColourProducts

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

def sameColour (χ : F16.Bicolouring cs) (S : Finset B) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, χ.colour i = χ.colour j

noncomputable def partialProd (S : Finset B) (h : sameColour cs χ S) : W :=
  S.noncommProd cs.simple (fun i hi j hj _ => χ.comm i j (h i hi j hj))

theorem partial_mem (S : Finset B) (h : sameColour cs χ S) :
    partialProd cs χ S h ∈ F16.parabolic cs ↑S := prod_mem cs S _

theorem partial_sq (S : Finset B) (h : sameColour cs χ S) :
    partialProd cs χ S h * partialProd cs χ S h = 1 := by
  apply closure_square (S := cs.simple '' (S : Set B)) _ _ (partial_mem cs χ S h)
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact χ.comm i j (h i hi j hj)
  · rintro _ ⟨i,_,rfl⟩
    exact cs.simple_mul_simple_self i

open Classical in
theorem partial_wt (S : Finset B) (h : sameColour cs χ S) (i : B) :
    rep cs (partialProd cs χ S h) (TWM.fundW M i) =
      if i ∈ S then TWM.fundW M i - F16.simpleRoot i else TWM.fundW M i := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    let hc : (S : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      fun j hj k hk _ => χ.comm j k (h j hj k hk)
    let hr := hc.mono (Finset.erase_subset i S)
    let p := (S.erase i).noncommProd cs.simple hr
    have hcp : Commute (cs.simple i) p := comm_closure (S := cs.simple '' (↑(S.erase i) : Set B))
      (by rintro _ ⟨j,hj,rfl⟩; exact χ.comm i j (h i hi j (Finset.mem_of_mem_erase hj)))
      (prod_mem cs (S.erase i) hr)
    have he : partialProd cs χ S h = cs.simple i * p := (S.noncommProd_erase_mul hi cs.simple hc hr).symm.trans hcp.symm.eq
    rw [he,map_mul,Module.End.mul_apply,weight_fixed_outside cs i (Finset.notMem_erase i S)
      (prod_mem cs (S.erase i) hr),simple_action,weight_spec cs]
    simp
  · rw [if_neg hi]
    exact weight_fixed_outside cs i hi (partial_mem cs χ S h)

theorem partial_neg (S : Finset B) (h : sameColour cs χ S) {i} (hi : i ∈ S) :
    rep cs (partialProd cs χ S h) (F16.simpleRoot i) = -F16.simpleRoot i := by
  let d := partialProd cs χ S h
  have hwt : rep cs d (TWM.fundW M i) = TWM.fundW M i - F16.simpleRoot i := by
    simp [d,partial_wt,hi]
  have sq : rep cs d (rep cs d (TWM.fundW M i)) = TWM.fundW M i := by
    rw [← Module.End.mul_apply, ← map_mul, partial_sq, map_one]; rfl
  rw [hwt,map_sub,hwt] at sq
  linear_combination (norm := abel) -sq

open Classical in
theorem partial_coord (S : Finset B) (h : sameColour cs χ S) (x : B →₀ ℝ) (j : B) :
    (rep cs (partialProd cs χ S h) x) j =
      x j - (if j ∈ S then 2 * G (M := M) (F16.simpleRoot j) x else 0) := by
  classical
  let d := partialProd cs χ S h
  have sq : rep cs d (rep cs d x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, partial_sq, map_one]; rfl
  have he := geometry_invariant cs d (TWM.fundW M j) (rep cs d x)
  change G (M := M) (rep cs d _) (rep cs d (rep cs d x)) = _ at he
  rw [sq,partial_wt] at he
  change (rep cs d x) j = _
  rw [← weight_coord cs j (rep cs d x), ← he]
  split_ifs <;> simp [map_sub,LinearMap.sub_apply,mul_sub,weight_coord cs]

theorem ortho_colour {i j : B} (hc : χ.colour i = χ.colour j) (hne : i ≠ j) :
    G (M := M) (F16.simpleRoot i) (F16.simpleRoot j) = 0 := by
  have he := congrArg (fun v : B →₀ ℝ => v i) (own_simple_neg cs χ (χ.colour j) j rfl)
  change (rep cs (χ.prod (χ.colour j)) (F16.simpleRoot j)) i = _ at he
  rw [colour_action_coord,if_pos hc] at he
  simp [F16.simpleRoot,Finsupp.single_apply,hne,Ne.symm hne] at he
  simpa [G,F16.simpleRoot] using he

def InRoot (r : B →₀ ℝ) : Prop := ∃ (g : W) (i : B), rep cs g (F16.simpleRoot i) = r

theorem root_sign {r : B →₀ ℝ} (hr : InRoot cs r) : F16.IsNonneg r ∨ F16.IsNonneg (-r) := by
  obtain ⟨g,i,rfl⟩ := hr
  exact geometric_root_sign cs g i

theorem root_norm {r : B →₀ ℝ} (hr : InRoot cs r) : G (M := M) r r = 1 := by
  obtain ⟨g,i,rfl⟩ := hr
  exact (geometry_invariant cs g _ _).trans (gram_diag i)

theorem root_act {r : B →₀ ℝ} (hr : InRoot cs r) (w : W) : InRoot cs (rep cs w r) := by
  obtain ⟨g,i,rfl⟩ := hr
  exact ⟨w*g,i,by rw [map_mul,Module.End.mul_apply]⟩

theorem root_line_of_support (S : Finset B) (hc : sameColour cs χ S)
    (r : B →₀ ℝ) (hr : InRoot cs r) (hs : ∀ j ∉ S, r j = 0) :
    ∃ i ∈ S, r = F16.simpleRoot i ∨ r = -F16.simpleRoot i := by
  classical
  have hn := root_norm cs hr
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! hh
    have hz : r = 0 := by ext j; simpa using hh j
    simp [hz] at hn
  have his : i ∈ S := by by_contra h; exact hi (hs i h)
  have expand : r = ∑ j ∈ S, r j • F16.simpleRoot j := by
    ext j
    by_cases h : j ∈ S <;> simp [Finsupp.finsetSum_apply,F16.simpleRoot,Finsupp.single_apply,
      mul_ite,h,hs j]
  have pair : G (M := M) (F16.simpleRoot i) r = r i := by
    conv_lhs => rw [expand]
    rw [map_sum,Finset.sum_eq_single i]
    · simp [gram_diag]
    · intro j hj hji
      simp [ortho_colour cs χ (hc _ his _ hj) hji.symm]
    · exact fun h => (h his).elim
  have hact : rep cs (cs.simple i) r = r - (2 * r i) • F16.simpleRoot i := by rw [simple_action,pair]
  have hzj (j : B) (hj : j ≠ i) : r j = 0 := by
    have ha := root_sign cs (root_act cs hr (cs.simple i))
    have hb := root_sign cs hr
    rw [hact] at ha
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
      have h₁ := ha i <;> have h₂ := ha j <;> have h₃ := hb i <;> have h₄ := hb j <;>
      simp [F16.simpleRoot,Finsupp.single_apply,hj,Ne.symm hj] at h₁ h₂ h₃ h₄ <;>
      rcases lt_or_gt_of_ne hi with hh|hh <;> linarith
  have hline : r = r i • F16.simpleRoot i := by
    ext j
    by_cases hji : j = i
    · subst j; simp [F16.simpleRoot]
    · simp [F16.simpleRoot,Finsupp.single_apply,hji,Ne.symm hji,hzj j hji]
  have hsq : r i * r i = 1 := by
    calc
      _ = G (M := M) (r i • F16.simpleRoot i) (r i • F16.simpleRoot i) := by simp [gram_diag]
      _ = G (M := M) r r := by rw [← hline]
      _ = 1 := hn
  refine ⟨i,his,?_⟩
  rcases (show r i = 1 ∨ r i = -1 by exact (sq_eq_one_iff).1 (by nlinarith)) with h|h
  · left; simpa only [h,one_smul] using hline
  · right; simpa only [h,neg_one_smul] using hline

end ColourProducts

section EqualityBridge

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

/-- The perpendicular-root assertion inside the parabolic on the complement of H. -/
def perpPair (H L : Finset B) : Prop :=
  ∀ r ∈ F16.roots cs, ∀ s ∈ F16.roots cs,
    (∀ j ∈ H, r j = 0) → (∀ j ∈ H, s j = 0) →
    (∀ j ∈ L, G (M := M) (F16.simpleRoot j) r = 0) →
    (∀ j ∈ L, G (M := M) (F16.simpleRoot j) s = 0) →
    r = s ∨ r = -s ∨ G (M := M) r s = 0

theorem refl_formula {r : B →₀ ℝ} {t : W} (ht : F16.IsRootReflection cs r t) (x : B →₀ ℝ) :
    rep cs t x = x - (2 * G (M := M) r x) • r := by
  obtain ⟨u,i,rfl,rfl⟩ := ht
  have he : rep cs u (rep cs u⁻¹ x) = x := by rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
  have e := geometry_invariant cs u (F16.simpleRoot i) (rep cs u⁻¹ x)
  change G (M := M) _ (rep cs u (rep cs u⁻¹ x)) = _ at e
  rw [he] at e
  simp only [map_mul,Module.End.mul_apply,simple_action,map_sub,map_smul,he,e]

theorem refl_comm {r s : B →₀ ℝ} {t u : W} (ht : F16.IsRootReflection cs r t)
    (hu : F16.IsRootReflection cs s u) (hrs : r = s ∨ r = -s ∨ G (M := M) r s = 0) :
    Commute t u := by
  apply rep_faithful cs
  apply LinearMap.ext
  intro x
  simp only [map_mul, Module.End.mul_apply, refl_formula cs ht, refl_formula cs hu]
  rcases hrs with rfl|rfl|h
  · rfl
  · simp only [map_neg,LinearMap.neg_apply,mul_neg,neg_smul,smul_neg,neg_neg]
  · have h' : G (M := M) s r = 0 := (gram_symm s r).trans h
    simp only [map_sub,map_smul,smul_eq_mul,h,h',mul_zero,sub_zero]
    abel

theorem orthogonal_fixer_sq (H L : Finset B) (hper : perpPair cs H L) (w : W)
    (hH : ∀ j ∈ H, rep cs w (TWM.fundW M j) = TWM.fundW M j)
    (hL : ∀ i ∈ L, rep cs w (F16.simpleRoot i) = F16.simpleRoot i) : w*w=1 := by
  let D := (TWM.fundW M '' (H : Set B)) ∪ (F16.simpleRoot '' (L : Set B))
  let U := Submodule.span ℝ D
  have fix : U ≤ LinearMap.ker (rep cs w - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro x (⟨j,hj,rfl⟩|⟨i,hi,rfl⟩)
    · simp [LinearMap.mem_ker,hH _ hj]
    · simp [LinearMap.mem_ker,hL _ hi]
  have hw := (F73.Bridge.fixer_subspace cs U w).mp (fun u hu => sub_eq_zero.mp (fix hu))
  apply closure_square _ _ hw
  · rintro t ⟨r,hr,htr,ho⟩ u ⟨s,hs,hus,hp⟩
    have zeros (a : B →₀ ℝ) (ha : ∀ y ∈ U, G (M := M) a y = 0) :
        (∀ j ∈ H, a j = 0) ∧ (∀ i ∈ L, G (M := M) (F16.simpleRoot i) a = 0) := by
      constructor
      · intro j hj
        rw [← weight_coord cs j,gram_symm, ha _ (Submodule.subset_span (Or.inl ⟨j,hj,rfl⟩)),mul_zero]
      · intro j hj
        rw [gram_symm, ha _ (Submodule.subset_span (Or.inr ⟨j,hj,rfl⟩))]
    exact refl_comm cs htr hus (hper r hr s hs (zeros _ ho).1 (zeros _ hp).1 (zeros _ ho).2 (zeros _ hp).2)
  · rintro t ⟨r,hr,⟨g,i,hi,rfl⟩,_⟩
    group
    simp [cs.simple_mul_simple_self]

open Classical in
theorem DIMEQ (F : F16.Refl) (v : W) (hir : F16.IsIrreducible M)
    {s : Finset (F16.AtomOf (F16.CPFVtx B))} (hs : s ∈ TWM.Ktw cs χ F v 1)
    (hp : ∀ H ⊆ TWC.jSet χ F, perpPair cs H (TWC.jSet χ F \ H)) :
    s.card = (TWC.jSet χ F).card → v*v=1 := by
  intro eqc
  obtain ⟨z,H,hH,hwH,hwL⟩ := (bound_and_frame cs χ F v hir hs).2 eqc
  have hw := DIMEQ_reduction cs χ (TWM.jcol F) H (TWC.jSet χ F \ H) Finset.disjoint_sdiff
    (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2)
    (z⁻¹*v*z) hwH hwL (orthogonal_fixer_sq cs _ _ (hp _ hH))
  calc
    v*v = z*((z⁻¹*v*z)*(z⁻¹*v*z))*z⁻¹ := by group
    _ = 1 := by rw [hw]; simp

end EqualityBridge

section Perpendicular

set_option maxHeartbeats 1200000

open Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

structure Colours (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) where
  A : Finset B
  K : Finset B
  ca : sameColour cs χ A
  ck : sameColour cs χ K
  disj : Disjoint A K

variable {cs χ} (D : Colours cs χ)

noncomputable abbrev pa := partialProd cs χ D.A D.ca
noncomputable abbrev qb := partialProd cs χ D.K D.ck
noncomputable abbrev cyclic := pa D * qb D

theorem rev_power (k : ℤ) : pa D * cyclic D ^ k = cyclic D ^ (-k) * pa D := by
  have ha := partial_sq cs χ D.A D.ca
  have hb := partial_sq cs χ D.K D.ck
  have hp : (pa D)⁻¹ = pa D := inv_eq_of_mul_eq_one_right ha
  have hq : (qb D)⁻¹ = qb D := inv_eq_of_mul_eq_one_right hb
  have hs : SemiconjBy (pa D) (cyclic D) (cyclic D)⁻¹ := by
    change pa D * (pa D * qb D) = (pa D * qb D)⁻¹ * pa D
    rw [← mul_assoc,ha,one_mul,mul_inv_rev,hp,hq,mul_assoc,ha,mul_one]
  simpa only [inv_zpow,zpow_neg] using (hs.zpow_right k).eq

theorem rev_action {r : B →₀ ℝ} (ha : rep cs (pa D) r = r) (k : ℤ) :
    rep cs (pa D) (rep cs (cyclic D ^ k) r) = rep cs (cyclic D ^ (-k)) r := by
  rw [← Module.End.mul_apply,← map_mul,rev_power,map_mul,Module.End.mul_apply,ha]

theorem rev_action_q {r : B →₀ ℝ} (ha : rep cs (pa D) r = r) (k : ℤ) :
    rep cs (qb D) (rep cs (cyclic D ^ k) r) = rep cs (cyclic D ^ (-(k+1))) r := by
  have he : qb D = pa D * cyclic D := by
    change _ = pa D * (pa D * qb D)
    rw [← mul_assoc,partial_sq,one_mul]
  rw [he,map_mul,Module.End.mul_apply,← Module.End.mul_apply (rep cs (cyclic D)),
    ← map_mul,← zpow_one_add]
  simpa only [add_comm (1 : ℤ)] using rev_action D ha (1+k)

theorem cyc_in : cyclic D ∈ F16.parabolic cs (↑(D.A ∪ D.K) : Set B) := by
  apply Subgroup.mul_mem
  · exact Subgroup.closure_mono (Set.image_mono (by simp)) (partial_mem cs χ D.A D.ca)
  · exact Subgroup.closure_mono (Set.image_mono (by simp)) (partial_mem cs χ D.K D.ck)

theorem cyc_no_fixed (x : B →₀ ℝ) (hfix : rep cs (cyclic D) x = x)
    (hx : ∀ j ∉ D.A ∪ D.K, x j = 0) : x = 0 := by
  classical
  have he : rep cs (pa D) x = rep cs (qb D) x := by
    conv_lhs => rw [← hfix]
    change rep cs (pa D) (rep cs (pa D * qb D) x) = _
    rw [map_mul,Module.End.mul_apply,← Module.End.mul_apply,← map_mul,partial_sq,map_one]
    rfl
  have zpair (i : B) (hi : i ∈ D.A ∪ D.K) : G (M := M) (F16.simpleRoot i) x = 0 := by
    have e := congrArg (fun v : B →₀ ℝ => v i) he
    change (rep cs (pa D) x) i = (rep cs (qb D) x) i at e
    rw [partial_coord,partial_coord] at e
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [if_pos hi,if_neg (Finset.disjoint_left.mp D.disj hi)] at e
      linarith
    · rw [if_pos hi,if_neg (Finset.disjoint_right.mp D.disj hi)] at e
      linarith
  have hmem := support_span (D.A ∪ D.K) x hx
  have hz : G (M := M) x x = 0 := by
    have sub : Submodule.span ℝ (F16.simpleRoot '' (↑(D.A ∪ D.K) : Set B)) ≤
        LinearMap.ker (G (M := M) x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact (gram_symm x _).trans (zpair _ hi)
    exact sub hmem
  by_contra hn
  exact (ne_of_gt (F17.Glue.geometricForm_pos cs x hn)) hz

theorem sign_step (S : Finset B) (hc : sameColour cs χ S) (r : B →₀ ℝ) (hr : InRoot cs r)
    (hpos : F16.IsNonneg r) (hn : ∀ i ∈ S, r ≠ F16.simpleRoot i ∧ r ≠ -F16.simpleRoot i) :
    F16.IsNonneg (rep cs (partialProd cs χ S hc) r) := by
  rcases root_sign cs (root_act cs hr _) with yes|no
  · exact yes
  exfalso
  have hs (j) (hj : j ∉ S) : r j = 0 := by
    have h := no j
    rw [Finsupp.neg_apply,parabolic_outside cs (partial_mem cs χ S hc) j hj] at h
    linarith [hpos j]
  obtain ⟨i,hi,hh⟩ := root_line_of_support cs χ S hc r hr hs
  exact hh.elim (hn i hi).1 (hn i hi).2

/-- A nonnegative root meets a simple line under the two partial colour products. Otherwise its entire cyclic orbit stays nonnegative, contradicting the fixed-vector calculation for the orbit sum. -/
theorem clock_hit_pos (r : B →₀ ℝ) (hr : InRoot cs r) (hpos : F16.IsNonneg r)
    (ha : rep cs (pa D) r = r) (hs : ∀ j ∉ D.A ∪ D.K, r j = 0) :
    ∃ (k : ℤ) (i : B), i ∈ D.A ∪ D.K ∧
      (rep cs (cyclic D ^ k) r = F16.simpleRoot i ∨ rep cs (cyclic D ^ k) r = -F16.simpleRoot i) := by
  classical
  by_contra hno
  have hn (k : ℤ) (i : B) (hi : i ∈ D.A ∪ D.K) :
      rep cs (cyclic D ^ k) r ≠ F16.simpleRoot i ∧ rep cs (cyclic D ^ k) r ≠ -F16.simpleRoot i :=
    ⟨fun e => hno ⟨k,i,hi,Or.inl e⟩,fun e => hno ⟨k,i,hi,Or.inr e⟩⟩
  let f := fun n : ℕ => rep cs (cyclic D ^ n) r
  have pos (n : ℕ) : F16.IsNonneg (f n) := by
    induction n with
    | zero => simpa [f] using hpos
    | succ n ih =>
      have hq := sign_step D.K D.ck (f n) (root_act cs hr _) ih
        (fun i hi => by simpa [f] using hn (n:ℤ) i (Finset.mem_union_right _ hi))
      have hy : rep cs (qb D) (f n) = rep cs (cyclic D ^ (-((n:ℤ)+1))) r := by
        simpa [f] using rev_action_q D ha (n:ℤ)
      have hp := sign_step D.A D.ca _ (root_act cs (root_act cs hr _) _) hq
        (fun i hi => by rw [hy]; exact hn _ _ (Finset.mem_union_left _ hi))
      simpa only [f,pow_succ',map_mul,Module.End.mul_apply] using hp
  let N := orderOf (cyclic D)
  let X := ∑ k ∈ Finset.range N, f k
  have fix : rep cs (cyclic D) X = X := by
    dsimp only [X]
    rw [map_sum]
    have step (k : ℕ) : rep cs (cyclic D) (f k) = f (k+1) := by
      simp [f,pow_succ',Module.End.mul_apply]
    simp only [step]
    have h := Finset.sum_range_succ' f N
    rw [Finset.sum_range_succ] at h
    have e : f N = f 0 := by
      change rep cs (cyclic D ^ orderOf (cyclic D)) r = rep cs (cyclic D ^ (0:ℕ)) r
      rw [pow_orderOf_eq_one,pow_zero]
    rw [e] at h
    exact add_right_cancel h.symm
  have hx : X = 0 := cyc_no_fixed D X fix (by
    intro j hj
    change (∑ k ∈ Finset.range N, f k) j = 0
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    exact (parabolic_outside cs (Subgroup.pow_mem _ (cyc_in D) k) j hj r).trans (hs _ hj))
  have hnz := root_norm cs hr
  obtain ⟨j,hj⟩ : ∃ j, 0 < r j := by
    by_contra! h
    have h0 : r = 0 := by ext j; exact le_antisymm (h j) (hpos j)
    simp [h0] at hnz
  have hlt : 0 < X j := by
    change 0 < (∑ k ∈ Finset.range N, f k) j
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_pos' (fun k _ => pos k j)
    exact ⟨0,Finset.mem_range.mpr (orderOf_pos _),by simpa [f] using hj⟩
  simpa [hx] using hlt

end Perpendicular

section ClockWeights

open Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (D : Colours cs χ)

theorem cyc_wt {i : B} (hi : i ∈ D.A) :
    rep cs (cyclic D) (TWM.fundW M i) = TWM.fundW M i - F16.simpleRoot i := by
  classical
  change rep cs (pa D * qb D) _ = _
  simp only [map_mul,Module.End.mul_apply,partial_wt,if_pos hi, if_neg (Finset.disjoint_left.mp D.disj hi)]

theorem invcyc_wt {i : B} (hi : i ∈ D.K) :
    rep cs (cyclic D)⁻¹ (TWM.fundW M i) = TWM.fundW M i - F16.simpleRoot i := by
  classical
  change rep cs (pa D * qb D)⁻¹ _ = _
  rw [mul_inv_rev,inv_eq_of_mul_eq_one_right (partial_sq cs χ D.K D.ck),
    inv_eq_of_mul_eq_one_right (partial_sq cs χ D.A D.ca)]
  simp only [map_mul,Module.End.mul_apply,partial_wt,if_pos hi,if_neg (Finset.disjoint_right.mp D.disj hi)]

theorem clock_wt_iff (n : ℤ) {i : B} (hi : i ∈ D.A ∪ D.K) :
    rep cs (cyclic D ^ n) (TWM.fundW M i) = TWM.fundW M i ↔
    rep cs (cyclic D ^ n) (F16.simpleRoot i) = F16.simpleRoot i := by
  let w := cyclic D ^ n
  let wt := TWM.fundW M i
  let al := F16.simpleRoot i
  let X := rep cs w wt - wt
  have hs {c : W} (hc : Commute c w) (he : rep cs c wt = wt-al)
      (hh : rep cs c X = X → rep cs (cyclic D) X = X) :
      rep cs w wt = wt ↔ rep cs w al = al := by
    have e := congrArg (fun u : W => rep cs u wt) hc.eq
    simp only [map_mul,Module.End.mul_apply,he,map_sub] at e
    constructor
    · intro hw
      rw [hw,he] at e
      exact (sub_right_inj.mp e).symm
    · intro hw
      have hX : rep cs c X = X := by dsimp only [X]; rw [map_sub,e,he,hw]; abel
      have hx := cyc_no_fixed D X (hh hX) (by
        intro j hj
        change (rep cs w wt) j - wt j = 0
        rw [parabolic_outside cs (Subgroup.zpow_mem _ (cyc_in D) n) j hj,sub_self])
      exact sub_eq_zero.mp hx
  rcases Finset.mem_union.mp hi with hi|hi
  · exact hs ((Commute.refl _).zpow_right n) (cyc_wt D hi) id
  · apply hs ((Commute.refl _).zpow_right n).inv_left (invcyc_wt D hi)
    intro hh
    conv_lhs => rw [← hh]
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl

theorem closed_weights (n : ℤ) {i j : B} (hi : i ∈ D.A ∪ D.K)
    (hwi : rep cs (cyclic D ^ n) (TWM.fundW M i) = TWM.fundW M i)
    (hwj : rep cs (cyclic D ^ n) (TWM.fundW M j) ≠ TWM.fundW M j) :
    G (M := M) (F16.simpleRoot j) (F16.simpleRoot i) = 0 := by
  classical
  let x := (2:ℝ) • TWM.fundW M i - F16.simpleRoot i
  have hfix : rep cs (cyclic D ^ n) x = x := by
    simp only [x,map_sub,map_smul,hwi,(clock_wt_iff D n hi).mp hwi]
  have ev (l : B) : G (M := M) (F16.simpleRoot l) x =
      (if l = i then 1 else 0) - G (M := M) (F16.simpleRoot l) (F16.simpleRoot i) := by
    dsimp only [x]; rw [map_sub,map_smul,smul_eq_mul,weight_spec cs]
  have domx : dom (M := M) x := by
    intro l
    rw [ev]
    by_cases h : l = i
    · subst l; simp [gram_diag]
    · simpa [h] using gram_offdiag (M := M) h
  have hji : j ≠ i := fun e => hwj (e ▸ hwi)
  apply le_antisymm (gram_offdiag (M := M) hji)
  by_contra! hh
  apply hwj
  apply (chamber_unique cs domx domx hfix).2 j
  rw [ev,if_neg hji]; linarith

theorem sign_of_clock_eq {w g : W} {r e : B →₀ ℝ} (hc : Commute g w)
    (he : rep cs g r = e ∨ rep cs g r = -e) :
    rep cs w r = r ↔ rep cs w e = e := by
  have h := congrArg (fun x : W => rep cs x r) hc.eq
  simp only [map_mul,Module.End.mul_apply] at h
  rw [← (rep_inj cs g).eq_iff,h]
  rcases he with he|he <;> simp [he]

/-- For two nonorthogonal roots on translates of simple lines, every power of the colour product fixing the first root also fixes the second. -/
theorem clock_transfer (n k l : ℤ) {r s : B →₀ ℝ} {i j : B}
    (hi : i ∈ D.A ∪ D.K) (hj : j ∈ D.A ∪ D.K)
    (hr : rep cs (cyclic D ^ k) r = F16.simpleRoot i ∨ rep cs (cyclic D ^ k) r = -F16.simpleRoot i)
    (hs : rep cs (cyclic D ^ l) s = F16.simpleRoot j ∨ rep cs (cyclic D ^ l) s = -F16.simpleRoot j)
    (hne : G (M := M) r s ≠ 0) :
    rep cs (cyclic D ^ n) r = r → rep cs (cyclic D ^ n) s = s := by
  classical
  intro hfix
  let w := cyclic D ^ n
  let P := D.A ∪ D.K
  let I := P.filter fun j => rep cs w (TWM.fundW M j) = TWM.fundW M j
  let U := Submodule.span ℝ (F16.simpleRoot '' (I : Set B))
  have hwc (a : ℤ) : Commute (cyclic D ^ a) w := ((Commute.refl _).zpow_left a).zpow_right n
  have hwi := (clock_wt_iff D n hi).mpr ((sign_of_clock_eq (cs := cs) (hwc k) hr).mp hfix)
  have hemi {j : B} (hj : j ∈ P) (hn : j ∉ I) {x : B →₀ ℝ} (hx : x ∈ U) :
      G (M := M) (F16.simpleRoot j) x = 0 := by
    have hker : U ≤ LinearMap.ker (G (M := M) (F16.simpleRoot j)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact closed_weights D n (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
        (fun he => hn (Finset.mem_filter.mpr ⟨hj,he⟩))
    exact hker hx
  let Good (u : W) := ∀ x ∈ U, rep cs u x ∈ U
  have stab {u : W} (hu : u ∈ F16.parabolic cs ↑P) : Good u ∧ Good u⁻¹ := by
    have mul {u v : W} (hu : Good u) (hv : Good v) : Good (u*v) := by
      intro x hx
      rw [map_mul,Module.End.mul_apply]
      exact hu _ (hv _ hx)
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨j,hj,rfl⟩ := hu
      have good : Good (cs.simple j) := by
        intro x hx
        rw [simple_action]
        by_cases hj' : j ∈ I
        · exact U.sub_mem hx (U.smul_mem _ (Submodule.subset_span ⟨j,hj',rfl⟩))
        · simpa [hemi hj hj' hx] using hx
      simpa using And.intro good good
    | one => constructor <;> intro x hx <;> simpa using hx
    | mul u v _ _ hu hv => exact ⟨mul hu.1 hv.1,by rw [mul_inv_rev]; exact mul hv.2 hu.2⟩
    | inv u _ hu => simpa using And.intro hu.2 hu.1
  have hiU : F16.simpleRoot i ∈ U := Submodule.subset_span ⟨i,Finset.mem_filter.mpr ⟨hi,hwi⟩,rfl⟩
  have hkr : rep cs (cyclic D ^ k) r ∈ U := hr.elim (fun e => e ▸ hiU) (fun e => e ▸ U.neg_mem hiU)
  have hru : r ∈ U := by
    have h := (stab ((F16.parabolic cs ↑P).zpow_mem (cyc_in D) k)).2 _ hkr
    rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at h
  have hlu := (stab ((F16.parabolic cs ↑P).zpow_mem (cyc_in D) l)).1 _ hru
  apply (sign_of_clock_eq (cs := cs) (hwc l) hs).mpr
  apply (clock_wt_iff D n hj).mp
  by_contra h
  have hj' : j ∉ I := fun hm => h (Finset.mem_filter.mp hm).2
  have hz := hemi hj hj' hlu
  have e := geometry_invariant cs (cyclic D ^ l) s r
  change G (M := M) (rep cs (cyclic D ^ l) s) _ = _ at e
  apply hne
  rw [gram_symm,← e]
  rcases hs with hh|hh <;> simp [hh,hz]

end ClockWeights

section Synchronous

open Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (D : Colours cs χ)

theorem root_ne_neg {r : B →₀ ℝ} (hr : InRoot cs r) : r ≠ -r := by
  intro h
  have hz : r = 0 := by
    ext j
    have e := congrArg (fun v : B →₀ ℝ => v j) h
    change r j = -(r j) at e
    change r j = 0
    linarith
  have hn := root_norm cs hr
  simp [hz] at hn

theorem root_neg {r : B →₀ ℝ} (hr : InRoot cs r) : InRoot cs (-r) := by
  obtain ⟨u,i,rfl⟩ := hr
  refine ⟨u*cs.simple i,i,?_⟩
  have e : rep cs (cs.simple i) (F16.simpleRoot i) = -F16.simpleRoot i := by rw [simple_action,gram_diag]; module
  rw [map_mul,Module.End.mul_apply,e,map_neg]

theorem clock_hit (r : B →₀ ℝ) (hr : InRoot cs r)
    (ha : rep cs (pa D) r = r) (hs : ∀ j ∉ D.A ∪ D.K, r j = 0) :
    ∃ (k : ℤ) (i : B), i ∈ D.A ∪ D.K ∧
      (rep cs (cyclic D ^ k) r = F16.simpleRoot i ∨ rep cs (cyclic D ^ k) r = -F16.simpleRoot i) := by
  rcases root_sign cs hr with hp|hp
  · exact clock_hit_pos D r hr hp ha hs
  · obtain ⟨k,i,hi,e⟩ := clock_hit_pos D (-r) (root_neg hr) hp (by rw [map_neg,ha]) (by
      intro j hj; simp only [Finsupp.neg_apply,hs j hj,neg_zero])
    refine ⟨k,i,hi,?_⟩
    rw [map_neg] at e
    rcases e with e|e
    · exact Or.inr (neg_eq_iff_eq_neg.mp e)
    · exact Or.inl (neg_injective e)

theorem zact_add (g : W) (a b : ℤ) (r : B →₀ ℝ) :
    rep cs (g^a) (rep cs (g^b) r) = rep cs (g^(a+b)) r := by rw [zpow_add,map_mul,Module.End.mul_apply]

theorem zanti_nat (g : W) {r : B →₀ ℝ} (a : ℤ) (h : rep cs (g^a) r = -r) :
    ∃ n : ℕ, rep cs (g^n) r = -r := by
  cases a with
  | ofNat n => exact ⟨n,by simpa using h⟩
  | negSucc n =>
    refine ⟨n+1,?_⟩
    have e := congrArg (rep cs (g ^ ((n+1:ℕ):ℤ))) h
    change rep cs (g ^ ((n+1:ℕ):ℤ)) (rep cs (g ^ (Int.negSucc n)) r) = rep cs _ (-r) at e
    rw [zact_add,show ((n+1:ℕ):ℤ) + Int.negSucc n = 0 by omega,zpow_zero,map_one,Module.End.one_apply,map_neg] at e
    simpa only [neg_neg,zpow_natCast] using congrArg Neg.neg e.symm

theorem has_anti (r : B →₀ ℝ) (ha : rep cs (pa D) r = r)
    (k : ℤ) (i : B) (hi : i ∈ D.A ∪ D.K)
    (he : rep cs (cyclic D ^ k) r = F16.simpleRoot i ∨ rep cs (cyclic D ^ k) r = -F16.simpleRoot i) :
    ∃ n : ℕ, rep cs (cyclic D ^ n) r = -r := by
  have out (v : W) (h : rep cs v (F16.simpleRoot i) = -F16.simpleRoot i) :
      rep cs v (rep cs (cyclic D ^ k) r) = -rep cs (cyclic D ^ k) r := by
    rcases he with e|e <;> simp [e,h]
  have shift (j : ℤ) (h : rep cs (cyclic D ^ j) r = -rep cs (cyclic D ^ k) r) :
      ∃ n : ℕ, rep cs (cyclic D ^ n) r = -r := by
    apply zanti_nat (cs := cs) (cyclic D) (-k+j)
    rw [← zact_add,h,map_neg,zact_add,neg_add_cancel,zpow_zero,map_one,Module.End.one_apply]
  rcases Finset.mem_union.mp hi with hi|hi
  · exact shift _ ((rev_action D ha k).symm.trans (out _ (partial_neg cs χ D.A D.ca hi)))
  · exact shift _ ((rev_action_q D ha k).symm.trans (out _ (partial_neg cs χ D.K D.ck hi)))

theorem pow_fix_vec {g : W} {x : B →₀ ℝ} (h : rep cs g x = x) (n : ℕ) :
    rep cs (g^n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ,map_mul,Module.End.mul_apply,h,ih]

/-- On two orbits with the same return times, negation, when present on each orbit, occurs halfway through their common period. -/
theorem synced_anti (g : W) (r s : B →₀ ℝ) (hr : r ≠ -r) (hs : s ≠ -s)
    (hfix : ∀ n : ℕ, rep cs (g^n) r = r ↔ rep cs (g^n) s = s)
    (ar : ∃ n : ℕ, rep cs (g^n) r = -r) (as' : ∃ n : ℕ, rep cs (g^n) s = -s) :
    ∃ n : ℕ, rep cs (g^n) r = -r ∧ rep cs (g^n) s = -s := by
  classical
  have ex : ∃ n : ℕ, 0 < n ∧ rep cs (g^n) r = r :=
    ⟨orderOf g,orderOf_pos _,by rw [pow_orderOf_eq_one,map_one]; rfl⟩
  let h := Nat.find ex
  obtain ⟨hpos,hfr⟩ := Nat.find_spec ex
  change 0 < h at hpos
  change rep cs (g^h) r = r at hfr
  have half (x : B →₀ ℝ) (hx : x ≠ -x)
      (fix : ∀ n : ℕ, rep cs (g^n) r = r ↔ rep cs (g^n) x = x)
      (anti : ∃ n : ℕ, rep cs (g^n) x = -x) : ∃ b, 2*b=h ∧ rep cs (g^b) x = -x := by
    obtain ⟨n,hn⟩ := anti
    have modact (k : ℕ) : rep cs (g^(k%h)) x = rep cs (g^k) x := by
      conv_rhs => rw [← Nat.mod_add_div k h]
      rw [pow_add,pow_mul,map_mul,Module.End.mul_apply,pow_fix_vec ((fix h).mp hfr)]
    let b := n%h
    have hab : rep cs (g^b) x = -x := (modact n).trans hn
    have hb : b < h := Nat.mod_lt _ hpos
    have hbpos : 0 < b := by
      by_contra! he
      have he' : b = 0 := by omega
      exact hx (by simpa [he'] using hab)
    have hfb : rep cs (g^(2*b)) x = x := by rw [two_mul,pow_add,map_mul,Module.End.mul_apply,hab,map_neg,hab,neg_neg]
    have h0 : (2*b)%h = 0 := by
      by_contra hn
      have hm := Nat.find_min' ex ⟨Nat.pos_of_ne_zero hn,(fix _).mpr ((modact _).trans hfb)⟩
      have hu := Nat.mod_lt (2*b) hpos
      change h ≤ _ at hm
      omega
    obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero h0
    have hdone : d = 1 := by
      by_contra he
      by_cases e : d = 0
      · simp [e] at hd; omega
      · have hd' : 2 ≤ d := by omega
        have := Nat.mul_le_mul_left h hd'
        omega
    exact ⟨b,by simpa [hdone] using hd,hab⟩
  obtain ⟨b,hb,eb⟩ := half r hr (fun _ => Iff.rfl) ar
  obtain ⟨a,ha,ea⟩ := half s hs hfix as'
  have e : a = b := by omega
  exact ⟨b,eb,e ▸ ea⟩

end Synchronous

section RootConclusion

open Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (D : Colours cs χ)

theorem same_wall (S : Finset B) (hc : sameColour cs χ S) {x y : B →₀ ℝ}
    (hx : InRoot cs x) (hy : InRoot cs y)
    (hfx : rep cs (partialProd cs χ S hc) x = -x) (hfy : rep cs (partialProd cs χ S hc) y = -y) :
    x = y ∨ x = -y ∨ G (M := M) x y = 0 := by
  have line (v : B →₀ ℝ) (hv : InRoot cs v) (he : rep cs (partialProd cs χ S hc) v = -v) :
      ∃ i ∈ S, v = F16.simpleRoot i ∨ v = -F16.simpleRoot i := by
    apply root_line_of_support cs χ S hc _ hv
    intro j hj
    have e := congrArg (fun a : B →₀ ℝ => a j) he
    change (rep cs (partialProd cs χ S hc) v) j = -(v j) at e
    rw [parabolic_outside cs (partial_mem cs χ S hc) j hj] at e
    linarith
  obtain ⟨i,hi,hx'⟩ := line x hx hfx
  obtain ⟨j,hj,hy'⟩ := line y hy hfy
  by_cases e : i = j
  · subst j
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;> simp
  · right; right
    have h := ortho_colour cs χ (hc _ hi _ hj) e
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;> simp [h]

/-- At the common halfway time, both roots can be moved into the negative eigenspace of the same colour product. -/
theorem midpoint (n : ℕ) (r s : B →₀ ℝ) (hr : InRoot cs r) (hs : InRoot cs s)
    (ar : rep cs (pa D) r = r) (as' : rep cs (pa D) s = s)
    (nr : rep cs (cyclic D ^ n) r = -r) (ns : rep cs (cyclic D ^ n) s = -s) :
    r = s ∨ r = -s ∨ G (M := M) r s = 0 := by
  let k : ℤ := (n / 2 : ℕ)
  let g := cyclic D ^ k
  have anti (v : B →₀ ℝ) (h : rep cs (cyclic D ^ n) v = -v) :
      rep cs (cyclic D ^ (k-(n:ℤ))) v = -rep cs g v := by
    rw [← zpow_natCast] at h
    have e := congrArg (rep cs (cyclic D ^ (k-(n:ℤ)))) h
    change rep cs (cyclic D ^ (k-(n:ℤ))) (rep cs (cyclic D ^ (n:ℤ)) v) = _ at e
    rw [zact_add,sub_add_cancel,map_neg] at e
    simpa only [neg_neg] using congrArg Neg.neg e.symm
  have e : (n:ℤ)=2*k ∨ (n:ℤ)=2*k+1 := by dsimp [k]; omega
  have he : rep cs g r = rep cs g s ∨ rep cs g r = -rep cs g s ∨
      G (M := M) (rep cs g r) (rep cs g s) = 0 := by
    rcases e with e|e
    · have hh (v : B →₀ ℝ) (h₁ : rep cs (pa D) v = v) (h₂ : rep cs (cyclic D ^ n) v = -v) :
          rep cs (pa D) (rep cs g v) = -rep cs g v := by
        rw [rev_action D h₁,show -k=k-(n:ℤ) by omega]; exact anti _ h₂
      exact same_wall D.A D.ca (root_act cs hr _) (root_act cs hs _) (hh _ ar nr) (hh _ as' ns)
    · have hh (v : B →₀ ℝ) (h₁ : rep cs (pa D) v = v) (h₂ : rep cs (cyclic D ^ n) v = -v) :
          rep cs (qb D) (rep cs g v) = -rep cs g v := by
        rw [rev_action_q D h₁,show -(k+1)=k-(n:ℤ) by omega]; exact anti _ h₂
      exact same_wall D.K D.ck (root_act cs hr _) (root_act cs hs _) (hh _ ar nr) (hh _ as' ns)
  rcases he with he|he|he
  · exact Or.inl (rep_inj cs g he)
  · exact Or.inr (Or.inl (rep_inj cs g (by rw [map_neg];exact he)))
  · exact Or.inr (Or.inr ((geometry_invariant cs g r s).symm.trans he))

theorem perp_clock (r s : B →₀ ℝ) (hr : InRoot cs r) (hs : InRoot cs s)
    (ar : rep cs (pa D) r = r) (as' : rep cs (pa D) s = s)
    (sr : ∀ j ∉ D.A ∪ D.K, r j = 0) (ss : ∀ j ∉ D.A ∪ D.K, s j = 0) :
    r = s ∨ r = -s ∨ G (M := M) r s = 0 := by
  by_cases h : G (M := M) r s = 0
  · exact Or.inr (Or.inr h)
  obtain ⟨k,i,hi,er⟩ := clock_hit D r hr ar sr
  obtain ⟨l,j,hj,es⟩ := clock_hit D s hs as' ss
  have eqf (n : ℕ) : rep cs (cyclic D ^ n) r = r ↔ rep cs (cyclic D ^ n) s = s := by
    constructor
    · simpa only [zpow_natCast] using clock_transfer D (n:ℤ) k l hi hj er es h
    · simpa only [zpow_natCast] using clock_transfer D (n:ℤ) l k hj hi es er (by rwa [gram_symm])
  obtain ⟨n,nr,ns⟩ := synced_anti (cs := cs) (cyclic D) r s (root_ne_neg hr) (root_ne_neg hs) eqf
    (has_anti D r ar k i hi er) (has_anti D s as' l j hj es)
  exact midpoint D n r s hr hs ar as' nr ns

open Classical in
theorem PERP (F : F16.Refl) (H : Finset B) (hH : H ⊆ TWC.jSet χ F) :
    perpPair cs H (TWC.jSet χ F \ H) := by
  classical
  let J := TWC.jSet χ F
  let D : Colours cs χ := {
    A := J \ H
    K := Finset.univ \ J
    ca := fun i hi j hj => ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2).trans
      ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2).symm
    ck := by
      intro i hi j hj
      have hn (k) (hk : k ∈ Finset.univ \ J) : χ.colour k ≠ TWM.jcol F :=
        fun he => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      have hi' := hn i hi
      have hj' := hn j hj
      revert hi' hj'
      cases χ.colour i <;> cases χ.colour j <;> cases TWM.jcol F <;> simp
    disj := Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1 }
  intro r hr s hs hzr hzs hpr hps
  have root {v : B →₀ ℝ} (hv : v ∈ F16.roots cs) : InRoot cs v := by
    simpa [F16.roots,InRoot,Prod.exists] using hv
  have act {v : B →₀ ℝ} (h : ∀ i ∈ J \ H, G (M := M) (F16.simpleRoot i) v = 0) : rep cs (pa D) v = v := by
    ext j
    rw [partial_coord]
    by_cases hj : j ∈ D.A
    · simp [hj,h _ hj]
    · simp [hj]
  have supp {v : B →₀ ℝ} (h : ∀ i ∈ H, v i = 0) (j : B) (hj : j ∉ D.A ∪ D.K) : v j = 0 := by
    apply h
    by_contra hn
    apply hj
    by_cases he : j ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,he⟩)
  exact perp_clock D r s (root hr) (root hs) (act hpr) (act hps) (supp hzr) (supp hzs)

end RootConclusion

end LD1Aux

theorem unitProof_LD1 : TWJ.LD1 := by
  intro Q F u σ hσ
  letI := F18.CoxFactor.instFintype Q
  letI := F18.CoxFactor.instDecEq Q
  letI := F18.CoxFactor.instGroup Q
  letI := F18.CoxFactor.instFinite Q
  exact ⟨LD1Aux.cardinal_bound Q F u hσ, LD1Aux.DIMEQ Q.cs Q.chi F u Q.irr hσ
    (fun H hH => LD1Aux.PERP F H hH)⟩

namespace LD2Aux

theorem DIMLE {V : Type} [LinearOrder V] (X : Finset (Finset V)) (n : ℕ)
    (h : ∀ s ∈ X, s.card ≤ n) : F1.dim X ≤ (n : ℤ) - 1 := by
  have hsup : X.sup Finset.card ≤ n := Finset.sup_le h
  unfold F1.dim
  omega

end LD2Aux

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
  F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem unitProof_LD2 : TWJ.LD1 → TWK.LD2 := by
  intro h Q F u hJ
  let X := F18.piece Q (some F) u 1
  have hface := h Q F u
  constructor
  · exact LD2Aux.DIMLE X 2 fun s hs => ((hface s hs).1).trans hJ
  · intro hdim
    by_contra hsq
    have hsmall : ∀ s ∈ X, s.card ≤ 1 := by
      intro s hs
      obtain ⟨hle, heq⟩ := hface s hs
      have hne := mt heq hsq
      omega
    have hbound := LD2Aux.DIMLE X 1 hsmall
    change F1.dim X = 1 at hdim
    omega

