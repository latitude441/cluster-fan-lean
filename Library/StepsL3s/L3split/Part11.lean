/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part10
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
namespace HXRF.LD3AAux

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

end U04Aux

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

theorem vertex_ext {v w : CPFVtx Q.B} (hr : v.root = w.root) (hp : v.pt = w.pt) : v = w := by
  cases v; cases w; congr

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

end U09b2Aux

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

open U09b2Aux U09b3Aux HXLD3

variable (Q : CoxFactor)

theorem bAction (F : Refl) : BAction Q F := by
  cases F with
  | S => exact actionS Q
  | SR => exact actionSR_of_kappa Q (levels_kappa Q)

theorem fixedOn_val {F : Refl} {u b g : Q.G} {L : Finset Q.B}
    {f : AtomOf (CPFVtx Q.B)} (h : FixedOn Q F u L b g f) :
    ∃ a, f.val = {sheetV Q (g*b) a} := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h.1
  have hm : a ∈ f.val.image CPFVtx.root := ha ▸ Finset.mem_singleton_self _
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
  have eqv (y) (hy : y ∈ f.val) : y = sheetV Q (g*b) v.root := by
    have hr := Finset.mem_image_of_mem CPFVtx.root hy
    rw [ha, Finset.mem_singleton] at hr
    exact vertex_ext Q hr ((h.2.2 f (Finset.mem_singleton_self _) y hy).trans (congrArg _ (congrArg (xv Q.chi) hr)))
  refine ⟨v.root, Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (eqv y hy)) ?_⟩
  exact Finset.singleton_subset_iff.mpr ((eqv v hv) ▸ hv)

theorem fixedOn_root_iff (F : Refl) (u b g z : Q.G) (L : Finset Q.B)
    (hg : g ∈ parabolic Q.cs ↑L) (hc : IsCoreBlock Q F u 1 L b z) (a : Q.B →₀ ℝ) :
    (∃ f, FixedOn Q F u L b g f ∧ HasRoot Q f a) ↔
      InA Q F a ∧ grp Q u (grp Q (g*b) (xv Q.chi a)) = -(grp Q (g*b) (xv Q.chi a)) := by
  classical
  constructor
  · rintro ⟨f,hf,v,hv,rfl⟩
    have hA := fixed_A Q F u L b z hc f hf.2.1 hf.1 v.root ⟨v,hv,rfl⟩
    obtain ⟨r,he⟩ := fixedOn_val Q hf
    have hv' := hv
    rw [he, Finset.mem_singleton] at hv'
    have hT := stays Q hf.2.1 hv
    rw [he, Finset.mem_singleton, ← hv'] at hT
    have rule := sheet_action Q (bAction Q F) (g*b) u
      (hf.2.2 f (Finset.mem_singleton_self _) v hv) ((mem_aPos _ _).mpr (.inl hA.1)) (off_N Q hc hf.2.1 hv)
    rw [hT] at rule
    have ep := congrArg CPFVtx.pt rule
    change v.pt = -(grp Q u v.pt) at ep
    rw [hf.2.2 f (Finset.mem_singleton_self _) v hv] at ep
    exact ⟨hA, neg_eq_iff_eq_neg.mp ep.symm⟩
  · rintro ⟨hA,hu⟩
    have ha := (mem_aPos Q.cs a).mpr (.inl hA.1)
    have hn : ¬NLabel Q F a := by
      rintro ⟨i,_,e⟩
      have h := hA.1.2 i
      rw [e, Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h
      linarith
    have hT : pieceT Q (some F) u 1 (sheetV Q (g*b) a) = sheetV Q (g*b) a := by
      rw [sheet_action Q (bAction Q F) (g*b) u rfl ha hn]
      simp only [sheetV, cKb_fixed Q F hA, hu, neg_neg]
    obtain ⟨f,hfix,hroot,hblock,hs⟩ := singleton_build Q F u b g L hg a ha hT
    exact ⟨f, ⟨hfix,hblock,hs⟩, hroot⟩

theorem eL_mem (L : Finset Q.B) : eL Q L ∈ EL Q L := by
  apply (mem_EL Q L _).2
  intro i hi
  apply (simple_fix Q i _).2
  simp [eL_pair Q L (omega_exists Q),hi]

theorem minus_iff_perp (u : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hc : L.card + 1 = Fintype.card Q.B) (x : Q.B →₀ ℝ) :
    grp Q u x = -x ↔ bf Q x (eL Q L) = 0 := by
  have he := point_parabolic Q L (eL_mem Q L) hn.2.1
  have hi := F16.Glue.geometricForm_geometricRepresentation Q.cs u x (eL Q L)
  change bf Q (grp Q u x) (grp Q u (eL Q L)) = bf Q x (eL Q L) at hi
  rw [he] at hi
  constructor
  · intro h
    rw [h] at hi
    simp only [bf, map_neg, LinearMap.neg_apply] at hi ⊢
    linarith
  · intro h
    let y := grp Q u x + x
    have hfix : grp Q u y = y := by
      simp only [y,map_add,← group_mul,hu,one_apply,add_comm]
    have hlin : y ∈ EL Q L := by
      apply (mem_EL Q L y).mpr
      apply ((hn.2.2 y).mp ?_).1
      have hd : dlin Q 1 y = y := by
        change Finsupp.mapDomain id y = y
        exact Finsupp.mapDomain_id
      simpa only [pLin, LinearMap.comp_apply, hd] using hfix
    obtain ⟨k,hk⟩ := singleton_compl Q L hc
    have hline := el_line Q L hk hlin
    have horth : bf Q y (eL Q L) = 0 := by
      change bf Q (grp Q u x + x) _ = _
      simp only [bf,map_add,LinearMap.add_apply] at *
      linarith
    have hyy : bf Q y y = 0 := by
      calc
        bf Q y y = bf Q y (bf Q y (simpleRoot k) • eL Q L) := congrArg (bf Q y) hline
        _ = bf Q y (simpleRoot k) * bf Q y (eL Q L) := by simp [bf]
        _ = 0 := by rw [horth,mul_zero]
    have hz : y = 0 := by
      by_contra hne
      exact (F16.Glue.geometricForm_pos Q.cs y hne).ne' hyy
    exact add_eq_zero_iff_eq_neg.mp hz

theorem frame_pair (L : Finset Q.B) (b z g : Q.G) (hm : IsBlockMin Q L b z)
    (hg : g ∈ parabolic Q.cs ↑L) (a : Q.B →₀ ℝ) :
    bf Q (grp Q (g*b) (xv Q.chi a)) (eL Q L) = bf Q (lam Q a) (qv Q L z) := by
  obtain ⟨k,hk,hz⟩ := hm.1
  have hframe : g*b*cw Q = (g*k⁻¹)*z := by rw [hz]; group
  have hq : grp Q (g*b*cw Q) (qv Q L z) = eL Q L := by
    rw [hframe,group_mul,qv,grp_inv_apply]
    exact point_parabolic Q L (eL_mem Q L) (Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hk))
  have hx : grp Q (g*b*cw Q) (lam Q a) = grp Q (g*b) (xv Q.chi a) := by
    rw [group_mul,lam]
    change grp Q (g*b) (grp Q (cw Q) (grp Q (cw Q) _)) = _
    rw [undo_white]
  rw [←hx,←hq]
  exact F16.Glue.geometricForm_geometricRepresentation Q.cs _ _ _

theorem frames (F : Refl) (u b g z : Q.G) (L : Finset Q.B)
    (hg : g ∈ parabolic Q.cs ↑L) (hc : IsCoreBlock Q F u 1 L b z)
    (hn : IsNF Q L u 1) (hm : IsBlockMin Q L b z) (hu : u*u = 1)
    (hL : L.card + 1 = Fintype.card Q.B) (a : Q.B →₀ ℝ) :
    (∃ f, FixedOn Q F u L b g f ∧ HasRoot Q f a) ↔
      InA Q F a ∧ bf Q (lam Q a) (qv Q L z) = 0 := by
  rw [fixedOn_root_iff Q F u b g z L hg hc, minus_iff_perp Q u L hn hu hL,
    frame_pair Q L b z g hm hg]

noncomputable def sheetAtom (w : Q.G) (a : Q.B →₀ ℝ) : AtomOf (CPFVtx Q.B) :=
  ⟨{sheetV Q w a}⟩

theorem sheetAtom_injective (w : Q.G) : Function.Injective (sheetAtom Q w) := by
  intro a r h
  have h' := congrArg AtomOf.val h
  exact congrArg CPFVtx.root (Finset.singleton_injective h')

theorem fixedOn_hasRoot_eq {F : Refl} {u b g : Q.G} {L : Finset Q.B}
    {f : AtomOf (CPFVtx Q.B)} (h : FixedOn Q F u L b g f) {a : Q.B →₀ ℝ} (ha : HasRoot Q f a) :
    f = sheetAtom Q (g*b) a := by
  obtain ⟨r,e⟩ := fixedOn_val Q h
  obtain ⟨v,hv,hr⟩ := ha
  rw [e, Finset.mem_singleton] at hv
  subst v
  change r = a at hr
  subst r
  cases f
  exact congrArg AtomOf.mk e

open Classical in
noncomputable def sheetRoots (F : Refl) (L : Finset Q.B) (z : Q.G) : Finset (Q.B →₀ ℝ) :=
  (aPos Q.cs).filter fun a => InA Q F a ∧ bf Q (lam Q a) (qv Q L z) = 0

theorem frames_iff (F : Refl) (u b g z : Q.G) (L : Finset Q.B)
    (hg : g ∈ parabolic Q.cs ↑L) (hc : IsCoreBlock Q F u 1 L b z)
    (hn : IsNF Q L u 1) (hm : IsBlockMin Q L b z) (hu : u*u = 1)
    (hL : L.card + 1 = Fintype.card Q.B) (f : AtomOf (CPFVtx Q.B)) :
    FixedOn Q F u L b g f ↔ ∃ a ∈ sheetRoots Q F L z, f = sheetAtom Q (g*b) a := by
  classical
  constructor
  · intro h
    obtain ⟨a,he⟩ := fixedOn_val Q h
    have hr : HasRoot Q f a := ⟨_, he ▸ Finset.mem_singleton_self _, rfl⟩
    have hd := (frames Q F u b g z L hg hc hn hm hu hL a).1 ⟨f,h,hr⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨(mem_aPos _ _).mpr (.inl hd.1.1),hd⟩, fixedOn_hasRoot_eq Q h hr⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨f,h,hr⟩ := (frames Q F u b g z L hg hc hn hm hu hL a).2 (Finset.mem_filter.mp ha).2
    rwa [← fixedOn_hasRoot_eq Q h hr]

theorem sheetAtom_face (F : Refl) (u b g : Q.G) (L : Finset Q.B)
    (hg : g ∈ parabolic Q.cs ↑L) (s : Finset (Q.B →₀ ℝ)) (hs : s ∈ gammaC Q.chi)
    (hf : ∀ a ∈ s, FixedOn Q F u L b g (sheetAtom Q (g*b) a)) :
    s.image (sheetAtom Q (g*b)) ∈ Ublk Q F u 1 L b := by
  classical
  let w := g*b
  let atoms' := s.image (sheetAtom Q w)
  have hV : atoms'.biUnion AtomOf.val = s.image (sheetV Q w) := by
    ext v
    simp [atoms',sheetAtom,eq_comm]
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro A hA
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_map.mpr ⟨_, atom_mem Q (hf a ha).2.1, rfl⟩
    · change atoms'.biUnion AtomOf.val ∈ cpf Q.cs Q.chi
      rw [hV]
      apply (F16.CpfApi.mem_cpf_iff _ _ _).2
      exact ⟨s, hs, w, fun v => Finset.mem_image⟩
  · refine ⟨g, hg, ?_⟩
    intro A hA v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    exact (hf a ha).2.2 _ (Finset.mem_singleton_self _) v hv

theorem frames_of_model (F : Refl) (L : Finset Q.B) (z : Q.G)
    (hmodel : ∀ i, InJ Q F i → bf Q (qv Q L z) (simpleRoot i) = 0) :
    ∀ a, a ∈ sheetRoots Q F L z ↔ InA Q F a := by
  classical
  intro a
  constructor
  · intro ha
    exact (Finset.mem_filter.mp ha).2.1
  · intro ha
    refine Finset.mem_filter.mpr ⟨(mem_aPos _ _).2 (.inl ha.1), ha, ?_⟩
    rw [lam_tie Q F ha, pair_comm, bf_lamFix_eq_zero_iff,expand_pair]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : InJ Q F i
    · rw [hmodel i hi, mul_zero]
    · simp [partJ,Finsupp.filter_apply,hi]

theorem eL_ne_zero (L : Finset Q.B) (hL : L.card+1 = Fintype.card Q.B) :
    eL Q L ≠ 0 := by
  classical
  obtain ⟨k,hk⟩ := singleton_compl Q L hL
  have hn : k ∉ L := Finset.mem_compl.mp (hk ▸ Finset.mem_singleton_self _)
  have ep := eL_pair Q L (omega_exists Q) k
  intro h
  simp [h,bf,hn] at ep

theorem qv_ne_zero (L : Finset Q.B) (z : Q.G) (hc : L.card+1 = Fintype.card Q.B) :
    qv Q L z ≠ 0 := by
  intro h
  apply eL_ne_zero Q L hc
  simpa only [qv, grp_inv_apply,map_zero] using congrArg (grp Q z) h

theorem perpJ_of_moved {F : Refl} {u b z : Q.G} {L : Finset Q.B}
    (hn : IsNF Q L u 1) (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z)
    (hL : L.card+1 = Fintype.card Q.B) {A : AtomOf (CPFVtx Q.B)}
    (hA : {A} ∈ Ublk Q F u 1 L b) (hmov : ¬IsFFixed Q A) :
    ∀ i, InJ Q F i → bf Q (qv Q L z) (simpleRoot i) = 0 := by
  classical
  let T := pieceT Q (some F) u 1
  obtain ⟨hface, ⟨x,hx⟩, hinv⟩ := atoms_spec _ _ _ (atom_mem Q hA)
  obtain ⟨g,hg,hs⟩ := (Finset.mem_filter.mp hA).2
  have rule (v : CPFVtx Q.B) (hv : v ∈ A.val) :
      T v = ⟨cKb Q F v.root, -(grp Q u v.pt)⟩ := by
    apply sheet_action Q (bAction Q F) (g*b) u (hs A (Finset.mem_singleton_self _) v hv)
    · exact ((singleton_mem_cpf _ _ _).1 ((cpf_isComplex _ _).2 _ hface _ (Finset.singleton_subset_iff.mpr hv))).1
    · exact off_N Q hc hA hv
  have hTx : T x ∈ A.val := stays Q hA hx
  have hr := congrArg CPFVtx.root (rule x hx)
  change (T x).root = cKb Q F x.root at hr
  have hTT : T (T x) = x := by
    apply cpf_root_injOn _ _ _ hface _ (stays Q hA hTx) _ hx
    change (T (T x)).root = x.root
    rw [rule _ hTx]
    change cKb Q F (T x).root = x.root
    rw [hr,cKb_twice]
  have hne : cKb Q F x.root ≠ x.root := by
    intro hbad
    have hfix := cpf_root_injOn _ _ _ hface _ hTx _ hx (hr.trans hbad)
    have heq : {x} = A.val := (Finset.mem_filter.mp (atom_mem Q hA)).2.2.2 _
      ((cpf_isComplex _ _).2 _ hface _ (Finset.singleton_subset_iff.mpr hx)) (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _) (by change Finset.image T {x} = {x}; simp [hfix])
    exact hmov (by simp [IsFFixed, ← heq])
  have h1 : grp Q u x.pt = -(T x).pt :=
    neg_eq_iff_eq_neg.mp (congrArg CPFVtx.pt (rule x hx)).symm
  have h2 : grp Q u (T x).pt = -x.pt := by
    have hh := congrArg CPFVtx.pt (rule (T x) hTx)
    rw [hTT] at hh
    exact neg_eq_iff_eq_neg.mp hh.symm
  have hP := signed_to_frame Q F u L b z hn hm A hA x (T x) hx hTx hr h1 h2
  obtain ⟨t,_,het⟩ := q_line Q L z hL hP (pv_ne Q F hne)
  intro i hi
  have hK : partK Q F (simpleRoot i) = 0 := by
    ext j
    by_cases hij : i = j
    · subst j; simp [partK, Finsupp.filter_apply, hi]
    · simp [partK, Finsupp.filter_apply, simpleRoot,Finsupp.single_apply,hij]
  rw [pair_comm,het]
  change bf Q (simpleRoot i) (t • Pv Q F x.root) = 0
  rw [show bf Q (simpleRoot i) (t • Pv Q F x.root) = t * bf Q (simpleRoot i) (Pv Q F x.root) by simp [bf],
    pv_pair, hK]
  simp [bf]

theorem frames_of_moved {F : Refl} {u b z : Q.G} {L : Finset Q.B}
    (hn : IsNF Q L u 1) (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z)
    (hL : L.card+1 = Fintype.card Q.B) {A : AtomOf (CPFVtx Q.B)}
    (hA : {A} ∈ Ublk Q F u 1 L b) (hmov : ¬IsFFixed Q A) :
    ∀ a, a ∈ sheetRoots Q F L z ↔ InA Q F a :=
  frames_of_model Q F L z (perpJ_of_moved Q hn hm hc hL hA hmov)

open F16.Glue

theorem transport_pair (d : Bool) (r x : Q.B →₀ ℝ) :
    bf Q (col Q d r) x = bf Q r (col Q d x) := by
  have h := geometricForm_geometricRepresentation Q.cs (Q.chi.prod d) r (col Q d x)
  change bf Q (col Q d r) (col Q d (col Q d x)) = _ at h
  rwa [col_col] at h

theorem plane_signs {a b : Q.B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane Q.cs (toF9 Q.chi) a b μ) (F : Refl)
    {r s : Q.B →₀ ℝ} (hr : InA Q F r) (hs : InA Q F s) (n : ℕ) :
    F16.IsNonneg (transported Q n r) ↔ F16.IsNonneg (transported Q n s) := by
  have hdom (i : Q.B) : 0 < bf Q (a+b) (simpleRoot i) :=
    (pair_comm Q _ _) ▸ (F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) hP i)
  have pos {y : Q.B →₀ ℝ} (hy : IsPosRoot Q y) : 0 < bf Q y (a+b) := by
    rw [pair_comm]; exact positive_pair Q _ hdom _ hy
  have zpair (x y : Q.B →₀ ℝ) (d : Bool) (hx : col Q d x = x) (hy : col Q d y = -y) :
      bf Q x y = 0 := by
    have e := transport_pair Q d x y
    rw [hx,hy] at e
    simp only [bf,map_neg] at e ⊢
    linarith
  let t := bf Q r (a+b) / bf Q s (a+b)
  have ht : 0 < t := div_pos (pos hr.1) (pos hs.1)
  have e : bf Q r (a+b) = t * bf Q s (a+b) := by
    exact (div_mul_cancel₀ _ (pos hs.1).ne').symm
  have base : bf Q r a = t * bf Q s a ∧ bf Q r b = t * bf Q s b := by
    have hr' := cKb_fixed Q F hr
    have hs' := cKb_fixed Q F hs
    simp only [bf,map_add] at e
    cases F with
    | S =>
      have h1 := zpair r a true hr' hP.black_a
      have h2 := zpair s a true hs' hP.black_a
      unfold bf at *; rw [h1,h2] at e ⊢; simpa using e
    | SR =>
      have h1 := zpair r b false hr' hP.white_b
      have h2 := zpair s b false hs' hP.white_b
      unfold bf at *; rw [h1,h2] at e ⊢; simpa using e
  have both (m : ℕ) : bf Q (transported Q m r) a = t * bf Q (transported Q m s) a ∧
      bf Q (transported Q m r) b = t * bf Q (transported Q m s) b := by
    induction m with
    | zero => simpa [transported,prefixW,grp] using base
    | succ m ih =>
      simp only [transport_succ]
      change bf Q (col Q (stepColour m) _) a = _ ∧ bf Q (col Q (stepColour m) _) b = _
      simp only [transport_pair]
      rcases ih with ⟨ia,ib⟩
      cases h : stepColour m
      · change bf Q _ (col Q false a) = _ ∧ bf Q _ (col Q false b) = _
        rw [show col Q false a = a+(2*μ) • b from hP.white_a,
          show col Q false b = -b from hP.white_b]
        simp only [bf,map_add,map_smul,smul_eq_mul,map_neg] at ia ib ⊢
        rw [ia,ib]; constructor <;> ring
      · rw [show col Q true a = -a from hP.black_a, show col Q true b = b+(2*μ) • a from hP.black_b]
        simp only [bf,map_add,map_smul,smul_eq_mul,map_neg] at ia ib ⊢
        rw [ia,ib]; constructor <;> ring
  have test (y : Q.B →₀ ℝ) (hy : y ∈ roots Q.cs) : F16.IsNonneg y ↔ 0 < bf Q y (a+b) := by
    refine ⟨fun hh => pos ⟨hy,hh⟩, fun hp => ?_⟩
    apply (sign_root Q hy).resolve_right
    intro hn
    have hneg : IsPosRoot Q (-y) := ⟨(neg_mem_roots_iff _ _).mpr hy, fun i => by simpa using hn i⟩
    have hh := pos hneg
    simp only [bf,map_neg,LinearMap.neg_apply] at hh hp; linarith
  rw [test (transported Q n r) (geometricRepresentation_mem_roots Q.cs _ hr.1.1),
    test (transported Q n s) (geometricRepresentation_mem_roots Q.cs _ hs.1.1)]
  have hn := both n
  have hsum : bf Q (transported Q n r) (a+b) = t * bf Q (transported Q n s) (a+b) := by
    simp only [bf,map_add,mul_add] at hn ⊢
    rw [hn.1,hn.2]
  rw [hsum,mul_pos_iff_of_pos_left ht]

theorem positive_rank_one {i : Q.B} (hi : ∀ j : Q.B, j=i) {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) :
    r = simpleRoot i := by
  have er : r = r i • simpleRoot i := by
    ext j
    rw [hi j]
    simp [simpleRoot, Finsupp.smul_apply]
  have norm : bf Q r r = 1 := by
    obtain ⟨w,j,e⟩ := hr.1
    rw [← e]
    exact (geometricForm_geometricRepresentation Q.cs w (simpleRoot j) (simpleRoot j)).trans
      (geometricForm_simpleRoot_self j)
  have hn : r i * (r i) = 1 := by
    calc
      _ = bf Q (r i • simpleRoot i) (r i • simpleRoot i) := by
        simp [bf,geometricForm_simpleRoot_self,smul_eq_mul]
      _ = 1 := by simpa only [← er] using norm
  have h1 : r i = 1 := by nlinarith [hr.2 i]
  simpa [h1] using er

theorem same_sign (F : Refl) {r s : Q.B →₀ ℝ} (hr : InA Q F r) (hs : InA Q F s) (n : ℕ) :
    F16.IsNonneg (transported Q n r) ↔ F16.IsNonneg (transported Q n s) := by
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨a,b,μ,hP,_⟩
  · rw [positive_rank_one Q hi hr.1,positive_rank_one Q hi hs.1]
  · exact plane_signs Q hP F hr hs n

theorem common_crossing (F : Refl) {r : Q.B →₀ ℝ} (hr : InA Q F r) :
    ∃ n < Q.chi.order, (∀ k ≤ n, ∀ a, InA Q F a → F16.IsNonneg (transported Q k a)) ∧
      ∀ a, InA Q F a → ∃ i, Q.chi.colour i = stepColour n ∧ transported Q n a = simpleRoot i := by
  classical
  obtain ⟨sw⟩ := sweep_exists Q
  have hbad : ∃ k, ¬ F16.IsNonneg (transported Q k r) := ⟨_,last_negative Q sw r hr.1⟩
  have h0 : F16.IsNonneg (transported Q 0 r) := by
    rw [show transported Q 0 r = r by simp [transported,prefixW,grp]]
    exact hr.1.2
  have hne : Nat.find hbad ≠ 0 := fun h => (h ▸ Nat.find_spec hbad) h0
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hn := Nat.find_min' hbad (last_negative Q sw r hr.1)
  have hpos (k : ℕ) (hk : k ≤ n) (a : Q.B →₀ ℝ) (ha : InA Q F a) : F16.IsNonneg (transported Q k a) :=
    (same_sign Q F hr ha k).mp (not_not.mp (Nat.find_min hbad (show k < Nat.find hbad by omega)))
  refine ⟨n,by omega,hpos,?_⟩
  intro a ha
  have hneg : ¬F16.IsNonneg (transported Q (n+1) a) := by
    intro hp
    apply Nat.find_spec hbad
    rw [he]
    exact (same_sign Q F hr ha _).mpr hp
  rw [transport_succ] at hneg
  exact colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ ha.1.1,hpos _ le_rfl _ ha⟩ hneg

theorem roots_orthogonal (F : Refl) {r s : Q.B →₀ ℝ} (hr : InA Q F r) (hs : InA Q F s)
    (hne : r ≠ s) : bf Q r s = 0 := by
  obtain ⟨n,_,_,hc⟩ := common_crossing Q F hr
  obtain ⟨i,hi,ei⟩ := hc _ hr
  obtain ⟨j,hj,ej⟩ := hc _ hs
  have hne' : i ≠ j := by
    rintro rfl
    exact hne (geometricRepresentation_apply_injective Q.cs (prefixW Q n)⁻¹ (ei.trans ej.symm))
  have e := geometricForm_geometricRepresentation Q.cs (prefixW Q n)⁻¹ r s
  change bf Q (transported Q n r) (transported Q n s) = bf Q r s at e
  rw [←e,ei,ej]
  exact geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hne' (hi.trans hj.symm)

theorem even_step_linear (r : Q.B →₀ ℝ) (k : ℕ)
    (h0 : F16.IsNonneg (transported Q (2*k) r))
    (h1 : F16.IsNonneg (transported Q (2*k+1) r)) :
    Rphi Q.chi (transported Q (2*k) r) = transported Q (2*k+2) r := by
  have hc : stepColour (2*k) = false := by simp [stepColour]
  have hc' : stepColour (2*k+1) = true := by rw [colour_step,hc]; rfl
  have hW : ¬∃ i, Q.chi.colour i = false ∧ transported Q (2*k) r = simpleRoot i := by
    rintro ⟨i,hi,he⟩
    have hp := h1 i
    rw [transport_succ,hc,he,← hi,own_colour_neg] at hp
    norm_num [simpleRoot] at hp
  have hB : ¬∃ i, Q.chi.colour i = true ∧ transported Q (2*k) r = -simpleRoot i := by
    rintro ⟨i,_,he⟩
    have hp := h0 i
    rw [he] at hp; norm_num [simpleRoot] at hp
  rw [Rphi, if_neg hW, if_neg hB,transport_succ,transport_succ,hc',hc]
  exact group_mul Q _ _ _

theorem rot_before (r : Q.B →₀ ℝ) (k : ℕ)
    (hp : ∀ j ≤ 2*k, F16.IsNonneg (transported Q j r)) :
    (Rphi Q.chi)^[k] r = transported Q (2*k) r := by
  induction k with
  | zero => simp [transported,prefixW,grp]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (fun j hj => hp j (by omega)),Nat.mul_succ]
    exact even_step_linear Q r k (hp _ (by omega)) (hp _ (by omega))

theorem rotate_cross (r : Q.B →₀ ℝ) (n : ℕ) (i : Q.B) (hc : Q.chi.colour i = stepColour n)
    (hp : ∀ j ≤ n, F16.IsNonneg (transported Q j r)) (hi : transported Q n r = simpleRoot i) :
    (Rphi Q.chi)^[n/2+1] r = -simpleRoot i := by
  let k := n/2
  have hle : 2*k ≤ n := by dsimp [k]; omega
  change (Rphi Q.chi)^[k+1] r = _
  rw [Function.iterate_succ_apply',rot_before Q r k (fun j hj => hp j (hj.trans hle))]
  rcases (show n = 2*k ∨ n = 2*k+1 by dsimp [k]; omega) with he|he
  · rw [← he,hi]
    have hw : Q.chi.colour i = false := by simpa [he,stepColour] using hc
    rw [Rphi,if_pos ⟨i,hw,rfl⟩]
  · have h := even_step_linear Q r k (hp _ hle) (hp _ he.ge)
    rw [h,transport_succ,←he,hi,←hc,own_colour_neg]

theorem roots_face (F : Refl) (s : Finset (Q.B →₀ ℝ)) (hs : ∀ a ∈ s, InA Q F a) :
    s ∈ gammaC Q.chi := by
  classical
  apply (F44.Bridge.mem_gammaC_iff _ _).mpr
  refine ⟨fun a ha => (mem_aPos _ _).2 (.inl (hs _ ha).1), ?_⟩
  intro a ha b hb hab
  obtain ⟨n,_,hp,hc⟩ := common_crossing Q F (hs _ ha)
  obtain ⟨i,hi,ei⟩ := hc _ (hs _ ha)
  obtain ⟨j,hj,ej⟩ := hc _ (hs _ hb)
  have hne : i ≠ j := by
    rintro rfl
    exact hab (geometricRepresentation_apply_injective Q.cs (prefixW Q n)⁻¹ (ei.trans ej.symm))
  refine ⟨n/2+1,i,rotate_cross Q a n i hi (fun k hk => hp k hk a (hs a ha)) ei,?_⟩
  rw [rotate_cross Q b n j hj (fun k hk => hp k hk b (hs b hb)) ej]
  simp [simpleRoot,hne,Ne.symm hne]

theorem fixed_roots_face (F : Refl) (u b g z : Q.G) (L : Finset Q.B)
    (hg : g ∈ parabolic Q.cs ↑L) (hc : IsCoreBlock Q F u 1 L b z)
    (hn : IsNF Q L u 1) (hm : IsBlockMin Q L b z) (hu : u*u = 1)
    (hL : L.card + 1 = Fintype.card Q.B) :
    (sheetRoots Q F L z).image (sheetAtom Q (g*b)) ∈ Ublk Q F u 1 L b := by
  classical
  apply sheetAtom_face Q F u b g L hg
  · exact roots_face Q F _ (fun _ ha => (Finset.mem_filter.mp ha).2.1)
  · intro a ha
    exact (frames_iff Q F u b g z L hg hc hn hm hu hL _).2 ⟨a,ha,rfl⟩

theorem cases_of_roots (F : Refl) (u b g z : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ)
    (hg : g ∈ parabolic Q.cs ↑L) (hs : InScopeV Q F u L tb b z)
    (hu : u*u = 1) (hL : L.card + 1 = Fintype.card Q.B)
    (hne : (sheetRoots Q F L z).Nonempty)
    (huniq : ∀ a, sheetRoots Q F L z = {a} →
      ∃ ρ, IsPosRoot Q ρ ∧ bf Q ρ (lam Q a) = 0 ∧ bf Q ρ (qv Q L z) < 0) :
    (∃ f, FixedOn Q F u L b g f ∧ (∀ D, FixedOn Q F u L b g D → D = f) ∧
        ({f} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u 1 L tb b) ∨
      (∃ f C, f ≠ C ∧ FixedOn Q F u L b g f ∧ FixedOn Q F u L b g C ∧
        (∀ D, FixedOn Q F u L b g D → D = f ∨ D = C) ∧ ({f, C} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u 1 L b) := by
  classical
  obtain ⟨hn,_,hd,ho,hm,hcore,_⟩ := hs
  let S := sheetRoots Q F L z
  let f := sheetAtom Q (g*b)
  have hfix := frames_iff Q F u b g z L hg hcore hn hm hu hL
  have hface := fixed_roots_face Q F u b g z L hg hcore hn hm hu hL
  change S.image f ∈ Ublk Q F u 1 L b at hface
  have hcard : S.card ≤ 2 := by
    have hk := (Finset.mem_filter.mp hface).1
    have hdim : ((S.image f).card : ℤ) - 1 ≤ dim (piece Q (some F) u 1) := by
      unfold dim
      have hc : (S.image f).card ≤ (piece Q (some F) u 1).sup Finset.card :=
        Finset.le_sup (f := Finset.card) hk
      omega
    rw [Finset.card_image_of_injective _ (sheetAtom_injective Q _), hd] at hdim
    omega
  by_cases h1 : S.card = 1
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
    have ha' : a ∈ S := ha ▸ Finset.mem_singleton_self _
    have hf := (hfix (f a)).2 ⟨a,ha',rfl⟩
    refine .inl ⟨f a,hf,?_,?_⟩
    · intro D hD
      obtain ⟨x,hx,rfl⟩ := (hfix D).1 hD
      change x ∈ S at hx
      have eq := Finset.mem_singleton.mp (ha ▸ hx)
      rw [eq]
    · obtain ⟨ρ,hρ,he,hq⟩ := huniq a ha
      apply earlier_of_old Q F u L tb b z ho hm (f a) hf.2.1
      refine ⟨ρ,hρ,?_,hq⟩
      intro v hv
      change v ∈ ({sheetV Q (g*b) a} : Finset _) at hv
      obtain rfl := Finset.mem_singleton.mp hv
      exact he
  · have h2 : S.card = 2 := by have := Finset.card_pos.mpr hne; change 0 < S.card at this; omega
    obtain ⟨a,r,har,he⟩ := Finset.card_eq_two.mp h2
    have ha : a ∈ S := he ▸ (by simp)
    have hr : r ∈ S := he ▸ (by simp)
    refine .inr ⟨f a,f r,fun h => har (sheetAtom_injective Q _ h),
      (hfix _).2 ⟨a,ha,rfl⟩, (hfix _).2 ⟨r,hr,rfl⟩,?_,?_⟩
    · intro D hD
      obtain ⟨x,hx,rfl⟩ := (hfix D).1 hD
      change x ∈ S at hx
      rw [he,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [f]
    · simpa only [he,Finset.image_insert,Finset.image_singleton] using hface

theorem negative_perpendicular_of_opposition (w : Q.G) (l q : Q.B →₀ ℝ)
    (hpos : ∀ r, IsPosRoot Q r → IsPosRoot Q (-grp Q w r))
    (hl : grp Q w l = -l) (hq : grp Q w q = q)
    (hex : ∃ r, IsPosRoot Q r ∧ bf Q r l = 0 ∧ bf Q r q ≠ 0) :
    ∃ r, IsPosRoot Q r ∧ bf Q r l = 0 ∧ bf Q r q < 0 := by
  obtain ⟨r,hr,h0,hne⟩ := hex
  rcases lt_or_gt_of_ne hne with hn | hp
  · exact ⟨r,hr,h0,hn⟩
  · refine ⟨-grp Q w r,hpos r hr,?_,?_⟩
    · have e := geometricForm_geometricRepresentation Q.cs w r l
      change bf Q (grp Q w r) (grp Q w l) = bf Q r l at e
      rw [hl,h0] at e
      simpa [bf] using e
    · have e := geometricForm_geometricRepresentation Q.cs w r q
      change bf Q (grp Q w r) (grp Q w q) = bf Q r q at e
      rw [hq] at e
      change bf Q (-grp Q w r) q < 0
      simpa [bf] using (show 0 < bf Q (grp Q w r) q from e.trans_gt hp)

def ReversesRoots (w : Q.G) : Prop :=
  ∀ r, IsPosRoot Q r → IsPosRoot Q (-grp Q w r)

theorem longest_reverses : ReversesRoots Q (longest Q.cs Set.univ) := by
  obtain ⟨s⟩ := sweep_exists Q
  let w := (prefixW Q Q.chi.order)⁻¹
  have hx : s.v 0 ∈ F9.openChamber Q.M := by
    intro i
    change 0 < bf Q (simpleRoot i) (s.v 0)
    rw [pair_comm]; exact s.initial i
  have hact : grp Q w (s.v 0) = -s.v 0 := by
    calc
      grp Q w (s.v 0) = grp Q w (grp Q (prefixW Q Q.chi.order) (s.v Q.chi.order)) :=
        congrArg (grp Q w) (travel Q s _ le_rfl).symm
      _ = s.v Q.chi.order := geometricRepresentation_inv_apply_apply Q.cs _ _
      _ = -s.v 0 := s.last
  have he : w = longest Q.cs Set.univ := F9.Word.eq_longest_of_apply_neg Q.cs hx hact
  rw [←he]
  intro r hr
  have h := geometricRepresentation_mem_roots Q.cs w hr.1
  exact ⟨(neg_mem_roots_iff _ _).mpr h,fun i => neg_nonneg.mpr
    (((sign_root Q h).resolve_left (last_negative Q s r hr)) i)⟩

def InPlane (a b v : Q.B →₀ ℝ) : Prop := ∃ x y : ℝ, v = x • a + y • b

theorem plane_col {a b : Q.B →₀ ℝ} {μ : ℝ} (hp : F9.IsPlane Q.cs (toF9 Q.chi) a b μ)
    (d : Bool) {v : Q.B →₀ ℝ} (hv : InPlane Q a b v) : InPlane Q a b (col Q d v) := by
  obtain ⟨x,y,rfl⟩ := hv
  rw [map_add,map_smul,map_smul]
  cases d
  · refine ⟨x,2*μ*x-y,?_⟩
    rw [show col Q false a = _ from hp.white_a, show col Q false b = _ from hp.white_b]
    module
  · refine ⟨2*μ*y-x,y,?_⟩
    rw [show col Q true a = _ from hp.black_a, show col Q true b = _ from hp.black_b]
    module

theorem plane_prefix {a b : Q.B →₀ ℝ} {μ : ℝ} (hp : F9.IsPlane Q.cs (toF9 Q.chi) a b μ)
    (n : ℕ) {x : Q.B →₀ ℝ} (hx : InPlane Q a b x) :
    InPlane Q a b (grp Q (prefixW Q n) x) ∧ InPlane Q a b (transported Q n x) := by
  induction n generalizing x with
  | zero => simpa [prefixW,transported,grp] using And.intro hx hx
  | succ n ih =>
    constructor
    · rw [prefixW,group_mul]
      exact (ih (plane_col Q hp _ hx)).1
    · rw [transport_succ]
      exact plane_col Q hp _ (ih hx).2

theorem plane_fixed_vector {a b : Q.B →₀ ℝ} {μ : ℝ} (hp : F9.IsPlane Q.cs (toF9 Q.chi) a b μ)
    (d : Bool) : ∃ v, InPlane Q a b v ∧ v ≠ 0 ∧ col Q d v = v := by
  cases d
  · refine ⟨a + μ • b,⟨1,μ,by simp⟩,?_,?_⟩
    · intro he
      exact one_ne_zero ((hp.indep 1 μ (by simpa using he)).1)
    · rw [map_add,map_smul,show col Q false a = _ from hp.white_a,show col Q false b = _ from hp.white_b]
      module
  · refine ⟨μ • a + b,⟨μ,1,by simp⟩,?_,?_⟩
    · intro he
      exact one_ne_zero ((hp.indep μ 1 (by simpa using he)).2)
    · rw [map_add,map_smul,show col Q true a = _ from hp.black_a,show col Q true b = _ from hp.black_b]
      module

theorem fixer_of_perpendicular (U : Submodule ℝ (Q.B →₀ ℝ)) (w : Q.G)
    (hw : ∀ x ∈ U, grp Q w x = x) (q : Q.B →₀ ℝ)
    (h : ∀ r, IsPosRoot Q r → (∀ x ∈ U, bf Q r x = 0) → bf Q r q = 0) :
    grp Q w q = q := by
  have hm := (F73.Bridge.fixer_subspace Q.cs U w).mp hw
  clear hw
  induction hm using Subgroup.closure_induction with
  | mem t ht =>
    obtain ⟨r,hr,⟨v,i,hei,het⟩,hx⟩ := ht
    have hz : bf Q r q = 0 := by
      rcases sign_root Q hr with hp | hn
      · exact h _ ⟨hr,hp⟩ hx
      · have hh := h (-r) ⟨(neg_mem_roots_iff _ _).mpr hr,fun j => neg_nonneg.mpr (hn j)⟩
          (fun x hmem => by simpa [bf] using hx x hmem)
        simpa [bf] using hh
    rw [het]
    change (F16.CoxeterSystem.geometricRepresentation Q.cs (v*Q.cs.simple i*v⁻¹)) q = q
    rw [geometricRepresentation_conj_apply,hei]
    simp [bf] at hz
    simp [hz]
  | one => exact one_apply Q q
  | mul v t _ _ hv ht => rw [group_mul,ht,hv]
  | inv v _ hv =>
    calc
      grp Q v⁻¹ q = grp Q v⁻¹ (grp Q v q) := congrArg (grp Q v⁻¹) hv.symm
      _ = q := geometricRepresentation_inv_apply_apply Q.cs v q

theorem singleton_flat (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    ∃ w : Q.G, ∀ x, grp Q w x = x ↔ x ∈ Submodule.span ℝ {lam Q a} := by
  classical
  have hface : {a} ∈ gammaC Q.chi := (F44.Bridge.mem_gammaC_iff _ _).2
    ⟨Finset.singleton_subset_iff.mpr ha,by simp⟩
  obtain ⟨_,w,hw⟩ := F72.full_face_fix Q.cs Q.irr Q.chi {a} hface
  have hker (x : Q.B →₀ ℝ) : grp Q w x = x ↔ x ∈ Submodule.span ℝ {xv Q.chi a} := by
    have e := SetLike.ext_iff.mp hw x
    simpa [LinearMap.mem_ker,sub_eq_zero,grp] using e
  refine ⟨cw Q * w * cw Q,?_⟩
  intro x
  have equ : grp Q (cw Q * w * cw Q) x = x ↔ grp Q w (grp Q (cw Q) x) = grp Q (cw Q) x := by
    rw [group_mul,group_mul]
    constructor
    · intro h
      simpa only [undo_white] using congrArg (grp Q (cw Q)) h
    · intro h
      rw [h,undo_white]
  rw [equ,hker,Submodule.mem_span_singleton,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,by simpa only [map_smul,undo_white,lam] using congrArg (grp Q (cw Q)) hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,by simpa only [lam,map_smul,undo_white] using congrArg (grp Q (cw Q)) hs⟩

theorem flat_witness {a q : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hq : q ≠ 0) (hperp : bf Q (lam Q a) q = 0) :
    ∃ r, IsPosRoot Q r ∧ bf Q r (lam Q a) = 0 ∧ bf Q r q ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨w,hw⟩ := singleton_flat Q a ha
  have hfix := fixer_of_perpendicular Q (Submodule.span ℝ {lam Q a}) w (fun x hx => (hw x).2 hx) q
    (fun r hr hh => h r hr (hh _ (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ((hw q).1 hfix)
  have hn := geometricForm_pos Q.cs q hq
  have hz : bf Q q q = 0 := by
    calc
      bf Q q q = bf Q (s • lam Q a) q := congrArg (fun x => bf Q x q) hs.symm
      _ = 0 := by simpa only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul] using
        (show s * bf Q (lam Q a) q = 0 by rw [hperp,mul_zero])
  exact hn.ne' hz

theorem old_witness_of_opposition (F : Refl) (L : Finset Q.B) (z w : Q.G) (hL : L.card+1 = Fintype.card Q.B)
    (hw : ReversesRoots Q w) {a : Q.B →₀ ℝ} (ha : a ∈ sheetRoots Q F L z)
    (hl : grp Q w (lam Q a) = -lam Q a) (hq : grp Q w (qv Q L z) = qv Q L z) :
    ∃ r, IsPosRoot Q r ∧ bf Q r (lam Q a) = 0 ∧ bf Q r (qv Q L z) < 0 := by
  classical
  obtain ⟨hap,_,hperp⟩ := Finset.mem_filter.mp ha
  exact negative_perpendicular_of_opposition Q w _ _ hw hl hq
    (flat_witness Q hap (qv_ne_zero Q L z hL) hperp)

theorem colour_completeness_of_minusOne (F : Refl) (hm : HasMinusOne Q) (x : Q.B →₀ ℝ)
    (hx : ∀ a, InA Q F a → bf Q a x = 0) : cKb Q F x = -x := by
  let d := match F with | Refl.S => true | Refl.SR => false
  let k := Q.chi.prod d
  let U := LinearMap.ker (grp Q k + LinearMap.id)
  obtain ⟨m,hm⟩ := hm
  have hfix (y : Q.B →₀ ℝ) (hy : y ∈ U) : grp Q (m*k) y = y := by
    have he : grp Q k y + y = 0 := hy
    rw [group_mul,hm,add_eq_zero_iff_eq_neg.mp he,neg_neg]
  have he := fixer_of_perpendicular Q U (m*k) hfix x (fun r hr hh => hx r ⟨hr,fun i hi => hh _ (by
    change grp Q k (simpleRoot i) + simpleRoot i = 0
    have hc : Q.chi.colour i = d := by
      cases F <;> cases h : Q.chi.colour i <;> simp_all [d,cK,InJ]
    change grp Q (Q.chi.prod d) (simpleRoot i) + simpleRoot i = 0
    rw [←hc,own_colour_neg,neg_add_cancel])⟩)
  rw [group_mul,hm] at he
  exact neg_eq_iff_eq_neg.mp he

set_option maxHeartbeats 1200000 in
theorem nonempty_colour_of_minusOne {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hL : L.card+1 = Fintype.card Q.B) (hm : HasMinusOne Q) :
    ∃ r, InA Q F r := by
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨a,b',μ,hP,_⟩
  · have hc : Fintype.card Q.B ≤ 1 := Fintype.card_le_one_iff.mpr (fun j k => (hi j).trans (hi k).symm)
    have he : L = ∅ := Finset.card_eq_zero.mp (by omega)
    have hu : u = 1 := by simpa [he,parabolic] using hs.1.2.1
    exfalso
    apply hs.2.1.2
    intro x hx
    have hd : dlin Q 1 x = x := by change Finsupp.mapDomain id x = x; exact Finsupp.mapDomain_id
    rw [pLin,LinearMap.comp_apply,hd,hu,one_apply,neg_one_smul] at hx
    ext i
    have e := congrArg (fun v : Q.B →₀ ℝ => v i) hx
    change x i = -x i at e
    change x i = 0
    linarith
  · by_contra h
    let d : Bool := match F with | Refl.S => true | Refl.SR => false
    obtain ⟨v,_,hv,hfix⟩ := plane_fixed_vector Q hP d
    have hh := colour_completeness_of_minusOne Q F hm v (fun r hr => (h ⟨r,hr⟩).elim)
    have he : cKb Q F v = col Q d v := by cases F <;> rfl
    rw [he,hfix] at hh
    apply hv
    ext i
    have e := congrArg (fun y : Q.B →₀ ℝ => y i) hh
    change v i = -v i at e
    change v i = 0
    linarith

theorem old_witness_of_frame (F : Refl) (L : Finset Q.B) (z u : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hL : L.card+1 = Fintype.card Q.B)
    (heq : ∀ x, grp Q (longest Q.cs Set.univ) x = grp Q (vpr Q u z) x)
    {a : Q.B →₀ ℝ} (ha : a ∈ sheetRoots Q F L z) :
    ∃ r, IsPosRoot Q r ∧ bf Q r (lam Q a) = 0 ∧ bf Q r (qv Q L z) < 0 := by
  classical
  apply old_witness_of_opposition Q F L z _ hL (longest_reverses Q) ha
  · rw [heq,vpr,group_mul,group_mul]
    have hinv := geometricForm_geometricRepresentation Q.cs z (lam Q a) (qv Q L z)
    change bf Q (grp Q z (lam Q a)) (grp Q z (grp Q z⁻¹ (eL Q L))) = _ at hinv
    rw [grp_inv_apply] at hinv
    have hperp : bf Q (lam Q a) (qv Q L z) = 0 := (Finset.mem_filter.mp ha).2.2
    rw [(minus_iff_perp Q u L hn hu hL _).2 (hinv.trans hperp),map_neg]
    exact congrArg Neg.neg (geometricRepresentation_inv_apply_apply Q.cs z _)
  · rw [heq,vpr,group_mul,group_mul,qv,grp_inv_apply,point_parabolic Q L (eL_mem Q L) hn.2.1]

theorem exists_block_atom {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) : ∃ A, {A} ∈ Ublk Q F u 1 L b := by
  classical
  obtain ⟨_,_,_,ho,hm,_,hz,_,σ,hσ,hnew⟩ := hs
  by_cases hn : σ.Nonempty
  · obtain ⟨A,hA⟩ := hn
    exact ⟨A,U04Aux.block_down Q F u L b hσ (Finset.singleton_subset_iff.mpr hA)⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    subst σ
    let b' := (cw Q)⁻¹
    have hk : kap Q L b' ≤ Q.cs.length (1 : Q.G) := Nat.sInf_le
      ⟨1,(parabolic Q.cs ↑L).one_mem,by simp [b']⟩
    have hb : tb b' < tb b := by
      apply ho.2
      rw [Q.cs.length_one] at hk
      have hlen : Q.cs.length z ≠ 0 := fun h => hz (Q.cs.length_eq_zero_iff.mp h)
      have hmin := hm.2
      omega
    exfalso
    apply hnew
    exact Finset.mem_filter.mpr ⟨hσ, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσ).1,
      b',hb,1,(parabolic Q.cs ↑L).one_mem,by simp [InSheet]⟩⟩

theorem sheetRoots_nonempty_of_colour {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u = 1) (hL : L.card+1 = Fintype.card Q.B)
    (hex : ∃ a, InA Q F a) : (sheetRoots Q F L z).Nonempty := by
  classical
  obtain ⟨f,hf⟩ := exists_block_atom Q hs
  have hcore := hs.2.2.2.2.2.1
  have hm := hs.2.2.2.2.1
  by_cases hfix : IsFFixed Q f
  · obtain ⟨g,hg,hg'⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨a,ha,_⟩ := (frames_iff Q F u b g z L hg hcore hs.1 hm hu hL f).1 ⟨hfix,hf,hg'⟩
    exact ⟨a,ha⟩
  · obtain ⟨a,ha⟩ := hex
    exact ⟨a,(frames_of_moved Q hs.1 hm hcore hL hf hfix a).2 ha⟩

theorem cases_of_frame (hne : ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
      (tb : Q.G → ℕ) (b z : Q.G), InScopeV Q F u L tb b z → u*u = 1 →
      L.card+1 = Fintype.card Q.B → (sheetRoots Q F L z).Nonempty)
    (hopp : ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
      (tb : Q.G → ℕ) (b z : Q.G), InScopeV Q F u L tb b z → u*u = 1 →
      L.card+1 = Fintype.card Q.B → (sheetRoots Q F L z).card = 1 →
      ∀ x, grp Q (longest Q.cs Set.univ) x = grp Q (vpr Q u z) x) :
    HXLD3.LD3A := by
  classical
  intro Q F u L tb b z hs hu hL g hg
  apply cases_of_roots Q F u b g z L tb hg hs hu hL (hne Q F u L tb b z hs hu hL)
  intro a ha
  apply old_witness_of_frame Q F L z u hs.1 hu hL (hopp Q F u L tb b z hs hu hL (by simp [ha]))
  rw [ha]; exact Finset.mem_singleton_self _

theorem unit_of_colour_and_opposition
    (hcolour : ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
      (tb : Q.G → ℕ) (b z : Q.G), InScopeV Q F u L tb b z → u*u = 1 →
      L.card+1 = Fintype.card Q.B → ¬HasMinusOne Q → ∃ r, InA Q F r)
    (hopp : ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
      (tb : Q.G → ℕ) (b z : Q.G), InScopeV Q F u L tb b z → u*u = 1 →
      L.card+1 = Fintype.card Q.B → (sheetRoots Q F L z).card = 1 →
      ∀ x, grp Q (longest Q.cs Set.univ) x = grp Q (vpr Q u z) x) :
    HXLD3.LD3A := by
  apply cases_of_frame _ hopp
  intro Q F u L tb b z hs hu hL
  apply sheetRoots_nonempty_of_colour Q hs hu hL
  by_cases hm : HasMinusOne Q
  · exact nonempty_colour_of_minusOne Q hs hL hm
  · exact hcolour Q F u L tb b z hs hu hL hm

theorem reverse_chamber_on_plane {A B r : Q.B →₀ ℝ} {t c : Q.G}
    (hd : ∀ i, 0 < bf Q (A+B) (simpleRoot i)) (hr : IsPosRoot Q r)
    (hcA : grp Q c A = -A) (hcr : grp Q c r = r) (htr : grp Q t r = -r)
    (htp : InPlane Q A B (grp Q (t*c) (A+B)))
    (hv : ∃ v, InPlane Q A B v ∧ v ≠ 0 ∧ grp Q t v = v) :
    t*c = longest Q.cs Set.univ := by
  have hzero : bf Q r A = 0 := by
    have h := geometricForm_geometricRepresentation Q.cs c r A
    change bf Q (grp Q c r) (grp Q c A) = _ at h
    rw [hcr,hcA] at h
    simp only [bf,map_neg] at h ⊢; linarith
  have hpos : 0 < bf Q r B := by
    have h := positive_pair Q (A+B) hd r hr
    rw [pair_comm] at h
    simpa [bf,show F16.CoxeterMatrix.geometricForm Q.M r A = 0 from hzero] using h
  have axis (v : Q.B →₀ ℝ) (he : InPlane Q A B v) (ho : bf Q r v = 0) :
      ∃ x : ℝ, v = x • A := by
    obtain ⟨x,y,rfl⟩ := he
    simp only [bf,map_add,map_smul,smul_eq_mul] at ho
    change x * bf Q r A + y * bf Q r B = 0 at ho
    rw [hzero,mul_zero,zero_add] at ho
    have hy := (mul_eq_zero.mp ho).resolve_right hpos.ne'
    exact ⟨x,by simp [hy]⟩
  obtain ⟨v,hvP,hv0,hvfix⟩ := hv
  have htv := geometricForm_geometricRepresentation Q.cs t r v
  change bf Q (grp Q t r) (grp Q t v) = bf Q r v at htv
  rw [htr,hvfix] at htv
  have hrv : bf Q r v = 0 := by simp only [bf,map_neg,LinearMap.neg_apply] at htv ⊢; linarith
  obtain ⟨x,ex⟩ := axis v hvP hrv
  have hx : x ≠ 0 := by intro h; exact hv0 (by simp [ex,h])
  have htA : grp Q t A = A := by
    rw [ex,map_smul] at hvfix
    exact (smul_right_injective _ hx) hvfix
  let w := t*c
  have hwA : grp Q w A = -A := by rw [show w=t*c from rfl,group_mul,hcA,map_neg,htA]
  have hwr : grp Q w r = -r := by rw [show w=t*c from rfl,group_mul,hcr,htr]
  let p := A+B
  let v' := grp Q w p + p
  have vanish (y : Q.B →₀ ℝ) (hy : grp Q w y = -y) : bf Q y v' = 0 := by
    have e := geometricForm_geometricRepresentation Q.cs w y p
    change bf Q (grp Q w y) (grp Q w p) = bf Q y p at e
    rw [hy] at e
    change bf Q y (grp Q w p+p) = 0
    simp only [bf,map_neg,LinearMap.neg_apply,map_add] at e ⊢; linarith
  have vp : InPlane Q A B v' := by
    obtain ⟨s,k,he⟩ := htp
    refine ⟨s+1,k+1,?_⟩
    change grp Q (t*c) (A+B) + (A+B) = _
    rw [he]; module
  obtain ⟨y,ey⟩ := axis _ vp (vanish r hwr)
  have hnil : bf Q v' v' = 0 := by
    calc
      bf Q v' v' = bf Q (y • A) v' := congrArg (fun b => bf Q b v') ey
      _ = 0 := by simp [bf,show F16.CoxeterMatrix.geometricForm Q.M A v' = 0 from vanish A hwA]
  have heq : grp Q w p = -p := add_eq_zero_iff_eq_neg.mp (show v' = 0 from
    by by_contra hn; exact (geometricForm_pos Q.cs v' hn).ne' hnil)
  apply F9.Word.eq_longest_of_apply_neg Q.cs (x := p) _ heq
  intro i
  change 0 < bf Q (simpleRoot i) (A+B)
  rw [pair_comm]; exact hd i

theorem roots_opposition (F : Refl) {r : Q.B →₀ ℝ} (hr : InA Q F r) :
    grp Q (longest Q.cs Set.univ) r = -r := by
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨a,b,μ,hP,_⟩
  · have hp := positive_rank_one Q hi hr.1
    rw [hp]
    have hdom (j : Q.B) : 0 < bf Q (simpleRoot j) (simpleRoot i) := by
      rw [hi j]; simp [bf,geometricForm_simpleRoot_self]
    have hu := own_colour_neg Q i
    have he : Q.chi.prod (Q.chi.colour i) = longest Q.cs Set.univ :=
      F9.Word.eq_longest_of_apply_neg Q.cs hdom hu
    rwa [←he]
  · obtain ⟨n,_,_,hc⟩ := common_crossing Q F hr
    obtain ⟨i,hi,ei⟩ := hc r hr
    let v := prefixW Q n
    let t := v * Q.chi.prod (stepColour n) * v⁻¹
    have act (x : Q.B →₀ ℝ) : grp Q t x = grp Q v (col Q (stepColour n) (transported Q n x)) := by
      simp only [t,v,group_mul,transported,col]
    have htr : grp Q t r = -r := by
      rw [act,ei,←hi,show col Q (Q.chi.colour i) (simpleRoot i) = _ from own_colour_neg Q i,map_neg]
      rw [(untransport Q n).1 ei]
    have stab (x : Q.B →₀ ℝ) (hx : InPlane Q a b x) : InPlane Q a b (grp Q t x) := by
      rw [act]
      exact (plane_prefix Q hP n (plane_col Q hP _ (plane_prefix Q hP n hx).2)).1
    obtain ⟨x,hx,hn,hf⟩ := plane_fixed_vector Q hP (stepColour n)
    have hv : ∃ y, InPlane Q a b y ∧ y ≠ 0 ∧ grp Q t y = y := by
      refine ⟨grp Q v x,(plane_prefix Q hP n hx).1,?_,?_⟩
      · exact fun he => hn ((geometricRepresentation_apply_injective Q.cs v) (he.trans (map_zero _).symm))
      · rw [act]
        change grp Q v (col Q _ (grp Q v⁻¹ (grp Q v x))) = _
        rw [show grp Q v⁻¹ (grp Q v x) = x from geometricRepresentation_inv_apply_apply Q.cs _ _,hf]
    have hp : InPlane Q a b (a+b) := ⟨1,1,by simp⟩
    have dom (i : Q.B) : 0 < bf Q (a+b) (simpleRoot i) :=
      (pair_comm Q _ _) ▸ (F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) hP i)
    have swap {x : Q.B →₀ ℝ} : InPlane Q a b x → InPlane Q b a x := by
      rintro ⟨s,k,e⟩; exact ⟨k,s,e.trans (add_comm ..)⟩
    cases F with
    | S =>
      have eq := reverse_chamber_on_plane Q dom hr.1 hP.black_a (cKb_fixed Q .S hr) htr
        (show InPlane Q a b (grp Q (t*Q.chi.prod true) (a+b)) by
          rw [group_mul]; exact stab _ (plane_col Q hP _ hp)) hv
      rw [←eq,group_mul]
      exact (congrArg (grp Q t) (cKb_fixed Q .S hr)).trans htr
    | SR =>
      have hp' : InPlane Q b a (grp Q (t*Q.chi.prod false) (b+a)) := by
        rw [add_comm b a,group_mul]; exact swap (stab _ (plane_col Q hP _ hp))
      obtain ⟨y,hy,hne,hey⟩ := hv
      have eq := reverse_chamber_on_plane Q (by simpa [add_comm b a] using dom : ∀ i, 0 < bf Q (b+a) (simpleRoot i))
        hr.1 hP.white_b (cKb_fixed Q .SR hr) htr hp' ⟨y,swap hy,hne,hey⟩
      rw [←eq,group_mul]
      exact (congrArg (grp Q t) (cKb_fixed Q .SR hr)).trans htr

theorem N_point_action (F : Refl) (u : Q.G) (v : CPFVtx Q.B)
    (hv : v ∈ verts (cpf Q.cs Q.chi)) (hN : NLabel Q F v.root) :
    (pieceT Q (some F) u 1 v).pt = grp Q u v.pt := by
  rw [U09fAux.piece_action]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hv
  obtain ⟨i,hi,hr⟩ := hN
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _
    rw [F44.sx_eq Q.cs Q.chi _ hy, if_pos ⟨i,hi,hr⟩]; rfl
  | SR =>
    change (SRx Q.chi _).pt = _
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨i,hi,hr⟩]; rfl

theorem fixed_vector_of_atom_without_colour (F : Refl) (u : Q.G)
    (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (A : AtomOf (CPFVtx Q.B))
    (hA : A.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1)) (hsub : A.val ⊆ s)
    (hn : ¬ ∃ r, InA Q F r) :
    ∃ v : Q.B →₀ ℝ, grp Q u v = v ∧
      (∀ w : Q.G, (∀ y ∈ A.val, grp Q w y.pt = y.pt) → grp Q w v = v) ∧
      ∃ w : Q.G, grp Q w v ≠ v ∧ ∀ y ∈ s, y ∉ A.val → grp Q w y.pt = y.pt := by
  classical
  by_cases hfix : IsFFixed Q A
  · obtain ⟨hcpf,⟨x,hx⟩,hinv⟩ := atoms_spec _ _ _ hA
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hfix
    have hTx : pieceT Q (some F) u 1 x ∈ A.val := hinv ▸ Finset.mem_image_of_mem _ hx
    have hrx := Finset.mem_image_of_mem CPFVtx.root hx
    have hrt := Finset.mem_image_of_mem CPFVtx.root hTx
    rw [hr,Finset.mem_singleton] at hrx hrt
    have he := cpf_root_injOn _ _ _ hcpf _ hTx _ hx (hrt.trans hrx.symm)
    have hv := cpf_face_subset_verts Q.cs Q.chi _ hcpf hx
    have hN : NLabel Q F x.root := by
      by_contra hnot
      apply hn
      refine ⟨x.root,label_fixed Q F x.root hnot ((F44.Vert.mem_verts_cpf _ _ _).1 hv).1 ?_⟩
      have eq := (U09fAux.piece_root Q F u x).symm.trans (congrArg CPFVtx.root he)
      cases F <;> exact eq
    have hpoint := N_point_action Q F u x hv hN
    rw [he] at hpoint
    obtain ⟨w,hmove,hrest⟩ := U09fAux.separate Q s hs x (hsub hx)
    exact ⟨x.pt,hpoint.symm,fun g hg => hg x hx,w,hmove,
      fun y hy hnA => hrest y hy (fun e => hnA (e ▸ hx))⟩
  · obtain ⟨x,hx,y,hy,hxy,hu⟩ := U09fAux.movedPair Q F u A hA hfix
    obtain ⟨w,hmove,hrest⟩ := U09fAux.separate Q s hs x (hsub hx)
    refine ⟨x.pt-y.pt,hu,fun g hg => by rw [map_sub,hg x hx,hg y hy],w,?_,
      fun p hp hnA => hrest p hp (fun e => hnA (e ▸ hx))⟩
    rw [map_sub,hrest y (hsub hy) hxy.symm]
    exact fun he => hmove (sub_left_inj.mp he)

theorem colour_root_of_edge (F : Refl) (u : Q.G) (L : Finset Q.B)
    (hn : IsNF Q L u 1) (hL : L.card+1 = Fintype.card Q.B)
    (A B : AtomOf (CPFVtx Q.B)) (hne : A ≠ B) (he : {A,B} ∈ piece Q (some F) u 1) :
    ∃ r, InA Q F r := by
  classical
  by_contra hempty
  let Y := cpf Q.cs Q.chi
  let T := pieceT Q (some F) u 1
  change {A,B} ∈ orbitC Y T at he
  obtain ⟨hsub,hface⟩ := Finset.mem_filter.mp he
  have hat (C : AtomOf (CPFVtx Q.B)) (hC : C ∈ ({A,B} : Finset _)) : C.val ∈ atoms Y T := by
    obtain ⟨s,hs,e⟩ := Finset.mem_map.mp ((Finset.mem_powerset.mp hsub) hC)
    have e' := congrArg AtomOf.val e
    exact e' ▸ hs
  have hA := hat A (by simp)
  have hB := hat B (by simp)
  have hd := Finset.disjoint_left.mp (F43.atoms_disjoint Y T (cpf_isComplex _ _) hA hB
    (fun e => hne (by cases A; cases B; congr)))
  let s := A.val ∪ B.val
  have hs : s ∈ Y := by simpa [s] using hface
  obtain ⟨x,hux,hx,g,hgx,_⟩ := fixed_vector_of_atom_without_colour Q F u s hs A hA
    Finset.subset_union_left hempty
  obtain ⟨y,huy,_,w,hwy,hw⟩ := fixed_vector_of_atom_without_colour Q F u s hs B hB
    Finset.subset_union_right hempty
  have h0 : x ≠ 0 := by rintro rfl; exact hgx (map_zero _)
  obtain ⟨c,hc⟩ := U09fAux.fixed_multiple Q L u hn hL h0 hux huy
  have hstay := hx w (fun p hp => hw p (Finset.mem_union_left _ hp) (hd hp))
  apply hwy
  rw [hc,map_smul,hstay]

theorem colour_root_in_scope {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hL : L.card+1 = Fintype.card Q.B) :
    ∃ r, InA Q F r := by
  classical
  let K := piece Q (some F) u 1
  have hd : ((K.sup Finset.card : ℕ) : ℤ) - 1 = 1 := hs.2.2.1
  have hex : ∃ σ ∈ K, 1 < σ.card := by
    by_contra! h
    have hle : K.sup Finset.card ≤ 1 := Finset.sup_le h
    omega
  obtain ⟨σ,hσ,hh⟩ := hex
  obtain ⟨A,hA,B,hB,hne⟩ := Finset.one_lt_card.mp hh
  exact colour_root_of_edge Q F u L hs.1 hL A B hne ((U04Aux.piece_complex Q F u 1).2 _ hσ _
    (Finset.insert_subset hA (Finset.singleton_subset_iff.mpr hB)))

theorem involution_fix_of_perp_minus (u : Q.G) (hu : u*u=1) (r : Q.B →₀ ℝ)
    (hr : ∀ x, grp Q u x = -x → bf Q r x = 0) : grp Q u r = r := by
  have h (x : Q.B →₀ ℝ) : grp Q u (grp Q u x) = x := by rw [←group_mul,hu,one_apply]
  have hneg : grp Q u (r-grp Q u r) = -(r-grp Q u r) := by rw [map_sub,h,neg_sub]
  have h0 := hr _ hneg
  have e := geometricForm_geometricRepresentation Q.cs u r (r-grp Q u r)
  change bf Q (grp Q u r) (grp Q u (r-grp Q u r)) = bf Q r (r-grp Q u r) at e
  rw [hneg,h0] at e
  have hz : bf Q (r-grp Q u r) (r-grp Q u r) = 0 := by
    simp only [bf,map_neg,neg_eq_zero] at e
    simp only [bf,map_sub,LinearMap.sub_apply] at h0 e ⊢
    linarith
  exact (sub_eq_zero.mp (show r-grp Q u r = 0 from by
    by_contra! hne; exact (geometricForm_pos Q.cs _ hne).ne' hz)).symm

theorem minusOne_of_perp_root (u : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hu : u*u=1) (hL : L.card+1 = Fintype.card Q.B) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs)
    (ho : ∀ x, grp Q u x = -x → bf Q r x = 0) : HasMinusOne Q := by
  have hfix := involution_fix_of_perp_minus Q u hu r ho
  obtain ⟨w,j,he⟩ := hr
  let t := w * Q.cs.simple j * w⁻¹
  have ht (v : Q.B →₀ ℝ) : grp Q t v = v - (2*bf Q r v) • r := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple j*w⁻¹) v = _
    rw [geometricRepresentation_conj_apply,he]; rfl
  have hnorm : bf Q r r = 1 := he ▸ geometricForm_root_self Q.cs w j
  have htr : grp Q t r = -r := by rw [ht,hnorm,mul_one,two_smul]; abel
  refine ⟨t*u,?_⟩
  intro x
  have h2 : grp Q u (grp Q u x) = x := by rw [←group_mul,hu,one_apply]
  have hp : grp Q u (x+grp Q u x) = x+grp Q u x := by rw [map_add,h2,add_comm]
  have hm : grp Q u (x-grp Q u x) = -(x-grp Q u x) := by rw [map_sub,h2,neg_sub]
  obtain ⟨a,ha⟩ := U09fAux.fixed_multiple Q L u hn hL (root_ne_zero' Q ⟨w,j,he⟩) hfix hp
  have ep : grp Q t (x+grp Q u x) = -(x+grp Q u x) := by rw [ha,map_smul,htr,smul_neg]
  have em : grp Q t (x-grp Q u x) = x-grp Q u x := by rw [ht,ho _ hm,mul_zero,zero_smul,sub_zero]
  rw [group_mul]
  rw [map_add] at ep
  rw [map_sub] at em
  ext i
  have ep' := congrArg (fun y : Q.B →₀ ℝ => y i) ep
  have em' := congrArg (fun y : Q.B →₀ ℝ => y i) em
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.neg_apply] at ep' em' ⊢
  linarith

theorem generic_perp (U : Submodule ℝ (Q.B →₀ ℝ)) :
    ∃ x ∈ U, ∀ r ∈ roots Q.cs, bf Q r x = 0 → ∀ y ∈ U, bf Q r y = 0 := by
  obtain ⟨x,hx,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  refine ⟨x,hx,?_⟩
  intro r hr h0 y hy
  obtain ⟨w,j,he⟩ := hr
  let t := w * Q.cs.simple j * w⁻¹
  have ht (v : Q.B →₀ ℝ) : grp Q t v = v - (2*bf Q r v) • r := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple j*w⁻¹) v = _
    rw [geometricRepresentation_conj_apply,he]; rfl
  have hfix := hgen t ⟨w,j,rfl⟩ (by change grp Q t x = x; rw [ht,h0]; simp) y hy
  change grp Q t y = y at hfix
  rw [ht,sub_eq_self] at hfix
  have hm := (smul_eq_zero.mp hfix).resolve_right (root_ne_zero' Q ⟨w,j,he⟩)
  linarith

theorem conjugate_longest_of_corank (u : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hu : u*u=1) (hL : L.card+1 = Fintype.card Q.B) (hnot : ¬HasMinusOne Q) :
    ∃ g : Q.G, g*u*g⁻¹ = longest Q.cs Set.univ := by
  let U := LinearMap.ker (grp Q u + LinearMap.id)
  obtain ⟨x,hx,hgen⟩ := generic_perp Q U
  have hux : grp Q u x = -x := add_eq_zero_iff_eq_neg.mp hx
  obtain ⟨g,hg⟩ := F8.exists_mem_closedChamber Q.cs x
  have hopen : grp Q g x ∈ F9.openChamber Q.M := by
    intro i
    refine lt_of_le_of_ne (hg i) ?_
    intro he
    let r := grp Q g⁻¹ (simpleRoot i)
    have hr : r ∈ roots Q.cs := ⟨g⁻¹,i,rfl⟩
    have e := geometricForm_geometricRepresentation Q.cs g r x
    change bf Q (grp Q g (grp Q g⁻¹ (simpleRoot i))) (grp Q g x) = bf Q r x at e
    rw [grp_inv_apply] at e
    have hz : bf Q r x = 0 := e.symm.trans he.symm
    apply hnot (minusOne_of_perp_root Q u L hn hu hL r hr ?_)
    intro y hy
    exact hgen r hr hz y (add_eq_zero_iff_eq_neg.mpr hy)
  refine ⟨g,F9.Word.eq_longest_of_apply_neg Q.cs hopen ?_⟩
  change grp Q (g*u*g⁻¹) (grp Q g x) = _
  rw [group_mul,show grp Q g⁻¹ (grp Q g x) = x from geometricRepresentation_inv_apply_apply Q.cs _ _,
    group_mul,hux,map_neg]

theorem frame_minus_iff (u z : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hu : u*u=1) (hL : L.card+1 = Fintype.card Q.B) (x : Q.B →₀ ℝ) :
    grp Q (vpr Q u z) x = -x ↔ bf Q x (qv Q L z) = 0 := by
  have inv := geometricForm_geometricRepresentation Q.cs z x (qv Q L z)
  change bf Q (grp Q z x) (grp Q z (grp Q z⁻¹ (eL Q L))) = bf Q x (qv Q L z) at inv
  rw [grp_inv_apply] at inv
  rw [←inv,←minus_iff_perp Q u L hn hu hL,vpr,group_mul,group_mul]
  constructor
  · intro hh
    have e := congrArg (grp Q z) hh
    simpa only [grp_inv_apply,map_neg] using e
  · intro hh
    rw [hh,map_neg,show grp Q z⁻¹ (grp Q z x) = x from geometricRepresentation_inv_apply_apply Q.cs _ _]

theorem frame_fixed_multiple (u z : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hL : L.card+1 = Fintype.card Q.B) {x y : Q.B →₀ ℝ} (hx : x ≠ 0)
    (h1 : grp Q (vpr Q u z) x = x) (h2 : grp Q (vpr Q u z) y = y) :
    ∃ t : ℝ, y = t • x := by
  have fix (a : Q.B →₀ ℝ) (h : grp Q (vpr Q u z) a = a) : grp Q u (grp Q z a) = grp Q z a := by
    rw [vpr,group_mul,group_mul] at h
    simpa only [grp_inv_apply] using congrArg (grp Q z) h
  have hi := geometricRepresentation_apply_injective Q.cs z
  obtain ⟨c,hc⟩ := U09fAux.fixed_multiple Q L u hn hL
    (show grp Q z x ≠ 0 from fun h => hx (hi (h.trans (map_zero _).symm))) (fix x h1) (fix y h2)
  exact ⟨c,hi (by rw [map_smul]; exact hc)⟩

theorem equal_actions_of_colour_negated (F : Refl) (u z : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hu : u*u=1) (hL : L.card+1 = Fintype.card Q.B) (hnot : ¬HasMinusOne Q)
    (hq : ∀ i, InJ Q F i → bf Q (qv Q L z) (simpleRoot i) = 0)
    (hopp : ∀ i, InJ Q F i → grp Q (longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot i) :
    ∀ x, grp Q (longest Q.cs Set.univ) x = grp Q (vpr Q u z) x := by
  let w := longest Q.cs Set.univ
  let v := vpr Q u z
  let U := Submodule.span ℝ ((simpleRoot : Q.B → Q.B →₀ ℝ) '' {i | InJ Q F i})
  have hvu (x : Q.B →₀ ℝ) (hx : x ∈ U) : grp Q (v*w) x = x := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,hi,rfl⟩
      rw [group_mul,hopp i hi,map_neg, (frame_minus_iff Q u z L hn hu hL _).2
        ((pair_comm Q _ _).trans (hq i hi)),neg_neg]
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add,hx,hy]
    · intro s x _ hx; rw [map_smul,hx]
  have hmem (i : Q.B) (hi : InJ Q F i) : simpleRoot i ∈ U :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  have hf (d : Q.B →₀ ℝ) (hd : grp Q w d = d) : grp Q v d = d := by
    have hf' := fixer_of_perpendicular Q U (v*w) hvu d (fun r hr hh => by
      let F' := match F with | Refl.S => Refl.SR | Refl.SR => Refl.S
      have hs : InA Q F' r := ⟨hr,fun i hi => hh _ (hmem i (by
        cases F <;> cases hc : Q.chi.colour i <;> simp_all [F',InJ]))⟩
      have hr' : grp Q w r = -r := roots_opposition Q F' hs
      have e := geometricForm_geometricRepresentation Q.cs w r d
      change bf Q (grp Q w r) (grp Q w d) = bf Q r d at e
      rw [hr',hd] at e
      simp only [bf,map_neg,LinearMap.neg_apply] at e ⊢
      linarith)
    rwa [group_mul,hd] at hf'
  obtain ⟨g,hg⟩ := conjugate_longest_of_corank Q u L hn hu hL hnot
  let d := grp Q g (eL Q L)
  have hd0 : d ≠ 0 := fun h => eL_ne_zero Q L hL (geometricRepresentation_apply_injective Q.cs g
    (h.trans (map_zero _).symm))
  have hdw : grp Q w d = d := by
    change grp Q (longest Q.cs _) (grp Q g (eL Q L)) = _
    rw [←hg,group_mul,show grp Q g⁻¹ (grp Q g (eL Q L)) = _ from geometricRepresentation_inv_apply_apply Q.cs _ _,
      group_mul,point_parabolic Q L (eL_mem Q L) hn.2.1]
  have hdv := hf d hdw
  have conj_sq (k : Q.G) : (k*u*k⁻¹)*(k*u*k⁻¹) = 1 := by
    calc
      _ = k*(u*u)*k⁻¹ := by group
      _ = 1 := by simp [hu]
  have hw2 : w*w = 1 := by simpa only [hg] using conj_sq g
  have hv2 : v*v = 1 := by simpa only [v,vpr,inv_inv] using conj_sq z⁻¹
  intro x
  let y := grp Q w x - grp Q v x
  have hplus (s : Q.G) (h2 : s*s=1) : grp Q s (x+grp Q s x) = x+grp Q s x := by
    rw [map_add,←group_mul,h2,U09b3Aux.one_apply,add_comm]
  have hfy : grp Q v y = y := by
    have ey : y = (x+grp Q w x) - (x+grp Q v x) := by dsimp [y]; abel
    rw [ey,map_sub,hf _ (hplus w hw2),hplus v hv2]
  obtain ⟨s,es⟩ := frame_fixed_multiple Q u z L hn hL hd0 hdv hfy
  have same (g' : Q.G) (hg' : grp Q g' d = d) : bf Q (grp Q g' x) d = bf Q x d := by
    have h := geometricForm_geometricRepresentation Q.cs g' x d
    change bf Q (grp Q g' x) (grp Q g' d) = _ at h
    rwa [hg'] at h
  have hy : bf Q y d = 0 := by
    change bf Q (grp Q w x-grp Q v x) d = _
    simp only [bf,map_sub,LinearMap.sub_apply]
    exact sub_eq_zero.mpr ((same w hdw).trans (same v hdv).symm)
  rw [es] at hy
  change (F16.CoxeterMatrix.geometricForm Q.M (s • d)) d = 0 at hy
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul] at hy
  have h0 := (mul_eq_zero.mp hy).resolve_right (geometricForm_pos Q.cs d hd0).ne'
  exact sub_eq_zero.mp (show y = 0 by rw [es,h0,zero_smul])

theorem pair_inv (g : Q.G) (x y : Q.B →₀ ℝ) :
    bf Q (grp Q g⁻¹ x) y = bf Q x (grp Q g y) := by
  have h := geometricForm_geometricRepresentation Q.cs g (grp Q g⁻¹ x) y
  change bf Q (grp Q g (grp Q g⁻¹ x)) (grp Q g y) = _ at h
  rw [grp_inv_apply] at h
  exact h.symm

theorem orient_stabilizer (l : Q.B →₀ ℝ) :
    ∃ g : Q.G, grp Q g l ∈ F8.closedChamber Q.M ∧
      ∀ i, bf Q (simpleRoot i) (grp Q g l) = 0 → IsPosRoot Q (grp Q g⁻¹ (simpleRoot i)) := by
  classical
  letI := Fintype.ofFinite Q.G
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs l
  obtain ⟨s⟩ := sweep_exists Q
  let p := s.v 0
  let P := Finset.univ.filter fun g : Q.G => grp Q g l = grp Q w l
  have hP : w ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image P (fun g => bf Q p (grp Q g p)) ⟨w,hP⟩
  have hgl : grp Q g l = grp Q w l := (Finset.mem_filter.mp hg).2
  refine ⟨g,hgl.symm ▸ hw,?_⟩
  intro i hi
  have hs : grp Q (Q.cs.simple i) (grp Q g l) = grp Q g l :=
    (simple_fix Q i _).2 ((pair_comm Q _ _).trans hi)
  have hin : Q.cs.simple i * g ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [group_mul,hs,hgl]⟩
  have hle := hmax _ hin
  change bf Q p (grp Q (Q.cs.simple i*g) (s.v 0)) ≤ bf Q p (grp Q g (s.v 0)) at hle
  rw [group_mul,grp,geometricRepresentation_simple_apply] at hle
  change bf Q p (grp Q g p - (2*bf Q (simpleRoot i) (grp Q g p)) • simpleRoot i) ≤ bf Q p (grp Q g p) at hle
  simp only [bf,map_sub,map_smul,smul_eq_mul] at hle
  have hp : 0 < bf Q p (simpleRoot i) := s.initial i
  have hnn : 0 ≤ bf Q (simpleRoot i) (grp Q g p) := by
    unfold bf at hp ⊢
    by_contra! h
    linarith [mul_neg_of_neg_of_pos (show 2*((F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot i)) (grp Q g p) < 0 by linarith) hp]
  let r := grp Q g⁻¹ (simpleRoot i)
  have hr : r ∈ roots Q.cs := ⟨g⁻¹,i,rfl⟩
  refine ⟨hr,(sign_root Q hr).resolve_right ?_⟩
  intro hn
  have hneg : IsPosRoot Q (-r) := ⟨(neg_mem_roots_iff _ _).mpr hr,fun j => neg_nonneg.mpr (hn j)⟩
  have hh := positive_pair Q p s.initial _ hneg
  rw [pair_comm] at hh
  have hh' : bf Q r p < 0 := by simpa [bf] using hh
  exact hnn.not_gt ((pair_inv Q g (simpleRoot i) p) ▸ hh')

theorem layer_support {l : Q.B →₀ ℝ} {g : Q.G} (hd : grp Q g l ∈ F8.closedChamber Q.M)
    {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) (ho : bf Q r l = 0)
    (i : Q.B) (hne : grp Q g r i ≠ 0) : bf Q (simpleRoot i) (grp Q g l) = 0 := by
  have he := geometricForm_geometricRepresentation Q.cs g l r
  change bf Q (grp Q g l) (grp Q g r) = bf Q l r at he
  rw [pair_comm Q l r,ho,expand_pair] at he
  have hp (j : Q.B) : 0 ≤ bf Q (grp Q g l) (simpleRoot j) := (pair_comm Q (simpleRoot j) _) ▸ hd j
  rcases sign_root Q (geometricRepresentation_mem_roots Q.cs g hr) with hpos|hneg
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hpos j) (hp j))).1 he
    rw [pair_comm]
    exact (mul_eq_zero.mp (hall i (Finset.mem_univ _))).resolve_left hne
  · have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j) (hp j))).1 he
    rw [pair_comm]
    exact (mul_eq_zero.mp (hall i (Finset.mem_univ _))).resolve_left hne

theorem expand_frame (g : Q.G) (r : Q.B →₀ ℝ) :
    r = ∑ i : Q.B, (grp Q g r i) • grp Q g⁻¹ (simpleRoot i) := by
  have e : ∑ i : Q.B, (grp Q g r i) • (simpleRoot i : Q.B →₀ ℝ) = grp Q g r :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr _
  simpa only [map_sum,map_smul,grp,geometricRepresentation_inv_apply_apply] using
    (congrArg (grp Q g⁻¹) e.symm)

theorem oriented_positive {g : Q.G} {l : Q.B →₀ ℝ} (hd : grp Q g l ∈ F8.closedChamber Q.M)
    (hb : ∀ i, bf Q (simpleRoot i) (grp Q g l) = 0 → IsPosRoot Q (grp Q g⁻¹ (simpleRoot i)))
    {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (ho : bf Q r l = 0) :
    IsPosRoot Q (grp Q g r) := by
  have hg := geometricRepresentation_mem_roots Q.cs g hr.1
  refine ⟨hg,(sign_root Q hg).resolve_right ?_⟩
  intro hneg
  apply root_ne_zero' Q hr.1
  ext j
  apply le_antisymm _ (hr.2 j)
  have e := congrArg (Finsupp.lapply (R := ℝ) j) (expand_frame Q g r)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  change r j = ∑ i : Q.B, grp Q g r i * grp Q g⁻¹ (simpleRoot i) j at e
  rw [e]
  apply Finset.sum_nonpos
  intro i _
  by_cases h : grp Q g r i = 0
  · simp [h]
  · exact mul_nonpos_of_nonpos_of_nonneg (hneg i) ((hb _ (layer_support Q hd hr.1 ho i h)).2 j)

theorem face_flat (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (p : Q.B →₀ ℝ)
    (hp : ∀ r, IsPosRoot Q r → (∀ a ∈ T, bf Q r (lam Q a) = 0) → bf Q r p = 0) :
    p ∈ Submodule.span ℝ (lam Q '' (T : Set (Q.B →₀ ℝ))) := by
  classical
  obtain ⟨_,w,hw⟩ := F72.full_face_fix Q.cs Q.irr Q.chi T hT
  let U := Submodule.span ℝ (lam Q '' (T : Set (Q.B →₀ ℝ)))
  let R := Submodule.span ℝ (xv Q.chi '' (T : Set (Q.B →₀ ℝ)))
  have mem (x : Q.B →₀ ℝ) : grp Q (cw Q) x ∈ U ↔ x ∈ R := by
    have hRU (y : Q.B →₀ ℝ) (hy : y ∈ R) : grp Q (cw Q) y ∈ U := by
      apply Submodule.span_induction (p := fun q _ => grp Q (cw Q) q ∈ U) _ _ _ _ hy
      · rintro _ ⟨a,ha,rfl⟩
        exact Submodule.subset_span ⟨a,ha,rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact U.add_mem ha hb
      · intro c a _ ha; rw [map_smul]; exact U.smul_mem c ha
    have hUR (y : Q.B →₀ ℝ) (hy : y ∈ U) : grp Q (cw Q) y ∈ R := by
      apply Submodule.span_induction (p := fun q _ => grp Q (cw Q) q ∈ R) _ _ _ _ hy
      · rintro _ ⟨a,ha,rfl⟩
        rw [lam,undo_white]
        exact Submodule.subset_span ⟨a,ha,rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact R.add_mem ha hb
      · intro c a _ ha; rw [map_smul]; exact R.smul_mem c ha
    exact ⟨fun h => by simpa only [undo_white] using hUR _ h,hRU x⟩
  have fix (x : Q.B →₀ ℝ) : grp Q (cw Q*w*cw Q) x = x ↔ x ∈ U := by
    have hk : grp Q w (grp Q (cw Q) x) = grp Q (cw Q) x ↔ grp Q (cw Q) x ∈ R := by
      change _ ↔ _ ∈ Submodule.span ℝ _
      rw [←hw]; simp [LinearMap.mem_ker,grp,sub_eq_zero]
    have hm : grp Q (cw Q) x ∈ R ↔ x ∈ U := by simpa only [undo_white] using (mem (grp Q (cw Q) x)).symm
    rw [← hm,←hk,group_mul,group_mul]
    constructor
    · intro he; simpa only [undo_white] using congrArg (grp Q (cw Q)) he
    · intro he; rw [he,undo_white]
  apply (fix p).1
  exact fixer_of_perpendicular Q U _ (fun x hx => (fix x).2 hx) p
    (fun r hr hh => hp r hr (fun a ha => hh _ (Submodule.subset_span ⟨a,ha,rfl⟩)))

theorem longest_simple_opp (i : Q.B) :
    grp Q (longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot (opp Q.cs Set.univ i) := by
  exact F59.BaseApi.longest_simpleRoot Q.cs Set.univ trivial

theorem compatible_neg_simple (i : Q.B) {a : Q.B →₀ ℝ} (ha : IsPosRoot Q a) (hz : a i = 0) :
    {a,-simpleRoot i} ∈ gammaC Q.chi := by
  classical
  have hap : a ∈ aPos Q.cs := (mem_aPos _ _).2 (.inl ha)
  have hn := F44.Vert.neg_simpleRoot_mem_aPos Q.cs i
  have hcompat : Compat Q.chi (-simpleRoot i) a := ⟨0,i,rfl,hz⟩
  have hsymm : Compat Q.chi a (-simpleRoot i) := by
    by_cases e : a = -simpleRoot i
    · simpa [e] using hcompat
    · exact (F44.Bridge.compat_symm Q.cs Q.irr Q.chi hap hn e).2 hcompat
  apply (F44.Bridge.mem_gammaC_iff _ _).2
  refine ⟨Finset.insert_subset hap (Finset.singleton_subset_iff.mpr hn),?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | contradiction | assumption

theorem lam_negative_simple (i : Q.B) :
    lam Q (-simpleRoot i) = ((if Q.chi.colour i then -1 else 1 : ℝ)/2) • omegaV Q i := by
  apply pair_ext
  intro j
  rw [lam_pair]
  change _ = (F16.CoxeterMatrix.geometricForm Q.M (_ • _)) _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change _ = _ * bf Q (omegaV Q i) (simpleRoot j)
  rw [omegaV_spec Q i (omega_exists Q i) j]
  by_cases h : j=i
  · subst j; cases hc : Q.chi.colour i <;> norm_num [hc,simpleRoot]
  · simp [simpleRoot,Finsupp.single_apply,h,Ne.symm h]

theorem frame_constituent_zero {l : Q.B →₀ ℝ} {g : Q.G} (hd : grp Q g l ∈ F8.closedChamber Q.M)
    (hb : ∀ i, bf Q (simpleRoot i) (grp Q g l) = 0 → IsPosRoot Q (grp Q g⁻¹ (simpleRoot i)))
    (q : Q.B →₀ ℝ) (hq : ∀ r, IsPosRoot Q r → bf Q r l = 0 → 0 ≤ bf Q q r)
    {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (ho : bf Q r l = 0) (hz : bf Q q r = 0)
    {i : Q.B} (hi : grp Q g r i ≠ 0) : bf Q q (grp Q g⁻¹ (simpleRoot i)) = 0 := by
  have hg := (oriented_positive Q hd hb hr ho).2
  have hs : ∑ j : Q.B, (grp Q g r j)*bf Q q (grp Q g⁻¹ (simpleRoot j)) = bf Q q r := by
    simpa only [bf,map_sum,map_smul,smul_eq_mul] using congrArg (bf Q q) (expand_frame Q g r).symm
  have nn (j : Q.B) (_ : j ∈ Finset.univ) : 0 ≤ grp Q g r j * bf Q q (grp Q g⁻¹ (simpleRoot j)) := by
    by_cases he : grp Q g r j = 0
    · simp [he]
    · have he' := layer_support Q hd hr.1 ho j he
      exact mul_nonneg (hg j) (hq _ (hb _ he') ((pair_inv Q g _ _).trans he'))
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).1 (hs.trans hz) i (Finset.mem_univ _))).resolve_left hi

theorem simple_facet {a q : Q.B →₀ ℝ} {j : Q.B} (ha : IsPosRoot Q a) (haj : a j = 0)
    (hq : ∀ r, IsPosRoot Q r → bf Q r (lam Q a) = 0 → 0 ≤ bf Q q r)
    (hj : 0 < bf Q q (simpleRoot j)) {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    (hrl : bf Q r (lam Q a) = 0) (hrq : bf Q q r = 0) : r j = 0 := by
  classical
  let l := lam Q a
  obtain ⟨g,hg,hb⟩ := orient_stabilizer Q l
  have hal : bf Q (simpleRoot j) l = 0 := by rw [pair_comm]; dsimp [l]; rw [lam_pair,haj]; ring
  have hjpos : IsPosRoot Q (simpleRoot j) := ⟨simpleRoot_mem_roots _ _,fun i => by
    simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num⟩
  have hx : ∃ i : Q.B, grp Q g (simpleRoot j) i ≠ 0 ∧ bf Q q (grp Q g⁻¹ (simpleRoot i)) ≠ 0 := by
    by_contra! h
    have hh := congrArg (bf Q q) (expand_frame Q g (simpleRoot j))
    simp only [bf,map_sum,map_smul,smul_eq_mul] at hh
    apply hj.ne'
    refine hh.trans (Finset.sum_eq_zero (fun i _ => ?_))
    by_cases e : grp Q g (simpleRoot j) i = 0
    · rw [e,zero_mul]
    · exact mul_eq_zero.mpr (.inr (h i e))
  obtain ⟨i,hi,hqi⟩ := hx
  let β := grp Q g⁻¹ (simpleRoot i)
  have hβ : IsPosRoot Q β := hb i (layer_support Q hg hjpos.1 hal i hi)
  have ecoord (m : Q.B) (x : Q.B →₀ ℝ) : bf Q (omegaV Q m) x = x m := (pair_comm Q _ _).trans (omega_pair Q _ _)
  have hbj : β j ≠ 0 := by
    intro hjzero
    apply root_ne_zero' Q hβ.1
    ext m
    by_cases hm : m=j
    · simpa [hm] using hjzero
    · have e := frame_constituent_zero Q hg hb (omegaV Q m)
          (fun s hs _ => (ecoord _ _) ▸ hs.2 m) hjpos hal
          (by rw [ecoord]; simp [simpleRoot,Finsupp.single_apply,hm,Ne.symm hm]) hi
      change β m = 0
      simpa only [ecoord] using e
  let p := grp Q g⁻¹ (omegaV Q i)
  have ep (s : Q.B →₀ ℝ) : bf Q p s = grp Q g s i := (pair_inv Q g _ _).trans (ecoord _ _)
  have hspan := face_flat Q {a,-simpleRoot j} (compatible_neg_simple Q j ha haj) p (fun s hs horth => by
    have e1 : bf Q s l = 0 := horth a (by simp)
    have e2 := horth (-simpleRoot j) (by simp)
    rw [lam_negative_simple] at e2
    have ez : s j = 0 := by
      change (F16.CoxeterMatrix.geometricForm Q.M s) (_ • _) = _ at e2
      rw [map_smul,smul_eq_mul] at e2
      change _ * bf Q s (omegaV Q j) = 0 at e2
      rw [omega_pair] at e2
      cases hcol : Q.chi.colour j <;> simp_all
    rw [pair_comm,ep]
    by_contra he
    have e := frame_constituent_zero Q hg hb (omegaV Q j) (fun s hs _ => (ecoord _ _) ▸ hs.2 j)
      hs e1 ((ecoord _ _).trans ez) he
    exact hbj ((ecoord _ _).symm.trans e))
  have hs' : p ∈ Submodule.span ℝ ({l,lam Q (-simpleRoot j)} : Set (Q.B →₀ ℝ)) := by
    simpa [l] using hspan
  obtain ⟨s,t,he⟩ := Submodule.mem_span_pair.mp hs'
  rw [lam_negative_simple] at he
  let c : ℝ := (if Q.chi.colour j then -1 else 1)/2
  change s • l + t • (c • omegaV Q j) = p at he
  have evalp (x : Q.B →₀ ℝ) (hx : bf Q x l = 0) : bf Q p x = (t*c)*x j := by
    have hxl := (pair_comm Q l x).trans hx
    rw [←he]
    change (F16.CoxeterMatrix.geometricForm Q.M (_ + _)) x = _
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change s*bf Q l x + t*(c*bf Q (omegaV Q j) x) = _
    rw [hxl,ecoord]; ring
  have htc : t*c ≠ 0 := by
    intro ez
    apply hi
    rw [←ep,evalp _ hal,ez,zero_mul]
  apply (mul_eq_zero.mp (show (t*c)*r j = 0 from ?_)).resolve_left htc
  rw [←evalp r hrl,ep]
  by_contra he
  exact hqi (frame_constituent_zero Q hg hb q hq hr hrl hrq he)

theorem core_nonnegative {F : Refl} {u b z : Q.G} {L : Finset Q.B}
    (hc : IsCoreBlock Q F u 1 L b z) (i : Q.B) (hi : InJ Q F i) :
    0 ≤ bf Q (qv Q L z) (simpleRoot i) := by
  have hn : ¬Q.cs.length (z * Q.cs.simple i) < Q.cs.length z :=
    fun h => hc.2 ⟨i,hi,h,h⟩
  have hp := F8.nonneg_of_length_lt Q.cs z i (by rcases Q.cs.length_mul_simple z i with h|h <;> omega)
  rw [qv,pair_inv,expand_pair]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hp k) (by rw [eL_pair Q L (omega_exists Q)]; split <;> norm_num))

theorem core_no_fixed_weight {F : Refl} {u b z : Q.G} {L : Finset Q.B}
    (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z)
    (j : Q.B) (hj : InJ Q F j) : grp Q (vpr Q u z) (omegaV Q j) ≠ omegaV Q j := by
  intro he
  obtain ⟨g,hg,hz⟩ := hm.1
  let a := -(simpleRoot j : Q.B →₀ ℝ)
  let v := sheetV Q (g*b) a
  have hN : NLabel Q F v.root := ⟨j,hj,rfl⟩
  have hap := F44.Vert.neg_simpleRoot_mem_aPos Q.cs j
  have hv : {v} ∈ cpf Q.cs Q.chi := (singleton_mem_cpf _ _ _).2 ⟨hap,g*b,rfl⟩
  have he' : grp Q (vpr Q u z) (lam Q a) = lam Q a := by
    dsimp only [a]
    rw [lam_negative_simple,map_smul,he]
  have hframe : v.pt = grp Q z (lam Q a) := by
    change grp Q (g*b) _ = _
    rw [hz,group_mul Q (g*b) (cw Q),lam,undo_white]
  have huf : grp Q u v.pt = v.pt := by
    have e := congrArg (grp Q z) he'
    rw [vpr,group_mul,group_mul] at e
    rw [grp_inv_apply] at e
    simpa only [hframe] using e
  have hT : pieceT Q (some F) u 1 v = v :=
    vertex_ext Q (root_N Q F u v hN)
      ((N_point_action Q F u v (cpf_face_subset_verts _ _ _ hv (Finset.mem_singleton_self _)) hN).trans huf)
  obtain ⟨C,_,⟨x,hx,ex⟩,hC,_⟩ := singleton_build Q F u b g L hg a hap hT
  exact off_N Q hc hC hx ⟨j,hj,ex⟩

theorem dominant_on_new_singleton {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u = 1) (hL : L.card+1 = Fintype.card Q.B)
    {a : Q.B →₀ ℝ} (he : sheetRoots Q F L z = {a})
    (hfix : ∀ A, {A} ∈ Ublk Q F u 1 L b → IsFFixed Q A) :
    ∀ r, IsPosRoot Q r → bf Q r (lam Q a) = 0 → 0 ≤ bf Q (qv Q L z) r := by
  classical
  obtain ⟨hn,_,_,ho,hm,hc,hz,_,σ,hσ,hnew⟩ := hs
  obtain ⟨g,hg,hsh⟩ := (Finset.mem_filter.mp hσ).2
  let A := sheetAtom Q (g*b) a
  have hsub : σ ⊆ {A} := by
    intro B hB
    have hh := U04Aux.block_down Q F u L b hσ (Finset.singleton_subset_iff.mpr hB)
    have ht : FixedOn Q F u L b g B := ⟨hfix _ hh,hh,by
      intro D hD
      obtain rfl := Finset.mem_singleton.mp hD
      exact hsh _ hB⟩
    obtain ⟨a',ha',rfl⟩ := (frames_iff Q F u b g z L hg hc hn hm hu hL B).1 ht
    rw [he,Finset.mem_singleton] at ha'
    simp [A,ha']
  have hA : {A} ∈ Ublk Q F u 1 L b :=
    ((frames_iff Q F u b g z L hg hc hn hm hu hL A).2
      ⟨a,he ▸ Finset.mem_singleton_self _,rfl⟩).2.1
  intro r hr hrl
  by_contra! hneg
  have hold := earlier_of_old Q F u L tb b z ho hm A hA
    ⟨r,hr,by intro v hv; obtain rfl := Finset.mem_singleton.mp (show v ∈ {sheetV Q (g*b) a} from hv); exact hrl,
      (pair_comm Q _ _).trans_lt hneg⟩
  obtain ⟨_,hbefore⟩ := Finset.mem_filter.mp hold
  obtain ⟨_,b',hb',g',hg',hsh'⟩ := Finset.mem_filter.mp hbefore
  exact hnew (Finset.mem_filter.mpr ⟨hσ,Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hσ).1,b',hb',g',hg',fun B hB => hsh' B (hsub hB)⟩⟩)

theorem partial_colour (F : Refl) (s : Finset Q.B) (j : Q.B) (q : Q.B →₀ ℝ)
    (hs : ∀ i ∈ s, InJ Q F i ∧ bf Q q (simpleRoot i) = 0) (hj : j ∉ s) :
    ∃ c : Q.G, grp Q c q = q ∧ grp Q c (omegaV Q j) = omegaV Q j ∧
      ∀ i, InJ Q F i → grp Q c (simpleRoot i) = if i ∈ s then -simpleRoot i else simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,U09b3Aux.one_apply _ _,U09b3Aux.one_apply _ _,fun i _ => by simp [grp]⟩
  | @insert k s hk ih =>
    obtain ⟨c,hq,hw,ha⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      (fun h => hj (Finset.mem_insert_of_mem h))
    have hkj : k ≠ j := fun e => hj (e ▸ Finset.mem_insert_self k s)
    obtain ⟨hJ,he⟩ := hs k (Finset.mem_insert_self ..)
    have hsimple := (simple_fix Q k q).2 he
    have hweight := (simple_fix Q k (omegaV Q j)).2 (by rw [omegaV_spec Q j (omega_exists Q j) k,if_neg hkj])
    refine ⟨Q.cs.simple k*c,by rw [group_mul,hq,hsimple],by rw [group_mul,hw,hweight],?_⟩
    intro i hi
    rw [group_mul,ha i hi]
    by_cases e : i=k
    · subst i
      rw [if_neg hk,if_pos (Finset.mem_insert_self ..)]
      simp [grp,geometricRepresentation_simple_apply,geometricForm_simpleRoot_self,two_smul]
    · have eqcol : Q.chi.colour i = Q.chi.colour k := by cases F <;> exact hi.trans hJ.symm
      have hfix := (simple_fix Q k (simpleRoot i)).2
        (geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi e eqcol)
      by_cases h : i ∈ s <;> simp [h,e,hfix]

theorem support_of_sheet {F : Refl} {L : Finset Q.B} {z : Q.G} {a : Q.B →₀ ℝ}
    (ha : a ∈ sheetRoots Q F L z)
    (hpos : ∀ i, InJ Q F i → 0 ≤ bf Q (qv Q L z) (simpleRoot i))
    {i : Q.B} (hi : InJ Q F i) (hne : bf Q (qv Q L z) (simpleRoot i) ≠ 0) : a i = 0 := by
  classical
  obtain ⟨_,hA,hper⟩ := Finset.mem_filter.mp ha
  rw [lam_tie Q F hA,pair_comm,bf_lamFix_eq_zero_iff,expand_pair] at hper
  have hnn (k : Q.B) (_ : k ∈ Finset.univ) :
      0 ≤ partJ Q F a k * bf Q (qv Q L z) (simpleRoot k) := by
    by_cases hk : InJ Q F k
    · simpa [partJ,Finsupp.filter_apply,hk] using mul_nonneg (hA.1.2 k) (hpos k hk)
    · simp [partJ,Finsupp.filter_apply,hk]
  have h := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hper i (Finset.mem_univ _))).resolve_right hne
  simpa [partJ,Finsupp.filter_apply,hi] using h

theorem perpendicular_singleton {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u=1) (hL : L.card+1 = Fintype.card Q.B)
    (hone : (sheetRoots Q F L z).card = 1) : ∀ j, InJ Q F j → bf Q (qv Q L z) (simpleRoot j) = 0 := by
  classical
  have hm := hs.2.2.2.2.1
  have hc := hs.2.2.2.2.2.1
  by_cases hmov : ∃ A, {A} ∈ Ublk Q F u 1 L b ∧ ¬IsFFixed Q A
  · obtain ⟨A,hA,hnA⟩ := hmov
    exact perpJ_of_moved Q hs.1 hm hc hL hA hnA
  push_neg at hmov
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hone
  have ha' : a ∈ sheetRoots Q F L z := ha ▸ Finset.mem_singleton_self a
  obtain ⟨_,hA,hper⟩ := Finset.mem_filter.mp ha'
  let q := qv Q L z
  let v := vpr Q u z
  let s := Finset.univ.filter fun i : Q.B => InJ Q F i ∧ bf Q q (simpleRoot i) = 0
  have hnn := core_nonnegative Q hc
  intro j hj
  by_contra hne
  have haj := support_of_sheet Q ha' hnn hj hne
  obtain ⟨c,hcq,hcw,hca⟩ := partial_colour Q F s j q (fun i h => (Finset.mem_filter.mp h).2)
    (fun h => hne (Finset.mem_filter.mp h).2.2)
  have hcl : grp Q c (lam Q a) = -lam Q a := by
    rw [lam_tie Q F hA,lamFix,map_smul,←smul_neg]
    congr 1
    have es : partJ Q F a = ∑ i : Q.B, partJ Q F a i • simpleRoot i :=
      ((Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr _).symm
    rw [es,map_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : InJ Q F i
    · by_cases hz : bf Q q (simpleRoot i) = 0
      · rw [map_smul,hca i hi,if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hz⟩),smul_neg]
      · simp [partJ,Finsupp.filter_apply,hi,support_of_sheet Q ha' hnn hi hz]
    · simp [partJ,Finsupp.filter_apply,hi]
  have hvq : grp Q v q = q := by
    change grp Q (z⁻¹*u*z) (grp Q z⁻¹ (eL Q L)) = _
    rw [group_mul,grp_inv_apply,group_mul,point_parabolic Q L (eL_mem Q L) hs.1.2.1]
    rfl
  let U := Submodule.span ℝ ({lam Q a,q} : Set (Q.B →₀ ℝ))
  have hfix (x : Q.B →₀ ℝ) (hx : x ∈ U) : grp Q (c*v) x = x := by
    apply Submodule.span_induction (p := fun y _ => grp Q (c*v) y = y) _ _ _ _ hx
    · intro y hy
      rcases hy with he|he
      · subst y; rw [group_mul,(frame_minus_iff Q u z L hs.1 hu hL _).2 hper,map_neg,hcl,neg_neg]
      · change y=q at he; subst y; rw [group_mul,hvq,hcq]
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add,hx,hy]
    · intro r y _ hy; rw [map_smul,hy]
  have hw := fixer_of_perpendicular Q U (c*v) hfix (omegaV Q j) (fun r hr hh => by
    rw [omega_pair]
    apply simple_facet Q hA.1 haj (dominant_on_new_singleton Q hs hu hL ha hmov) (lt_of_le_of_ne (hnn j hj) (Ne.symm hne)) hr
    · exact hh _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact (pair_comm Q _ _).trans (hh _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
  rw [group_mul] at hw
  exact core_no_fixed_weight Q hm hc j hj (geometricRepresentation_apply_injective Q.cs c (hw.trans hcw.symm))

theorem edge_ne_one_colour (F : Refl) (u : Q.G) (A B : AtomOf (CPFVtx Q.B))
    (hne : A ≠ B) (he : {A,B} ∈ piece Q (some F) u 1)
    (j : Q.B) (hall : ∀ i, InJ Q F i → i=j) : False := by
  classical
  let T := pieceT Q (some F) u 1
  let Y := cpf Q.cs Q.chi
  change {A,B} ∈ orbitC Y T at he
  obtain ⟨hsub,hface⟩ := Finset.mem_filter.mp he
  have hat (C : AtomOf (CPFVtx Q.B)) (hC : C ∈ ({A,B} : Finset _)) : C.val ∈ atoms Y T := by
    obtain ⟨s,hs,e⟩ := Finset.mem_map.mp ((Finset.mem_powerset.mp hsub) hC)
    exact congrArg AtomOf.val e ▸ hs
  have hA := hat A (by simp)
  have hB := hat B (by simp)
  have hd := Finset.disjoint_left.mp (F43.atoms_disjoint Y T (cpf_isComplex _ _) hA hB
    (fun e => hne (by cases A; cases B; congr)))
  let s := A.val ∪ B.val
  have hs : s ∈ Y := by simpa [s] using hface
  obtain ⟨t,ht,w,hsh⟩ := (F16.CpfApi.mem_cpf_iff _ _ _).1 hs
  let Z := w*cw Q
  have pt (x : CPFVtx Q.B) (hx : x ∈ s) : x.pt = grp Q Z (lam Q x.root) := by
    obtain ⟨r,hr,rfl⟩ := (hsh x).1 hx
    change grp Q w _ = grp Q (w*cw Q) (lam Q r)
    rw [group_mul,lam,undo_white]
  have dat (C : AtomOf (CPFVtx Q.B)) (hC : C.val ∈ atoms Y T) (hsC : C.val ⊆ s) :
      (∃ x ∈ C.val, x.root = -simpleRoot j ∧ grp Q u x.pt = x.pt) ∨
      ∃ p : Q.B →₀ ℝ, grp Q u p = -p ∧
        (∃ t : ℝ, t ≠ 0 ∧ p = t • grp Q Z (simpleRoot j)) ∧
        (∀ g : Q.G, (∀ y ∈ C.val, grp Q g y.pt = y.pt) → grp Q g p = p) ∧
        ∃ g : Q.G, grp Q g p ≠ p ∧ ∀ y ∈ s, y ∉ C.val → grp Q g y.pt = y.pt := by
    obtain ⟨hcf,⟨x,hx⟩,hinv⟩ := atoms_spec _ _ _ hC
    have hTx : T x ∈ C.val := hinv ▸ Finset.mem_image_of_mem _ hx
    have hv := cpf_face_subset_verts _ _ _ hcf hx
    by_cases hN : NLabel Q F x.root
    · left
      have hroot := root_N Q F u x hN
      have hf := cpf_root_injOn _ _ _ hcf _ hTx _ hx hroot
      obtain ⟨i,hi,ex⟩ := hN
      exact ⟨x,hx,by rwa [←hall i hi],(N_point_action Q F u x hv ⟨i,hi,ex⟩).symm.trans (congrArg CPFVtx.pt hf)⟩
    · right
      have eqpt (y : CPFVtx Q.B) (hy : y ∈ s) : y.pt = grp Q w (xv Q.chi y.root) := by
        rw [pt y hy,show Z=w*cw Q from rfl,group_mul,lam,undo_white]
      have rule := sheet_action Q (bAction Q F) w u (eqpt x (hsC hx)) ((F44.Vert.mem_verts_cpf _ _ _).1 hv).1 hN
      have hr : (T x).root = cKb Q F x.root := congrArg CPFVtx.root rule
      have hy : (T x).pt = -grp Q u x.pt := congrArg CPFVtx.pt rule
      let p := (1/2 : ℝ) • (x.pt + (T x).pt)
      have hn : ¬NLabel Q F (T x).root := by
        intro hbad
        have hr' := root_N Q F u (T x) hbad
        have he : (T x).root = x.root := by
          have e : (T (T x)).root = x.root := by
            change (pieceT Q (some F) u 1 (T x)).root = _
            rw [U09fAux.piece_root,show (T x).root = U09fAux.rootAction Q F x.root from U09fAux.piece_root ..]
            cases F
            · exact F44.Bridge.sphi_sphi Q.cs Q.chi ((F44.Vert.mem_verts_cpf _ _ _).1 hv).1
            · exact F44.Bridge.srphi_srphi Q.cs Q.chi ((F44.Vert.mem_verts_cpf _ _ _).1 hv).1
          exact hr'.symm.trans e
        exact hN (he ▸ hbad)
      have rule' := sheet_action Q (bAction Q F) w u (eqpt (T x) (hsC hTx))
        ((F44.Vert.mem_verts_cpf _ _ _).1 (cpf_face_subset_verts _ _ _ hcf hTx)).1 hn
      have ht2 : T (T x) = x := cpf_root_injOn _ _ _ hcf _ (hinv ▸ Finset.mem_image_of_mem T hTx) _ hx
        ((congrArg CPFVtx.root rule').trans (by rw [hr,cKb_twice]))
      have hy' : x.pt = -grp Q u (T x).pt := (congrArg CPFVtx.pt ht2).symm.trans (congrArg CPFVtx.pt rule')
      have hneg : grp Q u p = -p := by
        simp only [p,map_smul,map_add,neg_eq_iff_eq_neg.mp hy.symm,neg_eq_iff_eq_neg.mp hy'.symm,←neg_add,smul_neg,add_comm]
      obtain ⟨g,hmove,hrest⟩ := U09fAux.separate Q s hs x (hsC hx)
      have hmove' : grp Q g p ≠ p := by
        intro eq
        have eq' : grp Q g (x.pt + (T x).pt) = x.pt + (T x).pt := by
          change grp Q g ((1/2:ℝ) • _) = _ at eq
          rw [map_smul] at eq
          exact (smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0)) eq
        rw [map_add] at eq'
        by_cases hsx : T x = x
        · rw [hsx] at eq'
          exact hmove (by rwa [←two_smul ℝ,←two_smul ℝ,smul_right_inj (by norm_num : (2:ℝ)≠0)] at eq')
        · exact hmove (add_right_cancel (by rwa [hrest _ (hsC hTx) hsx] at eq'))
      have hpart : partJ Q F x.root = partJ Q F x.root j • simpleRoot j := by
        ext i
        by_cases eq : i=j
        · subst i; simp [Finsupp.smul_apply,simpleRoot]
        · have hni : ¬InJ Q F i := fun hi => eq (hall i hi)
          simp only [Finsupp.smul_apply,smul_eq_mul,show (simpleRoot j : Q.B →₀ ℝ) i = 0 by simp [simpleRoot,Ne.symm eq],mul_zero]
          simp [partJ,Finsupp.filter_apply,hni]
      have ep : p = grp Q Z (Mv Q F x.root) := by
        change _ = grp Q Z ((1/2:ℝ) • (_ + _))
        rw [map_smul,map_add,←pt x (hsC hx),←hr,←pt (T x) (hsC hTx)]
      rw [Mv_eq,lamFix,hpart,smul_smul,map_smul] at ep
      refine ⟨p,hneg,⟨_,fun ez => hmove' (by rw [ep,ez,zero_smul,map_zero]),ep⟩,?_,g,hmove',?_⟩
      · intro k h
        simp only [p,map_smul,map_add,h x hx,h (T x) hTx]
      · exact fun y hy hnot => hrest y hy (fun ey => hnot (ey ▸ hx))
  have clash {x : CPFVtx Q.B} (hx : x ∈ s) (hr : x.root = -simpleRoot j) (hf : grp Q u x.pt = x.pt)
      {p : Q.B →₀ ℝ} (hp : grp Q u p = -p) {t : ℝ} (ht : t ≠ 0) (ep : p = t • grp Q Z (simpleRoot j)) : False := by
    have h := geometricForm_geometricRepresentation Q.cs u p x.pt
    change bf Q (grp Q u p) (grp Q u x.pt) = bf Q p x.pt at h
    rw [hp,hf] at h
    have hz : bf Q p x.pt = 0 := by simp only [bf,map_neg,LinearMap.neg_apply] at h ⊢; linarith
    rw [ep,pt x hx,hr,lam_negative_simple,map_smul] at hz
    change (F16.CoxeterMatrix.geometricForm Q.M (_ • _)) (_ • _) = 0 at hz
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hz
    have iso := geometricForm_geometricRepresentation Q.cs Z (simpleRoot j) (omegaV Q j)
    unfold grp at hz
    rw [iso] at hz
    change _ * (_ * bf Q (simpleRoot j) (omegaV Q j)) = 0 at hz
    rw [omega_pair,simpleRoot_apply_self] at hz
    cases hc : Q.chi.colour j <;> norm_num [hc,ht] at hz
  rcases dat A hA Finset.subset_union_left with ⟨x,hx,ex,hfx⟩|⟨p,hp,⟨t,ht,ep⟩,hstay,hmove⟩
  · rcases dat B hB Finset.subset_union_right with ⟨y,hy,ey,hfy⟩|⟨p,hp,⟨t,ht,ep⟩,_⟩
    · exact hd hx ((cpf_root_injOn _ _ _ hs _ (Finset.mem_union_right _ hy) _ (Finset.mem_union_left _ hx)
        (ey.trans ex.symm)) ▸ hy)
    · exact clash (Finset.mem_union_left _ hx) ex hfx hp ht ep
  · rcases dat B hB Finset.subset_union_right with ⟨y,hy,ey,hfy⟩|⟨p',hp',⟨t',ht',ep'⟩,_,g,hm,hr⟩
    · exact clash (Finset.mem_union_right _ hy) ey hfy hp ht ep
    · have he := hstay g (fun y hy => hr y (Finset.mem_union_left _ hy) (hd hy))
      rw [ep,map_smul] at he
      have eg := smul_right_injective _ ht he
      exact hm (by rw [ep',map_smul,eg])

theorem two_nodes_in_scope {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hL : L.card+1 = Fintype.card Q.B) :
    ∃ i j, InJ Q F i ∧ InJ Q F j ∧ i ≠ j := by
  classical
  let K := piece Q (some F) u 1
  have hd : ((K.sup Finset.card : ℕ) : ℤ) - 1 = 1 := hs.2.2.1
  have hex : ∃ σ ∈ K, 1 < σ.card := by
    by_contra! h
    have hle : K.sup Finset.card ≤ 1 := Finset.sup_le h
    omega
  obtain ⟨σ,hσ,hh⟩ := hex
  obtain ⟨A,hA,B,hB,hne⟩ := Finset.one_lt_card.mp hh
  have he := (U04Aux.piece_complex Q F u 1).2 _ hσ _ (Finset.insert_subset hA (Finset.singleton_subset_iff.mpr hB))
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q.B by omega)
  by_contra! h
  by_cases hn : ∃ i, InJ Q F i
  · obtain ⟨j,hj⟩ := hn
    exact edge_ne_one_colour Q F u A B hne he j (fun i hi => h i j hi hj)
  · exact edge_ne_one_colour Q F u A B hne he j₀ (fun i hi => (hn ⟨i,hi⟩).elim)

theorem cK_weight (F : Refl) (i : Q.B) (hi : InJ Q F i) : cKb Q F (omegaV Q i) = omegaV Q i := by
  let d := match F with | Refl.S => true | Refl.SR => false
  have he : cK Q F = Q.chi.prod d := by cases F <;> rfl
  rw [cKb,he]
  apply col_fix Q d
  intro k hk
  apply (simple_fix Q k _).2
  rw [omegaV_spec Q i (omega_exists Q i) k,ite_eq_right]
  rintro rfl
  cases F <;> simp_all [InJ,d]

theorem singleton_without_minusOne {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u=1) (hL : L.card+1=Fintype.card Q.B)
    (hone : (sheetRoots Q F L z).card=1) : ¬HasMinusOne Q := by
  classical
  intro hm
  obtain ⟨a,he⟩ := Finset.card_eq_one.mp hone
  have hall (r) (hr : InA Q F r) : r=a := by
    have h := (frames_of_model Q F L z (perpendicular_singleton Q hs hu hL hone) r).2 hr
    rwa [he,Finset.mem_singleton] at h
  have zero (x : Q.B →₀ ℝ) (hf : cKb Q F x = x) (ha : bf Q a x = 0) : x=0 := by
    have hh := colour_completeness_of_minusOne Q F hm x (fun r hr => hall r hr ▸ ha)
    rw [hf] at hh
    ext k
    have e := congrArg (fun x : Q.B →₀ ℝ => x k) hh
    change x k = -(x k) at e
    change x k = 0
    linarith
  obtain ⟨i,j,hi,hj,hij⟩ := two_nodes_in_scope Q hs hL
  have hn : a j ≠ 0 := by
    intro e
    have ez := zero _ (cK_weight Q F j hj) ((omega_pair Q j a).trans e)
    have hh := omegaV_spec Q j (omega_exists Q j) j
    simp [ez,bf] at hh
  let x := a j • omegaV Q i - a i • omegaV Q j
  have hx := zero x (by
    change grp Q (cK Q F) (_ - _) = _
    simp only [map_sub,map_smul,show grp Q (cK Q F) (omegaV Q i) = _ from cK_weight Q F i hi,
      show grp Q (cK Q F) (omegaV Q j) = _ from cK_weight Q F j hj,x]) (by
    change (F16.CoxeterMatrix.geometricForm Q.M a) (_ - _) = 0
    simp only [map_sub,map_smul,smul_eq_mul]
    change a j * bf Q a (omegaV Q i) - a i * bf Q a (omegaV Q j) = 0
    rw [omega_pair,omega_pair]; ring)
  have e := congrArg (bf Q (simpleRoot i)) hx
  change (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (_ - _) = _ at e
  simp only [bf,map_zero,map_sub,map_smul,smul_eq_mul] at e
  change a j * bf Q (simpleRoot i) (omegaV Q i) - a i * bf Q (simpleRoot i) (omegaV Q j) = 0 at e
  rw [omega_pair,omega_pair,simpleRoot_apply_self] at e
  simp [simpleRoot,Finsupp.single_apply,hij] at e
  exact hn e

theorem parabolic_root_of_perp (L : Finset Q.B) {r : Q.B →₀ ℝ}
    (hr : IsPosRoot Q r) (hper : bf Q (eL Q L) r = 0) : r ∈ PhiL Q L := by
  classical
  letI := Fintype.ofFinite Q.G
  obtain ⟨s⟩ := sweep_exists Q
  let p := s.v 0
  let P := Finset.univ.filter fun g : Q.G => g ∈ parabolic Q.cs ↑L ∧ ∀ i, 0 ≤ grp Q g r i
  have hone : (1 : Q.G) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subgroup.one_mem _,by simpa [grp] using hr.2⟩
  obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image P (fun g => bf Q p (grp Q g r)) ⟨1,hone⟩
  obtain ⟨hgL,hpos⟩ := (Finset.mem_filter.mp hg).2
  let y := grp Q g r
  have hy : y ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs _ hr.1
  have hye : bf Q (eL Q L) y = 0 := by
    change bf Q (eL Q L) (grp Q g r) = _
    rw [←pair_inv,point_parabolic Q L (eL_mem Q L) (Subgroup.inv_mem _ hgL),hper]
  have hex : ∃ i, 0 < y i * bf Q y (simpleRoot i) := by
    by_contra! h
    have h0 := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [←expand_pair] at h0
    exact (geometricForm_pos Q.cs y (root_ne_zero' Q hy)).not_ge h0
  obtain ⟨i,hi⟩ := hex
  have hiy := hpos i
  change 0 ≤ y i at hiy
  have hiy' : 0 < y i := by by_contra! h; rw [le_antisymm h hiy,zero_mul] at hi; exact hi.false
  have hpair := (mul_pos_iff_of_pos_left hiy').1 hi
  have hiL : i ∈ L := by
    by_contra hh
    rw [expand_pair] at hye
    have hnn (k : Q.B) (_ : k ∈ Finset.univ) : 0 ≤ y k * bf Q (eL Q L) (simpleRoot k) := by
      rw [eL_pair Q L (omega_exists Q)]
      split <;> simp [hpos,y]
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hye i (Finset.mem_univ _)
    rw [eL_pair Q L (omega_exists Q),ite_eq_right hh,mul_one] at h
    exact hiy'.ne' h
  have he : y = simpleRoot i := by
    apply crossing Q i hy hpos
    apply (sign_root Q (geometricRepresentation_mem_roots Q.cs (Q.cs.simple i) hy)).resolve_left
    intro h
    have hin : Q.cs.simple i * g ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Subgroup.mul_mem _ (simple_mem_parabolic Q.cs hiL) hgL,by rw [group_mul]; exact h⟩
    have hle := hmin _ hin
    change bf Q p y ≤ bf Q p (grp Q (Q.cs.simple i*g) r) at hle
    rw [group_mul,grp,geometricRepresentation_simple_apply] at hle
    change bf Q p y ≤ bf Q p (y-(2*bf Q (simpleRoot i) y) • simpleRoot i) at hle
    rw [pair_comm Q (simpleRoot i) y] at hle
    simp only [bf,map_sub,map_smul,smul_eq_mul] at hle
    have hneg := mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) hpair) (s.initial i)
    unfold bf at hneg
    linarith
  exact ⟨g⁻¹,Subgroup.inv_mem _ hgL,i,hiL,he ▸ geometricRepresentation_inv_apply_apply Q.cs g r⟩

theorem node_mem_PhiL {F : Refl} {u b z : Q.G} {L : Finset Q.B}
    (hc : IsCoreBlock Q F u 1 L b z) (hq : ∀ j, InJ Q F j → bf Q (qv Q L z) (simpleRoot j) = 0)
    (i : Q.B) (hi : InJ Q F i) : grp Q z (simpleRoot i) ∈ PhiL Q L := by
  have hn : ¬Q.cs.length (z*Q.cs.simple i) < Q.cs.length z := fun h => hc.2 ⟨i,hi,h,h⟩
  have hp := F8.nonneg_of_length_lt Q.cs z i (by rcases Q.cs.length_mul_simple z i with h|h <;> omega)
  exact parabolic_root_of_perp Q L ⟨⟨z,i,rfl⟩,hp⟩ ((pair_inv Q z _ _).symm.trans (hq i hi))

theorem opposition_sq_of_conjugate {u g : Q.G} (hu : u*u=1)
    (hg : g*u*g⁻¹ = longest Q.cs Set.univ) : longest Q.cs Set.univ * longest Q.cs Set.univ = 1 := by
  calc
    _ = (g*u*g⁻¹)*(g*u*g⁻¹) := by rw [hg]
    _ = g*(u*u)*g⁻¹ := by group
    _ = 1 := by simp [hu]

theorem opposition_twice (hsq : longest Q.cs Set.univ * longest Q.cs Set.univ = 1) (i : Q.B) :
    opp Q.cs Set.univ (opp Q.cs Set.univ i) = i := by
  let w := longest Q.cs Set.univ
  let π := opp Q.cs Set.univ
  have e : grp Q w (grp Q w (simpleRoot i)) = simpleRoot i := by rw [←group_mul,hsq,U09b3Aux.one_apply]
  change grp Q (longest Q.cs Set.univ) (grp Q (longest Q.cs Set.univ) _) = _ at e
  rw [longest_simple_opp,map_neg,longest_simple_opp,neg_neg] at e
  by_contra h
  have he := congrArg (fun y : Q.B →₀ ℝ => y i) e
  simp [simpleRoot,Finsupp.single_apply,h] at he

theorem opposition_weight (hsq : longest Q.cs Set.univ * longest Q.cs Set.univ = 1) (i : Q.B) :
    grp Q (longest Q.cs Set.univ) (omegaV Q i) = -omegaV Q (opp Q.cs Set.univ i) := by
  let w := longest Q.cs Set.univ
  have hw : w⁻¹ = w := by calc
    w⁻¹ = w⁻¹ * (w*w) := by rw [hsq,mul_one]
    _ = w := by group
  apply pair_ext
  intro k
  change bf Q (grp Q w (omegaV Q i)) (simpleRoot k) = _
  calc
    _ = bf Q (omegaV Q i) (grp Q w (simpleRoot k)) := by simpa only [hw] using pair_inv Q w (omegaV Q i) (simpleRoot k)
    _ = _ := by
      rw [show w = longest Q.cs Set.univ from rfl,longest_simple_opp]
      simp only [bf,map_neg,LinearMap.neg_apply,neg_inj]
      change bf Q (omegaV Q i) (simpleRoot (opp Q.cs _ k)) = bf Q (omegaV Q (opp Q.cs _ i)) (simpleRoot k)
      rw [omegaV_spec Q i (omega_exists Q i),omegaV_spec Q _ (omega_exists Q _)]
      have e : opp Q.cs Set.univ k=i ↔ k=opp Q.cs Set.univ i := by
        constructor
        · intro h; rw [←h,opposition_twice Q hsq]
        · rintro rfl; exact opposition_twice Q hsq i
      simp only [e]

theorem other_nodes_fixed {u : Q.G} {L : Finset Q.B} (hn : IsNF Q L u 1)
    (hu : u*u=1) (hL : L.card+1=Fintype.card Q.B) (hno : ¬HasMinusOne Q)
    {i : Q.B} (hi : opp Q.cs Set.univ i ≠ i) (k : Q.B) (hk : k≠i) (hk' : k≠opp Q.cs Set.univ i) :
    opp Q.cs Set.univ k=k := by
  let w := longest Q.cs Set.univ
  let π := opp Q.cs Set.univ
  obtain ⟨g,hg⟩ := conjugate_longest_of_corank Q u L hn hu hL hno
  have hsq := opposition_sq_of_conjugate Q hu hg
  have hv : vpr Q u g⁻¹ = w := by simpa only [vpr,inv_inv] using hg
  have e (i : Q.B) : grp Q (vpr Q u g⁻¹) (simpleRoot i - simpleRoot (π i)) = simpleRoot i - simpleRoot (π i) := by
    rw [hv,map_sub]
    change grp Q (longest Q.cs _) (simpleRoot i) - grp Q (longest Q.cs _) (simpleRoot (opp Q.cs _ i)) = _
    rw [longest_simple_opp,longest_simple_opp,opposition_twice Q hsq]; abel
  have h0 : (simpleRoot i - simpleRoot (π i) : Q.B →₀ ℝ) ≠ 0 := by
    intro h
    have he := congrArg (fun y : Q.B →₀ ℝ => y i) h
    simp [π,simpleRoot,Finsupp.single_apply,hi] at he
  obtain ⟨c,hc⟩ := frame_fixed_multiple Q u g⁻¹ L hn hL h0 (e i) (e k)
  by_contra h
  have he := congrArg (fun y : Q.B →₀ ℝ => y k) hc
  simp [π,simpleRoot,Finsupp.single_apply,Finsupp.smul_apply,Ne.symm hk,Ne.symm hk',h] at he

theorem opposite_colour_preserved {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u=1) (hL : L.card+1=Fintype.card Q.B)
    (hno : ¬HasMinusOne Q) {i : Q.B} (hi : InJ Q F i) (hm : opp Q.cs Set.univ i ≠ i) :
    InJ Q F (opp Q.cs Set.univ i) := by
  by_contra h
  have ho := F44.OptApi.l1_colour_opp Q.cs Q.irr Q.chi i
  have odd : ¬Q.chi.order % 2 = 0 := by
    intro he
    rw [ite_eq_left he] at ho
    apply h
    cases F <;> exact ho.trans hi
  obtain ⟨x,y,hx,hy,hxy⟩ := two_nodes_in_scope Q hs hL
  have det (k : Q.B) (hk : InJ Q F k) : k=i := by
    by_contra hki
    have he : k ≠ opp Q.cs Set.univ i := fun e => h (e ▸ hk)
    have eq := other_nodes_fixed Q hs.1 hu hL hno hm k hki he
    have co := F44.OptApi.l1_colour_opp Q.cs Q.irr Q.chi k
    rw [eq,ite_eq_right odd] at co
    cases hcol : Q.chi.colour k <;> simp_all
  exact hxy ((det x hx).trans (det y hy).symm)

theorem swapped_colour_pair {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u=1) (hL : L.card+1=Fintype.card Q.B)
    (hone : (sheetRoots Q F L z).card=1) {i : Q.B} (hi : InJ Q F i) (hm : opp Q.cs Set.univ i ≠ i) :
    ∀ k, InJ Q F k → k=i ∨ k=opp Q.cs Set.univ i := by
  classical
  let w := longest Q.cs Set.univ
  let j := opp Q.cs Set.univ i
  have hno := singleton_without_minusOne Q hs hu hL hone
  obtain ⟨g,hg⟩ := conjugate_longest_of_corank Q u L hs.1 hu hL hno
  have hsq := opposition_sq_of_conjugate Q hu hg
  have hj : InJ Q F j := opposite_colour_preserved Q hs hu hL hno hi hm
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hone
  let U := Submodule.span ℝ ((simpleRoot : Q.B → Q.B →₀ ℝ) '' {k | ¬InJ Q F k})
  let v := w*cK Q F
  have hfix (x : Q.B →₀ ℝ) (hx : x ∈ U) : grp Q v x = x := by
    apply Submodule.span_induction (p := fun y _ => grp Q v y = y) _ _ _ _ hx
    · rintro _ ⟨k,hk,rfl⟩
      have he := other_nodes_fixed Q hs.1 hu hL hno hm k (fun h => hk (h ▸ hi)) (fun h => hk (h ▸ hj))
      have hprod : cK Q F = Q.chi.prod (Q.chi.colour k) := by
        cases F <;> cases hc : Q.chi.colour k <;> simp_all [cK,InJ]
      rw [show v=w*cK Q F from rfl,group_mul,hprod,own_colour_neg,map_neg]
      change -(grp Q (longest Q.cs _) (simpleRoot k)) = _
      rw [longest_simple_opp,he,neg_neg]
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add,hx,hy]
    · intro c y _ hy; rw [map_smul,hy]
  have hf (x : Q.B →₀ ℝ) (hx : bf Q a x = 0) : grp Q v x = x := by
    apply fixer_of_perpendicular Q U _ hfix
    intro r hr horth
    have hA : InA Q F r := ⟨hr,fun k hk => horth _ (Submodule.subset_span ⟨k,hk,rfl⟩)⟩
    have hh := (frames_of_model Q F L z (perpendicular_singleton Q hs hu hL hone) r).2 hA
    rw [ha,Finset.mem_singleton] at hh
    rwa [hh]
  have neg (m : Q.B) (hm : InJ Q F m) : grp Q v (omegaV Q m) = -omegaV Q (opp Q.cs Set.univ m) := by
    rw [show v=w*cK Q F from rfl,group_mul,show grp Q (cK Q F) _ = _ from cK_weight Q F m hm]
    exact opposition_weight Q hsq m
  intro k hk
  by_contra! h
  have he := other_nodes_fixed Q hs.1 hu hL hno hm k h.1 h.2
  have zero (x : Q.B →₀ ℝ) (hx : bf Q a x = 0) (hn : grp Q v x = -x) : x=0 := by
    rw [hf x hx] at hn
    ext n
    have eq := congrArg (fun y : Q.B →₀ ℝ => y n) hn
    change x n = -x n at eq
    change x n=0
    linarith
  have hnz : a k ≠ 0 := by
    intro h0
    have hw := zero _ ((omega_pair Q k a).trans h0) (by simpa only [he] using neg k hk)
    have e := omegaV_spec Q k (omega_exists Q k) k
    simp [hw,bf] at e
  let x := a k • (omegaV Q i + omegaV Q j) - (a i + a j) • omegaV Q k
  have hx := zero x (by
    change (F16.CoxeterMatrix.geometricForm Q.M a) (_ - _) = 0
    simp only [map_sub,map_smul,map_add,smul_eq_mul]
    change a k * (bf Q a (omegaV Q i) + bf Q a (omegaV Q j)) - (a i+a j) * bf Q a (omegaV Q k) = _
    rw [omega_pair,omega_pair,omega_pair]; ring) (by
    change grp Q v (_ - _) = -(_ - _)
    rw [map_sub,map_smul,map_smul,map_add,neg i hi,neg j hj,neg k hk,he,show opp Q.cs Set.univ j=i from opposition_twice Q hsq i]
    change a k • (-omegaV Q j + -omegaV Q i) - _ = _
    simp only [←neg_add,smul_neg]; abel_nf)
  have e := congrArg (bf Q (simpleRoot i)) hx
  change (F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (_ - _) = _ at e
  simp only [bf,map_zero,map_sub,map_smul,map_add,smul_eq_mul] at e
  change a k * (bf Q (simpleRoot i) (omegaV Q i) + bf Q (simpleRoot i) (omegaV Q j)) -
    (a i+a j) * bf Q (simpleRoot i) (omegaV Q k) = 0 at e
  rw [omega_pair,omega_pair,omega_pair] at e
  simp [j,simpleRoot,Finsupp.single_apply,Ne.symm hm,Ne.symm h.1] at e
  exact hnz e

theorem neighbour_exists (i j : Q.B) (hij : i ≠ j) : ∃ k, (F16.coxeterGraph Q.M).Adj i k := by
  obtain ⟨p⟩ := Q.irr.2 i j
  cases p with
  | nil => exact (hij rfl).elim
  | cons h _ => exact ⟨_,h⟩

theorem gram_opp (i j : Q.B) :
    bf Q (simpleRoot (opp Q.cs Set.univ i)) (simpleRoot (opp Q.cs Set.univ j)) =
      bf Q (simpleRoot i) (simpleRoot j) := by
  have h := geometricForm_geometricRepresentation Q.cs (longest Q.cs Set.univ) (simpleRoot i) (simpleRoot j)
  change bf Q (grp Q (longest Q.cs _) (simpleRoot i)) (grp Q (longest Q.cs _) (simpleRoot j)) = _ at h
  rw [longest_simple_opp,longest_simple_opp] at h
  simpa [bf] using h

theorem four_nodes_impossible (i j k m : Q.B) (hij : i≠j) (hik : i≠k) (him : i≠m)
    (hjk : j≠k) (hjm : j≠m) (hkm : k≠m)
    (h1 : bf Q (simpleRoot i) (simpleRoot j) = 0)
    (h2 : bf Q (simpleRoot k) (simpleRoot m) = 0)
    (hik' : bf Q (simpleRoot i) (simpleRoot k) ≤ -(1/2 : ℝ))
    (him' : bf Q (simpleRoot i) (simpleRoot m) ≤ -(1/2 : ℝ))
    (hjk' : bf Q (simpleRoot j) (simpleRoot k) ≤ -(1/2 : ℝ))
    (hjm' : bf Q (simpleRoot j) (simpleRoot m) ≤ -(1/2 : ℝ)) : False := by
  let x : Q.B →₀ ℝ := simpleRoot i + simpleRoot j + simpleRoot k + simpleRoot m
  have hne : x ≠ 0 := by
    intro he
    have e := congrArg (fun y : Q.B →₀ ℝ => y i) he
    simp [x,simpleRoot,Finsupp.single_apply,Ne.symm hij,Ne.symm hik,Ne.symm him] at e
  have hp : 0 < bf Q x x := geometricForm_pos Q.cs x hne
  have hsym (i j : Q.B) := pair_comm Q (simpleRoot i) (simpleRoot j)
  dsimp only [x,bf] at hp
  simp only [map_add,LinearMap.add_apply,geometricForm_simpleRoot_self] at hp
  unfold bf at h1 h2 hik' him' hjk' hjm' hsym
  linarith [hsym j i,hsym k i,hsym m i,hsym k j,hsym m j,hsym m k]

theorem opposition_fixes_colour_of_neighbour_bound
    (hbound : ∀ i j : Q.B, (F16.coxeterGraph Q.M).Adj i j → bf Q (simpleRoot i) (simpleRoot j) ≤ -(1/2 : ℝ))
    {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u=1) (hL : L.card+1=Fintype.card Q.B)
    (hone : (sheetRoots Q F L z).card=1) (i : Q.B) (hi : InJ Q F i) : opp Q.cs Set.univ i=i := by
  classical
  by_contra hne
  let j := opp Q.cs Set.univ i
  have hno := singleton_without_minusOne Q hs hu hL hone
  have hj : InJ Q F j := opposite_colour_preserved Q hs hu hL hno hi hne
  have hnodes := swapped_colour_pair Q hs hu hL hone hi hne
  let J := Finset.univ.filter (InJ Q F)
  have heJ : J = {i,j} := by
    ext k
    simp only [J,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨hnodes k,fun h => h.elim (fun e => e ▸ hi) (fun e => e ▸ hj)⟩
  have hJcard : J.card=2 := by rw [heJ]; simp [Ne.symm hne,j]
  have same (x y : Q.B) (hxy : x≠y) (h : InJ Q F x ↔ InJ Q F y) : bf Q (simpleRoot x) (simpleRoot y) = 0 := by
    apply geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hxy
    cases F <;> cases hx : Q.chi.colour x <;> cases hy : Q.chi.colour y <;> simp_all [InJ]
  have hjGram := same i j (Ne.symm hne) (iff_of_true hi hj)
  have nei (x y : Q.B) (hxy : x≠y) : ∃ k, (InJ Q F x ↔ ¬InJ Q F k) ∧ bf Q (simpleRoot x) (simpleRoot k) ≤ -(1/2:ℝ) := by
    obtain ⟨k,hk⟩ := neighbour_exists Q x y hxy
    have hb := hbound _ _ hk
    refine ⟨k,?_,hb⟩
    by_cases hx : InJ Q F x <;> by_cases hk' : InJ Q F k <;> simp_all only [not_true_eq_false,not_false_eq_true,iff_self]
    · have hh := same x k hk.ne (iff_of_true hx hk'); linarith only [hh,hbound x k hk]
    · have hh := same x k hk.ne (iff_of_false hx hk'); linarith only [hh,hbound x k hk]
  have both (k : Q.B) (hk : ¬InJ Q F k) :
      bf Q (simpleRoot i) (simpleRoot k) ≤ -(1/2:ℝ) ∧ bf Q (simpleRoot j) (simpleRoot k) ≤ -(1/2:ℝ) := by
    have hki : k≠i := fun h => hk (h ▸ hi)
    have hkj : k≠j := fun h => hk (h ▸ hj)
    have hfix := other_nodes_fixed Q hs.1 hu hL hno hne k hki hkj
    have eq := gram_opp Q i k
    rw [hfix] at eq
    change bf Q (simpleRoot j) (simpleRoot k) = _ at eq
    obtain ⟨l,hc,hl⟩ := nei k i hki
    have hlJ : InJ Q F l := by by_contra h; exact hk (hc.2 h)
    rw [pair_comm] at hl
    rcases hnodes l hlJ with e|e <;> subst l <;> constructor <;> linarith
  obtain ⟨k,hc,hk'⟩ := nei i j (Ne.symm hne)
  have hk := hc.mp hi
  have all (m : Q.B) (hm : ¬InJ Q F m) : m=k := by
    by_contra h
    obtain ⟨hik,hjk⟩ := both k hk
    obtain ⟨him,hjm⟩ := both m hm
    exact four_nodes_impossible Q i j k m (Ne.symm hne) (fun e => hk (e ▸ hi)) (fun e => hm (e ▸ hi))
      (fun e => hk (e ▸ hj)) (fun e => hm (e ▸ hj)) (Ne.symm h) hjGram
      (same k m (Ne.symm h) (iff_of_false hk hm)) hik him hjk hjm
  have hun : (Finset.univ : Finset Q.B)=insert k J := by
    ext m
    simp only [Finset.mem_univ,J,Finset.mem_insert,Finset.mem_filter,true_and,true_iff]
    by_cases hm : InJ Q F m
    · exact .inr hm
    · exact .inl (all m hm)
  have hkc : k ∉ J := fun h => hk (Finset.mem_filter.mp h).2
  have hcB : Fintype.card Q.B = 3 := by
    rw [←Finset.card_univ,hun,Finset.card_insert_of_notMem hkc,hJcard]
  apply hs.2.2.2.2.2.2.2.1
  refine ⟨node_mem_PhiL Q hs.2.2.2.2.2.1 (perpendicular_singleton Q hs hu hL hone),?_⟩
  change L.card=J.card
  omega

theorem adjacent_pair_bound (i j : Q.B) (h : (F16.coxeterGraph Q.M).Adj i j) :
    bf Q (simpleRoot i) (simpleRoot j) ≤ -(1/2:ℝ) := by
  have hn := Q.M.off_diagonal i j h.ne
  have htwo : Q.M.M i j ≠ 2 := by
    rcases h with ⟨_,ha|ha⟩
    · exact ha
    · have e := CoxeterMatrix.symmetric Q.M i j
      rwa [e]
  rw [bf,F16.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases hz : Q.M.M i j = 0
  · norm_num [hz]
  · have hthree : 3 ≤ Q.M.M i j := by omega
    have hden : (3:ℝ) ≤ (Q.M.M i j : ℝ) := by exact_mod_cast hthree
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / (Q.M.M i j : ℝ)) (y := Real.pi/3)
      (by positivity) (by linarith [Real.pi_pos]) (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hden)
    rw [Real.cos_pi_div_three] at hcos
    linarith

theorem singleton_opposition {F : Refl} {u b z : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hs : InScopeV Q F u L tb b z) (hu : u*u=1) (hL : L.card+1=Fintype.card Q.B)
    (hone : (sheetRoots Q F L z).card=1) : ∀ x, grp Q (longest Q.cs Set.univ) x = grp Q (vpr Q u z) x := by
  apply equal_actions_of_colour_negated Q F u z L hs.1 hu hL (singleton_without_minusOne Q hs hu hL hone)
    (perpendicular_singleton Q hs hu hL hone)
  intro i hi
  rw [longest_simple_opp,opposition_fixes_colour_of_neighbour_bound Q (adjacent_pair_bound Q) hs hu hL hone i hi]

end HXRF.LD3AAux

theorem unitProof_LD3A : HXLD3.LD3A := by
  apply HXRF.LD3AAux.unit_of_colour_and_opposition
  · intro Q F u L tb b z hs hu hL hnot
    exact HXRF.LD3AAux.colour_root_in_scope Q hs hL
  · intro Q F u L tb b z hs hu hL hone
    exact HXRF.LD3AAux.singleton_opposition Q hs hu hL hone

namespace HXRF.LD3BAux

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U04Aux
variable (Q : CoxFactor)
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

end U04Aux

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

theorem singleton_compl (L : Finset Q.B) (hn : L.card + 1 = Fintype.card Q.B) :
    ∃ k, Lᶜ = {k} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_compl]; omega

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

theorem root_unique (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G) (c : AtomOf (CPFVtx Q.B))
    (hU : {c} ∈ Ublk Q F u 1 L b) (x y : CPFVtx Q.B) (hx : x ∈ c.val) (hy : y ∈ c.val)
    (h : x.root = y.root) : x = y :=
  F16.cpf_root_injOn Q.cs Q.chi _ (atom_data Q F u L b c hU).1 _ hx _ hy h

theorem xv_cox (r : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true * Q.chi.prod false) r) =
      grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi r) := by
  let C := Q.chi.prod true * Q.chi.prod false
  have h := F16.one_sub_cox_bijective Q.cs Q.chi
  have sol (a) : xv Q.chi a - grp Q C (xv Q.chi a) = a := h.2 a
  apply h.1.1
  change xv Q.chi _ - grp Q C (xv Q.chi _) = grp Q C (xv Q.chi r) - grp Q C (grp Q C (xv Q.chi r))
  rw [sol,← map_sub,sol]

theorem vertex_ext {v w : CPFVtx Q.B} (hr : v.root = w.root) (hp : v.pt = w.pt) : v = w := by
  cases v; cases w; congr

def stepColour (n : ℕ) : Bool := decide (n % 2 = 1)

theorem colour_step (n : ℕ) : stepColour (n+1) = !(stepColour n) := by
  unfold stepColour
  by_cases h : n % 2 = 1
  · simp [h,show (n+1)%2 ≠ 1 by omega]
  · simp [h,show (n+1)%2 = 1 by omega]

noncomputable def prefixW (Q : CoxFactor) : ℕ → Q.G
  | 0 => 1
  | n+1 => prefixW Q n * Q.chi.prod (stepColour n)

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

theorem undo_white (x : Q.B →₀ ℝ) : grp Q (cw Q) (grp Q (cw Q) x) = x := by
  rw [← group_mul,show cw Q * cw Q = 1 from colour_invol Q false]; simp [grp]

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
end U09b2Aux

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

open U09b2Aux U09b3Aux HXLD3 F16.Glue

variable (Q : CoxFactor)

theorem bf_add_right (x y z : Q.B →₀ ℝ) : bf Q x (y+z) = bf Q x y + bf Q x z := map_add (F16.CoxeterMatrix.geometricForm Q.M x) y z
theorem bf_sub_right (x y z : Q.B →₀ ℝ) : bf Q x (y-z) = bf Q x y - bf Q x z := map_sub (F16.CoxeterMatrix.geometricForm Q.M x) y z
theorem bf_neg_right (x y : Q.B →₀ ℝ) : bf Q x (-y) = -bf Q x y := map_neg (F16.CoxeterMatrix.geometricForm Q.M x) y
theorem bf_smul_right (x y : Q.B →₀ ℝ) (t : ℝ) : bf Q x (t • y) = t * bf Q x y := by
  simp [bf]

theorem el_fixed (L : Finset Q.B) : eL Q L ∈ EL Q L := by
  apply (mem_EL Q L _).mpr
  intro i hi
  apply (simple_fix Q i _).mpr
  simp [eL_pair Q L (omega_exists Q), hi]

theorem invol_minus_iff (u : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hc : L.card + 1 = Fintype.card Q.B) (x : Q.B →₀ ℝ) :
    grp Q u x = -x ↔ bf Q (eL Q L) x = 0 := by
  have he := point_parabolic Q L (el_fixed Q L) hn.2.1
  have inv := geometricForm_geometricRepresentation Q.cs u (eL Q L) x
  change bf Q (grp Q u (eL Q L)) (grp Q u x) = bf Q (eL Q L) x at inv
  rw [he] at inv
  constructor
  · intro hx
    rw [hx] at inv
    simp only [bf,map_neg] at inv ⊢
    linarith
  · intro hx
    let y := grp Q u x + x
    have hy : y ∈ EL Q L := by
      apply (mem_EL Q L y).mpr
      apply ((hn.2.2 y).mp ?_).1
      change grp Q u (dlin Q 1 y) = y
      rw [show dlin Q 1 y = y from Finsupp.mapDomain_id]
      simp only [y,map_add,← group_mul,hu,one_apply,add_comm]
    obtain ⟨k,hk⟩ := singleton_compl Q L hc
    have hy' := el_line Q L hk hy
    have horth : bf Q (eL Q L) y = 0 := by
      change bf Q (eL Q L) (grp Q u x + x) = 0
      rw [bf_add_right,inv,hx,add_zero]
    have hself : bf Q y y = 0 := by
      calc
        bf Q y y = bf Q (bf Q y (simpleRoot k) • eL Q L) y := congrArg (fun a => bf Q a y) hy'
        _ = bf Q y (simpleRoot k) * bf Q (eL Q L) y := by simp [bf]
        _ = 0 := by rw [horth,mul_zero]
    have hzero : y = 0 := by
      by_contra h
      exact (ne_of_gt (geometricForm_pos Q.cs y h)) hself
    exact add_eq_zero_iff_eq_neg.mp hzero

theorem sheet_pair (L : Finset Q.B) {b g z : Q.G} (hm : IsBlockMin Q L b z)
    (hg : g ∈ parabolic Q.cs ↑L) (a : Q.B →₀ ℝ) :
    bf Q (eL Q L) (grp Q (g*b) (xv Q.chi a)) = bf Q (qv Q L z) (lam Q a) := by
  obtain ⟨g₀,h₀,ez⟩ := hm.1
  let p := g*b*cw Q
  have hp : p = (g*g₀⁻¹)*z := by dsimp [p]; rw [ez]; group
  have hE : grp Q p (qv Q L z) = eL Q L := by
    rw [hp,group_mul,qv,grp_inv_apply]
    exact point_parabolic Q L (el_fixed Q L) (Subgroup.mul_mem _ hg (Subgroup.inv_mem _ h₀))
  have hv : grp Q p (lam Q a) = grp Q (g*b) (xv Q.chi a) := by
    dsimp only [p]
    rw [group_mul,lam,undo_white]
  have h := geometricForm_geometricRepresentation Q.cs p (qv Q L z) (lam Q a)
  change bf Q (grp Q p _) (grp Q p _) = _ at h
  rwa [hE,hv] at h

theorem all_B_action (F : Refl) : BAction Q F := by
  cases F with
  | S => exact actionS Q
  | SR => exact actionSR_of_kappa Q (levels_kappa Q)

theorem fixed_value {F : Refl} {u b g : Q.G} {L : Finset Q.B} {A : AtomOf (CPFVtx Q.B)}
    (hf : FixedOn Q F u L b g A) :
    ∃ a, A.val = {sheetV Q (g*b) a} := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hf.1
  have hm : a ∈ A.val.image CPFVtx.root := ha ▸ Finset.mem_singleton_self _
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
  have same (x) (hx : x ∈ A.val) : x = sheetV Q (g*b) v.root := by
    have hr := Finset.mem_image_of_mem CPFVtx.root hx
    rw [ha,Finset.mem_singleton] at hr
    exact vertex_ext Q hr (by change x.pt = grp Q (g*b) (xv Q.chi v.root); rw [← hr]; exact hf.2.2 _ (Finset.mem_singleton_self _) x hx)
  exact ⟨v.root,Finset.Subset.antisymm (fun x hx => Finset.mem_singleton.mpr (same x hx))
    (Finset.singleton_subset_iff.mpr ((same v hv) ▸ hv))⟩

/-- On any sheet, the fixed atoms are singletons. Their labels are precisely the
opposite-colour perpendicular positive roots whose frame weights lie in the moving hyperplane. -/
theorem frames_iff (F : Refl) (u : Q.G) (L : Finset Q.B) {b g z : Q.G}
    (hn : IsNF Q L u 1) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z) (hg : g ∈ parabolic Q.cs ↑L)
    (a : Q.B →₀ ℝ) :
    (∃ A, FixedOn Q F u L b g A ∧ HasRoot Q A a) ↔
      InA Q F a ∧ bf Q (qv Q L z) (lam Q a) = 0 := by
  classical
  constructor
  · rintro ⟨A,hA,v,hv,rfl⟩
    have ha := fixed_A Q F u L b z hc A hA.2.1 hA.1 v.root ⟨v,hv,rfl⟩
    refine ⟨ha,?_⟩
    have hpt := hA.2.2 A (Finset.mem_singleton_self _) v hv
    have hnN := off_N Q hc hA.2.1 hv
    have hact := sheet_action Q (all_B_action Q F) (g*b) u hpt
      ((mem_aPos _ _).mpr (.inl ha.1)) hnN
    have he : pieceT Q (some F) u 1 v = v :=
      root_unique Q F u L b A hA.2.1 _ _ (stays Q hA.2.1 hv) hv
        ((congrArg CPFVtx.root hact).trans (cKb_fixed Q F ha))
    rw [← sheet_pair Q L hm hg, ← hpt]
    apply (invol_minus_iff Q u L hn hu hd v.pt).mp
    have eq := congrArg CPFVtx.pt (he.symm.trans hact)
    exact neg_eq_iff_eq_neg.mp eq.symm
  · rintro ⟨ha,hp⟩
    have ha' : a ∈ aPos Q.cs := (mem_aPos _ _).mpr (.inl ha.1)
    have hnN : ¬ NLabel Q F a := by
      rintro ⟨i,_,e⟩
      have hh := ha.1.2 i
      rw [e,Finsupp.neg_apply,simpleRoot_apply_self] at hh
      linarith
    rw [← sheet_pair Q L hm hg] at hp
    have he := (invol_minus_iff Q u L hn hu hd _).mpr hp
    have ht : pieceT Q (some F) u 1 (sheetV Q (g*b) a) = sheetV Q (g*b) a := by
      rw [sheet_action Q (all_B_action Q F) (g*b) u rfl ha' hnN]
      simp only [sheetV,cKb_fixed Q F ha,he,neg_neg]
    obtain ⟨A,hfix,hr,hU,hs⟩ := singleton_build Q F u b g L hg a ha' ht
    exact ⟨A,⟨hfix,hU,hs⟩,hr⟩

/-- Transport through alternating colours keeps proportional plane coordinates proportional. -/
theorem plane_transport {p t : Q.B →₀ ℝ} {μ : ℝ} (hP : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    {r s : Q.B →₀ ℝ} {c : ℝ} (hp : bf Q p r = c * bf Q p s)
    (ht : bf Q t r = c * bf Q t s) (n : ℕ) :
    bf Q p (transported Q n r) = c * bf Q p (transported Q n s) ∧
    bf Q t (transported Q n r) = c * bf Q t (transported Q n s) := by
  have move (d : Bool) (a x : Q.B →₀ ℝ) :
      bf Q a (grp Q (Q.chi.prod d) x) = bf Q (grp Q (Q.chi.prod d) a) x := by
    have e := geometricForm_geometricRepresentation Q.cs (Q.chi.prod d) a (grp Q (Q.chi.prod d) x)
    change bf Q (grp Q _ a) (grp Q _ (grp Q _ x)) = _ at e
    rw [← group_mul,colour_invol,one_apply] at e
    exact e.symm
  induction n with
  | zero => simpa [transported,prefixW,grp] using And.intro hp ht
  | succ n ih =>
    simp only [transport_succ,move]
    have hwa : grp Q (Q.chi.prod false) p = p+(2*μ) • t := hP.white_a
    have hwb : grp Q (Q.chi.prod false) t = -t := hP.white_b
    have hba : grp Q (Q.chi.prod true) p = -p := hP.black_a
    have hbb : grp Q (Q.chi.prod true) t = t+(2*μ) • p := hP.black_b
    cases stepColour n <;> simp only [hwa,hwb,hba,hbb,bf,map_add,LinearMap.add_apply,
      map_neg,LinearMap.neg_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at ih ⊢ <;>
      constructor <;> simp only [ih.1,ih.2] <;> ring

theorem plane_same_sign {p t : Q.B →₀ ℝ} {μ : ℝ} (hP : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    {F : Refl} {r s : Q.B →₀ ℝ} (hr : InA Q F r) (hs : InA Q F s) (n : ℕ) :
    F16.IsNonneg (transported Q n r) ↔ F16.IsNonneg (transported Q n s) := by
  have chamber (i : Q.B) : 0 < bf Q (p+t) (simpleRoot i) :=
    (pair_comm Q (simpleRoot i) (p+t)) ▸ (F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) hP i)
  have pairing (x : Q.B →₀ ℝ) (hx : x ∈ roots Q.cs) :
      F16.IsNonneg x ↔ 0 < bf Q (p+t) x := by
    refine ⟨fun h => positive_pair Q _ chamber _ ⟨hx,h⟩,fun pos => ?_⟩
    rcases sign_root Q hx with h | h
    · exact h
    · have hneg := positive_pair Q _ chamber (-x) ⟨(neg_mem_roots_iff _ _).mpr hx,
        fun i => by simpa using h i⟩
      rw [bf_neg_right] at hneg
      linarith
  let c := bf Q (p+t) r / bf Q (p+t) s
  have hpos := positive_pair Q _ chamber _ hs.1
  have hc : 0 < c := div_pos (positive_pair Q _ chamber _ hr.1) hpos
  have hsum : bf Q (p+t) r = c * bf Q (p+t) s := by dsimp [c]; field_simp
  have zpair (x : Q.B →₀ ℝ) (hx : InA Q F x) :
      match F with | .S => bf Q p x = 0 | .SR => bf Q t x = 0 := by
    have e (a : Q.B →₀ ℝ) (ha : cKb Q F a = -a) : bf Q a x = 0 := by
      have ee := geometricForm_geometricRepresentation Q.cs (cK Q F) a x
      change bf Q (cKb Q F a) (cKb Q F x) = bf Q a x at ee
      rw [ha,cKb_fixed Q F hx] at ee
      simp only [bf,map_neg,LinearMap.neg_apply] at ee ⊢
      linarith
    cases F with
    | S => exact e _ hP.black_a
    | SR => exact e _ hP.white_b
  simp only [bf,map_add,LinearMap.add_apply] at hsum
  have hcoords : bf Q p r = c * bf Q p s ∧ bf Q t r = c * bf Q t s := by
    have er := zpair r hr
    have es := zpair s hs
    cases F <;> simp_all [bf]
  obtain ⟨hp,ht⟩ := plane_transport Q hP hcoords.1 hcoords.2 n
  rw [pairing (transported Q n r) (geometricRepresentation_mem_roots Q.cs _ hr.1.1),
    pairing (transported Q n s) (geometricRepresentation_mem_roots Q.cs _ hs.1.1)]
  simp only [bf,map_add,LinearMap.add_apply] at hp ht ⊢
  rw [hp,ht,←mul_add]
  exact mul_pos_iff_of_pos_left hc

theorem unique_rank_one_positive (i : Q.B) (hall : ∀ j : Q.B, j = i)
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) : r = simpleRoot i := by
  obtain ⟨⟨w,j,rfl⟩,hp⟩ := hr
  have h := geometricForm_geometricRepresentation Q.cs w (simpleRoot j) (simpleRoot j)
  let x := grp Q w (simpleRoot j)
  have e : x = x i • simpleRoot i := by
    ext k; rw [hall k]; simp [simpleRoot]
  change bf Q x x = bf Q (simpleRoot j) (simpleRoot j) at h
  rw [e] at h
  simp only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul,geometricForm_simpleRoot_self,mul_one] at h
  have nn : 0 ≤ x i := hp i
  have one : x i = 1 := by nlinarith
  change x = simpleRoot i
  simpa [one] using e

/-- All positive roots perpendicular to the opposite colour cross the sign boundary
at the same alternating step. Distinct ones there are distinct simple roots of one colour. -/
theorem roots_orthogonal (F : Refl) {r s : Q.B →₀ ℝ} (hr : InA Q F r) (hs : InA Q F s)
    (hne : r ≠ s) : bf Q r s = 0 := by
  classical
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨p,t,μ,hP,_⟩
  · exact (hne ((unique_rank_one_positive Q i hi r hr.1).trans
      (unique_rank_one_positive Q i hi s hs.1).symm)).elim
  obtain ⟨sw⟩ := sweep_exists Q
  have hex : ∃ n, ¬F16.IsNonneg (transported Q n r) := ⟨_,last_negative Q sw r hr.1⟩
  let k := Nat.find hex
  have hk : ¬F16.IsNonneg (transported Q k r) := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    rintro h
    apply hk
    rw [h, show transported Q 0 r = r by simp [transported,prefixW,grp]]
    exact hr.1.2
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hpre : F16.IsNonneg (transported Q n r) := by
    by_contra hbad
    have le : k ≤ n := Nat.find_min' hex hbad
    omega
  rw [hn] at hk
  have hs' := (plane_same_sign Q hP hr hs n).mp hpre
  have hsbad := mt (plane_same_sign Q hP hr hs (n+1)).mpr hk
  rw [transport_succ] at hk hsbad
  obtain ⟨i,hi,ei⟩ := colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ hr.1.1,hpre⟩ hk
  obtain ⟨j,hj,ej⟩ := colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ hs.1.1,hs'⟩ hsbad
  have hi' := (untransport Q n).mp ei
  have hj' := (untransport Q n).mp ej
  have ij : i ≠ j := fun e => hne (hi'.trans (e ▸ hj'.symm))
  rw [hi',hj']
  exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans
    (geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi ij (hi.trans hj.symm))

theorem frames_label_unique {F : Refl} {u b g : Q.G} {L : Finset Q.B}
    {A : AtomOf (CPFVtx Q.B)} (hA : FixedOn Q F u L b g A) {a r : Q.B →₀ ℝ}
    (ha : HasRoot Q A a) (hr : HasRoot Q A r) : a = r := by
  obtain ⟨x,hx⟩ := fixed_value Q hA
  obtain ⟨v,hv,ev⟩ := ha
  obtain ⟨w,hw,ew⟩ := hr
  rw [←ev,←ew]
  rw [hx,Finset.mem_singleton] at hv hw
  rw [hv,hw]

theorem frames_two (F : Refl) (u : Q.G) (L : Finset Q.B) {b g z : Q.G}
    (hn : IsNF Q L u 1) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z) (hg : g ∈ parabolic Q.cs ↑L)
    {A C : AtomOf (CPFVtx Q.B)} (hAC : A ≠ C)
    (hA : FixedOn Q F u L b g A) (hC : FixedOn Q F u L b g C)
    (hall : ∀ D, FixedOn Q F u L b g D → D = A ∨ D = C) :
    ∃ a c : Q.B →₀ ℝ, HasRoot Q A a ∧ HasRoot Q C c ∧ a ≠ c ∧
      ∀ r, InA Q F r ∧ bf Q (qv Q L z) (lam Q r) = 0 ↔ r = a ∨ r = c := by
  obtain ⟨a,ha⟩ := fixed_value Q hA
  obtain ⟨c,hc'⟩ := fixed_value Q hC
  have har : HasRoot Q A a := ⟨sheetV Q (g*b) a,ha ▸ Finset.mem_singleton_self _,rfl⟩
  have hcr : HasRoot Q C c := ⟨sheetV Q (g*b) c,hc' ▸ Finset.mem_singleton_self _,rfl⟩
  refine ⟨a,c,har,hcr,?_,?_⟩
  · rintro rfl
    apply hAC
    cases A; cases C
    congr 1
    exact ha.trans hc'.symm
  · intro r
    rw [← frames_iff Q F u L hn hu hd hm hc hg r]
    constructor
    · rintro ⟨D,hD,hr⟩
      rcases hall D hD with rfl | rfl
      · exact Or.inl (frames_label_unique Q hD hr har)
      · exact Or.inr (frames_label_unique Q hD hr hcr)
    · rintro (rfl | rfl)
      · exact ⟨A,hA,har⟩
      · exact ⟨C,hC,hcr⟩

/-- Positive-root dominance on the stabilizer of a single frame weight. -/
def DominantAt (q a : Q.B →₀ ℝ) : Prop :=
  ∀ r, IsPosRoot Q r → bf Q r (lam Q a) = 0 → 0 ≤ bf Q r q

theorem fixed_old_of_not_dom {F : Refl} {u b z g : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {A : AtomOf (CPFVtx Q.B)} (hA : FixedOn Q F u L b g A) {a : Q.B →₀ ℝ}
    (ha : HasRoot Q A a) (h : ¬ DominantAt Q (qv Q L z) a) :
    {A} ∈ Oblk Q F u 1 L tb b := by
  classical
  unfold DominantAt at h
  push_neg at h
  obtain ⟨r,hr,he,hn⟩ := h
  apply earlier_of_old Q F u L tb b z ho hz A hA.2.1
  refine ⟨r,hr,?_,hn⟩
  intro x hx
  rw [frames_label_unique Q hA (show HasRoot Q A x.root from ⟨x,hx,rfl⟩) ha]
  exact he

theorem coord_nonneg_of_no_descent (F : Refl) (L : Finset Q.B) {z : Q.G}
    (hcore : ¬ JDescent Q F 1 z) (i : Q.B) (hi : InJ Q F i) :
    0 ≤ bf Q (qv Q L z) (simpleRoot i) := by
  have hle : Q.cs.length z ≤ Q.cs.length (z * Q.cs.simple i) := by
    by_contra! h
    exact hcore ⟨i,hi,h,h⟩
  have hlt : Q.cs.length z < Q.cs.length (z * Q.cs.simple i) := by
    rcases Q.cs.length_mul_simple z i with h | h <;> omega
  have hpos := F8.nonneg_of_length_lt Q.cs z i hlt
  have hm := geometricForm_geometricRepresentation Q.cs z (qv Q L z) (simpleRoot i)
  change bf Q (grp Q z (qv Q L z)) (grp Q z (simpleRoot i)) = _ at hm
  rw [qv,grp_inv_apply] at hm
  change bf Q (eL Q L) (grp Q z (simpleRoot i)) = bf Q (qv Q L z) (simpleRoot i) at hm
  rw [←hm,expand_pair]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hpos j)
    (by rw [eL_pair Q L (omega_exists Q)]; split <;> norm_num)

/-- For every fixed label, its support on J already lies in the moving hyperplane. -/
theorem model_on_support {F : Refl} {L : Finset Q.B} {z : Q.G} {a : Q.B →₀ ℝ}
    (hcore : ¬ JDescent Q F 1 z) (ha : InA Q F a) (hpair : bf Q (qv Q L z) (lam Q a) = 0)
    (j : Q.B) (hj : InJ Q F j) (hn : a j ≠ 0) : bf Q (qv Q L z) (simpleRoot j) = 0 := by
  classical
  have hzero : bf Q (qv Q L z) (partJ Q F a) = 0 := by
    rw [lam_tie Q F ha,lamFix,bf_smul_right] at hpair
    exact (mul_eq_zero.mp hpair).resolve_left (by cases F <;> norm_num [epsJ])
  rw [expand_pair] at hzero
  have nonneg (i : Q.B) : 0 ≤ partJ Q F a i * bf Q (qv Q L z) (simpleRoot i) := by
    by_cases hi : InJ Q F i
    · simpa [partJ,Finsupp.filter_apply,hi] using mul_nonneg (ha.1.2 i) (coord_nonneg_of_no_descent Q F L hcore i hi)
    · simp [partJ,Finsupp.filter_apply,hi]
  have hle := Finset.single_le_sum (f := fun i => partJ Q F a i * bf Q (qv Q L z) (simpleRoot i))
    (fun i _ => nonneg i) (Finset.mem_univ j)
  rw [hzero] at hle
  have he := le_antisymm hle (nonneg j)
  simpa [partJ,Finsupp.filter_apply,hj,hn] using he

theorem el_ne_zero (L : Finset Q.B) (hd : L.card + 1 = Fintype.card Q.B) : eL Q L ≠ 0 := by
  obtain ⟨k,hk⟩ := singleton_compl Q L hd
  have hnk := Finset.mem_compl.mp (hk ▸ Finset.mem_singleton_self k : k ∈ Lᶜ)
  have h := eL_pair Q L (omega_exists Q) k
  simp [hnk] at h
  intro he
  simp [he,bf] at h

theorem qv_ne_zero (L : Finset Q.B) (z : Q.G) (hd : L.card + 1 = Fintype.card Q.B) :
    qv Q L z ≠ 0 := by
  intro h
  apply el_ne_zero Q L hd
  simpa [qv,grp_inv_apply] using congrArg (grp Q z) h

theorem axis_fixed {L : Finset Q.B} {u z : Q.G} (hn : IsNF Q L u 1) :
    grp Q (vpr Q u z) (qv Q L z) = qv Q L z := by
  have he := point_parabolic Q L (el_fixed Q L) hn.2.1
  simp only [vpr,group_mul,qv,grp_inv_apply,he]

theorem axis_minus_iff {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1) (hu : u*u=1)
    (hd : L.card + 1 = Fintype.card Q.B) (x : Q.B →₀ ℝ) :
    grp Q (vpr Q u z) x = -x ↔ bf Q (qv Q L z) x = 0 := by
  have eq := geometricForm_geometricRepresentation Q.cs z (qv Q L z) x
  change bf Q (grp Q z (qv Q L z)) (grp Q z x) = _ at eq
  rw [qv,grp_inv_apply] at eq
  change bf Q (eL Q L) (grp Q z x) = bf Q (qv Q L z) x at eq
  rw [←eq,←invol_minus_iff Q u L hn hu hd]
  have e : grp Q z (grp Q (vpr Q u z) x) = grp Q u (grp Q z x) := by
    simp [vpr,group_mul,grp_inv_apply]
  rw [←e,←map_neg]
  exact (geometricRepresentation_apply_injective Q.cs z).eq_iff.symm

theorem parallel_of_orthogonal_ker {p r : Q.B →₀ ℝ} (hp : p ≠ 0)
    (hr : ∀ x, bf Q p x = 0 → bf Q r x = 0) :
    ∃ t : ℝ, r = t • p := by
  have pos : 0 < bf Q p p := geometricForm_pos Q.cs p hp
  let t := bf Q r p / bf Q p p
  refine ⟨t,pair_ext Q (fun i => ?_)⟩
  let a : Q.B →₀ ℝ := simpleRoot i
  let c := bf Q p a / bf Q p p
  have hc : bf Q p (a - c • p) = 0 := by
    rw [bf_sub_right,bf_smul_right]
    dsimp [c]; field_simp <;> ring
  have he := hr _ hc
  rw [bf_sub_right,bf_smul_right,sub_eq_zero] at he
  change bf Q r a = bf Q (t • p) a
  rw [he]
  simp only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul,t,c]
  ring

theorem old_negative_axis {F : Refl} {u b z g : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hn : IsNF Q L u 1) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (ho : IsBlockOrder Q L tb) (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z)
    (hg : g ∈ parabolic Q.cs ↑L) {A : AtomOf (CPFVtx Q.B)} (hA : FixedOn Q F u L b g A)
    {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) {s : ℝ} (hs : s < 0) (haxis : qv Q L z = s • r) :
    {A} ∈ Oblk Q F u 1 L tb b := by
  apply earlier_of_old Q F u L tb b z ho hm A hA.2.1
  refine ⟨r,hr,?_,?_⟩
  · intro x hx
    have h := ((frames_iff Q F u L hn hu hd hm hc hg x.root).mp ⟨A,hA,x,hx,rfl⟩).2
    rw [haxis] at h
    have hmul : s * bf Q r (lam Q x.root) = 0 := by simpa [bf] using h
    exact (mul_eq_zero.mp hmul).resolve_left hs.ne
  · rw [haxis,bf_smul_right]
    exact mul_neg_of_neg_of_pos hs (geometricForm_pos Q.cs r (root_ne_zero' Q hr.1))

/-- The remaining chamber comparison, expressed wholly in terms of roots and weights. -/
def TwoLocal (Q : CoxFactor) (F : Refl) (L : Finset Q.B) (z : Q.G) : Prop :=
  ∀ a c : Q.B →₀ ℝ, a ≠ c →
    (∀ r, InA Q F r ∧ bf Q (qv Q L z) (lam Q r) = 0 ↔ r = a ∨ r = c) →
    DominantAt Q (qv Q L z) a → DominantAt Q (qv Q L z) c →
    ∀ γ, IsPosRoot Q γ → 0 ≤ bf Q γ (qv Q L z)

theorem cases_of_local (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (h : InScopeV Q F u L tb b z) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (hlocal : TwoLocal Q F L z) {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L)
    {A C : AtomOf (CPFVtx Q.B)} (hne : A ≠ C) (hf : FixedOn Q F u L b g A)
    (hc : FixedOn Q F u L b g C) (hall : ∀ D, FixedOn Q F u L b g D → D = A ∨ D = C) :
    {A} ∈ Oblk Q F u 1 L tb b ∨ {C} ∈ Oblk Q F u 1 L tb b := by
  classical
  obtain ⟨hn,_,_,ho,hm,hcore,hz,_,_⟩ := h
  obtain ⟨a,c,ha,hr,hac,hR⟩ := frames_two Q F u L hn hu hd hm hcore hg hne hf hc hall
  by_cases h1 : DominantAt Q (qv Q L z) a
  · by_cases h2 : DominantAt Q (qv Q L z) c
    · obtain ⟨γ,hγ,hneg⟩ := exists_negative_pair Q L hm hz
      exact ((hlocal a c hac hR h1 h2 γ hγ).not_gt hneg).elim
    · exact Or.inr (fixed_old_of_not_dom Q ho hm hc hr h2)
  · exact Or.inl (fixed_old_of_not_dom Q ho hm hf ha h1)

/-- A root on the fixed line gives a group element acting by minus the identity:
compose its reflection with the involution, which negates the perpendicular hyperplane. -/
theorem minusOne_of_root_axis {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) {t : ℝ} (he : qv Q L z = t • r) : HasMinusOne Q := by
  obtain ⟨w,i,ei⟩ := hr
  let s := w * Q.cs.simple i * w⁻¹
  have actr (x : Q.B →₀ ℝ) : grp Q s x = x - (2 * bf Q r x) • r := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹) x = _
    rw [geometricRepresentation_conj_apply,ei]
    rfl
  have unit : bf Q r r = 1 := by
    rw [←ei]
    exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans (geometricForm_simpleRoot_self _)
  have ht : t ≠ 0 := fun h => qv_ne_zero Q L z hd (by simpa [h] using he)
  have hf := axis_fixed Q (z := z) hn
  rw [he,map_smul] at hf
  have fixr : grp Q (vpr Q u z) r = r := by
    have hh : t • (grp Q (vpr Q u z) r - r) = 0 := by rw [smul_sub,hf,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left ht)
  refine ⟨vpr Q u z * s, fun x => ?_⟩
  let c := bf Q r x
  have hperp : bf Q (qv Q L z) (x - c • r) = 0 := by
    rw [he]
    have hy : bf Q r (x - c • r) = 0 := by simp [bf_sub_right,bf_smul_right,unit,c]
    simpa only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_zero] using congrArg (t * ·) hy
  have hneg := (axis_minus_iff Q z hn hu hd (x-c • r)).mpr hperp
  rw [map_sub,map_smul,fixr] at hneg
  rw [group_mul,actr,map_sub,map_smul,fixr]
  change _ - (2*c) • r = _
  rw [show (2*c) • r = c • r + c • r by rw [two_mul,add_smul],← sub_sub,hneg]
  abel

theorem root_perp_of_fixer (U : Submodule ℝ (Q.B →₀ ℝ)) {v : Q.G} (hv : v ≠ 1)
    (hfix : ∀ x ∈ U, grp Q v x = x) :
    ∃ r ∈ roots Q.cs, ∀ x ∈ U, bf Q r x = 0 := by
  classical
  obtain ⟨p,hp,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs p
  let v' := w*v*w⁻¹
  have hh : grp Q v' (grp Q w p) = grp Q w p := by
    change grp Q (w*v*w⁻¹) (grp Q w p) = _
    rw [group_mul,show grp Q w⁻¹ (grp Q w p) = p from geometricRepresentation_inv_apply_apply Q.cs w p,
      group_mul,hfix _ hp]
  have hmem := (F9.Glue.fix_iff_mem_parabolic Q.cs hw v').mp hh
  obtain ⟨i,hi⟩ : (F9.wallIndices Q.M (grp Q w p)).Nonempty := by
    by_contra h
    have E := Set.not_nonempty_iff_eq_empty.mp h
    change v' ∈ parabolic Q.cs (F9.wallIndices Q.M (grp Q w p)) at hmem
    rw [E] at hmem
    have hbot : parabolic Q.cs ∅ ≤ (⊥ : Subgroup Q.G) :=
      (parabolic_le_iff Q.cs).mpr (by simp)
    have e : v' = 1 := hbot hmem
    apply hv
    calc
      v = w⁻¹*v'*w := by dsimp [v']; group
      _ = 1 := by simp [e]
  let r := grp Q w⁻¹ (simpleRoot i)
  let s := w⁻¹ * Q.cs.simple i * w
  have hr : r ∈ roots Q.cs := ⟨w⁻¹,i,rfl⟩
  have rule (x : Q.B →₀ ℝ) : grp Q s x = x - (2*bf Q r x) • r := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (w⁻¹ * Q.cs.simple i * w) x = _
    simpa [r,grp,bf] using geometricRepresentation_conj_apply Q.cs w⁻¹ i x
  have hzero : bf Q r p = 0 := by
    have he := geometricForm_geometricRepresentation Q.cs w r p
    change bf Q (grp Q w (grp Q w⁻¹ (simpleRoot i))) (grp Q w p) = _ at he
    rw [grp_inv_apply] at he
    exact he.symm.trans hi
  have hgen' := hgen s ⟨w⁻¹,i,by simp [s]⟩ (by change grp Q s p = p; rw [rule,hzero]; simp)
  refine ⟨r,hr,fun x hx => ?_⟩
  have eq := hgen' x hx
  change grp Q s x = x at eq
  rw [rule,sub_eq_self] at eq
  have hz := (smul_eq_zero.mp eq).resolve_right (root_ne_zero' Q hr)
  linarith

/-- The two cases of the blueprint coincide precisely with the presence or absence
of a positive root on the transverse line. -/
theorem axis_cases {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) :
    HasMinusOne Q ↔ ∃ r, IsPosRoot Q r ∧ ∃ t : ℝ, t ≠ 0 ∧ qv Q L z = t • r := by
  classical
  let q := qv Q L z
  have hq : q ≠ 0 := qv_ne_zero Q L z hd
  constructor
  · rintro ⟨m,hm⟩
    let v := m * vpr Q u z
    have hv : v ≠ 1 := by
      intro bad
      have ee : grp Q v q = -q := by
        rw [show v = m*vpr Q u z from rfl,group_mul,hm,axis_fixed Q hn]
      rw [bad,one_apply] at ee
      apply hq
      ext i
      have h := congrArg (fun a : Q.B →₀ ℝ => a i) ee
      change q i = -(q i) at h
      change q i = 0
      linarith
    have hfix (x : Q.B →₀ ℝ) (hx : x ∈ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M q)) : grp Q v x = x := by
      change bf Q (qv Q L z) x = 0 at hx
      rw [show v = m*vpr Q u z from rfl,group_mul,hm,(axis_minus_iff Q z hn hu hd x).mpr hx,neg_neg]
    obtain ⟨r,hr,hper⟩ := root_perp_of_fixer Q _ hv hfix
    have hper' : ∀ x, bf Q q x = 0 → bf Q r x = 0 := hper
    obtain ⟨s,hs⟩ := parallel_of_orthogonal_ker Q hq hper'
    have hsn : s ≠ 0 := fun e => root_ne_zero' Q hr (by simpa [e] using hs)
    have eq : q = s⁻¹ • r := by rw [hs,smul_smul,inv_mul_cancel₀ hsn,one_smul]
    rcases sign_root Q hr with hpos | hneg
    · exact ⟨r,⟨hr,hpos⟩,s⁻¹,inv_ne_zero hsn,eq⟩
    · refine ⟨-r,⟨(neg_mem_roots_iff _ _).mpr hr,fun i => by simpa using hneg i⟩,
        -(s⁻¹),neg_ne_zero.mpr (inv_ne_zero hsn),?_⟩
      simpa using eq
  · rintro ⟨r,hr,t,_,e⟩
    exact minusOne_of_root_axis Q z hn hu hd hr.1 e

theorem el_stabilizer (L : Finset Q.B) (w : Q.G) :
    grp Q w (eL Q L) = eL Q L ↔ w ∈ parabolic Q.cs ↑L := by
  have hc (i : Q.B) : bf Q (simpleRoot i) (eL Q L) = if i ∈ L then 0 else 1 := by
    rw [pair_comm,eL_pair Q L (omega_exists Q)]
  have hd : eL Q L ∈ F8.closedChamber Q.M := by
    intro i; change 0 ≤ bf Q (simpleRoot i) _
    rw [hc]; split <;> norm_num
  have he : F9.wallIndices Q.M (eL Q L) = (↑L : Set Q.B) := by
    ext i; change bf Q (simpleRoot i) _ = 0 ↔ i ∈ L
    rw [hc]; by_cases h : i ∈ L <;> simp [h]
  have hh := F9.Glue.fix_iff_mem_parabolic Q.cs hd w
  rw [he] at hh
  exact hh

/-- An element of the weight stabilizer carrying q back to the dominant axis
places the fixed atom on a sheet of the first block. -/
theorem old_of_dominant_axis_orbit {F : Refl} {u b z g : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (ho : IsBlockOrder Q L tb) (hm : IsBlockMin Q L b z) (hz : z ≠ 1)
    (hg : g ∈ parabolic Q.cs ↑L) {A : AtomOf (CPFVtx Q.B)} (hA : FixedOn Q F u L b g A)
    {a : Q.B →₀ ℝ} (ha : HasRoot Q A a) (v : Q.G) (hv : grp Q v (lam Q a) = lam Q a)
    (hq : grp Q v (qv Q L z) = eL Q L) : {A} ∈ Oblk Q F u 1 L tb b := by
  classical
  obtain ⟨g₀,h₀,ez⟩ := hm.1
  have hin : v*z⁻¹ ∈ parabolic Q.cs ↑L := (el_stabilizer Q L _).mp (by rw [group_mul]; exact hq)
  let p := g*b*cw Q
  let w := p*v⁻¹
  have hw : w ∈ parabolic Q.cs ↑L := by
    have e : w = (g*g₀⁻¹)*(v*z⁻¹)⁻¹ := by dsimp [w,p]; rw [ez]; group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (Subgroup.inv_mem _ h₀)) (Subgroup.inv_mem _ hin)
  have hk : kap Q L (cw Q) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le ⟨1,Subgroup.one_mem _,by simp [cw,colour_invol,Q.cs.length_one]⟩
  have hlt : tb (cw Q) < tb b := ho.2 _ _ (by
    rw [hk,←hm.2]; exact Nat.pos_of_ne_zero (fun e => hz (Q.cs.length_eq_zero_iff.mp e)))
  have hi : grp Q v⁻¹ (lam Q a) = lam Q a := by
    calc
      _ = grp Q v⁻¹ (grp Q v (lam Q a)) := congrArg (grp Q v⁻¹) hv.symm
      _ = _ := geometricRepresentation_inv_apply_apply Q.cs _ _
  refine Finset.mem_filter.mpr ⟨hA.2.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA.2.1).1,
    cw Q,hlt,w,hw,?_⟩⟩
  intro B hB x hx
  obtain rfl := Finset.mem_singleton.mp hB
  have ex := frames_label_unique Q hA (show HasRoot Q _ x.root from ⟨x,hx,rfl⟩) ha
  rw [hA.2.2 _ (Finset.mem_singleton_self _) x hx,ex,group_mul Q w (cw Q)]
  change grp Q (g*b) (xv Q.chi a) = grp Q (p*v⁻¹) (lam Q a)
  rw [group_mul Q p v⁻¹,hi]
  change _ = grp Q ((g*b)*cw Q) (grp Q (cw Q) (xv Q.chi a))
  rw [group_mul Q (g*b) (cw Q),undo_white]

theorem frames_of_model (F : Refl) (u : Q.G) (L : Finset Q.B) {b g z : Q.G}
    (hn : IsNF Q L u 1) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z) (hg : g ∈ parabolic Q.cs ↑L)
    (hJ : ∀ i, InJ Q F i → bf Q (qv Q L z) (simpleRoot i) = 0) (a : Q.B →₀ ℝ) :
    (∃ A, FixedOn Q F u L b g A ∧ HasRoot Q A a) ↔ InA Q F a := by
  rw [frames_iff Q F u L hn hu hd hm hc hg]
  refine ⟨And.left,fun ha => ⟨ha,?_⟩⟩
  rw [lam_tie Q F ha,lamFix,bf_smul_right,expand_pair]
  suffices H : ∀ i ∈ (Finset.univ : Finset Q.B),
      partJ Q F a i * bf Q (qv Q L z) (simpleRoot i) = 0 by rw [Finset.sum_eq_zero H,mul_zero]
  intro i _
  by_cases hi : InJ Q F i
  · rw [hJ i hi,mul_zero]
  · simp [partJ,Finsupp.filter_apply,hi]

theorem fixed_labels_orthogonal {F : Refl} {u b z g : Q.G} {L : Finset Q.B}
    (hc : IsCoreBlock Q F u 1 L b z) {A C : AtomOf (CPFVtx Q.B)}
    (hf : FixedOn Q F u L b g A) (hC : FixedOn Q F u L b g C) (hne : A ≠ C)
    {a c : Q.B →₀ ℝ} (ha : HasRoot Q A a) (hr : HasRoot Q C c) : bf Q a c = 0 := by
  apply roots_orthogonal Q F (fixed_A Q F u L b z hc A hf.2.1 hf.1 a ha)
    (fixed_A Q F u L b z hc C hC.2.1 hC.1 c hr)
  rintro rfl
  obtain ⟨a',ha'⟩ := fixed_value Q hf
  obtain ⟨c',hc'⟩ := fixed_value Q hC
  have ea := frames_label_unique Q hf ha (show HasRoot Q A a' from
    ⟨sheetV Q (g*b) a',ha' ▸ Finset.mem_singleton_self _,rfl⟩)
  have ec := frames_label_unique Q hC hr (show HasRoot Q C c' from
    ⟨sheetV Q (g*b) c',hc' ▸ Finset.mem_singleton_self _,rfl⟩)
  rw [←ea] at ha'
  rw [←ec] at hc'
  apply hne
  cases A; cases C; congr 1
  exact ha'.trans hc'.symm

/-- On the perpendicular positive roots the frame weights are diagonal for the form. -/
theorem chamber_pair (F : Refl) {a c : Q.B →₀ ℝ} (ha : InA Q F a) (hc : InA Q F c) :
    bf Q (lam Q a) c = epsJ F / 2 * bf Q a c := by
  have hcol := lam_cKb Q F a
  rw [cKb_fixed Q F ha] at hcol
  have hmov := neg_eq_iff_eq_neg.mp hcol.symm
  have hinv := geometricForm_geometricRepresentation Q.cs (cK Q F) (lam Q a) c
  change bf Q (cKb Q F (lam Q a)) (cKb Q F c) = _ at hinv
  rw [cKb_fixed Q F hc] at hinv
  have eq := congrArg (fun x => bf Q x c) (lam_equation Q a)
  cases F <;>
    simp only [cKb,cK,col,epsJ,bf,map_sub,LinearMap.sub_apply] at hinv hmov eq ⊢ <;>
    rw [hmov] at eq <;> simp only [map_neg,LinearMap.neg_apply] at eq <;> linarith

theorem chamber_other (F : Refl) {a c : Q.B →₀ ℝ} (ha : InA Q F a) (hc : InA Q F c) (hne : a ≠ c) :
    bf Q c (lam Q a) = 0 := by
  rw [pair_comm,chamber_pair Q F ha hc,roots_orthogonal Q F ha hc hne,mul_zero]

theorem old_of_other_negative {F : Refl} {u b z g : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (ho : IsBlockOrder Q L tb) (hm : IsBlockMin Q L b z) (hcore : IsCoreBlock Q F u 1 L b z)
    {A : AtomOf (CPFVtx Q.B)} (hf : FixedOn Q F u L b g A) {a c : Q.B →₀ ℝ}
    (ha : HasRoot Q A a) (hc : InA Q F c) (hne : a ≠ c)
    (hneg : bf Q c (qv Q L z) < 0) : {A} ∈ Oblk Q F u 1 L tb b := by
  apply fixed_old_of_not_dom Q ho hm hf ha
  intro h
  have har := fixed_A Q F u L b z hcore A hf.2.1 hf.1 a ha
  exact hneg.not_ge (h c hc.1 (chamber_other Q F har hc hne))

/-- In the outer-reflection case a regular point can be chosen on the transverse
wall. This uses genericity only among the reflections of the finite group. -/
theorem regular_on_axis_wall {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) (ho : ¬ HasMinusOne Q) :
    ∃ p : Q.B →₀ ℝ, bf Q (qv Q L z) p = 0 ∧ ∀ r ∈ roots Q.cs, bf Q r p ≠ 0 := by
  let q := qv Q L z
  let U := LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M q)
  obtain ⟨p,hp,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  refine ⟨p,hp,?_⟩
  intro r hr hzero
  obtain ⟨w,i,he⟩ := hr
  let s := w * Q.cs.simple i * w⁻¹
  have rule (x : Q.B →₀ ℝ) : grp Q s x = x - (2 * bf Q r x) • r := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple i * w⁻¹) x = _
    rw [geometricRepresentation_conj_apply,he]
    rfl
  have hs := hgen s ⟨w,i,rfl⟩ (by change grp Q s p = p; rw [rule,hzero]; simp)
  have hrn : r ≠ 0 := root_ne_zero' Q ⟨w,i,he⟩
  have horth (x : Q.B →₀ ℝ) (hx : bf Q q x = 0) : bf Q r x = 0 := by
    have ex := hs x hx
    change grp Q s x = x at ex
    rw [rule,sub_eq_self] at ex
    have hh := (smul_eq_zero.mp ex).resolve_right hrn
    linarith
  obtain ⟨t,ht⟩ := parallel_of_orthogonal_ker Q (qv_ne_zero Q L z hd) horth
  have ht0 : t ≠ 0 := fun en => hrn (by simpa [en] using ht)
  apply ho (minusOne_of_root_axis Q z hn hu hd (r := r) ⟨w,i,he⟩ (t := t⁻¹) ?_)
  rw [ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]

theorem outer_to_chamber {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) (ho : ¬ HasMinusOne Q) :
    ∃ (g : Q.G) (x : Q.B →₀ ℝ), (∀ i, 0 < bf Q (simpleRoot i) x) ∧
      grp Q (g*vpr Q u z*g⁻¹) x = -x := by
  obtain ⟨p,hp,hreg⟩ := regular_on_axis_wall Q z hn hu hd ho
  obtain ⟨g,hg⟩ := F8.exists_mem_closedChamber Q.cs p
  refine ⟨g,grp Q g p,fun i => lt_of_le_of_ne (hg i) ?_,?_⟩
  · intro he
    let r := grp Q g⁻¹ (simpleRoot i)
    apply hreg r ⟨g⁻¹,i,rfl⟩
    have eq := geometricForm_geometricRepresentation Q.cs g r p
    change bf Q (grp Q g (grp Q g⁻¹ (simpleRoot i))) (grp Q g p) = _ at eq
    rw [grp_inv_apply] at eq
    exact eq.symm.trans he.symm
  · rw [group_mul,show grp Q g⁻¹ (grp Q g p) = p from geometricRepresentation_inv_apply_apply Q.cs g p,
      group_mul,(axis_minus_iff Q z hn hu hd p).mpr hp,map_neg]

/-- A regular point of the outer wall can be chosen in a chamber incident to
any prescribed point y of that wall. -/
theorem regular_incident {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) (ho : ¬ HasMinusOne Q)
    {y : Q.B →₀ ℝ} (hy : bf Q (qv Q L z) y = 0) :
    ∃ (g : Q.G) (x : Q.B →₀ ℝ), (∀ i, 0 < bf Q (simpleRoot i) x) ∧
      grp Q (g*vpr Q u z*g⁻¹) x = -x ∧ grp Q g y ∈ F8.closedChamber Q.M := by
  classical
  letI := Fintype.ofFinite Q.G
  obtain ⟨p,hp,hreg⟩ := regular_on_axis_wall Q z hn hu hd ho
  let root (i : Q.G × Q.B) := grp Q i.1 (simpleRoot i.2)
  let bound (r : Q.B →₀ ℝ) := (|bf Q r p| + 1) / |bf Q r y|
  let c : ℝ := 1 + ∑ i : Q.G × Q.B, bound (root i)
  have large (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) : bound r < c := by
    obtain ⟨w,i,eq⟩ := hr
    have nonneg (j : Q.G × Q.B) : 0 ≤ bound (root j) := by dsimp [bound]; positivity
    have h := Finset.single_le_sum (f := fun j => bound (root j)) (fun j _ => nonneg j)
      (Finset.mem_univ (w,i))
    change bound (grp Q w (simpleRoot i)) ≤ _ at h
    change grp Q w (simpleRoot i) = r at eq
    rw [eq] at h
    dsimp only [c]; linarith
  let p' := c • y + p
  have e (r : Q.B →₀ ℝ) : bf Q r p' = c * bf Q r y + bf Q r p := by
    rw [show p' = c • y + p from rfl,bf_add_right,bf_smul_right]
  have control (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
      bf Q r p' ≠ 0 ∧ (0 < bf Q r p' → 0 ≤ bf Q r y) := by
    rw [e]
    by_cases h : bf Q r y = 0
    · simp [h,hreg _ hr]
    have H := (div_lt_iff₀ (abs_pos.mpr h)).mp (large r hr)
    rcases lt_or_gt_of_ne h with hn | hp
    · rw [abs_of_neg hn] at H
      have ne : c * bf Q r y + bf Q r p < 0 := by
        nlinarith [le_abs_self (bf Q r p)]
      exact ⟨ne.ne,fun h => (ne.not_gt h).elim⟩
    · rw [abs_of_pos hp] at H
      have ne : 0 < c * bf Q r y + bf Q r p := by
        linarith [neg_abs_le (bf Q r p)]
      exact ⟨ne.ne',fun _ => hp.le⟩
  obtain ⟨g,hg⟩ := F8.exists_mem_closedChamber Q.cs p'
  have move (i : Q.B) (v : Q.B →₀ ℝ) :
      bf Q (simpleRoot i) (grp Q g v) = bf Q (grp Q g⁻¹ (simpleRoot i)) v := by
    have eq := geometricForm_geometricRepresentation Q.cs g (grp Q g⁻¹ (simpleRoot i)) v
    change bf Q (grp Q g (grp Q g⁻¹ _)) (grp Q g v) = _ at eq
    rwa [grp_inv_apply] at eq
  have interior (i : Q.B) : 0 < bf Q (simpleRoot i) (grp Q g p') := by
    apply lt_of_le_of_ne (show 0 ≤ bf Q (simpleRoot i) (grp Q g p') from hg i)
    rw [move]
    exact Ne.symm (control _ ⟨g⁻¹,i,rfl⟩).1
  refine ⟨g,grp Q g p',interior,?_,?_⟩
  · have h0 : bf Q (qv Q L z) p' = 0 := by rw [e,hy,hp,mul_zero,zero_add]
    rw [group_mul,show grp Q g⁻¹ (grp Q g p') = p' from geometricRepresentation_inv_apply_apply Q.cs g p',
      group_mul,(axis_minus_iff Q z hn hu hd p').mpr h0,map_neg]
  · intro i
    change 0 ≤ bf Q (simpleRoot i) (grp Q g y)
    rw [move]
    exact (control _ ⟨g⁻¹,i,rfl⟩).2 (move i p' ▸ interior i)

def ReversesChamber (v : Q.G) : Prop :=
  ∃ x : Q.B →₀ ℝ, (∀ i, 0 < bf Q (simpleRoot i) x) ∧ grp Q v x = -x

theorem reverses_sends_negative {v : Q.G} (hv : ReversesChamber Q v) {r : Q.B →₀ ℝ}
    (hr : IsPosRoot Q r) : ∀ i, grp Q v r i ≤ 0 := by
  obtain ⟨x,hx,ex⟩ := hv
  have hp (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) : 0 < bf Q x r :=
    positive_pair Q x (fun i => by rw [pair_comm]; exact hx i) r hr
  refine (sign_root Q (geometricRepresentation_mem_roots Q.cs v hr.1)).resolve_left ?_
  intro h
  have h₁ := hp _ ⟨geometricRepresentation_mem_roots Q.cs v hr.1,h⟩
  have h₂ := hp r hr
  have e := geometricForm_geometricRepresentation Q.cs v x r
  change bf Q (grp Q v x) (grp Q v r) = _ at e
  rw [ex] at e
  simp only [bf,grp,map_neg,LinearMap.neg_apply] at e h₁ h₂
  linarith

theorem chamber_reverser_unique {v w : Q.G} (hv : ReversesChamber Q v)
    (hw : ReversesChamber Q w) : v = w := by
  have hwinv : ReversesChamber Q w⁻¹ := by
    obtain ⟨x,hx,he⟩ := hw
    refine ⟨x,hx,?_⟩
    have eq := congrArg (grp Q w⁻¹) he
    rw [map_neg,show grp Q w⁻¹ (grp Q w x) = x from geometricRepresentation_inv_apply_apply Q.cs w x] at eq
    exact neg_eq_iff_eq_neg.mp eq.symm
  let k := w⁻¹*v
  have allpos (i : Q.B) : F16.IsNonneg (grp Q k (simpleRoot i)) := by
    let r := grp Q v (simpleRoot i)
    have hr : r ∈ roots Q.cs := ⟨v,i,rfl⟩
    have hpos : IsPosRoot Q (simpleRoot i) := ⟨simpleRoot_mem_roots Q.cs i,by
      intro j; simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num⟩
    have hneg := reverses_sends_negative Q hv hpos
    have hn : IsPosRoot Q (-r) := ⟨(neg_mem_roots_iff _ _).mpr hr,fun j => by simpa [r] using hneg j⟩
    have h' := reverses_sends_negative Q hwinv hn
    intro j
    simpa [k,group_mul,r] using h' j
  by_contra h
  have hk : k ≠ 1 := by intro hk; exact h (inv_mul_eq_one.mp hk).symm
  obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one hk
  have hshort : k*Q.cs.simple i*Q.cs.simple i = k := by rw [mul_assoc k,Q.cs.simple_mul_simple_self,mul_one]
  have hneg := nonneg_of_length_lt Q.cs (k*Q.cs.simple i) i (by rw [hshort]; exact hi)
  rw [geometricRepresentation_mul_simple_simpleRoot] at hneg
  have ez : grp Q k (simpleRoot i) = 0 := by
    ext j; exact le_antisymm (by simpa [grp] using hneg j) (allpos i j)
  exact root_ne_zero' Q ⟨k,i,rfl⟩ ez

theorem dominant_orbit_unique {x y : Q.B →₀ ℝ} (hx : x ∈ F8.closedChamber Q.M)
    (hy : y ∈ F8.closedChamber Q.M) (v : Q.G) (he : grp Q v x = y) : x = y := by
  have norm := geometricForm_geometricRepresentation Q.cs v x x
  change bf Q (grp Q v x) (grp Q v x) = bf Q x x at norm
  rw [he] at norm
  have le := U04Aux.chamber_le Q hy hx v
  change bf Q (grp Q v x) y ≤ bf Q x y at le
  rw [he] at le
  by_contra hn
  have pos := geometricForm_pos Q.cs (x-y) (sub_ne_zero.mpr hn)
  have symm := pair_comm Q y x
  simp only [bf,map_sub,LinearMap.sub_apply] at le norm pos symm
  linarith

/-- Two regular outer walls orthogonal to the same weight are conjugate, as
unoriented lines, under the stabilizer of that weight. -/
theorem unoriented_axis_orbit {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) (ho : ¬ HasMinusOne Q)
    {y : Q.B →₀ ℝ} (hy : bf Q (qv Q L z) y = 0) (he : bf Q (eL Q L) y = 0) :
    ∃ v : Q.G, grp Q v y = y ∧
      (grp Q v (qv Q L z) = eL Q L ∨ grp Q v (qv Q L z) = -eL Q L) := by
  obtain ⟨g,x,hx,hg,hgy⟩ := regular_incident Q z hn hu hd ho hy
  obtain ⟨k,x',hx',hk,hky⟩ := regular_incident Q 1 hn hu hd ho (y := y) (by simpa [qv_one] using he)
  have eq := chamber_reverser_unique Q (v := g*vpr Q u z*g⁻¹) (w := k*vpr Q u 1*k⁻¹)
    ⟨x,hx,hg⟩ ⟨x',hx',hk⟩
  simp only [vpr,inv_one,one_mul,mul_one] at eq
  have ey := dominant_orbit_unique Q hgy hky (k*g⁻¹) (by
    rw [group_mul,show grp Q g⁻¹ (grp Q g y) = y from geometricRepresentation_inv_apply_apply Q.cs _ _])
  let v := k⁻¹*g
  have ev : v*(vpr Q u z) = u*v := by
    have hh := congrArg (fun t : Q.G => k⁻¹*t*g) eq
    dsimp [v,vpr]
    group at hh ⊢
    exact hh
  have fix : grp Q u (grp Q v (qv Q L z)) = grp Q v (qv Q L z) := by
    rw [←group_mul,←ev,group_mul,axis_fixed Q hn]
  let p := grp Q v (qv Q L z)
  have hel : p ∈ EL Q L := by
    apply (mem_EL Q L p).mpr
    apply ((hn.2.2 p).mp ?_).1
    change grp Q u (dlin Q 1 p) = p
    exact (congrArg (grp Q u) (show dlin Q 1 p = p from Finsupp.mapDomain_id)).trans fix
  obtain ⟨i,hi⟩ := singleton_compl Q L hd
  let t := bf Q p (simpleRoot i)
  have hline : p = t • eL Q L := el_line Q L hi hel
  have hp : bf Q p p = bf Q (eL Q L) (eL Q L) :=
    (geometricForm_geometricRepresentation Q.cs v _ _).trans (geometricForm_geometricRepresentation Q.cs z⁻¹ _ _)
  have pos := geometricForm_pos Q.cs (eL Q L) (el_ne_zero Q L hd)
  rw [hline] at hp
  simp only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul] at hp
  have ht : t = 1 ∨ t = -1 := by
    have hprod : (t-1)*(t+1)*bf Q (eL Q L) (eL Q L) = 0 := by unfold bf; nlinarith only [hp]
    have hzero := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt pos)
    rcases mul_eq_zero.mp hzero with hs | hs
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨v,?_,?_⟩
  · change grp Q (k⁻¹*g) y = y
    rw [group_mul,ey]; exact geometricRepresentation_inv_apply_apply Q.cs _ _
  · change p = _ ∨ p = _
    rcases ht with h | h <;> simp [hline,h]

theorem reverses_inverse {w : Q.G} (hw : ReversesChamber Q w) : ReversesChamber Q w⁻¹ := by
  obtain ⟨x,hx,he⟩ := hw
  refine ⟨x,hx,?_⟩
  have eq := congrArg (grp Q w⁻¹) he
  rw [map_neg,show grp Q w⁻¹ (grp Q w x) = x from geometricRepresentation_inv_apply_apply Q.cs w x] at eq
  exact neg_eq_iff_eq_neg.mp eq.symm

theorem reverses_dominant {w : Q.G} (hw : ReversesChamber Q w) {e : Q.B →₀ ℝ}
    (he : e ∈ F8.closedChamber Q.M) : -(grp Q w e) ∈ F8.closedChamber Q.M := by
  intro i
  let r := grp Q w⁻¹ (simpleRoot i)
  have hp : IsPosRoot Q (simpleRoot i) := ⟨simpleRoot_mem_roots Q.cs i,by
    intro j; simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num⟩
  have hneg := reverses_sends_negative Q (reverses_inverse Q hw) hp
  have hm := geometricForm_geometricRepresentation Q.cs w r e
  change bf Q (grp Q w (grp Q w⁻¹ _)) (grp Q w e) = bf Q r e at hm
  rw [grp_inv_apply] at hm
  change 0 ≤ bf Q (simpleRoot i) (-grp Q w e)
  rw [bf_neg_right,neg_nonneg,hm,pair_comm,expand_pair]
  refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j) ?_
  rw [pair_comm]; exact he j

theorem outer_old_of_weight {F : Refl} {u b z g : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (hn : IsNF Q L u 1) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (ho : IsBlockOrder Q L tb) (hm : IsBlockMin Q L b z) (hz : z ≠ 1)
    (hcore : IsCoreBlock Q F u 1 L b z) (hg : g ∈ parabolic Q.cs ↑L)
    (hout : ¬ HasMinusOne Q) {A : AtomOf (CPFVtx Q.B)} (hf : FixedOn Q F u L b g A)
    {a : Q.B →₀ ℝ} (ha : HasRoot Q A a) (he : bf Q (eL Q L) (lam Q a) = 0)
    (theta : ∀ w, ReversesChamber Q w → grp Q w (lam Q a) = -lam Q a) :
    {A} ∈ Oblk Q F u 1 L tb b := by
  have hq := ((frames_iff Q F u L hn hu hd hm hcore hg a).mp ⟨A,hf,ha⟩).2
  obtain ⟨v,hv,eq | eq⟩ := unoriented_axis_orbit Q z hn hu hd hout hq he
  · exact old_of_dominant_axis_orbit Q ho hm hz hg hf ha v hv eq
  · obtain ⟨k,x,hx,hk⟩ := outer_to_chamber Q z hn hu hd hout
    let w := k*vpr Q u z*k⁻¹
    have hw : ReversesChamber Q w := ⟨x,hx,hk⟩
    have hdom : eL Q L ∈ F8.closedChamber Q.M := by
      intro i; change 0 ≤ bf Q (simpleRoot i) _
      rw [pair_comm,eL_pair Q L (omega_exists Q)]; split <;> norm_num
    have eopp := dominant_orbit_unique Q hdom (reverses_dominant Q hw hdom)
      (w*(v*z⁻¹)) (by rw [group_mul Q w (v*z⁻¹),group_mul Q v z⁻¹]; change grp Q w (grp Q v (qv Q L z)) = _; rw [eq,map_neg])
    have we : grp Q w (eL Q L) = -eL Q L := neg_eq_iff_eq_neg.mp eopp.symm
    have uf := (invol_minus_iff Q u L hn hu hd (lam Q a)).mpr he
    have ue := point_parabolic Q L (el_fixed Q L) hn.2.1
    apply old_of_dominant_axis_orbit Q ho hm hz hg hf ha (w*(u*v))
    · simp only [group_mul,hv,uf,map_neg,theta w hw,neg_neg]
    · simp only [group_mul,eq,map_neg,ue,we,neg_neg]

def InPlane (p t x : Q.B →₀ ℝ) : Prop := ∃ a b : ℝ, x = a • p + b • t

theorem product_in_plane {p t : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    (d : Bool) {x : Q.B →₀ ℝ} (hx : InPlane Q p t x) : InPlane Q p t (col Q d x) := by
  obtain ⟨a,b,rfl⟩ := hx
  cases d with
  | false =>
    refine ⟨a,a*(2*μ)+(-b),?_⟩
    rw [map_add,map_smul,map_smul,show col Q false p = _ from P.white_a,show col Q false t = _ from P.white_b]
    module
  | true =>
    refine ⟨-a+b*(2*μ),b,?_⟩
    rw [map_add,map_smul,map_smul,show col Q true p = _ from P.black_a,show col Q true t = _ from P.black_b]
    module

theorem prefix_in_plane {p t : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    (n : ℕ) {x : Q.B →₀ ℝ} (hx : InPlane Q p t x) :
    InPlane Q p t (grp Q (prefixW Q n) x) ∧ InPlane Q p t (transported Q n x) := by
  induction n generalizing x with
  | zero => simpa [transported,prefixW,grp] using And.intro hx hx
  | succ n ih =>
    constructor
    · rw [prefixW,group_mul]
      exact (ih (product_in_plane Q P _ hx)).1
    · rw [transport_succ]
      exact product_in_plane Q P _ (ih hx).2

def colourAxis (p t : Q.B →₀ ℝ) (d : Bool) := if d then p else t

theorem active_pair {p t : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    (i : Q.B) : 0 < bf Q (colourAxis Q p t (Q.chi.colour i)) (simpleRoot i) := by
  have hc := F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) P i
  have ee := own_colour_neg Q i
  have hs : 0 < bf Q p (simpleRoot i) + bf Q t (simpleRoot i) := by
    have hh : 0 < bf Q (p+t) (simpleRoot i) := by rw [pair_comm]; exact hc
    simpa only [bf,map_add,LinearMap.add_apply] using hh
  have hμ := P.mu_lt_one
  cases hi : Q.chi.colour i with
  | false =>
    have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod false) p (simpleRoot i)
    change bf Q (col Q false p) (col Q false (simpleRoot i)) = _ at inv
    rw [hi] at ee
    rw [show col Q false p = _ from P.white_a,ee] at inv
    simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv hs
    simp only [colourAxis,Bool.false_eq_true,ite_false,bf]
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hμ.le) h]
  | true =>
    have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod true) t (simpleRoot i)
    change bf Q (col Q true t) (col Q true (simpleRoot i)) = _ at inv
    rw [hi] at ee
    rw [show col Q true t = _ from P.black_b,ee] at inv
    simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv hs
    simp only [colourAxis,ite_true,bf]
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hμ.le) h]

theorem plane_wall_of_one_pair {p t : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    {x : Q.B →₀ ℝ} (hx : InPlane Q p t x) (i : Q.B) (hi : bf Q x (simpleRoot i) = 0) :
    col Q (Q.chi.colour i) x = x := by
  let d := Q.chi.colour i
  obtain ⟨a,b,ex⟩ := hx
  have diff : ∃ c : ℝ, col Q d x - x = c • colourAxis Q p t d := by
    rw [ex,map_add,map_smul,map_smul]
    cases h : d with
    | false =>
      refine ⟨a*(2*μ)-2*b,?_⟩
      rw [show col Q false p = _ from P.white_a,show col Q false t = _ from P.white_b]
      simp only [colourAxis,Bool.false_eq_true,ite_false]; module
    | true =>
      refine ⟨b*(2*μ)-2*a,?_⟩
      rw [show col Q true p = _ from P.black_a,show col Q true t = _ from P.black_b]
      simp only [colourAxis,ite_true]; module
  obtain ⟨c,ec⟩ := diff
  have ei := geometricForm_geometricRepresentation Q.cs (Q.chi.prod d) x (simpleRoot i)
  change bf Q (col Q d x) (col Q d (simpleRoot i)) = bf Q x (simpleRoot i) at ei
  rw [show col Q d (simpleRoot i) = _ from own_colour_neg Q i,bf_neg_right,hi] at ei
  have val := congrArg (fun y => bf Q y (simpleRoot i)) ec
  change bf Q (col Q d x - x) (simpleRoot i) = bf Q (c • _) (simpleRoot i) at val
  simp only [bf,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at val ei hi
  have hpos := active_pair Q P i
  change 0 < F16.CoxeterMatrix.geometricForm Q.M (colourAxis Q p t d) (simpleRoot i) at hpos
  have hc : c = 0 := (mul_eq_zero.mp (show c * _ = 0 from by linarith only [val,ei,hi])).resolve_right hpos.ne'
  exact sub_eq_zero.mp (by simpa [hc] using ec)

theorem crossing_simple {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) :
    ∃ n < Q.chi.order, ∃ i, Q.chi.colour i = stepColour n ∧ transported Q n r = simpleRoot i := by
  classical
  obtain ⟨sw⟩ := sweep_exists Q
  have h : ∃ n, ¬F16.IsNonneg (transported Q n r) := ⟨_,last_negative Q sw r hr⟩
  let k := Nat.find h
  have hk := Nat.find_spec h
  change ¬F16.IsNonneg (transported Q k r) at hk
  have hk0 : k ≠ 0 := by
    intro e
    rw [e,show transported Q 0 r = r by simp [transported,prefixW,grp]] at hk
    exact hk hr.2
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have pre : F16.IsNonneg (transported Q n r) := by
    by_contra bad
    have le : k ≤ n := Nat.find_min' h bad
    omega
  rw [en,transport_succ] at hk
  have bound : k ≤ Q.chi.order := Nat.find_min' h (last_negative Q sw _ hr)
  exact ⟨n,by omega,colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ hr.1,pre⟩ hk⟩

theorem colour_axis_neg {p t : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    (d : Bool) : col Q d (colourAxis Q p t d) = -colourAxis Q p t d := by
  cases d
  · exact P.white_b
  · exact P.black_a

theorem plane_basis_ext {p t r : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    (d : Bool) (hr : IsPosRoot Q r) (horth : bf Q r (colourAxis Q p t d) = 0)
    {x : Q.B →₀ ℝ} (hx : InPlane Q p t x) (h1 : bf Q r x = 0)
    (h2 : bf Q (colourAxis Q p t d) x = 0) : x = 0 := by
  obtain ⟨a,b,ex⟩ := hx
  have hpos := positive_pair Q (p+t)
    (fun i => (pair_comm Q (simpleRoot i) (p+t)) ▸ (F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) P i)) r hr
  rw [pair_comm,bf_add_right] at hpos
  rw [ex,bf_add_right,bf_smul_right,bf_smul_right] at h1 h2
  have pp : bf Q p p = 1 := P.form_aa
  have tt : bf Q t t = 1 := P.form_bb
  cases d with
  | false =>
    change bf Q r t = 0 at horth
    change a * bf Q t p + b * bf Q t t = 0 at h2
    rw [horth,mul_zero,add_zero] at h1
    have ha := (mul_eq_zero.mp h1).resolve_right (by linarith)
    rw [ha,zero_mul,zero_add,tt,mul_one] at h2
    simp [ex,ha,h2]
  | true =>
    change bf Q r p = 0 at horth
    change a * bf Q p p + b * bf Q p t = 0 at h2
    rw [horth,mul_zero,zero_add] at h1
    have hb := (mul_eq_zero.mp h1).resolve_right (by linarith)
    rw [hb,zero_mul,add_zero,pp,mul_one] at h2
    simp [ex,hb,h2]

theorem plane_reverser {p t : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ)
    {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (d : Bool) (hc : col Q d r = r) :
    ∃ w : Q.G, grp Q w r = -r ∧ (∀ x, InPlane Q p t x → grp Q w x = -x) ∧
      ∃ n < Q.chi.order, w = prefixW Q n * Q.chi.prod (stepColour n) * (prefixW Q n)⁻¹ * Q.chi.prod d := by
  let a := colourAxis Q p t d
  have ha : InPlane Q p t a := by
    cases d
    · exact ⟨0,1,by simp [a,colourAxis]⟩
    · exact ⟨1,0,by simp [a,colourAxis]⟩
  have hneg : col Q d a = -a := colour_axis_neg Q P d
  have orth : bf Q r a = 0 := by
    have e := geometricForm_geometricRepresentation Q.cs (Q.chi.prod d) r a
    change bf Q (col Q d r) (col Q d a) = bf Q r a at e
    rw [hc,hneg,bf_neg_right] at e; linarith
  obtain ⟨n,hn,i,hi,ei⟩ := crossing_simple Q hr
  let v := prefixW Q n
  let s := v * Q.chi.prod (Q.chi.colour i) * v⁻¹
  have actS (x : Q.B →₀ ℝ) : grp Q s x = grp Q v (col Q (Q.chi.colour i) (transported Q n x)) := by
    simp only [s,group_mul,transported,col,v]
  have sr : grp Q s r = -r := by
    rw [actS,ei,show col Q (Q.chi.colour i) (simpleRoot i) = _ from own_colour_neg Q i,map_neg]
    exact congrArg Neg.neg ((untransport Q n).mp ei).symm
  have sx : grp Q s a = a := by
    have ep := geometricForm_geometricRepresentation Q.cs v⁻¹ a r
    change bf Q (transported Q n a) (transported Q n r) = bf Q a r at ep
    rw [ei,pair_comm Q a r,orth] at ep
    rw [actS,plane_wall_of_one_pair Q P (prefix_in_plane Q P n ha).2 i ep]
    exact grp_inv_apply Q v a
  let w := s*Q.chi.prod d
  have wr : grp Q w r = -r := by rw [show w = s * Q.chi.prod d from rfl,group_mul,hc,sr]
  have wa : grp Q w a = -a := by rw [show w = s * Q.chi.prod d from rfl,group_mul,hneg,map_neg,sx]
  refine ⟨w,wr,fun x hx => add_eq_zero_iff_eq_neg.mp ?_,n,hn,?_⟩
  swap
  · simp [w,s,v,hi]
  have hplane : InPlane Q p t (grp Q w x) := by
    rw [show w = s * Q.chi.prod d from rfl,group_mul,actS]
    exact (prefix_in_plane Q P n (product_in_plane Q P _ (prefix_in_plane Q P n (product_in_plane Q P d hx)).2)).1
  apply plane_basis_ext Q P d hr orth
  · obtain ⟨e,f,ef⟩ := hplane
    obtain ⟨a',b',ab⟩ := hx
    exact ⟨e+a',f+b',by rw [ef,ab]; module⟩
  all_goals
    first | change bf Q r (grp Q w x+x) = 0 | change bf Q a (grp Q w x+x) = 0
    first
    | have eq := geometricForm_geometricRepresentation Q.cs w r x
      change bf Q (grp Q w r) (grp Q w x) = bf Q r x at eq
      rw [wr] at eq
      simp only [bf,map_add,map_neg,LinearMap.neg_apply] at eq ⊢
      linarith
    | have eq := geometricForm_geometricRepresentation Q.cs w a x
      change bf Q (grp Q w a) (grp Q w x) = bf Q a x at eq
      rw [wa] at eq
      simp only [bf,map_add,map_neg,LinearMap.neg_apply] at eq ⊢
      linarith

theorem roots_theta_weight (F : Refl) {r : Q.B →₀ ℝ} (hr : InA Q F r)
    {v : Q.G} (hv : ReversesChamber Q v) :
    grp Q v r = -r ∧ grp Q v (lam Q r) = -lam Q r := by
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hall⟩ | ⟨p,t,μ,P,_⟩
  · have er := unique_rank_one_positive Q i hall r hr.1
    have e : ∀ x : Q.B →₀ ℝ, grp Q (Q.cs.simple i) x = -x := by
      intro x
      have ex : x = x i • simpleRoot i := by ext j; rw [hall j]; simp [simpleRoot]
      conv_lhs => arg 2; rw [ex]
      rw [map_smul,show grp Q (Q.cs.simple i) (simpleRoot i) = _ from geometricRepresentation_simple_simpleRoot Q.cs i,
        smul_neg,←ex]
    have eq := chamber_reverser_unique Q hv (w := Q.cs.simple i) ⟨simpleRoot i,fun j => by
      rw [hall j]; simp [bf,geometricForm_simpleRoot_self],e _⟩
    exact eq ▸ ⟨e _,e _⟩
  let d := match F with | .S => true | .SR => false
  have hc : col Q d r = r := cKb_fixed Q F hr
  obtain ⟨w,wr,hw,_⟩ := plane_reverser Q P hr.1 d hc
  have hx : InPlane Q p t (p+t) := ⟨1,1,by simp⟩
  have hvw : ReversesChamber Q w := ⟨p+t,F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) P,hw _ hx⟩
  have eqw := chamber_reverser_unique Q hv hvw
  subst w
  have comm (b : Bool) : Q.chi.prod b * v * Q.chi.prod b = v := by
    apply chamber_reverser_unique Q _ hv
    refine ⟨p+t,F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) P,?_⟩
    rw [group_mul Q (Q.chi.prod b * v),group_mul Q (Q.chi.prod b) v,hw _ (product_in_plane Q P b hx),map_neg]
    exact congrArg Neg.neg (col_col Q b (p+t))
  have cv (d : Bool) (y : Q.B →₀ ℝ) : col Q d (grp Q v y) = grp Q v (col Q d y) := by
    have eg : Q.chi.prod d*v = v*Q.chi.prod d := by
      have en := congrArg (fun a => a*Q.chi.prod d) (comm d)
      simpa [mul_assoc,colour_invol] using en
    exact (group_mul Q _ _ y).symm.trans ((congrArg (fun w => grp Q w y) eg).trans (group_mul Q _ _ y))
  refine ⟨wr,?_⟩
  apply neg_injective
  rw [neg_neg]
  symm
  apply lam_unique
  rw [map_neg,map_neg,cv,cv,neg_sub_neg,←map_sub,← neg_sub,lam_equation,map_neg,wr]
  abel

theorem fixed_colour_sign (F : Refl) (w : Q.G)
    (hw : ∀ i, ¬InJ Q F i → grp Q w (simpleRoot i) = simpleRoot i)
    {r : Q.B →₀ ℝ} (hr : InA Q F r) : grp Q w r = r ∨ grp Q w r = -r := by
  classical
  let S : Set (Q.B →₀ ℝ) := {y | ∃ i, ¬InJ Q F i ∧ y = simpleRoot i}
  let U := Submodule.span ℝ S
  have hU : U ≤ LinearMap.ker (grp Q w - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro y ⟨i,hi,rfl⟩
    change grp Q w (simpleRoot i) - simpleRoot i = 0
    rw [hw i hi,sub_self]
  have H := (F73.Bridge.fixer_subspace Q.cs U w).mp (fun x hx => sub_eq_zero.mp (hU hx))
  have norm : bf Q r r = 1 := by
    obtain ⟨v,j,ev⟩ := hr.1.1
    rw [←ev]
    exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans (geometricForm_simpleRoot_self _)
  clear hU hw
  induction H using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨β,hβ,hrefl,hort⟩ := hs
    obtain ⟨v,j,ev,es⟩ := hrefl
    have rule : grp Q s r = r - (2*bf Q β r) • β := by
      rw [es]
      change F16.CoxeterSystem.geometricRepresentation Q.cs (v * Q.cs.simple j * v⁻¹) r = _
      rw [geometricRepresentation_conj_apply,ev]
      rfl
    have hper (k : Q.B) (hk : ¬InJ Q F k) : bf Q β (simpleRoot k) = 0 :=
      hort _ (Submodule.subset_span (show simpleRoot k ∈ S from ⟨k,hk,rfl⟩))
    have sign : β = r ∨ β = -r ∨ bf Q β r = 0 := by
      rcases sign_root Q hβ with hp | hn
      · by_cases h : β = r
        · exact Or.inl h
        · exact Or.inr (Or.inr (roots_orthogonal Q F ⟨⟨hβ,hp⟩,hper⟩ hr h))
      · have neg : InA Q F (-β) := ⟨⟨(neg_mem_roots_iff _ _).mpr hβ,fun k => by simpa using hn k⟩,
          fun k hk => by simpa [bf] using congrArg Neg.neg (hper k hk)⟩
        by_cases h : -β = r
        · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))
        · have hz := roots_orthogonal Q F neg hr h
          exact Or.inr (Or.inr (by simpa [bf] using hz))
    rw [rule]
    rcases sign with h | h | h
    · right; rw [h,norm,mul_one,two_smul]; abel
    · right; rw [h]; have en : bf Q (-r) r = -1 := by simpa [bf] using congrArg Neg.neg norm
      rw [en]; module
    · left; simp [h]
  | one => exact Or.inl (one_apply Q r)
  | mul a b _ _ ha hb =>
    rw [group_mul]
    rcases hb with hh | hh
    · rw [hh]; exact ha
    · rw [hh,map_neg]; rcases ha with h | h <;> simp [h]
  | inv a _ ha =>
    have he := geometricRepresentation_inv_apply_apply Q.cs a r
    change grp Q a⁻¹ (grp Q a r) = r at he
    rcases ha with h | h
    · left; rwa [h] at he
    · right; rw [h,map_neg] at he; exact neg_eq_iff_eq_neg.mp he

theorem first_axis_sign {F : Refl} {L : Finset Q.B} {u : Q.G} (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) {i : Q.B} (hi : Lᶜ = {i})
    (hj : InJ Q F i) {r : Q.B →₀ ℝ} (hr : InA Q F r) :
    r i = 0 ∨ ∃ t : ℝ, r = t • eL Q L := by
  classical
  have hz : ∀ j : Q.B, j ≠ i → j ∈ L := by
    intro j hji
    by_contra hj
    have mem := Finset.mem_compl.mpr hj
    rw [hi,Finset.mem_singleton] at mem
    exact hji mem
  have he (j : Q.B) (hji : ¬InJ Q F j) :
      grp Q (u*cK Q F) (simpleRoot j) = simpleRoot j := by
    have hcol : grp Q (cK Q F) (simpleRoot j) = -simpleRoot j := by
      have col : cK Q F = Q.chi.prod (Q.chi.colour j) := by
        cases F <;> cases eq : Q.chi.colour j <;> simp_all [cK,InJ]
      rw [col,own_colour_neg]
    have horth : bf Q (eL Q L) (simpleRoot j) = 0 := by
      rw [eL_pair Q L (omega_exists Q),if_pos (hz j (fun e => hji (e ▸ hj)))]
    rw [group_mul,hcol,map_neg,(invol_minus_iff Q u L hn hu hd _).mpr horth,neg_neg]
  have s := fixed_colour_sign Q F (u*cK Q F) he hr
  rw [group_mul,show grp Q (cK Q F) r = r from cKb_fixed Q F hr] at s
  rcases s with h | h
  · right
    have hel : r ∈ EL Q L := by
      apply (mem_EL Q L r).mpr
      apply ((hn.2.2 r).mp ?_).1
      change grp Q u (dlin Q 1 r) = r
      exact (congrArg (grp Q u) (show dlin Q 1 r = r from Finsupp.mapDomain_id)).trans h
    let c := bf Q r (simpleRoot i)
    have ec : r = c • eL Q L := el_line Q L hi hel
    exact ⟨c,ec⟩
  · left
    have e := (invol_minus_iff Q u L hn hu hd r).mp h
    rwa [eL_eq Q L hi,pair_comm,omega_pair] at e

theorem outer_weight_pair (F : Refl) (L : Finset Q.B) (u : Q.G) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) (hout : ¬ HasMinusOne Q)
    {r : Q.B →₀ ℝ} (hr : InA Q F r) : bf Q (eL Q L) (lam Q r) = 0 := by
  classical
  obtain ⟨i,hi⟩ := singleton_compl Q L hd
  rw [eL_eq Q L hi,pair_comm,omega_pair,lam_tie Q F hr]
  change (epsJ F / 2) * (partJ Q F r i) = 0
  by_cases hj : InJ Q F i
  · rcases first_axis_sign Q hn hu hd hi hj hr with e | ⟨c,ec⟩
    · simp [partJ,Finsupp.filter_apply,hj,e]
    · have hnz : c ≠ 0 := fun hh => root_ne_zero' Q hr.1.1 (by simpa [hh] using ec)
      exfalso
      apply hout (minusOne_of_root_axis Q 1 hn hu hd hr.1.1 (t := c⁻¹) ?_)
      rw [qv_one,ec,smul_smul,inv_mul_cancel₀ hnz,one_smul]
  · simp [partJ,Finsupp.filter_apply,hj]

theorem cases_noMinusOne {F : Refl} {u b z g : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (h : InScopeV Q F u L tb b z) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (hout : ¬ HasMinusOne Q) (hg : g ∈ parabolic Q.cs ↑L)
    {A : AtomOf (CPFVtx Q.B)} (hf : FixedOn Q F u L b g A) : {A} ∈ Oblk Q F u 1 L tb b := by
  obtain ⟨hn,_,_,ho,hm,hcore,hz,_,_⟩ := h
  obtain ⟨a,ha⟩ := fixed_value Q hf
  have har : HasRoot Q A a := ⟨sheetV Q (g*b) a,ha ▸ Finset.mem_singleton_self _,rfl⟩
  have hroot := fixed_A Q F u L b z hcore A hf.2.1 hf.1 a har
  exact outer_old_of_weight Q hn hu hd ho hm hz hcore hg hout hf har
    (outer_weight_pair Q F L u hn hu hd hout hroot) (fun _ hv => (roots_theta_weight Q F hroot hv).2)

/-- Steinberg's theorem turns vanishing on all perpendicular positive roots into
a fixed vector for the pointwise stabilizer of the colour. -/
theorem fixed_colour_vector (F : Refl) (w : Q.G)
    (hw : ∀ i, ¬InJ Q F i → grp Q w (simpleRoot i) = simpleRoot i)
    (x : Q.B →₀ ℝ) (hx : ∀ r, InA Q F r → bf Q r x = 0) : grp Q w x = x := by
  classical
  let S : Set (Q.B →₀ ℝ) := {y | ∃ i, ¬InJ Q F i ∧ y = simpleRoot i}
  let U := Submodule.span ℝ S
  have hU : U ≤ LinearMap.ker (grp Q w - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro y ⟨i,hi,rfl⟩
    change grp Q w (simpleRoot i) - simpleRoot i = 0
    rw [hw i hi,sub_self]
  have H := (F73.Bridge.fixer_subspace Q.cs U w).mp (fun x hx => sub_eq_zero.mp (hU hx))
  clear hU hw
  induction H using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨β,hβ,hrefl,hort⟩ := hs
    obtain ⟨v,j,ev,es⟩ := hrefl
    have hper (k : Q.B) (hk : ¬InJ Q F k) : bf Q β (simpleRoot k) = 0 :=
      hort _ (Submodule.subset_span (show simpleRoot k ∈ S from ⟨k,hk,rfl⟩))
    have zero : bf Q β x = 0 := by
      rcases sign_root Q hβ with hp | hn
      · exact hx _ ⟨⟨hβ,hp⟩,hper⟩
      · have neg : InA Q F (-β) := ⟨⟨(neg_mem_roots_iff _ _).mpr hβ,fun k => by simpa using hn k⟩,
          fun k hk => by simpa [bf] using congrArg Neg.neg (hper k hk)⟩
        simpa [bf] using hx _ neg
    rw [es]
    change F16.CoxeterSystem.geometricRepresentation Q.cs (v * Q.cs.simple j * v⁻¹) x = _
    rw [geometricRepresentation_conj_apply,ev]
    change x - (2 * bf Q β x) • β = x
    rw [zero]; simp
  | one => exact one_apply Q x
  | mul a b _ _ ha hb => rw [group_mul,hb,ha]
  | inv a _ ha =>
    exact (congrArg (grp Q a⁻¹) ha.symm).trans (geometricRepresentation_inv_apply_apply Q.cs a x)

theorem roots_cover_nodes (F : Refl) (hm : HasMinusOne Q) (j : Q.B) (hj : InJ Q F j) :
    ∃ r, InA Q F r ∧ r j ≠ 0 := by
  obtain ⟨m,hm⟩ := hm
  by_contra! h
  have factors (i : Q.B) (hi : ¬InJ Q F i) : grp Q (m*cK Q F) (simpleRoot i) = simpleRoot i := by
    have col : cK Q F = Q.chi.prod (Q.chi.colour i) := by
      cases F <;> cases eq : Q.chi.colour i <;> simp_all [cK,InJ]
    rw [group_mul,col,own_colour_neg,hm,neg_neg]
  have eh := fixed_colour_vector Q F (m*cK Q F) factors (omegaV Q j) (fun r hr => by rw [omega_pair,h r hr])
  have hc : grp Q (cK Q F) (omegaV Q j) = omegaV Q j := by
    apply col_fix Q _ _
    intro i hi
    apply (simple_fix Q i _).mpr
    have hj' : i ≠ j := by
      intro e; subst i
      cases F <;> simp_all [InJ,cK]
    rw [omegaV_spec Q j (omega_exists Q j)]; simp [hj']
  rw [group_mul,hc,hm] at eh
  have e := congrArg (fun x => bf Q x (simpleRoot j)) eh
  change bf Q (-omegaV Q j) (simpleRoot j) = bf Q (omegaV Q j) (simpleRoot j) at e
  have val : bf Q (omegaV Q j) (simpleRoot j) = 1 := by rw [omegaV_spec Q j (omega_exists Q j)]; simp
  simp only [bf,map_neg,LinearMap.neg_apply] at val e
  linarith

theorem model_of_all_roots (F : Refl) (L : Finset Q.B) (z : Q.G) (hm : HasMinusOne Q)
    (hc : ¬JDescent Q F 1 z)
    (hall : ∀ r, InA Q F r → bf Q (qv Q L z) (lam Q r) = 0) :
    ∀ i, InJ Q F i → bf Q (qv Q L z) (simpleRoot i) = 0 := by
  intro i hi
  obtain ⟨r,hr,hn⟩ := roots_cover_nodes Q F hm i hi
  exact model_on_support Q hc hr (hall r hr) i hi hn

theorem rotate_linear (x : Q.B →₀ ℝ) (hx : F16.IsNonneg x) (hy : F16.IsNonneg (col Q false x)) :
    Rphi Q.chi x = col Q true (col Q false x) := by
  have h₁ : ¬∃ j, Q.chi.colour j = false ∧ x = simpleRoot j := by
    rintro ⟨j,hj,rfl⟩
    have zero := hy j
    rw [←hj,show col Q (Q.chi.colour j) (simpleRoot j) = _ from own_colour_neg Q j] at zero
    norm_num [simpleRoot] at zero
  have h₂ : ¬∃ j, Q.chi.colour j = true ∧ x = -simpleRoot j := by
    rintro ⟨j,_,rfl⟩
    have zero := hx j
    norm_num [simpleRoot] at zero
  rw [Rphi,if_neg h₁,if_neg h₂]
  exact group_mul Q _ _ _

theorem iterate_at_crossing {r : Q.B →₀ ℝ} (n : ℕ) (i : Q.B)
    (h : ∀ k ≤ n, F16.IsNonneg (transported Q k r))
    (hi : Q.chi.colour i = stepColour n) (he : transported Q n r = simpleRoot i) :
    (Rphi Q.chi)^[n/2+1] r = -simpleRoot i := by
  have even (j : ℕ) : stepColour (2*j) = false := by simp [stepColour]
  have odd (j : ℕ) : stepColour (2*j+1) = true := by simp [stepColour]
  have white (j : ℕ) : transported Q (2*j+1) r = col Q false (transported Q (2*j) r) := by
    rw [transport_succ,even]
  have rep (j : ℕ) (hj : 2*j ≤ n) : (Rphi Q.chi)^[j] r = transported Q (2*j) r := by
    induction j with
    | zero => simp [transported,prefixW,grp]
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have hp := h (2*j+1) (by omega)
      rw [white] at hp
      rw [rotate_linear Q _ (h _ (by omega)) hp,← white]
      have e : 2*(j+1) = 2*j+1+1 := by omega
      rw [e,transport_succ Q (2*j+1),odd]
  let j := n/2
  change (Rphi Q.chi)^[j+1] r = _
  rw [Function.iterate_succ_apply',rep j (by dsimp [j];omega)]
  rcases (show n=2*j ∨ n=2*j+1 by dsimp [j];omega) with eq | eq
  · rw [eq] at hi he
    rw [even] at hi
    rw [he,Rphi,if_pos ⟨i,hi,rfl⟩]
  · rw [eq] at hi he
    rw [odd] at hi
    rw [rotate_linear Q _ (h _ (by omega)) (by rw [← white]; exact h _ (by omega)),←white,he,←hi]
    exact own_colour_neg Q i

theorem roots_compat (F : Refl) {r s : Q.B →₀ ℝ} (hr : InA Q F r) (hs : InA Q F s)
    (hne : r ≠ s) : Compat Q.chi r s := by
  classical
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨p,t,μ,hP,_⟩
  · exact (hne ((unique_rank_one_positive Q i hi r hr.1).trans (unique_rank_one_positive Q i hi s hs.1).symm)).elim
  obtain ⟨sw⟩ := sweep_exists Q
  have hex : ∃ n, ¬F16.IsNonneg (transported Q n r) := ⟨_,last_negative Q sw _ hr.1⟩
  let k := Nat.find hex
  have hk : ¬F16.IsNonneg (transported Q k r) := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro e; rw [e,show transported Q 0 r = r by simp [transported,prefixW,grp]] at hk; exact hk hr.1.2
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have pre (l : ℕ) (hl : l ≤ n) : F16.IsNonneg (transported Q l r) := by
    by_contra hb; have le : k ≤ l := Nat.find_min' hex hb; omega
  have pre' (l : ℕ) (hl : l ≤ n) := (plane_same_sign Q hP hr hs l).mp (pre l hl)
  rw [en] at hk
  have hsbad := mt (plane_same_sign Q hP hr hs (n+1)).mpr hk
  rw [transport_succ] at hk hsbad
  obtain ⟨i,hi,ei⟩ := colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ hr.1.1,pre n le_rfl⟩ hk
  obtain ⟨j,hj,ej⟩ := colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ hs.1.1,pre' n le_rfl⟩ hsbad
  have hij : i ≠ j := by
    intro e; apply hne; rw [(untransport Q n).mp ei,(untransport Q n).mp ej,e]
  refine ⟨n/2+1,i,iterate_at_crossing Q n i pre hi ei,?_⟩
  rw [iterate_at_crossing Q n j pre' hj ej]
  simp [simpleRoot,Finsupp.single_apply,hij,Ne.symm hij]

theorem sheet_face_card (F : Refl) (u w : Q.G) (T : Finset (Q.B →₀ ℝ))
    (hT : T ∈ gammaC Q.chi)
    (hf : ∀ a ∈ T, pieceT Q (some F) u 1 (sheetV Q w a) = sheetV Q w a) :
    ∃ σ ∈ piece Q (some F) u 1, σ.card = T.card := by
  classical
  let mk (a : Q.B →₀ ℝ) : AtomOf (CPFVtx Q.B) := ⟨{sheetV Q w a}⟩
  have inj : Function.Injective mk := by
    intro a b eq
    have ev := congrArg AtomOf.val eq
    exact congrArg CPFVtx.root (Finset.singleton_inj.mp ev)
  refine ⟨T.image mk,?_,Finset.card_image_of_injective _ inj⟩
  have hcpf : T.image (sheetV Q w) ∈ cpf Q.cs Q.chi := by
    apply (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mpr
    exact ⟨T,hT,w,fun v => Finset.mem_image⟩
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    rintro A hA
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    have ha' := ((F16.CpfApi.mem_gammaC_iff Q.chi _).mp hT).1 ha
    obtain ⟨A,hfixA,hr,hU,hs⟩ := singleton_build Q F u w 1 ∅ (Subgroup.one_mem _) a ha'
      (by simpa using hf a ha)
    have hm := atom_mem Q hU
    have hfix := fixed_value Q (F := F) (u := u) (L := ∅) (b := w) (g := 1) (A := A)
    have hc : IsFFixed Q A := by assumption
    obtain ⟨c,ec⟩ := hfix ⟨hc,hU,hs⟩
    obtain ⟨v,hv,ev⟩ := hr
    rw [ec,Finset.mem_singleton] at hv
    rw [hv] at ev
    change c = a at ev
    rw [ec,one_mul,ev] at hm
    exact Finset.mem_map.mpr ⟨{sheetV Q w a},hm,rfl⟩
  · have H : (T.image mk).biUnion AtomOf.val = T.image (sheetV Q w) := by
      ext v
      simp [mk,eq_comm]
    simpa only [H] using hcpf

theorem root_fixed_on_first {F : Refl} {L : Finset Q.B} {u : Q.G}
    (hn : IsNF Q L u 1) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    {a : Q.B →₀ ℝ} (ha : InA Q F a) (he : bf Q (eL Q L) (lam Q a) = 0) :
    pieceT Q (some F) u 1 (sheetV Q (cw Q) a) = sheetV Q (cw Q) a := by
  have hap : a ∈ aPos Q.cs := (mem_aPos _ _).mpr (.inl ha.1)
  have hnN : ¬ NLabel Q F a := by
    rintro ⟨i,_,e⟩
    have hh := ha.1.2 i
    rw [e,Finsupp.neg_apply,simpleRoot_apply_self] at hh
    linarith
  have hminus := (invol_minus_iff Q u L hn hu hd _).mpr he
  rw [sheet_action Q (all_B_action Q F) (cw Q) u rfl hap hnN]
  change CPFVtx.mk (cKb Q F a) (-grp Q u (lam Q a)) = CPFVtx.mk a (lam Q a)
  rw [cKb_fixed Q F ha,hminus,neg_neg]

theorem neg_fixed_on_first {F : Refl} {L : Finset Q.B} {u : Q.G} (hn : IsNF Q L u 1)
    {i : Q.B} (hi : Lᶜ = {i}) (hj : InJ Q F i) :
    pieceT Q (some F) u 1 (sheetV Q (cw Q) (-simpleRoot i)) = sheetV Q (cw Q) (-simpleRoot i) := by
  let v := sheetV Q (cw Q) (-simpleRoot i)
  have hroot : v.root = -simpleRoot i := rfl
  have hpt : grp Q u v.pt = v.pt := by
    apply point_parabolic Q L _ hn.2.1
    apply (mem_EL Q L _).mpr
    intro k hk
    have hne : i ≠ k := by
      rintro rfl
      exact (Finset.mem_compl.mp (hi ▸ Finset.mem_singleton_self _ : i ∈ Lᶜ)) hk
    apply (simple_fix Q k _).mpr
    change bf Q (lam Q (-simpleRoot i)) (simpleRoot k) = 0
    rw [lam_pair]
    simp [simpleRoot,Finsupp.single_apply,hne]
  have hcpf : {v} ∈ cpf Q.cs Q.chi := (singleton_mem_cpf _ _ _).mpr
    ⟨F44.Vert.neg_simpleRoot_mem_aPos Q.cs i,cw Q,rfl⟩
  have hx := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf (Finset.mem_singleton_self _)
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  apply vertex_ext Q (root_N Q F u v ⟨i,hj,hroot⟩)
  change (pieceT Q (some F) u 1 v).pt = v.pt
  unfold pieceT
  rw [Function.comp_apply,Function.comp_apply,dact_id]
  cases F with
  | S =>
    change (Sx Q.chi (act Q.cs u v)).pt = v.pt
    rw [F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨i,hj,hroot⟩]
    exact hpt
  | SR =>
    change (SRx Q.chi (act Q.cs u v)).pt = v.pt
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨i,hj,hroot⟩]
    exact hpt

noncomputable def rotVector (y : Q.B →₀ ℝ) := col Q true (col Q false y)
noncomputable def halfDiff (y : Q.B →₀ ℝ) := (1/2 : ℝ) • (y - rotVector Q y)

theorem halfDiff_coord (y : Q.B →₀ ℝ) (j : Q.B) : halfDiff Q y j =
    if Q.chi.colour j then bf Q (col Q false y) (simpleRoot j) else bf Q y (simpleRoot j) := by
  unfold halfDiff rotVector
  simp only [Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul,col,colour_act]
  cases e : Q.chi.colour j <;> simp [e,col] <;> ring

theorem white_halfDiff_coord (y : Q.B →₀ ℝ) (j : Q.B) : col Q false (halfDiff Q y) j =
    if Q.chi.colour j then bf Q (col Q false y) (simpleRoot j)
    else bf Q (rotVector Q y) (simpleRoot j) := by
  cases e : Q.chi.colour j with
  | true =>
    rw [outside Q false j (by simp [e]),halfDiff_coord]; simp [e]
  | false =>
    rw [halfDiff,map_smul,map_sub]
    simp only [Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul]
    have hh : rotVector Q y j = col Q false y j := outside Q true j (by simp [e]) _
    change (1/2 : ℝ) * (col Q false y j - grp Q (Q.chi.prod false) (rotVector Q y) j) = _
    rw [← hh,colour_act, e]
    simp

theorem transported_weight (n : ℕ) (i j : Q.B) :
    bf Q (transported Q n (omegaV Q i)) (simpleRoot j) = grp Q (prefixW Q n) (simpleRoot j) i := by
  have eq := geometricForm_geometricRepresentation Q.cs (prefixW Q n)
    (transported Q n (omegaV Q i)) (simpleRoot j)
  change bf Q (grp Q _ (grp Q (prefixW Q n)⁻¹ (omegaV Q i))) (grp Q _ (simpleRoot j)) = _ at eq
  rw [grp_inv_apply,pair_comm,omega_pair] at eq
  exact eq.symm

theorem transported_pair_steps (m : ℕ) (x : Q.B →₀ ℝ) :
    transported Q (2*m+1) x = col Q false (transported Q (2*m) x) ∧
    transported Q (2*(m+1)) x = rotVector Q (transported Q (2*m) x) := by
  have ew : stepColour (2*m) = false := by simp [stepColour]
  have eb : stepColour (2*m+1) = true := by simp [stepColour]
  have first : transported Q (2*m+1) x = col Q false (transported Q (2*m) x) := by rw [transport_succ,ew]
  refine ⟨first,?_⟩
  rw [show 2*(m+1) = 2*m+1+1 by omega,transport_succ Q (2*m+1),eb,first]
  rfl

theorem negative_walk (sw : Sweep Q) (i : Q.B) (m : ℕ) (hb : 2*m < Q.chi.order) :
    (Rphi Q.chi)^[m+1] (-simpleRoot i) = halfDiff Q (transported Q (2*m) (omegaV Q i)) := by
  have row (d : Bool) : col Q d (omegaV Q i) =
      if Q.chi.colour i = d then omegaV Q i - (2:ℝ) • simpleRoot i else omegaV Q i := by
    ext j
    change grp Q (Q.chi.prod d) (omegaV Q i) j = _
    rw [colour_act,omegaV_spec Q i (omega_exists Q i)]
    by_cases h : j = i
    · subst j; by_cases e : Q.chi.colour i = d <;> simp [e,simpleRoot]
    · by_cases e : Q.chi.colour i = d <;> by_cases ej : Q.chi.colour j = d <;>
        simp [h,Ne.symm h,e,ej,simpleRoot,Finsupp.single_apply]
  induction m with
  | zero =>
    change Rphi Q.chi (-simpleRoot i) = halfDiff Q (transported Q 0 (omegaV Q i))
    rw [show transported Q 0 (omegaV Q i) = omegaV Q i by simp [transported,prefixW,grp]]
    have hn : ¬∃ j, Q.chi.colour j = false ∧ -simpleRoot i = simpleRoot j := by
      rintro ⟨j,_,e⟩; exact no_neg_simple Q j i e.symm
    rw [Rphi,if_neg hn]
    unfold halfDiff rotVector
    cases e : Q.chi.colour i with
    | true =>
      rw [if_pos ⟨i,e,rfl⟩,row false,if_neg (by simp [e]),row true,if_pos e,neg_neg]
      module
    | false =>
      have hh : ¬∃ j, Q.chi.colour j = true ∧ -(simpleRoot i : Q.B →₀ ℝ) = -simpleRoot j := by
        rintro ⟨j,hj,he⟩
        have same := congrArg (fun x : Q.B →₀ ℝ => x i) (neg_injective he)
        by_cases ee : j=i
        · subst j; simp_all
        · simp [simpleRoot,Finsupp.single_apply,ee] at same
      rw [if_neg hh]
      change grp Q (Q.chi.prod true * Q.chi.prod false) (-simpleRoot i) = _
      rw [group_mul Q (Q.chi.prod true) (Q.chi.prod false)]
      change col Q true (col Q false (-simpleRoot i)) = _
      rw [map_neg,show col Q false (simpleRoot i) = -simpleRoot i by rw [←e]; exact own_colour_neg Q i,
        neg_neg,row false,if_pos e,map_sub,map_smul,row true,if_neg (by simp [e])]
      module
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    let y := transported Q (2*m) (omegaV Q i)
    have bounds (k j) (hk : k < Q.chi.order) (hj : Q.chi.colour j = stepColour k) :
        0 ≤ bf Q (transported Q k (omegaV Q i)) (simpleRoot j) := by
      rw [transported_weight]; exact (prefix_positive Q sw k hk j hj).2 i
    have pp := transported_pair_steps Q m (omegaV Q i)
    have hx : F16.IsNonneg (halfDiff Q y) := by
      intro j; rw [halfDiff_coord]; cases e : Q.chi.colour j <;> simp only [ite_true,ite_false,Bool.false_eq_true]
      · exact bounds (2*m) j (by omega) (by simp [stepColour,e])
      · rw [← pp.1]; exact bounds (2*m+1) j (by omega) (by simp [stepColour,e])
    have hw : F16.IsNonneg (col Q false (halfDiff Q y)) := by
      intro j; rw [white_halfDiff_coord]; cases e : Q.chi.colour j <;> simp only [ite_true,ite_false,Bool.false_eq_true]
      · rw [← pp.2]; exact bounds (2*(m+1)) j hb (by simp [stepColour,e])
      · rw [← pp.1]; exact bounds (2*m+1) j (by omega) (by simp [stepColour,e])
    rw [rotate_linear Q _ hx hw,pp.2]
    simp only [y,halfDiff,rotVector,map_smul,map_sub]

theorem compat_neg_of_zero {a : Q.B →₀ ℝ} (ha : IsPosRoot Q a) (i : Q.B) (h : a i = 0) :
    Compat Q.chi a (-simpleRoot i) := by
  classical
  obtain ⟨sw⟩ := sweep_exists Q
  have hex : ∃ n, ¬F16.IsNonneg (transported Q n a) := ⟨_,last_negative Q sw _ ha⟩
  let k := Nat.find hex
  have hk : ¬F16.IsNonneg (transported Q k a) := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro e; rw [e,show transported Q 0 a = a by simp [transported,prefixW,grp]] at hk; exact hk ha.2
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have pre (l : ℕ) (hl : l ≤ n) : F16.IsNonneg (transported Q l a) := by
    by_contra hb; have le : k ≤ l := Nat.find_min' hex hb; omega
  have le : k ≤ Q.chi.order := Nat.find_min' hex (last_negative Q sw _ ha)
  rw [en,transport_succ] at hk
  obtain ⟨j,hj,ej⟩ := colour_cross Q _ _ ⟨geometricRepresentation_mem_roots Q.cs _ ha.1,pre n le_rfl⟩ hk
  refine ⟨n/2+1,j,iterate_at_crossing Q n j pre hj ej,?_⟩
  rw [negative_walk Q sw i (n/2) (by omega),halfDiff_coord,hj]
  have ey := congrArg (fun v : Q.B →₀ ℝ => v i) ((untransport Q n).mp ej)
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with even | odd
  · simp only [stepColour,show n%2 ≠ 1 by omega,decide_false,ite_false,Bool.false_eq_true]
    rw [←even,transported_weight,←ey,h]
  · simp only [stepColour,show n%2 = 1 by omega,decide_true,ite_true]
    rw [←(transported_pair_steps Q _ _).1,←odd,transported_weight,←ey,h]

theorem first_hit_unique {F : Refl} {L : Finset Q.B} {u : Q.G} (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) {i : Q.B} (hi : Lᶜ = {i})
    (hj : InJ Q F i) {a c : Q.B →₀ ℝ} (ha : InA Q F a) (hc : InA Q F c)
    (ha' : a i ≠ 0) (hc' : c i ≠ 0) : a = c := by
  by_contra h
  have hh := roots_orthogonal Q F ha hc h
  obtain ⟨s,es⟩ := (first_axis_sign Q hn hu hd hi hj ha).resolve_left ha'
  obtain ⟨t,et⟩ := (first_axis_sign Q hn hu hd hi hj hc).resolve_left hc'
  have hs : s ≠ 0 := fun eq => root_ne_zero' Q ha.1.1 (by simpa [eq] using es)
  have ht : t ≠ 0 := fun eq => root_ne_zero' Q hc.1.1 (by simpa [eq] using et)
  have pos : bf Q (eL Q L) (eL Q L) ≠ 0 := ne_of_gt (geometricForm_pos Q.cs _ (el_ne_zero Q L hd))
  rw [es,et,bf_smul_right] at hh
  have eq : t * (s * bf Q (eL Q L) (eL Q L)) = 0 := by simpa only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul] using hh
  exact (mul_ne_zero ht (mul_ne_zero hs pos)) eq

theorem two_roots_max (F : Refl) (u : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1)
    (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B) (hdim : dim (piece Q (some F) u 1) = 1)
    (T : Finset (Q.B →₀ ℝ)) (hT : ∀ a ∈ T, InA Q F a) : T.card ≤ 2 := by
  classical
  obtain ⟨i,hi⟩ := singleton_compl Q L hd
  let hit (a : Q.B →₀ ℝ) := InJ Q F i ∧ a i ≠ 0
  let label (a : Q.B →₀ ℝ) := if hit a then -simpleRoot i else a
  have hneg (a) (ha : InA Q F a) : a ≠ -simpleRoot i := by
    intro he; have e := ha.1.2 i; rw [he,Finsupp.neg_apply,simpleRoot_apply_self] at e; linarith
  have inj : Set.InjOn label ↑T := by
    intro a ha c hc e
    by_cases h1 : hit a <;> by_cases h2 : hit c <;> simp only [label,h1,h2,ite_true,ite_false] at e
    · exact first_hit_unique Q hn hu hd hi h1.1 (hT _ ha) (hT _ hc) h1.2 h2.2
    · exact (hneg c (hT _ hc) e.symm).elim
    · exact (hneg a (hT _ ha) e).elim
    · exact e
  have ap (a) (ha : a ∈ T) : a ∈ aPos Q.cs := (mem_aPos _ _).mpr (.inl (hT _ ha).1)
  have face : T.image label ∈ gammaC Q.chi := by
    apply (F16.CpfApi.mem_gammaC_iff Q.chi _).mpr
    constructor
    · intro b hb; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      by_cases e : hit a
      · simpa [label,e] using F44.Vert.neg_simpleRoot_mem_aPos Q.cs i
      · simpa [label,e] using ap a ha
    · intro a' hasa c' hasc hne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hasa
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hasc
      by_cases h1 : hit a <;> by_cases h2 : hit c <;> simp only [label,h1,h2,ite_true,ite_false] at hne ⊢
      · exact (hne rfl).elim
      · exact ⟨0,i,rfl,by by_contra h; exact h2 ⟨h1.1,h⟩⟩
      · exact compat_neg_of_zero Q (hT _ ha).1 i (by by_contra h; exact h1 ⟨h2.1,h⟩)
      · exact roots_compat Q F (hT _ ha) (hT _ hc) hne
  obtain ⟨σ,hσ,hcard⟩ := sheet_face_card Q F u (cw Q) _ face (by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    by_cases e : hit a
    · rw [show label a = -simpleRoot i from if_pos e]
      exact neg_fixed_on_first Q hn hi e.1
    · rw [show label a = a from if_neg e]
      apply root_fixed_on_first Q hn hu hd (hT _ ha)
      rw [eL_eq Q L hi,pair_comm,omega_pair,lam_tie Q F (hT _ ha)]
      change (epsJ F / 2) * (partJ Q F a i) = 0
      by_cases hj : InJ Q F i
      · have ez : a i = 0 := by by_contra h; exact e ⟨hj,h⟩
        simp [partJ,Finsupp.filter_apply,hj,ez]
      · simp [partJ,Finsupp.filter_apply,hj])
  rw [Finset.card_image_of_injOn inj] at hcard
  have le : σ.card ≤ (piece Q (some F) u 1).sup Finset.card := Finset.le_sup hσ
  unfold dim at hdim
  omega

theorem frames_all_two (F : Refl) (u : Q.G) (L : Finset Q.B) {b g z : Q.G}
    (hn : IsNF Q L u 1) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (hdim : dim (piece Q (some F) u 1) = 1)
    (hm : IsBlockMin Q L b z) (hcore : IsCoreBlock Q F u 1 L b z) (hg : g ∈ parabolic Q.cs ↑L)
    {a c : Q.B →₀ ℝ} (hne : a ≠ c) (ha : InA Q F a) (hc : InA Q F c) :
    ∀ r, InA Q F r ↔ r = a ∨ r = c := by
  classical
  intro r
  constructor
  · intro hr
    by_contra! h
    have bound := two_roots_max Q F u L hn hu hd hdim {r,a,c} (by
      intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    simp [h.1,h.2,hne] at bound
  · rintro (rfl | rfl) <;> assumption

/-- Local-to-global dominance in the positive-root case of the blueprint. -/
def LocalTwoRoots (Q : CoxFactor) (F : Refl) : Prop :=
  ∀ a c β : Q.B →₀ ℝ, a ≠ c → (∀ r, InA Q F r ↔ r = a ∨ r = c) →
    IsPosRoot Q β → (∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0) →
    DominantAt Q β a → DominantAt Q β c → ∀ γ, IsPosRoot Q γ → 0 ≤ bf Q γ β

theorem cases_hasMinusOne {F : Refl} {u b z g : Q.G} {L : Finset Q.B} {tb : Q.G → ℕ}
    (h : InScopeV Q F u L tb b z) (hu : u*u = 1) (hd : L.card + 1 = Fintype.card Q.B)
    (hin : HasMinusOne Q) (localDom : LocalTwoRoots Q F) (hg : g ∈ parabolic Q.cs ↑L)
    {A C : AtomOf (CPFVtx Q.B)} (hne : A ≠ C) (hf : FixedOn Q F u L b g A)
    (hc : FixedOn Q F u L b g C) (hall : ∀ D, FixedOn Q F u L b g D → D = A ∨ D = C) :
    {A} ∈ Oblk Q F u 1 L tb b ∨ {C} ∈ Oblk Q F u 1 L tb b := by
  classical
  obtain ⟨hn,_,hdim,ho,hm,hcore,hz,_,_⟩ := h
  obtain ⟨a,c,ha,hr,hac,hR⟩ := frames_two Q F u L hn hu hd hm hcore hg hne hf hc hall
  have fa := (hR a).mpr (Or.inl rfl)
  have fc := (hR c).mpr (Or.inr rfl)
  have allR := frames_all_two Q F u L hn hu hd hdim hm hcore hg hac fa.1 fc.1
  have model := model_of_all_roots Q F L z hin hcore.2 (fun r h => ((hR r).mpr ((allR r).mp h)).2)
  obtain ⟨β,hβ,t,ht,eq⟩ := (axis_cases Q z hn hu hd).mp hin
  rcases lt_or_gt_of_ne ht with neg | pos
  · exact Or.inl (old_negative_axis Q hn hu hd ho hm hcore hg hf hβ neg eq)
  by_cases h1 : DominantAt Q (qv Q L z) a
  · by_cases h2 : DominantAt Q (qv Q L z) c
    · have orth (i : Q.B) (hi : InJ Q F i) : bf Q β (simpleRoot i) = 0 := by
        have m := model i hi
        rw [eq] at m
        exact (mul_eq_zero.mp (show t * bf Q β (simpleRoot i) = 0 by simpa [bf] using m)).resolve_left ht
      have scale (r : Q.B →₀ ℝ) (d : DominantAt Q (qv Q L z) r) : DominantAt Q β r := by
        intro v hv he
        have hh := d v hv he
        rw [eq,bf_smul_right] at hh
        exact nonneg_of_mul_nonneg_right hh pos
      obtain ⟨γ,hγ,hneg⟩ := exists_negative_pair Q L hm hz
      rw [eq,bf_smul_right] at hneg
      exact (hneg.not_ge (mul_nonneg pos.le (localDom a c β hac allR hβ orth (scale a h1) (scale c h2) γ hγ))).elim
    · exact Or.inr (fixed_old_of_not_dom Q ho hm hc hr h2)
  · exact Or.inl (fixed_old_of_not_dom Q ho hm hf ha h1)

theorem colour_fixed_iff (d : Bool) (x : Q.B →₀ ℝ) :
    col Q d x = x ↔ ∀ i, Q.chi.colour i = d → bf Q x (simpleRoot i) = 0 := by
  constructor
  · intro e i hi
    have h := congrArg (fun t : Q.B →₀ ℝ => t i) e
    change grp Q (Q.chi.prod d) x i = x i at h
    rw [colour_act,if_pos hi] at h
    linarith
  · intro h; ext i
    change grp Q (Q.chi.prod d) x i = x i
    rw [colour_act]; by_cases hi : Q.chi.colour i = d <;> simp [hi,h]

def SignedSimple (g : Q.G) (i : Q.B) (r : Q.B →₀ ℝ) : Prop :=
  r = grp Q g (simpleRoot i) ∨ r = -grp Q g (simpleRoot i)

theorem colour_minus_roots (g : Q.G) (d : Bool) {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) :
    grp Q (g*Q.chi.prod d*g⁻¹) r = -r ↔ ∃ i, Q.chi.colour i = d ∧ SignedSimple Q g i r := by
  let x := grp Q g⁻¹ r
  have hx : x ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs _ hr
  have act := group_mul Q (g*Q.chi.prod d) g⁻¹ r
  constructor
  · intro he
    have hc : col Q d x = -x := by
      apply geometricRepresentation_apply_injective Q.cs g
      change grp Q g (col Q d x) = grp Q g (-x)
      rw [map_neg,show grp Q g x = r from grp_inv_apply Q _ _]
      simpa only [group_mul,col,x] using he
    have get (y : Q.B →₀ ℝ) (hy : IsPosRoot Q y) (he : col Q d y = -y) :
        ∃ i, Q.chi.colour i = d ∧ y = simpleRoot i := by
      apply colour_cross Q d y hy
      intro hh
      rw [show grp Q (Q.chi.prod d) y = -y from he] at hh
      exact root_ne_zero' Q hy.1 (Finsupp.ext (fun i => le_antisymm (by simpa using hh i) (hy.2 i)))
    rcases sign_root Q hx with pos | neg
    · obtain ⟨i,hi,ei⟩ := get x ⟨hx,pos⟩ hc
      exact ⟨i,hi,Or.inl ((grp_inv_apply Q g r).symm.trans (congrArg (grp Q g) ei))⟩
    · obtain ⟨i,hi,ei⟩ := get (-x) ⟨(neg_mem_roots_iff _ _).mpr hx,fun i => by simpa using neg i⟩
        (by rw [map_neg,hc])
      have eq := congrArg (grp Q g) (neg_eq_iff_eq_neg.mp ei)
      exact ⟨i,hi,Or.inr (by simpa [x,grp_inv_apply] using eq)⟩
  · rintro ⟨i,hi,e⟩
    have E : grp Q (g*Q.chi.prod d*g⁻¹) (grp Q g (simpleRoot i)) = -grp Q g (simpleRoot i) := by
      rw [group_mul Q (g*Q.chi.prod d),show grp Q g⁻¹ (grp Q g (simpleRoot i)) = _ from
        geometricRepresentation_inv_apply_apply Q.cs _ _,group_mul,←hi,own_colour_neg,map_neg]
    rcases e with h | h
    · rw [h]; exact E
    · rw [h,map_neg,E]

theorem prefix_products (n : ℕ) :
    prefixW Q n * Q.chi.prod (stepColour n) * Q.chi.prod (!(stepColour n)) * (prefixW Q n)⁻¹ =
      Q.chi.prod false * Q.chi.prod true := by
  induction n with
  | zero => simp [prefixW,stepColour]
  | succ n ih =>
    rw [prefixW,colour_step,Bool.not_not,mul_inv_rev,prod_inv]
    calc
      _ = prefixW Q n * Q.chi.prod (stepColour n) * Q.chi.prod (!(stepColour n)) *
          (Q.chi.prod (stepColour n) * Q.chi.prod (stepColour n)) * (prefixW Q n)⁻¹ := by group
      _ = _ := by rw [colour_invol,mul_one,ih]

def jColour : Refl → Bool
  | .S => false
  | .SR => true

def ColourChamber (F : Refl) (g : Q.G) (d : Bool) : Prop :=
  (∀ i, Q.chi.colour i = d → IsPosRoot Q (grp Q g (simpleRoot i))) ∧
  (∀ r, IsPosRoot Q r → ((∀ j, InJ Q F j → bf Q r (simpleRoot j) = 0) ↔
      ∃ i, Q.chi.colour i = d ∧ r = grp Q g (simpleRoot i))) ∧
  (∀ r, IsPosRoot Q r → (InA Q F r ↔ ∃ i, Q.chi.colour i = !d ∧ SignedSimple Q g i r))

theorem chamber_products (F : Refl) (m : Q.G) (hm : ∀ x, grp Q m x = -x)
    {β : Q.B →₀ ℝ} (hβ : IsPosRoot Q β) (hJ : ∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0)
    {p t : Q.B →₀ ℝ} {μ : ℝ} (P : F9.IsPlane Q.cs (toF9 Q.chi) p t μ) :
    ∃ (g : Q.G) (d : Bool), (∀ i, Q.chi.colour i = d → IsPosRoot Q (grp Q g (simpleRoot i))) ∧
      g * Q.chi.prod d * g⁻¹ = m * Q.chi.prod (jColour F) ∧
      g * Q.chi.prod (!d) * g⁻¹ = m * Q.chi.prod (!(jColour F)) := by
  let J := jColour F
  have fix := (colour_fixed_iff Q J β).mpr (fun i hi => hJ i (by cases F <;> exact hi))
  obtain ⟨w,_,hw,n,hn,ew⟩ := plane_reverser Q P hβ J fix
  have hx : InPlane Q p t (p+t) := ⟨1,1,by simp⟩
  have re (v : Q.G) (e : grp Q v (p+t) = -(p+t)) : ReversesChamber Q v :=
    ⟨p+t,F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) P,e⟩
  have em := chamber_reverser_unique Q (re _ (hw _ hx)) (re _ (hm _))
  rw [em] at ew
  have cm (v : Q.G) : v*m = m*v := by
    have eq : v*m*v⁻¹ = m := chamber_reverser_unique Q (re _ (by
      rw [group_mul Q (v*m),group_mul,hm,map_neg,grp_inv_apply])) (re _ (hm _))
    have h := congrArg (fun z => z*v) eq
    simpa [mul_assoc] using h
  let g := prefixW Q n
  let d := stepColour n
  let A := g*Q.chi.prod d*g⁻¹
  let B := g*Q.chi.prod (!d)*g⁻¹
  let c := Q.chi.prod J
  have Aeq : A = m*c := by
    have hh := congrArg (fun x => x*c) ew
    simpa only [A,g,d,c,mul_assoc,colour_invol,mul_one] using hh.symm
  have AB : A*B = Q.chi.prod false * Q.chi.prod true := by
    calc
      _ = g*Q.chi.prod d*Q.chi.prod (!d)*g⁻¹ := by dsimp [A,B]; group
      _ = _ := prefix_products Q n
  have AA : A*A = 1 := by
    calc
      _ = g*(Q.chi.prod d*Q.chi.prod d)*g⁻¹ := by dsimp [A]; group
      _ = _ := by rw [colour_invol,mul_one,mul_inv_cancel]
  have Beq : B = A*(Q.chi.prod false*Q.chi.prod true) := by rw [←AB,←mul_assoc,AA,one_mul]
  have pos := prefix_positive Q (Classical.choice (sweep_exists Q)) n hn
  cases hj : J with
  | false =>
    refine ⟨g,d,pos,Aeq,?_⟩
    change B = m*Q.chi.prod (!J)
    rw [Beq,Aeq,show c = Q.chi.prod false from congrArg Q.chi.prod hj,hj]
    rw [←mul_assoc (m * _),mul_assoc m,colour_invol,mul_one]
    rfl
  | true =>
    have cc : c*c = 1 := colour_invol Q J
    have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
    have gconj (h : Bool) : c*g*Q.chi.prod h*(c*g)⁻¹ = c*(g*Q.chi.prod h*g⁻¹)*c := by
      rw [mul_inv_rev,ci]; group
    refine ⟨c*g,d,?_,?_,?_⟩
    · intro i hi
      have ai : grp Q A (grp Q g (simpleRoot i)) = -grp Q g (simpleRoot i) :=
        (colour_minus_roots Q g d ⟨g,i,rfl⟩).mpr ⟨i,hi,Or.inl rfl⟩
      rw [Aeq,group_mul,hm] at ai
      rw [group_mul,neg_injective ai]
      exact pos i hi
    · rw [gconj]
      change c*A*c = m*c
      rw [Aeq,←mul_assoc c,cm c,mul_assoc m,cc,mul_one]
    · rw [gconj]
      change c*B*c = m*Q.chi.prod (!J)
      rw [Beq,Aeq,←mul_assoc c,←mul_assoc c,cm c,mul_assoc m,cc,mul_one]
      have hc : Q.chi.prod true = c := congrArg Q.chi.prod hj.symm
      rw [hc,mul_assoc m,mul_assoc,cc,mul_one,hj]
      rfl

theorem chamber_exists (F : Refl) (hm : HasMinusOne Q) {β : Q.B →₀ ℝ}
    (hβ : IsPosRoot Q β) (hJ : ∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0)
    {a c : Q.B →₀ ℝ} (ha : InA Q F a) (hc : InA Q F c) (hne : a ≠ c) :
    ∃ g d, ColourChamber Q F g d := by
  classical
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨p,t,μ,P,_⟩
  · exact (hne ((unique_rank_one_positive Q i hi a ha.1).trans (unique_rank_one_positive Q i hi c hc.1).symm)).elim
  obtain ⟨m,hm⟩ := hm
  obtain ⟨g,d,hpos,eJ,eK⟩ := chamber_products Q F m hm hβ hJ P
  have translate (x : Q.B →₀ ℝ) (s t : Bool) (e : g*Q.chi.prod s*g⁻¹ = m * Q.chi.prod t)
      (hx : x ∈ roots Q.cs) :
      (∀ i, Q.chi.colour i = t → bf Q x (simpleRoot i) = 0) ↔
        ∃ i, Q.chi.colour i = s ∧ SignedSimple Q g i x := by
    rw [←colour_minus_roots Q g s hx,e,group_mul,hm,←colour_fixed_iff,neg_inj]
  refine ⟨g,d,hpos,?_,?_⟩
  · intro x hx
    change (∀ i, Q.chi.colour i = jColour F → bf Q x (simpleRoot i) = 0) ↔ _
    rw [translate _ _ _ eJ hx.1]
    constructor
    · rintro ⟨i,hi,e | e⟩
      · exact ⟨i,hi,e⟩
      · exfalso
        have hp := (hpos i hi).2
        exact root_ne_zero' Q hx.1 (Finsupp.ext fun j => le_antisymm (by simpa [e] using hp j) (hx.2 j))
    · rintro ⟨i,hi,e⟩; exact ⟨i,hi,Or.inl e⟩
  · intro x hx
    rw [←translate _ _ _ eK hx.1]
    have equiv (i : Q.B) : ¬InJ Q F i ↔ Q.chi.colour i = !(jColour F) := by
      cases F <;> cases e : Q.chi.colour i <;> simp [InJ,jColour,e]
    exact ⟨fun h i hi => h.2 i ((equiv i).mpr hi),fun h => ⟨hx,fun i hi => h i ((equiv i).mp hi)⟩⟩

theorem signed_distinct {g : Q.G} {i j : Q.B} {r : Q.B →₀ ℝ}
    (hi : SignedSimple Q g i r) (hj : SignedSimple Q g j r) : i = j := by
  by_contra neq
  have horth : simpleRoot i ≠ (simpleRoot j : Q.B →₀ ℝ) := by
    intro e; have h := congrArg (fun x : Q.B →₀ ℝ => x i) e
    simp [simpleRoot,Finsupp.single_apply,neq,Ne.symm neq] at h
  have inj := geometricRepresentation_apply_injective Q.cs g
  rcases hi with h | h <;> rcases hj with h' | h'
  · exact horth (inj (h.symm.trans h'))
  · exact no_neg_simple Q i j (inj ((h.symm.trans h').trans (map_neg _ _).symm))
  · exact no_neg_simple Q j i (inj ((h'.symm.trans h).trans (map_neg _ _).symm))
  · exact horth (inj (neg_injective (h.symm.trans h')))

theorem chamber_delete_pair (F : Refl) {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {r : Q.B →₀ ℝ} (hr : InA Q F r) {i : Q.B} (hr' : SignedSimple Q g i r) :
    ∀ j, bf Q (grp Q g (simpleRoot j)) (lam Q r) = 0 ↔ j ≠ i := by
  intro j
  have rn : bf Q r r = 1 := by
    obtain ⟨v,k,e⟩ := hr.1.1
    rw [←e]
    exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans (geometricForm_simpleRoot_self _)
  have nonzero : bf Q r (lam Q r) ≠ 0 := by
    rw [pair_comm,chamber_pair Q F hr hr,rn,mul_one]
    cases F <;> norm_num [epsJ]
  by_cases eq : j = i
  · subst j
    simp only [ne_self_iff_false,iff_false]
    rcases hr' with e | e
    · rwa [←e]
    · intro h
      apply nonzero
      conv_lhs => lhs; rw [e]
      simpa [bf] using h
  · refine iff_of_true ?_ eq
    by_cases hj : Q.chi.colour j = d
    · have hQ := ((ch.2.1 _ (ch.1 j hj)).mpr ⟨j,hj,rfl⟩)
      rw [lam_tie Q F hr,lamFix,bf_smul_right,expand_pair]
      suffices H : ∀ k ∈ (Finset.univ : Finset Q.B),
        partJ Q F r k * bf Q (grp Q g (simpleRoot j)) (simpleRoot k) = 0 by rw [Finset.sum_eq_zero H,mul_zero]
      intro k _
      by_cases h : InJ Q F k
      · rw [hQ k h,mul_zero]
      · simp [partJ,h]
    · let y := grp Q g (simpleRoot j)
      have hroot : y ∈ roots Q.cs := ⟨g,j,rfl⟩
      have colj : Q.chi.colour j = !d := by cases d <;> cases e : Q.chi.colour j <;> simp_all
      have oth (x : Q.B →₀ ℝ) (hx : IsPosRoot Q x) (sx : SignedSimple Q g j x) :
          bf Q x (lam Q r) = 0 := by
        have hxA := (ch.2.2 x hx).mpr ⟨j,colj,sx⟩
        apply chamber_other Q F hr hxA
        intro h
        exact eq (signed_distinct Q (h ▸ sx) hr')
      rcases sign_root Q hroot with hp | hn
      · exact oth y ⟨hroot,hp⟩ (Or.inl rfl)
      · have H := oth (-y) ⟨(neg_mem_roots_iff _ _).mpr hroot,fun i => by simpa using hn i⟩ (Or.inr rfl)
        simpa [bf,y] using H

theorem chamber_deletion (F : Refl) {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {r : Q.B →₀ ℝ} (hr : InA Q F r) {i : Q.B} (hr' : SignedSimple Q g i r) (v : Q.G) :
    grp Q v (lam Q r) = lam Q r ↔ g⁻¹*v*g ∈ parabolic Q.cs {j | j ≠ i} := by
  classical
  let y := grp Q g⁻¹ (lam Q r)
  have pair (j : Q.B) : bf Q (simpleRoot j) y = bf Q (grp Q g (simpleRoot j)) (lam Q r) := by
    have h := geometricForm_geometricRepresentation Q.cs g (simpleRoot j) y
    change bf Q (grp Q g (simpleRoot j)) (grp Q g (grp Q g⁻¹ _)) = _ at h
    rw [grp_inv_apply] at h; exact h.symm
  have zero (j : Q.B) : bf Q (simpleRoot j) y = 0 ↔ j ≠ i := by
    rw [pair]; exact chamber_delete_pair Q F ch hr hr' j
  have conjugate : grp Q (g⁻¹*v*g) y = y ↔ grp Q v (lam Q r) = lam Q r := by
    simp only [y,group_mul,grp_inv_apply]
    exact (geometricRepresentation_apply_injective Q.cs g⁻¹).eq_iff
  let v' := g⁻¹*v*g
  have resolve (y' : Q.B →₀ ℝ) (eq : ∀ j, bf Q (simpleRoot j) y' = 0 ↔ j ≠ i)
      (hpos : 0 ≤ bf Q (simpleRoot i) y') :
      grp Q v' y' = y' ↔ v' ∈ parabolic Q.cs {j | j ≠ i} := by
    have hclosed : y' ∈ F8.closedChamber Q.M := by
      intro j; change 0 ≤ bf Q (simpleRoot j) y'
      by_cases ej : j=i
      · exact ej ▸ hpos
      · rw [(eq j).mpr ej]
    have nodes : F9.wallIndices Q.M y' = {j | j ≠ i} := Set.ext eq
    have h := F9.Glue.fix_iff_mem_parabolic Q.cs hclosed v'
    rw [nodes] at h; exact h
  rw [←conjugate]
  by_cases hpos : 0 ≤ bf Q (simpleRoot i) y
  · exact resolve y zero hpos
  · have h' := resolve (-y) (fun j => by simp [bf_neg_right,zero]) (by rw [bf_neg_right]; linarith)
    simpa only [map_neg,neg_inj,v'] using h'

def LocalInChamber (Q : CoxFactor) (F : Refl) : Prop :=
  ∀ (g : Q.G) (d : Bool), ColourChamber Q F g d →
    ∀ a c β : Q.B →₀ ℝ, a ≠ c → (∀ r, InA Q F r ↔ r = a ∨ r = c) →
      IsPosRoot Q β → (∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0) →
      DominantAt Q β a → DominantAt Q β c → ∀ γ, IsPosRoot Q γ → 0 ≤ bf Q γ β

theorem local_of_chamber (F : Refl) (hm : HasMinusOne Q) (hl : LocalInChamber Q F) : LocalTwoRoots Q F := by
  intro a c β hne allR hβ hJ ha hc
  obtain ⟨g,d,ch⟩ := chamber_exists Q F hm hβ hJ ((allR a).mpr (Or.inl rfl)) ((allR c).mpr (Or.inr rfl)) hne
  exact hl g d ch a c β hne allR hβ hJ ha hc

theorem local_pairing_max {a β ρ : Q.B →₀ ℝ} (hdom : DominantAt Q β a)
    (hρ : ρ ∈ F8.closedChamber Q.M) {w : Q.G} (hw : grp Q w (lam Q a) = lam Q a) :
    bf Q ρ (grp Q w β) ≤ bf Q ρ β := by
  rw [pair_comm Q ρ (grp Q w β),pair_comm Q ρ β]
  apply U04Aux.stabilizer_pairing_le Q (lam Q a) ρ β w hw
  intro r hr hz
  have nonneg (v : Q.B →₀ ℝ) (hv : IsPosRoot Q v) (he : bf Q v (lam Q a) = 0) :
      0 ≤ bf Q v ρ * bf Q v β := by
    apply mul_nonneg _ (hdom v hv he)
    rw [pair_comm,expand_pair]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hv.2 i) (by rw [pair_comm]; exact hρ i)
  rcases sign_root Q hr with pos | neg
  · exact nonneg r ⟨hr,pos⟩ hz
  · have h := nonneg (-r) ⟨(neg_mem_roots_iff _ _).mpr hr,fun i => by simpa using neg i⟩
      (by simpa only [bf,map_neg,LinearMap.neg_apply,neg_eq_zero] using hz)
    simpa only [bf,map_neg,LinearMap.neg_apply,neg_mul_neg] using h

theorem local_delete_max {F : Refl} {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {a β ρ : Q.B →₀ ℝ} (ha : InA Q F a) {i : Q.B} (hi : SignedSimple Q g i a)
    (hdom : DominantAt Q β a) (hρ : ρ ∈ F8.closedChamber Q.M)
    {v : Q.G} (hv : v ∈ parabolic Q.cs {j | j ≠ i}) :
    bf Q ρ (grp Q (g*v*g⁻¹) β) ≤ bf Q ρ β := by
  apply local_pairing_max Q hdom hρ
  apply (chamber_deletion Q F ch ha hi _).mpr
  rw [show g⁻¹ * (g*v*g⁻¹) * g = v by group]
  exact hv

theorem local_root_orbit_orthogonal {F : Refl} {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {a β ρ : Q.B →₀ ℝ} (ha : InA Q F a) {i : Q.B} (hi : SignedSimple Q g i a)
    (hdom : DominantAt Q β a) (hρ : ρ ∈ F8.closedChamber Q.M) (hzero : bf Q ρ β = 0)
    {v s : Q.G} (hv : v ∈ parabolic Q.cs {j | j ≠ i}) (hs : s ∈ parabolic Q.cs {j | j ≠ i})
    (he : grp Q (g*s*g⁻¹) β = -β) :
    bf Q ρ (grp Q (g*v*g⁻¹) β) = 0 := by
  have hle := local_delete_max Q ch ha hi hdom hρ hv
  have hge := local_delete_max Q ch ha hi hdom hρ (Subgroup.mul_mem _ hv hs)
  have groupEq : g*(v*s)*g⁻¹ = (g*v*g⁻¹)*(g*s*g⁻¹) := by group
  rw [groupEq,group_mul,he,map_neg,bf_neg_right,hzero] at hge
  rw [hzero] at hle
  linarith

/-- A positive-root inequality can be checked on the original simple roots. -/
theorem original_dominance_iff (β : Q.B →₀ ℝ) :
    (∀ γ, IsPosRoot Q γ → 0 ≤ bf Q γ β) ↔ ∀ i, 0 ≤ bf Q (simpleRoot i) β := by
  constructor
  · intro h i
    apply h _ ⟨simpleRoot_mem_roots Q.cs i,?_⟩
    intro j; simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num
  · intro h γ hγ
    rw [pair_comm,expand_pair]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hγ.2 i) (by rw [pair_comm]; exact h i)

/-- Distinct deleted nodes cover every simple reflection of the transported chamber. -/
theorem chamber_simple_covered {F : Refl} {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {a c : Q.B →₀ ℝ} (ha : InA Q F a) (hc : InA Q F c) (hne : a ≠ c) (k : Q.B) :
    bf Q (grp Q g (simpleRoot k)) (lam Q a) = 0 ∨
      bf Q (grp Q g (simpleRoot k)) (lam Q c) = 0 := by
  obtain ⟨i,_,hi⟩ := (ch.2.2 a ha.1).mp ha
  obtain ⟨j,_,hj⟩ := (ch.2.2 c hc.1).mp hc
  by_cases hki : k = i
  · right
    apply (chamber_delete_pair Q F ch hc hj k).mpr
    intro hkj
    subst i; subst j
    rcases hi with ea | ea <;> rcases hj with ec | ec
    · exact hne (ea.trans ec.symm)
    · have opp : a = -c := by rw [ea,ec,neg_neg]
      have zero : a = 0 := by
        ext l; have p := ha.1.2 l; have n := hc.1.2 l
        have e := congrArg (fun x : Q.B →₀ ℝ => x l) opp
        simp only [Finsupp.neg_apply] at e; change a l = 0; linarith
      exact root_ne_zero' Q ha.1.1 zero
    · have opp : a = -c := by rw [ea,ec]
      have zero : a = 0 := by
        ext l; have p := ha.1.2 l; have n := hc.1.2 l
        have e := congrArg (fun x : Q.B →₀ ℝ => x l) opp
        simp only [Finsupp.neg_apply] at e; change a l = 0; linarith
      exact root_ne_zero' Q ha.1.1 zero
    · exact hne (ea.trans ec.symm)
  · exact Or.inl ((chamber_delete_pair Q F ch ha hi k).mpr hki)

/-- For a positive root some original simple root on its support pairs strictly positively. -/
theorem positive_simple_on_support {β : Q.B →₀ ℝ} (hβ : IsPosRoot Q β) :
    ∃ k, 0 < β k ∧ 0 < bf Q (simpleRoot k) β := by
  have norm : bf Q β β = 1 := by
    obtain ⟨v,j,e⟩ := hβ.1
    rw [←e]
    exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans (geometricForm_simpleRoot_self _)
  by_contra! hn
  have hsum : bf Q β β ≤ 0 := by
    rw [expand_pair]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < β i
    · apply mul_nonpos_of_nonneg_of_nonpos hi.le
      rw [pair_comm]; exact hn i hi
    · rw [le_antisymm (le_of_not_gt hi) (hβ.2 i),zero_mul]
  linarith

/-- The remaining inequalities are precisely among the uncovered original nodes outside J. -/
theorem local_of_uncovered {F : Refl} {a c β : Q.B →₀ ℝ} (hβ : IsPosRoot Q β)
    (hJ : ∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0)
    (ha : DominantAt Q β a) (hc : DominantAt Q β c)
    (hu : ∀ i, ¬InJ Q F i → bf Q (simpleRoot i) (lam Q a) ≠ 0 →
      bf Q (simpleRoot i) (lam Q c) ≠ 0 →
      (∃ k, k ≠ i ∧ ¬InJ Q F k ∧ 0 < β k ∧ 0 < bf Q (simpleRoot k) β) →
      0 ≤ bf Q (simpleRoot i) β) :
    ∀ γ, IsPosRoot Q γ → 0 ≤ bf Q γ β := by
  apply (original_dominance_iff Q β).mpr
  intro i
  have hs : IsPosRoot Q (simpleRoot i) := ⟨simpleRoot_mem_roots Q.cs i,by
    intro j; simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num⟩
  by_contra! neg
  have out (k) (hk : InJ Q F k) : bf Q (simpleRoot k) β = 0 := (pair_comm Q _ _).trans (hJ k hk)
  have ni : ¬InJ Q F i := fun h => neg.ne (out i h)
  obtain ⟨k,hk,p⟩ := positive_simple_on_support Q hβ
  exact neg.not_ge (hu i ni (fun h => neg.not_ge (ha _ hs h)) (fun h => neg.not_ge (hc _ hs h))
    ⟨k,fun e => (e ▸ p : 0 < bf Q (simpleRoot i) β).not_gt neg,
      fun h => p.ne' (out k h),hk,p⟩)

theorem local_single_opposite {F : Refl} {β : Q.B →₀ ℝ} (hβ : IsPosRoot Q β)
    (hJ : ∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0)
    (hs : ∀ i j, ¬InJ Q F i → ¬InJ Q F j → i = j) :
    ∀ γ, IsPosRoot Q γ → 0 ≤ bf Q γ β := by
  obtain ⟨k,_,p⟩ := positive_simple_on_support Q hβ
  have nk : ¬InJ Q F k := fun h => p.ne' ((pair_comm Q _ _).trans (hJ k h))
  apply (original_dominance_iff Q β).mpr
  intro i
  by_cases hi : InJ Q F i
  · rw [pair_comm,hJ i hi]
  · rw [hs i k hi nk]; exact p.le

/-- Distinct orthogonal positive labels perpendicular to the complementary colour
require two different original nodes in J. -/
theorem two_original_nodes {F : Refl} {a c : Q.B →₀ ℝ} (ha : InA Q F a)
    (hc : InA Q F c) (ne : a ≠ c) : ∃ i j, InJ Q F i ∧ InJ Q F j ∧ i ≠ j := by
  classical
  obtain ⟨i,ai,pi⟩ := positive_simple_on_support Q ha.1
  obtain ⟨j,cj,pj⟩ := positive_simple_on_support Q hc.1
  have ni : InJ Q F i := by
    by_contra h; exact pi.ne' ((pair_comm Q _ _).trans (ha.2 i h))
  have nj : InJ Q F j := by
    by_contra h; exact pj.ne' ((pair_comm Q _ _).trans (hc.2 j h))
  by_contra! uniq
  have e := uniq i j ni nj
  subst j
  have lone (k : Q.B) (hk : k ≠ i) : ¬InJ Q F k := fun n => hk (uniq k i n ni)
  have orth := roots_orthogonal Q F ha hc ne
  rw [expand_pair,Finset.sum_eq_single i] at orth
  · rw [pair_comm] at orth
    exact (mul_pos cj pi).ne' orth
  · intro k _ hk
    rw [ha.2 k (lone k hk),mul_zero]
  · simp

theorem four_nodes_of_two_outside {F : Refl} {a c : Q.B →₀ ℝ} (ha : InA Q F a)
    (hc : InA Q F c) (ne : a ≠ c) {i k : Q.B} (ni : ¬InJ Q F i) (nk : ¬InJ Q F k)
    (ik : i ≠ k) : 4 ≤ Fintype.card Q.B := by
  classical
  obtain ⟨j,l,nj,nl,jl⟩ := two_original_nodes Q ha hc ne
  have ij : i ≠ j := fun e => ni (e ▸ nj)
  have il : i ≠ l := fun e => ni (e ▸ nl)
  have kj : k ≠ j := fun e => nk (e ▸ nj)
  have kl : k ≠ l := fun e => nk (e ▸ nl)
  simpa [ik,ij,il,kj,kl,jl] using (Finset.card_le_univ ({i,k,j,l} : Finset Q.B))

/-- The local dominance assertion is unconditional through rank three, including
the first rank where original simple-root coverage can fail. -/
theorem local_rank_three (F : Refl) (hrank : Fintype.card Q.B ≤ 3) : LocalInChamber Q F := by
  intro g d ch a c β ne allR hβ hJ _ _
  apply local_single_opposite Q hβ hJ
  intro i k ni nk
  by_contra ik
  have h := four_nodes_of_two_outside Q ((allR a).mpr (Or.inl rfl)) ((allR c).mpr (Or.inr rfl)) ne ni nk ik
  omega

theorem two_deleted_rank_ge_three {F : Refl} {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {a c β : Q.B →₀ ℝ} (ha : InA Q F a) (hc : InA Q F c) (hac : a ≠ c)
    (hβ : IsPosRoot Q β) (hJ : ∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0) :
    3 ≤ Fintype.card Q.B := by
  classical
  obtain ⟨i,ic,hi⟩ := (ch.2.2 a ha.1).mp ha
  obtain ⟨j,jc,hj⟩ := (ch.2.2 c hc.1).mp hc
  obtain ⟨k,kc,_⟩ := (ch.2.1 β hβ).mp hJ
  have ij : i ≠ j := by
    intro e; subst j
    rcases chamber_simple_covered Q ch ha hc hac i with z | z
    · exact (chamber_delete_pair Q F ch ha hi i).mp z rfl
    · exact (chamber_delete_pair Q F ch hc hj i).mp z rfl
  have ik : i ≠ k := by intro e; rw [e,kc] at ic; cases d <;> contradiction
  have jk : j ≠ k := by intro e; rw [e,kc] at jc; cases d <;> contradiction
  simpa [ij,ik,jk] using (Finset.card_le_univ ({i,j,k} : Finset Q.B))

theorem b3_middle_uncovered (i j k : Q.B) (all : ∀ l : Q.B, l = i ∨ l = j ∨ l = k)
    (wi : InJ Q .S i) (bj : ¬InJ Q .S j) (wk : InJ Q .S k)
    (t : ℝ) (ht : 0 < t) (ht2 : t^2 = 2)
    (ij : bf Q (simpleRoot i) (simpleRoot j) = -(1/2 : ℝ))
    (jk : bf Q (simpleRoot j) (simpleRoot k) = -t/2)
    (ik : bf Q (simpleRoot i) (simpleRoot k) = 0) :
    ∃ a c : Q.B →₀ ℝ, a ≠ c ∧ (∀ r, InA Q .S r ↔ r = a ∨ r = c) ∧
      bf Q (simpleRoot j) (lam Q a) = t/2 ∧ bf Q (simpleRoot j) (lam Q c) = 1/2 ∧
      grp Q (Q.cs.simple j) (lam Q a) ≠ lam Q a ∧ grp Q (Q.cs.simple j) (lam Q c) ≠ lam Q c := by
  classical
  let I : Q.B →₀ ℝ := simpleRoot i
  let J : Q.B →₀ ℝ := simpleRoot j
  let K : Q.B →₀ ℝ := simpleRoot k
  let a := K + t • J + t • I
  let c := J + t • K
  change bf Q I J = _ at ij
  change bf Q J K = _ at jk
  change bf Q I K = _ at ik
  have ji := (pair_comm Q J I).trans ij
  have kj := (pair_comm Q K J).trans jk
  have ki := (pair_comm Q K I).trans ik
  have jj : bf Q J J = 1 := geometricForm_simpleRoot_self j
  have ii : bf Q I I = 1 := geometricForm_simpleRoot_self i
  have kk : bf Q K K = 1 := geometricForm_simpleRoot_self k
  have addPair (x y z : Q.B →₀ ℝ) : bf Q x (y+z) = bf Q x y + bf Q x z := by simp [bf]
  have reflect (l : Q.B) (x : Q.B →₀ ℝ) :
      grp Q (Q.cs.simple l) x = x - (2 * bf Q (simpleRoot l) x) • simpleRoot l :=
    geometricRepresentation_simple_apply Q.cs l x
  have sj : grp Q (Q.cs.simple j) K = K + t • J := by
    rw [reflect,jk]; change K - (2 * (-t / 2)) • J = _
    rw [show 2 * (-t / 2) = -t by ring,neg_smul,sub_neg_eq_add]
  have si : grp Q (Q.cs.simple i) (K + t • J) = a := by
    rw [reflect]; change _ - (2 * bf Q I (K + t • J)) • I = _
    rw [addPair,bf_smul_right,ik,ij,show (2 * (0 + t * -(1/2 : ℝ))) = -t by ring,
      neg_smul,sub_neg_eq_add]
  have sk : grp Q (Q.cs.simple k) J = c := by
    rw [reflect,kj]; change J - (2 * (-t / 2)) • K = _
    rw [show 2 * (-t / 2) = -t by ring,neg_smul,sub_neg_eq_add]
  have sr (l m : Q.B) : 0 ≤ (simpleRoot l : Q.B →₀ ℝ) m := by
    simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num
  have posa : IsPosRoot Q a := by
    refine ⟨?_,fun l => ?_⟩
    · rw [←si,←sj]; exact geometricRepresentation_mem_roots Q.cs _ (geometricRepresentation_mem_roots Q.cs _ (simpleRoot_mem_roots Q.cs k))
    · change 0 ≤ (simpleRoot k : Q.B →₀ ℝ) l + t * (simpleRoot j : Q.B →₀ ℝ) l + t * (simpleRoot i : Q.B →₀ ℝ) l
      exact add_nonneg (add_nonneg (sr k l) (mul_nonneg ht.le (sr j l))) (mul_nonneg ht.le (sr i l))
  have posc : IsPosRoot Q c := by
    refine ⟨?_,fun l => ?_⟩
    · rw [←sk]; exact geometricRepresentation_mem_roots Q.cs _ (simpleRoot_mem_roots Q.cs j)
    · change 0 ≤ (simpleRoot j : Q.B →₀ ℝ) l + t * (simpleRoot k : Q.B →₀ ℝ) l
      exact add_nonneg (sr j l) (mul_nonneg ht.le (sr k l))
  have ja : bf Q J a = 0 := by simp only [a,addPair,bf_smul_right,jk,jj,ji]; ring
  have jc : bf Q J c = 0 := by simp only [c,addPair,bf_smul_right,jj,jk]; nlinarith
  have jonly (l) (h : ¬InJ Q .S l) : l = j := by
    rcases all l with e | e | e
    · exact (h (e ▸ wi)).elim
    · exact e
    · exact (h (e ▸ wk)).elim
  have ha : InA Q .S a := ⟨posa,fun l h => by rw [jonly l h,pair_comm]; exact ja⟩
  have hc : InA Q .S c := ⟨posc,fun l h => by rw [jonly l h,pair_comm]; exact jc⟩
  have partA : partJ Q .S a = K + t • I := by
    ext l
    rcases all l with e | e | e <;> subst l <;>
      simp [partJ,a,I,J,K,simpleRoot,Finsupp.filter_apply,Finsupp.single_apply,wi,bj,wk,
        (show i ≠ j from fun e => bj (e ▸ wi)),(show k ≠ j from fun e => bj (e ▸ wk)),
        (show j ≠ i from fun e => bj (e ▸ wi)),(show j ≠ k from fun e => bj (e ▸ wk))]
  have partC : partJ Q .S c = t • K := by
    ext l
    rcases all l with e | e | e <;> subst l <;>
      simp [partJ,c,J,K,simpleRoot,Finsupp.filter_apply,Finsupp.single_apply,wi,bj,wk,
        (show i ≠ j from fun e => bj (e ▸ wi)),(show k ≠ j from fun e => bj (e ▸ wk)),
        (show j ≠ i from fun e => bj (e ▸ wi)),(show j ≠ k from fun e => bj (e ▸ wk))]
  have ea : bf Q J (lam Q a) = t/2 := by
    rw [lam_tie Q .S ha,lamFix,partA,bf_smul_right,addPair,bf_smul_right,jk,ji]; dsimp [epsJ]; ring
  have ec : bf Q J (lam Q c) = 1/2 := by
    rw [lam_tie Q .S hc,lamFix,partC,bf_smul_right,bf_smul_right,jk]; dsimp [epsJ]; nlinarith
  have ne : a ≠ c := by
    intro e
    rw [e,ec] at ea
    nlinarith
  refine ⟨a,c,ne,?_,ea,ec,?_,?_⟩
  · intro r; constructor
    · intro hr
      by_contra! neither
      have rj := hr.2 j bj
      have rc := roots_orthogonal Q .S hr hc neither.2
      have ra := roots_orthogonal Q .S hr ha neither.1
      change bf Q r J = 0 at rj
      change bf Q r (J + t • K) = 0 at rc
      change bf Q r (K + t • J + t • I) = 0 at ra
      simp only [addPair,bf_smul_right,rj,zero_add,mul_zero,add_zero] at rc ra
      have rk := (mul_eq_zero.mp rc).resolve_left ht.ne'
      rw [rk,zero_add] at ra
      have ri := (mul_eq_zero.mp ra).resolve_left ht.ne'
      obtain ⟨v,l,er⟩ := hr.1.1
      have norm : bf Q r r = 1 := by rw [←er]; exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans (geometricForm_simpleRoot_self _)
      rw [expand_pair,Finset.sum_eq_zero (fun l _ => by
        rcases all l with e | e | e <;> subst l
        · exact mul_eq_zero_of_right _ ri
        · exact mul_eq_zero_of_right _ rj
        · exact mul_eq_zero_of_right _ rk)] at norm
      norm_num at norm
    · rintro (rfl|rfl) <;> assumption
  · intro h
    have hz := (simple_fix Q j _).mp h
    rw [pair_comm] at hz
    linarith
  · intro h
    have hz := (simple_fix Q j _).mp h
    rw [pair_comm] at hz
    linarith

/-- The parabolic on J preserves the pairing with β. Its translates of an
outside original simple root are positive: their coordinate at that node is one. -/
theorem parabolic_simple_test (F : Refl) {β : Q.B →₀ ℝ}
    (hJ : ∀ j, InJ Q F j → bf Q β (simpleRoot j) = 0)
    {i : Q.B} (hi : ¬InJ Q F i) {v : Q.G} (hv : v ∈ parabolic Q.cs {j | InJ Q F j}) :
    IsPosRoot Q (grp Q v (simpleRoot i)) ∧
      bf Q (grp Q v (simpleRoot i)) β = bf Q (simpleRoot i) β := by
  classical
  let L := Finset.univ.filter (InJ Q F)
  have hg : v ∈ parabolic Q.cs ↑L := by
    have e : (↑L : Set Q.B) = {j | InJ Q F j} := by ext j; simp [L]
    rwa [e]
  have fixed (x : Q.B →₀ ℝ) (hx : ∀ j, InJ Q F j → bf Q x (simpleRoot j) = 0) :
      grp Q v x = x := by
    apply point_parabolic Q L _ hg
    apply (mem_EL Q L x).mpr
    intro j hj
    exact (simple_fix Q j x).mpr (hx j (by simpa [L] using hj))
  have form (x : Q.B →₀ ℝ) (hx : grp Q v x = x) :
      bf Q (grp Q v (simpleRoot i)) x = bf Q (simpleRoot i) x := by
    calc
      _ = bf Q (grp Q v (simpleRoot i)) (grp Q v x) := by rw [hx]
      _ = _ := geometricForm_geometricRepresentation Q.cs _ _ _
  have hom : grp Q v (omegaV Q i) = omegaV Q i := by
    apply fixed
    intro j hj
    rw [pair_comm,omega_pair]
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simp [simpleRoot,Finsupp.single_apply,ne,ne.symm]
  have coeff := form _ hom
  rw [omega_pair,omega_pair,simpleRoot_apply_self] at coeff
  have root : grp Q v (simpleRoot i) ∈ roots Q.cs := ⟨v,i,rfl⟩
  refine ⟨⟨root,?_⟩,form _ (fixed _ hJ)⟩
  rcases sign_root Q root with p | n
  · exact p
  · have h := n i; linarith

/-- After local dominance, a negative original simple root would have its whole
J-parabolic orbit outside both root subsystems. -/
theorem local_parabolic_obstruction {F : Refl} {β a c : Q.B →₀ ℝ}
    (hJ : ∀ j, InJ Q F j → bf Q β (simpleRoot j) = 0)
    (ha : DominantAt Q β a) (hc : DominantAt Q β c) {i : Q.B} (hi : ¬InJ Q F i)
    (neg : bf Q (simpleRoot i) β < 0) (v : Q.G) (hv : v ∈ parabolic Q.cs {j | InJ Q F j}) :
    bf Q (grp Q v (simpleRoot i)) (lam Q a) ≠ 0 ∧
      bf Q (grp Q v (simpleRoot i)) (lam Q c) ≠ 0 := by
  obtain ⟨pos,e⟩ := parabolic_simple_test Q F hJ hi hv
  exact ⟨fun h => neg.not_ge (e ▸ ha _ pos h),fun h => neg.not_ge (e ▸ hc _ pos h)⟩

/-- The unresolved part only concerns outside original nodes whose entire
J-parabolic orbit misses the two fixed-weight stabilizers. -/
def UncoveredSimple (F : Refl) : Prop :=
  ∀ (g : Q.G) (d : Bool), ColourChamber Q F g d →
  ∀ (a c β : Q.B →₀ ℝ), a ≠ c → (∀ r, InA Q F r ↔ r = a ∨ r = c) →
    IsPosRoot Q β → (∀ j, InJ Q F j → bf Q β (simpleRoot j) = 0) →
    DominantAt Q β a → DominantAt Q β c →
  ∀ i, ¬InJ Q F i →
    (∃ k, k ≠ i ∧ ¬InJ Q F k ∧ 0 < β k ∧ 0 < bf Q (simpleRoot k) β) →
    (∀ v ∈ parabolic Q.cs {j | InJ Q F j},
      bf Q (grp Q v (simpleRoot i)) (lam Q a) ≠ 0 ∧ bf Q (grp Q v (simpleRoot i)) (lam Q c) ≠ 0) →
    0 ≤ bf Q (simpleRoot i) β

theorem local_of_uncovered_orbits (F : Refl) (h : UncoveredSimple Q F) : LocalInChamber Q F := by
  intro g d ch a c β ne allR hβ hJ ha hc
  apply local_of_uncovered Q hβ hJ ha hc
  intro i hi _ _ other
  by_contra! neg
  exact neg.not_ge (h g d ch a c β ne allR hβ hJ ha hc i hi other
    (local_parabolic_obstruction Q hJ ha hc hi neg))

theorem unit_root_norm {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : bf Q r r = 1 := by
  obtain ⟨v,l,e⟩ := hr
  rw [←e]; exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans (geometricForm_simpleRoot_self _)

theorem dominant_root_positive {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) (hd : r ∈ F8.closedChamber Q.M) :
    IsPosRoot Q r := by
  refine ⟨hr,?_⟩
  rcases sign_root Q hr with h | h
  · exact h
  · have le : bf Q r r ≤ 0 := by
      rw [expand_pair]
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (by rw [pair_comm]; exact hd i)
    rw [unit_root_norm Q hr] at le
    norm_num at le

/-- The product of minus the identity with the root reflection belongs to the wall
parabolic of a dominant root. It fixes each fundamental weight off the walls. -/
theorem dominant_root_one_node (hm : HasMinusOne Q) {r : Q.B →₀ ℝ}
    (hr : r ∈ roots Q.cs) (hd : r ∈ F8.closedChamber Q.M) :
    ∃ i, ∀ j, j ≠ i → bf Q r (simpleRoot j) = 0 := by
  classical
  obtain ⟨m,em⟩ := hm
  obtain ⟨w,l,ew⟩ := hr
  have hr' : r ∈ roots Q.cs := ⟨w,l,ew⟩
  obtain ⟨i,pi,p⟩ := positive_simple_on_support Q (dominant_root_positive Q hr' hd)
  let s := m*(w*Q.cs.simple l*w⁻¹)
  have act (x : Q.B →₀ ℝ) : grp Q s x = -(x - (2*bf Q r x) • r) := by
    dsimp [s]; rw [group_mul,em]
    rw [show grp Q (w*Q.cs.simple l*w⁻¹) x = _ from geometricRepresentation_conj_apply Q.cs w l x,ew]
    rfl
  have hfix : grp Q s r = r := by rw [act,unit_root_norm Q hr',mul_one]; module
  have hmemb := (F9.Glue.fix_iff_mem_parabolic Q.cs hd s).mp hfix
  let L := (F9.wallIndices Q.M r).toFinset
  have hs : s ∈ parabolic Q.cs ↑L := by
    change s ∈ parabolic Q.cs (F9.wallIndices Q.M r) at hmemb
    simpa only [L,Set.coe_toFinset] using hmemb
  have fix : grp Q s (omegaV Q i) = omegaV Q i := by
    apply point_parabolic Q L _ hs
    apply (mem_EL Q L _).mpr
    intro j hj
    apply (simple_fix Q _ _).mpr
    have e : j ≠ i := by
      rintro rfl
      have e : bf Q (simpleRoot j) r = 0 := Set.mem_toFinset.mp hj
      exact p.ne' e
    rw [pair_comm,omega_pair]
    simp [simpleRoot,Finsupp.single_apply,e,e.symm]
  rw [act,omega_pair] at fix
  refine ⟨i,fun j hj => ?_⟩
  have zero : bf Q (omegaV Q i) (simpleRoot j) = 0 := by
    rw [pair_comm,omega_pair]; simp [simpleRoot,Finsupp.single_apply,hj,hj.symm]
  have eq := congrArg (fun x => bf Q x (simpleRoot j)) fix
  change bf Q (-(omegaV Q i - (2*r i) • r)) (simpleRoot j) = _ at eq
  simp only [bf,map_neg,LinearMap.neg_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at eq zero ⊢
  rw [zero] at eq
  exact (mul_eq_zero.mp (show (2*r i) * ((F16.CoxeterMatrix.geometricForm Q.M) r) (simpleRoot j) = 0 by linarith)).resolve_left (by positivity)

theorem dominant_representative_simple (hm : HasMinusOne Q) {F : Refl} {g : Q.G} {d : Bool}
    (ch : ColourChamber Q F g d) {β : Q.B →₀ ℝ} (hβ : IsPosRoot Q β) :
    ∃ (w : Q.G) (k : Q.B), IsPosRoot Q (grp Q w β) ∧ grp Q w β ∈ F8.closedChamber Q.M ∧
      SignedSimple Q g k (grp Q w β) := by
  obtain ⟨w,hd⟩ := F8.exists_mem_closedChamber Q.cs β
  let r := grp Q w β
  have hr : r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs _ hβ.1
  have hp := dominant_root_positive Q hr hd
  obtain ⟨i,wall⟩ := dominant_root_one_node Q hm hr hd
  by_cases hi : InJ Q F i
  · obtain ⟨k,_,e⟩ := (ch.2.2 r hp).mp ⟨hp,fun j hj => wall j (fun e => hj (e ▸ hi))⟩
    exact ⟨w,k,hp,hd,e⟩
  · obtain ⟨k,_,e⟩ := (ch.2.1 r hp).mp (fun j hj => wall j (fun e => hi (e ▸ hj)))
    exact ⟨w,k,hp,hd,Or.inl e⟩

theorem eq_dominant_in_stabilizer {a β : Q.B →₀ ℝ} (ha : DominantAt Q β a) (v : Q.G)
    (hv : grp Q v (lam Q a) = lam Q a) (hd : grp Q v β ∈ F8.closedChamber Q.M) :
    β = grp Q v β := by
  let r := grp Q v β
  have bound := local_pairing_max Q ha hd hv
  change bf Q r r ≤ bf Q r β at bound
  by_contra ne
  have pos := geometricForm_pos Q.cs (β-r) (sub_ne_zero.mpr ne)
  have norm : bf Q r r = bf Q β β := geometricForm_geometricRepresentation Q.cs _ _ _
  have symm := pair_comm Q β r
  simp only [bf,map_sub,LinearMap.sub_apply] at bound pos norm symm
  linarith

/-- On an original J-coordinate the projection to the two transverse roots
preserves that coordinate. -/
theorem two_label_coordinate (F : Refl) (hm : HasMinusOne Q) {a c : Q.B →₀ ℝ}
    (ne : a ≠ c) (allR : ∀ r, InA Q F r ↔ r = a ∨ r = c)
    (x : Q.B →₀ ℝ) {i : Q.B} (hi : InJ Q F i) :
    x i = bf Q a x * a i + bf Q c x * c i := by
  obtain ⟨m,em⟩ := hm
  have ha := (allR a).mpr (Or.inl rfl)
  have hc := (allR c).mpr (Or.inr rfl)
  let y := x - (bf Q a x) • a - (bf Q c x) • c
  have za := roots_orthogonal Q F ha hc ne
  have zc := (pair_comm Q c a).trans za
  have fact (j : Q.B) (hj : ¬InJ Q F j) : grp Q (m*cK Q F) (simpleRoot j) = simpleRoot j := by
    have col : cK Q F = Q.chi.prod (Q.chi.colour j) := by
      cases F <;> cases eq : Q.chi.colour j <;> simp_all [cK,InJ]
    rw [group_mul,col,own_colour_neg,em,neg_neg]
  have fix := fixed_colour_vector Q F (m*cK Q F) fact y (fun r h => by
    rcases (allR r).mp h with er | er
    · rw [er]
      simp only [y,bf,map_sub,map_smul,smul_eq_mul] at *
      rw [za,show (F16.CoxeterMatrix.geometricForm Q.M a) a = 1 from unit_root_norm Q ha.1.1]; ring
    · rw [er]
      simp only [y,bf,map_sub,map_smul,smul_eq_mul] at *
      rw [zc,show (F16.CoxeterMatrix.geometricForm Q.M c) c = 1 from unit_root_norm Q hc.1.1]; ring)
  rw [group_mul,em] at fix
  have e := congrArg (fun v : Q.B →₀ ℝ => v i) fix
  change -(cKb Q F y i) = y i at e
  rw [k_act,if_pos hi,sub_zero] at e
  change -(x i - bf Q a x * a i - bf Q c x * c i) = _ at e
  change -(x i - bf Q a x * a i - bf Q c x * c i) = x i - bf Q a x * a i - bf Q c x * c i at e
  linarith

theorem local_conjugate_has_other_neighbour (F : Refl) (hm : HasMinusOne Q) {a c β : Q.B →₀ ℝ}
    (ne : a ≠ c) (allR : ∀ r, InA Q F r ↔ r = a ∨ r = c)
    (hβ : IsPosRoot Q β) (hJ : ∀ i, InJ Q F i → bf Q β (simpleRoot i) = 0)
    (hd : DominantAt Q β c) (v : Q.G) (hv : grp Q v (lam Q c) = lam Q c)
    (ev : grp Q v β = a) : bf Q c β ≠ 0 := by
  intro zero
  have ha := (allR a).mpr (Or.inl rfl)
  obtain ⟨i,ai,pi⟩ := positive_simple_on_support Q ha.1
  have ni : InJ Q F i := by
    by_contra bad; exact pi.ne' ((pair_comm Q _ _).trans (ha.2 i bad))
  have ba : β ≠ a := by
    rintro rfl
    exact pi.ne' ((pair_comm Q _ _).trans (hJ i ni))
  have scalar : bf Q a β < 1 := by
    have normβ := unit_root_norm Q hβ.1
    have norma := unit_root_norm Q ha.1.1
    have p := geometricForm_pos Q.cs (β-a) (sub_ne_zero.mpr ba)
    have symm := pair_comm Q β a
    simp only [bf,map_sub,LinearMap.sub_apply] at p normβ norma symm ⊢
    linarith
  have closed : omegaV Q i ∈ F8.closedChamber Q.M := by
    intro j
    change 0 ≤ bf Q (simpleRoot j) (omegaV Q i)
    rw [omega_pair]; simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num
  have le := local_pairing_max Q hd closed hv
  rw [ev,pair_comm Q _ a,pair_comm Q _ β,omega_pair,omega_pair] at le
  have eq := two_label_coordinate Q F hm ne allR β ni
  rw [zero,zero_mul,add_zero] at eq
  nlinarith [mul_lt_mul_of_pos_right scalar ai]

def OddLink (i j : Q.B) : Prop := i ≠ j ∧ Odd (Q.M.M i j)

theorem simple_gram_angle (i j : Q.B) :
    bf Q (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / (Q.M.M i j : ℝ)) := by
  exact geometricForm_simpleRoot_simpleRoot i j

/-- The exact Coxeter matrix instance of the coverage obstruction. -/
theorem b3_simple_coverage_witness (i j k : Q.B) (all : ∀ l : Q.B, l=i ∨ l=j ∨ l=k)
    (wi : InJ Q .S i) (bj : ¬InJ Q .S j) (wk : InJ Q .S k)
    (ij : Q.M.M i j = 3) (jk : Q.M.M j k = 4) (ik : Q.M.M i k = 2) :
    ∃ a c : Q.B →₀ ℝ, a ≠ c ∧ (∀ r, InA Q .S r ↔ r=a ∨ r=c) ∧
      bf Q (simpleRoot j) (lam Q a) = Real.sqrt 2 / 2 ∧ bf Q (simpleRoot j) (lam Q c) = 1/2 ∧
      grp Q (Q.cs.simple j) (lam Q a) ≠ lam Q a ∧ grp Q (Q.cs.simple j) (lam Q c) ≠ lam Q c := by
  apply b3_middle_uncovered Q i j k all wi bj wk (Real.sqrt 2) (by positivity) (Real.sq_sqrt (by norm_num))
  · rw [simple_gram_angle,ij]; norm_num [Real.cos_pi_div_three]
  · rw [simple_gram_angle,jk]; norm_num [Real.cos_pi_div_four,neg_div]
  · rw [simple_gram_angle,ik]; norm_num

theorem b3_c2_coverage_failure (hm : HasMinusOne Q) (i j k : Q.B) (all : ∀ l : Q.B, l=i ∨ l=j ∨ l=k)
    (wi : InJ Q .S i) (bj : ¬InJ Q .S j) (wk : InJ Q .S k)
    (ij : Q.M.M i j = 3) (jk : Q.M.M j k = 4) (ik : Q.M.M i k = 2) :
    ∃ (g : Q.G) (d : Bool) (a c β : Q.B →₀ ℝ), ColourChamber Q .S g d ∧
      a ≠ c ∧ (∀ r, InA Q .S r ↔ r=a ∨ r=c) ∧ IsPosRoot Q β ∧
      (∀ l, InJ Q .S l → bf Q β (simpleRoot l) = 0) ∧ DominantAt Q β a ∧ DominantAt Q β c ∧
      grp Q (Q.cs.simple j) (lam Q a) ≠ lam Q a ∧ grp Q (Q.cs.simple j) (lam Q c) ≠ lam Q c := by
  obtain ⟨a,c,ne,allR,_,_,na,nc⟩ := b3_simple_coverage_witness Q i j k all wi bj wk ij jk ik
  have flip (l) : InJ Q .SR l ↔ ¬InJ Q .S l := by cases eq : Q.chi.colour l <;> simp [InJ,eq]
  obtain ⟨β,hβ,_⟩ := roots_cover_nodes Q .SR hm j ((flip j).mpr bj)
  have orth (l) (h : InJ Q .S l) := hβ.2 l (fun H => (flip l).mp H h)
  obtain ⟨g,d,ch⟩ := chamber_exists Q .S hm hβ.1 orth ((allR a).mpr (Or.inl rfl)) ((allR c).mpr (Or.inr rfl)) ne
  have lone (l) (n : ¬InJ Q .S l) : l=j := by
    rcases all l with e | e | e
    · exact (n (e ▸ wi)).elim
    · exact e
    · exact (n (e ▸ wk)).elim
  have dom := local_single_opposite Q hβ.1 orth (fun x y hx hy => (lone x hx).trans (lone y hy).symm)
  exact ⟨g,d,a,c,β,ch,ne,allR,hβ.1,orth,fun r hr _ => dom r hr,fun r hr _ => dom r hr,na,nc⟩

theorem edge_weight_bound {i j : Q.B} (e : i ≠ j)
    (h : bf Q (simpleRoot i) (simpleRoot j) ≠ 0) :
    bf Q (simpleRoot i) (simpleRoot j) ≤ -(1/2 : ℝ) := by
  rw [simple_gram_angle] at h ⊢
  have h1 := Q.M.off_diagonal i j e
  by_cases h0 : Q.M.M i j = 0
  · simp [h0] at *; norm_num
  have h2 : Q.M.M i j ≠ 2 := by intro eq; apply h; rw [eq]; norm_num
  have h3 : 3 ≤ Q.M.M i j := by omega
  have hR : (3 : ℝ) ≤ Q.M.M i j := by exact_mod_cast h3
  have c := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi / (Q.M.M i j : ℝ) by positivity)
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])
    (show Real.pi / (Q.M.M i j : ℝ) ≤ Real.pi / 3 from
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hR)
  rw [Real.cos_pi_div_three] at c
  linarith

theorem odd_link_nonzero {i j : Q.B} (h : OddLink Q i j) :
    bf Q (simpleRoot i) (simpleRoot j) ≠ 0 := by
  obtain ⟨ne,n,e⟩ := h
  have h1 := Q.M.off_diagonal i j ne
  have h3 : 3 ≤ Q.M.M i j := by omega
  have hR : (3 : ℝ) ≤ Q.M.M i j := by exact_mod_cast h3
  rw [simple_gram_angle]
  apply neg_ne_zero.mpr
  apply ne_of_gt
  apply Real.cos_pos_of_mem_Ioo
  have pi := Real.pi_pos
  have hle : Real.pi / (Q.M.M i j : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left pi.le (by norm_num) hR
  constructor
  · have hn : 0 < Real.pi / (Q.M.M i j : ℝ) := by positivity
    linarith
  · linarith

theorem no_four_cycle {i j k l : Q.B} (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (a : bf Q (simpleRoot i) (simpleRoot k) ≠ 0) (b : bf Q (simpleRoot i) (simpleRoot l) ≠ 0)
    (c : bf Q (simpleRoot j) (simpleRoot k) ≠ 0) (d : bf Q (simpleRoot j) (simpleRoot l) ≠ 0) :
    False := by
  let x : Q.B →₀ ℝ := simpleRoot i + simpleRoot j + simpleRoot k + simpleRoot l
  have ne : x ≠ 0 := by
    intro z; have e := congrArg (fun t : Q.B →₀ ℝ => t i) z
    simp [x,simpleRoot,Finsupp.single_apply,ij,ik,il,ij.symm,ik.symm,il.symm] at e
  have pos : 0 < bf Q x x := geometricForm_pos Q.cs _ ne
  have ea := edge_weight_bound Q ik a
  have eb := edge_weight_bound Q il b
  have ec := edge_weight_bound Q jk c
  have ed := edge_weight_bound Q jl d
  have eij := F73.RootApi.form_simpleRoot_nonpos (M := Q.M) i j ij
  have ekl := F73.RootApi.form_simpleRoot_nonpos (M := Q.M) k l kl
  have comm (p q : Q.B) := pair_comm Q (simpleRoot p) (simpleRoot q)
  simp only [x,bf,map_add,LinearMap.add_apply,geometricForm_simpleRoot_self] at pos
  simp only [bf] at ea eb ec ed comm
  linarith only [pos,ea,eb,ec,ed,eij,ekl,comm i j,comm i k,comm i l,comm j k,comm j l,comm k l]

theorem odd_link_parabolic_conj {i j : Q.B} (h : OddLink Q i j) {S : Set Q.B}
    (hi : i ∈ S) (hj : j ∈ S) :
    ∃ v ∈ parabolic Q.cs S, v * Q.cs.simple i * v⁻¹ = Q.cs.simple j := by
  obtain ⟨_,n,e⟩ := h
  let a := Q.cs.simple i
  let b := Q.cs.simple j
  let r := a*b
  have aa : a*a = 1 := by simpa [a,pow_two] using Q.cs.simple_sq i
  have bb : b*b = 1 := by simpa [b,pow_two] using Q.cs.simple_sq j
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_right aa
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_right bb
  have rr : r⁻¹ = b*a := by simp [r,mul_inv_rev,ai,bi]
  have swap : a*r⁻¹ = r*a := by rw [rr]; simp [r,mul_assoc]
  have move (t : ℕ) : a*(r^t)⁻¹ = r^t*a := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,mul_inv_rev,←mul_assoc,swap,mul_assoc,ih,←mul_assoc,←pow_succ',pow_succ]
  have rel : r^(n+n)*r = 1 := by
    rw [←pow_succ,show n+n+1 = Q.M.M i j by omega]
    exact Q.cs.simple_mul_simple_pow i j
  have re : r^(n+n) = r⁻¹ := calc
    _ = (r^(n+n)*r)*r⁻¹ := by group
    _ = r⁻¹ := by rw [rel,one_mul]
  refine ⟨r^n,Subgroup.pow_mem _ (Subgroup.mul_mem _ (simple_mem_parabolic Q.cs hi) (simple_mem_parabolic Q.cs hj)) _,?_⟩
  change r^n * a * (r^n)⁻¹ = b
  rw [mul_assoc,move,←mul_assoc,←pow_add,re,rr,mul_assoc,aa,mul_one]

def NodeConj (S : Set Q.B) (i j : Q.B) : Prop :=
  ∃ v ∈ parabolic Q.cs S, v * Q.cs.simple i * v⁻¹ = Q.cs.simple j

theorem node_conj_trans {S : Set Q.B} {i j k : Q.B} (a : NodeConj Q S i j) (b : NodeConj Q S j k) :
    NodeConj Q S i k := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  refine ⟨v*u,Subgroup.mul_mem _ hv hu,?_⟩
  calc
    _ = v*(u*Q.cs.simple i*u⁻¹)*v⁻¹ := by group
    _ = _ := by rw [eu,ev]

theorem odd_symm {i j : Q.B} (h : OddLink Q i j) : OddLink Q j i :=
  ⟨h.1.symm,(Q.M.symmetric i j) ▸ h.2⟩

theorem odd_colours {i j : Q.B} (h : OddLink Q i j) : Q.chi.colour i ≠ Q.chi.colour j :=
  fun eq => odd_link_nonzero Q h (geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi h.1 eq)

theorem odd_cut {S : Set Q.B} (hs : ∀ i j, i ∈ S → OddLink Q i j → j ∈ S)
    {i j : Q.B} (hi : i ∈ S) (v : Q.G) (conj : v * Q.cs.simple i * v⁻¹ = Q.cs.simple j) : j ∈ S := by
  classical
  let f (k : Q.B) : ℤˣ := if k ∈ S then -1 else 1
  have even (k l : Q.B) (hk : k ∈ S) (hl : l ∉ S) : Even (Q.M.M k l) := by
    apply Nat.not_odd_iff_even.mp
    exact fun h => hl (hs k l hk ⟨fun e => hl (e ▸ hk),h⟩)
  have lift : Q.M.IsLiftable f := by
    intro k l
    by_cases hk : k ∈ S <;> by_cases hl : l ∈ S <;> simp [f,hk,hl]
    · exact (even k l hk hl).neg_one_pow
    · rw [Q.M.symmetric k l]; exact (even l k hl hk).neg_one_pow
  let χ := Q.cs.lift ⟨f,lift⟩
  have ev (k : Q.B) : χ (Q.cs.simple k) = f k := Q.cs.lift_apply_simple lift k
  have ee := congrArg χ conj
  simp only [map_mul,map_inv,ev] at ee
  rw [mul_comm (χ v),mul_assoc,mul_inv_cancel,mul_one] at ee
  by_contra hj
  simp [f,hi,hj] at ee

theorem signed_action_conjugates {v : Q.G} {i j : Q.B}
    (h : grp Q v (simpleRoot i) = simpleRoot j ∨ grp Q v (simpleRoot i) = -simpleRoot j) :
    v*Q.cs.simple i*v⁻¹ = Q.cs.simple j := by
  apply geometricRepresentation_injective Q.cs
  apply LinearMap.ext
  intro x
  rw [geometricRepresentation_conj_apply,geometricRepresentation_simple_apply]
  change x - (2 * bf Q (grp Q v (simpleRoot i)) x) • (grp Q v (simpleRoot i)) =
    x - (2 * bf Q (simpleRoot j) x) • simpleRoot j
  rcases h with h | h
  · rw [h]
  · simp [h,bf]

theorem signed_nodes_conj {g w : Q.G} {i j : Q.B}
    (h : SignedSimple Q g j (grp Q w (grp Q g (simpleRoot i)))) :
    ∃ v : Q.G, v * Q.cs.simple i * v⁻¹ = Q.cs.simple j := by
  refine ⟨g⁻¹*w*g,signed_action_conjugates Q ?_⟩
  have act : grp Q (g⁻¹*w*g) (simpleRoot i) = grp Q g⁻¹ (grp Q w (grp Q g (simpleRoot i))) := by rw [group_mul,group_mul]
  rw [act]
  rcases h with h | h
  · left; rw [h]; exact geometricRepresentation_inv_apply_apply Q.cs _ _
  · right; rw [h,map_neg,show grp Q g⁻¹ (grp Q g (simpleRoot j)) = _ from geometricRepresentation_inv_apply_apply Q.cs g _]

theorem node_conj_oriented {S : Set Q.B} {i j : Q.B} (h : NodeConj Q S i j) (hj : j ∈ S) :
    ∃ v ∈ parabolic Q.cs S, grp Q v (simpleRoot i) = simpleRoot j := by
  obtain ⟨v,hv,ev⟩ := h
  let x := grp Q v (simpleRoot i)
  have root : x ∈ roots Q.cs := ⟨v,i,rfl⟩
  have neg : grp Q (Q.cs.simple j) x = -x := by
    change grp Q (Q.cs.simple j) (grp Q v (simpleRoot i)) = _
    rw [←group_mul,←ev,show v*Q.cs.simple i*v⁻¹*v = v*Q.cs.simple i by group,group_mul,
      show grp Q (Q.cs.simple i) (simpleRoot i) = _ from geometricRepresentation_simple_simpleRoot Q.cs i,map_neg]
  rcases sign_root Q root with pos | nonpos
  · exact ⟨v,hv,crossing Q j root pos (fun k => by rw [neg,Finsupp.neg_apply]; linarith [pos k])⟩
  · have eq : -x = simpleRoot j := crossing Q j ((neg_mem_roots_iff _ _).mpr root)
        (fun k => by simpa using nonpos k) (fun k => by rw [map_neg,neg,neg_neg]; exact nonpos k)
    exact ⟨Q.cs.simple j*v,Subgroup.mul_mem _ (simple_mem_parabolic Q.cs hj) hv,(group_mul Q _ _ _).trans (neg.trans eq)⟩

theorem local_node_move {F : Refl} {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {t r : Q.B →₀ ℝ} (ht : InA Q F t) {e i j : Q.B} (te : SignedSimple Q g e t)
    (rj : SignedSimple Q g j r) (hj : j ≠ e) (h : NodeConj Q {k | k ≠ e} i j) :
    ∃ w, grp Q w (lam Q t) = lam Q t ∧ grp Q w (grp Q g (simpleRoot i)) = r := by
  obtain ⟨v,hv,ev⟩ := node_conj_oriented Q h hj
  have fix (u : Q.G) (hu : u ∈ parabolic Q.cs {k | k ≠ e}) :
      grp Q (g*u*g⁻¹) (lam Q t) = lam Q t := by
    apply (chamber_deletion Q F ch ht te _).mpr
    rw [show g⁻¹*(g*u*g⁻¹)*g = u by group]; exact hu
  have act (u : Q.G) : grp Q (g*u*g⁻¹) (grp Q g (simpleRoot i)) = grp Q g (grp Q u (simpleRoot i)) := by
    rw [group_mul,show grp Q g⁻¹ (grp Q g (simpleRoot i)) = _ from geometricRepresentation_inv_apply_apply Q.cs g _,group_mul]
  rcases rj with er | er
  · exact ⟨g*v*g⁻¹,fix _ hv,by rw [act,ev,er]⟩
  · refine ⟨g*(Q.cs.simple j*v)*g⁻¹,fix _ (Subgroup.mul_mem _ (simple_mem_parabolic Q.cs hj) hv),?_⟩
    rw [act,group_mul,ev,show grp Q (Q.cs.simple j) (simpleRoot j) = _ from geometricRepresentation_simple_simpleRoot Q.cs j,map_neg,er]

theorem chamber_two_colours {F : Refl} {g : Q.G} {d : Bool} (ch : ColourChamber Q F g d)
    {a c : Q.B →₀ ℝ} (allR : ∀ r, InA Q F r ↔ r = a ∨ r = c)
    {x y : Q.B} (cx : Q.chi.colour x = !d) (cy : Q.chi.colour y = !d)
    (sx : SignedSimple Q g x a) (sy : SignedSimple Q g y c) :
    ∀ t, Q.chi.colour t = !d ↔ t = x ∨ t = y := by
  intro t
  constructor
  · intro col
    let r := grp Q g (simpleRoot t)
    have root : r ∈ roots Q.cs := ⟨g,t,rfl⟩
    have locate (b : Q.B →₀ ℝ) (hb : IsPosRoot Q b) (sb : SignedSimple Q g t b) : t=x ∨ t=y := by
      have hit := (allR b).mp ((ch.2.2 b hb).mpr ⟨t,col,sb⟩)
      rcases hit with e | e
      · exact Or.inl (signed_distinct Q (e ▸ sb) sx)
      · exact Or.inr (signed_distinct Q (e ▸ sb) sy)
    rcases sign_root Q root with pos | neg
    · exact locate r ⟨root,pos⟩ (Or.inl rfl)
    · exact locate (-r) ⟨(neg_mem_roots_iff _ _).mpr root,fun l => by simpa using neg l⟩ (Or.inr rfl)
  · rintro (rfl|rfl) <;> assumption

theorem bool_ne_iff_not (a b : Bool) : a ≠ b ↔ a = !b := by cases a <;> cases b <;> decide

theorem no_second_exit {d : Bool} {i o p u v : Q.B} (ci : Q.chi.colour i = d)
    (co : Q.chi.colour o = !d) (cp : Q.chi.colour p = !d) (op : o ≠ p)
    (cover : ∀ j, Q.chi.colour j = !d ↔ j=o ∨ j=p)
    (first : OddLink Q i o) (other : bf Q (simpleRoot i) (simpleRoot p) ≠ 0)
    (ui : u ≠ i) (ou : OddLink Q o u) (uv : OddLink Q u v) : v = o := by
  have cu : Q.chi.colour u = d := by
    have e := (bool_ne_iff_not _ _).mp (odd_colours Q (odd_symm Q ou))
    simpa [co] using e
  have cv := (bool_ne_iff_not _ _).mp (odd_colours Q (odd_symm Q uv))
  rw [cu] at cv
  rcases (cover v).mp cv with eq | eq
  · exact eq
  · subst v
    have ip : i ≠ p := by
      intro e; rw [e,cp] at ci; cases d <;> contradiction
    exact (no_four_cycle Q ui.symm op first.1 ip ou.1.symm uv.1 (odd_link_nonzero Q first)
      other (odd_link_nonzero Q (odd_symm Q ou)) (odd_link_nonzero Q uv)).elim

/-- For the conjugacy class of i it suffices to use paths of at most two odd
edges through a single omitted vertex, provided every odd neighbour of i
forces incidence with the other omitted vertex. -/
theorem two_star_conj {d : Bool} {i x y k : Q.B} (ci : Q.chi.colour i = d)
    (cx : Q.chi.colour x = !d) (cy : Q.chi.colour y = !d) (xy : x ≠ y)
    (cover : ∀ t, Q.chi.colour t = !d ↔ t=x ∨ t=y)
    (nx : OddLink Q i x → bf Q (simpleRoot i) (simpleRoot y) ≠ 0)
    (ny : OddLink Q i y → bf Q (simpleRoot i) (simpleRoot x) ≠ 0)
    (conj : ∃ v : Q.G, v*Q.cs.simple i*v⁻¹ = Q.cs.simple k) :
    (k ≠ x ∧ NodeConj Q {j | j ≠ x} i k) ∨ (k ≠ y ∧ NodeConj Q {j | j ≠ y} i k) := by
  classical
  let via (o t : Q.B) := OddLink Q i o ∧ (t=o ∨ OddLink Q o t)
  let seen : Set Q.B := {t | t=i ∨ via x t ∨ via y t}
  have rev (t) : Q.chi.colour t = !d ↔ t=y ∨ t=x := (cover t).trans or_comm
  have closed : ∀ u v, u ∈ seen → OddLink Q u v → v ∈ seen := by
    intro u v hu uv
    change v=i ∨ via x v ∨ via y v
    by_cases eq : u=i
    · subst u
      have cv := (bool_ne_iff_not _ _).mp (odd_colours Q (odd_symm Q uv))
      rw [ci] at cv
      rcases (cover v).mp cv with e | e
      · subst v; exact Or.inr (Or.inl ⟨uv,Or.inl rfl⟩)
      · subst v; exact Or.inr (Or.inr ⟨uv,Or.inl rfl⟩)
    · rcases (show u=i ∨ via x u ∨ via y u from hu).resolve_left eq with ⟨h,he|he⟩ | ⟨h,he|he⟩
      · subst u; exact Or.inr (Or.inl ⟨h,Or.inr uv⟩)
      · exact Or.inr (Or.inl ⟨h,Or.inl (no_second_exit Q ci cx cy xy cover h (nx h) eq he uv)⟩)
      · subst u; exact Or.inr (Or.inr ⟨h,Or.inr uv⟩)
      · exact Or.inr (Or.inr ⟨h,Or.inl (no_second_exit Q ci cy cx xy.symm rev h (ny h) eq he uv)⟩)
  obtain ⟨v,ev⟩ := conj
  have reach := odd_cut Q closed (show i ∈ seen from Or.inl rfl) v ev
  have ix : i ≠ x := by intro e; rw [e,cx] at ci; cases d <;> contradiction
  have iy : i ≠ y := by intro e; rw [e,cy] at ci; cases d <;> contradiction
  have branch (o p : Q.B) (ip : i ≠ p) (op : o ≠ p) (cc : Q.chi.colour o = Q.chi.colour p)
      (vk : via o k) : k ≠ p ∧ NodeConj Q {t | t ≠ p} i k := by
    obtain ⟨mid,e|edge⟩ := vk
    · subst k; exact ⟨op,odd_link_parabolic_conj Q mid ip op⟩
    · have kp : k ≠ p := fun h => odd_colours Q edge (cc.trans (congrArg Q.chi.colour h.symm))
      refine ⟨kp,node_conj_trans Q (j := o) ?_ ?_⟩
      · exact odd_link_parabolic_conj Q mid ip op
      · exact odd_link_parabolic_conj Q edge op kp
  rcases (show k=i ∨ via x k ∨ via y k from reach) with e | h | h
  · subst k
    exact Or.inl ⟨ix,1,Subgroup.one_mem _,by simp⟩
  · exact Or.inr (branch x y iy xy (cx.trans cy.symm) h)
  · exact Or.inl (branch y x ix xy.symm (cy.trans cx.symm) h)

theorem odd_forces_other_edge {F : Refl} (hm : HasMinusOne Q) {g : Q.G} {d : Bool}
    (ch : ColourChamber Q F g d) {a c : Q.B →₀ ℝ} (ne : a ≠ c)
    (allR : ∀ r, InA Q F r ↔ r=a ∨ r=c) {i x y : Q.B}
    (sx : SignedSimple Q g x a) (sy : SignedSimple Q g y c) (xy : x ≠ y) (iy : i ≠ y)
    (hβ : IsPosRoot Q (grp Q g (simpleRoot i)))
    (hJ : ∀ j, InJ Q F j → bf Q (grp Q g (simpleRoot i)) (simpleRoot j) = 0)
    (hd : DominantAt Q (grp Q g (simpleRoot i)) c) (h : OddLink Q i x) :
    bf Q (simpleRoot i) (simpleRoot y) ≠ 0 := by
  have hc := (allR c).mpr (Or.inr rfl)
  have e : NodeConj Q {k | k ≠ y} i x := odd_link_parabolic_conj Q h iy xy
  obtain ⟨v,fix,act⟩ := local_node_move Q ch hc sy sx xy e
  have nz := local_conjugate_has_other_neighbour Q F hm ne allR hβ hJ hd v fix act
  intro zero
  have zero' : bf Q (grp Q g (simpleRoot y)) (grp Q g (simpleRoot i)) = 0 :=
    (geometricForm_geometricRepresentation Q.cs g _ _).trans ((pair_comm Q _ _).trans zero)
  apply nz
  rcases sy with sign | sign
  · rwa [sign]
  · rw [sign]; simpa [bf] using congrArg Neg.neg zero'

theorem local_chamber_complete (F : Refl) (hm : HasMinusOne Q) : LocalInChamber Q F := by
  intro g d ch a c β ne allR hβ hJ da dc
  have ha := (allR a).mpr (Or.inl rfl)
  have hc := (allR c).mpr (Or.inr rfl)
  obtain ⟨x,cx,sx⟩ := (ch.2.2 a ha.1).mp ha
  obtain ⟨y,cy,sy⟩ := (ch.2.2 c hc.1).mp hc
  obtain ⟨i,ci,ei⟩ := (ch.2.1 β hβ).mp hJ
  subst β
  have xy : x ≠ y := by
    intro e; subst y
    rcases chamber_simple_covered Q ch ha hc ne x with z | z
    · exact (chamber_delete_pair Q F ch ha sx x).mp z rfl
    · exact (chamber_delete_pair Q F ch hc sy x).mp z rfl
  have ix : i ≠ x := by intro e; rw [e,cx] at ci; cases d <;> contradiction
  have iy : i ≠ y := by intro e; rw [e,cy] at ci; cases d <;> contradiction
  have cover := chamber_two_colours Q ch allR cx cy sx sy
  have nx := odd_forces_other_edge Q hm ch ne allR sx sy xy iy hβ hJ dc
  have ny := odd_forces_other_edge Q hm ch ne.symm (fun r => (allR r).trans or_comm) sy sx xy.symm ix hβ hJ da
  obtain ⟨w,k,_,hd,sk⟩ := dominant_representative_simple Q hm ch hβ
  have visits := two_star_conj Q ci cx cy xy cover nx ny (signed_nodes_conj Q sk)
  have finish (t : Q.B →₀ ℝ) (dt : DominantAt Q (grp Q g (simpleRoot i)) t)
      (move : ∃ v, grp Q v (lam Q t) = lam Q t ∧
        grp Q v (grp Q g (simpleRoot i)) = grp Q w (grp Q g (simpleRoot i))) :
      ∀ γ, IsPosRoot Q γ → 0 ≤ bf Q γ (grp Q g (simpleRoot i)) := by
    obtain ⟨v,hv,ev⟩ := move
    have hclosed : grp Q v (grp Q g (simpleRoot i)) ∈ F8.closedChamber Q.M := ev ▸ hd
    have e := eq_dominant_in_stabilizer Q dt v hv hclosed
    apply (original_dominance_iff Q _).mpr
    exact e ▸ hclosed
  rcases visits with ⟨kx,path⟩ | ⟨ky,path⟩
  · exact finish a da (local_node_move Q ch ha sx sk kx path)
  · exact finish c dc (local_node_move Q ch hc sy sk ky path)

end HXRF.LD3BAux

