/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part11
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
theorem unitProof_LD3B : HXLD3.LD3B := by
  intro Q F u L tb b z h hu hd g hg A C hne hf hc hall
  classical
  by_cases hm : HXRF.HasMinusOne Q
  · apply HXRF.LD3BAux.cases_hasMinusOne Q h hu hd hm _ hg hne hf hc hall
    apply HXRF.LD3BAux.local_of_chamber Q F hm
    exact HXRF.LD3BAux.local_chamber_complete Q F hm
  · exact Or.inl (HXRF.LD3BAux.cases_noMinusOne Q h hu hd hm hg hf)

namespace HXRF.LD4Aux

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

noncomputable def complementWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod false * Q.chi.prod true * Q.chi.prod false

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

noncomputable def labelSpan (σ : Finset (AtomOf (CPFVtx Q.B))) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ {y | ∃ a ∈ σ, ∃ x ∈ a.val, lam Q x.root = y}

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

theorem frame_equations (hnf : IsNF Q L u 1) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Mblk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hE : ∀ g ∈ parabolic Q.cs ↑L, vec Q g E = E) :
    ∃ g ∈ parabolic Q.cs ↑L, let p := g*b*cw Q; let t := p⁻¹*u*p
      (∀ a ∈ σ, ∀ x ∈ a.val, vec Q t (lam Q x.root) = vec Q (jWord Q F) (lam Q x.root)) ∧
      vec Q t (vec Q z⁻¹ E) = vec Q z⁻¹ E := by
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
  refine ⟨g,hg,ht,?_⟩
  change vec Q t (vec Q z⁻¹ E) = vec Q z⁻¹ E
  rw [hEq,← vec_mul,show t*p⁻¹ = p⁻¹*u by dsimp [t]; group,vec_mul,hE u hnf.2.1]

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

theorem omega_pair (i : Q.B) (x : Q.B →₀ ℝ) : bf Q x (omegaV Q i) = x i := by
  rw [pair_comm]
  have e : F16.CoxeterMatrix.geometricForm Q.M (omegaV Q i) = Finsupp.lapply (R := ℝ) i := by
    apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
    intro j
    change bf Q (omegaV Q i) (simpleRoot j) = (simpleRoot j : Q.B →₀ ℝ) i
    rw [omegaV_spec Q i (omega_exists Q i) j]
    simp [simpleRoot, Finsupp.single_apply]
  exact LinearMap.congr_fun e x

theorem simple_fix (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x ↔ bf Q x (simpleRoot i) = 0 := by
  rw [grp, geometricRepresentation_simple_apply, ← geometricForm_comm x (simpleRoot i)]
  simp [bf, simpleRoot_ne_zero, sub_eq_self]

theorem expand_pair (x y : Q.B →₀ ℝ) :
    bf Q x y = ∑ i, y i * bf Q x (simpleRoot i) := by
  have e : ∑ i, (y i) • (simpleRoot i : Q.B →₀ ℝ) = y := by
    exact (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr y
  conv_lhs => rw [← e]
  simp [bf, map_sum, smul_eq_mul]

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

end U09b3Aux

open U09b2Aux

variable (Q : CoxFactor)

theorem parabolic_root_in_span (L : Finset Q.B) {r : Q.B →₀ ℝ}
    (hr : r ∈ PhiL Q L) : r ∈ Submodule.span ℝ (simpleRoot '' (↑L : Set Q.B)) := by
  obtain ⟨w, hw, i, hi, rfl⟩ := hr
  have hα : simpleRoot i ∈ Submodule.span ℝ (simpleRoot '' (↑L : Set Q.B)) :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have hd : grp Q w (simpleRoot i) - simpleRoot i ∈
      Submodule.span ℝ (simpleRoot '' (↑L : Set Q.B)) := by
    exact F73.RootApi.parabolic_sub_mem_span Q.cs ↑L hw _
  simpa only [sub_add_cancel] using Submodule.add_mem _ hd hα

theorem card_colour_le (F : Refl) (L : Finset Q.B) (z : Q.G)
    (h : ∀ j, InJ Q F j → grp Q z (simpleRoot j) ∈ PhiL Q L) :
    (TWC.jSet Q.chi F).card ≤ L.card := by
  classical
  let J := TWC.jSet Q.chi F
  let S := Submodule.span ℝ (simpleRoot '' (↑L : Set Q.B))
  let v (j : J) : S := ⟨grp Q z (simpleRoot j.val),
    parabolic_root_in_span Q L (h _ ((HXLD4.mem_jSet Q F _).1 j.property))⟩
  have hi : LinearIndependent ℝ (fun i : Q.B => (simpleRoot i : Q.B →₀ ℝ)) :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).linearIndependent
  have hj := (hi.comp (fun j : J => j.val) Subtype.val_injective).map'
    (grp Q z) (LinearMap.ker_eq_bot.mpr (F16.Glue.geometricRepresentation_apply_injective Q.cs z))
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp S.subtype
    exact hj
  have hdim : Module.finrank ℝ S ≤ L.card := by
    have he : simpleRoot '' (↑L : Set Q.B) = ↑(L.image (fun i => (simpleRoot i : Q.B →₀ ℝ))) := by simp
    let P := L.image (fun i => (simpleRoot i : Q.B →₀ ℝ))
    have hb : Module.finrank ℝ (Submodule.span ℝ (↑P : Set (Q.B →₀ ℝ))) ≤ P.card := by
      exact finrank_span_finset_le_card _
    exact (congrArg (fun X : Set (Q.B →₀ ℝ) => Module.finrank ℝ (Submodule.span ℝ X)) he).le.trans
      (hb.trans Finset.card_image_le)
  simpa [J] using hv.fintype_card_le_finrank.trans hdim

theorem normal_card_lt (L : Finset Q.B) (u : Q.G) (hn : IsNF Q L u 1)
    (hm : Mixed Q u 1) : L.card < Fintype.card Q.B := by
  classical
  apply lt_of_le_of_ne (Finset.card_le_univ L)
  intro he
  have hall := Finset.eq_univ_of_card L he
  apply hm.1
  intro x hx
  rw [one_smul] at hx
  apply pair_ext Q
  intro i
  have hfix := ((hn.2.2 x).1 hx).1 i (by simp [hall])
  simpa [bf] using (simple_fix Q i x).1 hfix

theorem glue : HXLD4.LD4Glue := by
  classical
  intro h1 h2 h3 _hr hA Q F hJ hn
  rw [HXLD4.oldVertexAtF_iff]
  intro hC u L tb b z hs
  have hroots := hA Q F u L tb b z hJ hn hs
  have hle := card_colour_le Q F L z hroots
  have hlt := normal_card_lt Q L u hs.1 hs.2.1
  have hdim := hs.2.2.1
  have hbound : (piece Q (some F) u 1).sup Finset.card ≤ (TWC.jSet Q.chi F).card :=
    Finset.sup_le fun σ hσ => (h1 Q F u σ hσ).1
  have hsize : 2 ≤ (TWC.jSet Q.chi F).card := by
    unfold dim at hdim
    omega
  have hnorth := hs.2.2.2.2.2.2.2.1
  have hne : L.card ≠ (TWC.jSet Q.chi F).card := by
    intro he
    apply hnorth
    refine ⟨hroots, he.trans (congrArg Finset.card ?_)⟩
    ext i
    simp [HXLD4.mem_jSet]
  exact h3 Q hC F u L tb b z hs ((h2 Q F u hJ).2 hs.2.2.1) (by omega)

open U04Aux

theorem new_B_face (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (hs : InScopeV Q F u L tb b z) :
    ∃ σ ∈ Mblk Q F u 1 L b, σ.Nonempty ∧ σ ∉ Kbefore Q F u 1 L tb b := by
  classical
  obtain ⟨_,_,_,ho,hz,hcore,hne,_,σ,hU,hn⟩ := hs
  have hnew : σ ∉ Kbefore Q F u 1 L tb b := fun h => hn (Finset.mem_filter.mpr ⟨hU,h⟩)
  refine ⟨σ, Finset.mem_filter.mpr ⟨hU, ?_⟩, ?_, hnew⟩
  · intro A hA hN
    have h : A ∈ Ablk Q F u 1 L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,hU,hA⟩,hN⟩
    simpa [hcore.1] using h
  · apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    obtain ⟨k,hk⟩ := Q.cs.exists_rightDescent_of_ne_one hne
    exact hnew (empty_old Q F u L tb b (earlier_of_descent Q L tb b z ho hz hk) hU)

theorem q_simple (L : Finset Q.B) (z : Q.G) (i : Q.B) :
    bf Q (qv Q L z) (simpleRoot i) =
      ∑ k, (grp Q z (simpleRoot i)) k * (if k ∈ L then 0 else 1) := by
  classical
  change bf Q (grp Q z⁻¹ (eL Q L)) _ = _
  rw [show bf Q (grp Q z⁻¹ (eL Q L)) (simpleRoot i) =
    bf Q (eL Q L) (grp Q z (simpleRoot i)) from form_move Q z _ _,
    expand_pair]
  simp_rw [eL_pair Q L (omega_exists Q)]

theorem no_descent_pos (z : Q.G) (i : Q.B) (h : ¬ DR Q z i) :
    F8.IsNonneg (grp Q z (simpleRoot i)) := by
  apply F8.nonneg_of_length_lt Q.cs
  unfold DR at h
  rcases Q.cs.length_mul_simple z i with e | e <;> omega

theorem minimum_left_pos (L : Finset Q.B) (b z : Q.G) (hz : IsBlockMin Q L b z)
    {k : Q.B} (hk : k ∈ L) : F8.IsNonneg (grp Q z⁻¹ (simpleRoot k)) := by
  apply no_descent_pos
  intro hd
  change Q.cs.length (z⁻¹ * Q.cs.simple k) < Q.cs.length z⁻¹ at hd
  have hh : Q.cs.length (Q.cs.simple k * z) < Q.cs.length z := by
    rw [← Q.cs.length_inv (Q.cs.simple k * z),mul_inv_rev,Q.cs.inv_simple,← Q.cs.length_inv z]
    exact hd
  obtain ⟨g,hg,hzg⟩ := hz.1
  have hle : kap Q L b ≤ Q.cs.length (Q.cs.simple k * z) := Nat.sInf_le
    ⟨Q.cs.simple k * g, Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic Q.cs hk) hg,
      by rw [hzg]; group⟩
  rw [← hz.2] at hle
  omega

theorem q_zero_root (L : Finset Q.B) (b z : Q.G) (hz : IsBlockMin Q L b z)
    (j : Q.B) (hp : F8.IsNonneg (grp Q z (simpleRoot j)))
    (hzero : bf Q (qv Q L z) (simpleRoot j) = 0) : grp Q z (simpleRoot j) ∈ PhiL Q L := by
  classical
  let r := grp Q z (simpleRoot j)
  have hr : r ∈ roots Q.cs := ⟨z,j,rfl⟩
  rw [q_simple] at hzero
  have hsupp (k : Q.B) (hk : k ∉ L) : r k = 0 := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (Finset.univ : Finset Q.B)) =>
      mul_nonneg (hp i) (show 0 ≤ (if i ∈ L then (0:ℝ) else 1) by split <;> norm_num))).mp hzero k (Finset.mem_univ _)
    simpa [hk] using H
  obtain ⟨k,hk⟩ : ∃ k, r k ≠ 0 := by
    by_contra! he
    exact F16.Glue.root_ne_zero Q.cs hr (Finsupp.ext fun i => he i)
  have hkL : k ∈ L := by_contra fun h => hk (hsupp _ h)
  let v := grp Q z⁻¹ (simpleRoot k)
  have hvpos := minimum_left_pos Q L b z hz hkL
  have hvroot : v ∈ roots Q.cs := ⟨z⁻¹,k,rfl⟩
  have hsum : ∑ i, r i • grp Q z⁻¹ (simpleRoot i) = simpleRoot j := by
    rw [← show grp Q z⁻¹ (∑ i, r i • simpleRoot i) =
        ∑ i, r i • grp Q z⁻¹ (simpleRoot i) by simp]
    have hre : ∑ i, r i • simpleRoot i = r :=
      (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr r
    rw [hre]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs z _
  have hvcoord (l : Q.B) (hl : l ≠ j) : v l = 0 := by
    have he := congrArg (fun x : Q.B →₀ ℝ => x l) hsum
    have he' : ∑ i, r i * grp Q z⁻¹ (simpleRoot i) l = 0 := by
      simpa [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        simpleRoot, Finsupp.single_apply, Ne.symm hl,hl] using he
    have hnn (i) (_ : i ∈ (Finset.univ : Finset Q.B)) :
        0 ≤ r i * grp Q z⁻¹ (simpleRoot i) l := by
      by_cases hi : i ∈ L
      · exact mul_nonneg (hp i) (minimum_left_pos Q L b z hz hi l)
      · simp [hsupp i hi]
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp he' k (Finset.mem_univ k))).resolve_left hk
  have hv : v = simpleRoot j := by
    exact F73.RootApi.eq_simpleRoot_of_support Q.cs ⟨hvroot,hvpos⟩ j hvcoord
  have he := congrArg (grp Q z) hv
  change grp Q z (grp Q z⁻¹ (simpleRoot k)) = r at he
  rw [grp_inv_apply] at he
  exact ⟨1,(parabolic Q.cs ↑L).one_mem,k,hkL,(F16.Glue.geometricRepresentation_one_apply Q.cs _).trans he⟩

theorem signs (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (hs : InScopeV Q F u L tb b z) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) :
    (∀ j, InJ Q F j → 0 ≤ bf Q (qv Q L z) (simpleRoot j)) ∧
    ∀ A ∈ σ, ∀ x ∈ A.val, ∀ j, InJ Q F j →
      0 < bf Q (qv Q L z) (simpleRoot j) → x.root j = 0 := by
  classical
  obtain ⟨hnf,_,_,_,hz,hcore,_⟩ := hs
  have hq (j) (hj : InJ Q F j) : 0 ≤ bf Q (qv Q L z) (simpleRoot j) := by
    rw [q_simple]
    have hp := no_descent_pos Q z j (fun h => hcore.2 ⟨j,hj,h,h⟩)
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (by split <;> norm_num)
  refine ⟨hq,?_⟩
  have hE (g) (hg : g ∈ parabolic Q.cs ↑L) : grp Q g (eL Q L) = eL Q L := by
    apply parabolic_fixes Q L _ hg
    intro i hi
    exact (simple_fix Q i _).2 (by rw [eL_pair Q L (omega_exists Q),if_pos hi])
  obtain ⟨g,hg,ht,htq⟩ := frame_equations Q F u L b z hnf hz hσ (eL Q L) hE
  let t := (g*b*cw Q)⁻¹*u*(g*b*cw Q)
  change grp Q t (qv Q L z) = qv Q L z at htq
  intro A hA x hx
  have hact := ht A hA x hx
  change grp Q t (lam Q x.root) = grp Q (jWord Q F) (lam Q x.root) at hact
  have he := F16.Glue.geometricForm_geometricRepresentation Q.cs t (qv Q L z) (lam Q x.root)
  change bf Q (grp Q t _) (grp Q t _) = _ at he
  rw [htq,hact] at he
  have hc : lam Q (cKb Q F x.root) = -(grp Q (jWord Q F) (lam Q x.root)) := by
    cases F <;> exact U09b3Aux.lam_cKb Q _ _
  have hM : bf Q (qv Q L z) (Mv Q F x.root) = 0 := by
    unfold Mv bf
    rw [map_smul,map_add,hc,map_neg]
    rw [smul_eq_mul]
    change bf Q (qv Q L z) (grp Q (jWord Q F) (lam Q x.root)) = bf Q (qv Q L z) (lam Q x.root) at he
    unfold bf at he
    rw [he]; ring
  rw [U09b3Aux.Mv_eq, lamFix] at hM
  have hZ : bf Q (qv Q L z) (partJ Q F x.root) = 0 := by
    unfold bf at hM
    rw [map_smul,smul_eq_mul] at hM
    exact (mul_eq_zero.mp hM).resolve_left (epsJ_half_ne_zero F)
  rw [expand_pair] at hZ
  have hxu : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  have hn := nfree_excludes_N_label Q F u L b hσ hxu
  have hm : x.root ∈ aPos Q.cs := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp
    (F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u (Finset.mem_filter.mp
    (Finset.mem_filter.mp hσ).1).1) hxu)).1
  have ha (j) (hj : InJ Q F j) : 0 ≤ x.root j := by
    rcases (mem_aPos _ _).mp hm with hp | ⟨k,hk⟩
    · exact hp.2 j
    · have hne : j ≠ k := by rintro rfl; exact hn ⟨j,hj,hk⟩
      simp [hk,simpleRoot,Finsupp.single_apply,Ne.symm hne,hne]
  have hs' (i) (_ : i ∈ (Finset.univ : Finset Q.B)) :
      0 ≤ partJ Q F x.root i * bf Q (qv Q L z) (simpleRoot i) := by
    by_cases hi : InJ Q F i
    · simpa [partJ,hi] using mul_nonneg (ha i hi) (hq i hi)
    · simp [partJ,hi]
  intro j hj hjpos
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hs').mp hZ j (Finset.mem_univ _)
  simpa [partJ,hj,ne_of_gt hjpos] using h0

theorem transverse_stabilizer (F : Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)
    (hs : InScopeV Q F u L tb b z) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) {j : Q.B}
    (hj : InJ Q F j) (hjp : 0 < bf Q (qv Q L z) (simpleRoot j)) :
    ∃ g ∈ parabolic Q.cs ↑L, ∃ d : Q.G, let p := g*b*cw Q
      let t := d⁻¹*(p⁻¹*u*p)
      grp Q d (omegaV Q j) = omegaV Q j ∧ grp Q t (qv Q L z) = qv Q L z ∧
      ∀ A ∈ σ, ∀ x ∈ A.val, grp Q t (lam Q x.root) = lam Q x.root := by
  classical
  obtain ⟨hn,hco⟩ := signs Q F u L tb b z hs hσ
  let q := qv Q L z
  have hE (g) (hg : g ∈ parabolic Q.cs ↑L) : grp Q g (eL Q L) = eL Q L := by
    apply parabolic_fixes Q L _ hg
    intro i hi
    exact (simple_fix Q i _).2 (by rw [eL_pair Q L (omega_exists Q),if_pos hi])
  obtain ⟨g,hg,ht,htq⟩ := frame_equations Q F u L b z hs.1 hs.2.2.2.2.1 hσ (eL Q L) hE
  let c := TWM.jcol F
  let J := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = c)
  let D := J.filter (fun i => bf Q q (simpleRoot i) = 0)
  have hJ (i) : i ∈ J ↔ InJ Q F i := by cases F <;> simp [J,c,TWM.jcol,InJ]
  have hD (i) : i ∈ D ↔ InJ Q F i ∧ bf Q q (simpleRoot i) = 0 := by
    simp [D,hJ]
  have hdcol (i) (hi : i ∈ D) : Q.chi.colour i = c :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hcomm : (↑D : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) := by
    intro i hi k hk hik
    exact Q.chi.comm i k ((hdcol i hi).trans (hdcol k hk).symm)
  let d := D.noncommProd Q.cs.simple hcomm
  have hformula (y : Q.B →₀ ℝ) : grp Q d y = y - ∑ i ∈ D, (2 * bf Q y (simpleRoot i)) • simpleRoot i :=
    colour_sum Q c D hdcol hcomm y
  have hfix (y : Q.B →₀ ℝ) (hy : ∀ i ∈ D, bf Q y (simpleRoot i) = 0) : grp Q d y = y := by
    rw [hformula,Finset.sum_eq_zero (fun i hi => by rw [hy i hi]; simp),sub_zero]
  have hq : grp Q d q = q := hfix q fun i hi => ((hD i).1 hi).2
  have hω : grp Q d (omegaV Q j) = omegaV Q j := by
    apply hfix
    intro i hi
    have hij : i ≠ j := by
      intro e
      exact hjp.ne' (e ▸ ((hD i).1 hi).2)
    rw [omegaV_spec Q j (omega_exists Q j) i,if_neg hij]
  let w := (g*b*cw Q)⁻¹*u*(g*b*cw Q)
  change grp Q w q = q at htq
  have hinv (y : Q.B →₀ ℝ) : grp Q d⁻¹ (grp Q d y) = y :=
    F16.Glue.geometricRepresentation_inv_apply_apply Q.cs d y
  refine ⟨g,hg,d,hω,?_,?_⟩
  · change grp Q (d⁻¹*w) q = q
    rw [group_mul,htq]
    simpa only [hq] using hinv q
  · intro A hA x hx
    let y := lam Q x.root
    have he : grp Q (jWord Q F) y = grp Q d y := by
      rw [show jWord Q F = Q.chi.prod c by cases F <;> rfl]
      rw [show grp Q (Q.chi.prod c) y = y - ∑ i ∈ J, (2 * bf Q y (simpleRoot i)) • simpleRoot i from
        colour_sum Q c J (fun i hi => (Finset.mem_filter.mp hi).2) _ y, hformula]
      congr 1
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      have hJi := (hJ i).1 hi
      have hne : bf Q q (simpleRoot i) ≠ 0 := fun h => hnot ((hD i).2 ⟨hJi,h⟩)
      have hx0 := hco A hA x hx i hJi (lt_of_le_of_ne (hn i hJi) hne.symm)
      have hz' : bf Q y (simpleRoot i) = 0 := by
        dsimp only [y]; rw [lam_pair,hx0]; ring
      simp [hz']
    change grp Q (d⁻¹*w) y = y
    rw [group_mul,show grp Q w y = grp Q (jWord Q F) y from ht A hA x hx,he,hinv]

open U09b3Aux

theorem core_excludes_fixed_weight (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b z : Q.G) (hc : IsCoreBlock Q F u 1 L b z) {j : Q.B} (hj : InJ Q F j)
    (g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) :
    let p := g*b*cw Q
    grp Q (p⁻¹*u*p) (omegaV Q j) ≠ omegaV Q j := by
  classical
  let a : Q.B →₀ ℝ := -simpleRoot j
  let s := g*b
  let p := s*cw Q
  let w := p⁻¹*u*p
  change grp Q w (omegaV Q j) ≠ omegaV Q j
  intro hw
  let c : ℝ := -(if Q.chi.colour j = true then 1 else -1) / 2
  have hl : lam Q a = c • omegaV Q j := by
    apply pair_ext Q
    intro i
    rw [lam_pair]
    unfold bf
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    change _ = c * bf Q (omegaV Q j) (simpleRoot i)
    rw [omegaV_spec Q j (omega_exists Q j) i]
    by_cases hi : i = j
    · subst i; simp [a,c,F16.Glue.simpleRoot_apply_self]
    · simp [a,c,simpleRoot,Finsupp.single_apply,hi,Ne.symm hi]
  have hw' : grp Q w (lam Q a) = lam Q a := by rw [hl,map_smul,hw]
  let v := sheetV Q s a
  have hpt : grp Q p (lam Q a) = v.pt := by
    change grp Q (s*cw Q) (grp Q (cw Q) (xv Q.chi a)) = grp Q s (xv Q.chi a)
    rw [← group_mul,mul_assoc,show cw Q*cw Q = 1 from F44.Bridge.prod_mul_self Q.cs Q.chi false,mul_one]
  have hu : grp Q u v.pt = v.pt := by
    rw [← hpt,← group_mul,show u*p = p*w by dsimp [w]; group,group_mul,hw']
  have ha : a ∈ aPos Q.cs := F44.Vert.neg_simpleRoot_mem_aPos Q.cs j
  have hv : v ∈ verts (cpf Q.cs Q.chi) := F16.cpf_face_subset_verts Q.cs Q.chi _
    ((singleton_mem_cpf _ _ _).2 ⟨ha,s,rfl⟩) (Finset.mem_singleton_self v)
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hv
  have hr : (pieceT Q (some F) u 1 v).root = v.root := fixed_N_label Q F u j hj v rfl
  have hp : (pieceT Q (some F) u 1 v).pt = grp Q u v.pt := by
    change (Fx Q.chi F (act Q.cs u (dact 1 v))).pt = _
    rw [dact_id]
    cases F with
    | S =>
      change (Sx Q.chi _).pt = _
      rw [F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨j,hj,rfl⟩]; rfl
    | SR =>
      change (SRx Q.chi _).pt = _
      rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨j,hj,rfl⟩]; rfl
  have he : pieceT Q (some F) u 1 v = v := by
    cases e : pieceT Q (some F) u 1 v with
    | mk r y =>
      rw [e] at hr hp
      exact congrArg₂ CPFVtx.mk hr (hp.trans hu)
  obtain ⟨A,_,⟨x,hx,hroot⟩,hA,_⟩ := singleton_build Q F u b g L hg a ha he
  exact off_N Q hc hA hx ⟨j,hj,hroot⟩

theorem fixer_of_root_condition (U : Submodule ℝ (Q.B →₀ ℝ)) (v : Q.B →₀ ℝ)
    (t : Q.G) (ht : ∀ y ∈ U, grp Q t y = y)
    (hr : ∀ r ∈ roots Q.cs, (∀ y ∈ U, bf Q r y = 0) → bf Q r v = 0) :
    grp Q t v = v := by
  obtain ⟨a,ha,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  have hz (r) (h : r ∈ roots Q.cs) (h0 : bf Q r a = 0) : bf Q r v = 0 := by
    apply hr r h
    obtain ⟨w,i,e⟩ := h
    let f := w*Q.cs.simple i*w⁻¹
    have hact (y : Q.B →₀ ℝ) : grp Q f y = y - (2 * bf Q r y) • r := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple i*w⁻¹) y = _
      rw [F16.Glue.geometricRepresentation_conj_apply,e]
      rfl
    have hh := hgen f ⟨w,i,rfl⟩ (by change grp Q f a = a; rw [hact,h0]; simp)
    intro y hy
    have he := hh y hy
    change grp Q f y = y at he
    rw [hact,sub_eq_self] at he
    have hmul := (smul_eq_zero.mp he).resolve_right (F16.Glue.root_ne_zero Q.cs ⟨w,i,e⟩)
    linarith
  have hle := stabilizer_pairing_le Q a (-v) v t (ht a ha) (by
    intro r h hh
    change 0 ≤ bf Q r (-v) * bf Q r v
    rw [hz r h hh,mul_zero])
  change bf Q (grp Q t v) (-v) ≤ bf Q v (-v) at hle
  have norm := F16.Glue.geometricForm_geometricRepresentation Q.cs t v v
  change bf Q (grp Q t v) (grp Q t v) = bf Q v v at norm
  by_contra hne
  have hpos := F16.Glue.geometricForm_pos Q.cs _ (sub_ne_zero.mpr hne)
  change 0 < bf Q (grp Q t v - v) (grp Q t v - v) at hpos
  have hc := pair_comm Q v (grp Q t v)
  unfold bf at hpos hle norm hc
  simp only [map_sub,LinearMap.sub_apply,map_neg] at hpos hle
  linarith

def FaceWall : Prop :=
  ∀ (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (j : Q.B) (q : Q.B →₀ ℝ),
    T ∈ gammaC Q.chi → (∀ a ∈ T, a j = 0) →
    (∀ r ∈ positiveRoots Q.cs, (∀ a ∈ T, bf Q r (lam Q a) = 0) → 0 ≤ bf Q r q) →
    0 < bf Q q (simpleRoot j) →
    ∀ r ∈ roots Q.cs, (∀ a ∈ T, bf Q r (lam Q a) = 0) → bf Q r q = 0 → r j = 0

def ClusterFlat : Prop :=
  ∀ (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (j : Q.B),
    T ∈ gammaC Q.chi → (∀ a ∈ T, a j = 0) →
    ∀ y : Q.B →₀ ℝ, (∀ a ∈ T, bf Q y (lam Q a) = 0) → y j = 0 →
      y ∈ Submodule.span ℝ {r | r ∈ roots Q.cs ∧ (∀ a ∈ T, bf Q r (lam Q a) = 0) ∧ r j = 0}

theorem negative_weight (j : Q.B) :
    lam Q (-simpleRoot j) = (-(if Q.chi.colour j = true then 1 else -1 : ℝ) / 2) • omegaV Q j := by
  apply pair_ext Q
  intro i
  rw [lam_pair]
  unfold bf
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change _ = _ * bf Q (omegaV Q j) (simpleRoot i)
  rw [omegaV_spec Q j (omega_exists Q j) i]
  by_cases hi : i = j
  · subst i; simp [F16.Glue.simpleRoot_apply_self]
  · simp [simpleRoot,Finsupp.single_apply,hi,Ne.symm hi]

theorem perp_negative (r : Q.B →₀ ℝ) (j : Q.B) :
    bf Q r (lam Q (-simpleRoot j)) = 0 ↔ r j = 0 := by
  rw [negative_weight]
  change F16.CoxeterMatrix.geometricForm Q.M r (_ • _) = 0 ↔ _
  rw [map_smul,smul_eq_mul]
  change _ * bf Q r (omegaV Q j) = 0 ↔ _
  rw [omega_pair]
  cases h : Q.chi.colour j <;> norm_num

theorem extend_negative (T : Finset (Q.B →₀ ℝ)) (j : Q.B) (hT : T ∈ gammaC Q.chi)
    (hzero : ∀ v ∈ T, v j = 0) : insert (-simpleRoot j) T ∈ gammaC Q.chi := by
  classical
  obtain ⟨hpos,hcompat⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hT
  have hneg := F44.Vert.neg_simpleRoot_mem_aPos Q.cs j
  have ap (x) (hx : x ∈ T) : x ∈ aPos Q.cs := ((F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT).1 hx
  have hsimp (x) (hx : x ∈ T) : Compat Q.chi (-simpleRoot j) x :=
    ⟨0,j,rfl,by simpa using hzero x hx⟩
  apply (F44.Bridge.mem_gammaC_iff _ _).mpr
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hneg
    · exact ap a ha
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with e | hb
      · exact (hab e.symm).elim
      · exact hsimp b hb
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (F44.Bridge.compat_symm Q.cs Q.irr Q.chi hneg (hpos ha) (Ne.symm hab)).mp (hsimp a ha)
      · exact hcompat a ha b hb hab

theorem cluster_fixed_span (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    ∃ w : Q.G, ∀ y, grp Q w y = y ↔ y ∈ Submodule.span ℝ (lam Q '' (↑T : Set (Q.B →₀ ℝ))) := by
  obtain ⟨w,hw⟩ := (F72.full_face_fix Q.cs Q.irr Q.chi T hT).2
  let c := cw Q
  let P := Submodule.span ℝ (xv Q.chi '' (↑T : Set (Q.B →₀ ℝ)))
  have hP (x) : x ∈ P ↔ grp Q w x = x := by
    dsimp only [P]
    rw [← hw]
    change grp Q w x - x = 0 ↔ _
    exact sub_eq_zero
  have hmap : P.map (grp Q c) = Submodule.span ℝ (lam Q '' (↑T : Set (Q.B →₀ ℝ))) := by
    rw [show P = Submodule.span ℝ (xv Q.chi '' (↑T : Set (Q.B →₀ ℝ))) from rfl,
      Submodule.map_span,Set.image_image]
    rfl
  refine ⟨c*w*c⁻¹,fun y => ?_⟩
  rw [← hmap]
  constructor
  · intro hy
    have e := congrArg (grp Q c⁻¹) hy
    change grp Q c⁻¹ (grp Q (c*w*c⁻¹) y) = grp Q c⁻¹ y at e
    rw [group_mul,group_mul,show ∀ x, grp Q c⁻¹ (grp Q c x) = x from
      F16.Glue.geometricRepresentation_inv_apply_apply Q.cs c] at e
    exact ⟨grp Q c⁻¹ y,(hP _).2 e,grp_inv_apply Q c y⟩
  · rintro ⟨x,hx,rfl⟩
    rw [group_mul,group_mul]
    change grp Q c (grp Q w (grp Q c⁻¹ (grp Q c x))) = _
    rw [show grp Q c⁻¹ (grp Q c x) = x from F16.Glue.geometricRepresentation_inv_apply_apply _ _ _,(hP _).1 hx]

theorem cluster_flat : ClusterFlat := by
  classical
  intro Q T j hT hTj y hy hyj
  let f := insert (-simpleRoot j) T
  let P := Submodule.span ℝ (lam Q '' (↑f : Set (Q.B →₀ ℝ)))
  let K := Submodule.span ℝ {r | r ∈ roots Q.cs ∧ (∀ v ∈ T, bf Q r (lam Q v) = 0) ∧ r j = 0}
  obtain ⟨w,hw⟩ := cluster_fixed_span Q f (extend_negative Q T j hT hTj)
  have hP (r : Q.B →₀ ℝ) :
      (∀ v ∈ P, bf Q r v = 0) ↔ (∀ v ∈ T, bf Q r (lam Q v) = 0) ∧ r j = 0 := by
    constructor
    · intro h
      constructor
      · intro v hv
        exact h _ (Submodule.subset_span ⟨v,Finset.mem_insert_of_mem hv,rfl⟩)
      · exact (perp_negative Q r j).1 (h _ (Submodule.subset_span ⟨_,Finset.mem_insert_self _ _,rfl⟩))
    · rintro ⟨h,hj⟩
      suffices P ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r) from fun v hv => this hv
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (perp_negative Q r j).2 hj
      · exact h v hv
  have horth (v : Q.B →₀ ℝ) (hv : ∀ r ∈ K, bf Q r v = 0) : bf Q y v = 0 := by
    apply (hP y).2 ⟨hy,hyj⟩
    apply (hw _).1
    apply fixer_of_root_condition Q P v w (fun x hx => (hw x).2 hx)
    intro r hr hh
    exact hv r (Submodule.subset_span ⟨hr,(hP r).1 hh⟩)
  change y ∈ K
  rw [← F73.RootApi.orthogonal_orthogonal Q.cs K]
  exact fun v hv => (pair_comm Q v y).trans (horth v hv)

theorem generic_for_labels (T : Finset (Q.B →₀ ℝ)) :
    ∃ a : Q.B →₀ ℝ, ∀ r ∈ roots Q.cs, bf Q r a = 0 ↔ ∀ v ∈ T, bf Q r (lam Q v) = 0 := by
  let U := Submodule.span ℝ (lam Q '' (↑T : Set (Q.B →₀ ℝ)))
  obtain ⟨a,ha,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  refine ⟨a,fun r hr => ⟨?_,?_⟩⟩
  · intro he v hv
    obtain ⟨w,i,hw⟩ := hr
    let t := w*Q.cs.simple i*w⁻¹
    have hact (x : Q.B →₀ ℝ) : grp Q t x = x - (2 * bf Q r x) • r := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple i*w⁻¹) _ = _
      rw [F16.Glue.geometricRepresentation_conj_apply,hw]
      rfl
    have hh := hgen t ⟨w,i,rfl⟩ (by change grp Q t a = a; rw [hact,he]; simp)
    have h := hh (lam Q v) (Submodule.subset_span ⟨v,hv,rfl⟩)
    change grp Q t _ = _ at h
    rw [hact,sub_eq_self] at h
    have hz := (smul_eq_zero.mp h).resolve_right (F16.Glue.root_ne_zero Q.cs ⟨w,i,hw⟩)
    linarith
  · intro h
    suffices U ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r) from this ha
    exact Submodule.span_le.mpr (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)

theorem chamber_min (a : Q.B →₀ ℝ) :
    ∃ w : Q.G, grp Q w a ∈ F8.closedChamber Q.M ∧
      ∀ i, bf Q (grp Q w a) (simpleRoot i) = 0 → F8.IsNonneg (grp Q w⁻¹ (simpleRoot i)) := by
  classical
  letI := Fintype.ofFinite Q.G
  let S := Finset.univ.filter (fun w : Q.G => grp Q w a ∈ F8.closedChamber Q.M)
  obtain ⟨v,hv⟩ := F8.exists_mem_closedChamber Q.cs a
  have hne : S.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨w,hw,hwmin⟩ := Finset.exists_min_image S Q.cs.length hne
  have hc := (Finset.mem_filter.mp hw).2
  refine ⟨w,hc,fun i hi => no_descent_pos Q w⁻¹ i ?_⟩
  intro hd
  have hfix := (simple_fix Q i _).2 hi
  have hwin : Q.cs.simple i*w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [group_mul,hfix]; exact hc⟩
  have hle := hwmin _ hwin
  change Q.cs.length (w⁻¹ * Q.cs.simple i) < Q.cs.length w⁻¹ at hd
  rw [← Q.cs.length_inv (Q.cs.simple i * w),mul_inv_rev,Q.cs.inv_simple,← Q.cs.length_inv w] at hle
  omega

theorem coord_in_frame (w : Q.G) (r : Q.B →₀ ℝ) (l : Q.B) :
    r l = ∑ i, grp Q w r i * grp Q w⁻¹ (simpleRoot i) l := by
  have he : ∑ i, grp Q w r i • simpleRoot i = grp Q w r :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr _
  have h := congrArg (fun y => grp Q w⁻¹ y l) he
  simpa [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    show grp Q w⁻¹ (grp Q w r) = r from F16.Glue.geometricRepresentation_inv_apply_apply _ _ _] using h.symm

theorem signed_zero_summand {f g : Q.B → ℝ} (hf : (∀ i, 0 ≤ f i) ∨ (∀ i, f i ≤ 0))
    (hg : ∀ i, 0 ≤ g i) (hh : ∑ i, f i*g i = 0) (i : Q.B) : f i*g i = 0 := by
  rcases hf with hp | hn
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hg i))).mp hh i (Finset.mem_univ i)
  · have hn' : ∑ i, -(f i*g i) = 0 := by rw [Finset.sum_neg_distrib,hh,neg_zero]
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hn i) (hg i)))).mp hn' i (Finset.mem_univ _))

theorem faceWall_of_clusterFlat (flat : ClusterFlat) : FaceWall := by
  classical
  intro Q T j q hT hTj hdom hqp
  obtain ⟨a,hgeneric⟩ := generic_for_labels Q T
  obtain ⟨w,hch,hwallpos⟩ := chamber_min Q a
  let β (i : Q.B) := grp Q w⁻¹ (simpleRoot i)
  let c (r : Q.B →₀ ℝ) (i : Q.B) := grp Q w r i
  let wall (i : Q.B) := bf Q (grp Q w a) (simpleRoot i) = 0
  have hrβ (i) : β i ∈ roots Q.cs := ⟨w⁻¹,i,rfl⟩
  have hβ (i) (hi : wall i) : bf Q (β i) a = 0 := by
    change bf Q (grp Q w⁻¹ _) _ = _
    rw [show bf Q (grp Q w⁻¹ (simpleRoot i)) a = bf Q (simpleRoot i) (grp Q w a) from form_move Q w _ _,pair_comm]; exact hi
  have hsign (r) (hr : r ∈ roots Q.cs) : (∀ i, 0 ≤ c r i) ∨ (∀ i, c r i ≤ 0) :=
    (F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs w hr)).1
  have hcoords (r) (k) : r k = ∑ i, c r i * β i k := coord_in_frame Q w r k
  have hsupport (r) (hr : r ∈ roots Q.cs) (h0 : bf Q r a = 0) (i) (hi : c r i ≠ 0) : wall i := by
    have hw := F16.Glue.geometricForm_geometricRepresentation Q.cs w a r
    change bf Q (grp Q w a) (grp Q w r) = bf Q a r at hw
    rw [expand_pair Q _ (grp Q w r),pair_comm Q a r,h0] at hw
    have hnon (k) : 0 ≤ bf Q (grp Q w a) (simpleRoot k) := by rw [pair_comm]; exact hch k
    exact (mul_eq_zero.mp (signed_zero_summand Q (hsign r hr) hnon hw i)).resolve_left hi
  have hpositive (r) (hr : r ∈ positiveRoots Q.cs) (h0 : bf Q r a = 0) : ∀ i, 0 ≤ c r i := by
    rcases hsign r hr.1 with h | h
    · exact h
    · exfalso
      apply F16.Glue.root_ne_zero Q.cs hr.1
      ext k
      apply le_antisymm _ (hr.2 k)
      rw [hcoords]
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : c r i = 0
      · rw [hi,zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg (h i) (hwallpos i (hsupport r hr.1 h0 i hi) k)
  have term_nonneg (r) (hr : r ∈ positiveRoots Q.cs) (h0 : bf Q r a = 0) (k i) :
      0 ≤ c r i * β i k := by
    by_cases hi : c r i = 0
    · rw [hi,zero_mul]
    · exact mul_nonneg (hpositive r hr h0 i) (hwallpos i (hsupport r hr.1 h0 i hi) k)
  have zero_coord (r) (hr : r ∈ positiveRoots Q.cs) (h0 : bf Q r a = 0) (k) (hk : r k = 0) (i) :
      c r i * β i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term_nonneg r hr h0 k i)).mp
      ((hcoords r k).symm.trans hk) i (Finset.mem_univ _)
  let α := (simpleRoot j : Q.B →₀ ℝ)
  have hαroot : α ∈ positiveRoots Q.cs := ⟨F16.Glue.simpleRoot_mem_roots Q.cs j,
    by intro i; by_cases he : j = i <;> simp [α,simpleRoot,Finsupp.single_apply,he]⟩
  have hαrow (v) (hv : v ∈ T) : bf Q α (lam Q v) = 0 := by
    rw [pair_comm,lam_pair,hTj v hv]; ring
  have hα := (hgeneric α hαroot.1).2 hαrow
  have hwall (i) (hi : wall i) (hij : β i j ≠ 0) : 0 < bf Q (β i) q := by
    let x := β i - β i j • α
    have hrow (v) (hv : v ∈ T) : bf Q x (lam Q v) = 0 := by
      have h1 := (hgeneric _ (hrβ i)).1 (hβ i hi) v hv
      have h2 := hαrow v hv
      simpa [x,bf,show F16.CoxeterMatrix.geometricForm Q.M (β i) _ = 0 from h1,
        show F16.CoxeterMatrix.geometricForm Q.M α _ = 0 from h2]
    have hx := flat Q T j hT hTj x hrow (by simp [x,α,simpleRoot,Finsupp.smul_apply])
    have hzero_pos (r) (hr : r ∈ positiveRoots Q.cs) (hrow : ∀ v ∈ T, bf Q r (lam Q v) = 0)
        (h0 : r j = 0) : c r i = 0 :=
      (mul_eq_zero.mp (zero_coord r hr ((hgeneric r hr.1).2 hrow) j h0 i)).resolve_right hij
    have hx0 : grp Q w x i = 0 := by
      let row : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply (R := ℝ) i).comp (grp Q w)
      suffices Submodule.span ℝ {r | r ∈ roots Q.cs ∧ (∀ v ∈ T, bf Q r (lam Q v) = 0) ∧ r j = 0}
          ≤ LinearMap.ker row from this hx
      apply Submodule.span_le.mpr
      rintro r ⟨hr,hrow,hj⟩
      change c r i = 0
      rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
      · exact hzero_pos r ⟨hr,h⟩ hrow hj
      · have hn := hzero_pos (-r) ⟨(F8.neg_mem_roots_iff Q.cs r).2 hr,fun k => neg_nonneg.mpr (h k)⟩
            (fun v hv => by simpa [bf] using congrArg Neg.neg (hrow v hv)) (by simp [hj])
        simpa [c] using hn
    have hc : c α i ≠ 0 := by
      intro he
      change grp Q w α i = 0 at he
      have hβ' : grp Q w (β i) = simpleRoot i := grp_inv_apply Q w _
      simpa [x,hβ',he,Finsupp.smul_apply,F16.Glue.simpleRoot_apply_self] using hx0
    have he : β i = β i j • α := by
      ext k
      by_cases hk : k = j
      · subst k; simp [α,simpleRoot,Finsupp.smul_apply]
      · have h0 : α k = 0 := by simp [α,simpleRoot,Finsupp.single_apply,hk,Ne.symm hk]
        have hk0 := (mul_eq_zero.mp (zero_coord α hαroot hα k h0 i)).resolve_left hc
        simp [Finsupp.smul_apply,h0,hk0]
    have hp : 0 < β i j := lt_of_le_of_ne (hwallpos i hi j) hij.symm
    calc 0 < β i j * bf Q q α := mul_pos hp hqp
         _ = bf Q (β i) q := by
           conv_rhs => rw [he,pair_comm]
           simp only [bf,map_smul,smul_eq_mul]
  have hfinish (r) (hr : r ∈ positiveRoots Q.cs) (hrow : ∀ v ∈ T, bf Q r (lam Q v) = 0)
      (hq0 : bf Q r q = 0) : r j = 0 := by
    have h0 := (hgeneric r hr.1).2 hrow
    have H (i) (hi : c r i ≠ 0) : 0 ≤ bf Q (β i) q := by
      have wi := hsupport r hr.1 h0 i hi
      exact hdom _ ⟨hrβ i,hwallpos i wi⟩ ((hgeneric _ (hrβ i)).1 (hβ i wi))
    have hsum : ∑ i, c r i * bf Q (β i) q = 0 := by
      have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs w q r
      change bf Q (grp Q w q) (grp Q w r) = bf Q q r at hh
      rw [expand_pair Q _ (grp Q w r),pair_comm Q q r,hq0] at hh
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hh
      exact congrArg (fun y : ℝ => c r i * y) ((form_move Q w (simpleRoot i) q).trans (pair_comm Q _ _))
    have hnon (i) (_ : i ∈ (Finset.univ : Finset Q.B)) : 0 ≤ c r i * bf Q (β i) q := by
      by_cases e : c r i = 0
      · rw [e,zero_mul]
      · exact mul_nonneg (hpositive r hr h0 i) (H i e)
    rw [hcoords]
    apply Finset.sum_eq_zero
    intro i _
    by_cases e : c r i = 0
    · rw [e,zero_mul]
    by_cases f : β i j = 0
    · rw [f,mul_zero]
    exact False.elim ((hwall i (hsupport r hr.1 h0 i e) f).ne'
      ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnon).mp hsum i (Finset.mem_univ _))).resolve_left e))
  intro r hr hrow hq0
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
  · exact hfinish r ⟨hr,h⟩ hrow hq0
  · have hh := hfinish (-r) ⟨(F8.neg_mem_roots_iff Q.cs r).2 hr,fun k => neg_nonneg.mpr (h k)⟩
        (fun v hv => by simpa [bf] using congrArg Neg.neg (hrow v hv))
        (by simpa [bf] using congrArg Neg.neg hq0)
    simpa using hh

theorem ld4A_of_faceWall (hwall : FaceWall) : HXLD4.LD4A := by
  classical
  intro Q F u L tb b z _ _ hs j hj
  have hmin := hs.2.2.2.2.1
  have hcore := hs.2.2.2.2.2.1
  have hp := no_descent_pos Q z j (fun h => hcore.2 ⟨j,hj,h,h⟩)
  obtain ⟨σ,hσ,hne,hnew⟩ := new_B_face Q F u L tb b z hs
  obtain ⟨hqn,hco⟩ := signs Q F u L tb b z hs hσ
  by_cases hq : bf Q (qv Q L z) (simpleRoot j) = 0
  · exact q_zero_root Q L b z hmin j hp hq
  have hqp := lt_of_le_of_ne (hqn j hj) (Ne.symm hq)
  obtain ⟨g,hg,d,hω,htq,ht⟩ := transverse_stabilizer Q F u L tb b z hs hσ hj hqp
  let T := (σ.biUnion AtomOf.val).image CPFVtx.root
  have hU := (Finset.mem_filter.mp hσ).1
  have hT : T ∈ gammaC Q.chi := by
    have hcpf := cpf_union Q F u (Finset.mem_filter.mp hU).1
    obtain ⟨C,hC,w,hh⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).1 hcpf
    suffices e : T = C by rwa [e]
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r,hr,he⟩ := (hh x).mp hx
      exact (congrArg CPFVtx.root he) ▸ hr
    · intro ha
      let x : CPFVtx Q.B := ⟨a,grp Q w (xv Q.chi a)⟩
      exact Finset.mem_image.mpr ⟨x,(hh x).mpr ⟨a,ha,rfl⟩,rfl⟩
  have hzero (a) (ha : a ∈ T) : a j = 0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
    exact hco A hA x hx j hj hqp
  let q := qv Q L z
  have hc : eL Q L ∈ F8.closedChamber Q.M := by
    intro i
    change 0 ≤ bf Q (simpleRoot i) (eL Q L)
    rw [pair_comm,eL_pair Q L (omega_exists Q)]; split <;> norm_num
  have hdom (r) (hr : r ∈ positiveRoots Q.cs) (h : ∀ a ∈ T, bf Q r (lam Q a) = 0) :
      0 ≤ bf Q r q := by
    apply new_chamber Q F u L tb b z hs.2.2.2.1 hmin hU hnew (eL Q L) hc r hr
    suffices labelSpan Q σ ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r) from fun y hy => this hy
    apply Submodule.span_le.mpr
    rintro _ ⟨A,hA,x,hx,rfl⟩
    exact h _ (Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨A,hA,hx⟩,rfl⟩)
  let p := g*b*cw Q
  let w := p⁻¹*u*p
  let t := d⁻¹*w
  let U := LinearMap.ker (grp Q t - LinearMap.id)
  have htU (v) : v ∈ U ↔ grp Q t v = v := by simp [U,sub_eq_zero]
  have hf : grp Q t (omegaV Q j) = omegaV Q j := by
    apply fixer_of_root_condition Q U _ t (fun y hy => (htU _).mp hy)
    intro r hr hrow
    rw [omega_pair]
    apply hwall Q T j q hT hzero hdom hqp r hr
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
      exact hrow _ ((htU _).mpr (ht A hA x hx))
    · exact hrow _ ((htU _).mpr htq)
  apply False.elim
  apply core_excludes_fixed_weight Q F u L b z hcore hj g hg
  change grp Q w (omegaV Q j) = omegaV Q j
  rw [show w = d*t by dsimp [t]; group,group_mul,hf,hω]

theorem block_model : HXLD4.LD4A :=
  ld4A_of_faceWall (faceWall_of_clusterFlat cluster_flat)

end HXRF.LD4Aux

theorem unitProof_LD4 : TWJ.LD1 → TWK.LD2 → HXLD3.LD3 → HXRF.Rank2Vac → HXLD4.LD4 := by
  intro h1 h2 h3 hr
  exact HXRF.LD4Aux.glue h1 h2 h3 hr HXRF.LD4Aux.block_model

namespace LD5Aux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open F18
open Real

variable (Q : CoxFactor)

abbrev Adj (i j : Q.B) := (F16.coxeterGraph Q.M).Adj i j

noncomputable def gram (i j : Q.B) : ℝ := -cos (π / (Q.M i j : ℝ))

lemma NUM {m : ℕ} (h : 5 ≤ m) : (4 : ℝ) / 5 ≤ cos (π / (m : ℝ)) := by
  have hm : (5 : ℝ) ≤ m := by exact_mod_cast h
  have hcos : cos (π / 5) ≤ cos (π / (m : ℝ)) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm
  rw [Real.cos_pi_div_five] at hcos
  have hs : (11 / 5 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

lemma heavyGram {i j : Q.B} (h : 5 ≤ Q.M i j) : gram Q i j ≤ -(4 / 5 : ℝ) :=
  neg_le_neg (NUM h)

lemma gram_sym (i j : Q.B) : gram Q j i = gram Q i j := by
  unfold gram
  rw [Q.M.symmetric j i]

lemma form_nonneg (x : Q.B →₀ ℝ) : 0 ≤ F16.CoxeterMatrix.geometricForm Q.M x x := by
  by_cases h : x = 0
  · simp [h]
  · exact (F16.Glue.geometricForm_pos Q.cs x h).le

lemma gram_self (i : Q.B) : gram Q i i = 1 :=
  F8.PD.gram_diag i

lemma form_single (i j : Q.B) (a b : ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * gram Q i j := by
  apply F16.Glue.geometricForm_single_single

lemma QUAD (s t u v y : Q.B) (a b c d e : ℝ) :
    0 ≤ a^2 + b^2 + c^2 + d^2 + e^2 +
      2 * (a*b*gram Q s t +
           a*c*gram Q s u +
           a*d*gram Q s v +
           a*e*gram Q s y +
           b*c*gram Q t u +
           b*d*gram Q t v +
           b*e*gram Q t y +
           c*d*gram Q u v +
           c*e*gram Q u y +
           d*e*gram Q v y) := by
  have h := form_nonneg Q (Finsupp.single s a +
    Finsupp.single t b +
    Finsupp.single u c +
    Finsupp.single v d +
    Finsupp.single y e)
  simp only [map_add, LinearMap.add_apply, form_single, gram_self,
    gram_sym Q s t,
    gram_sym Q s u,
    gram_sym Q s v,
    gram_sym Q s y,
    gram_sym Q t u,
    gram_sym Q t v,
    gram_sym Q t y,
    gram_sym Q u v,
    gram_sym Q u y,
    gram_sym Q v y] at h
  convert h using 1
  ring

lemma CLOSE (P : Q.B → Prop) (s : Q.B) (hs : P s)
    (h : ∀ a b, P a → Adj Q a b → P b) : ∀ b, P b := by
  have along {a b : Q.B} (w : (F16.coxeterGraph Q.M).Walk a b) : P a → P b := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun ha => ih (h _ _ ha e)
  intro b
  obtain ⟨w⟩ := Q.irr.2.preconnected s b
  exact along w hs

lemma boundary (P : Q.B → Prop) (s : Q.B) (hs : P s) :
    (∀ b, P b) ∨ ∃ a b, P a ∧ ¬ P b ∧ Adj Q a b := by
  classical
  by_cases hall : ∀ b, P b
  · exact Or.inl hall
  · right
    by_contra hn
    apply hall
    apply CLOSE Q P s hs
    intro a b ha e
    by_contra hb
    exact hn ⟨a, b, ha, hb, e⟩

abbrev Bounds : Prop :=
  (∀ c : Bool, (Finset.univ.filter fun i : Q.B => Q.chi.colour i = c).card ≤ 2) ∧
    Fintype.card Q.B ≤ 4

lemma COLOUR (s t u v : Q.B) (hst : Adj Q s t) (huv : Adj Q u v)
    (hall : ∀ x, x = s ∨ x = t ∨ x = u ∨ x = v) : Bounds Q := by
  classical
  constructor
  · intro c
    let pick (a b : Q.B) := if Q.chi.colour a = c then a else b
    have hp (a b : Q.B) (hab : Adj Q a b) (x : Q.B) (hx : x = a ∨ x = b)
        (hc : Q.chi.colour x = c) : x = pick a b := by
      have hn := F16.Glue.colour_ne_of_adj Q.chi hab
      rcases hx with rfl | rfl
      · simp [pick, hc]
      · have ha : Q.chi.colour a ≠ c := fun h => hn (h.trans hc.symm)
        simp [pick, ha]
    calc
      _ ≤ ({pick s t, pick u v} : Finset Q.B).card := by
        apply Finset.card_le_card
        intro x hx
        have hc := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hall x with h | h | h | h
        · exact Or.inl (hp s t hst x (Or.inl h) hc)
        · exact Or.inl (hp s t hst x (Or.inr h) hc)
        · exact Or.inr (hp u v huv x (Or.inl h) hc)
        · exact Or.inr (hp u v huv x (Or.inr h) hc)
      _ ≤ 2 := Finset.card_le_two
  · calc
      Fintype.card Q.B = (Finset.univ : Finset Q.B).card := rfl
      _ ≤ ({s, t, u, v} : Finset Q.B).card := by
        apply Finset.card_le_card
        intro x _
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hall x
      _ ≤ 4 := Finset.card_le_four

lemma gram_off {i j : Q.B} (h : i ≠ j) : gram Q i j ≤ 0 :=
  F8.PD.gram_nonpos h

lemma edgeGram {i j : Q.B} (e : Adj Q i j) : gram Q i j ≤ -1 / 2 := by
  have h := F8.PD.coxeterGraph_adj_iff.mp e
  exact F8.PD.gram_le_neg_half h.1 h.2

lemma V1 {s t a b : Q.B} (heavy : 5 ≤ Q.M s t)
    (eta : Adj Q t a) (etb : Adj Q t b)
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b) : False := by
  have h := QUAD Q s t a b s (8/5) 2 1 1 0
  linarith only [h, heavyGram Q heavy,
    edgeGram Q eta, edgeGram Q etb,
    gram_off Q hsa, gram_off Q hsb, gram_off Q hab]

lemma V1branch {s t u a b : Q.B} (heavy : 5 ≤ Q.M s t)
    (etu : Adj Q t u) (eua : Adj Q u a) (eub : Adj Q u b)
    (hsu : s ≠ u) (hsa : s ≠ a) (hsb : s ≠ b) (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) : False := by
  have h := QUAD Q s t u a b (8/5) 2 2 1 1
  linarith only [h, heavyGram Q heavy,
    edgeGram Q etu, edgeGram Q eua, edgeGram Q eub,
    gram_off Q hsu, gram_off Q hsa, gram_off Q hsb, gram_off Q hta, gram_off Q htb, gram_off Q hab]

lemma V2 {s t p q : Q.B} (heavy : 5 ≤ Q.M s t)
    (esp : Adj Q s p) (etq : Adj Q t q)
    (hsq : s ≠ q) (htp : t ≠ p) (hpq : p ≠ q) : False := by
  have h := QUAD Q s t p q s 2 2 1 1 0
  linarith only [h, heavyGram Q heavy,
    edgeGram Q esp, edgeGram Q etq,
    gram_off Q hsq, gram_off Q htp, gram_off Q hpq]

lemma V3 {s t u v y : Q.B} (heavy : 5 ≤ Q.M s t)
    (etu : Adj Q t u) (euv : Adj Q u v) (evy : Adj Q v y)
    (hsu : s ≠ u) (hsv : s ≠ v) (hsy : s ≠ y) (htv : t ≠ v) (hty : t ≠ y) (huy : u ≠ y) : False := by
  have h := QUAD Q s t u v y (16/5) 4 3 2 1
  linarith only [h, heavyGram Q heavy,
    edgeGram Q etu, edgeGram Q euv, edgeGram Q evy,
    gram_off Q hsu, gram_off Q hsv, gram_off Q hsy, gram_off Q htv, gram_off Q hty, gram_off Q huy]

lemma oriented {s t u : Q.B} (heavy : 5 ≤ Q.M s t)
    (est : Adj Q s t) (etu : Adj Q t u) (hsu : s ≠ u) : Bounds Q := by
  have from_u {i x : Q.B} (hi : i = s ∨ i = t ∨ i = u)
      (hxs : x ≠ s) (hxt : x ≠ t) (hxu : x ≠ u) (e : Adj Q i x) : Adj Q u x := by
    rcases hi with h | h | h <;> rw [h] at e
    · exact (V2 Q heavy e etu hsu hxt.symm hxu).elim
    · exact (V1 Q heavy etu e hsu hxs.symm hxu.symm).elim
    · exact e
  rcases boundary Q (fun x => x = s ∨ x = t ∨ x = u) s (Or.inl rfl) with hall | ⟨i, v, hi, hv, e⟩
  · apply COLOUR Q s t u t est etu.symm
    intro x
    specialize hall x
    tauto
  · change ¬ (v = s ∨ v = t ∨ v = u) at hv
    push Not at hv
    have euv := from_u hi hv.1 hv.2.1 hv.2.2 e
    apply COLOUR Q s t u v est euv
    apply CLOSE Q (fun x => x = s ∨ x = t ∨ x = u ∨ x = v) s (Or.inl rfl)
    intro j y hj ejy
    by_contra hy
    change ¬ (y = s ∨ y = t ∨ y = u ∨ y = v) at hy
    push Not at hy
    by_cases hjv : j = v
    · rw [hjv] at ejy
      exact V3 Q heavy etu euv ejy hsu hv.1.symm hy.1.symm hv.2.1.symm hy.2.1.symm hy.2.2.1.symm
    · have hj₃ : j = s ∨ j = t ∨ j = u := by
        change j = s ∨ j = t ∨ j = u ∨ j = v at hj
        tauto
      have euy := from_u hj₃ hy.1 hy.2.1 hy.2.2.1 ejy
      exact V1branch Q heavy etu euv euy hsu hv.1.symm hy.1.symm hv.2.1.symm
        hy.2.1.symm hy.2.2.2.symm

lemma heavy_bounds {s t : Q.B} (heavy : 5 ≤ Q.M s t) : Bounds Q := by
  have hst : s ≠ t := by
    rintro rfl
    rw [Q.M.diagonal] at heavy
    omega
  have est : Adj Q s t := by
    apply F8.PD.coxeterGraph_adj_iff.mpr
    exact ⟨hst, by omega⟩
  rcases boundary Q (fun x => x = s ∨ x = t) s (Or.inl rfl) with hall | ⟨i, u, hi, hu, e⟩
  · apply COLOUR Q s t s t est est
    intro x
    specialize hall x
    tauto
  · change ¬ (u = s ∨ u = t) at hu
    push Not at hu
    rcases hi with h | h <;> rw [h] at e
    · have rev : 5 ≤ Q.M t s := by rwa [Q.M.symmetric t s]
      exact oriented Q rev est.symm e hu.2.symm
    · exact oriented Q heavy est e hu.1.symm

lemma finish : TWN.LD5 := by
  intro Q hn _
  unfold TWN.IsCryst at hn
  push Not at hn
  obtain ⟨s, t, h⟩ := hn
  have hnz := F16.Glue.coxeterMatrix_ne_zero Q.cs s t
  apply heavy_bounds Q (s := s) (t := t)
  omega

end LD5Aux

theorem unitProof_LD5 : TWN.LD5 := by
  exact LD5Aux.finish

namespace HXL3S.Aux

open F1 F16 F18 HXT486 HXRF HXU06

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- a vertex of `U_β` lies on a sheet `g * b`; -/
theorem ld3 : HXLD3.LD3 := by
  intro Q hC F u L tb b z hS hu hL A hAU
  have hblk : InBlock Q L b {A} := (Finset.mem_filter.1 hAU).2
  obtain ⟨g, hg, hsh⟩ := hblk
  rcases unitProof_LD3A Q F u L tb b z hS hu hL g hg with
    ⟨f, ⟨_, hfU, hfS⟩, _, hfO⟩ | ⟨f, C, hne, hfF, hCF, hall, _⟩
  · exact ⟨f, hfO, HXRF.unitProof_SheetPath Q hC F u L tb b z hS g hg A f hAU hsh hfU hfS⟩
  · rcases unitProof_LD3B Q F u L tb b z hS hu hL g hg f C hne hfF hCF hall with hO | hO
    · exact ⟨f, hO, HXRF.unitProof_SheetPath Q hC F u L tb b z hS g hg A f hAU hsh hfF.2.1 hfF.2.2⟩
    · exact ⟨C, hO, HXRF.unitProof_SheetPath Q hC F u L tb b z hS g hg A C hAU hsh hCF.2.1 hCF.2.2⟩

theorem ld4 : HXLD4.LD4 :=
  unitProof_LD4 unitProof_LD1 (unitProof_LD2 unitProof_LD1) ld3 HXRF.unitProof_Rank2Vac

/-- colour classes of at most two nodes, rank `≤ 4`; -/
theorem ov_nc (Q : CoxFactor) (hnc : ¬ HXRF.IsCryst Q) (hr : 3 ≤ Fintype.card Q.B) : HXL3.OldVertexAt Q := by
  obtain ⟨hcol, hrank⟩ := unitProof_LD5 Q (fun hc => hnc hc) hr
  exact HXLD4.ld4Q_of_ld4 ld4 Q hcol hrank

/-- the rank itself
otherwise. -/
theorem jcard_le_two (Q : CoxFactor) (hnc : ¬ HXRF.IsCryst Q) (F : F16.Refl) : (TWC.jSet Q.chi F).card ≤ 2 := by
  by_cases hr : 3 ≤ Fintype.card Q.B
  · obtain ⟨hcol, _⟩ := unitProof_LD5 Q (fun hc => hnc hc) hr
    cases F
    · refine le_trans (Finset.card_le_card fun j hj => ?_) (hcol false)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (HXLD4.mem_jSet Q F16.Refl.S j).1 hj⟩
    · refine le_trans (Finset.card_le_card fun j hj => ?_) (hcol true)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (HXLD4.mem_jSet Q F16.Refl.SR j).1 hj⟩
  · exact le_trans (Finset.card_le_univ _) (by omega)

theorem ov_of (hC : HXL3S.OldVertexGe3Cr) : HXL3.OldVertexGe3 := by
  intro Q hr
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc hr
  · exact ov_nc Q hc hr

theorem ge2_of (hC : HXL3S.CoreNonOrthGe2Cr) : HXRF.CoreNonOrthGe2 := by
  intro Q
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc
  · intro F u L _ _ h2
    have h1 : dim (piece Q (some F) u 1) ≤ 1 := (unitProof_LD2 unitProof_LD1 Q F u (jcard_le_two Q hc F)).1
    exact absurd (le_trans h2 h1) (by norm_num)

theorem ub0_of (hC : HXL3S.UB0Cr) (hN : HXL3S.UB0NC) : HXRF.UB0 := by
  intro Q
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc
  · exact hN Q hc

theorem f0_of (hC : HXL3S.F0TwCr) (hN : HXL3S.NOTWNC) : HXRF.F0Tw := by
  intro Q
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc
  · intro F u δ L hT
    exact absurd (hN Q hc δ hT.1 hT.2.1) hT.2.2.1

theorem d1c_of (hC : HXL3S.D1cTwCr) (hN : HXL3S.NOTWNC) : HXRF.D1cTw := by
  intro Q
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc
  · intro F u δ L hT
    exact absurd (hN Q hc δ hT.1 hT.2.1) hT.2.2.1

theorem f1_of (hC : HXL3S.F1TwCr) (hN : HXL3S.NOTWNC) : HXRF.F1Tw := by
  intro Q
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc
  · intro F u δ L hT
    exact absurd (hN Q hc δ hT.1 hT.2.1) hT.2.2.1

theorem tge2_of (hC : HXL3S.CoreTwGe2Cr) (hN : HXL3S.NOTWNC) : HXRF.CoreTwGe2 := by
  intro Q
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc
  · intro F u δ L hT
    exact absurd (hN Q hc δ hT.1 hT.2.1) hT.2.2.1

theorem pure_of (hC : HXL3S.Pure_TwCr) (hN : HXL3S.NOTWNC) : HXRF.Pure_Tw := by
  intro Q
  by_cases hc : HXRF.IsCryst Q
  · exact hC Q hc
  · intro F u δ L hcol hinv hes
    exact absurd (hN Q hc δ hcol hinv) hes.1

end HXL3S.Aux

namespace HXL3S

open F1 F16 F18 HXT486 HXRF HXU06

/-- the re-glued stitch with its leaf binders asked only at crystallographic factors; FirstDim and Thm6_Tw are no
longer binders; -/
theorem pieceLV_refl_split
    (hFG : HXRF.FirstGood) (hGe2 : HXL3S.CoreNonOrthGe2Cr) (hUB0 : HXL3S.UB0Cr)
    (hRS : HXU06.RS313) (hCF : HXU06.CF91)
    (hOV : HXL3S.OldVertexGe3Cr)
    (hF0 : HXL3S.F0TwCr) (hD1c : HXL3S.D1cTwCr) (hF1 : HXL3S.F1TwCr) (hTGe2 : HXL3S.CoreTwGe2Cr)
    (hPureT : HXL3S.Pure_TwCr)
    (hNOTW : HXL3S.NOTWNC) (hUBNC : HXL3S.UB0NC) : HXT486.PieceLV_refl := by
  have hU : HXRF.UB0 := HXL3S.Aux.ub0_of hUB0 hUBNC
  exact HXL3.pieceLV_refl_reglued hFG (unitProof_FDREL hU) (HXL3S.Aux.ge2_of hGe2) hU hRS hCF (HXL3S.Aux.ov_of hOV)
    unitProof_T6TW (HXL3S.Aux.f0_of hF0 hNOTW) (HXL3S.Aux.d1c_of hD1c hNOTW) (HXL3S.Aux.f1_of hF1 hNOTW)
    (HXL3S.Aux.tge2_of hTGe2 hNOTW) (HXL3S.Aux.pure_of hPureT hNOTW)

end HXL3S

