/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7cells
public import Library.Steps.Cap51k
public import Library.Steps.Cap52
public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7CELC

open F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
/-- `c_F(k)`: the number of cells of the kind of `F` (exactly two faces mapped onto themselves by `T_F`) whose two faces have `k` vertex orbits. -/
noncomputable def cF (Q : F18.CoxFactor) (w : Q.G) (F : Refl) (k : ℕ) : ℕ :=
  (((CAP51K.cpfY Q w).filter fun σ => σ.Nonempty ∧ (P7CELLS.cellFixed Q w F σ).card = 2 ∧
      ∀ τ ∈ P7CELLS.cellFixed Q w F σ, P7CELLS.orbs (Tmap Q.chi F w) τ = k).image (P7CELLS.cell Q)).card

noncomputable def XF (Q : F18.CoxFactor) (w : Q.G) (F : Refl) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (verts (CAP51K.cpfY Q w)).card, (-1 : ℤ) ^ (k - 1) * (cF Q w F k : ℤ)

/-- **Proposition 5.6 (c) of the earlier paper on parabolic geometry and homology, Parity cells: the counts**, for `h` even. -/
def UNIT_P7CELC : Prop :=
  ∀ Q : F18.CoxFactor, Even Q.chi.order → ∀ w : Q.G,
    (∀ F : Refl, ∀ k : ℕ, 1 ≤ k →
      ((Kfw Q.cs Q.chi F w).filter fun A => A.card = k).card = 2 * cF Q w F k) ∧
    (∀ F : Refl, LCTRE.rchi (Kfw Q.cs Q.chi F w) = 2 * XF Q w F - 1) ∧
    (SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w ↔ |2 * XF Q w Refl.S - 1| = |2 * XF Q w Refl.SR - 1|)

end P7CELC

namespace HXP7CELCAux

open F1 F16 F18 P7CELLS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "Y[" Q "," w "]" => CAP51K.cpfY Q w
local notation "T[" Q "," w "," F "]" => Tmap (CoxFactor.chi Q) F w
local notation "K[" Q "," w "," F "]" => Kfw (CoxFactor.cs Q) (CoxFactor.chi Q) F w

private theorem cpfY_isComplex (Q : CoxFactor) (w : Q.G) : IsComplex (Y[Q,w]) := by
  have hc := F16.cpf_isComplex Q.cs Q.chi
  constructor
  · rw [CAP51K.cpfY, Finset.mem_filter]
    exact ⟨hc.1, by simp⟩
  · intro s hs t hts
    rw [CAP51K.cpfY, Finset.mem_filter] at hs ⊢
    exact ⟨hc.2 s hs.1 t hts, fun v hv => hs.2 v (hts hv)⟩

private theorem orbs_union_eq_card {V : Type} [LinearOrder V] {Y : Finset (Finset V)}
    {T : V → V} (hY : IsComplex Y) (hT : ∀ v ∈ verts Y, T (T v) = v)
    {A : Finset (AtomOf V)} (hA : A ∈ orbitC Y T) :
    orbs T (A.biUnion AtomOf.val) = A.card := by
  have hAtoms := (F16.OrbitApi.mem_orbitC_iff.mp hA).1
  have hpair {a : AtomOf V} (ha : a ∈ A) {v : V} (hv : v ∈ a.val) :
      ({v, T v} : Finset V) = a.val := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp (hAtoms ha)
    obtain ⟨hsY, _, hsT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.mp hs
    change v ∈ s at hv
    have hvY := JoinApi.face_subset_verts Y hY s hsY hv
    have hvT := F16.OrbitApi.mem_of_image_eq hsT hv
    have hsub : ({v, T v} : Finset V) ⊆ s := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hv
      · rwa [Finset.mem_singleton.mp hu]
    exact hmin _ (hY.2 s hsY _ hsub) hsub ⟨v, by simp⟩ (by
      simp only [Finset.image_insert, Finset.image_singleton, hT v hvY]
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton, or_comm])
  have himage : (A.biUnion AtomOf.val).image (fun v => ({v, T v} : Finset V)) =
      A.image AtomOf.val := by
    ext s
    simp only [Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, ⟨a, ha, hv⟩, rfl⟩
      exact ⟨a, ha, (hpair ha hv).symm⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' := hAtoms ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨v, hv⟩ := (F16.OrbitApi.mem_atoms_iff.mp hs).2.1
      exact ⟨v, ⟨AtomOf.emb V s, ha, hv⟩, hpair ha hv⟩
  rw [orbs, himage]
  apply Finset.card_image_of_injOn
  intro a _ b _ hab
  cases a
  cases b
  cases hab
  rfl

private theorem atom_face_count (Q : CoxFactor) (w : Q.G) (F : Refl) (k : ℕ) (hk : 1 ≤ k) :
    ((K[Q,w,F]).filter fun A => A.card = k).card =
      ((Y[Q,w]).filter fun s =>
        s.Nonempty ∧ s.image (T[Q,w,F]) = s ∧ orbs (T[Q,w,F]) s = k).card := by
  classical
  have hcap := CAP51K.unitProof_CAP51K Q F w
  have hY := cpfY_isComplex Q w
  rw [hcap.2.2]
  let U (A : Finset (AtomOf (CPFVtx Q.B))) := A.biUnion AtomOf.val
  obtain ⟨himage, hinj⟩ := F16.OrbitApi.orbitC_faces (Y[Q,w]) (T[Q,w,F]) hY
  refine Finset.card_bij (fun A _ => U A) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hA, hcard⟩ := Finset.mem_filter.mp hA
    have hu : U A ∈ (Y[Q,w]).filter (fun s => s.image (T[Q,w,F]) = s) := by
      rw [← himage]
      exact Finset.mem_image_of_mem U hA
    obtain ⟨hs, hfix⟩ := Finset.mem_filter.mp hu
    have horbs : orbs (T[Q,w,F]) (U A) = k := (orbs_union_eq_card hY hcap.2.1 hA).trans hcard
    have hle : orbs (T[Q,w,F]) (U A) ≤ (U A).card := Finset.card_image_le
    have hkU : k ≤ (U A).card := horbs ▸ hle
    have hne := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 1) (hk.trans hkU))
    exact Finset.mem_filter.mpr ⟨hs, hne, hfix, horbs⟩
  · intro A hA B hB hab
    exact hinj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hab
  · intro s hs
    obtain ⟨hsY, _, hfix, horbs⟩ := Finset.mem_filter.mp hs
    have hs' : s ∈ (orbitC (Y[Q,w]) (T[Q,w,F])).image U := by
      rw [himage]
      exact Finset.mem_filter.mpr ⟨hsY, hfix⟩
    obtain ⟨A, hA, hU⟩ := Finset.mem_image.mp hs'
    refine ⟨A, Finset.mem_filter.mpr ⟨hA, ?_⟩, hU⟩
    rw [← orbs_union_eq_card hY hcap.2.1 hA]
    exact (congrArg (orbs (T[Q,w,F])) hU).trans horbs

private theorem atom_face_card_le (Q : CoxFactor) (w : Q.G) (F : Refl)
    {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ K[Q,w,F]) :
    A.card ≤ (verts (Y[Q,w])).card := by
  have hcap := CAP51K.unitProof_CAP51K Q F w
  have hY := cpfY_isComplex Q w
  rw [hcap.2.2] at hA
  have hU := (F16.OrbitApi.mem_orbitC_iff.mp hA).2
  rw [← orbs_union_eq_card hY hcap.2.1 hA, orbs]
  exact Finset.card_image_le.trans (Finset.card_le_card (JoinApi.face_subset_verts _ hY _ hU))

private theorem self_mem_cell (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) : s ∈ cell Q s := by
  unfold cell
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

private theorem cell_member (Q : CoxFactor) (he : Even Q.chi.order) (w : Q.G)
    {s t : Finset (CPFVtx Q.B)} (hs : s ∈ Y[Q,w]) (hne : s.Nonempty) (ht : t ∈ cell Q s) :
    t ∈ Y[Q,w] ∧ t.Nonempty ∧ cell Q t = cell Q s := by
  unfold cell at ht
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
  let r := Rx Q.chi
  let n := Q.chi.order + 2
  have ha' : a < n := Finset.mem_range.mp ha
  have hrot := HXP7CELLSAux.rotate_mem_cpfY Q w a hs
  have hne' := hne.image (r^[a])
  have hcells := (P7CELLS.unitProof_P7CELLS Q he w).2
  refine ⟨hrot, hne', Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro u hu
    unfold cell at hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    have hb' : b < n := Finset.mem_range.mp hb
    change (s.image (r^[a])).image (r^[b]) ∈ (Finset.range n).image (fun i => s.image (r^[i]))
    rw [Finset.image_image, ← Function.iterate_add]
    by_cases hab : b + a < n
    · exact Finset.mem_image.mpr ⟨b + a, Finset.mem_range.mpr hab, rfl⟩
    · have hcpf : s ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hs).1
      have hp : s.image (r^[n]) = s := by
        calc
          _ = s.image id := Finset.image_congr fun v hv =>
            (CAP52.unitProof_CAP52 Q).1.1 v (F56.Base.cpf_face_verts Q s hcpf hv)
          _ = s := by simp
      refine Finset.mem_image.mpr ⟨b + a - n, Finset.mem_range.mpr (by omega), ?_⟩
      calc
        s.image (r^[b + a - n]) = (s.image (r^[n])).image (r^[b + a - n]) := by rw [hp]
        _ = s.image (r^[b + a]) := by
          rw [Finset.image_image, ← Function.iterate_add, show b + a - n + n = b + a by omega]
  · rw [(hcells _ hs hne).1, (hcells _ hrot hne').1]

private theorem fixed_face_count (Q : CoxFactor) (he : Even Q.chi.order) (w : Q.G)
    (F : Refl) (k : ℕ) :
    ((Y[Q,w]).filter fun s =>
      s.Nonempty ∧ s.image (T[Q,w,F]) = s ∧ orbs (T[Q,w,F]) s = k).card =
      2 * P7CELC.cF Q w F k := by
  classical
  let faces := (Y[Q,w]).filter fun s =>
    s.Nonempty ∧ s.image (T[Q,w,F]) = s ∧ orbs (T[Q,w,F]) s = k
  let reps := (Y[Q,w]).filter fun s => s.Nonempty ∧ (cellFixed Q w F s).card = 2 ∧
    ∀ t ∈ cellFixed Q w F s, orbs (T[Q,w,F]) t = k
  let cells := reps.image (cell Q)
  have hmaps (s) (hs : s ∈ faces) : cell Q s ∈ cells := by
    obtain ⟨hsY, hsne, hfix, horbs⟩ := Finset.mem_filter.mp hs
    have hself : s ∈ cellFixed Q w F s :=
      Finset.mem_filter.mpr ⟨self_mem_cell Q s, hfix⟩
    obtain ⟨_, hc, hmate⟩ := (P7CELLS.unitProof_P7CELLS Q he w).2 s hsY hsne
    have htwo : (cellFixed Q w F s).card = 2 := by
      have hp := Finset.card_pos.mpr ⟨s, hself⟩
      cases F <;> rcases hc with h | h | h <;> obtain ⟨hS, hSR⟩ := h <;> omega
    let mate := s.image ((Rx Q.chi)^[(Q.chi.order + 2) / 2])
    obtain ⟨hm, hne, heq⟩ := hmate F s hself
    have hpair : ({s, mate} : Finset _) = cellFixed Q w F s := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hself
        · rw [Finset.mem_singleton.mp ht]
          exact hm
      · rw [Finset.card_pair (show s ≠ mate from hne.symm), htwo]
    apply Finset.mem_image_of_mem
    refine Finset.mem_filter.mpr ⟨hsY, hsne, htwo, ?_⟩
    intro t ht
    rw [← hpair] at ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact horbs
    · rw [Finset.mem_singleton.mp ht]
      exact heq.trans horbs
  have hfiber (c) (hc : c ∈ cells) : (faces.filter fun s => cell Q s = c).card = 2 := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hsY, hsne, htwo, horbs⟩ := Finset.mem_filter.mp hs
    suffices (faces.filter fun t => cell Q t = cell Q s) = cellFixed Q w F s by
      rw [this, htwo]
    ext t
    have hleft : t ∈ (faces.filter fun t => cell Q t = cell Q s) ↔
        t ∈ faces ∧ cell Q t = cell Q s := Finset.mem_filter
    have hright : t ∈ cellFixed Q w F s ↔ t ∈ cell Q s ∧ t.image (T[Q,w,F]) = t :=
      Finset.mem_filter
    rw [hleft, hright]
    constructor
    · rintro ⟨ht, hcell⟩
      refine ⟨?_, (Finset.mem_filter.mp ht).2.2.1⟩
      rw [← hcell]
      exact self_mem_cell Q t
    · intro ht
      obtain ⟨htY, htne, hcell⟩ := cell_member Q he w hsY hsne ht.1
      exact ⟨Finset.mem_filter.mpr ⟨htY, htne, ht.2, horbs t (hright.mpr ht)⟩, hcell⟩
  change faces.card = 2 * cells.card
  calc
    faces.card = ∑ c ∈ cells, (faces.filter fun t => cell Q t = c).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _c ∈ cells, (2 : ℕ) := Finset.sum_congr rfl hfiber
    _ = 2 * cells.card := by simp [Nat.mul_comm]

private theorem count_faces (Q : CoxFactor) (he : Even Q.chi.order) (w : Q.G)
    (F : Refl) (k : ℕ) (hk : 1 ≤ k) :
    ((K[Q,w,F]).filter fun A => A.card = k).card = 2 * P7CELC.cF Q w F k :=
  (atom_face_count Q w F k hk).trans (fixed_face_count Q he w F k)

private theorem rchi_eq (Q : CoxFactor) (he : Even Q.chi.order) (w : Q.G) (F : Refl) :
    LCTRE.rchi (K[Q,w,F]) = 2 * P7CELC.XF Q w F - 1 := by
  classical
  let faces := K[Q,w,F]
  let sizes := Finset.Icc 1 (verts (Y[Q,w])).card
  have hcover (A) (hA : A ∈ faces) : A.card ∈ insert 0 sizes := by
    by_cases h0 : A.card = 0
    · simp [h0]
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, atom_face_card_le Q w F hA⟩)
  have hzero : (faces.filter fun A => A.card = 0) = {∅} := by
    ext A
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => Finset.card_eq_zero.mp h.2
    · rintro rfl
      exact ⟨(F16.Kfw_isComplex Q.cs Q.chi F w).1, Finset.card_empty⟩
  have h0 : 0 ∉ sizes := by simp [sizes]
  calc
    LCTRE.rchi faces = ∑ k ∈ insert 0 sizes, ∑ A ∈ faces.filter (fun A => A.card = k),
        -((-1 : ℤ) ^ A.card) :=
      (Finset.sum_fiberwise_of_maps_to (g := Finset.card) hcover _).symm
    _ = -1 + ∑ k ∈ sizes, ∑ A ∈ faces.filter (fun A => A.card = k), -((-1 : ℤ) ^ A.card) := by
      rw [Finset.sum_insert h0, hzero]
      simp
    _ = -1 + ∑ k ∈ sizes, 2 * ((-1 : ℤ) ^ (k - 1) * (P7CELC.cF Q w F k : ℤ)) := by
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hsign : -((-1 : ℤ) ^ k) = (-1 : ℤ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      calc
        _ = ∑ _A ∈ faces.filter (fun A => A.card = k), (-1 : ℤ) ^ (k - 1) :=
          Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2, hsign])
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, count_faces Q he w F k hk1]
          push_cast
          ring
    _ = 2 * P7CELC.XF Q w F - 1 := by
      rw [P7CELC.XF, Finset.mul_sum]
      ring

private theorem nf_eq_abs_rchi (Q : CoxFactor) (w : Q.G) (F : Refl) :
    SG3N.NF Q F w = (|LCTRE.rchi (K[Q,w,F])| : ℤ) := by
  let a := LTJ.sg (SG3N.rJ Q F w - 1)
  have ha : a * a = 1 := HXLTJAux.sg_sq _
  have hp : (a - 1) * (a + 1) = 0 := by
    calc
      _ = a * a - 1 := by ring
      _ = 0 := by rw [ha, sub_self]
  have hsign : |a| = 1 := by
    rcases mul_eq_zero.mp hp with h | h
    · rw [sub_eq_zero.mp h, abs_one]
    · have h' : a = -1 := by linarith
      rw [h', abs_neg, abs_one]
  calc
    SG3N.NF Q F w = |SG3N.NF Q F w| := (abs_of_nonneg (SG3N.unitProof_SG3N.2 Q F w)).symm
    _ = |(LCTRE.rchi (K[Q,w,F]) : ℚ)| := by
      change |a * (LCTRE.rchi (K[Q,w,F]) : ℚ)| = _
      rw [abs_mul, hsign, one_mul]
    _ = (|LCTRE.rchi (K[Q,w,F])| : ℤ) := by push_cast; rfl

theorem equal_nf_iff (Q : CoxFactor) (he : Even Q.chi.order) (w : Q.G) :
    SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w ↔
      |2 * P7CELC.XF Q w Refl.S - 1| = |2 * P7CELC.XF Q w Refl.SR - 1| := by
  rw [nf_eq_abs_rchi Q w Refl.S, nf_eq_abs_rchi Q w Refl.SR, rchi_eq Q he w Refl.S,
    rchi_eq Q he w Refl.SR]
  exact_mod_cast Iff.rfl

end HXP7CELCAux

theorem P7CELC.unitProof_P7CELC : P7CELC.UNIT_P7CELC := by
  intro Q he w
  exact ⟨HXP7CELCAux.count_faces Q he w, HXP7CELCAux.rchi_eq Q he w,
    HXP7CELCAux.equal_nf_iff Q he w⟩
