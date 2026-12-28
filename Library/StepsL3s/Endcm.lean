/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.StepsL1l.M007
import Library.StepsL1l.M008
import Library.StepsL1l.M010
import Library.StepsL1l.M012
import Library.StepsL1l.M013
import Library.StepsL1l.M019
import Library.StepsL1l.M025
import Library.StepsL1l.M027
import Library.StepsL1l.M048
import Library.StepsL1l.M054
import Library.StepsL1l.M060
import Library.StepsL1l.M066
import Library.StepsL1l.M070
import Library.StepsL1l.M074
import Library.StepsL1l.M076
import Library.StepsL1l.M078
import Library.StepsL1l.M083
import Library.StepsL1l.M087
import Library.StepsL1l.M089
import Library.StepsL1l.M092
import Library.StepsL1l.M093
import Library.StepsL1l.M102
import Library.StepsL1l.M106
import Library.StepsL1l.M108
import Library.StepsL1l.M109
import Library.StepsL1l.M112
import Library.StepsL1l.M117
import Library.StepsL1l.M122
import Library.StepsL1l.M124
import Library.StepsL1l.M126
import Library.StepsL1l.M128
import Library.StepsL1l.M135
import Library.StepsL1l.M150
import Library.StepsL3s.L3split
import Library.StepsL57.L57full
import Library.Base031.PureGlue
import Library.Base016.Basic
import Library.Base018.Basic
import Mathlib.Tactic
import Library.Base016.Main
import Library.Base016.MainOpt
import Library.Base016.CpfApi
import Library.Base016.OrbitApi
import Library.Base016.RkVertex
import Library.Base016.Glue
import Library.Base039.SxSign
import Library.Base039.KindEquivSR
import Library.Base049.C1Api
import Library.Base065.Main
import Library.Base043.Transport
import Library.Base011.Iso
import Library.Base008.Main
import Library.Base052.Shared
import Library.Base002.Main
import Library.Base047.Main
import Library.StepsR2b.Dncoxl

/-! Library: CPF, K. -/

namespace FFBRIDGE

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The factor `Q` has type `D_n`: some relabelling `e : Q.B ≃ Fin n` gives its matrix the entries of `D_n`. -/
def IsTypeD (n : ℕ) (Q : CoxFactor) : Prop :=
  ∃ e : Q.B ≃ Fin n, UCore.HasEntries (UCore.TypeName.D n) (CoxeterMatrix.reindex e Q.M)

/-- for every irreducible factor `Q` of type `D_n` (`n ≥ 4`), `F ∈ {S, SR}` and
`u ∈ W(Q)`, the untwisted reflection piece has (G): lower homology vanishes and top homology is free. -/
def UNIT_BRIDGEG : Prop :=
  DNM4A.FZD → ∀ n : ℕ, 4 ≤ n → ∀ Q : CoxFactor, IsTypeD n Q → ∀ (F : F16.Refl) (u : Q.G),
    HXRF.GoodG (piece Q (some F) u 1)

theorem piece_eq_Kfw (Q : CoxFactor) (F : F16.Refl) (u : Q.G) :
    piece Q (some F) u 1 = Kfw Q.cs Q.chi F u := by
  have h : pieceT Q (some F) u 1 = Tmap Q.chi F u := by
    funext v
    have hid : dact (1 : Equiv.Perm Q.B) v = v := by cases v; simp [dact]
    change Fx Q.chi F (act Q.cs u (dact 1 v)) = Fx Q.chi F (act Q.cs u v)
    rw [hid]
  unfold piece Kfw
  rw [h]

theorem dfam (hFZD : DNM4A.FZD) : ∀ n : ℕ, 4 ≤ n → UCore.CMStd (UCore.TypeName.D n) :=
  unitProof_DNASM unitProof_BIJ unitProof_POLYS hFZD unitProof_TRANSDIM
      unitProof_ATOMS unitProof_EDGES unitProof_VVNEMODEL unitProof_EEMODEL unitProof_MSMODEL unitProof_MSB0MODEL
      unitProof_MSRMODEL unitProof_NEMODEL unitProof_CONJ unitProof_COVERAGE
      unitProof_VVQ unitProof_VVQ0 unitProof_VVQ00 unitProof_ZVV0 unitProof_ZVV1 unitProof_VVQE unitProof_VVQC
      unitProof_ZVVN unitProof_EEQ unitProof_ZEE0 unitProof_MSQ unitProof_MSQ0 unitProof_MSRQ unitProof_ZMSR0
      unitProof_ROWSMS unitProof_UNITD.2.1 unitProof_UNITD.2.2 unitProof_VEC unitProof_BRIDGE

/-- Irreducibility is kept by a relabelling. -/
theorem irr_reindex {B B' : Type} (e : B ≃ B') (M : CoxeterMatrix B) (h : IsIrreducible M) :
    IsIrreducible (CoxeterMatrix.reindex e M) := by
  obtain ⟨⟨b⟩, hc⟩ := h
  refine ⟨⟨e b⟩, ?_⟩
  let φ : coxeterGraph M ≃g coxeterGraph (CoxeterMatrix.reindex e M) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [coxeterGraph, CoxeterMatrix.reindex_apply] }
  exact φ.connected_iff.mp hc

/-- CM-G: the link of the empty face is the complex itself. -/
theorem goodG_of_isCM {V : Type} [LinearOrder V] (X : Finset (Finset V)) (h0 : ∅ ∈ X) (h : IsCM X) : HXRF.GoodG X := by
  classical
  have hl : link X ∅ = X := by
    ext s
    simp [link]
  refine HXRF.U01Aux.goodG_of_lowerVanishing ?_
  intro i hi
  have := h.2 ∅ h0 i
  rw [hl] at this
  exact this hi

theorem unitProof_BRIDGEG : UNIT_BRIDGEG := by
  intro hFZD n hn Q hD F u
  obtain ⟨e, he⟩ := hD
  have hcm := dfam hFZD n hn Q.G (CoxeterMatrix.reindex e Q.M) (Q.cs.reindex e) he
    (irr_reindex e Q.M Q.irr) (UCore.reindexCol Q.chi e) F u
  have hiso := unitProof_RELABEL Q.B (Fin n) Q.G Q.M Q.cs e Q.irr Q.chi F u
  have hK : IsCM (Kfw Q.cs Q.chi F u) := (F16.Glue.simpIso_isCM _ _ hiso).2 hcm
  rw [piece_eq_Kfw]
  refine goodG_of_isCM _ ?_ hK
  exact (F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)).1

end FFBRIDGE

namespace CSAux

open F16 TWC

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

@[simp] lemma bar_bar (χ : Bicolouring cs) : chiBar (chiBar χ) = χ := by
  cases χ
  simp [chiBar]

@[simp] lemma neg_negPt (x : CPFVtx B) : negPt (negPt x) = x := by
  cases x
  simp [negPt]

lemma neg_invol : Function.Involutive (@negPt B) := neg_negPt

lemma image_twice {α : Type*} [DecidableEq α] {f : α → α} (h : Function.Involutive f)
    (s : Finset α) : (s.image f).image f = s := by
  simp [Finset.image_image, Function.comp_def, h _]

@[simp] lemma neg_negAtom (A : AtomOf (CPFVtx B)) : atomNeg (atomNeg A) = A := by
  classical
  cases A with
  | mk s => exact congrArg _ (image_twice neg_invol s)

lemma atom_invol : Function.Involutive (@atomNeg B) := neg_negAtom

lemma cdim_image {α β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (X : Finset (Finset α)) : cdim (X.image (fun s => s.image f)) = cdim X := by
  classical
  simp [cdim, Finset.sup_image, Function.comp_def, Finset.card_image_of_injective _ hf]

variable [Fintype B] (χ : Bicolouring cs)

lemma jSet_bar (F : Refl) : jSet (chiBar χ) F = jSet χ (swapF F) := by
  classical
  unfold jSet
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases F <;> cases h : χ.colour i <;> simp [chiBar, swapF, TWM.jcol, h]

lemma swK_bar (F : Refl) (D : Equiv.Perm B) (S L : Finset B) :
    TWM.swK (chiBar χ) F D S L = TWM.swK χ (swapF F) D S L := by
  classical
  unfold TWM.swK
  congr 2
  ext i
  cases F <;> cases h : χ.colour i <;> simp [chiBar, swapF, TWM.jcol, h]

lemma image_mem_iff {α : Type*} [DecidableEq α] {f : α → α} (hf : Function.Involutive f)
    (s : Finset α) (x : α) : x ∈ s.image f ↔ f x ∈ s := by
  constructor
  · rintro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    simpa only [hf y] using hy
  · intro h
    exact Finset.mem_image.mpr ⟨f x, h, hf x⟩

lemma subset_from_image {α : Type*} [DecidableEq α] {f : α → α} (hf : Function.Involutive f)
    {s t : Finset α} (h : t ⊆ s.image f) : t.image f ⊆ s := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact (image_mem_iff hf s y).mp (h hy)

lemma rep_neg (v : W) (x : CPFVtx B) :
    negPt (F16.act cs v x) = F16.act cs v (negPt x) := by
  cases x
  simp [F16.act, negPt]

lemma diag_neg (D : Equiv.Perm B) (x : CPFVtx B) :
    negPt (F18.dact D x) = F18.dact D (negPt x) := by
  cases x with
  | mk a y =>
    change CPFVtx.mk _ (-(Finsupp.lmapDomain ℝ ℝ D) y) = CPFVtx.mk _ ((Finsupp.lmapDomain ℝ ℝ D) (-y))
    rw [map_neg]
    rfl

lemma finset_conj {α : Type*} [DecidableEq α] {f g h : α → α}
    {s : Finset α} (hc : ∀ x ∈ s, f (g x) = h (f x)) :
    (s.image g).image f = (s.image f).image h := by
  simp only [Finset.image_image]
  exact Finset.image_congr hc

lemma union_neg (s : Finset (AtomOf (CPFVtx B))) :
    (s.image atomNeg).biUnion (fun A => A.val) = (s.biUnion fun A => A.val).image negPt := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, atomNeg]
  constructor
  · rintro ⟨A, ⟨A₀, hA₀, rfl⟩, hx⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y, ⟨A₀, hA₀, hy⟩, rfl⟩
  · rintro ⟨y, ⟨A, hA, hy⟩, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩

lemma prod_bar (b : Bool) : (chiBar χ).prod b = χ.prod (!b) := by
  classical
  unfold Bicolouring.prod
  have he : (Finset.univ.filter fun i => (chiBar χ).colour i = b) =
      (Finset.univ.filter fun i => χ.colour i = !b) := by
    ext i
    cases b <;> cases h : χ.colour i <;> simp [chiBar, h]
  congr 1

lemma prod_sq (b : Bool) : χ.prod b * χ.prod b = 1 := F39.SxSign.prod_mul_self cs χ b

lemma rep_mul (u v : W) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (u * v) a =
      F16.CoxeterSystem.geometricRepresentation cs u (F16.CoxeterSystem.geometricRepresentation cs v a) := by
  rw [map_mul]
  rfl

lemma xv_bar [Finite W] (a : B →₀ ℝ) : xv (chiBar χ) a =
    -F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  symm
  apply F39.SxSign.xv_unique
  rw [prod_bar, prod_bar, map_neg, ← rep_mul]
  have hc : (χ.prod false * χ.prod true) * (χ.prod true * χ.prod false) = 1 := by
    calc
      _ = χ.prod false * (χ.prod true * χ.prod true) * χ.prod false := by group
      _ = 1 := by rw [prod_sq, mul_one, prod_sq]
  simp only [Bool.not_true, Bool.not_false, hc, map_one, Module.End.one_apply, sub_neg_eq_add]
  simpa [sub_eq_add_neg, add_comm] using (F16.one_sub_cox_bijective cs χ).2 a

section Transport
variable {Y Y' : Finset (Finset (CPFVtx B))} {T T' : CPFVtx B → CPFVtx B}
variable (hface : ∀ s : Finset (CPFVtx B), s.image negPt ∈ Y' ↔ s ∈ Y)
variable (hc : ∀ s ∈ Y, ∀ x ∈ s, negPt (T x) = T' (negPt x))

include hc in
lemma stable_iff {s : Finset (CPFVtx B)} (hs : s ∈ Y) :
    (s.image negPt).image T' = s.image negPt ↔ s.image T = s := by
  classical
  rw [← finset_conj (hc s hs)]
  constructor
  · intro he
    have hh := congrArg (fun t : Finset (CPFVtx B) => t.image negPt) he
    simpa only [image_twice neg_invol] using hh
  · exact fun he => congrArg _ he

include hface hc in
lemma atom_forward {s : Finset (CPFVtx B)} (hs : s ∈ atoms Y T) :
    s.image negPt ∈ atoms Y' T' := by
  classical
  obtain ⟨hy, hn, ht, hm⟩ := OrbitApi.mem_atoms_iff.mp hs
  refine OrbitApi.mem_atoms_iff.mpr ⟨(hface s).mpr hy, hn.image _, (stable_iff hc hy).mpr ht, ?_⟩
  intro t hty hsub hne hst
  have hy' : t.image negPt ∈ Y := (hface _).mp (by simpa only [image_twice neg_invol] using hty)
  have ht' : (t.image negPt).image T = t.image negPt :=
    (stable_iff hc hy').mp (by simpa only [image_twice neg_invol] using hst)
  have he := hm (t.image negPt) hy' (subset_from_image neg_invol hsub) (hne.image _) ht'
  simpa only [image_twice neg_invol] using congrArg (fun q : Finset (CPFVtx B) => q.image negPt) he

include hface hc in
lemma orbit_forward {s : Finset (AtomOf (CPFVtx B))} (hs : s ∈ orbitC Y T) :
    s.image atomNeg ∈ orbitC Y' T' := by
  classical
  obtain ⟨hat, hun⟩ := OrbitApi.mem_orbitC_iff.mp hs
  refine OrbitApi.mem_orbitC_iff.mpr ⟨?_, ?_⟩
  · intro A hA
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨t, ht, he⟩ := Finset.mem_map.mp (hat hA₀)
    subst A₀
    exact Finset.mem_map.mpr ⟨_, atom_forward hface hc ht, rfl⟩
  · rw [union_neg]
    exact (hface _).mpr hun

include hface hc in
lemma orbit_image : (orbitC Y T).image (fun s => s.image atomNeg) = orbitC Y' T' := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact orbit_forward hface hc ht
  · intro hs
    have hr (s : Finset (CPFVtx B)) : s.image negPt ∈ Y ↔ s ∈ Y' := by
      simpa only [image_twice neg_invol] using (hface (s.image negPt)).symm
    have hc' : ∀ s ∈ Y', ∀ x ∈ s, negPt (T' x) = T (negPt x) := by
      intro q hq x hx
      have hh := hc _ ((hr q).mpr hq) _ (Finset.mem_image_of_mem negPt hx)
      simpa only [neg_negPt] using (congrArg negPt hh).symm
    exact Finset.mem_image.mpr ⟨_, orbit_forward hr hc' hs, image_twice atom_invol s⟩
end Transport

open F39.KindEquivSR in
lemma tau_bar (b : Bool) (a : B →₀ ℝ) : tau (chiBar χ) b a = tau χ (!b) a := by
  classical
  unfold tau
  rw [prod_bar]
  cases b <;> simp [chiBar]

lemma rot_mem [Finite W] {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs := by
  simpa using F49.C1Api.iterate_mem cs χ ha 1

open F39.KindEquivSR

lemma neg_simple_mem [Finite W] (i : B) : -simpleRoot i ∈ aPos cs := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma positive_mem [Finite W] {a : B →₀ ℝ} (hr : a ∈ roots cs) (hp : IsNonneg a) : a ∈ aPos cs := by
  classical
  letI := Fintype.ofFinite W
  obtain ⟨u, i, rfl⟩ := hr
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(u,i), Finset.mem_univ _, rfl⟩, hp⟩)

lemma simple_mem [Finite W] (i : B) : simpleRoot i ∈ aPos cs := by
  apply positive_mem (cs := cs)
  · exact ⟨1, i, by simp⟩
  · intro k
    classical
    simp [simpleRoot, Finsupp.single_apply]
    positivity

lemma tau_own_pos (b : Bool) (i : B) (hi : χ.colour i = b) :
    tau χ b (simpleRoot i) = -simpleRoot i := by
  classical
  have hn : ¬ ∃ j, χ.colour j = !b ∧ simpleRoot i = -simpleRoot j := by
    rintro ⟨j, _, hj⟩
    exact neg_simpleRoot_ne_simpleRoot j i hj.symm
  simp only [tau, if_neg hn, if_pos (show ∃ j, χ.colour j = b ∧
    (simpleRoot i = simpleRoot j ∨ simpleRoot i = -simpleRoot j) from ⟨i, hi, Or.inl rfl⟩)]

lemma tau_own_neg (b : Bool) (i : B) (hi : χ.colour i = b) :
    tau χ b (-simpleRoot i) = simpleRoot i := by
  classical
  have hn : ¬ ∃ j, χ.colour j = !b ∧ -simpleRoot i = -simpleRoot j := by
    rintro ⟨j, hj, he⟩
    have hh : i = j := simpleRoot_inj (neg_inj.mp he)
    subst j
    rw [hi] at hj
    cases b <;> contradiction
  simp only [tau, if_neg hn, if_pos (show ∃ j, χ.colour j = b ∧
    (-simpleRoot i = simpleRoot j ∨ -simpleRoot i = -simpleRoot j) from ⟨i, hi, Or.inr rfl⟩), neg_neg]

lemma tau_pair [Finite W] (b : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    tau χ b a ∈ aPos cs ∧ tau χ b (tau χ b a) = a := by
  classical
  by_cases hn : ∃ i, a = -simpleRoot i
  · obtain ⟨i, rfl⟩ := hn
    by_cases hi : χ.colour i = b
    · rw [tau_own_neg χ b i hi, tau_own_pos χ b i hi]
      exact ⟨simple_mem i, rfl⟩
    · have hh : χ.colour i = !b := by cases b <;> cases h : χ.colour i <;> simp_all
      have ht : tau χ b (-simpleRoot i) = -simpleRoot i := if_pos ⟨i, hh, rfl⟩
      rw [ht, ht]
      exact ⟨ha, rfl⟩
  obtain ⟨hr, hp⟩ := pos_of_aPos cs ha hn
  by_cases hs : ∃ i, χ.colour i = b ∧ a = simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := hs
    rw [tau_own_pos χ b i hi, tau_own_neg χ b i hi]
    exact ⟨neg_simple_mem i, rfl⟩
  · obtain ⟨hr', hp', hn'⟩ := prod_pos χ b hr hp hs
    rw [tau_generic χ b hp hs, tau_generic χ b hp' hn', ← rep_mul, prod_sq]
    exact ⟨positive_mem hr' hp', by simp⟩

open F39.KindEquivSR in
lemma tau_inv [Finite W] (b : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : tau χ b (tau χ b a) = a := (tau_pair χ b ha).2

open F39.KindEquivSR in
lemma tau_mem [Finite W] (b : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : tau χ b a ∈ aPos cs := (tau_pair χ b ha).1

open F39.KindEquivSR in
lemma rot_inverse [Finite W] {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi (chiBar χ) (Rphi χ a) = a := by
  rw [rphi_eq_sphi_tau cs _ (rot_mem χ ha), rphi_eq_sphi_tau cs _ ha,
    sphi_eq_tau, sphi_eq_tau, tau_bar, tau_bar]
  simp only [Bool.not_true, Bool.not_false, tau_inv χ true (tau_mem χ false ha), tau_inv χ false ha]

lemma inverse_power {α : Type*} [Finite α] (e : Equiv.Perm α) (k : ℕ) :
    ∃ m : ℕ, e ^ m = (e⁻¹) ^ k := by
  have hpos := orderOf_pos e
  have hn : orderOf e - 1 + 1 = orderOf e := by omega
  have hpow : e ^ (orderOf e - 1) * e = 1 := by rw [← pow_succ, hn, pow_orderOf_eq_one]
  refine ⟨(orderOf e - 1) * k, ?_⟩
  rw [pow_mul, show e ^ (orderOf e - 1) = e⁻¹ by
    calc
      _ = (e ^ (orderOf e - 1) * e) * e⁻¹ := by group
      _ = _ := by rw [hpow, one_mul]]

lemma compat_bar_one [Finite W] {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hc : Compat (chiBar χ) a b) : Compat χ a b := by
  classical
  let A := {x : B →₀ ℝ // x ∈ aPos cs}
  let e : Equiv.Perm A := {
    toFun := fun x => ⟨Rphi χ x, rot_mem χ x.2⟩
    invFun := fun x => ⟨Rphi (chiBar χ) x, rot_mem _ x.2⟩
    left_inv := fun x => Subtype.ext (rot_inverse χ x.2)
    right_inv := fun x => Subtype.ext (by simpa using rot_inverse (chiBar χ) x.2) }
  have hs : Function.Semiconj (fun x : A => x.val) e (Rphi χ) := fun _ => rfl
  have ht : Function.Semiconj (fun x : A => x.val) (⇑(e⁻¹)) (Rphi (chiBar χ)) := fun _ => rfl
  obtain ⟨k, i, h1, h2⟩ := hc
  obtain ⟨m, hm⟩ := inverse_power e k
  have he (x : A) : (Rphi χ)^[m] x.val = (Rphi (chiBar χ))^[k] x.val := by
    rw [← hs.iterate_right m x, ← ht.iterate_right k x]
    change ((e ^ m) x).val = (((e⁻¹) ^ k) x).val
    rw [hm]
  exact ⟨m, i, (he ⟨a, ha⟩).trans h1, by simpa only [he ⟨b, hb⟩] using h2⟩

lemma gamma_bar [Finite W] : gammaC (chiBar χ) = gammaC χ := by
  classical
  ext f
  simp only [CpfApi.mem_gammaC_iff]
  constructor
  · rintro ⟨hf, hc⟩
    exact ⟨hf, fun a ha b hb hne => compat_bar_one χ (hf ha) (hf hb) (hc a ha b hb hne)⟩
  · rintro ⟨hf, hc⟩
    exact ⟨hf, fun a ha b hb hne => compat_bar_one (chiBar χ) (hf ha) (hf hb) (by simpa using hc a ha b hb hne)⟩

lemma cpf_forward [Finite W] (s : Finset (CPFVtx B)) (hs : s ∈ cpf cs (chiBar χ)) :
    s.image negPt ∈ cpf cs χ := by
  classical
  obtain ⟨f, hf, u, hu⟩ := (CpfApi.mem_cpf_iff cs (chiBar χ) s).mp hs
  refine (CpfApi.mem_cpf_iff cs χ _).mpr ⟨f, ?_, u * (χ.prod true * χ.prod false), ?_⟩
  · rwa [gamma_bar] at hf
  · have hmk (a : B →₀ ℝ) :
        negPt (⟨a, CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a)⟩ : CPFVtx B) =
          ⟨a, CoxeterSystem.geometricRepresentation cs (u * (χ.prod true * χ.prod false)) (xv χ a)⟩ := by
      simp [negPt, xv_bar, rep_mul]
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, rfl⟩ := (hu y).mp hy
      exact ⟨a, ha, (hmk a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨_, (hu _).mpr ⟨a, ha, rfl⟩, hmk a⟩

lemma cpf_iff [Finite W] (s : Finset (CPFVtx B)) :
    s.image negPt ∈ cpf cs χ ↔ s ∈ cpf cs (chiBar χ) := by
  constructor
  · intro h
    have hh := cpf_forward (chiBar χ) (s.image negPt) (by simpa using h)
    rwa [image_twice neg_invol] at hh
  · exact cpf_forward χ s

lemma diag_form_simple (D : Equiv.Perm B) (hM : ∀ i j : B, M (D i) (D j) = M i j)
    (i : B) (a : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (D i)) (Finsupp.mapDomain D a) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
  | single j r =>
    simp [Finsupp.mapDomain_single, simpleRoot, F16.CoxeterMatrix.geometricForm, hM, Finsupp.linearCombination_single]

lemma diag_simple (D : Equiv.Perm B) (hM : ∀ i j : B, M (D i) (D j) = M i j)
    (i : B) (a : B →₀ ℝ) :
    Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) a) =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple (D i)) (Finsupp.mapDomain D a) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply,
    Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, diag_form_simple D hM]
  simp [simpleRoot]

lemma diag_orbit (D : Equiv.Perm B) (hM : ∀ i j : B, M (D i) (D j) = M i j) (u : W) :
    ∃ u' : W, ∀ a : B →₀ ℝ, Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs u a) =
      F16.CoxeterSystem.geometricRepresentation cs u' (Finsupp.mapDomain D a) := by
  induction u using cs.simple_induction_left with
  | one => exact ⟨1, by simp⟩
  | mul_simple_left u i ih =>
    obtain ⟨u', hu'⟩ := ih
    exact ⟨cs.simple (D i) * u', fun a => by rw [rep_mul, rep_mul, diag_simple D hM, hu']⟩

lemma diag_prod_set (D : Equiv.Perm B) (hM : ∀ i j : B, M (D i) (D j) = M i j)
    (s : Finset B) (h : (s : Set B).Pairwise (fun i j => Commute (cs.simple i) (cs.simple j)))
    (h' : (s : Set B).Pairwise (fun i j => Commute (cs.simple (D i)) (cs.simple (D j)))) :
    ∀ a, Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs (s.noncommProd cs.simple h) a) =
      F16.CoxeterSystem.geometricRepresentation cs (s.noncommProd (fun i => cs.simple (D i)) h') (Finsupp.mapDomain D a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro a
    rw [Finset.noncommProd_insert_of_notMem, Finset.noncommProd_insert_of_notMem, rep_mul, rep_mul,
      diag_simple D hM, ih] <;> assumption

lemma image_prod [DecidableEq B] (D : Equiv.Perm B) (s : Finset B)
    (hc' : (s : Set B).Pairwise (fun i j => Commute (cs.simple (D i)) (cs.simple (D j))))
    (hci : ((s.image D : Finset B) : Set B).Pairwise (fun i j => Commute (cs.simple i) (cs.simple j))) :
    s.noncommProd (fun i => cs.simple (D i)) hc' = (s.image D).noncommProd cs.simple hci := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hDi : D i ∉ t.image D := by simpa using hi
    have e : (insert i t).image D = insert (D i) (t.image D) := Finset.image_insert ..
    have hbig : ((insert (D i) (t.image D) : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) := e ▸ hci
    calc
      _ = cs.simple (D i) * t.noncommProd (fun j => cs.simple (D j))
          (hc'.mono (by exact Finset.subset_insert i t)) := Finset.noncommProd_insert_of_notMem _ _ _ _ hi
      _ = cs.simple (D i) * (t.image D).noncommProd cs.simple
          (hbig.mono (by exact Finset.subset_insert (D i) (t.image D))) := congrArg _ (ih _ _)
      _ = (insert (D i) (t.image D)).noncommProd cs.simple hbig := (Finset.noncommProd_insert_of_notMem _ _ _ _ hDi).symm
      _ = _ := Finset.noncommProd_congr e.symm (fun _ _ => rfl) _

lemma diag_prod (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D) (b : Bool) (a : B →₀ ℝ) :
    Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (Finsupp.mapDomain D a) := by
  classical
  let s := Finset.univ.filter fun i => χ.colour i = b
  have heq : s.image D = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      simpa [s, hd.2.1] using hj
    · intro hi
      refine Finset.mem_image.mpr ⟨D.symm i, ?_, D.apply_symm_apply i⟩
      have hh := hd.2.1 (D.symm i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((by simpa using hh.symm) : χ.colour (D.symm i) = χ.colour i).trans (Finset.mem_filter.mp hi).2⟩
  have hc : (s : Set B).Pairwise (fun i j => Commute (cs.simple i) (cs.simple j)) := by
    intro i hi j hj _
    exact χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hc' : (s : Set B).Pairwise (fun i j => Commute (cs.simple (D i)) (cs.simple (D j))) := by
    intro i hi j hj _
    apply χ.comm
    simpa only [hd.2.1] using (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have hprod : s.noncommProd (fun i => cs.simple (D i)) hc' = s.noncommProd cs.simple hc := by
    have hci : ((s.image D : Finset B) : Set B).Pairwise (fun i j => Commute (cs.simple i) (cs.simple j)) := by rwa [heq]
    calc
      _ = (s.image D).noncommProd cs.simple hci := image_prod D s hc' hci
      _ = _ := Finset.noncommProd_congr heq (fun _ _ => rfl) _
  have hb : χ.prod b = s.noncommProd cs.simple hc := by
    unfold Bicolouring.prod
    apply Finset.noncommProd_congr
    · ext i
      simp [s]
    · intro i hi
      rfl
  rw [hb]
  simpa only [hprod] using diag_prod_set D hd.1 s hc hc' a

lemma diag_xv [Finite W] (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D) (a : B →₀ ℝ) :
    Finsupp.mapDomain D (xv χ a) = xv χ (Finsupp.mapDomain D a) := by
  apply F39.SxSign.xv_unique
  have he := congrArg (Finsupp.lmapDomain ℝ ℝ D) ((one_sub_cox_bijective cs χ).2 a)
  rw [map_sub] at he
  change Finsupp.mapDomain D _ - Finsupp.mapDomain D _ = Finsupp.mapDomain D _ at he
  simpa only [rep_mul, diag_prod χ D hd] using he

lemma diag_negroot (D : Equiv.Perm B) (i : B) :
    Finsupp.mapDomain D (-simpleRoot i) = -simpleRoot (D i) := by
  change (Finsupp.lmapDomain ℝ ℝ D) (-simpleRoot i) = _
  rw [map_neg]
  change -Finsupp.mapDomain D (Finsupp.single i 1) = _
  rw [Finsupp.mapDomain_single]
  rfl

lemma diag_mem [Finite W] (D : Equiv.Perm B) (hM : ∀ i j : B, M (D i) (D j) = M i j)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Finsupp.mapDomain D a ∈ aPos cs := by
  classical
  by_cases hn : ∃ i, a = -simpleRoot i
  · obtain ⟨i, rfl⟩ := hn
    rw [diag_negroot]
    exact neg_simple_mem _
  · obtain ⟨hr, hp⟩ := F39.KindEquivSR.pos_of_aPos cs ha hn
    obtain ⟨u, i, rfl⟩ := hr
    obtain ⟨u', hu⟩ := diag_orbit (cs := cs) D hM u
    apply positive_mem
    · exact ⟨u', D i, by rw [hu]; simp [simpleRoot]⟩
    · intro j
      obtain ⟨j, rfl⟩ := D.surjective j
      rw [Finsupp.mapDomain_apply_of_injective D.injective]
      exact hp j

lemma rot_neg_white [Finite W] {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (∃ i, χ.colour i = false ∧ Rphi χ a = -simpleRoot i) ↔
      ∃ i, χ.colour i = false ∧ a = simpleRoot i := by
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    rw [← rot_inverse χ ha, he]
    exact F39.KindEquivSR.rphi_negBlack (chiBar χ) (by simp [chiBar, hi])
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, F39.KindEquivSR.rphi_posWhite χ hi⟩

open F39.KindEquivSR in
lemma sr_label [Finite W] {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Sphi χ (Rphi χ a) = tau χ false a := by
  rw [rphi_eq_sphi_tau cs _ ha, sphi_eq_tau, sphi_eq_tau, tau_inv χ true (tau_mem χ false ha)]

open Classical in
lemma sx_model [Finite W] (a : B →₀ ℝ) (u : W) :
    Sx χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ⟨Sphi χ a, if ∃ i, χ.colour i = false ∧ a = -simpleRoot i
        then F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)
        else -F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ := by
  classical
  split_ifs with h
  · exact F39.SxSign.sx_pos cs χ a u h
  · exact F39.SxSign.sx_neg cs χ a u h

lemma level_even [Finite W] (hir : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Even (levCount χ a) ↔ ((∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨
      (∃ i, χ.colour i = true ∧ a = -simpleRoot i)) := by
  classical
  have hpart := lp_levPartition cs hir χ
  have hmaps := rMaps cs χ
  have hinj := rInj cs χ
  have hb : (∃ j, χ.colour j = true ∧ Rphi χ a = simpleRoot j) ↔ ∃ j, χ.colour j = true ∧ a = -simpleRoot j := by
    constructor
    · rintro ⟨j, hj, he⟩
      refine ⟨j, hj, ?_⟩
      rw [← rot_inverse χ ha, he]
      exact rphi_posWhite (chiBar χ) (by simp [chiBar, hj])
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rphi_negBlack χ hj⟩
  rw [← rot_neg_white χ ha, ← hb, ← RkVertex.mem_lev_zero, ← RkVertex.mem_lev_one]
  obtain ⟨k, ⟨hk, hak⟩, huniq⟩ := hpart a ha
  have hR := hpart (Rphi χ a) (hmaps a ha)
  constructor
  · intro hev
    obtain ⟨m, ⟨hm, hRm⟩, _⟩ := hR
    match m with
    | 0 => exact Or.inl hRm
    | 1 => exact Or.inr hRm
    | m+2 =>
      obtain ⟨b, hbm, he⟩ := (mem_lev_add_two χ m _).mp hRm
      have hba := hinj b (lev_subset_aPos cs χ hmaps m b hbm) a ha he
      subst b
      have hmk := huniq m ⟨by omega, hbm⟩
      have hk' : k < χ.order := by omega
      have hone : levCount χ a = 1 := by
        apply countP_range_eq_one (fun t => decide (a ∈ lev χ t)) χ.order k hk'
        intro i hi
        simp only [decide_eq_true_eq]
        exact ⟨fun h => huniq i ⟨by omega, h⟩, fun h => h ▸ hak⟩
      exact (Nat.not_even_one (hone ▸ hev)).elim
  · intro he
    have hz : levCount χ a = 0 := by
      apply List.countP_eq_zero.mpr
      intro i hi
      simp only [decide_eq_true_eq]
      intro hai
      have hh := rphi_mem_lev χ hai
      have hi' := List.mem_range.mp hi
      rcases he with h | h
      · have eq := hR.unique (y₁ := i+2) (y₂ := 0) ⟨by omega, hh⟩ ⟨by omega, h⟩
        omega
      · have eq := hR.unique (y₁ := i+2) (y₂ := 1) ⟨by omega, hh⟩ ⟨by omega, h⟩
        omega
    rw [hz]
    exact ⟨0, rfl⟩

open Classical in
lemma kappa_sign [Finite W] (hir : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F16.CoxeterSystem.geometricRepresentation cs (kappa χ a) (xv χ (Rphi χ a)) =
      if ((∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ (∃ i, χ.colour i = true ∧ a = -simpleRoot i))
      then -xv χ a else xv χ a := by
  classical
  have hr := mem_roots_of_mem_aPos cs ha
  have ht := rootRefl_mul_self cs hr
  rw [kappa_eq_pow]
  split_ifs with h
  · rw [pow_even_eq_one ht ((level_even χ hir ha).mpr h)]
    have he : Rphi χ a = -a := by
      rcases h with h | h
      · simp [Rphi, h]
      · simp [Rphi, h]
    rw [he, F39.KindEquivSR.xv_neg, Glue.geometricRepresentation_one_apply]
  · have hh := Nat.not_even_iff_odd.mp (fun he => h ((level_even χ hir ha).mp he))
    rw [pow_odd_eq_self ht hh, Rphi, if_neg (fun hw => h (Or.inl hw)), if_neg (fun hb => h (Or.inr hb)),
      xv_cox, cox_xv, rootRefl_apply cs hr, map_sub, form_root_xv cs χ hr, form_self_root cs hr]
    norm_num

open Classical in
lemma sr_model [Finite W] (hir : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (u : W) :
    SRx χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ⟨tau χ false a, if ∃ i, χ.colour i = true ∧ a = -simpleRoot i
        then F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)
        else -F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ := by
  classical
  let y := F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)
  have hu : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y) (xv χ a) = y := F39.SxSign.chooseU_spec cs χ a u
  change Sx χ (Rx χ ⟨a, y⟩) = _
  rw [RkVertex.Rx_mk, sx_model, sr_label χ ha]
  simp only [rot_neg_white χ ha, rep_mul, kappa_sign χ hir ha]
  by_cases hp : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · have hn : ¬∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
      obtain ⟨i, _, rfl⟩ := hp
      rintro ⟨j, _, he⟩
      exact neg_simpleRoot_ne_simpleRoot j i he.symm
    simp [hp, hn, hu, y]
  · by_cases hn : ∃ i, χ.colour i = true ∧ a = -simpleRoot i <;> simp [hp, hn, hu, y]

lemma fx_S [Finite W] (hir : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (u : W) :
    negPt (Sx (chiBar χ) ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a)⟩) =
      SRx χ (negPt ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a)⟩) := by
  let c := χ.prod true * χ.prod false
  have hv : -(F16.CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a)) =
      F16.CoxeterSystem.geometricRepresentation cs (u * c) (xv χ a) := by
    simp [xv_bar, c, rep_mul]
  rw [sx_model, show negPt ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a)⟩ =
      ⟨a, F16.CoxeterSystem.geometricRepresentation cs (u * c) (xv χ a)⟩ from congrArg (CPFVtx.mk a) hv,
    sr_model χ hir ha, ← hv]
  rw [F39.KindEquivSR.sphi_eq_tau, tau_bar]
  simp only [negPt, chiBar, Bool.not_eq_false']
  split_ifs <;> rfl

lemma admiss_neg [Finite W] (a : B →₀ ℝ) (u : W) :
    negPt ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a)⟩ =
      ⟨a, F16.CoxeterSystem.geometricRepresentation cs (u * (χ.prod true * χ.prod false)) (xv χ a)⟩ := by
  simp [negPt, xv_bar, rep_mul]

lemma fx_swap [Finite W] (F : Refl) (hir : IsIrreducible M) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) (u : W) :
    let x := CPFVtx.mk a (F16.CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a))
    negPt (Fx (chiBar χ) F x) = Fx χ (swapF F) (negPt x) := by
  cases F with
  | S => exact fx_S χ hir ha u
  | SR =>
    dsimp only [Fx, swapF]
    have hh := fx_S (chiBar χ) hir ha (u * (χ.prod true * χ.prod false))
    simp only [bar_bar] at hh
    rw [← admiss_neg χ] at hh
    simpa only [neg_negPt] using (congrArg negPt hh).symm

lemma colDiag_bar (D : Equiv.Perm B) (hd : TWM.IsColDiagInv cs χ D) :
    TWM.IsColDiagInv cs (chiBar χ) D :=
  ⟨hd.1, fun i => congrArg Bool.not (hd.2.1 i), hd.2.2⟩

lemma ktw_bar [Finite W] (F : Refl) (D : Equiv.Perm B) (v : W)
    (hir : IsIrreducible M) (hd : TWM.IsColDiagInv cs χ D) :
    (TWM.Ktw cs (chiBar χ) F v D).image (fun s => s.image atomNeg) = TWM.Ktw cs χ (swapF F) v D := by
  classical
  apply orbit_image (cpf_iff χ)
  intro s hs x hx
  obtain ⟨f, hf, u, hu⟩ := (CpfApi.mem_cpf_iff cs (chiBar χ) _).mp hs
  obtain ⟨a, ha, rfl⟩ := (hu x).mp hx
  have hroot := (CpfApi.mem_gammaC_iff _ _).mp hf |>.1 ha
  obtain ⟨u', hu'⟩ := diag_orbit (cs := cs) D hd.1 u
  let x := CPFVtx.mk a (F16.CoxeterSystem.geometricRepresentation cs u (xv (chiBar χ) a))
  have hpt : act cs v (F18.dact D x) =
      CPFVtx.mk (Finsupp.mapDomain D a)
        (F16.CoxeterSystem.geometricRepresentation cs (v * u') (xv (chiBar χ) (Finsupp.mapDomain D a))) := by
    simp [act, F18.dact, x, rep_mul, hu', diag_xv _ D (colDiag_bar χ D hd)]
  change negPt (Fx _ F (act cs v (F18.dact D x))) =
    Fx _ _ (act cs v (F18.dact D (negPt x)))
  rw [← diag_neg, ← rep_neg, hpt]
  exact fx_swap χ F hir (diag_mem D hd.1 hroot) _

lemma cval_bar [Finite W] (F : Refl) (D : Equiv.Perm B) (v : W)
    (hK : (TWM.Ktw cs (chiBar χ) F v D).image (fun s => s.image atomNeg) = TWM.Ktw cs χ (swapF F) v D) :
    cval cs (chiBar χ) F D v = cval cs χ (swapF F) D v := by
  have hd : cdim (TWM.Ktw cs (chiBar χ) F v D) = cdim (TWM.Ktw cs χ (swapF F) v D) := by
    rw [← hK]
    exact (cdim_image (atom_invol (B := B)).injective _).symm
  rw [cval, cval, hd, jSet_bar, swK_bar]

end CSAux

theorem unitProof_CS : TWC.CS := by
  intro B W _ M _ _ cs χ F D v hir hD
  have hK := CSAux.ktw_bar χ F D v hir hD
  exact ⟨hK, CSAux.jSet_bar χ F, CSAux.cval_bar χ F D v hK⟩

namespace SMEXTL

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Let P be a finite irreducible Coxeter system with a bicolouring, 0 a node of P whose complement Q is irreducible (with the induced matrix and colouring), F in {S, SR} the reflection that fixes the negative simple root -a_0 (node 0 white for F = S, black for F = SR), D+ a colour-keeping diagram involution of P (the identity allowed) with D+(0) = 0, and D its restriction to the nodes of Q. For every v in W(Q) there are w in W(P) and a vertex x of the cluster-parking complex of P with label -a_0 such that {x} is an atom of K_P(F, w D+) and the link of that atom in K_P(F, w D+) is isomorphic, as a simplicial complex, to K_Q(F, v D).
Library: CPF, K.
`FixesNeg` (the reflection F fixes the negative simple root of the node k: k is white for F = S and black for F = SR) and
`IsNodeDel` (the factor Q is the parabolic subsystem of P on the nodes other than o, with the induced matrix and colouring; e is
the inclusion of the nodes).
fidelity pending -/
def FixesNeg (P : CoxFactor) (F : F16.Refl) (k : P.B) : Prop :=
  P.chi.colour k = (match F with | F16.Refl.S => false | F16.Refl.SR => true)

/-- `Q` is the subsystem of `P` on the nodes other than `o`: `e` is injective with image the nodes other than `o`, and the matrix
and the colouring of `Q` are the induced ones. -/
def IsNodeDel (P Q : CoxFactor) (o : P.B) (e : Q.B → P.B) : Prop :=
  Function.Injective e ∧ (∀ k : P.B, (∃ i : Q.B, e i = k) ↔ k ≠ o) ∧ (∀ i j : Q.B, Q.M i j = P.M (e i) (e j)) ∧
    ∀ i : Q.B, Q.chi.colour i = P.chi.colour (e i)

def UNIT_EXTL : Prop :=
  ∀ (P Q : CoxFactor) (o : P.B) (e : Q.B → P.B) (F : F16.Refl) (δ' : Equiv.Perm P.B) (δ : Equiv.Perm Q.B),
    IsNodeDel P Q o e → FixesNeg P F o → IsColDiag P δ' → δ' * δ' = 1 → δ' o = o → (∀ i : Q.B, δ' (e i) = e (δ i)) →
    ∀ v : Q.G, ∃ (w : P.G) (x : CPFVtx P.B),
      x.root = -F16.simpleRoot o ∧
      ({(⟨{x}⟩ : AtomOf (CPFVtx P.B))} : Finset (AtomOf (CPFVtx P.B))) ∈ piece P (some F) w δ' ∧
      F16.SimpIso (F1.link (piece P (some F) w δ') {(⟨{x}⟩ : AtomOf (CPFVtx P.B))}) (piece Q (some F) v δ)

end SMEXTL

namespace HXEXTLAux

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem fixed_atom {V : Type} [LinearOrder V] (X : Finset (Finset V)) (T : V → V)
    (x : V) (hx : {x} ∈ X) (hfix : T x = x) :
    ({⟨{x}⟩} : Finset (AtomOf V)) ∈ orbitC X T := by
  classical
  have ha : {x} ∈ atoms X T := by
    apply F16.OrbitApi.mem_atoms_iff.mpr
    refine ⟨hx, Finset.singleton_nonempty x, by simp [hfix], ?_⟩
    intro s _ hs hne _
    exact (Finset.subset_singleton_iff.mp hs).resolve_left hne.ne_empty
  apply F16.OrbitApi.mem_orbitC_iff.mpr
  exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_map_of_mem (AtomOf.emb V) ha),
    by simpa only [Finset.singleton_biUnion] using hx⟩

private theorem maps_link {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (x : V) (hx : {x} ∈ X) (T : V → V) (hfix : T x = x)
    (hinj : Set.InjOn T ↑(verts X)) (hface : ∀ s ∈ X, s.image T ∈ X) :
    Set.MapsTo T ↑(verts (link X {x})) ↑(verts (link X {x})) := by
  classical
  intro y hy
  have hs := (F18.JoinApi.mem_verts_iff _ y).mp hy
  obtain ⟨hyX, hd, hu⟩ := (F1.Sphere.mem_link _ _ _).mp hs
  apply (F18.JoinApi.mem_verts_iff _ _).mpr
  apply (F1.Sphere.mem_link _ _ _).mpr
  refine ⟨by simpa using hface _ hyX, ?_, ?_⟩
  · apply Finset.disjoint_singleton_left.mpr
    intro heq
    have eq := (Finset.mem_singleton.mp heq).trans hfix.symm
    exact (Finset.disjoint_singleton_left.mp hd) (Finset.mem_singleton.mpr
      (hinj ((F18.JoinApi.mem_verts_iff _ _).mpr hyX) ((F18.JoinApi.mem_verts_iff _ _).mpr hx) eq))
  · simpa only [Finset.image_union, Finset.image_singleton, hfix] using hface _ hu

private noncomputable abbrev standard (P : CoxFactor) (o : P.B) : CPFVtx P.B :=
  ⟨-simpleRoot o, xv P.chi (-simpleRoot o)⟩

private abbrev reflOf (b : Bool) : F16.Refl := if b then .SR else .S

open Classical in
private theorem reflection_formula (P : CoxFactor) (b : Bool) (y : CPFVtx P.B)
    (hy : y ∈ verts (cpf P.cs P.chi)) :
    Fx P.chi (reflOf b) y = ⟨F49.tauC P.chi (!b) y.root,
      if ∃ i, P.chi.colour i = b ∧ y.root = -simpleRoot i then y.pt else -y.pt⟩ := by
  cases b with
  | false =>
    rw [show Fx P.chi (reflOf false) y = Sx P.chi y from rfl, F44.sx_eq P.cs P.chi y hy]
    apply F58.ProjApi.cpfvtx_eq
    · exact F44.Bridge.sphi_eq_tau P.cs P.chi y.root
    · by_cases hc : ∃ i, P.chi.colour i = false ∧ y.root = -simpleRoot i <;> simp [hc]
  | true =>
    have ha := ((singleton_mem_cpf P.cs P.chi y).mp ((F18.JoinApi.mem_verts_iff _ _).mp hy)).1
    rw [show Fx P.chi (reflOf true) y = SRx P.chi y from rfl,
      (F44.rx_eq P.cs P.chi (F44.levels_L1 P) y hy).2]
    apply F58.ProjApi.cpfvtx_eq
    · exact F44.Bridge.srphi_eq_tau P.cs P.chi ha
    · by_cases hc : ∃ i, P.chi.colour i = true ∧ y.root = -simpleRoot i <;> simp [hc]

private theorem negative_image_iff (P Q : CoxFactor) (o : P.B) (e : Q.B → P.B)
    (h : SMEXTL.IsNodeDel P Q o e) (pred : Bool → Prop) (a : Q.B →₀ ℝ) :
    (∃ i, pred (P.chi.colour i) ∧ Finsupp.mapDomain e a = -simpleRoot i) ↔
    ∃ j, pred (Q.chi.colour j) ∧ a = -simpleRoot j := by
  classical
  have hneg (j : Q.B) : Finsupp.mapDomain e (-simpleRoot j : Q.B →₀ ℝ) = -simpleRoot (e j) := by
    have hn := (Finsupp.lmapDomain ℝ ℝ e).map_neg (simpleRoot j)
    simpa only [Finsupp.lmapDomain_apply, simpleRoot, Finsupp.mapDomain_single] using hn
  constructor
  · rintro ⟨i, hcol, hi⟩
    by_cases hr : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hr
      exact ⟨j, (h.2.2.2 j) ▸ hcol, Finsupp.mapDomain_injective h.1 (hi.trans (hneg j).symm)⟩
    · have hz := Finsupp.mapDomain_of_notMem_range a i hr
      rw [hi] at hz
      simp [simpleRoot] at hz
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, by rwa [← h.2.2.2], hneg j⟩

private theorem psi_point (P Q : CoxFactor) (e : Q.B → P.B) (he : Function.Injective e)
    (hm : ∀ i j, Q.M i j = P.M (e i) (e j)) (I : Finset P.B) (b : Bool)
    (ω : Q.B → Q.B →₀ ℝ) (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M
      (simpleRoot j) (ω i) = if j = i then 1 else 0) (y : CPFVtx P.B) :
    (F58.psiJ0 P.cs e I b y).pt =
      ∑ i, F16.CoxeterMatrix.geometricForm P.M (simpleRoot (e i))
        (F16.CoxeterSystem.geometricRepresentation P.cs
          (if b then 1 else (I.toList.map P.cs.simple).prod) y.pt) • ω i := by
  classical
  apply F58.ProjApi.psi_pt P.cs e he I b
  intro k
  rw [map_sub, F49.BaseApi.form_mapDomain e hm]
  simp [map_sum, hω, Finset.sum_ite_eq, mul_ite]

private theorem psi_reflection (P Q : CoxFactor) (o : P.B) (e : Q.B → P.B)
    (h : SMEXTL.IsNodeDel P Q o e) (b : Bool) (y : CPFVtx P.B)
    (hy : y ∈ verts (cpf P.cs P.chi))
    (hy' : F58.psiJ0 P.cs e {o} b y ∈ verts (cpf Q.cs Q.chi))
    (hroot : Finsupp.mapDomain e (F58.psiJ0 P.cs e {o} b y).root = y.root)
    (hroot' : Finsupp.mapDomain e (F58.psiJ0 P.cs e {o} b (Fx P.chi (reflOf b) y)).root =
      (Fx P.chi (reflOf b) y).root) :
    F58.psiJ0 P.cs e {o} b (Fx P.chi (reflOf b) y) = Fx Q.chi (reflOf b) (F58.psiJ0 P.cs e {o} b y) := by
  classical
  let ψ := F58.psiJ0 P.cs e {o} b
  have hrange (k) : k ∉ ({o} : Finset P.B) ↔ ∃ i, e i = k := by
    simpa only [Finset.mem_singleton] using (h.2.1 k).symm
  have fp := reflection_formula P b y hy
  have fq := reflection_formula Q b (ψ y) hy'
  apply F58.ProjApi.cpfvtx_eq
  · rw [fq]
    ext k
    have hh := congrArg (fun a : P.B →₀ ℝ => a (e k)) hroot'
    rw [Finsupp.mapDomain_apply_of_injective h.1] at hh
    change _ = F49.tauC Q.chi (!b) (ψ y).root k
    refine hh.trans ?_
    rw [fp]
    change F49.tauC P.chi (!b) y.root (e k) = _
    rw [← hroot]
    exact F58.LinkJ0Api.tauC_mapDomain_apply_J0 P.cs P.chi {o} Q.cs Q.chi e h.1 hrange
      h.2.2.1 h.2.2.2 (!b) _ k
  · obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
    have hpt := psi_point P Q e h.1 h.2.2.1 {o} b ω hω
    have hcond : (∃ i, P.chi.colour i = b ∧ y.root = -simpleRoot i) ↔
        ∃ i, Q.chi.colour i = b ∧ (ψ y).root = -simpleRoot i := by
      conv_lhs => rw [← hroot]
      exact negative_image_iff P Q o e h (· = b) _
    rw [fq, hpt, fp]
    change _ = if ∃ i, Q.chi.colour i = b ∧ (ψ y).root = -simpleRoot i then (ψ y).pt else -(ψ y).pt
    by_cases hc : ∃ i, Q.chi.colour i = b ∧ (ψ y).root = -simpleRoot i
    · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
      exact (hpt y).symm
    · simp only [ite_eq_right hc, ite_eq_right (hcond.not.mpr hc)]
      rw [show (ψ y).pt = _ from hpt y]
      simp only [map_neg, neg_smul, Finset.sum_neg_distrib]

private theorem act_injective (P : CoxFactor) (w : P.G) : Function.Injective (act P.cs w) := by
  intro u t heq
  have hr := congrArg CPFVtx.root heq
  have hp := congrArg (fun y : CPFVtx P.B => F16.CoxeterSystem.geometricRepresentation P.cs w⁻¹ y.pt) heq
  apply F58.ProjApi.cpfvtx_eq
  · exact hr
  · simpa only [act, F16.Glue.geometricRepresentation_inv_apply_apply] using hp

private theorem transport_fixed {V V' : Type} [LinearOrder V] [LinearOrder V']
    (X : Finset (Finset V)) (Y : Finset (Finset V')) (x : V) (T : V → V) (T' : V' → V')
    (ψ : V → V') (hX : IsComplex X) (hY : IsComplex Y) (hx : {x} ∈ X)
    (ha : ({⟨{x}⟩} : Finset (AtomOf V)) ∈ orbitC X T)
    (hL : Set.MapsTo T ↑(verts (link X {x})) ↑(verts (link X {x})))
    (hb : Set.BijOn ψ ↑(verts (link X {x})) ↑(verts Y))
    (hf : ∀ s ⊆ verts (link X {x}), s ∈ link X {x} ↔ s.image ψ ∈ Y)
    (hc : ∀ y ∈ verts (link X {x}), ψ (T y) = T' (ψ y)) :
    SimpIso (link (orbitC X T) {⟨{x}⟩}) (orbitC Y T') := by
  classical
  rw [F43.link_orbitC X T hX _ ha, Finset.singleton_biUnion]
  exact F43.orbitC_transport (link X {x}) Y T T' ψ (F61.LinkTr.isComplex_link X hX {x} hx)
    hY hL hb hf hc

set_option maxHeartbeats 1600000 in
private theorem extension (P Q : CoxFactor) (o : P.B) (e : Q.B → P.B) (F : F16.Refl)
    (dP : Equiv.Perm P.B) (dQ : Equiv.Perm Q.B) (h : SMEXTL.IsNodeDel P Q o e)
    (hname : SMEXTL.FixesNeg P F o)
    (hd : IsColDiag P dP) (ho : dP o = o) (hdQ : ∀ i, dP (e i) = e (dQ i)) (v : Q.G) :
    ∃ (w : P.G) (x : CPFVtx P.B), x.root = -simpleRoot o ∧
      ({⟨{x}⟩} : Finset (AtomOf (CPFVtx P.B))) ∈ piece P (some F) w dP ∧
      SimpIso (link (piece P (some F) w dP) {⟨{x}⟩}) (piece Q (some F) v dQ) := by
  classical
  have hn : F = reflOf (P.chi.colour o) := by
    cases F <;> unfold SMEXTL.FixesNeg at hname <;> rw [hname] <;> rfl
  subst F
  let b := P.chi.colour o
  let F := reflOf b
  let I : Finset P.B := {o}
  let x := standard P o
  let X := cpf P.cs P.chi
  let L := link X {x}
  let ψ := F58.psiJ0 P.cs e I b
  have hI (i) (hi : i ∈ I) : P.chi.colour i = b := by
    rw [Finset.mem_singleton.mp hi]
  have hrange (k) : k ∉ I ↔ ∃ i, e i = k := by
    simpa only [I, Finset.mem_singleton] using (h.2.1 k).symm
  have him : I.image (standard P) = {x} := Finset.image_singleton _ _
  have hdI : I.image dP = I := by simp [I, ho]
  obtain ⟨ι, hι⟩ := F49.BaseApi.exists_lift P.cs Q.cs e h.2.2.1
  let z : P.G := if b then 1 else (I.toList.map P.cs.simple).prod
  let w := z * ι v * z⁻¹
  have hstab := (F58.BaseApi.stab_sigma_iff P.cs P.chi I b hI Q.cs e hrange ι hι w).mpr ⟨v, rfl⟩
  change (I.image (standard P)).image (act P.cs w) = I.image (standard P) at hstab
  rw [him, Finset.image_singleton, Finset.singleton_inj] at hstab
  have hσ := F58.delta_sigma P.cs P.chi I b hI
  have hF : Fx P.chi F x = x := hσ.1 P.irr o (Finset.mem_singleton_self _)
  have hdX : dact dP x = x :=
    (hσ.2 dP hd.1 hd.2 hdI).2 (fun i hi => by rwa [Finset.mem_singleton.mp hi]) o
      (Finset.mem_singleton_self _)
  have hx : {x} ∈ X := by
    rw [← him]
    exact F58.BaseApi.sigma_mem_cpf P.cs P.chi I
  have hT : pieceT P (some F) w dP x = x := by
    change Fx P.chi F (act P.cs w (dact dP x)) = x
    rw [hdX, hstab, hF]
  have ha := fixed_atom X (pieceT P (some F) w dP) x hx hT
  refine ⟨w, x, rfl, ha, ?_⟩
  have hX := cpf_isComplex P.cs P.chi
  have hiso := F58.psi_iso P.cs P.chi I b hI Q.cs Q.chi e h.1 hrange h.2.2.1 h.2.2.2
  have hbij : Set.BijOn ψ ↑(verts L) ↑(verts (cpf Q.cs Q.chi)) := by
    rw [show L = link X (I.image (standard P)) by rw [him]]
    exact hiso.1
  have hfaces : ∀ s ⊆ verts L, s ∈ L ↔ s.image ψ ∈ cpf Q.cs Q.chi := by
    rw [show L = link X (I.image (standard P)) by rw [him]]
    exact hiso.2.1
  have hroot : ∀ y ∈ verts L, Finsupp.mapDomain e (ψ y).root = y.root := by
    rw [show L = link X (I.image (standard P)) by rw [him]]
    exact hiso.2.2.1
  have hact : ∀ y ∈ verts L, ψ (act P.cs w y) = act Q.cs v (ψ y) := by
    rw [show L = link X (I.image (standard P)) by rw [him]]
    exact (F58.psi_equiv P.cs P.chi I b hI Q.cs Q.chi e h.1 hrange h.2.2.1 h.2.2.2 ι hι).2 v
  have hdiag : ∀ y ∈ verts L, ψ (dact dP y) = dact dQ (ψ y) := by
    rw [show L = link X (I.image (standard P)) by rw [him]]
    exact F58.psi_delta P.cs P.chi I b hI Q.cs Q.chi e h.1 hrange h.2.2.1 h.2.2.2
      dP hd.1 hd.2 hdI dQ (fun i => (hdQ i).symm)
  have stable (f : CPFVtx P.B → CPFVtx P.B) (hf : IsSimpAut X f) (hf' : f x = x) :
      Set.MapsTo f ↑(verts L) ↑(verts L) :=
    maps_link X x hx f hf' hf.1.injOn (isSimpAut_faces X f hX hf).1
  have dL := stable (dact dP) (F47.diag_cpf P.cs P.chi dP hd.1 hd.2).2.1 hdX
  have fL := stable (Fx P.chi F) (F44.jvtgt P F).1 hF
  have aL : Set.MapsTo (act P.cs w) ↑(verts L) ↑(verts L) := by
    exact maps_link X x hx _ hstab (act_injective P w).injOn (fun s hs => F16.act_mem_cpf P.cs P.chi s hs w)
  have hfx (y) (hy : y ∈ verts L) : ψ (Fx P.chi F y) = Fx Q.chi F (ψ y) :=
    psi_reflection P Q o e h b y (F65.LinkRevAux1.PLinkRev.verts_link_subset X {x} hy)
      (hbij.mapsTo hy) (hroot y hy) (hroot _ (fL hy))
  apply transport_fixed X (cpf Q.cs Q.chi) x (pieceT P (some F) w dP) (pieceT Q (some F) v dQ)
    ψ hX (cpf_isComplex Q.cs Q.chi) hx ha (fun _ hy => fL (aL (dL hy))) hbij hfaces
  intro y hy
  change ψ (Fx P.chi F (act P.cs w (dact dP y))) = Fx Q.chi F (act Q.cs v (dact dQ (ψ y)))
  rw [hfx _ (aL (dL hy)), hact _ (dL hy), hdiag _ hy]

end HXEXTLAux

theorem SMEXTL.unitProof_EXTL : SMEXTL.UNIT_EXTL := by
  intro P Q o e F dP dQ h hF hd _ ho hres v
  exact HXEXTLAux.extension P Q o e F dP dQ h hF hd ho hres v

namespace SMEXTD

open F1 F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- For every even n >= 4, every finite Coxeter system Q of type D_n with a bicolouring, and delta the diagram involution of Q that exchanges the two end nodes of the fork, there are a finite Coxeter system P of type D_(n+1) with a bicolouring, a node 0 of P whose complement is Q with the induced matrix and colouring, and a colour-keeping diagram involution delta' of P that fixes the node 0, restricts to delta, is not the identity and equals the opposition involution of P (w_0 s_i w_0 = s_(delta' i) for every node i, w_0 the longest element); the node 0 has the colour opposite to the colour of the two fork ends.
Library: CPF.
`dnEdge` (the edges of the diagram D_n on 0, ..., n-1: the path 0 - 1 - ... - (n-2) and the edge (n-3) - (n-1)), `IsDn` (a numbering
of the nodes under which the matrix is the one of D_n), `IsSwap` (the permutation exchanges the nodes n-2 and n-1 and fixes the others) and
`IsNodeDel` (the factor Q is the subsystem of P on the nodes other than o, with the induced matrix and colouring; e is the inclusion).
fidelity pending -/
def dnEdge (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 2 ≤ n) ∨ (j + 1 = i ∧ i + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (j + 3 = n ∧ i + 1 = n)

/-- `e` numbers the nodes of `Q` so that its matrix is the one of `D_n`: 3 on edges, 2 off edges (1 on the diagonal by definition). -/
def IsDn (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) : Prop :=
  ∀ i j : Q.B, i ≠ j → (dnEdge n (e i) (e j) → Q.M i j = 3) ∧ (¬ dnEdge n (e i) (e j) → Q.M i j = 2)

/-- `δ` exchanges the two fork ends `n - 2` and `n - 1` and fixes every other node. -/
def IsSwap (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i : Q.B, (e i : ℕ) + 2 = n → (e (δ i) : ℕ) + 1 = n) ∧ (∀ i : Q.B, (e i : ℕ) + 1 = n → (e (δ i) : ℕ) + 2 = n) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < n → δ i = i

/-- `Q` is the subsystem of `P` on the nodes other than `o`. -/
def IsNodeDel (P Q : CoxFactor) (o : P.B) (e : Q.B → P.B) : Prop :=
  Function.Injective e ∧ (∀ k : P.B, (∃ i : Q.B, e i = k) ↔ k ≠ o) ∧ (∀ i j : Q.B, Q.M i j = P.M (e i) (e j)) ∧
    ∀ i : Q.B, Q.chi.colour i = P.chi.colour (e i)

def UNIT_EXTD : Prop :=
  ∀ (n : ℕ), 4 ≤ n → n % 2 = 0 → ∀ (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B), IsDn n Q e → IsSwap n Q e δ →
    ∃ (P : CoxFactor) (e' : P.B ≃ Fin (n + 1)) (o : P.B) (inc : Q.B → P.B) (δ' : Equiv.Perm P.B),
      IsDn (n + 1) P e' ∧ IsNodeDel P Q o inc ∧ IsColDiag P δ' ∧ δ' * δ' = 1 ∧ δ' o = o ∧ (∀ i : Q.B, δ' (inc i) = inc (δ i)) ∧
      δ' ≠ 1 ∧ (∀ i : P.B, δ' i = F16.opp P.cs Set.univ i) ∧
      ∀ i : Q.B, (e i : ℕ) + 1 = n → P.chi.colour o = !Q.chi.colour i

end SMEXTD

namespace HXEXTDAux

namespace DnKit

open scoped BigOperators

/-! ## 1. Signed permutations -/

/-- A signed permutation of `Fin n`: `w e_i = (-1)^(sgn i) e_(perm i)`. -/
@[ext]
structure SPerm (n : ℕ) where
  /-- the underlying permutation `π` -/
  perm : Equiv.Perm (Fin n)
  /-- `sgn i = true` iff `w e_i = - e_(π i)` -/
  sgn : Fin n → Bool

namespace SPerm

variable {n : ℕ}

instance : DecidableEq (SPerm n) := fun a b =>
  decidable_of_iff (a.perm = b.perm ∧ a.sgn = b.sgn)
    ⟨fun h => SPerm.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `SPerm n` is in bijection with pairs (permutation, sign vector). -/
def equivProd : SPerm n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) where
  toFun w := (w.perm, w.sgn)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SPerm n) := Fintype.ofEquiv _ equivProd.symm

instance : Mul (SPerm n) := ⟨fun a b => ⟨b.perm.trans a.perm, fun i => xor (b.sgn i) (a.sgn (b.perm i))⟩⟩
instance : One (SPerm n) := ⟨⟨1, fun _ => false⟩⟩
instance : Inv (SPerm n) := ⟨fun a => ⟨a.perm.symm, fun i => a.sgn (a.perm.symm i)⟩⟩

@[simp] lemma mul_perm (a b : SPerm n) : (a * b).perm = b.perm.trans a.perm := rfl
@[simp] lemma mul_sgn (a b : SPerm n) (i : Fin n) : (a * b).sgn i = xor (b.sgn i) (a.sgn (b.perm i)) := rfl
@[simp] lemma one_perm : (1 : SPerm n).perm = 1 := rfl
@[simp] lemma one_sgn (i : Fin n) : (1 : SPerm n).sgn i = false := rfl
@[simp] lemma inv_perm (a : SPerm n) : a⁻¹.perm = a.perm.symm := rfl
@[simp] lemma inv_sgn (a : SPerm n) (i : Fin n) : a⁻¹.sgn i = a.sgn (a.perm.symm i) := rfl

instance : Group (SPerm n) where
  mul_assoc a b c := by
    ext i
    · simp
    · simp
  one_mul a := by
    ext i
    · simp
    · simp
  mul_one a := by
    ext i
    · simp
    · simp
  inv_mul_cancel a := by
    ext i
    · simp
    · simp

/-- The action on vectors: `(w x)_j = (-1)^(σ(π⁻¹ j)) x_(π⁻¹ j)`, i.e. `w e_i = (-1)^(σ i) e_(π i)`. -/
def act {R : Type*} [Ring R] (w : SPerm n) (x : Fin n → R) : Fin n → R :=
  fun j => (if w.sgn (w.perm.symm j) then -1 else 1) * x (w.perm.symm j)

lemma act_mul {R : Type*} [Ring R] (a b : SPerm n) (x : Fin n → R) : act (a * b) x = act a (act b x) := by
  funext j
  simp only [act, mul_perm, mul_sgn, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  cases h1 : b.sgn (b.perm.symm (a.perm.symm j)) <;> cases h2 : a.sgn (a.perm.symm j) <;> simp

lemma act_one {R : Type*} [Ring R] (x : Fin n → R) : act (1 : SPerm n) x = x := by
  funext j
  simp [act]
  rfl

/-- The parity of the number of sign changes. -/
def parity (w : SPerm n) : ZMod 2 := ∑ i, if w.sgn i then 1 else 0

lemma ind_xor (p q : Bool) :
    (if xor p q then (1 : ZMod 2) else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  cases p <;> cases q <;> decide

lemma parity_mul (a b : SPerm n) : parity (a * b) = parity a + parity b := by
  simp only [parity, mul_sgn, ind_xor, Finset.sum_add_distrib]
  rw [Equiv.sum_comp b.perm (fun i => if a.sgn i then (1 : ZMod 2) else 0), add_comm]

lemma parity_one : parity (1 : SPerm n) = 0 := by
  simp [parity]

/-- The parity as a homomorphism to `Multiplicative (ZMod 2)`. -/
def parityHom : SPerm n →* Multiplicative (ZMod 2) where
  toFun w := Multiplicative.ofAdd (parity w)
  map_one' := by
    show Multiplicative.ofAdd (parity (1 : SPerm n)) = 1
    rw [parity_one]; rfl
  map_mul' a b := by
    show Multiplicative.ofAdd (parity (a * b)) = Multiplicative.ofAdd (parity a) * Multiplicative.ofAdd (parity b)
    rw [parity_mul]; rfl

end SPerm

open SPerm

/-- `W(D_n)`: the signed permutations with an even number of sign changes. -/
def WD (n : ℕ) : Subgroup (SPerm n) := (parityHom (n := n)).ker

lemma mem_WD {n : ℕ} (w : SPerm n) : w ∈ WD n ↔ parity w = 0 := by
  simp only [WD, MonoidHom.mem_ker]
  exact ofAdd_eq_one

instance {n : ℕ} : DecidablePred (· ∈ WD n) := fun w => decidable_of_iff _ (mem_WD w).symm

/-! ## 2. Simple reflections -/

/-- The transposition `e_a ↔ e_b` (the reflection in `e_a - e_b` when `a ≠ b`). -/
def tr {n : ℕ} (a b : Fin n) : SPerm n := ⟨Equiv.swap a b, fun _ => false⟩

/-- `e_a ↦ -e_b`, `e_b ↦ -e_a` (the reflection in `e_a + e_b` when `a ≠ b`). -/
def fk {n : ℕ} (a b : Fin n) : SPerm n := ⟨Equiv.swap a b, fun k => decide (k = a) || decide (k = b)⟩

/-- The simple reflection of node `i` (0-based): `e_i - e_(i+1)` for a chain node `i + 1 < n`, `e_(n-2) + e_(n-1)` for the
fork node `i = n - 1`. -/
def s {n : ℕ} (i : Fin n) : SPerm n :=
  if h : i.val + 1 < n then tr i ⟨i.val + 1, h⟩
  else fk ⟨n - 2, by have := i.isLt; omega⟩ ⟨n - 1, by have := i.isLt; omega⟩

/-- The simple reflection `s_i` with the text's 1-based node name `i ∈ [1, n]` (`1` outside that range). -/
def sN (n i : ℕ) : SPerm n := if h : 1 ≤ i ∧ i ≤ n then s ⟨i - 1, by omega⟩ else 1

lemma tr_mem_WD {n : ℕ} (a b : Fin n) : tr a b ∈ WD n := by
  rw [mem_WD]; simp [parity, tr]

lemma fk_mem_WD {n : ℕ} (a b : Fin n) (hab : a ≠ b) : fk a b ∈ WD n := by
  rw [mem_WD]
  show (∑ k : Fin n, if (decide (k = a) || decide (k = b)) = true then (1 : ZMod 2) else 0) = 0
  have h : ∀ k : Fin n, (if (decide (k = a) || decide (k = b)) = true then (1 : ZMod 2) else 0) =
      (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
    intro k
    by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  decide

lemma s_mem_WD {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : s i ∈ WD n := by
  unfold s
  split_ifs with h
  · exact tr_mem_WD _ _
  · exact fk_mem_WD _ _ (Fin.ne_of_val_ne (by show n - 2 ≠ n - 1; omega))

section generic

variable {n : ℕ}

lemma tt1 (a b : Fin n) : (tr a b * tr a b) ^ 1 = 1 := by
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, Equiv.swap_apply_def]
  · simp [tr]

lemma ff1 (a b : Fin n) : (fk a b * fk a b) ^ 1 = 1 := by
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [fk, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [fk, Equiv.swap_apply_def]

lemma tt3 (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (tr a b * tr b' c) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, pow_succ, Equiv.swap_apply_def]
  · simp [tr, pow_succ]

lemma tt3r (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (tr b' c * tr a b) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, pow_succ, Equiv.swap_apply_def]
  · simp [tr, pow_succ]

lemma tf3 (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (tr a b * fk b' c) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

lemma ft3 (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (fk b' c * tr a b) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

/-- Disjoint supports, `x, y ∈ {tr, fk}`: the four distinctness facts between `{a, b}` and `{c, d}`. -/
lemma tt2 (a b c d : Fin n) (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) (h3 : b.val ≠ c.val) (h4 : b.val ≠ d.val) :
    (tr a b * tr c d) ^ 2 = 1 := by
  have hac : a ≠ c := Fin.ne_of_val_ne h1
  have had : a ≠ d := Fin.ne_of_val_ne h2
  have hbc : b ≠ c := Fin.ne_of_val_ne h3
  have hbd : b ≠ d := Fin.ne_of_val_ne h4
  have := hac.symm; have := had.symm; have := hbc.symm; have := hbd.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, pow_succ, Equiv.swap_apply_def]
  · simp [tr, pow_succ]

lemma tf2 (a b c d : Fin n) (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) (h3 : b.val ≠ c.val) (h4 : b.val ≠ d.val) :
    (tr a b * fk c d) ^ 2 = 1 := by
  have hac : a ≠ c := Fin.ne_of_val_ne h1
  have had : a ≠ d := Fin.ne_of_val_ne h2
  have hbc : b ≠ c := Fin.ne_of_val_ne h3
  have hbd : b ≠ d := Fin.ne_of_val_ne h4
  have := hac.symm; have := had.symm; have := hbc.symm; have := hbd.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

lemma ft2 (a b c d : Fin n) (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) (h3 : b.val ≠ c.val) (h4 : b.val ≠ d.val) :
    (fk c d * tr a b) ^ 2 = 1 := by
  have hac : a ≠ c := Fin.ne_of_val_ne h1
  have had : a ≠ d := Fin.ne_of_val_ne h2
  have hbc : b ≠ c := Fin.ne_of_val_ne h3
  have hbd : b ≠ d := Fin.ne_of_val_ne h4
  have := hac.symm; have := had.symm; have := hbc.symm; have := hbd.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

/-- Same support: `t(a,b) f(a,b) = f(a,b) t(a,b)` is the double sign flip, an involution. -/
lemma tf2s (a b a' b' : Fin n) (ha : a.val = a'.val) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) :
    (tr a b * fk a' b') ^ 2 = 1 := by
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hba := hab.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

lemma ft2s (a b a' b' : Fin n) (ha : a.val = a'.val) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) :
    (fk a' b' * tr a b) ^ 2 = 1 := by
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hba := hab.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

end generic

/-- Adjacency in the D_n diagram on the 0-based nodes: the chain `0 - 1 - ... - (n-2)` and the fork edge `{n-3, n-1}`. -/
def adj (n : ℕ) (i j : Fin n) : Prop :=
  ((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ i.val + 1 < n ∧ j.val + 1 < n) ∨
  (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)

instance (n : ℕ) : DecidableRel (adj n) := fun i j => by unfold adj; infer_instance

lemma adj_comm {n : ℕ} (i j : Fin n) : adj n i j ↔ adj n j i := by
  unfold adj; constructor <;> intro h <;> omega

/-- The Coxeter matrix of `D_n` on the 0-based nodes: `1` on the diagonal, `3` on an edge, `2` otherwise. -/
def dM (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if i = j then 1 else if adj n i j then 3 else 2

/-- The Coxeter matrix of `D_n` (our own; Mathlib's `CoxeterMatrix.D` at this pin is a different matrix). -/
def coxD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := dM n
  isSymm := Matrix.IsSymm.ext fun i j => by
    simp only [dM, Matrix.of_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp only [adj_comm j i]
  diagonal i := by simp [dM]
  off_diagonal i j h := by
    simp only [dM, Matrix.of_apply, if_neg h]
    split_ifs <;> decide

/-- The Coxeter relations of `D_n` hold for the simple reflections: `(s_i s_j)^(m_ij) = 1` for all nodes `i, j`. -/
theorem s_rel {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) : (s i * s j) ^ (dM n i j) = 1 := by
  have hi := i.isLt; have hj := j.isLt
  simp only [dM, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    unfold s
    split_ifs
    · exact tt1 _ _
    · exact ff1 _ _
  rw [if_neg hij]
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases ha : adj n i j
  · rw [if_pos ha]
    unfold adj at ha
    unfold s
    split_ifs with h1 h2 h2
    · rcases Nat.lt_or_gt_of_ne hij' with hlt | hlt
      · exact tt3 _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
      · exact tt3r _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
    · exact tf3 _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
    · exact ft3 _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
    · omega
  · rw [if_neg ha]
    unfold adj at ha
    unfold s
    split_ifs with h1 h2 h2
    · exact tt2 _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
    · by_cases he : i.val + 2 = n
      · exact tf2s _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
      · exact tf2 _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
    · by_cases he : j.val + 2 = n
      · exact ft2s _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
      · exact ft2 _ _ _ _ (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega) (by (try simp only [Fin.val_mk] at *) <;> omega)
    · omega

/-- The simple reflections, as elements of `W(D_n)`. -/
def sD {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : WD n := ⟨s i, s_mem_WD hn i⟩

/-- Mathlib's liftability: the simple reflections satisfy the relations of `coxD n` in `W(D_n)`. -/
theorem sD_liftable {n : ℕ} (hn : 2 ≤ n) : (coxD n).IsLiftable (sD hn) := fun i j => by
  have h : (s i * s j) ^ ((coxD n).M i j) = 1 := s_rel hn i j
  apply Subtype.ext
  simpa [sD] using h

/-- The homomorphism from the abstract Coxeter group of type `D_n` onto the generated subgroup of `W(D_n)`, sending the
generator of node `i` to `s i`. -/
def coxLift {n : ℕ} (hn : 2 ≤ n) : (coxD n).Group →* WD n :=
  (coxD n).toCoxeterSystem.lift ⟨sD hn, sD_liftable hn⟩

lemma coxLift_simple {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    coxLift hn ((coxD n).toCoxeterSystem.simple i) = sD hn i :=
  (coxD n).toCoxeterSystem.lift_apply_simple (sD_liftable hn) i

/-! ## 5. Length: the inversion count, word length, right weak order -/

section length

variable {n : ℕ}

/-- `e_k` as an integer vector. -/
def eZ (k : Fin n) : Fin n → ℤ := Pi.single k 1

/-- The positive roots of `D_n`: `e_i - e_j` and `e_i + e_j`, `i < j` (0-based coordinates). -/
def posRootsZ (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).biUnion
    (fun p => {eZ p.1 - eZ p.2, eZ p.1 + eZ p.2})

/-- A nonzero integer vector is negative when its first nonzero coordinate is negative (the order in which `e_i - e_j`,
`e_i + e_j`, `i < j`, are the positive roots). -/
def IsNegZ (v : Fin n → ℤ) : Prop := ∃ k, v k < 0 ∧ ∀ l, l < k → v l = 0

instance (v : Fin n → ℤ) : Decidable (IsNegZ v) := by unfold IsNegZ; infer_instance

/-- the number of positive roots `β` with `w β` negative
(Humphreys 1.7: `ℓ(w) = n(w)`). -/
def invD (w : SPerm n) : ℕ := ((posRootsZ n).filter (fun β => IsNegZ (act w β))).card

/-- The same count by the pair formula (`w e_i = ε_i e_(π i)`): pairs `i < j` with `w (e_i - e_j) < 0`, plus pairs with
`w (e_i + e_j) < 0`. -/
def invPairs (w : SPerm n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧
      ((w.perm p.1 < w.perm p.2 ∧ w.sgn p.1 = true) ∨ (w.perm p.2 < w.perm p.1 ∧ w.sgn p.2 = false)))).card +
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧
      ((w.perm p.1 < w.perm p.2 ∧ w.sgn p.1 = true) ∨ (w.perm p.2 < w.perm p.1 ∧ w.sgn p.2 = true)))).card

/-- The product of a word in the simple reflections (nodes 0-based). -/
def wordProd (l : List (Fin n)) : SPerm n := (l.map s).prod

/-- Word length: the least length of a word in the simple reflections with product `w` (`0` if none). -/
noncomputable def wordLen (w : SPerm n) : ℕ := sInf {k | ∃ l : List (Fin n), l.length = k ∧ wordProd l = w}

/-- The length statement at one `n`: every `w ∈ W(D_n)` is the product of a word of length `invD w` in the simple
reflections, and every word with product `w` has length at least `invD w`. -/
def LENGTH_EQ_AT (n : ℕ) : Prop :=
  ∀ w : SPerm n, w ∈ WD n →
    (∃ l : List (Fin n), l.length = invD w ∧ wordProd l = w) ∧
      ∀ l : List (Fin n), wordProd l = w → invD w ≤ l.length

/-- The length statement for every `n ≥ 2` (Humphreys 1.7, Björner-Brenti 8.2.1); -/
def LENGTH_EQ : Prop := ∀ n : ℕ, 2 ≤ n → LENGTH_EQ_AT n

theorem wordLen_eq_invD (H : LENGTH_EQ) (hn : 2 ≤ n) (w : SPerm n) (hw : w ∈ WD n) : wordLen w = invD w := by
  obtain ⟨⟨l, hl, hp⟩, hmin⟩ := H n hn w hw
  apply le_antisymm
  · exact Nat.sInf_le ⟨l, hl, hp⟩
  · have hne : ({k | ∃ l : List (Fin n), l.length = k ∧ wordProd l = w} : Set ℕ).Nonempty := ⟨_, l, hl, hp⟩
    obtain ⟨l', hl', hp'⟩ := Nat.sInf_mem hne
    rw [wordLen, ← hl']
    exact hmin l' hp'

lemma wordProd_append_single (l : List (Fin n)) (i : Fin n) : wordProd (l ++ [i]) = wordProd l * s i := by
  simp [wordProd]

lemma s_mul_self (hn : 2 ≤ n) (i : Fin n) : s i * s i = 1 := by
  have h := s_rel hn i i
  simp only [dM, Matrix.of_apply, eq_self_iff_true, ↓reduceIte, pow_one] at h
  exact h

/-- the length statement at `n` follows from (a) `invD (w s_i) = invD w ± 1`, (b) every `w ≠ 1` of `W(D_n)` has a
right descent, (c) `invD 1 = 0`. -/
theorem length_of_local (hn : 2 ≤ n)
    (ha : ∀ (w : SPerm n) (i : Fin n), invD (w * s i) + 1 = invD w ∨ invD w + 1 = invD (w * s i))
    (hb : ∀ w : SPerm n, w ∈ WD n → w ≠ 1 → ∃ i, invD (w * s i) < invD w)
    (hc : invD (1 : SPerm n) = 0) : LENGTH_EQ_AT n := by
  have upper : ∀ l : List (Fin n), invD (wordProd l) ≤ l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [wordProd, hc]
    | append_singleton l i ih =>
      rw [wordProd_append_single, List.length_append, List.length_singleton]
      rcases ha (wordProd l) i with h | h <;> omega
  have exist : ∀ k : ℕ, ∀ w : SPerm n, w ∈ WD n → invD w = k →
      ∃ l : List (Fin n), l.length = invD w ∧ wordProd l = w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hw hk
      by_cases h1 : w = 1
      · subst h1
        exact ⟨[], by simp [hc], by simp [wordProd]⟩
      · obtain ⟨i, hi⟩ := hb w hw h1
        have hlt : invD (w * s i) + 1 = invD w := by rcases ha w i with h | h <;> omega
        have hws : w * s i ∈ WD n := (WD n).mul_mem hw (s_mem_WD hn i)
        obtain ⟨l, hl, hp⟩ := ih (invD (w * s i)) (by omega) (w * s i) hws rfl
        refine ⟨l ++ [i], ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, hl]
          omega
        · rw [wordProd_append_single, hp, mul_assoc, s_mul_self hn, mul_one]
  intro w hw
  refine ⟨exist _ w hw rfl, fun l hl => ?_⟩
  rw [← hl]
  exact upper l

section lengthproof

open SPerm

lemma act_add (w : SPerm n) (x y : Fin n → ℤ) : act w (x + y) = act w x + act w y := by
  funext j; simp only [act, Pi.add_apply]; ring

lemma act_sub (w : SPerm n) (x y : Fin n → ℤ) : act w (x - y) = act w x - act w y := by
  funext j; simp only [act, Pi.sub_apply]; ring

lemma act_neg (w : SPerm n) (x : Fin n → ℤ) : act w (-x) = -act w x := by
  funext j; simp only [act, Pi.neg_apply]; ring

lemma act_zero (w : SPerm n) : act w (0 : Fin n → ℤ) = 0 := by
  funext j; simp [act]

lemma eZ_apply (k j : Fin n) : eZ k j = if j = k then 1 else 0 := by
  simp [eZ, Pi.single_apply]

lemma act_tr_eZ (a b k : Fin n) : act (tr a b) (eZ k) = eZ (Equiv.swap a b k) := by
  funext j
  by_cases hab : a = b
  · subst hab
    by_cases hja : j = a <;> by_cases hka : k = a <;> simp_all [act, tr, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all
  · have hba := Ne.symm hab
    by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hka : k = a <;> by_cases hkb : k = b <;>
      simp_all [act, tr, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all

lemma act_fk_eZ (a b k : Fin n) :
    act (fk a b) (eZ k) = if k = a ∨ k = b then -eZ (Equiv.swap a b k) else eZ k := by
  funext j
  by_cases hab : a = b
  · subst hab
    by_cases hja : j = a <;> by_cases hka : k = a <;> simp_all [act, fk, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all
  · have hba := Ne.symm hab
    by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hka : k = a <;> by_cases hkb : k = b <;>
      simp_all [act, fk, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all

lemma not_neg_of_first_pos (v : Fin n → ℤ) (k : Fin n) (hk : 0 < v k) (hlt : ∀ l, l < k → v l = 0) :
    ¬ IsNegZ v := by
  rintro ⟨m, hm, hm'⟩
  rcases lt_trichotomy m k with h | h | h
  · rw [hlt m h] at hm; omega
  · subst h; omega
  · rw [hm' k h] at hk; omega

/-- For a nonzero vector exactly one of `v`, `-v` is negative. -/
lemma neg_iff (v : Fin n → ℤ) (hv : v ≠ 0) : IsNegZ (-v) ↔ ¬ IsNegZ v := by
  have hS : (Finset.univ.filter (fun k => v k ≠ 0)).Nonempty := by
    by_contra h
    apply hv
    funext k
    by_contra hk
    exact h ⟨k, by simpa using hk⟩
  obtain ⟨k, hkS, hkmin⟩ : ∃ k ∈ Finset.univ.filter (fun k => v k ≠ 0),
      ∀ l ∈ Finset.univ.filter (fun k => v k ≠ 0), k ≤ l :=
    ⟨_, Finset.min'_mem _ hS, fun l hl => Finset.min'_le _ l hl⟩
  have hk : v k ≠ 0 := by simpa using hkS
  have hlt : ∀ l, l < k → v l = 0 := by
    intro l hl
    by_contra h
    exact absurd (hkmin l (by simp [h])) (not_le.mpr hl)
  rcases lt_or_gt_of_ne hk with h | h
  · constructor
    · intro h1
      exact absurd h1 (not_neg_of_first_pos (-v) k (by simp only [Pi.neg_apply]; omega)
        (fun l hl => by simp [hlt l hl]))
    · intro h2
      exact absurd ⟨k, h, hlt⟩ h2
  · constructor
    · intro _
      exact not_neg_of_first_pos v k h hlt
    · intro _
      exact ⟨k, by simp only [Pi.neg_apply]; omega, fun l hl => by simp [hlt l hl]⟩

lemma mem_posRootsZ (v : Fin n → ℤ) :
    v ∈ posRootsZ n ↔ ∃ p q : Fin n, p < q ∧ (v = eZ p - eZ q ∨ v = eZ p + eZ q) := by
  unfold posRootsZ
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]

lemma posRoot_not_neg (v : Fin n → ℤ) (hv : v ∈ posRootsZ n) : ¬ IsNegZ v := by
  obtain ⟨p, q, hpq, h | h⟩ := (mem_posRootsZ v).1 hv <;> subst h <;>
    exact not_neg_of_first_pos _ p (by simp [eZ_apply, hpq.ne])
      (fun l hl => by simp [eZ_apply, hl.ne, (hl.trans hpq).ne])

lemma posRoot_ne_zero (v : Fin n → ℤ) (hv : v ∈ posRootsZ n) : v ≠ 0 := by
  obtain ⟨p, q, hpq, h | h⟩ := (mem_posRootsZ v).1 hv <;> subst h <;> intro h0 <;>
    have := congrFun h0 p <;> simp [eZ_apply, hpq.ne] at this

/-- (c): `invD 1 = 0`. -/
theorem invD_one : invD (1 : SPerm n) = 0 := by
  unfold invD
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β hβ
  rw [act_one]
  exact posRoot_not_neg β hβ

/-- The simple root of node `i` (0-based) as an integer vector. -/
def rootZ (i : Fin n) : Fin n → ℤ :=
  if h : i.val + 1 < n then eZ i - eZ ⟨i.val + 1, h⟩
  else eZ ⟨n - 2, by have := i.isLt; omega⟩ + eZ ⟨n - 1, by have := i.isLt; omega⟩

lemma swap_lt (a b p q : Fin n) (hab : b.val = a.val + 1) (hpq : p < q) (hne : ¬ (p = a ∧ q = b)) :
    Equiv.swap a b p < Equiv.swap a b q := by
  rw [Fin.lt_iff_val_lt_val] at hpq ⊢
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

lemma rootZ_mem (hn : 2 ≤ n) (i : Fin n) : rootZ i ∈ posRootsZ n := by
  rw [mem_posRootsZ]
  unfold rootZ
  split_ifs with h
  · exact ⟨i, ⟨i.val + 1, h⟩, by rw [Fin.lt_iff_val_lt_val]; simp, Or.inl rfl⟩
  · exact ⟨⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, by rw [Fin.lt_iff_val_lt_val]; simp; omega, Or.inr rfl⟩

lemma act_s_rootZ (hn : 2 ≤ n) (i : Fin n) : act (s i) (rootZ i) = -rootZ i := by
  unfold s rootZ
  split_ifs with h
  · rw [act_sub, act_tr_eZ, act_tr_eZ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    abel
  · rw [act_add, act_fk_eZ, act_fk_eZ, if_pos (Or.inl rfl), if_pos (Or.inr rfl), Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    abel

lemma tr_mem (a b : Fin n) (hab : b.val = a.val + 1) (β : Fin n → ℤ) (hβ : β ∈ posRootsZ n)
    (hne : β ≠ eZ a - eZ b) : act (tr a b) β ∈ posRootsZ n := by
  obtain ⟨p, q, hpq, hpm⟩ := (mem_posRootsZ β).1 hβ
  rw [mem_posRootsZ]
  by_cases hc : p = a ∧ q = b
  · obtain ⟨hpa, hqb⟩ := hc
    rw [hpa, hqb] at hpm
    rw [hpa, hqb] at hpq
    rcases hpm with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨a, b, hpq, Or.inr ?_⟩
      rw [act_add, act_tr_eZ, act_tr_eZ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      abel
  · refine ⟨Equiv.swap a b p, Equiv.swap a b q, swap_lt a b p q hab hpq hc, ?_⟩
    rcases hpm with rfl | rfl
    · left; rw [act_sub, act_tr_eZ, act_tr_eZ]
    · right; rw [act_add, act_tr_eZ, act_tr_eZ]

lemma fk_mem (a b : Fin n) (ha : a.val + 2 = n) (hb : b.val + 1 = n) (β : Fin n → ℤ) (hβ : β ∈ posRootsZ n)
    (hne : β ≠ eZ a + eZ b) : act (fk a b) β ∈ posRootsZ n := by
  obtain ⟨p, q, hpq, hpm⟩ := (mem_posRootsZ β).1 hβ
  rw [mem_posRootsZ]
  have hpq' : p.val < q.val := hpq
  have hq := q.isLt
  by_cases hqa : q = a
  · rw [hqa] at hpm
    have hqa' : q.val = a.val := by rw [hqa]
    have hpa : ¬ (p = a ∨ p = b) := by simp only [Fin.ext_iff]; omega
    refine ⟨p, b, Fin.lt_def.2 (by omega), ?_⟩
    rcases hpm with rfl | rfl
    · right; rw [act_sub, act_fk_eZ, act_fk_eZ, if_neg hpa, if_pos (Or.inl rfl), Equiv.swap_apply_left]; abel
    · left; rw [act_add, act_fk_eZ, act_fk_eZ, if_neg hpa, if_pos (Or.inl rfl), Equiv.swap_apply_left]; abel
  by_cases hqb : q = b
  · rw [hqb] at hpm
    have hqb' : q.val = b.val := by rw [hqb]
    by_cases hpa : p = a
    · rw [hpa] at hpm
      rcases hpm with rfl | rfl
      · refine ⟨a, b, Fin.lt_def.2 (by omega), Or.inl ?_⟩
        rw [act_sub, act_fk_eZ, act_fk_eZ, if_pos (Or.inl rfl), if_pos (Or.inr rfl), Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        abel
      · exact absurd rfl hne
    · have hpa' : p.val ≠ a.val := fun h => hpa (Fin.ext h)
      have hpab : ¬ (p = a ∨ p = b) := by simp only [Fin.ext_iff]; omega
      refine ⟨p, a, Fin.lt_def.2 (by omega), ?_⟩
      rcases hpm with rfl | rfl
      · right; rw [act_sub, act_fk_eZ, act_fk_eZ, if_neg hpab, if_pos (Or.inr rfl), Equiv.swap_apply_right]; abel
      · left; rw [act_add, act_fk_eZ, act_fk_eZ, if_neg hpab, if_pos (Or.inr rfl), Equiv.swap_apply_right]; abel
  · have hqab : ¬ (q = a ∨ q = b) := by tauto
    have hqa' : q.val ≠ a.val := fun h => hqa (Fin.ext h)
    have hqb' : q.val ≠ b.val := fun h => hqb (Fin.ext h)
    have hpab : ¬ (p = a ∨ p = b) := by simp only [Fin.ext_iff]; omega
    refine ⟨p, q, hpq, ?_⟩
    rcases hpm with rfl | rfl
    · left; rw [act_sub, act_fk_eZ, act_fk_eZ, if_neg hpab, if_neg hqab]
    · right; rw [act_add, act_fk_eZ, act_fk_eZ, if_neg hpab, if_neg hqab]

lemma act_s_mem (hn : 2 ≤ n) (i : Fin n) (β : Fin n → ℤ) (hβ : β ∈ posRootsZ n) (hne : β ≠ rootZ i) :
    act (s i) β ∈ posRootsZ n := by
  unfold s
  unfold rootZ at hne
  split_ifs with h
  · rw [dif_pos h] at hne
    exact tr_mem _ _ rfl β hβ hne
  · rw [dif_neg h] at hne
    exact fk_mem _ _ (by simp only; omega) (by simp only; omega) β hβ hne

lemma act_s_invol (hn : 2 ≤ n) (i : Fin n) (x : Fin n → ℤ) : act (s i) (act (s i) x) = x := by
  rw [← act_mul, s_mul_self hn, act_one]

lemma rootZ_ne_zero (hn : 2 ≤ n) (i : Fin n) : rootZ i ≠ 0 := posRoot_ne_zero _ (rootZ_mem hn i)

lemma act_ne_zero (w : SPerm n) (x : Fin n → ℤ) (hx : x ≠ 0) : act w x ≠ 0 := by
  intro h
  apply hx
  have := congrArg (act w⁻¹) h
  rwa [← act_mul, inv_mul_cancel, act_one, act_zero] at this

/-- (a), with the side: `invD (w s_i) = invD w - 1` iff `w α_i` is negative, else `invD w + 1`. -/
theorem invD_mul_s_cases (hn : 2 ≤ n) (w : SPerm n) (i : Fin n) :
    (IsNegZ (act w (rootZ i)) ∧ invD (w * s i) + 1 = invD w) ∨
      (¬ IsNegZ (act w (rootZ i)) ∧ invD w + 1 = invD (w * s i)) := by
  have hα := rootZ_mem hn i
  have split : ∀ (P : (Fin n → ℤ) → Prop) [DecidablePred P],
      ((posRootsZ n).filter P).card = (((posRootsZ n).erase (rootZ i)).filter P).card + (if P (rootZ i) then 1 else 0) := by
    intro P _
    rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ hα, add_comm]
  have mid : (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w (act (s i) β)))).card =
      (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w β))).card := by
    refine Finset.card_bij' (fun β _ => act (s i) β) (fun β _ => act (s i) β) ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_erase] at hβ ⊢
      refine ⟨⟨?_, act_s_mem hn i β hβ.1.2 hβ.1.1⟩, hβ.2⟩
      intro heq
      have h2 := congrArg (act (s i)) heq
      rw [act_s_invol hn, act_s_rootZ hn] at h2
      have hneg : IsNegZ (-rootZ i) := (neg_iff _ (rootZ_ne_zero hn i)).2 (posRoot_not_neg _ hα)
      exact posRoot_not_neg β hβ.1.2 (h2 ▸ hneg)
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_erase] at hβ ⊢
      refine ⟨⟨?_, act_s_mem hn i β hβ.1.2 hβ.1.1⟩, by rw [act_s_invol hn]; exact hβ.2⟩
      intro heq
      have h2 := congrArg (act (s i)) heq
      rw [act_s_invol hn, act_s_rootZ hn] at h2
      have hneg : IsNegZ (-rootZ i) := (neg_iff _ (rootZ_ne_zero hn i)).2 (posRoot_not_neg _ hα)
      exact posRoot_not_neg β hβ.1.2 (h2 ▸ hneg)
    · intro β _; exact act_s_invol hn i β
    · intro β _; exact act_s_invol hn i β
  have e1 : invD (w * s i) = (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w β))).card +
      (if IsNegZ (act w (act (s i) (rootZ i))) then 1 else 0) := by
    unfold invD
    simp only [act_mul]
    rw [split, mid]
  have e2 : invD w = (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w β))).card +
      (if IsNegZ (act w (rootZ i)) then 1 else 0) := by
    unfold invD
    rw [split]
  have key : IsNegZ (act w (act (s i) (rootZ i))) ↔ ¬ IsNegZ (act w (rootZ i)) := by
    rw [act_s_rootZ hn, act_neg]
    exact neg_iff _ (act_ne_zero w _ (rootZ_ne_zero hn i))
  by_cases h : IsNegZ (act w (rootZ i))
  · have h' : ¬ IsNegZ (act w (act (s i) (rootZ i))) := fun h2 => (key.1 h2) h
    rw [e1, e2, if_pos h, if_neg h']
    left; exact ⟨h, by omega⟩
  · have h' : IsNegZ (act w (act (s i) (rootZ i))) := key.2 h
    rw [e1, e2, if_pos h', if_neg h]
    right; exact ⟨h, by omega⟩

/-- (a): `invD (w s_i) = invD w ± 1` for every signed permutation `w` and node `i`. -/
theorem invD_mul_s (hn : 2 ≤ n) (w : SPerm n) (i : Fin n) :
    invD (w * s i) + 1 = invD w ∨ invD w + 1 = invD (w * s i) := by
  rcases invD_mul_s_cases hn w i with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- (a) and (c) give the lower bound for every `n`: every word with product `w` has length at least `invD w`. -/
theorem invD_le_length (hn : 2 ≤ n) (l : List (Fin n)) : invD (wordProd l) ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [wordProd, invD_one]
  | append_singleton l i ih =>
    rw [wordProd_append_single, List.length_append, List.length_singleton]
    rcases invD_mul_s hn (wordProd l) i with h | h <;> omega

lemma act_eZ (w : SPerm n) (k : Fin n) :
    act w (eZ k) = if w.sgn k then -eZ (w.perm k) else eZ (w.perm k) := by
  funext j
  by_cases hj : j = w.perm k
  · subst hj
    cases h : w.sgn k <;> simp [act, eZ_apply, h]
  · have hj' : w.perm.symm j ≠ k := fun h => hj (by rw [← h]; simp)
    cases h : w.sgn k <;> simp [act, eZ_apply, h, hj, hj']

/-- `π k` for a negative sign, `2n - 1 - π k` for a positive sign. -/
def key (w : SPerm n) (k : Fin n) : ℕ := if w.sgn k then (w.perm k).val else 2 * n - 1 - (w.perm k).val

lemma neg_sub_of_key (w : SPerm n) (k l : Fin n) (hkl : k ≠ l) (h : key w k ≤ key w l) :
    IsNegZ (act w (eZ k - eZ l)) := by
  have hab : w.perm k ≠ w.perm l := fun e => hkl (w.perm.injective e)
  have ha := (w.perm k).isLt
  have hb := (w.perm l).isLt
  rw [act_sub, act_eZ, act_eZ]
  unfold key at h
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hab' : (w.perm k).val < (w.perm l).val := hlt
    have hsk : w.sgn k = true := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm k, ?_, fun m hm => ?_⟩
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hab]
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hm.ne, (hm.trans hlt).ne]
  · have hab' : (w.perm l).val < (w.perm k).val := hlt
    have hsl : w.sgn l = false := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm l, ?_, fun m hm => ?_⟩
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hab.symm]
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hm.ne, (hm.trans hlt).ne]

lemma neg_add_of_key (w : SPerm n) (k l : Fin n) (hkl : k ≠ l) (h : key w k + key w l ≤ 2 * n - 1) :
    IsNegZ (act w (eZ k + eZ l)) := by
  have hab : w.perm k ≠ w.perm l := fun e => hkl (w.perm.injective e)
  have ha := (w.perm k).isLt
  have hb := (w.perm l).isLt
  rw [act_add, act_eZ, act_eZ]
  unfold key at h
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hab' : (w.perm k).val < (w.perm l).val := hlt
    have hsk : w.sgn k = true := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm k, ?_, fun m hm => ?_⟩
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hab]
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hm.ne, (hm.trans hlt).ne]
  · have hab' : (w.perm l).val < (w.perm k).val := hlt
    have hsl : w.sgn l = true := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm l, ?_, fun m hm => ?_⟩
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hab.symm]
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hm.ne, (hm.trans hlt).ne]

/-- (b): every `w ≠ 1` of `W(D_n)` has a right descent. -/
theorem descent_exists (hn : 2 ≤ n) (w : SPerm n) (hw : w ∈ WD n) (h1 : w ≠ 1) :
    ∃ i : Fin n, invD (w * s i) < invD w := by
  by_contra hall
  push_neg at hall
  have hpos : ∀ i : Fin n, ¬ IsNegZ (act w (rootZ i)) := by
    intro i hneg
    rcases invD_mul_s_cases hn w i with h | h
    · have := hall i; omega
    · exact h.1 hneg

  have hchain : ∀ (k : ℕ) (hk : k + 1 < n), key w ⟨k + 1, hk⟩ < key w ⟨k, by omega⟩ := by
    intro k hk
    by_contra hc
    push_neg at hc
    apply hpos ⟨k, by omega⟩
    unfold rootZ
    rw [dif_pos (show k + 1 < n from hk)]
    exact neg_sub_of_key w _ _ (by simp [Fin.ext_iff]) hc
  have hfork : 2 * n - 1 < key w ⟨n - 2, by omega⟩ + key w ⟨n - 1, by omega⟩ := by
    by_contra hc
    push_neg at hc
    apply hpos ⟨n - 1, by omega⟩
    unfold rootZ
    rw [dif_neg (show ¬ (n - 1 + 1 < n) by omega)]
    exact neg_add_of_key w _ _ (by simp [Fin.ext_iff]; omega) hc
  have hdec : ∀ (d k : ℕ) (hk : k + d + 1 < n), key w ⟨k + d + 1, hk⟩ < key w ⟨k, by omega⟩ := by
    intro d
    induction d with
    | zero => intro k hk; exact hchain k hk
    | succ d ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := hchain (k + d + 1) (by omega)
      have e : k + (d + 1) + 1 = k + d + 1 + 1 := by omega
      simp only [e] at *
      omega
  have hlt' : ∀ k l : Fin n, k < l → key w l < key w k := by
    intro k l hkl
    have := hdec (l.val - k.val - 1) k.val (by have := l.isLt; have : k.val < l.val := hkl; omega)
    have e : (⟨k.val + (l.val - k.val - 1) + 1, by have := l.isLt; have : k.val < l.val := hkl; omega⟩ : Fin n) = l := by
      ext; simp only; have : k.val < l.val := hkl; omega
    rw [e] at this
    exact this
  have hkey_lt : ∀ k, w.sgn k = true → key w k < n := by
    intro k hk; unfold key; rw [if_pos hk]; exact (w.perm k).isLt
  have hkey_ge : ∀ k, w.sgn k = false → n ≤ key w k := by
    intro k hk; unfold key; rw [if_neg (by simp [hk])]; have := (w.perm k).isLt; omega

  have hsgn_chain : ∀ k : Fin n, k.val + 2 ≤ n → w.sgn k = false := by
    intro k hk
    by_contra hs
    have hs' : w.sgn k = true := by simpa using hs
    have hk1 := hkey_lt k hs'
    have ha : key w ⟨n - 2, by omega⟩ ≤ key w k := by
      rcases Nat.lt_or_ge k.val (n - 2) with h | h
      · exact (hlt' k ⟨n - 2, by omega⟩ h).le
      · have : k = ⟨n - 2, by omega⟩ := by ext; simp only; omega
        rw [this]
    have hb : key w ⟨n - 1, by omega⟩ < key w ⟨n - 2, by omega⟩ :=
      hlt' ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by rw [Fin.lt_def]; simp only; omega)
    omega
  have hsgn_last : w.sgn ⟨n - 1, by omega⟩ = false := by
    have hp := (mem_WD w).1 hw
    unfold parity at hp
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)] at hp
    · cases h : w.sgn ⟨n - 1, by omega⟩
      · rfl
      · rw [h] at hp; exact absurd hp (by decide)
    · intro b _ hb
      have : b.val + 2 ≤ n := by
        have := b.isLt; have : b.val ≠ n - 1 := fun e => hb (Fin.ext e); omega
      rw [hsgn_chain b this]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsgn : ∀ k : Fin n, w.sgn k = false := by
    intro k
    by_cases hk : k.val + 2 ≤ n
    · exact hsgn_chain k hk
    · have : k = ⟨n - 1, by omega⟩ := by ext; simp only; have := k.isLt; omega
      rw [this]; exact hsgn_last

  have hmono : StrictMono (w.perm : Fin n → Fin n) := by
    intro k l hkl
    have h := hlt' k l hkl
    unfold key at h
    simp only [hsgn k, hsgn l, Bool.false_eq_true, ↓reduceIte] at h
    have := (w.perm k).isLt; have := (w.perm l).isLt
    rw [Fin.lt_def]; omega
  have hid : ∀ k, w.perm k = k := by
    intro k
    have e : StrictMono.orderIsoOfSurjective (w.perm : Fin n → Fin n) hmono w.perm.surjective = OrderIso.refl _ :=
      Subsingleton.elim _ _
    have := congrArg (fun f : Fin n ≃o Fin n => f k) e
    simpa using this
  apply h1
  ext k
  · simp [hid k]
  · simp [hsgn k]

theorem length_eq : LENGTH_EQ :=
  fun n hn => length_of_local hn (invD_mul_s hn) (descent_exists hn) invD_one

/-- Word length equals the inversion count on `W(D_n)`, every `n ≥ 2`. -/
theorem wordLen_eq_invD' (hn : 2 ≤ n) (w : SPerm n) (hw : w ∈ WD n) : wordLen w = invD w :=
  wordLen_eq_invD length_eq hn w hw

end lengthproof

/-- Right weak order (Björner-Brenti 3.1.1, with `invD` as the length): `u ≤_R w` iff `ℓ(u) + ℓ(u⁻¹ w) = ℓ(w)`. -/
def weakLE (u w : SPerm n) : Prop := invD u + invD (u⁻¹ * w) = invD w

instance (u w : SPerm n) : Decidable (weakLE u w) := by unfold weakLE; infer_instance

/-- Strictly below in the right weak order. -/
def weakLT (u w : SPerm n) : Prop := weakLE u w ∧ u ≠ w

instance (u w : SPerm n) : Decidable (weakLT u w) := by unfold weakLT; infer_instance

/-- Right descents `D_R(w) = {i : ℓ(w s_i) < ℓ(w)}` (0-based nodes). -/
def rightDescents (w : SPerm n) : Finset (Fin n) := Finset.univ.filter (fun i => invD (w * s i) < invD w)

end length

end DnKit

namespace DnCox

open DnKit DnKit.SPerm
open scoped BigOperators

noncomputable def eR {n : ℕ} (k : Fin n) : Fin n → ℝ := Pi.single k 1

/-- The simple root `a_i` of node `i` in `R^n`: `e_i - e_(i+1)` for a chain node, `e_(n-2) + e_(n-1)` for the fork node. -/
noncomputable def aR {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  if h : i.val + 1 < n then eR i - eR ⟨i.val + 1, h⟩
  else eR ⟨n - 2, by have := i.isLt; omega⟩ + eR ⟨n - 1, by have := i.isLt; omega⟩

/-- The standard dot product of `R^n`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ k, x k * y k

/-- The coordinate map `Φ` from the geometric representation space to `R^n`: `α_i ↦ a_i`. -/
noncomputable def Phi {n : ℕ} : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) := Finsupp.linearCombination ℝ aR

def edgeD (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j ≤ n - 2) ∨ (j + 1 = i ∧ i ≤ n - 2) ∨ (i = n - 3 ∧ j = n - 1) ∨ (j = n - 3 ∧ i = n - 1)

open Classical in

def IsTypeD (n : ℕ) (M : CoxeterMatrix (Fin n)) : Prop :=
  ∀ i j : Fin n, M i j = if (i : ℕ) = j then 1 else if edgeD n i j then 3 else 2

/--  For every `n ≥ 4`:
(a) each `s_i` acts on `R^n` as the orthogonal reflection in `a_i`;
(b) the Gram matrix of the `a_i` is twice the canonical form of the D_n Coxeter matrix: `<a_i, a_j> = -2 cos (π / m_ij)`;
(c, d) every Coxeter system `cs` whose matrix is of type D_n is isomorphic to `W(D_n)` by an isomorphism `ρ` with
`ρ(cs.simple i) = s_i`, and `Φ` intertwines the geometric representation with the coordinate action: `Φ(σ(w) v) = ρ(w) Φ(v)`;
(e) `W(D_n)` with the generators `s_i` is a Coxeter system with the D_n matrix. -/
def DNCOX : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (∀ (i : Fin n) (x : Fin n → ℝ), act (s i) x = x - dot (aR i) x • aR i) ∧
    (∀ i j : Fin n, dot (aR i) (aR j) = 2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ))) ∧
    (∀ (W : Type) [Group W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsTypeD n M →
      ∃ ρ : W ≃* WD n, (∀ i : Fin n, ((ρ (cs.simple i) : WD n) : SPerm n) = s i) ∧
        ∀ (w : W) (v : Fin n →₀ ℝ),
          Phi (F8.CoxeterSystem.geometricRepresentation cs w v) = act ((ρ w : WD n) : SPerm n) (Phi v)) ∧
    (∃ csD : CoxeterSystem (coxD n) (WD n), ∀ i : Fin n, ((csD.simple i : WD n) : SPerm n) = s i)

end DnCox

namespace DnCox

open DnKit DnKit.SPerm
open scoped BigOperators

variable {n : ℕ}

lemma dot_eR_left (p : Fin n) (y : Fin n → ℝ) : dot (eR p) y = y p := by
  simp [dot, eR, Pi.single_apply]

lemma dot_sub_left (x x' y : Fin n → ℝ) : dot (x - x') y = dot x y - dot x' y := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_add_left (x x' y : Fin n → ℝ) : dot (x + x') y = dot x y + dot x' y := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_comm (x y : Fin n → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_sum_left (v : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (y : Fin n → ℝ) :
    dot (∑ j, v j • a j) y = ∑ j, v j * dot (a j) y := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

/-! ### The map Φ -/

lemma Phi_single (i : Fin n) (c : ℝ) : Phi (Finsupp.single i c) = c • aR i := by
  simp [Phi, Finsupp.linearCombination_single]

lemma Phi_eq_sum (v : Fin n →₀ ℝ) : Phi v = ∑ j, v j • aR j := by
  rw [Phi, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro j; simp

/-! ### (a) the simple reflections are the reflections in the a_i -/

lemma act_tr_left (a b : Fin n) (x : Fin n → ℝ) : act (tr a b) x a = x b := by
  simp [act, tr]

lemma act_tr_right (a b : Fin n) (x : Fin n → ℝ) : act (tr a b) x b = x a := by
  simp [act, tr]

lemma act_tr_other (a b j : Fin n) (h1 : j ≠ a) (h2 : j ≠ b) (x : Fin n → ℝ) : act (tr a b) x j = x j := by
  simp [act, tr, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma act_fk_left (a b : Fin n) (x : Fin n → ℝ) : act (fk a b) x a = -x b := by
  simp [act, fk]

lemma act_fk_right (a b : Fin n) (x : Fin n → ℝ) : act (fk a b) x b = -x a := by
  simp [act, fk]

lemma act_fk_other (a b j : Fin n) (h1 : j ≠ a) (h2 : j ≠ b) (x : Fin n → ℝ) : act (fk a b) x j = x j := by
  simp [act, fk, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

theorem act_s (hn : 2 ≤ n) (i : Fin n) (x : Fin n → ℝ) : act (s i) x = x - dot (aR i) x • aR i := by
  funext j
  by_cases h : i.val + 1 < n
  · have hs : s i = tr i ⟨i.val + 1, h⟩ := by simp [s, h]
    have ha : aR i = eR i - eR ⟨i.val + 1, h⟩ := by simp [aR, h]
    have hne : i ≠ ⟨i.val + 1, h⟩ := by intro e; have : i.val = i.val + 1 := congrArg Fin.val e; omega
    rw [hs, ha, dot_sub_left, dot_eR_left, dot_eR_left]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eR, Pi.single_apply]
    by_cases h1 : j = i
    · subst h1; rw [act_tr_left]; simp [hne]
    · by_cases h2 : j = ⟨i.val + 1, h⟩
      · subst h2; rw [act_tr_right]; simp [Ne.symm hne]
      · rw [act_tr_other _ _ _ h1 h2]; simp [h1, h2]
  · have hp : n - 2 < n := by have := i.isLt; omega
    have hq : n - 1 < n := by have := i.isLt; omega
    have hs : s i = fk ⟨n - 2, hp⟩ ⟨n - 1, hq⟩ := by simp [s, h]
    have ha : aR i = eR ⟨n - 2, hp⟩ + eR ⟨n - 1, hq⟩ := by simp [aR, h]
    have hne : (⟨n - 2, hp⟩ : Fin n) ≠ ⟨n - 1, hq⟩ := by
      intro e; have : n - 2 = n - 1 := congrArg Fin.val e; omega
    rw [hs, ha, dot_add_left, dot_eR_left, dot_eR_left]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, eR, Pi.single_apply]
    by_cases h1 : j = ⟨n - 2, hp⟩
    · subst h1; rw [act_fk_left]; simp [hne]
    · by_cases h2 : j = ⟨n - 1, hq⟩
      · subst h2; rw [act_fk_right]; simp [Ne.symm hne]
      · rw [act_fk_other _ _ _ h1 h2]; simp [h1, h2]

/-! ### (b) the Gram table -/

theorem gram (hn : 2 ≤ n) (i j : Fin n) : dot (aR i) (aR j) = if i = j then 2 else if adj n i j then -1 else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + 1 < n
  · have ha : aR i = eR i - eR ⟨i.val + 1, h⟩ := by simp [aR, h]
    rw [ha, dot_sub_left, dot_eR_left, dot_eR_left]
    by_cases h' : j.val + 1 < n
    · have hb : aR j = eR j - eR ⟨j.val + 1, h'⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · have hb : aR j = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num
  · have ha : aR i = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h]
    rw [ha, dot_add_left, dot_eR_left, dot_eR_left]
    by_cases h' : j.val + 1 < n
    · have hb : aR j = eR j - eR ⟨j.val + 1, h'⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · have hb : aR j = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num

theorem cosval (i j : Fin n) :
    2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ)) = if i = j then 2 else if adj n i j then -1 else 0 := by
  simp only [dM, Matrix.of_apply]
  split_ifs <;> simp [Real.cos_pi_div_two, Real.cos_pi_div_three] <;> norm_num

theorem gram_cos (hn : 2 ≤ n) (i j : Fin n) : dot (aR i) (aR j) = 2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ)) := by
  rw [gram hn, cosval]

theorem gram_symm (hn : 2 ≤ n) (i j : Fin n) : dot (aR j) (aR i) = 2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ)) := by
  rw [dot_comm, gram_cos hn]

/-! ### Type D matrices -/

theorem isTypeD_eq (hn : 4 ≤ n) (M : CoxeterMatrix (Fin n)) (hM : IsTypeD n M) (i j : Fin n) : M i j = dM n i j := by
  rw [hM i j]
  simp only [dM, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  have e2 : edgeD n i j ↔ adj n i j := by
    unfold edgeD adj; constructor <;> intro h <;> omega
  by_cases h1 : i = j
  · subst h1; simp
  · have h1' : (i : ℕ) ≠ j := fun e => h1 (Fin.ext e)
    by_cases h2 : adj n i j
    · rw [if_neg h1', if_pos (e2.mpr h2), if_neg h1, if_pos h2]
    · rw [if_neg h1', if_neg (fun e => h2 (e2.mp e)), if_neg h1, if_neg h2]

/-! ### (c) the homomorphism and the intertwining -/

theorem liftableD (hn : 4 ≤ n) (M : CoxeterMatrix (Fin n)) (hM : ∀ i j, M i j = dM n i j) :
    M.IsLiftable (sD (n := n) (by omega)) := fun i j => by
  have h : (s i * s j) ^ (M i j) = 1 := by rw [hM i j]; exact s_rel (by omega) i j
  apply Subtype.ext
  simpa [sD] using h

variable {W : Type} [Group W]

/-- The homomorphism `ρ : W → W(D_n)`, `cs.simple i ↦ s_i`. -/
noncomputable def rhoD (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j) :
    W →* WD n :=
  cs.lift ⟨sD (by omega), liftableD hn M hM⟩

theorem rhoD_simple (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j)
    (i : Fin n) : rhoD hn cs hM (cs.simple i) = sD (by omega) i :=
  cs.lift_apply_simple (liftableD hn M hM) i

lemma form_single_apply (M : CoxeterMatrix (Fin n)) (i : Fin n) (v : Fin n →₀ ℝ) :
    F8.CoxeterMatrix.geometricForm M (Finsupp.single i 1) v = ∑ j, v j * -Real.cos (Real.pi / M i j) := by
  simp only [F8.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · simp [smul_eq_mul]
  · intro j; simp

lemma geomRefl_apply (M : CoxeterMatrix (Fin n)) (i : Fin n) (v : Fin n →₀ ℝ) :
    F8.CoxeterMatrix.geometricReflection M i v =
      v - (2 * F8.CoxeterMatrix.geometricForm M (Finsupp.single i 1) v) • Finsupp.single i 1 := by
  simp only [F8.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_eq_mul]

theorem intertwine (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j)
    (w : W) : ∀ v : Fin n →₀ ℝ,
      Phi (F8.CoxeterSystem.geometricRepresentation cs w v) = act ((rhoD hn cs hM w : WD n) : SPerm n) (Phi v) := by
  induction w using cs.simple_induction with
  | simple i =>
    intro v
    have hs : F8.CoxeterSystem.geometricRepresentation cs (cs.simple i) = F8.CoxeterMatrix.geometricReflection M i :=
      cs.lift_apply_simple (F8.CoxeterMatrix.isLiftable_geometricReflection M) i
    rw [hs, geomRefl_apply, rhoD_simple]
    show _ = act (s i) (Phi v)
    rw [act_s (by omega), map_sub, map_smul, Phi_single, one_smul]
    congr 2
    rw [dot_comm, Phi_eq_sum, dot_sum_left, form_single_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [gram_symm (by omega), ← hM i j]
    ring
  | one =>
    intro v
    simp [act_one]
  | mul w w' hw hw' =>
    intro v
    rw [map_mul, Module.End.mul_apply, hw, hw', map_mul, Subgroup.coe_mul, act_mul]

/-! ### (d) bijectivity -/

/-- The weight vector `ρ_k = n - 1 - k`; `<a_i, ρ> = 1` for every node. -/
noncomputable def rhoV (n : ℕ) : Fin n → ℝ := fun k => (n : ℝ) - 1 - (k.val : ℝ)

theorem dot_aR_rhoV (hn : 4 ≤ n) (i : Fin n) : dot (aR i) (rhoV n) = 1 := by
  by_cases h : i.val + 1 < n
  · have ha : aR i = eR i - eR ⟨i.val + 1, h⟩ := by simp [aR, h]
    rw [ha, dot_sub_left, dot_eR_left, dot_eR_left]
    simp only [rhoV]
    push_cast
    ring
  · have hi := i.isLt
    have ha : aR i = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h]
    rw [ha, dot_add_left, dot_eR_left, dot_eR_left]
    simp only [rhoV]
    have e1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have e2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [e1, e2]
    ring

theorem dot_Phi_rhoV (hn : 4 ≤ n) (v : Fin n →₀ ℝ) : dot (Phi v) (rhoV n) = ∑ j, v j := by
  rw [Phi_eq_sum, dot_sum_left]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dot_aR_rhoV hn, mul_one]

theorem rhoD_injective (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j) :
    Function.Injective (rhoD hn cs hM) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have hneg := F8.nonpos_of_length_gt cs w i hi
  have key := intertwine hn cs hM w (F8.simpleRoot i)
  rw [hw] at key
  have key' : Phi (F8.CoxeterSystem.geometricRepresentation cs w (F8.simpleRoot i)) = aR i := by
    rw [key]
    simp [act_one, F8.simpleRoot, Phi_single]
  have h1 : dot (Phi (F8.CoxeterSystem.geometricRepresentation cs w (F8.simpleRoot i))) (rhoV n) = dot (aR i) (rhoV n) := by
    rw [key']
  rw [dot_Phi_rhoV hn, dot_aR_rhoV hn] at h1
  have h2 : ∑ j, (F8.CoxeterSystem.geometricRepresentation cs w (F8.simpleRoot i)) j ≤ 0 :=
    Finset.sum_nonpos (fun j _ => hneg j)
  linarith

lemma rhoD_wordProd (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j)
    (l : List (Fin n)) : ((rhoD hn cs hM (cs.wordProd l) : WD n) : SPerm n) = DnKit.wordProd l := by
  induction l with
  | nil => simp [DnKit.wordProd]
  | cons i l ih =>
    rw [cs.wordProd_cons, map_mul, Subgroup.coe_mul, ih, rhoD_simple]
    simp [DnKit.wordProd, sD]

theorem rhoD_surjective (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j) :
    Function.Surjective (rhoD hn cs hM) := by
  intro w
  obtain ⟨l, -, hl⟩ := (length_eq n (by omega) w.1 w.2).1
  refine ⟨cs.wordProd l, Subtype.ext ?_⟩
  rw [rhoD_wordProd, hl]

theorem unitProof_DNCOX : DNCOX := by
  intro n hn
  refine ⟨fun i x => act_s (by omega) i x, fun i j => gram_cos (by omega) i j, ?_, ?_⟩
  · intro W _ M cs hT
    have hM := isTypeD_eq hn M hT
    refine ⟨MulEquiv.ofBijective (rhoD hn cs hM) ⟨rhoD_injective hn cs hM, rhoD_surjective hn cs hM⟩, ?_, ?_⟩
    · intro i
      show ((rhoD hn cs hM (cs.simple i) : WD n) : SPerm n) = s i
      rw [rhoD_simple]; rfl
    · intro w v
      exact intertwine hn cs hM w v
  · have hM : ∀ i j, (coxD n) i j = dM n i j := fun _ _ => rfl
    let E := MulEquiv.ofBijective (rhoD hn (coxD n).toCoxeterSystem hM)
      ⟨rhoD_injective hn _ hM, rhoD_surjective hn _ hM⟩
    refine ⟨⟨E.symm⟩, fun i => ?_⟩
    have h := rhoD_simple hn (coxD n).toCoxeterSystem hM i
    show ((E.symm.symm (PresentedGroup.of i) : WD n) : SPerm n) = s i
    rw [MulEquiv.symm_symm]
    show ((rhoD hn (coxD n).toCoxeterSystem hM ((coxD n).toCoxeterSystem.simple i) : WD n) : SPerm n) = s i
    rw [h]; rfl

end DnCox

open DnKit DnKit.SPerm DnCox SMEXTD F18

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

private theorem edge_iff {m : ℕ} (i j : Fin m) :
    dnEdge m i j ↔ adj m i j := by
  unfold dnEdge adj
  omega

private theorem entry_same {m : ℕ} (i : Fin m) : coxD m i i = 1 :=
  (coxD m).diagonal i

private theorem entry_edge {m : ℕ} {i j : Fin m} (h : dnEdge m i j) :
    coxD m i j = 3 := by
  have hne : i ≠ j := by
    rintro rfl
    unfold dnEdge at h
    omega
  change dM m i j = 3
  simp [dM, hne, (edge_iff i j).mp h]

private theorem entry_other {m : ℕ} {i j : Fin m} (hne : i ≠ j)
    (h : ¬ dnEdge m i j) : coxD m i j = 2 := by
  change dM m i j = 2
  simp [dM, hne, mt (edge_iff i j).mpr h]

private theorem nodeInduct {m : ℕ} (hm : 4 ≤ m) (C : Fin m → Prop)
    (h0 : C ⟨0, by omega⟩)
    (hstep : ∀ i j : Fin m, dnEdge m i j → C i → C j) (j : Fin m) : C j := by
  obtain ⟨k, hk⟩ := j
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      exact h0
    · let p := if k + 1 = m then k - 2 else k - 1
      have hp : p < k := by dsimp [p]; split <;> omega
      apply hstep ⟨p, by omega⟩ ⟨k, hk⟩ _ (ih p hp (by omega))
      unfold dnEdge
      dsimp [p]
      split <;> omega

private theorem irreducible {m : ℕ} (hm : 4 ≤ m) : F16.IsIrreducible (coxD m) := by
  let z : Fin m := ⟨0, by omega⟩
  letI : Nonempty (Fin m) := ⟨z⟩
  have reach (j : Fin m) : (F16.coxeterGraph (coxD m)).Reachable z j := by
    apply nodeInduct hm _ (SimpleGraph.Reachable.refl _) _ j
    intro i k hik hi
    apply hi.trans
    apply SimpleGraph.Adj.reachable
    have hne : i ≠ k := by
      rintro rfl
      unfold dnEdge at hik
      omega
    have hmik : coxD m i k ≠ 2 := by have := entry_edge hik; omega
    exact ⟨hne, Or.inl hmik⟩
  exact ⟨inferInstance, ⟨fun i j => (reach i).symm.trans (reach j)⟩⟩

/-- Distance from node zero, with the second fork end at the same depth as the first. -/
private def depth (m k : ℕ) := min k (m - 2)

private def paint (m : ℕ) (base : Bool) (k : ℕ) :=
  if depth m k % 2 = 0 then base else !base

private theorem paint_edge {m i j : ℕ} (hm : 4 ≤ m) (b : Bool) (h : dnEdge m i j) :
    paint m b i ≠ paint m b j := by
  unfold dnEdge at h
  unfold paint depth
  split <;> split <;> first | omega | cases b <;> decide

private theorem node_colour {n : ℕ} (hn : 4 ≤ n) (Q : CoxFactor) (e : Q.B ≃ Fin n)
    (hD : IsDn n Q e) (k : Fin n) :
    Q.chi.colour (e.symm k) = paint n (Q.chi.colour (e.symm ⟨0, by omega⟩)) k := by
  apply nodeInduct hn _ _ _ k
  · simp [paint, depth]
  · intro i j hij hi
    have hne : e.symm i ≠ e.symm j := by
      intro h
      have := e.symm.injective h
      subst j
      unfold dnEdge at hij
      omega
    have hm := (hD _ _ hne).1 (by simpa using hij)
    have hc : Q.chi.colour (e.symm i) ≠ Q.chi.colour (e.symm j) := by
      intro h
      have h2 := F9.Glue.coxeterMatrix_eq_two_of_colour_eq (F16.Glue.toF9 Q.chi) hne h
      omega
    have hp := paint_edge hn (Q.chi.colour (e.symm ⟨0, by omega⟩)) hij
    rw [← hi] at hp
    exact ((F16.Opt.bool_flip hc hp).mpr rfl).symm

private noncomputable def factor {m : ℕ} (hm : 4 ≤ m) (b : Bool) : CoxFactor where
  B := Fin m
  G := (coxD m).Group
  instFinite := Finite.of_injective
    (rhoD hm (coxD m).toCoxeterSystem (fun _ _ => rfl))
    (rhoD_injective hm _ _)
  M := coxD m
  cs := (coxD m).toCoxeterSystem
  chi := ⟨fun k => paint m b k, F16.Opt.comm_of_colour _ _ (by
    intro i j hne heq
    exact entry_other hne (fun h => paint_edge hm b h heq))⟩
  irr := irreducible hm

private def penult {n : ℕ} (hn : 4 ≤ n) : Fin (n + 1) := ⟨n - 1, by omega⟩

private def flip {n : ℕ} (hn : 4 ≤ n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap (penult hn) (Fin.last n)

private def signs (n : ℕ) : SPerm (n + 1) :=
  ⟨Equiv.refl _, fun k => decide (k ≠ Fin.last n)⟩

private theorem signs_even {n : ℕ} (he : n % 2 = 0) : signs n ∈ WD (n + 1) := by
  rw [mem_WD]
  unfold parity
  rw [Fin.sum_univ_castSucc]
  simpa [signs] using (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero he)

private theorem signs_axis {n : ℕ} (k : Fin (n + 1)) :
    act (signs n) (eR k) = if k = Fin.last n then eR k else -eR k := by
  funext j
  by_cases hj : j = k
  · subst j
    by_cases hk : k = Fin.last n <;> simp [act, signs, eR, hk]
  · by_cases hk : k = Fin.last n <;> by_cases hl : j = Fin.last n <;>
      simp_all [act, signs, eR, Pi.single_apply]

private theorem signs_root {n : ℕ} (hn : 4 ≤ n) (i : Fin (n + 1)) :
    act (signs n) (aR i) = -aR (flip hn i) := by
  let p := penult hn
  let l := Fin.last n
  have hpl : p ≠ l := fun h => by
    have hh := congrArg Fin.val h
    dsimp [p, penult, l] at hh
    omega
  have hp : p.val + 1 < n + 1 := by dsimp [p, penult]; omega
  have hnext : (⟨p.val + 1, hp⟩ : Fin (n + 1)) = l := by
    apply Fin.ext
    dsimp [p, penult, l]
    omega
  have hap : aR p = eR p - eR l := by simp [aR, hp, hnext]
  have hal : aR l = eR p + eR l := by
    simp [aR, l, p, penult, Fin.last, Nat.add_sub_cancel]
  have hadd (x y : Fin (n + 1) → ℝ) :
      act (signs n) (x + y) = act (signs n) x + act (signs n) y := by
    funext j; simp only [act, Pi.add_apply, mul_add]
  have hsub (x y : Fin (n + 1) → ℝ) :
      act (signs n) (x - y) = act (signs n) x - act (signs n) y := by
    funext j; simp only [act, Pi.sub_apply, mul_sub]
  change _ = -aR (Equiv.swap p l i)
  by_cases hip : i = p
  · subst i
    rw [Equiv.swap_apply_left, hap, hal, hsub, signs_axis, signs_axis]
    simp only [show Fin.last n = l from rfl, if_neg hpl, if_pos rfl]
    abel
  by_cases hil : i = l
  · subst i
    rw [Equiv.swap_apply_right, hal, hap, hadd, signs_axis, signs_axis]
    simp only [show Fin.last n = l from rfl, if_neg hpl, if_pos rfl]
    abel
  have hi : i.val < n - 1 := by
    have hp' : i.val ≠ n - 1 := fun h => hip (Fin.ext h)
    have hl' : i.val ≠ n := fun h => hil (Fin.ext h)
    have := i.isLt
    omega
  have hi' : i.val + 1 < n + 1 := by omega
  have hnext' : (⟨i.val + 1, hi'⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_mk, Fin.val_last] at hh
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hip hil, aR, dif_pos hi', hsub, signs_axis, signs_axis]
  rw [if_neg hil, if_neg hnext']
  abel

private theorem root_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (aR (n := m)) := by
  intro i j heq
  by_contra h
  have hh : dot (aR i) (aR i) = dot (aR i) (aR j) := congrArg (dot (aR i)) heq
  rw [gram hm, gram hm, if_pos rfl, if_neg h] at hh
  split at hh <;> norm_num at hh

private theorem opposition {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0)
    (b : Bool) (i : Fin (n + 1)) :
    flip hn i = F16.opp (factor (m := n+1) (by omega) b).cs Set.univ i := by
  let m := n + 1
  let cs := (coxD m).toCoxeterSystem
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hM : ∀ j k, (coxD m) j k = dM m j k := fun _ _ => rfl
  letI : Finite (coxD m).Group := Finite.of_injective (rhoD hm cs hM) (rhoD_injective hm cs hM)
  obtain ⟨w, hw⟩ := rhoD_surjective hm cs hM ⟨signs n, signs_even he⟩
  have hroot (j : Fin m) :
      Phi (F8.CoxeterSystem.geometricRepresentation cs w (F8.simpleRoot j)) = -aR (flip hn j) := by
    rw [intertwine hm cs hM, hw]
    simp only [F8.simpleRoot, Phi_single, one_smul]
    exact signs_root hn j
  have hlong : F8.IsLongest cs Set.univ w := by
    refine ⟨?_, fun j _ => ?_⟩
    · rw [F8.Bridge.parabolic_univ]
      exact Subgroup.mem_top w
    by_contra! h
    have hlt : cs.length w < cs.length (w * cs.simple j) := by
      have := cs.length_mul_simple_ne w j
      omega
    have hpos := F8.nonneg_of_length_lt cs w j hlt
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun k _ => hpos k)
    have hd := congrArg (fun x => dot x (rhoV m)) (hroot j)
    change dot _ (rhoV m) = dot (-aR (flip hn j)) (rhoV m) at hd
    have hneg (x y : Fin m → ℝ) : dot (-x) y = -dot x y := by
      simp [dot, Finset.sum_neg_distrib]
    rw [dot_Phi_rhoV hm, hneg, dot_aR_rhoV hm] at hd
    linarith
  have hw0 : w = F16.longest cs Set.univ :=
    (F8.Bridge.existsUnique_isLongest cs Set.univ).unique hlong (F9.Glue.isLongest_longest cs)
  have hh := hroot i
  rw [hw0] at hh
  have hop : F8.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)
        (F8.simpleRoot i) = -F8.simpleRoot (F16.opp cs Set.univ i) := F9.longest_simpleRoot cs i
  rw [hop, map_neg] at hh
  simp only [F8.simpleRoot, Phi_single, one_smul, neg_inj] at hh
  exact root_injective (by dsimp [m]; omega : 2 ≤ m) hh.symm

private theorem paint_succ {n : ℕ} (hn : 4 ≤ n) (b : Bool) (k : Fin n) :
    paint (n+1) (!b) k.succ = paint n b k := by
  have hd : depth (n+1) k.succ = depth n k + 1 := by
    simp only [depth, Fin.val_succ]
    omega
  unfold paint
  rw [hd]
  split <;> split <;> first | omega | simp

private theorem flip_depth {n : ℕ} (hn : 4 ≤ n) (k : Fin (n+1)) :
    depth (n+1) (flip hn k) = depth (n+1) k := by
  have h : depth (n+1) (penult hn) = depth (n+1) (Fin.last n) := by
    simp only [depth, penult, Fin.val_mk, Fin.val_last]
    omega
  by_cases hp : k = penult hn
  · subst k; simpa [flip] using h.symm
  by_cases hl : k = Fin.last n
  · subst k; simpa [flip] using h
  simp [flip, Equiv.swap_apply_of_ne_of_ne hp hl]

private theorem restrict_flip {n : ℕ} (hn : 4 ≤ n) (Q : CoxFactor) (e : Q.B ≃ Fin n)
    (δ : Equiv.Perm Q.B) (hδ : IsSwap n Q e δ) (i : Q.B) :
    flip hn (e i).succ = (e (δ i)).succ := by
  by_cases hp : (e i : ℕ) + 2 = n
  · have h := hδ.1 i hp
    have hp' : (e i).succ = penult hn := by apply Fin.ext; dsimp [penult]; omega
    rw [hp', flip, Equiv.swap_apply_left]
    apply Fin.ext; simp only [Fin.val_last, Fin.val_succ]; omega
  by_cases hl : (e i : ℕ) + 1 = n
  · have h := hδ.2.1 i hl
    have hl' : (e i).succ = Fin.last n := Fin.ext hl
    rw [hl', flip, Equiv.swap_apply_right]
    apply Fin.ext; dsimp [penult]; omega
  have hi := (e i).isLt
  have h := hδ.2.2 i (by omega)
  have hp' : (e i).succ ≠ penult hn := by
    intro he
    have hh := congrArg Fin.val he
    dsimp [penult] at hh
    omega
  have hl' : (e i).succ ≠ Fin.last n := fun he => hl (congrArg Fin.val he)
  rw [flip, Equiv.swap_apply_of_ne_of_ne hp' hl', h]

theorem extension : UNIT_EXTD := by
  classical
  intro n hn he Q e δ hD hδ
  let b := Q.chi.colour (e.symm ⟨0, by omega⟩)
  let P := factor (m := n+1) (by omega) (!b)
  let inc (i : Q.B) : Fin (n+1) := (e i).succ
  have hcol (i : Q.B) : Q.chi.colour i = paint n b (e i) := by
    simpa [b] using node_colour hn Q e hD (e i)
  have hopen (k : Fin (n+1)) : flip hn k = F52.Shared.oppPerm P k := opposition hn he (!b) k
  refine ⟨P, Equiv.refl (Fin (n+1)), (0 : Fin (n+1)), inc, flip hn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hopen, ?_⟩
  · intro i j hij
    exact ⟨entry_edge, entry_other hij⟩
  · refine ⟨(Fin.succ_injective n).comp e.injective, ?_, ?_, ?_⟩
    · change ∀ k : Fin (n+1), (∃ i, (e i).succ = k) ↔ k ≠ 0
      intro k
      constructor
      · rintro ⟨i, rfl⟩
        exact Fin.succ_ne_zero _
      · intro hk
        refine ⟨e.symm (k.pred hk), ?_⟩
        rw [e.apply_symm_apply, Fin.succ_pred]
    · intro i j
      by_cases hij : i = j
      · subst j
        exact (Q.M.diagonal i).trans (entry_same _).symm
      have hne : inc i ≠ inc j := fun h => hij (e.injective (Fin.succ_injective n h))
      have hshift : dnEdge (n+1) (inc i) (inc j) ↔ dnEdge n (e i) (e j) := by
        unfold dnEdge inc; simp only [Fin.val_succ]; omega
      by_cases h : dnEdge n (e i) (e j)
      · exact ((hD i j hij).1 h).trans (entry_edge (hshift.mpr h)).symm
      · exact ((hD i j hij).2 h).trans (entry_other hne (mt hshift.mp h)).symm
    · intro i
      exact (hcol i).trans (paint_succ hn b (e i)).symm
  · constructor
    · intro i j
      change P.M (flip hn i) (flip hn j) = P.M i j
      exact (congrArg₂ (fun x y : P.B => P.M x y) (hopen i) (hopen j)).trans
        (F52.Shared.oppPerm_matrix P i j)
    · change ∀ i : Fin (n+1), paint (n+1) (!b) (flip hn i) = paint (n+1) (!b) i
      intro i
      simp only [paint, flip_depth]
  · exact Equiv.ext fun i => Equiv.swap_apply_self _ _ _
  · have hp : (0 : Fin (n+1)) ≠ penult hn := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [penult] at hh
      omega
    have hl : (0 : Fin (n+1)) ≠ Fin.last n := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at hh
      omega
    exact Equiv.swap_apply_of_ne_of_ne hp hl
  · exact restrict_flip hn Q e δ hδ
  · intro h
    have heq := DFunLike.congr_fun h (penult hn)
    change Equiv.swap (penult hn) (Fin.last n) (penult hn) = penult hn at heq
    rw [Equiv.swap_apply_left] at heq
    have hh := congrArg Fin.val heq
    dsimp [penult] at hh
    omega
  · intro i hi
    change paint (n+1) (!b) 0 = !Q.chi.colour i
    rw [hcol]
    have hd : depth n (e i) % 2 = 0 := by unfold depth; omega
    have hz : depth (n+1) 0 % 2 = 0 := by simp [depth]
    simp only [paint, hd, hz, if_true]

end HXEXTDAux

theorem SMEXTD.unitProof_EXTD : SMEXTD.UNIT_EXTD := by
  exact HXEXTDAux.extension

namespace SMG2J

open F1 Classical

/-- For every even n >= 4 and every signed cycle type of size n with an odd number of negative cycles and no positive even cycle, the label complex J_(1,1)(A, B, E, Z) of the type, with A, B, E, Z its positive odd, negative odd, positive even and negative even cycles (E empty), is Cohen-Macaulay over Z.
Library: K.
none.
fidelity pending -/
def UNIT_G2J : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (L57J.Lab t n)],
    AI.ValidType n L pos → AI.setE L pos = ∅ → IsCM (L57J.J11 n L pos)

end SMG2J

namespace HXG2JAux

namespace PairHomology

open F1 _root_.F6

attribute [local instance high] Finset.decidableDforallFinset

section Interfaces

variable (V : Type) [LinearOrder V]

def BdBdProp : Prop :=
  ∀ (K : Finset (Finset V)), (∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) → ∀ (m n k : ℤ) (c : Chains K m),
    bd K n k (bd K m n c) = 0

structure SesFacts : Prop where
  res_ext : ∀ (A B : Finset (Finset V)), A ⊆ B → ∀ (n : ℤ) (a : Chains A n),
    extZero B A n (extZero A B n a) = a
  ext_injective : ∀ (A B : Finset (Finset V)), A ⊆ B → ∀ n : ℤ, Function.Injective (extZero A B n)
  proj_ext : ∀ (A B : Finset (Finset V)) (n : ℤ) (a : Chains A n), relProj B A n (extZero A B n a) = 0
  proj_lift : ∀ (A B : Finset (Finset V)) (n : ℤ) (x : relChains B A n),
    relProj B A n (extZero (B \ A) B n x) = x
  decomp : ∀ (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n),
    c = extZero A B n (extZero B A n c) + extZero (B \ A) B n (relProj B A n c)
  ker_proj : ∀ (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n), relProj B A n c = 0 →
    c = extZero A B n (extZero B A n c)
  relBd_eq : ∀ (A B : Finset (Finset V)) (m n : ℤ) (x : relChains B A m),
    relBd B A m n x = relProj B A n (bd B m n (extZero (B \ A) B m x))
  bd_lift : ∀ (A B : Finset (Finset V)) (m n k : ℤ), n = k → ∀ (x : relChains B A m), relBd B A m k x = 0 →
    bd B m n (extZero (B \ A) B m x) = extZero A B n (connChain B A m n x)

structure LesMapFacts : Prop where
  incl_mk : ∀ (A B : Finset (Finset V)), IsComplex A → A ⊆ B → ∀ (n : ℤ)
    (z : LinearMap.ker (bd A n (n - 1))) (hz : extZero A B n z ∈ LinearMap.ker (bd B n (n - 1))),
    inclHom A B n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨extZero A B n z, hz⟩
  proj_mk : ∀ (A B : Finset (Finset V)), IsComplex A → A ⊆ B → ∀ (n : ℤ)
    (z : LinearMap.ker (bd B n (n - 1))) (hz : relProj B A n z ∈ LinearMap.ker (relBd B A n (n - 1))),
    relProjHom B A n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨relProj B A n z, hz⟩
  conn_spec : ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ (m n : ℤ), m = n + 1 →
    (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      ∀ (x : LinearMap.ker (relBd B A m (m - 1)))
        (hx : connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))),
        connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, hx⟩

def ExactTotalProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n)

def ExactRelProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1))

end Interfaces

end PairHomology

namespace PairHomology.RelChain

open F1 _root_.F6

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

theorem bdMatrix_eq_zero_of_ne (K : Finset (Finset V)) (m n : ℤ) (h : m ≠ n + 1)
    (t : faces K n) (s : faces K m) : bdMatrix K m n t s = 0 := by
  refine Finset.sum_eq_zero fun v hv => ?_
  split_ifs with he
  · exfalso
    apply h
    have hs := s.2
    have ht := t.2
    simp only [faces, Finset.mem_filter] at hs ht
    have hc := Finset.card_erase_of_mem hv
    rw [he] at hc
    have h1 : 0 < (s : Finset V).card := Finset.card_pos.2 ⟨v, hv⟩
    omega
  · rfl

theorem bd_eq_zero_of_ne (K : Finset (Finset V)) (m n : ℤ) (h : m ≠ n + 1) (c : Chains K m) :
    bd K m n c = 0 := by
  funext t
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_eq_zero fun s _ => by rw [bdMatrix_eq_zero_of_ne K m n h t s, zero_mul]

def bm (r u : Finset V) : ℤ :=
  ∑ w ∈ u, if u.erase w = r then sign u w else 0

theorem inner_zero (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (k : ℤ)
    (r : faces K k) (s : faces K (k + 1 + 1)) :
    ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s = 0 := by
  let g : Finset V → ℤ := fun u => bm (r : Finset V) u * bm u (s : Finset V)
  have h1 : ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s =
      ∑ u ∈ faces K (k + 1), g u :=
    Finset.sum_coe_sort (faces K (k + 1)) g
  rw [h1]
  have hsK := s.2
  simp only [faces, Finset.mem_filter] at hsK
  -- every `s.erase v` with `v ∈ s` is a `(k+1)`-face of `K`
  have hmem : ∀ v ∈ (s : Finset V), (s : Finset V).erase v ∈ faces K (k + 1) := by
    intro v hv
    simp only [faces, Finset.mem_filter]
    refine ⟨hK _ hsK.1 _ (Finset.erase_subset v _), ?_⟩
    have hc := Finset.card_erase_of_mem hv
    have h1 : 0 < (s : Finset V).card := Finset.card_pos.2 ⟨v, hv⟩
    rw [hc]
    omega
  have h2 : ∑ u ∈ faces K (k + 1), g u =
      ∑ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v := by
    have e1 : ∀ u ∈ faces K (k + 1), g u =
        ∑ v ∈ (s : Finset V), if (s : Finset V).erase v = u then
          bm (r : Finset V) u * sign (s : Finset V) v else 0 := by
      intro u _
      simp only [g, bm, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (hmem v hv)]
  rw [h2]
  let f : V → V → ℤ := fun v w => sign (s : Finset V) v *
    (if ((s : Finset V).erase v).erase w = (r : Finset V) then sign ((s : Finset V).erase v) w else 0)
  have h3 : ∀ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v =
      ∑ w ∈ (s : Finset V).erase v, f v w := by
    intro v _
    simp only [bm, f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [Finset.sum_congr rfl h3]
  refine F1.Chain.sum_erase_antisymm (s : Finset V) f ?_
  intro v hv w hw hvw
  simp only [f]
  rw [Finset.erase_right_comm (a := v) (b := w)]
  by_cases hP : ((s : Finset V).erase w).erase v = (r : Finset V)
  · rw [ite_eq_left hP, ite_eq_left hP]
    exact F1.Chain.sign_erase_swap (s : Finset V) v w hv hw hvw
  · rw [ite_eq_right hP, ite_eq_right hP]
    ring

theorem bdBd : BdBdProp V := by
  intro K hK m n k c
  by_cases hmn : m = n + 1
  swap
  · rw [bd_eq_zero_of_ne K m n hmn c, map_zero]
  by_cases hnk : n = k + 1
  swap
  · exact bd_eq_zero_of_ne K n k hnk _
  subst hmn
  subst hnk
  have hM : bdMatrix K (k + 1) k * bdMatrix K (k + 1 + 1) (k + 1) = 0 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact inner_zero K hK k r s
  show Matrix.mulVec (bdMatrix K (k + 1) k) (Matrix.mulVec (bdMatrix K (k + 1 + 1) (k + 1)) c) = 0
  rw [Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec]

theorem faces_sdiff_subset (B A : Finset (Finset V)) (k : ℤ) : faces (B \ A) k ⊆ faces B k :=
  fun s hs => by
    simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at hs ⊢
    exact ⟨hs.1.1, hs.2⟩

theorem relProj_apply (B A : Finset (Finset V)) (n : ℤ) (c : Chains B n) (t : faces (B \ A) n) :
    relProj B A n c t = c ⟨t, faces_sdiff_subset B A n t.2⟩ := by
  simp only [relProj, extZero, LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_left (faces_sdiff_subset B A n t.2)]

theorem extZero_apply_of_mem (A B : Finset (Finset V)) (n : ℤ) (c : Chains A n) (t : faces B n)
    (h : (t : Finset V) ∈ faces A n) : extZero A B n c t = c ⟨t, h⟩ := by
  simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h]

theorem extZero_apply_of_not_mem (A B : Finset (Finset V)) (n : ℤ) (c : Chains A n) (t : faces B n)
    (h : (t : Finset V) ∉ faces A n) : extZero A B n c t = 0 := by
  simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right h]

theorem res_ext (A B : Finset (Finset V)) (hAB : A ⊆ B) (n : ℤ) (a : Chains A n) :
    extZero B A n (extZero A B n a) = a := by
  funext t
  have htB : (t : Finset V) ∈ faces B n := by
    have h := t.2
    simp only [faces, Finset.mem_filter] at h ⊢
    exact ⟨hAB h.1, h.2⟩
  rw [extZero_apply_of_mem B A n _ t htB, extZero_apply_of_mem A B n a _ t.2]

theorem proj_ext (A B : Finset (Finset V)) (n : ℤ) (a : Chains A n) :
    relProj B A n (extZero A B n a) = 0 := by
  funext t
  rw [relProj_apply, Pi.zero_apply]
  apply extZero_apply_of_not_mem
  intro h
  have ht := t.2
  simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at h ht
  exact ht.1.2 h.1

theorem proj_lift (A B : Finset (Finset V)) (n : ℤ) (x : relChains B A n) :
    relProj B A n (extZero (B \ A) B n x) = x := by
  funext t
  rw [relProj_apply, extZero_apply_of_mem (B \ A) B n x _ t.2]

theorem decomp (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n) :
    c = extZero A B n (extZero B A n c) + extZero (B \ A) B n (relProj B A n c) := by
  funext t
  have ht := t.2
  simp only [faces, Finset.mem_filter] at ht
  rw [Pi.add_apply]
  by_cases hA : (t : Finset V) ∈ A
  · have h1 : (t : Finset V) ∈ faces A n := by
      simp only [faces, Finset.mem_filter]
      exact ⟨hA, ht.2⟩
    have h2 : (t : Finset V) ∉ faces (B \ A) n := by
      simp only [faces, Finset.mem_filter, Finset.mem_sdiff]
      intro h
      exact h.1.2 hA
    rw [extZero_apply_of_mem A B n _ t h1, extZero_apply_of_not_mem (B \ A) B n _ t h2, add_zero,
      extZero_apply_of_mem B A n c _ t.2]
  · have h1 : (t : Finset V) ∉ faces A n := by
      simp only [faces, Finset.mem_filter]
      intro h
      exact hA h.1
    have h2 : (t : Finset V) ∈ faces (B \ A) n := by
      simp only [faces, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨⟨ht.1, hA⟩, ht.2⟩
    rw [extZero_apply_of_not_mem A B n _ t h1, extZero_apply_of_mem (B \ A) B n _ t h2, zero_add,
      relProj_apply]

theorem ker_proj (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n) (hc : relProj B A n c = 0) :
    c = extZero A B n (extZero B A n c) := by
  have h := decomp A B n c
  rw [hc, map_zero, add_zero] at h
  exact h

theorem relBd_eq (B A : Finset (Finset V)) (m n : ℤ) (c : relChains B A m) :
    relBd B A m n c = relProj B A n (bd B m n (extZero (B \ A) B m c)) := by
  funext t
  let g : Finset V → ℤ := fun s =>
    (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) *
      (if h : s ∈ faces (B \ A) m then c ⟨s, h⟩ else 0)
  have hL : relBd B A m n c t = ∑ s ∈ faces (B \ A) m, g s := by
    simp only [relBd, bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix]
    rw [← Finset.sum_coe_sort (faces (B \ A) m) g]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [g, dite_eq_left s.2]
  have hR : relProj B A n (bd B m n (extZero (B \ A) B m c)) t = ∑ s ∈ faces B m, g s := by
    rw [relProj_apply]
    simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix, extZero,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_coe_sort (faces B m) g
  rw [hL, hR]
  apply Finset.sum_subset (faces_sdiff_subset B A m)
  intro s _ hs
  simp only [g, dite_eq_right hs, mul_zero]

theorem bd_lift (A B : Finset (Finset V)) (m n k : ℤ) (hnk : n = k) (x : relChains B A m)
    (hx : relBd B A m k x = 0) :
    bd B m n (extZero (B \ A) B m x) = extZero A B n (connChain B A m n x) := by
  subst hnk
  rw [relBd_eq] at hx
  exact ker_proj A B n _ hx

theorem sesFacts : SesFacts V := by
  exact ⟨res_ext, fun A B hAB n => Function.LeftInverse.injective (res_ext A B hAB n), proj_ext,
    proj_lift, decomp, ker_proj, fun A B m n x => relBd_eq B A m n x, bd_lift⟩

end PairHomology.RelChain

namespace PairHomology.LesMaps

open F1 _root_.F6

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

theorem connHom_mk_of_guard {A B : Finset (Finset V)} {m n : ℤ}
    (h : (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)), x ∈ LinearMap.range (relBd B A (m + 1) m) →
        connChain B A m n x ∈ LinearMap.range (bd A (n + 1) n)))
    (x : LinearMap.ker (relBd B A m (m - 1))) :
    connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, h.1 x x.2⟩ := by
  unfold connHom
  rw [dite_eq_left h]
  rfl

theorem lesMapFacts_of (hBB : BdBdProp V) (hS : SesFacts V) : LesMapFacts V := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hAB n z hz
    unfold inclHom
    rw [dite_eq_left ⟨hA, hAB⟩]
    rfl
  · intro A B hA hAB n z hz
    unfold relProjHom
    rw [dite_eq_left ⟨hA, hAB⟩]
    rfl
  · intro A B hA hB hAB m n hmn
    subst hmn
    -- (1) a relative cycle goes to a cycle of `A`
    have g1 : ∀ x ∈ LinearMap.ker (relBd B A (n + 1) (n + 1 - 1)),
        connChain B A (n + 1) n x ∈ LinearMap.ker (bd A n (n - 1)) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hl := hS.bd_lift A B (n + 1) n (n + 1 - 1) (by ring) x hx
      apply hS.ext_injective A B hAB (n - 1)
      rw [map_zero, ← bd_extZero hA.2 hAB, ← hl]
      exact hBB B hB.2 (n + 1) n (n - 1) _
    -- (2) a relative boundary goes to a boundary of `A`
    have g2 : ∀ x ∈ LinearMap.ker (relBd B A (n + 1) (n + 1 - 1)),
        x ∈ LinearMap.range (relBd B A (n + 1 + 1) (n + 1)) →
        connChain B A (n + 1) n x ∈ LinearMap.range (bd A (n + 1) n) := by
      intro x _ hxr
      obtain ⟨y, rfl⟩ := hxr
      have hx' : relBd B A (n + 1 + 1) (n + 1) y =
          relProj B A (n + 1) (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y)) :=
        hS.relBd_eq A B _ _ y
      have hdec := hS.decomp A B (n + 1) (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y))
      have he : extZero (B \ A) B (n + 1) (relBd B A (n + 1 + 1) (n + 1) y) =
          bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y) -
            extZero A B (n + 1) (extZero B A (n + 1)
              (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y))) := by
        rw [hx']
        exact eq_sub_of_add_eq' hdec.symm
      refine ⟨-(extZero B A (n + 1) (bd B (n + 1 + 1) (n + 1) (extZero (B \ A) B (n + 1 + 1) y))), ?_⟩
      show _ = extZero B A n (bd B (n + 1) n
        (extZero (B \ A) B (n + 1) (relBd B A (n + 1 + 1) (n + 1) y)))
      rw [he, map_sub, hBB B hB.2 (n + 1 + 1) (n + 1) n _, bd_extZero hA.2 hAB, zero_sub, map_neg,
        map_neg, hS.res_ext A B hAB]
    exact ⟨g1, fun x _ => connHom_mk_of_guard ⟨g1, g2⟩ x⟩

end PairHomology.LesMaps

namespace PairHomology.LesExact

open F1 _root_.F6

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

theorem mk_eq_zero_iff (K : Finset (Finset V)) (n : ℤ) (z : LinearMap.ker (bd K n (n - 1))) :
    (Submodule.Quotient.mk z : homology K n) = 0 ↔ (z : Chains K n) ∈ LinearMap.range (bd K (n + 1) n) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

theorem mk_eq_mk_iff (K : Finset (Finset V)) (n : ℤ) (z w : LinearMap.ker (bd K n (n - 1))) :
    (Submodule.Quotient.mk z : homology K n) = Submodule.Quotient.mk w ↔
      (z : Chains K n) - w ∈ LinearMap.range (bd K (n + 1) n) := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]

theorem rel_mk_eq_zero_iff (B A : Finset (Finset V)) (n : ℤ) (x : LinearMap.ker (relBd B A n (n - 1))) :
    (Submodule.Quotient.mk x : relHomology B A n) = 0 ↔
      (x : relChains B A n) ∈ LinearMap.range (relBd B A (n + 1) n) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

theorem bd_mem_range_congr (K : Finset (Finset V)) (m m' k : ℤ) (h : m = m') (c : Chains K m) :
    bd K m k c ∈ LinearMap.range (bd K m' k) := by
  subst h
  exact LinearMap.mem_range.2 ⟨c, rfl⟩

theorem exists_bd_congr (K : Finset (Finset V)) (m m' k : ℤ) (h : m = m') (c : Chains K m') :
    ∃ c' : Chains K m, bd K m k c' = bd K m' k c := by
  subst h
  exact ⟨c, rfl⟩

theorem extZero_mem_ker {A B : Finset (Finset V)} (hA : IsComplex A) (hAB : A ⊆ B) (n : ℤ)
    (a : Chains A n) (ha : a ∈ LinearMap.ker (bd A n (n - 1))) :
    extZero A B n a ∈ LinearMap.ker (bd B n (n - 1)) := by
  rw [LinearMap.mem_ker, bd_extZero hA.2 hAB, LinearMap.mem_ker.1 ha, map_zero]

theorem relProj_mem_ker {A B : Finset (Finset V)} (hA : IsComplex A) (n : ℤ)
    (c : Chains B n) (hc : c ∈ LinearMap.ker (bd B n (n - 1))) :
    relProj B A n c ∈ LinearMap.ker (relBd B A n (n - 1)) := by
  rw [LinearMap.mem_ker, bd_relProj hA.2, LinearMap.mem_ker.1 hc, map_zero]

theorem total_le (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V)) (hA : IsComplex A)
    (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.range (inclHom A B n) ≤ LinearMap.ker (relProjHom B A n) := by
  intro h hh
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hh
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz := extZero_mem_ker hA hAB n _ z.2
  have hz' : relProj B A n (extZero A B n z) ∈ LinearMap.ker (relBd B A n (n - 1)) := by
    rw [hS.proj_ext]
    exact Submodule.zero_mem _
  rw [LinearMap.mem_ker, hM.incl_mk A B hA hAB n z hz, hM.proj_mk A B hA hAB n ⟨_, hz⟩ hz',
    rel_mk_eq_zero_iff]
  refine LinearMap.mem_range.2 ⟨0, ?_⟩
  rw [map_zero]
  exact (hS.proj_ext A B n z).symm

theorem total_ge (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V))
    (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.ker (relProjHom B A n) ≤ LinearMap.range (inclHom A B n) := by
  intro h hh
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have hz := relProj_mem_ker (A := A) hA n _ z.2
  rw [LinearMap.mem_ker, hM.proj_mk A B hA hAB n z hz, rel_mk_eq_zero_iff] at hh
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hh
  have hy' : relBd B A (n + 1) n y = relProj B A n z := hy
  obtain ⟨c, hc⟩ : ∃ c : Chains B n,
      c = (z : Chains B n) - bd B (n + 1) n (extZero (B \ A) B (n + 1) y) := ⟨_, rfl⟩
  have hρc : relProj B A n c = 0 := by
    rw [hc, map_sub, ← hS.relBd_eq A B (n + 1) n y, hy', sub_self]
  have hca := hS.ker_proj A B n c hρc
  have hcyc : bd B n (n - 1) c = 0 := by
    rw [hc, map_sub, LinearMap.mem_ker.1 z.2, hBB B hB.2, sub_zero]
  have ha : extZero B A n c ∈ LinearMap.ker (bd A n (n - 1)) := by
    rw [LinearMap.mem_ker]
    apply hS.ext_injective A B hAB (n - 1)
    rw [← bd_extZero hA.2 hAB, ← hca, hcyc, map_zero]
  have hεa : extZero A B n (extZero B A n c) ∈ LinearMap.ker (bd B n (n - 1)) := by
    rw [← hca]
    exact LinearMap.mem_ker.2 hcyc
  refine LinearMap.mem_range.2 ⟨Submodule.Quotient.mk ⟨_, ha⟩, ?_⟩
  rw [hM.incl_mk A B hA hAB n ⟨_, ha⟩ hεa, mk_eq_mk_iff]
  refine LinearMap.mem_range.2 ⟨-(extZero (B \ A) B (n + 1) y), ?_⟩
  show bd B (n + 1) n (-(extZero (B \ A) B (n + 1) y)) = extZero A B n (extZero B A n c) - z
  rw [← hca, hc, map_neg]
  abel

theorem rel_le (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V))
    (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.range (relProjHom B A n) ≤ LinearMap.ker (connHom B A n (n - 1)) := by
  intro h hh
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hh
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz := relProj_mem_ker (A := A) hA n _ z.2
  have e1 : extZero (B \ A) B n (relProj B A n z) =
      (z : Chains B n) - extZero A B n (extZero B A n z) :=
    eq_sub_of_add_eq' (hS.decomp A B n z).symm
  have key : connChain B A n (n - 1) (relProj B A n z) =
      bd A n (n - 1) (-(extZero B A n z)) := by
    show extZero B A (n - 1) (bd B n (n - 1) (extZero (B \ A) B n (relProj B A n z))) = _
    rw [e1, map_sub, LinearMap.mem_ker.1 z.2, bd_extZero hA.2 hAB, zero_sub, map_neg, map_neg,
      hS.res_ext A B hAB]
  -- so `connChain (ρ z)` is a boundary of `A`, hence (by `∂ ∘ ∂ = 0`) a cycle of `A`
  have hx1 : connChain B A n (n - 1) (relProj B A n z) ∈ LinearMap.ker (bd A (n - 1) (n - 1 - 1)) := by
    rw [LinearMap.mem_ker, key]
    exact hBB A hA.2 n (n - 1) (n - 1 - 1) _
  have hc := hM.conn_spec A B hA hB hAB n (n - 1) (by ring)
  rw [LinearMap.mem_ker, hM.proj_mk A B hA hAB n z hz, hc.2 ⟨_, hz⟩ hx1, mk_eq_zero_iff]
  show connChain B A n (n - 1) (relProj B A n z) ∈ _
  rw [key]
  exact bd_mem_range_congr A n (n - 1 + 1) (n - 1) (by ring) _

theorem rel_ge (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V)) (hA : IsComplex A)
    (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.ker (connHom B A n (n - 1)) ≤ LinearMap.range (relProjHom B A n) := by
  intro h hh
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have hc := hM.conn_spec A B hA hB hAB n (n - 1) (by ring)
  have hx1 := hc.1 x x.2
  rw [LinearMap.mem_ker, hc.2 x hx1, mk_eq_zero_iff] at hh
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hh
  obtain ⟨b, hb⟩ := exists_bd_congr A n (n - 1 + 1) (n - 1) (by ring) y
  have hb' : bd A n (n - 1) b = connChain B A n (n - 1) x := hb.trans hy
  have hlift := hS.bd_lift A B n (n - 1) (n - 1) rfl x (LinearMap.mem_ker.1 x.2)
  have hzc : extZero (B \ A) B n x - extZero A B n b ∈ LinearMap.ker (bd B n (n - 1)) := by
    rw [LinearMap.mem_ker, map_sub, hlift, bd_extZero hA.2 hAB, hb', sub_self]
  have hρ : relProj B A n (extZero (B \ A) B n x - extZero A B n b) = x := by
    rw [map_sub, hS.proj_lift, hS.proj_ext, sub_zero]
  have hz : relProj B A n (extZero (B \ A) B n x - extZero A B n b) ∈
      LinearMap.ker (relBd B A n (n - 1)) := by
    rw [hρ]
    exact x.2
  refine LinearMap.mem_range.2 ⟨Submodule.Quotient.mk ⟨_, hzc⟩, ?_⟩
  rw [hM.proj_mk A B hA hAB n ⟨_, hzc⟩ hz]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hρ)

theorem exactTotal_of (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) : ExactTotalProp V := by
  intro A B hA hB hAB n
  exact le_antisymm (total_le hS hM A B hA hAB n) (total_ge hBB hS hM A B hA hB hAB n)

theorem exactRel_of (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) : ExactRelProp V := by
  intro A B hA hB hAB n
  exact le_antisymm (rel_le hBB hS hM A B hA hB hAB n) (rel_ge hS hM A B hA hB hAB n)

end PairHomology.LesExact

private theorem isoCM {V W : Type} [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : F11.SimpIso X Y) : F1.IsCM X ↔ F1.IsCM Y := F11.Iso.siFacts.isCM V W X Y h

noncomputable def orderComplex {α : Type*} [PartialOrder α] (A : Finset α) :
    Finset (Finset α) := by
  classical
  exact A.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)

theorem mem_orderComplex {α : Type*} [PartialOrder α] {A C : Finset α} :
    C ∈ orderComplex A ↔ C ⊆ A ∧ ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x := by
  classical
  simp [orderComplex]

theorem union_chain_iff {α : Type*} [PartialOrder α] [DecidableEq α] {A C D : Finset α}
    (sep : ∀ x ∈ C, ∀ y ∈ D, x ≤ y) :
    C ∪ D ∈ orderComplex A ↔ C ∈ orderComplex A ∧ D ∈ orderComplex A := by
  classical
  simp only [mem_orderComplex, Finset.union_subset_iff, Finset.mem_union]
  grind

theorem pivot_chain_iff {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] {A C : Finset α} {v : α} (hv : v ∈ A) (hcv : v ∉ C) :
    insert v C ∈ orderComplex A ↔
      ∃ L ∈ orderComplex (A.filter (· < v)), ∃ U ∈ orderComplex (A.filter (v < ·)), C = L ∪ U := by
  classical
  constructor
  · intro h
    obtain ⟨ha, hc⟩ := mem_orderComplex.mp h
    have hA : C ⊆ A := fun x hx => ha (Finset.mem_insert_of_mem hx)
    have hC : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x := fun x hx y hy =>
      hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    refine ⟨C.filter (· < v), mem_orderComplex.mpr ⟨?_, ?_⟩,
      C.filter (v < ·), mem_orderComplex.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hx, hvx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA hx, hvx⟩
    · intro x hx y hy
      exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · intro x hx
      obtain ⟨hx, hvx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA hx, hvx⟩
    · intro x hx y hy
      exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hne : x ≠ v := fun he => hcv (he ▸ hx)
        rcases hc x (Finset.mem_insert_of_mem hx) v (Finset.mem_insert_self ..) with h | h
        · exact Or.inl ⟨hx, lt_of_le_of_ne h hne⟩
        · exact Or.inr ⟨hx, lt_of_le_of_ne h (Ne.symm hne)⟩
      · rintro (h | h) <;> exact h.1
  · rintro ⟨L, hL, U, hU, rfl⟩
    obtain ⟨hLa, hLc⟩ := mem_orderComplex.mp hL
    obtain ⟨hUa, hUc⟩ := mem_orderComplex.mp hU
    have hl : ∀ x ∈ L, x < v := fun x hx => (Finset.mem_filter.mp (hLa hx)).2
    have hu : ∀ x ∈ U, v < x := fun x hx => (Finset.mem_filter.mp (hUa hx)).2
    have hvL : L ∈ orderComplex A := mem_orderComplex.mpr
      ⟨fun x hx => (Finset.mem_filter.mp (hLa hx)).1, hLc⟩
    have hvU : U ∈ orderComplex A := mem_orderComplex.mpr
      ⟨fun x hx => (Finset.mem_filter.mp (hUa hx)).1, hUc⟩
    have H := mem_orderComplex.mp ((union_chain_iff (fun x hx y hy =>
      (lt_trans (hl x hx) (hu y hy)).le)).mpr ⟨hvL, hvU⟩)
    apply mem_orderComplex.mpr
    refine ⟨Finset.insert_subset hv H.1, ?_⟩
    intro x hx y hy
    have hcomp (z : α) (hz : z ∈ L ∪ U) : v ≤ z ∨ z ≤ v := by
      rcases Finset.mem_union.mp hz with h | h
      · exact Or.inr (hl _ h).le
      · exact Or.inl (hu _ h).le
    have hx' := Finset.mem_insert.mp hx
    have hy' := Finset.mem_insert.mp hy
    rcases hx' with ex | hLx <;> rcases hy' with ey | hLy
    · rw [ex, ey]; exact Or.inl le_rfl
    · rw [ex]; exact hcomp y hLy
    · rw [ey]; exact (hcomp x hLx).symm
    · exact H.2 x hLx y hLy

theorem link_pivot_iff {α : Type*} [PartialOrder α] [DecidableLT α] (ord : LinearOrder α)
    {A C : Finset α} {v : α} (hv : v ∈ A) :
    C ∈ @F1.link α ord (orderComplex A) {v} ↔
      ∃ L ∈ orderComplex (A.filter (· < v)), ∃ U ∈ orderComplex (A.filter (v < ·)), C = L ∪ U := by
  classical
  have hd (L U : Finset α) (hl : L ∈ orderComplex (A.filter (· < v)))
      (hu : U ∈ orderComplex (A.filter (v < ·))) : v ∉ L ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hl).1 h)).2
    · exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hu).1 h)).2
  simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_singleton]
  constructor
  · rintro ⟨_, hn, hc⟩
    exact (pivot_chain_iff hv hn).mp hc
  · intro h
    obtain ⟨L, hl, U, hu, he⟩ := h
    have hn : v ∉ C := he ▸ hd L U hl hu
    have hc := (pivot_chain_iff hv hn).mpr ⟨L, hl, U, hu, he⟩
    obtain ⟨ha, hch⟩ := mem_orderComplex.mp hc
    exact ⟨mem_orderComplex.mpr ⟨fun x hx => ha (Finset.mem_insert_of_mem hx),
      fun x hx y hy => hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)⟩, hn, hc⟩

theorem orderComplex_isComplex {α : Type*} [PartialOrder α] (A : Finset α) :
    F1.IsComplex (orderComplex A) := by
  constructor
  · exact mem_orderComplex.mpr ⟨Finset.empty_subset _, by simp⟩
  · intro a ha b hb
    obtain ⟨hA, hch⟩ := mem_orderComplex.mp ha
    exact mem_orderComplex.mpr ⟨hb.trans hA, fun x hx y hy => hch x (hb hx) y (hb hy)⟩

private theorem link_erase {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) {C : Finset α} {v : α} (hv : v ∈ C) :
    F1.link (F1.link K {v}) (C.erase v) = F1.link K C := by
  classical
  ext T
  have he : C.erase v ∪ {v} = C := by simp [hv]
  have hs (T : Finset α) (h : T ∪ C ∈ K) (D : Finset α) (hD : D ⊆ T ∪ C) :=
    hK.2 _ h _ hD
  simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨⟨hT, hvT, _⟩, hd, _, _, hu⟩
    refine ⟨hT, ?_, ?_⟩
    · rw [← he, Finset.disjoint_union_right]
      exact ⟨hd, Finset.disjoint_singleton_right.mpr hvT⟩
    · simpa only [Finset.union_assoc, he] using hu
  · rintro ⟨hT, hd, hTC⟩
    have hd' := hd
    rw [← he, Finset.disjoint_union_right] at hd'
    have hdis := Finset.disjoint_singleton_right.mp hd'.2
    have hsing : ({v} : Finset α) ⊆ C := Finset.singleton_subset_iff.mpr hv
    refine ⟨⟨hT, hdis, hs T hTC _ (Finset.union_subset_union_right hsing)⟩, hd'.1,
      hs T hTC _ (Finset.union_subset_union_right (Finset.erase_subset _ _)), ?_, ?_⟩
    · simp [hdis]
    · simpa only [Finset.union_assoc, he] using hTC

theorem cm_of_vertex_links {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) (hH : ∀ i < F1.dim K, Subsingleton (F1.homology K i))
    (hV : ∀ v : α, {v} ∈ K → F1.IsCM (F1.link K {v})) : F1.IsCM K := by
  classical
  refine ⟨hK, ?_⟩
  intro C hC i hi
  rcases C.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · subst C
    have h : F1.link K ∅ = K := by ext T; simp [F1.link]
    rw [h] at hi ⊢
    exact hH i hi
  · have hvC : ({v} : Finset α) ⊆ C := Finset.singleton_subset_iff.mpr hv
    have hpair : C.erase v ∈ F1.link K {v} := by
      simp [F1.link, hv, hC, hK.2 _ hC _ (Finset.erase_subset v C)]
    rw [← link_erase hK hv] at hi ⊢
    exact (hV v (hK.2 _ hC _ hvC)).2 _ hpair i hi

private theorem in_verts {α : Type*} [LinearOrder α] {K : Finset (Finset α)} {a : α} :
    F1.IsComplex K → (a ∈ F11.verts K ↔ ∃ C ∈ K, a ∈ C) := by
  intro hK
  constructor
  · intro h
    exact Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  · rintro ⟨C, hC, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hC, ha⟩,
      hK.2 C hC {a} (Finset.singleton_subset_iff.mpr ha)⟩

theorem simpIso_of_maps {α β : Type} [LinearOrder α] [LinearOrder β]
    {K : Finset (Finset α)} {J : Finset (Finset β)} (hK : F1.IsComplex K) (hJ : F1.IsComplex J) (f : α → β) (g : β → α)
    (hf : ∀ C ∈ K, C.image f ∈ J) (hg : ∀ D ∈ J, D.image g ∈ K)
    (hgf : ∀ C ∈ K, ∀ x ∈ C, g (f x) = x) (hfg : ∀ D ∈ J, ∀ y ∈ D, f (g y) = y) :
    F11.SimpIso K J := by
  classical
  let e : (↥(F11.verts K)) ≃ (↥(F11.verts J)) := {
    toFun := fun x => ⟨f x, by
      obtain ⟨C, hc, hx⟩ := (in_verts hK).mp x.2
      exact (in_verts hJ).mpr ⟨_, hf C hc, Finset.mem_image_of_mem _ hx⟩⟩
    invFun := fun y => ⟨g y, by
      obtain ⟨D, hd, hy⟩ := (in_verts hJ).mp y.2
      exact (in_verts hK).mpr ⟨_, hg D hd, Finset.mem_image_of_mem _ hy⟩⟩
    left_inv := fun x => Subtype.ext (by
      obtain ⟨C, hc, hx⟩ := (in_verts hK).mp x.2
      exact hgf C hc x hx)
    right_inv := fun y => Subtype.ext (by
      obtain ⟨D, hd, hy⟩ := (in_verts hJ).mp y.2
      exact hfg D hd y hy) }
  refine ⟨e, fun C hc x hx => (in_verts hK).mpr ⟨C, hc, hx⟩,
    fun D hd y hy => (in_verts hJ).mpr ⟨D, hd, hy⟩, ?_⟩
  intro S
  let C := S.map (Function.Embedding.subtype fun x => x ∈ F11.verts K)
  have heq : (S.map e.toEmbedding).map (Function.Embedding.subtype fun y => y ∈ F11.verts J) =
      C.image f := by simp [C, e, Finset.map_eq_image, Finset.image_image, Function.comp_def]
  rw [heq]
  change C ∈ K ↔ C.image f ∈ J
  refine ⟨hf C, fun h => ?_⟩
  have invC : ∀ x ∈ C, g (f x) = x := by
    intro x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨C', hC', hx'⟩ := (in_verts hK).mp x'.2
    exact hgf C' hC' _ hx'
  have he : (C.image f).image g = C := by
    rw [Finset.image_image]
    calc
      _ = C.image id := Finset.image_congr (fun x hx => invC x hx)
      _ = C := Finset.image_id
  exact he ▸ hg _ h

private theorem link_complex {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) {C : Finset α} (hc : C ∈ K) : F1.IsComplex (F1.link K C) := by
  classical
  constructor
  · simp [F1.link, hK.1, hc]
  · intro a ha t ht
    obtain ⟨ha, hd, hu⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hK.2 a ha t ht, hd.mono_left ht,
      hK.2 _ hu _ (Finset.union_subset_union_left ht)⟩

private def tagL {α : Type} (x : α) : Lex (Sum α α) := toLex (.inl x)
private def tagR {α : Type} (x : α) : Lex (Sum α α) := toLex (.inr x)
private def untag {α : Type} (z : Lex (Sum α α)) : α := (ofLex z).elim id id

private theorem mem_joinFace {α : Type} {L U : Finset α} {z : Lex (Sum α α)} :
    z ∈ F2.joinFace L U ↔ (∃ x ∈ L, tagL x = z) ∨ (∃ y ∈ U, tagR y = z) := by
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hz
    rcases Finset.mem_disjSum.mp hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Finset.mem_map.mpr ⟨.inl x, Finset.mem_disjSum.mpr (Or.inl ⟨x, hx, rfl⟩), rfl⟩
    · exact Finset.mem_map.mpr ⟨.inr y, Finset.mem_disjSum.mpr (Or.inr ⟨y, hy, rfl⟩), rfl⟩

private theorem cm_pivot_join {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) {A : Finset α} {v : α} (hv : v ∈ A)
    (hL : @F1.IsCM α ord (orderComplex (A.filter (· < v))))
    (hU : @F1.IsCM α ord (orderComplex (A.filter (v < ·)))) :
    @F1.IsCM α ord (@F1.link α ord (orderComplex A) {v}) := by
  classical
  let L := A.filter (· < v)
  let U := A.filter (v < ·)
  let X := @F1.link α ord (orderComplex A) {v}
  let Y := @F2.join α α ord ord (orderComplex L) (orderComplex U)
  let ord' : LinearOrder (Lex (Sum α α)) := by letI := ord; infer_instance
  have hY : @F1.IsCM _ ord' Y :=
    @F2.join_isCM α α ord ord _ _ (orderComplex L) (orderComplex U) hL hU
  have hX : F1.IsComplex X := by
    apply @link_complex _ ord _ (orderComplex_isComplex A)
    exact mem_orderComplex.mpr ⟨Finset.singleton_subset_iff.mpr hv, by simp⟩
  let f := fun x : α => if x < v then tagL x else tagR x
  have lo {C : Finset α} (h : C ∈ orderComplex L) {x} (hx : x ∈ C) : x < v :=
    (Finset.mem_filter.mp ((mem_orderComplex.mp h).1 hx)).2
  have up {D : Finset α} (h : D ∈ orderComplex U) {x} (hx : x ∈ D) : v < x :=
    (Finset.mem_filter.mp ((mem_orderComplex.mp h).1 hx)).2
  have hjoin (D : Finset (Lex (Sum α α))) (h : D ∈ Y) :
      ∃ a ∈ orderComplex L, ∃ b ∈ orderComplex U, F2.joinFace a b = D := by
    obtain ⟨⟨a, b⟩, hab, eq⟩ := Finset.mem_image.mp h
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, eq⟩
  have he : @F11.SimpIso α ord _ ord' X Y := by
    apply @simpIso_of_maps _ _ ord ord' _ _ hX hY.1 f untag
    · intro C hC
      obtain ⟨a, ha, b, hb, rfl⟩ := (link_pivot_iff ord hv).mp hC
      refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      change F2.joinFace a b = (a ∪ b).image f
      ext q
      rw [mem_joinFace]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, by simp [f, lo ha hx]⟩
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, by simp [f, (up hb hx).asymm]⟩
      · intro hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        rcases Finset.mem_union.mp hx with h | h
        · exact Or.inl ⟨x, h, by simp [f, lo ha h]⟩
        · exact Or.inr ⟨x, h, by simp [f, (up hb h).asymm]⟩
    · intro D hD
      obtain ⟨a, ha, b, hb, rfl⟩ := hjoin D hD
      apply (link_pivot_iff ord hv).mpr
      refine ⟨a, ha, b, hb, ?_⟩
      ext x
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        rcases mem_joinFace.mp hq with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Finset.mem_union_left _ hy
        · exact Finset.mem_union_right _ hy
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_image.mpr ⟨tagL x, mem_joinFace.mpr (Or.inl ⟨x, h, rfl⟩), rfl⟩
        · exact Finset.mem_image.mpr ⟨tagR x, mem_joinFace.mpr (Or.inr ⟨x, h, rfl⟩), rfl⟩
    · intro _ _ x _
      by_cases hx : x < v <;> simp [f, hx, untag, tagL, tagR]
    · intro D hD q hq
      obtain ⟨a, ha, b, hb, rfl⟩ := hjoin D hD
      rcases mem_joinFace.mp hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · change (if x < v then tagL x else tagR x) = tagL x
        simp [lo ha hx]
      · change (if x < v then tagL x else tagR x) = tagR x
        simp [(up hb hx).asymm]
  exact (@isoCM α _ ord ord' X Y he).mpr hY

noncomputable def openRange {α : Type*} [PartialOrder α]
    (A : Finset α) (lo hi : Option α) : Finset α := by
  classical
  exact A.filter (fun x => (∀ a ∈ lo, a < x) ∧ ∀ b ∈ hi, x < b)

theorem mem_openRange {α : Type*} [PartialOrder α] {A : Finset α} {lo hi : Option α} {x : α} :
    x ∈ openRange A lo hi ↔ x ∈ A ∧ (∀ a ∈ lo, a < x) ∧ ∀ b ∈ hi, x < b := by
  classical
  simp [openRange]

def properBounds {α : Type*} [PartialOrder α] (A : Finset α) (lo hi : Option α) : Prop :=
  (∀ a ∈ lo, a ∈ A) ∧ (∀ b ∈ hi, b ∈ A) ∧ ∀ a ∈ lo, ∀ b ∈ hi, a < b

theorem cm_each_open_range {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) (A : Finset α)
    (H : ∀ lo hi, properBounds A lo hi → @F11.LowerVanishing α ord (orderComplex (openRange A lo hi))) :
    ∀ lo hi, properBounds A lo hi → @F1.IsCM α ord (orderComplex (openRange A lo hi)) := by
  classical
  have main (n : ℕ) : ∀ lo hi, (openRange A lo hi).card = n → properBounds A lo hi →
      @F1.IsCM α ord (orderComplex (openRange A lo hi)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro lo hi hn hab
      let I := openRange A lo hi
      apply @cm_of_vertex_links α ord _ (orderComplex_isComplex I) (H lo hi hab)
      intro v hv
      have hvI : v ∈ I := (mem_orderComplex.mp hv).1 (Finset.mem_singleton_self _)
      obtain ⟨hvA, hlv, hvu⟩ := mem_openRange.mp hvI
      have h1 : I.filter (· < v) = openRange A lo (some v) := by
        ext x
        simp only [Finset.mem_filter, I, mem_openRange, Option.mem_some_iff]
        constructor
        · rintro ⟨⟨hx, hl, hu⟩, hv'⟩
          exact ⟨hx, hl, by simpa using hv'⟩
        · rintro ⟨hx, hl, hv'⟩
          have hlt : x < v := hv' v rfl
          exact ⟨⟨hx, hl, fun b hb => lt_trans hlt (hvu b hb)⟩, hlt⟩
      have h2 : I.filter (v < ·) = openRange A (some v) hi := by
        ext x
        simp only [Finset.mem_filter, I, mem_openRange, Option.mem_some_iff]
        constructor
        · rintro ⟨⟨hx, hl, hu⟩, hv'⟩
          exact ⟨hx, by simpa using hv', hu⟩
        · rintro ⟨hx, hv', hu⟩
          have hlt : v < x := hv' v rfl
          exact ⟨⟨hx, fun a ha => lt_trans (hlv a ha) hlt, hu⟩, hlt⟩
      have smaller (p : α → Prop) [DecidablePred p] (hp : ¬ p v) :
          (I.filter p).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro he
        have hv' : v ∈ I.filter p := he.symm ▸ hvI
        exact hp (Finset.mem_filter.mp hv').2
      apply cm_pivot_join ord hvI
      · rw [h1]
        apply ih _ (h1 ▸ smaller (· < v) (lt_irrefl v)) lo (some v) rfl
        exact ⟨hab.1, by simpa using hvA, by simpa using hlv⟩
      · rw [h2]
        apply ih _ (h2 ▸ smaller (v < ·) (lt_irrefl v)) (some v) hi rfl
        exact ⟨by simpa using hvA, hab.2.1, by simpa using hvu⟩
  exact fun lo hi hb => main _ lo hi rfl hb

theorem cm_of_open_ranges {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) (A : Finset α)
    (H : ∀ lo hi, properBounds A lo hi → @F11.LowerVanishing α ord (orderComplex (openRange A lo hi))) :
    @F1.IsCM α ord (orderComplex A) := by
  have e : openRange A none none = A := by ext; simp [mem_openRange]
  simpa only [e] using cm_each_open_range ord A H none none (by simp [properBounds])

theorem vanishing_of_partition {V : Type} [LinearOrder V] [Fintype V] {I : Type*} [PartialOrder I]
    {K : Finset (Finset V)} (hK : F1.IsComplex K) (d : ℤ)
    (label : Finset V → I) (pivot : I → Option V)
    (mono : ∀ A ∈ K, ∀ B ∈ K, A ⊆ B → label A ≤ label B)
    (ins : ∀ A ∈ K, ∀ v, pivot (label A) = some v → v ∉ A →
      insert v A ∈ K ∧ label (insert v A) = label A)
    (del : ∀ A ∈ K, ∀ v, pivot (label A) = some v → v ∈ A → label (A.erase v) = label A)
    (terminal : ∀ A ∈ K, pivot (label A) = none → (A.card : ℤ) = d + 1) :
    ∀ i, i ≠ d → Subsingleton (F1.homology K i) := by
  classical
  let M := (K ×ˢ K).filter (fun p =>
    ∃ v, pivot (label p.1) = some v ∧ v ∉ p.1 ∧ insert v p.1 = p.2)
  have mem {A B} : (A,B) ∈ M ↔ A ∈ K ∧ B ∈ K ∧
      ∃ v, pivot (label A) = some v ∧ v ∉ A ∧ insert v A = B := by
    simp [M, and_assoc]
  have mate {A B} (h : (A, B) ∈ M) :
      ∃ v, pivot (label A) = some v ∧ pivot (label B) = some v ∧ v ∉ A ∧
        v ∈ B ∧ insert v A = B ∧ B.erase v = A := by
    obtain ⟨ha, _, v, hp, hv, rfl⟩ := mem.mp h
    exact ⟨v, hp, (ins A ha v hp hv).2 ▸ hp, hv, Finset.mem_insert_self .., rfl,
      Finset.erase_insert hv⟩
  have hm : F2.IsMatching K M := by
    constructor
    · rintro ⟨A, B⟩ hh
      obtain ⟨ha, hb, v, hp, hv, rfl⟩ := mem.mp hh
      exact ⟨ha, hb, Finset.subset_insert _ _, Finset.card_insert_of_notMem hv⟩
    · intro A _
      apply Finset.card_le_one.mpr
      rintro ⟨x,y⟩ hx ⟨u,w⟩ hu
      obtain ⟨hx', hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hu', hu⟩ := Finset.mem_filter.mp hu
      obtain ⟨i, hi, hi', hix, hiy, hxy, hxy'⟩ := mate hx'
      obtain ⟨j, hj, hj', hju, hjw, huw, huw'⟩ := mate hu'
      rcases hx with hx | hx <;> rcases hu with hu | hu <;> dsimp at hx hu <;> grind
  let weight (A : Finset V) : ℕ := match pivot (label A) with
    | none => 2 * A.card
    | some v => if v ∈ A then 2 * (A.card - 1) else 2 * A.card + 1
  let lt' (A B : Finset V) := label B < label A ∨ label B = label A ∧ weight B < weight A
  have desc {A B} (e : F2.HasseEdge K M A B) : lt' A B := by
    obtain ⟨ha, hb, he | he⟩ := e
    · obtain ⟨_, _, v, hp, hv, rfl⟩ := mem.mp he.2
      have hi := (ins A ha v hp hv).2
      exact Or.inr ⟨hi, by simp [weight, hi, hp, hv]⟩
    · obtain ⟨⟨hBA, hcard⟩, hnot⟩ := he
      have hmono := mono B hb A ha hBA
      rcases hmono.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        cases hp : pivot (label A) with
        | none => simp [weight, heq, hp, hcard]
        | some v =>
          by_cases hA : v ∈ A
          · by_cases hB : v ∈ B
            · have hpos : 0 < B.card := Finset.card_pos.mpr ⟨v, hB⟩
              simp only [weight, heq, hp, hA, hB, if_true]
              omega
            · have hs : insert v B ⊆ A := Finset.insert_subset hA hBA
              have he : insert v B = A := Finset.eq_of_subset_of_card_le hs
                (by rw [Finset.card_insert_of_notMem hB, hcard])
              exact (hnot (mem.mpr ⟨hb, ha, v, heq ▸ hp, hB, he⟩)).elim
          · have hB : v ∉ B := fun hv => hA (hBA hv)
            simp [weight, heq, hp, hA, hB, hcard]
  have ac : F2.IsAcyclic K M := by
    intro A h
    have path {x y} (p : Relation.TransGen (F2.HasseEdge K M) x y) : lt' x y := by
      induction p with
      | single e => exact desc e
      | tail _ e ih =>
        have h := desc e
        change _ ∨ _ ∧ _ at h ih ⊢
        rcases ih with h₁ | ⟨h₁, h₁'⟩ <;> rcases h with h₂ | ⟨h₂, h₂'⟩
        · exact Or.inl (lt_trans h₂ h₁)
        · exact Or.inl (h₂.symm ▸ h₁)
        · exact Or.inl (h₁ ▸ h₂)
        · exact Or.inr ⟨h₂.trans h₁, lt_trans h₂' h₁'⟩
    have hn := path h
    exact hn.elim (lt_irrefl _) (fun p => lt_irrefl _ p.2)
  apply (F2.morse_homology K hK M hm ac d ?_).1
  intro A hA
  simp only [F2.critical, Finset.mem_filter] at hA
  obtain ⟨ha, hc⟩ := hA
  apply terminal A ha
  cases hp : pivot (label A) with
  | none => rfl
  | some v =>
    exfalso
    by_cases hv : v ∈ A
    · have hd := del A ha v hp hv
      have hmem : (A.erase v, A) ∈ M := mem.mpr
        ⟨hK.2 A ha _ (Finset.erase_subset _ _), ha, v, hd ▸ hp, Finset.notMem_erase _ _, Finset.insert_erase hv⟩
      exact (hc _ hmem).2 rfl
    · have hmem : (A, insert v A) ∈ M := mem.mpr
        ⟨ha, (ins A ha v hp hv).1, v, hp, hv, rfl⟩
      exact (hc _ hmem).1 rfl

private theorem chain_greatest {V : Type*} [PartialOrder V] {C : Finset V} (hn : C.Nonempty)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ a ∈ C, ∀ x ∈ C, x ≤ a := by
  classical
  induction C using Finset.induction_on with
  | empty => simp at hn
  | @insert a C _ ih =>
    by_cases he : C.Nonempty
    · obtain ⟨b, hb, hmax⟩ := ih he (fun x hx y hy =>
        h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases h a (Finset.mem_insert_self ..) b (Finset.mem_insert_of_mem hb) with hab | hba
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hab
        · exact hmax x hx
      · refine ⟨a, Finset.mem_insert_self .., fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (hmax x hx).trans hba
    · have hz : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [hz]

structure Parts {V : Type} [DecidableEq V] (S : Finset V → Prop) (k : ℕ) where
  key : Finset V → Finset (Finset V)
  pivot : Finset V → Option V
  monotone : ∀ A, S A → ∀ B, S B → A ⊆ B → key A ⊆ key B
  same : ∀ A, S A → ∀ B, S B → key A = key B → pivot A = pivot B
  add : ∀ A, S A → ∀ v, pivot A = some v → v ∉ A →
    S (insert v A) ∧ key (insert v A) = key A
  erase : ∀ A, S A → ∀ v, pivot A = some v → v ∈ A →
    S (A.erase v) ∧ key (A.erase v) = key A
  terminal : ∀ A, S A → pivot A = none → A.card = k

namespace Parts
variable {V : Type} [DecidableEq V] [Fintype V] {S : Finset V → Prop} {k : ℕ}

noncomputable def fromKey {I : Type} [PartialOrder I] (key : Finset V → I)
    (p : Finset V → Option V)
    (mono : ∀ A, S A → ∀ B, S B → A ⊆ B → key A ≤ key B)
    (same : ∀ A, S A → ∀ B, S B → key A = key B → p A = p B)
    (add : ∀ A, S A → ∀ v, p A = some v → v ∉ A → S (insert v A) ∧ key (insert v A) = key A)
    (del : ∀ A, S A → ∀ v, p A = some v → v ∈ A → S (A.erase v) ∧ key (A.erase v) = key A)
    (endp : ∀ A, S A → p A = none → A.card = k) : Parts S k := by
  classical
  let K (i : I) := Finset.univ.filter (fun B => S B ∧ key B ≤ i)
  have km {i j} (h : i ≤ j) : K i ⊆ K j := by
    intro B hb
    obtain ⟨_, hs, hB⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hB.trans h⟩
  have self (A) (hA : S A) : A ∈ K (key A) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, le_rfl⟩
  refine ⟨fun A => K (key A), p, fun A hA B hB h => km (mono A hA B hB h), ?_, ?_, ?_, endp⟩
  · intro A hA B hB he
    apply same A hA B hB
    exact le_antisymm (Finset.mem_filter.mp (he ▸ self A hA)).2.2
      (Finset.mem_filter.mp (he.symm ▸ self B hB)).2.2
  · intro A hA v hp hv
    obtain ⟨h, e⟩ := add A hA v hp hv
    exact ⟨h, congrArg K e⟩
  · intro A hA v hp hv
    obtain ⟨h, e⟩ := del A hA v hp hv
    exact ⟨h, congrArg K e⟩

noncomputable def stratify {I : Type} [PartialOrder I] (f : Finset V → I)
    (mono : ∀ A, S A → ∀ B, S B → A ⊆ B → f A ≤ f B)
    (D : ∀ i, Parts (fun A => S A ∧ f A = i) k) : Parts S k := by
  classical
  let key (A : Finset V) : Lex (I × Finset (Finset V)) := toLex (f A, (D (f A)).key A)
  let p (A : Finset V) := (D (f A)).pivot A
  apply fromKey key p
  · intro A ha B hb hab
    rcases (mono A ha B hb hab).lt_or_eq with h | h
    · exact Prod.Lex.left _ _ h
    · change Prod.Lex _ _ (f A, _) (f B, _)
      rw [h]
      exact Prod.Lex.right _ ((D _).monotone _ ⟨ha, h⟩ _ ⟨hb, rfl⟩ hab)
  · intro A ha B hb he
    have e := congrArg (fun z => (ofLex z).1) he
    have e' := congrArg (fun z => (ofLex z).2) he
    change f A = f B at e
    change (D (f A)).key A = (D (f B)).key B at e'
    exact (congrArg (fun i => (D i).pivot A) e).trans ((D _).same _ ⟨ha, e⟩ _ ⟨hb, rfl⟩
      ((congrArg (fun i => (D i).key A) e).symm.trans e'))
  · intro A ha v hp hv
    obtain ⟨⟨hs, ef⟩, ek⟩ := (D (f A)).add _ ⟨ha, rfl⟩ _ hp hv
    exact ⟨hs, congrArg toLex (Prod.ext ef ((congrArg (fun i => (D i).key _) ef).trans ek))⟩
  · intro A ha v hp hv
    obtain ⟨⟨hs, ef⟩, ek⟩ := (D (f A)).erase _ ⟨ha, rfl⟩ _ hp hv
    exact ⟨hs, congrArg toLex (Prod.ext ef ((congrArg (fun i => (D i).key _) ef).trans ek))⟩
  · intro A ha hp
    exact (D (f A)).terminal _ ⟨ha, rfl⟩ hp

def toggle (v : V)
    (add : ∀ A, S A → v ∉ A → S (insert v A)) (del : ∀ A, S A → v ∈ A → S (A.erase v)) :
    Parts S k where
  key _ := ∅
  pivot _ := some v
  monotone _ _ _ _ _ := fun _ h => h
  same _ _ _ _ _ := rfl
  add A ha _ he hv := by cases he; exact ⟨add A ha hv, rfl⟩
  erase A ha _ he hv := by cases he; exact ⟨del A ha hv, rfl⟩
  terminal _ _ h := by contradiction

def fixed (h : ∀ A, S A → A.card = k) : Parts S k where
  key _ := ∅
  pivot _ := none
  monotone _ _ _ _ _ := fun _ h => h
  same _ _ _ _ _ := rfl
  add _ _ _ he := by contradiction
  erase _ _ _ he := by contradiction
  terminal A ha _ := h A ha

def congr {T : Finset V → Prop} (h : ∀ A, S A ↔ T A) (D : Parts S k) : Parts T k := by
  have e : S = T := funext fun A => propext (h A)
  exact e ▸ D

noncomputable def attach (v : V) {T : Finset V → Prop}
    (h : ∀ A, T A ↔ v ∈ A ∧ S (A.erase v)) (hn : ∀ A, S A → v ∉ A)
    (D : Parts S k) : Parts T (k+1) := by
  classical
  let key (A : Finset V) := D.key (A.erase v)
  let p (A : Finset V) := D.pivot (A.erase v)
  apply fromKey key p
  · intro A ha B hb hab
    exact D.monotone _ ((h A).mp ha).2 _ ((h B).mp hb).2 (Finset.erase_subset_erase v hab)
  · intro A ha B hb eq
    exact D.same _ ((h A).mp ha).2 _ ((h B).mp hb).2 eq
  · intro A ha u hp hu
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have huv : u ≠ v := fun e => hu (e ▸ hv)
    have he : (insert u A).erase v = insert u (A.erase v) := by ext; simp; grind
    obtain ⟨hs', eq⟩ := D.add _ hs u hp (fun h => hu (Finset.mem_of_mem_erase h))
    exact ⟨(h _).mpr ⟨Finset.mem_insert_of_mem hv, he ▸ hs'⟩, by simpa only [key, he] using eq⟩
  · intro A ha u hp hu
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have huv : u ≠ v := by
      rintro rfl
      have he := (D.add _ hs u hp (Finset.notMem_erase _ _)).1
      exact hn _ he (Finset.mem_insert_self ..)
    have he : (A.erase u).erase v = (A.erase v).erase u := by ext; simp [and_left_comm]
    obtain ⟨hs', eq⟩ := D.erase _ hs u hp (Finset.mem_erase.mpr ⟨huv, hu⟩)
    exact ⟨(h _).mpr ⟨Finset.mem_erase.mpr ⟨huv.symm, hv⟩, he ▸ hs'⟩, by simpa only [key, he] using eq⟩
  · intro A ha hp
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have := D.terminal _ hs hp
    have := Finset.card_erase_add_one hv
    omega

theorem vanish {V : Type} [Fintype V] [ord : LinearOrder V] {K : Finset (Finset V)} (hK : F1.IsComplex K)
    (D : @Parts V ord.toDecidableEq (fun A => A ∈ K) k) (i : ℤ) (hi : i ≠ (k : ℤ) - 1) :
    Subsingleton (F1.homology K i) := by
  classical
  let p (j : Finset (Finset V)) := if h : ∃ A ∈ K, D.key A = j then D.pivot h.choose else none
  have he A (ha : A ∈ K) : p (D.key A) = D.pivot A := by
    have h : ∃ B ∈ K, D.key B = D.key A := ⟨A, ha, rfl⟩
    simp only [p, dif_pos h]
    exact D.same _ h.choose_spec.1 _ ha h.choose_spec.2
  apply vanishing_of_partition hK ((k : ℤ) - 1) D.key p D.monotone ?_ ?_ ?_ i hi
  · intro A ha v hp hv
    exact D.add A ha v ((he A ha).symm.trans hp) hv
  · intro A ha v hp hv
    exact (D.erase A ha v ((he A ha).symm.trans hp) hv).2
  · intro A ha hn
    rw [D.terminal A ha ((he A ha).symm.trans hn)]
    omega

end Parts

private theorem chain_least {V : Type} [PartialOrder V] {C : Finset V} (hn : C.Nonempty)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ a ∈ C, ∀ x ∈ C, a ≤ x :=
  @chain_greatest (OrderDual V) _ C hn (fun x hx y hy => (h x hx y hy).symm)

private theorem chain_insert {V : Type} [PartialOrder V] [DecidableEq V] {A C : Finset V}
    (hc : C ∈ orderComplex A) {v : V} (hv : v ∈ A)
    (cmp : ∀ x ∈ C, x ≤ v ∨ v ≤ x) : insert v C ∈ orderComplex A := by
  obtain ⟨hA, hch⟩ := mem_orderComplex.mp hc
  apply mem_orderComplex.mpr
  refine ⟨Finset.insert_subset hv hA, ?_⟩
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
  · rw [ex, ey]; exact Or.inl le_rfl
  · rw [ex]; exact (cmp y hy).symm
  · rw [ey]; exact cmp x hx
  · exact hch x hx y hy

noncomputable def coneCoverParts {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V] [DecidableLT V]
    {A U : Finset V} {v : V} (hv : v ∈ A) (hn : v ∉ U) (hU : U ⊆ A)
    (cover : ∀ C ∈ orderComplex A, ¬ C ⊆ U → ∀ x ∈ C, v ≤ x)
    (k : ℕ) (D : Parts (fun C => C ∈ orderComplex U) (k+1))
    (L : Parts (fun C => C ∈ orderComplex (U.filter (v < ·))) k) :
    Parts (fun C => C ∈ orderComplex A) (k+1) := by
  classical
  let outside (C : Finset V) := decide (¬ C ⊆ U)
  have mono (C E : Finset V) (h : C ⊆ E) : outside C ≤ outside E := by
    by_cases he : E ⊆ U
    · simp [outside, he, h.trans he]
    · simp [outside, he]
  apply Parts.stratify outside (fun _ _ _ _ h => mono _ _ h)
  intro j
  cases j with
  | false =>
    apply Parts.congr _ D
    intro C
    simp only [outside, decide_eq_false_iff_not, not_not, mem_orderComplex]
    exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans hU, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
  | true =>
    let tail (C : Finset V) := outside (C.erase v)
    apply Parts.stratify tail (fun C _ E _ h => mono _ _ (Finset.erase_subset_erase _ h))
    intro j
    cases j with
    | true =>
      apply Parts.toggle v
      · rintro C ⟨⟨hc, ho⟩, ht⟩ hnv
        have hno : ¬C ⊆ U := of_decide_eq_true ho
        refine ⟨⟨chain_insert hc hv (fun x hx => Or.inr (cover C hc hno x hx)), ?_⟩, ?_⟩
        · exact decide_eq_true (fun hs => hn (hs (Finset.mem_insert_self ..)))
        · simpa only [tail, Finset.erase_insert hnv] using ho
      · rintro C ⟨⟨hc, _⟩, ht⟩ _
        exact ⟨⟨(orderComplex_isComplex A).2 _ hc _ (Finset.erase_subset _ _), ht⟩, by simp [tail, ht] at *⟩
    | false =>
      apply Parts.attach v _ _ L
      · intro C
        simp only [outside, tail, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
        constructor
        · rintro ⟨⟨hc, ho⟩, ht⟩
          have hvc : v ∈ C := by by_contra h; exact ho (by simpa [Finset.erase_eq_of_notMem h] using ht)
          refine ⟨hvc, mem_orderComplex.mpr ⟨?_, ?_⟩⟩
          · intro x hx
            exact Finset.mem_filter.mpr ⟨ht hx, lt_of_le_of_ne (cover C hc ho x (Finset.mem_of_mem_erase hx))
              (Finset.mem_erase.mp hx).1.symm⟩
          · intro x hx y hy
            exact (mem_orderComplex.mp hc).2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
        · rintro ⟨hvc, ht⟩
          have hu (x) (hx : x ∈ C.erase v) := Finset.mem_filter.mp ((mem_orderComplex.mp ht).1 hx)
          have hCA : C.erase v ∈ orderComplex A := mem_orderComplex.mpr
            ⟨fun x hx => hU (hu x hx).1, (mem_orderComplex.mp ht).2⟩
          refine ⟨⟨Finset.insert_erase hvc ▸ chain_insert hCA hv (fun x hx => Or.inr (hu x hx).2.le),
            fun hs => hn (hs hvc)⟩, fun x hx => (hu x hx).1⟩
      · intro C hC hvc
        exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hC).1 hvc)).2

noncomputable def coneParts {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V]
    (A : Finset V) (v : V) (hv : v ∈ A) (hle : ∀ x ∈ A, v ≤ x) (k : ℕ) :
    Parts (fun C => C ∈ orderComplex A) k :=
  Parts.toggle v (fun C hC _ => chain_insert hC hv (fun x hx => Or.inr (hle x ((mem_orderComplex.mp hC).1 hx))))
    (fun C hC _ => (orderComplex_isComplex A).2 _ hC _ (Finset.erase_subset _ _))

private noncomputable def generated {V : Type} [PartialOrder V] (I B : Finset V) : Finset V := by
  classical exact I.filter (fun x => ∃ a ∈ B, a ≤ x)

private theorem mem_generated {V : Type} [PartialOrder V] {I B : Finset V} {x : V} :
    x ∈ generated I B ↔ x ∈ I ∧ ∃ a ∈ B, a ≤ x := by classical simp [generated]

theorem atomParts {V L : Type} [PartialOrder V] [Fintype V] [DecidableEq V] [DecidableLT V]
    [LinearOrder L] (I B : Finset V) (s : V → L) (k : ℕ)
    (anti : ∀ a ∈ B, ∀ b ∈ B, a ≤ b → a = b)
    (inj : Set.InjOn s (B : Set V)) (sub : B ⊆ I) (hn : B.Nonempty)
    (cover : ∀ x ∈ I, ∃ a ∈ B, a ≤ x)
    (links : ∀ a ∈ B, (B.filter (fun x => s x < s a)).Nonempty →
      Nonempty (Parts (fun C => C ∈ orderComplex
        ((generated I (B.filter (fun x => s x < s a))).filter (a < ·))) k)) :
    Nonempty (Parts (fun C => C ∈ orderComplex I) (k+1)) := by
  classical
  have full : generated I B = I := by ext x; rw [mem_generated]; exact ⟨And.left, fun h => ⟨h, cover x h⟩⟩
  rw [← full]
  suffices go : ∀ S ⊆ B, S.Nonempty → (∀ a ∈ S, ∀ x ∈ B, s x < s a → x ∈ S) →
      Nonempty (Parts (fun C => C ∈ orderComplex (generated I S)) (k+1)) from
    go B (fun _ h => h) hn (fun _ _ _ h _ => h)
  intro S
  induction S using Finset.strongInductionOn
  case _ S ih =>
    intro hS hne hlower
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image s hne
    let Z := S.erase a
    have hZ : Z = B.filter (fun x => s x < s a) := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp hx
        exact ⟨hS hxS, lt_of_le_of_ne (hmax x hxS) (fun e => hxa (inj (hS hxS) (hS ha) e))⟩
      · rintro ⟨hx, hlt⟩
        exact Finset.mem_erase.mpr ⟨fun e => (ne_of_lt hlt) (congrArg s e), hlower a ha x hx hlt⟩
    have haA : a ∈ generated I S := mem_generated.mpr ⟨sub (hS ha), a, ha, le_rfl⟩
    by_cases hnZ : Z.Nonempty
    · have hZU : Z ⊆ S := Finset.erase_subset _ _
      obtain ⟨old⟩ := ih Z (Finset.erase_ssubset ha) (hZU.trans hS) hnZ (by
        intro y hy x hx hxy
        rw [hZ, Finset.mem_filter] at hy ⊢
        exact ⟨hx, hxy.trans hy.2⟩)
      have hlink := links a (hS ha) (hZ ▸ hnZ)
      rw [← hZ] at hlink
      refine ⟨coneCoverParts haA ?_ ?_ ?_ k old hlink.some⟩
      · intro h
        obtain ⟨_, b, hb, hba⟩ := mem_generated.mp h
        exact (Finset.mem_erase.mp hb).1 (anti b (hS (hZU hb)) a (hS ha) hba)
      · intro x hx
        obtain ⟨hI, b, hb, hbx⟩ := mem_generated.mp hx
        exact mem_generated.mpr ⟨hI, b, hZU hb, hbx⟩
      · intro C hc hnot
        obtain ⟨hA, hcomp⟩ := mem_orderComplex.mp hc
        have hnon : C.Nonempty := by by_contra! he; exact hnot (by simp [he])
        obtain ⟨x, hx, hm⟩ := chain_least hnon hcomp
        obtain ⟨_, b, hb, hbx⟩ := mem_generated.mp (hA hx)
        by_cases e : b = a
        · exact fun y hy => (e ▸ hbx).trans (hm y hy)
        · exfalso
          apply hnot
          intro y hy
          exact mem_generated.mpr ⟨(mem_generated.mp (hA hy)).1, b, Finset.mem_erase.mpr ⟨e, hb⟩, hbx.trans (hm y hy)⟩
    · exact ⟨coneParts _ a haA (fun x hx => by
        obtain ⟨_, b, hb, hbx⟩ := mem_generated.mp hx
        by_cases e : b = a
        · exact e ▸ hbx
        · exact (hnZ ⟨b, Finset.mem_erase.mpr ⟨e, hb⟩⟩).elim) _⟩

private noncomputable def selection {V : Type} [DecidableEq V] (Ω X P : Finset V)
    (rs : List ℕ) : Finset (Finset V) := by
  classical exact Ω.powerset.filter (fun Y => X ⊆ Y ∧ Y.card ∈ rs ∧ ∃ i ∈ Y, i ∈ P)

private theorem mem_selection {V : Type} [DecidableEq V] {Ω X P Y : Finset V} {rs : List ℕ} :
    Y ∈ selection Ω X P rs ↔ Y ⊆ Ω ∧ X ⊆ Y ∧ Y.card ∈ rs ∧ ∃ i ∈ Y, i ∈ P := by
  classical simp [selection, and_assoc]

private theorem min_selection {V : Type} [DecidableEq V] {Ω X P Y : Finset V} {r : ℕ}
    (hXY : X ⊆ Y) (hY : Y ⊆ Ω) (hr : X.card < r) (hrY : r ≤ Y.card) (hit : ∃ i ∈ Y, i ∈ P) :
    ∃ A ∈ selection Ω X P [r], A ⊆ Y := by
  classical
  obtain ⟨i, hi, hp⟩ := hit
  obtain ⟨A, hl, hu, ha⟩ := Finset.exists_subsuperset_card_eq (Finset.insert_subset hi hXY)
    ((Finset.card_insert_le ..).trans hr) hrY
  exact ⟨A, mem_selection.mpr ⟨hu.trans hY, (Finset.subset_insert _ _).trans hl,
    by simp [ha], i, hl (Finset.mem_insert_self ..), hp⟩, hu⟩

private theorem cheaper {V : Type} [DecidableEq V] {A B : Finset V} (w : V → ℕ)
    (inj : Function.Injective w) (hne : B ≠ A) (hc : B.card = A.card)
    (sum : ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i) :
    ∃ i ∈ B \ A, ∃ j ∈ A \ B, w i < w j := by
  classical
  by_contra! h
  have hab : ¬A ⊆ B := fun hs => hne (Finset.eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨j, hj, hjB⟩ := Finset.not_subset.mp hab
  have hne' : (A \ B).Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨hj,hjB⟩⟩
  obtain ⟨m, hm, hmax⟩ := (A \ B).exists_max_image w hne'
  have hmin (i) (hi : i ∈ B \ A) : w m + 1 ≤ w i := by
    apply Nat.succ_le_of_lt
    exact lt_of_le_of_ne (h i hi m hm) (fun e =>
      (Finset.mem_sdiff.mp hi).2 ((inj e) ▸ (Finset.mem_sdiff.mp hm).1))
  have cc : (A \ B).card = (B \ A).card := by
    simp only [Finset.card_sdiff, hc, Finset.inter_comm A B]
  have hs₁ : (∑ x ∈ A \ B, w x) ≤ (A \ B).card * w m := by
    simpa using Finset.sum_le_sum hmax
  have hs₂ : (B \ A).card * (w m + 1) ≤ ∑ x ∈ B \ A, w x := by
    simpa using Finset.sum_le_sum hmin
  have ha := Finset.sum_sdiff (f := w) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hb := Finset.sum_sdiff (f := w) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  have ea : A \ (A ∩ B) = A \ B := by ext; simp <;> tauto
  have eb : B \ (A ∩ B) = B \ A := by ext; simp <;> tauto
  rw [ea] at ha
  rw [eb] at hb
  rw [← cc, Nat.mul_add, Nat.mul_one] at hs₂
  have := Finset.card_pos.mpr hne'
  omega

theorem booleanSelectionParts {V : Type} [Fintype V] [DecidableEq V] (rs : List ℕ)
    (Ω X P : Finset V) (hX : X ⊆ Ω) (hP : P ⊆ Ω \ X) (hPn : P.Nonempty)
    (hsort : rs.Pairwise (· < ·)) (hr : ∀ r ∈ rs, X.card < r ∧ r ≤ Ω.card) :
    Nonempty (Parts (fun C => C ∈ orderComplex (selection Ω X P rs)) rs.length) := by
  classical
  induction rs generalizing X P with
  | nil =>
    refine ⟨Parts.fixed ?_⟩
    intro C hc
    have h : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Y hy
      have hY := mem_selection.mp ((mem_orderComplex.mp hc).1 hy)
      simpa using hY.2.2.1
    simp [h]
  | cons r rs ih =>
    let I := selection Ω X P (r :: rs)
    let B := selection Ω X P [r]
    let e := Fintype.equivFin V
    let w (x : V) := if x ∈ P then (e x).val else Fintype.card V + (e x).val
    have small {x y : V} (h : w x < w y) (hy : y ∈ P) : x ∈ P := by
      by_contra hn; have := (e y).isLt; simp [w, hy, hn] at h; omega
    have wi : Function.Injective w := by
      intro x y hw
      apply e.injective; apply Fin.ext
      have hx' := (e x).isLt
      have hy' := (e y).isLt
      by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp_all [w] <;> omega
    let score (A : Finset V) : Lex (ℕ × ℕ) := toLex (∑ i ∈ A, w i, ((Fintype.equivFin (Finset V)) A).val)
    have si : Function.Injective score := fun _ _ he =>
      (Fintype.equivFin (Finset V)).injective (Fin.ext (congrArg (fun z => (ofLex z).2) he))
    have hr' := hr r (List.mem_cons_self ..)
    have Bcard (a : Finset V) (h : a ∈ B) : a.card = r := by simpa using (mem_selection.mp h).2.2.1
    have sub : B ⊆ I := by
      intro a ha
      obtain ⟨h₁,h₂,_,h₃⟩ := mem_selection.mp ha
      exact mem_selection.mpr ⟨h₁,h₂,by simp [Bcard a ha],h₃⟩
    have pair := List.pairwise_cons.mp hsort
    have Bne : B.Nonempty := by
      obtain ⟨i, hi⟩ := hPn
      obtain ⟨a,ha,_⟩ := min_selection hX (Finset.Subset.refl Ω) hr'.1 hr'.2
        ⟨i,(Finset.mem_sdiff.mp (hP hi)).1,hi⟩
      exact ⟨a,ha⟩
    apply atomParts I B score rs.length (fun a ha b hb h =>
      Finset.eq_of_subset_of_card_le h (by rw [Bcard a ha, Bcard b hb])) si.injOn sub Bne
    · intro Y hy
      obtain ⟨hΩ, hx, hcard, hit⟩ := mem_selection.mp hy
      have hle : r ≤ Y.card := by rcases List.mem_cons.mp hcard with he | he
                                  · omega
                                  · exact (pair.1 _ he).le
      exact min_selection hx hΩ hr'.1 hle hit
    · intro a ha hprev
      let P' := (Ω \ a).filter (fun i => ∃ j ∈ a \ X, w i < w j)
      let prev := B.filter (fun b => score b < score a)
      have hA := mem_selection.mp ha
      have h₁ (b : Finset V) (hb : b ∈ prev) : ∃ i ∈ b, i ∈ P' := by
        obtain ⟨hb, hlt⟩ := Finset.mem_filter.mp hb
        have hB := mem_selection.mp hb
        have hs : (∑ i ∈ b, w i) ≤ ∑ i ∈ a, w i := by
          have fst {p q : ℕ × ℕ} (h : Prod.Lex (· < ·) (· < ·) p q) : p.1 ≤ q.1 := by
            cases h with
            | left _ _ h => exact h.le
            | right => exact le_rfl
          exact fst hlt
        obtain ⟨i, hi, j, hj, hij⟩ := cheaper w wi (fun he => (ne_of_lt (Finset.mem_filter.mp
          (show b ∈ prev from Finset.mem_filter.mpr ⟨hb,hlt⟩)).2) (congrArg score he))
          (by rw [Bcard b hb, Bcard a ha]) hs
        obtain ⟨hib, hia⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hja, hjb⟩ := Finset.mem_sdiff.mp hj
        exact ⟨i, hib, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hB.1 hib, hia⟩,
          j, Finset.mem_sdiff.mpr ⟨hja, fun h => hjb (hB.2.1 h)⟩, hij⟩⟩
      have h₂ (Y : Finset V) (haY : a ⊆ Y) (i : V) (hi : i ∈ Y) (hi' : i ∈ P') :
          ∃ b ∈ prev, b ⊆ Y := by
        obtain ⟨hiΩ, j, hj, hij⟩ := Finset.mem_filter.mp hi'
        obtain ⟨hiΩ, hia⟩ := Finset.mem_sdiff.mp hiΩ
        obtain ⟨hja, hjX⟩ := Finset.mem_sdiff.mp hj
        let b := insert i (a.erase j)
        have hin : i ∉ a.erase j := fun h => hia (Finset.mem_of_mem_erase h)
        have hc : b.card = r := by
          change (insert i (a.erase j)).card = r
          rw [Finset.card_insert_of_notMem hin, Finset.card_erase_add_one hja, Bcard a ha]
        have hb : b ∈ B := mem_selection.mpr ⟨Finset.insert_subset hiΩ ((Finset.erase_subset _ _).trans hA.1),
          fun x hx => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun he => hjX (he ▸ hx), hA.2.1 hx⟩), by simp [hc], by
          obtain ⟨x,hxa,hxP⟩ := hA.2.2.2
          by_cases he : x = j
          · exact ⟨i, Finset.mem_insert_self .., small hij (he ▸ hxP)⟩
          · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hxa⟩),hxP⟩⟩
        have hs : (∑ x ∈ b, w x) < ∑ x ∈ a, w x := by
          rw [show b = insert i (a.erase j) from rfl, Finset.sum_insert hin]
          have := Finset.sum_erase_add a w hja
          omega
        exact ⟨b, Finset.mem_filter.mpr ⟨hb, Prod.Lex.left _ _ hs⟩,
          Finset.insert_subset hi ((Finset.erase_subset _ _).trans haY)⟩
      have hP'n : P'.Nonempty := by
        obtain ⟨b,hb⟩ := hprev
        obtain ⟨i,_,hi⟩ := h₁ b hb
        exact ⟨i,hi⟩
      have eql : (generated I prev).filter (a < ·) = selection Ω a P' rs := by
        ext Y
        simp only [Finset.mem_filter, mem_generated, mem_selection]
        constructor
        · rintro ⟨⟨hI, b, hb, hbY⟩, halt⟩
          obtain ⟨i, hib, hiP'⟩ := h₁ b hb
          obtain ⟨hΩ,_,hR,_⟩ := mem_selection.mp hI
          rcases List.mem_cons.mp hR with he | he
          · have := Finset.card_lt_card halt
            rw [Bcard a ha] at this
            omega
          · exact ⟨hΩ,halt.le,he,i,hbY hib,hiP'⟩
        · rintro ⟨hΩ,haY,hR,i,hi,hiP⟩
          have hne : a ≠ Y := by intro he; have hlt := pair.1 _ hR; have hEq := congrArg Finset.card he; rw [Bcard a ha] at hEq; omega
          obtain ⟨b,hb,hbY⟩ := h₂ Y haY i hi hiP
          obtain ⟨j,hja,hjP⟩ := hA.2.2.2
          exact ⟨⟨mem_selection.mpr ⟨hΩ,hA.2.1.trans haY,List.mem_cons_of_mem _ hR,j,haY hja,hjP⟩,
            b,hb,hbY⟩, lt_of_le_of_ne haY hne⟩
      change Nonempty (Parts (fun C => C ∈ orderComplex ((generated I prev).filter (a < ·))) _)
      rw [eql]
      exact ih a P' hA.1 (Finset.filter_subset _ _) hP'n pair.2
        (fun r' hr'' => ⟨by rw [Bcard a ha]; exact pair.1 _ hr'', (hr _ (List.mem_cons_of_mem _ hr'')).2⟩)

section Glue

variable {V : Type} [LinearOrder V]
variable {A B : Finset (Finset V)}

theorem complex_union (hA : F1.IsComplex A) (hB : F1.IsComplex B) : F1.IsComplex (A ∪ B) := by
  refine ⟨Finset.mem_union_left _ hA.1, ?_⟩
  intro C hC D hd
  rcases Finset.mem_union.mp hC with h | h
  · exact Finset.mem_union_left _ (hA.2 _ h _ hd)
  · exact Finset.mem_union_right _ (hB.2 _ h _ hd)

theorem complex_inter (hA : F1.IsComplex A) (hB : F1.IsComplex B) : F1.IsComplex (A ∩ B) := by
  refine ⟨Finset.mem_inter.mpr ⟨hA.1, hB.1⟩, ?_⟩
  intro C hC D hd
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hC
  exact Finset.mem_inter.mpr ⟨hA.2 _ a _ hd, hB.2 _ b _ hd⟩

theorem link_union (hA : F1.IsComplex A) (hB : F1.IsComplex B) (C : Finset V) :
    F1.link (A ∪ B) C = F1.link A C ∪ F1.link B C := by
  ext T
  simp only [F1.link, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨_, hd, h | h⟩
    · exact Or.inl ⟨hA.2 _ h _ Finset.subset_union_left, hd, h⟩
    · exact Or.inr ⟨hB.2 _ h _ Finset.subset_union_left, hd, h⟩
  · rintro (⟨ht,hd,h⟩ | ⟨ht,hd,h⟩)
    · exact ⟨Or.inl ht, hd, Or.inl h⟩
    · exact ⟨Or.inr ht, hd, Or.inr h⟩

theorem link_inter (A B : Finset (Finset V)) (C : Finset V) :
    F1.link (A ∩ B) C = F1.link A C ∩ F1.link B C := by
  ext T
  simp only [F1.link, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem link_empty_of_nonface (hA : F1.IsComplex A) {C : Finset V} (hc : C ∉ A) :
    F1.link A C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  exact hc (hA.2 _ (Finset.mem_filter.mp hT).2.2 _ Finset.subset_union_right)

theorem dim_union (A B : Finset (Finset V)) : F1.dim (A ∪ B) = max (F1.dim A) (F1.dim B) := by
  rw [F1.dim, Finset.sup_union]
  change ((max (A.sup Finset.card) (B.sup Finset.card) : ℕ) : ℤ) - 1 =
    max (((A.sup Finset.card : ℕ) : ℤ) - 1) (((B.sup Finset.card : ℕ) : ℤ) - 1)
  omega

theorem pure_union (pA : F1.IsPure A) (pB : F1.IsPure B) (eqd : F1.dim A = F1.dim B) :
    F1.IsPure (A ∪ B) := by
  intro F hF
  have hf : F ∈ A ∪ B ∧ ∀ T ∈ A ∪ B, F ⊆ T → F = T := by simpa [F1.facets] using hF
  rw [dim_union, eqd, max_self]
  rcases Finset.mem_union.mp hf.1 with ha | hb
  · rw [← eqd]
    apply pA
    exact Finset.mem_filter.mpr ⟨ha, fun T ht => hf.2 T (Finset.mem_union_left _ ht)⟩
  · apply pB
    exact Finset.mem_filter.mpr ⟨hb, fun T ht => hf.2 T (Finset.mem_union_right _ ht)⟩

theorem dim_link_of_pure (hA : F1.IsComplex A) (pA : F1.IsPure A) {C : Finset V} (hC : C ∈ A) :
    F1.dim (F1.link A C) = F1.dim A - C.card := by
  classical
  let family := A.filter (C ⊆ ·)
  have hn : family.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := family.exists_max_image Finset.card hn
  obtain ⟨hFA, hCF⟩ := Finset.mem_filter.mp hF
  have hf : F ∈ F1.facets A := by
    simp only [F1.facets, Finset.mem_filter]
    exact ⟨hFA, fun T ht hs => Finset.eq_of_subset_of_card_le hs
      (hmax T (Finset.mem_filter.mpr ⟨ht, hCF.trans hs⟩))⟩
  have p := pA F hf
  have hF' : F \ C ∈ F1.link A C := by
    apply Finset.mem_filter.mpr
    refine ⟨hA.2 _ hFA _ Finset.sdiff_subset, Finset.disjoint_left.mpr (fun _ hi => (Finset.mem_sdiff.mp hi).2), ?_⟩
    simpa [Finset.sdiff_union_of_subset hCF] using hFA
  have low : (F \ C).card ≤ (F1.link A C).sup Finset.card := Finset.le_sup hF'
  have up : (F1.link A C).sup Finset.card ≤ F.card - C.card := by
    apply Finset.sup_le
    intro T hT
    obtain ⟨_, hd, hu⟩ := Finset.mem_filter.mp hT
    have c := hmax (T ∪ C) (Finset.mem_filter.mpr ⟨hu, Finset.subset_union_right⟩)
    rw [Finset.card_union_of_disjoint hd] at c
    omega
  rw [Finset.card_sdiff_of_subset hCF] at low
  have ccf := Finset.card_le_card hCF
  change (F.card : ℤ) - 1 = F1.dim A at p
  unfold F1.dim at p ⊢
  omega

private theorem middle_zero {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module ℤ M] [Module ℤ N] [Module ℤ P] (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P)
    (h : f.range = g.ker) [Subsingleton M] [Subsingleton P] : Subsingleton N := by
  have hz (n : N) : n = 0 := by
    have hn : n ∈ g.ker := Subsingleton.elim (g n) 0
    rw [← h] at hn
    obtain ⟨m,rfl⟩ := hn
    rw [Subsingleton.elim m 0, map_zero]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem homology_union_zero (hA : F1.IsComplex A) (hB : F1.IsComplex B) (i : ℤ)
    (a : Subsingleton (F1.homology A i)) (b : Subsingleton (F1.homology B i))
    (c : Subsingleton (F1.homology (A ∩ B) (i - 1))) : Subsingleton (F1.homology (A ∪ B) i) := by
  have maps := PairHomology.LesMaps.lesMapFacts_of (V := V) PairHomology.RelChain.bdBd PairHomology.RelChain.sesFacts
  have ex := PairHomology.LesExact.exactRel_of PairHomology.RelChain.bdBd PairHomology.RelChain.sesFacts maps
    (A ∩ B) B (complex_inter hA hB) hB Finset.inter_subset_right i
  have hr := middle_zero (F10.relProjHom B (A ∩ B) i) (F10.connHom B (A ∩ B) i (i - 1)) ex
  have he : (A ∪ B) \ A = B \ (A ∩ B) := by ext; simp; tauto
  change Subsingleton (F1.homology (B \ (A ∩ B)) i) at hr
  have huv : Subsingleton (F10.relHomology (A ∪ B) A i) := by
    change Subsingleton (F1.homology ((A ∪ B) \ A) i)
    rw [he]
    exact hr
  exact middle_zero (F10.inclHom A (A ∪ B) i) (F10.relProjHom (A ∪ B) A i)
    (PairHomology.LesExact.exactTotal_of PairHomology.RelChain.bdBd PairHomology.RelChain.sesFacts maps A (A ∪ B) hA
      (complex_union hA hB) Finset.subset_union_left i)

def CMdim (A : Finset (Finset V)) (n : ℤ) := F1.IsPure A ∧ F1.IsCM A ∧ F1.dim A = n
end Glue

structure RankSelection (V : Type) [DecidableEq V] where
  Ω : Finset V
  X : Finset V
  P : Finset V
  rs : List ℕ
  sub : X ⊆ Ω
  extra : P ⊆ Ω \ X
  sorted : rs.Pairwise (· < ·)
  bounds : ∀ r ∈ rs, X.card < r ∧ r ≤ Ω.card

namespace RankSelection
variable {V : Type} [DecidableEq V] [Fintype V]

noncomputable def carrier (Z : RankSelection V) := selection Z.Ω Z.X Z.P Z.rs

theorem mem_carrier {Z : RankSelection V} {Y : Finset V} :
    Y ∈ Z.carrier ↔ Y ⊆ Z.Ω ∧ Z.X ⊆ Y ∧ Y.card ∈ Z.rs ∧ ∃ i ∈ Y, i ∈ Z.P := mem_selection

def below (Z : RankSelection V) (B : Finset V) (hB : B ∈ Z.carrier) : RankSelection V where
  Ω := B
  X := Z.X
  P := Z.P ∩ B
  rs := Z.rs.filter (· < B.card)
  sub := (mem_carrier.mp hB).2.1
  extra := fun _ hi => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2,
    (Finset.mem_sdiff.mp (Z.extra (Finset.mem_inter.mp hi).1)).2⟩
  sorted := Z.sorted.filter _
  bounds := by
    intro r hr
    obtain ⟨h, h'⟩ := List.mem_filter.mp hr
    exact ⟨(Z.bounds r h).1, (of_decide_eq_true h').le⟩

def above (Z : RankSelection V) (B : Finset V) (hB : B ∈ Z.carrier) : RankSelection V where
  Ω := Z.Ω
  X := B
  P := Z.Ω \ B
  rs := Z.rs.filter (B.card < ·)
  sub := (mem_carrier.mp hB).1
  extra := Finset.Subset.rfl
  sorted := Z.sorted.filter _
  bounds := by
    intro r hr
    obtain ⟨h, h'⟩ := List.mem_filter.mp hr
    exact ⟨of_decide_eq_true h', (Z.bounds r h).2⟩

theorem mem_below {Z : RankSelection V} {B Y : Finset V} (hb : B ∈ Z.carrier) :
    Y ∈ (Z.below B hb).carrier ↔ Y ∈ Z.carrier ∧ Y < B := by
  rw [mem_carrier, mem_carrier]
  simp only [below, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
  constructor
  · rintro ⟨hy, hx, ⟨hr,hlt⟩, i, hi, hp, _⟩
    exact ⟨⟨hy.trans (mem_carrier.mp hb).1,hx,hr,i,hi,hp⟩,
      lt_of_le_of_ne hy (fun e => hlt.ne (congrArg Finset.card e))⟩
  · rintro ⟨⟨_, hx, hr, i, hi, hp⟩, hlt⟩
    exact ⟨hlt.le, hx, ⟨hr, Finset.card_lt_card hlt⟩, i, hi, hp, hlt.le hi⟩

theorem mem_above {Z : RankSelection V} {B Y : Finset V} (hb : B ∈ Z.carrier) :
    Y ∈ (Z.above B hb).carrier ↔ Y ∈ Z.carrier ∧ B < Y := by
  rw [mem_carrier, mem_carrier]
  simp only [above, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
  obtain ⟨_, hxB, _, p, hp, hpP⟩ := mem_carrier.mp hb
  constructor
  · rintro ⟨hy, hx, ⟨hr,hlt⟩, _⟩
    exact ⟨⟨hy, hxB.trans hx, hr, p, hx hp, hpP⟩,
      lt_of_le_of_ne hx (fun e => hlt.ne (congrArg Finset.card e))⟩
  · rintro ⟨⟨hy, _, hr, _⟩, hlt⟩
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp (not_le_of_gt hlt)
    exact ⟨hy, hlt.le, ⟨hr, Finset.card_lt_card hlt⟩, i, hi, hy hi, hni⟩

theorem range_chart (Z : RankSelection V) {lo hi : Option (Finset V)}
    (h : properBounds Z.carrier lo hi) : ∃ W : RankSelection V,
      openRange Z.carrier lo hi = W.carrier := by
  cases hi with
  | none =>
    cases lo with
    | none => exact ⟨Z, by ext; simp [mem_openRange]⟩
    | some a =>
      exact ⟨Z.above a (h.1 a rfl), by ext; simp [mem_openRange, mem_above]⟩
  | some b =>
    let Z' := Z.below b (h.2.1 b rfl)
    cases lo with
    | none => exact ⟨Z', by ext; simp [Z', mem_openRange, mem_below]⟩
    | some a =>
      have ha : a ∈ Z'.carrier := (mem_below _).mpr ⟨h.1 a rfl, h.2.2 a rfl b rfl⟩
      exact ⟨Z'.above a ha, by ext; simp [Z', mem_openRange, mem_above, mem_below, and_comm, and_assoc, and_left_comm]⟩

private theorem card_image_eq {C : Finset (Finset V)} {Z : RankSelection V}
    (hC : C ∈ orderComplex Z.carrier) : (C.image Finset.card).card = C.card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB e
  rcases (mem_orderComplex.mp hC).2 A hA B hB with sub | sub
  · exact Finset.eq_of_subset_of_card_le sub e.ge
  · exact (Finset.eq_of_subset_of_card_le sub e.le).symm

theorem dim_le (Z : RankSelection V) :
    F1.dim (orderComplex Z.carrier) ≤ (Z.rs.length : ℤ) - 1 := by
  have h : (orderComplex Z.carrier).sup Finset.card ≤ Z.rs.length := by
    apply Finset.sup_le
    intro C hC
    have sub : C.image Finset.card ⊆ Z.rs.toFinset := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
      exact List.mem_toFinset.mpr (mem_carrier.mp ((mem_orderComplex.mp hC).1 ha)).2.2.1
    rw [← card_image_eq hC]
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  unfold F1.dim
  omega

theorem lower (Z : RankSelection V) (ord : LinearOrder (Finset V)) :
    @F11.LowerVanishing _ ord (orderComplex Z.carrier) := by
  classical
  intro i hi
  by_cases hn : Z.P.Nonempty
  · obtain ⟨d⟩ := booleanSelectionParts Z.rs Z.Ω Z.X Z.P Z.sub Z.extra hn Z.sorted Z.bounds
    have eqd : (inferInstance : DecidableEq (Finset V)) = ord.toDecidableEq := Subsingleton.elim _ _
    have d' : @Parts (Finset V) ord.toDecidableEq (fun C => C ∈ orderComplex Z.carrier) Z.rs.length :=
      eqd ▸ d
    have hd := Z.dim_le
    exact @Parts.vanish _ _ _ ord _ (orderComplex_isComplex _) d' i (by omega)
  · have hC (C) (hc : C ∈ orderComplex Z.carrier) : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨j,_,hj⟩ := (mem_carrier.mp ((mem_orderComplex.mp hc).1 ha)).2.2.2
      exact hn ⟨j,hj⟩
    have d : @Parts (Finset V) ord.toDecidableEq (fun C => C ∈ orderComplex Z.carrier) 0 :=
      @Parts.fixed _ ord.toDecidableEq _ _ (fun C h => by simp [hC C h])
    have hd : (orderComplex Z.carrier).sup Finset.card ≤ 0 := Finset.sup_le fun C h => by simp [hC C h]
    unfold F1.dim at hi
    exact @Parts.vanish _ _ _ ord _ (orderComplex_isComplex _) d i (by omega)

theorem cm (Z : RankSelection V) (ord : LinearOrder (Finset V)) :
    @F1.IsCM _ ord (orderComplex Z.carrier) := by
  apply cm_of_open_ranges
  intro lo hi hb
  obtain ⟨W, he⟩ := Z.range_chart hb
  rw [he]
  exact W.lower ord

private theorem insert_rank {Z : RankSelection V} {C : Finset (Finset V)} {r : ℕ}
    (hp : Z.P.Nonempty) (hc : C ∈ orderComplex Z.carrier) (hr : r ∈ Z.rs) :
    ∃ Y, Y.card = r ∧ insert Y C ∈ orderComplex Z.carrier := by
  classical
  obtain ⟨sub, ch⟩ := mem_orderComplex.mp hc
  have mono {A B} (ha : A ∈ C) (hb : B ∈ C) (hle : A.card ≤ B.card) : A ⊆ B := by
    rcases ch _ ha _ hb with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h hle) ▸ Finset.Subset.rfl
  let lower := C.filter (fun A => A.card < r)
  let upper := C.filter (fun A => r ≤ A.card)
  have first : ∃ L, Z.X ⊆ L ∧ L ⊆ Z.Ω ∧ L.card < r ∧
      (∀ A ∈ lower, A ⊆ L) ∧ ∀ B ∈ upper, L ⊆ B := by
    by_cases h : lower.Nonempty
    · obtain ⟨L, hl, hm⟩ := lower.exists_max_image Finset.card h
      obtain ⟨hcL, hLr⟩ := Finset.mem_filter.mp hl
      have hc' := mem_carrier.mp (sub hcL)
      exact ⟨L, hc'.2.1, hc'.1, hLr,
        fun A ha => mono (Finset.mem_filter.mp ha).1 hcL (hm _ ha),
        fun B hb => mono hcL (Finset.mem_filter.mp hb).1 (hLr.le.trans (Finset.mem_filter.mp hb).2)⟩
    · exact ⟨Z.X, Finset.Subset.rfl, Z.sub, (Z.bounds _ hr).1, fun A ha => (h ⟨A,ha⟩).elim,
        fun B hb => (mem_carrier.mp (sub (Finset.mem_filter.mp hb).1)).2.1⟩
  obtain ⟨L, hXL, hLΩ, hLr, hlow, hbelow⟩ := first
  have last : ∃ H, L ⊆ H ∧ H ⊆ Z.Ω ∧ r ≤ H.card ∧
      (∃ i ∈ H, i ∈ Z.P) ∧ ∀ B ∈ upper, H ⊆ B := by
    by_cases h : upper.Nonempty
    · obtain ⟨H, hm, hmin⟩ := upper.exists_min_image Finset.card h
      obtain ⟨hCH, hrH⟩ := Finset.mem_filter.mp hm
      have hh := mem_carrier.mp (sub hCH)
      exact ⟨H, hbelow _ hm, hh.1, hrH, hh.2.2.2,
        fun B hb => mono hCH (Finset.mem_filter.mp hb).1 (hmin _ hb)⟩
    · obtain ⟨i, hi⟩ := hp
      exact ⟨Z.Ω, hLΩ, Finset.Subset.rfl, (Z.bounds _ hr).2,
        ⟨i, (Finset.mem_sdiff.mp (Z.extra hi)).1, hi⟩, fun B hb => (h ⟨B,hb⟩).elim⟩
  obtain ⟨H, hLH, hHΩ, hrH, ⟨i, hi, hip⟩, hhigh⟩ := last
  obtain ⟨Y, hY, hYH, hYr⟩ := Finset.exists_subsuperset_card_eq (Finset.insert_subset hi hLH)
    ((Finset.card_insert_le ..).trans hLr) hrH
  have hLY := (Finset.subset_insert i L).trans hY
  refine ⟨Y, hYr, chain_insert hc (mem_carrier.mpr ⟨hYH.trans hHΩ, hXL.trans hLY, hYr ▸ hr,
    i, hY (Finset.mem_insert_self ..), hip⟩) ?_⟩
  intro A ha
  by_cases h : A.card < r
  · exact Or.inl ((hlow A (Finset.mem_filter.mpr ⟨ha,h⟩)).trans hLY)
  · exact Or.inr (hYH.trans (hhigh A (Finset.mem_filter.mpr ⟨ha, Nat.le_of_not_gt h⟩)))

theorem pure_dim (Z : RankSelection V) (ord : LinearOrder (Finset V)) (hp : Z.P.Nonempty) :
    @F1.IsPure _ ord (orderComplex Z.carrier) ∧
      F1.dim (orderComplex Z.carrier) = (Z.rs.length : ℤ) - 1 := by
  classical
  let K := orderComplex Z.carrier
  have facet (F) (hF : F ∈ @F1.facets _ ord K) : F.card = Z.rs.length := by
    simp only [F1.facets, Finset.mem_filter] at hF
    have e : F.image Finset.card = Z.rs.toFinset := by
      ext r
      constructor
      · intro h
        obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp h
        exact List.mem_toFinset.mpr (mem_carrier.mp ((mem_orderComplex.mp hF.1).1 hY)).2.2.1
      · intro h
        obtain ⟨Y, hr, hy⟩ := insert_rank hp hF.1 (List.mem_toFinset.mp h)
        have hY : Y ∈ F := (hF.2 _ hy (Finset.subset_insert ..)) ▸ Finset.mem_insert_self ..
        exact Finset.mem_image.mpr ⟨Y, hY, hr⟩
    have nodup := Z.sorted.imp_of_mem (by intro a _ b _ hab; exact ne_of_lt hab)
    rw [← card_image_eq hF.1, e, List.toFinset_card_of_nodup nodup]
  have hK : F1.IsComplex K := orderComplex_isComplex _
  obtain ⟨F,hF,hl⟩ := K.exists_max_image Finset.card ⟨∅, hK.1⟩
  have hf : F ∈ @F1.facets _ ord K := by
    simp only [F1.facets, Finset.mem_filter]
    exact ⟨hF, fun T ht hs => Finset.eq_of_subset_of_card_le hs (hl _ ht)⟩
  have high := facet F hf
  have ed : F1.dim K = (Z.rs.length : ℤ) - 1 := by
    rw [F1.dim, le_antisymm (Finset.sup_le hl) (Finset.le_sup hF), high]
  exact ⟨fun C hc => by rw [facet _ hc]; exact ed.symm, ed⟩

end RankSelection

private def Sized {V : Type} (K' : Finset (Finset V)) (d : ℤ) :=
  ∀ C ∈ K', ∃ F ∈ K', C ⊆ F ∧ (F.card : ℤ) - 1 = d

private theorem sized_of_CMdim {V : Type} [LinearOrder V] {A : Finset (Finset V)} {d} (h : CMdim A d) :
    Sized A d := by
  classical
  intro C hc
  let K' := A.filter (C ⊆ ·)
  obtain ⟨F,hF,hm⟩ := K'.exists_max_image Finset.card ⟨C,Finset.mem_filter.mpr ⟨hc,Finset.Subset.rfl⟩⟩
  obtain ⟨hFA,hCF⟩ := Finset.mem_filter.mp hF
  have hf : F ∈ F1.facets A := by
    simp only [F1.facets,Finset.mem_filter]
    exact ⟨hFA,fun T ht hs => Finset.eq_of_subset_of_card_le hs (hm T (Finset.mem_filter.mpr ⟨ht,hCF.trans hs⟩))⟩
  exact ⟨F,hFA,hCF,(h.1 _ hf).trans h.2.2⟩

private theorem CMdim_of_sized {V : Type} [LinearOrder V] {A : Finset (Finset V)} {d : ℤ}
    (hA : F1.IsCM A) (h : Sized A d) : CMdim A d := by
  obtain ⟨F,hF,hm⟩ := A.exists_max_image Finset.card ⟨∅,hA.1.1⟩
  obtain ⟨T,hT,hFT,e⟩ := h F hF
  have ec := Finset.eq_of_subset_of_card_le hFT (hm T hT)
  have ed : F1.dim A = d := by
    rw [F1.dim,le_antisymm (Finset.sup_le hm) (Finset.le_sup hF),ec,e]
  refine ⟨fun C hc => ?_,hA,ed⟩
  simp only [F1.facets, Finset.mem_filter] at hc
  obtain ⟨F,hF,hs,hc'⟩ := h C hc.1
  rw [hc.2 _ hF hs,ed,hc']

theorem CMdim_of_maps {V U : Type} [LinearOrder V] [LinearOrder U]
    {A : Finset (Finset V)} {B : Finset (Finset U)} {n : ℤ} (hA : F1.IsComplex A)
    (f : V → U) (g : U → V) (hf : ∀ C ∈ A, C.image f ∈ B) (hg : ∀ D ∈ B, D.image g ∈ A)
    (hgf : ∀ C ∈ A, ∀ x ∈ C, g (f x) = x) (hfg : ∀ D ∈ B, ∀ y ∈ D, f (g y) = y)
    (hb : CMdim B n) : CMdim A n := by
  classical
  have iso := simpIso_of_maps hA hb.2.1.1 f g hf hg hgf hfg
  apply CMdim_of_sized ((isoCM A B iso).mpr hb.2.1)
  intro C hc
  obtain ⟨D,hd,hs,hr⟩ := sized_of_CMdim hb _ (hf C hc)
  have inj : Set.InjOn g (D : Set U) := by
    intro a ha b hb' eq
    simpa only [hfg D hd a ha,hfg D hd b hb'] using congrArg f eq
  refine ⟨D.image g,hg _ hd,fun x hx => ?_,by rwa [Finset.card_image_of_injOn inj]⟩
  exact Finset.mem_image.mpr ⟨f x,hs (Finset.mem_image_of_mem _ hx),hgf C hc x hx⟩

theorem CMdim_split {V : Type} [LinearOrder V] [Fintype V] {K' L U : Finset (Finset V)} {n m : ℤ}
    (hK : F1.IsComplex K') (P : V → Prop)
    (faces : ∀ C, C ∈ K' ↔ ∃ A ∈ L, ∃ B ∈ U, A ∪ B = C)
    (lo : ∀ A ∈ L, ∀ x ∈ A, P x) (hi : ∀ B ∈ U, ∀ x ∈ B, ¬ P x)
    (hL : CMdim L n) (hU : CMdim U m) : CMdim K' (n+m+1) := by
  classical
  letI : DecidableEq (Lex (Sum V V)) := (inferInstance : LinearOrder (Lex (Sum V V))).toDecidableEq
  let J := F2.join L U
  let f (x : V) := if P x then tagL x else tagR x
  have join (C : Finset (Lex (Sum V V))) :
      C ∈ J ↔ ∃ A ∈ L, ∃ B ∈ U, F2.joinFace A B = C := by
    constructor
    · intro h
      obtain ⟨⟨A,B⟩,h,e⟩ := Finset.mem_image.mp h
      exact ⟨A,(Finset.mem_product.mp h).1,B,(Finset.mem_product.mp h).2,e⟩
    · rintro ⟨A,ha,B,hb,rfl⟩
      exact Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have image (A B) (ha : A ∈ L) (hb : B ∈ U) : (A ∪ B).image f = F2.joinFace A B := by
    ext z; rw [mem_joinFace,Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl ⟨x,h,by simp [f,lo _ ha x h]⟩
      · exact Or.inr ⟨x,h,by simp [f,hi _ hb x h]⟩
    · rintro (⟨x,h,rfl⟩ | ⟨x,h,rfl⟩)
      · exact ⟨x,Finset.mem_union_left _ h,by simp [f,lo _ ha x h]⟩
      · exact ⟨x,Finset.mem_union_right _ h,by simp [f,hi _ hb x h]⟩
  have invf (x : V) : untag (f x) = x := by by_cases h : P x <;> simp [f,h,tagL,tagR,untag]
  have inv (A B : Finset V) (ha : A ∈ L) (hb : B ∈ U) : (F2.joinFace A B).image untag = A ∪ B := by
    rw [← image A B ha hb,Finset.image_image]
    simpa [Function.comp_def,invf]
  have cs := F2.join_isCM L U hL.2.1 hU.2.1
  have iso : F11.SimpIso K' J := by
    apply simpIso_of_maps hK cs.1 f untag
    · intro C h; obtain ⟨A,ha,B,hb,rfl⟩ := (faces C).mp h
      rw [image A B ha hb]; exact (join _).mpr ⟨_,ha,_,hb,rfl⟩
    · intro C h; obtain ⟨A,ha,B,hb,rfl⟩ := (join C).mp h
      rw [inv A B ha hb]; exact (faces _).mpr ⟨_,ha,_,hb,rfl⟩
    · exact fun _ _ x _ => invf x
    · intro C h z hz; obtain ⟨A,ha,B,hb,rfl⟩ := (join C).mp h
      rw [← image A B ha hb] at hz
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      rw [invf]
  apply CMdim_of_sized ((isoCM _ _ iso).mpr cs)
  intro C hc
  obtain ⟨A,ha,B,hb,rfl⟩ := (faces C).mp hc
  obtain ⟨F,hF,hs,e⟩ := sized_of_CMdim hL _ ha
  obtain ⟨G,hG,ht,g⟩ := sized_of_CMdim hU _ hb
  have dis : Disjoint F G := Finset.disjoint_left.mpr (fun x hx hy => hi G hG x hy (lo F hF x hx))
  refine ⟨F ∪ G,(faces _).mpr ⟨F,hF,G,hG,rfl⟩,Finset.union_subset_union hs ht,?_⟩
  rw [Finset.card_union_of_disjoint dis,Nat.cast_add]; omega

theorem cm_glue_ge {V : Type} [LinearOrder V] {A B : Finset (Finset V)} {n k : ℤ} (ha : CMdim A n) (hb : CMdim B n) (hc : CMdim (A ∩ B) k) (hk : n-1 ≤ k) :
    CMdim (A ∪ B) n := by
  obtain ⟨pa, ca, da⟩ := ha
  obtain ⟨pb, cb, db⟩ := hb
  obtain ⟨pc, cc, dc⟩ := hc
  refine ⟨pure_union pa pb (da.trans db.symm), ⟨complex_union ca.1 cb.1, ?_⟩, by
    rw [dim_union, da, db, max_self]⟩
  intro C hC i hi
  rw [link_union ca.1 cb.1] at hi ⊢
  by_cases aC : C ∈ A
  · by_cases bC : C ∈ B
    · have iC := Finset.mem_inter.mpr ⟨aC,bC⟩
      have La := dim_link_of_pure ca.1 pa aC
      have Lb := dim_link_of_pure cb.1 pb bC
      have Li := dim_link_of_pure cc.1 pc iC
      rw [dim_union, La, Lb, da, db, max_self] at hi
      apply homology_union_zero (link_complex ca.1 aC) (link_complex cb.1 bC)
      · exact ca.2 C aC i (by omega)
      · exact cb.2 C bC i (by omega)
      · rw [← link_inter]
        exact cc.2 C iC (i-1) (by omega)
    · rw [link_empty_of_nonface cb.1 bC, Finset.union_empty] at hi ⊢
      exact ca.2 _ aC i hi
  · have bC := (Finset.mem_union.mp hC).resolve_left aC
    rw [link_empty_of_nonface ca.1 aC, Finset.empty_union] at hi ⊢
    exact cb.2 _ bC i hi

section Flags

variable {V : Type} [LinearOrder V] [Fintype V]

def flag (S : Finset V) (E : V → V → Bool) : Finset (Finset V) :=
  S.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y = true)

theorem mem_flag {S : Finset V} {E : V → V → Bool} {C : Finset V} :
    C ∈ flag S E ↔ C ⊆ S ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y = true := by
  simp [flag]

theorem flag_complex (S : Finset V) (E : V → V → Bool) : F1.IsComplex (flag S E) := by
  constructor
  · exact mem_flag.mpr (by simp)
  · intro C hc D sub
    obtain ⟨hs, hp⟩ := mem_flag.mp hc
    exact mem_flag.mpr ⟨sub.trans hs, fun x hx y hy => hp x (sub hx) y (sub hy)⟩

private theorem flag_map {W : Type} [LinearOrder W] [Fintype W]
    {S : Finset V} {T : Finset W} {E : V → V → Bool} {R : W → W → Bool}
    (f : V → W) (hS : ∀ x ∈ S, f x ∈ T)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y = true → R (f x) (f y) = true)
    (C : Finset V) (hc : C ∈ flag S E) : C.image f ∈ flag T R := by
  obtain ⟨sub, pairs⟩ := mem_flag.mp hc
  apply mem_flag.mpr
  refine ⟨Finset.image_subset_iff.mpr (fun x hx => hS x (sub hx)), ?_⟩
  intro v hv w hw ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  have nxy : x ≠ y := fun h => ne (congrArg f h)
  exact he x (sub hx) y (sub hy) nxy (pairs x hx y hy nxy)

theorem flag_chart {W : Type} [LinearOrder W] [Fintype W]
    {S : Finset V} {T : Finset W} {E : V → V → Bool} {R : W → W → Bool}
    (f : V → W) (g : W → V) (forward : ∀ x ∈ S, f x ∈ T)
    (back : ∀ y ∈ T, g y ∈ S) (gf : ∀ x ∈ S, g (f x) = x)
    (fg : ∀ y ∈ T, f (g y) = y)
    (edge : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (E x y = true ↔ R (f x) (f y) = true))
    {d : ℤ} (cm : CMdim (flag T R) d) : CMdim (flag S E) d := by
  apply CMdim_of_maps (flag_complex S E) f g
  · exact flag_map f forward (fun x hx y hy h => (edge x hx y hy h).mp)
  · apply flag_map g back
    intro x hx y hy ne h
    have nd : g x ≠ g y := fun e => ne (by simpa only [fg x hx, fg y hy] using congrArg f e)
    apply (edge _ (back x hx) _ (back y hy) nd).mpr
    rwa [fg x hx, fg y hy]
  · exact fun _ hc x hx => gf x ((mem_flag.mp hc).1 hx)
  · exact fun _ hc x hx => fg x ((mem_flag.mp hc).1 hx)
  · exact cm

theorem flag_split {S : Finset V} {E : V → V → Bool} (P : V → Prop) [DecidablePred P]
    (cross : ∀ x ∈ S, P x → ∀ y ∈ S, ¬ P y → E x y = true ∧ E y x = true)
    {d e : ℤ} (left : CMdim (flag (S.filter P) E) d)
    (right : CMdim (flag (S.filter (fun x => ¬ P x)) E) e) :
    CMdim (flag S E) (d+e+1) := by
  apply CMdim_split (flag_complex S E) P (L := flag (S.filter P) E)
    (U := flag (S.filter (fun x => ¬ P x)) E) _ _ _ left right
  · intro C
    constructor
    · intro hc
      obtain ⟨sub,pairs⟩ := mem_flag.mp hc
      refine ⟨C.filter P, mem_flag.mpr ⟨Finset.filter_subset_filter P sub, ?_⟩,
        C.filter (fun x => ¬ P x), mem_flag.mpr ⟨Finset.filter_subset_filter _ sub, ?_⟩, ?_⟩
      · exact fun x hx y hy => pairs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · exact fun x hx y hy => pairs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · ext x
        simp only [Finset.mem_union,Finset.mem_filter]
        tauto
    · rintro ⟨A,ha,B,hb,rfl⟩
      obtain ⟨sa,ea⟩ := mem_flag.mp ha
      obtain ⟨sb,eb⟩ := mem_flag.mp hb
      have a {x} (hx : x ∈ A) := Finset.mem_filter.mp (sa hx)
      have b {x} (hx : x ∈ B) := Finset.mem_filter.mp (sb hx)
      refine mem_flag.mpr ⟨Finset.union_subset (sa.trans (Finset.filter_subset ..))
        (sb.trans (Finset.filter_subset ..)), ?_⟩
      intro x hx y hy ne
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact ea x hx y hy ne
      · exact (cross x (a hx).1 (a hx).2 y (b hy).1 (b hy).2).1
      · exact (cross y (a hy).1 (a hy).2 x (b hx).1 (b hx).2).2
      · exact eb x hx y hy ne
  · exact fun _ hc _ hx => (Finset.mem_filter.mp ((mem_flag.mp hc).1 hx)).2
  · exact fun _ hc _ hx => (Finset.mem_filter.mp ((mem_flag.mp hc).1 hx)).2
end Flags

private noncomputable def enumOrder (V : Type) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

variable {n : ℕ}

abbrev Signs (n : ℕ) := Fin n → Finset Bool
private def supportSigns (X : Signs n) := Finset.univ.filter fun i => (X i).Nonempty
private def freeSigns (X : Signs n) := Finset.univ.filter fun i => X i = Finset.univ
private def partSign (X : Signs n) (u : Fin n) (s : Option Bool) : Signs n :=
  Function.update X u s.toFinset

private def chooseSign (X : Signs n) (j : Fin n) := decide (true ∈ X j)
private theorem chosen_sign {X : Signs n} {j : Fin n} (used : j ∈ supportSigns X) : chooseSign X j ∈ X j := by
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp used).2
  cases b <;> by_cases h : true ∈ X j <;> simp_all [chooseSign]
private theorem only_sign {X : Signs n} (free : freeSigns X = ∅) {j : Fin n} {b : Bool} (hb : b ∈ X j) :
    chooseSign X j = b := by
  have ne : X j ≠ Finset.univ := fun h => by
    have m : j ∈ freeSigns X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simpa [free] using m
  cases b
  · apply decide_eq_false
    intro ht; apply ne
    ext s; cases s <;> simp [hb,ht]
  · exact decide_eq_true hb

private theorem cut_free {X : Signs n} {u : Fin n} (h : u ∈ freeSigns X) (s : Option Bool) :
    freeSigns (partSign X u s) = (freeSigns X).erase u := by
  ext i
  simp only [freeSigns, Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  change (Function.update X u s.toFinset i = Finset.univ) ↔ i ≠ u ∧ X i = Finset.univ
  by_cases e : i = u
  · subst i
    have ne := (by decide : ∀ s : Option Bool, s.toFinset ≠ Finset.univ) s
    rw [Function.update_self]; exact ⟨fun a => (ne a).elim,fun a => (a.1 rfl).elim⟩
  · simp [Function.update_of_ne e,e]

private theorem cut_support {X : Signs n} {u : Fin n} (h : u ∈ freeSigns X) (s : Option Bool) :
    supportSigns (partSign X u s) = if s.isSome then supportSigns X else (supportSigns X).erase u := by
  have full := (Finset.mem_filter.mp h).2
  cases s <;> ext i <;> by_cases e : i = u <;>
    simp [supportSigns,partSign,Function.update,e,full]

def compSupport {c : ℕ} (S T : Finset (Fin c)) := decide (S ⊆ T ∨ T ⊆ S)

/-- Select all odd ranks up to `cap`. The cap stays fixed when a sign coordinate
is removed, so the dimension can drop by at most one at each gluing. -/
private def inclParity (W : Finset (Fin n)) (cap : ℕ) : RankSelection (Fin n) where
  Ω := W
  X := ∅
  P := W
  rs := List.range' 1 ((min W.card cap + 1)/2) 2
  sub := Finset.empty_subset _
  extra := by simp
  sorted := by apply List.pairwise_lt_range' <;> decide
  bounds := by
    intro r hr
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hr
    simp
    omega

private theorem mem_incl {W S : Finset (Fin n)} {p : ℕ} :
    S ∈ (inclParity W p).carrier ↔ S ⊆ W ∧ S.card ≤ p ∧ S.card % 2 = 1 := by
  rw [RankSelection.mem_carrier]
  simp only [inclParity,Finset.empty_subset,true_and,List.mem_range']
  constructor
  · rintro ⟨sub,⟨i,hi,he⟩,j,hj,_⟩
    exact ⟨sub,by omega,by omega⟩
  · rintro ⟨sub,sz,par⟩
    have le := Finset.card_le_card sub
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨sub,⟨S.card/2,by omega,by omega⟩,i,hi,sub hi⟩

private theorem cm_incl (W : Finset (Fin n)) (p : ℕ) :
    @CMdim _ (enumOrder _) (orderComplex (inclParity W p).carrier)
      ((((min W.card p + 1)/2 : ℕ) : ℤ)-1) := by
  let Z := inclParity W p
  by_cases non : W.Nonempty
  · have h := Z.pure_dim (enumOrder _) non
    exact ⟨h.1,Z.cm _,by simpa [Z,inclParity] using h.2⟩
  · have eq : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp non
    apply @CMdim_of_sized _ (enumOrder _) _ _ (Z.cm _)
    intro C h
    have ce : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨sub,_,odd⟩ := mem_incl.mp ((mem_orderComplex.mp h).1 hs)
      have em : s = ∅ := Finset.subset_empty.mp (eq ▸ sub)
      simp [em] at odd
    exact ⟨C,h,Finset.Subset.rfl,by simp [ce,eq]⟩

abbrev Label (n : ℕ) := Fin n → Option Bool
noncomputable def labelOrder (n : ℕ) : LinearOrder (Label n) := enumOrder _
attribute [local instance] labelOrder

variable {n a b : ℕ}

def supp (s : Label n) := Finset.univ.filter (fun i => s i ≠ none)

def fits (X : Signs n) (s : Label n) := ∀ i b, s i = some b → b ∈ X i

noncomputable def labels (X : Signs n) (p : ℕ) : Finset (Label n) := by
  classical
  exact Finset.univ.filter (fun s => fits X s ∧ (supp s).card ≤ p ∧ (supp s).card % 2 = 1)

theorem mem_labels {X : Signs n} {s : Label n} {p : ℕ} :
    s ∈ labels X p ↔ fits X s ∧ (supp s).card ≤ p ∧ (supp s).card % 2 = 1 := by
  simp [labels]

def leLabel (s t : Label n) := ∀ i, s i = none ∨ s i = t i

def comparable (s t : Label n) : Bool :=
  decide ((∀ i, s i = none ∨ s i = t i) ∨ (∀ i, t i = none ∨ t i = s i))

theorem comp_iff (s t : Label n) :
    comparable s t = true ↔ leLabel s t ∨ leLabel t s := by
  simp [comparable,leLabel]

def pick (X : Signs n) (S : Finset (Fin n)) : Label n :=
  fun i => if i ∈ S then some (chooseSign X i) else none

theorem supp_pick (X : Signs n) (S : Finset (Fin n)) : supp (pick X S) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [supp,pick,h]

theorem supp_allowed {X : Signs n} {s : Label n} (h : fits X s) :
    supp s ⊆ supportSigns X := by
  intro i hi
  have ne : s i ≠ none := (Finset.mem_filter.mp hi).2
  cases e : s i with
  | none => exact (ne e).elim
  | some b => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, h i b e⟩

theorem pick_fits (X : Signs n) {S : Finset (Fin n)} (h : S ⊆ supportSigns X) :
    fits X (pick X S) := by
  intro i b e
  by_cases hi : i ∈ S
  · simp only [pick,if_pos hi,Option.some.injEq] at e
    exact e ▸ chosen_sign (h hi)
  · simp [pick,hi] at e

theorem pick_supp {X : Signs n} (fixed : freeSigns X = ∅) {s : Label n} (h : fits X s) :
    pick X (supp s) = s := by
  funext i
  cases e : s i with
  | none => simp [pick,supp,e]
  | some b => simp [pick,supp,e,only_sign fixed (h i b e)]

theorem le_pick (X : Signs n) (S T : Finset (Fin n)) :
    leLabel (pick X S) (pick X T) ↔ S ⊆ T := by
  constructor
  · intro h i hi
    by_contra hn
    simpa [pick,hi,hn] using h i
  · intro h i
    by_cases hi : i ∈ S
    · exact Or.inr (by simp [pick,hi,h hi])
    · exact Or.inl (by simp [pick,hi])

theorem bool_part (W : Finset (Fin n)) (p : ℕ) :
    @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (inclParity W p).carrier compSupport)
      ((((min W.card p + 1)/2 : ℕ) : ℤ)-1) := by
  have chart : @flag _ (enumOrder _) _ (inclParity W p).carrier compSupport =
      orderComplex (inclParity W p).carrier := by
    ext C
    rw [@mem_flag _ (enumOrder _) _,mem_orderComplex]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro h x hx y hy
      by_cases e : x = y
      · exact Or.inl e.le
      · exact of_decide_eq_true (h x hx y hy e)
    · exact fun h x hx y hy _ => decide_eq_true (h x hx y hy)
  rw [chart]
  exact cm_incl W p

abbrev level (X : Signs n) (p : ℕ) : ℤ := (((min (supportSigns X).card p + 1)/2 : ℕ) : ℤ)-1

theorem fixed_part (X : Signs n) (p : ℕ) (fixed : freeSigns X = ∅) :
    CMdim (flag (labels X p) comparable) (level X p) := by
  letI : LinearOrder (Finset (Fin n)) := enumOrder _
  refine flag_chart supp (pick X) ?_ ?_ ?_ ?_ ?_ (bool_part (supportSigns X) p)
  · intro s hs
    obtain ⟨f,pos,par⟩ := mem_labels.mp hs
    exact mem_incl.mpr ⟨supp_allowed f,pos,par⟩
  · intro S hS
    obtain ⟨sub,pos,par⟩ := mem_incl.mp hS
    exact mem_labels.mpr ⟨pick_fits X sub,by rwa [supp_pick],by rwa [supp_pick]⟩
  · exact fun s hs => pick_supp fixed (mem_labels.mp hs).1
  · exact fun S _ => supp_pick X S
  · intro s hs t ht _
    rw [comp_iff]
    change _ ↔ decide (supp s ⊆ supp t ∨ supp t ⊆ supp s) = true
    rw [decide_eq_true_eq]
    have eqs := pick_supp fixed (mem_labels.mp hs).1
    have eqt := pick_supp fixed (mem_labels.mp ht).1
    simpa only [eqs,eqt] using or_congr (le_pick X (supp s) (supp t)) (le_pick X (supp t) (supp s))

def allows (r z : Option Bool) := z = none ∨ z = r

theorem labels_cut {X : Signs n} {u : Fin n} (hu : u ∈ freeSigns X)
    (r : Option Bool) (s : Label n) (p : ℕ) :
    s ∈ labels (partSign X u r) p ↔ s ∈ labels X p ∧ allows r (s u) := by
  have localFit : (∀ b, s u = some b → b ∈ r.toFinset) ↔ allows r (s u) := by
    generalize s u = z
    revert z r
    unfold allows
    decide
  have fit : fits (partSign X u r) s ↔ fits X s ∧ allows r (s u) := by
    have xu := (Finset.mem_filter.mp hu).2
    constructor
    · intro h
      constructor
      · intro j b e
        by_cases eq : j = u
        · subst j; rw [xu]; exact Finset.mem_univ _
        · simpa [partSign,eq] using h j b e
      · exact localFit.mp (fun b e => by simpa [partSign] using h u b e)
    · rintro ⟨h,m⟩ j b e
      by_cases eq : j = u
      · subst j; simpa [partSign] using localFit.mpr m b e
      · simpa [partSign,eq] using h j b e
  rw [mem_labels,mem_labels,fit]
  tauto

theorem glue_faces {V : Type} [LinearOrder V]
    (A B I K : Finset (Finset V)) (d j : ℤ)
    (cover : ∀ C, (C ∈ A ∨ C ∈ B) ↔ C ∈ K)
    (meet : ∀ C, (C ∈ A ∧ C ∈ B) ↔ C ∈ I)
    (hA : CMdim A d) (hB : CMdim B d) (hI : CMdim I j) (dimBound : d-1 ≤ j) :
    CMdim K d := by
  have un : A ∪ B = K := Finset.ext (fun C => Finset.mem_union.trans (cover C))
  have inter : A ∩ B = I := Finset.ext (fun C => Finset.mem_inter.trans (meet C))
  rw [← un]
  exact cm_glue_ge (A := A) (B := B) (n := d) (k := j) hA hB (inter.symm ▸ hI) dimBound

theorem signed_part (X : Signs n) (p : ℕ) :
    CMdim (flag (labels X p) comparable) (level X p) := by
  classical
  generalize e : (freeSigns X).card = k
  induction k using Nat.strong_induction_on generalizing X with
  | h k ih =>
    obtain fixed | ⟨u,hu⟩ := (freeSigns X).eq_empty_or_nonempty
    · exact fixed_part X p fixed
    let K (r : Option Bool) := flag (labels (partSign X u r) p) comparable
    have smaller (r : Option Bool) : CMdim (K r) (level (partSign X u r) p) := by
      apply ih _ _ (partSign X u r) rfl
      have drop := Finset.card_erase_add_one hu
      rw [cut_free hu]; omega
    have sides (b : Bool) : CMdim (K (some b)) (level X p) := by
      simpa only [level,cut_support hu,Option.isSome_some,if_true] using smaller (some b)
    have xu : X u = Finset.univ := (Finset.mem_filter.mp hu).2
    have ud : u ∈ supportSigns X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [xu]; exact Finset.univ_nonempty⟩
    have bound : level X p - 1 ≤ level (partSign X u none) p := by
      have drop := Finset.card_erase_add_one ud
      simp only [level,cut_support hu,Option.isSome_none,Bool.false_eq_true,if_false]
      omega
    have fm (r) (C : Finset (Label n)) : C ∈ K r ↔
        C ∈ flag (labels X p) comparable ∧ ∀ s ∈ C, allows r (s u) := by
      simp only [K,mem_flag]
      constructor
      · rintro ⟨sub,pairs⟩
        exact ⟨⟨fun s hs => ((labels_cut hu ..).mp (sub hs)).1,pairs⟩,
          fun s hs => ((labels_cut hu ..).mp (sub hs)).2⟩
      · rintro ⟨⟨sub,pairs⟩,localCond⟩
        exact ⟨fun s hs => (labels_cut hu ..).mpr ⟨sub hs,localCond s hs⟩,pairs⟩
    have cover (C : Finset (Label n)) :
        (C ∈ K (some true) ∨ C ∈ K (some false)) ↔ C ∈ flag (labels X p) comparable := by
      rw [fm,fm]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hc
        by_cases ex : ∃ s ∈ C, s u = some true
        · obtain ⟨s,hs,es⟩ := ex
          refine Or.inl ⟨hc,?_⟩
          intro t ht
          by_cases eq : s = t
          · subst t; exact Or.inr es
          rcases (comp_iff s t).mp ((mem_flag.mp hc).2 s hs t ht eq) with st | ts
          · rcases st u with h | h
            · rw [es] at h; contradiction
            · exact Or.inr (h.symm.trans es)
          · rcases ts u with h | h
            · exact Or.inl h
            · exact Or.inr (h.trans es)
        · refine Or.inr ⟨hc,?_⟩
          intro s hs
          have hn : s u ≠ some true := fun e => ex ⟨s,hs,e⟩
          cases es : s u with
          | none => exact Or.inl rfl
          | some b =>
            cases b
            · exact Or.inr rfl
            · exact (hn es).elim
    have meet (C : Finset (Label n)) :
        (C ∈ K (some true) ∧ C ∈ K (some false)) ↔ C ∈ K none := by
      have tab : ∀ z : Option Bool, allows none z ↔ allows (some true) z ∧ allows (some false) z := by
        unfold allows; decide
      simp only [fm,tab,forall_and]
      tauto
    exact glue_faces (K (some true)) (K (some false)) (K none) (flag (labels X p) comparable)
      (level X p) (level (partSign X u none) p) cover meet (sides true) (sides false) (smaller none) bound

section TwoSides

variable {t N : ℕ}
abbrev CycleSet (t : ℕ) := Finset (Fin t)

def mask (W : CycleSet t) : Signs t := fun i => if i ∈ W then Finset.univ else ∅

theorem mask_support (W : CycleSet t) : supportSigns (mask W) = W := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have used : (mask W i).Nonempty := (Finset.mem_filter.mp hi).2
    by_contra absent
    simpa [mask,absent] using used
  · intro hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (show (mask W i).Nonempty by simp [mask,hi])⟩

theorem fits_mask (W : CycleSet t) (f : Label t) : fits (mask W) f ↔ supp f ⊆ W := by
  constructor
  · intro h
    simpa only [mask_support] using supp_allowed h
  · intro h i v hv
    have hi := h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hv]⟩ : i ∈ supp f)
    simp [mask,hi]

def tag : L57J.Lab t N → Bool
  | .inl _ => true
  | .inr _ => false

def readSign : L57J.Lab t N → Label t
  | .inl (_,f) => f
  | .inr (.inl (_,f)) => f
  | .inr (.inr _) => fun _ => none

def encode (N : ℕ) (b : Bool) (f : Label t) : L57J.Lab t N :=
  if b then .inl (supp f,f) else .inr (.inl (supp f,f))

@[simp] theorem tag_encode (b : Bool) (f : Label t) : tag (encode N b f) = b := by cases b <;> rfl
@[simp] theorem read_encode (b : Bool) (f : Label t) : readSign (encode N b f) = f := by cases b <;> rfl

def regular (x : L57J.Lab t N) := encode N (tag x) (readSign x) = x

def sideEdge (x y : L57J.Lab t N) :=
  if tag x = tag y then comparable (readSign x) (readSign y) else true

noncomputable def boxVerts (N : ℕ) (W : Bool → CycleSet t) (k : Bool → ℕ) : Finset (L57J.Lab t N) := by
  classical exact Finset.univ.filter (fun x => regular x ∧ readSign x ∈ labels (mask (W (tag x))) (k (tag x)))

theorem mem_boxVerts (W : Bool → CycleSet t) (k : Bool → ℕ) (x : L57J.Lab t N) :
    x ∈ boxVerts N W k ↔ regular x ∧ supp (readSign x) ⊆ W (tag x) ∧
      (supp (readSign x)).card ≤ k (tag x) ∧ (supp (readSign x)).card % 2 = 1 := by
  simp [boxVerts,mem_labels,fits_mask]

noncomputable def box [LinearOrder (L57J.Lab t N)] (W : Bool → CycleSet t) (k : Bool → ℕ) :=
  flag (boxVerts N W k) sideEdge

def sideDim (W : Bool → CycleSet t) (k : Bool → ℕ) (b : Bool) : ℤ :=
  (((min (W b).card (k b) + 1)/2 : ℕ) : ℤ) - 1

theorem one_side [LinearOrder (L57J.Lab t N)] (W : Bool → CycleSet t) (k : Bool → ℕ) (b : Bool) :
    CMdim (flag ((boxVerts N W k).filter (fun x => tag x = b)) sideEdge) (sideDim W k b) := by
  classical
  let cm := signed_part (mask (W b)) (k b)
  apply flag_chart readSign (encode N b) _ _ _ _ _ (by
    simpa only [level,mask_support,sideDim] using cm)
  · intro x hx
    obtain ⟨h,eq⟩ := Finset.mem_filter.mp hx
    simpa only [eq] using (Finset.mem_filter.mp h).2.2
  · intro f hf
    apply Finset.mem_filter.mpr
    refine ⟨?_,tag_encode ..⟩
    apply (mem_boxVerts W k _).mpr
    obtain ⟨fit,cap,odd⟩ := mem_labels.mp hf
    simpa only [regular,tag_encode,read_encode] using
      (show encode N b f = encode N b f ∧ supp f ⊆ W b ∧ (supp f).card ≤ k b ∧ (supp f).card % 2 = 1 from
        ⟨rfl,(fits_mask _ _).mp fit,cap,odd⟩)
  · intro x hx
    obtain ⟨h,eq⟩ := Finset.mem_filter.mp hx
    simpa only [regular,eq] using ((mem_boxVerts W k x).mp h).1
  · exact fun f _ => read_encode b f
  · intro x hx y hy _
    simp [sideEdge,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2]

theorem box_cm [LinearOrder (L57J.Lab t N)] (W : Bool → CycleSet t) (k : Bool → ℕ) :
    CMdim (box (N := N) W k) (sideDim W k true + sideDim W k false + 1) := by
  have right := one_side (N := N) W k false
  unfold box
  apply flag_split (fun x => tag x = true) _ (one_side W k true)
  · simpa only [Bool.not_eq_true] using right
  · intro x _ hx y _ hy
    simp [sideEdge,hx,show tag y = false by cases e : tag y <;> simp_all]

noncomputable def grounds (L : Fin t → ℕ) (pos : Fin t → Bool) (b : Bool) : CycleSet t :=
  if b then AI.setP L pos else AI.setM L pos

theorem grounds_disjoint (L : Fin t → ℕ) (pos : Fin t → Bool) :
    Disjoint (AI.setP L pos) (AI.setM L pos) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have h := (Finset.mem_filter.mp hi).2.1
  have g := (Finset.mem_filter.mp hj).2.1
  simp_all

theorem wt_parity (L : Fin t → ℕ) (S : CycleSet t) (h : ∀ i ∈ S, L i % 2 = 1) :
    AI.wt L S % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [AI.wt]
  | @insert i S hi ih =>
    have e := h i (Finset.mem_insert_self ..)
    have u := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [AI.wt,Finset.sum_insert hi,Finset.card_insert_of_notMem hi] at u ⊢
    omega

theorem wt_le_total (L : Fin t → ℕ) (S : CycleSet t) :
    AI.wt L S ≤ AI.wt L Finset.univ :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ S)

theorem wt_lt_total {L : Fin t → ℕ} (hL : ∀ i, 0 < L i) (S : CycleSet t) :
    AI.wt L S < AI.wt L Finset.univ ↔ S ≠ Finset.univ := by
  constructor
  · rintro h rfl
    exact lt_irrefl _ h
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.not_subset.mp (fun sub : Finset.univ ⊆ S =>
      h (Finset.Subset.antisymm (Finset.subset_univ _) sub))
    have le := wt_le_total L (insert i S)
    have pos := hL i
    simp only [AI.wt,Finset.sum_insert hi] at le ⊢
    omega

theorem pureLabel_iff {L : Fin t → ℕ} {pos : Fin t → Bool} (v : AI.ValidType N L pos)
    (noE : AI.setE L pos = ∅) (b : Bool) (S : CycleSet t) (f : Label t) :
    (if b then L57J.IsLeftLabel N L pos S f else L57J.IsRightLabel N L pos S f) ↔
      supp f = S ∧ S ⊆ grounds L pos b ∧ S.card % 2 = 1 := by
  classical
  have parity (sub : S ⊆ grounds L pos b) : AI.wt L S % 2 = S.card % 2 := by
    apply wt_parity
    intro i hi
    have m := sub hi
    cases b <;> exact (Finset.mem_filter.mp m).2.2
  have le := wt_le_total L S
  rw [v.2.2.2.1] at le
  have even := v.2.2.1
  cases b <;>
    simp only [Bool.false_eq_true,if_false,if_true,grounds,L57J.IsLeftLabel,L57J.IsRightLabel,
      noE,Finset.union_empty] at * <;>
    change (_ ∧ _ ∧ _ ∧ _ ∧ supp f = S) ↔ _ <;>
    constructor
  all_goals first
    | rintro ⟨_,_,h,o,e⟩; exact ⟨e,h,(parity h) ▸ o⟩
    | rintro ⟨e,h,o⟩
      have wt := parity h
      exact ⟨Finset.card_pos.mp (by omega), by omega,h,by omega,e⟩

def capacity (W : Bool → CycleSet t) : Bool → ℕ := fun b => (W b).card

theorem label_iff {L : Fin t → ℕ} {pos : Fin t → Bool} (v : AI.ValidType N L pos)
    (noE : AI.setE L pos = ∅) (x : L57J.Lab t N) :
    L57J.IsLabel N L pos x ↔ x ∈ boxVerts N (grounds L pos) (capacity (grounds L pos)) := by
  rw [mem_boxVerts]
  rcases x with ⟨S,f⟩ | ⟨S,f⟩ | ⟨S,f,g,a,b⟩
  · change L57J.IsLeftLabel _ _ _ _ _ ↔ _
    rw [show L57J.IsLeftLabel N L pos S f ↔ _ from pureLabel_iff v noE true S f]
    simp [regular,encode,tag,readSign,capacity]
    constructor
    · rintro ⟨rfl,h,o⟩
      exact ⟨rfl,h,Finset.card_le_card h,o⟩
    · rintro ⟨e,h,_,o⟩
      injection e with p
      have eq : supp f = S := congrArg Prod.fst p
      exact ⟨eq,eq ▸ h,eq ▸ o⟩
  · change L57J.IsRightLabel _ _ _ _ _ ↔ _
    rw [show L57J.IsRightLabel N L pos S f ↔ _ from pureLabel_iff v noE false S f]
    simp [regular,encode,tag,readSign,capacity]
    constructor
    · rintro ⟨rfl,h,o⟩
      exact ⟨rfl,h,Finset.card_le_card h,o⟩
    · rintro ⟨e,h,_,o⟩
      injection e with p
      have eq : supp f = S := congrArg Prod.fst (Sum.inl.inj p)
      exact ⟨eq,eq ▸ h,eq ▸ o⟩
  · change L57J.IsMixedLabel _ _ _ _ _ _ _ _ ↔ _
    simp [L57J.IsMixedLabel,noE,regular,encode,tag,readSign]
    grind

end TwoSides

section Compatibility

variable {t N : ℕ}
variable {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem extension_iff {f g : Label t} (ne : f ≠ g) :
    leLabel f g ↔ supp f ⊂ supp g ∧ ∀ i ∈ supp f, g i = f i := by
  have on {h : Label t} {i : Fin t} : i ∈ supp h ↔ h i ≠ none := by simp [supp]
  constructor
  · intro le
    have ag : ∀ i ∈ supp f, g i = f i := by
      intro i hi
      exact ((le i).resolve_left (on.mp hi)).symm
    have sub : supp f ⊆ supp g := fun i hi => on.mpr (by rw [ag i hi]; exact on.mp hi)
    refine ⟨lt_of_le_of_ne sub ?_,ag⟩
    intro eq
    apply ne
    funext i
    by_cases hi : i ∈ supp f
    · exact (ag i hi).symm
    · have hj : i ∉ supp g := eq ▸ hi
      exact (not_not.mp (on.not.mp hi)).trans (not_not.mp (on.not.mp hj)).symm
  · rintro ⟨_,ag⟩ i
    by_cases hi : f i = none
    · exact Or.inl hi
    · exact Or.inr (ag i (on.mpr hi)).symm

def covered (W : Bool → CycleSet t) := W true ∪ W false = Finset.univ

theorem opposite_iff (v : AI.ValidType N L pos) {S U : CycleSet t}
    (hs : S ⊆ AI.setP L pos) (hu : U ⊆ AI.setM L pos) :
    Disjoint S U ∧ AI.wt L S + AI.wt L U < N ↔
    ¬ (covered (grounds L pos) ∧ S = AI.setP L pos ∧ U = AI.setM L pos) := by
  have dis := grounds_disjoint L pos
  have ds : Disjoint S U := dis.mono hs hu
  have eq : AI.wt L (S ∪ U) = AI.wt L S + AI.wt L U := Finset.sum_union ds
  rw [and_iff_right ds, ← eq, ← v.2.2.2.1, wt_lt_total v.1]
  apply not_congr
  change S ∪ U = Finset.univ ↔ AI.setP L pos ∪ AI.setM L pos = Finset.univ ∧ _ ∧ _
  constructor
  · intro un
    have both (i : Fin t) : i ∈ S ∨ i ∈ U :=
      Finset.mem_union.mp (un.symm ▸ Finset.mem_univ i)
    refine ⟨Finset.Subset.antisymm (Finset.subset_univ _) (un ▸ Finset.union_subset_union hs hu),
      Finset.Subset.antisymm hs (fun i hi => (both i).resolve_right (fun h => Finset.disjoint_left.mp dis hi (hu h))),
      Finset.Subset.antisymm hu (fun i hi => (both i).resolve_left (fun h => Finset.disjoint_left.mp dis (hs h) hi))⟩
  · rintro ⟨c,rfl,rfl⟩
    exact c

def fullAt (W : Bool → CycleSet t) (x : L57J.Lab t N) :=
  supp (readSign x) = W (tag x)

theorem compat_iff (v : AI.ValidType N L pos) {x y : L57J.Lab t N}
    (hx : x ∈ boxVerts N (grounds L pos) (capacity (grounds L pos)))
    (hy : y ∈ boxVerts N (grounds L pos) (capacity (grounds L pos))) (ne : x ≠ y) :
    L57J.LabCompat N L x y ↔ sideEdge x y = true ∧
      ¬ (covered (grounds L pos) ∧ tag x ≠ tag y ∧ fullAt (grounds L pos) x ∧ fullAt (grounds L pos) y) := by
  obtain ⟨rx,sx,_,_⟩ := (mem_boxVerts ..).mp hx
  obtain ⟨ry,sy,_,_⟩ := (mem_boxVerts ..).mp hy
  let f := readSign x
  let g := readSign y
  let b := tag x
  let c := tag y
  change encode N b f = x at rx
  change encode N c g = y at ry
  change supp f ⊆ grounds L pos b at sx
  change supp g ⊆ grounds L pos c at sy
  have enc (b c : Bool) (f g : Label t) (sx : supp f ⊆ grounds L pos b)
      (sy : supp g ⊆ grounds L pos c) (ne : encode N b f ≠ encode N c g) :
      L57J.LabCompat N L (encode N b f) (encode N c g) ↔
        sideEdge (encode N b f) (encode N c g) = true ∧
          ¬ (covered (grounds L pos) ∧ tag (encode N b f) ≠ tag (encode N c g) ∧
              fullAt (grounds L pos) (encode N b f) ∧ fullAt (grounds L pos) (encode N c g)) := by
    cases b <;> cases c
    all_goals simp only [sideEdge,tag_encode,read_encode,fullAt,Bool.false_eq_true,Bool.true_eq_false,
      ne_eq,not_true_eq_false,not_false_eq_true,and_false,false_and,true_and,and_true,
      ite_true,ite_false] at *
    · have h : f ≠ g := fun eq => ne (congrArg (encode N false) eq)
      change _ ↔ comparable f g = true
      rw [comp_iff,extension_iff h,extension_iff h.symm]
      rfl
    · change (Disjoint (supp g) (supp f) ∧ AI.wt L (supp g) + AI.wt L (supp f) < N) ↔ _
      simpa [grounds,and_left_comm,and_comm,and_assoc] using opposite_iff v sy sx
    · change (Disjoint (supp f) (supp g) ∧ AI.wt L (supp f) + AI.wt L (supp g) < N) ↔ _
      exact opposite_iff v sx sy
    · have h : f ≠ g := fun eq => ne (congrArg (encode N true) eq)
      change _ ↔ comparable f g = true
      rw [comp_iff,extension_iff h,extension_iff h.symm]
      rfl
  have en := enc b c f g sx sy (by simpa only [rx,ry] using ne)
  simpa only [rx,ry] using en

def hits (W : Bool → CycleSet t) (C : Finset (L57J.Lab t N)) (b : Bool) :=
  ∃ x ∈ C, tag x = b ∧ fullAt W x

theorem jface_iff [LinearOrder (L57J.Lab t N)] (v : AI.ValidType N L pos)
    (noE : AI.setE L pos = ∅) (C : Finset (L57J.Lab t N)) :
    C ∈ L57J.J11 N L pos ↔
      C ∈ box (grounds L pos) (capacity (grounds L pos)) ∧
        ¬ (covered (grounds L pos) ∧ hits (grounds L pos) C true ∧ hits (grounds L pos) C false) := by
  let W := grounds L pos
  change _ ↔ C ∈ box W (capacity W) ∧ ¬ (covered W ∧ hits W C true ∧ hits W C false)
  have j : C ∈ L57J.J11 N L pos ↔ L57J.IsJFace N L pos C := by simp [L57J.J11]
  rw [j]
  constructor
  · rintro ⟨vs,edges⟩
    have sub : C ⊆ boxVerts N W (capacity W) := fun x hx => (label_iff v noE x).mp (vs x hx)
    refine ⟨mem_flag.mpr ⟨sub,fun x hx y hy ne => ((compat_iff v (sub hx) (sub hy) ne).mp (edges x hx y hy ne)).1⟩,?_⟩
    rintro ⟨cov,⟨x,hx,tx,fx⟩,⟨y,hy,ty,fy⟩⟩
    have tags : tag x ≠ tag y := by rw [tx,ty]; decide
    have ne : x ≠ y := fun e => tags (congrArg tag e)
    exact ((compat_iff v (sub hx) (sub hy) ne).mp (edges x hx y hy ne)).2 ⟨cov,tags,fx,fy⟩
  · rintro ⟨hc,avoid⟩
    obtain ⟨sub,edges⟩ := mem_flag.mp hc
    refine ⟨fun x hx => (label_iff v noE x).mpr (sub hx),?_⟩
    intro x hx y hy ne
    apply (compat_iff v (sub hx) (sub hy) ne).mpr
    refine ⟨edges x hx y hy ne,?_⟩
    rintro ⟨cov,op,fx,fy⟩
    apply avoid
    cases tx : tag x <;> cases ty : tag y
    · exact (op (tx.trans ty.symm)).elim
    · exact ⟨cov,⟨y,hy,ty,fy⟩,⟨x,hx,tx,fx⟩⟩
    · exact ⟨cov,⟨x,hx,tx,fx⟩,⟨y,hy,ty,fy⟩⟩
    · exact (op (tx.trans ty.symm)).elim

end Compatibility

section Assembly

variable {t N : ℕ} [LinearOrder (L57J.Lab t N)]

def cutCap (W : Bool → CycleSet t) (cut : Bool → Bool) (b : Bool) :=
  if cut b then (W b).card - 1 else (W b).card

theorem mem_cut (W : Bool → CycleSet t) (odd : ∀ b, (W b).card % 2 = 1)
    (cut : Bool → Bool) (C : Finset (L57J.Lab t N)) :
    C ∈ box W (cutCap W cut) ↔ C ∈ box W (capacity W) ∧ ∀ b, cut b = true → ¬ hits W C b := by
  simp only [box,mem_flag]
  constructor
  · rintro ⟨sub,ed⟩
    have vertex (x) (hx : x ∈ C) := (mem_boxVerts W _ x).mp (sub hx)
    refine ⟨⟨fun x hx => (mem_boxVerts ..).mpr ⟨(vertex x hx).1,(vertex x hx).2.1,
      Finset.card_le_card (vertex x hx).2.1,(vertex x hx).2.2.2⟩,ed⟩,?_⟩
    rintro b cb ⟨x,hx,tx,fx⟩
    have bound := (vertex x hx).2.2.1
    unfold fullAt at fx
    rw [fx,cutCap,tx,cb] at bound
    have o := odd b
    simp only [ite_true] at bound
    omega
  · rintro ⟨⟨sub,ed⟩,no⟩
    refine ⟨?_,ed⟩
    intro x hx
    obtain ⟨reg,ss,_,par⟩ := (mem_boxVerts ..).mp (sub hx)
    apply (mem_boxVerts ..).mpr
    refine ⟨reg,ss,?_,par⟩
    unfold cutCap
    split
    · rename_i h
      have ne : supp (readSign x) ≠ W (tag x) := fun e => no _ h ⟨x,hx,rfl,e⟩
      have lt := Finset.card_lt_card (lt_of_le_of_ne ss ne)
      omega
    · exact Finset.card_le_card ss

theorem hit_parity (W : Bool → CycleSet t) {C : Finset (L57J.Lab t N)}
    (hc : C ∈ box W (capacity W)) {b : Bool} (hit : hits W C b) : (W b).card % 2 = 1 := by
  obtain ⟨x,hx,tx,fx⟩ := hit
  have par := ((mem_boxVerts ..).mp ((mem_flag.mp hc).1 hx)).2.2.2
  change supp (readSign x) = W (tag x) at fx
  rwa [fx,tx] at par

/-- The two capped joins have equal dimension when both full supports have odd
size and exhaust the cycles. Their intersection cuts both full ranks. -/
theorem labelCM {L : Fin t → ℕ} {pos : Fin t → Bool} (v : AI.ValidType N L pos)
    (noE : AI.setE L pos = ∅) : F1.IsCM (L57J.J11 N L pos) := by
  let W := grounds L pos
  let J := L57J.J11 N L pos
  have face (C : Finset (L57J.Lab t N)) :
      C ∈ J ↔ C ∈ box W (capacity W) ∧ ¬ (covered W ∧ hits W C true ∧ hits W C false) :=
    jface_iff v noE C
  by_cases boundary : covered W ∧ ∀ b, (W b).card % 2 = 1
  · let A := box (N := N) W (cutCap W (! ·))
    let B := box (N := N) W (cutCap W id)
    let I := box (N := N) W (cutCap W (fun _ => true))
    have a (C : Finset (L57J.Lab t N)) : C ∈ A ↔ C ∈ box W (capacity W) ∧ ¬ hits W C false := by
      change C ∈ box W (cutCap W (! ·)) ↔ _
      rw [mem_cut W boundary.2]
      simp
    have b (C : Finset (L57J.Lab t N)) : C ∈ B ↔ C ∈ box W (capacity W) ∧ ¬ hits W C true := by
      change C ∈ box W (cutCap W id) ↔ _
      rw [mem_cut W boundary.2]
      simp
    have i (C : Finset (L57J.Lab t N)) : C ∈ I ↔ C ∈ box W (capacity W) ∧
        ¬ hits W C true ∧ ¬ hits W C false := by
      change C ∈ box W (cutCap W (fun _ => true)) ↔ _
      rw [mem_cut W boundary.2]
      simp [Bool.forall_bool,and_comm,and_left_comm,and_assoc]
    have cover C : (C ∈ A ∨ C ∈ B) ↔ C ∈ J := by rw [face,a,b]; have := boundary.1; tauto
    have meet C : (C ∈ A ∧ C ∈ B) ↔ C ∈ I := by rw [a,b,i]; tauto
    let d := sideDim W (cutCap W id) true + sideDim W (cutCap W id) false + 1
    let j := sideDim W (cutCap W (fun _ => true)) true + sideDim W (cutCap W (fun _ => true)) false + 1
    have ot := boundary.2 true
    have ofa := boundary.2 false
    have dims : sideDim W (cutCap W (! ·)) true + sideDim W (cutCap W (! ·)) false + 1 = d ∧ d-1 ≤ j := by
      simp [d,j,sideDim,cutCap]
      omega
    have ha : CMdim A d := dims.1 ▸ box_cm W (cutCap W (! ·))
    exact (glue_faces A B I J d j cover meet ha (box_cm W _) (box_cm W _) dims.2).2.1
  · have eq : J = box W (capacity W) := by
      ext C
      rw [face]
      refine and_iff_left_of_imp ?_
      rintro hc ⟨cov,ht,hf⟩
      exact boundary ⟨cov,fun b => by cases b <;> first | exact hit_parity W hc hf | exact hit_parity W hc ht⟩
    change F1.IsCM J
    rw [eq]
    exact (box_cm W _).2.1

end Assembly

end HXG2JAux

theorem SMG2J.unitProof_G2J : SMG2J.UNIT_G2J := by
  intro n t L pos ord valid noE
  exact HXG2JAux.labelCM valid noE

namespace SMBRID

open F1 F16 F18 L57C1 L57K

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- For every M >= 2, every finite Coxeter system Q of type D_(2M) with the bicolouring in which the two end nodes of the fork are black, delta the diagram involution that exchanges these two nodes, and every u in W(Q): there are a signed permutation p of the 2M axes with an odd number of negative signs and a compatibility degree d such that the twisted orbit-face complex of SR o u o delta on the cluster-parking complex of Q is isomorphic, as a simplicial complex, to K(p).
Library: CPF, K.
`dnEdge` (the edges of the diagram D_n on 0, ..., n-1: the path 0 - 1 - ... - (n-2) and the edge (n-3) - (n-1)) and `IsDnSwap` (a
numbering `e` of the nodes of `Q` by 0, ..., 2M-1 under which the matrix is the one of D_(2M), node `i` is white exactly when `i + 1` is a
white node of the root layer, and `δ` exchanges the two last nodes and fixes the others).
fidelity pending -/
def dnEdge (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 2 ≤ n) ∨ (j + 1 = i ∧ i + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (j + 3 = n ∧ i + 1 = n)

/-- `e` numbers the nodes of `Q` as the simple roots of the root layer (node `i` of `Fin (2M)` is the simple root `a_(i+1)`). -/
def IsDnSwap (M : ℕ) (Q : CoxFactor) (δ : Equiv.Perm Q.B) (e : Q.B ≃ Fin (2 * M)) : Prop :=
  (∀ i j : Q.B, (i ≠ j → dnEdge (2 * M) (e i) (e j) → Q.M i j = 3) ∧ (i ≠ j → ¬ dnEdge (2 * M) (e i) (e j) → Q.M i j = 2)) ∧
    (∀ i : Q.B, Q.chi.colour i = false ↔ White (M : ℤ) (((e i : ℕ) : ℤ) + 1)) ∧
    (∀ i : Q.B, (e i : ℕ) + 2 = 2 * M → (e (δ i) : ℕ) + 1 = 2 * M) ∧
    (∀ i : Q.B, (e i : ℕ) + 1 = 2 * M → (e (δ i) : ℕ) + 2 = 2 * M) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < 2 * M → δ i = i

def UNIT_BRID : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B) (e : Q.B ≃ Fin (2 * M)), IsDnSwap M Q δ e → ∀ u : Q.G,
    ∃ (p : SPerm (2 * M)) (d : Vec → Vec → ℤ), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 ∧ IsDeg (M : ℤ) d ∧
      ∀ [LinearOrder (Finset (Vec × QVec))], F16.SimpIso (piece Q (some F16.Refl.SR) u δ) (Kp M d p)

end SMBRID

namespace HXBRIDAux

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Classical

namespace L57C3

/-- An object: an interval with integer endpoints `x ≤ y` (one lift), or a tagged radius at the integer position
`v` (one lift) with tag `s` (`true` = `+`, `false` = `-`). -/
inductive Obj where
  | iv (x y : ℤ)
  | rad (v : ℤ) (s : Bool)

/-- Strict interlacing of `[l, r]` and `[x, y]`: `l < x < r < y` or `x < l < y < r`. -/
def Interlace (l r x y : ℤ) : Prop := (l < x ∧ x < r ∧ r < y) ∨ (x < l ∧ l < y ∧ y < r)

/-- Crossing number with period `n`, the first argument held at its fixed lift and the second translated by
`k * n`: interval-interval = number of translates of the second that strictly interlace the first; interval and
radius (either order) = number of lifts `v + k * n` of the radius strictly inside the interval; two radii = `1` when
their positions differ modulo `n` and their tags are opposite, else `0`. -/
noncomputable def cr (n : ℤ) : Obj → Obj → ℕ
  | .iv l r, .iv x y => Set.ncard {k : ℤ | Interlace l r (x + k * n) (y + k * n)}
  | .iv l r, .rad v _ => Set.ncard {k : ℤ | l < v + k * n ∧ v + k * n < r}
  | .rad v _, .iv x y => Set.ncard {k : ℤ | x < v + k * n ∧ v + k * n < y}
  | .rad v s, .rad w t => if (¬ n ∣ w - v) ∧ s ≠ t then 1 else 0

/-- Equality of objects with period `n`: two intervals of the same length whose left ends differ by a multiple of
`n`; two radii with the same tag whose positions differ by a multiple of `n`. -/
def ObjEq (n : ℤ) : Obj → Obj → Prop
  | .iv l r, .iv x y => r - l = y - x ∧ n ∣ x - l
  | .rad v s, .rad w t => s = t ∧ n ∣ w - v
  | _, _ => False

/-- The objects of the model: intervals `[x, y]` with `2 ≤ y - x ≤ n - 1`, and every tagged radius. -/
def Valid (n : ℤ) : Obj → Prop
  | .iv x y => 2 ≤ y - x ∧ y - x ≤ n - 1
  | .rad _ _ => True

/-- The initial objects, `n = 2M`: `I_(2k-1) = [M-k, M+k]`, `I_(2k) = [M-k, M+k+1]` (`1 ≤ k ≤ M-1`),
`I_(n-1) = R_0^+`, `I_n = R_0^-`. -/
def init (M i : ℤ) : Obj :=
  if i = 2 * M - 1 then .rad 0 true
  else if i = 2 * M then .rad 0 false
  else if i % 2 = 1 then .iv (M - (i + 1) / 2) (M + (i + 1) / 2)
  else .iv (M - i / 2) (M + i / 2 + 1)

/-- The signed coordinate `b_i(γ) = cr(I_i, γ) - 1_(γ = I_i)`, period `n = 2M`. -/
noncomputable def b (M i : ℤ) (g : Obj) : ℤ :=
  (cr (2 * M) (init M i) g : ℤ) - (if ObjEq (2 * M) (init M i) g then 1 else 0)

/-- White nodes: the even `i` with `2 ≤ i ≤ n - 2`. -/
def White (M i : ℤ) : Prop := i % 2 = 0 ∧ 2 ≤ i ∧ i ≤ 2 * M - 2

/-- Membership of node `i` in colour `U`: `true` = `W` (white), `false` = `B` (black: the other `i` in `1..n`). -/
def InU (M : ℤ) : Bool → ℤ → Prop
  | true, i => White M i
  | false, i => 1 ≤ i ∧ i ≤ 2 * M ∧ ¬ White M i

/-- The two reflections: `F_W` (`true`) maps a position `q` to `-q` and keeps tags; `F_B` (`false`) maps `q` to
`1 - q` and reverses tags; on an interval each reflects both endpoints and puts them in increasing order. -/
def F : Bool → Obj → Obj
  | true, .iv x y => .iv (-y) (-x)
  | true, .rad v s => .rad (-v) s
  | false, .iv x y => .iv (1 - y) (1 - x)
  | false, .rad v s => .rad (1 - v) (!s)

/-- Neighbours in the `D_n` diagram, `n = 2M`, nodes `1..n`: `j = i ± 1` for `i, j ≤ n - 1`, and `n ~ n - 2`. -/
def Adj (M i j : ℤ) : Prop :=
  (1 ≤ i ∧ i ≤ 2 * M - 1 ∧ 1 ≤ j ∧ j ≤ 2 * M - 1 ∧ (j = i + 1 ∨ i = j + 1)) ∨
  (i = 2 * M ∧ j = 2 * M - 2) ∨ (i = 2 * M - 2 ∧ j = 2 * M)

/-- for every object `γ`, each colour `U` and each node `i`: `b_i(F_U γ) = b_i(γ)` when `i ∉ U`, and
`b_i(γ) + b_i(F_U γ) = ∑_(j ~ i) [b_j(γ)]_+` when `i ∈ U`. -/
def C3Statement : Prop :=
  ∀ (M : ℤ), 2 ≤ M → ∀ (g : Obj), Valid (2 * M) g → ∀ (c : Bool) (i : ℤ), 1 ≤ i → i ≤ 2 * M →
    (¬ InU M c i → b M i (F c g) = b M i g) ∧
    (InU M c i → b M i g + b M i (F c g) =
      ∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => Adj M i j), max (b M j g) 0)

section Count

lemma kbound {n a b k : ℤ} (hn : 1 ≤ n) (h1 : a < k * n) (h2 : k * n < b) :
    -(|a| + |b|) ≤ k ∧ k ≤ |a| + |b| := by
  have ha := neg_abs_le a
  have hb := le_abs_self b
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  rcases le_or_gt 0 k with hk | hk
  · have : k ≤ k * n := by nlinarith
    constructor <;> linarith
  · have : k * n ≤ k := by nlinarith
    constructor <;> linarith

lemma cnt_eq_sum (P : ℤ → Prop) [DecidablePred P] (B : ℤ) (h : ∀ k, P k → -B ≤ k ∧ k ≤ B) :
    {k : ℤ | P k}.ncard = ∑ k ∈ Finset.Icc (-B) B, if P k then 1 else 0 := by
  have hs : {k : ℤ | P k} = ↑((Finset.Icc (-B) B).filter P) := by
    ext k
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · intro hk; exact ⟨h k hk, hk⟩
    · intro hk; exact hk.2
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]

lemma cnt_win {n a b : ℤ} (hn : 1 ≤ n) (P : ℤ → Prop) [DecidablePred P]
    (h : ∀ k, k ∈ {k : ℤ | P k} → a < k * n ∧ k * n < b) :
    {k : ℤ | P k}.ncard = ∑ k ∈ Finset.Icc (-(|a| + |b|)) (|a| + |b|), if P k then 1 else 0 :=
  cnt_eq_sum P _ (fun k hk => kbound hn (h k hk).1 (h k hk).2)

lemma cnt_congr {P Q : ℤ → Prop} (h : ∀ k, P k ↔ Q k) : {k : ℤ | P k}.ncard = {k : ℤ | Q k}.ncard := by
  congr 1; ext k; exact h k

lemma cnt_neg (P : ℤ → Prop) : {k : ℤ | P (-k)}.ncard = {k : ℤ | P k}.ncard := by
  have : {k : ℤ | P (-k)} = (fun k => -k) '' {k : ℤ | P k} := by
    ext k; simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hk; exact ⟨-k, hk, neg_neg k⟩
    · rintro ⟨j, hj, rfl⟩; show P (- -j); rw [neg_neg]; exact hj
  rw [this, Set.ncard_image_of_injective _ neg_injective]

lemma cnt_shift (P : ℤ → Prop) (a : ℤ) : {k : ℤ | P (k + a)}.ncard = {k : ℤ | P k}.ncard := by
  have : {k : ℤ | P (k + a)} = (fun k => k - a) '' {k : ℤ | P k} := by
    ext k; simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hk; exact ⟨k + a, hk, by ring⟩
    · rintro ⟨j, hj, rfl⟩; show P (j - a + a); rw [sub_add_cancel]; exact hj
  rw [this, Set.ncard_image_of_injective _ sub_left_injective]

lemma cnt_refl (P : ℤ → Prop) (c : ℤ) : {k : ℤ | P (c - k)}.ncard = {k : ℤ | P k}.ncard := by
  have h1 := cnt_neg (fun k => P (k + c))
  have h2 := cnt_shift P c
  rw [← h2, ← h1]
  apply cnt_congr; intro k; rw [show -k + c = c - k by ring]

lemma cnt_empty {P : ℤ → Prop} (h : ∀ k, k ∈ {k : ℤ | P k} → False) : {k : ℤ | P k}.ncard = 0 := by
  have hs : {k : ℤ | P k} = (∅ : Set ℤ) := by
    ext k; simp only [Set.mem_empty_iff_false, iff_false]; exact h k
  rw [hs, Set.ncard_empty]

lemma mult_zero {n j : ℤ} (hn : 1 ≤ n) (h1 : -n < j * n) (h2 : j * n < n) : j = 0 := by
  rcases lt_trichotomy j 0 with h | h | h
  · have : j ≤ -1 := by omega
    nlinarith
  · exact h
  · have : 1 ≤ j := by omega
    nlinarith

lemma cnt_single {n : ℤ} (hn : 1 ≤ n) (x y l r : ℤ) {inst : Decidable (r - l = y - x ∧ n ∣ x - l)} :
    (({k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard : ℕ) : ℤ) =
      @ite ℤ (r - l = y - x ∧ n ∣ x - l) inst 1 0 := by
  by_cases h : r - l = y - x ∧ n ∣ x - l
  · rw [if_pos h]
    obtain ⟨hlen, c, hc⟩ := h
    have hs : {k : ℤ | x + k * n = l ∧ y + k * n = r} = {-c} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, _⟩
        have h3 : (k + c) * n = 0 := by linear_combination h1 - hc
        rcases mul_eq_zero.mp h3 with h4 | h4
        · linarith
        · omega
      · rintro rfl
        constructor
        · linear_combination hc
        · linear_combination hc - hlen
    rw [hs, Set.ncard_singleton]; simp
  · rw [if_neg h]
    have : {k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard = 0 := by
      apply cnt_empty
      rintro k ⟨h1, h2⟩
      exact h ⟨by linarith, -k, by linear_combination h1⟩
    rw [this]; simp

/-- `#{k : a < w + k n < a + n} = 0` if `n ∣ w - a`, else `1`. -/
lemma cnt_period {n : ℤ} (hn : 1 ≤ n) (a w : ℤ) {inst : Decidable (n ∣ w - a)} :
    (({k : ℤ | a < w + k * n ∧ w + k * n < a + n}.ncard : ℕ) : ℤ) =
      @ite ℤ (n ∣ w - a) inst 0 1 := by
  have hn0 : n ≠ 0 := by omega
  have h1 := Int.mul_ediv_add_emod (w - a) n
  have h2 := Int.emod_nonneg (w - a) hn0
  have h3 := Int.emod_lt_of_pos (w - a) (by omega : 0 < n)
  generalize (w - a) / n = q at h1
  generalize (w - a) % n = r at h1 h2 h3
  by_cases hr : r = 0
  · have hd : n ∣ w - a := ⟨q, by linarith⟩
    rw [if_pos hd]
    have : {k : ℤ | a < w + k * n ∧ w + k * n < a + n}.ncard = 0 := by
      apply cnt_empty
      rintro k ⟨hk1, hk2⟩
      have e : w + k * n = a + (q + k) * n := by linear_combination -h1 + hr
      have e2 : -n < (q + k) * n ∧ (q + k) * n < n := by constructor <;> linarith
      have := mult_zero hn e2.1 e2.2
      rw [this] at e; linarith
    rw [this]; simp
  · have hd : ¬ n ∣ w - a := by
      rintro ⟨c, hc⟩
      have e : r = (c - q) * n := by linear_combination h1 + hc
      have := mult_zero hn (by linarith) (by linarith : (c - q) * n < n)
      rw [this] at e; apply hr; linarith
    rw [if_neg hd]
    have hs : {k : ℤ | a < w + k * n ∧ w + k * n < a + n} = {-q} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      have e : w + k * n = a + r + (q + k) * n := by linear_combination -h1
      constructor
      · rintro ⟨hk1, hk2⟩
        have := mult_zero hn (by linarith) (by linarith : (q + k) * n < n)
        linarith
      · rintro rfl
        have hr0 : 0 < r := lt_of_le_of_ne h2 (Ne.symm hr)
        rw [e, add_neg_cancel, zero_mul, add_zero]; constructor <;> omega
    rw [hs, Set.ncard_singleton]; simp

lemma cnt_pt {n : ℤ} (hn : 1 ≤ n) (w c : ℤ) {inst : Decidable (n ∣ w - c)} :
    (({k : ℤ | w + k * n = c}.ncard : ℕ) : ℤ) = @ite ℤ (n ∣ w - c) inst 1 0 := by
  by_cases h : n ∣ w - c
  · rw [if_pos h]
    obtain ⟨m, hm⟩ := h
    have hs : {k : ℤ | w + k * n = c} = {-m} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h1
        have h3 : (k + m) * n = 0 := by linear_combination h1 - hm
        rcases mul_eq_zero.mp h3 with h4 | h4
        · linarith
        · omega
      · rintro rfl; linear_combination hm
    rw [hs, Set.ncard_singleton]; simp
  · rw [if_neg h]
    have : {k : ℤ | w + k * n = c}.ncard = 0 := by
      apply cnt_empty
      intro k h1
      simp only [Set.mem_setOf_eq] at h1
      exact h ⟨-k, by linear_combination h1⟩
    rw [this]; simp

end Count

section Objects

/-- the equality indicator of `b` -/
noncomputable def e (n : ℤ) (a g : Obj) : ℤ := if ObjEq n a g then 1 else 0

lemma b_eq (M i : ℤ) (g : Obj) : b M i g = (cr (2 * M) (init M i) g : ℤ) - e (2 * M) (init M i) g := rfl

lemma FF (c : Bool) (a : Obj) : F c (F c a) = a := by
  rcases c with _ | _ <;> rcases a with ⟨x, y⟩ | ⟨v, s⟩ <;> simp [F]

lemma e_congr {n : ℤ} {a g a' g' : Obj} (h : ObjEq n a g ↔ ObjEq n a' g') : e n a g = e n a' g' := by
  unfold e
  by_cases h1 : ObjEq n a' g'
  · rw [if_pos (h.mpr h1), if_pos h1]
  · rw [if_neg (fun h2 => h1 (h.mp h2)), if_neg h1]

lemma objEq_F (n : ℤ) (c : Bool) (a g : Obj) : ObjEq n (F c a) (F c g) ↔ ObjEq n a g := by
  rcases c with _ | _ <;> rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases g with ⟨x, y⟩ | ⟨w, t⟩ <;>
    simp only [F, ObjEq] <;>
    first
    | exact Iff.rfl
    | (constructor <;> rintro ⟨h1, m, hm⟩ <;>
        exact ⟨by first | omega | (subst h1; rfl) | simpa using h1, -m, by linarith⟩)

lemma cr_F (n : ℤ) (c : Bool) (a g : Obj) : cr n (F c a) (F c g) = cr n a g := by
  rcases c with _ | _ <;> rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases g with ⟨x, y⟩ | ⟨w, t⟩ <;>
    simp only [F, cr]
  all_goals first
    | (conv_rhs => rw [← cnt_neg])
      apply cnt_congr; intro k; simp only [Interlace, neg_mul]; generalize k * n = u
      constructor <;> intro h <;> omega
    | (have key1 : n ∣ (1 - w - (1 - v)) ↔ n ∣ (w - v) := by
          rw [show 1 - w - (1 - v) = -(w - v) by ring, dvd_neg]
       have key2 : n ∣ (-w - -v) ↔ n ∣ (w - v) := by
          rw [show -w - -v = -(w - v) by ring, dvd_neg]
       have key3 : n ∣ v - w ↔ n ∣ w - v := dvd_sub_comm
       have key4 : n ∣ -w + v ↔ n ∣ w - v := by
          rw [show -w + v = -(w - v) by ring, dvd_neg]
       by_cases hd : n ∣ w - v <;> cases s <;> cases t <;> simp [hd, key1, key2, key3, key4])

lemma cr_tr {n : ℤ} (l r : ℤ) (g : Obj) : cr n (.iv (l - n) (r - n)) g = cr n (.iv l r) g := by
  cases g with
  | iv x y =>
    simp only [cr]
    conv_rhs => rw [← cnt_shift _ 1]
    apply cnt_congr; intro k; simp only [Interlace, add_mul, one_mul]; generalize k * n = u
    constructor <;> intro h <;> omega
  | rad v s =>
    simp only [cr]
    conv_rhs => rw [← cnt_shift _ 1]
    apply cnt_congr; intro k; simp only [add_mul, one_mul]; generalize k * n = u
    constructor <;> intro h <;> omega

lemma e_tr {n : ℤ} (l r : ℤ) (g : Obj) : e n (.iv (l - n) (r - n)) g = e n (.iv l r) g := by
  apply e_congr
  cases g with
  | rad v s => simp only [ObjEq]
  | iv x y =>
    simp only [ObjEq]
    constructor
    · rintro ⟨h1, m, hm⟩; exact ⟨by omega, m - 1, by linarith⟩
    · rintro ⟨h1, m, hm⟩; exact ⟨by omega, m + 1, by linarith⟩

lemma cr_self_iv {n : ℤ} (hn : 1 ≤ n) {l r : ℤ} (hlr : r - l ≤ n - 1) {g : Obj}
    (h : ObjEq n (.iv l r) g) : cr n (.iv l r) g = 0 := by
  cases g with
  | rad v s => simp only [ObjEq] at h
  | iv x y =>
    obtain ⟨hlen, c, hc⟩ := h
    simp only [cr]
    apply cnt_empty
    intro k hk
    simp only [Set.mem_setOf_eq, Interlace] at hk
    have e1 : x + k * n = l + (c + k) * n := by linear_combination hc
    have e2 : y + k * n = r + (c + k) * n := by linear_combination hc - hlen
    rw [e1, e2] at hk
    have hb : -n < (c + k) * n ∧ (c + k) * n < n ∧ (c + k) * n ≠ 0 := by
      generalize (c + k) * n = d at hk ⊢; omega
    have h0 := mult_zero hn hb.1 hb.2.1
    apply hb.2.2; rw [h0, zero_mul]

lemma cr_self_rad {n v : ℤ} {s : Bool} {g : Obj} (h : ObjEq n (.rad v s) g) : cr n (.rad v s) g = 0 := by
  cases g with
  | iv x y => simp only [ObjEq] at h
  | rad w t =>
    obtain ⟨h1, h2⟩ := h
    simp only [cr]
    rw [if_neg]
    rintro ⟨h3, _⟩; exact h3 h2

lemma bpos (M j : ℤ) (g : Obj) (hz : ObjEq (2 * M) (init M j) g → cr (2 * M) (init M j) g = 0) :
    max (b M j g) 0 = cr (2 * M) (init M j) g := by
  rw [b_eq]; unfold e
  by_cases h : ObjEq (2 * M) (init M j) g
  · rw [if_pos h, hz h]; norm_num
  · rw [if_neg h]; simp

lemma cr_edge {n : ℤ} (u v : ℤ) (huv : v = u + 1) (g : Obj) : cr n (.iv u v) g = 0 := by
  subst huv
  cases g with
  | iv x y =>
    simp only [cr]; apply cnt_empty; intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk
    generalize k * n = t at hk; omega
  | rad w t =>
    simp only [cr]; apply cnt_empty; intro k hk; simp only [Set.mem_setOf_eq] at hk
    generalize k * n = t at hk; omega

lemma four_iv {n l r x y : ℤ} (hn : 1 ≤ n) (hlr : 2 ≤ r - l) (hxy : 2 ≤ y - x) :
    {k : ℤ | Interlace l r (x + k * n) (y + k * n)}.ncard
      + {k : ℤ | Interlace (l + 1) (r + 1) (x + k * n) (y + k * n)}.ncard
    = {k : ℤ | Interlace (l + 1) r (x + k * n) (y + k * n)}.ncard
      + {k : ℤ | Interlace l (r + 1) (x + k * n) (y + k * n)}.ncard
      + {k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard
      + {k : ℤ | x + k * n = l + 1 ∧ y + k * n = r + 1}.ncard := by
  rw [cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn (fun k => Interlace l r (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => Interlace (l + 1) (r + 1) (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => Interlace (l + 1) r (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => Interlace l (r + 1) (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => x + k * n = l ∧ y + k * n = r) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - y - 1) (b := r - x + 2) hn
      (fun k => x + k * n = l + 1 ∧ y + k * n = r + 1) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  beta_reduce
  generalize k * n = t
  split_ifs <;> (try simp only [Interlace, not_and_or, not_lt, not_or] at *) <;> omega

lemma four_rad {n l r v : ℤ} (hn : 1 ≤ n) (hlr : 2 ≤ r - l) :
    {k : ℤ | l < v + k * n ∧ v + k * n < r}.ncard + {k : ℤ | l + 1 < v + k * n ∧ v + k * n < r + 1}.ncard
    = {k : ℤ | l + 1 < v + k * n ∧ v + k * n < r}.ncard
      + {k : ℤ | l < v + k * n ∧ v + k * n < r + 1}.ncard := by
  rw [cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn (fun k => l < v + k * n ∧ v + k * n < r) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn
      (fun k => l + 1 < v + k * n ∧ v + k * n < r + 1) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn (fun k => l + 1 < v + k * n ∧ v + k * n < r) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
    cnt_win (n := n) (a := l - v - 1) (b := r - v + 2) hn (fun k => l < v + k * n ∧ v + k * n < r + 1) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  beta_reduce
  generalize k * n = t
  split_ifs <;> (try simp only [not_and_or, not_lt, not_or] at *) <;> omega

lemma e_iv {n : ℤ} (hn : 1 ≤ n) (l r x y : ℤ) :
    e n (.iv l r) (.iv x y) = (({k : ℤ | x + k * n = l ∧ y + k * n = r}.ncard : ℕ) : ℤ) :=
  (cnt_single hn x y l r).symm

lemma e_mix1 (n l r v : ℤ) (s : Bool) : e n (.iv l r) (.rad v s) = 0 := if_neg id
lemma e_mix2 (n l r v : ℤ) (s : Bool) : e n (.rad v s) (.iv l r) = 0 := if_neg id

lemma e_rad (n v w : ℤ) (s t : Bool) : e n (.rad v s) (.rad w t) = if s = t ∧ n ∣ w - v then 1 else 0 := by
  unfold e
  by_cases h : s = t ∧ n ∣ w - v
  · rw [if_pos (show ObjEq n (.rad v s) (.rad w t) from h), if_pos h]
  · rw [if_neg (show ¬ ObjEq n (.rad v s) (.rad w t) from h), if_neg h]

lemma four {n l r : ℤ} (hn : 1 ≤ n) (hlr : 2 ≤ r - l) (g : Obj) (hg : Valid n g) :
    ((cr n (.iv l r) g : ℤ) - e n (.iv l r) g)
      + ((cr n (.iv (l + 1) (r + 1)) g : ℤ) - e n (.iv (l + 1) (r + 1)) g)
    = (cr n (.iv (l + 1) r) g : ℤ) + cr n (.iv l (r + 1)) g := by
  cases g with
  | iv x y =>
    have h := four_iv (n := n) hn hlr hg.1
    rw [e_iv hn, e_iv hn]
    simp only [cr]
    omega
  | rad v s =>
    have h := four_rad (n := n) (v := v) hn hlr
    rw [e_mix1, e_mix1]
    simp only [cr]
    omega

lemma fork {n : ℤ} (hn : 2 ≤ n) (g : Obj) (hg : Valid n g) :
    cr n (.iv 0 n) g = cr n (.rad 0 true) g + cr n (.rad 0 false) g := by
  cases g with
  | iv x y =>
    obtain ⟨hxy1, hxy2⟩ := hg
    simp only [cr]
    have h1 : {k : ℤ | Interlace 0 n (x + k * n) (y + k * n)}.ncard
        = {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard + {k : ℤ | x < -(k * n) ∧ -(k * n) < y}.ncard := by
      rw [cnt_win (n := n) (a := -y - n - 1) (b := n - x + 1) (by omega)
          (fun k => Interlace 0 n (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 1) (by omega)
          (fun k => x < n - k * n ∧ n - k * n < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 1) (by omega)
          (fun k => x < -(k * n) ∧ -(k * n) < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      beta_reduce
      generalize k * n = t
      split_ifs <;> (try simp only [Interlace, not_and_or, not_lt, not_or] at *) <;> omega
    have h2 : {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard
        = {k : ℤ | x < 0 + k * n ∧ 0 + k * n < y}.ncard := by
      rw [← cnt_refl (fun k => x < 0 + k * n ∧ 0 + k * n < y) 1]
      apply cnt_congr; intro k; simp only [sub_mul, one_mul, zero_add]
    have h3 : {k : ℤ | x < -(k * n) ∧ -(k * n) < y}.ncard
        = {k : ℤ | x < 0 + k * n ∧ 0 + k * n < y}.ncard := by
      rw [← cnt_neg (fun k => x < 0 + k * n ∧ 0 + k * n < y)]
      apply cnt_congr; intro k; simp only [neg_mul, zero_add]
    rw [h1, h2, h3]
  | rad w t =>
    simp only [cr]
    have hc := cnt_period (n := n) (by omega) 0 w (inst := Classical.dec _)
    simp only [zero_add, sub_zero] at hc
    by_cases hd : n ∣ w <;> cases t <;> simp [hd] at hc ⊢ <;> omega

lemma spin {n : ℤ} (hn : 2 ≤ n) (s : Bool) (g : Obj) (hg : Valid n g) :
    ((cr n (.rad 0 s) g : ℤ) - e n (.rad 0 s) g) + ((cr n (.rad 1 (!s)) g : ℤ) - e n (.rad 1 (!s)) g)
      = cr n (.iv 1 n) g := by
  cases g with
  | iv x y =>
    obtain ⟨hxy1, hxy2⟩ := hg
    rw [e_mix2, e_mix2]
    simp only [cr]
    have h1 : {k : ℤ | Interlace 1 n (x + k * n) (y + k * n)}.ncard
        = {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard + {k : ℤ | x < 1 - k * n ∧ 1 - k * n < y}.ncard := by
      rw [cnt_win (n := n) (a := -y - n - 1) (b := n - x + 2) (by omega)
          (fun k => Interlace 1 n (x + k * n) (y + k * n)) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 2) (by omega)
          (fun k => x < n - k * n ∧ n - k * n < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -y - n - 1) (b := n - x + 2) (by omega)
          (fun k => x < 1 - k * n ∧ 1 - k * n < y) (by intro k hk; simp only [Set.mem_setOf_eq, Interlace] at hk; generalize k * n = t at hk ⊢; omega)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      beta_reduce
      generalize k * n = t
      split_ifs <;> (try simp only [Interlace, not_and_or, not_lt, not_or] at *) <;> omega
    have h2 : {k : ℤ | x < n - k * n ∧ n - k * n < y}.ncard
        = {k : ℤ | x < 0 + k * n ∧ 0 + k * n < y}.ncard := by
      rw [← cnt_refl (fun k => x < 0 + k * n ∧ 0 + k * n < y) 1]
      apply cnt_congr; intro k; simp only [sub_mul, one_mul, zero_add]
    have h3 : {k : ℤ | x < 1 - k * n ∧ 1 - k * n < y}.ncard
        = {k : ℤ | x < 1 + k * n ∧ 1 + k * n < y}.ncard := by
      rw [← cnt_neg (fun k => x < 1 + k * n ∧ 1 + k * n < y)]
      apply cnt_congr; intro k; simp only [neg_mul, ← sub_eq_add_neg]
    rw [h1, h2, h3]; push_cast; ring
  | rad w t =>
    rw [e_rad, e_rad]
    simp only [cr]
    have hA := cnt_period (n := n) (by omega) 0 w (inst := Classical.dec _)
    have hB := cnt_pt (n := n) (by omega) w 1 (inst := Classical.dec _)
    have hsplit : {k : ℤ | 0 < w + k * n ∧ w + k * n < 0 + n}.ncard
        = {k : ℤ | 1 < w + k * n ∧ w + k * n < n}.ncard + {k : ℤ | w + k * n = 1}.ncard := by
      rw [cnt_win (n := n) (a := -w - 1) (b := n - w + 1) (by omega) (fun k => 0 < w + k * n ∧ w + k * n < 0 + n) (by intro k hk; simp only [Set.mem_setOf_eq] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -w - 1) (b := n - w + 1) (by omega) (fun k => 1 < w + k * n ∧ w + k * n < n) (by intro k hk; simp only [Set.mem_setOf_eq] at hk; generalize k * n = t at hk ⊢; omega),
        cnt_win (n := n) (a := -w - 1) (b := n - w + 1) (by omega) (fun k => w + k * n = 1) (by intro k hk; simp only [Set.mem_setOf_eq] at hk; generalize k * n = t at hk ⊢; omega)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      beta_reduce
      generalize k * n = t
      split_ifs <;> (try simp only [not_and_or, not_lt, not_or] at *) <;> omega
    have hnot : ¬ (n ∣ w ∧ n ∣ w - 1) := by
      rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
      have h5 : (a - c) * n = 1 := by linear_combination hc - ha
      have := mult_zero (n := n) (by omega) (by linarith) (by linarith : (a - c) * n < n)
      rw [this] at h5; linarith
    by_cases h0 : n ∣ w <;> by_cases h1 : n ∣ w - 1
    · exact absurd ⟨h0, h1⟩ hnot
    · rw [if_pos (by simpa using h0)] at hA; rw [if_neg h1] at hB
      cases s <;> cases t <;> simp [h0, h1] <;> omega
    · rw [if_neg (by simpa using h0)] at hA; rw [if_pos h1] at hB
      cases s <;> cases t <;> simp [h0, h1] <;> omega
    · rw [if_neg (by simpa using h0)] at hA; rw [if_neg h1] at hB
      cases s <;> cases t <;> simp [h0, h1] <;> omega

end Objects

section Main

lemma b_F (M i : ℤ) (c : Bool) (g : Obj) :
    b M i (F c g) = (cr (2 * M) (F c (init M i)) g : ℤ) - e (2 * M) (F c (init M i)) g := by
  rw [b_eq]
  have h1 := cr_F (2 * M) c (F c (init M i)) g
  rw [FF] at h1
  rw [h1]
  congr 1
  apply e_congr
  have h2 := objEq_F (2 * M) c (F c (init M i)) g
  rw [FF] at h2
  exact h2

lemma init_odd {M i k : ℤ} (hi : i = 2 * k - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ M - 1) :
    init M i = .iv (M - k) (M + k) := by
  unfold init
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1 <;> omega

lemma init_even {M i k : ℤ} (hi : i = 2 * k) (hk1 : 1 ≤ k) (hk2 : k ≤ M - 1) :
    init M i = .iv (M - k) (M + k + 1) := by
  unfold init
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1 <;> omega

lemma init_s1 {M i : ℤ} (hi : i = 2 * M - 1) : init M i = .rad 0 true := by
  unfold init; rw [if_pos hi]

lemma init_s2 {M i : ℤ} (hM : 1 ≤ M) (hi : i = 2 * M) : init M i = .rad 0 false := by
  unfold init; rw [if_neg (by omega), if_pos hi]

lemma pos_iv {M j l r l' r' : ℤ} (hM : 2 ≤ M) (g : Obj) (hj : init M j = .iv l r) (hl : l = l') (hr : r = r')
    (hlr : r - l ≤ 2 * M - 1) : max (b M j g) 0 = cr (2 * M) (.iv l' r') g := by
  subst hl hr
  rw [bpos M j g (fun h => by rw [hj] at h ⊢; exact cr_self_iv (by omega) hlr h), hj]

lemma pos_rad {M j : ℤ} {s : Bool} (g : Obj) (hj : init M j = .rad 0 s) :
    max (b M j g) 0 = cr (2 * M) (.rad 0 s) g := by
  rw [bpos M j g (fun h => by rw [hj] at h ⊢; exact cr_self_rad h), hj]

lemma nb_eq {M i : ℤ} (s : Finset ℤ) (hs : ∀ j, ((1 ≤ j ∧ j ≤ 2 * M) ∧ Adj M i j ↔ j ∈ s)) (f : ℤ → ℤ) :
    ∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => Adj M i j), f j = ∑ j ∈ s, f j := by
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; exact hs j

theorem c3 : C3Statement := by
  intro M hM g hg c i hi1 hi2
  have hn : (1 : ℤ) ≤ 2 * M := by omega
  have inB : InU M false i ↔ (1 ≤ i ∧ i ≤ 2 * M ∧ ¬ White M i) := Iff.rfl
  have inW : InU M true i ↔ White M i := Iff.rfl
  have wh : White M i ↔ (i % 2 = 0 ∧ 2 ≤ i ∧ i ≤ 2 * M - 2) := Iff.rfl
  rcases (by omega : i = 2 * M - 1 ∨ i = 2 * M ∨ (i ≤ 2 * M - 2 ∧ i % 2 = 1) ∨ (i ≤ 2 * M - 2 ∧ i % 2 = 0))
    with h | h | ⟨h, hp⟩ | ⟨h, hp⟩
  · -- spin node n - 1
    have hI := init_s1 (M := M) h
    have hfork := init_even (M := M) (i := 2 * M - 2) (k := M - 1) (by ring) (by omega) le_rfl
    cases c
    · refine ⟨fun hn' => absurd (inB.mpr ⟨hi1, hi2, by rw [wh]; omega⟩) hn', fun _ => ?_⟩
      rw [b_F, b_eq, hI,
        nb_eq {2 * M - 2} (by intro j; simp only [Adj, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
        Finset.sum_singleton,
        pos_iv hM g hfork (l' := 1) (r' := 2 * M) (by ring) (by ring) (by omega)]
      have hs := spin (n := 2 * M) (by omega) true g hg
      simp only [F, sub_zero, Bool.not_true] at hs ⊢
      linarith
    · refine ⟨fun _ => ?_, fun hw => absurd (inW.mp hw) (by rw [wh]; omega)⟩
      rw [b_F, b_eq, hI]
      simp only [F, neg_zero]
  · -- spin node n
    have hI := init_s2 (M := M) (by omega) h
    have hfork := init_even (M := M) (i := 2 * M - 2) (k := M - 1) (by ring) (by omega) le_rfl
    cases c
    · refine ⟨fun hn' => absurd (inB.mpr ⟨hi1, hi2, by rw [wh]; omega⟩) hn', fun _ => ?_⟩
      rw [b_F, b_eq, hI,
        nb_eq {2 * M - 2} (by intro j; simp only [Adj, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
        Finset.sum_singleton,
        pos_iv hM g hfork (l' := 1) (r' := 2 * M) (by ring) (by ring) (by omega)]
      have hs := spin (n := 2 * M) (by omega) false g hg
      simp only [F, sub_zero, Bool.not_false] at hs ⊢
      linarith
    · refine ⟨fun _ => ?_, fun hw => absurd (inW.mp hw) (by rw [wh]; omega)⟩
      rw [b_F, b_eq, hI]
      simp only [F, neg_zero]
  · -- odd ordinary node i = 2k - 1 (black)
    obtain ⟨k, hk⟩ : ∃ k, i = 2 * k - 1 := ⟨(i + 1) / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ M - 1 := by omega
    have hI := init_odd (M := M) hk hk1 hk2
    cases c
    · refine ⟨fun hn' => absurd (inB.mpr ⟨hi1, hi2, by rw [wh]; omega⟩) hn', fun _ => ?_⟩
      have h4 := four (n := 2 * M) (l := M - k) (r := M + k) hn (by omega) g hg
      rw [b_F, b_eq, hI,
        show F false (.iv (M - k) (M + k)) = .iv ((M - k + 1) - 2 * M) ((M + k + 1) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
      rcases (by omega : k = 1 ∨ 2 ≤ k) with hk' | hk'
      · rw [nb_eq {2} (by intro j; simp only [Adj, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_singleton,
          pos_iv hM g (init_even (M := M) (i := 2) (k := k) (by omega) hk1 (by omega)) rfl rfl (by omega)]
        have hz := cr_edge (n := 2 * M) (M - k + 1) (M + k) (by omega) g
        rw [hz] at h4
        push_cast at h4
        linarith
      · rw [nb_eq {i - 1, i + 1}
            (by intro j; simp only [Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_pair (by omega),
          pos_iv hM g (init_even (M := M) (i := i - 1) (k := k - 1) (by omega) (by omega) (by omega))
            (l' := M - k + 1) (r' := M + k) (by ring) (by ring) (by omega),
          pos_iv hM g (init_even (M := M) (i := i + 1) (k := k) (by omega) hk1 hk2) rfl rfl (by omega)]
        linarith
    · refine ⟨fun _ => ?_, fun hw => absurd (inW.mp hw) (by rw [wh]; omega)⟩
      rw [b_F, b_eq, hI,
        show F true (.iv (M - k) (M + k)) = .iv ((M - k) - 2 * M) ((M + k) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
  · -- even ordinary node i = 2k (white)
    obtain ⟨k, hk⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ M - 1 := by omega
    have hI := init_even (M := M) hk hk1 hk2
    cases c
    · refine ⟨fun _ => ?_, fun hb' => absurd (show White M i by rw [wh]; omega) (inB.mp hb').2.2⟩
      rw [b_F, b_eq, hI,
        show F false (.iv (M - k) (M + k + 1)) = .iv ((M - k) - 2 * M) ((M + k + 1) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
    · refine ⟨fun hn' => absurd (inW.mpr (by rw [wh]; omega)) hn', fun _ => ?_⟩
      have h4 := four (n := 2 * M) (l := M - k - 1) (r := M + k) hn (by omega) g hg
      rw [show M - k - 1 + 1 = M - k by ring] at h4
      rw [b_F, b_eq, hI,
        show F true (.iv (M - k) (M + k + 1)) = .iv ((M - k - 1) - 2 * M) ((M + k) - 2 * M) by
          simp only [F]; congr 1 <;> ring,
        cr_tr, e_tr]
      rcases (by omega : k ≤ M - 2 ∨ k = M - 1) with hk' | hk'
      · rw [nb_eq {i - 1, i + 1}
            (by intro j; simp only [Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_pair (by omega),
          pos_iv hM g (init_odd (M := M) (i := i - 1) (k := k) (by omega) hk1 hk2) rfl rfl (by omega),
          pos_iv hM g (init_odd (M := M) (i := i + 1) (k := k + 1) (by omega) (by omega) (by omega))
            (l' := M - k - 1) (r' := M + k + 1) (by ring) (by ring) (by omega)]
        linarith
      · rw [nb_eq {i - 1, i + 1, i + 2}
            (by intro j; simp only [Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro h' <;> omega),
          Finset.sum_insert
            (by intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega),
          Finset.sum_pair (by omega),
          pos_iv hM g (init_odd (M := M) (i := i - 1) (k := k) (by omega) hk1 hk2) rfl rfl (by omega),
          pos_rad g (init_s1 (M := M) (i := i + 1) (by omega)),
          pos_rad g (init_s2 (M := M) (i := i + 2) (by omega) (by omega))]
        have hf := fork (n := 2 * M) (by omega) g hg
        have hz : Obj.iv (M - k - 1) (M + k + 1) = Obj.iv 0 (2 * M) := by congr 1 <;> omega
        rw [hz] at h4
        have hf' : (cr (2 * M) (.iv 0 (2 * M)) g : ℤ)
            = cr (2 * M) (.rad 0 true) g + cr (2 * M) (.rad 0 false) g := by exact_mod_cast hf
        linarith

end Main

theorem unitProof_C3 : C3Statement := c3

end L57C3

open Classical

noncomputable section

namespace Model

open _root_.L57C1

open Finset

/-- The vector with simple-root coefficients `c` (only `c 1, ..., c n` are used). -/
def lin (M : ℤ) (c : ℤ → ℤ) : Vec := ∑ j ∈ Icc 1 (2 * M), c j • asimp M j

lemma e_apply (x t : ℤ) : e x t = if t = x then 1 else 0 := rfl

lemma asimp_apply (M k t : ℤ) : asimp M k t =
    if k < 2 * M then ((if t = k then 1 else 0) - (if t = k + 1 then 1 else 0))
    else ((if t = 2 * M - 1 then 1 else 0) + (if t = 2 * M then 1 else 0)) := by
  unfold asimp
  by_cases h : k < 2 * M <;> simp [h, e]

lemma sum_ite_and (s : Finset ℤ) (f : ℤ → ℤ) (p : ℤ → Prop) [DecidablePred p] (t : ℤ) :
    ∑ j ∈ s, (if p j ∧ t = j then f j else 0) = if t ∈ s ∧ p t then f t else 0 := by
  have : ∀ j, (if p j ∧ t = j then f j else 0) = if t = j then (if p j then f j else 0) else 0 := by
    intro j; by_cases h1 : t = j <;> by_cases h2 : p j <;> simp [h1, h2]
  simp only [this, Finset.sum_ite_eq]
  by_cases h1 : t ∈ s <;> by_cases h2 : p t <;> simp [h1, h2]

/-- The coordinates of `lin M c`. -/
lemma lin_apply (M : ℤ) (c : ℤ → ℤ) (t : ℤ) : lin M c t =
    (if 1 ≤ t ∧ t ≤ 2 * M - 1 then c t else 0) - (if 2 ≤ t ∧ t ≤ 2 * M then c (t - 1) else 0)
    + (if 1 ≤ M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c (2 * M) else 0) := by
  unfold lin
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, asimp_apply]
  have h1 : ∀ j ∈ Icc 1 (2 * M), c j * (if j < 2 * M then ((if t = j then (1:ℤ) else 0) - (if t = j + 1 then 1 else 0))
      else ((if t = 2 * M - 1 then 1 else 0) + (if t = 2 * M then 1 else 0))) =
      (if j < 2 * M ∧ t = j then c j else 0) - (if j < 2 * M ∧ t - 1 = j then c j else 0)
      + (if j = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hj2 : j < 2 * M
    · have : ¬ j = 2 * M := by omega
      by_cases ht1 : t = j
      · have : ¬ t = j + 1 := by omega
        have : ¬ t - 1 = j := by omega
        simp [hj2, ht1, *]
      · by_cases ht2 : t = j + 1
        · have : t - 1 = j := by omega
          simp [hj2, ht1, ht2, *]
        · have : ¬ t - 1 = j := by omega
          simp [hj2, ht1, ht2, *]
    · have hj3 : j = 2 * M := by omega
      rw [hj3]
      have n0 : ¬ (2 * M < 2 * M) := lt_irrefl _
      have n1 : ¬ (2 * M < 2 * M ∧ t = 2 * M) := fun h => n0 h.1
      have n2 : ¬ (2 * M < 2 * M ∧ t - 1 = 2 * M) := fun h => n0 h.1
      rw [if_neg n0, if_neg n1, if_neg n2]
      by_cases ha : t = 2 * M - 1
      · have hb : ¬ t = 2 * M := by omega
        have hc : 2 * M = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) := ⟨rfl, Or.inl ha⟩
        rw [if_pos ha, if_neg hb, if_pos hc]; ring
      · by_cases hb : t = 2 * M
        · have hc : 2 * M = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) := ⟨rfl, Or.inr hb⟩
          rw [if_neg ha, if_pos hb, if_pos hc]; ring
        · have hc : ¬ (2 * M = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M)) := by omega
          rw [if_neg ha, if_neg hb, if_neg hc]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_and _ _ (fun x => x < 2 * M), sum_ite_and _ _ (fun x => x < 2 * M)]
  have h2 : ∑ j ∈ Icc 1 (2 * M), (if j = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) =
      if 1 ≤ M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c (2 * M) else 0 := by
    have : ∀ j, (if j = 2 * M ∧ (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) =
        if 2 * M = j then (if (t = 2 * M - 1 ∨ t = 2 * M) then c j else 0) else 0 := by
      intro j; by_cases h1 : 2 * M = j <;> by_cases h2 : (t = 2 * M - 1 ∨ t = 2 * M) <;> simp [h1, h2] <;> omega
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite_eq]
    by_cases hM : 1 ≤ M
    · have : 2 * M ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; omega
      simp [this, hM]
    · have : 2 * M ∉ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; omega
      simp [this, hM]
  rw [h2]
  simp only [Finset.mem_Icc]
  have e1 : (1 ≤ t ∧ t ≤ 2 * M) ∧ t < 2 * M ↔ 1 ≤ t ∧ t ≤ 2 * M - 1 := by omega
  have e2 : (1 ≤ t - 1 ∧ t - 1 ≤ 2 * M) ∧ t - 1 < 2 * M ↔ 2 ≤ t ∧ t ≤ 2 * M := by omega
  simp only [e1, e2]

/-- Coefficients are unique: `lin M c = lin M c'` forces `c k = c' k` for `1 ≤ k ≤ n`. -/
lemma lin_inj {M : ℤ} (hM : 2 ≤ M) {c c' : ℤ → ℤ} (h : lin M c = lin M c') :
    ∀ k, 1 ≤ k → k ≤ 2 * M → c k = c' k := by
  have ht : ∀ t, lin M c t = lin M c' t := fun t => congrFun h t
  have hlowN : ∀ m : ℕ, (1 + (m : ℤ)) ≤ 2 * M - 2 → c (1 + (m : ℤ)) = c' (1 + (m : ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have := ht 1
      rw [lin_apply, lin_apply] at this
      have a1 : (1:ℤ) ≤ 1 ∧ (1:ℤ) ≤ 2 * M - 1 := by omega
      have a2 : ¬ ((2:ℤ) ≤ 1 ∧ (1:ℤ) ≤ 2 * M) := by omega
      have a3 : ¬ (1 ≤ M ∧ ((1:ℤ) = 2 * M - 1 ∨ (1:ℤ) = 2 * M)) := by omega
      rw [if_pos a1, if_pos a1, if_neg a2, if_neg a2, if_neg a3, if_neg a3] at this
      simp only [Nat.cast_zero, add_zero]
      linarith
    | succ m ih =>
      intro hm2
      push_cast at hm2 ⊢
      rw [← add_assoc]
      have := ht (1 + (m : ℤ) + 1)
      rw [lin_apply, lin_apply] at this
      have a1 : 1 ≤ 1 + (m : ℤ) + 1 ∧ 1 + (m : ℤ) + 1 ≤ 2 * M - 1 := by omega
      have a2 : 2 ≤ 1 + (m : ℤ) + 1 ∧ 1 + (m : ℤ) + 1 ≤ 2 * M := by omega
      have a3 : ¬ (1 ≤ M ∧ (1 + (m : ℤ) + 1 = 2 * M - 1 ∨ 1 + (m : ℤ) + 1 = 2 * M)) := by omega
      rw [if_pos a1, if_pos a1, if_pos a2, if_pos a2, if_neg a3, if_neg a3, add_sub_cancel_right] at this
      have := ih (by omega)
      linarith
  have hlow : ∀ k, 1 ≤ k → k ≤ 2 * M - 2 → c k = c' k := by
    intro k hk1 hk2
    have := hlowN (k - 1).toNat (by omega)
    have e : 1 + ((k - 1).toNat : ℤ) = k := by omega
    rw [e] at this; exact this
  have hA := ht (2 * M - 1)
  have hB := ht (2 * M)
  rw [lin_apply, lin_apply] at hA hB
  have a1 : 1 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M - 1 := by omega
  have a2 : 2 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M := by omega
  have a3 : 1 ≤ M ∧ (2 * M - 1 = 2 * M - 1 ∨ 2 * M - 1 = 2 * M) := by omega
  have b1 : ¬ (1 ≤ 2 * M ∧ 2 * M ≤ 2 * M - 1) := by omega
  have b2 : 2 ≤ 2 * M ∧ 2 * M ≤ 2 * M := by omega
  have b3 : 1 ≤ M ∧ (2 * M = 2 * M - 1 ∨ 2 * M = 2 * M) := by omega
  rw [if_pos a1, if_pos a1, if_pos a2, if_pos a2, if_pos a3, if_pos a3] at hA
  rw [if_neg b1, if_neg b1, if_pos b2, if_pos b2, if_pos b3, if_pos b3] at hB
  have h22 : c (2 * M - 1 - 1) = c' (2 * M - 1 - 1) := hlow _ (by omega) (by omega)
  have hn : c (2 * M) = c' (2 * M) := by linarith
  have hn1 : c (2 * M - 1) = c' (2 * M - 1) := by linarith
  intro k hk1 hk2
  by_cases hk : k ≤ 2 * M - 2
  · exact hlow k hk1 hk
  · by_cases hk' : k = 2 * M
    · rw [hk']; exact hn
    · have : k = 2 * M - 1 := by omega
      rw [this]; exact hn1

/-- `lin` depends only on the coefficients `1..n`. -/
lemma lin_congr {M : ℤ} {c c' : ℤ → ℤ} (h : ∀ k, 1 ≤ k → k ≤ 2 * M → c k = c' k) : lin M c = lin M c' := by
  unfold lin
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [h j hj.1 hj.2]

/-- Adding a multiple of one simple root. -/
lemma lin_upd (M i D : ℤ) (c : ℤ → ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    lin M (fun j => c j + if j = i then D else 0) = lin M c + D • asimp M i := by
  unfold lin
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  congr 1
  rw [Finset.sum_ite_eq']
  have : i ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; exact ⟨hi1, hi2⟩
  simp [this]

lemma dot_apply_e (M : ℤ) (v : Vec) (x : ℤ) :
    dot M v (e x) = if 1 ≤ x ∧ x ≤ 2 * M then v x else 0 := by
  unfold dot e
  have : ∀ t, v t * (if t = x then (1:ℤ) else 0) = if x = t then v t else 0 := by
    intro t; by_cases h : t = x
    · subst h; simp
    · have : ¬ x = t := fun h' => h h'.symm
      simp [h, this]
  simp only [this, Finset.sum_ite_eq, Finset.mem_Icc]

lemma dot_sub (M : ℤ) (v w w' : Vec) : dot M v (w - w') = dot M v w - dot M v w' := by
  unfold dot; simp [mul_sub, Finset.sum_sub_distrib]

lemma dot_add (M : ℤ) (v w w' : Vec) : dot M v (w + w') = dot M v w + dot M v w' := by
  unfold dot; simp [mul_add, Finset.sum_add_distrib]

lemma dot_asimp (M : ℤ) (v : Vec) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    dot M v (asimp M i) = if i < 2 * M then v i - v (i + 1) else v (2 * M - 1) + v (2 * M) := by
  unfold asimp
  by_cases h : i < 2 * M
  · simp only [h, if_true, dot_sub, dot_apply_e]
    have a : 1 ≤ i ∧ i ≤ 2 * M := ⟨hi1, hi2⟩
    have b : 1 ≤ i + 1 ∧ i + 1 ≤ 2 * M := by omega
    simp [a, b]
  · simp only [h, if_false, dot_add, dot_apply_e]
    have a : 1 ≤ 2 * M - 1 ∧ 2 * M - 1 ≤ 2 * M := by omega
    have b : 1 ≤ 2 * M ∧ 2 * M ≤ 2 * M := by omega
    simp [a, b]

/-- The sum over the neighbours of node `i` in the `D_n` diagram, written out. -/
def nb (M i : ℤ) (c : ℤ → ℤ) : ℤ :=
  (if 2 ≤ i ∧ i ≤ 2 * M - 1 then c (i - 1) else 0) + (if 1 ≤ i ∧ i ≤ 2 * M - 2 then c (i + 1) else 0)
  + (if i = 2 * M - 2 then c (2 * M) else 0) + (if i = 2 * M then c (2 * M - 2) else 0)

lemma dot_lin (M : ℤ) (hM : 2 ≤ M) (c : ℤ → ℤ) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    dot M (lin M c) (asimp M i) = 2 * c i - nb M i c := by
  rw [dot_asimp M _ i hi1 hi2]
  unfold nb
  rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ 2 * M - 3) ∨ i = 2 * M - 2 ∨ i = 2 * M - 1 ∨ i = 2 * M by omega)
    with h | h | h | h | h
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf
  · subst h
    simp (disch := omega) only [lin_apply, if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true]
    ring_nf

/-- Neighbours of a node of colour `U` are not of colour `U`. -/
lemma nb_congr_U {M : ℤ} (hM : 2 ≤ M) {U : Bool} {i : ℤ} (hi : InU M U i) {f g : ℤ → ℤ}
    (h : ∀ l, 1 ≤ l → l ≤ 2 * M → ¬ InU M U l → f l = g l) : nb M i f = nb M i g := by
  have hU : ∀ l, 1 ≤ l → l ≤ 2 * M → ((2 ≤ i ∧ i ≤ 2 * M - 1 ∧ l = i - 1) ∨ (1 ≤ i ∧ i ≤ 2 * M - 2 ∧ l = i + 1) ∨
      (i = 2 * M - 2 ∧ l = 2 * M) ∨ (i = 2 * M ∧ l = 2 * M - 2))
      → ¬ InU M U l := by
    intro l hl1 hl2 hl
    cases U <;> simp only [InU, White] at hi ⊢ <;> omega
  unfold nb
  have k1 : (if 2 ≤ i ∧ i ≤ 2 * M - 1 then f (i - 1) else 0) = (if 2 ≤ i ∧ i ≤ 2 * M - 1 then g (i - 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  have k2 : (if 1 ≤ i ∧ i ≤ 2 * M - 2 then f (i + 1) else 0) = (if 1 ≤ i ∧ i ≤ 2 * M - 2 then g (i + 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  have k3 : (if i = 2 * M - 2 then f (2 * M) else 0) = (if i = 2 * M - 2 then g (2 * M) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  have k4 : (if i = 2 * M then f (2 * M - 2) else 0) = (if i = 2 * M then g (2 * M - 2) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega) (hU _ (by omega) (by omega) (by omega))
    · rfl
  rw [k1, k2, k3, k4]

/-- `nb` reads only the coefficients `1..n`. -/
lemma nb_congr {M : ℤ} (hM : 2 ≤ M) {i : ℤ} {f g : ℤ → ℤ}
    (h : ∀ l, 1 ≤ l → l ≤ 2 * M → f l = g l) : nb M i f = nb M i g := by
  unfold nb
  have k1 : (if 2 ≤ i ∧ i ≤ 2 * M - 1 then f (i - 1) else 0) = (if 2 ≤ i ∧ i ≤ 2 * M - 1 then g (i - 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  have k2 : (if 1 ≤ i ∧ i ≤ 2 * M - 2 then f (i + 1) else 0) = (if 1 ≤ i ∧ i ≤ 2 * M - 2 then g (i + 1) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  have k3 : (if i = 2 * M - 2 then f (2 * M) else 0) = (if i = 2 * M - 2 then g (2 * M) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  have k4 : (if i = 2 * M then f (2 * M - 2) else 0) = (if i = 2 * M then g (2 * M - 2) else 0) := by
    split_ifs with hh
    · exact h _ (by omega) (by omega)
    · rfl
  rw [k1, k2, k3, k4]

lemma sref_lin (M : ℤ) (hM : 2 ≤ M) (c : ℤ → ℤ) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    sref M i (lin M c) = lin M (fun j => c j + if j = i then (-2 * c i + nb M i c) else 0) := by
  unfold sref
  rw [dot_lin M hM c i hi1 hi2, lin_upd M i _ c hi1 hi2, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- The coefficients after the reflections of the nodes `≤ m` of colour `U`. -/
def upd (M : ℤ) (U : Bool) (m : ℤ) (c : ℤ → ℤ) : ℤ → ℤ :=
  fun j => if 1 ≤ j ∧ j ≤ m ∧ InU M U j then -c j + nb M j c else c j

lemma prodRefAux_lin (M : ℤ) (hM : 2 ≤ M) (U : Bool) (c : ℤ → ℤ) :
    ∀ m : ℕ, (m : ℤ) ≤ 2 * M → prodRefAux M U m (lin M c) = lin M (upd M U m c) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [prodRefAux]
    apply lin_congr
    intro k hk1 _
    simp only [upd]
    rw [if_neg (by push_cast; omega)]
  | succ m ih =>
    intro hm
    push_cast at hm
    have ih' := ih (by omega)
    simp only [prodRefAux]
    by_cases hU : InU M U ((m : ℤ) + 1)
    · rw [if_pos hU, ih', sref_lin M hM _ _ (by omega) hm]
      apply lin_congr
      intro k hk1 hk2
      have hnb : nb M ((m : ℤ) + 1) (upd M U m c) = nb M ((m : ℤ) + 1) c := by
        apply nb_congr_U hM hU
        intro l _ _ hl
        simp only [upd]
        rw [if_neg (by tauto)]
      have hc : upd M U m c ((m : ℤ) + 1) = c ((m : ℤ) + 1) := by
        simp only [upd]; rw [if_neg (fun h => absurd h.2.1 (by omega))]
      rw [hnb, hc]
      by_cases hk : k = (m : ℤ) + 1
      · subst hk
        simp only [upd, ite_true, if_true]
        rw [if_neg (fun h => absurd h.2.1 (by omega)), if_pos ⟨hk1, by push_cast; omega, hU⟩]
        ring
      · simp only [upd]
        rw [if_neg hk, add_zero]
        by_cases hk' : InU M U k
        · by_cases hkm : k ≤ (m : ℤ)
          · rw [if_pos ⟨hk1, hkm, hk'⟩, if_pos ⟨hk1, by push_cast; omega, hk'⟩]
          · rw [if_neg (by tauto), if_neg (by push_cast; omega)]
        · rw [if_neg (by tauto), if_neg (by tauto)]
    · rw [if_neg hU, ih']
      apply lin_congr
      intro k _ _
      simp only [upd]
      by_cases hk : k = (m : ℤ) + 1
      · subst hk
        rw [if_neg (by tauto), if_neg (by tauto)]
      · by_cases hk' : 1 ≤ k ∧ k ≤ (m : ℤ) ∧ InU M U k
        · rw [if_pos hk', if_pos ⟨hk'.1, by push_cast; omega, hk'.2.2⟩]
        · rw [if_neg hk', if_neg (by push_cast; intro h; exact hk' ⟨h.1, by omega, h.2.2⟩)]

lemma prodRef_lin (M : ℤ) (hM : 2 ≤ M) (U : Bool) (c : ℤ → ℤ) :
    prodRef M U (lin M c) = lin M (upd M U (2 * M) c) := by
  unfold prodRef
  have h := prodRefAux_lin M hM U c (2 * M).toNat (by omega)
  rw [h]
  congr 2
  omega

end Model

end

/-! Layer R, part 2: coefficients of the almost positive roots and `τ_U` on coefficients (the recursion). -/

open Classical

noncomputable section

namespace Model

open _root_.L57C1

open Finset

lemma lin_neg_simple (M k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    lin M (fun j => if j = k then -1 else 0) = - asimp M k := by
  unfold lin
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  have : k ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; exact ⟨hk1, hk2⟩
  simp [this]

lemma lin_add (M : ℤ) (f g : ℤ → ℤ) : lin M (fun j => f j + g j) = lin M f + lin M g := by
  unfold lin
  simp [add_smul, Finset.sum_add_distrib]

/-- Coefficients of `e_x - e_y`. -/
def cm (x y : ℤ) : ℤ → ℤ := fun j => if x ≤ j ∧ j < y then 1 else 0

/-- Coefficients of `e_y + e_n`. -/
def cq (M y : ℤ) : ℤ → ℤ := fun j => (if y ≤ j ∧ j ≤ 2 * M - 2 then 1 else 0) + (if j = 2 * M then 1 else 0)

lemma lin_cm (M : ℤ) (hM : 2 ≤ M) (x y : ℤ) (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ 2 * M) :
    lin M (cm x y) = e x - e y := by
  funext t
  rw [lin_apply]
  simp only [cm, Pi.sub_apply, e_apply]
  rcases (show t ≤ 0 ∨ t = 1 ∨ (2 ≤ t ∧ t < x) ∨ t = x ∨ (x < t ∧ t < y) ∨ t = y ∨ (y < t ∧ t ≤ 2 * M - 2) ∨
    t = 2 * M - 1 ∨ t = 2 * M ∨ 2 * M < t by omega) with h | h | h | h | h | h | h | h | h | h <;> ((simp (disch := omega) only [if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true, Pi.add_apply, Pi.sub_apply, e_apply]) <;> first | done | omega | (split_ifs <;> omega))

lemma lin_cq (M : ℤ) (hM : 2 ≤ M) (y : ℤ) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * M - 1) :
    lin M (cq M y) = e y + e (2 * M) := by
  funext t
  rw [lin_apply]
  simp only [cq, Pi.add_apply, e_apply]
  rcases (show t ≤ 0 ∨ t = 1 ∨ (2 ≤ t ∧ t < y) ∨ t = y ∨ (y < t ∧ t ≤ 2 * M - 2) ∨
    t = 2 * M - 1 ∨ t = 2 * M ∨ 2 * M < t by omega) with h | h | h | h | h | h | h | h <;> ((simp (disch := omega) only [if_pos, if_neg, ite_true, ite_false, true_or, or_true, true_and, and_true, Pi.add_apply, Pi.sub_apply, e_apply]) <;> first | done | omega | (split_ifs <;> omega))

/-- Every almost positive root is a negative simple, or has a nonnegative coefficient vector. -/
lemma ap_coef {M : ℤ} (hM : 2 ≤ M) {α : Vec} (h : α ∈ AP M) :
    (∃ c : ℤ → ℤ, α = lin M c ∧ ∀ k, 0 ≤ c k) ∨ (∃ k, 1 ≤ k ∧ k ≤ 2 * M ∧ α = - asimp M k) := by
  rcases h with ⟨x, y, hx, hxy, hy, h | h⟩ | ⟨k, hk1, hk2, h⟩
  · left
    refine ⟨cm x y, by rw [h, lin_cm M hM x y hx hxy hy], ?_⟩
    intro k; simp only [cm]; split_ifs <;> omega
  · left
    by_cases hy' : y = 2 * M
    · refine ⟨cq M x, by rw [h, hy', lin_cq M hM x hx (by omega)], ?_⟩
      intro k; simp only [cq]; split_ifs <;> omega
    · refine ⟨fun j => cm x (2 * M) j + cq M y j, ?_, ?_⟩
      · rw [lin_add, lin_cm M hM x (2 * M) hx (by omega) le_rfl, lin_cq M hM y (by omega) (by omega), h]
        funext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
      · intro k; simp only [cm, cq]; split_ifs <;> omega
  · right; exact ⟨k, hk1, hk2, h⟩

/-- off `U` unchanged; on `U`, `c_i ↦ -c_i + Σ_(j ~ i) [c_j]_+`. -/
def recU (M : ℤ) (U : Bool) (c : ℤ → ℤ) : ℤ → ℤ :=
  fun j => if InU M U j then -c j + nb M j (fun k => max (c k) 0) else c j

lemma neg_simple_inj {M : ℤ} (hM : 2 ≤ M) {k k' : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) (hk1' : 1 ≤ k')
    (hk2' : k' ≤ 2 * M) (h : - asimp M k' = - asimp M k) : k' = k := by
  rw [← lin_neg_simple M k hk1 hk2, ← lin_neg_simple M k' hk1' hk2'] at h
  have := lin_inj hM h k' hk1' hk2'
  by_contra hne
  rw [if_pos rfl, if_neg hne] at this
  omega

/-- `τ_U` acts on the coefficients of an almost positive root by the recursion. -/
lemma tau_lin {M : ℤ} (hM : 2 ≤ M) (U : Bool) (c : ℤ → ℤ) (h : lin M c ∈ AP M) :
    tau M U (lin M c) = lin M (recU M U c) := by
  rcases ap_coef hM h with ⟨c0, hc0, hpos⟩ | ⟨k, hk1, hk2, hk⟩
  · have hcc := lin_inj hM hc0
    have hnot : ¬ ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * M ∧ ¬ InU M U k ∧ lin M c = - asimp M k := by
      rintro ⟨k, hk1, hk2, _, hk⟩
      rw [← lin_neg_simple M k hk1 hk2] at hk
      have h1 := lin_inj hM hk k hk1 hk2
      rw [if_pos rfl] at h1
      have h2 := hpos k
      rw [← hcc k hk1 hk2] at h2
      omega
    unfold tau
    rw [if_neg hnot, prodRef_lin M hM]
    apply lin_congr
    intro j hj1 hj2
    simp only [upd, recU]
    by_cases hU : InU M U j
    · rw [if_pos ⟨hj1, hj2, hU⟩, if_pos hU]
      congr 1
      apply nb_congr hM
      intro l hl1 hl2
      rw [hcc l hl1 hl2]
      exact (max_eq_left (hpos l)).symm
    · rw [if_neg (fun h => hU h.2.2), if_neg hU]
  · have hcc := lin_inj hM (hk.trans (lin_neg_simple M k hk1 hk2).symm)
    by_cases hkU : InU M U k
    · have hnot : ¬ ∃ k' : ℤ, 1 ≤ k' ∧ k' ≤ 2 * M ∧ ¬ InU M U k' ∧ lin M c = - asimp M k' := by
        rintro ⟨k', hk1', hk2', hnU, hk'⟩
        have := neg_simple_inj hM hk1 hk2 hk1' hk2' (hk'.symm.trans hk)
        subst this
        exact hnU hkU
      unfold tau
      rw [if_neg hnot, prodRef_lin M hM]
      apply lin_congr
      intro j hj1 hj2
      simp only [upd, recU]
      by_cases hU : InU M U j
      · rw [if_pos ⟨hj1, hj2, hU⟩, if_pos hU]
        congr 1
        apply nb_congr_U hM hU
        intro l hl1 hl2 hlU
        rw [hcc l hl1 hl2]
        have : l ≠ k := fun h => hlU (h ▸ hkU)
        rw [if_neg this]
        simp
      · rw [if_neg (fun h => hU h.2.2), if_neg hU]
    · have hyes : ∃ k' : ℤ, 1 ≤ k' ∧ k' ≤ 2 * M ∧ ¬ InU M U k' ∧ lin M c = - asimp M k' :=
        ⟨k, hk1, hk2, hkU, hk⟩
      unfold tau
      rw [if_pos hyes]
      apply lin_congr
      intro j hj1 hj2
      simp only [recU]
      by_cases hU : InU M U j
      · rw [if_pos hU]
        have hjk : j ≠ k := fun h => hkU (h ▸ hU)
        have hz : nb M j (fun l => max (c l) 0) = nb M j (fun _ => 0) := by
          apply nb_congr hM
          intro l hl1 hl2
          rw [hcc l hl1 hl2]
          split_ifs <;> simp
        rw [hz, hcc j hj1 hj2, if_neg hjk]
        simp [nb]
      · rw [if_neg hU]

end Model

end

/-! Layer R, part 3: `τ_U` maps the almost positive roots to themselves (explicit coordinates of the products of
reflections). -/

open Classical

noncomputable section

namespace Model

open _root_.L57C1

open Finset

lemma sref_lt (M i : ℤ) (hi1 : 1 ≤ i) (hi : i < 2 * M) (v : Vec) :
    sref M i v = fun t => if t = i then v (i + 1) else if t = i + 1 then v i else v t := by
  unfold sref
  rw [dot_asimp M v i hi1 (by omega), if_pos hi]
  funext t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, asimp_apply, if_pos hi]
  by_cases h1 : t = i
  · subst h1
    have : ¬ t = t + 1 := by omega
    (try simp [this]) <;> (try ring)
  · by_cases h2 : t = i + 1
    · subst h2
      (try simp [h1]) <;> (try ring)
    · simp only [if_neg h1, if_neg h2]; ring

lemma sref_top (M : ℤ) (hM : 1 ≤ M) (v : Vec) :
    sref M (2 * M) v = fun t => if t = 2 * M - 1 then - v (2 * M) else if t = 2 * M then - v (2 * M - 1) else v t := by
  unfold sref
  rw [dot_asimp M v (2 * M) (by omega) le_rfl, if_neg (lt_irrefl _)]
  funext t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, asimp_apply, if_neg (lt_irrefl (2 * M))]
  by_cases h1 : t = 2 * M - 1
  · have : ¬ t = 2 * M := by omega
    simp only [if_pos h1, if_neg this]; rw [h1]; ring
  · by_cases h2 : t = 2 * M
    · simp only [if_neg h1, if_pos h2]; rw [h2]; ring
    · simp only [if_neg h1, if_neg h2]; ring

/-- The permutation of the axes made by `τ_W`: it swaps `2r` and `2r+1` for `1 ≤ r ≤ M - 1`. -/
def piW (M t : ℤ) : ℤ :=
  if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 then t + 1 else if t % 2 = 1 ∧ 3 ≤ t ∧ t ≤ 2 * M - 1 then t - 1 else t

/-- The permutation of the axes made by `τ_B`: it swaps `2r - 1` and `2r` for `1 ≤ r ≤ M - 1`. -/
def piB (M t : ℤ) : ℤ :=
  if t % 2 = 1 ∧ 1 ≤ t ∧ t ≤ 2 * M - 3 then t + 1 else if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 then t - 1 else t

/-- The sign made by `τ_B`: it negates the axes `n - 1` and `n`. -/
def sgB (M t : ℤ) : ℤ := if t = 2 * M - 1 ∨ t = 2 * M then -1 else 1

def PW (M m : ℤ) (v : Vec) : Vec := fun t =>
  if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 ∧ t ≤ m then v (t + 1)
  else if t % 2 = 1 ∧ 3 ≤ t ∧ t ≤ 2 * M - 1 ∧ t - 1 ≤ m then v (t - 1) else v t

def PB (M m : ℤ) (v : Vec) : Vec := fun t =>
  if t % 2 = 1 ∧ 1 ≤ t ∧ t ≤ 2 * M - 3 ∧ t ≤ m then v (t + 1)
  else if t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * M - 2 ∧ t - 1 ≤ m then v (t - 1)
  else if t = 2 * M - 1 ∧ m = 2 * M - 1 then v (2 * M)
  else if t = 2 * M ∧ m = 2 * M - 1 then v (2 * M - 1)
  else if (t = 2 * M - 1 ∨ t = 2 * M) ∧ 2 * M ≤ m then - v t
  else v t

lemma prodRefAux_W (M : ℤ) (hM : 2 ≤ M) (v : Vec) :
    ∀ m : ℕ, (m : ℤ) ≤ 2 * M → prodRefAux M true m v = PW M (m : ℤ) v := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [prodRefAux]
    funext t; simp only [PW, Nat.cast_zero]; split_ifs <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
  | succ m ih =>
    intro hm
    push_cast at hm ⊢
    simp only [prodRefAux]
    have ih' := ih (by omega)
    by_cases hU : InU M true ((m : ℤ) + 1)
    · have hW : ((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2 := hU
      rw [if_pos hU, ih', sref_lt M _ (by omega) (by omega)]
      funext t
      by_cases h1 : t = (m : ℤ) + 1
      · subst h1; rw [if_pos rfl]; simp only [PW]; split_ifs <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
      · rw [if_neg h1]
        by_cases h2 : t = (m : ℤ) + 1 + 1
        · subst h2; rw [if_pos rfl]; simp only [PW]; split_ifs <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
        · rw [if_neg h2]; simp only [PW]; split_ifs <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
    · have hW : ¬ (((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2) := hU
      rw [if_neg hU, ih']
      funext t; simp only [PW]; split_ifs <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))

lemma prodRefAux_B (M : ℤ) (hM : 2 ≤ M) (v : Vec) :
    ∀ m : ℕ, (m : ℤ) ≤ 2 * M → prodRefAux M false m v = PB M (m : ℤ) v := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [prodRefAux]
    funext t; simp (disch := omega) only [PB, Nat.cast_zero, if_pos, if_neg]
  | succ m ih =>
    intro hm
    push_cast at hm ⊢
    simp only [prodRefAux]
    have ih' := ih (by omega)
    by_cases hU : InU M false ((m : ℤ) + 1)
    · have hW : 1 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M ∧
          ¬ (((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2) := hU
      rw [if_pos hU, ih']
      by_cases htop : (m : ℤ) + 1 = 2 * M
      · rw [htop, sref_top M (by omega)]
        funext t
        by_cases h1 : t = 2 * M - 1
        · subst h1; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
        · rw [if_neg h1]
          by_cases h2 : t = 2 * M
          · subst h2; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
          · rw [if_neg h2]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
      · rw [sref_lt M _ (by omega) (by omega)]
        funext t
        by_cases h1 : t = (m : ℤ) + 1
        · subst h1; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
        · rw [if_neg h1]
          by_cases h2 : t = (m : ℤ) + 1 + 1
          · subst h2; rw [if_pos rfl]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
          · rw [if_neg h2]; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))
    · have hW : ¬ (1 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M ∧
          ¬ (((m : ℤ) + 1) % 2 = 0 ∧ 2 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ 2 * M - 2)) := hU
      rw [if_neg hU, ih']
      funext t; simp (disch := omega) only [PB, if_pos, if_neg]; (try split_ifs) <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))

lemma prodRef_W (M : ℤ) (hM : 2 ≤ M) (v : Vec) : prodRef M true v = fun t => v (piW M t) := by
  unfold prodRef
  rw [prodRefAux_W M hM v _ (by omega)]
  have h : (((2 * M).toNat : ℕ) : ℤ) = 2 * M := by omega
  rw [h]
  funext t; simp only [PW, piW]; split_ifs <;> ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))

lemma prodRef_B (M : ℤ) (hM : 2 ≤ M) (v : Vec) : prodRef M false v = fun t => sgB M t * v (piB M t) := by
  unfold prodRef
  rw [prodRefAux_B M hM v _ (by omega)]
  have h : (((2 * M).toNat : ℕ) : ℤ) = 2 * M := by omega
  rw [h]
  funext t; simp only [PB, piB, sgB]; split_ifs <;> first | ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega))) | (rw [one_mul]; ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega)))) | (rw [neg_one_mul]; ((try simp only [true_and, and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false, not_false_eq_true] at *) <;> first | omega | exact congrArg _ (by omega) | exact congrArg _ (congrArg _ (by omega))))

lemma piW_eq (M t x : ℤ) : piW M t = x ↔ t = piW M x := by unfold piW; split_ifs <;> omega
lemma piB_eq (M t x : ℤ) : piB M t = x ↔ t = piB M x := by unfold piB; split_ifs <;> omega

lemma ap_minus {M p q : ℤ} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ 2 * M) : e p - e q ∈ AP M :=
  Or.inl ⟨p, q, hp, hpq, hq, Or.inl rfl⟩

lemma ap_plus {M p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hp2 : p ≤ 2 * M) (hq2 : q ≤ 2 * M) (hpq : p ≠ q) :
    e p + e q ∈ AP M := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact Or.inl ⟨p, q, hp, h, hq2, Or.inr rfl⟩
  · exact Or.inl ⟨q, p, hq, h, hp2, Or.inr (add_comm _ _)⟩

lemma ap_neg {M k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) : - asimp M k ∈ AP M := Or.inr ⟨k, hk1, hk2, rfl⟩

lemma ap_flip {M p q : ℤ} (hq : 1 ≤ q) (hpq : p = q + 1) (hp : p ≤ 2 * M) : e p - e q ∈ AP M := by
  have : e p - e q = - asimp M q := by
    unfold asimp; rw [if_pos (by omega), hpq]; abel
  rw [this]; exact ap_neg hq (by omega)

/-- A nonnegative coefficient vector is not a negative simple. -/
lemma pos_ne_neg {M : ℤ} (hM : 2 ≤ M) {c : ℤ → ℤ} (hpos : ∀ k, 0 ≤ c k) {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M)
    (h : lin M c = - asimp M k) : False := by
  rw [← lin_neg_simple M k hk1 hk2] at h
  have h1 := lin_inj hM h k hk1 hk2
  rw [if_pos rfl] at h1
  have := hpos k
  omega

lemma lin_simple (M k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    lin M (fun j => if j = k then 1 else 0) = asimp M k := by
  unfold lin
  simp only [ite_smul, zero_smul, one_smul]
  rw [Finset.sum_ite_eq']
  have : k ∈ Icc 1 (2 * M) := by rw [Finset.mem_Icc]; exact ⟨hk1, hk2⟩
  simp [this]

lemma ap_simple {M k : ℤ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) : asimp M k ∈ AP M := by
  unfold asimp
  split_ifs with h
  · exact ap_minus hk1 (by omega) (by omega)
  · exact ap_plus (by omega) (by omega) (by omega) le_rfl (by omega)

/-- `τ_U` maps almost positive roots to almost positive roots. -/
lemma tau_AP {M : ℤ} (hM : 2 ≤ M) (U : Bool) {α : Vec} (h : α ∈ AP M) : tau M U α ∈ AP M := by
  rcases ap_coef hM h with ⟨c, hc, hpos⟩ | ⟨k, hk1, hk2, hk⟩
  · have hnot : ¬ ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * M ∧ ¬ InU M U k ∧ α = - asimp M k := by
      rintro ⟨k, hk1, hk2, _, hk⟩
      exact pos_ne_neg hM hpos hk1 hk2 (hc ▸ hk)
    unfold tau
    rw [if_neg hnot]
    rcases h with ⟨x, y, hx, hxy, hy, hα | hα⟩ | ⟨k, hk1, hk2, hα⟩
    · subst hα
      cases U
      · rw [prodRef_B M hM]
        by_cases hy2 : y ≤ 2 * M - 2
        · have : (fun t => sgB M t * (e x - e y) (piB M t)) = e (piB M x) - e (piB M y) := by
            funext t
            have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            have hy' : 1 ≤ piB M y ∧ piB M y ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            simp only [Pi.sub_apply, e_apply, piB_eq, sgB]
            split_ifs <;> omega
          rw [this]
          have hor : piB M x < piB M y ∨ (piB M x = y ∧ piB M y = x ∧ y = x + 1) := by
            unfold piB; split_ifs <;> omega
          rcases hor with hor | ⟨h1, h2, h3⟩
          · exact ap_minus (by unfold piB; split_ifs <;> omega) hor (by unfold piB; split_ifs <;> omega)
          · rw [h1, h2]; exact ap_flip hx h3 hy
        · by_cases hx2 : x ≤ 2 * M - 2
          · have : (fun t => sgB M t * (e x - e y) (piB M t)) = e (piB M x) + e y := by
              funext t
              have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.sub_apply, Pi.add_apply, e_apply, piB_eq, sgB, hy']
              split_ifs <;> omega
            rw [this]
            exact ap_plus (by unfold piB; split_ifs <;> omega) (by omega) (by unfold piB; split_ifs <;> omega) hy
              (by unfold piB; split_ifs <;> omega)
          · have : (fun t => sgB M t * (e x - e y) (piB M t)) = - asimp M x := by
              funext t
              have hx' : piB M x = x := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.sub_apply, Pi.neg_apply, e_apply, piB_eq, sgB, hx', hy', asimp_apply]
              split_ifs <;> omega
            rw [this]; exact ap_neg hx (by omega)
      · rw [prodRef_W M hM]
        have : (fun t => (e x - e y) (piW M t)) = e (piW M x) - e (piW M y) := by
          funext t; simp only [Pi.sub_apply, e_apply, piW_eq]
        rw [this]
        have hor : piW M x < piW M y ∨ (piW M x = y ∧ piW M y = x ∧ y = x + 1) := by
          unfold piW; split_ifs <;> omega
        rcases hor with hor | ⟨h1, h2, h3⟩
        · exact ap_minus (by unfold piW; split_ifs <;> omega) hor (by unfold piW; split_ifs <;> omega)
        · rw [h1, h2]; exact ap_flip hx h3 hy
    · subst hα
      cases U
      · rw [prodRef_B M hM]
        by_cases hy2 : y ≤ 2 * M - 2
        · have : (fun t => sgB M t * (e x + e y) (piB M t)) = e (piB M x) + e (piB M y) := by
            funext t
            have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            have hy' : 1 ≤ piB M y ∧ piB M y ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
            simp only [Pi.add_apply, e_apply, piB_eq, sgB]
            split_ifs <;> omega
          rw [this]
          exact ap_plus (by unfold piB; split_ifs <;> omega) (by unfold piB; split_ifs <;> omega)
            (by unfold piB; split_ifs <;> omega) (by unfold piB; split_ifs <;> omega)
            (by unfold piB; split_ifs <;> omega)
        · by_cases hx2 : x ≤ 2 * M - 2
          · have : (fun t => sgB M t * (e x + e y) (piB M t)) = e (piB M x) - e y := by
              funext t
              have hx' : 1 ≤ piB M x ∧ piB M x ≤ 2 * M - 2 := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.sub_apply, Pi.add_apply, e_apply, piB_eq, sgB, hy']
              split_ifs <;> omega
            rw [this]
            exact ap_minus (by unfold piB; split_ifs <;> omega) (by unfold piB; split_ifs <;> omega) hy
          · have : (fun t => sgB M t * (e x + e y) (piB M t)) = - asimp M (2 * M) := by
              funext t
              have hx' : piB M x = x := by unfold piB; split_ifs <;> omega
              have hy' : piB M y = y := by unfold piB; split_ifs <;> omega
              simp only [Pi.add_apply, Pi.neg_apply, e_apply, piB_eq, sgB, hx', hy', asimp_apply]
              split_ifs <;> omega
            rw [this]; exact ap_neg (by omega) le_rfl
      · rw [prodRef_W M hM]
        have : (fun t => (e x + e y) (piW M t)) = e (piW M x) + e (piW M y) := by
          funext t; simp only [Pi.add_apply, e_apply, piW_eq]
        rw [this]
        exact ap_plus (by unfold piW; split_ifs <;> omega) (by unfold piW; split_ifs <;> omega)
          (by unfold piW; split_ifs <;> omega) (by unfold piW; split_ifs <;> omega)
          (by unfold piW; split_ifs <;> omega)
    · exact absurd hα (fun h' => pos_ne_neg hM hpos hk1 hk2 (hc ▸ h'))
  · by_cases hkU : InU M U k
    · have hl : α = lin M (fun j => if j = k then -1 else 0) := hk.trans (lin_neg_simple M k hk1 hk2).symm
      rw [hl, tau_lin hM U _ (hl ▸ h)]
      have : lin M (recU M U (fun j => if j = k then -1 else 0)) = lin M (fun j => if j = k then 1 else 0) := by
        apply lin_congr
        intro j hj1 hj2
        simp only [recU]
        have hz : nb M j (fun l => max (if l = k then (-1 : ℤ) else 0) 0) = nb M j (fun _ => 0) := by
          apply nb_congr hM; intro l _ _; split_ifs <;> simp
        rw [hz]
        have h0 : nb M j (fun _ => (0 : ℤ)) = 0 := by simp [nb]
        rw [h0]
        by_cases hjk : j = k
        · subst hjk; rw [if_pos hkU, if_pos rfl, if_pos rfl]; ring
        · rw [if_neg hjk]
          split_ifs <;> simp
      rw [this, lin_simple M k hk1 hk2]
      exact ap_simple hM hk1 hk2
    · unfold tau
      rw [if_pos ⟨k, hk1, hk2, hkU, hk⟩]
      exact h

end Model

end

open Classical

noncomputable section

namespace Model

open _root_.L57C1

open Finset

lemma inU_iff (M : ℤ) (U : Bool) (i : ℤ) : InU M U i ↔ L57C3.InU M U i := by
  cases U <;> exact Iff.rfl

lemma adjsum_nb {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) (f : ℤ → ℤ) :
    ∑ j ∈ (Finset.Icc 1 (2 * M)).filter (fun j => L57C3.Adj M i j), f j = nb M i f := by
  rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ 2 * M - 3) ∨ i = 2 * M - 2 ∨ i = 2 * M - 1 ∨ i = 2 * M by omega)
    with h | h | h | h | h
  · rw [L57C3.nb_eq {2} (fun j => by simp only [L57C3.Adj, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_singleton]
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    subst h; ring_nf
  · rw [L57C3.nb_eq {i - 1, i + 1}
      (fun j => by simp only [L57C3.Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_pair (by omega)]
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring
  · rw [L57C3.nb_eq {2 * M - 3, 2 * M - 1, 2 * M}
      (fun j => by simp only [L57C3.Adj, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]
    subst h
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring_nf
  · rw [L57C3.nb_eq {2 * M - 2} (fun j => by simp only [L57C3.Adj, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_singleton]
    subst h
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring_nf
  · rw [L57C3.nb_eq {2 * M - 2} (fun j => by simp only [L57C3.Adj, Finset.mem_singleton]; constructor <;> intro <;> omega)]
    rw [Finset.sum_singleton]
    subst h
    simp (disch := omega) only [nb, if_pos, if_neg, ↓reduceIte, true_and, and_true]
    ring_nf

lemma b_rec {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) (U : Bool) (i : ℤ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    L57C3.b M i (L57C3.F U g) = recU M U (fun j => L57C3.b M j g) i := by
  obtain ⟨h1, h2⟩ := L57C3.c3 M hM g hg U i hi1 hi2
  unfold recU
  by_cases hU : InU M U i
  · rw [if_pos hU]
    have := h2 ((inU_iff M U i).mp hU)
    rw [adjsum_nb hM i hi1 hi2] at this
    linarith
  · rw [if_neg hU]
    exact h1 (fun h => hU ((inU_iff M U i).mpr h))

/-- The model map. -/
def Phi (M : ℤ) (g : L57C3.Obj) : Vec := lin M (fun j => L57C3.b M j g)

lemma valid_F {n : ℤ} (U : Bool) {g : L57C3.Obj} (hg : L57C3.Valid n g) : L57C3.Valid n (L57C3.F U g) := by
  rcases U with _ | _ <;> rcases g with ⟨x, y⟩ | ⟨v, s⟩ <;> simp only [L57C3.F, L57C3.Valid] at hg ⊢ <;>
    first | trivial | omega

lemma Phi_F {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) (U : Bool) (h : Phi M g ∈ AP M) :
    Phi M (L57C3.F U g) = tau M U (Phi M g) := by
  unfold Phi at h ⊢
  rw [tau_lin hM U _ h]
  apply lin_congr
  intro k hk1 hk2
  exact b_rec hM g hg U k hk1 hk2

lemma mul_cases (k M : ℤ) (hM : 1 ≤ M) : k * (2 * M) = 0 ∨ 2 * M ≤ k * (2 * M) ∨ k * (2 * M) ≤ -(2 * M) := by
  rcases lt_trichotomy k 0 with h | h | h
  · right; right; nlinarith
  · left; rw [h, zero_mul]
  · right; left; nlinarith

lemma init_cases {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    (∃ p q : ℤ, 1 ≤ p ∧ p ≤ M - 1 ∧ ((q = p ∧ i = 2 * p - 1) ∨ (q = p + 1 ∧ i = 2 * p)) ∧
      L57C3.init M i = .iv (M - p) (M + q)) ∨
    (i = 2 * M - 1 ∧ L57C3.init M i = .rad 0 true) ∨ (i = 2 * M ∧ L57C3.init M i = .rad 0 false) := by
  by_cases h1 : i = 2 * M - 1
  · right; left; exact ⟨h1, L57C3.init_s1 h1⟩
  by_cases h2 : i = 2 * M
  · right; right; exact ⟨h2, L57C3.init_s2 (by omega) h2⟩
  left
  by_cases h3 : i % 2 = 1
  · refine ⟨(i + 1) / 2, (i + 1) / 2, by omega, by omega, Or.inl ⟨rfl, by omega⟩, ?_⟩
    exact L57C3.init_odd (by omega) (by omega) (by omega)
  · refine ⟨i / 2, i / 2 + 1, by omega, by omega, Or.inr ⟨rfl, by omega⟩, ?_⟩
    rw [L57C3.init_even (k := i / 2) (by omega) (by omega) (by omega)]
    congr 1; ring

lemma init_valid {M : ℤ} (hM : 2 ≤ M) (i : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) :
    L57C3.Valid (2 * M) (L57C3.init M i) := by
  rcases init_cases hM i hi1 hi2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;>
    simp only [L57C3.Valid] <;> first | trivial | omega

/-- The initial objects are pairwise noncrossing and distinct: `b_i(I_k) = -δ_ik`. -/
lemma b_init {M : ℤ} (hM : 2 ≤ M) (i k : ℤ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    L57C3.b M i (L57C3.init M k) = if i = k then -1 else 0 := by
  rw [L57C3.b_eq]
  have hrad : ∀ (a b : ℤ), 1 ≤ a → b ≤ 2 * M →
      {j : ℤ | a < 0 + j * (2 * M) ∧ 0 + j * (2 * M) < b}.ncard = 0 := by
    intro a b ha hb
    apply L57C3.cnt_empty
    intro j hj
    simp only [Set.mem_setOf_eq] at hj
    have hm := mul_cases j M (by omega)
    generalize j * (2 * M) = u at hj hm
    omega
  rcases init_cases hM i hi1 hi2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨hi, he⟩ | ⟨hi, he⟩ <;>
  rcases init_cases hM k hk1 hk2 with ⟨p', q', hp1', hp2', hpq', he'⟩ | ⟨hk, he'⟩ | ⟨hk, he'⟩ <;>
  rw [he, he']
  · have hc : L57C3.cr (2 * M) (.iv (M - p) (M + q)) (.iv (M - p') (M + q')) = 0 := by
      simp only [L57C3.cr]
      apply L57C3.cnt_empty
      intro j hj
      simp only [Set.mem_setOf_eq, L57C3.Interlace] at hj
      have hm := mul_cases j M (by omega)
      generalize j * (2 * M) = u at hj hm
      omega
    rw [hc]
    unfold L57C3.e
    by_cases hik : i = k
    · have hO : L57C3.ObjEq (2 * M) (.iv (M - p) (M + q)) (.iv (M - p') (M + q')) := by
        have : p = p' := by omega
        subst this
        exact ⟨by omega, by simp⟩
      rw [if_pos hO, if_pos hik]; norm_num
    · have hO : ¬ L57C3.ObjEq (2 * M) (.iv (M - p) (M + q)) (.iv (M - p') (M + q')) := by
        rintro ⟨h1, c, hc⟩
        have h0 := L57C3.mult_zero (n := 2 * M) (j := c) (by omega) (by rw [mul_comm]; omega) (by rw [mul_comm]; omega)
        subst h0
        omega
      rw [if_neg hO, if_neg hik]; norm_num
  all_goals first
    | (rw [L57C3.e_mix1]; simp only [L57C3.cr]; rw [hrad _ _ (by omega) (by omega), if_neg (by omega)]; simp)
    | (rw [L57C3.e_mix2]; simp only [L57C3.cr]; rw [hrad _ _ (by omega) (by omega), if_neg (by omega)]; simp)
    | (subst hi; subst hk
       have hd : (2 * M) ∣ (0 : ℤ) - 0 := by simp
       rw [L57C3.e_rad]
       simp only [L57C3.cr]
       simp (disch := omega) [hd, if_pos, if_neg])

lemma Phi_init {M : ℤ} (hM : 2 ≤ M) (k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) :
    Phi M (L57C3.init M k) = - asimp M k := by
  unfold Phi
  rw [← lin_neg_simple M k hk1 hk2]
  apply lin_congr
  intro j hj1 hj2
  exact b_init hM j k hj1 hj2 hk1 hk2

/-- Objects reachable from an initial object by the two reflections. -/
inductive Reach (M : ℤ) : L57C3.Obj → Prop
  | init (k : ℤ) : 1 ≤ k → k ≤ 2 * M → Reach M (L57C3.init M k)
  | refl (U : Bool) (g : L57C3.Obj) : Reach M g → Reach M (L57C3.F U g)

lemma reach_valid {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (h : Reach M g) : L57C3.Valid (2 * M) g := by
  induction h with
  | init k hk1 hk2 => exact init_valid hM k hk1 hk2
  | refl U g _ ih => exact valid_F U ih

lemma reach_AP {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (h : Reach M g) : Phi M g ∈ AP M := by
  induction h with
  | init k hk1 hk2 => rw [Phi_init hM k hk1 hk2]; exact ap_neg hk1 hk2
  | refl U g hg ih =>
    rw [Phi_F hM g (reach_valid hM hg) U ih]
    exact tau_AP hM U ih

lemma rho_iv (x y : ℤ) : L57C3.F false (L57C3.F true (.iv x y)) = .iv (x + 1) (y + 1) := by
  simp only [L57C3.F]; congr 1 <;> ring
lemma rhoi_iv (x y : ℤ) : L57C3.F true (L57C3.F false (.iv x y)) = .iv (x - 1) (y - 1) := by
  simp only [L57C3.F]; congr 1 <;> ring
lemma rho_rad (v : ℤ) (s : Bool) : L57C3.F false (L57C3.F true (.rad v s)) = .rad (v + 1) (!s) := by
  simp only [L57C3.F]; congr 1; ring
lemma rhoi_rad (v : ℤ) (s : Bool) : L57C3.F true (L57C3.F false (.rad v s)) = .rad (v - 1) (!s) := by
  simp only [L57C3.F]; congr 1; ring

lemma reach_shift {M : ℤ} {x y : ℤ} (h : Reach M (.iv x y)) :
    ∀ m : ℕ, Reach M (.iv (x + m) (y + m)) ∧ Reach M (.iv (x - m) (y - m)) := by
  intro m
  induction m with
  | zero => simp only [Nat.cast_zero, add_zero, sub_zero]; exact ⟨h, h⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · have := Reach.refl false _ (Reach.refl true _ h1)
      rw [rho_iv] at this
      push_cast; rw [← add_assoc, ← add_assoc]; exact this
    · have := Reach.refl true _ (Reach.refl false _ h2)
      rw [rhoi_iv] at this
      push_cast; rw [← sub_sub, ← sub_sub]; exact this

lemma reach_rad {M : ℤ} (hM : 2 ≤ M) : ∀ m : ℕ, ∀ s : Bool, Reach M (.rad m s) ∧ Reach M (.rad (-m) s) := by
  have h0 : ∀ s : Bool, Reach M (.rad 0 s) := by
    intro s
    cases s
    · have := Reach.init (M := M) (2 * M) (by omega) le_rfl
      rw [L57C3.init_s2 (by omega) rfl] at this; exact this
    · have := Reach.init (M := M) (2 * M - 1) (by omega) (by omega)
      rw [L57C3.init_s1 rfl] at this; exact this
  intro m
  induction m with
  | zero => intro s; simp only [Nat.cast_zero, neg_zero]; exact ⟨h0 s, h0 s⟩
  | succ m ih =>
    intro s
    constructor
    · have := Reach.refl false _ (Reach.refl true _ (ih (!s)).1)
      rw [rho_rad, Bool.not_not] at this
      push_cast; exact this
    · have := Reach.refl true _ (Reach.refl false _ (ih (!s)).2)
      rw [rhoi_rad, Bool.not_not] at this
      push_cast; rw [neg_add, ← sub_eq_add_neg]; exact this

/-- Every object is reachable from an initial object. -/
lemma reach_all {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) : Reach M g := by
  cases g with
  | rad v s =>
    rcases le_or_gt 0 v with hv | hv
    · have := (reach_rad hM v.toNat s).1
      rwa [Int.toNat_of_nonneg hv] at this
    · have := (reach_rad hM (-v).toNat s).2
      rwa [Int.toNat_of_nonneg (by omega), neg_neg] at this
  | iv x y =>
    simp only [L57C3.Valid] at hg
    have hI : ∃ l, Reach M (.iv l (l + (y - x))) := by
      by_cases hpar : (y - x) % 2 = 0
      · refine ⟨M - (y - x) / 2, ?_⟩
        have := Reach.init (M := M) (2 * ((y - x) / 2) - 1) (by omega) (by omega)
        rw [L57C3.init_odd (k := (y - x) / 2) rfl (by omega) (by omega)] at this
        convert this using 2; omega
      · refine ⟨M - (y - x) / 2, ?_⟩
        have := Reach.init (M := M) (2 * ((y - x) / 2)) (by omega) (by omega)
        rw [L57C3.init_even (k := (y - x) / 2) rfl (by omega) (by omega)] at this
        convert this using 2; omega
    obtain ⟨l, hl⟩ := hI
    rcases le_or_gt l x with hlx | hlx
    · have := (reach_shift hl (x - l).toNat).1
      rw [Int.toNat_of_nonneg (by omega)] at this
      convert this using 2 <;> ring
    · have := (reach_shift hl (l - x).toNat).2
      rw [Int.toNat_of_nonneg (by omega)] at this
      convert this using 2 <;> ring

lemma Phi_AP {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) : Phi M g ∈ AP M :=
  reach_AP hM (reach_all hM g hg)

/-- Equivariance: `Φ(F_U γ) = τ_U Φ(γ)` for every object. -/
lemma Phi_F' {M : ℤ} (hM : 2 ≤ M) (g : L57C3.Obj) (hg : L57C3.Valid (2 * M) g) (U : Bool) :
    Phi M (L57C3.F U g) = tau M U (Phi M g) := Phi_F hM g hg U (Phi_AP hM g hg)

/-- Injectivity modulo object equality. -/
lemma Phi_inj {M : ℤ} (hM : 2 ≤ M) {g : L57C3.Obj} (hr : Reach M g) :
    ∀ g' : L57C3.Obj, L57C3.Valid (2 * M) g' → Phi M g = Phi M g' → L57C3.ObjEq (2 * M) g g' := by
  induction hr with
  | init k hk1 hk2 =>
    intro g' hg' h
    rw [Phi_init hM k hk1 hk2, ← lin_neg_simple M k hk1 hk2] at h
    have h1 := lin_inj hM h k hk1 hk2
    rw [if_pos rfl, L57C3.b_eq] at h1
    unfold L57C3.e at h1
    by_contra hne
    rw [if_neg hne] at h1
    omega
  | refl U g hg ih =>
    intro g' hg' h
    have hv := reach_valid hM hg
    have e1 : Phi M (L57C3.F U g') = tau M U (Phi M g') := Phi_F' hM g' hg' U
    have e2 := Phi_F' hM (L57C3.F U g) (valid_F U hv) U
    rw [L57C3.FF] at e2
    have h2 : Phi M g = Phi M (L57C3.F U g') := by rw [e1, ← h]; exact e2
    have := ih _ (valid_F U hg') h2
    have h3 := (L57C3.objEq_F (2 * M) U g (L57C3.F U g')).mpr this
    rwa [L57C3.FF] at h3

end Model

end

/-! Layer M, part 2: `Φ` is onto `AP` (count `n^2 = n^2`); crossing numbers respect object equality.
Layer D: the compatibility degree exists and equals the crossing number of the model. -/

open Classical

noncomputable section

namespace Model

open _root_.L57C1

open Finset

/-- The objects with a normal lift: intervals `[a, a + ℓ]`, `0 ≤ a ≤ n - 1`, `2 ≤ ℓ ≤ n - 1`; radii at `0..n-1`. -/
def objs (M : ℤ) : Finset L57C3.Obj :=
  ((Icc 0 (2 * M - 1)) ×ˢ (Icc 2 (2 * M - 1))).image (fun p => L57C3.Obj.iv p.1 (p.1 + p.2)) ∪
  ((Icc 0 (2 * M - 1)) ×ˢ (Finset.univ : Finset Bool)).image (fun p => L57C3.Obj.rad p.1 p.2)

/-- A finite set containing `AP`. -/
def APfin (M : ℤ) : Finset Vec :=
  (Icc 1 (2 * M)).offDiag.image (fun p => if p.1 < p.2 then e p.1 - e p.2 else e p.2 + e p.1) ∪
  (Icc 1 (2 * M)).image (fun k => - asimp M k)

lemma AP_sub {M : ℤ} {α : Vec} (h : α ∈ AP M) : α ∈ APfin M := by
  unfold APfin
  rw [Finset.mem_union]
  rcases h with ⟨x, y, hx, hxy, hy, hα | hα⟩ | ⟨k, hk1, hk2, hα⟩
  · left
    rw [Finset.mem_image]
    refine ⟨(x, y), ?_, ?_⟩
    · rw [Finset.mem_offDiag]; simp only [Finset.mem_Icc]; omega
    · simp only [if_pos hxy, hα]
  · left
    rw [Finset.mem_image]
    refine ⟨(y, x), ?_, ?_⟩
    · rw [Finset.mem_offDiag]; simp only [Finset.mem_Icc]; omega
    · simp only [if_neg (show ¬ y < x by omega), hα]
  · right
    rw [Finset.mem_image]
    exact ⟨k, by rw [Finset.mem_Icc]; exact ⟨hk1, hk2⟩, hα.symm⟩

lemma objs_valid {M : ℤ} {g : L57C3.Obj} (h : g ∈ objs M) : L57C3.Valid (2 * M) g := by
  unfold objs at h
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
  rcases h with ⟨⟨a, l⟩, hp, rfl⟩ | ⟨⟨a, s⟩, _, rfl⟩
  · simp only [Finset.mem_product, Finset.mem_Icc] at hp
    simp only [L57C3.Valid]; omega
  · simp only [L57C3.Valid]

lemma card_Icc' (a b : ℤ) : (Icc a b).card = (b + 1 - a).toNat := Int.card_Icc a b

lemma objs_card {M : ℤ} (hM : 2 ≤ M) : (objs M).card = (2 * M).toNat * (2 * M).toNat := by
  unfold objs
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective, Finset.card_product, Finset.card_product,
      card_Icc', card_Icc', Finset.card_univ, Fintype.card_bool]
    · have h1 : (2 * M - 1 + 1 - 0).toNat = (2 * M).toNat := by congr 1; ring
      have h2 : (2 * M - 1 + 1 - 2).toNat = (2 * M).toNat - 2 := by omega
      rw [h1, h2]
      obtain ⟨K, hK⟩ : ∃ K : ℕ, (2 * M).toNat = K + 2 := ⟨(2 * M).toNat - 2, by omega⟩
      rw [hK]
      simp only [Nat.add_sub_cancel]
      ring
    · intro p q h
      simp only [L57C3.Obj.rad.injEq] at h
      exact Prod.ext h.1 h.2
    · intro p q h
      simp only [L57C3.Obj.iv.injEq] at h
      exact Prod.ext h.1 (by omega)
  · rw [Finset.disjoint_left]
    intro g h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨p, _, rfl⟩ := h1
    obtain ⟨q, _, hq⟩ := h2
    cases hq

lemma APfin_card {M : ℤ} (hM : 2 ≤ M) : (APfin M).card ≤ (2 * M).toNat * (2 * M).toNat := by
  unfold APfin
  have h1 := Finset.card_union_le ((Icc 1 (2 * M)).offDiag.image
    (fun p => if p.1 < p.2 then e p.1 - e p.2 else e p.2 + e p.1)) ((Icc 1 (2 * M)).image (fun k => - asimp M k))
  have h2 := Finset.card_image_le (s := (Icc 1 (2 * M)).offDiag)
    (f := fun p => if p.1 < p.2 then e p.1 - e p.2 else e p.2 + e p.1)
  have h3 := Finset.card_image_le (s := Icc 1 (2 * M)) (f := fun k => - asimp M k)
  rw [Finset.offDiag_card, card_Icc'] at h2
  rw [card_Icc'] at h3
  have h4 : (2 * M + 1 - 1).toNat = (2 * M).toNat := by congr 1; ring
  rw [h4] at h2 h3
  have h5 : (2 * M).toNat ≤ (2 * M).toNat * (2 * M).toNat := Nat.le_mul_self _
  omega

lemma objEq_norm {M : ℤ} (hM : 2 ≤ M) {g g' : L57C3.Obj} (hg : g ∈ objs M) (hg' : g' ∈ objs M)
    (h : L57C3.ObjEq (2 * M) g g') : g = g' := by
  unfold objs at hg hg'
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hg hg'
  rcases hg with ⟨⟨a, l⟩, hp, rfl⟩ | ⟨⟨a, s⟩, hp, rfl⟩ <;>
  rcases hg' with ⟨⟨a', l'⟩, hp', rfl⟩ | ⟨⟨a', s'⟩, hp', rfl⟩ <;>
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ] at hp hp' <;> simp only [L57C3.ObjEq] at h
  · obtain ⟨h1, c, hc⟩ := h
    have h0 := L57C3.mult_zero (n := 2 * M) (j := c) (by omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega)
    subst h0
    simp only [L57C3.Obj.iv.injEq]; omega
  · obtain ⟨h1, c, hc⟩ := h
    have h0 := L57C3.mult_zero (n := 2 * M) (j := c) (by omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega) (by rw [show c * (2 * M) = 2 * M * c by ring]; omega)
    subst h0
    simp only [L57C3.Obj.rad.injEq]; exact ⟨by omega, h1⟩

/-- `Φ` is onto `AP`. -/
lemma Phi_surj {M : ℤ} (hM : 2 ≤ M) {α : Vec} (h : α ∈ AP M) : ∃ g, L57C3.Valid (2 * M) g ∧ Phi M g = α := by
  have hsub : (objs M).image (Phi M) ⊆ APfin M := by
    intro β hβ
    rw [Finset.mem_image] at hβ
    obtain ⟨g, hg, rfl⟩ := hβ
    exact AP_sub (Phi_AP hM g (objs_valid hg))
  have hcard : (APfin M).card ≤ ((objs M).image (Phi M)).card := by
    rw [Finset.card_image_of_injOn]
    · rw [objs_card hM]; exact APfin_card hM
    · intro g hg g' hg' hgg
      apply objEq_norm hM hg hg'
      exact Phi_inj hM (reach_all hM g (objs_valid hg)) g' (objs_valid hg') hgg
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hα : α ∈ (objs M).image (Phi M) := by rw [heq]; exact AP_sub h
  rw [Finset.mem_image] at hα
  obtain ⟨g, hg, hgα⟩ := hα
  exact ⟨g, objs_valid hg, hgα⟩

/-- Crossing numbers respect object equality (first argument). -/
lemma cr_congr_left {n : ℤ} {a a' : L57C3.Obj} (h : L57C3.ObjEq n a a') (g : L57C3.Obj) :
    L57C3.cr n a g = L57C3.cr n a' g := by
  rcases a with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases a' with ⟨x, y⟩ | ⟨w, t⟩ <;> simp only [L57C3.ObjEq] at h
  · obtain ⟨h1, c, hc⟩ := h
    rcases g with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ (-c)]
      apply L57C3.cnt_congr; intro k
      simp only [L57C3.Interlace]
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      rw [neg_mul]
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · conv_lhs => rw [← L57C3.cnt_shift _ (-c)]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      rw [neg_mul]
      generalize c * n = B at *
      constructor <;> intro h <;> omega
  · obtain ⟨h1, c, hc⟩ := h
    subst h1
    rcases g with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ c]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · have hd : n ∣ u - v ↔ n ∣ u - w := by
        constructor
        · rintro ⟨d, hd⟩; exact ⟨d - c, by rw [mul_sub]; linarith⟩
        · rintro ⟨d, hd⟩; exact ⟨d + c, by rw [mul_add]; linarith⟩
      simp only [hd]

/-- Crossing numbers respect object equality (second argument). -/
lemma cr_congr_right {n : ℤ} {g g' : L57C3.Obj} (h : L57C3.ObjEq n g g') (a : L57C3.Obj) :
    L57C3.cr n a g = L57C3.cr n a g' := by
  rcases g with ⟨l, r⟩ | ⟨v, s⟩ <;> rcases g' with ⟨x, y⟩ | ⟨w, t⟩ <;> simp only [L57C3.ObjEq] at h
  · obtain ⟨h1, c, hc⟩ := h
    rcases a with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ c]
      apply L57C3.cnt_congr; intro k
      simp only [L57C3.Interlace]
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · conv_lhs => rw [← L57C3.cnt_shift _ (-c)]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      rw [neg_mul]
      generalize c * n = B at *
      constructor <;> intro h <;> omega
  · obtain ⟨h1, c, hc⟩ := h
    subst h1
    rcases a with ⟨u, z⟩ | ⟨u, z⟩ <;> simp only [L57C3.cr]
    · conv_lhs => rw [← L57C3.cnt_shift _ c]
      apply L57C3.cnt_congr; intro k
      try dsimp only
      rw [add_mul]
      have : c * n = n * c := mul_comm _ _
      generalize k * n = A at *
      generalize c * n = B at *
      constructor <;> intro h <;> omega
    · have hd : n ∣ v - u ↔ n ∣ w - u := by
        constructor
        · rintro ⟨d, hd⟩; exact ⟨d + c, by rw [mul_add]; linarith⟩
        · rintro ⟨d, hd⟩; exact ⟨d - c, by rw [mul_sub]; linarith⟩
      simp only [hd]

/-- A preimage of `α` under `Φ` (any one, for `α ∈ AP`). -/
def Inv (M : ℤ) (α : Vec) : L57C3.Obj :=
  if h : ∃ g, L57C3.Valid (2 * M) g ∧ Phi M g = α then h.choose else .rad 0 true

lemma Inv_spec {M : ℤ} (hM : 2 ≤ M) {α : Vec} (h : α ∈ AP M) :
    L57C3.Valid (2 * M) (Inv M α) ∧ Phi M (Inv M α) = α := by
  have hex := Phi_surj hM h
  unfold Inv
  rw [dif_pos hex]
  exact hex.choose_spec

/-- The model degree: the crossing number of the preimages. -/
def deg0 (M : ℤ) (α β : Vec) : ℤ := (L57C3.cr (2 * M) (Inv M α) (Inv M β) : ℤ)

lemma init_self {M : ℤ} (hM : 2 ≤ M) (k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M) (g : L57C3.Obj) :
    max (L57C3.b M k g) 0 = L57C3.cr (2 * M) (L57C3.init M k) g := by
  apply L57C3.bpos
  intro h
  rcases init_cases hM k hk1 hk2 with ⟨p, q, hp1, hp2, hpq, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] at h ⊢
  · exact L57C3.cr_self_iv (by omega) (by omega) h
  · exact L57C3.cr_self_rad h
  · exact L57C3.cr_self_rad h

/-- Existence: the model degree satisfies the two axioms. -/
lemma deg0_isDeg {M : ℤ} (hM : 2 ≤ M) : IsDeg M (deg0 M) := by
  constructor
  · intro U α β hα hβ
    obtain ⟨hv1, hp1⟩ := Inv_spec hM hα
    obtain ⟨hv2, hp2⟩ := Inv_spec hM hβ
    obtain ⟨hv3, hp3⟩ := Inv_spec hM (tau_AP hM U hα)
    obtain ⟨hv4, hp4⟩ := Inv_spec hM (tau_AP hM U hβ)
    have e1 : L57C3.ObjEq (2 * M) (Inv M (tau M U α)) (L57C3.F U (Inv M α)) := by
      apply Phi_inj hM (reach_all hM _ hv3) _ (valid_F U hv1)
      rw [hp3, Phi_F' hM _ hv1 U, hp1]
    have e2 : L57C3.ObjEq (2 * M) (Inv M (tau M U β)) (L57C3.F U (Inv M β)) := by
      apply Phi_inj hM (reach_all hM _ hv4) _ (valid_F U hv2)
      rw [hp4, Phi_F' hM _ hv2 U, hp2]
    unfold deg0
    rw [cr_congr_left e1, cr_congr_right e2, L57C3.cr_F]
  · intro k β c hk1 hk2 hβ hc
    obtain ⟨hv1, hp1⟩ := Inv_spec hM (ap_neg (M := M) hk1 hk2)
    obtain ⟨hv2, hp2⟩ := Inv_spec hM hβ
    have e1 : L57C3.ObjEq (2 * M) (L57C3.init M k) (Inv M (- asimp M k)) := by
      apply Phi_inj hM (Reach.init k hk1 hk2) _ hv1
      rw [hp1, Phi_init hM k hk1 hk2]
    unfold deg0
    rw [← cr_congr_left e1, ← init_self hM k hk1 hk2]
    have hl : lin M (fun j => L57C3.b M j (Inv M β)) = lin M c := by
      have : Phi M (Inv M β) = lin M c := hp2.trans hc
      exact this
    rw [lin_inj hM hl k hk1 hk2]

/-- Uniqueness: every degree equals the crossing number of the model. -/
lemma deg_cr {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) {g : L57C3.Obj} (hr : Reach M g) :
    ∀ g' : L57C3.Obj, L57C3.Valid (2 * M) g' → d (Phi M g) (Phi M g') = L57C3.cr (2 * M) g g' := by
  induction hr with
  | init k hk1 hk2 =>
    intro g' hg'
    rw [Phi_init hM k hk1 hk2, hd.2 k (Phi M g') (fun j => L57C3.b M j g') hk1 hk2 (Phi_AP hM g' hg') rfl,
      init_self hM k hk1 hk2]
  | refl U g hg ih =>
    intro g' hg'
    have hv := reach_valid hM hg
    have e1 : Phi M g' = tau M U (Phi M (L57C3.F U g')) := by
      rw [← Phi_F' hM _ (valid_F U hg') U, L57C3.FF]
    rw [e1, Phi_F' hM g hv U, hd.1 U _ _ (Phi_AP hM g hv) (Phi_AP hM _ (valid_F U hg')),
      ih _ (valid_F U hg'), ← L57C3.cr_F (2 * M) U, L57C3.FF]

lemma deg_eq {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) {α β : Vec} (hα : α ∈ AP M)
    (hβ : β ∈ AP M) : d α β = L57C3.cr (2 * M) (Inv M α) (Inv M β) := by
  obtain ⟨hv1, hp1⟩ := Inv_spec hM hα
  obtain ⟨hv2, hp2⟩ := Inv_spec hM hβ
  have := deg_cr hM hd (reach_all hM _ hv1) _ hv2
  rwa [hp1, hp2] at this

/-- Every degree, evaluated on images of objects. -/
lemma deg_Phi {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) {g g' : L57C3.Obj}
    (hg : L57C3.Valid (2 * M) g) (hg' : L57C3.Valid (2 * M) g') :
    d (Phi M g) (Phi M g') = L57C3.cr (2 * M) g g' := deg_cr hM hd (reach_all hM g hg) g' hg'

end Model

end

namespace DnCox

open DnKit hiding dot
open DnKit.SPerm _root_.DnCox
open scoped BigOperators

/--  For every `n ≥ 4`:
(a) each `s_i` acts on `R^n` as the orthogonal reflection in `a_i`;
(b) the Gram matrix of the `a_i` is twice the canonical form of the D_n Coxeter matrix: `<a_i, a_j> = -2 cos (π / m_ij)`;
(c, d) every Coxeter system `cs` whose matrix is of type D_n is isomorphic to `W(D_n)` by an isomorphism `ρ` with
`ρ(cs.simple i) = s_i`, and `Φ` intertwines the geometric representation with the coordinate action: `Φ(σ(w) v) = ρ(w) Φ(v)`;
(e) `W(D_n)` with the generators `s_i` is a Coxeter system with the D_n matrix. -/
def DNCOX : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (∀ (i : Fin n) (x : Fin n → ℝ), act (s i) x = x - dot (aR i) x • aR i) ∧
    (∀ i j : Fin n, dot (aR i) (aR j) = 2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ))) ∧
    (∀ (W : Type) [Group W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsTypeD n M →
      ∃ ρ : W ≃* WD n, (∀ i : Fin n, ((ρ (cs.simple i) : WD n) : SPerm n) = s i) ∧
        ∀ (w : W) (v : Fin n →₀ ℝ),
          Phi (F8.CoxeterSystem.geometricRepresentation cs w v) = act ((ρ w : WD n) : SPerm n) (Phi v)) ∧
    (∃ csD : CoxeterSystem (coxD n) (WD n), ∀ i : Fin n, ((csD.simple i : WD n) : SPerm n) = s i)

end DnCox

namespace DnCox

open DnKit hiding dot
open DnKit.SPerm _root_.DnCox
open scoped BigOperators

variable {n : ℕ}

lemma dot_eR_left (p : Fin n) (y : Fin n → ℝ) : dot (eR p) y = y p := by
  simp [dot, eR, Pi.single_apply]

lemma dot_sub_left (x x' y : Fin n → ℝ) : dot (x - x') y = dot x y - dot x' y := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_add_left (x x' y : Fin n → ℝ) : dot (x + x') y = dot x y + dot x' y := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_comm (x y : Fin n → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_sum_left (v : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (y : Fin n → ℝ) :
    dot (∑ j, v j • a j) y = ∑ j, v j * dot (a j) y := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

/-! ### The map Φ -/

lemma Phi_single (i : Fin n) (c : ℝ) : Phi (Finsupp.single i c) = c • aR i := by
  simp [Phi, Finsupp.linearCombination_single]

lemma Phi_eq_sum (v : Fin n →₀ ℝ) : Phi v = ∑ j, v j • aR j := by
  rw [Phi, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro j; simp

/-! ### (a) the simple reflections are the reflections in the a_i -/

lemma act_tr_left (a b : Fin n) (x : Fin n → ℝ) : act (tr a b) x a = x b := by
  simp [act, tr]

lemma act_tr_right (a b : Fin n) (x : Fin n → ℝ) : act (tr a b) x b = x a := by
  simp [act, tr]

lemma act_tr_other (a b j : Fin n) (h1 : j ≠ a) (h2 : j ≠ b) (x : Fin n → ℝ) : act (tr a b) x j = x j := by
  simp [act, tr, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma act_fk_left (a b : Fin n) (x : Fin n → ℝ) : act (fk a b) x a = -x b := by
  simp [act, fk]

lemma act_fk_right (a b : Fin n) (x : Fin n → ℝ) : act (fk a b) x b = -x a := by
  simp [act, fk]

lemma act_fk_other (a b j : Fin n) (h1 : j ≠ a) (h2 : j ≠ b) (x : Fin n → ℝ) : act (fk a b) x j = x j := by
  simp [act, fk, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

theorem act_s (hn : 2 ≤ n) (i : Fin n) (x : Fin n → ℝ) : act (s i) x = x - dot (aR i) x • aR i := by
  funext j
  by_cases h : i.val + 1 < n
  · have hs : s i = tr i ⟨i.val + 1, h⟩ := by simp [s, h]
    have ha : aR i = eR i - eR ⟨i.val + 1, h⟩ := by simp [aR, h]
    have hne : i ≠ ⟨i.val + 1, h⟩ := by intro e; have : i.val = i.val + 1 := congrArg Fin.val e; omega
    rw [hs, ha, dot_sub_left, dot_eR_left, dot_eR_left]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eR, Pi.single_apply]
    by_cases h1 : j = i
    · subst h1; rw [act_tr_left]; simp [hne]
    · by_cases h2 : j = ⟨i.val + 1, h⟩
      · subst h2; rw [act_tr_right]; simp [Ne.symm hne]
      · rw [act_tr_other _ _ _ h1 h2]; simp [h1, h2]
  · have hp : n - 2 < n := by have := i.isLt; omega
    have hq : n - 1 < n := by have := i.isLt; omega
    have hs : s i = fk ⟨n - 2, hp⟩ ⟨n - 1, hq⟩ := by simp [s, h]
    have ha : aR i = eR ⟨n - 2, hp⟩ + eR ⟨n - 1, hq⟩ := by simp [aR, h]
    have hne : (⟨n - 2, hp⟩ : Fin n) ≠ ⟨n - 1, hq⟩ := by
      intro e; have : n - 2 = n - 1 := congrArg Fin.val e; omega
    rw [hs, ha, dot_add_left, dot_eR_left, dot_eR_left]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, eR, Pi.single_apply]
    by_cases h1 : j = ⟨n - 2, hp⟩
    · subst h1; rw [act_fk_left]; simp [hne]
    · by_cases h2 : j = ⟨n - 1, hq⟩
      · subst h2; rw [act_fk_right]; simp [Ne.symm hne]
      · rw [act_fk_other _ _ _ h1 h2]; simp [h1, h2]

/-! ### (b) the Gram table -/

theorem gram (hn : 2 ≤ n) (i j : Fin n) : dot (aR i) (aR j) = if i = j then 2 else if adj n i j then -1 else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + 1 < n
  · have ha : aR i = eR i - eR ⟨i.val + 1, h⟩ := by simp [aR, h]
    rw [ha, dot_sub_left, dot_eR_left, dot_eR_left]
    by_cases h' : j.val + 1 < n
    · have hb : aR j = eR j - eR ⟨j.val + 1, h'⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · have hb : aR j = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num
  · have ha : aR i = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h]
    rw [ha, dot_add_left, dot_eR_left, dot_eR_left]
    by_cases h' : j.val + 1 < n
    · have hb : aR j = eR j - eR ⟨j.val + 1, h'⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · have hb : aR j = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h']
      rw [hb]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, adj]
      split_ifs <;> first | (exfalso; omega) | norm_num

theorem cosval (i j : Fin n) :
    2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ)) = if i = j then 2 else if adj n i j then -1 else 0 := by
  simp only [dM, Matrix.of_apply]
  split_ifs <;> simp [Real.cos_pi_div_two, Real.cos_pi_div_three] <;> norm_num

theorem gram_cos (hn : 2 ≤ n) (i j : Fin n) : dot (aR i) (aR j) = 2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ)) := by
  rw [gram hn, cosval]

theorem gram_symm (hn : 2 ≤ n) (i j : Fin n) : dot (aR j) (aR i) = 2 * -Real.cos (Real.pi / ((dM n i j : ℕ) : ℝ)) := by
  rw [dot_comm, gram_cos hn]

/-! ### Type D matrices -/

theorem isTypeD_eq (hn : 4 ≤ n) (M : CoxeterMatrix (Fin n)) (hM : IsTypeD n M) (i j : Fin n) : M i j = dM n i j := by
  rw [hM i j]
  simp only [dM, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  have e2 : edgeD n i j ↔ adj n i j := by
    unfold edgeD adj; constructor <;> intro h <;> omega
  by_cases h1 : i = j
  · subst h1; simp
  · have h1' : (i : ℕ) ≠ j := fun e => h1 (Fin.ext e)
    by_cases h2 : adj n i j
    · rw [if_neg h1', if_pos (e2.mpr h2), if_neg h1, if_pos h2]
    · rw [if_neg h1', if_neg (fun e => h2 (e2.mp e)), if_neg h1, if_neg h2]

/-! ### (c) the homomorphism and the intertwining -/

theorem liftableD (hn : 4 ≤ n) (M : CoxeterMatrix (Fin n)) (hM : ∀ i j, M i j = dM n i j) :
    M.IsLiftable (sD (n := n) (by omega)) := fun i j => by
  have h : (s i * s j) ^ (M i j) = 1 := by rw [hM i j]; exact s_rel (by omega) i j
  apply Subtype.ext
  simpa [sD] using h

variable {W : Type} [Group W]

/-- The homomorphism `ρ : W → W(D_n)`, `cs.simple i ↦ s_i`. -/
noncomputable def rhoD (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j) :
    W →* WD n :=
  cs.lift ⟨sD (by omega), liftableD hn M hM⟩

theorem rhoD_simple (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j)
    (i : Fin n) : rhoD hn cs hM (cs.simple i) = sD (by omega) i :=
  cs.lift_apply_simple (liftableD hn M hM) i

lemma form_single_apply (M : CoxeterMatrix (Fin n)) (i : Fin n) (v : Fin n →₀ ℝ) :
    F8.CoxeterMatrix.geometricForm M (Finsupp.single i 1) v = ∑ j, v j * -Real.cos (Real.pi / M i j) := by
  simp only [F8.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · simp [smul_eq_mul]
  · intro j; simp

lemma geomRefl_apply (M : CoxeterMatrix (Fin n)) (i : Fin n) (v : Fin n →₀ ℝ) :
    F8.CoxeterMatrix.geometricReflection M i v =
      v - (2 * F8.CoxeterMatrix.geometricForm M (Finsupp.single i 1) v) • Finsupp.single i 1 := by
  simp only [F8.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_eq_mul]

theorem intertwine (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j)
    (w : W) : ∀ v : Fin n →₀ ℝ,
      Phi (F8.CoxeterSystem.geometricRepresentation cs w v) = act ((rhoD hn cs hM w : WD n) : SPerm n) (Phi v) := by
  induction w using cs.simple_induction with
  | simple i =>
    intro v
    have hs : F8.CoxeterSystem.geometricRepresentation cs (cs.simple i) = F8.CoxeterMatrix.geometricReflection M i :=
      cs.lift_apply_simple (F8.CoxeterMatrix.isLiftable_geometricReflection M) i
    rw [hs, geomRefl_apply, rhoD_simple]
    show _ = act (s i) (Phi v)
    rw [act_s (by omega), map_sub, map_smul, Phi_single, one_smul]
    congr 2
    rw [dot_comm, Phi_eq_sum, dot_sum_left, form_single_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [gram_symm (by omega), ← hM i j]
    ring
  | one =>
    intro v
    simp [act_one]
  | mul w w' hw hw' =>
    intro v
    rw [map_mul, Module.End.mul_apply, hw, hw', map_mul, Subgroup.coe_mul, act_mul]

/-! ### (d) bijectivity -/

/-- The weight vector `ρ_k = n - 1 - k`; `<a_i, ρ> = 1` for every node. -/
noncomputable def rhoV (n : ℕ) : Fin n → ℝ := fun k => (n : ℝ) - 1 - (k.val : ℝ)

theorem dot_aR_rhoV (hn : 4 ≤ n) (i : Fin n) : dot (aR i) (rhoV n) = 1 := by
  by_cases h : i.val + 1 < n
  · have ha : aR i = eR i - eR ⟨i.val + 1, h⟩ := by simp [aR, h]
    rw [ha, dot_sub_left, dot_eR_left, dot_eR_left]
    simp only [rhoV]
    push_cast
    ring
  · have hi := i.isLt
    have ha : aR i = eR ⟨n - 2, by omega⟩ + eR ⟨n - 1, by omega⟩ := by simp [aR, h]
    rw [ha, dot_add_left, dot_eR_left, dot_eR_left]
    simp only [rhoV]
    have e1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have e2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [e1, e2]
    ring

theorem dot_Phi_rhoV (hn : 4 ≤ n) (v : Fin n →₀ ℝ) : dot (Phi v) (rhoV n) = ∑ j, v j := by
  rw [Phi_eq_sum, dot_sum_left]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dot_aR_rhoV hn, mul_one]

theorem rhoD_injective (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j) :
    Function.Injective (rhoD hn cs hM) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have hneg := F8.nonpos_of_length_gt cs w i hi
  have key := intertwine hn cs hM w (F8.simpleRoot i)
  rw [hw] at key
  have key' : Phi (F8.CoxeterSystem.geometricRepresentation cs w (F8.simpleRoot i)) = aR i := by
    rw [key]
    simp [act_one, F8.simpleRoot, Phi_single]
  have h1 : dot (Phi (F8.CoxeterSystem.geometricRepresentation cs w (F8.simpleRoot i))) (rhoV n) = dot (aR i) (rhoV n) := by
    rw [key']
  rw [dot_Phi_rhoV hn, dot_aR_rhoV hn] at h1
  have h2 : ∑ j, (F8.CoxeterSystem.geometricRepresentation cs w (F8.simpleRoot i)) j ≤ 0 :=
    Finset.sum_nonpos (fun j _ => hneg j)
  linarith

lemma rhoD_wordProd (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j)
    (l : List (Fin n)) : ((rhoD hn cs hM (cs.wordProd l) : WD n) : SPerm n) = DnKit.wordProd l := by
  induction l with
  | nil => simp [DnKit.wordProd]
  | cons i l ih =>
    rw [cs.wordProd_cons, map_mul, Subgroup.coe_mul, ih, rhoD_simple]
    simp [DnKit.wordProd, sD]

theorem rhoD_surjective (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W) (hM : ∀ i j, M i j = dM n i j) :
    Function.Surjective (rhoD hn cs hM) := by
  intro w
  obtain ⟨l, -, hl⟩ := (length_eq n (by omega) w.1 w.2).1
  refine ⟨cs.wordProd l, Subtype.ext ?_⟩
  rw [rhoD_wordProd, hl]

theorem unitProof_DNCOX : DNCOX := by
  intro n hn
  refine ⟨fun i x => act_s (by omega) i x, fun i j => gram_cos (by omega) i j, ?_, ?_⟩
  · intro W _ M cs hT
    have hM := isTypeD_eq hn M hT
    refine ⟨MulEquiv.ofBijective (rhoD hn cs hM) ⟨rhoD_injective hn cs hM, rhoD_surjective hn cs hM⟩, ?_, ?_⟩
    · intro i
      show ((rhoD hn cs hM (cs.simple i) : WD n) : SPerm n) = s i
      rw [rhoD_simple]; rfl
    · intro w v
      exact intertwine hn cs hM w v
  · have hM : ∀ i j, (coxD n) i j = dM n i j := fun _ _ => rfl
    let E := MulEquiv.ofBijective (rhoD hn (coxD n).toCoxeterSystem hM)
      ⟨rhoD_injective hn _ hM, rhoD_surjective hn _ hM⟩
    refine ⟨⟨E.symm⟩, fun i => ?_⟩
    have h := rhoD_simple hn (coxD n).toCoxeterSystem hM i
    show ((E.symm.symm (PresentedGroup.of i) : WD n) : SPerm n) = s i
    rw [MulEquiv.symm_symm]
    show ((rhoD hn (coxD n).toCoxeterSystem hM ((coxD n).toCoxeterSystem.simple i) : WD n) : SPerm n) = s i
    rw [h]; rfl

end DnCox

namespace DnCox

open DnKit hiding dot
open DnKit.SPerm _root_.DnCox

/--  For every `n ≥ 4`: (i) the end swap `δ` preserves the D_n Coxeter matrix; (ii) on the coordinates it is the
sign change of the last coordinate: `Φ(δ v) = N Φ(v)`. -/
def DNSWAP : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n),
    (∀ i j : Fin n, dM n (endSwap n (by omega) i) (endSwap n (by omega) j) = dM n i j) ∧
    ∀ v : Fin n →₀ ℝ, Phi (dGeom n (by omega) v) = act (negLast n) (Phi v)

end DnCox

namespace DnCox

open DnKit hiding dot
open DnKit.SPerm _root_.DnCox

variable {n : ℕ}

lemma negLast_apply (x : Fin n → ℝ) (k : Fin n) : act (negLast n) x k = (if k.val + 1 = n then -1 else 1) * x k := by
  have h1 : (Equiv.symm (1 : Equiv.Perm (Fin n))) k = k := rfl
  simp [act, negLast, h1]

lemma act_add_R (w : SPerm n) (x y : Fin n → ℝ) : act w (x + y) = act w x + act w y := by
  funext j; simp [act, mul_add]

lemma act_smul_R (w : SPerm n) (c : ℝ) (x : Fin n → ℝ) : act w (c • x) = c • act w x := by
  funext j; simp only [act, Pi.smul_apply, smul_eq_mul]; ring

lemma act_zero_R (w : SPerm n) : act w (0 : Fin n → ℝ) = 0 := by
  funext j; simp [act]

lemma aR_chain (i : Fin n) (h : i.val + 1 < n) : aR i = eR i - eR ⟨i.val + 1, h⟩ := by simp [aR, h]

lemma aR_fork (i : Fin n) (h : ¬ i.val + 1 < n) :
    aR i = eR ⟨n - 2, by have := i.isLt; omega⟩ + eR ⟨n - 1, by have := i.isLt; omega⟩ := by simp [aR, h]

lemma endSwap_val (hn : 2 ≤ n) (i : Fin n) :
    (endSwap n hn i).val = if i.val = n - 2 then n - 1 else if i.val = n - 1 then n - 2 else i.val := by
  simp only [endSwap, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all

lemma adj_endSwap (hn : 4 ≤ n) (i j : Fin n) :
    adj n (endSwap n (by omega) i) (endSwap n (by omega) j) ↔ adj n i j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold adj
  rw [endSwap_val, endSwap_val]
  split_ifs <;> constructor <;> intro h <;> omega

theorem dM_endSwap (hn : 4 ≤ n) (i j : Fin n) :
    dM n (endSwap n (by omega) i) (endSwap n (by omega) j) = dM n i j := by
  simp only [dM, Matrix.of_apply, (endSwap n (by omega)).apply_eq_iff_eq, adj_endSwap hn]

theorem negLast_aR (hn : 4 ≤ n) (i : Fin n) : act (negLast n) (aR i) = aR (endSwap n (by omega) i) := by
  have hi := i.isLt
  have hp : n - 2 < n := by omega
  have hq : n - 1 < n := by omega
  by_cases hA : i.val + 2 < n
  · have hδ : endSwap n (by omega) i = i := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e; have : i.val = n - 2 := congrArg Fin.val e; omega
      · intro e; have : i.val = n - 1 := congrArg Fin.val e; omega
    rw [hδ, aR_chain i (by omega)]
    funext k
    rw [negLast_apply]
    simp only [Pi.sub_apply, eR, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    have hk := k.isLt
    split_ifs <;> first | (exfalso; omega) | norm_num
  · by_cases hB : i.val = n - 2
    · have hiE : i = ⟨n - 2, hp⟩ := Fin.ext hB
      subst hiE
      have hδ : endSwap n (by omega) ⟨n - 2, hp⟩ = ⟨n - 1, hq⟩ := by rw [endSwap, Equiv.swap_apply_left]
      rw [hδ, aR_fork ⟨n - 1, hq⟩ (by show ¬ (n - 1 + 1 < n); omega), aR_chain ⟨n - 2, hp⟩ (show n - 2 + 1 < n by omega)]
      funext k
      rw [negLast_apply]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
      have hk := k.isLt
      split_ifs <;> first | (exfalso; omega) | norm_num
    · have hC : i.val = n - 1 := by omega
      have hiE : i = ⟨n - 1, hq⟩ := Fin.ext hC
      subst hiE
      have hδ : endSwap n (by omega) ⟨n - 1, hq⟩ = ⟨n - 2, hp⟩ := by rw [endSwap, Equiv.swap_apply_right]
      rw [hδ, aR_chain ⟨n - 2, hp⟩ (show n - 2 + 1 < n by omega), aR_fork ⟨n - 1, hq⟩ (by show ¬ (n - 1 + 1 < n); omega)]
      funext k
      rw [negLast_apply]
      simp only [Pi.sub_apply, Pi.add_apply, eR, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
      have hk := k.isLt
      split_ifs <;> first | (exfalso; omega) | norm_num

theorem Phi_dGeom (hn : 4 ≤ n) (v : Fin n →₀ ℝ) : Phi (dGeom n (by omega) v) = act (negLast n) (Phi v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [act_zero_R]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, act_add_R]
  | single i c =>
    simp only [dGeom, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Phi, Finsupp.linearCombination_single]
    rw [act_smul_R, negLast_aR hn]

theorem unitProof_DNSWAP : DNSWAP := by
  intro n hn
  exact ⟨fun i j => dM_endSwap hn i j, fun v => Phi_dGeom hn v⟩

end DnCox

noncomputable section

open Classical F16 F18 L57C1
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def axis {n : ℕ} (i : Fin n) : ℤ := (i.val : ℤ) + 1

lemma axis_bounds {n : ℕ} (i : Fin n) : 1 ≤ axis i ∧ axis i ≤ n := by
  have := i.isLt
  unfold axis
  omega

lemma axis_inj {n : ℕ} : Function.Injective (@axis n) := by
  intro i j h
  apply Fin.ext
  unfold axis at h
  omega

lemma exists_axis {n : ℕ} {k : ℤ} (h₁ : 1 ≤ k) (h₂ : k ≤ n) :
    ∃ i : Fin n, axis i = k := by
  exact ⟨⟨(k-1).toNat, by omega⟩, by unfold axis; simp; omega⟩

lemma sum_axes {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℤ → A) :
    ∑ i : Fin n, f (axis i) = ∑ k ∈ Finset.Icc 1 (n : ℤ), f k := by
  apply Finset.sum_bij (fun i _ => axis i)
  · exact fun i _ => Finset.mem_Icc.mpr (axis_bounds i)
  · exact fun _ _ _ _ h => axis_inj h
  · intro k hk
    obtain ⟨i, hi⟩ := exists_axis (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intros; rfl

def rootsR {n : ℕ} (a : Vec) : Fin n → ℝ := fun i => (a (axis i) : ℝ)
def pointsR {n : ℕ} (y : L57K.QVec) : Fin n → ℝ := fun i => (y (axis i) : ℝ)

lemma rootsR_asimp {M : ℕ} (i : Fin (2*M)) :
    rootsR (asimp M (axis i)) = DnCox.aR i := by
  funext j
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + 1 < 2*M
  · rw [DnCox.aR_chain _ h]
    simp only [rootsR, Model.asimp_apply, axis, DnCox.eR, Pi.single_apply, Pi.sub_apply,
      Fin.ext_iff, Fin.val_mk]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [DnCox.aR_fork _ h]
    simp only [rootsR, Model.asimp_apply, axis, DnCox.eR, Pi.single_apply, Pi.add_apply,
      Fin.ext_iff, Fin.val_mk]
    split_ifs <;> first | (exfalso; omega) | norm_num

def coord {B : Type} {n : ℕ} (e : B ≃ Fin n) : (B →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Finsupp.linearCombination ℝ (fun i => DnCox.aR (e i))

def coeffFrame {B : Type} [Fintype B] {n : ℕ} (e : B ≃ Fin n) (c : ℤ → ℤ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i => (c (axis (e i)) : ℝ))

@[simp] lemma coeffFrame_apply {B : Type} [Fintype B] {n : ℕ} (e : B ≃ Fin n) (c : ℤ → ℤ) (i : B) :
    coeffFrame e c i = c (axis (e i)) := rfl

lemma coord_sum {B : Type} [Fintype B] {n : ℕ} (e : B ≃ Fin n) (v : B →₀ ℝ) :
    coord e v = ∑ i, v i • DnCox.aR (e i) := by
  unfold coord
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro i; simp

lemma coord_coeffFrame {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (c : ℤ → ℤ) :
    coord e (coeffFrame e c) = rootsR (Model.lin M c) := by
  rw [coord_sum]
  simp only [coeffFrame_apply, ← rootsR_asimp]
  rw [Equiv.sum_comp e (fun i => (c (axis i) : ℝ) • rootsR (asimp M (axis i))),
    sum_axes (2*M) (fun k => (c k : ℝ) • rootsR (asimp M k))]
  funext i
  simp [rootsR, Model.lin, Finset.sum_apply, mul_comm]

lemma typeD_reindex {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) :
    DnCox.IsTypeD (2*M) (Q.M.reindex e) := by
  intro i j
  rw [CoxeterMatrix.reindex_apply]
  by_cases hij : i = j
  · subst j; simp
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
  have K := H.1 (e.symm i) (e.symm j)
  simp only [e.apply_symm_apply] at K
  simp only [hv, if_false]
  have hed : SMBRID.dnEdge (2*M) i j ↔ DnCox.edgeD (2*M) i j := by
    unfold SMBRID.dnEdge DnCox.edgeD
    omega
  split_ifs with h
  · exact K.1 hne (hed.mpr h)
  · exact K.2 hne (fun z => h (hed.mp z))

lemma matrix_dM {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i j : Q.B) :
    Q.M i j = DnKit.dM (2*M) (e i) (e j) := by
  simpa only [CoxeterMatrix.reindex_apply, e.symm_apply_apply] using
    DnCox.isTypeD_eq (by omega) _ (typeD_reindex hM H) (e i) (e j)

lemma coord_form {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i : Q.B) (v : Q.B →₀ ℝ) :
    DnCox.dot (coord e v) (DnCox.aR (e i)) =
      2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v := by
  have form : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v =
      ∑ j, v j * -Real.cos (Real.pi / Q.M i j) := by
    simp only [F16.simpleRoot, F16.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp [smul_eq_mul]
    · intro j; simp
  rw [form, Finset.mul_sum, coord_sum, DnCox.dot]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [matrix_dM hM H i j, mul_left_comm, ← DnCox.gram_symm (by omega)]
  unfold DnCox.dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _; ring

lemma group_coordinates {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) :
    ∃ ρ : Q.G ≃* DnKit.WD (2*M),
      (∀ i, ((ρ (Q.cs.simple i)).val) = DnKit.s (e i)) ∧
      ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
        DnKit.SPerm.act (ρ w).val (coord e v) := by
  obtain ⟨ρ, hs, -⟩ := (DnCox.unitProof_DNCOX (2*M) (by omega)).2.2.1 Q.G _ (Q.cs.reindex e)
    (typeD_reindex hM H)
  have hs' : ∀ i, (ρ (Q.cs.simple i)).val = DnKit.s (e i) := by
    intro i
    simpa only [CoxeterSystem.reindex_simple, e.symm_apply_apply] using hs (e i)
  refine ⟨ρ, hs', ?_⟩
  intro w
  induction w using Q.cs.simple_induction with
  | one => intro v; simp [DnKit.SPerm.act_one]
  | mul a b ha hb =>
    intro v
    rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, Subgroup.coe_mul, DnKit.SPerm.act_mul]
  | simple i =>
    intro v
    rw [F16.Glue.geometricRepresentation_simple_apply, hs', DnCox.act_s (by omega),
      map_sub, map_smul, DnCox.dot_comm, coord_form hM H]
    simp [coord, F16.simpleRoot]

lemma simple_pairing {M : ℕ} (i : Fin (2*M)) (v : Vec) :
    DnCox.dot (rootsR v) (DnCox.aR i) = (dot M v (asimp M (axis i)) : ℝ) := by
  rw [← rootsR_asimp, DnCox.dot, dot]
  simp only [rootsR]
  rw [sum_axes (2*M) (fun k => (v k : ℝ) * (asimp M (axis i) k : ℝ))]
  push_cast
  rfl

lemma prod_component (Q : CoxFactor) (b : Bool) (v : Q.B →₀ ℝ) (i : Q.B) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod b) v i =
      v i - (if Q.chi.colour i = b then 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v else 0) := by
  rw [F44.Bridge.prod_apply]
  simp [F16.simpleRoot, Finsupp.single_apply, mul_ite]

lemma colour_iff {M : ℕ} {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
    (H : SMBRID.IsDnSwap M Q δ e) (U : Bool) (i : Q.B) :
    Q.chi.colour i = !U ↔ InU M U (axis (e i)) := by
  have h := H.2.1 i
  have ⟨h1, h2⟩ := axis_bounds (e i)
  have hb : axis (e i) ≤ 2 * (M : ℤ) := by exact_mod_cast h2
  cases U <;> cases hc : Q.chi.colour i <;> simp_all [InU, axis]

lemma frame_prod {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (U : Bool) (c : ℤ → ℤ) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!U)) (coeffFrame e c) =
      coeffFrame e (Model.upd M U (2 * M) c) := by
  ext i
  have ⟨h1, h2⟩ := axis_bounds (e i)
  have h2' : axis (e i) ≤ 2 * (M : ℤ) := by exact_mod_cast h2
  rw [prod_component, ← coord_form hM H, coord_coeffFrame, simple_pairing, Model.dot_lin _ (by exact_mod_cast hM) _ _ h1 h2']
  simp only [coeffFrame_apply, Model.upd, h1, h2', true_and]
  rw [← colour_iff H]
  split_ifs <;> push_cast <;> ring

def coeff (M : ℤ) (a : Vec) (k : ℤ) : ℤ := L57C3.b M k (Model.Inv M a)

lemma lin_coeff {M : ℤ} (hM : 2 ≤ M) {a : Vec} (ha : a ∈ AP M) : Model.lin M (coeff M a) = a :=
  (Model.Inv_spec hM ha).2

def label {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (a : Vec) : B →₀ ℝ :=
  coeffFrame e (coeff M a)

lemma label_lin {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) (c : ℤ → ℤ)
    (hc : Model.lin M c ∈ AP M) : label e (Model.lin M c) = coeffFrame e c := by
  ext i
  apply congrArg Int.cast
  apply Model.lin_inj (by exact_mod_cast hM) (lin_coeff (by exact_mod_cast hM) hc) _ (axis_bounds _).1
  exact_mod_cast (axis_bounds (e i)).2

lemma label_inj {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) :
    Set.InjOn (label e) (AP M) := by
  intro a ha b hb h
  rw [← lin_coeff (by exact_mod_cast hM) ha, ← lin_coeff (by exact_mod_cast hM) hb]
  apply Model.lin_congr
  intro k hk1 hk2
  obtain ⟨i, rfl⟩ := exists_axis (n := 2*M) hk1 (by exact_mod_cast hk2)
  have he := DFunLike.congr_fun h (e.symm i)
  change ((coeff M a (axis (e (e.symm i))) : ℝ)) = (coeff M b (axis (e (e.symm i))) : ℝ) at he
  rw [e.apply_symm_apply] at he
  exact_mod_cast he

lemma label_neg {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) (i : B) :
    label e (-asimp M (axis (e i))) = -simpleRoot i := by
  have hk := axis_bounds (e i)
  have hk' : axis (e i) ≤ 2*(M : ℤ) := by exact_mod_cast hk.2
  have E := Model.lin_neg_simple M _ hk.1 hk'
  have L := label_lin hM e _ (E.symm ▸ Model.ap_neg hk.1 hk')
  rw [E] at L
  rw [L]
  ext j
  simp [F16.simpleRoot, Finsupp.single_apply, Function.Injective.eq_iff axis_inj, eq_comm]
  split_ifs <;> norm_num

lemma label_tau {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (U : Bool) {a : Vec} (ha : a ∈ AP M) :
    label e (tau M U a) = F20.tauC (F44.Bridge.to20 Q.chi) (!U) (label e a) := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  have hf : (∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * (M : ℤ) ∧ ¬InU M U k ∧ a = -asimp M k) ↔
      ∃ i : Q.B, Q.chi.colour i ≠ !U ∧ label e a = -simpleRoot i := by
    constructor
    · rintro ⟨k,hk1,hk2,hcol,rfl⟩
      obtain ⟨j,hj⟩ := exists_axis (n := 2*M) hk1 (by exact_mod_cast hk2)
      refine ⟨e.symm j, fun he => hcol ?_, ?_⟩
      · simpa [hj] using (colour_iff H U (e.symm j)).mp he
      · simpa [hj] using label_neg hM e (e.symm j)
    · rintro ⟨i,hcol,he⟩
      have hk := axis_bounds (e i)
      have hk' : axis (e i) ≤ 2*(M : ℤ) := by exact_mod_cast hk.2
      exact ⟨_, hk.1, hk', fun hc => hcol ((colour_iff H U i).mpr hc),
        label_inj hM e ha (Model.ap_neg hk.1 hk') (he.trans (label_neg hM e i).symm)⟩
  let c := coeff M a
  have hc : Model.lin M c = a := lin_coeff hm ha
  have ht := Model.tau_AP hm U ha
  unfold tau at ht ⊢
  unfold F20.tauC
  by_cases h : ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 * (M : ℤ) ∧ ¬InU M U k ∧ a = -asimp M k
  · rw [if_pos h]
    split
    · rfl
    · rename_i hh; exact (hh (hf.mp h)).elim
  · rw [if_neg h] at ht
    rw [if_neg h]
    split
    · rename_i hh; exact (h (hf.mpr hh)).elim
    rename_i hh
    rw [← hc, Model.prodRef_lin _ hm] at ht
    rw [← hc, Model.prodRef_lin _ hm, label_lin hM e _ ht, label_lin hM e _ (hc.symm ▸ ha)]
    exact (frame_prod hM H U c).symm

lemma label_mem {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    label e a ∈ aPos Q.cs := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g,hg,rfl⟩ := Model.Phi_surj hm ha
  have hr := Model.reach_all hm g hg
  clear hg ha
  induction hr with
  | init k h1 h2 =>
    obtain ⟨j,hj⟩ := exists_axis (n := 2*M) h1 (by exact_mod_cast h2)
    have hk : axis (e (e.symm j)) = k := by simp [hj]
    rw [Model.Phi_init hm k h1 h2, ← hk, label_neg hM e]
    exact (F44.Bridge.mem_aPos Q.cs _).mpr (Or.inr ⟨_,rfl⟩)
  | refl U g hr ih =>
    have hg := Model.reach_valid hm hr
    rw [Model.Phi_F' hm g hg, label_tau hM H _ (Model.Phi_AP hm g hg)]
    exact (F20.tau_aPos Q.cs (F44.Bridge.to20 Q.chi) (F32.Glue.hsc20 Q.cs)).1 _ _ ih

lemma label_surj {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    ∃ a ∈ AP (M : ℤ), label e a = x := by
  obtain ⟨i,j,_,_,rfl⟩ := F44.OptApi.l1_walk_cover Q.cs Q.irr Q.chi x hx
  suffices ∀ k : ℕ, ∃ a ∈ AP (M : ℤ), label e a = F20.qWalk (F44.Bridge.to20 Q.chi) i k from this _
  intro k
  induction k with
  | zero =>
    have hk := axis_bounds (e i)
    exact ⟨_, Model.ap_neg hk.1 (by exact_mod_cast hk.2), label_neg hM e i⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := ih
    let b := if k % 2 = 0 then Q.chi.colour i else !Q.chi.colour i
    exact ⟨_, Model.tau_AP (by exact_mod_cast hM) (!b) ha, by
      rw [label_tau hM H _ ha, Bool.not_not, h]; rfl⟩

def rot (M : ℤ) := tau M false ∘ tau M true

lemma label_rot {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) (k : ℕ) :
    (rot M)^[k] a ∈ AP M ∧ label e ((rot M)^[k] a) = (Rphi Q.chi)^[k] (label e a) := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  induction k with
  | zero => exact ⟨ha,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hw := Model.tau_AP hm true ih.1
    refine ⟨Model.tau_AP hm false hw, ?_⟩
    change label e (tau M false (tau M true _)) = _
    rw [label_tau hM H _ hw, label_tau hM H _ ih.1, ih.2]
    exact ((F20.tau_eq Q.cs (F44.Bridge.to20 Q.chi)).2.1 _).symm

lemma degree_rot {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d)
    {a b : Vec} (ha : a ∈ AP M) (hb : b ∈ AP M) (k : ℕ) :
    d ((rot M)^[k] a) ((rot M)^[k] b) = d a b := by
  have hm : Set.MapsTo (rot M) (AP M) (AP M) := fun _ h => Model.tau_AP hM false (Model.tau_AP hM true h)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha' := hm.iterate k ha
    have hb' := hm.iterate k hb
    exact ((hd.1 false _ _ (Model.tau_AP hM true ha') (Model.tau_AP hM true hb')).trans
      (hd.1 true _ _ ha' hb')).trans ih

lemma neg_degree_zero {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d)
    {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ 2*M) {b : Vec} (hb : b ∈ AP M) (hne : b ≠ -asimp M i) :
    d (-asimp M i) b = 0 ↔ coeff M b i = 0 := by
  have hc := lin_coeff hM hb
  rw [hd.2 i b (coeff M b) h1 h2 hb hc.symm]
  suffices 0 ≤ coeff M b i by simp [max_eq_left this]
  rcases Model.ap_coef hM hb with ⟨c,he,hpos⟩ | ⟨j,hj1,hj2,he⟩
  · rw [Model.lin_inj hM (hc.trans he) i h1 h2]; exact hpos _
  · have hij : i ≠ j := fun eq => hne (eq ▸ he)
    rw [← Model.lin_neg_simple M j hj1 hj2] at he
    rw [Model.lin_inj hM (hc.trans he) i h1 h2, if_neg hij]

lemma label_compat {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {d : Vec → Vec → ℤ}
    (hd : IsDeg M d) {a b : Vec} (ha : a ∈ AP M) (hb : b ∈ AP M) (hab : a ≠ b) :
    F16.Compat Q.chi (label e a) (label e b) ↔ d a b = 0 := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  have hla := label_mem hM H ha
  have hlb := label_mem hM H hb
  have hf := F44.Bridge.rphi_bijOn Q.cs Q.chi
  have step (k : ℕ) (i : Q.B) (h : (Rphi Q.chi)^[k] (label e a) = -simpleRoot i) :
      ((Rphi Q.chi)^[k] (label e b)) i = 0 ↔ d a b = 0 := by
    have A := label_rot hM H ha k
    have B := label_rot hM H hb k
    have hk := axis_bounds (e i)
    have h2 : axis (e i) ≤ 2 * (M : ℤ) := by exact_mod_cast hk.2
    have hA := label_inj hM e A.1 (Model.ap_neg hk.1 h2) (A.2.trans (h.trans (label_neg hM e i).symm))
    have hne : (rot M)^[k] b ≠ -asimp M (axis (e i)) := by
      intro he
      have E := congrArg (label e) (hA.trans he.symm)
      rw [A.2,B.2] at E
      exact hab (label_inj hM e ha hb ((hf.iterate k).injOn hla hlb E))
    rw [← degree_rot hm hd ha hb k, hA, neg_degree_zero hm hd hk.1 h2 B.1 hne, ← B.2]
    change ((coeff M _ _ : ℤ) : ℝ) = 0 ↔ _
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨k,i,he,hz⟩
    exact (step k i he).mp hz
  · intro hz
    let χ := F44.Bridge.to20 Q.chi
    obtain ⟨k,i,he⟩ := (F20.path_E Q.cs Q.irr χ (F32.Glue.hred20 Q.cs Q.irr χ)
      (F32.Glue.hsc20 Q.cs)).2 _ hla
    exact ⟨k,i,he,(step k i he).mpr hz⟩

lemma weight_value (M k t : ℤ) :
    L57K.omega M k t =
      if k ≤ 2*M-2 then (if 1 ≤ t ∧ t ≤ k then 1 else 0)
      else (1/2 : ℚ) * ((if 1 ≤ t ∧ t ≤ 2*M-1 then 1 else 0) +
        (if t = 2*M then (if k = 2*M-1 then -1 else 1) else 0)) := by
  have I (b : ℤ) : (∑ x ∈ Finset.Icc 1 b, L57K.eQ x) t =
      (if 1 ≤ t ∧ t ≤ b then 1 else 0) := by
    simp [Finset.sum_apply, L57K.eQ, Finset.sum_ite_eq]
  unfold L57K.omega
  split_ifs <;> simp_all [Pi.smul_apply, I, L57K.eQ] <;> norm_num

lemma dual_weight {M : ℕ} (hM : 2 ≤ M) (i j : Fin (2*M)) :
    DnCox.dot (pointsR (L57K.omega M (axis j))) (DnCox.aR i) = if j = i then 1 else 0 := by
  rw [DnCox.dot_comm]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val+1 < 2*M
  · rw [DnCox.aR_chain _ h, DnCox.dot_sub_left, DnCox.dot_eR_left, DnCox.dot_eR_left]
    simp only [pointsR, weight_value, axis, Fin.val_mk, Nat.cast_add, Nat.cast_one, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [DnCox.aR_fork _ h, DnCox.dot_add_left, DnCox.dot_eR_left, DnCox.dot_eR_left]
    simp only [pointsR, weight_value, axis, Fin.val_mk, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma dual_ext {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ}
    (h : ∀ i : Fin n, DnCox.dot x (DnCox.aR i) = DnCox.dot y (DnCox.aR i)) : x = y := by
  have adj (k : ℕ) (hk : k+1 < n) :
      x ⟨k+1,hk⟩ - y ⟨k+1,hk⟩ = x ⟨k,by omega⟩ - y ⟨k,by omega⟩ := by
    have H := h ⟨k,by omega⟩
    rw [DnCox.dot_comm x, DnCox.dot_comm y, DnCox.aR_chain _ hk, DnCox.dot_sub_left,
      DnCox.dot_sub_left] at H
    simp only [DnCox.dot_eR_left] at H
    linarith
  have c (k : ℕ) (hk : k < n) : x ⟨k,hk⟩ - y ⟨k,hk⟩ = x ⟨0,by omega⟩ - y ⟨0,by omega⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => exact (adj k hk).trans (ih (by omega))
  have H := h ⟨n-1,by omega⟩
  rw [DnCox.dot_comm x, DnCox.dot_comm y, DnCox.aR_fork _ (by change ¬ n-1+1 < n; omega),
    DnCox.dot_add_left, DnCox.dot_add_left] at H
  simp only [DnCox.dot_eR_left] at H
  funext i
  linarith [c i.val i.isLt, c (n-1) (by omega), c (n-2) (by omega)]

def lamSum (M : ℤ) (c : ℤ → ℤ) : L57K.QVec :=
  ∑ k ∈ Finset.Icc 1 (2*M), ((if White M k then (-1 : ℚ) else 1) * (c k : ℚ)) • L57K.omega M k

lemma lamv_eq {M : ℤ} (hM : 2 ≤ M) {a : Vec} (ha : a ∈ AP M) :
    L57K.lamv M a = lamSum M (coeff M a) := by
  have ex : ∃ y, L57K.IsLam M a y := ⟨_, coeff M a, (lin_coeff hM ha).symm, rfl⟩
  rw [L57K.lamv, dif_pos ex]
  obtain ⟨c,hc,hy⟩ := Classical.choose_spec ex
  rw [hy]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  rw [Model.lin_inj hM (hc.symm.trans (lin_coeff hM ha).symm) j hj'.1 hj'.2]

lemma lam_pairing {M : ℕ} (hM : 2 ≤ M) (c : ℤ → ℤ) (i : Fin (2*M)) :
    DnCox.dot (pointsR (lamSum M c)) (DnCox.aR i) =
      (if White M (axis i) then (-1 : ℝ) else 1) * c (axis i) := by
  let r (j : Fin (2*M)) : ℝ := (if White M (axis j) then (-1 : ℝ) else 1) * c (axis j)
  have E : pointsR (n := 2*M) (lamSum M c) = ∑ j : Fin (2*M), r j • pointsR (L57K.omega M (axis j)) := by
    unfold lamSum
    funext k
    simp only [pointsR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast, r]
    rw [sum_axes (2*M) (fun j => ((if White M j then (-1 : ℝ) else 1) * (c j : ℝ)) *
      (L57K.omega M j (axis k) : ℝ))]
    push_cast
    apply Finset.sum_congr rfl
    intro j _; split_ifs <;> simp
  rw [E, DnCox.dot_sum_left]
  simp [dual_weight hM, mul_ite, r]

lemma attached {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    coord e (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (label e a))) =
      pointsR (L57K.lamv M a) := by
  let x := xv Q.chi (label e a)
  let y := F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) x
  have eqn : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) y -
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) y = label e a := by
    dsimp only [y]
    rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      F16.Glue.geometricRepresentation_one_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    exact F44.Bridge.xv_sub Q.cs Q.chi _
  change coord e y = _
  apply dual_ext (by omega)
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [coord_form hM H, lamv_eq (by exact_mod_cast hM) ha, lam_pairing hM]
  have E := DFunLike.congr_fun eqn i
  simp only [Finsupp.sub_apply, prod_component, label, coeffFrame_apply] at E
  have hc := H.2.1 i
  change Q.chi.colour i = false ↔ White M (axis (e i)) at hc
  cases hcol : Q.chi.colour i <;> simp_all <;> linarith

def signed {n : ℕ} (w : DnKit.SPerm n) : L57K.SPerm n := (w.perm, fun i => !w.sgn i)

lemma sign_parity {n : ℕ} (w : DnKit.SPerm n) :
    (∏ i, L57K.tsgn ((signed w).2 i)) = if DnKit.SPerm.parity w = 0 then 1 else -1 := by
  classical
  suffices ∀ s : Finset (Fin n),
      (∏ i ∈ s, L57K.tsgn (!w.sgn i)) =
        if (∑ i ∈ s, (if w.sgn i then (1 : ZMod 2) else 0)) = 0 then 1 else -1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    generalize (∑ j ∈ s, if w.sgn j then (1 : ZMod 2) else 0) = a
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ha with rfl | rfl <;> cases w.sgn i <;> norm_num [L57K.tsgn, h11]

lemma signed_mem {n : ℕ} (w : DnKit.SPerm n) :
    signed w ∈ L57K.WD n ↔ w ∈ DnKit.WD n := by
  simp only [L57K.WD, Finset.mem_filter, Finset.mem_univ, true_and, sign_parity, DnKit.mem_WD]
  split_ifs <;> simp_all <;> norm_num

lemma unsigned {n : ℕ} (g : L57K.SPerm n) (hg : g ∈ L57K.WD n) :
    ∃ w : DnKit.WD n, signed w.val = g := by
  let w : DnKit.SPerm n := ⟨g.1, fun i => !g.2 i⟩
  have he : signed w = g := by ext i <;> simp [signed,w]
  exact ⟨⟨w, (signed_mem w).mp (he ▸ hg)⟩, he⟩

lemma odd_twist {n : ℕ} (hn : 1 ≤ n) (u : DnKit.WD n) :
    (∏ i, L57K.tsgn ((signed (u.val * DnCox.negLast n)).2 i)) = -1 := by
  have last : ∀ i : Fin n, i.val + 1 = n ↔ i = ⟨n-1,by omega⟩ := by
    intro i; rw [Fin.ext_iff]; simp; omega
  rw [sign_parity, DnKit.SPerm.parity_mul, (DnKit.mem_WD _).mp u.property, zero_add]
  simp [DnKit.SPerm.parity, DnCox.negLast, last]

lemma spAct_axis {n : ℕ} (w : DnKit.SPerm n) (y : L57K.QVec) (j : Fin n) :
    L57K.spAct (signed w) y (axis j) =
      y (axis (w.perm.symm j)) * L57K.tsgn (!w.sgn (w.perm.symm j)) := by
  classical
  unfold L57K.spAct
  rw [Finset.sum_apply, Finset.sum_eq_single (w.perm.symm j)]
  · simp [signed, L57K.eQ, axis]
  · intro i _ hij
    have h : axis j ≠ axis (w.perm i) := fun eq => hij (w.perm.injective ((axis_inj eq).symm.trans (w.perm.apply_symm_apply j).symm))
    simp [signed, L57K.eQ, axis] at h ⊢
    aesop
  · simp

lemma spAct_coord {n : ℕ} (w : DnKit.SPerm n) (y : L57K.QVec) :
    pointsR (L57K.spAct (signed w) y) = DnKit.SPerm.act w (pointsR y) := by
  funext j
  simp only [pointsR, spAct_axis, DnKit.SPerm.act, Rat.cast_mul]
  cases w.sgn (w.perm.symm j) <;> simp [L57K.tsgn]

lemma endSwap_numbering {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i : Q.B) :
    e (δ i) = DnCox.endSwap (2*M) (by omega) (e i) := by
  apply Fin.ext
  rw [DnCox.endSwap_val]
  have hi := (e i).isLt
  by_cases h1 : (e i).val + 2 = 2*M
  · have hz := H.2.2.1 i h1
    split_ifs <;> omega
  · by_cases h2 : (e i).val + 1 = 2*M
    · have hz := H.2.2.2.1 i h2
      split_ifs <;> omega
    · rw [H.2.2.2.2 i (by omega)]
      split_ifs <;> omega

lemma coord_swap {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (v : Q.B →₀ ℝ) :
    coord e (Finsupp.mapDomain δ v) = DnKit.SPerm.act (DnCox.negLast _) (coord e v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [DnCox.act_zero_R]
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb, map_add, DnCox.act_add_R]
  | single i r =>
    simp only [Finsupp.mapDomain_single, coord, Finsupp.linearCombination_single,
      DnCox.act_smul_R, DnCox.negLast_aR (n := 2*M) (by omega), endSwap_numbering hM H]

lemma coord_reads_weight {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M))
    (v : B →₀ ℝ) (i : B) :
    DnCox.dot (coord e v) (pointsR (L57K.omega M (axis (e i)))) = v i := by
  rw [coord_sum]
  have E := Equiv.sum_comp e (fun j => v (e.symm j) • DnCox.aR j)
  simp only [e.symm_apply_apply] at E
  rw [E, DnCox.dot_sum_left]
  simp_rw [DnCox.dot_comm (DnCox.aR _), dual_weight hM]
  simp [mul_ite]

lemma coord_inj {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) :
    Function.Injective (coord e) := by
  intro v w he
  ext i
  rw [← coord_reads_weight hM e v i, ← coord_reads_weight hM e w i, he]

lemma coord_label {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M))
    {a : Vec} (ha : a ∈ AP M) : coord e (label e a) = rootsR a := by
  rw [label, coord_coeffFrame, lin_coeff (by exact_mod_cast hM) ha]

lemma model_swap {M : ℕ} (a : Vec) :
    rootsR (n := 2*M) (dl M a) = DnKit.SPerm.act (DnCox.negLast _) (rootsR a) := by
  funext i
  simp only [rootsR, dl, DnCox.negLast_apply, axis]
  have eq : (i.val : ℤ) + 1 = 2 * (M : ℤ) ↔ i.val + 1 = 2*M := by omega
  by_cases h : i.val + 1 = 2*M
  · simp [h,eq.mpr h]
  · simp [h,mt eq.mp h]

lemma swap_simple {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) (i : Q.B) :
    dl M (-asimp M (axis (e i))) = -asimp M (axis (e (δ i))) := by
  rw [endSwap_numbering hM H]
  funext t
  have hi := (e i).isLt
  simp only [dl, Pi.neg_apply, Model.asimp_apply, axis, DnCox.endSwap_val]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma dl_mem {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    dl M a ∈ AP M := by
  rcases ha with ⟨x,y,hx,hxy,hy,h | h⟩ | ⟨k,hk1,hk2,h⟩
  · subst a
    refine Or.inl ⟨x,y,hx,hxy,hy,?_⟩
    by_cases he : y = 2*(M : ℤ)
    · right; funext t; simp only [dl, Pi.sub_apply, Pi.add_apply, L57C1.e]; split_ifs <;> omega
    · left; funext t; simp only [dl, Pi.sub_apply, L57C1.e]; split_ifs <;> omega
  · subst a
    refine Or.inl ⟨x,y,hx,hxy,hy,?_⟩
    by_cases he : y = 2*(M : ℤ)
    · left; funext t; simp only [dl, Pi.sub_apply, Pi.add_apply, L57C1.e]; split_ifs <;> omega
    · right; funext t; simp only [dl, Pi.add_apply, L57C1.e]; split_ifs <;> omega
  · obtain ⟨j,rfl⟩ := exists_axis (n := 2*M) hk1 (by exact_mod_cast hk2)
    subst a
    have he := swap_simple hM H (e.symm j)
    simp only [e.apply_symm_apply] at he
    rw [he]
    exact Model.ap_neg (axis_bounds _).1 (by exact_mod_cast (axis_bounds _).2)

lemma label_swap {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    label e (dl M a) = Finsupp.mapDomain δ (label e a) := by
  apply coord_inj hM e
  rw [coord_swap hM H, coord_label hM e ha, coord_label hM e (dl_mem hM H ha), model_swap]

lemma isLam_unique {M : ℤ} (hM : 2 ≤ M) {a : Vec} (ha : a ∈ AP M) {y : L57K.QVec} :
    L57K.IsLam M a y ↔ y = L57K.lamv M a := by
  rw [lamv_eq hM ha]
  constructor
  · rintro ⟨c,hc,rfl⟩
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [Model.lin_inj hM (hc.symm.trans (lin_coeff hM ha).symm) j hj'.1 hj'.2]
  · rintro rfl
    exact ⟨_,(lin_coeff hM ha).symm,rfl⟩

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

def fromCoords {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (x : Fin (2*M) → ℝ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i => DnCox.dot x (pointsR (L57K.omega M (axis (e i)))))

lemma from_coord {B : Type} [Fintype B] {M : ℕ} (hM : 2 ≤ M) (e : B ≃ Fin (2*M)) (v : B →₀ ℝ) :
    fromCoords e (coord e v) = v := by
  ext i; exact coord_reads_weight hM e v i

def decode {B : Type} [Fintype B] {M : ℕ} (e : B ≃ Fin (2*M)) (v : Vec × L57K.QVec) : CPFVtx B :=
  ⟨label e v.1, fromCoords e (pointsR v.2)⟩

lemma APfin_iff {M : ℤ} {a : Vec} : a ∈ L57K.APfin M ↔ a ∈ AP M := by
  constructor
  · simp only [L57K.APfin, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rintro (⟨⟨x,y⟩,⟨⟨⟨hx1,_⟩,⟨_,hy2⟩⟩,hxy⟩,h⟩ | ⟨k,⟨h1,h2⟩,h⟩)
    · exact Or.inl ⟨x,y,hx1,hxy,hy2,h⟩
    · exact Or.inr ⟨k,h1,h2,h.symm⟩
  · rintro (⟨x,y,hx,hxy,hy,he⟩ | ⟨k,h1,h2,rfl⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hx,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,hy⟩⟩,hxy⟩,
        by simpa only [Finset.mem_insert,Finset.mem_singleton] using he⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h1,h2⟩))

lemma mem_pairs {M : ℕ} (v : Vec × L57K.QVec) :
    v ∈ L57K.pairs M ↔ v.1 ∈ AP M ∧ ∃ w : DnKit.WD (2*M),
      v.2 = L57K.spAct (signed w.val) (L57K.lamv M v.1) := by
  simp only [L57K.pairs, Finset.mem_image, Finset.mem_product, APfin_iff]
  constructor
  · rintro ⟨⟨a,g⟩,⟨ha,hg⟩,rfl⟩
    obtain ⟨w,rfl⟩ := unsigned g hg
    exact ⟨ha,w,rfl⟩
  · rintro ⟨ha,w,hw⟩
    exact ⟨(v.1,signed w.val),⟨ha,(signed_mem _).mpr w.property⟩, Prod.ext rfl hw.symm⟩

lemma supported_point {M : ℕ} {v : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) {t : ℤ}
    (ht : ¬(1 ≤ t ∧ t ≤ 2*(M : ℤ))) : v.2 t = 0 := by
  obtain ⟨_,w,hw⟩ := (mem_pairs _).mp hv
  rw [hw, L57K.spAct, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have H : t ≠ axis (w.val.perm i) := by
    rintro rfl
    exact ht ⟨(axis_bounds _).1, by exact_mod_cast (axis_bounds (w.val.perm i)).2⟩
  simp [signed, axis] at H
  simp [L57K.eQ, signed, H]

lemma point_ext {M : ℕ} {v w : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) (hw : w ∈ L57K.pairs M)
    (he : pointsR (n := 2*M) v.2 = pointsR w.2) : v.2 = w.2 := by
  funext t
  by_cases h : 1 ≤ t ∧ t ≤ 2*(M : ℤ)
  · obtain ⟨j,rfl⟩ := exists_axis (n := 2*M) h.1 (by exact_mod_cast h.2)
    have E := congrFun he j
    simp only [pointsR] at E
    exact_mod_cast E
  · rw [supported_point hv h,supported_point hw h]

section Face
variable {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
variable (H : SMBRID.IsDnSwap M Q δ e) (ρ : Q.G ≃* DnKit.WD (2*M))
variable (action : ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
  DnKit.SPerm.act (ρ w).val (coord e v))

include hM H ρ action

lemma lifted_point {a : Vec} (ha : a ∈ AP M) (w : Q.G) :
    coord e (F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.chi.prod false) (xv Q.chi (label e a))) =
      pointsR (L57K.spAct (signed (ρ w).val) (L57K.lamv M a)) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, action, attached hM H ha, spAct_coord]

lemma decoded_point {v : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) :
    coord e (decode e v).pt = pointsR v.2 := by
  obtain ⟨ha,w,hw⟩ := (mem_pairs _).mp hv
  have E := lifted_point hM H ρ action ha (ρ.symm w)
  rw [ρ.apply_symm_apply, ← hw] at E
  change coord e (fromCoords e (pointsR v.2)) = _
  rw [← E, from_coord hM]

lemma decode_inj : Set.InjOn (decode e) (L57K.pairs M) := by
  intro v hv w hw he
  exact Prod.ext (label_inj hM e ((mem_pairs _).mp hv).1 ((mem_pairs _).mp hw).1 (congrArg CPFVtx.root he))
    (point_ext hv hw (by rw [← decoded_point hM H ρ action hv, ← decoded_point hM H ρ action hw, he]))

omit hM H ρ action in
lemma cpf_face (s : Finset (CPFVtx Q.B)) :
    s ∈ cpf Q.cs Q.chi ↔ (∀ v ∈ s, v.root ∈ aPos Q.cs) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w → v.root ≠ w.root ∧ Compat Q.chi v.root w.root) ∧
      ∃ g : Q.G, ∀ v ∈ s, v.pt = F16.CoxeterSystem.geometricRepresentation Q.cs g (xv Q.chi v.root) := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨f,hf,g,hs⟩
    obtain ⟨hf1,hf2⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi f).mp hf
    refine ⟨?_,?_,g,?_⟩
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := (hs v).mp hv
      exact hf1 ha
    · intro v hv w hw hne
      obtain ⟨a,ha,rfl⟩ := (hs v).mp hv
      obtain ⟨b,hb,rfl⟩ := (hs w).mp hw
      have hn : a ≠ b := by rintro rfl; exact hne rfl
      exact ⟨hn,hf2 _ ha _ hb hn⟩
    · intro v hv
      obtain ⟨_,_,rfl⟩ := (hs v).mp hv
      rfl
  · rintro ⟨h1,h2,g,hg⟩
    refine ⟨s.image CPFVtx.root, (F16.CpfApi.mem_gammaC_iff _ _).mpr ⟨?_,?_⟩, g, ?_⟩
    · intro a ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact h1 _ hv
    · intro a ha b hb hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
      exact (h2 _ hv _ hw (fun eq => hn (congrArg CPFVtx.root eq))).2
    · intro v
      constructor
      · intro hv
        exact ⟨_,Finset.mem_image_of_mem _ hv, by cases v; congr 1; exact (hg _ hv).symm⟩
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
        simpa [← hg _ hv] using hv

lemma coordinate_faces {d : Vec → Vec → ℤ} (hd : IsDeg M d) (s : Finset (Vec × L57K.QVec))
    (hs : s ⊆ L57K.pairs M) :
    s.image (decode e) ∈ cpf Q.cs Q.chi ↔ L57K.IsCPF M d s := by
  have hm : 2 ≤ (M : ℤ) := by exact_mod_cast hM
  have root (v) (hv : v ∈ s) := ((mem_pairs _).mp (hs hv)).1
  have emb := decode_inj hM H ρ action
  rw [cpf_face]
  constructor
  · rintro ⟨_,h2,g,hg⟩
    refine ⟨root, ?_, signed (ρ (g * Q.chi.prod false)).val, (signed_mem _).mpr (Subtype.property _), ?_⟩
    · intro v hv w hw hn
      have V := Finset.mem_image_of_mem (decode e) hv
      have W := Finset.mem_image_of_mem (decode e) hw
      have ne := fun eq => hn (emb (hs hv) (hs hw) eq)
      have A := h2 _ V _ W ne
      have B := h2 _ W _ V (Ne.symm ne)
      have nr : v.1 ≠ w.1 := fun eq => A.1 (congrArg (label e) eq)
      exact ⟨nr,root v hv, root w hw, (label_compat hM H hd (root v hv) (root w hw) nr).mp A.2,
        (label_compat hM H hd (root w hw) (root v hv) nr.symm).mp B.2⟩
    · intro v hv
      have ha := root v hv
      refine ⟨_, (isLam_unique hm ha).mpr rfl, ?_⟩
      let w := g * Q.chi.prod false
      have E := lifted_point hM H ρ action ha w
      have hw : w * Q.chi.prod false = g := by simp [w,mul_assoc,F44.Bridge.prod_mul_self]
      rw [hw] at E
      let v' := (v.1, L57K.spAct (signed (ρ w).val) (L57K.lamv M v.1))
      have hv' : v' ∈ L57K.pairs M := (mem_pairs _).mpr ⟨ha,ρ w,rfl⟩
      apply point_ext (hs hv) hv'
      rw [← decoded_point hM H ρ action (hs hv), hg _ (Finset.mem_image_of_mem _ hv)]
      exact E
  · rintro ⟨_,hr,g,hg,hpt⟩
    obtain ⟨w,rfl⟩ := unsigned g hg
    refine ⟨?_,?_,ρ.symm w * Q.chi.prod false,?_⟩
    · intro _ hv
      obtain ⟨v,hvs,rfl⟩ := Finset.mem_image.mp hv
      exact label_mem hM H (root v hvs)
    · intro v hv u hu hn
      obtain ⟨v,hvs,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨u,hus,rfl⟩ := Finset.mem_image.mp hu
      have nr := hr _ hvs _ hus (fun eq => hn (congrArg (decode e) eq))
      exact ⟨fun eq => nr.1 (label_inj hM e (root v hvs) (root u hus) eq),
        (label_compat hM H hd (root v hvs) (root u hus) nr.1).mpr nr.2.2.2.1⟩
    · intro _ hv
      obtain ⟨v,hvs,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨l,hl,he⟩ := hpt v hvs
      rw [(isLam_unique hm (root v hvs)).mp hl] at he
      apply coord_inj hM e
      rw [decoded_point hM H ρ action (hs hvs), he]
      simpa only [decode, ρ.apply_symm_apply] using (lifted_point hM H ρ action (root v hvs) (ρ.symm w)).symm
end Face

lemma colDiag {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) : IsColDiag Q δ := by
  constructor
  · intro i j
    rw [matrix_dM hM H, matrix_dM hM H, endSwap_numbering hM H, endSwap_numbering hM H,
      DnCox.dM_endSwap (by omega)]
  · intro i
    have A := H.2.1 i
    have B := H.2.1 (δ i)
    rw [endSwap_numbering hM H, DnCox.endSwap_val] at B
    unfold White at A B
    have hi := (e i).isLt
    cases h : Q.chi.colour i <;> cases h' : Q.chi.colour (δ i) <;> simp_all <;>
      split_ifs at * <;> omega

lemma spAct_support {n : ℕ} (w : DnKit.SPerm n) (y : L57K.QVec) (t : ℤ)
    (h : ¬(1 ≤ t ∧ t ≤ n)) : L57K.spAct (signed w) y t = 0 := by
  rw [L57K.spAct, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have he : t ≠ axis (w.perm i) := by rintro rfl; exact h (axis_bounds _)
  simp [L57K.eQ, signed, axis] at he ⊢
  exact fun h' => (he h').elim

def twistSign (M : ℤ) (a : Vec) : ℚ :=
  if ∃ k, InU M false k ∧ dl M a = -asimp M k then 1 else -1

lemma pos_sign_iff {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B}
    {e : Q.B ≃ Fin (2*M)} (H : SMBRID.IsDnSwap M Q δ e) {a : Vec} (ha : a ∈ AP M) :
    (∃ i, Q.chi.colour i = true ∧ Finsupp.mapDomain δ (label e a) = -simpleRoot i) ↔
      ∃ k, InU M false k ∧ dl M a = -asimp M k := by
  rw [← label_swap hM H ha]
  constructor
  · rintro ⟨i,hc,he⟩
    have hk := (colour_iff H false i).mp hc
    exact ⟨_,hk,label_inj hM e (dl_mem hM H ha) (Model.ap_neg hk.1 hk.2.1)
      (he.trans (label_neg hM e i).symm)⟩
  · rintro ⟨k,hk,he⟩
    obtain ⟨j,hj⟩ := exists_axis (n := 2*M) hk.1 (by exact_mod_cast hk.2.1)
    have h : axis (e (e.symm j)) = k := by simp [hj]
    exact ⟨e.symm j,(colour_iff H false _).mpr (h ▸ hk),by rw [he,← h,label_neg hM]⟩

section Map
variable {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
variable (H : SMBRID.IsDnSwap M Q δ e) (ρ : Q.G ≃* DnKit.WD (2*M))
variable (action : ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
  DnKit.SPerm.act (ρ w).val (coord e v))
include hM H ρ action

lemma pair_bij : Set.BijOn (decode e) (L57K.pairs M) (verts (cpf Q.cs Q.chi)) := by
  refine ⟨?_,decode_inj hM H ρ action,?_⟩
  · intro v hv
    obtain ⟨ha,w,hw⟩ := (mem_pairs _).mp hv
    apply (F44.Vert.mem_verts_cpf Q.cs Q.chi _).mpr
    refine ⟨label_mem hM H ha,ρ.symm w * Q.chi.prod false,?_⟩
    apply coord_inj hM e
    rw [decoded_point hM H ρ action hv,hw]
    simpa only [decode, ρ.apply_symm_apply] using (lifted_point hM H ρ action ha (ρ.symm w)).symm
  · intro v hv
    obtain ⟨ha,g,hg⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi _).mp hv
    obtain ⟨a,ha',he⟩ := label_surj hM H ha
    let w := g * Q.chi.prod false
    let z := (a,L57K.spAct (signed (ρ w).val) (L57K.lamv M a))
    have hz : z ∈ L57K.pairs M := (mem_pairs _).mpr ⟨ha',ρ w,rfl⟩
    have E := lifted_point hM H ρ action ha' w
    have hw : w * Q.chi.prod false = g := by simp [w,mul_assoc,F44.Bridge.prod_mul_self]
    rw [hw,he,← hg] at E
    refine ⟨z,hz,?_⟩
    cases v with
    | mk x y =>
      change CPFVtx.mk (label e a) (fromCoords e (pointsR z.2)) = _
      have hxy : fromCoords e (pointsR z.2) = y := by
        rw [← show coord e y = pointsR z.2 from E, from_coord hM]
      exact congrArg₂ CPFVtx.mk he hxy

lemma twist_step (u : Q.G) {v : Vec × L57K.QVec} (hv : v ∈ L57K.pairs M) :
    let p := signed ((ρ u).val * DnCox.negLast (2*M))
    L57K.twist M p v ∈ L57K.pairs M ∧
      decode e (L57K.twist M p v) = pieceT Q (some Refl.SR) u δ (decode e v) := by
  let p := signed ((ρ u).val * DnCox.negLast (2*M))
  let z := L57K.twist M p v
  change z ∈ L57K.pairs M ∧ decode e z = _
  have ha := ((mem_pairs _).mp hv).1
  have J := pair_bij hM H ρ action
  have D := colDiag hM H
  have hv' := J.mapsTo hv
  have hd := (F47.diag_cpf Q.cs Q.chi δ D.1 D.2).2.1.1.mapsTo hv'
  let b := act Q.cs u (dact δ (decode e v))
  have hb : b ∈ verts (cpf Q.cs Q.chi) := F44.Vert.act_mem_verts Q.cs Q.chi u hd
  have ht := (F44.jvtgt Q Refl.SR).1.1.mapsTo hb
  have hr := (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) b hb).2
  let T := pieceT Q (some Refl.SR) u δ
  have hT : T (decode e v) = SRx Q.chi b := rfl
  obtain ⟨v',hv',Ev⟩ := J.surjOn ht
  change decode e v' = SRx Q.chi b at Ev
  have hroot : label e z.1 = Sphi Q.chi (Rphi Q.chi b.root) := by
    change label e (tau M true (dl M v.1)) = _
    rw [label_tau hM H _ (dl_mem hM H ha),label_swap hM H ha]
    exact (F44.Bridge.srphi_eq_tau Q.cs Q.chi ((F44.Vert.mem_verts_cpf Q.cs Q.chi b).mp hb).1).symm
  have E1 : v'.1 = z.1 := by
    apply label_inj hM e ((mem_pairs _).mp hv').1 (Model.tau_AP (by exact_mod_cast hM) true (dl_mem hM H ha))
    exact (congrArg CPFVtx.root (Ev.trans hr)).trans hroot.symm
  have bp : coord e b.pt = pointsR (L57K.spAct p v.2) := by
    change coord e (F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ (decode e v).pt)) = _
    rw [action,coord_swap hM H,decoded_point hM H ρ action hv,spAct_coord,DnKit.SPerm.act_mul]
  have es : (∃ i, Q.chi.colour i = true ∧ b.root = -simpleRoot i) ↔
      ∃ k, InU M false k ∧ dl M v.1 = -asimp M k := pos_sign_iff hM H ha
  have E2 : pointsR (n := 2*M) v'.2 = pointsR z.2 := by
    rw [← decoded_point hM H ρ action hv']
    have ep := congrArg CPFVtx.pt (Ev.trans hr)
    dsimp only at ep
    rw [ep]
    change _ = pointsR ((if ∃ k, InU M false k ∧ dl M v.1 = -asimp M k then (1:ℚ) else -1) • L57K.spAct p v.2)
    by_cases h : ∃ k, InU M false k ∧ dl M v.1 = -asimp M k
    · simp only [if_pos (es.mpr h), if_pos h,one_smul,bp]
    · simp only [if_neg (mt es.mp h), if_neg h,neg_one_smul,map_neg,bp]
      funext j
      simp [pointsR]
  have eq : v' = z := by
    refine Prod.ext E1 ?_
    funext t
    by_cases h : 1 ≤ t ∧ t ≤ 2*(M : ℤ)
    · obtain ⟨j,rfl⟩ := exists_axis (n := 2*M) h.1 (by exact_mod_cast h.2)
      have he := congrFun E2 j
      simp only [pointsR] at he
      exact_mod_cast he
    · rw [supported_point hv' h]
      change 0 = twistSign M v.1 * L57K.spAct p v.2 t
      rw [spAct_support _ _ _ (by exact_mod_cast h),mul_zero]
  exact ⟨eq ▸ hv', by rw [← eq]; exact Ev⟩
end Map

open F1

lemma atom_range {V : Type} [LinearOrder V] (X : Finset (Finset V)) (T : V → V)
    (hX : IsComplex X) (hT : Set.InjOn T (verts X)) (s : Finset V) :
    s ∈ F16.atoms X T ↔ s ∈ X ∧ ∃ v ∈ s, (s : Set V) = Set.range (fun k : ℕ => T^[k] v) := by
  classical
  rw [F16.OrbitApi.mem_atoms_iff]
  constructor
  · rintro ⟨hs,⟨v,hv⟩,himage,hmin⟩
    let r := s.filter (fun w => ∃ k : ℕ, T^[k] v = w)
    have hr : r ⊆ s := Finset.filter_subset _ _
    have hvr : v ∈ r := Finset.mem_filter.mpr ⟨hv,0,rfl⟩
    have hsT {x : V} (hx : x ∈ s) : T x ∈ s := F16.OrbitApi.mem_of_image_eq himage hx
    have iter (k : ℕ) : T^[k] v ∈ s := by
      induction k with
      | zero => exact hv
      | succ k ih => rw [Function.iterate_succ_apply']; exact hsT ih
    have hrT : r.image T = r := by
      apply F16.OrbitApi.image_eq_of_subset himage hr
      intro w hw
      obtain ⟨hw,⟨k,rfl⟩⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hsT hw,k+1,Function.iterate_succ_apply' ..⟩
    have hEq := hmin r (hX.2 _ hs _ hr) hr ⟨v,hvr⟩ hrT
    refine ⟨hs,v,hv,Set.ext (fun w => ?_)⟩
    constructor
    · intro hw
      exact (Finset.mem_filter.mp (show w ∈ r by rw [hEq]; exact hw)).2
    · rintro ⟨k,rfl⟩; exact iter k
  · rintro ⟨hs,v,hv,ho⟩
    have inj := hT.mono (Finset.coe_subset.mpr (F18.JoinApi.face_subset_verts X hX s hs))
    have iter (k : ℕ) : T^[k] v ∈ s := by
      change _ ∈ (s : Set V)
      rw [ho]
      exact ⟨k,rfl⟩
    have fwd : s.image T ⊆ s := by
      rintro w hw
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨k,rfl⟩ := ho ▸ (show q ∈ (s : Set V) from hq)
      simpa only [Function.iterate_succ_apply'] using iter (k+1)
    refine ⟨hs,⟨v,hv⟩,Finset.eq_of_subset_of_card_le fwd (by rw [Finset.card_image_of_injOn inj]),?_⟩
    rintro t _ hts ⟨w,hw⟩ he
    obtain ⟨k,hk⟩ := ho ▸ (show w ∈ (s : Set V) from hts hw)
    have back (j : ℕ) : T^[j] v ∈ t → v ∈ t := by
      induction j with
      | zero => exact id
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        intro ht
        obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp (he.symm ▸ ht)
        exact ih (inj (hts hz) (iter j) heq ▸ hz)
    change T^[k] v = w at hk
    have hvt := back k (hk.symm ▸ hw)
    apply Finset.Subset.antisymm hts
    intro q hq
    obtain ⟨l,rfl⟩ := ho ▸ (show q ∈ (s : Set V) from hq)
    change T^[l] v ∈ t
    clear hq
    induction l with
    | zero => exact hvt
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact F16.OrbitApi.mem_of_image_eq he ih

lemma cpf_down {M : ℕ} {d : Vec → Vec → ℤ} {s t : Finset (Vec × L57K.QVec)}
    (hs : L57K.IsCPF M d s) (ht : t ⊆ s) : L57K.IsCPF M d t := by
  obtain ⟨h1,h2,g,hg,h3⟩ := hs
  exact ⟨fun v hv => h1 _ (ht hv), fun v hv w hw => h2 _ (ht hv) _ (ht hw),g,hg,fun v hv => h3 _ (ht hv)⟩

lemma cpf_empty (M : ℕ) (d : Vec → Vec → ℤ) : L57K.IsCPF M d ∅ := by
  refine ⟨by simp,by simp,signed (1 : DnKit.SPerm (2*M)),(signed_mem _).mpr (Subgroup.one_mem _),by simp⟩

lemma kp_mem {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} {S} :
    S ∈ L57K.Kp M d p ↔ S ⊆ L57K.Kverts M d p ∧ L57K.IsCPF M d (S.biUnion id) := by
  simp [L57K.Kp]

lemma kp_cx {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} [LinearOrder (Finset (Vec × L57K.QVec))] :
    IsComplex (L57K.Kp M d p) := by
  refine ⟨kp_mem.mpr ⟨Finset.empty_subset _,by simpa using cpf_empty M d⟩,?_⟩
  intro S hS T hT
  have h := kp_mem.mp hS
  refine kp_mem.mpr ⟨hT.trans h.1,cpf_down h.2 ?_⟩
  intro z hz
  obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨s,hT hs,hz⟩

lemma kverts_mem {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} {s} :
    s ∈ L57K.Kverts M d p ↔ s ⊆ L57K.pairs M ∧ L57K.IsKVertex M d p s := by simp [L57K.Kverts]

lemma kp_v {M : ℕ} {d : Vec → Vec → ℤ} {p : L57K.SPerm (2*M)} [LinearOrder (Finset (Vec × L57K.QVec))]
    (s : Finset (Vec × L57K.QVec)) : s ∈ verts (L57K.Kp M d p) ↔ s ∈ L57K.Kverts M d p := by
  rw [F18.JoinApi.mem_verts_iff, kp_mem]
  simp only [Finset.singleton_subset_iff, Finset.singleton_biUnion, id_eq]
  exact ⟨And.left, fun h => ⟨h,(kverts_mem.mp h).2.2⟩⟩

lemma orbit_injective {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
    (H : SMBRID.IsDnSwap M Q δ e) (u : Q.G) :
    Set.InjOn (pieceT Q (some Refl.SR) u δ) (verts (cpf Q.cs Q.chi)) := by
  have D := colDiag hM H
  have ds := (F47.diag_cpf Q.cs Q.chi δ D.1 D.2).2.1.1
  have jv := (F44.jvtgt Q Refl.SR).1.1
  intro v hv w hw he
  have E := jv.injOn (F44.Vert.act_mem_verts Q.cs Q.chi u (ds.mapsTo hv))
    (F44.Vert.act_mem_verts Q.cs Q.chi u (ds.mapsTo hw)) he
  apply ds.injOn hv hw
  have E' := congrArg (act Q.cs u⁻¹) E
  have undo (b : CPFVtx Q.B) : act Q.cs u⁻¹ (act Q.cs u b) = b := by
    cases b
    simp [act, ← F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_one_apply]
  simpa only [undo] using E'

section Orbits
variable {M : ℕ} (hM : 2 ≤ M) {Q : CoxFactor} {δ : Equiv.Perm Q.B} {e : Q.B ≃ Fin (2*M)}
variable (H : SMBRID.IsDnSwap M Q δ e) (ρ : Q.G ≃* DnKit.WD (2*M))
variable (action : ∀ w v, coord e (F16.CoxeterSystem.geometricRepresentation Q.cs w v) =
  DnKit.SPerm.act (ρ w).val (coord e v))
variable (u : Q.G)
local notation "P" => signed (Subtype.val (ρ u) * DnCox.negLast (2*M))
local notation "T" => pieceT Q (some Refl.SR) u δ
local notation "X" => cpf Q.cs Q.chi
include hM H ρ action

lemma atom_correspond {d : Vec → Vec → ℤ} (hd : IsDeg M d) {s : Finset (Vec × L57K.QVec)}
    (hs : s ⊆ L57K.pairs M) :
    s.image (decode e) ∈ atoms X T ↔ L57K.IsKVertex M d P s := by
  rw [atom_range X T (F16.cpf_isComplex Q.cs Q.chi) (orbit_injective hM H u),
    coordinate_faces hM H ρ action hd s hs]
  have I := decode_inj hM H ρ action
  have iter (v) (hv : v ∈ L57K.pairs M) (k : ℕ) :
      (L57K.twist M P)^[k] v ∈ L57K.pairs M ∧ decode e ((L57K.twist M P)^[k] v) = T^[k] (decode e v) := by
    induction k with
    | zero => exact ⟨hv,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨hm,hc⟩ := twist_step hM H ρ action u ih.1
      exact ⟨hm,hc.trans (congrArg T ih.2)⟩
  constructor
  · rintro ⟨hf,z,hz,ho⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨⟨v,hv,Set.ext (fun w => ?_)⟩,hf⟩
    constructor
    · intro hw
      obtain ⟨k,hk⟩ := ho ▸ (show decode e w ∈ (↑(s.image (decode e)) : Set _) from Finset.mem_image_of_mem _ hw)
      have E := iter v (hs hv) k
      exact ⟨k,I E.1 (hs hw) (E.2.trans hk)⟩
    · rintro ⟨k,rfl⟩
      have E := iter v (hs hv) k
      have hm : T^[k] (decode e v) ∈ (s.image (decode e) : Set _) := ho.symm ▸ Set.mem_range_self k
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hm
      change (L57K.twist M P)^[k] v ∈ s
      rw [← I (hs hz) E.1 (h.trans E.2.symm)]
      exact hz
  · rintro ⟨⟨v,hv,ho⟩,hf⟩
    refine ⟨hf,decode e v,Finset.mem_image_of_mem _ hv,Set.ext (fun z => ?_)⟩
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨k,rfl⟩ := ho ▸ (show w ∈ (s:Set _) from hw)
      exact ⟨k,(iter v (hs hv) k).2.symm⟩
    · rintro ⟨k,rfl⟩
      have hm : (L57K.twist M P)^[k] v ∈ (s : Set _) := ho.symm ▸ Set.mem_range_self k
      exact Finset.mem_image.mpr ⟨_,hm,(iter v (hs hv) k).2⟩

set_option maxHeartbeats 1000000 in
lemma bridge_iso {d : Vec → Vec → ℤ} (hd : IsDeg M d) [LinearOrder (Finset (Vec × L57K.QVec))] :
    SimpIso (piece Q (some Refl.SR) u δ) (L57K.Kp M d P) := by
  classical
  let f (s : Finset (Vec × L57K.QVec)) : AtomOf (CPFVtx Q.B) := ⟨s.image (decode e)⟩
  let K := L57K.Kp M d P
  let O := orbitC X T
  have J := pair_bij hM H ρ action
  have sub {s : Finset (Vec × L57K.QVec)} (hs : s ∈ verts K) : s ⊆ L57K.pairs M :=
    (kverts_mem.mp ((kp_v s).mp hs)).1
  have correspond {s : Finset (Vec × L57K.QVec)} (hs : s ⊆ L57K.pairs M) :
      f s ∈ verts O ↔ s ∈ verts K := by
    rw [kp_v,kverts_mem,F18.JoinApi.mem_verts_orbitC_iff]
    change s.image (decode e) ∈ atoms X T ↔ _
    rw [atom_correspond hM H ρ action u hd hs]
    exact ⟨fun h => ⟨hs,h⟩,And.right⟩
  have maps : Set.MapsTo f (verts K) (verts O) := fun _ hs => (correspond (sub hs)).mpr hs
  have inj : Set.InjOn f (verts K) := by
    intro s hs t ht he
    have eq := congrArg AtomOf.val he
    change s.image (decode e) = t.image (decode e) at eq
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,h⟩ := Finset.mem_image.mp (eq ▸ Finset.mem_image_of_mem (decode e) hz)
      exact J.injOn (sub ht hw) (sub hs hz) h ▸ hw
    · intro hz
      obtain ⟨w,hw,h⟩ := Finset.mem_image.mp (eq.symm ▸ Finset.mem_image_of_mem (decode e) hz)
      exact J.injOn (sub hs hw) (sub ht hz) h ▸ hw
  have surj : Set.SurjOn f (verts K) (verts O) := by
    intro A hA
    have hAtom := (F18.JoinApi.mem_verts_orbitC_iff X T A).mp hA
    have hAv := F18.JoinApi.face_subset_verts X (F16.cpf_isComplex Q.cs Q.chi) _
      (F16.atoms_spec X T _ hAtom).1
    let s := (L57K.pairs M).filter (fun z => decode e z ∈ A.val)
    have ss : s ⊆ L57K.pairs M := Finset.filter_subset _ _
    have E : f s = A := by
      apply F43.Shared.atomOf_eq_iff.mpr
      ext x
      change x ∈ s.image (decode e) ↔ _
      constructor
      · rintro hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hz).2
      · intro hx
        obtain ⟨z,hz,h⟩ := J.surjOn (hAv hx)
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,h ▸ hx⟩,h⟩
    have hmem : f s ∈ verts O := by rw [E]; exact hA
    refine ⟨s,?_,E⟩
    exact (correspond ss).mp hmem
  apply F16.Glue.simpIso_symm K O
  apply F43.Shared.simpIso_of_vmap K O kp_cx (F16.orbitC_isComplex X T (F16.cpf_isComplex Q.cs Q.chi))
    f ⟨maps,inj,surj⟩
  intro S hS
  have hkv : S ⊆ L57K.Kverts M d P := fun s hs => (kp_v _).mp (hS hs)
  have hsub : S.biUnion id ⊆ L57K.pairs M := by
    intro z hz
    obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
    exact sub (hS hs) hz
  have fsub : S.image f ⊆ verts O := by
    intro v hv; obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv; exact maps (hS hs)
  have E : (S.image f).biUnion AtomOf.val = (S.biUnion id).image (decode e) := by
    rw [Finset.image_biUnion, Finset.biUnion_image]
    first
    | rfl
    | apply Finset.biUnion_congr rfl; intro a ha; rfl
    | ext x; simp only [Finset.mem_biUnion, f, id_eq, Finset.mem_image]
  change S ∈ L57K.Kp M d P ↔ S.image f ∈ orbitC X T
  rw [kp_mem,F16.OrbitApi.mem_orbitC_iff,← F16.OrbitApi.verts_orbitC,E,
    coordinate_faces hM H ρ action hd _ hsub]
  exact ⟨fun h => ⟨fsub,h.2⟩, fun h => ⟨hkv,h.2⟩⟩

end Orbits

end
end HXBRIDAux

theorem SMBRID.unitProof_BRID : SMBRID.UNIT_BRID := by
  intro M hM Q δ e H u
  obtain ⟨ρ,_,action⟩ := HXBRIDAux.group_coordinates hM H
  have hd := HXBRIDAux.Model.deg0_isDeg (M := (M : ℤ)) (by exact_mod_cast hM)
  refine ⟨HXBRIDAux.signed ((ρ u).val * _root_.DnCox.negLast (2*M)), _,
    HXBRIDAux.odd_twist (by omega) (ρ u), hd, ?_⟩
  intro inst
  exact HXBRIDAux.bridge_iso hM H ρ action u hd

namespace SMUNCG

open F1 F16 F18 L57C1 L57K

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Cohen-Macaulayness of K(p) with a positive even cycle; the isomorphism of K(p) with the label complex J_(1,1); Cohen-Macaulayness of J_(1,1) without a positive even cycle; the colour exchange: for every even n >= 4, every finite Coxeter system Q of type D_n with a bicolouring, delta the exchange of the two fork ends, F in {S, SR} such that the reflection F fixes the negative simple roots of the fork ends, and every u in W(Q), the twisted orbit-face complex of F o u o delta is Cohen-Macaulay over Z.
Library: CPF, K.
the isomorphism with K(p), black fork ends, SR), `CMEin` (the named input: J_(1,1) is Cohen-Macaulay over Z without a positive even
cycle), `IsDn`, `IsSwap` (type D_n, the exchange of the fork ends), `FixesNeg` (F fixes the negative simple root of the node).
fidelity pending -/
def dnEdge (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 2 ≤ n) ∨ (j + 1 = i ∧ i + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (j + 3 = n ∧ i + 1 = n)

/-- `e` numbers the nodes of `Q` as the simple roots of the root layer (node `i` of `Fin (2M)` is the simple root `a_(i+1)`). -/
def IsDnSwapB (M : ℕ) (Q : CoxFactor) (δ : Equiv.Perm Q.B) (e : Q.B ≃ Fin (2 * M)) : Prop :=
  (∀ i j : Q.B, (i ≠ j → dnEdge (2 * M) (e i) (e j) → Q.M i j = 3) ∧ (i ≠ j → ¬ dnEdge (2 * M) (e i) (e j) → Q.M i j = 2)) ∧
    (∀ i : Q.B, Q.chi.colour i = false ↔ White (M : ℤ) (((e i : ℕ) : ℤ) + 1)) ∧
    (∀ i : Q.B, (e i : ℕ) + 2 = 2 * M → (e (δ i) : ℕ) + 1 = 2 * M) ∧
    (∀ i : Q.B, (e i : ℕ) + 1 = 2 * M → (e (δ i) : ℕ) + 2 = 2 * M) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < 2 * M → δ i = i

def BRIDin : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B) (e : Q.B ≃ Fin (2 * M)), IsDnSwapB M Q δ e → ∀ u : Q.G,
    ∃ (p : SPerm (2 * M)) (d : Vec → Vec → ℤ), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 ∧ IsDeg (M : ℤ) d ∧
      ∀ [LinearOrder (Finset (Vec × QVec))], F16.SimpIso (piece Q (some F16.Refl.SR) u δ) (Kp M d p)

def CMEin : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 →
    ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d →
      ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ) (pos : Fin t → Bool),
        L57ID.IsCycleEnum p cyc L pos → (AI.setE L pos).Nonempty →
        ∀ [LinearOrder (Finset (Vec × QVec))], IsCM (Kp M d p)

def CM0in : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (L57J.Lab t n)],
    AI.ValidType n L pos → AI.setE L pos = ∅ → IsCM (L57J.J11 n L pos)

/-- `e` numbers the nodes of `Q` so that its matrix is the one of `D_n`: 3 on edges, 2 off edges (1 on the diagonal by definition). -/
def IsDn (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) : Prop :=
  ∀ i j : Q.B, i ≠ j → (dnEdge n (e i) (e j) → Q.M i j = 3) ∧ (¬ dnEdge n (e i) (e j) → Q.M i j = 2)

/-- `δ` exchanges the two fork ends `n - 2` and `n - 1` and fixes every other node. -/
def IsSwap (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i : Q.B, (e i : ℕ) + 2 = n → (e (δ i) : ℕ) + 1 = n) ∧ (∀ i : Q.B, (e i : ℕ) + 1 = n → (e (δ i) : ℕ) + 2 = n) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < n → δ i = i

/-- The reflection `F` fixes the negative simple root of the node `k`: `k` is white for `F = S` and black for `F = SR`. -/
def FixesNeg (P : CoxFactor) (F : F16.Refl) (k : P.B) : Prop :=
  P.chi.colour k = (match F with | F16.Refl.S => false | F16.Refl.SR => true)

def UNIT_UNCG : Prop :=
  BRIDin → CMEin → L57ID.IdentStatement → CM0in → TWC.CS →
  ∀ (n : ℕ), 4 ≤ n → n % 2 = 0 → ∀ (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B), IsDn n Q e → IsSwap n Q e δ →
    ∀ F : F16.Refl, (∀ i : Q.B, (e i : ℕ) + 1 = n → FixesNeg Q F i) → ∀ u : Q.G, IsCM (piece Q (some F) u δ)

end SMUNCG

namespace HXUNCGAux

open F1 F16 F18 L57C1 L57K SMUNCG

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

private theorem signProduct {α : Type*} (s : Finset α) (b : α → Bool) :
    ∏ i ∈ s, tsgn (b i) = (-1 : ℚ) ^ (s.filter fun i => b i = false).card := by
  classical
  calc
    _ = ∏ i ∈ s, (if b i = false then (-1 : ℚ) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      cases b i <;> simp [tsgn]
    _ = _ := by rw [← Finset.prod_filter]; simp

private theorem cycleEnumeration {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) (p : SPerm n)
    (hs : ∏ i, tsgn (p.2 i) = -1) :
    ∃ t cyc L pos, @L57ID.IsCycleEnum n t p cyc L pos ∧ AI.ValidType n L pos := by
  classical
  let R := Equiv.Perm.SameCycle.setoid p.1
  let : Fintype (Quotient R) := Fintype.ofFinite _
  let num := Fintype.equivFin (Quotient R)
  let t := Fintype.card (Quotient R)
  let idx (x : Fin n) : Fin t := num (Quotient.mk R x)
  let cyc (i : Fin t) := Finset.univ.filter fun x => idx x = i
  let L (i : Fin t) := (cyc i).card
  let prodSign (i : Fin t) := ∏ x ∈ cyc i, tsgn (p.2 x)
  let pos (i : Fin t) := decide (prodSign i = 1)
  have mem (x : Fin n) (i : Fin t) : x ∈ cyc i ↔ idx x = i := by simp [cyc]
  have nonempty (i : Fin t) : (cyc i).Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (num.symm i)
    exact ⟨x, (mem x i).2 (by simp [idx, hx])⟩
  refine ⟨t, cyc, L, pos, ⟨?_, ?_, ?_, fun _ => rfl, ?_⟩, ?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hx hy => hij (((mem _ _).1 hx).symm.trans ((mem _ _).1 hy))
  · exact fun x => ⟨idx x, (mem _ _).2 rfl⟩
  · intro i
    refine ⟨nonempty i, fun x hx => ?_⟩
    ext y
    rw [mem, ← (mem _ _).1 hx, eq_comm (a := idx y)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change num (Quotient.mk R x) = num (Quotient.mk R y) ↔ _
    rw [num.injective.eq_iff, Quotient.eq]
    change p.1.SameCycle x y ↔ _
    constructor
    · intro h
      simpa only [Equiv.Perm.coe_pow] using h.exists_nat_pow_eq
    · rintro ⟨k, rfl⟩
      simpa only [← Equiv.Perm.coe_pow] using
        (Equiv.Perm.SameCycle.rfl.pow_right : p.1.SameCycle x ((p.1 ^ k) x))
  · intro i
    simp [pos, prodSign]
  · refine ⟨fun i => Finset.card_pos.mpr (nonempty i), hn, he, ?_, ?_⟩
    · simpa [AI.wt, L, cyc] using Finset.sum_fiberwise Finset.univ idx (fun _ => (1 : ℕ))
    · have hp (i : Fin t) : tsgn (pos i) = prodSign i := by
        have hor : prodSign i = 1 ∨ prodSign i = -1 := by
          dsimp [prodSign]
          rw [signProduct]
          exact neg_one_pow_eq_or _ _
        rcases hor with hi | hi <;> norm_num [pos, hi, tsgn]
      have hprod : ∏ i, tsgn (pos i) = -1 := by
        simp_rw [hp]
        exact (Finset.prod_fiberwise Finset.univ idx (fun x => tsgn (p.2 x))).trans hs
      rw [signProduct] at hprod
      have ho := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℚ) ≠ 1)).mp hprod
      have hu : AI.setM L pos ∪ AI.setN L pos = Finset.univ.filter (fun i => pos i = false) := by
        ext i
        simp only [AI.setM, AI.setN, AI.IsM, AI.IsN, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases h : pos i = false <;> simp [h]
        omega
      have hd : Disjoint (AI.setM L pos) (AI.setN L pos) := by
        apply Finset.disjoint_left.mpr
        intro i hm hN
        have h₁ := (Finset.mem_filter.mp hm).2.2
        have h₂ := (Finset.mem_filter.mp hN).2.2
        omega
      rw [← Finset.card_union_of_disjoint hd, hu]
      exact Nat.odd_iff.mp ho

private theorem blackDiagram {M : ℕ} (hM : 2 ≤ M) (Q : CoxFactor) (e : Q.B ≃ Fin (2 * M))
    (δ : Equiv.Perm Q.B) (hd : IsDn (2 * M) Q e) (hs : IsSwap (2 * M) Q e δ)
    (hb : ∀ i : Q.B, (e i : ℕ) + 1 = 2 * M → FixesNeg Q .SR i) :
    IsDnSwapB M Q δ e := by
  refine ⟨fun i j => ⟨fun h => (hd i j h).1, fun h => (hd i j h).2⟩, ?_, hs⟩
  let good (i : Q.B) := Q.chi.colour i = false ↔ White (M : ℤ) (((e i : ℕ) : ℤ) + 1)
  have step {i j : Q.B} (a : (coxeterGraph Q.M).Adj i j) (hi : good i) : good j := by
    have hij := (coxeterGraph Q.M).ne_of_adj a
    have ed : dnEdge (2 * M) (e i) (e j) := by
      by_contra h
      have hm := (hd i j hij).2 h
      rcases (SimpleGraph.fromRel_adj _ i j).mp a with ⟨_, h' | h'⟩
      · exact h' hm
      · exact h' (by rw [Q.M.symmetric]; exact hm)
    have hc := F16.Glue.colour_ne_of_adj Q.chi a
    have toggle : White (M : ℤ) (((e j : ℕ) : ℤ) + 1) ↔ ¬ White (M : ℤ) (((e i : ℕ) : ℤ) + 1) := by
      unfold dnEdge at ed
      unfold White
      omega
    have flip (x y : Bool) (h : x ≠ y) : y = false ↔ ¬ x = false := by
      cases x <;> cases y <;> simp_all
    exact (flip _ _ hc).trans ((not_congr hi).trans toggle.symm)
  let a : Q.B := e.symm ⟨2 * M - 1, by omega⟩
  have ha : (e a : ℕ) + 1 = 2 * M := by simp [a]; omega
  have hba : Q.chi.colour a = true := hb a ha
  have hga : good a := by
    change Q.chi.colour a = false ↔ _
    rw [hba]
    simp only [Bool.true_eq_false, false_iff]
    rintro ⟨_, _, h⟩
    omega
  have walk {i j : Q.B} (w : (coxeterGraph Q.M).Walk i j) : good i → good j := by
    induction w with
    | nil => exact id
    | cons adj _ ih => exact fun h => ih (step adj h)
  intro j
  obtain ⟨w⟩ := Q.irr.2.preconnected a j
  exact walk w hga

private theorem blackCM (brid : BRIDin) (cme : CMEin) (ident : L57ID.IdentStatement)
    (cm0 : CM0in) {M : ℕ} (hM : 2 ≤ M) (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (e : Q.B ≃ Fin (2 * M)) (hd : IsDnSwapB M Q δ e) (u : Q.G) :
    IsCM (piece Q (some .SR) u δ) := by
  classical
  let : LinearOrder (Finset (Vec × QVec)) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨p, d, hs, hdeg, iso⟩ := brid M hM Q δ e hd u
  apply (F16.Glue.simpIso_isCM _ _ iso).mpr
  obtain ⟨t, cyc, L, pos, hc, hv⟩ := cycleEnumeration (by omega) (by omega) p hs
  by_cases h : (AI.setE L pos).Nonempty
  · exact cme M hM p hs d hdeg t cyc L pos hc h
  · let : LinearOrder (L57J.Lab t (2 * M)) := IsWellOrder.linearOrder WellOrderingRel
    apply (F11.simpIso_isCM _ _ (ident M hM p hs d hdeg t cyc L pos hc)).mpr
    exact cm0 _ t L pos hv (Finset.not_nonempty_iff_eq_empty.mp h)

private theorem diagramInvolution {M : ℕ} (Q : CoxFactor) (δ : Equiv.Perm Q.B)
    (e : Q.B ≃ Fin (2 * M)) (hd : IsDnSwapB M Q δ e) : TWM.IsColDiagInv Q.cs Q.chi δ := by
  obtain ⟨hm, hc, hleft, hright, hfixed⟩ := hd
  have positions (i : Q.B) :
      ((e i : ℕ) + 2 = 2 * M ∧ (e (δ i) : ℕ) + 1 = 2 * M) ∨
      ((e i : ℕ) + 1 = 2 * M ∧ (e (δ i) : ℕ) + 2 = 2 * M) ∨
      ((e i : ℕ) + 2 < 2 * M ∧ (e (δ i) : ℕ) = (e i : ℕ)) := by
    by_cases hl : (e i : ℕ) + 2 = 2 * M
    · exact Or.inl ⟨hl, hleft i hl⟩
    by_cases hr : (e i : ℕ) + 1 = 2 * M
    · exact Or.inr (Or.inl ⟨hr, hright i hr⟩)
    have hi := (e i).isLt
    have hf : (e i : ℕ) + 2 < 2 * M := by omega
    exact Or.inr (Or.inr ⟨hf, by rw [hfixed i hf]⟩)
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      simp
    have hδ := δ.injective.ne hij
    have edges : dnEdge (2 * M) (e (δ i)) (e (δ j)) ↔ dnEdge (2 * M) (e i) (e j) := by
      have hi := positions i
      have hj := positions j
      unfold dnEdge
      omega
    by_cases adj : dnEdge (2 * M) (e i) (e j)
    · exact ((hm _ _).1 hδ (edges.mpr adj)).trans ((hm i j).1 hij adj).symm
    · exact ((hm _ _).2 hδ (adj ∘ edges.mp)).trans ((hm i j).2 hij adj).symm
  constructor
  · intro i
    have hw : White (M : ℤ) (((e (δ i) : ℕ) : ℤ) + 1) ↔ White (M : ℤ) (((e i : ℕ) : ℤ) + 1) := by
      have h := positions i
      unfold White
      omega
    have hh := ((hc (δ i)).trans hw).trans (hc i).symm
    have same (x y : Bool) (h : x = false ↔ y = false) : x = y := by
      cases x <;> cases y <;> simp_all
    exact same _ _ hh
  · ext i
    apply e.injective
    apply Fin.ext
    change (e (δ (δ i)) : ℕ) = (e i : ℕ)
    have hi := positions i
    have hj := positions (δ i)
    omega

private theorem atomNeg_injective (B : Type) :
    Function.Injective (@TWC.atomNeg B) := by
  classical
  apply Function.LeftInverse.injective (g := @TWC.atomNeg B)
  rintro ⟨s⟩
  change AtomOf.mk ((s.image TWC.negPt).image TWC.negPt) = AtomOf.mk s
  congr 1
  rw [Finset.image_image]
  have hinv (v : CPFVtx B) : TWC.negPt (TWC.negPt v) = v := by
    cases v
    simp [TWC.negPt]
  rw [show TWC.negPt ∘ TWC.negPt = (id : CPFVtx B → CPFVtx B) from funext hinv, Finset.image_id]

private theorem fixedForkCM (brid : BRIDin) (cme : CMEin) (ident : L57ID.IdentStatement)
    (cm0 : CM0in) (cs : TWC.CS) {M : ℕ} (hM : 2 ≤ M) (Q : CoxFactor)
    (e : Q.B ≃ Fin (2 * M)) (δ : Equiv.Perm Q.B) (hd : IsDn (2 * M) Q e)
    (hs : IsSwap (2 * M) Q e δ) (F : Refl)
    (hb : ∀ i : Q.B, (e i : ℕ) + 1 = 2 * M → FixesNeg Q F i) (u : Q.G) :
    IsCM (piece Q (some F) u δ) := by
  classical
  cases F with
  | SR => exact blackCM brid cme ident cm0 hM Q δ e (blackDiagram hM Q e δ hd hs hb) u
  | S =>
    let P : CoxFactor := { Q with chi := TWC.chiBar Q.chi }
    have hb' (i : P.B) (hi : (e i : ℕ) + 1 = 2 * M) : FixesNeg P .SR i := by
      have h : Q.chi.colour i = false := hb i hi
      change (!Q.chi.colour i) = true
      simp [h]
    have hp := blackDiagram hM P e δ hd hs hb'
    have cm := blackCM brid cme ident cm0 hM P δ e hp u
    have inv := diagramInvolution P δ e hp
    have invQ : TWM.IsColDiagInv Q.cs Q.chi δ := by
      refine ⟨inv.1, fun i => ?_, inv.2.2⟩
      have hi := inv.2.1 i
      change (!Q.chi.colour (δ i)) = (!Q.chi.colour i) at hi
      simpa using hi
    have faces := (cs Q.B Q.G Q.M Q.cs Q.chi .SR δ u Q.irr invQ).1
    let f : AtomOf (CPFVtx Q.B) ↪ AtomOf (CPFVtx Q.B) := ⟨TWC.atomNeg, atomNeg_injective _⟩
    have iso := F11.Iso.simpIso_image f (piece P (some .SR) u δ) cm.1
    have imageCM := (F11.simpIso_isCM _ _ iso).mp cm
    change IsCM (TWM.Ktw Q.cs Q.chi (TWC.swapF .SR) u δ)
    rw [← faces]
    have hf (s : Finset (AtomOf (CPFVtx Q.B))) : s.map f = s.image TWC.atomNeg :=
      Finset.map_eq_image _ _
    rw [show Finset.map f = (fun s => s.image TWC.atomNeg) from funext hf] at imageCM
    exact imageCM

end HXUNCGAux

theorem SMUNCG.unitProof_UNCG : SMUNCG.UNIT_UNCG := by
  intro brid cme ident cm0 cs n hn he
  obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
  exact HXUNCGAux.fixedForkCM brid cme ident cm0 cs (by omega : 2 ≤ M)

namespace SMESTY

open F1 F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Relative to the classification of the finite irreducible Coxeter systems (a cited named input): let Q be a finite irreducible Coxeter system with a bicolouring and delta a diagram involution that keeps the colours, is not the identity and is not the opposition involution of Q. Then Q has type D_n with n even, n >= 4, and delta exchanges the two end nodes of the fork and fixes the other nodes, for a suitable numbering of the nodes.
Library: CPF.
`dnEdge`, `IsDn` and `IsSwap` (the diagram D_n, a numbering of the nodes, the exchange of the fork ends).
fidelity pending -/
def dnEdge (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 2 ≤ n) ∨ (j + 1 = i ∧ i + 2 ≤ n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (j + 3 = n ∧ i + 1 = n)

/-- `e` numbers the nodes of `Q` so that its matrix is the one of `D_n`: 3 on edges, 2 off edges (1 on the diagonal by definition). -/
def IsDn (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) : Prop :=
  ∀ i j : Q.B, i ≠ j → (dnEdge n (e i) (e j) → Q.M i j = 3) ∧ (¬ dnEdge n (e i) (e j) → Q.M i j = 2)

/-- `δ` exchanges the two fork ends `n - 2` and `n - 1` and fixes every other node. -/
def IsSwap (n : ℕ) (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i : Q.B, (e i : ℕ) + 2 = n → (e (δ i) : ℕ) + 1 = n) ∧ (∀ i : Q.B, (e i : ℕ) + 1 = n → (e (δ i) : ℕ) + 2 = n) ∧
    ∀ i : Q.B, (e i : ℕ) + 2 < n → δ i = i

def UNIT_ESTY : Prop :=
  UCore.CLASS → ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 →
    (¬ ∀ i : Q.B, δ i = F16.opp Q.cs Set.univ i) →
      ∃ (n : ℕ) (e : Q.B ≃ Fin n), 4 ≤ n ∧ n % 2 = 0 ∧ IsDn n Q e ∧ IsSwap n Q e δ

end SMESTY

namespace HXESTYAux

open F18 UCore SMESTY
open scoped BigOperators

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

abbrev Diagram {n : ℕ} (M : Fin n → Fin n → ℕ) (p : Equiv.Perm (Fin n)) :=
  ∀ i j, M (p i) (p j) = M i j

def transport {α : Type} {n : ℕ} (e : α ≃ Fin n) (p : Equiv.Perm α) : Equiv.Perm (Fin n) :=
  (e.symm.trans p).trans e

lemma transport_at {α : Type} {n : ℕ} (e : α ≃ Fin n) (p : Equiv.Perm α) (i : α) :
    transport e p (e i) = e (p i) := by simp [transport]

lemma entry_at (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M)) (i j : Q.B) :
    Q.M i j = T.entry (e i) (e j) := by
  simpa only [CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply] using hm (e i) (e j)

lemma transported_diagram (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M)) (p : Equiv.Perm Q.B)
    (h : ∀ i j, Q.M (p i) (p j) = Q.M i j) : Diagram T.entry (transport e p) := by
  intro i j
  simpa [entry_at Q e hm, transport] using h (e.symm i) (e.symm j)

lemma cannot_cross (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M)) (p : Equiv.Perm Q.B) (h : IsColDiag Q p) :
    ∀ i, T.entry i (transport e p i) ≤ 2 := by
  intro i
  let x := e.symm i
  have ent : Q.M x (p x) = T.entry i (transport e p i) := by
    simpa [x, transport] using entry_at Q e hm x (p x)
  by_contra! hg
  have ne : x ≠ p x := by
    intro eq
    rw [← ent, ← eq, Q.M.diagonal] at hg
    omega
  have hc := F16.Glue.colour_ne_of_adj Q.chi (F8.PD.coxeterGraph_adj_iff.mpr
    ⟨ne, fun h2 => by omega⟩)
  exact hc (h.2 x).symm

abbrev FixedVector {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Fin n → ℕ) :=
  ∀ i, v (p i) = v i

lemma propagate {n : ℕ} {M : Fin n → Fin n → ℕ} {p : Equiv.Perm (Fin n)}
    (hp : Diagram M p) (v w : Fin n → ℕ) (hv : FixedVector p v)
    (hw : ∀ i, w i = ∑ j, (M i j - 2) * v j) : FixedVector p w := by
  intro i
  rw [hw, hw, ← Equiv.sum_comp p (fun j => (M (p i) j - 2) * v j)]
  simp only [hp, hv]

lemma E8_fixed (p : Equiv.Perm (Fin 8)) (hp : Diagram CoxeterMatrix.E₈ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 1, 2, 3, 2, 2, 2, 1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1, 1, 2, 3, 2, 2, 2, 1] ![2, 3, 4, 5, 5, 4, 3, 2] h1 (by decide)
  have h3 := propagate hp ![2, 3, 4, 5, 5, 4, 3, 2] ![4, 5, 7, 12, 9, 8, 6, 3] h2 (by decide)
  have inj : Function.Injective (![4, 5, 7, 12, 9, 8, 6, 3] : Fin 8 → ℕ) := by
    change ∀ ⦃i j : Fin 8⦄, _ → i = j
    decide
  exact fun i => inj (h3 i)

lemma E7_fixed (p : Equiv.Perm (Fin 7)) (hp : Diagram CoxeterMatrix.E₇ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 1, 2, 3, 2, 2, 1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1, 1, 2, 3, 2, 2, 1] ![2, 3, 4, 5, 5, 3, 2] h1 (by decide)
  have h3 := propagate hp ![2, 3, 4, 5, 5, 3, 2] ![4, 5, 7, 12, 8, 7, 3] h2 (by decide)
  have h4 := propagate hp ![4, 5, 7, 12, 8, 7, 3] ![7, 12, 16, 20, 19, 11, 7] h3 (by decide)
  have h5 := propagate hp ![7, 12, 16, 20, 19, 11, 7] ![16, 20, 27, 47, 31, 26, 11] h4 (by decide)
  have inj : Function.Injective (![16, 20, 27, 47, 31, 26, 11] : Fin 7 → ℕ) := by
    change ∀ ⦃i j : Fin 7⦄, _ → i = j
    decide
  exact fun i => inj (h5 i)

lemma E6_fixed (p : Equiv.Perm (Fin 6)) (hp : Diagram CoxeterMatrix.E₆ p)
    (h0 : p 0 = 0) : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 1, 2, 3, 2, 1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1, 1, 2, 3, 2, 1] ![2, 3, 4, 5, 4, 2] h1 (by decide)
  have h3 := propagate hp ![2, 3, 4, 5, 4, 2] ![4, 5, 7, 11, 7, 4] h2 (by decide)
  have chk : ∀ i j : Fin 6, (![4, 5, 7, 11, 7, 4] : Fin 6 → ℕ) j = ![4, 5, 7, 11, 7, 4] i → CoxeterMatrix.E₆ 0 j = CoxeterMatrix.E₆ 0 i → j = i := by decide
  intro i
  exact chk _ _ (h3 i) (by simpa only [h0] using hp 0 i)

lemma F4_fixed (p : Equiv.Perm (Fin 4)) (hp : Diagram CoxeterMatrix.F₄ p)
    (hc : ∀ i, CoxeterMatrix.F₄ i (p i) ≤ 2) : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 3, 3, 1] (fun _ => rfl) (by decide)
  have fixed : p 1 = 1 := by
    have chk : ∀ b : Fin 4, (![1, 3, 3, 1] : Fin 4 → ℕ) b = 3 → CoxeterMatrix.F₄ 1 b ≤ 2 → b = 1 := by decide
    exact chk _ (h1 1) (hc 1)
  have chk : ∀ i j : Fin 4, (![1, 3, 3, 1] : Fin 4 → ℕ) j = ![1, 3, 3, 1] i → CoxeterMatrix.F₄ 1 j = CoxeterMatrix.F₄ 1 i → j = i := by decide
  intro i
  exact chk _ _ (h1 i) (by simpa only [fixed] using hp 1 i)

lemma H3_fixed (p : Equiv.Perm (Fin 3)) (hp : Diagram CoxeterMatrix.H₃ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 4, 3] (fun _ => rfl) (by decide)
  have inj : Function.Injective (![1, 4, 3] : Fin 3 → ℕ) := by
    change ∀ ⦃i j : Fin 3⦄, _ → i = j
    decide
  exact fun i => inj (h1 i)

lemma H4_fixed (p : Equiv.Perm (Fin 4)) (hp : Diagram CoxeterMatrix.H₄ p)
    : ∀ i, p i = i := by
  have h1 := propagate hp (fun _ => 1) ![1, 2, 4, 3] (fun _ => rfl) (by decide)
  have inj : Function.Injective (![1, 2, 4, 3] : Fin 4 → ℕ) := by
    change ∀ ⦃i j : Fin 4⦄, _ → i = j
    decide
  exact fun i => inj (h1 i)

lemma E6_end (p : Equiv.Perm (Fin 6)) (hp : Diagram CoxeterMatrix.E₆ p) : p 0 = 0 ∨ p 0 = 5 := by
  have h1 := propagate hp (fun _ => 1) ![1,1,2,3,2,1] (fun _ => rfl) (by decide)
  have h2 := propagate hp ![1,1,2,3,2,1] ![2,3,4,5,4,2] h1 (by decide)
  have chk : ∀ j : Fin 6, (![2,3,4,5,4,2] : Fin 6 → ℕ) j = 2 → j = 0 ∨ j = 5 := by decide
  exact chk _ (h2 0)

lemma I2_fixed (k : ℕ) (hk : 3 ≤ k) (p : Equiv.Perm (Fin 2))
    (hc : ∀ i, (TypeName.I2 k).entry i (p i) ≤ 2) : ∀ i, p i = i := by
  intro i
  by_contra h
  have h' : i ≠ p i := Ne.symm h
  have hh := hc i
  simp [TypeName.entry, i2Entry, h'] at hh
  omega

lemma path_shape {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n))
    (step : ∀ i j : Fin n, i.val + 1 = j.val →
      (p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) :
    (∀ i, p i = i) ∨ (∀ i, (p i).val + i.val + 1 = n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have inc : Monotone (fun i : Fin (m+1) => i.val + (p i).val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    have h := step k.castSucc k.succ rfl
    change k.val + (p k.castSucc).val ≤ k.val + 1 + (p k.succ).val
    omega
  have dec : Monotone (fun i : Fin (m+1) => i.val + (m - (p i).val)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    have h := step k.castSucc k.succ rfl
    change k.val + (m - (p k.castSucc).val) ≤ k.val + 1 + (m - (p k.succ).val)
    omega
  let x := p.symm 0
  let y := p.symm (Fin.last m)
  have hx : (p x).val = 0 := by simp [x]
  have hy : (p y).val = m := by simp [y]
  rcases le_total x y with h | h
  · left
    have hxy := dec h
    change x.val + (m - (p x).val) ≤ y.val + (m - (p y).val) at hxy
    have bounds : x.val = 0 ∧ y.val = m := by have := y.isLt; omega
    intro i
    have hil : x ≤ i := by change x.val ≤ i.val; omega
    have hir : i ≤ y := by change i.val ≤ y.val; have := i.isLt; omega
    have hl := dec hil
    have hr := dec hir
    dsimp only at hl hr
    apply Fin.ext
    have := (p i).isLt
    omega
  · right
    have hxy := inc h
    change y.val + (p y).val ≤ x.val + (p x).val at hxy
    have bounds : y.val = 0 ∧ x.val = m := by have := x.isLt; omega
    intro i
    have hil : y ≤ i := by change y.val ≤ i.val; omega
    have hir : i ≤ x := by change i.val ≤ x.val; have := i.isLt; omega
    have hl := inc hil
    have hr := inc hir
    dsimp only at hl hr
    omega

def bval (n i j : ℕ) : ℕ := if i=j then 1 else if
    i=n-1 ∧ j=n-2 ∨ j=n-1 ∧ i=n-2 then 4 else if j+1=i ∨ i+1=j then 3 else 2

lemma A_shape {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) (hp : Diagram (TypeName.A n).entry p) :
    (∀ i, p i = i) ∨ (∀ i, (p i).val + i.val + 1 = n) := by
  apply path_shape hn p
  intro i j hij
  have h := hp i j
  change (if p i = p j then 1 else if (p j).val+1=(p i).val ∨ (p i).val+1=(p j).val then 3 else 2) = (if i=j then 1 else if j.val+1=i.val ∨ i.val+1=j.val then 3 else 2) at h
  simp only [Fin.ext_iff] at h
  split_ifs at h <;> omega

lemma B_fixed {n : ℕ} (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (hp : Diagram (TypeName.B n).entry p)
    (hc : ∀ i, (TypeName.B n).entry i (p i) ≤ 2) : ∀ i, p i = i := by
  have shape := path_shape (by omega : 0 < n) p (by
    intro i j hij
    have h := hp i j
    change (if p i=p j then 1 else if (p i).val=n-1 ∧ (p j).val=n-2 ∨ (p j).val=n-1 ∧ (p i).val=n-2 then 4 else if (p j).val+1=(p i).val ∨ (p i).val+1=(p j).val then 3 else 2) = (if i=j then 1 else if i.val=n-1 ∧ j.val=n-2 ∨ j.val=n-1 ∧ i.val=n-2 then 4 else if j.val+1=i.val ∨ i.val+1=j.val then 3 else 2) at h
    simp only [Fin.ext_iff] at h
    split_ifs at h <;> omega)
  rcases shape with h | h
  · exact h
  · let x : Fin n := ⟨n-1, by omega⟩
    let y : Fin n := ⟨n-2, by omega⟩
    have hx := h x
    have hy := h y
    have pair := hp x y
    have cross := hc x
    simp only [TypeName.entry, CoxeterMatrix.B, Matrix.of_apply, Fin.ext_iff] at pair cross
    change (p x).val + (n-1) + 1 = n at hx
    change (p y).val + (n-2) + 1 = n at hy
    have xv : x.val = n-1 := rfl
    have yv : y.val = n-2 := rfl
    have bottom : (if x.val = y.val then 1 else if
        x.val = n-1 ∧ y.val = n-2 ∨ y.val = n-1 ∧ x.val = n-2 then 4 else
        if y.val + 1 = x.val ∨ x.val + 1 = y.val then 3 else 2) = 4 := by
      split_ifs <;> omega
    rw [bottom] at pair
    exfalso
    change bval n (p x).val (p y).val = 4 at pair
    unfold bval at pair
    split_ifs at pair <;> try omega
    all_goals split_ifs at cross <;> omega

def cartan (l : ℕ) : ℤ := if l = 1 then 2 else if l = 3 then -1 else 0

lemma cartan_real {l : ℕ} (hl : l = 1 ∨ l = 2 ∨ l = 3) :
    (cartan l : ℝ) = 2 * -Real.cos (Real.pi / l) := by
  rcases hl with rfl | rfl | rfl <;> norm_num [cartan, Real.cos_pi_div_two, Real.cos_pi_div_three]

lemma opp_obstruction (Q : CoxFactor) {T : TypeName} (e : Q.B ≃ Fin T.rank)
    (hm : HasEntries T (CoxeterMatrix.reindex e Q.M))
    (hlabels : ∀ i j, T.entry i j = 1 ∨ T.entry i j = 2 ∨ T.entry i j = 3)
    (t : ℤ) (z : Fin T.rank → ℤ)
    (hz : ∀ i, t ∣ ∑ j, cartan (T.entry i j) * z j)
    (a : Fin T.rank) (ha : ¬ t ∣ 2 * z a) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  classical
  let v : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun j => (z (e j) : ℝ))
  let rep := F8.CoxeterSystem.geometricRepresentation Q.cs
  have vv (i : Fin T.rank) : v (e.symm i) = (z i : ℝ) := by simp [v]
  have coset (w : Q.G) : ∀ i, ∃ b : ℤ, rep w v (e.symm i) = ((z i + t * b : ℤ) : ℝ) := by
    induction w using Q.cs.simple_induction_left with
    | one => intro i; refine ⟨0, ?_⟩; simpa [rep] using vv i
    | mul_simple_left w x ih =>
      choose b hb using ih
      let u := rep w v
      let r := e x
      let c := fun j => cartan (T.entry r j)
      obtain ⟨d, hd⟩ := hz r
      let m := d + ∑ j, c j * b j
      have prod : (∑ j, c j * (z j + t * b j)) = t * m := by
        dsimp only [m]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        change (∑ j, cartan (T.entry r j) * z j) + _ = _
        rw [hd, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have form : 2 * F8.CoxeterMatrix.geometricForm Q.M (Finsupp.single x 1) u = ((t * m : ℤ) : ℝ) := by
        simp only [F8.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by intro j; simp)]
        simp only [smul_eq_mul, Finset.mul_sum]
        rw [← Equiv.sum_comp e.symm, ← prod, Int.cast_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hc := cartan_real (hlabels r j)
        have hxj : Q.M x (e.symm j) = T.entry r j := by simpa [r] using entry_at Q e hm x (e.symm j)
        simp only [u, hb, Int.cast_mul, Int.cast_add, c, hxj, hc]
        ring
      have refl_eq : rep (Q.cs.simple x) u =
          u - (2 * F8.CoxeterMatrix.geometricForm Q.M (Finsupp.single x 1) u) • Finsupp.single x 1 := by
        have hs : rep (Q.cs.simple x) = F8.CoxeterMatrix.geometricReflection Q.M x :=
          Q.cs.lift_apply_simple (F8.CoxeterMatrix.isLiftable_geometricReflection Q.M) x
        rw [hs]
        simp only [F8.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_eq_mul]
      intro i
      by_cases hi : x = e.symm i
      · refine ⟨b i - m, ?_⟩
        rw [map_mul, Module.End.mul_apply]
        change (rep (Q.cs.simple x) u) _ = _
        rw [refl_eq, form]
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, if_pos hi,
          smul_eq_mul, mul_one, u, hb, Int.cast_sub, Int.cast_add, Int.cast_mul]
        ring
      · refine ⟨b i, ?_⟩
        rw [map_mul, Module.End.mul_apply]
        change (rep (Q.cs.simple x) u) _ = _
        rw [refl_eq]
        simpa [Finsupp.single_apply, hi, Ne.symm hi, u] using hb i
  intro fix
  have eq : F52.Shared.oppPerm Q = Equiv.refl Q.B := by
    ext j
    apply e.injective
    simpa only [transport_at, Equiv.refl_apply] using fix (e j)
  have opp := F52.Shared.neg_longest_eq_mapDomain Q v
  rw [eq] at opp
  have eval := congrArg (fun f : Q.B →₀ ℝ => f (e.symm a)) opp
  change -(rep (F16.longest Q.cs Set.univ) v (e.symm a)) = _ at eval
  rw [Finsupp.mapDomain_equiv_apply] at eval
  change - (rep (F16.longest Q.cs Set.univ) v (e.symm a)) = v (e.symm a) at eval
  obtain ⟨b, hb⟩ := coset (F16.longest Q.cs Set.univ) a
  rw [hb, vv] at eval
  have iz : -(z a + t*b) = z a := by exact_mod_cast eval
  apply ha
  exact ⟨-b, by rw [mul_neg]; linarith⟩

lemma E6_opp (Q : CoxFactor) (e : Q.B ≃ Fin 6)
    (hm : HasEntries .E6 (CoxeterMatrix.reindex e Q.M)) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  let z : Fin 6 → ℤ := ![1,0,2,0,-2,-1]
  have labels : ∀ i j : Fin 6, CoxeterMatrix.E₆ i j = 1 ∨ CoxeterMatrix.E₆ i j = 2 ∨ CoxeterMatrix.E₆ i j = 3 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hz : ∀ i : Fin 6, (3:ℤ) ∣ ∑ j : Fin 6, cartan (CoxeterMatrix.E₆ i j) * z j := by decide
  apply opp_obstruction (T := .E6) Q e hm labels 3 z hz (0 : Fin 6)
  decide

def spike {n : ℕ} (k : ℕ) (x : ℤ) (j : Fin n) : ℤ := if j.val = k then x else 0

lemma sum_spike {n k : ℕ} (hk : k < n) (x : ℤ) : (∑ j : Fin n, spike k x j) = x := by
  have h (j : Fin n) : spike k x j = if j = ⟨k,hk⟩ then x else 0 := by simp [spike, Fin.ext_iff]
  simp [h]

lemma A_row {n : ℕ} (i : Fin n) : (∑ j : Fin n, cartan (CoxeterMatrix.A n i j) * ((j.val : ℤ)+1)) =
    (if i.val+1=n then (n:ℤ)+1 else 0) := by
  let k := i.val
  have row (j : Fin n) : cartan (CoxeterMatrix.A n i j) * ((j.val : ℤ)+1) =
      spike k (2*((k:ℤ)+1)) j +
      (if 0 < k then spike (k-1) (-(k:ℤ)) j else 0) +
      (if k+1 < n then spike (k+1) (-((k:ℤ)+2)) j else 0) := by
    simp only [cartan, CoxeterMatrix.A, Matrix.of_apply, spike, Fin.ext_iff, k]
    split_ifs <;> omega
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_spike i.isLt]
  by_cases hl : 0 < k <;> by_cases hr : k+1 < n
  all_goals simp only [hl, hr, ↓reduceIte, Finset.sum_const_zero]
  all_goals try rw [sum_spike (show k-1 < n by dsimp [k]; have := i.isLt; omega)]
  all_goals try rw [sum_spike (show k+1 < n by omega)]
  all_goals dsimp [k] at *; split_ifs <;> have := i.isLt <;> omega

lemma A_opp (Q : CoxFactor) {n : ℕ} (hn : 2 ≤ n) (e : Q.B ≃ Fin n)
    (hm : HasEntries (.A n) (CoxeterMatrix.reindex e Q.M)) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  have labels : ∀ i j : Fin n, CoxeterMatrix.A n i j = 1 ∨ CoxeterMatrix.A n i j = 2 ∨ CoxeterMatrix.A n i j = 3 := by
    intro i j
    simp only [CoxeterMatrix.A, Matrix.of_apply]
    split_ifs <;> omega
  have hz (i : Fin n) : (n:ℤ)+1 ∣ ∑ j : Fin n, cartan (CoxeterMatrix.A n i j) * ((j.val:ℤ)+1) := by
    rw [A_row i]
    split <;> simp
  refine opp_obstruction (T := .A n) Q e hm labels ((n:ℤ)+1) (fun i => (i.val:ℤ)+1) hz (⟨0, by omega⟩ : Fin n) ?_
  change ¬ (n:ℤ)+1 ∣ 2*(0+1)
  norm_num
  intro h
  have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
  omega

def spin (n k : ℕ) : ℤ :=
  if k+2 = n then (n:ℤ)-2 else if k+1 = n then (n:ℤ) else 2*((k:ℤ)+1)

lemma D_row {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (∑ j, cartan (dEntry n i j) * spin n j.val) = if i.val+1=n then 4 else 0 := by
  let k := i.val
  have row (j : Fin n) : cartan (dEntry n i j) * spin n j.val =
      spike k (2 * spin n k) j +
      (if 0 < k ∧ k+1 < n then spike (k-1) (-spin n (k-1)) j else 0) +
      (if k+2 < n then spike (k+1) (-spin n (k+1)) j else 0) +
      (if k+3 = n then spike (n-1) (-spin n (n-1)) j else 0) +
      (if k+1 = n then spike (n-3) (-spin n (n-3)) j else 0) := by
    simp only [cartan, dEntry, spike, Fin.ext_iff, k]
    grind
  simp_rw [row]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_spike i.isLt, sum_spike (show k-1<n by dsimp [k]; have := i.isLt; omega),
    sum_spike (show n-1<n by omega), sum_spike (show n-3<n by omega)]
  by_cases hr : k+2<n
  · rw [if_pos hr, sum_spike (by omega : k+1<n)]
    simp only [spin, k] at *
    split_ifs <;> omega
  · rw [if_neg hr]
    simp only [spin, k] at *
    split_ifs <;> omega

lemma D_opp (Q : CoxFactor) {n : ℕ} (hn : 4 ≤ n) (hodd : n%2 ≠ 0) (e : Q.B ≃ Fin n)
    (hm : HasEntries (.D n) (CoxeterMatrix.reindex e Q.M)) :
    ¬ ∀ i, transport e (F52.Shared.oppPerm Q) i = i := by
  have labels : ∀ i j : Fin n, dEntry n i j = 1 ∨ dEntry n i j = 2 ∨ dEntry n i j = 3 := by
    intro i j
    unfold dEntry
    split_ifs <;> omega
  have hz (i : Fin n) : (4:ℤ) ∣ ∑ j : Fin n, cartan (dEntry n i j) * spin n j.val := by
    rw [D_row hn i]
    split <;> decide
  refine opp_obstruction (T := .D n) Q e hm labels 4 (fun i => spin n i.val) hz (⟨n-2, by omega⟩ : Fin n) ?_
  change ¬ 4 ∣ 2 * spin n (n-2)
  rw [spin, if_pos (by omega)]
  omega

def forkFlip (n k : ℕ) : ℕ := if k+2=n then n-1 else if k+1=n then n-2 else k

lemma three_neighbors {n b x y z : ℕ} (hb : b<n) (hx : x<n) (hy : y<n) (hz : z<n)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (ex : dnEdge n b x) (ey : dnEdge n b y) (ez : dnEdge n b z) : b+3=n := by
  unfold dnEdge at *
  omega

local instance (n i j : ℕ) : Decidable (dnEdge n i j) := by unfold dnEdge; infer_instance

lemma diagram_edges {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Diagram (dEntry n) p)
    {i j : Fin n} (h : dnEdge n i.val j.val) : dnEdge n (p i).val (p j).val := by
  have eq := hp i j
  change (if p i = p j then 1 else if dnEdge n (p i).val (p j).val then 3 else 2) =
    (if i = j then 1 else if dnEdge n i.val j.val then 3 else 2) at eq
  have ne : i ≠ j := by rintro rfl; unfold dnEdge at h; omega
  simp only [ne, p.injective.ne ne, if_false, if_pos h] at eq
  split at eq <;> simp_all

set_option maxHeartbeats 2400000 in
lemma D_shape {n : ℕ} (hn : 5 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : Diagram (dEntry n) p) (hne : ¬ ∀ i, p i = i) :
    ∀ i, (p i).val = forkFlip n i.val := by
  let f (k : ℕ) := if hk : k<n then (p ⟨k,hk⟩).val else k
  have atFin (i : Fin n) : f i.val = (p i).val := by simp [f, i.isLt]
  have bound {k : ℕ} (hk : k<n) : f k < n := by simp [f, hk]
  have inj {i j : ℕ} (hi : i<n) (hj : j<n) : f i = f j → i=j := by
    intro e
    have eq : p ⟨i,hi⟩ = p ⟨j,hj⟩ := Fin.ext (by simpa [f, hi, hj] using e)
    exact congrArg Fin.val (p.injective eq)
  have ed {i j : ℕ} (hi : i<n) (hj : j<n) (h : dnEdge n i j) : dnEdge n (f i) (f j) := by
    simpa [f, hi, hj] using diagram_edges p hp (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) h
  let a := n-4
  let b := n-3
  let l := n-2
  let r := n-1
  let c := n-5
  have nums : a+4=n ∧ b+3=n ∧ l+2=n ∧ r+1=n ∧ c+5=n := by dsimp [a,b,l,r,c]; omega
  have ebA : dnEdge n (f b) (f a) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have ebL : dnEdge n (f b) (f l) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have ebR : dnEdge n (f b) (f r) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have eaC : dnEdge n (f a) (f c) := ed (by omega) (by omega) (by unfold dnEdge; omega)
  have distinct (i j : ℕ) (hi : i<n) (hj : j<n) (hij : i≠j) : f i ≠ f j := fun h => hij (inj hi hj h)
  have hal := distinct a l (by omega) (by omega) (by omega)
  have har := distinct a r (by omega) (by omega) (by omega)
  have hlr := distinct l r (by omega) (by omega) (by omega)
  have hbc := distinct b c (by omega) (by omega) (by omega)
  have hb := three_neighbors (bound (show b<n by omega)) (bound (by omega))
    (bound (by omega)) (bound (by omega)) hal har hlr ebA ebL ebR
  have branch : f b=b := by omega
  have stem : f a=a := by unfold dnEdge at ebA eaC; omega
  have leaf : (f l=l ∧ f r=r) ∨ (f l=r ∧ f r=l) := by unfold dnEdge at ebL ebR; omega
  have chain : ∀ d k : ℕ, k+d=b → f k=k := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k hk
      by_cases atB : d=0
      · have : k=b := by omega
        simpa [this] using branch
      by_cases atA : d=1
      · have : k=a := by omega
        simpa [this] using stem
      have near : f (k+1) = k+1 := ih (d-1) (by omega) (k+1) (by omega)
      have next : f (k+2) = k+2 := ih (d-2) (by omega) (k+2) (by omega)
      have diff := distinct k (k+2) (by omega) (by omega) (by omega)
      have adj : dnEdge n (f k) (f (k+1)) := ed (by omega) (by omega) (by unfold dnEdge; omega)
      unfold dnEdge at adj
      omega
  rcases leaf with same | swap
  · exfalso
    apply hne
    intro i
    apply Fin.ext
    rw [← atFin]
    have hi := i.isLt
    by_cases hk : i.val ≤ b
    · exact chain (b-i.val) _ (by omega)
    · have cases : i.val=l ∨ i.val=r := by omega
      rcases cases with h | h <;> simp [h, same]
  · intro i
    rw [← atFin]
    have hi := i.isLt
    unfold forkFlip
    split_ifs with h h
    · have eq : i.val=l := by omega
      rw [eq, swap.1]
    · have eq : i.val=r := by omega
      rw [eq, swap.2]
    · exact chain (b-i.val) _ (by omega)

def trialPerm (k : Fin 3) : Equiv.Perm (Fin 4) :=
  if k=0 then Equiv.refl _ else if k=1 then Equiv.swap 0 2 else Equiv.swap 0 3

lemma trial (p : Equiv.Perm (Fin 4)) (hp : Diagram (dEntry 4) p)
    (hinv : ∀ i, p (p i) = i) (hne : ¬ ∀ i, p i = i) :
    ∃ k, Diagram (dEntry 4) (trialPerm k) ∧
      ∀ i : Fin 4, ((trialPerm k) (p i)).val = forkFlip 4 ((trialPerm k i).val) := by
  let v (a b c d : Fin 4) : Fin 4 → Fin 4 := ![a,b,c,d]
  have cert : ∀ a b c d : Fin 4, (∀ i j, dEntry 4 (v a b c d i) (v a b c d j) = dEntry 4 i j) →
      (∀ i, v a b c d (v a b c d i) = i) → (¬ ∀ i, v a b c d i = i) →
      ∃ k : Fin 3, (∀ i j, dEntry 4 (trialPerm k i) (trialPerm k j) = dEntry 4 i j) ∧
        ∀ i : Fin 4, (trialPerm k (v a b c d i)).val = forkFlip 4 (trialPerm k i).val := by
    decide
  have he (i : Fin 4) : v (p 0) (p 1) (p 2) (p 3) i = p i := by fin_cases i <;> rfl
  simpa only [he] using cert (p 0) (p 1) (p 2) (p 3) (by simpa only [he] using hp)
    (by simpa only [he] using hinv) (by simpa only [he] using hne)

lemma concludeD (Q : CoxFactor) (δ : Equiv.Perm Q.B) {n : ℕ} (hn : 2 ≤ n) (e : Q.B ≃ Fin n)
    (mat : ∀ i j, Q.M i j = dEntry n (e i) (e j))
    (flip : ∀ i, (e (δ i)).val = forkFlip n (e i).val) : IsDn n Q e ∧ IsSwap n Q e δ := by
  constructor
  · intro i j h
    rw [mat]
    change (dnEdge n (e i).val (e j).val → (if e i = e j then 1 else if dnEdge n (e i).val (e j).val then 3 else 2) = 3) ∧ _
    have ne := e.injective.ne h
    constructor <;> intro hh
    · simp only [ne, if_false, if_pos hh]
    · change (if e i = e j then 1 else if dnEdge n (e i).val (e j).val then 3 else 2) = 2
      simp [ne, hh]
  · refine ⟨?_, ?_, ?_⟩ <;> intro i hi
    · rw [flip]; unfold forkFlip; split_ifs <;> omega
    · rw [flip]; unfold forkFlip; split_ifs <;> omega
    · apply e.injective
      apply Fin.ext
      rw [flip]; unfold forkFlip; split_ifs <;> omega

lemma E6_unique (p o : Equiv.Perm (Fin 6)) (hp : Diagram CoxeterMatrix.E₆ p)
    (ho : Diagram CoxeterMatrix.E₆ o) (nonid : ¬ ∀ i, p i = i)
    (other : ¬ ∀ i, o i = i) : ∀ i, p i = o i := by
  have pend := (E6_end p hp).resolve_left (fun h => nonid (E6_fixed p hp h))
  have oend := (E6_end o ho).resolve_left (fun h => other (E6_fixed o ho h))
  let u := p.trans o.symm
  have hcomp : Diagram CoxeterMatrix.E₆ u := by
    intro i j
    change CoxeterMatrix.E₆ (o.symm (p i)) (o.symm (p j)) = _
    exact (ho (o.symm (p i)) (o.symm (p j))).symm.trans (by simpa using hp i j)
  have h0 : u 0 = 0 := by change o.symm (p 0) = 0; rw [pend, ← oend, o.symm_apply_apply]
  intro i
  have hh := E6_fixed u hcomp h0 i
  change o.symm (p i) = i at hh
  simpa using congrArg o hh

lemma classified : UNIT_ESTY := by
  intro cls Q δ hd hδ hne hopp
  obtain ⟨T,e,hvalid,hm⟩ := cls Q.B Q.G Q.M Q.cs Q.irr
  let p := transport e δ
  let o := transport e (F52.Shared.oppPerm Q)
  have hp : Diagram T.entry p := transported_diagram Q e hm δ hd.1
  have ho : Diagram T.entry o := transported_diagram Q e hm _ (F52.Shared.oppPerm_matrix Q)
  have inv : ∀ i, p (p i) = i := by
    intro i
    have eq : δ (δ (e.symm i)) = e.symm i := congrArg (fun d : Equiv.Perm Q.B => d (e.symm i)) hδ
    simp [p, transport, eq]
  have nonid : ¬ ∀ i, p i = i := by
    intro h
    apply hne
    ext j
    apply e.injective
    simpa only [p, transport_at, Equiv.Perm.one_apply] using h (e j)
  have diff : ¬ ∀ i, p i = o i := by
    intro heq
    apply hopp
    intro j
    apply e.injective
    simpa only [p, o, transport_at, F52.Shared.oppPerm_apply] using heq (e j)
  have hc := cannot_cross Q e hm δ hd
  have hm' := entry_at Q e hm
  cases T with
  | I2 k => exact (nonid (I2_fixed k hvalid p hc)).elim
  | B n => exact (nonid (B_fixed hvalid p hp hc)).elim
  | E7 => exact (nonid (E7_fixed p hp)).elim
  | E8 => exact (nonid (E8_fixed p hp)).elim
  | H3 => exact (nonid (H3_fixed p hp)).elim
  | H4 => exact (nonid (H4_fixed p hp)).elim
  | F4 => exact (nonid (F4_fixed p hp hc)).elim
  | A n =>
    exfalso
    have hn : 2 ≤ n := by
      by_contra! hn
      apply nonid
      intro i
      apply Fin.ext
      have h1 : i.val < n := i.isLt
      have h2 : (p i).val < n := (p i).isLt
      omega
    have rev := (A_shape hvalid p hp).resolve_left nonid
    have opprev := (A_shape hvalid o ho).resolve_left (A_opp Q hn e hm)
    apply diff
    intro i
    exact Fin.ext (by have := rev i; have := opprev i; omega)
  | E6 =>
    exfalso
    exact diff (E6_unique p o hp ho nonid (E6_opp Q e hm))
  | D n =>
    change 4 ≤ n at hvalid
    by_cases hfour : n=4
    · subst n
      obtain ⟨k,mat,flip⟩ := trial p hp inv nonid
      let e' := e.trans (trialPerm k)
      refine ⟨4,e',by decide,by decide,concludeD Q δ (by decide) e' ?_ ?_⟩
      · intro i j
        exact (hm' i j).trans (mat (e i) (e j)).symm
      · intro i
        change (trialPerm k (e (δ i))).val = forkFlip 4 (trialPerm k (e i)).val
        exact (congrArg (fun j : Fin 4 => (trialPerm k j).val) (transport_at e δ i)).symm.trans (flip (e i))
    · have hn : 5 ≤ n := by omega
      have flip := D_shape hn p hp nonid
      have evenrank : n%2 = 0 := by
        by_contra hodd
        have second := D_shape hn o ho (D_opp Q hvalid hodd e hm)
        exact diff (fun i => Fin.ext ((flip i).trans (second i).symm))
      refine ⟨n,e,hvalid,evenrank,concludeD (n:=n) Q δ (by omega) e hm' ?_⟩
      intro i
      exact (congrArg Fin.val (transport_at e δ i)).symm.trans (flip (e i))

end HXESTYAux

theorem SMESTY.unitProof_ESTY : SMESTY.UNIT_ESTY := by
  exact HXESTYAux.classified

namespace SMCOVCM

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The covered end-swap members of even `D_n` are Cohen-Macaulay over `ℤ`, relative to the cited FZD: `Q` of type `D_n`, `n ≥ 4` even, with
any bicolouring, `δ` the exchange of the two fork ends, `F` the reflection whose fixed negative simple roots do not include those of the fork
ends, and every `u ∈ W(Q)`. -/
def UNIT_COVCM : Prop :=
  DNM4A.FZD → ∀ (n : ℕ), 4 ≤ n → n % 2 = 0 → ∀ (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B), SMEXTD.IsDn n Q e →
    SMEXTD.IsSwap n Q e δ → ∀ F : F16.Refl, (∀ i : Q.B, (e i : ℕ) + 1 = n → ¬ HXRF.InJ Q F i) → ∀ u : Q.G,
      IsCM (piece Q (some F) u δ)

end SMCOVCM

namespace HXCOVCMAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem entries_of_isDn {n : ℕ} {Q : CoxFactor} {e : Q.B ≃ Fin n} (h : SMEXTD.IsDn n Q e) (i j : Fin n) :
    Q.M.M (e.symm i) (e.symm j) = UCore.dEntry n i j := by
  unfold UCore.dEntry
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact Q.M.diagonal (e.symm i)
  · have hne : e.symm i ≠ e.symm j := fun h' => hij (e.symm.injective h')
    have h' := h (e.symm i) (e.symm j) hne
    rw [e.apply_symm_apply, e.apply_symm_apply] at h'
    rw [if_neg hij]
    split_ifs with hE
    · exact h'.1 hE
    · exact h'.2 hE

theorem typeD_of_isDn {n : ℕ} {Q : CoxFactor} {e : Q.B ≃ Fin n} (h : SMEXTD.IsDn n Q e) : FFBRIDGE.IsTypeD n Q :=
  ⟨e, fun i j => entries_of_isDn h i j⟩

theorem cm_untwisted (hFZD : DNM4A.FZD) {n : ℕ} (hn : 4 ≤ n) (Q : CoxFactor) (hD : FFBRIDGE.IsTypeD n Q) (F : F16.Refl) (u : Q.G) :
    IsCM (piece Q (some F) u 1) := by
  obtain ⟨e, he⟩ := hD
  have hcm := FFBRIDGE.dfam hFZD n hn Q.G (CoxeterMatrix.reindex e Q.M) (Q.cs.reindex e) he
    (FFBRIDGE.irr_reindex e Q.M Q.irr) (UCore.reindexCol Q.chi e) F u
  have hiso := unitProof_RELABEL Q.B (Fin n) Q.G Q.M Q.cs e Q.irr Q.chi F u
  rw [FFBRIDGE.piece_eq_Kfw]
  exact (F16.Glue.simpIso_isCM _ _ hiso).2 hcm

theorem cm_link {V : Type*} [LinearOrder V] {X : Finset (Finset V)} (h : IsCM X) {s : Finset V} (hs : s ∈ X) : IsCM (link X s) := by
  classical
  have hm : ∀ t : Finset V, t ∈ link X s ↔ t ∈ X ∧ Disjoint t s ∧ t ∪ s ∈ X := fun t => by simp [link]
  have hcx : IsComplex (link X s) := by
    refine ⟨(hm ∅).2 ⟨h.1.1, by simp, by simpa using hs⟩, fun t ht v hv => ?_⟩
    have h' := (hm t).1 ht
    exact (hm v).2 ⟨h.1.2 t h'.1 v hv, h'.2.1.mono_left hv, h.1.2 _ h'.2.2 _ (Finset.union_subset_union_left hv)⟩
  refine ⟨hcx, fun t ht i hi => ?_⟩
  have h' := (hm t).1 ht
  have hl : link (link X s) t = link X (t ∪ s) := by
    ext v
    simp only [link, Finset.mem_filter, Finset.disjoint_union_right]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
      exact ⟨h1, ⟨h4, h2⟩, by rwa [← Finset.union_assoc]⟩
    · rintro ⟨h1, ⟨h4, h2⟩, h3⟩
      have h7 : v ∪ t ∪ s ∈ X := by rwa [Finset.union_assoc]
      refine ⟨⟨h1, h2, h.1.2 _ h3 _ ?_⟩, h4, h.1.2 _ h7 _ Finset.subset_union_left, ?_, h7⟩
      · exact Finset.union_subset_union_right Finset.subset_union_right
      · exact Finset.disjoint_union_left.2 ⟨h2, h'.2.1⟩
  rw [hl] at hi ⊢
  exact h.2 _ h'.2.2 i hi

theorem main (hE : SMEXTD.UNIT_EXTD) : SMCOVCM.UNIT_COVCM := by
  intro hFZD n hn h2 Q e δ hQ hδ F hJ u
  obtain ⟨P, e', o, inc, δ', hP, hdel, hcol, hinv, ho, hres, hne, hopp, hc⟩ := hE n hn h2 Q e δ hQ hδ
  have hfix : SMEXTL.FixesNeg P F o := by
    obtain ⟨i, hi⟩ : ∃ i : Q.B, (e i : ℕ) + 1 = n := ⟨e.symm ⟨n - 1, by omega⟩, by simp; omega⟩
    have h3 := hJ i hi
    have h4 := hc i hi
    unfold SMEXTL.FixesNeg
    unfold HXRF.InJ at h3
    rw [h4]
    cases F <;> simpa using h3
  obtain ⟨w, x, -, hx, hiso⟩ := SMEXTL.unitProof_EXTL P Q o inc F δ' δ hdel hfix hcol hinv ho hres u
  obtain ⟨F', u', hh⟩ := HXRF.unitProof_HalfRot_Iso P F w δ' hcol hinv ⟨hne, hopp⟩
  have h1 := cm_untwisted hFZD (by omega : 4 ≤ n + 1) P (typeD_of_isDn hP) F' u'
  have h3 := (F16.Glue.simpIso_isCM _ _ hh).1 h1
  exact (F16.Glue.simpIso_isCM _ _ hiso).1 (cm_link h3 hx)
end HXCOVCMAux

namespace SMENDCM

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Every end-swap member is Cohen-Macaulay over `ℤ`. -/
def EndSwapCM : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → HXRF.IsEndSwap Q δ →
    IsCM (piece Q (some F) u δ)

/-- (G) at every end-swap member of a crystallographic factor. -/
def EndSwapG : Prop :=
  ∀ (Q : CoxFactor), HXRF.IsCryst Q → ∀ (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → HXRF.IsEndSwap Q δ →
    HXRF.GoodG (piece Q (some F) u δ)

/-- Relative to the cited FZD and the cited classification: CM over `ℤ` at every end swap, the purity binder `Pure_TwCr` of the route D
stitch, and (G) at every end swap of a crystallographic factor. -/
def UNIT_ENDCM : Prop :=
  DNM4A.FZD → UCore.CLASS → EndSwapCM ∧ HXL3S.Pure_TwCr ∧ EndSwapG

def UncCM : Prop :=
  ∀ (n : ℕ), 4 ≤ n → n % 2 = 0 → ∀ (Q : CoxFactor) (e : Q.B ≃ Fin n) (δ : Equiv.Perm Q.B), SMEXTD.IsDn n Q e → SMEXTD.IsSwap n Q e δ →
    ∀ F : F16.Refl, (∀ i : Q.B, (e i : ℕ) + 1 = n → HXRF.InJ Q F i) → ∀ u : Q.G, IsCM (piece Q (some F) u δ)

def EndType : Prop :=
  UCore.CLASS → ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 →
    (¬ ∀ i : Q.B, δ i = F16.opp Q.cs Set.univ i) →
      ∃ (n : ℕ) (e : Q.B ≃ Fin n), 4 ≤ n ∧ n % 2 = 0 ∧ SMEXTD.IsDn n Q e ∧ SMEXTD.IsSwap n Q e δ

theorem main (hE : SMEXTD.UNIT_EXTD) (hU : UncCM) (hT : EndType) : UNIT_ENDCM := by
  intro hFZD hC
  have hcm : EndSwapCM := by
    intro Q F u δ hcol hinv hes
    obtain ⟨n, e, hn, h2, hD, hS⟩ := hT hC Q δ hcol hinv hes.1 hes.2
    have hlast : ∀ i j : Q.B, (e i : ℕ) + 1 = n → (e j : ℕ) + 1 = n → i = j := fun i j hi hj =>
      e.injective (Fin.ext (by omega))
    by_cases hJ : ∀ i : Q.B, (e i : ℕ) + 1 = n → HXRF.InJ Q F i
    · exact hU n hn h2 Q e δ hD hS F hJ u
    · refine HXCOVCMAux.main hE hFZD n hn h2 Q e δ hD hS F (fun i hi hi' => hJ fun j hj => ?_) u
      rwa [hlast j i hj hi]
  refine ⟨hcm, ?_, ?_⟩
  · intro Q _ F u δ L hcol hinv hes _ _
    exact F31.PureGlue.isPure_of_isCM _ (hcm Q F u δ hcol hinv hes)
  · intro Q _ F u δ hcol hinv hes
    exact FFBRIDGE.goodG_of_isCM _ (F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)).1 (hcm Q F u δ hcol hinv hes)

end SMENDCM

namespace HXENDCMAux

open F1 F16 F18 L57C1 L57K

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem cmE : SMUNCG.CMEin := by
  intro M hM p hp d hd t cyc L pos hc hE inst
  letI : LinearOrder (L57J.Lab t (2 * M)) := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (AI.AV t (2 * M / 2)) := IsWellOrder.linearOrder WellOrderingRel
  exact (LSL57FULL.unitProof_L57FULL M hM p hp d hd t cyc L pos hc hE).1

theorem unc (hB : SMBRID.UNIT_BRID) (hG : SMG2J.UNIT_G2J) (hU : SMUNCG.UNIT_UNCG) : SMENDCM.UncCM :=
  fun n hn h2 Q e δ hD hS F hJ u => hU hB cmE L57ID.unitProof_C2 hG unitProof_CS n hn h2 Q e δ hD hS F hJ u

end HXENDCMAux

theorem SMENDCM.unitProof_ENDCM : SMENDCM.UNIT_ENDCM := by
  exact SMENDCM.main SMEXTD.unitProof_EXTD (HXENDCMAux.unc SMBRID.unitProof_BRID SMG2J.unitProof_G2J SMUNCG.unitProof_UNCG) SMESTY.unitProof_ESTY
