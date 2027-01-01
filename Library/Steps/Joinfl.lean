/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Qgflats
public import Library.Steps.P3flat
public import Library.Steps.P3ht
public import Library.Steps.L89dcmx
public import Library.Steps.L89levx
public import Library.Steps.K8n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace JOINFL

open F1 F16 F18 FUSS P1C63R

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `K` is doubly Cohen-Macaulay over `ℤ` and over every field, and so is the link of each of its faces. -/
def DCMAll {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  (P1C75RH.IsDCM K ∧ ∀ (k : Type) [Field k], P1C75RH.IsDCMK k K) ∧
  ∀ σ ∈ K, P1C75RH.IsDCM (link K σ) ∧ ∀ (k : Type) [Field k], P1C75RH.IsDCMK k (link K σ)

open Classical in
/-- `k[K]` is level, for `dim K = r - 1` and `N` vertices: `k[K]` has a minimal graded free resolution over the polynomial ring in the `N`
vertex variables, and in each one the last module is `S(-N)^b`, in homological degree `N - r`, with `b = dim H~_(r-1)(K; k) ≥ 1`. -/
def Level (k : Type) [Field k] {V : Type} [LinearOrder V] (K : Finset (Finset V)) (r : ℕ) : Prop :=
  (∃ F : P1MINRES.GrFreeRes k ↥(vtxSet K) (onVtx K), F.IsResolution ∧ F.Minimal) ∧ P1MINRES.LASTRES k K r

/-- `K` is `j`-Cohen-Macaulay over `ℤ`: the removal of any set of fewer than `j` vertices leaves a Cohen-Macaulay complex of the same
dimension. -/
def IsJCM (j : ℕ) {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  ∀ D : Finset V, D ⊆ verts K → D.card < j → IsCM (QGFlats.del K D) ∧ dim (QGFlats.del K D) = dim K

/-- `K` is `j`-Cohen-Macaulay over the field `k`. -/
def IsJCMK (k : Type) [Field k] (j : ℕ) {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  ∀ D : Finset V, D ⊆ verts K → D.card < j → P1C75RH.IsCMK k (QGFlats.del K D) ∧ dim (QGFlats.del K D) = dim K

/-- The action of `u ∈ W` on the vertices of `CPF^(m)(W)`: it moves the point only. -/
noncomputable def actM {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (v : FussVtx B) : FussVtx B :=
  ⟨v.root, v.colour, F16.CoxeterSystem.geometricRepresentation cs u v.pt⟩

/-- The earlier paper on the shellability of reflection-fixed complexes, Theorem 8.9 (a), with the printed gloss: -/
def T89a : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    ((∃ v, {v} ∈ Kfw Q.cs Q.chi F w) ↔ 2 ≤ RHOP.twoR Q F w) ∧
    ((∃ v, {v} ∈ Kfw Q.cs Q.chi F w) → DCMAll (Kfw Q.cs Q.chi F w))

/-- The earlier paper on the shellability of reflection-fixed complexes, Theorem 8.9 (b). -/
def T89b : Prop :=
  ∀ Q : CoxFactor,
    (∀ X : Submodule ℝ (Q.B →₀ ℝ), CXA96.IsFlat Q.cs X → X ≠ ⊥ → DCMAll (P3FLAT.CPFX Q.cs Q.chi X)) ∧
    ∀ u : Q.G, P3FLAT.FixS Q.cs u ≠ ⊥ → DCMAll (orbitC (cpf Q.cs Q.chi) (act Q.cs u))

/-- The earlier paper on the shellability of reflection-fixed complexes, Theorem 8.9 (c). -/
def T89c : Prop :=
  ∀ (Q : CoxFactor) (k : Type) [Field k] (r : ℕ),
    (∀ (F : Refl) (w : Q.G), (∃ v, {v} ∈ Kfw Q.cs Q.chi F w) →
      dim (Kfw Q.cs Q.chi F w) = (r : ℤ) - 1 → Level k (Kfw Q.cs Q.chi F w) r) ∧
    ∀ X : Submodule ℝ (Q.B →₀ ℝ), CXA96.IsFlat Q.cs X → X ≠ ⊥ →
      dim (P3FLAT.CPFX Q.cs Q.chi X) = (r : ℤ) - 1 → Level k (P3FLAT.CPFX Q.cs Q.chi X) r

/-- The earlier paper on shellings, Theorem 7.7. -/
def T77 : Prop :=
  ∀ (Q : CoxFactor) (m : ℕ), 1 ≤ m →
    (∀ D : Finset (FussVtx Q.B), D ⊆ verts (cpfM Q.cs Q.chi m) → D.card ≤ 2 * m →
      IsPure (QGFlats.del (cpfM Q.cs Q.chi m) D) ∧ SHL.Shellable (QGFlats.del (cpfM Q.cs Q.chi m) D) ∧
      dim (QGFlats.del (cpfM Q.cs Q.chi m) D) = (Fintype.card Q.B : ℤ) - 1) ∧
    (∀ D : Finset (FussVtx Q.B), D ⊆ verts (cpfMPos Q.cs Q.chi m) → D.card ≤ 2 * m - 1 →
      IsPure (QGFlats.del (cpfMPos Q.cs Q.chi m) D) ∧ SHL.Shellable (QGFlats.del (cpfMPos Q.cs Q.chi m) D) ∧
      dim (QGFlats.del (cpfMPos Q.cs Q.chi m) D) = (Fintype.card Q.B : ℤ) - 1) ∧
    (IsJCM (2 * m + 1) (cpfM Q.cs Q.chi m) ∧ ∀ (k : Type) [Field k], IsJCMK k (2 * m + 1) (cpfM Q.cs Q.chi m)) ∧
    (IsJCM (2 * m) (cpfMPos Q.cs Q.chi m) ∧ ∀ (k : Type) [Field k], IsJCMK k (2 * m) (cpfMPos Q.cs Q.chi m))

/-- The earlier paper on the shellability of reflection-fixed complexes, Theorem 9.6. -/
def T96 : Prop :=
  ∀ Q : CoxFactor,
    (∀ m : ℕ, 1 ≤ m →
      (∀ X : Submodule ℝ (Q.B →₀ ℝ), CXA96.IsFlat Q.cs X →
        IsPure (CXA96.Delta Q.cs Q.chi m X) ∧ SHL.Shellable (CXA96.Delta Q.cs Q.chi m X) ∧
        dim (CXA96.Delta Q.cs Q.chi m X) = (Module.finrank ℝ X : ℤ) - 1) ∧
      ∀ u : Q.G,
        (∀ s ∈ cpfM Q.cs Q.chi m, s.image (actM Q.cs u) = s → ∀ v ∈ s, actM Q.cs u v = v) ∧
        orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u) =
          (CXA96.Delta Q.cs Q.chi m (P3FLAT.FixS Q.cs u)).image (fun s => s.image fun v => (⟨{v}⟩ : AtomOf (FussVtx Q.B))) ∧
        SimpIso (CXA96.Delta Q.cs Q.chi m (P3FLAT.FixS Q.cs u)) (orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u)) ∧
        IsPure (orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u)) ∧ SHL.Shellable (orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u)) ∧
        dim (orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u)) = (Module.finrank ℝ (P3FLAT.FixS Q.cs u) : ℤ) - 1) ∧
    (P3HT.NegOne Q → ∀ (F : Refl) (w : Q.G),
      IsPure (orbitC (cpf Q.cs Q.chi) fun v => (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) ∧
      SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)))

def UNIT_JOINFL : Prop := (T89a ∧ T89b ∧ T89c) ∧ T77 ∧ T96

end JOINFL

namespace HXJOINFL

open F1 F16 F18 FUSS HXRF DIMC F16.Glue SHL P1C63R JOINFL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Embed

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem dim_map (f : V ↪ V') (X : Finset (Finset V)) : dim (X.image (Finset.map f)) = dim X := by
  unfold dim
  congr 2
  rw [Finset.sup_image]
  exact Finset.sup_congr rfl fun s _ => Finset.card_map _

theorem iso_map (f : V ↪ V') {X : Finset (Finset V)} (hX : IsComplex X) : F16.SimpIso X (X.image (Finset.map f)) :=
  F11.Iso.simpIso_image f X hX

theorem shell_map (f : V ↪ V') {X : Finset (Finset V)} (hX : IsComplex X) :
    SHL.Shellable (X.image (Finset.map f)) ↔ SHL.Shellable X :=
  have h := iso_map f hX
  ⟨HXP3FLAT.shell_iso hX (F16.Glue.simpIso_symm _ _ h), HXP3FLAT.shell_iso ((F16.Glue.simpIso_isComplex _ _ h).1 hX) h⟩

theorem del_complex {X : Finset (Finset V)} (hX : IsComplex X) (v : V) : IsComplex (P1C75RH.del X v) := by
  refine ⟨Finset.mem_filter.2 ⟨hX.1, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hX.2 s h1 t hts, fun h => h2 (hts h)⟩

theorem del_map (f : V ↪ V') (X : Finset (Finset V)) (v : V) :
    P1C75RH.del (X.image (Finset.map f)) (f v) = (P1C75RH.del X v).image (Finset.map f) := by
  ext s
  simp only [P1C75RH.del, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ⟨ht, fun hv => h (Finset.mem_map_of_mem f hv)⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hv⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, fun h => hv ((Finset.mem_map' f).1 h)⟩

theorem dcm_map (f : V ↪ V') {X : Finset (Finset V)} (h : P1C75RH.IsDCM X) : P1C75RH.IsDCM (X.image (Finset.map f)) := by
  have hX := h.1.1
  refine ⟨(F16.Glue.simpIso_isCM _ _ (iso_map f hX)).1 h.1, fun v' hv' => ?_⟩
  obtain ⟨t, ht, he⟩ := Finset.mem_image.1 hv'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (he ▸ Finset.mem_singleton_self v')
  obtain ⟨h1, h2⟩ := h.2 v (hX.2 t ht _ (Finset.singleton_subset_iff.2 hv))
  rw [del_map, dim_map, dim_map]
  exact ⟨(F16.Glue.simpIso_isCM _ _ (iso_map f (del_complex hX v))).1 h1, h2⟩

end Embed

variable (Q : CoxFactor)

theorem refl_iff (w : Q.G) (i : Q.B) (y : Q.B →₀ ℝ) :
    grp Q (w * Q.cs.simple i * w⁻¹) y = y ↔ bf Q (grp Q w (simpleRoot i)) y = 0 := by
  have h1 : grp Q w (grp Q w⁻¹ y) = y := by
    rw [← HXP3FLAT.grp_mul, mul_inv_cancel]; exact geometricRepresentation_one_apply Q.cs y
  have h2 : bf Q (grp Q w (simpleRoot i)) y = bf Q (simpleRoot i) (grp Q w⁻¹ y) := by
    conv_lhs => rw [← h1]
    exact geometricForm_geometricRepresentation Q.cs w _ _
  rw [h2, ← HXP3FLAT.hsi, HXP3FLAT.grp_mul, HXP3FLAT.grp_mul]
  constructor
  · intro h
    have := congrArg (grp Q w⁻¹) h
    rwa [HXP3FLAT.grp_cancel_inv] at this
  · intro h
    rw [h, h1]

/-- A flat is the common kernel of the forms of a set of roots. -/
theorem flat_roots {X : Submodule ℝ (Q.B →₀ ℝ)} (hX : CXA96.IsFlat Q.cs X) :
    ∃ A : Set (Q.B →₀ ℝ), A ⊆ roots Q.cs ∧ X = QGFlats.flatOf Q.M A := by
  obtain ⟨T, hT, hXT⟩ := hX
  have hm : ∀ z, z ∈ X ↔ ∀ t ∈ T, grp Q t z = z := HXP3FLAT.mem_flat Q X T hXT
  refine ⟨{r | r ∈ roots Q.cs ∧ ∀ x ∈ X, bf Q r x = 0}, fun r hr => hr.1, ?_⟩
  ext y
  unfold QGFlats.flatOf
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · exact fun hy r hr => hr.2 y hy
  · intro hy
    refine (hm y).2 fun t ht => ?_
    obtain ⟨w, i, rfl⟩ := hT t ht
    exact (refl_iff Q w i y).2 (hy _ ⟨⟨w, i, rfl⟩, fun x hx => (refl_iff Q w i x).1 ((hm x).1 hx _ ht)⟩)

theorem flat_dcm {X : Submodule ℝ (Q.B →₀ ℝ)} (hX : CXA96.IsFlat Q.cs X) : P1C75RH.IsDCM (P3FLAT.CPFX Q.cs Q.chi X) := by
  classical
  obtain ⟨-, hd, hc⟩ := (P3FLAT.unitProof_P3T95 Q).1 X hX
  refine ⟨hc, fun v _ => ?_⟩
  obtain ⟨A, hA, hXA⟩ := flat_roots Q hX
  obtain ⟨h1, -, h2⟩ := (QGFlats.unitProof_DELW Q.B Q.G Q.M Q.cs Q.irr Q.chi 1 le_rfl A hA {HXP3FLAT.one Q v}).1
    (by rw [Finset.card_singleton]; omega)
  rw [← hXA] at h1 h2
  have he : QGFlats.del (QGFlats.placedIn Q.cs Q.chi 1 X) {HXP3FLAT.one Q v} =
      (P1C75RH.del (P3FLAT.CPFX Q.cs Q.chi X) v).image (Finset.map (HXP3FLAT.one Q)) := by
    rw [← del_map, ← HXP3FLAT.delta_eq]
    ext s
    simp only [QGFlats.del, P1C75RH.del, QGFlats.placedIn, CXA96.Delta, Finset.mem_filter, Finset.disjoint_singleton_right]
  have hC := del_complex hc.1 v
  rw [he] at h1 h2
  rw [dim_map] at h2
  exact ⟨HXSHCMAux.shellable_cm _ _ ((shell_map _ hC).1 h1), by omega⟩

theorem orbit_dcm (u : Q.G) : P1C75RH.IsDCM (orbitC (cpf Q.cs Q.chi) (act Q.cs u)) := by
  classical
  have h := dcm_map ⟨HXP3FLAT.mk1 Q, HXP3FLAT.mk1_inj Q⟩ (flat_dcm Q (HXP3FLAT.fix_flat Q u))
  rw [HXP3FLAT.orbit_eq]
  have e : (P3FLAT.CPFX Q.cs Q.chi (P3FLAT.FixS Q.cs u)).image (Finset.map ⟨HXP3FLAT.mk1 Q, HXP3FLAT.mk1_inj Q⟩) =
      (P3FLAT.CPFX Q.cs Q.chi (P3FLAT.FixS Q.cs u)).image (fun s => s.image (HXP3FLAT.mk1 Q)) :=
    Finset.image_congr fun s _ => Finset.map_eq_image _ _
  rwa [e] at h

theorem t89a : T89a := by
  refine fun Q F w => ⟨?_, fun h => L89DCMX.unitProof_L89DCMX Q F w h⟩
  obtain ⟨-, h2, h3⟩ := K8N.unitProof_K8N Q F w
  have hfac : ∀ σ ∈ Kfw Q.cs Q.chi F w, ∃ A ∈ Kfw Q.cs Q.chi F w, σ ⊆ A ∧ 2 * (A.card : ℤ) = RHOP.twoR Q F w := fun σ hσ => by
    obtain ⟨A, hA, hs⟩ := F10.PureConn.facet_above hσ
    obtain ⟨h4, h5⟩ := F10.PureConn.mem_facets'.mp hA
    exact ⟨A, h4, hs, h2 A h4 fun A' hA' h => (h5 A' hA' h).symm⟩
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨A, -, hs, he⟩ := hfac _ hv
    have := Finset.card_pos.2 ⟨v, Finset.singleton_subset_iff.1 hs⟩
    omega
  · intro h
    obtain ⟨A, hA, -, he⟩ := hfac _ h3.1.1
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < A.card by omega)
    exact ⟨v, h3.1.2 A hA _ (Finset.singleton_subset_iff.2 hv)⟩

theorem t89b : T89b := fun Q =>
  ⟨fun _ hX _ => HXLV1BAux.dcm_fields_and_links (flat_dcm Q hX), fun u _ => HXLV1BAux.dcm_fields_and_links (orbit_dcm Q u)⟩

theorem level_of (k : Type) [Field k] {V : Type} [LinearOrder V] (K : Finset (Finset V)) (r : ℕ) (h : P1MINRES.LASTRES k K r) :
    Level k K r := by
  classical
  refine ⟨?_, h⟩
  let : LinearOrder ↥(vtxSet K) := inferInstance
  exact P1MINRES.exist k ↥(vtxSet K) (onVtx K)

theorem t89c : T89c := fun Q k _ r =>
  ⟨fun F w h hd => level_of k _ r (L89LEVX.unitProof_L89LEVX Q F w h k r hd),
    fun _ hX _ hd => level_of k _ r
      (DCMLEVX.unitProof_DCMLEVX k _ _ r (HXP1C75RAux.dcm_over_field k (flat_dcm Q hX)) hd)⟩

theorem flatOf_empty : QGFlats.flatOf Q.M (∅ : Set (Q.B →₀ ℝ)) = ⊤ := by
  unfold QGFlats.flatOf
  simp

theorem whole {m : ℕ} (hm : 1 ≤ m) (D : Finset (FussVtx Q.B)) :
    (D.card ≤ 2 * m → SHL.Shellable (QGFlats.del (cpfM Q.cs Q.chi m) D) ∧
      dim (QGFlats.del (cpfM Q.cs Q.chi m) D) = (Fintype.card Q.B : ℤ) - 1) ∧
    (D.card + 1 ≤ 2 * m → SHL.Shellable (QGFlats.del (cpfMPos Q.cs Q.chi m) D) ∧
      dim (QGFlats.del (cpfMPos Q.cs Q.chi m) D) = (Fintype.card Q.B : ℤ) - 1) := by
  classical
  have h := QGFlats.unitProof_DELW Q.B Q.G Q.M Q.cs Q.irr Q.chi m hm ∅ (Set.empty_subset _) D
  rw [flatOf_empty] at h
  have e1 : QGFlats.placedIn Q.cs Q.chi m ⊤ = cpfM Q.cs Q.chi m := by
    unfold QGFlats.placedIn; exact Finset.filter_true_of_mem fun _ _ _ _ => Submodule.mem_top
  have e2 : QGFlats.placedInPos Q.cs Q.chi m ⊤ = cpfMPos Q.cs Q.chi m := by
    unfold QGFlats.placedInPos; exact Finset.filter_true_of_mem fun _ _ _ _ => Submodule.mem_top
  have e3 : (Module.finrank ℝ (⊤ : Submodule ℝ (Q.B →₀ ℝ)) : ℤ) = Fintype.card Q.B := by
    rw [finrank_top, Module.finrank_finsupp_self]
  rw [e1, e2, e3] at h
  exact ⟨fun hD => ⟨(h.1 hD).1, eq_sub_of_add_eq (h.1 hD).2.2⟩, fun hD => ⟨(h.2 hD).1, eq_sub_of_add_eq (h.2 hD).2.2⟩⟩

theorem del_none {V : Type} [LinearOrder V] (K : Finset (Finset V)) : QGFlats.del K ∅ = K := by
  unfold QGFlats.del
  exact Finset.filter_true_of_mem fun s _ => Finset.disjoint_empty_right s

theorem pure_of {V : Type} [LinearOrder V] {K : Finset (Finset V)} (h : SHL.Shellable K) : IsPure K :=
  F10.isPure_of_isCM K (HXSHCMAux.shellable_cm _ _ h)

theorem t77 : T77 := by
  intro Q m hm
  have hd1 := ((whole Q hm ∅).1 (by simp)).2
  have hd2 := ((whole Q hm ∅).2 (by rw [Finset.card_empty]; omega)).2
  rw [del_none] at hd1 hd2
  refine ⟨fun D _ hD => ?_, fun D _ hD => ?_, ⟨fun D _ hD => ?_, fun k _ D _ hD => ?_⟩, ⟨fun D _ hD => ?_, fun k _ D _ hD => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (whole Q hm D).1 hD
    exact ⟨pure_of h1, h1, h2⟩
  · obtain ⟨h1, h2⟩ := (whole Q hm D).2 (by omega)
    exact ⟨pure_of h1, h1, h2⟩
  · obtain ⟨h1, h2⟩ := (whole Q hm D).1 (by omega)
    exact ⟨HXSHCMAux.shellable_cm _ _ h1, h2.trans hd1.symm⟩
  · obtain ⟨h1, h2⟩ := (whole Q hm D).1 (by omega)
    exact ⟨HXP1C75RAux.cm_over_field k (HXSHCMAux.shellable_cm _ _ h1), h2.trans hd1.symm⟩
  · obtain ⟨h1, h2⟩ := (whole Q hm D).2 (by omega)
    exact ⟨HXSHCMAux.shellable_cm _ _ h1, h2.trans hd2.symm⟩
  · obtain ⟨h1, h2⟩ := (whole Q hm D).2 (by omega)
    exact ⟨HXP1C75RAux.cm_over_field k (HXSHCMAux.shellable_cm _ _ h1), h2.trans hd2.symm⟩

section Fuss

variable (m : ℕ)

theorem cpfM_complex (hm : 1 ≤ m) : IsComplex (cpfM Q.cs Q.chi m) := by
  have h := ((whole Q hm ∅).1 (by simp)).1
  rw [del_none] at h
  exact HXSHCMAux.complex_of_shelling h.choose_spec.choose_spec

theorem label_inj (s : Finset (FussVtx Q.B)) (hs : s ∈ cpfM Q.cs Q.chi m) (v : FussVtx Q.B) (hv : v ∈ s) (v' : FussVtx Q.B) (hv' : v' ∈ s)
    (h1 : v.root = v'.root) : v.colour = v'.colour → v = v' := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  intro h2
  unfold cpfM at hs
  obtain ⟨⟨f, u⟩, -, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv'
  have : a = b := Prod.ext h1 h2
  rw [this]

theorem fixed_face (u : Q.G) (s : Finset (FussVtx Q.B)) (hs : s ∈ cpfM Q.cs Q.chi m) (h : s.image (actM Q.cs u) = s) :
    ∀ v ∈ s, actM Q.cs u v = v := fun v hv =>
  label_inj Q m s hs _ (h ▸ Finset.mem_image_of_mem _ hv) v hv rfl rfl

theorem actM_eq_iff (u : Q.G) (v : FussVtx Q.B) : actM Q.cs u v = v ↔ v.pt ∈ P3FLAT.FixS Q.cs u := by
  rw [HXP3FLAT.mem_FixS]
  constructor
  · intro h
    exact congrArg FussVtx.pt h
  · intro h
    cases v
    exact congrArg _ h

theorem mem_Delta (X : Submodule ℝ (Q.B →₀ ℝ)) (s : Finset (FussVtx Q.B)) :
    s ∈ CXA96.Delta Q.cs Q.chi m X ↔ s ∈ cpfM Q.cs Q.chi m ∧ ∀ v ∈ s, v.pt ∈ X := by
  classical
  unfold CXA96.Delta
  rw [Finset.mem_filter]

def mk1 (v : FussVtx Q.B) : AtomOf (FussVtx Q.B) := ⟨{v}⟩

theorem mk1_inj : Function.Injective (mk1 Q) := fun _ _ h =>
  Finset.singleton_injective (congrArg AtomOf.val h)

theorem mem_atoms (hm : 1 ≤ m) (u : Q.G) (t : Finset (FussVtx Q.B)) :
    t ∈ atoms (cpfM Q.cs Q.chi m) (actM Q.cs u) ↔ ∃ v, t = {v} ∧ {v} ∈ cpfM Q.cs Q.chi m ∧ v.pt ∈ P3FLAT.FixS Q.cs u := by
  classical
  have hC := cpfM_complex Q m hm
  unfold atoms
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, ⟨v, hv⟩, h3, h4⟩
    have hf := fixed_face Q m u t h1 h3 v hv
    have h5 : ({v} : Finset (FussVtx Q.B)) ∈ cpfM Q.cs Q.chi m := hC.2 t h1 _ (Finset.singleton_subset_iff.2 hv)
    exact ⟨v, (h4 _ h5 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
      (by rw [Finset.image_singleton, hf])).symm, h5, (actM_eq_iff Q u v).1 hf⟩
  · rintro ⟨v, rfl, h5, h6⟩
    refine ⟨h5, Finset.singleton_nonempty v, by rw [Finset.image_singleton, (actM_eq_iff Q u v).2 h6], ?_⟩
    intro t _ hts htn _
    exact (Finset.subset_singleton_iff.1 hts).resolve_left htn.ne_empty

theorem orbit_eq (hm : 1 ≤ m) (u : Q.G) : orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u) =
    (CXA96.Delta Q.cs Q.chi m (P3FLAT.FixS Q.cs u)).image (fun s => s.image (mk1 Q)) := by
  classical
  have hC := cpfM_complex Q m hm
  have hU : ∀ s : Finset (FussVtx Q.B), (s.image (mk1 Q)).biUnion AtomOf.val = s := by
    intro s
    ext x
    simp [mk1]
  ext A
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hA : ∀ a ∈ A, ∃ v, a = mk1 Q v ∧ v.pt ∈ P3FLAT.FixS Q.cs u := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
      obtain ⟨v, rfl, -, h6⟩ := (mem_atoms Q m hm u t).1 ht
      exact ⟨v, rfl, h6⟩
    refine ⟨A.biUnion AtomOf.val, (mem_Delta Q m _ _).2 ⟨h2, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨v', rfl, h6⟩ := hA a ha
      rw [Finset.mem_singleton.1 hva]; exact h6
    · ext a
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
        obtain ⟨v', rfl, h6⟩ := hA a ha
        rw [Finset.mem_singleton.1 hva]; exact ha
      · intro ha
        obtain ⟨v, rfl, h6⟩ := hA a ha
        exact ⟨v, Finset.mem_biUnion.2 ⟨_, ha, Finset.mem_singleton_self v⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_Delta Q m _ s).1 hs
    refine ⟨fun a ha => ?_, by rw [hU]; exact h1⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.mem_map.2 ⟨{v}, (mem_atoms Q m hm u _).2 ⟨v, rfl, hC.2 s h1 _ (Finset.singleton_subset_iff.2 hv), h2 v hv⟩, rfl⟩

theorem Delta_complex (hm : 1 ≤ m) (X : Submodule ℝ (Q.B →₀ ℝ)) : IsComplex (CXA96.Delta Q.cs Q.chi m X) := by
  have hC := cpfM_complex Q m hm
  refine ⟨(mem_Delta Q m X _).2 ⟨hC.1, by simp⟩, fun s hs t ht => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_Delta Q m X s).1 hs
  exact (mem_Delta Q m X t).2 ⟨hC.2 s h1 t ht, fun v hv => h2 v (ht hv)⟩

end Fuss

theorem t96 : T96 := by
  classical
  refine fun Q => ⟨fun m hm => ?_, fun hn F w => ?_⟩
  · have hflat : ∀ X : Submodule ℝ (Q.B →₀ ℝ), CXA96.IsFlat Q.cs X →
        IsPure (CXA96.Delta Q.cs Q.chi m X) ∧ SHL.Shellable (CXA96.Delta Q.cs Q.chi m X) ∧
        dim (CXA96.Delta Q.cs Q.chi m X) = (Module.finrank ℝ X : ℤ) - 1 := fun X hX => by
      obtain ⟨h1, h2⟩ := CXA96.shelling_on_flats Q.B Q.G Q.M Q.cs Q.irr Q.chi m hm X hX
      exact ⟨pure_of h1, h1, eq_sub_of_add_eq h2⟩
    refine ⟨hflat, fun u => ?_⟩
    obtain ⟨-, h1, h2⟩ := hflat _ (HXP3FLAT.fix_flat Q u)
    have hC := Delta_complex Q m hm (P3FLAT.FixS Q.cs u)
    have e : orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u) =
        (CXA96.Delta Q.cs Q.chi m (P3FLAT.FixS Q.cs u)).image (Finset.map ⟨mk1 Q, mk1_inj Q⟩) := by
      rw [orbit_eq Q m hm]
      refine Finset.image_congr fun s _ => ?_
      ext a
      rw [Finset.mem_image, Finset.mem_map]
      rfl
    have hs : SHL.Shellable (orbitC (cpfM Q.cs Q.chi m) (actM Q.cs u)) := by
      rw [e]; exact (shell_map _ hC).2 h1
    refine ⟨fixed_face Q m u, orbit_eq Q m hm u, ?_, pure_of hs, hs, ?_⟩
    · rw [e]; exact iso_map _ hC
    · rw [e, dim_map]; exact h2
  · have h := (((P3HT.unitProof_P3P86 Q F).2.2.1 hn).2.2 w).2.2.2.2.1
    exact ⟨pure_of h, h⟩

end HXJOINFL

theorem JOINFL.unitProof_JOINFL : JOINFL.UNIT_JOINFL :=
  ⟨⟨HXJOINFL.t89a, HXJOINFL.t89b, HXJOINFL.t89c⟩, HXJOINFL.t77, HXJOINFL.t96⟩
