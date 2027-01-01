/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5t52c
public import Library.Steps.P5t33

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5C43N

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- Corollary 4.3, the fibre clause and the display, `F = S`. -/
def C43NS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W),
      (∀ T ∈ gammaC χ, T.image (Sphi χ) = T →
        ((Kfw cs χ Refl.S w).filter fun s =>
            P5T52C.piJ χ false '' P5T42.coneT (((s.biUnion AtomOf.val).image CPFVtx.root).image (P5T42.sig χ)) =
              P5T52C.piJ χ false '' P5T42.coneT (T.image (P5T42.sig χ))).card = P5T33.NT χ T w) ∧
      (∑ s ∈ Kfw cs χ Refl.S w, (Polynomial.X : Polynomial ℕ) ^ s.card) =
        ∑ c ∈ ((gammaC χ).filter fun T => T.image (Sphi χ) = T).image
            (fun T => P5T52C.piJ χ false '' P5T42.coneT (T.image (P5T42.sig χ))),
          Polynomial.C (∑ T ∈ ((gammaC χ).filter fun T => T.image (Sphi χ) = T).filter
              (fun T => P5T52C.piJ χ false '' P5T42.coneT (T.image (P5T42.sig χ)) = c), P5T33.NT χ T w) *
            Polynomial.X ^ Module.finrank ℝ (Submodule.span ℝ c)

/-- Corollary 4.3, the fibre clause and the display, `F = SR`. -/
def C43NSR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W),
      (∀ T ∈ gammaC χ, T.image (P5T33R.SRphi χ) = T →
        ((Kfw cs χ Refl.SR w).filter fun s =>
            P5T52C.piJ χ true '' P5T42.coneT (((s.biUnion AtomOf.val).image CPFVtx.root).image (P5T52C.sigR χ)) =
              P5T52C.piJ χ true '' P5T42.coneT (T.image (P5T52C.sigR χ))).card = P5T33R.NTR χ T w) ∧
      (∑ s ∈ Kfw cs χ Refl.SR w, (Polynomial.X : Polynomial ℕ) ^ s.card) =
        ∑ c ∈ ((gammaC χ).filter fun T => T.image (P5T33R.SRphi χ) = T).image
            (fun T => P5T52C.piJ χ true '' P5T42.coneT (T.image (P5T52C.sigR χ))),
          Polynomial.C (∑ T ∈ ((gammaC χ).filter fun T => T.image (P5T33R.SRphi χ) = T).filter
              (fun T => P5T52C.piJ χ true '' P5T42.coneT (T.image (P5T52C.sigR χ)) = c), P5T33R.NTR χ T w) *
            Polynomial.X ^ Module.finrank ℝ (Submodule.span ℝ c)

/-- Corollary 4.3, the display and the fibre clause, both maps. -/
def UNIT_P5C43N : Prop := C43NS ∧ C43NSR

end P5C43N

namespace HXP5C43NAux

open F16 Classical

attribute [local instance] CPFVtx.linearOrder AtomOf.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => B →₀ ℝ
local notation "Face" => Finset (AtomOf (CPFVtx B))
local notation "labels(" s ")" => Finset.image CPFVtx.root (Finset.biUnion (s : Face) AtomOf.val)

/-- Restrict the union-of-atoms bijection to a single label set. -/
theorem label_fibres [Fintype W] (χ : Bicolouring cs) (F : Refl) (w : W)
    (φ : V → V) (good : Finset V → W → Prop) (N : Finset V → ℕ)
    (criterion : ∀ T ∈ gammaC χ, ∀ g : W,
      (P5T33.faceTg χ T g).image (Tmap χ F w) = P5T33.faceTg χ T g ↔
        T.image φ = T ∧ good T g)
    (count : ∀ T, ((Finset.univ.filter (good T)).image (P5T33.faceTg χ T)).card = N T) :
    (∀ s ∈ Kfw cs χ F w, labels(s) ∈ (gammaC χ).filter (fun T => T.image φ = T)) ∧
    (∀ T ∈ (gammaC χ).filter (fun T => T.image φ = T),
      ((Kfw cs χ F w).filter fun s => labels(s) = T).card = N T) := by
  classical
  let K := Kfw cs χ F w
  let U (s : Face) := s.biUnion AtomOf.val
  let L (s : Face) := (U s).image CPFVtx.root
  obtain ⟨onto, inj⟩ := orbitC_faces (cpf cs χ) (Tmap χ F w) (cpf_isComplex cs χ)
  change K.image U = _ at onto
  change Set.InjOn U (↑K) at inj
  have data (s : Face) (hs : s ∈ K) :
      L s ∈ gammaC χ ∧ (L s).image φ = L s ∧
        ∃ g, good (L s) g ∧ U s = P5T33.faceTg χ (L s) g := by
    have hu := Finset.mem_image_of_mem U hs
    rw [onto] at hu
    obtain ⟨hcpf, hfixed⟩ := Finset.mem_filter.mp hu
    obtain ⟨T, hT, g, hface⟩ := (HXP5T33Aux.cpf_face_iff χ _).mp hcpf
    have hL : L s = T := by
      change (U s).image CPFVtx.root = T
      rw [hface, HXP5T33Aux.roots_faceTg]
    rw [hface] at hfixed
    obtain ⟨hstable, hg⟩ := (criterion T hT g).mp hfixed
    rw [hL]
    exact ⟨hT, hstable, g, hg, hface⟩
  constructor
  · intro s hs
    exact Finset.mem_filter.mpr ⟨(data s hs).1, (data s hs).2.1⟩
  · intro T hT
    obtain ⟨hγ, hstable⟩ := Finset.mem_filter.mp hT
    let fiber := K.filter fun s => L s = T
    let G := Finset.univ.filter (good T)
    have him : fiber.image U = G.image (P5T33.faceTg χ T) := by
      ext u
      constructor
      · intro hu
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hsK, hsT⟩ := Finset.mem_filter.mp (show s ∈ fiber from hs)
        obtain ⟨g, hg, hface⟩ := (data s hsK).2.2
        rw [hsT] at hg hface
        exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hface.symm⟩
      · intro hu
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
        have hu : P5T33.faceTg χ T g ∈ K.image U := by
          rw [onto]
          exact Finset.mem_filter.mpr ⟨(HXP5T33Aux.cpf_face_iff χ _).mpr ⟨T, hγ, g, rfl⟩,
            (criterion T hγ g).mpr ⟨hstable, (Finset.mem_filter.mp hg).2⟩⟩
        obtain ⟨s, hsK, hface⟩ := Finset.mem_image.mp hu
        have hL : L s = T := by
          change (U s).image CPFVtx.root = T
          rw [hface, HXP5T33Aux.roots_faceTg]
        exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsK, hL⟩, hface⟩
    change fiber.card = N T
    calc
      _ = (fiber.image U).card :=
        (Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
      _ = _ := him ▸ count T

omit [DecidableEq B] [Finite W] in
/-- Projecting the positive hull gives the same linear span as projecting its generators. -/
theorem projected_rank (χ : Bicolouring cs) (b : Bool) (D : Finset V)
    (h : LinearIndependent ℝ (fun y : D => P5T52C.piJ χ b (y : V))) :
    Module.finrank ℝ (Submodule.span ℝ (P5T52C.piJ χ b '' P5T42.coneT D)) = D.card := by
  classical
  let p : V →ₗ[ℝ] (B → ℝ) :=
    { toFun := P5T52C.piJ χ b
      map_add' := HXP5T52CAux.piJ_add χ b
      map_smul' := HXP5T52CAux.piJ_smul χ b }
  change Module.finrank ℝ (Submodule.span ℝ (p '' P5T42.coneT D)) = D.card
  rw [← Submodule.map_span, HXP5T52CAux.span_coneT, Submodule.map_span, Set.image_eq_range]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (fun y : D => P5T52C.piJ χ b (y : V)))) = D.card
  exact (finrank_span_eq_card h).trans (Fintype.card_coe D)

/-- Every atom contributes the sum of the labels in its orbit. Distinct atoms in
one face have distinct sums since the labels of their union are independent. -/
theorem atom_generator_card (χ : Bicolouring cs) (hir : IsIrreducible M) (F : Refl) (w : W)
    (φ σ : V → V) (hroot : ∀ v, (Tmap χ F w v).root = φ v.root)
    (hinvol : ∀ a ∈ aPos cs, φ (φ a) = a)
    (hsum : ∀ a, σ a = ∑ b ∈ ({a, φ a} : Finset V), b)
    (s : Face) (hs : s ∈ Kfw cs χ F w) (hT : labels(s) ∈ gammaC χ) :
    (labels(s).image σ).card = s.card := by
  classical
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hir }
  let f := Tmap χ F w
  let R (A : AtomOf (CPFVtx B)) := A.val.image CPFVtx.root
  let m (A : AtomOf (CPFVtx B)) := ∑ a ∈ R A, a
  have hunion : s.biUnion AtomOf.val ∈ cpf cs χ := (OrbitApi.mem_orbitC_iff.mp hs).2
  have atom {A : AtomOf (CPFVtx B)} (hA : A ∈ s) : A.val ∈ atoms (cpf cs χ) f := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ((OrbitApi.mem_orbitC_iff.mp hs).1 hA)
    exact ha
  have sub {A : AtomOf (CPFVtx B)} (hA : A ∈ s) : R A ⊆ labels(s) := by
    apply Finset.image_subset_image
    exact fun v hv => Finset.mem_biUnion.mpr ⟨A, hA, hv⟩
  have value {A : AtomOf (CPFVtx B)} (hA : A ∈ s) {v : CPFVtx B} (hv : v ∈ A.val) :
      m A = σ v.root := by
    obtain ⟨hface, _, hfixed, hmin⟩ := OrbitApi.mem_atoms_iff.mp (atom hA)
    have hfv := OrbitApi.mem_of_image_eq hfixed hv
    have hpos := (CpfApi.mem_gammaC_iff χ _).mp hT |>.1 (sub hA (Finset.mem_image_of_mem _ hv))
    have hff : f (f v) = v := cpf_root_injOn cs χ _ hface _ (OrbitApi.mem_of_image_eq hfixed hfv) _ hv
      (by rw [show (f (f v)).root = φ (f v).root from hroot _, hroot, hinvol _ hpos])
    have hp : ({v, f v} : Finset _) ⊆ A.val :=
      Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hfv)
    have he := hmin _ ((cpf_isComplex cs χ).2 _ hface _ hp) hp (by simp)
      (by simp [hff, Finset.pair_comm])
    change (∑ a ∈ A.val.image CPFVtx.root, a) = _
    rw [← he, hsum]
    simp [hroot, f]
  have him : s.image m = labels(s).image σ := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.mp (atom hA)).2.1
      exact Finset.mem_image.mpr ⟨v.root, sub hA (Finset.mem_image_of_mem _ hv), (value hA hv).symm⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_image.mpr ⟨A, hA, value hA hv⟩
  rw [← him]
  apply Finset.card_image_of_injOn
  intro A hA D hD he
  have eqR : R A = R D := (HXP5T42Aux.subset_sum_eq_iff Q hT (sub hA) (sub hD)).mp he
  obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.mp (atom hA)).2.1
  have hvR : v.root ∈ R D := eqR ▸ Finset.mem_image_of_mem CPFVtx.root hv
  obtain ⟨v', hv', he'⟩ := Finset.mem_image.mp hvR
  have hvv : v' = v := cpf_root_injOn cs χ _ hunion _ (Finset.mem_biUnion.mpr ⟨D, hD, hv'⟩)
    _ (Finset.mem_biUnion.mpr ⟨A, hA, hv⟩) he'
  have e := OrbitApi.atom_eq_of_mem (cpf_isComplex cs χ) (atom hA) (atom hD) hv (hvv ▸ hv')
  exact congrArg AtomOf.mk e

/-- Sum the common monomial of each fibre, including the fibres of size zero. -/
theorem group_by_cone {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (K : Finset α) (D : Finset β) (L : α → β) (c : β → γ) (N : β → ℕ)
    (size : α → ℕ) (dim : γ → ℕ) (maps : ∀ s ∈ K, L s ∈ D)
    (count : ∀ T ∈ D, (K.filter fun s => L s = T).card = N T)
    (inj : Set.InjOn c (↑D)) (degree : ∀ s ∈ K, size s = dim (c (L s))) :
    (∀ T ∈ D, (K.filter fun s => c (L s) = c T).card = N T) ∧
    (∑ s ∈ K, (Polynomial.X : Polynomial ℕ) ^ size s) =
      ∑ C ∈ D.image c, Polynomial.C (∑ T ∈ D.filter (fun U => c U = C), N T) *
        Polynomial.X ^ dim C := by
  classical
  constructor
  · intro T hT
    have eqf : K.filter (fun s => c (L s) = c T) = K.filter (fun s => L s = T) := by
      apply Finset.filter_congr
      intro s hs
      exact ⟨inj (maps s hs) hT, congrArg c⟩
    rw [eqf, count T hT]
  · rw [Finset.sum_image inj]
    calc
      _ = ∑ T ∈ D, ∑ s ∈ K.filter (fun s => L s = T), (Polynomial.X : Polynomial ℕ) ^ size s :=
        (Finset.sum_fiberwise_of_maps_to maps _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T hT
        have single : D.filter (fun U => c U = c T) = {T} := by
          ext U
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun h => inj h.1 hT h.2, ?_⟩
          rintro rfl
          exact ⟨hT, rfl⟩
        rw [single, Finset.sum_singleton]
        calc
          _ = ∑ s ∈ K.filter (fun s => L s = T), (Polynomial.X : Polynomial ℕ) ^ dim (c T) := by
            apply Finset.sum_congr rfl
            intro s hs
            obtain ⟨hsK, hsT⟩ := Finset.mem_filter.mp hs
            rw [degree s hsK, hsT]
          _ = _ := by simp [nsmul_eq_mul, count T hT]

local notation "cone(" p ", " σ ", " T ")" => Set.image p (P5T42.coneT (Finset.image σ T))

theorem folded_enumeration (χ : Bicolouring cs) (hir : IsIrreducible M) (F : Refl) (w : W)
    (φ σ : V → V) (b : Bool) (N : Finset V → ℕ)
    (hroot : ∀ v, (Tmap χ F w v).root = φ v.root) (hinvol : ∀ a ∈ aPos cs, φ (φ a) = a)
    (hsig : ∀ a, σ a = if φ a = a then a else a + φ a)
    (hlabels :
      (∀ s ∈ Kfw cs χ F w, labels(s) ∈ (gammaC χ).filter (fun T => T.image φ = T)) ∧
      (∀ T ∈ (gammaC χ).filter (fun T => T.image φ = T),
        ((Kfw cs χ F w).filter fun s => labels(s) = T).card = N T))
    (hind : ∀ T ∈ gammaC χ, T.image φ = T →
      LinearIndependent ℝ (fun y : T.image σ => P5T52C.piJ χ b (y : V)))
    (horder : ∀ T ∈ gammaC χ, ∀ U ∈ gammaC χ, T.image φ = T → U.image φ = U →
      (cone(P5T52C.piJ χ b, σ, T) ⊆ cone(P5T52C.piJ χ b, σ, U) ↔ T ⊆ U)) :
    let D := (gammaC χ).filter fun T => T.image φ = T
    let c := fun T => cone(P5T52C.piJ χ b, σ, T)
    (∀ T ∈ gammaC χ, T.image φ = T →
      ((Kfw cs χ F w).filter fun s => c (labels(s)) = c T).card = N T) ∧
    (∑ s ∈ Kfw cs χ F w, (Polynomial.X : Polynomial ℕ) ^ s.card) =
      ∑ C ∈ D.image c, Polynomial.C (∑ T ∈ D.filter (fun T => c T = C), N T) *
        Polynomial.X ^ Module.finrank ℝ (Submodule.span ℝ C) := by
  classical
  let D := (gammaC χ).filter fun T => T.image φ = T
  let c := fun T => cone(P5T52C.piJ χ b, σ, T)
  let dim := fun C : Set (B → ℝ) => Module.finrank ℝ (Submodule.span ℝ C)
  have inj : Set.InjOn c (↑D) := by
    intro T hT U hU e
    obtain ⟨ht, st⟩ := Finset.mem_filter.mp (show T ∈ D from hT)
    obtain ⟨hu, su⟩ := Finset.mem_filter.mp (show U ∈ D from hU)
    exact Finset.Subset.antisymm ((horder T ht U hu st su).mp (le_of_eq e))
      ((horder U hu T ht su st).mp (le_of_eq e.symm))
  have hsum (a : V) : σ a = ∑ x ∈ ({a, φ a} : Finset V), x := by
    rw [hsig]
    by_cases h : φ a = a <;> simp [h, Ne.symm]
  have degree (s : Face) (hs : s ∈ Kfw cs χ F w) : s.card = dim (c (labels(s))) := by
    obtain ⟨ht, st⟩ := Finset.mem_filter.mp (hlabels.1 s hs)
    exact (atom_generator_card χ hir F w φ σ hroot hinvol hsum s hs ht).symm.trans
      (projected_rank χ b _ (hind _ ht st)).symm
  have h := group_by_cone (Kfw cs χ F w) D (fun s => labels(s)) c N Finset.card dim
    hlabels.1 hlabels.2 inj degree
  exact ⟨fun T ht st => h.1 T (Finset.mem_filter.mpr ⟨ht, st⟩), h.2⟩

theorem partS : P5C43N.C43NS := by
  intro B W _ _ M _ _ cs hir χ w
  classical
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨_, hind, _, horder, _⟩ := P5T52C.unitProof_P5T52C.1 B W M cs hir χ
  have hlabels := label_fibres χ Refl.S w (Sphi χ)
    (fun T g => g⁻¹ * w * g ∈ P5T33.uPT χ T) (fun T => P5T33.NT χ T w)
    (P5T33.unitProof_P5T33.1 B W M cs hir χ w) (fun T => HXP5T33Aux.face_image_card χ T w)
  exact folded_enumeration χ hir Refl.S w (Sphi χ) (P5T42.sig χ) false (fun T => P5T33.NT χ T w)
    (fun _ => rfl) (fun _ ha => F44.Bridge.sphi_sphi cs χ ha)
    (fun a => by by_cases h : Sphi χ a = a <;> simp [P5T42.sig, h]) hlabels hind horder

theorem partSR : P5C43N.C43NSR := by
  intro B W _ _ M _ _ cs hir χ w
  classical
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨_, hind, _, horder, _⟩ := P5T52C.unitProof_P5T52C.2 B W M cs hir χ
  have hlabels := label_fibres χ Refl.SR w (P5T33R.SRphi χ)
    (fun T g => g⁻¹ * w * g ∈ P5T33R.uPTR χ T) (fun T => P5T33R.NTR χ T w)
    (P5T33R.unitProof_P5T33R.1 B W M cs hir χ w) (fun T => HXP5T33RAux.face_image_card χ T w)
  exact folded_enumeration χ hir Refl.SR w (P5T33R.SRphi χ) (P5T52C.sigR χ) true
    (fun T => P5T33R.NTR χ T w) (fun _ => rfl) (fun _ ha => F44.Bridge.srphi_srphi cs χ ha)
    (fun a => by by_cases h : P5T33R.SRphi χ a = a <;> simp [P5T52C.sigR, h]) hlabels hind horder

end HXP5C43NAux

theorem P5C43N.unitProof_P5C43N : P5C43N.UNIT_P5C43N := by
  exact ⟨HXP5C43NAux.partS, HXP5C43NAux.partSR⟩
