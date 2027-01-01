/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7ratt
public import Library.Steps.P7pos
public import Library.Steps.P7dict
public import Library.Steps.P7t21

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Paper53

open F16 FUSS P1OF
open scoped Classical
open private bd_act move_inv act_apply from Library.Steps.P1hom
open private gamma_inv from Library.Steps.P7dict
attribute [local instance] FUSS.FussVtx.linearOrder

noncomputable section

section Coefficients

variable {I : Type}

/-- Rational chains with support in the indicated finite set of faces. -/
def supportedChains (s : Finset I) : Submodule ℚ (I → ℚ) where
  carrier := {x | ∀ i, i ∉ s → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a x hx i hi
    change a * x i = 0
    rw [hx i hi, mul_zero]

/-- The integral lattice in a rational space of chains, using the face coordinates. -/
def integralChains (U : Submodule ℚ (I → ℚ)) : Submodule ℤ U where
  carrier := {x | ∀ i, ∃ a : ℤ, (a : ℚ) = (x : I → ℚ) i}
  zero_mem' := fun _ => ⟨0, Int.cast_zero⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    refine ⟨a + b, ?_⟩
    change ((a + b : ℤ) : ℚ) = (x : I → ℚ) i + (y : I → ℚ) i
    rw [Int.cast_add, ha, hb]
  smul_mem' := by
    intro a x hx i
    obtain ⟨b, hb⟩ := hx i
    refine ⟨a * b, ?_⟩
    change ((a * b : ℤ) : ℚ) = a • (x : I → ℚ) i
    rw [Int.cast_mul, hb, zsmul_eq_mul]

end Coefficients

section Parking

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

abbrev Label (B : Type) := (B →₀ ℝ) × ℕ
abbrev Face (B : Type) := Finset (FussVtx B)
abbrev Chain (B : Type) := Face B → ℚ

theorem exists_wordOrder : ∃ ρ : Label B → ℕ, IsLabOrd cs χ m ρ := by
  let s := labelsM cs m
  let e := Fintype.equivFin ↥s
  let N := Fintype.card ↥s
  let ρ (a : Label B) : ℕ :=
    pos χ m a * N + if ha : a ∈ s then (e ⟨a, ha⟩).val else 0
  have hstep (a : Label B) (ha : a ∈ s) (b : Label B) (hb : b ∈ s)
      (h : pos χ m a < pos χ m b) : ρ a < ρ b := by
    simp only [ρ, dite_eq_left ha, dite_eq_left hb]
    calc
      _ < (pos χ m a + 1) * N := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left (e ⟨a, ha⟩).isLt _
      _ ≤ pos χ m b * N := Nat.mul_le_mul_right _ h
      _ ≤ _ := Nat.le_add_right _ _
  refine ⟨ρ, ?_, hstep⟩
  intro a ha b hb he
  have hp : pos χ m a = pos χ m b := by
    rcases lt_trichotomy (pos χ m a) (pos χ m b) with h | h | h
    · exact (hstep a ha b hb h).ne he |>.elim
    · exact h
    · exact (hstep b hb a ha h).ne he.symm |>.elim
  change a ∈ s at ha
  change b ∈ s at hb
  simp only [ρ, dite_eq_left ha, dite_eq_left hb, hp, Nat.add_left_cancel_iff] at he
  exact congrArg Subtype.val (e.injective (Fin.ext he))

/-- Word positions, with any fixed order for the ties. -/
def wordOrder : Label B → ℕ := (exists_wordOrder cs χ m).choose

private theorem wordOrder_spec : IsLabOrd cs χ m (wordOrder cs χ m) :=
  (exists_wordOrder cs χ m).choose_spec

/-- The parking faces `[f,z]`, with the positive-label restriction when requested. -/
def parkingComplex (positive : Bool) : Finset (Face B) :=
  if positive then P1T51B.cpfPos cs χ m else cpfL cs χ m

theorem mem_parkingComplex (positive : Bool) (S : Face B) :
    S ∈ parkingComplex cs χ m positive ↔
      ∃ (f : Finset (Label B)) (z : W), f ∈ gammaP χ m ∧
        (positive = true → ∀ a ∈ f, a.1 ∈ positiveRoots cs) ∧ S = pf χ f z := by
  cases positive <;>
    simp [parkingComplex, P1T51B.cpfPos, cpfL, Finset.mem_image, Prod.exists, eq_comm, and_assoc]

/-- The companion coordinates and the point coordinates in the paper give the same faces. -/
theorem mem_parkingComplex_pointFrame (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (positive : Bool) (S : Face B) :
    S ∈ parkingComplex cs χ m positive ↔
      ∃ (f : Finset (Label B)) (z : W), f ∈ gammaP χ m ∧
        (positive = true → ∀ a ∈ f, a.1 ∈ positiveRoots cs) ∧ S = P7DICT.capFace χ f z := by
  have dict := P7DICT.unitProof_P7DICT.2.1 B W M cs hirr χ m hm
  rw [mem_parkingComplex]
  constructor
  · rintro ⟨f, z, hf, hp, rfl⟩
    refine ⟨f, z * (χ.prod false)⁻¹, hf, hp, ?_⟩
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      (dict f hf (z * (χ.prod false)⁻¹)).1.symm
  · rintro ⟨f, z, hf, hp, rfl⟩
    exact ⟨f, z * χ.prod false, hf, hp, (dict f hf z).1⟩

/-- The same parking faces, expressed using the printed ordered Wall form criterion. -/
theorem mem_parkingComplex_wall (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (positive : Bool) (S : Face B) :
    S ∈ parkingComplex cs χ m positive ↔
      ∃ (f : Finset (Label B)) (z : W), f ⊆ labelsM cs m ∧
        (∀ a ∈ f, ∀ b ∈ f, wordOrder cs χ m a < wordOrder cs χ m b →
          CAP11CX.Eform cs (P7DICT.gamC χ) a.1 b.1 = 0) ∧
        (positive = true → ∀ a ∈ f, a.1 ∈ positiveRoots cs) ∧
        S = P7DICT.capFace χ f z := by
  have wall (f : Finset (Label B)) (hf : f ⊆ labelsM cs m) :=
    (P7T21.unitProof_P7T21 B W M cs hirr χ m hm (wordOrder cs χ m)
      (wordOrder_spec cs χ m) (P7DICT.gamC χ) rfl f hf).2
  rw [mem_parkingComplex_pointFrame cs χ m hirr hm]
  constructor
  · rintro ⟨f, z, hf, hp, he⟩
    have hl : f ⊆ labelsM cs m := by
      unfold gammaP at hf
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1
    exact ⟨f, z, hl, (wall f hl).mp hf, hp, he⟩
  · rintro ⟨f, z, hl, hw, hp, he⟩
    exact ⟨f, z, (wall f hl).mpr hw, hp, he⟩

omit [Fintype B] [Finite W] in
theorem pf_card (f : Finset (Label B)) (z : W) : (pf χ f z).card = f.card :=
  Finset.card_image_of_injective _ (P1FCP.pf_inj χ z)

theorem parkingFace_card_le (hirr : IsIrreducible M) (hm : 1 ≤ m) {positive : Bool}
    {S : Face B} (hS : S ∈ parkingComplex cs χ m positive) :
    S.card ≤ Fintype.card B := by
  obtain ⟨f, z, hf, _, rfl⟩ := (mem_parkingComplex cs χ m positive S).mp hS
  obtain ⟨C, hC⟩ := HXP1T51BAux.first_cluster χ hirr hm (wordOrder_spec cs χ m) hf
  rw [pf_card cs χ f z, ← hC.1.2]
  exact Finset.card_le_card hC.2.1

/-- There are no augmented chains above degree `n - 1`. -/
theorem chains_above_top (hirr : IsIrreducible M) (hm : 1 ≤ m) (positive : Bool)
    (k : ℕ) (hk : Fintype.card B < k) :
    supportedChains ((parkingComplex cs χ m positive).filter fun S => S.card = k) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro c hc
  suffices hzero : c = 0 by
    rw [hzero]
    exact Submodule.zero_mem _
  funext S
  apply hc
  intro hS
  obtain ⟨hface, hcard⟩ := Finset.mem_filter.mp hS
  have hbound := parkingFace_card_le cs χ m hirr hm hface
  omega

/-- Faces of degree `n - 1` in the augmented chain complex. -/
def topFaces (positive : Bool) : Finset (Face B) :=
  (parkingComplex cs χ m positive).filter fun S => S.card = Fintype.card B

/-- The augmented boundary uses the word order to orient every face. -/
def boundary : Chain B →ₗ[ℚ] Chain B where
  toFun := P1HOM.bdCh cs χ m (wordOrder cs χ m)
  map_add' := by
    intro x y
    funext T
    simp only [P1HOM.bdCh, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  map_smul' := by
    intro a x
    funext T
    simp only [P1HOM.bdCh, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

/-- The reduced top homology over `ℚ`, realized as cycles because there are no higher faces. -/
def topHomologyQ (positive : Bool) : Submodule ℚ (Chain B) :=
  supportedChains (topFaces cs χ m positive) ⊓ (boundary cs χ m).ker

/-- The reduced top homology over `ℤ`, in the integral coordinates on the oriented faces. -/
abbrev topHomologyZ (positive : Bool) :=
  integralChains (topHomologyQ cs χ m positive)

theorem mem_topHomologyQ (positive : Bool) (c : Chain B) :
    c ∈ topHomologyQ cs χ m positive ↔
      (∀ S, c S ≠ 0 → S ∈ topFaces cs χ m positive) ∧
       P1HOM.bdCh cs χ m (wordOrder cs χ m) c = 0 := by
  change ((∀ S, S ∉ topFaces cs χ m positive → c S = 0) ∧ _) ↔ _
  exact and_congr_left' ⟨fun h S hc => by by_contra hs; exact hc (h S hs),
    fun h S hs => by by_contra hc; exact hs (h S hc)⟩

/-- The homology map induced by `[f,z] ↦ [f,wz]`. -/
def homologyAction (positive : Bool) (w : W) : Module.End ℚ (topHomologyQ cs χ m positive) where
  toFun c := ⟨P1HOM.actCh cs w c, by
    obtain ⟨hc, hb⟩ := (mem_topHomologyQ cs χ m positive c).mp c.property
    apply (mem_topHomologyQ cs χ m positive _).mpr
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [act_apply] at hS
      obtain ⟨hF, hcard⟩ := Finset.mem_filter.mp (hc _ hS)
      obtain ⟨f, z, hf, hp, he⟩ := (mem_parkingComplex cs χ m positive _).mp hF
      have he' : S = pf χ f (w * z) := by
        have h := move_inv (cs := cs) w⁻¹ S
        change (S.image (P1FCP.tk cs w⁻¹)).image (P1FCP.tk cs (w⁻¹)⁻¹) = S at h
        rw [inv_inv, he, ← P1FCP.pf_mul] at h
        exact h.symm
      refine Finset.mem_filter.mpr ⟨(mem_parkingComplex cs χ m positive S).mpr
        ⟨f, w * z, hf, hp, he'⟩, ?_⟩
      rw [he] at hcard
      rw [he', pf_card, ← pf_card cs χ f z, hcard]
    · rw [bd_act, hb]
      rfl⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- `dim Fix(w)` in the geometric reflection representation. -/
def fixedDimension (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker
    (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id))

/-- The arrangement parameter for the full or positive complex. -/
def parameter (positive : Bool) : ℤ :=
  if positive then (m : ℤ) * (P2L2.hC χ : ℤ) - 1 else (m : ℤ) * (P2L2.hC χ : ℤ) + 1

omit [Finite W] in
/-- The Coxeter number is the order of the paper's bipartite Coxeter element. -/
theorem coxeterNumber_eq : P2L2.hC χ = orderOf (P7DICT.gamC χ) := by
  change orderOf (χ.prod true * χ.prod false) = _
  rw [← gamma_inv χ, orderOf_inv]

end Parking

/-- Corollary 5.3, The ordinary character. -/
def OrdinaryCharacter : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ positive : Bool,
      let t := parameter cs χ m positive
      (∀ w : W,
        ((LinearMap.trace ℚ (topHomologyQ cs χ m positive)
          (homologyAction cs χ m positive w)) : ℝ) =
          LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs w) *
            (t : ℝ) ^ fixedDimension cs w) ∧
      (Module.finrank ℤ (topHomologyZ cs χ m positive) : ℤ) = t ^ Fintype.card B

section Coefficients

variable {I : Type}

private theorem supported_finite (s : Finset I) (U : Submodule ℚ (I → ℚ))
    (h : U ≤ supportedChains s) : Module.Finite ℚ U := by
  let restrict : U →ₗ[ℚ] (↥s → ℚ) :=
    { toFun := fun x i => x.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective restrict
  intro x y he
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ s
  · exact congrFun he ⟨i, hi⟩
  · exact ((h x.prop) i hi).trans ((h y.prop) i hi).symm

private theorem integral_rank (s : Finset I) (U : Submodule ℚ (I → ℚ))
    (h : U ≤ supportedChains s) :
    Module.finrank ℤ (integralChains U) = Module.finrank ℚ U := by
  let i : ℤ →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ
  have : IsLocalizedModule (Submonoid.pos ℤ) i := by
    dsimp [i]
    infer_instance
  let f := (integralChains U).subtype
  have : IsLocalizedModule (Submonoid.pos ℤ) f := by
    refine ⟨?_, ?_, ?_⟩
    · intro d
      rw [← (Algebra.lsmul ℤ (A := ℚ) ℤ U).commutes]
      exact (IsLocalization.map_units ℚ d).map _
    · intro x
      obtain ⟨d, hd⟩ := IsLocalizedModule.exist_integer_multiples
        (Submonoid.pos ℤ) i s (x : I → ℚ)
      have hx : (d.val • x : U) ∈ integralChains U := by
        intro a
        by_cases ha : a ∈ s
        · exact hd a ha
        · refine ⟨0, ?_⟩
          change (0 : ℚ) = d.val • (x : I → ℚ) a
          rw [(h x.prop) a ha, smul_zero]
      exact ⟨⟨⟨d.val • x, hx⟩, d⟩, rfl⟩
    · intro x y he
      exact ⟨1, congrArg (fun x => (1 : Submonoid.pos ℤ) • x) (Subtype.ext he)⟩
  exact (IsLocalizedModule.isBaseChange (Submonoid.pos ℤ) ℚ f).finrank_eq.symm

end Coefficients

section Geometry

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem det_simple (i : B) :
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i)) = -1 := by
  let b : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
  let σ := F16.CoxeterSystem.geometricRepresentation cs
  let A := LinearMap.toMatrix b b (σ (cs.simple i))
  have hEntry (j k : B) : A j k = (σ (cs.simple i) (F16.simpleRoot k)) j := by
    simp only [A, LinearMap.toMatrix_apply, b, Finsupp.coe_basisSingleOne, F16.simpleRoot]
    rfl
  have hdiag : A i i = -1 := by
    rw [hEntry, F16.Glue.geometricRepresentation_simple_simpleRoot]
    simp [F16.simpleRoot]
  have hA : A = (1 : Matrix B B ℝ).updateRow i (A i) := by
    ext j k
    by_cases hj : j = i
    · subst j
      simp
    · rw [Matrix.updateRow_ne hj, hEntry, F16.Glue.geometricRepresentation_simple_apply]
      simp [F16.simpleRoot, Finsupp.single_apply, hj, Matrix.one_apply, eq_comm]
  have hrow : (∑ j, A i j • (1 : Matrix B B ℝ) j) = A i := by
    funext k
    simp [Finset.sum_apply, Matrix.one_apply, mul_ite]
  rw [← LinearMap.det_toMatrix b]
  change A.det = -1
  nth_rewrite 1 [hA]
  rw [← hrow, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one, hdiag]

private theorem det_geometric (w : W) :
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs w) = (-1 : ℝ) ^ cs.length w := by
  obtain ⟨l, hred, rfl⟩ := cs.exists_isReduced w
  rw [hred.eq]
  clear hred
  induction l with
  | nil => simp
  | cons i l ih =>
    change _ = (-1 : ℝ) ^ (l.length + 1)
    rw [cs.wordProd_cons, map_mul, map_mul, det_simple, ih, pow_succ, mul_comm]

end Geometry

section Proof

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

private theorem full_top_cycles (c : Chain B) :
    c ∈ topHomologyQ cs χ m false ↔
      P1HOM.IsTopCyc cs χ m (wordOrder cs χ m) (IsCl χ m) c := by
  have he (S : Face B) : S ∈ topFaces cs χ m false ↔
      ∃ (f : Finset (Label B)) (z : W), IsCl χ m f ∧ S = pf χ f z := by
    rw [topFaces, Finset.mem_filter, mem_parkingComplex]
    constructor
    · rintro ⟨⟨f, z, hf, _, rfl⟩, hcard⟩
      exact ⟨f, z, ⟨hf, (pf_card cs χ f z).symm.trans hcard⟩, rfl⟩
    · rintro ⟨f, z, hf, rfl⟩
      exact ⟨⟨f, z, hf.1, by simp, rfl⟩, (pf_card cs χ f z).trans hf.2⟩
  simp only [mem_topHomologyQ, he, P1HOM.IsTopCyc]

private theorem positive_top_cycles (c : Chain B) :
    c ∈ topHomologyQ cs χ m true ↔ P1PSORT.IsRatTopPos cs χ m (wordOrder cs χ m) c := by
  simp only [mem_topHomologyQ, topFaces, Finset.mem_filter, parkingComplex, ite_true,
    P1PSORT.IsRatTopPos]

end Proof

theorem ordinaryCharacter : OrdinaryCharacter := by
  intro B W _ _ _ M cs hirr χ m hm positive
  let U := topHomologyQ cs χ m positive
  let t := parameter cs χ m positive
  let ρ := wordOrder cs χ m
  let χ' := P1T51B.swapC χ
  let ρ' := wordOrder cs χ' m
  have hρ := wordOrder_spec cs χ m
  have hρ' := wordOrder_spec cs χ' m
  have hU : U ≤ supportedChains (topFaces cs χ m positive) := inf_le_left
  have : Module.Finite ℚ U := supported_finite _ U hU
  let k := Module.finrank ℚ U
  let b : Module.Basis (Fin k) ℚ U := Module.finBasis ℚ U
  let β (i : Fin k) : Chain B := b i
  have hli : LinearIndependent ℚ β :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hspan : Submodule.span ℚ (Set.range β) = U := by
    change Submodule.span ℚ (Set.range (U.subtype ∘ ⇑b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hchar : (k : ℤ) = t ^ Fintype.card B ∧
      ∀ (w : W) (A : Matrix (Fin k) (Fin k) ℚ),
        (∀ j, P1HOM.actCh cs w (β j) = ∑ i, A i j • β i) →
        A.trace = (-1 : ℚ) ^ cs.length w * (t : ℚ) ^ fixedDimension cs w := by
    cases positive
    · have h := (CAP43Z.unitProof_CAP43Z B W M cs hirr χ m hm ρ hρ ρ' hρ').1
      exact h k β (fun i => (full_top_cycles cs χ m _).mp (b i).prop) hli
        (fun z hz => by rw [hspan]; exact (full_top_cycles cs χ m z).mpr hz)
    · obtain ⟨_, _, _, h, _⟩ :=
        P7POS.unitProof_P7POS B W M cs hirr χ m hm ρ hρ ρ' hρ'
      exact h k β (fun i => (positive_top_cycles cs χ m _).mp (b i).prop) hli
        (fun z hz => by rw [hspan]; exact (positive_top_cycles cs χ m z).mpr hz)
  refine ⟨?_, ?_⟩
  · intro w
    let T : Module.End ℚ U := homologyAction cs χ m positive w
    let A := LinearMap.toMatrix b b T
    have hcol (j : Fin k) : P1HOM.actCh cs w (β j) = ∑ i, A i j • β i := by
      change U.subtype (T (b j)) = ∑ i, A i j • U.subtype (b i)
      have he := congrArg U.subtype (b.sum_repr (T (b j)))
      simpa only [map_sum, map_smul, LinearMap.toMatrix_apply, A] using he.symm
    have htrace := (LinearMap.trace_eq_matrix_trace ℚ b T).trans (hchar.2 w A hcol)
    have htraceReal := congrArg (fun q : ℚ => (q : ℝ)) htrace
    push_cast at htraceReal
    rw [det_geometric cs w]
    exact htraceReal
  · change (Module.finrank ℤ (integralChains U) : ℤ) = t ^ Fintype.card B
    rw [integral_rank _ U hU]
    exact hchar.1

end

end Paper53

/-! Bridge to the library: each local abbreviation is the library object. -/
theorem OCBridge.bridge_Label : @Paper53.Label = @PaperVII.RelativeAttachment.Label := rfl
theorem OCBridge.bridge_Face : @Paper53.Face = @PaperVII.RelativeAttachment.Face := rfl
theorem OCBridge.bridge_Chain : @Paper53.Chain = @PaperVII.RelativeAttachment.Chain := rfl
