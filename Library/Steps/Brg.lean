/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shfin
public import Library.Base061.RankApi
public import Library.Base035.ReflRoot
public import Library.Base002.Basic
public import Library.StepsJ.Lredacc1.Cand

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace BRG

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- for every finite
Coxeter system with at least one node (the Coxeter graph need not be connected), every colouring `χ` of the nodes by
two classes of pairwise commuting simple reflections and every `w ∈ W`, the orbit complex `K(S, w)` of the library's
vertex map `S ∘ w` on the library's `CPF(W)` is pure and shellable, and Cohen-Macaulay over `ℤ`. -/
def UNIT_BRG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    Nonempty B → ∀ (χ : Bicolouring cs) (w : W),
      SHL.Shellable (Kfw cs χ Refl.S w) ∧ IsCM (Kfw cs χ Refl.S w)

end BRG

namespace HXBRGAux

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

section Split

variable {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (p : B → Prop) [DecidablePred p]

/-- The Coxeter matrix restricted to the nodes with `p`. -/
def restr : CoxeterMatrix {b // p b} where
  M := fun i j => M i.1 j.1
  isSymm := Matrix.IsSymm.ext (fun i j => M.symmetric j.1 i.1)
  diagonal i := M.diagonal i.1
  off_diagonal i j h := M.off_diagonal i.1 j.1 (fun e => h (Subtype.ext e))

theorem restr_apply (i j : {b // p b}) : restr M p i j = M i.1 j.1 := rfl

/-- The images of the simple reflections in the group of the restricted matrix (`1` off `p`). -/
noncomputable def fC : B → (restr M p).Group := fun b => if h : p b then (restr M p).simple ⟨b, h⟩ else 1

variable {M p}

/-- No edge between the nodes with `p` and the others. -/
def Split : Prop := ∀ b b', p b → ¬ p b' → M b b' = 2

theorem Split.symm' (hp : Split (M := M) (p := p)) : ∀ b b', ¬ p b → p b' → M b b' = 2 :=
  fun b b' hb hb' => by rw [M.symmetric]; exact hp b' b hb' hb

theorem Split.neg (hp : Split (M := M) (p := p)) : Split (M := M) (p := fun b => ¬ p b) :=
  fun b b' hb hb' => hp.symm' b b' hb (not_not.mp hb')

theorem fC_liftable (hp : Split (M := M) (p := p)) : M.IsLiftable (fC M p) := by
  intro i j
  by_cases hi : p i <;> by_cases hj : p j
  · simp only [fC, dif_pos hi, dif_pos hj]
    have := (restr M p).toCoxeterSystem.simple_mul_simple_pow ⟨i, hi⟩ ⟨j, hj⟩
    simpa [restr_apply] using this
  · simp only [fC, dif_pos hi, dif_neg hj, mul_one, hp i j hi hj]
    rw [pow_two]; exact (restr M p).toCoxeterSystem.simple_mul_simple_self ⟨i, hi⟩
  · simp only [fC, dif_neg hi, dif_pos hj, one_mul, hp.symm' i j hi hj]
    rw [pow_two]; exact (restr M p).toCoxeterSystem.simple_mul_simple_self ⟨j, hj⟩
  · simp [fC, dif_neg hi, dif_neg hj]

variable {W : Type} [Group W] (cs : CoxeterSystem M W)

/-- The projection `W → W_p` (`W_p` the group of the restricted matrix). -/
noncomputable def psi (hp : Split (M := M) (p := p)) : W →* (restr M p).Group :=
  cs.lift ⟨fC M p, fC_liftable hp⟩

/-- The inclusion `W_p → W`. -/
noncomputable def iota : (restr M p).Group →* W :=
  (restr M p).toCoxeterSystem.lift ⟨fun i => cs.simple i.1, fun i j => cs.simple_mul_simple_pow i.1 j.1⟩

theorem psi_simple (hp : Split (M := M) (p := p)) (b : B) : psi cs hp (cs.simple b) = fC M p b := by
  simp [psi, CoxeterSystem.lift_apply_simple]

theorem iota_simple (i : {b // p b}) : iota cs ((restr M p).simple i) = cs.simple i.1 := by
  have := (restr M p).toCoxeterSystem.lift_apply_simple
    (f := fun i : {b // p b} => cs.simple i.1) (fun i j => cs.simple_mul_simple_pow i.1 j.1) i
  simpa [iota] using this

theorem psi_iota (hp : Split (M := M) (p := p)) (x : (restr M p).Group) : psi cs hp (iota cs x) = x := by
  have : (psi cs hp).comp (iota cs) = MonoidHom.id _ := by
    apply (restr M p).toCoxeterSystem.ext_simple
    intro i
    simp only [MonoidHom.comp_apply, CoxeterMatrix.toCoxeterSystem_simple, iota_simple, psi_simple, fC,
      dif_pos i.2, MonoidHom.id_apply]
  exact congrArg (fun f => f x) this

theorem psi_iota_neg (hp : Split (M := M) (p := p)) (x : (restr M (fun b => ¬ p b)).Group) :
    psi cs hp (iota cs x) = 1 := by
  have : (psi cs hp).comp (iota (p := fun b => ¬ p b) cs) = 1 := by
    apply (restr M (fun b => ¬ p b)).toCoxeterSystem.ext_simple
    intro i
    simp only [MonoidHom.comp_apply, CoxeterMatrix.toCoxeterSystem_simple, iota_simple, psi_simple, fC,
      dif_neg i.2, MonoidHom.one_apply]
  exact congrArg (fun f => f x) this

theorem psi_neg_iota (hp : Split (M := M) (p := p)) (x : (restr M p).Group) :
    psi cs hp.neg (iota cs x) = 1 := by
  have : (psi cs hp.neg).comp (iota (p := p) cs) = 1 := by
    apply (restr M p).toCoxeterSystem.ext_simple
    intro i
    simp only [MonoidHom.comp_apply, CoxeterMatrix.toCoxeterSystem_simple, iota_simple, psi_simple, fC,
      not_not.mpr i.2, dif_neg, not_false_eq_true, MonoidHom.one_apply]
  exact congrArg (fun f => f x) this

theorem psi_surj2 (hp : Split (M := M) (p := p)) (x : (restr M p).Group)
    (y : (restr M (fun b => ¬ p b)).Group) : ∃ u : W, psi cs hp u = x ∧ psi cs hp.neg u = y := by
  refine ⟨iota cs x * iota cs y, ?_, ?_⟩
  · rw [map_mul, psi_iota cs hp, psi_iota_neg cs hp, mul_one]
  · rw [map_mul, psi_neg_iota cs hp, one_mul]
    exact psi_iota cs hp.neg y

theorem finite_restr [Finite W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p)) : Finite (restr M p).Group :=
  Finite.of_surjective (psi cs hp) (fun x => ⟨iota cs x, psi_iota cs hp x⟩)

end Split
set_option linter.unusedSectionVars false

section Geom

variable {B : Type} [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]

/-- The embedding of the vectors of the block `p` into `B →₀ ℝ`. -/
noncomputable def emb (p : B → Prop) : ({b // p b} →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Subtype.val

theorem emb_apply_val (x : {b // p b} →₀ ℝ) (i : {b // p b}) : emb p x i.1 = x i :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i

theorem emb_apply_not (x : {b // p b} →₀ ℝ) {b : B} (hb : ¬ p b) : emb p x b = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, rfl⟩; exact hb i.2)

theorem emb_single (i : {b // p b}) (c : ℝ) : emb p (Finsupp.single i c) = Finsupp.single i.1 c :=
  Finsupp.mapDomain_single

theorem emb_injective : Function.Injective (emb p) := Finsupp.mapDomain_injective Subtype.val_injective

theorem grep_simple {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (b : B) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple b) = F16.CoxeterMatrix.geometricReflection M b := by
  simp [F16.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]

theorem refl_apply {C : Type} (N : CoxeterMatrix C) (b : C) (v : C →₀ ℝ) :
    F16.CoxeterMatrix.geometricReflection N b v =
      v - (2 * F16.CoxeterMatrix.geometricForm N (Finsupp.single b 1) v) • Finsupp.single b 1 := by
  simp only [F16.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem form_single {C : Type} (N : CoxeterMatrix C) (b : C) (v : C →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm N (Finsupp.single b 1) v =
      Finsupp.linearCombination ℝ (fun i : C => -Real.cos (Real.pi / (N b i : ℝ))) v := by
  simp only [F16.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]

theorem form_single_emb (b : B) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (Finsupp.single b 1) (emb p x) =
      Finsupp.linearCombination ℝ (fun i : {b // p b} => -Real.cos (Real.pi / (M b i.1 : ℝ))) x := by
  rw [form_single, emb, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

theorem refl_emb_pos (b : B) (hb : p b) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricReflection M b (emb p x) =
      emb p (F16.CoxeterMatrix.geometricReflection (restr M p) ⟨b, hb⟩ x) := by
  rw [refl_apply, refl_apply, form_single_emb, form_single, map_sub, map_smul, emb_single]
  rfl

theorem refl_emb_neg (hp : Split (M := M) (p := p)) (b : B) (hb : ¬ p b) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricReflection M b (emb p x) = emb p x := by
  have h0 : (fun i : {b // p b} => -Real.cos (Real.pi / (M b i.1 : ℝ))) = 0 := by
    funext i
    rw [hp.symm' b i.1 hb i.2]
    simp [Real.cos_pi_div_two]
  rw [refl_apply, form_single_emb, h0, Finsupp.linearCombination_zero_apply]
  simp

variable {W : Type} [Group W] (cs : CoxeterSystem M W)

/-- The geometric representation acts block by block: on the block `p` as the geometric representation of the
restricted system at the projection `psi`. -/
theorem grep_emb (hp : Split (M := M) (p := p)) (w : W) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs w (emb p x) =
      emb p (F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp w) x) := by
  revert x
  refine cs.simple_induction_left (p := fun w => ∀ x : {b // p b} →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs w (emb p x) =
        emb p (F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp w) x)) w ?_ ?_
  · intro x; simp
  · intro w b ih x
    rw [map_mul, Module.End.mul_apply, ih, map_mul, map_mul, Module.End.mul_apply, grep_simple, psi_simple]
    by_cases hb : p b
    · rw [fC, dif_pos hb, ← CoxeterMatrix.toCoxeterSystem_simple, grep_simple, refl_emb_pos b hb]
    · rw [fC, dif_neg hb, map_one, Module.End.one_apply, refl_emb_neg hp b hb]

end Geom

section Colour

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]

theorem form_simple_emb_pos {m : B} (hm : p m) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot m) (emb p x) =
      F16.CoxeterMatrix.geometricForm (restr M p) (F16.simpleRoot (⟨m, hm⟩ : {b // p b})) x := by
  rw [F16.simpleRoot, F16.simpleRoot, form_single_emb, form_single]
  rfl

theorem form_simple_emb_neg (hp : Split (M := M) (p := p)) {m : B} (hm : ¬ p m) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot m) (emb p x) = 0 := by
  have h0 : (fun i : {b // p b} => -Real.cos (Real.pi / (M m i.1 : ℝ))) = 0 := by
    funext i
    rw [hp.symm' m i.1 hm i.2]
    simp [Real.cos_pi_div_two]
  rw [F16.simpleRoot, form_single_emb, h0, Finsupp.linearCombination_zero_apply]

theorem emb_apply_pos (x : {b // p b} →₀ ℝ) {m : B} (hm : p m) : emb p x m = x ⟨m, hm⟩ :=
  emb_apply_val x ⟨m, hm⟩

theorem emb_eq_single (a : {b // p b} →₀ ℝ) (b : B) (c : ℝ) (hc : c ≠ 0) :
    emb p a = Finsupp.single b c ↔ ∃ h : p b, a = Finsupp.single ⟨b, h⟩ c := by
  constructor
  · intro he
    have hb : p b := by
      by_contra hb
      have h1 := congrArg (fun v : B →₀ ℝ => v b) he
      simp only [emb_apply_not a hb, Finsupp.single_eq_same] at h1
      exact hc h1.symm
    exact ⟨hb, emb_injective (he.trans (emb_single ⟨b, hb⟩ c).symm)⟩
  · rintro ⟨hb, rfl⟩
    exact emb_single _ _

theorem emb_eq_simple (a : {b // p b} →₀ ℝ) (b : B) :
    emb p a = F16.simpleRoot b ↔ ∃ h : p b, a = F16.simpleRoot (⟨b, h⟩ : {b // p b}) :=
  emb_eq_single a b 1 one_ne_zero

theorem emb_eq_neg_simple (a : {b // p b} →₀ ℝ) (b : B) :
    emb p a = -F16.simpleRoot b ↔ ∃ h : p b, a = -F16.simpleRoot (⟨b, h⟩ : {b // p b}) := by
  simp only [F16.simpleRoot, ← Finsupp.single_neg]
  exact emb_eq_single a b (-1) (by norm_num)

theorem simpleRoot_emb (i : {b // p b}) : emb p (F16.simpleRoot i) = F16.simpleRoot i.1 :=
  emb_single i 1

variable {W : Type} [Group W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))

/-- The colouring of the block `p`. -/
def chiR (χ : Bicolouring cs) : Bicolouring (restr M p).toCoxeterSystem where
  colour i := χ.colour i.1
  comm i j h := by
    have := (χ.comm i.1 j.1 h).map (psi cs hp)
    rw [psi_simple, psi_simple, fC, fC, dif_pos i.2, dif_pos j.2] at this
    exact this

theorem prod_emb (χ : Bicolouring cs) (ε : Bool) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (emb p x) =
      emb p (F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem ((chiR cs hp χ).prod ε) x) := by
  ext m
  rw [F61.RankApi.IndepAux.prodX_coord]
  by_cases hm : p m
  · simp only [emb_apply_pos _ hm]
    rw [F61.RankApi.IndepAux.prodX_coord, form_simple_emb_pos hm]
    rfl
  · rw [emb_apply_not _ hm, emb_apply_not _ hm, form_simple_emb_neg hp hm]
    simp

theorem cox_emb (χ : Bicolouring cs) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (emb p x) =
      emb p (F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem
        ((chiR cs hp χ).prod true * (chiR cs hp χ).prod false) x) := by
  rw [map_mul, Module.End.mul_apply, prod_emb cs hp, prod_emb cs hp, map_mul, Module.End.mul_apply]

theorem Rphi_emb (χ : Bicolouring cs) (a : {b // p b} →₀ ℝ) :
    Rphi χ (emb p a) = emb p (Rphi (chiR cs hp χ) a) := by
  classical
  have h1 : (∃ i, χ.colour i = false ∧ emb p a = F16.simpleRoot i) ↔
      (∃ i, (chiR cs hp χ).colour i = false ∧ a = F16.simpleRoot i) := by
    constructor
    · rintro ⟨i, hc, he⟩
      obtain ⟨h, rfl⟩ := (emb_eq_simple a i).1 he
      exact ⟨⟨i, h⟩, hc, rfl⟩
    · rintro ⟨i, hc, rfl⟩
      exact ⟨i.1, hc, simpleRoot_emb i⟩
  have h2 : (∃ i, χ.colour i = true ∧ emb p a = -F16.simpleRoot i) ↔
      (∃ i, (chiR cs hp χ).colour i = true ∧ a = -F16.simpleRoot i) := by
    constructor
    · rintro ⟨i, hc, he⟩
      obtain ⟨h, rfl⟩ := (emb_eq_neg_simple a i).1 he
      exact ⟨⟨i, h⟩, hc, rfl⟩
    · rintro ⟨i, hc, rfl⟩
      exact ⟨i.1, hc, by rw [map_neg, simpleRoot_emb]⟩
  unfold Rphi
  by_cases c1 : ∃ i, (chiR cs hp χ).colour i = false ∧ a = F16.simpleRoot i
  · rw [if_pos (h1.2 c1), if_pos c1, map_neg]
  · rw [if_neg (mt h1.1 c1), if_neg c1]
    by_cases c2 : ∃ i, (chiR cs hp χ).colour i = true ∧ a = -F16.simpleRoot i
    · rw [if_pos (h2.2 c2), if_pos c2, map_neg]
    · rw [if_neg (mt h2.1 c2), if_neg c2, cox_emb cs hp]

theorem Rphi_iter_emb (χ : Bicolouring cs) (k : ℕ) (a : {b // p b} →₀ ℝ) :
    (Rphi χ)^[k] (emb p a) = emb p ((Rphi (chiR cs hp χ))^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Rphi_emb cs hp]

theorem Sphi_emb (χ : Bicolouring cs) (a : {b // p b} →₀ ℝ) :
    Sphi χ (emb p a) = emb p (Sphi (chiR cs hp χ) a) := by
  classical
  have h1 : (∃ i, χ.colour i = false ∧ emb p a = -F16.simpleRoot i) ↔
      (∃ i, (chiR cs hp χ).colour i = false ∧ a = -F16.simpleRoot i) := by
    constructor
    · rintro ⟨i, hc, he⟩
      obtain ⟨h, rfl⟩ := (emb_eq_neg_simple a i).1 he
      exact ⟨⟨i, h⟩, hc, rfl⟩
    · rintro ⟨i, hc, rfl⟩
      exact ⟨i.1, hc, by rw [map_neg, simpleRoot_emb]⟩
  have h2 : (∃ i, χ.colour i = true ∧ (emb p a = F16.simpleRoot i ∨ emb p a = -F16.simpleRoot i)) ↔
      (∃ i, (chiR cs hp χ).colour i = true ∧ (a = F16.simpleRoot i ∨ a = -F16.simpleRoot i)) := by
    constructor
    · rintro ⟨i, hc, he | he⟩
      · obtain ⟨h, rfl⟩ := (emb_eq_simple a i).1 he
        exact ⟨⟨i, h⟩, hc, Or.inl rfl⟩
      · obtain ⟨h, rfl⟩ := (emb_eq_neg_simple a i).1 he
        exact ⟨⟨i, h⟩, hc, Or.inr rfl⟩
    · rintro ⟨i, hc, rfl | rfl⟩
      · exact ⟨i.1, hc, Or.inl (simpleRoot_emb i)⟩
      · exact ⟨i.1, hc, Or.inr (by rw [map_neg, simpleRoot_emb])⟩
  unfold Sphi
  by_cases c1 : ∃ i, (chiR cs hp χ).colour i = false ∧ a = -F16.simpleRoot i
  · rw [if_pos (h1.2 c1), if_pos c1]
  · rw [if_neg (mt h1.1 c1), if_neg c1]
    by_cases c2 : ∃ i, (chiR cs hp χ).colour i = true ∧ (a = F16.simpleRoot i ∨ a = -F16.simpleRoot i)
    · rw [if_pos (h2.2 c2), if_pos c2, map_neg]
    · rw [if_neg (mt h2.1 c2), if_neg c2, prod_emb cs hp]

theorem mem_lev0 {C : Type} [Fintype C] {N : CoxeterMatrix C} {G : Type} [Group G] {cs' : CoxeterSystem N G}
    (χ : Bicolouring cs') (a : C →₀ ℝ) : a ∈ lev χ 0 ↔ ∃ j, χ.colour j = false ∧ a = -F16.simpleRoot j := by
  simp only [lev, Nat.zero_mod, Nat.zero_div, Function.iterate_zero, Set.image_id, ↓reduceIte, Set.mem_setOf_eq]

theorem lev0_emb (χ : Bicolouring cs) (a : {b // p b} →₀ ℝ) :
    emb p a ∈ lev χ 0 ↔ a ∈ lev (chiR cs hp χ) 0 := by
  rw [mem_lev0, mem_lev0]
  constructor
  · rintro ⟨i, hc, he⟩
    obtain ⟨h, rfl⟩ := (emb_eq_neg_simple a i).1 he
    exact ⟨⟨i, h⟩, hc, rfl⟩
  · rintro ⟨i, hc, rfl⟩
    exact ⟨i.1, hc, by rw [map_neg, simpleRoot_emb]⟩

theorem xv_emb [Finite W] (χ : Bicolouring cs) (a : {b // p b} →₀ ℝ) :
    xv χ (emb p a) = emb p (xv (chiR cs hp χ) a) := by
  haveI := finite_restr cs hp
  apply (F16.one_sub_cox_bijective cs χ).1.1
  rw [LinearMap.sub_apply, LinearMap.id_apply, (F16.one_sub_cox_bijective cs χ).2, LinearMap.sub_apply,
    LinearMap.id_apply, cox_emb cs hp, ← map_sub, (F16.one_sub_cox_bijective _ (chiR cs hp χ)).2]

end Colour

section Roots

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem mem_aPos' {C G : Type} [Fintype C] [Group G] [Finite G] {N : CoxeterMatrix C} (cs' : CoxeterSystem N G)
    (a : C →₀ ℝ) :
    a ∈ aPos cs' ↔ (∃ (w : G) (i : C), F16.CoxeterSystem.geometricRepresentation cs' w (F16.simpleRoot i) = a ∧
      IsNonneg a) ∨ ∃ i, a = -F16.simpleRoot i := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨⟨w, i, h⟩, hn⟩ | ⟨i, h⟩)
    · exact Or.inl ⟨w, i, h, hn⟩
    · exact Or.inr ⟨i, h.symm⟩
  · rintro (⟨w, i, h, hn⟩ | ⟨i, h⟩)
    · exact Or.inl ⟨⟨w, i, h⟩, hn⟩
    · exact Or.inr ⟨i, h.symm⟩

theorem mem_gammaC' {C G : Type} [Fintype C] [Group G] [Finite G] {N : CoxeterMatrix C} {cs' : CoxeterSystem N G}
    (χ : Bicolouring cs') (f : Finset (C →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs' ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

theorem mem_cpf' {C G : Type} [Fintype C] [Group G] [Finite G] {N : CoxeterMatrix C} {cs' : CoxeterSystem N G}
    (χ : Bicolouring cs') (s : Finset (CPFVtx C)) :
    s ∈ cpf cs' χ ↔ ∃ f ∈ gammaC χ, ∃ u : G,
      s = f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs' u (xv χ a)⟩ : CPFVtx C)) := by
  classical
  simp only [cpf, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, u, hf, rfl⟩; exact ⟨f, hf, u, rfl⟩
  · rintro ⟨f, hf, u, rfl⟩; exact ⟨f, u, hf, rfl⟩

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]

theorem isNonneg_emb (v : {b // p b} →₀ ℝ) : IsNonneg (emb p v) ↔ IsNonneg v := by
  constructor
  · intro h i; have := h i.1; rwa [emb_apply_val] at this
  · intro h m
    by_cases hm : p m
    · rw [emb_apply_pos _ hm]; exact h _
    · rw [emb_apply_not _ hm]

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))

include hp in
theorem aPos_emb [Finite (restr M p).Group] {a : {b // p b} →₀ ℝ} (ha : a ∈ aPos (restr M p).toCoxeterSystem) :
    emb p a ∈ aPos cs := by
  rw [mem_aPos'] at ha ⊢
  rcases ha with ⟨w, i, h, hn⟩ | ⟨i, rfl⟩
  · refine Or.inl ⟨iota cs w, i.1, ?_, (isNonneg_emb a).2 hn⟩
    rw [← simpleRoot_emb, grep_emb cs hp, psi_iota cs hp, h]
  · exact Or.inr ⟨i.1, by rw [map_neg, simpleRoot_emb]⟩

include hp in
theorem aPos_cases [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group] {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) :
    (∃ a' ∈ aPos (restr M p).toCoxeterSystem, a = emb p a') ∨
      (∃ a' ∈ aPos (restr M (fun b => ¬ p b)).toCoxeterSystem, a = emb (fun b => ¬ p b) a') := by
  rw [mem_aPos'] at ha
  rcases ha with ⟨w, i, h, hn⟩ | ⟨i, rfl⟩
  · by_cases hi : p i
    · have e : a = emb p (F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp w)
          (F16.simpleRoot (⟨i, hi⟩ : {b // p b}))) := by
        rw [← grep_emb cs hp, simpleRoot_emb, h]
      refine Or.inl ⟨_, ?_, e⟩
      rw [mem_aPos']
      exact Or.inl ⟨_, _, rfl, (isNonneg_emb _).1 (e ▸ hn)⟩
    · have e : a = emb (fun b => ¬ p b) (F16.CoxeterSystem.geometricRepresentation
          (restr M (fun b => ¬ p b)).toCoxeterSystem (psi cs hp.neg w)
          (F16.simpleRoot (⟨i, hi⟩ : {b // ¬ p b}))) := by
        rw [← grep_emb cs hp.neg, simpleRoot_emb, h]
      refine Or.inr ⟨_, ?_, e⟩
      rw [mem_aPos']
      exact Or.inl ⟨_, _, rfl, (isNonneg_emb _).1 (e ▸ hn)⟩
  · by_cases hi : p i
    · refine Or.inl ⟨-F16.simpleRoot (⟨i, hi⟩ : {b // p b}), ?_, by rw [map_neg, simpleRoot_emb]⟩
      rw [mem_aPos']; exact Or.inr ⟨_, rfl⟩
    · refine Or.inr ⟨-F16.simpleRoot (⟨i, hi⟩ : {b // ¬ p b}), ?_, by rw [map_neg, simpleRoot_emb]⟩
      rw [mem_aPos']; exact Or.inr ⟨_, rfl⟩

theorem compat_emb_iff (χ : Bicolouring cs) (a b : {b // p b} →₀ ℝ) :
    Compat χ (emb p a) (emb p b) ↔ Compat (chiR cs hp χ) a b := by
  constructor
  · rintro ⟨k, i, h1, h2⟩
    rw [Rphi_iter_emb cs hp] at h1 h2
    obtain ⟨hi, h1'⟩ := (emb_eq_neg_simple _ i).1 h1
    refine ⟨k, ⟨i, hi⟩, h1', ?_⟩
    rwa [emb_apply_pos _ hi] at h2
  · rintro ⟨k, j, h1, h2⟩
    refine ⟨k, j.1, ?_, ?_⟩
    · rw [Rphi_iter_emb cs hp, h1, map_neg, simpleRoot_emb]
    · rw [Rphi_iter_emb cs hp, emb_apply_val]; exact h2

include hp in
theorem compat_cross {p' : B → Prop} [DecidablePred p'] (hp' : Split (M := M) (p := p'))
    (hdis : ∀ b, p b → ¬ p' b) [Finite (restr M p).Group] (χ : Bicolouring cs)
    {a : {b // p b} →₀ ℝ} (ha : a ∈ aPos (restr M p).toCoxeterSystem) (b : {b // p' b} →₀ ℝ) :
    Compat χ (emb p a) (emb p' b) := by
  obtain ⟨k, j, h⟩ := F49.C1Api.exists_iterate_neg _ (chiR cs hp χ) ha
  refine ⟨k, j.1, ?_, ?_⟩
  · rw [Rphi_iter_emb cs hp, h, map_neg, simpleRoot_emb]
  · rw [Rphi_iter_emb cs hp', emb_apply_not _ (hdis j.1 j.2)]

end Roots

section Cpf

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]

/-- A vertex of the block `p` as a vertex of `CPF(W)`. -/
noncomputable def PhiV (p : B → Prop) (v : CPFVtx {b // p b}) : CPFVtx B := ⟨emb p v.root, emb p v.pt⟩

theorem PhiV_injective : Function.Injective (PhiV p) := by
  rintro ⟨r1, p1⟩ ⟨r2, p2⟩ h
  simp only [PhiV, CPFVtx.mk.injEq] at h
  rw [emb_injective h.1, emb_injective h.2]

/-- The vertex map from the join `CPF(W_p) * CPF(W_¬p)` to `CPF(W)`. -/
noncomputable def Phi (p : B → Prop) : CPFVtx {b // p b} ⊕ₗ CPFVtx {b // ¬ p b} → CPFVtx B :=
  fun z => Sum.elim (PhiV p) (PhiV (fun b => ¬ p b)) (ofLex z)

theorem image_joinFace (s : Finset (CPFVtx {b // p b})) (t : Finset (CPFVtx {b // ¬ p b})) :
    (F2.joinFace s t).image (Phi p) = s.image (PhiV p) ∪ t.image (PhiV (fun b => ¬ p b)) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, (HXREDJAux.mem_inl' s t x).1 hz, rfl⟩
    · exact Or.inr ⟨y, (HXREDJAux.mem_inr' s t y).1 hz, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨toLex (Sum.inl x), (HXREDJAux.mem_inl' s t x).2 hx, rfl⟩
    · exact ⟨toLex (Sum.inr y), (HXREDJAux.mem_inr' s t y).2 hy, rfl⟩

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))

theorem vtx_emb (χ : Bicolouring cs) (u : W) (a : {b // p b} →₀ ℝ) :
    (⟨emb p a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ (emb p a))⟩ : CPFVtx B) =
      PhiV p ⟨a, F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp u)
        (xv (chiR cs hp χ) a)⟩ := by
  rw [xv_emb cs hp, grep_emb cs hp]
  rfl

theorem image_vtx (χ : Bicolouring cs) (u : W) (f : Finset ({b // p b} →₀ ℝ)) :
    (f.image (emb p)).image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) =
      (f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp u)
        (xv (chiR cs hp χ) a)⟩ : CPFVtx {b // p b}))).image (PhiV p) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun a _ => vtx_emb cs hp χ u a)

/-- `CPF(W)` is the image of the join `CPF(W_p) * CPF(W_¬p)` (no edge between the two blocks). -/
theorem cpf_split [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) :
    cpf cs χ = (F2.join (cpf (restr M p).toCoxeterSystem (chiR cs hp χ))
      (cpf (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ))).image (Finset.image (Phi p)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨f, hf, u, rfl⟩ := (mem_cpf' χ s).1 hs
    obtain ⟨hfa, hfc⟩ := (mem_gammaC' χ f).1 hf
    let fC := (aPos (restr M p).toCoxeterSystem).filter (fun a => emb p a ∈ f)
    let fD := (aPos (restr M (fun b => ¬ p b)).toCoxeterSystem).filter (fun a => emb (fun b => ¬ p b) a ∈ f)
    have hfeq : f = fC.image (emb p) ∪ fD.image (emb (fun b => ¬ p b)) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, fC, fD]
      constructor
      · intro ha
        rcases aPos_cases cs hp (hfa ha) with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩
        · exact Or.inl ⟨a', ⟨ha', ha⟩, rfl⟩
        · exact Or.inr ⟨a', ⟨ha', ha⟩, rfl⟩
      · rintro (⟨a', ⟨_, h⟩, rfl⟩ | ⟨a', ⟨_, h⟩, rfl⟩) <;> exact h
    have hfC : fC ∈ gammaC (chiR cs hp χ) := (mem_gammaC' _ _).2 ⟨Finset.filter_subset _ _,
      fun a ha b hb hab => (compat_emb_iff cs hp χ a b).1 (hfc _ (Finset.mem_filter.1 ha).2 _
        (Finset.mem_filter.1 hb).2 (fun e => hab (emb_injective e)))⟩
    have hfD : fD ∈ gammaC (chiR cs hp.neg χ) := (mem_gammaC' _ _).2 ⟨Finset.filter_subset _ _,
      fun a ha b hb hab => (compat_emb_iff cs hp.neg χ a b).1 (hfc _ (Finset.mem_filter.1 ha).2 _
        (Finset.mem_filter.1 hb).2 (fun e => hab (emb_injective e)))⟩
    refine Finset.mem_image.2 ⟨_, (HXREDJAux.mem_jn _ _ _).2 ⟨_, (mem_cpf' _ _).2 ⟨fC, hfC, psi cs hp u, rfl⟩,
      _, (mem_cpf' _ _).2 ⟨fD, hfD, psi cs hp.neg u, rfl⟩, rfl⟩, ?_⟩
    rw [image_joinFace, ← image_vtx cs hp χ u, ← image_vtx cs hp.neg χ u, ← Finset.image_union, ← hfeq]
  · intro hs
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨sC, hsC, sD, hsD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hS
    obtain ⟨fC, hfC, uC, rfl⟩ := (mem_cpf' _ _).1 hsC
    obtain ⟨fD, hfD, uD, rfl⟩ := (mem_cpf' _ _).1 hsD
    obtain ⟨u, hu1, hu2⟩ := psi_surj2 cs hp uC uD
    obtain ⟨hCa, hCc⟩ := (mem_gammaC' _ _).1 hfC
    obtain ⟨hDa, hDc⟩ := (mem_gammaC' _ _).1 hfD
    rw [mem_cpf']
    refine ⟨fC.image (emb p) ∪ fD.image (emb (fun b => ¬ p b)), (mem_gammaC' _ _).2 ⟨?_, ?_⟩, u, ?_⟩
    · refine Finset.union_subset (Finset.image_subset_iff.2 fun a ha => aPos_emb cs hp (hCa ha))
        (Finset.image_subset_iff.2 fun a ha => aPos_emb cs hp.neg (hDa ha))
    · intro a ha b hb hab
      rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb <;>
        obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 ha <;> obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.1 hb
      · exact (compat_emb_iff cs hp χ a1 b1).2 (hCc a1 ha1 b1 hb1 (fun e => hab (by rw [e])))
      · exact compat_cross cs hp hp.neg (fun b h hn => hn h) χ (hCa ha1) b1
      · exact compat_cross cs hp.neg hp (fun b h => h) χ (hDa ha1) b1
      · exact (compat_emb_iff cs hp.neg χ a1 b1).2 (hDc a1 ha1 b1 hb1 (fun e => hab (by rw [e])))
    · rw [image_joinFace, Finset.image_union, image_vtx cs hp χ u, image_vtx cs hp.neg χ u, hu1, hu2]

end Cpf

section SMap

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The S formula at a vertex, with ANY `u` (independence of the chosen `u`). -/
def G3S {C G : Type} [Fintype C] [Group G] [Finite G] {N : CoxeterMatrix C} (cs' : CoxeterSystem N G)
    (χ : Bicolouring cs') : Prop :=
  ∀ a ∈ aPos cs', ∀ u : G, Sx χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs' u (xv χ a)⟩ =
    ⟨Sphi χ a, F16.CoxeterSystem.geometricRepresentation cs' (u * lam χ a) (xv χ (Sphi χ a))⟩

theorem mem_verts_cpf {C G : Type} [Fintype C] [DecidableEq C] [Group G] [Finite G] {N : CoxeterMatrix C}
    (cs' : CoxeterSystem N G) (χ : Bicolouring cs') {a : C →₀ ℝ} (ha : a ∈ aPos cs') :
    (⟨a, xv χ a⟩ : CPFVtx C) ∈ verts (cpf cs' χ) := by
  have hs : ({⟨a, xv χ a⟩} : Finset (CPFVtx C)) ∈ cpf cs' χ :=
    (F16.singleton_mem_cpf cs' χ _).2 ⟨ha, 1, by simp⟩
  rw [verts, Finset.mem_filter]
  exact ⟨Finset.mem_biUnion.2 ⟨_, hs, Finset.mem_singleton_self _⟩, hs⟩

theorem G3S_irr {C G : Type} [Fintype C] [DecidableEq C] [Group G] [Finite G] {N : CoxeterMatrix C}
    (cs' : CoxeterSystem N G) (hN : IsIrreducible N) (χ : Bicolouring cs') : G3S cs' χ := by
  intro a ha u
  let Q : F18.CoxFactor := ⟨C, N, G, cs', χ, hN⟩
  have heq := (F44.jvtgt Q Refl.S).2.1
  have hv0 := mem_verts_cpf cs' χ ha
  let q0 := chooseU χ a (xv χ a)
  have hq0 : F16.CoxeterSystem.geometricRepresentation cs' q0 (xv χ a) = xv χ a :=
    Classical.epsilon_spec (p := fun y : G => F16.CoxeterSystem.geometricRepresentation cs' y (xv χ a) = xv χ a)
      ⟨1, by simp⟩
  have hfix : act cs' q0⁻¹ ⟨a, xv χ a⟩ = ⟨a, xv χ a⟩ := by
    simp only [act, CPFVtx.mk.injEq, true_and]
    conv_lhs => rw [← hq0]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have h1 : Sx χ (act cs' q0⁻¹ ⟨a, xv χ a⟩) = act cs' q0⁻¹ (Sx χ ⟨a, xv χ a⟩) := heq q0⁻¹ _ hv0
  rw [hfix] at h1
  have hS0 : Sx χ ⟨a, xv χ a⟩ = ⟨Sphi χ a, F16.CoxeterSystem.geometricRepresentation cs' (q0 * lam χ a)
      (xv χ (Sphi χ a))⟩ := rfl
  have hp0 : F16.CoxeterSystem.geometricRepresentation cs' (q0 * lam χ a) (xv χ (Sphi χ a)) =
      F16.CoxeterSystem.geometricRepresentation cs' (lam χ a) (xv χ (Sphi χ a)) := by
    have h2 := congrArg CPFVtx.pt h1
    rw [hS0] at h2
    have h2' : F16.CoxeterSystem.geometricRepresentation cs' (q0 * lam χ a) (xv χ (Sphi χ a)) =
        F16.CoxeterSystem.geometricRepresentation cs' q0⁻¹
          (F16.CoxeterSystem.geometricRepresentation cs' (q0 * lam χ a) (xv χ (Sphi χ a))) := h2
    rw [h2', ← Module.End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have h3 : Sx χ (act cs' u ⟨a, xv χ a⟩) = act cs' u (Sx χ ⟨a, xv χ a⟩) := heq u _ hv0
  change Sx χ (act cs' u ⟨a, xv χ a⟩) = _
  rw [h3, hS0]
  simp only [act, CPFVtx.mk.injEq, true_and]
  rw [hp0, map_mul, Module.End.mul_apply]

theorem rootRefl_neg_simple {C G : Type} [Group G] {N : CoxeterMatrix C} (cs' : CoxeterSystem N G) (k : C) :
    rootRefl cs' (-F16.simpleRoot k) = cs'.simple k := by
  classical
  have h1 : IsRootReflection cs' (-F16.simpleRoot k) (cs'.simple k) := by
    refine ⟨cs'.simple k, k, ?_, ?_⟩
    · rw [grep_simple, refl_apply, F16.simpleRoot, form_single, Finsupp.linearCombination_single]
      ext i
      by_cases h : k = i <;> simp [Finsupp.single_apply, h, Real.cos_pi] <;> norm_num
    · rw [cs'.inv_simple, cs'.simple_mul_simple_self, one_mul]
  have h2 : IsRootReflection cs' (-F16.simpleRoot k) (rootRefl cs' (-F16.simpleRoot k)) :=
    Classical.epsilon_spec ⟨_, h1⟩
  exact F35.ReflRoot.isRootReflection_unique cs' h2 h1

theorem aPos_ne_zero {C G : Type} [Fintype C] [Group G] [Finite G] {N : CoxeterMatrix C} (cs' : CoxeterSystem N G)
    {a : C →₀ ℝ} (ha : a ∈ aPos cs') : a ≠ 0 := by
  rw [mem_aPos'] at ha
  rcases ha with ⟨w, i, h, _⟩ | ⟨i, rfl⟩
  · rintro rfl
    have h' := congrArg (F16.CoxeterSystem.geometricRepresentation cs' w⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at h'
    have := congrArg (fun v : C →₀ ℝ => v i) h'
    simp [F16.simpleRoot] at this
  · intro h
    have := congrArg (fun v : C →₀ ℝ => v i) h
    simp [F16.simpleRoot] at this

theorem Sphi_ne_zero {C G : Type} [Fintype C] [Group G] {N : CoxeterMatrix C} {cs' : CoxeterSystem N G}
    (χ : Bicolouring cs') {a : C →₀ ℝ} (ha : a ≠ 0) : Sphi χ a ≠ 0 := by
  unfold Sphi
  split_ifs
  · exact ha
  · exact neg_ne_zero.2 ha
  · intro h
    apply ha
    have := F61.RankApi.IndepAux.prodX_invol cs' χ true a
    rw [h, map_zero] at this
    exact this.symm

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))

theorem psi_lvl0 (χ : Bicolouring cs) (a : {b // p b} →₀ ℝ) :
    psi cs hp (lvlFactor χ (emb p a) 0) = lvlFactor (chiR cs hp χ) a 0 := by
  unfold lvlFactor
  by_cases h : a ∈ lev (chiR cs hp χ) 0
  · rw [if_pos ((lev0_emb cs hp χ a).2 h), if_pos h]
    obtain ⟨k, _, rfl⟩ := (mem_lev0 _ a).1 h
    rw [map_neg, simpleRoot_emb, rootRefl_neg_simple, rootRefl_neg_simple, psi_simple, fC, dif_pos k.2]
    rfl
  · rw [if_neg (mt (lev0_emb cs hp χ a).1 h), if_neg h, map_one]

theorem psi_prod_act (χ : Bicolouring cs) (ε : Bool) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp (χ.prod ε)) x =
      F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem ((chiR cs hp χ).prod ε) x := by
  apply emb_injective
  rw [← grep_emb cs hp, prod_emb cs hp]

theorem psi_lam (χ : Bicolouring cs) (a : {b // p b} →₀ ℝ) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp (lam χ (emb p a))) x =
      F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (lam (chiR cs hp χ) a) x := by
  unfold lam
  rw [map_mul, map_mul, Module.End.mul_apply, psi_prod_act cs hp, psi_lvl0 cs hp, map_mul, Module.End.mul_apply]

theorem act_PhiV (u : W) (v : CPFVtx {b // p b}) :
    act cs u (PhiV p v) = PhiV p (act (restr M p).toCoxeterSystem (psi cs hp u) v) := by
  simp only [act, PhiV, grep_emb cs hp]

theorem Sx_PhiV [Finite (restr M p).Group] (χ : Bicolouring cs) (hG : G3S (restr M p).toCoxeterSystem (chiR cs hp χ))
    {a : {b // p b} →₀ ℝ} (ha : a ∈ aPos (restr M p).toCoxeterSystem) (z : (restr M p).Group) :
    Sx χ (PhiV p ⟨a, F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem z (xv (chiR cs hp χ) a)⟩) =
      PhiV p (Sx (chiR cs hp χ) ⟨a, F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem z
        (xv (chiR cs hp χ) a)⟩) := by
  let y := F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem z (xv (chiR cs hp χ) a)
  let g := chooseU χ (emb p a) (emb p y)
  have hg : F16.CoxeterSystem.geometricRepresentation cs g (xv χ (emb p a)) = emb p y :=
    Classical.epsilon_spec (p := fun u : W => F16.CoxeterSystem.geometricRepresentation cs u (xv χ (emb p a)) = emb p y)
      ⟨iota cs z, by rw [xv_emb cs hp, grep_emb cs hp, psi_iota cs hp]⟩
  rw [xv_emb cs hp, grep_emb cs hp] at hg
  have hg' := emb_injective hg
  change (⟨Sphi χ (emb p a), F16.CoxeterSystem.geometricRepresentation cs (g * lam χ (emb p a))
      (xv χ (Sphi χ (emb p a)))⟩ : CPFVtx B) = _
  change _ = PhiV p (Sx (chiR cs hp χ) ⟨a, y⟩)
  rw [← hg', hG a ha (psi cs hp g)]
  simp only [PhiV, Sphi_emb cs hp, xv_emb cs hp, map_mul, Module.End.mul_apply, grep_emb cs hp, psi_lam cs hp]

theorem G3S_split [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs)
    (hC : G3S (restr M p).toCoxeterSystem (chiR cs hp χ))
    (hD : G3S (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ)) : G3S cs χ := by
  intro a ha u
  rcases aPos_cases cs hp ha with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩
  · rw [vtx_emb cs hp χ u a', Sx_PhiV cs hp χ hC ha', hC a' ha']
    simp only [PhiV, Sphi_emb cs hp, xv_emb cs hp, map_mul, Module.End.mul_apply, grep_emb cs hp, psi_lam cs hp]
  · rw [vtx_emb cs hp.neg χ u a', Sx_PhiV cs hp.neg χ hD ha', hD a' ha']
    simp only [PhiV, Sphi_emb cs hp.neg, xv_emb cs hp.neg, map_mul, Module.End.mul_apply, grep_emb cs hp.neg,
      psi_lam cs hp.neg]

theorem Tmap_PhiV [Finite (restr M p).Group] (χ : Bicolouring cs) (hG : G3S (restr M p).toCoxeterSystem (chiR cs hp χ))
    (w : W) {v : CPFVtx {b // p b}} {s : Finset (CPFVtx {b // p b})}
    (hs : s ∈ cpf (restr M p).toCoxeterSystem (chiR cs hp χ)) (hv : v ∈ s) :
    Tmap χ Refl.S w (PhiV p v) = PhiV p (Tmap (chiR cs hp χ) Refl.S (psi cs hp w) v) := by
  obtain ⟨f, hf, u, rfl⟩ := (mem_cpf' _ _).1 hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  have haP := ((mem_gammaC' _ _).1 hf).1 ha
  change Sx χ (act cs w (PhiV p _)) = PhiV p (Sx (chiR cs hp χ) (act _ (psi cs hp w) _))
  rw [act_PhiV cs hp]
  simp only [act]
  rw [← Module.End.mul_apply, ← map_mul, Sx_PhiV cs hp χ hG haP]

end SMap

section OrbitImage

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- An atom moved by a vertex map. -/
def atomMap (φ : V → V') (a : AtomOf V) : AtomOf V' := ⟨a.val.image φ⟩

theorem image_subset_iff_of_injOn {φ : V → V'} {R : Set V} (hinj : Set.InjOn φ R) {s t : Finset V}
    (hs : ∀ v ∈ s, v ∈ R) (ht : ∀ v ∈ t, v ∈ R) : s.image φ ⊆ t.image φ ↔ s ⊆ t := by
  constructor
  · intro h v hv
    obtain ⟨w, hw, he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem φ hv))
    rwa [← hinj (ht w hw) (hs v hv) he]
  · exact Finset.image_subset_image

theorem image_eq_iff_of_injOn {φ : V → V'} {R : Set V} (hinj : Set.InjOn φ R) {s t : Finset V}
    (hs : ∀ v ∈ s, v ∈ R) (ht : ∀ v ∈ t, v ∈ R) : s.image φ = t.image φ ↔ s = t := by
  constructor
  · intro h
    exact le_antisymm ((image_subset_iff_of_injOn hinj hs ht).1 h.le) ((image_subset_iff_of_injOn hinj ht hs).1 h.ge)
  · rintro rfl; rfl

variable (Y : Finset (Finset V)) (T : V → V) (T' : V' → V') (φ : V → V') (R : Set V)
  (hR : ∀ s ∈ Y, ∀ v ∈ s, v ∈ R) (hTR : ∀ s ∈ Y, ∀ v ∈ s, T v ∈ R) (hinj : Set.InjOn φ R)
  (hcomm : ∀ s ∈ Y, ∀ v ∈ s, T' (φ v) = φ (T v))

include hR hTR hinj hcomm in
theorem inv_image_iff {s : Finset V} (hs : s ∈ Y) : (s.image φ).image T' = s.image φ ↔ s.image T = s := by
  have e : (s.image φ).image T' = (s.image T).image φ := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun v hv => hcomm s hs v hv)
  rw [e]
  refine image_eq_iff_of_injOn hinj ?_ (hR s hs)
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  exact hTR s hs w hw

include hR hTR hinj hcomm in
theorem atoms_image : F16.atoms (Y.image (Finset.image φ)) T' = (F16.atoms Y T).image (Finset.image φ) := by
  ext s'
  simp only [F16.atoms, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hne, hinv, hmin⟩
    refine ⟨s, ⟨hs, Finset.image_nonempty.1 hne, (inv_image_iff Y T T' φ R hR hTR hinj hcomm hs).1 hinv, ?_⟩, rfl⟩
    intro t ht hts htne htinv
    have := hmin (t.image φ) ⟨t, ht, rfl⟩ (Finset.image_subset_image hts) (Finset.image_nonempty.2 htne)
      ((inv_image_iff Y T T' φ R hR hTR hinj hcomm ht).2 htinv)
    exact (image_eq_iff_of_injOn hinj (hR t ht) (hR s hs)).1 this
  · rintro ⟨s, ⟨hs, hne, hinv, hmin⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, Finset.image_nonempty.2 hne, (inv_image_iff Y T T' φ R hR hTR hinj hcomm hs).2 hinv, ?_⟩
    rintro t' ⟨t, ht, rfl⟩ hts htne htinv
    have hts' := (image_subset_iff_of_injOn hinj (hR t ht) (hR s hs)).1 hts
    rw [hmin t ht hts' (Finset.image_nonempty.1 htne) ((inv_image_iff Y T T' φ R hR hTR hinj hcomm ht).1 htinv)]

include hR hTR hinj hcomm in
theorem orbitC_image :
    F16.orbitC (Y.image (Finset.image φ)) T' = (F16.orbitC Y T).image (Finset.image (atomMap φ)) := by
  have hA := atoms_image Y T T' φ R hR hTR hinj hcomm
  have hunion : ∀ A : Finset (AtomOf V), (A.image (atomMap φ)).biUnion AtomOf.val = (A.biUnion AtomOf.val).image φ := by
    intro A
    rw [Finset.biUnion_image, Finset.image_biUnion]
    rfl
  have hAR : ∀ a ∈ (F16.atoms Y T).map (AtomOf.emb V), ∀ v ∈ a.val, v ∈ R := by
    intro a ha v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ha
    exact hR s (Finset.mem_filter.1 hs).1 v hv
  have hmap : (F16.atoms (Y.image (Finset.image φ)) T').map (AtomOf.emb V') =
      ((F16.atoms Y T).map (AtomOf.emb V)).image (atomMap φ) := by
    rw [hA]
    ext a
    simp only [Finset.mem_map, Finset.mem_image, AtomOf.emb, Function.Embedding.coeFn_mk, atomMap]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨⟨s⟩, ⟨s, hs, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  ext A'
  simp only [F16.orbitC, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  rw [hmap]
  constructor
  · rintro ⟨hsub, hU⟩
    let A := ((F16.atoms Y T).map (AtomOf.emb V)).filter (fun a => atomMap φ a ∈ A')
    have hAA : A.image (atomMap φ) = A' := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, A]
      constructor
      · rintro ⟨a, ⟨_, h⟩, rfl⟩; exact h
      · intro hc
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hsub hc)
        exact ⟨a, ⟨ha, hc⟩, rfl⟩
    refine ⟨A, ⟨Finset.filter_subset _ _, ?_⟩, hAA⟩
    rw [← hAA, hunion] at hU
    obtain ⟨s, hs, he⟩ := hU
    have hsR := hR s hs
    have hUR : ∀ v ∈ A.biUnion AtomOf.val, v ∈ R := by
      intro v hv
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      exact hAR a (Finset.mem_filter.1 ha).1 v hva
    rwa [(image_eq_iff_of_injOn hinj hsR hUR).1 he] at hs
  · rintro ⟨A, ⟨hsub, hU⟩, rfl⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_image_of_mem _ (hsub ha)
    · rw [hunion]
      exact ⟨_, hU, rfl⟩

include hR hTR hinj hcomm in
theorem shellable_orbit_image (hK : SHL.Shellable (F16.orbitC Y T)) :
    SHL.Shellable (F16.orbitC (Y.image (Finset.image φ)) T') := by
  rw [orbitC_image Y T T' φ R hR hTR hinj hcomm]
  refine (HXREDJAux.shellable_image (atomMap φ) _ ?_ hK).1
  intro a ha b hb he
  obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨B', hB, hbB⟩ := Finset.mem_biUnion.1 hb
  have ha' := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 haA
  have hb' := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1 hbB
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ha'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb'
  have e : s.image φ = t.image φ := congrArg AtomOf.val he
  have := (image_eq_iff_of_injOn hinj (hR s (Finset.mem_filter.1 hs).1) (hR t (Finset.mem_filter.1 ht).1)).1 e
  rw [this]

end OrbitImage

section Main

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]

theorem emb_eq_emb_neg {a : {b // p b} →₀ ℝ} {b : {b // ¬ p b} →₀ ℝ}
    (h : emb p a = emb (fun b => ¬ p b) b) : emb p a = 0 := by
  ext m
  by_cases hm : p m
  · rw [h, emb_apply_not b (not_not.mpr hm)]; rfl
  · rw [emb_apply_not a hm]; rfl

theorem Phi_injOn : Set.InjOn (Phi p) {z | (Phi p z).root ≠ 0} := by
  intro z hz z' hz' he
  rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases HXREDJAux.lex_cases' z' with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · rw [PhiV_injective (show PhiV p x = PhiV p x' from he)]
  · exact absurd (emb_eq_emb_neg (congrArg CPFVtx.root (show PhiV p x = PhiV (fun b => ¬ p b) y' from he))) hz
  · exact absurd (emb_eq_emb_neg (congrArg CPFVtx.root (show PhiV p x' = PhiV (fun b => ¬ p b) y from he.symm)))
      hz'
  · rw [PhiV_injective (show PhiV (fun b => ¬ p b) y = PhiV (fun b => ¬ p b) y' from he)]

theorem root_mem_aPos_of_mem {C G : Type} [Fintype C] [Group G] [Finite G] {N : CoxeterMatrix C}
    {cs' : CoxeterSystem N G} (χ : Bicolouring cs') {s : Finset (CPFVtx C)} (hs : s ∈ cpf cs' χ) {v : CPFVtx C}
    (hv : v ∈ s) : v.root ∈ aPos cs' := by
  obtain ⟨f, hf, u, rfl⟩ := (mem_cpf' _ _).1 hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  exact ((mem_gammaC' _ _).1 hf).1 ha

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))

theorem step_shell [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (w : W)
    (hGC : G3S (restr M p).toCoxeterSystem (chiR cs hp χ))
    (hGD : G3S (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ))
    (hSC : SHL.Shellable (Kfw (restr M p).toCoxeterSystem (chiR cs hp χ) Refl.S (psi cs hp w)))
    (hSD : SHL.Shellable (Kfw (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) Refl.S
      (psi cs hp.neg w))) :
    SHL.Shellable (Kfw cs χ Refl.S w) := by
  unfold Kfw at hSC hSD ⊢
  rw [cpf_split cs hp χ]
  refine shellable_orbit_image _ (REDJ.sumMap (Tmap (chiR cs hp χ) Refl.S (psi cs hp w))
    (Tmap (chiR cs hp.neg χ) Refl.S (psi cs hp.neg w))) (Tmap χ Refl.S w) (Phi p) {z | (Phi p z).root ≠ 0}
    ?_ ?_ Phi_injOn ?_ (HXREDJAux.orbj_B _ _ _ _ (HXREDJAux.empty_mem_cpf _ _) (HXREDJAux.empty_mem_cpf _ _)
      hSC hSD).1
  · intro s hs z hz
    obtain ⟨sC, hsC, sD, hsD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hs
    rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := root_mem_aPos_of_mem _ hsC ((HXREDJAux.mem_inl' _ _ _).1 hz)
      exact (map_ne_zero_iff _ emb_injective).2 (aPos_ne_zero _ hx)
    · have hy := root_mem_aPos_of_mem _ hsD ((HXREDJAux.mem_inr' _ _ _).1 hz)
      exact (map_ne_zero_iff _ emb_injective).2 (aPos_ne_zero _ hy)
  · intro s hs z hz
    obtain ⟨sC, hsC, sD, hsD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hs
    rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := root_mem_aPos_of_mem _ hsC ((HXREDJAux.mem_inl' _ _ _).1 hz)
      exact (map_ne_zero_iff _ emb_injective).2 (Sphi_ne_zero _ (aPos_ne_zero _ hx))
    · have hy := root_mem_aPos_of_mem _ hsD ((HXREDJAux.mem_inr' _ _ _).1 hz)
      exact (map_ne_zero_iff _ emb_injective).2 (Sphi_ne_zero _ (aPos_ne_zero _ hy))
  · intro s hs z hz
    obtain ⟨sC, hsC, sD, hsD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hs
    rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Tmap_PhiV cs hp χ hGC w hsC ((HXREDJAux.mem_inl' _ _ _).1 hz)
    · exact Tmap_PhiV cs hp.neg χ hGD w hsD ((HXREDJAux.mem_inr' _ _ _).1 hz)

omit [Fintype B] [DecidableEq B] [DecidablePred p] in
theorem exists_split (M : CoxeterMatrix B) (hne : Nonempty B) (hirr : ¬ IsIrreducible M) :
    ∃ q : B → Prop, Split (M := M) (p := q) ∧ (∃ b, q b) ∧ ∃ b, ¬ q b := by
  obtain ⟨b0⟩ := hne
  refine ⟨fun b => (coxeterGraph M).Reachable b0 b, ?_, ⟨b0, SimpleGraph.Reachable.refl b0⟩, ?_⟩
  · intro b b' hb hb'
    by_contra h
    apply hb'
    refine hb.trans (SimpleGraph.Adj.reachable ?_)
    rw [coxeterGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun e => hb' (e ▸ hb), Or.inl h⟩
  · by_contra hall
    push_neg at hall
    apply hirr
    haveI : Nonempty B := ⟨b0⟩
    exact ⟨⟨b0⟩, ⟨fun u v => (hall u).symm.trans (hall v)⟩⟩

end Main

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem main_aux (n : ℕ) : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), Fintype.card B ≤ n → Nonempty B → ∀ χ : Bicolouring cs,
      G3S cs χ ∧ ∀ w, SHL.Shellable (Kfw cs χ Refl.S w) := by
  induction n with
  | zero =>
    intro B W _ _ M _ _ cs hc hne
    have := Fintype.card_pos (α := B)
    omega
  | succ n ih =>
    intro B W _ _ M _ _ cs hc hne χ
    by_cases hirr : IsIrreducible M
    · exact ⟨G3S_irr cs hirr χ, fun w => SHFIN.unitProof_SHFIN.1 B W M cs hirr χ Refl.S w⟩
    · classical
      obtain ⟨p, hp, ⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := exists_split M hne hirr
      haveI := finite_restr cs hp
      haveI := finite_restr cs hp.neg
      have hcC : Fintype.card {b // p b} ≤ n := by
        have := Fintype.card_subtype_lt (p := p) (x := b2) hb2
        omega
      have hcD : Fintype.card {b // ¬ p b} ≤ n := by
        have := Fintype.card_subtype_lt (p := fun b => ¬ p b) (x := b1) (by simpa using hb1)
        omega
      obtain ⟨hGC, hSC⟩ := ih {b // p b} (restr M p).Group (restr M p) (restr M p).toCoxeterSystem hcC
        ⟨⟨b1, hb1⟩⟩ (chiR cs hp χ)
      obtain ⟨hGD, hSD⟩ := ih {b // ¬ p b} (restr M (fun b => ¬ p b)).Group (restr M (fun b => ¬ p b))
        (restr M (fun b => ¬ p b)).toCoxeterSystem hcD ⟨⟨b2, hb2⟩⟩ (chiR cs hp.neg χ)
      exact ⟨G3S_split cs hp χ hGC hGD, fun w => step_shell cs hp χ w hGC hGD (hSC _) (hSD _)⟩

end HXBRGAux

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem BRG.unitProof_BRG : BRG.UNIT_BRG := by
  intro B W _ _ M _ _ cs hne χ w
  have h := (HXBRGAux.main_aux (Fintype.card B) B W M cs le_rfl hne χ).2 w
  exact ⟨h, HXSHCMAux.shellable_cm _ _ h⟩
