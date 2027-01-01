/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.Brg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FSPL

open F1 F16 FUSS P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

/-- A vertex `(β, k, y)` of the part `p` as a vertex of the whole system: -/
noncomputable def padV {B : Type} [DecidableEq B] (p : B → Prop) [DecidablePred p] (v : FussVtx {b // p b}) : FussVtx B :=
  ⟨HXBRGAux.emb p v.root, v.colour, HXBRGAux.emb p v.pt⟩

/-- The vertex map from the join of the complexes of the two parts (vertices of the part `p` on the left, of the part `¬ p`
on the right) to the vertices of the whole system. -/
noncomputable def PhiF {B : Type} [DecidableEq B] (p : B → Prop) [DecidablePred p] :
    FussVtx {b // p b} ⊕ₗ FussVtx {b // ¬ p b} → FussVtx B :=
  fun z => Sum.elim (padV p) (padV (fun b => ¬ p b)) (ofLex z)

/-- for a finite Coxeter system, a split `p` of its nodes with no edge between the two
parts, a colouring `χ` and `m ≥ 1`, `CPF^(m)(W)` is the image under `PhiF p` of the join `CPF^(m)(W_p) * CPF^(m)(W_¬p)` of the
complexes of the two parts (their Coxeter matrices restricted, their colourings restricted, the same `m`). -/
def FSPLIT_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      cpfL cs χ m = (F2.join (cpfL (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
        (cpfL (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m)).image
          (Finset.image (PhiF p))

/-- with the same data, two vertices of faces of the join with the same image under
`PhiF p` are equal. -/
def FSPLIT_B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      ∀ S ∈ F2.join (cpfL (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (cpfL (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m),
        ∀ S' ∈ F2.join (cpfL (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (cpfL (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m),
        ∀ x ∈ S, ∀ y ∈ S', PhiF p x = PhiF p y → x = y

/-- both. -/
def UNIT_FSPL : Prop := FSPLIT_A ∧ FSPLIT_B

end FSPL

namespace HXFSPLAux

open F1 F16 FUSS P1OF HXBRGAux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FussVtx.linearOrder

local notation "padL(" p ")" => Prod.map (emb p) (id : ℕ → ℕ)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
variable (cs : CoxeterSystem M W) {p : B → Prop} [DecidablePred p]
variable (hp : Split (M := M) (p := p))

include hp in
/-- Applying the inverse group element locates the simple root in the same part. -/
theorem positive_pad (x : {b // p b} →₀ ℝ) :
    emb p x ∈ positiveRoots cs ↔ x ∈ positiveRoots (restr M p).toCoxeterSystem := by
  constructor
  · rintro ⟨⟨w, i, e⟩, hn⟩
    have back : emb p (CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem
        (psi cs hp w⁻¹) x) = simpleRoot i := by
      rw [← grep_emb cs hp, ← e]
      exact P1FCP.geo_inv cs w (simpleRoot i)
    obtain ⟨hi, _⟩ := (emb_eq_simple _ i).1 back
    refine ⟨⟨psi cs hp w, ⟨i, hi⟩, emb_injective ?_⟩, (isNonneg_emb _).1 hn⟩
    rw [← grep_emb cs hp, simpleRoot_emb]
    exact e
  · rintro ⟨⟨w, i, e⟩, hn⟩
    refine ⟨⟨iota cs w, i.val, ?_⟩, (isNonneg_emb _).2 hn⟩
    rw [← simpleRoot_emb i, grep_emb cs hp, psi_iota cs hp, e]

omit [DecidableEq B] in
private theorem label_data [Finite W] (m : ℕ) (a : (B →₀ ℝ) × ℕ) :
    a ∈ labelsM cs m ↔ (a.1 ∈ aPos cs ∧ a.2 ∈ Finset.Icc 1 m) ∧
      (a.1 ∈ positiveRoots cs ∨ a.2 = 1) := by
  classical
  simp only [labelsM, Finset.mem_filter, Finset.mem_product]

include hp in
theorem label_pad_iff [Finite W] [Finite (restr M p).Group] (m : ℕ)
    (a : ({b // p b} →₀ ℝ) × ℕ) (ha : a.1 ∈ aPos (restr M p).toCoxeterSystem) :
    padL(p) a ∈ labelsM cs m ↔ a ∈ labelsM (restr M p).toCoxeterSystem m := by
  rcases a with ⟨x, k⟩
  change x ∈ _ at ha
  simp only [label_data, Prod.map, id_eq, aPos_emb cs hp ha, ha, positive_pad cs hp]

include hp in
theorem label_cases [Finite W] [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group]
    {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) :
    (∃ x ∈ labelsM (restr M p).toCoxeterSystem m, a = padL(p) x) ∨
      (∃ y ∈ labelsM (restr M (fun b => ¬ p b)).toCoxeterSystem m, a = padL(fun b => ¬ p b) y) := by
  rcases a with ⟨x, k⟩
  have hx : x ∈ aPos cs := ((label_data cs m _).1 ha).1.1
  rcases aPos_cases cs hp hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Or.inl ⟨(u, k), (label_pad_iff cs hp m (u, k) hu).1 ha, rfl⟩
  · exact Or.inr ⟨(v, k), (label_pad_iff cs hp.neg m (v, k) hv).1 ha, rfl⟩

omit [Fintype B] [DecidableEq B] in
private theorem opposite_exists (χ : Bicolouring cs) :
    ∃ τ : Bicolouring cs, ∀ i, τ.colour i = !χ.colour i :=
  ⟨⟨fun i => !χ.colour i, fun i j h => χ.comm i j (Bool.not_inj h)⟩, fun _ => rfl⟩

omit [DecidableEq B] in
theorem rotation_of_opposite (χ τ : Bicolouring cs) (ht : ∀ i, τ.colour i = !χ.colour i) :
    RP χ = Rphi τ := by
  classical
  have prod (e : Bool) : τ.prod e = χ.prod (!e) := by
    unfold Bicolouring.prod
    refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, Bool.not_eq_eq_eq_not]
  funext x
  have h₁ : (∃ i, τ.colour i = false ∧ x = simpleRoot i) ↔
      (∃ i, χ.colour i = true ∧ x = simpleRoot i) := by simp [ht]
  have h₂ : (∃ i, τ.colour i = true ∧ x = -simpleRoot i) ↔
      (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by simp [ht]
  unfold RP Rphi
  rw [prod, prod]
  by_cases h : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [ite_eq_left h, ite_eq_left (h₁.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt h₁.1 h)]
    by_cases k : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [ite_eq_left k, ite_eq_left (h₂.2 k)]
    · rw [ite_eq_right k, ite_eq_right (mt h₂.1 k)]
      rfl

theorem root_rotation_pad (χ : Bicolouring cs) (x : {b // p b} →₀ ℝ) :
    RP χ (emb p x) = emb p (RP (chiR cs hp χ) x) := by
  obtain ⟨τ, ht⟩ := opposite_exists cs χ
  rw [rotation_of_opposite cs χ τ ht,
    rotation_of_opposite _ (chiR cs hp χ) (chiR cs hp τ) (fun i => ht i.1)]
  exact Rphi_emb cs hp τ x

theorem label_rotation_pad (χ : Bicolouring cs) (m : ℕ) (a : ({b // p b} →₀ ℝ) × ℕ) :
    rotP χ m (padL(p) a) = padL(p) (rotP (chiR cs hp χ) m a) := by
  rcases a with ⟨x, k⟩
  by_cases h : x ∈ positiveRoots (restr M p).toCoxeterSystem ∧ k < m
  · have h' : emb p x ∈ positiveRoots cs ∧ k < m := ⟨(positive_pad cs hp x).2 h.1, h.2⟩
    simp only [rotP, Prod.map, id_eq, ite_eq_left h', ite_eq_left h]
  · have h' : ¬ (emb p x ∈ positiveRoots cs ∧ k < m) :=
      fun z => h ⟨(positive_pad cs hp x).1 z.1, z.2⟩
    simp only [rotP, Prod.map, id_eq, ite_eq_right h', ite_eq_right h, root_rotation_pad cs hp]

theorem iterate_pad (χ : Bicolouring cs) (m n : ℕ) (a : ({b // p b} →₀ ℝ) × ℕ) :
    (rotP χ m)^[n] (padL(p) a) = padL(p) ((rotP (chiR cs hp χ) m)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, label_rotation_pad cs hp]

omit [DecidableEq B] in
/-- After finitely many colour increments there is one root rotation and the colour is 1. -/
private theorem advance_root (χ : Bicolouring cs) (m : ℕ) (x : B →₀ ℝ) (k : ℕ) :
    ∃ t, (rotP χ m)^[t] (x, k) = (RP χ x, 1) := by
  induction hd : m - k generalizing k with
  | zero =>
    refine ⟨1, ?_⟩
    change rotP χ m (x, k) = _
    exact ite_eq_right (fun h => by have : k < m := h.2; omega)
  | succ d ih =>
    by_cases h : x ∈ positiveRoots cs ∧ k < m
    · obtain ⟨t, ht⟩ := ih (k + 1) (by omega)
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, show rotP χ m (x, k) = (x, k+1) from ite_eq_left h]
      exact ht
    · exact ⟨1, show rotP χ m (x, k) = _ from ite_eq_right h⟩

omit [DecidableEq B] in
theorem reaches_negative [Finite W] (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ)
    (ha : a.1 ∈ aPos cs) : ∃ n i, (rotP χ m)^[n] a = (-simpleRoot i, 1) := by
  obtain ⟨τ, ht⟩ := opposite_exists cs χ
  have hr := rotation_of_opposite cs χ τ ht
  have hmem : Rphi τ a.1 ∈ aPos cs := F49.C1Api.iterate_mem cs τ ha 1
  obtain ⟨n, i, hi⟩ := F49.C1Api.exists_iterate_neg cs τ hmem
  have follow (j : ℕ) : ∃ t, (rotP χ m)^[t] a = ((RP χ)^[j+1] a.1, 1) := by
    induction j with
    | zero => exact advance_root cs χ m a.1 a.2
    | succ j ih =>
      obtain ⟨t, h₁⟩ := ih
      obtain ⟨s, h₂⟩ := advance_root cs χ m ((RP χ)^[j+1] a.1) 1
      exact ⟨s + t, by rw [Function.iterate_add_apply, h₁, h₂,
        Function.iterate_succ_apply' (RP χ) (j+1)]⟩
  obtain ⟨t, eqn⟩ := follow n
  exact ⟨t, i, by rw [eqn, hr, Function.iterate_succ_apply, hi]⟩

theorem compat_pad (χ : Bicolouring cs) (m : ℕ) (a b : ({i // p i} →₀ ℝ) × ℕ) :
    CompatP χ m (padL(p) a) (padL(p) b) ↔ CompatP (chiR cs hp χ) m a b := by
  constructor
  · rintro ⟨n, i, ea, eb⟩
    rw [iterate_pad cs hp] at ea eb
    obtain ⟨hi, er⟩ := (emb_eq_neg_simple _ i).1 (congrArg Prod.fst ea)
    have ek := congrArg Prod.snd ea
    refine ⟨n, ⟨i, hi⟩, Prod.ext er ek, ?_⟩
    exact (emb_apply_pos _ hi).symm.trans eb
  · rintro ⟨n, i, ea, eb⟩
    refine ⟨n, i.1, ?_, ?_⟩
    · rw [iterate_pad cs hp, ea]
      exact Prod.ext (by change emb p (-simpleRoot i) = -simpleRoot i.1; rw [map_neg, simpleRoot_emb]) rfl
    · rw [iterate_pad cs hp]
      exact (emb_apply_val _ i).trans eb

include hp in
theorem compat_disjoint {q : B → Prop} [DecidablePred q] (hq : Split (M := M) (p := q))
    (hd : ∀ i, p i → ¬ q i) [Finite (restr M p).Group] (χ : Bicolouring cs) (m : ℕ)
    (a : ({i // p i} →₀ ℝ) × ℕ) (ha : a.1 ∈ aPos (restr M p).toCoxeterSystem)
    (b : ({i // q i} →₀ ℝ) × ℕ) : CompatP χ m (padL(p) a) (padL(q) b) := by
  obtain ⟨n, i, ea⟩ := reaches_negative _ (chiR cs hp χ) m a ha
  refine ⟨n, i.1, ?_, ?_⟩
  · rw [iterate_pad cs hp, ea]
    exact Prod.ext (by change emb p (-simpleRoot i) = -simpleRoot i.1; rw [map_neg, simpleRoot_emb]) rfl
  · rw [iterate_pad cs hq]
    exact emb_apply_not _ (hd i.1 i.2)

omit [DecidableEq B] in
private theorem cluster_data [Finite W] (χ : Bicolouring cs) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) :
    f ∈ gammaP χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatP χ m a b := by
  classical
  simp only [gammaP, Finset.mem_filter, Finset.mem_powerset]

private theorem restrict_cluster [Finite W] [Finite (restr M p).Group] (χ : Bicolouring cs) {m : ℕ}
    {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) :
    ((labelsM (restr M p).toCoxeterSystem m).filter fun a => padL(p) a ∈ f) ∈
      gammaP (chiR cs hp χ) m := by
  refine (cluster_data _ _ _ _).2 ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hab
  apply (compat_pad cs hp χ m a b).1
  apply ((cluster_data cs χ m f).1 hf).2 _ (Finset.mem_filter.1 ha).2 _ (Finset.mem_filter.1 hb).2
  exact fun e => hab ((emb_injective.prodMap Function.injective_id) e)

theorem cluster_parts [Finite W] [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group]
    (χ : Bicolouring cs) {m : ℕ} {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) :
    ∃ l ∈ gammaP (chiR cs hp χ) m, ∃ r ∈ gammaP (chiR cs hp.neg χ) m,
      f = l.image (padL(p)) ∪ r.image (padL(fun b => ¬ p b)) := by
  refine ⟨_, restrict_cluster cs hp χ hf, _, restrict_cluster cs hp.neg χ hf, ?_⟩
  ext a
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · intro ha
    rcases label_cases cs hp (((cluster_data cs χ m f).1 hf).1 ha) with
      ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, ha⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hy, ha⟩, rfl⟩
  · rintro (⟨x, ⟨_, h⟩, rfl⟩ | ⟨y, ⟨_, h⟩, rfl⟩) <;> exact h

theorem cluster_union [Finite W] [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group]
    (χ : Bicolouring cs) {m : ℕ} {l r}
    (hl : l ∈ gammaP (chiR cs hp χ) m) (hr : r ∈ gammaP (chiR cs hp.neg χ) m) :
    l.image (padL(p)) ∪ r.image (padL(fun b => ¬ p b)) ∈ gammaP χ m := by
  obtain ⟨hL, cL⟩ := (cluster_data _ _ _ _).1 hl
  obtain ⟨hR, cR⟩ := (cluster_data _ _ _ _).1 hr
  refine (cluster_data cs χ m _).2 ⟨?_, ?_⟩
  · apply Finset.union_subset
    · apply Finset.image_subset_iff.2
      intro a ha
      exact (label_pad_iff cs hp m a (((label_data _ m a).1 (hL ha)).1.1)).2 (hL ha)
    · apply Finset.image_subset_iff.2
      intro a ha
      exact (label_pad_iff cs hp.neg m a (((label_data _ m a).1 (hR ha)).1.1)).2 (hR ha)
  · intro a ha b hb hab
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb <;>
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha <;> obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    · exact (compat_pad cs hp χ m x y).2 (cL x hx y hy fun e => hab (congrArg _ e))
    · exact compat_disjoint cs hp hp.neg (fun _ h hn => hn h) χ m x
        (((label_data _ m x).1 (hL hx)).1.1) y
    · exact compat_disjoint cs hp.neg hp (fun _ h => h) χ m x
        (((label_data _ m x).1 (hR hx)).1.1) y
    · exact (compat_pad cs hp.neg χ m x y).2 (cR x hx y hy fun e => hab (congrArg _ e))

/-- The signed weight map is the white class product applied to the BRG point. -/
theorem point_pad [Finite W] (χ : Bicolouring cs) (x : {b // p b} →₀ ℝ) :
    TWU.lamV χ (emb p x) = emb p (TWU.lamV (chiR cs hp χ) x) := by
  have := finite_restr cs hp
  rw [LD1Aux.lam_eq_cw_xv cs χ, LD1Aux.lam_eq_cw_xv _ (chiR cs hp χ), xv_emb cs hp, prod_emb cs hp]

theorem pf_pad [Finite W] (χ : Bicolouring cs) (z : W) (f : Finset (({b // p b} →₀ ℝ) × ℕ)) :
    pf χ (f.image (padL(p))) z = (pf (chiR cs hp χ) f (psi cs hp z)).image (FSPL.padV p) := by
  unfold pf
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro a _
  change (⟨emb p a.1, a.2, CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ (emb p a.1))⟩ :
    FussVtx B) = _
  rw [point_pad cs hp, grep_emb cs hp]
  rfl

omit [Fintype B] in
private theorem pf_union (χ : Bicolouring cs) (f g : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    pf χ (f ∪ g) z = pf χ f z ∪ pf χ g z := by
  unfold pf
  rw [Finset.image_union]

omit [DecidableEq B] in
private theorem face_data [Finite W] (χ : Bicolouring cs) (m : ℕ) (S : Finset (FussVtx B)) :
    S ∈ cpfL cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ z : W, S = pf χ f z := by
  classical
  simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, z, hf, rfl⟩
    exact ⟨f, hf, z, rfl⟩
  · rintro ⟨f, hf, z, rfl⟩
    exact ⟨f, z, hf, rfl⟩

omit [Fintype B] in
theorem pad_join_face (l : Finset (FussVtx {b // p b})) (r : Finset (FussVtx {b // ¬ p b})) :
    (F2.joinFace l r).image (FSPL.PhiF p) = l.image (FSPL.padV p) ∪ r.image (FSPL.padV (fun b => ¬ p b)) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, (HXREDJAux.mem_inl' l r x).1 hz, rfl⟩
    · exact Or.inr ⟨y, (HXREDJAux.mem_inr' l r y).1 hz, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨toLex (Sum.inl x), (HXREDJAux.mem_inl' l r x).2 hx, rfl⟩
    · exact ⟨toLex (Sum.inr y), (HXREDJAux.mem_inr' l r y).2 hy, rfl⟩

theorem split_complex [Finite W] [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group]
    (χ : Bicolouring cs) (m : ℕ) :
    cpfL cs χ m = (F2.join (cpfL _ (chiR cs hp χ) m) (cpfL _ (chiR cs hp.neg χ) m)).image
      (Finset.image (FSPL.PhiF p)) := by
  ext S
  constructor
  · intro hS
    obtain ⟨f, hf, z, rfl⟩ := (face_data cs χ m S).1 hS
    obtain ⟨l, hl, r, hr, e⟩ := cluster_parts cs hp χ hf
    refine Finset.mem_image.2 ⟨_, (HXREDJAux.mem_jn _ _ _).2
      ⟨_, (face_data _ _ m _).2 ⟨l, hl, psi cs hp z, rfl⟩,
       _, (face_data _ _ m _).2 ⟨r, hr, psi cs hp.neg z, rfl⟩, rfl⟩, ?_⟩
    rw [pad_join_face, ← pf_pad cs hp χ z, ← pf_pad cs hp.neg χ z, ← pf_union, ← e]
  · intro hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hT
    obtain ⟨l, hl, u, rfl⟩ := (face_data _ _ m _).1 hs
    obtain ⟨r, hr, v, rfl⟩ := (face_data _ _ m _).1 ht
    obtain ⟨z, hu, hv⟩ := psi_surj2 cs hp u v
    refine (face_data cs χ m _).2 ⟨_, cluster_union cs hp χ hl hr, z, ?_⟩
    rw [pad_join_face, pf_union, pf_pad cs hp, pf_pad cs hp.neg, hu, hv]

omit [Fintype B] in
theorem pad_vertex_injective : Function.Injective (FSPL.padV p) := by
  rintro ⟨x, k, y⟩ ⟨x', k', y'⟩ h
  simp only [FSPL.padV, FussVtx.mk.injEq] at h
  rw [emb_injective h.1, h.2.1, emb_injective h.2.2]

theorem phi_injective_on_nonzero : Set.InjOn (FSPL.PhiF p) {v | (FSPL.PhiF p v).root ≠ 0} := by
  intro a ha b hb e
  rcases HXREDJAux.lex_cases' a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases HXREDJAux.lex_cases' b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [pad_vertex_injective (show FSPL.padV p x = FSPL.padV p y from e)]
  · exact absurd (emb_eq_emb_neg (congrArg FussVtx.root
      (show FSPL.padV p x = FSPL.padV (fun b => ¬ p b) y from e))) ha
  · exact absurd (emb_eq_emb_neg (congrArg FussVtx.root
      (show FSPL.padV p y = FSPL.padV (fun b => ¬ p b) x from e.symm))) hb
  · rw [pad_vertex_injective (show FSPL.padV (fun b => ¬ p b) x = FSPL.padV (fun b => ¬ p b) y from e)]

omit [DecidableEq B] in
private theorem vertex_nonzero [Finite W] (χ : Bicolouring cs) {m : ℕ} {S : Finset (FussVtx B)}
    (hS : S ∈ cpfL cs χ m) {v : FussVtx B} (hv : v ∈ S) : v.root ≠ 0 := by
  obtain ⟨f, hf, z, rfl⟩ := (face_data cs χ m S).1 hS
  unfold pf at hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  exact aPos_ne_zero cs (((label_data cs m a).1 (((cluster_data cs χ m f).1 hf).1 ha)).1.1)

theorem join_vertex_nonzero [Finite W] [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group]
    (χ : Bicolouring cs) {m : ℕ} {S} (hS : S ∈ F2.join (cpfL _ (chiR cs hp χ) m)
      (cpfL _ (chiR cs hp.neg χ) m)) {v} (hv : v ∈ S) : (FSPL.PhiF p v).root ≠ 0 := by
  apply vertex_nonzero cs χ (S := S.image (FSPL.PhiF p)) (m := m) _ (Finset.mem_image_of_mem _ hv)
  rw [split_complex cs hp χ m]
  exact Finset.mem_image_of_mem _ hS

end HXFSPLAux

theorem FSPL.unitProof_FSPL : FSPL.UNIT_FSPL := by
  constructor
  · intro B W _ _ M _ _ cs p _ hp _ _ χ m _
    exact HXFSPLAux.split_complex cs hp χ m
  · intro B W _ _ M _ _ cs p _ hp _ _ χ m _ S hS T hT x hx y hy e
    exact HXFSPLAux.phi_injective_on_nonzero (HXFSPLAux.join_vertex_nonzero cs hp χ hS hx)
      (HXFSPLAux.join_vertex_nonzero cs hp χ hT hy) e
