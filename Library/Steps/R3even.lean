/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1m7
public import Library.Steps.P1l43s
public import Library.Base016.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R3EVEN

open F1 F16 FUSS P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The reflection `S` on the point vertices `(a, p)`. With `α_i^0 = -α_i` for `i ∈ K`: `α_i^k ↦ α_i^{m-k}` for `i ∈ K`, `0 ≤ k ≤ m`, the point kept for `0 < k < m` and
negated for `k = 0, m`; `-α_j` fixed with its point, `j ∈ J`; every other label `b^k ↦ (c_K b)^{m+1-k}` with the point negated. -/
noncomputable def fuS [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : FussVtx B :=
  if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then ⟨-v.root, m, -v.pt⟩
  else if ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j then v
  else if ∃ i, χ.colour i = false ∧ v.root = simpleRoot i then
    if v.colour < m then ⟨v.root, m - v.colour, v.pt⟩ else ⟨-v.root, 1, -v.pt⟩
  else ⟨CoxeterSystem.geometricRepresentation cs (χ.prod false) v.root, m + 1 - v.colour, -v.pt⟩

open Classical in
/-- The rotation `R` on the point vertices: the point is kept, except that it is negated in the two cases `α_j^m ↦ -α_j`, `j ∈ J`, and
`-α_i ↦ α_i^1`, `i ∈ K`, where the root is negated. -/
noncomputable def fuR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : FussVtx B :=
  if v.root ∈ positiveRoots cs ∧ v.colour < m then ⟨v.root, v.colour + 1, v.pt⟩
  else if (∃ j, χ.colour j = true ∧ v.root = simpleRoot j) ∨ (∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) then ⟨-v.root, 1, -v.pt⟩
  else ⟨CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) v.root, 1, v.pt⟩

/-- The reflection `T = S R`, `R` first. -/
noncomputable def fuT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : FussVtx B := fuS χ m (fuR χ m v)

/-- `w ∈ W` on the point vertices: `(a, p) ↦ (a, w p)`. -/
noncomputable def fuAct (cs : CoxeterSystem M W) (w : W) (v : FussVtx B) : FussVtx B := ⟨v.root, v.colour, CoxeterSystem.geometricRepresentation cs w v.pt⟩

/-- The flat of a set `A` of roots: the vectors orthogonal to all roots in `A`. -/
noncomputable def flat (M : CoxeterMatrix B) (A : Set (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) where
  carrier := {v | ∀ r ∈ A, F16.CoxeterMatrix.geometricForm M r v = 0}
  add_mem' := fun {a b} ha hb r hr => by rw [map_add, ha r hr, hb r hr, add_zero]
  zero_mem' := fun r _ => map_zero _
  smul_mem' := fun c v hv r hr => by rw [map_smul, hv r hr, smul_zero]

/-- The part `{y ∈ Y : s w y = y}` of the flat `Y`; `s = 1` for `S`, `s = -1` for `T`. -/
noncomputable def eigY (cs : CoxeterSystem M W) (A : Set (B →₀ ℝ)) (s : ℝ) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  flat M A ⊓ LinearMap.ker (s • CoxeterSystem.geometricRepresentation cs w - LinearMap.id)

open Classical in
/-- The faces of `CPF^(m)(W)` with all points in the flat of `A`. -/
noncomputable def cpfmY [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (A : Set (B →₀ ℝ)) : Finset (Finset (FussVtx B)) :=
  (cpfL cs χ m).filter fun t => ∀ v ∈ t, v.pt ∈ flat M A

/-- The orbit complex `K_G(Y, w)` of `v ↦ G (w v)` on the faces in the flat `Y` of `A`: vertices are the minimal stable faces (the orbits that are faces), faces the sets of them with union a face. -/
noncomputable def KG [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (G : FussVtx B → FussVtx B) (A : Set (B →₀ ℝ)) (w : W) :
    Finset (Finset (AtomOf (FussVtx B))) := orbitC (cpfmY cs χ m A) fun v => G (fuAct cs w v)

/-- `K` is a pure shellable complex whose facets have `p` vertices. -/
def PureShell {V : Type} [LinearOrder V] (K : Finset (Finset V)) (p : ℕ) : Prop :=
  IsComplex K ∧ SHL.Shellable K ∧ (p : ℤ) = dim K + 1 ∧ SHL.IvShell K p

/-- the orbit complex of `S w`
on the faces of `CPF^(m)(W)` in `Y` is pure and shellable, of dimension `dim {y ∈ Y : w y = y} - 1`. -/
def R3_S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m → ∀ A : Set (B →₀ ℝ), A ⊆ roots cs → ∀ w : W,
      (∀ v ∈ flat M A, CoxeterSystem.geometricRepresentation cs w v ∈ flat M A) →
        PureShell (KG cs χ m (fuS χ m) A w) (Module.finrank ℝ (eigY cs A 1 w))

def R3_T : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m → ∀ A : Set (B →₀ ℝ), A ⊆ roots cs → ∀ w : W,
      (∀ v ∈ flat M A, CoxeterSystem.geometricRepresentation cs w v ∈ flat M A) →
        PureShell (KG cs χ m (fuT χ m) A w) (Module.finrank ℝ (eigY cs A (-1) w))

def UNIT_R3EVEN : Prop := R3_S ∧ R3_T

end R3EVEN

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Near

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- `y` is in the link of the face `f`. -/
def Lk (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (y : (Q.B →₀ ℝ) × ℕ) : Prop := y ∉ f ∧ Face Q m d (insert y f)

theorem Lk.lab {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y : (Q.B →₀ ℝ) × ℕ} (h : Lk Q m d f y) : Lab Q m d y :=
  h.2.1 y (Finset.mem_insert_self _ _)

theorem Lk.face {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y : (Q.B →₀ ℝ) × ℕ} (h : Lk Q m d f y) : Face Q m d f :=
  face_sub Q m h.2 (Finset.subset_insert _ _)

theorem Lk.rel {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y a : (Q.B →₀ ℝ) × ℕ} (h : Lk Q m d f y) (ha : a ∈ f) : Rel Q d y a :=
  h.2.2 y (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha) fun he => h.1 (he ▸ ha)

theorem lk_mk {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y : (Q.B →₀ ℝ) × ℕ} (hf : Face Q m d f) (hy : Lab Q m d y) (hyf : y ∉ f)
    (h : ∀ a ∈ f, Rel Q d y a) : Lk Q m d f y := ⟨hyf, face_insert Q m hf hy fun a ha _ => h a ha⟩

theorem lk_sub {d : Bool} {f g : Finset ((Q.B →₀ ℝ) × ℕ)} {y : (Q.B →₀ ℝ) × ℕ} (hfg : f ⊆ g) (h : Lk Q m d g y) : Lk Q m d f y :=
  ⟨fun hy => h.1 (hfg hy), face_sub Q m h.2 (Finset.insert_subset_insert _ hfg)⟩

theorem lk_of_mem {d : Bool} {f g : Finset ((Q.B →₀ ℝ) × ℕ)} {y : (Q.B →₀ ℝ) × ℕ} (hg : Face Q m d g) (hfg : f ⊆ g) (hy : y ∈ g) (hyf : y ∉ f) :
    Lk Q m d f y := ⟨hyf, face_sub Q m hg (Finset.insert_subset hy hfg)⟩

theorem lk_insert {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m d f x) (hy : Lk Q m d f y) (hne : y ≠ x)
    (h : Rel Q d y x) : Lk Q m d (insert x f) y := by
  refine lk_mk Q m hx.2 hy.lab (fun hh => (Finset.mem_insert.1 hh).elim hne hy.1) fun a ha => ?_
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact h
  · exact hy.rel Q m ha

theorem lk_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y : (Q.B →₀ ℝ) × ℕ} (hf : ∀ x ∈ f, Lab Q m d x) (hy : Lab Q m d y) :
    Lk Q m d f y ↔ Lk Q m (!d) (f.image (H Q m d)) (H Q m d y) := by
  unfold Lk
  rw [mem_H Q m hf hy, ← Finset.image_insert, face_H Q m (d := d) (f := insert y f)]
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hy
  · exact hf x hx

/-- Every label of the next frame is a half-step. -/
theorem exists_H {d : Bool} {y : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m (!d) y) : ∃ x, Lab Q m d x ∧ H Q m d x = y :=
  ⟨_, Hi_spec Q m h⟩

theorem mem_pif {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {a : Q.B →₀ ℝ} : a ∈ Pif Q m d f ↔
    a ∈ {r | IsPosRoot Q r ∧ ∀ y ∈ f, bf Q r (vec Q m d y) = 0} ∧
    a ∉ Submodule.span NNReal ({r | IsPosRoot Q r ∧ ∀ y ∈ f, bf Q r (vec Q m d y) = 0} \ {a}) := by
  have e : PS Q 1 (RP Q (vec Q m d '' (↑f : Set _))) = {r | IsPosRoot Q r ∧ ∀ y ∈ f, bf Q r (vec Q m d y) = 0} := by
    ext r
    rw [mem_ps]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun y hy => h2 _ ⟨y, hy, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact h2 y hy
  unfold Pif Smp
  rw [e]
  rfl

/-- The map of a half-step, for all faces with the same labels in position `0`. -/
theorem turnP (d : Bool) (P : Finset Q.B) : ∃ w : Q.G, (∀ x, grp Q w (grp Q w x) = x) ∧
    (∀ r, IsPosRoot Q r → (∀ i, Q.chi.colour i = d → r = simpleRoot i → i ∈ P) → IsPosRoot Q (grp Q w r)) ∧
    (∀ C, Face Q m d C → (∀ i, Q.chi.colour i = d → ((simpleRoot i, 0) ∈ C ↔ i ∈ P)) → ∀ x ∈ C,
      vec Q m (!d) (H Q m d x) = grp Q w (vec Q m d x) ∨ vec Q m (!d) (H Q m d x) = -grp Q w (vec Q m d x)) ∧
    (∀ u v : Q.B →₀ ℝ, (∀ i ∈ P, Q.chi.colour i = d → u i = 0) → (∀ i ∈ P, Q.chi.colour i = d → v i = 0) →
      E Q (!d) (grp Q w u) (grp Q w v) = E Q d u v) := by
  let I := Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ i ∉ P
  have hI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = d := (Finset.mem_filter.1 hi).2.1
  have hIP (i : Q.B) (hi : i ∈ I) : i ∉ P := (Finset.mem_filter.1 hi).2.2
  have comm : (↑I : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi j hj _ => Q.chi.comm i j ((hI i hi).trans (hI j hj).symm)
  let w := I.noncommProd Q.cs.simple comm
  have act (x : Q.B →₀ ℝ) : grp Q w x = x - ∑ i ∈ I, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d I hI comm x
  have orth (i j : Q.B) (hi : Q.chi.colour i = d) (hj : Q.chi.colour j = d) (hij : i ≠ j) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
    geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij (hi.trans hj.symm)
  have pair (x : Q.B →₀ ℝ) (j : Q.B) (hj : Q.chi.colour j = d) :
      bf Q (grp Q w x) (simpleRoot j) = if j ∈ I then -bf Q x (simpleRoot j) else bf Q x (simpleRoot j) := by
    rw [act, sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm Q _ (∑ i ∈ I, _), bf_sum]
    split
    · rename_i hjI
      rw [Finset.sum_eq_single j]
      · rw [smul_bf, show bf Q (simpleRoot j) (simpleRoot j) = 1 from geometricForm_simpleRoot_self _]
        ring
      · intro i hi hij
        rw [smul_bf, orth i j (hI i hi) hj hij, mul_zero]
      · exact fun h => (h hjI).elim
    · rename_i hjI
      rw [Finset.sum_eq_zero, neg_zero, _root_.add_zero]
      intro i hi
      rw [smul_bf, orth i j (hI i hi) hj (fun h => hjI (h ▸ hi)), mul_zero]
  have invol (x : Q.B →₀ ℝ) : grp Q w (grp Q w x) = x := by
    rw [act (grp Q w x), Finset.sum_congr rfl (fun j hj => by rw [pair x j (hI j hj), ite_eq_left hj]), act x]
    simp
  have fixL (y : Q.B →₀ ℝ) (h : ∀ i ∈ I, y i = 0) : grp Q w (L Q d y) = L Q d y := by
    rw [act, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [bf_comm, L_pair, ite_eq_left (hI i hi), h i hi]
    simp
  have fixFst {j : Q.B} (hj : Q.chi.colour j ≠ d) : grp Q w (L Q d (simpleRoot j)) = L Q d (simpleRoot j) :=
    fixL _ fun i hi => simple_ne Q fun he => hj (he ▸ hI i hi)
  have colsum (x : Q.B →₀ ℝ) : col Q d x = x - ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
  have full (b : Q.B →₀ ℝ) (hb : ∀ i ∈ P, Q.chi.colour i = d → b i = 0) : col Q d (L Q d b) = grp Q w (L Q d b) := by
    rw [colsum, act]
    congr 1
    symm
    apply Finset.sum_subset
    · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI i hi⟩
    · intro i hi hiI
      have hid := (Finset.mem_filter.1 hi).2
      have hif : i ∈ P := by
        by_contra hn
        exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn⟩)
      rw [bf_comm, L_pair, ite_eq_left hid, hb i hif hid]
      simp
  refine ⟨w, invol, ?_, ?_, ?_⟩
  · intro r hr h
    refine ⟨root_grp Q w hr.1, ?_⟩
    by_contra hneg
    obtain ⟨i, hi, he⟩ := U09b2Aux.product_cross Q d I hI comm r hr hneg
    exact hIP i hi (h i (hI i hi) he)
  · intro C hC hP x hx
    have hz (b : Q.B →₀ ℝ) (c : ℕ) (hb : (b, c) ∈ C) (hc : 1 ≤ c) : ∀ i ∈ P, Q.chi.colour i = d → b i = 0 := by
      intro i hi hid
      have hne : (b, c) ≠ (simpleRoot i, 0) := fun he => by have := congrArg Prod.snd he; dsimp only at this; omega
      exact (rel_zero Q m hid (hC.1 _ hb) hne).1 (hC.2 _ ((hP i hid).2 hi) _ hb hne.symm)
    rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · rw [H_zero]
      have hfix : grp Q w (L Q d (simpleRoot i)) = L Q d (simpleRoot i) :=
        fixL _ fun l hl => simple_ne Q fun he => hIP l hl ((hP l (hI l hl)).1 (he ▸ hx))
      right
      unfold vec
      rw [ite_eq_right (by simp), ite_eq_right (by simp), map_neg, hfix, L_not]
    · rw [H_fst Q m hj h1]
      unfold vec
      rw [L_not]
      split <;> split <;> simp [map_neg, fixFst hj]
    · left
      rw [H_ord Q m hf h1]
      unfold vec
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩, L_col, full b (hz b c hx h1)]
  · intro u v hu hv
    have e1 : E Q (!d) (grp Q w u) (grp Q w v) = bf Q (col Q d (grp Q w v)) (L Q d (grp Q w u)) := by
      have h := L_col Q (!d) (grp Q w v)
      rw [Bool.not_not] at h
      unfold E
      rw [← h, L_symm]
    have hcol : col Q d (grp Q w v) = v - ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d ∧ i ∈ P), (2 * bf Q v (simpleRoot i)) • simpleRoot i := by
      rw [colsum, act v]
      have hs : (Finset.univ.filter fun i : Q.B => Q.chi.colour i = d) = I ∪ Finset.univ.filter (fun i => Q.chi.colour i = d ∧ i ∈ P) := by
        ext i
        simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdis : Disjoint I (Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ i ∈ P) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        exact hIP i hi (Finset.mem_filter.1 hi').2.2
      rw [hs, Finset.sum_union hdis, ← act v]
      have a1 : ∑ i ∈ I, (2 * bf Q (grp Q w v) (simpleRoot i)) • (simpleRoot i : Q.B →₀ ℝ) = -∑ i ∈ I, (2 * bf Q v (simpleRoot i)) • (simpleRoot i : Q.B →₀ ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [pair v i (hI i hi), ite_eq_left hi, mul_neg, neg_smul]
      have a2 : ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d ∧ i ∈ P), (2 * bf Q (grp Q w v) (simpleRoot i)) • (simpleRoot i : Q.B →₀ ℝ) =
          ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d ∧ i ∈ P), (2 * bf Q v (simpleRoot i)) • (simpleRoot i : Q.B →₀ ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        rw [pair v i hi'.1, ite_eq_right fun h => hIP i h hi'.2]
      rw [a1, a2, act v]
      abel
    have hcoef (i : Q.B) (hid : Q.chi.colour i = d) (hiP : i ∈ P) : (grp Q w u) i = 0 := by
      rw [act, Finsupp.sub_apply, Finsupp.finsetSum_apply, hu i hiP hid, Finset.sum_eq_zero, sub_zero]
      intro l hl
      rw [Finsupp.smul_apply, simple_ne Q (fun h => hIP l hl (by rw [h]; exact hiP)), smul_zero]
    rw [e1, hcol, sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm Q _ (∑ i ∈ _, _), bf_sum, Finset.sum_eq_zero, neg_zero, _root_.add_zero, bf_comm, L_symm]
    · unfold E
      rw [full v hv, ← bf_grp Q w u, invol]
    · intro i hi
      have hi' := (Finset.mem_filter.1 hi).2
      rw [smul_bf, L_pair, ite_eq_left hi'.1, hcoef i hi'.1 hi'.2]
      simp

/-- The simple system goes over along an involution that exchanges the two positive systems. -/
theorem smp_map {A B : Set (Q.B →₀ ℝ)} (w : Q.G) (invol : ∀ x, grp Q w (grp Q w x) = x) (h : ∀ r, r ∈ A ↔ grp Q w r ∈ B) {a : Q.B →₀ ℝ}
    (ha : a ∈ Submodule.span NNReal (A \ {a})) : grp Q w a ∈ Submodule.span NNReal (B \ {grp Q w a}) := by
  have h1 := Submodule.mem_map_of_mem (f := (grp Q w).restrictScalars NNReal) ha
  rw [← Submodule.span_image] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨r, ⟨hr, hra⟩, rfl⟩
  refine ⟨(h r).1 hr, fun he => hra ?_⟩
  have := congrArg (grp Q w) (Set.mem_singleton_iff.1 he)
  simpa [invol] using this

/-- **Transport over one half-step** when no label of the link is in position `0`. -/
theorem trans {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m d f) (hno : ∀ y, Lk Q m d f y → y.2 ≠ 0) :
    ∃ w : Q.G, (∀ x, grp Q w (grp Q w x) = x) ∧
      (∀ y, y ∈ f ∨ Lk Q m d f y → ∀ r, bf Q (grp Q w r) (vec Q m (!d) (H Q m d y)) = 0 ↔ bf Q r (vec Q m d y) = 0) ∧
      (∀ g, f ⊆ g → Face Q m d g → ∀ a, a ∈ Pif Q m d g ↔ grp Q w a ∈ Pif Q m (!d) (g.image (H Q m d))) ∧
      (∀ u v : Q.B →₀ ℝ, (∀ i, Q.chi.colour i = d → (simpleRoot i, 0) ∈ f → u i = 0 ∧ v i = 0) →
        E Q (!d) (grp Q w u) (grp Q w v) = E Q d u v) := by
  obtain ⟨w, invol, wpos, wvec, wE⟩ := turnP Q m d (Finset.univ.filter fun i : Q.B => (simpleRoot i, 0) ∈ f)
  have zero {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hfg : f ⊆ g) (hg : Face Q m d g) (i : Q.B) (_ : Q.chi.colour i = d) :
      (simpleRoot i, 0) ∈ g ↔ i ∈ Finset.univ.filter fun i : Q.B => (simpleRoot i, 0) ∈ f := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => hfg h⟩
    by_contra hn
    exact hno _ (lk_of_mem Q m hg hfg h hn) rfl
  have key {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hfg : f ⊆ g) (hg : Face Q m d g) {y : (Q.B →₀ ℝ) × ℕ} (hy : y ∈ g) (r : Q.B →₀ ℝ) :
      bf Q (grp Q w r) (vec Q m (!d) (H Q m d y)) = 0 ↔ bf Q r (vec Q m d y) = 0 := by
    rcases wvec g hg (zero hfg hg) y hy with h | h
    · rw [h, bf_grp]
    · rw [h, bf_neg, bf_grp, neg_eq_zero]
  have pos {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hfg : f ⊆ g) (hg : Face Q m d g) (r : Q.B →₀ ℝ) :
      r ∈ {r | IsPosRoot Q r ∧ ∀ y ∈ g, bf Q r (vec Q m d y) = 0} ↔
      grp Q w r ∈ {r | IsPosRoot Q r ∧ ∀ y ∈ g.image (H Q m d), bf Q r (vec Q m (!d) y) = 0} := by
    have fwd {r : Q.B →₀ ℝ} (h1 : IsPosRoot Q r) (h2 : ∀ y ∈ g, bf Q r (vec Q m d y) = 0) : IsPosRoot Q (grp Q w r) := by
      refine wpos r h1 fun i hi he => (zero hfg hg i hi).1 ?_
      by_contra hn
      refine hno (simpleRoot i, 0) (lk_sub Q m hfg ⟨hn, add_zero Q m hi hg fun y hy => ?_⟩) rfl
      rw [← he]
      exact h2 y hy
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fwd h1 h2, fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      exact (key hfg hg hy r).2 (h2 y hy)
    · rintro ⟨h1, h2⟩
      have h3 : ∀ y ∈ g, bf Q r (vec Q m d y) = 0 := fun y hy => (key hfg hg hy r).1 (h2 _ (Finset.mem_image_of_mem _ hy))
      have hr : r ∈ roots Q.cs := by
        have := root_grp Q w h1.1
        rwa [invol] at this
      refine ⟨(sign_root Q hr).resolve_right fun hn => ?_, h3⟩
      have := fwd hn fun y hy => by rw [neg_bf, h3 y hy, neg_zero]
      rw [map_neg] at this
      exact not_both Q h1 this
  refine ⟨w, invol, ?_, ?_, ?_⟩
  · rintro y (hy | hy) r
    · exact key subset_rfl hf hy r
    · exact key (Finset.subset_insert _ _) hy.2 (Finset.mem_insert_self _ _) r
  · intro g hfg hg a
    rw [mem_pif, mem_pif, ← pos hfg hg a]
    refine and_congr_right fun _ => not_congr ⟨smp_map Q w invol (pos hfg hg), fun h => ?_⟩
    have := smp_map Q w invol (fun r => by rw [pos hfg hg (grp Q w r), invol]) h
    rwa [invol] at this
  · intro u v h
    exact wE u v (fun i hi hid => (h i hid (Finset.mem_filter.1 hi).2).1) (fun i hi hid => (h i hid (Finset.mem_filter.1 hi).2).2)

/-! ## The wall of the nearest label -/

/-- A cluster: a face with `n` labels. -/
def Cl (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop := Face Q m d C ∧ C.card = Fintype.card Q.B

structure Wal (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ) (β : Q.B →₀ ℝ) : Prop where
  mem : β ∈ Pif Q m d f
  ne : bf Q β (vec Q m d x) ≠ 0
  rel : ∀ y, Lk Q m d f y → y ≠ x → (Rel Q d x y ↔ bf Q β (vec Q m d y) = 0)
  pif : ∀ a, a ∈ Pif Q m d (insert x f) ↔ a ∈ Pif Q m d f ∧ a ≠ β

/-- At most one simple root of `f` is not orthogonal to a label `x` of the link, when all of them have one sign on `x`. -/
theorem single (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} (hL : Lk Q m d f x) (s : ℝ) (hs : s ≠ 0)
    (sgn : ∀ a ∈ Pif Q m d f, 0 ≤ bf Q a (s • vec Q m d x)) {a b : Q.B →₀ ℝ} (ha : a ∈ Pif Q m d f) (hb : b ∈ Pif Q m d f)
    (hax : bf Q a (vec Q m d x) ≠ 0) (hbx : bf Q b (vec Q m d x) ≠ 0) : a = b := by
  by_contra hab
  obtain ⟨C, hC, hc, hfC⟩ := P1MK.pure Q m hm _ d _ hL.2 rfl
  set X := vec Q m d '' (↑f : Set ((Q.B →₀ ℝ) × ℕ)) with hX
  have hcut := DSYS.unitProof_DSYS.2.1 Q X 1 (s • vec Q m d x) sgn
  obtain ⟨u, _, hu⟩ := (DSYS.unitProof_DSYS.2.2.2.1 Q X 1).1 (fun z => if z = a then (1 : ℝ) else 0)
  have hu0 (c) (hc : c ∈ Pif Q m d f) (hca : c ≠ a) : bf Q c u = 0 := by rw [hu c hc, ite_eq_right hca]
  have hua : bf Q a u = 1 := by rw [hu a ha, ite_eq_left rfl]
  choose! g h0 h1 h2 using fun z (hz : z ∈ C) => wall Q m hC hz
  let t := bf Q b (vec Q m d x) • a + (-bf Q a (vec Q m d x)) • b
  have ht (z) (hz : z ∈ insert x f) : bf Q t (vec Q m d z) = 0 := by
    have e : bf Q t (vec Q m d z) = bf Q b (vec Q m d x) * bf Q a (vec Q m d z) + -bf Q a (vec Q m d x) * bf Q b (vec Q m d z) := by
      rw [bf_comm, bf_add, bf_smul, bf_smul, bf_comm Q _ a, bf_comm Q _ b]
    rw [e]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · ring
    · rw [(pif_pos Q m ha).2 z hz, (pif_pos Q m hb).2 z hz]
      ring
  have h3 : bf Q t u = 0 := by
    rw [expand Q m hC hc g (fun z hz => ⟨h1 z hz, h2 z hz⟩) t, bf_sum]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [smul_bf]
    by_cases hzf : z ∈ insert x f
    · rw [ht z hzf, zero_div, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    obtain ⟨t', I0, hI, hexp⟩ := DSYS.unitProof_DSYS.1 Q (insert (s • vec Q m d x) X) 1
    obtain ⟨c, _, he⟩ := hexp (g z) ((mem_ps Q).2 ⟨h0 z hz, by
      rintro _ (rfl | ⟨y, hy, rfl⟩)
      · rw [bf_smul, h1 z hz x (hfC (Finset.mem_insert_self _ _)) (fun h => hzf (h ▸ Finset.mem_insert_self _ _)), mul_zero]
      · exact h1 z hz y (hfC (Finset.mem_insert_of_mem hy)) (fun h => hzf (h ▸ Finset.mem_insert_of_mem hy))⟩)
    rw [he, bf_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [smul_bf]
    refine mul_eq_zero_of_right _ ?_
    have hk' : grp Q t' (simpleRoot k) ∈ Smp Q (PS Q 1 (RP Q (insert (s • vec Q m d x) X))) := by
      rw [hI]
      exact ⟨k, hk, rfl⟩
    rw [hcut] at hk'
    refine hu0 _ hk'.1 fun hka => hax ?_
    have := hk'.2
    rw [hka, bf_smul] at this
    exact (mul_eq_zero.1 this).resolve_left hs
  have h4 : bf Q t u = bf Q b (vec Q m d x) := by
    have e : bf Q t u = bf Q b (vec Q m d x) * bf Q a u + -bf Q a (vec Q m d x) * bf Q b u := by
      rw [bf_comm, bf_add, bf_smul, bf_smul, bf_comm Q _ a, bf_comm Q _ b]
    rw [e, hua, hu0 b hb (Ne.symm hab)]
    ring
  exact hbx (h4 ▸ h3)

/-- The simple system over `f + x` when the simple roots of `f` have one sign on `x`. -/
theorem pif_insert (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} (hL : Lk Q m d f x) (s : ℝ) (hs : s ≠ 0)
    (sgn : ∀ a ∈ Pif Q m d f, 0 ≤ bf Q a (s • vec Q m d x)) {β : Q.B →₀ ℝ} (hβ : β ∈ Pif Q m d f) (hβx : bf Q β (vec Q m d x) ≠ 0) (a : Q.B →₀ ℝ) :
    a ∈ Pif Q m d (insert x f) ↔ a ∈ Pif Q m d f ∧ a ≠ β := by
  have hcut := DSYS.unitProof_DSYS.2.1 Q (vec Q m d '' (↑f : Set ((Q.B →₀ ℝ) × ℕ))) 1 (s • vec Q m d x) sgn
  have e : Pif Q m d (insert x f) = Smp Q (PS Q 1 (RP Q (insert (s • vec Q m d x) (vec Q m d '' (↑f : Set ((Q.B →₀ ℝ) × ℕ)))))) := by
    unfold Pif
    congr 2
    ext r
    simp only [DIMC.RP, Set.mem_ofPred_eq, Finset.coe_insert, Set.image_insert_eq, Set.forall_mem_insert, bf_smul, mul_eq_zero, hs, false_or]
  rw [e, hcut]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => hβx ?_⟩
    subst h
    rw [bf_smul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hs
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    exact h2 (single Q m hm hL s hs sgn h1 hβ (fun h' => h (by rw [bf_smul, h', mul_zero])) hβx)

theorem simple_pif {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {i : Q.B} (h : ∀ y ∈ f, bf Q (simpleRoot i) (vec Q m d y) = 0) :
    simpleRoot i ∈ Pif Q m d f := by
  refine HXDZERAux.simple_mem DSYS.unitProof_DSYS.2.2.1 Q _ i ⟨simpleRoot_mem_roots Q.cs i, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

/-- The label `-α_i` in position `0`. -/
theorem wal_zero (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {i : Q.B} (hi : Q.chi.colour i = d) (hL : Lk Q m d f (simpleRoot i, 0)) :
    Wal Q m d f (simpleRoot i, 0) (simpleRoot i) := by
  have h1 : simpleRoot i ∈ Pif Q m d f := simple_pif Q m fun y hy =>
    (simple_vec Q m hi y).2 ((rel_zero Q m hi (hL.face.1 y hy) (fun h => hL.1 (h ▸ hy))).1 (hL.rel Q m hy))
  have h2 : bf Q (simpleRoot i) (vec Q m d (simpleRoot i, 0)) ≠ 0 := by
    rw [vec_zero Q m hi, simple_self]
    norm_num
  refine ⟨h1, h2, fun y hy hne => ?_, pif_insert Q m hm hL 1 one_ne_zero (fun a ha => ?_) h1 h2⟩
  · rw [rel_zero Q m hi hy.lab hne, simple_vec Q m hi]
  · rw [one_smul, vec_zero Q m hi]
    have := (pif_pos Q m ha).1.2 i
    linarith

theorem fst_vec {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) (x : (Q.B →₀ ℝ) × ℕ) : bf Q (simpleRoot j) (vec Q m d x) = 0 ↔ x.1 j = 0 := by
  rw [vec_perp, L_pair, ite_eq_right hj]
  constructor <;> intro h <;> linarith

/-- The label `-α_j` in the last position. -/
theorem wal_last (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {j : Q.B} (hj : Q.chi.colour j ≠ d) (hL : Lk Q m d f (simpleRoot j, m + 1)) :
    Wal Q m d f (simpleRoot j, m + 1) (simpleRoot j) := by
  have h1 : simpleRoot j ∈ Pif Q m d f := simple_pif Q m fun y hy =>
    (fst_vec Q m hj y).2 ((rel_last Q m hj (hL.face.1 y hy) (fun h => hL.1 (h ▸ hy))).1 (hL.rel Q m hy))
  have h2 : bf Q (simpleRoot j) (vec Q m d (simpleRoot j, m + 1)) ≠ 0 := by
    rw [vec_last Q m hj, simple_self]
    norm_num
  refine ⟨h1, h2, fun y hy hne => ?_, pif_insert Q m hm hL (-1) (by norm_num) (fun a ha => ?_) h1 h2⟩
  · rw [rel_last Q m hj hy.lab hne, fst_vec Q m hj]
  · rw [bf_smul, vec_last Q m hj]
    have := (pif_pos Q m ha).1.2 j
    linarith

/-- A wall goes over along a half-step. -/
theorem wal_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m d f) {w : Q.G} (invol : ∀ x, grp Q w (grp Q w x) = x)
    (hv : ∀ y, y ∈ f ∨ Lk Q m d f y → ∀ r, bf Q (grp Q w r) (vec Q m (!d) (H Q m d y)) = 0 ↔ bf Q r (vec Q m d y) = 0)
    (hp : ∀ g, f ⊆ g → Face Q m d g → ∀ a, a ∈ Pif Q m d g ↔ grp Q w a ∈ Pif Q m (!d) (g.image (H Q m d)))
    {x : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m d f x) (β : Q.B →₀ ℝ) :
    Wal Q m d f x β ↔ Wal Q m (!d) (f.image (H Q m d)) (H Q m d x) (grp Q w β) := by
  have inj {a b : Q.B →₀ ℝ} : grp Q w a = grp Q w b ↔ a = b := ⟨fun h => by rw [← invol a, h, invol], fun h => h ▸ rfl⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(hp f subset_rfl hf β).1 h1, fun h => h2 ((hv x (Or.inr hx) β).1 h), fun y' hy' hne => ?_, fun a => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := exists_H Q m hy'.lab
      have hy2 := (lk_H Q m hf.1 hy).2 hy'
      have hne2 : y ≠ x := fun h => hne (h ▸ rfl)
      rw [← H_rel Q m hx.lab hy hne2.symm, h3 y hy2 hne2, hv y (Or.inr hy2)]
    · obtain ⟨b, rfl⟩ : ∃ b, a = grp Q w b := ⟨grp Q w a, (invol a).symm⟩
      rw [← Finset.image_insert, ← hp _ (Finset.subset_insert _ _) hx.2, h4, hp f subset_rfl hf, Ne, Ne, inj]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(hp f subset_rfl hf β).2 h1, fun h => h2 ((hv x (Or.inr hx) β).2 h), fun y hy hne => ?_, fun a => ?_⟩
    · rw [H_rel Q m hx.lab hy.lab hne.symm, h3 _ ((lk_H Q m hf.1 hy.lab).1 hy) (H_ne Q m hy.lab hx.lab hne), hv y (Or.inr hy)]
    · have := h4 (grp Q w a)
      rwa [← Finset.image_insert, ← hp _ (Finset.subset_insert _ _) hx.2, ← hp f subset_rfl hf, Ne, inj] at this

/-- **Lemma 1, least position.** -/
theorem near_min (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ), Lk Q m d f x → pos Q d x = N →
    (∀ y, Lk Q m d f y → pos Q d x ≤ pos Q d y) → ∃ β, Wal Q m d f x β := by
  induction N with
  | zero =>
    intro d f x hx h0 _
    have h2 := (pos_zero Q m hx.lab).1 h0
    rcases lab_cases Q m hx.lab with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩ <;> dsimp only at h2
    · exact ⟨_, wal_zero Q m hm hi hx⟩
    · omega
    · omega
  | succ N ih =>
    intro d f x hx hN hmin
    have h0 {y} (hy : Lk Q m d f y) : y.2 ≠ 0 := fun h => by
      have := (pos_zero Q m hy.lab).2 h
      have := hmin y hy
      omega
    have hf := hx.face
    obtain ⟨w, invol, hv, hp, _⟩ := trans Q m hf (fun y => h0)
    have hpx := pos_H Q m hx.lab (h0 hx)
    obtain ⟨β, hβ⟩ := ih (!d) _ (H Q m d x) ((lk_H Q m hf.1 hx.lab).1 hx) (by omega) (fun y' hy' => by
      obtain ⟨y, hy, rfl⟩ := exists_H Q m hy'.lab
      have hy2 := (lk_H Q m hf.1 hy).2 hy'
      have := pos_H Q m hy (h0 hy2)
      have := hmin y hy2
      omega)
    refine ⟨grp Q w β, (wal_H Q m hf invol hv hp hx _).2 ?_⟩
    rwa [invol]

/-- **Lemma 1, greatest position.** -/
theorem near_max (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ), Lk Q m d f x → pos Q d x + N = m * hh Q + 1 →
    (∀ y, Lk Q m d f y → pos Q d y ≤ pos Q d x) → ∃ β, Wal Q m d f x β := by
  induction N with
  | zero =>
    intro d f x hx h0 _
    have h2 : x.2 = m + 1 := by
      by_contra h
      have := pos_mid Q m hx.lab (by have := lab_le Q m hx.lab; omega)
      omega
    rcases lab_cases Q m hx.lab with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩ <;> dsimp only at h2
    · omega
    · subst h2
      exact ⟨_, wal_last Q m hm hj hx⟩
    · omega
  | succ N ih =>
    intro d f x hx hN hmax
    obtain ⟨e, rfl⟩ : ∃ e, d = !e := ⟨!d, by simp⟩
    have hf := hx.face
    obtain ⟨x, hxl, rfl⟩ := exists_H Q m hx.lab
    obtain ⟨g, hg, rfl⟩ : ∃ g : Finset ((Q.B →₀ ℝ) × ℕ), (∀ y ∈ g, Lab Q m e y) ∧ g.image (H Q m e) = f := by
      refine ⟨f.image (Hi Q m e), fun y hy => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact (Hi_spec Q m (hf.1 z hz)).1
      · rw [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := f)]
        exact Finset.image_congr fun z hz => (Hi_spec Q m (hf.1 z hz)).2
    have hgF := (face_H Q m hg).2 hf
    have hx' := (lk_H Q m hg hxl).2 hx
    have h0 {y} (hy : Lk Q m e g y) : y.2 ≠ 0 := fun h => by
      have h1 := hmax _ ((lk_H Q m hg hy.lab).1 hy)
      have h2 : (H Q m e y).2 = m + 1 := by unfold H; rw [ite_eq_left h]
      have := pos_last Q m (H_mem Q m hy.lab) h2
      omega
    obtain ⟨w, invol, hv, hp, _⟩ := trans Q m hgF (fun y => h0)
    have hpx := pos_H Q m hxl (h0 hx')
    obtain ⟨β, hβ⟩ := ih e g x hx' (by omega) (fun y hy => by
      have h1 := hmax _ ((lk_H Q m hg hy.lab).1 hy)
      have := pos_H Q m hy.lab (h0 hy)
      omega)
    exact ⟨grp Q w β, (wal_H Q m hgF invol hv hp hx' _).1 hβ⟩

/-! ## Neighbours -/

/-- The conclusion of Lemma 2. -/
def Nbr (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (y r : (Q.B →₀ ℝ) × ℕ) : Prop :=
  Rel Q d y r ∨ ∀ z, Lk Q m d f z → z ≠ y → z ≠ r → (Rel Q d y z ↔ Rel Q d r z)

theorem Nbr.symm {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y r : (Q.B →₀ ℝ) × ℕ} (h : Nbr Q m d f y r) : Nbr Q m d f r y := by
  rcases h with h | h
  · exact Or.inl (rel_symm Q h)
  · exact Or.inr fun z hz h1 h2 => (h z hz h2 h1).symm

/-- Lemma 2 over the cut. -/
theorem nbr_ends (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m d f x) (hy : Lk Q m d f y) (hne : x ≠ y)
    (hmin : ∀ z, Lk Q m d f z → pos Q d x ≤ pos Q d z) (hmax : ∀ z, Lk Q m d f z → pos Q d z ≤ pos Q d y) : Nbr Q m d f x y := by
  obtain ⟨β, hβ⟩ := near_min Q m hm _ d f x hx rfl hmin
  obtain ⟨γ, hγ⟩ := near_max Q m hm (m * hh Q + 1 - pos Q d y) d f y hy (by have := pos_le Q m hy.lab; omega) hmax
  by_cases h : β = γ
  · subst h
    exact Or.inr fun z hz h1 h2 => (hβ.rel z hz h1).trans (hγ.rel z hz h2).symm
  · refine Or.inl ((hβ.rel y hy hne.symm).2 ?_)
    exact (pif_pos Q m ((hγ.pif β).2 ⟨hβ.mem, h⟩)).2 y (Finset.mem_insert_self _ _)

/-- **Lemma 2**: no label of the link between `y` and `r`. -/
theorem nbr_next (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (y r : (Q.B →₀ ℝ) × ℕ), Lk Q m d f y → Lk Q m d f r → y ≠ r →
    pos Q d y = N → pos Q d y ≤ pos Q d r → (∀ z, Lk Q m d f z → ¬ (pos Q d y < pos Q d z ∧ pos Q d z < pos Q d r)) → Nbr Q m d f y r := by
  have back {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y r : (Q.B →₀ ℝ) × ℕ} (hf : Face Q m d f) (hy : Lk Q m d f y) (hr : Lk Q m d f r) (hne : y ≠ r)
      (h : Nbr Q m (!d) (f.image (H Q m d)) (H Q m d y) (H Q m d r)) : Nbr Q m d f y r := by
    rcases h with h | h
    · exact Or.inl ((H_rel Q m hy.lab hr.lab hne).2 h)
    · refine Or.inr fun z hz h1 h2 => ?_
      have := h _ ((lk_H Q m hf.1 hz.lab).1 hz) (H_ne Q m hz.lab hy.lab h1) (H_ne Q m hz.lab hr.lab h2)
      rwa [← H_rel Q m hy.lab hz.lab h1.symm, ← H_rel Q m hr.lab hz.lab h2.symm] at this
  have last {d : Bool} {z : (Q.B →₀ ℝ) × ℕ} (hz : Lab Q m d z) (h : z.2 = 0) : pos Q (!d) (H Q m d z) = m * hh Q + 1 :=
    pos_last Q m (H_mem Q m hz) (by unfold H; rw [ite_eq_left h])
  induction N with
  | zero =>
    intro d f y r hy hr hne h0 _ hbet
    have hf := hy.face
    have hy2 := (pos_zero Q m hy.lab).1 h0
    obtain ⟨i, hi, rfl⟩ : ∃ i, Q.chi.colour i = d ∧ y = (simpleRoot i, 0) := by
      rcases lab_cases Q m hy.lab with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩ <;> dsimp only at hy2
      · exact ⟨i, hi, rfl⟩
      · omega
      · omega
    by_cases hr0 : r.2 = 0
    · left
      rcases lab_cases Q m hr.lab with ⟨k, hk, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩ <;> dsimp only at hr0
      · exact (rel_zero Q m hi hr.lab hne.symm).2 (simple_ne Q fun h => hne (by rw [h]))
      · omega
      · omega
    refine back hf hy hr hne (Nbr.symm Q m (nbr_ends Q m hm ((lk_H Q m hf.1 hr.lab).1 hr) ((lk_H Q m hf.1 hy.lab).1 hy)
      (H_ne Q m hr.lab hy.lab hne.symm) (fun z' hz' => ?_) (fun z' hz' => ?_)))
    · obtain ⟨z, hz, rfl⟩ := exists_H Q m hz'.lab
      have hz2 := (lk_H Q m hf.1 hz).2 hz'
      by_cases hz0 : z.2 = 0
      · rw [last hz hz0]
        exact pos_le Q m (H_mem Q m hr.lab)
      · have h1 := pos_H Q m hz hz0
        have h2 := pos_H Q m hr.lab hr0
        have h3 := hbet z hz2
        have h4 := mt (pos_zero Q m hz).1 hz0
        omega
    · rw [last hy.lab hy2]
      exact pos_le Q m hz'.lab
  | succ N ih =>
    intro d f y r hy hr hne hN hle hbet
    have hf := hy.face
    have hy0 : y.2 ≠ 0 := fun h => by have := (pos_zero Q m hy.lab).2 h; omega
    have hr0 : r.2 ≠ 0 := fun h => by have := (pos_zero Q m hr.lab).2 h; omega
    have h1 := pos_H Q m hy.lab hy0
    have h2 := pos_H Q m hr.lab hr0
    refine back hf hy hr hne (ih (!d) _ _ _ ((lk_H Q m hf.1 hy.lab).1 hy) ((lk_H Q m hf.1 hr.lab).1 hr) (H_ne Q m hy.lab hr.lab hne) (by omega) (by omega) ?_)
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := exists_H Q m hz'.lab
    have hz2 := (lk_H Q m hf.1 hz).2 hz'
    by_cases hz0 : z.2 = 0
    · rw [last hz hz0]
      have := pos_le Q m hr.lab
      omega
    · have h3 := pos_H Q m hz hz0
      have h4 := hbet z hz2
      omega

/-! ## Two-sided orders -/

/-- A two-sided order of the labels: right labels by increasing position, left labels by decreasing position, shuffled in any way. -/
structure Two (d : Bool) (ord : (Q.B →₀ ℝ) × ℕ → ℕ) (R : (Q.B →₀ ℝ) × ℕ → Prop) : Prop where
  inj : ∀ x y, Lab Q m d x → Lab Q m d y → ord x = ord y → x = y
  rr : ∀ x y, Lab Q m d x → Lab Q m d y → R x → R y → pos Q d x < pos Q d y → ord x < ord y
  ll : ∀ x y, Lab Q m d x → Lab Q m d y → ¬ R x → ¬ R y → pos Q d x < pos Q d y → ord y < ord x
  rl : ∀ x y, Lab Q m d x → Lab Q m d y → R x → ¬ R y → pos Q d x < pos Q d y

/-- `C` comes before `D` in LEX: the first label in which they differ is in `C`. -/
def CLt (ord : (Q.B →₀ ℝ) × ℕ → ℕ) (C D : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop := ∃ a ∈ C, a ∉ D ∧ ∀ b ∈ D, b ∉ C → ord a < ord b

/-- The first label of a link. -/
theorem exists_first {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (ord : (Q.B →₀ ℝ) × ℕ → ℕ) (h : ∃ y, Lk Q m d f y) :
    ∃ x, Lk Q m d f x ∧ ∀ y, Lk Q m d f y → ord x ≤ ord y := by
  obtain ⟨x, hx, hmin⟩ := WellFounded.has_min (measure ord).wf {y | Lk Q m d f y} h
  exact ⟨x, hx, fun y hy => not_lt.1 (hmin y hy)⟩

variable {Q m}

theorem Two.side {d : Bool} {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {R : (Q.B →₀ ℝ) × ℕ → Prop} (hT : Two Q m d ord R) {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ}
    (hx : Lk Q m d f x) (hmin : ∀ y, Lk Q m d f y → ord x ≤ ord y) :
    (R x ∧ ∀ y, Lk Q m d f y → pos Q d x ≤ pos Q d y) ∨ (¬ R x ∧ ∀ y, Lk Q m d f y → pos Q d y ≤ pos Q d x) := by
  by_cases hR : R x
  · refine Or.inl ⟨hR, fun y hy => ?_⟩
    by_cases hy' : R y
    · by_contra! h
      exact absurd (hT.rr y x hy.lab hx.lab hy' hR h) (not_lt.2 (hmin y hy))
    · exact (hT.rl x y hx.lab hy.lab hR hy').le
  · refine Or.inr ⟨hR, fun y hy => ?_⟩
    by_cases hy' : R y
    · exact (hT.rl y x hy.lab hx.lab hy' hR).le
    · by_contra! h
      exact absurd (hT.ll x y hx.lab hy.lab hR hy' h) (not_lt.2 (hmin y hy))

/-- **Lemma 1 for the first label of a two-sided order.** -/
theorem Two.near (hm : 1 ≤ m) {d : Bool} {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {R : (Q.B →₀ ℝ) × ℕ → Prop} (hT : Two Q m d ord R) {f : Finset ((Q.B →₀ ℝ) × ℕ)}
    {x : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m d f x) (hmin : ∀ y, Lk Q m d f y → ord x ≤ ord y) : ∃ β, Wal Q m d f x β := by
  rcases hT.side hx hmin with ⟨_, h⟩ | ⟨_, h⟩
  · exact near_min Q m hm _ d f x hx rfl h
  · exact near_max Q m hm (m * hh Q + 1 - pos Q d x) d f x hx (by have := pos_le Q m hx.lab; omega) h

/-- The key step of Lemma 5: a label before `l` that is a neighbour of `l`. -/
theorem Two.before (hm : 1 ≤ m) {d : Bool} {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {R : (Q.B →₀ ℝ) × ℕ → Prop} (hT : Two Q m d ord R) {f : Finset ((Q.B →₀ ℝ) × ℕ)}
    {x l : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m d f x) (hmin : ∀ y, Lk Q m d f y → ord x ≤ ord y) (hl : Lk Q m d f l) (hxl : ord x < ord l) :
    ∃ y, Lk Q m d f y ∧ ord y < ord l ∧ Nbr Q m d f y l := by
  by_cases hex : ∃ y, Lk Q m d f y ∧ ord y < ord l ∧ (R y ↔ R l)
  · -- the greatest label before `l` on the same side
    obtain ⟨y, ⟨hy, hyl, hys⟩, hmx⟩ : ∃ y, (Lk Q m d f y ∧ ord y < ord l ∧ (R y ↔ R l)) ∧ ∀ z, (Lk Q m d f z ∧ ord z < ord l ∧ (R z ↔ R l)) → ord z ≤ ord y := by
      obtain ⟨y, hy, h⟩ := WellFounded.has_min (measure fun y => ord l - ord y).wf {y | Lk Q m d f y ∧ ord y < ord l ∧ (R y ↔ R l)} hex
      refine ⟨y, hy, fun z hz => ?_⟩
      have h1 : ¬ (ord l - ord z < ord l - ord y) := h z hz
      have h2 := hy.2.1
      have h3 := hz.2.1
      omega
    have hne : y ≠ l := fun h => by rw [h] at hyl; omega
    refine ⟨y, hy, hyl, ?_⟩
    by_cases hR : R l
    · have hRy := hys.2 hR
      have hple : pos Q d y ≤ pos Q d l := by
        by_contra! h
        have := hT.rr l y hl.lab hy.lab hR hRy h
        omega
      refine nbr_next Q m hm _ d f y l hy hl hne rfl hple fun z hz hb => ?_
      have hRz : R z := by
        by_contra hn
        have := hT.rl l z hl.lab hz.lab hR hn
        omega
      have h1 := hT.rr y z hy.lab hz.lab hRy hRz hb.1
      have h2 := hT.rr z l hz.lab hl.lab hRz hR hb.2
      have := hmx z ⟨hz, h2, by simp [hRz, hR]⟩
      omega
    · have hRy : ¬ R y := fun h => hR (hys.1 h)
      have hple : pos Q d l ≤ pos Q d y := by
        by_contra! h
        have := hT.ll y l hy.lab hl.lab hRy hR h
        omega
      refine Nbr.symm Q m (nbr_next Q m hm _ d f l y hl hy hne.symm rfl hple fun z hz hb => ?_)
      have hRz : ¬ R z := by
        intro hn
        have := hT.rl z l hz.lab hl.lab hn hR
        omega
      have h1 := hT.ll z y hz.lab hy.lab hRz hRy hb.2
      have h2 := hT.ll l z hl.lab hz.lab hR hRz hb.1
      have := hmx z ⟨hz, h2, by simp [hRz, hR]⟩
      omega
  · -- `x` and `l` are the two ends
    push Not at hex
    have hne : x ≠ l := fun h => by rw [h] at hxl; omega
    refine ⟨x, hx, hxl, ?_⟩
    rcases hT.side hx hmin with ⟨hR, h⟩ | ⟨hR, h⟩
    · have hRl : ¬ R l := fun hn => by have := hex x hx hxl; simp [hR, hn] at this
      refine nbr_ends Q m hm hx hl hne h fun z hz => ?_
      by_cases hRz : R z
      · exact (hT.rl z l hz.lab hl.lab hRz hRl).le
      · by_contra! hh
        have h2 := hT.ll l z hl.lab hz.lab hRl hRz hh
        have := hex z hz h2
        simp [hRz, hRl] at this
    · have hRl : R l := by
        by_contra hn
        have := hex x hx hxl
        simp [hR, hn] at this
      refine Nbr.symm Q m (nbr_ends Q m hm hl hx hne.symm (fun z hz => ?_) h)
      by_cases hRz : R z
      · by_contra! hh
        have h2 := hT.rr z l hz.lab hl.lab hRz hRl hh
        have := hex z hz h2
        simp [hRz, hRl] at this
      · exact (hT.rl l z hl.lab hz.lab hRl hRz).le

/-- **Lemma 5**: a cluster that cannot be improved in any label outside `f` is the first cluster over `f`. -/
theorem Two.first (hm : 1 ≤ m) {d : Bool} {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {R : (Q.B →₀ ℝ) × ℕ → Prop} (hT : Two Q m d ord R) (k : ℕ) :
    ∀ C f : Finset ((Q.B →₀ ℝ) × ℕ), Cl Q m d C → f ⊆ C → (C \ f).card = k →
    (∀ l ∈ C, l ∉ f → ∀ z, Lk Q m d (C.erase l) z → ord l ≤ ord z) →
    (∀ x, Lk Q m d f x → (∀ y, Lk Q m d f y → ord x ≤ ord y) → x ∈ C) ∧ ∀ D, Cl Q m d D → f ⊆ D → D ≠ C → CLt Q ord C D := by
  induction k with
  | zero =>
    intro C f hC hf hk _
    have he : C = f := (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk)).antisymm hf
    subst he
    refine ⟨fun x hx _ => ?_, fun D hD hfD hne => ?_⟩
    · have h1 := face_card Q m hx.2
      rw [Finset.card_insert_of_notMem hx.1, hC.2] at h1
      omega
    · exact (hne (Finset.eq_of_subset_of_card_le hfD (by rw [hD.2, hC.2])).symm).elim
  | succ k ih =>
    intro C f hC hf hk hloc
    have step {l} (hl : l ∈ C) (hlf : l ∉ f) := ih C (insert l f) hC (Finset.insert_subset hl hf) (by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hl, hlf⟩), hk]
      rfl) (fun z hz hzf => hloc z hz fun h => hzf (Finset.mem_insert_of_mem h))
    have first : ∀ x, Lk Q m d f x → (∀ y, Lk Q m d f y → ord x ≤ ord y) → x ∈ C := by
      intro x hx hmin
      by_contra hxC
      -- the first label `l` of `C - f`
      obtain ⟨l, hl, hlmin⟩ := Finset.exists_min_image (C \ f) ord (Finset.card_pos.1 (by omega))
      obtain ⟨hlC, hlf⟩ := Finset.mem_sdiff.1 hl
      have hL := lk_of_mem Q m hC.1 hf hlC hlf
      have hlt : ord x < ord l := lt_of_le_of_ne (hmin l hL) fun h => hxC (hT.inj x l hx.lab hL.lab h ▸ hlC)
      obtain ⟨y, hy, hyl, hnb⟩ := hT.before hm hx hmin hL hlt
      have hyC : y ∉ C := fun h => by
        have := hlmin y (Finset.mem_sdiff.2 ⟨h, hy.1⟩)
        omega
      have hne : y ≠ l := fun h => hyC (h ▸ hlC)
      rcases hnb with hr | hn
      · have hy2 := lk_insert Q m hL hy hne hr
        obtain ⟨D, hD, hDc, hsub⟩ := P1MK.pure Q m hm _ d _ hy2.2 rfl
        obtain ⟨a, haC, haD, hab⟩ := (step hlC hlf).2 D ⟨hD, hDc⟩ ((Finset.subset_insert _ _).trans hsub) fun h => hyC (h ▸ hsub (Finset.mem_insert_self _ _))
        have h1 := hab y (hsub (Finset.mem_insert_self _ _)) hyC
        have h2 := hlmin a (Finset.mem_sdiff.2 ⟨haC, fun h => haD (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))⟩)
        omega
      · have hy2 : Lk Q m d (C.erase l) y := by
          refine lk_mk Q m (face_sub Q m hC.1 (Finset.erase_subset _ _)) hy.lab (fun h => hyC (Finset.mem_of_mem_erase h)) fun a ha => ?_
          obtain ⟨hal, haC⟩ := Finset.mem_erase.1 ha
          by_cases haf : a ∈ f
          · exact hy.rel Q m haf
          · have haL := lk_of_mem Q m hC.1 hf haC haf
            exact (hn a haL (fun h => hyC (h ▸ haC)) hal).2 (hC.1.2 l hlC a haC hal.symm)
        have := hloc l hlC hlf y hy2
        omega
    refine ⟨first, fun D hD hfD hne => ?_⟩
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (show 0 < (C \ f).card by omega)
    obtain ⟨hlC, hlf⟩ := Finset.mem_sdiff.1 hl
    obtain ⟨x, hx, hmin⟩ := exists_first Q m ord ⟨l, lk_of_mem Q m hC.1 hf hlC hlf⟩
    have hxC := first x hx hmin
    by_cases hxD : x ∈ D
    · exact (step hxC hx.1).2 D hD (Finset.insert_subset hxD hfD) hne
    · refine ⟨x, hxC, hxD, fun b hb hbC => ?_⟩
      have hbL := lk_of_mem Q m hD.1 hfD hb fun h => hbC (hf h)
      exact lt_of_le_of_ne (hmin b hbL) fun h => hxD (hT.inj x b hx.lab hbL.lab h ▸ hb)

/-- `β` is a positive root orthogonal to `C - l`. -/
def GW (Q : CoxFactor) (m : ℕ) (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (l : (Q.B →₀ ℝ) × ℕ) (β : Q.B →₀ ℝ) : Prop :=
  IsPosRoot Q β ∧ ∀ y ∈ C, y ≠ l → bf Q β (vec Q m d y) = 0

/-- A wall of the first label is the wall of the cluster. -/
theorem Wal.gw {d : Bool} {f C : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} {β : Q.B →₀ ℝ} (h : Wal Q m d f x β) (hC : Face Q m d C) (hf : f ⊆ C) (hx : x ∈ C) :
    GW Q m d C x β := by
  refine ⟨(pif_pos Q m h.mem).1, fun y hy hne => ?_⟩
  by_cases hyf : y ∈ f
  · exact (pif_pos Q m h.mem).2 y hyf
  · exact (h.rel y (lk_of_mem Q m hC hf hy hyf) hne).1 (hC.2 x hx y hy hne.symm)

/-- **Lemma 4**: the walls of the first cluster outside `f` are the simple roots of `f`. -/
theorem Two.walls (hm : 1 ≤ m) {d : Bool} {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {R : (Q.B →₀ ℝ) × ℕ → Prop} (hT : Two Q m d ord R) (k : ℕ) :
    ∀ C f : Finset ((Q.B →₀ ℝ) × ℕ), Cl Q m d C → f ⊆ C → (C \ f).card = k →
    (∀ l ∈ C, l ∉ f → ∀ z, Lk Q m d (C.erase l) z → ord l ≤ ord z) →
    (∀ l ∈ C, l ∉ f → ∃ β ∈ Pif Q m d f, GW Q m d C l β) ∧ ∀ β ∈ Pif Q m d f, ∃ l ∈ C, l ∉ f ∧ GW Q m d C l β := by
  induction k with
  | zero =>
    intro C f hC hf hk _
    have he : C = f := (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk)).antisymm hf
    subst he
    refine ⟨fun l hl h => (h hl).elim, fun β hβ => ?_⟩
    have h1 := pif_pos Q m hβ
    exact (root_ne_zero Q.cs h1.1.1 (perp_full Q m hC.1 hC.2 h1.2)).elim
  | succ k ih =>
    intro C f hC hf hk hloc
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (show 0 < (C \ f).card by omega)
    obtain ⟨hlC, hlf⟩ := Finset.mem_sdiff.1 hl
    obtain ⟨x, hx, hmin⟩ := exists_first Q m ord ⟨l, lk_of_mem Q m hC.1 hf hlC hlf⟩
    have hxC := (hT.first hm _ C f hC hf hk hloc).1 x hx hmin
    obtain ⟨β, hβ⟩ := hT.near hm hx hmin
    obtain ⟨h1, h2⟩ := ih C (insert x f) hC (Finset.insert_subset hxC hf) (by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hxC, hx.1⟩), hk]
      rfl) (fun z hz hzf => hloc z hz fun h => hzf (Finset.mem_insert_of_mem h))
    constructor
    · intro z hz hzf
      by_cases hzx : z = x
      · subst hzx
        exact ⟨β, hβ.mem, hβ.gw hC.1 hf hxC⟩
      · obtain ⟨γ, hγ, hg⟩ := h1 z hz fun h => (Finset.mem_insert.1 h).elim hzx hzf
        exact ⟨γ, ((hβ.pif γ).1 hγ).1, hg⟩
    · intro γ hγ
      by_cases h : γ = β
      · subst h
        exact ⟨x, hxC, hx.1, hβ.gw hC.1 hf hxC⟩
      · obtain ⟨z, hz, hzf, hg⟩ := h2 γ ((hβ.pif γ).2 ⟨hγ, h⟩)
        exact ⟨z, hz, fun h => hzf (Finset.mem_insert_of_mem h), hg⟩

end Near

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Iso

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-! ## The form `E` -/

theorem col_coord {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (b : Q.B →₀ ℝ) : (col Q d b) i = b i - 2 * bf Q b (simpleRoot i) := by
  have h : col Q d b = b - ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q b (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
  rw [h, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Finsupp.smul_apply, simple_self, smul_eq_mul, mul_one]
  · intro k _ hk
    rw [Finsupp.smul_apply, simple_ne Q hk, smul_zero]
  · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)).elim

/-- `E(a, b) + E(b, a) = (a, b)`. -/
theorem E_add (d : Bool) (a b : Q.B →₀ ℝ) : E Q d a b + E Q d b a = bf Q a b := by
  have h1 : E Q d b a = bf Q a (L Q d (col Q d b)) := by
    unfold E
    rw [← bf_col, L_symm]
  rw [h1]
  unfold E
  rw [← bf_add, bf_expand Q a, bf_expand Q a b]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [bf_add, L_pair, bf_comm Q (simpleRoot i) b]
  by_cases hi : Q.chi.colour i = d
  · have := E_second Q hi b
    unfold E at this
    rw [this, ite_eq_left hi, col_coord Q hi]
    ring
  · have := E_first' Q hi b
    unfold E at this
    rw [this, ite_eq_right hi, col_other Q hi, col_coord Q (ne_iff.1 hi)]
    ring

theorem smul_E (d : Bool) (c : ℝ) (a b : Q.B →₀ ℝ) : E Q d (c • a) b = c * E Q d a b := smul_bf Q c a _

/-- **Triangularity**: the walls of two labels of a cluster, in the order of the positions, are orthogonal for `E`. -/
theorem tri (N : ℕ) : ∀ (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (p q : (Q.B →₀ ℝ) × ℕ) (a b : Q.B →₀ ℝ), Cl Q m d C → p ∈ C → q ∈ C → p ≠ q →
    pos Q d p = N → pos Q d p ≤ pos Q d q → (∀ y ∈ C, y ≠ p → bf Q a (vec Q m d y) = 0) → (∀ y ∈ C, y ≠ q → bf Q b (vec Q m d y) = 0) → E Q d a b = 0 := by
  induction N with
  | zero =>
    intro d C p q a b hC hp hq hne h0 _ ha hb
    have h2 := (pos_zero Q m (hC.1.1 p hp)).1 h0
    rcases lab_cases Q m (hC.1.1 p hp) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩ <;> dsimp only at h2
    · have hv : bf Q (simpleRoot i) (vec Q m d (simpleRoot i, 0)) = 1 / 2 := by rw [vec_zero Q m hi, simple_self]
      have hab : a = (2 * bf Q a (vec Q m d (simpleRoot i, 0))) • simpleRoot i := by
        rw [← sub_eq_zero]
        refine perp_full Q m hC.1 hC.2 fun y hy => ?_
        rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm Q _ (_ • _), smul_bf]
        by_cases hyp : y = (simpleRoot i, 0)
        · subst hyp
          rw [hv]
          ring
        · rw [ha y hy hyp, zero_perp Q m hi hC.1 hp hy hyp]
          ring
      have hbi : b i = 0 := by
        have := hb _ hp hne
        rw [vec_zero Q m hi] at this
        linarith
      rw [hab, smul_E, E_second Q hi, hbi]
      ring
    · omega
    · omega
  | succ N ih =>
    intro d C p q a b hC hp hq hne hN hle ha hb
    have hp0 : p.2 ≠ 0 := fun h => by have := (pos_zero Q m (hC.1.1 p hp)).2 h; omega
    have hq0 : q.2 ≠ 0 := fun h => by have := (pos_zero Q m (hC.1.1 q hq)).2 h; omega
    obtain ⟨w, invol, _, wvec, wE⟩ := turnP Q m d (Finset.univ.filter fun i : Q.B => (simpleRoot i, 0) ∈ C)
    have key (r : Q.B →₀ ℝ) (y) (hy : y ∈ C) : bf Q (grp Q w r) (vec Q m (!d) (H Q m d y)) = 0 ↔ bf Q r (vec Q m d y) = 0 := by
      rcases wvec C hC.1 (fun i _ => by simp) y hy with h | h
      · rw [h, bf_grp]
      · rw [h, bf_neg, bf_grp, neg_eq_zero]
    have co {r : Q.B →₀ ℝ} {s : (Q.B →₀ ℝ) × ℕ} (hs : s.2 ≠ 0) (hr : ∀ y ∈ C, y ≠ s → bf Q r (vec Q m d y) = 0) :
        ∀ i ∈ Finset.univ.filter (fun i : Q.B => (simpleRoot i, 0) ∈ C), Q.chi.colour i = d → r i = 0 := by
      intro i hi hid
      have := hr _ (Finset.mem_filter.1 hi).2 (fun h => hs (h ▸ rfl))
      rw [vec_zero Q m hid] at this
      linarith
    have tr {r : Q.B →₀ ℝ} {s : (Q.B →₀ ℝ) × ℕ} (hr : ∀ y ∈ C, y ≠ s → bf Q r (vec Q m d y) = 0) :
        ∀ y ∈ C.image (H Q m d), y ≠ H Q m d s → bf Q (grp Q w r) (vec Q m (!d) y) = 0 := by
      intro y' hy' hys
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      exact (key r y hy).2 (hr y hy fun h => hys (h ▸ rfl))
    have h1 := pos_H Q m (hC.1.1 p hp) hp0
    have h2 := pos_H Q m (hC.1.1 q hq) hq0
    have := ih (!d) (C.image (H Q m d)) (H Q m d p) (H Q m d q) (grp Q w a) (grp Q w b)
      ⟨(face_H Q m hC.1.1).1 hC.1, (card_H Q m hC.1.1).trans hC.2⟩ (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
      (H_ne Q m (hC.1.1 p hp) (hC.1.1 q hq) hne) (by omega) (by omega) (tr ha) (tr hb)
    rwa [wE a b (co hp0 ha) (co hq0 hb)] at this

/-! ## Positive roots and the simple system -/

theorem span_perp {A : Set (Q.B →₀ ℝ)} {s v : Q.B →₀ ℝ} (hs : s ∈ Submodule.span NNReal A) (h : ∀ a ∈ A, bf Q a v = 0) : bf Q s v = 0 := by
  induction hs using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp [bf]
  | add x y _ _ hx hy => rw [bf_comm, bf_add, bf_comm, hx, bf_comm, hy, _root_.add_zero]
  | smul c x _ hx => exact (smul_bf Q (c : ℝ) x v).trans (by rw [hx, mul_zero])

theorem span_nonneg {A : Set (Q.B →₀ ℝ)} {s v : Q.B →₀ ℝ} (hs : s ∈ Submodule.span NNReal A) (h : ∀ a ∈ A, 0 ≤ bf Q a v) : 0 ≤ bf Q s v := by
  induction hs using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp [bf]
  | add x y _ _ hx hy =>
    have : bf Q (x + y) v = bf Q x v + bf Q y v := by rw [bf_comm, bf_add, bf_comm, bf_comm Q v y]
    rw [this]
    exact add_nonneg hx hy
  | smul c x _ hx =>
    have : bf Q (c • x) v = (c : ℝ) * bf Q x v := smul_bf Q (c : ℝ) x v
    rw [this]
    exact mul_nonneg c.2 hx

theorem span_zero {A : Set (Q.B →₀ ℝ)} {s v : Q.B →₀ ℝ} (hs : s ∈ Submodule.span NNReal A) (h : ∀ a ∈ A, 0 < bf Q a v) :
    0 ≤ bf Q s v ∧ (bf Q s v = 0 → s = 0) := by
  induction hs using Submodule.span_induction with
  | mem a ha => exact ⟨(h a ha).le, fun h' => absurd h' (h a ha).ne'⟩
  | zero => exact ⟨by simp [bf], fun _ => rfl⟩
  | add x y _ _ hx hy =>
    have e : bf Q (x + y) v = bf Q x v + bf Q y v := by rw [bf_comm, bf_add, bf_comm, bf_comm Q v y]
    rw [e]
    refine ⟨add_nonneg hx.1 hy.1, fun h0 => ?_⟩
    rw [hx.2 (by linarith [hx.1, hy.1]), hy.2 (by linarith [hx.1, hy.1]), _root_.add_zero]
  | smul c x _ hx =>
    have e : bf Q (c • x) v = (c : ℝ) * bf Q x v := smul_bf Q (c : ℝ) x v
    rw [e]
    refine ⟨mul_nonneg c.2 hx.1, fun h0 => ?_⟩
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have : c = 0 := NNReal.eq h1
      rw [this, zero_smul]
    · rw [hx.2 h1, smul_zero]

theorem pos_span {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (h : ∀ y ∈ f, bf Q r (vec Q m d y) = 0) :
    r ∈ Submodule.span NNReal (Pif Q m d f) := by
  obtain ⟨g, I0, hI, hexp⟩ := DSYS.unitProof_DSYS.1 Q (vec Q m d '' (↑f : Set _)) 1
  obtain ⟨c, hc, he⟩ := hexp r ((mem_ps Q).2 ⟨hr, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩)
  rw [he]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h1 : grp Q g (simpleRoot i) ∈ Pif Q m d f := by
    unfold Pif
    rw [hI]
    exact ⟨i, hi, rfl⟩
  exact Submodule.smul_mem _ (⟨c i, hc i⟩ : NNReal) (Submodule.subset_span h1)

/-- A positive root of `f` splits off its `β`-part. -/
theorem pos_split {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {r β : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (h : ∀ y ∈ f, bf Q r (vec Q m d y) = 0)
    (hβ : β ∈ Pif Q m d f) : ∃ c : ℝ, 0 ≤ c ∧ ∃ s ∈ Submodule.span NNReal (Pif Q m d f \ {β}), r = c • β + s := by
  have h1 := pos_span Q m hr h
  have e : Pif Q m d f = insert β (Pif Q m d f \ {β}) := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hβ]
  rw [e] at h1
  obtain ⟨c, s, hs, he⟩ := Submodule.mem_span_insert.1 h1
  exact ⟨c, c.2, s, hs, he⟩

theorem root_norm {r : Q.B →₀ ℝ} (h : r ∈ roots Q.cs) : bf Q r r = 1 := F73.RootApi.form_root_self Q.cs h

/-- `β` is isolated in the roots orthogonal to `f`. -/
def Isol (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (β : Q.B →₀ ℝ) : Prop :=
  β ∈ roots Q.cs ∧ (∀ y ∈ f, bf Q β (vec Q m d y) = 0) ∧ ∀ r ∈ roots Q.cs, (∀ y ∈ f, bf Q r (vec Q m d y) = 0) → r = β ∨ r = -β ∨ bf Q r β = 0

theorem isol_mk {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {β : Q.B →₀ ℝ} (hβ : β ∈ Pif Q m d f) (h : ∀ γ ∈ Pif Q m d f, γ ≠ β → bf Q γ β = 0) :
    Isol Q m d f β := by
  have hb := pif_pos Q m hβ
  -- positive roots
  have main (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) (hrf : ∀ y ∈ f, bf Q r (vec Q m d y) = 0) : r = β ∨ bf Q r β = 0 := by
    obtain ⟨c, hc, s, hs, he⟩ := pos_split Q m hr hrf hβ
    have hsβ : bf Q s β = 0 := span_perp Q hs fun a ha => h a ha.1 ha.2
    have hrβ : bf Q r β = c := by
      rw [he, bf_comm, bf_add, bf_smul, root_norm Q hb.1.1, bf_comm, hsβ]
      ring
    by_cases hc0 : c = 0
    · exact Or.inr (hrβ.trans hc0)
    left
    have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    -- the reflected root
    have hr2 : grp Q (rootRefl Q.cs β) r = r - (2 * c) • β := by
      have h1 := F44.Vert.rootRefl_apply Q.cs hb.1.1 r
      change grp Q _ r = r - (2 * bf Q β r) • β at h1
      rw [h1, bf_comm, hrβ]
    have hroot : r - (2 * c) • β ∈ roots Q.cs := hr2 ▸ root_grp Q _ hr.1
    have hperp : ∀ y ∈ f, bf Q (r - (2 * c) • β) (vec Q m d y) = 0 := by
      intro y hy
      rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_smul, bf_comm, hrf y hy, bf_comm, hb.2 y hy]
      ring
    have hval : bf Q (r - (2 * c) • β) β = -c := by
      rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_smul, root_norm Q hb.1.1, bf_comm, hrβ]
      ring
    have hneg : IsPosRoot Q (-(r - (2 * c) • β)) := by
      refine (sign_root Q hroot).resolve_left fun hp => ?_
      obtain ⟨c', hc', s', hs', he'⟩ := pos_split Q m hp hperp hβ
      have : bf Q (r - (2 * c) • β) β = c' := by
        rw [he', bf_comm, bf_add, bf_smul, root_norm Q hb.1.1, bf_comm, span_perp Q hs' fun a ha => h a ha.1 ha.2]
        ring
      linarith
    obtain ⟨u, _, hu⟩ := (DSYS.unitProof_DSYS.2.2.2.1 Q (vec Q m d '' (↑f : Set _)) 1).1 (fun z => if z = β then (0 : ℝ) else 1)
    have huβ : bf Q β u = 0 := by rw [hu β hβ, ite_eq_left rfl]
    have h1 := span_zero Q (v := u) hs fun a ha => by rw [hu a ha.1, ite_eq_right (show ¬ a = β from ha.2)]; exact one_pos
    have h2 : 0 ≤ bf Q (-(r - (2 * c) • β)) u := span_nonneg Q (pos_span Q m hneg fun y hy => by rw [neg_bf, hperp y hy, neg_zero]) fun a ha => by
      by_cases hab : a = β
      · rw [hab, huβ]
      · rw [hu a ha, ite_eq_right hab]; exact zero_le_one
    have h3 : bf Q (-(r - (2 * c) • β)) u = -bf Q s u := by
      rw [neg_bf, he, bf_comm, sub_eq_add_neg, bf_add, bf_add, bf_neg, bf_smul, bf_smul, bf_comm Q u β, huβ, bf_comm]
      ring
    have hs0 : s = 0 := h1.2 (by linarith [h1.1])
    have hn := root_norm Q hr.1
    rw [he, hs0, _root_.add_zero, smul_bf, bf_smul, root_norm Q hb.1.1] at hn
    have : c = 1 := by nlinarith
    rw [he, hs0, this, one_smul, _root_.add_zero]
  refine ⟨hb.1.1, hb.2, fun r hr hrf => ?_⟩
  rcases sign_root Q hr with hp | hp
  · rcases main r hp hrf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases main (-r) hp (fun y hy => by rw [neg_bf, hrf y hy, neg_zero]) with h | h
    · exact Or.inr (Or.inl (by rw [← h, neg_neg]))
    · exact Or.inr (Or.inr (by rw [neg_bf] at h; linarith))

/-- A cluster over `f` all of whose walls outside `f` are the simple roots of `f`. -/
theorem walls_cluster (hm : 1 ≤ m) {d : Bool} (k : ℕ) : ∀ f : Finset ((Q.B →₀ ℝ) × ℕ), Face Q m d f → f.card + k = Fintype.card Q.B →
    ∃ C, Cl Q m d C ∧ f ⊆ C ∧ ∀ γ ∈ Pif Q m d f, ∃ l ∈ C, l ∉ f ∧ GW Q m d C l γ := by
  induction k with
  | zero =>
    intro f hf hc
    refine ⟨f, ⟨hf, hc⟩, subset_rfl, fun γ hγ => ?_⟩
    have h1 := pif_pos Q m hγ
    exact (root_ne_zero Q.cs h1.1.1 (perp_full Q m hf hc h1.2)).elim
  | succ k ih =>
    intro f hf hc
    obtain ⟨C, hC, hCc, hfC⟩ := P1MK.pure Q m hm _ d f hf rfl
    obtain ⟨l, hl, hlf⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hfC, fun h => by rw [h] at hc; omega⟩)
    obtain ⟨x, hx, hmin⟩ := exists_first Q m (pos Q d) ⟨l, lk_of_mem Q m hC hfC hl hlf⟩
    obtain ⟨β, hβ⟩ := near_min Q m hm _ d f x hx rfl hmin
    obtain ⟨C, hC, hfC, hw⟩ := ih (insert x f) hx.2 (by rw [Finset.card_insert_of_notMem hx.1]; omega)
    have hxC := hfC (Finset.mem_insert_self _ _)
    refine ⟨C, hC, (Finset.subset_insert _ _).trans hfC, fun γ hγ => ?_⟩
    by_cases h : γ = β
    · subst h
      exact ⟨x, hxC, hx.1, hβ.gw hC.1 ((Finset.subset_insert _ _).trans hfC) hxC⟩
    · obtain ⟨z, hz, hzf, hg⟩ := hw γ ((hβ.pif γ).2 ⟨hγ, h⟩)
      exact ⟨z, hz, fun h => hzf (Finset.mem_insert_of_mem h), hg⟩

/-- **Lemma 3**: one wall at both ends is orthogonal to the other simple roots. -/
theorem alt (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m d f x) (hy : Lk Q m d f y)
    (hmin : ∀ z, Lk Q m d f z → pos Q d x ≤ pos Q d z) (hmax : ∀ z, Lk Q m d f z → pos Q d z ≤ pos Q d y) {β : Q.B →₀ ℝ}
    (hβx : Wal Q m d f x β) (hβy : Wal Q m d f y β) : ∀ γ ∈ Pif Q m d f, γ ≠ β → bf Q γ β = 0 := by
  intro γ hγ hne
  have get {z} (hz : Lk Q m d f z) (hβz : Wal Q m d f z β) : ∃ C, Cl Q m d C ∧ z ∈ C ∧ GW Q m d C z β ∧ ∃ l ∈ C, l ≠ z ∧ Lk Q m d f l ∧ GW Q m d C l γ := by
    have hcard := face_card Q m hz.2
    obtain ⟨C, hC, hfC, hw⟩ := walls_cluster Q m hm (Fintype.card Q.B - (insert z f).card) (insert z f) hz.2 (by omega)
    obtain ⟨l, hl, hlf, hg⟩ := hw γ ((hβz.pif γ).2 ⟨hγ, hne⟩)
    have hfC' := (Finset.subset_insert _ _).trans hfC
    exact ⟨C, hC, hfC (Finset.mem_insert_self _ _), hβz.gw hC.1 hfC' (hfC (Finset.mem_insert_self _ _)), l, hl,
      fun h => hlf (h ▸ Finset.mem_insert_self _ _), lk_of_mem Q m hC.1 hfC' hl fun h => hlf (Finset.mem_insert_of_mem h), hg⟩
  obtain ⟨C, hC, hxC, hgx, l, hl, hlx, hlf, hgl⟩ := get hx hβx
  obtain ⟨C', hC', hyC, hgy, l', hl', hly, hlf', hgl'⟩ := get hy hβy
  have h1 := tri Q m _ d C x l β γ hC hxC hl hlx.symm rfl (hmin l hlf) hgx.2 hgl.2
  have h2 := tri Q m _ d C' l' y γ β hC' hl' hyC hly rfl (hmax l' hlf') hgl'.2 hgy.2
  rw [← E_add Q d, h1, h2, _root_.add_zero]

/-- **The component of an isolated root**: a label of the link that is not orthogonal to `β` is orthogonal to the roots orthogonal to `β`, and it is compatible with each label orthogonal to `β`. -/
theorem isol_lab (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (β : Q.B →₀ ℝ) (y : (Q.B →₀ ℝ) × ℕ), Isol Q m d f β → Lk Q m d f y →
    pos Q d y = N → bf Q β (vec Q m d y) ≠ 0 →
    (∀ r ∈ roots Q.cs, (∀ z ∈ f, bf Q r (vec Q m d z) = 0) → bf Q r β = 0 → bf Q r (vec Q m d y) = 0) ∧
    ∀ a, Lk Q m d f a → a ≠ y → bf Q β (vec Q m d a) = 0 → Rel Q d y a := by
  induction N with
  | zero =>
    intro d f β y hβ hy h0 hne
    have h2 := (pos_zero Q m hy.lab).1 h0
    obtain ⟨i, hi, rfl⟩ : ∃ i, Q.chi.colour i = d ∧ y = (simpleRoot i, 0) := by
      rcases lab_cases Q m hy.lab with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩ <;> dsimp only at h2
      · exact ⟨i, hi, rfl⟩
      · omega
      · omega
    have hW := wal_zero Q m hm hi hy
    have hs := pif_pos Q m hW.mem
    -- `α_i = ±β`
    have hiβ : simpleRoot i = β ∨ simpleRoot i = -β := by
      rcases hβ.2.2 _ hs.1.1 hs.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      exfalso
      -- the positive one of `±β` is simple
      obtain ⟨b, hbβ, hbp⟩ : ∃ b, (b = β ∨ b = -β) ∧ IsPosRoot Q b := by
        rcases sign_root Q hβ.1 with h | h
        · exact ⟨β, Or.inl rfl, h⟩
        · exact ⟨-β, Or.inr rfl, h⟩
      have hbf : ∀ z ∈ f, bf Q b (vec Q m d z) = 0 := by
        intro z hz
        rcases hbβ with rfl | rfl
        · exact hβ.2.1 z hz
        · rw [neg_bf, hβ.2.1 z hz, neg_zero]
      have hbS : b ∈ Pif Q m d f := by
        rw [mem_pif]
        refine ⟨⟨hbp, hbf⟩, fun hspan => ?_⟩
        have h3 : bf Q b β = 0 := span_perp Q hspan fun a ha => by
          rcases hβ.2.2 a ha.1.1.1 ha.1.2 with h | h | h
          · rcases hbβ with h' | h'
            · exact (ha.2 (h.trans h'.symm)).elim
            · exact (not_both Q ha.1.1 (by rw [h, ← h']; exact hbp)).elim
          · rcases hbβ with h' | h'
            · exact (not_both Q hbp (by rw [h', ← h]; exact ha.1.1)).elim
            · exact (ha.2 (h.trans h'.symm)).elim
          · exact h
        have h4 := root_norm Q hβ.1
        rcases hbβ with rfl | rfl
        · linarith
        · rw [neg_bf] at h3
          linarith
      have hbi : b ≠ simpleRoot i := by
        intro h'
        have h4 := root_norm Q hβ.1
        rw [← h'] at h
        rcases hbβ with rfl | rfl
        · linarith
        · rw [neg_bf] at h
          linarith
      have h5 := (pif_pos Q m ((hW.pif b).2 ⟨hbS, hbi⟩)).2 _ (Finset.mem_insert_self _ _)
      rcases hbβ with rfl | rfl
      · exact hne h5
      · rw [neg_bf, neg_eq_zero] at h5
        exact hne h5
    have hz (v : Q.B →₀ ℝ) : bf Q (simpleRoot i) v = 0 ↔ bf Q β v = 0 := by
      rcases hiβ with h | h
      · rw [h]
      · rw [h, neg_bf, neg_eq_zero]
    constructor
    · have pos (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) (hrf : ∀ z ∈ f, bf Q r (vec Q m d z) = 0) (hrβ : bf Q r β = 0) :
          bf Q r (vec Q m d (simpleRoot i, 0)) = 0 := by
        obtain ⟨c, hc, s, hs', he⟩ := pos_split Q m hr hrf hW.mem
        have h6 : bf Q s (simpleRoot i) = 0 := span_perp Q hs' fun a ha => by
          rcases hβ.2.2 a (pif_pos Q m ha.1).1.1 (pif_pos Q m ha.1).2 with h | h | h
          · rcases hiβ with h' | h'
            · exact (ha.2 (h.trans h'.symm)).elim
            · exact (not_both Q (pif_pos Q m ha.1).1 (by rw [h, ← h']; exact simple_pos Q i)).elim
          · rcases hiβ with h' | h'
            · exact (not_both Q (simple_pos Q i) (by rw [h', ← h]; exact (pif_pos Q m ha.1).1)).elim
            · exact (ha.2 (h.trans h'.symm)).elim
          · rw [bf_comm, hz, bf_comm]; exact h
        have h7 : c = 0 := by
          have h8 : bf Q r (simpleRoot i) = 0 := by rw [bf_comm, hz, bf_comm]; exact hrβ
          rw [he, bf_comm, bf_add, bf_smul, root_norm Q hs.1.1, bf_comm, h6] at h8
          linarith
        rw [he, h7, zero_smul, _root_.zero_add]
        exact span_perp Q hs' fun a ha => (pif_pos Q m ((hW.pif a).2 ⟨ha.1, ha.2⟩)).2 _ (Finset.mem_insert_self _ _)
      intro r hr hrf hrβ
      rcases sign_root Q hr with h | h
      · exact pos r h hrf hrβ
      · have := pos (-r) h (fun z hz => by rw [neg_bf, hrf z hz, neg_zero]) (by rw [neg_bf, hrβ, neg_zero])
        rwa [neg_bf, neg_eq_zero] at this
    · intro a ha hay hab
      exact (hW.rel a ha hay).2 ((hz _).2 hab)
  | succ N ih =>
    intro d f β y hβ hy hN hne
    have hf := hy.face
    -- transport for the labels: only the crossing of `y` matters, so use the map of the labels in position `0` of `f`
    have hy0 : y.2 ≠ 0 := fun h => by have := (pos_zero Q m hy.lab).2 h; omega
    obtain ⟨w, invol, _, wvec, _⟩ := turnP Q m d (Finset.univ.filter fun i : Q.B => (simpleRoot i, 0) ∈ f)
    have key {z} (hz : z ∈ f ∨ (Lk Q m d f z ∧ z.2 ≠ 0)) (r : Q.B →₀ ℝ) :
        bf Q (grp Q w r) (vec Q m (!d) (H Q m d z)) = 0 ↔ bf Q r (vec Q m d z) = 0 := by
      have : vec Q m (!d) (H Q m d z) = grp Q w (vec Q m d z) ∨ vec Q m (!d) (H Q m d z) = -grp Q w (vec Q m d z) := by
        rcases hz with hz | ⟨hz, hz0⟩
        · exact wvec f hf (fun i _ => by simp) z hz
        · refine wvec _ hz.2 (fun i _ => ?_) z (Finset.mem_insert_self _ _)
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.resolve_left fun h => hz0 (h ▸ rfl), Or.inr⟩
      rcases this with h | h
      · rw [h, bf_grp]
      · rw [h, bf_neg, bf_grp, neg_eq_zero]
    have pf (r : Q.B →₀ ℝ) : (∀ z ∈ f.image (H Q m d), bf Q (grp Q w r) (vec Q m (!d) z) = 0) ↔ ∀ z ∈ f, bf Q r (vec Q m d z) = 0 := by
      constructor
      · intro h z hz
        exact (key (Or.inl hz) r).1 (h _ (Finset.mem_image_of_mem _ hz))
      · intro h z' hz'
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
        exact (key (Or.inl hz) r).2 (h z hz)
    have hβ' : Isol Q m (!d) (f.image (H Q m d)) (grp Q w β) := by
      refine ⟨root_grp Q w hβ.1, (pf β).2 hβ.2.1, fun r hr hrf => ?_⟩
      have h1 := hβ.2.2 (grp Q w r) (root_grp Q w hr) ((pf _).1 (by rwa [invol]))
      rcases h1 with h | h | h
      · exact Or.inl (by rw [← h, invol])
      · exact Or.inr (Or.inl (by rw [← map_neg, ← h, invol]))
      · exact Or.inr (Or.inr (by rw [← bf_grp Q w, invol]; exact h))
    have hp := pos_H Q m hy.lab hy0
    obtain ⟨h1, h2⟩ := ih (!d) _ (grp Q w β) (H Q m d y) hβ' ((lk_H Q m hf.1 hy.lab).1 hy) (by omega) fun h => hne ((key (Or.inr ⟨hy, hy0⟩) β).1 h)
    constructor
    · intro r hr hrf hrβ
      exact (key (Or.inr ⟨hy, hy0⟩) r).1 (h1 _ (root_grp Q w hr) ((pf r).2 hrf) (by rw [bf_grp]; exact hrβ))
    · intro a ha hay hab
      by_cases ha0 : a.2 = 0
      · -- `a = -α_i` in position `0`: use the first part and Lemma 1 for `a`
        obtain ⟨i, hi, rfl⟩ : ∃ i, Q.chi.colour i = d ∧ a = (simpleRoot i, 0) := by
          rcases lab_cases Q m ha.lab with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩ <;> dsimp only at ha0
          · exact ⟨i, hi, rfl⟩
          · omega
          · omega
        have hW := wal_zero Q m hm hi ha
        have hs := pif_pos Q m hW.mem
        refine rel_symm Q ((hW.rel y hy hay.symm).2 ?_)
        refine (key (Or.inr ⟨hy, hy0⟩) _).1 (h1 _ (root_grp Q w hs.1.1) ((pf _).2 hs.2) ?_)
        rw [bf_grp]
        rcases hβ.2.2 _ hs.1.1 hs.2 with h | h | h
        · exact (hW.ne (by rw [show ∀ v, bf Q (simpleRoot i) v = bf Q β v from fun v => by rw [h]]; exact hab)).elim
        · exact (hW.ne (by rw [show ∀ v, bf Q (simpleRoot i) v = -bf Q β v from fun v => by rw [h, neg_bf], hab, neg_zero])).elim
        · exact h
      · refine (H_rel Q m hy.lab ha.lab hay.symm).2 (h2 _ ((lk_H Q m hf.1 ha.lab).1 ha) (H_ne Q m ha.lab hy.lab hay) ?_)
        exact (key (Or.inr ⟨ha, ha0⟩) β).2 hab

/-- Two labels of the link that are not orthogonal to an isolated root are not compatible. -/
theorem isol_not_rel (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {β : Q.B →₀ ℝ} (hβ : Isol Q m d f β) {y z : (Q.B →₀ ℝ) × ℕ}
    (hy : Lk Q m d f y) (hz : Lk Q m d f z) (hyz : y ≠ z) (hyβ : bf Q β (vec Q m d y) ≠ 0) (hzβ : bf Q β (vec Q m d z) ≠ 0) : ¬ Rel Q d y z := by
  intro h
  have hF := lk_insert Q m hz hy hyz h
  obtain ⟨g, hg, h1, h2⟩ := wall Q m hF.2 (Finset.mem_insert_self y _)
  have hgf : ∀ a ∈ f, bf Q g (vec Q m d a) = 0 := fun a ha =>
    h1 a (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)) fun h => hy.1 (h ▸ ha)
  have hgz := h1 z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hyz.symm
  rcases hβ.2.2 g hg.1 hgf with h3 | h3 | h3
  · exact hzβ (h3 ▸ hgz)
  · rw [h3, neg_bf, neg_eq_zero] at hgz
    exact hzβ hgz
  · exact h2 ((isol_lab Q m hm _ d f β y hβ hy rfl hyβ).1 g hg.1 hgf h3)

/-! ## The labels over a ridge -/

theorem swap_swap {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) : P1MKB.swapC (P1MKB.swapC χ) = χ := by
  cases χ
  simp [P1MKB.swapC]

theorem ridge (hm : 1 ≤ m) {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true f) (hc : f.card + 1 = Fintype.card Q.B) :
    ∃ Z : Finset ((Q.B →₀ ℝ) × ℕ), (∀ y, y ∈ Z ↔ Lk Q m true f y) ∧ Z.card = m + 1 := by
  set χ := P1MKB.swapC Q.chi with hχ
  have hG : P1OF.gammaP χ m = FUSS.gammaM Q.chi m := by
    rw [P1MKB.gammaP_eq_gammaM_swap, hχ, swap_swap]
  have hcode : ∀ a ∈ FUSS.labelsM Q.cs m, Cod Q m a (code Q m a) := fun a ha => (mem_labels Q m hm).1 ha
  have hic {x} (hx : Lab Q m true x) : icode Q m x ∈ FUSS.labelsM Q.cs m ∧ code Q m (icode Q m x) = x := by
    have h := icode_cod Q m hx
    have h' := cod_code Q m h
    exact ⟨(mem_labels Q m hm).2 (by rw [h']; exact h), h'⟩
  have hinj : ∀ a ∈ FUSS.labelsM Q.cs m, ∀ b ∈ FUSS.labelsM Q.cs m, code Q m a = code Q m b → a = b := fun a ha b hb he =>
    cod_inj Q m (hcode a ha) (by rw [he]; exact hcode b hb)
  -- coded faces are the images of the faces of the library's complex
  have himg {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : ∀ x ∈ g, Lab Q m true x) : (g.image (icode Q m)).image (code Q m) = g := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := g)]
    exact Finset.image_congr fun z hz => (hic (hg z hz)).2
  have hmemG {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : Face Q m true g) : g.image (icode Q m) ∈ FUSS.gammaM Q.chi m := by
    refine (mem_gamma Q m hm).2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact (hic (hg.1 x hx)).1
    · rw [himg hg.1]; exact hg
  have hcard {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : ∀ x ∈ g, Lab Q m true x) : (g.image (icode Q m)).card = g.card :=
    Finset.card_image_of_injOn fun x hx y hy he => by rw [← (hic (hg x hx)).2, he, (hic (hg y hy)).2]
  have hcount := (P1L43S.unitProof_P1L43S Q.B Q.G Q.M Q.cs Q.irr χ m hm).2 (f.image (icode Q m)) (by rw [hG]; exact hmemG hf) (by rw [hcard hf.1]; exact hc)
  set f' := f.image (icode Q m) with hf'
  set Fam := (P1OF.gammaP χ m).filter fun C => P1OF.IsCl χ m C ∧ f' ⊆ C with hFam
  have hff : f'.image (code Q m) = f := himg hf.1
  have hfl : ∀ a ∈ f', a ∈ FUSS.labelsM Q.cs m := ((mem_gamma Q m hm).1 (hmemG hf)).1
  have hfam {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : C ∈ Fam) : (∀ a ∈ C, a ∈ FUSS.labelsM Q.cs m) ∧ Face Q m true (C.image (code Q m)) ∧ C.card = Fintype.card Q.B ∧ f' ⊆ C := by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hC
    rw [hG] at h1
    have := (mem_gamma Q m hm).1 h1
    exact ⟨this.1, this.2, h2.2, h3⟩
  have hone {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : C ∈ Fam) : (C \ f').card = 1 := by
    obtain ⟨_, _, h3, h4⟩ := hfam hC
    rw [Finset.card_sdiff_of_subset h4, h3, hcard hf.1]
    omega
  have hins {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : C ∈ Fam) {a} (ha : a ∈ C \ f') : C = insert a f' := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hone hC)
    have hab : a = b := by rw [hb] at ha; exact Finset.mem_singleton.1 ha
    rw [← Finset.sdiff_union_of_subset (hfam hC).2.2.2, hb, hab]
    rfl
  refine ⟨Fam.biUnion fun C => (C \ f').image (code Q m), fun y => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨C, hC, a, ha, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hfam hC
      obtain ⟨haC, haf⟩ := Finset.mem_sdiff.1 ha
      refine lk_of_mem Q m h2 ?_ (Finset.mem_image_of_mem _ haC) fun h => haf ?_
      · rw [← hff]; exact Finset.image_subset_image h4
      · rw [← hff] at h
        obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h
        exact hinj b (hfl b hb) a (h1 a haC) he ▸ hb
    · intro hy
      have h1 := hmemG hy.2
      rw [Finset.image_insert] at h1
      have h2 : icode Q m y ∉ f' := fun h => hy.1 (by
        rw [← hff, ← (hic hy.lab).2]
        exact Finset.mem_image_of_mem _ h)
      have h3 : (insert (icode Q m y) f').card = Fintype.card Q.B := by
        rw [Finset.card_insert_of_notMem h2, hcard hf.1]
        exact hc
      refine ⟨insert (icode Q m y) f', Finset.mem_filter.2 ⟨by rw [hG]; exact h1, ⟨by rw [hG]; exact h1, h3⟩, Finset.subset_insert _ _⟩, icode Q m y,
        Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, h2⟩, (hic hy.lab).2⟩
  · rw [Finset.card_biUnion]
    · rw [← hcount, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun C hC => ?_
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hone hC)
      rw [hb, Finset.image_singleton, Finset.card_singleton]
    · intro C hC C' hC' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨a', ha', he⟩ := Finset.mem_image.1 hy'
      have h1 := hinj a' ((hfam hC').1 a' (Finset.mem_sdiff.1 ha').1) a ((hfam hC).1 a (Finset.mem_sdiff.1 ha).1) he
      subst h1
      exact hne ((hins hC ha).trans (hins hC' ha').symm)

end Iso

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Sym

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The labels of `h` near the cut. -/
noncomputable def nr (c : ℕ) (h : Finset ((Q.B →₀ ℝ) × ℕ)) : Finset ((Q.B →₀ ℝ) × ℕ) := h.filter fun x => c < pos Q true x

/-- `h` is stable under `τ`. -/
def St (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (h : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop := ∀ x ∈ h, τ x ∈ h

/-- A reflection of the labels with the position rule `p ↦ c - p`; the labels in positions `> c` are near the cut. `D N` is its linear part on the
roots, for the faces whose near labels are `N` and that have no near label in the link. -/
structure Rfl (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (c : ℕ) (D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))) : Prop where
  lab : ∀ x, Lab Q m true x → Lab Q m true (τ x)
  inv : ∀ x, Lab Q m true x → τ (τ x) = x
  rel : ∀ x y, Lab Q m true x → Lab Q m true y → x ≠ y → Rel Q true x y → Rel Q true (τ x) (τ y)
  psum : ∀ x, Lab Q m true x → pos Q true x ≤ c → pos Q true x + pos Q true (τ x) = c
  near : ∀ x, Lab Q m true x → c < pos Q true x → c < pos Q true (τ x)
  last : ∀ x, Lab Q m true x → c < pos Q true x → pos Q true x = m * hh Q + 1
  axis : ∀ x y, Lab Q m true x → Lab Q m true y → x ≠ y → (c < pos Q true x ∨ 2 * pos Q true x = c) → (c < pos Q true y ∨ 2 * pos Q true y = c) → Rel Q true x y
  Dpif : ∀ h, Face Q m true h → St Q τ h → (∀ y, Lk Q m true h y → pos Q true y ≤ c) → ∀ a ∈ Pif Q m true h, D (nr Q c h) a ∈ Pif Q m true h
  Dvec : ∀ h, Face Q m true h → St Q τ h → (∀ y, Lk Q m true h y → pos Q true y ≤ c) → ∀ l, l ∈ h ∨ Lk Q m true h l → ∀ r,
    bf Q (D (nr Q c h) r) (vec Q m true (τ l)) = 0 ↔ bf Q r (vec Q m true l) = 0
  Dact : ∀ C, Cl Q m true C → St Q τ C → ∀ a ∈ C, (D (nr Q c C) (vec Q m true a) = vec Q m true (τ a) ∨ D (nr Q c C) (vec Q m true a) = -vec Q m true (τ a)) ∧
    (τ a = a → D (nr Q c C) (vec Q m true a) = vec Q m true a)

/-- The distance of a position from the near end of the axis. -/
def dst (c p : ℕ) : ℕ := if c < p then 0 else 1 + min p (c - p)

/-- An order of the labels by distance in which mates are neighbours. -/
structure Od (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (c : ℕ) (ord : (Q.B →₀ ℝ) × ℕ → ℕ) : Prop where
  inj : ∀ x y, Lab Q m true x → Lab Q m true y → ord x = ord y → x = y
  dist : ∀ x y, Lab Q m true x → Lab Q m true y → dst c (pos Q true x) < dst c (pos Q true y) → ord x < ord y
  adj : ∀ x z, Lab Q m true x → Lab Q m true z → z ≠ x → z ≠ τ x → ord x < ord z → ord (τ x) < ord z

/-- A symmetric cluster. -/
def TC (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop := Cl Q m true C ∧ St Q τ C

/-- `C` is the first symmetric cluster over `h`. -/
def Fst (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (ord : (Q.B →₀ ℝ) × ℕ → ℕ) (h C : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop :=
  TC Q m τ C ∧ h ⊆ C ∧ ∀ D, TC Q m τ D → h ⊆ D → D ≠ C → CLt Q ord C D

/-- The walls of `C` outside `h` are the simple roots of `h`. -/
def WC (C h : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop :=
  (∀ l ∈ C, l ∉ h → ∃ β ∈ Pif Q m true h, GW Q m true C l β) ∧ ∀ β ∈ Pif Q m true h, ∃ l ∈ C, l ∉ h ∧ GW Q m true C l β

variable {Q m}

theorem clt_asymm {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {C D : Finset ((Q.B →₀ ℝ) × ℕ)} (h1 : CLt Q ord C D) (h2 : CLt Q ord D C) : False := by
  obtain ⟨a, ha, haD, h⟩ := h1
  obtain ⟨b, hb, hbC, h'⟩ := h2
  exact absurd (h b hb hbC) (not_lt.2 (h' a ha haD).le)

theorem wc_ins {C f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} {β : Q.B →₀ ℝ} (hβ : Wal Q m true f x β) (hx : x ∉ f) (hC : Cl Q m true C) (hf : insert x f ⊆ C)
    (h : WC Q m C (insert x f)) : WC Q m C f := by
  have hxC := hf (Finset.mem_insert_self _ _)
  have hfC := (Finset.subset_insert _ _).trans hf
  constructor
  · intro z hz hzf
    by_cases hzx : z = x
    · subst hzx
      exact ⟨β, hβ.mem, hβ.gw hC.1 hfC hxC⟩
    · obtain ⟨γ, hγ, hg⟩ := h.1 z hz fun h => (Finset.mem_insert.1 h).elim hzx hzf
      exact ⟨γ, ((hβ.pif γ).1 hγ).1, hg⟩
  · intro γ hγ
    by_cases h' : γ = β
    · subst h'
      exact ⟨x, hxC, hx, hβ.gw hC.1 hfC hxC⟩
    · obtain ⟨z, hz, hzf, hg⟩ := h.2 γ ((hβ.pif γ).2 ⟨hγ, h'⟩)
      exact ⟨z, hz, fun h => hzf (Finset.mem_insert_of_mem h), hg⟩

theorem wal_end (hm : 1 ≤ m) {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m d f x)
    (h : (∀ y, Lk Q m d f y → pos Q d x ≤ pos Q d y) ∨ ∀ y, Lk Q m d f y → pos Q d y ≤ pos Q d x) : ∃ β, Wal Q m d f x β := by
  rcases h with h | h
  · exact near_min Q m hm _ d f x hx rfl h
  · exact near_max Q m hm (m * hh Q + 1 - pos Q d x) d f x hx (by have := pos_le Q m hx.lab; omega) h

section Main

variable {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {ord : (Q.B →₀ ℝ) × ℕ → ℕ}

theorem Od.two (hO : Od Q m τ c ord) (hR : Rfl Q m τ c D) : Two Q m true ord (fun x => 2 * pos Q true x ≤ c) := by
  refine ⟨hO.inj, fun x y hx hy h1 h2 h3 => hO.dist x y hx hy ?_, fun x y hx hy h1 h2 h3 => hO.dist y x hy hx ?_, fun x y _ _ h1 h2 => by omega⟩
  · unfold dst
    split_ifs <;> omega
  · have a1 := hR.last x hx
    have a2 := hR.last y hy
    unfold dst
    split_ifs <;> omega

theorem Rfl.ne (hR : Rfl Q m τ c D) {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (hy : Lab Q m true y) (h : x ≠ y) : τ x ≠ τ y := fun he => h (by
  rw [← hR.inv x hx, he, hR.inv y hy])

theorem Rfl.lk (hR : Rfl Q m τ c D) {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hs : St Q τ h) {y : (Q.B →₀ ℝ) × ℕ} (hy : Lk Q m true h y) : Lk Q m true h (τ y) := by
  have hf := hy.face
  refine lk_mk Q m hf (hR.lab y hy.lab) (fun hh => hy.1 (by rw [← hR.inv y hy.lab]; exact hs _ hh)) fun a ha => ?_
  have h1 := hs a ha
  have h2 := hR.rel y (τ a) hy.lab (hf.1 _ h1) (fun he => hy.1 (he ▸ h1)) (hy.rel Q m h1)
  rwa [hR.inv a (hf.1 a ha)] at h2

theorem Rfl.pos' (hR : Rfl Q m τ c D) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (h : pos Q true x ≤ c) : pos Q true (τ x) ≤ c := by
  have := hR.psum x hx h
  omega

/-- near, or fixed. -/
def Sp (Q : CoxFactor) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (c : ℕ) (x : (Q.B →₀ ℝ) × ℕ) : Prop := c < pos Q true x ∨ τ x = x

theorem Rfl.sp_axis (hR : Rfl Q m τ c D) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (h : Sp Q τ c x) : c < pos Q true x ∨ 2 * pos Q true x = c := by
  rcases h with h | h
  · exact Or.inl h
  · by_cases hc : c < pos Q true x
    · exact Or.inl hc
    · have := hR.psum x hx (not_lt.1 hc)
      rw [h] at this
      exact Or.inr (by omega)

theorem Rfl.sp (hR : Rfl Q m τ c D) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (h : Sp Q τ c x) : Sp Q τ c (τ x) := by
  rcases h with h | h
  · exact Or.inl (hR.near x hx h)
  · exact Or.inr (by rw [h, h])

/-- The two ends of the link. -/
theorem Rfl.ends (hR : Rfl Q m τ c D) (hO : Od Q m τ c ord) {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hs : St Q τ h) (hno : ∀ y, Lk Q m true h y → pos Q true y ≤ c)
    {x : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m true h x) (hmin : ∀ y, Lk Q m true h y → ord x ≤ ord y) :
    ((∀ y, Lk Q m true h y → pos Q true x ≤ pos Q true y) ∧ ∀ y, Lk Q m true h y → pos Q true y ≤ pos Q true (τ x)) ∨
    ((∀ y, Lk Q m true h y → pos Q true y ≤ pos Q true x) ∧ ∀ y, Lk Q m true h y → pos Q true (τ x) ≤ pos Q true y) := by
  have hpx := hR.psum x hx.lab (hno x hx)
  rcases (hO.two hR).side hx hmin with ⟨_, h1⟩ | ⟨_, h1⟩
  · refine Or.inl ⟨h1, fun y hy => ?_⟩
    have h2 := h1 _ (hR.lk hs hy)
    have h3 := hR.psum y hy.lab (hno y hy)
    omega
  · refine Or.inr ⟨h1, fun y hy => ?_⟩
    have h2 := h1 _ (hR.lk hs hy)
    have h3 := hR.psum y hy.lab (hno y hy)
    omega

/-- **The step of Lemma 6** at a face without near label in the link. -/
theorem Rfl.node (hm : 1 ≤ m) (hev : Even m) (hR : Rfl Q m τ c D) (hO : Od Q m τ c ord) {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hs : St Q τ h)
    (hno : ∀ y, Lk Q m true h y → pos Q true y ≤ c) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lk Q m true h x) (hmin : ∀ y, Lk Q m true h y → ord x ≤ ord y) :
    (τ x ≠ x ∧ Lk Q m true (insert x h) (τ x) ∧ (∃ β, Wal Q m true h x β) ∧ ∃ β, Wal Q m true (insert x h) (τ x) β) ∨
    ∃ φ β, τ φ = φ ∧ Lk Q m true h φ ∧ Wal Q m true h φ β ∧ ∀ C, TC Q m τ C → h ⊆ C → φ ∈ C := by
  have hf := hx.face
  have hpx := hR.psum x hx.lab (hno x hx)
  obtain ⟨C, hC, hCc, hxC⟩ := P1MK.pure Q m hm _ true _ hx.2 rfl
  have hCl : Cl Q m true C := ⟨hC, hCc⟩
  have hxC' := hxC (Finset.mem_insert_self _ _)
  have hhC := (Finset.subset_insert _ _).trans hxC
  have hhR : h ⊆ C.erase x := fun a ha => Finset.mem_erase.2 ⟨fun he => hx.1 (he ▸ ha), hhC ha⟩
  have hRF := face_sub Q m hC (Finset.erase_subset x C)
  have hRc : (C.erase x).card + 1 = Fintype.card Q.B := by
    rw [Finset.card_erase_of_mem hxC', ← hCc]
    have := Finset.card_pos.2 ⟨x, hxC'⟩
    omega
  obtain ⟨Z, hZ, hZc⟩ := ridge Q m hm hRF hRc
  -- the first label is not far
  have hfar : 2 * pos Q true x ≠ c := by
    intro hfar
    have hall : ∀ y, Lk Q m true h y → 2 * pos Q true y = c := by
      intro y hy
      by_contra hne
      have h1 := hno y hy
      have h2 := hO.dist y x hy.lab hx.lab (by unfold dst; split_ifs <;> omega)
      have := hmin y hy
      omega
    obtain ⟨z, hz, z', hz', hzz⟩ := Finset.one_lt_card.1 (show 1 < Z.card by omega)
    have h1 := (hZ z).1 hz
    have h2 := (hZ z').1 hz'
    have h3 := hR.axis z' z h2.lab h1.lab hzz.symm (Or.inr (hall z' (lk_sub Q m hhR h2))) (Or.inr (hall z (lk_sub Q m hhR h1)))
    have h4 := lk_insert Q m h1 h2 hzz.symm h3
    have h5 := face_card Q m h4.2
    rw [Finset.card_insert_of_notMem h4.1, Finset.card_insert_of_notMem h1.1] at h5
    omega
  have hτx : τ x ≠ x := fun he => hfar (by rw [he] at hpx; omega)
  have hx' := hR.lk hs hx
  have hends := hR.ends hO hs hno hx hmin
  obtain ⟨β, hβ⟩ := wal_end hm hx (by tauto)
  obtain ⟨γ, hγ⟩ := wal_end hm hx' (by tauto)
  have hDm := hR.Dpif h hf hs hno β hβ.mem
  have hDx := (hR.Dvec h hf hs hno x (Or.inr hx) β).not.2 hβ.ne
  have hDγ : D (nr Q c h) β = γ := by
    by_contra hne
    exact hDx ((pif_pos Q m ((hγ.pif _).2 ⟨hDm, hne⟩)).2 _ (Finset.mem_insert_self _ _))
  by_cases hb : D (nr Q c h) β = β
  · -- the wall is fixed: a fixed label
    right
    have hγβ : γ = β := hDγ.symm.trans hb
    rw [hγβ] at hγ
    have hiso : Isol Q m true h β := by
      refine isol_mk Q m hβ.mem ?_
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact alt Q m hm hx hx' h1 h2 hβ hγ
      · exact alt Q m hm hx' hx h2 h1 hγ hβ
    have hR1 : ∀ a ∈ C.erase x, a ∉ h → Lk Q m true h a ∧ bf Q β (vec Q m true a) = 0 := by
      intro a ha hah
      obtain ⟨hax, haC⟩ := Finset.mem_erase.1 ha
      have h1 := lk_of_mem Q m hC hhC haC hah
      exact ⟨h1, (hβ.rel a h1 hax).1 (hC.2 x hxC' a haC hax.symm)⟩
    have hZ' : ∀ y, y ∈ Z ↔ Lk Q m true h y ∧ bf Q β (vec Q m true y) ≠ 0 := by
      intro y
      rw [hZ]
      constructor
      · intro hy
        have h1 := lk_sub Q m hhR hy
        refine ⟨h1, fun h0 => ?_⟩
        have hyx : y ≠ x := fun he => hβ.ne (he ▸ h0)
        have hyC : y ∉ C := fun h' => hy.1 (Finset.mem_erase.2 ⟨hyx, h'⟩)
        have h2 : Face Q m true (insert y C) := by
          refine face_insert Q m hC hy.lab fun a ha hay => ?_
          by_cases hax : a = x
          · subst hax
            exact rel_symm Q ((hβ.rel y h1 hyx).2 h0)
          · exact hy.rel Q m (Finset.mem_erase.2 ⟨hax, ha⟩)
        have := face_card Q m h2
        rw [Finset.card_insert_of_notMem hyC] at this
        omega
      · rintro ⟨hy, h0⟩
        refine lk_mk Q m hRF hy.lab (fun h' => h0 (hR1 y h' hy.1).2) fun a ha => ?_
        by_cases hah : a ∈ h
        · exact hy.rel Q m hah
        · obtain ⟨h1, h2⟩ := hR1 a ha hah
          exact (isol_lab Q m hm _ true h β y hiso hy rfl h0).2 a h1 (fun he => h0 (he ▸ h2)) h2
    have hτZ : ∀ y ∈ Z, τ y ∈ Z := by
      intro y hy
      obtain ⟨h1, h2⟩ := (hZ' y).1 hy
      refine (hZ' _).2 ⟨hR.lk hs h1, ?_⟩
      have := (hR.Dvec h hf hs hno y (Or.inr h1) β).not.2 h2
      rwa [hb] at this
    obtain ⟨φ, hφZ, hφ⟩ : ∃ φ ∈ Z, τ φ = φ := by
      by_contra hn
      push Not at hn
      have h1 : ∑ y ∈ Z, (1 : ZMod 2) = 0 := Finset.sum_involution (fun y _ => τ y) (fun _ _ => by decide) (fun y hy _ => hn y hy) (fun y hy => hτZ y hy)
        (fun y hy => hR.inv y ((hZ' y).1 hy).1.lab)
      rw [Finset.sum_const, hZc, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
      obtain ⟨t, rfl⟩ := hev
      omega
    obtain ⟨hφ1, hφ2⟩ := (hZ' φ).1 hφZ
    have hcomp := isol_lab Q m hm _ true h β φ hiso hφ1 rfl hφ2
    refine ⟨φ, β, hφ, hφ1, ⟨hβ.mem, hφ2, fun y hy hyφ => ⟨fun h1 => ?_, fun h0 => hcomp.2 y hy hyφ h0⟩, ?_⟩, ?_⟩
    · by_contra h0
      exact isol_not_rel Q m hm hiso hφ1 hy hyφ.symm hφ2 h0 h1
    · -- the simple system over `h + φ`
      have hperp : ∀ a ∈ Pif Q m true h, a ≠ β → bf Q a (vec Q m true φ) = 0 := by
        intro a ha hab
        have h1 := pif_pos Q m ha
        refine hcomp.1 a h1.1.1 h1.2 ?_
        rcases hiso.2.2 a h1.1.1 h1.2 with h2 | h2 | h2
        · exact (hab h2).elim
        · exact (not_both Q (pif_pos Q m hβ.mem).1 (by rw [← h2]; exact h1.1)).elim
        · exact h2
      refine pif_insert Q m hm hφ1 (bf Q β (vec Q m true φ)) hφ2 (fun a ha => ?_) hβ.mem hφ2
      rw [bf_smul]
      by_cases hab : a = β
      · rw [hab]
        exact mul_self_nonneg _
      · rw [hperp a ha hab, mul_zero]
    · intro C' hC' hhC'
      -- some label of `C'` is not orthogonal to `β`
      obtain ⟨z, hz, hz0⟩ : ∃ z ∈ C', bf Q β (vec Q m true z) ≠ 0 := by
        by_contra hn
        push Not at hn
        exact root_ne_zero Q.cs hiso.1 (perp_full Q m hC'.1.1 hC'.1.2 hn)
      have hzh : z ∉ h := fun h' => hz0 (hiso.2.1 z h')
      have hzL := lk_of_mem Q m hC'.1.1 hhC' hz hzh
      have hz' := hC'.2 z hz
      have hz0' : bf Q β (vec Q m true (τ z)) ≠ 0 := by
        have := (hR.Dvec h hf hs hno z (Or.inr hzL) β).not.2 hz0
        rwa [hb] at this
      have hzf : τ z = z := by
        by_contra hne
        exact isol_not_rel Q m hm hiso (hR.lk hs hzL) hzL hne hz0' hz0 (hC'.1.1.2 _ hz' _ hz hne)
      by_cases hzφ : z = φ
      · exact hzφ ▸ hz
      · exact (isol_not_rel Q m hm hiso hzL hφ1 hzφ hz0 hφ2 (hR.axis z φ hzL.lab hφ1.lab hzφ (hR.sp_axis hzL.lab (Or.inr hzf)) (hR.sp_axis hφ1.lab (Or.inr hφ)))).elim
  · -- the wall is not fixed: a pair
    left
    have h1 : Rel Q true (τ x) x := by
      refine (hγ.rel x hx hτx.symm).2 ?_
      rw [← hDγ]
      exact (pif_pos Q m ((hβ.pif _).2 ⟨hDm, hb⟩)).2 x (Finset.mem_insert_self _ _)
    have h2 := lk_insert Q m hx hx' hτx h1
    refine ⟨hτx, h2, ⟨β, hβ⟩, wal_end hm h2 ?_⟩
    rcases hends with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact Or.inr fun y hy => h3 y (lk_sub Q m (Finset.subset_insert _ _) hy)
    · exact Or.inl fun y hy => h3 y (lk_sub Q m (Finset.subset_insert _ _) hy)

theorem fst_step (hO : Od Q m τ c ord) {h h' C : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} (hmin : ∀ y, Lk Q m true h y → ord x ≤ ord y)
    (hx : Lk Q m true h x) (hhh : h ⊆ h') (hxh : x ∈ h') (hD : ∀ E, TC Q m τ E → h ⊆ E → x ∈ E → h' ⊆ E) (hC : Fst Q m τ ord h' C) : Fst Q m τ ord h C := by
  refine ⟨hC.1, hhh.trans hC.2.1, fun E hE hhE hne => ?_⟩
  by_cases hxE : x ∈ E
  · exact hC.2.2 E hE (hD E hE hhE hxE) hne
  · refine ⟨x, hC.2.1 hxh, hxE, fun b hb hbC => ?_⟩
    have hbL := lk_of_mem Q m hE.1.1 hhE hb fun h1 => hbC (hC.2.1 (hhh h1))
    exact lt_of_le_of_ne (hmin b hbL) fun h1 => hxE (hO.inj x b hx.lab hbL.lab h1 ▸ hb)

theorem st_pair (hR : Rfl Q m τ c D) {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hs : St Q τ h) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : St Q τ (insert (τ x) (insert x h)) := by
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · rw [hR.inv x hx]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hs y hy))

/-- **Lemma 6**: the first symmetric cluster over a symmetric face, and its walls. -/
theorem Rfl.exists_fst (hm : 1 ≤ m) (hev : Even m) (hR : Rfl Q m τ c D) (hO : Od Q m τ c ord) (k : ℕ) : ∀ h : Finset ((Q.B →₀ ℝ) × ℕ), Face Q m true h → St Q τ h →
    h.card + k = Fintype.card Q.B → ∃ C, Fst Q m τ ord h C ∧ WC Q m C h := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h hf hs hc
    by_cases hk : k = 0
    · subst hk
      have hCl : Cl Q m true h := ⟨hf, hc⟩
      refine ⟨h, ⟨⟨hCl, hs⟩, subset_rfl, fun E hE hhE hne => (hne (Finset.eq_of_subset_of_card_le hhE (by rw [hE.1.2, hCl.2])).symm).elim⟩,
        fun l hl hn => (hn hl).elim, fun β hβ => ?_⟩
      have h1 := pif_pos Q m hβ
      exact (root_ne_zero Q.cs h1.1.1 (perp_full Q m hf hc h1.2)).elim
    -- the first label of the link
    obtain ⟨C, hC, hCc, hfC⟩ := P1MK.pure Q m hm _ true h hf rfl
    obtain ⟨l, hl, hlf⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hfC, fun h' => by rw [h'] at hc; omega⟩)
    obtain ⟨x, hx, hmin⟩ := exists_first Q m ord ⟨l, lk_of_mem Q m hC hfC hl hlf⟩
    -- a pair `x, τ x`
    have pair (hτx : τ x ≠ x) (h1 : Lk Q m true (insert x h) (τ x)) (h2 : ∃ β, Wal Q m true h x β) (h3 : ∃ β, Wal Q m true (insert x h) (τ x) β) :
        ∃ C, Fst Q m τ ord h C ∧ WC Q m C h := by
      have hcard : (insert (τ x) (insert x h)).card = h.card + 2 := by
        rw [Finset.card_insert_of_notMem h1.1, Finset.card_insert_of_notMem hx.1]
      have hle := face_card Q m h1.2
      obtain ⟨C, hC, hW⟩ := ih (k - 2) (by omega) _ h1.2 (st_pair hR hs hx.lab) (by omega)
      obtain ⟨β, hβ⟩ := h2
      obtain ⟨β', hβ'⟩ := h3
      refine ⟨C, fst_step hO hmin hx ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (fun E hE hhE hxE => Finset.insert_subset (hE.2 x hxE) (Finset.insert_subset hxE hhE)) hC, ?_⟩
      exact wc_ins hβ hx.1 hC.1.1 ((Finset.subset_insert _ _).trans hC.2.1) (wc_ins hβ' h1.1 hC.1.1 hC.2.1 hW)
    by_cases hnr : c < pos Q true x
    · -- a near label
      have hmax {f : Finset ((Q.B →₀ ℝ) × ℕ)} {y} (hy : Lab Q m true y) (hyc : c < pos Q true y) : ∀ z, Lk Q m true f z → pos Q true z ≤ pos Q true y := fun z hz => by
        rw [hR.last y hy hyc]
        exact pos_le Q m hz.lab
      obtain ⟨β, hβ⟩ := wal_end hm hx (Or.inr (hmax hx.lab hnr))
      by_cases hτx : τ x = x
      · have hsx : St Q τ (insert x h) := by
          have := st_pair hR hs hx.lab
          rwa [hτx, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at this
        obtain ⟨C, hC, hW⟩ := ih (k - 1) (by omega) _ hx.2 hsx (by rw [Finset.card_insert_of_notMem hx.1]; omega)
        exact ⟨C, fst_step hO hmin hx (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) (fun E _ hhE hxE => Finset.insert_subset hxE hhE) hC,
          wc_ins hβ hx.1 hC.1.1 hC.2.1 hW⟩
      · have h1 := hR.near x hx.lab hnr
        have hx' := hR.lk hs hx
        have h2 := lk_insert Q m hx hx' hτx (hR.axis _ _ hx'.lab hx.lab hτx (Or.inl h1) (Or.inl hnr))
        exact pair hτx h2 ⟨β, hβ⟩ (wal_end hm h2 (Or.inr (hmax hx'.lab h1)))
    · have hno : ∀ y, Lk Q m true h y → pos Q true y ≤ c := by
        intro y hy
        by_contra! hn
        have := hO.dist y x hy.lab hx.lab (by unfold dst; split_ifs <;> omega)
        have := hmin y hy
        omega
      rcases hR.node hm hev hO hs hno hx hmin with ⟨h1, h2, h3, h4⟩ | ⟨φ, β, hφ, hφL, hβ, hall⟩
      · exact pair h1 h2 h3 h4
      · have hsx : St Q τ (insert φ h) := by
          have := st_pair hR hs hφL.lab
          rwa [hφ, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at this
        obtain ⟨C, hC, hW⟩ := ih (k - 1) (by omega) _ hφL.2 hsx (by rw [Finset.card_insert_of_notMem hφL.1]; omega)
        exact ⟨C, ⟨hC.1, (Finset.subset_insert _ _).trans hC.2.1, fun E hE hhE hne => hC.2.2 E hE (Finset.insert_subset (hall E hE hhE) hhE) hne⟩,
          wc_ins hβ hφL.1 hC.1.1 hC.2.1 hW⟩

/-- The number of fixed labels of a symmetric cluster depends only on its near labels (a trace). -/
theorem Rfl.count (hR : Rfl Q m τ c D) {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : TC Q m τ C) :
    LinearMap.trace ℝ (Q.B →₀ ℝ) (D (nr Q c C)) = ((C.filter fun a => τ a = a).card : ℝ) := by
  have hli : LinearIndependent ℝ (fun a : C => vec Q m true (a : (Q.B →₀ ℝ) × ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    obtain ⟨r, _, h1, h2⟩ := wall Q m hC.1.1 a.2
    have h3 : bf Q r (∑ i : C, g i • vec Q m true (i : (Q.B →₀ ℝ) × ℕ)) = 0 := by rw [hg]; simp [bf]
    rw [bf_comm, bf_sum, Finset.sum_eq_single a] at h3
    · rw [smul_bf, bf_comm] at h3
      exact (mul_eq_zero.1 h3).resolve_right h2
    · intro b _ hb
      rw [smul_bf, bf_comm, h1 b b.2 (fun h => hb (Subtype.ext h)), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
    rw [Fintype.card_coe, hC.1.2, Module.finrank_finsupp_self]
  let b := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb (a : C) : b a = vec Q m true (a : (Q.B →₀ ℝ) × ℕ) := Module.Basis.mk_apply _ _ a
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  have hdiag (a : C) : Matrix.diag (LinearMap.toMatrix b b (D (nr Q c C))) a = if τ a = a then (1 : ℝ) else 0 := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
    obtain ⟨h1, h2⟩ := hR.Dact C hC.1 hC.2 a a.2
    split_ifs with h
    · rw [h2 h, ← hb, Module.Basis.repr_self, Finsupp.single_eq_same]
    · have hne : (⟨τ a, hC.2 a a.2⟩ : C) ≠ a := fun he => h (congrArg Subtype.val he)
      have h4 : vec Q m true (τ a) = b ⟨τ a, hC.2 a a.2⟩ := (hb ⟨τ a, hC.2 a a.2⟩).symm
      rcases h1 with h1 | h1
      · rw [h1, h4, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hne]
      · rw [h1, h4, map_neg, Module.Basis.repr_self, Finsupp.neg_apply, Finsupp.single_eq_of_ne' hne, neg_zero]
  rw [Finset.sum_congr rfl fun a _ => hdiag a, Finset.sum_coe_sort C (fun a => if τ a = a then (1 : ℝ) else 0), Finset.sum_boole]

/-- **Step 1 of Lemma 7**: near labels and fixed labels of the link are in the first symmetric cluster. -/
theorem Rfl.sp_mem (hm : 1 ≤ m) (hev : Even m) (hR : Rfl Q m τ c D) (hO : Od Q m τ c ord) {h C : Finset ((Q.B →₀ ℝ) × ℕ)} (hs : St Q τ h) (hC : Fst Q m τ ord h C)
    {ν : (Q.B →₀ ℝ) × ℕ} (hν : Lk Q m true h ν) (hsp : Sp Q τ c ν) : ν ∈ C := by
  -- a symmetric cluster that contains `h`, the near and fixed labels of `C`, and `ν`
  have big {ν} (hν : Lk Q m true h ν) (hsp : Sp Q τ c ν) (hνC : ν ∉ C) : ∃ C', TC Q m τ C' ∧ h ⊆ C' ∧ C.filter (Sp Q τ c) ⊆ C' ∧ ν ∈ C' := by
    have hAC : h ∪ C.filter (Sp Q τ c) ⊆ C := Finset.union_subset hC.2.1 (Finset.filter_subset _ _)
    have hA := face_sub Q m hC.1.1.1 hAC
    have add {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true f) {y} (hy : Lk Q m true h y) (hsy : Sp Q τ c y) (hyf : y ∉ f)
        (hall : ∀ a ∈ f, a ∈ h ∨ Sp Q τ c a) : Lk Q m true f y := by
      refine lk_mk Q m hf hy.lab hyf fun a ha => ?_
      rcases hall a ha with h1 | h1
      · exact hy.rel Q m h1
      · exact hR.axis y a hy.lab (hf.1 a ha) (fun he => hyf (he ▸ ha)) (hR.sp_axis hy.lab hsy) (hR.sp_axis (hf.1 a ha) h1)
    have hall : ∀ a ∈ h ∪ C.filter (Sp Q τ c), a ∈ h ∨ Sp Q τ c a := fun a ha =>
      (Finset.mem_union.1 ha).imp id fun h' => (Finset.mem_filter.1 h').2
    have h1 := add hA hν hsp (fun h' => hνC (hAC h')) hall
    have hStA : St Q τ (h ∪ C.filter (Sp Q τ c)) := by
      intro a ha
      rcases Finset.mem_union.1 ha with h' | h'
      · exact Finset.mem_union_left _ (hs a h')
      · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h'
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hC.1.2 a h2, hR.sp (hC.1.1.1.1 a h2) h3⟩)
    have hF : Face Q m true (insert (τ ν) (insert ν (h ∪ C.filter (Sp Q τ c)))) := by
      by_cases hτ : τ ν = ν
      · rw [hτ, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact h1.2
      · refine (add h1.2 (hR.lk hs hν) (hR.sp hν.lab hsp) (fun h' => ?_) fun a ha => ?_).2
        · rcases Finset.mem_insert.1 h' with h' | h'
          · exact hτ h'
          · exact hνC (by rw [← hR.inv ν hν.lab]; exact hC.1.2 _ (hAC h'))
        · rcases Finset.mem_insert.1 ha with rfl | ha
          · exact Or.inr hsp
          · exact hall a ha
    obtain ⟨C', hC', _⟩ := hR.exists_fst hm hev hO (Fintype.card Q.B - (insert (τ ν) (insert ν (h ∪ C.filter (Sp Q τ c)))).card) _ hF (st_pair hR hStA hν.lab) (by
      have := face_card Q m hF
      omega)
    refine ⟨C', hC'.1, fun a ha => ?_, fun a ha => ?_, ?_⟩
    · exact hC'.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)))
    · exact hC'.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)))
    · exact hC'.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  -- near labels
  have nrm {ν} (hν : Lk Q m true h ν) (hn : c < pos Q true ν) : ν ∈ C := by
    by_contra hνC
    obtain ⟨C', hC', hhC', hA, hν'⟩ := big hν (Or.inl hn) hνC
    obtain ⟨a, ha, haC', hab⟩ := hC.2.2 C' hC' hhC' fun he => hνC (he ▸ hν')
    have h1 := hab ν hν' hνC
    have hac : c < pos Q true a := by
      by_contra hac
      have := hO.dist ν a hν.lab (hC.1.1.1.1 a ha) (by unfold dst; split_ifs <;> omega)
      omega
    exact haC' (hA (Finset.mem_filter.2 ⟨ha, Or.inl hac⟩))
  by_contra hνC
  rcases hsp with hn | hfix
  · exact hνC (nrm hν hn)
  obtain ⟨C', hC', hhC', hA, hν'⟩ := big hν (Or.inr hfix) hνC
  have hnr : nr Q c C = nr Q c C' := by
    ext a
    simp only [nr, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hA (Finset.mem_filter.2 ⟨h1, Or.inl h2⟩), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_cases hah : a ∈ h
      · exact hC.2.1 hah
      · exact nrm (lk_of_mem Q m hC'.1.1 hhC' h1 hah) h2
  have h1 := hR.count hC.1
  have h2 := hR.count hC'
  rw [hnr, h2] at h1
  have h3 : insert ν (C.filter fun a => τ a = a) ⊆ C'.filter fun a => τ a = a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact Finset.mem_filter.2 ⟨hν', hfix⟩
    · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨hA (Finset.mem_filter.2 ⟨h4, Or.inr h5⟩), h5⟩
  have h4 := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem fun h' => hνC (Finset.mem_filter.1 h').1] at h4
  have h5 : (C'.filter fun a => τ a = a).card = (C.filter fun a => τ a = a).card := by exact_mod_cast h1
  omega

/-- **Lemma 7**: a symmetric cluster that is first over `C - o` for each orbit `o` in `C - h` is first over `h`. -/
theorem Rfl.first_of_loc (hm : 1 ≤ m) (hev : Even m) (hR : Rfl Q m τ c D) (hO : Od Q m τ c ord) (k : ℕ) : ∀ C h : Finset ((Q.B →₀ ℝ) × ℕ), TC Q m τ C → h ⊆ C → St Q τ h →
    (C \ h).card = k → (∀ o ∈ C, o ∉ h → Fst Q m τ ord ((C.erase o).erase (τ o)) C) → Fst Q m τ ord h C := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro C h hC hhC hs hk hloc
    have hf := face_sub Q m hC.1.1 hhC
    by_cases hsp : ∃ ν, Lk Q m true h ν ∧ Sp Q τ c ν ∧ ν ∈ C
    · obtain ⟨ν, hν, hνs, hνC⟩ := hsp
      obtain ⟨E, hE, _⟩ := hR.exists_fst hm hev hO (Fintype.card Q.B - h.card) h hf hs (by have := face_card Q m hf; omega)
      have hνE := hR.sp_mem hm hev hO hs hE hν hνs
      have hsub {X : Finset ((Q.B →₀ ℝ) × ℕ)} (hX : TC Q m τ X) (h1 : h ⊆ X) (h2 : ν ∈ X) : insert (τ ν) (insert ν h) ⊆ X :=
        Finset.insert_subset (hX.2 ν h2) (Finset.insert_subset h2 h1)
      have hF := ih (C \ insert (τ ν) (insert ν h)).card (by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset_sdiff subset_rfl ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)), fun he => ?_⟩)
        have h1 : ν ∈ C \ h := Finset.mem_sdiff.2 ⟨hνC, hν.1⟩
        rw [← he] at h1
        exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) C _ hC (hsub hC hhC hνC) (st_pair hR hs hν.lab) rfl
        fun o ho hoh => hloc o ho fun h' => hoh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h'))
      by_cases hEC : E = C
      · exact hEC ▸ hE
      · exact (clt_asymm (hE.2.2 C hC hhC (Ne.symm hEC)) (hF.2.2 E hE.1 (hsub hE.1 hE.2.1 hνE) hEC)).elim
    · push Not at hsp
      have hnsp : ∀ l ∈ C, l ∉ h → ¬ Sp Q τ c l := fun l hl hlh hl' => hsp l (lk_of_mem Q m hC.1.1 hhC hl hlh) hl' hl
      have hun : ∀ l ∈ C, l ∉ h → ∀ z, Lk Q m true (C.erase l) z → ord l ≤ ord z := by
        intro l hl hlh z hz
        have hlL := hC.1.1.1 l hl
        have hns := hnsp l hl hlh
        have hF := hloc l hl hlh
        set g := (C.erase l).erase (τ l) with hg
        have hgC : g ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hgs : St Q τ g := by
          intro a ha
          obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
          obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
          have haL := hC.1.1.1 a h4
          refine Finset.mem_erase.2 ⟨hR.ne haL hlL h3, Finset.mem_erase.2 ⟨fun h' => h1 (by rw [← h', hR.inv a haL]), hC.2 a h4⟩⟩
        have hgf := face_sub Q m hC.1.1 hgC
        have hout {a} (ha : a ∈ C) (hag : a ∉ g) : a = l ∨ a = τ l := by
          by_contra hn
          push Not at hn
          exact hag (Finset.mem_erase.2 ⟨hn.2, Finset.mem_erase.2 ⟨hn.1, ha⟩⟩)
        have hnol {a} (ha : a ∈ C) (hag : a ∉ g) : ¬ Sp Q τ c a := by
          intro h'
          rcases hout ha hag with rfl | rfl
          · exact hns h'
          · have := hR.sp (hR.lab l hlL) h'
            rw [hR.inv l hlL] at this
            exact hns this
        have hlg : Lk Q m true g l := lk_of_mem Q m hC.1.1 hgC hl fun h' => (Finset.mem_erase.1 (Finset.mem_erase.1 h').2).1 rfl
        have hno : ∀ y, Lk Q m true g y → pos Q true y ≤ c := by
          intro y hy
          by_contra! hn
          exact hnol (hR.sp_mem hm hev hO hgs hF hy (Or.inl hn)) hy.1 (Or.inl hn)
        obtain ⟨x, hx, hmin⟩ := exists_first Q m ord ⟨l, hlg⟩
        have hxC : x ∈ C := by
          rcases hR.node hm hev hO hgs hno hx hmin with ⟨h1, h2, _, _⟩ | ⟨φ, β, hφ, hφL, _, hall⟩
          · by_contra hxC
            obtain ⟨C', hC', _⟩ := hR.exists_fst hm hev hO (Fintype.card Q.B - (insert (τ x) (insert x g)).card) _ h2.2 (st_pair hR hgs hx.lab) (by
              have := face_card Q m h2.2
              omega)
            have hxC' := hC'.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have hgC' : g ⊆ C' := fun a ha => hC'.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
            obtain ⟨a, ha, haC', hab⟩ := hF.2.2 C' hC'.1 hgC' fun he => hxC (he ▸ hxC')
            have h3 := hab x hxC' hxC
            have h4 := hmin a (lk_of_mem Q m hC.1.1 hgC ha fun h' => haC' (hgC' h'))
            omega
          · exact (hnol (hall C hC hgC) hφL.1 (Or.inr hφ)).elim
        have hzg := lk_sub Q m (Finset.erase_subset (τ l) (C.erase l)) hz
        have hxz := hmin z hzg
        rcases hout hxC hx.1 with h1 | h1
        · exact h1 ▸ hxz
        · by_cases hzl : z = l
          · rw [hzl]
          have hzτ : z ≠ τ l := fun h' => hz.1 (Finset.mem_erase.2 ⟨hzl, h' ▸ hC.2 l hl⟩)
          have h2 : ord (τ l) < ord z := lt_of_le_of_ne (h1 ▸ hxz) fun h' => hzτ (hO.inj _ _ (hR.lab l hlL) hz.lab h').symm
          have h3 := hO.adj (τ l) z (hR.lab l hlL) hz.lab hzτ (by rw [hR.inv l hlL]; exact hzl) h2
          rw [hR.inv l hlL] at h3
          exact h3.le
      have := ((hO.two hR).first hm _ C h hC.1 hhC rfl hun).2
      exact ⟨hC, hhC, fun E hE hhE hne => this E hE.1 hhE hne⟩

theorem fst_uniq {h C C' : Finset ((Q.B →₀ ℝ) × ℕ)} (h1 : Fst Q m τ ord h C) (h2 : Fst Q m τ ord h C') : C = C' := by
  by_contra hne
  exact clt_asymm (h1.2.2 C' h2.1 h2.2.1 (Ne.symm hne)) (h2.2.2 C h1.1 h1.2.1 hne)

end Main

end Sym

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Ord

open Classical

variable {Q : CoxFactor} {m : ℕ} {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}

theorem dst_mate (hR : Rfl Q m τ c D) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : dst c (P1MK.pos Q true (τ x)) = dst c (P1MK.pos Q true x) := by
  by_cases h : c < P1MK.pos Q true x
  · have := hR.near x hx h
    unfold dst
    rw [ite_eq_left h, ite_eq_left this]
  · have h1 := hR.psum x hx (not_lt.1 h)
    unfold dst
    rw [ite_eq_right h, ite_eq_right (by omega)]
    omega

/-- An order by distance exists. -/
theorem Rfl.exists_od (hm : 1 ≤ m) (hR : Rfl Q m τ c D) : ∃ ord, Od Q m τ c ord := by
  let L := (FUSS.labelsM Q.cs m).image (code Q m)
  have hL {x} (hx : Lab Q m true x) : x ∈ L := by
    have h := icode_cod Q m hx
    have h' := cod_code Q m h
    exact Finset.mem_image.2 ⟨_, (mem_labels Q m hm).2 (by rw [h']; exact h), h'⟩
  let e := L.equivFin
  let idx (x : (Q.B →₀ ℝ) × ℕ) : ℕ := if h : x ∈ L then (e ⟨x, h⟩ : ℕ) else 0
  have hidx {x y} (hx : Lab Q m true x) (hy : Lab Q m true y) (h : idx x = idx y) : x = y := by
    simp only [idx, hL hx, hL hy, dite_true] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  let N := L.card
  have hN {x} (hx : Lab Q m true x) : idx x < N := by
    simp only [idx, hL hx, dite_true]
    exact (e ⟨x, hL hx⟩).2
  let K (x : (Q.B →₀ ℝ) × ℕ) : ℕ := dst c (P1MK.pos Q true x) * N + min (idx x) (idx (τ x))
  have hK {x y} (hx : Lab Q m true x) (hy : Lab Q m true y) (h : dst c (P1MK.pos Q true x) < dst c (P1MK.pos Q true y)) : K x < K y := by
    have h1 := hN hx
    have h2 : (dst c (P1MK.pos Q true x) + 1) * N ≤ dst c (P1MK.pos Q true y) * N := Nat.mul_le_mul_right _ h
    have h3 := min_le_left (idx x) (idx (τ x))
    simp only [K]
    rw [_root_.add_mul, one_mul] at h2
    omega
  have hKτ {x} (hx : Lab Q m true x) : K (τ x) = K x := by
    simp only [K]
    rw [dst_mate hR hx, hR.inv x hx, min_comm]
  have hKeq {x y} (hx : Lab Q m true x) (hy : Lab Q m true y) (h : K x = K y) : min (idx x) (idx (τ x)) = min (idx y) (idx (τ y)) := by
    rcases lt_trichotomy (dst c (P1MK.pos Q true x)) (dst c (P1MK.pos Q true y)) with h1 | h1 | h1
    · have := hK hx hy h1; omega
    · simp only [K] at h
      rw [h1] at h
      omega
    · have := hK hy hx h1; omega
  let bit (x : (Q.B →₀ ℝ) × ℕ) : ℕ := if idx x ≤ idx (τ x) then 0 else 1
  have hbit (x) : bit x ≤ 1 := by simp only [bit]; split_ifs <;> omega
  refine ⟨fun x => 2 * K x + bit x, fun x y hx hy h => ?_, fun x y hx hy h => ?_, fun x z hx hz h1 h2 h => ?_⟩
  · have b1 := hbit x
    have b2 := hbit y
    have h1 : K x = K y := by omega
    have h2 : bit x = bit y := by omega
    have h3 := hKeq hx hy h1
    simp only [bit] at h2
    split_ifs at h2 with h4 h5 h5
    · exact hidx hx hy (by omega)
    · exact hR.inv x hx ▸ hR.inv y hy ▸ congrArg τ (hidx (hR.lab x hx) (hR.lab y hy) (by omega))
  · have b1 := hbit x
    have := hK hx hy h
    omega
  · have b1 := hbit (τ x)
    have b2 := hbit z
    have h3 := hKτ hx
    have h4 : K x ≠ K z := by
      intro h'
      have h5 := hKeq hx hz h'
      rcases min_choice (idx x) (idx (τ x)) with h6 | h6 <;> rcases min_choice (idx z) (idx (τ z)) with h7 | h7 <;> rw [h6, h7] at h5
      · exact h1 (hidx hx hz h5).symm
      · exact h2 (by rw [hidx hx (hR.lab z hz) h5, hR.inv z hz])
      · exact h2 (hidx (hR.lab x hx) hz h5).symm
      · exact h1 (by rw [← hR.inv z hz, ← hidx (hR.lab x hx) (hR.lab z hz) h5, hR.inv x hx])
    omega

end Ord

section S

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-! ## Slices from the two ends -/

theorem slc_one {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : slc Q d b = 1) : P1MK.Fst Q d b := by
  by_contra hf
  have h1 := slc_ord Q hb hf
  have h2 := (slc_spec Q (ord_pos Q hb hf) (!d)).1
  omega

/-- The slices of a root in the two frames. -/
theorem slc_rev (N : ℕ) : ∀ (d : Bool) (b : Q.B →₀ ℝ), IsPosRoot Q b → slc Q d b = N → slc Q d b + slc Q (!d) b = hh Q + 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d b hb hN
    by_cases hf : P1MK.Fst Q d b
    · obtain ⟨j, hj, rfl⟩ := hf
      rw [slc_fst Q hj, slc_snd Q (d := !d) (ne_iff.1 hj)]
      omega
    · have h1 := slc_ord Q hb hf
      have hb' := ord_pos Q hb hf
      have h2 := ih _ (by omega) (!d) _ hb' rfl
      rw [Bool.not_not] at h2
      have h3 := slc_ord Q (d := d) hb' (ord_not Q hb)
      rw [col_col] at h3
      omega

theorem slc_top {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : slc Q d b = hh Q) : ∃ i, Q.chi.colour i = d ∧ b = simpleRoot i := by
  have h1 := slc_rev Q _ d b hb rfl
  obtain ⟨i, hi, he⟩ := slc_one Q (d := !d) hb (by omega)
  exact ⟨i, by simpa using hi, he⟩

/-- `b` is a simple root of the second class of the frame `true`. -/
def Snd (b : Q.B →₀ ℝ) : Prop := ∃ i, Q.chi.colour i = true ∧ b = simpleRoot i

theorem snd_iff {b : Q.B →₀ ℝ} : Snd Q b ↔ P1MK.Fst Q false b := by
  unfold Snd P1MK.Fst
  simp

theorem slc_col {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ¬ Snd Q b) : slc Q true (col Q true b) + slc Q true b = hh Q := by
  have h1 := slc_ord Q (d := false) hb (fun h' => h ((snd_iff Q).2 h'))
  have h2 := slc_rev Q _ true b hb rfl
  simp only [Bool.not_false, Bool.not_true] at h1 h2
  omega

theorem E_swap (d : Bool) (a b : Q.B →₀ ℝ) : E Q (!d) a b = E Q d b a := by
  have h := L_col Q (!d) b
  rw [Bool.not_not] at h
  unfold E
  rw [← h, L_symm, bf_col]

theorem E_colcol (a b : Q.B →₀ ℝ) : E Q true (col Q true a) (col Q true b) = E Q true b a := by
  have h := E_col Q false a b
  rw [Bool.not_false] at h
  rw [h]
  exact E_swap Q true a b

theorem E_snd_right {i : Q.B} (hi : Q.chi.colour i = true) (b : Q.B →₀ ℝ) : E Q true b (simpleRoot i) = -(col Q true b i) / 2 := by
  have h1 := E_add Q true b (simpleRoot i)
  rw [E_second Q hi] at h1
  rw [col_coord Q hi]
  linarith

/-! ## The reflection `S` on the coded labels -/

/-- The label part of `S` in the frame `true`: `α_i^c ↦ α_i^{m-c}` for `i` of the second class (`α_i^0 = -α_i`), `-α_j` fixed for `j` of the first class, and
`b^c ↦ (c_K b)^{m+1-c}` for the other labels. -/
noncomputable def tS (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
  if x.2 = m + 1 then x else if Snd Q x.1 then (x.1, m - x.2) else (col Q true x.1, m + 1 - x.2)

/-- The three kinds of labels in the frame `true`. -/
theorem lab3 {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) :
    (∃ i c, Q.chi.colour i = true ∧ c ≤ m ∧ x = (simpleRoot i, c)) ∨ (∃ j, Q.chi.colour j ≠ true ∧ x = (simpleRoot j, m + 1)) ∨
    ∃ b c, IsPosRoot Q b ∧ ¬ Snd Q b ∧ 1 ≤ c ∧ c ≤ m ∧ x = (b, c) := by
  obtain ⟨a, k⟩ := x
  rcases h with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, j, hj, h⟩ <;> dsimp only at *
  · by_cases hf : Snd Q a
    · obtain ⟨i, hi, rfl⟩ := hf
      exact Or.inl ⟨i, k, hi, h2, rfl⟩
    · exact Or.inr (Or.inr ⟨a, k, h, hf, h1, h2, rfl⟩)
  · subst h0 h
    exact Or.inl ⟨i, 0, hi, Nat.zero_le _, rfl⟩
  · subst h0 h
    exact Or.inr (Or.inl ⟨j, hj, rfl⟩)

theorem tS_snd {i : Q.B} (hi : Q.chi.colour i = true) {c : ℕ} (hc : c ≤ m) : tS Q m (simpleRoot i, c) = (simpleRoot i, m - c) := by
  unfold tS
  rw [ite_eq_right (by dsimp only; omega), ite_eq_left ⟨i, hi, rfl⟩]

theorem tS_last (b : Q.B →₀ ℝ) : tS Q m (b, m + 1) = (b, m + 1) := by
  unfold tS
  rw [ite_eq_left rfl]

theorem tS_ord {b : Q.B →₀ ℝ} (hb : ¬ Snd Q b) {c : ℕ} (hc : c ≤ m) : tS Q m (b, c) = (col Q true b, m + 1 - c) := by
  unfold tS
  rw [ite_eq_right (by dsimp only; omega), ite_eq_right hb]

theorem col_ord {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ¬ Snd Q b) : IsPosRoot Q (col Q true b) ∧ ¬ Snd Q (col Q true b) := by
  have hf : ¬ P1MK.Fst Q false b := fun h' => h ((snd_iff Q).2 h')
  have h1 := ord_pos Q (d := false) hb hf
  have h2 := ord_not Q (d := false) hb
  rw [Bool.not_false] at h1 h2
  exact ⟨h1, fun h' => h2 ((snd_iff Q).1 h')⟩

theorem snd_lab {i : Q.B} (hi : Q.chi.colour i = true) {c : ℕ} (hc : c ≤ m) : Lab Q m true (simpleRoot i, c) := by
  by_cases h : c = 0
  · subst h
    exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
  · exact Or.inl ⟨simple_pos Q i, by dsimp only; omega, hc⟩

theorem fst_lab {j : Q.B} (hj : Q.chi.colour j ≠ true) : Lab Q m true (simpleRoot j, m + 1) := Or.inr (Or.inr ⟨rfl, j, hj, rfl⟩)

theorem tS_lab {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) : Lab Q m true (tS Q m x) := by
  rcases lab3 Q m h with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [tS_snd Q m hi hc]
    exact snd_lab Q m hi (by omega)
  · rw [tS_last]; exact h
  · rw [tS_ord Q m hf h2]
    exact Or.inl ⟨(col_ord Q hb hf).1, by dsimp only; omega, by dsimp only; omega⟩

theorem tS_inv {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) : tS Q m (tS Q m x) = x := by
  rcases lab3 Q m h with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [tS_snd Q m hi hc, tS_snd Q m hi (by omega), Nat.sub_sub_self hc]
  · rw [tS_last, tS_last]
  · rw [tS_ord Q m hf h2, tS_ord Q m (col_ord Q hb hf).2 (by omega), col_col]
    exact Prod.ext rfl (by dsimp only; omega)

theorem tS_pos (hm : 1 ≤ m) {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) (hp : P1MK.pos Q true x ≤ m * hh Q) : P1MK.pos Q true x + P1MK.pos Q true (tS Q m x) = m * hh Q := by
  have hsnd {i : Q.B} (hi : Q.chi.colour i = true) (c : ℕ) : P1MK.pos Q true (simpleRoot i, c) = c * hh Q := by
    unfold P1MK.pos
    by_cases hc : c = 0
    · rw [ite_eq_left (by exact hc), hc, zero_mul]
    · rw [ite_eq_right (by exact hc), slc_snd Q hi]
      obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
      dsimp only
      rw [Nat.add_sub_cancel]
      ring
  rcases lab3 Q m h with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [tS_snd Q m hi hc, hsnd hi, hsnd hi, ← _root_.add_mul]
    congr 1
    omega
  · have := pos_last Q m h rfl
    omega
  · rw [tS_ord Q m hf h2]
    have h3 := slc_col Q hb hf
    unfold P1MK.pos
    rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega)]
    dsimp only
    obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, m = t + 1 + s := ⟨m - (t + 1), by omega⟩
    have e1 : t + 1 - 1 = t := by omega
    have e2 : t + 1 + s + 1 - (t + 1) - 1 = s := by omega
    rw [e1, e2, _root_.add_mul, _root_.add_mul]
    omega

theorem pos_near (x : (Q.B →₀ ℝ) × ℕ) (h : Lab Q m true x) (hp : m * hh Q < P1MK.pos Q true x) : ∃ j, Q.chi.colour j ≠ true ∧ x = (simpleRoot j, m + 1) := by
  rcases lab3 Q m h with ⟨i, c, hi, hc, rfl⟩ | h | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · exact absurd (pos_mid Q m h hc) (not_le.2 hp)
  · exact h
  · exact absurd (pos_mid Q m h h2) (not_le.2 hp)

/-- The labels in the far position `m h / 2`. -/
theorem pos_far (hev : Even m) (hm : 1 ≤ m) {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) (hp : 2 * P1MK.pos Q true x = m * hh Q) :
    ∃ i, Q.chi.colour i = true ∧ x = (simpleRoot i, m / 2) := by
  obtain ⟨k, hk⟩ := hev
  have hh0 := hh_pos Q
  have hp' : P1MK.pos Q true x = k * hh Q := by
    have : m * hh Q = 2 * (k * hh Q) := by rw [hk]; ring
    omega
  have hx0 : x.2 ≠ 0 := fun h0 => by
    have := (pos_zero Q m h).2 h0
    have : 1 ≤ k * hh Q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hpos := lab_pos Q m h
  obtain ⟨h1, h2, _⟩ := slc_spec Q hpos true
  unfold P1MK.pos at hp'
  rw [ite_eq_right hx0] at hp'
  -- `slc + (c - 1) h = k h`
  obtain ⟨t, ht⟩ : ∃ t, x.2 = t + 1 := ⟨x.2 - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel] at hp'
  have h3 : t + 1 = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h4 | h4
    · have := Nat.mul_le_mul_right (hh Q) (show t + 2 ≤ k by omega)
      have e : (t + 2) * hh Q = t * hh Q + 2 * hh Q := by ring
      omega
    · have := Nat.mul_le_mul_right (hh Q) (show k ≤ t by omega)
      omega
  have h4 : slc Q true x.1 = hh Q := by
    rw [← h3, _root_.add_mul, one_mul] at hp'
    omega
  obtain ⟨i, hi, he⟩ := slc_top Q hpos h4
  exact ⟨i, hi, Prod.ext he (by rw [ht, h3, hk]; dsimp only; omega)⟩

theorem E_simple {i j : Q.B} (hij : i ≠ j) (h : Q.chi.colour i = true) : E Q true (simpleRoot i) (simpleRoot j) = 0 := by
  rw [E_second Q h, simple_ne Q hij.symm, zero_div]

/-- The labels near and far are pairwise compatible. -/
theorem axis_rel (hev : Even m) (hm : 1 ≤ m) {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (hy : Lab Q m true y) (hne : x ≠ y)
    (h1 : m * hh Q < P1MK.pos Q true x ∨ 2 * P1MK.pos Q true x = m * hh Q) (h2 : m * hh Q < P1MK.pos Q true y ∨ 2 * P1MK.pos Q true y = m * hh Q) : Rel Q true x y := by
  have kj {i j : Q.B} (hi : Q.chi.colour i = true) (hj : Q.chi.colour j ≠ true) : Rel Q true (simpleRoot i, m / 2) (simpleRoot j, m + 1) := by
    refine ⟨fun _ => E_simple Q (fun h => hj (h ▸ hi)) hi, fun h => ?_, fun h => ?_⟩ <;> dsimp only at h <;> omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨j, hj, rfl⟩ := pos_near Q m x hx h1
    obtain ⟨j', hj', rfl⟩ := pos_near Q m y hy h2
    exact (rel_last Q m hj hy hne.symm).2 (simple_ne Q fun h => hne (by rw [h]))
  · obtain ⟨j, hj, rfl⟩ := pos_near Q m x hx h1
    obtain ⟨i, hi, rfl⟩ := pos_far Q m hev hm hy h2
    exact rel_symm Q (kj hi hj)
  · obtain ⟨i, hi, rfl⟩ := pos_far Q m hev hm hx h1
    obtain ⟨j, hj, rfl⟩ := pos_near Q m y hy h2
    exact kj hi hj
  · obtain ⟨i, hi, rfl⟩ := pos_far Q m hev hm hx h1
    obtain ⟨i', hi', rfl⟩ := pos_far Q m hev hm hy h2
    have hii : i ≠ i' := fun h => hne (by rw [h])
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => ⟨(E_simple Q hii hi).ge, (E_simple Q hii.symm hi').ge⟩⟩

/-- `S` keeps compatibility. -/
theorem tS_rel {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (hy : Lab Q m true y) (hne : x ≠ y) (h : Rel Q true x y) : Rel Q true (tS Q m x) (tS Q m y) := by
  -- second class against the others
  have ko {i : Q.B} {c : ℕ} {b : Q.B →₀ ℝ} {c' : ℕ} (hi : Q.chi.colour i = true) (hc : c ≤ m) (hb : IsPosRoot Q b) (hf : ¬ Snd Q b) (h1 : 1 ≤ c') (h2 : c' ≤ m)
      (h : Rel Q true (simpleRoot i, c) (b, c')) : Rel Q true (simpleRoot i, m - c) (col Q true b, m + 1 - c') := by
    obtain ⟨r1, r2, r3⟩ := h
    dsimp only at r1 r2 r3
    rw [E_second Q hi] at r1 r3
    rw [E_snd_right Q hi] at r2 r3
    have p1 := hb.2 i
    have p2 := (col_ord Q hb hf).1.2 i
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> dsimp only at h ⊢
    · rw [E_second Q hi]
      rcases Nat.lt_or_ge c' c with h3 | h3
      · linarith [r2 h3]
      · linarith [(r3 (by omega)).2]
    · rw [E_snd_right Q hi, col_col]
      linarith [r1 (by omega)]
    · rw [E_second Q hi, E_snd_right Q hi, col_col]
      have := r1 (by omega)
      constructor <;> linarith
  have kj {i j : Q.B} {c : ℕ} (hi : Q.chi.colour i = true) (hj : Q.chi.colour j ≠ true) (hc : c ≤ m) : Rel Q true (simpleRoot i, c) (simpleRoot j, m + 1) := by
    refine ⟨fun _ => E_simple Q (fun h => hj (h ▸ hi)) hi, fun h => ?_, fun h => ?_⟩ <;> dsimp only at h <;> omega
  have oj {j : Q.B} {b : Q.B →₀ ℝ} {c : ℕ} (hj : Q.chi.colour j ≠ true) (hb : IsPosRoot Q b) (hf : ¬ Snd Q b) (h1 : 1 ≤ c) (h2 : c ≤ m)
      (h : Rel Q true (b, c) (simpleRoot j, m + 1)) : Rel Q true (col Q true b, m + 1 - c) (simpleRoot j, m + 1) := by
    have r1 := h.1 (by dsimp only; omega)
    dsimp only at r1
    rw [E_first Q hj] at r1
    refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩ <;> dsimp only at *
    · rw [E_first Q hj, col_other Q hj]
      exact r1
    · omega
    · omega
  rcases lab3 Q m hx with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩ <;>
    rcases lab3 Q m hy with ⟨i', c', hi', hc', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨b', c', hb', hf', h1', h2', rfl⟩
  · rw [tS_snd Q m hi hc, tS_snd Q m hi' hc']
    by_cases hii : i = i'
    · subst hii
      exfalso
      have e : E Q true (simpleRoot i) (simpleRoot i) = 1 / 2 := by rw [E_second Q hi, simple_self]
      obtain ⟨r1, r2, _⟩ := h
      dsimp only at r1 r2
      rw [e] at r1 r2
      rcases lt_trichotomy c c' with h3 | h3 | h3
      · linarith [r1 h3]
      · exact hne (by rw [h3])
      · linarith [r2 h3]
    · exact ⟨fun _ => E_simple Q hii hi, fun _ => E_simple Q (Ne.symm hii) hi', fun _ => ⟨(E_simple Q hii hi).ge, (E_simple Q (Ne.symm hii) hi').ge⟩⟩
  · rw [tS_snd Q m hi hc, tS_last]
    exact kj hi hj' (by omega)
  · rw [tS_snd Q m hi hc, tS_ord Q m hf' h2']
    exact ko hi hc hb' hf' h1' h2' h
  · rw [tS_last, tS_snd Q m hi' hc']
    exact rel_symm Q (kj hi' hj (by omega))
  · rw [tS_last, tS_last]
    exact h
  · rw [tS_last, tS_ord Q m hf' h2']
    exact rel_symm Q (oj hj hb' hf' h1' h2' (rel_symm Q h))
  · rw [tS_ord Q m hf h2, tS_snd Q m hi' hc']
    exact rel_symm Q (ko hi' hc' hb hf h1 h2 (rel_symm Q h))
  · rw [tS_ord Q m hf h2, tS_last]
    exact oj hj' hb hf h1 h2 h
  · rw [tS_ord Q m hf h2, tS_ord Q m hf' h2']
    obtain ⟨r1, r2, r3⟩ := h
    dsimp only at r1 r2 r3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> dsimp only at h ⊢ <;> simp only [E_colcol]
    · exact r2 (by omega)
    · exact r1 (by omega)
    · exact (r3 (by omega)).symm

/-! ## The linear part -/

/-- The first class without the near labels in `N`. -/
noncomputable def JP (N : Finset ((Q.B →₀ ℝ) × ℕ)) : Finset Q.B := Finset.univ.filter fun j => Q.chi.colour j = false ∧ (simpleRoot j, m + 1) ∉ N

theorem jp_comm (N : Finset ((Q.B →₀ ℝ) × ℕ)) : (↑(JP Q m N) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
  fun i hi j hj _ => Q.chi.comm i j ((Finset.mem_filter.1 hi).2.1.trans (Finset.mem_filter.1 hj).2.1.symm)

/-- `c_{J - P}`. -/
noncomputable def wS (N : Finset ((Q.B →₀ ℝ) × ℕ)) : Q.G := (JP Q m N).noncommProd Q.cs.simple (jp_comm Q m N)

theorem wS_act (N : Finset ((Q.B →₀ ℝ) × ℕ)) (x : Q.B →₀ ℝ) : grp Q (wS Q m N) x = x - ∑ i ∈ JP Q m N, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
  U09b2Aux.colour_sum Q false (JP Q m N) (fun i hi => (Finset.mem_filter.1 hi).2.1) (jp_comm Q m N) x

theorem wS_fix (N : Finset ((Q.B →₀ ℝ) × ℕ)) (y : Q.B →₀ ℝ) (h : ∀ i ∈ JP Q m N, y i = 0) : grp Q (wS Q m N) (L Q true y) = L Q true y := by
  rw [wS_act, Finset.sum_eq_zero, sub_zero]
  intro i hi
  rw [bf_comm, L_pair, ite_eq_right (by rw [(Finset.mem_filter.1 hi).2.1]; simp), h i hi]
  simp

theorem wS_full (N : Finset ((Q.B →₀ ℝ) × ℕ)) (b : Q.B →₀ ℝ) (hb : ∀ j, (simpleRoot j, m + 1) ∈ N → Q.chi.colour j = false → b j = 0) :
    grp Q (wS Q m N) (L Q true b) = -L Q true (col Q true b) := by
  have h1 := L_col Q false b
  rw [Bool.not_false] at h1
  have h2 : L Q false b = -L Q true b := by
    have := L_not Q true b
    rwa [Bool.not_true] at this
  rw [h1, h2, map_neg, neg_neg, wS_act]
  have hc : col Q false (L Q true b) = L Q true b - ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = false), (2 * bf Q (L Q true b) (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q false _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
  rw [hc]
  congr 1
  apply Finset.sum_subset
  · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩
  · intro i hi hiI
    have hid := (Finset.mem_filter.1 hi).2
    have hif : (simpleRoot i, m + 1) ∈ N := by
      by_contra hn
      exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn⟩)
    rw [bf_comm, L_pair, ite_eq_right (by rw [hid]; simp), hb i hif hid]
    simp

theorem wS_invol (N : Finset ((Q.B →₀ ℝ) × ℕ)) (x : Q.B →₀ ℝ) : grp Q (wS Q m N) (grp Q (wS Q m N) x) = x := by
  have flip (j : Q.B) (hj : j ∈ JP Q m N) : bf Q (grp Q (wS Q m N) x) (simpleRoot j) = -bf Q x (simpleRoot j) := by
    rw [wS_act, sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm Q _ (∑ i ∈ _, _), bf_sum, Finset.sum_eq_single j]
    · rw [smul_bf, show bf Q (simpleRoot j) (simpleRoot j) = 1 from geometricForm_simpleRoot_self _]
      ring
    · intro i hi hij
      rw [smul_bf, show bf Q (simpleRoot i) (simpleRoot j) = 0 from
        geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij ((Finset.mem_filter.1 hi).2.1.trans (Finset.mem_filter.1 hj).2.1.symm), mul_zero]
    · exact fun h => (h hj).elim
  rw [wS_act Q m N (grp Q (wS Q m N) x), Finset.sum_congr rfl (fun j hj => by rw [flip j hj]), wS_act]
  simp

/-- The vectors of a label and of its mate: signs. -/
theorem tS_vec (hm : 1 ≤ m) {N : Finset ((Q.B →₀ ℝ) × ℕ)} {l : (Q.B →₀ ℝ) × ℕ} (hl : Lab Q m true l) (hN : ∀ a ∈ N, Lab Q m true a)
    (h : ∀ a ∈ N, a ≠ l → Rel Q true l a) (hnr : l.2 = m + 1 → l ∈ N) :
    (l.2 = m + 1 ∨ Snd Q l.1 → grp Q (wS Q m N) (vec Q m true l) = vec Q m true l) ∧
    (¬ (l.2 = m + 1 ∨ Snd Q l.1) → grp Q (wS Q m N) (vec Q m true l) = -vec Q m true (tS Q m l)) := by
  have hz (b : Q.B →₀ ℝ) (c : ℕ) (hlb : l = (b, c)) (hc : c ≤ m) : ∀ j, (simpleRoot j, m + 1) ∈ N → Q.chi.colour j = false → b j = 0 := by
    intro j hj hjd
    have hjd' : Q.chi.colour j ≠ true := by rw [hjd]; simp
    have hne : (simpleRoot j, m + 1) ≠ l := fun he => by rw [hlb] at he; have := congrArg Prod.snd he; dsimp only at this; omega
    have h1 := (rel_last Q m hjd' hl hne.symm).1 (rel_symm Q (h _ hj hne))
    rwa [hlb] at h1
  rcases lab3 Q m hl with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · have hfix := wS_fix Q m N (simpleRoot i) fun k hk => simple_ne Q fun he => by
      have := (Finset.mem_filter.1 hk).2.1
      rw [← he, hi] at this
      simp at this
    refine ⟨fun _ => ?_, fun h => (h (Or.inr ⟨i, hi, rfl⟩)).elim⟩
    unfold vec
    split_ifs
    · exact hfix
    · rw [map_neg, hfix]
  · have hfix := wS_fix Q m N (simpleRoot j) fun k hk => simple_ne Q fun he => by
      have := (Finset.mem_filter.1 hk).2.2
      rw [← he] at this
      exact this (hnr rfl)
    refine ⟨fun _ => ?_, fun h => (h (Or.inl rfl)).elim⟩
    unfold vec
    split_ifs
    · exact hfix
    · rw [map_neg, hfix]
  · refine ⟨fun h => (h.elim (fun h => by dsimp only at h; omega) hf).elim, fun _ => ?_⟩
    rw [tS_ord Q m hf h2]
    unfold vec
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by dsimp only; omega)]
    exact wS_full Q m N b (hz b c rfl h2)

theorem tS_vec' (hm : 1 ≤ m) {N : Finset ((Q.B →₀ ℝ) × ℕ)} {l : (Q.B →₀ ℝ) × ℕ} (hl : Lab Q m true l) (hN : ∀ a ∈ N, Lab Q m true a)
    (h : ∀ a ∈ N, a ≠ l → Rel Q true l a) (hnr : l.2 = m + 1 → l ∈ N) :
    grp Q (wS Q m N) (vec Q m true l) = vec Q m true (tS Q m l) ∨ grp Q (wS Q m N) (vec Q m true l) = -vec Q m true (tS Q m l) := by
  obtain ⟨h1, h2⟩ := tS_vec Q m hm hl hN h hnr
  by_cases hF : l.2 = m + 1 ∨ Snd Q l.1
  · rw [h1 hF]
    rcases lab3 Q m hl with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · rw [tS_snd Q m hi hc]
      unfold vec
      dsimp only
      split_ifs <;> simp
    · rw [tS_last]; exact Or.inl rfl
    · exact (hF.elim (fun h => by dsimp only at h; omega) hf).elim
  · exact Or.inr (h2 hF)

/-- **`S` is a reflection datum**, for even `m`. -/
theorem rfl_S (hm : 1 ≤ m) (hev : Even m) : Rfl Q m (tS Q m) (m * hh Q) (fun N => grp Q (wS Q m N)) := by
  -- the hypotheses of `tS_vec'` for a face and its link
  have good {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hno : ∀ y, Lk Q m true h y → P1MK.pos Q true y ≤ m * hh Q) {l} (hl : l ∈ h ∨ Lk Q m true h l) :
      Lab Q m true l ∧ (∀ a ∈ nr Q (m * hh Q) h, Lab Q m true a) ∧ (∀ a ∈ nr Q (m * hh Q) h, a ≠ l → Rel Q true l a) ∧ (l.2 = m + 1 → l ∈ nr Q (m * hh Q) h) := by
    have hll : Lab Q m true l := hl.elim (fun h' => hf.1 l h') (fun h' => h'.lab)
    refine ⟨hll, fun a ha => hf.1 a (Finset.mem_filter.1 ha).1, fun a ha hne => ?_, fun h2 => ?_⟩
    · rcases hl with hl | hl
      · exact hf.2 l hl a (Finset.mem_filter.1 ha).1 hne.symm
      · exact hl.rel Q m (Finset.mem_filter.1 ha).1
    · have h3 := pos_last Q m hll h2
      rcases hl with hl | hl
      · exact Finset.mem_filter.2 ⟨hl, by omega⟩
      · have := hno l hl
        omega
  have hvec {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hno : ∀ y, Lk Q m true h y → P1MK.pos Q true y ≤ m * hh Q) {l} (hl : l ∈ h ∨ Lk Q m true h l)
      (r : Q.B →₀ ℝ) : bf Q (grp Q (wS Q m (nr Q (m * hh Q) h)) r) (vec Q m true (tS Q m l)) = 0 ↔ bf Q r (vec Q m true l) = 0 := by
    obtain ⟨g1, g2, g3, g4⟩ := good hf hno hl
    rcases tS_vec' Q m hm g1 g2 g3 g4 with h1 | h1
    · rw [← h1, bf_grp]
    · rw [show vec Q m true (tS Q m l) = -grp Q (wS Q m (nr Q (m * hh Q) h)) (vec Q m true l) by rw [h1, neg_neg], bf_neg, bf_grp, neg_eq_zero]
  refine ⟨fun x hx => tS_lab Q m hx, fun x hx => tS_inv Q m hx, fun x y hx hy hne h => tS_rel Q m hx hy hne h, fun x hx hp => tS_pos Q m hm hx hp, ?_, ?_,
    fun x y hx hy hne h1 h2 => axis_rel Q m hev hm hx hy hne h1 h2, ?_, fun h hf _ hno l hl r => hvec hf hno hl r, ?_⟩
  · intro x hx hp
    obtain ⟨j, hj, rfl⟩ := pos_near Q m x hx hp
    rwa [tS_last]
  · intro x hx hp
    obtain ⟨j, hj, rfl⟩ := pos_near Q m x hx hp
    exact pos_last Q m hx rfl
  · intro h hf hs hno a ha
    set w := wS Q m (nr Q (m * hh Q) h) with hw
    have fwd {r : Q.B →₀ ℝ} (h1 : IsPosRoot Q r) (h2 : ∀ y ∈ h, bf Q r (vec Q m true y) = 0) : IsPosRoot Q (grp Q w r) ∧ ∀ y ∈ h, bf Q (grp Q w r) (vec Q m true y) = 0 := by
      refine ⟨⟨root_grp Q w h1.1, ?_⟩, fun y hy => ?_⟩
      · by_contra hneg
        obtain ⟨j, hj, he⟩ := U09b2Aux.product_cross Q false (JP Q m (nr Q (m * hh Q) h)) (fun i hi => (Finset.mem_filter.1 hi).2.1) (jp_comm Q m _) r h1 hneg
        obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hj).2
        have hj' : Q.chi.colour j ≠ true := by rw [h3]; simp
        have hjl := fst_lab Q m hj'
        have hjh : (simpleRoot j, m + 1) ∉ h := fun h' => h4 (Finset.mem_filter.2 ⟨h', by rw [pos_last Q m hjl rfl]; omega⟩)
        have hlk : Lk Q m true h (simpleRoot j, m + 1) := by
          refine lk_mk Q m hf hjl hjh fun y hy => (rel_last Q m hj' (hf.1 y hy) (fun h' => hjh (h' ▸ hy))).2 ?_
          rw [← fst_vec Q m hj', ← he]
          exact h2 y hy
        have := hno _ hlk
        rw [pos_last Q m hjl rfl] at this
        omega
      · have h3 := (hvec hf hno (Or.inl (hs y hy)) r).2 (h2 _ (hs y hy))
        rwa [tS_inv Q m (hf.1 y hy)] at h3
    have hiff (r : Q.B →₀ ℝ) : r ∈ {r | IsPosRoot Q r ∧ ∀ y ∈ h, bf Q r (vec Q m true y) = 0} ↔
        grp Q w r ∈ {r | IsPosRoot Q r ∧ ∀ y ∈ h, bf Q r (vec Q m true y) = 0} := by
      refine ⟨fun h1 => fwd h1.1 h1.2, fun h1 => ?_⟩
      have := fwd h1.1 h1.2
      rwa [wS_invol] at this
    rw [mem_pif] at ha ⊢
    refine ⟨(hiff a).1 ha.1, fun h' => ha.2 ?_⟩
    have := smp_map Q w (wS_invol Q m _) (fun r => by rw [hiff (grp Q w r), wS_invol]) h'
    rwa [wS_invol] at this
  · intro C hC hs a ha
    have hno : ∀ y, Lk Q m true C y → P1MK.pos Q true y ≤ m * hh Q := by
      intro y hy
      have := face_card Q m hy.2
      rw [Finset.card_insert_of_notMem hy.1, hC.2] at this
      omega
    obtain ⟨g1, g2, g3, g4⟩ := good hC.1 hno (Or.inl ha)
    refine ⟨tS_vec' Q m hm g1 g2 g3 g4, fun hfix => ?_⟩
    refine (tS_vec Q m hm g1 g2 g3 g4).1 ?_
    by_contra hF
    rcases lab3 Q m g1 with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · exact hF (Or.inr ⟨i, hi, rfl⟩)
    · exact hF (Or.inl rfl)
    · rw [tS_ord Q m hf h2] at hfix
      have := congrArg Prod.snd hfix
      dsimp only at this
      obtain ⟨t, rfl⟩ := hev
      omega

end S

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Place

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The data of a reflection on points: `(a, y) ↦ (τ a, ε_a y)`. The sign `s` is `1` for `S` and `-1` for `T`; the linear part is `s` times an element of `W`. -/
structure Pl (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (c : ℕ) (D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)))
    (s : ℝ) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G) : Prop where
  ss : s * s = 1
  ee : ∀ x, Lab Q m true x → ε x * ε x = 1
  et : ∀ x, Lab Q m true x → ε (τ x) = ε x
  lin : ∀ N, D N = s • grp Q (dg N)
  sgn : ∀ C, TC Q m τ C → ∀ a ∈ C, D (nr Q c C) (vec Q m true a) = (s * ε a) • vec Q m true (τ a)
  fix : ∀ C, TC Q m τ C → ∀ a ∈ C, τ a = a → s * ε a = 1
  perm : ∀ C, TC Q m τ C → ∀ h ⊆ C, St Q τ h → (∀ y, Lk Q m true h y → c < P1MK.pos Q true y → y ∈ C) → ∀ a ∈ Pif Q m true h, D (nr Q c C) a ∈ Pif Q m true h

/-- `S` on points: `-1` on the labels `b^c`, `1` on the near labels and on `α_i^c`, `0 < c < m`, and `-1` on `α_i^0`, `α_i^m`. -/
noncomputable def eS (x : (Q.B →₀ ℝ) × ℕ) : ℝ := if x.2 = m + 1 ∨ (Snd Q x.1 ∧ x.2 ≠ 0 ∧ x.2 ≠ m) then 1 else -1

theorem pl_S (hm : 1 ≤ m) (hev : Even m) : Pl Q m (tS Q m) (m * hh Q) (fun N => grp Q (wS Q m N)) 1 (eS Q m) (wS Q m) := by
  have hR := rfl_S Q m hm hev
  have hge {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : TC Q m (tS Q m) C) {a} (ha : a ∈ C) : Lab Q m true a ∧ (∀ b ∈ nr Q (m * hh Q) C, Lab Q m true b) ∧
      (∀ b ∈ nr Q (m * hh Q) C, b ≠ a → Rel Q true a b) ∧ (a.2 = m + 1 → a ∈ nr Q (m * hh Q) C) := by
    refine ⟨hC.1.1.1 a ha, fun b hb => hC.1.1.1 b (Finset.mem_filter.1 hb).1, fun b hb hne => hC.1.1.2 a ha b (Finset.mem_filter.1 hb).1 hne.symm, fun h2 => ?_⟩
    exact Finset.mem_filter.2 ⟨ha, by rw [pos_last Q m (hC.1.1.1 a ha) h2]; omega⟩
  -- the labels `α_i^c` of a symmetric cluster are far
  have hfar {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : TC Q m (tS Q m) C) {i : Q.B} {c : ℕ} (hi : Q.chi.colour i = true) (hc : c ≤ m) (ha : (simpleRoot i, c) ∈ C) : 2 * c = m := by
    have h1 := hC.2 _ ha
    rw [tS_snd Q m hi hc] at h1
    by_contra hne
    have hne' : (simpleRoot i, c) ≠ ((simpleRoot i, m - c) : (Q.B →₀ ℝ) × ℕ) := fun h => by
      have := congrArg Prod.snd h
      dsimp only at this
      omega
    obtain ⟨r1, r2, _⟩ := hC.1.1.2 _ ha _ h1 hne'
    dsimp only at r1 r2
    rw [E_second Q hi, simple_self] at r1 r2
    rcases Nat.lt_or_ge c (m - c) with h | h
    · have := r1 h; norm_num at this
    · have := r2 (by omega); norm_num at this
  refine ⟨by norm_num, fun x _ => by unfold eS; split_ifs <;> norm_num, fun x hx => ?_, fun N => (one_smul _ _).symm, fun C hC a ha => ?_, fun C hC a ha h => ?_, ?_⟩
  · rcases lab3 Q m hx with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · rw [tS_snd Q m hi hc]
      unfold eS
      have hs : Snd Q (simpleRoot i) := ⟨i, hi, rfl⟩
      dsimp only
      by_cases h1 : c = 0 ∨ c = m
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_left (Or.inr ⟨hs, by omega, by omega⟩), ite_eq_left (Or.inr ⟨hs, by omega, by omega⟩)]
    · rw [tS_last]
    · rw [tS_ord Q m hf h2]
      unfold eS
      dsimp only
      rw [ite_eq_right (by rintro (h | ⟨h, _⟩); · omega
                           · exact (col_ord Q hb hf).2 h), ite_eq_right (by rintro (h | ⟨h, _⟩); · omega
                                                                            · exact hf h)]
  · obtain ⟨g1, g2, g3, g4⟩ := hge hC ha
    have hv := tS_vec Q m hm g1 g2 g3 g4
    rcases lab3 Q m g1 with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · have h2 := hfar hC hi hc ha
      rw [hv.1 (Or.inr ⟨i, hi, rfl⟩), tS_snd Q m hi hc, show m - c = c by omega]
      unfold eS
      rw [ite_eq_left (Or.inr ⟨⟨i, hi, rfl⟩, by dsimp only; omega, by dsimp only; omega⟩)]
      simp
    · rw [hv.1 (Or.inl rfl), tS_last]
      unfold eS
      rw [ite_eq_left (Or.inl rfl)]
      simp
    · have hn : ¬ ((b, c).2 = m + 1 ∨ Snd Q (b, c).1) := fun h => h.elim (fun h => by dsimp only at h; omega) hf
      rw [hv.2 hn]
      unfold eS
      rw [ite_eq_right (by rintro (h | ⟨h, _⟩); · exact hn (Or.inl h)
                           · exact hf h)]
      simp
  · obtain ⟨g1, g2, g3, g4⟩ := hge hC ha
    rcases lab3 Q m g1 with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · have h2 := hfar hC hi hc ha
      unfold eS
      rw [ite_eq_left (Or.inr ⟨⟨i, hi, rfl⟩, by dsimp only; omega, by dsimp only; omega⟩)]
      norm_num
    · unfold eS
      rw [ite_eq_left (Or.inl rfl)]
      norm_num
    · rw [tS_ord Q m hf h2] at h
      have := congrArg Prod.snd h
      dsimp only at this
      obtain ⟨t, rfl⟩ := hev
      omega
  · intro C hC h hhC hs hnear a ha
    set w := wS Q m (nr Q (m * hh Q) C) with hw
    have hvec {l} (hl : l ∈ C) (r : Q.B →₀ ℝ) : bf Q (grp Q w r) (vec Q m true (tS Q m l)) = 0 ↔ bf Q r (vec Q m true l) = 0 := by
      obtain ⟨g1, g2, g3, g4⟩ := hge hC hl
      rcases tS_vec' Q m hm g1 g2 g3 g4 with h1 | h1
      · rw [← h1, bf_grp]
      · rw [show vec Q m true (tS Q m l) = -grp Q w (vec Q m true l) by rw [h1, neg_neg], bf_neg, bf_grp, neg_eq_zero]
    have hf := face_sub Q m hC.1.1 hhC
    have fwd {r : Q.B →₀ ℝ} (h1 : IsPosRoot Q r) (h2 : ∀ y ∈ h, bf Q r (vec Q m true y) = 0) : IsPosRoot Q (grp Q w r) ∧ ∀ y ∈ h, bf Q (grp Q w r) (vec Q m true y) = 0 := by
      refine ⟨⟨root_grp Q w h1.1, ?_⟩, fun y hy => ?_⟩
      · by_contra hneg
        obtain ⟨j, hj, he⟩ := U09b2Aux.product_cross Q false (JP Q m (nr Q (m * hh Q) C)) (fun i hi => (Finset.mem_filter.1 hi).2.1) (jp_comm Q m _) r h1 hneg
        obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hj).2
        have hj' : Q.chi.colour j ≠ true := by rw [h3]; simp
        have hjl := fst_lab Q m hj'
        have hjp : m * hh Q < P1MK.pos Q true (simpleRoot j, m + 1) := by rw [pos_last Q m hjl rfl]; omega
        have hjC : (simpleRoot j, m + 1) ∉ C := fun h' => h4 (Finset.mem_filter.2 ⟨h', hjp⟩)
        refine hjC (hnear _ (lk_mk Q m hf hjl (fun h' => hjC (hhC h')) fun y hy => (rel_last Q m hj' (hf.1 y hy) (fun h' => hjC (hhC (h' ▸ hy)))).2 ?_) hjp)
        rw [← fst_vec Q m hj', ← he]
        exact h2 y hy
      · have h3 := (hvec (hhC (hs y hy)) r).2 (h2 _ (hs y hy))
        rwa [tS_inv Q m (hf.1 y hy)] at h3
    have hiff (r : Q.B →₀ ℝ) : r ∈ {r | IsPosRoot Q r ∧ ∀ y ∈ h, bf Q r (vec Q m true y) = 0} ↔
        grp Q w r ∈ {r | IsPosRoot Q r ∧ ∀ y ∈ h, bf Q r (vec Q m true y) = 0} := by
      refine ⟨fun h1 => fwd h1.1 h1.2, fun h1 => ?_⟩
      have := fwd h1.1 h1.2
      rwa [wS_invol] at this
    rw [mem_pif] at ha ⊢
    refine ⟨(hiff a).1 ha.1, fun h' => ha.2 ?_⟩
    have := smp_map Q w (wS_invol Q m _) (fun r => by rw [hiff (grp Q w r), wS_invol]) h'
    rwa [wS_invol] at this

/-! ## The flat, the element `w`, the generic vector -/

/-- The flat of a set of roots. -/
noncomputable def Fl (A : Set (Q.B →₀ ℝ)) : Submodule ℝ (Q.B →₀ ℝ) where
  carrier := {v | ∀ r ∈ A, bf Q r v = 0}
  add_mem' := fun {a b} ha hb r hr => by rw [bf_add, ha r hr, hb r hr, _root_.add_zero]
  zero_mem' := fun r _ => by simp [bf]
  smul_mem' := fun c v hv r hr => by rw [bf_smul, hv r hr, mul_zero]

/-- The part of the flat with `s w y = y`. -/
noncomputable def Yp (A : Set (Q.B →₀ ℝ)) (s : ℝ) (w : Q.G) : Submodule ℝ (Q.B →₀ ℝ) := Fl Q A ⊓ LinearMap.ker (s • grp Q w - LinearMap.id)

theorem mem_yp {A : Set (Q.B →₀ ℝ)} {s : ℝ} {w : Q.G} {v : Q.B →₀ ℝ} : v ∈ Yp Q A s w ↔ (∀ r ∈ A, bf Q r v = 0) ∧ s • grp Q w v = v := by
  unfold Yp
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The setting: `A` a set of roots, `w` in `W` with `w Y ⊆ Y` and `w² = 1` on `Y`; `y₁` generic in `Yp`, and `x₀ y₁` dominant. -/
structure Ctx (A : Set (Q.B →₀ ℝ)) (s : ℝ) (w x0 : Q.G) (y1 : Q.B →₀ ℝ) : Prop where
  rts : A ⊆ roots Q.cs
  wY : ∀ v ∈ Fl Q A, grp Q w v ∈ Fl Q A
  w2 : ∀ v ∈ Fl Q A, grp Q w (grp Q w v) = v
  y1m : y1 ∈ Yp Q A s w
  gen : ∀ r ∈ roots Q.cs, bf Q r y1 = 0 → ∀ y ∈ Yp Q A s w, bf Q r y = 0
  dom : ∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q x0 y1)

theorem exists_dom (v : Q.B →₀ ℝ) : ∃ x : Q.G, ∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q x v) := by
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Q.G => bf Q (v0 Q) (grp Q x v)
  refine ⟨x, fun i => ?_⟩
  by_contra! hn
  have h1 := hx (rootRefl Q.cs (simpleRoot i) * x)
  have h2 : grp Q (rootRefl Q.cs (simpleRoot i) * x) v = grp Q x v - (2 * bf Q (simpleRoot i) (grp Q x v)) • simpleRoot i := by
    rw [grp_mul]
    exact F44.Vert.rootRefl_apply Q.cs (simpleRoot_mem_roots Q.cs i) (grp Q x v)
  have h4 := v0_pos Q (simple_pos Q i)
  rw [h2, sub_eq_add_neg, bf_add, bf_neg, bf_smul, bf_comm Q (v0 Q) (simpleRoot i)] at h1
  nlinarith

/-- The setting exists. -/
theorem exists_ctx {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) (s : ℝ) (w : Q.G) (h1 : ∀ v ∈ Fl Q A, grp Q w v ∈ Fl Q A)
    (h2 : ∀ v ∈ Fl Q A, grp Q w (grp Q w v) = v) : ∃ x0 y1, Ctx Q A s w x0 y1 := by
  have hfs : (roots Q.cs).Finite := Set.Finite.subset (Set.finite_range fun p : Q.G × Q.B => grp Q p.1 (simpleRoot p.2)) (by
    rintro r ⟨u, i, he⟩
    exact ⟨(u, i), he⟩)
  have hfin : Finite {r : Q.B →₀ ℝ // r ∈ roots Q.cs ∧ ∃ y ∈ Yp Q A s w, bf Q r y ≠ 0} :=
    (hfs.subset (t := {r | r ∈ roots Q.cs ∧ ∃ y ∈ Yp Q A s w, bf Q r y ≠ 0}) fun r hr => hr.1).to_subtype
  obtain ⟨y1, hy1, hg⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (Yp Q A s w)
    (fun r : {r : Q.B →₀ ℝ // r ∈ roots Q.cs ∧ ∃ y ∈ Yp Q A s w, bf Q r y ≠ 0} => F16.CoxeterMatrix.geometricForm Q.M r.1) fun r => r.2.2
  obtain ⟨x0, hx0⟩ := exists_dom Q y1
  refine ⟨x0, y1, hA, h1, h2, hy1, fun r hr h0 y hy => ?_, hx0⟩
  by_contra hne
  exact hg ⟨r, hr, y, hy, hne⟩ h0

/-! ## Placed faces -/

variable {Q m}
variable {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G}
  {A : Set (Q.B →₀ ℝ)} {w x0 : Q.G} {y1 : Q.B →₀ ℝ}

/-- `[h, z]` is a stable placed face in the flat. -/
structure PF (m : ℕ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (A : Set (Q.B →₀ ℝ)) (w : Q.G) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Prop where
  face : Face Q m true h
  st : St Q τ h
  inY : ∀ a ∈ h, grp Q z (vec Q m true a) ∈ Fl Q A
  sta : ∀ a ∈ h, ε a • grp Q w (grp Q z (vec Q m true a)) = grp Q z (vec Q m true (τ a))

/-- `z` is the base of `[h, z]`: `x₀ z` keeps the positive roots of `h` positive. -/
def Bs (m : ℕ) (x0 : Q.G) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Prop :=
  ∀ r, IsPosRoot Q r → (∀ a ∈ h, bf Q r (vec Q m true a) = 0) → IsPosRoot Q (grp Q (x0 * z) r)

theorem bf_inv (z : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q z⁻¹ x) y = bf Q x (grp Q z y) := by
  rw [← bf_grp Q z, ← grp_mul, mul_inv_cancel, U09b3Aux.one_apply]

theorem grp_inv (z : Q.G) (x : Q.B →₀ ℝ) : grp Q z (grp Q z⁻¹ x) = x := by rw [← grp_mul, mul_inv_cancel, U09b3Aux.one_apply]

theorem inv_grp (z : Q.G) (x : Q.B →₀ ℝ) : grp Q z⁻¹ (grp Q z x) = x := by rw [← grp_mul, inv_mul_cancel, U09b3Aux.one_apply]

/-- A positive root that is dominant for `x₀` is nonnegative on `y₁`. -/
theorem Ctx.nonneg (hX : Ctx Q A s w x0 y1) {r : Q.B →₀ ℝ} (h : IsPosRoot Q (grp Q x0 r)) : 0 ≤ bf Q r y1 := by
  rw [← bf_grp Q x0, bf_expand]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.2 i) (hX.dom i)

theorem span_part {X : Set (Q.B →₀ ℝ)} {t u v : Q.B →₀ ℝ} (ht : t ∈ Submodule.span NNReal X) (h1 : ∀ a ∈ X, 0 ≤ bf Q a u)
    (h2 : ∀ a ∈ X, bf Q a u = 0 → bf Q a v = 0) : 0 ≤ bf Q t u ∧ (bf Q t u = 0 → bf Q t v = 0) := by
  induction ht using Submodule.span_induction with
  | mem a ha => exact ⟨h1 a ha, h2 a ha⟩
  | zero => exact ⟨by simp [bf], fun _ => by simp [bf]⟩
  | add x y _ _ hx hy =>
    have e (p) : bf Q (x + y) p = bf Q x p + bf Q y p := by rw [bf_comm, bf_add, bf_comm, bf_comm Q p y]
    rw [e, e]
    refine ⟨add_nonneg hx.1 hy.1, fun h0 => ?_⟩
    rw [hx.2 (by linarith [hx.1, hy.1]), hy.2 (by linarith [hx.1, hy.1]), _root_.add_zero]
  | smul k x _ hx =>
    have e (p) : bf Q (k • x) p = (k : ℝ) * bf Q x p := smul_bf Q (k : ℝ) x p
    rw [e, e]
    refine ⟨mul_nonneg k.2 hx.1, fun h0 => ?_⟩
    rcases mul_eq_zero.1 h0 with h | h
    · rw [h, zero_mul]
    · rw [hx.2 h, mul_zero]

/-- **The parabolic part**: a root of `h` that is orthogonal to `z⁻¹ Yp` is orthogonal to each vector orthogonal to the simple roots with this property. -/
theorem Ctx.para (hX : Ctx Q A s w x0 y1) {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hB : Bs m x0 h z) {v : Q.B →₀ ℝ}
    (hv : ∀ β ∈ Pif Q m true h, (∀ y ∈ Yp Q A s w, bf Q (grp Q z β) y = 0) → bf Q β v = 0) {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs)
    (hrh : ∀ a ∈ h, bf Q r (vec Q m true a) = 0) (hrY : ∀ y ∈ Yp Q A s w, bf Q (grp Q z r) y = 0) : bf Q r v = 0 := by
  have main (r : Q.B →₀ ℝ) (hp : IsPosRoot Q r) (hrh : ∀ a ∈ h, bf Q r (vec Q m true a) = 0) (hrY : ∀ y ∈ Yp Q A s w, bf Q (grp Q z r) y = 0) : bf Q r v = 0 := by
    refine (span_part (u := grp Q z⁻¹ y1) (v := v) (pos_span Q m hp hrh) (fun a ha => ?_) fun a ha h0 => ?_).2 ?_
    · have h1 := pif_pos Q m ha
      rw [bf_comm, bf_inv, bf_comm]
      have h2 := hB a h1.1 h1.2
      rw [grp_mul] at h2
      exact hX.nonneg h2
    · rw [bf_comm, bf_inv, bf_comm] at h0
      exact hv a ha (hX.gen _ (root_grp Q z (pif_pos Q m ha).1.1) h0)
    · rw [bf_comm, bf_inv, bf_comm]
      exact hrY y1 hX.y1m
  rcases sign_root Q hr with hp | hp
  · exact main r hp hrh hrY
  · have := main (-r) hp (fun a ha => by rw [neg_bf, hrh a ha, neg_zero]) fun y hy => by rw [map_neg, neg_bf, hrY y hy, neg_zero]
    rwa [neg_bf, neg_eq_zero] at this

/-- `s w` moves inside the form, on `Yp`. -/
theorem Ctx.move (hX : Ctx Q A s w x0 y1) {y : Q.B →₀ ℝ} (hy : y ∈ Yp Q A s w) (r : Q.B →₀ ℝ) : bf Q (s • grp Q w r) y = bf Q r y := by
  have h1 := ((mem_yp Q).1 hy).2
  conv_lhs => rw [← h1]
  -- `s² = 1` on `y`
  have h2 : grp Q w y = s • y := by
    have h3 := hX.w2 y (Submodule.mem_inf.1 hy).1
    calc grp Q w y = grp Q w (s • grp Q w y) := by rw [h1]
      _ = s • grp Q w (grp Q w y) := map_smul _ _ _
      _ = s • y := by rw [h3]
  have h4 : (s * s) • y = y := by rw [← smul_smul, ← h2, h1]
  rw [smul_bf, bf_smul, bf_grp, ← mul_assoc]
  have h5 : bf Q r y = (s * s) * bf Q r y := by
    conv_lhs => rw [← h4]
    rw [bf_smul]
  exact h5.symm

/-- **The map** `z⁻¹ (s w) z` agrees with the linear part of the reflection on the dominant vectors orthogonal to `B(h, z)`. -/
theorem Pl.map (hP : Pl Q m τ c D s ε dg) (hX : Ctx Q A s w x0 y1) {h C : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) (hB : Bs m x0 h z)
    (hC : TC Q m τ C) (hhC : h ⊆ C) (hnear : ∀ y, Lk Q m true h y → c < P1MK.pos Q true y → y ∈ C) {v : Q.B →₀ ℝ}
    (hv : ∀ β ∈ Pif Q m true h, (∀ y ∈ Yp Q A s w, bf Q (grp Q z β) y = 0) → bf Q β v = 0) {σ : ℝ} (hσ : σ ≠ 0) (hvσ : ∀ β ∈ Pif Q m true h, 0 ≤ bf Q β (σ • v)) :
    s • grp Q w (grp Q z v) = grp Q z (D (nr Q c C) v) := by
  set d := dg (nr Q c C) with hd
  have hD (v) : D (nr Q c C) v = s • grp Q d v := by rw [hP.lin]; rfl
  have hs0 : s ≠ 0 := fun h => by have := hP.ss; rw [h] at this; norm_num at this
  set x := d⁻¹ * (z⁻¹ * w * z) with hx
  have hxv (v) : grp Q x v = grp Q d⁻¹ (grp Q z⁻¹ (grp Q w (grp Q z v))) := by rw [hx, grp_mul, grp_mul, grp_mul]
  -- `x` fixes the vectors of `h`
  have hfix : ∀ a ∈ h, grp Q x (vec Q m true a) = vec Q m true a := by
    intro a ha
    have hl := hf.face.1 a ha
    have h1 : grp Q w (grp Q z (vec Q m true a)) = ε a • grp Q z (vec Q m true (τ a)) := by
      rw [← hf.sta a ha, smul_smul, hP.ee a hl, one_smul]
    have h2 : grp Q d (vec Q m true a) = ε a • vec Q m true (τ a) := by
      have h3 := hP.sgn C hC a (hhC ha)
      rw [hD, ← smul_smul] at h3
      exact smul_right_injective _ hs0 h3
    rw [hxv, h1, map_smul, inv_grp, ← h2, inv_grp]
  have hfix' : ∀ a ∈ h, grp Q x⁻¹ (vec Q m true a) = vec Q m true a := fun a ha => by
    conv_lhs => rw [← hfix a ha]
    exact inv_grp x _
  have key := (DSYS.unitProof_DSYS.2.2.2.2 Q (vec Q m true '' (↑h : Set _)) 1 x (by rintro _ ⟨a, ha, rfl⟩; exact hfix a ha)).1 (σ • v) hvσ (fun a ha => ?_)
  · -- conclude
    have h1 : grp Q x v = v := by
      rw [map_smul] at key
      exact smul_right_injective _ hσ key
    have h2 : grp Q z⁻¹ (grp Q w (grp Q z v)) = grp Q d v := by
      rw [hxv] at h1
      conv_rhs => rw [← h1]
      rw [grp_inv]
    rw [hD, map_smul, ← h2, grp_inv]
  · -- `x v` is dominant
    have ha' := pif_pos Q m ha
    have hb := hP.perm C hC h hhC hf.st hnear a ha
    set b := D (nr Q c C) a with hbd
    have hb' := pif_pos Q m hb
    set r := grp Q x⁻¹ a with hr
    have hzr : grp Q z r = s • grp Q w⁻¹ (grp Q z b) := by
      have h1 : r = grp Q (z⁻¹ * w⁻¹ * z) (grp Q d a) := by
        rw [hr, hx]
        rw [← grp_mul]
        congr 2
        group
      have h2 : grp Q d a = s • b := by rw [hbd, hD, smul_smul, hP.ss, one_smul]
      rw [h1, h2, map_smul, map_smul, grp_mul, grp_mul, grp_inv]
    have hrroot : r ∈ roots Q.cs := root_grp Q _ ha'.1.1
    have hrh : ∀ y ∈ h, bf Q r (vec Q m true y) = 0 := fun y hy => by
      rw [hr, bf_inv, hfix y hy]
      exact ha'.2 y hy
    have hval : bf Q a (grp Q x (σ • v)) = bf Q r (σ • v) := (bf_inv x a _).symm
    rw [hval]
    -- `z r` and `z b` have the same values on `Yp`
    have hzz : ∀ y ∈ Yp Q A s w, bf Q (grp Q z r) y = bf Q (grp Q z b) y := by
      intro y hy
      rw [← hX.move hy (grp Q z r), hzr, map_smul, grp_inv, smul_smul, hP.ss, one_smul]
    by_cases hz0 : ∀ y ∈ Yp Q A s w, bf Q (grp Q z b) y = 0
    · rw [bf_smul, hX.para hB hv hrroot hrh (fun y hy => (hzz y hy).trans (hz0 y hy)), mul_zero]
    · have hpos : 0 < bf Q (grp Q z b) y1 := by
        have h1 := hB b hb'.1 hb'.2
        rw [grp_mul] at h1
        refine lt_of_le_of_ne (hX.nonneg h1) fun h2 => hz0 (hX.gen _ (root_grp Q z hb'.1.1) h2.symm)
      have hrp : IsPosRoot Q r := by
        refine (sign_root Q hrroot).resolve_right fun hn => ?_
        have h1 := hB _ hn fun y hy => by rw [neg_bf, hrh y hy, neg_zero]
        rw [grp_mul, map_neg] at h1
        have h2 := hX.nonneg h1
        rw [neg_bf, hzz y1 hX.y1m] at h2
        linarith
      exact span_nonneg Q (pos_span Q m hrp hrh) hvσ

theorem gw_ne {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Cl Q m true C) {l : (Q.B →₀ ℝ) × ℕ} {β : Q.B →₀ ℝ} (h : GW Q m true C l β) : bf Q β (vec Q m true l) ≠ 0 := by
  intro h0
  refine root_ne_zero Q.cs h.1.1 (perp_full Q m hC.1 hC.2 fun y hy => ?_)
  by_cases hy' : y = l
  · rw [hy']; exact h0
  · exact h.2 y hy hy'

theorem gw_uniq {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Cl Q m true C) {l : (Q.B →₀ ℝ) × ℕ} {β γ : Q.B →₀ ℝ} (hβ : GW Q m true C l β) (hγ : GW Q m true C l γ) : β = γ := by
  have h1 := gw_ne hC hβ
  have h2 : γ - (bf Q γ (vec Q m true l) / bf Q β (vec Q m true l)) • β = 0 := by
    refine perp_full Q m hC.1 hC.2 fun y hy => ?_
    rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_smul, bf_comm, bf_comm Q _ β]
    by_cases hy' : y = l
    · rw [hy', div_mul_cancel₀ _ h1, add_neg_cancel]
    · rw [hγ.2 y hy hy', hβ.2 y hy hy']
      ring
  set t := bf Q γ (vec Q m true l) / bf Q β (vec Q m true l)
  have h3 : γ = t • β := sub_eq_zero.1 h2
  have h4 := root_norm Q hγ.1.1
  rw [h3, smul_bf, bf_smul, root_norm Q hβ.1.1, mul_one] at h4
  rcases mul_self_eq_one_iff.1 h4 with h | h
  · rw [h3, h, one_smul]
  · exfalso
    rw [h3, h, neg_one_smul] at hγ
    exact not_both Q hβ.1 hγ.1

/-- The wall of `l` in `C`, moved by `z`, is orthogonal to `Yp`. -/
def Bw (m : ℕ) (A : Set (Q.B →₀ ℝ)) (s : ℝ) (w : Q.G) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) (l : (Q.B →₀ ℝ) × ℕ) : Prop :=
  ∀ β, GW Q m true C l β → ∀ y ∈ Yp Q A s w, bf Q (grp Q z β) y = 0

noncomputable def Fh (m : ℕ) (A : Set (Q.B →₀ ℝ)) (s : ℝ) (w : Q.G) (C h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset ((Q.B →₀ ℝ) × ℕ) :=
  C.filter fun l => l ∈ h ∨ ¬ Bw m A s w C z l

theorem h_sub_Fh {C h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hhC : h ⊆ C) : h ⊆ Fh m A s w C h z := fun _ ha => Finset.mem_filter.2 ⟨hhC ha, Or.inl ha⟩

theorem Fh_sub {C h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} : Fh m A s w C h z ⊆ C := Finset.filter_subset _ _

/-- **Lemma 8, the face**: `[F(h, z), z]` is a stable placed face in the flat. -/
theorem Pl.extend (hP : Pl Q m τ c D s ε dg) (hR : Rfl Q m τ c D) (hX : Ctx Q A s w x0 y1) {h C : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) (hB : Bs m x0 h z)
    (hC : TC Q m τ C) (hhC : h ⊆ C) (hW : WC Q m C h) (hnear : ∀ y, Lk Q m true h y → c < P1MK.pos Q true y → y ∈ C) : PF m τ ε A w (Fh m A s w C h z) z := by
  have hs0 : s ≠ 0 := fun h => by have := hP.ss; rw [h] at this; norm_num at this
  -- the vector of a label of `F - h`
  have data {l} (hl : l ∈ C) (hlh : l ∉ h) (hlB : ¬ Bw m A s w C z l) :
      ∃ β ∈ Pif Q m true h, GW Q m true C l β ∧ (¬ ∀ y ∈ Yp Q A s w, bf Q (grp Q z β) y = 0) ∧
        (∀ γ ∈ Pif Q m true h, (∀ y ∈ Yp Q A s w, bf Q (grp Q z γ) y = 0) → bf Q γ (vec Q m true l) = 0) ∧
        s • grp Q w (grp Q z (vec Q m true l)) = grp Q z (D (nr Q c C) (vec Q m true l)) := by
    obtain ⟨β, hβ, hg⟩ := hW.1 l hl hlh
    have h1 : ¬ ∀ y ∈ Yp Q A s w, bf Q (grp Q z β) y = 0 := fun h' => hlB fun γ hγ => by rw [← gw_uniq hC.1 hg hγ]; exact h'
    have h0 : ∀ γ ∈ Pif Q m true h, γ ≠ β → bf Q γ (vec Q m true l) = 0 := by
      intro γ hγ hne
      obtain ⟨l', hl', _, hg'⟩ := hW.2 γ hγ
      refine hg'.2 l hl fun he => hne ?_
      rw [← he] at hg'
      exact gw_uniq hC.1 hg' hg
    have h2 : ∀ γ ∈ Pif Q m true h, (∀ y ∈ Yp Q A s w, bf Q (grp Q z γ) y = 0) → bf Q γ (vec Q m true l) = 0 :=
      fun γ hγ h' => h0 γ hγ fun he => h1 (he ▸ h')
    refine ⟨β, hβ, hg, h1, h2, hP.map hX hf hB hC hhC hnear h2 (gw_ne hC.1 hg) fun γ hγ => ?_⟩
    rw [bf_smul]
    by_cases hγβ : γ = β
    · rw [hγβ]; exact mul_self_nonneg _
    · rw [h0 γ hγ hγβ, mul_zero]
  have sta {l} (hl : l ∈ C) (hlh : l ∉ h) (hlB : ¬ Bw m A s w C z l) : ε l • grp Q w (grp Q z (vec Q m true l)) = grp Q z (vec Q m true (τ l)) := by
    obtain ⟨β, _, _, _, _, h3⟩ := data hl hlh hlB
    rw [hP.sgn C hC l hl, map_smul, ← smul_smul] at h3
    have h4 := smul_right_injective _ hs0 h3
    rw [h4, smul_smul, hP.ee l (hC.1.1.1 l hl), one_smul]
  refine ⟨face_sub Q m hC.1.1 Fh_sub, fun l hl => ?_, fun l hl r hr => ?_, fun l hl => ?_⟩
  · obtain ⟨hlC, hl2⟩ := Finset.mem_filter.1 hl
    refine Finset.mem_filter.2 ⟨hC.2 l hlC, ?_⟩
    by_cases hlh : l ∈ h
    · exact Or.inl (hf.st l hlh)
    have hlB := hl2.resolve_left hlh
    right
    intro hB'
    obtain ⟨β, hβ, hg, h1, h2, h3⟩ := data hlC hlh hlB
    have hDβ := hP.perm C hC h hhC hf.st hnear β hβ
    have hDβ' := pif_pos Q m hDβ
    have hDbf (a b) : bf Q (D (nr Q c C) a) (D (nr Q c C) b) = bf Q a b := by
      rw [hP.lin, LinearMap.smul_apply, LinearMap.smul_apply, smul_bf, bf_smul, bf_grp, ← mul_assoc, hP.ss, one_mul]
    -- the wall of the mate
    have hg' : GW Q m true C (τ l) (D (nr Q c C) β) := by
      refine ⟨hDβ'.1, fun y hy hne => ?_⟩
      have hyl := hC.1.1.1 y hy
      have h4 : D (nr Q c C) (vec Q m true (τ y)) = (s * ε y) • vec Q m true y := by
        have := hP.sgn C hC (τ y) (hC.2 y hy)
        rwa [hR.inv y hyl, hP.et y hyl] at this
      have h5 : bf Q (D (nr Q c C) β) (D (nr Q c C) (vec Q m true (τ y))) = 0 := by
        rw [hDbf]
        exact hg.2 _ (hC.2 y hy) fun h' => hne (by rw [← h', hR.inv y hyl])
      rw [h4, bf_smul] at h5
      refine (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hs0 fun h' => ?_)
      have := hP.ee y hyl
      rw [h', zero_mul] at this
      norm_num at this
    have hY := hB' _ hg'
    -- the root `z⁻¹ (s w)⁻¹ z D β`
    set r := s • grp Q (z⁻¹ * w⁻¹ * z) (D (nr Q c C) β) with hr
    have hzr : grp Q z r = s • grp Q w⁻¹ (grp Q z (D (nr Q c C) β)) := by rw [hr, map_smul, grp_mul, grp_mul, grp_inv]
    have hrval (v) : bf Q r v = bf Q (grp Q z (D (nr Q c C) β)) (s • grp Q w (grp Q z v)) := by
      rw [← bf_grp Q z, hzr, smul_bf, bf_inv, bf_smul]
    have hs1 : s = 1 ∨ s = -1 := mul_self_eq_one_iff.1 hP.ss
    have hrroot : r ∈ roots Q.cs := by
      have h6 := root_grp Q (z⁻¹ * w⁻¹ * z) hDβ'.1.1
      rcases hs1 with h | h
      · rw [hr, h, one_smul]; exact h6
      · rw [hr, h, neg_one_smul]
        exact (sign_root Q h6).elim (fun h => by
          have h7 := root_grp Q (rootRefl Q.cs (grp Q (z⁻¹ * w⁻¹ * z) (D (nr Q c C) β))) h6
          have h8 := F44.Vert.rootRefl_apply Q.cs h6 (grp Q (z⁻¹ * w⁻¹ * z) (D (nr Q c C) β))
          change grp Q _ _ = _ - (2 * bf Q _ _) • _ at h8
          rw [h8, root_norm Q h6] at h7
          convert h7 using 1
          module) fun h => h.1
    refine gw_ne hC.1 hg ?_
    rw [← hDbf, ← bf_grp Q z, ← h3, ← hrval]
    refine hX.para hB h2 hrroot (fun a ha => ?_) fun y hy => ?_
    · rw [hrval]
      have hla := hf.face.1 a ha
      have h6 : s • grp Q w (grp Q z (vec Q m true a)) = (s * ε a) • grp Q z (vec Q m true (τ a)) := by
        rw [← hf.sta a ha, smul_smul, mul_assoc, hP.ee a hla, mul_one]
      rw [h6, bf_smul, bf_grp, hDβ'.2 _ (hf.st a ha), mul_zero]
    · rw [← hX.move hy, hzr, map_smul, grp_inv, smul_smul, hP.ss, one_smul]
      exact hY y hy
  · -- the point is in the flat
    obtain ⟨hlC, hl2⟩ := Finset.mem_filter.1 hl
    by_cases hlh : l ∈ h
    · exact hf.inY l hlh r hr
    obtain ⟨β, hβ, hg, h1, h2, h3⟩ := data hlC hlh (hl2.resolve_left hlh)
    rw [← bf_inv]
    refine hX.para hB h2 (root_grp Q _ (hX.rts hr)) (fun a ha => ?_) fun y hy => ?_
    · rw [bf_inv]
      exact hf.inY a ha r hr
    · rw [grp_inv]
      exact ((mem_yp Q).1 hy).1 r hr
  · obtain ⟨hlC, hl2⟩ := Finset.mem_filter.1 hl
    by_cases hlh : l ∈ h
    · exact hf.sta l hlh
    · exact sta hlC hlh (hl2.resolve_left hlh)

end Place

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Facets

open Classical

variable {Q : CoxFactor} {m : ℕ}
  {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G}
  {A : Set (Q.B →₀ ℝ)} {w x0 : Q.G} {y1 : Q.B →₀ ℝ}

/-- A rank of the symmetric clusters that increases with LEX. -/
theorem exists_rank (hm : 1 ≤ m) (hinj : ∀ x y, Lab Q m true x → Lab Q m true y → ord x = ord y → x = y) :
    ∃ rk : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ, ∀ C E, Face Q m true C → Face Q m true E → CLt Q ord C E → rk C < rk E := by
  let L := (FUSS.labelsM Q.cs m).image (code Q m)
  have hL {x} (hx : Lab Q m true x) : x ∈ L := by
    have h := icode_cod Q m hx
    have h' := cod_code Q m h
    exact Finset.mem_image.2 ⟨_, (mem_labels Q m hm).2 (by rw [h']; exact h), h'⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ L, ord x ≤ M := ⟨L.sup ord, fun x hx => Finset.le_sup hx⟩
  let num (C : Finset ((Q.B →₀ ℝ) × ℕ)) : ℕ := ∑ a ∈ C, 2 ^ (M - ord a)
  have hle {C} (hC : Face Q m true C) : num C ≤ num L := Finset.sum_le_sum_of_subset fun x hx => hL (hC.1 x hx)
  have hlt {C E} (hC : Face Q m true C) (hE : Face Q m true E) (h : CLt Q ord C E) : num E < num C := by
    obtain ⟨a, haC, haE, hab⟩ := h
    have h1 : num E = ∑ a ∈ E ∩ C, 2 ^ (M - ord a) + ∑ a ∈ E \ C, 2 ^ (M - ord a) := (Finset.sum_inter_add_sum_sdiff E C _).symm
    have h2 : num C = ∑ a ∈ C ∩ E, 2 ^ (M - ord a) + ∑ a ∈ C \ E, 2 ^ (M - ord a) := (Finset.sum_inter_add_sum_sdiff C E _).symm
    have h3 : ∑ b ∈ E \ C, 2 ^ (M - ord b) < 2 ^ (M - ord a) := by
      have h4 : ∑ b ∈ E \ C, 2 ^ (M - ord b) = ∑ k ∈ (E \ C).image (fun b => M - ord b), 2 ^ k := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        have hx' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).1
        have hy' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hy)).1
        have := hM x (hL (hE.1 x hx'))
        have := hM y (hL (hE.1 y hy'))
        exact hinj x y (hE.1 x hx') (hE.1 y hy') (by dsimp only at hxy; omega)
      rw [h4]
      refine Nat.geomSum_lt le_rfl fun k hk => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
      have := hab b hb1 hb2
      have := hM b (hL (hE.1 b hb1))
      omega
    have h5 : 2 ^ (M - ord a) ≤ ∑ b ∈ C \ E, 2 ^ (M - ord b) := Finset.single_le_sum (f := fun b => 2 ^ (M - ord b)) (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨haC, haE⟩)
    rw [h1, h2, Finset.inter_comm]
    omega
  exact ⟨fun C => num L - num C, fun C E hC hE h => by
    have := hlt hC hE h
    have := hle hC
    dsimp only
    omega⟩

/-- The setting of the shelling: the reflection datum, the point data, the flat, a choice of the first cluster over each symmetric face, and a rank of the clusters. -/
structure Sh (m : ℕ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (c : ℕ) (D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)))
    (ord : (Q.B →₀ ℝ) × ℕ → ℕ) (s : ℝ) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G) (A : Set (Q.B →₀ ℝ)) (w x0 : Q.G) (y1 : Q.B →₀ ℝ)
    (cf : Finset ((Q.B →₀ ℝ) × ℕ) → Finset ((Q.B →₀ ℝ) × ℕ)) (rk : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ) : Prop where
  hm : 1 ≤ m
  hev : Even m
  hR : Rfl Q m τ c D
  hO : Od Q m τ c ord
  hP : Pl Q m τ c D s ε dg
  hX : Ctx Q A s w x0 y1
  hcf : ∀ h, Face Q m true h → St Q τ h → Fst Q m τ ord h (cf h) ∧ WC Q m (cf h) h
  hrk : ∀ C E, Face Q m true C → Face Q m true E → CLt Q ord C E → rk C < rk E

variable {cf : Finset ((Q.B →₀ ℝ) × ℕ) → Finset ((Q.B →₀ ℝ) × ℕ)} {rk : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ}

/-- A facet `[F, z]` with its base `z`: all walls of the first cluster outside `F` are orthogonal to `Yp`. -/
structure Fc (m : ℕ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (s : ℝ) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (A : Set (Q.B →₀ ℝ)) (w x0 : Q.G)
    (cf : Finset ((Q.B →₀ ℝ) × ℕ) → Finset ((Q.B →₀ ℝ) × ℕ)) (F : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Prop where
  pf : PF m τ ε A w F z
  bs : Bs m x0 F z
  bw : ∀ l ∈ cf F, l ∉ F → Bw m A s w (cf F) z l

/-- The order of the facets. -/
noncomputable def ky (x0 : Q.G) (cf : Finset ((Q.B →₀ ℝ) × ℕ) → Finset ((Q.B →₀ ℝ) × ℕ)) (rk : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ) (F : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : ℕ ×ₗ ℕ :=
  toLex (Q.cs.length (x0 * z), rk (cf F))

theorem fst_mid {h h' C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Fst Q m τ ord h C) (h1 : h ⊆ h') (h2 : h' ⊆ C) : Fst Q m τ ord h' C :=
  ⟨hC.1, h2, fun E hE hhE hne => hC.2.2 E hE (h1.trans hhE) hne⟩

theorem PF.sub {h h' : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) (hs : St Q τ h') (hh : h' ⊆ h) : PF m τ ε A w h' z :=
  ⟨face_sub Q m hf.face hh, hs, fun a ha => hf.inY a (hh ha), fun a ha => hf.sta a (hh ha)⟩

theorem PF.congr {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hf : PF m τ ε A w h z) (hz : ∀ a ∈ h, grp Q z' (vec Q m true a) = grp Q z (vec Q m true a)) : PF m τ ε A w h z' :=
  ⟨hf.face, hf.st, fun a ha => by rw [hz a ha]; exact hf.inY a ha, fun a ha => by rw [hz a ha, hz _ (hf.st a ha)]; exact hf.sta a ha⟩

/-- A base exists in each coset. -/
theorem exists_base (x0 : Q.G) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : ∃ z', Bs m x0 h z' ∧ ∀ a ∈ h, grp Q z' (vec Q m true a) = grp Q z (vec Q m true a) := by
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {u : Q.G | ∀ a ∈ h, grp Q u (vec Q m true a) = grp Q (x0 * z) (vec Q m true a)} (fun u => Q.cs.length u) (Set.toFinite _) ⟨x0 * z, fun _ _ => rfl⟩
  refine ⟨x0⁻¹ * u, fun r hr hrh => ?_, fun a ha => ?_⟩
  · rw [mul_inv_cancel_left]
    by_contra hn
    have h1 := hmin (u * rootRefl Q.cs r) (fun a ha => by rw [grp_mul, refl_fix Q hr (hrh a ha)]; exact hu a ha)
    exact absurd (shorter Q u hr hn) (not_lt.2 h1)
  · rw [grp_mul, hu a ha, grp_mul, inv_grp]

section Main

variable (H : Sh m τ c D ord s ε dg A w x0 y1 cf rk)
include H

theorem Sh.near {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hs : St Q τ h) : ∀ y, Lk Q m true h y → c < P1MK.pos Q true y → y ∈ cf h :=
  fun _ hy hn => H.hR.sp_mem H.hm H.hev H.hO hs (H.hcf h hf hs).1 hy (Or.inl hn)

theorem Sh.cf_eq {h h' : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hs : St Q τ h) (hf' : Face Q m true h') (hs' : St Q τ h') (h1 : h ⊆ h') (h2 : h' ⊆ cf h) : cf h' = cf h :=
  fst_uniq (H.hcf h' hf' hs').1 (fst_mid (H.hcf h hf hs).1 h1 h2)

/-- The facet over a placed face with base `z`. -/
theorem Sh.top {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) (hB : Bs m x0 h z) :
    Fc m τ s ε A w x0 cf (Fh m A s w (cf h) h z) z ∧ cf (Fh m A s w (cf h) h z) = cf h := by
  obtain ⟨hC, hW⟩ := H.hcf h hf.face hf.st
  have h1 := H.hP.extend H.hR H.hX hf hB hC.1 hC.2.1 hW (H.near hf.face hf.st)
  have h2 := H.cf_eq hf.face hf.st h1.face h1.st (h_sub_Fh hC.2.1) Fh_sub
  refine ⟨⟨h1, fun r hr hrF => hB r hr fun a ha => hrF a (h_sub_Fh hC.2.1 ha), fun l hl hlF => ?_⟩, h2⟩
  rw [h2] at hl ⊢
  by_contra hn
  exact hlF (Finset.mem_filter.2 ⟨hl, Or.inr hn⟩)

/-- The vectors `z v_a`, `a ∈ F`, and `s w`. -/
theorem Sh.sw {F : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w F z) {a} (ha : a ∈ F) :
    s • grp Q w (grp Q z (vec Q m true a)) = (s * ε a) • grp Q z (vec Q m true (τ a)) := by
  rw [← hf.sta a ha, smul_smul, mul_assoc, H.hP.ee a (hf.face.1 a ha), mul_one]

/-- The vector of an orbit in `Yp`. -/
theorem Sh.orb_mem {F : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w F z) {a} (ha : a ∈ F) :
    grp Q z (vec Q m true a) + s • grp Q w (grp Q z (vec Q m true a)) ∈ Yp Q A s w := by
  have h1 := hf.inY a ha
  refine (mem_yp Q).2 ⟨((Fl Q A).add_mem h1 ((Fl Q A).smul_mem s (H.hX.wY _ h1))), ?_⟩
  rw [map_add, map_smul, H.hX.w2 _ h1, smul_add, smul_smul, H.hP.ss, one_smul, _root_.add_comm]

/-- A label of a placed face has a wall that is not orthogonal to `Yp`. -/
theorem Sh.not_bw {F C : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w F z) (hC : TC Q m τ C) (hFC : F ⊆ C) {l} (hl : l ∈ F) : ¬ Bw m A s w C z l := by
  intro hB
  obtain ⟨β, hβ, h1, h2⟩ := wall Q m hC.1.1 (hFC hl)
  have h3 := hB β ⟨hβ, h1⟩ _ (H.orb_mem hf hl)
  rw [H.sw hf hl, bf_add, bf_smul, bf_grp, bf_grp] at h3
  by_cases hτ : τ l = l
  · rw [hτ, H.hP.fix C hC l (hFC hl) hτ] at h3
    exact h2 (by linarith)
  · rw [h1 _ (hC.2 l (hFC hl)) hτ, mul_zero, _root_.add_zero] at h3
    exact h2 h3

/-- **Lemma 9**: each facet over `[h, z]`, `z` its base, is the facet `[F(h, z), z]` or comes later. -/
theorem Sh.first {h F : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hf : PF m τ ε A w h z) (hB : Bs m x0 h z) (hF : Fc m τ s ε A w x0 cf F z') (hhF : h ⊆ F)
    (hz : ∀ a ∈ h, grp Q z' (vec Q m true a) = grp Q z (vec Q m true a)) :
    (F = Fh m A s w (cf h) h z ∧ z' = z) ∨ ky x0 cf rk (Fh m A s w (cf h) h z) z < ky x0 cf rk F z' := by
  obtain ⟨htop, hcf⟩ := H.top hf hB
  obtain ⟨hC, hW⟩ := H.hcf h hf.face hf.st
  obtain ⟨hC', hW'⟩ := H.hcf F hF.pf.face hF.pf.st
  have h1 := coset_min Q (vec Q m true '' (↑h : Set _)) (x0 * z) (fun r hr hp => hB r hp fun a ha => hr.2 _ ⟨a, ha, rfl⟩) (x0 * z') (by
    rintro _ ⟨a, ha, rfl⟩
    rw [grp_mul, grp_mul, hz a ha])
  rcases h1 with h1 | h1
  · have hzz : z' = z := mul_left_cancel h1
    subst hzz
    by_cases hCC : cf F = cf h
    · left
      refine ⟨Finset.Subset.antisymm (fun l hl => ?_) fun l hl => ?_, rfl⟩
      · have hlC : l ∈ cf h := hCC ▸ hC'.2.1 hl
        exact Finset.mem_filter.2 ⟨hlC, Or.inr (H.not_bw hF.pf hC.1 (hCC ▸ hC'.2.1) hl)⟩
      · obtain ⟨hlC, hl2⟩ := Finset.mem_filter.1 hl
        by_contra hlF
        rcases hl2 with hl2 | hl2
        · exact hlF (hhF hl2)
        · have := hF.bw l (by rw [hCC]; exact hlC) hlF
          rw [hCC] at this
          exact hl2 this
    · right
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, ?_⟩)
      dsimp only
      rw [hcf]
      exact H.hrk _ _ hC.1.1.1 hC'.1.1.1 (hC.2.2 _ hC'.1 (hhF.trans hC'.2.1) hCC)
  · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl h1))

/-- **Lemma 10**: a facet that is first over `F - o` for each orbit `o` in `F - h` is first over `h`. -/
theorem Sh.loc {h F : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hF : Fc m τ s ε A w x0 cf F z) (hhF : h ⊆ F) (hs : St Q τ h)
    (hloc : ∀ o ∈ F, o ∉ h → ∀ F' z', Fc m τ s ε A w x0 cf F' z' → (F.erase o).erase (τ o) ⊆ F' →
      (∀ a ∈ (F.erase o).erase (τ o), grp Q z' (vec Q m true a) = grp Q z (vec Q m true a)) → ¬ ky x0 cf rk F' z' < ky x0 cf rk F z) :
    Bs m x0 h z ∧ Fh m A s w (cf h) h z = F := by
  have hfh := hF.pf.sub hs hhF
  obtain ⟨hC, hW⟩ := H.hcf F hF.pf.face hF.pf.st
  have stE {X : Finset ((Q.B →₀ ℝ) × ℕ)} (hXf : Face Q m true X) (hXs : St Q τ X) {o} (ho : o ∈ X) : St Q τ ((X.erase o).erase (τ o)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
    have haL := hXf.1 a h4
    exact Finset.mem_erase.2 ⟨H.hR.ne haL (hXf.1 o ho) h3, Finset.mem_erase.2 ⟨fun h' => h1 (by rw [← h', H.hR.inv a haL]), hXs a h4⟩⟩
  -- the faces `F - o`
  have hO : ∀ o ∈ F, o ∉ h → Bs m x0 ((F.erase o).erase (τ o)) z ∧ cf ((F.erase o).erase (τ o)) = cf F := by
    intro o ho hoh
    have hsub : (F.erase o).erase (τ o) ⊆ F := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hs' := stE hF.pf.face hF.pf.st ho
    obtain ⟨z1, hB1, hz1⟩ := exists_base (m := m) x0 ((F.erase o).erase (τ o)) z
    have hf1 := (hF.pf.sub hs' hsub).congr hz1
    obtain ⟨ht, hc⟩ := H.top hf1 hB1
    rcases H.first hf1 hB1 hF hsub (fun a ha => (hz1 a ha).symm) with ⟨h1, h2⟩ | h1
    · subst h2
      refine ⟨hB1, ?_⟩
      rw [← hc, ← h1]
    · have hC1 := (H.hcf _ hf1.face hf1.st).1
      exact (hloc o ho hoh _ _ ht (h_sub_Fh hC1.2.1) hz1 h1).elim
  -- the first cluster over `h`
  have hFst : Fst Q m τ ord h (cf F) := by
    refine H.hR.first_of_loc H.hm H.hev H.hO _ (cf F) h hC.1 (hhF.trans hC.2.1) hs rfl fun o ho hoh => ?_
    have hsubC : ((cf F).erase o).erase (τ o) ⊆ cf F := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    by_cases hoF : o ∈ F
    · obtain ⟨_, h2⟩ := hO o hoF hoh
      have hsub : (F.erase o).erase (τ o) ⊆ F := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have h3 := (H.hcf _ (face_sub Q m hF.pf.face hsub) (stE hF.pf.face hF.pf.st hoF)).1
      rw [h2] at h3
      exact fst_mid h3 (Finset.erase_subset_erase _ (Finset.erase_subset_erase _ hC.2.1)) hsubC
    · refine fst_mid hC (fun a ha => ?_) hsubC
      have haL := hF.pf.face.1 a ha
      refine Finset.mem_erase.2 ⟨fun h' => hoF ?_, Finset.mem_erase.2 ⟨fun h' => hoF (h' ▸ ha), hC.2.1 ha⟩⟩
      rw [← H.hR.inv o (hC.1.1.1.1 o ho), ← h']
      exact hF.pf.st a ha
  have hcfh : cf h = cf F := fst_uniq (H.hcf h hfh.face hs).1 hFst
  have hWh := (H.hcf h hfh.face hs).2
  rw [hcfh] at hWh
  constructor
  · -- `z` is the base over `h`
    have hsimple : ∀ γ ∈ Pif Q m true h, IsPosRoot Q (grp Q (x0 * z) γ) := by
      intro γ hγ
      have h1 := pif_pos Q m hγ
      obtain ⟨l, hl, hlh, hg⟩ := hWh.2 γ hγ
      by_cases hlF : l ∈ F
      · refine (hO l hlF hlh).1 γ h1.1 fun a ha => ?_
        obtain ⟨h2, h3⟩ := Finset.mem_erase.1 ha
        obtain ⟨h4, h5⟩ := Finset.mem_erase.1 h3
        exact hg.2 a (hC.2.1 h5) h4
      · exact hF.bs γ h1.1 fun a ha => hg.2 a (hC.2.1 ha) fun h' => hlF (h' ▸ ha)
    intro r hr hrh
    refine ⟨root_grp Q _ hr.1, fun i => ?_⟩
    have h1 := pos_span Q m hr hrh
    clear hr hrh
    induction h1 using Submodule.span_induction with
    | mem a ha => exact (hsimple a ha).2 i
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply]; exact add_nonneg hx hy
    | smul k x _ hx =>
      have : grp Q (x0 * z) (k • x) = (k : ℝ) • grp Q (x0 * z) x := map_smul _ (k : ℝ) x
      rw [this, Finsupp.smul_apply]
      exact mul_nonneg k.2 hx
  · ext l
    rw [hcfh]
    constructor
    · intro hl
      obtain ⟨hlC, hl2⟩ := Finset.mem_filter.1 hl
      by_contra hlF
      exact hl2.elim (fun h' => hlF (hhF h')) fun h' => h' (hF.bw l hlC hlF)
    · intro hl
      exact Finset.mem_filter.2 ⟨hC.2.1 hl, Or.inr (H.not_bw hF.pf hC.1 hC.2.1 hl)⟩

/-- **The number of orbits** of a facet is `dim Yp`. -/
theorem Sh.count {F : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hF : Fc m τ s ε A w x0 cf F z) :
    (F.filter fun a => ord a ≤ ord (τ a)).card = Module.finrank ℝ (Yp Q A s w) := by
  obtain ⟨hC, _⟩ := H.hcf F hF.pf.face hF.pf.st
  set C := cf F with hCd
  have hs0 : s ≠ 0 := fun h => by have := H.hP.ss; rw [h] at this; norm_num at this
  choose! g hg1 hg2 hg3 using fun x (hx : x ∈ C) => wall Q m hC.1.1.1 hx
  let O := F.filter fun a => ord a ≤ ord (τ a)
  have hOF {a} (ha : a ∈ O) : a ∈ F := (Finset.mem_filter.1 ha).1
  have hOτ {a b} (ha : a ∈ O) (hb : b ∈ O) (h : τ b = a) : a = b := by
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 hb).2
    have hbL := hF.pf.face.1 b (hOF hb)
    have hab : τ a = b := by rw [← h, H.hR.inv b hbL]
    rw [hab] at h1
    rw [h] at h2
    exact H.hO.inj a b (hF.pf.face.1 a (hOF ha)) hbL (le_antisymm h1 h2)
  let e (a : O) : Yp Q A s w := ⟨_, H.orb_mem hF.pf (hOF a.2)⟩
  have he (a : O) : (e a : Q.B →₀ ℝ) = grp Q z (vec Q m true (a : (Q.B →₀ ℝ) × ℕ)) + (s * ε a) • grp Q z (vec Q m true (τ a)) := by
    change _ + _ = _
    rw [H.sw hF.pf (hOF a.2)]
  -- pairing with the walls
  have hpair (a b : O) : bf Q (grp Q z (g a)) (e b) = if a = b then bf Q (grp Q z (g a)) (e a) else 0 := by
    split_ifs with h
    · rw [h]
    · have haC := hC.2.1 (hOF a.2)
      have hbC := hC.2.1 (hOF b.2)
      have h1 : (b : (Q.B →₀ ℝ) × ℕ) ≠ a := fun h' => h (Subtype.ext h'.symm)
      have h2 : τ b ≠ a := fun h' => h (Subtype.ext (hOτ a.2 b.2 h'))
      rw [he, bf_add, bf_smul, bf_grp, bf_grp, hg2 a haC b hbC h1, hg2 a haC _ (hC.1.2 _ hbC) h2]
      ring
  have hself (a : O) : bf Q (grp Q z (g a)) (e a) ≠ 0 := by
    have haC := hC.2.1 (hOF a.2)
    rw [he, bf_add, bf_smul, bf_grp, bf_grp]
    by_cases hτ : τ a = a
    · rw [hτ, H.hP.fix C hC.1 a haC hτ]
      intro h'
      exact hg3 a haC (by linarith)
    · rw [hg2 a haC _ (hC.1.2 _ haC) hτ, mul_zero, _root_.add_zero]
      exact hg3 a haC
  have hli' : LinearIndependent ℝ (fun a : O => (e a : Q.B →₀ ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht a
    have h1 : bf Q (grp Q z (g a)) (∑ b : O, t b • (e b : Q.B →₀ ℝ)) = 0 := by
      rw [ht]
      simp [bf]
    rw [bf_comm, bf_sum, Finset.sum_eq_single a] at h1
    · rw [smul_bf, bf_comm] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hself a)
    · intro b _ hb
      rw [smul_bf, bf_comm, hpair, ite_eq_right (Ne.symm hb), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hli : LinearIndependent ℝ e := LinearIndependent.of_comp (Yp Q A s w).subtype hli'
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    rintro ⟨y, hy⟩ _
    let t (a : O) : ℝ := bf Q (grp Q z (g a)) y / bf Q (grp Q z (g a)) (e a)
    let y' : Yp Q A s w := ⟨y, hy⟩ - ∑ a : O, t a • e a
    have hy' : (y' : Q.B →₀ ℝ) = 0 := by
      have hz (a : O) : bf Q (grp Q z (g a)) y' = 0 := by
        have h1 : (y' : Q.B →₀ ℝ) = y - ∑ b : O, t b • (e b : Q.B →₀ ℝ) := by
          simp only [y', Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
        rw [h1, sub_eq_add_neg, bf_add, bf_neg, bf_comm Q _ (∑ b : O, _), bf_sum, Finset.sum_eq_single a]
        · rw [smul_bf, bf_comm Q (e a : Q.B →₀ ℝ), div_mul_cancel₀ _ (hself a), add_neg_cancel]
        · intro b _ hb
          rw [smul_bf, bf_comm, hpair, ite_eq_right (Ne.symm hb), mul_zero]
        · exact fun h => (h (Finset.mem_univ _)).elim
      -- the coefficients of `z⁻¹ y'` on the labels of `C`
      have hexp := expand Q m hC.1.1.1 hC.1.1.2 g (fun x hx => ⟨hg2 x hx, hg3 x hx⟩)
      set v := grp Q z⁻¹ (y' : Q.B →₀ ℝ) with hv
      have hzv : grp Q z v = y' := grp_inv z _
      have hvg (l) : bf Q (g l) v = bf Q (grp Q z (g l)) y' := by rw [← hzv, bf_grp]
      have hzero : ∀ l ∈ C, bf Q (g l) v = 0 := by
        have out : ∀ l ∈ C, l ∉ F → bf Q (g l) v = 0 := fun l hl hlF => by
          rw [hvg]
          exact hF.bw l hl hlF (g l) ⟨hg1 l hl, hg2 l hl⟩ _ y'.2
        have inO : ∀ l ∈ O, bf Q (g l) v = 0 := fun l hl => by rw [hvg]; exact hz ⟨l, hl⟩
        intro l hl
        by_cases hlF : l ∈ F
        · by_cases hlO : l ∈ O
          · exact inO l hlO
          · -- the mate of `l` is in `O`
            have hlL := hF.pf.face.1 l hlF
            have hτF := hF.pf.st l hlF
            have hτO : τ l ∈ O := by
              refine Finset.mem_filter.2 ⟨hτF, ?_⟩
              rw [H.hR.inv l hlL]
              by_contra! h'
              exact hlO (Finset.mem_filter.2 ⟨hlF, h'.le⟩)
            have hτl : τ l ≠ l := fun h' => hlO (h' ▸ hτO)
            -- the root `(s w)⁻¹ z g_l` is orthogonal to `z v_b`, `b ∈ F - τ l`
            have h1 : bf Q (grp Q z (g l)) y' = bf Q (s • grp Q w⁻¹ (grp Q z (g l))) y' := by
              rw [← H.hX.move y'.2 (s • grp Q w⁻¹ (grp Q z (g l))), map_smul, grp_inv, smul_smul, H.hP.ss, one_smul]
            have h2 : ∀ b ∈ F, b ≠ τ l → bf Q (s • grp Q w⁻¹ (grp Q z (g l))) (grp Q z (vec Q m true b)) = 0 := by
              intro b hb hbl
              have hbL := hF.pf.face.1 b hb
              rw [smul_bf, bf_inv, ← bf_smul, H.sw hF.pf hb, bf_smul, bf_grp, hg2 l hl _ (hC.2.1 (hF.pf.st b hb)) fun h' => hbl (by rw [← h', H.hR.inv b hbL]), mul_zero]
            -- `v` is a combination of the vectors of `F - τ l`
            let q := grp Q z⁻¹ (s • grp Q w⁻¹ (grp Q z (g l)))
            have h3 : bf Q (g l) v = bf Q q v := by
              rw [hvg, h1]
              simp only [q]
              rw [bf_inv, hzv]
            rw [h3, hexp q, bf_sum]
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [smul_bf]
            by_cases hxF : x ∈ F
            · by_cases hxl : x = τ l
              · rw [hxl, inO _ hτO, mul_zero]
              · have : bf Q q (vec Q m true x) = 0 := by
                  simp only [q]
                  rw [bf_inv]
                  exact h2 x hxF hxl
                rw [this, zero_div, zero_mul]
            · rw [out x hx hxF, mul_zero]
        · exact out l hl hlF
      have hvz : v = 0 := by
        have h4 : bf Q (∑ i, (0 : ℝ) • (simpleRoot i : Q.B →₀ ℝ)) v = 0 := by simp [bf]
        -- `v` is orthogonal to all walls, which span
        have h5 : ∀ r, bf Q r v = 0 := fun r => by
          rw [hexp r, bf_sum]
          exact Finset.sum_eq_zero fun x hx => by rw [smul_bf, hzero x hx, mul_zero]
        refine perp_full Q m hC.1.1.1 hC.1.1.2 fun y hy => ?_
        rw [bf_comm]
        exact h5 _
      rw [← hzv, hvz, map_zero]
    have h1 : (⟨y, hy⟩ : Yp Q A s w) = ∑ a : O, t a • e a := sub_eq_zero.1 (Subtype.ext hy')
    rw [h1]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have := Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)
  rw [this, Fintype.card_coe]

end Main

end Facets

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK SHL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Orbit

open Classical

variable {Q : CoxFactor} {m : ℕ}

/-- The point vertex of the coded label `x` in the sheet `z`. -/
noncomputable def vx (m : ℕ) (z : Q.G) (x : (Q.B →₀ ℝ) × ℕ) : FUSS.FussVtx Q.B := ⟨(icode Q m x).1, (icode Q m x).2, grp Q z (vec Q m true x)⟩

/-- The placed face of coded labels as a set of point vertices. -/
noncomputable def pc (m : ℕ) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset (FUSS.FussVtx Q.B) := h.image (vx m z)

/-- `W` on points. -/
noncomputable def actQ (w : Q.G) (v : FUSS.FussVtx Q.B) : FUSS.FussVtx Q.B := ⟨v.root, v.colour, grp Q w v.pt⟩

theorem icode_inj (hm : 1 ≤ m) {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (hy : Lab Q m true y) (h1 : (icode Q m x).1 = (icode Q m y).1) (h2 : (icode Q m x).2 = (icode Q m y).2) :
    x = y := by
  have _ := hm
  rw [← cod_code Q m (icode_cod Q m hx), ← cod_code Q m (icode_cod Q m hy), Prod.ext h1 h2]

theorem vx_eq (hm : 1 ≤ m) {x y : (Q.B →₀ ℝ) × ℕ} {z z' : Q.G} (hx : Lab Q m true x) (hy : Lab Q m true y) (h : vx m z x = vx m z' y) :
    x = y ∧ grp Q z (vec Q m true x) = grp Q z' (vec Q m true x) := by
  have h1 := icode_inj hm hx hy (congrArg FUSS.FussVtx.root h) (congrArg FUSS.FussVtx.colour h)
  subst h1
  exact ⟨rfl, congrArg FUSS.FussVtx.pt h⟩

theorem mem_pc {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} {v : FUSS.FussVtx Q.B} : v ∈ pc m h z ↔ ∃ x ∈ h, vx m z x = v := Finset.mem_image

theorem vx_mem (hm : 1 ≤ m) {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hh : ∀ x ∈ h, Lab Q m true x) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) :
    vx m z x ∈ pc m h z' ↔ x ∈ h ∧ grp Q z (vec Q m true x) = grp Q z' (vec Q m true x) := by
  rw [mem_pc]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨h1, h2⟩ := vx_eq hm (hh y hy) hx he
    subst h1
    exact ⟨hy, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, h1, by unfold vx; rw [h2]⟩

theorem pc_sub (hm : 1 ≤ m) {h h' : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hh : ∀ x ∈ h, Lab Q m true x) (hh' : ∀ x ∈ h', Lab Q m true x) :
    pc m h z ⊆ pc m h' z' ↔ h ⊆ h' ∧ ∀ x ∈ h, grp Q z (vec Q m true x) = grp Q z' (vec Q m true x) := by
  constructor
  · intro hs
    have h1 (x) (hx : x ∈ h) := (vx_mem hm hh' (hh x hx)).1 (hs (mem_pc.2 ⟨x, hx, rfl⟩))
    exact ⟨fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨x, hx, rfl⟩ := mem_pc.1 hv
    exact (vx_mem hm hh' (hh x hx)).2 ⟨h1 hx, h2 x hx⟩

theorem pc_congr {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hz : ∀ x ∈ h, grp Q z (vec Q m true x) = grp Q z' (vec Q m true x)) : pc m h z = pc m h z' :=
  Finset.image_congr fun x hx => by unfold vx; rw [hz x hx]

variable {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G}
  {A : Set (Q.B →₀ ℝ)} {w x0 : Q.G} {y1 : Q.B →₀ ℝ}
  {cf : Finset ((Q.B →₀ ℝ) × ℕ) → Finset ((Q.B →₀ ℝ) × ℕ)} {rk : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ}

/-- The map `G` acts on the point vertices by `(a, p) ↦ (τ a, ε_a p)`. -/
def Gpt (m : ℕ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (G : FUSS.FussVtx Q.B → FUSS.FussVtx Q.B) : Prop :=
  ∀ x, Lab Q m true x → ∀ p, G ⟨(icode Q m x).1, (icode Q m x).2, p⟩ = ⟨(icode Q m (τ x)).1, (icode Q m (τ x)).2, ε x • p⟩

/-- `X` is the complex of the placed faces in the flat. -/
def Xpt (m : ℕ) (A : Set (Q.B →₀ ℝ)) (X : Finset (Finset (FUSS.FussVtx Q.B))) : Prop :=
  ∀ t, t ∈ X ↔ ∃ h z, Face Q m true h ∧ (∀ a ∈ h, grp Q z (vec Q m true a) ∈ Fl Q A) ∧ t = pc m h z

section Main

variable (H : Sh m τ c D ord s ε dg A w x0 y1 cf rk) {G : FUSS.FussVtx Q.B → FUSS.FussVtx Q.B} (hG : Gpt m τ ε G) {X : Finset (Finset (FUSS.FussVtx Q.B))} (hX : Xpt m A X)
include H

/-- The atom of a label in a sheet. -/
noncomputable def ato (m : ℕ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (z : Q.G) (a : (Q.B →₀ ℝ) × ℕ) : Finset (FUSS.FussVtx Q.B) := pc m {a, τ a} z

omit H in
include hG in
theorem G_vx {z : Q.G} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) :
    G (actQ w (vx m z x)) = ⟨(icode Q m (τ x)).1, (icode Q m (τ x)).2, ε x • grp Q w (grp Q z (vec Q m true x))⟩ := hG x hx _

theorem st_two {a : (Q.B →₀ ℝ) × ℕ} (ha : Lab Q m true a) : St Q τ ({a, τ a} : Finset ((Q.B →₀ ℝ) × ℕ)) := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [Finset.mem_singleton.1 hx, H.hR.inv a ha]
    exact Finset.mem_insert_self _ _

theorem pf_two {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) {a} (ha : a ∈ h) : PF m τ ε A w {a, τ a} z :=
  hf.sub (st_two H (hf.face.1 a ha)) (Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hf.st a ha)))

include hG in
/-- A placed face is stable exactly when its set of point vertices is stable. -/
theorem stab_iff {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : Face Q m true h) (hY : ∀ a ∈ h, grp Q z (vec Q m true a) ∈ Fl Q A) :
    (pc m h z).image (fun v => G (actQ w v)) = pc m h z ↔ PF m τ ε A w h z := by
  constructor
  · intro he
    have key (a) (ha : a ∈ h) : ∃ b ∈ h, τ a = b ∧ ε a • grp Q w (grp Q z (vec Q m true a)) = grp Q z (vec Q m true b) := by
      have h1 : G (actQ w (vx m z a)) ∈ pc m h z := by
        rw [← he]
        exact Finset.mem_image_of_mem _ (mem_pc.2 ⟨a, ha, rfl⟩)
      obtain ⟨b, hb, hb'⟩ := mem_pc.1 h1
      rw [G_vx hG (hf.1 a ha)] at hb'
      exact ⟨b, hb, (icode_inj H.hm (hf.1 b hb) (H.hR.lab a (hf.1 a ha)) (congrArg FUSS.FussVtx.root hb') (congrArg FUSS.FussVtx.colour hb')).symm, (congrArg FUSS.FussVtx.pt hb').symm⟩
    refine ⟨hf, fun a ha => ?_, hY, fun a ha => ?_⟩
    · obtain ⟨b, hb, h1, _⟩ := key a ha
      exact h1 ▸ hb
    · obtain ⟨b, hb, h1, h2⟩ := key a ha
      rw [h1, h2]
  · intro hp
    have hgx (a) (ha : a ∈ h) : G (actQ w (vx m z a)) = vx m z (τ a) := by
      rw [G_vx hG (hf.1 a ha), hp.sta a ha]
      rfl
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨a, ha, rfl⟩ := mem_pc.1 hu
      rw [hgx a ha]
      exact mem_pc.2 ⟨_, hp.st a ha, rfl⟩
    · intro hv
      obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
      refine Finset.mem_image.2 ⟨vx m z (τ a), mem_pc.2 ⟨_, hp.st a ha, rfl⟩, ?_⟩
      rw [hgx _ (hp.st a ha), H.hR.inv a (hf.1 a ha)]

theorem mem_ato {z z' : Q.G} {a b : (Q.B →₀ ℝ) × ℕ} (ha : Lab Q m true a) (hb : Lab Q m true b) :
    vx m z b ∈ ato m τ z' a ↔ (b = a ∨ b = τ a) ∧ grp Q z (vec Q m true b) = grp Q z' (vec Q m true b) := by
  unfold ato
  rw [vx_mem H.hm (fun x hx => ?_) hb]
  · simp
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.1 hx]; exact H.hR.lab a ha

/-- Two atoms with a common vertex, both of stable faces, are equal. -/
theorem ato_eq {h h' : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hf : PF m τ ε A w h z) (hf' : PF m τ ε A w h' z') {a b} (ha : a ∈ h) (hb : b ∈ h')
    (hv : vx m z a ∈ ato m τ z' b) : ato m τ z a = ato m τ z' b ∧ a ∈ h' ∧ grp Q z (vec Q m true a) = grp Q z' (vec Q m true a) := by
  have haL := hf.face.1 a ha
  have hbL := hf'.face.1 b hb
  obtain ⟨h1, h2⟩ := (mem_ato H hbL haL).1 hv
  have ha' : a ∈ h' := h1.elim (fun h => h ▸ hb) fun h => h ▸ hf'.st b hb
  have h3 : grp Q z (vec Q m true (τ a)) = grp Q z' (vec Q m true (τ a)) := by rw [← hf.sta a ha, h2, hf'.sta a ha']
  have h4 : ({a, τ a} : Finset ((Q.B →₀ ℝ) × ℕ)) = {b, τ b} := by
    rcases h1 with h | h
    · rw [h]
    · rw [h, H.hR.inv b hbL, Finset.pair_comm]
  refine ⟨?_, ha', h2⟩
  unfold ato
  rw [← h4]
  refine pc_congr fun x hx => ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact h2
  · rw [Finset.mem_singleton.1 hx]; exact h3

theorem self_ato {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) {a} (ha : a ∈ h) : vx m z a ∈ ato m τ z a :=
  (mem_ato H (hf.face.1 a ha) (hf.face.1 a ha)).2 ⟨Or.inl rfl, rfl⟩

include hG hX in
/-- The atoms of the orbit complex. -/
theorem atoms_iff (t : Finset (FUSS.FussVtx Q.B)) : t ∈ atoms X (fun v => G (actQ w v)) ↔ ∃ h z, PF m τ ε A w h z ∧ ∃ a ∈ h, t = ato m τ z a := by
  unfold atoms
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨h, z, hf, hY, rfl⟩ := (hX t).1 h1
    have hp := (stab_iff H hG hf hY).1 h3
    obtain ⟨v, hv⟩ := h2
    obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
    have h5 := pf_two H hp ha
    refine ⟨h, z, hp, a, ha, (h4 _ ((hX _).2 ⟨_, z, h5.face, h5.inY, rfl⟩) ?_ ⟨_, self_ato H hp ha⟩ ((stab_iff H hG h5.face h5.inY).2 h5)).symm⟩
    exact Finset.image_subset_image (Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hp.st a ha)))
  · rintro ⟨h, z, hp, a, ha, rfl⟩
    have h5 := pf_two H hp ha
    refine ⟨(hX _).2 ⟨_, z, h5.face, h5.inY, rfl⟩, ⟨_, self_ato H hp ha⟩, (stab_iff H hG h5.face h5.inY).2 h5, fun t ht hts hne hst => ?_⟩
    obtain ⟨h', z', hf', hY', rfl⟩ := (hX t).1 ht
    have hp' := (stab_iff H hG hf' hY').1 hst
    obtain ⟨v, hv⟩ := hne
    obtain ⟨b, hb, rfl⟩ := mem_pc.1 hv
    have h6 := ato_eq H hp' hp hb ha (hts hv)
    refine Finset.Subset.antisymm hts ?_
    rw [← h6.1]
    exact Finset.image_subset_image (Finset.insert_subset hb (Finset.singleton_subset_iff.2 (hp'.st b hb)))

/-- The set of atoms of a placed face. -/
noncomputable def AT (m : ℕ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset (AtomOf (FUSS.FussVtx Q.B)) :=
  h.image fun a => AtomOf.mk (ato m τ z a)

theorem at_union {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) : (AT m τ h z).biUnion AtomOf.val = pc m h z := by
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hv⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.image_subset_image (Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hf.st a ha))) hv
  · intro hv
    obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
    exact ⟨_, Finset.mem_image_of_mem _ ha, self_ato H hf ha⟩

include hG hX in
/-- The faces of the orbit complex are the sets of atoms of the stable placed faces. -/
theorem orbit_iff (Λ : Finset (AtomOf (FUSS.FussVtx Q.B))) : Λ ∈ orbitC X (fun v => G (actQ w v)) ↔ ∃ h z, PF m τ ε A w h z ∧ Λ = AT m τ h z := by
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h, z, hf, hY, he⟩ := (hX _).1 h2
    have hat (t) (ht : t ∈ Λ) : ∃ h' z', PF m τ ε A w h' z' ∧ ∃ a ∈ h', t.val = ato m τ z' a := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 (h1 ht)
      exact (atoms_iff H hG hX u).1 hu
    have hp : PF m τ ε A w h z := by
      refine (stab_iff H hG hf hY).1 ?_
      rw [← he, Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun t ht => ?_
      obtain ⟨h', z', hp', a, ha, hta⟩ := hat t ht
      have h5 := pf_two H hp' ha
      rw [hta]
      exact (stab_iff H hG h5.face h5.inY).2 h5
    refine ⟨h, z, hp, ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨h', z', hp', a, ha, hta⟩ := hat t ht
      have h6 : vx m z' a ∈ pc m h z := by
        rw [← he, Finset.mem_biUnion]
        exact ⟨t, ht, by rw [hta]; exact self_ato H hp' ha⟩
      obtain ⟨h7, h8⟩ := (vx_mem H.hm hp.face.1 (hp'.face.1 a ha)).1 h6
      have h9 := ato_eq H hp' hp ha h7 ((mem_ato H (hp.face.1 a h7) (hp.face.1 a h7)).2 ⟨Or.inl rfl, h8⟩)
      refine Finset.mem_image.2 ⟨a, h7, ?_⟩
      rw [← h9.1, ← hta]
    · intro ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      have h6 : vx m z a ∈ Λ.biUnion AtomOf.val := by rw [he]; exact mem_pc.2 ⟨a, ha, rfl⟩
      obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.1 h6
      obtain ⟨h', z', hp', b, hb, hta⟩ := hat t ht
      rw [hta] at hv
      have h9 := ato_eq H hp hp' ha hb hv
      rw [h9.1, ← hta]
      exact ht
  · rintro ⟨h, z, hp, rfl⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_map.2 ⟨_, (atoms_iff H hG hX _).2 ⟨h, z, hp, a, ha, rfl⟩, rfl⟩
    · rw [at_union H hp]
      exact (hX _).2 ⟨h, z, hp.face, hp.inY, rfl⟩

theorem at_mem {h F : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hf : PF m τ ε A w h z) (hF : PF m τ ε A w F z') {a} (ha : a ∈ h) :
    AtomOf.mk (ato m τ z a) ∈ AT m τ F z' ↔ a ∈ F ∧ grp Q z (vec Q m true a) = grp Q z' (vec Q m true a) := by
  constructor
  · intro h1
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h1
    have h2 : vx m z a ∈ ato m τ z' b := by rw [AtomOf.mk.inj he]; exact self_ato H hf ha
    exact (ato_eq H hf hF ha hb h2).2
  · rintro ⟨h1, h2⟩
    refine Finset.mem_image.2 ⟨a, h1, ?_⟩
    rw [(ato_eq H hf hF ha h1 ((mem_ato H (hf.face.1 a ha) (hf.face.1 a ha)).2 ⟨Or.inl rfl, h2⟩)).1]

include hG hX in
/-- **The orbit complex has an interval shelling by facets with `dim Yp` vertices.** -/
theorem orbit_shell : IsComplex (orbitC X (fun v => G (actQ w v))) ∧ IvShell (orbitC X (fun v => G (actQ w v))) (Module.finrank ℝ (Yp Q A s w)) := by
  have hcx : IsComplex (orbitC X (fun v => G (actQ w v))) := by
    constructor
    · refine (orbit_iff H hG hX _).2 ⟨∅, 1, ⟨⟨by simp, by simp⟩, fun x hx => by simp at hx, by simp, by simp⟩, by simp [AT]⟩
    · intro Λ hΛ Λ' hsub
      obtain ⟨h, z, hp, rfl⟩ := (orbit_iff H hG hX _).1 hΛ
      have hsub' : ∀ a ∈ h.filter (fun a => AtomOf.mk (ato m τ z a) ∈ Λ'), a ∈ h := fun a ha => (Finset.mem_filter.1 ha).1
      have hs : St Q τ (h.filter fun a => AtomOf.mk (ato m τ z a) ∈ Λ') := by
        intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
        refine Finset.mem_filter.2 ⟨hp.st a h1, ?_⟩
        have h3 := ato_eq H hp hp (hp.st a h1) h1 ((mem_ato H (hp.face.1 a h1) (hp.face.1 _ (hp.st a h1))).2 ⟨Or.inr rfl, rfl⟩)
        rw [h3.1]
        exact h2
      refine (orbit_iff H hG hX _).2 ⟨_, z, hp.sub hs hsub', ?_⟩
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hsub ht)
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, ht⟩, rfl⟩
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        exact (Finset.mem_filter.1 ha).2
  refine ⟨hcx, ?_⟩
  -- the facets
  let ι := {p : Finset ((Q.B →₀ ℝ) × ℕ) × Q.G // Fc m τ s ε A w x0 cf p.1 p.2}
  have : Finite ι := by
    let L := (FUSS.labelsM Q.cs m).image (code Q m)
    have hL {x} (hx : Lab Q m true x) : x ∈ L := by
      have h := icode_cod Q m hx
      have h' := cod_code Q m h
      exact Finset.mem_image.2 ⟨_, (mem_labels Q m H.hm).2 (by rw [h']; exact h), h'⟩
    refine Finite.of_injective (fun i : ι => ((⟨i.1.1, Finset.mem_powerset.2 fun x hx => hL (i.2.pf.face.1 x hx)⟩, i.1.2) : L.powerset × Q.G)) ?_
    rintro ⟨⟨F, z⟩, h⟩ ⟨⟨F', z'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)
  let : Fintype ι := Fintype.ofFinite ι
  let Fs (i : ι) := AT m τ i.1.1 i.1.2
  let kk (i : ι) := ky x0 cf rk i.1.1 i.1.2
  let R (i : ι) := (Fs i).filter fun t => ∃ j, kk j < kk i ∧ (Fs i).erase t ⊆ Fs j
  have hsubF {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hp : PF m τ ε A w h z) (j : ι) : AT m τ h z ⊆ Fs j ↔ h ⊆ j.1.1 ∧ ∀ a ∈ h, grp Q z (vec Q m true a) = grp Q j.1.2 (vec Q m true a) := by
    constructor
    · intro h1
      have h2 (a) (ha : a ∈ h) := (at_mem H hp j.2.pf ha).1 (h1 (Finset.mem_image_of_mem _ ha))
      exact ⟨fun a ha => (h2 a ha).1, fun a ha => (h2 a ha).2⟩
    · rintro ⟨h1, h2⟩ t ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      exact (at_mem H hp j.2.pf ha).2 ⟨h1 ha, h2 a ha⟩
  refine shell_of_key _ hcx _ Fs R kk (fun i => ?_) (fun i => (orbit_iff H hG hX _).2 ⟨_, _, i.2.pf, rfl⟩) (fun i => Finset.filter_subset _ _) ?_ ?_ ?_
  · -- the number of atoms
    rw [← H.count i.2]
    have hF := i.2.pf
    have h1 : Fs i = (i.1.1.filter fun a => ord a ≤ ord (τ a)).image fun a => AtomOf.mk (ato m τ i.1.2 a) := by
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        by_cases hle : ord a ≤ ord (τ a)
        · exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hle⟩, rfl⟩
        · refine Finset.mem_image.2 ⟨τ a, Finset.mem_filter.2 ⟨hF.st a ha, ?_⟩, ?_⟩
          · rw [H.hR.inv a (hF.face.1 a ha)]
            omega
          · rw [(ato_eq H hF hF (hF.st a ha) ha ((mem_ato H (hF.face.1 a ha) (hF.face.1 _ (hF.st a ha))).2 ⟨Or.inr rfl, rfl⟩)).1]
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        exact Finset.mem_image.2 ⟨a, (Finset.mem_filter.1 ha).1, rfl⟩
    rw [h1]
    refine Finset.card_image_of_injOn fun a ha b hb he => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    have haL := hF.face.1 a ha1
    have hbL := hF.face.1 b hb1
    have h2 : vx m i.1.2 a ∈ ato m τ i.1.2 b := by
      rw [← AtomOf.mk.inj he]
      exact self_ato H hF ha1
    rcases ((mem_ato H hbL haL).1 h2).1 with h3 | h3
    · exact h3
    · rw [h3, H.hR.inv b hbL, ← h3] at ha2
      rw [← h3] at hb2
      exact H.hO.inj a b haL hbL (le_antisymm ha2 hb2)
  · -- each face lies in a facet
    intro Λ hΛ
    obtain ⟨h, z, hp, rfl⟩ := (orbit_iff H hG hX _).1 hΛ
    obtain ⟨z1, hB, hz1⟩ := exists_base (m := m) x0 h z
    have hp1 := hp.congr hz1
    obtain ⟨ht, _⟩ := H.top hp1 hB
    refine ⟨⟨(_, z1), ht⟩, (hsubF hp _).2 ⟨h_sub_Fh (H.hcf h hp1.face hp1.st).1.2.1, fun a ha => (hz1 a ha).symm⟩⟩
  · intro i Λ hΛ hr
    obtain ⟨t, ht, htΛ⟩ := Finset.not_subset.1 hr
    obtain ⟨_, j, hj, hsub⟩ := Finset.mem_filter.1 ht
    exact ⟨j, hj, fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => htΛ (h ▸ hu), hΛ hu⟩)⟩
  · intro i Λ hΛ hr j hj
    have hF := i.2.pf
    -- the labels of `Λ` in the facet
    set h := i.1.1.filter fun a => AtomOf.mk (ato m τ i.1.2 a) ∈ Λ with hh
    have hhF : h ⊆ i.1.1 := Finset.filter_subset _ _
    have hatτ {a} (ha : a ∈ i.1.1) : ato m τ i.1.2 (τ a) = ato m τ i.1.2 a :=
      (ato_eq H hF hF (hF.st a ha) ha ((mem_ato H (hF.face.1 a ha) (hF.face.1 _ (hF.st a ha))).2 ⟨Or.inr rfl, rfl⟩)).1
    have hs : St Q τ h := by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨hF.st a h1, by rw [hatτ h1]; exact h2⟩
    have hΛe : Λ = AT m τ h i.1.2 := by
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hΛ ht)
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, ht⟩, rfl⟩
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        exact (Finset.mem_filter.1 ha).2
    have hph := hF.sub hs hhF
    obtain ⟨hB, hFe⟩ := H.loc i.2 hhF hs fun o ho hoh F' z' hF' hsub hz hlt => by
      have h1 : AtomOf.mk (ato m τ i.1.2 o) ∈ R i := by
        refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ho, ⟨(F', z'), hF'⟩, hlt, fun t ht => ?_⟩
        obtain ⟨h2, h3⟩ := Finset.mem_erase.1 ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h3
        have ha' : a ∈ (i.1.1.erase o).erase (τ o) := by
          refine Finset.mem_erase.2 ⟨fun h4 => h2 ?_, Finset.mem_erase.2 ⟨fun h4 => h2 (by rw [h4]), ha⟩⟩
          rw [h4, hatτ ho]
        exact (at_mem H hF hF'.pf ha).2 ⟨hsub ha', (hz a ha').symm⟩
      exact hoh (Finset.mem_filter.2 ⟨ho, hr h1⟩)
    rw [hΛe] at hj
    obtain ⟨h1, h2⟩ := (hsubF hph j).1 hj
    rcases H.first hph hB j.2 h1 (fun a ha => (h2 a ha).symm) with ⟨h3, h4⟩ | h3
    · left
      exact Subtype.ext (Prod.ext (h3.trans hFe) h4)
    · right
      rwa [hFe] at h3

end Main

end Orbit

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK SHL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Fix

open Classical

variable {Q : CoxFactor} {m : ℕ}

/-- A generic vector of a subspace. -/
theorem exists_gen (S : Submodule ℝ (Q.B →₀ ℝ)) : ∃ u ∈ S, ∀ r ∈ roots Q.cs, bf Q r u = 0 → ∀ y ∈ S, bf Q r y = 0 := by
  have hfs : (roots Q.cs).Finite := Set.Finite.subset (Set.finite_range fun p : Q.G × Q.B => grp Q p.1 (simpleRoot p.2)) (by
    rintro r ⟨u, i, he⟩
    exact ⟨(u, i), he⟩)
  have hfin : Finite {r : Q.B →₀ ℝ // r ∈ roots Q.cs ∧ ∃ y ∈ S, bf Q r y ≠ 0} :=
    (hfs.subset (t := {r | r ∈ roots Q.cs ∧ ∃ y ∈ S, bf Q r y ≠ 0}) fun r hr => hr.1).to_subtype
  obtain ⟨u, hu, hg⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists S
    (fun r : {r : Q.B →₀ ℝ // r ∈ roots Q.cs ∧ ∃ y ∈ S, bf Q r y ≠ 0} => F16.CoxeterMatrix.geometricForm Q.M r.1) fun r => r.2.2
  refine ⟨u, hu, fun r hr h0 y hy => ?_⟩
  by_contra hne
  exact hg ⟨r, hr, y, hy, hne⟩ h0

/-- **The fixed space of an element is a flat**: a vector orthogonal to all roots orthogonal to the fixed space of `g` is fixed by `g`. -/
theorem fix_flat (g : Q.G) {v : Q.B →₀ ℝ} (hv : ∀ r ∈ roots Q.cs, (∀ u, grp Q g u = u → bf Q r u = 0) → bf Q r v = 0) : grp Q g v = v := by
  obtain ⟨u, hu, hgen⟩ := exists_gen (LinearMap.ker (grp Q g - LinearMap.id))
  have hu' : grp Q g u = u := by rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hu
  obtain ⟨x, hx⟩ := exists_dom Q u
  have hfix : grp Q (x * g * x⁻¹) (grp Q x u) = grp Q x u := by rw [grp_mul, grp_mul, inv_grp, hu']
  have hp := (F9.Glue.fix_iff_mem_parabolic Q.cs (x := grp Q x u) hx (x * g * x⁻¹)).1 hfix
  have key : ∀ y ∈ F9.parabolic Q.cs (F9.wallIndices Q.M (grp Q x u)), grp Q y (grp Q x v) = grp Q x v := by
    intro y hy
    unfold F9.parabolic at hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have h1 : bf Q (simpleRoot i) (grp Q x u) = 0 := hi
      have h2 : bf Q (simpleRoot i) (grp Q x v) = 0 := by
        rw [← bf_inv] at h1 ⊢
        refine hv _ (root_grp Q _ (simpleRoot_mem_roots Q.cs i)) fun t ht => ?_
        exact hgen _ (root_grp Q _ (simpleRoot_mem_roots Q.cs i)) h1 t (by rw [LinearMap.mem_ker, LinearMap.sub_apply, ht]; exact sub_self t)
      have h3 := geometricRepresentation_simple_apply Q.cs i (grp Q x v)
      change grp Q _ _ = _ - (2 * bf Q _ _) • _ at h3
      rw [h3, h2]
      simp
    | one => exact U09b3Aux.one_apply Q _
    | mul a b _ _ ha hb => rw [grp_mul, hb, ha]
    | inv a _ ha =>
      conv_lhs => rw [← ha]
      exact inv_grp a _
  have h4 := key _ hp
  rw [grp_mul, grp_mul, inv_grp] at h4
  have h5 := congrArg (grp Q x⁻¹) h4
  rwa [inv_grp, inv_grp] at h5

variable {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G} {A : Set (Q.B →₀ ℝ)} {w : Q.G}

/-- The setting exists when `w² = 1` on the flat. -/
theorem exists_sh (hm : 1 ≤ m) (hev : Even m) (hR : Rfl Q m τ c D) (hP : Pl Q m τ c D s ε dg) (hA : A ⊆ roots Q.cs) (h1 : ∀ v ∈ Fl Q A, grp Q w v ∈ Fl Q A)
    (h2 : ∀ v ∈ Fl Q A, grp Q w (grp Q w v) = v) : ∃ ord x0 y1 cf rk, Sh m τ c D ord s ε dg A w x0 y1 cf rk := by
  obtain ⟨ord, hO⟩ := hR.exists_od hm
  obtain ⟨x0, y1, hX⟩ := exists_ctx Q hA s w h1 h2
  have hex : ∀ h : Finset ((Q.B →₀ ℝ) × ℕ), ∃ C, Face Q m true h → St Q τ h → Fst Q m τ ord h C ∧ WC Q m C h := by
    intro h
    by_cases hf : Face Q m true h
    · by_cases hs : St Q τ h
      · obtain ⟨C, hC⟩ := hR.exists_fst hm hev hO (Fintype.card Q.B - h.card) h hf hs (by have := face_card Q m hf; omega)
        exact ⟨C, fun _ _ => hC⟩
      · exact ⟨∅, fun _ h' => (hs h').elim⟩
    · exact ⟨∅, fun h' => (hf h').elim⟩
  choose cf hcf using hex
  obtain ⟨rk, hrk⟩ := exists_rank (Q := Q) (ord := ord) hm hO.inj
  exact ⟨ord, x0, y1, cf, rk, hm, hev, hR, hO, hP, hX, hcf, hrk⟩

/-- An orbit complex depends only on the stable faces. -/
theorem orbitC_congr {V : Type*} [LinearOrder V] {X X' : Finset (Finset V)} {g : V → V} (h : ∀ t : Finset V, t.image g = t → (t ∈ X ↔ t ∈ X')) : orbitC X g = orbitC X' g := by
  have hat : atoms X g = atoms X' g := by
    ext t
    unfold atoms
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(h t h3).1 h1, h2, h3, fun u hu hut hne hst => h4 u ((h u hst).2 hu) hut hne hst⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(h t h3).2 h1, h2, h3, fun u hu hut hne hst => h4 u ((h u hst).1 hu) hut hne hst⟩
  unfold orbitC
  rw [hat]
  refine Finset.filter_congr fun Λ hΛ => h _ ?_
  rw [Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun t ht => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 (Finset.mem_powerset.1 hΛ ht)
  exact (Finset.mem_filter.1 hu).2.2.1

/-- **The orbit complex for each `w` that keeps the flat.** -/
theorem sheet_main (hm : 1 ≤ m) (hev : Even m) (hR : Rfl Q m τ c D) (hP : Pl Q m τ c D s ε dg) {G : FUSS.FussVtx Q.B → FUSS.FussVtx Q.B} (hG : Gpt m τ ε G)
    (hA : A ⊆ roots Q.cs) (hY : ∀ v ∈ Fl Q A, grp Q w v ∈ Fl Q A) {X : Finset (Finset (FUSS.FussVtx Q.B))} (hX : Xpt m A X) :
    IsComplex (orbitC X (fun v => G (actQ w v))) ∧ IvShell (orbitC X (fun v => G (actQ w v))) (Module.finrank ℝ (Yp Q A s w)) := by
  -- the flat `Y ∩ Fix(w²)`
  set A1 : Set (Q.B →₀ ℝ) := A ∪ {r | r ∈ roots Q.cs ∧ ∀ u, grp Q w (grp Q w u) = u → bf Q r u = 0} with hA1
  have hw2 : ∀ v ∈ Fl Q A1, grp Q w (grp Q w v) = v := by
    intro v hv
    have := fix_flat (w * w) (v := v) fun r hr hrf => hv r (Or.inr ⟨hr, fun u hu => hrf u (by rw [grp_mul]; exact hu)⟩)
    rwa [grp_mul] at this
  have hFl : ∀ v, v ∈ Fl Q A1 ↔ v ∈ Fl Q A ∧ grp Q w (grp Q w v) = v := by
    intro v
    refine ⟨fun hv => ⟨fun r hr => hv r (Or.inl hr), hw2 v hv⟩, fun hv r hr => ?_⟩
    rcases hr with hr | hr
    · exact hv.1 r hr
    · exact hr.2 v hv.2
  have hA1r : A1 ⊆ roots Q.cs := Set.union_subset hA fun r hr => hr.1
  have hY1 : ∀ v ∈ Fl Q A1, grp Q w v ∈ Fl Q A1 := fun v hv => by
    obtain ⟨h1, h2⟩ := (hFl v).1 hv
    exact (hFl _).2 ⟨hY v h1, by rw [h2]⟩
  have hYp : Yp Q A1 s w = Yp Q A s w := by
    ext v
    rw [mem_yp, mem_yp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((hFl v).1 h1).1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(hFl v).2 ⟨h1, ?_⟩, h2⟩
      have h3 : grp Q w v = s • v := by
        conv_rhs => rw [← h2, smul_smul, hP.ss, one_smul]
      rw [h3, map_smul, h3, smul_smul, hP.ss, one_smul]
  obtain ⟨ord, x0, y1, cf, rk, H⟩ := exists_sh hm hev hR hP hA1r hY1 hw2
  let X1 := X.filter fun t => ∀ v ∈ t, v.pt ∈ Fl Q A1
  have hX1 : Xpt m A1 X1 := by
    intro t
    rw [Finset.mem_filter, hX]
    constructor
    · rintro ⟨⟨h, z, hf, _, rfl⟩, h2⟩
      exact ⟨h, z, hf, fun a ha => h2 _ (mem_pc.2 ⟨a, ha, rfl⟩), rfl⟩
    · rintro ⟨h, z, hf, h1, rfl⟩
      refine ⟨⟨h, z, hf, fun a ha => ((hFl _).1 (h1 a ha)).1, rfl⟩, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
      exact h1 a ha
  have hEq : orbitC X (fun v => G (actQ w v)) = orbitC X1 (fun v => G (actQ w v)) := by
    refine orbitC_congr fun t hst => ⟨fun ht => ?_, fun ht => (Finset.mem_filter.1 ht).1⟩
    refine Finset.mem_filter.2 ⟨ht, fun v hv => ?_⟩
    obtain ⟨h, z, hf, hYh, rfl⟩ := (hX t).1 ht
    obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
    have haL := hf.1 a ha
    -- apply the map twice
    have hmem : ∀ v ∈ pc m h z, G (actQ w v) ∈ pc m h z := fun v hv => by
      have := Finset.mem_image_of_mem (fun v => G (actQ w v)) hv
      rwa [hst] at this
    have h1 := hmem _ (hmem _ hv)
    have h2 : G (actQ w (vx m z a)) = ⟨(icode Q m (τ a)).1, (icode Q m (τ a)).2, ε a • grp Q w (grp Q z (vec Q m true a))⟩ := hG a haL _
    have h3 : G (actQ w (G (actQ w (vx m z a)))) = ⟨(icode Q m a).1, (icode Q m a).2, grp Q w (grp Q w (grp Q z (vec Q m true a)))⟩ := by
      rw [h2]
      have h4 := hG (τ a) (hR.lab a haL) (grp Q w (ε a • grp Q w (grp Q z (vec Q m true a))))
      rw [hR.inv a haL, hP.et a haL] at h4
      refine h4.trans ?_
      rw [map_smul, smul_smul, hP.ee a haL, one_smul]
    rw [h3] at h1
    obtain ⟨b, hb, he⟩ := mem_pc.1 h1
    have h5 := icode_inj hm (hf.1 b hb) haL (congrArg FUSS.FussVtx.root he) (congrArg FUSS.FussVtx.colour he)
    subst h5
    exact (hFl _).2 ⟨hYh b hb, (congrArg FUSS.FussVtx.pt he).symm⟩
  have := orbit_shell H hG hX1
  rw [← hYp, hEq]
  exact this

end Fix

section Bridge

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}

include hχ in
theorem qf_colour (i : Q.B) : Q.chi.colour i = !χ.colour i := by rw [hχ]; rfl

include hχ in
/-- The vector of a label. -/
theorem L_lam (a : Q.B →₀ ℝ) (hm : 1 ≤ m) : L Q true a = TWU.lamV χ a := by
  obtain ⟨C, hC, hc, _⟩ := P1MK.pure Q m hm _ true ∅ ⟨by simp, by simp⟩ rfl
  rw [← sub_eq_zero]
  refine perp_full Q m hC hc fun y _ => ?_
  rw [bf_comm, bf_expand]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : bf Q (simpleRoot i) (L Q true a) = bf Q (simpleRoot i) (TWU.lamV χ a) := by
    have h2 : 2 * bf Q (simpleRoot i) (TWU.lamV χ a) = a i * TWU.epsCol χ i := LD1Aux.lam_pair Q.cs χ a i
    rw [L_pair]
    have hc := qf_colour Q hχ i
    rw [hc]
    unfold TWU.epsCol at h2
    cases h3 : χ.colour i <;> simp [h3] at h2 ⊢ <;> linarith
  rw [sub_eq_add_neg, bf_add, bf_neg, h1, add_neg_cancel, mul_zero]

include hχ in
theorem vec_code (hm : 1 ≤ m) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : vec Q m true x = P1OF.lamL χ (icode Q m x) := by
  unfold vec P1OF.lamL icode
  split_ifs with h
  · exact L_lam Q hχ x.1 hm
  · rw [← L_neg]
    exact L_lam Q hχ (-x.1) hm

include hχ in
theorem gammaP_eq : P1OF.gammaP χ m = FUSS.gammaM Q.chi m := by rw [hχ]; exact P1MKB.gammaP_eq_gammaM_swap χ m

include hχ in

theorem mem_cpfL (hm : 1 ≤ m) (t : Finset (FUSS.FussVtx Q.B)) :
    t ∈ P1OF.cpfL Q.cs χ m ↔ ∃ h z, Face Q m true h ∧ t = pc m h z := by
  have hic {x} (hx : Lab Q m true x) : icode Q m x ∈ FUSS.labelsM Q.cs m ∧ code Q m (icode Q m x) = x := by
    have h := icode_cod Q m hx
    have h' := cod_code Q m h
    exact ⟨(mem_labels Q m hm).2 (by rw [h']; exact h), h'⟩
  have hpf (h : Finset ((Q.B →₀ ℝ) × ℕ)) (hh : ∀ x ∈ h, Lab Q m true x) (z : Q.G) : P1OF.pf χ (h.image (icode Q m)) z = pc m h z := by
    unfold P1OF.pf pc
    rw [Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply, vx]
    rw [vec_code Q hχ hm (hh x hx)]
    rfl
  have himg {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : ∀ x ∈ g, Lab Q m true x) : (g.image (icode Q m)).image (code Q m) = g := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := g)]
    exact Finset.image_congr fun z hz => (hic (hg z hz)).2
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  unfold P1OF.cpfL
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨f, z⟩, hp, rfl⟩
    have hf := (Finset.mem_product.1 hp).1
    dsimp only at hf ⊢
    rw [gammaP_eq Q hχ] at hf
    obtain ⟨h1, h2⟩ := (mem_gamma Q m hm).1 hf
    refine ⟨f.image (code Q m), z, h2, ?_⟩
    rw [← hpf _ h2.1, Finset.image_image]
    congr 1
    conv_lhs => rw [← Finset.image_id (s := f)]
    exact Finset.image_congr fun a ha => (cod_icode Q m ((mem_labels Q m hm).1 (h1 a ha))).symm
  · rintro ⟨h, z, hf, rfl⟩
    refine ⟨(h.image (icode Q m), z), Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩, hpf h hf.1 z⟩
    dsimp only
    rw [gammaP_eq Q hχ]
    refine (mem_gamma Q m hm).2 ⟨fun a ha => ?_, by rw [himg hf.1]; exact hf⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact (hic (hf.1 x hx)).1

theorem flat_eq (A : Set (Q.B →₀ ℝ)) : R3EVEN.flat Q.M A = Fl Q A := rfl

theorem eig_eq (A : Set (Q.B →₀ ℝ)) (s : ℝ) (w : Q.G) : R3EVEN.eigY Q.cs A s w = Yp Q A s w := rfl

include hχ in
theorem xpt_cpfmY (hm : 1 ≤ m) (A : Set (Q.B →₀ ℝ)) : Xpt m A (R3EVEN.cpfmY Q.cs χ m A) := by
  intro t
  unfold R3EVEN.cpfmY
  rw [Finset.mem_filter, mem_cpfL Q hχ hm]
  constructor
  · rintro ⟨⟨h, z, hf, rfl⟩, h2⟩
    exact ⟨h, z, hf, fun a ha => h2 _ (mem_pc.2 ⟨a, ha, rfl⟩), rfl⟩
  · rintro ⟨h, z, hf, h1, rfl⟩
    refine ⟨⟨h, z, hf, rfl⟩, fun v hv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
    exact h1 a ha

include hχ in
/-- The final form for a reflection given by coded data. -/
theorem final (hm : 1 ≤ m) (hev : Even m) {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
    {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G} (hR : Rfl Q m τ c D) (hP : Pl Q m τ c D s ε dg)
    {G : FUSS.FussVtx Q.B → FUSS.FussVtx Q.B} (hG : Gpt m τ ε G) {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) {w : Q.G}
    (hY : ∀ v ∈ R3EVEN.flat Q.M A, CoxeterSystem.geometricRepresentation Q.cs w v ∈ R3EVEN.flat Q.M A) :
    R3EVEN.PureShell (R3EVEN.KG Q.cs χ m G A w) (Module.finrank ℝ (R3EVEN.eigY Q.cs A s w)) := by
  have h := sheet_main hm hev hR hP hG hA hY (xpt_cpfmY Q hχ hm A)
  have h1 := SHCM.unitProof_SHCM.{0, 0}.1 _ _ _ h.1 h.2
  exact ⟨h.1, h1.1, h1.2, h.2⟩

include hχ in
/-- `S` on the point vertices, in the coded model. -/
theorem gpt_S (hm : 1 ≤ m) : Gpt m (tS Q m) (eS Q m) (R3EVEN.fuS χ m) := by
  intro x hx p
  have npos (b : Q.B →₀ ℝ) (hb : IsPosRoot Q b) (i : Q.B) : b ≠ -simpleRoot i := fun he => neg_not_pos Q i (he ▸ hb)
  have nn (i j : Q.B) (h : (-simpleRoot i : Q.B →₀ ℝ) = -simpleRoot j) : i = j := simple_inj Q (neg_injective h)
  rcases lab3 Q m hx with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · -- the class `K`
    have hi' : χ.colour i = false := by have h := qf_colour Q hχ i; rw [hi] at h; simpa using h.symm
    have hs : Snd Q (simpleRoot i) := ⟨i, hi, rfl⟩
    rw [tS_snd Q m hi hc]
    by_cases h0 : c = 0
    · subst h0
      have e1 : icode Q m (simpleRoot i, 0) = (-simpleRoot i, 1) := by unfold icode; rw [ite_eq_right (by simp)]
      have e2 : icode Q m (simpleRoot i, m - 0) = (simpleRoot i, m) := by unfold icode; rw [ite_eq_left (by dsimp only; omega)]; rfl
      have e3 : eS Q m (simpleRoot i, 0) = -1 := by unfold eS; rw [ite_eq_right (by dsimp only; omega)]
      rw [e1, e2, e3]
      unfold R3EVEN.fuS
      rw [ite_eq_left (show ∃ i', χ.colour i' = false ∧ (-simpleRoot i : Q.B →₀ ℝ) = -simpleRoot i' from ⟨i, hi', rfl⟩)]
      simp
    · have e1 : icode Q m (simpleRoot i, c) = (simpleRoot i, c) := by unfold icode; rw [ite_eq_left (by dsimp only; omega)]
      have b1 : ¬ ∃ i', χ.colour i' = false ∧ (simpleRoot i : Q.B →₀ ℝ) = -simpleRoot i' := fun ⟨i', _, h⟩ => npos _ (simple_pos Q i) i' h
      have b2 : ¬ ∃ i', χ.colour i' = true ∧ (simpleRoot i : Q.B →₀ ℝ) = -simpleRoot i' := fun ⟨i', _, h⟩ => npos _ (simple_pos Q i) i' h
      have b3 : ∃ i', χ.colour i' = false ∧ (simpleRoot i : Q.B →₀ ℝ) = simpleRoot i' := ⟨i, hi', rfl⟩
      rw [e1]
      unfold R3EVEN.fuS
      dsimp only
      rw [ite_eq_right b1, ite_eq_right b2, ite_eq_left b3]
      by_cases hcm : c < m
      · have e2 : icode Q m (simpleRoot i, m - c) = (simpleRoot i, m - c) := by unfold icode; rw [ite_eq_left (by dsimp only; omega)]
        have e3 : eS Q m (simpleRoot i, c) = 1 := by unfold eS; rw [ite_eq_left (Or.inr ⟨hs, h0, by dsimp only; omega⟩)]
        rw [ite_eq_left hcm, e2, e3, one_smul]
      · have hcm' : c = m := by omega
        have e2 : icode Q m (simpleRoot i, m - c) = (-simpleRoot i, 1) := by
          unfold icode; rw [ite_eq_right (by dsimp only; omega)]
        have e3 : eS Q m (simpleRoot i, c) = -1 := by unfold eS; rw [ite_eq_right (by dsimp only; omega)]
        rw [ite_eq_right hcm, e2, e3, neg_one_smul]
  · -- `-α_j`
    have hj' : χ.colour j = true := by have h := qf_colour Q hχ j; by_contra h'; exact hj (by rw [h]; simpa using h')
    have e1 : icode Q m (simpleRoot j, m + 1) = (-simpleRoot j, 1) := by unfold icode; rw [ite_eq_right (by dsimp only; omega)]
    have e3 : eS Q m (simpleRoot j, m + 1) = 1 := by unfold eS; rw [ite_eq_left (Or.inl rfl)]
    have b1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : Q.B →₀ ℝ) = -simpleRoot i' := fun ⟨i', h', h⟩ => by rw [nn _ _ h, h'] at hj'; exact absurd hj' (by decide)
    rw [tS_last, e1, e3, one_smul]
    unfold R3EVEN.fuS
    dsimp only
    rw [ite_eq_right b1, ite_eq_left (show ∃ i', χ.colour i' = true ∧ (-simpleRoot j : Q.B →₀ ℝ) = -simpleRoot i' from ⟨j, hj', rfl⟩)]
  · -- the other labels
    have e1 : icode Q m (b, c) = (b, c) := by unfold icode; rw [ite_eq_left ⟨h1, h2⟩]
    have e2 : icode Q m (col Q true b, m + 1 - c) = (col Q true b, m + 1 - c) := by unfold icode; rw [ite_eq_left (by dsimp only; omega)]
    have e3 : eS Q m (b, c) = -1 := by
      unfold eS
      rw [ite_eq_right (by rintro (h | ⟨h, _⟩); · dsimp only at h; omega
                           · exact hf h)]
    have b1 : ¬ ∃ i', χ.colour i' = false ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos _ hb i' h
    have b2 : ¬ ∃ i', χ.colour i' = true ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos _ hb i' h
    have b3 : ¬ ∃ i', χ.colour i' = false ∧ b = simpleRoot i' := fun ⟨i', h', h⟩ => hf ⟨i', by rw [qf_colour Q hχ i', h']; rfl, h⟩
    rw [tS_ord Q m hf h2, e1, e2, e3, neg_one_smul]
    unfold R3EVEN.fuS
    dsimp only
    rw [ite_eq_right b1, ite_eq_right b2, ite_eq_right b3]
    have h3 : Q.chi.prod true = χ.prod false := by rw [hχ]; exact P1MKB.swapC_prod χ true
    have h4 : col Q true b = CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b := by rw [← h3]; rfl
    rw [h4]

end Bridge

theorem r3_S : R3EVEN.R3_S := by
  intro B W _ _ M _ _ cs hirr χ m hm hev A hA w hY
  let Q := CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  exact final Q (χ := χ) rfl hm hev (rfl_S Q m hm hev) (pl_S Q m hm hev) (gpt_S Q rfl hm) hA hY

end HXR3EVENAux

namespace HXR3EVENAux.K

open HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK SHL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Orbit

open Classical

variable {Q : CoxFactor} {m : ℕ}

/-- The point vertex of the coded label `x` in the sheet `z`. -/
noncomputable def vx (m : ℕ) (κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (σ : (Q.B →₀ ℝ) × ℕ → ℝ) (z : Q.G) (x : (Q.B →₀ ℝ) × ℕ) : FUSS.FussVtx Q.B :=
  ⟨(κ x).1, (κ x).2, σ x • grp Q z (vec Q m true x)⟩

/-- The placed face of coded labels as a set of point vertices. -/
noncomputable def pc (m : ℕ) (κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (σ : (Q.B →₀ ℝ) × ℕ → ℝ) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset (FUSS.FussVtx Q.B) := h.image (vx m κ σ z)

variable {κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {σ : (Q.B →₀ ℝ) × ℕ → ℝ}

/-- `κ` is injective on the labels and `σ = ±1`. -/
structure Cd (m : ℕ) (κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (σ : (Q.B →₀ ℝ) × ℕ → ℝ) : Prop where
  inj : ∀ x y, Lab Q m true x → Lab Q m true y → κ x = κ y → x = y
  sq : ∀ x, Lab Q m true x → σ x * σ x = 1

theorem Cd.cancel (hK : Cd m κ σ) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) {a b : Q.B →₀ ℝ} (h : σ x • a = σ x • b) : a = b := by
  have h0 : σ x ≠ 0 := fun h => by have := hK.sq x hx; rw [h, zero_mul] at this; norm_num at this
  exact smul_right_injective _ h0 h

theorem vx_eq (hK : Cd m κ σ) {x y : (Q.B →₀ ℝ) × ℕ} {z z' : Q.G} (hx : Lab Q m true x) (hy : Lab Q m true y) (h : vx m κ σ z x = vx m κ σ z' y) :
    x = y ∧ grp Q z (vec Q m true x) = grp Q z' (vec Q m true x) := by
  have h1 := hK.inj x y hx hy (Prod.ext (congrArg FUSS.FussVtx.root h) (congrArg FUSS.FussVtx.colour h))
  subst h1
  exact ⟨rfl, hK.cancel hx (congrArg FUSS.FussVtx.pt h)⟩

theorem mem_pc {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} {v : FUSS.FussVtx Q.B} : v ∈ pc m κ σ h z ↔ ∃ x ∈ h, vx m κ σ z x = v := Finset.mem_image

theorem vx_mem (hK : Cd m κ σ) {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hh : ∀ x ∈ h, Lab Q m true x) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) :
    vx m κ σ z x ∈ pc m κ σ h z' ↔ x ∈ h ∧ grp Q z (vec Q m true x) = grp Q z' (vec Q m true x) := by
  rw [mem_pc]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨h1, h2⟩ := vx_eq hK (hh y hy) hx he
    subst h1
    exact ⟨hy, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, h1, by unfold vx; rw [h2]⟩

theorem pc_sub (hK : Cd m κ σ) {h h' : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hh : ∀ x ∈ h, Lab Q m true x) (hh' : ∀ x ∈ h', Lab Q m true x) :
    pc m κ σ h z ⊆ pc m κ σ h' z' ↔ h ⊆ h' ∧ ∀ x ∈ h, grp Q z (vec Q m true x) = grp Q z' (vec Q m true x) := by
  constructor
  · intro hs
    have h1 (x) (hx : x ∈ h) := (vx_mem hK hh' (hh x hx)).1 (hs (mem_pc.2 ⟨x, hx, rfl⟩))
    exact ⟨fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨x, hx, rfl⟩ := mem_pc.1 hv
    exact (vx_mem hK hh' (hh x hx)).2 ⟨h1 hx, h2 x hx⟩

theorem pc_congr {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hz : ∀ x ∈ h, grp Q z (vec Q m true x) = grp Q z' (vec Q m true x)) : pc m κ σ h z = pc m κ σ h z' :=
  Finset.image_congr fun x hx => by unfold vx; rw [hz x hx]

variable {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G}
  {A : Set (Q.B →₀ ℝ)} {w x0 : Q.G} {y1 : Q.B →₀ ℝ}
  {cf : Finset ((Q.B →₀ ℝ) × ℕ) → Finset ((Q.B →₀ ℝ) × ℕ)} {rk : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ}

/-- The map `G` acts on the point vertices by `(a, p) ↦ (τ a, ε_a p)`. -/
def Gpt (m : ℕ) (κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (σ : (Q.B →₀ ℝ) × ℕ → ℝ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (G : FUSS.FussVtx Q.B → FUSS.FussVtx Q.B) : Prop :=
  ∀ x, Lab Q m true x → ∀ p, G ⟨(κ x).1, (κ x).2, σ x • p⟩ = ⟨(κ (τ x)).1, (κ (τ x)).2, σ (τ x) • ε x • p⟩

/-- `X` is the complex of the placed faces in the flat. -/
def Xpt (m : ℕ) (κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (σ : (Q.B →₀ ℝ) × ℕ → ℝ) (A : Set (Q.B →₀ ℝ)) (X : Finset (Finset (FUSS.FussVtx Q.B))) : Prop :=
  ∀ t, t ∈ X ↔ ∃ h z, Face Q m true h ∧ (∀ a ∈ h, grp Q z (vec Q m true a) ∈ Fl Q A) ∧ t = pc m κ σ h z

section Main

variable (hK : Cd m κ σ) (H : Sh m τ c D ord s ε dg A w x0 y1 cf rk) {G : FUSS.FussVtx Q.B → FUSS.FussVtx Q.B} (hG : Gpt m κ σ τ ε G) {X : Finset (Finset (FUSS.FussVtx Q.B))} (hX : Xpt m κ σ A X)
include hK H

/-- The atom of a label in a sheet. -/
noncomputable def ato (m : ℕ) (κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (σ : (Q.B →₀ ℝ) × ℕ → ℝ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (z : Q.G) (a : (Q.B →₀ ℝ) × ℕ) : Finset (FUSS.FussVtx Q.B) := pc m κ σ {a, τ a} z

omit hK H in
include hG in
theorem G_vx {z : Q.G} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) :
    G (actQ w (vx m κ σ z x)) = ⟨(κ (τ x)).1, (κ (τ x)).2, σ (τ x) • ε x • grp Q w (grp Q z (vec Q m true x))⟩ := by
  have h := hG x hx (grp Q w (grp Q z (vec Q m true x)))
  rw [← h]
  unfold actQ vx
  dsimp only
  rw [map_smul]

theorem st_two {a : (Q.B →₀ ℝ) × ℕ} (ha : Lab Q m true a) : St Q τ ({a, τ a} : Finset ((Q.B →₀ ℝ) × ℕ)) := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [Finset.mem_singleton.1 hx, H.hR.inv a ha]
    exact Finset.mem_insert_self _ _

theorem pf_two {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) {a} (ha : a ∈ h) : PF m τ ε A w {a, τ a} z :=
  hf.sub (st_two hK H (hf.face.1 a ha)) (Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hf.st a ha)))

include hG in
/-- A placed face is stable exactly when its set of point vertices is stable. -/
theorem stab_iff {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : Face Q m true h) (hY : ∀ a ∈ h, grp Q z (vec Q m true a) ∈ Fl Q A) :
    (pc m κ σ h z).image (fun v => G (actQ w v)) = pc m κ σ h z ↔ PF m τ ε A w h z := by
  constructor
  · intro he
    have key (a) (ha : a ∈ h) : ∃ b ∈ h, τ a = b ∧ ε a • grp Q w (grp Q z (vec Q m true a)) = grp Q z (vec Q m true b) := by
      have h1 : G (actQ w (vx m κ σ z a)) ∈ pc m κ σ h z := by
        rw [← he]
        exact Finset.mem_image_of_mem _ (mem_pc.2 ⟨a, ha, rfl⟩)
      obtain ⟨b, hb, hb'⟩ := mem_pc.1 h1
      rw [G_vx hG (hf.1 a ha)] at hb'
      have hab : τ a = b := (hK.inj b (τ a) (hf.1 b hb) (H.hR.lab a (hf.1 a ha)) (Prod.ext (congrArg FUSS.FussVtx.root hb') (congrArg FUSS.FussVtx.colour hb'))).symm
      refine ⟨b, hb, hab, ?_⟩
      have h2 : σ b • grp Q z (vec Q m true b) = σ (τ a) • ε a • grp Q w (grp Q z (vec Q m true a)) := congrArg FUSS.FussVtx.pt hb'
      rw [hab] at h2
      exact (hK.cancel (hf.1 b hb) h2).symm
    refine ⟨hf, fun a ha => ?_, hY, fun a ha => ?_⟩
    · obtain ⟨b, hb, h1, _⟩ := key a ha
      exact h1 ▸ hb
    · obtain ⟨b, hb, h1, h2⟩ := key a ha
      rw [h1, h2]
  · intro hp
    have hgx (a) (ha : a ∈ h) : G (actQ w (vx m κ σ z a)) = vx m κ σ z (τ a) := by
      rw [G_vx hG (hf.1 a ha), hp.sta a ha]
      rfl
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨a, ha, rfl⟩ := mem_pc.1 hu
      rw [hgx a ha]
      exact mem_pc.2 ⟨_, hp.st a ha, rfl⟩
    · intro hv
      obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
      refine Finset.mem_image.2 ⟨vx m κ σ z (τ a), mem_pc.2 ⟨_, hp.st a ha, rfl⟩, ?_⟩
      rw [hgx _ (hp.st a ha), H.hR.inv a (hf.1 a ha)]

theorem mem_ato {z z' : Q.G} {a b : (Q.B →₀ ℝ) × ℕ} (ha : Lab Q m true a) (hb : Lab Q m true b) :
    vx m κ σ z b ∈ ato m κ σ τ z' a ↔ (b = a ∨ b = τ a) ∧ grp Q z (vec Q m true b) = grp Q z' (vec Q m true b) := by
  unfold ato
  rw [vx_mem hK (fun x hx => ?_) hb]
  · simp
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.1 hx]; exact H.hR.lab a ha

/-- Two atoms with a common vertex, both of stable faces, are equal. -/
theorem ato_eq {h h' : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hf : PF m τ ε A w h z) (hf' : PF m τ ε A w h' z') {a b} (ha : a ∈ h) (hb : b ∈ h')
    (hv : vx m κ σ z a ∈ ato m κ σ τ z' b) : ato m κ σ τ z a = ato m κ σ τ z' b ∧ a ∈ h' ∧ grp Q z (vec Q m true a) = grp Q z' (vec Q m true a) := by
  have haL := hf.face.1 a ha
  have hbL := hf'.face.1 b hb
  obtain ⟨h1, h2⟩ := (mem_ato hK H hbL haL).1 hv
  have ha' : a ∈ h' := h1.elim (fun h => h ▸ hb) fun h => h ▸ hf'.st b hb
  have h3 : grp Q z (vec Q m true (τ a)) = grp Q z' (vec Q m true (τ a)) := by rw [← hf.sta a ha, h2, hf'.sta a ha']
  have h4 : ({a, τ a} : Finset ((Q.B →₀ ℝ) × ℕ)) = {b, τ b} := by
    rcases h1 with h | h
    · rw [h]
    · rw [h, H.hR.inv b hbL, Finset.pair_comm]
  refine ⟨?_, ha', h2⟩
  unfold ato
  rw [← h4]
  refine pc_congr fun x hx => ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact h2
  · rw [Finset.mem_singleton.1 hx]; exact h3

theorem self_ato {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) {a} (ha : a ∈ h) : vx m κ σ z a ∈ ato m κ σ τ z a :=
  (mem_ato hK H (hf.face.1 a ha) (hf.face.1 a ha)).2 ⟨Or.inl rfl, rfl⟩

include hG hX in
/-- The atoms of the orbit complex. -/
theorem atoms_iff (t : Finset (FUSS.FussVtx Q.B)) : t ∈ atoms X (fun v => G (actQ w v)) ↔ ∃ h z, PF m τ ε A w h z ∧ ∃ a ∈ h, t = ato m κ σ τ z a := by
  unfold atoms
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨h, z, hf, hY, rfl⟩ := (hX t).1 h1
    have hp := (stab_iff hK H hG hf hY).1 h3
    obtain ⟨v, hv⟩ := h2
    obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
    have h5 := pf_two hK H hp ha
    refine ⟨h, z, hp, a, ha, (h4 _ ((hX _).2 ⟨_, z, h5.face, h5.inY, rfl⟩) ?_ ⟨_, self_ato hK H hp ha⟩ ((stab_iff hK H hG h5.face h5.inY).2 h5)).symm⟩
    exact Finset.image_subset_image (Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hp.st a ha)))
  · rintro ⟨h, z, hp, a, ha, rfl⟩
    have h5 := pf_two hK H hp ha
    refine ⟨(hX _).2 ⟨_, z, h5.face, h5.inY, rfl⟩, ⟨_, self_ato hK H hp ha⟩, (stab_iff hK H hG h5.face h5.inY).2 h5, fun t ht hts hne hst => ?_⟩
    obtain ⟨h', z', hf', hY', rfl⟩ := (hX t).1 ht
    have hp' := (stab_iff hK H hG hf' hY').1 hst
    obtain ⟨v, hv⟩ := hne
    obtain ⟨b, hb, rfl⟩ := mem_pc.1 hv
    have h6 := ato_eq hK H hp' hp hb ha (hts hv)
    refine Finset.Subset.antisymm hts ?_
    rw [← h6.1]
    exact Finset.image_subset_image (Finset.insert_subset hb (Finset.singleton_subset_iff.2 (hp'.st b hb)))

/-- The set of atoms of a placed face. -/
noncomputable def AT (m : ℕ) (κ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (σ : (Q.B →₀ ℝ) × ℕ → ℝ) (τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset (AtomOf (FUSS.FussVtx Q.B)) :=
  h.image fun a => AtomOf.mk (ato m κ σ τ z a)

theorem at_union {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hf : PF m τ ε A w h z) : (AT m κ σ τ h z).biUnion AtomOf.val = pc m κ σ h z := by
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hv⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.image_subset_image (Finset.insert_subset ha (Finset.singleton_subset_iff.2 (hf.st a ha))) hv
  · intro hv
    obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
    exact ⟨_, Finset.mem_image_of_mem _ ha, self_ato hK H hf ha⟩

include hG hX in
/-- The faces of the orbit complex are the sets of atoms of the stable placed faces. -/
theorem orbit_iff (Λ : Finset (AtomOf (FUSS.FussVtx Q.B))) : Λ ∈ orbitC X (fun v => G (actQ w v)) ↔ ∃ h z, PF m τ ε A w h z ∧ Λ = AT m κ σ τ h z := by
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h, z, hf, hY, he⟩ := (hX _).1 h2
    have hat (t) (ht : t ∈ Λ) : ∃ h' z', PF m τ ε A w h' z' ∧ ∃ a ∈ h', t.val = ato m κ σ τ z' a := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 (h1 ht)
      exact (atoms_iff hK H hG hX u).1 hu
    have hp : PF m τ ε A w h z := by
      refine (stab_iff hK H hG hf hY).1 ?_
      rw [← he, Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun t ht => ?_
      obtain ⟨h', z', hp', a, ha, hta⟩ := hat t ht
      have h5 := pf_two hK H hp' ha
      rw [hta]
      exact (stab_iff hK H hG h5.face h5.inY).2 h5
    refine ⟨h, z, hp, ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨h', z', hp', a, ha, hta⟩ := hat t ht
      have h6 : vx m κ σ z' a ∈ pc m κ σ h z := by
        rw [← he, Finset.mem_biUnion]
        exact ⟨t, ht, by rw [hta]; exact self_ato hK H hp' ha⟩
      obtain ⟨h7, h8⟩ := (vx_mem hK hp.face.1 (hp'.face.1 a ha)).1 h6
      have h9 := ato_eq hK H hp' hp ha h7 ((mem_ato hK H (hp.face.1 a h7) (hp.face.1 a h7)).2 ⟨Or.inl rfl, h8⟩)
      refine Finset.mem_image.2 ⟨a, h7, ?_⟩
      rw [← h9.1, ← hta]
    · intro ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      have h6 : vx m κ σ z a ∈ Λ.biUnion AtomOf.val := by rw [he]; exact mem_pc.2 ⟨a, ha, rfl⟩
      obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.1 h6
      obtain ⟨h', z', hp', b, hb, hta⟩ := hat t ht
      rw [hta] at hv
      have h9 := ato_eq hK H hp hp' ha hb hv
      rw [h9.1, ← hta]
      exact ht
  · rintro ⟨h, z, hp, rfl⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_map.2 ⟨_, (atoms_iff hK H hG hX _).2 ⟨h, z, hp, a, ha, rfl⟩, rfl⟩
    · rw [at_union hK H hp]
      exact (hX _).2 ⟨h, z, hp.face, hp.inY, rfl⟩

theorem at_mem {h F : Finset ((Q.B →₀ ℝ) × ℕ)} {z z' : Q.G} (hf : PF m τ ε A w h z) (hF : PF m τ ε A w F z') {a} (ha : a ∈ h) :
    AtomOf.mk (ato m κ σ τ z a) ∈ AT m κ σ τ F z' ↔ a ∈ F ∧ grp Q z (vec Q m true a) = grp Q z' (vec Q m true a) := by
  constructor
  · intro h1
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h1
    have h2 : vx m κ σ z a ∈ ato m κ σ τ z' b := by rw [AtomOf.mk.inj he]; exact self_ato hK H hf ha
    exact (ato_eq hK H hf hF ha hb h2).2
  · rintro ⟨h1, h2⟩
    refine Finset.mem_image.2 ⟨a, h1, ?_⟩
    rw [(ato_eq hK H hf hF ha h1 ((mem_ato hK H (hf.face.1 a ha) (hf.face.1 a ha)).2 ⟨Or.inl rfl, h2⟩)).1]

include hG hX in
/-- **The orbit complex has an interval shelling by facets with `dim Yp` vertices.** -/
theorem orbit_shell : IsComplex (orbitC X (fun v => G (actQ w v))) ∧ IvShell (orbitC X (fun v => G (actQ w v))) (Module.finrank ℝ (Yp Q A s w)) := by
  have hcx : IsComplex (orbitC X (fun v => G (actQ w v))) := by
    constructor
    · refine (orbit_iff hK H hG hX _).2 ⟨∅, 1, ⟨⟨by simp, by simp⟩, fun x hx => by simp at hx, by simp, by simp⟩, by simp [AT]⟩
    · intro Λ hΛ Λ' hsub
      obtain ⟨h, z, hp, rfl⟩ := (orbit_iff hK H hG hX _).1 hΛ
      have hsub' : ∀ a ∈ h.filter (fun a => AtomOf.mk (ato m κ σ τ z a) ∈ Λ'), a ∈ h := fun a ha => (Finset.mem_filter.1 ha).1
      have hs : St Q τ (h.filter fun a => AtomOf.mk (ato m κ σ τ z a) ∈ Λ') := by
        intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
        refine Finset.mem_filter.2 ⟨hp.st a h1, ?_⟩
        have h3 := ato_eq hK H hp hp (hp.st a h1) h1 ((mem_ato hK H (hp.face.1 a h1) (hp.face.1 _ (hp.st a h1))).2 ⟨Or.inr rfl, rfl⟩)
        rw [h3.1]
        exact h2
      refine (orbit_iff hK H hG hX _).2 ⟨_, z, hp.sub hs hsub', ?_⟩
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hsub ht)
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, ht⟩, rfl⟩
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        exact (Finset.mem_filter.1 ha).2
  refine ⟨hcx, ?_⟩
  -- the facets
  let ι := {p : Finset ((Q.B →₀ ℝ) × ℕ) × Q.G // Fc m τ s ε A w x0 cf p.1 p.2}
  have : Finite ι := by
    let L := (FUSS.labelsM Q.cs m).image (code Q m)
    have hL {x} (hx : Lab Q m true x) : x ∈ L := by
      have h := icode_cod Q m hx
      have h' := cod_code Q m h
      exact Finset.mem_image.2 ⟨_, (mem_labels Q m H.hm).2 (by rw [h']; exact h), h'⟩
    refine Finite.of_injective (fun i : ι => ((⟨i.1.1, Finset.mem_powerset.2 fun x hx => hL (i.2.pf.face.1 x hx)⟩, i.1.2) : L.powerset × Q.G)) ?_
    rintro ⟨⟨F, z⟩, h⟩ ⟨⟨F', z'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)
  let : Fintype ι := Fintype.ofFinite ι
  let Fs (i : ι) := AT m κ σ τ i.1.1 i.1.2
  let kk (i : ι) := ky x0 cf rk i.1.1 i.1.2
  let R (i : ι) := (Fs i).filter fun t => ∃ j, kk j < kk i ∧ (Fs i).erase t ⊆ Fs j
  have hsubF {h : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hp : PF m τ ε A w h z) (j : ι) : AT m κ σ τ h z ⊆ Fs j ↔ h ⊆ j.1.1 ∧ ∀ a ∈ h, grp Q z (vec Q m true a) = grp Q j.1.2 (vec Q m true a) := by
    constructor
    · intro h1
      have h2 (a) (ha : a ∈ h) := (at_mem hK H hp j.2.pf ha).1 (h1 (Finset.mem_image_of_mem _ ha))
      exact ⟨fun a ha => (h2 a ha).1, fun a ha => (h2 a ha).2⟩
    · rintro ⟨h1, h2⟩ t ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      exact (at_mem hK H hp j.2.pf ha).2 ⟨h1 ha, h2 a ha⟩
  refine shell_of_key _ hcx _ Fs R kk (fun i => ?_) (fun i => (orbit_iff hK H hG hX _).2 ⟨_, _, i.2.pf, rfl⟩) (fun i => Finset.filter_subset _ _) ?_ ?_ ?_
  · -- the number of atoms
    rw [← H.count i.2]
    have hF := i.2.pf
    have h1 : Fs i = (i.1.1.filter fun a => ord a ≤ ord (τ a)).image fun a => AtomOf.mk (ato m κ σ τ i.1.2 a) := by
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        by_cases hle : ord a ≤ ord (τ a)
        · exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hle⟩, rfl⟩
        · refine Finset.mem_image.2 ⟨τ a, Finset.mem_filter.2 ⟨hF.st a ha, ?_⟩, ?_⟩
          · rw [H.hR.inv a (hF.face.1 a ha)]
            omega
          · rw [(ato_eq hK H hF hF (hF.st a ha) ha ((mem_ato hK H (hF.face.1 a ha) (hF.face.1 _ (hF.st a ha))).2 ⟨Or.inr rfl, rfl⟩)).1]
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        exact Finset.mem_image.2 ⟨a, (Finset.mem_filter.1 ha).1, rfl⟩
    rw [h1]
    refine Finset.card_image_of_injOn fun a ha b hb he => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    have haL := hF.face.1 a ha1
    have hbL := hF.face.1 b hb1
    have h2 : vx m κ σ i.1.2 a ∈ ato m κ σ τ i.1.2 b := by
      rw [← AtomOf.mk.inj he]
      exact self_ato hK H hF ha1
    rcases ((mem_ato hK H hbL haL).1 h2).1 with h3 | h3
    · exact h3
    · rw [h3, H.hR.inv b hbL, ← h3] at ha2
      rw [← h3] at hb2
      exact H.hO.inj a b haL hbL (le_antisymm ha2 hb2)
  · -- each face lies in a facet
    intro Λ hΛ
    obtain ⟨h, z, hp, rfl⟩ := (orbit_iff hK H hG hX _).1 hΛ
    obtain ⟨z1, hB, hz1⟩ := exists_base (m := m) x0 h z
    have hp1 := hp.congr hz1
    obtain ⟨ht, _⟩ := H.top hp1 hB
    refine ⟨⟨(_, z1), ht⟩, (hsubF hp _).2 ⟨h_sub_Fh (H.hcf h hp1.face hp1.st).1.2.1, fun a ha => (hz1 a ha).symm⟩⟩
  · intro i Λ hΛ hr
    obtain ⟨t, ht, htΛ⟩ := Finset.not_subset.1 hr
    obtain ⟨_, j, hj, hsub⟩ := Finset.mem_filter.1 ht
    exact ⟨j, hj, fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => htΛ (h ▸ hu), hΛ hu⟩)⟩
  · intro i Λ hΛ hr j hj
    have hF := i.2.pf
    -- the labels of `Λ` in the facet
    set h := i.1.1.filter fun a => AtomOf.mk (ato m κ σ τ i.1.2 a) ∈ Λ with hh
    have hhF : h ⊆ i.1.1 := Finset.filter_subset _ _
    have hatτ {a} (ha : a ∈ i.1.1) : ato m κ σ τ i.1.2 (τ a) = ato m κ σ τ i.1.2 a :=
      (ato_eq hK H hF hF (hF.st a ha) ha ((mem_ato hK H (hF.face.1 a ha) (hF.face.1 _ (hF.st a ha))).2 ⟨Or.inr rfl, rfl⟩)).1
    have hs : St Q τ h := by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨hF.st a h1, by rw [hatτ h1]; exact h2⟩
    have hΛe : Λ = AT m κ σ τ h i.1.2 := by
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hΛ ht)
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, ht⟩, rfl⟩
      · intro ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        exact (Finset.mem_filter.1 ha).2
    have hph := hF.sub hs hhF
    obtain ⟨hB, hFe⟩ := H.loc i.2 hhF hs fun o ho hoh F' z' hF' hsub hz hlt => by
      have h1 : AtomOf.mk (ato m κ σ τ i.1.2 o) ∈ R i := by
        refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ho, ⟨(F', z'), hF'⟩, hlt, fun t ht => ?_⟩
        obtain ⟨h2, h3⟩ := Finset.mem_erase.1 ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h3
        have ha' : a ∈ (i.1.1.erase o).erase (τ o) := by
          refine Finset.mem_erase.2 ⟨fun h4 => h2 ?_, Finset.mem_erase.2 ⟨fun h4 => h2 (by rw [h4]), ha⟩⟩
          rw [h4, hatτ ho]
        exact (at_mem hK H hF hF'.pf ha).2 ⟨hsub ha', (hz a ha').symm⟩
      exact hoh (Finset.mem_filter.2 ⟨ho, hr h1⟩)
    rw [hΛe] at hj
    obtain ⟨h1, h2⟩ := (hsubF hph j).1 hj
    rcases H.first hph hB j.2 h1 (fun a ha => (h2 a ha).symm) with ⟨h3, h4⟩ | h3
    · left
      exact Subtype.ext (Prod.ext (h3.trans hFe) h4)
    · right
      rwa [hFe] at h3

end Main

/-- **The orbit complex for each `w` that keeps the flat.** -/
theorem sheet_main (hm : 1 ≤ m) (hev : Even m) (hR : Rfl Q m τ c D) (hP : Pl Q m τ c D s ε dg) (hK : Cd m κ σ) {G : FUSS.FussVtx Q.B → FUSS.FussVtx Q.B} (hG : Gpt m κ σ τ ε G)
    (hA : A ⊆ roots Q.cs) (hY : ∀ v ∈ Fl Q A, grp Q w v ∈ Fl Q A) {X : Finset (Finset (FUSS.FussVtx Q.B))} (hX : Xpt m κ σ A X) :
    IsComplex (orbitC X (fun v => G (actQ w v))) ∧ IvShell (orbitC X (fun v => G (actQ w v))) (Module.finrank ℝ (Yp Q A s w)) := by
  -- the flat `Y ∩ Fix(w²)`
  set A1 : Set (Q.B →₀ ℝ) := A ∪ {r | r ∈ roots Q.cs ∧ ∀ u, grp Q w (grp Q w u) = u → bf Q r u = 0} with hA1
  have hw2 : ∀ v ∈ Fl Q A1, grp Q w (grp Q w v) = v := by
    intro v hv
    have := fix_flat (w * w) (v := v) fun r hr hrf => hv r (Or.inr ⟨hr, fun u hu => hrf u (by rw [grp_mul]; exact hu)⟩)
    rwa [grp_mul] at this
  have hFl : ∀ v, v ∈ Fl Q A1 ↔ v ∈ Fl Q A ∧ grp Q w (grp Q w v) = v := by
    intro v
    refine ⟨fun hv => ⟨fun r hr => hv r (Or.inl hr), hw2 v hv⟩, fun hv r hr => ?_⟩
    rcases hr with hr | hr
    · exact hv.1 r hr
    · exact hr.2 v hv.2
  have hA1r : A1 ⊆ roots Q.cs := Set.union_subset hA fun r hr => hr.1
  have hY1 : ∀ v ∈ Fl Q A1, grp Q w v ∈ Fl Q A1 := fun v hv => by
    obtain ⟨h1, h2⟩ := (hFl v).1 hv
    exact (hFl _).2 ⟨hY v h1, by rw [h2]⟩
  have hYp : Yp Q A1 s w = Yp Q A s w := by
    ext v
    rw [mem_yp, mem_yp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((hFl v).1 h1).1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(hFl v).2 ⟨h1, ?_⟩, h2⟩
      have h3 : grp Q w v = s • v := by
        conv_rhs => rw [← h2, smul_smul, hP.ss, one_smul]
      rw [h3, map_smul, h3, smul_smul, hP.ss, one_smul]
  obtain ⟨ord, x0, y1, cf, rk, H⟩ := exists_sh hm hev hR hP hA1r hY1 hw2
  let X1 := X.filter fun t => ∀ v ∈ t, v.pt ∈ Fl Q A1
  have hX1 : Xpt m κ σ A1 X1 := by
    intro t
    rw [Finset.mem_filter, hX]
    constructor
    · rintro ⟨⟨h, z, hf, _, rfl⟩, h2⟩
      refine ⟨h, z, hf, fun a ha => ?_, rfl⟩
      have h3 := (Fl Q A1).smul_mem (σ a) (h2 _ (mem_pc.2 ⟨a, ha, rfl⟩))
      have h4 : σ a • σ a • grp Q z (vec Q m true a) = grp Q z (vec Q m true a) := by rw [smul_smul, hK.sq a (hf.1 a ha), one_smul]
      rwa [show (vx m κ σ z a).pt = σ a • grp Q z (vec Q m true a) from rfl, h4] at h3
    · rintro ⟨h, z, hf, h1, rfl⟩
      refine ⟨⟨h, z, hf, fun a ha => ((hFl _).1 (h1 a ha)).1, rfl⟩, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
      exact (Fl Q A1).smul_mem _ (h1 a ha)
  have hEq : orbitC X (fun v => G (actQ w v)) = orbitC X1 (fun v => G (actQ w v)) := by
    refine orbitC_congr fun t hst => ⟨fun ht => ?_, fun ht => (Finset.mem_filter.1 ht).1⟩
    refine Finset.mem_filter.2 ⟨ht, fun v hv => ?_⟩
    obtain ⟨h, z, hf, hYh, rfl⟩ := (hX t).1 ht
    obtain ⟨a, ha, rfl⟩ := mem_pc.1 hv
    have haL := hf.1 a ha
    -- apply the map twice
    have hmem : ∀ v ∈ pc m κ σ h z, G (actQ w v) ∈ pc m κ σ h z := fun v hv => by
      have := Finset.mem_image_of_mem (fun v => G (actQ w v)) hv
      rwa [hst] at this
    have h1 := hmem _ (hmem _ hv)
    have h2 := G_vx (w := w) hG (z := z) haL
    have h3 : G (actQ w (G (actQ w (vx m κ σ z a)))) = ⟨(κ a).1, (κ a).2, σ a • grp Q w (grp Q w (grp Q z (vec Q m true a)))⟩ := by
      rw [h2]
      have h4 := hG (τ a) (hR.lab a haL) (grp Q w (ε a • grp Q w (grp Q z (vec Q m true a))))
      rw [hR.inv a haL, hP.et a haL] at h4
      have h5 : actQ w ⟨(κ (τ a)).1, (κ (τ a)).2, σ (τ a) • ε a • grp Q w (grp Q z (vec Q m true a))⟩ =
          (⟨(κ (τ a)).1, (κ (τ a)).2, σ (τ a) • grp Q w (ε a • grp Q w (grp Q z (vec Q m true a)))⟩ : FUSS.FussVtx Q.B) := by
        unfold actQ
        dsimp only
        rw [map_smul]
      rw [h5, h4, map_smul, smul_smul (ε a), hP.ee a haL, one_smul]
    rw [h3] at h1
    obtain ⟨b, hb, he⟩ := mem_pc.1 h1
    have h5 := hK.inj b a (hf.1 b hb) haL (Prod.ext (congrArg FUSS.FussVtx.root he) (congrArg FUSS.FussVtx.colour he))
    subst h5
    exact (Fl Q A1).smul_mem _ ((hFl _).2 ⟨hYh b hb, (hK.cancel haL (congrArg FUSS.FussVtx.pt he)).symm⟩)
  have := orbit_shell hK H hG hX1
  rw [← hYp, hEq]
  exact this

end Orbit

end HXR3EVENAux.K

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Word

open Classical

variable (Q : CoxFactor)

/-- The frame after `n` half-steps. -/
def fr : Bool → ℕ → Bool
  | d, 0 => d
  | d, n + 1 => fr (!d) n

theorem fr_succ (n : ℕ) : ∀ d, fr d (n + 1) = !fr d n := by
  induction n with
  | zero => intro d; rfl
  | succ n ih => intro d; exact ih (!d)

theorem fr_not (n : ℕ) (d : Bool) : fr (!d) n = !fr d n := fr_succ n d

theorem fr_add (a b : ℕ) : ∀ d, fr d (a + b) = fr (fr d a) b := by
  induction a with
  | zero => intro d; rw [Nat.zero_add]; rfl
  | succ a ih => intro d; rw [Nat.succ_add]; exact ih (!d)

theorem fr_fr (n : ℕ) (d : Bool) : fr (fr d n) n = d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fr_succ n d, fr_succ n (!fr d n), fr_not, ih, Bool.not_not]

/-- The alternating word of `n` colour factors that ends with the factor of colour `!d`. -/
noncomputable def gw : Bool → ℕ → Q.G
  | _, 0 => 1
  | d, n + 1 => gw (!d) n * Q.chi.prod (!d)

theorem prod_two (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  have h (x : Q.B →₀ ℝ) : grp Q (Q.chi.prod d * Q.chi.prod d) x = grp Q 1 x := by
    rw [grp_mul, U09b3Aux.one_apply]
    exact col_col Q d x
  have : grp Q (Q.chi.prod d * Q.chi.prod d) (v0 Q) = v0 Q := by rw [h, U09b3Aux.one_apply]
  exact fix_v0 Q this

theorem prod_inv (d : Bool) : (Q.chi.prod d)⁻¹ = Q.chi.prod d := inv_eq_of_mul_eq_one_left (prod_two Q d)

theorem gw_left (n : ℕ) : ∀ d, gw Q d (n + 1) = Q.chi.prod (fr d (n + 1)) * gw Q d n := by
  induction n with
  | zero => intro d; simp [gw, fr]
  | succ n ih =>
    intro d
    change gw Q (!d) (n + 1) * Q.chi.prod (!d) = Q.chi.prod (fr (!d) (n + 1)) * (gw Q (!d) n * Q.chi.prod (!d))
    rw [ih (!d), mul_assoc]

theorem gw_inv (n : ℕ) (d : Bool) : (gw Q d n)⁻¹ = gw Q (!fr d n) n := by
  induction n with
  | zero => simp [gw]
  | succ n ih =>
    rw [gw_left, mul_inv_rev, ih, prod_inv, fr_succ, Bool.not_not]
    rfl

theorem gw_pow (n : ℕ) : (gw Q false n)⁻¹ * gw Q true n = (Q.chi.prod true * Q.chi.prod false) ^ n := by
  induction n with
  | zero => simp [gw]
  | succ n ih =>
    have h1 : (gw Q true n)⁻¹ * gw Q false n = ((Q.chi.prod true * Q.chi.prod false) ^ n)⁻¹ := by rw [← ih]; group
    have h2 : Q.chi.prod true * ((Q.chi.prod true * Q.chi.prod false) ^ n)⁻¹ = (Q.chi.prod true * Q.chi.prod false) ^ n * Q.chi.prod true := by
      have h3 : SemiconjBy (Q.chi.prod true) (Q.chi.prod true * Q.chi.prod false)⁻¹ (Q.chi.prod true * Q.chi.prod false) := by
        unfold SemiconjBy
        rw [mul_inv_rev, prod_inv, prod_inv, ← mul_assoc]
      have := h3.pow_right n
      rw [inv_pow] at this
      exact this
    change (gw Q true n * Q.chi.prod true)⁻¹ * (gw Q false n * Q.chi.prod false) = _
    rw [mul_inv_rev, prod_inv, mul_assoc, ← mul_assoc (gw Q true n)⁻¹, h1, ← mul_assoc, h2, pow_succ, mul_assoc]

/-- The alternating words of `h` factors agree. -/
theorem gw_h (d : Bool) : gw Q d (hh Q) = gw Q true (hh Q) := by
  cases d
  · have h := gw_pow Q (hh Q)
    have h1 : (Q.chi.prod true * Q.chi.prod false) ^ hh Q = 1 := pow_orderOf_eq_one _
    rw [h1, inv_mul_eq_one] at h
    exact h
  · rfl

/-- The alternating word `w₀` of `h` factors. -/
noncomputable def W0 : Q.G := gw Q true (hh Q)

theorem W0_two : W0 Q * W0 Q = 1 := by
  have h := gw_inv Q (hh Q) true
  rw [gw_h Q (!fr true (hh Q))] at h
  exact mul_eq_one_iff_eq_inv.2 h.symm

theorem W0_comm (a : Bool) : W0 Q * Q.chi.prod a = Q.chi.prod (fr a (hh Q)) * W0 Q := by
  have h := gw_left Q (hh Q) (!a)
  change gw Q (!(!a)) (hh Q) * Q.chi.prod (!(!a)) = Q.chi.prod (fr (!(!a)) (hh Q)) * gw Q (!a) (hh Q) at h
  rw [Bool.not_not, gw_h, gw_h Q (!a)] at h
  exact h

noncomputable def eo : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := -(grp Q (W0 Q))

theorem eo_apply (x : Q.B →₀ ℝ) : eo Q x = -grp Q (W0 Q) x := rfl

theorem eo_inv (x : Q.B →₀ ℝ) : eo Q (eo Q x) = x := by
  rw [eo_apply, eo_apply, map_neg, neg_neg, ← grp_mul, W0_two, U09b3Aux.one_apply]

theorem eo_bf (x y : Q.B →₀ ℝ) : bf Q (eo Q x) (eo Q y) = bf Q x y := by
  rw [eo_apply, eo_apply, neg_bf, bf_neg, neg_neg, bf_grp]

theorem eo_col (a : Bool) (x : Q.B →₀ ℝ) : col Q (fr a (hh Q)) (eo Q x) = eo Q (col Q a x) := by
  rw [eo_apply, eo_apply, map_neg, ← grp_mul, ← grp_mul, W0_comm]

/-- The walk of a root through its slices. -/
theorem walk (n : ℕ) : ∀ (d : Bool) (b : Q.B →₀ ℝ), IsPosRoot Q b → slc Q d b = n + 1 → P1MK.Fst Q (fr d n) (grp Q (gw Q d n) b) := by
  induction n with
  | zero =>
    intro d b hb h
    have h1 := slc_one Q hb h
    change P1MK.Fst Q d (grp Q 1 b)
    rwa [U09b3Aux.one_apply]
  | succ n ih =>
    intro d b hb h
    have hf : ¬ P1MK.Fst Q d b := by
      rintro ⟨j, hj, rfl⟩
      rw [slc_fst Q hj] at h
      omega
    have h1 := slc_ord Q hb hf
    have h2 := ih (!d) _ (ord_pos Q hb hf) (by omega)
    change P1MK.Fst Q (fr (!d) n) (grp Q (gw Q (!d) n * Q.chi.prod (!d)) b)
    rw [grp_mul]
    exact h2

/-- `e` permutes the simple roots; it keeps the colours for even `h` and exchanges them for odd `h`. -/
theorem eo_simple (i : Q.B) : ∃ k, eo Q (simpleRoot i) = simpleRoot k ∧ Q.chi.colour k = fr (Q.chi.colour i) (hh Q) := by
  obtain ⟨n, hn⟩ : ∃ n, hh Q = n + 1 := ⟨hh Q - 1, by have := hh_pos Q; omega⟩
  obtain ⟨k, hk, he⟩ := walk Q n (Q.chi.colour i) (simpleRoot i) (simple_pos Q i) (by rw [slc_snd Q rfl, hn])
  have h1 : grp Q (W0 Q) (simpleRoot i) = -simpleRoot k := by
    have h2 : W0 Q = gw Q (!Q.chi.colour i) (n + 1) := by rw [← hn, gw_h]; rfl
    rw [h2]
    change grp Q (gw Q (!(!Q.chi.colour i)) n * Q.chi.prod (!(!Q.chi.colour i))) (simpleRoot i) = _
    rw [Bool.not_not, grp_mul, ← he, ← map_neg]
    congr 1
    exact col_simple Q rfl
  refine ⟨k, by rw [eo_apply, h1, neg_neg], ?_⟩
  rw [hn, fr_succ]
  exact ne_iff.1 hk

/-- The permutation of the nodes. -/
noncomputable def pe (i : Q.B) : Q.B := (eo_simple Q i).choose

theorem pe_spec (i : Q.B) : eo Q (simpleRoot i) = simpleRoot (pe Q i) := (eo_simple Q i).choose_spec.1

theorem pe_colour (i : Q.B) : Q.chi.colour (pe Q i) = fr (Q.chi.colour i) (hh Q) := (eo_simple Q i).choose_spec.2

theorem pe_pe (i : Q.B) : pe Q (pe Q i) = i := by
  apply simple_inj Q
  rw [← pe_spec, ← pe_spec, eo_inv]

theorem eo_coord (x : Q.B →₀ ℝ) (i : Q.B) : (eo Q x) i = x (pe Q i) := by
  have hx : x = ∑ j, x j • (simpleRoot j : Q.B →₀ ℝ) := by
    ext k
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · rw [Finsupp.smul_apply, simple_self, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [Finsupp.smul_apply, simple_ne Q hj, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hx]
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (pe Q i)]
  · rw [map_smul, pe_spec, pe_pe, Finsupp.smul_apply, simple_self, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, pe_spec, Finsupp.smul_apply, simple_ne Q (fun h => hj (by rw [← h, pe_pe])), smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem eo_pos {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) : IsPosRoot Q (eo Q b) := by
  have hr : eo Q b ∈ roots Q.cs := by
    have h1 := root_grp Q (W0 Q) hb.1
    rw [eo_apply]
    have h2 := root_grp Q (rootRefl Q.cs (grp Q (W0 Q) b)) h1
    have h3 := F44.Vert.rootRefl_apply Q.cs h1 (grp Q (W0 Q) b)
    change grp Q _ _ = _ - (2 * bf Q _ _) • _ at h3
    rw [h3, root_norm Q h1] at h2
    convert h2 using 1
    module
  exact ⟨hr, fun i => by rw [eo_coord]; exact hb.2 _⟩

theorem bf_ext {u v : Q.B →₀ ℝ} (h : ∀ i, bf Q (simpleRoot i) u = bf Q (simpleRoot i) v) : u = v := by
  obtain ⟨C, hC, hc, _⟩ := P1MK.pure Q 1 le_rfl _ true ∅ ⟨by simp, by simp⟩ rfl
  rw [← sub_eq_zero]
  refine perp_full Q 1 hC hc fun y _ => ?_
  rw [bf_comm, bf_expand]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sub_eq_add_neg, bf_add, bf_neg, h i, add_neg_cancel, mul_zero]

theorem eo_L (d : Bool) (x : Q.B →₀ ℝ) : L Q (fr d (hh Q)) (eo Q x) = eo Q (L Q d x) := by
  refine bf_ext Q fun i => ?_
  have h1 : bf Q (simpleRoot i) (eo Q (L Q d x)) = bf Q (simpleRoot (pe Q i)) (L Q d x) := by
    rw [← eo_bf Q (simpleRoot i), eo_inv, pe_spec]
  rw [h1, L_pair, L_pair, eo_coord, pe_colour]
  have h2 : (fr (Q.chi.colour i) (hh Q) = d) ↔ (Q.chi.colour i = fr d (hh Q)) := by
    constructor
    · rintro rfl; rw [fr_fr]
    · intro h; rw [h, fr_fr]
  simp only [h2]

theorem eo_fst {d : Bool} {b : Q.B →₀ ℝ} : P1MK.Fst Q (fr d (hh Q)) (eo Q b) ↔ P1MK.Fst Q d b := by
  have key {d : Bool} {b : Q.B →₀ ℝ} (h : P1MK.Fst Q d b) : P1MK.Fst Q (fr d (hh Q)) (eo Q b) := by
    obtain ⟨j, hj, rfl⟩ := h
    refine ⟨pe Q j, ?_, pe_spec Q j⟩
    rw [pe_colour]
    intro h
    apply hj
    have := congrArg (fun a => fr a (hh Q)) h
    simpa [fr_fr] using this
  refine ⟨fun h => ?_, key⟩
  have := key h
  rwa [fr_fr, eo_inv] at this

theorem eo_slc (N : ℕ) : ∀ (d : Bool) (b : Q.B →₀ ℝ), IsPosRoot Q b → slc Q d b = N → slc Q (fr d (hh Q)) (eo Q b) = slc Q d b := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d b hb hN
    by_cases hf : P1MK.Fst Q d b
    · obtain ⟨j', hj', he⟩ := (eo_fst Q).2 hf
      obtain ⟨j, hj, rfl⟩ := hf
      rw [he, slc_fst Q hj', slc_fst Q hj]
    · have hf' := fun h => hf ((eo_fst Q).1 h)
      have h1 := slc_ord Q hb hf
      have h2 := slc_ord Q (eo_pos Q hb) hf'
      have h3 := ih _ (by omega) (!d) _ (ord_pos Q hb hf) rfl
      rw [← eo_col, fr_not] at h3
      omega

theorem eo_E (d : Bool) (a b : Q.B →₀ ℝ) : E Q (fr d (hh Q)) (eo Q a) (eo Q b) = E Q d a b := by
  unfold E
  rw [eo_L, eo_col, eo_bf]

end Word

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Maps

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- `b` is a simple root of the second class of the frame `d`. -/
def Sn (d : Bool) (b : Q.B →₀ ℝ) : Prop := ∃ i, Q.chi.colour i = d ∧ b = simpleRoot i

theorem sn_iff {d : Bool} {b : Q.B →₀ ℝ} : Sn Q d b ↔ P1MK.Fst Q (!d) b := by
  unfold Sn P1MK.Fst
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, by rw [hi]; cases d <;> simp, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, by simpa using ne_iff.1 hi, h⟩

/-- The half-step on pairs. -/
noncomputable def HS (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) :=
  (H Q m d v.1, if v.1.2 = 0 ∨ (P1MK.Fst Q d v.1.1 ∧ 2 ≤ v.1.2 ∧ v.1.2 ≤ m) then -v.2 else v.2)

/-- The reflection `S` on pairs, in the frame `d`. -/
noncomputable def SS (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) :=
  if v.1.2 = m + 1 then v
  else if Sn Q d v.1.1 then ((v.1.1, m - v.1.2), if v.1.2 = 0 ∨ v.1.2 = m then -v.2 else v.2)
  else ((col Q d v.1.1, m + 1 - v.1.2), -v.2)

/-- The rotation `R` on pairs, in the frame `d`. -/
noncomputable def RR (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) :=
  if v.1.2 = 0 then ((v.1.1, 1), -v.2)
  else if v.1.2 < m then ((v.1.1, v.1.2 + 1), v.2)
  else if P1MK.Fst Q d v.1.1 then (if v.1.2 = m then ((v.1.1, m + 1), -v.2) else ((col Q d v.1.1, 1), v.2))
  else if Sn Q d (col Q (!d) v.1.1) then ((col Q (!d) v.1.1, 0), v.2) else ((col Q d (col Q (!d) v.1.1), 1), v.2)

/-- `e` on pairs, with the point negated. -/
noncomputable def RO (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) := ((eo Q v.1.1, v.1.2), -v.2)

/-- `n` half-steps from the frame `d`. -/
noncomputable def hit : ℕ → Bool → ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) → ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)
  | 0, _, v => v
  | n + 1, d, v => hit n (!d) (HS Q m d v)

theorem hit_right (n : ℕ) : ∀ d v, hit Q m (n + 1) d v = HS Q m (fr d n) (hit Q m n d v) := by
  induction n with
  | zero => intro d v; rfl
  | succ n ih => intro d v; exact ih (!d) _

theorem hit_add (a b : ℕ) : ∀ d v, hit Q m (a + b) d v = hit Q m b (fr d a) (hit Q m a d v) := by
  induction a with
  | zero => intro d v; rw [Nat.zero_add]; rfl
  | succ a ih => intro d v; rw [Nat.succ_add]; exact ih (!d) _

theorem hit_lab (n : ℕ) : ∀ d v, Lab Q m d v.1 → Lab Q m (fr d n) (hit Q m n d v).1 := by
  induction n with
  | zero => intro d v h; exact h
  | succ n ih => intro d v h; exact ih (!d) _ (H_mem Q m h)

/-! ### Values on the kinds of labels -/

variable {Q m}

theorem HS_zero (d : Bool) (b p : Q.B →₀ ℝ) : HS Q m d ((b, 0), p) = ((b, m + 1), -p) := by
  unfold HS; rw [H_zero]; simp

theorem HS_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c : ℕ} (hc : 1 ≤ c) (p : Q.B →₀ ℝ) :
    HS Q m d ((simpleRoot j, c), p) = ((simpleRoot j, c - 1), if 2 ≤ c ∧ c ≤ m then -p else p) := by
  unfold HS
  rw [H_fst Q m hj hc]
  dsimp only
  have h1 : (c = 0 ∨ P1MK.Fst Q d (simpleRoot j) ∧ 2 ≤ c ∧ c ≤ m) ↔ (2 ≤ c ∧ c ≤ m) := by
    constructor
    · rintro (h | h)
      · omega
      · exact h.2
    · intro h; exact Or.inr ⟨⟨j, hj, rfl⟩, h⟩
  simp only [h1]

theorem HS_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ P1MK.Fst Q d b) {c : ℕ} (hc : 1 ≤ c) (p : Q.B →₀ ℝ) : HS Q m d ((b, c), p) = ((col Q (!d) b, c), p) := by
  unfold HS
  rw [H_ord Q m hb hc]
  dsimp only
  rw [ite_eq_right (by rintro (h | h); · omega
                       · exact hb h.1)]

theorem SS_last (d : Bool) (b p : Q.B →₀ ℝ) : SS Q m d ((b, m + 1), p) = ((b, m + 1), p) := by unfold SS; rw [ite_eq_left rfl]

theorem SS_snd {d : Bool} {b : Q.B →₀ ℝ} (hb : Sn Q d b) {c : ℕ} (hc : c ≤ m) (p : Q.B →₀ ℝ) :
    SS Q m d ((b, c), p) = ((b, m - c), if c = 0 ∨ c = m then -p else p) := by
  unfold SS
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb]

theorem SS_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ Sn Q d b) {c : ℕ} (hc : c ≤ m) (p : Q.B →₀ ℝ) : SS Q m d ((b, c), p) = ((col Q d b, m + 1 - c), -p) := by
  unfold SS
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right hb]

theorem RR_zero (d : Bool) (b p : Q.B →₀ ℝ) : RR Q m d ((b, 0), p) = ((b, 1), -p) := by unfold RR; rw [ite_eq_left rfl]

theorem RR_mid (d : Bool) (b p : Q.B →₀ ℝ) {c : ℕ} (h1 : 1 ≤ c) (h2 : c < m) : RR Q m d ((b, c), p) = ((b, c + 1), p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left h2]

theorem RR_fst_m {d : Bool} {b : Q.B →₀ ℝ} (hb : P1MK.Fst Q d b) (hm : 1 ≤ m) (p : Q.B →₀ ℝ) : RR Q m d ((b, m), p) = ((b, m + 1), -p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb, ite_eq_left rfl]

theorem RR_fst_last {d : Bool} {b : Q.B →₀ ℝ} (hb : P1MK.Fst Q d b) (p : Q.B →₀ ℝ) : RR Q m d ((b, m + 1), p) = ((col Q d b, 1), p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb, ite_eq_right (by omega)]

theorem RR_ord_m {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ P1MK.Fst Q d b) (hm : 1 ≤ m) (p : Q.B →₀ ℝ) :
    RR Q m d ((b, m), p) = if Sn Q d (col Q (!d) b) then ((col Q (!d) b, 0), p) else ((col Q d (col Q (!d) b), 1), p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hb]

/-! ### The identities -/

theorem fst_not {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : Sn Q (!d) (simpleRoot j) := ⟨j, ne_iff.1 hj, rfl⟩

theorem snd_not_fst {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : ¬ P1MK.Fst Q d (simpleRoot i) := by
  rintro ⟨j, hj, he⟩
  exact hj (simple_inj Q he ▸ hi)

theorem fst_bb {d : Bool} {b : Q.B →₀ ℝ} : P1MK.Fst Q (!d) b ↔ Sn Q d b := (sn_iff Q).symm

theorem sn_bb {d : Bool} {b : Q.B →₀ ℝ} : Sn Q (!d) b ↔ P1MK.Fst Q d b := by rw [sn_iff, Bool.not_not]

/-- `H S H = S`. -/
theorem HSH (hm : 1 ≤ m) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : HS Q m (!d) (SS Q m (!d) (HS Q m d v)) = SS Q m d v := by
  obtain ⟨x, p⟩ := v
  rcases lab_cases Q m hv with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · have hs : Sn Q d (simpleRoot i) := ⟨i, hi, rfl⟩
    rw [HS_zero, SS_last, HS_fst (by rw [hi]; cases d <;> simp) (by omega), SS_snd hs (Nat.zero_le _)]
    simp
  · have hs := fst_not hj
    have hn : ¬ Sn Q d (simpleRoot j) := fun h => by
      obtain ⟨i, hi, he⟩ := h
      exact hj (simple_inj Q he ▸ hi)
    rw [HS_fst hj h1, SS_snd hs (by omega)]
    by_cases hc : c = m + 1
    · subst hc
      rw [SS_last, Nat.add_sub_cancel, Nat.sub_self, HS_zero]
      simp
    · have hnf : ¬ P1MK.Fst Q (!d) (simpleRoot j) := snd_not_fst (ne_iff.1 hj)
      rw [HS_ord hnf (by omega), Bool.not_not, SS_ord hn (by omega)]
      refine Prod.ext (Prod.ext rfl (by dsimp only; omega)) ?_
      dsimp only
      by_cases hc1 : c = 1
      · subst hc1
        simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · have hb' := ord_not Q (d := d) hb
    rw [HS_ord hf h1, SS_ord (fun h => hb' (sn_bb.1 h)) h2, col_col]
    by_cases hs : Sn Q d b
    · obtain ⟨i, hi, rfl⟩ := hs
      have hs : Sn Q d (simpleRoot i) := ⟨i, hi, rfl⟩
      rw [HS_fst (by rw [hi]; cases d <;> simp) (by omega), SS_snd hs h2]
      refine Prod.ext (Prod.ext rfl (by dsimp only; omega)) ?_
      dsimp only
      by_cases hc : c = m
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), neg_neg]
    · rw [HS_ord (fun h => hs (fst_bb.1 h)) (by omega), Bool.not_not, SS_ord hs h2]

/-- `R H = H R`. -/
theorem RH (hm : 1 ≤ m) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : RR Q m (!d) (HS Q m d v) = HS Q m d (RR Q m d v) := by
  obtain ⟨x, p⟩ := v
  rcases lab_cases Q m hv with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · have hf : P1MK.Fst Q (!d) (simpleRoot i) := fst_bb.2 ⟨i, hi, rfl⟩
    rw [HS_zero, RR_fst_last hf, RR_zero, HS_ord (snd_not_fst hi) le_rfl]
  · have hf : P1MK.Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
    have hnf : ¬ P1MK.Fst Q (!d) (simpleRoot j) := snd_not_fst (ne_iff.1 hj)
    rw [HS_fst hj h1]
    rcases Nat.lt_or_ge c m with hc | hc
    · rw [RR_mid _ _ _ h1 hc, HS_fst hj (by omega), ite_eq_left (show 2 ≤ c + 1 ∧ c + 1 ≤ m by omega), Nat.add_sub_cancel]
      by_cases hc1 : c = 1
      · subst hc1
        rw [Nat.sub_self, RR_zero, ite_eq_right (by omega)]
      · rw [RR_mid _ _ _ (by omega) (by omega), ite_eq_left (by omega), Nat.sub_add_cancel h1]
    · rcases hc.eq_or_lt with hc | hc
      · subst hc
        rw [RR_fst_m hf hm, HS_fst hj (by omega), ite_eq_right (show ¬ (2 ≤ m + 1 ∧ m + 1 ≤ m) by omega), Nat.add_sub_cancel]
        by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.sub_self, RR_zero, ite_eq_right (by omega)]
        · rw [RR_mid _ _ _ (by omega) (by omega), ite_eq_left (by omega), Nat.sub_add_cancel h1]
      · obtain rfl : c = m + 1 := by omega
        rw [RR_fst_last hf, Nat.add_sub_cancel, ite_eq_right (by omega), RR_ord_m hnf hm, Bool.not_not]
        by_cases hs : P1MK.Fst Q d (col Q d (simpleRoot j))
        · rw [ite_eq_left (sn_bb.2 hs)]
          obtain ⟨k, hk, he⟩ := hs
          rw [he, HS_fst hk le_rfl]
          simp
        · rw [ite_eq_right (fun h => hs (sn_bb.1 h)), HS_ord hs le_rfl]
  · have hb' := ord_not Q (d := d) hb
    rw [HS_ord hf h1]
    rcases Nat.lt_or_ge c m with hc | hc
    · rw [RR_mid _ _ _ h1 hc, RR_mid _ _ _ h1 hc, HS_ord hf (by omega)]
    · obtain rfl : c = m := by omega
      rw [RR_ord_m hf hm]
      by_cases hs : Sn Q d (col Q (!d) b)
      · rw [ite_eq_left hs, RR_fst_m (fst_bb.2 hs) hm, HS_zero]
      · rw [ite_eq_right hs, RR_ord_m (fun h => hs (fst_bb.1 h)) hm, Bool.not_not]
        by_cases hy : P1MK.Fst Q d (col Q d (col Q (!d) b))
        · rw [ite_eq_left (sn_bb.2 hy)]
          obtain ⟨k, hk, he⟩ := hy
          rw [he, HS_fst hk le_rfl]
          simp
        · rw [ite_eq_right (fun h => hy (sn_bb.1 h)), HS_ord hy le_rfl]

/-- `e` commutes with the half-step. -/
theorem HRO (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : HS Q m (fr d (hh Q)) (RO Q v) = RO Q (HS Q m d v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  unfold HS RO H
  dsimp only
  simp only [eo_fst]
  by_cases h0 : c = 0
  · simp [h0]
  · simp only [h0, if_false, false_or]
    by_cases hf : P1MK.Fst Q d b
    · simp only [hf, if_true, true_and]
      split_ifs <;> simp
    · simp only [hf, if_false, false_and]
      rw [← fr_not, eo_col]

/-- `e` commutes with `S`. -/
theorem ROS (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : SS Q m (fr d (hh Q)) (RO Q v) = RO Q (SS Q m d v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  have hs : Sn Q (fr d (hh Q)) (eo Q b) ↔ Sn Q d b := by rw [sn_iff, sn_iff, ← fr_not, eo_fst]
  unfold SS RO
  dsimp only
  simp only [hs, eo_col]
  split_ifs <;> simp

theorem hit_RO (n : ℕ) : ∀ d v, hit Q m n (fr d (hh Q)) (RO Q v) = RO Q (hit Q m n d v) := by
  induction n with
  | zero => intro d v; rfl
  | succ n ih =>
    intro d v
    change hit Q m n (!fr d (hh Q)) (HS Q m (fr d (hh Q)) (RO Q v)) = RO Q (hit Q m n (!d) (HS Q m d v))
    rw [HRO, ← fr_not, ih]

/-- `H^n S H^n = S`. -/
theorem hit_S (hm : 1 ≤ m) (n : ℕ) : ∀ d v, Lab Q m d v.1 → hit Q m n (fr d n) (SS Q m (fr d n) (hit Q m n d v)) = SS Q m d v := by
  induction n with
  | zero => intro d v _; rfl
  | succ n ih =>
    intro d v hv
    rw [fr_succ, hit_right Q m n d v]
    change hit Q m n (!!fr d n) (HS Q m (!fr d n) (SS Q m (!fr d n) (HS Q m (fr d n) (hit Q m n d v)))) = _
    rw [HSH hm (hit_lab Q m n d v hv), Bool.not_not]
    exact ih d v hv

/-- Ordinary half-steps. -/
theorem hit_walk (n : ℕ) : ∀ (d : Bool) (b p : Q.B →₀ ℝ) (c : ℕ), 1 ≤ c → IsPosRoot Q b → slc Q d b = n + 1 → hit Q m n d ((b, c), p) = ((grp Q (gw Q d n) b, c), p) := by
  induction n with
  | zero =>
    intro d b p c _ _ _
    change ((b, c), p) = ((grp Q 1 b, c), p)
    rw [U09b3Aux.one_apply]
  | succ n ih =>
    intro d b p c hc hb h
    have hf : ¬ P1MK.Fst Q d b := by
      rintro ⟨j, hj, rfl⟩
      rw [slc_fst Q hj] at h
      omega
    have h1 := slc_ord Q hb hf
    change hit Q m n (!d) (HS Q m d ((b, c), p)) = ((grp Q (gw Q (!d) n * Q.chi.prod (!d)) b, c), p)
    rw [HS_ord hf hc, ih (!d) _ p c hc (ord_pos Q hb hf) (by omega), grp_mul]

theorem gw_simple {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {n : ℕ} (hn : hh Q = n + 1) : grp Q (gw Q (!d) n) (simpleRoot j) = eo Q (simpleRoot j) := by
  rw [eo_apply, show W0 Q = gw Q d (n + 1) by rw [← hn, gw_h]; rfl]
  change _ = -grp Q (gw Q (!d) n * Q.chi.prod (!d)) (simpleRoot j)
  rw [grp_mul, ← map_neg]
  congr 1
  have : col Q (!d) (simpleRoot j) = -simpleRoot j := col_simple Q (ne_iff.1 hj)
  change _ = -(col Q (!d) (simpleRoot j))
  rw [this, neg_neg]

/-- `R H^h = e`. -/
theorem RHh (hm : 2 ≤ m) (N : ℕ) : ∀ (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)), Lab Q m d v.1 →
    (if P1MK.pos Q d v.1 ≤ hh Q + 1 then hh Q + 1 - P1MK.pos Q d v.1 else m * hh Q + 2 - P1MK.pos Q d v.1 + hh Q + 1) = N →
    RR Q m (fr d (hh Q)) (hit Q m (hh Q) d v) = RO Q v := by
  have hh0 := hh_pos Q
  have hmh : 2 * hh Q ≤ m * hh Q := Nat.mul_le_mul_right _ hm
  induction N with
  | zero =>
    intro d v hv hN
    have hp : P1MK.pos Q d v.1 = hh Q + 1 := by
      split_ifs at hN <;> omega
    obtain ⟨⟨b, c⟩, p⟩ := v
    -- the label is `(α_j, 2)`
    obtain ⟨j, hj, he⟩ : ∃ j, Q.chi.colour j ≠ d ∧ (b, c) = (simpleRoot j, 2) := by
      have hb := lab_pos Q m hv
      obtain ⟨h1, h2, _⟩ := slc_spec Q hb d
      dsimp only at hp hb h1 h2
      have hc0 : c ≠ 0 := fun h => by have := (pos_zero Q m hv).2 h; dsimp only at this; omega
      unfold P1MK.pos at hp
      dsimp only at hp
      rw [ite_eq_right hc0] at hp
      obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hp
      have ht : t = 1 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · obtain rfl : t = 0 := by omega
          omega
        · have := Nat.mul_le_mul_right (hh Q) (show 2 ≤ t by omega)
          omega
      subst ht
      obtain ⟨j, hj, he⟩ := slc_one Q hb (show slc Q d b = 1 by omega)
      exact ⟨j, hj, by rw [he]⟩
    rw [he]
    obtain ⟨n, hn⟩ : ∃ n, hh Q = n + 1 := ⟨hh Q - 1, by omega⟩
    have h1 : hit Q m (hh Q) d ((simpleRoot j, 2), p) = ((eo Q (simpleRoot j), 1), -p) := by
      rw [hn]
      change hit Q m n (!d) (HS Q m d ((simpleRoot j, 2), p)) = _
      rw [HS_fst hj (by omega), ite_eq_left (by omega), hit_walk n (!d) _ _ _ le_rfl (simple_pos Q j) (by rw [slc_snd Q (ne_iff.1 hj), hn]), gw_simple hj hn]
    rw [h1, RR_mid _ _ _ le_rfl (by omega)]
    rfl
  | succ N ih =>
    intro d v hv hN
    -- one half-step back
    obtain ⟨e, rfl⟩ : ∃ e, d = !e := ⟨!d, by simp⟩
    obtain ⟨y, p⟩ := v
    obtain ⟨x, hx, rfl⟩ := exists_H Q m hv
    obtain ⟨q, hq⟩ : ∃ q, HS Q m e (x, q) = (H Q m e x, p) := by
      by_cases h : x.2 = 0 ∨ (P1MK.Fst Q e x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ m)
      · exact ⟨-p, by unfold HS; rw [ite_eq_left h, neg_neg]⟩
      · exact ⟨p, by unfold HS; rw [ite_eq_right h]⟩
    have hpx := pos_le Q m hx
    have hpos : (x.2 = 0 → P1MK.pos Q e x = 0 ∧ P1MK.pos Q (!e) (H Q m e x) = m * hh Q + 1) ∧ (x.2 ≠ 0 → P1MK.pos Q (!e) (H Q m e x) + 1 = P1MK.pos Q e x) :=
      ⟨fun h => ⟨(pos_zero Q m hx).2 h, pos_last Q m (H_mem Q m hx) (by unfold H; rw [ite_eq_left h])⟩, fun h => pos_H Q m hx h⟩
    have h1 := ih e (x, q) hx (by
      dsimp only at hN ⊢
      by_cases h0 : x.2 = 0
      · obtain ⟨h2, h3⟩ := hpos.1 h0
        rw [h3] at hN
        rw [h2]
        split_ifs at hN ⊢ <;> omega
      · have h2 := hpos.2 h0
        split_ifs at hN ⊢ <;> omega)
    rw [← hq]
    have h2 : hit Q m (hh Q) (!e) (HS Q m e (x, q)) = HS Q m (fr e (hh Q)) (hit Q m (hh Q) e (x, q)) := by
      rw [← hit_right]
      rfl
    rw [h2, fr_not, RH (by omega) (hit_lab Q m _ e _ hx), h1, HRO]

theorem RHh' (hm : 2 ≤ m) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : RR Q m (fr d (hh Q)) (hit Q m (hh Q) d v) = RO Q v :=
  RHh hm _ d v hv rfl

theorem RO_lab {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : Lab Q m (fr d (hh Q)) (RO Q v).1 := by
  rcases hv with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, h⟩
  · exact Or.inl ⟨eo_pos Q h, h1, h2⟩
  · refine Or.inr (Or.inl ⟨h0, pe Q i, by rw [pe_colour, hi], ?_⟩)
    change eo Q v.1.1 = _
    rw [h, pe_spec]
  · exact Or.inr (Or.inr ⟨h0, (eo_fst Q).2 h⟩)

/-- The reflection `T = S R` in the frame `d`. -/
noncomputable def TT (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) := SS Q m d (RR Q m d v)

/-- **`T` in its near frame, even `h`**: `T H^s = H^s (e S)`, `2 s = h`. -/
theorem T_even (hm : 2 ≤ m) {s : ℕ} (hs : hh Q = s + s) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) :
    TT (m := m) (fr d s) (hit Q m s d v) = hit Q m s d (RO Q (SS Q m d v)) := by
  have hfr : ∀ a, fr a (hh Q) = a := fun a => by rw [hs, fr_add, fr_fr]
  -- write `v = H^s v'`
  obtain ⟨v', hv', rfl⟩ : ∃ v', Lab Q m (fr d s) v'.1 ∧ hit Q m s (fr d s) v' = v := by
    have back : ∀ (n : ℕ) (e : Bool) (u : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)), Lab Q m (fr e n) u.1 → ∃ u', Lab Q m e u'.1 ∧ hit Q m n e u' = u := by
      intro n
      induction n with
      | zero => intro e u hu; exact ⟨u, hu, rfl⟩
      | succ n ih =>
        intro e u hu
        obtain ⟨u1, h1, h2⟩ := ih (!e) u hu
        obtain ⟨x, hx, he⟩ := exists_H Q m h1
        by_cases h : x.2 = 0 ∨ (P1MK.Fst Q e x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ m)
        · refine ⟨(x, -u1.2), hx, ?_⟩
          change hit Q m n (!e) (HS Q m e (x, -u1.2)) = u
          rw [show HS Q m e (x, -u1.2) = u1 by unfold HS; rw [ite_eq_left h, neg_neg, he]]
          exact h2
        · refine ⟨(x, u1.2), hx, ?_⟩
          change hit Q m n (!e) (HS Q m e (x, u1.2)) = u
          rw [show HS Q m e (x, u1.2) = u1 by unfold HS; rw [ite_eq_right h, he]]
          exact h2
    exact back s (fr d s) v (by rw [fr_fr]; exact hv)
  set d1 := fr d s with hd1
  have hd : fr d1 s = d := by rw [hd1, fr_fr]
  have h1 : hit Q m s d (hit Q m s d1 v') = hit Q m (hh Q) d1 v' := by rw [hs, hit_add, hd]
  have h2 := RHh' hm hv'
  rw [hfr] at h2
  have h3 := hit_S (by omega) s d1 v' hv'
  rw [hd] at h3
  have h4 := hit_RO (m := m) s d (SS Q m d (hit Q m s d1 v'))
  rw [hfr] at h4
  have h5 := ROS (m := m) d1 v'
  rw [hfr] at h5
  unfold TT
  rw [h1, h2, h4, h3, h5]

/-- **`T` in its near frame, odd `h`**: `T H^s = H^s (S e H)`, `2 s = h + 1`. -/
theorem T_odd (hm : 2 ≤ m) {s : ℕ} (hs : hh Q + 1 = s + s) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) :
    TT (m := m) (fr d s) (hit Q m s d v) = hit Q m s d (SS Q m d (RO Q (HS Q m d v))) := by
  have hfr : ∀ a, fr (!a) (hh Q) = a := fun a => by
    have h : fr a (hh Q + 1) = a := by rw [hs, fr_add, fr_fr]
    exact h
  obtain ⟨v', hv', rfl⟩ : ∃ v', Lab Q m (fr d s) v'.1 ∧ hit Q m s (fr d s) v' = v := by
    have back : ∀ (n : ℕ) (e : Bool) (u : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)), Lab Q m (fr e n) u.1 → ∃ u', Lab Q m e u'.1 ∧ hit Q m n e u' = u := by
      intro n
      induction n with
      | zero => intro e u hu; exact ⟨u, hu, rfl⟩
      | succ n ih =>
        intro e u hu
        obtain ⟨u1, h1, h2⟩ := ih (!e) u hu
        obtain ⟨x, hx, he⟩ := exists_H Q m h1
        by_cases h : x.2 = 0 ∨ (P1MK.Fst Q e x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ m)
        · refine ⟨(x, -u1.2), hx, ?_⟩
          change hit Q m n (!e) (HS Q m e (x, -u1.2)) = u
          rw [show HS Q m e (x, -u1.2) = u1 by unfold HS; rw [ite_eq_left h, neg_neg, he]]
          exact h2
        · refine ⟨(x, u1.2), hx, ?_⟩
          change hit Q m n (!e) (HS Q m e (x, u1.2)) = u
          rw [show HS Q m e (x, u1.2) = u1 by unfold HS; rw [ite_eq_right h, he]]
          exact h2
    exact back s (fr d s) v (by rw [fr_fr]; exact hv)
  set d1 := fr d s with hd1
  have hd : fr d1 s = d := by rw [hd1, fr_fr]
  have h1 : hit Q m s d (hit Q m s d1 v') = hit Q m (hh Q) (!d1) (HS Q m d1 v') := by
    have : hit Q m (hh Q + 1) d1 v' = hit Q m (hh Q) (!d1) (HS Q m d1 v') := rfl
    rw [← this, hs, hit_add, hd]
  have hu : Lab Q m (!d1) (HS Q m d1 v').1 := H_mem Q m hv'
  have h2 := RHh' hm hu
  rw [hfr] at h2
  -- the right side
  have h3 : HS Q m d (hit Q m s d1 v') = hit Q m s (!d1) (HS Q m d1 v') := by
    have h4 := hit_right Q m s d1 v'
    rw [hd] at h4
    exact h4.symm
  have h5 := hit_RO (m := m) s (!d1) (HS Q m d1 v')
  rw [hfr] at h5
  have h6 := RO_lab (Q := Q) hu
  rw [hfr] at h6
  have h7 := hit_S (by omega) s d1 _ h6
  rw [hd] at h7
  unfold TT
  rw [h1, h2, h3, ← h5, h7]

/-- The explicit form of `S e H` for odd `h`. -/
theorem SeH (hodd : ∀ a, fr (!a) (hh Q) = a) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) :
    SS Q m d (RO Q (HS Q m d v)) = ((eo Q v.1.1, m + 1 - v.1.2), v.2) := by
  obtain ⟨x, p⟩ := v
  rcases lab_cases Q m hv with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [HS_zero]
    unfold RO
    dsimp only
    rw [SS_last, neg_neg]
    rfl
  · have hs : Sn Q d (eo Q (simpleRoot j)) := by
      refine ⟨pe Q j, ?_, pe_spec Q j⟩
      rw [pe_colour, ne_iff.1 hj, hodd]
    rw [HS_fst hj h1]
    unfold RO
    dsimp only
    rw [SS_snd hs (by omega)]
    refine Prod.ext (Prod.ext rfl (by dsimp only; omega)) ?_
    dsimp only
    split_ifs <;> first | (exfalso; omega) | simp
  · rw [HS_ord hf h1]
    unfold RO
    dsimp only
    rw [← eo_col, hodd]
    have hn : ¬ Sn Q d (col Q d (eo Q b)) := by
      rintro ⟨i, hi, he⟩
      have h3 : eo Q b = -simpleRoot i := by rw [← col_col Q d (eo Q b), he, col_simple Q hi]
      exact not_both Q (simple_pos Q i) (h3 ▸ eo_pos Q hb)
    rw [SS_ord hn h2, col_col, neg_neg]

end Maps

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Data

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- An injective linear map that keeps the positive roots of `h` permutes its simple roots. -/
theorem pif_perm {d : Bool} {h : Finset ((Q.B →₀ ℝ) × ℕ)} (f : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (hinj : Function.Injective f)
    (hf : ∀ r, IsPosRoot Q r → (∀ y ∈ h, bf Q r (vec Q m d y) = 0) → IsPosRoot Q (f r) ∧ ∀ y ∈ h, bf Q (f r) (vec Q m d y) = 0) {a : Q.B →₀ ℝ}
    (ha : a ∈ Pif Q m d h) : f a ∈ Pif Q m d h := by
  rw [mem_pif] at ha ⊢
  refine ⟨hf a ha.1.1 ha.1.2, fun hs => ha.2 ?_⟩
  set P : Set (Q.B →₀ ℝ) := {r | IsPosRoot Q r ∧ ∀ y ∈ h, bf Q r (vec Q m d y) = 0} with hP
  have hfin : P.Finite := by
    have hfs : (roots Q.cs).Finite := Set.Finite.subset (Set.finite_range fun p : Q.G × Q.B => grp Q p.1 (simpleRoot p.2)) (by
      rintro r ⟨u, i, he⟩
      exact ⟨(u, i), he⟩)
    exact hfs.subset fun r hr => hr.1.1
  have : Finite P := hfin.to_subtype
  let F : P → P := fun r => ⟨f r.1, hf r.1 r.2.1 r.2.2⟩
  have hF : Function.Surjective F := Finite.surjective_of_injective fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hsub : P \ {f a} ⊆ f.restrictScalars NNReal '' (P \ {a}) := by
    rintro r ⟨hr, hra⟩
    obtain ⟨⟨t, ht⟩, he⟩ := hF ⟨r, hr⟩
    have he' : f t = r := congrArg Subtype.val he
    exact ⟨t, ⟨ht, fun h' => hra (by rw [← he', Set.mem_singleton_iff.1 h']; rfl)⟩, he'⟩
  have h1 := Submodule.span_mono hsub hs
  rw [Submodule.span_image] at h1
  obtain ⟨t, ht, he⟩ := h1
  have : t = a := hinj he
  exact this ▸ ht

/-- `e` on labels. -/
noncomputable def eL (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ := (eo Q x.1, x.2)

theorem eL_eL (x : (Q.B →₀ ℝ) × ℕ) : eL Q (eL Q x) = x := Prod.ext (eo_inv Q x.1) rfl

theorem eo_injective : Function.Injective (eo Q) := fun x y h => by rw [← eo_inv Q x, h, eo_inv]

/-! ## `h` even -/

section Even

variable (hE : ∀ a, fr a (hh Q) = a)
include hE

theorem eL_lab {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : Lab Q m true (eL Q x) := by
  have h := RO_lab (Q := Q) (m := m) (v := (x, 0)) hx
  rwa [hE] at h

theorem eL_vec (x : (Q.B →₀ ℝ) × ℕ) : vec Q m true (eL Q x) = eo Q (vec Q m true x) := by
  have h := eo_L Q true x.1
  rw [hE] at h
  unfold vec eL
  dsimp only
  split_ifs
  · exact h
  · rw [h, map_neg]

theorem eL_rel {x y : (Q.B →₀ ℝ) × ℕ} (h : Rel Q true x y) : Rel Q true (eL Q x) (eL Q y) := by
  have hc (a b : Q.B →₀ ℝ) : E Q true (eo Q a) (eo Q b) = E Q true a b := by
    have := eo_E Q true a b
    rwa [hE] at this
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [eL, hc]
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem eL_pos {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : P1MK.pos Q true (eL Q x) = P1MK.pos Q true x := by
  have h := eo_slc Q _ true x.1 (lab_pos Q m hx) rfl
  rw [hE] at h
  unfold P1MK.pos eL
  dsimp only
  rw [h]

theorem eL_snd (b : Q.B →₀ ℝ) : Snd Q (eo Q b) ↔ Snd Q b := by
  have h := eo_fst (Q := Q) (d := false) (b := b)
  rw [hE] at h
  rw [snd_iff, snd_iff, h]

theorem tS_eL (x : (Q.B →₀ ℝ) × ℕ) : tS Q m (eL Q x) = eL Q (tS Q m x) := by
  have hc : col Q true (eo Q x.1) = eo Q (col Q true x.1) := by
    have := eo_col Q true x.1
    rwa [hE] at this
  unfold tS eL
  dsimp only
  simp only [eL_snd Q hE, hc]
  split_ifs <;> rfl

/-- `e S` on labels. -/
noncomputable def tE (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ := eL Q (tS Q m x)

omit hE in
/-- The linear part of `S` on the vectors of a face, exact sign, for all labels. -/
theorem wS_vec (hm : 1 ≤ m) {N : Finset ((Q.B →₀ ℝ) × ℕ)} {l : (Q.B →₀ ℝ) × ℕ} (hl : Lab Q m true l) (hN : ∀ a ∈ N, Lab Q m true a)
    (h : ∀ a ∈ N, a ≠ l → Rel Q true l a) (hnr : l.2 = m + 1 → l ∈ N) : grp Q (wS Q m N) (vec Q m true l) = eS Q m l • vec Q m true (tS Q m l) := by
  obtain ⟨h1, h2⟩ := tS_vec Q m hm hl hN h hnr
  rcases lab3 Q m hl with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h3, h4, rfl⟩
  · rw [h1 (Or.inr ⟨i, hi, rfl⟩), tS_snd Q m hi hc]
    have hs : Snd Q (simpleRoot i) := ⟨i, hi, rfl⟩
    unfold eS vec
    dsimp only
    by_cases h0 : c = 0
    · subst h0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), neg_one_smul]
    · by_cases hcm : c = m
      · subst hcm
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), neg_one_smul, neg_neg]
      · rw [ite_eq_left (by omega), ite_eq_left (Or.inr ⟨hs, h0, hcm⟩), ite_eq_left (by omega), one_smul]
  · rw [h1 (Or.inl rfl), tS_last]
    unfold eS
    rw [ite_eq_left (Or.inl rfl), one_smul]
  · have hn : ¬ ((b, c).2 = m + 1 ∨ Snd Q (b, c).1) := fun h => h.elim (fun h => by dsimp only at h; omega) hf
    rw [h2 hn]
    unfold eS
    rw [ite_eq_right (by rintro (h | ⟨h, _⟩); · exact hn (Or.inl h)
                         · exact hf h), neg_one_smul]

omit hE in
theorem eS_ne (l : (Q.B →₀ ℝ) × ℕ) : eS Q m l ≠ 0 := by unfold eS; split_ifs <;> norm_num

omit hE in
/-- The conditions of `wS_vec` for a face and its link. -/
theorem good_link {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hno : ∀ y, Lk Q m true h y → P1MK.pos Q true y ≤ m * hh Q) {l} (hl : l ∈ h ∨ Lk Q m true h l) :
    Lab Q m true l ∧ (∀ a ∈ nr Q (m * hh Q) h, Lab Q m true a) ∧ (∀ a ∈ nr Q (m * hh Q) h, a ≠ l → Rel Q true l a) ∧ (l.2 = m + 1 → l ∈ nr Q (m * hh Q) h) := by
  have hll : Lab Q m true l := hl.elim (fun h' => hf.1 l h') (fun h' => h'.lab)
  refine ⟨hll, fun a ha => hf.1 a (Finset.mem_filter.1 ha).1, fun a ha hne => ?_, fun h2 => ?_⟩
  · rcases hl with hl | hl
    · exact hf.2 l hl a (Finset.mem_filter.1 ha).1 hne.symm
    · exact hl.rel Q m (Finset.mem_filter.1 ha).1
  · have h3 := pos_last Q m hll h2
    rcases hl with hl | hl
    · exact Finset.mem_filter.2 ⟨hl, by omega⟩
    · have := hno l hl
      omega

omit hE in
/-- A face with `n` labels has no label in its link. -/
theorem no_link {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Cl Q m true C) (y : (Q.B →₀ ℝ) × ℕ) : ¬ Lk Q m true C y := fun hy => by
  have := face_card Q m hy.2
  rw [Finset.card_insert_of_notMem hy.1, hC.2] at this
  omega

/-- The vectors under `e c_{J - P}`. -/
theorem dE_vec (hm : 1 ≤ m) {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hno : ∀ y, Lk Q m true h y → P1MK.pos Q true y ≤ m * hh Q) {l} (hl : l ∈ h ∨ Lk Q m true h l) :
    eo Q (grp Q (wS Q m (nr Q (m * hh Q) h)) (vec Q m true l)) = eS Q m l • vec Q m true (tE Q m l) := by
  obtain ⟨g1, g2, g3, g4⟩ := good_link Q m hf hno hl
  rw [wS_vec Q m hm g1 g2 g3 g4, map_smul, ← eL_vec Q m hE]
  rfl

theorem dE_perp (hm : 1 ≤ m) {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hno : ∀ y, Lk Q m true h y → P1MK.pos Q true y ≤ m * hh Q) {l} (hl : l ∈ h ∨ Lk Q m true h l)
    (r : Q.B →₀ ℝ) : bf Q (eo Q (grp Q (wS Q m (nr Q (m * hh Q) h)) r)) (vec Q m true (tE Q m l)) = 0 ↔ bf Q r (vec Q m true l) = 0 := by
  have h1 := dE_vec Q m hE hm hf hno hl
  have h2 : bf Q (eo Q (grp Q (wS Q m (nr Q (m * hh Q) h)) r)) (eo Q (grp Q (wS Q m (nr Q (m * hh Q) h)) (vec Q m true l))) = bf Q r (vec Q m true l) := by
    rw [eo_bf, bf_grp]
  rw [← h2, h1, bf_smul, mul_eq_zero, or_iff_right (eS_ne Q m l)]

theorem tE_lab {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : Lab Q m true (tE Q m x) := eL_lab Q m hE (tS_lab Q m hx)

theorem tE_inv {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : tE Q m (tE Q m x) = x := by
  unfold tE
  rw [tS_eL Q m hE, tS_inv Q m hx, eL_eL]

omit hE in
/-- Positivity of `c_{J - P} r`. -/
theorem wS_pos {N h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) (hN : ∀ j, (simpleRoot j, m + 1) ∈ h → (simpleRoot j, m + 1) ∈ N)
    (hnear : ∀ y, Lk Q m true h y → m * hh Q < P1MK.pos Q true y → y ∈ N) {r : Q.B →₀ ℝ} (h1 : IsPosRoot Q r) (h2 : ∀ y ∈ h, bf Q r (vec Q m true y) = 0) :
    IsPosRoot Q (grp Q (wS Q m N) r) := by
  refine ⟨root_grp Q _ h1.1, ?_⟩
  by_contra hneg
  obtain ⟨j, hj, he⟩ := U09b2Aux.product_cross Q false (JP Q m N) (fun i hi => (Finset.mem_filter.1 hi).2.1) (jp_comm Q m _) r h1 hneg
  obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hj).2
  have hj' : Q.chi.colour j ≠ true := by rw [h3]; simp
  have hjl := fst_lab Q m hj'
  have hjp : m * hh Q < P1MK.pos Q true (simpleRoot j, m + 1) := by rw [pos_last Q m hjl rfl]; omega
  refine h4 (hnear _ (lk_mk Q m hf hjl (fun h' => h4 (hN j h')) fun y hy => (rel_last Q m hj' (hf.1 y hy) (fun h' => h4 (hN j (h' ▸ hy)))).2 ?_) hjp)
  rw [← fst_vec Q m hj', ← he]
  exact h2 y hy

omit hE in
theorem near_nr {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m true h) {j : Q.B} (hj : (simpleRoot j, m + 1) ∈ h) : (simpleRoot j, m + 1) ∈ nr Q (m * hh Q) h :=
  Finset.mem_filter.2 ⟨hj, by rw [pos_last Q m (hf.1 _ hj) rfl]; omega⟩

/-- **`e S` is a reflection datum.** -/
theorem rfl_E (hm : 1 ≤ m) (hev : Even m) : Rfl Q m (tE Q m) (m * hh Q) (fun N => eo Q ∘ₗ grp Q (wS Q m N)) := by
  have hS := rfl_S Q m hm hev
  have hinj (N) : Function.Injective (eo Q ∘ₗ grp Q (wS Q m N)) := fun x y h => by
    have h1 := eo_injective Q h
    rw [← wS_invol Q m N x, h1, wS_invol]
  refine ⟨fun x hx => tE_lab Q m hE hx, fun x hx => tE_inv Q m hE hx, fun x y hx hy hne h => eL_rel Q hE (tS_rel Q m hx hy hne h), fun x hx hp => ?_, fun x hx hp => ?_, hS.last, hS.axis,
    ?_, fun h hf _ hno l hl r => dE_perp Q m hE hm hf hno hl r, ?_⟩
  · unfold tE
    rw [eL_pos Q m hE (tS_lab Q m hx)]
    exact tS_pos Q m hm hx hp
  · unfold tE
    rw [eL_pos Q m hE (tS_lab Q m hx)]
    exact hS.near x hx hp
  · intro h hf hs hno a ha
    refine pif_perm Q m _ (hinj _) (fun r h1 h2 => ⟨eo_pos Q (wS_pos Q m hf (fun j hj => near_nr Q m hf hj) (fun y hy hp => absurd hp (not_lt.2 (hno y hy))) h1 h2), fun y hy => ?_⟩) ha
    have h3 := (dE_perp Q m hE hm hf hno (Or.inl (hs y hy)) r).2 (h2 _ (hs y hy))
    rwa [tE_inv Q m hE (hf.1 y hy)] at h3
  · intro C hC hs a ha
    have hno : ∀ y, Lk Q m true C y → P1MK.pos Q true y ≤ m * hh Q := fun y hy => (no_link Q m hC y hy).elim
    have h1 : (eo Q ∘ₗ grp Q (wS Q m (nr Q (m * hh Q) C))) (vec Q m true a) = eS Q m a • vec Q m true (tE Q m a) := dE_vec Q m hE hm hC.1 hno (Or.inl ha)
    refine ⟨?_, fun hfix => ?_⟩
    · rw [h1]
      unfold eS
      split_ifs
      · exact Or.inl (one_smul _ _)
      · exact Or.inr (neg_one_smul _ _)
    · rw [h1, hfix]
      have h2 : eS Q m a = 1 := by
        rcases lab3 Q m (hC.1.1 a ha) with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h3, h4, rfl⟩
        · have h3 := congrArg Prod.snd hfix
          unfold tE eL at h3
          rw [tS_snd Q m hi hc] at h3
          dsimp only at h3
          unfold eS
          rw [ite_eq_left (Or.inr ⟨⟨i, hi, rfl⟩, by dsimp only; omega, by dsimp only; omega⟩)]
        · unfold eS; rw [ite_eq_left (Or.inl rfl)]
        · have h5 := congrArg Prod.snd hfix
          unfold tE eL at h5
          rw [tS_ord Q m hf h4] at h5
          dsimp only at h5
          obtain ⟨t, rfl⟩ := hev
          omega
      rw [h2, one_smul]

theorem pl_E (hm : 1 ≤ m) (hev : Even m) : Pl Q m (tE Q m) (m * hh Q) (fun N => eo Q ∘ₗ grp Q (wS Q m N)) (-1) (fun x => -eS Q m x) (fun N => W0 Q * wS Q m N) := by
  have hP := pl_S Q m hm hev
  have hR := rfl_E Q m hE hm hev
  refine ⟨by norm_num, fun x hx => by have := hP.ee x hx; linarith, fun x hx => ?_, fun N => ?_, fun C hC a ha => ?_, fun C hC a ha h => ?_, ?_⟩
  · have h1 : eS Q m (tE Q m x) = eS Q m (tS Q m x) := by
      unfold tE eS eL
      dsimp only
      simp only [eL_snd Q hE]
    rw [h1, hP.et x hx]
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, eo_apply, LinearMap.smul_apply, grp_mul, neg_one_smul]
  · have hno : ∀ y, Lk Q m true C y → P1MK.pos Q true y ≤ m * hh Q := fun y hy => (no_link Q m hC.1 y hy).elim
    have h1 := dE_vec Q m hE hm hC.1.1 hno (Or.inl ha)
    rw [LinearMap.comp_apply, h1]
    congr 1
    ring
  · have h1 := (hR.Dact C hC.1 hC.2 a ha).2 h
    have hno : ∀ y, Lk Q m true C y → P1MK.pos Q true y ≤ m * hh Q := fun y hy => (no_link Q m hC.1 y hy).elim
    have h2 := dE_vec Q m hE hm hC.1.1 hno (Or.inl ha)
    rw [LinearMap.comp_apply, h2, h] at h1
    -- the vector is not zero
    obtain ⟨g, _, _, h3⟩ := wall Q m hC.1.1 ha
    have h4 : (eS Q m a - 1) * bf Q g (vec Q m true a) = 0 := by
      have := congrArg (bf Q g) h1
      rw [bf_smul] at this
      linarith
    have := (mul_eq_zero.1 h4).resolve_right h3
    linarith
  · intro C hC h hhC hs hnear a ha
    have hf := face_sub Q m hC.1.1 hhC
    have hno : ∀ y, Lk Q m true C y → P1MK.pos Q true y ≤ m * hh Q := fun y hy => (no_link Q m hC.1 y hy).elim
    refine pif_perm Q m (eo Q ∘ₗ grp Q (wS Q m (nr Q (m * hh Q) C))) (fun x y h => ?_) (fun r h1 h2 => ⟨eo_pos Q (wS_pos Q m hf (fun j hj => near_nr Q m hC.1.1 (hhC hj))
      (fun y hy hp => Finset.mem_filter.2 ⟨hnear y hy hp, hp⟩) h1 h2), fun y hy => ?_⟩) ha
    · have h1 := eo_injective Q h
      rw [← wS_invol Q m (nr Q (m * hh Q) C) x, h1, wS_invol]
    · have h3 := (dE_perp Q m hE hm hC.1.1 hno (Or.inl (hhC (hs y hy))) r).2 (h2 _ (hs y hy))
      rwa [tE_inv Q m hE (hf.1 y hy)] at h3

end Even

/-! ## `h` odd -/

section Odd

variable (hO : ∀ a, fr (!a) (hh Q) = a)
include hO

/-- `(b, c) ↦ (e b, m + 1 - c)`. -/
noncomputable def tO (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ := (eo Q x.1, m + 1 - x.2)

omit hO in
theorem tO_inv {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : tO Q m (tO Q m x) = x := by
  have := lab_le Q m hx
  exact Prod.ext (eo_inv Q x.1) (by unfold tO; dsimp only; omega)

theorem tO_lab {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : Lab Q m true (tO Q m x) := by
  rcases hx with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, j, hj, h⟩
  · exact Or.inl ⟨eo_pos Q h, by unfold tO; dsimp only; omega, by unfold tO; dsimp only; omega⟩
  · refine Or.inr (Or.inr ⟨by unfold tO; dsimp only; omega, pe Q i, ?_, by unfold tO; dsimp only; rw [h, pe_spec]⟩)
    rw [pe_colour, hi]
    have := hO false
    rw [Bool.not_false] at this
    rw [this]; simp
  · refine Or.inr (Or.inl ⟨by unfold tO; dsimp only; omega, pe Q j, ?_, by unfold tO; dsimp only; rw [h, pe_spec]⟩)
    rw [pe_colour, ne_iff.1 hj]
    exact hO true

theorem eo_L_odd (b : Q.B →₀ ℝ) : L Q true (eo Q b) = -eo Q (L Q true b) := by
  have h := eo_L Q false b
  have h1 := hO true
  rw [Bool.not_true] at h1
  have h2 := L_not Q true b
  rw [Bool.not_true] at h2
  rw [h1, h2, map_neg] at h
  exact h

theorem tO_vec {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : eo Q (vec Q m true x) = -vec Q m true (tO Q m x) := by
  have h1 := lab_le Q m hx
  have h2 := eo_L_odd Q hO x.1
  unfold vec tO
  dsimp only
  by_cases h : 1 ≤ x.2 ∧ x.2 ≤ m
  · rw [ite_eq_left h, ite_eq_left (by omega), h2, neg_neg]
  · rw [ite_eq_right h, ite_eq_right (by omega), h2, map_neg, neg_neg]

theorem tO_perp {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (r : Q.B →₀ ℝ) : bf Q (eo Q r) (vec Q m true (tO Q m x)) = 0 ↔ bf Q r (vec Q m true x) = 0 := by
  have h := tO_vec Q m hO hx
  rw [show vec Q m true (tO Q m x) = -eo Q (vec Q m true x) by rw [h, neg_neg], bf_neg, eo_bf, neg_eq_zero]

/-- **The reflection datum of `T` for odd `h`.** -/
theorem rfl_O (hev : Even m) : Rfl Q m (tO Q m) (m * hh Q + 1) (fun _ => eo Q) := by
  have hle {x} (hx : Lab Q m true x) := pos_le Q m hx
  have hE1 (a b : Q.B →₀ ℝ) : E Q true (eo Q a) (eo Q b) = E Q true b a := by
    have h := eo_E Q false a b
    have h1 := hO true
    rw [Bool.not_true] at h1
    rw [h1] at h
    rw [h]
    have := E_swap Q true a b
    rwa [Bool.not_true] at this
  have hno : ∀ x, Lab Q m true x → 2 * P1MK.pos Q true x ≠ m * hh Q + 1 := by
    intro x _ h
    obtain ⟨t, rfl⟩ := hev
    have : (t + t) * hh Q = 2 * (t * hh Q) := by ring
    omega
  refine ⟨fun x hx => tO_lab Q m hO hx, fun x hx => tO_inv Q m hx, fun x y hx hy _ h => ?_, fun x hx _ => ?_, fun x hx hp => absurd hp (not_lt.2 (hle hx)),
    fun x hx hp => absurd hp (not_lt.2 (hle hx)), fun x y hx _ _ h => ?_, ?_, fun h hf _ _ l hl r => tO_perp Q m hO (hl.elim (fun h' => hf.1 l h') fun h' => h'.lab) r, ?_⟩
  · have hxl := lab_le Q m hx
    have hyl := lab_le Q m hy
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold tO at h ⊢ <;> dsimp only at h ⊢ <;> simp only [hE1]
    · exact h2 (by omega)
    · exact h1 (by omega)
    · exact (h3 (by omega)).symm
  · have hb := lab_pos Q m hx
    have h1 := eo_slc Q _ false x.1 hb rfl
    have h2 := hO true
    rw [Bool.not_true] at h2
    rw [h2] at h1
    have h3 := slc_rev Q _ true x.1 hb rfl
    rw [Bool.not_true] at h3
    have hxl := lab_le Q m hx
    by_cases h0 : x.2 = 0
    · rw [(pos_zero Q m hx).2 h0, pos_last Q m (tO_lab Q m hO hx) (by unfold tO; dsimp only; omega)]
      omega
    · by_cases h4 : x.2 = m + 1
      · rw [pos_last Q m hx h4, (pos_zero Q m (tO_lab Q m hO hx)).2 (by unfold tO; dsimp only; omega)]
      · unfold P1MK.pos tO
        dsimp only
        rw [ite_eq_right h0, ite_eq_right (by omega), h1]
        obtain ⟨t, ht⟩ : ∃ t, x.2 = t + 1 := ⟨x.2 - 1, by omega⟩
        obtain ⟨u, hu⟩ : ∃ u, m = t + 1 + u := ⟨m - (t + 1), by omega⟩
        rw [ht, show t + 1 - 1 = t by omega, show m + 1 - (t + 1) - 1 = u by omega, hu, _root_.add_mul, _root_.add_mul]
        omega
  · rcases h with h | h
    · exact absurd h (not_lt.2 (hle hx))
    · exact absurd h (hno x hx)
  · intro h hf hs _ a ha
    refine pif_perm Q m _ (eo_injective Q) (fun r h1 h2 => ⟨eo_pos Q h1, fun y hy => ?_⟩) ha
    have h3 := (tO_perp Q m hO (hf.1 _ (hs y hy)) r).2 (h2 _ (hs y hy))
    rwa [tO_inv Q m (hf.1 y hy)] at h3
  · intro C hC _ a ha
    refine ⟨Or.inr (tO_vec Q m hO (hC.1.1 a ha)), fun hfix => ?_⟩
    have h1 := congrArg Prod.snd hfix
    have h2 := lab_le Q m (hC.1.1 a ha)
    unfold tO at h1
    dsimp only at h1
    obtain ⟨t, rfl⟩ := hev
    omega

theorem pl_O (hev : Even m) : Pl Q m (tO Q m) (m * hh Q + 1) (fun _ => eo Q) (-1) (fun _ => 1) (fun _ => W0 Q) := by
  refine ⟨by norm_num, fun x _ => by norm_num, fun x _ => rfl, fun N => ?_, fun C hC a ha => ?_, fun C hC a ha h => ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [eo_apply, LinearMap.smul_apply, neg_one_smul]
  · rw [tO_vec Q m hO (hC.1.1.1 a ha), mul_one, neg_one_smul]
  · exfalso
    have h1 := congrArg Prod.snd h
    have h2 := lab_le Q m (hC.1.1.1 a ha)
    unfold tO at h1
    dsimp only at h1
    obtain ⟨t, rfl⟩ := hev
    omega
  · intro C hC h hhC hs _ a ha
    have hf := face_sub Q m hC.1.1 hhC
    refine pif_perm Q m _ (eo_injective Q) (fun r h1 h2 => ⟨eo_pos Q h1, fun y hy => ?_⟩) ha
    have h3 := (tO_perp Q m hO (hf.1 _ (hs y hy)) r).2 (h2 _ (hs y hy))
    rwa [tO_inv Q m (hf.1 y hy)] at h3

end Odd

end Data

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK SHL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Iter

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The label after `n` half-steps. -/
noncomputable def Hl : ℕ → Bool → (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ
  | 0, _, x => x
  | n + 1, d, x => Hl n (!d) (H Q m d x)

/-- The sign of one half-step. -/
noncomputable def ηs (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : ℝ := if x.2 = 0 ∨ (P1MK.Fst Q d x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ m) then -1 else 1

/-- The sign after `n` half-steps. -/
noncomputable def sg' : ℕ → Bool → (Q.B →₀ ℝ) × ℕ → ℝ
  | 0, _, _ => 1
  | n + 1, d, x => sg' n (!d) (H Q m d x) * ηs Q m d x

theorem hit_eq (n : ℕ) : ∀ d x p, hit Q m n d (x, p) = (Hl Q m n d x, sg' Q m n d x • p) := by
  induction n with
  | zero => intro d x p; exact Prod.ext rfl (one_smul _ _).symm
  | succ n ih =>
    intro d x p
    change hit Q m n (!d) (HS Q m d (x, p)) = (Hl Q m n (!d) (H Q m d x), (sg' Q m n (!d) (H Q m d x) * ηs Q m d x) • p)
    have h : HS Q m d (x, p) = (H Q m d x, ηs Q m d x • p) := by
      unfold HS ηs
      dsimp only
      split_ifs <;> simp
    rw [h, ih, smul_smul]

theorem sg'_sq (n : ℕ) : ∀ d x, sg' Q m n d x * sg' Q m n d x = 1 := by
  induction n with
  | zero => intro d x; exact one_mul 1
  | succ n ih =>
    intro d x
    have h : ηs Q m d x * ηs Q m d x = 1 := by unfold ηs; split_ifs <;> norm_num
    change (sg' Q m n (!d) (H Q m d x) * ηs Q m d x) * (sg' Q m n (!d) (H Q m d x) * ηs Q m d x) = 1
    calc _ = (sg' Q m n (!d) (H Q m d x) * sg' Q m n (!d) (H Q m d x)) * (ηs Q m d x * ηs Q m d x) := by ring
      _ = 1 := by rw [ih, h, one_mul]

theorem Hl_lab (n : ℕ) : ∀ d x, Lab Q m d x → Lab Q m (fr d n) (Hl Q m n d x) := by
  induction n with
  | zero => intro d x h; exact h
  | succ n ih => intro d x h; exact ih (!d) _ (H_mem Q m h)

theorem Hl_inj (n : ℕ) : ∀ d x y, Lab Q m d x → Lab Q m d y → Hl Q m n d x = Hl Q m n d y → x = y := by
  induction n with
  | zero => intro d x y _ _ h; exact h
  | succ n ih => intro d x y hx hy h; exact H_inj Q m hx hy (ih (!d) _ _ (H_mem Q m hx) (H_mem Q m hy) h)

/-- The half-step on vectors, with the exact sign. -/
theorem turnS (hm : 1 ≤ m) {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) :
    ∃ w : Q.G, ∀ x ∈ C, vec Q m (!d) (H Q m d x) = ηs Q m d x • grp Q w (vec Q m d x) := by
  let I := Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ (simpleRoot i, 0) ∉ C
  have hI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = d := (Finset.mem_filter.1 hi).2.1
  have comm : (↑I : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi j hj _ => Q.chi.comm i j ((hI i hi).trans (hI j hj).symm)
  let w := I.noncommProd Q.cs.simple comm
  have act (x : Q.B →₀ ℝ) : grp Q w x = x - ∑ i ∈ I, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d I hI comm x
  have fixL (y : Q.B →₀ ℝ) (h : ∀ i ∈ I, y i = 0) : grp Q w (L Q d y) = L Q d y := by
    rw [act, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [bf_comm, L_pair, ite_eq_left (hI i hi), h i hi]
    simp
  have fixFst {j : Q.B} (hj : Q.chi.colour j ≠ d) : grp Q w (L Q d (simpleRoot j)) = L Q d (simpleRoot j) :=
    fixL _ fun i hi => simple_ne Q fun he => hj (he ▸ hI i hi)
  have full {b : Q.B →₀ ℝ} {c : ℕ} (hb : (b, c) ∈ C) (hc : 1 ≤ c) : col Q d (L Q d b) = grp Q w (L Q d b) := by
    have hp : col Q d (L Q d b) = L Q d b -
        ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q (L Q d b) (simpleRoot i)) • simpleRoot i :=
      U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
    rw [hp, act]
    congr 1
    symm
    apply Finset.sum_subset
    · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI i hi⟩
    · intro i hi hiI
      have hid := (Finset.mem_filter.1 hi).2
      have hif : (simpleRoot i, 0) ∈ C := by
        by_contra hn
        exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn⟩)
      have h0 := (vec_perp Q m _ _).1 (zero_perp Q m hid hC hif hb (fun he => by have := congrArg Prod.snd he; dsimp only at this; omega))
      rw [bf_comm, h0]
      simp
  have vmid (e : Bool) (b : Q.B →₀ ℝ) {c : ℕ} (h : 1 ≤ c ∧ c ≤ m) : vec Q m e (b, c) = L Q e b := by unfold vec; rw [ite_eq_left h]
  have vend (e : Bool) (b : Q.B →₀ ℝ) {c : ℕ} (h : ¬ (1 ≤ c ∧ c ≤ m)) : vec Q m e (b, c) = -L Q e b := by unfold vec; rw [ite_eq_right h]
  refine ⟨w, fun x hx => ?_⟩
  rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · have hfix : grp Q w (L Q d (simpleRoot i)) = L Q d (simpleRoot i) :=
      fixL _ fun l hl => simple_ne Q fun he => (Finset.mem_filter.1 hl).2.2 (he ▸ hx)
    have e1 : ηs Q m d (simpleRoot i, 0) = -1 := by unfold ηs; rw [ite_eq_left (Or.inl rfl)]
    rw [H_zero, vend _ _ (by omega), vend _ _ (by omega), e1, map_neg, hfix, L_not, neg_one_smul]
  · have hfj : P1MK.Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
    rw [H_fst Q m hj h1]
    by_cases hc1 : c = 1
    · subst hc1
      have e1 : ηs Q m d (simpleRoot j, 1) = 1 := by unfold ηs; dsimp only; rw [ite_eq_right (by omega)]
      rw [vend _ _ (by omega), vmid _ _ ⟨le_rfl, hm⟩, e1, fixFst hj, L_not, neg_neg, one_smul]
    · by_cases hc2 : c = m + 1
      · subst hc2
        have e1 : ηs Q m d (simpleRoot j, m + 1) = 1 := by unfold ηs; dsimp only; rw [ite_eq_right (by omega)]
        rw [vmid _ _ (by omega), vend _ _ (by omega), e1, map_neg, fixFst hj, L_not, one_smul]
      · have e1 : ηs Q m d (simpleRoot j, c) = -1 := by unfold ηs; dsimp only; rw [ite_eq_left (Or.inr ⟨hfj, by omega, by omega⟩)]
        rw [vmid _ _ (by omega), vmid _ _ (by omega), e1, fixFst hj, L_not, neg_one_smul]
  · have e1 : ηs Q m d (b, c) = 1 := by
      unfold ηs
      dsimp only
      refine ite_eq_right fun h => ?_
      rcases h with h | h
      · omega
      · exact hf h.1
    rw [H_ord Q m hf h1, vmid _ _ ⟨h1, h2⟩, vmid _ _ ⟨h1, h2⟩, e1, one_smul, L_col, full hx h1]

/-- `n` half-steps on a face: labels, vectors, signs. -/
theorem Hl_face (hm : 1 ≤ m) (n : ℕ) : ∀ (d : Bool) (h : Finset ((Q.B →₀ ℝ) × ℕ)), Face Q m d h →
    Face Q m (fr d n) (h.image (Hl Q m n d)) ∧ ∃ Ξ : Q.G, ∀ x ∈ h, vec Q m (fr d n) (Hl Q m n d x) = sg' Q m n d x • grp Q Ξ (vec Q m d x) := by
  induction n with
  | zero =>
    intro d h hf
    have h1 : h.image (Hl Q m 0 d) = h := by
      conv_rhs => rw [← Finset.image_id (s := h)]
      rfl
    refine ⟨by rw [h1]; exact hf, 1, fun x _ => ?_⟩
    rw [U09b3Aux.one_apply]
    exact (one_smul _ _).symm
  | succ n ih =>
    intro d h hf
    obtain ⟨h1, Ξ, h2⟩ := ih (!d) _ ((face_H Q m hf.1).1 hf)
    obtain ⟨w, hw⟩ := turnS Q m hm hf
    refine ⟨?_, Ξ * w, fun x hx => ?_⟩
    · rw [Finset.image_image] at h1
      exact h1
    · have h3 := h2 _ (Finset.mem_image_of_mem (H Q m d) hx)
      change vec Q m (fr (!d) n) (Hl Q m n (!d) (H Q m d x)) = (sg' Q m n (!d) (H Q m d x) * ηs Q m d x) • grp Q (Ξ * w) (vec Q m d x)
      rw [h3, hw x hx, map_smul, smul_smul, grp_mul]

/-- Every face of the last frame comes from a face of the first frame. -/
theorem Hl_surj (n : ℕ) : ∀ (d : Bool) (g : Finset ((Q.B →₀ ℝ) × ℕ)), Face Q m (fr d n) g → ∃ h, Face Q m d h ∧ h.image (Hl Q m n d) = g := by
  induction n with
  | zero =>
    intro d g hg
    refine ⟨g, hg, ?_⟩
    conv_rhs => rw [← Finset.image_id (s := g)]
    rfl
  | succ n ih =>
    intro d g hg
    obtain ⟨g1, h1, h2⟩ := ih (!d) g hg
    refine ⟨g1.image (Hi Q m d), ?_, ?_⟩
    · have hl : ∀ y ∈ g1.image (Hi Q m d), Lab Q m d y := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact (Hi_spec Q m (h1.1 z hz)).1
      rw [face_H Q m hl, Finset.image_image]
      have : g1.image (H Q m d ∘ Hi Q m d) = g1 := by
        conv_rhs => rw [← Finset.image_id (s := g1)]
        exact Finset.image_congr fun z hz => (Hi_spec Q m (h1.1 z hz)).2
      rw [this]
      exact h1
    · rw [Finset.image_image, ← h2]
      refine Finset.image_congr fun z hz => ?_
      change Hl Q m n (!d) (H Q m d (Hi Q m d z)) = _
      rw [(Hi_spec Q m (h1.1 z hz)).2]

end Iter

section Bridge

open Classical

/-- The colouring `χ` seen in the frame `d` of `Q`: the second class of the frame is `K`. -/
structure Rl (Q : CoxFactor) (d : Bool) (χ : Bicolouring Q.cs) : Prop where
  col : ∀ i, Q.chi.colour i = d ↔ χ.colour i = false
  k : Q.chi.prod d = χ.prod false
  j : Q.chi.prod (!d) = χ.prod true

variable (Q : CoxFactor) (m : ℕ) {d : Bool} {χ : Bicolouring Q.cs} (hr : Rl Q d χ)

/-- The factor with the colouring `K`-first in the frame `true`. -/
noncomputable abbrev Qx (Q : CoxFactor) (χ : Bicolouring Q.cs) : CoxFactor := { Q with chi := P1MKB.swapC χ }

include hr in
theorem qx_col (i : Q.B) : (Qx Q χ).chi.colour i = true ↔ Q.chi.colour i = d := by
  rw [hr.col]
  change (!χ.colour i) = true ↔ _
  simp

include hr in
theorem qx_lab (x : (Q.B →₀ ℝ) × ℕ) : Lab (Qx Q χ) m true x ↔ Lab Q m d x := by
  have h1 := qx_col Q hr
  unfold Lab P1MK.Fst
  simp only [Ne, h1]
  rfl

include hr in
theorem qx_L (b : Q.B →₀ ℝ) : L (Qx Q χ) true b = L Q d b := by
  refine bf_ext Q fun i => ?_
  have h1 := L_pair (Qx Q χ) true i b
  have h2 := L_pair Q d i b
  have h3 := qx_col Q hr i
  rw [h2]
  refine h1.trans ?_
  simp only [h3]

include hr in
theorem qx_vec (x : (Q.B →₀ ℝ) × ℕ) : vec (Qx Q χ) m true x = vec Q m d x := by
  unfold vec
  rw [qx_L Q hr]

include hr in
theorem qx_E (a b : Q.B →₀ ℝ) : E (Qx Q χ) true a b = E Q d a b := by
  have h1 : (Qx Q χ).chi.prod true = Q.chi.prod d := (P1MKB.swapC_prod χ true).trans hr.k.symm
  unfold E
  rw [qx_L Q hr]
  have h2 : col (Qx Q χ) true (L Q d b) = col Q d (L Q d b) := by
    change CoxeterSystem.geometricRepresentation Q.cs ((Qx Q χ).chi.prod true) _ = CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod d) _
    rw [h1]
  rw [h2]
  rfl

include hr in
theorem qx_face (h : Finset ((Q.B →₀ ℝ) × ℕ)) : Face (Qx Q χ) m true h ↔ Face Q m d h := by
  unfold Face P1MK.Rel
  simp only [qx_lab Q m hr, qx_E Q hr]

/-- The point vertex of a pair. -/
noncomputable def cv (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : FUSS.FussVtx Q.B := ⟨(icode Q m v.1).1, (icode Q m v.1).2, v.2⟩

include hr in
theorem mem_cpfL_d (hm : 1 ≤ m) (t : Finset (FUSS.FussVtx Q.B)) :
    t ∈ P1OF.cpfL Q.cs χ m ↔ ∃ g z, Face Q m d g ∧ t = g.image fun y => cv Q m (y, grp Q z (vec Q m d y)) := by
  have h := mem_cpfL (Qx Q χ) (χ := χ) rfl hm t
  refine h.trans ?_
  constructor
  · rintro ⟨g, z, hg, rfl⟩
    refine ⟨g, z, (qx_face Q m hr g).1 hg, Finset.image_congr fun y _ => ?_⟩
    unfold vx cv
    dsimp only
    rw [qx_vec Q m hr]
    rfl
  · rintro ⟨g, z, hg, rfl⟩
    refine ⟨g, z, (qx_face Q m hr g).2 hg, Finset.image_congr fun y _ => ?_⟩
    unfold vx cv
    dsimp only
    rw [qx_vec Q m hr]
    rfl

variable {Q m}

theorem icode_pos {b : Q.B →₀ ℝ} {c : ℕ} (h : 1 ≤ c ∧ c ≤ m) : icode Q m (b, c) = (b, c) := by unfold icode; rw [ite_eq_left h]

theorem icode_end {b : Q.B →₀ ℝ} {c : ℕ} (h : ¬ (1 ≤ c ∧ c ≤ m)) : icode Q m (b, c) = (-b, 1) := by unfold icode; rw [ite_eq_right h]

theorem icode_inj_d {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (hy : Lab Q m d y) (h : icode Q m x = icode Q m y) : x = y := by
  obtain ⟨b, c⟩ := x
  obtain ⟨b', c'⟩ := y
  have p1 := lab_pos Q m hx
  have p2 := lab_pos Q m hy
  have q1 := lab_le Q m hx
  have q2 := lab_le Q m hy
  dsimp only at p1 p2 q1 q2
  by_cases h1 : 1 ≤ c ∧ c ≤ m <;> by_cases h2 : 1 ≤ c' ∧ c' ≤ m
  · rwa [icode_pos h1, icode_pos h2] at h
  · rw [icode_pos h1, icode_end h2] at h
    have h3 : b = -b' := congrArg Prod.fst h
    exact (not_both Q p2 (h3 ▸ p1)).elim
  · rw [icode_end h1, icode_pos h2] at h
    have h3 : -b = b' := congrArg Prod.fst h
    exact (not_both Q p1 (h3 ▸ p2)).elim
  · rw [icode_end h1, icode_end h2] at h
    have h3 : b = b' := neg_injective (congrArg Prod.fst h)
    subst h3
    -- the class of the simple root gives the end
    have key {c c' : ℕ} (hx : Lab Q m d (b, c)) (hy : Lab Q m d (b, c')) (h1 : c = 0) (h2 : c' = m + 1) : False := by
      rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, he⟩ | ⟨h, _⟩
      · dsimp only at h; omega
      · rcases hy with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, j, hj, he'⟩
        · dsimp only at h; omega
        · dsimp only at h; omega
        · exact hj (simple_inj Q (he'.symm.trans he) ▸ hi)
      · dsimp only at h; omega
    by_cases h3 : c = 0
    · by_cases h4 : c' = 0
      · rw [h3, h4]
      · exact (key hx hy h3 (by omega)).elim
    · by_cases h4 : c' = 0
      · exact (key hy hx h4 (by omega)).elim
      · rw [show c = c' by omega]

theorem npos {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (i : Q.B) : b ≠ -simpleRoot i := fun he => neg_not_pos Q i (he ▸ hb)

include hr in
theorem k_iff {i : Q.B} : Q.chi.colour i = d ↔ χ.colour i = false := hr.col i

include hr in
theorem j_iff {i : Q.B} : Q.chi.colour i ≠ d ↔ χ.colour i = true := by rw [Ne, hr.col]; simp

include hr in
theorem sn_ex {b : Q.B →₀ ℝ} : (∃ i, χ.colour i = false ∧ b = simpleRoot i) ↔ Sn Q d b := by
  unfold Sn
  simp only [hr.col]

include hr in
theorem fst_ex {b : Q.B →₀ ℝ} : (∃ i, χ.colour i = true ∧ b = simpleRoot i) ↔ P1MK.Fst Q d b := by
  unfold P1MK.Fst
  simp only [j_iff hr]

include hr in
theorem col_k (b : Q.B →₀ ℝ) : col Q d b = CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b := by rw [← hr.k]; rfl

include hr in
/-- `S` on the vertices of a frame. -/
theorem fuS_cv (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : R3EVEN.fuS χ m (cv Q m v) = cv Q m (SS Q m d v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    have b1 : ¬ ∃ i', χ.colour i' = false ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos hb i' h
    have b2 : ¬ ∃ i', χ.colour i' = true ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos hb i' h
    unfold cv R3EVEN.fuS
    dsimp only
    rw [icode_pos ⟨h1, h2⟩]
    dsimp only
    rw [ite_eq_right b1, ite_eq_right b2]
    by_cases hs : Sn Q d b
    · rw [ite_eq_left ((sn_ex hr).2 hs), SS_snd hs h2]
      dsimp only
      by_cases hc : c < m
      · rw [ite_eq_left hc, icode_pos (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hc, icode_end (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (fun h => hs ((sn_ex hr).1 h)), SS_ord hs h2]
      dsimp only
      rw [icode_pos (by omega), col_k hr]
  · dsimp only at h0 he
    subst h0 he
    have hs : Sn Q d (simpleRoot i) := ⟨i, hi, rfl⟩
    unfold cv R3EVEN.fuS
    dsimp only
    rw [icode_end (by omega), SS_snd hs (Nat.zero_le _)]
    dsimp only
    rw [ite_eq_left ⟨i, (k_iff hr).1 hi, rfl⟩, Nat.sub_zero, icode_pos (by omega), ite_eq_left (Or.inl rfl), neg_neg]
  · dsimp only at h0 he
    subst h0 he
    have b1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : Q.B →₀ ℝ) = -simpleRoot i' := fun ⟨i', h', h⟩ => by
      have h3 := simple_inj Q (neg_injective h)
      subst h3
      exact hj ((k_iff hr).2 h')
    unfold cv R3EVEN.fuS
    dsimp only
    rw [icode_end (by omega), SS_last]
    dsimp only
    rw [ite_eq_right b1, ite_eq_left ⟨j, (j_iff hr).1 hj, rfl⟩, icode_end (by omega)]

include hr in
/-- `R` on the vertices of a frame. -/
theorem fuR_cv (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : R3EVEN.fuR χ m (cv Q m v) = cv Q m (RR Q m d v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  have hcc (b : Q.B →₀ ℝ) : CoxeterSystem.geometricRepresentation Q.cs (χ.prod false * χ.prod true) b = col Q d (col Q (!d) b) := by
    rw [← hr.k, ← hr.j]
    exact grp_mul Q _ _ b
  have hneg (i : Q.B) : ¬ (-simpleRoot i : Q.B →₀ ℝ) ∈ positiveRoots Q.cs := neg_not_pos Q i
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    have hb' : b ∈ positiveRoots Q.cs := hb
    unfold cv R3EVEN.fuR
    dsimp only
    rw [icode_pos ⟨h1, h2⟩]
    dsimp only
    by_cases hc : c < m
    · rw [ite_eq_left ⟨hb', hc⟩, RR_mid _ _ _ h1 hc]
      dsimp only
      rw [icode_pos (by omega)]
    · obtain rfl : c = m := by omega
      rw [ite_eq_right (fun h => hc h.2)]
      have b1 : ¬ ∃ i', χ.colour i' = false ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos hb i' h
      by_cases hf : P1MK.Fst Q d b
      · rw [ite_eq_left (Or.inl ((fst_ex hr).2 hf)), RR_fst_m hf hm]
        dsimp only
        rw [icode_end (by omega)]
      · rw [ite_eq_right (fun h => h.elim (fun h => hf ((fst_ex hr).1 h)) b1), RR_ord_m hf hm, hcc]
        by_cases hs : Sn Q d (col Q (!d) b)
        · rw [ite_eq_left hs]
          dsimp only
          rw [icode_end (by omega)]
          obtain ⟨i, hi, he⟩ := hs
          rw [he, col_simple Q hi]
        · rw [ite_eq_right hs]
          dsimp only
          rw [icode_pos (by omega)]
  · dsimp only at h0 he
    subst h0 he
    unfold cv R3EVEN.fuR
    dsimp only
    rw [icode_end (by omega), RR_zero]
    dsimp only
    rw [ite_eq_right (fun h => hneg i h.1), ite_eq_left (Or.inr ⟨i, (k_iff hr).1 hi, rfl⟩), icode_pos (by omega), neg_neg]
  · dsimp only at h0 he
    subst h0 he
    have hf : P1MK.Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
    have b1 : ¬ ((∃ j', χ.colour j' = true ∧ (-simpleRoot j : Q.B →₀ ℝ) = simpleRoot j') ∨ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : Q.B →₀ ℝ) = -simpleRoot i') := by
      rintro (⟨j', _, h⟩ | ⟨i', h', h⟩)
      · exact neg_not_pos Q j (h ▸ simple_pos Q j')
      · have h3 := simple_inj Q (neg_injective h)
        subst h3
        exact hj ((k_iff hr).2 h')
    unfold cv R3EVEN.fuR
    dsimp only
    rw [icode_end (by omega), RR_fst_last hf]
    dsimp only
    rw [ite_eq_right (fun h => hneg j h.1), ite_eq_right b1, icode_pos (by omega), hcc, map_neg, col_simple Q (ne_iff.1 hj), neg_neg]

theorem RR_lab (hm : 1 ≤ m) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : Lab Q m d (RR Q m d v).1 := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    by_cases hc : c < m
    · rw [RR_mid _ _ _ h1 hc]
      exact Or.inl ⟨hb, by dsimp only; omega, by dsimp only; omega⟩
    · obtain rfl : c = m := by omega
      by_cases hf : P1MK.Fst Q d b
      · rw [RR_fst_m hf hm]
        exact Or.inr (Or.inr ⟨rfl, hf⟩)
      · rw [RR_ord_m hf hm]
        by_cases hs : Sn Q d (col Q (!d) b)
        · rw [ite_eq_left hs]
          exact Or.inr (Or.inl ⟨rfl, hs⟩)
        · rw [ite_eq_right hs]
          refine Or.inl ⟨?_, le_rfl, hm⟩
          exact col_pos Q (ord_pos Q hb hf) fun k hk he => hs ⟨k, hk, he⟩
  · dsimp only at h0 he
    subst h0 he
    rw [RR_zero]
    exact Or.inl ⟨simple_pos Q i, le_rfl, hm⟩
  · dsimp only at h0 he
    subst h0 he
    rw [RR_fst_last ⟨j, hj, rfl⟩]
    exact Or.inl ⟨col_pos Q (simple_pos Q j) fun k hk he => hj (simple_inj Q he ▸ hk), le_rfl, hm⟩

include hr in
/-- `T` on the vertices of a frame. -/
theorem fuT_cv (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : R3EVEN.fuT χ m (cv Q m v) = cv Q m (TT (m := m) d v) := by
  unfold R3EVEN.fuT TT
  rw [fuR_cv hr hm hv, fuS_cv hr hm (RR_lab hm hv)]

/-! ## The theorem for `T` -/

/-- The final form for a reflection given in a frame that is `n` half-steps before the frame of the complex. -/
theorem final_T (hm : 1 ≤ m) (hev : Even m) (n : ℕ) {χ : Bicolouring Q.cs} (hr : Rl Q (fr true n) χ) {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ}
    {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))} {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G}
    (hR : Rfl Q m τ c D) (hP : Pl Q m τ c D s ε dg)
    (hT : ∀ x, Lab Q m true x → ∀ p, TT (m := m) (fr true n) (hit Q m n true (x, p)) = hit Q m n true (τ x, ε x • p))
    {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) {w : Q.G}
    (hY : ∀ v ∈ R3EVEN.flat Q.M A, CoxeterSystem.geometricRepresentation Q.cs w v ∈ R3EVEN.flat Q.M A) :
    R3EVEN.PureShell (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) (Module.finrank ℝ (R3EVEN.eigY Q.cs A s w)) := by
  let κ (x : (Q.B →₀ ℝ) × ℕ) := icode Q m (Hl Q m n true x)
  let σ (x : (Q.B →₀ ℝ) × ℕ) := sg' Q m n true x
  have hK : K.Cd m κ σ := ⟨fun x y hx hy h => Hl_inj Q m n true x y hx hy (icode_inj_d (Hl_lab Q m n true x hx) (Hl_lab Q m n true y hy) h), fun x _ => sg'_sq Q m n true x⟩
  -- a placed face in the two frames
  have hpl (h : Finset ((Q.B →₀ ℝ) × ℕ)) (Ξ z : Q.G) (hΞ : ∀ x ∈ h, vec Q m (fr true n) (Hl Q m n true x) = sg' Q m n true x • grp Q Ξ (vec Q m true x)) :
      ((h.image (Hl Q m n true)).image fun y => cv Q m (y, grp Q z (vec Q m (fr true n) y))) = K.pc m κ σ h (z * Ξ) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply]
    unfold cv K.vx
    dsimp only
    rw [hΞ x hx, map_smul, grp_mul]
  have hX : K.Xpt m κ σ A (R3EVEN.cpfmY Q.cs χ m A) := by
    intro t
    unfold R3EVEN.cpfmY
    rw [Finset.mem_filter, mem_cpfL_d Q m hr hm]
    constructor
    · rintro ⟨⟨g, z, hg, rfl⟩, h2⟩
      obtain ⟨h, hh, rfl⟩ := Hl_surj Q m n true g hg
      obtain ⟨_, Ξ, hΞ⟩ := Hl_face Q m hm n true h hh
      rw [hpl h Ξ z hΞ] at h2 ⊢
      refine ⟨h, z * Ξ, hh, fun a ha => ?_, rfl⟩
      have h3 := (Fl Q A).smul_mem (σ a) (h2 _ (K.mem_pc.2 ⟨a, ha, rfl⟩))
      have h4 : σ a • σ a • grp Q (z * Ξ) (vec Q m true a) = grp Q (z * Ξ) (vec Q m true a) := by rw [smul_smul, hK.sq a (hh.1 a ha), one_smul]
      rwa [show (K.vx m κ σ (z * Ξ) a).pt = σ a • grp Q (z * Ξ) (vec Q m true a) from rfl, h4] at h3
    · rintro ⟨h, z, hh, h1, rfl⟩
      obtain ⟨hg, Ξ, hΞ⟩ := Hl_face Q m hm n true h hh
      have h5 := hpl h Ξ (z * Ξ⁻¹) hΞ
      rw [inv_mul_cancel_right] at h5
      refine ⟨⟨_, z * Ξ⁻¹, hg, h5.symm⟩, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := K.mem_pc.1 hv
      exact (Fl Q A).smul_mem _ (h1 a ha)
  have hG : K.Gpt m κ σ τ ε (R3EVEN.fuT χ m) := by
    intro x hx p
    have h1 := hit_eq Q m n true x p
    have h2 := hit_lab Q m n true (x, p) hx
    have h3 := fuT_cv hr hm h2
    rw [hT x hx p, h1, hit_eq] at h3
    exact h3
  have h := K.sheet_main hm hev hR hP hK hG hA hY hX
  have h1 := SHCM.unitProof_SHCM.{0, 0}.1 _ _ _ h.1 h.2
  exact ⟨h.1, h1.1, h1.2, h.2⟩

end Bridge

theorem r3_T : R3EVEN.R3_T := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm hev A hA w hY
  have hm2 : 2 ≤ m := by obtain ⟨t, rfl⟩ := hev; omega
  -- a factor and a number of half-steps such that the last frame is the frame of `χ`
  have main (Q : CoxFactor) (χ : Bicolouring Q.cs) (n : ℕ) (hn : hh Q = n + n ∨ hh Q + 1 = n + n) (hr : Rl Q (fr true n) χ) (A : Set (Q.B →₀ ℝ)) (hA : A ⊆ roots Q.cs) (w : Q.G)
      (hY : ∀ v ∈ R3EVEN.flat Q.M A, CoxeterSystem.geometricRepresentation Q.cs w v ∈ R3EVEN.flat Q.M A) :
      R3EVEN.PureShell (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) (Module.finrank ℝ (R3EVEN.eigY Q.cs A (-1) w)) := by
    rcases hn with hn | hn
    · have hE : ∀ a, fr a (hh Q) = a := fun a => by rw [hn, fr_add, fr_fr]
      refine final_T hm hev n hr (rfl_E Q m hE hm hev) (pl_E Q m hE hm hev) (fun x hx p => ?_) hA hY
      rw [T_even hm2 hn hx]
      congr 1
      -- `e S` on pairs
      have h1 : SS Q m true (x, p) = (tS Q m x, eS Q m x • p) := by
        have hs : ∀ b, Sn Q true b ↔ Snd Q b := fun b => Iff.rfl
        have hxl := lab_le Q m hx
        unfold SS tS eS
        dsimp only
        simp only [hs]
        by_cases h1 : x.2 = m + 1
        · simp [h1]
        · by_cases h2 : Snd Q x.1
          · by_cases h3 : x.2 = 0 ∨ x.2 = m
            · have h4 : ¬ (x.2 = m + 1 ∨ Snd Q x.1 ∧ x.2 ≠ 0 ∧ x.2 ≠ m) := by
                rintro (h | ⟨_, h, h'⟩)
                · exact h1 h
                · exact h3.elim h h'
              rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, ite_eq_right h4, neg_one_smul]
            · have h4 : x.2 = m + 1 ∨ Snd Q x.1 ∧ x.2 ≠ 0 ∧ x.2 ≠ m := Or.inr ⟨h2, fun h => h3 (Or.inl h), fun h => h3 (Or.inr h)⟩
              rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right h1, ite_eq_left h2, ite_eq_left h4, one_smul]
          · have h4 : ¬ (x.2 = m + 1 ∨ Snd Q x.1 ∧ x.2 ≠ 0 ∧ x.2 ≠ m) := fun h => h.elim h1 fun h => h2 h.1
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, neg_one_smul]
      rw [h1]
      unfold RO tE eL
      dsimp only
      rw [neg_smul]
    · have hO : ∀ a, fr (!a) (hh Q) = a := fun a => by
        have h : fr a (hh Q + 1) = a := by rw [hn, fr_add, fr_fr]
        exact h
      refine final_T hm hev n hr (rfl_O Q m hO hev) (pl_O Q m hO hev) (fun x hx p => ?_) hA hY
      rw [T_odd hm2 hn hx, SeH hO hx]
      unfold tO
      dsimp only
      rw [one_smul]
  -- the two colourings of one system have the same `h`
  let Q1 := CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  let Q2 := CoxFactor.mk B M W cs χ hirr
  have hh12 : hh Q1 = hh Q2 := by
    change orderOf ((P1MKB.swapC χ).prod true * (P1MKB.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [P1MKB.swapC_prod, P1MKB.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  obtain ⟨n, hn⟩ : ∃ n, hh Q1 = n + n ∨ hh Q1 + 1 = n + n := by
    rcases Nat.even_or_odd (hh Q1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, Or.inl ht⟩
    · exact ⟨t + 1, Or.inr (by omega)⟩
  cases hfr : fr true n
  · refine main Q2 χ n (by rwa [hh12] at hn) ?_ A hA w hY
    rw [hfr]
    exact ⟨fun i => Iff.rfl, rfl, rfl⟩
  · refine main Q1 χ n hn ?_ A hA w hY
    rw [hfr]
    refine ⟨fun i => ?_, P1MKB.swapC_prod χ true, P1MKB.swapC_prod χ false⟩
    change (!χ.colour i) = true ↔ _
    simp

end HXR3EVENAux

theorem R3EVEN.unitProof_R3EVEN : R3EVEN.UNIT_R3EVEN := ⟨HXR3EVENAux.r3_S, HXR3EVENAux.r3_T⟩
