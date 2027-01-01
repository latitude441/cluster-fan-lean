/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Msthm2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3RL

open F1 F16 L84F
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The inner product `(x, y)` of the paper: `(α_i, α_i) = 2` and `(α_i, α_j) = -2 cos (π / m_ij)`. It is twice the canonical form. -/
noncomputable def ip (M : CoxeterMatrix B) (x y : B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm M x y

/-- `i` is before `j` in the word `c`. -/
def Before (c : List B) (i j : B) : Prop := List.Sublist [i, j] c

/-- The nodes `i ≠ j` of the letters of `l` are pairwise not adjacent. -/
def NonAdj (M : CoxeterMatrix B) (l : List B) : Prop := ∀ i ∈ l, ∀ j ∈ l, i ≠ j → M i j = 2

/-- A label: a positive root or the negative of a simple root. -/
def IsLabel (cs : CoxeterSystem M W) (a : B →₀ ℝ) : Prop := a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i

/-- `α_O`, for the set `O` of the letters of `l`. -/
def alph (l : List B) : Set (B →₀ ℝ) := {a | ∃ i ∈ l, a = simpleRoot i}

variable [Fintype B]

/-- `E_c(x, y) = Σ_i x_i y_i + Σ (α_i, α_j) x_i y_j`, the second sum over the pairs with `i` before `j` in the word `c`. -/
noncomputable def EF (M : CoxeterMatrix B) (c : List B) (x y : B →₀ ℝ) : ℝ :=
  ∑ i, x i * y i + ∑ i, ∑ j, if Before c i j then ip M (simpleRoot i) (simpleRoot j) * x i * y j else 0

/-- `r` is the `c`-vector `r_c(a)` of the label `a`: the weight `ω_i` for `a = -α_i`, and the vector `ρ_c(a)` with
`(ρ_c(a), y) = -E_c(a, y)` for all `y`, for a positive root `a`. -/
def IsCVec (cs : CoxeterSystem M W) (c : List B) (a r : B →₀ ℝ) : Prop :=
  (∀ i, a = -simpleRoot i → ∀ j, ip M (simpleRoot j) r = if j = i then 1 else 0) ∧
    (a ∈ positiveRoots cs → ∀ y, ip M r y = -EF M c a y)

/-- The `c`-vector `r_c(a)` (it exists and it is unique). -/
noncomputable def cvec (cs : CoxeterSystem M W) (c : List B) (a : B →₀ ℝ) : B →₀ ℝ := Classical.epsilon (IsCVec cs c a)

/-- The labels `a` and `b` are `c`-compatible. (The paper uses it for `a ≠ b`.) -/
def Compat (cs : CoxeterSystem M W) (c : List B) (a b : B →₀ ℝ) : Prop :=
  (∃ i, a = -simpleRoot i ∧ b i = 0) ∨ (∃ i, b = -simpleRoot i ∧ a i = 0) ∨
    (a ∈ positiveRoots cs ∧ b ∈ positiveRoots cs ∧ 0 ≤ EF M c a b ∧ 0 ≤ EF M c b a)

/-- the pairs `(a, y)` of a label `a` and a point `y` of the orbit `W r_c(a)`. -/
def Vtx (cs : CoxeterSystem M W) (c : List B) : Set (CPFVtx B) :=
  {v | IsLabel cs v.root ∧ ∃ g : W, v.pt = gr cs g (cvec cs c v.root)}

/-- The set `[S, g]_c = {(a, g r_c(a)) : a ∈ S}`. -/
noncomputable def fc (cs : CoxeterSystem M W) (c : List B) (S : Finset (B →₀ ℝ)) (g : W) : Finset (CPFVtx B) :=
  S.image fun a => ⟨a, gr cs g (cvec cs c a)⟩

/-- the sets `[S, g]_c`, `S` a set of pairwise `c`-compatible labels in `D`, `g ∈ W`. -/
def cpfSet (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : Set (Finset (CPFVtx B)) :=
  {F | ∃ (S : Finset (B →₀ ℝ)) (g : W), (∀ a ∈ S, IsLabel cs a ∧ a ∈ D) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compat cs c a b) ∧ F = fc cs c S g}

/-- `x` precedes `y` at `c` (for different positive roots). -/
def Prec (M : CoxeterMatrix B) (c : List B) (x y : B →₀ ℝ) : Prop := EF M c x y < 0 ∨ 0 < EF M c y x

/-- An ideal at `c`: a set of positive roots that holds every positive root that precedes one of its elements. -/
def IsIdeal (cs : CoxeterSystem M W) (c : List B) (P : Set (B →₀ ℝ)) : Prop :=
  P ⊆ positiveRoots cs ∧ ∀ y ∈ P, ∀ x ∈ positiveRoots cs, x ≠ y → Prec M c x y → x ∈ P

/-- A filter at `c`: a set of positive roots that holds every positive root that one of its elements precedes. -/
def IsFilter (cs : CoxeterSystem M W) (c : List B) (Z : Set (B →₀ ℝ)) : Prop :=
  Z ⊆ positiveRoots cs ∧ ∀ x ∈ Z, ∀ y ∈ positiveRoots cs, x ≠ y → Prec M c x y → y ∈ Z

variable [Finite W]

theorem isLabel_finite (cs : CoxeterSystem M W) : {a | IsLabel cs a}.Finite :=
  (F26.Glue.positiveRoots_finite cs).union (Set.finite_range fun i : B => (-simpleRoot i : B →₀ ℝ)) |>.subset (by
    rintro a (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, rfl⟩)

theorem cpfSet_finite (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : (cpfSet cs c D).Finite := by
  haveI := Fintype.ofFinite W
  refine (((isLabel_finite cs).toFinset.powerset ×ˢ (Finset.univ : Finset W)).image fun p => fc cs c p.1 p.2).finite_toSet.subset ?_
  rintro F ⟨S, g, h1, _, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(S, g), Finset.mem_product.2 ⟨Finset.mem_powerset.2 fun a ha => (isLabel_finite cs).mem_toFinset.2 (h1 a ha).1, Finset.mem_univ _⟩, rfl⟩)

noncomputable def cpfD (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : Finset (Finset (CPFVtx B)) := (cpfSet_finite cs c D).toFinset

end Defs

section Bridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

theorem before_cons {s i j : B} {c : List B} : Before (s :: c) i j ↔ Before c i j ∨ (i = s ∧ j ∈ c) := by
  unfold Before
  rw [List.sublist_cons_iff]
  constructor
  · rintro (h | ⟨r, h1, h2⟩)
    · exact Or.inl h
    · rw [List.cons.injEq] at h1
      exact Or.inr ⟨h1.1, by rw [← h1.2] at h2; exact List.singleton_sublist.1 h2⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨[j], rfl, List.singleton_sublist.2 h⟩

theorem before_mem {i j : B} {c : List B} (h : Before c i j) : i ∈ c ∧ j ∈ c := ⟨h.subset (by simp), h.subset (by simp)⟩

theorem eu_eq : ∀ (c : List B), c.Nodup → ∀ (x : B →₀ ℝ) (j : B),
    eu M c x j = (if j ∈ c then x j else 0) + ∑ i, if Before c i j then cC M i j * x i else 0
  | [], _, x, j => by
    have : ∀ i, ¬ Before ([] : List B) i j := fun i h => by simpa using (before_mem h).1
    simp [eu, this]
  | s :: c, hn, x, j => by
    have hn' := List.nodup_cons.1 hn
    have ih := eu_eq c hn'.2 x j
    by_cases hj : j = s
    · subst hj
      have : ∀ i, ¬ Before (j :: c) i j := fun i h => by
        rcases before_cons.1 h with h | h
        · exact hn'.1 (before_mem h).2
        · exact hn'.1 h.2
      simp [eu, this]
    · have h1 : ∀ i, (if Before (s :: c) i j then cC M i j * x i else 0) =
          (if Before c i j then cC M i j * x i else 0) + if i = s then (if j ∈ c then cC M s j * x s else 0) else 0 := by
        intro i
        by_cases his : i = s
        · subst his
          have h2 : ¬ Before c i j := fun h => hn'.1 (before_mem h).1
          by_cases hjc : j ∈ c <;> simp [before_cons, h2, hjc]
        · simp [before_cons, his]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s]
      simp only [Finset.mem_univ, if_true]
      rw [show eu M (s :: c) x j = eu M c x j + (if j ∈ c then cC M s j * x s else 0) by simp [eu, hj], ih]
      simp [hj]; ring

theorem EF_eq {c : List B} (hc : IsCoxWord c) (x y : B →₀ ℝ) : EF M c x y = pr y (eu M c x) := by
  unfold EF pr
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eu_eq c hc.1, ite_eq_left (hc.2 j), mul_add, Finset.mul_sum]
  refine congrArg₂ _ (mul_comm _ _) (Finset.sum_congr rfl fun i _ => ?_)
  split
  · change cC M i j * _ * _ = _; ring
  · simp

theorem prec_iff {c : List B} (hc : IsCoxWord c) (x y : B →₀ ℝ) : Prec M c x y ↔ MSTHM2.Bef M c x y := by
  unfold Prec MSTHM2.Bef; rw [EF_eq hc, EF_eq hc]

theorem isLabel_iff {cs : CoxeterSystem M W} {c : List B} (hc : IsCoxWord c) {a : B →₀ ℝ} : IsLabel cs a ↔ IsLab cs c a := by
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl ⟨h, fun i hi => absurd (hc.2 i) hi⟩
    · exact Or.inr ⟨i, hc.2 i, h⟩
  · rintro (h | ⟨i, _, h⟩)
    · exact Or.inl h.1
    · exact Or.inr ⟨i, h⟩

theorem pos_not_nsr {cs : CoxeterSystem M W} {a : B →₀ ℝ} (h : a ∈ positiveRoots cs) (i : B) : a ≠ -simpleRoot i := fun e => not_neg_of_pos h ⟨i, e⟩

theorem compat_iff {cs : CoxeterSystem M W} {c : List B} (hc : IsCoxWord c) {a b : B →₀ ℝ} (ha : IsLabel cs a) (hb : IsLabel cs b) (hab : a ≠ b) :
    Compat cs c a b ↔ Cmp M c a b := by
  constructor
  · rintro (⟨i, rfl, h⟩ | ⟨i, rfl, h⟩ | ⟨h1, h2, h3, h4⟩)
    · refine ⟨fun j hj => by rw [← nsr_inj hj]; exact h, fun j hj => ?_, fun h' => absurd ⟨i, rfl⟩ h'⟩
      subst hj
      rw [nsr_apply, ite_eq_right fun e => hab (by rw [e])]
    · refine ⟨fun j hj => ?_, fun j hj => by rw [← nsr_inj hj]; exact h, fun _ h' => absurd ⟨i, rfl⟩ h'⟩
      subst hj
      rw [nsr_apply, ite_eq_right fun e => hab (by rw [e])]
    · refine ⟨fun j hj => absurd hj (pos_not_nsr h1 j), fun j hj => absurd hj (pos_not_nsr h2 j), fun _ _ => ?_⟩
      rw [EF_eq hc] at h3 h4; exact ⟨h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    rcases ha with ha | ⟨i, rfl⟩
    · rcases hb with hb | ⟨i, rfl⟩
      · have := h3 (not_neg_of_pos ha) (not_neg_of_pos hb)
        exact Or.inr (Or.inr ⟨ha, hb, by rw [EF_eq hc]; exact this.1, by rw [EF_eq hc]; exact this.2⟩)
      · exact Or.inr (Or.inl ⟨i, rfl, h2 i rfl⟩)
    · exact Or.inl ⟨i, rfl, h1 i rfl⟩

variable [Finite W]

theorem ip_symm (x y : B →₀ ℝ) : ip M x y = ip M y x := by
  unfold ip; rw [F16.Glue.geometricForm_comm]

theorem isCVec_ray {cs : CoxeterSystem M W} {c : List B} (hc : IsCoxWord c) {a : B →₀ ℝ} (ha : IsLabel cs a) : IsCVec cs c a (ray cs c a) := by
  refine ⟨fun i hi j => ?_, fun h y => ?_⟩
  · subst hi; exact ray_neg cs c i j
  · rw [ip_symm]
    have h1 := form_ray cs c y a
    unfold ip; rw [h1, EF_eq hc]
    unfold pr
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mu_not_neg c (not_neg_of_pos h)]; ring

theorem isCVec_unique {cs : CoxeterSystem M W} {c : List B} {a r r' : B →₀ ℝ} (ha : IsLabel cs a) (h : IsCVec cs c a r) (h' : IsCVec cs c a r') : r = r' := by
  refine crd_injective cs fun j => ?_
  change ip M (simpleRoot j) r = ip M (simpleRoot j) r'
  rcases ha with ha | ⟨i, rfl⟩
  · rw [ip_symm, h.2 ha, ip_symm, h'.2 ha]
  · rw [h.1 i rfl, h'.1 i rfl]

theorem cvec_eq {cs : CoxeterSystem M W} {c : List B} (hc : IsCoxWord c) {a : B →₀ ℝ} (ha : IsLabel cs a) : cvec cs c a = ray cs c a :=
  isCVec_unique ha (Classical.epsilon_spec ⟨_, isCVec_ray hc ha⟩) (isCVec_ray hc ha)

theorem pj_full (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) (x : B →₀ ℝ) : MSL.pj cs c x = x :=
  MSL.pj_self cs fun j hj => absurd (hc.2 j) hj

theorem mem_cpfD {cs : CoxeterSystem M W} {c : List B} {D : Set (B →₀ ℝ)} {F : Finset (CPFVtx B)} : F ∈ cpfD cs c D ↔ F ∈ cpfSet cs c D :=
  (cpfSet_finite cs c D).mem_toFinset

theorem cpfD_eq (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) (D : Set (B →₀ ℝ)) : cpfD cs c D = MSL.Kc cs c D := by
  ext F
  rw [mem_cpfD, MSL.mem_Kc]
  have key : ∀ (S : Finset (B →₀ ℝ)) (g : W), (∀ a ∈ S, IsLabel cs a) → fc cs c S g = S.image (MSL.vx cs c g) := fun S g hS =>
    Finset.image_congr fun a ha => by simp only [MSL.vx, pj_full cs hc, cvec_eq hc (hS a ha)]
  constructor
  · rintro ⟨S, g, h1, h2, rfl⟩
    exact ⟨S, g, ⟨fun a ha => (isLabel_iff hc).1 (h1 a ha).1, fun a ha b hb hab => (compat_iff hc (h1 a ha).1 (h1 b hb).1 hab).1 (h2 a ha b hb hab)⟩,
      fun a ha => (h1 a ha).2, fun i hi => absurd (hc.2 i) hi, key S g fun a ha => (h1 a ha).1⟩
  · rintro ⟨S, g, h1, h2, _, rfl⟩
    have hl : ∀ a ∈ S, IsLabel cs a := fun a ha => (isLabel_iff hc).2 (h1.1 a ha)
    exact ⟨S, g, fun a ha => ⟨hl a ha, h2 a ha⟩, fun a ha b hb hab => (compat_iff hc (hl a ha) (hl b hb) hab).2 (h1.2 a ha b hb hab), (key S g hl).symm⟩

end Bridge

end P3RL

namespace P3RL

open F1 F16 L84F
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Stmt

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The label `a⁺`: `a` itself if `a = -α_i` with `i ∉ O`, and `s_O a` for every other label. `O` is the set of the letters of `l`. -/
noncomputable def aplus (cs : CoxeterSystem M W) (l : List B) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, i ∉ l ∧ a = -simpleRoot i then a else gr cs (cs.wordProd l) a

/-- The map `ϑ_O`: `(-α_i, y) ↦ (α_i, -y)` for `i ∈ O`, and `(a, y) ↦ (a⁺, y)` for every other label `a`. -/
noncomputable def vth (cs : CoxeterSystem M W) (l : List B) (v : CPFVtx B) : CPFVtx B :=
  if ∃ i ∈ l, v.root = -simpleRoot i then ⟨-v.root, -v.pt⟩ else ⟨aplus cs l v.root, v.pt⟩

end Stmt

/-- **Lemma 9.9 (rotation of first letters).** `l` lists the set `O` once, `s_O` is `cs.wordProd l`, `c` and `c'` are words, and `c'` is a word of `c⁺ = s_O c s_O`. -/
def UNIT_P3RL : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), IsCoxWord c →
    (∀ a, IsLabel cs a → ∃! r, IsCVec cs c a r) ∧
    ∀ l : List B, l.Nodup → NonAdj M l →
      (∀ r, IsCoxWord (l ++ r) → cs.wordProd (l ++ r) = cs.wordProd c →
        IsCoxWord (r ++ l) ∧ cs.wordProd (r ++ l) = cs.wordProd l * cs.wordProd c * cs.wordProd l) ∧
      ((∃ r, IsCoxWord (l ++ r) ∧ cs.wordProd (l ++ r) = cs.wordProd c) →
        ∀ c' : List B, IsCoxWord c' → cs.wordProd c' = cs.wordProd l * cs.wordProd c * cs.wordProd l →
          (Set.BijOn (aplus cs l) {a | IsLabel cs a} {a | IsLabel cs a} ∧
            ∀ a b, IsLabel cs a → IsLabel cs b → a ≠ b → (Compat cs c a b ↔ Compat cs c' (aplus cs l a) (aplus cs l b))) ∧
          (Set.BijOn (vth cs l) (Vtx cs c) (Vtx cs c') ∧
            (∀ F : Finset (CPFVtx B), (∀ v ∈ F, v ∈ Vtx cs c) → (F ∈ cpfD cs c Set.univ ↔ F.image (vth cs l) ∈ cpfD cs c' Set.univ)) ∧
            ∀ (u : W) (v : CPFVtx B), vth cs l (act cs u v) = act cs u (vth cs l v)) ∧
          (∀ x ∈ positiveRoots cs, ∀ y ∈ positiveRoots cs, x ≠ y → x ∉ alph l → y ∉ alph l →
            (Prec M c x y ↔ Prec M c' (gr cs (cs.wordProd l) x) (gr cs (cs.wordProd l) y))) ∧
          ∀ i ∈ l, ∀ x ∈ positiveRoots cs, x ≠ simpleRoot i → ¬ Prec M c x (simpleRoot i) ∧ ¬ Prec M c' (simpleRoot i) x)

section Words

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem simple_comm (cs : CoxeterSystem M W) {i j : B} (h : M i j = 2) : Commute (cs.simple i) (cs.simple j) := by
  have h1 := cs.simple_mul_simple_pow i j
  rw [h, pow_two] at h1
  have h2 := eq_inv_of_mul_eq_one_left h1
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
  exact h2

theorem simple_comm_word (cs : CoxeterSystem M W) {i : B} : ∀ {l : List B}, (∀ j ∈ l, M i j = 2) → Commute (cs.simple i) (cs.wordProd l)
  | [], _ => by rw [cs.wordProd_nil]; exact Commute.one_right _
  | j :: l, h => by
    rw [cs.wordProd_cons]
    exact (simple_comm cs (h j List.mem_cons_self)).mul_right (simple_comm_word cs fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem NonAdj.tail {s : B} {l : List B} (h : NonAdj M (s :: l)) : NonAdj M l := fun i hi j hj => h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)

theorem NonAdj.head {s : B} {l : List B} (hn : (s :: l).Nodup) (h : NonAdj M (s :: l)) : ∀ j ∈ l, M s j = 2 := fun j hj =>
  h s List.mem_cons_self j (List.mem_cons_of_mem _ hj) fun e => (List.nodup_cons.1 hn).1 (e ▸ hj)

theorem NonAdj.comm {l : List B} (h : NonAdj M l) : MSL.Comm M l := fun i hi j hj hij => cC_two (h i hi j hj hij)

/-- `s_O` is an involution. -/
theorem sO_sq (cs : CoxeterSystem M W) : ∀ {l : List B}, l.Nodup → NonAdj M l → cs.wordProd l * cs.wordProd l = 1
  | [], _, _ => by rw [cs.wordProd_nil, one_mul]
  | s :: l, hn, h => by
    have h1 := simple_comm_word cs (h.head hn)
    rw [cs.wordProd_cons, mul_assoc, ← mul_assoc (cs.wordProd l), ← h1.eq, mul_assoc, sO_sq cs (List.nodup_cons.1 hn).2 h.tail, mul_one, cs.simple_mul_simple_self]

theorem sO_rev (cs : CoxeterSystem M W) {l : List B} (hn : l.Nodup) (h : NonAdj M l) : cs.wordProd l.reverse = cs.wordProd l := by
  rw [cs.wordProd_reverse]; exact inv_eq_of_mul_eq_one_left (sO_sq cs hn h)

theorem cox_perm {c d : List B} (h : c.Perm d) (hc : IsCoxWord c) : IsCoxWord d := ⟨h.nodup_iff.1 hc.1, fun i => h.mem_iff.1 (hc.2 i)⟩

theorem rot_word (cs : CoxeterSystem M W) {c l r : List B} (hn : l.Nodup) (h : NonAdj M l) (hc : IsCoxWord (l ++ r)) (hp : cs.wordProd (l ++ r) = cs.wordProd c) :
    IsCoxWord (r ++ l) ∧ cs.wordProd (r ++ l) = cs.wordProd l * cs.wordProd c * cs.wordProd l := by
  refine ⟨cox_perm List.perm_append_comm hc, ?_⟩
  rw [← hp, cs.wordProd_append, cs.wordProd_append, ← mul_assoc, sO_sq cs hn h, one_mul]

variable [Fintype B]

theorem gr_block (cs : CoxeterSystem M W) : ∀ {l : List B}, l.Nodup → NonAdj M l → ∀ x,
    gr cs (cs.wordProd l) x = x - ∑ i ∈ l.toFinset, crd M x i • (simpleRoot i : B →₀ ℝ)
  | [], _, _, x => by rw [cs.wordProd_nil, gr_one]; simp
  | s :: l, hn, h, x => by
    have hn' := List.nodup_cons.1 hn
    rw [cs.wordProd_cons, gr_mul, gr_block cs hn'.2 h.tail, gr_simple, List.toFinset_cons, Finset.sum_insert (by simpa using hn'.1)]
    have h1 : crd M (x - ∑ i ∈ l.toFinset, crd M x i • (simpleRoot i : B →₀ ℝ)) s = crd M x s := by
      rw [crd_sub]
      have : crd M (∑ i ∈ l.toFinset, crd M x i • (simpleRoot i : B →₀ ℝ)) s = 0 := by
        unfold crd; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have h2 := cC_two (h.head hn i (List.mem_toFinset.1 hi))
        unfold cC at h2
        have h3 := crd_smul (M := M) (crd M x i) (simpleRoot i) s
        rw [h2, mul_zero] at h3; exact h3
      rw [this, sub_zero]
    rw [h1]; abel

/-- The form of a Coxeter element depends only on the element. -/
theorem EF_elt [Finite W] (cs : CoxeterSystem M W) {c d : List B} (hc : IsCoxWord c) (hd : IsCoxWord d) (h : cs.wordProd c = cs.wordProd d) :
    EF M c = EF M d := by
  funext x y
  rw [EF_eq hc, EF_eq hd, show eu M c x = eu M d x from funext fun j => MSL.eu_elt cs hc hd h x j]

theorem cvec_congr {cs : CoxeterSystem M W} {c d : List B} (h : EF M c = EF M d) : cvec cs c = cvec cs d := by
  funext a; unfold cvec IsCVec; rw [h]

theorem compat_congr {cs : CoxeterSystem M W} {c d : List B} (h : EF M c = EF M d) : Compat cs c = Compat cs d := by
  funext a b; unfold Compat; rw [h]

theorem prec_congr {c d : List B} (h : EF M c = EF M d) : Prec M c = Prec M d := by
  funext a b; unfold Prec; rw [h]

theorem vtx_congr {cs : CoxeterSystem M W} {c d : List B} (h : EF M c = EF M d) : Vtx cs c = Vtx cs d := by
  unfold Vtx; rw [cvec_congr h]

theorem cpfD_congr [Finite W] {cs : CoxeterSystem M W} {c d : List B} (h : EF M c = EF M d) (D : Set (B →₀ ℝ)) : cpfD cs c D = cpfD cs d D := by
  ext F; rw [mem_cpfD, mem_cpfD]; unfold cpfSet fc; rw [cvec_congr h, compat_congr h]

theorem ideal_congr {cs : CoxeterSystem M W} {c d : List B} (h : EF M c = EF M d) : IsIdeal cs c = IsIdeal cs d := by
  funext P; unfold IsIdeal; rw [prec_congr h]

theorem filter_congr' {cs : CoxeterSystem M W} {c d : List B} (h : EF M c = EF M d) : IsFilter cs c = IsFilter cs d := by
  funext P; unfold IsFilter; rw [prec_congr h]

end Words

section Rot

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

/-- The form at the rotated word. -/
theorem pr_iter (cs : CoxeterSystem M W) : ∀ (l r : List B), IsCoxWord (l ++ r) → ∀ x y : B →₀ ℝ,
    pr (gr cs (cs.wordProd l.reverse) y) (eu M (r ++ l) (gr cs (cs.wordProd l.reverse) x)) = pr y (eu M (l ++ r) x)
  | [], r, _, x, y => by simp [cs.wordProd_nil, gr_one]
  | s :: l, r, hc, x, y => by
    have hc' : IsCoxWord (l ++ (r ++ [s])) := cox_perm (by rw [← List.append_assoc]; exact (List.perm_append_singleton s (l ++ r)).symm) hc
    have ih := pr_iter cs l (r ++ [s]) hc' (gr cs (cs.simple s) x) (gr cs (cs.simple s) y)
    have h1 : ∀ z, gr cs (cs.wordProd (s :: l).reverse) z = gr cs (cs.wordProd l.reverse) (gr cs (cs.simple s) z) := fun z => by
      rw [List.reverse_cons, cs.wordProd_append, cs.wordProd_singleton, gr_mul]
    rw [h1, h1, show r ++ s :: l = r ++ [s] ++ l by simp, ih, ← List.append_assoc]
    exact pr_eu_move cs hc.1 (fun i hi => absurd (hc.2 i) hi) fun i hi => absurd (hc.2 i) hi

theorem EF_rot [Finite W] (cs : CoxeterSystem M W) {l r : List B} (hn : l.Nodup) (h : NonAdj M l) (hc : IsCoxWord (l ++ r)) (x y : B →₀ ℝ) :
    EF M (r ++ l) (gr cs (cs.wordProd l) x) (gr cs (cs.wordProd l) y) = EF M (l ++ r) x y := by
  rw [EF_eq (cox_perm List.perm_append_comm hc), EF_eq hc, ← pr_iter cs l r hc, sO_rev cs hn h]

variable [Finite W]

theorem aplus_eq (cs : CoxeterSystem M W) {l d : List B} (hn : l.Nodup) (h : NonAdj M l) (hld : ∀ i ∈ l, i ∈ d) {a : B →₀ ℝ} (ha : IsLab cs d a) :
    aplus cs l a = mvs cs l a := by
  unfold aplus
  split
  · next h1 => obtain ⟨i, hi, rfl⟩ := h1; exact (MSL.mvs_neg_off cs hi).symm
  · next h1 =>
    rw [gr_block cs hn h, MSL.mvs_form cs l hn h.comm hld a ha fun i hi => by by_contra hh; exact h1 ⟨i, hh, hi⟩]

theorem vth_root (cs : CoxeterSystem M W) {l d : List B} (hn : l.Nodup) (h : NonAdj M l) (hld : ∀ i ∈ l, i ∈ d) {v : CPFVtx B} (ha : IsLab cs d v.root) :
    (vth cs l v).root = mvs cs l v.root := by
  unfold vth
  split
  · next h1 => obtain ⟨i, hi, e⟩ := h1; change -v.root = _; rw [e, MSL.mvs_neg_on cs hn h.comm hi, neg_neg]
  · exact aplus_eq cs hn h hld ha

theorem vth_eq (cs : CoxeterSystem M W) {l d : List B} (hn : l.Nodup) (h : NonAdj M l) (hld : ∀ i ∈ l, i ∈ d) {v : CPFVtx B} (ha : IsLab cs d v.root) :
    vth cs l v = MSL.pss cs l v := by
  have h1 := vth_root cs hn h hld ha
  obtain ⟨h2, h3, h4⟩ := MSL.pss_form cs l hn hld v ha
  have h5 : (vth cs l v).pt = (MSL.pss cs l v).pt := by
    unfold vth
    split
    · next hh => rw [h3 hh]
    · next hh => rw [h4 hh]
  rw [← h2] at h1
  cases hv : vth cs l v; cases hw : MSL.pss cs l v
  rw [hv, hw] at h1 h5; simp only at h1 h5; rw [h1, h5]

theorem face_vtx {cs : CoxeterSystem M W} {c : List B} {D : Set (B →₀ ℝ)} {F : Finset (CPFVtx B)} (hF : F ∈ cpfD cs c D) {v : CPFVtx B} (hv : v ∈ F) : v ∈ Vtx cs c := by
  obtain ⟨S, g, h1, _, rfl⟩ := mem_cpfD.1 hF
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨(h1 a ha).1, g, rfl⟩

theorem vtx_face {cs : CoxeterSystem M W} {c : List B} {v : CPFVtx B} (hv : v ∈ Vtx cs c) : ({v} : Finset (CPFVtx B)) ∈ cpfD cs c Set.univ := by
  obtain ⟨h1, g, h2⟩ := hv
  refine mem_cpfD.2 ⟨{v.root}, g, fun a ha => ⟨by rw [Finset.mem_singleton.1 ha]; exact h1, trivial⟩, fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab, ?_⟩
  unfold fc; rw [Finset.image_singleton, ← h2]

theorem mvs_bij (cs : CoxeterSystem M W) {l d : List B} (hld : ∀ i ∈ l, i ∈ d) : Set.BijOn (mvs cs l) {a | IsLab cs d a} {a | IsLab cs d a} :=
  ((MSL.lab_finite cs d).injOn_iff_bijOn_of_mapsTo fun x hx => mvs_lab cs l hld x hx).1 fun x hx y hy h => mvs_inj cs l hld x y hx hy h

theorem cmp_moves (cs : CoxeterSystem M W) : ∀ (l r : List B), (l ++ r).Nodup → ∀ a b, IsLab cs (l ++ r) a → IsLab cs (l ++ r) b → a ≠ b →
    (Cmp M (l ++ r) a b ↔ Cmp M (r ++ l) (mvs cs l a) (mvs cs l b))
  | [], r, _, a, b, _, _, _ => by simp [mvs]
  | s :: l, r, hn, a, b, ha, hb, hab => by
    have e : ∀ i, i ∈ l ++ (r ++ [s]) ↔ i ∈ s :: (l ++ r) := fun i => by simp; tauto
    have hs : s ∈ s :: (l ++ r) := List.mem_cons_self
    have ha' := (lab_mem_congr e).2 (mv_lab cs hs ha)
    have hb' := (lab_mem_congr e).2 (mv_lab cs hs hb)
    have hn' : (l ++ (r ++ [s])).Nodup := by
      rw [← List.append_assoc]; exact (List.perm_append_singleton s (l ++ r)).nodup_iff.2 hn
    have h1 := cmp_moves cs l (r ++ [s]) hn' (mv cs s a) (mv cs s b) ha' hb' fun h => hab (mv_injOn cs s ha hb h)
    rw [show r ++ s :: l = r ++ [s] ++ l by simp]
    refine (cmp_move cs hn ha hb hab).trans ?_
    rw [← List.append_assoc] at h1; exact h1

end Rot

theorem unitProof_P3RL : UNIT_P3RL := by
  intro B W _ M _ _ cs c hc
  refine ⟨fun a ha => ⟨_, isCVec_ray hc ha, fun r hr => isCVec_unique ha hr (isCVec_ray hc ha)⟩, fun l hl hO => ⟨fun r h1 h2 => rot_word cs hl hO h1 h2, ?_⟩⟩
  rintro ⟨r, hr, hrc⟩ c' hc' hcc'
  obtain ⟨hr', hrc'⟩ := rot_word cs hl hO hr hrc
  have e : EF M c = EF M (l ++ r) := EF_elt cs hc hr hrc.symm
  have e' : EF M c' = EF M (r ++ l) := EF_elt cs hc' hr' (hcc'.trans hrc'.symm)
  rw [compat_congr e, compat_congr e', vtx_congr e, vtx_congr e', cpfD_congr e, cpfD_congr e', prec_congr e, prec_congr e']
  have hld : ∀ i ∈ l, i ∈ l ++ r := fun i hi => List.mem_append_left _ hi
  have hlab : ∀ a, IsLabel cs a ↔ IsLab cs (l ++ r) a := fun a => isLabel_iff hr
  have hap : ∀ a, IsLabel cs a → aplus cs l a = mvs cs l a := fun a ha => aplus_eq cs hl hO hld ((hlab a).1 ha)
  have hset : {a | IsLabel cs a} = {a | IsLab cs (l ++ r) a} := Set.ext hlab
  have hbij : Set.BijOn (aplus cs l) {a | IsLabel cs a} {a | IsLabel cs a} := by
    have h1 := mvs_bij cs hld
    rw [← hset] at h1
    exact h1.congr fun a ha => (hap a ha).symm
  refine ⟨⟨hbij, fun a b ha hb hab => ?_⟩, ?_, ?_, ?_⟩
  · rw [compat_iff hr ha hb hab, compat_iff hr' (hbij.mapsTo ha) (hbij.mapsTo hb) fun h => hab (hbij.injOn ha hb h), hap a ha, hap b hb]
    exact cmp_moves cs l r hr.1 a b ((hlab a).1 ha) ((hlab b).1 hb) hab
  · -- the isomorphism
    have hroot : ∀ v ∈ Vtx cs (l ++ r), IsLab cs (l ++ r) v.root := fun v hv => (hlab _).1 hv.1
    have hinj : Set.InjOn (vth cs l) (Vtx cs (l ++ r)) := by
      intro u hu v hv h
      have h1 : u.root = v.root := mvs_inj cs l hld _ _ (hroot u hu) (hroot v hv) (by
        rw [← vth_root cs hl hO hld (hroot u hu), ← vth_root cs hl hO hld (hroot v hv), h])
      have h2 : u.pt = v.pt := by
        have h3 := congrArg CPFVtx.pt h
        unfold vth at h3
        rw [h1] at h3
        by_cases hh : ∃ i ∈ l, v.root = -simpleRoot i
        · rw [ite_eq_left hh, ite_eq_left hh] at h3; exact neg_injective h3
        · rw [ite_eq_right hh, ite_eq_right hh] at h3; exact h3
      cases u; cases v; simp only at h1 h2; rw [h1, h2]
    have himg : (cpfD cs (l ++ r) Set.univ).image (Finset.image (vth cs l)) = cpfD cs (r ++ l) Set.univ := by
      rw [cpfD_eq cs hr', cpfD_eq cs hr]
      have h1 := MSL.Kc_moves cs l r hr.1 {a | IsLab cs (l ++ r) a} fun a ha => ha
      rw [MSL.Kc_labels cs (D' := Set.univ) fun a ha => ⟨fun _ => trivial, fun _ => ha⟩,
        MSL.Kc_labels cs (c := r ++ l) (D' := Set.univ) fun a ha => ⟨fun _ => trivial, fun _ => (mvs_bij cs hld).surjOn ((lab_mem_congr fun i => by simp [or_comm]).1 ha)⟩] at h1
      rw [← h1]
      refine Finset.image_congr fun F hF => Finset.image_congr fun v hv => vth_eq cs hl hO hld ?_
      exact hroot v (face_vtx (by rw [cpfD_eq cs hr]; exact hF) hv)
    refine ⟨⟨fun v hv => ?_, hinj, fun v hv => ?_⟩, fun F hF => ⟨fun h => by rw [← himg]; exact Finset.mem_image_of_mem _ h, fun h => ?_⟩, fun u v => ?_⟩
    · have h1 := Finset.mem_image_of_mem (Finset.image (vth cs l)) (vtx_face hv)
      rw [himg, Finset.image_singleton] at h1
      exact face_vtx h1 (Finset.mem_singleton_self _)
    · have h1 := vtx_face hv
      rw [← himg] at h1
      obtain ⟨F, hF, h2⟩ := Finset.mem_image.1 h1
      obtain ⟨u, hu, h3⟩ := Finset.mem_image.1 (h2 ▸ Finset.mem_singleton_self v)
      exact ⟨u, face_vtx hF hu, h3⟩
    · rw [← himg] at h
      obtain ⟨G, hG, h2⟩ := Finset.mem_image.1 h
      have h3 : (G : Set (CPFVtx B)) = F := (hinj.image_eq_image_iff (fun v hv => face_vtx hG hv) fun v hv => hF v hv).1 (by rw [← Finset.coe_image, h2, Finset.coe_image])
      rw [← Finset.coe_injective h3]; exact hG
    · unfold vth act
      by_cases hh : ∃ i ∈ l, v.root = -simpleRoot i
      · rw [ite_eq_left hh, ite_eq_left hh]; simp only [map_neg]
      · rw [ite_eq_right hh, ite_eq_right hh]
  · intro x _ y _ _ _ _
    unfold Prec; rw [EF_rot cs hl hO hr, EF_rot cs hl hO hr]
  · intro i hi x hx hxi
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hi
    have hM : ∀ j ∈ l1 ++ l2, M i j = 2 := fun j hj => hO i hi j (by
      rcases List.mem_append.1 hj with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)) (by
        rintro rfl
        exact (List.nodup_middle.1 hl).notMem hj)
    have c1 := simple_comm_word cs fun j hj => hM j (List.mem_append_left _ hj)
    have c2 := simple_comm_word cs fun j hj => hM j (List.mem_append_right _ hj)
    have p1 : ((l1 ++ i :: l2) ++ r).Perm (i :: (l1 ++ l2 ++ r)) := List.perm_middle.append_right r
    have p2 : (r ++ (l1 ++ i :: l2)).Perm ((r ++ (l1 ++ l2)) ++ [i]) := (List.Perm.append_left r List.perm_middle).trans
      (List.perm_middle.trans (List.perm_append_singleton i _).symm)
    have k1 := cox_perm p1 hr
    have k2 := cox_perm p2 hr'
    have e1 := EF_elt cs hr k1 (by
      simp only [cs.wordProd_append, cs.wordProd_cons, ← mul_assoc]; rw [c1.eq])
    have e2 := EF_elt cs hr' k2 (by
      simp only [cs.wordProd_append, cs.wordProd_cons, cs.wordProd_nil, mul_one, mul_assoc]; rw [c2.eq])
    rw [prec_congr e1, prec_congr e2, prec_iff k1, prec_iff k2]
    exact ⟨MSL.not_bef_head cs k1.1 ⟨hx, fun j hj => absurd (k1.2 j) hj⟩ hxi,
      MSL.not_bef_last cs ((List.perm_append_singleton i _).nodup_iff.1 k2.1) ⟨hx, fun j hj => absurd (k2.2 j) hj⟩ hxi⟩

end P3RL
