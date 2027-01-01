/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22

namespace Model

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Colour

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `c_b = t_true` and `c_w = t_false` for the colouring `χ.colour`: the `noncommProd` of
a colour class (`Bicolouring.prod`) is the product of the simple reflections along `Finset.toList` of the class
(`tElt`; e.g. `Finset.noncommProd` via `Multiset.noncommProd_coe` and `Finset.coe_toList`, or
`Glue.wordProd_eq_tElt` with `Glue.hc_of χ`). -/
theorem prod_eq_tElt [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = tElt cs χ.colour b := by

  classical
  rw [Glue.prod_eq_noncommProd]
  exact (Finset.noncommProd_congr (Finset.toList_toFinset _).symm (fun _ _ => rfl) _).trans
    (Finset.noncommProd_toFinset _ _ _ (Finset.nodup_toList _))

/-- the formula (C) for `c_b`: -/
theorem prod_apply_coord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (j : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v j =
      if χ.colour j = b then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  rw [prod_eq_tElt]
  exact Glue.tElt_apply cs χ.colour (Glue.hc_of χ) b v j

/-- `σ(χ.prod b) α_i = -α_i` for `χ.colour i = b`. -/
theorem prod_apply_simpleRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b : Bool} {i : B}
    (hi : χ.colour i = b) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) (simpleRoot i) = -simpleRoot i := by
  rw [prod_eq_tElt]
  exact Glue.tElt_apply_simpleRoot cs χ.colour (Glue.hc_of χ) hi

/-- `c_b² = 1` (the factors are commuting involutions). -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  rw [prod_eq_tElt]
  exact Glue.tElt_mul_self cs χ.colour (Glue.hc_of χ) b

/-- `σ(χ.prod b)` is an involution of `V`. -/
theorem prod_apply_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b)
        (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v := by
  rw [prod_eq_tElt]
  exact Glue.tElt_apply_apply cs χ.colour (Glue.hc_of χ) b v

/-- `c_b` acts as `-1` on the span of the simple roots of colour `b`: `Glue.form_eq_sum`. -/
theorem prod_apply_eq_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b : Bool} {v : B →₀ ℝ}
    (hv : ∀ i, v i ≠ 0 → χ.colour i = b) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v = -v := by
  ext j
  rw [prod_apply_coord, Finsupp.neg_apply]
  split_ifs with hj
  · -- `B(α_j, v) = v_j`: every `k` of the support has colour `b`, and distinct simple roots of one colour are orthogonal
    have hB : CoxeterMatrix.geometricForm M (simpleRoot j) v = v j := by
      rw [Glue.geometricForm_comm, Glue.form_eq_sum, Finset.sum_eq_single j]
      · rw [Glue.geometricForm_simpleRoot_self, mul_one]
      · intro k hk hkj
        rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkj
          ((hv k (Finsupp.mem_support_iff.1 hk)).trans hj.symm), mul_zero]
      · intro hj'
        have h0 : v j = 0 := by
          by_contra h0
          exact hj' (Finsupp.mem_support_iff.2 h0)
        rw [h0, zero_mul]
    rw [hB]
    ring
  · have h0 : v j = 0 := by
      by_contra h0
      exact hj (hv j h0)
    rw [h0, neg_zero]

/-- the coordinates of `v_X = colPart χ b v` (`Finsupp.filter_apply`). -/
theorem colPart_apply {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) (i : B) :
    colPart χ b v i = if χ.colour i = b then v i else 0 := by
  unfold colPart
  exact Finsupp.filter_apply _ _ _

/-- `v = v_white + v_black`. -/
theorem colPart_add {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : B →₀ ℝ) :
    colPart χ false v + colPart χ true v = v := by
  ext i
  simp only [Finsupp.add_apply, colPart_apply]
  cases χ.colour i <;> simp

theorem prod_apply_colPart [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) (colPart χ b v) = -colPart χ b v := by
  apply prod_apply_eq_neg cs χ
  intro i hi
  rw [colPart_apply] at hi
  by_contra h
  exact hi (ite_eq_right h)

end Colour

section PathTail

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `y0` of a path is `c_X` of its tail: the odd positions `s = k + 1` of `p` are the even positions `k`
of `Fin.tail p` (`Finset.sum_filter`, `Fin.sum_univ_succ`, `Nat.odd_add_one`). -/
theorem yZero_eq_cX_tail {n : ℕ} (p : Fin (n + 1) → B) : yZero p = cX (Fin.tail p) := by
  rw [Glue.yZero_eq_sum, Glue.cX_eq_sum, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  have h0 : ¬ Odd ((0 : Fin (n + 1)) : ℕ) := by
    rw [Fin.val_zero]
    exact Nat.not_odd_iff_even.2 Even.zero
  rw [ite_eq_right h0, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : Odd ((k.succ : Fin (n + 1)) : ℕ) ↔ Even (k : ℕ) := by
    rw [Fin.val_succ, Nat.odd_add_one, Nat.not_odd_iff_even]
  by_cases h : Even (k : ℕ)
  · rw [ite_eq_left (hk.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (hk.1 h')), ite_eq_right h]

/-- the tail `p 1, …, p n` of a simple-bond path is a simple-bond path. -/
theorem isLabel3Path_tail {n : ℕ} {p : Fin (n + 1) → B} (hp : IsLabel3Path M p) :
    IsLabel3Path M (Fin.tail p) := by
  obtain ⟨hinj, h3, h2⟩ := hp
  refine ⟨hinj.comp (Fin.succ_injective _), fun k l hkl => ?_, fun k l hkl hkl1 hlk1 => ?_⟩
  · have hk := Fin.val_succ k
    have hl := Fin.val_succ l
    exact h3 k.succ l.succ (by omega)
  · have hk := Fin.val_succ k
    have hl := Fin.val_succ l
    exact h2 k.succ l.succ (fun h => hkl (Fin.succ_inj.1 h)) (by omega) (by omega)

end PathTail

section Xv

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `x_a - c x_a = a` for finite `W` (`Glue.one_sub_cox_bijective`, second conjunct). -/
theorem xv_spec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  exact (Glue.one_sub_cox_bijective cs χ).2 a

/-- for finite `W`, `x_a` is THE solution of `x - c x = a` (`1 - σ(c)` is injective,
`Glue.one_sub_cox_bijective`, first conjunct). -/
theorem xv_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a x : B →₀ ℝ}
    (h : x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) : xv χ a = x := by
  apply (Glue.one_sub_cox_bijective cs χ).1.1
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply, xv_spec cs χ a, h]

theorem xv_add [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    xv χ (a + b) = xv χ a + xv χ b := by
  apply xv_unique cs χ
  rw [map_add, ← sub_add_sub_comm, xv_spec cs χ a, xv_spec cs χ b]

/-- `x_{t a} = t x_a` for finite `W`. -/
theorem xv_smul [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℝ) (a : B →₀ ℝ) :
    xv χ (t • a) = t • xv χ a := by
  apply xv_unique cs χ
  rw [map_smul, ← smul_sub, xv_spec cs χ a]

end Xv

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- copy its proof text. -/
theorem mem_cpf_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ u : W, ∀ v : CPFVtx B,
      v ∈ s ↔ ∃ a ∈ f, (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) = v := by

  let : Fintype W := Fintype.ofFinite W
  unfold cpf
  constructor
  · intro hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, fun v => Finset.mem_image⟩
  · rintro ⟨f, hf, u, h⟩
    refine Finset.mem_image.2 ⟨(f, u), Finset.mem_product.2 ⟨hf, Finset.mem_univ _⟩, ?_⟩
    ext v
    rw [Finset.mem_image, h v]

theorem singleton_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    {v} ∈ cpf cs χ ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = CoxeterSystem.geometricRepresentation cs u (xv χ v.root) := by

  rw [mem_cpf_iff]
  constructor
  · rintro ⟨f, hf, u, h⟩
    obtain ⟨a, ha, hav⟩ := (h v).1 (Finset.mem_singleton_self v)
    rw [Glue.mem_gammaC_iff] at hf
    subst hav
    exact ⟨hf.1 ha, u, rfl⟩
  · rintro ⟨hr, u, hu⟩
    have hv : (⟨v.root, CoxeterSystem.geometricRepresentation cs u (xv χ v.root)⟩ : CPFVtx B) = v := by
      rw [← hu]
    refine ⟨{v.root}, ?_, u, fun x => ?_⟩
    · rw [Glue.mem_gammaC_iff]
      refine ⟨Finset.singleton_subset_iff.2 hr, fun a ha b hb hab => ?_⟩
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · rw [Finset.mem_singleton]
      constructor
      · intro hx
        rw [hx]
        exact ⟨v.root, Finset.mem_singleton_self _, hv⟩
      · rintro ⟨a, ha, rfl⟩
        rw [Finset.mem_singleton] at ha
        subst ha
        exact hv

/-- the level `Π^(0)` is `-Π_w` (the definition at `i = 0`). -/
theorem mem_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 0 ↔ ∃ j, χ.colour j = false ∧ a = -simpleRoot j := by

  simp only [lev, Nat.zero_mod, Nat.zero_div, ↓reduceIte, Function.iterate_zero, Set.image_id, Set.mem_ofPred_eq]

/-- off the level `Π^(0)`, `λ_a = c_w` (`lvlFactor χ a 0 = 1`). -/
theorem lam_of_not_mem_lev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (h : a ∉ lev χ 0) : lam χ a = χ.prod false := by
  unfold lam lvlFactor
  rw [ite_eq_right h, one_mul]

/-- the chosen `u` maps `x_a` to `y` whenever some `u` does (`Classical.epsilon_spec`). -/
theorem chooseU_spec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a y : B →₀ ℝ}
    (h : ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) = y) :
    CoxeterSystem.geometricRepresentation cs (chooseU χ a y) (xv χ a) = y := by
  exact Classical.epsilon_spec h

/-- `S a = c_b a` when `a` is neither a simple root nor a negative simple root (the last branch of
`Sphi`). -/
theorem sphi_of_ne_simple [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (h1 : ∀ i, a ≠ simpleRoot i) (h2 : ∀ i, a ≠ -simpleRoot i) :
    Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
  have hn1 : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
    rintro ⟨i, -, hi⟩
    exact h2 i hi
  have hn2 : ¬ ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i) := by
    rintro ⟨i, -, hi | hi⟩
    · exact h1 i hi
    · exact h2 i hi
  unfold Sphi
  rw [ite_eq_right hn1, ite_eq_right hn2]

end CPF

section Orbit

variable {V : Type*} [LinearOrder V]

/-- a singleton face is an atom iff it is a face and its vertex is `T`-fixed (`Glue.mem_atoms_iff`,
`Finset.image_singleton`, `Finset.subset_singleton_iff`). -/
theorem singleton_mem_atoms_iff {Y : Finset (Finset V)} {T : V → V} {v : V} :
    {v} ∈ atoms Y T ↔ {v} ∈ Y ∧ T v = v := by
  rw [Glue.mem_atoms_iff, Finset.image_singleton, Finset.singleton_inj]
  constructor
  · rintro ⟨hY, -, hT, -⟩
    exact ⟨hY, hT⟩
  · rintro ⟨hY, hT⟩
    refine ⟨hY, Finset.singleton_nonempty v, hT, fun t _ hts hne _ => ?_⟩
    rcases Finset.subset_singleton_iff.1 hts with h | h
    · exact absurd h hne.ne_empty
    · exact h

/--
`unfold orbitC; rw [Finset.mem_filter, Finset.mem_powerset]`. -/
theorem mem_orbitC_iff {Y : Finset (Finset V)} {T : V → V} {A : Finset (AtomOf V)} :
    A ∈ orbitC Y T ↔ A ⊆ (atoms Y T).map (AtomOf.emb V) ∧ A.biUnion AtomOf.val ∈ Y := by

  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- an atom is a vertex of the orbit complex. -/
theorem singleton_mem_orbitC {Y : Finset (Finset V)} {T : V → V} {s : Finset V} (h : s ∈ atoms Y T) :
    ({AtomOf.emb V s} : Finset (AtomOf V)) ∈ orbitC Y T := by
  rw [mem_orbitC_iff]
  refine ⟨Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ h), ?_⟩
  rw [Finset.singleton_biUnion]
  exact (Glue.mem_atoms_iff.1 h).1

end Orbit

end Model

end F22
