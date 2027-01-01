/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.FrameApi
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base045.Main
public import Library.Base053.Shared
public import Library.Base053.WtApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace MLinkAux1

/-! ## 1. The flat index list and its equivalence -/

section Flat

variable {r : ℕ} (s : Fin r → ℕ)

/-- The lexicographic list of all pairs `(j, k)`, `k < s j`. -/
def flatList : List (Σ j, Fin (s j)) :=
  (List.ofFn fun j => List.ofFn fun k => (⟨j, k⟩ : Σ j, Fin (s j))).flatten

theorem mem_flatList (p : Σ j, Fin (s j)) : p ∈ flatList s := by
  obtain ⟨j, k⟩ := p
  unfold flatList
  rw [List.mem_flatten]
  refine ⟨List.ofFn fun k' => (⟨j, k'⟩ : Σ j, Fin (s j)), ?_, ?_⟩
  · exact List.mem_ofFn.2 ⟨j, rfl⟩
  · exact List.mem_ofFn.2 ⟨k, rfl⟩

theorem nodup_flatList : (flatList s).Nodup := by
  unfold flatList
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    rw [List.nodup_ofFn]
    intro k k' h
    exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  · rw [List.pairwise_ofFn]
    intro j j' hjj'
    rw [List.disjoint_left]
    intro p hp hp'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    obtain ⟨k', hk'⟩ := List.mem_ofFn.1 hp'
    exact (ne_of_lt hjj') (Sigma.mk.inj_iff.1 hk').1.symm

/-- The equivalence `Fin (flatList s).length ≃ Σ j, Fin (s j)` read off the lexicographic list. -/
def flatEquiv : Fin (flatList s).length ≃ Σ j, Fin (s j) :=
  List.Nodup.getEquivOfForallMemList (flatList s) (nodup_flatList s) (mem_flatList s)

theorem ofFn_flatEquiv {α : Type*} (F : (Σ j, Fin (s j)) → α) :
    List.ofFn (fun m => F (flatEquiv s m)) =
      (List.ofFn fun j => List.ofFn fun k => F ⟨j, k⟩).flatten := by
  have h1 : List.ofFn (fun m => F (flatEquiv s m)) = (flatList s).map F := by
    rw [← List.ofFn_getElem_eq_map]
    rfl
  rw [h1]
  unfold flatList
  rw [List.map_flatten, List.map_ofFn]
  simp [Function.comp_def, List.map_ofFn]

end Flat

/-! ## 2. The merged presentation -/

section Merge

variable {B W : Type} [Group W]

/-- The merged presentation: the factors `(pj j).Q k` of the presentations `pj j` of the factor face stabilisers,
re-indexed by `ε : Fin r' ≃ Σ j, Fin (pj j).r`; conjugator `pelt pres (y of the pj) * pres.y`; the index maps and group
maps are the composites through `pres`. -/
abbrev mergePres (pres : ParaPres B W) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G) {r' : ℕ}
    (ε : Fin r' ≃ Σ j, Fin (pj j).r) : ParaPres B W where
  r := r'
  Q := fun m => (pj (ε m).1).Q (ε m).2
  y := pelt pres (fun j => (pj j).y) * pres.y
  e := fun m i => pres.e (ε m).1 ((pj (ε m).1).e (ε m).2 i)
  iota := fun m => (pres.iota (ε m).1).comp ((pj (ε m).1).iota (ε m).2)

/-- The canonical (lexicographic) index equivalence of the merged presentation. -/
abbrev flatE (pres : ParaPres B W) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G) :
    Fin (flatList fun j => (pj j).r).length ≃ Σ j, Fin (pj j).r :=
  flatEquiv fun j => (pj j).r

/-- The rank of the merged presentation is the sum of the ranks (any index equivalence). -/
theorem rankP_merge (pres : ParaPres B W) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G) {r' : ℕ}
    (ε : Fin r' ≃ Σ j, Fin (pj j).r) : rankP (mergePres pres pj ε) = ∑ j, rankP (pj j) := by
  unfold rankP
  have h1 : (∑ m : Fin r', Fintype.card ((mergePres pres pj ε).Q m).B) =
      ∑ p : Σ j, Fin (pj j).r, Fintype.card ((pj p.1).Q p.2).B :=
    Equiv.sum_comp ε (fun p => Fintype.card ((pj p.1).Q p.2).B)
  rw [h1, Fintype.sum_sigma]

/-- The product formula: `pelt` of the merged presentation on the re-indexed tuple `h` is `pelt pres` of the tuple of
the `pelt (pj j) (h j)` (the list products agree: the canonical index list is the lexicographic one). -/
theorem pelt_merge (pres : ParaPres B W) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G)
    (h : ∀ j k, ((pj j).Q k).G) :
    pelt (mergePres pres pj (flatE pres pj)) (fun m => h (flatE pres pj m).1 (flatE pres pj m).2) =
      pelt pres (fun j => pelt (pj j) (h j)) := by
  have key := ofFn_flatEquiv (fun j => (pj j).r)
    (fun p => pres.iota p.1 ((pj p.1).iota p.2 (h p.1 p.2)))
  have e1 : pelt (mergePres pres pj (flatE pres pj)) (fun m => h (flatE pres pj m).1 (flatE pres pj m).2) =
      (List.ofFn fun m => (fun p : Σ j, Fin (pj j).r =>
        pres.iota p.1 ((pj p.1).iota p.2 (h p.1 p.2))) (flatEquiv (fun j => (pj j).r) m)).prod := rfl
  rw [e1, key, List.prod_flatten, List.map_ofFn]
  unfold pelt
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  simp [map_list_prod, List.map_ofFn, Function.comp_def]

/-- Every tuple for the merged presentation is a re-indexed tuple `h`. -/
theorem exists_curry (pres : ParaPres B W) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G) {r' : ℕ}
    (ε : Fin r' ≃ Σ j, Fin (pj j).r) (g' : ∀ m, ((mergePres pres pj ε).Q m).G) :
    ∃ h : ∀ j k, ((pj j).Q k).G, g' = fun m => h (ε m).1 (ε m).2 := by
  let P : (Σ j, Fin (pj j).r) → Type := fun p => ((pj p.1).Q p.2).G
  refine ⟨fun j k => Equiv.piCongrLeft P ε g' ⟨j, k⟩, ?_⟩
  funext m
  exact (Equiv.piCongrLeft_apply_apply P ε g' m).symm

end Merge

/-! ## 3. The clauses of `IsParaPres` for the merged presentation (all but `(stab)`) -/

section Clauses

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
  (t : ∀ j, Finset (CPFVtx (pres.Q j).B)) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G)
  (hPj : ∀ j, IsParaPres (pres.Q j).cs (pres.Q j).chi (t j) (pj j)) {r' : ℕ}
  (ε : Fin r' ≃ Σ j, Fin (pj j).r)

include hP hPj

/-- (gen) for the merged presentation: the conjugator is `pelt pres (y of the pj) * pres.y`. -/
theorem merge_gen :
    ∀ m i, (mergePres pres pj ε).iota m (((mergePres pres pj ε).Q m).cs.simple i) =
      (mergePres pres pj ε).y * cs.simple ((mergePres pres pj ε).e m i) * (mergePres pres pj ε).y⁻¹ := by
  intro m i
  have h1 := (hPj (ε m).1).1 (ε m).2 i
  have h2 := hP.1 (ε m).1 ((pj (ε m).1).e (ε m).2 i)
  have h3 : pelt pres (fun j => (pj j).y) *
      pres.iota (ε m).1 ((pres.Q (ε m).1).cs.simple ((pj (ε m).1).e (ε m).2 i)) *
      (pelt pres (fun j => (pj j).y))⁻¹ =
      pres.iota (ε m).1 ((pj (ε m).1).y * (pres.Q (ε m).1).cs.simple ((pj (ε m).1).e (ε m).2 i) *
        ((pj (ε m).1).y)⁻¹) :=
    FrameApi.conj_pelt cs χ σ pres hP (fun j => (pj j).y) (ε m).1
      ((pres.Q (ε m).1).cs.simple ((pj (ε m).1).e (ε m).2 i))
  show pres.iota (ε m).1 ((pj (ε m).1).iota (ε m).2 (((pj (ε m).1).Q (ε m).2).cs.simple i)) =
    (pelt pres (fun j => (pj j).y) * pres.y) * cs.simple (pres.e (ε m).1 ((pj (ε m).1).e (ε m).2 i)) *
      (pelt pres (fun j => (pj j).y) * pres.y)⁻¹
  rw [h1, ← h3, h2]
  group

/-- (mat) for the merged presentation. -/
theorem merge_mat :
    ∀ m i i', ((mergePres pres pj ε).Q m).M i i' =
      M ((mergePres pres pj ε).e m i) ((mergePres pres pj ε).e m i') := fun m i i' =>
  ((hPj (ε m).1).2.1 (ε m).2 i i').trans (hP.2.1 (ε m).1 _ _)

/-- (col) for the merged presentation. -/
theorem merge_col :
    ∀ m i, ((mergePres pres pj ε).Q m).chi.colour i = χ.colour ((mergePres pres pj ε).e m i) := fun m i =>
  ((hPj (ε m).1).2.2.1 (ε m).2 i).trans (hP.2.2.1 (ε m).1 _)

/-- (iota) for the merged presentation. -/
theorem merge_iota : ∀ m, Function.Injective ((mergePres pres pj ε).iota m) := fun m =>
  (hP.2.2.2.2.2.1 (ε m).1).comp ((hPj (ε m).1).2.2.2.2.2.1 (ε m).2)

omit hP in
/-- The pairs `(j, i)` of the factors of the `pj` are determined by the `pres.e j` of their `(pj j).e`-images. -/
theorem flat_inj_aux (a b : Σ j, Fin (pj j).r) (i : ((pj a.1).Q a.2).B) (i' : ((pj b.1).Q b.2).B)
    (h : (⟨a.1, (pj a.1).e a.2 i⟩ : Σ j, (pres.Q j).B) = ⟨b.1, (pj b.1).e b.2 i'⟩) :
    a = b ∧ HEq i i' := by
  obtain ⟨j, k⟩ := a
  obtain ⟨j', k'⟩ := b
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  have h3 : (pj j).e k i = (pj j).e k' i' := eq_of_heq h2
  have h4 := (hPj j).2.2.2.1 (a₁ := ⟨k, i⟩) (a₂ := ⟨k', i'⟩) h3
  obtain ⟨rfl, h5⟩ := Sigma.mk.inj_iff.1 h4
  exact ⟨rfl, h5⟩

/-- (inj) for the merged presentation. -/
theorem merge_inj :
    Function.Injective (fun p : Σ m, ((mergePres pres pj ε).Q m).B => (mergePres pres pj ε).e p.1 p.2) := by
  rintro ⟨m, i⟩ ⟨m', i'⟩ h
  have key := hP.2.2.2.1 (a₁ := ⟨(ε m).1, (pj (ε m).1).e (ε m).2 i⟩)
    (a₂ := ⟨(ε m').1, (pj (ε m').1).e (ε m').2 i'⟩) h
  obtain ⟨hmm, hii⟩ := flat_inj_aux pres t pj hPj (ε m) (ε m') i i' key
  have hm : m = m' := ε.injective hmm
  subst hm
  rw [eq_of_heq hii]

/-- (cross) for two different index pairs `a ≠ b` of the factors of the `pj`. -/
theorem flat_cross_aux (a b : Σ j, Fin (pj j).r) (hab : a ≠ b) (i : ((pj a.1).Q a.2).B)
    (i' : ((pj b.1).Q b.2).B) :
    M (pres.e a.1 ((pj a.1).e a.2 i)) (pres.e b.1 ((pj b.1).e b.2 i')) = 2 := by
  obtain ⟨j, k⟩ := a
  obtain ⟨j', k'⟩ := b
  by_cases hj : j = j'
  · subst hj
    have hk : k ≠ k' := fun h => hab (by rw [h])
    exact (hP.2.1 j _ _).symm.trans ((hPj j).2.2.2.2.1 k k' i i' hk)
  · exact hP.2.2.2.2.1 j j' _ _ hj

/-- (cross) for the merged presentation. -/
theorem merge_cross :
    ∀ m m' i i', m ≠ m' →
      M ((mergePres pres pj ε).e m i) ((mergePres pres pj ε).e m' i') = 2 := by
  intro m m' i i' hmm
  exact flat_cross_aux cs χ σ pres hP t pj hPj (ε m) (ε m') (fun h => hmm (ε.injective h)) i i'

end Clauses

end MLinkAux1

end F61
