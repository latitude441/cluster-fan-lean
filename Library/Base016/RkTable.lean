/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Glue
public import Library.Base016.RkFacts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

namespace RkTable

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Generic

variable {V : Type*} [LinearOrder V]

/-- A vertex of `X` is an element whose singleton is a face of `X`. -/
theorem tbl_mem_verts (X : Finset (Finset V)) (v : V) : v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun h => h.2, fun h => ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩⟩

/-- If every face of `Y` is empty or a singleton, the atoms of any vertex map `T` are the singletons of the
`T`-fixed vertices of `Y`. -/
theorem tbl_mem_atoms (Y : Finset (Finset V)) (T : V → V) (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v})
    (s : Finset V) : s ∈ atoms Y T ↔ ∃ v, s = {v} ∧ ({v} : Finset V) ∈ Y ∧ T v = v := by
  unfold atoms
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hs, hne, himg, -⟩
    rcases hY s hs with rfl | ⟨v, rfl⟩
    · exact absurd hne Finset.not_nonempty_empty
    · refine ⟨v, rfl, hs, ?_⟩
      rw [Finset.image_singleton, Finset.singleton_inj] at himg
      exact himg
  · rintro ⟨v, rfl, hv, hT⟩
    refine ⟨hv, Finset.singleton_nonempty v, ?_, ?_⟩
    · rw [Finset.image_singleton, hT]
    · intro t _ hts htne _
      rcases Finset.subset_singleton_iff.mp hts with rfl | rfl
      · exact absurd htne Finset.not_nonempty_empty
      · rfl

/-- If `∅ ∈ Y` and every face of `Y` is empty or a singleton, the faces of `O_T(Y)` are `∅` and the
singletons `{⟨{v}⟩}` of the `T`-fixed vertices `v` (a set of two or more atoms has a union with two or more
vertices, which is not a face). -/
theorem tbl_mem_orbitC (Y : Finset (Finset V)) (T : V → V) (h0 : (∅ : Finset V) ∈ Y)
    (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v}) (A : Finset (AtomOf V)) :
    A ∈ orbitC Y T ↔
      A = ∅ ∨ ∃ v, ({v} : Finset V) ∈ Y ∧ T v = v ∧ A = {AtomOf.mk ({v} : Finset V)} := by
  have helem : A ⊆ (atoms Y T).map (AtomOf.emb V) →
      ∀ a ∈ A, ∃ v, a = AtomOf.mk ({v} : Finset V) ∧ ({v} : Finset V) ∈ Y ∧ T v = v := by
    intro hsub a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp (hsub ha)
    obtain ⟨v, rfl, hv, hT⟩ := (tbl_mem_atoms Y T hY s).mp hs
    exact ⟨v, rfl, hv, hT⟩
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hunion⟩
    rcases Finset.eq_empty_or_nonempty A with hA | ⟨a, ha⟩
    · exact Or.inl hA
    · right
      obtain ⟨v, rfl, hv, hT⟩ := helem hsub a ha
      refine ⟨v, hv, hT, Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, ?_⟩⟩
      intro b hb
      obtain ⟨v', rfl, -, -⟩ := helem hsub b hb
      have hvU : v ∈ A.biUnion AtomOf.val :=
        Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_singleton_self v⟩
      have hv'U : v' ∈ A.biUnion AtomOf.val :=
        Finset.mem_biUnion.mpr ⟨_, hb, Finset.mem_singleton_self v'⟩
      rcases hY _ hunion with hE | ⟨u, hu⟩
      · rw [hE] at hvU
        exact absurd hvU (Finset.notMem_empty v)
      · rw [hu, Finset.mem_singleton] at hvU hv'U
        rw [hv'U, hvU]
  · rintro (rfl | ⟨v, hv, hT, rfl⟩)
    · refine ⟨Finset.empty_subset _, ?_⟩
      rw [Finset.biUnion_empty]
      exact h0
    · refine ⟨?_, ?_⟩
      · rw [Finset.singleton_subset_iff, Finset.mem_map]
        exact ⟨{v}, (tbl_mem_atoms Y T hY {v}).mpr ⟨v, rfl, hv, hT⟩, rfl⟩
      · rw [Finset.singleton_biUnion]
        exact hv

/-- No fixed vertex: `O_T(Y) = {∅}`. -/
theorem tbl_orbitC_eq (Y : Finset (Finset V)) (T : V → V) (h0 : (∅ : Finset V) ∈ Y)
    (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v}) (hfix : ∀ v, ({v} : Finset V) ∈ Y → T v ≠ v) :
    orbitC Y T = {∅} := by
  ext A
  rw [tbl_mem_orbitC Y T h0 hY, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨v, hv, hT, -⟩)
    · exact h
    · exact absurd hT (hfix v hv)
  · exact Or.inl

/-- The vertices of `O_T(Y)` are the atoms `⟨{v}⟩` of the `T`-fixed vertices `v`. -/
theorem tbl_mem_verts_orbitC (Y : Finset (Finset V)) (T : V → V) (h0 : (∅ : Finset V) ∈ Y)
    (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v}) (a : AtomOf V) :
    a ∈ verts (orbitC Y T) ↔
      ∃ v, ({v} : Finset V) ∈ Y ∧ T v = v ∧ a = AtomOf.mk ({v} : Finset V) := by
  rw [tbl_mem_verts, tbl_mem_orbitC Y T h0 hY]
  constructor
  · rintro (h | ⟨v, hv, hT, h⟩)
    · exact absurd h (Finset.singleton_ne_empty a)
    · exact ⟨v, hv, hT, Finset.singleton_inj.mp h⟩
  · rintro ⟨v, hv, hT, rfl⟩
    exact Or.inr ⟨v, hv, hT, rfl⟩

/-- A complex whose faces are empty or singletons, with at least one singleton face, has dimension `0`
(no order on the vertex type is needed). -/
theorem tbl_dim_eq_zero {U : Type*} (Y : Finset (Finset U)) (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v})
    (v : U) (hv : ({v} : Finset U) ∈ Y) : dim Y = 0 := by
  have hle : Y.sup Finset.card ≤ 1 := by
    apply Finset.sup_le
    intro s hs
    rcases hY s hs with rfl | ⟨u, rfl⟩
    · rw [Finset.card_empty]
      exact zero_le_one
    · rw [Finset.card_singleton]
  have hge : 1 ≤ Y.sup Finset.card := by
    have h := Finset.le_sup (f := Finset.card) hv
    rwa [Finset.card_singleton] at h
  have h1 : Y.sup Finset.card = 1 := le_antisymm hle hge
  show ((Y.sup Finset.card : ℕ) : ℤ) - 1 = 0
  rw [h1]
  norm_num

/-- Some fixed vertex: `dim O_T(Y) = 0`. -/
theorem tbl_dim_orbitC (Y : Finset (Finset V)) (T : V → V) (h0 : (∅ : Finset V) ∈ Y)
    (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v}) (v : V) (hv : ({v} : Finset V) ∈ Y) (hT : T v = v) :
    dim (orbitC Y T) = 0 := by
  have hY' : ∀ A ∈ orbitC Y T, A = ∅ ∨ ∃ a, A = {a} := by
    intro A hA
    rcases (tbl_mem_orbitC Y T h0 hY A).mp hA with h | ⟨u, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, h⟩
  exact tbl_dim_eq_zero (orbitC Y T) hY' (AtomOf.mk ({v} : Finset V))
    ((tbl_mem_orbitC Y T h0 hY _).mpr (Or.inr ⟨v, hv, hT, rfl⟩))

/-- Exactly two fixed vertices `a ≠ b`: `O_T(Y)` has exactly two vertices and dimension `0`. -/
theorem tbl_orbitC_two (Y : Finset (Finset V)) (T : V → V) (h0 : (∅ : Finset V) ∈ Y)
    (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v}) (a b : V) (hab : a ≠ b)
    (hfix : ∀ v, (({v} : Finset V) ∈ Y ∧ T v = v) ↔ (v = a ∨ v = b)) :
    (verts (orbitC Y T)).card = 2 ∧ dim (orbitC Y T) = 0 := by
  have ha := (hfix a).mpr (Or.inl rfl)
  have hb := (hfix b).mpr (Or.inr rfl)
  have hverts : verts (orbitC Y T) = {AtomOf.mk ({a} : Finset V), AtomOf.mk ({b} : Finset V)} := by
    ext x
    rw [tbl_mem_verts_orbitC Y T h0 hY, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hv, hT, rfl⟩
      rcases (hfix v).mp ⟨hv, hT⟩ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨a, ha.1, ha.2, rfl⟩
      · exact ⟨b, hb.1, hb.2, rfl⟩
  refine ⟨?_, tbl_dim_orbitC Y T h0 hY a ha.1 ha.2⟩
  rw [hverts]
  apply Finset.card_pair
  intro h
  exact hab (Finset.singleton_inj.mp (AtomOf.mk.inj h))

end Generic

section RankOne

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tbl_cpf_faces [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}
    (hc : RkCpf cs χ i) : ∀ s ∈ cpf cs χ, s = ∅ ∨ ∃ v, s = {v} := by
  intro s hs
  rcases (hc.mem_cpf s).mp hs with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩

theorem tbl_cpf_empty [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}
    (hc : RkCpf cs χ i) : (∅ : Finset (CPFVtx B)) ∈ cpf cs χ :=
  (hc.mem_cpf ∅).mpr (Or.inl rfl)

/-- `{(a, y)}` is a face iff `a = ±α` and `y = ±h₀` (from `RkCpf`). -/
theorem tbl_cpf_singleton [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {i : B} (hc : RkCpf cs χ i) (a y : B →₀ ℝ) :
    ({CPFVtx.mk a y} : Finset (CPFVtx B)) ∈ cpf cs χ ↔
      (a = simpleRoot i ∨ a = -simpleRoot i) ∧
        (y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) := by
  rw [hc.mem_cpf]
  simp only [Finset.singleton_ne_empty, false_or, Finset.singleton_inj, CPFVtx.mk.injEq]
  constructor
  · rintro (⟨ha, hy⟩ | ⟨ha, hy⟩ | ⟨ha, hy⟩ | ⟨ha, hy⟩)
    · exact ⟨Or.inl ha, Or.inl hy⟩
    · exact ⟨Or.inl ha, Or.inr hy⟩
    · exact ⟨Or.inr ha, Or.inl hy⟩
    · exact ⟨Or.inr ha, Or.inr hy⟩
  · rintro ⟨ha | ha, hy | hy⟩
    · exact Or.inl ⟨ha, hy⟩
    · exact Or.inr (Or.inl ⟨ha, hy⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hy⟩))

/-- The four vertices `(±α, ±h₀)` are pairwise distinct when `α ≠ -α` and `h₀ ≠ -h₀`. -/
theorem tbl_card_four (α h : B →₀ ℝ) (hα : α ≠ -α) (hh : h ≠ -h) :
    ({CPFVtx.mk α h, CPFVtx.mk α (-h), CPFVtx.mk (-α) h, CPFVtx.mk (-α) (-h)} :
      Finset (CPFVtx B)).card = 4 := by
  have hr : ∀ y y' : B →₀ ℝ, CPFVtx.mk α y ≠ CPFVtx.mk (-α) y' :=
    fun y y' e => hα (CPFVtx.mk.inj e).1
  have hp : ∀ a : B →₀ ℝ, CPFVtx.mk a h ≠ CPFVtx.mk a (-h) := fun a e => hh (CPFVtx.mk.inj e).2
  have h1 : CPFVtx.mk α h ∉
      ({CPFVtx.mk α (-h), CPFVtx.mk (-α) h, CPFVtx.mk (-α) (-h)} : Finset (CPFVtx B)) := by
    intro hmem
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e
    · exact hp α e
    · exact hr _ _ e
    · exact hr _ _ e
  have h2 : CPFVtx.mk α (-h) ∉ ({CPFVtx.mk (-α) h, CPFVtx.mk (-α) (-h)} : Finset (CPFVtx B)) := by
    intro hmem
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e
    · exact hr _ _ e
    · exact hr _ _ e
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair (hp (-α))]

/-- `±h₀` is closed under negation. -/
theorem tbl_neg_pt {i : B} {y : B →₀ ℝ}
    (hy : y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) :
    -y = (1 / 2 : ℝ) • simpleRoot i ∨ -y = -((1 / 2 : ℝ) • simpleRoot i) := by
  rcases hy with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

/-- `T = F ∘ w` at `w = 1`: `T(a, y) = F(a, y)`. -/
theorem tbl_tmap_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl)
    (a y : B →₀ ℝ) : Tmap χ F 1 (CPFVtx.mk a y) = Fx χ F (CPFVtx.mk a y) := by
  show Fx χ F (CPFVtx.mk a (CoxeterSystem.geometricRepresentation cs 1 y)) = _
  rw [Glue.geometricRepresentation_one_apply]

/-- `T = F ∘ w` at `w = s`: `T(a, y) = F(a, -y)` (`σ(s) = -id`, `RkBase`). -/
theorem tbl_tmap_simple [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}
    (hb : RkBase cs χ i) (F : Refl) (a y : B →₀ ℝ) :
    Tmap χ F (cs.simple i) (CPFVtx.mk a y) = Fx χ F (CPFVtx.mk a (-y)) := by
  show Fx χ F (CPFVtx.mk a (CoxeterSystem.geometricRepresentation cs (cs.simple i) y)) = _
  rw [hb.rep_simple]

/-- Node black: `S` and `SR = S ∘ R` on the four vertices (from `RkMaps`). -/
theorem tbl_black_maps [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}
    (hm : RkMaps cs χ i) (hi : χ.colour i = true) (y : B →₀ ℝ)
    (hy : y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) :
    Fx χ Refl.S (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) (-y) ∧
      Fx χ Refl.S (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) ∧
      Fx χ Refl.SR (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) ∧
      Fx χ Refl.SR (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) y := by
  obtain ⟨hR1, hR2, hS1, hS2⟩ := hm.black hi y hy
  obtain ⟨-, -, hS1', -⟩ := hm.black hi (-y) (tbl_neg_pt hy)
  refine ⟨hS1, hS2, ?_, ?_⟩
  · show Sx χ (Rx χ (CPFVtx.mk (simpleRoot i) y)) = _
    rw [hR1, hS2]
  · show Sx χ (Rx χ (CPFVtx.mk (-simpleRoot i) y)) = _
    rw [hR2, hS1', neg_neg]

/-- Node white: `S` and `SR = S ∘ R` on the four vertices (from `RkMaps`). -/
theorem tbl_white_maps [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}
    (hm : RkMaps cs χ i) (hi : χ.colour i = false) (y : B →₀ ℝ)
    (hy : y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) :
    Fx χ Refl.S (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) ∧
      Fx χ Refl.S (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) y ∧
      Fx χ Refl.SR (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) (-y) ∧
      Fx χ Refl.SR (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) := by
  obtain ⟨hR1, hR2, hS1, hS2⟩ := hm.white hi y hy
  obtain ⟨-, -, -, hS2'⟩ := hm.white hi (-y) (tbl_neg_pt hy)
  refine ⟨hS1, hS2, ?_, ?_⟩
  · show Sx χ (Rx χ (CPFVtx.mk (simpleRoot i) y)) = _
    rw [hR1, hS2']
  · show Sx χ (Rx χ (CPFVtx.mk (-simpleRoot i) y)) = _
    rw [hR2, hS1]

theorem tbl_kfw_none [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}
    (hc : RkCpf cs χ i) (T : CPFVtx B → CPFVtx B)
    (hT : ∀ a y : B →₀ ℝ, (a = simpleRoot i ∨ a = -simpleRoot i) →
      (y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) →
        (T (CPFVtx.mk a y)).root ≠ a) :
    orbitC (cpf cs χ) T = {∅} := by
  refine tbl_orbitC_eq (cpf cs χ) T (tbl_cpf_empty hc) (tbl_cpf_faces hc) ?_
  rintro ⟨a, y⟩ hv h
  rw [tbl_cpf_singleton hc] at hv
  exact hT a y hv.1 hv.2 (congrArg CPFVtx.root h)

/-- `T` fixes the fibre over `a₀` pointwise and negates the point on the other fibre `a₁`: -/
theorem tbl_kfw_two [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}
    (hb : RkBase cs χ i) (hc : RkCpf cs χ i) (T : CPFVtx B → CPFVtx B) (a₀ a₁ : B →₀ ℝ)
    (hcover : ∀ a : B →₀ ℝ, (a = simpleRoot i ∨ a = -simpleRoot i) → a = a₀ ∨ a = a₁)
    (ha₀ : a₀ = simpleRoot i ∨ a₀ = -simpleRoot i)
    (hfix0 : ∀ y : B →₀ ℝ, (y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) →
      T (CPFVtx.mk a₀ y) = CPFVtx.mk a₀ y)
    (hfix1 : ∀ y : B →₀ ℝ, (y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) →
      T (CPFVtx.mk a₁ y) = CPFVtx.mk a₁ (-y)) :
    (verts (orbitC (cpf cs χ) T)).card = 2 ∧ dim (orbitC (cpf cs χ) T) = 0 := by
  have hyne : ∀ y : B →₀ ℝ,
      (y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) → -y ≠ y := by
    rintro y (rfl | rfl) e
    · exact hb.half_ne e.symm
    · rw [neg_neg] at e
      exact hb.half_ne e
  refine tbl_orbitC_two (cpf cs χ) T (tbl_cpf_empty hc) (tbl_cpf_faces hc)
    (CPFVtx.mk a₀ ((1 / 2 : ℝ) • simpleRoot i)) (CPFVtx.mk a₀ (-((1 / 2 : ℝ) • simpleRoot i))) ?_ ?_
  · intro e
    exact hb.half_ne (CPFVtx.mk.inj e).2
  · rintro ⟨a, y⟩
    rw [tbl_cpf_singleton hc]
    constructor
    · rintro ⟨⟨ha, hy⟩, hT⟩
      rcases hcover a ha with rfl | rfl
      · rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hfix1 y hy] at hT
        exact absurd (CPFVtx.mk.inj hT).2 (hyne y hy)
    · rintro (e | e)
      · obtain ⟨rfl, rfl⟩ := CPFVtx.mk.inj e
        exact ⟨⟨ha₀, Or.inl rfl⟩, hfix0 _ (Or.inl rfl)⟩
      · obtain ⟨rfl, rfl⟩ := CPFVtx.mk.inj e
        exact ⟨⟨ha₀, Or.inr rfl⟩, hfix0 _ (Or.inr rfl)⟩

end RankOne

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem cpf_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hb : RkBase cs χ i) (hc : RkCpf cs χ i) :
    verts (cpf cs χ) =
        {CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i),
          CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i)),
          CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i),
          CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))} ∧
      (verts (cpf cs χ)).card = 4 ∧ dim (cpf cs χ) = 0 := by
  have hv : verts (cpf cs χ) =
      {CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i),
        CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i)),
        CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i),
        CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))} := by
    ext v
    rw [tbl_mem_verts, hc.mem_cpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    simp only [Finset.singleton_ne_empty, false_or, Finset.singleton_inj]
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]
    exact tbl_card_four _ _ hb.root_ne hb.half_ne
  · exact tbl_dim_eq_zero (cpf cs χ) (tbl_cpf_faces hc)
      (CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)) ((hc.mem_cpf _).mpr (Or.inr (Or.inl rfl)))

theorem kfw_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hb : RkBase cs χ i) (hc : RkCpf cs χ i) (hm : RkMaps cs χ i) (hi : χ.colour i = true) (w : W) :
    Kfw cs χ Refl.S w = {∅} ∧ (verts (Kfw cs χ Refl.SR w)).card = 2 ∧ dim (Kfw cs χ Refl.SR w) = 0 := by
  have hSa : Sphi χ (simpleRoot i) = -simpleRoot i :=
    congrArg CPFVtx.root (hm.black hi _ (Or.inl rfl)).2.2.1
  have hSna : Sphi χ (-simpleRoot i) = simpleRoot i :=
    congrArg CPFVtx.root (hm.black hi _ (Or.inl rfl)).2.2.2
  refine ⟨?_, ?_⟩
  · -- `S ∘ w` moves the root of every vertex (`S(±α) = ∓α`): no fixed vertex.
    refine tbl_kfw_none hc (Tmap χ Refl.S w) ?_
    intro a y ha _ e
    change Sphi χ a = a at e
    rcases ha with rfl | rfl
    · rw [hSa] at e
      exact hb.root_ne e.symm
    · rw [hSna] at e
      exact hb.root_ne e
  · -- `SR ∘ w`: fixed vertices `(-α, ±h₀)` for `w = 1`, `(α, ±h₀)` for `w = s`.
    rcases hb.elems w with rfl | rfl
    · exact tbl_kfw_two hb hc (Tmap χ Refl.SR 1) (-simpleRoot i) (simpleRoot i)
        (fun _ ha => ha.symm) (Or.inr rfl)
        (fun y hy => by rw [tbl_tmap_one]; exact (tbl_black_maps hm hi y hy).2.2.2)
        (fun y hy => by rw [tbl_tmap_one]; exact (tbl_black_maps hm hi y hy).2.2.1)
    · exact tbl_kfw_two hb hc (Tmap χ Refl.SR (cs.simple i)) (simpleRoot i) (-simpleRoot i)
        (fun _ ha => ha) (Or.inl rfl)
        (fun y hy => by
          rw [tbl_tmap_simple hb, (tbl_black_maps hm hi (-y) (tbl_neg_pt hy)).2.2.1, neg_neg])
        (fun y hy => by
          rw [tbl_tmap_simple hb]; exact (tbl_black_maps hm hi (-y) (tbl_neg_pt hy)).2.2.2)

theorem kfw_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hb : RkBase cs χ i) (hc : RkCpf cs χ i) (hm : RkMaps cs χ i) (hi : χ.colour i = false) (w : W) :
    Kfw cs χ Refl.SR w = {∅} ∧ (verts (Kfw cs χ Refl.S w)).card = 2 ∧ dim (Kfw cs χ Refl.S w) = 0 := by
  have hSa : Sphi χ (simpleRoot i) = simpleRoot i :=
    congrArg CPFVtx.root (hm.white hi _ (Or.inl rfl)).2.2.1
  have hSna : Sphi χ (-simpleRoot i) = -simpleRoot i :=
    congrArg CPFVtx.root (hm.white hi _ (Or.inl rfl)).2.2.2
  refine ⟨?_, ?_⟩
  · -- `SR ∘ w` moves the root of every vertex (`R(±α) = ∓α`, `S(±α) = ±α`): no fixed vertex.
    refine tbl_kfw_none hc (Tmap χ Refl.SR w) ?_
    intro a y ha _ e
    change Sphi χ (Rphi χ a) = a at e
    rcases ha with rfl | rfl
    · rw [hb.rphi_pos, hSna] at e
      exact hb.root_ne e.symm
    · rw [hb.rphi_neg, hSa] at e
      exact hb.root_ne e
  · -- `S ∘ w`: fixed vertices `(-α, ±h₀)` for `w = 1`, `(α, ±h₀)` for `w = s`.
    rcases hb.elems w with rfl | rfl
    · exact tbl_kfw_two hb hc (Tmap χ Refl.S 1) (-simpleRoot i) (simpleRoot i)
        (fun _ ha => ha.symm) (Or.inr rfl)
        (fun y hy => by rw [tbl_tmap_one]; exact (tbl_white_maps hm hi y hy).2.1)
        (fun y hy => by rw [tbl_tmap_one]; exact (tbl_white_maps hm hi y hy).1)
    · exact tbl_kfw_two hb hc (Tmap χ Refl.S (cs.simple i)) (simpleRoot i) (-simpleRoot i)
        (fun _ ha => ha) (Or.inl rfl)
        (fun y hy => by
          rw [tbl_tmap_simple hb, (tbl_white_maps hm hi (-y) (tbl_neg_pt hy)).1, neg_neg])
        (fun y hy => by
          rw [tbl_tmap_simple hb]; exact (tbl_white_maps hm hi (-y) (tbl_neg_pt hy)).2.1)

end Exports

end RkTable

end F16
