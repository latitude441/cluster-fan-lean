/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Library.Base016.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.Base016.Glue
public import Library.Base018.OptApi
public import Library.Base043.Main
public import Library.Base044.MainOpt
public import Mathlib.Tactic
public import Library.StepsL1l.M095

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RELABELAux

open F1 F16 UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Linear

variable {B B' : Type}

/-- the transport `E`. -/
noncomputable def tE (e : B ≃ B') : (B →₀ ℝ) ≃ₗ[ℝ] (B' →₀ ℝ) := Finsupp.domLCongr e

theorem tE_single (e : B ≃ B') (i : B) (r : ℝ) : tE e (Finsupp.single i r) = Finsupp.single (e i) r :=
  Finsupp.domLCongr_single e i r

theorem tE_apply (e : B ≃ B') (v : B →₀ ℝ) (i' : B') : tE e v i' = v (e.symm i') := rfl

theorem tE_simpleRoot (e : B ≃ B') (i : B) : tE e (simpleRoot i) = simpleRoot (e i) := tE_single e i 1

theorem tE_eq_simpleRoot (e : B ≃ B') (a : B →₀ ℝ) (i : B) : tE e a = simpleRoot (e i) ↔ a = simpleRoot i := by
  rw [← tE_simpleRoot]
  exact (tE e).injective.eq_iff

theorem tE_eq_neg_simpleRoot (e : B ≃ B') (a : B →₀ ℝ) (i : B) :
    tE e a = -simpleRoot (e i) ↔ a = -simpleRoot i := by
  rw [← tE_simpleRoot, ← map_neg]
  exact (tE e).injective.eq_iff

theorem ex_tE {e : B ≃ B'} {p q : B → Prop} {p' q' : B' → Prop} (hp : ∀ i, p' (e i) ↔ p i)
    (hq : ∀ i, q' (e i) ↔ q i) : (∃ i', p' i' ∧ q' i') ↔ ∃ i, p i ∧ q i := by
  constructor
  · rintro ⟨i', h1, h2⟩
    refine ⟨e.symm i', (hp _).mp ?_, (hq _).mp ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact h1
    · rw [Equiv.apply_symm_apply]
      exact h2
  · rintro ⟨i, h1, h2⟩
    exact ⟨e i, (hp i).mpr h1, (hq i).mpr h2⟩

theorem ite_tE {e : B ≃ B'} {c c' : Prop} {i1 : Decidable c} {i2 : Decidable c'} (h : c' ↔ c) (y : B →₀ ℝ) :
    tE e (@ite _ c i1 y (-y)) = @ite _ c' i2 (tE e y) (-(tE e y)) := by
  by_cases hc : c
  · have hc' : c' := h.mpr hc
    simp only [hc, hc', ↓reduceIte]
  · have hc' : ¬c' := fun h' => hc (h.mp h')
    simp only [hc, hc', ↓reduceIte, map_neg]

/-- the canonical form at a simple root. -/
theorem form_tE (M : CoxeterMatrix B) (e : B ≃ B') (i : B) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm (M.reindex e) (simpleRoot (e i)) (tE e v) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j r =>
    rw [tE_single]
    simp [F16.CoxeterMatrix.geometricForm, simpleRoot, CoxeterMatrix.reindex_apply]

end Linear

section Rep

variable {B B' W : Type} [Group W] {M : CoxeterMatrix B}

/-- the simple reflections. -/
theorem rep_simple_tE (cs : CoxeterSystem M W) (e : B ≃ B') (i : B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation (cs.reindex e) (cs.simple i) (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) := by
  have hs : (cs.reindex e).simple (e i) = cs.simple i := by
    rw [CoxeterSystem.reindex_simple, Equiv.symm_apply_apply]
  have h := F16.Glue.geometricRepresentation_simple_apply (cs.reindex e) (e i) (tE e v)
  rw [hs] at h
  rw [h, F16.Glue.geometricRepresentation_simple_apply cs i v, form_tE]
  simp only [map_sub, map_smul, tE_simpleRoot]

/-- the geometric representation. -/
theorem rep_tE (cs : CoxeterSystem M W) (e : B ≃ B') (u : W) :
    ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs u v) := by
  refine cs.simple_induction_left (p := fun u => ∀ v : B →₀ ℝ,
    F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (tE e v) =
      tE e (F16.CoxeterSystem.geometricRepresentation cs u v)) u ?_ ?_
  · intro v
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · intro u0 i ih v
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ih]
    exact rep_simple_tE cs e i _

/-- roots. -/
theorem mem_roots_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ roots (cs.reindex e) ↔ a ∈ roots cs := by
  constructor
  · rintro ⟨u, i', h⟩
    refine ⟨u, e.symm i', (tE e).injective ?_⟩
    rw [← rep_tE, tE_simpleRoot, Equiv.apply_symm_apply]
    exact h
  · rintro ⟨u, i, rfl⟩
    exact ⟨u, e i, by rw [← tE_simpleRoot, rep_tE]⟩

omit [Group W] in
/-- non-negativity. -/
theorem isNonneg_tE (e : B ≃ B') (a : B →₀ ℝ) : IsNonneg (tE e a) ↔ IsNonneg a := by
  constructor
  · intro h i
    have h2 := h (e i)
    rwa [tE_apply, Equiv.symm_apply_apply] at h2
  · intro h i'
    rw [tE_apply]
    exact h _

/-- positive roots. -/
theorem mem_positiveRoots_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ positiveRoots (cs.reindex e) ↔ a ∈ positiveRoots cs := by
  show (tE e a ∈ roots (cs.reindex e) ∧ IsNonneg (tE e a)) ↔ (a ∈ roots cs ∧ IsNonneg a)
  exact and_congr (mem_roots_tE cs e a) (isNonneg_tE e a)

end Rep

section Sys

variable {B B' W : Type} [Fintype B] [Fintype B'] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the almost positive roots. -/
theorem mem_aPos_tE (cs : CoxeterSystem M W) (e : B ≃ B') (a : B →₀ ℝ) :
    tE e a ∈ aPos (cs.reindex e) ↔ a ∈ aPos cs := by
  rw [F44.Bridge.mem_aPos, F44.Bridge.mem_aPos]
  refine or_congr (mem_positiveRoots_tE cs e a) ?_
  constructor
  · rintro ⟨i', h⟩
    exact ⟨e.symm i', (tE_eq_neg_simpleRoot e a _).mp (by rw [Equiv.apply_symm_apply]; exact h)⟩
  · rintro ⟨i, h⟩
    exact ⟨e i, (tE_eq_neg_simpleRoot e a i).mpr h⟩

omit [Fintype B] [Fintype B'] [Finite W] in

theorem col_tE {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') (b : Bool) (i : B) :
    (reindexCol χ e).colour (e i) = b ↔ χ.colour i = b := by
  show χ.colour (e.symm (e i)) = b ↔ χ.colour i = b
  rw [Equiv.symm_apply_apply]

omit [Fintype B] [Fintype B'] [Finite W] in
theorem multiset_noncommProd_congr {α : Type*} [Monoid α] {m1 m2 : Multiset α} (h : m1 = m2)
    (c1 : {x | x ∈ m1}.Pairwise Commute) (c2 : {x | x ∈ m2}.Pairwise Commute) :
    m1.noncommProd c1 = m2.noncommProd c2 := by
  subst h
  rfl

/-- the colour products. -/
theorem prod_reindexCol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (b : Bool) :
    (reindexCol χ e).prod b = χ.prod b := by
  have hS : (Finset.univ.filter fun i' : B' => (reindexCol χ e).colour i' = b) =
      (Finset.univ.filter fun i : B => χ.colour i = b).map e.toEmbedding := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      exact ⟨e.symm i', h, e.apply_symm_apply i'⟩
    · rintro ⟨i, h, rfl⟩
      exact (col_tE χ e b i).mpr h
  unfold Bicolouring.prod Finset.noncommProd
  apply multiset_noncommProd_congr
  rw [hS, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  show (cs.reindex e).simple (e i) = cs.simple i
  rw [CoxeterSystem.reindex_simple, Equiv.symm_apply_apply]

/-- the rotation. -/
theorem rphi_tE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (a : B →₀ ℝ) :
    Rphi (reindexCol χ e) (tE e a) = tE e (Rphi χ a) := by
  have c1 : (∃ i', (reindexCol χ e).colour i' = false ∧ tE e a = simpleRoot i') ↔
      ∃ i, χ.colour i = false ∧ a = simpleRoot i :=
    ex_tE (col_tE χ e false) (fun i => tE_eq_simpleRoot e a i)
  have c2 : (∃ i', (reindexCol χ e).colour i' = true ∧ tE e a = -simpleRoot i') ↔
      ∃ i, χ.colour i = true ∧ a = -simpleRoot i :=
    ex_tE (col_tE χ e true) (fun i => tE_eq_neg_simpleRoot e a i)
  unfold Rphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · rw [if_pos h1, if_pos (c1.mpr h1), map_neg]
  · rw [if_neg h1, if_neg (fun h => h1 (c1.mp h))]
    by_cases h2 : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [if_pos h2, if_pos (c2.mpr h2), map_neg]
    · rw [if_neg h2, if_neg (fun h => h2 (c2.mp h)), prod_reindexCol, prod_reindexCol, rep_tE]

/-- the reflection. -/
theorem sphi_tE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (a : B →₀ ℝ) :
    Sphi (reindexCol χ e) (tE e a) = tE e (Sphi χ a) := by
  have c1 : (∃ i', (reindexCol χ e).colour i' = false ∧ tE e a = -simpleRoot i') ↔
      ∃ i, χ.colour i = false ∧ a = -simpleRoot i :=
    ex_tE (col_tE χ e false) (fun i => tE_eq_neg_simpleRoot e a i)
  have c2 : (∃ i', (reindexCol χ e).colour i' = true ∧ (tE e a = simpleRoot i' ∨ tE e a = -simpleRoot i')) ↔
      ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i) :=
    ex_tE (col_tE χ e true) (fun i => or_congr (tE_eq_simpleRoot e a i) (tE_eq_neg_simpleRoot e a i))
  unfold Sphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [if_pos h1, if_pos (c1.mpr h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (c1.mp h))]
    by_cases h2 : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · rw [if_pos h2, if_pos (c2.mpr h2), map_neg]
    · rw [if_neg h2, if_neg (fun h => h2 (c2.mp h)), prod_reindexCol, rep_tE]

/-- the iterates of the rotation. -/
theorem rphi_iter_tE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (k : ℕ) :
    ∀ a : B →₀ ℝ, (Rphi (reindexCol χ e))^[k] (tE e a) = tE e ((Rphi χ)^[k] a) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro a
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rphi_tE]

/-- compatibility. -/
theorem compat_tE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (a b : B →₀ ℝ) :
    Compat (reindexCol χ e) (tE e a) (tE e b) ↔ Compat χ a b := by
  unfold Compat
  refine exists_congr fun k => ?_
  rw [rphi_iter_tE, rphi_iter_tE]
  exact ex_tE (fun i => tE_eq_neg_simpleRoot e _ i) (fun i => by rw [tE_apply, Equiv.symm_apply_apply])

/-- the points. -/
theorem xv_tE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (a : B →₀ ℝ) :
    xv (reindexCol χ e) (tE e a) = tE e (xv χ a) := by
  have hx := (F44.Bridge.xv_eq_iff cs χ a (xv χ a)).mp rfl
  rw [F44.Bridge.xv_eq_iff, prod_reindexCol, prod_reindexCol, rep_tE, ← map_sub (tE e), hx]

open Classical in
/-- the image of a set of roots. -/
noncomputable def tF (e : B ≃ B') (f : Finset (B →₀ ℝ)) : Finset (B' →₀ ℝ) := f.image (tE e)

open Classical in
/-- the preimage of a set of roots of the relabelled system. -/
noncomputable def tFinv (e : B ≃ B') (f' : Finset (B' →₀ ℝ)) : Finset (B →₀ ℝ) := f'.image (tE e).symm

omit [Fintype B] [Fintype B'] in
open Classical in
theorem mem_tF (e : B ≃ B') (f : Finset (B →₀ ℝ)) (a' : B' →₀ ℝ) : a' ∈ tF e f ↔ ∃ a ∈ f, tE e a = a' :=
  Finset.mem_image

omit [Fintype B] [Fintype B'] in
open Classical in
theorem mem_tFinv (e : B ≃ B') (f' : Finset (B' →₀ ℝ)) (a : B →₀ ℝ) :
    a ∈ tFinv e f' ↔ ∃ a' ∈ f', (tE e).symm a' = a :=
  Finset.mem_image

/-- the image of a compatible set. -/
theorem tF_mem_gammaC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') {f : Finset (B →₀ ℝ)}
    (hf : f ∈ gammaC χ) : tF e f ∈ gammaC (reindexCol χ e) := by
  rw [F44.Bridge.mem_gammaC_iff] at hf ⊢
  refine ⟨fun a' ha' => ?_, fun a' ha' b' hb' hab => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_tF e f a').mp ha'
    exact (mem_aPos_tE cs e a).mpr (hf.1 ha)
  · obtain ⟨a, ha, rfl⟩ := (mem_tF e f a').mp ha'
    obtain ⟨b, hb, rfl⟩ := (mem_tF e f b').mp hb'
    exact (compat_tE cs χ e a b).mpr (hf.2 a ha b hb (fun h => hab (by rw [h])))

/-- the preimage of a compatible set. -/
theorem tFinv_mem_gammaC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') {f' : Finset (B' →₀ ℝ)}
    (hf : f' ∈ gammaC (reindexCol χ e)) : tFinv e f' ∈ gammaC χ := by
  rw [F44.Bridge.mem_gammaC_iff] at hf ⊢
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨a', ha', rfl⟩ := (mem_tFinv e f' a).mp ha
    refine (mem_aPos_tE cs e _).mp ?_
    rw [(tE e).apply_symm_apply]
    exact hf.1 ha'
  · obtain ⟨a', ha', rfl⟩ := (mem_tFinv e f' a).mp ha
    obtain ⟨b', hb', rfl⟩ := (mem_tFinv e f' b).mp hb
    refine (compat_tE cs χ e _ _).mp ?_
    rw [(tE e).apply_symm_apply, (tE e).apply_symm_apply]
    exact hf.2 a' ha' b' hb' (fun h => hab (by rw [h]))

/-- the vertex map of the relabelling. -/
noncomputable def tV (e : B ≃ B') (v : CPFVtx B) : CPFVtx B' := ⟨tE e v.root, tE e v.pt⟩

omit [Fintype B] [Fintype B'] in
theorem tV_inj (e : B ≃ B') {v v' : CPFVtx B} (h : tV e v = tV e v') : v = v' := by
  obtain ⟨a, y⟩ := v
  obtain ⟨a', y'⟩ := v'
  have h1 : tE e a = tE e a' := congrArg CPFVtx.root h
  have h2 : tE e y = tE e y' := congrArg CPFVtx.pt h
  rw [(tE e).injective h1, (tE e).injective h2]

omit [Fintype B] [Fintype B'] in
theorem tV_surj (e : B ≃ B') (v' : CPFVtx B') : tV e ⟨(tE e).symm v'.root, (tE e).symm v'.pt⟩ = v' := by
  obtain ⟨a', y'⟩ := v'
  show (⟨tE e ((tE e).symm a'), tE e ((tE e).symm y')⟩ : CPFVtx B') = ⟨a', y'⟩
  rw [(tE e).apply_symm_apply, (tE e).apply_symm_apply]

/-- the image of a standard vertex. -/
theorem tV_face (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (u : W) (a : B →₀ ℝ) :
    tV e ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ⟨tE e a, F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (xv (reindexCol χ e) (tE e a))⟩ := by
  show (⟨tE e a, tE e (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))⟩ : CPFVtx B') = _
  rw [xv_tE, rep_tE]

/-- vertices. -/
theorem tV_mem_verts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (v : CPFVtx B) :
    tV e v ∈ verts (cpf (cs.reindex e) (reindexCol χ e)) ↔ v ∈ verts (cpf cs χ) := by
  rw [F44.Vert.mem_verts_cpf, F44.Vert.mem_verts_cpf]
  refine and_congr (mem_aPos_tE cs e v.root) (exists_congr fun u => ?_)
  show tE e v.pt = F16.CoxeterSystem.geometricRepresentation (cs.reindex e) u (xv (reindexCol χ e) (tE e v.root)) ↔
    v.pt = F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root)
  rw [xv_tE, rep_tE]
  exact (tE e).injective.eq_iff

/-- faces. -/
theorem image_tV_mem_cpf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') (t : Finset (CPFVtx B)) :
    t.image (tV e) ∈ cpf (cs.reindex e) (reindexCol χ e) ↔ t ∈ cpf cs χ := by
  rw [F44.Bridge.mem_cpf_iff, F44.Bridge.mem_cpf_iff]
  constructor
  · rintro ⟨f', hf', u, hu⟩
    refine ⟨tFinv e f', tFinv_mem_gammaC cs χ e hf', u, fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨a', ha', h⟩ := (hu (tV e v)).mp (Finset.mem_image_of_mem (tV e) hv)
      have hE : tE e ((tE e).symm a') = a' := (tE e).apply_symm_apply a'
      refine ⟨(tE e).symm a', (mem_tFinv e f' _).mpr ⟨a', ha', rfl⟩, tV_inj e ?_⟩
      rw [tV_face, hE]
      exact h
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨a', ha', rfl⟩ := (mem_tFinv e f' a).mp ha
      have hE : tE e ((tE e).symm a') = a' := (tE e).apply_symm_apply a'
      have h1 : tV e ⟨(tE e).symm a', F16.CoxeterSystem.geometricRepresentation cs u (xv χ ((tE e).symm a'))⟩ ∈
          t.image (tV e) := by
        rw [tV_face, hE]
        exact (hu _).mpr ⟨a', ha', rfl⟩
      obtain ⟨v0, hv0, h0⟩ := Finset.mem_image.mp h1
      have h2 := tV_inj e h0
      rw [← h2]
      exact hv0
  · rintro ⟨f, hf, u, hu⟩
    refine ⟨tF e f, tF_mem_gammaC cs χ e hf, u, fun v' => ?_⟩
    constructor
    · intro hv'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨a, ha, rfl⟩ := (hu v).mp hv
      exact ⟨tE e a, (mem_tF e f _).mpr ⟨a, ha, rfl⟩, (tV_face cs χ e u a).symm⟩
    · rintro ⟨a', ha', rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_tF e f a').mp ha'
      rw [← tV_face cs χ e u a]
      exact Finset.mem_image_of_mem (tV e) ((hu _).mpr ⟨a, ha, rfl⟩)

/-- `Ψ` on the vertex sets. -/
theorem tV_bijOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') :
    Set.BijOn (tV e) (verts (cpf cs χ) : Set (CPFVtx B))
      (verts (cpf (cs.reindex e) (reindexCol χ e)) : Set (CPFVtx B')) := by
  refine ⟨fun v hv => ?_, fun _ _ _ _ h => tV_inj e h, fun v' hv' => ?_⟩
  · exact Finset.mem_coe.mpr ((tV_mem_verts cs χ e v).mpr (Finset.mem_coe.mp hv))
  · refine ⟨⟨(tE e).symm v'.root, (tE e).symm v'.pt⟩, Finset.mem_coe.mpr ((tV_mem_verts cs χ e _).mp ?_),
      tV_surj e v'⟩
    rw [tV_surj]
    exact Finset.mem_coe.mp hv'

/-- the relabelled `CPF` is a coordinate model of `CPF`. -/
theorem cpfModel_reindex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B') :
    CpfModel cs χ (cpf (cs.reindex e) (reindexCol χ e)) (tV e) where
  complex := F44.Bridge.cpf_isComplex (cs.reindex e) (reindexCol χ e)
  bij := tV_bijOn cs χ e
  face := fun t _ => (image_tV_mem_cpf cs χ e t).symm

/-- `F ∘ w` is modelled by `F ∘ w` of the relabelled system. -/
theorem modelsT_reindex (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : B ≃ B')
    (F : Refl) (w : W) : ModelsT cs χ (tV e) F w (Tmap (reindexCol χ e) F w) := by
  intro v hv
  have hwv : act cs w v ∈ verts (cpf cs χ) :=
    Finset.mem_coe.mp ((F18.OptApi.isSimpAut_act cs χ w).1.mapsTo (Finset.mem_coe.mpr hv))
  have hact : act (cs.reindex e) w (tV e v) = tV e (act cs w v) :=
    congrArg (CPFVtx.mk (tE e v.root)) (rep_tE cs e w v.pt)
  show tV e (Fx χ F (act cs w v)) = Fx (reindexCol χ e) F (act (cs.reindex e) w (tV e v))
  rw [hact]
  generalize act cs w v = z at hwv ⊢
  have hz' : tV e z ∈ verts (cpf (cs.reindex e) (reindexCol χ e)) := (tV_mem_verts cs χ e z).mpr hwv
  cases F with
  | S =>
    show tV e (Sx χ z) = Sx (reindexCol χ e) (tV e z)
    rw [F44.SLift.slift cs χ z hwv, F44.SLift.slift (cs.reindex e) (reindexCol χ e) (tV e z) hz']
    dsimp only [tV]
    rw [sphi_tE]
    exact congrArg (CPFVtx.mk _)
      (ite_tE (ex_tE (col_tE χ e false) (fun i => tE_eq_neg_simpleRoot e z.root i)) z.pt)
  | SR =>
    show tV e (SRx χ z) = SRx (reindexCol χ e) (tV e z)
    rw [(F44.RLift.rlift cs χ (F44.OptApi.levelsL1_at cs hirr χ) z hwv).2,
      (F44.RLift.rlift (cs.reindex e) (reindexCol χ e)
        (F44.OptApi.levelsL1_at (cs.reindex e) (irr_reindex M e hirr) (reindexCol χ e)) (tV e z) hz').2]
    dsimp only [tV]
    rw [rphi_tE, sphi_tE]
    exact congrArg (CPFVtx.mk _)
      (ite_tE (ex_tE (col_tE χ e true) (fun i => tE_eq_neg_simpleRoot e z.root i)) z.pt)

end Sys

theorem relabel : RELABEL := by
  intro B B' W _ _ _ _ M _ _ cs e hirr χ F w
  exact (cpfModel_reindex cs χ e).simpIso hirr F w (Tmap (reindexCol χ e) F w)
    (modelsT_reindex cs hirr χ e F w)

end RELABELAux

theorem unitProof_RELABEL : UCore.RELABEL := by
  exact RELABELAux.relabel
