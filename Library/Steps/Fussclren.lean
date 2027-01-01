/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanone
public import Library.StepsL1l.M102
public import Library.Steps.Fussi2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # The fan of the clusters and a new naming of the nodes of the diagram

`e : B ≃ B'` renames the nodes. The complex `CPF^(m)(W)`, the rays and the fan of the system `cs` go to those of the system `cs.reindex e`. -/

namespace FUSSCLASS

open F1 F16 F74 FUSS P1OF ROTCM FUSSRAY FUSSRED RELABELAux UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

set_option linter.unusedSectionVars false

section Re
variable {B B' W : Type} [Fintype B] [Fintype B'] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B ≃ B')

theorem order_re : (reindexCol χ e).order = χ.order := by
  unfold Bicolouring.order; rw [prod_reindexCol, prod_reindexCol]

theorem col_re (b : Bool) (i : B) : (reindexCol χ e).colour (e i) = b ↔ χ.colour i = b := col_tE χ e b i

include cs in
theorem fund_re (i : B) : TWM.fundW (M.reindex e) (e i) = tE e (TWM.fundW M i) := by
  classical
  have h : ∀ y : B' →₀ ℝ, F16.CoxeterMatrix.geometricForm (M.reindex e) y (TWM.fundW (M.reindex e) (e i)) = F16.CoxeterMatrix.geometricForm (M.reindex e) y (tE e (TWM.fundW M i)) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv]
    | single j r =>
      obtain ⟨j, rfl⟩ := e.surjective j
      have h1 := FUSSI2.weight_pair (cs.reindex e) (e i) (e j)
      have h2 := FUSSI2.weight_pair cs i j
      have h3 : F16.CoxeterMatrix.geometricForm (M.reindex e) (simpleRoot (e j)) (tE e (TWM.fundW M i)) = if j = i then 1 / 2 else 0 := by rw [form_tE]; exact h2
      have h4 : (Finsupp.single (e j) r : B' →₀ ℝ) = r • simpleRoot (e j) := by simp [simpleRoot]
      rw [h4, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h3]
      congr 1
      refine h1.trans ?_
      simp only [e.injective.eq_iff]
  have co : ∀ (k : B') (y : B' →₀ ℝ), 2 * F16.CoxeterMatrix.geometricForm (M.reindex e) y (TWM.fundW (M.reindex e) k) = y k := by
    intro k y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply, mul_add, hu, hv]; rfl
    | single j r =>
      have h1 : F16.CoxeterMatrix.geometricForm (M.reindex e) (simpleRoot j) (TWM.fundW (M.reindex e) k) = if j = k then 1 / 2 else 0 := FUSSI2.weight_pair (cs.reindex e) k j
      have h4 : (Finsupp.single j r : B' →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
      rw [Finsupp.single_apply, h4, map_smul, LinearMap.smul_apply, h1, smul_eq_mul]
      split_ifs <;> ring
  ext k
  have h5 := h (TWM.fundW (M.reindex e) k)
  rw [F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm _ (tE e _)] at h5
  rw [← co k, ← co k (tE e _), h5]

theorem lam_re (x : B →₀ ℝ) : TWU.lamV (reindexCol χ e) (tE e x) = tE e (TWU.lamV χ x) := by
  unfold TWU.lamV
  rw [show tE e x = Finsupp.equivMapDomain e x from rfl, Finsupp.sum_equivMapDomain, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, fund_re cs e i]
  congr 2
  unfold TWU.epsCol
  have : (reindexCol χ e).colour (e i) = χ.colour i := (col_re cs χ e _ i).2 rfl
  rw [this]

theorem ex1 (b : Bool) (x : B →₀ ℝ) : (∃ j, (reindexCol χ e).colour j = b ∧ tE e x = simpleRoot j) ↔ ∃ j, χ.colour j = b ∧ x = simpleRoot j :=
  ex_tE (col_tE χ e b) fun i => tE_eq_simpleRoot e x i

theorem ex2 (b : Bool) (x : B →₀ ℝ) : (∃ j, (reindexCol χ e).colour j = b ∧ tE e x = -simpleRoot j) ↔ ∃ j, χ.colour j = b ∧ x = -simpleRoot j :=
  ex_tE (col_tE χ e b) fun i => tE_eq_neg_simpleRoot e x i

theorem RP_re (x : B →₀ ℝ) : RP (reindexCol χ e) (tE e x) = tE e (RP χ x) := by
  unfold RP
  simp only [ex1, ex2, prod_reindexCol, rep_tE]
  split_ifs <;> simp

/-- the map of the labels -/
noncomputable def lb (a : (B →₀ ℝ) × ℕ) : (B' →₀ ℝ) × ℕ := (tE e a.1, a.2)

omit [Fintype B] [Fintype B'] in
theorem lb_inj : Function.Injective (lb (B := B) e) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext ((tE e).injective h1) h2

omit [Fintype B] [Fintype B'] in
theorem lb_surj : Function.Surjective (lb (B := B) e) := fun a => ⟨((tE e).symm a.1, a.2), Prod.ext ((tE e).apply_symm_apply _) rfl⟩

theorem rotP_re (m : ℕ) (a : (B →₀ ℝ) × ℕ) : rotP (reindexCol χ e) m (lb e a) = lb e (rotP χ m a) := by
  have h1 : ((lb e a).1 ∈ positiveRoots (cs.reindex e) ∧ (lb e a).2 < m) ↔ (a.1 ∈ positiveRoots cs ∧ a.2 < m) := and_congr (mem_positiveRoots_tE cs e a.1) Iff.rfl
  unfold rotP
  by_cases h : a.1 ∈ positiveRoots cs ∧ a.2 < m
  · rw [ite_eq_left h, ite_eq_left (h1.2 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.1 h')]; exact Prod.ext (RP_re cs χ e a.1) rfl

theorem rotP_it (m n : ℕ) (a : (B →₀ ℝ) × ℕ) : (rotP (reindexCol χ e) m)^[n] (lb e a) = lb e ((rotP χ m)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rotP_re]

theorem compat_re (m : ℕ) (a b : (B →₀ ℝ) × ℕ) : CompatP (reindexCol χ e) m (lb e a) (lb e b) ↔ CompatP χ m a b := by
  unfold CompatP
  refine exists_congr fun n => ?_
  rw [rotP_it, rotP_it, ← e.exists_congr_right]
  refine exists_congr fun i => and_congr ?_ ?_
  · unfold lb; rw [Prod.ext_iff, Prod.ext_iff]; exact and_congr (tE_eq_neg_simpleRoot e _ i) Iff.rfl
  · unfold lb; dsimp only; rw [tE_apply, Equiv.symm_apply_apply]

theorem labels_re (m : ℕ) (a : (B →₀ ℝ) × ℕ) : lb e a ∈ labelsM (cs.reindex e) m ↔ a ∈ labelsM cs m := by
  classical
  unfold labelsM
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  unfold lb
  rw [mem_aPos_tE, mem_positiveRoots_tE]

theorem gamma_re (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) : f.map ⟨lb e, lb_inj e⟩ ∈ gammaP (reindexCol χ e) m ↔ f ∈ gammaP χ m := by
  classical
  unfold gammaP
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
  simp only [Finset.subset_iff, Finset.forall_mem_map, Function.Embedding.coeFn_mk, labels_re, compat_re, (lb_inj e).ne_iff]

theorem inSlice_re (s : ℕ) (b : B →₀ ℝ) : InSlice (reindexCol χ e) s (tE e b) ↔ InSlice χ s b := by
  unfold InSlice
  rw [order_re, prod_reindexCol, prod_reindexCol, ← e.exists_congr_right]
  simp only [col_re, ← tE_simpleRoot, rep_tE, (tE e).injective.eq_iff]

theorem slice_re (b : B →₀ ℝ) : sliceOf (reindexCol χ e) (tE e b) = sliceOf χ b := by
  unfold sliceOf; simp only [inSlice_re]

theorem pos_re (m : ℕ) (a : (B →₀ ℝ) × ℕ) : pos (reindexCol χ e) m (lb e a) = pos χ m a := by
  unfold pos lb
  simp only [ex2, order_re, slice_re]
  congr

/-- the map of the vertices -/
noncomputable def vm (v : FussVtx B) : FussVtx B' := ⟨tE e v.root, v.colour, tE e v.pt⟩

omit [Fintype B] [Fintype B'] in
theorem vm_inj : Function.Injective (vm (B := B) e) := fun a b h => by
  cases a; cases b
  simp only [vm, FussVtx.mk.injEq, (tE e).injective.eq_iff] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

omit [Fintype B] [Fintype B'] in
theorem vm_surj : Function.Surjective (vm (B := B) e) := fun a =>
  ⟨⟨(tE e).symm a.root, a.colour, (tE e).symm a.pt⟩, by simp [vm]⟩

theorem phase_re (m : ℕ) (v : FussVtx B) : phase (reindexCol χ e) m (vm e v) = phase χ m v := by
  unfold phase
  have h1 : pos (reindexCol χ e) m ((vm e v).root, (vm e v).colour) = pos χ m (v.root, v.colour) := pos_re cs χ e m (v.root, v.colour)
  have h2 : turns (reindexCol χ e) m (vm e v) = turns χ m v := by
    unfold turns vm; simp only [ex2]
    congr
  rw [h1, h2, order_re]

/-- the map of `V ⊗ ℂ` -/
noncomputable def E2 : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] ((B' →₀ ℝ) × (B' →₀ ℝ)) := LinearEquiv.prodCongr (tE e) (tE e)

theorem ray_re (m : ℕ) (b : Bool) (v : FussVtx B) : ray (reindexCol χ e) m b (vm e v) = E2 e (ray χ m b v) := by
  unfold ray
  rw [phase_re, order_re, rotL_apply, rotL_apply]
  change _ = (tE e _, tE e _)
  simp only [map_sub, map_add, map_smul, map_zero]; rfl

theorem pf_re (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) : pf (reindexCol χ e) (f.map ⟨lb e, lb_inj e⟩) z = (pf χ f z).image (vm e) := by
  classical
  unfold pf
  ext v
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by unfold vm lamL lb; dsimp only; rw [lam_re, rep_tE]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by unfold vm lamL lb; dsimp only; rw [lam_re, rep_tE]⟩

theorem cpfL_re (m : ℕ) (s : Finset (FussVtx B)) : s.image (vm e) ∈ cpfL (cs.reindex e) (reindexCol χ e) m ↔ s ∈ cpfL cs χ m := by
  classical
  unfold cpfL
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, z, hf, h⟩
    obtain ⟨g, rfl⟩ : ∃ g : Finset ((B →₀ ℝ) × ℕ), f = g.map ⟨lb e, lb_inj e⟩ := by
      refine ⟨f.preimage (lb e) (lb_inj e).injOn, ?_⟩
      ext a; obtain ⟨a, rfl⟩ := lb_surj e a
      simp
    refine ⟨g, z, (gamma_re cs χ e m g).1 hf, ?_⟩
    rw [pf_re] at h
    exact Finset.image_injective (vm_inj e) h
  · rintro ⟨f, z, hf, rfl⟩
    exact ⟨_, z, (gamma_re cs χ e m f).2 hf, pf_re cs χ e f z⟩

/-- the map of the vertices of the two copies -/
noncomputable def cm (a : Cop Bool (FussVtx B)) : Cop Bool (FussVtx B') := ⟨a.cp, vm e a.vx⟩

omit [Fintype B] [Fintype B'] in
theorem cm_inj : Function.Injective (cm (B := B) e) := fun a b h => by
  cases a; cases b
  simp only [cm, Cop.mk.injEq, (vm_inj e).eq_iff] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

omit [Fintype B] [Fintype B'] in
theorem cm_surj : Function.Surjective (cm (B := B) e) := fun a => by
  obtain ⟨v, hv⟩ := vm_surj e a.vx
  exact ⟨⟨a.cp, v⟩, by cases a; simp only [cm]; rw [hv]⟩

/-- **the fan of `cs` goes to the fan of `cs.reindex e`** -/
theorem isFan_re {m : ℕ} {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (h : FANONE.IsFan cs χ m Φ) :
    FANONE.IsFan (cs.reindex e) (reindexCol χ e) m (Φ.image fun c => c.image (cm e)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have hE : IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => E2 e (ray χ m a.cp a.vx)) Φ := by
    have co : ∀ c : Finset (Cop Bool (FussVtx B)), coneOf (fun a => E2 e (ray χ m a.cp a.vx)) c = E2 e '' coneOf (fun a => ray χ m a.cp a.vx) c := fun c => by
      ext z; constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨_, ⟨l, hl, rfl⟩, by rw [map_sum]; simp only [map_smul]⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨l, hl, by rw [map_sum]; simp only [map_smul]⟩
    refine ⟨h1, fun _ _ _ _ => trivial, fun c hc => ?_, fun c hc c' hc' => ?_, fun z _ => ?_⟩
    · exact (h3 c hc).map' (E2 e).toLinearMap (LinearMap.ker_eq_bot.2 (E2 e).injective)
    · rw [co, co, co, ← Set.image_inter (E2 e).injective, h4 c hc c' hc']
    · obtain ⟨c, hc, hz⟩ := h5 ((E2 e).symm z) trivial
      exact ⟨c, hc, by rw [co]; exact ⟨_, hz, (E2 e).apply_symm_apply z⟩⟩
  refine ⟨FANONE.move (cm_inj e) hE fun c _ a _ => ray_re cs χ e m a.cp a.vx, fun b s => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : Finset (FussVtx B), s = t.image (vm e) := by
    refine ⟨s.preimage (vm e) (vm_inj e).injOn, ?_⟩
    ext a; obtain ⟨a, rfl⟩ := vm_surj e a
    simp [(vm_inj e).eq_iff]
  rw [cpfL_re, ← h6 b t, Finset.image_image, show (Cop.mk b ∘ vm e) = cm e ∘ Cop.mk b from rfl, ← Finset.image_image]
  exact (Finset.image_injective (cm_inj e)).mem_finset_image

end Re
end FUSSCLASS
