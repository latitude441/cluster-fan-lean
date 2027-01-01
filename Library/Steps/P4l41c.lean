/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L41C

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Lemma 4.1 (c).** For every finite irreducible Coxeter system with a colouring (`Q`) and every `w` with no real
eigenvalue on `V`: (1) `Z(w)`, the roots orthogonal to `Fix(w) ∪ Fix(-w)`, is the whole root system `Φ`; (2) `b(w) = 1`
exactly when the Coxeter graph of `W` (on the simple roots) has a node `b` with three neighbours whose three arms (the
components of the graph without `b`) have an odd number of nodes each. -/
def UNIT_P4L41C : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) →
      RP Q {x | grp Q w x = x ∨ grp Q w x = -x} = roots Q.cs ∧
      (bw Q w = 1 ↔
        ∃ b : Q.B, OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (simpleRoot b))

end P4L41C

namespace P4L41CAux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem fpos (Q : CoxFactor) (x : Q.B →₀ ℝ) (hx : x ≠ 0) : 0 < F16.CoxeterMatrix.geometricForm Q.M x x :=
  F16.Glue.geometricForm_pos Q.cs x hx

theorem g_one (Q : CoxFactor) (x : Q.B →₀ ℝ) : grp Q 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply Q.cs x

/-- (c1) No real eigenvalue: the roots orthogonal to `Fix(w) ∪ Fix(-w)` are all roots. -/
theorem rp_eq (Q : CoxFactor) (w : Q.G) (h : ∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) :
    RP Q {x | grp Q w x = x ∨ grp Q w x = -x} = roots Q.cs := by
  ext g
  constructor
  · rintro ⟨hg, -⟩
    exact hg
  · intro hg
    refine ⟨hg, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rcases hx with h1 | h1
      · exact h 1 x (by rw [one_smul]; exact h1)
      · exact h (-1) x (by rw [neg_one_smul]; exact h1)
    subst hx0
    simp [bf]

theorem ps_mem (Q : CoxFactor) (g : Q.B →₀ ℝ) : g ∈ PS Q 1 (roots Q.cs) ↔ IsPosRoot Q g := by
  constructor
  · rintro ⟨-, h⟩
    rwa [inv_one, g_one] at h
  · intro h
    exact ⟨h.1, by rwa [inv_one, g_one]⟩

theorem simple_pos (Q : CoxFactor) (i : Q.B) : IsPosRoot Q (simpleRoot i) := by
  refine ⟨F16.Glue.simpleRoot_mem_roots Q.cs i, fun j => ?_⟩
  simp only [simpleRoot, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- A positive root supported on one simple root is that simple root. -/
theorem pos_root_simple (Q : CoxFactor) (β : Q.B →₀ ℝ) (i : Q.B) (hβ : IsPosRoot Q β)
    (hz : ∀ j, j ≠ i → β j = 0) : β = simpleRoot i := by
  obtain ⟨w', k, hk⟩ := hβ.1
  have h1 := F16.Glue.geometricForm_root_self Q.cs w' k
  rw [hk] at h1
  have hβe : β = β i • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [simpleRoot]
    · simp [simpleRoot, Finsupp.single_apply, Ne.symm hj, hz j hj]
  rw [hβe] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at h1
  have hnn := hβ.2 i
  have h2 : β i = 1 := by nlinarith
  rw [hβe, h2, one_smul]

/-- The simple elements of the positive roots are the simple roots. -/
theorem smp_eq (Q : CoxFactor) : Smp Q (PS Q 1 (roots Q.cs)) = Set.range simpleRoot := by
  ext a
  constructor
  · rintro ⟨haP, hns⟩
    by_contra hne
    apply hns
    have hpos := (ps_mem Q a).1 haP
    have hsum : a = ∑ j ∈ a.support, (⟨a j, hpos.2 j⟩ : NNReal) • simpleRoot j := by
      conv_lhs => rw [← Finsupp.sum_single a]
      unfold Finsupp.sum
      apply Finset.sum_congr rfl
      intro j _
      rw [show ((⟨a j, hpos.2 j⟩ : NNReal) • simpleRoot j) = (a j) • simpleRoot j from rfl]
      simp [simpleRoot]
    have hmem : (∑ j ∈ a.support, (⟨a j, hpos.2 j⟩ : NNReal) • simpleRoot j) ∈
        Submodule.span NNReal (PS Q 1 (roots Q.cs) \ {a}) := by
      refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩))
      · exact (ps_mem Q _).2 (simple_pos Q j)
      · intro h
        exact hne ⟨j, h⟩
    rw [← hsum] at hmem
    exact hmem
  · rintro ⟨i, rfl⟩
    refine ⟨(ps_mem Q _).2 (simple_pos Q i), fun hmem => ?_⟩
    have key : ∀ v ∈ Submodule.span NNReal (PS Q 1 (roots Q.cs) \ {simpleRoot i}),
        (∀ j, 0 ≤ v j) ∧ ((∀ j, j ≠ i → v j = 0) → v i = 0) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨hxP, hxne⟩ := hx
        have hpos := (ps_mem Q x).1 hxP
        refine ⟨hpos.2, fun hz => ?_⟩
        exact absurd (pos_root_simple Q x i hpos hz) hxne
      | zero => exact ⟨fun j => by simp, fun _ => by simp⟩
      | add x y _ _ hx hy =>
        have hxz : (∀ j, j ≠ i → (x + y) j = 0) → ∀ j, j ≠ i → x j = 0 := fun hz j hj => by
          have := hz j hj
          simp only [Finsupp.add_apply] at this
          linarith [hx.1 j, hy.1 j]
        have hyz : (∀ j, j ≠ i → (x + y) j = 0) → ∀ j, j ≠ i → y j = 0 := fun hz j hj => by
          have := hz j hj
          simp only [Finsupp.add_apply] at this
          linarith [hx.1 j, hy.1 j]
        refine ⟨fun j => by simp only [Finsupp.add_apply]; linarith [hx.1 j, hy.1 j], fun hz => ?_⟩
        simp only [Finsupp.add_apply]
        rw [hx.2 (hxz hz), hy.2 (hyz hz), add_zero]
      | smul c x _ hx =>
        have hc : ∀ j, (c • x) j = (c : ℝ) * x j := fun j => by
          show ((c : ℝ) • x) j = _
          rw [Finsupp.smul_apply, smul_eq_mul]
        refine ⟨fun j => by rw [hc]; exact mul_nonneg c.2 (hx.1 j), fun hz => ?_⟩
        rw [hc]
        by_cases hc0 : (c : ℝ) = 0
        · rw [hc0, zero_mul]
        · have hx0 : ∀ j, j ≠ i → x j = 0 := fun j hj => by
            have := hz j hj
            rw [hc] at this
            exact (mul_eq_zero.1 this).resolve_left hc0
          rw [hx.2 hx0, mul_zero]
    have := (key _ hmem).2 (fun j hj => by simp [simpleRoot, Finsupp.single_apply, Ne.symm hj])
    simp [simpleRoot] at this

theorem zs_eq (Q : CoxFactor) (w : Q.G) (h : ∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) :
    Zs Q w = Set.range simpleRoot := by
  unfold Zs
  rw [rp_eq Q w h, smp_eq Q]

theorem adj_jn (Q : CoxFactor) {u v : Q.B} (h : (coxeterGraph Q.M).Adj u v) :
    Jn Q (simpleRoot u) (simpleRoot v) := by
  rw [coxeterGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, hm⟩ := h
  have hm2 : Q.M u v ≠ 2 := by
    rcases hm with h2 | h2
    · exact h2
    · rwa [Q.M.symmetric] at h2
  refine ⟨fun e => hne (Finsupp.single_left_injective one_ne_zero e), ?_⟩
  unfold bf
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h0 := F16.Glue.coxeterMatrix_ne_zero Q.cs u v
  have h1 : Q.M u v ≠ 1 := Q.M.off_diagonal u v hne
  have h3 : (3 : ℝ) ≤ (Q.M u v : ℝ) := by
    have : 3 ≤ Q.M u v := by omega
    exact_mod_cast this
  have hcos : 0 < Real.cos (Real.pi / (Q.M u v : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / (Q.M u v : ℝ) := div_pos Real.pi_pos (by linarith)
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
  exact neg_ne_zero.2 (ne_of_gt hcos)

/-- `W` irreducible: the simple roots form one component. -/
theorem simple_comp (Q : CoxFactor) : IsCompS Q (Set.range simpleRoot) (Set.range simpleRoot) := by
  refine ⟨subset_rfl, ⟨simpleRoot Q.irr.1.some, ⟨_, rfl⟩⟩, fun x _ y hy _ => hy, ?_⟩
  intro D hDS hne hcl
  obtain ⟨d, hd⟩ := hne
  obtain ⟨a, rfl⟩ := hDS hd
  apply Set.Subset.antisymm hDS
  rintro _ ⟨z, rfl⟩
  have step : ∀ u v, (coxeterGraph Q.M).Adj u v → simpleRoot u ∈ D → simpleRoot v ∈ D :=
    fun u v huv hu => hcl _ hu _ ⟨v, rfl⟩ (adj_jn Q huv)
  have walk : ∀ {u v : Q.B} (p : (coxeterGraph Q.M).Walk u v), simpleRoot u ∈ D → simpleRoot v ∈ D := by
    intro u v p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (step _ _ h hu)
  exact walk (Q.irr.2.preconnected a z).some hd

/-- A vector orthogonal to every simple root is `0`. -/
theorem orth_simple_zero (Q : CoxFactor) (x : Q.B →₀ ℝ)
    (hx : ∀ c ∈ Set.range (simpleRoot : Q.B → Q.B →₀ ℝ), bf Q c x = 0) : x = 0 := by
  have hz : (F16.CoxeterMatrix.geometricForm Q.M) x = 0 := by
    apply Finsupp.lhom_ext
    intro j t
    rw [LinearMap.zero_apply, ← Finsupp.smul_single_one, map_smul, F16.Glue.geometricForm_comm]
    have := hx (simpleRoot j) ⟨j, rfl⟩
    unfold bf simpleRoot at this
    rw [this, smul_zero]
  by_contra hne
  have := fpos Q x hne
  have e : F16.CoxeterMatrix.geometricForm Q.M x x = 0 := by
    rw [hz, LinearMap.zero_apply]
  linarith

theorem bw_iff (Q : CoxFactor) (w : Q.G) (h : ∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) :
    bw Q w = 1 ↔ ∃ b : Q.B, OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (simpleRoot b) := by
  have hz := zs_eq Q w h
  constructor
  · intro h1
    rcases HXRHOPAux.bw_cases Q w with ⟨h0, -⟩ | ⟨-, C, b, hb⟩
    · omega
    · rw [hz] at hb
      obtain ⟨hshape, -⟩ := hb
      have hbC : b ∈ C := hshape.2.1
      have hCS : C = Set.range simpleRoot :=
        HXRHOPAux.comp_eq Q _ C _ b hshape.1 (simple_comp Q) hbC (hshape.1.1 hbC)
      obtain ⟨i, rfl⟩ := hshape.1.1 hbC
      refine ⟨i, ?_⟩
      rw [hCS] at hshape
      exact hshape
  · rintro ⟨i, hi⟩
    have hodd : OddAt Q (Zs Q w) (Set.range simpleRoot) w (simpleRoot i) := by
      rw [hz]
      refine ⟨hi, w, fun x hx => ?_, fun c _ => rfl⟩
      rw [orth_simple_zero Q x hx, map_zero]
    rcases HXRHOPAux.bw_cases Q w with ⟨-, hn⟩ | ⟨h1, -⟩
    · exact absurd ⟨_, _, hodd⟩ hn
    · exact h1

end P4L41CAux

theorem P4L41C.unitProof_P4L41C : P4L41C.UNIT_P4L41C :=
  fun Q w h => ⟨P4L41CAux.rp_eq Q w h, P4L41CAux.bw_iff Q w h⟩
