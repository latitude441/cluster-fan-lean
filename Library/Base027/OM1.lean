/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue
public import Library.Base027.Defs
public import Library.Base027.OM1AuxBasic
public import Library.Base027.OM1AuxFrame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace OM1

section Graph

theorem exists_two_steps {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : 2 ≤ p.length) :
    ∃ (v u : V) (h1 : G.Adj a v) (h2 : G.Adj v u) (r : G.Walk u b),
      p = SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 r) := by
  match p, hp with
  | .nil, hp => simp at hp
  | .cons _ .nil, hp => simp at hp
  | .cons h1 (.cons h2 r), _ => exact ⟨_, _, h1, h2, r, rfl⟩

end Graph

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_localWeight [Finite W] (cs : CoxeterSystem M W) (K1 : Set B) (k0 : B) (hk0 : k0 ∈ K1) :
    ∃ lam ∈ Submodule.span ℝ (simpleRoot '' K1),
      2 * CoxeterMatrix.geometricForm M (simpleRoot k0) lam = 1 ∧
        ∀ j ∈ K1, j ≠ k0 → CoxeterMatrix.geometricForm M (simpleRoot j) lam = 0 := by
  classical
  haveI := Glue.finite_index cs
  haveI : Fintype B := Fintype.ofFinite B
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Submodule.span ℝ (simpleRoot '' K1) →ₗ[ℝ] (K1 → ℝ),
      ∀ (μ : Submodule.span ℝ (simpleRoot '' K1)) (j : K1),
        Φ μ j = CoxeterMatrix.geometricForm M (simpleRoot (j : B)) (μ : B →₀ ℝ) :=
    ⟨LinearMap.pi (fun j : K1 =>
      (CoxeterMatrix.geometricForm M (simpleRoot (j : B))).comp (Submodule.span ℝ (simpleRoot '' K1)).subtype),
      fun _ _ => rfl⟩
  have hker : ∀ μ, Φ μ = 0 → μ = 0 := by
    intro μ hμ
    have h1 : ∀ j ∈ K1, CoxeterMatrix.geometricForm M (simpleRoot j) (μ : B →₀ ℝ) = 0 := by
      intro j hj
      have h0 := congrFun hμ ⟨j, hj⟩
      rw [hΦ] at h0
      exact h0
    have h2 : CoxeterMatrix.geometricForm M (μ : B →₀ ℝ) (μ : B →₀ ℝ) = 0 := by
      have h3 := OM1Aux.eq_on_span (CoxeterMatrix.geometricForm M (μ : B →₀ ℝ)) 0
        (fun j hj => by rw [LinearMap.zero_apply, Glue.geometricForm_comm]; exact h1 j hj) μ.2
      rwa [LinearMap.zero_apply] at h3
    exact Submodule.coe_eq_zero.mp (OM1Aux.eq_zero_of_form_self_eq_zero cs h2)
  have hinj : Function.Injective Φ := by
    intro μ ν h
    have h1 : Φ (μ - ν) = 0 := by
      have h2 := map_sub Φ μ ν
      rw [h, sub_self] at h2
      exact h2
    exact sub_eq_zero.mp (hker _ h1)
  have hdim : Module.finrank ℝ (Submodule.span ℝ (simpleRoot '' K1)) = Module.finrank ℝ (K1 → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, OM1Aux.finrank_span_simpleRoot, Set.ncard_eq_toFinset_card',
      Set.toFinset_card]
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := Submodule.span ℝ (simpleRoot '' K1)) (V₂ := K1 → ℝ) (f := Φ) hdim).mp hinj
  obtain ⟨μ, hμ⟩ := hsurj (fun j : K1 => if (j : B) = k0 then (1 / 2 : ℝ) else 0)
  refine ⟨(μ : B →₀ ℝ), μ.2, ?_, ?_⟩
  · have h0 := congrFun hμ ⟨k0, hk0⟩
    rw [hΦ] at h0
    have h : CoxeterMatrix.geometricForm M (simpleRoot k0) (μ : B →₀ ℝ) = 1 / 2 := h0.trans (if_pos rfl)
    rw [h]
    norm_num
  · intro j hj hjk
    have h0 := congrFun hμ ⟨j, hj⟩
    rw [hΦ] at h0
    exact h0.trans (if_neg hjk)

/-- `x = A(λ, λ) < 3/2`. Proof: -/
theorem farNorm [Finite W] (cs : CoxeterSystem M W) (K1 : Set B) (lam : B →₀ ℝ)
    (hlam : lam ∈ Submodule.span ℝ (simpleRoot '' K1)) (k0 v u : B) (hk0 : k0 ∈ K1) (hv : v ∉ K1)
    (hu : u ∉ K1) (huv : u ≠ v) (hw0 : 2 * CoxeterMatrix.geometricForm M (simpleRoot k0) lam = 1)
    (hw : ∀ j ∈ K1, j ≠ k0 → CoxeterMatrix.geometricForm M (simpleRoot j) lam = 0)
    (hvk0 : 2 * CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot k0) = -1)
    (hvK : ∀ j ∈ K1, j ≠ k0 → CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot j) = 0)
    (huK : ∀ j ∈ K1, CoxeterMatrix.geometricForm M (simpleRoot u) (simpleRoot j) = 0)
    (huv' : 2 * CoxeterMatrix.geometricForm M (simpleRoot u) (simpleRoot v) = -1) :
    2 * CoxeterMatrix.geometricForm M lam lam < 3 / 2 := by
  have hv_on : CoxeterMatrix.geometricForm M (simpleRoot v) lam = -CoxeterMatrix.geometricForm M lam lam := by
    have h := OM1Aux.eq_on_span (CoxeterMatrix.geometricForm M (simpleRoot v))
      (-(CoxeterMatrix.geometricForm M lam)) ?_ hlam
    · rw [h, LinearMap.neg_apply]
    · intro j hj
      rw [LinearMap.neg_apply, Glue.geometricForm_comm lam (simpleRoot j)]
      by_cases hjk : j = k0
      · rw [hjk]
        linarith [hvk0, hw0]
      · rw [hvK j hj hjk, hw j hj hjk, neg_zero]
  have hu_on : CoxeterMatrix.geometricForm M (simpleRoot u) lam = 0 := by
    have h := OM1Aux.eq_on_span (CoxeterMatrix.geometricForm M (simpleRoot u)) 0 ?_ hlam
    · rw [h, LinearMap.zero_apply]
    · intro j hj
      rw [LinearMap.zero_apply]
      exact huK j hj
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 2 * CoxeterMatrix.geometricForm M lam lam := ⟨_, rfl⟩
  rw [← hxdef]
  have hll : CoxeterMatrix.geometricForm M lam lam = x / 2 := by rw [hxdef]; ring
  have hvl : CoxeterMatrix.geometricForm M (simpleRoot v) lam = -(x / 2) := by rw [hv_on, hll]
  have hlv : CoxeterMatrix.geometricForm M lam (simpleRoot v) = -(x / 2) := by
    rw [Glue.geometricForm_comm, hvl]
  have hlu : CoxeterMatrix.geometricForm M lam (simpleRoot u) = 0 := by
    rw [Glue.geometricForm_comm, hu_on]
  have hvv := Glue.geometricForm_simpleRoot_self (M := M) v
  have huu := Glue.geometricForm_simpleRoot_self (M := M) u
  have huv2 : CoxeterMatrix.geometricForm M (simpleRoot u) (simpleRoot v) = -(1 / 2) := by
    linarith [huv']
  have hvu2 : CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot u) = -(1 / 2) := by
    rw [Glue.geometricForm_comm, huv2]
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    simp at hw0
  have hxpos : 0 < x := by
    have := Glue.geometricForm_pos cs lam hlam0
    rw [hxdef]
    linarith
  have hyy : CoxeterMatrix.geometricForm M ((3 : ℝ) • lam + (2 * x) • simpleRoot v + x • simpleRoot u)
      ((3 : ℝ) • lam + (2 * x) • simpleRoot v + x • simpleRoot u) = 3 * x / 2 * (3 - 2 * x) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [hll, hlv, hvl, hlu, hu_on, hvv, huu, huv2, hvu2]
    ring
  have hyne : (3 : ℝ) • lam + (2 * x) • simpleRoot v + x • simpleRoot u ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : B →₀ ℝ => z u) h
    have hlu0 : lam u = 0 := OM1Aux.apply_eq_zero_of_mem_span hlam hu
    have hvu : simpleRoot v u = 0 := by
      classical
      rw [simpleRoot, Finsupp.single_apply, if_neg (Ne.symm huv)]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hlu0, hvu, Glue.simpleRoot_apply_self,
      Finsupp.zero_apply] at h1
    linarith
  have hpos := Glue.geometricForm_pos cs _ hyne
  rw [hyy] at hpos
  nlinarith

/-- (No finiteness needed.) -/
theorem normHalf (cs : CoxeterSystem M W) (hSL : ∀ i j, M i j ≤ 3) (K1 : Set B)
    (hm1 : ∃ w ∈ parabolic cs K1, ∀ k ∈ K1,
      CoxeterSystem.geometricRepresentation cs w (simpleRoot k) = -simpleRoot k)
    (lam : B →₀ ℝ) (hlam : lam ∈ Submodule.span ℝ (simpleRoot '' K1))
    (hint : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) lam = n) :
    (2 : ℝ) • lam ∈ AddSubgroup.closure (simpleRoot '' K1) ∧
      ∃ n : ℤ, 2 * (2 * CoxeterMatrix.geometricForm M lam lam) = n := by
  obtain ⟨w, hw, hwneg⟩ := hm1
  have h1 := OM1Aux.orbit_mem cs hSL hw hint
  rw [OM1Aux.neg_of_mem_span cs hwneg hlam] at h1
  have h2 : (2 : ℝ) • lam ∈ AddSubgroup.closure (simpleRoot '' K1) := by
    have h3 : (2 : ℝ) • lam = -(-lam - lam) := by rw [two_smul]; abel
    rw [h3]
    exact neg_mem h1
  refine ⟨h2, ?_⟩
  obtain ⟨n, hn⟩ := OM1Aux.two_form_int_of_mem_closure hint h2
  refine ⟨n, ?_⟩
  rw [← hn, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Cartan normalisation `A = 2 B`; (SL) scope `hSL`; finite `W`; -/
theorem orbitFrame_half [Finite W] (cs : CoxeterSystem M W) (hSL : ∀ i j, M i j ≤ 3) (K1 : Set B)
    (hK1 : ((coxeterGraph M).induce K1).Connected) (hI : Defs.IrredFacts cs) (lam : B →₀ ℝ)
    (hlam : lam ∈ Submodule.span ℝ (simpleRoot '' K1))
    (hint : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) lam = n)
    (hx : 2 * CoxeterMatrix.geometricForm M lam lam = 1 / 2) : K1.ncard = 1 := by
  haveI := Glue.finite_index cs
  have hpm : ∀ j ∈ K1, CoxeterSystem.geometricRepresentation cs (cs.simple j) lam = lam ∨
      CoxeterSystem.geometricRepresentation cs (cs.simple j) lam = -lam := by
    intro j hj
    obtain ⟨n, hn⟩ := hint j hj
    have hy : CoxeterMatrix.geometricForm M ((2 : ℝ) • lam - (n : ℝ) • simpleRoot j)
        ((2 : ℝ) • lam - (n : ℝ) • simpleRoot j) = 1 - (n : ℝ) * n := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Glue.geometricForm_comm lam (simpleRoot j), Glue.geometricForm_simpleRoot_self]
      linear_combination 2 * hx - 2 * (n : ℝ) * hn
    have hnn : n * n ≤ 1 := by
      have h0 := OM1Aux.form_self_nonneg cs ((2 : ℝ) • lam - (n : ℝ) • simpleRoot j)
      rw [hy] at h0
      have h0' : (n : ℝ) * n ≤ 1 := by linarith
      exact_mod_cast h0'
    have hcases : n = 0 ∨ n * n = 1 := by
      have h1 : n ≤ 1 := by nlinarith
      have h2 : -1 ≤ n := by nlinarith
      have h3 : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      rcases h3 with h3 | h3 | h3
      · right
        rw [h3]
        norm_num
      · left
        exact h3
      · right
        rw [h3]
        norm_num
    rcases hcases with h | h
    · left
      rw [Glue.geometricRepresentation_simple_apply, hn, h]
      simp
    · right
      have hn1 : (n : ℝ) * n = 1 := by exact_mod_cast h
      have hy0 : (2 : ℝ) • lam - (n : ℝ) • simpleRoot j = 0 := by
        apply OM1Aux.eq_zero_of_form_self_eq_zero cs
        rw [hy, hn1, sub_self]
      have h2 : (n : ℝ) • simpleRoot j = (2 : ℝ) • lam := (sub_eq_zero.mp hy0).symm
      rw [Glue.geometricRepresentation_simple_apply, hn, h2, two_smul]
      abel
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    simp at hx
  have hUle : Submodule.span ℝ {lam} ≤ Submodule.span ℝ (simpleRoot '' K1) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hlam
  have hUstab : ∀ j ∈ K1, ∀ u ∈ Submodule.span ℝ {lam},
      CoxeterSystem.geometricRepresentation cs (cs.simple j) u ∈ Submodule.span ℝ {lam} := by
    intro j hj u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul]
    rcases hpm j hj with h | h
    · rw [h]
      exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self lam)
    · rw [h, smul_neg]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self lam))
  rcases hI K1 hK1 (Submodule.span ℝ {lam}) hUle hUstab with h | h
  · exfalso
    rw [Submodule.span_singleton_eq_bot] at h
    exact hlam0 h
  · have h1 := finrank_span_singleton (K := ℝ) hlam0
    rw [h, OM1Aux.finrank_span_simpleRoot] at h1
    exact h1

/-- Cartan normalisation `A = 2 B`; (SL) scope `hSL`; finite `W`; -/
theorem orbitFrame_one [Finite W] (cs : CoxeterSystem M W) (hSL : ∀ i j, M i j ≤ 3) (K1 : Set B)
    (hK1 : ((coxeterGraph M).induce K1).Connected) (hI : Defs.IrredFacts cs) (lam : B →₀ ℝ)
    (hlam : lam ∈ Submodule.span ℝ (simpleRoot '' K1))
    (hint : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) lam = n)
    (hx : 2 * CoxeterMatrix.geometricForm M lam lam = 1) (hodd : Odd K1.ncard) :
    ¬ ∃ w ∈ parabolic cs K1, ∀ k ∈ K1,
      CoxeterSystem.geometricRepresentation cs w (simpleRoot k) = -simpleRoot k := by
  exact OM1AuxFrame.no_neg_one cs hSL K1 hK1 hI lam hlam hint hx hodd

/-- Assembly (detype-p1
2.8): with `λ` from `exists_localWeight`, `x = A(λ, λ)` is
`> 0`, `< 3/2` (`farNorm`; against `hm1`). -/
theorem oddM1Vac [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (hSL : ∀ i j, M i j ≤ 3)
    (K1 : Set B) (hK1 : ((coxeterGraph M).induce K1).Connected) (hodd : Odd K1.ncard) (h3 : 3 ≤ K1.ncard)
    (hm1 : ∃ w ∈ parabolic cs K1, ∀ k ∈ K1,
      CoxeterSystem.geometricRepresentation cs w (simpleRoot k) = -simpleRoot k)
    (s : B) (hI : Defs.IrredFacts cs) : s ∈ K1 ∨ ∃ k ∈ K1, (coxeterGraph M).Adj s k := by
  classical
  haveI := Glue.finite_index cs
  by_contra hcon
  push_neg at hcon
  obtain ⟨hsK, hsadj⟩ := hcon
  have hconn : (coxeterGraph M).Connected := hirr.2
  have hK1ne : (Set.toFinite K1).toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨k0, hk0mem', hk0min⟩ := Finset.exists_min_image (Set.toFinite K1).toFinset
    (fun k => (coxeterGraph M).dist k s) hK1ne
  have hk0mem : k0 ∈ K1 := (Set.Finite.mem_toFinset _).mp hk0mem'
  have hmin : ∀ k ∈ K1, (coxeterGraph M).dist k0 s ≤ (coxeterGraph M).dist k s :=
    fun k hk => hk0min k ((Set.Finite.mem_toFinset _).mpr hk)
  have hk0s : k0 ≠ s := fun h => hsK (h ▸ hk0mem)
  have hd0 : (coxeterGraph M).dist k0 s ≠ 0 := by
    intro h
    exact hk0s ((hconn.preconnected k0 s).dist_eq_zero_iff.mp h)
  have hd1 : (coxeterGraph M).dist k0 s ≠ 1 := by
    intro h
    exact hsadj k0 hk0mem (SimpleGraph.dist_eq_one_iff_adj.mp h).symm
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist k0 s
  have hlen : 2 ≤ p.length := by omega
  obtain ⟨v, u, h1, h2, r, rfl⟩ := exists_two_steps p hlen
  simp only [SimpleGraph.Walk.length_cons] at hp
  have hvs : (coxeterGraph M).dist v s ≤ r.length + 1 := by
    have h := SimpleGraph.dist_le (SimpleGraph.Walk.cons h2 r)
    simpa only [SimpleGraph.Walk.length_cons] using h
  have hus : (coxeterGraph M).dist u s ≤ r.length := SimpleGraph.dist_le r
  have hvK : v ∉ K1 := by
    intro hv
    have := hmin v hv
    omega
  have huK : u ∉ K1 := by
    intro hu
    have := hmin u hu
    omega
  have huadj : ∀ k ∈ K1, ¬ (coxeterGraph M).Adj u k := by
    intro k hk hadj
    have h := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm r)
    simp only [SimpleGraph.Walk.length_cons] at h
    have := hmin k hk
    omega
  have htree : ∀ k1 ∈ K1, (coxeterGraph M).Adj v k1 → k1 = k0 := by
    intro k1 hk1 hvk1
    by_contra hne
    obtain ⟨q'⟩ := hK1.preconnected ⟨k0, hk0mem⟩ ⟨k1, hk1⟩
    obtain ⟨q, hqsupp⟩ : ∃ q : (coxeterGraph M).Walk k0 k1, ∀ x ∈ q.support, x ∈ K1 := by
      refine ⟨q'.map (SimpleGraph.Embedding.induce K1).toHom, ?_⟩
      intro x hx
      have hx' : x ∈ (q'.map (SimpleGraph.Embedding.induce K1).toHom).support := hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
      obtain ⟨y, _, hy⟩ := hx'
      rw [← hy]
      exact y.2
    have hvk1' : v ≠ k1 := fun h => hvK (h ▸ hk1)
    have hk0v : k0 ≠ v := fun h => hvK (h ▸ hk0mem)
    have hp2 : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons hvk1 SimpleGraph.Walk.nil)).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
      · intro h
        simp only [SimpleGraph.Walk.support_nil] at h
        simp at h
        exact hvk1' h
      · intro h
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at h
        simp at h
        rcases h with h | h
        · exact hk0v h
        · exact hne h.symm
    have heq : (⟨q.bypass, q.bypass_isPath⟩ : (coxeterGraph M).Path k0 k1) = ⟨_, hp2⟩ :=
      @Subsingleton.elim _ ((Glue.coxeterGraph_isAcyclic cs).subsingleton_path k0 k1) _ _
    have heq' : q.bypass = SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons hvk1 SimpleGraph.Walk.nil) :=
      congrArg Subtype.val heq
    have hv2 : v ∈ q.bypass.support := by
      rw [heq']
      simp
    exact hvK (hqsupp v (SimpleGraph.Walk.support_bypass_subset_support q hv2))
  have hvk0' : 2 * CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot k0) = -1 :=
    OM1Aux.two_form_of_adj cs hSL h1.symm
  have hvK' : ∀ j ∈ K1, j ≠ k0 → CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot j) = 0 := by
    intro j hj hjk
    exact OM1Aux.form_of_not_adj (fun h => hvK (h ▸ hj)) (fun h => hjk (htree j hj h))
  have huK' : ∀ j ∈ K1, CoxeterMatrix.geometricForm M (simpleRoot u) (simpleRoot j) = 0 := by
    intro j hj
    exact OM1Aux.form_of_not_adj (fun h => huK (h ▸ hj)) (huadj j hj)
  have huv' : 2 * CoxeterMatrix.geometricForm M (simpleRoot u) (simpleRoot v) = -1 :=
    OM1Aux.two_form_of_adj cs hSL h2.symm
  have huv : u ≠ v := h2.ne.symm
  obtain ⟨lam, hlam, hw0, hw⟩ := exists_localWeight cs K1 k0 hk0mem
  have hint : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) lam = n := by
    intro j hj
    by_cases hjk : j = k0
    · rw [hjk]
      exact ⟨1, by rw [hw0]; norm_num⟩
    · exact ⟨0, by rw [hw j hj hjk]; norm_num⟩
  have hlt := farNorm cs K1 lam hlam k0 v u hk0mem hvK huK huv hw0 hw hvk0' hvK' huK' huv'
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    simp at hw0
  have hpos : 0 < 2 * CoxeterMatrix.geometricForm M lam lam := by
    have := Glue.geometricForm_pos cs lam hlam0
    linarith
  obtain ⟨_, n, hn⟩ := normHalf cs hSL K1 hm1 lam hlam hint
  have hn1 : (0 : ℝ) < n := by linarith
  have hn2 : (n : ℝ) < 3 := by linarith
  have hn1' : 0 < n := by exact_mod_cast hn1
  have hn2' : n < 3 := by exact_mod_cast hn2
  have hn12 : n = 1 ∨ n = 2 := by omega
  rcases hn12 with h | h
  · rw [h] at hn
    have hx : 2 * CoxeterMatrix.geometricForm M lam lam = 1 / 2 := by
      push_cast at hn
      linarith
    have := orbitFrame_half cs hSL K1 hK1 hI lam hlam hint hx
    omega
  · rw [h] at hn
    have hx : 2 * CoxeterMatrix.geometricForm M lam lam = 1 := by
      push_cast at hn
      linarith
    exact orbitFrame_one cs hSL K1 hK1 hI lam hlam hint hx hodd hm1

end Exports

end OM1

end F27
