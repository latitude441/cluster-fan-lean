/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lfold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3FO

open F1 F16 F18 HXTW25
open scoped Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Defs

variable (Q : CoxFactor)

/-- The inner product of the paper: twice the canonical form, so that `(α_i, α_i) = 2`. -/
noncomputable def ip (x y : Q.B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm Q.M x y

/-- `θ = -w₀` on `V`. -/
noncomputable def theta : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := -(F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ))

/-- `Fix(θ)`. -/
noncomputable def FixT : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.eqLocus (theta Q) LinearMap.id

/-- `W^θ`: the elements of `W` that commute with `θ` on `V`. -/
def Wth : Subgroup Q.G where
  carrier := {g | ∀ x, theta Q (F16.CoxeterSystem.geometricRepresentation Q.cs g x) = F16.CoxeterSystem.geometricRepresentation Q.cs g (theta Q x)}
  mul_mem' {a b} ha hb x := by rw [map_mul]; exact (ha _).trans (congrArg _ (hb x))
  one_mem' x := by rw [map_one]; rfl
  inv_mem' {a} ha x := by
    have h1 : ∀ y, F16.CoxeterSystem.geometricRepresentation Q.cs a⁻¹ (F16.CoxeterSystem.geometricRepresentation Q.cs a y) = y := fun y => by
      rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
    have h2 : ∀ y, F16.CoxeterSystem.geometricRepresentation Q.cs a (F16.CoxeterSystem.geometricRepresentation Q.cs a⁻¹ y) = y := fun y => by
      rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
    have h3 := ha (F16.CoxeterSystem.geometricRepresentation Q.cs a⁻¹ x)
    rw [h2] at h3
    rw [h3, h1]

/-- The orbit of the node `i` under the opposition: the nodes `j` with `α_j = α_i` or `α_j = θ α_i`. -/
noncomputable def orbN (i : Q.B) : Finset Q.B := Finset.univ.filter fun j => simpleRoot j = (simpleRoot i : Q.B →₀ ℝ) ∨ simpleRoot j = theta Q (simpleRoot i)

/-- The set of the orbits of the opposition on the nodes. -/
def Orb : Type := {O : Finset Q.B // ∃ i, O = orbN Q i}

noncomputable instance : Fintype (Orb Q) := Fintype.ofFinite {O : Finset Q.B // ∃ i, O = orbN Q i}

/-- `β_O = |O|^(-1/2) Σ_{i ∈ O} α_i`. -/
noncomputable def beta (O : Orb Q) : Q.B →₀ ℝ := (Real.sqrt (O.1.card : ℝ))⁻¹ • ∑ i ∈ O.1, simpleRoot i

end Defs

/-- **Proposition 9.14 (a).** `Q` is a finite irreducible Coxeter system with a colouring. -/
def UNIT_P3FO : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → (∃ x, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x ≠ -x) →
    -- the opposition permutes the nodes, has order at most two, and keeps the colours
    (∀ i, ∃ j, theta Q (simpleRoot i) = simpleRoot j ∧ theta Q (simpleRoot j) = simpleRoot i ∧ Q.chi.colour j = Q.chi.colour i) ∧
    -- `W^θ` acts on `Fix(θ)`, and the action is faithful
    (∀ g ∈ Wth Q, ∀ x ∈ FixT Q, F16.CoxeterSystem.geometricRepresentation Q.cs g x ∈ FixT Q) ∧
    (∀ g ∈ Wth Q, (∀ x ∈ FixT Q, F16.CoxeterSystem.geometricRepresentation Q.cs g x = x) → g = 1) ∧
    -- the `β_O` are a basis of `Fix(θ)`, of squared length two
    LinearIndependent ℝ (beta Q) ∧ Submodule.span ℝ (Set.range (beta Q)) = FixT Q ∧ (∀ O, ip Q (beta Q O) (beta Q O) = 2) ∧
    -- `W^θ` is a finite irreducible Coxeter group, its simple reflections are the reflections of the `β_O`, the `β_O` are simple roots, and the colouring is inherited
    Finite (Wth Q) ∧
    ∃ (M' : CoxeterMatrix (Orb Q)) (cs' : CoxeterSystem M' (Wth Q)), IsIrreducible M' ∧
      (∀ O, ∀ x ∈ FixT Q, F16.CoxeterSystem.geometricRepresentation Q.cs (cs'.simple O : Q.G) x = x - ip Q (beta Q O) x • beta Q O) ∧
      (∀ O P, ip Q (beta Q O) (beta Q P) = -2 * Real.cos (Real.pi / M' O P)) ∧
      (∀ g ∈ Wth Q, ∀ O, ∃ k : Orb Q → ℝ, F16.CoxeterSystem.geometricRepresentation Q.cs g (beta Q O) = ∑ P, k P • beta Q P ∧ ((∀ P, 0 ≤ k P) ∨ ∀ P, k P ≤ 0)) ∧
      ∃ chi' : Bicolouring cs', ∀ O, ∀ i ∈ O.1, chi'.colour O = Q.chi.colour i

theorem irr_reindex {B B' : Type} {M : CoxeterMatrix B} (ε : B ≃ B') (h : IsIrreducible M) : IsIrreducible (M.reindex ε) := by
  obtain ⟨⟨b⟩, h2⟩ := h
  refine ⟨⟨ε b⟩, ?_⟩
  have iso : coxeterGraph M ≃g coxeterGraph (M.reindex ε) := ⟨ε, fun {a b} => by
    unfold coxeterGraph
    simp only [SimpleGraph.fromRel_adj, CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply, ne_eq, ε.injective.eq_iff]⟩
  exact iso.connected_iff.1 h2

theorem unitProof_P3FO : UNIT_P3FO := by
  intro Q heven hx0
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = HXRF.U01Aux.oppPerm Q := ⟨_, rfl⟩
  obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  have hneg : ∀ x, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) x) = -x := LFOLD.opp_neg Q
  rw [← hδdef] at hδ hδ2 hneg
  have hww : ∀ x, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x) = x := fun x => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, HXRF.U01Aux.longest_mul_self16, F16.Glue.geometricRepresentation_one_apply]
  have hth : ∀ x, theta Q x = dV δ x := fun x => by
    have h1 := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ)) (hneg x)
    rw [hww, map_neg] at h1; exact h1.symm
  have hδ1 : δ ≠ 1 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hx0
    refine hx ?_
    have h1 := hneg x
    have h2 : Finsupp.mapDomain (1 : Equiv.Perm Q.B) x = x := Finsupp.mapDomain_id
    rwa [h2] at h1
  obtain ⟨Q', orb, Lm, ψ, hF⟩ := fold_exists Q δ hδ hδ2 hδ1
  have hthi : ∀ i, theta Q (simpleRoot i) = simpleRoot (δ i) := fun i => by rw [hth]; exact Finsupp.mapDomain_single
  have hsi : ∀ i j : Q.B, (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j ↔ i = j := fun i j => (Finsupp.single_left_injective one_ne_zero).eq_iff
  have hδδ : ∀ i, δ (δ i) = i := fun i => by rw [← Equiv.Perm.mul_apply, hδ2]; rfl
  have horb : ∀ i, orbN Q i = {i, δ i} := fun i => by
    ext j; unfold orbN; rw [Finset.mem_filter, hthi, hsi, hsi]; simp
  have hoe : ∀ b i, i ∈ orb b → orb b = {i, δ i} := fun b i hi => by
    rw [hF.orb_eq b i hi]; ext j; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hob : ∀ b, ∃ i, orb b = orbN Q i := fun b => by
    obtain ⟨i, hi⟩ := hF.orb_ne b; exact ⟨i, by rw [horb]; exact hoe b i hi⟩
  have hbij : Function.Bijective (fun b => (⟨orb b, hob b⟩ : Orb Q)) := by
    refine ⟨fun a b h => hF.orb_inj (congrArg Subtype.val h), fun ⟨O, i, hO⟩ => ?_⟩
    obtain ⟨b, hb⟩ := hF.orb_cover i
    exact ⟨b, Subtype.ext (by change orb b = O; rw [hO, horb]; exact hoe b i hb)⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Q'.B ≃ Orb Q, ∀ b, (ε b).1 = orb b := ⟨Equiv.ofBijective _ hbij, fun _ => rfl⟩
  have hbeta : ∀ b, beta Q (ε b) = Lm (simpleRoot b) := fun b => by rw [hF.lm_simple]; unfold beta; rw [hε]
  have hfix : ∀ x, x ∈ FixT Q ↔ x ∈ LinearMap.range Lm := fun x => by
    rw [hF.lm_range, ← hth]; exact LinearMap.mem_eqLocus
  have hW : ∀ g, g ∈ Wth Q ↔ g ∈ ψ.range := fun g => by
    rw [hF.psi_range]; exact forall_congr' fun x => by rw [← hth, ← hth]; rfl
  have hform : ∀ i, F16.CoxeterMatrix.geometricForm Q.M (Lm (simpleRoot i)) (Lm (simpleRoot i)) = 1 := fun b => by
    obtain ⟨i, hi⟩ := hF.orb_ne b
    rw [hF.lm_simple, hoe b i hi]
    by_cases hii : i = δ i
    · rw [← hii]; simp [F16.Glue.geometricForm_simpleRoot_self]
    · have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hii (hδ.2 i).symm
      have h0' := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm hii) (hδ.2 i)
      rw [Finset.card_pair hii, Finset.sum_pair hii]
      simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, h0, h0', F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul]
      have : Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) = 2 := by rw [Real.mul_self_sqrt] <;> norm_num
      have h3 : Real.sqrt ((2 : ℕ) : ℝ) ≠ 0 := by intro h; rw [h] at this; norm_num at this
      field_simp
      nlinarith
  have hsim : ∀ b y, F16.CoxeterSystem.geometricRepresentation Q.cs (ψ (Q'.cs.simple b)) (Lm y) = Lm y - (2 * F16.CoxeterMatrix.geometricForm Q'.M (simpleRoot b) y) • Lm (simpleRoot b) := fun b y => by
    have h1 := hF.equivar (Q'.cs.simple b) y
    unfold sig at h1
    rw [← h1, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]
  have hiso : ∀ b y, F16.CoxeterMatrix.geometricForm Q.M (Lm (simpleRoot b)) (Lm y) = F16.CoxeterMatrix.geometricForm Q'.M (simpleRoot b) y := fun b y => by
    have h1 := F16.Glue.geometricForm_geometricRepresentation Q.cs (ψ (Q'.cs.simple b)) (Lm (simpleRoot b)) (Lm y)
    rw [hsim, hsim, F16.Glue.geometricForm_simpleRoot_self] at h1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hform] at h1
    linarith
  -- the group
  let eψ : Q'.G ≃* Wth Q := (MonoidHom.ofInjective hF.psi_inj).trans (MulEquiv.subgroupCongr (Subgroup.ext fun g => (hW g).symm))
  have heψ : ∀ g, ((eψ g : Wth Q) : Q.G) = ψ g := fun g => rfl
  have hbsum : ∀ y : Q'.B →₀ ℝ, Lm y = ∑ P, y (ε.symm P) • beta Q P := fun y => by
    rw [← ε.sum_comp]
    conv_lhs => rw [← Finsupp.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hbeta, Equiv.symm_apply_apply, ← map_smul]; congr 1
    unfold F16.simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hbR : ∀ P, beta Q P ∈ FixT Q := fun P => by
    obtain ⟨b, rfl⟩ := ε.surjective P; rw [hbeta, hfix]; exact ⟨_, rfl⟩
  refine ⟨fun i => ⟨δ i, hthi i, by rw [hthi, hδδ], hδ.2 i⟩, fun g hg x hx => ?_, fun g hg h => ?_, ?_, ?_, fun O => ?_, inferInstance, Q'.M.reindex ε, (Q'.cs.map eψ).reindex ε, irr_reindex ε Q'.irr, ?_, ?_, ?_, ?_⟩
  · have h1 := hg x
    have h2 : theta Q x = x := hx
    rw [h2] at h1; exact h1
  · obtain ⟨z, rfl⟩ := (hW g).1 hg
    have h1 : z = 1 := by
      refine F16.Glue.geometricRepresentation_injective Q'.cs (LinearMap.ext fun y => hF.lm_inj ?_)
      have h2 := hF.equivar z y
      unfold sig at h2
      rw [h2, h _ ((hfix _).2 ⟨y, rfl⟩), F16.Glue.geometricRepresentation_one_apply]
    rw [h1, map_one]
  · have h1 : LinearIndependent ℝ (fun b : Q'.B => (simpleRoot b : Q'.B →₀ ℝ)) := Finsupp.linearIndependent_single_one ℝ Q'.B
    have h2 := h1.map' Lm (LinearMap.ker_eq_bot.2 hF.lm_inj)
    have h3 : (Lm ∘ fun b : Q'.B => (simpleRoot b : Q'.B →₀ ℝ)) = beta Q ∘ ε := funext fun b => (hbeta b).symm
    rw [h3] at h2
    exact (linearIndependent_equiv ε).1 h2
  · refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
    · rintro _ ⟨P, rfl⟩; exact hbR P
    · obtain ⟨y, rfl⟩ := (hfix x).1 hx
      rw [hbsum]; exact Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)
  · obtain ⟨b, rfl⟩ := ε.surjective O; unfold ip; rw [hbeta, hform, mul_one]
  · intro O x hx
    obtain ⟨b, rfl⟩ := ε.surjective O
    obtain ⟨y, rfl⟩ := (hfix x).1 hx
    rw [CoxeterSystem.reindex_simple, Equiv.symm_apply_apply, CoxeterSystem.map_simple, heψ, hsim, hbeta]
    unfold ip; rw [hiso]
  · intro O P
    obtain ⟨b, rfl⟩ := ε.surjective O
    obtain ⟨d, rfl⟩ := ε.surjective P
    rw [CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hbeta, hbeta]
    unfold ip; rw [hiso, F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring
  · intro g hg O
    obtain ⟨z, rfl⟩ := (hW g).1 hg
    obtain ⟨b, rfl⟩ := ε.surjective O
    have h2 := hF.equivar z (simpleRoot b)
    unfold sig at h2
    refine ⟨fun P => (F16.CoxeterSystem.geometricRepresentation Q'.cs z (simpleRoot b)) (ε.symm P), by rw [hbeta, ← h2, hbsum], ?_⟩
    rcases (F9.Glue.root_nonneg_or_nonpos Q'.cs _ (F16.Glue.geometricRepresentation_mem_roots Q'.cs z (F16.Glue.simpleRoot_mem_roots Q'.cs b))).1 with h | h
    · exact Or.inl fun P => h _
    · exact Or.inr fun P => by have := h (ε.symm P); simpa using this
  · refine ⟨⟨fun O => Q'.chi.colour (ε.symm O), fun O P h => ?_⟩, fun O i hi => ?_⟩
    · rw [CoxeterSystem.reindex_simple, CoxeterSystem.reindex_simple, CoxeterSystem.map_simple, CoxeterSystem.map_simple]
      exact (Q'.chi.comm _ _ h).map eψ
    · obtain ⟨b, rfl⟩ := ε.surjective O
      change Q'.chi.colour (ε.symm (ε b)) = _
      rw [Equiv.symm_apply_apply]; exact hF.colour b i (by rw [← hε]; exact hi)

end P3FO
