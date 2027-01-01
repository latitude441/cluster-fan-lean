/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace InvApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

open Real in
/-- `cos (π / m) ≠ 0` for a Coxeter-matrix entry `m ≠ 2` (`m = 0` encodes `∞`: `π / 0 = 0`). -/
theorem cos_pi_div_ne_zero {m : ℕ} (hm : m ≠ 2) : Real.cos (π / (m : ℝ)) ≠ 0 := by
  rcases Nat.lt_or_ge m 3 with h | h
  · interval_cases m
    · simp
    · simp
    · exact absurd rfl hm
  · apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
      linarith
    have hpos : 0 < π / (m : ℝ) := div_pos Real.pi_pos hm0
    constructor
    · linarith [Real.pi_pos]
    · apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
      linarith

theorem pm_of_refl {B : Type} {M : CoxeterMatrix B} (γ v : B →₀ ℝ)
    (hγγ : F16.CoxeterMatrix.geometricForm M γ γ = 1) (hvv : F16.CoxeterMatrix.geometricForm M v v = 1)
    (h : (2 * F16.CoxeterMatrix.geometricForm M γ v) • γ = (2 * F16.CoxeterMatrix.geometricForm M v v) • v) :
    γ = v ∨ γ = -v := by
  rw [hvv, mul_smul, mul_smul, one_smul] at h
  have h2 : (F16.CoxeterMatrix.geometricForm M γ v) • γ = v :=
    smul_right_injective _ (two_ne_zero) h
  generalize F16.CoxeterMatrix.geometricForm M γ v = c at h2
  have hc : c * c = 1 := by
    rw [← h2] at hvv
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hγγ, mul_one] at hvv
    exact hvv
  rcases mul_self_eq_one_iff.mp hc with hc1 | hc1
  · left
    rw [hc1, one_smul] at h2
    exact h2
  · right
    rw [hc1, neg_one_smul] at h2
    rw [← h2, neg_neg]

/-- The root of a conjugate of a simple reflection is unique up to sign. -/
theorem root_pm {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w y : W) (a b : B)
    (h : w * cs.simple a * w⁻¹ = y * cs.simple b * y⁻¹) :
    F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot a) =
        F16.CoxeterSystem.geometricRepresentation cs y (F16.simpleRoot b) ∨
      F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot a) =
        -F16.CoxeterSystem.geometricRepresentation cs y (F16.simpleRoot b) := by
  have h1 := congrArg (fun z => F16.CoxeterSystem.geometricRepresentation cs z
    (F16.CoxeterSystem.geometricRepresentation cs y (F16.simpleRoot b))) h
  rw [F16.Glue.geometricRepresentation_conj_apply, F16.Glue.geometricRepresentation_conj_apply] at h1
  exact pm_of_refl _ _ (F16.Glue.geometricForm_root_self cs w a) (F16.Glue.geometricForm_root_self cs y b)
    (sub_right_injective h1)

/-- Two permutations agreeing (by `mapDomain`) on the almost positive roots are equal (simple roots). -/
theorem perm_eq_of_aPos (Q : CoxFactor) {δ δ' : Equiv.Perm Q.B}
    (h : ∀ a ∈ aPos Q.cs, Finsupp.mapDomain δ a = Finsupp.mapDomain δ' a) : δ = δ' := by
  ext i
  have := h _ (F44.Vert.simpleRoot_mem_aPos Q.cs i)
  rw [F47.Shared.mapDomain_simpleRoot, F47.Shared.mapDomain_simpleRoot] at this
  exact Finsupp.single_left_injective one_ne_zero this

/-- `mapDomain 1 = id`. -/
theorem mapDomain_one_perm {B : Type} (a : B →₀ ℝ) : Finsupp.mapDomain (1 : Equiv.Perm B) a = a := by
  rw [Equiv.Perm.coe_one, Finsupp.mapDomain_id]

/-- A vector equal to its negative is zero. -/
theorem eq_zero_of_eq_neg' {V : Type} [AddCommGroup V] [Module ℝ V] {a : V} (h : a = -a) : a = 0 := by
  have h2 : (2 : ℝ) • a = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel a
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

/-- `f (f⁻¹ x) = x` for a permutation. -/
theorem perm_apply_inv {X : Type} (f : Equiv.Perm X) (x : X) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

end Internal

section Exports

/-- if `g ∈ W`
conjugates the factor's simple reflections as the matrix-preserving permutation `D` does
(`g ι_j(s_i) g⁻¹ = ι_j(s_{D i})`), then `σ(g)` maps the factor's simple roots `β_i = σ(y) α_{e j i}` to
`ε β_{D i}` with ONE sign `ε = ±1` (route: the sign is constant along
every edge of the factor's connected Coxeter graph (`(pres.Q j).irr`): `B(β_i, β_i') ≠ 0` there and is preserved, by (mat)
and `hD`). `hSchur` stays available to `lemma_inv` as its binder. -/
theorem sign_step {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (j : Fin pres.r) (g : W) (D : Equiv.Perm (pres.Q j).B)
    (hD : ∀ i i', (pres.Q j).M (D i) (D i') = (pres.Q j).M i i')
    (hind : ∀ i, g * pres.iota j ((pres.Q j).cs.simple i) * g⁻¹ = pres.iota j ((pres.Q j).cs.simple (D i))) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs g
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        ε • F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j (D i))) := by
  classical
  -- β_i and the form on them
  have hbeta : ∀ a b : (pres.Q j).B, F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j a)))
      (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j b))) =
        -Real.cos (Real.pi / ((pres.Q j).M a b : ℝ)) := by
    intro a b
    rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_simpleRoot_simpleRoot,
      hP.2.1 j a b]
  -- per node: ± sign
  have hA : ∀ i, F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j (D i))) ∨
      F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        -F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j (D i))) := by
    intro i
    have h := hind i
    rw [hP.1 j i, hP.1 j (D i)] at h
    have h' : (g * pres.y) * cs.simple (pres.e j i) * (g * pres.y)⁻¹ =
        pres.y * cs.simple (pres.e j (D i)) * pres.y⁻¹ := by
      rw [← h]; group
    rw [← F16.Glue.geometricRepresentation_mul_apply]
    exact root_pm cs _ _ _ _ h'
  -- the sign function
  let c : (pres.Q j).B → ℝ := fun i =>
    if F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j (D i))) then 1 else -1
  have hc1 : ∀ i, c i = 1 ∨ c i = -1 := by
    intro i
    by_cases hi : F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j (D i)))
    · left; simp only [c, hi, ite_true]
    · right; simp only [c, hi, ite_false]
  have hc : ∀ i, F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        c i • F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j (D i))) := by
    intro i
    by_cases hi : F16.CoxeterSystem.geometricRepresentation cs g
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j (D i)))
    · simp only [c, hi, ite_true, one_smul]
    · simp only [c, hi, ite_false, neg_one_smul]
      exact (hA i).resolve_left hi
  -- constant along edges
  have hedge0 : ∀ a b : (pres.Q j).B, (pres.Q j).M a b ≠ 2 → c a = c b := by
    intro a b hab
    have hX : -Real.cos (Real.pi / ((pres.Q j).M a b : ℝ)) ≠ 0 := neg_ne_zero.mpr (cos_pi_div_ne_zero hab)
    have h1 := F16.Glue.geometricForm_geometricRepresentation cs g
      (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j a)))
      (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j b)))
    rw [hc a, hc b, hbeta, LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, hbeta,
      hD a b] at h1
    have h2 : c a * c b = 1 := by
      have : (c a * c b - 1) * -Real.cos (Real.pi / ((pres.Q j).M a b : ℝ)) = 0 := by rw [sub_mul, one_mul, mul_assoc, h1, sub_self]
      rcases mul_eq_zero.mp this with h3 | h3
      · linarith
      · exact absurd h3 hX
    rcases hc1 a with ha | ha <;> rcases hc1 b with hb | hb
    · rw [ha, hb]
    · rw [ha, hb] at h2; norm_num at h2
    · rw [ha, hb] at h2; norm_num at h2
    · rw [ha, hb]
  have hedge : ∀ a b : (pres.Q j).B, (F16.coxeterGraph (pres.Q j).M).Adj a b → c a = c b := by
    intro a b hadj
    simp only [F16.coxeterGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact hedge0 a b h
    · exact hedge0 a b (by rw [(pres.Q j).M.symmetric]; exact h)
  have hwalk : ∀ a b (p : (F16.coxeterGraph (pres.Q j).M).Walk a b), c a = c b := by
    intro a b p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  obtain ⟨i0⟩ := (pres.Q j).irr.1
  refine ⟨c i0, hc1 i0, fun i => ?_⟩
  obtain ⟨p⟩ := (pres.Q j).irr.2.preconnected i0 i
  rw [hc i, hwalk i0 i p]

theorem lemma_inv
    (hE1a : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs')
      (δ' : Equiv.Perm B') (hδM' : ∀ i i', M' (δ' i) (δ' i') = M' i i') (k : ℕ) (s : Bool)
      (hg : ∀ a ∈ aPos cs', (if s then Sphi χ' else id) ((Rphi χ')^[k] a) = Finsupp.mapDomain δ' a),
      (∀ a ∈ aPos cs', Finsupp.mapDomain δ' a = a) ∨
        ∀ a ∈ aPos cs', Finsupp.mapDomain δ' a =
          -(F16.CoxeterSystem.geometricRepresentation cs' (F16.longest cs' Set.univ) a))
    (hFA : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (u' : W'),
      (∀ v ∈ verts (cpf cs' χ'), act cs' u' v = v) → u' = 1)
    (hSchur : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
      (χ' : Bicolouring cs') (σ' : Finset (CPFVtx B')) (pres' : ParaPres B' W') (hP' : IsParaPres cs' χ' σ' pres')
      (j' : Fin pres'.r) (z : Module.End ℝ (B' →₀ ℝ))
      (hz : ∀ i, z * F16.CoxeterSystem.geometricRepresentation cs' (pres'.iota j' ((pres'.Q j').cs.simple i)) =
        F16.CoxeterSystem.geometricRepresentation cs' (pres'.iota j' ((pres'.Q j').cs.simple i)) * z)
      (horth : ∀ i, F16.CoxeterMatrix.geometricForm M'
          (z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))))
          (z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))) =
        F16.CoxeterMatrix.geometricForm M'
          (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))
          (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))),
      (∀ i, z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))) =
          F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))) ∨
        ∀ i, z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))) =
          -F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi))
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a)
    (q2 : (pres.Q j).G) (hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs q2 v)
    (hSQ : ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q2)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (m : ℕ) (D : Equiv.Perm (pres.Q j).B) (hD : IsColDiag (pres.Q j) D) (u' : (pres.Q j).G)
    (hform : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      L v = (Rx (pres.Q j).chi)^[m] (dact D (act (pres.Q j).cs u' v))) :
    D * D = 1 := by
  classical
  -- colour-preserving diagram automorphisms: products and inverses
  have hDD : IsColDiag (pres.Q j) (D * D) :=
    ⟨fun i i' => by show (pres.Q j).M (D (D i)) (D (D i')) = (pres.Q j).M i i'; rw [hD.1, hD.1],
      fun i => by show (pres.Q j).chi.colour (D (D i)) = (pres.Q j).chi.colour i; rw [hD.2, hD.2]⟩
  have hDDinv : IsColDiag (pres.Q j) (D * D)⁻¹ := by
    refine ⟨fun i i' => ?_, fun i => ?_⟩
    · have := hDD.1 ((D * D)⁻¹ i) ((D * D)⁻¹ i')
      rw [perm_apply_inv, perm_apply_inv] at this
      exact this.symm
    · have := hDD.2 ((D * D)⁻¹ i)
      rw [perm_apply_inv] at this
      exact this.symm

  have hLL : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), act (pres.Q j).cs q2 v =
      (Rx (pres.Q j).chi)^[m + m] (act (pres.Q j).cs (Shared.phiD (pres.Q j) D hD.1 u') (dact (D * D) (act (pres.Q j).cs u' v))) := by
    intro v hv
    have hw2 : dact D (act (pres.Q j).cs u' v) ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
      Shared.dact_mem_verts (pres.Q j) hD (Shared.act_mem_verts (pres.Q j) u' hv)
    rw [← hq2 v hv, hform (L v) (hL.1.mapsTo hv), hform v hv,
      ← Shared.rx_iter_act (pres.Q j) m u' _ hw2,
      Shared.dact_rx_iter (pres.Q j) hD m (Shared.act_mem_verts (pres.Q j) u' hw2), Function.iterate_add_apply,
      Shared.dact_act (pres.Q j) hD, Shared.dact_mul]
  have hroot : ∀ a ∈ aPos (pres.Q j).cs, a = (Rphi (pres.Q j).chi)^[m + m] (Finsupp.mapDomain ⇑(D * D) a) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Shared.exists_vert_root (pres.Q j) ha
    have := congrArg CPFVtx.root (hLL v hv)
    rw [Shared.act_root, Shared.rx_iter_root, Shared.act_root, Shared.dact_root, Shared.act_root] at this
    exact this
  have hg : ∀ a ∈ aPos (pres.Q j).cs, (if false then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[m + m] a) =
      Finsupp.mapDomain ⇑((D * D)⁻¹) a := by
    intro a ha
    show (Rphi (pres.Q j).chi)^[m + m] a = _
    have ha1 : Finsupp.mapDomain ⇑((D * D)⁻¹) a ∈ aPos (pres.Q j).cs := by
      obtain ⟨v, hv, rfl⟩ := Shared.exists_vert_root (pres.Q j) ha
      exact Shared.root_mem_aPos (pres.Q j) (Shared.dact_mem_verts (pres.Q j) hDDinv hv)
    have := hroot _ ha1
    rw [← Finsupp.mapDomain_comp, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
      Finsupp.mapDomain_id] at this
    exact this.symm

  rcases hE1a (pres.Q j).cs (pres.Q j).irr (pres.Q j).chi ((D * D)⁻¹) hDDinv.1 (m + m) false hg with hA | hB
  · have h1 : (D * D)⁻¹ = 1 := perm_eq_of_aPos (pres.Q j) (fun a ha => by rw [hA a ha, mapDomain_one_perm])
    exact inv_eq_one.mp h1
  have hinv : (D * D)⁻¹ = Shared.oppPerm (pres.Q j) :=
    perm_eq_of_aPos (pres.Q j) (fun a ha => by rw [hB a ha, Shared.neg_longest_eq_mapDomain])
  have hDι : D * D = Shared.oppPerm (pres.Q j) := by
    rw [← inv_inv (D * D), hinv]
    exact inv_eq_of_mul_eq_one_right (Shared.oppPerm_mul_self (pres.Q j))
  by_cases hι1 : Shared.oppPerm (pres.Q j) = 1
  · exact hDι.trans hι1

  have heven : Even (pres.Q j).chi.order :=
    (F9.lemmaCC (pres.Q j).cs (pres.Q j).irr (F16.Glue.toF9 (pres.Q j).chi)).1.mpr (fun i => by
      have := hDD.2 i
      rw [hDι] at this
      exact this)
  have hι : IsColDiag (pres.Q j) (Shared.oppPerm (pres.Q j)) := Shared.oppPerm_isColDiag (pres.Q j) heven

  have hhalf : ∀ a ∈ aPos (pres.Q j).cs, (Rphi (pres.Q j).chi)^[((pres.Q j).chi.order + 2) / 2] a =
      Finsupp.mapDomain (Shared.oppPerm (pres.Q j)) a := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Shared.exists_vert_root (pres.Q j) ha
    have := congrArg CPFVtx.root (Shared.half_vert (pres.Q j) heven hv)
    rw [Shared.rx_iter_root, Shared.act_root, Shared.dact_root] at this
    exact this
  have h2m : ∀ a ∈ aPos (pres.Q j).cs, (Rphi (pres.Q j).chi)^[m + m] a = Finsupp.mapDomain (Shared.oppPerm (pres.Q j)) a := by
    intro a ha
    have := hg a ha
    rw [hinv] at this
    exact this
  obtain ⟨i0⟩ := (pres.Q j).irr.1
  have ha0 : F16.simpleRoot i0 ∈ aPos (pres.Q j).cs := F44.Vert.simpleRoot_mem_aPos (pres.Q j).cs i0
  have hιa : ∀ a ∈ aPos (pres.Q j).cs, Finsupp.mapDomain (Shared.oppPerm (pres.Q j)) a ∈ aPos (pres.Q j).cs := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Shared.exists_vert_root (pres.Q j) ha
    exact Shared.root_mem_aPos (pres.Q j) (Shared.dact_mem_verts (pres.Q j) hι hv)
  have hιι : ∀ a : (pres.Q j).B →₀ ℝ,
      Finsupp.mapDomain (Shared.oppPerm (pres.Q j)) (Finsupp.mapDomain (Shared.oppPerm (pres.Q j)) a) = a := by
    intro a
    rw [← Finsupp.mapDomain_comp, ← Equiv.Perm.coe_mul, Shared.oppPerm_mul_self, Equiv.Perm.coe_one,
      Finsupp.mapDomain_id]
  have hfix : (Rphi (pres.Q j).chi)^[m + m + ((pres.Q j).chi.order + 2) / 2] (F16.simpleRoot i0) = F16.simpleRoot i0 := by
    rw [Function.iterate_add_apply, hhalf _ ha0, h2m _ (hιa _ ha0), hιι]
  have hdvd := (F47.rot_order_gamma (pres.Q j).cs (pres.Q j).chi (Shared.l1_47 (pres.Q j))).2 _ _ ha0 hfix
  obtain ⟨p', hp'⟩ := id heven
  have hN2 : ((pres.Q j).chi.order + 2) / 2 = p' + 1 := by omega
  have hN : (pres.Q j).chi.order + 2 = 2 * (p' + 1) := by omega
  rw [hN2, hN] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hmod : (m + m) % ((pres.Q j).chi.order + 2) = 0 ∨ (m + m) % ((pres.Q j).chi.order + 2) = ((pres.Q j).chi.order + 2) / 2 := by
    rw [hN2, hN]
    rcases t with _ | t'
    · omega
    · have hmt : m + m = (p' + 1) * t' := by nlinarith
      rcases Nat.even_or_odd t' with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · left
        rw [hmt, hs', show (p' + 1) * (s' + s') = 2 * (p' + 1) * s' by ring]
        exact Nat.mul_mod_right _ _
      · right
        rw [hmt, hs', show (p' + 1) * (2 * s' + 1) = (p' + 1) + 2 * (p' + 1) * s' by ring,
          Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
  rcases hmod with h0 | hh
  · exfalso
    apply hι1
    apply perm_eq_of_aPos (pres.Q j)
    intro a ha
    rw [mapDomain_one_perm, ← h2m a ha]
    obtain ⟨v, hv, rfl⟩ := Shared.exists_vert_root (pres.Q j) ha
    have := congrArg CPFVtx.root (Shared.rx_iter_mod (pres.Q j) (m + m) hv)
    rw [h0, Function.iterate_zero_apply, Shared.rx_iter_root] at this
    exact this
  have hRv : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (Rx (pres.Q j).chi)^[m + m] v =
      act (pres.Q j).cs (F16.longest (pres.Q j).cs Set.univ) (dact (Shared.oppPerm (pres.Q j)) v) := by
    intro v hv
    rw [Shared.rx_iter_mod (pres.Q j) _ hv, hh, Shared.half_vert (pres.Q j) heven hv]

  have hw0inv : (F16.longest (pres.Q j).cs Set.univ)⁻¹ = F16.longest (pres.Q j).cs Set.univ :=
    inv_eq_of_mul_eq_one_right (Shared.longest_mul_self (pres.Q j))
  have hphiι : ∀ x, Shared.phiD (pres.Q j) (Shared.oppPerm (pres.Q j)) hι.1 x =
      F16.longest (pres.Q j).cs Set.univ * x * F16.longest (pres.Q j).cs Set.univ := by
    have : Shared.phiD (pres.Q j) (Shared.oppPerm (pres.Q j)) hι.1 = (MulAut.conj (F16.longest (pres.Q j).cs Set.univ)).toMonoidHom := by
      apply (pres.Q j).cs.ext_simple
      intro i
      rw [Shared.phiD_simple]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [hw0inv, Shared.longest_conj_simple]
    intro x
    rw [this]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hw0inv]
  have hq2eq : q2 = Shared.phiD (pres.Q j) D hD.1 u' * F16.longest (pres.Q j).cs Set.univ * u' := by
    apply Shared.act_inj hFA (pres.Q j)
    intro v hv
    have hw : act (pres.Q j).cs (Shared.phiD (pres.Q j) D hD.1 u') (dact (Shared.oppPerm (pres.Q j)) (act (pres.Q j).cs u' v)) ∈
        verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
      Shared.act_mem_verts (pres.Q j) _ (Shared.dact_mem_verts (pres.Q j) hι (Shared.act_mem_verts (pres.Q j) u' hv))
    rw [hLL v hv, hDι, hRv _ hw, Shared.dact_act (pres.Q j) hι, ← Shared.dact_mul, Shared.oppPerm_mul_self,
      Shared.dact_one, hphiι, ← Shared.act_mul, ← Shared.act_mul]
    congr 1
    rw [← mul_assoc, ← mul_assoc, Shared.longest_mul_self, one_mul]
  subst hq2eq

  have hind := Shared.induced_simple_of_form hFA (pres.Q j) (pres.iota j) L hL n hn hsemi id ((Rx (pres.Q j).chi)^[m])
    (fun _ _ _ => rfl) (fun _ hv => hv) (Set.injOn_id _) (Shared.rx_iter_act (pres.Q j) m) D hD u'
    (fun v hv => hform v hv)
  obtain ⟨ε, hε, hσg⟩ := sign_step cs χ σ pres hP j (n * (pres.iota j u')⁻¹) D hD.1 hind
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hgT : ∀ x : (pres.Q j).B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (n * (pres.iota j u')⁻¹)
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (Finsupp.mapDomain (pres.e j) x)) =
      ε • F16.CoxeterSystem.geometricRepresentation cs pres.y
        (Finsupp.mapDomain (pres.e j) (Finsupp.mapDomain D x)) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp only [Finsupp.mapDomain_zero, map_zero, smul_zero]
    | add x x' hx hx' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, hx, hx', Finsupp.mapDomain_add, Finsupp.mapDomain_add,
        map_add, smul_add]
    | single k r =>
      have h1 : ∀ {X : Type} (b : X), Finsupp.single b r = r • F16.simpleRoot b := by
        intro X b
        unfold F16.simpleRoot
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single, h1, h1]
      simp only [map_smul]
      rw [hσg k, smul_comm]
  have hn1 : ∀ x : (pres.Q j).B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs n
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (Finsupp.mapDomain (pres.e j) x)) =
      ε • F16.CoxeterSystem.geometricRepresentation cs pres.y
        (Finsupp.mapDomain (pres.e j) (Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs u' x))) := by
    intro x
    have hn_eq : n = (n * (pres.iota j u')⁻¹) * pres.iota j u' := by group
    conv_lhs => rw [hn_eq]
    rw [F16.Glue.geometricRepresentation_mul_apply, Shared.iota_transport cs χ σ pres hP j u' x, hgT]
  have hDlin : ∀ (u : (pres.Q j).G) (x : (pres.Q j).B →₀ ℝ), Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs u x) =
      F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (Shared.phiD (pres.Q j) D hD.1 u) (Finsupp.mapDomain D x) :=
    fun u x => congrArg CPFVtx.pt (Shared.dact_act (pres.Q j) hD u ⟨0, x⟩)
  have hnn : ∀ x : (pres.Q j).B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (n * n)
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (Finsupp.mapDomain (pres.e j) x)) =
      -F16.CoxeterSystem.geometricRepresentation cs pres.y (Finsupp.mapDomain (pres.e j)
        (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs
          (Shared.phiD (pres.Q j) D hD.1 u' * F16.longest (pres.Q j).cs Set.univ * u') x)) := by
    intro x
    rw [F16.Glue.geometricRepresentation_mul_apply, hn1, map_smul, hn1, smul_smul, hεε, one_smul,
      hDlin u' (Finsupp.mapDomain D (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs u' x)),
      ← Finsupp.mapDomain_comp, ← Equiv.Perm.coe_mul, hDι, ← Shared.neg_longest_eq_mapDomain, map_neg,
      F47.Shared.mapDomain_neg, map_neg, ← F16.Glue.geometricRepresentation_mul_apply,
      ← F16.Glue.geometricRepresentation_mul_apply]
  have hTinj : ∀ z : (pres.Q j).B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs pres.y (Finsupp.mapDomain (pres.e j) z) = 0 → z = 0 := by
    intro z hz
    have h1 : Finsupp.mapDomain (pres.e j) z = 0 :=
      F16.Glue.geometricRepresentation_apply_injective cs pres.y (by rw [hz, map_zero])
    have hinj : Function.Injective (pres.e j) := by
      intro a b h
      have h' : (⟨j, a⟩ : Σ j, (pres.Q j).B) = ⟨j, b⟩ := hP.2.2.2.1 h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
    exact Finsupp.mapDomain_injective hinj (by rw [h1, Finsupp.mapDomain_zero])
  have hS := hSQ i0
  rw [← F47.Shared.mapDomain_simpleRoot (pres.e j) i0, Shared.iota_transport cs χ σ pres hP j, hnn] at hS
  have h2 := hTinj _ (eq_zero_of_eq_neg' hS)
  have h3 : F16.simpleRoot i0 = (0 : (pres.Q j).B →₀ ℝ) :=
    F16.Glue.geometricRepresentation_apply_injective (pres.Q j).cs _ (by rw [h2, map_zero])
  exact absurd h3 (F16.Glue.simpleRoot_ne_zero i0)

end Exports

end InvApi

end F52
