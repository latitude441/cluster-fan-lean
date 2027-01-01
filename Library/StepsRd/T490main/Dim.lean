/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.T490main.Main
public import Library.Base072.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT490

open F1 F16 F18 HXT486 HXT487

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Face bound** (the flat half of purity, proved): every face of `O_1(K(E))`, `E = Fix(Q_J)`, has at most
`|B| - |J|` vertices. -/
theorem card_le_of_mem_KEo (Q : CoxFactor) (J : Finset Q.B) (s : Finset (AtomOf (CPFVtx Q.B))) (hs : s ∈ KEo Q J) :
    (s.card : ℤ) ≤ (Fintype.card Q.B : ℤ) - (J.card : ℤ) := by
  have hKE : IsComplex (KE Q J) := by
    have hc := F16.cpf_isComplex Q.cs Q.chi
    refine ⟨?_, ?_⟩
    · unfold KE
      exact Finset.mem_filter.2 ⟨hc.1, fun v hv => by simp at hv⟩
    · intro s' hs' t hts
      unfold KE at hs' ⊢
      rw [Finset.mem_filter] at hs' ⊢
      exact ⟨hc.2 s' hs'.1 t hts, fun v hv => hs'.2 v (hts hv)⟩
  unfold KEo orbitC at hs
  rw [Finset.mem_filter, Finset.mem_powerset] at hs
  obtain ⟨hsub, htKE⟩ := hs
  have hatom : ∀ A ∈ s, A.val ∈ atoms (KE Q J) (dact (1 : Equiv.Perm Q.B)) := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hsub hA)
    exact ha
  have hcard1 : s.card ≤ (s.biUnion AtomOf.val).card := by
    apply Finset.card_le_card_biUnion
    · rintro ⟨a⟩ hA ⟨b⟩ hB hAB
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hva hvb
      have := F16.OrbitApi.atom_eq_of_mem hKE (hatom _ (Finset.mem_coe.1 hA)) (hatom _ (Finset.mem_coe.1 hB)) hva hvb
      exact hAB (by rw [show a = b from this])
    · intro A hA
      exact (F16.atoms_spec _ _ A.val (hatom A hA)).2.1
  unfold KE at htKE
  rw [Finset.mem_filter] at htKE
  obtain ⟨htc, htE⟩ := htKE
  obtain ⟨f, hf, w, hfw⟩ := (HXT487Aux.mem_cpf_iff Q.cs Q.chi _).1 htc
  have hginj : Function.Injective (fun a : Q.B →₀ ℝ =>
      (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a)⟩ : CPFVtx Q.B)) :=
    fun a b h => congrArg CPFVtx.root h
  have hcard2 : (s.biUnion AtomOf.val).card = f.card := by
    rw [← hfw, Finset.card_image_of_injective _ hginj]
  have hli0 := (F72.full_face_fix Q.cs Q.irr Q.chi f hf).1
  have hker : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have h := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs w⁻¹) hxy
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h
  have hli := hli0.map' (F16.CoxeterSystem.geometricRepresentation Q.cs w) hker
  have hgam : ([] : List (Q.B →₀ ℝ)).toFinset ∈ gammaC Q.chi := by
    rw [List.toFinset_nil]
    obtain ⟨f0, hf0, w0, hfw0⟩ := (HXT487Aux.mem_cpf_iff Q.cs Q.chi ∅).1 (F16.cpf_isComplex Q.cs Q.chi).1
    rw [Finset.image_eq_empty] at hfw0
    rw [← hfw0]
    exact hf0
  obtain ⟨h1, h2⟩ := F72.pos_face_fix_on Q.cs Q.irr Q.chi J [] List.nodup_nil (fun r hr => by simp at hr)
    (fun r hr => by simp at hr) hgam List.Pairwise.nil
  rw [h1] at h2
  have hsp : Submodule.span ℝ (xv Q.chi '' {r | r ∈ ([] : List (Q.B →₀ ℝ))}) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨r, hr, -⟩
    simp at hr
  rw [hsp, sup_bot_eq, List.length_nil, add_zero] at h2
  have hmemE : ∀ a : f, F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi (a : Q.B →₀ ℝ)) ∈
      (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot j))) := by
    intro a
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro j hj
    have hv : (⟨(a : Q.B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi (a : Q.B →₀ ℝ))⟩ :
        CPFVtx Q.B) ∈ s.biUnion AtomOf.val := by
      rw [← hfw]
      exact Finset.mem_image_of_mem _ a.2
    exact htE _ hv j hj
  have hspan : Submodule.span ℝ (Set.range (⇑(F16.CoxeterSystem.geometricRepresentation Q.cs w) ∘
      fun a : f => xv Q.chi (a : Q.B →₀ ℝ))) ≤
      (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot j))) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hmemE a
  have hfr := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_coe, h2] at hfr
  have hJB : J.card ≤ Fintype.card Q.B := Finset.card_le_univ J
  omega

/-- **Dimension bound, proved**: `dim O_1(K(E)) ≤ |B| - |J| - 1` for every factor `Q` and every `J ⊆ B`. -/
theorem dim_KEo_le_dE (Q : CoxFactor) (J : Finset Q.B) : dim (KEo Q J) ≤ dE Q J := by
  unfold dim dE
  have hJB : J.card ≤ Fintype.card Q.B := Finset.card_le_univ J
  have hsup : (KEo Q J).sup Finset.card ≤ Fintype.card Q.B - J.card := by
    apply Finset.sup_le
    intro s hs
    have := card_le_of_mem_KEo Q J s hs
    omega
  omega

theorem lowerVanishing_piece_one_of_bbve (hV : BBVE) (Q : CoxFactor) (u : Q.G) :
    LowerVanishing (piece Q none u 1) := by
  obtain ⟨q, J, hJ⟩ := exists_nf_one Q u
  refine (F16.Glue.simpIso_lowerVanishing _ _ (piece_conj_one Q u q)).2 ?_
  rw [piece_eq_KEo Q (q * u * q⁻¹) J hJ]
  intro i hi
  exact hV Q J i (ne_of_lt (lt_of_lt_of_le hi (dim_KEo_le_dE Q J)))

/--  Named hypothesis: `hV`. -/
theorem pieceLV_pure_of_bbve (hV : BBVE) : PieceLV_pure := by
  intro Q u _ _
  exact lowerVanishing_piece_one_of_bbve hV Q u

end HXT490
