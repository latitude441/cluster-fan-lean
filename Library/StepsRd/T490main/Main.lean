/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.T487main.Main
public import Library.StepsRd.T489main.Help
public import Library.Base018.MainOpt
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT490

open F1 F16 F18 HXT486 HXT487

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 1. The standard-flat complex and its degree -/

/-- `O_1(K(E))` for `E = Fix(Q_J)`: -/
noncomputable def KEo (Q : CoxFactor) (J : Finset Q.B) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  orbitC (KE Q J) (dact (1 : Equiv.Perm Q.B))

/-- `d = dim Fix(Q_J) - 1 = |B| - |J| - 1` (the degree of Corollary 2.2). -/
def dE (Q : CoxFactor) (J : Finset Q.B) : ℤ :=
  (Fintype.card Q.B : ℤ) - (J.card : ℤ) - 1

/-! ## 2. The two named Props (one step of the hand proof each) -/

/-- **PurE (purity of `Q_v`, standard flats, with the flat clause)**: for every factor `Q` and every `J ⊆ B`, every
facet of `O_1(K(E))`, `E = Fix(Q_J)`, has exactly `|B| - |J|` (`= dim E`) vertices. -/
def PurE : Prop :=
  ∀ (Q : CoxFactor) (J : Finset Q.B), ∀ s ∈ facets (KEo Q J), (s.card : ℤ) = (Fintype.card Q.B : ℤ) - (J.card : ℤ)

/-- for every factor `Q` and every `J ⊆ B`,
`H~_i(O_1(K(E)); ℤ) = 0` for every `i ≠ |B| - |J| - 1`, `E = Fix(Q_J)`. -/
def BBVE : Prop :=
  ∀ (Q : CoxFactor) (J : Finset Q.B) (i : ℤ), i ≠ dE Q J → Subsingleton (homology (KEo Q J) i)

/-! ## 3. Proved steps -/

/-- **Steinberg normal form at `δ = 1`**: every `u ∈ Q` has a conjugate `q u q⁻¹` in normal form with some `J`:
`q u q⁻¹ ∈ Q_J` and `Fix(q u q⁻¹) = Fix(Q_J)`. -/
theorem exists_nf_one (Q : CoxFactor) (u : Q.G) :
    ∃ (q : Q.G) (J : Finset Q.B), IsNF Q (q * u * q⁻¹) 1 J := by
  obtain ⟨q, J, h⟩ := HXT489Aux.twNF_gen Q u 1 (fun i i' => rfl)
  have hq1 : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B))
      (F16.CoxeterSystem.geometricRepresentation Q.cs q y) =
        F16.CoxeterSystem.geometricRepresentation Q.cs q (Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B)) y) := by
    intro y
    simp only [Equiv.Perm.coe_one, Finsupp.mapDomain_id]
  obtain ⟨h1, h2, h3⟩ := h q hq1
  refine ⟨q, J, h1, h2, fun y => ?_⟩
  rw [HXT487.fixTw, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact h3 y

/-- **Conjugation isomorphism at `δ = 1`**: `O_u(CPF(Q)) ≅ O_{q u q⁻¹}(CPF(Q))`. -/
theorem piece_conj_one (Q : CoxFactor) (u q : Q.G) :
    SimpIso (piece Q none u 1) (piece Q none (q * u * q⁻¹) 1) := by
  exact HXT487.piece_conj Q u q q 1 (fun y => by simp only [Equiv.Perm.coe_one, Finsupp.mapDomain_id])

/-- **Untwisted pure equality**: in normal form `(u, J)` (`δ = 1`), `O_u(CPF(Q)) = O_1(K(E))`, `E = Fix(Q_J)`. -/
theorem piece_eq_KEo (Q : CoxFactor) (u : Q.G) (J : Finset Q.B) (hJ : IsNF Q u 1 J) :
    piece Q none u 1 = KEo Q J := by
  obtain ⟨-, huJ, hfix⟩ := hJ
  have hm1 : ∀ x : Q.B →₀ ℝ, Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B)) x = x := fun x => by
    simp only [Equiv.Perm.coe_one, Finsupp.mapDomain_id]
  have hTD : ∀ v : CPFVtx Q.B, (∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) v.pt = 0) →
      pieceT Q none u 1 v = dact 1 v := by
    intro v hv
    show CPFVtx.mk (Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B)) v.root)
        (F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B)) v.pt)) =
      CPFVtx.mk (Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B)) v.root) (Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B)) v.pt)
    rw [hm1 v.pt, HXT487Aux.parabolic_fix Q.cs J u huJ _ hv]
  have hinv : ∀ s ∈ cpf Q.cs Q.chi, s.image (pieceT Q none u 1) = s →
      ∀ v ∈ s, ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) v.pt = 0 := by
    intro s hs hsT v hv
    obtain ⟨f, hf, w, rfl⟩ := (HXT487Aux.mem_cpf_iff Q.cs Q.chi s).1 hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    have hTv : pieceT Q none u 1 (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a)⟩ : CPFVtx Q.B) ∈
        f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a)⟩ : CPFVtx Q.B)) := by
      rw [← hsT]
      exact Finset.mem_image_of_mem _ hv
    obtain ⟨b, -, hbe⟩ := Finset.mem_image.1 hTv
    have hbr : b = Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B)) a := congrArg CPFVtx.root hbe
    rw [hm1] at hbr
    have hpt : F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi b) =
        F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain (⇑(1 : Equiv.Perm Q.B))
          (F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a))) := congrArg CPFVtx.pt hbe
    rw [hbr, hm1] at hpt
    have hmem : F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a) ∈ fixTw Q u 1 := by
      unfold fixTw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply, hm1,
        LinearMap.id_apply, ← hpt, sub_self]
    exact ((hfix _).1 hmem).1
  show piece Q none u 1 = orbitC (KE Q J) (dact 1)
  exact HXT487Aux.orbitC_eq_filter (cpf Q.cs Q.chi) (pieceT Q none u 1) (dact 1)
    (fun v => ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) v.pt = 0) _ (fun _ => Iff.rfl)
    hinv hTD

/-- **Dimension from purity**: `PurE` gives `dim O_1(K(E)) ≤ |B| - |J| - 1`. -/
theorem dim_KEo_le (hP : PurE) (Q : CoxFactor) (J : Finset Q.B) : dim (KEo Q J) ≤ dE Q J := by
  have hfac : ∀ s ∈ KEo Q J, ∃ t ∈ facets (KEo Q J), s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image ((KEo Q J).filter (fun t => s ⊆ t)) Finset.card
      ⟨s, Finset.mem_filter.2 ⟨hs, Finset.Subset.refl s⟩⟩
    rw [Finset.mem_filter] at ht
    refine ⟨t, ?_, ht.2⟩
    unfold facets
    rw [Finset.mem_filter]
    refine ⟨ht.1, fun t' ht' htt' => ?_⟩
    exact Finset.eq_of_subset_of_card_le htt' (hmax t' (Finset.mem_filter.2 ⟨ht', ht.2.trans htt'⟩))
  have hJB : J.card ≤ Fintype.card Q.B := Finset.card_le_univ J
  unfold dim dE
  by_cases hne : (KEo Q J).Nonempty
  · obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup (KEo Q J) hne Finset.card
    rw [hsup]
    obtain ⟨t, ht, hst⟩ := hfac s hs
    have h1 := hP Q J t ht
    have h2 : s.card ≤ t.card := Finset.card_le_card hst
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sup_empty]
    simp only [bot_eq_zero', Nat.cast_zero]
    omega

/-- **Standard flats have lower vanishing**: -/
theorem lowerVanishing_KEo (hP : PurE) (hV : BBVE) (Q : CoxFactor) (J : Finset Q.B) :
    LowerVanishing (KEo Q J) := by
  intro i hi
  exact hV Q J i (ne_of_lt (lt_of_lt_of_le hi (dim_KEo_le hP Q J)))

theorem lowerVanishing_piece_one (hP : PurE) (hV : BBVE) (Q : CoxFactor) (u : Q.G) :
    LowerVanishing (piece Q none u 1) := by
  obtain ⟨q, J, hJ⟩ := exists_nf_one Q u
  refine (F16.Glue.simpIso_lowerVanishing _ _ (piece_conj_one Q u q)).2 ?_
  rw [piece_eq_KEo Q (q * u * q⁻¹) J hJ]
  exact lowerVanishing_KEo hP hV Q J

/-! ## 4. The target -/

/--
Named hypotheses: `hP`, `hV`. -/
theorem pieceLV_pure_of (hP : PurE) (hV : BBVE) : PieceLV_pure := by
  intro Q u _ _
  exact lowerVanishing_piece_one hP hV Q u

end HXT490
