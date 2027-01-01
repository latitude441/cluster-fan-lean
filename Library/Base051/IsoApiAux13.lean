/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base051.IsoApiAux5
public import Library.Base051.IsoApiAux6
public import Library.Base051.IsoApiAux11
public import Library.Base051.Rank3ApiAux2
public import Library.Base051.Rank3Api
public import Library.Base051.StabApi
public import Library.Base051.SubApi
public import Library.Base051.Base
public import Library.Base051.Iota
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux13

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux5 IsoApiAux6 IsoApiAux11 Rank3ApiAux1 Rank3ApiAux2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Basic

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

/-- `∥` is irreflexive. -/
theorem compat_irrefl (χ : Bicolouring cs) (a : B →₀ ℝ) : ¬ Compat χ a a := by
  rintro ⟨k, i, h1, h2⟩
  rw [h1, negSimple_apply_self] at h2
  norm_num at h2

/-- A vertex with every coordinate but the `i`-th equal to `0` is `-α_i` or `α_i`. -/
theorem aPos_supp_single {w : B →₀ ℝ} (hw : w ∈ aPos cs) (i : B) (h : ∀ j, j ≠ i → w j = 0) :
    w = -simpleRoot i ∨ w = simpleRoot i := by
  rcases (F16.mem_aPos cs w).1 hw with hpos | ⟨k, rfl⟩
  · exact Or.inr (eq_simple_of_support hpos i h)
  · left
    by_cases hk : k = i
    · rw [hk]
    · exfalso
      have h1 := h k hk
      rw [negSimple_apply_self] at h1
      norm_num at h1

theorem mapDomain_negSimple {B' : Type} (e : B' → B) (k : B') :
    Finsupp.mapDomain e (-simpleRoot k : B' →₀ ℝ) = -simpleRoot (e k) := by
  rw [F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot]

theorem mapDomain_simple {B' : Type} (e : B' → B) (k : B') :
    Finsupp.mapDomain e (simpleRoot k : B' →₀ ℝ) = simpleRoot (e k) :=
  F47.Shared.mapDomain_simpleRoot e k

end Basic

section Rigid

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂}

/-- two isomorphisms agreeing on `-Π` agree on `Π` (`α_i` is the only vertex `≠ -α_i` compatible with
every `-α_j`, `j ≠ i`). -/
theorem flip2 (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂) {φ ψ : (B →₀ ℝ) → (B₂ →₀ ℝ)}
    (hφ : GIso χ χ₂ φ) (hψ : GIso χ χ₂ ψ) (hneg : ∀ i, φ (-simpleRoot i) = ψ (-simpleRoot i)) (i : B) :
    φ (simpleRoot i) = ψ (simpleRoot i) := by
  have hαA : simpleRoot i ∈ aPos cs := F47.Shared.simpleRoot_mem_aPos' cs i
  obtain ⟨w, hw, hφw⟩ := hφ.1.surjOn (hψ.1.mapsTo hαA)
  have hw' : w ∈ aPos cs := hw
  have hwj : ∀ j, j ≠ i → w j = 0 := by
    intro j hji
    have hc : Compat χ (-simpleRoot j) (simpleRoot i) :=
      (compat_negSimple_iff hC1 j hαA).2 (by simp [simpleRoot, Finsupp.single_apply, Ne.symm hji])
    have hc2 :=
      ((GIso.compat_iff hC1 hC1₂ hψ) (negSimple_mem_aPos cs j) hαA (negSimple_ne_simple j i)).1 hc
    rw [← hneg j, ← hφw] at hc2
    have hne : (-simpleRoot j : B →₀ ℝ) ≠ w := by
      intro e
      rw [e] at hc2
      exact compat_irrefl χ₂ _ hc2
    have hc3 := ((GIso.compat_iff hC1 hC1₂ hφ) (negSimple_mem_aPos cs j) hw' hne).2 hc2
    exact (compat_negSimple_iff hC1 j hw').1 hc3
  rcases aPos_supp_single hw' i hwj with h | h
  · exfalso
    rw [h, hneg i] at hφw
    exact negSimple_ne_simple i i (hψ.1.injOn (negSimple_mem_aPos cs i) hαA hφw)
  · rw [h] at hφw
    exact hφw

/-- The propagation step of `rigid`, along `R^k(-Π)`. -/
theorem rigid_iter (hirr : IsIrreducible M) (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂) (k : ℕ) :
    ∀ {φ ψ : (B →₀ ℝ) → (B₂ →₀ ℝ)}, GIso χ χ₂ φ → GIso χ χ₂ ψ →
      (∀ i, φ (-simpleRoot i) = ψ (-simpleRoot i)) →
      ∀ i, φ ((Rphi χ)^[k] (-simpleRoot i)) = ψ ((Rphi χ)^[k] (-simpleRoot i)) := by
  induction k with
  | zero =>
    intro φ ψ _ _ h i
    exact h i
  | succ k ih =>
    intro φ ψ hφ hψ hneg i
    have hpos := flip2 hC1 hC1₂ hφ hψ hneg
    have hφ1 : GIso χ χ₂ (φ ∘ tauE χ true) := giso_comp (tauE_giso hirr hC1 true) hφ
    have hψ1 : GIso χ χ₂ (ψ ∘ tauE χ true) := giso_comp (tauE_giso hirr hC1 true) hψ
    have hneg1 : ∀ j, (φ ∘ tauE χ true) (-simpleRoot j) = (ψ ∘ tauE χ true) (-simpleRoot j) := by
      intro j
      simp only [Function.comp_apply]
      by_cases hj : χ.colour j = true
      · rw [tauE_negSimple_self χ hj]; exact hpos j
      · rw [tauE_negSimple_ne χ hj]; exact hneg j
    have hpos1 := flip2 hC1 hC1₂ hφ1 hψ1 hneg1
    have hφ2 : GIso χ χ₂ ((φ ∘ tauE χ true) ∘ tauE χ false) := giso_comp (tauE_giso hirr hC1 false) hφ1
    have hψ2 : GIso χ χ₂ ((ψ ∘ tauE χ true) ∘ tauE χ false) := giso_comp (tauE_giso hirr hC1 false) hψ1
    have hneg2 : ∀ j, ((φ ∘ tauE χ true) ∘ tauE χ false) (-simpleRoot j) =
        ((ψ ∘ tauE χ true) ∘ tauE χ false) (-simpleRoot j) := by
      intro j
      by_cases hj : χ.colour j = false
      · have h1 := hpos1 j
        simp only [Function.comp_apply] at h1 ⊢
        rw [tauE_negSimple_self χ hj]; exact h1
      · have h1 := hneg1 j
        simp only [Function.comp_apply] at h1 ⊢
        rw [tauE_negSimple_ne χ hj]; exact h1
    have h := ih hφ2 hψ2 hneg2 i
    have hA : (Rphi χ)^[k] (-simpleRoot i) ∈ aPos cs :=
      (rphi_iter_bijOn cs χ k).mapsTo (negSimple_mem_aPos cs i)
    have hR : tauE χ true (tauE χ false ((Rphi χ)^[k] (-simpleRoot i))) =
        (Rphi χ)^[k + 1] (-simpleRoot i) := by
      rw [Function.iterate_succ_apply']
      simp only [tauE, ite_true, Bool.false_eq_true, ite_false]
      exact F47.Shared.sphi_sphi cs χ (F47.Shared.rphi_mem_aPos cs χ hA)
    simp only [Function.comp_apply] at h
    rw [hR] at h
    exact h

/-- two isomorphisms `Γ(χ) → Γ(χ₂)` of an irreducible
finite `W` that agree on `-Π` agree on `Φ_{≥-1}`. -/
theorem rigid (hirr : IsIrreducible M) (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂)
    {φ ψ : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hφ : GIso χ χ₂ φ) (hψ : GIso χ χ₂ ψ)
    (hneg : ∀ i, φ (-simpleRoot i) = ψ (-simpleRoot i)) : ∀ a ∈ aPos cs, φ a = ψ a := by
  intro a ha
  obtain ⟨k, i, hki⟩ := (F51.Base.exists_rphi_negSimple cs hirr χ).1 a ha
  rw [← hki]
  exact rigid_iter hirr hC1 hC1₂ k hφ hψ hneg i

end Rigid

section Links

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

open Classical in
/-- The sub-system on `B ∖ {i}` as an abstract realisation (as `IsoApiAux9.exists_link_data`). -/
theorem link_data (χ : Bicolouring cs) (i : B) :
    ∃ (B' W' : Type) (_ : Fintype B') (_ : Group W') (_ : Finite W') (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B), Function.Injective e ∧
      (∀ k, k ≠ i ↔ ∃ k', e k' = k) ∧ (∀ k l, M' k l = M (e k) (e l)) ∧
      (∀ k, χ'.colour k = χ.colour (e k)) := by
  obtain ⟨M', hM⟩ := F51.SubApi.exists_sub_matrix (M := M) ({i}ᶜ : Set B)
  have hM' : ∀ k l : ↥({i}ᶜ : Set B), M' k l = M (Subtype.val k) (Subtype.val l) := hM
  haveI hfin : Finite M'.Group := F51.SubApi.finite_sub_group cs M' Subtype.val Subtype.val_injective hM'
  obtain ⟨χ', hχ'⟩ := F51.SubApi.exists_sub_bicolouring χ M' Subtype.val Subtype.val_injective hM'
  refine ⟨↥({i}ᶜ : Set B), M'.Group, inferInstance, inferInstance, hfin, M', M'.toCoxeterSystem, χ',
    Subtype.val, Subtype.val_injective, fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, ?_⟩, hM', hχ'⟩
  rintro ⟨k', hk'⟩
  rw [← hk']
  exact k'.2

end Links

section LinksIso

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂}

open Classical in
/-- an isomorphism `G` with `G(-α_γ) = -α_{d γ}` for `γ` in a
finite set `T` (`d` injective on `T`) restricts to an isomorphism between the sub-systems on `B ∖ T` and
`B₂ ∖ d(T)`, compatible with the embeddings. -/
theorem links_iso (hC1 : AllC1) (hC5 : AllC5) {G : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ G)
    (d : B → B₂) (T : Finset B) :
    Set.InjOn d T → (∀ γ ∈ T, G (-simpleRoot γ) = -simpleRoot (d γ)) →
    ∃ (B' W' : Type) (_ : Fintype B') (_ : Group W') (_ : Finite W') (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B)
      (B₂' W₂' : Type) (_ : Fintype B₂') (_ : Group W₂') (_ : Finite W₂') (M₂' : CoxeterMatrix B₂')
      (cs₂' : CoxeterSystem M₂' W₂') (χ₂' : Bicolouring cs₂') (e₂ : B₂' → B₂)
      (ft : (B' →₀ ℝ) → (B₂' →₀ ℝ)),
      Function.Injective e ∧ (∀ k, k ∉ T ↔ ∃ k', e k' = k) ∧ (∀ k l, M' k l = M (e k) (e l)) ∧
      Function.Injective e₂ ∧ (∀ k, k ∉ T.image d ↔ ∃ k', e₂ k' = k) ∧
      (∀ k l, M₂' k l = M₂ (e₂ k) (e₂ l)) ∧
      GIso χ' χ₂' ft ∧ ∀ v ∈ aPos cs', Finsupp.mapDomain e₂ (ft v) = G (Finsupp.mapDomain e v) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨B, W, inferInstance, inferInstance, inferInstance, M, cs, χ, id, B₂, W₂, inferInstance,
      inferInstance, inferInstance, M₂, cs₂, χ₂, id, G, Function.injective_id, ?_, fun _ _ => rfl,
      Function.injective_id, ?_, fun _ _ => rfl, hG, ?_⟩
    · intro k; simp
    · intro k; simp
    · intro v _; simp [Finsupp.mapDomain_id]
  | insert γ T hγ ih =>
    intro hd hGd
    have hdT : Set.InjOn d (T : Set B) := hd.mono (by
      intro x hx
      exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))
    have hGdT : ∀ γ' ∈ T, G (-simpleRoot γ') = -simpleRoot (d γ') :=
      fun γ' h => hGd γ' (Finset.mem_insert_of_mem h)
    obtain ⟨B', W', iF', iG', iFin', M', cs', χ', e, B₂', W₂', iF₂', iG₂', iFin₂', M₂', cs₂', χ₂', e₂, ft,
      he, hr, hM, he₂, hr₂, hM₂, hft, hcomp⟩ := ih hdT hGdT
    letI := iF'
    letI := iG'
    haveI := iFin'
    letI := iF₂'
    letI := iG₂'
    haveI := iFin₂'
    obtain ⟨γ', hγ'⟩ := (hr γ).1 hγ
    have hdγ : d γ ∉ T.image d := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨t, ht, hdt⟩ := hmem
      have h1 : t = γ := hd (Finset.mem_coe.2 (Finset.mem_insert_of_mem ht))
        (Finset.mem_coe.2 (Finset.mem_insert_self γ T)) hdt
      exact hγ (h1 ▸ ht)
    obtain ⟨γ₂', hγ₂'⟩ := (hr₂ (d γ)).1 hdγ
    have hftγ : ft (-simpleRoot γ') = -simpleRoot γ₂' := by
      apply Finsupp.mapDomain_injective he₂
      rw [hcomp _ (negSimple_mem_aPos cs' γ'), mapDomain_negSimple e γ', hγ',
        hGd γ (Finset.mem_insert_self γ T), mapDomain_negSimple e₂ γ₂', hγ₂']
    obtain ⟨B'', W'', iF'', iG'', iFin'', M'', cs'', χ'', e', he', hr', hM', hc'⟩ := link_data χ' γ'
    obtain ⟨B₂'', W₂'', iF₂'', iG₂'', iFin₂'', M₂'', cs₂'', χ₂'', e₂', he₂', hr₂', hM₂', hc₂'⟩ :=
      link_data χ₂' γ₂'
    letI := iF''
    letI := iG''
    haveI := iFin''
    letI := iF₂''
    letI := iG₂''
    haveI := iFin₂''
    have hC1a : CompatC1 χ' := hC1 B' W' M' cs' χ'
    have hC5a : LinkNegC5 χ' := hC5 B' W' M' cs' χ'
    obtain ⟨ft', hft', hcomp'⟩ := link_iso hC1a hC5a (hC1 B₂' W₂' M₂' cs₂' χ₂')
      (hC5 B₂' W₂' M₂' cs₂' χ₂') hft γ' γ₂' hftγ χ'' e' he' hr' hM' hc' χ₂'' e₂' he₂' hr₂' hM₂' hc₂'
    refine ⟨B'', W'', iF'', iG'', iFin'', M'', cs'', χ'', e ∘ e', B₂'', W₂'', iF₂'', iG₂'', iFin₂'', M₂'',
      cs₂'', χ₂'', e₂ ∘ e₂', ft', he.comp he', ?_, fun k l => by rw [hM', hM]; rfl, he₂.comp he₂', ?_,
      fun k l => by rw [hM₂', hM₂]; rfl, hft', ?_⟩
    · intro k
      constructor
      · intro hk
        rw [Finset.mem_insert, not_or] at hk
        obtain ⟨k', hk'⟩ := (hr k).1 hk.2
        have hk'γ : k' ≠ γ' := by
          intro h
          apply hk.1
          rw [← hk', h, hγ']
        obtain ⟨k'', hk''⟩ := (hr' k').1 hk'γ
        exact ⟨k'', by simp only [Function.comp_apply, hk'', hk']⟩
      · rintro ⟨k'', rfl⟩
        rw [Finset.mem_insert, not_or]
        constructor
        · intro h
          have h1 : e' k'' = γ' := he (by simp only [Function.comp_apply] at h; rw [h, hγ'])
          exact (hr' (e' k'')).2 ⟨k'', rfl⟩ h1
        · exact (hr (e (e' k''))).2 ⟨e' k'', rfl⟩
    · intro k
      rw [Finset.image_insert]
      constructor
      · intro hk
        rw [Finset.mem_insert, not_or] at hk
        obtain ⟨k', hk'⟩ := (hr₂ k).1 hk.2
        have hk'γ : k' ≠ γ₂' := by
          intro h
          apply hk.1
          rw [← hk', h, hγ₂']
        obtain ⟨k'', hk''⟩ := (hr₂' k').1 hk'γ
        exact ⟨k'', by simp only [Function.comp_apply, hk'', hk']⟩
      · rintro ⟨k'', rfl⟩
        rw [Finset.mem_insert, not_or]
        constructor
        · intro h
          have h1 : e₂' k'' = γ₂' := he₂ (by simp only [Function.comp_apply] at h; rw [h, hγ₂'])
          exact (hr₂' (e₂' k'')).2 ⟨k'', rfl⟩ h1
        · exact (hr₂ (e₂ (e₂' k''))).2 ⟨e₂' k'', rfl⟩
    · intro v hv
      have hv' : Finsupp.mapDomain e' v ∈ aPos cs' :=
        ((link_vertices hC1a hC5a γ' χ'' e' he' hr' hM' hc' _).2 ⟨v, hv, rfl⟩).1
      rw [Finsupp.mapDomain_comp, hcomp' v hv, hcomp _ hv', ← Finsupp.mapDomain_comp]

end LinksIso

section Rank2

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

/-- A class product of a one-element colour class is the simple reflection (as `IsoApiAux12.prod_eq_simple`). -/
theorem prod_eq_simple' (χ : Bicolouring cs) {e : Bool} {j : B} (hj : χ.colour j = e)
    (huniq : ∀ i, χ.colour i = e → i = j) : χ.prod e = cs.simple j := by
  classical
  unfold Bicolouring.prod
  have hf : Finset.univ.filter (fun i => χ.colour i = e) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq i, fun h => h ▸ hj⟩
  exact (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)

/-- The levels of a rank-2 system are singletons (as `IsoApiAux12.lev_singleton`). -/
theorem lev_singleton' (χ : Bicolouring cs) (b w : B) (hb : χ.colour b = true) (hw : χ.colour w = false)
    (hbu : ∀ i, χ.colour i = true → i = b) (hwu : ∀ i, χ.colour i = false → i = w) (i : ℕ) :
    lev χ i = {if i % 2 = 0 then (Rphi χ)^[i / 2] (-simpleRoot w) else (Rphi χ)^[i / 2] (simpleRoot b)} := by
  unfold lev
  split_ifs with h
  · have : {a | ∃ j, χ.colour j = false ∧ a = -simpleRoot j} = ({-simpleRoot w} : Set (B →₀ ℝ)) := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩; rw [hwu j hj]
      · rintro rfl; exact ⟨w, hw, rfl⟩
    rw [this, Set.image_singleton]
  · have : {a | ∃ j, χ.colour j = true ∧ a = simpleRoot j} = ({simpleRoot b} : Set (B →₀ ℝ)) := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩; rw [hbu j hj]
      · rintro rfl; exact ⟨b, hb, rfl⟩
    rw [this, Set.image_singleton]

/-- `|Φ_{≥-1}| = m + 2` for a rank-2 system with one black node and one white node (as
`IsoApiAux12.card_aPos_of_black_white`). -/
theorem card_aPos_bw (hirr : IsIrreducible M) (χ : Bicolouring cs) (b w : B)
    (hb : χ.colour b = true) (hw : χ.colour w = false) (hbu : ∀ i, χ.colour i = true → i = b)
    (hwu : ∀ i, χ.colour i = false → i = w) : (aPos cs).card = M b w + 2 := by
  classical
  have hh : χ.order = M b w := by
    unfold Bicolouring.order
    rw [prod_eq_simple' χ hb hbu, prod_eq_simple' χ hw hwu]
    exact F16.Glue.orderOf_simple_mul_simple cs b w
  obtain ⟨hL1, hL2, -⟩ := F51.Base.levelsL1 cs hirr χ
  let c : ℕ → (B →₀ ℝ) := fun i =>
    if i % 2 = 0 then (Rphi χ)^[i / 2] (-simpleRoot w) else (Rphi χ)^[i / 2] (simpleRoot b)
  have hlev : ∀ i, lev χ i = {c i} := fun i => lev_singleton' χ b w hb hw hbu hwu i
  have hcA : ∀ i, i ≤ χ.order + 1 → c i ∈ aPos cs := by
    intro i hi
    have := hL1 i hi
    rw [hlev i] at this
    exact this (Set.mem_singleton _)
  have himage : aPos cs = (Finset.range (χ.order + 2)).image c := by
    ext a
    rw [Finset.mem_image]
    constructor
    · intro ha
      obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL2 a ha
      rw [hlev] at hai
      exact ⟨i, Finset.mem_range.2 (by omega), (Set.mem_singleton_iff.1 hai).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact hcA i (by have := Finset.mem_range.1 hi; omega)
  have hinj : Set.InjOn c (↑(Finset.range (χ.order + 2)) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i ≤ χ.order + 1 := by have := Finset.mem_range.1 (Finset.mem_coe.1 hi); omega
    have hj' : j ≤ χ.order + 1 := by have := Finset.mem_range.1 (Finset.mem_coe.1 hj); omega
    obtain ⟨k, -, huniq⟩ := hL2 (c i) (hcA i hi')
    have h1 : i = k := huniq i ⟨hi', by rw [hlev]; exact Set.mem_singleton _⟩
    have h2 : j = k := huniq j ⟨hj', by rw [hlev, ← hij]; exact Set.mem_singleton _⟩
    omega
  rw [himage, Finset.card_image_of_injOn hinj, Finset.card_range, hh]

/-- `|Φ_{≥-1}(I₂(m))| = m + 2`. -/
theorem card_aPos_two (hirr : IsIrreducible M) (χ : Bicolouring cs) (x y : B)
    (hB : ∀ b, b = x ∨ b = y) (hxy : x ≠ y) (h1 : M x y ≠ 2) : (aPos cs).card = M x y + 2 := by
  have hcol : χ.colour x ≠ χ.colour y :=
    F16.Glue.colour_ne_of_adj χ ((coxeterGraph_adj_iff' M x y).2 ⟨hxy, h1⟩)
  by_cases hx : χ.colour x = true
  · have hy : χ.colour y = false := by
      revert hcol; rw [hx]; cases χ.colour y <;> simp
    refine card_aPos_bw hirr χ x y hx hy ?_ ?_
    · intro i hi
      rcases hB i with h | h
      · exact h
      · rw [h, hy] at hi; exact absurd hi (by simp)
    · intro i hi
      rcases hB i with h | h
      · rw [h, hx] at hi; exact absurd hi (by simp)
      · exact h
  · have hxf : χ.colour x = false := by simpa using hx
    have hy : χ.colour y = true := by
      revert hcol; rw [hxf]; cases χ.colour y <;> simp
    have := card_aPos_bw hirr χ y x hy hxf ?_ ?_
    · rw [M.symmetric y x] at this; exact this
    · intro i hi
      rcases hB i with h | h
      · rw [h, hxf] at hi; exact absurd hi (by simp)
      · exact h
    · intro i hi
      rcases hB i with h | h
      · exact h
      · rw [h, hy] at hi; exact absurd hi (by simp)

/-- A two-node diagram with `m ≠ 2` is irreducible. -/
theorem irr_two (x y : B) (hB : ∀ b, b = x ∨ b = y) (hxy : x ≠ y) (h1 : M x y ≠ 2) : IsIrreducible M := by
  haveI hne : Nonempty B := ⟨x⟩
  refine ⟨hne, ?_⟩
  have hax : (coxeterGraph M).Adj x y := (coxeterGraph_adj_iff' M x y).2 ⟨hxy, h1⟩
  have hreach : ∀ b, (coxeterGraph M).Reachable x b := by
    intro b
    rcases hB b with h | h
    · rw [h]
    · rw [h]; exact hax.reachable
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

/-- `β` has a second neighbour when `α` is a leaf at `β` and the rank is `≥ 3` (connectedness). -/
theorem exists_second_nbr (hirr : IsIrreducible M) (hn : 3 ≤ Fintype.card B) {α β : B}
    (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) : ∃ γ, γ ≠ α ∧ γ ≠ β ∧ M β γ ≠ 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hstay : ∀ (u v : B) (p : (coxeterGraph M).Walk u v), (u = α ∨ u = β) → (v = α ∨ v = β) := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      obtain ⟨hne, hM2⟩ := (coxeterGraph_adj_iff' M a b).1 hab
      rcases ha with ha | ha
      · rw [ha] at hne hM2
        by_contra hb
        push_neg at hb
        exact hM2 (hlf b hb.1 hb.2)
      · rw [ha] at hne hM2
        by_cases hbα : b = α
        · exact Or.inl hbα
        · exact absurd (hcon b hbα (Ne.symm hne)) hM2
  obtain ⟨j, hjα, hjβ⟩ : ∃ j, j ≠ α ∧ j ≠ β := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset B) ⊆ {α, β} := by
      intro x _
      by_cases hx : x = α
      · simp [hx]
      · simp [h x hx]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    have h2 : ({α, β} : Finset B).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨p⟩ := hirr.2.preconnected α j
  rcases hstay α j p (Or.inl rfl) with h | h
  · exact hjα h
  · exact hjβ h

end Rank2

section Iota

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

theorem negLongest_eq_mapDomain (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) x) =
      Finsupp.mapDomain (F16.opp cs Set.univ) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, neg_add, hf, hg, Finsupp.mapDomain_add]
  | single a b =>
    have h1 : (Finsupp.single a b : B →₀ ℝ) = b • simpleRoot a := by
      simp [simpleRoot]
    have h2 : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot a) =
        -simpleRoot (F16.opp cs Set.univ a) := F20.Glue.longest_simpleRoot cs a
    rw [h1, map_smul, h2, Finsupp.mapDomain_smul, F47.Shared.mapDomain_simpleRoot, smul_neg, neg_neg]

end Iota

section Heart

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}

theorem tau_ite_eq {B₀ W₀ : Type} [Group W₀] {M₀ : CoxeterMatrix B₀} [Fintype B₀] [Finite W₀]
    {cs₀ : CoxeterSystem M₀ W₀} (χ₀ : Bicolouring cs₀) (c : Bool) (x : B₀ →₀ ℝ) :
    (if c then (fun x => Sphi χ₀ (Rphi χ₀ x)) else Sphi χ₀) x = tauE χ₀ (!c) x := by
  cases c <;> simp [tauE]

theorem heart_core (hC1 : AllC1) (hC5 : AllC5) (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂)
    {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂} (hn : 3 ≤ Fintype.card B)
    {G : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ G) (α β : B) (α' β' : B₂) (hαβ : α ≠ β) (hMαβ : M α β ≠ 2)
    (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) (hα'β' : α' ≠ β') (hMα'β' : M₂ α' β' ≠ 2)
    (hlf' : ∀ j, j ≠ α' → j ≠ β' → M₂ α' j = 2)
    (hGβ : G (-simpleRoot β) = -simpleRoot β') (hGα : G (-simpleRoot α) = -simpleRoot α')
    {B' W' B₂' W₂' : Type} [Fintype B'] [Group W'] [Finite W'] [Fintype B₂'] [Group W₂'] [Finite W₂']
    {M' : CoxeterMatrix B'} {M₂' : CoxeterMatrix B₂'} {cs' : CoxeterSystem M' W'}
    {cs₂' : CoxeterSystem M₂' W₂'} (χ₂' : Bicolouring cs₂') (e : B' → B)
    (e₂ : B₂' → B₂) (he : Function.Injective e) (hr : ∀ k, k ≠ α ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l))
    (he₂ : Function.Injective e₂) (hr₂ : ∀ k, k ≠ α' ↔ ∃ k', e₂ k' = k)
    (hM₂ : ∀ k l, M₂' k l = M₂ (e₂ k) (e₂ l)) (hc₂ : ∀ k, χ₂'.colour k = χ₂.colour (e₂ k))
    {ft : (B' →₀ ℝ) → (B₂' →₀ ℝ)}
    (hcompat : ∀ v ∈ aPos cs', Finsupp.mapDomain e₂ (ft v) = G (Finsupp.mapDomain e v))
    (hlink : IsoConcl cs' cs₂' χ₂' ft) (hirr' : IsIrreducible M') (hirr₂' : IsIrreducible M₂') :
    IsoConcl cs cs₂ χ₂ G := by
  classical
  have hC1a : CompatC1 χ := hC1 B W M cs χ
  have hC1b : CompatC1 χ₂ := hC1 B₂ W₂ M₂ cs₂ χ₂
  obtain ⟨βK, hβK⟩ := (hr β).1 (Ne.symm hαβ)
  obtain ⟨β'K, hβ'K⟩ := (hr₂ β').1 (Ne.symm hα'β')
  haveI : Nonempty B' := ⟨βK⟩
  obtain ⟨eI, heI_eq, heI_e⟩ : ∃ eI : B → B', (∀ b, b ≠ α → e (eI b) = b) ∧ ∀ k, eI (e k) = k :=
    ⟨Function.invFun e, fun b hb => Function.invFun_eq ((hr b).1 hb), fun k => Function.leftInverse_invFun he k⟩
  have he_ne : ∀ k, e k ≠ α := fun k => (hr (e k)).2 ⟨k, rfl⟩
  have he₂_ne : ∀ k, e₂ k ≠ α' := fun k => (hr₂ (e₂ k)).2 ⟨k, rfl⟩
  obtain ⟨δK, hδKM, k, s, hks⟩ := hlink
  have hftβ : ft (-simpleRoot βK) = -simpleRoot β'K := by
    apply Finsupp.mapDomain_injective he₂
    rw [hcompat (-simpleRoot βK) (negSimple_mem_aPos cs' βK), mapDomain_negSimple, hβK, hGβ,
      mapDomain_negSimple, hβ'K]
  have hg : (if s then Sphi χ₂' else id) ((Rphi χ₂')^[k] (-simpleRoot (δK βK))) = -simpleRoot β'K := by
    rw [← hftβ, hks (-simpleRoot βK) (negSimple_mem_aPos cs' βK), mapDomain_negSimple]
  have hcard' : Fintype.card B' = Fintype.card B - 1 := by
    have himage : (Finset.univ : Finset B').image e = Finset.univ.erase α := by
      ext b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(hr (e k)).2 ⟨k, rfl⟩, trivial⟩
      · rintro ⟨hb, -⟩
        exact (hr b).1 hb
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ he, himage,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ]
  have hrank₂' : 2 ≤ Fintype.card B₂' := by
    rw [← Fintype.card_congr δK, hcard']; omega

  obtain ⟨t, ε, hdec, hidx⟩ := F51.StabApi.stab_dih cs₂' hirr₂' hrank₂' χ₂' k s (δK βK) β'K hg
  obtain ⟨δ₂, hδ₂M, hδ₂β, hδ₂⟩ : ∃ δ₂ : B' ≃ B₂', (∀ i j, M₂' (δ₂ i) (δ₂ j) = M' i j) ∧ δ₂ βK = β'K ∧
      ∀ a ∈ aPos cs', ft a = (if t then (if χ₂'.colour β'K then (fun x => Sphi χ₂' (Rphi χ₂' x))
        else Sphi χ₂') else id) (Finsupp.mapDomain δ₂ a) := by
    cases ε with
    | false =>
      refine ⟨δK, hδKM, by simpa using hidx, fun a ha => ?_⟩
      rw [hks a ha, hdec _ (mapDomain_aPos hirr' χ₂' δK hδKM a ha)]
      rfl
    | true =>
      let o : Equiv.Perm B₂' :=
        Function.Involutive.toPerm (F16.opp cs₂' Set.univ) (F51.Iota.opp_spec cs₂').1
      refine ⟨δK.trans o, fun i j => ?_, ?_, fun a ha => ?_⟩
      · show M₂' (F16.opp cs₂' Set.univ (δK i)) (F16.opp cs₂' Set.univ (δK j)) = M' i j
        rw [(F51.Iota.opp_spec cs₂').2.1, hδKM]
      · show F16.opp cs₂' Set.univ (δK βK) = β'K
        simpa using hidx
      · rw [hks a ha, hdec _ (mapDomain_aPos hirr' χ₂' δK hδKM a ha)]
        have h1 : -(F16.CoxeterSystem.geometricRepresentation cs₂' (F16.longest cs₂' Set.univ)
            (Finsupp.mapDomain δK a)) = Finsupp.mapDomain (δK.trans o) a := by
          rw [negLongest_eq_mapDomain, ← Finsupp.mapDomain_comp]
          rfl
        show (if t then (if χ₂'.colour β'K then (fun x => Sphi χ₂' (Rphi χ₂' x)) else Sphi χ₂') else id)
          (-(F16.CoxeterSystem.geometricRepresentation cs₂' (F16.longest cs₂' Set.univ)
            (Finsupp.mapDomain δK a))) = _
        rw [h1]
  -- the induced map on the nodes `≠ α`
  obtain ⟨d, hd⟩ : ∃ d : B → B₂, ∀ γ, d γ = e₂ (δ₂ (eI γ)) := ⟨fun γ => e₂ (δ₂ (eI γ)), fun _ => rfl⟩
  have hdβ : d β = β' := by rw [hd, ← hβK, heI_e, hδ₂β, hβ'K]
  have hd_ne : ∀ γ, d γ ≠ α' := fun γ => by rw [hd]; exact he₂_ne _
  have hd_inj : ∀ γ₁ γ₂, γ₁ ≠ α → γ₂ ≠ α → d γ₁ = d γ₂ → γ₁ = γ₂ := by
    intro γ₁ γ₂ h₁ h₂ h
    rw [hd, hd] at h
    have h3 : eI γ₁ = eI γ₂ := δ₂.injective (he₂ h)
    rw [← heI_eq γ₁ h₁, ← heI_eq γ₂ h₂, h3]
  have hdM : ∀ i j, i ≠ α → j ≠ α → M₂ (d i) (d j) = M i j := by
    intro i j hi hj
    rw [hd, hd, ← hM₂, hδ₂M, hM, heI_eq i hi, heI_eq j hj]
  have hd_surj : ∀ b₂, b₂ ≠ α' → ∃ γ, γ ≠ α ∧ d γ = b₂ := by
    intro b₂ hb₂
    obtain ⟨k₂, hk₂⟩ := (hr₂ b₂).1 hb₂
    exact ⟨e (δ₂.symm k₂), he_ne _, by rw [hd, heI_e, Equiv.apply_symm_apply, hk₂]⟩
  have hGneg : ∀ γ, γ ≠ α → G (-simpleRoot γ) =
      Finsupp.mapDomain e₂ ((if t then (if χ₂'.colour β'K then (fun x => Sphi χ₂' (Rphi χ₂' x))
        else Sphi χ₂') else id) (-simpleRoot (δ₂ (eI γ)))) := by
    intro γ hγ
    have h1 : Finsupp.mapDomain e (-simpleRoot (eI γ)) = -simpleRoot γ := by
      rw [mapDomain_negSimple, heI_eq γ hγ]
    rw [← h1, ← hcompat (-simpleRoot (eI γ)) (negSimple_mem_aPos cs' (eI γ)),
      hδ₂ (-simpleRoot (eI γ)) (negSimple_mem_aPos cs' (eI γ)), mapDomain_negSimple]
  cases t with
  | false =>
    -- (c) `t = 1`: `G(-Π) = -Π₂` through `δ = δ₂ ∪ {α ↦ α'}`
    have hGd : ∀ γ, γ ≠ α → G (-simpleRoot γ) = -simpleRoot (d γ) := by
      intro γ hγ
      rw [hGneg γ hγ, hd]
      exact mapDomain_negSimple e₂ _
    let f : B → B₂ := fun b => if b = α then α' else d b
    have hfinj : Function.Injective f := by
      intro b₁ b₂ h
      by_cases h₁ : b₁ = α <;> by_cases h₂ : b₂ = α
      · rw [h₁, h₂]
      · simp only [f, h₁, h₂, ite_true, ite_false] at h
        exact absurd h.symm (hd_ne b₂)
      · simp only [f, h₁, h₂, ite_true, ite_false] at h
        exact absurd h (hd_ne b₁)
      · simp only [f, h₁, h₂, ite_false] at h
        exact hd_inj b₁ b₂ h₁ h₂ h
    have hfsurj : Function.Surjective f := by
      intro b₂
      by_cases hb : b₂ = α'
      · exact ⟨α, by simp [f, hb]⟩
      · obtain ⟨γ, hγ, hdγ⟩ := hd_surj b₂ hb
        exact ⟨γ, by simp [f, hγ, hdγ]⟩
    let δ : B ≃ B₂ := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    have hδα : δ α = α' := by show f α = α'; simp [f]
    have hδne : ∀ γ, γ ≠ α → δ γ = d γ := fun γ hγ => by show f γ = d γ; simp [f, hγ]
    have hδβ : δ β = β' := by rw [hδne β (Ne.symm hαβ), hdβ]
    have hGδ : ∀ γ, G (-simpleRoot γ) = -simpleRoot (δ γ) := by
      intro γ
      by_cases hγ : γ = α
      · rw [hγ, hδα, hGα]
      · rw [hδne γ hγ, hGd γ hγ]

    have hm : M α β = M₂ α' β' := by
      let T₂ : Finset B := Finset.univ.filter (fun γ => γ ≠ α ∧ γ ≠ β)
      obtain ⟨B₃, W₃, iF₃, iG₃, iFin₃, M₃, cs₃, χ₃, e₃, B₃', W₃', iF₃', iG₃', iFin₃', M₃', cs₃', χ₃', e₃',
        ft₃, he₃, hr₃, hM₃, he₃', hr₃', hM₃', hft₃, -⟩ :=
        links_iso hC1 hC5 hG δ T₂ (δ.injective.injOn) (fun γ _ => hGδ γ)
      letI := iF₃
      letI := iG₃
      haveI := iFin₃
      letI := iF₃'
      letI := iG₃'
      haveI := iFin₃'
      have hαT : α ∉ T₂ := by simp [T₂]
      have hβT : β ∉ T₂ := by simp [T₂]
      obtain ⟨x₃, hx₃⟩ := (hr₃ α).1 hαT
      obtain ⟨y₃, hy₃⟩ := (hr₃ β).1 hβT
      have hB₃ : ∀ b, b = x₃ ∨ b = y₃ := by
        intro b
        have hb : e₃ b ∉ T₂ := (hr₃ (e₃ b)).2 ⟨b, rfl⟩
        by_cases h1 : e₃ b = α
        · exact Or.inl (he₃ (h1.trans hx₃.symm))
        · by_cases h2 : e₃ b = β
          · exact Or.inr (he₃ (h2.trans hy₃.symm))
          · exact absurd (by simp [T₂, h1, h2]) hb
      have hxy₃ : x₃ ≠ y₃ := by intro h; apply hαβ; rw [← hx₃, ← hy₃, h]
      have hM₃xy : M₃ x₃ y₃ = M α β := by rw [hM₃, hx₃, hy₃]
      have hα'T : α' ∉ T₂.image δ := by
        intro h
        rw [Finset.mem_image] at h
        obtain ⟨t, ht, htα⟩ := h
        have h1 : t = α := δ.injective (htα.trans hδα.symm)
        simp [T₂, h1] at ht
      have hβ'T : β' ∉ T₂.image δ := by
        intro h
        rw [Finset.mem_image] at h
        obtain ⟨t, ht, htβ⟩ := h
        have h1 : t = β := δ.injective (htβ.trans hδβ.symm)
        simp [T₂, h1] at ht
      obtain ⟨x₃', hx₃'⟩ := (hr₃' α').1 hα'T
      obtain ⟨y₃', hy₃'⟩ := (hr₃' β').1 hβ'T
      have hB₃' : ∀ b, b = x₃' ∨ b = y₃' := by
        intro b
        have hb : e₃' b ∉ T₂.image δ := (hr₃' (e₃' b)).2 ⟨b, rfl⟩
        have hb2 : δ.symm (e₃' b) ∉ T₂ := by
          intro h
          apply hb
          rw [Finset.mem_image]
          exact ⟨_, h, Equiv.apply_symm_apply δ _⟩
        by_cases h1 : δ.symm (e₃' b) = α
        · left
          apply he₃'
          rw [hx₃', ← hδα, ← h1, Equiv.apply_symm_apply]
        · by_cases h2 : δ.symm (e₃' b) = β
          · right
            apply he₃'
            rw [hy₃', ← hδβ, ← h2, Equiv.apply_symm_apply]
          · exact absurd (by simp [T₂, h1, h2]) hb2
      have hxy₃' : x₃' ≠ y₃' := by intro h; apply hα'β'; rw [← hx₃', ← hy₃', h]
      have hM₃xy' : M₃' x₃' y₃' = M₂ α' β' := by rw [hM₃', hx₃', hy₃']
      have hne1 : M₃ x₃ y₃ ≠ 2 := by rw [hM₃xy]; exact hMαβ
      have hne2 : M₃' x₃' y₃' ≠ 2 := by rw [hM₃xy']; exact hMα'β'
      have hc1 := card_aPos_two (irr_two x₃ y₃ hB₃ hxy₃ hne1) χ₃ x₃ y₃ hB₃ hxy₃ hne1
      have hc2 := card_aPos_two (irr_two x₃' y₃' hB₃' hxy₃' hne2) χ₃' x₃' y₃' hB₃' hxy₃' hne2
      have hcard := Finset.card_nbij ft₃ hft₃.1.mapsTo hft₃.1.injOn hft₃.1.surjOn
      rw [hc1, hc2, hM₃xy, hM₃xy'] at hcard
      omega
    have hδM : ∀ i j, M₂ (δ i) (δ j) = M i j := by
      have key : ∀ j, j ≠ α → M₂ α' (δ j) = M α j := by
        intro j hj
        rw [hδne j hj]
        by_cases hjβ : j = β
        · rw [hjβ, hdβ]; exact hm.symm
        · have h1 : d j ≠ β' := by
            intro h
            apply hjβ
            apply hd_inj j β hj (Ne.symm hαβ)
            rw [h, hdβ]
          rw [hlf' (d j) (hd_ne j) h1, hlf j hj hjβ]
      intro i j
      by_cases hi : i = α <;> by_cases hj : j = α
      · rw [hi, hj, hδα, M.diagonal, M₂.diagonal]
      · rw [hi, hδα]; exact key j hj
      · rw [hj, hδα, M₂.symmetric, M.symmetric]; exact key i hi
      · rw [hδne i hi, hδne j hj]; exact hdM i j hi hj
    have hΔ := diag_giso hirr hirr₂ χ χ₂ δ hδM
    have hagree := rigid hirr hC1a hC1b hG hΔ (fun i => by rw [hGδ i, mapDomain_negSimple])
    refine ⟨δ, hδM, 0, false, fun a ha => ?_⟩
    rw [hagree a ha]
    simp
  | true =>

    exfalso
    have hcolα' : χ₂.colour α' ≠ χ₂.colour β' :=
      F16.Glue.colour_ne_of_adj χ₂ ((coxeterGraph_adj_iff' M₂ α' β').2 ⟨hα'β', hMα'β'⟩)
    have hα'col : χ₂.colour α' = !χ₂.colour β' := by
      revert hcolα'
      cases χ₂.colour α' <;> cases χ₂.colour β' <;> simp
    have hcolβ'K : χ₂'.colour β'K = χ₂.colour β' := by rw [hc₂, hβ'K]
    have hG' : GIso χ χ₂ (tauE χ₂ (χ₂.colour α') ∘ G) := giso_comp hG (tauE_giso hirr₂ hC1b _)
    have hG'neg : ∀ γ, γ ≠ α → (tauE χ₂ (χ₂.colour α') ∘ G) (-simpleRoot γ) = -simpleRoot (d γ) := by
      intro γ hγ
      simp only [Function.comp_apply]
      rw [hGneg γ hγ]
      simp only [ite_true]
      rw [tau_ite_eq]
      have hdj : d γ = e₂ (δ₂ (eI γ)) := hd γ
      by_cases hcj : χ₂'.colour (δ₂ (eI γ)) = !χ₂'.colour β'K
      · rw [tauE_negSimple_self χ₂' hcj, mapDomain_simple, ← hdj]
        apply tauE_simple_self χ₂
        rw [hdj, ← hc₂, hcj, hcolβ'K, hα'col]
      · rw [tauE_negSimple_ne χ₂' hcj, mapDomain_negSimple, ← hdj]
        apply tauE_negSimple_ne χ₂
        rw [hdj, ← hc₂, hα'col, ← hcolβ'K]
        exact hcj
    have hG'α : (tauE χ₂ (χ₂.colour α') ∘ G) (-simpleRoot α) = simpleRoot α' := by
      simp only [Function.comp_apply]
      rw [hGα]
      exact tauE_negSimple_self χ₂ rfl
    obtain ⟨γ1, hγ1α, hγ1β, hMβγ1⟩ := exists_second_nbr hirr hn hlf
    let T₃ : Finset B := Finset.univ.filter (fun γ => γ ≠ α ∧ γ ≠ β ∧ γ ≠ γ1)
    have hT₃α : ∀ γ ∈ T₃, γ ≠ α := by
      intro γ h
      simp only [T₃, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h.1
    obtain ⟨B₃, W₃, iF₃, iG₃, iFin₃, M₃, cs₃, χ₃, e₃, B₃', W₃', iF₃', iG₃', iFin₃', M₃', cs₃', χ₃', e₃',
      ft₃, he₃, hr₃, hM₃, he₃', hr₃', hM₃', hft₃, hcomp₃⟩ :=
      links_iso hC1 hC5 hG' d T₃ (fun a ha b hb h => hd_inj a b (hT₃α a ha) (hT₃α b hb) h)
        (fun γ hγ => hG'neg γ (hT₃α γ hγ))
    letI := iF₃
    letI := iG₃
    haveI := iFin₃
    letI := iF₃'
    letI := iG₃'
    haveI := iFin₃'
    obtain ⟨x₃, hx₃⟩ := (hr₃ α).1 (by simp [T₃])
    obtain ⟨y₃, hy₃⟩ := (hr₃ β).1 (by simp [T₃])
    obtain ⟨z₃, hz₃⟩ := (hr₃ γ1).1 (by simp [T₃])
    have hB₃ : ∀ b, b = x₃ ∨ b = y₃ ∨ b = z₃ := by
      intro b
      have hb : e₃ b ∉ T₃ := (hr₃ (e₃ b)).2 ⟨b, rfl⟩
      by_cases h1 : e₃ b = α
      · exact Or.inl (he₃ (h1.trans hx₃.symm))
      · by_cases h2 : e₃ b = β
        · exact Or.inr (Or.inl (he₃ (h2.trans hy₃.symm)))
        · by_cases h3 : e₃ b = γ1
          · exact Or.inr (Or.inr (he₃ (h3.trans hz₃.symm)))
          · exact absurd (by simp [T₃, h1, h2, h3]) hb
    have hdnotin : ∀ γ, γ ≠ α → γ ∉ T₃ → d γ ∉ T₃.image d := by
      intro γ hγ hγT h
      rw [Finset.mem_image] at h
      obtain ⟨t, ht, hdt⟩ := h
      exact hγT (hd_inj t γ (hT₃α t ht) hγ hdt ▸ ht)
    have hα'T : α' ∉ T₃.image d := by
      intro h
      rw [Finset.mem_image] at h
      obtain ⟨t, -, ht⟩ := h
      exact hd_ne t ht
    obtain ⟨x₃', hx₃'⟩ := (hr₃' α').1 hα'T
    obtain ⟨y₃', hy₃'⟩ := (hr₃' β').1 (by rw [← hdβ]; exact hdnotin β (Ne.symm hαβ) (by simp [T₃]))
    obtain ⟨z₃', hz₃'⟩ := (hr₃' (d γ1)).1 (hdnotin γ1 hγ1α (by simp [T₃]))
    have hB₃' : ∀ b, b = x₃' ∨ b = y₃' ∨ b = z₃' := by
      intro b
      have hb : e₃' b ∉ T₃.image d := (hr₃' (e₃' b)).2 ⟨b, rfl⟩
      by_cases hbα : e₃' b = α'
      · exact Or.inl (he₃' (hbα.trans hx₃'.symm))
      · obtain ⟨γ, hγ, hdγ⟩ := hd_surj _ hbα
        have hγT : γ ∉ T₃ := by
          intro h
          apply hb
          rw [Finset.mem_image]
          exact ⟨γ, h, hdγ⟩
        by_cases h2 : γ = β
        · right; left
          apply he₃'
          rw [hy₃', ← hdγ, h2, hdβ]
        · by_cases h3 : γ = γ1
          · right; right
            apply he₃'
            rw [hz₃', ← hdγ, h3]
          · exact absurd (by simp [T₃, hγ, h2, h3]) hγT
    have hfy : ft₃ (-simpleRoot y₃) = -simpleRoot y₃' := by
      apply Finsupp.mapDomain_injective he₃'
      rw [hcomp₃ (-simpleRoot y₃) (negSimple_mem_aPos cs₃ y₃), mapDomain_negSimple, hy₃,
        hG'neg β (Ne.symm hαβ), hdβ, mapDomain_negSimple, hy₃']
    have hfz : ft₃ (-simpleRoot z₃) = -simpleRoot z₃' := by
      apply Finsupp.mapDomain_injective he₃'
      rw [hcomp₃ (-simpleRoot z₃) (negSimple_mem_aPos cs₃ z₃), mapDomain_negSimple, hz₃,
        hG'neg γ1 hγ1α, mapDomain_negSimple, hz₃']
    have hfx : ft₃ (-simpleRoot x₃) = simpleRoot x₃' := by
      apply Finsupp.mapDomain_injective he₃'
      rw [hcomp₃ (-simpleRoot x₃) (negSimple_mem_aPos cs₃ x₃), mapDomain_negSimple, hx₃, hG'α,
        mapDomain_simple, hx₃']
    have h1 : M₃ x₃ y₃ ≠ 2 := by rw [hM₃, hx₃, hy₃]; exact hMαβ
    have h2 : M₃ y₃ z₃ ≠ 2 := by rw [hM₃, hy₃, hz₃]; exact hMβγ1
    have h3 : M₃ x₃ z₃ = 2 := by rw [hM₃, hx₃, hz₃]; exact hlf γ1 hγ1α hγ1β
    have hxy : x₃ ≠ y₃ := fun h => hαβ (by rw [← hx₃, ← hy₃, h])
    have hyz : y₃ ≠ z₃ := fun h => hγ1β (by rw [← hz₃, ← hy₃, h])
    have hxz : x₃ ≠ z₃ := fun h => hγ1α (by rw [← hz₃, ← hx₃, h])
    have hdγ1β' : d γ1 ≠ β' := by
      intro h
      apply hγ1β
      apply hd_inj γ1 β hγ1α (Ne.symm hαβ)
      rw [h, hdβ]
    have h1' : M₃' x₃' y₃' ≠ 2 := by rw [hM₃', hx₃', hy₃']; exact hMα'β'
    have h2' : M₃' y₃' z₃' ≠ 2 := by
      rw [hM₃', hy₃', hz₃', ← hdβ, hdM β γ1 (Ne.symm hαβ) hγ1α]; exact hMβγ1
    have h3' : M₃' x₃' z₃' = 2 := by rw [hM₃', hx₃', hz₃']; exact hlf' (d γ1) (hd_ne γ1) hdγ1β'
    have hxy' : x₃' ≠ y₃' := fun h => hα'β' (by rw [← hx₃', ← hy₃', h])
    have hyz' : y₃' ≠ z₃' := fun h => hdγ1β' (by rw [← hz₃', ← hy₃', h])
    have hxz' : x₃' ≠ z₃' := fun h => hd_ne γ1 (by rw [← hz₃', ← hx₃', h])
    exact F51.Rank3Api.rank3 hC1 hC5 cs₃ cs₃' χ₃ χ₃' x₃ y₃ z₃ hB₃ hxy hyz hxz h1 h2 h3 x₃' y₃' z₃' hB₃'
      hxy' hyz' hxz' h1' h2' h3' ft₃ hft₃.1 hft₃.2 ⟨hfy, hfz, hfx⟩

end Heart

end IsoApiAux13

end F51
