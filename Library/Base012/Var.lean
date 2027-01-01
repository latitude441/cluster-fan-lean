/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Basic
public import Library.Base012.Glue
public import Library.Base012.Link
public import Library.Base002.Main
public import Library.Base005.Main
public import Library.Base010.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12.Var

open F1 F12

attribute [local instance high] Finset.decidableDforallFinset

section Hom

variable {V : Type} [LinearOrder V]

/-- if there are no `i`-faces, `H~_i` vanishes. -/
theorem homology_subsingleton_of_isEmpty (K : Finset (Finset V)) (i : ℤ)
    (hE : ∀ s ∈ K, (s.card : ℤ) ≠ i + 1) : Subsingleton (homology K i) := by
  have : IsEmpty (faces K i) := ⟨fun s => by
    have h := s.2
    simp only [faces, Finset.mem_filter] at h
    exact hE _ h.1 h.2⟩
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | H a =>
    induction b using Submodule.Quotient.induction_on with
    | H b =>
      congr 1
      exact Subtype.ext (Subsingleton.elim _ _)

/-- reduced homology vanishes below degree `-1` (there are no chains). -/
theorem homology_subsingleton_of_lt (K : Finset (Finset V)) (i : ℤ) (hi : i < -1) :
    Subsingleton (homology K i) := by
  exact homology_subsingleton_of_isEmpty K i (fun s _ h => by omega)

/-- a complex with a vertex has `H~_{-1} = 0`. -/
theorem homology_neg_one_subsingleton (K : Finset (Finset V)) (hK : IsComplex K)
    (hv : HasVertex K) : Subsingleton (homology K (-1)) := by
  obtain ⟨v, hv⟩ := hv
  have h0 : (∅ : Finset V) ∈ faces K (-1) := by
    simp only [faces, Finset.mem_filter, Finset.card_empty]
    exact ⟨hK.1, by norm_num⟩
  have h1 : ({v} : Finset V) ∈ faces K (-1 + 1) := by
    simp only [faces, Finset.mem_filter, Finset.card_singleton]
    exact ⟨hv, by norm_num⟩
  have hsurj : ∀ c : Chains K (-1), c ∈ LinearMap.range (bd K (-1 + 1) (-1)) := by
    intro c
    refine ⟨fun s => if (s : Finset V) = {v} then c ⟨∅, h0⟩ else 0, ?_⟩
    funext t
    have ht : (t : Finset V) = ∅ := by
      have h := t.2
      simp only [faces, Finset.mem_filter] at h
      exact Finset.card_eq_zero.1 (by omega)
    have hct : c t = c ⟨∅, h0⟩ := congrArg c (Subtype.ext ht)
    rw [hct]
    simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨{v}, h1⟩]
    · simp [bdMatrix, ht, sign, Finset.filter_singleton]
    · intro s _ hs
      have : (s : Finset V) ≠ {v} := fun h => hs (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun a b => ?_⟩
  have hz : ∀ x : homology K (-1), x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact hsurj _
  rw [hz a, hz b]

/-- a complex with a vertex and of dimension at most `0` has lower vanishing. -/
theorem lowerVanishing_of_dim_le_zero (K : Finset (Finset V)) (hK : IsComplex K)
    (hv : HasVertex K) (hd : dim K ≤ 0) : LowerVanishing K := by
  intro i hi
  rcases lt_or_eq_of_le (show i ≤ -1 by omega) with h | h
  · exact homology_subsingleton_of_lt K i h
  · subst h
    exact homology_neg_one_subsingleton K hK hv

/-- the inclusion of a complex into itself induces the identity. -/
theorem inclHom_self (K : Finset (Finset V)) (hK : IsComplex K) (n : ℤ) :
    inclHom K K n = LinearMap.id := by
  unfold inclHom
  rw [dite_eq_left_of_eq_true (eq_true ⟨hK, subset_refl K⟩)]
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
  congr 1
  apply Subtype.ext
  funext t
  simp [LinearMap.codRestrict_apply, extZero]

/-- the image of `σ_n` is the sum of the images of the cap inclusions. -/
theorem range_capSum [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ) :
    LinearMap.range (capSum Δ C n) =
      ⨆ c : C, LinearMap.range (inclHom (link Δ {(c : V)}) (induced Δ Cᶜ) n) := by
  classical
  apply le_antisymm
  · rintro x ⟨f, rfl⟩
    simp only [capSum, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.mem_iSup_of_mem c (LinearMap.mem_range_self _ _)
  · refine iSup_le fun c => ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨Pi.single c y, ?_⟩
    simp only [capSum, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single c]
    · rw [Pi.single_eq_same]
    · intro c' _ hc'
      rw [Pi.single_eq_of_ne hc', map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- the connecting map vanishes, so the inclusion is onto, and its kernel is `im σ_n`. -/
theorem cap_quotient [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : IsIndependent Δ C) (n : ℤ)
    (hL : ∀ c ∈ C, Subsingleton (homology (link Δ {c}) (n - 1))) :
    Nonempty (homology Δ n ≃ₗ[ℤ]
      (homology (induced Δ Cᶜ) n ⧸ LinearMap.range (capSum Δ C n))) := by
  obtain ⟨δ, hker, -⟩ := F5.cap_connecting Δ C hΔ hC n
  have : ∀ c : C, Subsingleton (homology (link Δ {(c : V)}) (n - 1)) := fun c => hL c c.2
  have htop : LinearMap.ker δ = ⊤ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  have hrange : LinearMap.range (inclHom (induced Δ Cᶜ) Δ n) = ⊤ := by
    rw [Glue.inclHom_eq_F5, ← hker]; exact htop
  have hsurj : Function.Surjective (inclHom (induced Δ Cᶜ) Δ n) :=
    LinearMap.range_eq_top.1 hrange
  have hex : LinearMap.range (capSum Δ C n) = LinearMap.ker (inclHom (induced Δ Cᶜ) Δ n) :=
    F5.cap_exact_base Δ C hΔ hC n
  exact ⟨((Submodule.quotEquivOfEq _ _ hex).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj)).symm⟩

end Hom

section BLV

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

/-- no (CB).** Let `X` be a complex on `VA ⊕ₗ VB` whose
subcomplexes induced on the `inl` and `inr` vertices are `A * {∅}` and `{∅} * B`; `MA` a set of
elements of `VA` with no edge of `A` between two of them; (TE-J) in the form
`Y := X[all vertices but inl''MA] = AD * B`; (L); `X` connected; `AD` and `B` CM over `ℤ`. If
`dim X = dim AD + dim B + 1`, then `X` has lower vanishing. -/
theorem starLV_variant (X : Finset (Finset (VA ⊕ₗ VB))) (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (hX : IsComplex X)
    (hXA : induced X (joinFace (Finset.univ : Finset VA) (∅ : Finset VB)) =
      join A ({∅} : Finset (Finset VB)))
    (hXB : induced X (joinFace (∅ : Finset VA) (Finset.univ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) B)
    (hIA : IsIndependent A MA)
    (hY : induced X (joinFace MA (∅ : Finset VB))ᶜ = join (induced A MAᶜ) B)
    (hL : LinksCM X) (hconn : IsConnected X) (hAD : IsCM (induced A MAᶜ)) (hBcm : IsCM B)
    (hd : dim X = dim (induced A MAᶜ) + dim B + 1) : LowerVanishing X := by
  -- (1) the cap set `C = inl''MA` is independent in `X` (from `hXA` and (I) for `A`)
  have hinl : ∀ c ∈ joinFace MA (∅ : Finset VB), ∃ y ∈ MA, c = toLex (Sum.inl y) := by
    intro c hc
    induction c using F2.JoinChain.lex_cases with
    | hl v => exact ⟨v, (F2.JoinChain.inl_mem_joinFace _ _ _).1 hc, rfl⟩
    | hr w => exact absurd ((F2.JoinChain.inr_mem_joinFace _ _ _).1 hc) (Finset.notMem_empty w)
  have hC : IsIndependent X (joinFace MA (∅ : Finset VB)) := by
    intro c hc c' hc' hne hmem
    obtain ⟨y, hy, rfl⟩ := hinl c hc
    obtain ⟨y', hy', rfl⟩ := hinl c' hc'
    have hne' : y ≠ y' := fun h => hne (h ▸ rfl)
    have hsub : ({toLex (Sum.inl y), toLex (Sum.inl y')} : Finset (VA ⊕ₗ VB)) ⊆
        joinFace (Finset.univ : Finset VA) (∅ : Finset VB) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (F2.JoinChain.inl_mem_joinFace _ _ _).2 (Finset.mem_univ _)
      · rw [Finset.mem_singleton.1 hx]
        exact (F2.JoinChain.inl_mem_joinFace _ _ _).2 (Finset.mem_univ _)
    have hmA : ({toLex (Sum.inl y), toLex (Sum.inl y')} : Finset (VA ⊕ₗ VB)) ∈
        join A ({∅} : Finset (Finset VB)) := by
      rw [← hXA]
      exact Finset.mem_filter.2 ⟨hmem, hsub⟩
    have hL1 := ((F2.JoinChain.mem_join _ _ _).1 hmA).1
    have hjl : F2.joinL ({toLex (Sum.inl y), toLex (Sum.inl y')} :
        Finset (VA ⊕ₗ VB)) = ({y, y'} : Finset VA) := by
      ext w
      rw [F2.JoinChain.mem_joinL]
      simp
    rw [hjl] at hL1
    exact hIA y hy y' hy' hne' hL1
  -- (2) the base `X[Cᶜ] = AD * B` is CM of dimension `dim X`
  have hCMJ : IsCM (join (induced A MAᶜ) B) := F2.join_isCM _ _ hAD hBcm
  have hdimJ : dim (join (induced A MAᶜ) B) = dim (induced A MAᶜ) + dim B + 1 :=
    F5.dim_join _ _ hAD.1.1 hBcm.1.1
  have hbase : LowerVanishing (induced X (joinFace MA (∅ : Finset VB))ᶜ) ∧
      dim (induced X (joinFace MA (∅ : Finset VB))ᶜ) = dim X := by
    rw [hY]
    exact ⟨(F5.lowerVanishing_of_isCM _ hCMJ).2, by rw [hdimJ, hd]⟩
  -- (3) `X` is pure
  have hpure : IsPure X := Link.isPure_of_isConnected X hX hL hconn
  -- (4) the cap links vanish up to degree `dim X - 2`
  have hLVc : ∀ c ∈ joinFace MA (∅ : Finset VB), ∀ k : ℤ, k ≤ dim X - 2 →
      Subsingleton (homology (link X {c}) k) := by
    intro c hc k hk
    by_cases hv : ({c} : Finset (VA ⊕ₗ VB)) ∈ X
    · have hcm : IsCM (link X {c}) := hL {c} hv (Finset.singleton_nonempty c)
      have hdl := Link.dim_link_of_isPure X hX hpure c hv
      exact (F5.lowerVanishing_of_isCM _ hcm).2 k (by omega)
    · have h0 : link X {c} = ∅ :=
        ((F5.cap_subcomplexes X (joinFace MA (∅ : Finset VB)) hX hC).2.2 c hc).2.2 hv
      rw [h0]
      exact homology_subsingleton_of_isEmpty _ _ (fun s hs => by simp at hs)

  obtain ⟨hbij, hsurj⟩ := F10.ex0_inclHom X (joinFace MA (∅ : Finset VB)) hX hC hLVc
  intro i hi
  by_cases hi2 : i ≤ dim X - 2
  · have : Subsingleton (homology (induced X (joinFace MA (∅ : Finset VB))ᶜ) i) :=
      hbase.1 i (by rw [hbase.2]; exact hi)
    exact @Function.Surjective.subsingleton _ _ _ this (hbij i hi2).2
  · have hi1 : i = dim X - 1 := by omega
    rw [hi1]
    have : Subsingleton (homology (induced X (joinFace MA (∅ : Finset VB))ᶜ) (dim X - 1)) :=
      hbase.1 _ (by rw [hbase.2]; omega)
    exact @Function.Surjective.subsingleton _ _ _ this hsurj

end BLV

end F12.Var
