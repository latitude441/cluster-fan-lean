/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G3
public import Library.Steps.W6
public import Library.Steps.E4c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G3C

open F26

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

def PartA (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) : Prop :=
  ∀ γ γm : B →₀ ℝ, G1.IsBasic cs (G3.PhiS χ e T) γ → G1.IsBasic cs (G3.PhiS χ e T) γm → γm ≠ γ →
    ∃ b b' : B →₀ ℝ,
      insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b T).card = Fintype.card B - 1 ∧
      insert b' T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b' T).card = Fintype.card B - 1 ∧
      E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 ∧ E1.formP M γ (E1.lamP (Glue.toF16 χ) e b') = 0 ∧
      E1.formP M γm (E1.lamP (Glue.toF16 χ) e b) < 0 ∧ 0 < E1.formP M γm (E1.lamP (Glue.toF16 χ) e b')

def PartB (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) : Prop :=
  ∀ γ β₁ : B →₀ ℝ, G1.IsNonBasic cs (G3.PhiS χ e T) γ → G2.IsFirst χ e (G3.PhiS χ e T) β₁ →
    ∃ b : B →₀ ℝ,
      insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b T).card = Fintype.card B - 1 ∧
      E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 ∧
      E1.formP M β₁ (E1.lamP (Glue.toF16 χ) e b) < 0

def Good (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) : Prop := PartA χ e T ∧ PartB χ e T

/-- the induction hypothesis on the rank: (a) and (b) for every finite Coxeter system of rank less than `n` (and at least 2), every colouring, both orders and every cluster face with (rank minus 2) labels. -/
def IHrank (n : ℕ) : Prop :=
  ∀ (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e' : Bool) (T' : Finset (B' →₀ ℝ)),
      Fintype.card B' < n → 2 ≤ Fintype.card B' → T' ∈ F16.gammaC (Glue.toF16 χ') →
        T'.card = Fintype.card B' - 2 → Good χ' e' T'

/-- `n >= 2`, `T` a cluster face with `n - 2` labels. -/
def Hyp (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : Prop :=
  2 ≤ Fintype.card B ∧ T ∈ F16.gammaC (Glue.toF16 χ) ∧ T.card = Fintype.card B - 2

noncomputable def Fp (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) := by
  classical exact T.image (W6.Flab' (Glue.toF16 χ) e)

end G3C

namespace G3C1

open F26

/-- if `T` contains a negative simple root `-α_i`, then (a) and (b)
hold for `T`, given (a) and (b) for every finite Coxeter system of smaller rank (the induction on `n`). -/
def UNIT_G3C1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (n : ℕ),
    G3C.IHrank n → Fintype.card B = n →
      ∀ (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)), G3C.Hyp χ T →
        (∃ i : B, -F16.simpleRoot i ∈ T) → G3C.Good χ e T

end G3C1

namespace HXG3C1Aux

open F26

section Gen

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
  {B' W' : Type} [Fintype B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'}

/-- the data of the restriction to the nodes `k ≠ i`: an injective `ι` onto them, inherited matrix and colouring. -/
structure Pres (χ : Bicolouring cs) (i : B) (χ' : Bicolouring cs') (ι : B' → B) : Prop where
  inj : Function.Injective ι
  rng : ∀ k, k ≠ i ↔ ∃ k', ι k' = k
  hM : ∀ k l, M' k l = M (ι k) (ι l)
  hc : ∀ k, χ'.colour k = χ.colour (ι k)

/-- the labels `T = S' ∪ {-α_i}` seen in `W` -/
noncomputable abbrev TT (i : B) (ι : B' → B) (S' : Finset (B' →₀ ℝ)) : Finset (B →₀ ℝ) :=
  insert (-F16.simpleRoot i) (S'.image (Finsupp.mapDomain ι))

variable {χ : Bicolouring cs} {i : B} {χ' : Bicolouring cs'} {ι : B' → B}

theorem card_eq (hP : Pres χ i χ' ι) : Fintype.card B' + 1 = Fintype.card B := by
  classical
  have h1 : (Finset.univ.image ι).card = Fintype.card B' := by
    rw [Finset.card_image_of_injective _ hP.inj, Finset.card_univ]
  have h2 : Finset.univ.image ι = Finset.univ.erase i := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    exact (hP.rng k).symm
  have h3 := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [← h2, h1, Finset.card_univ] at h3
  exact h3

theorem map_out (hP : Pres χ i χ' ι) (y : B' →₀ ℝ) : Finsupp.mapDomain ι y i = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨k', hk'⟩
  exact ((hP.rng i).2 ⟨k', hk'⟩) rfl

theorem nonneg_map (hP : Pres χ i χ' ι) {x : B' →₀ ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∀ k, 0 ≤ Finsupp.mapDomain ι x k := by
  intro k
  by_cases hk : k = i
  · subst hk; rw [map_out hP]
  · obtain ⟨k', rfl⟩ := (hP.rng k).1 hk
    rw [Finsupp.mapDomain_apply_of_injective hP.inj]; exact hx k'

theorem pos_map (hP : Pres χ i χ' ι) {β' : B' →₀ ℝ} (hβ : β' ∈ positiveRoots cs') :
    Finsupp.mapDomain ι β' ∈ positiveRoots cs := by
  obtain ⟨hAB, -⟩ := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc
  have ha' : β' ∈ F16.aPos cs' := (F16.mem_aPos cs' β').2 (Or.inl hβ)
  have h1 := (hAB (Finsupp.mapDomain ι β')).1 ⟨β', ha', rfl⟩
  rcases (F16.mem_aPos cs _).1 h1.1 with hp | ⟨k, hk⟩
  · exact hp
  · exfalso
    have hn := nonneg_map hP hβ.2 k
    rw [hk] at hn
    norm_num [F16.simpleRoot] at hn

theorem pos_lift (hP : Pres χ i χ' ι) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hi : β i = 0) :
    ∃ β' ∈ positiveRoots cs', Finsupp.mapDomain ι β' = β := by
  obtain ⟨hAB, -⟩ := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc
  have hb : β ∈ F16.aPos cs := (F16.mem_aPos cs β).2 (Or.inl hβ)
  obtain ⟨β', hβ'a, hβ'm⟩ := (hAB β).2 ⟨hb, fun k hk => by
    by_cases hki : k = i
    · subst hki; exact hi
    · obtain ⟨k', hk'⟩ := (hP.rng k).1 hki
      exact absurd hk' (hk k')⟩
  refine ⟨β', ?_, hβ'm⟩
  rcases (F16.mem_aPos cs' β').1 hβ'a with hp | ⟨k', hk'⟩
  · exact hp
  · exfalso
    have hn := hβ.2 (ι k')
    rw [← hβ'm, Finsupp.mapDomain_apply_of_injective hP.inj, hk'] at hn
    norm_num [F16.simpleRoot] at hn

theorem map_sum' {X : Type} (ι : B' → B) (s : Finset X) (f : X → B' →₀ ℝ) :
    Finsupp.mapDomain ι (∑ x ∈ s, f x) = ∑ x ∈ s, Finsupp.mapDomain ι (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.mapDomain_add, ih, Finset.sum_insert ha]

theorem pair_neg_simple (χ : Bicolouring cs) (e : Bool) (i : B) (y : B →₀ ℝ) :
    E1.formP M y (E1.lamP (Glue.toF16 χ) e (-F16.simpleRoot i)) = 0 ↔ y i = 0 := by
  classical
  rw [HXG2Aux.pair_lam, Finset.sum_eq_single i]
  · by_cases h : χ.colour i = e <;> simp [h, F16.simpleRoot]
  · intro k _ hk
    have : i ≠ k := fun h => hk h.symm
    simp [F16.simpleRoot, Finsupp.single_apply, this]
  · simp

theorem form_lam (hP : Pres χ i χ' ι) (e : Bool) (y' b' : B' →₀ ℝ) :
    E1.formP M (Finsupp.mapDomain ι y') (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain ι b')) =
      E1.formP M' y' (E1.lamP (Glue.toF16 χ') e b') := by
  obtain ⟨h0, -, -, h4⟩ := E4A2.unitProof_E4A2 B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc e
  calc E1.formP M (Finsupp.mapDomain ι y') (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain ι b'))
      = E1.formP M (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain ι b')) (Finsupp.mapDomain ι y') :=
        HXE1Aux.fsymm _ _
    _ = E1.formP M (Finsupp.mapDomain ι (E1.lamP (Glue.toF16 χ') e b')) (Finsupp.mapDomain ι y') :=
        (h4 b' y').symm
    _ = E1.formP M (Finsupp.mapDomain ι y') (Finsupp.mapDomain ι (E1.lamP (Glue.toF16 χ') e b')) :=
        HXE1Aux.fsymm _ _
    _ = E1.formP M' y' (E1.lamP (Glue.toF16 χ') e b') := (h0 _ _).symm

theorem eform_map (hP : Pres χ i χ' ι) (e : Bool) (x' y' : B' →₀ ℝ) :
    E1.Eform (Glue.toF16 χ') e x' y' = E1.Eform (Glue.toF16 χ) e (Finsupp.mapDomain ι x') (Finsupp.mapDomain ι y') := by
  obtain ⟨-, hEq, -, -⟩ := E4A2.unitProof_E4A2 B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc e
  exact hEq x' y'

theorem e4c_iff (hP : Pres χ i χ' ι) (S : Finset (B →₀ ℝ)) :
    (S ∈ F16.gammaC (Glue.toF16 χ) ∧ -F16.simpleRoot i ∈ S) ↔
      ∃ S' ∈ F16.gammaC (Glue.toF16 χ'), S = TT i ι S' := by
  classical
  have := E4C.unitProof_E4C B W M cs (Glue.toF16 χ) i B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.rng hP.hM hP.hc S
  convert this

theorem mem_Phi_iff (hP : Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) {β' : B' →₀ ℝ}
    (hβ : β' ∈ positiveRoots cs') :
    β' ∈ G3.PhiS χ' e S' ↔ Finsupp.mapDomain ι β' ∈ G3.PhiS χ e (TT i ι S') := by
  unfold G3.PhiS
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, hz⟩
    refine ⟨(pos_map hP hβ).1, fun b hb => ?_⟩
    rw [Finset.mem_insert, Finset.mem_image] at hb
    rcases hb with rfl | ⟨b', hb', rfl⟩
    · exact (pair_neg_simple χ e i _).2 (map_out hP _)
    · rw [form_lam hP]; exact hz b' hb'
  · rintro ⟨-, hz⟩
    refine ⟨hβ.1, fun b' hb' => ?_⟩
    rw [← form_lam hP]
    exact hz _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'))

theorem basic_iff (hP : Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) {γ' : B' →₀ ℝ}
    (hγ : γ' ∈ positiveRoots cs') :
    G1.IsBasic cs (G3.PhiS χ e (TT i ι S')) (Finsupp.mapDomain ι γ') ↔
      G1.IsBasic cs' (G3.PhiS χ' e S') γ' := by
  unfold G1.IsBasic
  constructor
  · rintro ⟨h1, h2, hnd⟩
    refine ⟨(mem_Phi_iff hP e S' hγ).2 h1, hγ, ?_⟩
    rintro ⟨T', c', hT', hs⟩
    apply hnd
    have hli : Function.LeftInverse (Function.invFun (Finsupp.mapDomain ι : (B' →₀ ℝ) → (B →₀ ℝ))) (Finsupp.mapDomain ι : (B' →₀ ℝ) → (B →₀ ℝ)) :=
      Function.leftInverse_invFun (Finsupp.mapDomain_injective hP.inj)
    refine ⟨T'.image (Finsupp.mapDomain ι), fun β => c' (Function.invFun (Finsupp.mapDomain ι : (B' →₀ ℝ) → (B →₀ ℝ)) β), ?_, ?_⟩
    · intro β hβ
      rw [Finset.mem_image] at hβ
      obtain ⟨β', hβ', rfl⟩ := hβ
      obtain ⟨a1, a2, a3, a4⟩ := hT' β' hβ'
      refine ⟨(mem_Phi_iff hP e S' a2).1 a1, pos_map hP a2, fun h => a3 (Finsupp.mapDomain_injective hP.inj h), ?_⟩
      show 0 ≤ c' (Function.invFun (Finsupp.mapDomain ι : (B' →₀ ℝ) → (B →₀ ℝ)) (Finsupp.mapDomain ι β'))
      rw [hli β']; exact a4
    · rw [Finset.sum_image (fun x _ y _ h => Finsupp.mapDomain_injective hP.inj h)]
      simp only [hli _]
      rw [hs, map_sum']
      apply Finset.sum_congr rfl
      intro β' _
      rw [Finsupp.mapDomain_smul]
  · rintro ⟨h1, h2, hnd⟩
    refine ⟨(mem_Phi_iff hP e S' hγ).1 h1, pos_map hP hγ, ?_⟩
    rintro ⟨T, c, hT, hs⟩
    apply hnd
    have hex : ∀ β ∈ T, ∃ β' ∈ positiveRoots cs', Finsupp.mapDomain ι β' = β := by
      intro β hβ
      obtain ⟨a1, a2, -, -⟩ := hT β hβ
      refine pos_lift hP a2 ?_
      exact (pair_neg_simple χ e i β).1 (a1.2 _ (Finset.mem_insert_self _ _))
    let g : (B →₀ ℝ) → (B' →₀ ℝ) := fun β =>
      @dite _ (∃ β', β' ∈ positiveRoots cs' ∧ Finsupp.mapDomain ι β' = β) (Classical.propDecidable _)
        (fun h => h.choose) (fun _ => 0)
    have hg : ∀ β ∈ T, g β ∈ positiveRoots cs' ∧ Finsupp.mapDomain ι (g β) = β := by
      intro β hβ
      obtain ⟨β', hβ'1, hβ'2⟩ := hex β hβ
      have h : ∃ β', β' ∈ positiveRoots cs' ∧ Finsupp.mapDomain ι β' = β := ⟨β', hβ'1, hβ'2⟩
      have : g β = h.choose := by simp only [g]; exact dif_pos h
      rw [this]
      exact h.choose_spec
    refine ⟨T.image g, fun β' => c (Finsupp.mapDomain ι β'), ?_, ?_⟩
    · intro β' hβ'
      rw [Finset.mem_image] at hβ'
      obtain ⟨β, hβT, rfl⟩ := hβ'
      obtain ⟨hg1, hg2⟩ := hg β hβT
      obtain ⟨a1, a2, a3, a4⟩ := hT β hβT
      refine ⟨(mem_Phi_iff hP e S' hg1).2 (by rw [hg2]; exact a1), hg1, ?_, ?_⟩
      · intro h
        apply a3
        rw [← hg2, h]
      · show 0 ≤ c (Finsupp.mapDomain ι (g β))
        rw [hg2]; exact a4
    · apply Finsupp.mapDomain_injective hP.inj
      rw [hs, Finset.sum_image (fun x hx y hy h => by
        rw [← (hg x hx).2, ← (hg y hy).2, h]), map_sum']
      apply Finset.sum_congr rfl
      intro β hβ
      beta_reduce
      rw [Finsupp.mapDomain_smul, (hg β hβ).2]

theorem basic_lift (hP : Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) {γ : B →₀ ℝ}
    (hγ : G1.IsBasic cs (G3.PhiS χ e (TT i ι S')) γ) :
    ∃ γ', γ = Finsupp.mapDomain ι γ' ∧ γ' ∈ positiveRoots cs' ∧ G1.IsBasic cs' (G3.PhiS χ' e S') γ' := by
  obtain ⟨γ', hγ'p, rfl⟩ := pos_lift hP hγ.2.1
    ((pair_neg_simple χ e i γ).1 (hγ.1.2 _ (Finset.mem_insert_self _ _)))
  exact ⟨γ', rfl, hγ'p, (basic_iff hP e S' hγ'p).1 hγ⟩

theorem nonbasic_lift (hP : Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) {γ : B →₀ ℝ}
    (hγ : G1.IsNonBasic cs (G3.PhiS χ e (TT i ι S')) γ) :
    ∃ γ', γ = Finsupp.mapDomain ι γ' ∧ G1.IsNonBasic cs' (G3.PhiS χ' e S') γ' := by
  obtain ⟨h1, h2, h3⟩ := hγ
  obtain ⟨γ', hγ'p, rfl⟩ := pos_lift hP h2
    ((pair_neg_simple χ e i γ).1 (h1.2 _ (Finset.mem_insert_self _ _)))
  exact ⟨γ', rfl, (mem_Phi_iff hP e S' hγ'p).2 h1, hγ'p, fun hb => h3 ((basic_iff hP e S' hγ'p).2 hb)⟩

theorem first_lift (hP : Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) {β : B →₀ ℝ}
    (hβ : G2.IsFirst χ e (G3.PhiS χ e (TT i ι S')) β) :
    ∃ β', β = Finsupp.mapDomain ι β' ∧ G2.IsFirst χ' e (G3.PhiS χ' e S') β' := by
  obtain ⟨h1, β2, h2, hne, hE⟩ := hβ
  obtain ⟨β', rfl, -, h1'⟩ := basic_lift hP e S' h1
  obtain ⟨β2', rfl, -, h2'⟩ := basic_lift hP e S' h2
  refine ⟨β', rfl, h1', β2', h2', fun h => hne (by rw [h]), ?_⟩
  rw [eform_map hP e]
  exact hE

theorem card_TT (hP : Pres χ i χ' ι) (S' : Finset (B' →₀ ℝ)) : (TT i ι S').card = S'.card + 1 := by
  have hn : -F16.simpleRoot i ∉ S'.image (Finsupp.mapDomain ι) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨x, -, hx⟩ := h
    have := map_out hP x
    rw [hx] at this
    simp [F16.simpleRoot] at this
  unfold TT
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective hP.inj)]

theorem conc' (hP : Pres χ i χ' ι) (S' : Finset (B' →₀ ℝ)) (b' : B' →₀ ℝ)
    (h1 : insert b' S' ∈ F16.gammaC (Glue.toF16 χ')) (h2 : (insert b' S').card = Fintype.card B' - 1) :
    insert (Finsupp.mapDomain ι b') (TT i ι S') ∈ F16.gammaC (Glue.toF16 χ) ∧
      (insert (Finsupp.mapDomain ι b') (TT i ι S')).card = Fintype.card B - 1 := by
  have hcard := card_eq hP
  have heq : insert (Finsupp.mapDomain ι b') (TT i ι S') = TT i ι (insert b' S') := by
    unfold TT
    rw [Finset.image_insert, Finset.insert_comm]
  rw [heq]
  refine ⟨((e4c_iff hP _).2 ⟨_, h1, rfl⟩).1, ?_⟩
  have hn : -F16.simpleRoot i ∉ (insert b' S').image (Finsupp.mapDomain ι) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨x, -, hx⟩ := h
    have := map_out hP x
    rw [hx] at this
    simp [F16.simpleRoot] at this
  unfold TT
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective hP.inj)]
  have hpos : 0 < (insert b' S').card := Finset.card_pos.2 ⟨b', Finset.mem_insert_self _ _⟩
  omega

end Gen

end HXG3C1Aux

theorem G3C1.unitProof_G3C1 : G3C1.UNIT_G3C1 := by
  classical
  intro B W _ M _ _ cs n hIH hn χ e T hHyp hi
  obtain ⟨hn2, hTc, hTcard⟩ := hHyp
  obtain ⟨i, hi⟩ := hi
  let K : Set B := {k | k ≠ i}
  let cs' := F13.Para.paraSystem cs K
  have hcomm : ∀ k l : K, χ.colour k.1 = χ.colour l.1 → Commute (cs'.simple k) (cs'.simple l) := by
    intro k l hkl
    have hc := (χ.comm k.1 l.1 hkl).eq
    show cs'.simple k * cs'.simple l = cs'.simple l * cs'.simple k
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple, F13.Para.paraSystem_simple]
    exact hc
  let χ' : F26.Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
  have hP : HXG3C1Aux.Pres χ i χ' (Subtype.val : K → B) :=
    ⟨Subtype.val_injective, fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩,
      fun k l => rfl, fun k => rfl⟩
  have hcard := HXG3C1Aux.card_eq hP
  obtain ⟨S', hS'c, hTeq⟩ := (HXG3C1Aux.e4c_iff hP T).1 ⟨hTc, hi⟩
  subst hTeq
  have hTc2 := HXG3C1Aux.card_TT hP S'
  have hS'card : S'.card = Fintype.card K - 2 := by omega
  have hIHS := hIH K (F13.parabolic cs K) (F13.restrictMatrix M K) cs' χ' e S' (by omega) (by omega) hS'c hS'card
  obtain ⟨hA, hB⟩ := hIHS
  refine ⟨?_, ?_⟩
  · intro γ γm hγ hγm hne
    obtain ⟨γ', rfl, -, hγ'⟩ := HXG3C1Aux.basic_lift hP e S' hγ
    obtain ⟨γm', rfl, -, hγm'⟩ := HXG3C1Aux.basic_lift hP e S' hγm
    obtain ⟨b1, b2, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
      hA γ' γm' hγ' hγm' (fun h => hne (by rw [h]))
    obtain ⟨c1, c2⟩ := HXG3C1Aux.conc' hP S' b1 a1 (by omega)
    obtain ⟨c3, c4⟩ := HXG3C1Aux.conc' hP S' b2 a3 (by omega)
    refine ⟨Finsupp.mapDomain (Subtype.val : K → B) b1, Finsupp.mapDomain (Subtype.val : K → B) b2,
      c1, c2, c3, c4, ?_, ?_, ?_, ?_⟩
    · rw [HXG3C1Aux.form_lam hP]; exact a5
    · rw [HXG3C1Aux.form_lam hP]; exact a6
    · rw [HXG3C1Aux.form_lam hP]; exact a7
    · rw [HXG3C1Aux.form_lam hP]; exact a8
  · intro γ β₁ hγ hβ
    obtain ⟨γ', rfl, hγ'⟩ := HXG3C1Aux.nonbasic_lift hP e S' hγ
    obtain ⟨β', rfl, hβ'⟩ := HXG3C1Aux.first_lift hP e S' hβ
    obtain ⟨b, a1, a2, a3, a4⟩ := hB γ' β' hγ' hβ'
    obtain ⟨c1, c2⟩ := HXG3C1Aux.conc' hP S' b a1 (by omega)
    refine ⟨Finsupp.mapDomain (Subtype.val : K → B) b, c1, c2, ?_, ?_⟩
    · rw [HXG3C1Aux.form_lam hP]; exact a3
    · rw [HXG3C1Aux.form_lam hP]; exact a4
