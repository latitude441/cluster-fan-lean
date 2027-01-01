/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend
public import Library.Steps.Rotcm
public import Library.Steps.Fanplace
public import Library.Steps.Fantrunc
public import Library.Steps.Fanflip
public import Library.Steps.Clstab
public import Library.Steps.Clchart
public import Library.Base078.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Part 1

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LAMPOLY

open F1 F16

/-- There are a real vector space `E` of finite dimension, linear forms `g a` and numbers `h a`, one pair for each
vertex `a` of `K`, such that the set `P` of the points `y` with `g a y ≤ h a` for all vertices `a` (1) has a point with all inequalities strict, (2) is bounded (each linear form is
bounded on it), and (3) the sets of the vertices `a` with `g a y = h a`, for the points `y` of `P`, are exactly the faces of `K`; and (4) `P` is simple: each facet of `K` (each vertex of
`P`) has exactly `dim E` elements, and the forms of a face are linearly independent. So `P` is a simple polytope, its facets are the vertices of `K`, and its faces `≠ ∅` are, with the
order reversed, the faces of `K`. -/
def IsDualOfSimplePolytope {A : Type*} [LinearOrder A] (K : Finset (Finset A)) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E) (g : A → Module.Dual ℝ E) (h : A → ℝ),
    (∃ y, ∀ a ∈ verts K, g a y < h a) ∧
    (∀ f : Module.Dual ℝ E, ∃ C : ℝ, ∀ y, (∀ a ∈ verts K, g a y ≤ h a) → f y ≤ C) ∧
    (∀ S, S ∈ K ↔ ∃ y, (∀ a ∈ verts K, g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ verts K ∧ g a y = h a) ∧
    (∀ S ∈ facets K, S.card = Module.finrank ℝ E) ∧ ∀ S ∈ K, LinearIndependent ℝ fun a : S => g a

section Core

variable {A : Type*} [LinearOrder A] {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {K : Finset (Finset A)} {V : Finset A}
  {g : A → Module.Dual ℝ E} {h : A → ℝ}
  (hC : IsComplex K)
  (hb : ∀ f : Module.Dual ℝ E, ∃ C : ℝ, ∀ y, (∀ a ∈ V, g a y ≤ h a) → f y ≤ C)
  (hK : ∀ S, S ∈ K ↔ ∃ y, (∀ a ∈ V, g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ V ∧ g a y = h a)

include hC hK in
/-- the forms of a face are linearly independent -/
theorem indep {S : Finset A} (hS : S ∈ K) : LinearIndependent ℝ fun a : S => g a := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ a
  obtain ⟨y, hy, hyS⟩ := (hK S).1 hS
  obtain ⟨z, hz, hzS⟩ := (hK (S.erase a)).1 (hC.2 S hS _ (Finset.erase_subset _ _))
  have h1 := congrArg (fun f : Module.Dual ℝ E => f (z - y)) hμ
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h1
  rw [Finset.sum_eq_single a] at h1
  · have haV := (hyS a).1 a.2
    have h2 : g a z ≠ h a := fun h' => by simpa using (hzS a).2 ⟨haV.1, h'⟩
    have h3 := lt_of_le_of_ne (hz a haV.1) h2
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · rw [map_sub, haV.2] at h; linarith
  · intro b _ hba
    have hb1 : (b : A) ∈ S.erase a := Finset.mem_erase.2 ⟨fun h' => hba (Subtype.ext h'), b.2⟩
    rw [map_sub, ((hzS b).1 hb1).2, ((hyS b).1 b.2).2, sub_self, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ a) h'

include hC hK in
theorem card_le {S : Finset A} (hS : S ∈ K) : S.card ≤ Module.finrank ℝ E := by
  have := (indep hC hK hS).fintype_card_le_finrank
  rwa [Fintype.card_coe, Subspace.dual_finrank_eq] at this

include hb in
/-- a move from a point of the polytope that does not cross a tight facet ends at a new facet -/
theorem step {y v : E} (hy : ∀ a ∈ V, g a y ≤ h a) (hv : v ≠ 0) (ht : ∀ a ∈ V, g a y = h a → g a v ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ a ∈ V, g a (y + t • v) ≤ h a) ∧ ∃ b ∈ V, 0 < g b v ∧ g b (y + t • v) = h b := by
  have hev : ∀ a (t : ℝ), g a (y + t • v) = g a y + t * g a v := fun a t => by rw [map_add, map_smul, smul_eq_mul]
  have hne : (V.filter fun b => 0 < g b v).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ E, f v ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℝ v).1 hcon)
    obtain ⟨C, hC⟩ := hb ((f v)⁻¹ • f)
    have := hC (y + (max 0 (C - (f v)⁻¹ * f y) + 1) • v) fun a ha => by
      rw [hev]
      have h1 := hc ha
      have h2 := hy a ha
      have h3 : 0 ≤ max 0 (C - (f v)⁻¹ * f y) + 1 := by positivity
      nlinarith
    rw [LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, inv_mul_cancel₀ hf] at this
    have h4 := le_max_right 0 (C - (f v)⁻¹ * f y)
    linarith
  obtain ⟨b, hbN, hmin⟩ := Finset.exists_min_image _ (fun b => (h b - g b y) / g b v) hne
  obtain ⟨hbV, hbv⟩ := Finset.mem_filter.1 hbN
  have hpos : 0 < h b - g b y := by
    have h1 := hy b hbV
    rcases eq_or_lt_of_le h1 with h2 | h2
    · have := ht b hbV h2; linarith
    · linarith
  refine ⟨(h b - g b y) / g b v, div_pos hpos hbv, fun a ha => ?_, b, hbV, hbv, ?_⟩
  · rw [hev]
    by_cases hav : 0 < g a v
    · have := hmin a (Finset.mem_filter.2 ⟨ha, hav⟩)
      have := (le_div_iff₀ hav).1 this
      linarith
    · have h1 := hy a ha
      have h2 := div_pos hpos hbv
      nlinarith
  · rw [hev, div_mul_cancel₀ _ hbv.ne']; ring

include hC hb hK in
/-- each face is in a face with `dim E` elements -/
theorem extend {S : Finset A} (hS : S ∈ K) : ∃ F ∈ K, S ⊆ F ∧ F.card = Module.finrank ℝ E := by
  obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℝ E - S.card := ⟨_, rfl⟩
  induction n generalizing S with
  | zero => exact ⟨S, hS, Finset.Subset.refl S, le_antisymm (card_le hC hK hS) (by omega)⟩
  | succ n ih =>
    obtain ⟨y, hy, hyS⟩ := (hK S).1 hS
    let L : E →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun a => g a
    have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; omega)
    obtain ⟨v, hvk, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hv0 : ∀ a ∈ S, g a v = 0 := fun a ha => congrFun (LinearMap.mem_ker.1 hvk) ⟨a, ha⟩
    obtain ⟨t, ht, hP, b, hbV, hbv, hbt⟩ := step hb hy hv fun a ha hat => (hv0 a ((hyS a).2 ⟨ha, hat⟩)).le
    let T := V.filter fun a => g a (y + t • v) = h a
    have hT : T ∈ K := (hK T).2 ⟨_, hP, fun a => Finset.mem_filter⟩
    have hST : S ⊆ T := fun a ha => Finset.mem_filter.2 ⟨((hyS a).1 ha).1, by rw [map_add, map_smul, hv0 a ha, smul_zero, add_zero]; exact ((hyS a).1 ha).2⟩
    have hbT : b ∈ T := Finset.mem_filter.2 ⟨hbV, hbt⟩
    have hbS : b ∉ S := fun h' => by rw [hv0 b h'] at hbv; exact lt_irrefl _ hbv
    have hlt : S.card < T.card := Finset.card_lt_card ⟨hST, fun h' => hbS (h' hbT)⟩
    have := card_le hC hK hT
    -- `T` may be larger by more than one: take the strong form of the induction
    obtain ⟨T', hST', hT'T, hc⟩ : ∃ T', S ⊆ T' ∧ T' ⊆ T ∧ T'.card = S.card + 1 := ⟨insert b S, Finset.subset_insert _ _, Finset.insert_subset hbT hST, Finset.card_insert_of_notMem hbS⟩
    obtain ⟨F, hF, h1, h2⟩ := ih (hC.2 T hT T' hT'T) (by omega)
    exact ⟨F, hF, hST'.trans h1, h2⟩

include hC hb hK in
theorem facets_card {S : Finset A} (hS : S ∈ facets K) : S.card = Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
  obtain ⟨F, hF, h3, h4⟩ := extend hC hb hK h1
  rw [h2 F hF h3]; exact h4

/-- a finite set with a one-to-one real function is listed in the order of the function -/
theorem enum {X : Type*} [Nonempty X] (𝓕 : Finset X) (ψ : X → ℝ) (hψ : Set.InjOn ψ 𝓕) :
    ∃ Fc : ℕ → X, (∀ i < 𝓕.card, Fc i ∈ 𝓕) ∧ (∀ x ∈ 𝓕, ∃ i < 𝓕.card, Fc i = x) ∧ ∀ i j, i < j → j < 𝓕.card → ψ (Fc i) < ψ (Fc j) := by
  classical
  have hc : (𝓕.image ψ).card = 𝓕.card := Finset.card_image_of_injOn hψ
  let e := (𝓕.image ψ).orderEmbOfFin hc
  have hex : ∀ i : Fin 𝓕.card, ∃ x ∈ 𝓕, ψ x = e i := fun i => Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hc i)
  choose f hf hfe using hex
  refine ⟨fun i => if hi : i < 𝓕.card then f ⟨i, hi⟩ else Classical.arbitrary X, fun i hi => ?_, fun x hx => ?_, fun i j hij hj => ?_⟩
  · dsimp only; rw [dif_pos hi]; exact hf _
  · have : ψ x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem ψ hx)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, i.2, by dsimp only; rw [dif_pos i.2]; exact hψ (hf i) hx ((hfe i).trans hi)⟩
  · dsimp only
    rw [dif_pos hj, dif_pos (hij.trans hj), hfe, hfe]
    exact e.strictMono hij

include hC hb hK in
/-- Order the facets by a generic linear form at the vertices of the simple polytope. -/
theorem shell_core : SHL.Shellable K := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℝ E := ⟨_, rfl⟩
  have hex : ∀ S : Finset A, ∃ y, S ∈ K → (∀ a ∈ V, g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ V ∧ g a y = h a := fun S => by
    by_cases hS : S ∈ K
    · obtain ⟨y, hy⟩ := (hK S).1 hS; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' hS⟩
  choose y hy using hex
  let 𝓕 := K.filter fun F => F.card = n
  have hF : ∀ {F}, F ∈ 𝓕 ↔ F ∈ K ∧ F.card = n := Finset.mem_filter
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (ι := {p : 𝓕 × 𝓕 // p.1 ≠ p.2}) (fun p => y p.1.1 - y p.1.2) fun p h0 => p.2 (Subtype.ext (Finset.ext fun a => by
    rw [((hy _ (hF.1 p.1.1.2).1).2 a), ((hy _ (hF.1 p.1.2.2).1).2 a), sub_eq_zero.1 h0]))
  have hinj : Set.InjOn (fun F => -φ (y F)) (𝓕 : Set (Finset A)) := fun F h1 G h2 h12 => by
    by_contra hne
    apply hφ ⟨(⟨F, h1⟩, ⟨G, h2⟩), fun h' => hne (congrArg Subtype.val h')⟩
    have : -φ (y F) = -φ (y G) := h12
    show φ (y F - y G) = 0
    rw [map_sub]; linarith
  obtain ⟨Fc, h1, h2, h3⟩ := enum 𝓕 _ hinj
  have hdim : dim K + 1 = n := by
    have : K.sup Finset.card = n := le_antisymm (Finset.sup_le fun S hS => hn ▸ card_le hC hK hS) (by
      obtain ⟨F, hFK, -, hFn⟩ := extend hC hb hK hC.1
      rw [hn, ← hFn]; exact Finset.le_sup (f := Finset.card) hFK)
    unfold dim; rw [this]; ring
  refine ⟨𝓕.card, Fc, ?_, fun S => ?_, fun i hi => by rw [hdim, (hF.1 (h1 i hi)).2], fun i j hij hj => ?_⟩
  · obtain ⟨F, hFK, -, hFn⟩ := extend hC hb hK hC.1
    exact Finset.card_pos.2 ⟨F, hF.2 ⟨hFK, hFn.trans hn.symm⟩⟩
  · constructor
    · intro hS
      obtain ⟨F, hFK, hSF, hFn⟩ := extend hC hb hK hS
      obtain ⟨i, hi, rfl⟩ := h2 F (hF.2 ⟨hFK, hFn.trans hn.symm⟩)
      exact ⟨i, hi, hSF⟩
    · rintro ⟨i, hi, hS⟩; exact hC.2 _ (hF.1 (h1 i hi)).1 _ hS
  have hlt := h3 i j hij hj
  refine ⟨fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt, ?_⟩
  obtain ⟨F, hFd⟩ : ∃ F, F = Fc j := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = Fc i := ⟨_, rfl⟩
  have hFm : F ∈ 𝓕 := hFd ▸ h1 j hj
  have hGm : G ∈ 𝓕 := hGd ▸ h1 i (hij.trans hj)
  rw [← hFd, ← hGd] at hlt ⊢
  beta_reduce at hlt
  obtain ⟨hFK, hFn⟩ := hF.1 hFm
  obtain ⟨hyF, hyF'⟩ := hy F hFK
  obtain ⟨hyG, hyG'⟩ := hy G (hF.1 hGm).1
  -- the coordinates at the vertex of `F`
  let L : E →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun a => g a
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (F → ℝ) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hFn, hn]
  have hLi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hsp := (indep hC hK hFK).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, Subspace.dual_finrank_eq, hFn, hn])
    refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun f => ?_
    have hf : f ∈ Submodule.span ℝ (Set.range fun a : F => g a) := hsp ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, rfl⟩; exact congrFun hv a
    · rfl
    · intro a b _ _ ha hb; rw [LinearMap.add_apply, ha, hb, add_zero]
    · intro r a _ ha; rw [LinearMap.smul_apply, ha, smul_zero]
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hLi
  choose e he using fun a : F => hLs (Pi.single a 1)
  have he' : ∀ a b : F, g b (e a) = if b = a then 1 else 0 := fun a b => by
    have := congrFun (he a) b
    rwa [Pi.single_apply] at this
  have hsum : y G - y F = ∑ a : F, (g a (y G - y F)) • e a := hLi (by
    funext b
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single b]
    · show g b (y G - y F) = g b ((g b (y G - y F)) • e b)
      rw [map_smul, he', ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro a _ hab
      show g b ((g a (y G - y F)) • e a) = 0
      rw [map_smul, he', ite_eq_right (Ne.symm hab), smul_zero]
    · intro h'; exact absurd (Finset.mem_univ b) h')
  have hpos : 0 < φ (y G - y F) := by rw [map_sub]; linarith
  rw [hsum, map_sum] at hpos
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, 0 < φ ((g (a : F) (y G - y F)) • e a) := by
    by_contra hc; push Not at hc
    exact absurd hpos (not_lt.2 (Finset.sum_nonpos hc))
  rw [map_smul, smul_eq_mul, map_sub] at ha
  have haF := (hyF' a).1 a.2
  have hle := hyG a haF.1
  rw [haF.2] at ha
  have hea : φ (e a) < 0 := by
    by_contra hc; push Not at hc
    have : (g a (y G) - h a) * φ (e a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc
    linarith
  have haG : (a : A) ∉ G := fun h' => by rw [((hyG' a).1 h').2, sub_self, zero_mul] at ha; exact lt_irrefl _ ha
  have hen : -e a ≠ 0 := fun h' => by rw [neg_eq_zero.1 h', map_zero] at hea; exact lt_irrefl _ hea
  obtain ⟨t, ht, hP, b, hbV, hbv, hbt⟩ := step hb hyF hen fun b hb hbt => by
    have := he' a ⟨b, (hyF' b).2 ⟨hb, hbt⟩⟩
    rw [map_neg, this]; split_ifs <;> norm_num
  have hval : ∀ c : F, g c (y F + t • -e a) = h c - if c = a then t else 0 := fun c => by
    rw [map_add, map_smul, map_neg, he', ((hyF' c).1 c.2).2]; split_ifs <;> simp [sub_eq_add_neg]
  let T := V.filter fun c => g c (y F + t • -e a) = h c
  have hT : T ∈ K := (hK T).2 ⟨_, hP, fun c => Finset.mem_filter⟩
  have hbF : b ∉ F := fun h' => by
    have := he' a ⟨b, h'⟩
    rw [map_neg, this] at hbv; split_ifs at hbv <;> norm_num at hbv
  have haT : (a : A) ∉ T := fun h' => by
    have h4 := (Finset.mem_filter.1 h').2
    rw [hval a, ite_eq_left rfl] at h4; linarith
  have hsub : insert b (F.erase a) ⊆ T := Finset.insert_subset (Finset.mem_filter.2 ⟨hbV, hbt⟩) fun c hc => by
    obtain ⟨hca, hcF⟩ := Finset.mem_erase.1 hc
    exact Finset.mem_filter.2 ⟨((hyF' c).1 hcF).1, by rw [hval ⟨c, hcF⟩, ite_eq_right fun h' => hca (congrArg Subtype.val h'), sub_zero]⟩
  have hcard : (insert b (F.erase a)).card = n := by
    rw [Finset.card_insert_of_notMem fun h' => hbF (Finset.mem_of_mem_erase h'), Finset.card_erase_add_one a.2, hFn]
  have hTc := card_le hC hK hT
  have hTe : insert b (F.erase a) = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hTm : T ∈ 𝓕 := hF.2 ⟨hT, by rw [← hTe, hcard]⟩
  -- the vertex of `T` is the end of the edge
  have hyT : y T = y F + t • -e a := by
    have hTn : T.card = n := (hF.1 hTm).2
    have hsp := (indep hC hK hT).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, Subspace.dual_finrank_eq, hTn, hn])
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
    have hf : f ∈ Submodule.span ℝ (Set.range fun a : T => g a) := hsp ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨c, rfl⟩
      dsimp only
      rw [map_sub, (((hy T hT).2 c).1 c.2).2, (Finset.mem_filter.1 c.2).2, sub_self]
    · rfl
    · intro a b _ _ ha hb; rw [LinearMap.add_apply, ha, hb, add_zero]
    · intro r a _ ha; rw [LinearMap.smul_apply, ha, smul_zero]
  obtain ⟨k, hk, hkT⟩ := h2 T hTm
  have hkj : k < j := by
    by_contra hc
    have hlt' : -φ (y T) < -φ (y F) := by
      rw [hyT, map_add, map_smul, map_neg, smul_eq_mul]; nlinarith
    rcases eq_or_lt_of_le (not_lt.1 hc) with h' | h'
    · rw [← h', ← hFd] at hkT; rw [← hkT] at hlt'; exact lt_irrefl _ hlt'
    · have := h3 j k h' hk
      rw [hkT, ← hFd] at this; exact lt_asymm this hlt'
  refine ⟨k, hkj, ?_, a, a.2, ?_⟩
  · rw [hkT, ← hTe]
    intro c hc
    obtain ⟨hcG, hcF⟩ := Finset.mem_inter.1 hc
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h' => haG (h' ▸ hcG), hcF⟩)
  · rw [hkT, ← hTe]
    ext c
    rw [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h', h''⟩
      · exact absurd h'' hbF
      · exact h'
    · intro h'; exact ⟨Or.inr h', Finset.mem_of_mem_erase h'⟩

end Core

theorem IsDualOfSimplePolytope.shellable {A : Type*} [LinearOrder A] {K : Finset (Finset A)} (hC : IsComplex K) (h : IsDualOfSimplePolytope K) : SHL.Shellable K := by
  obtain ⟨E, _, _, _, g, h, -, hb, hK, -⟩ := h
  exact shell_core hC hb hK

/-- the conditions (1) and (4) follow from the other two -/
theorem IsDualOfSimplePolytope.mk' {A : Type*} [LinearOrder A] {K : Finset (Finset A)} (hC : IsComplex K) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (g : A → Module.Dual ℝ E) (h : A → ℝ) (hb : ∀ f : Module.Dual ℝ E, ∃ C : ℝ, ∀ y, (∀ a ∈ verts K, g a y ≤ h a) → f y ≤ C)
    (hK : ∀ S, S ∈ K ↔ ∃ y, (∀ a ∈ verts K, g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ verts K ∧ g a y = h a) : IsDualOfSimplePolytope K := by
  refine ⟨E, inferInstance, inferInstance, inferInstance, g, h, ?_, hb, hK, fun S hS => facets_card hC hb hK hS, fun S hS => indep hC hK hS⟩
  obtain ⟨y, hy, hy'⟩ := (hK ∅).1 hC.1
  exact ⟨y, fun a ha => lt_of_le_of_ne (hy a ha) fun h' => absurd ((hy' a).2 ⟨ha, h'⟩) (Finset.notMem_empty a)⟩

end LAMPOLY

-- Part 2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LAMPOLY

open F1 F16

section Fan

variable {V : Type*} [LinearOrder V] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {L : Finset V} {C : Finset (Finset V)} {g : V → E} {h : V → ℝ}

/-- `C` is a set of maximal cones, each given by its set of `dim E` labels; each label of `L` is in one of them; each cone has a flip at each of
its labels, and the height of the new label is above the linear function of the old cone; two combinations with coefficients `≥ 0` of the labels of two cones are equal only if they
have the same coefficients. -/
structure Convex (L : Finset V) (C : Finset (Finset V)) (g : V → E) (h : V → ℝ) : Prop where
  ne : C.Nonempty
  sub : ∀ D ∈ C, D ⊆ L
  cov : ∀ b ∈ L, ∃ D ∈ C, b ∈ D
  card : ∀ D ∈ C, D.card = Module.finrank ℝ E
  flip : ∀ D ∈ C, ∀ x ∈ D, ∃ x', x' ∉ D ∧ insert x' (D.erase x) ∈ C ∧ ∃ (m : ℝ) (c : V → ℝ), m < 0 ∧ g x' = m • g x + ∑ e ∈ D.erase x, c e • g e ∧
    m * h x + ∑ e ∈ D.erase x, c e * h e < h x'
  inj : ∀ D ∈ C, ∀ D' ∈ C, ∀ l l' : V → ℝ, (∀ b, 0 ≤ l b) → (∀ b, 0 ≤ l' b) → (∀ b, b ∉ D → l b = 0) → (∀ b, b ∉ D' → l' b = 0) →
    ∑ b ∈ D, l b • g b = ∑ b ∈ D', l' b • g b → l = l'

namespace Convex

variable (H : Convex L C g h)
include H

theorem ind {D : Finset V} (hD : D ∈ C) {l : V → ℝ} (hl : ∑ b ∈ D, l b • g b = 0) : ∀ b ∈ D, l b = 0 := by
  intro b hb
  have := H.inj D hD D hD (fun b => if b ∈ D then max (l b) 0 else 0) (fun b => if b ∈ D then max (-l b) 0 else 0)
    (fun b => by split_ifs <;> simp) (fun b => by split_ifs <;> simp) (fun b hb => ite_eq_right hb) (fun b hb => ite_eq_right hb) (by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hl]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [ite_eq_left hb, ite_eq_left hb, ← sub_smul]
      congr 1
      rcases le_total 0 (l b) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring)
  have h1 := congrFun this b
  rw [ite_eq_left hb, ite_eq_left hb] at h1
  rcases le_total 0 (l b) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)] at h1; exact h1
  · rw [max_eq_right h, max_eq_left (by linarith)] at h1; linarith

theorem li {D : Finset V} (hD : D ∈ C) : LinearIndependent ℝ fun b : D => g b := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ b
  have := H.ind hD (l := fun x => if hx : x ∈ D then μ ⟨x, hx⟩ else 0) (by
    rw [← Finset.sum_coe_sort, ← hμ]
    exact Finset.sum_congr rfl fun x _ => by rw [dite_eq_left x.2]) b b.2
  rwa [dite_eq_left b.2] at this

theorem sp {D : Finset V} (hD : D ∈ C) : Submodule.span ℝ (Set.range fun b : D => g b) = ⊤ :=
  (H.li hD).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, H.card D hD])

theorem coord {D : Finset V} (hD : D ∈ C) (v : E) : ∃ l : V → ℝ, (∀ b, b ∉ D → l b = 0) ∧ v = ∑ b ∈ D, l b • g b := by
  have hv : v ∈ Submodule.span ℝ (Set.range fun b : D => g b) := H.sp hD ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  refine ⟨fun x => if hx : x ∈ D then c ⟨x, hx⟩ else 0, fun b hb => dite_eq_right hb, ?_⟩
  rw [← Finset.sum_coe_sort, ← hc]
  exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [dite_eq_left x.2]

theorem ext {D : Finset V} (hD : D ∈ C) {f f' : Module.Dual ℝ E} (hf : ∀ b ∈ D, f (g b) = f' (g b)) : f = f' := by
  ext v
  obtain ⟨l, -, rfl⟩ := H.coord hD v
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [map_smul, map_smul, hf b hb]

theorem form_ex (D : Finset V) : ∃ f : Module.Dual ℝ E, D ∈ C → ∀ b ∈ D, f (g b) = h b := by
  by_cases hD : D ∈ C
  · let B := Module.Basis.mk (H.li hD) (H.sp hD).ge
    refine ⟨B.constr ℝ fun b : D => h b, fun _ b hb => ?_⟩
    have := B.constr_basis ℝ (fun b : D => h b) ⟨b, hb⟩
    rwa [Module.Basis.mk_apply] at this
  · exact ⟨0, fun h' => absurd h' hD⟩

/-- the linear function of the cone `D` -/
noncomputable def ell (D : Finset V) : Module.Dual ℝ E := (H.form_ex D).choose

theorem ell_eq {D : Finset V} (hD : D ∈ C) {b : V} (hb : b ∈ D) : H.ell D (g b) = h b := (H.form_ex D).choose_spec hD b hb

/-- the cone with the largest value at `v` contains `v` -/
theorem asc {D : Finset V} (hD : D ∈ C) {v : E} (hm : ∀ D' ∈ C, H.ell D' v ≤ H.ell D v) : ∃ l : V → ℝ, (∀ b, 0 ≤ l b) ∧ (∀ b, b ∉ D → l b = 0) ∧ v = ∑ b ∈ D, l b • g b := by
  obtain ⟨l, h0, hv⟩ := H.coord hD v
  refine ⟨l, fun x => ?_, h0, hv⟩
  by_cases hx : x ∈ D
  swap
  · rw [h0 x hx]
  by_contra hneg; push Not at hneg
  obtain ⟨x', hx', hD', m, c, hm0, he, hh⟩ := H.flip D hD x hx
  have e1 : ∀ e ∈ D.erase x, H.ell (insert x' (D.erase x)) (g e) = h e := fun e he => H.ell_eq hD' (Finset.mem_insert_of_mem he)
  have e2 := H.ell_eq hD' (Finset.mem_insert_self x' _)
  rw [he, map_add, map_smul, map_sum, smul_eq_mul, Finset.sum_congr rfl fun e he => by rw [map_smul, e1 e he, smul_eq_mul]] at e2
  have e3 : H.ell (insert x' (D.erase x)) (g x) < h x := by nlinarith
  have e4 := hm _ hD'
  rw [hv, map_sum, map_sum, ← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx, map_smul, map_smul, H.ell_eq hD hx,
    Finset.sum_congr rfl fun e he => by rw [map_smul, e1 e he, ← H.ell_eq hD (Finset.mem_of_mem_erase he), ← map_smul], smul_eq_mul, smul_eq_mul] at e4
  nlinarith

theorem exmax (v : E) : ∃ D ∈ C, ∀ D' ∈ C, H.ell D' v ≤ H.ell D v := Finset.exists_max_image C (fun D => H.ell D v) H.ne

theorem mem_of_comb {D : Finset V} (hD : D ∈ C) {b : V} (hb : b ∈ L) {l : V → ℝ} (h1 : ∀ b, 0 ≤ l b) (h2 : ∀ b, b ∉ D → l b = 0) (h3 : g b = ∑ b ∈ D, l b • g b) : b ∈ D := by
  obtain ⟨D', hD', hbD'⟩ := H.cov b hb
  have := H.inj D hD D' hD' l (Pi.single b 1) h1 (fun x => by rw [Pi.single_apply]; split_ifs <;> norm_num) h2
    (fun x hx => by rw [Pi.single_apply, ite_eq_right]; rintro rfl; exact hx hbD') (by
      rw [← h3, Finset.sum_eq_single b]
      · rw [Pi.single_eq_same, one_smul]
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_smul]
      · intro h'; exact absurd hbD' h')
  by_contra hc
  have h4 := congrFun this b
  rw [h2 b hc, Pi.single_eq_same] at h4
  exact zero_ne_one h4

/-- the linear function of each cone is at most the height of each label, with equality only for the labels of the cone -/
theorem conv {D : Finset V} (hD : D ∈ C) {b : V} (hb : b ∈ L) : H.ell D (g b) ≤ h b ∧ (H.ell D (g b) = h b → b ∈ D) := by
  obtain ⟨D0, hD0, hm⟩ := H.exmax (g b)
  obtain ⟨l, l0, l1, l2⟩ := H.asc hD0 hm
  have hb0 := H.mem_of_comb hD0 hb l0 l1 l2
  rw [H.ell_eq hD0 hb0] at hm
  refine ⟨hm D hD, fun he => ?_⟩
  obtain ⟨l, l0, l1, l2⟩ := H.asc hD (v := g b) (by rw [he]; exact hm)
  exact H.mem_of_comb hD hb l0 l1 l2

/-- the labels with equality at a point of the polytope are in one cone -/
theorem tight {y : Module.Dual ℝ E} (hy : ∀ b ∈ L, y (g b) ≤ h b) {T : Finset V} (hTL : T ⊆ L) (hT : ∀ b ∈ T, y (g b) = h b) : ∃ D ∈ C, T ⊆ D := by
  obtain ⟨D, hD, hm⟩ := H.exmax (∑ b ∈ T, g b)
  obtain ⟨l, l0, -, l2⟩ := H.asc hD hm
  have e1 : y (∑ b ∈ T, g b) = ∑ b ∈ T, h b := by rw [map_sum]; exact Finset.sum_congr rfl hT
  have e2 : y (∑ b ∈ T, g b) ≤ H.ell D (∑ b ∈ T, g b) := by
    rw [l2, map_sum, map_sum]
    exact Finset.sum_le_sum fun b hb => by
      rw [map_smul, map_smul, H.ell_eq hD hb, smul_eq_mul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hy b (H.sub D hD hb)) (l0 b)
  rw [e1, map_sum] at e2
  have e3 := (Finset.sum_eq_sum_iff_of_le fun b hb => (H.conv hD (hTL hb)).1).1 (le_antisymm (Finset.sum_le_sum fun b hb => (H.conv hD (hTL hb)).1) e2)
  exact ⟨D, hD, fun b hb => (H.conv hD (hTL hb)).2 (e3 b hb)⟩

end Convex

end Fan

section Slice

attribute [local instance] F16.AtomOf.linearOrder

variable {V : Type*} [LinearOrder V] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {L : Finset V} {C : Finset (Finset V)} {g : V → E} {h : V → ℝ}
  {K : Finset (Finset V)} {σ : V → V} {π : E →ₗ[ℝ] E}

theorem mem_orb {Y : Finset (Finset V)} {A : Finset (AtomOf V)} : A ∈ orbitC Y σ ↔ (∀ O ∈ A, O.val ∈ atoms Y σ) ∧ A.biUnion AtomOf.val ∈ Y := by
  rw [← ROTCM.orbitS_singleton, ROTCM.mem_orbitS]
  refine and_congr_left fun _ => ⟨fun h' O hO => ?_, fun h' O hO => ?_⟩
  · have := ROTCM.atom_val (h' hO)
    rw [ROTCM.mem_atomsS] at this; rw [OrbitApi.mem_atoms_iff]
    simpa only [ROTCM.inv_singleton] using this
  · refine Finset.mem_map.2 ⟨O.val, ?_, rfl⟩
    have := h' O hO
    rw [OrbitApi.mem_atoms_iff] at this; rw [ROTCM.mem_atomsS]
    simpa only [ROTCM.inv_singleton] using this

theorem mem_vert (hK : IsComplex K) {O : AtomOf V} : O ∈ verts (orbitC K σ) ↔ O.val ∈ atoms K σ := by
  rw [← ROTCM.orbitS_singleton, ROTCM.verts_orbitS]
  constructor
  · intro h'
    have := ROTCM.atom_val h'
    rw [ROTCM.mem_atomsS] at this; rw [OrbitApi.mem_atoms_iff]
    simpa only [ROTCM.inv_singleton] using this
  · intro this
    refine Finset.mem_map.2 ⟨O.val, ?_, rfl⟩
    rw [OrbitApi.mem_atoms_iff] at this; rw [ROTCM.mem_atomsS]
    simpa only [ROTCM.inv_singleton] using this

theorem ex_atom (hK : IsComplex K) {s : Finset V} (hs : s ∈ K) (hT : s.image σ = s) {v : V} (hv : v ∈ s) : ∃ a ∈ atoms K σ, a ⊆ s ∧ v ∈ a := by
  obtain ⟨a, ha, h1, h2⟩ := ROTCM.exists_atomS (𝒯 := {σ}) hK hs (ROTCM.inv_singleton.2 hT) hv
  refine ⟨a, ?_, h1, h2⟩
  rw [ROTCM.mem_atomsS] at ha; rw [OrbitApi.mem_atoms_iff]
  simpa only [ROTCM.inv_singleton] using ha

theorem atom_eq (hK : IsComplex K) {a b : AtomOf V} (ha : a.val ∈ atoms K σ) (hb : b.val ∈ atoms K σ) {v : V} (hva : v ∈ a.val) (hvb : v ∈ b.val) : a = b := by
  have h1 : a.val = b.val := by
    refine ROTCM.atomS_eq (𝒯 := {σ}) hK ?_ ?_ hva hvb
    · rw [OrbitApi.mem_atoms_iff] at ha; rw [ROTCM.mem_atomsS]; simpa only [ROTCM.inv_singleton] using ha
    · rw [OrbitApi.mem_atoms_iff] at hb; rw [ROTCM.mem_atomsS]; simpa only [ROTCM.inv_singleton] using hb
  cases a; cases b; exact congrArg AtomOf.mk h1

/-- the forms that `π` keeps -/
def invU (π : E →ₗ[ℝ] E) : Submodule ℝ (Module.Dual ℝ E) where
  carrier := {y | ∀ v, y (π v) = y v}
  add_mem' := fun {y z} hy hz v => by rw [LinearMap.add_apply, LinearMap.add_apply, hy, hz]
  zero_mem' := fun v => rfl
  smul_mem' := fun r y hy v => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hy]

/-- the form of an orbit: the sum of the values at the labels of the orbit -/
noncomputable def gU (g : V → E) (π : E →ₗ[ℝ] E) (O : AtomOf V) : Module.Dual ℝ (invU π) := ∑ b ∈ O.val, (Module.Dual.eval ℝ E (g b)).domRestrict (invU π)

theorem gU_apply (O : AtomOf V) (y : invU π) : gU g π O y = ∑ b ∈ O.val, y.1 (g b) := by
  show (∑ b ∈ O.val, (Module.Dual.eval ℝ E (g b)).domRestrict (invU π)) y = _
  rw [LinearMap.sum_apply]; rfl

/-- A symmetry `σ` of the labels that comes from a linear map `π` and keeps the heights: the complex of the `σ`-orbits of the faces is the boundary complex of the
dual of a simple polytope, the set of the `σ`-invariant points of the polytope of the fan. -/
theorem slice_core (H : Convex L C g h) (hKC : ∀ S, S ∈ K ↔ ∃ D ∈ C, S ⊆ D) (hσC : ∀ D ∈ C, D.image σ ∈ C) (hσi : Set.InjOn σ L) (hπ : ∀ b ∈ L, π (g b) = g (σ b))
    (hh : ∀ b ∈ L, h (σ b) = h b) : IsComplex K ∧
    (∀ f : Module.Dual ℝ (invU π), ∃ C : ℝ, ∀ y, (∀ O ∈ verts (orbitC K σ), gU g π O y ≤ ∑ b ∈ O.val, h b) → f y ≤ C) ∧
    ∀ S, S ∈ orbitC K σ ↔ ∃ y, (∀ O ∈ verts (orbitC K σ), gU g π O y ≤ ∑ b ∈ O.val, h b) ∧ ∀ O, O ∈ S ↔ O ∈ verts (orbitC K σ) ∧ gU g π O y = ∑ b ∈ O.val, h b := by
  classical
  have hK : IsComplex K := by
    refine ⟨(hKC ∅).2 ⟨_, H.ne.choose_spec, Finset.empty_subset _⟩, fun s hs t hts => ?_⟩
    obtain ⟨D, hD, hsD⟩ := (hKC s).1 hs
    exact (hKC t).2 ⟨D, hD, hts.trans hsD⟩
  refine ⟨hK, ?_⟩
  have hKL : ∀ S ∈ K, S ⊆ L := fun S hS => by obtain ⟨D, hD, h1⟩ := (hKC S).1 hS; exact h1.trans (H.sub D hD)
  have hσL : ∀ b ∈ L, σ b ∈ L := fun b hb => by
    obtain ⟨D, hD, hbD⟩ := H.cov b hb
    exact H.sub _ (hσC D hD) (Finset.mem_image_of_mem σ hbD)
  let U : Submodule ℝ (Module.Dual ℝ E) := invU π
  let G : AtomOf V → Module.Dual ℝ U := gU g π
  let hO : AtomOf V → ℝ := fun O => ∑ b ∈ O.val, h b
  have hG : ∀ O (y : U), G O y = ∑ b ∈ O.val, y.1 (g b) := fun O y => gU_apply O y
  -- on an atom the difference `y (g b) - h b` is constant
  have hcon : ∀ (y : U) (O : AtomOf V), O.val ∈ atoms K σ → ∀ b ∈ O.val, ∀ x ∈ O.val, y.1 (g x) - h x = y.1 (g b) - h b := by
    intro y O hOa b hb
    obtain ⟨h1, h2, h3, h4⟩ := OrbitApi.mem_atoms_iff.1 hOa
    have h5 := h4 (O.val.filter fun x => y.1 (g x) - h x = y.1 (g b) - h b) (hK.2 _ h1 _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _) ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩⟩
      (OrbitApi.image_eq_of_subset h3 (Finset.filter_subset _ _) fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        have hxL := hKL _ h1 hx1
        refine Finset.mem_filter.2 ⟨OrbitApi.mem_of_image_eq h3 hx1, ?_⟩
        rw [← hπ x hxL, y.2, hh x hxL]; exact hx2)
    intro x hx
    rw [← h5] at hx; exact (Finset.mem_filter.1 hx).2
  have hdif : ∀ (y : U) (O : AtomOf V), O.val ∈ atoms K σ → ∀ b ∈ O.val, G O y - hO O = O.val.card * (y.1 (g b) - h b) := fun y O hOa b hb => by
    rw [hG, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (hcon y O hOa b hb), Finset.sum_const, nsmul_eq_mul]
  have hcp : ∀ (O : AtomOf V) b, b ∈ O.val → (0 : ℝ) < O.val.card := fun O b hb => by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩
  -- the inequalities of the atoms give the inequalities of all labels
  have hinv : ∀ y : U, (∀ O ∈ verts (orbitC K σ), G O y ≤ hO O) → ∀ s ∈ K, s.image σ = s → ∀ b ∈ s, y.1 (g b) ≤ h b := by
    intro y hy s hs hsσ b hb
    obtain ⟨a, ha, -, hba⟩ := ex_atom hK hs hsσ hb
    have h1 := hdif y ⟨a⟩ ha b hba
    have h2 := hy ⟨a⟩ ((mem_vert hK).2 ha)
    have h3 := hcp ⟨a⟩ b hba
    by_contra hc; push Not at hc
    have := mul_pos h3 (sub_pos.2 hc)
    linarith
  have hall : ∀ y : U, (∀ O ∈ verts (orbitC K σ), G O y ≤ hO O) → ∀ b ∈ L, y.1 (g b) ≤ h b := by
    intro y hy b hb
    have hit : ∀ k : ℕ, σ^[k] b ∈ L := fun k => by
      induction k with
      | zero => exact hb
      | succ k ih => rw [Function.iterate_succ_apply']; exact hσL _ ih
    obtain ⟨N, hN, hNb⟩ : ∃ N : ℕ, 0 < N ∧ σ^[N] b = b := by
      let τ : L → L := fun x => ⟨σ x, hσL x x.2⟩
      have hτi : Function.Injective τ := fun x x' h' => Subtype.ext (hσi x.2 x'.2 (congrArg Subtype.val h'))
      obtain ⟨N, hN, hp⟩ := Function.Injective.mem_periodicPts hτi ⟨b, hb⟩
      refine ⟨N, hN, ?_⟩
      have h1 : ∀ k : ℕ, ((τ^[k] ⟨b, hb⟩ : L) : V) = σ^[k] b := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rw [← h1]; exact congrArg Subtype.val hp
    obtain ⟨D, hD, hm⟩ := H.exmax (∑ k ∈ Finset.range N, g (σ^[k] b))
    obtain ⟨l, l0, l1, l2⟩ := H.asc hD hm
    have hσD : Set.InjOn σ D := fun x hx x' hx' => hσi (H.sub D hD hx) (H.sub D hD hx')
    have hsum : ∑ k ∈ Finset.range N, g (σ^[k + 1] b) = ∑ k ∈ Finset.range N, g (σ^[k] b) := by
      have h1 := Finset.sum_range_succ (fun k => g (σ^[k] b)) N
      have h2 := Finset.sum_range_succ' (fun k => g (σ^[k] b)) N
      rw [h1, hNb] at h2
      exact (add_right_cancel h2).symm
    -- the coefficients are invariant
    let l' : V → ℝ := fun z => ∑ x ∈ D, if σ x = z then l x else 0
    have hl' : ∀ x ∈ D, l' (σ x) = l x := fun x hx => by
      show (∑ x' ∈ D, if σ x' = σ x then l x' else 0) = l x
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_left rfl]
      · intro x' hx' hne; exact ite_eq_right fun h' => hne (hσD hx' hx h')
      · intro h'; exact absurd hx h'
    have hll : l' = l := by
      refine H.inj _ (hσC D hD) D hD l' l (fun z => Finset.sum_nonneg fun x _ => by split_ifs; exacts [l0 x, le_rfl]) l0 (fun z hz => Finset.sum_eq_zero fun x hx => by
        rw [ite_eq_right]; rintro rfl; exact hz (Finset.mem_image_of_mem σ hx)) l1 ?_
      rw [← l2, ← hsum, Finset.sum_image hσD, Finset.sum_congr rfl fun x hx => by rw [hl' x hx, ← hπ x (H.sub D hD hx), ← map_smul], ← map_sum, ← l2, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hπ _ (hit k), Function.iterate_succ_apply']
    have hsK : D.filter (fun x => l x ≠ 0) ∈ K := (hKC _).2 ⟨D, hD, Finset.filter_subset _ _⟩
    have hsσ : (D.filter fun x => l x ≠ 0).image σ = D.filter fun x => l x ≠ 0 := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [Finset.card_image_of_injOn (hσD.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))])
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      have h1 : l (σ x) = l x := by rw [← hl' x hx1, hll]
      have h2 : l (σ x) ≠ 0 := by rw [h1]; exact hx2
      refine Finset.mem_filter.2 ⟨?_, h2⟩
      by_contra hc; exact h2 (l1 _ hc)
    have e1 : ∀ k : ℕ, y.1 (g (σ^[k] b)) = y.1 (g b) ∧ h (σ^[k] b) = h b := fun k => by
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih => rw [Function.iterate_succ_apply', ← hπ _ (hit k), y.2, hh _ (hit k)]; exact ih
    have e2 : y.1 (∑ k ∈ Finset.range N, g (σ^[k] b)) ≤ H.ell D (∑ k ∈ Finset.range N, g (σ^[k] b)) := by
      rw [l2, map_sum, map_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [map_smul, map_smul, H.ell_eq hD hx, smul_eq_mul, smul_eq_mul]
      by_cases hx0 : l x = 0
      · rw [hx0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hinv y hy _ hsK hsσ x (Finset.mem_filter.2 ⟨hx, hx0⟩)) (l0 x)
    have e3 : H.ell D (∑ k ∈ Finset.range N, g (σ^[k] b)) ≤ ∑ k ∈ Finset.range N, h b := by
      rw [map_sum]; exact Finset.sum_le_sum fun k _ => (H.conv hD (hit k)).1.trans (e1 k).2.le
    rw [map_sum, Finset.sum_congr rfl fun k _ => (e1 k).1] at e2
    have e4 := e2.trans e3
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at e4
    exact le_of_mul_le_mul_left e4 (by exact_mod_cast hN)
  refine ⟨fun f => ?_, fun S => ?_⟩
  · -- bounded
    obtain ⟨f', hf'⟩ := LinearMap.exists_extend f
    obtain ⟨v, hv⟩ := (Module.evalEquiv ℝ E).surjective f'
    obtain ⟨D, hD, hm⟩ := H.exmax v
    obtain ⟨l, l0, l1, l2⟩ := H.asc hD hm
    refine ⟨∑ b ∈ D, l b * h b, fun y hy => ?_⟩
    have h1 : f y = y.1 v := by rw [← hf', ← hv]; rfl
    rw [h1, l2, map_sum]
    exact Finset.sum_le_sum fun b hb => by rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hall y hy b (H.sub D hD hb)) (l0 b)
  constructor
  · intro hS
    obtain ⟨hSa, hSK⟩ := mem_orb.1 hS
    obtain ⟨A, hA⟩ : ∃ A, A = S.biUnion AtomOf.val := ⟨_, rfl⟩
    rw [← hA] at hSK
    have hAσ : A.image σ = A := by
      rw [hA, Finset.biUnion_image]
      exact Finset.biUnion_congr rfl fun O hO => (OrbitApi.mem_atoms_iff.1 (hSa O hO)).2.2.1
    let X := C.filter fun D => A ⊆ D
    have hXne : X.Nonempty := by obtain ⟨D, hD, h1⟩ := (hKC A).1 hSK; exact ⟨D, Finset.mem_filter.2 ⟨hD, h1⟩⟩
    have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
    have hXσ : X.image (fun D => D.image σ) = X := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by
        rw [Finset.card_image_of_injOn]
        intro D hD D' hD' h'
        have h1 := H.sub D (Finset.mem_filter.1 hD).1
        have h2 := H.sub D' (Finset.mem_filter.1 hD').1
        exact Finset.coe_injective (hσi.image_eq_image_iff (Finset.coe_subset.2 h1) (Finset.coe_subset.2 h2) |>.1 (by have := congrArg (fun s : Finset V => (s : Set V)) h'; simpa only [Finset.coe_image] using this)))
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hD1, hD2⟩ := Finset.mem_filter.1 hD
      exact Finset.mem_filter.2 ⟨hσC D hD1, by rw [← hAσ]; exact Finset.image_subset_image hD2⟩
    have hXi : Set.InjOn (fun D : Finset V => D.image σ) X := by
      rw [← Finset.card_image_iff, hXσ]
    have hell : ∀ D ∈ C, ∀ v, H.ell (D.image σ) (π v) = H.ell D v := fun D hD v => by
      have : (H.ell (D.image σ)).comp π = H.ell D := H.ext hD fun b hb => by
        rw [LinearMap.comp_apply, hπ b (H.sub D hD hb), H.ell_eq (hσC D hD) (Finset.mem_image_of_mem σ hb), H.ell_eq hD hb, hh b (H.sub D hD hb)]
      exact LinearMap.congr_fun this v
    let y0 : Module.Dual ℝ E := (X.card : ℝ)⁻¹ • ∑ D ∈ X, H.ell D
    have hy0 : ∀ v, y0 v = (X.card : ℝ)⁻¹ * ∑ D ∈ X, H.ell D v := fun v => by
      show ((X.card : ℝ)⁻¹ • ∑ D ∈ X, H.ell D) v = _
      rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    let y : U := ⟨y0, fun v => by
      rw [hy0, hy0]; congr 1
      conv_lhs => rw [← hXσ]
      rw [Finset.sum_image hXi]
      exact Finset.sum_congr rfl fun D hD => hell D (Finset.mem_filter.1 hD).1 v⟩
    have hyl : ∀ b ∈ L, y.1 (g b) ≤ h b ∧ (y.1 (g b) = h b ↔ b ∈ A) := fun b hb => by
      have h1 : ∀ D ∈ X, H.ell D (g b) ≤ h b := fun D hD => (H.conv (Finset.mem_filter.1 hD).1 hb).1
      have h2 : h b = (X.card : ℝ)⁻¹ * ∑ D ∈ X, h b := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hXc.ne']
      have h3 : y.1 (g b) = (X.card : ℝ)⁻¹ * ∑ D ∈ X, H.ell D (g b) := hy0 _
      refine ⟨?_, fun he => ?_, fun hbA => ?_⟩
      · rw [h3, h2]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (inv_pos.2 hXc).le
      · rw [h3, h2] at he
        have h4 := (Finset.sum_eq_sum_iff_of_le h1).1 (mul_left_cancel₀ (inv_pos.2 hXc).ne' he)
        by_contra hbA
        obtain ⟨D, hD⟩ := hXne
        obtain ⟨hD1, hD2⟩ := Finset.mem_filter.1 hD
        have hbD := (H.conv hD1 hb).2 (h4 D hD)
        obtain ⟨x', hx', hD', -⟩ := H.flip D hD1 b hbD
        have hX' : insert x' (D.erase b) ∈ X := Finset.mem_filter.2 ⟨hD', fun z hz => Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h' => hbA (h' ▸ hz), hD2 hz⟩)⟩
        have := (H.conv hD' hb).2 (h4 _ hX')
        rcases Finset.mem_insert.1 this with h' | h'
        · exact hx' (h' ▸ hbD)
        · exact (Finset.mem_erase.1 h').1 rfl
      · rw [h3, h2]; congr 1
        exact Finset.sum_congr rfl fun D hD => H.ell_eq (Finset.mem_filter.1 hD).1 ((Finset.mem_filter.1 hD).2 hbA)
    have hval : ∀ O : AtomOf V, O.val ∈ atoms K σ → O.val ⊆ L := fun O hO => hKL _ (OrbitApi.mem_atoms_iff.1 hO).1
    refine ⟨y, fun O hO => ?_, fun O => ⟨fun hOS => ⟨(mem_vert hK).2 (hSa O hOS), ?_⟩, fun ⟨hOv, hOe⟩ => ?_⟩⟩
    · rw [hG]; exact Finset.sum_le_sum fun b hb => (hyl b (hval O ((mem_vert hK).1 hO) hb)).1
    · rw [hG]; exact Finset.sum_congr rfl fun b hb => (hyl b (hval O (hSa O hOS) hb)).2.2 (hA ▸ Finset.mem_biUnion.2 ⟨O, hOS, hb⟩)
    · have hOa := (mem_vert hK).1 hOv
      obtain ⟨b, hb⟩ := (OrbitApi.mem_atoms_iff.1 hOa).2.1
      have h1 := hdif y O hOa b hb
      rw [hOe, sub_self] at h1
      have h2 : y.1 (g b) = h b := by
        rcases mul_eq_zero.1 h1.symm with h' | h'
        · exact absurd h' (hcp O b hb).ne'
        · linarith
      have h3 := (hyl b (hval O hOa hb)).2.1 h2
      rw [hA] at h3
      obtain ⟨O', hO', hb'⟩ := Finset.mem_biUnion.1 h3
      rw [atom_eq hK hOa (hSa O' hO') hb hb']; exact hO'
  · rintro ⟨y, hy, hyS⟩
    have hSa : ∀ O ∈ S, O.val ∈ atoms K σ := fun O hO => (mem_vert hK).1 ((hyS O).1 hO).1
    have hyL := hall y hy
    refine mem_orb.2 ⟨hSa, (hKC _).2 (H.tight (y := y.1) hyL (fun b hb => ?_) fun b hb => ?_)⟩
    · obtain ⟨O, hO, hbO⟩ := Finset.mem_biUnion.1 hb
      exact hKL _ (OrbitApi.mem_atoms_iff.1 (hSa O hO)).1 hbO
    · obtain ⟨O, hO, hbO⟩ := Finset.mem_biUnion.1 hb
      have h1 := hdif y O (hSa O hO) b hbO
      rw [((hyS O).1 hO).2, sub_self] at h1
      rcases mul_eq_zero.1 h1.symm with h' | h'
      · exact absurd h' (hcp O b hbO).ne'
      · linarith

theorem slice (H : Convex L C g h) (hKC : ∀ S, S ∈ K ↔ ∃ D ∈ C, S ⊆ D) (hσC : ∀ D ∈ C, D.image σ ∈ C) (hσi : Set.InjOn σ L) (hπ : ∀ b ∈ L, π (g b) = g (σ b))
    (hh : ∀ b ∈ L, h (σ b) = h b) : IsComplex K ∧ IsDualOfSimplePolytope (orbitC K σ) := by
  obtain ⟨h1, h2, h3⟩ := slice_core H hKC hσC hσi hπ hh
  exact ⟨h1, IsDualOfSimplePolytope.mk' (OrbitApi.orbitC_isComplex K σ h1) (E := invU π) (gU g π) (fun O => ∑ b ∈ O.val, h b) h2 h3⟩

end Slice

end LAMPOLY

-- Part 3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LAMPOLY

open F1 F16 F74
open HXT41 (levIdx)
open SGINST (rt gal Frm tc cox deck)
open HXT190 (gT)
open FANCHAR (Lists lft time num IsWindow mem_ap)

section Heights

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- one half of the sum of the fundamental weights: the vector with `2 (th, α_i) = 1` for all simple roots -/
noncomputable def th : B →₀ ℝ := ∑ i, (1 / 2 : ℝ) • (F9.Glue.exists_isFundamentalWeights cs).choose i

theorem om_spec : IsFundamentalWeights M (F9.Glue.exists_isFundamentalWeights cs).choose := (F9.Glue.exists_isFundamentalWeights cs).choose_spec

/-- the vector `th` carried to the frame `t` -/
noncomputable def Th (t : ℤ) : B →₀ ℝ := ρ (gT χ t) (th cs)

/-- the pairing of `th`, carried to the time of the label, with the weight of the label. (For the label with the node `i` this is `(th, ω_i)`.) -/
noncomputable def ht (y : B →₀ ℝ) : ℝ := 2 * gf (Th cs χ (levIdx χ y)) (xv χ y)

theorem Th_two (t : ℤ) : Th cs χ (t + 2) = ρ (cox cs χ) (Th cs χ t) := by
  unfold Th; rw [SGINST.gT_two, FANPLACE.mulA]

theorem Th_diff (t : ℤ) : Th cs χ t - Th cs χ (t + 1) = ∑ a ∈ Frm cs χ t, a := by
  rw [SGINST.sum_Frm cs χ t fun a => a, Finset.sum_filter]
  unfold Th th
  rw [SGINST.gT_succ', FANPLACE.mulA, ← map_sub, map_sum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, HXT190.colour_prod_weight cs χ _ (om_spec cs)]
  split_ifs with h
  · unfold rt; congr 1; module
  · rw [sub_zero, sub_self, map_zero]

include hM in
theorem Th_h (t : ℤ) : Th cs χ (t + χ.order) = -Th cs χ t := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  unfold Th
  rw [HXT190.gallery_order cs χ (F84.Plugs.hST cs hM χ), FANPLACE.mulA, ← map_neg]
  congr 1
  unfold th
  rw [map_sum, ← Finset.sum_neg_distrib, ← Equiv.sum_comp (FANPLACE.st_inv cs hst).toPerm fun i => -((1 / 2 : ℝ) • (F9.Glue.exists_isFundamentalWeights cs).choose i)]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, FANPLACE.st_om cs (om_spec cs) hst, smul_neg]; rfl

include hM in
theorem Th_lft (t m : ℤ) : Th cs χ (t + m * ((χ.order : ℤ) + 2)) = lft χ m (Th cs χ t) := by
  have key : ∀ s, Th cs χ (s + ((χ.order : ℤ) + 2)) = -ρ (cox cs χ) (Th cs χ s) := fun s => by
    rw [← add_assoc, Th_two, Th_h cs χ hM, map_neg]
  induction m using Int.induction_on with
  | zero => rw [zero_mul, add_zero, FANFLIP.lft_zero]
  | succ n ih => rw [add_mul, one_mul, ← add_assoc, key, ih, FANFLIP.lft_succ]; rfl
  | pred n ih =>
    have h1 := key (t + (-(n : ℤ) - 1) * ((χ.order : ℤ) + 2))
    rw [show t + (-(n : ℤ) - 1) * ((χ.order : ℤ) + 2) + ((χ.order : ℤ) + 2) = t + -(n : ℤ) * ((χ.order : ℤ) + 2) by ring, ih] at h1
    have h2 := FANFLIP.lft_succ cs χ (-(n : ℤ) - 1) (Th cs χ t)
    rw [sub_add_cancel, h1] at h2
    exact (deck cs χ hM).c_inj (neg_injective h2)

include hM in
/-- the height is the pairing at the time of any lift -/
theorem ht_lft (y : B →₀ ℝ) (m : ℤ) : 2 * gf (Th cs χ (time χ y m)) (lft χ m (xv χ y)) = ht cs χ y := by
  unfold time ht
  rw [Th_lft cs χ hM]
  exact (deck cs χ hM).iso m _ _

include hM in
theorem ht_R {y : B →₀ ℝ} (hy : y ∈ aPos cs) : ht cs χ (Rphi χ y) = ht cs χ y := by
  obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := FANCHAR.lev_R cs χ hM hy
  · unfold ht
    rw [h3, h4, F47.OptApi.xv_cox cs χ]; push_cast
    rw [Th_two]; congr 1
    exact F16.Glue.geometricForm_geometricRepresentation cs _ _ _
  · unfold ht
    rw [h3, h4, F47.OptApi.xv_neg cs χ, Nat.cast_sub h2]
    have := Th_h cs χ hM ((levIdx χ y : ℤ) - χ.order)
    rw [sub_add_cancel] at this
    rw [this]; simp

include hM in
/-- each place is a lift of a label -/
theorem place_label {t : ℤ} {x : B →₀ ℝ} (hx : x ∈ Frm cs χ t) : ∃ y ∈ aPos cs, ∃ m : ℤ, time χ y m = t ∧ lft χ m y = x := by
  obtain ⟨m, hm⟩ : ∃ m, m = t / ((χ.order : ℤ) + 2) := ⟨_, rfl⟩
  have hp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = t % ((χ.order : ℤ) + 2) := ⟨_, rfl⟩
  have e : t = t0 + m * ((χ.order : ℤ) + 2) := by rw [hm, ht0, add_comm, mul_comm]; exact (Int.mul_ediv_add_emod t _).symm
  have h0 : 0 ≤ t0 := ht0 ▸ Int.emod_nonneg _ hp.ne'
  have h1 : t0 < (χ.order : ℤ) + 2 := ht0 ▸ Int.emod_lt_of_pos _ hp
  have h2 : (deck cs χ hM).f (-m) x ∈ (gal cs χ hM).Fr (t + -m * ((χ.order : ℤ) + 2)) := (deck cs χ hM).mem_Fr hx (-m)
  rw [show t + -m * ((χ.order : ℤ) + 2) = t0 by rw [e]; ring] at h2
  have h3 : (deck cs χ hM).f (-m) x ∈ lev χ t0.toNat := by
    rw [HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ (by omega), Int.toNat_of_nonneg h0]
    exact (SGINST.mem_Frm_iff cs χ).1 h2
  refine ⟨_, (F44.OptApi.levelsL1_at cs hM χ).1 _ (by omega) h3, m, ?_, ?_⟩
  · unfold time
    rw [HXT41.levIdx_eq cs hM χ (by omega) h3, Int.toNat_of_nonneg h0, e]
  · have := (deck cs χ hM).inv (-m) x
    rwa [neg_neg] at this

include hM in
/-- If the root of a lift of the label `b` at the time `T` is a combination of lifts of a cluster with times from `t0` to `T`, `T - h ≤ t0 < T`, and the
coefficient of a lift at the time `t0` is negative, then the height of `b` is larger than the same combination of the heights. -/
theorem defect {a : B → B →₀ ℝ} (ha : Lists χ a) {b : B →₀ ℝ} (hb : b ∈ aPos cs) (n : ℤ) (N : B → ℤ) (g : B → ℝ) (t0 : ℤ)
    (hN : ∀ i, time χ b n - χ.order ≤ time χ (a i) (N i) ∧ time χ (a i) (N i) ≤ time χ b n + 1) (he : lft χ n b = ∑ i, g i • lft χ (N i) (a i))
    (hg : ∀ i, g i ≠ 0 → t0 ≤ time χ (a i) (N i) ∧ time χ (a i) (N i) ≤ time χ b n) (h0 : time χ b n - χ.order ≤ t0) (h1 : t0 < time χ b n)
    (k : B) (hk : time χ (a k) (N k) = t0) (hk0 : g k < 0) : ∑ i, g i * ht cs χ (a i) < ht cs χ b := by
  obtain ⟨T, hT⟩ : ∃ T, T = time χ b n := ⟨_, rfl⟩
  obtain ⟨tt, htt⟩ : ∃ tt : B → ℤ, tt = fun i => time χ (a i) (N i) := ⟨_, rfl⟩
  have htt' : ∀ i, time χ (a i) (N i) = tt i := fun i => by rw [htt]
  simp only [htt'] at hN hg hk
  rw [← hT] at hN hg h0 h1
  let Gl := gal cs χ hM
  let l : B → B →₀ ℝ := fun i => lft χ (N i) (a i)
  have hl : ∀ i, l i ∈ Gl.Fr (tt i) := fun i => htt' i ▸ FANTRUNC.mem_Fr cs χ hM (mem_ap cs χ ha i) (N i)
  let q : ℤ → (B →₀ ℝ) → ℝ := fun s x => ∑ i, if tt i ≤ s then -(g i * Gl.B (Gl.X (l i)) x) else 0
  have hsym : ∀ u v, Gl.B u v = Gl.B v u := fun u v => by
    show 2 * gf u v = 2 * gf v u
    rw [F16.Glue.geometricForm_comm]
  have hq : ∀ s, t0 ≤ s → s < T → ∀ x ∈ Frm cs χ s, 0 ≤ q s x := by
    intro s hs0 hs1 x hx
    have hcx : Gl.c x ∈ Gl.Fr (s + 2) := Gl.c_mem.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, m, hm, hym⟩ := place_label cs χ hM hcx
    have h2 := (FANTRUNC.unitProof_FANTRUNC B W M cs hM χ a ha b hb y hy n m (by rw [hm]; omega) (by rw [hm]; omega) N g (fun i => by rw [htt', ← hT]; exact hN i) he).2.1
    rw [hm, ← FANTRUNC.X_lft, hym] at h2
    refine h2.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [htt']
    have e1 : FANTRUNC.ip M (lft χ (N i) (a i)) (xv χ (Gl.c x)) = -Gl.B (Gl.X (l i)) x := by
      show Gl.B (l i) (Gl.X (Gl.c x)) = _
      rw [hsym, Gl.cX, Gl.euler']
    rw [e1]
    by_cases h3 : tt i ≤ s
    · rw [ite_eq_left (by omega), ite_eq_left h3]; ring
    · rw [ite_eq_right h3]
      by_cases h4 : tt i < s + 2
      · have h5 : tt i = s + 1 := by omega
        have h6 := Gl.wt_adj (t := s + 1) (by rw [show s + 1 + 1 = s + 2 by ring]; exact hcx) (h5 ▸ hl i)
        rw [Gl.cX, Gl.euler'] at h6
        rw [ite_eq_left h4, h6, mul_zero]
      · rw [ite_eq_right h4]
  let Φ : ℤ → ℝ := fun s => ∑ i, g i * Gl.B (Th cs χ (max (tt i) s)) (Gl.X (l i))
  have hstep : ∀ s, Φ (s + 1) - Φ s = ∑ x ∈ Frm cs χ s, q s x := by
    intro s
    show ∑ i, _ - ∑ i, _ = ∑ x ∈ Frm cs χ s, ∑ i, _
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h3 : tt i ≤ s
    · rw [max_eq_right (by omega), max_eq_right h3, Finset.sum_congr rfl fun x _ => ite_eq_left h3]
      have h4 := Th_diff cs χ s
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← map_sum, ← h4, map_sub, hsym (Th cs χ (s + 1)), hsym (Th cs χ s)]; ring
    · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self, Finset.sum_congr rfl fun x _ => ite_eq_right h3, Finset.sum_const_zero]
  have hqk : 0 < ∑ x ∈ Frm cs χ t0, q t0 x := by
    have hkF : l k ∈ Frm cs χ t0 := hk ▸ hl k
    refine Finset.sum_pos' (hq t0 le_rfl h1) ⟨l k, hkF, ?_⟩
    show 0 < ∑ i, _
    have : ∀ i, 0 ≤ if tt i ≤ t0 then -(g i * Gl.B (Gl.X (l i)) (l k)) else 0 := fun i => by
      split_ifs with h3
      swap; · exact le_rfl
      by_cases h4 : g i = 0
      · rw [h4, zero_mul, neg_zero]
      have h5 : tt i = t0 := le_antisymm h3 (hg i h4).1
      by_cases h6 : l i = l k
      · rw [h6, Gl.wt_self hkF, mul_one]
        have h7 : i = k := by
          have h8 : N i = N k := by
            have b1 := FANFLIP.ap cs χ hM ha i; have b2 := FANFLIP.ap cs χ hM ha k
            have h9 := htt' i; have h10 := htt' k
            unfold time at h9 h10
            refine FANFLIP.per_eq (l := 0) (L := (χ.order : ℤ) + 2) rfl ?_ ?_ (by positivity) <;> (rw [sub_mul]; linarith)
          have h11 : lft χ (N i) (a i) = lft χ (N k) (a k) := h6
          rw [h8] at h11
          exact ha.1 ((deck cs χ hM).inj _ h11)
        rw [h7]; linarith
      · rw [Gl.wt_orth (h5 ▸ hl i) hkF h6, mul_zero, neg_zero]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => this i) (Finset.mem_univ k))
    rw [ite_eq_left hk.le, Gl.wt_self hkF]; linarith
  have hmono : ∀ j : ℕ, t0 + 1 + j ≤ T → Φ (t0 + 1) ≤ Φ (t0 + 1 + j) := fun j => by
    induction j with
    | zero => intro _; rw [Nat.cast_zero, add_zero]
    | succ j ih =>
      intro hj; push_cast at hj ⊢
      have h3 := hstep (t0 + 1 + j)
      have h4 := Finset.sum_nonneg (hq (t0 + 1 + j) (by omega) (by omega))
      rw [← add_assoc]
      linarith [ih (by omega)]
  have h2 : Φ t0 < Φ T := by
    have h3 := hmono (T - (t0 + 1)).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h3
    linarith [hstep t0]
  have e1 : Φ t0 = ∑ i, g i * ht cs χ (a i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h4 : g i = 0
    · rw [h4, zero_mul, zero_mul]
    · rw [max_eq_left (hg i h4).1, ← ht_lft cs χ hM (a i) (N i), htt', ← FANTRUNC.X_lft]; rfl
  have e2 : Φ T = ht cs χ b := by
    rw [← ht_lft cs χ hM b n, ← hT, ← FANTRUNC.X_lft, he]
    show _ = Gl.B (Th cs χ T) (Gl.X (∑ i, g i • l i))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    by_cases h4 : g i = 0
    · rw [h4, zero_mul, zero_mul]
    · rw [max_eq_right (hg i h4).2]
  rw [← e1, ← e2]; exact h2

end Heights

end LAMPOLY

-- Part 4

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LAMPOLY

open F1 F16 F74
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap eA eB HH)
open CLSTAB (Q col col_win Q_vec vec vec_apply vec_out trop_vec Trop list_of_face face_of_sub fac_cluster cluster_fac list_of_cluster)
open CLJUMP (IsFlipAt)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the linear map that forgets the number of the lift -/
noncomputable def fold (B : Type) [Fintype B] [DecidableEq B] : HH B →ₗ[ℝ] (B → ℝ) :=
  (Finsupp.linearCombination ℝ (fun p : B × ℤ => (Pi.single p.1 1 : B → ℝ)) : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] (B → ℝ))

theorem fold_eA (p : B × ℤ) : fold B (eA p) = Pi.single p.1 1 := by
  show Finsupp.linearCombination ℝ (fun p : B × ℤ => (Pi.single p.1 1 : B → ℝ)) (Finsupp.single p 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

include hM in
theorem fold_eB {c a : B → B →₀ ℝ} (hc : Lists χ c) (ha : Lists χ a) {G : Matrix B B ℝ} (hG : IsWindow χ c a G) (e : B) (k : ℤ) : fold B (eB χ c a G (e, k)) = col cs χ c (a e) := by
  unfold eB
  rw [map_sum]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [map_smul, fold_eA, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; exact col_win cs χ hM hc ha hG i e
  · intro x _ hx
    rw [map_smul, fold_eA, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hx), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- a lift of each label in each window of `h + 2` times -/
theorem ex_lift (y : B →₀ ℝ) (lo : ℤ) : ∃ N : ℤ, lo ≤ time χ y N ∧ time χ y N ≤ lo + χ.order + 1 := by
  have hp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have h1 := Int.emod_nonneg ((levIdx χ y : ℤ) - lo) hp.ne'
  have h2 := Int.emod_lt_of_pos ((levIdx χ y : ℤ) - lo) hp
  have h3 := Int.mul_ediv_add_emod ((levIdx χ y : ℤ) - lo) ((χ.order : ℤ) + 2)
  refine ⟨-(((levIdx χ y : ℤ) - lo) / ((χ.order : ℤ) + 2)), ?_, ?_⟩ <;> (unfold time; rw [neg_mul, mul_comm]; linarith)

include hM in
/-- the height defect for one arc of a flip -/
theorem arc {a : B → B →₀ ℝ} (ha : Lists χ a) {b : B →₀ ℝ} (hb : b ∈ aPos cs) (k : B) (p q : ℤ) (m : ℝ) (c : B → ℝ) (n : B → ℤ) (hm : m < 0) (hc : c k = 0)
    (h2 : 2 ≤ time χ b q - time χ (a k) p) (hh : time χ b q - time χ (a k) p ≤ χ.order)
    (hn : ∀ e, c e ≠ 0 → time χ (a k) p ≤ time χ (a e) (n e) ∧ time χ (a e) (n e) ≤ time χ b q)
    (he : lft χ q b = m • lft χ p (a k) + ∑ e, c e • lft χ (n e) (a e)) : m * ht cs χ (a k) + ∑ e, c e * ht cs χ (a e) < ht cs χ b := by
  classical
  choose N0 h3 h4 using fun e => ex_lift cs χ (a e) (time χ b q - χ.order)
  let N : B → ℤ := fun e => if e = k then p else if c e = 0 then N0 e else n e
  let g : B → ℝ := fun e => if e = k then m else c e
  have hNk : N k = p := ite_eq_left rfl
  have hgk : g k = m := ite_eq_left rfl
  have hge : ∀ e, e ≠ k → g e = c e := fun e he => ite_eq_right he
  have hNe : ∀ e, e ≠ k → c e ≠ 0 → N e = n e := fun e h1 h2 => by show (if e = k then p else if c e = 0 then N0 e else n e) = _; rw [ite_eq_right h1, ite_eq_right h2]
  have key : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (f f' : B → V), (f k = f' k) → (∀ e, e ≠ k → c e ≠ 0 → f e = f' e) → m • f k + ∑ e, c e • f e = ∑ e, g e • f' e := by
    intro V _ _ f f' hk hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun e => g e • f' e) (Finset.mem_univ k), hc, zero_smul, zero_add, hgk, hk]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    have h5 := (Finset.mem_erase.1 he).1
    rw [hge e h5]
    by_cases h6 : c e = 0
    · rw [h6, zero_smul, zero_smul]
    · rw [hf e h5 h6]
  have h7 := defect cs χ hM ha hb q N g (time χ (a k) p) (fun e => ?_) ?_ (fun e h0 => ?_) (by omega) (by omega) k (by rw [hNk]) (by rw [hgk]; exact hm)
  · have h8 := key ℝ (fun e => ht cs χ (a e)) (fun e => ht cs χ (a e)) rfl fun _ _ _ => rfl
    simp only [smul_eq_mul] at h8
    rw [h8]; exact h7
  · by_cases h5 : e = k
    · subst h5; rw [hNk]; omega
    · by_cases h6 : c e = 0
      · have : N e = N0 e := by show (if e = k then p else if c e = 0 then N0 e else n e) = _; rw [ite_eq_right h5, ite_eq_left h6]
        rw [this]; exact ⟨h3 e, by linarith [h4 e]⟩
      · rw [hNe e h5 h6]; have := hn e h6; omega
  · rw [he]
    have := key (B →₀ ℝ) (fun e => if e = k then lft χ p (a k) else lft χ (n e) (a e)) (fun e => lft χ (N e) (a e)) (by rw [ite_eq_left rfl, hNk]) (fun e h5 h6 => by rw [ite_eq_right h5, hNe e h5 h6])
    rw [← this]
    rw [ite_eq_left rfl]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h5 : e = k
    · rw [h5, hc, zero_smul, zero_smul]
    · rw [ite_eq_right h5]
  · by_cases h5 : e = k
    · subst h5; rw [hNk]; omega
    · rw [hge e h5] at h0
      rw [hNe e h5 h0]; exact hn e h0

include hM in
/-- the flip of a cluster in the chart of the cluster `c`: the new vector is a negative multiple of the old vector plus a combination of the common ones, and the height of the new label is
larger than the same combination of the heights -/
theorem flip_conv {c a a' : B → B →₀ ℝ} (hc : Lists χ c) {k : B} (hf : IsFlipAt χ a a' k) :
    ∃ (m : ℝ) (r : B → ℝ), m < 0 ∧ r k = 0 ∧ col cs χ c (a' k) = m • col cs χ c (a k) + ∑ e, r e • col cs χ c (a e) ∧
      m * ht cs χ (a k) + ∑ e, r e * ht cs χ (a e) < ht cs χ (a' k) := by
  obtain ⟨ha, ha', hE, hne⟩ := hf
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℤ, time χ (a k) 0 ≤ time χ (a' k) q ∧ time χ (a' k) q < time χ (a k) 0 + (χ.order + 2) := by
    obtain ⟨q, h1, h2⟩ := ex_lift cs χ (a' k) (time χ (a k) 0)
    exact ⟨q, h1, by linarith⟩
  obtain ⟨⟨h2, hh⟩, m, m', r, r', n, n', hm, hm', hr, hr', hn, hn', e1, e2, hall⟩ :=
    FANFLIP.unitProof_FANFLIP B W M cs hM χ a a' k ha ha' (fun e he => (hE e he).symm) (Ne.symm hne) 0 q hq1 hq2
  obtain ⟨⟨G, hG, -⟩, -⟩ := (FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 c a hc ha
  obtain ⟨⟨G', hG', -⟩, -⟩ := (FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 c a' hc ha'
  rcases hall c G G' hc hG hG' with h3 | h3
  · have h4 := congrArg (fold B) h3
    rw [map_add, map_smul, map_sum, fold_eB cs χ hM hc ha' hG', fold_eB cs χ hM hc ha hG] at h4
    refine ⟨m, r, hm, hr, ?_, arc cs χ hM ha (mem_ap cs χ ha' k) k 0 q m r n hm hr h2 hh hn e1⟩
    rw [h4]; congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, fold_eB cs χ hM hc ha hG]
  · have h4 := congrArg (fold B) h3
    rw [map_add, map_smul, map_sum, fold_eB cs χ hM hc ha' hG', fold_eB cs χ hM hc ha hG,
      Finset.sum_congr rfl fun e _ => by rw [map_smul, fold_eB cs χ hM hc ha hG]] at h4
    have e5 : ∀ e, r' e ≠ 0 → a' e = a e := fun e he => hE e fun h' => he (h' ▸ hr')
    have h6 : time χ (a k) (0 + 1) = time χ (a k) 0 + (χ.order + 2) := by unfold time; ring
    have h5 := arc cs χ hM ha' (mem_ap cs χ ha k) k q (0 + 1) m' r' n' hm' hr' (by rw [h6]; linarith) (by rw [h6]; linarith)
      (fun e he => by rw [e5 e he]; exact hn' e he) (by
        rw [e2]; congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h0 : r' e = 0
        · rw [h0, zero_smul, zero_smul]
        · rw [e5 e h0])
    have h7 : ∑ e, r' e * ht cs χ (a' e) = ∑ e, r' e * ht cs χ (a e) := Finset.sum_congr rfl fun e _ => by
      by_cases h0 : r' e = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [e5 e h0]
    rw [h7] at h5
    refine ⟨m'⁻¹, fun e => -(m'⁻¹ * r' e), inv_lt_zero.2 hm', by dsimp only; rw [hr', mul_zero, neg_zero], ?_, ?_⟩
    · have h8 : ∑ e, -(m'⁻¹ * r' e) • col cs χ c (a e) = -(m'⁻¹ • ∑ e, r' e • col cs χ c (a e)) := by
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [neg_smul, mul_smul]
      rw [h8, h4, smul_add, smul_smul, inv_mul_cancel₀ hm'.ne, one_smul, add_neg_cancel_right]
    · have h8 : ∑ e, -(m'⁻¹ * r' e) * ht cs χ (a e) = -(m'⁻¹ * ∑ e, r' e * ht cs χ (a e)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h8]
      have h9 := mul_lt_mul_of_neg_left h5 (inv_lt_zero.2 hm')
      rw [mul_add, inv_mul_cancel_left₀ hm'.ne] at h9
      linarith

/-- the formal combination of the labels of a list, as a function -/
theorem sum_list {c a : B → B →₀ ℝ} (ha : Lists χ a) (l : (B →₀ ℝ) → ℝ) : ∑ b ∈ Finset.univ.image a, l b • col cs χ c b = Q cs χ c (vec a fun j => l (a j)) := by
  rw [Finset.sum_image fun i _ j _ h => ha.1 h]
  funext i
  rw [Q_vec, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

include hM in

theorem convex_chart {c : B → B →₀ ℝ} (hc : Lists χ c) : Convex (aPos cs) (facets (gammaC χ)) (col cs χ c) (ht cs χ) := by
  have hlist : ∀ D ∈ facets (gammaC χ), ∃ a, Lists χ a ∧ Finset.univ.image a = D := fun D hD => list_of_cluster cs χ (fac_cluster cs χ hD)
  refine ⟨⟨_, cluster_fac cs χ hc.2⟩, fun D hD => ?_, fun b hb => ?_, fun D hD => ?_, fun D hD x hx => ?_, fun D hD D' hD' l l' l0 l0' l1 l1' he => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hlist D hD
    intro b hb; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb; exact mem_ap cs χ ha j
  · have h1 : ({b} : Finset (B →₀ ℝ)) ∈ gammaC χ := (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨Finset.singleton_subset_iff.2 hb, fun x hx y hy hne =>
      absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hne⟩
    obtain ⟨a, ha, h2⟩ := list_of_face cs χ h1
    obtain ⟨j, hj⟩ := h2 b (Finset.mem_singleton_self b)
    exact ⟨_, cluster_fac cs χ ha.2, hj ▸ Finset.mem_image_of_mem a (Finset.mem_univ j)⟩
  · obtain ⟨a, ha, rfl⟩ := hlist D hD
    rw [Finset.card_image_of_injective _ ha.1, Finset.card_univ, Module.finrank_fintype_fun_eq_card]
  · obtain ⟨a, ha, rfl⟩ := hlist D hD
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a', hf⟩ := CLJUMP.flip_exists cs χ hM ha k
    have hn : ∀ i, a i ≠ a' k := fun i h' => by
      by_cases hi : i = k
      · exact hf.2.2.2 (by rw [← h', hi])
      · rw [← hf.2.2.1 i hi] at h'; exact hi (hf.2.1.1 h')
    have her : (Finset.univ.image a).erase (a k) = (Finset.univ.erase k).image a := by rw [Finset.image_erase ha.1]
    refine ⟨a' k, fun h' => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h'; exact hn i hi, ?_, ?_⟩
    · have : insert (a' k) ((Finset.univ.image a).erase (a k)) = Finset.univ.image a' := by
        rw [her]
        ext y
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨k, rfl⟩
          · exact ⟨i, hf.2.2.1 i hi⟩
        · rintro ⟨i, rfl⟩
          by_cases hi : i = k
          · exact Or.inl (by rw [hi])
          · exact Or.inr ⟨i, hi, (hf.2.2.1 i hi).symm⟩
      rw [this]; exact cluster_fac cs χ hf.2.1.2
    · obtain ⟨m, r, hm, hr, h1, h2⟩ := flip_conv cs χ hM hc hf
      let r' : (B →₀ ℝ) → ℝ := fun y => ∑ i, if a i = y then r i else 0
      have hr' : ∀ i, r' (a i) = r i := fun i => by
        show (∑ i', if a i' = a i then r i' else 0) = r i
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left rfl]
        · intro x _ hxi; exact ite_eq_right fun h' => hxi (ha.1 h')
        · intro h'; exact absurd (Finset.mem_univ i) h'
      refine ⟨m, r', hm, ?_, ?_⟩
      · rw [h1, her, Finset.sum_image fun i _ j _ h => ha.1 h, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hr, zero_smul, zero_add]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hr']
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hr, zero_mul, zero_add] at h2
        rw [her, Finset.sum_image fun i _ j _ h => ha.1 h, Finset.sum_congr rfl fun i _ => by rw [hr']]; exact h2
  · obtain ⟨a, ha, rfl⟩ := hlist D hD
    obtain ⟨a', ha', rfl⟩ := hlist D' hD'
    rw [sum_list cs χ ha, sum_list cs χ ha'] at he
    have h1 := (CLSTAB.bij cs χ hM hc).1 _ _ (trop_vec cs χ ha fun j => l0 _) (trop_vec cs χ ha' fun j => l0' _) he
    have h2 : ∀ {a : B → B →₀ ℝ} {l : (B →₀ ℝ) → ℝ}, Lists χ a → (∀ b, b ∉ Finset.univ.image a → l b = 0) → ∀ b, vec a (fun j => l (a j)) b = l b := fun {a l} ha hl b => by
      by_cases hb : ∃ j, a j = b
      · obtain ⟨j, rfl⟩ := hb; rw [vec_apply ha.1]
      · rw [vec_out _ fun j hj => hb ⟨j, hj⟩, hl b fun h' => by obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h'; exact hb ⟨j, hj⟩]
    funext b
    rw [← h2 ha l1 b, ← h2 ha' l1' b, h1]

end Fan

end LAMPOLY

-- Part 5

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LAMPOLY

open F1 F16 F74
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap eA eB HH)
open CLSTAB (Q col col_win Q_vec vec vec_apply vec_out trop_vec Trop list_of_face face_of_sub fac_cluster cluster_fac list_of_cluster)
open CLJUMP (IsFlipAt)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM in
/-- the lifts of `R b` are the lifts of `b`, moved by the Coxeter element, two time steps later -/
theorem R_lift {b : B →₀ ℝ} (hb : b ∈ aPos cs) : ∃ ε : ℤ, ∀ m, lft χ (m + ε) (Rphi χ b) = ρ (χ.prod true * χ.prod false) (lft χ m b) ∧ time χ (Rphi χ b) (m + ε) = time χ b m + 2 := by
  have hcom : ∀ m v, ρ (χ.prod true * χ.prod false) (lft χ m v) = -lft χ (m + 1) v := fun m v => by rw [FANFLIP.lft_succ, neg_neg]
  obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := FANCHAR.lev_R cs χ hM hb
  · refine ⟨0, fun m => ⟨?_, ?_⟩⟩
    · rw [add_zero, h4]
      unfold lft
      rw [map_smul, ← FANPLACE.mulA, ← FANPLACE.mulA, ← zpow_add_one, ← zpow_one_add, add_comm]
    · rw [add_zero]; unfold time; rw [h3]; push_cast; ring
  · refine ⟨1, fun m => ⟨?_, ?_⟩⟩
    · rw [h4, hcom]
      unfold lft; rw [map_neg, smul_neg]
    · unfold time; rw [h3, Nat.cast_sub h2]; ring

include hM in
theorem num_win {b y : B →₀ ℝ} (hb : b ∈ aPos cs) (hy : y ∈ aPos cs) : (levIdx χ y : ℤ) - χ.order ≤ time χ b (num χ b y) ∧ time χ b (num χ b y) ≤ levIdx χ y + 1 := by
  have h1 := (FANCHAR.lev_R cs χ hM hb).1
  have h2 := (FANCHAR.lev_R cs χ hM hy).1
  unfold time num
  split_ifs <;> constructor <;> omega

include hM in
/-- the rotation keeps the window matrices -/
theorem win_R {c b : B → B →₀ ℝ} (hc : Lists χ c) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ c b G) : IsWindow χ (fun i => Rphi χ (c i)) (fun i => Rphi χ (b i)) G := by
  intro j
  have hR : ∀ {x : B →₀ ℝ}, x ∈ aPos cs → Rphi χ x ∈ aPos cs := fun {x} hx => (F44.Bridge.rphi_bijOn cs χ).mapsTo hx
  have hy := mem_ap cs χ hb j
  obtain ⟨ε, hε⟩ := R_lift cs χ hM hy
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = -ε := ⟨_, rfl⟩
  have h0 : Rphi χ (b j) = ρ (χ.prod true * χ.prod false) (lft χ (-ε) (b j)) := by
    rw [← (hε (-ε)).1, neg_add_cancel, FANFLIP.lft_zero]
  have ht0 : (levIdx χ (Rphi χ (b j)) : ℤ) = time χ (b j) (-ε) + 2 := by
    rw [← (hε (-ε)).2, neg_add_cancel]; unfold time; ring
  have hadd : ∀ (m n : ℤ) (v : B →₀ ℝ), lft χ (m + n) v = lft χ m (lft χ n v) := fun m n v => (SGINST.deck cs χ hM).add m n v
  have hs : lft χ (-ε) (b j) = ∑ i, G i j • lft χ (-ε + num χ (c i) (b j)) (c i) := by
    conv_lhs => rw [hG j]
    rw [← FANFLIP.lf_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, FANFLIP.lf_eq, hadd]
  show Rphi χ (b j) = ∑ i, G i j • lft χ (num χ (Rphi χ (c i)) (Rphi χ (b j))) (Rphi χ (c i))
  conv_lhs => rw [h0, hs, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  have hci := mem_ap cs χ hc i
  obtain ⟨ε', hε'⟩ := R_lift cs χ hM hci
  rw [← (hε' (-ε + num χ (c i) (b j))).1]
  congr 1
  have h1 := num_win cs χ hM hci hy
  have h2 := num_win cs χ hM (hR hci) (hR hy)
  have h3 := (hε' (-ε + num χ (c i) (b j))).2
  rw [ht0] at h2
  unfold time at h1 h2 h3
  refine FANFLIP.per_eq (l := 0) (L := (χ.order : ℤ) + 2) rfl ?_ ?_ (by positivity) <;> (rw [sub_mul]; nlinarith)

include hM in
theorem list_with {y : B →₀ ℝ} (hy : y ∈ aPos cs) : ∃ b j, Lists χ b ∧ b j = y := by
  have h1 : ({y} : Finset (B →₀ ℝ)) ∈ gammaC χ := (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨Finset.singleton_subset_iff.2 hy, fun x hx z hz hne =>
    absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hz).symm) hne⟩
  obtain ⟨a, ha, h2⟩ := list_of_face cs χ h1
  obtain ⟨j, hj⟩ := h2 y (Finset.mem_singleton_self y)
  exact ⟨a, j, ha, hj⟩

include hM in
theorem col_R {c : B → B →₀ ℝ} (hc : Lists χ c) {y : B →₀ ℝ} (hy : y ∈ aPos cs) : col cs χ (fun i => Rphi χ (c i)) (Rphi χ y) = col cs χ c y := by
  obtain ⟨b, j, hb, rfl⟩ := list_with cs χ hM hy
  obtain ⟨⟨G, hG, -⟩, -⟩ := (FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 c b hc hb
  funext i
  rw [← col_win cs χ hM hc hb hG i j, ← col_win cs χ hM (FANCHAR.lists_R cs χ hM hc) (FANCHAR.lists_R cs χ hM hb) (win_R cs χ hM hc hb hG) i j]

include hM in
theorem R_mem (j : ℕ) {x : B →₀ ℝ} (hx : x ∈ aPos cs) : (Rphi χ)^[j] x ∈ aPos cs := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact (F44.Bridge.rphi_bijOn cs χ).mapsTo ih

include hM in
theorem R_inj (j : ℕ) : Set.InjOn (Rphi χ)^[j] (aPos cs) := by
  induction j with
  | zero => exact fun x _ y _ h => h
  | succ j ih =>
    intro x hx y hy h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih hx hy ((F44.Bridge.rphi_bijOn cs χ).injOn (R_mem cs χ hM j hx) (R_mem cs χ hM j hy) h)

include hM in
theorem lists_Rj (j : ℕ) {c : B → B →₀ ℝ} (hc : Lists χ c) : Lists χ (fun i => (Rphi χ)^[j] (c i)) := by
  induction j with
  | zero => exact hc
  | succ j ih => simp only [Function.iterate_succ_apply']; exact FANCHAR.lists_R cs χ hM ih

include hM in
theorem col_Rj (j : ℕ) {c : B → B →₀ ℝ} (hc : Lists χ c) {y : B →₀ ℝ} (hy : y ∈ aPos cs) : col cs χ (fun i => (Rphi χ)^[j] (c i)) ((Rphi χ)^[j] y) = col cs χ c y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rw [col_R cs χ hM (lists_Rj cs χ hM j hc) (R_mem cs χ hM j hy)]; exact ih

include hM in
theorem ht_Rj (j : ℕ) {y : B →₀ ℝ} (hy : y ∈ aPos cs) : ht cs χ ((Rphi χ)^[j] y) = ht cs χ y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ht_R cs χ hM (R_mem cs χ hM j hy)]; exact ih

/-- `Lam(j)`: -/
noncomputable def Lam (χ : Bicolouring cs) (j : ℕ) : Finset (Finset (AtomOf (B →₀ ℝ))) := orbitC (gammaC χ) (Rphi χ)^[j]

include hM in
/-- the polytope of `Lam(j)` in the coordinates of an invariant cluster `c`: the form of an orbit `A` at the point `e` of an invariant set `O` of labels is the sum of the coordinates in `O` of the
labels of `A` -/
theorem lam_data {j : ℕ} {c : B → B →₀ ℝ} (hc : Lists χ c) (hCj : (Finset.univ.image c).image (Rphi χ)^[j] = Finset.univ.image c) : IsComplex (gammaC χ) ∧
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E) (g : AtomOf (B →₀ ℝ) → Module.Dual ℝ E) (h : AtomOf (B →₀ ℝ) → ℝ),
      (∀ f : Module.Dual ℝ E, ∃ C : ℝ, ∀ y, (∀ a ∈ verts (Lam cs χ j), g a y ≤ h a) → f y ≤ C) ∧
      (∀ S, S ∈ Lam cs χ j ↔ ∃ y, (∀ a ∈ verts (Lam cs χ j), g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ verts (Lam cs χ j) ∧ g a y = h a) ∧
      ∀ O : AtomOf (B →₀ ℝ), O.val ⊆ aPos cs → O.val.image (Rphi χ)^[j] = O.val → ∃ e : E, ∀ A, g A e = ∑ d ∈ A.val, ∑ i, if c i ∈ O.val then col cs χ c d i else 0 := by
  have hcj := lists_Rj cs χ hM j hc
  obtain ⟨e, he⟩ := L73W.same_image_perm hcj.1 (e := c) (by rw [← hCj, Finset.image_image]; rfl)
  have hcol : ∀ y ∈ aPos cs, ∀ i, col cs χ c ((Rphi χ)^[j] y) (e i) = col cs χ c y i := fun y hy i => by
    rw [← col_Rj cs χ hM j hc hy]
    have h1 := CLSTAB.Q_perm cs χ hM hc e (Finsupp.single ((Rphi χ)^[j] y) 1) i
    unfold Q at h1
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h1
    rw [← h1]
    exact congrFun (congrArg (fun c' => col cs χ c' ((Rphi χ)^[j] y)) (funext fun i => (he i).symm : c ∘ e = fun i => (Rphi χ)^[j] (c i))) i
  have hK : ∀ S, S ∈ gammaC χ ↔ ∃ D ∈ facets (gammaC χ), S ⊆ D := fun S => by
    constructor
    · intro hS
      obtain ⟨a, ha, h1⟩ := list_of_face cs χ hS
      exact ⟨_, cluster_fac cs χ ha.2, fun y hy => by obtain ⟨i, rfl⟩ := h1 y hy; exact Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
    · rintro ⟨D, hD, hSD⟩
      exact (F16.CpfApi.gammaC_isComplex cs χ).2 D (fac_cluster cs χ hD).1 S hSD
  have h := slice_core (K := gammaC χ) (σ := (Rphi χ)^[j]) (π := LinearMap.funLeft ℝ ℝ e.symm) (convex_chart cs χ hM hc) hK (fun D hD => ?_) (R_inj cs χ hM j)
    (fun b hb => ?_) (fun b hb => ht_Rj cs χ hM j hb)
  · refine ⟨h.1, invU (LinearMap.funLeft ℝ ℝ e.symm), inferInstance, inferInstance, inferInstance, gU (col cs χ c) (LinearMap.funLeft ℝ ℝ e.symm), fun O => ∑ b ∈ O.val, ht cs χ b, h.2.1, h.2.2, fun O hOa hO => ?_⟩
    let f : Module.Dual ℝ (B → ℝ) := ∑ i, if c i ∈ O.val then LinearMap.proj i else 0
    have hf : ∀ v, f v = ∑ i, if c i ∈ O.val then v i else 0 := fun v => by
      show (∑ i, if c i ∈ O.val then (LinearMap.proj i : Module.Dual ℝ (B → ℝ)) else 0) v = _
      rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    have hinv : ∀ i, c (e i) ∈ O.val ↔ c i ∈ O.val := fun i => by
      have h1 : c (e i) = (Rphi χ)^[j] (c i) := (he i).symm
      rw [h1]
      constructor
      · intro h2
        rw [← hO] at h2
        obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 h2
        by_cases hxc : x ∈ aPos cs
        · rwa [← R_inj cs χ hM j hxc (mem_ap cs χ hc i) hx']
        · exact absurd (hOa hx) hxc
      · intro h2; rw [← hO]; exact Finset.mem_image_of_mem _ h2
    refine ⟨⟨f, fun v => ?_⟩, fun A => ?_⟩
    · rw [hf, hf, ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply]; simp only [hinv]
    · rw [gU_apply]; exact Finset.sum_congr rfl fun d _ => hf _
  · obtain ⟨a, ha, rfl⟩ := list_of_cluster cs χ (fac_cluster cs χ hD)
    rw [Finset.image_image]; exact cluster_fac cs χ (lists_Rj cs χ hM j ha).2
  · funext i
    rw [LinearMap.funLeft_apply, ← hcol b hb (e.symm i), Equiv.apply_symm_apply]

include hM in

theorem lam_inv {j : ℕ} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) (hCj : C.image (Rphi χ)^[j] = C) :
    IsDualOfSimplePolytope (Lam cs χ j) ∧ SHL.Shellable (Lam cs χ j) := by
  obtain ⟨c, hc, rfl⟩ := list_of_cluster cs χ hC
  obtain ⟨h1, E, _, _, _, g, h, h2, h3, -⟩ := lam_data cs χ hM hc hCj
  have h4 := OrbitApi.orbitC_isComplex (gammaC χ) (Rphi χ)^[j] h1
  have h5 : IsDualOfSimplePolytope (Lam cs χ j) := IsDualOfSimplePolytope.mk' h4 g h h2 h3
  exact ⟨h5, h5.shellable h4⟩

end Rot

end LAMPOLY

-- Part 6

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LAMPOLY

open F1 F16 F74 F18
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap eA eB HH)
open CLSTAB (Q col col_win Q_vec vec vec_apply vec_out eq_vec trop_vec Trop Has pt Fac Fac_facet xiFan col_self bij agree Q_supp)
open CLJUMP (IsFlipAt IsTrans)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Uniq

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- two clusters that contain the face `τ` and have coordinates `> 0` of the same point off `τ` are equal -/
theorem adapted_uniq {τ : Finset (B →₀ ℝ)} {φ : (B →₀ ℝ) →₀ ℝ} (hφ : Trop cs χ φ) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hτ : Has a τ) (hτ' : Has a' τ)
    (h : ∀ i, a i ∉ τ → 0 < Q cs χ a φ i) (h' : ∀ i, a' i ∉ τ → 0 < Q cs χ a' φ i) : Finset.univ.image a = Finset.univ.image a' := by
  have hself : ∀ {a : B → B →₀ ℝ}, Lists χ a → ∀ (w : B → ℝ) i, Q cs χ a (vec a w) i = w i := fun {a} ha w i => by
    rw [Q_vec]; simp only [col_self cs χ hM ha, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hbig : ∀ (f : B → ℝ) i, 0 < f i + (1 + ∑ i, |f i|) := fun f i => by
    have h1 := Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ i)
    have h2 := neg_abs_le (f i)
    linarith
  let N : ℝ := 1 + ∑ i, |Q cs χ a' φ i|
  let x1 : B → ℝ := fun i => Q cs χ a' φ i + if a' i ∈ τ then N else 0
  have hx1 : ∀ i, 0 < x1 i := fun i => by
    show 0 < Q cs χ a' φ i + if a' i ∈ τ then N else 0
    split_ifs with hi
    · exact hbig (Q cs χ a' φ) i
    · rw [add_zero]; exact h' i hi
  have hT1 := trop_vec cs χ ha' fun i => (hx1 i).le
  have h1 := agree cs χ hM hT1 hφ ha' hτ' (fun i hi => by rw [hself ha']; show Q cs χ a' φ i + (if a' i ∈ τ then N else 0) = _; rw [ite_eq_right hi, add_zero]) ha hτ
  let K : ℝ := 1 + ∑ i, |Q cs χ a (vec a' x1) i|
  have hK : 0 < K := by show 0 < 1 + ∑ i, |Q cs χ a (vec a' x1) i|; positivity
  let x2 : B → ℝ := fun i => x1 i + K * if a' i ∈ τ then 1 else 0
  have hx2 : ∀ i, 0 < x2 i := fun i => by
    show 0 < x1 i + K * if a' i ∈ τ then 1 else 0
    have := hx1 i
    split_ifs <;> linarith
  have hT2 := trop_vec cs χ ha' fun i => (hx2 i).le
  let e : B → ℝ := fun i => if a' i ∈ τ then 1 else 0
  have hQ : ∀ i, Q cs χ a (vec a' x2) i = Q cs χ a (vec a' x1) i + K * if a i ∈ τ then 1 else 0 := fun i => by
    have h2 : Q cs χ a (vec a' x2) i = Q cs χ a (vec a' x1) i + K * Q cs χ a (vec a' e) i := by
      rw [Q_vec, Q_vec, Q_vec, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by show (x1 j + K * e j) * _ = _; ring
    have h3 : Q cs χ a (vec a' e) i = vec a' e (a i) := Q_supp cs χ hM (fun y hy => by
      by_contra hc
      apply hy
      by_cases hj : ∃ j, a' j = y
      · obtain ⟨j, rfl⟩ := hj; rw [vec_apply ha'.1]; exact ite_eq_right hc
      · push Not at hj; exact vec_out e hj) ha hτ i
    rw [h2, h3]; congr 2
    by_cases hj : ∃ j, a' j = a i
    · obtain ⟨j, hj⟩ := hj; rw [← hj, vec_apply ha'.1]
    · push Not at hj; rw [vec_out e hj, ite_eq_right fun h4 => by obtain ⟨j, h5⟩ := hτ' _ h4; exact hj j h5]
  have hpos : ∀ i, 0 < Q cs χ a (vec a' x2) i := fun i => by
    rw [hQ]
    by_cases hi : a i ∈ τ
    · rw [ite_eq_left hi, mul_one]; exact hbig (Q cs χ a (vec a' x1)) i
    · rw [ite_eq_right hi, mul_zero, add_zero, h1 i hi]; exact h i hi
  have h5 := (bij cs χ hM ha).1 _ _ hT2 (trop_vec cs χ ha fun i => (hpos i).le) (funext fun i => (hself ha _ i).symm)
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ ha.1, Finset.card_image_of_injective _ ha'.1])
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  by_contra hc
  have h6 := congrArg (fun f => f (a i)) h5
  rw [vec_apply ha.1, vec_out x2 fun j hj => hc (by rw [← hj]; exact Finset.mem_image_of_mem a' (Finset.mem_univ j))] at h6
  have := hpos i
  linarith

/-- in a complete fan a point has one combination with coefficients `≥ 0` of the rays of a cone -/
theorem fan_uniq {ι U : Type*} [LinearOrder ι] [AddCommGroup U] [Module ℝ U] {F : Submodule ℝ U} {r : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan F r Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ)
    {l l' : ι → ℝ} (h0 : ∀ i, 0 ≤ l i) (h0' : ∀ i, 0 ≤ l' i) (h1 : ∀ i, i ∉ c → l i = 0) (h1' : ∀ i, i ∉ c' → l' i = 0) (h : ∑ i ∈ c, l i • r i = ∑ i ∈ c', l' i • r i) : l = l' := by
  classical
  have hz : ∑ i ∈ c, l i • r i ∈ coneOf r (c ∩ c') := by
    rw [← hF.2.2.2.1 c hc c' hc']
    exact ⟨⟨l, fun i _ => h0 i, rfl⟩, ⟨l', fun i _ => h0' i, h⟩⟩
  obtain ⟨m, -, hm⟩ := hz
  have key : ∀ {d : Finset ι} {q : ι → ℝ}, d ∈ Φ → c ∩ c' ⊆ d → (∀ i, i ∉ d → q i = 0) → ∑ i ∈ d, q i • r i = ∑ i ∈ c ∩ c', m i • r i → ∀ i, q i = if i ∈ c ∩ c' then m i else 0 := by
    intro d q hd hsub hq he i
    by_cases hi : i ∈ d
    · refine ROTCM.eq_of (hF.2.2.1 d hd) (g := fun i => if i ∈ c ∩ c' then m i else 0) ?_ hi
      rw [he]
      refine (Finset.sum_subset_zero_on_sdiff hsub (fun x hx => ?_) fun x hx => ?_)
      · rw [ite_eq_right (Finset.mem_sdiff.1 hx).2, zero_smul]
      · rw [ite_eq_left hx]
    · rw [hq i hi, ite_eq_right fun h' => hi (hsub h')]
  funext i
  rw [key hc Finset.inter_subset_left h1 hm i, key hc' Finset.inter_subset_right h1' (h.symm.trans hm) i]

theorem push {ι κ U : Type*} [Fintype κ] [LinearOrder ι] [AddCommGroup U] [Module ℝ U] (V : κ → ι) (w : κ → ℝ) (r : ι → U) {d : Finset ι} (hd : ∀ s, V s ∈ d) :
    ∑ p ∈ d, (∑ s, if V s = p then w s else 0) • r p = ∑ s, w s • r (V s) := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (V s)]
  · rw [ite_eq_left rfl]
  · intro p _ hp; rw [ite_eq_right (Ne.symm hp), zero_smul]
  · intro h'; exact absurd (hd s) h'

end Uniq

/-- some point of the fixed space of `z ↦ exp(2πij/(h+2)) u z` in `V ⊗ ℂ` is fixed by no reflection. -/
def RegularRow (Q : CoxFactor) (j : ℕ) (u : Q.G) : Prop :=
  ∃ z ∈ ROTCM.rowFix Q.chi {(j, u)}, ∀ t : Q.G, Q.cs.IsReflection t → CLSTAB.act Q.cs t z ≠ z

theorem iter_root (Q : CoxFactor) (j : ℕ) (v : CPFVtx Q.B) : ((Rx Q.chi)^[j] v).root = (Rphi Q.chi)^[j] v.root := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem regular_cluster (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) : ∃ C, IsCluster Q.chi C ∧ C.image (Rphi Q.chi)^[j] = C := by
  classical
  obtain ⟨z, hz, hreg⟩ := h
  have hzT := (ROTCM.mem_rowFix Q {(j, u)} z).1 hz (j, u) rfl
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  have hU := CLSTAB.unitProof_CLSTAB Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  obtain ⟨g, a, b, r, y, x, G, ha, hb, hr, hG, hy, hx, had, hzp⟩ := hU.1 z
  obtain ⟨R, hR, -⟩ := CLJUMP.dual_exists Q.cs Q.chi Q.irr ha
  have hq : ∀ i, ∑ m, G i m * x m = CLSTAB.Q Q.cs Q.chi a (vec b x) i := fun i => by
    rw [Q_vec]; exact Finset.sum_congr rfl fun m _ => by rw [col_win Q.cs Q.chi Q.irr ha hb hG, mul_comm]
  -- no coordinate pair is zero
  have hne : ¬ ∃ i, y i = 0 ∧ ∑ m, G i m * x m = 0 := fun h0 => by
    obtain ⟨t, ht, ht2⟩ := (hU.2.2.2.2.2 a b r y x G R ha hb hr hG hR hy hx had).2.2.2.1.2 h0
    refine hreg (g * t * g⁻¹) (ht.conj g) ?_
    rw [hzp, ← CLSTAB.act_mul, inv_mul_cancel_right, CLSTAB.act_mul, ht2]
  -- the two expressions of the point `z`
  let σ := F16.CoxeterSystem.geometricRepresentation Q.cs
  let V : Q.B ⊕ Q.B → XiVtx Q.B := Sum.elim (fun i => ⟨false, ⟨a i, σ g (xv Q.chi (a i))⟩⟩) fun i => ⟨true, ⟨b i, σ (g * r) (xv Q.chi (b i))⟩⟩
  let w : Q.B ⊕ Q.B → ℝ := Sum.elim y x
  let T := ROTCM.liftXi (ROTCM.rowT Q.chi (j, u))
  have hw : ∀ s, 0 ≤ w s := fun s => by cases s; exacts [hy _, hx _]
  have hz1 : z = ∑ s, w s • xiRay Q.chi k (V s) := by rw [hzp, CLSTAB.act_pt, Fintype.sum_sum_type]; rfl
  have hVv : ∀ s, (V s).vtx ∈ verts (cpf Q.cs Q.chi) := fun s => by
    cases s with
    | inl i => exact F44.Vert.mk_mem_verts Q.cs Q.chi (mem_ap Q.cs Q.chi ha i) g
    | inr i => exact F44.Vert.mk_mem_verts Q.cs Q.chi (mem_ap Q.cs Q.chi hb i) (g * r)
  have hz2 : z = ∑ s, w s • xiRay Q.chi k (T (V s)) := by
    conv_lhs => rw [← hzT, hz1, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul]; congr 1; exact (ROTCM.ray_row Q.cs Q.chi k hk (V s).half (j, u) (hVv s)).1.symm
  obtain ⟨c, hcd⟩ : ∃ c, c = Fac Q.cs Q.chi a b r g := ⟨_, rfl⟩
  have hc : c ∈ Xi Q.cs Q.chi ω k := hcd ▸ (Finset.mem_filter.1 (Fac_facet Q.cs Q.chi Q.irr hω hk ha hb hr g)).1
  have hVc : ∀ s, V s ∈ c := fun s => by
    rw [hcd]
    cases s with
    | inl i => exact (CLSTAB.mem_F Q.cs Q.chi).2 ⟨⟨i, rfl⟩, rfl⟩
    | inr i => exact (CLSTAB.mem_T Q.cs Q.chi).2 ⟨⟨i, rfl⟩, rfl⟩
  have hc' := ROTCM.Xi_row Q hω k hk (j, u) hc
  have hsum : ∀ (V' : Q.B ⊕ Q.B → XiVtx Q.B) (d : Finset (XiVtx Q.B)), (∀ s, V' s ∈ d) → ∑ p ∈ d, (∑ s, if V' s = p then w s else 0) • xiRay Q.chi k p = ∑ s, w s • xiRay Q.chi k (V' s) := by
    intro V' d hd
    exact push V' w (xiRay Q.chi k) hd
  have hTc : ∀ s, T (V s) ∈ c.image T := fun s => Finset.mem_image_of_mem T (hVc s)
  have hll := fan_uniq (xiFan Q.cs Q.chi Q.irr hω hk) hc hc' (l := fun p => ∑ s, if V s = p then w s else 0) (l' := fun p => ∑ s, if T (V s) = p then w s else 0)
    (fun p => Finset.sum_nonneg fun s _ => by split_ifs; exacts [hw s, le_rfl]) (fun p => Finset.sum_nonneg fun s _ => by split_ifs; exacts [hw s, le_rfl])
    (fun p hp => Finset.sum_eq_zero fun s _ => by rw [ite_eq_right]; rintro rfl; exact hp (hVc s)) (fun p hp => Finset.sum_eq_zero fun s _ => by rw [ite_eq_right]; rintro rfl; exact hp (hTc s))
    ((hsum V c hVc).trans ((hz1.symm.trans hz2).trans (hsum (fun s => T (V s)) _ hTc).symm))
  -- the coefficients of a label
  let P : Finset (XiVtx Q.B) := Finset.univ.image V ∪ Finset.univ.image fun s => T (V s)
  have hlab : ∀ (β : Bool) (e : Q.B →₀ ℝ), (∑ s, if (V s).half = β ∧ (V s).vtx.root = e then w s else 0) = ∑ s, if (T (V s)).half = β ∧ (T (V s)).vtx.root = e then w s else 0 := by
    intro β e
    have h2 : ∀ (V' : Q.B ⊕ Q.B → XiVtx Q.B), (∀ s, V' s ∈ P) → (∑ s, if (V' s).half = β ∧ (V' s).vtx.root = e then w s else 0) = ∑ p ∈ P, if p.half = β ∧ p.vtx.root = e then ∑ s, (if V' s = p then w s else 0) else 0 := by
      intro V' hV'
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq]
      by_cases h3 : (V' s).half = β ∧ (V' s).vtx.root = e
      · rw [ite_eq_left h3, ite_eq_left (Finset.mem_filter.2 ⟨hV' s, h3⟩)]
      · rw [ite_eq_right h3]; symm; rw [ite_eq_right]; exact fun h4 => h3 (Finset.mem_filter.1 h4).2
    rw [h2 V fun s => Finset.mem_union_left _ (Finset.mem_image_of_mem V (Finset.mem_univ s)), h2 (fun s => T (V s)) fun s => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))]
    exact Finset.sum_congr rfl fun p _ => by rw [show (∑ s, if V s = p then w s else 0) = ∑ s, if T (V s) = p then w s else 0 from congrFun hll p]
  have hvec : ∀ (a : Q.B → Q.B →₀ ℝ) (y : Q.B → ℝ) e, vec a y e = ∑ i, if a i = e then y i else 0 := fun a y e => by
    unfold vec; rw [Finsupp.finsetSum_apply]; exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply
  have hroot : ∀ s, (T (V s)).vtx.root = (Rphi Q.chi)^[j] (V s).vtx.root := fun s => iter_root Q j _
  let a' : Q.B → Q.B →₀ ℝ := fun i => (Rphi Q.chi)^[j] (a i)
  let b' : Q.B → Q.B →₀ ℝ := fun i => (Rphi Q.chi)^[j] (b i)
  have hψ : vec a y = vec a' y := Finsupp.ext fun e => by
    have h2 := hlab false e
    simp only [hroot, Fintype.sum_sum_type] at h2
    simp only [V, T, w, ROTCM.liftXi, Sum.elim_inl, Sum.elim_inr, true_and, Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero, add_zero] at h2
    rw [hvec, hvec]; exact h2
  have hφ : vec b x = vec b' x := Finsupp.ext fun e => by
    have h2 := hlab true e
    simp only [hroot, Fintype.sum_sum_type] at h2
    simp only [V, T, w, ROTCM.liftXi, Sum.elim_inl, Sum.elim_inr, true_and, Bool.false_eq_true, false_and, ite_false, Finset.sum_const_zero, zero_add] at h2
    rw [hvec, hvec]; exact h2
  have ha' : Lists Q.chi a' := lists_Rj Q.cs Q.chi Q.irr j ha
  refine ⟨Finset.univ.image a, ha.2, ?_⟩
  rw [Finset.image_image]
  have hsupp : ∀ {a : Q.B → Q.B →₀ ℝ}, vec a y = vec a' y → Has a (vec a' y).support := fun {a} h2 e he => by
    by_contra hc; push Not at hc
    exact Finsupp.mem_support_iff.1 he (by rw [← h2]; exact vec_out y hc)
  have hpos : ∀ i, y i = 0 → 0 < CLSTAB.Q Q.cs Q.chi a (vec b x) i := fun i hi => by
    rw [← hq]
    exact lt_of_le_of_ne (had i hi) fun h' => hne ⟨i, hi, h'.symm⟩
  refine (adapted_uniq Q.cs Q.chi Q.irr (trop_vec Q.cs Q.chi hb hx) ha ha' (hsupp hψ) (hsupp rfl) (fun i hi => hpos i ?_) fun i hi => ?_).symm
  · rw [Finsupp.notMem_support_iff, ← hψ, vec_apply ha.1] at hi; exact hi
  · rw [Finsupp.notMem_support_iff, vec_apply ha'.1] at hi
    have h2 : CLSTAB.Q Q.cs Q.chi a' (vec b x) i = CLSTAB.Q Q.cs Q.chi a (vec b x) i := by
      conv_lhs => rw [hφ]
      rw [Q_vec, Q_vec]
      exact Finset.sum_congr rfl fun m _ => by rw [col_Rj Q.cs Q.chi Q.irr j ha (mem_ap Q.cs Q.chi hb m)]
    rw [h2]; exact hpos i hi

/-- For every finite irreducible real reflection group (with a two-colouring of its nodes) and every regular row `(u, j)`: the complex `Lam(j)` of the `R^j`-orbits of
compatible labels is the boundary complex of the dual of a simple polytope, and it is pure and shellable. -/
theorem lam_regular (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) : IsDualOfSimplePolytope (Lam Q.cs Q.chi j) ∧ SHL.Shellable (Lam Q.cs Q.chi j) := by
  obtain ⟨C, hC, hCj⟩ := regular_cluster Q j u h
  exact lam_inv Q.cs Q.chi Q.irr hC hCj

end LAMPOLY

-- Part 7

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! Orders of facets, local minima, complete fans. -/

namespace LAMPOLY

open F1 F74

section Ord

variable {V : Type*} [LinearOrder V] {K : Finset (Finset V)}

/-- different facets have different numbers, and for each pair of facets `M'` before `M` there is a facet `M''`
before `M` with `M' ∩ M ⊆ M''` such that `M'' ∩ M` is `M` without one vertex. -/
def Shells {R : Type*} [LinearOrder R] (K : Finset (Finset V)) (r : Finset V → R) : Prop :=
  Set.InjOn r (facets K) ∧ ∀ M ∈ facets K, ∀ M' ∈ facets K, r M' < r M → ∃ M'' ∈ facets K, r M'' < r M ∧ M' ∩ M ⊆ M'' ∧ ∃ m ∈ M, M'' ∩ M = M.erase m

/-- `M` is a local minimum of the order in the star of `G`: no facet that contains `M` without one vertex outside `G` is before `M` -/
def LocMin {R : Type*} [LinearOrder R] (K : Finset (Finset V)) (r : Finset V → R) (G M : Finset V) : Prop :=
  M ∈ facets K ∧ G ⊆ M ∧ ∀ m ∈ M, m ∉ G → ∀ M' ∈ facets K, M.erase m ⊆ M' → r M ≤ r M'

theorem fac_eq {M M' : Finset V} (hM : M ∈ facets K) (hM' : M' ∈ facets K) (h : M ⊆ M') : M = M' := (Finset.mem_filter.1 hM).2 M' (Finset.mem_filter.1 hM').1 h

theorem shells_iff {R : Type*} [LinearOrder R] {r : Finset V → R} (hr : Set.InjOn r (facets K)) : Shells K r ↔ ∀ G M M', LocMin K r G M → LocMin K r G M' → M = M' := by
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ G M M', LocMin K r G M → LocMin K r G M' → ¬ r M' < r M := by
      rintro G M M' ⟨h1, h2, h3⟩ ⟨h4, h5, -⟩ hlt
      obtain ⟨M'', h6, h7, h8, m, hm, h9⟩ := h M h1 M' h4 hlt
      refine absurd (h3 m hm (fun hG => ?_) M'' h6 (h9 ▸ Finset.inter_subset_left)) (not_le.2 h7)
      have : m ∈ M'' ∩ M := Finset.mem_inter.2 ⟨h8 (Finset.mem_inter.2 ⟨h5 hG, hm⟩), hm⟩
      rw [h9] at this; exact Finset.notMem_erase m M this
    intro G M M' h1 h2
    exact hr h1.1 h2.1 (le_antisymm (not_lt.1 (key G M M' h1 h2)) (not_lt.1 (key G M' M h2 h1)))
  · intro h
    refine ⟨hr, fun M hM M' hM' hlt => ?_⟩
    have hne : ((facets K).filter fun F => M' ∩ M ⊆ F).Nonempty := ⟨M', Finset.mem_filter.2 ⟨hM', Finset.inter_subset_left⟩⟩
    obtain ⟨M0, h0, hmin⟩ := Finset.exists_min_image _ r hne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h0
    have hL0 : LocMin K r (M' ∩ M) M0 := ⟨h1, h2, fun m hm hmG F hF hsub => hmin F (Finset.mem_filter.2 ⟨hF, fun x hx => hsub (Finset.mem_erase.2 ⟨fun h' => hmG (h' ▸ hx), h2 hx⟩)⟩)⟩
    have hnL : ¬ LocMin K r (M' ∩ M) M := fun hL => by
      have := h _ _ _ hL0 hL
      rw [← this] at hlt
      exact absurd (hmin M' (Finset.mem_filter.2 ⟨hM', Finset.inter_subset_left⟩)) (not_le.2 hlt)
    unfold LocMin at hnL
    push Not at hnL
    obtain ⟨m, hm, hmG, F, hF, hsub, hlt'⟩ := hnL hM Finset.inter_subset_right
    refine ⟨F, hF, hlt', fun x hx => hsub (Finset.mem_erase.2 ⟨fun h' => hmG (h' ▸ hx), (Finset.mem_inter.1 hx).2⟩), m, hm, ?_⟩
    ext x
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨h3, h4⟩
      refine Finset.mem_erase.2 ⟨?_, h4⟩
      rintro rfl
      have := fac_eq hM hF fun y hy => by
        by_cases hyx : y = x
        · exact hyx ▸ h3
        · exact hsub (Finset.mem_erase.2 ⟨hyx, hy⟩)
      rw [this] at hlt'; exact lt_irrefl _ hlt'
    · exact fun h3 => ⟨hsub h3, Finset.mem_of_mem_erase h3⟩

/-- only the order counts: the same with numbers in `ℕ` -/
theorem toNat {R : Type*} [LinearOrder R] {r : Finset V → R} (hr : Set.InjOn r (facets K)) :
    ∃ t : Finset V → ℕ, (∀ M ∈ facets K, ∀ M' ∈ facets K, r M < r M' → t M < t M') ∧ Set.InjOn t (facets K) ∧ (Shells K r → Shells K t) := by
  let t : Finset V → ℕ := fun M => ((facets K).filter fun F => r F < r M).card
  have h1 : ∀ M ∈ facets K, ∀ M' ∈ facets K, r M < r M' → t M < t M' := fun M hM M' hM' h => Finset.card_lt_card (by
    refine ⟨fun F hF => ?_, fun h' => ?_⟩
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hF; exact Finset.mem_filter.2 ⟨h2, h3.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨hM, h⟩))).2)
  have h2 : ∀ M ∈ facets K, ∀ M' ∈ facets K, t M < t M' → r M < r M' := fun M hM M' hM' h => by
    rcases lt_trichotomy (r M) (r M') with h' | h' | h'
    · exact h'
    · rw [hr hM hM' h'] at h; exact absurd h (lt_irrefl _)
    · exact absurd (h1 M' hM' M hM h') (not_lt.2 h.le)
  have h3 : Set.InjOn t (facets K) := fun M hM M' hM' h => by
    rcases lt_trichotomy (r M) (r M') with h' | h' | h'
    · exact absurd h (h1 M hM M' hM' h').ne
    · exact hr hM hM' h'
    · exact absurd h (h1 M' hM' M hM h').ne'
  refine ⟨t, h1, h3, fun h => ⟨h3, fun M hM M' hM' hlt => ?_⟩⟩
  obtain ⟨F, hF, h4, h5⟩ := h.2 M hM M' hM' (h2 M' hM' M hM hlt)
  exact ⟨F, hF, h1 F hF M hM h4, h5⟩

theorem Shells.shellable {r : Finset V → ℕ} (h : Shells K r) (hc : IsComplex K) (hp : IsPure K) : SHL.Shellable K := by
  have hex : ∀ S ∈ K, ∃ F ∈ facets K, S ⊆ F := fun S hS => by
    obtain ⟨F, h1, h2⟩ := HXT6.exists_facet_superset hS; exact ⟨F, h1, h2⟩
  obtain ⟨Fc, h1, h2, h3⟩ := enum (facets K) (fun F => (r F : ℝ)) fun F hF F' hF' h' => h.1 hF hF' (by have : (r F : ℝ) = r F' := h'; exact_mod_cast this)
  refine ⟨(facets K).card, Fc, ?_, fun S => ⟨fun hS => ?_, ?_⟩, fun i hi => by have := hp _ (h1 i hi); omega, fun i j hij hj => ?_⟩
  · obtain ⟨F, hF, -⟩ := hex ∅ hc.1; exact Finset.card_pos.2 ⟨F, hF⟩
  · obtain ⟨F, hF, hSF⟩ := hex S hS
    obtain ⟨i, hi, rfl⟩ := h2 F hF
    exact ⟨i, hi, hSF⟩
  · rintro ⟨i, hi, hS⟩; exact hc.2 _ (Finset.mem_filter.1 (h1 i hi)).1 _ hS
  · have hlt := h3 i j hij hj
    refine ⟨fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt, ?_⟩
    obtain ⟨F, hF, h4, h5, m, hm, h6⟩ := h.2 _ (h1 j hj) _ (h1 i (hij.trans hj)) (by exact_mod_cast hlt)
    obtain ⟨k, hk, rfl⟩ := h2 F hF
    refine ⟨k, ?_, h5, m, hm, h6⟩
    by_contra hc'
    rcases eq_or_lt_of_le (not_lt.1 hc') with h' | h'
    · rw [h'] at h4; exact lt_irrefl _ h4
    · have := h3 j k h' hk
      have h7 : r (Fc j) < r (Fc k) := by exact_mod_cast this
      exact lt_asymm h7 h4

/-- each ridge is in at most two facets -/
def Thin (K : Finset (Finset V)) : Prop := ∀ M ∈ facets K, ∀ m ∈ M, ∀ M1 ∈ facets K, ∀ M2 ∈ facets K, M1 ≠ M → M2 ≠ M → M.erase m ⊆ M1 → M.erase m ⊆ M2 → M1 = M2

/-- each ridge is in a second facet -/
def Closed (K : Finset (Finset V)) : Prop := ∀ M ∈ facets K, ∀ m ∈ M, ∃ M' ∈ facets K, M' ≠ M ∧ M.erase m ⊆ M'

/-- the stars are connected through the ridges -/
def Conn (K : Finset (Finset V)) : Prop := ∀ G, ∀ M ∈ facets K, ∀ M' ∈ facets K, G ⊆ M → G ⊆ M' →
  Relation.ReflTransGen (fun d e : Finset V => d ∈ facets K ∧ e ∈ facets K ∧ G ⊆ d ∧ G ⊆ e ∧ (d ∩ e).card + 1 = d.card ∧ e.card = d.card) M M'

theorem erase_of_card {d e : Finset V} (h : (d ∩ e).card + 1 = d.card) : ∃ m ∈ d, m ∉ e ∧ d.erase m ⊆ e := by
  have h1 : (d \ e).card = 1 := by have := Finset.card_inter_add_card_sdiff d e; omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h1
  have h2 : m ∈ d \ e := hm ▸ Finset.mem_singleton_self m
  refine ⟨m, (Finset.mem_sdiff.1 h2).1, (Finset.mem_sdiff.1 h2).2, fun x hx => ?_⟩
  by_contra hc
  have : x ∈ d \ e := Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase hx, hc⟩
  rw [hm] at this; exact (Finset.mem_erase.1 hx).1 (Finset.mem_singleton.1 this)

/-- if each star of a face of codimension two has one local minimum, then each star has one local minimum -/
theorem local_min (hT : Thin K) (hC : Conn K) (r : Finset V → ℕ) (h : ∀ M ∈ facets K, ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → ∀ M1 M2, LocMin K r ((M.erase m).erase m') M1 → LocMin K r ((M.erase m).erase m') M2 → M1 = M2)
    (hr : Set.InjOn r (facets K)) (G M M' : Finset V) (hM : LocMin K r G M) (hM' : LocMin K r G M') : M = M' := by
  let D : Finset V → Finset V → Finset V → Prop := fun G M F => F ∈ facets K ∧ G ⊆ F ∧ r F < r M ∧ ∃ m ∈ M, m ∉ G ∧ M.erase m ⊆ F
  have hD : ∀ {G G' : Finset V}, G ⊆ G' → ∀ {M F}, Relation.ReflTransGen (D G') M F → Relation.ReflTransGen (D G) M F := fun {G G'} hG {M F} hMF => Relation.ReflTransGen.mono (r := D G') (p := D G)
    (fun a b ⟨h1, h2, h3, m, h4, h5, h6⟩ => ⟨h1, hG.trans h2, h3, m, h4, fun h' => h5 (hG h'), h6⟩) M F hMF
  have hdesc : ∀ (G : Finset V) (n : ℕ) M, r M = n → M ∈ facets K → G ⊆ M → ∃ F, LocMin K r G F ∧ Relation.ReflTransGen (D G) M F := by
    intro G n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M hn hM hG
      by_cases hL : LocMin K r G M
      · exact ⟨M, hL, .refl⟩
      · unfold LocMin at hL; push Not at hL
        obtain ⟨m, hm, hmG, F, hF, hs, hlt⟩ := hL hM hG
        have hGF : G ⊆ F := fun x hx => hs (Finset.mem_erase.2 ⟨fun h' => hmG (h' ▸ hx), hG hx⟩)
        obtain ⟨F', h1, h2⟩ := ih (r F) (hn ▸ hlt) F rfl hF hGF
        exact ⟨F', h1, .head ⟨hF, hGF, hlt, m, hm, hmG, hs⟩ h2⟩
  have hstop : ∀ {G M F F' : Finset V}, LocMin K r G M → ¬ D G M F := fun {G M F F'} hL ⟨h1, h2, h3, m, h4, h5, h6⟩ => absurd (hL.2.2 m h4 h5 F h1 h6) (not_le.2 h3)
  have hU : ∀ (n : ℕ) M, r M = n → M ∈ facets K → G ⊆ M → ∀ F F', LocMin K r G F → LocMin K r G F' → Relation.ReflTransGen (D G) M F → Relation.ReflTransGen (D G) M F' → F = F' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M hn hM hG F F' hF hF' h1 h2
      rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨M1, d1, h1'⟩
      · rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨M2, d2, -⟩
        · rfl
        · exact absurd d2 (hstop (F' := F') hF)
      rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨M2, d2, h2'⟩
      · exact absurd d1 (hstop (F' := F) hF')
      obtain ⟨a1, a2, a3, m, a4, a5, a6⟩ := d1
      obtain ⟨b1, b2, b3, m', b4, b5, b6⟩ := d2
      have n1 : M1 ≠ M := by rintro rfl; exact lt_irrefl _ a3
      have n2 : M2 ≠ M := by rintro rfl; exact lt_irrefl _ b3
      by_cases hmm : m = m'
      · subst hmm
        obtain rfl := hT M hM m a4 M1 a1 M2 b1 n1 n2 a6 b6
        exact ih _ (hn ▸ a3) M1 rfl a1 a2 F F' hF hF' h1' h2'
      have hGG : G ⊆ (M.erase m).erase m' := fun x hx => Finset.mem_erase.2 ⟨fun h' => b5 (h' ▸ hx), Finset.mem_erase.2 ⟨fun h' => a5 (h' ▸ hx), hG hx⟩⟩
      obtain ⟨p1, hp1, q1⟩ := hdesc ((M.erase m).erase m') _ M1 rfl a1 ((Finset.erase_subset _ _).trans a6)
      obtain ⟨p2, hp2, q2⟩ := hdesc ((M.erase m).erase m') _ M2 rfl b1 (fun x hx => b6 (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩))
      obtain rfl := h M hM m a4 m' b4 hmm p1 p2 hp1 hp2
      obtain ⟨p, hp, q⟩ := hdesc G _ p1 rfl hp1.1 (hGG.trans hp1.2.1)
      exact (ih _ (hn ▸ a3) M1 rfl a1 a2 F p hF hp h1' ((hD hGG q1).trans q)).trans (ih _ (hn ▸ b3) M2 rfl b1 b2 F' p hF' hp h2' ((hD hGG q2).trans q)).symm
  have hP : ∀ F, LocMin K r G F → Relation.ReflTransGen (D G) M' F → F = M' := fun F hF h1 => hU _ M' rfl hM'.1 hM'.2.1 F M' hF hM' h1 .refl
  suffices H : ∀ N, Relation.ReflTransGen (fun d e : Finset V => d ∈ facets K ∧ e ∈ facets K ∧ G ⊆ d ∧ G ⊆ e ∧ (d ∩ e).card + 1 = d.card ∧ e.card = d.card) N M' →
      ∀ F, LocMin K r G F → Relation.ReflTransGen (D G) N F → F = M' from H M (hC G M hM.1 M' hM'.1 hM.2.1 hM'.2.1) M hM .refl
  intro N hN
  induction hN using Relation.ReflTransGen.head_induction_on with
  | refl => exact hP
  | @head d e hde _ ih =>
    intro F hF h1
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hde
    obtain ⟨m, a1, a2, a3⟩ := erase_of_card h6
    obtain ⟨m', b1, b2, b3⟩ := erase_of_card (d := e) (e := d) (by rw [Finset.inter_comm]; omega)
    have hne : d ≠ e := fun h' => a2 (h' ▸ a1)
    rcases lt_trichotomy (r d) (r e) with hlt | heq | hlt
    · exact ih F hF (.head ⟨h2, h4, hlt, m', b1, fun h' => b2 (h4 h'), b3⟩ h1)
    · exact absurd (hr h2 h3 heq) hne
    · obtain ⟨F1, g1, g2⟩ := hdesc G _ e rfl h3 h5
      rw [hU _ d rfl h2 h4 F F1 hF g1 h1 (.head ⟨h3, h5, hlt, m, a1, fun h' => a2 (h5 h'), a3⟩ g2)]
      exact ih F1 g1 g2

end Ord

section Fan

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

/-- a complete fan in a subspace, seen in the subspace -/
theorem top_fan {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) : ∃ ρ' : ι → E, IsCompleteFan (⊤ : Submodule ℝ E) ρ' Φ ∧ ∀ c ∈ Φ, ∀ a ∈ c, (ρ' a : U) = ρ a := by
  classical
  let ρ' : ι → E := fun a => if h : ρ a ∈ E then ⟨ρ a, h⟩ else 0
  have h1 : ∀ c ∈ Φ, ∀ a ∈ c, (ρ' a : U) = ρ a := fun c hc a ha => by show ((if h : ρ a ∈ E then (⟨ρ a, h⟩ : E) else 0 : E) : U) = _; rw [dite_eq_left (hF.2.1 c hc a ha)]
  have h2 : ∀ c ∈ Φ, ∀ x : E, x ∈ coneOf ρ' c ↔ (x : U) ∈ coneOf ρ c := fun c hc x => by
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun a ha => by rw [Submodule.coe_smul, h1 c hc a ha]⟩
    · rintro ⟨l, hl, hx⟩
      exact ⟨l, hl, Subtype.ext (by rw [hx, Submodule.coe_sum]; exact Finset.sum_congr rfl fun a ha => by rw [Submodule.coe_smul, h1 c hc a ha])⟩
  refine ⟨ρ', ⟨hF.1, fun _ _ _ _ => trivial, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩, h1⟩
  · have h3 := hF.2.2.1 c hc
    refine LinearIndependent.of_comp E.subtype ?_
    have : (E.subtype ∘ fun a : c => ρ' (a : ι)) = fun a : c => ρ (a : ι) := funext fun a => h1 c hc a a.2
    rw [this]; exact h3
  · ext x
    rw [Set.mem_inter_iff, h2 c hc, h2 c' hc', h2 _ (hF.1.2 c hc _ Finset.inter_subset_left), ← hF.2.2.2.1 c hc c' hc', Set.mem_inter_iff]
  · obtain ⟨c, hc, hx⟩ := hF.2.2.2.2 x x.2
    exact ⟨c, hc, (h2 c hc x).2 hx⟩

variable [FiniteDimensional ℝ U] {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem fan_conn (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) : Conn Φ := by
  intro G M hM M' hM' hG hG'
  have hMΦ := (Finset.mem_filter.1 hM).1
  have hGΦ := hF.1.2 M hMΦ G hG
  have hm : ∀ F, G ⊆ F → ∑ a ∈ G, (1 : ℝ) • ρ a ∈ coneOf ρ F := fun F hF' => HXT6.coneOf_mono hF' ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
  have hs : ∀ F ∈ facets Φ, ∑ a ∈ G, (1 : ℝ) • ρ a ∈ coneOf ρ F → G ⊆ F := fun F hF' h a ha => CLSTAB.fan_min hF hGΦ (Finset.mem_filter.1 hF').1 (l := fun _ => 1) (fun _ => zero_le_one) h ha one_pos
  refine Relation.ReflTransGen.mono ?_ _ _ (CLSTAB.gallery hF _ hM hM' (hm M hG) (hm M' hG'))
  rintro d e ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, hs d h1 h3, hs e h2 h4, h5, by rw [HXT6.card_facet hF d h1, HXT6.card_facet hF e h2]⟩

theorem fan_neg (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {M M' : Finset ι} (hM : M ∈ facets Φ) (hM' : M' ∈ facets Φ) (hne : M' ≠ M) {m : ι} (hm : m ∈ M) (hs : M.erase m ⊆ M')
    {X : ι → (U →ₗ[ℝ] ℝ)} (h1 : ∀ x, x = ∑ a ∈ M, X a x • ρ a) {m' : ι} (hm' : m' ∈ M') (hmM : m' ∉ M) : X m (ρ m') < 0 := by
  by_contra hc; push Not at hc
  have hMΦ := (Finset.mem_filter.1 hM).1
  have hMΦ' := (Finset.mem_filter.1 hM').1
  let N : ℝ := ∑ a ∈ M, |X a (ρ m')|
  have hN : ∀ a ∈ M, |X a (ρ m')| ≤ N := fun a ha => Finset.single_le_sum (f := fun a => |X a (ρ m')|) (fun _ _ => abs_nonneg _) ha
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let l : ι → ℝ := fun a => X a (ρ m') + if a = m then 0 else N
  let l' : ι → ℝ := fun a => (if a = m' then 1 else 0) + if a ∈ M.erase m then N else 0
  have e1 : ∑ a ∈ M, l a • ρ a = ρ m' + ∑ a ∈ M.erase m, N • ρ a := by
    simp only [l, add_smul, Finset.sum_add_distrib]
    rw [← h1, ← Finset.add_sum_erase M _ hm, ite_eq_left rfl, zero_smul, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_right (Finset.mem_erase.1 ha).1]
  have e2 : ∑ a ∈ M', l' a • ρ a = ρ m' + ∑ a ∈ M.erase m, N • ρ a := by
    simp only [l', add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq', ite_eq_left hm', ← Finset.sum_filter]
    congr 1
    exact Finset.sum_congr (by ext a; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩) fun _ _ => rfl
  have h3 := CLSTAB.fan_min hF hMΦ' hMΦ (l := l') (fun a => by show 0 ≤ (if a = m' then (1 : ℝ) else 0) + if a ∈ M.erase m then N else 0; split_ifs <;> linarith)
    (by rw [e2, ← e1]; exact ⟨l, fun a ha => by
      show 0 ≤ X a (ρ m') + if a = m then 0 else N
      split_ifs with h
      · subst h; linarith
      · have := hN a ha; have := neg_abs_le (X a (ρ m')); linarith, rfl⟩) hm' (by
      show 0 < (if m' = m' then (1 : ℝ) else 0) + if m' ∈ M.erase m then N else 0
      rw [ite_eq_left rfl]; split_ifs <;> linarith)
  exact hmM h3

theorem fan_other (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {M M' : Finset ι} (hM : M ∈ facets Φ) (hM' : M' ∈ facets Φ) (hne : M' ≠ M) {m : ι} (hm : m ∈ M) (hs : M.erase m ⊆ M') :
    m ∉ M' ∧ ∃ m' ∈ M', m' ∉ M ∧ M'.erase m' = M.erase m := by
  have hmM : m ∉ M' := fun h => hne (fac_eq hM hM' fun x hx => by
    by_cases hx' : x = m
    · exact hx' ▸ h
    · exact hs (Finset.mem_erase.2 ⟨hx', hx⟩)).symm
  have hc : M'.card = M.card := by rw [HXT6.card_facet hF _ hM, HXT6.card_facet hF _ hM']
  have h1 : (M' \ M.erase m).card = 1 := by
    rw [Finset.card_sdiff_of_subset hs, Finset.card_erase_of_mem hm, hc]
    have := Finset.card_pos.2 ⟨m, hm⟩; omega
  obtain ⟨m', hm'⟩ := Finset.card_eq_one.1 h1
  have h2 : m' ∈ M' \ M.erase m := hm' ▸ Finset.mem_singleton_self m'
  obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h2
  refine ⟨hmM, m', h3, fun h => h4 (Finset.mem_erase.2 ⟨fun h' => hmM (h' ▸ h3), h⟩), ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hc'
    have : x ∈ M' \ M.erase m := Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase hx, hc'⟩
    rw [hm'] at this; exact (Finset.mem_erase.1 hx).1 (Finset.mem_singleton.1 this)
  · intro hx; exact Finset.mem_erase.2 ⟨fun h' => h4 (h' ▸ hx), hs hx⟩

theorem fan_thin (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) : Thin Φ := by
  intro M hM m hm M1 hM1 M2 hM2 n1 n2 s1 s2
  by_contra hne
  obtain ⟨X, x1, x2⟩ := CLSTAB.coord hF hM
  obtain ⟨Y, y1, y2⟩ := CLSTAB.coord hF hM1
  obtain ⟨a0, m1, a1, a2, a3⟩ := fan_other hF hM hM1 n1 hm s1
  obtain ⟨b0, m2, b1, b2, b3⟩ := fan_other hF hM hM2 n2 hm s2
  have h12 : m2 ∉ M1 := fun h => hne (fac_eq hM2 hM1 fun x hx => by
    by_cases hx' : x = m2
    · exact hx' ▸ h
    · exact s1 (b3 ▸ Finset.mem_erase.2 ⟨hx', hx⟩)).symm
  have c1 := fan_neg hF hM hM2 n2 hm s2 x1 b1 b2
  have c2 := fan_neg hF hM1 hM n1.symm a1 (a3 ▸ Finset.erase_subset _ _) y1 hm a0
  have c3 := fan_neg hF hM1 hM2 (Ne.symm hne) a1 (a3 ▸ s2) y1 b1 h12
  have h3 : Y m1 (ρ m2) = X m (ρ m2) * Y m1 (ρ m) := by
    conv_lhs => rw [x1 (ρ m2), map_sum]
    rw [Finset.sum_eq_single m]
    · rw [map_smul, smul_eq_mul]
    · intro a ha hne'
      have ha1 : a ∈ M1.erase m1 := a3 ▸ Finset.mem_erase.2 ⟨hne', ha⟩
      have := y2 (fun b => if b = a then 1 else 0) m1 a1
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_of_mem_erase ha1)] at this
      rw [map_smul, this, ite_eq_right (Ne.symm (Finset.mem_erase.1 ha1).1), smul_zero]
    · intro h; exact absurd hm h
  have := mul_pos_of_neg_of_neg c1 c2
  linarith

theorem fan_closed (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) : Closed Φ := by
  intro M hM m hm
  have hMΦ := (Finset.mem_filter.1 hM).1
  obtain ⟨X, x1, x2⟩ := CLSTAB.coord hF hM
  obtain ⟨d, hd, hv, ε, hε, ht⟩ := CLSTAB.tng_cover hF (∑ a ∈ M.erase m, (1 : ℝ) • ρ a) (-ρ m)
  have hs : M.erase m ⊆ d := fun a ha => CLSTAB.fan_min hF (hF.1.2 M hMΦ _ (Finset.erase_subset m M)) (Finset.mem_filter.1 hd).1 (l := fun _ => 1) (fun _ => zero_le_one) hv ha one_pos
  refine ⟨d, hd, ?_, hs⟩
  rintro rfl
  obtain ⟨l, hl, he⟩ := ht ε hε.le le_rfl
  have h1 := x2 l m hm
  rw [← he, map_add, map_smul, map_neg, map_sum] at h1
  have h2 : ∀ a ∈ d, X m (ρ a) = if a = m then 1 else 0 := fun a ha => by
    have := x2 (fun b => if b = a then 1 else 0) m hm
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left ha] at this
    rw [this]; simp only [eq_comm]
  rw [Finset.sum_eq_zero fun a ha => by rw [map_smul, h2 a (Finset.mem_of_mem_erase ha), ite_eq_right (Finset.mem_erase.1 ha).1, smul_zero], h2 m hm, ite_eq_left rfl, smul_eq_mul] at h1
  have := hl m hm
  linarith

end Fan

end LAMPOLY

-- Part 8

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! First-colour-first shellings of a two-coloured sphere: the abstract form of (7.1). -/

namespace LAMPOLY

open F1

section Fcf

variable {α V : Type*} [LinearOrder α] [LinearOrder V]

/-- the cone `S + H`: the first colour part `S` and the second colour part `H` -/
def Jn (e0 e1 : α ↪ V) (S H : Finset α) : Finset V := S.map e0 ∪ H.map e1

/-- the second colour link of `S`: the sets `F` such that `S + F` is a face -/
def lk1 (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) (S : Finset α) : Finset (Finset α) := K.filter fun F => Jn e0 e1 S F ∈ Φ

/-- the sets `F` of the first colour such that `F + H` is a face -/
def lk0 (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) (H : Finset α) : Finset (Finset α) := K.filter fun F => Jn e0 e1 F H ∈ Φ

/-- a neighbour of `S` is a facet `S'` that contains `ρ` such that `S + H` and `S' + H` are cones for one `H` -/
def CMin (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) (r : Finset α → ℕ) (ρ S : Finset α) : Prop :=
  S ∈ facets K ∧ ρ ⊆ S ∧ ∀ S' ∈ facets K, ρ ⊆ S' → ∀ H ∈ facets K, Jn e0 e1 S H ∈ Φ → Jn e0 e1 S' H ∈ Φ → r S ≤ r S'

/-- on each sheet the order of the facets of `K` is a shelling of the sheet -/
def CondS1 (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) (r : Finset α → ℕ) : Prop := ∀ H ∈ facets K, Shells (lk0 K Φ e0 e1 H) r

/-- on each ridge circle exactly one facet is earlier than its neighbours -/
def CondS2 (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) (r : Finset α → ℕ) : Prop := ∀ S0 ∈ facets K, ∀ a ∈ S0, ∃! S, CMin K Φ e0 e1 r (S0.erase a) S

/-- the order of the cones by `t` is a shelling, and the cones `S + H` come in the order of `S` -/
def IsFCF (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) (r : Finset α → ℕ) (t : Finset V → ℕ) : Prop :=
  Shells Φ t ∧ ∀ S ∈ facets K, ∀ S' ∈ facets K, ∀ H ∈ facets K, ∀ H' ∈ facets K, Jn e0 e1 S H ∈ Φ → Jn e0 e1 S' H' ∈ Φ → r S < r S' → t (Jn e0 e1 S H) < t (Jn e0 e1 S' H')

/-- a sphere `Φ` with vertices of two colours, each colour with the complex `K` -/
structure Row0 (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) : Prop where
  dis : ∀ a b, e0 a ≠ e1 b
  cK : IsComplex K
  cΦ : IsComplex Φ
  fac : ∀ M, M ∈ facets Φ ↔ ∃ S ∈ facets K, ∃ H ∈ facets K, Jn e0 e1 S H ∈ Φ ∧ M = Jn e0 e1 S H
  pure : ∀ S ∈ facets K, ∀ S' ∈ facets K, S.card = S'.card
  ext0 : ∀ S ∈ facets K, ∃ H ∈ facets K, Jn e0 e1 S H ∈ Φ
  thin : Thin Φ
  clos : Closed Φ
  conn : Conn Φ

/-- the facts on the fixed fan of a regular row that the theorem uses; `sd S a H` is the side of `H` on the ridge circle of `S - a` -/
structure Row (K : Finset (Finset α)) (Φ : Finset (Finset V)) (e0 e1 : α ↪ V) (sd : Finset α → α → Finset α → Bool) : Prop extends Row0 K Φ e0 e1 where
  side : ∀ S ∈ facets K, ∀ a ∈ S, ∀ H1 ∈ facets K, ∀ H2 ∈ facets K, Jn e0 e1 S H1 ∈ Φ → Jn e0 e1 S H2 ∈ Φ → sd S a H1 = sd S a H2 → ∀ S1 ∈ facets K, ∀ S2 ∈ facets K, S1 ≠ S → S2 ≠ S →
    S.erase a ⊆ S1 → S.erase a ⊆ S2 → Jn e0 e1 S1 H1 ∈ Φ → Jn e0 e1 S2 H2 ∈ Φ → S1 = S2
  poly : ∀ S ∈ facets K, ∀ ε : α → Bool, ∃ t : Finset α → ℕ, Shells (lk1 K Φ e0 e1 S) t ∧ ∀ H1 ∈ facets K, ∀ H2 ∈ facets K, Jn e0 e1 S H1 ∈ Φ → Jn e0 e1 S H2 ∈ Φ →
    (H1 ∩ H2).card + 1 = H1.card → ∀ a ∈ S, sd S a H1 = ε a → sd S a H2 ≠ ε a → t H1 < t H2

namespace Row0

variable {K : Finset (Finset α)} {Φ : Finset (Finset V)} {e0 e1 : α ↪ V} (R : Row0 K Φ e0 e1)
include R

theorem mem0 {S H : Finset α} {a : α} : e0 a ∈ Jn e0 e1 S H ↔ a ∈ S := by
  unfold Jn
  rw [Finset.mem_union, Finset.mem_map', Finset.mem_map]
  exact ⟨fun h => h.elim id fun ⟨b, _, h'⟩ => absurd h'.symm (R.dis a b), Or.inl⟩

theorem mem1 {S H : Finset α} {b : α} : e1 b ∈ Jn e0 e1 S H ↔ b ∈ H := by
  unfold Jn
  rw [Finset.mem_union, Finset.mem_map', Finset.mem_map]
  exact ⟨fun h => h.elim (fun ⟨a, _, h'⟩ => absurd h' (R.dis a b)) id, Or.inr⟩

theorem cases {S H : Finset α} {v : V} (h : v ∈ Jn e0 e1 S H) : (∃ a ∈ S, e0 a = v) ∨ ∃ b ∈ H, e1 b = v := by
  rcases Finset.mem_union.1 h with h | h
  · exact Or.inl (Finset.mem_map.1 h)
  · exact Or.inr (Finset.mem_map.1 h)

theorem sub {S H S' H' : Finset α} : Jn e0 e1 S H ⊆ Jn e0 e1 S' H' ↔ S ⊆ S' ∧ H ⊆ H' :=
  ⟨fun h => ⟨fun _ ha => R.mem0.1 (h (R.mem0.2 ha)), fun _ hb => R.mem1.1 (h (R.mem1.2 hb))⟩, fun ⟨h1, h2⟩ => Finset.union_subset_union (Finset.map_subset_map.2 h1) (Finset.map_subset_map.2 h2)⟩

theorem inj {S H S' H' : Finset α} (h : Jn e0 e1 S H = Jn e0 e1 S' H') : S = S' ∧ H = H' := by
  have h1 := R.sub.1 h.le
  have h2 := R.sub.1 h.ge
  exact ⟨h1.1.antisymm h2.1, h1.2.antisymm h2.2⟩

theorem er0 {S H : Finset α} {a : α} : (Jn e0 e1 S H).erase (e0 a) = Jn e0 e1 (S.erase a) H := by
  ext v
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    rcases R.cases h2 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact R.mem0.2 (Finset.mem_erase.2 ⟨fun h => h1 (h ▸ rfl), hx⟩)
    · exact R.mem1.2 hx
  · intro h
    rcases R.cases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨fun h' => (Finset.mem_erase.1 hx).1 (e0.injective h'), R.mem0.2 (Finset.mem_of_mem_erase hx)⟩
    · exact ⟨fun h' => R.dis _ _ h'.symm, R.mem1.2 hx⟩

theorem er1 {S H : Finset α} {b : α} : (Jn e0 e1 S H).erase (e1 b) = Jn e0 e1 S (H.erase b) := by
  ext v
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    rcases R.cases h2 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact R.mem0.2 hx
    · exact R.mem1.2 (Finset.mem_erase.2 ⟨fun h => h1 (h ▸ rfl), hx⟩)
  · intro h
    rcases R.cases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨fun h' => R.dis _ _ h', R.mem0.2 hx⟩
    · exact ⟨fun h' => (Finset.mem_erase.1 hx).1 (e1.injective h'), R.mem1.2 (Finset.mem_of_mem_erase hx)⟩

theorem facJ {S H : Finset α} (hS : S ∈ facets K) (hH : H ∈ facets K) (h : Jn e0 e1 S H ∈ Φ) : Jn e0 e1 S H ∈ facets Φ := (R.fac _).2 ⟨S, hS, H, hH, h, rfl⟩

/-- a facet over `F + H`, `H` a facet -/
theorem nb0 {F H : Finset α} (hH : H ∈ facets K) {M : Finset V} (hM : M ∈ facets Φ) (h : Jn e0 e1 F H ⊆ M) : ∃ S ∈ facets K, Jn e0 e1 S H ∈ Φ ∧ M = Jn e0 e1 S H ∧ F ⊆ S := by
  obtain ⟨S, hS, H', hH', h1, rfl⟩ := (R.fac M).1 hM
  obtain ⟨h2, h3⟩ := R.sub.1 h
  obtain rfl := fac_eq hH hH' h3
  exact ⟨S, hS, h1, rfl, h2⟩

theorem nb1 {S F : Finset α} (hS : S ∈ facets K) {M : Finset V} (hM : M ∈ facets Φ) (h : Jn e0 e1 S F ⊆ M) : ∃ H ∈ facets K, Jn e0 e1 S H ∈ Φ ∧ M = Jn e0 e1 S H ∧ F ⊆ H := by
  obtain ⟨S', hS', H, hH, h1, rfl⟩ := (R.fac M).1 hM
  obtain ⟨h2, h3⟩ := R.sub.1 h
  obtain rfl := fac_eq hS hS' h2
  exact ⟨H, hH, h1, rfl, h3⟩

theorem facets0 {H : Finset α} (hH : H ∈ facets K) {S : Finset α} : S ∈ facets (lk0 K Φ e0 e1 H) ↔ S ∈ facets K ∧ Jn e0 e1 S H ∈ Φ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨M, hM, hs⟩ := HXT6.exists_facet_superset h4
    obtain ⟨S', hS', h5, rfl, h6⟩ := R.nb0 hH hM hs
    rw [h2 S' (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hS').1, h5⟩) h6]; exact ⟨hS', h5⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩, fun T hT => (Finset.mem_filter.1 h1).2 T (Finset.mem_filter.1 hT).1⟩

theorem facets1 {S : Finset α} (hS : S ∈ facets K) {H : Finset α} : H ∈ facets (lk1 K Φ e0 e1 S) ↔ H ∈ facets K ∧ Jn e0 e1 S H ∈ Φ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨M, hM, hs⟩ := HXT6.exists_facet_superset h4
    obtain ⟨S', hS', h5, rfl, h6⟩ := R.nb1 hS hM hs
    rw [h2 S' (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hS').1, h5⟩) h6]; exact ⟨hS', h5⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩, fun T hT => (Finset.mem_filter.1 h1).2 T (Finset.mem_filter.1 hT).1⟩

end Row0

namespace Row

variable {K : Finset (Finset α)} {Φ : Finset (Finset V)} {e0 e1 : α ↪ V} {sd : Finset α → α → Finset α → Bool} (R : Row K Φ e0 e1 sd)
variable {r : Finset α → ℕ} (hr : Set.InjOn r (facets K))
include R hr

/-- the first cone of the block of `S` is a local minimum in the star of a first colour face if `S` is one in `K` -/
theorem first {t : Finset V → ℕ} (ht : IsFCF K Φ e0 e1 r t) {G S : Finset α} (hS : S ∈ facets K) (hG : G ⊆ S)
    (h : ∀ a ∈ S, a ∉ G → ∀ S' ∈ facets K, S.erase a ⊆ S' → ∀ H ∈ facets K, Jn e0 e1 S H ∈ Φ → Jn e0 e1 S' H ∈ Φ → r S ≤ r S') :
    ∃ H ∈ facets K, LocMin Φ t (Jn e0 e1 G ∅) (Jn e0 e1 S H) := by
  obtain ⟨H0, hH0, h0⟩ := R.ext0 S hS
  obtain ⟨H, hH, hmin⟩ := Finset.exists_min_image ((facets K).filter fun H => Jn e0 e1 S H ∈ Φ) (fun H => t (Jn e0 e1 S H)) ⟨H0, Finset.mem_filter.2 ⟨hH0, h0⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hH
  refine ⟨H, h1, R.facJ hS h1 h2, R.sub.2 ⟨hG, Finset.empty_subset _⟩, fun m hm hmG M hM hs => ?_⟩
  rcases R.cases hm with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [R.er0] at hs
    obtain ⟨S', hS', h3, rfl, h4⟩ := R.nb0 h1 hM hs
    have h5 := h a ha (fun h' => hmG (R.mem0.2 h')) S' hS' h4 H h1 h2 h3
    rcases eq_or_lt_of_le h5 with h6 | h6
    · rw [hr hS hS' h6]
    · exact (ht.2 S hS S' hS' H h1 H h1 h2 h3 h6).le
  · rw [R.er1] at hs
    obtain ⟨H', hH', h3, rfl, -⟩ := R.nb1 hS hM hs
    exact hmin H' (Finset.mem_filter.2 ⟨hH', h3⟩)

theorem fcf_mp {t : Finset V → ℕ} (ht : IsFCF K Φ e0 e1 r t) : CondS1 K Φ e0 e1 r ∧ CondS2 K Φ e0 e1 r := by
  have hu := (shells_iff ht.1.1).1 ht.1
  constructor
  · intro H hH
    have hi : Set.InjOn r (facets (lk0 K Φ e0 e1 H)) := fun S hS S' hS' h => hr ((R.facets0 hH).1 hS).1 ((R.facets0 hH).1 hS').1 h
    refine (shells_iff hi).2 fun G S S' h1 h2 => ?_
    have key : ∀ S, LocMin (lk0 K Φ e0 e1 H) r G S → LocMin Φ t (Jn e0 e1 G H) (Jn e0 e1 S H) := by
      rintro S ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := (R.facets0 hH).1 h1
      refine ⟨R.facJ h4 hH h5, R.sub.2 ⟨h2, Finset.Subset.refl _⟩, fun m hm hmG M hM hs => ?_⟩
      rcases R.cases hm with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [R.er0] at hs
        obtain ⟨S', hS', h6, rfl, h7⟩ := R.nb0 hH hM hs
        rcases eq_or_lt_of_le (h3 a ha (fun h' => hmG (R.mem0.2 h')) S' ((R.facets0 hH).2 ⟨hS', h6⟩) h7) with h8 | h8
        · rw [hr h4 hS' h8]
        · exact (ht.2 S h4 S' hS' H hH H hH h5 h6 h8).le
      · exact absurd (R.mem1.2 hb) hmG
    exact (R.inj (hu _ _ _ (key S h1) (key S' h2))).1
  · intro S0 hS0 a ha
    obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image ((facets K).filter fun S => S0.erase a ⊆ S) r ⟨S0, Finset.mem_filter.2 ⟨hS0, Finset.erase_subset _ _⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
    refine ⟨S, ⟨h1, h2, fun S' hS' h3 _ _ _ _ => hmin S' (Finset.mem_filter.2 ⟨hS', h3⟩)⟩, fun S' hS' => ?_⟩
    have key : ∀ S, CMin K Φ e0 e1 r (S0.erase a) S → ∃ H ∈ facets K, LocMin Φ t (Jn e0 e1 (S0.erase a) ∅) (Jn e0 e1 S H) := fun S ⟨h3, h4, h5⟩ =>
      R.first hr ht h3 h4 fun x hx hxG S' hS' hs H hH h6 h7 => h5 S' hS' (fun y hy => hs (Finset.mem_erase.2 ⟨fun h' => hxG (h' ▸ hy), h4 hy⟩)) H hH h6 h7
    obtain ⟨H1, -, k1⟩ := key S ⟨h1, h2, fun S' hS' h3 _ _ _ _ => hmin S' (Finset.mem_filter.2 ⟨hS', h3⟩)⟩
    obtain ⟨H2, -, k2⟩ := key S' hS'
    exact (R.inj (hu _ _ _ k2 k1)).1

/-- a first-colour-first shelling over `r` gives the shelling of `K` by `r` -/
theorem fcf_shells {t : Finset V → ℕ} (ht : IsFCF K Φ e0 e1 r t) : Shells K r := by
  have hu := (shells_iff ht.1.1).1 ht.1
  refine (shells_iff hr).2 fun G S S' h1 h2 => ?_
  obtain ⟨H1, -, k1⟩ := R.first hr ht h1.1 h1.2.1 fun a ha hG S' hS' hs _ _ _ _ => h1.2.2 a ha hG S' hS' hs
  obtain ⟨H2, -, k2⟩ := R.first hr ht h2.1 h2.2.1 fun a ha hG S' hS' hs _ _ _ _ => h2.2.2 a ha hG S' hS' hs
  exact (R.inj (hu _ _ _ k1 k2)).1

theorem fcf_mpr (h1 : CondS1 K Φ e0 e1 r) (h2 : CondS2 K Φ e0 e1 r) : ∃ t, IsFCF K Φ e0 e1 r t := by
  classical
  -- the side of the smaller neighbour
  let ε : Finset α → α → Bool := fun S a => decide (∃ H ∈ facets K, ∃ X ∈ facets K, Jn e0 e1 S H ∈ Φ ∧ Jn e0 e1 X H ∈ Φ ∧ X ≠ S ∧ S.erase a ⊆ X ∧ r X < r S ∧ sd S a H = true)
  have hex : ∀ S, ∃ t : Finset α → ℕ, S ∈ facets K → Shells (lk1 K Φ e0 e1 S) t ∧ ∀ H1 ∈ facets K, ∀ H2 ∈ facets K, Jn e0 e1 S H1 ∈ Φ → Jn e0 e1 S H2 ∈ Φ →
      (H1 ∩ H2).card + 1 = H1.card → ∀ a ∈ S, sd S a H1 = ε S a → sd S a H2 ≠ ε S a → t H1 < t H2 := fun S => by
    by_cases hS : S ∈ facets K
    · obtain ⟨t, ht⟩ := R.poly S hS (ε S); exact ⟨t, fun _ => ht⟩
    · exact ⟨fun _ => 0, fun h => absurd h hS⟩
  choose rr hrr using hex
  let p0 : Finset V → Finset α := fun M => M.preimage e0 e0.injective.injOn
  let p1 : Finset V → Finset α := fun M => M.preimage e1 e1.injective.injOn
  have hp0 : ∀ S H, p0 (Jn e0 e1 S H) = S := fun S H => by ext a; rw [Finset.mem_preimage]; exact R.mem0
  have hp1 : ∀ S H, p1 (Jn e0 e1 S H) = H := fun S H => by ext a; rw [Finset.mem_preimage]; exact R.mem1
  let T : Finset V → ℕ ×ₗ ℕ := fun M => toLex (r (p0 M), rr (p0 M) (p1 M))
  have hTJ : ∀ S H, T (Jn e0 e1 S H) = toLex (r S, rr S H) := fun S H => by show toLex _ = _; rw [hp0, hp1]
  have hrri : ∀ S ∈ facets K, ∀ H ∈ facets K, ∀ H' ∈ facets K, Jn e0 e1 S H ∈ Φ → Jn e0 e1 S H' ∈ Φ → rr S H = rr S H' → H = H' := fun S hS H hH H' hH' k1 k2 h =>
    (hrr S hS).1.1 ((R.facets1 hS).2 ⟨hH, k1⟩) ((R.facets1 hS).2 ⟨hH', k2⟩) h
  have hTi : Set.InjOn T (facets Φ) := by
    intro M hM M' hM' h
    obtain ⟨S, hS, H, hH, k1, rfl⟩ := (R.fac M).1 hM
    obtain ⟨S', hS', H', hH', k2, rfl⟩ := (R.fac M').1 hM'
    rw [hTJ, hTJ] at h
    have h3 : (r S, rr S H) = (r S', rr S' H') := h
    obtain rfl := hr hS hS' (congrArg Prod.fst h3)
    rw [hrri S hS H hH H' hH' k1 k2 (congrArg Prod.snd h3)]
  obtain ⟨t, htT, hti, -⟩ := toNat hTi
  have f1 : ∀ S ∈ facets K, ∀ S' ∈ facets K, ∀ H ∈ facets K, ∀ H' ∈ facets K, Jn e0 e1 S H ∈ Φ → Jn e0 e1 S' H' ∈ Φ → r S < r S' → t (Jn e0 e1 S H) < t (Jn e0 e1 S' H') :=
    fun S hS S' hS' H hH H' hH' k1 k2 h => htT _ (R.facJ hS hH k1) _ (R.facJ hS' hH' k2) (by rw [hTJ, hTJ, Prod.Lex.toLex_lt_toLex]; exact Or.inl h)
  have f2 : ∀ S ∈ facets K, ∀ H ∈ facets K, ∀ H' ∈ facets K, Jn e0 e1 S H ∈ Φ → Jn e0 e1 S H' ∈ Φ → rr S H < rr S H' → t (Jn e0 e1 S H) < t (Jn e0 e1 S H') :=
    fun S hS H hH H' hH' k1 k2 h => htT _ (R.facJ hS hH k1) _ (R.facJ hS hH' k2) (by rw [hTJ, hTJ, Prod.Lex.toLex_lt_toLex]; exact Or.inr ⟨rfl, h⟩)
  refine ⟨t, (shells_iff hti).2 (local_min R.thin R.conn t ?_ hti), f1⟩
  -- two first colour atoms missing
  have c00 : ∀ F, ∀ H ∈ facets K, ∀ M1 M2, LocMin Φ t (Jn e0 e1 F H) M1 → LocMin Φ t (Jn e0 e1 F H) M2 → M1 = M2 := by
    intro F H hH M1 M2 k1 k2
    have key : ∀ M, LocMin Φ t (Jn e0 e1 F H) M → ∃ S, M = Jn e0 e1 S H ∧ LocMin (lk0 K Φ e0 e1 H) r F S := by
      rintro M ⟨a1, a2, a3⟩
      obtain ⟨S, hS, b1, rfl, b2⟩ := R.nb0 hH a1 a2
      refine ⟨S, rfl, (R.facets0 hH).2 ⟨hS, b1⟩, b2, fun a ha haF S' hS' hs => ?_⟩
      obtain ⟨b3, b4⟩ := (R.facets0 hH).1 hS'
      by_contra hc
      exact absurd (a3 (e0 a) (R.mem0.2 ha) (fun h => haF (R.mem0.1 h)) _ (R.facJ b3 hH b4) (by rw [R.er0]; exact R.sub.2 ⟨hs, Finset.Subset.refl _⟩)) (not_le.2 (f1 S' b3 S hS H hH H hH b4 b1 (not_le.1 hc)))
    obtain ⟨S, rfl, l1⟩ := key M1 k1
    obtain ⟨S', rfl, l2⟩ := key M2 k2
    rw [(shells_iff (h1 H hH).1).1 (h1 H hH) F S S' l1 l2]
  -- two second colour atoms missing
  have c11 : ∀ F, ∀ S ∈ facets K, ∀ M1 M2, LocMin Φ t (Jn e0 e1 S F) M1 → LocMin Φ t (Jn e0 e1 S F) M2 → M1 = M2 := by
    intro F S hS M1 M2 k1 k2
    have key : ∀ M, LocMin Φ t (Jn e0 e1 S F) M → ∃ H, M = Jn e0 e1 S H ∧ LocMin (lk1 K Φ e0 e1 S) (rr S) F H := by
      rintro M ⟨a1, a2, a3⟩
      obtain ⟨H, hH, b1, rfl, b2⟩ := R.nb1 hS a1 a2
      refine ⟨H, rfl, (R.facets1 hS).2 ⟨hH, b1⟩, b2, fun a ha haF H' hH' hs => ?_⟩
      obtain ⟨b3, b4⟩ := (R.facets1 hS).1 hH'
      by_contra hc
      exact absurd (a3 (e1 a) (R.mem1.2 ha) (fun h => haF (R.mem1.1 h)) _ (R.facJ hS b3 b4) (by rw [R.er1]; exact R.sub.2 ⟨Finset.Subset.refl _, hs⟩)) (not_le.2 (f2 S hS H' b3 H hH b4 b1 (not_le.1 hc)))
    obtain ⟨H, rfl, l1⟩ := key M1 k1
    obtain ⟨H', rfl, l2⟩ := key M2 k2
    rw [(shells_iff (hrr S hS).1.1).1 (hrr S hS).1 F H H' l1 l2]
  -- one atom of each colour missing
  have hcl : ∀ (F S : Finset α), F ⊆ S → F.card + 1 = S.card → ∃ a ∈ S, S.erase a = F := fun F S hs hc => by
    have h3 : (S \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hs]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h3
    have h4 : a ∈ S \ F := ha ▸ Finset.mem_singleton_self a
    refine ⟨a, (Finset.mem_sdiff.1 h4).1, (Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨by rintro rfl; exact (Finset.mem_sdiff.1 h4).2 hx, hs hx⟩) ?_).symm⟩
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.1 h4).1]; omega
  have cmix : ∀ S0 ∈ facets K, ∀ a0 ∈ S0, ∀ H0 ∈ facets K, ∀ b0 ∈ H0, ∀ M1 M2, LocMin Φ t (Jn e0 e1 (S0.erase a0) (H0.erase b0)) M1 → LocMin Φ t (Jn e0 e1 (S0.erase a0) (H0.erase b0)) M2 → M1 = M2 := by
    intro S0 hS0 a0 ha0 H0 hH0 b0 hb0
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = S0.erase a0 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = H0.erase b0 := ⟨_, rfl⟩
    rw [← hρ, ← hB]
    have cρ : ∀ S ∈ facets K, ρ.card + 1 = S.card := fun S hS => by rw [hρ, Finset.card_erase_add_one ha0]; exact R.pure _ hS0 _ hS
    have cB : ∀ S ∈ facets K, B.card + 1 = S.card := fun S hS => by rw [hB, Finset.card_erase_add_one hb0]; exact R.pure _ hH0 _ hS
    -- the four cones at a local minimum
    have key : ∀ M, LocMin Φ t (Jn e0 e1 ρ B) M → ∃ S1 H1 S1' H1' S1'' a1, M = Jn e0 e1 S1 H1 ∧ S1 ∈ facets K ∧ H1 ∈ facets K ∧ S1' ∈ facets K ∧ H1' ∈ facets K ∧ S1'' ∈ facets K ∧
        a1 ∈ S1 ∧ S1.erase a1 = ρ ∧ B ⊆ H1 ∧ ρ ⊆ S1' ∧ B ⊆ H1' ∧ ρ ⊆ S1'' ∧ S1' ≠ S1 ∧ S1'' ≠ S1 ∧ H1' ≠ H1 ∧
        Jn e0 e1 S1 H1 ∈ Φ ∧ Jn e0 e1 S1' H1 ∈ Φ ∧ Jn e0 e1 S1 H1' ∈ Φ ∧ Jn e0 e1 S1'' H1' ∈ Φ ∧ r S1 < r S1' ∧ r S1 < r S1'' ∧ rr S1 H1 < rr S1 H1' := by
      rintro M ⟨m1, m2, m3⟩
      obtain ⟨S1, hS1, H1, hH1, j1, rfl⟩ := (R.fac M).1 m1
      obtain ⟨s1, s2⟩ := R.sub.1 m2
      obtain ⟨a1, ha1, ea1⟩ := hcl ρ S1 s1 (cρ S1 hS1)
      obtain ⟨b1, hb1, eb1⟩ := hcl B H1 s2 (cB H1 hH1)
      have haρ : a1 ∉ ρ := fun h => (Finset.mem_erase.1 (ea1 ▸ h : a1 ∈ S1.erase a1)).1 rfl
      have hbB : b1 ∉ B := fun h => (Finset.mem_erase.1 (eb1 ▸ h : b1 ∈ H1.erase b1)).1 rfl
      obtain ⟨M', hM', n1, n2⟩ := R.clos _ m1 (e0 a1) (R.mem0.2 ha1)
      have l1 := m3 (e0 a1) (R.mem0.2 ha1) (fun h => haρ (R.mem0.1 h)) M' hM' n2
      rw [R.er0] at n2
      obtain ⟨S1', hS1', j2, rfl, s3⟩ := R.nb0 hH1 hM' n2
      have d1 : S1' ≠ S1 := fun h => n1 (by rw [h])
      obtain ⟨M'', hM'', n3, n4⟩ := R.clos _ m1 (e1 b1) (R.mem1.2 hb1)
      have l2 := m3 (e1 b1) (R.mem1.2 hb1) (fun h => hbB (R.mem1.1 h)) M'' hM'' n4
      rw [R.er1] at n4
      obtain ⟨H1', hH1', j3, rfl, s4⟩ := R.nb1 hS1 hM'' n4
      have d2 : H1' ≠ H1 := fun h => n3 (by rw [h])
      obtain ⟨M3, hM3, n5, n6⟩ := R.clos _ hM'' (e0 a1) (R.mem0.2 ha1)
      rw [R.er0] at n6
      obtain ⟨S1'', hS1'', j4, rfl, s5⟩ := R.nb0 hH1' hM3 n6
      have d3 : S1'' ≠ S1 := fun h => n5 (by rw [h])
      have o1 : r S1 < r S1' := by
        rcases lt_trichotomy (r S1) (r S1') with h | h | h
        · exact h
        · exact absurd (hr hS1 hS1' h).symm d1
        · exact absurd l1 (not_le.2 (f1 _ hS1' _ hS1 _ hH1 _ hH1 j2 j1 h))
      have o2 : rr S1 H1 < rr S1 H1' := by
        rcases lt_trichotomy (rr S1 H1) (rr S1 H1') with h | h | h
        · exact h
        · exact absurd (hrri _ hS1 _ hH1 _ hH1' j1 j3 h).symm d2
        · exact absurd l2 (not_le.2 (f2 _ hS1 _ hH1' _ hH1 j3 j1 h))
      refine ⟨S1, H1, S1', H1', S1'', a1, rfl, hS1, hH1, hS1', hH1', hS1'', ha1, ea1, s2, ea1 ▸ s3, eb1 ▸ s4, ea1 ▸ s5, d1, d3, d2, j1, j2, j3, j4, o1, ?_, o2⟩
      by_contra hc
      have o3 : r S1'' < r S1 := lt_of_le_of_ne (not_lt.1 hc) fun h => d3 (hr hS1'' hS1 h)
      have hsd : sd S1 a1 H1 ≠ sd S1 a1 H1' := fun h => by
        rw [R.side S1 hS1 a1 ha1 H1 hH1 H1' hH1' j1 j3 h S1' hS1' S1'' hS1'' d1 d3 s3 s5 j2 j4] at o1; exact lt_asymm o1 o3
      have hcap : (H1' ∩ H1).card + 1 = H1'.card := by
        have g1 : B ⊆ H1' ∩ H1 := Finset.subset_inter (eb1 ▸ s4) s2
        have g2 := Finset.card_le_card g1
        have g3 : (H1' ∩ H1).card < H1'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => d2 (fac_eq hH1' hH1 (Finset.inter_eq_left.1 h))⟩)
        have := cB H1' hH1'; omega
      have hε : sd S1 a1 H1' = ε S1 a1 := by
        cases hs' : sd S1 a1 H1' with
        | true => exact (decide_eq_true ⟨H1', hH1', S1'', hS1'', j3, j4, d3, s5, o3, hs'⟩).symm
        | false =>
          refine (decide_eq_false ?_).symm
          rintro ⟨H, hH, X, hX, x1, x2, x3, x4, x5, x6⟩
          have hs1 : sd S1 a1 H1 = true := by cases h' : sd S1 a1 H1 with
            | true => rfl
            | false => exact absurd (h'.trans hs'.symm) hsd
          rw [R.side S1 hS1 a1 ha1 H hH H1 hH1 x1 j1 (x6.trans hs1.symm) X hX S1' hS1' x3 d1 x4 s3 x2 j2] at x5
          exact lt_asymm o1 x5
      exact lt_asymm o2 ((hrr S1 hS1).2 H1' hH1' H1 hH1 j3 j1 hcap a1 ha1 hε fun h => hsd (h.trans hε.symm))
    -- the two facets over `ρ + H`, and over `S + B`
    have two0 : ∀ {S S' X H : Finset α}, S ∈ facets K → S' ∈ facets K → X ∈ facets K → H ∈ facets K → ρ ⊆ S → ρ ⊆ S' → ρ ⊆ X → S' ≠ S → Jn e0 e1 S H ∈ Φ → Jn e0 e1 S' H ∈ Φ → Jn e0 e1 X H ∈ Φ →
        X = S ∨ X = S' := fun {S S' X H} hS hS' hX hH s1 s2 s3 hne j1 j2 j3 => by
      by_contra hc; push Not at hc
      obtain ⟨a, ha, ea⟩ := hcl ρ S s1 (cρ S hS)
      have := R.thin _ (R.facJ hS hH j1) (e0 a) (R.mem0.2 ha) _ (R.facJ hX hH j3) _ (R.facJ hS' hH j2) (fun h => hc.1 (R.inj h).1) (fun h => hne (R.inj h).1)
        (by rw [R.er0, ea]; exact R.sub.2 ⟨s3, Finset.Subset.refl _⟩) (by rw [R.er0, ea]; exact R.sub.2 ⟨s2, Finset.Subset.refl _⟩)
      exact hc.2 (R.inj this).1
    have two1 : ∀ {S S' X H : Finset α}, S ∈ facets K → S' ∈ facets K → X ∈ facets K → H ∈ facets K → B ⊆ S → B ⊆ S' → B ⊆ X → S' ≠ S → Jn e0 e1 H S ∈ Φ → Jn e0 e1 H S' ∈ Φ → Jn e0 e1 H X ∈ Φ →
        X = S ∨ X = S' := fun {S S' X H} hS hS' hX hH s1 s2 s3 hne j1 j2 j3 => by
      by_contra hc; push Not at hc
      obtain ⟨a, ha, ea⟩ := hcl B S s1 (cB S hS)
      have := R.thin _ (R.facJ hH hS j1) (e1 a) (R.mem1.2 ha) _ (R.facJ hH hX j3) _ (R.facJ hH hS' j2) (fun h => hc.1 (R.inj h).2) (fun h => hne (R.inj h).2)
        (by rw [R.er1, ea]; exact R.sub.2 ⟨Finset.Subset.refl _, s3⟩) (by rw [R.er1, ea]; exact R.sub.2 ⟨Finset.Subset.refl _, s2⟩)
      exact hc.2 (R.inj this).2
    -- a cone of the block of `S` at the wall `B` that is not the smaller one is no local minimum
    have no1 : ∀ {S H H' : Finset α}, S ∈ facets K → H ∈ facets K → H' ∈ facets K → B ⊆ H → B ⊆ H' → Jn e0 e1 S H ∈ Φ → Jn e0 e1 S H' ∈ Φ → rr S H < rr S H' → ¬ LocMin Φ t (Jn e0 e1 ρ B) (Jn e0 e1 S H') :=
      fun {S H H'} hS hH hH' s1 s2 j1 j2 hlt hL => by
        obtain ⟨b, hb, eb⟩ := hcl B H' s2 (cB H' hH')
        exact absurd (hL.2.2 (e1 b) (R.mem1.2 hb) (fun h => (Finset.mem_erase.1 (eb ▸ R.mem1.1 h : b ∈ H'.erase b)).1 rfl) _ (R.facJ hS hH j1) (by rw [R.er1, eb]; exact R.sub.2 ⟨Finset.Subset.refl _, s1⟩))
          (not_le.2 (f2 _ hS _ hH _ hH' j1 j2 hlt))
    have no0 : ∀ {S S' H : Finset α}, S ∈ facets K → S' ∈ facets K → H ∈ facets K → ρ ⊆ S → ρ ⊆ S' → Jn e0 e1 S H ∈ Φ → Jn e0 e1 S' H ∈ Φ → r S < r S' → ¬ LocMin Φ t (Jn e0 e1 ρ B) (Jn e0 e1 S' H) :=
      fun {S S' H} hS hS' hH s1 s2 j1 j2 hlt hL => by
        obtain ⟨b, hb, eb⟩ := hcl ρ S' s2 (cρ S' hS')
        exact absurd (hL.2.2 (e0 b) (R.mem0.2 hb) (fun h => (Finset.mem_erase.1 (eb ▸ R.mem0.1 h : b ∈ S'.erase b)).1 rfl) _ (R.facJ hS hH j1) (by rw [R.er0, eb]; exact R.sub.2 ⟨s1, Finset.Subset.refl _⟩))
          (not_le.2 (f1 _ hS _ hS' _ hH _ hH j1 j2 hlt))
    -- the square
    have sq : ∀ S1 H1 S1' H1', S1 ∈ facets K → H1 ∈ facets K → S1' ∈ facets K → H1' ∈ facets K → ρ ⊆ S1 → B ⊆ H1 → ρ ⊆ S1' → B ⊆ H1' → S1' ≠ S1 → H1' ≠ H1 →
        Jn e0 e1 S1 H1 ∈ Φ → Jn e0 e1 S1' H1 ∈ Φ → Jn e0 e1 S1 H1' ∈ Φ → Jn e0 e1 S1' H1' ∈ Φ → r S1 < r S1' → rr S1 H1 < rr S1 H1' →
        ∀ M2, LocMin Φ t (Jn e0 e1 ρ B) M2 → Jn e0 e1 S1 H1 = M2 := by
      intro S1 H1 S1' H1' hS1 hH1 hS1' hH1' s1 s2 s3 s4 d1 d2 j1 j2 j3 j4 o1 o2 M2 hM2
      have hall : ∀ X Y, (X = S1 ∨ X = S1') → (Y = H1 ∨ Y = H1') → X ∈ facets K ∧ Y ∈ facets K ∧ Jn e0 e1 X Y ∈ Φ ∧ ρ ⊆ X ∧ B ⊆ Y := by
        rintro X Y (rfl | rfl) (rfl | rfl)
        exacts [⟨hS1, hH1, j1, s1, s2⟩, ⟨hS1, hH1', j3, s1, s4⟩, ⟨hS1', hH1, j2, s3, s2⟩, ⟨hS1', hH1', j4, s3, s4⟩]
      have hsq : ∃ X Y, (X = S1 ∨ X = S1') ∧ (Y = H1 ∨ Y = H1') ∧ M2 = Jn e0 e1 X Y := by
        have hp := R.conn (Jn e0 e1 ρ B) _ (R.facJ hS1 hH1 j1) M2 hM2.1 (R.sub.2 ⟨s1, s2⟩) hM2.2.1
        clear hM2
        induction hp with
        | refl => exact ⟨S1, H1, Or.inl rfl, Or.inl rfl, rfl⟩
        | @tail d e _ hde ih =>
          obtain ⟨X, Y, hX, hY, rfl⟩ := ih
          obtain ⟨g1, g2, g3, g4, g5, -⟩ := hde
          obtain ⟨x1, x2, x3, x4, x5⟩ := hall X Y hX hY
          obtain ⟨m, hm, hme, hs⟩ := erase_of_card g5
          rcases R.cases hm with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
          · rw [R.er0] at hs
            obtain ⟨X', hX', y1, rfl, y2⟩ := R.nb0 x2 g2 hs
            have y3 := (R.sub.1 g4).1
            have z1 := hall S1 Y (Or.inl rfl) hY
            have z2 := hall S1' Y (Or.inr rfl) hY
            exact ⟨X', Y, two0 hS1 hS1' hX' x2 s1 s3 y3 d1 z1.2.2.1 z2.2.2.1 y1, hY, rfl⟩
          · rw [R.er1] at hs
            obtain ⟨Y', hY', y1, rfl, y2⟩ := R.nb1 x1 g2 hs
            have y3 := (R.sub.1 g4).2
            have z1 := hall X H1 hX (Or.inl rfl)
            have z2 := hall X H1' hX (Or.inr rfl)
            exact ⟨X, Y', hX, two1 hH1 hH1' hY' x1 s2 s4 y3 d2 z1.2.2.1 z2.2.2.1 y1, rfl⟩
      obtain ⟨X, Y, hX, hY, rfl⟩ := hsq
      rcases hX with rfl | rfl
      · rcases hY with rfl | rfl
        · rfl
        · exact absurd hM2 (no1 hS1 hH1 hH1' s2 s4 j1 j3 o2)
      · have z1 := hall S1 Y (Or.inl rfl) hY
        have z2 := hall X Y (Or.inr rfl) hY
        exact absurd hM2 (no0 hS1 hS1' z1.2.1 s1 s3 z1.2.2.1 z2.2.2.1 o1)
    intro M1 M2 hM1 hM2
    obtain ⟨S1, H1, S1', H1', S1'', a1, rfl, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21⟩ := key M1 hM1
    obtain ⟨S2, H2, S2', H2', S2'', a2, rfl, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21⟩ := key M2 hM2
    have pρ : ρ ⊆ S1 := p7 ▸ Finset.erase_subset _ _
    have qρ : ρ ⊆ S2 := q7 ▸ Finset.erase_subset _ _
    by_cases hs1 : sd S1 a1 H1 = sd S1 a1 H1'
    · obtain rfl := R.side S1 p1 a1 p6 H1 p2 H1' p4 p15 p17 hs1 S1' p3 S1'' p5 p12 p13 (p7 ▸ p9) (p7 ▸ p11) p16 p18
      exact sq S1 H1 S1' H1' p1 p2 p3 p4 pρ p8 p9 p10 p12 p14 p15 p16 p17 p18 p19 p21 _ hM2
    by_cases hs2 : sd S2 a2 H2 = sd S2 a2 H2'
    · obtain rfl := R.side S2 q1 a2 q6 H2 q2 H2' q4 q15 q17 hs2 S2' q3 S2'' q5 q12 q13 (q7 ▸ q9) (q7 ▸ q11) q16 q18
      exact (sq S2 H2 S2' H2' q1 q2 q3 q4 qρ q8 q9 q10 q12 q14 q15 q16 q17 q18 q19 q21 _ hM1).symm
    have cm : ∀ {S H S' H' S'' : Finset α} {a : α}, S ∈ facets K → H ∈ facets K → S' ∈ facets K → H' ∈ facets K → S'' ∈ facets K → a ∈ S → S.erase a = ρ → ρ ⊆ S' → ρ ⊆ S'' → S' ≠ S → S'' ≠ S →
        Jn e0 e1 S H ∈ Φ → Jn e0 e1 S' H ∈ Φ → Jn e0 e1 S H' ∈ Φ → Jn e0 e1 S'' H' ∈ Φ → r S < r S' → r S < r S'' → sd S a H ≠ sd S a H' → CMin K Φ e0 e1 r ρ S := by
      intro S H S' H' S'' a u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
      refine ⟨u1, u7 ▸ Finset.erase_subset _ _, fun X hX hρX Y hY v1 v2 => ?_⟩
      by_cases hXS : X = S
      · rw [hXS]
      have : sd S a Y = sd S a H ∨ sd S a Y = sd S a H' := by revert u18; cases sd S a Y <;> cases sd S a H <;> cases sd S a H' <;> simp
      rcases this with h' | h'
      · rw [R.side S u1 a u6 Y hY H u2 v1 u12 h' X hX S' u3 hXS u10 (u7 ▸ hρX) (u7 ▸ u8) v2 u13]; exact u16.le
      · rw [R.side S u1 a u6 Y hY H' u4 v1 u14 h' X hX S'' u5 hXS u11 (u7 ▸ hρX) (u7 ▸ u9) v2 u15]; exact u17.le
    have g1 := cm p1 p2 p3 p4 p5 p6 p7 p9 p11 p12 p13 p15 p16 p17 p18 p19 p20 hs1
    have g2 := cm q1 q2 q3 q4 q5 q6 q7 q9 q11 q12 q13 q15 q16 q17 q18 q19 q20 hs2
    rw [hρ] at g1 g2
    obtain rfl := (h2 S0 hS0 a0 ha0).unique g1 g2
    rcases two1 p2 p4 q2 p1 p8 p10 q8 p14 p15 p17 q15 with h' | h'
    · rw [h']
    · rw [h'] at hM2; exact absurd hM2 (no1 p1 p2 p4 p8 p10 p15 p17 p21)
  intro M hM m hm m' hm' hmm
  obtain ⟨S, hS, H, hH, j, rfl⟩ := (R.fac M).1 hM
  rcases R.cases hm with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases R.cases hm' with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [R.er0, R.er0]; exact c00 _ H hH
  · rw [R.er0, R.er1]; exact cmix S hS a ha H hH b hb
  · rw [R.er1, R.er0]; exact cmix S hS b hb H hH a ha
  · rw [R.er1, R.er1]; exact c11 _ S hS

theorem fcf_iff : (CondS1 K Φ e0 e1 r ∧ CondS2 K Φ e0 e1 r) ↔ ∃ t, IsFCF K Φ e0 e1 r t := ⟨fun h => R.fcf_mpr hr h.1 h.2, fun ⟨_, ht⟩ => R.fcf_mp hr ht⟩

end Row

end Fcf

end LAMPOLY

-- Part 9

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! Orders of the facets by a linear form at the vertices of the polytope, with prescribed signs. -/

namespace LAMPOLY

open F1 F16

section Lin

variable {A : Type*} [LinearOrder A] {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {K : Finset (Finset A)} {g : A → Module.Dual ℝ E} {h : A → ℝ}
  (hC : IsComplex K)
  (hb : ∀ f : Module.Dual ℝ E, ∃ C : ℝ, ∀ y, (∀ a ∈ verts K, g a y ≤ h a) → f y ≤ C)
  (hK : ∀ S, S ∈ K ↔ ∃ y, (∀ a ∈ verts K, g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ verts K ∧ g a y = h a)

/-- `y` is a point of the polytope with the tight set `S` -/
def Tgt (K : Finset (Finset A)) (g : A → Module.Dual ℝ E) (h : A → ℝ) (S : Finset A) (y : E) : Prop := (∀ a ∈ verts K, g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ verts K ∧ g a y = h a

include hC hb hK in
theorem fac_ext {F : Finset A} (hF : F ∈ facets K) {v v' : E} (hv : ∀ a ∈ F, g a v = g a v') : v = v' := by
  have hFK := (Finset.mem_filter.1 hF).1
  have hsp := (indep hC hK hFK).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, Subspace.dual_finrank_eq, facets_card hC hb hK hF])
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
  have hf : f ∈ Submodule.span ℝ (Set.range fun a : F => g a) := hsp ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, rfl⟩; dsimp only; rw [map_sub, hv a a.2, sub_self]
  · rfl
  · intro a b _ _ ha hb; rw [LinearMap.add_apply, ha, hb, add_zero]
  · intro r a _ ha; rw [LinearMap.smul_apply, ha, smul_zero]

include hC hb hK in
theorem fac_dual {F : Finset A} (hF : F ∈ facets K) : ∃ e : A → E, (∀ a ∈ F, ∀ b ∈ F, g b (e a) = if b = a then 1 else 0) ∧ ∀ v, v = ∑ a ∈ F, g a v • e a := by
  classical
  let L : E →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun a => g a
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (F → ℝ) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, facets_card hC hb hK hF]
  have hLi : Function.Injective L := fun v v' hv => fac_ext hC hb hK hF fun a ha => congrFun hv ⟨a, ha⟩
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hLi
  choose e he using fun a : F => hLs (Pi.single a 1)
  have he' : ∀ a ∈ F, ∀ b ∈ F, g b ((fun x => if hx : x ∈ F then e ⟨x, hx⟩ else 0) a) = if b = a then 1 else 0 := fun a ha b hb => by
    have := congrFun (he ⟨a, ha⟩) ⟨b, hb⟩
    rw [Pi.single_apply] at this
    dsimp only
    rw [dite_eq_left ha]
    refine Eq.trans this ?_
    simp only [Subtype.mk.injEq]
  refine ⟨fun x => if hx : x ∈ F then e ⟨x, hx⟩ else 0, he', fun v => fac_ext hC hb hK hF fun b hb => ?_⟩
  rw [map_sum, Finset.sum_eq_single b]
  · rw [map_smul, he' b hb b hb, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro a ha hab; rw [map_smul, he' a ha b hb, ite_eq_right (Ne.symm hab), smul_zero]
  · intro h'; exact absurd hb h'

include hC hb hK in
/-- the edge of the polytope from the vertex of `F` away from the facet `a` -/
theorem edge {F : Finset A} (hF : F ∈ facets K) {y : E} (hy : Tgt K g h F y) {e : A → E} (he : ∀ a ∈ F, ∀ b ∈ F, g b (e a) = if b = a then 1 else 0) {a : A} (ha : a ∈ F) :
    ∃ T ∈ facets K, F.erase a ⊆ T ∧ ∃ t : ℝ, 0 < t ∧ ∀ z, Tgt K g h T z → z = y - t • e a := by
  have hen : -e a ≠ 0 := fun h' => by have := he a ha a ha; rw [neg_eq_zero.1 h', map_zero, ite_eq_left rfl] at this; norm_num at this
  obtain ⟨t, ht, hP, b, hbV, hbv, hbt⟩ := step hb hy.1 hen fun b hb hbt => by
    rw [map_neg, he a ha b ((hy.2 b).2 ⟨hb, hbt⟩)]; split_ifs <;> norm_num
  let T := (verts K).filter fun c => g c (y + t • -e a) = h c
  have hT : T ∈ K := (hK T).2 ⟨_, hP, fun c => Finset.mem_filter⟩
  have hbF : b ∉ F := fun h' => by rw [map_neg, he a ha b h'] at hbv; split_ifs at hbv <;> norm_num at hbv
  have hsub : insert b (F.erase a) ⊆ T := Finset.insert_subset (Finset.mem_filter.2 ⟨hbV, hbt⟩) fun c hc => by
    obtain ⟨hca, hcF⟩ := Finset.mem_erase.1 hc
    exact Finset.mem_filter.2 ⟨((hy.2 c).1 hcF).1, by rw [map_add, map_smul, map_neg, he a ha c hcF, ite_eq_right hca, neg_zero, smul_zero, add_zero]; exact ((hy.2 c).1 hcF).2⟩
  have hcard : (insert b (F.erase a)).card = Module.finrank ℝ E := by
    rw [Finset.card_insert_of_notMem fun h' => hbF (Finset.mem_of_mem_erase h'), Finset.card_erase_add_one ha, facets_card hC hb hK hF]
  have hTF : T ∈ facets K := Finset.mem_filter.2 ⟨hT, fun T' hT' hs => Finset.eq_of_subset_of_card_le hs (by
    have h1 := card_le hC hK hT'
    have h2 := Finset.card_le_card hsub
    omega)⟩
  refine ⟨T, hTF, (Finset.subset_insert _ _).trans hsub, t, ht, fun z hz => fac_ext hC hb hK hTF fun c hc => ?_⟩
  rw [((hz.2 c).1 hc).2, ← (Finset.mem_filter.1 hc).2, smul_neg, ← sub_eq_add_neg]

include hC hb hK in

theorem lin_shells {y : Finset A → E} (hy : ∀ F ∈ facets K, Tgt K g h F (y F)) (φ : Module.Dual ℝ E) (hφ : Set.InjOn (fun F => -φ (y F)) (facets K)) : Shells K fun F => -φ (y F) := by
  refine (shells_iff hφ).2 fun G M M' h1 h2 => ?_
  have key : ∀ M M', LocMin K (fun F => -φ (y F)) G M → LocMin K (fun F => -φ (y F)) G M' → φ (y M') ≤ φ (y M) := by
    rintro M M' ⟨a1, a2, a3⟩ ⟨b1, b2, -⟩
    obtain ⟨e, e1, e2⟩ := fac_dual hC hb hK a1
    have h3 : φ (y M' - y M) ≤ 0 := by
      rw [e2 (y M' - y M), map_sum]
      refine Finset.sum_nonpos fun a ha => ?_
      rw [map_smul, map_sub, (((hy M a1).2 a).1 ha).2, smul_eq_mul]
      by_cases haG : a ∈ G
      · rw [(((hy M' b1).2 a).1 (b2 haG)).2, sub_self, zero_mul]
      · obtain ⟨T, hT, hs, t, ht, hz⟩ := edge hC hb hK a1 (hy M a1) e1 ha
        have h4 := a3 a ha haG T hT hs
        dsimp only at h4
        rw [hz _ (hy T hT), map_sub, map_smul, smul_eq_mul] at h4
        have h5 := (hy M' b1).1 a (((hy M a1).2 a).1 ha).1
        have h6 : 0 ≤ φ (e a) := by
          by_contra hc; push Not at hc
          have := mul_neg_of_pos_of_neg ht hc; linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h6
    rw [map_sub] at h3; linarith
  exact hφ h1.1 h2.1 (by dsimp only; rw [le_antisymm (key M' M h2 h1) (key M M' h1 h2)])

include hC hb hK in
/-- a form with prescribed signs that separates the vertices -/
theorem signed {κ : Type*} (I : Finset κ) (e : κ → E) (φ0 : Module.Dual ℝ E) (h0 : ∀ i ∈ I, φ0 (e i) ≠ 0) {y : Finset A → E} (hy : ∀ F ∈ facets K, Tgt K g h F (y F)) :
    ∃ φ : Module.Dual ℝ E, Set.InjOn (fun F => -φ (y F)) (facets K) ∧ ∀ i ∈ I, 0 < φ (e i) * φ0 (e i) := by
  classical
  let 𝓕 := facets K
  obtain ⟨ψ, hψ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (ι := {p : 𝓕 × 𝓕 // p.1 ≠ p.2}) (fun p => y p.1.1 - y p.1.2) fun p h0 => p.2 (Subtype.ext (Finset.ext fun a => by
    rw [((hy _ p.1.1.2).2 a), ((hy _ p.1.2.2).2 a), sub_eq_zero.1 h0]))
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ ∀ i ∈ I, ∀ δ, 0 < δ → δ < η → 0 < (φ0 (e i) + δ * ψ (e i)) * φ0 (e i) := by
    clear hy hψ
    induction I using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i I hi ih =>
      obtain ⟨η, h1, h2⟩ := ih fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have h3 := h0 i (Finset.mem_insert_self _ _)
      have h4 : 0 < φ0 (e i) * φ0 (e i) := mul_self_pos.2 h3
      refine ⟨min η (φ0 (e i) * φ0 (e i) / (|ψ (e i) * φ0 (e i)| + 1)), lt_min h1 (by positivity), fun j hj δ d1 d2 => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have h5 := (lt_div_iff₀ (by positivity)).1 (d2.trans_le (min_le_right _ _))
        have h6 := neg_abs_le (ψ (e j) * φ0 (e j))
        nlinarith
      · exact h2 j hj δ d1 (d2.trans_le (min_le_left _ _))
  let bad : Finset ℝ := (𝓕 ×ˢ 𝓕).image fun p => -(φ0 (y p.1 - y p.2)) / ψ (y p.1 - y p.2)
  obtain ⟨δ, hδ, hbad⟩ := (Set.Ioo_infinite hη).exists_notMem_finset bad
  refine ⟨φ0 + δ • ψ, fun F hF F' hF' h' => ?_, fun i hi => ?_⟩
  · by_contra hne
    have h1 := hψ ⟨(⟨F, hF⟩, ⟨F', hF'⟩), fun h' => hne (congrArg Subtype.val h')⟩
    dsimp only at h1 h'
    refine hbad (Finset.mem_image.2 ⟨(F, F'), Finset.mem_product.2 ⟨hF, hF'⟩, ?_⟩)
    rw [div_eq_iff h1]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_sub] at h' ⊢
    linarith
  · have := hη' i hi δ hδ.1 hδ.2
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using this

include hC hb hK in
/-- the edge between two facets that share all but one element: if `F` is on the side `≥ 0` of `e` and `F'` on the side `≤ 0`, the edge is a positive multiple of `e` -/
theorem edge_dir {F F' : Finset A} (hF : F ∈ facets K) (hF' : F' ∈ facets K) (hc : (F ∩ F').card + 1 = F.card) {y y' : E} (hy : Tgt K g h F y) (hy' : Tgt K g h F' y') {e : E} (he : e ≠ 0)
    (h1 : ∀ a ∈ F, 0 ≤ g a e) (h2 : ∀ a ∈ F', g a e ≤ 0) : ∃ c : ℝ, 0 < c ∧ y - y' = c • e := by
  obtain ⟨a, ha, haF', hs⟩ := erase_of_card hc
  have h3 : ∀ b ∈ F, b ≠ a → g b e = 0 := fun b hb hba => le_antisymm (h2 b (hs (Finset.mem_erase.2 ⟨hba, hb⟩))) (h1 b hb)
  have h4 : 0 < g a e := lt_of_le_of_ne (h1 a ha) fun h' => he (fac_ext hC hb hK hF fun b hb => by
    rw [map_zero]
    by_cases hba : b = a
    · rw [hba, ← h']
    · exact h3 b hb hba)
  have h5 : 0 < g a (y - y') := by
    have h6 := (hy.2 a).1 ha
    have h7 : g a y' ≠ h a := fun h' => haF' ((hy'.2 a).2 ⟨h6.1, h'⟩)
    have := lt_of_le_of_ne (hy'.1 a h6.1) h7
    rw [map_sub, h6.2]; linarith
  refine ⟨g a (y - y') / g a e, div_pos h5 h4, fac_ext hC hb hK hF fun b hb => ?_⟩
  rw [map_smul, smul_eq_mul]
  by_cases hba : b = a
  · rw [hba, div_mul_cancel₀ _ h4.ne']
  · rw [h3 b hb hba, mul_zero, map_sub, ((hy.2 b).1 hb).2, ((hy'.2 b).1 (hs (Finset.mem_erase.2 ⟨hba, hb⟩))).2, sub_self]

end Lin

section Lam

open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)
open CLSTAB (Q col col_self vec)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- for an invariant cluster `c` and a choice `ε` for each orbit `O` in `c` there is a shelling order of `Lam(j)` such that at each wall between a facet `F` with
coordinates `≥ 0` at `O` and a facet `F'` with coordinates `≤ 0` at `O`, `F` is before `F'` if `ε O` is true, and after `F'` if `ε O` is false -/
theorem lam_order {j : ℕ} {c : B → B →₀ ℝ} (hc : Lists χ c) (hCj : (Finset.univ.image c).image (Rphi χ)^[j] = Finset.univ.image c) (ε : AtomOf (B →₀ ℝ) → Bool) :
    ∃ t : Finset (AtomOf (B →₀ ℝ)) → ℕ, Shells (Lam cs χ j) t ∧ ∀ F ∈ facets (Lam cs χ j), ∀ F' ∈ facets (Lam cs χ j), (F ∩ F').card + 1 = F.card →
      ∀ O : AtomOf (B →₀ ℝ), O.val ∈ atoms (gammaC χ) (Rphi χ)^[j] → O.val ⊆ Finset.univ.image c →
        (∀ A ∈ F, ∀ d ∈ A.val, ∀ i, c i ∈ O.val → 0 ≤ col cs χ c d i) → (∀ A ∈ F', ∀ d ∈ A.val, ∀ i, c i ∈ O.val → col cs χ c d i ≤ 0) →
        (ε O = true → t F < t F') ∧ (ε O = false → t F' < t F) := by
  classical
  obtain ⟨h1, E, _, _, _, g, h, hb, hK, hO⟩ := lam_data cs χ hM hc hCj
  have hC : IsComplex (Lam cs χ j) := OrbitApi.orbitC_isComplex (gammaC χ) (Rphi χ)^[j] h1
  let I : Finset (AtomOf (B →₀ ℝ)) := ((atoms (gammaC χ) (Rphi χ)^[j]).map (AtomOf.emb _)).filter fun O => O.val ⊆ Finset.univ.image c
  have hI : ∀ {O : AtomOf (B →₀ ℝ)}, O ∈ I ↔ O.val ∈ atoms (gammaC χ) (Rphi χ)^[j] ∧ O.val ⊆ Finset.univ.image c := fun {O} => by
    rw [Finset.mem_filter, Finset.mem_map]
    refine and_congr_left fun _ => ⟨?_, fun h' => ⟨O.val, h', rfl⟩⟩
    rintro ⟨s, hs, rfl⟩; exact hs
  have hex : ∀ O : AtomOf (B →₀ ℝ), ∃ e : E, O ∈ I → ∀ A, g A e = ∑ d ∈ A.val, ∑ i, if c i ∈ O.val then col cs χ c d i else 0 := fun O => by
    by_cases hOI : O ∈ I
    · obtain ⟨h2, h3⟩ := hI.1 hOI
      obtain ⟨e, he⟩ := hO O (fun x hx => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (h3 hx); exact mem_ap cs χ hc i) (OrbitApi.mem_atoms_iff.1 h2).2.2.1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' hOI⟩
  choose e he using hex
  have hself : ∀ O ∈ I, ∀ O' ∈ I, g O' (e O) = if O' = O then (O.val.card : ℝ) else 0 := fun O hOI O' hOI' => by
    have h4 : ∀ d ∈ O'.val, (∑ i, if c i ∈ O.val then col cs χ c d i else 0) = if d ∈ O.val then 1 else 0 := fun d hd => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ((hI.1 hOI').2 hd)
      rw [Finset.sum_eq_single m]
      · rw [col_self cs χ hM hc, ite_eq_left rfl]
      · intro i _ him; rw [col_self cs χ hM hc, ite_eq_right him, ite_self]
      · intro h'; exact absurd (Finset.mem_univ m) h'
    rw [he O hOI O', Finset.sum_congr rfl h4]
    split_ifs with hOO
    · rw [hOO, Finset.sum_congr rfl fun d hd => ite_eq_left hd, Finset.sum_const, nsmul_eq_mul, mul_one]
    · refine Finset.sum_eq_zero fun d hd => ite_eq_right fun h' => hOO ?_
      exact atom_eq h1 (hI.1 hOI').1 (hI.1 hOI).1 hd h'
  have hpos : ∀ O ∈ I, (0 : ℝ) < O.val.card := fun O hOI => by exact_mod_cast Finset.card_pos.2 (OrbitApi.mem_atoms_iff.1 (hI.1 hOI).1).2.1
  let φ0 : Module.Dual ℝ E := ∑ O ∈ I, (if ε O = true then (1 : ℝ) else -1) • g O
  have hφ0 : ∀ O ∈ I, φ0 (e O) = (if ε O = true then (1 : ℝ) else -1) * O.val.card := fun O hOI => by
    show (∑ O' ∈ I, (if ε O' = true then (1 : ℝ) else -1) • g O') (e O) = _
    rw [LinearMap.sum_apply, Finset.sum_eq_single O]
    · rw [LinearMap.smul_apply, hself O hOI O hOI, ite_eq_left rfl, smul_eq_mul]
    · intro O' hO' hne; rw [LinearMap.smul_apply, hself O hOI O' hO', ite_eq_right hne, smul_zero]
    · intro h'; exact absurd hOI h'
  have hyex : ∀ F : Finset (AtomOf (B →₀ ℝ)), ∃ y, F ∈ facets (Lam cs χ j) → Tgt (Lam cs χ j) g h F y := fun F => by
    by_cases hF : F ∈ facets (Lam cs χ j)
    · obtain ⟨y, hy⟩ := (hK F).1 (Finset.mem_filter.1 hF).1; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' hF⟩
  choose y hy using hyex
  obtain ⟨φ, hφi, hφs⟩ := signed hC hb hK I e φ0 (fun O hOI => by
    rw [hφ0 O hOI]; have := hpos O hOI; split_ifs
    · linarith
    · linarith) hy
  obtain ⟨t, ht1, ht2, ht3⟩ := toNat hφi
  refine ⟨t, ht3 (lin_shells hC hb hK hy φ hφi), fun F hF F' hF' hcap O hOa hOc hs hs' => ?_⟩
  have hOI : O ∈ I := hI.2 ⟨hOa, hOc⟩
  have h5 : e O ≠ 0 := fun h' => by
    have := hself O hOI O hOI
    rw [h', map_zero, ite_eq_left rfl] at this
    exact (hpos O hOI).ne this
  obtain ⟨k, hk, hyy⟩ := edge_dir hC hb hK hF hF' hcap (hy F hF) (hy F' hF') h5
    (fun A hA => by rw [he O hOI]; exact Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun i _ => by split_ifs with hi; exacts [hs A hA d hd i hi, le_rfl])
    (fun A hA => by rw [he O hOI]; exact Finset.sum_nonpos fun d hd => Finset.sum_nonpos fun i _ => by split_ifs with hi; exacts [hs' A hA d hd i hi, le_rfl])
  have h6 : φ (y F) - φ (y F') = k * φ (e O) := by rw [← map_sub, hyy, map_smul, smul_eq_mul]
  have h7 := hφs O hOI
  rw [hφ0 O hOI] at h7
  have h8 := hpos O hOI
  constructor
  · intro hε
    rw [ite_eq_left hε, one_mul] at h7
    have h9 := mul_pos hk (pos_of_mul_pos_left h7 h8.le)
    exact ht1 F hF F' hF' (by linarith)
  · intro hε
    rw [ite_eq_right (by rw [hε]; exact Bool.false_ne_true)] at h7
    have h9 : φ (e O) < 0 := by by_contra hc'; push Not at hc'; nlinarith
    have h10 := mul_neg_of_pos_of_neg hk h9
    exact ht1 F' hF' F hF (by linarith)

end Lam

end LAMPOLY

-- Part 10

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! The transition elements on the two sides of a ridge circle. -/

namespace LAMPOLY

open F1 F16 F74
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)
open CLSTAB (Q col col_win Q_vec vec trop_vec Trop Has IsRefl agree star_ind)
open CLJUMP (IsFlipAt IsTrans IsDual ep)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder

section Side

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M

include hM in
theorem col_perm {c : B → B →₀ ℝ} (hc : Lists χ c) (e : B ≃ B) (y : B →₀ ℝ) (i : B) : col cs χ (c ∘ e) y i = col cs χ c y (e i) := by
  have h1 := CLSTAB.Q_perm cs χ hM hc e (Finsupp.single y 1) i
  unfold Q at h1
  rwa [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h1

include hM in
/-- the coordinates in an invariant cluster are invariant -/
theorem col_inv {j : ℕ} {c : B → B →₀ ℝ} (hc : Lists χ c) (hCj : (Finset.univ.image c).image (Rphi χ)^[j] = Finset.univ.image c) :
    ∃ e : B ≃ B, (∀ i, (Rphi χ)^[j] (c i) = c (e i)) ∧ ∀ y ∈ aPos cs, ∀ i, col cs χ c ((Rphi χ)^[j] y) (e i) = col cs χ c y i := by
  have hcj := lists_Rj cs χ hM j hc
  obtain ⟨e, he⟩ := L73W.same_image_perm hcj.1 (e := c) (by rw [← hCj, Finset.image_image]; rfl)
  refine ⟨e, he, fun y hy i => ?_⟩
  rw [← col_Rj cs χ hM j hc hy, ← col_perm cs χ hM hc e]
  exact congrFun (congrArg (fun c' => col cs χ c' ((Rphi χ)^[j] y)) (funext fun i => (he i).symm : c ∘ e = fun i => (Rphi χ)^[j] (c i))) i

/-- a property of the labels of an orbit that the rotation keeps holds for all if it holds for one -/
theorem atom_ind {V : Type*} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) {τ : V → V} {O : Finset V} (hO : O ∈ atoms K τ) (P : V → Prop) (hP : ∀ x ∈ O, P x → P (τ x)) {x : V} (hx : x ∈ O) (h : P x) :
    ∀ y ∈ O, P y := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := OrbitApi.mem_atoms_iff.1 hO
  have h5 := h4 (O.filter P) (hK.2 _ h1 _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _) ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
    (OrbitApi.image_eq_of_subset h3 (Finset.filter_subset _ _) fun z hz => by
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨OrbitApi.mem_of_image_eq h3 hz1, hP z hz1 hz2⟩)
  intro y hy
  rw [← h5] at hy; exact (Finset.mem_filter.1 hy).2

theorem ep_or (x y : B →₀ ℝ) : ep χ x y = 1 ∨ ep χ x y = -1 := by unfold ep; split_ifs <;> simp

include hM in
theorem row_ne {c b : B → B →₀ ℝ} (hc : Lists χ c) (hb : Lists χ b) (k : B) : ∃ m, col cs χ c (b m) k ≠ 0 := by
  have hU := CLJUMP.unitProof_CLJUMP B W M cs hM χ
  obtain ⟨c', hf⟩ := CLJUMP.flip_exists cs χ hM hc k
  obtain ⟨R, hR, -⟩ := (hU.1 c hf.1).1
  obtain ⟨R', hR', -⟩ := (hU.1 c' hf.2.1).1
  obtain ⟨⟨G, hG, -⟩, ⟨r, hr, -⟩, -⟩ := hU.2.1 c b hf.1 hb
  obtain ⟨⟨G', hG', -⟩, ⟨r', hr', -⟩, -⟩ := hU.2.1 c' b hf.2.1 hb
  obtain ⟨m, hm⟩ := ((hU.2.2 c c' k hf R R' hR hR').2 b hb G G' hG hG' r r' hr hr').2.1
  exact ⟨m, by rwa [← col_win cs χ hM hc hb hG]⟩

include hM in
theorem row_sgn {c b : B → B →₀ ℝ} (hc : Lists χ c) (hb : Lists χ b) (k : B) : (∀ m, 0 ≤ col cs χ c (b m) k) ∨ ∀ m, col cs χ c (b m) k ≤ 0 := by
  obtain ⟨c', hf⟩ := CLJUMP.flip_exists cs χ hM hc k
  have h1 := CLSTAB.row_sign cs χ hM hf hb
  rcases ep_or cs χ (c k) (c' k) with h | h <;> rw [h] at h1
  · simpa only [one_mul] using h1
  · refine h1.symm.imp (fun h2 m => ?_) fun h2 m => ?_ <;> have := h2 m <;> linarith

include hM in
/-- one reflection `t`, or no jump, by the side -/
theorem jump {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) : ∃ t : W, t * t = 1 ∧ (∀ i, i ≠ k → σ t (xv χ (c i)) = xv χ (c i)) ∧
    ∀ (b : B → B →₀ ℝ) (s s' : W), Lists χ b → IsTrans χ c b s → IsTrans χ c' b s' →
      ((∀ m, 0 ≤ ep χ (c k) (c' k) * col cs χ c (b m) k) ∧ s = t * s') ∨ ((∀ m, ep χ (c k) (c' k) * col cs χ c (b m) k ≤ 0) ∧ s = s') := by
  have hU := CLJUMP.unitProof_CLJUMP B W M cs hM χ
  obtain ⟨R, hR, -⟩ := (hU.1 c hf.1).1
  obtain ⟨R', hR', -⟩ := (hU.1 c' hf.2.1).1
  obtain ⟨-, t, ht, htR⟩ := CLSTAB.dual_all cs χ hM hf.1 hR k
  refine ⟨t, ht.mul_self, fun i hi => ?_, fun b s s' hb hs hs' => ?_⟩
  · rw [htR, hR k i, ite_eq_right (Ne.symm hi), zero_smul, sub_zero]
  · obtain ⟨⟨G, hG, -⟩, -, -⟩ := hU.2.1 c b hf.1 hb
    obtain ⟨⟨G', hG', -⟩, -, -⟩ := hU.2.1 c' b hf.2.1 hb
    have h1 := ((hU.2.2 c c' k hf R R' hR hR').2 b hb G G' hG hG' s s' hs hs').2.2.1
    simp only [col_win cs χ hM hf.1 hb hG] at h1
    refine h1.imp (fun h2 => ⟨h2.1, F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)⟩) id
    rw [h2.2, CLJUMP.mul_ap, htR]

include hM in
/-- the point of a label of the second cluster depends on the label only -/
theorem trans_pt {a b b' : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) (hb' : Lists χ b') {r r' : W} (hr : IsTrans χ a b r) (hr' : IsTrans χ a b' r') {m m' : B} (h : b m = b' m') :
    σ r (xv χ (b m)) = σ r' (xv χ (b' m')) := by
  rw [CLSTAB.trans_col cs χ hM ha hb hr m, CLSTAB.trans_col cs χ hM ha hb' hr' m', h]

include hM in
/-- the point of a label of the first cluster, seen from the second cluster, depends on the label only -/
theorem trans_back {a a' b : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hb : Lists χ b) {r r' : W} (hr : IsTrans χ a b r) (hr' : IsTrans χ a' b r') {i i' : B} (h : a i = a' i') :
    σ r⁻¹ (xv χ (a i)) = σ r'⁻¹ (xv χ (a i)) := by
  refine star_ind cs χ hM (τ := {a i}) (fun c => ∀ s, IsTrans χ c b s → σ r⁻¹ (xv χ (a i)) = σ s⁻¹ (xv χ (a i))) (fun c e hc hP s hs => ?_) (fun c c' k hf hk hk' _ _ hP s' hs' => ?_)
    ha (fun y hy => ⟨i, (Finset.mem_singleton.1 hy).symm⟩) (fun s hs => by rw [CLSTAB.trans_uniq cs χ hM ha hb hs hr]) ha' (fun y hy => ⟨i', h.symm.trans (Finset.mem_singleton.1 hy).symm⟩) r' hr'
  · refine hP s ?_
    have := CLSTAB.trans_perm cs χ hs e.symm (Equiv.refl B)
    rwa [show (c ∘ e) ∘ e.symm = c from funext fun i => by simp, show b ∘ (Equiv.refl B) = b from rfl] at this
  · obtain ⟨s, hs, -⟩ := CLJUMP.trans_exists cs χ hM hf.1 hb
    obtain ⟨t, ht, hfix, hJ⟩ := jump cs χ hM hf
    rw [hP s hs]
    rcases hJ b s s' hb hs hs' with ⟨-, h1⟩ | ⟨-, h1⟩
    · have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
      rw [h1, mul_inv_rev, CLJUMP.mul_ap, ht']
      obtain ⟨n, hn⟩ : ∃ n, c n = a i := by
        rename_i hH _
        exact hH _ (Finset.mem_singleton_self _)
      have hnk : n ≠ k := by rintro rfl; exact hk (Finset.mem_singleton.2 hn)
      rw [← hn, hfix n hnk]
    · rw [h1]

include hM in
/-- Let `a` and `a'` contain `τ`, and let `b1`, `b2` be clusters whose rows in `a` off `τ` are proportional (`κ1 q1 = κ2 q2`, `κ > 0`). Then the transition elements from `a` to `a'` along `b1` and along `b2`
are the same. -/
theorem trans_side {τ : Finset (B →₀ ℝ)} {a a' b1 b2 : B → B →₀ ℝ} (ha : Lists χ a) (hτ : Has a τ) (ha' : Lists χ a') (hτ' : Has a' τ) (hb1 : Lists χ b1) (hb2 : Lists χ b2) {κ1 κ2 : ℝ} (hκ1 : 0 < κ1) (hκ2 : 0 < κ2)
    (hq : ∀ i, a i ∉ τ → κ1 * ∑ m, col cs χ a (b1 m) i = κ2 * ∑ m, col cs χ a (b2 m) i) {r1 r2 s1 s2 : W} (hr1 : IsTrans χ a b1 r1) (hr2 : IsTrans χ a b2 r2) (hs1 : IsTrans χ a' b1 s1) (hs2 : IsTrans χ a' b2 s2) :
    r1 * s1⁻¹ = r2 * s2⁻¹ := by
  have hQ : ∀ (c b : B → B →₀ ℝ) (κ : ℝ) i, Q cs χ c (vec b fun _ => κ) i = κ * ∑ m, col cs χ c (b m) i := fun c b κ i => by rw [Q_vec, Finset.mul_sum]
  have hag := fun {c : B → B →₀ ℝ} (hc : Lists χ c) (hcτ : Has c τ) => agree cs χ hM (trop_vec cs χ hb1 fun _ => hκ1.le) (trop_vec cs χ hb2 fun _ => hκ2.le) ha hτ (fun i hi => by rw [hQ, hQ]; exact hq i hi) hc hcτ
  refine star_ind cs χ hM (τ := τ) (fun c => ∀ s1 s2, IsTrans χ c b1 s1 → IsTrans χ c b2 s2 → r1 * s1⁻¹ = r2 * s2⁻¹) (fun c e hc hP s1 s2 hs1 hs2 => ?_) (fun c c' k hf hk hk' hH hH' hP s1' s2' hs1' hs2' => ?_)
    ha hτ (fun s1 s2 h1 h2 => by rw [CLSTAB.trans_uniq cs χ hM ha hb1 h1 hr1, CLSTAB.trans_uniq cs χ hM ha hb2 h2 hr2, mul_inv_cancel, mul_inv_cancel]) ha' hτ' s1 s2 hs1 hs2
  · have key : ∀ {b s}, IsTrans χ (c ∘ e) b s → IsTrans χ c b s := fun {b s} hs => by
      have := CLSTAB.trans_perm cs χ hs e.symm (Equiv.refl B)
      rwa [show (c ∘ e) ∘ e.symm = c from funext fun i => by simp, show b ∘ (Equiv.refl B) = b from rfl] at this
    exact hP s1 s2 (key hs1) (key hs2)
  · obtain ⟨s1, hs1, -⟩ := CLJUMP.trans_exists cs χ hM hf.1 hb1
    obtain ⟨s2, hs2, -⟩ := CLJUMP.trans_exists cs χ hM hf.1 hb2
    obtain ⟨t, ht, hfix, hJ⟩ := jump cs χ hM hf
    have h0 := hP s1 s2 hs1 hs2
    have h1 := hag hf.1 hH k hk
    rw [hQ, hQ] at h1
    obtain ⟨ε, hε⟩ : ∃ ε, ε = ep χ (c k) (c' k) := ⟨_, rfl⟩
    have hεc := ep_or cs χ (c k) (c' k)
    rw [← hε] at hεc
    -- the row of `b1` and the row of `b2` have the same sign
    have hno : ∀ {b b' : B → B →₀ ℝ} {κ κ' : ℝ}, Lists χ b → 0 < κ → 0 < κ' → κ * ∑ m, col cs χ c (b m) k = κ' * ∑ m, col cs χ c (b' m) k → (∀ m, 0 ≤ ε * col cs χ c (b m) k) → (∀ m, ε * col cs χ c (b' m) k ≤ 0) → False := by
      intro b b' κ κ' hb hκ hκ' he g1 g2
      obtain ⟨m, hm⟩ := row_ne cs χ hM hf.1 hb k
      have hε0 : ε ≠ 0 := by rcases hεc with h | h <;> rw [h] <;> norm_num
      have g3 : 0 < ∑ m, ε * col cs χ c (b m) k := Finset.sum_pos' (fun m _ => g1 m) ⟨m, Finset.mem_univ m, lt_of_le_of_ne (g1 m) (Ne.symm (mul_ne_zero hε0 hm))⟩
      have g4 : ∑ m, ε * col cs χ c (b' m) k ≤ 0 := Finset.sum_nonpos fun m _ => g2 m
      rw [← Finset.mul_sum] at g3 g4
      have g5 := mul_pos hκ g3
      have g6 := mul_nonpos_of_nonneg_of_nonpos hκ'.le g4
      have g7 : κ * (ε * ∑ m, col cs χ c (b m) k) = κ' * (ε * ∑ m, col cs χ c (b' m) k) := by linear_combination ε * he
      linarith
    have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
    have hinv : ∀ {s s' : W}, s = t * s' → s'⁻¹ = s⁻¹ * t := fun {s s'} h => by rw [h, mul_inv_rev, ht', mul_assoc, ht, mul_one]
    rcases hJ b1 s1 s1' hb1 hs1 hs1' with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;> rcases hJ b2 s2 s2' hb2 hs2 hs2' with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;> rw [← hε] at g1 g2
    · rw [hinv e1, hinv e2, ← mul_assoc, ← mul_assoc, h0]
    · exact (hno hb1 hκ1 hκ2 h1 g1 g2).elim
    · exact (hno hb2 hκ2 hκ1 h1.symm g2 g1).elim
    · rw [← e1, ← e2, h0]

end Side

end LAMPOLY

-- Part 11

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! The facets of a regular row and its sheets. -/

namespace LAMPOLY

open F1 F16 F74 F18
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)
open CLSTAB (Q_vec col col_win vec vec_apply vec_out trop_vec Trop Has pt Fac Fac_facet xiFan)
open CLJUMP (IsTrans)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- `K(u, j)`: the orbit complex of `CPF(W)` under `R^j ∘ u` -/
noncomputable def RotK (Q : CoxFactor) (j : ℕ) (u : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) := orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))

/-- `Δ(u, j)`: the orbit complex of the doubled cluster fan `Ξ` under `R^j ∘ u` on both copies -/
noncomputable def Dl (Q : CoxFactor) (j : ℕ) (u : Q.G) (ω : Q.B → Q.B →₀ ℝ) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) : Finset (Finset (AtomOf (XiVtx Q.B))) :=
  orbitC (Xi Q.cs Q.chi ω k) (ROTCM.liftXi (ROTCM.rowT Q.chi (j, u)))

/-- the union of a set of atoms -/
abbrev un {V : Type*} [DecidableEq V] (S : Finset (AtomOf V)) : Finset V := S.biUnion AtomOf.val

/-- the facet `[a, g]` of `CPF(W)` -/
noncomputable def vf {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B → B →₀ ℝ) (g : W) : Finset (CPFVtx B) :=
  Finset.univ.image fun i => (⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩ : CPFVtx B)

theorem img_perm {B X : Type*} [Finite B] {a a' : B → X} (ha' : Function.Injective a') (h : ∀ i, ∃ m, a m = a' i) : ∃ e : B ≃ B, a' = a ∘ e := by
  choose e he using h
  have hi : Function.Injective e := fun i i' h' => ha' (by rw [← he i, ← he i', h'])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hi), funext fun i => (he i).symm⟩

section Row

variable (Q : CoxFactor) (j : ℕ) (u : Q.G)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "T0" => ROTCM.rowT Q.chi (j, u)
local notation "Rj" => (Rphi Q.chi)^[j]
local notation "e0" => F74.RowIso.atomEmb (B := Q.B) false
local notation "e1" => F74.RowIso.atomEmb (B := Q.B) true

theorem mem_vf {a : Q.B → Q.B →₀ ℝ} {g : Q.G} {v : CPFVtx Q.B} : v ∈ vf Q.chi a g ↔ (∃ i, a i = v.root) ∧ v.pt = σ g (xv Q.chi v.root) := by
  unfold vf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨⟨i, rfl⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, h⟩; refine ⟨i, Finset.mem_univ i, ?_⟩; cases v; simp only at hi h; subst hi; subst h; rfl

theorem vf_facet {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (g : Q.G) : vf Q.chi a g ∈ facets (cpf Q.cs Q.chi) :=
  (F74.Act.mem_facets_cpf_iff Q.cs Q.chi _).2 ⟨_, ha.2, g, by unfold vf; rw [Finset.image_image]; rfl⟩

theorem T_root (v : CPFVtx Q.B) : (T0 v).root = Rj v.root := iter_root Q j _

theorem cK0 : IsComplex (cpf Q.cs Q.chi) := F16.cpf_isComplex Q.cs Q.chi

theorem un_inv {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) : (un S).image T0 = un S := by
  obtain ⟨h1, -⟩ := mem_orb.1 hS
  unfold un
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun O hO => (OrbitApi.mem_atoms_iff.1 (h1 O hO)).2.2.1

theorem ex_un {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) (hT : s.image T0 = s) : ∃ S ∈ RotK Q j u, un S = s := by
  obtain ⟨S, h1, h2⟩ := ROTCM.exists_face (𝒯 := {T0}) (cK0 Q) hs (ROTCM.inv_singleton.2 hT)
  rw [ROTCM.orbitS_singleton] at h1
  exact ⟨S, h1, h2⟩

theorem un_sub {S S' : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) (hS' : S' ∈ RotK Q j u) (h : un S ⊆ un S') : S ⊆ S' := fun O hO => by
  have h1 := (mem_orb.1 hS).1 O hO
  obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.1 h1).2.1
  obtain ⟨O', hO', hv'⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨O, hO, hv⟩))
  rw [atom_eq (cK0 Q) h1 ((mem_orb.1 hS').1 O' hO') hv hv']; exact hO'

theorem facet_of_vf {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) {g : Q.G} (h : un S = vf Q.chi a g) : S ∈ facets (RotK Q j u) :=
  Finset.mem_filter.2 ⟨hS, fun S' hS' hs => hs.antisymm (un_sub Q j u hS' hS (by
    rw [h, (Finset.mem_filter.1 (vf_facet Q ha g)).2 _ (mem_orb.1 hS').2 (by rw [← h]; exact Finset.biUnion_subset_biUnion_of_subset_left _ hs)]))⟩

variable {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)

include hω hk in
theorem hX (b : Bool) (s : Finset (CPFVtx Q.B)) : s.image (XiVtx.mk b) ∈ Xi Q.cs Q.chi ω k ↔ s ∈ cpf Q.cs Q.chi :=
  F74.xi_half_faces Q.cs Q.chi ω k (ROTCM.u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk) b s

include hω hk in
theorem cXi : IsComplex (Xi Q.cs Q.chi ω k) := (xiFan Q.cs Q.chi Q.irr hω hk).1

theorem atS {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {τ : V → V} {a : Finset V} : a ∈ ROTCM.atomsS Y {τ} ↔ a ∈ atoms Y τ := by
  rw [ROTCM.mem_atomsS, OrbitApi.mem_atoms_iff]; simp only [ROTCM.inv_singleton]

include hω hk in
theorem half_atom {a : Finset (XiVtx Q.B)} : a ∈ atoms (Xi Q.cs Q.chi ω k) (ROTCM.liftXi T0) ↔ ∃ b, ∃ s ∈ atoms (cpf Q.cs Q.chi) T0, s.image (XiVtx.mk b) = a := by
  have h := ROTCM.atom_half (𝒯 := {T0}) (a := a) (cXi Q hω hk) (hX Q hω hk)
  rw [Set.image_singleton, atS] at h
  simpa only [atS] using h

theorem un_J (S H : Finset (AtomOf (CPFVtx Q.B))) : un (Jn e0 e1 S H) = (un S).image (XiVtx.mk false) ∪ (un H).image (XiVtx.mk true) := by
  unfold un Jn
  rw [Finset.union_biUnion, F74.RowIso.biUnion_map_atomEmb, F74.RowIso.biUnion_map_atomEmb]

include hω hk in
theorem emb_atom (b : Bool) (O : AtomOf (CPFVtx Q.B)) : (F74.RowIso.atomEmb b O).val ∈ atoms (Xi Q.cs Q.chi ω k) (ROTCM.liftXi T0) ↔ O.val ∈ atoms (cpf Q.cs Q.chi) T0 := by
  rw [half_atom Q j u hω hk, ROTCM.atomEmb_val]
  constructor
  · rintro ⟨b', s, hs, he⟩
    obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.1 hs).2.1
    have h1 : (⟨b', v⟩ : XiVtx Q.B) ∈ O.val.image (XiVtx.mk b) := he ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h1
    obtain rfl : b = b' := congrArg XiVtx.half hw
    rw [← Finset.image_injective (ROTCM.mk_inj b) he]; exact hs
  · intro h; exact ⟨b, _, h, rfl⟩

include hω hk in
theorem mem_J {S H : Finset (AtomOf (CPFVtx Q.B))} : Jn e0 e1 S H ∈ Dl Q j u ω k ↔ S ∈ RotK Q j u ∧ H ∈ RotK Q j u ∧ (un S).image (XiVtx.mk false) ∪ (un H).image (XiVtx.mk true) ∈ Xi Q.cs Q.chi ω k := by
  have hcx := cXi Q hω hk
  unfold Dl
  rw [mem_orb]
  change (_ ∧ un (Jn e0 e1 S H) ∈ _) ↔ _
  rw [un_J]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mem_orb.2 ⟨fun O hO => ?_, ?_⟩, mem_orb.2 ⟨fun O hO => ?_, ?_⟩, h2⟩
    · exact (emb_atom Q j u hω hk false O).1 (h1 _ (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hO)))
    · exact (hX Q hω hk false _).1 (hcx.2 _ h2 _ Finset.subset_union_left)
    · exact (emb_atom Q j u hω hk true O).1 (h1 _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hO)))
    · exact (hX Q hω hk true _).1 (hcx.2 _ h2 _ Finset.subset_union_right)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun O hO => ?_, h3⟩
    rcases Finset.mem_union.1 hO with hO | hO
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 hO
      exact (emb_atom Q j u hω hk false A).2 ((mem_orb.1 h1).1 A hA)
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 hO
      exact (emb_atom Q j u hω hk true A).2 ((mem_orb.1 h2).1 A hA)

include hω hk in
theorem split {M : Finset (AtomOf (XiVtx Q.B))} (hM : M ∈ Dl Q j u ω k) : ∃ S H, M = Jn e0 e1 S H := by
  classical
  refine ⟨M.preimage e0 (e0).injective.injOn, M.preimage e1 (e1).injective.injOn, ?_⟩
  ext O
  unfold Jn
  rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · intro hO
    obtain ⟨b, s, hs, he⟩ := (half_atom Q j u hω hk).1 ((mem_orb.1 hM).1 O hO)
    have h1 : F74.RowIso.atomEmb b ⟨s⟩ = O := by cases O; exact congrArg AtomOf.mk he
    cases b
    · exact Or.inl ⟨⟨s⟩, Finset.mem_preimage.2 (by rw [h1]; exact hO), h1⟩
    · exact Or.inr ⟨⟨s⟩, Finset.mem_preimage.2 (by rw [h1]; exact hO), h1⟩
  · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩) <;> exact Finset.mem_preimage.1 hA

include hω hk in
/-- the fixed fan -/
theorem dl_fan : IsCompleteFan (ROTCM.rowFix Q.chi {(j, u)}) (orbitSum (xiRay Q.chi k)) (Dl Q j u ω k) := by
  have hF := xiFan Q.cs Q.chi Q.irr hω hk
  have hT := ROTCM.traceS hF {(ROTCM.liftXi T0, ROTCM.rowL Q.chi (j, u))}
    (by
      rintro _ rfl c hc ⟨b, v⟩ ha
      exact (ROTCM.ray_row Q.cs Q.chi k hk b (j, u) (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc ha)).1)
    (by
      rintro _ rfl c hc
      exact ROTCM.Xi_row Q hω k hk (j, u) hc)
  have e2 : (⊤ ⊓ ⨅ θ ∈ Prod.snd '' {((ROTCM.liftXi T0, ROTCM.rowL Q.chi (j, u)) : (XiVtx Q.B → XiVtx Q.B) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))))},
      LinearMap.ker (θ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = ROTCM.rowFix Q.chi {(j, u)} := by
    ext z
    rw [ROTCM.fix_iff, ROTCM.mem_rowFix]
    simp
  rw [e2, Set.image_singleton, ROTCM.orbitS_singleton] at hT
  exact hT

/-- the number of the atoms of a facet of `K` -/
theorem card_facK {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) : 2 * S.card = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) := by
  obtain ⟨h1, -, h2⟩ := ROTCM.rows_cm Q {(j, u)}
  rw [Set.image_singleton, ROTCM.orbitS_singleton] at h1 h2
  have := h1 S hS
  rw [← this] at h2
  omega

include hk in
theorem card_leK {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) : 2 * S.card ≤ Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) :=
  ROTCM.card_bound Q k hk {(j, u)} (by rw [Set.image_singleton, ROTCM.orbitS_singleton]; exact hS)

theorem facK_of {S : Finset (AtomOf (CPFVtx Q.B))} (hk : IsDecoration Q.cs Q.chi k) (hS : S ∈ RotK Q j u) (hc : Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ≤ 2 * S.card) : S ∈ facets (RotK Q j u) :=
  Finset.mem_filter.2 ⟨hS, fun T hT hs => Finset.eq_of_subset_of_card_le hs (by have := card_leK Q j u hk hT; omega)⟩

theorem dis01 (a b : AtomOf (CPFVtx Q.B)) (ha : a.val.Nonempty) : e0 a ≠ e1 b := fun h => by
  obtain ⟨v, hv⟩ := ha
  have h1 : (⟨false, v⟩ : XiVtx Q.B) ∈ (e1 b).val := h ▸ Finset.mem_image_of_mem _ hv
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h1
  exact Bool.false_ne_true (congrArg XiVtx.half hw).symm

theorem card_J {S H : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) : (Jn e0 e1 S H).card = S.card + H.card := by
  unfold Jn
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro O h1 h2
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h1
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h2
  exact dis01 Q a b (OrbitApi.mem_atoms_iff.1 ((mem_orb.1 hS).1 a ha)).2.1 hb.symm

include hω hk in
theorem fac_Dl (M : Finset (AtomOf (XiVtx Q.B))) : M ∈ facets (Dl Q j u ω k) ↔ ∃ S ∈ facets (RotK Q j u), ∃ H ∈ facets (RotK Q j u), Jn e0 e1 S H ∈ Dl Q j u ω k ∧ M = Jn e0 e1 S H := by
  have hF := dl_fan Q j u hω hk
  constructor
  · intro hM
    have hc := HXT6.card_facet hF M hM
    have hMD := (Finset.mem_filter.1 hM).1
    obtain ⟨S, H, rfl⟩ := split Q j u hω hk hMD
    obtain ⟨h1, h2, -⟩ := (mem_J Q j u hω hk).1 hMD
    rw [card_J Q j u h1] at hc
    have h3 := card_leK Q j u hk h1
    have h4 := card_leK Q j u hk h2
    exact ⟨S, facK_of Q j u hk h1 (by omega), H, facK_of Q j u hk h2 (by omega), hMD, rfl⟩
  · rintro ⟨S, hS, H, hH, h, rfl⟩
    obtain ⟨M, hM, hs⟩ := HXT6.exists_facet_superset h
    have h1 := HXT6.card_facet hF M hM
    have h2 := card_facK Q j u hS
    have h3 := card_facK Q j u hH
    rw [Finset.eq_of_subset_of_card_le hs (by rw [card_J Q j u (Finset.mem_filter.1 hS).1]; omega)]; exact hM

include hω hk in
theorem ext_fac {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) : ∃ H ∈ facets (RotK Q j u), Jn e0 e1 S H ∈ Dl Q j u ω k := by
  have hSK := (Finset.mem_filter.1 hS).1
  have h0 : Jn e0 e1 S ∅ ∈ Dl Q j u ω k := (mem_J Q j u hω hk).2 ⟨hSK, (OrbitApi.orbitC_isComplex _ _ (cK0 Q)).1, by
    unfold un; rw [Finset.biUnion_empty, Finset.image_empty, Finset.union_empty]; exact (hX Q hω hk false _).2 (mem_orb.1 hSK).2⟩
  obtain ⟨M, hM, hs⟩ := HXT6.exists_facet_superset h0
  obtain ⟨S', hS', H, hH, h1, rfl⟩ := (fac_Dl Q j u hω hk M).1 hM
  have h2 : S ⊆ S' := fun a ha => by
    have h3 := hs (Finset.mem_union_left _ (Finset.mem_map_of_mem _ ha))
    rcases Finset.mem_union.1 h3 with h4 | h4
    · exact (Finset.mem_map' _).1 h4
    · obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h4
      exact absurd hb.symm (dis01 Q a b (OrbitApi.mem_atoms_iff.1 ((mem_orb.1 hSK).1 a ha)).2.1)
  rw [fac_eq hS hS' h2]; exact ⟨H, hH, h1⟩

include hω hk in
/-- the row moves the facet `[a, b, r, g]` of `Ξ` to a facet with the labels moved by `R^j` -/
theorem T_fac {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hb : Lists Q.chi b) {r : Q.G} (hr : IsTrans Q.chi a b r) (g : Q.G) :
    ∃ g2 r2, IsTrans Q.chi (fun i => Rj (a i)) (fun i => Rj (b i)) r2 ∧ (∀ i, T0 ⟨a i, σ g (xv Q.chi (a i))⟩ = ⟨Rj (a i), σ g2 (xv Q.chi (Rj (a i)))⟩) ∧
      ∀ i, T0 ⟨b i, σ (g * r) (xv Q.chi (b i))⟩ = ⟨Rj (b i), σ (g2 * r2) (xv Q.chi (Rj (b i)))⟩ := by
  have h1 := ROTCM.Xi_row Q hω k hk (j, u) (Finset.mem_filter.1 (Fac_facet Q.cs Q.chi Q.irr hω hk ha hb hr g)).1
  obtain ⟨M, hM, hs⟩ := HXT6.exists_facet_superset h1
  obtain ⟨a2, b2, r2, g2, ha2, hb2, hr2, rfl⟩ := CLSTAB.facet_Fac Q.cs Q.chi Q.irr hω hk hM
  have ha' := lists_Rj Q.cs Q.chi Q.irr j ha
  have hb' := lists_Rj Q.cs Q.chi Q.irr j hb
  have h2 : ∀ i, (∃ m, a2 m = Rj (a i)) ∧ (T0 ⟨a i, σ g (xv Q.chi (a i))⟩).pt = σ g2 (xv Q.chi (Rj (a i))) := fun i => by
    have h3 := hs (Finset.mem_image_of_mem _ ((CLSTAB.mem_F Q.cs Q.chi (e := a i) (p := σ g (xv Q.chi (a i)))).2 ⟨⟨i, rfl⟩, rfl⟩))
    have h4 : (ROTCM.liftXi T0 ⟨false, ⟨a i, σ g (xv Q.chi (a i))⟩⟩ : XiVtx Q.B) = ⟨false, ⟨Rj (a i), (T0 ⟨a i, σ g (xv Q.chi (a i))⟩).pt⟩⟩ := by
      rw [← T_root Q j u ⟨a i, σ g (xv Q.chi (a i))⟩]; rfl
    rw [h4] at h3
    exact (CLSTAB.mem_F Q.cs Q.chi).1 h3
  have h2' : ∀ i, (∃ m, b2 m = Rj (b i)) ∧ (T0 ⟨b i, σ (g * r) (xv Q.chi (b i))⟩).pt = σ (g2 * r2) (xv Q.chi (Rj (b i))) := fun i => by
    have h3 := hs (Finset.mem_image_of_mem _ ((CLSTAB.mem_T Q.cs Q.chi (e := b i) (p := σ (g * r) (xv Q.chi (b i)))).2 ⟨⟨i, rfl⟩, rfl⟩))
    have h4 : (ROTCM.liftXi T0 ⟨true, ⟨b i, σ (g * r) (xv Q.chi (b i))⟩⟩ : XiVtx Q.B) = ⟨true, ⟨Rj (b i), (T0 ⟨b i, σ (g * r) (xv Q.chi (b i))⟩).pt⟩⟩ := by
      rw [← T_root Q j u ⟨b i, σ (g * r) (xv Q.chi (b i))⟩]; rfl
    rw [h4] at h3
    exact (CLSTAB.mem_T Q.cs Q.chi).1 h3
  obtain ⟨e, he⟩ := img_perm ha'.1 fun i => (h2 i).1
  obtain ⟨f, hf⟩ := img_perm hb'.1 fun i => (h2' i).1
  refine ⟨g2, r2, ?_, fun i => ?_, fun i => ?_⟩
  · rw [he, hf]; exact CLSTAB.trans_perm Q.cs Q.chi hr2 e f
  · rw [← (h2 i).2, ← T_root Q j u ⟨a i, σ g (xv Q.chi (a i))⟩]
  · rw [← (h2' i).2, ← T_root Q j u ⟨b i, σ (g * r) (xv Q.chi (b i))⟩]

/-- an invariant list, moved by the rotation, is a permutation of the list -/
theorem inv_perm {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (h : (Finset.univ.image a).image Rj = Finset.univ.image a) : ∃ e : Q.B ≃ Q.B, (fun i => Rj (a i)) = a ∘ e :=
  img_perm (lists_Rj Q.cs Q.chi Q.irr j ha).1 fun i => by
    have : Rj (a i) ∈ (Finset.univ.image a).image Rj := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
    rw [h] at this; obtain ⟨m, -, hm⟩ := Finset.mem_image.1 this; exact ⟨m, hm⟩

theorem vf_inv_of {a : Q.B → Q.B →₀ ℝ} {e : Q.B ≃ Q.B} (he : (fun i => Rj (a i)) = a ∘ e) {g : Q.G} (h : ∀ i, T0 ⟨a i, σ g (xv Q.chi (a i))⟩ = ⟨Rj (a i), σ g (xv Q.chi (Rj (a i)))⟩) :
    (vf Q.chi a g).image T0 = vf Q.chi a g := by
  have he' : ∀ i, Rj (a i) = a (e i) := fun i => congrFun he i
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rw [h i, he' i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (e i))
  · intro hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (e.symm i)), ?_⟩
    rw [h, he', Equiv.apply_symm_apply]

theorem vf_g_eq {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hi : (Finset.univ.image a).image Rj = Finset.univ.image a) {g g2 : Q.G} (hv : (vf Q.chi a g).image T0 = vf Q.chi a g)
    (h : ∀ i, T0 ⟨a i, σ g (xv Q.chi (a i))⟩ = ⟨Rj (a i), σ g2 (xv Q.chi (Rj (a i)))⟩) : g2 = g := by
  refine FANTRANS.basis_unique Q.cs Q.chi Q.irr (lists_Rj Q.cs Q.chi Q.irr j ha) fun i => ?_
  have h1 : T0 ⟨a i, σ g (xv Q.chi (a i))⟩ ∈ (vf Q.chi a g).image T0 := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [hv, h i] at h1
  exact ((mem_vf Q).1 h1).2

include hω hk in
/-- two invariant clusters: if one half of `[a, b, r, g]` is invariant, both are -/
theorem inv_both {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hb : Lists Q.chi b) (hai : (Finset.univ.image a).image Rj = Finset.univ.image a) (hbi : (Finset.univ.image b).image Rj = Finset.univ.image b)
    {r : Q.G} (hr : IsTrans Q.chi a b r) (g : Q.G) (h : (vf Q.chi a g).image T0 = vf Q.chi a g ∨ (vf Q.chi b (g * r)).image T0 = vf Q.chi b (g * r)) :
    (vf Q.chi a g).image T0 = vf Q.chi a g ∧ (vf Q.chi b (g * r)).image T0 = vf Q.chi b (g * r) := by
  obtain ⟨g2, r2, h1, h2, h3⟩ := T_fac Q j u hω hk ha hb hr g
  obtain ⟨e, he⟩ := inv_perm Q j ha hai
  obtain ⟨f, hf⟩ := inv_perm Q j hb hbi
  have hrr : r2 = r := by
    rw [he, hf] at h1
    refine CLSTAB.trans_uniq Q.cs Q.chi Q.irr ha hb ?_ hr
    have := CLSTAB.trans_perm Q.cs Q.chi h1 e.symm f.symm
    rwa [show (a ∘ e) ∘ e.symm = a from funext fun i => by simp, show (b ∘ f) ∘ f.symm = b from funext fun i => by simp] at this
  subst hrr
  have hgg : g2 = g := by
    rcases h with h | h
    · exact vf_g_eq Q j u ha hai h h2
    · exact mul_right_cancel (vf_g_eq Q j u hb hbi h h3)
  subst hgg
  exact ⟨vf_inv_of Q j u he h2, vf_inv_of Q j u hf h3⟩

include hω hk in
theorem vf_xi {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hb : Lists Q.chi b) {r : Q.G} (hr : IsTrans Q.chi a b r) (g : Q.G) :
    (vf Q.chi a g).image (XiVtx.mk false) ∪ (vf Q.chi b (g * r)).image (XiVtx.mk true) ∈ Xi Q.cs Q.chi ω k := by
  have h1 := (Finset.mem_filter.1 (Fac_facet Q.cs Q.chi Q.irr hω hk ha hb hr g)).1
  refine (cXi Q hω hk).2 _ h1 _ fun v hv => ?_
  rcases Finset.mem_union.1 hv with hv | hv
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact (CLSTAB.mem_F Q.cs Q.chi).2 ⟨⟨i, rfl⟩, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact (CLSTAB.mem_T Q.cs Q.chi).2 ⟨⟨i, rfl⟩, rfl⟩

include hω hk in

theorem sheet0 {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hb : Lists Q.chi b) (hai : (Finset.univ.image a).image Rj = Finset.univ.image a)
    (hbi : (Finset.univ.image b).image Rj = Finset.univ.image b) {g r : Q.G} (hSg : un S = vf Q.chi a g) (hr : IsTrans Q.chi a b r) :
    ∃ H ∈ facets (RotK Q j u), un H = vf Q.chi b (g * r) ∧ Jn e0 e1 S H ∈ Dl Q j u ω k := by
  have hSK := (Finset.mem_filter.1 hS).1
  have h1 := (inv_both Q j u hω hk ha hb hai hbi hr g (Or.inl (by rw [← hSg]; exact un_inv Q j u hSK))).2
  obtain ⟨H, hH, h2⟩ := ex_un Q j u (Finset.mem_filter.1 (vf_facet Q hb (g * r))).1 h1
  exact ⟨H, facet_of_vf Q j u hH hb h2, h2, (mem_J Q j u hω hk).2 ⟨hSK, hH, by rw [hSg, h2]; exact vf_xi Q hω hk ha hb hr g⟩⟩

include hω hk in

theorem sheet1 {H : Finset (AtomOf (CPFVtx Q.B))} (hH : H ∈ facets (RotK Q j u)) {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hb : Lists Q.chi b) (hai : (Finset.univ.image a).image Rj = Finset.univ.image a)
    (hbi : (Finset.univ.image b).image Rj = Finset.univ.image b) {g r : Q.G} (hHg : un H = vf Q.chi b (g * r)) (hr : IsTrans Q.chi a b r) :
    ∃ S ∈ facets (RotK Q j u), un S = vf Q.chi a g ∧ Jn e0 e1 S H ∈ Dl Q j u ω k := by
  have hHK := (Finset.mem_filter.1 hH).1
  have h1 := (inv_both Q j u hω hk ha hb hai hbi hr g (Or.inr (by rw [← hHg]; exact un_inv Q j u hHK))).1
  obtain ⟨S, hS, h2⟩ := ex_un Q j u (Finset.mem_filter.1 (vf_facet Q ha g)).1 h1
  exact ⟨S, facet_of_vf Q j u hS ha h2, h2, (mem_J Q j u hω hk).2 ⟨hS, hHK, by rw [hHg, h2]; exact vf_xi Q hω hk ha hb hr g⟩⟩

include hω hk in
/-- the second colour part over `[a, g]` is `[b, g r]` with the transition element `r` -/
theorem second {S H : Finset (AtomOf (CPFVtx Q.B))} (h : Jn e0 e1 S H ∈ Dl Q j u ω k) {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) {g : Q.G} (hSg : un S = vf Q.chi a g) :
    ∃ b r, Lists Q.chi b ∧ IsTrans Q.chi a b r ∧ un H ⊆ vf Q.chi b (g * r) := by
  obtain ⟨-, -, h1⟩ := (mem_J Q j u hω hk).1 h
  obtain ⟨M, hM, hs⟩ := HXT6.exists_facet_superset h1
  obtain ⟨a2, b2, r2, g2, ha2, hb2, hr2, rfl⟩ := CLSTAB.facet_Fac Q.cs Q.chi Q.irr hω hk hM
  have h2 : ∀ i, (∃ m, a2 m = a i) ∧ σ g (xv Q.chi (a i)) = σ g2 (xv Q.chi (a i)) := fun i =>
    (CLSTAB.mem_F Q.cs Q.chi).1 (hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by rw [hSg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  obtain rfl := FANTRANS.basis_unique Q.cs Q.chi Q.irr ha fun i => (h2 i).2
  obtain ⟨e, he⟩ := img_perm ha.1 fun i => (h2 i).1
  refine ⟨b2, r2, hb2, ?_, fun v hv => ?_⟩
  · rw [he]; exact CLSTAB.trans_perm Q.cs Q.chi hr2 e (Equiv.refl _)
  · have h3 := hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
    obtain ⟨h4, h5⟩ := (CLSTAB.mem_T Q.cs Q.chi (e := v.root) (p := v.pt)).1 h3
    exact (mem_vf Q).2 ⟨h4, h5⟩

theorem vf_eq {b b2 : Q.B → Q.B →₀ ℝ} (hb : Lists Q.chi b) (hb2 : Lists Q.chi b2) {g g2 : Q.G} (h : vf Q.chi b g ⊆ vf Q.chi b2 g2) : g = g2 ∧ ∃ e : Q.B ≃ Q.B, b = b2 ∘ e := by
  have h1 : ∀ i, (∃ m, b2 m = b i) ∧ σ g (xv Q.chi (b i)) = σ g2 (xv Q.chi (b i)) := fun i => (mem_vf Q).1 (h (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨FANTRANS.basis_unique Q.cs Q.chi Q.irr hb fun i => (h1 i).2, img_perm hb.1 fun i => (h1 i).1⟩

include hω hk in
theorem second' {S H : Finset (AtomOf (CPFVtx Q.B))} (h : Jn e0 e1 S H ∈ Dl Q j u ω k) {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hb : Lists Q.chi b) {g gh : Q.G} (hSg : un S = vf Q.chi a g) (hHg : un H = vf Q.chi b gh) :
    ∃ r, IsTrans Q.chi a b r ∧ gh = g * r := by
  obtain ⟨b2, r, hb2, hr, hs⟩ := second Q j u hω hk h ha hSg
  rw [hHg] at hs
  obtain ⟨h1, e, he⟩ := vf_eq Q hb hb2 hs
  exact ⟨r, by rw [he]; exact CLSTAB.trans_perm Q.cs Q.chi hr (Equiv.refl _) e, h1⟩

include hω hk in

theorem regular_point {z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)} (hz : z ∈ ROTCM.rowFix Q.chi {(j, u)}) (hreg : ∀ t : Q.G, Q.cs.IsReflection t → CLSTAB.act Q.cs t z ≠ z) :
    ∃ a b r g, ∃ y x : Q.B → ℝ, Lists Q.chi a ∧ Lists Q.chi b ∧ IsTrans Q.chi a b r ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ x i) ∧ z = CLSTAB.act Q.cs g (pt Q.cs Q.chi k a b r y x) ∧
      (Finset.univ.image a).image Rj = Finset.univ.image a ∧ (vf Q.chi a g).image T0 = vf Q.chi a g := by
  classical
  have hzT := (ROTCM.mem_rowFix Q {(j, u)} z).1 hz (j, u) rfl
  have hU := CLSTAB.unitProof_CLSTAB Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  obtain ⟨g, a, b, r, y, x, G, ha, hb, hr, hG, hy, hx, had, hzp⟩ := hU.1 z
  obtain ⟨R, hR, -⟩ := CLJUMP.dual_exists Q.cs Q.chi Q.irr ha
  have hq : ∀ i, ∑ m, G i m * x m = CLSTAB.Q Q.cs Q.chi a (vec b x) i := fun i => by
    rw [Q_vec]; exact Finset.sum_congr rfl fun m _ => by rw [col_win Q.cs Q.chi Q.irr ha hb hG, mul_comm]
  have hlast := (hU.2.2.2.2.2 a b r y x G R ha hb hr hG hR hy hx had).2.2.2
  have hne : ¬ ∃ i, y i = 0 ∧ ∑ m, G i m * x m = 0 := fun h0 => by
    obtain ⟨t, ht, ht2⟩ := hlast.1.2 h0
    refine hreg (g * t * g⁻¹) (ht.conj g) ?_
    rw [hzp, ← CLSTAB.act_mul, inv_mul_cancel_right, CLSTAB.act_mul, ht2]
  obtain ⟨g2, r2, hr2, hTa, hTb⟩ := T_fac Q j u hω hk ha hb hr g
  let a' : Q.B → Q.B →₀ ℝ := fun i => Rj (a i)
  let b' : Q.B → Q.B →₀ ℝ := fun i => Rj (b i)
  have ha' : Lists Q.chi a' := lists_Rj Q.cs Q.chi Q.irr j ha
  have hb' : Lists Q.chi b' := lists_Rj Q.cs Q.chi Q.irr j hb
  have hz2 : z = CLSTAB.act Q.cs g2 (pt Q.cs Q.chi k a' b' r2 y x) := by
    conv_lhs => rw [← hzT, hzp, CLSTAB.act_pt, map_add, map_sum, map_sum]
    rw [CLSTAB.act_pt]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← (ROTCM.ray_row Q.cs Q.chi k hk false (j, u) (F44.Vert.mk_mem_verts Q.cs Q.chi (mem_ap Q.cs Q.chi ha i) g)).1, hTa i]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← (ROTCM.ray_row Q.cs Q.chi k hk true (j, u) (F44.Vert.mk_mem_verts Q.cs Q.chi (mem_ap Q.cs Q.chi hb i) (g * r))).1, hTb i]
  obtain ⟨hψ, hφ⟩ := CLCHART.pt_wd Q.cs Q.chi Q.irr hω hk ha hb hr ha' hb' hr2 hy hx hy hx (hzp.symm.trans hz2)
  have hsupp : ∀ {a : Q.B → Q.B →₀ ℝ}, vec a y = vec a' y → Has a (vec a' y).support := fun {a} h2 e he => by
    by_contra hc; push Not at hc
    exact Finsupp.mem_support_iff.1 he (by rw [← h2]; exact vec_out y hc)
  have hpos : ∀ i, y i = 0 → 0 < CLSTAB.Q Q.cs Q.chi a (vec b x) i := fun i hi => by
    rw [← hq]
    exact lt_of_le_of_ne (had i hi) fun h' => hne ⟨i, hi, h'.symm⟩
  have him : Finset.univ.image a = Finset.univ.image a' := by
    refine adapted_uniq Q.cs Q.chi Q.irr (trop_vec Q.cs Q.chi hb hx) ha ha' (hsupp hψ) (hsupp rfl) (fun i hi => hpos i ?_) fun i hi => ?_
    · rw [Finsupp.notMem_support_iff, ← hψ, vec_apply ha.1] at hi; exact hi
    · rw [Finsupp.notMem_support_iff, vec_apply ha'.1] at hi
      have h2 : CLSTAB.Q Q.cs Q.chi a' (vec b x) i = CLSTAB.Q Q.cs Q.chi a (vec b x) i := by
        conv_lhs => rw [hφ]
        rw [Q_vec, Q_vec]
        exact Finset.sum_congr rfl fun m _ => by rw [col_Rj Q.cs Q.chi Q.irr j ha (mem_ap Q.cs Q.chi hb m)]
      rw [h2]; exact hpos i hi
  have hai : (Finset.univ.image a).image Rj = Finset.univ.image a := by rw [Finset.image_image]; exact him.symm
  obtain ⟨e, he⟩ := inv_perm Q j ha hai
  have hr2' : IsTrans Q.chi a b' r2 := by
    rw [he] at hr2
    have := CLSTAB.trans_perm Q.cs Q.chi hr2 e.symm (Equiv.refl _)
    rwa [show (a ∘ e) ∘ e.symm = a from funext fun i => by simp] at this
  have hpp : CLSTAB.act Q.cs g2 (pt Q.cs Q.chi k a' b' r2 y x) = CLSTAB.act Q.cs g2 (pt Q.cs Q.chi k a b r y x) := by
    rw [CLCHART.pt_vec, CLCHART.pt_vec, ← hψ, ← hφ]
    congr 1
    refine Finsupp.sum_congr fun d hd => ?_
    have hd' := Finsupp.mem_support_iff.1 hd
    obtain ⟨m, hm⟩ : ∃ m, b m = d := by by_contra hc; push Not at hc; exact hd' (vec_out x hc)
    obtain ⟨m', hm'⟩ : ∃ m, b' m = d := by by_contra hc; push Not at hc; exact hd' (by rw [hφ]; exact vec_out x hc)
    have h3 := trans_pt Q.cs Q.chi Q.irr ha hb hb' hr hr2' (hm.trans hm'.symm)
    rw [hm, hm'] at h3
    rw [CLJUMP.mul_ap, CLJUMP.mul_ap, h3]
  have hgg : g2 = g := by
    by_contra hc
    refine hne (hlast.2.1 ⟨g2⁻¹ * g, fun h' => hc (inv_mul_eq_one.1 h'), ?_⟩)
    rw [CLSTAB.act_mul, ← hzp, hz2, hpp, ← CLSTAB.act_mul, inv_mul_cancel]
    unfold CLSTAB.act; rw [LinearMap.prodMap_apply, map_one]; rfl
  subst hgg
  exact ⟨a, b, r, g2, y, x, ha, hb, hr, hy, hx, hzp, hai, vf_inv_of Q j u he hTa⟩

include hω hk in

theorem reg_fac (hR : RegularRow Q j u) {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) :
    ∃ a g, Lists Q.chi a ∧ (Finset.univ.image a).image Rj = Finset.univ.image a ∧ un S = vf Q.chi a g := by
  classical
  have hSK := (Finset.mem_filter.1 hS).1
  obtain ⟨H, hH, hJ⟩ := ext_fac Q j u hω hk hS
  have hJf := (fac_Dl Q j u hω hk _).2 ⟨S, hS, H, hH, hJ, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = Jn e0 e1 S H := ⟨_, rfl⟩
  rw [← hMd] at hJ hJf
  have hF := dl_fan Q j u hω hk
  obtain ⟨ρ', hF', hρ'⟩ := top_fan hF
  let 𝒮 : Finset (Submodule ℝ (ROTCM.rowFix Q.chi {(j, u)})) := by
    haveI := Fintype.ofFinite Q.G
    exact (Finset.univ.filter fun t : Q.G => Q.cs.IsReflection t).image fun t => LinearMap.ker ((CLSTAB.act Q.cs t - 1) ∘ₗ (ROTCM.rowFix Q.chi {(j, u)}).subtype)
  have hmem : ∀ s, s ∈ 𝒮 ↔ ∃ t : Q.G, Q.cs.IsReflection t ∧ LinearMap.ker ((CLSTAB.act Q.cs t - 1) ∘ₗ (ROTCM.rowFix Q.chi {(j, u)}).subtype) = s := fun s => by simp [𝒮]
  obtain ⟨v0, hv0, hv0r⟩ := hR
  obtain ⟨l, hl, hls⟩ := CLSTAB.cone_avoid (U := ↥(ROTCM.rowFix Q.chi {(j, u)})) (ρ := ρ') (c := M) (CLSTAB.span_f hF' hJf) 𝒮 fun s hs h => by
    obtain ⟨t, ht, rfl⟩ := (hmem s).1 hs
    have h1 : (⟨v0, hv0⟩ : ROTCM.rowFix Q.chi {(j, u)}) ∈ LinearMap.ker ((CLSTAB.act Q.cs t - 1) ∘ₗ (ROTCM.rowFix Q.chi {(j, u)}).subtype) := h ▸ Submodule.mem_top
    exact hv0r t ht (sub_eq_zero.1 (LinearMap.mem_ker.1 h1))
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ b ∈ M, l b • ρ' b := ⟨_, rfl⟩
  have hzreg : ∀ t : Q.G, Q.cs.IsReflection t → CLSTAB.act Q.cs t z.1 ≠ z.1 := fun t ht h => by
    refine hls _ ((hmem _).2 ⟨t, ht, rfl⟩) ?_
    rw [← hz]; exact LinearMap.mem_ker.2 (sub_eq_zero.2 h)
  obtain ⟨a, b, r, g, y, x, ha, hb, hr, hy, hx, hzp, hai, hvi⟩ := regular_point Q j u hω hk z.2 hzreg
  refine ⟨a, g, ha, hai, ?_⟩
  -- the carrier of `z`
  have hatom := (mem_orb.1 hJ).1
  have hMX := (mem_orb.1 hJ).2
  have hd : Set.PairwiseDisjoint (M : Set (AtomOf (XiVtx Q.B))) AtomOf.val := ROTCM.disj (𝒯 := {ROTCM.liftXi T0}) (cXi Q hω hk) fun O hO => Finset.mem_map.2 ⟨O.val, atS.2 (hatom O hO), rfl⟩
  have hz1 : z.1 = ∑ v ∈ M.biUnion AtomOf.val, (if v ∈ M.biUnion AtomOf.val then ROTCM.cf M l v else 0) • xiRay Q.chi k v := by
    rw [hz, Submodule.coe_sum, Finset.sum_congr rfl fun b hb => by rw [Submodule.coe_smul, hρ' M hJ b hb], ROTCM.sum_cf hd]
    exact Finset.sum_congr rfl fun v hv => by rw [ite_eq_left hv]
  have hcf : ∀ v ∈ M.biUnion AtomOf.val, 0 < ROTCM.cf M l v := fun v hv => by
    obtain ⟨O, hO, hvO⟩ := Finset.mem_biUnion.1 hv
    rw [ROTCM.cf_eq hd l hO hvO]; exact hl O
  have hFac := (Finset.mem_filter.1 (Fac_facet Q.cs Q.chi Q.irr hω hk ha hb hr g)).1
  have hcone : z.1 ∈ coneOf (xiRay Q.chi k) (Fac Q.cs Q.chi a b r g) := by
    obtain ⟨m, hm, hms, -, -⟩ := CLSTAB.pt_sum Q.cs Q.chi (k := k) (a := a) (b := b) (r := r) g hy hx
    rw [hzp, hms]; exact ⟨m, fun p _ => hm p, rfl⟩
  have hsub : un S ⊆ vf Q.chi a g := fun v hv => by
    have h1 : (⟨false, v⟩ : XiVtx Q.B) ∈ M.biUnion AtomOf.val := by
      show _ ∈ un M
      rw [hMd, un_J]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
    have h2 := CLSTAB.fan_min (xiFan Q.cs Q.chi Q.irr hω hk) hMX hFac (l := fun v => if v ∈ M.biUnion AtomOf.val then ROTCM.cf M l v else 0)
      (fun v => by split_ifs with h; exacts [(hcf v h).le, le_rfl]) (hz1 ▸ hcone) h1 (by rw [ite_eq_left h1]; exact hcf _ h1)
    obtain ⟨h3, h4⟩ := (CLSTAB.mem_F Q.cs Q.chi (e := v.root) (p := v.pt)).1 h2
    exact (mem_vf Q).2 ⟨h3, h4⟩
  obtain ⟨S', hS', hSg⟩ := ex_un Q j u (Finset.mem_filter.1 (vf_facet Q ha g)).1 hvi
  rw [(Finset.mem_filter.1 hS).2 S' hS' (un_sub Q j u hSK hS' (hSg ▸ hsub)), hSg]

end Row

end LAMPOLY

-- Part 12

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! A regular row satisfies the conditions of the abstract theorem. -/

namespace LAMPOLY

open F1 F16 F74 F18
open HXT41 (levIdx)
open FANCHAR (Lists mem_ap)
open CLSTAB (Q_vec col col_win vec Has)
open CLJUMP (IsTrans)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the shelling orders of two complexes that a map of the vertices identifies -/
theorem Shells.pull {α β : Type*} [LinearOrder α] [LinearOrder β] {K : Finset (Finset α)} {K' : Finset (Finset β)} (f : α → β) (hi : ∀ H ∈ facets K, ∀ H' ∈ facets K, ∀ a ∈ H, ∀ a' ∈ H', f a = f a' → a = a')
    (hf : ∀ H ∈ facets K, H.image f ∈ facets K') (hs : ∀ F ∈ facets K', ∃ H ∈ facets K, H.image f = F) {t : Finset β → ℕ} (ht : Shells K' t) : Shells K fun H => t (H.image f) := by
  have hsub : ∀ H ∈ facets K, ∀ H' ∈ facets K, H.image f ⊆ H'.image f → H ⊆ H' := fun H hH H' hH' h a ha => by
    obtain ⟨a', ha', he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f ha))
    rwa [hi H hH H' hH' a ha a' ha' he.symm]
  refine ⟨fun H hH H' hH' h => ?_, fun M hM M' hM' hlt => ?_⟩
  · have h1 := ht.1 (hf H hH) (hf H' hH') h
    exact (hsub H hH H' hH' h1.le).antisymm (hsub H' hH' H hH h1.ge)
  · obtain ⟨F, hF, h1, h2, m, hm, h3⟩ := ht.2 _ (hf M hM) _ (hf M' hM') hlt
    obtain ⟨M'', hM'', rfl⟩ := hs F hF
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
    have hin : ∀ y ∈ M, f y ∈ M''.image f → y ∈ M'' := fun y hy h => by
      obtain ⟨z, hz, he⟩ := Finset.mem_image.1 h
      rwa [hi M hM M'' hM'' y hy z hz he.symm]
    refine ⟨M'', hM'', h1, fun y hy => ?_, x, hx, ?_⟩
    · obtain ⟨y1, y2⟩ := Finset.mem_inter.1 hy
      exact hin y y2 (h2 (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem f y1, Finset.mem_image_of_mem f y2⟩))
    · ext y
      rw [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨y1, y2⟩
        have h4 : f y ∈ M''.image f ∩ M.image f := Finset.mem_inter.2 ⟨Finset.mem_image_of_mem f y1, Finset.mem_image_of_mem f y2⟩
        rw [h3] at h4
        exact ⟨fun h => (Finset.mem_erase.1 h4).1 (h ▸ rfl), y2⟩
      · rintro ⟨y1, y2⟩
        have h4 : f y ∈ (M.image f).erase (f x) := Finset.mem_erase.2 ⟨fun h => y1 (hi M hM M hM y y2 x hx h), Finset.mem_image_of_mem f y2⟩
        rw [← h3] at h4
        exact ⟨hin y y2 (Finset.mem_inter.1 h4).1, y2⟩

/-- the orbit of the labels of an atom -/
noncomputable def lab {B : Type} [DecidableEq B] (A : AtomOf (CPFVtx B)) : AtomOf (B →₀ ℝ) := ⟨A.val.image CPFVtx.root⟩

section Embed

variable {B : Type}

/-- the second copy of the atoms; it is `atomEmb true` on the atoms that are not empty -/
noncomputable def e1x : AtomOf (CPFVtx B) ↪ AtomOf (XiVtx B) where
  toFun A := open Classical in if A.val.Nonempty then F74.RowIso.atomEmb true A else ⟨{⟨false, ⟨0, 0⟩⟩, ⟨true, ⟨0, 0⟩⟩}⟩
  inj' := by
    classical
    intro A A' h
    have hno : ∀ C : AtomOf (CPFVtx B), F74.RowIso.atomEmb true C ≠ ⟨{⟨false, ⟨0, 0⟩⟩, ⟨true, ⟨0, 0⟩⟩}⟩ := fun C hC => by
      have h1 : (⟨false, ⟨0, 0⟩⟩ : XiVtx B) ∈ (F74.RowIso.atomEmb true C).val := by rw [hC]; exact Finset.mem_insert_self _ _
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h1
      exact Bool.false_ne_true (congrArg XiVtx.half hw).symm
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · exact (F74.RowIso.atomEmb true).injective h
    · exact absurd h (hno A)
    · exact absurd h.symm (hno A')
    · exact congrArg AtomOf.mk ((Finset.not_nonempty_iff_eq_empty.1 h1).trans (Finset.not_nonempty_iff_eq_empty.1 h2).symm)

theorem e1x_eq {A : AtomOf (CPFVtx B)} (h : A.val.Nonempty) : e1x A = F74.RowIso.atomEmb true A := by
  show (open Classical in if A.val.Nonempty then F74.RowIso.atomEmb true A else _) = _
  rw [ite_eq_left h]

theorem e01 (a b : AtomOf (CPFVtx B)) : F74.RowIso.atomEmb false a ≠ e1x b := fun h => by
  classical
  have h1 : ∀ v ∈ (F74.RowIso.atomEmb false a).val, v.half = false := fun v hv => by obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv; rfl
  rw [h] at h1
  by_cases hb : b.val.Nonempty
  · obtain ⟨v, hv⟩ := hb
    have := h1 ⟨true, v⟩ (by rw [e1x_eq ⟨v, hv⟩]; exact Finset.mem_image_of_mem _ hv)
    exact Bool.false_ne_true this.symm
  · have h2 : e1x b = ⟨{⟨false, ⟨0, 0⟩⟩, ⟨true, ⟨0, 0⟩⟩}⟩ := by
      show (open Classical in if b.val.Nonempty then F74.RowIso.atomEmb true b else _) = _
      rw [ite_eq_right hb]
    have := h1 ⟨true, ⟨0, 0⟩⟩ (by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Bool.false_ne_true this.symm

end Embed

section Row

variable (Q : CoxFactor) (j : ℕ) (u : Q.G)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "T0" => ROTCM.rowT Q.chi (j, u)
local notation "Rj" => (Rphi Q.chi)^[j]
local notation "e0" => F74.RowIso.atomEmb (B := Q.B) false
local notation "e1" => F74.RowIso.atomEmb (B := Q.B) true
local notation "e2" => e1x (B := Q.B)

theorem Jx {S H : Finset (AtomOf (CPFVtx Q.B))} (hH : H ∈ RotK Q j u) : Jn e0 e2 S H = Jn e0 e1 S H := by
  unfold Jn
  congr 1
  rw [Finset.map_eq_image, Finset.map_eq_image]
  exact Finset.image_congr fun A hA => e1x_eq (OrbitApi.mem_atoms_iff.1 ((mem_orb.1 hH).1 A hA)).2.1

variable {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)

theorem cRot : IsComplex (RotK Q j u) := OrbitApi.orbitC_isComplex _ _ (cK0 Q)

include hω hk in
theorem cDl : IsComplex (Dl Q j u ω k) := (dl_fan Q j u hω hk).1

theorem facRot {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) : S ∈ RotK Q j u := (Finset.mem_filter.1 hS).1

include hω hk in
/-- the row as a two-coloured sphere -/
theorem row0 : Row0 (RotK Q j u) (Dl Q j u ω k) e0 e2 := by
  obtain ⟨ρ', hF, -⟩ := top_fan (dl_fan Q j u hω hk)
  refine ⟨e01, cRot Q j u, cDl Q j u hω hk, fun M => ?_, fun S hS S' hS' => ?_, fun S hS => ?_, fan_thin hF, fan_closed hF, fan_conn hF⟩
  · rw [fac_Dl Q j u hω hk]
    constructor <;> rintro ⟨S, hS, H, hH, h1, h2⟩
    · exact ⟨S, hS, H, hH, by rw [Jx Q j u (facRot Q j u hH)]; exact h1, by rw [Jx Q j u (facRot Q j u hH)]; exact h2⟩
    · rw [Jx Q j u (facRot Q j u hH)] at h1 h2; exact ⟨S, hS, H, hH, h1, h2⟩
  · have := card_facK Q j u hS; have := card_facK Q j u hS'; omega
  · obtain ⟨H, hH, h⟩ := ext_fac Q j u hω hk hS
    exact ⟨H, hH, by rw [Jx Q j u (facRot Q j u hH)]; exact h⟩

theorem un_eq {S S' : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) (hS' : S' ∈ RotK Q j u) (h : un S = un S') : S = S' := (un_sub Q j u hS hS' h.le).antisymm (un_sub Q j u hS' hS h.ge)

theorem un_lab (S : Finset (AtomOf (CPFVtx Q.B))) : un (S.image lab) = (un S).image CPFVtx.root := by
  ext d
  simp only [un, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hd⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
    exact ⟨v, ⟨A, hA, hv⟩, rfl⟩
  · rintro ⟨v, ⟨A, hA, hv⟩, rfl⟩
    exact ⟨lab A, ⟨A, hA, rfl⟩, Finset.mem_image_of_mem _ hv⟩

theorem root_vf (a : Q.B → Q.B →₀ ℝ) (g : Q.G) : (vf Q.chi a g).image CPFVtx.root = Finset.univ.image a := by
  unfold vf; rw [Finset.image_image]; rfl

theorem cGa : IsComplex (gammaC Q.chi) := F16.CpfApi.gammaC_isComplex Q.cs Q.chi

/-- the labels of an atom of the row are an orbit of labels -/
theorem lab_atom {A : AtomOf (CPFVtx Q.B)} (hA : A.val ∈ atoms (cpf Q.cs Q.chi) T0) : (lab A).val ∈ atoms (gammaC Q.chi) Rj := by
  obtain ⟨h1, h2, h3, h4⟩ := OrbitApi.mem_atoms_iff.1 hA
  obtain ⟨p, hp, hsp⟩ := F74.Act.exists_facet_cpf Q.cs Q.chi h1
  obtain ⟨C, hC, w, rfl⟩ := (F74.Act.mem_facets_cpf_iff Q.cs Q.chi p).1 hp
  refine OrbitApi.mem_atoms_iff.2 ⟨(cGa Q).2 _ hC.1 _ fun d hd => ?_, h2.image _, ?_, fun t ht hts htn htT => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hsp hv)
    exact hx
  · show (A.val.image CPFVtx.root).image Rj = A.val.image CPFVtx.root
    conv_rhs => rw [← h3]
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (T_root Q j u v).symm
  · have h5 := h4 (A.val.filter fun v => v.root ∈ t) ((cK0 Q).2 _ h1 _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _) (by
      obtain ⟨d, hd⟩ := htn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hts hd)
      exact ⟨v, Finset.mem_filter.2 ⟨hv, hd⟩⟩) (OrbitApi.image_eq_of_subset h3 (Finset.filter_subset _ _) fun v hv => by
        obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
        refine Finset.mem_filter.2 ⟨OrbitApi.mem_of_image_eq h3 v1, ?_⟩
        rw [T_root, ← htT]; exact Finset.mem_image_of_mem _ v2)
    refine hts.antisymm fun d hd => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
    rw [← h5] at hv; exact (Finset.mem_filter.1 hv).2

theorem lab_face {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (h : (un S).image CPFVtx.root ⊆ Finset.univ.image a) : S.image lab ∈ Lam Q.cs Q.chi j := by
  refine mem_orb.2 ⟨fun O hO => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hO
    exact lab_atom Q j u ((mem_orb.1 hS).1 A hA)
  · change un (S.image lab) ∈ _
    rw [un_lab]; exact (cGa Q).2 _ ha.2.1 _ h

theorem lam_sub {F F' : Finset (AtomOf (Q.B →₀ ℝ))} (hF : F ∈ Lam Q.cs Q.chi j) (hF' : F' ∈ Lam Q.cs Q.chi j) (h : un F ⊆ un F') : F ⊆ F' := fun O hO => by
  have h1 := (mem_orb.1 hF).1 O hO
  obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.1 h1).2.1
  obtain ⟨O', hO', hv'⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨O, hO, hv⟩))
  rw [atom_eq (cGa Q) h1 ((mem_orb.1 hF').1 O' hO') hv hv']; exact hO'

theorem lab_fac {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ RotK Q j u) {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) {g : Q.G} (h : un S = vf Q.chi a g) : S.image lab ∈ facets (Lam Q.cs Q.chi j) := by
  have h0 : (un S).image CPFVtx.root = Finset.univ.image a := by rw [h, root_vf]
  have h1 := lab_face Q j u hS ha h0.le
  refine Finset.mem_filter.2 ⟨h1, fun F hF hs => hs.antisymm (lam_sub Q j hF h1 ?_)⟩
  rw [un_lab, h0]
  have h2 := (Finset.mem_filter.1 (CLSTAB.cluster_fac Q.cs Q.chi ha.2)).2 (un F) (mem_orb.1 hF).2 (by rw [← h0, ← un_lab]; exact Finset.biUnion_subset_biUnion_of_subset_left _ hs)
  exact h2.ge

include hω hk in
/-- two second colour vertices over the same facet `S` with the same label are equal -/
theorem pt_uniq {S H H' : Finset (AtomOf (CPFVtx Q.B))} (h : Jn e0 e1 S H ∈ Dl Q j u ω k) (h' : Jn e0 e1 S H' ∈ Dl Q j u ω k) {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) {g : Q.G} (hSg : un S = vf Q.chi a g)
    {v v' : CPFVtx Q.B} (hv : v ∈ un H) (hv' : v' ∈ un H') (hr : v.root = v'.root) : v = v' := by
  obtain ⟨b, r, hb, hbr, hs⟩ := second Q j u hω hk h ha hSg
  obtain ⟨b', r', hb', hbr', hs'⟩ := second Q j u hω hk h' ha hSg
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 (hs hv)
  obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 (hs' hv')
  have h1 := trans_pt Q.cs Q.chi Q.irr ha hb hb' hbr hbr' hr
  have h2 : b m = b' m' := hr
  rw [CLJUMP.mul_ap, CLJUMP.mul_ap, h1, h2]

include hω hk in
theorem lab_uniq {S H H' : Finset (AtomOf (CPFVtx Q.B))} (h : Jn e0 e1 S H ∈ Dl Q j u ω k) (h' : Jn e0 e1 S H' ∈ Dl Q j u ω k) {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) {g : Q.G} (hSg : un S = vf Q.chi a g)
    {A A' : AtomOf (CPFVtx Q.B)} (hA : A ∈ H) (hA' : A' ∈ H') (hr : lab A = lab A') : A = A' := by
  have h1 := (mem_orb.1 ((mem_J Q j u hω hk).1 h).2.1).1 A hA
  have h2 := (mem_orb.1 ((mem_J Q j u hω hk).1 h').2.1).1 A' hA'
  obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.1 h1).2.1
  have h3 : v.root ∈ (lab A').val := hr ▸ Finset.mem_image_of_mem _ hv
  obtain ⟨v', hv', he⟩ := Finset.mem_image.1 h3
  obtain rfl := pt_uniq Q j u hω hk h h' ha hSg (Finset.mem_biUnion.2 ⟨A, hA, hv⟩) (Finset.mem_biUnion.2 ⟨A', hA', hv'⟩) he.symm
  exact atom_eq (cK0 Q) h1 h2 hv hv'

include hω hk in
/-- each facet of `Lam` comes from a cone over `S` -/
theorem lab_surj {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) {a : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hai : (Finset.univ.image a).image Rj = Finset.univ.image a) {g : Q.G}
    (hSg : un S = vf Q.chi a g) (hreg : RegularRow Q j u) {F : Finset (AtomOf (Q.B →₀ ℝ))} (hF : F ∈ facets (Lam Q.cs Q.chi j)) : ∃ H ∈ facets (RotK Q j u), Jn e0 e1 S H ∈ Dl Q j u ω k ∧ H.image lab = F := by
  classical
  have hSK := facRot Q j u hS
  have hFL := (Finset.mem_filter.1 hF).1
  obtain ⟨D, hD⟩ : ∃ D, D = un F := ⟨_, rfl⟩
  have hDg : D ∈ gammaC Q.chi := hD ▸ (mem_orb.1 hFL).2
  have hDi : D.image Rj = D := by
    rw [hD]; unfold un; rw [Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun O hO => (OrbitApi.mem_atoms_iff.1 ((mem_orb.1 hFL).1 O hO)).2.2.1
  obtain ⟨b, hb, hDb⟩ := CLSTAB.list_of_face Q.cs Q.chi hDg
  obtain ⟨r, hr, -⟩ := CLJUMP.trans_exists Q.cs Q.chi Q.irr ha hb
  obtain ⟨g2, r2, k1, k2, k3⟩ := T_fac Q j u hω hk ha hb hr g
  obtain rfl := vf_g_eq Q j u ha hai (by rw [← hSg]; exact un_inv Q j u hSK) k2
  obtain ⟨e, he⟩ := inv_perm Q j ha hai
  have hr2' : IsTrans Q.chi a (fun i => Rj (b i)) r2 := by
    rw [he] at k1
    have := CLSTAB.trans_perm Q.cs Q.chi k1 e.symm (Equiv.refl _)
    rwa [show (a ∘ e) ∘ e.symm = a from funext fun i => by simp] at this
  let P : Finset (CPFVtx Q.B) := D.image fun d => ⟨d, σ (g2 * r) (xv Q.chi d)⟩
  have hPv : P ⊆ vf Q.chi b (g2 * r) := fun v hv => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hv
    exact (mem_vf Q).2 ⟨hDb d hd, rfl⟩
  have hTP : ∀ d ∈ D, T0 ⟨d, σ (g2 * r) (xv Q.chi d)⟩ = ⟨Rj d, σ (g2 * r) (xv Q.chi (Rj d))⟩ := fun d hd => by
    obtain ⟨m, rfl⟩ := hDb d hd
    obtain ⟨m', hm'⟩ := hDb (Rj (b m)) (hDi ▸ Finset.mem_image_of_mem _ hd)
    have h1 := trans_pt Q.cs Q.chi Q.irr ha hb (lists_Rj Q.cs Q.chi Q.irr j hb) hr hr2' (m := m') (m' := m) hm'
    rw [hm'] at h1
    rw [k3 m, CLJUMP.mul_ap, CLJUMP.mul_ap, h1]
  have hPi : P.image T0 = P := by
    show (D.image _).image T0 = D.image _
    rw [Finset.image_image]
    conv_rhs => rw [← hDi, Finset.image_image]
    exact Finset.image_congr fun d hd => hTP d hd
  obtain ⟨H1, hH1, hH1P⟩ := ex_un Q j u ((cK0 Q).2 _ (Finset.mem_filter.1 (vf_facet Q hb (g2 * r))).1 _ hPv) hPi
  have hJ1 : Jn e0 e1 S H1 ∈ Dl Q j u ω k := (mem_J Q j u hω hk).2 ⟨hSK, hH1, (cXi Q hω hk).2 _ (vf_xi Q hω hk ha hb hr g2) _ (by
    rw [hSg, hH1P]; exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_subset_image hPv))⟩
  have R0 := row0 Q j u hω hk
  rw [← Jx Q j u hH1] at hJ1
  obtain ⟨M, hM, hs⟩ := HXT6.exists_facet_superset hJ1
  obtain ⟨H, hH, h1, rfl, h2⟩ := R0.nb1 hS hM hs
  rw [Jx Q j u (facRot Q j u hH)] at h1
  refine ⟨H, hH, h1, ?_⟩
  obtain ⟨b', g', hb', -, hHg⟩ := reg_fac Q j u hω hk hreg hH
  have h3 := (Finset.mem_filter.1 (lab_fac Q j u (facRot Q j u hH) hb' hHg)).1
  refine (((Finset.mem_filter.1 hF).2 _ h3 (lam_sub Q j hFL h3 ?_))).symm
  rw [← hD, un_lab]
  intro d hd
  have h4 : (⟨d, σ (g2 * r) (xv Q.chi d)⟩ : CPFVtx Q.B) ∈ un H := Finset.biUnion_subset_biUnion_of_subset_left _ h2 (by change _ ∈ un H1; rw [hH1P]; exact Finset.mem_image_of_mem _ hd)
  exact Finset.mem_image.2 ⟨_, h4, rfl⟩

/-! ### The sides -/

open Classical in
/-- true if all labels of `H` have coordinates `≥ 0` in `S` at the labels of `A` -/
noncomputable def sd (S : Finset (AtomOf (CPFVtx Q.B))) (A : AtomOf (CPFVtx Q.B)) (H : Finset (AtomOf (CPFVtx Q.B))) : Bool :=
  decide (∀ a, Lists Q.chi a → Finset.univ.image a = (un S).image CPFVtx.root → ∀ i, a i ∈ (lab A).val → ∀ v ∈ un H, 0 ≤ col Q.cs Q.chi a v.root i)

theorem sd_iff {S H : Finset (AtomOf (CPFVtx Q.B))} {A : AtomOf (CPFVtx Q.B)} {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) {g h : Q.G} (hSg : un S = vf Q.chi a g) (hHg : un H = vf Q.chi b h) :
    sd Q S A H = true ↔ ∀ i, a i ∈ (lab A).val → ∀ m, 0 ≤ col Q.cs Q.chi a (b m) i := by
  classical
  unfold sd
  rw [decide_eq_true_iff]
  constructor
  · intro h1 i hi m
    exact h1 a ha (by rw [hSg, root_vf]) i hi ⟨b m, σ h (xv Q.chi (b m))⟩ (by rw [hHg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ m))
  · intro h1 a' ha' him i hi v hv
    rw [hSg, root_vf] at him
    obtain ⟨e, he⟩ := L73W.same_image_perm ha'.1 him
    have he' : a' = a ∘ e := funext he
    rw [hHg] at hv
    obtain ⟨⟨m, hm⟩, -⟩ := (mem_vf Q).1 hv
    rw [he', col_perm Q.cs Q.chi Q.irr ha, ← hm]
    exact h1 (e i) (he i ▸ hi) m

/-- the sum of a row -/
noncomputable def qs (a b : Q.B → Q.B →₀ ℝ) (i : Q.B) : ℝ := ∑ m, col Q.cs Q.chi a (b m) i

theorem row_inv {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hai : (Finset.univ.image a).image Rj = Finset.univ.image a) (hb : Lists Q.chi b) (hbi : (Finset.univ.image b).image Rj = Finset.univ.image b) :
    ∃ e f : Q.B ≃ Q.B, (∀ i, Rj (a i) = a (e i)) ∧ ∀ i m, col Q.cs Q.chi a (b (f m)) (e i) = col Q.cs Q.chi a (b m) i := by
  obtain ⟨e, he, hc⟩ := col_inv Q.cs Q.chi Q.irr ha hai
  obtain ⟨f, hf⟩ := inv_perm Q j hb hbi
  refine ⟨e, f, he, fun i m => ?_⟩
  rw [← hc (b m) (mem_ap Q.cs Q.chi hb m) i]
  congr 1; exact (congrFun hf m).symm

theorem orb_sgn {a b : Q.B → Q.B →₀ ℝ} (ha : Lists Q.chi a) (hai : (Finset.univ.image a).image Rj = Finset.univ.image a) (hb : Lists Q.chi b) (hbi : (Finset.univ.image b).image Rj = Finset.univ.image b)
    {O : Finset (Q.B →₀ ℝ)} (hO : O ∈ atoms (gammaC Q.chi) Rj) (hOa : O ⊆ Finset.univ.image a) :
    ((∀ i, a i ∈ O → ∀ m, 0 ≤ col Q.cs Q.chi a (b m) i) ∨ ∀ i, a i ∈ O → ∀ m, col Q.cs Q.chi a (b m) i ≤ 0) ∧ ∀ i i', a i ∈ O → a i' ∈ O → qs Q a b i = qs Q a b i' := by
  obtain ⟨e, f, he, hef⟩ := row_inv Q j ha hai hb hbi
  have hstep : ∀ P : Q.B → Prop, (∀ i, P i → P (e i)) → ∀ i0, a i0 ∈ O → P i0 → ∀ i, a i ∈ O → P i := fun P hP i0 hi0 h0 i hi => by
    refine atom_ind (cGa Q) hO (fun d => ∀ i, a i = d → P i) (fun d hd h i hi => ?_) hi0 (fun i hi => by rw [ha.1 hi]; exact h0) (a i) hi i rfl
    obtain ⟨i1, -, rfl⟩ := Finset.mem_image.1 (hOa hd)
    rw [he] at hi
    rw [ha.1 hi]; exact hP i1 (h i1 rfl)
  constructor
  · obtain ⟨d, hd⟩ := (OrbitApi.mem_atoms_iff.1 hO).2.1
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.1 (hOa hd)
    refine (row_sgn Q.cs Q.chi Q.irr ha hb i0).imp (fun h => ?_) fun h => ?_
    · exact hstep (fun i => ∀ m, 0 ≤ col Q.cs Q.chi a (b m) i) (fun i hi m => by have := hef i (f.symm m); rw [Equiv.apply_symm_apply] at this; rw [this]; exact hi _) i0 hd h
    · exact hstep (fun i => ∀ m, col Q.cs Q.chi a (b m) i ≤ 0) (fun i hi m => by have := hef i (f.symm m); rw [Equiv.apply_symm_apply] at this; rw [this]; exact hi _) i0 hd h
  · intro i i' hi hi'
    refine (hstep (fun x => qs Q a b x = qs Q a b i) (fun x hx => ?_) i hi rfl i' hi').symm
    rw [← hx]; unfold qs
    rw [← Equiv.sum_comp f]
    exact Finset.sum_congr rfl fun m _ => hef x m

theorem lab_in {S : Finset (AtomOf (CPFVtx Q.B))} {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ S) {a : Q.B → Q.B →₀ ℝ} {g : Q.G} (hSg : un S = vf Q.chi a g) : (lab A).val ⊆ Finset.univ.image a := fun d hd => by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
  rw [← root_vf Q a g, ← hSg]; exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨A, hA, hv⟩)

include hω hk in

theorem side_row (hreg : RegularRow Q j u) {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) {A : AtomOf (CPFVtx Q.B)} (hA : A ∈ S) {H1 H2 : Finset (AtomOf (CPFVtx Q.B))} (hH1 : H1 ∈ facets (RotK Q j u)) (hH2 : H2 ∈ facets (RotK Q j u))
    (j1 : Jn e0 e1 S H1 ∈ Dl Q j u ω k) (j2 : Jn e0 e1 S H2 ∈ Dl Q j u ω k) (hsd : sd Q S A H1 = sd Q S A H2) {S1 S2 : Finset (AtomOf (CPFVtx Q.B))} (hS1 : S1 ∈ facets (RotK Q j u)) (hS2 : S2 ∈ facets (RotK Q j u))
    (d1 : S1 ≠ S) (d2 : S2 ≠ S) (s1 : S.erase A ⊆ S1) (s2 : S.erase A ⊆ S2) (j3 : Jn e0 e1 S1 H1 ∈ Dl Q j u ω k) (j4 : Jn e0 e1 S2 H2 ∈ Dl Q j u ω k) : S1 = S2 := by
  classical
  have R0 := row0 Q j u hω hk
  obtain ⟨a, g, ha, hai, hSg⟩ := reg_fac Q j u hω hk hreg hS
  obtain ⟨b1, h1, hb1, hb1i, hH1g⟩ := reg_fac Q j u hω hk hreg hH1
  obtain ⟨b2, h2, hb2, hb2i, hH2g⟩ := reg_fac Q j u hω hk hreg hH2
  obtain ⟨c, g2, hc, hci, hS2g⟩ := reg_fac Q j u hω hk hreg hS2
  obtain ⟨r1, hr1, e1'⟩ := second' Q j u hω hk j1 ha hb1 hSg hH1g
  obtain ⟨r2, hr2, e2'⟩ := second' Q j u hω hk j2 ha hb2 hSg hH2g
  obtain ⟨t2, ht2, e3'⟩ := second' Q j u hω hk j4 hc hb2 hS2g hH2g
  obtain ⟨t1, ht1, -⟩ := CLJUMP.trans_exists Q.cs Q.chi Q.irr hc hb1
  obtain ⟨S', hS', hS'g, j5⟩ := sheet1 Q j u hω hk hH1 hc hb1 hci hb1i (g := h1 * t1⁻¹) (r := t1) (by rw [hH1g, inv_mul_cancel_right]) ht1
  have hO := lab_atom Q j u ((mem_orb.1 (facRot Q j u hS)).1 A hA)
  have hOa := lab_in Q hA hSg
  -- the common labels
  have hcom : ∀ A' ∈ S.erase A, ∀ v ∈ A'.val, ∃ i m, v = ⟨a i, σ g (xv Q.chi (a i))⟩ ∧ c m = a i := fun A' hA' v hv => by
    have g1 : v ∈ un S := Finset.mem_biUnion.2 ⟨A', Finset.mem_of_mem_erase hA', hv⟩
    have g2 : v ∈ un S2 := Finset.mem_biUnion.2 ⟨A', s2 hA', hv⟩
    rw [hSg] at g1; rw [hS2g] at g2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 g1
    obtain ⟨m, hm⟩ := ((mem_vf Q).1 g2).1
    exact ⟨i, m, rfl, hm⟩
  have hs' : S.erase A ⊆ S' := fun A' hA' => by
    have g1 := (mem_orb.1 (facRot Q j u hS)).1 A' (Finset.mem_of_mem_erase hA')
    obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.1 g1).2.1
    obtain ⟨i, m, rfl, hm⟩ := hcom A' hA' v hv
    have g3 : (⟨a i, σ g (xv Q.chi (a i))⟩ : CPFVtx Q.B) ∈ un S' := by
      rw [hS'g]
      refine (mem_vf Q).2 ⟨⟨m, hm⟩, ?_⟩
      have g4 := trans_back Q.cs Q.chi Q.irr ha hc hb1 hr1 ht1 hm.symm
      show σ g (xv Q.chi (a i)) = σ (h1 * t1⁻¹) (xv Q.chi (a i))
      rw [e1', CLJUMP.mul_ap, CLJUMP.mul_ap, ← g4, CLJUMP.ap_inv]
    obtain ⟨A'', hA'', hv''⟩ := Finset.mem_biUnion.1 g3
    rw [atom_eq (cK0 Q) g1 ((mem_orb.1 (facRot Q j u hS')).1 A'' hA'') hv hv'']; exact hA''
  have hne : S' ≠ S := fun h => d2 (by
    rw [h, hSg] at hS'g
    obtain ⟨-, e, he⟩ := vf_eq Q hc ha hS'g.ge
    have g1 : IsTrans Q.chi a b2 t2 := by
      rw [he] at ht2
      have := CLSTAB.trans_perm Q.cs Q.chi ht2 e.symm (Equiv.refl _)
      rwa [show (a ∘ e) ∘ e.symm = a from funext fun i => by simp] at this
    have g2' : g2 = g := by
      rw [CLSTAB.trans_uniq Q.cs Q.chi Q.irr ha hb2 g1 hr2] at e3'
      exact mul_right_cancel (e3'.symm.trans e2')
    refine un_eq Q j u (facRot Q j u hS2) (facRot Q j u hS) ?_
    rw [hS2g, hSg, he, g2']
    ext v; rw [mem_vf, mem_vf]
    refine and_congr_left fun _ => ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩)
  have hS1' : S1 = S' := by
    have kH := facRot Q j u hH1
    rw [← Jx Q j u kH] at j1 j3 j5
    have := R0.thin _ (R0.facJ hS hH1 j1) (e0 A) (R0.mem0.2 hA) _ (R0.facJ hS1 hH1 j3) _ (R0.facJ hS' hH1 j5) (fun h => d1 (R0.inj h).1) (fun h => hne (R0.inj h).1)
      (by rw [R0.er0]; exact R0.sub.2 ⟨s1, Finset.Subset.refl _⟩) (by rw [R0.er0]; exact R0.sub.2 ⟨hs', Finset.Subset.refl _⟩)
    exact (R0.inj this).1
  -- the two transition elements
  let τ := Finset.univ.image a \ (lab A).val
  have hτ : ∀ i, a i ∉ τ → a i ∈ (lab A).val := fun i hi => by
    by_contra hcon; exact hi (Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hcon⟩)
  have hτa : Has a τ := fun y hy => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hy).1; exact ⟨i, hi⟩
  have hτc : Has c τ := fun y hy => by
    obtain ⟨y1, y2⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 y1
    have g1 : (⟨a i, σ g (xv Q.chi (a i))⟩ : CPFVtx Q.B) ∈ un S := by rw [hSg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨A', hA', hv⟩ := Finset.mem_biUnion.1 g1
    obtain ⟨i', m, h3, hm⟩ := hcom A' (Finset.mem_erase.2 ⟨fun h => y2 (h ▸ Finset.mem_image_of_mem CPFVtx.root hv), hA'⟩) _ hv
    exact ⟨m, by rw [hm]; exact (congrArg CPFVtx.root h3).symm⟩
  obtain ⟨o1, o1'⟩ := orb_sgn Q j ha hai hb1 hb1i hO hOa
  obtain ⟨o2, o2'⟩ := orb_sgn Q j ha hai hb2 hb2i hO hOa
  obtain ⟨i0, hi0⟩ : ∃ i, a i ∈ (lab A).val := by
    obtain ⟨d, hd⟩ := (OrbitApi.mem_atoms_iff.1 hO).2.1
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hOa hd); exact ⟨i, hd⟩
  have hp : ∀ {b : Q.B → Q.B →₀ ℝ}, Lists Q.chi b → (∀ i, a i ∈ (lab A).val → ∀ m, 0 ≤ col Q.cs Q.chi a (b m) i) → 0 < qs Q a b i0 := fun {b} hb h => by
    obtain ⟨m, hm⟩ := row_ne Q.cs Q.chi Q.irr ha hb i0
    exact Finset.sum_pos' (fun m _ => h i0 hi0 m) ⟨m, Finset.mem_univ m, lt_of_le_of_ne (h i0 hi0 m) hm.symm⟩
  have hn : ∀ {b : Q.B → Q.B →₀ ℝ}, Lists Q.chi b → (∀ i, a i ∈ (lab A).val → ∀ m, col Q.cs Q.chi a (b m) i ≤ 0) → qs Q a b i0 < 0 := fun {b} hb h => by
    obtain ⟨m, hm⟩ := row_ne Q.cs Q.chi Q.irr ha hb i0
    exact Finset.sum_neg' (fun m _ => h i0 hi0 m) ⟨m, Finset.mem_univ m, lt_of_le_of_ne (h i0 hi0 m) hm⟩
  have hκ : ∃ κ1 κ2 : ℝ, 0 < κ1 ∧ 0 < κ2 ∧ κ1 * qs Q a b1 i0 = κ2 * qs Q a b2 i0 := by
    have i1 := sd_iff Q (A := A) ha hSg hH1g
    have i2 := sd_iff Q (A := A) ha hSg hH2g
    by_cases hs : sd Q S A H1 = true
    · have q1 := hp hb1 (i1.1 hs)
      have q2 := hp hb2 (i2.1 (hsd ▸ hs))
      exact ⟨_, _, q2, q1, mul_comm _ _⟩
    · have q1 := hn hb1 (o1.resolve_left fun h => hs (i1.2 h))
      have q2 := hn hb2 (o2.resolve_left fun h => hs (hsd ▸ i2.2 h))
      exact ⟨_, _, neg_pos.2 q2, neg_pos.2 q1, by ring⟩
  obtain ⟨κ1, κ2, hκ1, hκ2, hκ⟩ := hκ
  have hside := trans_side Q.cs Q.chi Q.irr ha hτa hc hτc hb1 hb2 hκ1 hκ2 (fun i hi => by
    have g1 := o1' i i0 (hτ i hi) hi0
    have g2 := o2' i i0 (hτ i hi) hi0
    unfold qs at g1 g2 hκ
    rw [g1, g2]; exact hκ) hr1 hr2 ht1 ht2
  rw [hS1']
  refine un_eq Q j u (facRot Q j u hS') (facRot Q j u hS2) ?_
  rw [hS'g, hS2g, e1', mul_assoc, hside, ← mul_assoc, ← e2', e3', mul_inv_cancel_right]

include hω hk in

theorem poly_row (hreg : RegularRow Q j u) {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ facets (RotK Q j u)) (ε : AtomOf (CPFVtx Q.B) → Bool) :
    ∃ t : Finset (AtomOf (CPFVtx Q.B)) → ℕ, Shells (lk1 (RotK Q j u) (Dl Q j u ω k) e0 e2 S) t ∧ ∀ H1 ∈ facets (RotK Q j u), ∀ H2 ∈ facets (RotK Q j u), Jn e0 e1 S H1 ∈ Dl Q j u ω k → Jn e0 e1 S H2 ∈ Dl Q j u ω k →
      (H1 ∩ H2).card + 1 = H1.card → ∀ A ∈ S, sd Q S A H1 = ε A → sd Q S A H2 ≠ ε A → t H1 < t H2 := by
  classical
  have R0 := row0 Q j u hω hk
  have hSK := facRot Q j u hS
  obtain ⟨a, g, ha, hai, hSg⟩ := reg_fac Q j u hω hk hreg hS
  obtain ⟨t', h1, h2⟩ := lam_order Q.cs Q.chi Q.irr ha hai fun O => decide (∃ A ∈ S, lab A = O ∧ ε A = true)
  have hfl : ∀ {H}, H ∈ facets (lk1 (RotK Q j u) (Dl Q j u ω k) e0 e2 S) ↔ H ∈ facets (RotK Q j u) ∧ Jn e0 e1 S H ∈ Dl Q j u ω k := fun {H} => by
    rw [R0.facets1 hS]
    exact and_congr_right fun hH => by rw [Jx Q j u (facRot Q j u hH)]
  have hlf : ∀ H ∈ facets (RotK Q j u), H.image lab ∈ facets (Lam Q.cs Q.chi j) := fun H hH => by
    obtain ⟨b, h, hb, -, hHg⟩ := reg_fac Q j u hω hk hreg hH
    exact lab_fac Q j u (facRot Q j u hH) hb hHg
  refine ⟨fun H => t' (H.image lab), h1.pull lab (fun H hH H' hH' A hA A' hA' he => lab_uniq Q j u hω hk (hfl.1 hH).2 (hfl.1 hH').2 ha hSg hA hA' he) (fun H hH => hlf H (hfl.1 hH).1) (fun F hF => ?_), ?_⟩
  · obtain ⟨H, hH, k1, k2⟩ := lab_surj Q j u hω hk hS ha hai hSg hreg hF
    exact ⟨H, hfl.2 ⟨hH, k1⟩, k2⟩
  intro H1 hH1 H2 hH2 j1 j2 hcap A hA hs1 hs2
  obtain ⟨b1, g1, hb1, hb1i, hH1g⟩ := reg_fac Q j u hω hk hreg hH1
  obtain ⟨b2, g2, hb2, hb2i, hH2g⟩ := reg_fac Q j u hω hk hreg hH2
  have hO := lab_atom Q j u ((mem_orb.1 hSK).1 A hA)
  have hOa := lab_in Q hA hSg
  have i1 := sd_iff Q (A := A) ha hSg hH1g
  have i2 := sd_iff Q (A := A) ha hSg hH2g
  have hmem : ∀ {H : Finset (AtomOf (CPFVtx Q.B))} {b : Q.B → Q.B →₀ ℝ} {h : Q.G}, un H = vf Q.chi b h → ∀ O ∈ H.image lab, ∀ d ∈ O.val, ∃ m, b m = d := fun {H b h} hHg O hO d hd => by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨m, -, hm⟩ := Finset.mem_image.1 (lab_in Q hA' hHg hd)
    exact ⟨m, hm⟩
  have hinj : ∀ {H H' : Finset (AtomOf (CPFVtx Q.B))}, Jn e0 e1 S H ∈ Dl Q j u ω k → Jn e0 e1 S H' ∈ Dl Q j u ω k → ((H.image lab) ∩ (H'.image lab)).card = (H ∩ H').card ∧ (H.image lab).card = H.card := fun {H H'} k1 k2 => by
    have hu : ∀ {H H'}, Jn e0 e1 S H ∈ Dl Q j u ω k → Jn e0 e1 S H' ∈ Dl Q j u ω k → ∀ A ∈ H, ∀ A' ∈ H', lab A = lab A' → A = A' := fun {H H'} k1 k2 A hA A' hA' he => lab_uniq Q j u hω hk k1 k2 ha hSg hA hA' he
    have e : (H.image lab) ∩ (H'.image lab) = (H ∩ H').image lab := by
      ext O
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hA, rfl⟩, ⟨A', hA', he⟩⟩
        obtain rfl := hu k2 k1 A' hA' A hA he
        exact ⟨A', Finset.mem_inter.2 ⟨hA, hA'⟩, rfl⟩
      · rintro ⟨A, hA, rfl⟩
        exact ⟨⟨A, (Finset.mem_inter.1 hA).1, rfl⟩, ⟨A, (Finset.mem_inter.1 hA).2, rfl⟩⟩
    rw [e]
    exact ⟨Finset.card_image_of_injOn fun A hA A' hA' he => hu k1 k1 A (Finset.mem_inter.1 hA).1 A' (Finset.mem_inter.1 hA').1 he, Finset.card_image_of_injOn fun A hA A' hA' he => hu k1 k1 A hA A' hA' he⟩
  have hSf : ∀ {A A'}, A ∈ S → A' ∈ S → lab A = lab A' → A = A' := fun {A A'} hA hA' he => by
    have k1 := (mem_orb.1 hSK).1 A hA
    have k2 := (mem_orb.1 hSK).1 A' hA'
    obtain ⟨v, hv⟩ := (OrbitApi.mem_atoms_iff.1 k1).2.1
    have h3 : v.root ∈ (lab A').val := he ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨v', hv', he'⟩ := Finset.mem_image.1 h3
    obtain rfl := ROTCM.root_inj Q (mem_orb.1 hSK).2 (Finset.mem_biUnion.2 ⟨A', hA', hv'⟩) (Finset.mem_biUnion.2 ⟨A, hA, hv⟩) he'
    exact atom_eq (cK0 Q) k1 k2 hv hv'
  cases hε : ε A with
  | true =>
    rw [hε] at hs1 hs2
    have p1 := i1.1 hs1
    have p2 := (orb_sgn Q j ha hai hb2 hb2i hO hOa).1.resolve_left fun h => hs2 (i2.2 h)
    have := (h2 _ (hlf H1 hH1) _ (hlf H2 hH2) (by rw [(hinj j1 j2).1, (hinj j1 j2).2]; exact hcap) (lab A) hO hOa
      (fun O hO' d hd i hi => by obtain ⟨m, rfl⟩ := hmem hH1g O hO' d hd; exact p1 i hi m) (fun O hO' d hd i hi => by obtain ⟨m, rfl⟩ := hmem hH2g O hO' d hd; exact p2 i hi m)).1
      (decide_eq_true ⟨A, hA, rfl, hε⟩)
    exact this
  | false =>
    rw [hε] at hs1 hs2
    have p1 := (orb_sgn Q j ha hai hb1 hb1i hO hOa).1.resolve_left fun h => Bool.false_ne_true (hs1.symm.trans (i1.2 h))
    have p2 := i2.1 (by cases h' : sd Q S A H2 with
      | true => rfl
      | false => exact absurd h' hs2)
    have hcap' : (H2 ∩ H1).card + 1 = H2.card := by rw [Finset.inter_comm, hcap]; exact R0.pure _ hH1 _ hH2
    have := (h2 _ (hlf H2 hH2) _ (hlf H1 hH1) (by rw [(hinj j2 j1).1, (hinj j2 j1).2]; exact hcap') (lab A) hO hOa
      (fun O hO' d hd i hi => by obtain ⟨m, rfl⟩ := hmem hH2g O hO' d hd; exact p2 i hi m) (fun O hO' d hd i hi => by obtain ⟨m, rfl⟩ := hmem hH1g O hO' d hd; exact p1 i hi m)).2
      (decide_eq_false (by rintro ⟨A', hA', he, hε'⟩; rw [hSf hA' hA he, hε] at hε'; exact Bool.false_ne_true hε'))
    exact this

include hω hk in
theorem row (hreg : RegularRow Q j u) : Row (RotK Q j u) (Dl Q j u ω k) e0 e2 (sd Q) := by
  refine ⟨row0 Q j u hω hk, fun S hS A hA H1 hH1 H2 hH2 j1 j2 hs S1 hS1 S2 hS2 d1 d2 s1 s2 j3 j4 => ?_, fun S hS ε => ?_⟩
  · rw [Jx Q j u (facRot Q j u hH1)] at j1 j3
    rw [Jx Q j u (facRot Q j u hH2)] at j2 j4
    exact side_row Q j u hω hk hreg hS hA hH1 hH2 j1 j2 hs hS1 hS2 d1 d2 s1 s2 j3 j4
  · obtain ⟨t, h1, h2⟩ := poly_row Q j u hω hk hreg hS ε
    refine ⟨t, h1, fun H1 hH1 H2 hH2 j1 j2 => ?_⟩
    rw [Jx Q j u (facRot Q j u hH1)] at j1
    rw [Jx Q j u (facRot Q j u hH2)] at j2
    exact h2 H1 hH1 H2 hH2 j1 j2

end Row

end LAMPOLY

-- Part 13

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LAMPOLY

open F1 F16 F74 F18

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Main

variable (Q : CoxFactor) (j : ℕ) (u : Q.G)

local notation "e0" => F74.RowIso.atomEmb (B := Q.B) false
local notation "e1" => F74.RowIso.atomEmb (B := Q.B) true
local notation "e2" => e1x (B := Q.B)

theorem lk0x {Φ : Finset (Finset (AtomOf (XiVtx Q.B)))} {H : Finset (AtomOf (CPFVtx Q.B))} (hH : H ∈ facets (RotK Q j u)) : lk0 (RotK Q j u) Φ e0 e2 H = lk0 (RotK Q j u) Φ e0 e1 H := by
  unfold lk0
  exact Finset.filter_congr fun F _ => by rw [Jx Q j u (facRot Q j u hH)]

theorem s1x {Φ : Finset (Finset (AtomOf (XiVtx Q.B)))} {r : Finset (AtomOf (CPFVtx Q.B)) → ℕ} : CondS1 (RotK Q j u) Φ e0 e2 r ↔ CondS1 (RotK Q j u) Φ e0 e1 r :=
  forall₂_congr fun H hH => by rw [lk0x Q j u hH]

theorem s2x {Φ : Finset (Finset (AtomOf (XiVtx Q.B)))} {r : Finset (AtomOf (CPFVtx Q.B)) → ℕ} : CondS2 (RotK Q j u) Φ e0 e2 r ↔ CondS2 (RotK Q j u) Φ e0 e1 r := by
  have h : ∀ ρ S, CMin (RotK Q j u) Φ e0 e2 r ρ S ↔ CMin (RotK Q j u) Φ e0 e1 r ρ S := fun ρ S =>
    and_congr_right fun _ => and_congr_right fun _ => forall₅_congr fun S' _ _ H hH => by rw [Jx Q j u (facRot Q j u hH), Jx Q j u (facRot Q j u hH)]
  unfold CondS2
  simp only [h]

theorem fcfx {Φ : Finset (Finset (AtomOf (XiVtx Q.B)))} {r : Finset (AtomOf (CPFVtx Q.B)) → ℕ} {t : Finset (AtomOf (XiVtx Q.B)) → ℕ} : IsFCF (RotK Q j u) Φ e0 e2 r t ↔ IsFCF (RotK Q j u) Φ e0 e1 r t :=
  and_congr_right fun _ => forall₄_congr fun S _ S' _ => forall₄_congr fun H hH H' hH' => by rw [Jx Q j u (facRot Q j u hH), Jx Q j u (facRot Q j u hH')]

/-- Let `(u, j)` be a regular row of a finite irreducible real reflection group, `K = K(u, j)` the orbit complex of `CPF(W)` and `Δ = Δ(u, j)` the orbit complex
of the doubled cluster fan. Number the facets of `K` by `r`, different facets with different numbers. If it has one, the order `r` is itself a shelling of `K`. -/
theorem fcf_regular (h : RegularRow Q j u) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    (r : Finset (AtomOf (CPFVtx Q.B)) → ℕ) (hr : Set.InjOn r (facets (RotK Q j u))) :
    ((CondS1 (RotK Q j u) (Dl Q j u ω k) e0 e1 r ∧ CondS2 (RotK Q j u) (Dl Q j u ω k) e0 e1 r) ↔ ∃ t, IsFCF (RotK Q j u) (Dl Q j u ω k) e0 e1 r t) ∧
      ∀ t, IsFCF (RotK Q j u) (Dl Q j u ω k) e0 e1 r t → Shells (RotK Q j u) r := by
  have R := row Q j u hω hk h
  constructor
  · rw [← s1x, ← s2x, R.fcf_iff hr]
    exact exists_congr fun t => fcfx Q j u
  · exact fun t ht => R.fcf_shells hr ((fcfx Q j u).2 ht)

/-- `ω` and `k` exist for every `Q`, so the theorem is not empty -/
theorem data_exists : ∃ ω k, IsFundamentalWeights Q.M ω ∧ IsDecoration Q.cs Q.chi k := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  exact ⟨ω, k, hω, hk⟩

/-- (The source uses this and gives no reason for it.) -/
theorem lam_full (h : RegularRow Q j u) {F : Finset (AtomOf (Q.B →₀ ℝ))} (hF : F ∈ facets (Lam Q.cs Q.chi j)) :
    IsCluster Q.chi (F.biUnion AtomOf.val) ∧ 2 * F.card = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) := by
  classical
  obtain ⟨ω, k, hω, hk⟩ := data_exists Q
  obtain ⟨S, hS, -⟩ := HXT6.exists_facet_superset (cRot Q j u).1
  obtain ⟨a, g, ha, hai, hSg⟩ := reg_fac Q j u hω hk h hS
  obtain ⟨H, hH, h1, rfl⟩ := lab_surj Q j u hω hk hS ha hai hSg h hF
  obtain ⟨b, g', hb, -, hHg⟩ := reg_fac Q j u hω hk h hH
  constructor
  · have h2 : un (H.image lab) = Finset.univ.image b := by rw [un_lab, hHg, root_vf]
    change IsCluster Q.chi (un (H.image lab))
    rw [h2]; exact hb.2
  · rw [Finset.card_image_of_injOn fun A hA A' hA' he => lab_uniq Q j u hω hk h1 h1 ha hSg hA hA' he]
    exact card_facK Q j u hH

theorem mem_fix0 {z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)} : z ∈ ROTCM.rowFix Q.chi {(0, u)} ↔ CLSTAB.act Q.cs u z = z := by
  rw [ROTCM.mem_rowFix]
  have : ROTCM.rowL Q.chi (0, u) z = CLSTAB.act Q.cs u z := by
    unfold ROTCM.rowL ROTCM.rotL CLSTAB.act
    simp
  constructor
  · intro h; rw [← this]; exact h (0, u) rfl
  · rintro h _ rfl; rw [this]; exact h

/-- the row `(1, 0)` is regular for every group -/
theorem regular_one : RegularRow Q 0 1 := by
  obtain ⟨ω, hω⟩ := F73.Bridge.exists_fundamentalWeights Q.cs
  have hx : ∀ i, 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (∑ b, ω b) := fun i => by
    rw [map_sum, Finset.sum_congr rfl fun b _ => hω b i, Finset.sum_ite_eq Finset.univ i fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ i)]
    exact one_pos
  refine ⟨(∑ b, ω b, 0), (mem_fix0 Q 1).2 (by unfold CLSTAB.act; rw [map_one]; rfl), fun t ht h => ?_⟩
  have h1 : F16.CoxeterSystem.geometricRepresentation Q.cs t (∑ b, ω b) = ∑ b, ω b := congrArg Prod.fst h
  have h2 : t = 1 := F73.Bridge.eq_one_of_mem_openChamber Q.cs hx fun i => by rw [h1]; exact hx i
  have h3 := ht.odd_length
  rw [h2, Q.cs.length_one] at h3
  exact absurd h3 (by decide)

/-- a reflection is not a regular row -/
theorem not_regular (t : Q.G) (ht : Q.cs.IsReflection t) : ¬ RegularRow Q 0 t := fun ⟨z, hz, h⟩ => h t ht ((mem_fix0 Q t).1 hz)

end Main

section Plants

theorem fs (S : Finset ℕ) : S ∈ ({∅, {0}} : Finset (Finset ℕ)) ↔ S = ∅ ∨ S = {0} := by simp

/-- one point is not the boundary of the dual of a polytope -/
theorem plant_point : ¬ IsDualOfSimplePolytope ({∅, {0}} : Finset (Finset ℕ)) := by
  rintro ⟨E, _, _, _, g, h, -, hb, -, -, hi⟩
  have hv : verts ({∅, {0}} : Finset (Finset ℕ)) = {0} := by decide
  have h1 := hi {0} (by decide)
  have h2 : g 0 ≠ 0 := h1.ne_zero ⟨0, Finset.mem_singleton_self 0⟩
  obtain ⟨v, hv0⟩ : ∃ v, g 0 v ≠ 0 := by
    by_contra hc; push Not at hc; exact h2 (LinearMap.ext hc)
  obtain ⟨C, hC⟩ := hb (-(g 0))
  have h3 : ∀ y, g 0 y ≤ h 0 → -(g 0 y) ≤ C := fun y hy => hC y fun a ha => by
    rw [hv] at ha; rw [Finset.mem_singleton.1 ha]; exact hy
  have h4 := h3 ((-(|C| + |h 0| + 1) / g 0 v) • v) (by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv0]
    linarith [neg_abs_le (h 0), abs_nonneg C])
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv0] at h4
  linarith [le_abs_self C, abs_nonneg (h 0)]

/-- two points are the boundary of the dual of a segment -/
theorem example_segment : IsDualOfSimplePolytope ({∅, {0}, {1}} : Finset (Finset ℕ)) := by
  have hv : verts ({∅, {0}, {1}} : Finset (Finset ℕ)) = {0, 1} := by decide
  have hf : facets ({∅, {0}, {1}} : Finset (Finset ℕ)) = {{0}, {1}} := by decide
  let g : ℕ → Module.Dual ℝ ℝ := fun a => if a = 0 then LinearMap.id else -LinearMap.id
  have g0 : ∀ y, g 0 y = y := fun y => rfl
  have g1 : ∀ y, g 1 y = -y := fun y => rfl
  have hle : ∀ y : ℝ, (∀ a ∈ verts ({∅, {0}, {1}} : Finset (Finset ℕ)), g a y ≤ 1) ↔ y ≤ 1 ∧ -y ≤ 1 := fun y => by rw [hv]; simp [g0, g1]
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, g, fun _ => 1, ⟨0, fun a ha => ?_⟩, fun f => ⟨|f 1|, fun y hy => ?_⟩, fun S => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · rw [map_zero]; exact one_pos
  · obtain ⟨h1, h2⟩ := (hle y).1 hy
    have h3 : f y = y * f 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [h3]
    calc y * f 1 ≤ |y * f 1| := le_abs_self _
      _ = |y| * |f 1| := abs_mul _ _
      _ ≤ 1 * |f 1| := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, h1⟩) (abs_nonneg _)
      _ = |f 1| := one_mul _
  · constructor
    · intro hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · refine ⟨0, (hle 0).2 (by norm_num), fun a => ?_⟩
        rw [map_zero]; simp
      · refine ⟨1, (hle 1).2 (by norm_num), fun a => ?_⟩
        rw [hv]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Or.inl rfl, g0 1⟩
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · rw [g1] at h; norm_num at h
      · refine ⟨-1, (hle (-1)).2 (by norm_num), fun a => ?_⟩
        rw [hv]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Or.inr rfl, by rw [g1]; norm_num⟩
        · rintro ⟨rfl | rfl, h⟩
          · rw [g0] at h; norm_num at h
          · rfl
    · rintro ⟨y, hy, hS⟩
      rw [hv] at hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
      by_cases h0 : y = 1
      · right; left; ext a; rw [hS, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · rw [g1, h0] at h; norm_num at h
        · rintro rfl; exact ⟨Or.inl rfl, by rw [g0, h0]⟩
      · by_cases h1 : y = -1
        · right; right; ext a; rw [hS, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            · rw [g0] at h; exact absurd h h0
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [g1, h1]; norm_num⟩
        · left; ext a; rw [hS]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            · rw [g0] at h; exact absurd h h0
            · rw [g1] at h; exact absurd (by linarith) h1
          · intro h; exact absurd h (Finset.notMem_empty a)
  · rw [hf] at hS; rw [Module.finrank_self]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    have key : ∀ a : ℕ, g a ≠ 0 := fun a h => by
      have h1 := LinearMap.congr_fun h (1 : ℝ)
      simp only [g] at h1
      split_ifs at h1 <;> simp at h1
    rcases hS with rfl | rfl | rfl
    · exact linearIndependent_empty_type
    · have : Unique (({0} : Finset ℕ) : Type) := ⟨⟨⟨0, Finset.mem_singleton_self 0⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
      exact linearIndependent_unique_iff.2 (key _)
    · have : Unique (({1} : Finset ℕ) : Type) := ⟨⟨⟨1, Finset.mem_singleton_self 1⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
      exact linearIndependent_unique_iff.2 (key _)

/-- no order of two disjoint edges is a shelling -/
theorem plant_shell (r : Finset ℕ → ℕ) : ¬ Shells (({0, 1} : Finset ℕ).powerset ∪ ({2, 3} : Finset ℕ).powerset) r := by
  intro h
  have hf : facets (({0, 1} : Finset ℕ).powerset ∪ ({2, 3} : Finset ℕ).powerset) = {{0, 1}, {2, 3}} := by decide
  obtain ⟨h1, h2⟩ := h
  rw [hf] at h1 h2
  have h3 : r {0, 1} ≠ r {2, 3} := fun h => absurd (h1 (by simp) (by simp) h) (by decide)
  have key : ∀ M ∈ ({{0, 1}, {2, 3}} : Finset (Finset ℕ)), ∀ M' ∈ ({{0, 1}, {2, 3}} : Finset (Finset ℕ)), ¬ (M' ≠ M ∧ ∃ m ∈ M, M' ∩ M = M.erase m) := by decide
  rcases lt_or_gt_of_ne h3 with h | h
  · obtain ⟨M, hM, h4, -, h5⟩ := h2 {2, 3} (by simp) {0, 1} (by simp) h
    exact key _ (by simp) M hM ⟨fun h => absurd h4 (by rw [h]; exact lt_irrefl _), h5⟩
  · obtain ⟨M, hM, h4, -, h5⟩ := h2 {0, 1} (by simp) {2, 3} (by simp) h
    exact key _ (by simp) M hM ⟨fun h => absurd h4 (by rw [h]; exact lt_irrefl _), h5⟩

end Plants

end LAMPOLY
