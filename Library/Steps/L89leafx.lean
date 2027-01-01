/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.Fbfrm
public import Library.StepsL3s.Basept
public import Library.StepsL3s.Ordf
public import Library.StepsL3s.Stf
public import Library.Steps.T2ab2
public import Library.Steps.Iii612

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FreeFrames

open F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
def E1 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    ∀ σ ∈ Kfw Q.cs Q.chi F w, σ.Nonempty → LFFBCOST.FREEAT Q F w σ

open BASEPT Finset Filter Classical
open scoped Topology

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {K : Finset (Finset E)} {Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)}
variable {F T : Finset E} {p x : E}

private abbrev small := 𝓝[>] (0 : ℝ)

private theorem posSmall : ∀ᶠ t : ℝ in small, 0 < t :=
  self_mem_nhdsWithin

private theorem linePos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ t : ℝ in small, 0 < a + t * b := by
  have h : Tendsto (fun t : ℝ => a + t * b) small (𝓝 (a + 0 * b)) :=
    tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul tendsto_const_nhds)
  exact h.eventually (lt_mem_nhds (by simpa using ha))

omit [FiniteDimensional ℝ E] in
private theorem avoidSpan (P : Submodule ℝ E) (hp : p ∉ P) :
    ∀ᶠ t : ℝ in small, x + t • p ∉ P := by
  apply not_frequently.mp
  intro hf
  obtain ⟨a, ha, ha0⟩ := (hf.and_eventually posSmall).exists
  have hl : ∀ᶠ t : ℝ in small, t < a :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds ha0)
  obtain ⟨b, hb, hba⟩ := (hf.and_eventually hl).exists
  have hd : (a - b) • p ∈ P := by
    convert P.sub_mem ha hb using 1
    module
  exact hp ((P.smul_mem_iff (sub_ne_zero.mpr (ne_of_gt hba))).mp hd)

private theorem expansion (hi : LinearIndependent ℝ (fun e : F => (e : E)))
    (hd : F.card = Module.finrank ℝ E) (p : E) :
    ∃ c : E → ℝ, p = ∑ e ∈ F, c e • e := by
  classical
  let A := Fintype.linearCombination ℝ (fun e : F => (e : E))
  have hs : Submodule.span ℝ (F : Set E) = ⊤ := by
    simpa using hi.span_eq_top_of_card_eq_finrank' (by simpa using hd)
  have hr : LinearMap.range A = Submodule.span ℝ (F : Set E) := by
    simp [A, Fintype.range_linearCombination]
  obtain ⟨a, ha⟩ := (show p ∈ LinearMap.range A by simp [hr, hs])
  let c : E → ℝ := fun e => if he : e ∈ F then a ⟨e, he⟩ else 0
  refine ⟨c, ha.symm.trans ?_⟩
  dsimp only [A]
  rw [Fintype.linearCombination_apply, ← Finset.sum_coe_sort F (fun j => c j • j)]
  apply Finset.sum_congr rfl
  intro e _
  simp [c]

omit [FiniteDimensional ℝ E] in
private theorem shifted (hTF : T ⊆ F) {c : E → ℝ}
    (hc : p = ∑ e ∈ F, c e • e) (t : ℝ) :
    (∑ e ∈ T, e) + t • p =
      ∑ e ∈ F, ((if e ∈ T then (1 : ℝ) else 0) + t * c e) • e := by
  classical
  have hpad : (∑ e ∈ T, e) = ∑ e ∈ F, (if e ∈ T then (1 : ℝ) else 0) • e := by
    rw [← Finset.sum_subset hTF (f := fun e => (if e ∈ T then (1 : ℝ) else 0) • e)]
    · exact Finset.sum_congr rfl fun e he => by simp [he]
    · intro e _ he
      simp [he]
  rw [hpad, hc, Finset.smul_sum]
  simp only [add_smul, mul_smul, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
private theorem weakAtSum (hTF : T ⊆ F) (w : E →ₗ[ℝ] ℝ)
    (hw : ∀ y ∈ RelInt F, 0 ≤ w y) : 0 ≤ w (∑ e ∈ T, e) := by
  classical
  let y := ∑ e ∈ F, e
  by_contra! hn
  obtain ⟨t, ht, hneg⟩ := (posSmall.and (linePos (neg_pos.mpr hn) (-w y))).exists
  have hy : y = ∑ e ∈ F, (1 : ℝ) • e := by simp [y]
  have hr : (∑ e ∈ T, e) + t • y ∈ RelInt F := by
    refine ⟨fun e => (if e ∈ T then (1 : ℝ) else 0) + t * 1,
      ?_, shifted hTF (c := fun _ => 1) hy t⟩
    intro e _
    dsimp only
    split_ifs <;> linarith
  have h := hw _ hr
  rw [map_add, map_smul, smul_eq_mul] at h
  linarith

/-- An admissible chart point can be chosen to force every vector of `T`
in every facet containing `T`, provided its positive walls are descent walls. -/
theorem prescribed_base
    (h : Setting K Ws Ds Ls)
    (hp : IsBase K Ws Ds Ls p)
    (T : Finset E)
    (side : ∀ w ∈ Ws, 0 < w (∑ e ∈ T, e) → w ∈ Ds) :
    ∃ q : E, IsBase K Ws Ds Ls q ∧
      ∀ F, FacetX K Ws Ls F → T ⊆ F → ∀ e ∈ T, InTau q F e := by
  classical
  by_cases hex : ∃ F, FacetX K Ws Ls F ∧ T ⊆ F
  · obtain ⟨F₀, hF₀, hT₀⟩ := hex
    let a := ∑ e ∈ T, e
    have hw : ∀ w ∈ Ws, 0 ≤ w a := by
      intro w hmem
      exact weakAtSum hT₀ w (fun _ hy => (hF₀.1.2 hy).1 w hmem)
    have hl : ∀ l ∈ Ls, 0 ≤ l a := by
      intro l hmem
      exact weakAtSum hT₀ l (fun _ hy => ((hF₀.1.2 hy).2 l hmem).le)
    have hg : ∀ᶠ t : ℝ in small, ∀ S ∈ K,
        S.card < Module.finrank ℝ E → a + t • p ∉ Submodule.span ℝ (S : Set E) := by
      apply (eventually_all_finset K).mpr
      intro S hS
      by_cases hd : S.card < Module.finrank ℝ E
      · filter_upwards [avoidSpan (x := a) (Submodule.span ℝ (S : Set E))
          (hp.2.2.2 S hS hd)] with t ht
        exact fun _ => ht
      · exact Eventually.of_forall fun _ hlt => (hd hlt).elim
    have hf : ∀ᶠ t : ℝ in small, ∀ F ∈ K,
        FacetX K Ws Ls F → T ⊆ F → ∀ e ∈ T, InTau (a + t • p) F e := by
      apply (eventually_all_finset K).mpr
      intro F hF
      by_cases hh : FacetX K Ws Ls F ∧ T ⊆ F
      · obtain ⟨c, hc⟩ := expansion (h.1.2.1 F hF) hh.1.2 p
        have hcpos : ∀ᶠ t : ℝ in small, ∀ e ∈ T, 0 < 1 + t * c e :=
          (eventually_all_finset T).mpr fun e _ => linePos zero_lt_one (c e)
        filter_upwards [hcpos] with t ht
        intro _ hTF e he
        refine ⟨hTF he, fun j => (if j ∈ T then (1 : ℝ) else 0) + t * c j,
          shifted hTF hc t, ?_⟩
        simpa [he] using ht e he
      · exact Eventually.of_forall fun _ hfx hTF => (hh ⟨hfx, hTF⟩).elim
    obtain ⟨t, ht, hgeneric, hforce⟩ := (posSmall.and (hg.and hf)).exists
    refine ⟨a + t • p, ?_, fun F hF => hforce F hF.1.1 hF⟩
    refine ⟨?_, ?_, ?_, hgeneric⟩
    · intro l hmem
      rw [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hl l hmem) (mul_pos ht (hp.1 l hmem))
    · intro w hmem
      rw [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hw w (h.2.1 hmem)) (mul_pos ht (hp.2.1 w hmem))
    · intro w hmem hn hm
      have hz : w a ≤ 0 := le_of_not_gt (fun hpos => hn (side w hmem hpos))
      rw [map_add, map_smul, smul_eq_mul]
      exact add_neg_of_nonpos_of_neg hz (mul_neg_of_pos_of_neg ht (hp.2.2.1 w hmem hn hm))
  · refine ⟨p, hp, ?_⟩
    intro F hF hTF
    exact (hex ⟨F, hF, hTF⟩).elim

omit [FiniteDimensional ℝ E] in
/-- A regular point on the opposite side of every hyperplane at which `a`
has a nonzero sign. The forms give orientations of the hyperplanes. -/
theorem opposite_point (Hs : Finset (E →ₗ[ℝ] ℝ)) (hne : ∀ l ∈ Hs, l ≠ 0) (a : E) :
    ∃ b : E, ∀ l ∈ Hs, l b ≠ 0 ∧ (0 < l a → l b < 0) ∧ (l a < 0 → 0 < l b) := by
  classical
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun l : Hs => (l : E →ₗ[ℝ] ℝ).ker) (by
      intro l htop
      apply hne l l.property
      apply LinearMap.ext
      intro y
      have hy : y ∈ (l : E →ₗ[ℝ] ℝ).ker := by simp [htop]
      exact LinearMap.mem_ker.mp hy)
  have hall : ∀ᶠ t : ℝ in small, ∀ l ∈ Hs,
      l (-a + t • v) ≠ 0 ∧ (0 < l a → l (-a + t • v) < 0) ∧
        (l a < 0 → 0 < l (-a + t • v)) := by
    apply (eventually_all_finset Hs).mpr
    intro l hl
    have hneg : ∀ᶠ t : ℝ in small, 0 < l a → l (-a + t • v) < 0 := by
      by_cases ha : 0 < l a
      · filter_upwards [linePos ha (-l v)] with t ht _
        rw [map_add, map_neg, map_smul, smul_eq_mul]
        linarith
      · exact Eventually.of_forall fun _ hlpos => (ha hlpos).elim
    have hpos : ∀ᶠ t : ℝ in small, l a < 0 → 0 < l (-a + t • v) := by
      by_cases ha : l a < 0
      · filter_upwards [linePos (neg_pos.mpr ha) (l v)] with t ht _
        simpa only [map_add, map_neg, map_smul, smul_eq_mul] using ht
      · exact Eventually.of_forall fun _ hlneg => (ha hlneg).elim
    filter_upwards [avoidSpan (x := -a) l.ker (hv ⟨l, hl⟩), hneg, hpos] with t ht hn hp
    exact ⟨fun hzero => ht (LinearMap.mem_ker.mpr hzero), hn, hp⟩
  obtain ⟨t, ht⟩ := hall.exists
  exact ⟨-a + t • v, ht⟩

omit [FiniteDimensional ℝ E] in
/-- A positive chart coordinate at the prescribed sum is a descent coordinate
if it is a positively scaled restriction of an oriented arrangement form. -/
theorem side_of_opposite_point {A : Type*} [AddCommGroup A] [Module ℝ A]
    (i : E →ₗ[ℝ] A) (a b : A) (ha : i (∑ e ∈ T, e) = a)
    (Hs : Finset (A →ₗ[ℝ] ℝ)) (hopp : ∀ l ∈ Hs, 0 < l a → l b < 0)
    (hwall : ∀ w ∈ Ws, ∃ l ∈ Hs, ∃ r : ℝ, 0 < r ∧
      (∀ x, w x = r * l (i x)) ∧ (l b < 0 → w ∈ Ds)) :
    ∀ w ∈ Ws, 0 < w (∑ e ∈ T, e) → w ∈ Ds := by
  intro w hw hpos
  obtain ⟨l, hl, r, hr, heq, hdesc⟩ := hwall w hw
  apply hdesc (hopp l hl ?_)
  rw [heq, ha] at hpos
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le hn)) hpos

private theorem ordered_enumeration {α : Type*} (s : Finset α) (score : α → ℝ) (dflt : α) :
    ∃ (N : ℕ) (G : ℕ → α),
      (∀ i < N, G i ∈ s) ∧ (∀ a ∈ s, ∃ i < N, G i = a) ∧
      (∀ i < N, ∀ j < N, G i = G j → i = j) ∧
      ∀ i j, i < j → j < N → score (G i) ≤ score (G j) := by
  classical
  let index := Fintype.equivFin ↥s
  let key (a : ↥s) : Lex (ℝ × ℕ) := toLex (score a, (index a).val)
  have hkey : Function.Injective key := by
    intro i j h
    exact index.injective (Fin.ext (congrArg (fun x => (ofLex x).2) h))
  let keys := Finset.univ.image key
  let emb := keys.orderEmbOfFin rfl
  have hpreimage (j : Fin keys.card) : ∃ a : ↥s, key a = emb j := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (keys.orderEmbOfFin_mem rfl j)
    exact ⟨a, ha⟩
  let g (j : Fin keys.card) : ↥s := (hpreimage j).choose
  have hg (j : Fin keys.card) : key (g j) = emb j := (hpreimage j).choose_spec
  let G (j : ℕ) : α := if hj : j < keys.card then (g ⟨j, hj⟩).val else dflt
  have hG (j : ℕ) (hj : j < keys.card) : G j = (g ⟨j, hj⟩).val := dite_eq_left hj
  refine ⟨keys.card, G, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hG j hj]
    exact (g ⟨j, hj⟩).property
  · intro a ha
    have hm : key ⟨a, ha⟩ ∈ (keys : Set (Lex (ℝ × ℕ))) :=
      Finset.mem_image_of_mem key (Finset.mem_univ _)
    rw [← Finset.range_orderEmbOfFin keys rfl] at hm
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, j.isLt, (hG j j.isLt).trans (congrArg Subtype.val (hkey ((hg j).trans hj)))⟩
  · intro i hi j hj hij
    rw [hG i hi, hG j hj] at hij
    have hsub : g ⟨i, hi⟩ = g ⟨j, hj⟩ := Subtype.ext hij
    have h := emb.injective ((hg ⟨i, hi⟩).symm.trans ((congrArg key hsub).trans (hg ⟨j, hj⟩)))
    exact congrArg Fin.val h
  · intro i j hij hj
    have hi := lt_trans hij hj
    have h := emb.strictMono (show (⟨i, hi⟩ : Fin keys.card) < ⟨j, hj⟩ from hij)
    rw [← hg ⟨i, hi⟩, ← hg ⟨j, hj⟩] at h
    rw [hG i hi, hG j hj]
    exact (Prod.Lex.toLex_lt_toLex.mp h).elim (fun hl => hl.le) (fun he => he.1.le)

omit [FiniteDimensional ℝ E] in
private theorem first_by_support {S H : Finset E}
    (d : E → ℝ) (L : Finset E → E →ₗ[ℝ] ℝ)
    (hF : FacetX K Ws Ls F) (hH : FacetX K Ws Ls H)
    (hSH : S ⊆ H) (hne : F ≠ H) (hN : NegOff p F S)
    (support : ∀ G, FacetX K Ws Ls G → ∀ e ∈ G, L G e = d e)
    (strict : ∀ G G', FacetX K Ws Ls G → FacetX K Ws Ls G' →
      ∀ e ∈ G', e ∉ G → L G e < d e) :
    L F p < L H p := by
  classical
  obtain ⟨c, hc, hn⟩ := hN
  have hnot : ¬ F ⊆ H := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (hH.2.trans hF.2.symm).le)
  obtain ⟨e₀, he₀, he₀'⟩ := Finset.not_subset.mp hnot
  have hlt (e : E) (he : e ∈ F) (he' : e ∉ H) : c e * (L F e - L H e) < 0 := by
    have hcneg := hn e he (fun hs => he' (hSH hs))
    rw [support F hF e he]
    exact mul_neg_of_neg_of_pos hcneg (sub_pos.mpr (strict H F hH hF e he he'))
  have hle (e : E) (he : e ∈ F) : c e * (L F e - L H e) ≤ 0 := by
    by_cases he' : e ∈ H
    · simp [support F hF e he, support H hH e he']
    · exact (hlt e he he').le
  have hsum : ∑ e ∈ F, c e * (L F e - L H e) < 0 := by
    have hh : (∑ e ∈ F.erase e₀, c e * (L F e - L H e)) +
        c e₀ * (L F e₀ - L H e₀) < 0 := add_neg_of_nonpos_of_neg
      (Finset.sum_nonpos fun e he => hle e (Finset.mem_of_mem_erase he)) (hlt e₀ he₀ he₀')
    rwa [Finset.sum_erase_add _ _ he₀] at hh
  apply sub_neg.mp
  change (L F - L H) p < 0
  rw [hc, map_sum]
  simpa only [map_smul, smul_eq_mul, LinearMap.sub_apply] using hsum

/-- The list in a single chart, in increasing order of the supporting values.
It gives interval data for the cells of the piece in no descent wall. -/
theorem prescribed_chart_intervals [LinearOrder E]
    (h : Setting K Ws Ds Ls) (hp : IsBase K Ws Ds Ls p) (T : Finset E)
    (side : ∀ w ∈ Ws, 0 < w (∑ e ∈ T, e) → w ∈ Ds)
    (d : E → ℝ) (L : Finset E → E →ₗ[ℝ] ℝ)
    (support : ∀ F, FacetX K Ws Ls F → ∀ e ∈ F, L F e = d e)
    (strict : ∀ F H, FacetX K Ws Ls F → FacetX K Ws Ls H →
      ∀ e ∈ H, e ∉ F → L F e < d e) :
    ∃ q : E, IsBase K Ws Ds Ls q ∧
      ∃ (N : ℕ) (G τ : ℕ → Finset E),
        LFCSK8P.IvD (K.filter fun S => CellX K Ws Ls S ∧ ¬ InDescent Ds S)
          (Module.finrank ℝ E) N G τ ∧
        (∀ i < N, FacetX K Ws Ls (G i) ∧ ∀ e, e ∈ τ i ↔ InTau q (G i) e) ∧
        (∀ i j, i < j → j < N → L (G i) q ≤ L (G j) q) ∧
        ∀ i < N, T ⊆ G i → T ⊆ τ i := by
  classical
  obtain ⟨q, hq, hforce⟩ := prescribed_base h hp T side
  let facets := K.filter (FacetX K Ws Ls)
  have hfacets (F : Finset E) : F ∈ facets ↔ FacetX K Ws Ls F :=
    ⟨fun hf => (Finset.mem_filter.mp hf).2, fun hf => Finset.mem_filter.mpr ⟨hf.1.1, hf⟩⟩
  obtain ⟨N, G, hlisted, hsurj, hinj, hmono⟩ := ordered_enumeration facets (fun F => L F q) ∅
  have hG (i : ℕ) (hi : i < N) : FacetX K Ws Ls (G i) := (hfacets _).mp (hlisted i hi)
  let τ (i : ℕ) := (G i).filter (InTau q (G i))
  have hτ (i : ℕ) (e : E) : e ∈ τ i ↔ InTau q (G i) e :=
    ⟨fun he => (Finset.mem_filter.mp he).2, fun he => Finset.mem_filter.mpr ⟨he.1, he⟩⟩
  have hcell (S : Finset E) : S ∈ K.filter (fun S => CellX K Ws Ls S ∧ ¬ InDescent Ds S) ↔
      CellX K Ws Ls S ∧ ¬ InDescent Ds S :=
    ⟨fun hs => (Finset.mem_filter.mp hs).2, fun hs => Finset.mem_filter.mpr ⟨hs.1.1, hs⟩⟩
  have hA := BASEPT.unitProof_BASEPT.2.1 E K Ws Ds Ls h q hq
  have hB := BASEPT.unitProof_BASEPT.2.2.1 E K Ws Ds Ls h q hq
  have earliest (i : ℕ) (hi : i < N) (S : Finset E)
      (hn : NegOff q (G i) S) (j : ℕ) (hj : j < N) (hSj : S ⊆ G j) : i ≤ j := by
    by_contra! hji
    have hne : G i ≠ G j := fun he => (ne_of_gt hji) (hinj i hi j hj he)
    have hlt := first_by_support d L (hG i hi) (hG j hj) hSj hne hn support strict
    exact (not_lt_of_ge (hmono j i hji hi)) hlt
  refine ⟨q, hq, N, G, τ, ?_, fun i hi => ⟨hG i hi, hτ i⟩, hmono, ?_⟩
  · constructor
    · intro i hi
      refine ⟨(hG i hi).2, Finset.filter_subset _ _, fun S hS => ?_⟩
      constructor
      · rintro ⟨hnew, hprev⟩
        obtain ⟨hSx, hSnd⟩ := (hcell S).mp hnew
        obtain ⟨J, ⟨hJ, hSJ, hneg⟩, _⟩ := hA S hSx hSnd
        obtain ⟨j, hj, hjG⟩ := hsurj J ((hfacets J).mpr hJ)
        subst J
        have hji := earliest j hj S hneg i hi hS
        have heq : j = i := by
          by_contra hne
          exact hprev j (lt_of_le_of_ne hji hne) hSJ
        subst j
        intro e he
        exact (hB _ (hG i hi) S hS).mp ⟨hSx, hSnd, hneg⟩ e ((hτ i e).mp he)
      · intro hsub
        obtain ⟨hSx, hSnd, hn⟩ := (hB _ (hG i hi) S hS).mpr
          (fun e he => hsub ((hτ i e).mpr he))
        refine ⟨(hcell S).mpr ⟨hSx, hSnd⟩, fun j hj hSj => ?_⟩
        exact (not_le_of_gt hj) (earliest i hi S hn j (lt_trans hj hi) hSj)
    · intro S hS
      obtain ⟨hSx, hSnd⟩ := (hcell S).mp hS
      obtain ⟨J, ⟨hJ, hSJ, _⟩, _⟩ := hA S hSx hSnd
      obtain ⟨j, hj, hjG⟩ := hsurj J ((hfacets J).mpr hJ)
      exact ⟨j, hj, hjG ▸ hSJ⟩
  · intro i hi hT e he
    exact (hτ i e).mpr (hforce _ (hG i hi) hT e he)

private theorem flatten_forced_intervals {V P : Type*} [LinearOrder V] [PartialOrder P]
    [Fintype P] {M : Finset (Finset V)} {m : ℕ} (I : HXSPRDAux.Intervals M m P)
    (T : Finset V) (hforce : ∀ p, T ⊆ I.facet p → T ⊆ I.base p) :
    ∃ (N : ℕ) (G τ : ℕ → Finset V), LFCSK8P.IvD M m N G τ ∧
      ∀ i < N, T ⊆ G i → T ⊆ τ i := by
  classical
  let _ : Fintype (LinearExtension P) := ‹Fintype P›
  let n := Fintype.card (LinearExtension P)
  let e : Fin n ≃o LinearExtension P := Fintype.orderIsoFinOfCardEq _ rfl
  let idx (p : P) : Fin n := e.symm (toLinearExtension p)
  let G (i : ℕ) := if hi : i < n then I.facet (e ⟨i, hi⟩) else ∅
  let τ (i : ℕ) := if hi : i < n then I.base (e ⟨i, hi⟩) else ∅
  have hG (i : ℕ) (hi : i < n) : G i = I.facet (e ⟨i, hi⟩) := dite_eq_left hi
  have hτ (i : ℕ) (hi : i < n) : τ i = I.base (e ⟨i, hi⟩) := dite_eq_left hi
  have hidx (p : P) : G (idx p) = I.facet p := by
    rw [hG _ (idx p).isLt]
    exact congrArg I.facet (e.apply_symm_apply (toLinearExtension p))
  have hle {p q : P} (h : p ≤ q) : idx p ≤ idx q :=
    e.symm.monotone (toLinearExtension.monotone h)
  refine ⟨n, G, τ, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    let p := e ⟨i, hi⟩
    rw [hG i hi, hτ i hi]
    refine ⟨I.size p, I.nested p, fun S hS => ?_⟩
    constructor
    · rintro ⟨hM, hprev⟩
      obtain ⟨q, hq, hSq⟩ := I.cover S hM
      have hqp := hle (I.least q p (hq.trans hS))
      have hp : idx p = ⟨i, hi⟩ := e.symm_apply_apply _
      rw [hp] at hqp
      have hge : (⟨i, hi⟩ : Fin n) ≤ idx q := le_of_not_gt fun hlt =>
        hprev (idx q) hlt (by rwa [hidx q])
      have heq := le_antisymm hqp hge
      have hqeq : q = p := (e.apply_symm_apply (toLinearExtension q)).symm.trans (congrArg e heq)
      change I.base p ⊆ S
      rwa [← hqeq]
    · intro hb
      refine ⟨I.inside p S hb hS, fun j hj hSj => ?_⟩
      have hjn := lt_trans hj hi
      rw [hG j hjn] at hSj
      have h := hle (I.least p (e ⟨j, hjn⟩) (hb.trans hSj))
      change e.symm (e ⟨i, hi⟩) ≤ e.symm (e ⟨j, hjn⟩) at h
      rw [e.symm_apply_apply, e.symm_apply_apply] at h
      exact (Nat.not_le_of_gt hj) h
  · intro S hS
    obtain ⟨p, _, hp⟩ := I.cover S hS
    exact ⟨idx p, (idx p).isLt, (hidx p).symm ▸ hp⟩
  · intro i hi
    rw [hG i hi, hτ i hi]
    exact hforce _

/-- Pull back the prescription to the vertices occurring in the factor family. -/
def factorPrescription {r : ℕ} {V : Fin r → Type*} {X : Type*}
    (M : ∀ j, Finset (Finset (V j))) (f : ∀ j, V j → X) (T : Finset X) (j : Fin r) :
    Finset (V j) :=
  ((M j).biUnion id).filter (fun x => f j x ∈ T)

/-- Products of prescribed interval lists preserve the prescription when the
images of the factor vertices are jointly injective. -/
theorem prescribed_product {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]
    {X : Type*} [LinearOrder X] (M : ∀ j, Finset (Finset (V j))) (K : Finset (Finset X))
    (m : Fin r → ℕ) (f : ∀ j, V j → X) (T : Finset X)
    (hinj : ∀ j k x y, (∃ S ∈ M j, x ∈ S) → (∃ S ∈ M k, y ∈ S) →
      f j x = f k y → (⟨j, x⟩ : Σ j, V j) = ⟨k, y⟩)
    (hmem : ∀ S, S ∈ K ↔ ∃ s : ∀ j, Finset (V j),
      (∀ j, s j ∈ M j) ∧ ∀ y, y ∈ S ↔ ∃ j, ∃ x ∈ s j, f j x = y)
    (hfactor : ∀ j, ∃ (N : ℕ) (G τ : ℕ → Finset (V j)), LFCSK8P.IvD (M j) (m j) N G τ ∧
      ∀ i < N, factorPrescription M f T j ⊆ G i → factorPrescription M f T j ⊆ τ i) :
    ∃ (N : ℕ) (G τ : ℕ → Finset X), LFCSK8P.IvD K (∑ j, m j) N G τ ∧
      ∀ i < N, T ⊆ G i → T ⊆ τ i := by
  classical
  choose n G τ hI hforce using hfactor
  let P := (j : Fin r) → Fin (n j)
  let facet (p : P) (j : Fin r) := G j (p j)
  let base (p : P) (j : Fin r) := τ j (p j)
  let pack (s : ∀ j, Finset (V j)) : Finset X := Finset.univ.biUnion fun j => (s j).image (f j)
  have hpck (s : ∀ j, Finset (V j)) (y : X) : y ∈ pack s ↔ ∃ j, ∃ x ∈ s j, f j x = y := by
    simp [pack]
  have pack_mono {s t : ∀ j, Finset (V j)} (h : ∀ j, s j ⊆ t j) : pack s ⊆ pack t := by
    intro y hy
    obtain ⟨j, x, hx, rfl⟩ := (hpck s y).mp hy
    exact (hpck t _).mpr ⟨j, x, h j hx, rfl⟩
  have hrow (p : P) (j : Fin r) := (hI j).1 (p j) (p j).isLt
  have hb (p : P) (j : Fin r) : base p j ⊆ facet p j := (hrow p j).2.1
  have hlocal (p : P) (j : Fin r) : facet p j ∈ M j :=
    (((hrow p j).2.2 _ (Finset.Subset.refl _)).mpr (hb p j)).1
  have hrecover (p : P) (j : Fin r) (x : V j) (hx : ∃ S ∈ M j, x ∈ S)
      (h : f j x ∈ pack (facet p)) : x ∈ facet p j := by
    obtain ⟨k, y, hy, hxy⟩ := (hpck _ _).mp h
    obtain ⟨rfl, hxy'⟩ := Sigma.mk.inj_iff.mp (hinj k j y x ⟨_, hlocal p k, hy⟩ hx hxy)
    exact (eq_of_heq hxy') ▸ hy
  let I : HXSPRDAux.Intervals K (∑ j, m j) P := {
    facet := fun p => pack (facet p)
    base := fun p => pack (base p)
    size := by
      intro p
      have hdis : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
          (fun j => (facet p j).image (f j)) := by
        intro j _ k _ hjk
        apply Finset.disjoint_left.mpr
        intro y hyj hyk
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hyj
        obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hyk
        exact hjk (congrArg Sigma.fst (hinj j k x z ⟨_, hlocal p j, hx⟩ ⟨_, hlocal p k, hz⟩
          (hxe.trans hze.symm)))
      change (Finset.univ.biUnion (fun j => (facet p j).image (f j))).card = _
      rw [Finset.card_biUnion hdis]
      apply Finset.sum_congr rfl
      intro j _
      have hj : Set.InjOn (f j) (facet p j : Set (V j)) := fun x hx y hy hxy =>
        eq_of_heq (Sigma.mk.inj_iff.mp (hinj j j x y ⟨_, hlocal p j, hx⟩ ⟨_, hlocal p j, hy⟩ hxy)).2
      exact (Finset.card_image_of_injOn hj).trans (hrow p j).1
    nested := fun p => pack_mono (hb p)
    inside := by
      intro p S hlo hhi
      let s (j : Fin r) := (facet p j).filter (fun x => f j x ∈ S)
      apply (hmem S).mpr
      refine ⟨s, ?_, ?_⟩
      · intro j
        exact (((hrow p j).2.2 _ (Finset.filter_subset _ _)).mpr fun x hx =>
          Finset.mem_filter.mpr ⟨hb p j hx, hlo ((hpck _ _).mpr ⟨j, x, hx, rfl⟩)⟩).1
      · intro y
        constructor
        · intro hy
          obtain ⟨j, x, hx, rfl⟩ := (hpck _ _).mp (hhi hy)
          exact ⟨j, x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
        · rintro ⟨j, x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
    least := by
      intro p q hsub j
      have hbase : base p j ⊆ facet q j := by
        intro x hx
        exact hrecover q j x ⟨_, hlocal p j, hb p j hx⟩ (hsub ((hpck _ _).mpr ⟨j, x, hx, rfl⟩))
      exact le_of_not_gt fun hlt => (((hrow p j).2.2 _ (hb p j)).mpr
        (Finset.Subset.refl _)).2 (q j) hlt hbase
    cover := by
      intro S hS
      obtain ⟨s, hs, hS⟩ := (hmem S).mp hS
      let p : P := fun j => ⟨Nat.find ((hI j).2 (s j) (hs j)), (Nat.find_spec ((hI j).2 (s j) (hs j))).1⟩
      have hle (j : Fin r) : s j ⊆ facet p j := (Nat.find_spec ((hI j).2 (s j) (hs j))).2
      have hge (j : Fin r) : base p j ⊆ s j := by
        apply ((hrow p j).2.2 _ (hle j)).mp
        refine ⟨hs j, fun i hi hsub => ?_⟩
        exact Nat.find_min ((hI j).2 (s j) (hs j)) hi ⟨lt_trans hi (p j).isLt, hsub⟩
      have heq : S = pack s := Finset.ext fun y => (hS y).trans (hpck s y).symm
      exact ⟨p, by rw [heq]; exact pack_mono hge, by rw [heq]; exact pack_mono hle⟩ }
  apply flatten_forced_intervals I T
  intro p hT y hy
  obtain ⟨j, x, hx, rfl⟩ := (hpck _ _).mp (hT hy)
  have mem_factor (z : V j) : z ∈ factorPrescription M f T j ↔
      (∃ S ∈ M j, z ∈ S) ∧ f j z ∈ T := by
    simp [factorPrescription]
  have hpresc : factorPrescription M f T j ⊆ facet p j := by
    intro z hz
    obtain ⟨hzlocal, hzT⟩ := (mem_factor z).mp hz
    exact hrecover p j z hzlocal (hT hzT)
  have hxp := (mem_factor x).mpr ⟨⟨_, hlocal p j, hx⟩, hy⟩
  exact (hpck _ _).mpr ⟨j, x, hforce j (p j) (p j).isLt hpresc hxp, rfl⟩

open F1 HXT486 HXRF

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The prescribed interval problem on normal-form blocks without neutral atoms. -/
def NeutralFreeBlocks : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ)
    (b : Q.G) (T : Finset (AtomOf (CPFVtx Q.B))),
    IsNF Q L u 1 → IsBlockOrder Q L tb → Ablk Q F u 1 L b = ∅ →
    (Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b).Nonempty →
    ∃ (N : ℕ) (G τ : ℕ → Finset (AtomOf (CPFVtx Q.B))),
      LFCSK8P.IvD (Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b)
        ((piece Q (some F) u 1).sup Finset.card) N G τ ∧
      ∀ i < N, T ⊆ G i → T ⊆ τ i

theorem E1_of_neutral_free_blocks (h : NeutralFreeBlocks) : E1 := by
  classical
  intro Q F w σ _ _ g L tb hnf ht
  let u := g * w * g⁻¹
  let σ₀ := U04Aux.moveFace Q g σ
  let m := (piece Q (some F) u 1).sup Finset.card
  refine ⟨m, ?_⟩
  intro b
  obtain ⟨r, C, v, w', S, t, f, hpart, hinj, hfaces, hdim⟩ :=
    FACP.unitProof_FACP SHX.dimrho Q F u L hnf tb ht b
  let A := Ablk Q F u 1 L b
  let M (j : Fin r) := Ublk (C j) F (v j) 1 (S j) (w' j) \ Oblk (C j) F (v j) 1 (S j) (t j) (w' j)
  let sizes (j : Fin r) := (piece (C j) (some F) (v j) 1).sup Finset.card
  have hvertex (j : Fin r) (x : AtomOf (CPFVtx (C j).B)) (hx : ∃ s ∈ M j, x ∈ s) :
      ({x} : Finset _) ∈ piece (C j) (some F) (v j) 1 := by
    obtain ⟨s, hs, hx⟩ := hx
    have hsU : s ∈ Ublk (C j) F (v j) 1 (S j) (w' j) := (Finset.mem_sdiff.mp hs).1
    exact (U04Aux.piece_complex (C j) F (v j) 1).2 s (Finset.mem_filter.mp hsU).1 {x}
      (Finset.singleton_subset_iff.mpr hx)
  have hf (j : Fin r) : ∃ (N : ℕ) (G τ : ℕ → Finset (AtomOf (CPFVtx (C j).B))),
      LFCSK8P.IvD (M j) (sizes j) N G τ ∧
        ∀ i < N, factorPrescription M f (σ₀ \ A) j ⊆ G i → factorPrescription M f (σ₀ \ A) j ⊆ τ i := by
    by_cases hj : (M j).Nonempty
    · exact h (C j) F (v j) (S j) (t j) (w' j) _ (hpart j).1 (hpart j).2.1 (hpart j).2.2 hj
    · have he : M j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj
      refine ⟨0, fun _ => ∅, fun _ => ∅, ?_, by simp⟩
      rw [he]
      exact ⟨by simp, by simp⟩
  obtain ⟨N, G, τ, hI, hforce⟩ := prescribed_product M
    (Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b) sizes f (σ₀ \ A)
    (fun j k x y hx hy => hinj j k x y (hvertex j x hx) (hvertex k y hy)) hfaces hf
  refine ⟨N, ∑ j, sizes j, G, τ, hI, ?_, ?_⟩
  · have hm : (m : ℤ) = dim (piece Q (some F) u 1) + 1 := by simp [dim, m]
    have hs (j : Fin r) : (sizes j : ℤ) = dim (piece (C j) (some F) (v j) 1) + 1 := by simp [dim, sizes]
    have hsize : (((∑ j, sizes j) + A.card : ℕ) : ℤ) = m := by
      rw [Nat.cast_add, Nat.cast_sum, hm, hdim]
      simp_rw [hs]
      exact add_comm _ _
    exact_mod_cast hsize
  · intro i hi hsub
    apply hforce i hi
    intro x hx
    obtain ⟨hxσ, hxA⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hsub hxσ)).resolve_right hxA

/-- The two kinds of nonempty neutral-free block in the library exhaust the
remaining inputs to the factorization theorem. -/
theorem neutral_free_blocks_of_first_and_core
    (first : ∀ (Q : CoxFactor) (B : HXFRSTAux.Block Q) (T : Finset (AtomOf (CPFVtx Q.B))),
      ∃ (N : ℕ) (G τ : ℕ → Finset (AtomOf (CPFVtx Q.B))),
        LFCSK8P.IvD (B.U \ B.O) ((piece Q (some B.F) B.u 1).sup Finset.card) N G τ ∧
        ∀ i < N, T ⊆ G i → T ⊆ τ i)
    (core : ∀ (Q : CoxFactor) (B : HXTMAINAux.Block Q) (T : Finset (AtomOf (CPFVtx Q.B))),
      ∃ (N : ℕ) (G τ : ℕ → Finset (AtomOf (CPFVtx Q.B))),
        LFCSK8P.IvD (B.U \ B.O) ((piece Q (some B.F) B.u 1).sup Finset.card) N G τ ∧
        ∀ i < N, T ⊆ G i → T ⊆ τ i) :
    NeutralFreeBlocks := by
  intro Q F u L tb b T hnf ht hA hnew
  obtain ⟨z, hz⟩ := U03Aux.blockMin_exists Q L b
  by_cases h₁ : z = 1
  · subst z
    exact first Q ⟨F, u, L, hnf, tb, ht, b, hz, hA⟩ T
  · obtain ⟨S, hS⟩ := hnew
    have hnew' : NewFace Q F u 1 L tb b := ⟨S, (Finset.mem_sdiff.mp hS).1, (Finset.mem_sdiff.mp hS).2⟩
    have hc : IsCoreBlock Q F u 1 L b z :=
      ⟨hA, NDSC.unitProof_NDSC Q F u L hnf tb ht b z hz hA hnew'⟩
    have hm := HXSBLKAux.mixedOfNew Q F u L tb b z hnf ht hz h₁ hA hnew'
    exact core Q ⟨F, u, L, hnf, hm, tb, ht, b, z, hz, hc, h₁, hnew'⟩ T

/-- Opposite regular base point in the actual restricted arrangement of a
normal-form block, with signs on all stabilizer roots. -/
theorem exists_opposite_regular (Q : CoxFactor) (q : Q.B →₀ ℝ) (g₀ : Q.G)
    (a : Q.B →₀ ℝ) (ha : CHT.InE Q g₀ a) :
    ∃ b, CHT.RegE Q q g₀ b ∧ ∀ γ ∈ RSD.PhiG Q q,
      (0 < bf Q γ a → bf Q γ b < 0) ∧ (bf Q γ a < 0 → 0 < bf Q γ b) := by
  classical
  let E := (grp Q g₀).eqLocus (-LinearMap.id)
  let f (γ : Q.B →₀ ℝ) : E →ₗ[ℝ] ℝ := ((F16.CoxeterMatrix.geometricForm Q.M) γ).comp E.subtype
  let forms := ((U09pAux.allRoots Q).image f).filter (· ≠ 0)
  have hforms (γ : Q.B →₀ ℝ) (hγ : γ ∈ RSD.PhiG Q q) (hf : f γ ≠ 0) : f γ ∈ forms :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ((U09pAux.mem_allRoots Q).mpr hγ.1), hf⟩
  have hne (l : E →ₗ[ℝ] ℝ) (hl : l ∈ forms) : l ≠ 0 := by
    simp only [forms, Finset.mem_filter] at hl
    exact hl.2
  obtain ⟨b, hb⟩ := opposite_point forms hne (⟨a, ha⟩ : E)
  refine ⟨b.val, ⟨b.property, ?_⟩, ?_⟩
  · rintro γ hγ ⟨x, hx, hfx⟩
    have hf : f γ ≠ 0 := by
      intro hz
      exact hfx (congrArg (fun l : E →ₗ[ℝ] ℝ => l ⟨x, hx⟩) hz)
    exact (hb _ (hforms γ hγ hf)).1
  · intro γ hγ
    by_cases hf : f γ = 0
    · have hz : bf Q γ a = 0 := congrArg (fun l : E →ₗ[ℝ] ℝ => l ⟨a, ha⟩) hf
      simp [hz]
    · exact (hb _ (hforms γ hγ hf)).2

omit [FiniteDimensional ℝ E] in
private theorem simplicial_wall (U : Submodule ℝ E) {k : ℕ} (r : Fin k → E)
    (W : Finset (E →ₗ[ℝ] ℝ)) (hi : LinearIndependent ℝ r)
    (hcone : ∀ x, (x ∈ U ∧ ∀ w ∈ W, 0 ≤ w x) ↔
      ∃ c : Fin k → ℝ, (∀ j, 0 ≤ c j) ∧ x = Fintype.linearCombination ℝ r c)
    (i : Fin k) : ∃ w ∈ W, 0 < w (r i) ∧ ∀ j, j ≠ i → w (r j) = 0 := by
  classical
  let A := Fintype.linearCombination ℝ r
  have evalA (w : E →ₗ[ℝ] ℝ) (c : Fin k → ℝ) : w (A c) = ∑ j, c j * w (r j) := by
    simp [A, Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul]
  have hsingle (j : Fin k) : A (Pi.single j 1) = r j := by simp [A]
  have hr (j : Fin k) : r j ∈ U ∧ ∀ w ∈ W, 0 ≤ w (r j) := by
    apply (hcone (r j)).mpr
    refine ⟨Pi.single j 1, fun l => ?_, (hsingle j).symm⟩
    by_cases h : l = j <;> simp [h]
  let other (j : Fin k) : ℝ := if j = i then 0 else 1
  let a := A other
  have ha : a ∈ U ∧ ∀ w ∈ W, 0 ≤ w a := by
    apply (hcone a).mpr
    refine ⟨other, fun j => ?_, rfl⟩
    by_cases h : j = i <;> simp [other, h]
  by_contra hwall
  have hp : ∀ᶠ t : ℝ in small, ∀ w ∈ W, 0 ≤ w (a + t • (-r i)) := by
    apply (eventually_all_finset W).mpr
    intro w hw
    by_cases hwpos : 0 < w (r i)
    · have hapos : 0 < w a := by
        by_contra! hn
        have hz : w a = 0 := le_antisymm hn (ha.2 w hw)
        change w (A other) = 0 at hz
        rw [evalA] at hz
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (show 0 ≤ other j from by by_cases h : j = i <;> simp [other, h])
            ((hr j).2 w hw))).mp hz
        apply hwall ⟨w, hw, hwpos, fun j hj => ?_⟩
        simpa [other, hj] using hterm j (Finset.mem_univ j)
      filter_upwards [linePos hapos (w (-r i))] with t ht
      simpa only [map_add, map_smul, smul_eq_mul] using ht.le
    · have hz : w (r i) = 0 := le_antisymm (le_of_not_gt hwpos) ((hr i).2 w hw)
      exact Eventually.of_forall fun t => by simpa [hz] using ha.2 w hw
  obtain ⟨t, ht, hp⟩ := (posSmall.and hp).exists
  obtain ⟨c, hc, hex⟩ := (hcone _).mp ⟨U.add_mem ha.1 (U.smul_mem t (U.neg_mem (hr i).1)), hp⟩
  let c' := other + t • (-(Pi.single i 1) : Fin k → ℝ)
  have hc' : A c' = a + t • (-r i) := by simp only [c', map_add, map_smul, map_neg, hsingle, a]
  have heq : c = c' := hi.fintypeLinearCombination_injective (hex.symm.trans hc'.symm)
  have hci : 0 ≤ c' i := heq ▸ hc i
  have hh : 0 ≤ -t := by simpa [c', other] using hci
  linarith

/-- Every ray of an actual chamber has an oriented stabilizer root that
vanishes on all of its other rays and is positive on that ray. -/
theorem chart_ray_wall (Q : CoxFactor) {q d : Q.B →₀ ℝ} {g₀ : Q.G} {k : ℕ}
    {r : Fin k → (Q.B →₀ ℝ)} (hr : CHT.IsRays Q q g₀ d k r) (i : Fin k) :
    ∃ γ ∈ RSD.PhiG Q q, 0 < bf Q γ (r i) ∧ ∀ j, j ≠ i → bf Q γ (r j) = 0 := by
  classical
  let E := (grp Q g₀).eqLocus (-LinearMap.id)
  let f (γ : Q.B →₀ ℝ) : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ := (F16.CoxeterMatrix.geometricForm Q.M) γ
  let roots := (U09pAux.allRoots Q).filter (fun γ => γ ∈ RSD.PhiG Q q ∧ 0 < bf Q γ d)
  let forms := roots.image f
  have hroots (γ : Q.B →₀ ℝ) : γ ∈ roots ↔ γ ∈ RSD.PhiG Q q ∧ 0 < bf Q γ d := by
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · exact fun h => Finset.mem_filter.mpr ⟨(U09pAux.mem_allRoots Q).mpr h.1.1, h⟩
  have hch (x : Q.B →₀ ℝ) : (x ∈ E ∧ ∀ w ∈ forms, 0 ≤ w x) ↔ x ∈ CHT.ChE Q q g₀ d := by
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun γ hγ hpos => h (f γ) (Finset.mem_image_of_mem _ ((hroots γ).mpr ⟨hγ, hpos⟩))⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun w hw => ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hw
      exact h γ ((hroots γ).mp hγ).1 ((hroots γ).mp hγ).2
  have hcone (x : Q.B →₀ ℝ) : (x ∈ E ∧ ∀ w ∈ forms, 0 ≤ w x) ↔
      ∃ c : Fin k → ℝ, (∀ j, 0 ≤ c j) ∧ x = Fintype.linearCombination ℝ r c := by
    rw [hch x, hr.2]
    simp only [Set.mem_ofPred_eq, Fintype.linearCombination_apply]
  obtain ⟨w, hw, hpos, hzero⟩ := simplicial_wall E r forms hr.1 hcone i
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨γ, ((hroots γ).mp hγ).1, hpos, hzero⟩

private theorem opposite_coordinate_descent (Q : CoxFactor) {q d b : Q.B →₀ ℝ} {g₀ : Q.G}
    {k n : ℕ} {r : Fin k → (Q.B →₀ ℝ)} (hr : CHT.IsRays Q q g₀ d k r)
    {idx : Fin n → Fin k} (hi : Function.Injective idx) (s : Fin n → ℝ)
    (hopp : ∀ γ ∈ RSD.PhiG Q q, 0 < bf Q γ (THMT.comb Q (r ∘ idx) s) → bf Q γ b < 0)
    (i : Fin n) (hs : 0 < s i) :
    ∃ γ ∈ RSD.PhiG Q q, 0 < bf Q γ (r (idx i)) ∧
      (∀ j, j ≠ idx i → bf Q γ (r j) = 0) ∧ bf Q γ b < 0 := by
  obtain ⟨γ, hγ, hpos, hzero⟩ := chart_ray_wall Q hr (idx i)
  refine ⟨γ, hγ, hpos, hzero, hopp γ hγ ?_⟩
  have eq : bf Q γ (THMT.comb Q (r ∘ idx) s) = s i * bf Q γ (r (idx i)) := by
    change (F16.CoxeterMatrix.geometricForm Q.M γ) (∑ j, s j • r (idx j)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_eq_single i
    · intro j _ hj
      change s j * bf Q γ (r (idx j)) = 0
      rw [hzero _ (fun h => hj (hi h)), mul_zero]
    · simp
  rw [eq]
  exact mul_pos hs hpos

/-- The opposite regular choice supplies `side` in the encoded core chart. -/
theorem side_in_core_chart (Q : CoxFactor) {F : F16.Refl} {q b : Q.B →₀ ℝ} {g₀ : Q.G}
    (C : HXTMAINAux.Chart Q F q g₀) (T : Finset (Fin C.n → ℝ))
    (hopp : ∀ γ ∈ RSD.PhiG Q q,
      0 < bf Q γ (THMT.comb Q C.r (∑ e ∈ T, e)) → bf Q γ b < 0) :
    ∀ w ∈ THMT.walls C.n, 0 < w (∑ e ∈ T, e) → w ∈ C.ds b := by
  classical
  intro w hw hpos
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    opposite_coordinate_descent Q C.rays C.idx_inj (∑ e ∈ T, e) hopp i hpos⟩, rfl⟩

/-- The opposite regular choice supplies `side` in the encoded first chart. -/
theorem side_in_first_chart (Q : CoxFactor) {F : F16.Refl} {q b : Q.B →₀ ℝ} {g₀ : Q.G}
    (C : HXFRSTAux.Chart Q F q g₀) (T : Finset (Fin C.n → ℝ))
    (hopp : ∀ γ ∈ RSD.PhiG Q q,
      0 < bf Q γ (THMT.comb Q C.r (∑ e ∈ T, e)) → bf Q γ b < 0) :
    ∀ w ∈ THMT.walls C.n, 0 < w (∑ e ∈ T, e) → w ∈ C.ds b := by
  classical
  intro w hw hpos
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    opposite_coordinate_descent Q C.rays C.idx_inj (∑ e ∈ T, e) hopp i hpos⟩, rfl⟩

/-- Assemble the prescribed intervals of finitely many pieces in chamber order
and in decreasing order of the piece data's values within a piece. -/
theorem assemble_prescribed_pieces {V : Type*} [LinearOrder V] {ι : Type*} [Finite ι]
    {U O : Finset (Finset V)} {d : ℤ} {m : ℕ} {rk : ι → ℕ} {Fs : ι → Finset (Finset V)}
    {τ : ι → Finset V → Finset V} {val : ι → Finset V → ℝ}
    {Own : ι → Finset V → Prop} {Fac : ι → Finset V → Finset V}
    (hm : (m : ℤ) = d + 1) (hU : IsComplex U) (h : TASM.PieceData U O d rk Fs τ val Own Fac)
    (T : Finset V) (hforce : ∀ i F, F ∈ Fs i → T ⊆ F → T ⊆ τ i F) :
    ∃ (N : ℕ) (G R : ℕ → Finset V), LFCSK8P.IvD (U \ O) m N G R ∧
      ∀ i < N, T ⊆ G i → T ⊆ R i := by
  classical
  let _ := Fintype.ofFinite ι
  let P := (i : ι) × ↥(Fs i)
  let key (p : P) : ℕ ×ₗ Fin (Fintype.card ι) ×ₗ ℝ :=
    toLex (rk p.1, toLex (Fintype.equivFin ι p.1, -val p.1 p.2.val))
  obtain ⟨pos, hpos⟩ := HXTASMAux.numberByKey key
  have compare (p q : P) (hsub : τ p.1 p.2.val ⊆ q.2.val) : pos p ≤ pos q := by
    rcases p with ⟨i, F, hF⟩
    rcases q with ⟨j, H, hH⟩
    obtain ⟨ho, he⟩ := (h.interval i F hF (τ i F) (h.facet i F hF).2.2).mp (Finset.Subset.refl _)
    rcases h.far i (τ i F) ho j H hH hsub with hsame | hd
    · subst j
      by_cases heq : H = F
      · subst H
        exact le_rfl
      · have hv := h.first i (τ i F) ho H hH hsub (fun hHF => heq (hHF.trans he))
        rw [he] at hv
        exact le_of_lt (hpos _ _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, neg_lt_neg hv⟩)⟩)))
    · exact le_of_lt (hpos _ _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hd)))
  let I : HXSPRDAux.Intervals (U \ O) m (Fin (Fintype.card P)) := {
    facet := fun p => (pos.symm p).2.val
    base := fun p => τ (pos.symm p).1 (pos.symm p).2.val
    size := fun p => by exact_mod_cast (h.facet _ _ (pos.symm p).2.property).2.1.trans hm.symm
    nested := fun p => (h.facet _ _ (pos.symm p).2.property).2.2
    inside := by
      intro i S hlo hhi
      let p := pos.symm i
      have hS := (h.interval _ _ p.2.property S hhi).mp hlo
      exact Finset.mem_sdiff.mpr ⟨hU.2 _ (h.facet _ _ p.2.property).1 _ hhi, (h.own _ _ hS.1).1⟩
    least := by
      intro i j hs
      simpa only [pos.apply_symm_apply] using compare (pos.symm i) (pos.symm j) hs
    cover := by
      intro S hS
      obtain ⟨hSU, hSO⟩ := Finset.mem_sdiff.mp hS
      obtain ⟨i, hi⟩ := h.cover S hSU hSO
      obtain ⟨_, hFi, hSF⟩ := h.own i S hi
      refine ⟨pos ⟨i, Fac i S, hFi⟩, ?_⟩
      rw [pos.symm_apply_apply]
      exact ⟨(h.interval i (Fac i S) hFi S hSF).mpr ⟨hi, rfl⟩, hSF⟩ }
  exact flatten_forced_intervals I T (fun p => hforce (pos.symm p).1 _ (pos.symm p).2.property)

private theorem positive_chart_coordinate {n : ℕ} {S : Finset (Fin n → ℝ)} {c : Fin n → ℝ}
    (hc : c ∈ RelInt S) (hS : ∀ e ∈ S, ∀ j, 0 ≤ e j) (i : Fin n)
    (hi : 0 < (∑ e ∈ S, e) i) : 0 < c i := by
  have h := HXTMAINAux.relInt_wall hc hS i
  refine lt_of_le_of_ne h.1 fun hz => ?_
  have he := h.2.mp hz.symm
  exact (ne_of_gt hi) (by rw [Finset.sum_apply]; exact Finset.sum_eq_zero he)

/-- Move the admissible point of an encoded core piece so that each listed
facet containing the prescribed atom face has its atoms in the restriction. -/
theorem prescribed_core_piece_base {Q : CoxFactor} {B : HXTMAINAux.Block Q} (P : HXTMAINAux.Parts B)
    (T : Finset (AtomOf (CPFVtx Q.B))) (i : P.Idx)
    (hopp : ∀ γ ∈ RSD.PhiG Q B.q, 0 < bf Q γ (B.point T) → bf Q γ P.b0 < 0) :
    ∃ p, IsBase (B.cells (P.chamber i)) (THMT.walls _) ((P.chamber i).ds P.b0) (P.data i).Ls p ∧
      ∀ G ∈ P.Fs i, T ⊆ G → ∀ e ∈ T,
        InTau p (P.S i G) (B.coor (P.chamber i) (THMT.vec Q B.z e)) := by
  classical
  by_cases h : ∃ G ∈ P.Fs i, T ⊆ G
  · obtain ⟨G, hG, hTG⟩ := h
    obtain ⟨hU, hR, _⟩ := Finset.mem_filter.mp hG
    have hRep := B.rep_down P.lift hU hR hTG
    let C := P.chamber i
    have hc := (B.center_spec P.rs P.fa P.cc P.lift hRep).1
    have he : THMT.comb Q (C.r) (B.center C T) = B.point T := P.center_eq hRep
    have hside : ∀ w ∈ THMT.walls C.n, 0 < w (∑ e ∈ P.S i T, e) → w ∈ C.ds P.b0 := by
      intro w hw hpos
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have hcen := positive_chart_coordinate hc (P.encoded hRep).2.1 j hpos
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        opposite_coordinate_descent Q C.rays C.idx_inj (B.center C T)
          (fun γ hγ hγpos => hopp γ hγ (he ▸ hγpos)) j hcen⟩, rfl⟩
    obtain ⟨p, hp, hf⟩ := prescribed_base (P.data i).setting (P.data i).basePt (P.S i T) hside
    refine ⟨p, hp, fun J hJ hTJ e heT => ?_⟩
    have hFx : P.FX i (P.S i J) := (Finset.mem_filter.mp hJ).2.2
    exact hf _ hFx (Finset.image_mono _ hTJ) _ (Finset.mem_image_of_mem _ heT)
  · exact ⟨(P.data i).p, (P.data i).basePt, fun G hG hTG => (h ⟨G, hG, hTG⟩).elim⟩

/-- Move the admissible point of an encoded first piece, using its empty list
of strict forms. -/
theorem prescribed_first_piece_base {Q : CoxFactor} {B : HXFRSTAux.Block Q} (P : HXFRSTAux.Parts B)
    (T : Finset (AtomOf (CPFVtx Q.B))) (i : P.Idx)
    (hopp : ∀ γ ∈ RSD.PhiG Q B.q, 0 < bf Q γ (B.point T) → bf Q γ P.b0 < 0) :
    ∃ p, IsBase (B.cells (P.chamber i)) (THMT.walls _) ((P.chamber i).ds P.b0) ∅ p ∧
      ∀ G ∈ P.Fs i, T ⊆ G → ∀ e ∈ T,
        InTau p (P.S i G) (B.coor (P.chamber i) (THMT.vec Q B.z e)) := by
  classical
  by_cases h : ∃ G ∈ P.Fs i, T ⊆ G
  · obtain ⟨G, hG, hTG⟩ := h
    obtain ⟨hU, hR, _⟩ := Finset.mem_filter.mp hG
    have hRep := B.rep_down P.lift hU hR hTG
    let C := P.chamber i
    have hc := (B.center_spec P.rs P.fa P.cc P.lift hRep).1
    have he : THMT.comb Q (C.r) (B.center C T) = B.point T := P.center_eq hRep
    have hside : ∀ w ∈ THMT.walls C.n, 0 < w (∑ e ∈ P.S i T, e) → w ∈ C.ds P.b0 := by
      intro w hw hpos
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have hcen := positive_chart_coordinate hc (P.encoded hRep).2.1 j hpos
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        opposite_coordinate_descent Q C.rays C.idx_inj (B.center C T)
          (fun γ hγ hγpos => hopp γ hγ (he ▸ hγpos)) j hcen⟩, rfl⟩
    obtain ⟨p, hp, hf⟩ := prescribed_base (P.data i).setting (P.data i).basePt (P.S i T) hside
    refine ⟨p, hp, fun J hJ hTJ e heT => ?_⟩
    have hFx : P.FX i (P.S i J) := (Finset.mem_filter.mp hJ).2.2
    exact hf _ hFx (Finset.image_mono _ hTJ) _ (Finset.mem_image_of_mem _ heT)
  · exact ⟨(P.data i).p, (P.data i).basePt, fun G hG hTG => (h ⟨G, hG, hTG⟩).elim⟩

private theorem attach_encoded_piece {V : Type*} [LinearOrder V] (U : Finset (Finset V))
    (hU : IsComplex U) (f : V → E) (enc : Finset V → Finset E)
    (henc : ∀ F, enc F = F.image f) (Rep : Finset V → Prop)
    (hdown : ∀ F ∈ U, Rep F → ∀ S ⊆ F, Rep S)
    (hcell : ∀ C ∈ K, ∃ F ∈ U, Rep F ∧ enc F = C)
    (hinj : ∀ F ∈ U, ∀ H ∈ U, Rep F → Rep H → ∀ x ∈ F, ∀ y ∈ H, f x = f y → x = y)
    (h : Setting K Ws Ds Ls) (hp : IsBase K Ws Ds Ls p)
    (g : E → ℝ) (gF : Finset E → E →ₗ[ℝ] ℝ) (hk : IsKinked K Ws Ls g gF) :
    let Fs := U.filter fun F => Rep F ∧ FacetX K Ws Ls (enc F)
    let Own (S : Finset V) := S ∈ U ∧ Rep S ∧ CellX K Ws Ls (enc S) ∧ ¬ InDescent Ds (enc S)
    let τ (F : Finset V) := F.filter (fun e => InTau p (enc F) (f e))
    ∃ Fac : Finset V → Finset V,
      (∀ F ∈ Fs, F.card = Module.finrank ℝ E) ∧
      (∀ S, Own S → Fac S ∈ Fs ∧ S ⊆ Fac S) ∧
      (∀ F ∈ Fs, ∀ S ⊆ F, τ F ⊆ S ↔ Own S ∧ Fac S = F) ∧
      ∀ S, Own S → ∀ F ∈ Fs, S ⊆ F → F ≠ Fac S → gF (enc F) p < gF (enc (Fac S)) p := by
  classical
  intro Fs Own τ
  have hFs (F : Finset V) : F ∈ Fs ↔ F ∈ U ∧ Rep F ∧ FacetX K Ws Ls (enc F) := by
    simp only [Fs, Finset.mem_filter]
  have enc_mono {S F : Finset V} (hSF : S ⊆ F) : enc S ⊆ enc F := by
    rw [henc S, henc F]
    exact Finset.image_mono f hSF
  have hsub {S F : Finset V} (hS : S ∈ U) (hF : F ∈ U) (hSR : Rep S) (hFR : Rep F) :
      enc S ⊆ enc F ↔ S ⊆ F := by
    refine ⟨fun hs x hx => ?_, enc_mono⟩
    rw [henc S, henc F] at hs
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (hs (Finset.mem_image_of_mem _ hx))
    exact hinj F hF S hS hFR hSR y hy x hx he ▸ hy
  have hInject {S F : Finset V} (hS : S ∈ U) (hF : F ∈ U) (hSR : Rep S) (hFR : Rep F)
      (he : enc S = enc F) : S = F :=
    Finset.Subset.antisymm ((hsub hS hF hSR hFR).mp he.subset) ((hsub hF hS hFR hSR).mp he.symm.subset)
  have hA := BASEPT.unitProof_BASEPT.2.1 E K Ws Ds Ls h p hp
  have hB := BASEPT.unitProof_BASEPT.2.2.1 E K Ws Ds Ls h p hp
  have hC := BASEPT.unitProof_BASEPT.2.2.2 E K Ws Ds Ls h p hp g gF hk
  have hattach (S : Finset V) (ho : Own S) :
      ∃ F ∈ Fs, S ⊆ F ∧ NegOff p (enc F) (enc S) := by
    obtain ⟨C, ⟨hCx, hSC, hn⟩, _⟩ := hA _ ho.2.2.1 ho.2.2.2
    obtain ⟨F, hF, hFR, rfl⟩ := hcell C hCx.1.1
    exact ⟨F, (hFs F).mpr ⟨hF, hFR, hCx⟩, (hsub ho.1 hF ho.2.1 hFR).mp hSC, hn⟩
  let Fac (S : Finset V) := if ho : Own S then (hattach S ho).choose else ∅
  have hFac (S : Finset V) (ho : Own S) : Fac S ∈ Fs ∧ S ⊆ Fac S ∧ NegOff p (enc (Fac S)) (enc S) := by
    simpa only [Fac, dite_eq_left ho] using (hattach S ho).choose_spec
  refine ⟨Fac, ?_, fun S ho => ⟨(hFac S ho).1, (hFac S ho).2.1⟩, ?_, ?_⟩
  · intro F hf
    obtain ⟨hF, hFR, hFx⟩ := (hFs F).mp hf
    have hcard := Finset.card_image_of_injOn (fun x hx y hy he => hinj F hF F hF hFR hFR x hx y hy he)
    exact hcard.symm.trans ((congrArg Finset.card (henc F)).symm.trans hFx.2)
  · intro F hf S hSF
    obtain ⟨hF, hFR, hFx⟩ := (hFs F).mp hf
    have hSU := hU.2 _ hF _ hSF
    have hSR := hdown F hF hFR S hSF
    have hτ : τ F ⊆ S ↔ ∀ z, InTau p (enc F) z → z ∈ enc S := by
      constructor
      · intro h z hz
        have hzF : z ∈ F.image f := henc F ▸ hz.1
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzF
        rw [henc S]
        exact Finset.mem_image_of_mem _ (h (Finset.mem_filter.mpr ⟨hx, hz⟩))
      · intro h x hx
        obtain ⟨hxF, hxp⟩ := Finset.mem_filter.mp hx
        have hxS : f x ∈ S.image f := henc S ▸ h _ hxp
        obtain ⟨y, hyS, he⟩ := Finset.mem_image.mp hxS
        exact hinj S hSU F hF hSR hFR y hyS x hxF he ▸ hyS
    rw [hτ, ← hB _ hFx _ (enc_mono hSF)]
    constructor
    · rintro ⟨hSx, hSnd, hn⟩
      have ho : Own S := ⟨hSU, hSR, hSx, hSnd⟩
      obtain ⟨hFa, hSFa, hNa⟩ := hFac S ho
      obtain ⟨hFaU, hFaR, hFax⟩ := (hFs _).mp hFa
      have he := (hA _ hSx hSnd).unique ⟨hFax, enc_mono hSFa, hNa⟩ ⟨hFx, enc_mono hSF, hn⟩
      exact ⟨ho, hInject hFaU hF hFaR hFR he⟩
    · rintro ⟨ho, rfl⟩
      exact ⟨ho.2.2.1, ho.2.2.2, (hFac S ho).2.2⟩
  · intro S ho F hf hSF hne
    obtain ⟨hFa, hSFa, hNa⟩ := hFac S ho
    obtain ⟨hFaU, hFaR, hFax⟩ := (hFs _).mp hFa
    obtain ⟨hFU, hFR, hFx⟩ := (hFs F).mp hf
    exact hC _ ho.2.2.1 ho.2.2.2 _ hFax (enc_mono hSFa) hNa _ hFx
      (enc_mono hSF) (fun he => hne (hInject hFU hFaU hFR hFaR he))

set_option maxHeartbeats 3000000 in
/-- Assemble a core block from its library chart pieces at a regular base
opposite the prescribed face. -/
theorem prescribed_core_block_from_parts {Q : CoxFactor} {B : HXTMAINAux.Block Q} (P : HXTMAINAux.Parts B)
    (T : Finset (AtomOf (CPFVtx Q.B)))
    (hopposite : ∀ γ ∈ RSD.PhiG Q B.q, 0 < bf Q γ (B.point T) → bf Q γ P.b0 < 0) :
    ∃ (N : ℕ) (G τ : ℕ → Finset (AtomOf (CPFVtx Q.B))),
      LFCSK8P.IvD (B.U \ B.O) ((piece Q (some B.F) B.u 1).sup Finset.card) N G τ ∧
      ∀ i < N, T ⊆ G i → T ⊆ τ i := by
  classical
  let _ : Finite P.Idx := Finite.of_surjective
    (fun S : HXTMAINAux.Parts.New B => (⟨P.key S, S, rfl⟩ : P.Idx))
    (fun i => ⟨P.seed i, Subtype.ext (P.seed_key i)⟩)
  choose p hp hforce using fun i => prescribed_core_piece_base P T i hopposite
  let f (i : P.Idx) (x : AtomOf (CPFVtx Q.B)) := B.coor (P.chamber i) (THMT.vec Q B.z x)
  let τ (i : P.Idx) (F : Finset (AtomOf (CPFVtx Q.B))) := F.filter (fun x => InTau (p i) (P.S i F) (f i x))
  have hloc (i : P.Idx) := attach_encoded_piece B.U B.uc (f i) (P.S i)
    (fun S => by
      ext x
      change x ∈ B.enc (P.chamber i) S ↔ _
      simp only [HXTMAINAux.Block.enc, Finset.mem_image, f])
    (B.Rep (P.chamber i).h)
    (fun F hF hFR _ hSF => B.rep_down P.lift hF hFR hSF)
    (fun S hS => by
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨F, (Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2, rfl⟩)
    (fun F hF H hH hFR hHR x hx y hy hxy => B.vec_inj P.lift hF hH hx hy
      ((B.vertex_coords P.rs P.fa P.cc P.lift hFR hx).2.symm.trans
        ((congrArg (THMT.comb Q (P.chamber i).r) hxy).trans (B.vertex_coords P.rs P.fa P.cc P.lift hHR hy).2)))
    (P.data i).setting (hp i) (P.data i).g (P.data i).gF (P.data i).kinked
  choose Fac hsize hown hint hfirst using hloc
  have hpieces : TASM.PieceData B.U B.O B.dimK P.rk P.Fs τ
      (fun i F => (P.data i).gF (P.S i F) (p i)) P.Own Fac := by
    constructor
    · intro i F hF
      have hc := hsize i F hF
      rw [Module.finrank_fin_fun] at hc
      exact ⟨(Finset.mem_filter.mp hF).1, (congrArg (fun n : ℕ => (n : ℤ)) hc).trans (P.data i).dimension,
        Finset.filter_subset _ _⟩
    · exact fun _ => P.cover
    · intro i S ho
      exact ⟨(B.new_iff P.lift ho.1).mp ((P.data i).cell_new ho.2.1 ho.2.2.1), hown i S ho⟩
    · exact hint
    · exact fun _ _ ho _ _ hF hS => P.far ho hF hS
    · exact hfirst
  have hm : (((piece Q (some B.F) B.u 1).sup Finset.card : ℕ) : ℤ) = B.dimK + 1 := by simp [dim]
  exact assemble_prescribed_pieces hm B.uc hpieces T
    (fun i G hG hTG e he => Finset.mem_filter.mpr ⟨hTG he, hforce i G hG hTG e he⟩)

set_option maxHeartbeats 3000000 in
/-- Assemble a first block using the empty-old-family chart pieces. -/
theorem prescribed_first_block_from_parts {Q : CoxFactor} {B : HXFRSTAux.Block Q} (P : HXFRSTAux.Parts B)
    (T : Finset (AtomOf (CPFVtx Q.B)))
    (hopposite : ∀ γ ∈ RSD.PhiG Q B.q, 0 < bf Q γ (B.point T) → bf Q γ P.b0 < 0) :
    ∃ (N : ℕ) (G τ : ℕ → Finset (AtomOf (CPFVtx Q.B))),
      LFCSK8P.IvD (B.U \ B.O) ((piece Q (some B.F) B.u 1).sup Finset.card) N G τ ∧
      ∀ i < N, T ⊆ G i → T ⊆ τ i := by
  classical
  let _ : Finite P.Idx := Finite.of_surjective
    (fun S : HXFRSTAux.Parts.New B => (⟨P.nearest S, S, rfl⟩ : P.Idx))
    (fun i => ⟨P.seed i, Subtype.ext (P.seed_D i)⟩)
  choose p hp hforce using fun i => prescribed_first_piece_base P T i hopposite
  let f (i : P.Idx) (x : AtomOf (CPFVtx Q.B)) := B.coor (P.chamber i) (THMT.vec Q B.z x)
  let τ (i : P.Idx) (F : Finset (AtomOf (CPFVtx Q.B))) := F.filter (fun x => InTau (p i) (P.S i F) (f i x))
  have hloc (i : P.Idx) := attach_encoded_piece B.U B.uc (f i) (P.S i)
    (fun S => by
      ext x
      change x ∈ B.enc (P.chamber i) S ↔ _
      simp only [HXFRSTAux.Block.enc, Finset.mem_image, f])
    (B.Rep (P.chamber i).h)
    (fun F hF hFR _ hSF => B.rep_down P.lift hF hFR hSF)
    (fun S hS => by
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨F, (Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2, rfl⟩)
    (fun F hF H hH hFR hHR x hx y hy hxy => B.vec_inj P.lift hF hH hx hy
      ((B.vertex_coords P.rs P.fa P.cc P.lift hFR hx).2.symm.trans
        ((congrArg (THMT.comb Q (P.chamber i).r) hxy).trans (B.vertex_coords P.rs P.fa P.cc P.lift hHR hy).2)))
    (P.data i).setting (hp i) (P.data i).g (P.data i).gF (P.data i).kinked
  choose Fac hsize hown hint hfirst using hloc
  let d := dim (piece Q (some B.F) B.u 1)
  have hpieces : TASM.PieceData B.U B.O d P.rk P.Fs τ
      (fun i F => (P.data i).gF (P.S i F) (p i)) P.Own Fac := by
    constructor
    · intro i F hF
      have hc := hsize i F hF
      rw [Module.finrank_fin_fun, (P.data i).dimension] at hc
      exact ⟨(Finset.mem_filter.mp hF).1, (congrArg (fun n : ℕ => (n : ℤ)) hc).trans
        (SHX.dimrho Q B.F B.u B.L B.nf).symm, Finset.filter_subset _ _⟩
    · exact fun _ => P.cover
    · intro i S ho
      exact ⟨by rw [B.old_empty]; simp, hown i S ho⟩
    · exact hint
    · exact fun _ _ ho _ _ hF hS => P.far ho hF hS
    · exact hfirst
  have hm : (((piece Q (some B.F) B.u 1).sup Finset.card : ℕ) : ℤ) = d + 1 := by simp [dim, d]
  exact assemble_prescribed_pieces hm B.uc hpieces T
    (fun i G hG hTG e he => Finset.mem_filter.mpr ⟨hTG he, hforce i G hG hTG e he⟩)

theorem E1_of_opposite_chart_parts
    (first : ∀ (Q : CoxFactor) (B : HXFRSTAux.Block Q) (T : Finset (AtomOf (CPFVtx Q.B))), T ∈ B.U →
      ∃ P : HXFRSTAux.Parts B, ∀ γ ∈ RSD.PhiG Q B.q, 0 < bf Q γ (B.point T) → bf Q γ P.b0 < 0)
    (core : ∀ (Q : CoxFactor) (B : HXTMAINAux.Block Q) (T : Finset (AtomOf (CPFVtx Q.B))), T ∈ B.U →
      ∃ P : HXTMAINAux.Parts B, ∀ γ ∈ RSD.PhiG Q B.q, 0 < bf Q γ (B.point T) → bf Q γ P.b0 < 0) : E1 := by
  classical
  apply E1_of_neutral_free_blocks
  apply neutral_free_blocks_of_first_and_core
  · intro Q B T
    let T' := if T ∈ B.U then T else ∅
    have hT' : T' ∈ B.U := by by_cases hT : T ∈ B.U <;> simp [T', hT, B.uc.1]
    obtain ⟨P, hP⟩ := first Q B T' hT'
    obtain ⟨N, G, τ, hI, hτ⟩ := prescribed_first_block_from_parts P T' hP
    refine ⟨N, G, τ, hI, fun i hi hsub => ?_⟩
    have hG := (((hI.1 i hi).2.2 (G i) (Finset.Subset.refl _)).mpr (hI.1 i hi).2.1).1
    have hT := B.uc.2 _ (Finset.mem_sdiff.mp hG).1 _ hsub
    simpa only [T', ite_eq_left hT] using hτ i hi (by simpa only [T', ite_eq_left hT] using hsub)
  · intro Q B T
    let T' := if T ∈ B.U then T else ∅
    have hT' : T' ∈ B.U := by by_cases hT : T ∈ B.U <;> simp [T', hT, B.uc.1]
    obtain ⟨P, hP⟩ := core Q B T' hT'
    obtain ⟨N, G, τ, hI, hτ⟩ := prescribed_core_block_from_parts P T' hP
    refine ⟨N, G, τ, hI, fun i hi hsub => ?_⟩
    have hG := (((hI.1 i hi).2.2 (G i) (Finset.Subset.refl _)).mpr (hI.1 i hi).2.1).1
    have hT := B.uc.2 _ (Finset.mem_sdiff.mp hG).1 _ hsub
    simpa only [T', ite_eq_left hT] using hτ i hi (by simpa only [T', ite_eq_left hT] using hsub)

theorem E1_of_order_and_star (order : THMT.ORDERFN) (star : ∀ Q : CoxFactor, STR.StarAt Q) : E1 := by
  apply E1_of_opposite_chart_parts
  · intro Q B T hT
    obtain ⟨b₀, hb₀, hopen⟩ := exists_opposite_regular Q B.q B.g0 (B.point T) (B.point_inE SHX.lift hT)
    let P : HXFRSTAux.Parts B :=
      ⟨RSALL.rootSide.2.2, RSALL.faces.1, RSALL.faces.2.1, (RSALL.realised SHX.cf91).2.1,
        CHALL.chartMap.2.1, CHALL.chartRays, CHALL.nearest.1, CHALL.nearest.2,
        BASEPT.unitProof_BASEPT, TKINK.unitProof_TKINK, SHX.lift,
        TPCO.unitProof_TPCO RSALL.faces.1 RSALL.faces.2.1 (RSALL.realised SHX.cf91).1
          (RSALL.realised SHX.cf91).2.1 (RSALL.realised SHX.cf91).2.2,
        SHX.ord order, SHX.dimch, b₀, hb₀⟩
    exact ⟨P, fun γ hγ => (hopen γ hγ).1⟩
  · intro Q B T hT
    obtain ⟨b₀, hb₀, hopen⟩ := exists_opposite_regular Q B.q B.g0 (B.point T) (B.point_inE SHX.lift hT)
    let P : HXTMAINAux.Parts B :=
      ⟨RSALL.rootSide.2.2, RSALL.faces.1, RSALL.faces.2.1, (RSALL.realised SHX.cf91).2.1,
        CHALL.chartMap.2.1, CHALL.chartRays, CHALL.nearest.1, CHALL.nearest.2,
        BASEPT.unitProof_BASEPT, TKINK.unitProof_TKINK, SHX.lift, SHX.piece, SHX.ord order,
        SHX.bridge.1 Q (SHX.star Q (star Q)), SHX.bridge.2 SHX.dimch SHX.dimrho Q, b₀, hb₀⟩
    exact ⟨P, fun γ hγ => (hopen γ hγ).1⟩

open F26 in
/-- The dimension used by `FacetX` is the chart-ray count of the earlier paper on the shellability of reflection-fixed complexes. -/
theorem paper_chart_finrank {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F26.Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u g : W}
    {Db D : Set (B →₀ ℝ)} {rv : Finset (B →₀ ℝ)} {y₀ : B →₀ ℝ}
    (hctx : T2P.Ctx χ e q u Db D rv g y₀)
    {B₀ : Set (B →₀ ℝ)} (hB : R6.IsChartCone χ e q u B₀) (hBD : B₀ ⊆ D)
    {S : Finset (B →₀ ℝ)} {h : W} (hfree : R0.IsFree χ e S) (hnew : R7.IsNew χ e q S)
    (hh : h ∈ R0B.Stab cs q) (hreal : R0B.IsRealised χ e u h S)
    (hint : PaperIII.relint (R6.Cell χ e h S) ⊆ PaperIII.relint B₀) :
    (Module.finrank ℝ (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) : ℚ) = D2.rK χ e Set.univ u := by
  classical
  have hi := T2PA.prvli_of_pwall T2PWL.pwall B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, _, hD, hrv1, hrv2, _⟩ := hctx
  have hspan : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) = Submodule.span ℝ (rv : Set (B →₀ ℝ)) :=
    le_antisymm (Submodule.span_le.mpr (T2PF.cone_sub_span hrv1 hrv2))
      (Submodule.span_mono fun v hv => T2PF.rv_mem_cone hrv1 v hv)
  have hrange : Set.range (fun x : rv => (x : B →₀ ℝ)) = (rv : Set (B →₀ ℝ)) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hrank := finrank_span_eq_card hi
  rw [hrange, Fintype.card_coe] at hrank
  let rays := D3.chartRays χ e q u D
  have scale {R : Set (B →₀ ℝ)} (hR : R ∈ rays) {x : B →₀ ℝ} (hx : x ∈ R)
      {c : ℝ} (hc : 0 ≤ c) : c • x ∈ R := by
    obtain ⟨σ, _, heq⟩ := hR.2.1.1
    rw [heq] at hx ⊢
    refine ⟨Submodule.smul_mem _ _ hx.1, fun γ hγ => ?_⟩
    have hs := hx.2 γ hγ
    rw [HXR5.fP_smul]
    exact ⟨fun hz => by rw [hs.1 hz, mul_zero], fun hpos => mul_nonneg hc (hs.2.1 hpos),
      fun hneg => mul_nonpos_of_nonneg_of_nonpos hc (hs.2.2 hneg)⟩
  have unique_ray {R R' : Set (B →₀ ℝ)} (hR : R ∈ rays) (hR' : R' ∈ rays)
      {v : B →₀ ℝ} (hv : v ≠ 0) (hvR : v ∈ R) (hvR' : v ∈ R') : R = R' := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, rfl⟩ := T2PW.ray_nonneg hR hv hvR hx
      exact scale hR' hvR' hc
    · intro hx
      obtain ⟨c, hc, rfl⟩ := T2PW.ray_nonneg hR' hv hvR' hx
      exact scale hR hvR hc
  let pick (R : rays) := (hrv2 R R.property).exists
  let f (R : rays) : rv := ⟨(pick R).choose, (pick R).choose_spec.1⟩
  have hf (R : rays) : (f R : B →₀ ℝ) ∈ (R : Set (B →₀ ℝ)) := (pick R).choose_spec.2
  have hinj : Function.Injective f := by
    intro R R' he
    apply Subtype.ext
    exact unique_ray R.property R'.property (hrv1 _ (f R).property).1 (hf R) (by rw [he]; exact hf R')
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨_, R, hR, hv⟩ := hrv1 v v.property
    exact ⟨⟨R, hR⟩, Subtype.ext ((hrv2 R hR).unique (pick ⟨R, hR⟩).choose_spec ⟨v.property, hv⟩)⟩
  have heq : rays.ncard = rv.card := by
    change Nat.card rays = rv.card
    rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcount := PaperIII.chartRays612 B W M cs hirr hcard χ e q hq u hu B₀ hB S h hfree hnew hh hreal hint D hD hBD
  rw [hspan, hrank, ← heq]
  exact hcount

/-- Prescribed interval data in every frame and block order for every nonempty face. -/
theorem e1 : E1 :=
  E1_of_order_and_star ORDF.unitProof_ORDF (STF.unitProof_STF SHX.cf91)

end

end FreeFrames
