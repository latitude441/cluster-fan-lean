/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue
public import Library.Base024.Dual
public import Library.Base024.Parity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace OddComp

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

/-- A linear functional vanishing on a set vanishes on its span. -/
theorem linear_eq_zero_of_mem_span {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ)
    {S : Set E} (h : ∀ s ∈ S, f s = 0) {u : E} (hu : u ∈ Submodule.span ℝ S) : f u = 0 := by
  have hle : Submodule.span ℝ S ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    intro s hs
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact h s hs
  exact LinearMap.mem_ker.1 (hle hu)

/-- A bilinear form vanishing on `S × S'` vanishes on `span S × span S'`. -/
theorem bilin_eq_zero_of_mem_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Bf : LinearMap.BilinForm ℝ E) {S S' : Set E} (h : ∀ s ∈ S, ∀ s' ∈ S', Bf s s' = 0) {u u' : E}
    (hu : u ∈ Submodule.span ℝ S) (hu' : u' ∈ Submodule.span ℝ S') : Bf u u' = 0 := by
  have h1 : ∀ s ∈ S, Bf s u' = 0 := fun s hs =>
    linear_eq_zero_of_mem_span (Bf s) (fun s' hs' => h s hs s' hs') hu'
  have h2 := linear_eq_zero_of_mem_span (LinearMap.flip Bf u') (fun s hs => by
    rw [LinearMap.flip_apply]
    exact h1 s hs) hu
  rwa [LinearMap.flip_apply] at h2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A node `i ∈ Tᶜ` outside the component `c` is orthogonal to every simple root of `c`: it is distinct
from and not adjacent to every node of `c`. -/
theorem form_eq_zero_of_not_mem_comp {T : Set B}
    (c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent) {i m : B} (hiT : i ∈ Tᶜ)
    (hic : i ∉ Subtype.val '' c.supp) (hm : m ∈ Subtype.val '' c.supp) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot m) = 0 := by
  obtain ⟨m', hm'c, rfl⟩ := hm
  have hne : i ≠ m'.1 := by
    intro h
    exact hic ⟨m', hm'c, h.symm⟩
  have hadj : ¬ (coxeterGraph M).Adj i m'.1 := by
    intro hadj
    apply hic
    refine ⟨⟨i, hiT⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm'c ⊢
    rw [← hm'c]
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact hadj
  exact Glue.geometricForm_simpleRoot_eq_zero_of_not_adj hne hadj

/-- Simple roots of distinct components of the graph induced on `Tᶜ` are orthogonal. -/
theorem form_eq_zero_of_ne_comp {T : Set B}
    {c c' : ((coxeterGraph M).induce Tᶜ).ConnectedComponent} (hcc' : c ≠ c') {l m : B}
    (hl : l ∈ Subtype.val '' c.supp) (hm : m ∈ Subtype.val '' c'.supp) :
    CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot m) = 0 := by
  obtain ⟨l', hl'c, rfl⟩ := hl
  have hlc' : l'.1 ∉ Subtype.val '' c'.supp := by
    rintro ⟨l'', hl''c', hl''⟩
    have hl''eq : l'' = l' := Subtype.ext hl''
    subst hl''eq
    apply hcc'
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hl'c hl''c'
    rw [← hl'c, ← hl''c']
  exact form_eq_zero_of_not_mem_comp c' l'.2 hlc' hm

/-- The span of the simple roots of a component `c` of the graph induced on `Tᶜ` is invariant under
`W_{Tᶜ}` (generators in `c` move it inside itself, generators outside `c` fix it pointwise). -/
theorem mapsTo_span_comp (cs : CoxeterSystem M W) {T : Set B}
    (c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent) {h : W} (hh : h ∈ parabolic cs Tᶜ)
    {v : B →₀ ℝ} (hv : v ∈ Submodule.span ℝ (simpleRoot '' (Subtype.val '' c.supp))) :
    CoxeterSystem.geometricRepresentation cs h v ∈
      Submodule.span ℝ (simpleRoot '' (Subtype.val '' c.supp)) := by
  obtain ⟨l, hl, rfl⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).1 hh
  clear hh
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
    exact hv
  | cons i l ih =>
    have hu := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_simple_apply]
    by_cases hic : i ∈ Subtype.val '' c.supp
    · exact Submodule.sub_mem _ hu (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hic, rfl⟩))
    · have hiT : i ∈ Tᶜ := hl i List.mem_cons_self
      have h0 : CoxeterMatrix.geometricForm M (simpleRoot i)
          (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v) = 0 :=
        linear_eq_zero_of_mem_span (CoxeterMatrix.geometricForm M (simpleRoot i))
          (fun s hs => by
            obtain ⟨m, hm, rfl⟩ := hs
            exact form_eq_zero_of_not_mem_comp c hiT hic hm) hu
      rw [h0, mul_zero, zero_smul, sub_zero]
      exact hu

/-- `dim span {α_l : l ∈ L} = |L|`. -/
theorem finrank_span_simpleRoot (L : Set B) :
    Module.finrank ℝ (Submodule.span ℝ (simpleRoot '' L)) = L.ncard := by
  have hα : LinearIndependent ℝ (simpleRoot : B → B →₀ ℝ) := Finsupp.linearIndependent_single_one ℝ B
  rw [finrank_span_set_eq_ncard ((hα.linearIndepOn L).id_image),
    Set.ncard_image_of_injective L hα.injective]

/-- `dim span {ω_t : t ∈ T} = |T|` (the fundamental weights are linearly independent). -/
theorem finrank_span_fundamentalWeights [Fintype B] [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (T : Set B) :
    Module.finrank ℝ (Submodule.span ℝ (ω '' T)) = T.ncard := by
  have hli := Dual.linearIndependent_fundamentalWeights M hω
  rw [finrank_span_set_eq_ncard ((hli.linearIndepOn T).id_image),
    Set.ncard_image_of_injective T hli.injective]

/-- `span {α_l : l ∈ L} ∩ span {ω_t : t ∈ T} = 0` for `L ⊆ Tᶜ` (the two spans are orthogonal and the form
is positive definite). -/
theorem span_simpleRoot_inf_span_eq_bot [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {T L : Set B} (hL : L ⊆ Tᶜ) :
    Submodule.span ℝ (simpleRoot '' L) ⊓ Submodule.span ℝ (ω '' T) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf] at hv
  rw [Submodule.mem_bot]
  by_contra hne
  have h0 : CoxeterMatrix.geometricForm M v v = 0 :=
    bilin_eq_zero_of_mem_span (CoxeterMatrix.geometricForm M) (S := simpleRoot '' L) (S' := ω '' T)
      (by
        rintro _ ⟨l, hl, rfl⟩ _ ⟨t, ht, rfl⟩
        rw [hω t l]
        split_ifs with hlt
        · subst hlt
          exact absurd ht (hL hl)
        · rfl) hv.1 hv.2
  exact (Glue.geometricForm_pos cs v hne).ne' h0

/-- `ker (σ(x⁻¹ w x) - 1) = span {ω_t : t ∈ T}`. -/
theorem ker_conj_sub_one (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (w x : W) (T : Set B)
    (hV4 : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) =
      Submodule.map (CoxeterSystem.geometricRepresentation cs x) (Submodule.span ℝ (ω '' T))) :
    LinearMap.ker (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) - 1) =
      Submodule.span ℝ (ω '' T) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply]
  constructor
  · intro hv
    have h1 : CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs x v) =
        CoxeterSystem.geometricRepresentation cs x v := by
      have := congrArg (CoxeterSystem.geometricRepresentation cs x) hv
      rwa [Glue.geometricRepresentation_apply_inv_apply] at this
    have h2 : CoxeterSystem.geometricRepresentation cs x v ∈
        LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, h1, sub_self]
    rw [hV4, Submodule.mem_map] at h2
    obtain ⟨y, hy, hyv⟩ := h2
    have := Glue.geometricRepresentation_apply_injective cs x hyv
    rw [← this]
    exact hy
  · intro hv
    have h2 : CoxeterSystem.geometricRepresentation cs x v ∈
        LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) := by
      rw [hV4]
      exact Submodule.mem_map_of_mem hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h2
    rw [h2, Glue.geometricRepresentation_inv_apply_apply]

/-- `dim ker (σ(x⁻¹ w x) + 1) = e₋(w)` (`σ x` maps the first kernel onto `ker (σ w + 1)`). -/
theorem finrank_ker_conj_add_one (cs : CoxeterSystem M W) (w x : W) :
    Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) + 1)) =
      eMinus cs w := by
  have hmap : Submodule.map (CoxeterSystem.geometricRepresentation cs x)
      (LinearMap.ker (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) + 1)) =
        LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1) := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply,
        Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply] at hy
      rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply]
      have := congrArg (CoxeterSystem.geometricRepresentation cs x) hy
      rwa [map_add, Glue.geometricRepresentation_apply_inv_apply, map_zero] at this
    · intro hv
      refine ⟨CoxeterSystem.geometricRepresentation cs x⁻¹ v, ?_,
        Glue.geometricRepresentation_apply_inv_apply cs x v⟩
      rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply] at hv ⊢
      rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
        Glue.geometricRepresentation_apply_inv_apply, ← map_add, hv, map_zero]
  unfold eMinus
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ (Glue.geometricRepresentation_apply_injective cs x) _).finrank_eq

/-- Parity of a sum of naturals: `∑ f ≡ #{i : f i odd} (mod 2)`. -/
theorem sum_mod_two_eq_card_odd {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∑ i, f i) % 2 = Nat.card {i // Odd (f i)} % 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_nat_mod, Finset.card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · exact Nat.odd_iff.1 h
  · exact Nat.not_odd_iff.1 h

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Let `w x :
Then the pointwise fixer `W_Z` of `Z = Fix σ(w)` is `x W_{B \ T} x⁻¹`: -/
theorem fixer_eq_conj_parabolic [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (w x : W) (T : Set B)
    (hV4 : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) =
      Submodule.map (CoxeterSystem.geometricRepresentation cs x) (Submodule.span ℝ (ω '' T)))
    (u : W) :
    (∀ v ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1),
        CoxeterSystem.geometricRepresentation cs u v = v) ↔
      x⁻¹ * u * x ∈ parabolic cs Tᶜ := by
  constructor
  · intro hu
    refine (Glue.fixer_fundamentalWeights cs hω T (x⁻¹ * u * x)).1 ?_
    intro t ht
    have hmem : CoxeterSystem.geometricRepresentation cs x (ω t) ∈
        LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) := by
      rw [hV4]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, ht, rfl⟩)
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hu _ hmem,
      Glue.geometricRepresentation_inv_apply_apply]
  · intro hp v hv
    have hfixω := (Glue.fixer_fundamentalWeights cs hω T (x⁻¹ * u * x)).2 hp
    rw [hV4, Submodule.mem_map] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    have hle : Submodule.span ℝ (ω '' T) ≤
        LinearMap.ker (CoxeterSystem.geometricRepresentation cs (x⁻¹ * u * x) - 1) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hfixω t ht,
        sub_self]
    have hfix := hle hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply] at hfix
    have := congrArg (CoxeterSystem.geometricRepresentation cs x) hfix
    rwa [Glue.geometricRepresentation_apply_inv_apply] at this

/-- "the number of irreducible components of W_Z of odd rank
is congruent to e-(w) mod 2 and is at most e-(w)"; With `W_Z = x W_{B \ T} x⁻¹`
((a)), the irreducible components of `W_Z` are the conjugates of the `W_L`, `L` a connected component of the
Coxeter graph induced on `B \ T`, of rank `|L|`; they are counted by `oddComp M T`. -/
theorem oddComp_mod_two_and_le [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (w x : W) (T : Set B)
    (hV4 : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) =
      Submodule.map (CoxeterSystem.geometricRepresentation cs x) (Submodule.span ℝ (ω '' T))) :
    oddComp M T % 2 = eMinus cs w % 2 ∧ oddComp M T ≤ eMinus cs w := by
  classical
  have : Finite B := Glue.finite_index cs
  have : Fintype B := Fintype.ofFinite B
  have hhpar : x⁻¹ * w * x ∈ parabolic cs Tᶜ :=
    (fixer_eq_conj_parabolic cs hω w x T hV4 w).1 (fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
      exact hv)
  have hker1 := ker_conj_sub_one cs w x T hV4
  have hker2 := finrank_ker_conj_add_one cs w x
  have hsymm : ∀ u v, CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
    Glue.geometricForm_comm
  have hpos : ∀ v, v ≠ 0 → 0 < CoxeterMatrix.geometricForm M v v := Glue.geometricForm_pos cs
  have hg : ∀ u v, CoxeterMatrix.geometricForm M
      (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) u)
      (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) v) = CoxeterMatrix.geometricForm M u v :=
    Glue.geometricForm_geometricRepresentation cs (x⁻¹ * w * x)
  -- the global parity: `n - |T| - e₋(w)` is even
  have hpar := Parity.even_finrank_sub_ker (CoxeterMatrix.geometricForm M) hsymm hpos
    (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x)) hg ⊤ (fun u _ => Submodule.mem_top)
  rw [top_inf_eq, top_inf_eq, finrank_top, hker1, hker2, Module.finrank_finsupp_self,
    finrank_span_fundamentalWeights hω T] at hpar
  -- the components of the Coxeter graph induced on `Tᶜ`
  have : Fintype ((coxeterGraph M).induce Tᶜ).ConnectedComponent := Fintype.ofFinite _
  have hsum : ∑ c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent, Nat.card c.supp = Tᶜ.ncard :=
    (((coxeterGraph M).induce Tᶜ).sum_connectedComponent_ncard_supp).trans (Nat.card_coe_set_eq _)
  have hcompl : T.ncard + Tᶜ.ncard = Fintype.card B := by
    rw [Set.ncard_add_ncard_compl T, Nat.card_eq_fintype_card]
  have hmod := sum_mod_two_eq_card_odd
    (fun c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent => Nat.card c.supp)
  rw [hsum] at hmod
  have hodd : oddComp M T =
      Nat.card {c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent // Odd (Nat.card c.supp)} := rfl
  -- one nonzero `(-1)`-eigenvector of `σ(x⁻¹ w x)` in the span of each odd component
  have hex : ∀ c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent, Odd (Nat.card c.supp) →
      ∃ v, v ∈ Submodule.span ℝ (simpleRoot '' (Subtype.val '' c.supp)) ∧
        v ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) + 1) ∧ v ≠ 0 := by
    intro c hc
    have hp := Parity.even_finrank_sub_ker (CoxeterMatrix.geometricForm M) hsymm hpos
      (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x)) hg
      (Submodule.span ℝ (simpleRoot '' (Subtype.val '' c.supp)))
      (fun u hu => mapsTo_span_comp cs c hhpar hu)
    have hL : Subtype.val '' c.supp ⊆ Tᶜ := by
      rintro _ ⟨b, _, rfl⟩
      exact b.2
    rw [hker1, span_simpleRoot_inf_span_eq_bot cs hω hL, finrank_bot, finrank_span_simpleRoot,
      Set.ncard_image_of_injective _ Subtype.val_injective] at hp
    have hne : Submodule.span ℝ (simpleRoot '' (Subtype.val '' c.supp)) ⊓
        LinearMap.ker (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) + 1) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hp
      rw [Nat.card_coe_set_eq] at hc
      obtain ⟨k, hk⟩ := hc
      obtain ⟨r, hr⟩ := hp
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, (Submodule.mem_inf.1 hv).1, (Submodule.mem_inf.1 hv).2, hv0⟩
  choose! v hvV hvK hv0 using hex
  -- they are pairwise orthogonal and nonzero, hence linearly independent in `ker (σ(x⁻¹ w x) + 1)`
  have hli : LinearIndependent ℝ
      (fun c : {c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent // Odd (Nat.card c.supp)} =>
        v c.1) := by
    apply LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := CoxeterMatrix.geometricForm M)
    · rw [LinearMap.BilinForm.iIsOrtho_def]
      intro c c' hcc'
      have hne : c.1 ≠ c'.1 := fun h => hcc' (Subtype.ext h)
      exact bilin_eq_zero_of_mem_span (CoxeterMatrix.geometricForm M)
        (fun s hs s' hs' => by
          obtain ⟨l, hl, rfl⟩ := hs
          obtain ⟨m, hm, rfl⟩ := hs'
          exact form_eq_zero_of_ne_comp hne hl hm) (hvV c.1 c.2) (hvV c'.1 c'.2)
    · intro c
      exact (hpos _ (hv0 c.1 c.2)).ne'
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun c : {c : ((coxeterGraph M).induce Tᶜ).ConnectedComponent // Odd (Nat.card c.supp)} =>
        v c.1))) ≤
      Module.finrank ℝ
        (LinearMap.ker (CoxeterSystem.geometricRepresentation cs (x⁻¹ * w * x) + 1)) := by
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hvK c.1 c.2
  rw [finrank_span_eq_card hli, hker2] at hle
  rw [hodd]
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr⟩ := hpar
    omega
  · rw [Nat.card_eq_fintype_card]
    exact hle

end Exports

end OddComp

end F24
