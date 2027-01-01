/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux11
public import Library.Base051.IsoApiAux5
public import Library.Base051.IsoApiAux9
public import Library.Base051.Rank3ApiAux1
public import Library.Base051.Rank3ApiAux2
public import Library.Base051.Base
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

namespace IsoApiAux12

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux3 IsoApiAux4 IsoApiAux5 IsoApiAux9 IsoApiAux10 IsoApiAux11
  Rank3ApiAux1 Rank3ApiAux2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Cycle

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂}

theorem mem_nbr_symm (hC1 : CompatC1 χ) {u v : B →₀ ℝ} (hv : v ∈ aPos cs) (h : u ∈ nbr χ v) :
    v ∈ nbr χ u := by
  rw [mem_nbr] at h ⊢
  obtain ⟨hu, hne, hc⟩ := h
  exact ⟨hv, Ne.symm hne, (hC1.1 v hv u hu).1 hc⟩

open Classical in
/-- Two isomorphisms that agree at a vertex `y` with exactly two neighbours and at one neighbour `y'` agree at the
other neighbour. -/
theorem nbr_agree (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂) {φ ψ : (B →₀ ℝ) → (B₂ →₀ ℝ)}
    (hφ : GIso χ χ₂ φ) (hψ : GIso χ χ₂ ψ) {y y' : B →₀ ℝ} (hy : y ∈ aPos cs)
    (hcard : (nbr χ y).card = 2) (hy' : y' ∈ nbr χ y) (e0 : φ y = ψ y) (e1 : φ y' = ψ y') :
    ∀ x ∈ nbr χ y, φ x = ψ x := by
  intro x hx
  by_cases hxy : x = y'
  · rw [hxy]; exact e1
  · have hsub : ({y', x} : Finset (B →₀ ℝ)) ⊆ nbr χ y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard2 : ({y', x} : Finset (B →₀ ℝ)).card = 2 := Finset.card_pair (Ne.symm hxy)
    have heq : ({y', x} : Finset (B →₀ ℝ)) = nbr χ y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard2])
    have iφ := giso_image_nbr hC1 hC1₂ hφ hy
    have iψ := giso_image_nbr hC1 hC1₂ hψ hy
    rw [← heq] at iφ iψ
    simp only [Finset.image_insert, Finset.image_singleton] at iφ iψ
    rw [e0] at iφ
    have h : ({φ y', φ x} : Finset (B₂ →₀ ℝ)) = {ψ y', ψ x} := iφ.trans iψ.symm
    rw [e1] at h
    have hmem : φ x ∈ ({ψ y', ψ x} : Finset (B₂ →₀ ℝ)) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h2 | h2
    · exfalso
      apply hxy
      have h3 : φ x = φ y' := by rw [h2, e1]
      exact hφ.1.injOn (mem_nbr.1 hx).1 (mem_nbr.1 hy').1 h3
    · exact h2

open Classical in
/-- on a connected graph in which every vertex has exactly two neighbours, two isomorphisms that
agree at two adjacent vertices agree everywhere. -/
theorem agree_of_reach (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂) {φ ψ : (B →₀ ℝ) → (B₂ →₀ ℝ)}
    (hφ : GIso χ χ₂ φ) (hψ : GIso χ χ₂ ψ) (hreg : ∀ v ∈ aPos cs, (nbr χ v).card = 2)
    {u₀ u₁ : B →₀ ℝ} (hu₀ : u₀ ∈ aPos cs) (hu₁ : u₁ ∈ nbr χ u₀) (e0 : φ u₀ = ψ u₀) (e1 : φ u₁ = ψ u₁)
    (hreach : ∀ v ∈ aPos cs, Relation.ReflTransGen (fun x y => y ∈ nbr χ x) u₀ v) :
    ∀ v ∈ aPos cs, φ v = ψ v := by
  have key : ∀ v, Relation.ReflTransGen (fun x y => y ∈ nbr χ x) u₀ v →
      v ∈ aPos cs ∧ φ v = ψ v ∧ ∀ w ∈ nbr χ v, φ w = ψ w := by
    intro v hv
    induction hv with
    | refl => exact ⟨hu₀, e0, nbr_agree hC1 hC1₂ hφ hψ hu₀ (hreg _ hu₀) hu₁ e0 e1⟩
    | @tail s t _ hst ih =>
      obtain ⟨hsA, hs, hsn⟩ := ih
      have htA : t ∈ aPos cs := (mem_nbr.1 hst).1
      have ht : φ t = ψ t := hsn t hst
      refine ⟨htA, ht, ?_⟩
      exact nbr_agree hC1 hC1₂ hφ hψ htA (hreg _ htA) (mem_nbr_symm hC1 hsA hst) ht hs
  intro v hv
  exact (key v (hreach v hv)).2.1

open Classical in
/-- In a diagram with two nodes `x ≠ y`: `N(-α_x) = {-α_y, α_y}`. -/
theorem rank2_nbr_neg (hC1 : CompatC1 χ) (x y : B) (hB : ∀ b, b = x ∨ b = y) (hxy : x ≠ y) :
    nbr χ (-simpleRoot x) = {-simpleRoot y, simpleRoot y} := by
  classical
  ext u
  rw [mem_nbr_negSimple hC1 x]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hux⟩
    rcases (F16.mem_aPos cs u).1 hu with hpos | ⟨j, rfl⟩
    · right
      apply eq_simple_of_support hpos y
      intro j hj
      rcases hB j with h | h
      · rw [h]; exact hux
      · exact absurd h hj
    · rcases hB j with h | h
      · rw [h, negSimple_apply_self] at hux; norm_num at hux
      · left; rw [h]
  · rintro (rfl | rfl)
    · exact ⟨negSimple_mem_aPos cs y, negSimple_apply_ne hxy⟩
    · exact ⟨F47.Shared.simpleRoot_mem_aPos' cs y, by simp [simpleRoot, Finsupp.single_apply, hxy.symm]⟩

open Classical in
theorem rank2_nbr_neg_card (hC1 : CompatC1 χ) (x y : B) (hB : ∀ b, b = x ∨ b = y) (hxy : x ≠ y) :
    (nbr χ (-simpleRoot x)).card = 2 := by
  classical
  rw [rank2_nbr_neg hC1 x y hB hxy]
  exact Finset.card_pair (fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot y y e.symm)

/-- Every vertex of a rank-2 compatibility graph has exactly two neighbours. -/
theorem rank2_regular (hirr : IsIrreducible M) (hC1 : CompatC1 χ) (x y : B) (hB : ∀ b, b = x ∨ b = y)
    (hxy : x ≠ y) : ∀ v ∈ aPos cs, (nbr χ v).card = 2 := by
  intro v hv
  obtain ⟨k, i, hki⟩ := (F51.Base.exists_rphi_negSimple cs hirr χ).1 v hv
  have hcard := giso_nbr_card hC1 hC1 (dihFn_giso hirr hC1 k false) (negSimple_mem_aPos cs i)
  have hv' : dihFn χ k false (-simpleRoot i) = v := by
    rw [← hki]; rfl
  rw [hv'] at hcard
  rw [hcard]
  rcases hB i with h | h
  · rw [h]; exact rank2_nbr_neg_card hC1 x y hB hxy
  · rw [h]; exact rank2_nbr_neg_card hC1 y x (fun b => (hB b).symm) hxy.symm

/-- `R = τ_b τ_w` on `Φ_{≥-1}`. -/
theorem rphi_eq_tauE (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a = tauE χ true (tauE χ false a) := by
  have hT := F20.tau_eq cs (F20.Glue.ofF16 χ)
  have h1 : Sphi χ (Rphi χ a) = F20.tauC (F20.Glue.ofF16 χ) false a := hT.2.2.1 a ha
  have h1' : tauE χ false a = F20.tauC (F20.Glue.ofF16 χ) false a := by
    simp only [tauE, Bool.false_eq_true, ite_false]; exact h1
  have h2 : Sphi χ (F20.tauC (F20.Glue.ofF16 χ) false a) =
      F20.tauC (F20.Glue.ofF16 χ) true (F20.tauC (F20.Glue.ofF16 χ) false a) :=
    hT.1 (F20.tauC (F20.Glue.ofF16 χ) false a)
  have h2' : tauE χ true (F20.tauC (F20.Glue.ofF16 χ) false a) =
      F20.tauC (F20.Glue.ofF16 χ) true (F20.tauC (F20.Glue.ofF16 χ) false a) := by
    simp only [tauE, ite_true]; exact h2
  rw [h1', h2']
  exact hT.2.1 a

open Classical in
/-- The compatibility graph of a rank-2 system is connected. -/
theorem rank2_connected (hirr : IsIrreducible M) (hC1 : CompatC1 χ) (x y : B) (hB : ∀ b, b = x ∨ b = y)
    (hxy : x ≠ y) : ∀ v ∈ aPos cs,
      Relation.ReflTransGen (fun a b => b ∈ nbr χ a) (-simpleRoot x) v := by
  set r : (B →₀ ℝ) → (B →₀ ℝ) → Prop := fun a b => b ∈ nbr χ a with hr
  have hxA : -simpleRoot x ∈ aPos cs := negSimple_mem_aPos cs x
  have hyA : -simpleRoot y ∈ aPos cs := negSimple_mem_aPos cs y
  have hN1 : nbr χ (-simpleRoot x) = {-simpleRoot y, simpleRoot y} := rank2_nbr_neg hC1 x y hB hxy
  have hN2 : nbr χ (-simpleRoot y) = {-simpleRoot x, simpleRoot x} :=
    rank2_nbr_neg hC1 y x (fun b => (hB b).symm) hxy.symm
  have c0 : Relation.ReflTransGen r (-simpleRoot x) (-simpleRoot x) := Relation.ReflTransGen.refl
  have cy : Relation.ReflTransGen r (-simpleRoot x) (-simpleRoot y) :=
    Relation.ReflTransGen.single (by simp [hr, hN1])
  have cx' : Relation.ReflTransGen r (-simpleRoot x) (simpleRoot x) :=
    cy.tail (by simp [hr, hN2])
  -- closure under `τ_e`
  have hclosed : ∀ e : Bool, ∀ v, Relation.ReflTransGen r (-simpleRoot x) v →
      Relation.ReflTransGen r (-simpleRoot x) (tauE χ e v) := by
    intro e v hv
    have hreach : v ∈ aPos cs ∧ Relation.ReflTransGen r (tauE χ e (-simpleRoot x)) (tauE χ e v) := by
      induction hv with
      | refl => exact ⟨hxA, Relation.ReflTransGen.refl⟩
      | @tail s t _ hst ih =>
        obtain ⟨hsA, hsr⟩ := ih
        have htA : t ∈ aPos cs := (mem_nbr.1 hst).1
        refine ⟨htA, hsr.tail ?_⟩
        have himg := giso_image_nbr hC1 hC1 (tauE_giso hirr hC1 e) hsA
        have : tauE χ e t ∈ (nbr χ s).image (tauE χ e) := Finset.mem_image_of_mem _ hst
        rw [himg] at this
        exact this
    have hτ : Relation.ReflTransGen r (-simpleRoot x) (tauE χ e (-simpleRoot x)) := by
      by_cases hc : χ.colour x = e
      · rw [tauE_negSimple_self χ hc]; exact cx'
      · rw [tauE_negSimple_ne χ hc]
    exact hτ.trans hreach.2
  intro v hv
  obtain ⟨k, i, hki⟩ := (F51.Base.exists_rphi_negSimple cs hirr χ).1 v hv
  have hiter : ∀ n : ℕ, ∀ w, w ∈ aPos cs → Relation.ReflTransGen r (-simpleRoot x) w →
      Relation.ReflTransGen r (-simpleRoot x) ((Rphi χ)^[n] w) := by
    intro n
    induction n with
    | zero => intro w _ hw; simpa using hw
    | succ n ih =>
      intro w hw hwr
      rw [Function.iterate_succ_apply]
      have hRw : Rphi χ w = tauE χ true (tauE χ false w) := rphi_eq_tauE χ hw
      have hRA : Rphi χ w ∈ aPos cs := F47.Shared.rphi_mem_aPos cs χ hw
      apply ih _ hRA
      rw [hRw]
      exact hclosed true _ (hclosed false _ hwr)
  have hi : Relation.ReflTransGen r (-simpleRoot x) (-simpleRoot i) := by
    rcases hB i with h | h
    · rw [h]
    · rw [h]; exact cy
  rw [← hki]
  exact hiter k _ (negSimple_mem_aPos cs i) hi

end Cycle

section Rank2

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂}

/-- A class product of a one-element colour class is the simple reflection. -/
theorem prod_eq_simple (χ : Bicolouring cs) {e : Bool} {j : B} (hj : χ.colour j = e)
    (huniq : ∀ i, χ.colour i = e → i = j) : χ.prod e = cs.simple j := by
  classical
  unfold Bicolouring.prod
  have hf : Finset.univ.filter (fun i => χ.colour i = e) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq i, fun h => h ▸ hj⟩
  exact (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)

theorem lev_singleton (χ : Bicolouring cs) (b w : B) (hb : χ.colour b = true) (hw : χ.colour w = false)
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

/-- `|Φ_{≥-1}| = m + 2` for a rank-2 system with one black node `b` and one white node `w`. -/
theorem card_aPos_of_black_white (hirr : IsIrreducible M) (χ : Bicolouring cs) (b w : B)
    (hb : χ.colour b = true) (hw : χ.colour w = false) (hbu : ∀ i, χ.colour i = true → i = b)
    (hwu : ∀ i, χ.colour i = false → i = w) : (aPos cs).card = M b w + 2 := by
  classical
  have hh : χ.order = M b w := by
    unfold Bicolouring.order
    rw [prod_eq_simple χ hb hbu, prod_eq_simple χ hw hwu]
    exact F16.Glue.orderOf_simple_mul_simple cs b w
  obtain ⟨hL1, hL2, -⟩ := F51.Base.levelsL1 cs hirr χ
  let c : ℕ → (B →₀ ℝ) := fun i =>
    if i % 2 = 0 then (Rphi χ)^[i / 2] (-simpleRoot w) else (Rphi χ)^[i / 2] (simpleRoot b)
  have hlev : ∀ i, lev χ i = {c i} := fun i => lev_singleton χ b w hb hw hbu hwu i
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

/-- `|Φ_{≥-1}(I₂(m))| = m + 2` (the `(m+2)`-gon). -/
theorem card_aPos_rank2 (hirr : IsIrreducible M) (χ : Bicolouring cs) (x y : B)
    (hB : ∀ b, b = x ∨ b = y) (hxy : x ≠ y) (h1 : M x y ≠ 2) : (aPos cs).card = M x y + 2 := by
  have hcol : χ.colour x ≠ χ.colour y :=
    F16.Glue.colour_ne_of_adj χ ((coxeterGraph_adj_iff'' M x y).2 ⟨hxy, h1⟩)
  by_cases hx : χ.colour x = true
  · have hy : χ.colour y = false := by
      revert hcol; rw [hx]; cases χ.colour y <;> simp
    refine card_aPos_of_black_white hirr χ x y hx hy ?_ ?_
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
    have := card_aPos_of_black_white hirr χ y x hy hxf ?_ ?_
    · rw [M.symmetric y x] at this; exact this
    · intro i hi
      rcases hB i with h | h
      · rw [h, hxf] at hi; exact absurd hi (by simp)
      · exact h
    · intro i hi
      rcases hB i with h | h
      · exact h
      · rw [h, hy] at hi; exact absurd hi (by simp)

/-- Undoing a normalisation by an element of `Dih`. -/
theorem undo_normalise (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂) {F : (B →₀ ℝ) → (B₂ →₀ ℝ)}
    (hF : GIso χ χ₂ F) (k : ℕ) (s : Bool) (hconcl : IsoConcl cs cs₂ χ₂ (dihFn χ₂ k s ∘ F)) :
    IsoConcl cs cs₂ χ₂ F := by
  obtain ⟨δ, hδM, k₁, s₁, hk₁⟩ := hconcl
  obtain ⟨k', s', hk'⟩ := F51.Base.dih_inv cs₂ hirr₂ χ₂ k s
  obtain ⟨k₃, s₃, hk₃⟩ := F51.Base.dih_comp cs₂ hirr₂ χ₂ k' k₁ s' s₁
  refine ⟨δ, hδM, k₃, s₃, fun a ha => ?_⟩
  have hFa : F a ∈ aPos cs₂ := hF.1.mapsTo ha
  have hda : Finsupp.mapDomain δ a ∈ aPos cs₂ := mapDomain_aPos hirr χ₂ δ hδM a ha
  have e1 := hk' (F a) hFa
  have e2 : (if s then Sphi χ₂ else id) ((Rphi χ₂)^[k] (F a)) =
      (if s₁ then Sphi χ₂ else id) ((Rphi χ₂)^[k₁] (Finsupp.mapDomain δ a)) := hk₁ a ha
  rw [e2] at e1
  rw [← e1]
  exact hk₃ _ hda

open Classical in
/-- normalise at a node, count the roots to see `m = m'`, compare with the
diagram isomorphism `δ`, and propagate along the 2-regular connected compatibility graph. -/
theorem iso_rank2 (hC1 : IsoApiAux5.AllC1) (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂)
    {F : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hn : Fintype.card B = 2) (hF : GIso χ χ₂ F) : IsoConcl cs cs₂ χ₂ F := by
  obtain ⟨α, β, hαβ, hMαβ, hlf⟩ := exists_leaf cs hirr (by omega)
  have hB : ∀ b, b = α ∨ b = β := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨b, hbα, hbβ⟩ := hcon
    have hsub : ({α, β, b} : Finset B) ⊆ Finset.univ := Finset.subset_univ _
    have hc3 : ({α, β, b} : Finset B).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hbβ)]
      simp [hαβ, Ne.symm hbα]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨k, s, α', β', hα'β', hM', hlf', hG, hGβ, hGα⟩ :=
    normalise hirr hirr₂ (hC1 B W M cs χ) (hC1 B₂ W₂ M₂ cs₂ χ₂) hF α β hαβ hlf
  have hC1a : CompatC1 χ := hC1 B W M cs χ
  have hC1b : CompatC1 χ₂ := hC1 B₂ W₂ M₂ cs₂ χ₂
  set G : (B →₀ ℝ) → (B₂ →₀ ℝ) := dihFn χ₂ k s ∘ F with hGdef
  have hGβ' : G (-simpleRoot β) = -simpleRoot β' := hGβ
  have hGα' : G (-simpleRoot α) = -simpleRoot α' := hGα
  -- the second diagram has two nodes
  have hB₂ : ∀ b, b = α' ∨ b = β' := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨j, hjα, hjβ⟩ := hcon
    have hcard2 : (nbr χ₂ (-simpleRoot α')).card = 2 := by
      have := giso_nbr_card hC1a hC1b hG (negSimple_mem_aPos cs α)
      rw [hGα'] at this
      rw [this]
      exact rank2_nbr_neg_card hC1a α β hB hαβ
    have hsub : ({-simpleRoot β', simpleRoot β', -simpleRoot j, simpleRoot j} : Finset (B₂ →₀ ℝ)) ⊆
        nbr χ₂ (-simpleRoot α') := by
      intro u hu
      rw [mem_nbr_negSimple hC1b α']
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨negSimple_mem_aPos cs₂ β', negSimple_apply_ne hα'β'⟩
      · exact ⟨F47.Shared.simpleRoot_mem_aPos' cs₂ β', by simp [simpleRoot, Finsupp.single_apply, hα'β']⟩
      · exact ⟨negSimple_mem_aPos cs₂ j, negSimple_apply_ne (Ne.symm hjα)⟩
      · exact ⟨F47.Shared.simpleRoot_mem_aPos' cs₂ j, by simp [simpleRoot, Finsupp.single_apply, Ne.symm hjα]⟩
    have d1 : (-simpleRoot β' : B₂ →₀ ℝ) ≠ simpleRoot β' := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot β' β' e.symm
    have d2 : (-simpleRoot β' : B₂ →₀ ℝ) ≠ -simpleRoot j := negSimple_ne_negSimple (Ne.symm hjβ)
    have d3 : (-simpleRoot β' : B₂ →₀ ℝ) ≠ simpleRoot j := negSimple_ne_simple β' j
    have d4 : (simpleRoot β' : B₂ →₀ ℝ) ≠ -simpleRoot j := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot β' j e
    have d5 : (simpleRoot β' : B₂ →₀ ℝ) ≠ simpleRoot j := simpleRoot_ne_simpleRoot (Ne.symm hjβ)
    have d6 : (-simpleRoot j : B₂ →₀ ℝ) ≠ simpleRoot j := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot j j e.symm
    have hc4 : ({-simpleRoot β', simpleRoot β', -simpleRoot j, simpleRoot j} : Finset (B₂ →₀ ℝ)).card = 4 := by
      simp [Finset.card_insert_of_notMem, d1, d2, d3, d4, d5, d6]
    have := Finset.card_le_card hsub
    omega
  -- the Coxeter labels agree: `m + 2 = |Φ_{≥-1}| = m' + 2`
  have hcardEq : (aPos cs₂).card = (aPos cs).card := by
    have himg : (aPos cs).image G = aPos cs₂ := by
      apply Finset.coe_injective
      rw [Finset.coe_image]
      exact hG.1.image_eq
    rw [← himg, Finset.card_image_of_injOn hG.1.injOn]
  have hMeq : M₂ α' β' = M α β := by
    have h1 := card_aPos_rank2 hirr χ α β hB hαβ hMαβ
    have h2 := card_aPos_rank2 hirr₂ χ₂ α' β' hB₂ hα'β' hM'
    omega
  -- the diagram isomorphism `δ`
  let δ : B ≃ B₂ :=
    ⟨fun i => if i = α then α' else β', fun j => if j = α' then α else β,
      fun i => by
        rcases hB i with rfl | rfl
        · simp
        · simp [Ne.symm hαβ, Ne.symm hα'β'],
      fun j => by
        rcases hB₂ j with rfl | rfl
        · simp
        · simp [Ne.symm hα'β', Ne.symm hαβ]⟩
  have hδα : δ α = α' := by simp [δ]
  have hδβ : δ β = β' := by simp [δ, Ne.symm hαβ]
  have hδM : ∀ i j, M₂ (δ i) (δ j) = M i j := by
    intro i j
    rcases hB i with rfl | rfl <;> rcases hB j with rfl | rfl
    · rw [hδα, M₂.diagonal, M.diagonal]
    · rw [hδα, hδβ, hMeq]
    · rw [hδα, hδβ, M₂.symmetric, hMeq, M.symmetric]
    · rw [hδβ, M₂.diagonal, M.diagonal]
  have hΔ : GIso χ χ₂ (Finsupp.mapDomain δ) := diag_giso hirr hirr₂ χ χ₂ δ hδM
  -- agreement on `-α`, `-β`, then everywhere
  have hu₁ : -simpleRoot β ∈ nbr χ (-simpleRoot α) := by
    rw [rank2_nbr_neg hC1a α β hB hαβ]; simp
  have e0 : G (-simpleRoot α) = Finsupp.mapDomain δ (-simpleRoot α) := by
    rw [hGα', F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot, hδα]
  have e1 : G (-simpleRoot β) = Finsupp.mapDomain δ (-simpleRoot β) := by
    rw [hGβ', F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot, hδβ]
  have hagree := agree_of_reach hC1a hC1b hG hΔ (rank2_regular hirr hC1a α β hB hαβ)
    (negSimple_mem_aPos cs α) hu₁ e0 e1 (rank2_connected hirr hC1a α β hB hαβ)
  refine undo_normalise hirr hirr₂ hF k s ⟨δ, hδM, 0, false, fun a ha => ?_⟩
  have h := hagree a ha
  rw [hGdef] at h
  simpa using h

end Rank2

end IsoApiAux12

end F51
