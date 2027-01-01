/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base044.MainOpt
public import Library.Base048.MainOpt
public import Library.Base049.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F60

namespace StabFacAux

open F1 F16 F18

/-- if, for every split `L = L₁ ++ a :: L₂`, the conjugate
`P⁻¹ τ(a) P` (`P = ∏_{L₂} τ`) lies in `K`, then every `τ(b)`, `b ∈ L`, lies in `K`. -/
theorem mem_of_suffix {G V : Type*} [Group G] (τ : V → G) (K : Subgroup G) (L : List V)
    (hK : ∀ (L1 L2 : List V) (a : V), L = L1 ++ a :: L2 →
      ((L2.map τ).prod)⁻¹ * τ a * (L2.map τ).prod ∈ K) :
    ∀ b ∈ L, τ b ∈ K := by
  suffices h : ∀ (S Pre : List V), L = Pre ++ S → ∀ b ∈ S, τ b ∈ K from
    fun b hb => h L [] rfl b hb
  intro S
  induction S with
  | nil =>
    intro Pre _ b hb
    simp at hb
  | cons a S2 ih =>
    intro Pre hPre b hb
    have hS2 : ∀ b' ∈ S2, τ b' ∈ K := ih (Pre ++ [a]) (by simp [hPre])
    have hP : (S2.map τ).prod ∈ K := K.list_prod_mem (fun x hx => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hx
      exact hS2 b' hb')
    have hconj := hK Pre S2 a hPre
    rcases List.mem_cons.1 hb with rfl | hb'
    · have e : τ b = (S2.map τ).prod * (((S2.map τ).prod)⁻¹ * τ b * (S2.map τ).prod) *
          ((S2.map τ).prod)⁻¹ := by group
      rw [e]
      exact K.mul_mem (K.mul_mem hP hconj) (K.inv_mem hP)
    · exact hS2 b hb'

/-- Membership in `f.erase a` read off a duplicate-free enumeration `L₁ ++ a :: L₂` of `f`. -/
theorem mem_erase_iff_of_split {α : Type*} [DecidableEq α] (f : Finset α) (a : α) (L1 L2 : List α)
    (hmem : ∀ b, b ∈ L1 ++ a :: L2 ↔ b ∈ f) (hnd : (L1 ++ a :: L2).Nodup) (b : α) :
    b ∈ f.erase a ↔ b ∈ L1 ++ L2 := by
  have hna : a ∉ L1 ++ L2 := (List.nodup_cons.1 (List.nodup_middle.1 hnd)).1
  rw [Finset.mem_erase, ← hmem b]
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨hne, h | h | h⟩
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr h
  · intro h
    refine ⟨fun hba => hna (by rw [← hba]; exact List.mem_append.2 h), ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Bounded quantifiers over `f.erase a` read off a duplicate-free enumeration `L₁ ++ a :: L₂` of `f`. -/
theorem forall_mem_erase_iff {α : Type*} [DecidableEq α] (f : Finset α) (a : α) (L1 L2 : List α)
    (hmem : ∀ b, b ∈ L1 ++ a :: L2 ↔ b ∈ f) (hnd : (L1 ++ a :: L2).Nodup) (P : α → Prop) :
    (∀ b ∈ f.erase a, P b) ↔ ∀ b ∈ L1 ++ L2, P b := by
  have key := mem_erase_iff_of_split f a L1 L2 hmem hnd
  constructor
  · intro h b hb
    exact h b ((key b).2 hb)
  · intro h b hb
    exact h b ((key b).1 hb)

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A reflection is not `1` (`l(t) = 1`). -/
theorem isReflection_ne_one (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) : t ≠ 1 := by
  intro h
  have h1 := F48.RlApi.reflLength_of_isReflection cs ht
  rw [h, F48.RlApi.reflLength_one] at h1
  exact absurd h1 (by norm_num)

/-- Uniqueness of the ridge reflection: two reflections `t`, `t'` that both make a predicate `P` read
`u = 1 ∨ u = _` are equal. -/
theorem eq_of_ridge_iff (cs : CoxeterSystem M W) (P : W → Prop) {t t' : W} (ht' : cs.IsReflection t')
    (h : ∀ u, P u ↔ (u = 1 ∨ u = t)) (h' : ∀ u, P u ↔ (u = 1 ∨ u = t')) : t' = t := by
  rcases (h t').1 ((h' t').2 (Or.inr rfl)) with h1 | h1
  · exact absurd h1 (isReflection_ne_one cs ht')
  · exact h1

/-! ## Carter along an `x`-ordered list -/

/-- Carter `l(w) + dim F(w) = n`. -/
theorem reflLength_add_length_le [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) (w : W)
    (hw : ∀ a ∈ L, F16.CoxeterSystem.geometricRepresentation cs w (xv χ a) = xv χ a) :
    F48.reflLength cs w + L.length ≤ Fintype.card B := by
  have h1 := finrank_span_eq_card (F48.Bw39.linearIndependent_xv cs χ L hroot hpair)
  rw [Fintype.card_fin] at h1
  have hle : Submodule.span ℝ (Set.range fun i : Fin L.length => xv χ L[i]) ≤
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hw _ (List.getElem_mem i.2)
  have h2 := Submodule.finrank_mono hle
  have h3 := F48.RlApi.reflLength_add_finrank_ker cs w
  omega

/-- the pointwise stabiliser of the `x_a` is trivial. -/
theorem eq_one_of_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0))
    (hlen : L.length = Fintype.card B) (w : W)
    (hw : ∀ a ∈ L, F16.CoxeterSystem.geometricRepresentation cs w (xv χ a) = xv χ a) : w = 1 := by
  have h := reflLength_add_length_le cs χ L hroot hpair w hw
  exact (F48.RlApi.reflLength_eq_zero_iff cs w).1 (by omega)

/-- `prod_facet`: `∏ t_a ≤_T c` of length `n = l(c)`. -/
theorem prod_eq_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0))
    (hlen : L.length = Fintype.card B) :
    (L.map (rootRefl cs)).prod = χ.prod true * χ.prod false := by
  obtain ⟨habs, hred⟩ := F48.Bw39.bw39 cs χ L hroot hpair
  have hc := F48.Ncc.reflLength_cox cs χ
  rw [F48.RlApi.absLe_iff] at habs
  have h0 : F48.reflLength cs ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) = 0 := by
    omega
  rwa [F48.RlApi.reflLength_eq_zero_iff, inv_mul_eq_one] at h0

/-- `t = (∏_L t_a)⁻¹ c` is a reflection, and the
pointwise stabiliser of the `x_a`, `a ∈ L`, is exactly `{1, t}`. -/
theorem ridge_refl [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0))
    (hlen : L.length + 1 = Fintype.card B) :
    cs.IsReflection ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) ∧
      ∀ u : W, ((∀ b ∈ L, F16.CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔
        (u = 1 ∨ u = (L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false))) := by
  have htfix : ∀ b ∈ L, F16.CoxeterSystem.geometricRepresentation cs
      ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) (xv χ b) = xv χ b := by
    intro b hb
    rw [F16.Glue.geometricRepresentation_mul_apply, ← F48.Bw39.fix_xv cs χ L hroot hpair b hb]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs _ (xv χ b)
  have htle := reflLength_add_length_le cs χ L hroot hpair _ htfix
  have htne : (L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false) ≠ 1 := by
    intro h1
    rw [inv_mul_eq_one] at h1
    have h2 := (F48.Bw39.bw39 cs χ L hroot hpair).2
    have h3 := F48.Ncc.reflLength_cox cs χ
    rw [h1] at h2
    omega
  have htrefl : cs.IsReflection ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) := by
    have h0 : F48.reflLength cs ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) ≠ 0 :=
      fun h => htne ((F48.RlApi.reflLength_eq_zero_iff cs _).1 h)
    obtain ⟨ts, hl, hts, hpr⟩ := F48.RlApi.exists_list_reflLength cs
      ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false))
    have hl1 : ts.length = 1 := by omega
    obtain ⟨t0, rfl⟩ := List.length_eq_one_iff.mp hl1
    rw [← hpr]
    simpa using hts t0 (by simp)
  refine ⟨htrefl, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · have h1 := reflLength_add_length_le cs χ L hroot hpair u hu
    have hut : ∀ b ∈ L, F16.CoxeterSystem.geometricRepresentation cs
        (u * ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false))) (xv χ b) = xv χ b := by
      intro b hb
      rw [F16.Glue.geometricRepresentation_mul_apply, htfix b hb, hu b hb]
    have h2 := reflLength_add_length_le cs χ L hroot hpair _ hut
    have h3 := F48.RlApi.reflLength_mod_two cs u
    have h4 := F48.RlApi.reflLength_mod_two cs
      (u * ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)))
    have h5 := cs.length_mul_mod_two u ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false))
    obtain ⟨k, hk⟩ := htrefl.odd_length
    rcases (show F48.reflLength cs u = 0 ∨
        F48.reflLength cs (u * ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false))) = 0 by omega)
      with h | h
    · exact Or.inl ((F48.RlApi.reflLength_eq_zero_iff cs u).1 h)
    · right
      have h' := (F48.RlApi.reflLength_eq_zero_iff cs _).1 h
      rw [eq_inv_of_mul_eq_one_left h', htrefl.inv]
  · rintro (rfl | rfl)
    · intro b _
      exact F16.Glue.geometricRepresentation_one_apply cs _
    · exact htfix

/-- L₂` of an `x`-ordered list of `n` roots: `t = P⁻¹ t_a P` (`P` the
product of the `t_b` after `a`) is a reflection, and the pointwise stabiliser of the `x_b`, `b ∈ L₁ ++ L₂`, is
`{1, t}` (`ridge_refl` at `L₁ ++ L₂`, with `∏ t_b = c` from `prod_eq_cox`). -/
theorem split_ridge_of_list [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L1 L2 : List (B →₀ ℝ)) (a : B →₀ ℝ) (hroot : ∀ b ∈ L1 ++ a :: L2, b ∈ roots cs)
    (hpair : (L1 ++ a :: L2).Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0))
    (hlen : (L1 ++ a :: L2).length = Fintype.card B) :
    cs.IsReflection ((L2.map (rootRefl cs)).prod⁻¹ * rootRefl cs a * (L2.map (rootRefl cs)).prod) ∧
      ∀ u : W, ((∀ b ∈ L1 ++ L2, F16.CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔
        (u = 1 ∨ u = (L2.map (rootRefl cs)).prod⁻¹ * rootRefl cs a * (L2.map (rootRefl cs)).prod)) := by
  have hprod := prod_eq_cox cs χ _ hroot hpair hlen
  have hsubl : (L1 ++ L2).Sublist (L1 ++ a :: L2) :=
    (List.Sublist.refl L1).append (List.sublist_cons_self a L2)
  have hlen' : (L1 ++ L2).length + 1 = Fintype.card B := by
    rw [← hlen]
    simp only [List.length_append, List.length_cons]
    omega
  obtain ⟨hrefl, hiff⟩ := ridge_refl cs χ (L1 ++ L2) (fun b hb => hroot b (hsubl.subset hb))
    (hpair.sublist hsubl) hlen'
  have heq : ((L1 ++ L2).map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false) =
      (L2.map (rootRefl cs)).prod⁻¹ * rootRefl cs a * (L2.map (rootRefl cs)).prod := by
    rw [← hprod]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    group
  rw [heq] at hrefl hiff
  exact ⟨hrefl, hiff⟩

/-- A duplicate-free enumeration of `f` has `|f|` entries. -/
theorem length_of_enum {α : Type*} [DecidableEq α] (f : Finset α) (L : List α) (hnd : L.Nodup)
    (hmem : ∀ a, a ∈ L ↔ a ∈ f) : L.length = f.card := by
  have hf : L.toFinset = f := by
    ext a
    rw [List.mem_toFinset, hmem]
  rw [← List.toFinset_card_of_nodup hnd, hf]

/-- `W_f = 1` and
`W_{f - a} = {1, t}` with `t` a reflection. The `DecidableEq` instance of `f.erase a` is the caller's. -/
theorem cluster_stab_of_list [Fintype B] [Finite W] [DecidableEq (B →₀ ℝ)] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) (hnd : L.Nodup)
    (hmem : ∀ a, a ∈ L ↔ a ∈ f) (hcard : f.card = Fintype.card B) :
    (∀ u : W, (∀ a ∈ f, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = xv χ a) → u = 1) ∧
      ∀ a ∈ f, ∃ t : W, cs.IsReflection t ∧ ∀ u : W,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔
          (u = 1 ∨ u = t)) := by
  have hlen : L.length = Fintype.card B := (length_of_enum f L hnd hmem).trans hcard
  refine ⟨fun u hu => eq_one_of_fix cs χ L hroot hpair hlen u (fun b hb => hu b ((hmem b).1 hb)),
    fun a ha => ?_⟩
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ((hmem a).2 ha)
  obtain ⟨hrefl, hiff⟩ := split_ridge_of_list cs χ L1 L2 a hroot hpair hlen
  exact ⟨_, hrefl, fun u => (forall_mem_erase_iff f a L1 L2 hmem hnd _).trans (hiff u)⟩

/-- for `a ∈ f`
the ridge reflection of `f - a` is `P⁻¹ t_a P` with `P` in the subgroup generated by the `t_b`, `b ∈ f - a`. -/
theorem ridge_conj_of_list [Fintype B] [Finite W] [DecidableEq (B →₀ ℝ)] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) (hnd : L.Nodup)
    (hmem : ∀ a, a ∈ L ↔ a ∈ f) (hcard : f.card = Fintype.card B) (a : B →₀ ℝ) (ha : a ∈ f) :
    ∃ P ∈ Subgroup.closure (rootRefl cs '' ((f.erase a : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))),
      cs.IsReflection (P⁻¹ * rootRefl cs a * P) ∧ ∀ u : W,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔
          (u = 1 ∨ u = P⁻¹ * rootRefl cs a * P)) := by
  have hlen : L.length = Fintype.card B := (length_of_enum f L hnd hmem).trans hcard
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ((hmem a).2 ha)
  obtain ⟨hrefl, hiff⟩ := split_ridge_of_list cs χ L1 L2 a hroot hpair hlen
  refine ⟨(L2.map (rootRefl cs)).prod, ?_, hrefl,
    fun u => (forall_mem_erase_iff f a L1 L2 hmem hnd _).trans (hiff u)⟩
  refine (Subgroup.closure _).list_prod_mem (fun x hx => ?_)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  apply Subgroup.subset_closure
  refine ⟨b, Finset.mem_coe.2 ((mem_erase_iff_of_split f a L1 L2 hmem hnd b).2 ?_), rfl⟩
  exact List.mem_append.2 (Or.inr hb)

/-- the ridge reflections of `f`
generate the same subgroup as the root reflections `t_a`, `a ∈ f`. -/
theorem ridge_gen_of_list [Fintype B] [Finite W] [DecidableEq (B →₀ ℝ)] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0)) (hnd : L.Nodup)
    (hmem : ∀ a, a ∈ L ↔ a ∈ f) (hcard : f.card = Fintype.card B) :
    Subgroup.closure {t : W | ∃ a ∈ f, cs.IsReflection t ∧ ∀ u : W,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔
          (u = 1 ∨ u = t))} =
      Subgroup.closure (rootRefl cs '' (f : Set (B →₀ ℝ))) := by
  have hlen : L.length = Fintype.card B := (length_of_enum f L hnd hmem).trans hcard
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro t ⟨a, ha, -, htiff⟩
    obtain ⟨P, hP, hrefl', hiff'⟩ := ridge_conj_of_list cs χ f L hroot hpair hnd hmem hcard a ha
    rw [← eq_of_ridge_iff cs _ hrefl' htiff hiff']
    show _ ∈ Subgroup.closure _
    have hP' : P ∈ Subgroup.closure (rootRefl cs '' (f : Set (B →₀ ℝ))) := by
      refine Subgroup.closure_mono (Set.image_mono ?_) hP
      intro b hb
      exact Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hb))
    have ha' : rootRefl cs a ∈ Subgroup.closure (rootRefl cs '' (f : Set (B →₀ ℝ))) :=
      Subgroup.subset_closure ⟨a, Finset.mem_coe.2 ha, rfl⟩
    exact mul_mem (mul_mem (inv_mem hP') ha') hP'
  · rw [Subgroup.closure_le]
    rintro _ ⟨b, hb, rfl⟩
    show _ ∈ Subgroup.closure _
    refine mem_of_suffix (rootRefl cs) _ L ?_ b ((hmem b).2 (Finset.mem_coe.1 hb))
    intro L1 L2 a hsplit
    subst hsplit
    obtain ⟨hrefl', hiff'⟩ := split_ridge_of_list cs χ L1 L2 a hroot hpair hlen
    apply Subgroup.subset_closure
    exact ⟨a, (hmem a).1 (by simp), hrefl', fun u =>
      (forall_mem_erase_iff f a L1 L2 hmem hnd _).trans (hiff' u)⟩

section Factor

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The `x`-ordered enumeration of a face `f` of `Γ` at an irreducible factor `Q`: its entries are roots,
`B(x_a, b) = 0` whenever `a` precedes `b`, no entry repeats, its entries are those of `f`, and it has `|f|` of them. -/
theorem facet_list (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi) :
    (∀ a ∈ F48.JvList.jvList Q.chi f, a ∈ roots Q.cs) ∧
      (F48.JvList.jvList Q.chi f).Pairwise
        (fun a b => F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi a) b = 0) ∧
      (F48.JvList.jvList Q.chi f).Nodup ∧
      (∀ a, a ∈ F48.JvList.jvList Q.chi f ↔ a ∈ f) ∧
      (F48.JvList.jvList Q.chi f).length = f.card := by
  have hL : F48.LevelsL1 Q.chi := F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi
  have hC1 : F48.CompatC1 Q.chi := F49.compat_c1 Q.cs Q.chi
  obtain ⟨hsub, hcomp⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi f).1 hf
  have hcl : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → F48.exEdge Q.chi a b := fun a ha b hb hab =>
    (F48.lemma_edge Q.cs Q.irr Q.chi hL hC1 a b (hsub ha) (hsub hb) hab).1 (hcomp a ha b hb hab)
  exact ⟨fun a ha => F48.RootApi.mem_roots_of_mem_aPos Q.cs
      (hsub ((F48.JvList.mem_jvList Q.cs Q.chi hL hsub a).1 ha)),
    F48.Fc.pairwise_form_of_clique Q.cs Q.chi hL f hsub hcl,
    F48.JvList.jvList_nodup Q.cs Q.chi hL f,
    fun a => F48.JvList.mem_jvList Q.cs Q.chi hL hsub a,
    F48.JvList.length_jvList Q.cs Q.chi hL hsub⟩

/-- along the `x`-ordered enumeration of a facet `f` of `Γ` at an
irreducible factor, the ordered product of the root reflections is `c = c_b c_w` (`prod_eq_cox`). -/
theorem prod_facet (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hcard : f.card = Fintype.card Q.B) :
    ((F48.JvList.jvList Q.chi f).map (rootRefl Q.cs)).prod = Q.chi.prod true * Q.chi.prod false := by
  obtain ⟨hroot, hpair, -, -, hlen⟩ := facet_list Q f hf
  exact prod_eq_cox Q.cs Q.chi _ hroot hpair (hlen.trans hcard)

theorem jvProd_facet (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hcard : f.card = Fintype.card Q.B) :
    F48.jvProd Q.chi f = Q.chi.prod true * Q.chi.prod false := by
  rw [F48.JvList.jvProd_eq Q.cs Q.chi f]
  exact prod_facet Q f hf hcard

open Classical in
/-- With
`eq_of_ridge_iff` it gives route (1) of `gen_fac`: adjacent facets generate the same subgroup. -/
theorem ridge_conj (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hcard : f.card = Fintype.card Q.B) (a : Q.B →₀ ℝ) (ha : a ∈ f) :
    ∃ P ∈ Subgroup.closure (rootRefl Q.cs '' ((f.erase a : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ))),
      Q.cs.IsReflection (P⁻¹ * rootRefl Q.cs a * P) ∧ ∀ u : Q.G,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi b) = xv Q.chi b) ↔
          (u = 1 ∨ u = P⁻¹ * rootRefl Q.cs a * P)) := by
  obtain ⟨hroot, hpair, hnd, hmem, -⟩ := facet_list Q f hf
  exact ridge_conj_of_list Q.cs Q.chi f _ hroot hpair hnd hmem hcard a ha

open Classical in
/-- A facet `g` sharing `n - 1` roots with `g'` loses exactly one root `a` outside `g'`: `g - a = g ∩ g'`. -/
theorem exists_erase_eq_inter (Q : CoxFactor) (g g' : Finset (Q.B →₀ ℝ)) (hg : g.card = Fintype.card Q.B)
    (hgg' : (g ∩ g').card + 1 = Fintype.card Q.B) :
    ∃ a ∈ g, ∀ b, b ∈ g.erase a ↔ b ∈ g ∩ g' := by
  have h1 : (g \ g').card = 1 := by
    have := Finset.card_sdiff_add_card_inter g g'
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have haS : a ∈ g \ g' := by
    rw [ha]
    exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.1 haS).1, fun b => ?_⟩
  rw [Finset.mem_erase, Finset.mem_inter]
  constructor
  · rintro ⟨hba, hb⟩
    refine ⟨hb, ?_⟩
    by_contra hb'
    have hbS : b ∈ g \ g' := Finset.mem_sdiff.2 ⟨hb, hb'⟩
    rw [ha, Finset.mem_singleton] at hbS
    exact hba hbS
  · rintro ⟨hb, hb'⟩
    refine ⟨fun hba => ?_, hb⟩
    rw [hba] at hb'
    exact (Finset.mem_sdiff.1 haS).2 hb'

open Classical in
/-- if two facets `f`, `f'` of `Γ` share `n - 1`
roots (the adjacency of `gamma_strongConn`), the root reflections of `f` lie in the subgroup generated by those of
`f'`: the ridge reflection of `f ∩ f'` is `P⁻¹ t_a P` read from `f` and `P'⁻¹ t_{a'} P'` read from `f'`
(`ridge_conj`, `eq_of_ridge_iff`), so `t_a = P (P'⁻¹ t_{a'} P') P⁻¹`. -/
theorem closure_le_of_adj (Q : CoxFactor) (f f' : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hf' : f' ∈ gammaC Q.chi) (hcard : f.card = Fintype.card Q.B) (hcard' : f'.card = Fintype.card Q.B)
    (hadj : (f ∩ f').card + 1 = Fintype.card Q.B) :
    Subgroup.closure (rootRefl Q.cs '' (f : Set (Q.B →₀ ℝ))) ≤
      Subgroup.closure (rootRefl Q.cs '' (f' : Set (Q.B →₀ ℝ))) := by
  obtain ⟨a, ha, hea⟩ := exists_erase_eq_inter Q f f' hcard hadj
  obtain ⟨a', ha', hea'⟩ := exists_erase_eq_inter Q f' f hcard' (by rw [Finset.inter_comm]; exact hadj)
  have heq : f.erase a = f'.erase a' := by
    ext b
    rw [hea, hea', Finset.inter_comm]
  obtain ⟨P, hP, hrefl, hiff⟩ := ridge_conj Q f hf hcard a ha
  obtain ⟨P', hP', -, hiff'⟩ := ridge_conj Q f' hf' hcard' a' ha'
  rw [← heq] at hiff' hP'
  have ht := eq_of_ridge_iff Q.cs _ hrefl hiff' hiff
  have herase : f.erase a ⊆ f' := fun b hb => (Finset.mem_inter.1 ((hea b).1 hb)).2
  have hsub : Subgroup.closure (rootRefl Q.cs '' ((f.erase a : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ))) ≤
      Subgroup.closure (rootRefl Q.cs '' (f' : Set (Q.B →₀ ℝ))) :=
    Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.2 herase))
  have hPK := hsub hP
  have hP'K := hsub hP'
  have ha'K : rootRefl Q.cs a' ∈ Subgroup.closure (rootRefl Q.cs '' (f' : Set (Q.B →₀ ℝ))) :=
    Subgroup.subset_closure ⟨a', Finset.mem_coe.2 ha', rfl⟩
  have htK : P⁻¹ * rootRefl Q.cs a * P ∈ Subgroup.closure (rootRefl Q.cs '' (f' : Set (Q.B →₀ ℝ))) := by
    rw [ht]
    exact mul_mem (mul_mem (inv_mem hP'K) ha'K) hP'K
  have haK : rootRefl Q.cs a ∈ Subgroup.closure (rootRefl Q.cs '' (f' : Set (Q.B →₀ ℝ))) := by
    have e : rootRefl Q.cs a = P * (P⁻¹ * rootRefl Q.cs a * P) * P⁻¹ := by group
    rw [e]
    exact mul_mem (mul_mem hPK htK) (inv_mem hPK)
  rw [Subgroup.closure_le]
  rintro _ ⟨b, hb, rfl⟩
  show _ ∈ Subgroup.closure _
  by_cases hba : b = a
  · rw [hba]
    exact haK
  · exact Subgroup.subset_closure
      ⟨b, Finset.mem_coe.2 (herase (Finset.mem_erase.2 ⟨hba, Finset.mem_coe.1 hb⟩)), rfl⟩

end Factor

end StabFacAux

end F60
