/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base049.Basic
public import Library.Base049.BaseApi
public import Library.Base049.C1Api
public import Library.Base016.Main
public import Library.Base032.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F49

namespace CoconnApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Reachability is carried along a map that sends adjacent vertices to reachable ones. -/
theorem reach_of_map {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β} (f : α → β)
    (hf : ∀ a b, G.Adj a b → H.Reachable (f a) (f b)) {a b : α} (h : G.Reachable a b) :
    H.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

noncomputable def nonEdge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    SimpleGraph ↥(verts (cpf cs χ)) :=
  SimpleGraph.fromRel fun u v : ↥(verts (cpf cs χ)) =>
    ({u.1, v.1} : Finset (CPFVtx B)) ∉ cpf cs χ

theorem mem_verts_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) : v ∈ verts (cpf cs χ) ↔ ({v} : Finset (CPFVtx B)) ∈ cpf cs χ := by
  constructor
  · intro h
    unfold verts at h
    exact (Finset.mem_filter.1 h).2
  · intro h
    exact F16.cpf_face_subset_verts cs χ _ h (Finset.mem_singleton_self v)

/-- Two different vertices with the same root, or with incompatible roots, span no edge of `cpf`. -/
theorem pair_not_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u v : CPFVtx B) (huv : u ≠ v) (h : u.root = v.root ∨ ¬ Compat χ u.root v.root) :
    ({u, v} : Finset (CPFVtx B)) ∉ cpf cs χ := by
  intro hs
  have hu : u ∈ ({u, v} : Finset (CPFVtx B)) := Finset.mem_insert_self u {v}
  have hv : v ∈ ({u, v} : Finset (CPFVtx B)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  rcases h with h | h
  · exact huv (F16.cpf_root_injOn cs χ _ hs u hu v hv h)
  · obtain ⟨f, hf, w, hfv⟩ := (F16.CpfApi.mem_cpf_iff cs χ _).1 hs
    obtain ⟨a, ha, hau⟩ := (hfv u).1 hu
    obtain ⟨b, hb, hbv⟩ := (hfv v).1 hv
    have hra : u.root = a := by rw [← hau]
    have hrb : v.root = b := by rw [← hbv]
    have hab : a ≠ b := by
      intro e
      apply huv
      rw [← hau, ← hbv, e]
    apply h
    rw [hra, hrb]
    exact ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).2 a ha b hb hab

theorem adj_of [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u v : ↥(verts (cpf cs χ))) (huv : u.1 ≠ v.1)
    (h : u.1.root = v.1.root ∨ ¬ Compat χ u.1.root v.1.root) : (nonEdge cs χ).Adj u v := by
  unfold nonEdge
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun e => huv (congrArg Subtype.val e), Or.inl (pair_not_mem cs χ u.1 v.1 huv h)⟩

/-- The canonical vertex `(a, x_a)` over a root `a ∈ Φ_{≥-1}`. -/
noncomputable def canon [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a : B →₀ ℝ) (ha : a ∈ aPos cs) : ↥(verts (cpf cs χ)) :=
  ⟨⟨a, xv χ a⟩, by
    rw [mem_verts_iff, F16.singleton_mem_cpf]
    refine ⟨ha, 1, ?_⟩
    simp⟩

theorem reach_same_root [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u v : ↥(verts (cpf cs χ))) (h : u.1.root = v.1.root) : (nonEdge cs χ).Reachable u v := by
  by_cases e : u.1 = v.1
  · rw [Subtype.ext e]
  · exact (adj_of cs χ u v e (Or.inl h)).reachable

theorem reach_canon [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u : ↥(verts (cpf cs χ))) (ha : u.1.root ∈ aPos cs) :
    (nonEdge cs χ).Reachable u (canon cs χ u.1.root ha) :=
  reach_same_root cs χ _ _ rfl

theorem reach_incompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a b : B →₀ ℝ) (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) (h : ¬ Compat χ a b) :
    (nonEdge cs χ).Reachable (canon cs χ a ha) (canon cs χ b hb) := by
  refine (adj_of cs χ _ _ ?_ (Or.inr h)).reachable
  intro e
  exact hab (congrArg CPFVtx.root e)

theorem negSimple_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (k : B) :
    -simpleRoot k ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inr ⟨k, rfl⟩)

theorem negSimple_apply (k : B) : (-simpleRoot k : B →₀ ℝ) k = -1 := by
  simp [simpleRoot]

/-- `-α_k` is joined to every `β ∈ Φ_{≥-1}` with `β_k > 0`. -/
theorem reach_neg_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : B) (β : B →₀ ℝ) (hβ : β ∈ aPos cs) (hk : 0 < β k) :
    (nonEdge cs χ).Reachable (canon cs χ (-simpleRoot k) (negSimple_mem cs k)) (canon cs χ β hβ) := by
  refine reach_incompat cs χ _ _ _ _ ?_ ?_
  · intro e
    have h1 := negSimple_apply k
    rw [e] at h1
    linarith
  · intro hc
    have := (C1Api.compat_neg_simple cs χ k β hβ).1 hc
    linarith

/-- Every vertex over a root of `Φ_{≥-1}` reaches some `-α_k`. -/
theorem reach_some_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    ∃ k, (nonEdge cs χ).Reachable (canon cs χ a ha) (canon cs χ (-simpleRoot k) (negSimple_mem cs k)) := by
  rcases (F16.mem_aPos cs a).1 ha with hp | ⟨i, rfl⟩
  · obtain ⟨hr, hn⟩ := hp
    have hne : a ≠ 0 := F16.Glue.root_ne_zero cs hr
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hcon
      exact hne (Finsupp.ext fun k => by
        by_contra hk
        exact hcon ⟨k, hk⟩)
    have hpos : 0 < a k := lt_of_le_of_ne (hn k) (Ne.symm hk)
    exact ⟨k, (reach_neg_pos cs χ k a ha hpos).symm⟩
  · exact ⟨i, SimpleGraph.Reachable.refl _⟩

/-- For a Coxeter edge `i - j` (`M i j ≠ 2`), `-α_i` and `-α_j` are joined (through `s_i α_j`). -/
theorem reach_edge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : B) (hij : i ≠ j) (hM : M i j ≠ 2) :
    (nonEdge cs χ).Reachable (canon cs χ (-simpleRoot i) (negSimple_mem cs i))
      (canon cs χ (-simpleRoot j) (negSimple_mem cs j)) := by
  classical
  have h0 : M i j ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs i j
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  have h3 : (3 : ℝ) ≤ (M i j : ℝ) := by
    have : 3 ≤ M i j := by omega
    exact_mod_cast this
  have hcos : 0 < Real.cos (Real.pi / (M i j : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpi := Real.pi_pos
    have hMpos : (0 : ℝ) < (M i j : ℝ) := by linarith
    constructor
    · have : 0 < Real.pi / (M i j : ℝ) := div_pos hpi hMpos
      linarith
    · rw [div_lt_iff₀ hMpos]
      nlinarith
  set β := F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot j) with hβdef
  have hβ : β = simpleRoot j - (2 * -Real.cos (Real.pi / (M i j : ℝ))) • simpleRoot i := by
    rw [hβdef, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hcoef : ∀ l, β l = (if j = l then (1 : ℝ) else 0) -
      (2 * -Real.cos (Real.pi / (M i j : ℝ))) * (if i = l then (1 : ℝ) else 0) := by
    intro l
    rw [hβ, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    simp only [simpleRoot, Finsupp.single_apply]
  have hβi : 0 < β i := by
    rw [hcoef i]
    split_ifs <;> first | linarith | exact absurd rfl ‹¬ i = i›
  have hβj : 0 < β j := by
    rw [hcoef j]
    split_ifs <;> first | linarith | exact absurd rfl ‹¬ j = j›
  have hmem : β ∈ aPos cs := by
    refine (F16.mem_aPos cs β).2 (Or.inl ⟨⟨cs.simple i, j, rfl⟩, ?_⟩)
    intro l
    rw [hcoef l]
    split_ifs <;> linarith
  exact (reach_neg_pos cs χ i β hmem hβi).trans (reach_neg_pos cs χ j β hmem hβj).symm

/-- All negative simple roots lie in one component (irreducible `W`). -/
theorem reach_neg_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (i j : B) :
    (nonEdge cs χ).Reachable (canon cs χ (-simpleRoot i) (negSimple_mem cs i))
      (canon cs χ (-simpleRoot j) (negSimple_mem cs j)) := by
  refine reach_of_map (G := F16.coxeterGraph M)
    (fun k => canon cs χ (-simpleRoot k) (negSimple_mem cs k)) ?_ (hirr.2.preconnected i j)
  intro a b hab
  unfold F16.coxeterGraph at hab
  rw [SimpleGraph.fromRel_adj] at hab
  obtain ⟨hne, h | h⟩ := hab
  · exact reach_edge cs χ a b hne h
  · exact (reach_edge cs χ b a (Ne.symm hne) h).symm

theorem nonEdge_preconnected [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : (nonEdge cs χ).Preconnected := by
  intro u v
  have hu : u.1.root ∈ aPos cs := ((F16.singleton_mem_cpf cs χ u.1).1 ((mem_verts_iff cs χ u.1).1 u.2)).1
  have hv : v.1.root ∈ aPos cs := ((F16.singleton_mem_cpf cs χ v.1).1 ((mem_verts_iff cs χ v.1).1 v.2)).1
  obtain ⟨k, hk⟩ := reach_some_neg cs χ _ hu
  obtain ⟨l, hl⟩ := reach_some_neg cs χ _ hv
  exact (reach_canon cs χ u hu).trans (hk.trans ((reach_neg_neg cs hirr χ k l).trans
    (hl.symm.trans (reach_canon cs χ v hv).symm)))

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (Uniform; no type list.)", count 2): -/
theorem coconn_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (SimpleGraph.fromRel fun u v : ↥(verts (cpf cs χ)) =>
      ({u.1, v.1} : Finset (CPFVtx B)) ∉ cpf cs χ).Preconnected := by
  exact nonEdge_preconnected cs hirr χ

end Exports

end CoconnApi

end F49
