/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussglue
public import Library.Base045.Main
public import Library.Base043.Main
public import Library.Base012.Main
public import Library.Base059.OppAux
public import Library.Base073.Main
public import Library.Base049.Main
public import Library.Steps.P1l43a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSLINK

open F1 F16 F18 F45.Fibre

attribute [local instance high] Finset.decidableDforallFinset

section Joins
variable {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)] (X : ∀ j, Finset (Finset (V j)))

theorem join_dim (hX : ∀ j, IsComplex (X j)) : dim (joinF X) = (∑ j, (dim (X j) + 1)) - 1 := HXRF.U04Aux.dim_joinFamily X hX

/-- the number of elements of a set of vertices of the join is the sum over its fibres -/
theorem card_fib (s : Finset (Σₗ j, V j)) : s.card = ∑ j, (fib j s).card := by
  conv_lhs => rw [← enc_fib s]
  rw [Finset.card_map, Finset.card_sigma]

/-- replace one member of a family of faces -/
theorem upd_mem {σ : ∀ j, Finset (V j)} (hσ : ∀ j, σ j ∈ X j) {j : Fin r} {t : Finset (V j)} (ht : t ∈ X j) : ∀ k, Function.update σ j t k ∈ X k := by
  intro k
  by_cases h : k = j
  · subst h; rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne h]; exact hσ k

theorem facet_enc (hX : ∀ j, IsComplex (X j)) (s : Finset (Σₗ j, V j)) : s ∈ facets (joinF X) ↔ ∀ j, fib j s ∈ facets (X j) := by
  constructor
  · intro h j
    obtain ⟨h1, h2⟩ := F31.CplxGlue.mem_facets.1 h
    have hs := (mem_joinF_iff_fib X s).1 h1
    refine F31.CplxGlue.mem_facets.2 ⟨hs j, fun t ht hst => ?_⟩
    have hm : (Finset.univ.sigma (Function.update (fun k => fib k s) j t)).map toLex.toEmbedding ∈ joinF X := (enc_mem_joinF X _).2 (upd_mem X hs ht)
    have hle : s ⊆ (Finset.univ.sigma (Function.update (fun k => fib k s) j t)).map toLex.toEmbedding := by
      rw [subset_iff_fib]
      intro k
      rw [fib_enc]
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact hst
      · rw [Function.update_of_ne hk]
    have he := congrArg (fib j) (h2 _ hm hle)
    rwa [fib_enc, Function.update_self] at he
  · intro h
    refine F31.CplxGlue.mem_facets.2 ⟨(mem_joinF_iff_fib X s).2 fun j => (F31.CplxGlue.mem_facets.1 (h j)).1, fun t ht hst => ?_⟩
    rw [fib_ext]
    exact fun j => (F31.CplxGlue.mem_facets.1 (h j)).2 _ ((mem_joinF_iff_fib X t).1 ht j) (subset_iff_fib.1 hst j)

/-- **a finite join is pure if and only if each factor is pure** -/
theorem join_pure (hX : ∀ j, IsComplex (X j)) : IsPure (joinF X) ↔ ∀ j, IsPure (X j) := by
  constructor
  · intro h j t ht
    have ex : ∀ k, ∃ s ∈ facets (X k), (s.card : ℤ) - 1 = dim (X k) := fun k => CMDOWN.exists_top (hX k)
    choose σ h1 h2 using ex
    have hf : (Finset.univ.sigma (Function.update σ j t)).map toLex.toEmbedding ∈ facets (joinF X) := by
      rw [facet_enc X hX]
      intro k
      rw [fib_enc]
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne hk]; exact h1 k
    have hc := h _ hf
    rw [join_dim X hX, card_fib] at hc
    push_cast at hc
    have e1 : ∑ k, (((fib k ((Finset.univ.sigma (Function.update σ j t)).map toLex.toEmbedding)).card : ℕ) : ℤ) = ∑ k, (dim (X k) + 1) := by linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e1
    rw [Finset.sum_congr (rfl : Finset.univ.erase j = Finset.univ.erase j) (g := fun k => dim (X k) + 1) fun k hk => by
      rw [fib_enc, Function.update_of_ne (Finset.ne_of_mem_erase hk)]; have := h2 k; linarith] at e1
    rw [fib_enc, Function.update_self] at e1
    linarith
  · intro h s hs
    rw [facet_enc X hX] at hs
    rw [join_dim X hX, card_fib]
    push_cast
    rw [Finset.sum_congr rfl fun j _ => show (((fib j s).card : ℕ) : ℤ) = dim (X j) + 1 by have := h j _ (hs j); linarith]

/-- **a finite join of Cohen-Macaulay complexes is Cohen-Macaulay** -/
theorem join_cm (h : ∀ j, IsCM (X j)) : IsCM (joinF X) := by
  have hX : ∀ j, IsComplex (X j) := fun j => (h j).1
  refine ⟨joinF_isComplex X hX, fun s hs i hi => ?_⟩
  have hs' := (mem_joinF_iff_fib X s).1 hs
  have hl : link (joinF X) s = joinF fun j => link (X j) (fib j s) := by
    conv_lhs => rw [← enc_fib s]
    exact F45.link_joinF X _
  have hc : ∀ j, IsComplex (link (X j) (fib j s)) := fun j => F31.CplxGlue.isComplex_link _ _ (hX j) (hs' j)
  rw [hl, join_dim _ hc] at hi
  rw [hl]
  have := HXRF.U04Aux.joinFamily_below (fun j => link (X j) (fib j s)) (fun _ => ∅) (fun j => dim (link (X j) (fib j s))) hc (fun _ => Or.inl rfl)
    (fun _ => Finset.empty_subset _) (fun j k hk => by
      have h2 := (h j).2 _ (hs' j) k hk
      have e : link (X j) (fib j s) \ ∅ = link (X j) (fib j s) := Finset.sdiff_empty
      rw [← e] at h2
      exact h2) i hi
  simpa only [Finset.sdiff_empty] using this

/-- **a factor of a finite join is Cohen-Macaulay if the join is** -/
theorem factor_cm (hX : ∀ j, IsComplex (X j)) (h : IsCM (joinF X)) (j : Fin r) : IsCM (X j) := by
  have ex : ∀ k, ∃ s ∈ facets (X k), (s.card : ℤ) - 1 = dim (X k) := fun k => CMDOWN.exists_top (hX k)
  choose σ h1 _ using ex
  let σ' : ∀ k, Finset (V k) := Function.update σ j ∅
  have hσ : ∀ k, σ' k ∈ X k := upd_mem X (fun k => (F31.CplxGlue.mem_facets.1 (h1 k)).1) (hX j).1
  have hcm := F31.CplxGlue.isCM_link _ h _ ((enc_mem_joinF X σ').2 hσ)
  rw [F45.link_joinF] at hcm
  refine (ODDLEM.cm_iff_of_iso (X := X j) ?_).2 hcm
  have hj : link (X j) (σ' j) = X j := by
    show link (X j) (Function.update σ j ∅ j) = X j
    rw [Function.update_self]; exact F31.CplxGlue.link_empty _
  have hk : ∀ k, k ≠ j → link (X k) (σ' k) = {∅} := by
    intro k hk
    show link (X k) (Function.update σ j ∅ k) = {∅}
    rw [Function.update_of_ne hk]
    exact CMDOWN.link_facet (hX k) (F31.CplxGlue.mem_facets.1 (h1 k)).1 (F31.CplxGlue.mem_facets.1 (h1 k)).2
  have hZ : ∀ k, IsComplex (link (X k) (σ' k)) := fun k => F31.CplxGlue.isComplex_link _ _ (hX k) (hσ k)
  have hface : ∀ s : Finset (V j), s ∈ X j ↔ s.map (emb j) ∈ joinF fun k => link (X k) (σ' k) := by
    intro s
    rw [mem_joinF_iff_fib]
    constructor
    · intro hs k
      by_cases hkj : k = j
      · subst hkj; rw [fib_map_emb_self, hj]; exact hs
      · rw [fib_map_emb_ne hkj, hk k hkj]; exact Finset.mem_singleton_self _
    · intro hs
      have := hs j
      rwa [fib_map_emb_self, hj] at this
  refine F18.JoinApi.simpIso_of_bijOn _ _ (F18.JoinApi.face_subset_verts _ (hX j)) (F18.JoinApi.face_subset_verts _ (joinF_isComplex _ hZ)) (emb j) ?_ ?_ ?_ ?_
  · intro v hv
    rw [F18.JoinApi.mem_verts_iff] at hv ⊢
    have := (hface {v}).1 hv
    rwa [Finset.map_singleton] at this
  · exact fun v _ v' _ he => (emb j).injective he
  · intro x hx
    obtain ⟨k, v, rfl⟩ := exists_eq_toLex x
    have hv := (F18.mem_verts_joinF _ hZ k v).1 hx
    by_cases hkj : k = j
    · subst hkj; rw [hj] at hv; exact ⟨v, hv, rfl⟩
    · rw [hk k hkj, F18.JoinApi.mem_verts_iff, Finset.mem_singleton] at hv
      exact absurd hv (Finset.singleton_ne_empty v)
  · intro s _
    rw [hface s, Finset.map_eq_image]
    constructor <;> intro h <;> convert h

end Joins

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- the finite set structure of a set of nodes (any one would do) -/
@[instance_reducible]
noncomputable def setFin {B : Type} [Fintype B] (K : Set B) : Fintype K := Fintype.ofFinite K

attribute [local instance] setFin

section Para
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

/-- the standard parabolic subgroup `W_K` with its Coxeter system -/
noncomputable abbrev pcs (K : Set B) : CoxeterSystem (F13.restrictMatrix M K) (F13.parabolic cs K) := F59.OppAux.compCs cs K

/-- the inclusion of the span of the simple roots of `K` -/
noncomputable abbrev em (K : Set B) : (K →₀ ℝ) → (B →₀ ℝ) := Finsupp.mapDomain Subtype.val

/-- the colouring of `K` -/
noncomputable abbrev pchi {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Set B) : Bicolouring (pcs cs K) := F59.OppAux.compChi cs χ K

variable {cs}

omit [Fintype B] [DecidableEq B] in
theorem em_inj (K : Set B) : Function.Injective (em K) := Finsupp.mapDomain_injective Subtype.val_injective

omit [Fintype B] [DecidableEq B] in
theorem em_at {K : Set B} (x : K →₀ ℝ) (i : K) : em K x i.1 = x i := Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i

omit [Fintype B] [DecidableEq B] in
theorem em_off {K : Set B} (x : K →₀ ℝ) {i : B} (hi : i ∉ K) : em K x i = 0 :=
  Finsupp.mapDomain_of_notMem_range x i (by rintro ⟨k, rfl⟩; exact hi k.2)

omit [Fintype B] [DecidableEq B] in
theorem em_add {K : Set B} (x y : K →₀ ℝ) : em K (x + y) = em K x + em K y := Finsupp.mapDomain_add

omit [Fintype B] [DecidableEq B] in
theorem em_neg {K : Set B} (x : K →₀ ℝ) : em K (-x) = -em K x := F59.OppAux.mapDomain_neg' _ _

omit [Fintype B] [DecidableEq B] in
theorem em_sub {K : Set B} (x y : K →₀ ℝ) : em K (x - y) = em K x - em K y := by rw [sub_eq_add_neg, em_add, em_neg, ← sub_eq_add_neg]

omit [Fintype B] [DecidableEq B] in
theorem em_smul {K : Set B} (c : ℝ) (x : K →₀ ℝ) : em K (c • x) = c • em K x := Finsupp.mapDomain_smul c x

omit [Fintype B] [DecidableEq B] in
theorem em_simple {K : Set B} (i : K) : em K (simpleRoot i) = simpleRoot i.1 := F59.OppAux.mapDomain_simpleRoot _ i

omit [Fintype B] [DecidableEq B] in
theorem em_form {K : Set B} (x y : K →₀ ℝ) : φ M (em K x) (em K y) = φ (F13.restrictMatrix M K) x y := F13.Para.form_embed M K x y

omit [Fintype B] [DecidableEq B] in
theorem em_exists {K : Set B} (b : B →₀ ℝ) (h : ∀ i, i ∉ K → b i = 0) : ∃ x : K →₀ ℝ, em K x = b := by
  refine ⟨b.comapDomain Subtype.val Subtype.val_injective.injOn, Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun i hi => ?_⟩
  by_contra hc
  exact Finsupp.mem_support_iff.1 hi (h i fun hk => hc ⟨⟨i, hk⟩, rfl⟩)

omit [DecidableEq B] in
theorem rep_simple {K : Set B} (i : K) (x : K →₀ ℝ) : ρ cs (cs.simple i.1) (em K x) = em K (ρ (pcs cs K) ((pcs cs K).simple i) x) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, em_sub, em_smul, em_simple, ← em_form, em_simple]

omit [DecidableEq B] in
/-- the elements of `W_K` act on the span of the simple roots of `K` as in the group `W_K` -/
theorem rep_em {K : Set B} (g : F13.parabolic cs K) : ∀ x : K →₀ ℝ, ρ cs g.1 (em K x) = em K (ρ (pcs cs K) g x) := by
  refine (pcs cs K).simple_induction (p := fun g => ∀ x : K →₀ ℝ, ρ cs g.1 (em K x) = em K (ρ (pcs cs K) g x)) g ?_ ?_ ?_
  · intro i x
    rw [F59.OppAux.compCs_simple, rep_simple]
  · intro x; simp
  · intro a b ha hb x
    rw [Subgroup.coe_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]

omit [Fintype B] [DecidableEq B] [Finite W] in
/-- a vector orthogonal to a pair with zero products -/
theorem form_zero {x y : B →₀ ℝ} (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → φ M (simpleRoot i) (simpleRoot j) = 0) : φ M x y = 0 := by
  have hx : x = x.sum fun i a => a • (simpleRoot i : B →₀ ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    exact Finsupp.sum_congr fun i _ => by simp [simpleRoot]
  have hy : y = y.sum fun i a => a • (simpleRoot i : B →₀ ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single y]
    exact Finsupp.sum_congr fun i _ => by simp [simpleRoot]
  have h1 : ∀ i, x i ≠ 0 → φ M (simpleRoot i) y = 0 := by
    intro i hi
    rw [hy, Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [map_smul, h i j hi (Finsupp.mem_support_iff.1 hj), smul_zero]
  rw [F16.Glue.geometricForm_comm, hx, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, F16.Glue.geometricForm_comm, h1 i (Finsupp.mem_support_iff.1 hi), smul_zero]

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem simple_two {i j : B} (h : M i j = 2) : φ M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [F16.CoxeterMatrix.geometricForm, simpleRoot, simpleRoot, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single]
  simp [h]

omit [DecidableEq B] in
/-- a positive root of `W` with support in `K` is a positive root of `W_K` -/
theorem pos_descend (K : Set B) : ∀ b ∈ positiveRoots cs, (∀ i, i ∉ K → b i = 0) → ∃ x ∈ positiveRoots (pcs cs K), em K x = b := by
  classical
  refine F73.RootApi.posRoot_induction cs _ ?_ ?_
  · intro i hi
    have hk : i ∈ K := by
      by_contra hk
      have := hi i hk
      simp [simpleRoot] at this
    exact ⟨simpleRoot ⟨i, hk⟩, F20.TauApi.TauInt.simpleRoot_mem_positiveRoots _ _, em_simple _⟩
  · intro b hb i hi _ _ ih hs
    have hk : i ∈ K := by
      by_contra hk
      exact hi.ne' (hs i hk)
    obtain ⟨x, hx, he⟩ := ih fun j hj => by
      have hij : i ≠ j := fun h => hj (h ▸ hk)
      rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, hs j hj]
      simp [simpleRoot, Finsupp.single_apply, hij]
    have hy : em K (ρ (pcs cs K) ((pcs cs K).simple ⟨i, hk⟩) x) = b := by
      rw [← rep_simple, he]
      change ρ cs (cs.simple i) (ρ cs (cs.simple i) b) = b
      rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one, Module.End.one_apply]
    refine ⟨ρ (pcs cs K) ((pcs cs K).simple ⟨i, hk⟩) x, ⟨F9.Glue.geometricRepresentation_mem_roots (pcs cs K) _ hx.1, fun j => ?_⟩, hy⟩
    rw [← em_at, hy]; exact hb.2 _

omit [DecidableEq B] in
theorem root_descend (K : Set B) {b : B →₀ ℝ} (hb : b ∈ roots cs) (hs : ∀ i, i ∉ K → b i = 0) : ∃ x ∈ roots (pcs cs K), em K x = b := by
  classical
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hb with h | h
  · obtain ⟨x, hx, he⟩ := pos_descend K b h hs
    exact ⟨x, hx.1, he⟩
  · obtain ⟨x, hx, he⟩ := pos_descend K (-b) h fun i hi => by rw [Finsupp.neg_apply, hs i hi, neg_zero]
    obtain ⟨u, i, hu⟩ := hx.1
    refine ⟨-x, ⟨u * (pcs cs K).simple i, i, ?_⟩, by rw [em_neg, he, neg_neg]⟩
    rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self, ← hu, ← map_neg]
    congr 1
    rw [mul_one, two_smul]; abel

omit [DecidableEq B] in
/-- an almost positive root of `W` with support in `K` is one of `W_K` -/
theorem apos_descend (K : Set B) {b : B →₀ ℝ} (hb : b ∈ aPos cs) (hs : ∀ i, i ∉ K → b i = 0) : ∃ x ∈ aPos (pcs cs K), em K x = b := by
  rcases (F16.mem_aPos cs b).1 hb with h | ⟨i, rfl⟩
  · obtain ⟨x, hx, he⟩ := pos_descend K b h hs
    exact ⟨x, (F16.mem_aPos _ x).2 (Or.inl hx), he⟩
  · have hk : i ∈ K := by
      by_contra hk
      have := hs i hk
      simp [simpleRoot] at this
    exact ⟨-simpleRoot ⟨i, hk⟩, (F16.mem_aPos _ _).2 (Or.inr ⟨_, rfl⟩), by rw [em_neg, em_simple]⟩

end Para

section Comps
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

omit [Fintype B] [DecidableEq B] in
theorem adj_iff {a b : B} : (coxeterGraph M).Adj a b ↔ a ≠ b ∧ M a b ≠ 2 := by
  unfold F16.coxeterGraph
  simp only [SimpleGraph.fromRel_adj, M.symmetric b a, or_self, ne_eq]

/-- the sets `P 0, ..., P (r-1)` of nodes are the vertex sets of the connected components of the Coxeter graph on the nodes outside `N`: they
cover the complement of `N`, they are disjoint, nodes of different sets commute, and each `P j` carries a connected Coxeter graph. So `W_(I-N)` is the product of the irreducible standard
parabolic subgroups `W_(P j)`. -/
structure Comps (M : CoxeterMatrix B) (N : Finset B) {r : ℕ} (P : Fin r → Set B) : Prop where
  cover : ∀ i, i ∉ N ↔ ∃ j, i ∈ P j
  disj : ∀ j k, j ≠ k → Disjoint (P j) (P k)
  comm : ∀ j k, j ≠ k → ∀ a ∈ P j, ∀ b ∈ P k, M a b = 2
  irr : ∀ j, F16.IsIrreducible (F13.restrictMatrix M (P j))

omit [DecidableEq B] in
/-- each set `N` of nodes has such a list of components -/
theorem comps_exist (M : CoxeterMatrix B) (N : Finset B) : ∃ (r : ℕ) (P : Fin r → Set B), Comps M N P := by
  classical
  let G := (coxeterGraph M).induce {i | i ∉ N}
  let e := Finite.equivFin G.ConnectedComponent
  have hG : ∀ a b : {i | i ∉ N}, a.1 ≠ b.1 → G.connectedComponentMk a ≠ G.connectedComponentMk b → M a.1 b.1 = 2 := by
    intro a b hne h
    by_contra h2
    refine h (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_))
    exact (adj_iff (M := M)).2 ⟨hne, h2⟩
  refine ⟨_, fun j => {i | ∃ h : i ∉ N, e (G.connectedComponentMk ⟨i, h⟩) = j}, ⟨fun i => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩, ?_, ?_, ?_⟩⟩
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro i ⟨h, h1⟩ ⟨h', h2⟩
    exact hjk (h1.symm.trans h2)
  · rintro j k hjk a ⟨ha, h1⟩ b ⟨hb, h2⟩
    refine hG ⟨a, ha⟩ ⟨b, hb⟩ ?_ ?_
    · rintro rfl; exact hjk (h1.symm.trans h2)
    · intro h; rw [h] at h1; exact hjk (h1.symm.trans h2)
  · intro j
    obtain ⟨⟨a, ha⟩, hj⟩ := (e.symm j).exists_rep
    have haj : e (G.connectedComponentMk ⟨a, ha⟩) = j := by
      have : G.connectedComponentMk ⟨a, ha⟩ = e.symm j := hj
      rw [this, Equiv.apply_symm_apply]
    refine ⟨⟨⟨a, ha, haj⟩⟩, ?_⟩
    rw [show F16.coxeterGraph (F13.restrictMatrix M {i | ∃ h : i ∉ N, e (G.connectedComponentMk ⟨i, h⟩) = j}) = (F16.coxeterGraph M).induce _ from F13.Glue.coxeterGraph_restrict M _]
    have hmem : a ∈ {i | ∃ h : i ∉ N, e (G.connectedComponentMk ⟨i, h⟩) = j} := ⟨ha, haj⟩
    apply SimpleGraph.induce_connected_of_patches a hmem
    rintro v ⟨hv, hvj⟩
    have hr : G.Reachable ⟨a, ha⟩ ⟨v, hv⟩ := SimpleGraph.ConnectedComponent.exact (e.injective (haj.trans hvj.symm))
    obtain ⟨p⟩ := hr
    let f : G →g coxeterGraph M := (SimpleGraph.Embedding.induce (G := coxeterGraph M) {i | i ∉ N}).toHom
    let q := p.map f
    refine ⟨{x | x ∈ q.support}, ?_, q.start_mem_support, q.end_mem_support, ?_⟩
    · intro x hx
      have hx' : x ∈ p.support.map f := by rw [← SimpleGraph.Walk.support_map]; exact hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
      exact ⟨y.2, by rw [← haj]; exact congrArg e (SimpleGraph.ConnectedComponent.sound (p.takeUntil y hy).reachable.symm)⟩
    · exact ((q.connected_induce_support).preconnected _ _)

namespace Comps
variable {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

include hP

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem off {j : Fin r} {i : B} (hi : i ∈ N) : i ∉ P j := fun h => (hP.cover i).2 ⟨j, h⟩ hi

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem orth {j k : Fin r} (hjk : j ≠ k) (x : P j →₀ ℝ) (y : P k →₀ ℝ) : φ M (em (P j) x) (em (P k) y) = 0 := by
  refine form_zero fun a b ha hb => simple_two (hP.comm j k hjk a ?_ b ?_)
  · by_contra h; exact ha (em_off x h)
  · by_contra h; exact hb (em_off y h)

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem orth_simple {j k : Fin r} (hjk : j ≠ k) {a : B} (ha : a ∈ P j) (y : P k →₀ ℝ) : φ M (simpleRoot a) (em (P k) y) = 0 := by
  have := hP.orth hjk (simpleRoot ⟨a, ha⟩) y
  rwa [em_simple] at this

omit [DecidableEq B] in
/-- a root with support outside `N` lies in one component -/
theorem one_comp {b : B →₀ ℝ} (hb : b ∈ roots cs) (hs : ∀ i ∈ N, b i = 0) : ∃ j, ∀ i, i ∉ P j → b i = 0 := by
  have hc := F73.Supp.root_support_connected cs b hb
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  have haN : a ∉ N := fun h => ha (hs a h)
  obtain ⟨j, hj⟩ := (hP.cover a).1 haN
  refine ⟨j, fun i hi => ?_⟩
  by_contra hne
  obtain ⟨p⟩ := hc.preconnected ⟨a, ha⟩ ⟨i, hne⟩
  have key : ∀ (u v : {i | b i ≠ 0}), ((coxeterGraph M).induce {i | b i ≠ 0}).Walk u v → u.1 ∈ P j → v.1 ∈ P j := by
    intro u v q
    induction q with
    | nil => exact id
    | cons h q ih =>
      rename_i u w v
      refine fun hu => ih ?_
      obtain ⟨k, hk⟩ := (hP.cover w.1).1 fun hw => w.2 (hs _ hw)
      by_contra hw
      have hjk : j ≠ k := fun he => hw (he ▸ hk)
      exact ((adj_iff (M := M)).1 h).2 (hP.comm j k hjk _ hu _ hk)
  exact hi (key _ _ p hj)

omit [DecidableEq B] in
theorem apos_comp {b : B →₀ ℝ} (hb : b ∈ aPos cs) (hs : ∀ i ∈ N, b i = 0) : ∃ j, ∃ x ∈ aPos (pcs cs (P j)), em (P j) x = b := by
  rcases (F16.mem_aPos cs b).1 hb with h | ⟨i, rfl⟩
  · obtain ⟨j, hj⟩ := hP.one_comp h.1 hs
    exact ⟨j, apos_descend _ hb hj⟩
  · obtain ⟨j, hj⟩ := (hP.cover i).1 fun h => by have := hs i h; simp [simpleRoot] at this
    refine ⟨j, apos_descend _ hb fun k hk => ?_⟩
    have : i ≠ k := fun h => hk (h ▸ hj)
    simp [simpleRoot, Finsupp.single_apply, this]

end Comps
end Comps

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18 P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] setFin

section Inv
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
theorem rep_inv (g : W) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation cs g v) = v :=
  F9.Glue.geometricRepresentation_inv_apply_apply cs g v
theorem rep_inv' (g : W) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs g (F16.CoxeterSystem.geometricRepresentation cs g⁻¹ v) = v :=
  F9.Glue.geometricRepresentation_apply_inv_apply cs g v
end Inv

section F6
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the label `(b, k)` of `W_K` as a label of `W` -/
noncomputable abbrev lft (K : Set B) (a : (K →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ := (em K a.1, a.2)

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem lft_inj (K : Set B) : Function.Injective (lft K) := HXP1L43AAux.lift_injective Subtype.val_injective

omit [DecidableEq B] in
theorem lft_label {K : Set B} {m : ℕ} {a : (K →₀ ℝ) × ℕ} (ha : a.1 ∈ aPos (pcs cs K)) : lft K a ∈ FUSS.labelsM cs m ↔ a ∈ FUSS.labelsM (pcs cs K) m :=
  HXP1L43AAux.lift_label_iff cs (pcs cs K) Subtype.val Subtype.val_injective (fun _ _ => rfl) m a ha

/-- compatibility of labels of `W_K` is the same in `W_K` and in `W` -/
theorem compat_par (χ : Bicolouring cs) (K : Set B) {m : ℕ} (hm : 1 ≤ m) {a b : (K →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM (pcs cs K) m) (hb : b ∈ FUSS.labelsM (pcs cs K) m) (hn : a ≠ b) :
    CompatP χ m (lft K a) (lft K b) ↔ CompatP (pchi χ K) m a b := by
  classical
  have h1 : HXP1L43AAux.liftLab Subtype.val a ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m a).1 ha).1).2 ha
  have h2 : HXP1L43AAux.liftLab Subtype.val b ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m b).1 hb).1).2 hb
  have hcol : ∀ k : K, (P1F1.swapC (pchi χ K)).colour k = (P1F1.swapC χ).colour k.1 := fun _ => rfl
  change CompatP χ m (HXP1L43AAux.liftLab Subtype.val a) (HXP1L43AAux.liftLab Subtype.val b) ↔ _
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_all cs (P1F1.swapC χ) m hm h1 h2 ((HXP1L43AAux.lift_injective Subtype.val_injective).ne hn),
    HXP1L43AAux.criterion_all (pcs cs K) (P1F1.swapC (pchi χ K)) m hm ha hb hn, HXP1L43AAux.encode_map _ _ _ Subtype.val_injective hcol,
    HXP1L43AAux.encode_map _ _ _ Subtype.val_injective hcol]
  exact HXP1L43AAux.related_map M _ _ _ _ Subtype.val_injective (fun _ _ => rfl) hcol _ _

omit [DecidableEq B] [Group W] [Finite W] in
theorem formE_zero (c : B → Bool) {a b : B →₀ ℝ} (h : ∀ j k, a j ≠ 0 → b k ≠ 0 → j ≠ k ∧ M j k = 2) : HXP1L43AAux.form M c a b = 0 := by
  classical
  unfold HXP1L43AAux.form
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : b k = 0
  · simp [hk]
  · have ha : a k = 0 := by
      by_contra hn
      exact (h k k hn hk).1 rfl
    have hg : F16.CoxeterMatrix.geometricForm M (simpleRoot k) a = 0 := by
      refine form_zero fun i j hi hj => ?_
      have : i = k := by
        by_contra hik
        exact hi (by simp [simpleRoot, Finsupp.single_apply, Ne.symm hik])
      subst this
      exact simple_two ((M.symmetric i j).trans ((h j i hj hk).2))
    simp [HXP1L43AAux.coefficient, ha, hg]

/-- labels of two different components are compatible -/
theorem compat_cross (χ : Bicolouring cs) {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P) {m : ℕ} (hm : 1 ≤ m) {j k : Fin r} (hjk : j ≠ k)
    {a : (P j →₀ ℝ) × ℕ} {b : (P k →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM (pcs cs (P j)) m) (hb : b ∈ FUSS.labelsM (pcs cs (P k)) m) : CompatP χ m (lft (P j) a) (lft (P k) b) := by
  classical
  have h1 : HXP1L43AAux.liftLab Subtype.val a ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m a).1 ha).1).2 ha
  have h2 : HXP1L43AAux.liftLab Subtype.val b ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m b).1 hb).1).2 hb
  have hsep : ∀ (x : P j →₀ ℝ) (y : P k →₀ ℝ) (u v : B), em (P j) x u ≠ 0 → em (P k) y v ≠ 0 → u ≠ v ∧ M u v = 2 := by
    intro x y u v hu hv
    have hu' : u ∈ P j := by by_contra h; exact hu (em_off x h)
    have hv' : v ∈ P k := by by_contra h; exact hv (em_off y h)
    exact ⟨fun he => Set.disjoint_left.1 (hP.disj j k hjk) hu' (he ▸ hv'), hP.comm j k hjk u hu' v hv'⟩
  have hne : HXP1L43AAux.liftLab Subtype.val a ≠ HXP1L43AAux.liftLab Subtype.val b := by
    intro he
    have h0 := F49.ProdApiAuxBlock.aPos_ne_zero' _ ((HXP1L43AAux.label_iff _ m a).1 ha).1
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
    have hi' : em (P j) a.1 i.1 ≠ 0 := by rw [em_at]; exact hi
    have he' : em (P j) a.1 = em (P k) b.1 := congrArg Prod.fst he
    exact (hsep a.1 b.1 i.1 i.1 hi' (he' ▸ hi')).1 rfl
  change CompatP χ m (HXP1L43AAux.liftLab Subtype.val a) (HXP1L43AAux.liftLab Subtype.val b)
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_all cs (P1F1.swapC χ) m hm h1 h2 hne,
    HXP1L43AAux.encode_map _ (P1F1.swapC (pchi χ (P j))).colour _ Subtype.val_injective (fun _ => rfl),
    HXP1L43AAux.encode_map _ (P1F1.swapC (pchi χ (P k))).colour _ Subtype.val_injective (fun _ => rfl)]
  have e1 : ∀ x : P j →₀ ℝ, ∀ y : P k →₀ ℝ, HXP1L43AAux.form M (P1F1.swapC χ).colour (Finsupp.mapDomain Subtype.val x) (Finsupp.mapDomain Subtype.val y) = 0 :=
    fun x y => formE_zero _ (hsep x y)
  have e2 : ∀ x : P j →₀ ℝ, ∀ y : P k →₀ ℝ, HXP1L43AAux.form M (P1F1.swapC χ).colour (Finsupp.mapDomain Subtype.val y) (Finsupp.mapDomain Subtype.val x) = 0 :=
    fun x y => formE_zero _ fun u v hu hv => ⟨(hsep x y v u hv hu).1.symm, (M.symmetric u v).trans (hsep x y v u hv hu).2⟩
  refine ⟨fun _ => e1 _ _, fun _ => e2 _ _, fun _ => ⟨(e1 _ _).ge, (e2 _ _).ge⟩⟩

theorem compat_comm (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM cs m) (hb : b ∈ FUSS.labelsM cs m) (hn : a ≠ b) (h : CompatP χ m a b) :
    CompatP χ m b a := by
  classical
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_all cs (P1F1.swapC χ) m hm ha hb hn] at h
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_all cs (P1F1.swapC χ) m hm hb ha hn.symm]
  exact ⟨h.2.1, h.1, fun he => ⟨(h.2.2 he.symm).2, (h.2.2 he.symm).1⟩⟩

/-- `-α_i` is compatible exactly with the labels of coordinate `0` at `i` -/
theorem compat_neg (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (i : B) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM cs m) (hn : a ≠ (-simpleRoot i, 1)) :
    CompatP χ m (-simpleRoot i, 1) a ↔ a.1 i = 0 := by
  rw [HXP1L43AAux.compat_swap]
  exact HXP1L43AAux.neg_criterion (CoxFactor.mk B M W cs (P1F1.swapC χ) hirr) m hm i ha hn

end F6

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

omit [DecidableEq B] in
theorem lam_at (x : B →₀ ℝ) (i : B) : φ M (simpleRoot i) (TWU.lamV χ x) = x i * TWU.epsCol χ i / 2 := by
  have := LD1Aux.lam_pair cs χ x i
  linarith

omit [DecidableEq B] in
theorem lam_neg (x : B →₀ ℝ) : TWU.lamV χ (-x) = -TWU.lamV χ x :=
  F59.BaseApi.eq_of_form_simpleRoot cs fun i => by rw [map_neg, lam_at, lam_at, Finsupp.neg_apply]; ring

omit [DecidableEq B] in
theorem lam_add (x y : B →₀ ℝ) : TWU.lamV χ (x + y) = TWU.lamV χ x + TWU.lamV χ y :=
  F59.BaseApi.eq_of_form_simpleRoot cs fun i => by rw [map_add, lam_at, lam_at, lam_at, Finsupp.add_apply]; ring

omit [DecidableEq B] in
theorem lam_q (x : B →₀ ℝ) : TWU.lamV χ (ρ cs (χ.prod false) x) = -ρ cs (χ.prod true) (TWU.lamV χ x) := LD1Aux.lam_colour cs χ true x

/-- **the correction vector** `t(x) = λ(x) - λ_K(x)` for `x` in the span of the simple roots of `K` -/
noncomputable def tt (K : Set B) (x : K →₀ ℝ) : B →₀ ℝ := TWU.lamV χ (em K x) - em K (TWU.lamV (pchi χ K) x)

omit [DecidableEq B] in
theorem lam_em (K : Set B) (x : K →₀ ℝ) : TWU.lamV χ (em K x) = em K (TWU.lamV (pchi χ K) x) + tt χ K x := by unfold tt; abel

omit [DecidableEq B] in
theorem tt_neg (K : Set B) (x : K →₀ ℝ) : tt χ K (-x) = -tt χ K x := by unfold tt; rw [em_neg, lam_neg, lam_neg, em_neg]; abel

omit [DecidableEq B] in
theorem tt_add (K : Set B) (x y : K →₀ ℝ) : tt χ K (x + y) = tt χ K x + tt χ K y := by unfold tt; rw [em_add, lam_add, lam_add, em_add]; abel

variable {N : Finset B} (hN : ∀ i ∈ N, χ.colour i = true) {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)

include hP

omit [DecidableEq B] in
/-- `t(x)` is orthogonal to the simple roots outside `N` -/
theorem tt_orth (j : Fin r) (x : P j →₀ ℝ) {i : B} (hi : i ∉ N) : φ M (simpleRoot i) (tt χ (P j) x) = 0 := by
  unfold tt
  rw [map_sub, lam_at]
  obtain ⟨k, hk⟩ := (hP.cover i).1 hi
  by_cases hjk : k = j
  · subst hjk
    have h2 := lam_at (pchi χ (P k)) x ⟨i, hk⟩
    rw [← em_form, em_simple] at h2
    rw [h2, show em (P k) x i = x ⟨i, hk⟩ from em_at x ⟨i, hk⟩]
    exact sub_self _
  · rw [em_off x fun h => Set.disjoint_left.1 (hP.disj k j hjk) hk h, hP.orth_simple hjk hk]; simp

omit [DecidableEq B] in
/-- the elements of `W_(I-N)` fix `t(x)` -/
theorem fix_tt {v : W} (hv : v ∈ F16.parabolic cs {i | i ∉ N}) (j : Fin r) (x : P j →₀ ℝ) : ρ cs v (tt χ (P j) x) = tt χ (P j) x :=
  (F49.stab_perp cs _ v).2 hv _ fun _ hi => tt_orth χ hP j x hi

include hN

/-- the reflection product `c_K` acts on the span of a component as in the component -/
theorem q_em (j : Fin r) (x : P j →₀ ℝ) : ρ cs (χ.prod false) (em (P j) x) = em (P j) (ρ (pcs cs (P j)) ((pchi χ (P j)).prod false) x) := by
  classical
  ext i
  rw [F59.OppAux.prod_coeff]
  by_cases hi : i ∈ P j
  · rw [show em (P j) x i = x ⟨i, hi⟩ from em_at x ⟨i, hi⟩, show ∀ y, em (P j) y i = y ⟨i, hi⟩ from fun y => em_at y ⟨i, hi⟩, F59.OppAux.prod_coeff, ← em_form, em_simple]
    rfl
  · rw [em_off x hi, em_off _ hi]
    by_cases hiN : i ∈ N
    · rw [hN i hiN]; simp
    · obtain ⟨k, hk⟩ := (hP.cover i).1 hiN
      rw [hP.orth_simple (fun h : k = j => hi (h ▸ hk)) hk]; simp

/-- **`t(c_K x) = -t(x)`** -/
theorem tt_q (j : Fin r) (x : P j →₀ ℝ) : tt χ (P j) (ρ (pcs cs (P j)) ((pchi χ (P j)).prod false) x) = -tt χ (P j) x := by
  classical
  rw [eq_neg_iff_add_eq_zero, ← tt_add]
  refine F59.BaseApi.eq_of_form_simpleRoot cs fun l => ?_
  rw [map_zero]
  by_cases hl : l ∉ N
  · exact tt_orth χ hP j _ hl
  · have hl := not_not.1 hl
    unfold tt
    rw [map_sub, lam_at, em_off _ (hP.off hl), lam_add, lam_q]
    rw [zero_mul, zero_div, zero_sub, neg_eq_zero]
    refine form_zero fun a b ha hb => ?_
    have hal : a = l := by
      by_contra h
      exact ha (by simp [simpleRoot, Finsupp.single_apply, Ne.symm h])
    subst hal
    have hbP : b ∈ P j := by by_contra h; exact hb (em_off _ h)
    have hcol : χ.colour b = true := by
      by_contra hc
      apply hb
      rw [show ∀ y, em (P j) y b = y ⟨b, hbP⟩ from fun y => em_at y ⟨b, hbP⟩, Finsupp.add_apply, Finsupp.neg_apply, F59.OppAux.prod_coeff,
        if_neg (show ¬ (pchi χ (P j)).colour ⟨b, hbP⟩ = true from hc)]
      ring
    exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (fun h => hP.off hl (h ▸ hbP)) ((hN _ hl).trans hcol.symm)

omit hN in
omit [DecidableEq B] in
/-- each element of `W_(I-N)` acts on the span of each component as an element of the component group -/
theorem split_ex {v : W} (hv : v ∈ F16.parabolic cs {i | i ∉ N}) : ∃ u : ∀ j, F13.parabolic cs (P j), ∀ j x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x) := by
  have key : ∀ j, ∃ u : F13.parabolic cs (P j), ∀ x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) u x) := by
    intro j
    induction hv using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨i, hi, rfl⟩ := hs
      obtain ⟨k, hk⟩ := (hP.cover i).1 hi
      by_cases hkj : k = j
      · subst hkj
        exact ⟨(pcs cs (P k)).simple ⟨i, hk⟩, fun x => rep_simple ⟨i, hk⟩ x⟩
      · refine ⟨1, fun x => ?_⟩
        rw [F16.Glue.geometricRepresentation_simple_apply, hP.orth_simple hkj hk]; simp
    | one => exact ⟨1, fun x => by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨u', hu'⟩ := hb
      exact ⟨u * u', fun x => by rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hu', hu]⟩
    | inv a _ ha =>
      obtain ⟨u, hu⟩ := ha
      refine ⟨u⁻¹, fun x => ?_⟩
      have h := hu (ρ (pcs cs (P j)) u⁻¹ x)
      rw [rep_inv'] at h
      rw [← h, rep_inv]
  choose u hu using key
  exact ⟨u, hu⟩

omit hN in
omit [DecidableEq B] in
/-- elements of the component groups are the parts of one element of `W_(I-N)` -/
theorem glue_ex (u : ∀ j, F13.parabolic cs (P j)) : ∃ v ∈ F16.parabolic cs {i | i ∉ N}, ∀ j x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x) := by
  classical
  have key : ∀ S : Finset (Fin r), ∃ v ∈ F16.parabolic cs {i | i ∉ N}, (∀ j ∈ S, ∀ x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x)) ∧
      ∀ j ∉ S, ∀ x, ρ cs v (em (P j) x) = em (P j) x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, by simp⟩
    | insert k S hk ih =>
      obtain ⟨v, h1, h2, h3⟩ := ih
      have hfix : ∀ j, j ≠ k → ∀ y : P j →₀ ℝ, ρ cs (u k).1 (em (P j) y) = em (P j) y := fun j hj y =>
        (F49.stab_perp cs (P k) (u k).1).2 (u k).2 _ fun i hi => hP.orth_simple hj.symm hi y
      have hsub : F16.parabolic cs (P k) ≤ F16.parabolic cs {i | i ∉ N} := Subgroup.closure_mono (Set.image_mono fun i hi => (hP.cover i).2 ⟨k, hi⟩)
      refine ⟨(u k).1 * v, mul_mem (hsub (u k).2) h1, fun j hj x => ?_, fun j hj x => ?_⟩
      · rw [map_mul, Module.End.mul_apply]
        by_cases hjk : j = k
        · subst hjk; rw [h3 j hk, rep_em]
        · rw [h2 j ((Finset.mem_insert.1 hj).resolve_left hjk), hfix j hjk]
      · rw [Finset.mem_insert, not_or] at hj
        rw [map_mul, Module.End.mul_apply, h3 j hj.2, hfix j hj.1]
  obtain ⟨v, h1, h2, -⟩ := key Finset.univ
  exact ⟨v, h1, fun j x => h2 j (Finset.mem_univ j) x⟩

end Geo

section Vertex
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

/-- **the vertex map** of the component `K`: the label `b^k` of `W_K` with the point `p` goes to the label `b^k` of `W` with the point `g0 (p + t(b))` -/
noncomputable def fv (K : Set B) (g0 : W) (v : FUSS.FussVtx K) : FUSS.FussVtx B := ⟨em K v.root, v.colour, ρ cs g0 (em K v.pt + tt χ K v.root)⟩

omit [DecidableEq B] in
theorem fv_inj (K : Set B) (g0 : W) : Function.Injective (fv χ K g0) := by
  rintro ⟨a, k, p⟩ ⟨a', k', p'⟩ h
  unfold fv at h
  injection h with h1 h2 h3
  have ha := em_inj K h1
  subst ha; subst h2
  have h4 := congrArg (ρ cs g0⁻¹) h3
  rw [rep_inv, rep_inv] at h4
  have h5 : p = p' := em_inj K (add_right_cancel h4)
  subst h5; rfl

variable {N : Finset B} (hN : ∀ i ∈ N, χ.colour i = true) {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)
include hP

omit [DecidableEq B] in
/-- the vertex map carries `w_j` to `w` -/
theorem fv_act {w g0 : W} (hw : g0⁻¹ * w * g0 ∈ F16.parabolic cs {i | i ∉ N}) {u : ∀ j, F13.parabolic cs (P j)}
    (hu : ∀ j x, ρ cs (g0⁻¹ * w * g0) (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x)) (j : Fin r) (v : FUSS.FussVtx (P j)) :
    fv χ (P j) g0 (R3EVEN.fuAct (pcs cs (P j)) (u j) v) = R3EVEN.fuAct cs w (fv χ (P j) g0 v) := by
  unfold fv R3EVEN.fuAct
  dsimp only
  congr 1
  have h1 : ρ cs (g0⁻¹ * w * g0) (em (P j) v.pt + tt χ (P j) v.root) = em (P j) (ρ (pcs cs (P j)) (u j) v.pt) + tt χ (P j) v.root := by rw [map_add, hu, fix_tt χ hP hw]
  rw [← h1, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2
  group

include hN

/-- the vertex map carries the rule `S_m` of the component to the rule `S_m` of `W` -/
theorem fv_S (m : ℕ) (g0 : W) (j : Fin r) (v : FUSS.FussVtx (P j)) : fv χ (P j) g0 (R3EVEN.fuS (pchi χ (P j)) m v) = R3EVEN.fuS χ m (fv χ (P j) g0 v) := by
  have hneg : ∀ (b : Bool) (x : P j →₀ ℝ), (∃ i, χ.colour i = b ∧ em (P j) x = -simpleRoot i) ↔ ∃ i, (pchi χ (P j)).colour i = b ∧ x = -simpleRoot i := by
    intro b x
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨k, rfl, hk⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff Subtype.val_injective x i).1 h
      exact ⟨k, hi, hk⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.1, hi, by rw [em_neg, em_simple]⟩
  have hposi : ∀ (b : Bool) (x : P j →₀ ℝ), (∃ i, χ.colour i = b ∧ em (P j) x = simpleRoot i) ↔ ∃ i, (pchi χ (P j)).colour i = b ∧ x = simpleRoot i := by
    intro b x
    have h := hneg b (-x)
    simpa only [em_neg, neg_inj] using h
  obtain ⟨x, k, p⟩ := v
  unfold R3EVEN.fuS fv
  dsimp only
  simp only [hneg, hposi]
  by_cases h1 : ∃ i, (pchi χ (P j)).colour i = false ∧ x = -simpleRoot i
  · simp only [if_pos h1, em_neg, tt_neg, map_add, map_neg, neg_add]
  · by_cases h2 : ∃ i, (pchi χ (P j)).colour i = true ∧ x = -simpleRoot i
    · simp only [if_neg h1, if_pos h2]
    · by_cases h3 : ∃ i, (pchi χ (P j)).colour i = false ∧ x = simpleRoot i
      · by_cases h4 : k < m
        · simp only [if_neg h1, if_neg h2, if_pos h3, if_pos h4]
        · simp only [if_neg h1, if_neg h2, if_pos h3, if_neg h4, em_neg, tt_neg, map_add, map_neg, neg_add]
      · simp only [if_neg h1, if_neg h2, if_neg h3, em_neg, tt_q χ hN hP, q_em χ hN hP, map_add, map_neg, neg_add]

end Vertex

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18 P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] setFin

section Faces
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

open Classical in
/-- the labels `-α_j`, `j ∈ N` (they have the one colour `1`) -/
noncomputable def negL (N : Finset B) : Finset ((B →₀ ℝ) × ℕ) := N.image fun j => (-simpleRoot j, 1)

omit [Fintype B] in
theorem mem_negL {N : Finset B} {a : (B →₀ ℝ) × ℕ} : a ∈ negL N ↔ ∃ j ∈ N, (-simpleRoot j, 1) = a := by
  classical
  unfold negL; exact Finset.mem_image

/-- the vertex of the label `a` on the sheet `g` -/
noncomputable def vx (g : W) (a : (B →₀ ℝ) × ℕ) : FUSS.FussVtx B := ⟨a.1, a.2, ρ cs g (TWU.lamV χ a.1)⟩

omit [Fintype B] [Finite W] in
theorem mem_pf {f : Finset ((B →₀ ℝ) × ℕ)} {g : W} {v : FUSS.FussVtx B} : v ∈ pf χ f g ↔ ∃ a ∈ f, vx χ g a = v := by
  classical
  unfold pf; exact Finset.mem_image

theorem mem_gam {m : ℕ} {f : Finset ((B →₀ ℝ) × ℕ)} : f ∈ gammaP χ m ↔ (∀ a ∈ f, a ∈ FUSS.labelsM cs m) ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatP χ m a b := by
  classical
  unfold gammaP
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact Iff.rfl

theorem mem_cpf {m : ℕ} {t : Finset (FUSS.FussVtx B)} : t ∈ cpfL cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ g : W, pf χ f g = t := by
  classical
  unfold cpfL
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  exact ⟨fun ⟨f, g, hf, h⟩ => ⟨f, hf, g, h⟩, fun ⟨f, hf, g, h⟩ => ⟨f, g, hf, h⟩⟩

theorem mem_Y {m : ℕ} {A : Set (B →₀ ℝ)} {t : Finset (FUSS.FussVtx B)} : t ∈ R3EVEN.cpfmY cs χ m A ↔ (∃ f ∈ gammaP χ m, ∃ g : W, pf χ f g = t) ∧ ∀ v ∈ t, v.pt ∈ R3EVEN.flat M A := by
  classical
  unfold R3EVEN.cpfmY
  rw [Finset.mem_filter, mem_cpf]

theorem Y_cx (m : ℕ) (A : Set (B →₀ ℝ)) : IsComplex (R3EVEN.cpfmY cs χ m A) := by
  classical
  refine ⟨(mem_Y χ).2 ⟨⟨∅, (mem_gam χ).2 ⟨by simp, by simp⟩, 1, by unfold pf; simp⟩, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨⟨f, hf, g, rfl⟩, h2⟩ := (mem_Y χ).1 hs
  refine (mem_Y χ).2 ⟨⟨f.filter fun a => vx χ g a ∈ t, ?_, g, ?_⟩, fun v hv => h2 v (hts hv)⟩
  · exact FUSSGLUE.gamma_sub hf (Finset.filter_subset _ _)
  · ext v
    rw [mem_pf]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (Finset.mem_filter.1 ha).2
    · intro hv
      obtain ⟨a, ha, rfl⟩ := (mem_pf χ).1 (hts hv)
      exact ⟨a, Finset.mem_filter.2 ⟨ha, hv⟩, rfl⟩

/-- the vertices of the complex over `Y` -/
theorem mem_vert {m : ℕ} {A : Set (B →₀ ℝ)} {v : FUSS.FussVtx B} : v ∈ verts (R3EVEN.cpfmY cs χ m A) ↔
    (v.root, v.colour) ∈ FUSS.labelsM cs m ∧ (∃ g : W, v.pt = ρ cs g (TWU.lamV χ v.root)) ∧ v.pt ∈ R3EVEN.flat M A := by
  classical
  rw [F18.JoinApi.mem_verts_iff, mem_Y]
  constructor
  · rintro ⟨⟨f, hf, g, h⟩, h2⟩
    obtain ⟨a, ha, rfl⟩ := (mem_pf χ).1 (h ▸ Finset.mem_singleton_self v)
    exact ⟨((mem_gam χ).1 hf).1 a ha, ⟨g, rfl⟩, h2 _ (Finset.mem_singleton_self _)⟩
  · rintro ⟨h1, ⟨g, h2⟩, h3⟩
    refine ⟨⟨{(v.root, v.colour)}, (mem_gam χ).2 ⟨fun a ha => by rw [Finset.mem_singleton.1 ha]; exact h1, fun a ha b hb hn => ?_⟩, g, ?_⟩, fun u hu => by rw [Finset.mem_singleton.1 hu]; exact h3⟩
    · exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hn
    · ext u
      rw [mem_pf, Finset.mem_singleton]
      have hv : vx χ g (v.root, v.colour) = v := by unfold vx; dsimp only; rw [← h2]
      constructor
      · rintro ⟨a, ha, rfl⟩; rw [Finset.mem_singleton.1 ha, hv]
      · rintro rfl; exact ⟨_, Finset.mem_singleton_self _, hv⟩

/-- the rule `S_m` after `w` -/
noncomputable abbrev SW (m : ℕ) (w : W) (v : FUSS.FussVtx B) : FUSS.FussVtx B := R3EVEN.fuS χ m (R3EVEN.fuAct cs w v)

omit [Finite W] in
theorem S_neg (m : ℕ) {v : FUSS.FussVtx B} {j : B} (hj : χ.colour j = true) (hv : v.root = -simpleRoot j) : R3EVEN.fuS χ m v = v := by
  classical
  unfold R3EVEN.fuS
  rw [if_neg, if_pos ⟨j, hj, hv⟩]
  rintro ⟨i, hi, h⟩
  have : i = j := F59.OppAux.simpleRoot_inj (neg_inj.1 (h.symm.trans hv))
  subst this
  rw [hj] at hi; cases hi

theorem negL_gam {m : ℕ} (hm : 1 ≤ m) (hirr : IsIrreducible M) (N : Finset B) : negL N ∈ gammaP χ m := by
  classical
  have hl : ∀ j, (-simpleRoot j, 1) ∈ FUSS.labelsM cs m := fun j => (HXP1L43AAux.label_iff cs m _).2 ⟨(F16.mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩), ⟨le_rfl, hm⟩, Or.inr rfl⟩
  refine (mem_gam χ).2 ⟨fun a ha => ?_, fun a ha b hb hn => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_negL.1 ha; exact hl j
  · obtain ⟨j, -, rfl⟩ := mem_negL.1 ha
    obtain ⟨k, -, rfl⟩ := mem_negL.1 hb
    refine (compat_neg hirr χ hm j (hl k) hn.symm).2 ?_
    have : k ≠ j := fun h => hn (by rw [h])
    simp [simpleRoot, Finsupp.single_apply, this]

end Faces

section Flat
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

/-- the roots of `W_K` that `g0` carries into `A` -/
def partA (cs : CoxeterSystem M W) (K : Set B) (g0 : W) (A : Set (B →₀ ℝ)) : Set (K →₀ ℝ) := {a | ρ cs g0 (em K a) ∈ A}

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem form_sum {x y : B →₀ ℝ} (h : ∀ i, x i ≠ 0 → φ M (simpleRoot i) y = 0) : φ M x y = 0 := by
  have hx : x = x.sum fun i a => a • (simpleRoot i : B →₀ ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    exact Finsupp.sum_congr fun i _ => by simp [simpleRoot]
  rw [F16.Glue.geometricForm_comm, hx, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, F16.Glue.geometricForm_comm, h i (Finsupp.mem_support_iff.1 hi), smul_zero]

/-- an element that fixes `λ(-α_j)`, `j ∈ N`, is in `W_(I-N)` -/
theorem fixN {N : Finset B} (v : W) : (∀ j ∈ N, ρ cs v (TWU.lamV χ (-simpleRoot j)) = TWU.lamV χ (-simpleRoot j)) ↔ v ∈ F16.parabolic cs {i | i ∉ N} := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hN : {i | i ∉ N} = ((N : Set B))ᶜ := by ext i; simp
  have hω' : ∀ i j, φ M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  have hw : ∀ j, TWU.lamV χ (-simpleRoot j) = (-(TWU.epsCol χ j / 2)) • ω j := by
    intro j
    refine F59.BaseApi.eq_of_form_simpleRoot cs fun i => ?_
    rw [lam_at, map_smul, hω']
    by_cases h : i = j
    · subst h; simp [simpleRoot]; ring
    · simp [simpleRoot, Finsupp.single_apply, h, Ne.symm h]
  have he : ∀ j, -(TWU.epsCol χ j / 2) ≠ 0 := by intro j; unfold TWU.epsCol; split <;> norm_num
  rw [hN]
  refine Iff.trans ?_ (F9.Glue.fixer_fundamentalWeights cs hω (N : Set B) v)
  constructor
  · intro h j hj
    have h1 := h j hj
    rw [hw, map_smul] at h1
    exact smul_right_injective _ (he j) h1
  · intro h j hj
    rw [hw, map_smul]
    exact congrArg _ (h j hj)

omit [DecidableEq B] in
/-- the pairing of `λ(-α_n)` with a vector is a multiple of the coordinate at `n` -/
theorem lam_coord (x : B →₀ ℝ) (n : B) (h : φ M x (TWU.lamV χ (-simpleRoot n)) = 0) : x n = 0 := by
  classical
  have h1 : φ M x (TWU.lamV χ (-simpleRoot n)) = x n * (-(TWU.epsCol χ n / 2)) := by
    have hx : x = x.sum fun i a => a • (simpleRoot i : B →₀ ℝ) := by
      conv_lhs => rw [← Finsupp.sum_single x]
      exact Finsupp.sum_congr fun i _ => by simp [simpleRoot]
    have h2 : φ M (TWU.lamV χ (-simpleRoot n)) x = ∑ i ∈ x.support, x i * φ M (simpleRoot i) (TWU.lamV χ (-simpleRoot n)) := by
      conv_lhs => rw [hx, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, F16.Glue.geometricForm_comm, smul_eq_mul]
    rw [F16.Glue.geometricForm_comm, h2]
    by_cases hn : n ∈ x.support
    · rw [Finset.sum_eq_single n]
      · rw [lam_at]; simp [simpleRoot]; ring
      · intro i _ hi; rw [lam_at]; simp [simpleRoot, Finsupp.single_apply, Ne.symm hi]
      · exact fun h => absurd hn h
    · rw [Finsupp.notMem_support_iff.1 hn, zero_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have : n ≠ i := fun h => hn (h ▸ hi)
      rw [lam_at]; simp [simpleRoot, Finsupp.single_apply, this]
  rw [h1] at h
  refine (mul_eq_zero.1 h).resolve_right ?_
  unfold TWU.epsCol; split <;> norm_num

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P) {A : Set (B →₀ ℝ)} (hA : A ⊆ roots cs) {g0 : W}
  (hz : ∀ n ∈ N, ρ cs g0 (TWU.lamV χ (-simpleRoot n)) ∈ R3EVEN.flat M A)

include hP hA hz

omit [DecidableEq B] in
/-- each root of `A` is `g0 a` for a root `a` of one component -/
theorem root_in {x : B →₀ ℝ} (hx : x ∈ A) : ∃ k, ∃ a ∈ roots (pcs cs (P k)), ρ cs g0 (em (P k) a) = x := by
  have h1 : ρ cs g0⁻¹ x ∈ roots cs := F9.Glue.geometricRepresentation_mem_roots cs _ (hA hx)
  have h2 : ∀ i ∈ N, (ρ cs g0⁻¹ x) i = 0 := by
    intro n hn
    refine lam_coord χ _ n ?_
    have h3 : φ M x (ρ cs g0 (TWU.lamV χ (-simpleRoot n))) = 0 := hz n hn x hx
    have h4 := F9.Glue.geometricForm_geometricRepresentation cs g0 (ρ cs g0⁻¹ x) (TWU.lamV χ (-simpleRoot n))
    refine h4.symm.trans ?_
    refine Eq.trans ?_ h3
    exact congrArg (fun y => φ M y (ρ cs g0 (TWU.lamV χ (-simpleRoot n)))) (rep_inv' cs g0 x)
  obtain ⟨k, hk⟩ := hP.one_comp h1 h2
  obtain ⟨a, ha, he⟩ := root_descend (cs := cs) (P k) h1 hk
  exact ⟨k, a, ha, by rw [he, rep_inv']⟩

omit [DecidableEq B] in
/-- **the points**: `g0 (Σ_j p_j + t)` is in `Y`, `t` orthogonal to the roots outside `N`, if and only if each `p_j` is in `Y_j` -/
theorem pts_iff (p : ∀ j, P j →₀ ℝ) {t : B →₀ ℝ} (ht : ∀ i, i ∉ N → φ M (simpleRoot i) t = 0) :
    ρ cs g0 ((∑ j, em (P j) (p j)) + t) ∈ R3EVEN.flat M A ↔ ∀ j, p j ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A) := by
  classical
  have hform : ∀ k (a : P k →₀ ℝ), φ M (ρ cs g0 (em (P k) a)) (ρ cs g0 ((∑ j, em (P j) (p j)) + t)) = φ (F13.restrictMatrix M (P k)) a (p k) := by
    intro k a
    refine (F9.Glue.geometricForm_geometricRepresentation cs g0 _ _).trans ?_
    change φ M (em (P k) a) ((∑ j, em (P j) (p j)) + t) = _
    have h0 : φ M (em (P k) a) t = 0 := form_sum fun i hi => ht i ((hP.cover i).2 ⟨k, by by_contra h; exact hi (em_off a h)⟩)
    rw [map_add, h0, add_zero, map_sum, Finset.sum_eq_single k, em_form]
    · exact fun j _ hj => hP.orth hj.symm a (p j)
    · exact fun h => absurd (Finset.mem_univ k) h
  constructor
  · intro h j a ha
    rw [← hform]; exact h _ ha
  · intro h x hx
    obtain ⟨k, a, -, rfl⟩ := root_in χ hP hA hz hx
    exact (hform k a).trans (h k a hx)

omit [DecidableEq B] in
theorem pt_iff (j : Fin r) (p : P j →₀ ℝ) {t : B →₀ ℝ} (ht : ∀ i, i ∉ N → φ M (simpleRoot i) t = 0) :
    ρ cs g0 (em (P j) p + t) ∈ R3EVEN.flat M A ↔ p ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A) := by
  classical
  let q : ∀ k, P k →₀ ℝ := Function.update (fun _ => 0) j p
  have q1 : q j = p := Function.update_self _ _ _
  have q2 : ∀ k, k ≠ j → q k = 0 := fun k hk => Function.update_of_ne hk _ _
  have h := pts_iff χ hP hA hz q ht
  have e : (∑ k, em (P k) (q k)) = em (P j) p := by
    rw [Finset.sum_eq_single j, q1]
    · intro k _ hk; rw [q2 k hk]; exact Finsupp.mapDomain_zero
    · exact fun h => absurd (Finset.mem_univ j) h
  rw [e] at h
  rw [h]
  constructor
  · intro h; have := h j; rwa [q1] at this
  · intro h k
    by_cases hk : k = j
    · subst hk; rw [q1]; exact h
    · rw [q2 k hk]; exact Submodule.zero_mem _

end Flat

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18 P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] setFin

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

variable {N : Finset B} (hN : ∀ i ∈ N, χ.colour i = true) {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)

/-- the elements that act on the spans of the components as `v` does -/
def Parts (cs : CoxeterSystem M W) {r : ℕ} (P : Fin r → Set B) (v : W) (u : ∀ j, F13.parabolic cs (P j)) : Prop :=
  ∀ j x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x)

include hP

/-- the vertex map on the vertex of the label `a` on the sheet `u j` of the component `j` -/
theorem fv_vx {v : W} (hv : v ∈ F16.parabolic cs {i | i ∉ N}) {u : ∀ j, F13.parabolic cs (P j)} (hu : Parts cs P v u) (g0 : W) (j : Fin r) (a : (P j →₀ ℝ) × ℕ) :
    fv χ (P j) g0 (vx (pchi χ (P j)) (u j) a) = vx χ (g0 * v) (lft (P j) a) := by
  unfold fv vx
  dsimp only
  have h1 : ρ cs v (em (P j) (TWU.lamV (pchi χ (P j)) a.1) + tt χ (P j) a.1) = em (P j) (ρ (pcs cs (P j)) (u j) (TWU.lamV (pchi χ (P j)) a.1)) + tt χ (P j) a.1 := by
    rw [map_add, hu, fix_tt χ hP hv]
  rw [map_mul, Module.End.mul_apply, lam_em, h1]

/-- a vertex over the sheet `u j` is read off from its image -/
theorem vx_of {v : W} (hv : v ∈ F16.parabolic cs {i | i ∉ N}) {u : ∀ j, F13.parabolic cs (P j)} (hu : Parts cs P v u) {g0 : W} {j : Fin r} {x : FUSS.FussVtx (P j)} {a : (B →₀ ℝ) × ℕ}
    (h : vx χ (g0 * v) a = fv χ (P j) g0 x) : a = lft (P j) (x.root, x.colour) ∧ x = vx (pchi χ (P j)) (u j) (x.root, x.colour) := by
  have h1 : a = lft (P j) (x.root, x.colour) := Prod.ext (congrArg FUSS.FussVtx.root h) (congrArg FUSS.FussVtx.colour h)
  refine ⟨h1, fv_inj χ (P j) g0 ?_⟩
  rw [fv_vx χ hP hv hu, ← h, h1]

theorem root_at {j : Fin r} (x : P j →₀ ℝ) {n : B} (hn : n ∈ N) : em (P j) x n = 0 := em_off x (hP.off hn)

theorem ne_neg {j : Fin r} (x : P j →₀ ℝ) {n : B} (hn : n ∈ N) : em (P j) x ≠ -simpleRoot n := by
  intro h
  have := DFunLike.congr_fun h n
  rw [root_at hP x hn] at this
  simp [simpleRoot] at this

variable (hirr : IsIrreducible M) {A : Set (B →₀ ℝ)} (hA : A ⊆ roots cs) {g0 : W} (hz : ∀ n ∈ N, ρ cs g0 (TWU.lamV χ (-simpleRoot n)) ∈ R3EVEN.flat M A) {m : ℕ} (hm : 1 ≤ m)

/-- the complex of the component `j` over `Y_j` -/
noncomputable abbrev Xj (P : Fin r → Set B) (g0 : W) (A : Set (B →₀ ℝ)) (m : ℕ) (j : Fin r) : Finset (Finset (FUSS.FussVtx (P j))) :=
  R3EVEN.cpfmY (pcs cs (P j)) (pchi χ (P j)) m (partA cs (P j) g0 A)

/-- the vertex map of the join -/
noncomputable def Psi (P : Fin r → Set B) (g0 : W) (x : Σₗ j, FUSS.FussVtx (P j)) : FUSS.FussVtx B := fv χ (P (ofLex x).1) g0 (ofLex x).2

include hirr hm in
/-- labels of the components and the labels `-α_j` make a face -/
theorem fam_gam (f : ∀ j, Finset ((P j →₀ ℝ) × ℕ)) (hf : ∀ j, f j ∈ gammaP (pchi χ (P j)) m) {F : Finset ((B →₀ ℝ) × ℕ)}
    (hF : ∀ a, a ∈ F ↔ a ∈ negL N ∨ ∃ j, ∃ b ∈ f j, lft (P j) b = a) : F ∈ gammaP χ m := by
  have hl : ∀ j, ∀ b ∈ f j, lft (P j) b ∈ FUSS.labelsM cs m := fun j b hb => by
    have := ((mem_gam _).1 (hf j)).1 b hb
    exact (lft_label ((HXP1L43AAux.label_iff _ m b).1 this).1).2 this
  have hneg := (mem_gam χ).1 (negL_gam χ hm hirr N)
  have hlab : ∀ a ∈ F, a ∈ FUSS.labelsM cs m := by
    intro a ha
    rcases (hF a).1 ha with h | ⟨j, b, hb, rfl⟩
    · exact hneg.1 a h
    · exact hl j b hb
  have hcr : ∀ a ∈ negL N, ∀ j, ∀ b ∈ f j, CompatP χ m a (lft (P j) b) := by
    intro a ha j b hb
    obtain ⟨n, hn, rfl⟩ := mem_negL.1 ha
    exact (compat_neg hirr χ hm n (hl j b hb) fun h => ne_neg hP b.1 hn (congrArg Prod.fst h)).2 (root_at hP b.1 hn)
  refine (mem_gam χ).2 ⟨hlab, fun a ha b hb hne => ?_⟩
  rcases (hF a).1 ha with h | ⟨j, x, hx, rfl⟩
  · rcases (hF b).1 hb with h' | ⟨k, y, hy, rfl⟩
    · exact hneg.2 a h b h' hne
    · exact hcr a h k y hy
  · rcases (hF b).1 hb with h' | ⟨k, y, hy, rfl⟩
    · exact compat_comm χ hm (hlab _ hb) (hlab _ ha) hne.symm (hcr b h' j x hx)
    · by_cases hjk : j = k
      · subst hjk
        have h1 := (mem_gam _).1 (hf j)
        exact (compat_par χ (P j) hm (h1.1 x hx) (h1.1 y hy) fun h => hne (by rw [h])).2 (h1.2 x hx y hy fun h => hne (by rw [h]))
      · exact compat_cross χ hP hm hjk (((mem_gam _).1 (hf j)).1 x hx) (((mem_gam _).1 (hf k)).1 y hy)

/-- the elements of `W_(I-N)` keep the points of the labels `-α_j`, `j ∈ N` -/
theorem neg_sheet {v : W} (hv : v ∈ F16.parabolic cs {i | i ∉ N}) (g0 : W) : pf χ (negL N) (g0 * v) = pf χ (negL N) g0 := by
  have hx : ∀ a ∈ negL N, vx χ (g0 * v) a = vx χ g0 a := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_negL.1 ha
    unfold vx
    dsimp only
    rw [map_mul, Module.End.mul_apply, (fixN χ v).2 hv n hn]
  ext x
  rw [mem_pf, mem_pf]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, (hx a ha).symm.trans h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, (hx a ha).trans h⟩⟩

/-- if the points of the labels `-α_j`, `j ∈ N`, on the sheets `g` and `g0` agree, then `g = g0 v` with `v` in `W_(I-N)` -/
theorem sheet_of {f : Finset ((B →₀ ℝ) × ℕ)} {g : W} (h : pf χ (negL N) g0 ⊆ pf χ f g) : g0⁻¹ * g ∈ F16.parabolic cs {i | i ∉ N} ∧ negL N ⊆ f := by
  have key : ∀ n ∈ N, (-simpleRoot n, 1) ∈ f ∧ ρ cs g (TWU.lamV χ (-simpleRoot n)) = ρ cs g0 (TWU.lamV χ (-simpleRoot n)) := by
    intro n hn
    obtain ⟨a, ha, he⟩ := (mem_pf χ).1 (h ((mem_pf χ).2 ⟨_, mem_negL.2 ⟨n, hn, rfl⟩, rfl⟩))
    have h1 : a = (-simpleRoot n, 1) := Prod.ext (congrArg FUSS.FussVtx.root he) (congrArg FUSS.FussVtx.colour he)
    subst h1
    exact ⟨ha, congrArg FUSS.FussVtx.pt he⟩
  refine ⟨(fixN χ _).1 fun n hn => ?_, fun a ha => ?_⟩
  · rw [map_mul, Module.End.mul_apply, (key n hn).2, rep_inv]
  · obtain ⟨n, hn, rfl⟩ := mem_negL.1 ha; exact (key n hn).1

include hA hz in
theorem pt_vx {j : Fin r} (x : FUSS.FussVtx (P j)) : (fv χ (P j) g0 x).pt ∈ R3EVEN.flat M A ↔ x.pt ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A) :=
  pt_iff χ hP hA hz j x.pt fun _ hi => tt_orth χ hP j x.root hi

include hirr hA hz hm in
/-- **the faces**: a set of vertices of the join is a face if and only if its image is a face of the link -/
theorem face_iff {s : Finset (Σₗ j, FUSS.FussVtx (P j))} (hs : ∀ x ∈ s, (ofLex x).2 ∈ verts (Xj χ P g0 A m (ofLex x).1)) :
    s ∈ joinF (Xj χ P g0 A m) ↔ s.image (Psi χ P g0) ∈ link (R3EVEN.cpfmY cs χ m A) (pf χ (negL N) g0) := by
  classical
  have hdis : Disjoint (s.image (Psi χ P g0)) (pf χ (negL N) g0) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨a, ha, he⟩ := (mem_pf χ).1 h2
    obtain ⟨n, hn, rfl⟩ := mem_negL.1 ha
    exact ne_neg hP (ofLex x).2.root hn (congrArg FUSS.FussVtx.root he).symm
  have hzY : ∀ v ∈ pf χ (negL N) g0, v.pt ∈ R3EVEN.flat M A := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := (mem_pf χ).1 hv
    obtain ⟨n, hn, rfl⟩ := mem_negL.1 ha
    exact hz n hn
  rw [F45.Fibre.mem_joinF_iff_fib, CMDOWN.mem_link]
  constructor
  · intro h
    choose f hf g hg using fun j => ((mem_Y _).1 (h j)).1
    obtain ⟨v, hv, hu⟩ := glue_ex (cs := cs) hP g
    let F0 : Finset ((B →₀ ℝ) × ℕ) := Finset.univ.biUnion fun j => (f j).image (lft (P j))
    have hF0 : ∀ a, a ∈ F0 ↔ ∃ j, ∃ b ∈ f j, lft (P j) b = a := by
      intro a; simp only [F0, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    have hF := fam_gam χ hP hirr hm f hf (F := negL N ∪ F0) fun a => by rw [Finset.mem_union, hF0]
    have him : s.image (Psi χ P g0) = pf χ F0 (g0 * v) := by
      ext y
      rw [Finset.mem_image, mem_pf]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, x, rfl⟩ := F45.Fibre.exists_eq_toLex x
        have hx' : x ∈ F45.Fibre.fib j s := F45.Fibre.mem_fib.2 hx
        rw [← hg j] at hx'
        obtain ⟨b, hb, rfl⟩ := (mem_pf _).1 hx'
        exact ⟨lft (P j) b, (hF0 _).2 ⟨j, b, hb, rfl⟩, (fv_vx χ hP hv hu g0 j b).symm⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨j, b, hb, rfl⟩ := (hF0 a).1 ha
        refine ⟨toLex ⟨j, vx (pchi χ (P j)) (g j) b⟩, F45.Fibre.mem_fib.1 ?_, fv_vx χ hP hv hu g0 j b⟩
        rw [← hg j]; exact (mem_pf _).2 ⟨b, hb, rfl⟩
    have hun : s.image (Psi χ P g0) ∪ pf χ (negL N) g0 ∈ R3EVEN.cpfmY cs χ m A := by
      refine (mem_Y χ).2 ⟨⟨negL N ∪ F0, hF, g0 * v, ?_⟩, fun y hy => ?_⟩
      · rw [him, ← neg_sheet χ hP hv g0]
        ext y
        simp only [mem_pf, Finset.mem_union, or_and_right, exists_or]
        exact or_comm
      · rcases Finset.mem_union.1 hy with hy | hy
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact (pt_vx χ hP hA hz _).2 ((mem_vert _).1 (hs x hx)).2.2
        · exact hzY y hy
    exact ⟨(Y_cx χ m A).2 _ hun _ Finset.subset_union_left, hdis, hun⟩
  · rintro ⟨-, -, h⟩ j
    obtain ⟨⟨F, hF, g, hg⟩, -⟩ := (mem_Y χ).1 h
    have hsub : pf χ (negL N) g0 ⊆ pf χ F g := fun y hy => hg ▸ Finset.mem_union.2 (Or.inr hy)
    obtain ⟨hv, -⟩ := sheet_of χ hP hsub
    obtain ⟨u, hu⟩ := split_ex (cs := cs) hP hv
    have hx : ∀ x ∈ F45.Fibre.fib j s, lft (P j) (x.root, x.colour) ∈ F ∧ x = vx (pchi χ (P j)) (u j) (x.root, x.colour) := by
      intro x hx
      have h1 : fv χ (P j) g0 x ∈ pf χ F g := by
        rw [hg]
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, F45.Fibre.mem_fib.1 hx, rfl⟩)
      obtain ⟨a, ha, he⟩ := (mem_pf χ).1 h1
      have he' : vx χ (g0 * (g0⁻¹ * g)) a = fv χ (P j) g0 x := by rw [mul_inv_cancel_left]; exact he
      obtain ⟨h2, h3⟩ := vx_of χ hP hv hu he'
      exact ⟨h2 ▸ ha, h3⟩
    have hv' : ∀ x ∈ F45.Fibre.fib j s, x ∈ verts (Xj χ P g0 A m j) := fun x hx => hs (toLex ⟨j, x⟩) (F45.Fibre.mem_fib.1 hx)
    refine (mem_Y _).2 ⟨⟨(F45.Fibre.fib j s).image fun x => (x.root, x.colour), ?_, u j, ?_⟩, fun x hx' => ((mem_vert _).1 (hv' x hx')).2.2⟩
    · refine (mem_gam _).2 ⟨fun a ha => ?_, fun a ha b hb hne => ?_⟩
      · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 ha
        exact ((mem_vert _).1 (hv' x hx')).1
      · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hb
        refine (compat_par χ (P j) hm ((mem_vert _).1 (hv' x hx')).1 ((mem_vert _).1 (hv' y hy')).1 hne).1 ?_
        exact ((mem_gam χ).1 hF).2 _ (hx x hx').1 _ (hx y hy').1 ((lft_inj (P j)).ne hne)
    · ext y
      rw [mem_pf]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 ha
        rw [← (hx x hx').2]; exact hx'
      · intro hy
        exact ⟨_, Finset.mem_image_of_mem _ hy, (hx y hy).2.symm⟩

include hirr hA hz hm in
/-- **each vertex of the link is the image of a vertex of one component** -/
theorem vert_onto {y : FUSS.FussVtx B} (hy : y ∈ verts (link (R3EVEN.cpfmY cs χ m A) (pf χ (negL N) g0))) :
    ∃ j, ∃ x ∈ verts (Xj χ P g0 A m j), fv χ (P j) g0 x = y := by
  classical
  rw [F18.JoinApi.mem_verts_iff, CMDOWN.mem_link] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  obtain ⟨⟨F, hF, g, hg⟩, hpt⟩ := (mem_Y χ).1 h3
  obtain ⟨hv, hNF⟩ := sheet_of χ hP (g0 := g0) (f := F) (g := g) (by rw [hg]; exact Finset.subset_union_right)
  obtain ⟨u, hu⟩ := split_ex (cs := cs) hP hv
  obtain ⟨a, ha, he⟩ := (mem_pf χ).1 (show y ∈ pf χ F g by rw [hg]; exact Finset.mem_union_left _ (Finset.mem_singleton_self y))
  have hlab := ((mem_gam χ).1 hF).1 a ha
  have hzero : ∀ n ∈ N, a.1 n = 0 := by
    intro n hn
    have hnF : (-simpleRoot n, 1) ∈ F := hNF (mem_negL.2 ⟨n, hn, rfl⟩)
    have hne : a ≠ (-simpleRoot n, 1) := by
      rintro rfl
      have hd : y ∉ pf χ (negL N) g0 := Finset.disjoint_left.1 h2 (Finset.mem_singleton_self y)
      apply hd
      rw [← neg_sheet χ hP hv g0, mul_inv_cancel_left]
      exact (mem_pf χ).2 ⟨_, mem_negL.2 ⟨n, hn, rfl⟩, he⟩
    exact (compat_neg hirr χ hm n hlab hne).1 (((mem_gam χ).1 hF).2 _ hnF _ ha hne.symm)
  obtain ⟨j, b, hb, hbe⟩ := hP.apos_comp ((HXP1L43AAux.label_iff cs m a).1 hlab).1 hzero
  have hla : lft (P j) (b, a.2) = a := Prod.ext hbe rfl
  have hxy : fv χ (P j) g0 (vx (pchi χ (P j)) (u j) (b, a.2)) = y := by
    rw [fv_vx χ hP hv hu, hla, mul_inv_cancel_left, he]
  refine ⟨j, vx (pchi χ (P j)) (u j) (b, a.2), (mem_vert _).2 ⟨?_, ⟨u j, rfl⟩, ?_⟩, hxy⟩
  · exact (lft_label (cs := cs) (a := (b, a.2)) hb).1 (hla ▸ hlab)
  · rw [← pt_vx χ hP hA hz, hxy]
    exact hpt y (Finset.mem_union_left _ (Finset.mem_singleton_self y))

end Main

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18 P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] setFin

section Small
variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem iso_card {X : Finset (Finset V)} {X' : Finset (Finset V')} (h : SimpIso X X') {s : Finset V} (hs : s ∈ X) : ∃ t ∈ X', t.card = s.card := by
  obtain ⟨e, h1, h2, h3⟩ := h
  have hm : (s.subtype (· ∈ verts X)).map (Function.Embedding.subtype (· ∈ verts X)) = s := by
    rw [Finset.subtype_map]; exact Finset.filter_true_of_mem (h1 s hs)
  refine ⟨_, (h3 (s.subtype (· ∈ verts X))).1 (by rw [hm]; exact hs), ?_⟩
  rw [Finset.card_map, Finset.card_map]
  conv_rhs => rw [← hm]
  rw [Finset.card_map]

/-- isomorphic complexes have the same dimension -/
theorem iso_dim {X : Finset (Finset V)} {X' : Finset (Finset V')} (hX : IsComplex X) (hX' : IsComplex X') (h : SimpIso X X') : dim X = dim X' := by
  have key : ∀ {U U' : Type} [LinearOrder U] [LinearOrder U'] {Z : Finset (Finset U)} {Z' : Finset (Finset U')}, IsComplex Z → SimpIso Z Z' → dim Z ≤ dim Z' := by
    intro U U' _ _ Z Z' hZ hi
    obtain ⟨s, hs, he⟩ := CMDOWN.exists_top hZ
    obtain ⟨t, ht, hc⟩ := iso_card hi (F31.CplxGlue.mem_facets.1 hs).1
    have := F31.CplxGlue.card_le_dim ht
    rw [hc] at this
    linarith
  exact le_antisymm (key hX h) (key hX' (F18.JoinApi.simpIso_symm_aux h))

end Small

section Atoms
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

variable {A : Set (B →₀ ℝ)} {w : W} {m : ℕ}

omit [DecidableEq B] in
theorem mem_KS {s : Finset (AtomOf (FUSS.FussVtx B))} : s ∈ FUSSGLUE.KS χ A w m ↔ (∀ a ∈ s, a.val ∈ atoms (R3EVEN.cpfmY cs χ m A) (SW χ m w)) ∧ s.biUnion AtomOf.val ∈ R3EVEN.cpfmY cs χ m A := by
  refine F16.OrbitApi.mem_orbitC_iff.trans (and_congr_left fun _ => ⟨fun h a ha => ?_, fun h a ha => ?_⟩)
  · obtain ⟨b, hb, he⟩ := Finset.mem_map.1 (h ha)
    rw [← he]; exact hb
  · exact Finset.mem_map.2 ⟨a.val, h a ha, rfl⟩

omit [DecidableEq B] in
theorem K_cx (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) : IsComplex (FUSSGLUE.KS χ A w m) := F16.orbitC_isComplex _ _ (Y_cx χ m A)

omit [DecidableEq B] in
/-- `S_m w` maps the union of the atoms of a simplex to itself -/
theorem T_maps {s : Finset (AtomOf (FUSS.FussVtx B))} (hs : s ∈ FUSSGLUE.KS χ A w m) {a : AtomOf (FUSS.FussVtx B)} (ha : a ∈ s) {v : FUSS.FussVtx B} (hv : v ∈ a.val) : SW χ m w v ∈ a.val := by
  have h := (F16.OrbitApi.mem_atoms_iff.1 (((mem_KS χ).1 hs).1 a ha)).2.2.1
  have h' := Finset.mem_image_of_mem (SW χ m w) hv
  rw [h] at h'; exact h'

variable {N : Finset B} (hN : ∀ i ∈ N, χ.colour i = true) {g0 : W} {s0 : Finset (AtomOf (FUSS.FussVtx B))} (hs0 : s0 ∈ FUSSGLUE.KS χ A w m) (hu0 : s0.biUnion AtomOf.val = pf χ (negL N) g0)

include hs0 hu0

omit [DecidableEq B] in
theorem face_pts : ∀ n ∈ N, ρ cs g0 (TWU.lamV χ (-simpleRoot n)) ∈ R3EVEN.flat M A := by
  intro n hn
  have h := ((mem_Y χ).1 ((mem_KS χ).1 hs0).2).2 (vx χ g0 (-simpleRoot n, 1)) (by rw [hu0]; exact (mem_pf χ).2 ⟨_, mem_negL.2 ⟨n, hn, rfl⟩, rfl⟩)
  exact h

include hN

/-- **the first part of Theorem N (a)**: `g0⁻¹ w g0` is in `W_(I-N)` -/
theorem face_par : g0⁻¹ * w * g0 ∈ F16.parabolic cs {i | i ∉ N} := by
  refine (fixN χ _).1 fun n hn => ?_
  have h1 : vx χ g0 (-simpleRoot n, 1) ∈ s0.biUnion AtomOf.val := by rw [hu0]; exact (mem_pf χ).2 ⟨_, mem_negL.2 ⟨n, hn, rfl⟩, rfl⟩
  obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.1 h1
  have h2 : SW χ m w (vx χ g0 (-simpleRoot n, 1)) ∈ pf χ (negL N) g0 := by rw [← hu0]; exact Finset.mem_biUnion.2 ⟨a, ha, T_maps χ hs0 ha hv⟩
  have h3 : SW χ m w (vx χ g0 (-simpleRoot n, 1)) = R3EVEN.fuAct cs w (vx χ g0 (-simpleRoot n, 1)) := S_neg χ m (hN n hn) rfl
  rw [h3] at h2
  obtain ⟨b, hb, he⟩ := (mem_pf χ).1 h2
  have h4 : b.1 = -simpleRoot n := congrArg FUSS.FussVtx.root he
  have h5 : ρ cs g0 (TWU.lamV χ b.1) = ρ cs w (ρ cs g0 (TWU.lamV χ (-simpleRoot n))) := congrArg FUSS.FussVtx.pt he
  rw [h4] at h5
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← h5, rep_inv]

/-- the simplex of the labels `-α_j`, `j ∈ N`, is the same at all levels -/
theorem face_level (hirr : IsIrreducible M) {m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') : s0 ∈ FUSSGLUE.KS χ A w m' := by
  classical
  have hz := face_pts χ hs0 hu0
  have hY : ∀ l, 1 ≤ l → pf χ (negL N) g0 ∈ R3EVEN.cpfmY cs χ l A := fun l hl => (mem_Y χ).2 ⟨⟨_, negL_gam χ hl hirr N, g0, rfl⟩, fun v hv => by
    obtain ⟨a, ha, rfl⟩ := (mem_pf χ).1 hv
    obtain ⟨n, hn, rfl⟩ := mem_negL.1 ha
    exact hz n hn⟩
  have hT : ∀ t ⊆ pf χ (negL N) g0, t.image (SW χ m' w) = t.image (SW χ m w) := by
    intro t ht
    refine Finset.image_congr fun v hv => ?_
    obtain ⟨a, ha, he⟩ := (mem_pf χ).1 (ht hv)
    obtain ⟨n, hn, rfl⟩ := mem_negL.1 ha
    subst he
    exact (S_neg χ m' (hN n hn) rfl).trans (S_neg χ m (hN n hn) rfl).symm
  refine (mem_KS χ).2 ⟨fun a ha => ?_, by rw [hu0]; exact hY m' hm'⟩
  have hsub : a.val ⊆ pf χ (negL N) g0 := by rw [← hu0]; exact Finset.subset_biUnion_of_mem _ ha
  obtain ⟨-, h2, h3, h4⟩ := F16.OrbitApi.mem_atoms_iff.1 (((mem_KS χ).1 hs0).1 a ha)
  refine F16.OrbitApi.mem_atoms_iff.2 ⟨(Y_cx χ m' A).2 _ (hY m' hm') _ hsub, h2, (hT _ hsub).trans h3, fun t _ hta hne hst => ?_⟩
  exact h4 t ((Y_cx χ m A).2 _ (hY m hm) _ (hta.trans hsub)) hta hne ((hT t (hta.trans hsub)).symm.trans hst)

end Atoms

section Iso
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "φ" => F16.CoxeterMatrix.geometricForm

variable {N : Finset B} (hN : ∀ i ∈ N, χ.colour i = true) {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)
  {A : Set (B →₀ ℝ)} (hA : A ⊆ roots cs) {w g0 : W} (hz : ∀ n ∈ N, ρ cs g0 (TWU.lamV χ (-simpleRoot n)) ∈ R3EVEN.flat M A)
  (hw : g0⁻¹ * w * g0 ∈ F16.parabolic cs {i | i ∉ N}) {u : ∀ j, F13.parabolic cs (P j)} (hu : Parts cs P (g0⁻¹ * w * g0) u)

omit [DecidableEq B] in
theorem partA_roots {K : Set B} {g0 : W} {A : Set (B →₀ ℝ)} (hA : A ⊆ roots cs) : partA cs K g0 A ⊆ roots (pcs cs K) := by
  intro a ha
  have h1 : em K a ∈ roots cs := by
    have h : ρ cs g0⁻¹ (ρ cs g0 (em K a)) ∈ roots cs := F9.Glue.geometricRepresentation_mem_roots cs g0⁻¹ (hA ha)
    rwa [rep_inv] at h
  obtain ⟨x, hx, he⟩ := root_descend (cs := cs) K h1 fun i hi => em_off a hi
  rwa [← em_inj K he]

include hP hA hz

omit [DecidableEq B] in
theorem pt0_iff (j : Fin r) (p : P j →₀ ℝ) : ρ cs g0 (em (P j) p) ∈ R3EVEN.flat M A ↔ p ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A) := by
  have h := pt_iff χ hP hA hz j p (t := 0) fun _ _ => map_zero _
  rwa [add_zero] at h

include hu

omit [DecidableEq B] in
theorem part_act (j : Fin r) (p : P j →₀ ℝ) : ρ cs g0 (em (P j) (ρ (pcs cs (P j)) (u j) p)) = ρ cs w (ρ cs g0 (em (P j) p)) := by
  rw [← hu j p, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rep_inv']

omit [DecidableEq B] in
theorem part_stab (hY : ∀ y ∈ R3EVEN.flat M A, ρ cs w y ∈ R3EVEN.flat M A) (j : Fin r) (p : P j →₀ ℝ) (hp : p ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A)) :
    ρ (pcs cs (P j)) (u j) p ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A) := by
  rw [← pt0_iff χ hP hA hz, part_act χ hP hA hz hu]
  exact hY _ ((pt0_iff χ hP hA hz j p).2 hp)

omit [DecidableEq B] in
theorem part_invol (hY : ∀ y ∈ R3EVEN.flat M A, ρ cs w (ρ cs w y) = y) (j : Fin r) (p : P j →₀ ℝ) (hp : p ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A)) :
    ρ (pcs cs (P j)) (u j) (ρ (pcs cs (P j)) (u j) p) = p := by
  have h := hY _ ((pt0_iff χ hP hA hz j p).2 hp)
  rw [← part_act χ hP hA hz hu, ← part_act χ hP hA hz hu] at h
  have h2 := congrArg (ρ cs g0⁻¹) h
  rw [rep_inv, rep_inv] at h2
  exact em_inj _ h2

include hN hw

theorem link_iso (hirr : IsIrreducible M) (hY : ∀ y ∈ R3EVEN.flat M A, ρ cs w y ∈ R3EVEN.flat M A) {m : ℕ} (hm : 1 ≤ m) {s0 : Finset (AtomOf (FUSS.FussVtx B))}
    (hs0 : s0 ∈ FUSSGLUE.KS χ A w m) (hu0 : s0.biUnion AtomOf.val = pf χ (negL N) g0) :
    SimpIso (link (FUSSGLUE.KS χ A w m) s0) (joinF fun j => FUSSGLUE.KS (pchi χ (P j)) (partA cs (P j) g0 A) (u j) m) := by
  classical
  have hX : ∀ j, IsComplex (Xj χ P g0 A m j) := fun j => Y_cx _ m _
  have hYc := Y_cx χ m A
  have hl : link (FUSSGLUE.KS χ A w m) s0 = orbitC (link (R3EVEN.cpfmY cs χ m A) (pf χ (negL N) g0)) (SW χ m w) := by
    rw [← hu0]; exact F43.link_orbitC _ _ hYc s0 hs0
  have hLc : IsComplex (link (R3EVEN.cpfmY cs χ m A) (pf χ (negL N) g0)) := CMDOWN.link_cx hYc (by rw [← hu0]; exact ((mem_KS χ).1 hs0).2)
  let Tj : ∀ j, FUSS.FussVtx (P j) → FUSS.FussVtx (P j) := fun j => SW (pchi χ (P j)) m (u j)
  let T : (Σₗ j, FUSS.FussVtx (P j)) → Σₗ j, FUSS.FussVtx (P j) := fun x => toLex ⟨(ofLex x).1, Tj _ (ofLex x).2⟩
  have hTj : ∀ j, ∀ v ∈ verts (Xj χ P g0 A m j), Tj j v ∈ verts (Xj χ P g0 A m j) := by
    intro j v hv
    obtain ⟨h1, ⟨g, h2⟩, h3⟩ := (mem_vert _).1 hv
    have h4 : R3EVEN.fuAct (pcs cs (P j)) (u j) v ∈ verts (Xj χ P g0 A m j) :=
      (mem_vert _).2 ⟨h1, ⟨u j * g, by unfold R3EVEN.fuAct; dsimp only; rw [h2, map_mul, Module.End.mul_apply]⟩, part_stab χ hP hA hz hu hY j _ h3⟩
    have h5 : R3EVEN.fuAct (pcs cs (P j)) (u j) v ∈ verts (cpfL (pcs cs (P j)) (pchi χ (P j)) m) := by
      rw [F18.JoinApi.mem_verts_iff] at h4 ⊢
      exact (mem_cpf _).2 ((mem_Y _).1 h4).1
    have h6 := ODDLEM.G_vert (CoxFactor.mk (P j) (F13.restrictMatrix M (P j)) (F13.parabolic cs (P j)) (pcs cs (P j)) (P1MKB.swapC (pchi χ (P j))) (hP.irr j)) (χ := pchi χ (P j)) rfl hm false h5
    have h7 : Tj j v ∈ verts (cpfL (pcs cs (P j)) (pchi χ (P j)) m) := by convert h6; rfl
    rw [F18.JoinApi.mem_verts_iff] at h7 ⊢
    refine (mem_Y _).2 ⟨(mem_cpf _).1 h7, fun x hx => ?_⟩
    rw [Finset.mem_singleton.1 hx]
    have h8 := ((mem_vert _).1 h4).2.2
    rcases ODDLEM.pt_S (pchi χ (P j)) m (R3EVEN.fuAct (pcs cs (P j)) (u j) v) with h | h
    · change (R3EVEN.fuS (pchi χ (P j)) m (R3EVEN.fuAct (pcs cs (P j)) (u j) v)).pt ∈ _
      rw [h]; exact h8
    · change (R3EVEN.fuS (pchi χ (P j)) m (R3EVEN.fuAct (pcs cs (P j)) (u j) v)).pt ∈ _
      rw [h]; exact Submodule.neg_mem _ h8
  have hvJ : ∀ (j) (v : FUSS.FussVtx (P j)), (toLex ⟨j, v⟩ : Σₗ j, FUSS.FussVtx (P j)) ∈ verts (joinF (Xj χ P g0 A m)) ↔ v ∈ verts (Xj χ P g0 A m j) := fun j v => F18.mem_verts_joinF _ hX j v
  have hall : ∀ s ⊆ verts (joinF (Xj χ P g0 A m)), ∀ x ∈ s, (ofLex x).2 ∈ verts (Xj χ P g0 A m (ofLex x).1) := by
    intro s hs x hx
    obtain ⟨j, v, rfl⟩ := F45.Fibre.exists_eq_toLex x
    exact (hvJ j v).1 (hs hx)
  have hface : ∀ s ⊆ verts (joinF (Xj χ P g0 A m)), s ∈ joinF (Xj χ P g0 A m) ↔ s.image (Psi χ P g0) ∈ link (R3EVEN.cpfmY cs χ m A) (pf χ (negL N) g0) := by
    intro s hs
    have h := face_iff χ hP hirr hA hz hm (hall s hs)
    convert h
  have h1 : SimpIso (orbitC (joinF (Xj χ P g0 A m)) T) (orbitC (link (R3EVEN.cpfmY cs χ m A) (pf χ (negL N) g0)) (SW χ m w)) := by
    refine F43.orbitC_transport _ _ T (SW χ m w) (Psi χ P g0) (F18.joinF_isComplex _ hX) hLc ?_ ⟨?_, ?_, ?_⟩ hface ?_
    · intro x hx
      obtain ⟨j, v, rfl⟩ := F45.Fibre.exists_eq_toLex x
      exact Finset.mem_coe.2 ((hvJ j _).2 (hTj j v ((hvJ j v).1 (Finset.mem_coe.1 hx))))
    · intro x hx
      have hx' := (F18.JoinApi.mem_verts_iff _ _).1 (Finset.mem_coe.1 hx)
      have h := (hface {x} (Finset.singleton_subset_iff.2 (Finset.mem_coe.1 hx))).1 hx'
      rw [Finset.image_singleton] at h
      exact Finset.mem_coe.2 ((F18.JoinApi.mem_verts_iff _ _).2 h)
    · intro x hx y hy he
      obtain ⟨j, v, rfl⟩ := F45.Fibre.exists_eq_toLex x
      obtain ⟨k, v', rfl⟩ := F45.Fibre.exists_eq_toLex y
      have hv := (mem_vert _).1 ((hvJ j v).1 (Finset.mem_coe.1 hx))
      have he' : fv χ (P j) g0 v = fv χ (P k) g0 v' := he
      by_cases hjk : j = k
      · subst hjk; rw [fv_inj χ _ g0 he']
      · exfalso
        have h0 := F49.ProdApiAuxBlock.aPos_ne_zero' _ ((HXP1L43AAux.label_iff _ m _).1 hv.1).1
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
        have hr : em (P j) v.root = em (P k) v'.root := congrArg FUSS.FussVtx.root he'
        apply hi
        have := DFunLike.congr_fun hr i.1
        rw [em_off v'.root fun h => Set.disjoint_left.1 (hP.disj j k hjk) i.2 h] at this
        exact (em_at v.root i).symm.trans this
    · intro y hy
      obtain ⟨j, x, hx, he⟩ := vert_onto χ hP hirr hA hz hm (Finset.mem_coe.1 hy)
      exact ⟨toLex ⟨j, x⟩, Finset.mem_coe.2 ((hvJ j x).2 hx), he⟩
    · intro x _
      obtain ⟨j, v, rfl⟩ := F45.Fibre.exists_eq_toLex x
      change fv χ (P j) g0 (R3EVEN.fuS (pchi χ (P j)) m (R3EVEN.fuAct (pcs cs (P j)) (u j) v)) = R3EVEN.fuS χ m (R3EVEN.fuAct cs w (fv χ (P j) g0 v))
      rw [fv_S χ hN hP, fv_act χ hP hw hu]
  have h2 : SimpIso (orbitC (joinF (Xj χ P g0 A m)) T) (joinF fun j => orbitC (Xj χ P g0 A m j) (Tj j)) := F45.orbitC_joinF _ hX T Tj fun j v _ => rfl
  rw [hl]
  exact F45.Fibre.simpIso_trans' (F18.JoinApi.simpIso_symm_aux h1) h2

end Iso

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18 P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] setFin

section Defs
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- **the simplex `s0 = [N, g0]`** of `K_S(m)`: its labels are the labels `-α_j`, `j ∈ N`, and its points are those of the sheet `g0` -/
def NegFace (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) (N : Finset B) (g0 : W) (s0 : Finset (AtomOf (FUSS.FussVtx B))) : Prop :=
  s0 ∈ FUSSGLUE.KS χ A w m ∧ s0.biUnion AtomOf.val = pf χ (negL N) g0

/-- the vertex `v` has a label `-α_j` with `j` in the black class `J` -/
def IsNeg (χ : Bicolouring cs) (v : FUSS.FussVtx B) : Prop := ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j

/-- the simplex `s` contains a label `-α_j`, `j ∈ J` -/
def HasNeg (χ : Bicolouring cs) (s : Finset (AtomOf (FUSS.FussVtx B))) : Prop := ∃ a ∈ s, ∃ v ∈ a.val, IsNeg χ v

/-- **the pairs `(Y, w)`** of the source: `Y` is the flat of a set `A` of roots, `w Y ⊆ Y` (so `w Y = Y`), and `w² = 1` on `Y` -/
structure Adm (cs : CoxeterSystem M W) (A : Set (B →₀ ℝ)) (w : W) : Prop where
  roots : A ⊆ roots cs
  stab : ∀ y ∈ R3EVEN.flat M A, ρ cs w y ∈ R3EVEN.flat M A
  invol : ∀ y ∈ R3EVEN.flat M A, ρ cs w (ρ cs w y) = y

end Defs

def O3Below (n m : ℕ) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B < n →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), Adm cs A w → CMDOWN.O3 χ A w m

def O4Below (n m : ℕ) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B < n →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), Adm cs A w → FUSSGLUE.O4 χ A w m

/-- `K = I - N`, `N ⊆ J`.
(i) The labels of `W` with root in the span of the `α_i`, `i ∈ K`, are the labels of `W_K`.
(ii) Two different labels of `W_K` are compatible in `W` if and only if they are compatible in `W_K` with the restricted colouring.
(iii) If the sets `P 0, ..., P (r-1)` are the components of the complement of `N`, then labels of two different components are compatible in `W`. -/
def STATF6 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∀ (K : Set B), ∀ a ∈ FUSS.labelsM cs m, (∀ i, i ∉ K → a.1 i = 0) ↔ ∃ b ∈ FUSS.labelsM (pcs cs K) m, lft K b = a) ∧
    (∀ (K : Set B), ∀ a ∈ FUSS.labelsM (pcs cs K) m, ∀ b ∈ FUSS.labelsM (pcs cs K) m, a ≠ b → (CompatP χ m (lft K a) (lft K b) ↔ CompatP (pchi χ K) m a b)) ∧
    ∀ (N : Finset B) (r : ℕ) (P : Fin r → Set B), Comps M N P → ∀ j k, j ≠ k → ∀ a ∈ FUSS.labelsM (pcs cs (P j)) m, ∀ b ∈ FUSS.labelsM (pcs cs (P k)) m,
      CompatP χ m (lft (P j) a) (lft (P k) b)

/-- `m` odd)
and every simplex `s0` of `K_S(m)` all of whose labels are labels `-α_j` with `j ∈ J`. There are `N ⊆ J` and `g0` with `s0 = [N, g0]`; and for each such `N`, `g0` and each list
`P 0, ..., P (r-1)` of the components of the complement of `N` (such a list exists) there are elements `w_j` of the standard parabolic subgroups `W_(P j)` such that, with
`A_j = {a : g0 a ∈ A}` and `Y_j` the flat of `A_j` in the span of the `α_i`, `i ∈ P j`:
(a) `g0⁻¹ w g0` is in `W_(I-N)`, it is the product `w_0 ... w_(r-1)`, and it acts on the span of `P j` as `w_j`; `A_j` is a set of roots of `W_(P j)`; a sum `Σ y_j` of vectors `y_j` of
these spans is in `g0⁻¹ Y` if and only if each `y_j` is in `Y_j`; `w_j Y_j = Y_j`; and if `w² = 1` on `Y`, then `w_j² = 1` on `Y_j`.
(b) For every level `l ≥ 1`, `s0` is a simplex of `K_S(l)` and the link of `s0` in `K_S(l)` is isomorphic to the join of the orbit complexes `K_S^(j)(l)` of `S_l w_j` over `Y_j`, for the
groups `W_(P j)` with the restricted colourings. (An isomorphism keeps the number of the atoms of a face.) -/
def THEOREMN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), A ⊆ roots cs → (∀ y ∈ R3EVEN.flat M A, F16.CoxeterSystem.geometricRepresentation cs w y ∈ R3EVEN.flat M A) →
    ∀ (m : ℕ), 1 ≤ m → ∀ s0 ∈ FUSSGLUE.KS χ A w m, (∀ a ∈ s0, ∀ v ∈ a.val, IsNeg χ v) →
      (∃ (N : Finset B) (g0 : W), (∀ j ∈ N, χ.colour j = true) ∧ NegFace χ A w m N g0 s0) ∧
      ∀ (N : Finset B) (g0 : W), (∀ j ∈ N, χ.colour j = true) → NegFace χ A w m N g0 s0 →
        (∃ (r : ℕ) (P : Fin r → Set B), Comps M N P) ∧
        ∀ (r : ℕ) (P : Fin r → Set B), Comps M N P → ∃ u : ∀ j, F13.parabolic cs (P j),
          (g0⁻¹ * w * g0 ∈ F16.parabolic cs {i | i ∉ N} ∧ g0⁻¹ * w * g0 = (List.ofFn fun j => (u j : W)).prod ∧ Parts cs P (g0⁻¹ * w * g0) u ∧
            (∀ j, partA cs (P j) g0 A ⊆ roots (pcs cs (P j))) ∧
            (∀ y : ∀ j, P j →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs g0 (∑ j, em (P j) (y j)) ∈ R3EVEN.flat M A ↔
              ∀ j, y j ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A)) ∧
            (∀ j y, F16.CoxeterSystem.geometricRepresentation (pcs cs (P j)) (u j) y ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A) ↔
              y ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A)) ∧
            ((∀ y ∈ R3EVEN.flat M A, F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs w y) = y) →
              ∀ j, ∀ y ∈ R3EVEN.flat (F13.restrictMatrix M (P j)) (partA cs (P j) g0 A),
                F16.CoxeterSystem.geometricRepresentation (pcs cs (P j)) (u j) (F16.CoxeterSystem.geometricRepresentation (pcs cs (P j)) (u j) y) = y)) ∧
          ∀ l, 1 ≤ l → NegFace χ A w l N g0 s0 ∧
            SimpIso (link (FUSSGLUE.KS χ A w l) s0) (joinF fun j => FUSSGLUE.KS (pchi χ (P j)) (partA cs (P j) g0 A) (u j) l)

/-- `r_S = dim K_S(1) + 1`. ℤ) = 0` for `i < r_S - |s| - 1`. -/
def COROLLARYN1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), Adm cs A w → ∀ m : ℕ, Odd m → 3 ≤ m →
      (O3Below (Fintype.card B) m → IsPure (FUSSGLUE.KS χ A w 1) → ∀ s ∈ facets (FUSSGLUE.KS χ A w m), HasNeg χ s → (s.card : ℤ) = dim (FUSSGLUE.KS χ A w 1) + 1) ∧
      (O4Below (Fintype.card B) m → IsCM (FUSSGLUE.KS χ A w 1) → ∀ s ∈ FUSSGLUE.KS χ A w m, HasNeg χ s →
        IsPure (link (FUSSGLUE.KS χ A w m) s) ∧ dim (link (FUSSGLUE.KS χ A w m) s) = dim (FUSSGLUE.KS χ A w 1) - s.card ∧
          ∀ i : ℤ, i < dim (FUSSGLUE.KS χ A w 1) - s.card → Subsingleton (homology (link (FUSSGLUE.KS χ A w m) s) i))

/-- This is a definition; the sentence is not proved here. -/
def O3Star : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), Adm cs A w → IsPure (FUSSGLUE.KS χ A w 1) →
      ∀ s ∈ facets (FUSSGLUE.KS χ A w 3), CMDOWN.HasOuter cs 3 s → ¬ HasNeg χ s → (s.card : ℤ) = dim (FUSSGLUE.KS χ A w 1) + 1

/-- This is a definition; the sentence is not proved here. -/
def O4Star : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), Adm cs A w → ∀ m : ℕ, Odd m → 3 ≤ m → IsCM (FUSSGLUE.KS χ A w 1) →
      ∀ s ∈ FUSSGLUE.KS χ A w m, ¬ HasNeg χ s → ∀ i : ℤ, i < dim (FUSSGLUE.KS χ A w 1) - s.card → Subsingleton (homology (link (FUSSGLUE.KS χ A w m) s) i)

def REDUCTIONS : Prop :=
  (O3Star → ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), Adm cs A w → ∀ m : ℕ, Odd m → 3 ≤ m → CMDOWN.O3 χ A w m) ∧
  (O3Star → O4Star → ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W), Adm cs A w → ∀ m : ℕ, Odd m → 3 ≤ m → FUSSGLUE.O4 χ A w m)

def UNIT_FUSSLINK : Prop := STATF6 ∧ THEOREMN ∧ COROLLARYN1 ∧ REDUCTIONS

theorem unitProof_STATF6 : STATF6 := by
  intro B W _ _ M _ _ cs χ m hm
  refine ⟨fun K a ha => ⟨fun h => ?_, ?_⟩, fun K a ha b hb hn => compat_par χ K hm ha hb hn, fun N r P hP j k hjk a ha b hb => compat_cross χ hP hm hjk ha hb⟩
  · obtain ⟨x, hx, he⟩ := apos_descend (cs := cs) K ((HXP1L43AAux.label_iff cs m a).1 ha).1 h
    have h1 : lft K (x, a.2) = a := Prod.ext he rfl
    exact ⟨(x, a.2), (lft_label (cs := cs) (a := (x, a.2)) hx).1 (h1 ▸ ha), h1⟩
  · rintro ⟨b, -, rfl⟩ i hi
    exact em_off b.1 hi

section Pf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

omit [Fintype B] [DecidableEq B] in
/-- an element of a finite group that maps a subspace into itself maps it onto itself -/
theorem stab_iff (cs : CoxeterSystem M W) (S : Submodule ℝ (B →₀ ℝ)) (g : W) (h : ∀ y ∈ S, ρ cs g y ∈ S) (y : B →₀ ℝ) : ρ cs g y ∈ S ↔ y ∈ S := by
  refine ⟨fun hy => ?_, h y⟩
  have hp : ∀ n : ℕ, ∀ z ∈ S, ρ cs (g ^ n) z ∈ S := by
    intro n
    induction n with
    | zero => intro z hz; rw [pow_zero, map_one]; exact hz
    | succ n ih => intro z hz; rw [pow_succ, map_mul, Module.End.mul_apply]; exact ih _ (h z hz)
  have h1 := hp (orderOf g - 1) _ hy
  rwa [← Module.End.mul_apply, ← map_mul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, map_one] at h1

/-- the atoms of a simplex with a label `-α_j`, `j ∈ J`, make a simplex `[N, g0]` -/
theorem neg_part {A : Set (B →₀ ℝ)} {w : W} {m : ℕ} {s : Finset (AtomOf (FUSS.FussVtx B))} (hs : s ∈ FUSSGLUE.KS χ A w m) :
    ∃ s0 ⊆ s, (∀ a ∈ s, a ∈ s0 ↔ ∃ v ∈ a.val, IsNeg χ v) ∧ ∃ (N : Finset B) (g0 : W), (∀ j ∈ N, χ.colour j = true) ∧ (s0.Nonempty → N.Nonempty) ∧ NegFace χ A w m N g0 s0 := by
  classical
  obtain ⟨hat, hU⟩ := (mem_KS χ).1 hs
  obtain ⟨⟨f, hf, g, hg⟩, -⟩ := (mem_Y χ).1 hU
  let s0 := s.filter fun a => ∃ v ∈ a.val, IsNeg χ v
  have hsub : s0 ⊆ s := Finset.filter_subset _ _
  let N : Finset B := Finset.univ.filter fun j => χ.colour j = true ∧ (-simpleRoot j, 1) ∈ f
  have hN : ∀ j, j ∈ N ↔ χ.colour j = true ∧ (-simpleRoot j, 1) ∈ f := fun j => by simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  have hin : ∀ a ∈ s, ∀ v ∈ a.val, v ∈ pf χ f g := fun a ha v hv => hg ▸ Finset.mem_biUnion.2 ⟨a, ha, hv⟩
  have hvx : ∀ a ∈ s, ∀ v ∈ a.val, ∀ j, χ.colour j = true → v.root = -simpleRoot j → j ∈ N ∧ v = vx χ g (-simpleRoot j, 1) := by
    intro a ha v hv j hj hr
    obtain ⟨b, hb, rfl⟩ := (mem_pf χ).1 (hin a ha v hv)
    have hr' : b.1 = -simpleRoot j := hr
    have hb1 : b = (-simpleRoot j, 1) := by
      refine Prod.ext hr' ?_
      rcases ((HXP1L43AAux.label_iff cs m b).1 (((mem_gam χ).1 hf).1 b hb)).2.2 with h | h
      · rw [hr'] at h; exact absurd h (HXP1L43AAux.neg_not_positive cs j)
      · exact h
    exact ⟨(hN j).2 ⟨hj, hb1 ▸ hb⟩, by rw [hb1]⟩
  have hsing : ∀ a ∈ s, ∀ v ∈ a.val, IsNeg χ v → {v} = a.val := by
    rintro a ha v hv ⟨j, hj, hr⟩
    obtain ⟨h1, h2, h3, h4⟩ := F16.OrbitApi.mem_atoms_iff.1 (hat a ha)
    have hT : SW χ m w v = v := by
      have h5 := T_maps χ hs ha hv
      have h6 : SW χ m w v = R3EVEN.fuAct cs w v := S_neg χ m hj hr
      rw [h6] at h5 ⊢
      rw [(hvx a ha _ h5 j hj hr).2, ← (hvx a ha v hv j hj hr).2]
    exact h4 {v} ((Y_cx χ m A).2 _ h1 _ (Finset.singleton_subset_iff.2 hv)) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v) (by rw [Finset.image_singleton, hT])
  refine ⟨s0, hsub, fun a ha => by simp only [s0, Finset.mem_filter, ha, true_and], N, g, fun j hj => ((hN j).1 hj).1, ?_, (K_cx χ A w m).2 s hs s0 hsub, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨ha, v, hv, j, hj, hr⟩ := Finset.mem_filter.1 ha
    exact ⟨j, (hvx a ha v hv j hj hr).1⟩
  · ext x
    rw [mem_pf, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨ha, v, hv, hneg⟩ := Finset.mem_filter.1 ha
      rw [← hsing a ha v hv hneg, Finset.mem_singleton] at hx
      subst hx
      obtain ⟨j, hj, hr⟩ := hneg
      obtain ⟨h1, h2⟩ := hvx a ha _ hv j hj hr
      exact ⟨_, mem_negL.2 ⟨j, h1, rfl⟩, h2.symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, hj, rfl⟩ := mem_negL.1 hb
      have h1 : vx χ g (-simpleRoot j, 1) ∈ s.biUnion AtomOf.val := by rw [← hg]; exact (mem_pf χ).2 ⟨_, ((hN j).1 hj).2, rfl⟩
      obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.1 h1
      exact ⟨a, Finset.mem_filter.2 ⟨ha, _, hx, j, ((hN j).1 hj).1, rfl⟩, hx⟩

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)
include hP

omit [DecidableEq B] in
/-- an element of `W_(I-N)` is determined by its parts -/
theorem parts_inj {v v' : W} (hv : v ∈ F13.parabolic cs {i | i ∉ N}) (hv' : v' ∈ F13.parabolic cs {i | i ∉ N}) {u : ∀ j, F13.parabolic cs (P j)} (h : Parts cs P v u) (h' : Parts cs P v' u) : v = v' := by
  have key : (⟨v, hv⟩ : F13.parabolic cs {i | i ∉ N}) = ⟨v', hv'⟩ := by
    apply F16.Glue.geometricRepresentation_injective (pcs cs {i | i ∉ N})
    refine Finsupp.lhom_ext fun i c => em_inj _ ?_
    rw [← rep_em, ← rep_em]
    obtain ⟨j, hj⟩ := (hP.cover i.1).1 i.2
    have hs : em {i | i ∉ N} (Finsupp.single i c) = em (P j) (Finsupp.single ⟨i.1, hj⟩ c) := by unfold em; rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rw [hs]
    exact (h j _).trans (h' j _).symm
  exact congrArg Subtype.val key

omit [DecidableEq B] in
theorem parts_prod (u : ∀ j, F13.parabolic cs (P j)) : (List.ofFn fun j => (u j : W)).prod ∈ F16.parabolic cs {i | i ∉ N} ∧ Parts cs P (List.ofFn fun j => (u j : W)).prod u := by
  classical
  have key : ∀ l : List (Fin r), l.Nodup → (l.map fun j => (u j : W)).prod ∈ F16.parabolic cs {i | i ∉ N} ∧
      ∀ j x, ρ cs (l.map fun j => (u j : W)).prod (em (P j) x) = if j ∈ l then em (P j) (ρ (pcs cs (P j)) (u j) x) else em (P j) x := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨by simp [one_mem], fun j x => by simp⟩
    | cons k l ih =>
      intro hl
      obtain ⟨hk, hl⟩ := List.nodup_cons.1 hl
      obtain ⟨h1, h2⟩ := ih hl
      have hsub : F16.parabolic cs (P k) ≤ F16.parabolic cs {i | i ∉ N} := Subgroup.closure_mono (Set.image_mono fun i hi => (hP.cover i).2 ⟨k, hi⟩)
      have hfix : ∀ j, j ≠ k → ∀ y : P j →₀ ℝ, ρ cs (u k).1 (em (P j) y) = em (P j) y := fun j hj y =>
        (F49.stab_perp cs (P k) (u k).1).2 (u k).2 _ fun i hi => hP.orth_simple hj.symm hi y
      rw [List.map_cons, List.prod_cons]
      refine ⟨mul_mem (hsub (u k).2) h1, fun j x => ?_⟩
      rw [map_mul, Module.End.mul_apply, h2]
      by_cases hjk : j = k
      · subst hjk; rw [if_neg hk, if_pos List.mem_cons_self, rep_em]
      · by_cases hj : j ∈ l
        · rw [if_pos hj, if_pos (List.mem_cons_of_mem _ hj), hfix j hjk]
        · rw [if_neg hj, if_neg (by rw [List.mem_cons, not_or]; exact ⟨hjk, hj⟩), hfix j hjk]
  obtain ⟨h1, h2⟩ := key (List.finRange r) (List.nodup_finRange r)
  rw [List.ofFn_eq_map]
  exact ⟨h1, fun j x => by rw [h2, if_pos (List.mem_finRange j)]⟩

end Pf

theorem unitProof_THEOREMN : THEOREMN := by
  intro B W _ _ M _ _ cs hirr χ A w hA hY m hm s0 hs0 hall
  refine ⟨?_, fun N g0 hN hF => ⟨comps_exist M N, fun r P hP => ?_⟩⟩
  · obtain ⟨s1, h1, h2, N, g0, h3, -, h4⟩ := neg_part χ hs0
    have he : s1 = s0 := Finset.Subset.antisymm h1 fun a ha => (h2 a ha).2 (by
      obtain ⟨v, hv⟩ := (F16.OrbitApi.mem_atoms_iff.1 (((mem_KS χ).1 hs0).1 a ha)).2.1
      exact ⟨v, hv, hall a ha v hv⟩)
    exact ⟨N, g0, h3, he ▸ h4⟩
  · have hz := face_pts χ hF.1 hF.2
    have hw := face_par χ hN hF.1 hF.2
    obtain ⟨u, hu⟩ := split_ex (cs := cs) hP hw
    refine ⟨u, ⟨hw, parts_inj hP hw (parts_prod hP u).1 hu (parts_prod hP u).2, hu, fun j => partA_roots hA, fun y => ?_, fun j => stab_iff _ _ (u j) (part_stab χ hP hA hz hu hY j), part_invol χ hP hA hz hu⟩, fun l hl => ?_⟩
    · have h := pts_iff χ hP hA hz y (t := 0) fun _ _ => map_zero _
      rwa [add_zero] at h
    · have hs := face_level χ hN hF.1 hF.2 hirr hm hl
      exact ⟨⟨hs, hF.2⟩, link_iso χ hN hP hA hz hw hu hirr hY hl hs hF.2⟩

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18 P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] setFin

section Cx
variable {V : Type} [LinearOrder V]

/-- the link of a simplex above `s0` is a link in the link of `s0` -/
theorem link_step {K : Finset (Finset V)} (hK : IsComplex K) {s0 s : Finset V} (h : s0 ⊆ s) (hs : s ∈ K) : s \ s0 ∈ link K s0 ∧ link (link K s0) (s \ s0) = link K s := by
  have h1 : s \ s0 ∈ link K s0 := CMDOWN.mem_link.2 ⟨hK.2 s hs _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h]; exact hs⟩
  refine ⟨h1, ?_⟩
  rw [F31.CplxGlue.link_link K s0 _ hK h1, Finset.union_sdiff_of_subset h]

theorem facet_step {K : Finset (Finset V)} {s0 s : Finset V} (hK : IsComplex K) (h : s0 ⊆ s) (hs : s ∈ facets K) : s \ s0 ∈ facets (link K s0) := by
  obtain ⟨h1, h2⟩ := F31.CplxGlue.mem_facets.1 hs
  refine F31.CplxGlue.mem_facets.2 ⟨(link_step hK h h1).1, fun t ht hst => ?_⟩
  obtain ⟨-, h3, h4⟩ := CMDOWN.mem_link.1 ht
  have h5 : s = t ∪ s0 := h2 _ h4 (by rw [← Finset.sdiff_union_of_subset h]; exact Finset.union_subset_union_left hst)
  rw [h5, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint h3]

/-- vanishing below `dim K - |s|` in each link makes a complex Cohen-Macaulay -/
theorem cm_of {K : Finset (Finset V)} (hK : IsComplex K) {d : ℤ} (hd : dim K = d) (h : ∀ s ∈ K, ∀ i : ℤ, i < d - s.card → Subsingleton (homology (link K s) i)) : IsCM K := by
  refine ⟨hK, fun s hs i hi => h s hs i (lt_of_lt_of_le hi ?_)⟩
  obtain ⟨t, ht, he⟩ := CMDOWN.exists_top (CMDOWN.link_cx hK hs)
  obtain ⟨-, h1, h2⟩ := CMDOWN.mem_link.1 (F31.CplxGlue.mem_facets.1 ht).1
  have h3 := F31.CplxGlue.card_le_dim h2
  rw [Finset.card_union_of_disjoint h1] at h3
  push_cast at h3
  rw [← he, ← hd]; linarith

/-- two complexes that are joins of complexes of the same dimensions have the same dimension -/
theorem dim_two {V' : Type} [LinearOrder V'] {K : Finset (Finset V)} {K' : Finset (Finset V')} (hK : IsComplex K) (hK' : IsComplex K') {r : ℕ} {U : Fin r → Type} [∀ j, LinearOrder (U j)]
    {X Y : ∀ j, Finset (Finset (U j))} (hX : ∀ j, IsComplex (X j)) (hY : ∀ j, IsComplex (Y j)) (h : SimpIso K (joinF X)) (h' : SimpIso K' (joinF Y)) (hd : ∀ j, dim (X j) = dim (Y j)) :
    dim K = dim K' := by
  rw [iso_dim hK (joinF_isComplex X hX) h, iso_dim hK' (joinF_isComplex Y hY) h', join_dim X hX, join_dim Y hY]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hd j]

end Cx

section Cor
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem pure_up (hirr : IsIrreducible M) (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) {m : ℕ} (ho : Odd m) (h3 : 3 ≤ m) (h : CMDOWN.O3 χ A w m) (hp : IsPure (FUSSGLUE.KS χ A w 1)) :
    IsPure (FUSSGLUE.KS χ A w m) := by
  obtain ⟨h1, -, -, h4, -⟩ := FUSSGLUE.unitProof_COROLLARYG3 B W M cs hirr χ A w m ho h3
  exact h1.2 ⟨hp, h4.1 h hp⟩

theorem dim_up (hirr : IsIrreducible M) (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) {m : ℕ} (ho : Odd m) (h3 : 3 ≤ m) : dim (FUSSGLUE.KS χ A w m) = dim (FUSSGLUE.KS χ A w 1) :=
  (FUSSGLUE.unitProof_THEOREMG B W M cs hirr χ A w m ho h3).1

theorem cm_up (hirr : IsIrreducible M) (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) {m : ℕ} (ho : Odd m) (h3 : 3 ≤ m) (h : FUSSGLUE.O4 χ A w m) (hp : IsCM (FUSSGLUE.KS χ A w 1)) :
    IsCM (FUSSGLUE.KS χ A w m) := cm_of (K_cx χ A w m) (dim_up hirr χ A w ho h3) (h hp).2

/-- the data of the link of the labels `-α_j` of a simplex, at the levels `1` and `m` -/
theorem step_data (hirr : IsIrreducible M) (χ : Bicolouring cs) {A : Set (B →₀ ℝ)} {w : W} (hAd : Adm cs A w) {m : ℕ} (hm : 1 ≤ m) {s : Finset (AtomOf (FUSS.FussVtx B))}
    (hs : s ∈ FUSSGLUE.KS χ A w m) (hneg : HasNeg χ s) :
    ∃ s0 ⊆ s, s0 ∈ FUSSGLUE.KS χ A w 1 ∧ s0 ∈ FUSSGLUE.KS χ A w m ∧ ∃ (r : ℕ) (P : Fin r → Set B) (A' : ∀ j, Set (P j →₀ ℝ)) (u : ∀ j, F13.parabolic cs (P j)),
      (∀ j, IsIrreducible (F13.restrictMatrix M (P j)) ∧ Fintype.card (P j) < Fintype.card B ∧ Adm (pcs cs (P j)) (A' j) (u j)) ∧
      ∀ l, 1 ≤ l → SimpIso (link (FUSSGLUE.KS χ A w l) s0) (joinF fun j => FUSSGLUE.KS (pchi χ (P j)) (A' j) (u j) l) := by
  obtain ⟨s0, h1, h2, N, g0, hN, hne, hF⟩ := neg_part χ hs
  obtain ⟨a, ha, v, hv, hvn⟩ := hneg
  obtain ⟨n, hn⟩ := hne ⟨a, (h2 a ha).2 ⟨v, hv, hvn⟩⟩
  obtain ⟨r, P, hP⟩ := comps_exist M N
  have hz := face_pts χ hF.1 hF.2
  have hw := face_par χ hN hF.1 hF.2
  obtain ⟨u, hu⟩ := split_ex (cs := cs) hP hw
  refine ⟨s0, h1, face_level χ hN hF.1 hF.2 hirr hm le_rfl, hF.1, r, P, fun j => partA cs (P j) g0 A, u, fun j => ⟨hP.irr j, ?_, partA_roots hAd.roots, part_stab χ hP hAd.roots hz hu hAd.stab j,
    part_invol χ hP hAd.roots hz hu hAd.invol j⟩, fun l hl => ?_⟩
  · exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : P j → B) Subtype.val_injective (b := n) (by rintro ⟨k, rfl⟩; exact hP.off hn k.2)
  · exact link_iso χ hN hP hAd.roots hz hw hu hirr hAd.stab hl (face_level χ hN hF.1 hF.2 hirr hm hl) hF.2

theorem n1_a (hirr : IsIrreducible M) (χ : Bicolouring cs) {A : Set (B →₀ ℝ)} {w : W} (hAd : Adm cs A w) {m : ℕ} (ho : Odd m) (h3 : 3 ≤ m) (hO : O3Below (Fintype.card B) m)
    (hp : IsPure (FUSSGLUE.KS χ A w 1)) {s : Finset (AtomOf (FUSS.FussVtx B))} (hs : s ∈ facets (FUSSGLUE.KS χ A w m)) (hneg : HasNeg χ s) : (s.card : ℤ) = dim (FUSSGLUE.KS χ A w 1) + 1 := by
  classical
  have hsK := (F31.CplxGlue.mem_facets.1 hs).1
  obtain ⟨s0, h1, h2, h2', r, P, A', u, h4, h5⟩ := step_data hirr χ hAd ho.pos hsK hneg
  have hK := K_cx χ A w m
  have hK1 := K_cx χ A w 1
  have hC : ∀ l j, IsComplex (FUSSGLUE.KS (pchi χ (P j)) (A' j) (u j) l) := fun l j => K_cx _ _ _ _
  have p1 : ∀ j, IsPure (FUSSGLUE.KS (pchi χ (P j)) (A' j) (u j) 1) := (join_pure _ (hC 1)).1 (ODDLEM.pure_iso (h5 1 le_rfl) (F31.CplxGlue.isPure_link _ hK1 hp s0 h2))
  have pm : ∀ j, IsPure (FUSSGLUE.KS (pchi χ (P j)) (A' j) (u j) m) := fun j =>
    pure_up (h4 j).1 _ _ _ ho h3 (hO _ _ _ (pcs cs (P j)) (h4 j).1 (h4 j).2.1 _ _ _ (h4 j).2.2) (p1 j)
  have pl : IsPure (link (FUSSGLUE.KS χ A w m) s0) := ODDLEM.pure_iso (F18.JoinApi.simpIso_symm_aux (h5 m ho.pos)) ((join_pure _ (hC m)).2 pm)
  have d1 : dim (link (FUSSGLUE.KS χ A w m) s0) = dim (link (FUSSGLUE.KS χ A w 1) s0) :=
    dim_two (CMDOWN.link_cx hK h2') (CMDOWN.link_cx hK1 h2) (hC m) (hC 1) (h5 m ho.pos) (h5 1 le_rfl) fun j => dim_up (h4 j).1 (pchi χ (P j)) (A' j) (u j) ho h3
  have h6 := pl _ (facet_step hK h1 hs)
  rw [d1, F31.CplxGlue.dim_link_of_isPure _ hK1 hp s0 h2] at h6
  have h7 := Finset.card_sdiff_add_card_eq_card h1
  have h8 : ((s \ s0).card : ℤ) + s0.card = s.card := by exact_mod_cast h7
  linarith

theorem n1_b (hirr : IsIrreducible M) (χ : Bicolouring cs) {A : Set (B →₀ ℝ)} {w : W} (hAd : Adm cs A w) {m : ℕ} (ho : Odd m) (h3 : 3 ≤ m) (hO : O4Below (Fintype.card B) m)
    (hp : IsCM (FUSSGLUE.KS χ A w 1)) {s : Finset (AtomOf (FUSS.FussVtx B))} (hs : s ∈ FUSSGLUE.KS χ A w m) (hneg : HasNeg χ s) :
    IsPure (link (FUSSGLUE.KS χ A w m) s) ∧ dim (link (FUSSGLUE.KS χ A w m) s) = dim (FUSSGLUE.KS χ A w 1) - s.card ∧
      ∀ i : ℤ, i < dim (FUSSGLUE.KS χ A w 1) - s.card → Subsingleton (homology (link (FUSSGLUE.KS χ A w m) s) i) := by
  classical
  obtain ⟨s0, h1, h2, h2', r, P, A', u, h4, h5⟩ := step_data hirr χ hAd ho.pos hs hneg
  have hK := K_cx χ A w m
  have hK1 := K_cx χ A w 1
  have hC : ∀ l j, IsComplex (FUSSGLUE.KS (pchi χ (P j)) (A' j) (u j) l) := fun l j => K_cx _ _ _ _
  have p1 : ∀ j, IsCM (FUSSGLUE.KS (pchi χ (P j)) (A' j) (u j) 1) := factor_cm _ (hC 1) ((ODDLEM.cm_iff_of_iso (h5 1 le_rfl)).1 (F31.CplxGlue.isCM_link _ hp s0 h2))
  have pm : ∀ j, IsCM (FUSSGLUE.KS (pchi χ (P j)) (A' j) (u j) m) := fun j =>
    cm_up (h4 j).1 _ _ _ ho h3 (hO _ _ _ (pcs cs (P j)) (h4 j).1 (h4 j).2.1 _ _ _ (h4 j).2.2) (p1 j)
  have pl : IsCM (link (FUSSGLUE.KS χ A w m) s0) := (ODDLEM.cm_iff_of_iso (h5 m ho.pos)).2 (join_cm _ pm)
  have d1 : dim (link (FUSSGLUE.KS χ A w m) s0) = dim (link (FUSSGLUE.KS χ A w 1) s0) :=
    dim_two (CMDOWN.link_cx hK h2') (CMDOWN.link_cx hK1 h2) (hC m) (hC 1) (h5 m ho.pos) (h5 1 le_rfl) fun j => dim_up (h4 j).1 (pchi χ (P j)) (A' j) (u j) ho h3
  rw [F31.CplxGlue.dim_link_of_isPure _ hK1 (F31.PureGlue.isPure_of_isCM _ hp) s0 h2] at d1
  obtain ⟨h6, h7⟩ := link_step hK h1 hs
  have hcm : IsCM (link (FUSSGLUE.KS χ A w m) s) := by rw [← h7]; exact F31.CplxGlue.isCM_link _ pl _ h6
  have hd : dim (link (FUSSGLUE.KS χ A w m) s) = dim (FUSSGLUE.KS χ A w 1) - s.card := by
    rw [← h7, F31.CplxGlue.dim_link_of_isPure _ pl.1 (F31.PureGlue.isPure_of_isCM _ pl) _ h6, d1]
    have h8 : ((s \ s0).card : ℤ) + s0.card = s.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card h1
    linarith
  refine ⟨F31.PureGlue.isPure_of_isCM _ hcm, hd, fun i hi => ?_⟩
  have := hcm.2 ∅ hcm.1.1 i (by rw [F31.CplxGlue.link_empty, hd]; exact hi)
  rwa [F31.CplxGlue.link_empty] at this

end Cor

theorem unitProof_COROLLARYN1 : COROLLARYN1 := by
  intro B W _ _ M _ _ cs hirr χ A w hAd m ho h3
  exact ⟨fun hO hp s hs hneg => n1_a hirr χ hAd ho h3 hO hp hs hneg, fun hO hp s hs hneg => n1_b hirr χ hAd ho h3 hO hp hs hneg⟩

theorem red_three (hS : O3Star) : ∀ (n : ℕ) (m : ℕ), Odd m → 3 ≤ m → O3Below n m := by
  intro n
  induction n with
  | zero => intro m _ _ B W _ _ M _ _ cs _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro m ho h3 B W _ _ M _ _ cs hirr hc χ A w hAd
    have hb : O3Below (Fintype.card B) 3 := fun B' W' _ _ M' _ _ cs' hi hc' => ih 3 (by decide) le_rfl B' W' M' cs' hi (lt_of_lt_of_le hc' (Nat.lt_succ_iff.1 hc))
    refine (CMDOWN.unitProof_THMM B W M cs hirr χ A w m 3 ho h3 (by decide) le_rfl).2.2.2.2.2 fun hp s hs hout => ?_
    have hd := dim_up hirr χ A w (m := 3) (by decide) le_rfl
    have key : (s.card : ℤ) = dim (FUSSGLUE.KS χ A w 1) + 1 := by
      by_cases hneg : HasNeg χ s
      · exact n1_a hirr χ hAd (by decide) le_rfl hb hp hs hneg
      · exact hS B W M cs hirr χ A w hAd hp s hs hout hneg
    change (s.card : ℤ) - 1 = dim (FUSSGLUE.KS χ A w 3)
    rw [hd, key]; ring

theorem red_four (hS : O3Star) (hT : O4Star) : ∀ (n : ℕ) (m : ℕ), Odd m → 3 ≤ m → O4Below n m := by
  intro n
  induction n with
  | zero => intro m _ _ B W _ _ M _ _ cs _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro m ho h3 B W _ _ M _ _ cs hirr hc χ A w hAd hp
    have hb : O4Below (Fintype.card B) m := fun B' W' _ _ M' _ _ cs' hi hc' => ih m ho h3 B' W' M' cs' hi (lt_of_lt_of_le hc' (Nat.lt_succ_iff.1 hc))
    refine ⟨pure_up hirr χ A w ho h3 (red_three hS _ m ho h3 B W M cs hirr (Nat.lt_succ_self _) χ A w hAd) (F31.PureGlue.isPure_of_isCM _ hp), fun s hs i hi => ?_⟩
    by_cases hneg : HasNeg χ s
    · exact (n1_b hirr χ hAd ho h3 hb hp hs hneg).2.2 i hi
    · exact hT B W M cs hirr χ A w hAd m ho h3 hp s hs hneg i hi

theorem unitProof_REDUCTIONS : REDUCTIONS :=
  ⟨fun hS B W _ _ M _ _ cs hirr χ A w hAd m ho h3 => red_three hS _ m ho h3 B W M cs hirr (Nat.lt_succ_self _) χ A w hAd,
    fun hS hT B W _ _ M _ _ cs hirr χ A w hAd m ho h3 => red_four hS hT _ m ho h3 B W M cs hirr (Nat.lt_succ_self _) χ A w hAd⟩

theorem unitProof_FUSSLINK : UNIT_FUSSLINK := ⟨unitProof_STATF6, unitProof_THEOREMN, unitProof_COROLLARYN1, unitProof_REDUCTIONS⟩

end FUSSLINK
