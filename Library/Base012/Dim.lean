/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Basic
public import Library.Base012.Glue
public import Library.Base012.Struct
public import Library.Base012.Link
public import Library.Base002.JoinChain
public import Library.Base002.JoinLinks
public import Library.Base010.Main
public import Library.Base010.PureConn
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12.Dim

open F1 F12

attribute [local instance high] Finset.decidableDforallFinset

section DimGen

variable {V : Type} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
/-- a face has at most `dim + 1` vertices. -/
theorem d_card_le_dim {Δ : Finset (Finset V)} {s : Finset V} (hs : s ∈ Δ) :
    (s.card : ℤ) ≤ dim Δ + 1 := by
  unfold dim
  have := Finset.le_sup (f := Finset.card) hs
  omega

omit [LinearOrder V] [Fintype V] in
/-- a bound on the face cardinalities bounds the dimension. -/
theorem d_dim_le_of_card {Δ : Finset (Finset V)} {n : ℕ} (h : ∀ s ∈ Δ, s.card ≤ n) :
    dim Δ ≤ (n : ℤ) - 1 := by
  unfold dim
  have := Finset.sup_le (f := Finset.card) h
  omega

omit [LinearOrder V] [Fintype V] in
/-- the dimension is monotone. -/
theorem d_dim_mono {Δ Δ' : Finset (Finset V)} (h : Δ ⊆ Δ') : dim Δ ≤ dim Δ' := by
  unfold dim
  have := Finset.sup_mono (f := Finset.card) h
  omega

omit [Fintype V] in
/-- a singleton outside `M` misses `M`. -/
theorem d_singleton_inter {M : Finset V} {a : V} (h : a ∉ M) : ({a} : Finset V) ∩ M = ∅ :=
  Finset.singleton_inter_of_notMem h

/-- a vertex of `A[Mᶜ]`. -/
theorem d_of_hasVertex {A : Finset (Finset V)} {M : Finset V} (h : HasVertex (induced A Mᶜ)) :
    ∃ a : V, ({a} : Finset V) ∈ A ∧ a ∉ M := by
  obtain ⟨a, ha⟩ := h
  simp only [induced, Finset.mem_filter, Finset.singleton_subset_iff, Finset.mem_compl] at ha
  exact ⟨a, ha⟩

/-- a vertex outside `M` is a vertex of `A[Mᶜ]`. -/
theorem d_hasVertex_of {A : Finset (Finset V)} {M : Finset V} {a : V} (ha : ({a} : Finset V) ∈ A)
    (haM : a ∉ M) : HasVertex (induced A Mᶜ) :=
  ⟨a, Finset.mem_filter.2 ⟨ha, Finset.singleton_subset_iff.2 (Finset.mem_compl.2 haM)⟩⟩

/-- if `A[Mᶜ]` has no vertex, every face of the complex `A` lies in `M`. -/
theorem d_subset_of_noVertex {A : Finset (Finset V)} {M : Finset V} (hA : IsComplex A)
    (h : ¬ HasVertex (induced A Mᶜ)) : ∀ a ∈ A, a ⊆ M := by
  intro a ha x hx
  by_contra hxM
  exact h (d_hasVertex_of (hA.2 a ha _ (Finset.singleton_subset_iff.2 hx)) hxM)

omit [Fintype V] in
/-- a face inside an independent set has at most one element. -/
theorem d_eq_empty_or_singleton {A : Finset (Finset V)} {M : Finset V} (hA : IsComplex A)
    (hI : IsIndependent A M) {a : Finset V} (ha : a ∈ A) (hsub : a ⊆ M) :
    a = ∅ ∨ ∃ y ∈ M, a = {y} := by
  rcases Finset.eq_empty_or_nonempty a with h | ⟨y, hy⟩
  · exact Or.inl h
  · refine Or.inr ⟨y, hsub hy, Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun w hw => ?_⟩⟩
    by_contra hne
    exact hI w (hsub hw) y (hsub hy) hne
      (hA.2 a ha _ (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hy)))

omit [Fintype V] in
/-- the edge relation's reflexive transitive closure is symmetric. -/
theorem d_rtg_symm {Δ : Finset (Finset V)} {u v : V}
    (h : Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) u v) :
    Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.head
      (show ({c, b} : Finset V) ∈ Δ by rw [Finset.pair_comm]; exact hbc) ih

omit [Fintype V] in
/-- the component of `c` is everything if every vertex is reachable from `c`. -/
theorem d_component_eq {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {c : V}
    (h : ∀ v : V, ({v} : Finset V) ∈ Δ →
      Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) c v) :
    component Δ c = Δ := by
  ext s
  simp only [component, induced, Finset.mem_filter, and_iff_left_iff_imp]
  intro hs v hv
  simp only [compVerts, Finset.mem_filter, Finset.mem_biUnion, id]
  exact ⟨⟨s, hs, hv⟩, h v (hΔ.2 s hs _ (Finset.singleton_subset_iff.2 hv))⟩

omit [Fintype V] in
/-- a complex in which every vertex is reachable from one vertex is connected. -/
theorem d_isConnected_of_hub {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (h0 : V)
    (h : ∀ v : V, ({v} : Finset V) ∈ Δ →
      Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) h0 v) :
    IsConnected Δ := by
  intro c hc
  exact d_component_eq hΔ (fun v hv => (d_rtg_symm (h c hc)).trans (h v hv))

omit [Fintype V] in
/-- from a vertex that is a facet one reaches only itself. -/
theorem d_reach_of_facet {Δ : Finset (Finset V)} {v x : V} (hv : ({v} : Finset V) ∈ facets Δ)
    (h : Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) v x) : x = v := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    have hbc' : ({v, c} : Finset V) ∈ Δ := by rw [← ih]; exact hbc
    have h1 := (Finset.mem_filter.1 hv).2 _ hbc'
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    have h2 : c ∈ ({v} : Finset V) := by
      rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
    exact Finset.mem_singleton.1 h2

omit [Fintype V] in
/-- a singleton facet and another vertex make the complex disconnected. -/
theorem d_not_isConnected_of_facet {Δ : Finset (Finset V)} {v w : V}
    (hv : ({v} : Finset V) ∈ facets Δ) (hw : ({w} : Finset V) ∈ Δ) (hne : w ≠ v) :
    ¬ IsConnected Δ := by
  intro hc
  have h1 := hc v (Finset.mem_filter.1 hv).1
  have h2 : ({w} : Finset V) ∈ component Δ v := by rw [h1]; exact hw
  simp only [component, induced, Finset.mem_filter] at h2
  have h3 := h2.2 (Finset.mem_singleton_self w)
  simp only [compVerts, Finset.mem_filter] at h3
  exact hne (d_reach_of_facet hv h3.2)

omit [Fintype V] in
/-- a pure complex with a singleton facet has dimension `0`. -/
theorem d_dim_eq_zero_of_facet {Δ : Finset (Finset V)} {v : V} (hp : IsPure Δ)
    (hv : ({v} : Finset V) ∈ facets Δ) : dim Δ = 0 := by
  have := hp _ hv
  simp only [Finset.card_singleton, Nat.cast_one] at this
  omega

/-- if `M` is independent in `A`, a face of `A` holds at most one vertex of `M`, so
`dim A ≤ dim A[Mᶜ] + 1`. -/
theorem dim_le_of_isIndependent (A : Finset (Finset V)) (M : Finset V) (hA : IsComplex A)
    (hI : IsIndependent A M) : dim A ≤ dim (induced A Mᶜ) + 1 := by
  have key : ∀ s ∈ A, s.card ≤ (induced A Mᶜ).sup Finset.card + 1 := by
    intro s hs
    by_cases h : ∃ y ∈ s, y ∈ M
    · obtain ⟨y, hys, hyM⟩ := h
      have ht : s.erase y ∈ induced A Mᶜ := by
        refine Finset.mem_filter.2 ⟨hA.2 s hs _ (Finset.erase_subset y s), ?_⟩
        intro x hx
        rw [Finset.mem_compl]
        intro hxM
        have hxy : x ≠ y := Finset.ne_of_mem_erase hx
        exact hI y hyM x hxM hxy.symm (hA.2 s hs _ (Finset.insert_subset hys
          (Finset.singleton_subset_iff.2 (Finset.mem_of_mem_erase hx))))
      have h1 := Finset.le_sup (f := Finset.card) ht
      have h2 := Finset.card_erase_add_one hys
      omega
    · simp only [not_exists, not_and] at h
      have ht : s ∈ induced A Mᶜ :=
        Finset.mem_filter.2 ⟨hs, fun x hx => Finset.mem_compl.2 (h x hx)⟩
      have := Finset.le_sup (f := Finset.card) ht
      omega
  have h1 := d_dim_le_of_card key
  unfold dim at h1 ⊢
  push_cast at h1
  omega

end DimGen

section DimBlock

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

omit [Fintype VA] [Fintype VB] in
/-- the `inl` vertices of `X` are the vertices of `A`. -/
theorem d_sing_inl_mem (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hB0 : (∅ : Finset VB) ∈ B) (a : VA) :
    ({toLex (Sum.inl a)} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB ↔ ({a} : Finset VA) ∈ A := by
  rw [← Struct.joinFace_singleton_left (VB := VB) a, Struct.joinFace_mem_blockComplex]
  exact ⟨fun h => h.1, fun h => ⟨h, hB0, Or.inr (Finset.empty_inter _)⟩⟩

omit [Fintype VA] [Fintype VB] in
/-- the `inr` vertices of `X` are the vertices of `B`. -/
theorem d_sing_inr_mem (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA0 : (∅ : Finset VA) ∈ A) (b : VB) :
    ({toLex (Sum.inr b)} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB ↔ ({b} : Finset VB) ∈ B := by
  rw [← Struct.joinFace_singleton_right (VA := VA) b, Struct.joinFace_mem_blockComplex]
  exact ⟨fun h => h.2.1, fun h => ⟨hA0, h, Or.inl (Finset.empty_inter _)⟩⟩

omit [Fintype VA] [Fintype VB] in
/-- the cross edge as a join face. -/
theorem d_joinFace_lr (a : VA) (b : VB) :
    joinFace ({a} : Finset VA) ({b} : Finset VB) = {toLex (Sum.inl a), toLex (Sum.inr b)} := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y : VA ⊕ VB, toLex y = x := ⟨ofLex x, rfl⟩
  rw [Glue.joinFace_eq_F2]
  rcases y with v | w
  · rw [F2.JoinChain.inl_mem_joinFace]; simp
  · rw [F2.JoinChain.inr_mem_joinFace]; simp

omit [Fintype VA] [Fintype VB] in
/-- an `A`-edge as a join face. -/
theorem d_joinFace_ll (a a' : VA) :
    joinFace ({a, a'} : Finset VA) (∅ : Finset VB) = {toLex (Sum.inl a), toLex (Sum.inl a')} := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y : VA ⊕ VB, toLex y = x := ⟨ofLex x, rfl⟩
  rw [Glue.joinFace_eq_F2]
  rcases y with v | w
  · rw [F2.JoinChain.inl_mem_joinFace]; simp
  · rw [F2.JoinChain.inr_mem_joinFace]; simp

omit [Fintype VA] [Fintype VB] in
/-- a `B`-edge as a join face. -/
theorem d_joinFace_rr (b b' : VB) :
    joinFace (∅ : Finset VA) ({b, b'} : Finset VB) = {toLex (Sum.inr b), toLex (Sum.inr b')} := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y : VA ⊕ VB, toLex y = x := ⟨ofLex x, rfl⟩
  rw [Glue.joinFace_eq_F2]
  rcases y with v | w
  · rw [F2.JoinChain.inl_mem_joinFace]; simp
  · rw [F2.JoinChain.inr_mem_joinFace]; simp

omit [Fintype VA] [Fintype VB] in
/-- a cross edge `inl a - inr b` of `X`. -/
theorem d_edge_lr (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) {a : VA} {b : VB} (ha : ({a} : Finset VA) ∈ A) (hb : ({b} : Finset VB) ∈ B)
    (h : a ∉ MA ∨ b ∉ MB) :
    ({toLex (Sum.inl a), toLex (Sum.inr b)} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB := by
  rw [← d_joinFace_lr, Struct.joinFace_mem_blockComplex]
  exact ⟨ha, hb, h.imp d_singleton_inter d_singleton_inter⟩

omit [Fintype VA] [Fintype VB] in
/-- a cross edge `inr b - inl a` of `X`. -/
theorem d_edge_rl (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) {a : VA} {b : VB} (ha : ({a} : Finset VA) ∈ A) (hb : ({b} : Finset VB) ∈ B)
    (h : a ∉ MA ∨ b ∉ MB) :
    ({toLex (Sum.inr b), toLex (Sum.inl a)} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB := by
  rw [Finset.pair_comm]
  exact d_edge_lr A B MA MB ha hb h

omit [Fintype VA] [Fintype VB] in
/-- an `A`-edge of `X`. -/
theorem d_edge_ll (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hB0 : (∅ : Finset VB) ∈ B) {a a' : VA} (h : ({a, a'} : Finset VA) ∈ A) :
    ({toLex (Sum.inl a), toLex (Sum.inl a')} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB := by
  rw [← d_joinFace_ll, Struct.joinFace_mem_blockComplex]
  exact ⟨h, hB0, Or.inr (Finset.empty_inter _)⟩

omit [Fintype VA] [Fintype VB] in
/-- a `B`-edge of `X`. -/
theorem d_edge_rr (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA0 : (∅ : Finset VA) ∈ A) {b b' : VB} (h : ({b, b'} : Finset VB) ∈ B) :
    ({toLex (Sum.inr b), toLex (Sum.inr b')} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB := by
  rw [← d_joinFace_rr, Struct.joinFace_mem_blockComplex]
  exact ⟨hA0, h, Or.inl (Finset.empty_inter _)⟩

omit [Fintype VA] in
/-- if `BD` has no vertex, an isolated `y ∈ MA` gives a singleton facet `{inl y}` of `X`. -/
theorem d_facet_inl (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (hBD : ¬ HasVertex (induced B MBᶜ))
    {y : VA} (hy : y ∈ MA) (hiso : IsIsolated A y) :
    ({toLex (Sum.inl y)} : Finset (VA ⊕ₗ VB)) ∈ facets (blockComplex A B MA MB) := by
  refine Finset.mem_filter.2 ⟨(d_sing_inl_mem A B MA MB hB.1 y).2 hiso.1, ?_⟩
  intro t ht hsub
  obtain ⟨a, ha, b, hb, hc, rfl⟩ := (Struct.mem_blockComplex A B MA MB t).1 ht
  have hya : y ∈ a := by
    have h1 := hsub (Finset.mem_singleton_self _)
    rwa [Glue.joinFace_eq_F2, F2.JoinChain.inl_mem_joinFace] at h1
  have haeq : a = {y} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hya, fun w hw => ?_⟩
    by_contra hne
    exact hiso.2 w hne (hA.2 a ha _ (Finset.insert_subset hya (Finset.singleton_subset_iff.2 hw)))
  have hbeq : b = ∅ := by
    refine Finset.eq_empty_of_forall_notMem (fun z hz => ?_)
    rcases hc with hc | hc
    · have h1 : y ∈ a ∩ MA := Finset.mem_inter.2 ⟨hya, hy⟩
      rw [hc] at h1
      exact Finset.notMem_empty y h1
    · have hzM : z ∉ MB := fun hzM => by
        have h1 : z ∈ b ∩ MB := Finset.mem_inter.2 ⟨hz, hzM⟩
        rw [hc] at h1
        exact Finset.notMem_empty z h1
      exact hBD (d_hasVertex_of (hB.2 b hb _ (Finset.singleton_subset_iff.2 hz)) hzM)
  rw [haeq, hbeq, Struct.joinFace_singleton_left]

omit [Fintype VB] in
/-- if `AD` has no vertex, an isolated `z ∈ MB` gives a singleton facet `{inr z}` of `X`. -/
theorem d_facet_inr (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (hAD : ¬ HasVertex (induced A MAᶜ))
    {z : VB} (hz : z ∈ MB) (hiso : IsIsolated B z) :
    ({toLex (Sum.inr z)} : Finset (VA ⊕ₗ VB)) ∈ facets (blockComplex A B MA MB) := by
  refine Finset.mem_filter.2 ⟨(d_sing_inr_mem A B MA MB hA.1 z).2 hiso.1, ?_⟩
  intro t ht hsub
  obtain ⟨a, ha, b, hb, hc, rfl⟩ := (Struct.mem_blockComplex A B MA MB t).1 ht
  have hzb : z ∈ b := by
    have h1 := hsub (Finset.mem_singleton_self _)
    rwa [Glue.joinFace_eq_F2, F2.JoinChain.inr_mem_joinFace] at h1
  have hbeq : b = {z} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hzb, fun w hw => ?_⟩
    by_contra hne
    exact hiso.2 w hne (hB.2 b hb _ (Finset.insert_subset hzb (Finset.singleton_subset_iff.2 hw)))
  have haeq : a = ∅ := by
    refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
    rcases hc with hc | hc
    · have hxM : x ∉ MA := fun hxM => by
        have h1 : x ∈ a ∩ MA := Finset.mem_inter.2 ⟨hx, hxM⟩
        rw [hc] at h1
        exact Finset.notMem_empty x h1
      exact hAD (d_hasVertex_of (hA.2 a ha _ (Finset.singleton_subset_iff.2 hx)) hxM)
    · have h1 : z ∈ b ∩ MB := Finset.mem_inter.2 ⟨hzb, hz⟩
      rw [hc] at h1
      exact Finset.notMem_empty z h1
  rw [haeq, hbeq, Struct.joinFace_singleton_right]

/-- if `AD` has a vertex (and `MB` holds a vertex of `B`), `X` has an edge. -/
theorem one_le_dim_of_hasVertex_left (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B) (hMB : MB.Nonempty)
    (hAD : HasVertex (induced A MAᶜ)) : 1 ≤ dim (blockComplex A B MA MB) := by
  obtain ⟨a0, ha0, ha0M⟩ := d_of_hasVertex hAD
  obtain ⟨z0, hz0⟩ := hMB
  have hmem : joinFace ({a0} : Finset VA) ({z0} : Finset VB) ∈ blockComplex A B MA MB :=
    (Struct.joinFace_mem_blockComplex A B MA MB _ _).2
      ⟨ha0, hMBv z0 hz0, Or.inl (d_singleton_inter ha0M)⟩
  have h1 := d_card_le_dim hmem
  rw [Glue.joinFace_eq_F2, F2.JoinChain.card_joinFace] at h1
  simp only [Finset.card_singleton] at h1
  omega

/-- if `BD` has a vertex (and `MA` holds a vertex of `A`), `X` has an edge. -/
theorem one_le_dim_of_hasVertex_right (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMA : MA.Nonempty)
    (hBD : HasVertex (induced B MBᶜ)) : 1 ≤ dim (blockComplex A B MA MB) := by
  obtain ⟨b0, hb0, hb0M⟩ := d_of_hasVertex hBD
  obtain ⟨y0, hy0⟩ := hMA
  have hmem : joinFace ({y0} : Finset VA) ({b0} : Finset VB) ∈ blockComplex A B MA MB :=
    (Struct.joinFace_mem_blockComplex A B MA MB _ _).2
      ⟨hMAv y0 hy0, hb0, Or.inr (d_singleton_inter hb0M)⟩
  have h1 := d_card_le_dim hmem
  rw [Glue.joinFace_eq_F2, F2.JoinChain.card_joinFace] at h1
  simp only [Finset.card_singleton] at h1
  omega

/-- if `AD` has a vertex, `BD` has none and some `y ∈ MA` is isolated in `A`, then
`toLex (inl y)` is an isolated vertex of `X` while `dim X ≥ 1`, so `X` is not pure. -/
theorem not_isPure_of_isolated_left (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B) (hMB : MB.Nonempty)
    (hAD : HasVertex (induced A MAᶜ)) (hBD : ¬ HasVertex (induced B MBᶜ)) (y : VA) (hy : y ∈ MA)
    (hiso : IsIsolated A y) : ¬ IsPure (blockComplex A B MA MB) := by
  intro hp
  have h1 := one_le_dim_of_hasVertex_left A B MA MB hMBv hMB hAD
  have h2 := d_dim_eq_zero_of_facet hp (d_facet_inl A B MA MB hA hB hBD hy hiso)
  omega

/-- the symmetric case: `BD` has a vertex, `AD` has none, some `z ∈ MB` is isolated in
`B`; then `X` is not pure. -/
theorem not_isPure_of_isolated_right (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMA : MA.Nonempty)
    (hAD : ¬ HasVertex (induced A MAᶜ)) (hBD : HasVertex (induced B MBᶜ)) (z : VB) (hz : z ∈ MB)
    (hiso : IsIsolated B z) : ¬ IsPure (blockComplex A B MA MB) := by
  intro hp
  have h1 := one_le_dim_of_hasVertex_right A B MA MB hMAv hMA hBD
  have h2 := d_dim_eq_zero_of_facet hp (d_facet_inr A B MA MB hA hB hAD hz hiso)
  omega

end DimBlock

section BLV

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

/-- complexes `A`, `B`, nonempty sets `MA`, `MB` of vertices,
(I), (L). Then `lk_A(y)` (`y ∈ MA`), `BD`, `lk_B(z)` (`z ∈ MB`) and `AD` are CM over `ℤ`; `A` is CM if
some facet of `B` lies in `MBᶜ`; `B` is CM if some facet of `A` lies in `MAᶜ`. -/
theorem blockLV_a (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    (∀ y ∈ MA, IsCM (link A {y})) ∧ IsCM (induced B MBᶜ) ∧
      (∀ z ∈ MB, IsCM (link B {z})) ∧ IsCM (induced A MAᶜ) ∧
      ((∃ b ∈ facets B, b ⊆ MBᶜ) → IsCM A) ∧ ((∃ a ∈ facets A, a ⊆ MAᶜ) → IsCM B) := by
  have hY : ∀ y ∈ MA, IsCM (link A {y}) ∧ IsCM (induced B MBᶜ) := by
    intro y hy
    have hmem : joinFace ({y} : Finset VA) (∅ : Finset VB) ∈ blockComplex A B MA MB :=
      (Struct.joinFace_mem_blockComplex A B MA MB _ _).2
        ⟨hMAv y hy, hB.1, Or.inr (Finset.empty_inter _)⟩
    have hne : (joinFace ({y} : Finset VA) (∅ : Finset VB)).Nonempty := by
      rw [Struct.joinFace_singleton_left]; exact Finset.singleton_nonempty _
    have h1 := hL _ hmem hne
    rw [Link.link_blockComplex_badA A B MA MB hA hB y hy] at h1
    exact Struct.isCM_of_isCM_join _ _ h1
  have hZ : ∀ z ∈ MB, IsCM (induced A MAᶜ) ∧ IsCM (link B {z}) := by
    intro z hz
    have hmem : joinFace (∅ : Finset VA) ({z} : Finset VB) ∈ blockComplex A B MA MB :=
      (Struct.joinFace_mem_blockComplex A B MA MB _ _).2
        ⟨hA.1, hMBv z hz, Or.inl (Finset.empty_inter _)⟩
    have hne : (joinFace (∅ : Finset VA) ({z} : Finset VB)).Nonempty := by
      rw [Struct.joinFace_singleton_right]; exact Finset.singleton_nonempty _
    have h1 := hL _ hmem hne
    rw [Link.link_blockComplex_badB A B MA MB hA hB z hz] at h1
    exact Struct.isCM_of_isCM_join _ _ h1
  obtain ⟨y0, hy0⟩ := hMA
  obtain ⟨z0, hz0⟩ := hMB
  refine ⟨fun y hy => (hY y hy).1, (hY y0 hy0).2, fun z hz => (hZ z hz).2, (hZ z0 hz0).1, ?_, ?_⟩
  · rintro ⟨b, hb, hbM⟩
    have hbB : b ∈ B := (Finset.mem_filter.1 hb).1
    have hbne : b.Nonempty := by
      rcases Finset.eq_empty_or_nonempty b with h | h
      · exfalso
        subst h
        have hf := (Finset.mem_filter.1 hb).2 {z0} (hMBv z0 hz0) (Finset.empty_subset _)
        exact Finset.singleton_ne_empty z0 hf.symm
      · exact h
    have hmem : joinFace (∅ : Finset VA) b ∈ blockComplex A B MA MB :=
      (Struct.joinFace_mem_blockComplex A B MA MB _ _).2 ⟨hA.1, hbB, Or.inl (Finset.empty_inter _)⟩
    have hne : (joinFace (∅ : Finset VA) b).Nonempty := by
      rw [← Finset.card_pos, Glue.joinFace_eq_F2, F2.JoinChain.card_joinFace, Finset.card_empty,
        zero_add]
      exact hbne.card_pos
    have h1 := hL _ hmem hne
    rw [Link.link_blockComplex_facetB_good A B MA MB hA hB b hb hbM] at h1
    exact (Struct.isCM_of_isCM_join _ _ h1).1
  · rintro ⟨a, ha, haM⟩
    have haA : a ∈ A := (Finset.mem_filter.1 ha).1
    have hane : a.Nonempty := by
      rcases Finset.eq_empty_or_nonempty a with h | h
      · exfalso
        subst h
        have hf := (Finset.mem_filter.1 ha).2 {y0} (hMAv y0 hy0) (Finset.empty_subset _)
        exact Finset.singleton_ne_empty y0 hf.symm
      · exact h
    have hmem : joinFace a (∅ : Finset VB) ∈ blockComplex A B MA MB :=
      (Struct.joinFace_mem_blockComplex A B MA MB _ _).2 ⟨haA, hB.1, Or.inr (Finset.empty_inter _)⟩
    have hne : (joinFace a (∅ : Finset VB)).Nonempty := by
      rw [← Finset.card_pos, Glue.joinFace_eq_F2, F2.JoinChain.card_joinFace, Finset.card_empty,
        add_zero]
      exact hane.card_pos
    have h1 := hL _ hmem hne
    rw [Link.link_blockComplex_facetA_good A B MA MB hA hB a ha haM] at h1
    exact (Struct.isCM_of_isCM_join _ _ h1).2

/-- `p' + q' + 1 ≤ dim X ≤ p' + q' + 2`. -/
theorem blockLV_b (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1 ≤ dim (blockComplex A B MA MB) ∧
      dim (blockComplex A B MA MB) ≤ dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2 := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  have hAD0 : (∅ : Finset VA) ∈ induced A MAᶜ := Finset.mem_filter.2 ⟨hA.1, Finset.empty_subset _⟩
  have hBD0 : (∅ : Finset VB) ∈ induced B MBᶜ := Finset.mem_filter.2 ⟨hB.1, Finset.empty_subset _⟩
  have hd : dim (join (induced A MAᶜ) (induced B MBᶜ)) =
      dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1 := F2.JoinLinks.dim_join _ _ hAD0 hBD0
  have hgood := Struct.induced_blockComplex_good A B MA MB
  constructor
  · have hsub : join (induced A MAᶜ) (induced B MBᶜ) ⊆ blockComplex A B MA MB := by
      rw [← hgood]; exact Finset.filter_subset _ _
    have := d_dim_mono hsub
    omega
  · have := dim_le_of_isIndependent (blockComplex A B MA MB) (joinFace MA MB) hX
      (Struct.blockComplex_bad_independent A B MA MB hIA hIB)
    have h2 : dim (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) =
        dim (join (induced A MAᶜ) (induced B MBᶜ)) := by
      rw [hgood]
    have h3 : dim (blockComplex A B MA MB) ≤
        dim (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) + 1 := by
      convert this
    omega

/-- `LV(X) → X pure`. -/
theorem blockLV_c_pure_of_lowerVanishing (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    LowerVanishing (blockComplex A B MA MB) → IsPure (blockComplex A B MA MB) := by
  intro hLV
  exact F10.isPure_of_isCM _
    (Link.isCM_of_linksCM _ (Struct.blockComplex_isComplex A B MA MB hA hB) hL hLV)

/--
`dim lk_A(y) = d - q' - 2` for every `y ∈ MA` and `dim lk_B(z) = d - p' - 2` for every `z ∈ MB`. -/
theorem blockLV_c_dimEq (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB)) :
    (∀ y ∈ MA, dim (link A {y}) = dim (blockComplex A B MA MB) - dim (induced B MBᶜ) - 2) ∧
      ∀ z ∈ MB, dim (link B {z}) = dim (blockComplex A B MA MB) - dim (induced A MAᶜ) - 2 := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  have hAD0 : (∅ : Finset VA) ∈ induced A MAᶜ := Finset.mem_filter.2 ⟨hA.1, Finset.empty_subset _⟩
  have hBD0 : (∅ : Finset VB) ∈ induced B MBᶜ := Finset.mem_filter.2 ⟨hB.1, Finset.empty_subset _⟩
  constructor
  · intro y hy
    have hv := (d_sing_inl_mem A B MA MB hB.1 y).2 (hMAv y hy)
    have h1 := Link.dim_link_of_isPure _ hX hpure _ hv
    rw [← Struct.joinFace_singleton_left (VB := VB) y,
      Link.link_blockComplex_badA A B MA MB hA hB y hy] at h1
    have h0 : (∅ : Finset VA) ∈ link A {y} := by
      rw [Sphere.mem_link, Finset.empty_union]
      exact ⟨hA.1, Finset.disjoint_empty_left _, hMAv y hy⟩
    have h2 : dim (join (link A {y}) (induced B MBᶜ)) =
        dim (link A {y}) + dim (induced B MBᶜ) + 1 := F2.JoinLinks.dim_join _ _ h0 hBD0
    omega
  · intro z hz
    have hv := (d_sing_inr_mem A B MA MB hA.1 z).2 (hMBv z hz)
    have h1 := Link.dim_link_of_isPure _ hX hpure _ hv
    rw [← Struct.joinFace_singleton_right (VA := VA) z,
      Link.link_blockComplex_badB A B MA MB hA hB z hz] at h1
    have h0 : (∅ : Finset VB) ∈ link B {z} := by
      rw [Sphere.mem_link, Finset.empty_union]
      exact ⟨hB.1, Finset.disjoint_empty_left _, hMBv z hz⟩
    have h2 : dim (join (induced A MAᶜ) (link B {z})) =
        dim (induced A MAᶜ) + dim (link B {z}) + 1 := F2.JoinLinks.dim_join _ _ hAD0 h0
    omega

/-- if `X` is
connected, `X` is pure. -/
theorem blockLV_c_pure_of_connected (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    IsConnected (blockComplex A B MA MB) → IsPure (blockComplex A B MA MB) := by
  intro hc
  exact Link.isPure_of_isConnected _ (Struct.blockComplex_isComplex A B MA MB hA hB) hL hc

/-- if `AD` and `BD` both have a vertex, `X` is connected. -/
theorem blockLV_c_connected_both (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : HasVertex (induced A MAᶜ))
    (hBD : HasVertex (induced B MBᶜ)) : IsConnected (blockComplex A B MA MB) := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  obtain ⟨a0, ha0, ha0M⟩ := d_of_hasVertex hAD
  obtain ⟨b0, hb0, hb0M⟩ := d_of_hasVertex hBD
  apply d_isConnected_of_hub hX (toLex (Sum.inl a0))
  intro c
  obtain ⟨c', rfl⟩ : ∃ c' : VA ⊕ VB, toLex c' = c := ⟨ofLex c, rfl⟩
  rcases c' with a | b
  · intro hc
    have ha := (d_sing_inl_mem A B MA MB hB.1 a).1 hc
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (d_edge_lr A B MA MB ha0 hb0 (Or.inl ha0M)))
      (d_edge_rl A B MA MB ha hb0 (Or.inr hb0M))
  · intro hc
    have hb := (d_sing_inr_mem A B MA MB hA.1 b).1 hc
    exact Relation.ReflTransGen.single (d_edge_lr A B MA MB ha0 hb (Or.inl ha0M))

/-- if
`AD` has a vertex and `BD` has none, `X` is connected iff no `y ∈ MA` is an isolated vertex of `A`. -/
theorem blockLV_c_connected_iff_left (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : HasVertex (induced A MAᶜ))
    (hBD : ¬ HasVertex (induced B MBᶜ)) :
    IsConnected (blockComplex A B MA MB) ↔ ∀ y ∈ MA, ¬ IsIsolated A y := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  obtain ⟨a0, ha0, ha0M⟩ := d_of_hasVertex hAD
  obtain ⟨z0, hz0⟩ := hMB
  constructor
  · intro hc y hy hiso
    have hne : toLex (Sum.inl a0 : VA ⊕ VB) ≠ toLex (Sum.inl y) := by
      intro h
      simp only [toLex_inj, Sum.inl.injEq] at h
      subst h
      exact ha0M hy
    exact d_not_isConnected_of_facet (d_facet_inl A B MA MB hA hB hBD hy hiso)
      ((d_sing_inl_mem A B MA MB hB.1 a0).2 ha0) hne hc
  · intro hno
    have hgood : ∀ a : VA, ({a} : Finset VA) ∈ A → a ∉ MA →
        Relation.ReflTransGen
          (fun u w => ({u, w} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB)
          (toLex (Sum.inl a0)) (toLex (Sum.inl a)) := fun a ha haM =>
      Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (d_edge_lr A B MA MB ha0 (hMBv z0 hz0) (Or.inl ha0M)))
        (d_edge_rl A B MA MB ha (hMBv z0 hz0) (Or.inl haM))
    apply d_isConnected_of_hub hX (toLex (Sum.inl a0))
    intro c
    obtain ⟨c', rfl⟩ : ∃ c' : VA ⊕ VB, toLex c' = c := ⟨ofLex c, rfl⟩
    rcases c' with a | b
    · intro hc
      have ha := (d_sing_inl_mem A B MA MB hB.1 a).1 hc
      by_cases haM : a ∈ MA
      · have hn := hno a haM
        have hw : ∃ w : VA, w ≠ a ∧ ({a, w} : Finset VA) ∈ A := by
          by_contra hh
          simp only [not_exists, not_and] at hh
          exact hn ⟨ha, hh⟩
        obtain ⟨w, hwa, hw⟩ := hw
        have hwA : ({w} : Finset VA) ∈ A := hA.2 _ hw _
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        have hwM : w ∉ MA := fun hwM => hIA a haM w hwM hwa.symm hw
        exact (hgood w hwA hwM).tail (d_edge_ll A B MA MB hB.1
          (show ({w, a} : Finset VA) ∈ A by rw [Finset.pair_comm]; exact hw))
      · exact hgood a ha haM
    · intro hc
      have hb := (d_sing_inr_mem A B MA MB hA.1 b).1 hc
      exact Relation.ReflTransGen.single (d_edge_lr A B MA MB ha0 hb (Or.inl ha0M))

/-- if `BD` has a vertex and `AD` has none, `X` is connected iff no `z ∈ MB` is an isolated
vertex of `B`. -/
theorem blockLV_c_connected_iff_right (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : ¬ HasVertex (induced A MAᶜ))
    (hBD : HasVertex (induced B MBᶜ)) :
    IsConnected (blockComplex A B MA MB) ↔ ∀ z ∈ MB, ¬ IsIsolated B z := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  obtain ⟨b0, hb0, hb0M⟩ := d_of_hasVertex hBD
  obtain ⟨y0, hy0⟩ := hMA
  constructor
  · intro hc z hz hiso
    have hne : toLex (Sum.inr b0 : VA ⊕ VB) ≠ toLex (Sum.inr z) := by
      intro h
      simp only [toLex_inj, Sum.inr.injEq] at h
      subst h
      exact hb0M hz
    exact d_not_isConnected_of_facet (d_facet_inr A B MA MB hA hB hAD hz hiso)
      ((d_sing_inr_mem A B MA MB hA.1 b0).2 hb0) hne hc
  · intro hno
    have hgood : ∀ b : VB, ({b} : Finset VB) ∈ B → b ∉ MB →
        Relation.ReflTransGen
          (fun u w => ({u, w} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB)
          (toLex (Sum.inr b0)) (toLex (Sum.inr b)) := fun b hb hbM =>
      Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (d_edge_rl A B MA MB (hMAv y0 hy0) hb0 (Or.inr hb0M)))
        (d_edge_lr A B MA MB (hMAv y0 hy0) hb (Or.inr hbM))
    apply d_isConnected_of_hub hX (toLex (Sum.inr b0))
    intro c
    obtain ⟨c', rfl⟩ : ∃ c' : VA ⊕ VB, toLex c' = c := ⟨ofLex c, rfl⟩
    rcases c' with a | b
    · intro hc
      have ha := (d_sing_inl_mem A B MA MB hB.1 a).1 hc
      exact Relation.ReflTransGen.single (d_edge_rl A B MA MB ha hb0 (Or.inr hb0M))
    · intro hc
      have hb := (d_sing_inr_mem A B MA MB hA.1 b).1 hc
      by_cases hbM : b ∈ MB
      · have hn := hno b hbM
        have hw : ∃ w : VB, w ≠ b ∧ ({b, w} : Finset VB) ∈ B := by
          by_contra hh
          simp only [not_exists, not_and] at hh
          exact hn ⟨hb, hh⟩
        obtain ⟨w, hwb, hw⟩ := hw
        have hwB : ({w} : Finset VB) ∈ B := hB.2 _ hw _
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        have hwM : w ∉ MB := fun hwM => hIB b hbM w hwM hwb.symm hw
        exact (hgood w hwB hwM).tail (d_edge_rr A B MA MB hA.1
          (show ({w, b} : Finset VB) ∈ B by rw [Finset.pair_comm]; exact hw))
      · exact hgood b hb hbM

/-- if
neither `AD` nor `BD` has a vertex, `X` is the discrete set `M` (`{∅}` and the singletons of
`joinFace MA MB`) and `dim X = 0`. -/
theorem blockLV_c_discrete (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : ¬ HasVertex (induced A MAᶜ))
    (hBD : ¬ HasVertex (induced B MBᶜ)) :
    blockComplex A B MA MB =
        insert ∅ ((joinFace MA MB).image (fun v => ({v} : Finset (VA ⊕ₗ VB)))) ∧
      dim (blockComplex A B MA MB) = 0 := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  have hAsub := d_subset_of_noVertex hA hAD
  have hBsub := d_subset_of_noVertex hB hBD
  have hEq : blockComplex A B MA MB =
      insert ∅ ((joinFace MA MB).image (fun v => ({v} : Finset (VA ⊕ₗ VB)))) := by
    ext u
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hu
      obtain ⟨a, ha, b, hb, hc, rfl⟩ := (Struct.mem_blockComplex A B MA MB u).1 hu
      rcases hc with hc | hc
      · have ha0 : a = ∅ := by rw [Finset.inter_eq_left.2 (hAsub a ha)] at hc; exact hc
        subst ha0
        rcases d_eq_empty_or_singleton hB hIB hb (hBsub b hb) with h | ⟨z, hz, h⟩
        · subst h
          left
          rw [Glue.joinFace_eq_F2]
          exact F2.JoinChain.joinFace_empty
        · subst h
          right
          exact ⟨toLex (Sum.inr z), (Struct.mem_joinFace_iff MA MB _).2 (Or.inr ⟨z, hz, rfl⟩),
            (Struct.joinFace_singleton_right z).symm⟩
      · have hb0 : b = ∅ := by rw [Finset.inter_eq_left.2 (hBsub b hb)] at hc; exact hc
        subst hb0
        rcases d_eq_empty_or_singleton hA hIA ha (hAsub a ha) with h | ⟨y, hy, h⟩
        · subst h
          left
          rw [Glue.joinFace_eq_F2]
          exact F2.JoinChain.joinFace_empty
        · subst h
          right
          exact ⟨toLex (Sum.inl y), (Struct.mem_joinFace_iff MA MB _).2 (Or.inl ⟨y, hy, rfl⟩),
            (Struct.joinFace_singleton_left y).symm⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact hX.1
      · rcases (Struct.mem_joinFace_iff MA MB v).1 hv with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
        · exact (d_sing_inl_mem A B MA MB hB.1 y).2 (hMAv y hy)
        · exact (d_sing_inr_mem A B MA MB hA.1 z).2 (hMBv z hz)
  refine ⟨hEq, ?_⟩
  obtain ⟨y0, hy0⟩ := hMA
  have h1 := d_dim_le_of_card (Δ := blockComplex A B MA MB) (n := 1) (fun u hu => by
    rw [hEq, Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with h | ⟨v, _, h⟩
    · subst h; simp
    · subst h; simp)
  have h2 := d_card_le_dim ((d_sing_inl_mem A B MA MB hB.1 y0).2 (hMAv y0 hy0))
  simp only [Finset.card_singleton, Nat.cast_one] at h1 h2
  omega

end BLV

end F12.Dim
