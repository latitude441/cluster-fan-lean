/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Brg
public import Library.StepsJ.Lredacc1.Cand
public import Library.Base049.Main
public import Library.Steps.Flatid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace L85Cyc

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- The components of a coloured Coxeter system `(W, cs, χ)`, sorted by their models. `A` is a finite set of models; the model `a` is a finite
irreducible coloured Coxeter system `Q a`, and `W` has the components `(a, k)`, `k ∈ J a`, each of them a copy of `Q a`: `e a k` sends the nodes
of `Q a` to the nodes of the component `(a, k)` and keeps the Coxeter matrix and the colour. Different components have different nodes and no
edge between them, and every node of `W` lies in a component. -/
structure Blocks {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) where
  A : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  J : A → Type
  [finJ : ∀ a, Fintype (J a)]
  [decJ : ∀ a, DecidableEq (J a)]
  Q : A → CoxFactor
  e : ∀ a, J a → (Q a).B → B
  mat : ∀ a k i i', (Q a).M i i' = M (e a k i) (e a k i')
  col : ∀ a k i, (Q a).chi.colour i = χ.colour (e a k i)
  inj : ∀ a k i a' k' i', e a k i = e a' k' i' → (⟨a, k, i⟩ : Σ (a : A) (_ : J a), (Q a).B) = ⟨a', k', i'⟩
  cross : ∀ a k i a' k' i', (⟨a, k⟩ : Σ a, J a) ≠ ⟨a', k'⟩ → M (e a k i) (e a' k' i') = 2
  cov : ∀ b, ∃ a k i, e a k i = b

attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the vertex of `CPF(W)` that the vertex `v` of `CPF(Q a)` is in the component `(a, k)` -/
noncomputable def Blocks.emb (D : Blocks cs χ) (a : D.A) (k : D.J a) (v : CPFVtx (D.Q a).B) : CPFVtx B :=
  ⟨Finsupp.mapDomain (D.e a k) v.root, Finsupp.mapDomain (D.e a k) v.pt⟩

/-- `T` acts on the vertices of `CPF(W)` as `p ∘ F ∘ w`: on the component `(a, k)` first `F a k ∘ w a k`
(`F a k ∈ {S, SR}` of the component, `w a k` an element of its group), then the permutation `p`, which sends the vertex `v` of the component
`(a, k)` to the same vertex `v` of the component `(a, p a k)`. The values of `T` off the vertices of `CPF(W)` are free. -/
def IsPermuted (D : Blocks cs χ) (p : ∀ a, Equiv.Perm (D.J a)) (F : ∀ a, D.J a → Refl) (w : ∀ a, D.J a → (D.Q a).G)
    (T : CPFVtx B → CPFVtx B) : Prop :=
  ∀ a k, ∀ v ∈ verts (cpf (D.Q a).cs (D.Q a).chi),
    T (D.emb a k v) = D.emb a (p a k) (Tmap (D.Q a).chi (F a k) (w a k) v)

end Defs

/-- the orbit complex of `R^j ∘ u` on `CPF(Q)`, `j` a natural number. -/
noncomputable def Rot (Q : CoxFactor) (j : ℕ) (u : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)

/-- Let `W` be a finite Coxeter system with a colouring and `D` its components, `T` a permuted map. Suppose that for
each model `Q a`, for each `j` with `1 ≤ j` and `2 j ≤` (the number of copies of `Q a` in `W`), and each `u`, the rotation row `Rot(j, u)` of
`Q a` is pure and shellable. Then the orbit complex of `T` on `CPF(W)` is pure and shellable, and Cohen-Macaulay over `ℤ`. -/
def CYCRED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (D : Blocks cs χ) (p : ∀ a, Equiv.Perm (D.J a)) (F : ∀ a, D.J a → Refl) (w : ∀ a, D.J a → (D.Q a).G) (T : CPFVtx B → CPFVtx B),
    IsPermuted D p F w T →
    (∀ a, ∀ j : ℕ, 1 ≤ j → 2 * j ≤ Fintype.card (D.J a) → ∀ u : (D.Q a).G, SHL.Shellable (Rot (D.Q a) j u)) →
      SHL.Shellable (orbitC (cpf cs χ) T) ∧ IsCM (orbitC (cpf cs χ) T)

/-- **ROT**: every rotation row of every finite irreducible coloured Coxeter system is pure and shellable. a definition, not an axiom. -/
def ROT : Prop := ∀ (Q : CoxFactor) (j : ℕ), 1 ≤ j → ∀ u : Q.G, SHL.Shellable (Rot Q j u)

/-- every permuted map of every finite Coxeter system gives a pure, shellable, Cohen-Macaulay orbit
complex. a definition, not an axiom. -/
def PERM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (D : Blocks cs χ) (p : ∀ a, Equiv.Perm (D.J a)) (F : ∀ a, D.J a → Refl) (w : ∀ a, D.J a → (D.Q a).G) (T : CPFVtx B → CPFVtx B),
    IsPermuted D p F w T → SHL.Shellable (orbitC (cpf cs χ) T) ∧ IsCM (orbitC (cpf cs χ) T)

/-- The negative exponents are not lost: some power `R^N`, `N ≥ 1`, is the identity on the vertices of `CPF(Q)`, and the rows of `R^j ∘ u` and of
`R^(N m - j) ∘ u` (that is, of `R^(-j) ∘ u`) are pure and shellable together. -/
def NEGROW : Prop :=
  ∀ Q : CoxFactor, ∃ N : ℕ, 1 ≤ N ∧ (∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[N] v = v) ∧
    ∀ (j m : ℕ), j ≤ N * m → ∀ u : Q.G, SHL.Shellable (Rot Q j u) ↔ SHL.Shellable (Rot Q (N * m - j) u)

/-- Every finite Coxeter system with a colouring has components: with one copy of each model this is the decomposition into irreducible components. -/
def HASBLOCKS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∃ D : Blocks cs χ, ∀ a, Fintype.card (D.J a) = 1

def UNIT_L85CYC : Prop := CYCRED ∧ (PERM ↔ ROT) ∧ NEGROW ∧ HASBLOCKS

end L85Cyc

namespace HXL85CYC

open F1 F16 F2

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Cyc

variable {U : Type*} [LinearOrder U] {I : Type*} [DecidableEq I]

/-- the faces with all vertices over `D` -/
def ovr (Y : Finset (Finset U)) (κ : U → I) (D : Finset I) : Finset (Finset U) :=
  Y.filter fun s => ∀ v ∈ s, κ v ∈ D

/-- the part of `s` over `i` -/
def part (κ : U → I) (i : I) (s : Finset U) : Finset U := s.filter fun v => κ v = i

/-- the union of the first `r` images -/
def spread (T : U → U) (r : ℕ) (s : Finset U) : Finset U := (Finset.range r).biUnion fun k => s.image (T^[k])

theorem mem_part {κ : U → I} {i : I} {s : Finset U} {v : U} : v ∈ part κ i s ↔ v ∈ s ∧ κ v = i := by
  simp [part]

theorem mem_ovr {Y : Finset (Finset U)} {κ : U → I} {D : Finset I} {s : Finset U} :
    s ∈ ovr Y κ D ↔ s ∈ Y ∧ ∀ v ∈ s, κ v ∈ D := by simp [ovr]

theorem mem_spread {T : U → U} {r : ℕ} {s : Finset U} {v : U} :
    v ∈ spread T r s ↔ ∃ k < r, ∃ x ∈ s, T^[k] x = v := by simp [spread]

/-- What is used of the complex and the map. -/
structure Setup (Y : Finset (Finset U)) (κ : U → I) (π : Equiv.Perm I) (T : U → U) : Prop where
  cx : IsComplex Y
  join : ∀ s : Finset U, (∀ i, part κ i s ∈ Y) → s ∈ Y
  ovr : ∀ s ∈ Y, ∀ v ∈ s, κ (T v) = π (κ v)
  face : ∀ s ∈ Y, s.image T ∈ Y
  inj : ∀ s ∈ Y, ∀ t ∈ Y, ∀ v ∈ s, ∀ w ∈ t, T v = T w → v = w

variable {Y : Finset (Finset U)} {κ : U → I} {π : Equiv.Perm I} {T : U → U}

theorem Setup.iter_face (h : Setup Y κ π T) (k : ℕ) {s : Finset U} (hs : s ∈ Y) : s.image (T^[k]) ∈ Y := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have : s.image (T^[k+1]) = (s.image (T^[k])).image T := by
      rw [Finset.image_image, Function.iterate_succ']
    rw [this]
    exact h.face _ ih

theorem Setup.iter_ovr (h : Setup Y κ π T) (k : ℕ) {s : Finset U} (hs : s ∈ Y) {v : U} (hv : v ∈ s) :
    κ (T^[k] v) = (π ^ k) (κ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', h.ovr _ (h.iter_face k hs) _ (Finset.mem_image_of_mem _ hv), ih, pow_succ']
    rfl

theorem Setup.iter_inj (h : Setup Y κ π T) (k : ℕ) {s t : Finset U} (hs : s ∈ Y) (ht : t ∈ Y) {v w : U} (hv : v ∈ s)
    (hw : w ∈ t) (e : T^[k] v = T^[k] w) : v = w := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
    exact ih (h.inj _ (h.iter_face k hs) _ (h.iter_face k ht) _ (Finset.mem_image_of_mem _ hv) _
      (Finset.mem_image_of_mem _ hw) e)

theorem Setup.sub (h : Setup Y κ π T) {s t : Finset U} (hs : s ∈ Y) (ht : t ⊆ s) : t ∈ Y := h.cx.2 s hs t ht

section OneCycle

variable (h : Setup Y κ π T) (i : I) (r : ℕ) (hr : 0 < r) (hi : (π ^ r) i = i)
  (hd : ∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l)

/-- the cycle of `i` -/
def cyc (π : Equiv.Perm I) (i : I) (r : ℕ) : Finset I := (Finset.range r).image fun k => (π ^ k) i

include h hd in
theorem part_spread {s : Finset U} (hs : s ∈ ovr Y κ {i}) {k : ℕ} (hk : k < r) :
    part κ ((π ^ k) i) (spread T r s) = s.image (T^[k]) := by
  obtain ⟨hsY, hsi⟩ := mem_ovr.1 hs
  ext v
  rw [mem_part, mem_spread, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, hl, x, hx, rfl⟩, hv⟩
    rw [h.iter_ovr l hsY hx, Finset.mem_singleton.1 (hsi x hx)] at hv
    rw [hd l hl k hk hv]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨k, hk, x, hx, rfl⟩, by rw [h.iter_ovr k hsY hx, Finset.mem_singleton.1 (hsi x hx)]⟩

include h hr hd in
theorem part_zero {s : Finset U} (hs : s ∈ ovr Y κ {i}) : part κ i (spread T r s) = s := by
  have := part_spread h i r hd hs hr
  simpa using this

include h hd in
theorem spread_mem {s : Finset U} (hs : s ∈ ovr Y κ {i}) : spread T r s ∈ ovr Y κ (cyc π i r) := by
  obtain ⟨hsY, hsi⟩ := mem_ovr.1 hs
  have hk : ∀ v ∈ spread T r s, κ v ∈ cyc π i r := by
    intro v hv
    obtain ⟨k, hk, x, hx, rfl⟩ := mem_spread.1 hv
    rw [h.iter_ovr k hsY hx, Finset.mem_singleton.1 (hsi x hx)]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)
  refine mem_ovr.2 ⟨h.join _ fun j => ?_, hk⟩
  by_cases hj : j ∈ cyc π i r
  · obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hj
    rw [part_spread h i r hd hs (Finset.mem_range.1 hk')]
    exact h.iter_face k hsY
  · have : part κ j (spread T r s) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨hv', e⟩ := mem_part.1 hv
      exact hj (e ▸ hk v hv')
    rw [this]
    exact h.cx.1

include h in
theorem part_mem {t : Finset U} {D : Finset I} (ht : t ∈ ovr Y κ D) : part κ i t ∈ ovr Y κ {i} :=
  mem_ovr.2 ⟨h.sub (mem_ovr.1 ht).1 (Finset.filter_subset _ _), fun _ hv => Finset.mem_singleton.2 (mem_part.1 hv).2⟩

/-- an invariant face ovr the cycle is spread by its part ovr `i` -/
theorem inv_iter {t : Finset U} (hT : t.image T = t) (k : ℕ) : t.image (T^[k]) = t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ', ← Finset.image_image, ih, hT]

include h in
theorem part_iter {t : Finset U} (ht : t ∈ Y) (hT : t.image T = t) (k : ℕ) :
    part κ ((π ^ k) i) t = (part κ i t).image (T^[k]) := by
  ext v
  rw [mem_part, Finset.mem_image]
  constructor
  · rintro ⟨hv, e⟩
    rw [← inv_iter hT k] at hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [h.iter_ovr k ht hx] at e
    exact ⟨x, mem_part.2 ⟨hx, (π ^ k).injective e⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, e⟩ := mem_part.1 hx
    refine ⟨?_, by rw [h.iter_ovr k ht hx, e]⟩
    have := Finset.mem_image_of_mem (T^[k]) hx
    rwa [inv_iter hT k] at this

include h in
theorem spread_part {t : Finset U} (ht : t ∈ ovr Y κ (cyc π i r)) (hT : t.image T = t) : spread T r (part κ i t) = t := by
  obtain ⟨htY, hti⟩ := mem_ovr.1 ht
  ext v
  rw [mem_spread]
  constructor
  · rintro ⟨k, hk, x, hx, rfl⟩
    have := Finset.mem_image_of_mem (T^[k]) (mem_part.1 hx).1
    rwa [inv_iter hT k] at this
  · intro hv
    obtain ⟨k, hk, e⟩ := Finset.mem_image.1 (hti v hv)
    have : v ∈ part κ ((π ^ k) i) t := mem_part.2 ⟨hv, e.symm⟩
    rw [part_iter h i htY hT] at this
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 this
    exact ⟨k, Finset.mem_range.1 hk, x, hx, rfl⟩

include h hi in
theorem part_inv {t : Finset U} (ht : t ∈ Y) (hT : t.image T = t) : (part κ i t).image (T^[r]) = part κ i t := by
  rw [← part_iter h i ht hT, hi]

include h hr hi hd in
theorem spread_inv {s : Finset U} (hs : s ∈ ovr Y κ {i}) (hT : s.image (T^[r]) = s) :
    (spread T r s).image T = spread T r s := by
  have hsub : (spread T r s).image T ⊆ spread T r s := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨k, hk, x, hx, rfl⟩ := mem_spread.1 hw
    rw [mem_spread]
    by_cases hk' : k + 1 < r
    · exact ⟨k + 1, hk', x, hx, Function.iterate_succ_apply' _ _ _⟩
    · have : k + 1 = r := by omega
      refine ⟨0, hr, T^[r] x, ?_, ?_⟩
      · have := Finset.mem_image_of_mem (T^[r]) hx
        rwa [hT] at this
      · rw [← this, Function.iterate_succ_apply']; rfl
  refine Finset.eq_of_subset_of_card_le hsub (le_of_eq ?_)
  have hY := (mem_ovr.1 (spread_mem h i r hd hs)).1
  exact (Finset.card_image_of_injOn fun v hv w hw e => h.inj _ hY _ hY v hv w hw e).symm

theorem spread_mono {s t : Finset U} (hst : s ⊆ t) : spread T r s ⊆ spread T r t := by
  intro v hv
  obtain ⟨k, hk, x, hx, e⟩ := mem_spread.1 hv
  exact mem_spread.2 ⟨k, hk, x, hst hx, e⟩

theorem part_mono {s t : Finset U} (hst : s ⊆ t) : part κ i s ⊆ part κ i t := fun v hv =>
  mem_part.2 ⟨hst (mem_part.1 hv).1, (mem_part.1 hv).2⟩

theorem spread_ne {s : Finset U} (hr : 0 < r) (hs : s.Nonempty) : (spread T r s).Nonempty := by
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, mem_spread.2 ⟨0, hr, x, hx, rfl⟩⟩

theorem spread_empty : spread T r (∅ : Finset U) = ∅ := by
  ext v; simp [mem_spread]

include h hr hi hd in
/-- the atoms over a cycle are the spreads of the atoms of the return map -/
theorem atoms_cyc : atoms (ovr Y κ (cyc π i r)) T = (atoms (ovr Y κ {i}) (T^[r])).image (spread T r) := by
  ext t
  rw [OrbitApi.mem_atoms_iff, Finset.mem_image]
  constructor
  · rintro ⟨ht, hne, hT, hmin⟩
    have htY := (mem_ovr.1 ht).1
    have hsp := spread_part h i r ht hT
    refine ⟨part κ i t, OrbitApi.mem_atoms_iff.2 ⟨part_mem h i ht, ?_, part_inv h i r hi htY hT, ?_⟩, hsp⟩
    · by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he, spread_empty] at hsp
      exact hne.ne_empty hsp.symm
    · intro s hs hst hsne hsT
      have h1 := hmin (spread T r s) (spread_mem h i r hd hs) (by rw [← hsp]; exact spread_mono r hst)
        (spread_ne r hr hsne) (spread_inv h i r hr hi hd hs hsT)
      rw [← h1, part_zero h i r hr hd hs]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hne, hT, hmin⟩ := OrbitApi.mem_atoms_iff.1 hs
    refine ⟨spread_mem h i r hd hs, spread_ne r hr hne, spread_inv h i r hr hi hd hs hT, ?_⟩
    intro t ht hts htne htT
    have hsp := spread_part h i r ht htT
    have hp : part κ i t = s := by
      refine hmin _ (part_mem h i ht) ?_ ?_ (part_inv h i r hi (mem_ovr.1 ht).1 htT)
      · have := part_mono (κ := κ) i hts
        rwa [part_zero h i r hr hd hs] at this
      · by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, spread_empty] at hsp
        exact htne.ne_empty hsp.symm
    rw [← hsp, hp]

/-- the vertex map of the isomorphism -/
def spreadA (T : U → U) (r : ℕ) (a : AtomOf U) : AtomOf U := ⟨spread T r a.val⟩

theorem spread_union (A : Finset (AtomOf U)) :
    (A.image (spreadA T r)).biUnion AtomOf.val = spread T r (A.biUnion AtomOf.val) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_image, mem_spread, spreadA]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩
    obtain ⟨k, hk, x, hx, e⟩ := mem_spread.1 hv
    exact ⟨k, hk, x, ⟨a, ha, hx⟩, e⟩
  · rintro ⟨k, hk, x, ⟨a, ha, hx⟩, e⟩
    exact ⟨_, ⟨a, ha, rfl⟩, mem_spread.2 ⟨k, hk, x, hx, e⟩⟩

theorem mem_atomsA {Z : Finset (Finset U)} {S : U → U} {a : AtomOf U} :
    a ∈ (atoms Z S).map (AtomOf.emb U) ↔ a.val ∈ atoms Z S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hs
  · intro ha; exact ⟨a.val, ha, rfl⟩

include h hr hi hd in
/-- the orbit complex of the map on the join over a cycle is the image, under a vertex map that is one-to-one on the
atoms, of the orbit complex of the return map on one component. -/
theorem orbitC_cyc : orbitC (ovr Y κ (cyc π i r)) T = (orbitC (ovr Y κ {i}) (T^[r])).image (Finset.image (spreadA T r)) := by
  ext A
  rw [OrbitApi.mem_orbitC_iff, Finset.mem_image]
  have hat := atoms_cyc h i r hr hi hd
  constructor
  · rintro ⟨hA, hU⟩
    let A0 := ((atoms (ovr Y κ {i}) (T^[r])).map (AtomOf.emb U)).filter fun a => spreadA T r a ∈ A
    have hAA : A0.image (spreadA T r) = A := by
      ext c
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (Finset.mem_filter.1 ha).2
      · intro hc
        have h1 := mem_atomsA.1 (hA hc)
        rw [hat] at h1
        obtain ⟨s, hs, e⟩ := Finset.mem_image.1 h1
        have e' : spreadA T r ⟨s⟩ = c := by
          cases c; exact congrArg AtomOf.mk e
        exact ⟨⟨s⟩, Finset.mem_filter.2 ⟨mem_atomsA.2 hs, by rw [e']; exact hc⟩, e'⟩
    refine ⟨A0, OrbitApi.mem_orbitC_iff.2 ⟨Finset.filter_subset _ _, ?_⟩, hAA⟩
    rw [← hAA, spread_union] at hU
    have hU' : A0.biUnion AtomOf.val ⊆ spread T r (A0.biUnion AtomOf.val) := fun v hv =>
      mem_spread.2 ⟨0, hr, v, hv, rfl⟩
    refine mem_ovr.2 ⟨h.sub (mem_ovr.1 hU).1 hU', fun v hv => ?_⟩
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
    exact (mem_ovr.1 (OrbitApi.mem_atoms_iff.1 (mem_atomsA.1 (Finset.mem_filter.1 ha).1)).1).2 v hva
  · rintro ⟨A0, hA0, rfl⟩
    obtain ⟨hA, hU⟩ := OrbitApi.mem_orbitC_iff.1 hA0
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      rw [mem_atomsA, hat]
      exact Finset.mem_image_of_mem _ (mem_atomsA.1 (hA ha))
    · rw [spread_union]
      exact spread_mem h i r hd hU

include h hr hi hd in
theorem shell_cyc (hS : SHL.Shellable (orbitC (ovr Y κ {i}) (T^[r]))) : SHL.Shellable (orbitC (ovr Y κ (cyc π i r)) T) := by
  rw [orbitC_cyc h i r hr hi hd]
  refine (HXREDJAux.shellable_image (spreadA T r) _ ?_ hS).1
  have key : ∀ a : AtomOf U, a ∈ (orbitC (ovr Y κ {i}) (T^[r])).biUnion id → part κ i (spreadA T r a).val = a.val := by
    intro a ha
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
    exact part_zero h i r hr hd (OrbitApi.mem_atoms_iff.1 (mem_atomsA.1 ((OrbitApi.mem_orbitC_iff.1 hA).1 haA))).1
  intro a ha b hb e
  have e1 := key a ha
  rw [e, key b hb] at e1
  cases a; cases b; exact congrArg AtomOf.mk e1.symm

end OneCycle

section Split

variable (h : Setup Y κ π T)

include h in
/-- over two disjoint sets of components that the permutation keeps, the orbit complex is the join. -/
theorem shell_split (C D : Finset I) (hCD : Disjoint C D) (hC : ∀ i ∈ C, π i ∈ C) (hD : ∀ i ∈ D, π i ∈ D)
    (h1 : SHL.Shellable (orbitC (ovr Y κ C) T)) (h2 : SHL.Shellable (orbitC (ovr Y κ D) T)) :
    SHL.Shellable (orbitC (ovr Y κ (C ∪ D)) T) := by
  have hE : ∀ D : Finset I, ∅ ∈ ovr Y κ D := fun D => mem_ovr.2 ⟨h.cx.1, by simp⟩
  have hj := (HXREDJAux.orbj_B _ _ _ _ (hE C) (hE D) h1 h2).1
  let φ : U ⊕ₗ U → U := fun z => Sum.elim id id (ofLex z)
  have hφ : ∀ s t : Finset U, (F2.joinFace s t).image φ = s ∪ t := by
    intro s t
    ext v
    rw [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ((HXREDJAux.mem_inl' _ _ _).1 hz)
      · exact Or.inr ((HXREDJAux.mem_inr' _ _ _).1 hz)
    · rintro (hv | hv)
      · exact ⟨toLex (Sum.inl v), (HXREDJAux.mem_inl' _ _ _).2 hv, rfl⟩
      · exact ⟨toLex (Sum.inr v), (HXREDJAux.mem_inr' _ _ _).2 hv, rfl⟩
  have him : (F2.join (ovr Y κ C) (ovr Y κ D)).image (Finset.image φ) = ovr Y κ (C ∪ D) := by
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
      obtain ⟨hs, hsC⟩ := mem_ovr.1 hs
      obtain ⟨ht, htD⟩ := mem_ovr.1 ht
      rw [hφ]
      refine mem_ovr.2 ⟨h.join _ fun i => ?_, fun v hv => ?_⟩
      · by_cases hi : i ∈ C
        · refine h.sub hs fun v hv => ?_
          obtain ⟨hv', e⟩ := mem_part.1 hv
          rcases Finset.mem_union.1 hv' with hv' | hv'
          · exact hv'
          · exact absurd (e ▸ htD v hv') (Finset.disjoint_left.1 hCD hi)
        · refine h.sub ht fun v hv => ?_
          obtain ⟨hv', e⟩ := mem_part.1 hv
          rcases Finset.mem_union.1 hv' with hv' | hv'
          · exact absurd (e ▸ hsC v hv') hi
          · exact hv'
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (hsC v hv)
        · exact Finset.mem_union_right _ (htD v hv)
    · intro hs
      obtain ⟨hs, hsD⟩ := mem_ovr.1 hs
      refine ⟨F2.joinFace (s.filter fun v => κ v ∈ C) (s.filter fun v => κ v ∈ D), (HXREDJAux.mem_jn _ _ _).2
        ⟨_, mem_ovr.2 ⟨h.sub hs (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.1 hv).2⟩,
          _, mem_ovr.2 ⟨h.sub hs (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.1 hv).2⟩, rfl⟩, ?_⟩
      rw [hφ, ← Finset.filter_or]
      exact Finset.filter_true_of_mem fun v hv => Finset.mem_union.1 (hsD v hv)
  rw [← him]
  refine HXBRGAux.shellable_orbit_image _ (REDJ.sumMap T T) T φ
    {z | (∃ x, z = toLex (Sum.inl x) ∧ κ x ∈ C) ∨ (∃ x, z = toLex (Sum.inr x) ∧ κ x ∈ D)} ?_ ?_ ?_ ?_ hj
  · intro z hz v hv
    obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, rfl, (mem_ovr.1 hs).2 x ((HXREDJAux.mem_inl' _ _ _).1 hv)⟩
    · exact Or.inr ⟨y, rfl, (mem_ovr.1 ht).2 y ((HXREDJAux.mem_inr' _ _ _).1 hv)⟩
  · intro z hz v hv
    obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := (HXREDJAux.mem_inl' _ _ _).1 hv
      refine Or.inl ⟨T x, rfl, ?_⟩
      rw [h.ovr _ (mem_ovr.1 hs).1 _ hx]
      exact hC _ ((mem_ovr.1 hs).2 x hx)
    · have hx := (HXREDJAux.mem_inr' _ _ _).1 hv
      refine Or.inr ⟨T y, rfl, ?_⟩
      rw [h.ovr _ (mem_ovr.1 ht).1 _ hx]
      exact hD _ ((mem_ovr.1 ht).2 y hx)
  · rintro z (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩) z' (⟨x', rfl, hx'⟩ | ⟨x', rfl, hx'⟩) e
    · rw [show x = x' from e]
    · rw [show x = x' from e] at hx
      exact absurd hx' (Finset.disjoint_left.1 hCD hx)
    · rw [show x = x' from e] at hx
      exact absurd hx (Finset.disjoint_left.1 hCD hx')
    · rw [show x = x' from e]
  · intro z _ v _
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rfl

theorem shell_empty (T : U → U) : SHL.Shellable (orbitC ({∅} : Finset (Finset U)) T) := by
  have hat : atoms ({∅} : Finset (Finset U)) T = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨h1, h2, _⟩ := OrbitApi.mem_atoms_iff.1 hs
    exact h2.ne_empty (Finset.mem_singleton.1 h1)
  have : orbitC ({∅} : Finset (Finset U)) T = {∅} := by
    ext A
    rw [OrbitApi.mem_orbitC_iff, hat, Finset.map_empty, Finset.subset_empty]
    constructor
    · exact fun h => Finset.mem_singleton.2 h.1
    · intro hA
      obtain rfl := Finset.mem_singleton.1 hA
      exact ⟨rfl, by simp⟩
  rw [this]
  refine ⟨1, fun _ => ∅, one_pos, ?_, ?_, ?_⟩
  · intro S
    simp
  · intro i _
    rw [F16.Glue.dim_singleton_empty]; simp
  · intro i j hij hj; omega

include h in
/-- if the orbit complex of the return map on each component is shellable, then so is the whole orbit complex. -/
theorem shell_all [Fintype I]
    (hS : ∀ i, ∀ r, 0 < r → (π ^ r) i = i → (∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l) →
      SHL.Shellable (orbitC (ovr Y κ {i}) (T^[r]))) : SHL.Shellable (orbitC Y T) := by
  have main : ∀ n : ℕ, ∀ D : Finset I, D.card = n → (∀ i ∈ D, π i ∈ D) → SHL.Shellable (orbitC (ovr Y κ D) T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hn hD
      rcases D.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · have : ovr Y κ ∅ = {∅} := by
          ext s
          rw [mem_ovr, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hs⟩
            exact Finset.eq_empty_of_forall_notMem fun v hv => by simpa using hs v hv
          · rintro rfl; exact ⟨h.cx.1, by simp⟩
        rw [this]; exact shell_empty T
      · let r := Function.minimalPeriod π i
        have hper : i ∈ Function.periodicPts π :=
          Function.Injective.mem_periodicPts π.injective i
        have hr : 0 < r := Function.minimalPeriod_pos_of_mem_periodicPts hper
        have hpow : ∀ k, (π ^ k) i = π^[k] i := fun k => by rw [Equiv.Perm.iterate_eq_pow]
        have hri : (π ^ r) i = i := by rw [hpow]; exact Function.iterate_minimalPeriod
        have hd : ∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l := by
          intro k hk l hl e
          rw [hpow, hpow] at e
          exact Function.iterate_injOn_Iio_minimalPeriod hk hl e
        have hC : ∀ j ∈ cyc π i r, π j ∈ cyc π i r := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          rw [Finset.mem_range] at hk
          by_cases hk' : k + 1 < r
          · exact Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 hk', by rw [pow_succ']; rfl⟩
          · have : k + 1 = r := by omega
            refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 hr, ?_⟩
            have e : π ((π ^ k) i) = (π ^ (k + 1)) i := by rw [pow_succ']; rfl
            rw [e, this, hri]; rfl
        have hCD : cyc π i r ⊆ D := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          clear hj hk
          induction k with
          | zero => exact hi
          | succ k ihk => rw [pow_succ']; exact hD _ ihk
        have hiC : i ∈ cyc π i r := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hr, rfl⟩
        have hD' : ∀ j ∈ D \ cyc π i r, π j ∈ D \ cyc π i r := by
          intro j hj
          obtain ⟨hjD, hjC⟩ := Finset.mem_sdiff.1 hj
          refine Finset.mem_sdiff.2 ⟨hD j hjD, fun hc => hjC ?_⟩
          have hb : (cyc π i r).image π = cyc π i r :=
            Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hC)
              (le_of_eq (Finset.card_image_of_injective _ π.injective).symm)
          rw [← hb] at hc
          obtain ⟨j', hj', e⟩ := Finset.mem_image.1 hc
          rwa [π.injective e] at hj'
        have h1 := shell_cyc h i r hr hri hd (hS i r hr hri hd)
        have h2 := ih (D \ cyc π i r).card (by
          rw [← hn]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hCD ⟨i, hiC⟩)) _ rfl hD'
        have h3 := shell_split h _ _ Finset.disjoint_sdiff hC hD' h1 h2
        rwa [Finset.union_sdiff_of_subset hCD] at h3
  have hu : ovr Y κ Finset.univ = Y := by
    ext s; simp [mem_ovr]
  rw [← hu]
  exact main _ Finset.univ rfl fun _ _ => Finset.mem_univ _

end Split

end Cyc

end HXL85CYC

namespace HXL85CYC

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem orbitC_congr {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T T' : V → V)
    (h : ∀ s ∈ Y, ∀ v ∈ s, T v = T' v) : orbitC Y T = orbitC Y T' := by
  have ha : atoms Y T = atoms Y T' := by
    unfold atoms
    refine Finset.filter_congr fun s hs => ?_
    have e : ∀ t ∈ Y, t.image T = t.image T' := fun t ht => Finset.image_congr fun v hv => h t ht v hv
    rw [e s hs]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun t ht => ?_
    rw [e t ht]
  unfold orbitC
  rw [ha]

section Rot

variable (Q : CoxFactor)

/-- the vertices of `CPF(Q)` -/
abbrev VQ : Type := {v : CPFVtx Q.B // v ∈ verts (cpf Q.cs Q.chi)}

variable {Q}

/-- a map that is one-to-one from the vertices onto the vertices, as a permutation -/
noncomputable def mkP (f : CPFVtx Q.B → CPFVtx Q.B) (hf : Set.BijOn f ↑(verts (cpf Q.cs Q.chi)) ↑(verts (cpf Q.cs Q.chi))) :
    Equiv.Perm (VQ Q) :=
  Equiv.ofBijective (fun x => ⟨f x.1, hf.1 x.2⟩) ⟨fun x y e => Subtype.ext (hf.2.1 x.2 y.2 (congrArg Subtype.val e)), fun y => by
    obtain ⟨x, hx, e⟩ := hf.2.2 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩

theorem mkP_val (f : CPFVtx Q.B → CPFVtx Q.B) (hf) (x : VQ Q) : (mkP f hf x).1 = f x.1 := rfl

open Classical in
/-- a permutation of the vertices as a map of the whole vertex type -/
noncomputable def ext (g : Equiv.Perm (VQ Q)) (v : CPFVtx Q.B) : CPFVtx Q.B := if h : v ∈ verts (cpf Q.cs Q.chi) then (g ⟨v, h⟩).1 else v

theorem ext_of {g : Equiv.Perm (VQ Q)} {v : CPFVtx Q.B} (h : v ∈ verts (cpf Q.cs Q.chi)) : ext g v = (g ⟨v, h⟩).1 := dite_eq_left h

theorem ext_mem {g : Equiv.Perm (VQ Q)} {v : CPFVtx Q.B} (h : v ∈ verts (cpf Q.cs Q.chi)) : ext g v ∈ verts (cpf Q.cs Q.chi) := by
  rw [ext_of h]; exact (g ⟨v, h⟩).2

theorem ext_mul {g g' : Equiv.Perm (VQ Q)} {v : CPFVtx Q.B} (h : v ∈ verts (cpf Q.cs Q.chi)) : ext (g * g') v = ext g (ext g' v) := by
  rw [ext_of (ext_mem h), ext_of h, Equiv.Perm.mul_apply]; congr 2; exact Subtype.ext (ext_of h).symm

theorem vert_of {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) {v : CPFVtx Q.B} (hv : v ∈ s) : v ∈ verts (cpf Q.cs Q.chi) :=
  Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hv⟩, (F16.CpfApi.cpf_isComplex Q.cs Q.chi).2 s hs {v} (Finset.singleton_subset_iff.2 hv)⟩

/-- face-preserving -/
def Simp (g : Equiv.Perm (VQ Q)) : Prop := ∀ s ∈ cpf Q.cs Q.chi, s.image (ext g) ∈ cpf Q.cs Q.chi

theorem ext_injOn (g : Equiv.Perm (VQ Q)) : Set.InjOn (ext g) {v | v ∈ verts (cpf Q.cs Q.chi)} := by
  intro v hv w hw e
  rw [ext_of hv, ext_of hw] at e
  exact congrArg Subtype.val (g.injective (Subtype.ext e))

theorem image_ext_mul {g g' : Equiv.Perm (VQ Q)} {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (ext (g * g')) = (s.image (ext g')).image (ext g) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun v hv => ext_mul (vert_of hs hv)

theorem simp_mul {g g' : Equiv.Perm (VQ Q)} (h : Simp g) (h' : Simp g') : Simp (g * g') := fun s hs => by
  rw [image_ext_mul hs]; exact h _ (h' _ hs)

theorem simp_image {g : Equiv.Perm (VQ Q)} (h : Simp g) : (cpf Q.cs Q.chi).image (Finset.image (ext g)) = cpf Q.cs Q.chi := by
  refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 h) (le_of_eq (Finset.card_image_of_injOn ?_).symm)
  intro s hs t ht e
  exact (HXBRGAux.image_eq_iff_of_injOn (ext_injOn g) (fun v hv => vert_of hs hv) (fun v hv => vert_of ht hv)).1 e

theorem ext_one {v : CPFVtx Q.B} (h : v ∈ verts (cpf Q.cs Q.chi)) : ext (1 : Equiv.Perm (VQ Q)) v = v := by rw [ext_of h]; rfl

theorem simp_one : Simp (1 : Equiv.Perm (VQ Q)) := fun s hs => by
  have : s.image (ext (1 : Equiv.Perm (VQ Q))) = s.image id := Finset.image_congr fun v hv => ext_one (vert_of hs hv)
  rw [this, Finset.image_id]; exact hs

theorem simp_inv {g : Equiv.Perm (VQ Q)} (h : Simp g) : Simp g⁻¹ := fun s hs => by
  rw [← simp_image h] at hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
  rw [← image_ext_mul ht, inv_mul_cancel]
  exact simp_one t ht

theorem simp_zpow {g : Equiv.Perm (VQ Q)} (h : Simp g) (j : ℤ) : Simp (g ^ j) := by
  have hn : ∀ n : ℕ, Simp (g ^ n) := by
    intro n
    induction n with
    | zero => exact simp_one
    | succ n ih => rw [pow_succ]; exact simp_mul ih h
  cases j with
  | ofNat n => simpa using hn n
  | negSucc n => rw [zpow_negSucc]; exact simp_inv (hn _)

/-- shellability of the orbit complex of a permutation of the vertices -/
def Row (g : Equiv.Perm (VQ Q)) : Prop := SHL.Shellable (orbitC (cpf Q.cs Q.chi) (ext g))

theorem row_conj {g m : Equiv.Perm (VQ Q)} (hm : Simp m) (h : Row g) : Row (m * g * m⁻¹) := by
  unfold Row at h ⊢
  have := HXBRGAux.shellable_orbit_image _ (ext g) (ext (m * g * m⁻¹)) (ext m) {v | v ∈ verts (cpf Q.cs Q.chi)}
    (fun s hs v hv => vert_of hs hv) (fun s hs v hv => ext_mem (vert_of hs hv)) (ext_injOn m) (fun s hs v hv => by
      have hv := vert_of hs hv
      rw [← ext_mul hv, ← ext_mul hv, inv_mul_cancel_right]) h
  rwa [simp_image hm] at this

theorem row_iff {T : CPFVtx Q.B → CPFVtx Q.B} {g : Equiv.Perm (VQ Q)} (h : ∀ v (hv : v ∈ verts (cpf Q.cs Q.chi)), (g ⟨v, hv⟩).1 = T v) :
    Row g ↔ SHL.Shellable (orbitC (cpf Q.cs Q.chi) T) := by
  unfold Row
  rw [orbitC_congr _ (ext g) T fun s hs v hv => by rw [ext_of (vert_of hs hv), h]]

theorem act_bij (u : Q.G) : Set.BijOn (act Q.cs u) ↑(verts (cpf Q.cs Q.chi)) ↑(verts (cpf Q.cs Q.chi)) := by
  have hm : ∀ u : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), act Q.cs u v ∈ verts (cpf Q.cs Q.chi) := by
    intro u v hv
    have h1 : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (Finset.mem_filter.1 hv).2
    have h2 := F16.CpfApi.act_mem_cpf Q.cs Q.chi {v} h1 u
    exact vert_of h2 (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v))
  have hinv : ∀ (u : Q.G) v, act Q.cs u (act Q.cs u⁻¹ v) = v := fun u v => by
    simp only [act]
    rw [F16.Glue.geometricRepresentation_apply_inv_apply]
  refine ⟨hm u, ?_, fun v hv => ⟨act Q.cs u⁻¹ v, hm _ v hv, hinv u v⟩⟩
  intro v _ w _ e
  have := congrArg (act Q.cs u⁻¹) e
  have h2 := hinv u⁻¹
  rw [inv_inv] at h2
  rwa [h2, h2] at this

theorem fx_bij (F : Refl) : Set.BijOn (Fx Q.chi F) ↑(verts (cpf Q.cs Q.chi)) ↑(verts (cpf Q.cs Q.chi)) := (F44.jvtgt Q F).1.1

variable (Q) in
/-- `S` on the vertices -/
noncomputable def SP : Equiv.Perm (VQ Q) := mkP _ (fx_bij Refl.S)
variable (Q) in
/-- `S R` on the vertices -/
noncomputable def TP : Equiv.Perm (VQ Q) := mkP _ (fx_bij Refl.SR)
variable (Q) in
/-- `R` on the vertices -/
noncomputable def RP : Equiv.Perm (VQ Q) := SP Q * TP Q
/-- the group element `u` on the vertices -/
noncomputable def AP (u : Q.G) : Equiv.Perm (VQ Q) := mkP _ (act_bij u)

theorem SP_sq : SP Q * SP Q = 1 := Equiv.ext fun x => Subtype.ext ((F44.jvtgt Q Refl.S).2.2 x.1 x.2)
theorem TP_sq : TP Q * TP Q = 1 := Equiv.ext fun x => Subtype.ext ((F44.jvtgt Q Refl.SR).2.2 x.1 x.2)
theorem TP_eq : TP Q = SP Q * RP Q := by rw [RP, ← mul_assoc, SP_sq, one_mul]
theorem SP_AP (u : Q.G) : SP Q * AP u = AP u * SP Q := Equiv.ext fun x => Subtype.ext ((F44.jvtgt Q Refl.S).2.1 u x.1 x.2)
theorem TP_AP (u : Q.G) : TP Q * AP u = AP u * TP Q := Equiv.ext fun x => Subtype.ext ((F44.jvtgt Q Refl.SR).2.1 u x.1 x.2)
theorem AP_mul (u u' : Q.G) : AP (u * u') = AP u * AP u' := Equiv.ext fun x => Subtype.ext (by
  change act Q.cs (u * u') x.1 = act Q.cs u (act Q.cs u' x.1)
  simp only [act]
  rw [map_mul, Module.End.mul_apply])
theorem AP_one : AP (1 : Q.G) = 1 := Equiv.ext fun x => Subtype.ext (by
  change act Q.cs 1 x.1 = x.1
  simp only [act]
  rw [map_one, Module.End.one_apply])
theorem RP_AP (u : Q.G) : Commute (RP Q) (AP u) := by
  change RP Q * AP u = AP u * RP Q
  rw [RP, mul_assoc, TP_AP, ← mul_assoc, SP_AP, mul_assoc]
theorem RPz_AP (u : Q.G) (j : ℤ) : RP Q ^ j * AP u = AP u * RP Q ^ j := (RP_AP u).zpow_left j

/-- `R` of the library is `RP` -/
theorem RP_val (x : VQ Q) : (RP Q x).1 = Rx Q.chi x.1 := by
  have hv : Rx Q.chi x.1 ∈ verts (cpf Q.cs Q.chi) := by
    obtain ⟨h1, u, h2⟩ := (F16.CpfApi.singleton_mem_cpf Q.cs Q.chi x.1).1 (Finset.mem_filter.1 x.2).2
    have : ({Rx Q.chi x.1} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (F16.CpfApi.singleton_mem_cpf Q.cs Q.chi _).2
      ⟨(F49.BaseApi.tau_aPos16 Q.cs Q.chi).2.1 h1, _, rfl⟩
    exact vert_of this (Finset.mem_singleton_self _)
  exact (F44.jvtgt Q Refl.S).2.2 _ hv

theorem SP_inv : (SP Q)⁻¹ = SP Q := inv_eq_of_mul_eq_one_right SP_sq

/-- `S R^j S = R^(-j)` -/
theorem S_R_S (j : ℤ) : SP Q * RP Q ^ j * SP Q = RP Q ^ (-j) := by
  have h1 : SP Q * RP Q * (SP Q)⁻¹ = (RP Q)⁻¹ := by
    rw [← TP_eq, SP_inv]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [RP, mul_assoc, ← mul_assoc (SP Q), SP_sq, one_mul, TP_sq]
  have h2 := conj_zpow (i := j) (a := SP Q) (b := RP Q)
  rw [h1] at h2
  rw [SP_inv] at h2
  rw [← h2, inv_zpow, zpow_neg]

theorem SR_comm (j : ℤ) : SP Q * RP Q ^ j = RP Q ^ (-j) * SP Q := by
  rw [← S_R_S, mul_assoc _ (SP Q), SP_sq, mul_one]

theorem RS_comm (j : ℤ) : RP Q ^ j * SP Q = SP Q * RP Q ^ (-j) := by
  rw [SR_comm, neg_neg]

theorem simp_F (F : Refl) : Simp (mkP _ (fx_bij (Q := Q) F)) := fun s hs => by
  have h1 : s ⊆ verts (cpf Q.cs Q.chi) := fun v hv => vert_of hs hv
  have : s.image (ext (mkP _ (fx_bij (Q := Q) F))) = s.image (Fx Q.chi F) := Finset.image_congr fun v hv => ext_of (vert_of hs hv)
  rw [this]
  exact ((F44.jvtgt Q F).1.2 s h1).1 hs

theorem simp_S : Simp (SP Q) := simp_F Refl.S
theorem simp_R : Simp (RP Q) := simp_mul (simp_F Refl.S) (simp_F Refl.SR)
theorem simp_A (u : Q.G) : Simp (AP u) := fun s hs => by
  have : s.image (ext (AP u)) = s.image (act Q.cs u) := Finset.image_congr fun v hv => ext_of (vert_of hs hv)
  rw [this]
  exact F16.CpfApi.act_mem_cpf Q.cs Q.chi s hs u

/-- the reflection rows (the end theorem) -/
theorem row_S (u : Q.G) : Row (SP Q * AP u) :=
  (row_iff (T := Tmap Q.chi Refl.S u) fun _ _ => rfl).2 (SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi Refl.S u)
theorem row_T (u : Q.G) : Row (TP Q * AP u) :=
  (row_iff (T := Tmap Q.chi Refl.SR u) fun _ _ => rfl).2 (SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi Refl.SR u)

/-- the odd rows: `S R^j u` is conjugate to `S u` or `S R u` -/
theorem row_odd (j : ℤ) (u : Q.G) : Row (SP Q * RP Q ^ j * AP u) := by
  have key : ∀ (m k : ℤ), RP Q ^ (-m) * (SP Q * RP Q ^ k * AP u) * (RP Q ^ (-m))⁻¹ = SP Q * RP Q ^ (k + 2 * m) * AP u := by
    intro m k
    rw [← zpow_neg, neg_neg, mul_assoc, mul_assoc (SP Q * RP Q ^ k), ← RPz_AP, ← mul_assoc, ← mul_assoc, ← mul_assoc, RS_comm, neg_neg]
    congr 1
    rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add]
    congr 2; ring
  rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have := row_conj (simp_zpow simp_R (-m)) (row_S u)
    have e := key m 0
    rw [zpow_zero, mul_one, zero_add] at e
    rwa [e] at this
  · have := row_conj (simp_zpow simp_R (-m)) (row_T u)
    have e := key m 1
    rw [zpow_one, ← TP_eq, add_comm] at e
    rwa [e] at this

/-- the row of `u` alone: -/
theorem row_id (u : Q.G) : Row (AP u) := by
  classical
  rw [row_iff (T := act Q.cs u) fun _ _ => rfl]
  have hF := (FLAT.unitProof_FLATID Q.B Q.G Q.M Q.cs Q.irr Q.chi 1 le_rfl u).1
  set T : CPFVtx Q.B → CPFVtx Q.B := act Q.cs u with hTdef
  have hcx := F16.CpfApi.cpf_isComplex Q.cs Q.chi
  let g := F16.CoxeterSystem.geometricRepresentation Q.cs u
  have hfix : ∀ v : CPFVtx Q.B, T v = v ↔ g v.pt = v.pt := fun v =>
    ⟨fun h => congrArg CPFVtx.pt h, fun h => by rcases v with ⟨r, p⟩; exact congrArg (CPFVtx.mk r) h⟩
  have hatoms : ∀ s, s ∈ atoms (cpf Q.cs Q.chi) T ↔ ∃ v ∈ verts (cpf Q.cs Q.chi), T v = v ∧ s = {v} := by
    intro s
    unfold atoms
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hs, ⟨v, hv⟩, himg, hmin⟩
      have hvv := vert_of hs hv
      have hTv : T v ∈ s := himg ▸ Finset.mem_image_of_mem T hv
      have hTv' : T v = v := F16.CpfApi.cpf_root_injOn Q.cs Q.chi s hs _ hTv v hv rfl
      refine ⟨v, hvv, hTv', (hmin {v} (hcx.2 s hs {v} (Finset.singleton_subset_iff.2 hv)) (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v) (by rw [Finset.image_singleton, hTv'])).symm⟩
    · rintro ⟨v, hv, hTv, rfl⟩
      refine ⟨(Finset.mem_filter.1 hv).2, Finset.singleton_nonempty v, by rw [Finset.image_singleton, hTv], fun t _ hts htn _ => ?_⟩
      exact (Finset.subset_singleton_iff.1 hts).resolve_left htn.ne_empty
  let _ : LinearOrder (FUSS.FussVtx Q.B) := FUSS.FussVtx.linearOrder Q.B
  let φ : FUSS.FussVtx Q.B → AtomOf (CPFVtx Q.B) := fun v => ⟨{⟨v.root, v.pt⟩}⟩
  have hcol : ∀ s ∈ FLAT.rowPart Q.cs Q.chi 1 u, ∀ x ∈ s, x.colour = 1 := by
    intro s hs x hx
    simp only [FLAT.rowPart, Finset.mem_filter] at hs
    rw [HXFUSS.cpf_one Q.cs Q.chi] at hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hs.1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
    rfl
  have key : orbitC (cpf Q.cs Q.chi) T = (FLAT.rowPart Q.cs Q.chi 1 u).image (Finset.image φ) := by
    ext A
    unfold orbitC
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    simp only [FLAT.rowPart, Finset.mem_filter]
    constructor
    · rintro ⟨hA, hU⟩
      have hA' : ∀ a ∈ A, ∃ v ∈ verts (cpf Q.cs Q.chi), T v = v ∧ a = ⟨{v}⟩ := by
        intro a ha
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (hA ha)
        obtain ⟨v, hv, hTv, rfl⟩ := (hatoms s).1 hs
        exact ⟨v, hv, hTv, rfl⟩
      set t := A.biUnion AtomOf.val
      refine ⟨t.image fun v => (⟨v.root, 1, v.pt⟩ : FUSS.FussVtx Q.B), ⟨?_, ?_⟩, ?_⟩
      · rw [HXFUSS.cpf_one Q.cs Q.chi]
        exact Finset.mem_image_of_mem _ hU
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
        obtain ⟨w, hw, hTw, rfl⟩ := hA' a ha
        rw [Finset.mem_singleton] at hva
        subst hva
        exact (hfix v).1 hTw
      · rw [Finset.image_image]
        ext a
        constructor
        · intro ha
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
          obtain ⟨a, ha', hva⟩ := Finset.mem_biUnion.1 hv
          obtain ⟨w, _, _, rfl⟩ := hA' a ha'
          rw [Finset.mem_singleton] at hva
          subst hva
          exact ha'
        · intro ha
          obtain ⟨w, _, _, rfl⟩ := hA' a ha
          exact Finset.mem_image.2 ⟨w, Finset.mem_biUnion.2 ⟨_, ha, Finset.mem_singleton_self w⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hsfix⟩, rfl⟩
      rw [HXFUSS.cpf_one Q.cs Q.chi] at hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      rw [Finset.image_image]
      have hcomp : (φ ∘ fun v : CPFVtx Q.B => (⟨v.root, 1, v.pt⟩ : FUSS.FussVtx Q.B)) = fun v => (⟨{v}⟩ : AtomOf (CPFVtx Q.B)) := by
        funext v
        rfl
      rw [hcomp]
      constructor
      · intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
        exact mem_atomsA.2 ((hatoms _).2 ⟨v, vert_of ht hv, (hfix v).2 (hsfix _ (Finset.mem_image_of_mem _ hv)), rfl⟩)
      · have : (t.image fun v => (⟨{v}⟩ : AtomOf (CPFVtx Q.B))).biUnion AtomOf.val = t := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, hv⟩
            rw [Finset.mem_singleton.1 hv]
            exact hw
          · intro hv
            exact ⟨_, ⟨v, hv, rfl⟩, Finset.mem_singleton_self v⟩
        rw [this]
        exact ht
  rw [key]
  refine (HXREDJAux.shellable_image φ _ ?_ hF).1
  intro x hx y hy e
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨t, ht, hyt⟩ := Finset.mem_biUnion.1 hy
  have h1 := hcol s hs x hxs
  have h2 := hcol t ht y hyt
  have he' : (⟨x.root, x.pt⟩ : CPFVtx Q.B) = ⟨y.root, y.pt⟩ := Finset.singleton_injective (congrArg AtomOf.val e)
  rcases x with ⟨xr, xc, xp⟩
  rcases y with ⟨yr, yc, yp⟩
  simp only [CPFVtx.mk.injEq] at he'
  simp only at h1 h2
  rw [he'.1, he'.2, h1, h2]

/-- what is left: the positive exponents -/
theorem row_even (j : ℤ) (u : Q.G) (hR : ∀ k : ℕ, 0 < k → (k : ℤ) = |j| → SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[k] (act Q.cs u v))) :
    Row (RP Q ^ j * AP u) := by
  have hpos : ∀ k : ℕ, SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[k] (act Q.cs u v)) → Row (RP Q ^ (k : ℤ) * AP u) := by
    intro k hk
    refine (row_iff fun v hv => ?_).2 hk
    rw [zpow_natCast]
    change ((RP Q ^ k) (AP u ⟨v, hv⟩)).1 = _
    have : ∀ (k : ℕ) (x : VQ Q), ((RP Q ^ k) x).1 = (Rx Q.chi)^[k] x.1 := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [pow_succ', Function.iterate_succ_apply', ← ih]; exact RP_val _
    rw [this]; rfl
  rcases lt_trichotomy j 0 with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -j := ⟨(-j).toNat, Int.toNat_of_nonneg (by omega)⟩
    have h1 := hpos k (hR k (by omega) (by rw [abs_of_neg h]; exact hk))
    have h2 := row_conj simp_S h1
    rw [SP_inv, mul_assoc, mul_assoc, ← SP_AP, ← mul_assoc, ← mul_assoc, S_R_S, hk, neg_neg] at h2
    exact h2
  · rw [h, zpow_zero, one_mul]; exact row_id u
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg h.le⟩
    rw [← hk]
    exact hpos k (hR k (by omega) (by rw [abs_of_pos h]; exact hk))

/-- `F ∘ u` on the vertices -/
noncomputable def FP (F : Refl) (u : Q.G) : Equiv.Perm (VQ Q) := match F with
  | .S => SP Q * AP u
  | .SR => TP Q * AP u

theorem FP_val (F : Refl) (u : Q.G) (x : VQ Q) : (FP F u x).1 = Tmap Q.chi F u x.1 := by cases F <;> rfl

/-- the return map of a cycle: the product of `r` maps `F_k ∘ u_k`, the first one applied first -/
noncomputable def ret (F : ℕ → Refl) (u : ℕ → Q.G) : ℕ → Equiv.Perm (VQ Q)
  | 0 => 1
  | r + 1 => FP (F r) (u r) * ret F u r

theorem ret_form (F : ℕ → Refl) (u : ℕ → Q.G) (r : ℕ) :
    (Even r → ∃ (j : ℤ) (v : Q.G), 2 * |j| ≤ r ∧ ret F u r = RP Q ^ j * AP v) ∧
    (¬ Even r → ∃ (j : ℤ) (v : Q.G), 1 - (r : ℤ) ≤ 2 * j ∧ 2 * j ≤ r + 1 ∧ ret F u r = SP Q * RP Q ^ j * AP v) := by
  induction r with
  | zero => exact ⟨fun _ => ⟨0, 1, by simp, by simp [ret, AP_one]⟩, fun h => absurd Even.zero h⟩
  | succ r ih =>
    obtain ⟨e, he0, he1, hF⟩ : ∃ e : ℤ, 0 ≤ e ∧ e ≤ 1 ∧ FP (F r) (u r) = SP Q * RP Q ^ e * AP (u r) := by
      cases F r
      · exact ⟨0, by simp, by simp, by simp [FP]⟩
      · exact ⟨1, by simp, by simp, by rw [zpow_one, ← TP_eq]; rfl⟩
    constructor
    · intro h
      obtain ⟨j, v, h1, h2, h3⟩ := ih.2 (by intro h'; exact (Nat.not_even_iff_odd.2 h'.add_one) h)
      refine ⟨j - e, u r * v, ?_, ?_⟩
      · push_cast
        have : |j - e| ≤ ((r : ℤ) + 1) / 2 := abs_le.2 ⟨by omega, by omega⟩
        omega
      · rw [ret, hF, h3, AP_mul]
        calc SP Q * RP Q ^ e * AP (u r) * (SP Q * RP Q ^ j * AP v)
            = SP Q * RP Q ^ e * ((AP (u r) * SP Q) * RP Q ^ j) * AP v := by simp only [mul_assoc]
          _ = SP Q * RP Q ^ e * (SP Q * (AP (u r) * RP Q ^ j)) * AP v := by rw [← SP_AP]; simp only [mul_assoc]
          _ = (SP Q * RP Q ^ e * SP Q) * (RP Q ^ j * AP (u r)) * AP v := by rw [← RPz_AP]; simp only [mul_assoc]
          _ = (RP Q ^ (-e) * RP Q ^ j) * (AP (u r) * AP v) := by rw [S_R_S]; simp only [mul_assoc]
          _ = RP Q ^ (j - e) * (AP (u r) * AP v) := by rw [← zpow_add]; congr 2; ring
    · intro h
      have hr : Even r := by
        by_contra h'
        exact h (Nat.not_even_iff_odd.1 h').add_one
      obtain ⟨j, v, h1, h2⟩ := ih.1 hr
      have h1' := abs_le.1 (show |j| ≤ (r : ℤ) / 2 by omega)
      refine ⟨e + j, u r * v, ?_, ?_, ?_⟩
      · push_cast; omega
      · push_cast; omega
      · rw [ret, hF, h2, AP_mul]
        calc SP Q * RP Q ^ e * AP (u r) * (RP Q ^ j * AP v)
            = SP Q * RP Q ^ e * (AP (u r) * RP Q ^ j) * AP v := by simp only [mul_assoc]
          _ = SP Q * (RP Q ^ e * RP Q ^ j) * (AP (u r) * AP v) := by rw [← RPz_AP]; simp only [mul_assoc]
          _ = SP Q * RP Q ^ (e + j) * (AP (u r) * AP v) := by rw [← zpow_add]

theorem row_ret (F : ℕ → Refl) (u : ℕ → Q.G) (r : ℕ)
    (hR : ∀ k : ℕ, 0 < k → 2 * k ≤ r → ∀ v : Q.G, SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun x => (Rx Q.chi)^[k] (act Q.cs v x))) :
    Row (ret F u r) := by
  by_cases h : Even r
  · obtain ⟨j, v, h1, h2⟩ := (ret_form F u r).1 h
    rw [h2]
    exact row_even j v fun k hk hkj => hR k hk (by omega) v
  · obtain ⟨j, v, _, _, h2⟩ := (ret_form F u r).2 h
    rw [h2]
    exact row_odd j v

end Rot

end HXL85CYC

namespace HXL85CYC

open F1 F16 F18 L85Cyc

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

section Pres

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ)

/-- the components -/
abbrev Cmp : Type := Σ a, D.J a

/-- the vertex of a component in `CPF(W)` -/
noncomputable def em (i : Cmp D) (v : CPFVtx (D.Q i.1).B) : CPFVtx B := D.emb i.1 i.2 v

/-- the faces of one component -/
noncomputable abbrev cp (i : Cmp D) : Finset (Finset (CPFVtx (D.Q i.1).B)) := cpf (D.Q i.1).cs (D.Q i.1).chi

theorem data :
    (∀ i : Cmp D, ∀ x ∈ verts (cp D i), em D i x ∈ verts (cpf cs χ)) ∧
    (∀ v ∈ verts (cpf cs χ), ∃ i : Cmp D, ∃ x ∈ verts (cp D i), em D i x = v) ∧
    (∀ i : Cmp D, ∀ x ∈ verts (cp D i), ∀ i' : Cmp D, ∀ x' ∈ verts (cp D i'), em D i x = em D i' x' →
      (⟨i, x⟩ : Σ i : Cmp D, CPFVtx (D.Q i.1).B) = ⟨i', x'⟩) ∧
    (∀ (s : Finset (CPFVtx B)) (t : ∀ i : Cmp D, Finset (CPFVtx (D.Q i.1).B)), (∀ i, t i ⊆ verts (cp D i)) →
      (∀ v, v ∈ s ↔ ∃ i, ∃ x ∈ t i, em D i x = v) → (s ∈ cpf cs χ ↔ ∀ i, t i ∈ cp D i)) := by
  classical
  let r := Fintype.card (Cmp D)
  let ev : Fin r ≃ Cmp D := (Fintype.equivFin (Cmp D)).symm
  have hl : ∀ i : Cmp D, (D.Q i.1).M.IsLiftable fun b => cs.simple (D.e i.1 i.2 b) := by
    intro i b b'
    rw [D.mat i.1 i.2]
    exact cs.simple_mul_simple_pow _ _
  let pres : ParaPres B W := ⟨r, fun j => D.Q (ev j).1, 1, fun j => D.e (ev j).1 (ev j).2, fun j => (D.Q (ev j).1).cs.lift ⟨_, hl (ev j)⟩⟩
  obtain ⟨h1, h2, _⟩ := F49.prod_cpf cs χ pres (fun j i => (D.Q (ev j).1).cs.lift_apply_simple (hl (ev j)) i)
    (fun j i i' => D.mat _ _ i i') (fun j i => D.col _ _ i)
    (by
      rintro ⟨j, i⟩ ⟨j', i'⟩ e
      have h := D.inj _ _ _ _ _ _ e
      have hj : ev j = ev j' := congrArg (fun z : Σ (a : D.A) (_ : D.J a), (D.Q a).B => (⟨z.1, z.2.1⟩ : Cmp D)) h
      obtain rfl := ev.injective hj
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
      rw [h])
    (fun j j' i i' hj => D.cross _ _ _ _ _ _ fun e => hj (ev.injective e))
    (fun b => by
      obtain ⟨a, k, i, e⟩ := D.cov b
      have : ∀ c : Cmp D, ∀ i : (D.Q c.1).B, ∃ j, ∃ i' : (D.Q (ev j).1).B, D.e (ev j).1 (ev j).2 i' = D.e c.1 c.2 i := by
        intro c i
        obtain ⟨j, rfl⟩ := ev.surjective c
        exact ⟨j, i, rfl⟩
      obtain ⟨j, i', h⟩ := this ⟨a, k⟩ i
      exact ⟨j, i', h.trans e⟩)
  have hv : ∀ (j : Fin r) (x : CPFVtx (D.Q (ev j).1).B), x ∈ verts (cp D (ev j)) →
      (toLex (⟨j, x⟩ : Σ j : Fin pres.r, CPFVtx (pres.Q j).B) : PVtx pres) ∈ verts (cpfP pres) :=
    fun j x hx => (F49.ProdApi.mem_verts_cpfP (pres := pres) j x).2 hx
  refine ⟨fun i x hx => ?_, fun v hv' => ?_, fun i x hx i' x' hx' e => ?_, fun s t ht hs => ?_⟩
  · obtain ⟨j, rfl⟩ := ev.surjective i
    exact h1.1 (hv j x hx)
  · obtain ⟨z, hz, e⟩ := h1.2.2 hv'
    obtain ⟨⟨j, x⟩, rfl⟩ := toLex.surjective z
    exact ⟨ev j, x, (F49.ProdApi.mem_verts_cpfP (pres := pres) j x).1 hz, e⟩
  · obtain ⟨j, rfl⟩ := ev.surjective i
    obtain ⟨j', rfl⟩ := ev.surjective i'
    have h := h1.2.1 (hv j x hx) (hv j' x' hx') e
    have h' : (⟨j, x⟩ : Σ j : Fin pres.r, CPFVtx (pres.Q j).B) = ⟨j', x'⟩ := toLex.injective h
    obtain rfl : j = j' := congrArg Sigma.fst h'
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    rw [h']
  · let z : Finset (PVtx pres) := (Finset.univ.sigma fun j => t (ev j)).map toLex.toEmbedding
    have hz : ∀ (j : Fin r) (x : CPFVtx (D.Q (ev j).1).B), (toLex (⟨j, x⟩ : Σ j : Fin pres.r, CPFVtx (pres.Q j).B) : PVtx pres) ∈ z ↔ x ∈ t (ev j) := by
      intro j x
      constructor
      · intro h
        obtain ⟨y, hy, e⟩ := Finset.mem_map.1 h
        obtain rfl := toLex.injective e
        exact (Finset.mem_sigma.1 hy).2
      · intro h
        exact Finset.mem_map.2 ⟨_, Finset.mem_sigma.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
    have hzv : z ⊆ verts (cpfP pres) := by
      intro y hy
      obtain ⟨⟨j, x⟩, rfl⟩ := toLex.surjective y
      exact hv j x (ht _ ((hz j x).1 hy))
    have him : s = z.image fun x : PVtx pres => (⟨Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.root,
        Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.pt⟩ : CPFVtx B) := by
      ext v
      rw [hs, Finset.mem_image]
      constructor
      · rintro ⟨i, x, hx, rfl⟩
        obtain ⟨j, rfl⟩ := ev.surjective i
        exact ⟨_, (hz j x).2 hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨⟨j, x⟩, rfl⟩ := toLex.surjective y
        exact ⟨ev j, x, (hz j x).1 hy, rfl⟩
    rw [him, ← h2 z hzv]
    unfold cpfP
    rw [F18.mem_joinF_iff]
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := ev.surjective i
      obtain ⟨y, hy, hyz⟩ := h j
      have : t (ev j) = y := by
        ext x; rw [← hyz x, hz]
      rw [this]; exact hy
    · intro h j
      exact ⟨t (ev j), h (ev j), fun x => hz j x⟩

end Pres

end HXL85CYC

namespace HXL85CYC

open F1 F16 F18 L85Cyc

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

theorem vert_of' {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) {v : CPFVtx B} (hv : v ∈ s) : v ∈ verts (cpf cs χ) :=
  Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hv⟩, (F16.CpfApi.cpf_isComplex cs χ).2 s hs {v} (Finset.singleton_subset_iff.2 hv)⟩

theorem tmap_face (Q : CoxFactor) (F : Refl) (u : Q.G) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (Tmap Q.chi F u) ∈ cpf Q.cs Q.chi := by
  have h1 := simp_A u s hs
  have h2 := simp_F F _ h1
  have : (s.image (ext (AP u))).image (ext (mkP _ (fx_bij (Q := Q) F))) = s.image (Tmap Q.chi F u) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun v hv => ?_
    have hv := vert_of hs hv
    change ext _ (ext (AP u) v) = _
    rw [ext_of (ext_mem hv), mkP_val]
    change Fx Q.chi F (ext (AP u) v) = Fx Q.chi F (act Q.cs u v)
    rw [ext_of hv]; rfl
  rwa [this] at h2

theorem tmap_vert (Q : CoxFactor) (F : Refl) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi F u v ∈ verts (cpf Q.cs Q.chi) := by
  rw [← FP_val F u ⟨v, hv⟩]; exact (FP F u ⟨v, hv⟩).2

theorem tmap_inj (Q : CoxFactor) (F : Refl) (u : Q.G) {v w : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi))
    (hw : w ∈ verts (cpf Q.cs Q.chi)) (e : Tmap Q.chi F u v = Tmap Q.chi F u w) : v = w := by
  rw [← FP_val F u ⟨v, hv⟩, ← FP_val F u ⟨w, hw⟩] at e
  exact congrArg Subtype.val ((FP F u).injective (Subtype.ext e))

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ)

open Classical in
/-- the component of a vertex -/
noncomputable def comp (v : CPFVtx B) : Option (Cmp D) :=
  if h : ∃ i : Cmp D, ∃ x ∈ verts (cp D i), em D i x = v then some h.choose else none

theorem comp_em (i : Cmp D) {x : CPFVtx (D.Q i.1).B} (hx : x ∈ verts (cp D i)) : comp D (em D i x) = some i := by
  have h : ∃ i' : Cmp D, ∃ x' ∈ verts (cp D i'), em D i' x' = em D i x := ⟨i, x, hx, rfl⟩
  unfold comp
  rw [dite_eq_left h]
  obtain ⟨x', hx', e⟩ := h.choose_spec
  exact congrArg some (congrArg Sigma.fst ((data D).2.2.1 _ _ hx' _ _ hx e))

/-- the part of `s` in the component `i`, as a set of vertices of `CPF(Q i)` -/
noncomputable def pt (s : Finset (CPFVtx B)) (i : Cmp D) : Finset (CPFVtx (D.Q i.1).B) := (verts (cp D i)).filter fun x => em D i x ∈ s

theorem mem_pt {s : Finset (CPFVtx B)} {i : Cmp D} {x : CPFVtx (D.Q i.1).B} : x ∈ pt D s i ↔ x ∈ verts (cp D i) ∧ em D i x ∈ s := by
  simp [pt]

theorem mem_of_pt {s : Finset (CPFVtx B)} (hs : s ⊆ verts (cpf cs χ)) (v : CPFVtx B) : v ∈ s ↔ ∃ i, ∃ x ∈ pt D s i, em D i x = v := by
  constructor
  · intro hv
    obtain ⟨i, x, hx, rfl⟩ := (data D).2.1 v (hs hv)
    exact ⟨i, x, (mem_pt D).2 ⟨hx, hv⟩, rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    exact ((mem_pt D).1 hx).2

theorem face_iff {s : Finset (CPFVtx B)} (hs : s ⊆ verts (cpf cs χ)) : s ∈ cpf cs χ ↔ ∀ i, pt D s i ∈ cp D i :=
  (data D).2.2.2 s (pt D s) (fun _ => Finset.filter_subset _ _) (mem_of_pt D hs)

theorem em_face (i : Cmp D) {s : Finset (CPFVtx (D.Q i.1).B)} (hs : s ∈ cp D i) : s.image (em D i) ∈ cpf cs χ := by
  classical
  have hsv : s ⊆ verts (cp D i) := fun v hv => vert_of' _ _ hs hv
  refine ((data D).2.2.2 _ (fun j => if h : i = j then h ▸ s else ∅) (fun j => ?_) (fun v => ?_)).2 fun j => ?_
  · by_cases h : i = j
    · subst h; rw [dite_eq_left rfl]; exact hsv
    · rw [dite_eq_right h]; exact Finset.empty_subset _
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨i, x, by rw [dite_eq_left rfl]; exact hx, e⟩
    · rintro ⟨j, x, hx, e⟩
      by_cases h : i = j
      · subst h; rw [dite_eq_left rfl] at hx; exact ⟨x, hx, e⟩
      · rw [dite_eq_right h] at hx; simp at hx
  · by_cases h : i = j
    · subst h; rw [dite_eq_left rfl]; exact hs
    · rw [dite_eq_right h]; exact (F16.CpfApi.cpf_isComplex _ _).1

variable (p : ∀ a, Equiv.Perm (D.J a)) (F : ∀ a, D.J a → Refl) (w : ∀ a, D.J a → (D.Q a).G) (T : CPFVtx B → CPFVtx B)

/-- the permutation of the components (and of the extra value `none`) -/
def pm : Equiv.Perm (Option (Cmp D)) := (Equiv.sigmaCongrRight p).optionCongr

theorem pm_some (a : D.A) (k : D.J a) : pm D p (some ⟨a, k⟩) = some ⟨a, p a k⟩ := rfl

theorem pm_pow (a : D.A) (k : D.J a) (n : ℕ) : (pm D p ^ n) (some ⟨a, k⟩) = some ⟨a, (p a ^ n) k⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pm_some, pow_succ', Equiv.Perm.mul_apply]

variable {p F w T}

theorem setup (hT : IsPermuted D p F w T) : Setup (cpf cs χ) (comp D) (pm D p) T := by
  have hTe : ∀ (a : D.A) (k : D.J a) (x : CPFVtx (D.Q a).B), x ∈ verts (cp D ⟨a, k⟩) →
      T (em D ⟨a, k⟩ x) = em D ⟨a, p a k⟩ (Tmap (D.Q a).chi (F a k) (w a k) x) := fun a k x hx => hT a k x hx
  refine ⟨F16.CpfApi.cpf_isComplex cs χ, fun s hs => ?_, fun s hs v hv => ?_, fun s hs => ?_, fun s hs t ht v hv v' hv' e => ?_⟩
  · have hsv : s ⊆ verts (cpf cs χ) := fun v hv => vert_of' _ _ (hs (comp D v)) (mem_part.2 ⟨hv, rfl⟩)
    refine (face_iff D hsv).2 fun i => ?_
    have h1 := hs (some i)
    have h2 := (face_iff D (fun v hv => hsv (mem_part.1 hv).1)).1 h1 i
    have : pt D (part (comp D) (some i) s) i = pt D s i := by
      ext x
      rw [mem_pt, mem_pt, mem_part]
      constructor
      · rintro ⟨h, h', _⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, h', comp_em D i h⟩
    rwa [this] at h2
  · obtain ⟨⟨a, k⟩, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
    rw [hTe a k x hx, comp_em D _ hx, comp_em D ⟨a, p a k⟩ (tmap_vert _ _ _ hx), pm_some]
  · have hsv : s ⊆ verts (cpf cs χ) := fun v hv => vert_of' _ _ hs hv
    have hf := (face_iff D hsv).1 hs
    refine ((data D).2.2.2 _ (fun j : Cmp D => (pt D s ⟨j.1, (p j.1).symm j.2⟩).image
      (Tmap (D.Q j.1).chi (F j.1 ((p j.1).symm j.2)) (w j.1 ((p j.1).symm j.2)))) ?_ ?_).2 ?_
    · rintro ⟨a, k⟩ y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact tmap_vert _ _ _ ((mem_pt D).1 hx).1
    · intro v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨⟨a, k⟩, x, hx, rfl⟩ := (mem_of_pt D hsv v).1 hv
        refine ⟨⟨a, p a k⟩, Tmap (D.Q a).chi (F a k) (w a k) x, ?_, (hTe a k x ((mem_pt D).1 hx).1).symm⟩
        change _ ∈ (pt D s ⟨a, (p a).symm (p a k)⟩).image (Tmap (D.Q a).chi (F a ((p a).symm (p a k))) (w a ((p a).symm (p a k))))
        rw [(p a).symm_apply_apply k]
        exact Finset.mem_image_of_mem _ hx
      · rintro ⟨⟨a, k⟩, y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        refine ⟨_, ((mem_pt D).1 hx).2, ?_⟩
        rw [hTe _ _ _ ((mem_pt D).1 hx).1]
        change em D ⟨a, p a ((p a).symm k)⟩ _ = em D ⟨a, k⟩ _
        rw [(p a).apply_symm_apply k]
    · rintro ⟨a, k⟩
      exact tmap_face (D.Q a) _ _ (hf ⟨a, _⟩)
  · obtain ⟨⟨a, k⟩, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
    obtain ⟨⟨a', k'⟩, x', hx', rfl⟩ := (data D).2.1 v' (vert_of' _ _ ht hv')
    rw [hTe a k x hx, hTe a' k' x' hx'] at e
    have h := (data D).2.2.1 ⟨a, p a k⟩ _ (tmap_vert _ _ _ hx) ⟨a', p a' k'⟩ _ (tmap_vert _ _ _ hx') e
    have h1 : (⟨a, p a k⟩ : Cmp D) = ⟨a', p a' k'⟩ := congrArg Sigma.fst h
    obtain rfl : a = a' := congrArg Sigma.fst h1
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    obtain rfl := (p a).injective h1
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    rw [tmap_inj _ _ _ hx hx' h]

/-- the faces over one component are the faces of its own `CPF` -/
theorem ovr_one (i : Cmp D) : ovr (cpf cs χ) (comp D) {some i} = (cp D i).image (Finset.image (em D i)) := by
  ext s
  rw [mem_ovr, Finset.mem_image]
  constructor
  · rintro ⟨hs, hi⟩
    have hsv : s ⊆ verts (cpf cs χ) := fun v hv => vert_of' _ _ hs hv
    refine ⟨pt D s i, (face_iff D hsv).1 hs i, ?_⟩
    ext v
    rw [Finset.mem_image, mem_of_pt D hsv]
    constructor
    · rintro ⟨x, hx, e⟩; exact ⟨i, x, hx, e⟩
    · rintro ⟨j, x, hx, e⟩
      have h1 := hi _ ((mem_pt D).1 hx).2
      rw [comp_em D j ((mem_pt D).1 hx).1, Finset.mem_singleton, Option.some_inj] at h1
      subst h1
      exact ⟨x, hx, e⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨em_face D i hs, fun v hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [comp_em D i (vert_of' _ _ hs hx), Finset.mem_singleton]

theorem cycred (hT : IsPermuted D p F w T)
    (hR : ∀ a, ∀ j : ℕ, 1 ≤ j → 2 * j ≤ Fintype.card (D.J a) → ∀ u : (D.Q a).G, SHL.Shellable (Rot (D.Q a) j u)) :
    SHL.Shellable (orbitC (cpf cs χ) T) := by
  refine shell_all (setup D hT) fun i r hr hi hd => ?_
  cases i with
  | none =>
    have : ovr (cpf cs χ) (comp D) {none} = {∅} := by
      ext s
      rw [mem_ovr, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, h⟩
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨j, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
        have := h _ hv
        rw [comp_em D j hx] at this
        simp at this
      · rintro rfl; exact ⟨(F16.CpfApi.cpf_isComplex _ _).1, by simp⟩
    rw [this]; exact shell_empty _
  | some i =>
    obtain ⟨a, k⟩ := i
    have hk : (p a ^ r) k = k := by
      rw [pm_pow] at hi
      simpa using hi
    have hcard : r ≤ Fintype.card (D.J a) := by
      have := Fintype.card_le_of_injective (fun n : Fin r => (p a ^ n.1) k) fun n m e => Fin.ext (hd _ n.2 _ m.2 (by
        rw [pm_pow, pm_pow]
        change (p a ^ n.1) k = (p a ^ m.1) k at e
        rw [e]))
      simpa using this
    let F' : ℕ → Refl := fun n => F a ((p a ^ n) k)
    let w' : ℕ → (D.Q a).G := fun n => w a ((p a ^ n) k)
    have hit : ∀ n : ℕ, ∀ x (hx : x ∈ verts (cpf (D.Q a).cs (D.Q a).chi)),
        T^[n] (em D ⟨a, k⟩ x) = em D ⟨a, (p a ^ n) k⟩ (ret F' w' n ⟨x, hx⟩).1 := by
      intro n x hx
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        have := hT a ((p a ^ n) k) (ret F' w' n ⟨x, hx⟩).1 (ret F' w' n ⟨x, hx⟩).2
        refine this.trans ?_
        rw [pow_succ', Equiv.Perm.mul_apply, ret, Equiv.Perm.mul_apply, FP_val]
        rfl
    rw [ovr_one]
    have hrow := row_ret F' w' r fun j hj hj' v => hR a j hj (hj'.trans hcard) v
    refine HXBRGAux.shellable_orbit_image _ (ext (ret F' w' r)) _ (em D ⟨a, k⟩) {x | x ∈ verts (cpf (D.Q a).cs (D.Q a).chi)}
      (fun s hs v hv => vert_of hs hv) (fun s hs v hv => ext_mem (vert_of hs hv)) ?_ ?_ hrow
    · intro x hx y hy e
      have := (data D).2.2.1 ⟨a, k⟩ x hx ⟨a, k⟩ y hy e
      simpa using this
    · intro s hs v hv
      have hv := vert_of hs hv
      rw [hit r v hv, hk, ext_of hv]

theorem negrow : NEGROW := by
  intro Q
  have hN : 0 < orderOf (RP Q) := orderOf_pos _
  have hp : ∀ (k : ℕ) (x : VQ Q), ((RP Q ^ k) x).1 = (Rx Q.chi)^[k] x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', Function.iterate_succ_apply', ← ih]; exact RP_val _
  have hrow : ∀ (k : ℕ) (u : Q.G), Row (RP Q ^ (k : ℤ) * AP u) ↔ SHL.Shellable (Rot Q k u) := fun k u => row_iff fun v hv => by
    rw [zpow_natCast, Equiv.Perm.mul_apply, hp]; rfl
  refine ⟨orderOf (RP Q), hN, fun v hv => ?_, fun j m hj u => ?_⟩
  · have := hp (orderOf (RP Q)) ⟨v, hv⟩
    rw [pow_orderOf_eq_one] at this
    exact this.symm
  · have he : RP Q ^ (((orderOf (RP Q) * m - j : ℕ) : ℤ)) = RP Q ^ (-(j : ℤ)) := by
      rw [Nat.cast_sub hj, Nat.cast_mul, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_pow, one_mul, zpow_neg]
    have hc : ∀ j : ℤ, SP Q * (RP Q ^ j * AP u) * (SP Q)⁻¹ = RP Q ^ (-j) * AP u := by
      intro j
      rw [SP_inv, mul_assoc, mul_assoc, ← SP_AP, ← mul_assoc, ← mul_assoc, S_R_S]
    rw [← hrow, ← hrow, he]
    constructor
    · intro h
      have := row_conj simp_S h
      rwa [hc] at this
    · intro h
      have := row_conj simp_S h
      rwa [hc, neg_neg] at this

theorem cycred_all : CYCRED := by
  intro B W _ _ M _ _ cs χ D p F w T hT hR
  have h := cycred D hT hR
  exact ⟨h, HXSHCMAux.shellable_cm _ _ h⟩

end Main

end HXL85CYC

namespace HXL85CYC

open F1 F16 F18 L85Cyc

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

/-! ### The components exist -/

theorem hasBlocks : HASBLOCKS := by
  classical
  intro B W _ _ M _ _ cs χ
  let G := coxeterGraph M
  let p : G.ConnectedComponent → B → Prop := fun a b => G.connectedComponentMk b = a
  have adj : ∀ b b', M b b' ≠ 2 → b ≠ b' → G.Adj b b' := by
    intro b b' h hne
    change (coxeterGraph M).Adj b b'
    rw [coxeterGraph, SimpleGraph.fromRel_adj]; exact ⟨hne, .inl h⟩
  have hsp : ∀ a, HXBRGAux.Split (M := M) (p := p a) := by
    intro a b b' hb hb'
    by_contra h
    have hne : b ≠ b' := fun e => hb' (e ▸ hb)
    exact hb' ((SimpleGraph.ConnectedComponent.sound (adj b b' h hne).reachable.symm).trans hb)
  have hfin : ∀ a, Finite (HXBRGAux.restr M (p a)).Group := fun a => HXBRGAux.finite_restr cs (hsp a)
  have hirr : ∀ a, IsIrreducible (HXBRGAux.restr M (p a)) := by
    intro a
    obtain ⟨b0, hb0⟩ := a.exists_rep
    have hb0' : p a b0 := hb0
    have hw : ∀ (b b' : B) (w : G.Walk b b') (hb : p a b), ∃ hb' : p a b', (coxeterGraph (HXBRGAux.restr M (p a))).Reachable ⟨b, hb⟩ ⟨b', hb'⟩ := by
      intro b b' w
      induction w with
      | nil => intro hb; exact ⟨hb, SimpleGraph.Reachable.refl _⟩
      | @cons b c b' h w ih =>
        intro hb
        have hc : p a c := (SimpleGraph.ConnectedComponent.sound h.reachable.symm).trans hb
        obtain ⟨hb', hr⟩ := ih hc
        refine ⟨hb', SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr⟩
        have h1 : (coxeterGraph M).Adj b c := h
        rw [coxeterGraph, SimpleGraph.fromRel_adj] at h1 ⊢
        exact ⟨fun e => h1.1 (congrArg Subtype.val e), h1.2⟩
    have hne : Nonempty {b // p a b} := ⟨⟨b0, hb0'⟩⟩
    refine ⟨hne, ⟨fun x y => ?_⟩⟩
    have hxy : G.Reachable x.1 y.1 := SimpleGraph.ConnectedComponent.exact (x.2.trans y.2.symm)
    obtain ⟨w⟩ := hxy
    obtain ⟨_, h⟩ := hw _ _ w x.2
    exact h
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  refine ⟨{ A := G.ConnectedComponent, J := fun _ => Unit,
            Q := fun a => @CoxFactor.mk {b // p a b} inferInstance inferInstance (HXBRGAux.restr M (p a)) (HXBRGAux.restr M (p a)).Group inferInstance (hfin a)
              (HXBRGAux.restr M (p a)).toCoxeterSystem (HXBRGAux.chiR cs (hsp a) χ) (hirr a),
            e := fun a _ b => b.1, mat := fun a _ i i' => rfl, col := fun a _ i => rfl, inj := ?_, cross := ?_, cov := fun b => ⟨G.connectedComponentMk b, (), ⟨b, rfl⟩, rfl⟩ }, fun a => by simp⟩
  · rintro a ⟨⟩ ⟨b, hb⟩ a' ⟨⟩ ⟨b', hb'⟩ (rfl : b = b')
    obtain rfl : a = a' := hb.symm.trans hb'
    rfl
  · rintro a ⟨⟩ ⟨b, hb⟩ a' ⟨⟩ ⟨b', hb'⟩ hne
    refine hsp a b b' hb fun h => hne ?_
    obtain rfl : a' = a := hb'.symm.trans h
    rfl

/-! ### Each rotation row occurs -/

section Exists

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ)

/-- the permuted maps exist -/
theorem exists_T (p : ∀ a, Equiv.Perm (D.J a)) (F : ∀ a, D.J a → Refl) (w : ∀ a, D.J a → (D.Q a).G) : ∃ T, IsPermuted D p F w T := by
  classical
  let good : CPFVtx B → (Σ i : Cmp D, CPFVtx (D.Q i.1).B) → Prop := fun v z => z.2 ∈ verts (cp D z.1) ∧ em D z.1 z.2 = v
  let g : (Σ i : Cmp D, CPFVtx (D.Q i.1).B) → CPFVtx B := fun z => D.emb z.1.1 (p z.1.1 z.1.2) (Tmap (D.Q z.1.1).chi (F z.1.1 z.1.2) (w z.1.1 z.1.2) z.2)
  refine ⟨fun v => if h : ∃ z, good v z then g h.choose else v, fun a k v hv => ?_⟩
  have h : ∃ z, good (D.emb a k v) z := ⟨⟨⟨a, k⟩, v⟩, hv, rfl⟩
  simp only
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have h3 := (data D).2.2.1 _ _ h1 ⟨a, k⟩ v hv h2
  have h4 : h.choose = ⟨⟨a, k⟩, v⟩ := h3
  rw [h4]

/-- the row of one cycle that holds all copies is pure and shellable only if the return row is -/
theorem shell_back {U : Type*} [LinearOrder U] {I : Type*} [DecidableEq I] {Y : Finset (Finset U)} {κ : U → I} {π : Equiv.Perm I} {T : U → U} (h : Setup Y κ π T) (i : I) (r : ℕ) (hr : 0 < r)
    (hi : (π ^ r) i = i) (hd : ∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l) (hall : ∀ s ∈ Y, ∀ v ∈ s, κ v ∈ cyc π i r) (hS : SHL.Shellable (orbitC Y T)) :
    SHL.Shellable (orbitC (ovr Y κ {i}) (T^[r])) := by
  classical
  have hY : ovr Y κ (cyc π i r) = Y := by ext s; rw [mem_ovr]; exact ⟨fun h => h.1, fun h => ⟨h, hall s h⟩⟩
  have e := orbitC_cyc h i r hr hi hd
  rw [hY] at e
  set K := orbitC (ovr Y κ {i}) (T^[r]) with hK
  have key : ∀ a : AtomOf U, a ∈ K.biUnion id → part κ i (spreadA T r a).val = a.val := by
    intro a ha
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
    exact part_zero h i r hr hd (OrbitApi.mem_atoms_iff.1 (mem_atomsA.1 ((OrbitApi.mem_orbitC_iff.1 hA).1 haA))).1
  let ψ : AtomOf U → AtomOf U := fun a => ⟨part κ i a.val⟩
  have hψ : ∀ a ∈ K.biUnion id, ψ (spreadA T r a) = a := fun a ha => by
    have := key a ha; cases a; exact congrArg AtomOf.mk this
  have hback : (orbitC Y T).image (Finset.image ψ) = K := by
    rw [e, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := K)]
    refine Finset.image_congr fun A hA => ?_
    change (A.image (spreadA T r)).image ψ = A
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr fun a ha => hψ a (Finset.mem_biUnion.2 ⟨A, hA, ha⟩)
  rw [← hback]
  refine (HXREDJAux.shellable_image ψ _ ?_ hS).1
  have hmem : ∀ b ∈ (orbitC Y T).biUnion id, ∃ a ∈ K.biUnion id, spreadA T r a = b := by
    intro b hb
    obtain ⟨A, hA, hbA⟩ := Finset.mem_biUnion.1 hb
    rw [e] at hA
    obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hbA
    exact ⟨a, Finset.mem_biUnion.2 ⟨A0, hA0, ha⟩, rfl⟩
  intro b hb b' hb' h1
  obtain ⟨a, ha, rfl⟩ := hmem b hb
  obtain ⟨a', ha', rfl⟩ := hmem b' hb'
  rw [hψ a ha, hψ a' ha'] at h1
  rw [h1]

end Exists

section Copies

variable (Q : CoxFactor) (r : ℕ) [NeZero r]

/-- the Coxeter matrix of `r` copies of `Q` -/
def copM : CoxeterMatrix (ZMod r × Q.B) where
  M := Matrix.of fun x y => if x.1 = y.1 then Q.M x.2 y.2 else 2
  isSymm := Matrix.IsSymm.ext fun x y => by
    simp only [Matrix.of_apply]
    by_cases h : x.1 = y.1
    · rw [ite_eq_left h, ite_eq_left h.symm, Q.M.symmetric]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  diagonal x := by simp
  off_diagonal x y h := by
    simp only [Matrix.of_apply]
    by_cases h1 : x.1 = y.1
    · rw [ite_eq_left h1]; exact Q.M.off_diagonal _ _ fun e => h (Prod.ext h1 e)
    · rw [ite_eq_right h1]; norm_num

theorem copM_same (k : ZMod r) (b b' : Q.B) : copM Q r (k, b) (k, b') = Q.M b b' := by change (if k = k then _ else _) = _; simp
theorem copM_diff {k k' : ZMod r} (h : k ≠ k') (b b' : Q.B) : copM Q r (k, b) (k', b') = 2 := by change (if k = k' then _ else _) = _; simp [h]

theorem comm_of_two {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {b b' : B} (h : M b b' = 2) : Commute (cs.simple b) (cs.simple b') := by
  have h1 := cs.simple_mul_simple_pow b b'
  rw [h, pow_two] at h1
  have h2 : (cs.simple b * cs.simple b')⁻¹ = cs.simple b * cs.simple b' := inv_eq_of_mul_eq_one_left h1
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
  exact h2.symm

/-- the copy `k` of the group -/
noncomputable def copI (k : ZMod r) : Q.G →* (copM Q r).Group :=
  Q.cs.lift ⟨fun b => (copM Q r).toCoxeterSystem.simple (k, b), fun b b' => by rw [← copM_same Q r k b b']; exact (copM Q r).toCoxeterSystem.simple_mul_simple_pow _ _⟩

theorem copI_simple (k : ZMod r) (b : Q.B) : copI Q r k (Q.cs.simple b) = (copM Q r).toCoxeterSystem.simple (k, b) := Q.cs.lift_apply_simple _ _

theorem copI_comm {k k' : ZMod r} (h : k ≠ k') (x y : Q.G) : Commute (copI Q r k x) (copI Q r k' y) := by
  have h1 : ∀ b, ∀ y, Commute (copI Q r k (Q.cs.simple b)) (copI Q r k' y) := by
    intro b y
    refine Q.cs.simple_induction (p := fun y => Commute (copI Q r k (Q.cs.simple b)) (copI Q r k' y)) y (fun b' => ?_) ?_ fun u v hu hv => ?_
    · rw [copI_simple, copI_simple]; exact comm_of_two _ (copM_diff Q r h b b')
    · rw [map_one]; exact Commute.one_right _
    · rw [map_mul]; exact hu.mul_right hv
  refine Q.cs.simple_induction (p := fun x => Commute (copI Q r k x) (copI Q r k' y)) x (fun b => h1 b y) ?_ fun u v hu hv => ?_
  · rw [map_one]; exact Commute.one_left _
  · rw [map_mul]; exact hu.mul_left hv

theorem cop_finite : Finite (copM Q r).Group := by
  let f : (ZMod r → Q.G) →* (copM Q r).Group := MonoidHom.noncommPiCoprod (fun k => copI Q r k) fun k k' h x y => copI_comm Q r h x y
  refine Finite.of_surjective f fun g => ?_
  refine (copM Q r).toCoxeterSystem.simple_induction (p := fun g => ∃ a, f a = g) g (fun ⟨k, b⟩ => ?_) ⟨1, map_one f⟩ ?_
  · refine ⟨Pi.mulSingle k (Q.cs.simple b), ?_⟩
    rw [← copI_simple]; exact MonoidHom.noncommPiCoprod_mulSingle _ _ _
  · rintro u v ⟨a, rfl⟩ ⟨a', rfl⟩; exact ⟨a * a', map_mul f a a'⟩

/-- the colouring of the copies -/
noncomputable def copX : Bicolouring (copM Q r).toCoxeterSystem where
  colour x := Q.chi.colour x.2
  comm := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ h
    by_cases hk : k = k'
    · subst hk
      have := (Q.chi.comm b b' h).map (copI Q r k)
      rwa [copI_simple, copI_simple] at this
    · exact comm_of_two _ (copM_diff Q r hk b b')

/-- the copies as components -/
@[reducible] noncomputable def copD : Blocks (copM Q r).toCoxeterSystem (copX Q r) where
  A := Unit
  J := fun _ => ZMod r
  finJ := fun _ => ZMod.fintype r
  Q := fun _ => Q
  e := fun _ k b => (k, b)
  mat := fun _ k b b' => (copM_same Q r k b b').symm
  col := fun _ _ _ => rfl
  inj := by rintro ⟨⟩ k b ⟨⟩ k' b' e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; rfl
  cross := by rintro ⟨⟩ k b ⟨⟩ k' b' h; exact copM_diff Q r (fun e => h (by rw [e])) b b'
  cov := fun x => ⟨(), x.1, x.2, rfl⟩

end Copies

/-- `R^j ∘ u` is the return map of `2 j` copies -/
theorem ret_rot {Q : CoxFactor} (u : Q.G) (m : ℕ) (hm : 1 ≤ m) :
    ret (fun n => if n % 2 = 0 then Refl.SR else Refl.S) (fun n => if n = 0 then u else 1) (2 * m) = RP Q ^ m * AP u := by
  have step : ∀ m : ℕ, ret (fun n => if n % 2 = 0 then Refl.SR else Refl.S) (fun n => if n = 0 then u else 1) (2 * (m + 1)) =
      RP Q * (AP (if m = 0 then u else 1) * ret (fun n => if n % 2 = 0 then Refl.SR else Refl.S) (fun n => if n = 0 then u else 1) (2 * m)) := by
    intro m
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ret, ret]
    have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    have h2 : 2 * m % 2 = 0 := by omega
    have h3 : (2 * m = 0) = (m = 0) := by apply propext; omega
    simp only [h1, h2, h3, ite_true, ite_false, FP, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [AP_one, mul_one, RP, mul_assoc, mul_assoc]
  induction m with
  | zero => omega
  | succ m ih =>
    rw [step]
    by_cases h : m = 0
    · subst h; simp [ret]
    · rw [ih (by omega), ite_eq_right h, AP_one, one_mul, pow_succ', mul_assoc]

theorem rot_of_perm (hP : PERM) : ROT := by
  classical
  intro Q j hj u
  have : NeZero (2 * j) := ⟨by omega⟩
  have hfin := cop_finite Q (2 * j)
  let p : ∀ a, Equiv.Perm ((copD Q (2 * j)).J a) := fun _ => (show Equiv.Perm (ZMod (2 * j)) from Equiv.addRight (1 : ZMod (2 * j)))
  let F : ∀ a, (copD Q (2 * j)).J a → Refl := fun _ k => if (k : ZMod (2 * j)).val % 2 = 0 then Refl.SR else Refl.S
  let w : ∀ a, (copD Q (2 * j)).J a → ((copD Q (2 * j)).Q a).G := fun _ k => if (k : ZMod (2 * j)).val = 0 then u else (1 : Q.G)
  obtain ⟨T, hT⟩ := exists_T (copD Q (2 * j)) p F w
  have hall := (hP _ _ _ _ _ (copD Q (2 * j)) p F w T hT).1
  have hS := setup (copD Q (2 * j)) hT
  have hpow : ∀ n : ℕ, ((p ()) ^ n) (0 : ZMod (2 * j)) = (n : ZMod (2 * j)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; change (n : ZMod (2 * j)) + 1 = _; push_cast; rfl
  have hπ : ∀ n : ℕ, (pm (copD Q (2 * j)) p ^ n) (some ⟨(), (0 : ZMod (2 * j))⟩) = some ⟨(), (n : ZMod (2 * j))⟩ := fun n => by rw [pm_pow, hpow]
  have hval : ∀ n < 2 * j, ((n : ℕ) : ZMod (2 * j)).val = n := fun n hn => ZMod.val_natCast_of_lt hn
  have hi : (pm (copD Q (2 * j)) p ^ (2 * j)) (some ⟨(), (0 : ZMod (2 * j))⟩) = some ⟨(), (0 : ZMod (2 * j))⟩ := by rw [hπ, ZMod.natCast_self]
  have hd : ∀ k < 2 * j, ∀ l < 2 * j, (pm (copD Q (2 * j)) p ^ k) (some ⟨(), (0 : ZMod (2 * j))⟩) = (pm (copD Q (2 * j)) p ^ l) (some ⟨(), (0 : ZMod (2 * j))⟩) → k = l := by
    intro k hk l hl e
    rw [hπ, hπ] at e
    have e1 : ((k : ℕ) : ZMod (2 * j)) = l := by
      have := Option.some_injective _ e
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this; exact this
    rw [← hval k hk, ← hval l hl, e1]
  have hback := shell_back hS (some ⟨(), (0 : ZMod (2 * j))⟩) (2 * j) (by omega) hi hd (fun s hs v hv => by
    obtain ⟨⟨⟨⟩, k⟩, x, hx, rfl⟩ := (data (copD Q (2 * j))).2.1 v (vert_of' _ _ hs hv)
    rw [comp_em (copD Q (2 * j)) _ hx]
    refine Finset.mem_image.2 ⟨(k : ZMod (2 * j)).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [hπ]; simp) hall
  -- the row of the first copy
  have hit : ∀ n ≤ 2 * j, ∀ x (hx : x ∈ verts (cpf Q.cs Q.chi)), T^[n] (em (copD Q (2 * j)) ⟨(), (0 : ZMod (2 * j))⟩ x) =
      em (copD Q (2 * j)) ⟨(), ((n : ℕ) : ZMod (2 * j))⟩ (ret (fun n => if n % 2 = 0 then Refl.SR else Refl.S) (fun n => if n = 0 then u else 1) n ⟨x, hx⟩).1 := by
    intro n hn x hx
    induction n with
    | zero =>
      rw [show ((0 : ℕ) : ZMod (2 * j)) = 0 from Nat.cast_zero]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have h1 := hT () ((n : ℕ) : ZMod (2 * j)) _ (ret (fun n => if n % 2 = 0 then Refl.SR else Refl.S) (fun n => if n = 0 then u else 1) n ⟨x, hx⟩).2
      refine h1.trans ?_
      have h2 : p () ((n : ℕ) : ZMod (2 * j)) = ((n + 1 : ℕ) : ZMod (2 * j)) := by change (n : ZMod (2 * j)) + 1 = _; push_cast; rfl
      rw [h2, ret, Equiv.Perm.mul_apply, FP_val]
      simp only [F, w, hval n (by omega)]
      rfl
  -- pull the shelling back along the embedding
  have hinj : Set.InjOn (em (copD Q (2 * j)) ⟨(), (0 : ZMod (2 * j))⟩) {x | x ∈ verts (cpf Q.cs Q.chi)} := by
    intro x hx y hy e
    have := (data (copD Q (2 * j))).2.2.1 ⟨(), (0 : ZMod (2 * j))⟩ x hx ⟨(), (0 : ZMod (2 * j))⟩ y hy e
    simpa using this
  rw [ovr_one] at hback
  have e1 := HXBRGAux.orbitC_image (cpf Q.cs Q.chi) (ext (RP Q ^ j * AP u)) (T^[2 * j]) (em (copD Q (2 * j)) ⟨(), (0 : ZMod (2 * j))⟩) {x | x ∈ verts (cpf Q.cs Q.chi)}
    (fun s hs v hv => vert_of hs hv) (fun s hs v hv => ext_mem (vert_of hs hv)) hinj (fun s hs v hv => by
      have hv := vert_of hs hv
      rw [hit (2 * j) le_rfl v hv, ZMod.natCast_self, ret_rot u j hj, ext_of hv])
  have e2 : orbitC ((cp (copD Q (2 * j)) ⟨(), (0 : ZMod (2 * j))⟩).image (Finset.image (em (copD Q (2 * j)) ⟨(), (0 : ZMod (2 * j))⟩))) (T^[2 * j]) = _ := e1
  rw [e2] at hback
  have hrow : orbitC (cpf Q.cs Q.chi) (ext (RP Q ^ j * AP u)) = Rot Q j u := by
    refine orbitC_congr _ _ _ fun s hs v hv => ?_
    have hv := vert_of hs hv
    have hp : ∀ (k : ℕ) (x : VQ Q), ((RP Q ^ k) x).1 = (Rx Q.chi)^[k] x.1 := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [pow_succ', Function.iterate_succ_apply', ← ih]; exact RP_val _
    rw [ext_of hv, Equiv.Perm.mul_apply, hp]; rfl
  rw [hrow] at hback
  -- the inverse of the vertex map
  set f := HXBRGAux.atomMap (em (copD Q (2 * j)) ⟨(), (0 : ZMod (2 * j))⟩) with hf
  have hfi : Set.InjOn f ↑((Rot Q j u).biUnion id) := by
    intro a ha b hb e
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
    obtain ⟨A', hA', hbA⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hb)
    have h1 := (OrbitApi.mem_atoms_iff.1 (mem_atomsA.1 ((OrbitApi.mem_orbitC_iff.1 hA).1 haA))).1
    have h2 := (OrbitApi.mem_atoms_iff.1 (mem_atomsA.1 ((OrbitApi.mem_orbitC_iff.1 hA').1 hbA))).1
    have h3 := (HXBRGAux.image_eq_iff_of_injOn hinj (fun v hv => vert_of h1 hv) (fun v hv => vert_of h2 hv)).1 (congrArg AtomOf.val e)
    cases a; cases b; exact congrArg AtomOf.mk h3
  have hnea : Nonempty (AtomOf (CPFVtx Q.B)) := ⟨⟨∅⟩⟩
  let g : AtomOf (CPFVtx (ZMod (2 * j) × Q.B)) → AtomOf (CPFVtx Q.B) := @Function.invFunOn _ _ hnea f ↑((Rot Q j u).biUnion id)
  have hg : ∀ a ∈ (Rot Q j u).biUnion id, g (f a) = a := fun a ha => hfi.leftInvOn_invFunOn (Finset.mem_coe.2 ha)
  have hK : ((Rot Q j u).image (Finset.image f)).image (Finset.image g) = Rot Q j u := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Rot Q j u)]
    refine Finset.image_congr fun A hA => ?_
    change (A.image f).image g = A
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr fun a ha => hg a (Finset.mem_biUnion.2 ⟨A, hA, ha⟩)
  rw [← hK]
  refine (HXREDJAux.shellable_image g _ ?_ hback).1
  have hmem : ∀ b ∈ ((Rot Q j u).image (Finset.image f)).biUnion id, ∃ a ∈ (Rot Q j u).biUnion id, f a = b := by
    intro b hb
    obtain ⟨A, hA, hbA⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hbA
    exact ⟨a, Finset.mem_biUnion.2 ⟨A0, hA0, ha⟩, rfl⟩
  intro b hb b' hb' h1
  obtain ⟨a, ha, rfl⟩ := hmem b (Finset.mem_coe.1 hb)
  obtain ⟨a', ha', rfl⟩ := hmem b' (Finset.mem_coe.1 hb')
  rw [hg a ha, hg a' ha'] at h1
  rw [h1]

end HXL85CYC

theorem L85Cyc.unitProof_L85CYC : L85Cyc.UNIT_L85CYC :=
  ⟨HXL85CYC.cycred_all, ⟨HXL85CYC.rot_of_perm, fun hR B W _ _ M _ _ cs χ D p F w T hT => HXL85CYC.cycred_all B W M cs χ D p F w T hT fun a j hj _ u => hR (D.Q a) j hj u⟩,
    HXL85CYC.negrow, HXL85CYC.hasBlocks⟩
