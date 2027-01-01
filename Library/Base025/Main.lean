/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Glue
public import Library.Base025.Defs
public import Library.Base025.PFD
public import Library.Base025.Dom
public import Library.Base025.TV
public import Library.Base025.Cone
public import Library.Base025.Rec
public import Library.Base025.Forest

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

/-! ## 7. The theorems -/

section PFD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` and every `J ⊆ B`: every
`x ∈ V` is moved into `C̄_J` by some element of `W_J`. -/
theorem pfd_exists [Finite W] (cs : CoxeterSystem M W) (J : Set B) (x : B →₀ ℝ) :
    ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J := by
  exact F25.PFD.pfd_exists cs J x

/-- For finite `W`: if `x ∈ C̄_J`, `w ∈ W_J` and
`σ(w) x ∈ C̄_J`, then `σ(w) x = x`. -/
theorem pfd_unique [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamberOn M J) :
    CoxeterSystem.geometricRepresentation cs w x = x := by
  exact F25.PFD.pfd_unique cs hx hw hwx

/-- For finite `W`, `x ∈ C̄_J` and `w ∈ W_J`:
`σ(w) x = x` iff `w ∈ W_{J ∩ J(x)}`, `J(x) = wallIndices M x`. -/
theorem pfd_stab [Finite W] (cs : CoxeterSystem M W) {J : Set B} {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamberOn M J) (hw : w ∈ parabolic cs J) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (J ∩ wallIndices M x) := by
  exact F25.PFD.pfd_stab cs hx hw

/-- For finite `W`: -/
theorem pfd_longest [Finite W] (cs : CoxeterSystem M W) {J : Set B} {u : W} {x : B →₀ ℝ} {j : B}
    (hu : IsLongest cs J u) (hx : x ∈ closedChamberOn M J) (hj : j ∈ J) :
    CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs u x) ≤ 0 := by
  exact F25.PFD.pfd_longest cs hu hx hj

end PFD

section DOM

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` and a set
`Y ⊆ V` stable under `σ(W_J)`: `Y` has exactly one point in `C̄_J` iff `Y` is nonempty and `W_J` is transitive on
`Y`. -/
theorem domUniq [Finite W] (cs : CoxeterSystem M W) {J : Set B} {Y : Set (B →₀ ℝ)}
    (hY : ∀ w ∈ parabolic cs J, ∀ y ∈ Y, CoxeterSystem.geometricRepresentation cs w y ∈ Y) :
    (∃! y₀, y₀ ∈ Y ∩ closedChamberOn M J) ↔
      (Y.Nonempty ∧ ∀ y ∈ Y, ∀ y' ∈ Y, ∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w y = y') := by
  exact F25.Dom.domUniq cs hY
    ⟨F25.PFD.pfd_exists cs, fun _ _ _ hx hw hwx => F25.PFD.pfd_unique cs hx hw hwx,
      fun _ _ _ hx hw => F25.PFD.pfd_stab cs hx hw⟩

/-- "y, y' in Y are W_J-conjugate <=> dom_J(y) = dom_J(y')".
For finite `W`: if `z = σ(u) y` and `z' = σ(u') y'` with `u, u' ∈ W_J` and `z, z' ∈ C̄_J` (a `J`-dominant point of
each `W_J`-orbit). -/
theorem domUniq_conj [Finite W] (cs : CoxeterSystem M W) {J : Set B} {y y' z z' : B →₀ ℝ} {u u' : W}
    (hu : u ∈ parabolic cs J) (hz : CoxeterSystem.geometricRepresentation cs u y = z)
    (hzJ : z ∈ closedChamberOn M J) (hu' : u' ∈ parabolic cs J)
    (hz' : CoxeterSystem.geometricRepresentation cs u' y' = z') (hz'J : z' ∈ closedChamberOn M J) :
    (∃ w ∈ parabolic cs J, CoxeterSystem.geometricRepresentation cs w y = y') ↔ z = z' := by
  exact F25.Dom.domUniq_conj cs hu hz hzJ hu' hz' hz'J
    ⟨F25.PFD.pfd_exists cs, fun _ _ _ hx hw hwx => F25.PFD.pfd_unique cs hx hw hwx,
      fun _ _ _ hx hw => F25.PFD.pfd_stab cs hx hw⟩

/-- "p-bar := sigma(v) p in Cbar, q-bar := sigma(v) q in Cbar_{J(p-bar)}, L = J(p-bar) n J(q-bar)". For
finite `W` and `p, q ∈ V` there is `v ∈ W` with `p̄ = σ(v) p ∈ C̄`, `q̄ = σ(v) q ∈ C̄_{J(p̄)}`, and the pointwise
stabiliser of `{p, q}` is `v⁻¹ W_L v` with `L = J(p̄) ∩ J(q̄)`. (No containment of a given `W_κ` is asserted). -/
theorem stab2 [Finite W] (cs : CoxeterSystem M W) (p q : B →₀ ℝ) :
    ∃ v : W, CoxeterSystem.geometricRepresentation cs v p ∈ closedChamberOn M Set.univ ∧
      CoxeterSystem.geometricRepresentation cs v q ∈
        closedChamberOn M (wallIndices M (CoxeterSystem.geometricRepresentation cs v p)) ∧
      ∀ w : W, (CoxeterSystem.geometricRepresentation cs w p = p ∧ CoxeterSystem.geometricRepresentation cs w q = q ↔
        v * w * v⁻¹ ∈ parabolic cs (wallIndices M (CoxeterSystem.geometricRepresentation cs v p) ∩
          wallIndices M (CoxeterSystem.geometricRepresentation cs v q))) := by
  exact F25.Dom.stab2 cs p q
    ⟨F25.PFD.pfd_exists cs, fun _ _ _ hx hw hwx => F25.PFD.pfd_unique cs hx hw hwx,
      fun _ _ _ hx hw => F25.PFD.pfd_stab cs hx hw⟩

/-- For finite `W` and every finite set `s ⊆ V`: the pointwise stabiliser of `s` is `v⁻¹ W_L v` for some
`v ∈ W` and `L ⊆ B`. -/
theorem stabFin [Finite W] (cs : CoxeterSystem M W) (s : Finset (B →₀ ℝ)) :
    ∃ (v : W) (L : Set B), ∀ w : W,
      (∀ p ∈ s, CoxeterSystem.geometricRepresentation cs w p = p) ↔ v * w * v⁻¹ ∈ parabolic cs L := by
  exact F25.Dom.stabFin cs s
    ⟨F25.PFD.pfd_exists cs, fun _ _ _ hx hw hwx => F25.PFD.pfd_unique cs hx hw hwx,
      fun _ _ _ hx hw => F25.PFD.pfd_stab cs hx hw⟩

/-- For finite `W` and every subspace
`U ⊆ V`: `w` fixes `U` pointwise iff `w` lies in the subgroup generated by the reflections `s_β`, `β` a root
orthogonal to `U`. -/
theorem fixer_subspace [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (w : W) :
    (∀ u ∈ U, CoxeterSystem.geometricRepresentation cs w u = u) ↔
      w ∈ Subgroup.closure {t : W | ∃ β ∈ roots cs, IsRootReflection cs β t ∧
        ∀ u ∈ U, CoxeterMatrix.geometricForm M β u = 0} := by
  exact F25.Dom.fixer_subspace cs U w
    ⟨F25.PFD.pfd_exists cs, fun _ _ _ hx hw hwx => F25.PFD.pfd_unique cs hx hw hwx,
      fun _ _ _ hx hw => F25.PFD.pfd_stab cs hx hw⟩

end DOM

section TV

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` (irreducible or not) and a
node `j` with neighbour set `N` in the Coxeter graph: `ε_j = 1 - ∑_{b ∈ N} cos² (π / M j b) > 0`; hence (a)
`|N| ≤ 3`, (b) `|N| = 3` forces `M j b = 3` for every neighbour `b`, (c) `|N| = 2` forces
`cos² (π / M j b₁) + cos² (π / M j b₂) < 1`. (The library's crystallographic clause of (c) is not stated here.) -/
theorem tvStar [Finite W] (cs : CoxeterSystem M W) (j : B) {N : Finset B}
    (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) :
    0 < 1 - ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 ∧ N.card ≤ 3 ∧
      (N.card = 3 → ∀ b ∈ N, M j b = 3) ∧
      (N.card = 2 → ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 < 1) := by
  exact F25.TV.tvStar cs j hN

/-- For finite `W` there are no 7 distinct nodes
`β = f 0`, `a_i = f 1, f 3, f 5`, `a_i' = f 2, f 4, f 6` with `β ~ a_i ~ a_i'` (`i = 1, 2, 3`) in the Coxeter graph
(test vector `(3; 2,1; 2,1; 2,1)`; other edges among the nodes are allowed). -/
theorem arm1 [Finite W] (cs : CoxeterSystem M W) (f : Fin 7 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧ (coxeterGraph M).Adj (f 1) (f 2) ∧
      (coxeterGraph M).Adj (f 0) (f 3) ∧ (coxeterGraph M).Adj (f 3) (f 4) ∧
      (coxeterGraph M).Adj (f 0) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6)) := by
  exact F25.TV.arm1 cs f hf

/-- For finite `W` there are no 8 distinct nodes
`β = f 0`, `l = f 1`, `b₁, b₂, b₃ = f 2, f 3, f 4`, `c₁, c₂, c₃ = f 5, f 6, f 7` with `β ~ l`, `β ~ b₁ ~ b₂ ~ b₃` and
`β ~ c₁ ~ c₂ ~ c₃` in the Coxeter graph (test vector `(4; 2; 3,2,1; 3,2,1)`). -/
theorem arm2 [Finite W] (cs : CoxeterSystem M W) (f : Fin 8 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧
      (coxeterGraph M).Adj (f 0) (f 2) ∧ (coxeterGraph M).Adj (f 2) (f 3) ∧ (coxeterGraph M).Adj (f 3) (f 4) ∧
      (coxeterGraph M).Adj (f 0) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6) ∧ (coxeterGraph M).Adj (f 6) (f 7)) := by
  exact F25.TV.arm2 cs f hf

/-- For finite `W` there are no 9 distinct nodes
`β = f 0`, `l = f 1`, `b₁, b₂ = f 2, f 3`, `c₁, .., c₅ = f 4, .., f 8` with `β ~ l`, `β ~ b₁ ~ b₂` and
`β ~ c₁ ~ c₂ ~ c₃ ~ c₄ ~ c₅` in the Coxeter graph (test vector `(6; 3; 4,2; 5,4,3,2,1)`). -/
theorem arm3 [Finite W] (cs : CoxeterSystem M W) (f : Fin 9 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧
      (coxeterGraph M).Adj (f 0) (f 2) ∧ (coxeterGraph M).Adj (f 2) (f 3) ∧
      (coxeterGraph M).Adj (f 0) (f 4) ∧ (coxeterGraph M).Adj (f 4) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6) ∧
      (coxeterGraph M).Adj (f 6) (f 7) ∧ (coxeterGraph M).Adj (f 7) (f 8)) := by
  exact F25.TV.arm3 cs f hf

end TV

section CONE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` (irreducible or
not), every bicolouring and a black node `b`: every `t` in the support of `c^k α_b` is reachable from `b` in the
Coxeter graph with `d(b, t) ≤ 2k`. -/
theorem cone_up_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b : B}
    (hb : χ.colour b = true) (k : ℕ) (t : B)
    (ht : CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot b) t ≠ 0) :
    (coxeterGraph M).Reachable b t ∧ (coxeterGraph M).dist b t ≤ 2 * k := by
  exact F25.Cone.cone_up_black cs χ hb k t ht (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs))

/-- For finite `W`, every bicolouring, a white node `w` and
`k ≥ 1`: every `t` in the support of `c^k α_w` is reachable from `w` with `d(w, t) ≤ 2k - 1`. -/
theorem cone_up_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {w : B}
    (hw : χ.colour w = false) {k : ℕ} (hk : 1 ≤ k) (t : B)
    (ht : CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot w) t ≠ 0) :
    (coxeterGraph M).Reachable w t ∧ (coxeterGraph M).dist w t + 1 ≤ 2 * k := by
  exact F25.Cone.cone_up_white cs χ hw hk t ht (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs))

/-- c^0 alpha_b = alpha_b.". For finite
`W`, every bicolouring, a black node `b` and every walk `p` from `b` to `t` of length `d(b, t)` (in the forest
there is exactly one such walk, the tree path): if `d(b, t) ∈ {2k - 1, 2k}` then `[α_t] c^k α_b` is the product
of `2 cos (π / m_e)` over the edges of `p`. -/
theorem cone_front_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b t : B}
    (hb : χ.colour b = true) (k : ℕ) (p : (coxeterGraph M).Walk b t)
    (hp : p.length = (coxeterGraph M).dist b t)
    (hd : (coxeterGraph M).dist b t + 1 = 2 * k ∨ (coxeterGraph M).dist b t = 2 * k) :
    CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot b) t = pathWeight M p := by
  exact F25.Cone.cone_front_black cs χ hb k p hp hd (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs))

/-- For finite `W`, every bicolouring, a white node `w`
and every walk `p` from `w` to `t` of length `d(w, t)`: if `d(w, t) ∈ {2k - 2, 2k - 1}` then
`[α_t] (-c^k α_w) = pathWeight M p`. -/
theorem cone_front_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {w t : B}
    (hw : χ.colour w = false) (k : ℕ) (p : (coxeterGraph M).Walk w t)
    (hp : p.length = (coxeterGraph M).dist w t)
    (hd : (coxeterGraph M).dist w t + 2 = 2 * k ∨ (coxeterGraph M).dist w t + 1 = 2 * k) :
    (-(CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot w))) t = pathWeight M p := by
  exact F25.Cone.cone_front_white cs χ hw k p hp hd (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs))

end CONE

section REC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- 1 - c = E c_w is invertible ... where E := c_w - c_b and E omega_t =
eps_t alpha_t"; For every
Coxeter system with `B` finite, every bicolouring and fundamental weights `ω` (`⟨α_j, ω_i⟩ = δ_ij`), with
`E = σ(c_w) - σ(c_b)`: `E ω_t = 2 ε_t α_t` for every `t`; `1 - σ(c) = E ∘ σ(c_w)`; `E` is bijective. -/
theorem inv1c [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    (∀ t, (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true)) (ω t) = (2 * colSign χ t) • simpleRoot t) ∧
      (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - CoxeterSystem.geometricRepresentation cs (coxElt χ) =
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) ∘ₗ
          CoxeterSystem.geometricRepresentation cs (χ.prod false) ∧
      Function.Bijective (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true)) := by
  exact F25.Rec.inv1c cs χ hω

/-- "B(c^k alpha_s, omega_t) = eps_s eps_t B(c^k alpha_t, omega_s)". For
every Coxeter system with `B` finite, every bicolouring, fundamental weights `ω`, all nodes `s, t` and every
`k ∈ ℤ`: `ε_s ⟨c^k α_s, ω_t⟩ = ε_t ⟨c^k α_t, ω_s⟩` (the library's form times `ε_s`, `ε_s² = 1`). -/
theorem recip [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (s t : B) (k : ℤ) :
    colSign χ s * CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot s)) (ω t) =
      colSign χ t * CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot t)) (ω s) := by
  exact F25.Rec.recip cs χ hω s t k

end REC

section NORMX

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- every root; `x_a = A + ∑_{t white} a_t α_t`, `⟨x_a, x_a⟩ = ⟨A, A⟩` and
`⟨x_a, β⟩ = ⟨A, β⟩ + ∑_{t white} a_t ⟨α_t, β⟩` for every `β`. -/
theorem normX [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (a : B →₀ ℝ) {A : B →₀ ℝ}
    (hA : A = (1 / 2 : ℝ) • ∑ t, (colSign χ t * a t) • ω t) :
    xv χ a = A + ∑ t ∈ Finset.univ.filter (fun t => χ.colour t = false), a t • simpleRoot t ∧
      CoxeterMatrix.geometricForm M (xv χ a) (xv χ a) = CoxeterMatrix.geometricForm M A A ∧
      ∀ β : B →₀ ℝ, CoxeterMatrix.geometricForm M (xv χ a) β =
        CoxeterMatrix.geometricForm M A β + ∑ t ∈ Finset.univ.filter (fun t => χ.colour t = false),
          a t * CoxeterMatrix.geometricForm M (simpleRoot t) β := by
  exact F25.Rec.normX cs χ hω a hA

end NORMX

end F25
