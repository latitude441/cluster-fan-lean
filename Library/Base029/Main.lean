/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue
public import Library.Base029.Defs
public import Library.Base029.PosAlign
public import Library.Base029.Transpose
public import Library.Base029.W0Slice
public import Library.Base029.BrSym
public import Library.Base029.DualOn
public import Library.Base029.NoFix
public import Library.Base029.StepSlice
public import Library.Base029.ZeroPoly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

section POSALIGN

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- the local pairing `g_j(x, K) =
B(α_j, x^K)`, `x^K = ∑_{k ∈ K} x_k α_k`, which is `x.filter (· ∈ K)` in the basis of simple roots. For finite `W`,
every `K ⊆ B` inducing a connected subgraph of the Coxeter graph and every `x`: if the local pairings
`B(α_j, x^K)`, `j ∈ K`, are all `≥ 0` or all `≤ 0`, then `x` vanishes at every node of `K` or at none of them. -/
theorem posAlign [Finite W] (cs : CoxeterSystem M W) (K : Set B) (hK : ((coxeterGraph M).induce K).Connected)
    (x : B →₀ ℝ)
    (hsign : (∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (x.filter (· ∈ K))) ∨
      (∀ j ∈ K, CoxeterMatrix.geometricForm M (simpleRoot j) (x.filter (· ∈ K)) ≤ 0)) :
    (∀ k ∈ K, x k = 0) ∨ (∀ k ∈ K, x k ≠ 0) := by
  exact F29.PosAlign.posAlign cs K hK x hsign

/-- For finite `W`, every `D ⊆ B`
inducing a connected subgraph and every `u ∈ D`: a vector `y` supported in `D` with `B(α_j, y) = [j = u]` for every
`j ∈ D` (the `u`-th member of the `B`-dual family of `V_D`) has every coefficient on `D` positive. -/
theorem weightPos [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (D : Set B)
    (hD : ((coxeterGraph M).induce D).Connected) (u : B) (hu : u ∈ D) (y : B →₀ ℝ)
    (hy : ∀ k, y k ≠ 0 → k ∈ D)
    (hdual : ∀ j ∈ D, CoxeterMatrix.geometricForm M (simpleRoot j) y = if j = u then 1 else 0) :
    ∀ k ∈ D, 0 < y k := by
  exact F29.PosAlign.weightPos cs D hD u hu y hy hdual

/-- v_K = 0 or supp v_K = K"; For
finite `W`, every `J ⊆ B` and every `v` supported in `J` with `B(α_j, v) ≥ 0` for every `j ∈ J` (`W_J`-dominant):
`v j = 0 ↔ v k = 0` for adjacent `j, k ∈ J`, i.e. the support of `v` is a union of components of the subgraph
induced on `J`. -/
theorem lComp [Finite W] (cs : CoxeterSystem M W) (J : Set B) (v : B →₀ ℝ) (hvJ : ∀ k, v k ≠ 0 → k ∈ J)
    (hdom : ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) v) (j k : B) (hj : j ∈ J) (hk : k ∈ J)
    (hjk : (coxeterGraph M).Adj j k) :
    v j = 0 ↔ v k = 0 := by
  exact F29.PosAlign.lComp cs J v hvJ hdom j k hj hk hjk

/-- For finite
`W`, fundamental weights `ω`, a node `t`, every `C ⊆ B` inducing a connected subgraph with `t ∉ C` (a component of
`S - t` in the library; its maximality is not used: if `x = a ω_t + v` has `B(α_j, x) ≥ 0` for every `j ∈ C`, then `v` vanishes on all
of `C` or on none of it. -/
theorem sliceComp [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (t : B) (C : Set B) (hC : ((coxeterGraph M).induce C).Connected)
    (htC : t ∉ C) (a : ℝ) (v : B →₀ ℝ) (hv : ∀ k, v k ≠ 0 → k ∈ C)
    (hdom : ∀ j ∈ C, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (a • ω t + v)) :
    (∀ k ∈ C, v k = 0) ∨ (∀ k ∈ C, v k ≠ 0) := by
  exact F29.PosAlign.sliceComp cs hω t C hC htC a v hv hdom

end POSALIGN

section TRANSPOSE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `[α_t] σ(w) x = B(x, σ(w⁻¹) ω_t)`. -/
theorem transpose [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (w : W) (x : B →₀ ℝ) (t : B) :
    CoxeterSystem.geometricRepresentation cs w x t =
      CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs w⁻¹ (ω t)) := by
  exact F29.Transpose.transpose cs hω w x t

/-- `w = c^k`, `x = α_s`, `k ∈ ℤ`. For every Coxeter system
with fundamental weights and every bicolouring: `[α_t] σ(c^k) α_s = B(α_s, σ(c^{-k}) ω_t)`. -/
theorem transpose_cox [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (s t : B) (k : ℤ) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      CoxeterMatrix.geometricForm M (simpleRoot s)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (-k)) (ω t)) := by
  exact F29.Transpose.transpose_cox cs χ hω s t k

end TRANSPOSE

section W0SLICE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `J = S - i = {i}ᶜ`, `w₀^{(i)} = longest cs {i}ᶜ`,
`ι_J = opp cs {i}ᶜ`, `ω^J` a `B`-dual family of `V_J` (on the component `D` of `J` containing `t`, `ω^J` and `ι_J`
are the library's `om^D` (times 2) and `ι_D`). For finite `W`, fundamental weights `ω`, every `B`-dual family `ω^J`
of `V_{S - i}` (one exists: (d)) and every `t ≠ i`: `σ(w₀^{(i)}) ω_t = ω_t - ω^J_t - ω^J_{ι_J t}`. -/
theorem w0Slice [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {ωJ : B → B →₀ ℝ} (i t : B) (hJ : IsDualOn M {i}ᶜ ωJ) (hti : t ≠ i) :
    CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t) = ω t - ωJ t - ωJ (opp cs {i}ᶜ t) := by
  exact F29.W0Slice.w0Slice cs hω i t hJ hti

/-- -1 at iota_D(t), 0 at every
other node (at t: on D, delta_tj - delta_tj - delta_{iota_D t, j}; on
the other components of S - i, 0"). For finite `W`, fundamental weights `ω`, `t ≠ i` and every `j ≠ i`:
`B(α_j, σ(w₀^{(i)}) ω_t) = -1` if `j = ι_J t` and `0` otherwise. (No `B`-dual family is needed: strict
generalisation of "(a)'s hypotheses".) -/
theorem w0Slice_labels [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i t : B) (hti : t ≠ i) (j : B) (hj : j ≠ i) :
    CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t)) =
      if j = opp cs {i}ᶜ t then -1 else 0 := by
  exact F29.W0Slice.w0Slice_labels cs hω i t hti j hj

/-- and i has a neighbour in D". For finite `W`, fundamental
weights `ω` and `t ≠ i` with `t` reachable from `i` in the Coxeter graph (equivalent to the library's "i has a
neighbour in D", D the component of S - i containing t;
strict generalisation): `B(α_i, σ(w₀^{(i)}) ω_t) > 0`. -/
theorem w0Slice_pos [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i t : B) (hti : t ≠ i) (hit : (coxeterGraph M).Reachable i t) :
    0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t)) := by
  exact F29.W0Slice.w0Slice_pos cs hω i t hti hit (F29.PosAlign.nonneg cs)
    (fun D hD u hu y hy hdual => F29.PosAlign.weightPos cs D hD u hu y hy hdual)
    (fun J => F29.DualOn.exists_isDualOn cs J)

/-- the projection of `om_t`
on `V_D` "is om^D_t"; -/
theorem exists_isDualOn [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (J : Set B) :
    ∃ y : B → B →₀ ℝ, IsDualOn M J y := by
  exact F29.DualOn.exists_isDualOn cs J

end W0SLICE

section BRSYM

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, fundamental weights `ω` and
all `s`, `i`: the number of `W_{S-i}`-orbits on `W ω_s ∩ ω_i^⊥` equals the number of `W_{S-s}`-orbits on
`W ω_i ∩ ω_s^⊥`. -/
theorem brSym [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (s i : B) :
    orbitCount cs {i}ᶜ (perpOrbit cs ω s i) = orbitCount cs {s}ᶜ (perpOrbit cs ω i s) := by
  exact F29.BrSym.brSym cs hω s i

end BRSYM

section STEPSLICE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- s_k
(simple reflections of C', alpha_1..alpha_k independent) fixes v ..., then s_1 v - v = s_2 .. s_k v - v lies in
R alpha_1 n span(alpha_2..alpha_k) = 0, so s_1 v = v and s_2 .. s_k v = v; by induction v is orthogonal to every
alpha_j", for every Coxeter system and every word `l` of pairwise distinct letters (no `v ∈ V_{C'}` needed for
this conclusion): if `σ(s_{l_1} ⋯ s_{l_r})` fixes `v`, then `B(α_j, v) = 0` for every letter `j` of `l`. -/
theorem noFix (cs : CoxeterSystem M W) (l : List B) (hl : l.Nodup) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v) :
    ∀ j ∈ l, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  exact F29.NoFix.noFix cs l hl v hv

/-- v is orthogonal to every alpha_j,
j in C', so v = 0", for `v ∈ V_{C'}`: for finite `W`, a vector supported on the letters of a word `l` of pairwise
distinct letters and fixed by `σ(s_{l_1} ⋯ s_{l_r})` is `0`. -/
theorem noFix_eq_zero [Finite W] (cs : CoxeterSystem M W) (l : List B) (hl : l.Nodup) (v : B →₀ ℝ)
    (hvl : ∀ k, v k ≠ 0 → k ∈ l) (hv : CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v) :
    v = 0 := by
  exact F29.NoFix.noFix_eq_zero cs l hl v hvl hv

/-- `m ∈ Z`.
For every Coxeter system with fundamental weights and every bicolouring. -/
theorem walkDrop [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (ω t) =
        ω t - (2 : ℝ) • (if χ.colour t = true then simpleRoot t
          else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) ∧
      ∀ m : ℤ, CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)) -
          CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
        2 * CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m)
          (if χ.colour t = true then simpleRoot t
            else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) t := by
  exact F29.NoFix.walkDrop cs χ hω t

/-- For finite `W`, every bicolouring, fundamental weights `ω`, a node `t` and `m` with
`B(ω_t, σ(c^{m+1}) ω_t) = B(ω_t, σ(c^m) ω_t)`, with `x = σ(c^m) ω_t` and `ρ = x - σ(c) x` (`= ρ_m`): `ρ ≠ 0`,
`ρ_t = 0`, some label `B(α_j, x)`, `j ≠ t`, is nonzero, and every node `j ≠ t` with a nonzero label lies in the
same component of the Coxeter graph minus `t` as every node `k` of `supp ρ`. Hence `supp ρ` lies in ONE component
`C_m` of `S - t`, the labels of `x` vanish on `(S - t) - C_m` and not on all of `C_m`. -/
theorem stepSlice [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ)
    (hstep : CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
      CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)))
    (x : B →₀ ℝ) (hx : x = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t))
    (ρ : B →₀ ℝ) (hρ : ρ = x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) :
    ρ ≠ 0 ∧ ρ t = 0 ∧ (∃ j, j ≠ t ∧ CoxeterMatrix.geometricForm M (simpleRoot j) x ≠ 0) ∧
      ∀ (j k : B) (hj : j ≠ t) (hk : k ≠ t), CoxeterMatrix.geometricForm M (simpleRoot j) x ≠ 0 → ρ k ≠ 0 →
        ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨j, hj⟩ ⟨k, hk⟩ := by
  exact F29.StepSlice.stepSlice cs χ hω t m hstep x hx ρ hρ
    (fun l hl v hv => F29.NoFix.noFix cs l hl v hv)
    (fun ω' hω' t' => F29.NoFix.walkDrop cs χ hω' t')

end STEPSLICE

section ZEROPOLY

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the quotient `q = P_{S-[s,t]}(z²) (z^{2h} - 1) / P_S(z²)` is a polynomial and
`ρ_{s,t}(l) = -[z^{2l}] q` for `0 ≤ l < h`, `h = χ.order`. 1 ≤ k`) as `∀`s; For finite irreducible `W`, every bicolouring and all `s`,
`t`. -/
theorem zeroPoly [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hHoleB : ∀ (s t : B), χ.colour s = true → ∀ (k : ℕ),
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
        pathWeight M s t * holeRho M s t ((k : ℤ) - (((coxeterGraph M).dist s t + 1) / 2 : ℕ)))
    (hHoleW : ∀ (s t : B), χ.colour s = false → ∀ (k : ℕ), 1 ≤ k →
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
        -(pathWeight M s t * holeRho M s t ((k : ℤ) - 1 - ((coxeterGraph M).dist s t / 2 : ℕ))))
    (s t : B) :
    ∃ q : Polynomial ℝ,
      detPoly M Finset.univ * q =
          detPoly M (Finset.univ \ pathSet M s t) * (Polynomial.X ^ (2 * χ.order) - 1) ∧
        ∀ l : ℕ, l < χ.order → holeRho M s t l = -q.coeff (2 * l) := by
  exact F29.ZeroPoly.zeroPoly cs hirr χ hHoleB hHoleW s t

end ZEROPOLY

end F29
