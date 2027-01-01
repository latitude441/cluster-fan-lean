/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue
public import Library.Base027.Defs
public import Library.Base027.OddTC
public import Library.Base027.Irred
public import Library.Base027.Nu
public import Library.Base027.Cheb
public import Library.Base027.ChebGF
public import Library.Base027.Path
public import Library.Base027.Hole
public import Library.Base027.OM1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

section ODDTC

/-- For every real vector space `V`, every
linear map `g` with `g ^ m = 1` for an odd `m`: an eigenvector of eigenvalue `-1` is `0`. -/
theorem oddFactor {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Module.End ℝ V) {m : ℕ} (hm : Odd m)
    (hg : g ^ m = 1) (v : V) (hv : g v = -v) : v = 0 := by
  exact F27.OddTC.oddFactor g hm hg v hv

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system (no finiteness: `σ(w)` has no nonzero vector with `σ(w) v = -v`. -/
theorem oddFactor_rep (cs : CoxeterSystem M W) (w : W) (hw : Odd (orderOf w)) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs w v = -v) : v = 0 := by
  exact F27.OddTC.oddFactor_rep cs w hw v hv

/-- Vertices `V`, types `τ : V → T`, a set of facets with distinct vertex types on
each facet (`hdist`), a type `t` present in every facet (`hpin`); a ridge `R` lying in the two facets `R + x`
and `R + x'` (`x, x' ∉ R`) whose link types differ (`htc`: type-changing). Then neither link type is `t`.
(No purity or closure under subsets is needed: the proof uses the two facets through `R` only.) -/
theorem fullTypeTC {V T : Type*} [DecidableEq V] (τ : V → T) (facets : Set (Finset V))
    (hdist : ∀ F ∈ facets, Set.InjOn τ (F : Set V)) (t : T) (hpin : ∀ F ∈ facets, ∃ v ∈ F, τ v = t)
    (R : Finset V) (x x' : V) (hx : x ∉ R) (hx' : x' ∉ R) (hRx : insert x R ∈ facets)
    (hRx' : insert x' R ∈ facets) (htc : τ x ≠ τ x') : τ x ≠ t ∧ τ x' ≠ t := by
  exact F27.OddTC.fullTypeTC τ facets hdist t hpin R x x' hx hx' hRx hRx' htc

end ODDTC

section NU

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- It fixes F_{S-K-t}
pointwise", F_J := {ω_j : For finite `W`, fundamental weights `ω`, `K ⊆ B`, `t`
and `j ∉ K + t`: `w₁ = w₀(K + t)` fixes `ω_j`. (The library's `t ∉ K` is not needed here.) -/
theorem flipNu_fix [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (K : Set B) (t j : B) (hj : j ∉ insert t K) :
    CoxeterSystem.geometricRepresentation cs (longest cs (insert t K)) (ω j) = ω j := by
  exact F27.Nu.flipNu_fix cs hω K t j hj

/-- so w1 W_K w1 = W_{nu(K,t)}"; For finite `W`, `K ⊆ B` and `t ∉ K`, with `J = K + t` and `ι_J = opp cs J`:
`w₁ W_K w₁⁻¹ = W_{J - ι_J t}` (`w₁ = w₀(J)`). -/
theorem flipNu_conj [Finite W] (cs : CoxeterSystem M W) (K : Set B) (t : B) (ht : t ∉ K) :
    (parabolic cs K).map (MulAut.conj (longest cs (insert t K))).toMonoidHom =
      parabolic cs (insert t K \ {opp cs (insert t K) t}) := by
  exact F27.Nu.flipNu_conj cs K t ht

/-- For finite `W`, fundamental weights `ω`,
`K ⊆ B` and `t`: `w₀(K + t)` moves `ω_t`. (The library's `t ∉ K` is not needed.) -/
theorem flipNu_move [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (K : Set B) (t : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs (insert t K)) (ω t) ≠ ω t := by
  exact F27.Nu.flipNu_move cs hω K t

end NU

section IRRED

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- j ∈ J}` stable under every `σ(s_j)`,
`j ∈ J`: `U = 0` or `U = V_J`. -/
theorem irred [Finite W] (cs : CoxeterSystem M W) (J : Set B) (hJ : ((coxeterGraph M).induce J).Connected)
    (U : Submodule ℝ (B →₀ ℝ)) (hUJ : U ≤ Submodule.span ℝ (simpleRoot '' J))
    (hU : ∀ j ∈ J, ∀ u ∈ U, CoxeterSystem.geometricRepresentation cs (cs.simple j) u ∈ U) :
    U = ⊥ ∨ U = Submodule.span ℝ (simpleRoot '' J) := by
  exact F27.Irred.irred cs J hJ U hUJ hU

end IRRED

section CHEB

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- With the shifted `chebV`
(`chebV N (j + 1) = U_j(N)`): `σ(c^k) α_s = V_{2k+1}(N) e_s + V_{2k}(N) e_s`. no finiteness of `W`: -/
theorem cheb_black [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : B)
    (hs : χ.colour s = true) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) =
      colVec (chebV (chebN M) (2 * k + 1)) s + colVec (chebV (chebN M) (2 * k)) s := by
  exact F27.Cheb.cheb_black cs χ s hs k

/--
`-σ(c^k) α_s = V_{2k}(N) e_s + V_{2k-1}(N) e_s`. Same scope as (a). -/
theorem cheb_white [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : B)
    (hs : χ.colour s = false) (k : ℕ) (hk : 1 ≤ k) :
    -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) =
      colVec (chebV (chebN M) (2 * k)) s + colVec (chebV (chebN M) (2 * k - 1)) s := by
  exact F27.Cheb.cheb_white cs χ s hs k hk

end CHEB

section OM1

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Let `W` be finite and irreducible with `M i j ≤ 3` for all `i`, `j`. Let `K1` be a connected set of nodes with an odd number `≥ 3`
of elements, such that some element of `W_(K1)` acts as `-1` on the roots `α_k`, `k ∈ K1`. Then each node `s` is in `K1` or adjacent to a node of `K1`. -/
theorem oddM1Vac [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (hSL : ∀ i j, M i j ≤ 3)
    (K1 : Set B) (hK1 : ((coxeterGraph M).induce K1).Connected) (hodd : Odd K1.ncard) (h3 : 3 ≤ K1.ncard)
    (hm1 : ∃ w ∈ parabolic cs K1, ∀ k ∈ K1,
      CoxeterSystem.geometricRepresentation cs w (simpleRoot k) = -simpleRoot k)
    (s : B) : s ∈ K1 ∨ ∃ k ∈ K1, (coxeterGraph M).Adj s k := by
  exact F27.OM1.oddM1Vac cs hirr hSL K1 hK1 hodd h3 hm1 s
    (fun J hJ U hUJ hU => F27.Irred.irred cs J hJ U hUJ hU)

end OM1

section HOLE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- times `P_S(z²)`, equivalent since `P_S(0) = 1`. For finite
irreducible `W` and all nodes `s, t`, with `d = d(s, t)` and `X = S - [s, t]`:
`P_S(z²) · ∑_j U_j(N)_{ts} z^j = π(s, t) z^d P_X(z²)` in `ℝ⟦z⟧`. -/
theorem pathGF [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) :
    (detPoly M Finset.univ : PowerSeries ℝ) * PowerSeries.mk (fun j => chebV (chebN M) (j + 1) t s) =
      PowerSeries.C (pathWeight M s t) * (PowerSeries.X : PowerSeries ℝ) ^ (coxeterGraph M).dist s t *
        (detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ) := by
  exact F27.Path.pathGF cs hirr s t (F27.ChebGF.chebGF (chebN M))

/-- For finite irreducible `W`, every bicolouring, `s` black, every `t` and `k ≥ 0`:
`[α_t] σ(c^k) α_s = π(s, t) ρ_{s,t}(k - ⌈d/2⌉)` (`⌈d/2⌉ = (d + 1) / 2`, integer subtraction). -/
theorem holeLaw_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (s t : B) (hs : χ.colour s = true) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      pathWeight M s t * holeRho M s t ((k : ℤ) - (((coxeterGraph M).dist s t + 1) / 2 : ℕ)) := by
  exact F27.Hole.holeLaw_black cs hirr χ s t hs k
    ⟨fun s hs k => F27.Cheb.cheb_black cs χ s hs k, fun s hs k hk => F27.Cheb.cheb_white cs χ s hs k hk,
      fun j t s h => F27.Cheb.chebV_parity cs χ j t s h⟩
    (fun s t => F27.Path.pathGF cs hirr s t (F27.ChebGF.chebGF (chebN M)))

/--
`[α_t] σ(c^k) α_s = -π(s, t) ρ_{s,t}(k - 1 - ⌊d/2⌋)` (integer subtraction). -/
theorem holeLaw_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (s t : B) (hs : χ.colour s = false) (k : ℕ)
    (hk : 1 ≤ k) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      -(pathWeight M s t * holeRho M s t ((k : ℤ) - 1 - ((coxeterGraph M).dist s t / 2 : ℕ))) := by
  exact F27.Hole.holeLaw_white cs hirr χ s t hs k hk
    ⟨fun s hs k => F27.Cheb.cheb_black cs χ s hs k, fun s hs k hk => F27.Cheb.cheb_white cs χ s hs k hk,
      fun j t s h => F27.Cheb.chebV_parity cs χ j t s h⟩
    (fun s t => F27.Path.pathGF cs hirr s t (F27.ChebGF.chebGF (chebN M)))

end HOLE

end F27
