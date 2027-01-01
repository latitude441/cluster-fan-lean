/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base050.Common
public import Library.Base050.Opening
public import Library.Base050.Faith
public import Library.Base050.BetaRefl
public import Library.Base050.Schur
public import Library.Base050.FacCycles
public import Library.Base050.LemmaD
public import Library.Base050.Transport
public import Library.Base050.SqInherit

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- for `g = F ∘ w` and a `g`-invariant face `σ` of `CPF(W)`: `Stab_W(F σ) = P_σ`, `w ∈ N_W(P_σ)` and
`w² ∈ P_σ`. "F commutes with W, Thm 1.2; -/
theorem opening (hT : JVTGT) (Wc : CoxFactor) (F : F16.Refl) (w : Wc.G) (σ : Finset (CPFVtx Wc.B))
    (hσ : σ ∈ cpf Wc.cs Wc.chi) (hg : σ.image (Tmap Wc.chi F w) = σ) :
    stabF Wc.cs (σ.image (Fx Wc.chi F)) = stabF Wc.cs σ ∧
      w ∈ Subgroup.normalizer (stabF Wc.cs σ : Set Wc.G) ∧ w * w ∈ stabF Wc.cs σ := by
  exact F50.Opening.opening hT Wc F w σ hσ hg

/-- for `T` a simplicial automorphism of
`CPF(P)`, `n`-semilinear, with `T² = p2` on vertices, and a `T`-invariant face `τ`: (i) `n Q n⁻¹ = Q` for
`Q = Stab_P(τ)` (an element fixes `τ` iff its `n`-conjugate does); (ii) `p2 ∈ Q`; (iii) `T` maps `lk(τ)` onto itself
as a simplicial automorphism; (iv) `T²` acts on the link as `p2`. -/
theorem restr_inv {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (n : W)
    (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres) (hTτ : τ.image T = τ) :
    (∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
        (τ.image (pact pres g) = τ ↔ τ.image (pact pres g') = τ)) ∧
      τ.image (pact pres g2) = τ ∧
      IsSimpAut (link (cpfP pres) τ) T ∧
      ∀ v ∈ verts (link (cpfP pres) τ), T (T v) = pact pres g2 v := by
  exact F50.Opening.restr_inv pres T n g2 hT hA1 hA2 τ hτ hTτ

/-- `W` acts faithfully
on `CPF(W)` (the `x_{-α_i}` form a basis of `V`). -/
theorem faithful_cpf {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    (hu : ∀ v ∈ verts (cpf cs χ), act cs u v = v) : u = 1 := by
  exact F50.Faith.faithful_cpf cs χ u hu

/-- in tuple form (an `n`-conjugate of a tuple supported on `j` is supported on `π j`, and conversely) and in
`W` (`n ι_j(P_j) n⁻¹ ⊆ ι_{π j}(P_{π j})` and `⊇`).  For `π j = j`: `n` normalises the `T`-fixed factor. -/
theorem factor_sub {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T) (π : Equiv.Perm (Fin pres.r)) (n : W)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (j : Fin pres.r) :
    (∀ g g' : ∀ k, (pres.Q k).G, (∀ k, k ≠ j → g k = 1) → pelt pres g' = n * pelt pres g * n⁻¹ →
        ∀ k, k ≠ π j → g' k = 1) ∧
      (∀ q : (pres.Q j).G, ∃ q' : (pres.Q (π j)).G, n * pres.iota j q * n⁻¹ = pres.iota (π j) q') ∧
      (∀ g g' : ∀ k, (pres.Q k).G, (∀ k, k ≠ π j → g' k = 1) → pelt pres g' = n * pelt pres g * n⁻¹ →
        ∀ k, k ≠ j → g k = 1) ∧
      ∀ q' : (pres.Q (π j)).G, ∃ q : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota (π j) q' := by
  exact F50.Faith.factor_sub cs χ σ pres hP T hT π n hA0 hn hA1 j

/-- a
linear map `z` of `V` commuting with the simple reflections `ι_j(s_i) = y s_{e j i} y⁻¹` of the irreducible factor
`P_j` and isometric on the spanning roots `β_i = σ(y) α_{e j i}` of `V_j` is `+1` or `-1` on `V_j` (on every `β_i`,
with ONE sign). -/
theorem schur_step {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (z : Module.End ℝ (B →₀ ℝ))
    (hz : ∀ i, z * F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i)) =
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i)) * z)
    (horth : ∀ i, F16.CoxeterMatrix.geometricForm M
        (z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
        (z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) =
      F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    (∀ i, z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) ∨
      ∀ i, z (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        -F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) := by
  exact F50.Schur.schur_step cs χ σ pres hP j z hz horth

/--  No triality of factors at any stage. `n` normalises every fixed factor. -/
theorem factor_cycles {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) :
    π * π = 1 := by
  exact F50.FacCycles.factor_cycles pres T π g2 hT hA0 hA2

/-- on a factor `Q` with a colour-preserving diagram automorphism
`δ`, if `T| = F ∘ u ∘ δ` (`F ∈ {id, S, SR}`) squares to an element of `Q` on the vertices of `CPF(Q)`, then `δ² = 1`
(elements act trivially on labels; `δ²` fixes every `-α`). -/
theorem lemmaD (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ)
    (p : Q.G) (hsq : ∀ v ∈ verts (cpf Q.cs Q.chi), pieceT Q F u δ (pieceT Q F u δ v) = act Q.cs p v) :
    δ * δ = 1 := by
  exact F50.LemmaD.lemmaD Q F u δ hδ p hsq

theorem lemmaD_pres {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) (j : Fin pres.r) (F : Option F16.Refl)
    (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B) (hδ : IsColDiag (pres.Q j) δ)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩) :
    δ * δ = 1 := by
  exact F50.LemmaD.lemmaD_pres pres T g2 hT hA2 j F u δ hδ hTj

/-- lk(τ) → CPF(P')` a
simplicial isomorphism (inverse `Ψ'` on vertices) with `Ψ(q v) = φ(q) Ψ(v)` for `q ∈ Q = Stab_P(τ)`,
`φ = Ad(y⁻¹) : Q → Q' = Stab_W(σ')`. -/
theorem transport {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (hP' : IsParaPres cs χ σ' pres')
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres) (hTτ : τ.image T = τ)
    (Ψ : PVtx pres → PVtx pres') (Ψ' : PVtx pres' → PVtx pres)
    (hΨ : Set.MapsTo Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')))
    (hΨ' : Set.MapsTo Ψ' ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) τ)))
    (hinv : Set.InvOn Ψ' Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')))
    (hface : ∀ s ⊆ verts (link (cpfP pres) τ), s ∈ link (cpfP pres) τ ↔ s.image Ψ ∈ cpfP pres')
    (y : W)
    (hstab : ∀ u : W, u ∈ stabF cs σ' ↔
      ∃ g : ∀ j, (pres.Q j).G, pelt pres g = y * u * y⁻¹ ∧ τ.image (pact pres g) = τ)
    (hequiv : ∀ (g : ∀ j, (pres.Q j).G) (g' : ∀ k, (pres'.Q k).G), pelt pres g = y * pelt pres' g' * y⁻¹ →
      τ.image (pact pres g) = τ →
        ∀ v ∈ verts (link (cpfP pres) τ), Ψ (pact pres g v) = pact pres' g' (Ψ v))
    (T' : PVtx pres' → PVtx pres') (hT' : ∀ x ∈ verts (cpfP pres'), T' x = Ψ (T (Ψ' x))) :
    IsSimpAut (cpfP pres') T' ∧
      (y⁻¹ * n * y ∈ Subgroup.normalizer (stabF cs σ' : Set W) ∧
        ∀ g g' : ∀ k, (pres'.Q k).G, pelt pres' g' = (y⁻¹ * n * y) * pelt pres' g * (y⁻¹ * n * y)⁻¹ →
          ∀ x ∈ verts (cpfP pres'), T' (pact pres' g x) = pact pres' g' (T' x)) ∧
      ∃ g2' : ∀ k, (pres'.Q k).G, pelt pres' g2' = y⁻¹ * pelt pres g2 * y ∧
        ∀ x ∈ verts (cpfP pres'), T' (T' x) = pact pres' g2' x := by
  exact F50.Transport.transport cs χ σ σ' pres pres' hP hP' T hT n g2 hn hA1 hA2 τ hτ hTτ Ψ Ψ' hΨ hΨ' hinv hface y hstab hequiv T' hT'

/-- if `(pres, π, n, g2)` satisfies (SQ), `g2'` is the tuple of `y⁻¹ p2 y` in `P'`, and every
`π'`-fixed factor `k` of `P'` lies (after `σ(y)`) in the span of a `π`-fixed factor `ρ k` of `P` ("A T-fixed factor
Q_k of the link lies in a T-fixed P_j ... -/
theorem sq_inherit {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (hP' : IsParaPres cs χ σ' pres')
    (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hSQ : ∀ j, π j = j → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (π' : Equiv.Perm (Fin pres'.r)) (y : W) (g2' : ∀ k, (pres'.Q k).G)
    (hg2' : pelt pres' g2' = y⁻¹ * pelt pres g2 * y)
    (ρ : Fin pres'.r → Fin pres.r) (hρ : ∀ k, π' k = k → π (ρ k) = ρ k)
    (hV : ∀ k, π' k = k → ∀ i, F16.CoxeterSystem.geometricRepresentation cs y
        (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) ∈
      Submodule.span ℝ (Set.range fun i' : (pres.Q (ρ k)).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e (ρ k) i')))) :
    ∀ k, π' k = k → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres'.iota k (g2' k))
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) =
        F16.CoxeterSystem.geometricRepresentation cs ((y⁻¹ * n * y) * (y⁻¹ * n * y))
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) := by
  exact F50.SqInherit.sq_inherit cs χ σ σ' pres pres' hP hP' π n g2 hSQ π' y g2' hg2' ρ hρ hV

end F50
