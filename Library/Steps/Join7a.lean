/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Hr
public import Library.Steps.Oc
public import Library.Steps.P1blcz
public import Library.Steps.P7rot
public import Library.Steps.P7libf
public import Library.Steps.P7c56mod2
public import Library.Steps.P6thad
public import Library.Steps.P6thmb
public import Library.Steps.P7modw
public import Library.Steps.P7refl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace JOIN7A

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ### Homology and the maps that a chain map induces on it -/

/-- Cycles modulo boundaries for `C → A → D`. -/
abbrev Hlgy {K C A D : Type} [CommRing K] [AddCommGroup C] [Module K C] [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
    (b' : C →ₗ[K] A) (b : A →ₗ[K] D) : Type :=
  LinearMap.ker b ⧸ (LinearMap.range b').comap (LinearMap.ker b).subtype

/-- `U` is the map that the chain map `p` induces on homology: `U [z] = [p z]` for each cycle `z`. -/
def Induced {K C A D : Type} [CommRing K] [AddCommGroup C] [Module K C] [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
    (b' : C →ₗ[K] A) (b : A →ₗ[K] D) (p : A →ₗ[K] A) (U : Module.End K (Hlgy b' b)) : Prop :=
  ∀ z : LinearMap.ker b, ∃ z' : LinearMap.ker b, (z' : A) = p z ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z'

/-- Reduced rational homology of the complex `X` in degree `d`. -/
abbrev HQ {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) : Type :=
  Hlgy (P7SMOD.bdQ X (d + 1) d) (P7SMOD.bdQ X d (d - 1))

/-- `U` is the action of the vertex map `f` on `H~_d(X; ℚ)`. -/
def ActsQ {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) (f : V → V) (U : Module.End ℚ (HQ X d)) : Prop :=
  Induced (P7SMOD.bdQ X (d + 1) d) (P7SMOD.bdQ X d (d - 1)) (P7SMOD.pushQ X d f) U

/-- `U` is the action of the vertex map `f` on `H~_d(X; ℤ)`. -/
def ActsZ {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) (f : V → V) (U : Module.End ℤ (F1.homology X d)) : Prop :=
  Induced (F1.bd X (d + 1) d) (F1.bd X d (d - 1)) (P4THIV.pushC X d f) U

/-- `U` is the action `g · φ = φ ∘ g⁻¹` of the vertex map `g` on `H~^d(X; ℤ)`: `U [φ] = [φ']` with `φ' ∘ g = φ` on chains. -/
def CoactsZ {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) (g : V → V) (U : Module.End ℤ (F1.cohomology X d)) : Prop :=
  ∀ φ : LinearMap.ker (F1.cobd X d (d + 1)), ∃ φ' : LinearMap.ker (F1.cobd X d (d + 1)),
    φ'.1.comp (P4THIV.pushC X d g) = φ.1 ∧ U (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ'

/-! ### Corollary 3.3 -/

section Block

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

/-- The chains of the parking complex `Σ` on its faces with `k` vertices. -/
noncomputable abbrev chainsOn (positive : Bool) (k : ℕ) : Submodule ℚ (Paper53.Chain B) :=
  Paper53.supportedChains ((Paper53.parkingComplex cs χ m positive).filter fun S => S.card = k)

/-- `H~_(n-1)(Σ; ℚ)`, with `Σ = CPF^(m)` (`positive = false`) or `Σ = CPF^(m),+` (`positive = true`): the cycles on the faces with `n` vertices
modulo the boundaries of the chains on the faces with `n + 1` vertices. -/
noncomputable abbrev HPark (positive : Bool) : Type :=
  ParkingHomology.Homology (Paper53.boundary cs χ m) (chainsOn cs χ m positive (Fintype.card B)) (chainsOn cs χ m positive (Fintype.card B + 1))

/-- `D_Σ(C)`: the restriction face `D(C)` for `CPF^(m)`, the positive restriction face `D⁺(C) = H⁻¹ D'(HC)` for `CPF^(m),+`. -/
noncomputable def DSig (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (positive : Bool) (C : Finset ((B →₀ ℝ) × ℕ)) : Finset ((B →₀ ℝ) × ℕ) :=
  if positive then P1BLK.Dpos χ m ρ' C else P1OF.Dset χ m ρ C

/-- The Coxeter blocks `B(C, zG) = {[f, zv] : D ⊆ f ⊆ C, v ∈ G}` of `Σ` (`C` a cluster of the family of `Σ`, `D = D_Σ(C)`, `G = W_{X_D}`), as sets of faces,
whose base flat `z X_D` lies in `Y`. -/
def blocksIn (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (positive : Bool) (Y : Submodule ℝ (B →₀ ℝ)) : Set (Set (Finset (FUSS.FussVtx B))) :=
  {S | ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (z : W), P1OF.IsCl χ m C ∧ (positive = true → ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
    S = PaperVII.RelativeAttachment.WallBlock cs χ (DSig cs χ m ρ ρ' positive C) C z ∧
    (P7DICT.xSpan χ (DSig cs χ m ρ ρ' positive C)).map (CoxeterSystem.geometricRepresentation cs z) ≤ Y}

end Block

/-- **Corollary 3.3 of the earlier paper on parabolic geometry and homology (The character, block form).** For every finite irreducible Coxeter system, every bicolouring, every `m ≥ 1`, both parking
complexes `Σ` and every `w`: the trace of `w` on `H~_(n-1)(Σ; ℚ)` is `det(w)` times the number of blocks whose base flat lies in `Fix(w)`. -/
def Cor3_3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, P1OF.IsLabOrd cs χ m ρ → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, P1OF.IsLabOrd cs (P1T51B.swapC χ) m ρ' →
    ∀ (positive : Bool) (w : W), ∃ U : Module.End ℚ (HPark cs χ m positive),
      ParkingHomology.InducedAction (Paper53.boundary cs χ m) (chainsOn cs χ m positive (Fintype.card B))
        (chainsOn cs χ m positive (Fintype.card B + 1)) (P1HOM.actCh cs w) U ∧
      ((LinearMap.trace ℚ _ U : ℚ) : ℝ) = LinearMap.det (CoxeterSystem.geometricRepresentation cs w) *
        ((blocksIn cs χ m ρ ρ' positive (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))).ncard : ℝ)

/-! ### Section 5: `m = 1`, `CPF = cpf Q.cs Q.chi`, `n = card Q.B`, `h = Q.chi.order`, `R = Rx`, `S = Fx S = Sx`, `SR = Fx SR`, `F ∘ w = Tmap F w` -/

/-- `CPF(W)`. -/
noncomputable abbrev CPF (Q : CoxFactor) : Finset (Finset (CPFVtx Q.B)) := cpf Q.cs Q.chi

/-- The degree `n - 1`. -/
abbrev top (Q : CoxFactor) : ℤ := (Fintype.card Q.B : ℤ) - 1

/-- `χ~(K(F, w))`, the empty face counted with `-1`. -/
noncomputable abbrev chit (Q : CoxFactor) (F : Refl) (w : Q.G) : ℤ := PaperVII.reducedEuler (Kfw Q.cs Q.chi F w)

/-- `N_F(w) = |χ~(K(F, w))|`. -/
noncomputable abbrev NF (Q : CoxFactor) (F : Refl) (w : Q.G) : ℕ := PaperVII.sphereNumber Q F w

/-- **Proposition 5.3 of the earlier paper on parabolic geometry and homology (The rotation).** -/
def Prop5_3 : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    -- (a) `R` has order exactly `h + 2`
    ((∀ v ∈ verts (CPF Q), (Rx Q.chi)^[Q.chi.order + 2] v = v) ∧
      ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 → ∃ v ∈ verts (CPF Q), (Rx Q.chi)^[k] v ≠ v) ∧
    -- (b) the lines of the vertex vectors are the one-dimensional flats; each carries `h + 2` vertices, one orbit of `R`
    ((∀ L : Submodule ℝ (Q.B →₀ ℝ), (∃ v ∈ verts (CPF Q), L = Submodule.span ℝ {v.pt}) ↔ (Module.finrank ℝ L = 1 ∧ P2T1.IsFlat Q.cs L)) ∧
      ∀ L : Submodule ℝ (Q.B →₀ ℝ), Module.finrank ℝ L = 1 → P2T1.IsFlat Q.cs L →
        {u | u ∈ verts (CPF Q) ∧ u.pt ∈ L}.ncard = Q.chi.order + 2 ∧
        ∃ v ∈ verts (CPF Q), {u | u ∈ verts (CPF Q) ∧ u.pt ∈ L} = {u | ∃ k : ℕ, (Rx Q.chi)^[k] v = u}) ∧
    ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 →
      -- (c) `R^k` fixes no vertex and maps no non-empty face onto itself
      ((∀ v ∈ verts (CPF Q), (Rx Q.chi)^[k] v ≠ v) ∧ ∀ s ∈ CPF Q, s.Nonempty → s.image ((Rx Q.chi)^[k]) ≠ s) ∧
      -- (d) the trace of `R^k` on `H~_(n-1)(CPF; ℚ)` is `(-1)^n`
      ∃ U : Module.End ℚ (HQ (CPF Q) (top Q)), ActsQ (CPF Q) (top Q) ((Rx Q.chi)^[k]) U ∧ LinearMap.trace ℚ _ U = (-1 : ℚ) ^ Fintype.card Q.B

def Cor5_8 : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ (F : Refl) (w : Q.G),
    let Y := PaperVII.fixedSquare Q w
    let d := Module.finrank ℝ Y
    let X := PaperVII.parkingOn Q Y
    let g := Tmap Q.chi F w

    ((∀ s ∈ X, s.image g ∈ X) ∧ ∀ v ∈ verts X, g (g v) = v) ∧
    -- `N_F(w) = (h + 1)^d - 2 rank_{F_2}(g - 1 | H_Y ⊗ F_2)`
    (∃ G : Module.End ℤ (F1.homology X ((d : ℤ) - 1)), ActsZ X ((d : ℤ) - 1) g G ∧
      (NF Q F w : ℤ) = ((Q.chi.order : ℤ) + 1) ^ d - 2 * (Module.finrank (ZMod 2) (LinearMap.range ((G - LinearMap.id).baseChange (ZMod 2))) : ℤ)) ∧

    (w ^ 2 = 1 → Y = ⊤ ∧ d = Fintype.card Q.B ∧ X = CPF Q)

/-- **Proposition 5.10 of the earlier paper on parabolic geometry and homology (One vanishing trace).** `Hq = H~_(n-1)(CPF; ℚ)`, `𝒰` the `(-1)^(n+1)`-eigenspace of `R` on `ℂ ⊗ Hq`, `T` the action of `wS`. -/
def Prop5_10 : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ w : Q.G,
    ∃ R T : Module.End ℚ (HQ (CPF Q) (top Q)), ActsQ (CPF Q) (top Q) (Rx Q.chi) R ∧ ActsQ (CPF Q) (top Q) (act Q.cs w ∘ Fx Q.chi Refl.S) T ∧
      ∃ hT : ∀ x ∈ Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1)),
          T.baseChange ℂ x ∈ Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1)),
        (NF Q Refl.S w = NF Q Refl.SR w ↔ LinearMap.trace ℂ _ ((T.baseChange ℂ).restrict hT) = 0)

/-- **Theorem 5.11 of the earlier paper on parabolic geometry and homology.** An isomorphism `Θ : H^(n-1)(CPF; ℤ) → H_(n-1)(CPF; ℤ)` with `uS Θ = (-1)^n Θ uSR` for all `u`, the group acting on cochains by
`g · φ = φ ∘ g⁻¹`; -/
def Thm5_11 : Prop :=
  ∀ Q : CoxFactor,
    (2 ≤ Fintype.card Q.B → ∃ Θ : F1.cohomology (CPF Q) (top Q) ≃ₗ[ℤ] F1.homology (CPF Q) (top Q), ∀ u : Q.G,
      ∃ (A : Module.End ℤ (F1.cohomology (CPF Q) (top Q))) (E : Module.End ℤ (F1.homology (CPF Q) (top Q))),
        CoactsZ (CPF Q) (top Q) (act Q.cs u ∘ Fx Q.chi Refl.SR) A ∧ ActsZ (CPF Q) (top Q) (act Q.cs u ∘ Fx Q.chi Refl.S) E ∧
        ∀ x, E (Θ x) = (-1 : ℤ) ^ Fintype.card Q.B • Θ (A x)) ∧
    ∀ w : Q.G, NF Q Refl.S w = NF Q Refl.SR w ∧ chit Q Refl.S w = (-1) ^ Fintype.card Q.B * chit Q Refl.SR w

/-- **Proposition 5.12 of the earlier paper on parabolic geometry and homology (The two modules).** `ρ` is the action of `W` on `Hq = H~_(n-1)(CPF; ℚ)`, `𝒰` the `(-1)^(n+1)`-eigenspace of `R` on `ℂ ⊗ Hq`,
`𝒰⁺ = ker(S - 1) ∩ 𝒰`, `𝒰⁻ = ker(S + 1) ∩ 𝒰`; `r`, `r⁺`, `r⁻` are the restrictions of the action of `W`. -/
def Prop5_12 : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    ∃ (ρ : Representation ℚ Q.G (HQ (CPF Q) (top Q))) (R S : Module.End ℚ (HQ (CPF Q) (top Q))),
      ((∀ w : Q.G, ActsQ (CPF Q) (top Q) (act Q.cs w) (ρ w)) ∧ ActsQ (CPF Q) (top Q) (Rx Q.chi) R ∧ ActsQ (CPF Q) (top Q) (Fx Q.chi Refl.S) S) ∧
      let U := Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1))
      let Up := LinearMap.ker (S.baseChange ℂ - LinearMap.id) ⊓ U
      let Um := LinearMap.ker (S.baseChange ℂ + LinearMap.id) ⊓ U
      ∃ (r : Representation ℂ Q.G U) (rp : Representation ℂ Q.G Up) (rm : Representation ℂ Q.G Um),
        -- the three spaces are `ℂW`-modules by the action of `W`
        ((∀ (w : Q.G) (x : U), (r w x : TensorProduct ℚ ℂ (HQ (CPF Q) (top Q))) = (ρ w).baseChange ℂ x) ∧
          (∀ (w : Q.G) (x : Up), (rp w x : TensorProduct ℚ ℂ (HQ (CPF Q) (top Q))) = (ρ w).baseChange ℂ x) ∧
          ∀ (w : Q.G) (x : Um), (rm w x : TensorProduct ℚ ℂ (HQ (CPF Q) (top Q))) = (ρ w).baseChange ℂ x) ∧
        -- `𝒰 = 𝒰⁺ ⊕ 𝒰⁻`
        (Up ⊔ Um = U ∧ Up ⊓ Um = ⊥) ∧
        -- `tr(wS | 𝒰) = χ_{𝒰⁺}(w) - χ_{𝒰⁻}(w)`
        (∃ hS : ∀ w : Q.G, ∀ x ∈ U, ((ρ w * S).baseChange ℂ) x ∈ U,
          ∀ w : Q.G, LinearMap.trace ℂ U (((ρ w * S).baseChange ℂ).restrict (hS w)) = rp.character w - rm.character w) ∧

        ((∀ w : Q.G, NF Q Refl.S w = NF Q Refl.SR w) ↔ Nonempty (rp.asModule ≃ₗ[MonoidAlgebra ℂ Q.G] rm.asModule))

/-- `F_K` fixes the vertices `(-α_i, y)`, `i ∈ K`, and sends every other vertex `(a, y)` to `(c_{K'} a, -y)`; and `R = S ∘ SR`.
(2) The three models of `N_F(w)`: the absolute Euler characteristic, the rank of the reduced integral homology of `K(F, w)` in its top degree, and the signed form
`(-1)^(r - 1) χ~(K(F, w))`. (3) A chain map induces at most one map on homology. -/
def Bridge : Prop :=
  (∀ Q : CoxFactor, ∀ v ∈ verts (CPF Q),
    (∀ F : Refl, Fx Q.chi F v =
      if ∃ i, Q.chi.colour i = P7REFL.fixCls F ∧ v.root = -simpleRoot i then v
      else ⟨CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!P7REFL.fixCls F)) v.root, -v.pt⟩) ∧
    Rx Q.chi v = Fx Q.chi Refl.S (Fx Q.chi Refl.SR v)) ∧
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    NF Q F w = Module.finrank ℤ (F1.homology (Kfw Q.cs Q.chi F w) (F1.dim (Kfw Q.cs Q.chi F w))) ∧ (NF Q F w : ℚ) = SG3N.NF Q F w) ∧
  ∀ (K C A D : Type) [CommRing K] [AddCommGroup C] [Module K C] [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
    (b' : C →ₗ[K] A) (b : A →ₗ[K] D) (p : A →ₗ[K] A) (U U' : Module.End K (Hlgy b' b)), Induced b' b p U → Induced b' b p U' → U = U'

/-- The six printed statements of the earlier paper on parabolic geometry and homology, one clause for each, and the bridge between the models.

Source. A step towards the fan paper, Example 13.6: general results on the two reflections and the rotation, of which the equal ranks of K_1 and K_2 in the example are the case A_3. The clauses are not numbered results of the present papers.

Hand proof. The theorem assembles seven statements that are proved in other modules, and carries them from cycles to homology. The complex CPF(W) has no faces of dimension n, so its homology in degree n - 1 is the space of the cycles, and a vertex map that keeps the faces acts on both in the same way.
`Cor3_3`: the trace of w on the top homology is det(w) p^(dim Fix(w)), p = mh + 1 for the complex and mh - 1 for its positive part; and p^(dim Y) is the number of the Coxeter blocks whose base flat is in Y. Put Y = Fix(w).
`Prop5_3`: R has order h + 2; the vertices on one line form one orbit of R with h + 2 elements; so R^k, 0 < k < h + 2, fixes no vertex. It also keeps no non-empty face, and the trace on the top homology is (-1)^n by the count of the invariant faces (`unitProof_P7ROT`).
`Cor5_8`: g = F o w acts as an involution on the complex over Y = ker(w^2 - 1), whose top homology has rank (h+1)^d. This homology is a sum of N_F(w) copies of Z, on which g is one common sign, and of c pairs of basis elements that g exchanges (the lattice theorem for such an involution).
So N_F(w) + 2c = (h+1)^d, and modulo 2 the map g - 1 is 0 on the copies of Z and has rank 1 on each pair, so its rank is c (`corollary56`).
`Prop5_10`: wS keeps the eigenspace U of R for (-1)^(n+1), and its trace there is 0 exactly if N_S(w) = N_SR(w) (`unitProof_P7P57C`). `Thm5_11`: the link map of the cluster complex gives an isomorphism of the top cohomology with the top homology that exchanges uSR and uS up to the sign (-1)^n (`unitProof_P6THAD`); and N_S(w) = N_SR(w) for all w (`unitProof_P6THMB`).
`Prop5_12`: U is the sum of its parts U^+ and U^- with S = 1 and S = -1. The trace of wS on U is the difference of the two characters, and it is 0 for all w exactly if the two modules are isomorphic (`unitProof_P7MODW`).
`Bridge`: the formulas for S and SR on the pairs (b, y), R = S o SR, the equality of three definitions of the number N_F(w), and the fact that a chain map induces only one map on homology.

Fidelity. n >= 2 in the clauses on R, S and SR. The numbers of the vertices, edges and triangles in the example are not in this theorem. -/
def UNIT_JOIN7A : Prop := Cor3_3 ∧ Prop5_3 ∧ Cor5_8 ∧ Prop5_10 ∧ Thm5_11 ∧ Prop5_12 ∧ Bridge

end JOIN7A

namespace HXJOIN7AAux

open Finset F1 F16 F18 JOIN7A
open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private boundary_pushC_of_isSimpAut from Library.Steps.Rotho
open private pushQ_comp pushQ_agrees from Library.Steps.P7smod
open private push_comp from Library.Steps.P7p59

/-! ### General homology -/

section General

variable {K C A D : Type} [CommRing K] [AddCommGroup C] [Module K C] [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
  {b' : C →ₗ[K] A} {b : A →ₗ[K] D}

theorem induced_unique (p : A →ₗ[K] A) (U U' : Module.End K (Hlgy b' b)) (h : Induced b' b p U) (h' : Induced b' b p U') : U = U' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z1, h1, e1⟩ := h z
  obtain ⟨z2, h2, e2⟩ := h' z
  rw [e1, e2, Subtype.ext (h1.trans h2.symm)]

theorem induced_exists (p : A →ₗ[K] A) (q : C →ₗ[K] C) (hb : ∀ z ∈ LinearMap.ker b, p z ∈ LinearMap.ker b) (hq : ∀ c, p (b' c) = b' (q c)) :
    ∃ U, Induced b' b p U := by
  refine ⟨Submodule.mapQ _ _ (p.restrict hb) ?_, fun z => ⟨⟨p z, hb z z.2⟩, rfl, rfl⟩⟩
  rintro z ⟨c, hc⟩
  exact ⟨q c, (hq c).symm.trans (congrArg p hc)⟩

theorem induced_comp {p p' : A →ₗ[K] A} {U U' : Module.End K (Hlgy b' b)} (h : Induced b' b p U) (h' : Induced b' b p' U') :
    Induced b' b (p.comp p') (U * U') := by
  intro z
  obtain ⟨z1, h1, e1⟩ := h' z
  obtain ⟨z2, h2, e2⟩ := h z1
  exact ⟨z2, h2.trans (congrArg p h1), (congrArg U e1).trans e2⟩

theorem induced_id : Induced b' b LinearMap.id 1 := fun z => ⟨z, rfl, rfl⟩

/-- With no boundaries, homology is the space of cycles. -/
noncomputable def cyc (h : LinearMap.range b' = ⊥) : LinearMap.ker b ≃ₗ[K] Hlgy b' b :=
  (Submodule.quotEquivOfEqBot _ (by rw [h, Submodule.comap_bot, Submodule.ker_subtype])).symm

theorem cyc_apply (h : LinearMap.range b' = ⊥) (z : LinearMap.ker b) : cyc h z = Submodule.Quotient.mk z := rfl

theorem trace_inter {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] (E : U ≃ₗ[K] V) (f : Module.End K U) (g : Module.End K V)
    (h : ∀ x, E (f x) = g (E x)) : LinearMap.trace K U f = LinearMap.trace K V g := by
  have : E.conj f = g := by
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply_apply, h, E.apply_symm_apply]
  rw [← this, LinearMap.trace_conj']

theorem trace_top (h : LinearMap.range b' = ⊥) (p : A →ₗ[K] A) (hp : ∀ z ∈ LinearMap.ker b, p z ∈ LinearMap.ker b) (U : Module.End K (Hlgy b' b))
    (hU : Induced b' b p U) : LinearMap.trace K _ U = LinearMap.trace K _ (p.restrict hp) := by
  symm
  refine trace_inter (cyc h) _ _ fun z => ?_
  obtain ⟨z', h1, h2⟩ := hU z
  have h3 : (p.restrict hp) z = z' := Subtype.ext h1.symm
  rw [cyc_apply, cyc_apply, h2, h3]

end General

/-! ### Rational chains -/

section Rational

variable {V : Type} [LinearOrder V]

theorem bdQ_pushQ (X : Finset (Finset V)) (f : V → V) (hf : IsSimpAut X f) (hX : ∀ s ∈ X, s ⊆ verts X) (m n : ℤ) (z : faces X m → ℚ) :
    P7SMOD.bdQ X m n (P7SMOD.pushQ X m f z) = P7SMOD.pushQ X n f (P7SMOD.bdQ X m n z) := by
  let D := bdMatrix X m n
  let A := P4THIV.pushMatrix X m f
  let B := P4THIV.pushMatrix X n f
  have h : D * A = B * D := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx := boundary_pushC_of_isSimpAut X f hf hX m n x
    change D.mulVec (A.mulVec x) = B.mulVec (D.mulVec x) at hx
    simpa only [Matrix.mulVec_mulVec] using hx
  change (D.map (Int.castRingHom ℚ)).mulVec ((A.map (Int.castRingHom ℚ)).mulVec z) =
    (B.map (Int.castRingHom ℚ)).mulVec ((D.map (Int.castRingHom ℚ)).mulVec z)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem pushQ_keeps (X : Finset (Finset V)) (f : V → V) (hf : IsSimpAut X f) (hX : ∀ s ∈ X, s ⊆ verts X) (d : ℤ) :
    ∀ z ∈ LinearMap.ker (P7SMOD.bdQ X d (d - 1)), P7SMOD.pushQ X d f z ∈ LinearMap.ker (P7SMOD.bdQ X d (d - 1)) := by
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  rw [bdQ_pushQ X f hf hX, hz, map_zero]

theorem actsQ_exists (X : Finset (Finset V)) (f : V → V) (hf : IsSimpAut X f) (hX : ∀ s ∈ X, s ⊆ verts X) (d : ℤ) : ∃ U, ActsQ X d f U :=
  induced_exists _ (P7SMOD.pushQ X (d + 1) f) (pushQ_keeps X f hf hX d) fun c => (bdQ_pushQ X f hf hX _ _ c).symm

theorem actsQ_congr (X : Finset (Finset V)) {f g : V → V} (hX : ∀ s ∈ X, s ⊆ verts X) (d : ℤ) (h : ∀ v ∈ verts X, f v = g v) {U} (hU : ActsQ X d f U) :
    ActsQ X d g U := by
  unfold ActsQ at hU ⊢
  have he : P7SMOD.pushQ X d f = P7SMOD.pushQ X d g := pushQ_agrees hX d h
  rwa [← he]

theorem actsQ_comp (X : Finset (Finset V)) {f g : V → V} (hf : IsSimpAut X f) (hg : IsSimpAut X g) (hX : ∀ s ∈ X, s ⊆ verts X) (d : ℤ) {U U'}
    (hU : ActsQ X d f U) (hU' : ActsQ X d g U') : ActsQ X d (f ∘ g) (U * U') := by
  unfold ActsQ at hU hU' ⊢
  rw [pushQ_comp hX hf hg]
  exact induced_comp hU hU'

theorem pushQ_id (X : Finset (Finset V)) (d : ℤ) : P7SMOD.pushQ X d id = LinearMap.id := by
  classical
  have hm : (P4THIV.pushMatrix X d id).map (Int.castRingHom ℚ) = 1 := by
    ext t s : 1
    simp only [Matrix.map_apply, P4THIV.pushMatrix, Finset.image_id, Matrix.one_apply]
    by_cases hs : t = s
    · subst t
      have hbad (p : V × V) : ¬ (p.1 < p.2 ∧ p.2 < p.1) := fun h => lt_asymm h.1 h.2
      simp [P4THIV.isgn, hbad]
    · have hst : s.val ≠ t.val := fun h => hs (Subtype.ext h.symm)
      simp [hs, hst]
  change ((P4THIV.pushMatrix X d id).map (Int.castRingHom ℚ)).mulVecLin = _
  rw [hm, Matrix.mulVecLin_one]

theorem no_boundaries (X : Finset (Finset V)) : LinearMap.range (P7SMOD.bdQ X (dim X + 1) (dim X)) = ⊥ := by
  have : IsEmpty (faces X (dim X + 1)) := by
    refine ⟨fun s => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp s.2
    have h3 := Finset.le_sup (f := Finset.card) h1
    unfold F1.dim at h2
    omega
  refine LinearMap.range_eq_bot.mpr (LinearMap.ext fun c => ?_)
  rw [Subsingleton.elim c 0, map_zero, map_zero]

end Rational

theorem cpf_verts (Q : CoxFactor) : ∀ s ∈ CPF Q, s ⊆ verts (CPF Q) := (P7LIBF.unitProof_P7LIBF.1 Q).1.2.1

/-! ### The numbers `N_F(w)` -/

theorem nf_signed (Q : CoxFactor) (F : Refl) (w : Q.G) : (NF Q F w : ℚ) = SG3N.NF Q F w := by
  have h0 := SG3N.unitProof_SG3N.2 Q F w
  have hr : LCTRE.rchi (Kfw Q.cs Q.chi F w) = PaperVII.reducedEuler (Kfw Q.cs Q.chi F w) := by
    simp [LCTRE.rchi, PaperVII.reducedEuler, Finset.sum_neg_distrib]
  have hs (j : ℤ) : |LTJ.sg j| = 1 := by
    unfold LTJ.sg
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ j) with h | h <;> simp [h]
  rw [← abs_of_nonneg h0, SG3N.NF, abs_mul, hs, one_mul, hr]
  change (((PaperVII.reducedEuler (Kfw Q.cs Q.chi F w)).natAbs : ℕ) : ℚ) = _
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem nf_iff (Q : CoxFactor) (w : Q.G) : NF Q Refl.S w = NF Q Refl.SR w ↔ SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w := by
  rw [← nf_signed, ← nf_signed, Nat.cast_inj]

theorem bridge : Bridge := by
  refine ⟨fun Q v hv => ⟨fun F => (P7REFL.unitProof_P7REFL Q).2.1 F v hv, ?_⟩, fun Q F w => ⟨?_, nf_signed Q F w⟩, fun K C A D _ _ _ _ _ _ _ b' b p U U' h h' => induced_unique p U U' h h'⟩
  · exact (F52.Shared.fx_fx Q Refl.S (((P7LIBF.unitProof_P7LIBF.1 Q).2.2.2.1 1).1.mapsTo hv)).symm
  have h := HXP6THMBAux.sphereNumber_eq Q F w
  have hr : LCTRE.rchi (Kfw Q.cs Q.chi F w) = PaperVII.reducedEuler (Kfw Q.cs Q.chi F w) := by
    simp [LCTRE.rchi, PaperVII.reducedEuler, Finset.sum_neg_distrib]
  rw [hr] at h
  exact h.symm

/-! ### Proposition 5.3 -/

theorem prop5_3 : Prop5_3 := by
  intro Q hn
  obtain ⟨ha, ⟨hb1, hb2⟩, hk⟩ := P7ROT.unitProof_P7ROT Q hn
  refine ⟨ha, ⟨fun L => (hb1 L).symm, fun L h1 h2 => ?_⟩, fun k h0 h1 => ⟨(hk k h0 h1).1, ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := (hb1 L).mp ⟨h1, h2⟩
    refine ⟨(hb2 v hv).2, v, hv, Set.ext fun u => ⟨fun hu => ?_, ?_⟩⟩
    · obtain ⟨k, -, hk⟩ := ((hb2 v hv).1 u hu.1).mp hu.2
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      have hp : 0 < Q.chi.order + 2 := by omega
      have hper := ha.1 v hv
      have he : (Rx Q.chi)^[k % (Q.chi.order + 2)] v = (Rx Q.chi)^[k] v := (show Function.IsPeriodicPt _ _ _ from hper).iterate_mod_apply k
      have hm : (Rx Q.chi)^[k] v ∈ verts (CPF Q) := ((P7LIBF.unitProof_P7LIBF.1 Q).2.2.2.1 k).1.mapsTo hv
      exact ⟨hm, ((hb2 v hv).1 _ hm).mpr ⟨_, Nat.mod_lt _ hp, he⟩⟩
  · obtain ⟨hT, ht⟩ := (hk k h0 h1).2
    have key : ∀ d : ℤ, d = dim (CPF Q) → ∃ U : Module.End ℚ (HQ (CPF Q) d), ActsQ (CPF Q) d ((Rx Q.chi)^[k]) U ∧
        LinearMap.trace ℚ _ U = (-1 : ℚ) ^ Fintype.card Q.B := by
      intro d hd
      subst hd
      obtain ⟨U, hU⟩ := actsQ_exists (CPF Q) _ ((P7LIBF.unitProof_P7LIBF.1 Q).2.2.2.1 k) (cpf_verts Q) (dim (CPF Q))
      exact ⟨U, hU, (trace_top (no_boundaries _) _ hT U hU).trans ht⟩
    exact key _ (P4THIVLat.cpfDim Q).symm

end HXJOIN7AAux

namespace HXJOIN7AAux

open Finset F1 F16 F18 JOIN7A
open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private push_comp from Library.Steps.P7p59

/-! ### From `ℂ ⊗ H~(X; ℚ)` to the complex cycles -/

theorem coords_tmul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (x : ι → ℚ) :
    TensorProduct.piScalarRight ℚ ℂ ℂ ι (c ⊗ₜ[ℚ] x) = c • (fun i => ((x i : ℚ) : ℂ)) := by
  funext i
  simp [Algebra.smul_def, mul_comm]

theorem cast_mulVec {ι κ : Type} [Fintype ι] (D : Matrix κ ι ℤ) (z : ι → ℚ) :
    (fun i => (((D.map (Int.cast : ℤ → ℚ)).mulVecLin z i : ℚ) : ℂ)) = (D.map (Int.cast : ℤ → ℂ)).mulVecLin (fun i => ((z i : ℚ) : ℂ)) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

theorem coords_baseChange {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (D : Matrix κ ι ℤ) (x : ℂ ⊗[ℚ] (ι → ℚ)) :
    TensorProduct.piScalarRight ℚ ℂ ℂ κ (((D.map (Int.cast : ℤ → ℚ)).mulVecLin).baseChange ℂ x) =
      (D.map (Int.cast : ℤ → ℂ)).mulVecLin (TensorProduct.piScalarRight ℚ ℂ ℂ ι x) := by
  induction x with
  | tmul c z => rw [LinearMap.baseChange_tmul, coords_tmul, coords_tmul, map_smul, cast_mulVec]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem complexCycles {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (D : Matrix κ ι ℤ) :
    ∃ E : ℂ ⊗[ℚ] LinearMap.ker (D.map (Int.cast : ℤ → ℚ)).mulVecLin ≃ₗ[ℂ] LinearMap.ker (D.map (Int.cast : ℤ → ℂ)).mulVecLin,
      ∀ (c : ℂ) (z : LinearMap.ker (D.map (Int.cast : ℤ → ℚ)).mulVecLin), (E (c ⊗ₜ[ℚ] z) : ι → ℂ) = c • (fun i => ((z.1 i : ℚ) : ℂ)) := by
  let b := (D.map (Int.cast : ℤ → ℚ)).mulVecLin
  let bC := (D.map (Int.cast : ℤ → ℂ)).mulVecLin
  let e := TensorProduct.piScalarRight ℚ ℂ ℂ ι
  let e' := TensorProduct.piScalarRight ℚ ℂ ℂ κ
  have hmap : (b.baseChange ℂ).ker.map e.toLinearMap = bC.ker := by
    ext y : 1
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hz : b.baseChange ℂ x = 0 := LinearMap.mem_ker.mp hx
      change bC (e x) = 0
      have hh : e' (b.baseChange ℂ x) = bC (e x) := coords_baseChange D x
      rw [← hh, hz, map_zero]
    · intro hy
      have hz : bC y = 0 := LinearMap.mem_ker.mp hy
      refine ⟨e.symm y, LinearMap.mem_ker.mpr (e'.injective ?_), e.apply_symm_apply y⟩
      have hh : e' (b.baseChange ℂ (e.symm y)) = bC (e (e.symm y)) := coords_baseChange D (e.symm y)
      rw [hh, e.apply_symm_apply, hz, map_zero]
  exact ⟨(LinearMap.tensorKerEquiv ℂ ℂ b).trans (e.ofSubmodules _ _ hmap), fun c z => coords_tmul c z.1⟩

theorem complexify {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ) (h : LinearMap.range (P7SMOD.bdQ X (d + 1) d) = ⊥) :
    ∃ Ψ : ℂ ⊗[ℚ] HQ X d ≃ₗ[ℂ] LinearMap.ker (P7P59.bdC X d (d - 1)),
      ∀ (f : V → V) (U : Module.End ℚ (HQ X d)), ActsQ X d f U → ∀ x, (Ψ (U.baseChange ℂ x) : faces X d → ℂ) = P7P59.pushMapC X d f (Ψ x) := by
  obtain ⟨E, hE⟩ := complexCycles (bdMatrix X d (d - 1))
  let Ψ : ℂ ⊗[ℚ] HQ X d ≃ₗ[ℂ] LinearMap.ker (P7P59.bdC X d (d - 1)) := ((cyc h).symm.baseChange ℚ ℂ _ _).trans E
  have hΨ (c : ℂ) (z : LinearMap.ker (P7SMOD.bdQ X d (d - 1))) :
      (Ψ (c ⊗ₜ[ℚ] (Submodule.Quotient.mk z : HQ X d)) : faces X d → ℂ) = c • (fun i => ((z.1 i : ℚ) : ℂ)) := by
    have h1 : (cyc h).symm (Submodule.Quotient.mk z) = z := (cyc h).symm_apply_apply z
    exact (congrArg (fun y : LinearMap.ker (P7SMOD.bdQ X d (d - 1)) => (E (c ⊗ₜ[ℚ] y) : faces X d → ℂ)) h1).trans (hE c z)
  refine ⟨Ψ, fun f U hU x => ?_⟩
  induction x with
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul c y =>
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z', h1, h2⟩ := hU z
    rw [LinearMap.baseChange_tmul, h2, hΨ, hΨ, h1, map_smul]
    congr 1
    exact cast_mulVec (P4THIV.pushMatrix X d f) z.1

/-- A linear equivalence onto `N` restricts to the subspaces that correspond to each other. -/
theorem subequiv {M A : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup A] [Module ℂ A] {N : Submodule ℂ A} (Ψ : M ≃ₗ[ℂ] N) (U : Submodule ℂ M)
    (V : Submodule ℂ A) (hV : V ≤ N) (h : ∀ x, x ∈ U ↔ (Ψ x : A) ∈ V) : ∃ E : U ≃ₗ[ℂ] V, ∀ x, (E x : A) = Ψ x := by
  let g : U →ₗ[ℂ] V := ((N.subtype.comp Ψ.toLinearMap).comp U.subtype).codRestrict V fun x => (h x).mp x.2
  refine ⟨LinearEquiv.ofBijective g ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x => rfl⟩
  · have h1 : ((g x : V) : A) = g y := congrArg Subtype.val hxy
    exact Subtype.ext (Ψ.injective (Subtype.ext h1))
  · have hy : (Ψ (Ψ.symm ⟨y, hV y.2⟩) : A) = y := congrArg Subtype.val (Ψ.apply_symm_apply _)
    exact ⟨⟨Ψ.symm ⟨y, hV y.2⟩, (h _).mpr (by rw [hy]; exact y.2)⟩, Subtype.ext hy⟩

/-! ### Propositions 5.10 and 5.12 -/

theorem mem_eig_iff {V : Type} [LinearOrder V] {X : Finset (Finset V)} {d : ℤ} (Ψ : ℂ ⊗[ℚ] HQ X d ≃ₗ[ℂ] LinearMap.ker (P7P59.bdC X d (d - 1)))
    {f : V → V} {U : Module.End ℚ (HQ X d)} (hU : ∀ x, (Ψ (U.baseChange ℂ x) : faces X d → ℂ) = P7P59.pushMapC X d f (Ψ x)) (e : ℂ) (x) :
    U.baseChange ℂ x = e • x ↔ P7P59.pushMapC X d f (Ψ x) = e • (Ψ x : faces X d → ℂ) := by
  rw [← hU, ← Submodule.coe_smul, ← map_smul]
  exact ⟨fun h => by rw [h], fun h => Ψ.injective (Subtype.ext h)⟩

theorem mem_all (Q : CoxFactor) (Ψ : ℂ ⊗[ℚ] HQ (CPF Q) (dim (CPF Q)) ≃ₗ[ℂ] LinearMap.ker (P7P59.bdC (CPF Q) (dim (CPF Q)) (dim (CPF Q) - 1)))
    {R : Module.End ℚ (HQ (CPF Q) (dim (CPF Q)))}
    (hR : ∀ x, (Ψ (R.baseChange ℂ x) : faces (CPF Q) (dim (CPF Q)) → ℂ) = P7P59.pushMapC (CPF Q) (dim (CPF Q)) (Rx Q.chi) (Ψ x)) (x) :
    x ∈ Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) ↔ (Ψ x : faces (CPF Q) (dim (CPF Q)) → ℂ) ∈ P7P59.Uall Q := by
  rw [Module.End.mem_eigenspace_iff, mem_eig_iff Ψ hR]
  unfold P7P59.Uall
  rw [Submodule.mem_inf, LinearMap.mem_ker (f := _ - _), LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => ⟨(Ψ x).2, h⟩, fun h => h.2⟩

theorem ws_eq (Q : CoxFactor) (w : Q.G) :
    P7P59.pushMapC (CPF Q) (dim (CPF Q)) (act Q.cs w ∘ Fx Q.chi Refl.S) = P7P59.wS Q w :=
  push_comp (cpf_verts Q) ((P7LIBF.unitProof_P7LIBF.1 Q).2.1.2.2 w) ((P7LIBF.unitProof_P7LIBF.1 Q).2.2.1 Refl.S).1 _

set_option maxHeartbeats 2000000 in
theorem prop5_10 : Prop5_10 := by
  intro Q hn w
  have hv := cpf_verts Q
  have hL := P7LIBF.unitProof_P7LIBF.1 Q
  have hr : IsSimpAut (CPF Q) (Rx Q.chi) := hL.2.2.2.1 1
  have key : ∀ d : ℤ, d = dim (CPF Q) →
    ∃ R T : Module.End ℚ (HQ (CPF Q) d), ActsQ (CPF Q) d (Rx Q.chi) R ∧ ActsQ (CPF Q) d (act Q.cs w ∘ Fx Q.chi Refl.S) T ∧
      ∃ hT : ∀ x ∈ Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1)),
          T.baseChange ℂ x ∈ Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1)),
        (NF Q Refl.S w = NF Q Refl.SR w ↔ LinearMap.trace ℂ _ ((T.baseChange ℂ).restrict hT) = 0) := by
    intro d hd
    subst hd
    obtain ⟨R, hR⟩ := actsQ_exists (CPF Q) _ hr hv (dim (CPF Q))
    obtain ⟨T, hT⟩ := actsQ_exists (CPF Q) (act Q.cs w ∘ Fx Q.chi Refl.S)
      (P7LIBF.unitProof_P7LIBF.2.1 _ _ _ _ (hL.2.1.2.2 w) (hL.2.2.1 Refl.S).1) hv (dim (CPF Q))
    obtain ⟨Ψ, hΨ⟩ := complexify (CPF Q) (dim (CPF Q)) (no_boundaries _)
    have hm := mem_all Q Ψ (hΨ _ R hR)
    have hs : ∀ x, (Ψ (T.baseChange ℂ x) : faces (CPF Q) (dim (CPF Q)) → ℂ) = P7P59.wS Q w (Ψ x) := fun x => by rw [hΨ _ T hT, ws_eq]
    have hU : ∀ x ∈ P7P59.Uall Q, P7P59.wS Q w x ∈ P7P59.Uall Q := P7P57C.unitProof_P7P57C.1 Q hn w
    have hTU : ∀ x ∈ Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1)),
        T.baseChange ℂ x ∈ Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) := fun x hx => by
      rw [hm, hs]
      exact hU _ ((hm x).mp hx)
    refine ⟨R, T, hR, hT, hTU, ?_⟩
    obtain ⟨E, hE⟩ := subequiv Ψ _ (P7P59.Uall Q) inf_le_left hm
    have htr := trace_inter E ((T.baseChange ℂ).restrict hTU) ((P7P59.wS Q w).restrict hU) fun x => Subtype.ext (by
      rw [hE]
      change (Ψ (T.baseChange ℂ x) : faces (CPF Q) (dim (CPF Q)) → ℂ) = P7P59.wS Q w (E x)
      rw [hs, hE])
    rw [nf_iff, htr]
    exact P7P57C.unitProof_P7P57C.2 Q hn w hU
  exact key _ (P4THIVLat.cpfDim Q).symm

/-- The restriction to a stable subspace of the action on `ℂ ⊗ H`. -/
noncomputable def subRep {G H : Type} [Group G] [AddCommGroup H] [Module ℚ H] (ρ : Representation ℚ G H) (P : Submodule ℂ (ℂ ⊗[ℚ] H))
    (hP : ∀ g, ∀ x ∈ P, (ρ g).baseChange ℂ x ∈ P) : Representation ℂ G P where
  toFun g := ((ρ g).baseChange ℂ).restrict (hP g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    change (ρ 1).baseChange ℂ x.1 = x.1
    rw [map_one]
    change (LinearMap.id : H →ₗ[ℚ] H).baseChange ℂ x.1 = x.1
    rw [LinearMap.baseChange_id]; rfl)
  map_mul' g g' := LinearMap.ext fun x => Subtype.ext (by
    change (ρ (g * g')).baseChange ℂ x.1 = (ρ g).baseChange ℂ ((ρ g').baseChange ℂ x.1)
    rw [map_mul]
    change ((ρ g).comp (ρ g')).baseChange ℂ x.1 = _
    rw [LinearMap.baseChange_comp]; rfl)

theorem mod_iso {G P P' : Type} [Group G] [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P'] (ρ : Representation ℂ G P)
    (σ : Representation ℂ G P') (e : P ≃ₗ[ℂ] P') (h : ∀ g x, e (ρ g x) = σ g (e x)) : Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] σ.asModule) :=
  ⟨HXP7C511Aux.groupAlgebraEquiv ρ σ e h⟩

theorem modules_iff {A M M' N N' : Type} [Semiring A] [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [AddCommMonoid N] [Module A N]
    [AddCommMonoid N'] [Module A N'] (a : Nonempty (M ≃ₗ[A] M')) (b : Nonempty (N ≃ₗ[A] N')) : Nonempty (M' ≃ₗ[A] N') ↔ Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact ⟨fun ⟨e⟩ => ⟨(a.trans e).trans b.symm⟩, fun ⟨e⟩ => ⟨(a.symm.trans e).trans b⟩⟩

theorem exists_rep (Q : CoxFactor) (d : ℤ) : ∃ ρ : Representation ℚ Q.G (HQ (CPF Q) d), ∀ w, ActsQ (CPF Q) d (act Q.cs w) (ρ w) := by
  have hv := cpf_verts Q
  have hL := P7LIBF.unitProof_P7LIBF.1 Q
  choose U hU using fun w : Q.G => actsQ_exists (CPF Q) _ (hL.2.1.2.2 w) hv d
  refine ⟨{ toFun := U, map_one' := ?_, map_mul' := fun u v => ?_ }, hU⟩
  · have h1 : act Q.cs (1 : Q.G) = id := funext hL.2.1.1
    refine induced_unique _ _ _ (hU 1) ?_
    rw [h1, pushQ_id]
    exact induced_id
  · have h1 : act Q.cs (u * v) = act Q.cs u ∘ act Q.cs v := funext (hL.2.1.2.1 u v)
    refine induced_unique _ _ _ (hU (u * v)) ?_
    rw [h1]
    exact actsQ_comp _ (hL.2.1.2.2 u) (hL.2.1.2.2 v) hv d (hU u) (hU v)

/-- The body of Proposition 5.12 in a free degree `d`. -/
def At12 (Q : CoxFactor) (d : ℤ) : Prop :=
    ∃ (ρ : Representation ℚ Q.G (HQ (CPF Q) d)) (R S : Module.End ℚ (HQ (CPF Q) d)),
      ((∀ w : Q.G, ActsQ (CPF Q) d (act Q.cs w) (ρ w)) ∧ ActsQ (CPF Q) d (Rx Q.chi) R ∧ ActsQ (CPF Q) d (Fx Q.chi Refl.S) S) ∧
      let U := Module.End.eigenspace (R.baseChange ℂ) ((-1 : ℂ) ^ (Fintype.card Q.B + 1))
      let Up := LinearMap.ker (S.baseChange ℂ - LinearMap.id) ⊓ U
      let Um := LinearMap.ker (S.baseChange ℂ + LinearMap.id) ⊓ U
      ∃ (r : Representation ℂ Q.G U) (rp : Representation ℂ Q.G Up) (rm : Representation ℂ Q.G Um),
        -- the three spaces are `ℂW`-modules by the action of `W`
        ((∀ (w : Q.G) (x : U), (r w x : TensorProduct ℚ ℂ (HQ (CPF Q) d)) = (ρ w).baseChange ℂ x) ∧
          (∀ (w : Q.G) (x : Up), (rp w x : TensorProduct ℚ ℂ (HQ (CPF Q) d)) = (ρ w).baseChange ℂ x) ∧
          ∀ (w : Q.G) (x : Um), (rm w x : TensorProduct ℚ ℂ (HQ (CPF Q) d)) = (ρ w).baseChange ℂ x) ∧
        -- `𝒰 = 𝒰⁺ ⊕ 𝒰⁻`
        (Up ⊔ Um = U ∧ Up ⊓ Um = ⊥) ∧
        -- `tr(wS | 𝒰) = χ_{𝒰⁺}(w) - χ_{𝒰⁻}(w)`
        (∃ hS : ∀ w : Q.G, ∀ x ∈ U, ((ρ w * S).baseChange ℂ) x ∈ U,
          ∀ w : Q.G, LinearMap.trace ℂ U (((ρ w * S).baseChange ℂ).restrict (hS w)) = rp.character w - rm.character w) ∧

        ((∀ w : Q.G, NF Q Refl.S w = NF Q Refl.SR w) ↔ Nonempty (rp.asModule ≃ₗ[MonoidAlgebra ℂ Q.G] rm.asModule))

set_option maxHeartbeats 4000000 in
theorem prop5_12 : Prop5_12 := by
  intro Q hn
  have key : ∀ d : ℤ, d = dim (CPF Q) → At12 Q d → At12 Q (top Q) := fun d hd h => by
    rw [hd, P4THIVLat.cpfDim Q] at h
    exact h
  refine key _ rfl ?_
  have hv := cpf_verts Q
  have hL := P7LIBF.unitProof_P7LIBF.1 Q
  have hr : IsSimpAut (CPF Q) (Rx Q.chi) := hL.2.2.2.1 1
  obtain ⟨ρ, hρ⟩ := exists_rep Q (dim (CPF Q))
  obtain ⟨R, hR⟩ := actsQ_exists (CPF Q) _ hr hv (dim (CPF Q))
  obtain ⟨S, hS⟩ := actsQ_exists (CPF Q) (Fx Q.chi Refl.S) (hL.2.2.1 Refl.S).1 hv (dim (CPF Q))
  refine ⟨ρ, R, S, ⟨hρ, hR, hS⟩, ?_⟩
  intro U Up Um
  obtain ⟨Ψ, hΨ⟩ := complexify (CPF Q) (dim (CPF Q)) (no_boundaries _)
  obtain ⟨r, rp, rm, ⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨hSt, hTr⟩, hIff⟩ := P7MODW.unitProof_P7MODW Q hn
  have hm : ∀ x, x ∈ U ↔ (Ψ x : faces (CPF Q) (dim (CPF Q)) → ℂ) ∈ P7P59.Uall Q := mem_all Q Ψ (hΨ _ R hR)
  have hmp : ∀ x, x ∈ Up ↔ (Ψ x : faces (CPF Q) (dim (CPF Q)) → ℂ) ∈ P7P59.Uplus Q := fun x => by
    have h := mem_eig_iff Ψ (hΨ _ S hS) 1 x
    rw [one_smul, one_smul] at h
    change (x ∈ LinearMap.ker (S.baseChange ℂ - LinearMap.id) ∧ x ∈ U) ↔ (_ ∈ P7P59.Uall Q ∧ _ ∈ LinearMap.ker (_ - LinearMap.id))
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, sub_eq_zero, hm, and_comm]
    exact and_congr_right fun _ => h
  have hmm : ∀ x, x ∈ Um ↔ (Ψ x : faces (CPF Q) (dim (CPF Q)) → ℂ) ∈ P7P59.Uminus Q := fun x => by
    have h := mem_eig_iff Ψ (hΨ _ S hS) (-1) x
    rw [neg_one_smul, neg_one_smul] at h
    change (x ∈ LinearMap.ker (S.baseChange ℂ + LinearMap.id) ∧ x ∈ U) ↔ (_ ∈ P7P59.Uall Q ∧ _ ∈ LinearMap.ker (_ + LinearMap.id))
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.add_apply, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, hm, and_comm]
    exact and_congr_right fun _ => h
  have hact : ∀ (w : Q.G) x, (Ψ ((ρ w).baseChange ℂ x) : faces (CPF Q) (dim (CPF Q)) → ℂ) = P7P59.wAct Q w (Ψ x) := fun w x => hΨ _ _ (hρ w) x
  have sU : ∀ w, ∀ x ∈ U, (ρ w).baseChange ℂ x ∈ U := fun w x hx => by
    rw [hm, hact, ← h1 w ⟨_, (hm x).mp hx⟩]; exact (r w _).2
  have sUp : ∀ w, ∀ x ∈ Up, (ρ w).baseChange ℂ x ∈ Up := fun w x hx => by
    rw [hmp, hact, ← h2 w ⟨_, (hmp x).mp hx⟩]; exact (rp w _).2
  have sUm : ∀ w, ∀ x ∈ Um, (ρ w).baseChange ℂ x ∈ Um := fun w x hx => by
    rw [hmm, hact, ← h3 w ⟨_, (hmm x).mp hx⟩]; exact (rm w _).2
  obtain ⟨E, hE⟩ := subequiv Ψ U (P7P59.Uall Q) inf_le_left hm
  obtain ⟨Ep, hEp⟩ := subequiv Ψ Up (P7P59.Uplus Q) (inf_le_left.trans inf_le_left) hmp
  obtain ⟨Em, hEm⟩ := subequiv Ψ Um (P7P59.Uminus Q) (inf_le_left.trans inf_le_left) hmm
  have iE : ∀ w x, Ep (subRep ρ Up sUp w x) = rp w (Ep x) := fun w x => Subtype.ext (by
    rw [hEp, h2, hEp]; exact hact w x)
  have iM : ∀ w x, Em (subRep ρ Um sUm w x) = rm w (Em x) := fun w x => Subtype.ext (by
    rw [hEm, h3, hEm]; exact hact w x)
  have hws : ∀ (w : Q.G) x, (Ψ ((ρ w * S).baseChange ℂ x) : faces (CPF Q) (dim (CPF Q)) → ℂ) = P7P59.wS Q w (Ψ x) := fun w x => by
    rw [hΨ _ _ (actsQ_comp _ (hL.2.1.2.2 w) (hL.2.2.1 Refl.S).1 hv _ (hρ w) hS), ws_eq]
  have hSU : ∀ w : Q.G, ∀ x ∈ U, ((ρ w * S).baseChange ℂ) x ∈ U := fun w x hx => by
    rw [hm, hws]; exact hSt w _ ((hm x).mp hx)
  refine ⟨subRep ρ U sU, subRep ρ Up sUp, subRep ρ Um sUm, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_⟩, ⟨hSU, fun w => ?_⟩, ?_⟩
  · apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro x hx
    have h6 := (hm x).mp hx
    rw [← h4] at h6
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h6
    refine Submodule.mem_sup.mpr ⟨Ep.symm ⟨y, hy⟩, (Ep.symm ⟨y, hy⟩).2, Em.symm ⟨z, hz⟩, (Em.symm ⟨z, hz⟩).2, Ψ.injective (Subtype.ext ?_)⟩
    rw [map_add, Submodule.coe_add, ← hEp, ← hEm, Ep.apply_symm_apply, Em.apply_symm_apply]
    exact hyz
  · rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    have h6 : (Ψ x : faces (CPF Q) (dim (CPF Q)) → ℂ) ∈ P7P59.Uplus Q ⊓ P7P59.Uminus Q := ⟨(hmp x).mp hx, (hmm x).mp hx'⟩
    rw [h5, Submodule.mem_bot] at h6
    exact (Submodule.mem_bot ℂ).mpr (Ψ.injective (Subtype.ext (h6.trans (by rw [map_zero]; rfl))))
  · have ha : (subRep ρ Up sUp).character w = rp.character w := trace_inter Ep _ _ (iE w)
    have hb : (subRep ρ Um sUm).character w = rm.character w := trace_inter Em _ _ (iM w)
    rw [ha, hb, ← hTr w]
    refine trace_inter E _ _ fun x => Subtype.ext ?_
    rw [hE]
    change (Ψ ((ρ w * S).baseChange ℂ x) : faces (CPF Q) (dim (CPF Q)) → ℂ) = P7P59.wS Q w (E x)
    rw [hws, hE]
  · refine (forall_congr' fun w => nf_iff Q w).trans (hIff.trans ?_)
    exact modules_iff (mod_iso _ rp Ep iE) (mod_iso _ rm Em iM)

end HXJOIN7AAux

namespace HXJOIN7AAux

open Finset F1 F16 F18 JOIN7A

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private vertex_of_face parkingOn_isComplex image_restricted from Library.Steps.P7c56mod2

/-! ### The chain map of a vertex map that permutes the faces -/

section Push

variable {V : Type} [LinearOrder V]

theorem isgn_sq (g : V → V) (s : Finset V) : P4THIV.isgn g s * P4THIV.isgn g s = 1 := by
  unfold P4THIV.isgn
  rw [← mul_pow]
  simp

theorem push_unique (X : Finset (Finset V)) (d : ℤ) (g : V → V) (z c : Chains X d)
    (hs : ∀ t' : faces X d, ∃ t : faces X d, t'.1 = t.1.image g ∧ c t' = P4THIV.isgn g t.1 * z t)
    (hi : ∀ t₁ t₂ : faces X d, t₁.1.image g = t₂.1.image g → t₁ = t₂) : c = P4THIV.pushC X d g z := by
  funext t'
  obtain ⟨t, h1, h2⟩ := hs t'
  rw [h2]
  change _ = ∑ s, P4THIV.pushMatrix X d g t' s * z s
  rw [Finset.sum_eq_single t]
  · simp [P4THIV.pushMatrix, h1]
  · intro s _ hst
    have : s.1.image g ≠ t'.1 := fun h => hst (hi s t (h.trans h1))
    simp [P4THIV.pushMatrix, this]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem push_single (X : Finset (Finset V)) (d : ℤ) (g : V → V) (t t' : faces X d) (h : t'.1 = t.1.image g) :
    P4THIV.pushC X d g (Pi.single t 1) = P4THIV.isgn g t.1 • Pi.single t' 1 := by
  funext u
  change ∑ s, P4THIV.pushMatrix X d g u s * (Pi.single t (1 : ℤ) : faces X d → ℤ) s = P4THIV.isgn g t.1 * (Pi.single t' (1 : ℤ) : faces X d → ℤ) u
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, mul_one]
    by_cases hu : u = t'
    · subst hu
      simp [P4THIV.pushMatrix, h]
    · have h1 : t.1.image g ≠ u.1 := fun h2 => hu (Subtype.ext (h.trans h2).symm)
      simp [P4THIV.pushMatrix, h1, hu]
  · intro s _ hst
    simp [hst]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem transport_cycle {X X' : Finset (Finset V)} (h : X' = X) (i : ℤ) (f : F1.homology X i →ₗ[ℤ] F1.homology X' i)
    (z : LinearMap.ker (F1.bd X i (i - 1))) (c' : LinearMap.ker (F1.bd X' i (i - 1)))
    (hf : f (Submodule.Quotient.mk z) = Submodule.Quotient.mk c') :
    ∃ c : LinearMap.ker (F1.bd X i (i - 1)), (∀ (t : faces X i) (t' : faces X' i), t.val = t'.val → c.1 t = c'.1 t') ∧
      (cast (congrArg (fun L => F1.homology X i →ₗ[ℤ] F1.homology L i) h) f) (Submodule.Quotient.mk z) = Submodule.Quotient.mk c := by
  subst X'
  exact ⟨c', fun t t' ht => congrArg c'.1 (Subtype.ext ht), hf⟩

/-- The homology action of a permutation `e` that agrees with `g` on the vertices is the action of `g`. -/
theorem homologyAction_acts (X : Finset (Finset V)) (hX : F1.IsComplex X) (e : Equiv.Perm V) (he : F4.relabel e X = X) (g : V → V)
    (heg : ∀ v ∈ verts X, e v = g v) (i : ℤ) : ActsZ X i g (PaperVII.homologyAction X e he i) := by
  intro z
  let c' : LinearMap.ker (F1.bd (F4.relabel e X) i (i - 1)) := ⟨F4.RelChain.chainEquiv e X i z.1, by
    rw [LinearMap.mem_ker, F4.RelChain.bd_chainEquiv, LinearMap.mem_ker.mp z.2, map_zero]⟩
  obtain ⟨c, hc, hcl⟩ := transport_cycle he i (PaperVII.relabelHomology X e i) z c' rfl
  have him : ∀ t : faces X i, t.1.image g = t.1.map e.toEmbedding := fun t => by
    rw [Finset.map_eq_image, Equiv.coe_toEmbedding]
    exact Finset.image_congr fun v hv => (heg v (vertex_of_face hX (Finset.mem_filter.mp t.2).1 hv)).symm
  refine ⟨c, push_unique X i g z.1 c.1 (fun t' => ?_) (fun t₁ t₂ h => ?_), hcl⟩
  · have hm : t'.1 ∈ faces (F4.relabel e X) i := by rw [he]; exact t'.2
    let s := (F4.RelChain.faceEquiv e X i).symm ⟨t'.1, hm⟩
    have hs : F4.RelChain.faceEquiv e X i s = ⟨t'.1, hm⟩ := Equiv.apply_symm_apply _ _
    have hs' : s.1.map e.toEmbedding = t'.1 := congrArg Subtype.val hs
    refine ⟨s, by rw [him, hs'], ?_⟩
    rw [hc t' ⟨t'.1, hm⟩ rfl, ← hs]
    change F4.RelChain.chainEquiv e X i z.1 _ = _
    rw [F4.RelChain.chainEquiv_apply_fe]
    congr 1
    unfold F4.RelChain.relSign P4THIV.isgn
    congr 2
    refine Finset.filter_congr fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hsX := (Finset.mem_filter.mp s.2).1
    rw [heg _ (vertex_of_face hX hsX h1), heg _ (vertex_of_face hX hsX h2)]
  · rw [him, him] at h
    exact Subtype.ext (Finset.map_injective _ h)

end Push

/-! ### Corollary 5.8 -/

theorem cor5_8 : Cor5_8 := by
  intro Q hn F w
  obtain ⟨h1, e, he, hev, hN⟩ := PaperVII.corollary56 Q hn F w
  exact ⟨⟨fun s hs => image_restricted Q F w hs, h1⟩,
    ⟨_, homologyAction_acts _ (parkingOn_isComplex Q _) e he _ hev _, hN⟩, fun hw => PaperVII.specialization_sq_eq_one Q w hw⟩

/-! ### Theorem 5.11 -/

theorem chi_eq (Q : CoxFactor) (F : Refl) (w : Q.G) : LCTRE.rchi (Kfw Q.cs Q.chi F w) = chit Q F w := by
  simp [LCTRE.rchi, PaperVII.reducedEuler, Finset.sum_neg_distrib]

theorem bijOn_faces {V : Type} [LinearOrder V] {X : Finset (Finset V)} {d : ℤ} {g : V → V} (h : Set.BijOn (Finset.image g) ↑(faces X d) ↑(faces X d)) :
    (∀ t' : faces X d, ∃ t : faces X d, t'.1 = t.1.image g) ∧ ∀ t₁ t₂ : faces X d, t₁.1.image g = t₂.1.image g → t₁ = t₂ := by
  refine ⟨fun t' => ?_, fun t₁ t₂ he => Subtype.ext (h.injOn t₁.2 t₂.2 he)⟩
  obtain ⟨t, ht, he⟩ := h.surjOn t'.2
  exact ⟨⟨t, ht⟩, he.symm⟩

theorem thm5_11 : Thm5_11 := by
  intro Q
  have hsym : ∀ w : Q.G, chit Q Refl.S w = (-1) ^ Fintype.card Q.B * chit Q Refl.SR w := fun w => by
    rw [← chi_eq, ← chi_eq]
    exact (P6THMB.unitProof_P6THMB Q w).1
  refine ⟨fun hn => ?_, fun w => ⟨(nf_iff Q w).mpr (P6THMB.unitProof_P6THMB Q w).2.2, hsym w⟩⟩
  obtain ⟨-, ⟨o, ho⟩, hall⟩ := P6THAD.unitProof_P6THAD Q.B Q.G Q.M Q.cs Q.irr hn Q.chi (Fintype.equivFin Q.B)
  obtain ⟨Φ, -, -, hΦ⟩ := (hall o ho).2.2.2.2
  refine ⟨Φ, fun u => ?_⟩
  obtain ⟨⟨hb1, hb2⟩, Ac, Bh, hA, hB, hAB⟩ := hΦ u
  refine ⟨Ac, Bh, fun φ => ?_, fun z => ?_, hAB⟩
  · obtain ⟨φ', h1, h2⟩ := hA φ
    refine ⟨φ', ?_, h2⟩
    refine (Pi.basisFun ℤ _).ext fun t => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply]
    let t' : faces (CPF Q) (top Q) := ⟨t.1.image (act Q.cs u ∘ Fx Q.chi Refl.SR), hb1.mapsTo t.2⟩
    rw [push_single (CPF Q) (top Q) _ t t' rfl, map_smul]
    have h3 := h1 t.1 t.2
    unfold P6QPHI.val at h3
    rw [dite_eq_left t.2, dite_eq_left t'.2] at h3
    change P4THIV.isgn (act Q.cs u ∘ Fx Q.chi Refl.SR) t.1 • φ'.1 (Pi.single t' 1) = φ.1 (Pi.single t 1)
    have h4 : φ'.1 (Pi.single t' 1) = P4THIV.isgn (act Q.cs u ∘ Fx Q.chi Refl.SR) t.1 * φ.1 (Pi.single t 1) := h3
    rw [h4, smul_eq_mul, ← mul_assoc, isgn_sq, one_mul]
  · obtain ⟨z', h1, h2⟩ := hB z
    refine ⟨z', push_unique (CPF Q) (top Q) _ z.1 z'.1 (fun t' => ?_) (bijOn_faces hb2).2, h2⟩
    obtain ⟨t, ht⟩ := (bijOn_faces hb2).1 t'
    exact ⟨t, ht, h1 t t' ht⟩

end HXJOIN7AAux

namespace HXJOIN7AAux

open Finset F1 F16 JOIN7A

attribute [local instance] FUSS.FussVtx.linearOrder

/-! ### Corollary 3.3 -/

section Park

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

theorem dset_sub (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : P1OF.Dset χ m ρ C ⊆ C := by
  classical
  intro a ha
  unfold P1OF.Dset at ha
  exact (Finset.mem_filter.mp ha).1

theorem dpos_sub (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : P1BLK.Dpos χ m ρ C ⊆ C := by
  classical
  intro a ha
  unfold P1BLK.Dpos at ha
  exact (Finset.mem_filter.mp ha).1

/-- The set of the blocks as the earlier paper on shellings has them. -/
def blk1 (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (positive : Bool) (P : Submodule ℝ (B →₀ ℝ) → Prop) : Set (Finset (Finset (FUSS.FussVtx B))) :=
  if positive then P1BLC.blkP cs χ m ρ' P else P1BLC.blkF cs χ m ρ P

end Park

theorem blocks_eq (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : P1OF.IsLabOrd cs χ m ρ) (ρ' : (B →₀ ℝ) × ℕ → ℕ)
    (hρ' : P1OF.IsLabOrd cs (P1T51B.swapC χ) m ρ') (positive : Bool) (Y : Submodule ℝ (B →₀ ℝ)) :
    blocksIn cs χ m ρ ρ' positive Y = (fun S : Finset (Finset (FUSS.FussVtx B)) => (S : Set (Finset (FUSS.FussVtx B)))) '' blk1 cs χ m ρ ρ' positive (fun X => X ≤ Y) := by
  classical
  obtain ⟨-, d2, -, d4, d5, -⟩ := P7DICT.unitProof_P7DICT
  have hD : ∀ C, P1OF.IsCl χ m C → (positive = true → ∀ a ∈ C, a.1 ∈ positiveRoots cs) → ∀ z : W,
      P7DICT.BlockDict χ (DSig cs χ m ρ ρ' positive C) C z ∧
        P7DICT.capFace χ (DSig cs χ m ρ ρ' positive C) z = P1OF.pf χ (DSig cs χ m ρ ρ' positive C) (z * χ.prod false) := by
    intro C hC hp z
    have hsub : DSig cs χ m ρ ρ' positive C ⊆ C := by
      unfold DSig; split_ifs
      · exact dpos_sub cs χ m ρ' C
      · exact dset_sub cs χ m ρ C
    refine ⟨?_, (d2 B W M cs hirr χ m hm _ (P1F5.gammaP_sub χ m hC.1 hsub) z).1⟩
    unfold DSig; split_ifs with h
    · exact d5 B W M cs hirr χ m hm ρ' hρ' C hC (hp h) z
    · exact d4 B W M cs hirr χ m hm ρ hρ C hC z
  have h1 : ∀ S, S ∈ blk1 cs χ m ρ ρ' positive (fun X => X ≤ Y) ↔ ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), P1OF.IsCl χ m C ∧
      (positive = true → ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧ S = P1BLK.parkBlock cs χ (DSig cs χ m ρ ρ' positive C) C u ∧
      P1BLC.spanPts (P1OF.pf χ (DSig cs χ m ρ ρ' positive C) u) ≤ Y := by
    intro S
    cases positive <;> simp [blk1, P1BLC.blkF, P1BLC.blkP, DSig, and_assoc]
  ext S
  constructor
  · rintro ⟨C, z, hC, hp, rfl, hY⟩
    obtain ⟨⟨e1, e2, -⟩, e3⟩ := hD C hC hp z
    refine ⟨P1BLK.parkBlock cs χ (DSig cs χ m ρ ρ' positive C) C (z * χ.prod false), (h1 _).mpr ⟨C, _, hC, hp, rfl, ?_⟩, e1.symm⟩
    rw [← e3]
    unfold P1BLC.spanPts
    convert hY using 1
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨C, u, hC, hp, rfl, hY⟩ := (h1 _).mp hS
    obtain ⟨⟨e1, e2, -⟩, e3⟩ := hD C hC hp (u * (χ.prod false)⁻¹)
    rw [inv_mul_cancel_right] at e1 e3
    refine ⟨C, _, hC, hp, e1.symm, ?_⟩
    rw [← e3] at hY
    unfold P1BLC.spanPts at hY
    convert hY using 1
    convert e2.symm using 1

theorem fixGam_zpowers {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    P1BLC.fixGam cs (Subgroup.zpowers w) = LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) := by
  have key : ∀ g x, x ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs g - LinearMap.id) ↔ CoxeterSystem.geometricRepresentation cs g x = x := fun g x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  ext x
  unfold P1BLC.fixGam
  rw [Submodule.mem_iInf, key]
  constructor
  · exact fun h => (key _ _).mp (h ⟨w, Subgroup.mem_zpowers w⟩)
  · intro h g
    rw [key]
    let St : Subgroup W :=
      { carrier := {g | CoxeterSystem.geometricRepresentation cs g x = x}
        one_mem' := F16.Glue.geometricRepresentation_one_apply cs x
        mul_mem' := fun {a b} ha hb => by
          change CoxeterSystem.geometricRepresentation cs (a * b) x = x
          rw [F16.Glue.geometricRepresentation_mul_apply, show CoxeterSystem.geometricRepresentation cs b x = x from hb]; exact ha
        inv_mem' := fun {a} ha => by
          change CoxeterSystem.geometricRepresentation cs a⁻¹ x = x
          conv_lhs => rw [← show CoxeterSystem.geometricRepresentation cs a x = x from ha]
          exact F16.Glue.geometricRepresentation_inv_apply_apply cs a x }
    exact (Subgroup.zpowers_le.mpr (show w ∈ St from h)) g.2

theorem cor3_3 : Cor3_3 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ' positive w
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let Y := LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)
  obtain ⟨⟨-, hloc, -⟩, -⟩ := P1BLCZ.unitProof_P1BLCZ
  obtain ⟨h1, h2⟩ := hloc B W M cs hirr χ m hm ρ hρ ρ' hρ'
  have hflat : P2T1.IsFlat cs Y := by
    have h := (h2 (Subgroup.zpowers w)).1
    rwa [fixGam_zpowers] at h
  have hcount : ((blocksIn cs χ m ρ ρ' positive Y).ncard : ℤ) = Paper53.parameter cs χ m positive ^ Paper53.fixedDimension cs w := by
    rw [blocks_eq B W M cs hirr χ m hm ρ hρ ρ' hρ' positive Y, Set.ncard_image_of_injective _ Finset.coe_injective]
    cases positive
    · exact (h1 Y hflat).1
    · exact (h1 Y hflat).2
  have hbot : chainsOn cs χ m positive (Fintype.card B + 1) = ⊥ := Paper53.chains_above_top cs χ m hirr hm positive _ (Nat.lt_succ_self _)
  let E : HPark cs χ m positive ≃ₗ[ℚ] Paper53.topHomologyQ cs χ m positive := ParkingHomology.topIso _ _ _ hbot
  refine ⟨E.symm.conj (Paper53.homologyAction cs χ m positive w), fun z => ⟨Paper53.homologyAction cs χ m positive w z, rfl, rfl⟩, ?_⟩
  · rw [LinearMap.trace_conj', (Paper53.ordinaryCharacter B W M cs hirr χ m hm positive).1 w]
    congr 1
    exact_mod_cast hcount.symm

end HXJOIN7AAux

/-- The six printed statements of the earlier paper on parabolic geometry and homology (Corollary 3.3, Proposition 5.3, Corollary 5.8, Proposition 5.10, Theorem 5.11, Proposition 5.12) and the bridge. -/
theorem JOIN7A.unitProof_JOIN7A : JOIN7A.UNIT_JOIN7A :=
  ⟨HXJOIN7AAux.cor3_3, HXJOIN7AAux.prop5_3, HXJOIN7AAux.cor5_8, HXJOIN7AAux.prop5_10, HXJOIN7AAux.thm5_11, HXJOIN7AAux.prop5_12, HXJOIN7AAux.bridge⟩
