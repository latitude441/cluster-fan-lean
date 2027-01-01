/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotcm
public import Library.Steps.L90sph
public import Library.Steps.P5c511j
public import Library.Tools038.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANIND

open F1 F16 F74 F18 ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The real linear maps (6.2) of `V ⊕ iV`: for `p = (k, false, w)` the map `z ↦ ζ^(2k) w z`, for `p = (k, true, w)` the map `z ↦ ζ^(2k) w (conj z)`;
`ζ^2 = exp(2πi/(h+2))`. -/
noncomputable def lin (χ : Bicolouring cs) (p : ℕ × Bool × W) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  rotL B (2 * Real.pi * (p.1 : ℝ) / ((χ.order : ℝ) + 2)) ∘ₗ
    if p.2.1 then sigmaW cs p.2.2 else LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs p.2.2) (F16.CoxeterSystem.geometricRepresentation cs p.2.2)

/-- The map of the vertices of `CPF(W)` that `lin p` induces on the copy `b` (`false` is the first copy, `true` the second): `R^k w` for `p = (k, false, w)`; for
`p = (k, true, w)` it is `R^k S_1 w` on the first copy and `R^k S_2 w` on the second (`S_1 = S`, `S_2 = S R`). -/
noncomputable def cop (χ : Bicolouring cs) (p : ℕ × Bool × W) (b : Bool) (v : CPFVtx B) : CPFVtx B :=
  (Rx χ)^[p.1] (if p.2.1 then Tmap χ (if b then Refl.SR else Refl.S) p.2.2 v else act cs p.2.2 v)

/-- The map of the vertices of the doubled complex: `cop p b` on the copy `b`. -/
noncomputable def vmap (χ : Bicolouring cs) (p : ℕ × Bool × W) (v : XiVtx B) : XiVtx B := ⟨v.half, cop χ p v.half v.vtx⟩

/-- The elements of `D ⊂ W` as maps `z ↦ g z`. -/
def els (D : Set W) : Set (ℕ × Bool × W) := (fun g => (0, false, g)) '' D

/-- The space `U` of the points of `Y ⊕ iY` that every map of `H` fixes, for the subspace `Y` of the fixed points of `D`. -/
noncomputable def fixU (χ : Bicolouring cs) (D : Set W) (H : Set (ℕ × Bool × W)) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
  (fixSet cs D).prod (fixSet cs D) ⊓ ⨅ p ∈ H, LinearMap.ker (lin χ p - 1)

/-- The orbit complex of the doubled complex under the maps of `D` and of `H`. -/
noncomputable def TR [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (D : Set W) (H : Set (ℕ × Bool × W)) : Finset (Finset (AtomOf (XiVtx B))) :=
  orbitS (Xi cs χ ω k) (vmap χ '' (els D ∪ H))

/-- `w² - 1` cut to `Y`: the space `Y ∩ ker(w² - 1)`. -/
noncomputable def sqFix (cs : CoxeterSystem M W) (D : Set W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w * F16.CoxeterSystem.geometricRepresentation cs w - 1) ⊓ fixSet cs D

/-- `K_ν`: the orbit complex of `S_1 w` (`F = S`) or `S_2 w` (`F = SR`) on the part of `CPF(W)` over `Y`. -/
noncomputable def KY [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Set W) (F : Refl) (w : W) : Finset (Finset (AtomOf (CPFVtx B))) :=
  orbitC (cpfOn cs χ (fixSet cs D)) (Tmap χ F w)

end Defs

/-- Proposition 6.2. `Y` is the space of the fixed points of a set `D ⊂ W` (for a set of reflections this is a flat, and each flat has this form), `H` is any set
of maps (6.2). There is a complete simplicial fan in `U`; each of its rays belongs to one of the two copies; the subcomplex on the rays of the copy `b` is the
orbit complex of the maps that `H` induces on the copy `b` of `CPF(W)_Y`, by the map `atomEmb b` of the atoms; and the vector of the ray of an atom `O` is the sum
of the vectors of the vertices of `O` in the copy `b`. -/
def INDUCED : Prop :=
  ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k → ∀ (D : Set Q.G) (H : Set (ℕ × Bool × Q.G)),
    IsCompleteFan (fixU Q.chi D H) (orbitSum (xiRay Q.chi k)) (TR Q.cs Q.chi ω k D H) ∧
    Disjoint (halfAtoms (TR Q.cs Q.chi ω k D H) false) (halfAtoms (TR Q.cs Q.chi ω k D H) true) ∧
    halfAtoms (TR Q.cs Q.chi ω k D H) false ∪ halfAtoms (TR Q.cs Q.chi ω k D H) true = verts (TR Q.cs Q.chi ω k D H) ∧
    (∀ b : Bool, induced (TR Q.cs Q.chi ω k D H) (halfAtoms (TR Q.cs Q.chi ω k D H) b) =
      (orbitS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) ((fun p => cop Q.chi p b) '' H)).image (Finset.map (F74.RowIso.atomEmb b))) ∧
    ∀ (b : Bool) (O : AtomOf (CPFVtx Q.B)), orbitSum (xiRay Q.chi k) (F74.RowIso.atomEmb b O) = ∑ v ∈ O.val, xiRay Q.chi k ⟨b, v⟩

/-- Theorem 6.3, parts (1) and (2), and the first sentence of part (3). `Y` is the space of the fixed points of `D ⊂ W`, `w Y ⊂ Y`, `d = dim (Y ∩ ker(w² - 1))`.
(1) the complex `TR` for the one map `z ↦ w (conj z)` is a complete simplicial fan in a space of dimension `d`, and its two classes of rays induce `K_1` and `K_2`;
(2) `H~_i(K_1; ℤ) ≅ H~^(d-2-i)(K_2; ℤ)` for all `i`, and `χ~(K_1) = (-1)^(dim Y) χ~(K_2)`;
(3a) each `u` in `W` with `u w = w u` and `u Y ⊂ Y` acts on `U` by a linear map that keeps the invariant form, keeps the fan and both classes of rays, and moves the
vectors of the rays.

Source. Theorem 7.3 of the paper on the doubled cluster fan, with the duality for reflections.

Hand proof. Let theta(z) = w conj z on the complexification of Y. For z = p + i q, theta(z) = z means w p = p and w q
= -q. So the fixed space is U = (Y cap ker(w-1)) + i (Y cap ker(w+1)), of real dimension d = dim(Y cap ker(w^2-1)).
The map theta keeps the doubled cluster fan, so the fixed vectors of its cones form a complete simplicial fan in U,
whose rays are the sums over the minimal invariant faces. These rays fall into two classes, one for each copy of
CPF(W), and the two classes induce the two orbit complexes K_1 and K_2 of the reflections. So K_1 and K_2 are
complementary induced subcomplexes of a triangulation of the sphere of dimension d - 1. Alexander duality gives
H~_i(K_1) isomorphic to H~^(d-2-i)(K_2), and hence chi~(K_1) = (-1)^d chi~(K_2). Moreover (-1)^d = (-1)^(dim Y), since
the eigenvalues of w on Y different from 1 and -1 come in conjugate pairs. An element u that commutes with w and keeps
Y keeps U, the invariant form, the fan and both classes.

Fidelity. Y is the fixed space of any subset D of W, and it is assumed that w maps Y into Y. The statement gives the
isomorphism as groups and the action of u on all the data; that the isomorphism respects u up to the determinant of u,
the rest of the printed claim, is not in this statement.
-/
def REFL : Prop :=
  ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k → ∀ (D : Set Q.G) (w : Q.G),
    (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs w y ∈ fixSet Q.cs D) →
    (IsCompleteFan (fixU Q.chi D {(0, true, w)}) (orbitSum (xiRay Q.chi k)) (TR Q.cs Q.chi ω k D {(0, true, w)}) ∧
      Module.finrank ℝ (fixU Q.chi D {(0, true, w)}) = Module.finrank ℝ (sqFix Q.cs D w) ∧
      Disjoint (halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) false) (halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) true) ∧
      halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) false ∪ halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) true = verts (TR Q.cs Q.chi ω k D {(0, true, w)}) ∧
      ∀ b : Bool, induced (TR Q.cs Q.chi ω k D {(0, true, w)}) (halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) b) =
        (KY Q.cs Q.chi D (if b then Refl.SR else Refl.S) w).image (Finset.map (F74.RowIso.atomEmb b))) ∧
    ((∀ i : ℤ, Nonempty (homology (KY Q.cs Q.chi D Refl.S w) i ≃ₗ[ℤ] cohomology (KY Q.cs Q.chi D Refl.SR w) ((Module.finrank ℝ (sqFix Q.cs D w) : ℤ) - 2 - i))) ∧
      LCTRE.rchi (KY Q.cs Q.chi D Refl.S w) = (-1 : ℤ) ^ Module.finrank ℝ (fixSet Q.cs D) * LCTRE.rchi (KY Q.cs Q.chi D Refl.SR w)) ∧
    ∀ u : Q.G, u * w = w * u → (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
      (∀ z ∈ fixU Q.chi D {(0, true, w)}, L90SPH.cAct Q.cs u z ∈ fixU Q.chi D {(0, true, w)}) ∧
      (∀ z z', L90SPH.cForm Q.M (L90SPH.cAct Q.cs u z) (L90SPH.cAct Q.cs u z') = L90SPH.cForm Q.M z z') ∧
      (TR Q.cs Q.chi ω k D {(0, true, w)}).image (Finset.image (L90SPH.xiAtomAct Q.cs u)) = TR Q.cs Q.chi ω k D {(0, true, w)} ∧
      (∀ b, (halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) b).image (L90SPH.xiAtomAct Q.cs u) = halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) b) ∧
      ∀ A, orbitSum (xiRay Q.chi k) (L90SPH.xiAtomAct Q.cs u A) = L90SPH.cAct Q.cs u (orbitSum (xiRay Q.chi k) A)

def UNIT_FANIND : Prop := INDUCED ∧ REFL

end FANIND

namespace FANIND

open F1 F16 F74 F18 ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Dual
private theorem push_cohomology {V W : Type} [LinearOrder V] [LinearOrder W]
    (f : V ↪o W) (K : Finset (Finset V)) (i : ℤ) :
    Nonempty (cohomology K i ≃ₗ[ℤ] cohomology (F10.push f K) i) := by
  have h (n m : ℤ) (x : Cochains K n) :
      (F10.Stellar.pchainEquiv f K m).dualMap (cobd K n m x) =
        cobd (F10.push f K) n m ((F10.Stellar.pchainEquiv f K n).dualMap x) := by
    apply LinearMap.ext
    intro y
    change x (bd K m n (F10.Stellar.pchainEquiv f K m y)) =
      x (F10.Stellar.pchainEquiv f K n (bd (F10.push f K) m n y))
    rw [F10.Stellar.bd_pchainEquiv]
  exact F4.RelChain.homologyLike_equiv _ _ _ _
    (F10.Stellar.pchainEquiv f K (i - 1)).dualMap
    (F10.Stellar.pchainEquiv f K i).dualMap
    (F10.Stellar.pchainEquiv f K (i + 1)).dualMap (h _ _) (h _ _)

private theorem cohomology_of_simpIso {V W : Type} [LinearOrder V] [LinearOrder W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} (h : SimpIso X Y) (i : ℤ) :
    Nonempty (cohomology X i ≃ₗ[ℤ] cohomology Y i) := by
  obtain ⟨e, he⟩ := (F16.Glue.simpIso_iff_F11 X Y).mp h
  obtain ⟨hX, hY, h⟩ := (F11.Iso.isSimpIsoMap_iff_relabel X Y e).mp he
  have h₁ := push_cohomology (OrderEmbedding.subtype (fun x => x ∈ F11.verts X)) (F11.Iso.res X) i
  have h₂ := push_cohomology (OrderEmbedding.subtype (fun x => x ∈ F11.verts Y)) (F11.Iso.res Y) i
  have h₃ := F4.RelChain.relabel_cohomology' e (F11.Iso.res X) i
  rw [F11.Iso.push_res X hX] at h₁
  rw [F11.Iso.push_res Y hY] at h₂
  rw [h] at h₃
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨e₃⟩ := h₃
  exact ⟨e₁.symm.trans (e₃.trans e₂)⟩

private theorem rank_middle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Finite ℤ B] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : g.comp f = 0) :
    Module.finrank ℤ (g.ker ⧸ f.range.comap g.ker.subtype) +
        (Module.finrank ℤ f.range + Module.finrank ℤ g.range) = Module.finrank ℤ B := by
  have hle := LinearMap.range_le_ker_iff.mpr h
  have h₁ := (f.range.comap g.ker.subtype).finrank_quotient_add_finrank
  have h₂ := g.ker.finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h₁
  rw [g.quotKerEquivRange.finrank_eq] at h₂
  omega

private theorem alternating_boundary_sum (r : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (r k + r (k + 1))) =
      r 0 - (-1 : ℤ) ^ m * r m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem euler_rank_sum {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) (h r : ℕ → ℤ) (h₀ : r 0 = 0) (h₁ : r (N + 1) = 0)
    (hcard : ∀ k : ℕ, ((faces X ((k : ℤ) - 1)).card : ℤ) = h k + (r k + r (k + 1))) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) := by
  have hm : ∀ s ∈ X, s.card ∈ Finset.range (N + 1) :=
    fun s hs => Finset.mem_range.mpr (by have := hN s hs; omega)
  have hsum : (∑ s ∈ X, (-1 : ℤ) ^ s.card) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * ((faces X ((k : ℤ) - 1)).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hm (fun k => (-1 : ℤ) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hf : X.filter (fun s => s.card = k) = faces X ((k : ℤ) - 1) := by
      unfold faces
      apply Finset.filter_congr
      intro s _
      omega
    rw [hf]
  have hadd :
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (h k + (r k + r (k + 1)))) =
        (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) +
          ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (r k + r (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  calc
    LCTRE.rchi X = -(∑ s ∈ X, (-1 : ℤ) ^ s.card) := by
      simp [LCTRE.rchi, Finset.sum_neg_distrib]
    _ = _ := by
      rw [hsum]
      simp_rw [hcard]
      rw [hadd, alternating_boundary_sum, h₀, h₁, mul_zero, sub_zero, add_zero]

private theorem no_faces_above {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) : IsEmpty (faces X (N : ℤ)) := by
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  obtain ⟨hX, hc⟩ := (F1.Sphere.mem_faces X (N : ℤ) s).mp hs
  have := hN s hX
  omega

private theorem euler_homology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (N : ℕ) (hN : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℤ (homology X ((k : ℤ) - 1)) : ℤ)) := by
  let r (k : ℕ) : ℤ := Module.finrank ℤ (bd X ((k : ℤ) - 1) ((k : ℤ) - 2)).range
  let : IsEmpty (faces X (-2)) := F1.Sphere.isEmpty_faces_of_lt X (-2) (by norm_num)
  let : IsEmpty (faces X (N : ℤ)) := no_faces_above X N hN
  have h₀ : r 0 = 0 := by
    have hzero : bd X (-1) (-2) = 0 := Subsingleton.elim _ _
    change (Module.finrank ℤ (bd X (-1) (-2)).range : ℤ) = 0
    simp [hzero]
  have h₁ : r (N + 1) = 0 := by
    dsimp only [r]
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
    have hzero : bd X (N : ℤ) (((N + 1 : ℕ) : ℤ) - 2) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  refine euler_rank_sum X N hN _ r h₀ h₁ (fun k => ?_)
  let n : ℤ := (k : ℤ) - 1
  have hzero : (bd X n (n - 1)).comp (bd X (n + 1) n) = 0 :=
    LinearMap.ext fun x => F8.BR.bdBd X hX.2 (n + 1) n (n - 1) x
  have h := rank_middle _ _ hzero
  have hchain : Module.finrank ℤ (Chains X n) = (faces X n).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hchain] at h
  dsimp only [r]
  rw [show (k : ℤ) - 2 = n - 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = n + 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 2 = n by dsimp [n]; omega]
  change ((faces X n).card : ℤ) = (Module.finrank ℤ (homology X n) : ℤ) +
    ((Module.finrank ℤ (bd X n (n - 1)).range : ℤ) +
      (Module.finrank ℤ (bd X (n + 1) n).range : ℤ))
  change Module.finrank ℤ (homology X n) +
    (Module.finrank ℤ (bd X (n + 1) n).range + Module.finrank ℤ (bd X n (n - 1)).range) =
    (faces X n).card at h
  omega

private theorem euler_cohomology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (N : ℕ) (hN : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℤ (cohomology X ((k : ℤ) - 1)) : ℤ)) := by
  let r (k : ℕ) : ℤ := Module.finrank ℤ (cobd X ((k : ℤ) - 2) ((k : ℤ) - 1)).range
  let : IsEmpty (faces X (-2)) := F1.Sphere.isEmpty_faces_of_lt X (-2) (by norm_num)
  let : IsEmpty (faces X (N : ℤ)) := no_faces_above X N hN
  have h₀ : r 0 = 0 := by
    have hzero : cobd X (-2) (-1) = 0 := Subsingleton.elim _ _
    change (Module.finrank ℤ (cobd X (-2) (-1)).range : ℤ) = 0
    simp [hzero]
  have h₁ : r (N + 1) = 0 := by
    dsimp only [r]
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
    have hzero : cobd X (((N + 1 : ℕ) : ℤ) - 2) (N : ℤ) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  refine euler_rank_sum X N hN _ r h₀ h₁ (fun k => ?_)
  let n : ℤ := (k : ℤ) - 1
  have hzero : (cobd X n (n + 1)).comp (cobd X (n - 1) n) = 0 := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (bd X n (n - 1) (bd X (n + 1) n x)) = 0
    rw [F8.BR.bdBd X hX.2, map_zero]
  have h := rank_middle _ _ hzero
  have hchain : Module.finrank ℤ (Cochains X n) = (faces X n).card := by
    rw [(LinearEquiv.piRing ℤ ℤ (faces X n) ℤ).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hchain] at h
  dsimp only [r]
  rw [show (k : ℤ) - 2 = n - 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = n + 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 2 = n by dsimp [n]; omega]
  change ((faces X n).card : ℤ) = (Module.finrank ℤ (cohomology X n) : ℤ) +
    ((Module.finrank ℤ (cobd X (n - 1) n).range : ℤ) +
      (Module.finrank ℤ (cobd X n (n + 1)).range : ℤ))
  change Module.finrank ℤ (cohomology X n) +
    (Module.finrank ℤ (cobd X (n - 1) n).range + Module.finrank ℤ (cobd X n (n + 1)).range) =
    (faces X n).card at h
  omega

private theorem euler_duality {V W : Type} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (hX : IsComplex X) (hY : IsComplex Y)
    (N : ℕ) (hNX : ∀ s ∈ X, s.card ≤ N) (hNY : ∀ s ∈ Y, s.card ≤ N)
    (hdual : ∀ i : ℤ, Nonempty (homology X i ≃ₗ[ℤ] cohomology Y ((N : ℤ) - 2 - i))) :
    LCTRE.rchi X = (-1 : ℤ) ^ N * LCTRE.rchi Y := by
  let H (k : ℕ) : ℤ := Module.finrank ℤ (homology X ((k : ℤ) - 1))
  let C (k : ℕ) : ℤ := Module.finrank ℤ (cohomology Y ((k : ℤ) - 1))
  have hsum : (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * H k) =
      (-1 : ℤ) ^ N * (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * C k) := by
    calc
      _ = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - k) * C (N - k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ N := by have := Finset.mem_range.mp hk; omega
        have hC : H k = C (N - k) := by
          obtain ⟨e⟩ := hdual ((k : ℤ) - 1)
          have hdeg : (N : ℤ) - 2 - ((k : ℤ) - 1) = ((N - k : ℕ) : ℤ) - 1 := by
            rw [Nat.cast_sub hle]
            ring
          rw [hdeg] at e
          exact congrArg (fun n : ℕ => (n : ℤ)) e.finrank_eq
        have hsign : (-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - k) = (-1 : ℤ) ^ k := by
          have hsplit : N = k + (N - k) := by omega
          conv_lhs => lhs; rw [hsplit, pow_add]
          rw [mul_assoc, ← mul_pow]
          norm_num
        rw [hC, ← mul_assoc, hsign]
      _ = _ := by
        rw [Finset.mul_sum]
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k => (-1 : ℤ) ^ N * ((-1 : ℤ) ^ k * C k)) (N + 1))
  rw [euler_homology X hX N hNX, euler_cohomology Y hY N hNY]
  change -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * H k) =
    (-1 : ℤ) ^ N * -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * C k)
  rw [hsum, mul_neg]

end Dual

/-! Part B: the two copies, for maps that differ on the copies. -/
section Halves
variable {B : Type} {Φ : Finset (Finset (XiVtx B))} {X : Finset (Finset (CPFVtx B))} {𝒯 : Set (Bool → CPFVtx B → CPFVtx B)}

def lift2 (T : Bool → CPFVtx B → CPFVtx B) (v : XiVtx B) : XiVtx B := ⟨v.half, T v.half v.vtx⟩

def pr (𝒯 : Set (Bool → CPFVtx B → CPFVtx B)) (b : Bool) : Set (CPFVtx B → CPFVtx B) := (fun T => T b) '' 𝒯

theorem inv_lift2 {b : Bool} {s : Finset (CPFVtx B)} : ROTCM.Inv (lift2 '' 𝒯) (s.image (XiVtx.mk b)) ↔ ROTCM.Inv (pr 𝒯 b) s := by
  have e : ∀ T : Bool → CPFVtx B → CPFVtx B, (s.image (XiVtx.mk b)).image (lift2 T) = (s.image (T b)).image (XiVtx.mk b) := fun T => by
    rw [Finset.image_image, Finset.image_image]; rfl
  unfold ROTCM.Inv pr
  simp only [Set.forall_mem_image, e]
  exact forall₂_congr fun T _ => (Finset.image_injective (mk_inj b)).eq_iff

theorem atom_half2 (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) {a : Finset (XiVtx B)} :
    a ∈ atomsS Φ (lift2 '' 𝒯) ↔ ∃ (b : Bool) (s : Finset (CPFVtx B)), s ∈ atomsS X (pr 𝒯 b) ∧ s.image (XiVtx.mk b) = a := by
  constructor
  · intro ha
    obtain ⟨haΦ, ⟨v, hv⟩, haT, hmin⟩ := mem_atomsS.1 ha
    have h1 : a.filter (fun w => w.half = v.half) = a := by
      refine hmin _ (hΦ.2 _ haΦ _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
        (inv_sub haT (Finset.filter_subset _ _) ?_)
      rintro _ ⟨T, hT, rfl⟩ x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨inv_mem haT ⟨T, hT, rfl⟩ hx1, hx2⟩
    have h2 : (a.image XiVtx.vtx).image (XiVtx.mk v.half) = a := by
      rw [Finset.image_image]
      ext w
      constructor
      · intro hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        have : x.half = v.half := by rw [← h1] at hx; exact (Finset.mem_filter.1 hx).2
        change (⟨v.half, x.vtx⟩ : XiVtx B) ∈ a
        rw [← this]; exact hx
      · intro hw
        have : w.half = v.half := by rw [← h1] at hw; exact (Finset.mem_filter.1 hw).2
        refine Finset.mem_image.2 ⟨w, hw, ?_⟩
        change (⟨v.half, w.vtx⟩ : XiVtx B) = w
        rw [← this]
    refine ⟨v.half, a.image XiVtx.vtx, mem_atomsS.2 ⟨(hX v.half _).1 (by rw [h2]; exact haΦ), ⟨_, Finset.mem_image_of_mem _ hv⟩, inv_lift2.1 (by rw [h2]; exact haT), ?_⟩, h2⟩
    intro t ht hts htn htT
    have := hmin (t.image (XiVtx.mk v.half)) ((hX _ _).2 ht) (by rw [← h2]; exact Finset.image_subset_image hts) (htn.image _) (inv_lift2.2 htT)
    rw [← h2] at this
    exact Finset.image_injective (mk_inj _) this
  · rintro ⟨b, s, hs, rfl⟩
    obtain ⟨hsX, hsn, hsT, hmin⟩ := mem_atomsS.1 hs
    refine mem_atomsS.2 ⟨(hX _ _).2 hsX, hsn.image _, inv_lift2.2 hsT, fun t ht hts htn htT => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 hts
    rw [hmin r ((hX _ _).1 ht) (Finset.coe_subset.1 hr) (Finset.image_nonempty.1 htn) (inv_lift2.1 htT)]

theorem mem_hf2 (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) {b : Bool} {x : AtomOf (XiVtx B)} :
    x ∈ halfAtoms (orbitS Φ (lift2 '' 𝒯)) b ↔ ∃ s ∈ atomsS X (pr 𝒯 b), F74.RowIso.atomEmb b ⟨s⟩ = x := by
  unfold halfAtoms
  rw [Finset.mem_filter, verts_orbitS]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨b', s, hs, hsx⟩ := (atom_half2 hΦ hX).1 (atom_val h1)
    obtain ⟨v, hv⟩ := (mem_atomsS.1 hs).2.1
    have : b' = b := h2 ⟨b', v⟩ (by rw [← hsx]; exact Finset.mem_image_of_mem _ hv)
    subst this
    refine ⟨s, hs, ?_⟩
    cases x
    exact congrArg AtomOf.mk hsx
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Finset.mem_map.2 ⟨_, (atom_half2 hΦ hX).2 ⟨b, s, hs, rfl⟩, rfl⟩, fun v hv => ?_⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv
    rfl

theorem half_eq (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) (b : Bool) :
    induced (orbitS Φ (lift2 '' 𝒯)) (halfAtoms (orbitS Φ (lift2 '' 𝒯)) b) = (orbitS X (pr 𝒯 b)).image (Finset.map (F74.RowIso.atomEmb b)) := by
  ext A
  unfold induced
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hA : (((atomsS X (pr 𝒯 b)).map (AtomOf.emb (CPFVtx B))).filter fun a => F74.RowIso.atomEmb b a ∈ A).map (F74.RowIso.atomEmb b) = A := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := (mem_hf2 hΦ hX).1 (h2 hx)
        exact ⟨⟨t⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ ht, hx⟩, rfl⟩
    refine ⟨_, mem_orbitS.2 ⟨Finset.filter_subset _ _, ?_⟩, hA⟩
    rw [← hX b, ← F74.RowIso.biUnion_map_atomEmb, hA]
    exact (mem_orbitS.1 h1).2
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hA'
    have hs : A'.map (F74.RowIso.atomEmb b) ⊆ halfAtoms (orbitS Φ (lift2 '' 𝒯)) b := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
      exact (mem_hf2 hΦ hX).2 ⟨t, ht, rfl⟩
    refine ⟨mem_orbitS.2 ⟨hs.trans ?_, ?_⟩, hs⟩
    · rw [← verts_orbitS]; exact Finset.filter_subset _ _
    · rw [F74.RowIso.biUnion_map_atomEmb, hX]; exact h2

theorem hf2_cover (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) :
    halfAtoms (orbitS Φ (lift2 '' 𝒯)) false ∪ halfAtoms (orbitS Φ (lift2 '' 𝒯)) true = verts (orbitS Φ (lift2 '' 𝒯)) := by
  refine Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun x hx => ?_
  rw [verts_orbitS] at hx
  obtain ⟨b, s, hs, hsx⟩ := (atom_half2 hΦ hX).1 (atom_val hx)
  have hx' : F74.RowIso.atomEmb b ⟨s⟩ = x := by cases x; exact congrArg AtomOf.mk hsx
  cases b
  · exact Finset.mem_union_left _ ((mem_hf2 hΦ hX).2 ⟨s, hs, hx'⟩)
  · exact Finset.mem_union_right _ ((mem_hf2 hΦ hX).2 ⟨s, hs, hx'⟩)

theorem hf2_disj (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) :
    Disjoint (halfAtoms (orbitS Φ (lift2 '' 𝒯)) false) (halfAtoms (orbitS Φ (lift2 '' 𝒯)) true) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  obtain ⟨s, hs, rfl⟩ := (mem_hf2 hΦ hX).1 h0
  obtain ⟨v, hv⟩ := (mem_atomsS.1 hs).2.1
  exact Bool.false_ne_true ((Finset.mem_filter.1 h1).2 ⟨false, v⟩ (Finset.mem_image_of_mem _ hv))

end Halves

/-! Part C: the maps (6.2) are symmetries of the doubled fan. -/
section Sym
variable (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (hk : IsDecoration Q.cs Q.chi k)

include hω hk in
theorem xiT_mem (w : Q.G) {c : Finset (XiVtx Q.B)} (hc : c ∈ Xi Q.cs Q.chi ω k) : c.image (xiT Q.chi w) ∈ Xi Q.cs Q.chi ω k := by
  have h := F78.xiSym_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk w
  unfold XiSymAt at h
  exact h ▸ Finset.mem_image_of_mem _ hc

theorem vmap_true (j : ℕ) (w : Q.G) (v : XiVtx Q.B) : vmap Q.chi (j, true, w) v = liftXi (rowT Q.chi (j, 1)) (xiT Q.chi w v) := by
  change (⟨v.half, (Rx Q.chi)^[j] (Tmap Q.chi _ w v.vtx)⟩ : XiVtx Q.B) = ⟨v.half, (Rx Q.chi)^[j] (act Q.cs 1 (Tmap Q.chi _ w v.vtx))⟩
  rw [F74.Def.act_one]

theorem rho_one' (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation Q.cs 1) (F16.CoxeterSystem.geometricRepresentation Q.cs 1) z = z := by
  rw [map_one, LinearMap.prodMap_apply, Module.End.one_apply, Module.End.one_apply]

theorem lin_true (j : ℕ) (w : Q.G) (z) : lin Q.chi (j, true, w) z = rowL Q.chi (j, 1) (sigmaW Q.cs w z) := by
  unfold lin rowL
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rho_one']
  rfl

include hω hk in
theorem vmap_mem (p : ℕ × Bool × Q.G) {c : Finset (XiVtx Q.B)} (hc : c ∈ Xi Q.cs Q.chi ω k) : c.image (vmap Q.chi p) ∈ Xi Q.cs Q.chi ω k := by
  obtain ⟨j, b, w⟩ := p
  cases b
  · exact Xi_row Q hω k hk (j, w) hc
  · have h := Xi_row Q hω k hk (j, 1) (xiT_mem Q hω k hk w hc)
    rw [Finset.image_image] at h
    rw [show vmap Q.chi (j, true, w) = liftXi (rowT Q.chi (j, 1)) ∘ xiT Q.chi w from funext (vmap_true Q j w)]
    exact h

include hω hk in
theorem vmap_ray (p : ℕ × Bool × Q.G) {c : Finset (XiVtx Q.B)} (hc : c ∈ Xi Q.cs Q.chi ω k) {v : XiVtx Q.B} (hv : v ∈ c) :
    xiRay Q.chi k (vmap Q.chi p v) = lin Q.chi p (xiRay Q.chi k v) := by
  obtain ⟨j, b, w⟩ := p
  cases b
  · exact (ray_row Q.cs Q.chi k hk v.half (j, w) (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc hv)).1
  · rw [vmap_true, lin_true, ← F74.Equivar.xiRay_xiT Q.cs Q.chi ω k hk w c hc v hv]
    exact (ray_row Q.cs Q.chi k hk _ (j, 1) (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k (xiT_mem Q hω k hk w hc) (Finset.mem_image_of_mem _ hv))).1

theorem xiComplete (hω' : IsFundamentalWeights Q.M ω) (hk' : IsDecoration Q.cs Q.chi k) : IsCompleteFan ⊤ (xiRay Q.chi k) (Xi Q.cs Q.chi ω k) :=
  SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω' k hk'

theorem mem_ker' (H : Set (ℕ × Bool × Q.G)) (z) : z ∈ (⨅ p ∈ H, LinearMap.ker (lin Q.chi p - 1)) ↔ ∀ p ∈ H, lin Q.chi p z = z := by
  simp [Submodule.mem_iInf, sub_eq_zero]

theorem mem_fixU (D : Set Q.G) (H : Set (ℕ × Bool × Q.G)) (z) : z ∈ fixU Q.chi D H ↔ (z.1 ∈ fixSet Q.cs D ∧ z.2 ∈ fixSet Q.cs D) ∧ ∀ p ∈ H, lin Q.chi p z = z := by
  unfold fixU
  rw [Submodule.mem_inf, mem_ker', Submodule.mem_prod]

theorem lin_el (g : Q.G) (z) : lin Q.chi (0, false, g) z = (F16.CoxeterSystem.geometricRepresentation Q.cs g z.1, F16.CoxeterSystem.geometricRepresentation Q.cs g z.2) :=
  rowL_zero Q g z

theorem mem_fixU' (D : Set Q.G) (H : Set (ℕ × Bool × Q.G)) (z) : z ∈ fixU Q.chi D H ↔ ∀ p ∈ els D ∪ H, lin Q.chi p z = z := by
  rw [mem_fixU, mem_fixSet, mem_fixSet]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ p (⟨g, hg, rfl⟩ | hp)
    · rw [lin_el, h1 g hg, h2 g hg]
    · exact h3 p hp
  · intro h
    have h' : ∀ g ∈ D, (F16.CoxeterSystem.geometricRepresentation Q.cs g z.1, F16.CoxeterSystem.geometricRepresentation Q.cs g z.2) = z := fun g hg =>
      (lin_el Q g z).symm.trans (h _ (Or.inl ⟨g, hg, rfl⟩))
    exact ⟨⟨fun g hg => congrArg Prod.fst (h' g hg), fun g hg => congrArg Prod.snd (h' g hg)⟩, fun p hp => h p (Or.inr hp)⟩

/-- the invariant faces of `CPF(W)` under `D` and `H` are the faces over `Y` that are invariant under `H` -/
theorem orbit_flat (D : Set Q.G) (𝒯 : Set (CPFVtx Q.B → CPFVtx Q.B)) :
    orbitS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) 𝒯 = orbitS (cpf Q.cs Q.chi) ((rowT Q.chi '' ((fun g => ((0 : ℕ), g)) '' D)) ∪ 𝒯) := by
  have hm : ∀ s, s ∈ cpfOn Q.cs Q.chi (fixSet Q.cs D) ↔ s ∈ cpf Q.cs Q.chi ∧ ROTCM.Inv (rowT Q.chi '' ((fun g => ((0 : ℕ), g)) '' D)) s := by
    intro s
    classical
    unfold cpfOn
    simp only [Finset.mem_filter]
    exact and_congr_right fun hs => (inv_iff_pts Q D hs).symm
  have hat : atomsS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) 𝒯 = atomsS (cpf Q.cs Q.chi) ((rowT Q.chi '' ((fun g => ((0 : ℕ), g)) '' D)) ∪ 𝒯) := by
    ext s
    rw [mem_atomsS, mem_atomsS, inv_union, hm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨h1, h3, ⟨h2, h4⟩, fun t ht hts htn htT => h5 t ((hm t).2 ⟨ht, (inv_union.1 htT).1⟩) hts htn (inv_union.1 htT).2⟩
    · rintro ⟨h1, h3, ⟨h2, h4⟩, h5⟩
      exact ⟨⟨h1, h2⟩, h3, h4, fun t ht hts htn htT => h5 t ((hm t).1 ht).1 hts htn (inv_union.2 ⟨((hm t).1 ht).2, htT⟩)⟩
  ext A
  rw [mem_orbitS, mem_orbitS, hat]
  refine and_congr_right fun hA => ?_
  rw [hm]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := union_inv hA
  rw [inv_union] at this
  exact this.1

theorem induced_proof : INDUCED := by
  intro Q ω hω k hk D H
  have hF := xiComplete Q k hω hk
  have hU := u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hX : ∀ (b : Bool) (s : Finset (CPFVtx Q.B)), s.image (XiVtx.mk b) ∈ Xi Q.cs Q.chi ω k ↔ s ∈ cpf Q.cs Q.chi := F74.xi_half_faces Q.cs Q.chi ω k hU
  have hT := traceS hF ((fun p => (vmap Q.chi p, lin Q.chi p)) '' (els D ∪ H))
    (by rintro _ ⟨p, _, rfl⟩ c hc v hv; exact vmap_ray Q hω k hk p hc hv)
    (by rintro _ ⟨p, _, rfl⟩ c hc; exact vmap_mem Q hω k hk p hc)
  have e1 : Prod.fst '' ((fun p => (vmap Q.chi p, lin Q.chi p)) '' (els D ∪ H)) = vmap Q.chi '' (els D ∪ H) := by rw [Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ((fun p => (vmap Q.chi p, lin Q.chi p)) '' (els D ∪ H)), LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = fixU Q.chi D H := by
    ext z
    rw [fix_iff, mem_fixU']
    constructor
    · exact fun h p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro h
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact h p hp
  rw [e1, e2] at hT
  have e3 : vmap Q.chi '' (els D ∪ H) = lift2 '' ((fun p b => cop Q.chi p b) '' (els D ∪ H)) := by rw [Set.image_image]; rfl
  have e4 : ∀ b, pr ((fun p b => cop Q.chi p b) '' (els D ∪ H)) b = (rowT Q.chi '' ((fun g => ((0 : ℕ), g)) '' D)) ∪ (fun p => cop Q.chi p b) '' H := fun b => by
    unfold pr els
    rw [Set.image_image, Set.image_union, Set.image_image, Set.image_image]; rfl
  have hE : TR Q.cs Q.chi ω k D H = orbitS (Xi Q.cs Q.chi ω k) (lift2 '' ((fun p b => cop Q.chi p b) '' (els D ∪ H))) := by unfold TR; rw [e3]
  refine ⟨hT, ?_, ?_, fun b => ?_, fun b O => ?_⟩
  · rw [hE]; exact hf2_disj hF.1 hX
  · rw [hE]; exact hf2_cover hF.1 hX
  · rw [hE, half_eq hF.1 hX b, e4, orbit_flat]
  · unfold orbitSum
    exact Finset.sum_image fun _ _ _ _ h => mk_inj b h

end Sym

/-! Part D: one map `z ↦ w (conj z)`. -/
section Refl
variable (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (hk : IsDecoration Q.cs Q.chi k)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation (CoxFactor.cs Q)

theorem lin_conj (w : Q.G) (z) : lin Q.chi (0, true, w) z = (ρ w z.1, -ρ w z.2) := by
  rw [lin_true, rowL_zero, map_one]; rfl

theorem mem_conj (D : Set Q.G) (w : Q.G) (z) : z ∈ fixU Q.chi D {(0, true, w)} ↔ (z.1 ∈ fixSet Q.cs D ∧ ρ w z.1 = z.1) ∧ z.2 ∈ fixSet Q.cs D ∧ ρ w z.2 = -z.2 := by
  rw [mem_fixU]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := (lin_conj Q w z).symm.trans (h3 _ rfl)
    exact ⟨⟨h1, congrArg Prod.fst h4⟩, h2, neg_eq_iff_eq_neg.1 (congrArg Prod.snd h4)⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, h3⟩, fun p hp => ?_⟩
    rw [Set.mem_singleton_iff.1 hp, lin_conj, h2, h4, neg_neg]

theorem finrank_conj (D : Set Q.G) (w : Q.G) (hw : ∀ y ∈ fixSet Q.cs D, ρ w y ∈ fixSet Q.cs D) :
    Module.finrank ℝ (fixU Q.chi D {(0, true, w)}) = Module.finrank ℝ (sqFix Q.cs D w) := by
  let P : Submodule ℝ (Q.B →₀ ℝ) := fixSet Q.cs D ⊓ LinearMap.ker (ρ w - 1)
  let N : Submodule ℝ (Q.B →₀ ℝ) := fixSet Q.cs D ⊓ LinearMap.ker (ρ w + 1)
  have hP : ∀ x, x ∈ P ↔ x ∈ fixSet Q.cs D ∧ ρ w x = x := fun x => by simp [P, Submodule.mem_inf, sub_eq_zero]
  have hN : ∀ x, x ∈ N ↔ x ∈ fixSet Q.cs D ∧ ρ w x = -x := fun x => by simp [N, Submodule.mem_inf, add_eq_zero_iff_eq_neg]
  have e1 : fixU Q.chi D {(0, true, w)} = P.prod N := by
    ext z; rw [mem_conj, Submodule.mem_prod, hP, hN]
  have e2 : sqFix Q.cs D w = P ⊔ N := by
    apply le_antisymm
    · intro x hx
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
      have h3 : ρ w (ρ w x) = x := by
        have := LinearMap.mem_ker.1 h1
        rwa [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at this
      refine Submodule.mem_sup.2 ⟨(1 / 2 : ℝ) • (x + ρ w x), (hP _).2 ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ h2 (hw x h2)), ?_⟩,
        (1 / 2 : ℝ) • (x - ρ w x), (hN _).2 ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ h2 (hw x h2)), ?_⟩, by module⟩
      · rw [map_smul, map_add, h3, add_comm]
      · rw [map_smul, map_sub, h3, ← smul_neg, neg_sub]
    · have h : ∀ x, x ∈ sqFix Q.cs D w ↔ ρ w (ρ w x) = x ∧ x ∈ fixSet Q.cs D := fun x => by
        unfold sqFix; rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero]
      refine sup_le (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨h1, h2⟩ := (hP x).1 hx; exact (h x).2 ⟨by rw [h2, h2], h1⟩
      · obtain ⟨h1, h2⟩ := (hN x).1 hx; exact (h x).2 ⟨by rw [h2, map_neg, h2, neg_neg], h1⟩
  have e3 : P ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
    have h3 : x = -x := ((hP x).1 h1).2.symm.trans ((hN x).1 h2).2
    exact (Submodule.mem_bot ℝ).2 (self_eq_neg.1 h3)
  have h := Submodule.finrank_sup_add_finrank_inf_eq P N
  have : Module.Free ℝ P := Module.Free.of_divisionRing ℝ P
  have : Module.Free ℝ N := Module.Free.of_divisionRing ℝ N
  rw [e3, finrank_bot] at h
  rw [e1, e2, (Submodule.prodEquiv P N).finrank_eq, Module.finrank_prod]
  omega

theorem cop_conj (w : Q.G) (b : Bool) : cop Q.chi (0, true, w) b = Tmap Q.chi (if b then Refl.SR else Refl.S) w := rfl

theorem KY_eq (D : Set Q.G) (w : Q.G) (b : Bool) :
    orbitS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) ((fun p => cop Q.chi p b) '' {(0, true, w)}) = KY Q.cs Q.chi D (if b then Refl.SR else Refl.S) w := by
  rw [Set.image_singleton, orbitS_singleton]; rfl

theorem cpfOn_complex (D : Set Q.G) : IsComplex (cpfOn Q.cs Q.chi (fixSet Q.cs D)) := by
  classical
  have h := F16.cpf_isComplex Q.cs Q.chi
  unfold cpfOn
  refine ⟨Finset.mem_filter.2 ⟨h.1, by simp⟩, fun s hs t ht => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨h.2 s h1 t ht, fun v hv => h2 v (ht hv)⟩

theorem KY_complex (D : Set Q.G) (w : Q.G) (F : Refl) : IsComplex (KY Q.cs Q.chi D F w) := by
  unfold KY; rw [← orbitS_singleton]; exact orbitS_isComplex (cpfOn_complex Q D)

theorem dual_fin {V : Type} [LinearOrder V] [Fintype V] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N) (A₀ A₁ : Finset V)
    (hc : ∀ x, x ∈ A₁ ↔ x ∉ A₀) (i : ℤ) : Nonempty (homology (induced Ψ A₀) i ≃ₗ[ℤ] cohomology (induced Ψ A₁) (N - 1 - i)) := by
  obtain rfl : A₁ = A₀ᶜ := by ext x; rw [hc, Finset.mem_compl]
  exact F1.alexander_duality Ψ N hΨ A₀ i

/-- Alexander duality for two complementary classes of vertices, on a vertex type that need not be finite -/
theorem dual_halves {V V₀ V₁ : Type} [LinearOrder V] [LinearOrder V₀] [LinearOrder V₁] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N)
    (A₀ A₁ : Finset V) (hcov : verts Ψ ⊆ A₀ ∪ A₁) (hdis : Disjoint A₀ A₁) (K₀ : Finset (Finset V₀)) (K₁ : Finset (Finset V₁))
    (h₀ : SimpIso (induced Ψ A₀) K₀) (h₁ : SimpIso (induced Ψ A₁) K₁) (i : ℤ) : Nonempty (homology K₀ i ≃ₗ[ℤ] cohomology K₁ (N - 1 - i)) := by
  have hsub : ∀ s ∈ Ψ, s ⊆ F11.verts Ψ := F11.Iso.subset_verts_of_isComplex Ψ hΨ.1
  have hS : IsHomologySphere (F11.Iso.res Ψ) N := by
    have h := hΨ
    rw [← F11.Iso.push_res Ψ hsub] at h
    exact (F10.Stellar.push_isHomologySphere_iff _ _ N).1 h
  obtain ⟨e⟩ := dual_fin (F11.Iso.res Ψ) N hS (A₀.subtype fun x => x ∈ F11.verts Ψ) (A₁.subtype fun x => x ∈ F11.verts Ψ) (fun x => by
    rw [Finset.mem_subtype, Finset.mem_subtype]
    constructor
    · exact fun h h' => Finset.disjoint_left.1 hdis h' h
    · intro h
      rcases Finset.mem_union.1 (hcov x.2) with h' | h'
      · exact absurd h' h
      · exact h') i
  obtain ⟨e₀⟩ := (F16.Glue.simpIso_homIso _ _ (F16.Glue.simpIso_trans _ _ _ (F74.Sph.simpIso_induced_res Ψ hΨ.1 hS.1 _ A₀ fun x => Finset.mem_subtype) h₀)).2 i
  obtain ⟨e₁⟩ := cohomology_of_simpIso (F16.Glue.simpIso_trans _ _ _ (F74.Sph.simpIso_induced_res Ψ hΨ.1 hS.1 _ A₁ fun x => Finset.mem_subtype) h₁) (N - 1 - i)
  exact ⟨e₀.symm.trans (e.trans e₁)⟩

include hω hk in
/-- an invariant face stays invariant under an element that commutes with `w` and keeps `Y` -/
theorem inv_act (D : Set Q.G) {w u : Q.G} (hu : u * w = w * u) (hY : ∀ y ∈ fixSet Q.cs D, ρ u y ∈ fixSet Q.cs D) {c : Finset (XiVtx Q.B)} (hc : c ∈ Xi Q.cs Q.chi ω k)
    (h : ROTCM.Inv (vmap Q.chi '' (els D ∪ {(0, true, w)})) c) : ROTCM.Inv (vmap Q.chi '' (els D ∪ {(0, true, w)})) (c.image (L90SPH.xiAct Q.cs u)) := by
  classical
  have hU := u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hcx := (xiComplete Q k hω hk).1
  have hpt : ∀ v ∈ c, v.vtx.pt ∈ fixSet Q.cs D := by
    intro v hv
    rw [mem_fixSet]
    intro g hg
    have h1 : vmap Q.chi (0, false, g) v ∈ c := inv_mem h ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩ hv
    have h2 : ({v.vtx, act Q.cs g v.vtx} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := by
      rw [← F74.xi_half_faces Q.cs Q.chi ω k hU v.half]
      refine hcx.2 c hc _ fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hv
      · rw [Finset.mem_singleton.1 hy]; exact h1
    exact congrArg CPFVtx.pt (root_inj Q h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _) rfl : act Q.cs g v.vtx = v.vtx)
  rintro _ ⟨p, ⟨g, hg, rfl⟩ | hp, rfl⟩
  · have : (c.image (L90SPH.xiAct Q.cs u)).image (vmap Q.chi (0, false, g)) = (c.image (L90SPH.xiAct Q.cs u)).image id := Finset.image_congr fun x hx => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have h1 := (mem_fixSet Q D _).1 (hY _ (hpt v hv)) g hg
      change (⟨v.half, ⟨v.vtx.root, ρ g (ρ u v.vtx.pt)⟩⟩ : XiVtx Q.B) = ⟨v.half, ⟨v.vtx.root, ρ u v.vtx.pt⟩⟩
      rw [h1]
    rw [this, Finset.image_id]
  · rw [Set.mem_singleton_iff.1 hp]
    have h1 : c.image (xiT Q.chi w) = c := h _ ⟨(0, true, w), Or.inr rfl, rfl⟩
    change (c.image (L90SPH.xiAct Q.cs u)).image (xiT Q.chi w) = _
    conv_rhs => rw [← h1]
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v hv => L90SPH.xiT_act Q.cs Q.irr Q.chi hu (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc (Finset.mem_coe.1 hv))

include hω hk in
theorem TR_act (D : Set Q.G) {w u : Q.G} (hu : u * w = w * u) (hY : ∀ y ∈ fixSet Q.cs D, ρ u y ∈ fixSet Q.cs D) (hY' : ∀ y ∈ fixSet Q.cs D, ρ u⁻¹ y ∈ fixSet Q.cs D)
    {A : Finset (AtomOf (XiVtx Q.B))} (hA : A ∈ TR Q.cs Q.chi ω k D {(0, true, w)}) : A.image (L90SPH.xiAtomAct Q.cs u) ∈ TR Q.cs Q.chi ω k D {(0, true, w)} := by
  classical
  have hu' : u⁻¹ * w = w * u⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_inv_cancel_right]
  unfold TR at hA ⊢
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hA
  refine mem_orbitS.2 ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a1, a2, a3, a4⟩ := mem_atomsS.1 (atom_val (h1 ha))
    refine Finset.mem_map.2 ⟨a.val.image (L90SPH.xiAct Q.cs u), mem_atomsS.2 ⟨L90SPH.Xi_act Q.cs Q.chi ω k u a1, a2.image _, inv_act Q hω k hk D hu hY a1 a3, fun t ht hts htn htT => ?_⟩, rfl⟩
    have h3 := a4 (t.image (L90SPH.xiAct Q.cs u⁻¹)) (L90SPH.Xi_act Q.cs Q.chi ω k u⁻¹ ht) (by rw [← L90SPH.image_inv Q.cs u a.val]; exact Finset.image_subset_image hts) (htn.image _)
      (inv_act Q hω k hk D hu' hY' ht htT)
    rw [← h3, Finset.image_image, show L90SPH.xiAct (B := Q.B) Q.cs u ∘ L90SPH.xiAct Q.cs u⁻¹ = id from funext (L90SPH.xiAct_inv Q.cs u), Finset.image_id]
  · have : (A.image (L90SPH.xiAtomAct Q.cs u)).biUnion AtomOf.val = (A.biUnion AtomOf.val).image (L90SPH.xiAct Q.cs u) := by
      rw [Finset.image_biUnion, Finset.biUnion_image]; rfl
    rw [this]; exact L90SPH.Xi_act Q.cs Q.chi ω k u h2

theorem inv_flat (D : Set Q.G) {u : Q.G} (hY : ∀ y ∈ fixSet Q.cs D, ρ u y ∈ fixSet Q.cs D) : ∀ y ∈ fixSet Q.cs D, ρ u⁻¹ y ∈ fixSet Q.cs D := by
  have h : ∀ n : ℕ, ∀ y ∈ fixSet Q.cs D, ρ (u ^ n) y ∈ fixSet Q.cs D := by
    intro n
    induction n with
    | zero => intro y hy; rw [pow_zero, map_one]; exact hy
    | succ n ih => intro y hy; rw [pow_succ, map_mul]; exact ih _ (hY y hy)
  have e : u⁻¹ = u ^ (orderOf u - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos u), pow_orderOf_eq_one]
  rw [e]; exact h _

theorem refl_proof : REFL := by
  intro Q ω hω k hk D w hw
  classical
  obtain ⟨h1, h2, h3, h4, -⟩ := induced_proof Q ω hω k hk D {(0, true, w)}
  have hfr := finrank_conj Q D w hw
  have h4' : ∀ b : Bool, induced (TR Q.cs Q.chi ω k D {(0, true, w)}) (halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) b) =
      (KY Q.cs Q.chi D (if b then Refl.SR else Refl.S) w).image (Finset.map (F74.RowIso.atomEmb b)) := fun b => by rw [h4 b, KY_eq]
  have hS := F74.fanSphere _ _ _ _ _ h1
  rw [hfr] at hS
  have hiso : ∀ b : Bool, SimpIso (induced (TR Q.cs Q.chi ω k D {(0, true, w)}) (halfAtoms (TR Q.cs Q.chi ω k D {(0, true, w)}) b)) (KY Q.cs Q.chi D (if b then Refl.SR else Refl.S) w) :=
    fun b => by
      rw [h4' b]
      exact Glue.simpIso_symm _ _ ((Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image (F74.RowIso.atomEmb b) _ (KY_complex Q D w _)))
  have hdual : ∀ i : ℤ, Nonempty (homology (KY Q.cs Q.chi D Refl.S w) i ≃ₗ[ℤ] cohomology (KY Q.cs Q.chi D Refl.SR w) ((Module.finrank ℝ (sqFix Q.cs D w) : ℤ) - 2 - i)) := fun i => by
    have h := dual_halves _ _ hS _ _ h3.ge h2 _ _ (hiso false) (hiso true) i
    rw [show (Module.finrank ℝ (sqFix Q.cs D w) : ℤ) - 1 - 1 - i = (Module.finrank ℝ (sqFix Q.cs D w) : ℤ) - 2 - i by ring] at h
    exact h
  have hcard : ∀ b : Bool, ∀ s ∈ KY Q.cs Q.chi D (if b then Refl.SR else Refl.S) w, s.card ≤ Module.finrank ℝ (sqFix Q.cs D w) := by
    intro b s hs
    have h5 : s.map (F74.RowIso.atomEmb b) ∈ TR Q.cs Q.chi ω k D {(0, true, w)} := by
      have h6 := Finset.mem_image_of_mem (Finset.map (F74.RowIso.atomEmb b)) hs
      rw [← h4' b] at h6
      exact (Finset.mem_filter.1 h6).1
    have h7 := F1.Sphere.sphere_card_le _ _ hS _ h5
    rw [Finset.card_map] at h7
    omega
  have hpar := HXT38.nonreal_even (F16.CoxeterMatrix.geometricForm Q.M) (fun x y => F16.Glue.geometricForm_comm x y) (fun x hx => F16.Glue.geometricForm_pos Q.cs x hx) (F16.CoxeterSystem.geometricRepresentation Q.cs w)
    (fun x y => F16.Glue.geometricForm_geometricRepresentation Q.cs w x y) (fixSet Q.cs D) hw
  have hle : Module.finrank ℝ (sqFix Q.cs D w) ≤ Module.finrank ℝ (fixSet Q.cs D) := Submodule.finrank_mono inf_le_right
  have hsg : (-1 : ℤ) ^ Module.finrank ℝ (sqFix Q.cs D w) = (-1 : ℤ) ^ Module.finrank ℝ (fixSet Q.cs D) := by
    obtain ⟨m, hm⟩ := hpar
    have : Module.finrank ℝ (fixSet Q.cs D) = Module.finrank ℝ (sqFix Q.cs D w) + 2 * m := by
      change Module.finrank ℝ (fixSet Q.cs D) - Module.finrank ℝ (sqFix Q.cs D w) = m + m at hm
      omega
    rw [this, pow_add, pow_mul]; norm_num
  refine ⟨⟨h1, hfr, h2, h3, h4'⟩, ⟨hdual, ?_⟩, fun u hu hY => ?_⟩
  · rw [← hsg]
    exact euler_duality _ _ (KY_complex Q D w _) (KY_complex Q D w _) _ (hcard false) (hcard true) hdual
  · have hY' := inv_flat Q D hY
    have hu' : u⁻¹ * w = w * u⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_inv_cancel_right]
    have hinv : ∀ A : AtomOf (XiVtx Q.B), L90SPH.xiAtomAct Q.cs u (L90SPH.xiAtomAct Q.cs u⁻¹ A) = A := fun A => by
      rw [← L90SPH.atomAct_mul, mul_inv_cancel, L90SPH.atomAct_one]
    have hc : ∀ v, F16.CoxeterSystem.geometricRepresentation Q.cs w (F16.CoxeterSystem.geometricRepresentation Q.cs u v) = F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.CoxeterSystem.geometricRepresentation Q.cs w v) := fun v => by rw [← ROTCM.rho_mul, ← ROTCM.rho_mul, hu]
    refine ⟨fun z hz => ?_, L90SPH.cForm_act Q.cs u, Finset.Subset.antisymm ?_ ?_, fun b => Finset.Subset.antisymm ?_ ?_, L90SPH.orbitSum_act Q.cs Q.chi k u⟩
    · rw [mem_conj] at hz ⊢
      obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
      refine ⟨⟨hY _ z1, ?_⟩, hY _ z3, ?_⟩
      · change F16.CoxeterSystem.geometricRepresentation Q.cs w (F16.CoxeterSystem.geometricRepresentation Q.cs u z.1) = F16.CoxeterSystem.geometricRepresentation Q.cs u z.1; rw [hc, z2]
      · change F16.CoxeterSystem.geometricRepresentation Q.cs w (F16.CoxeterSystem.geometricRepresentation Q.cs u z.2) = -F16.CoxeterSystem.geometricRepresentation Q.cs u z.2; rw [hc, z4, map_neg]
    · intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
      exact TR_act Q hω k hk D hu hY hY' hA'
    · intro A hA
      refine Finset.mem_image.2 ⟨A.image (L90SPH.xiAtomAct Q.cs u⁻¹), TR_act Q hω k hk D hu' hY' (by rw [inv_inv]; exact hY) hA, ?_⟩
      rw [Finset.image_image, show L90SPH.xiAtomAct (B := Q.B) Q.cs u ∘ L90SPH.xiAtomAct Q.cs u⁻¹ = id from funext hinv, Finset.image_id]
    · intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
      exact L90SPH.half_act Q.cs u (fun s hs => TR_act Q hω k hk D hu hY hY' hs) b hA'
    · intro A hA
      exact Finset.mem_image.2 ⟨_, L90SPH.half_act Q.cs u⁻¹ (fun s hs => TR_act Q hω k hk D hu' hY' (by rw [inv_inv]; exact hY) hs) b hA, hinv A⟩

end Refl

theorem unitProof_FANIND : UNIT_FANIND := ⟨induced_proof, refl_proof⟩

end FANIND
