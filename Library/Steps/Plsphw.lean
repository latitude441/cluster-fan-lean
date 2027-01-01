/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Plsph
public import Library.Steps.L90sph
public import Library.Steps.Fanfix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PLSPH

open F1 F74

open Classical in
/-- the disjoint unions of one face of each. -/
noncomputable def joinC {K : Type} [Fintype K] {ι : K → Type} (Φ : ∀ k, Finset (Finset (ι k))) : Finset (Finset (Σ k, ι k)) :=
  (Fintype.piFinset Φ).image fun f => Finset.univ.sigma f

open Classical in
/-- The vectors of the product fan: the vector of a vertex of the factor `k`, put in the component `k`. -/
noncomputable def joinRay {K : Type} {U ι : K → Type} [∀ k, AddCommGroup (U k)] (ρ : ∀ k, ι k → U k) (v : Σ k, ι k) : ∀ k, U k := Pi.single v.1 (ρ v.1 v.2)

end PLSPH

namespace PLSPHW

open F1 F16 F74 PLSPH ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- A finite group `Θ` acts on the vertices of a complete simplicial fan in a real vector space `U` and by linear maps `σ θ` on `U`; it moves the vectors as
`σ` says and maps faces to faces. Then the orbit complex (the vertices are the orbits that are faces) is a combinatorial sphere, and its dimension is one less than the dimension
of the space of the fixed points.

Source. The fan paper, Lemma 7.12, part (2).

Hand proof. The theorem on fixed fans (`FANFIX.unitProof_FANFIX`) says: if a finite group acts on the vertices of a complete simplicial fan and by linear maps on the
space, compatibly with the vectors and the faces, then the orbits that are faces, with the orbit sums as vectors, form a complete simplicial fan in the
space of the fixed points. The complex of a complete simplicial fan in a space of dimension d is a combinatorial sphere of dimension d - 1
(`PLSPH.isCombSphere_of_fan`, part (1) of the lemma): two complete simplicial fans in one space have a common refinement that is again a complete simplicial fan,
so their complexes have isomorphic subdivisions; one of them can be taken with the boundary of a simplex as its complex; and the link of a face with m vertices is the complex
of a complete simplicial fan in the quotient of dimension d - m. Apply this to the fixed fan.

Fidelity. Same statement. "Combinatorial sphere" with the number d means: PL homeomorphic to the boundary of the d-simplex, and the same for the link of each
face, in the matching dimension; so the dimension of the sphere is d - 1. The fan is in the whole space U. -/
def FIXED : Prop :=
  ∀ (U ι Θ : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [Group Θ] [Finite Θ] [MulAction Θ ι] (σ : Θ →* Module.End ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)), IsCompleteFan ⊤ ρ Φ → (∀ (θ : Θ) (v : ι), {v} ∈ Φ → ρ (θ • v) = σ θ (ρ v)) → (∀ (θ : Θ), ∀ c ∈ Φ, c.image (fun v => θ • v) ∈ Φ) →
      IsCombSphere (orbitS Φ (FANFIX.maps Θ ι)) (Module.finrank ℝ ↥(⨅ θ : Θ, LinearMap.ker (σ θ - 1)))

/-- The product of finitely many complete simplicial fans is a complete simplicial fan; its complex is the join of the complexes, and the join is a combinatorial
sphere; the dimensions of the spaces add up.

Source. The fan paper, Corollary 7.13, part (3), for arbitrary complete simplicial fans.

Hand proof. A face of the join is the disjoint union of one face c_k of each complex. A nonnegative coordinate vector x on the disjoint union of the vertices that has its
support in such a face is a family of nonnegative coordinate vectors x_k with support in c_k, and the point of x in the product of the spaces has the components
sum x_k(a) rho_k(a). Each fan is complete and simplicial, so each component z_k of a point z of the product has exactly one such x_k. So z has exactly one
coordinate vector x. A complex with vectors in E in which every point of E has exactly one coordinate vector supported on a face is a complete simplicial fan. Hence the join
is the complex of a complete simplicial fan in the product, whose dimension is the sum of the dimensions, and it is a combinatorial sphere because
the complex of each complete simplicial fan is one.

Fidelity. More general than the print: any finite family of complete simplicial fans, each in a subspace E_k. The case of the doubled cluster fans is `ALLW`. -/
def PRODUCT : Prop :=
  ∀ (K : Type) [Fintype K] (U ι : K → Type) [∀ k, AddCommGroup (U k)] [∀ k, Module ℝ (U k)] [∀ k, LinearOrder (ι k)] [LinearOrder (Σ k, ι k)]
    (E : ∀ k, Submodule ℝ (U k)) (ρ : ∀ k, ι k → U k) (Φ : ∀ k, Finset (Finset (ι k))), (∀ k, IsCompleteFan (E k) (ρ k) (Φ k)) →
      IsCompleteFan (Submodule.pi Set.univ E) (joinRay ρ) (joinC Φ) ∧ IsCombSphere (joinC Φ) (∑ k, Module.finrank ℝ (E k))

/-- its complex is a combinatorial sphere of dimension `2n - 1`, `n` the number of nodes.

Source. The fan paper, Corollary 7.13, part (1).

Hand proof. The doubled cluster fan is a complete simplicial fan in V + iV, a real space of dimension 2n (Theorem B, `SIGN1FAN.unitProof_SIGN1FAN`). The complex of a complete
simplicial fan in a space of dimension d is a combinatorial sphere of dimension d - 1. Here d = 2n.

Fidelity. Same statement; the number 2n in the formal text is the dimension of the space, so the sphere has the dimension 2n - 1. -/
def DOUBLED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → IsCombSphere (Xi cs χ ω k) (2 * Fintype.card B)

/-- the product of the doubled cluster fans of the
factors is a complete simplicial fan in the whole space, and its complex, the join, is a combinatorial sphere of dimension `2n - 1`, `n` the number of all nodes.

Source. The fan paper, Corollary 7.13, part (3).

Hand proof. Apply `PRODUCT` to the doubled cluster fans of the factors W_j. Each is a complete simplicial fan in the whole space V_j + iV_j of dimension 2 n_j, so the product
of the spaces is the whole product, and its dimension is 2 (n_1 + ... + n_r).

Fidelity. Same statement. The family of the factors is any finite family, the empty one included; the cones of the product are given by their sets of rays, that is by the join. -/
def ALLW : Prop :=
  ∀ (K : Type) [Fintype K] (B W : K → Type) [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] (M : ∀ j, CoxeterMatrix (B j)) [∀ j, Group (W j)] [∀ j, Finite (W j)]
    (cs : ∀ j, CoxeterSystem (M j) (W j)), (∀ j, IsIrreducible (M j)) → ∀ (χ : ∀ j, Bicolouring (cs j)) (ω : ∀ j, B j → B j →₀ ℝ), (∀ j, IsFundamentalWeights (M j) (ω j)) →
      ∀ k : ∀ j, (B j →₀ ℝ) → ZMod (2 * ((χ j).order + 2)), (∀ j, IsDecoration (cs j) (χ j) (k j)) → ∀ [LinearOrder (Σ j, XiVtx (B j))],
        IsCompleteFan ⊤ (joinRay fun j => xiRay (χ j) (k j)) (joinC fun j => Xi (cs j) (χ j) (ω j) (k j)) ∧
          IsCombSphere (joinC fun j => Xi (cs j) (χ j) (ω j) (k j)) (2 * ∑ j, Fintype.card (B j))

/-- For each `w` a permutation `pi` of the vertices of the doubled fan acts on the faces as `z -> w conj(z)`, and the orbit complex of `pi` is a combinatorial sphere whose two halves are the complexes of the two reflections.

Source. The fan paper, Corollary 7.13, part (2), in the form with the fixed fan written out.

Hand proof. The theorem on the fixed fans (`L90SPH.unitProof_L90SPH`) gives the permutation pi with the ray of pi(v) equal to w conj(ray of v) on all faces, and says that the orbit complex of pi is the
complex of a complete simplicial fan in the space of the z with w conj(z) = z, with the vertices of the two copies as its two halves. This space has the dimension
kappa = dim ker(w^2 - 1). The complex of a complete simplicial fan in a space of dimension kappa is a combinatorial sphere of dimension kappa - 1.

Fidelity. A stronger form of the printed part (2): the sphere is not only claimed to exist, it is the orbit complex of the map z -> w conj(z) on the doubled fan. The
isomorphisms of the two halves are inside the clause `RowAt`; the printed form is `Q85PL`. -/
def TRACEPL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ w : W,
      ∃ π : XiVtx B ≃ XiVtx B, (∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) ∧ L90SPH.RowAt cs χ k w (orbitC (Xi cs χ ω k) π) ∧
        IsCombSphere (orbitC (Xi cs χ ω k) π) (L90SPH.kap cs w)

/-- For every finite irreducible `W`, every colouring and every `w` there are one combinatorial sphere `Δ` of dimension `κ - 1`,
`κ = dim ker (w² - 1)`, and a set `X` of its vertices such that the subcomplex induced on `X` is isomorphic to `K(F, w)` for this colouring and the subcomplex induced on the
other vertices is isomorphic to `K(F, w)` for the exchanged colouring.

Source. The fan paper, Corollary 7.13, part (2).

Hand proof. Take the combinatorial sphere of `TRACEPL`: the complex of the fixed fan of z -> w conj(z), of dimension kappa - 1. Its vertices are the disjoint union of the orbits on the
first copy and those on the second copy. The subcomplex induced on the second copy is K(SR, w), and the one induced on the first copy is K(S, w). Exchanging the two
colours exchanges the roles of the two reflections up to isomorphism, so K(S, w) for the given colouring is isomorphic to K(SR, w) for the exchanged colouring.

Fidelity. The print has the two reflections S_1 and S_2 for one colouring; the formal text has the one reflection SR for the two colourings, so X is the printed P_2 and its complement
is P_1. The two forms agree by the isomorphism in the last step. -/
def Q85PL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (w : W),
      ∃ (V : Type) (_ : LinearOrder V) (Δ : Finset (Finset V)) (X : Finset V), IsCombSphere Δ (L90SPH.kap cs w) ∧ X ⊆ verts Δ ∧
        SimpIso (induced Δ X) (Kfw cs χ Refl.SR w) ∧ SimpIso (induced Δ (verts Δ \ X)) (Kfw cs (F62.swapChi χ) Refl.SR w)

def UNIT_PLSPHW : Prop := FIXED ∧ PRODUCT ∧ DOUBLED ∧ ALLW ∧ TRACEPL ∧ Q85PL

end PLSPHW

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

section Join

variable {K : Type} [Fintype K] {U ι : K → Type} [∀ k, AddCommGroup (U k)] [∀ k, Module ℝ (U k)] [∀ k, LinearOrder (ι k)] [LinearOrder (Σ k, ι k)]
  {E : ∀ k, Submodule ℝ (U k)} {ρ : ∀ k, ι k → U k} {Φ : ∀ k, Finset (Finset (ι k))}

omit [∀ k, LinearOrder (ι k)] [LinearOrder (Σ k, ι k)] in
theorem mem_joinC {c : Finset (Σ k, ι k)} : c ∈ joinC Φ ↔ ∃ f : ∀ k, Finset (ι k), (∀ k, f k ∈ Φ k) ∧ Finset.univ.sigma f = c := by
  classical
  unfold joinC
  rw [Finset.mem_image]
  exact ⟨fun ⟨f, hf, e⟩ => ⟨f, Fintype.mem_piFinset.1 hf, e⟩, fun ⟨f, hf, e⟩ => ⟨f, Fintype.mem_piFinset.2 hf, e⟩⟩

omit [∀ k, LinearOrder (ι k)] [LinearOrder (Σ k, ι k)] in
theorem join_pt {f : ∀ k, Finset (ι k)} {x : (Σ k, ι k) → ℝ} (hx : ∀ v ∉ Finset.univ.sigma f, x v = 0) (k : K) :
    fanPt (joinRay ρ) x k = fanPt (ρ k) (fun a => x ⟨k, a⟩) := by
  classical
  have hk : ∀ a ∉ f k, x ⟨k, a⟩ = 0 := fun a ha => hx _ fun h => ha (Finset.mem_sigma.1 h).2
  rw [fanPt_eq _ hx, fanPt_eq (ρ k) hk, Finset.sum_sigma, Finset.sum_apply, Finset.sum_eq_single k]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply]
    unfold joinRay
    simp
  · intro j _ hj
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Pi.smul_apply]
    unfold joinRay
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The product of complete simplicial fans is a complete simplicial fan; its complex is the join. -/
theorem joinFan (h : ∀ k, IsCompleteFan (E k) (ρ k) (Φ k)) : IsCompleteFan (Submodule.pi Set.univ E) (joinRay ρ) (joinC Φ) := by
  classical
  have hadm : ∀ x : (Σ k, ι k) → ℝ, Adm (joinC Φ) x → ∀ k, Adm (Φ k) (fun a => x ⟨k, a⟩) ∧ fanPt (joinRay ρ) x k = fanPt (ρ k) fun a => x ⟨k, a⟩ := by
    rintro x ⟨h0, c, hc, h1⟩ k
    obtain ⟨f, hf, rfl⟩ := mem_joinC.1 hc
    exact ⟨⟨fun a => h0 _, f k, hf k, fun a ha => h1 _ fun h => ha (Finset.mem_sigma.1 h).2⟩, join_pt h1 k⟩
  refine fan_of_unique ⟨mem_joinC.2 ⟨fun _ => ∅, fun k => (h k).1.1, by ext v; simp⟩, fun s hs t hts => ?_⟩ (fun c hc v hv => ?_) (fun z hz => ?_) fun x y hx hy he => ?_
  · obtain ⟨f, hf, rfl⟩ := mem_joinC.1 hs
    refine mem_joinC.2 ⟨fun k => (f k).filter fun a => (⟨k, a⟩ : Σ k, ι k) ∈ t, fun k => (h k).1.2 _ (hf k) _ (Finset.filter_subset _ _), ?_⟩
    ext ⟨k, a⟩
    rw [Finset.mem_sigma, Finset.mem_filter]
    exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, (Finset.mem_sigma.1 (hts h)).2, h⟩⟩
  · obtain ⟨f, hf, rfl⟩ := mem_joinC.1 hc
    obtain ⟨k, a⟩ := v
    have ha := (h k).2.1 _ (hf k) a (Finset.mem_sigma.1 hv).2
    rw [Submodule.mem_pi]
    intro j _
    unfold joinRay
    by_cases hj : j = k
    · subst hj; simpa using ha
    · simp [Pi.single_eq_of_ne hj]
  · have h1 : ∀ k, ∃ x, Adm (Φ k) x ∧ fanPt (ρ k) x = z k := fun k => exists_adm (h k) (Submodule.mem_pi.1 hz k (Set.mem_univ k))
    choose y hy hyz using h1
    choose hy0 f hf hy1 using hy
    have hzero : ∀ v ∉ Finset.univ.sigma f, y v.1 v.2 = 0 := fun v hv => hy1 v.1 v.2 fun h => hv (Finset.mem_sigma.2 ⟨Finset.mem_univ _, h⟩)
    refine ⟨fun v => y v.1 v.2, ⟨fun v => hy0 _ _, _, mem_joinC.2 ⟨f, hf, rfl⟩, hzero⟩, ?_⟩
    funext k
    rw [join_pt hzero k]
    exact hyz k
  · funext ⟨k, a⟩
    have e := adm_inj (h k) (hadm x hx k).1 (hadm y hy k).1 (by rw [← (hadm x hx k).2, ← (hadm y hy k).2, he])
    exact congrFun e a

/-- The space of the product, as a product of the spaces. -/
def piEquiv (E : ∀ k, Submodule ℝ (U k)) : Submodule.pi Set.univ E ≃ₗ[ℝ] ∀ k, E k where
  toFun x k := ⟨x.1 k, Submodule.mem_pi.1 x.2 k (Set.mem_univ k)⟩
  invFun y := ⟨fun k => (y k : U k), Submodule.mem_pi.2 fun k _ => (y k).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The join of the complexes of complete simplicial fans is a combinatorial sphere. -/
theorem isCombSphere_join (h : ∀ k, IsCompleteFan (E k) (ρ k) (Φ k)) : IsCombSphere (joinC Φ) (∑ k, Module.finrank ℝ (E k)) := by
  have hf : ∀ k, FiniteDimensional ℝ (E k) := fun k => finite_of_fan (h k)
  have e := isCombSphere_of_fan (joinFan h)
  rwa [(piEquiv E).finrank_eq, Module.finrank_pi_fintype] at e

end Join

end PLSPH

namespace PLSPHW

open F1 F16 F74 PLSPH ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem fixed : FIXED := by
  intro U ι Θ _ _ _ _ _ _ σ ρ Φ hF hρ hΦ
  exact isCombSphere_of_fan (FANFIX.unitProof_FANFIX U ι Θ σ ρ Φ hF hρ hΦ).2.2.1

theorem product : PRODUCT := by
  intro K _ U ι _ _ _ _ E ρ Φ h
  exact ⟨joinFan h, isCombSphere_join h⟩

theorem xi_fan (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) :=
  SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk

theorem finrank_top_two (B : Type) [Fintype B] : Module.finrank ℝ (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) = 2 * Fintype.card B := by
  rw [finrank_top, Module.finrank_prod, Module.finrank_finsupp_self, two_mul]

theorem doubled : DOUBLED := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have h := isCombSphere_of_fan (xi_fan B W M cs hM χ ω hω k hk)
  rwa [finrank_top_two] at h

theorem allW : ALLW := by
  intro K _ B W _ _ M _ _ cs hM χ ω hω k hk _
  have h : ∀ j, IsCompleteFan (⊤ : Submodule ℝ ((B j →₀ ℝ) × (B j →₀ ℝ))) (xiRay (χ j) (k j)) (Xi (cs j) (χ j) (ω j) (k j)) := fun j =>
    xi_fan (B j) (W j) (M j) (cs j) (hM j) (χ j) (ω j) (hω j) (k j) (hk j)
  have h1 := joinFan h
  have h2 := isCombSphere_join h
  have e : (Submodule.pi Set.univ fun j => (⊤ : Submodule ℝ ((B j →₀ ℝ) × (B j →₀ ℝ)))) = ⊤ := by
    refine eq_top_iff.2 fun z _ => Submodule.mem_pi.2 fun _ _ => Submodule.mem_top
  rw [e] at h1
  simp only [finrank_top_two] at h2
  rw [← Finset.mul_sum] at h2
  exact ⟨h1, h2⟩

theorem rows : TRACEPL := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk w
  obtain ⟨π, hπ, hR⟩ := L90SPH.unitProof_L90SPH.2.1 B W M cs hM χ ω hω k hk w
  refine ⟨π, hπ, hR, ?_⟩
  have h := isCombSphere_of_fan hR.1.1
  rwa [(F74.finrank_fixSigma cs w).trans (L90SPH.kap_eq cs w).symm] at h

theorem question : Q85PL := by
  intro B W _ _ M _ _ cs hM χ w
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨π, -, ⟨-, ⟨hd, hu, hi, -⟩, -⟩, hS⟩ := rows B W M cs hM χ ω hω k hk w
  have hiso : ∀ b : Bool, SimpIso (induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) b)) (Kfw cs χ (if b then Refl.SR else Refl.S) w) := by
    intro b
    rw [hi b]
    exact Glue.simpIso_symm _ _ ((Glue.simpIso_iff_F11 _ _).2
      (F11.Iso.simpIso_image (F74.RowIso.atomEmb b) (Kfw cs χ (if b then Refl.SR else Refl.S) w) (Kfw_isComplex cs χ (if b then Refl.SR else Refl.S) w)))
  have hswap : SimpIso (Kfw cs (F62.swapChi χ) Refl.SR w) (Kfw cs χ Refl.S w) := by
    have h := HXT5.swap_simpIso cs hM (F62.swapChi χ) w
    rwa [F62.Shared.swapChi_swapChi] at h
  refine ⟨AtomOf (XiVtx B), inferInstance, orbitC (Xi cs χ ω k) π, halfAtoms (orbitC (Xi cs χ ω k) π) true, hS, Finset.filter_subset _ _, hiso true, ?_⟩
  have : verts (orbitC (Xi cs χ ω k) π) \ halfAtoms (orbitC (Xi cs χ ω k) π) true = halfAtoms (orbitC (Xi cs χ ω k) π) false := by
    rw [← hu, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
  rw [this]
  exact Glue.simpIso_trans _ _ _ (hiso false) (Glue.simpIso_symm _ _ hswap)

theorem unitProof_PLSPHW : UNIT_PLSPHW := ⟨fixed, product, doubled, allW, rows, question⟩

end PLSPHW
