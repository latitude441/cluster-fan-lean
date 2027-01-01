/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Reflhbase
public import Library.Steps.Reflx
public import Library.Steps.Fangapa
public import Library.Steps.Fcjoine
public import Library.Steps.Flevm
public import Library.Steps.Rem8

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # The fixed complexes of the reflections are homotopy Cohen-Macaulay -/

namespace REFLH

open F1 F16 F74 F18 ROTCM SGX
open REFLX (IsIsoOn)
open FANGAPA (IsActZ)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- **Isometries that normalise `W`, the strong form.** This is the statement `FANGAPA.T68` with one change: in part (4) the clause "pure of dimension `n_ν - 1` and Cohen-Macaulay over `ℤ`" is `HCMW _ n_ν`:
pure of dimension `n_ν - 1`, Cohen-Macaulay over `ℤ`, homotopy Cohen-Macaulay, and the link of each face `A` is homotopy equivalent to a wedge of `|χ~(lk A)|` spheres of dimension `n_ν - |A| - 1`.

Source. Theorem 7.8 of "Cluster parking functions and the doubled cluster fan", in the present form of the text.

Hand proof. Parts (1)-(3), and purity, dimension and the Cohen-Macaulay property over `ℤ` in part (4), are that theorem. By part (2) the orbit complex `Σ_T` is the complex of a complete simplicial fan in `U`, and
`dim U = n_1 + n_2`. The vertices of `Σ_T` are the disjoint union of the orbits in the first copy and the orbits in the second copy, and the subcomplex induced on the copy `ν` is isomorphic to `Orb_{T_ν}(CPF(W))`, which has
the dimension `n_ν - 1`. So each face of the induced subcomplex has at most `n_ν` vertices. The lemma on balanced fans (Lemma 7.6 of the fan paper, `FCJOINE.BALANCED`) says that this subcomplex is homotopy Cohen-Macaulay.
This property passes through an isomorphism, because an isomorphism gives homeomorphic links. In a pure homotopy Cohen-Macaulay complex the link of a face `A` has dimension `n_ν - |A| - 1` and is highly connected, so by the
theorems of Hurewicz and Whitehead it is a wedge of spheres of this dimension, and the reduced Euler number counts them.

Fidelity. All parts of the printed theorem are here. Part (4) has the words "homotopy Cohen-Macaulay" in addition to "Cohen-Macaulay over `ℤ`", and the wedge statement for all links. The other clauses are word for word
those of the statement. -/
def T68H : Prop :=
  ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k →
    ∀ g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ), (∀ x y, F16.CoxeterMatrix.geometricForm Q.M (g x) (g y) = F16.CoxeterMatrix.geometricForm Q.M x y) →
    (∀ w : Q.G, ∃ w' : Q.G, ∀ y, g (F16.CoxeterSystem.geometricRepresentation Q.cs w y) = F16.CoxeterSystem.geometricRepresentation Q.cs w' (g y)) →
      (∃! e, Typ Q g e) ∧ ∀ e, Typ Q g e → ∀ j : ℤ, j % 2 = e.toNat →
        let L := cL g (Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2))
        let U := LinearMap.ker (L - 1)
        (∃ τ, IsActZ Q k g j τ) ∧ ∀ τ, IsActZ Q k g j τ →
          (∀ b, IsIsoOn (cpf Q.cs Q.chi) (cpf Q.cs Q.chi) (τ b)) ∧
          ((∀ c ∈ Xi Q.cs Q.chi ω k, (L '' coneOf (xiRay Q.chi k) c = coneOf (xiRay Q.chi k) c ↔ c.image (FANIND.lift2 τ) = c)) ∧
            IsCompleteFan U (orbitSum (xiRay Q.chi k)) (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)) ∧
            (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)).image (fun S => S.biUnion AtomOf.val) = (Xi Q.cs Q.chi ω k).filter (fun c => c.image (FANIND.lift2 τ) = c) ∧
            Module.finrank ℝ U = Module.finrank ℝ (LinearMap.ker ((g : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) ∘ₗ (g : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) - 1))) ∧
          ∃ n₁ n₂ : ℕ, (∀ F ∈ facets (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)), cntc false F = n₁ ∧ cntc true F = n₂) ∧
            HCMW (orbitC (cpf Q.cs Q.chi) (τ false)) n₁ ∧ HCMW (orbitC (cpf Q.cs Q.chi) (τ true)) n₂ ∧
            n₁ + n₂ = Module.finrank ℝ U

/-- **Every element of the dihedral group, the strong form.** `Q` is any finite irreducible coloured Coxeter system, `F` is any composite of the maps `R` and `S_1` of the vertices of `CPF(W)` (these composites are the elements of
the group `⟨R, S_1⟩`), and `w ∈ W`. The orbit complex `K(F, w)` of `F ∘ w` is pure, Cohen-Macaulay over `ℤ` and homotopy Cohen-Macaulay, and the link of each of its faces is homotopy equivalent to a wedge of spheres of the
dimension of the link. The union of the atoms is a bijection from its faces onto the faces `τ` of `CPF(W)` with `(F ∘ w)(τ) = τ`, and it keeps and reflects the inclusion.

Source. The first claim of the Main Theorem, and Corollaries 7.10 (first sentence) and 8.2, of "Cluster parking functions and the doubled cluster fan", in the present form of the text.

Hand proof. On the vertices `F` is `R^n` or `S_1 R^n` with `n ≥ 0`. For `R^n` the two halves of the fixed fan are both the orbit complex, and the lemma on the halves of a fan says that it is homotopy Cohen-Macaulay; this is the
theorem on the rotations. For `S_1 R^n` the conjugation with a power of `R` carries the orbit complex to the one of `S_1 ∘ w` or of `S_2 ∘ w`. These two are shellable by a theorem of the library, shellability passes
through an isomorphism, and the realization of each link of a shellable complex is highly connected (`REM8.shellable_hcm`). The links are wedges of spheres by the theorems of Hurewicz and Whitehead. The last clause is that of the
statement `FANDIH.UNIT_FANDIH`.

Fidelity. The statement is `FANDIH.UNIT_FANDIH` with "pure and Cohen-Macaulay over `ℤ`" replaced by `HCMW`, whose number `n` is here the dimension plus 1. The formal route for the reflections uses shellability; the route through
the balanced fan is in `T68H`. -/
def DIHH : Prop :=
  ∀ (Q : CoxFactor), ∀ F ∈ Submonoid.closure ({(Rx Q.chi : Function.End (CPFVtx Q.B)), Sx Q.chi} : Set (Function.End (CPFVtx Q.B))), ∀ w : Q.G,
    HCMW (orbitC (cpf Q.cs Q.chi) fun v => F (act Q.cs w v)) (dim (orbitC (cpf Q.cs Q.chi) fun v => F (act Q.cs w v)) + 1) ∧
      (orbitC (cpf Q.cs Q.chi) fun v => F (act Q.cs w v)).image (fun A => A.biUnion AtomOf.val) = (cpf Q.cs Q.chi).filter (fun τ => τ.image (fun v => F (act Q.cs w v)) = τ) ∧
      ∀ A ∈ orbitC (cpf Q.cs Q.chi) fun v => F (act Q.cs w v), ∀ A' ∈ orbitC (cpf Q.cs Q.chi) fun v => F (act Q.cs w v),
        (A ⊆ A' ↔ A.biUnion AtomOf.val ⊆ A'.biUnion AtomOf.val)

/-- **The two reflections, the strong form.** For `w ∈ W` there are `n_1`, `n_2` with `n_1 + n_2 = dim ker(w² - 1)` such that the orbit complex of `S_ν ∘ w` on `CPF(W)` is pure of dimension `n_ν - 1`, Cohen-Macaulay over `ℤ` and
homotopy Cohen-Macaulay, with all links wedges of spheres of the dimension of the link.

Source. The last sentence of Theorem C and Corollary 7.10 of "Cluster parking functions and the doubled cluster fan", in the present form of the text.

Hand proof. Apply `T68H` to the isometry `g = w` and the exponent `j = 0`. The map `z ↦ w conj(z)` acts on the first copy of `CPF(W)` as `S_1 ∘ w` and on the second copy as `S_2 ∘ w`, and `dim U = dim ker(w² - 1)`.

Fidelity. `Tmap Q.chi Refl.S w` is `S_1 ∘ w` and `Tmap Q.chi Refl.SR w` is `S_2 ∘ w`, as in the formal statement of Theorem 7.3 of the fan paper. The sum of the two dimensions is `dim ker(w² - 1) - 2`, as printed. -/
def THMCH : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∃ n₁ n₂ : ℕ,
    HCMW (orbitC (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w)) n₁ ∧ HCMW (orbitC (cpf Q.cs Q.chi) (Tmap Q.chi Refl.SR w)) n₂ ∧
      n₁ + n₂ = Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w ^ 2 - 1))

/-! ### Proofs -/

/-- the two parts of a balanced fan, carried to other vertex sets -/
theorem halves_hcm {U ι V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder V] {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Ψ : Finset (Finset ι)}
    (h : IsCompleteFan E ρ Ψ) (A : Bool → Finset ι) (hdis : Disjoint (A false) (A true)) (hcov : verts Ψ = A false ∪ A true) (K : Bool → Finset (Finset V)) (hK : ∀ b, IsComplex (K b))
    (hi : ∀ b, F16.SimpIso (induced Ψ (A b)) (K b)) (n : Bool → ℤ) (hd : ∀ b, dim (K b) = n b - 1) (hn : n false + n true ≤ Module.finrank ℝ E) (b : Bool) : REM8.IsHCM (K b) := by
  have hc : ∀ b, IsComplex (induced Ψ (A b)) := fun b => ROTHTY.induced_cx h.1 _
  have h1 := (FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U ι E ρ Ψ h A n hdis hcov hn (fun b s hs => by
    have h2 := Finset.le_sup (f := Finset.card) hs
    have e := (FUSSLINK.iso_dim (hc b) (hK b) (hi b)).trans (hd b)
    unfold dim at e; omega)).2 b
  exact hcm_iso (F16.Glue.simpIso_symm _ _ (hi b)) h1.2.2 (hK b)

theorem t68h : T68H := by
  classical
  intro Q ω hω k hk g hiso hnor
  obtain ⟨h1, h2⟩ := FANGAPA.unitProof_FANGAPA.2.1 Q ω hω k hk g hiso hnor
  refine ⟨h1, fun e he j hj => ?_⟩
  obtain ⟨h3, h4⟩ := h2 e he j hj
  refine ⟨h3, fun τ hτ => ?_⟩
  obtain ⟨a, b, n₁, n₂, c1, ⟨p1, d1, m1⟩, ⟨p2, d2, m2⟩, c4⟩ := h4 τ hτ
  have hX := halves Q hω hk
  have hF0 := (fan Q hω hk).1
  have hcxP := F16.cpf_isComplex Q.cs Q.chi
  have e1 : (FANIND.lift2 '' {τ} : Set (XiVtx Q.B → XiVtx Q.B)) = {FANIND.lift2 τ} := Set.image_singleton
  have e2 : ∀ b, FANIND.pr {τ} b = {τ b} := fun b => Set.image_singleton
  have hhalf : ∀ b, induced (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)) (halfAtoms (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)) b) =
      (orbitC (cpf Q.cs Q.chi) (τ b)).image (Finset.map (F74.RowIso.atomEmb b)) := fun b => by
    have := FANIND.half_eq (𝒯 := {τ}) hF0 hX b
    rwa [e1, e2, orbitS_singleton, orbitS_singleton] at this
  have hcov := FANIND.hf2_cover (𝒯 := {τ}) hF0 hX
  have hdis := FANIND.hf2_disj (𝒯 := {τ}) hF0 hX
  rw [e1, orbitS_singleton] at hcov hdis
  have hO : ∀ b, IsComplex (orbitC (cpf Q.cs Q.chi) (τ b)) := fun b => F16.orbitC_isComplex _ _ hcxP
  have key := halves_hcm b.2.1 (halfAtoms (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 τ))) hdis hcov.symm (fun b => orbitC (cpf Q.cs Q.chi) (τ b)) hO
    (fun b => by rw [hhalf b]; exact F11.Iso.simpIso_symm _ _ (F11.Iso.simpIso_image _ _ (hO b))) (fun b => if b then (n₂ : ℤ) else n₁)
    (fun b => by cases b <;> simp [d1, d2]) (by simp only [Bool.false_eq_true, if_false, if_true]; exact_mod_cast c4.le)
  exact ⟨a, b, n₁, n₂, c1, hcmw_of p1 m1 (key false) d1, hcmw_of p2 m2 (key true) d2, c4⟩

/-- the reflection rows: shellable, so homotopy Cohen-Macaulay -/
theorem refl_hcm (Q : CoxFactor) (n : ℕ) (w : Q.G) : REM8.IsHCM (orbitC (cpf Q.cs Q.chi) fun v => Sx Q.chi ((Rx Q.chi)^[n] (act Q.cs w v))) := by
  have hY := F16.cpf_isComplex Q.cs Q.chi
  have hT₁ : ∀ v ∈ verts (cpf Q.cs Q.chi), Sx Q.chi ((Rx Q.chi)^[n] (act Q.cs w v)) ∈ verts (cpf Q.cs Q.chi) := fun v hv =>
    F56.Base.fx_mem_verts Q Refl.S (F56.Base.iterate_rx_mem_verts Q n (F56.Base.act_mem_verts Q w hv))
  have hc : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[n / 2] (Sx Q.chi ((Rx Q.chi)^[n] (act Q.cs w v))) =
      Tmap Q.chi (if n % 2 = 0 then Refl.S else Refl.SR) w ((Rx Q.chi)^[n / 2] v) := by
    intro v hv
    rw [FANDIH.conj_vert Q n (F56.Base.act_mem_verts Q w hv)]
    show Fx Q.chi _ ((Rx Q.chi)^[n / 2] (act Q.cs w v)) = Fx Q.chi _ (act Q.cs w ((Rx Q.chi)^[n / 2] v))
    rw [F56.Rot.iterate_rx_act Q w (n / 2) hv]
  have iso := (F56.orbit_conj (cpf Q.cs Q.chi) hY ((Rx Q.chi)^[n / 2]) (fun v => Sx Q.chi ((Rx Q.chi)^[n] (act Q.cs w v)))
    (Tmap Q.chi (if n % 2 = 0 then Refl.S else Refl.SR) w) (F56.Rot.iterate_rx_isSimpAut Q (n / 2)) hT₁ hc).2
  have hK : SHL.Shellable (Kfw Q.cs Q.chi (if n % 2 = 0 then Refl.S else Refl.SR) w) := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi _ w
  exact REM8.shellable_hcm _ (SHCM.unitProof_SHCM.{0, 0}.2.2 _ _ _ _ (F16.orbitC_isComplex _ _ hY) (F11.simpIso_symm _ _ iso) hK)

theorem dihh : DIHH := by
  intro Q F hF w
  obtain ⟨h1, h2, h3, h4⟩ := FANDIH.unitProof_FANDIH Q F hF w
  refine ⟨hcmw_of h1 h2 ?_ (by ring), h3, h4⟩
  have hv : ∀ s ∈ cpf Q.cs Q.chi, ∀ v ∈ s, act Q.cs w v ∈ verts (cpf Q.cs Q.chi) := fun s hs v hv =>
    F44.Vert.act_mem_verts Q.cs Q.chi w (cpf_face_subset_verts Q.cs Q.chi s hs hv)
  obtain ⟨n, h | h⟩ := FANDIH.normal Q hF
  · rw [FANDIH.orbit_congr (T' := ROTCM.rowT Q.chi (n, w)) fun s hs v hv' => h _ (hv s hs v hv')]
    have := (ROTHTY.lw_rows Q {(n, w)}).2
    rwa [Set.image_singleton, orbitS_singleton] at this
  · rw [FANDIH.orbit_congr (T' := fun v => Sx Q.chi ((Rx Q.chi)^[n] (act Q.cs w v))) fun s hs v hv' => h _ (hv s hs v hv')]
    exact refl_hcm Q n w

theorem thmch : THMCH := by
  intro Q w
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  let g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ) := LinearEquiv.ofInjectiveEndo (F16.CoxeterSystem.geometricRepresentation Q.cs w) (rho_inj Q.cs w)
  have hg : ∀ y, g y = F16.CoxeterSystem.geometricRepresentation Q.cs w y := fun _ => rfl
  have hTyp : Typ Q g false := ⟨w, 1, fun _ _ => rfl, fun i => by simp, fun i => rfl⟩
  have hiso : ∀ x y, F16.CoxeterMatrix.geometricForm Q.M (g x) (g y) = F16.CoxeterMatrix.geometricForm Q.M x y := fun x y => F16.Glue.geometricForm_geometricRepresentation Q.cs w x y
  have hnor : ∀ u : Q.G, ∃ u' : Q.G, ∀ y, g (F16.CoxeterSystem.geometricRepresentation Q.cs u y) = F16.CoxeterSystem.geometricRepresentation Q.cs u' (g y) := fun u =>
    ⟨w * u * w⁻¹, fun y => by rw [hg, hg, ← rmul, ← rmul, inv_mul_cancel_right]⟩
  have hact : IsActZ Q k g 0 (FANIND.cop Q.chi (0, true, w)) := fun b v hv => by
    have h1 := sing_Xi Q hω hk (b := b) hv
    have h2 := FANIND.vmap_mem Q hω k hk (0, true, w) h1
    rw [Finset.image_singleton] at h2
    refine ⟨F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k h2 (Finset.mem_singleton_self _), ?_⟩
    refine Eq.trans ?_ (FANIND.vmap_ray Q hω k hk (0, true, w) h1 (Finset.mem_singleton_self _)).symm
    have h3 : Real.pi * ((0 : ℤ) : ℝ) / ((Q.chi.order : ℝ) + 2) = 2 * Real.pi * ((0 : ℕ) : ℝ) / ((Q.chi.order : ℝ) + 2) := by push_cast; ring
    rw [h3]; rfl
  obtain ⟨-, ⟨-, -, -, hd⟩, n₁, n₂, -, a, b, c⟩ := ((t68h Q ω hω k hk g hiso hnor).2 false hTyp 0 (by simp)).2 _ hact
  refine ⟨n₁, n₂, a, b, ?_⟩
  rw [c, hd, pow_two]; rfl

end REFLH

/-! ### Even Fuss level -/
namespace REFLH

open F1 F16 FUSS P1OF R3EVEN FUSSRAY VIII11M A3EASY FLEVM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- **Even Fuss level, the strong form.** Let `m ≥ 2` be even. (1) Let `Y` be a flat and `w ∈ W` with `w Y = Y`. The orbit complexes `K₁` of `S₁ ∘ w` and `K₂` of `S₂ ∘ w` on `CPF^(m)(W)_Y` are pure, Cohen-Macaulay over `ℤ` and
homotopy Cohen-Macaulay, with `dim K₁ = dim (Y ∩ ker (w - 1)) - 1` and `dim K₂ = dim (Y ∩ ker (w + 1)) - 1`, and all links are wedges of spheres of the dimension of the link. (2) For `Y = V` the same holds for the orbit complex
of `R^n S₁ ∘ w` for every `n ≥ 0` and `w ∈ W`, that is, for every reflection of `⟨R, S₁⟩`.

Source. Corollary 8.3(3) of "Cluster parking functions and the doubled cluster fan" and the text after it, in the present form of the text.

Hand proof. The statement `FLEVM.COR3` gives purity, the Cohen-Macaulay property, the dimensions, and that the complexes are shellable. A shellable complex is homotopy Cohen-Macaulay (`REM8.shellable_hcm`): the link of a
face of a shellable complex is shellable, and a shellable complex of dimension `d` is `(d-1)`-connected. The links are wedges of spheres by the theorems of Hurewicz and Whitehead. For (2) the theorem on the other
reflections for even `m` (`A3EASY`) says that these orbit complexes are pure and shellable.

Fidelity. (1) is `FLEVM.COR3` with `HCMW`. The print derives the property from Lemma 7.6 of the fan paper; the formal route uses the shelling. In (2) the exponents are natural numbers; `R` has finite order, so nothing is lost. -/
def EVENH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Even m →
    ∀ st : B → B, IsStar χ st →
      (∀ A : Set (B →₀ ℝ), A ⊆ roots cs → ∀ w : W, (flat M A).map (F16.CoxeterSystem.geometricRepresentation cs w) = flat M A →
        ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPFY χ st m (flat M A) K →
          HCMW (orbitC K fun v => S1 (Wa cs w v)) (Module.finrank ℝ ↥(flat M A ⊓ fixP cs w)) ∧ HCMW (orbitC K fun v => S2 χ st (Wa cs w v)) (Module.finrank ℝ ↥(flat M A ⊓ fixN cs w))) ∧
      ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPF χ st m K → ∀ (n : ℕ) (w : W),
        HCMW (orbitC K fun v => (Rm χ st)^[n] (S1 (Wa cs w v))) (dim (orbitC K fun v => (Rm χ st)^[n] (S1 (Wa cs w v))) + 1)

theorem evenh : EVENH := by
  intro B W _ _ M _ _ cs hM χ m hm he st hst
  refine ⟨fun A hA w hw _ K hK => ?_, fun K hK n w => ?_⟩
  · obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := FLEVM.unitProof_FLEVM.2.1 B W M cs hM χ m hm he st hst A hA w hw K hK
    exact ⟨hcmw_of a1 a2 (REM8.shellable_hcm _ a4) a3, hcmw_of b1 b2 (REM8.shellable_hcm _ b4) b3⟩
  · have h2 := (A3EASY.unitProof_A3EASY.2.2.2.1 B W M cs hM χ m hm he st hst).2 K hK n w
    have h3 : ∀ {d : ℕ} {O : Finset (Finset (AtomOf (Vt B)))}, PSD O d → HCMW O (dim O + 1) := fun h =>
      hcmw_of h.1 (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ h.2.1) (REM8.shellable_hcm _ h.2.1) (by ring)
    rcases Nat.even_or_odd n with hp | hp
    · exact h3 (h2.1 hp)
    · exact h3 (h2.2 hp)

end REFLH
