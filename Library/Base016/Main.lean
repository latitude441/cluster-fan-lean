/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Glue
public import Library.Base016.RkFacts
public import Library.Base016.CpfApi
public import Library.Base016.OrbitApi
public import Library.Base016.RkModel
public import Library.Base016.RkVertex
public import Library.Base016.RkTable
public import Library.Base016.IsoCM

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section API

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i := by
  exact CpfApi.mem_aPos cs a

theorem gammaC_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∅ ∈ gammaC χ ∧ ∀ s ∈ gammaC χ, ∀ t, t ⊆ s → t ∈ gammaC χ := by
  exact CpfApi.gammaC_isComplex cs χ

/-- one `u` for the
subset. -/
theorem cpf_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsComplex (cpf cs χ) := by
  exact CpfApi.cpf_isComplex cs χ

theorem singleton_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    {v} ∈ cpf cs χ ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = CoxeterSystem.geometricRepresentation cs u (xv χ v.root) := by
  exact CpfApi.singleton_mem_cpf cs χ v

theorem cpf_face_subset_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, s ⊆ verts (cpf cs χ) := by
  intro s hs v hv
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨s, hs, hv⟩, (cpf_isComplex cs χ).2 s hs {v} (Finset.singleton_subset_iff.mpr hv)⟩

/-- the root map `p` is injective on every face. -/
theorem cpf_root_injOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, ∀ v ∈ s, ∀ v' ∈ s, v.root = v'.root → v = v' := by
  exact CpfApi.cpf_root_injOn cs χ

theorem act_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, ∀ u : W, s.image (act cs u) ∈ cpf cs χ := by
  exact CpfApi.act_mem_cpf cs χ

theorem root_Rx_Sx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) :
    (Rx χ v).root = Rphi χ v.root ∧ (Sx χ v).root = Sphi χ v.root ∧
      (SRx χ v).root = Sphi χ (Rphi χ v.root) := by
  exact ⟨rfl, rfl, rfl⟩

end API

section OrbitAPI

variable {V : Type*} [LinearOrder V]

theorem orbitC_isComplex (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) :
    IsComplex (orbitC Y T) := by
  exact OrbitApi.orbitC_isComplex Y T hY

theorem atoms_spec (Y : Finset (Finset V)) (T : V → V) :
    ∀ a ∈ atoms Y T, a ∈ Y ∧ a.Nonempty ∧ a.image T = a := by
  intro a ha
  unfold atoms at ha
  rw [Finset.mem_filter] at ha
  exact ⟨ha.1, ha.2.1, ha.2.2.1⟩

/-- `T` maps
a finite invariant face onto itself, hence bijectively. -/
theorem biUnion_atoms_of_invariant (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) (s : Finset V)
    (hs : s ∈ Y) (hT : s.image T = s) :
    ((atoms Y T).filter fun a => a ⊆ s).biUnion id = s := by
  exact OrbitApi.biUnion_atoms_of_invariant Y T hY s hs hT

/-- for a complex `Y`, the union map is a bijection from the faces of `O_T(Y)` onto
the `T`-invariant faces of `Y`. -/
theorem orbitC_faces (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) :
    (orbitC Y T).image (fun A => A.biUnion AtomOf.val) = Y.filter (fun s => s.image T = s) ∧
      Set.InjOn (fun A : Finset (AtomOf V) => A.biUnion AtomOf.val) ↑(orbitC Y T) := by
  exact OrbitApi.orbitC_faces Y T hY

theorem verts_orbitC (Y : Finset (Finset V)) (T : V → V) :
    verts (orbitC Y T) = (atoms Y T).map (AtomOf.emb V) := by
  exact OrbitApi.verts_orbitC Y T

end OrbitAPI

section API2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem Kfw_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (w : W) : IsComplex (Kfw cs χ F w) := by
  exact orbitC_isComplex (cpf cs χ) (Tmap χ F w) (cpf_isComplex cs χ)

end API2

/-- "Homology and IsCM do not depend on
the order ... an API theorem states it for the choice made". -/
theorem isCM_iff_of_linearOrder {V : Type} (o₁ o₂ : LinearOrder V) (Δ : Finset (Finset V)) :
    @IsCM V o₁ Δ ↔ @IsCM V o₂ Δ := by
  exact IsoCM.isCM_iff_of_linearOrder o₁ o₂ Δ

section RK1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `CPF(W)` has exactly the 4 vertices `(α, ±α/2)`, `(-α, ±α/2)` and dimension `0` (4 points). -/
theorem rankOne_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : Fintype.card B = 1) (i : B) :
    verts (cpf cs χ) =
        {CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i),
          CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i)),
          CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i),
          CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))} ∧
      (verts (cpf cs χ)).card = 4 ∧ dim (cpf cs χ) = 0 := by
  exact RkTable.cpf_verts cs χ i (RkModel.rkBase cs χ hB i) (RkModel.rkCpf cs χ hB i)

/-- `K(S, w) = {∅}`; `SR` is the
fibre-preserving one: -/
theorem rankOne_Kfw_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : Fintype.card B = 1) (i : B) (hi : χ.colour i = true) (w : W) :
    Kfw cs χ Refl.S w = {∅} ∧ (verts (Kfw cs χ Refl.SR w)).card = 2 ∧ dim (Kfw cs χ Refl.SR w) = 0 := by
  have hb := RkModel.rkBase cs χ hB i
  exact RkTable.kfw_black cs χ i hb (RkModel.rkCpf cs χ hB i) (RkVertex.rkMaps cs χ i hb) hi w

/-- `K(SR, w) = {∅}`; -/
theorem rankOne_Kfw_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : Fintype.card B = 1) (i : B) (hi : χ.colour i = false) (w : W) :
    Kfw cs χ Refl.SR w = {∅} ∧ (verts (Kfw cs χ Refl.S w)).card = 2 ∧ dim (Kfw cs χ Refl.S w) = 0 := by
  have hb := RkModel.rkBase cs χ hB i
  exact RkTable.kfw_white cs χ i hb (RkModel.rkCpf cs χ hB i) (RkVertex.rkMaps cs χ i hb) hi w

/-- for `|B| = 1`, every
bicolouring, `F` and `w`, `K(F, w)` is Cohen-Macaulay over `ℤ` (`{∅}` and finitely many points are CM). -/
theorem mainTheorem_rankOne [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : Fintype.card B = 1) (F : Refl) (w : W) : IsCM (Kfw cs χ F w) := by
  obtain ⟨i⟩ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  refine IsoCM.isCM_of_dim_le_zero _ (Kfw_isComplex cs χ F w) ?_
  cases hc : χ.colour i
  · obtain ⟨h1, -, h3⟩ := rankOne_Kfw_white cs χ hB i hc w
    cases F
    · exact h3.le
    · rw [h1, Glue.dim_singleton_empty]
      norm_num
  · obtain ⟨h1, -, h3⟩ := rankOne_Kfw_black cs χ hB i hc w
    cases F
    · rw [h1, Glue.dim_singleton_empty]
      norm_num
    · exact h3.le

end RK1

section RED

/-- if the family satisfies
* `hJ :
* `hV : under CM of every member of smaller rank, lower
  vanishing of every join-irreducible member; every target `K(F, w)` (every finite irreducible `W`,
  every bicolouring, `F ∈ {S, SR}`, every `w`) is simplicially isomorphic to a member,
then `MainTheorem` holds.
Status: -/
theorem mainTheorem_of_family {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, Fintype (V i)]
    (X : ∀ i, Finset (Finset (V i))) (r : I → ℕ) (hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r)
    (hV : VLess V X r)
    (hT : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ∃ i, SimpIso (Kfw cs χ F w) (X i)) :
    MainTheorem := by
  unfold MainTheorem
  intro B W _ _ M _ _ cs hirr χ F w
  obtain ⟨i, hi⟩ := hT B W M cs hirr χ F w
  exact (Glue.simpIso_isCM _ _ hi).2 (Glue.isCM_of_rankInduction V X r hX hJ hV i)

/-- -/
theorem vLess_of_mainTheorem (hM : MainTheorem) {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)]
    [∀ i, Fintype (V i)] (X : ∀ i, Finset (Finset (V i))) (r : I → ℕ)
    (hT : ∀ i, ∃ (B W : Type) (_ : Fintype B) (M : CoxeterMatrix B) (_ : Group W) (_ : Finite W)
      (cs : CoxeterSystem M W) (_ : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W),
        SimpIso (X i) (Kfw cs χ F w)) :
    VLess V X r := by
  unfold MainTheorem at hM
  apply Glue.vLess_of_isCM V X r
  intro i
  obtain ⟨B, W, hBf, M, hW, hWf, cs, hirr, χ, F, w, hiso⟩ := hT i
  exact (Glue.simpIso_isCM _ _ hiso).2 (@hM B W hBf (Classical.decEq B) M hW hWf cs hirr χ F w)

end RED

end F16
