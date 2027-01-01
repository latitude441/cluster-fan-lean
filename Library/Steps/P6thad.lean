/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C56l43
public import Library.Steps.P6lkgen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6THAD

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `det (l_(f j))_j` in the coordinates of the simple roots, for a listing `f` of labels by the nodes. -/
noncomputable def listDet [DecidableEq B] (χ : Bicolouring cs) (f : B → B →₀ ℝ) : ℝ :=
  (Matrix.of fun i j : B => P6V.lpt χ (f j) i).det

/-- `e` numbers the nodes. -/
noncomputable def listing (e : B ≃ Fin (Fintype.card B)) (C : Finset (B →₀ ℝ)) (hC : C.card = Fintype.card B) :
    B → B →₀ ℝ := fun j => C.orderEmbOfFin hC (e j)

/-- The printed orientation of the cluster sphere: `o C` is the sign of `det (l_a)_(a ∈ C)`, the labels of `C` listed in
increasing order. This is the coefficient of the oriented cluster on the oriented basis simplex of the ordered chain
complex. -/
def IsDetOrientation [DecidableEq B] (χ : Bicolouring cs) (e : B ≃ Fin (Fintype.card B)) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  ∀ C ∈ P6V.clusters χ, ∀ hC : C.card = Fintype.card B, o C = (SignType.sign (listDet χ (listing e C hC)) : ℤ)

/-- The orientation is that of the simplex and does not depend on the listing: for a permutation `π` of the listing,
the determinant is not `0` and its sign is `sign π * o C`. -/
def ListingFree [DecidableEq B] (χ : Bicolouring cs) (e : B ≃ Fin (Fintype.card B)) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  ∀ C ∈ P6V.clusters χ, ∀ (hC : C.card = Fintype.card B) (π : Equiv.Perm B),
    listDet χ (listing e C hC ∘ π) ≠ 0 ∧
      (SignType.sign (listDet χ (listing e C hC ∘ π)) : ℤ) = (Equiv.Perm.sign π : ℤ) * o C

/-- Lemma 4.3 (1): each link chain `LK(D, z)` is a cycle. -/
def LinkCycles (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  ∀ D ∈ P6V.clusters χ, ∀ z : W,
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) (P6LKGEN.linkChain χ o D z) = 0

/-- Lemma 4.3 (2), (3) and Theorem A. The assignment `e*_(D,z) ↦ LK(D, z)` induces an isomorphism of abelian groups
`Φ : H^(n-1)(X; ℤ) → H_(n-1)(X; ℤ)`; every `u ∈ W`, `u S` and `u SR` permutes the top faces and acts on both groups (on
cochains by `g · φ = φ ∘ g⁻¹`); `u Φ = Φ u` and `(u S) Φ = (-1)^n Φ (u SR)`. -/
def LinkMapIso (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  ∃ Φ : F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ]
      F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1),
    (∀ φ : LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)),
      ∃ z : LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)),
        (∀ t : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          z.1 t = P6THAW.Phi χ o (P6QPHI.val χ ((Fintype.card B : ℤ) - 1) φ.1) t.1) ∧
        Φ (Submodule.Quotient.mk φ) = Submodule.Quotient.mk z) ∧
    (∀ u : W,
      Set.BijOn (Finset.image (act cs u)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
          ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) ∧
      ∃ Uc Uh, P6QPHI.ActsC χ ((Fintype.card B : ℤ) - 1) (act cs u) Uc ∧
        P6QPHI.ActsH χ ((Fintype.card B : ℤ) - 1) (act cs u) Uh ∧ ∀ x, Uh (Φ x) = Φ (Uc x)) ∧
    (∀ u : W,
      (Set.BijOn (Finset.image (act cs u ∘ Fx χ F16.Refl.SR)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
            ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) ∧
          Set.BijOn (Finset.image (act cs u ∘ Fx χ F16.Refl.S)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
            ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))) ∧
      ∃ Ac Bh, P6QPHI.ActsC χ ((Fintype.card B : ℤ) - 1) (act cs u ∘ Fx χ F16.Refl.SR) Ac ∧
        P6QPHI.ActsH χ ((Fintype.card B : ℤ) - 1) (act cs u ∘ Fx χ F16.Refl.S) Bh ∧
        ∀ x, Bh (Φ x) = (-1 : ℤ) ^ Fintype.card B • Φ (Ac x))

end Defs

/-- For every finite irreducible Coxeter system of rank `n ≥ 2` (crystallographic or not) and either colouring:
the partner elements exist and are unique; the orientation of the clusters by the sign of `det (l_a)` exists, does not depend
on the listing of the labels, is coherent (a top cycle of the cluster complex with the values `1` and `-1`); and for this
orientation the link chains are cycles and the link map induces an isomorphism `Φ : H^(n-1)(X; ℤ) → H_(n-1)(X; ℤ)` with
`u Φ = Φ u` and `u S Φ = (-1)^n Φ u SR`. -/
def UNIT_P6THAD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (e : B ≃ Fin (Fintype.card B)),
      (∀ C ∈ P6V.clusters χ, ∀ D ∈ P6V.clusters χ, ∃! ρ : W, P6V.Partner χ C D ρ) ∧
      (∃ o, IsDetOrientation χ e o) ∧
      ∀ o, IsDetOrientation χ e o →
        P6V.IsTopCycle χ o ∧ (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) ∧ ListingFree χ e o ∧
        LinkCycles χ o ∧ LinkMapIso χ o

end P6THAD

namespace HXP6THADAux

open F1 F16 P6V Classical P6QPHI HXP6QPHIAux P6THAD
open private coefficient coefficient_cycle coefficient_unit tupleDet from Library.Steps.P6ori

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem link_iso (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B)
    (o : Finset (B →₀ ℝ) → ℤ) (ho : P6V.IsTopCycle χ o) (hpm : ∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) :
    LinkMapIso χ o := by
  unfold LinkMapIso
  obtain ⟨hcyc, hker, honto, hequiv⟩ :=
    ((P6LKGEN.unitProof_P6LKGEN B W M cs hirr hn χ).2.2.2 o ho hpm).2.2
  have h3b := fun (u : W) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ' (s.image (act cs u)) = P6L43B.vsign (act cs u) s * φ s) =>
    P6DIHLINK.phi_act hirr o u φ φ' hφ
  have e2 : (Fintype.card B : ℤ) - 2 = (Fintype.card B : ℤ) - 1 - 1 := by ring
  rw [e2] at hcyc honto
  have hL : ∀ φ, L χ o φ ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) :=
    fun φ => hcyc _
  -- the kernel of the link map is the coboundaries
  have hkerL : ∀ φ, L χ o φ = 0 ↔ φ ∈ LinearMap.range
      (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1) ((Fintype.card B : ℤ) - 1)) := by
    intro φ
    have h0 : L χ o φ = 0 ↔ ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        P6THAW.Phi χ o (val χ ((Fintype.card B : ℤ) - 1) φ) s = 0 :=
      ⟨fun h s hs => congrFun h ⟨s, hs⟩, fun h => funext fun t => h t.1 t.2⟩
    rw [h0, hker]
    constructor
    · rintro ⟨ψ, hψ⟩
      obtain ⟨ψ', hψ'⟩ := exists_cochain (χ := χ) ((Fintype.card B : ℤ) - 1 - 1) ψ
      refine ⟨ψ', cochain_ext _ _ _ fun s hs => ?_⟩
      rw [cobd_val ψ' hs, hψ s hs]
      unfold P6THAW.cob
      exact Finset.sum_congr rfl fun v hv => by rw [hψ' _ (lower_face hs hv)]
    · rintro ⟨ψ', rfl⟩
      exact ⟨val χ ((Fintype.card B : ℤ) - 1 - 1) ψ', fun s hs => cobd_val ψ' hs⟩
  -- the isomorphism
  have noB : LinearMap.range (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1) ((Fintype.card B : ℤ) - 1)) = ⊥ := by
    have : IsEmpty (F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1)) :=
      ⟨fun t => Finset.notMem_empty t.1 (no_higher (cs := cs) (χ := χ) ▸ t.2)⟩
    refine LinearMap.range_eq_bot.mpr (LinearMap.ext fun c => ?_)
    have : c = 0 := Subsingleton.elim _ _
    rw [this, map_zero, LinearMap.zero_apply]
  have allZ : ∀ φ : F1.Cochains (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ ∈ LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) := by
    intro φ
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun c => ?_)
    have h : F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1) ((Fintype.card B : ℤ) - 1) c = 0 := by
      have hm := LinearMap.mem_range_self
        (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1) ((Fintype.card B : ℤ) - 1)) c
      rw [noB] at hm
      exact (Submodule.mem_bot ℤ).mp hm
    change φ (F1.bd (cpf cs χ) _ _ c) = 0
    rw [h, map_zero]
  let f : LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) →ₗ[ℤ]
      F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
    (Submodule.mkQ _).comp (((L χ o).comp (Submodule.subtype _)).codRestrict _ fun φ => hL φ.1)
  have hf0 : ∀ φ, f φ = 0 ↔ L χ o φ.1 = 0 := by
    intro φ
    change Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, noB, Submodule.mem_bot]
    rfl
  have hfk : LinearMap.ker f = (LinearMap.range
      (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1) ((Fintype.card B : ℤ) - 1))).comap
      (LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1))).subtype := by
    ext φ
    rw [LinearMap.mem_ker, hf0, hkerL]
    rfl
  have honL : ∀ c ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)),
      ∃ φ, L χ o φ = c := by
    intro c hc
    let c' : Finset (CPFVtx B) → ℤ := fun s =>
      if h : s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) then c ⟨s, h⟩ else 0
    have hc' : (fun s : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => c' s.1) = c :=
      funext fun s => dif_pos s.2
    obtain ⟨φ0, hφ0⟩ := honto c' (by rw [hc']; exact hc)
    obtain ⟨φ, hφ⟩ := exists_cochain (χ := χ) ((Fintype.card B : ℤ) - 1) φ0
    refine ⟨φ, funext fun t => ?_⟩
    change P6THAW.Phi χ o (val χ _ φ) t.1 = c t
    rw [Phi_congr o _ φ0 hφ, ← hφ0 t.1 t.2]
    exact dif_pos t.2
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨φ, hφ⟩ := honL z.1 z.2
    refine ⟨⟨φ, allZ φ⟩, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
    exact congrArg _ (Subtype.ext hφ)
  let Φ : F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ]
      F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
    (Submodule.quotEquivOfEq _ _ hfk.symm).trans (f.quotKerEquivOfSurjective hfs)
  have hΦ : ∀ φ, Φ (Submodule.Quotient.mk φ) = f φ := fun φ => rfl
  -- the actions: every pair of vertex maps under which the link map is equivariant up to a sign
  have acts : ∀ (g1 g2 : CPFVtx B → CPFVtx B) (hg1 : Good χ g1) (hg2 : Good χ g2) (ε : ℤ), ε * ε = 1 →
      (∀ φ, push hg2 (L χ o φ) = ε • L χ o (φ.comp (push hg1).symm.toLinearMap)) →
      ∃ Uc Uh, ActsC χ ((Fintype.card B : ℤ) - 1) g1 Uc ∧ ActsH χ ((Fintype.card B : ℤ) - 1) g2 Uh ∧
        ∀ x, Uh (Φ x) = ε • Φ (Uc x) := by
    intro g1 g2 hg1 hg2 ε hε heq
    let Tc : LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) →ₗ[ℤ]
        LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) :=
      (((push hg1).symm.toLinearMap.dualMap).comp (Submodule.subtype _)).codRestrict _ fun φ => allZ _
    have hzero : ∀ φ, L χ o φ = 0 → L χ o (φ.comp (push hg1).symm.toLinearMap) = 0 := by
      intro φ h
      have h1 := heq φ
      rw [h, map_zero] at h1
      have h2 := congrArg (fun c => ε • c) h1
      simp only [smul_zero, smul_smul, hε, one_smul] at h2
      exact h2.symm
    have hTc : ∀ φ, L χ o φ.1 = 0 → L χ o (Tc φ).1 = 0 := fun φ h => hzero φ.1 h
    have hcyc2 : ∀ c ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)),
        push hg2 c ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) := by
      intro c hc
      obtain ⟨φ, rfl⟩ := honL c hc
      rw [heq]
      exact Submodule.smul_mem _ _ (hL _)
    let Th : LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) →ₗ[ℤ]
        LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) :=
      (((push hg2).toLinearMap).comp (Submodule.subtype _)).codRestrict _ fun c => hcyc2 c.1 c.2
    let Uc : F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) →ₗ[ℤ]
        F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
      Submodule.mapQ _ _ Tc (by
        intro φ hφ
        rw [← hfk] at hφ
        rw [Submodule.mem_comap, ← hfk, LinearMap.mem_ker, hf0]
        exact hTc φ ((hf0 φ).mp hφ))
    let Uh : F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) →ₗ[ℤ]
        F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
      Submodule.mapQ _ _ Th (by
        intro c hc
        rw [Submodule.mem_comap, noB, Submodule.mem_bot] at hc
        have hc0 : c = 0 := Subtype.ext hc
        rw [hc0]
        exact Submodule.zero_mem _)
    refine ⟨Uc, Uh, ?_, ?_, ?_⟩
    · intro φ
      refine ⟨Tc φ, fun t ht => val_push hg1 φ.1 ht, rfl⟩
    · intro z
      exact ⟨Th z, fun t t' h => push_apply hg2 z.1 t t' h, rfl⟩
    · intro x
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h1 : Uc (Submodule.Quotient.mk φ) = Submodule.Quotient.mk (Tc φ) := rfl
      rw [h1, hΦ, hΦ]
      change Submodule.Quotient.mk (Th _) = ε • Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (heq φ.1))
  refine ⟨Φ, fun φ => ?_, fun u => ?_, fun u => ?_⟩
  · exact ⟨⟨L χ o φ.1, hL _⟩, fun t => rfl, rfl⟩
  · have hg := good_act (χ := χ) u
    refine ⟨bij_top hg, ?_⟩
    have heq : ∀ φ, push hg (L χ o φ) = (1 : ℤ) • L χ o (φ.comp (push hg).symm.toLinearMap) := by
      intro φ
      rw [one_smul]
      funext t'
      obtain ⟨t, rfl⟩ := (faceEquiv hg).surjective t'
      rw [push_apply hg _ t (faceEquiv hg t) rfl]
      exact (h3b u (val χ _ φ) (val χ _ (φ.comp (push hg).symm.toLinearMap))
        (fun s hs => val_push hg φ hs) t.1 t.2).symm
    obtain ⟨Uc, Uh, h1, h2, h3⟩ := acts _ _ hg hg 1 (one_mul 1) heq
    exact ⟨Uc, Uh, h1, h2, fun x => by rw [h3, one_smul]⟩
  · have hR := good_refl (χ := χ) hirr u F16.Refl.SR
    have hS := good_refl (χ := χ) hirr u F16.Refl.S
    refine ⟨⟨bij_top hR, bij_top hS⟩, ?_⟩
    have hε : (-1 : ℤ) ^ Fintype.card B * (-1) ^ Fintype.card B = 1 := by
      rw [← mul_pow]; norm_num
    have heq : ∀ φ, push hS (L χ o φ) =
        (-1 : ℤ) ^ Fintype.card B • L χ o (φ.comp (push hR).symm.toLinearMap) := by
      intro φ
      funext t'
      obtain ⟨t, rfl⟩ := (faceEquiv hS).surjective t'
      rw [push_apply hS _ t (faceEquiv hS t) rfl]
      have h := hequiv u (val χ _ φ) (val χ _ (φ.comp (push hR).symm.toLinearMap))
        (fun s hs => val_push hR φ hs) t.1 t.2
      change P6L43B.vsign _ t.1 * P6THAW.Phi χ o (val χ _ φ) t.1 =
        (-1 : ℤ) ^ Fintype.card B * P6THAW.Phi χ o (val χ _ (φ.comp (push hR).symm.toLinearMap))
          (t.1.image (act cs u ∘ Fx χ F16.Refl.S))
      rw [h, ← mul_assoc, hε, one_mul]
      rfl
    exact acts _ _ hR hS _ hε heq

/-! ### The determinant orientation -/

theorem embCast {k m : ℕ} (h : k = m) (C : Finset (B →₀ ℝ)) (h1 : C.card = k) (h2 : C.card = m) (i : Fin k) :
    C.orderEmbOfFin h1 i = C.orderEmbOfFin h2 (finCongr h i) := by
  subst h; rfl

theorem lpt_lam (a : B →₀ ℝ) : lpt χ a = TWU.lamV χ a := by
  have h1 := P6I3.unitProof_P6I3 B W M cs χ a
  rw [HXE1Aux.lamP_true] at h1
  exact h1

theorem det_orientation (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (e : B ≃ Fin (Fintype.card B)) :
    ∃ o, IsDetOrientation χ e o ∧ P6V.IsTopCycle χ o ∧ ∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1 := by
  obtain ⟨n, hr⟩ : ∃ n, n + 1 = Fintype.card B := ⟨Fintype.card B - 1, by omega⟩
  let e' : B ≃ Fin (n + 1) := e.trans (finCongr hr.symm)
  refine ⟨coefficient χ e', ?_, coefficient_cycle χ e' hr hirr hn, ?_⟩
  · intro C hC hc
    have hc' : C.card = n + 1 := hc.trans hr.symm
    have hf := (HXP6QPHIAux.cluster_iff.mp hC).1
    rw [coefficient, dite_eq_left ⟨hf, hc'⟩]
    have : tupleDet χ e' (C.orderEmbOfFin hc') = listDet χ (listing e C hc) := by
      unfold tupleDet listDet listing
      congr 1
      ext i j
      simp only [Matrix.of_apply]
      rw [lpt_lam, embCast hr.symm C hc hc' (e j)]
      rfl
    rw [this]
  · intro C hC
    obtain ⟨hf, hc⟩ := HXP6QPHIAux.cluster_iff.mp hC
    exact coefficient_unit χ e' hf (hc.trans hr.symm)

theorem top_congr {o o' : Finset (B →₀ ℝ) → ℤ} (h : ∀ C ∈ clusters χ, o C = o' C) (ho : IsTopCycle χ o) :
    IsTopCycle χ o' := by
  unfold IsTopCycle at ho ⊢
  have : (fun s : F1.faces (gammaC χ) ((Fintype.card B : ℤ) - 1) => o' s.1) = fun s => o s.1 := by
    funext s
    have hs := F1.Glue.mem_faces_iff.mp s.2
    exact (h s.1 (HXP6QPHIAux.cluster_iff.mpr ⟨hs.1, by omega⟩)).symm
  exact (congrArg _ this).trans ho

theorem listing_free {e : B ≃ Fin (Fintype.card B)} {o : Finset (B →₀ ℝ) → ℤ} (h : IsDetOrientation χ e o)
    (hpm : ∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) : ListingFree χ e o := by
  intro C hC hc π
  have h0 := h C hC hc
  have hne : listDet χ (listing e C hc) ≠ 0 := by
    intro hz
    rw [hz, sign_zero] at h0
    rcases hpm C hC with h1 | h1 <;> rw [h1] at h0 <;> simp at h0
  have hd : listDet χ (listing e C hc ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * listDet χ (listing e C hc) := by
    unfold listDet
    exact Matrix.det_permute' π (Matrix.of fun i j : B => P6V.lpt χ (listing e C hc j) i)
  rw [hd]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp | hp
  · rw [hp]; simpa using ⟨hne, h0.symm⟩
  · rw [hp]
    constructor
    · simpa using hne
    · rw [h0]; simp [Left.sign_neg]

end HXP6THADAux

theorem P6THAD.unitProof_P6THAD : P6THAD.UNIT_P6THAD := by
  intro B W _ _ M _ _ cs hirr hn χ e
  obtain ⟨hpart, _, _, hall⟩ := P6LKGEN.unitProof_P6LKGEN B W M cs hirr hn χ
  obtain ⟨o0, h0, h1, h2⟩ := HXP6THADAux.det_orientation (χ := χ) hirr hn e
  refine ⟨hpart, ⟨o0, h0⟩, fun o ho => ?_⟩
  have heq : ∀ C ∈ P6V.clusters χ, o0 C = o C := fun C hC =>
    (h0 C hC (HXP6QPHIAux.cluster_iff.mp hC).2).trans (ho C hC (HXP6QPHIAux.cluster_iff.mp hC).2).symm
  have htop := HXP6THADAux.top_congr heq h1
  have hpm : ∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1 := fun C hC => heq C hC ▸ h2 C hC
  refine ⟨htop, hpm, HXP6THADAux.listing_free ho hpm, ?_, HXP6THADAux.link_iso hirr hn o htop hpm⟩
  intro D hD z
  exact (hall o htop hpm).1.1 D hD z
