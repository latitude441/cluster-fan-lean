/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Ltj
public import Library.Steps.G1d
public import Library.Steps.Fckosz
public import Library.Steps.Conj86full

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
/-! # Linear algebra: the average of `det (1 + C y)` over a group with reflections, and the determinant of `1 + t A` for a monomial matrix -/
open Matrix Finset
namespace VI96

section Avg
variable {N : Type} [Fintype N] [DecidableEq N]

/-- the determinant is affine along the matrices `u φᵀ` -/
theorem det_affine (M : Matrix N N ℝ) (φ : N → ℝ) : ∃ l : (N → ℝ) → ℝ, (∀ u v, l (u + v) = l u + l v) ∧ ∀ u, (M + vecMulVec u φ).det = M.det + l u := by
  let K : Matrix (N ⊕ Unit) (N ⊕ Unit) ℝ := fromBlocks M 0 (-(replicateRow Unit φ)) 0
  have hK : ∀ (u : N → ℝ) (d : ℝ), K.updateCol (Sum.inr ()) (Sum.elim u fun _ => d) = fromBlocks M (replicateCol Unit u) (-(replicateRow Unit φ)) (d • 1) := by
    intro u d
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [K, Matrix.updateCol_apply]
  refine ⟨fun u => (K.updateCol (Sum.inr ()) (Sum.elim u fun _ => 0)).det, fun u v => ?_, fun u => ?_⟩
  · dsimp only
    rw [← Matrix.det_updateCol_add]
    congr 2
    ext i; rcases i with i | i <;> simp
  · have h1 : (M + vecMulVec u φ).det = (K.updateCol (Sum.inr ()) (Sum.elim u fun _ => 1)).det := by
      rw [hK, one_smul, Matrix.det_fromBlocks_one₂₂]
      congr 1; ext i j
      simp [Matrix.mul_apply, vecMulVec_apply]
    have h2 : M.det = (K.updateCol (Sum.inr ()) (Sum.elim 0 fun _ => 1)).det := by
      rw [hK, one_smul, show replicateCol Unit (0 : N → ℝ) = 0 from by ext; simp, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    rw [h1, h2, ← Matrix.det_updateCol_add]
    congr 2
    ext i; rcases i with i | i <;> simp

/-- the sum over the group -/
noncomputable def FF {W : Type} [Group W] (σ : W →* Matrix N N ℝ) (S : Finset W) (C : Matrix N N ℝ) : ℝ := ∑ y ∈ S, (1 + C * σ y).det

variable {W : Type} [Group W] (σ : W →* Matrix N N ℝ) {S : Finset W}

/-- a reflection of the group removes its linear form -/
theorem FF_refl {t : W} (ht : ∀ y, t * y ∈ S ↔ y ∈ S) {α φ : N → ℝ} (hs : σ t = 1 - vecMulVec α φ) (h2 : φ ⬝ᵥ α = 2) (C : Matrix N N ℝ) (u : N → ℝ) :
    FF σ S (C + vecMulVec u φ) = FF σ S C := by
  have hst : ∀ C, FF σ S (C * σ t) = FF σ S C := by
    intro C
    unfold FF
    refine Finset.sum_bij (fun y _ => t * y) (fun y hy => (ht y).mpr hy) (fun a _ b _ h => mul_left_cancel h) (fun y hy => ⟨t⁻¹ * y, ?_, by simp⟩) (fun y _ => ?_)
    · rw [← ht]; simpa using hy
    · rw [map_mul, Matrix.mul_assoc]
  choose l hl hl' using fun y : W => det_affine (1 + C * σ y) (φ ᵥ* σ y)
  have hF : ∀ u, FF σ S (C + vecMulVec u φ) = FF σ S C + ∑ y ∈ S, l y u := by
    intro u
    unfold FF
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hl' y, Matrix.add_mul, Matrix.vecMulVec_mul, add_assoc]
  have hL : ∀ u v, ∑ y ∈ S, l y (u + v) = ∑ y ∈ S, l y u + ∑ y ∈ S, l y v := fun u v => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => hl y u v
  have h3 : ∀ u, (C + vecMulVec u φ) * σ t = C + vecMulVec (-(C *ᵥ α) + -u) φ := by
    intro u
    rw [hs, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, h2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Matrix.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, Pi.smul_apply, op_smul_eq_smul]
    ring
  have h4 : ∀ u, ∑ y ∈ S, l y u = ∑ y ∈ S, l y (-(C *ᵥ α)) + ∑ y ∈ S, l y (-u) := by
    intro u
    have h := hst (C + vecMulVec u φ)
    rw [h3, hF, hF, hL] at h
    linarith
  have h0 : ∑ y ∈ S, l y 0 = 0 := by have := hL 0 0; rw [add_zero] at this; linarith
  have h5 := h4 0
  rw [neg_zero, h0] at h5
  have h6 := h4 u
  have h7 := hL u (-u)
  rw [add_neg_cancel, h0] at h7
  rw [hF]; linarith

/-- `C` can be changed outside the common kernel of the linear forms -/
theorem FF_congr {ι : Type} [Finite ι] {α φ : ι → N → ℝ} {t : ι → W} (ht : ∀ i, ∀ y, t i * y ∈ S ↔ y ∈ S) (hs : ∀ i, σ (t i) = 1 - vecMulVec (α i) (φ i))
    (h2 : ∀ i, φ i ⬝ᵥ α i = 2) {C D : Matrix N N ℝ} (h : ∀ x, (∀ i, φ i ⬝ᵥ x = 0) → C *ᵥ x = D *ᵥ x) : FF σ S C = FF σ S D := by
  let A : AddSubgroup (Matrix N N ℝ) :=
    { carrier := {E | ∀ C, FF σ S (C + E) = FF σ S C}
      add_mem' := fun {a b} ha hb C => by rw [← add_assoc, hb, ha]
      zero_mem' := fun C => by rw [add_zero]
      neg_mem' := fun {a} ha C => by have := ha (C + -a); rw [neg_add_cancel_right] at this; exact this.symm }
  let P : Submodule ℝ (Module.Dual ℝ (N → ℝ)) :=
    { carrier := {f | ∀ u, vecMulVec u (fun j => f (Pi.single j 1)) ∈ A}
      add_mem' := fun {a b} ha hb u => by
        have := A.add_mem (ha u) (hb u)
        rwa [← Matrix.vecMulVec_add] at this
      zero_mem' := fun u => by
        have : vecMulVec u (fun j => (0 : Module.Dual ℝ (N → ℝ)) (Pi.single j 1)) = 0 := by ext; simp [vecMulVec_apply]
        rw [this]; exact A.zero_mem
      smul_mem' := fun c a ha u => by
        have := ha (c • u)
        have e : vecMulVec u (fun j => (c • a) (Pi.single j 1)) = vecMulVec (c • u) (fun j => a (Pi.single j 1)) := by
          ext; simp [vecMulVec_apply]; ring
        rw [e]; exact this }
  let L : ι → Module.Dual ℝ (N → ℝ) := fun i =>
    { toFun := fun x => φ i ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun c x => by rw [dotProduct_smul]; rfl }
  have hLe : ∀ i x, L i x = φ i ⬝ᵥ x := fun i x => rfl
  have hLP : Submodule.span ℝ (Set.range L) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ u C
    have e : (fun j => L i (Pi.single j 1)) = φ i := by funext j; rw [hLe]; simp
    rw [e]; exact FF_refl σ (ht i) (hs i) (h2 i) C u
  have hrow : ∀ r, (LinearMap.proj r ∘ₗ (C - D).mulVecLin : (N → ℝ) →ₗ[ℝ] ℝ) ∈ P := by
    intro r
    refine hLP (mem_span_of_iInf_ker_le_ker fun x hx => ?_)
    rw [Submodule.mem_iInf] at hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, h x fun i => hx i, sub_self]; rfl
  have hE : C - D ∈ A := by
    have e : C - D = ∑ r, vecMulVec (Pi.single r 1) (fun j => (LinearMap.proj r ∘ₗ (C - D).mulVecLin : (N → ℝ) →ₗ[ℝ] ℝ) (Pi.single j 1)) := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single i]
      · simp [vecMulVec_apply]
      · intro b _ hb; simp [vecMulVec_apply, Pi.single_apply, Ne.symm hb]
      · simp
    rw [e]; exact A.sum_mem fun r _ => hrow r _
  have := hE D
  rwa [add_sub_cancel] at this

/-- **the average over a coset.** `S` = a subgroup that contains the reflections `t i`; `J` = a matrix whose columns are fixed by `S` and span the common
kernel of the forms `φ i`; `z J = J A`. Then `∑_{y ∈ S} det (1 + t z y) = |S| det (1 + t A)`. -/
theorem avg_coset {ι : Type} [Finite ι] {α φ : ι → N → ℝ} {t : ι → W} (ht : ∀ i, t i ∈ S) (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S)
    (hs : ∀ i, σ (t i) = 1 - vecMulVec (α i) (φ i)) (h2 : ∀ i, φ i ⬝ᵥ α i = 2)
    {H : Type} [Fintype H] [DecidableEq H] (J : Matrix N H ℝ) (hJ : Function.Injective J.mulVec) (hfix : ∀ y ∈ S, σ y * J = J)
    (hker : ∀ x, (∀ i, φ i ⬝ᵥ x = 0) → ∃ v, x = J *ᵥ v) (Z : Matrix N N ℝ) (A : Matrix H H ℝ) (hZ : Z * J = J * A) (s : ℝ) :
    ∑ y ∈ S, (1 + s • (Z * σ y)).det = S.card * (1 + s • A).det := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨1, h1⟩).ne'
  have ht' : ∀ i, ∀ y, t i * y ∈ S ↔ y ∈ S := fun i y => ⟨fun h => by simpa using hm _ (hi _ (ht i)) _ h, fun h => hm _ (ht i) _ h⟩
  -- the projection
  let P : Matrix N N ℝ := (S.card : ℝ)⁻¹ • ∑ y ∈ S, σ y
  have hPy : ∀ y ∈ S, P * σ y = P := by
    intro y hy
    simp only [P, Matrix.smul_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_bij (fun a _ => a * y) (fun a ha => hm _ ha _ hy) (fun a _ b _ h => mul_right_cancel h) (fun a ha => ⟨a * y⁻¹, hm _ ha _ (hi _ hy), by simp⟩) fun a _ => (map_mul σ a y).symm
  have hyP : ∀ y ∈ S, σ y * P = P := by
    intro y hy
    simp only [P, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun a _ => y * a) (fun a ha => hm _ hy _ ha) (fun a _ b _ h => mul_left_cancel h) (fun a ha => ⟨y⁻¹ * a, hm _ (hi _ hy) _ ha, by simp⟩) fun a _ => (map_mul σ y a).symm
  have hPJ : P * J = J := by
    simp only [P, Matrix.smul_mul]
    rw [Matrix.sum_mul, Finset.sum_congr rfl hfix, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hker' : ∀ x, (∀ i, φ i ⬝ᵥ x = 0) → P *ᵥ x = x := by
    intro x hx; obtain ⟨v, rfl⟩ := hker x hx; rw [Matrix.mulVec_mulVec, hPJ]
  have hα : ∀ i, α i ≠ 0 := fun i h => by have := h2 i; rw [h] at this; simp at this
  have hPim : ∀ x, ∃ v, P *ᵥ x = J *ᵥ v := by
    intro x
    refine hker _ fun i => ?_
    have e : σ (t i) *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, hyP _ (ht i)]
    rw [hs, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self, Matrix.vecMulVec_mulVec] at e
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hα i)
    have e2 := congrFun e j
    simp only [Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, Pi.zero_apply] at e2
    exact (mul_eq_zero.mp e2).resolve_right hj
  choose k hk using fun j => hPim (Pi.single j 1)
  let K : Matrix H N ℝ := Matrix.of fun h j => k j h
  have hPK : P = J * K := by
    ext i j
    have := congrFun (hk j) i
    rw [Matrix.mulVec_single_one] at this
    exact this
  have hKJ : K * J = 1 := by
    have h3 : J * (K * J) = J * (1 : Matrix H H ℝ) := by rw [← Matrix.mul_assoc, ← hPK, hPJ, Matrix.mul_one]
    ext a b
    have h4 : J *ᵥ ((K * J) *ᵥ Pi.single b 1) = J *ᵥ ((1 : Matrix H H ℝ) *ᵥ Pi.single b 1) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3]
    have h5 := congrFun (hJ h4) a
    rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h5
  have e1 : ∑ y ∈ S, (1 + s • (Z * σ y)).det = FF σ S (s • Z) := Finset.sum_congr rfl fun y _ => by rw [Matrix.smul_mul]
  rw [e1, FF_congr σ ht' hs h2 (D := s • Z * P) fun x hx => by rw [← Matrix.mulVec_mulVec, hker' x hx]]
  unfold FF
  rw [Finset.sum_congr rfl fun y hy => by rw [Matrix.mul_assoc, hPy y hy], Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [hPK, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm]
  congr 2
  rw [Matrix.smul_mul, hZ, Matrix.mul_smul, ← Matrix.mul_assoc, hKJ, Matrix.one_mul]

end Avg
end VI96
end

section
/-! # The determinant of `1 + t A` for a monomial matrix, and traces of exterior powers -/
open Matrix Finset
namespace VI96

theorem card_image_kernel {I J L : Type*} [DecidableEq J] [DecidableEq L]
    (t : Finset I) (a : I → J) (b : I → L)
    (hab : ∀ x ∈ t, ∀ y ∈ t, a x = a y ↔ b x = b y) :
    (t.image a).card = (t.image b).card := by
  let r (u) (hu : u ∈ t.image a) := (Finset.mem_image.mp hu).choose
  have hr (u) (hu : u ∈ t.image a) : r u hu ∈ t ∧ a (r u hu) = u :=
    (Finset.mem_image.mp hu).choose_spec
  apply Finset.card_bij (fun u hu => b (r u hu))
  · intro u hu
    exact Finset.mem_image_of_mem _ (hr u hu).1
  · intro u hu v hv h
    have e := (hab _ (hr u hu).1 _ (hr v hv).1).mpr h
    simpa only [(hr u hu).2, (hr v hv).2] using e
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hm := Finset.mem_image_of_mem a hx
    exact ⟨_, hm, (hab _ (hr _ hm).1 x hx).mp (hr _ hm).2⟩

private theorem cycle_label_count {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : Equiv.Perm I) (label : I → J) (hl : ∀ x y, label x = label y ↔ p.SameCycle x y) :
    (univ.image label).card = p.cycleFactorsFinset.card + p.supportᶜ.card := by
  classical
  have hi : p.support.image p.cycleOf = p.cycleFactorsFinset := by
    ext c
    constructor
    · rintro hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx
    · intro hc
      obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      exact Finset.mem_image.mpr ⟨x, Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx,
        ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc x).mpr hx).symm⟩
  have hm : (p.support.image label).card = p.cycleFactorsFinset.card := by
    rw [← hi]
    exact card_image_kernel _ _ _ fun x hx y hy =>
      (hl x y).trans (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support hx hy)
  have hf : (p.supportᶜ.image label).card = p.supportᶜ.card :=
    Finset.card_image_of_injOn fun x hx y _ hxy =>
      ((hl x y).mp hxy).eq_of_left (Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hx))
  have hd : Disjoint (p.support.image label) (p.supportᶜ.image label) := by
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz₂
    exact (Finset.mem_compl.mp hy) (((hl y x).mp he).mem_support_iff.mpr hx)
  calc
    (univ.image label).card = ((p.support ∪ p.supportᶜ).image label).card := by simp
    _ = _ := by rw [Finset.image_union, Finset.card_union_of_disjoint hd, hm, hf]

theorem sign_label {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : Equiv.Perm I) (label : I → J) (hl : ∀ x y, label x = label y ↔ p.SameCycle x y) :
    ((Equiv.Perm.sign p : ℤ) : ℝ) = (-1 : ℝ) ^ (Fintype.card I + (univ.image label).card) := by
  classical
  have htype : p.cycleType.card = p.cycleFactorsFinset.card := Multiset.card_map _ _
  have hcard := cycle_label_count p label hl
  have hc := Finset.card_compl p.support
  have hle := p.support.card_le_univ
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, htype]
  push_cast
  have e : Fintype.card I + (univ.image label).card + 2 * p.support.card = p.support.card + p.cycleFactorsFinset.card + 2 * Fintype.card I := by omega
  have h := congrArg (fun k => (-1 : ℝ) ^ k) e
  simp only [pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one] at h
  exact h.symm

variable {V : Type} [Fintype V] [DecidableEq V]

/-- the matrix of `x_a ↦ ε(a) x_(θ a)` -/
def mono (θ : Equiv.Perm V) (ε : V → ℝ) : Matrix V V ℝ := Matrix.of fun b a => if b = θ a then ε a else 0

theorem minor_mono (θ : Equiv.Perm V) (ε : V → ℝ) (f : Finset V) :
    ((mono θ ε).submatrix (Subtype.val : f → V) (Subtype.val : f → V)).det =
      if f = f.map θ.toEmbedding then (-1 : ℝ) ^ (f.card + (f.image (LCTRO.orbit θ)).card) * ∏ a ∈ f, ε a else 0 := by
  split_ifs with hf
  · have hin : ∀ x, x ∈ f ↔ θ x ∈ f := fun x => by
      constructor
      · intro h; rw [hf]; exact Finset.mem_map_of_mem _ h
      · intro h; rw [hf, Finset.mem_map] at h
        obtain ⟨y, hy, hxy⟩ := h
        exact θ.injective hxy ▸ hy
    let p : Equiv.Perm f := θ.subtypePerm fun x => (hin x).symm
    have h1 : (mono θ ε).submatrix (Subtype.val : f → V) (Subtype.val : f → V) = (p⁻¹).permMatrix ℝ * Matrix.diagonal fun a : f => ε a.1 := by
      ext b a
      rw [Matrix.mul_diagonal]
      simp only [Matrix.submatrix_apply, mono, Matrix.of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
      have : b.1 = θ a.1 ↔ (p⁻¹) b = a := by
        rw [Equiv.Perm.inv_eq_iff_eq, Subtype.ext_iff]; rfl
      by_cases h : b.1 = θ a.1
      · rw [ite_eq_left h, ite_eq_left (this.mp h), one_mul]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mpr h')), zero_mul]
    let label (x : f) := LCTRO.orbit θ x.val
    have horb : ∀ x y : V, LCTRO.orbit θ x = LCTRO.orbit θ y ↔ θ.SameCycle x y := by
      intro x y
      constructor
      · intro h
        have := Finset.ext_iff.mp h y
        simp only [LCTRO.orbit, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.mpr (Equiv.Perm.SameCycle.refl _ _)
      · intro h; ext z; simp only [LCTRO.orbit, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    have hl (x y : f) : label x = label y ↔ p.SameCycle x y := (horb x.val y.val).trans Equiv.Perm.sameCycle_subtypePerm.symm
    have him : univ.image label = f.image (LCTRO.orbit θ) := by ext O; simp [label]
    have h2 := sign_label p label hl
    rw [him, Fintype.card_coe] at h2
    rw [h1, Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal, Equiv.Perm.sign_inv, h2, Finset.prod_coe_sort f ε]
  · obtain ⟨a, ha, hna⟩ : ∃ a ∈ f, θ a ∉ f := by
      by_contra h
      push Not at h
      apply hf
      symm
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map])
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
      exact h a ha
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨a, ha⟩ fun b => ?_
    simp only [Matrix.submatrix_apply, mono, Matrix.of_apply]
    rw [ite_eq_right]; intro h; exact hna (h ▸ b.2)

/-- the elementary symmetric function of the eigenvalues: the coefficient of `det (1 + X M)` -/
noncomputable def el {K : Type} [CommRing K] (M : Matrix V V K) (j : ℕ) : K := ((1 + (Polynomial.X : Polynomial K) • M.map Polynomial.C).det).coeff j

theorem det_el {K : Type} [CommRing K] (M : Matrix V V K) (s : K) : (1 + s • M).det = ∑ j ∈ Finset.range (Fintype.card V + 1), el M j * s ^ j := by
  have h1 : (1 + s • M).det = ((1 + (Polynomial.X : Polynomial K) • M.map Polynomial.C).det).eval s := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    simp [Matrix.one_apply]; split_ifs <;> simp [mul_comm]
  have hd : ((1 + (Polynomial.X : Polynomial K) • M.map Polynomial.C).det).natDegree < Fintype.card V + 1 := by
    refine Nat.lt_succ_of_le ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Finset.powersetCard_eq_empty.mpr (by rwa [Finset.card_univ]), Finset.sum_empty]
  rw [h1, Polynomial.eval_eq_sum_range' hd]; rfl

theorem el_minors {K : Type} [CommRing K] (M : Matrix V V K) (j : ℕ) : el M j = ∑ s ∈ Finset.univ.powersetCard j, (M.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det :=
  Matrix.coeff_det_one_add_X_smul_eq_sum_minors M j

/-- the trace of the exterior power -/
theorem trace_ext {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) : LinearMap.trace ℂ _ (exteriorPower.map j (Matrix.toLin' M)) = el M j := by
  classical
  let b := Pi.basisFun ℂ (Fin n)
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.exteriorPower j), Matrix.trace, el_minors]
  have : ∀ s : Set.powersetCard (Fin n) j, (LinearMap.toMatrix (b.exteriorPower j) (b.exteriorPower j) (exteriorPower.map j (Matrix.toLin' M))).diag s =
      (M.submatrix (Subtype.val : s.1 → Fin n) (Subtype.val : s.1 → Fin n)).det := by
    intro s
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply]
    rw [exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
    have e1 : (Matrix.of fun i k => b.coord (Set.powersetCard.ofFinEmbEquiv.symm s k) (((Matrix.toLin' M) ∘ b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) i)) =
        ((M.submatrix (Subtype.val : s.1 → Fin n) (Subtype.val : s.1 → Fin n)).submatrix (s.1.orderIsoOfFin s.2).toEquiv (s.1.orderIsoOfFin s.2).toEquiv)ᵀ := by
      ext i k
      simp [b, Matrix.mulVec_single_one, Set.powersetCard.ofFinEmbEquiv_symm_apply, Finset.orderEmbOfFin]
    refine Eq.trans ?_ (((congrArg Matrix.det e1).trans (Matrix.det_transpose _)).trans (Matrix.det_submatrix_equiv_self _ _))
    rfl
  rw [Finset.sum_congr rfl fun s _ => this s]
  rw [Finset.sum_subtype (p := fun s => s ∈ Set.powersetCard (Fin n) j) (F := inferInstance) (Finset.univ.powersetCard j) (fun s => by
    rw [Finset.mem_powersetCard_univ]; exact Iff.rfl) (fun s => (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det)]

/-- the minors of a submatrix on `f` -/
theorem el_sub {K : Type} [CommRing K] (M : Matrix V V K) (f : Finset V) (j : ℕ) : el (M.submatrix (Subtype.val : f → V) (Subtype.val : f → V)) j =
    ∑ s ∈ f.powersetCard j, (M.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det := by
  classical
  rw [el_minors]
  conv_rhs => rw [← Finset.attach_map_val (s := f), Finset.powersetCard_map, Finset.sum_map]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun s _ => ?_
  let e : s ≃ (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ f))).toEmbedding s :=
    Equiv.ofBijective (fun x => ⟨x.1.1, Finset.mem_map_of_mem _ x.2⟩) (by
      constructor
      · intro x y h; exact Subtype.ext (Subtype.ext (by have h2 := congrArg Subtype.val h; exact h2))
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨⟨x, hx⟩, rfl⟩)
  exact Matrix.det_submatrix_equiv_self e (M.submatrix Subtype.val Subtype.val)

end VI96
end

section
/-! # One face of the cluster complex: the sum of `det (1 + s w)` over the coset that fixes it -/
namespace VI96
open Finset F16 F18 F48 Conj86 RT Matrix
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ5 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _
local notation "σr" => F16.CoxeterSystem.geometricRepresentation

variable {Q : F18.CoxFactor}

/-- the span of the points of a face, and an element `x` whose fixed space is this span -/
theorem face_data {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) :
    ∃ x : Q.G, (∀ a ∈ f, σr Q.cs x (xv Q.chi a) = xv Q.chi a) ∧
      LinearMap.ker (σr Q.cs x - LinearMap.id) = Submodule.span ℝ (Set.range fun a : f => xv Q.chi a.1) ∧
      LinearIndependent ℝ (fun a : f => xv Q.chi a.1) := by
  obtain ⟨hfa, hv, hlen⟩ := RT.gamma_iff.mp hf
  have hL := RT.lvQ Q
  set cs := Q.cs
  set χ := Q.chi
  set q := PP (fun i => pi (FL χ f i)) (χ.order + 2) with hq
  set x := q⁻¹ * cox χ with hx
  have hr : ∀ b ∈ LS χ f (χ.order + 2), b ∈ roots cs := fun b hb => RootApi.mem_roots_of_mem_aPos cs (hfa (mem_LS.mp hb).1)
  have hP := LS_prod hL f (le_refl (χ.order + 2))
  have hlenL : (LS χ f (χ.order + 2)).length = f.card := by rw [← jv_LS, JvList.length_jvList cs χ hL hfa]
  have hp : (LS χ f (χ.order + 2)).Pairwise fun a b => F16.CoxeterMatrix.geometricForm Q.M (xv χ a) b = 0 := by
    apply list_pair hr
    · rw [hP]; exact hv
    · rw [hP, ← hq, hlen, hlenL]
  have hfix := (RT.stab_face hL hfa hv hlen x).mp (fun _ h => h)
  have h1 := finrank_span_eq_card (Bw39.linearIndependent_xv cs χ _ hr hp)
  rw [Fintype.card_fin] at h1
  have h1 := h1.trans hlenL
  have hrange : (Set.range fun i : Fin (LS χ f (χ.order + 2)).length => xv χ (LS χ f (χ.order + 2))[i]) = Set.range fun a : f => xv χ a.1 := by
    ext y; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨_, (mem_LS.mp (List.getElem_mem (l := LS χ f (χ.order + 2)) i.2)).1⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨h2, h3⟩ := exists_lv' hL (hfa a.2)
      obtain ⟨i, hi, h4⟩ := List.getElem_of_mem (mem_LS.mpr ⟨a.2, _, h2, h3⟩)
      exact ⟨⟨i, hi⟩, congrArg (xv χ) h4⟩
  rw [hrange] at h1
  have hle : Submodule.span ℝ (Set.range fun a : f => xv χ a.1) ≤ LinearMap.ker (σr cs x - LinearMap.id) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
    exact sub_eq_zero.mpr (hfix a.1 a.2)
  have h4 := RlApi.reflLength_add_finrank_ker cs x
  have h5 : reflLength cs q + reflLength cs x = Fintype.card Q.B := by
    rw [← Ncc.reflLength_cox cs χ]; exact (RlApi.absLe_iff cs _ _).mp hv
  refine ⟨x, hfix, (Submodule.eq_of_le_of_finrank_eq hle ?_).symm, ?_⟩
  · rw [h1, ← hlen]; exact (Nat.add_left_cancel ((h4.trans h5.symm).trans (Nat.add_comm _ _))).symm
  · rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe]; exact h1.symm

/-- the matrix of the geometric representation -/
noncomputable def sM : Q.G →* Matrix Q.B Q.B ℝ where
  toFun y := LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (σr Q.cs y)
  map_one' := by rw [map_one]; exact LinearMap.toMatrix_one _
  map_mul' a b := by rw [map_mul]; exact LinearMap.toMatrix_mul _ _ _

theorem sM_vec (y : Q.G) (v : Q.B →₀ ℝ) : sM y *ᵥ (v : Q.B → ℝ) = (σr Q.cs y v : Q.B →₀ ℝ) :=
  LinearMap.toMatrix_mulVec_repr Finsupp.basisSingleOne Finsupp.basisSingleOne (σr Q.cs y) v

/-- a vector that `x` fixes is fixed by each reflection of a shortest factorisation of `x`, and these reflections determine the fixed space -/
theorem ker_refls (x : Q.G) : ∃ (m : ℕ) (r : Fin m → Q.B →₀ ℝ), (∀ i, r i ∈ roots Q.cs) ∧
    ∀ v, σr Q.cs x v = v ↔ ∀ i, F16.CoxeterMatrix.geometricForm Q.M (r i) v = 0 := by
  obtain ⟨ts, h1, h2, h3⟩ := RlApi.exists_list_reflLength Q.cs x
  choose r hr hr' using fun i : Fin ts.length => RootApi.exists_root_of_isReflection Q.cs (h2 _ (List.getElem_mem i.2))
  let L : (Q.B →₀ ℝ) →ₗ[ℝ] (Fin ts.length → ℝ) := LinearMap.pi fun i => F16.CoxeterMatrix.geometricForm Q.M (r i)
  have hle : LinearMap.ker L ≤ LinearMap.ker (σr Q.cs x - LinearMap.id) := by
    intro v hv
    have h4 : ∀ i, F16.CoxeterMatrix.geometricForm Q.M (r i) v = 0 := fun i => congrFun (LinearMap.mem_ker.mp hv) i
    have h5 : ∀ t ∈ ts, σr Q.cs t v = v := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have := RootApi.rootRefl_apply Q.cs (hr ⟨i, hi⟩) v
      rw [h4, mul_zero, zero_smul, sub_zero, hr'] at this
      exact this
    have h6 : ∀ l : List Q.G, (∀ t ∈ l, σr Q.cs t v = v) → σr Q.cs l.prod v = v := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons t l ih =>
        intro h
        rw [List.prod_cons, F16.Glue.geometricRepresentation_mul_apply, ih fun s hs => h s (List.mem_cons_of_mem _ hs)]
        exact h t List.mem_cons_self
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, ← h3]
    exact h6 ts h5
  have e : LinearMap.ker L = LinearMap.ker (σr Q.cs x - LinearMap.id) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h4 := RlApi.reflLength_add_finrank_ker Q.cs x
    have h5 := LinearMap.finrank_range_add_finrank_ker L
    have h6 := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fin_fun] at h6
    rw [Module.finrank_finsupp_self] at h5
    omega
  refine ⟨ts.length, r, hr, fun v => ?_⟩
  have := SetLike.ext_iff.mp e v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
  rw [← this]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- the pointwise stabiliser of the points of a face -/
noncomputable def St (f : Finset (Q.B →₀ ℝ)) : Finset Q.G := univ.filter fun y => ∀ a ∈ f, σr Q.cs y (xv Q.chi a) = xv Q.chi a

theorem mem_St {f : Finset (Q.B →₀ ℝ)} {y : Q.G} : y ∈ St f ↔ ∀ a ∈ f, σr Q.cs y (xv Q.chi a) = xv Q.chi a := by simp [St]

/-- **one face**: the sum of `det (1 + s w)` over the coset `z W_f` -/
theorem face_sum {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (z : Q.G) (A : Matrix f f ℝ)
    (hz : ∀ a : f, σr Q.cs z (xv Q.chi a.1) = ∑ b : f, A b a • xv Q.chi b.1) (s : ℝ) :
    ∑ y ∈ St f, (1 + s • (sM z * sM y)).det = (St f).card * (1 + s • A).det := by
  obtain ⟨x, hx1, hx2, hli⟩ := face_data hf
  obtain ⟨m, r, hr, hxr⟩ := ker_refls x
  let J : Matrix Q.B f ℝ := Matrix.of fun b a => xv Q.chi a.1 b
  have hJv : ∀ v : f → ℝ, J *ᵥ v = ((∑ a, v a • xv Q.chi a.1 : Q.B →₀ ℝ) : Q.B → ℝ) := by
    intro v; funext b
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  let φ : Fin m → Q.B → ℝ := fun i b => 2 * F16.CoxeterMatrix.geometricForm Q.M (r i) (Finsupp.single b 1)
  have hφ : ∀ i (v : Q.B →₀ ℝ), φ i ⬝ᵥ (v : Q.B → ℝ) = 2 * F16.CoxeterMatrix.geometricForm Q.M (r i) v := by
    intro i v
    conv_rhs => rw [← Finsupp.univ_sum_single v, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : (Finsupp.single b (v b) : Q.B →₀ ℝ) = v b • Finsupp.single b 1 := by simp
    rw [this, map_smul, smul_eq_mul]; simp only [φ]; ring
  have hall : ∀ v : Q.B → ℝ, ∃ v' : Q.B →₀ ℝ, v = v' := fun v => ⟨Finsupp.equivFunOnFinite.symm v, rfl⟩
  have hcol : ∀ (y : Q.G) (a : f), (fun b => (sM y * J) b a) = (σr Q.cs y (xv Q.chi a.1) : Q.B →₀ ℝ) := by
    intro y a; rw [← sM_vec]; rfl
  refine avg_coset sM (S := St f) (α := fun i => (r i : Q.B → ℝ)) (φ := φ) (t := fun i => rootRefl Q.cs (r i)) (fun i => ?_) ?_ ?_ ?_ (fun i => ?_) (fun i => ?_) J ?_ ?_ ?_ (sM z) A ?_ s
  · rw [mem_St]; intro a ha
    rw [RootApi.rootRefl_apply Q.cs (hr i), (hxr _).mp (hx1 a ha) i, mul_zero, zero_smul, sub_zero]
  · rw [mem_St]; intro a _; exact F16.Glue.geometricRepresentation_one_apply _ _
  · intro a ha b hb; rw [mem_St] at *; intro c hc
    rw [F16.Glue.geometricRepresentation_mul_apply, hb c hc, ha c hc]
  · intro a ha; rw [mem_St] at *; intro c hc
    conv_lhs => rw [← ha c hc]
    rw [F16.Glue.geometricRepresentation_inv_apply_apply]
  · refine Matrix.ext_of_mulVec_single fun b => ?_
    obtain ⟨v, hv⟩ := hall (Pi.single b 1)
    rw [hv, sM_vec, RootApi.rootRefl_apply Q.cs (hr i), Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hφ]
    funext c; simp [mul_comm]
  · rw [hφ, RootApi.geometricForm_root_self Q.cs (hr i), mul_one]
  · intro u v huv
    have h1 : (∑ a, u a • xv Q.chi a.1 : Q.B →₀ ℝ) = ∑ a, v a • xv Q.chi a.1 := DFunLike.coe_injective (by rw [← hJv, ← hJv]; exact huv)
    funext a
    have h2 := Fintype.linearIndependent_iff.mp hli (fun a => u a - v a) (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]) a
    exact sub_eq_zero.mp h2
  · intro y hy
    ext b a
    have := congrFun (hcol y a) b
    rw [mem_St.mp hy a.1 a.2] at this
    exact this
  · intro v hv
    obtain ⟨v, rfl⟩ := hall v
    have h1 : v ∈ LinearMap.ker (σr Q.cs x - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hxr]
      intro i; have := hv i; rw [hφ] at this; linarith
    rw [hx2, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, by rw [hJv, hc]⟩
  · ext b a
    have := congrFun (hcol z a) b
    rw [this, hz, Matrix.mul_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end VI96
end

section
/-! # The sum over all faces fixed by `w R^k`, weighted by the coefficients of `det (1 + s w)` -/
namespace VI96
open Finset F16 F18 F48 Conj86 RT Matrix
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ6 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _
local notation "σr" => F16.CoxeterSystem.geometricRepresentation

/-! ### Coefficients -/

section Coef
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- `det (1 + X M)` -/
noncomputable def pol (M : Matrix V V ℝ) : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det

theorem pol_eval (M : Matrix V V ℝ) (s : ℝ) : (pol M).eval s = (1 + s • M).det := by
  rw [pol, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.one_apply]; split_ifs <;> simp [mul_comm]

theorem el_pol (M : Matrix V V ℝ) (j : ℕ) : el M j = (pol M).coeff j := rfl

theorem el_congr {M : Matrix V V ℝ} {M' : Matrix V' V' ℝ} (h : ∀ s : ℝ, (1 + s • M).det = (1 + s • M').det) (j : ℕ) : el M j = el M' j := by
  have : pol M = pol M' := Polynomial.funext fun s => by rw [pol_eval, pol_eval, h]
  rw [el_pol, el_pol, this]

theorem el_sum {ι : Type} (S : Finset ι) (M : ι → Matrix V V ℝ) (M' : Matrix V' V' ℝ) (c : ℝ)
    (h : ∀ s : ℝ, ∑ i ∈ S, (1 + s • M i).det = c * (1 + s • M').det) (j : ℕ) : ∑ i ∈ S, el (M i) j = c * el M' j := by
  have : ∑ i ∈ S, pol (M i) = Polynomial.C c * pol M' :=
    Polynomial.funext fun s => by rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, pol_eval, ← h]; exact Finset.sum_congr rfl fun i _ => pol_eval _ _
  have h2 := congrArg (fun p => Polynomial.coeff p j) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h2
  exact h2
end Coef

variable {Q : F18.CoxFactor}

theorem el_conj (u w : Q.G) (j : ℕ) : el (sM (u * w * u⁻¹)) j = el (sM w) j := by
  refine el_congr (fun s => ?_) j
  have h1 : sM u * sM u⁻¹ = (1 : Matrix Q.B Q.B ℝ) := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : 1 + s • sM (u * w * u⁻¹) = sM u * (1 + s • sM w) * sM u⁻¹ := by
    rw [map_mul, map_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
  rw [h2, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h1, Matrix.det_one, one_mul]

/-! ### The labels -/

/-- the almost positive roots -/
abbrev La (Q : F18.CoxFactor) : Type := {a : Q.B →₀ ℝ // a ∈ aPos Q.cs}

/-- the permutation of the almost positive roots by the rotation of order `k` -/
noncomputable def th (Q : F18.CoxFactor) (k : ℕ) : Equiv.Perm (La Q) :=
  Equiv.ofBijective (fun a => ⟨(Rphi Q.chi)^[k] a.1, RT.theta_mem k a.2⟩)
    (Finite.injective_iff_bijective.mp fun a b h => Subtype.ext (RT.theta_inj (RT.lvQ Q) k (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b.2) (congrArg Subtype.val h)))

theorem th_val (k : ℕ) (a : La Q) : (th Q k a).1 = (Rphi Q.chi)^[k] a.1 := rfl

/-- the sign of the rotation on the point of the root `a` -/
noncomputable def eps (Q : F18.CoxFactor) (k : ℕ) (a : La Q) : ℝ := (-1) ^ ((lvl Q.chi a.1 + 2 * k) / (Q.chi.order + 2))

theorem eps_sq (k : ℕ) (a : La Q) : eps Q k a * eps Q k a = 1 := by unfold eps; rw [← mul_pow]; simp

/-- the point of the root -/
noncomputable def pt (a : La Q) : Q.B →₀ ℝ := xv Q.chi a.1

/-- the set of roots -/
def rt (H : Finset (La Q)) : Finset (Q.B →₀ ℝ) := H.map (Function.Embedding.subtype _)

theorem mem_rt {H : Finset (La Q)} {a : La Q} : a.1 ∈ rt H ↔ a ∈ H := by
  unfold rt; rw [Finset.mem_map]
  exact ⟨fun ⟨b, hb, h⟩ => Subtype.ext h ▸ hb, fun h => ⟨a, h, rfl⟩⟩

theorem rt_sub (H : Finset (La Q)) : rt H ⊆ aPos Q.cs := by
  intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.2

/-- the faces of the cluster complex -/
noncomputable def Ga (Q : F18.CoxFactor) : Finset (Finset (La Q)) := univ.filter fun H => rt H ∈ gammaC Q.chi

theorem mem_Ga {H : Finset (La Q)} : H ∈ Ga Q ↔ rt H ∈ gammaC Q.chi := by simp [Ga]

/-- the coset of the elements that act on the points of `H` as `R^k` does, up to `u` -/
noncomputable def Zc (k : ℕ) (H : Finset (La Q)) : Finset Q.G := univ.filter fun z => ∀ a ∈ H, σr Q.cs z (pt a) = eps Q k a • pt (th Q k a)

theorem mem_Zc {k : ℕ} {H : Finset (La Q)} {z : Q.G} : z ∈ Zc k H ↔ ∀ a ∈ H, σr Q.cs z (pt a) = eps Q k a • pt (th Q k a) := by simp [Zc]

section Rot
variable {k : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)}

/-- the root of a vertex -/
noncomputable def rv (v : LTJ.Vt Q) : La Q := ⟨v.1.root, RT.root_aPos v⟩

theorem g_rv (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) (v : LTJ.Vt Q) : rv (g v) = th Q k (rv v) := Subtype.ext (RT.g_root hg v)

theorem g_pt' (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) (v : LTJ.Vt Q) : (g v).1.pt = eps Q k (rv v) • σr Q.cs w v.1.pt := by
  obtain ⟨h1, h2⟩ := exists_lv' (RT.lvQ Q) (RT.root_aPos v)
  rw [hg, RT.rx_iter k (F56.Base.act_mem_verts Q w v.2) h1 (show (act Q.cs w v.1).root ∈ _ from h2)]; rfl

theorem mem_Ph' {H : Finset (La Q)} {u : Q.G} {v : LTJ.Vt Q} : v ∈ Ph (rt H) u ↔ rv v ∈ H ∧ v.1.pt = σr Q.cs u (pt (rv v)) := by
  rw [mem_Ph, ← mem_rt]; rfl

theorem exists_vt (a : La Q) (u : Q.G) : ∃ v : LTJ.Vt Q, rv v = a ∧ v.1.pt = σr Q.cs u (pt a) := ⟨vt a.1 a.2 u, rfl, rfl⟩

theorem mem_st {H : Finset (La Q)} (p : Equiv.Perm (La Q)) (h : ∀ a ∈ H, p a ∈ H) : H = H.map p.toEmbedding := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map])
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
  exact h a ha

theorem st_mem {H : Finset (La Q)} {p : Equiv.Perm (La Q)} (h : H = H.map p.toEmbedding) {a : La Q} (ha : a ∈ H) : p a ∈ H := by
  rw [h]; exact Finset.mem_map_of_mem _ ha

/-- **the fixed faces** -/
theorem fixed_iff' (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) (H : Finset (La Q)) (u : Q.G) :
    Ph (rt H) u = (Ph (rt H) u).map g.toEmbedding ↔ H = H.map (th Q k).toEmbedding ∧ u⁻¹ * w * u ∈ Zc k H := by
  have hinv : ∀ y : Q.B →₀ ℝ, σr Q.cs (u⁻¹ * w * u) y = σr Q.cs u⁻¹ (σr Q.cs w (σr Q.cs u y)) := fun y => by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h
    have hm : ∀ v ∈ Ph (rt H) u, g v ∈ Ph (rt H) u := fun v hv => by rw [h]; exact Finset.mem_map_of_mem _ hv
    have key : ∀ a ∈ H, th Q k a ∈ H ∧ eps Q k a • σr Q.cs w (σr Q.cs u (pt a)) = σr Q.cs u (pt (th Q k a)) := by
      intro a ha
      obtain ⟨v, rfl, h2⟩ := exists_vt a u
      have h3 := mem_Ph'.mp (hm v (mem_Ph'.mpr ⟨ha, h2⟩))
      rw [g_rv hg, g_pt' hg, h2] at h3
      exact h3
    refine ⟨mem_st _ fun a ha => (key a ha).1, mem_Zc.mpr fun a ha => ?_⟩
    rw [hinv]
    have h4 := congrArg (fun y => eps Q k a • σr Q.cs u⁻¹ y) (key a ha).2
    simp only [map_smul, smul_smul, eps_sq, one_smul, F16.Glue.geometricRepresentation_inv_apply_apply] at h4
    exact h4
  · rintro ⟨h1, h2⟩
    rw [mem_Zc] at h2
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
    obtain ⟨h3, h4⟩ := mem_Ph'.mp hv
    have h5 := congrArg (fun y => σr Q.cs u y) (h2 _ h3)
    simp only [hinv, F16.Glue.geometricRepresentation_apply_inv_apply, map_smul] at h5
    refine mem_Ph'.mpr ⟨?_, ?_⟩
    · change rv (g v) ∈ H; rw [g_rv hg]; exact st_mem h1 h3
    · change (g v).1.pt = σr Q.cs u (pt (rv (g v)))
      rw [g_rv hg, g_pt' hg, h4, h5, smul_smul, eps_sq, one_smul]

/-- the coset is not empty -/
theorem exists_Zc (k : ℕ) {H : Finset (La Q)} (hH : H ∈ Ga Q) : ∃ z, z ∈ Zc k H := by
  have haut := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q 1)
  obtain ⟨g, hg⟩ := perm_of haut
  have hg' : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs 1 v.1) := hg
  have h1 : (Ph (rt H) 1).map g.toEmbedding ∈ LTJ.Xc Q := (map_iff haut hg _).mpr (mem_Xc.mpr ⟨_, mem_Ga.mp hH, 1, rfl⟩)
  obtain ⟨f', _, u, h2⟩ := mem_Xc.mp h1
  refine ⟨u⁻¹, mem_Zc.mpr fun a ha => ?_⟩
  obtain ⟨v, rfl, h3⟩ := exists_vt a 1
  have h4 : g v ∈ Ph f' u := by rw [← h2]; exact Finset.mem_map_of_mem _ (mem_Ph'.mpr ⟨ha, h3⟩)
  have h5 : (g v).1.pt = σr Q.cs u (pt (rv (g v))) := (mem_Ph.mp h4).2
  rw [g_rv hg', g_pt' hg', h3, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply] at h5
  have h6 := congrArg (fun y => eps Q k (rv v) • σr Q.cs u⁻¹ y) h5
  simp only [map_smul, smul_smul, eps_sq, one_smul, F16.Glue.geometricRepresentation_inv_apply_apply] at h6
  exact h6

end Rot

/-- the matrix of the rotation on the points of `H` -/
noncomputable def AH (k : ℕ) (H : Finset (La Q)) : Matrix H H ℝ := (mono (th Q k) (eps Q k)).submatrix Subtype.val Subtype.val

theorem mem_St' {H : Finset (La Q)} {y : Q.G} : y ∈ St (rt H) ↔ ∀ a ∈ H, σr Q.cs y (pt a) = pt a := by
  rw [mem_St]
  exact ⟨fun h a ha => h a.1 (mem_rt.mpr ha), fun h a ha => h ⟨a, rt_sub H ha⟩ (mem_rt.mp ha)⟩

/-- the sum over the coset -/
theorem coset_sum (k : ℕ) {H : Finset (La Q)} (hH : H ∈ Ga Q) (hst : H = H.map (th Q k).toEmbedding) (j : ℕ) :
    ∑ z ∈ Zc k H, el (sM z) j = (St (rt H)).card * el (AH k H) j := by
  obtain ⟨z, hz⟩ := exists_Zc k hH
  have h1 : ∑ z ∈ Zc k H, el (sM z) j = ∑ y ∈ St (rt H), el (sM z * sM y) j := by
    symm
    refine Finset.sum_bij (fun y _ => z * y) (fun y hy => ?_) (fun a _ b _ h => mul_left_cancel h) (fun y hy => ⟨z⁻¹ * y, ?_, by simp⟩) (fun y _ => by rw [map_mul])
    · rw [mem_St'] at hy; rw [mem_Zc] at *; intro a ha
      rw [F16.Glue.geometricRepresentation_mul_apply, hy a ha, hz a ha]
    · rw [mem_St']; rw [mem_Zc] at *; intro a ha
      rw [F16.Glue.geometricRepresentation_mul_apply, hy a ha, ← hz a ha, F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [h1]
  let e : H ≃ rt H := Equiv.ofBijective (fun a => ⟨a.1.1, mem_rt.mpr a.2⟩) (by
    constructor
    · intro x y h; have h2 := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext h2)
    · rintro ⟨y, hy⟩; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy; exact ⟨⟨a, ha⟩, rfl⟩)
  have he : ∀ a : H, (e a).1 = a.1.1 := fun _ => rfl
  refine el_sum _ _ _ _ (fun s => ?_) j
  have h2 := face_sum (mem_Ga.mp hH) z ((AH k H).submatrix e.symm e.symm) (fun a => ?_) s
  · rw [h2]; congr 1
    rw [← Matrix.det_submatrix_equiv_self e.symm (1 + s • AH k H)]
    congr 1
    rw [Matrix.submatrix_add, Matrix.submatrix_smul]
    simp
  · obtain ⟨a, rfl⟩ := e.surjective a
    have h3 := mem_Zc.mp hz a.1 a.2
    rw [← e.sum_comp]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, AH, mono, Matrix.of_apply, ite_smul, zero_smul, he]
    rw [Finset.sum_eq_single (⟨th Q k a.1, st_mem hst a.2⟩ : H)]
    · rw [ite_eq_left rfl]; exact h3
    · intro b _ hb; rw [ite_eq_right]; intro h; exact hb (Subtype.ext h)
    · intro h; exact absurd (mem_univ _) h

/-- the number of cycles that meet a set of roots -/
noncomputable def oH (k : ℕ) (H : Finset (La Q)) : ℕ := (H.image (LCTRO.orbit (th Q k))).card

theorem orb_iff {V : Type} [Fintype V] (p : Equiv.Perm V) (x y : V) : LCTRO.orbit p x = LCTRO.orbit p y ↔ p.SameCycle x y := by
  constructor
  · intro h
    have := Finset.ext_iff.mp h y
    simp only [LCTRO.orbit, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.mpr (Equiv.Perm.SameCycle.refl _ _)
  · intro h; ext z; simp only [LCTRO.orbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem oc_eq {k : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)} (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) (H : Finset (La Q)) (u : Q.G)
    (h : Ph (rt H) u = (Ph (rt H) u).map g.toEmbedding) : oc g (Ph (rt H) u) = oH k H := by
  have hpow : ∀ (n : ℕ) v, rv ((g ^ n) v) = (th Q k ^ n) (rv v) := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, g_rv hg, ih, pow_succ', Equiv.Perm.mul_apply]
  have hm : ∀ (n : ℕ), ∀ v ∈ Ph (rt H) u, (g ^ n) v ∈ Ph (rt H) u := by
    intro n v hv
    induction n with
    | zero => exact hv
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact h.symm ▸ Finset.mem_map_of_mem g.toEmbedding ih
  have hinj : ∀ v ∈ Ph (rt H) u, ∀ v' ∈ Ph (rt H) u, rv v = rv v' → v = v' := by
    intro v hv v' hv' e
    refine vt_ext (congrArg Subtype.val e) ?_
    rw [(mem_Ph'.mp hv).2, (mem_Ph'.mp hv').2, e]
  have himg : H = (Ph (rt H) u).image rv := by
    ext a; rw [Finset.mem_image]
    constructor
    · intro ha; obtain ⟨v, h1, h2⟩ := exists_vt a u; exact ⟨v, mem_Ph'.mpr ⟨h1 ▸ ha, h1 ▸ h2⟩, h1⟩
    · rintro ⟨v, hv, rfl⟩; exact (mem_Ph'.mp hv).1
  unfold oc oH
  conv_rhs => rw [himg, Finset.image_image]
  have hk := card_image_kernel (Ph (rt H) u) (LCTRO.orbit g) (LCTRO.orbit (th Q k) ∘ rv) fun v hv v' hv' => ?_
  · convert hk
  rw [Function.comp_apply, Function.comp_apply, orb_iff, orb_iff]
  constructor
  · intro h1
    obtain ⟨n, _, hn⟩ := h1.exists_pow_eq'
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← hn, hpow]
  · intro h1
    obtain ⟨n, _, hn⟩ := h1.exists_pow_eq'
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    exact hinj _ (hm n v hv) _ hv' (by rw [hpow]; exact hn)

/-- the faces fixed by `w R^k`, in terms of `u` -/
theorem fixed_sum {k : ℕ} {w : Q.G} {g : Equiv.Perm (LTJ.Vt Q)} (hg : ∀ v, (g v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) :
    ∑ s ∈ fixedG (LTJ.Xc Q) g, (-1 : ℝ) ^ oc g s = ∑ H ∈ (Ga Q).filter (fun H => H = H.map (th Q k).toEmbedding),
      (-1 : ℝ) ^ oH k H * ((univ.filter fun u : Q.G => u⁻¹ * w * u ∈ Zc k H).card / (St (rt H)).card) := by
  let rs : Finset (LTJ.Vt Q) → Finset (La Q) := fun s => s.image rv
  have hrs : ∀ H u, rs (Ph (rt H) u) = H := by
    intro H u; ext a; simp only [rs]; rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (mem_Ph'.mp hv).1
    · intro ha; obtain ⟨v, h1, h2⟩ := exists_vt a u; exact ⟨v, mem_Ph'.mpr ⟨h1 ▸ ha, h1 ▸ h2⟩, h1⟩
  have hdata : ∀ s ∈ fixedG (LTJ.Xc Q) g, ∃ H ∈ Ga Q, ∃ u, s = Ph (rt H) u := by
    intro s hs
    obtain ⟨h1, _⟩ := mem_fixedG.mp hs
    obtain ⟨f, hf, u, rfl⟩ := mem_Xc.mp h1
    have hfa := (RT.gamma_iff.mp hf).1
    have e : rt (f.subtype (· ∈ aPos Q.cs) : Finset (La Q)) = f := by
      unfold rt; rw [Finset.subtype_map]; exact Finset.filter_eq_self.mpr fun a ha => hfa ha
    exact ⟨_, mem_Ga.mpr (by rw [e]; exact hf), u, by rw [e]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := rs) (t := (Ga Q).filter (fun H => H = H.map (th Q k).toEmbedding)) ?_]
  · refine Finset.sum_congr rfl fun H hH => ?_
    obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH
    set U : Finset Q.G := univ.filter fun u : Q.G => u⁻¹ * w * u ∈ Zc k H with hU
    have hUi : ∀ u, u ∈ U ↔ Ph (rt H) u = (Ph (rt H) u).map g.toEmbedding := fun u => by
      rw [fixed_iff' hg, hU, Finset.mem_filter]; exact ⟨fun h => ⟨hH2, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    have hset : (fixedG (LTJ.Xc Q) g).filter (fun s => rs s = H) = U.image (Ph (rt H)) := by
      ext s
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨H', _, u, rfl⟩ := hdata s h3
        rw [hrs] at h4; subst h4
        exact ⟨u, (hUi u).mpr (mem_fixedG.mp h3).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨mem_fixedG.mpr ⟨mem_Xc.mpr ⟨_, mem_Ga.mp hH1, u, rfl⟩, (hUi u).mp hu⟩, hrs H u⟩
    have hPh : ∀ u v, Ph (rt H) v = Ph (rt H) u ↔ u⁻¹ * v ∈ St (rt H) := fun u v => by
      rw [Ph_eq_iff (rt_sub H), mem_St]
    have hcard : U.card = (U.image (Ph (rt H))).card * (St (rt H)).card := by
      rw [Finset.card_eq_sum_card_image (Ph (rt H)) U, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      symm
      refine Finset.card_bij (fun y _ => u * y) (fun y hy => ?_) (fun a _ b _ h => mul_left_cancel h) (fun v hv => ⟨u⁻¹ * v, ?_, by simp⟩)
      · have h5 : Ph (rt H) (u * y) = Ph (rt H) u := (hPh u (u * y)).mpr (by simpa using hy)
        rw [Finset.mem_filter, hUi, h5]; exact ⟨(hUi u).mp hu, rfl⟩
      · exact (hPh u v).mp (Finset.mem_filter.mp hv).2
    have hne : ((St (rt H)).card : ℝ) ≠ 0 := by
      have : (St (rt H)).Nonempty := ⟨1, mem_St.mpr fun a _ => F16.Glue.geometricRepresentation_one_apply _ _⟩
      exact_mod_cast (Finset.card_pos.mpr this).ne'
    rw [hset, Finset.sum_congr rfl (g := fun _ => (-1 : ℝ) ^ oH k H) fun s hs => ?_, Finset.sum_const, nsmul_eq_mul, hcard]
    · push_cast; rw [mul_div_assoc, div_self hne, mul_one, mul_comm]
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      rw [oc_eq hg H u ((hUi u).mp hu)]
  · intro s hs
    obtain ⟨H, hH, u, rfl⟩ := hdata s hs
    rw [hrs, Finset.mem_filter]
    exact ⟨hH, ((fixed_iff' hg H u).mp (mem_fixedG.mp hs).2).1⟩

/-- **all faces**: the weighted sum over the group -/
theorem group_sum (k j : ℕ) (g : Q.G → Equiv.Perm (LTJ.Vt Q)) (hg : ∀ w v, (g w v).1 = (Rx Q.chi)^[k] (act Q.cs w v.1)) :
    ∑ w, el (sM w) j * ∑ s ∈ fixedG (LTJ.Xc Q) (g w), (-1 : ℝ) ^ oc (g w) s =
      Fintype.card Q.G * ∑ H ∈ (Ga Q).filter (fun H => H = H.map (th Q k).toEmbedding), (-1 : ℝ) ^ oH k H * el (AH k H) j := by
  simp_rw [fun w => fixed_sum (hg w), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H hH => ?_
  obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH
  have hne : ((St (rt H)).card : ℝ) ≠ 0 := by
    have : (St (rt H)).Nonempty := ⟨1, mem_St.mpr fun a _ => F16.Glue.geometricRepresentation_one_apply _ _⟩
    exact_mod_cast (Finset.card_pos.mpr this).ne'
  have h1 : ∑ w : Q.G, el (sM w) j * ((univ.filter fun u : Q.G => u⁻¹ * w * u ∈ Zc k H).card : ℝ) = Fintype.card Q.G * ((St (rt H)).card * el (AH k H) j) := by
    rw [← coset_sum k hH1 hH2 j]
    have h2 : ∀ w : Q.G, el (sM w) j * ((univ.filter fun u : Q.G => u⁻¹ * w * u ∈ Zc k H).card : ℝ) = ∑ u : Q.G, if u⁻¹ * w * u ∈ Zc k H then el (sM w) j else 0 := by
      intro w; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun w _ => h2 w, Finset.sum_comm]
    have h3 : ∀ u : Q.G, (∑ w : Q.G, if u⁻¹ * w * u ∈ Zc k H then el (sM w) j else 0) = ∑ z ∈ Zc k H, el (sM z) j := by
      intro u
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun w _ => u⁻¹ * w * u) (fun w hw => (Finset.mem_filter.mp hw).2) (fun a _ b _ h => by simpa using h)
        (fun z hz => ⟨u * z * u⁻¹, Finset.mem_filter.mpr ⟨mem_univ _, by convert hz using 1; group⟩, by group⟩) (fun w _ => ?_)
      have := el_conj u⁻¹ w j; rw [inv_inv] at this; exact this.symm
    rw [Finset.sum_congr rfl fun u _ => h3 u, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  calc _ = (-1 : ℝ) ^ oH k H / (St (rt H)).card * ∑ w : Q.G, el (sM w) j * ((univ.filter fun u : Q.G => u⁻¹ * w * u ∈ Zc k H).card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by rw [h1]; field_simp

end VI96
end

section
/-! # Signs: the product of the signs on a stable set is a power of the root of 1; the sum over pairs of faces -/
namespace VI96
open Finset F16 F18 F48 Conj86 RT Matrix
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ7 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

variable {Q : F18.CoxFactor}

/-- the root of 1 of `R^k` -/
noncomputable def mu (Q : F18.CoxFactor) (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))

theorem level_step (k : ℕ) (a : La Q) : lvl Q.chi a.1 + 2 * k = (Q.chi.order + 2) * ((lvl Q.chi a.1 + 2 * k) / (Q.chi.order + 2)) + lvl Q.chi (th Q k a).1 := by
  obtain ⟨h1, h2⟩ := exists_lv' (RT.lvQ Q) a.2
  obtain ⟨h3, h4⟩ := exists_lv' (RT.lvQ Q) (th Q k a).2
  have h5 := F47.Shared.lev_iterate Q.cs Q.chi (F56.Base.levelsL1_47 Q) (by omega) h2 k
  have h6 : (lvl Q.chi a.1 + 2 * k) % (Q.chi.order + 2) < Q.chi.order + 2 := Nat.mod_lt _ (by omega)
  have h7 := Levels.lev_unique Q.cs Q.chi (RT.lvQ Q) (by omega) (by omega) h5 h4
  rw [← h7, Nat.div_add_mod]

/-- **the sign law** -/
theorem prod_eps (k : ℕ) {f : Finset (La Q)} (hf : f = f.map (th Q k).toEmbedding) : ((∏ a ∈ f, eps Q k a : ℝ) : ℂ) = mu Q k ^ f.card := by
  have h1 : ∑ a ∈ f, lvl Q.chi (th Q k a).1 = ∑ a ∈ f, lvl Q.chi a.1 := by
    conv_rhs => rw [hf, Finset.sum_map]
    rfl
  have h2 := Finset.sum_congr rfl fun a (_ : a ∈ f) => level_step k a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h2
  set q := ∑ a ∈ f, (lvl Q.chi a.1 + 2 * k) / (Q.chi.order + 2)
  have h3 : f.card * (2 * k) = (Q.chi.order + 2) * q := by omega
  have h4 : (∏ a ∈ f, eps Q k a : ℝ) = (-1) ^ q := by unfold eps; rw [Finset.prod_pow_eq_pow_sum]
  rw [h4, mu, ← Complex.exp_nat_mul]
  have h5 : ((Q.chi.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : Q.chi.order + 2 ≠ 0)
  have h6 : (f.card : ℂ) * (2 * k) = (Q.chi.order + 2) * q := by exact_mod_cast h3
  have h7 : (f.card : ℂ) * (2 * Real.pi * Complex.I * k / (Q.chi.order + 2)) = q * (Real.pi * Complex.I) := by
    field_simp; linear_combination h6
  rw [h7, Complex.exp_nat_mul, Complex.exp_pi_mul_I]; push_cast; rfl

/-- the coefficient for one face `H` -/
theorem el_AH (k j : ℕ) (H : Finset (La Q)) : ((el (AH k H) j : ℝ) : ℂ) =
    mu Q k ^ j * ∑ f ∈ (H.powersetCard j).filter (fun f => f = f.map (th Q k).toEmbedding), (-1 : ℂ) ^ (j + oH k f) := by
  rw [AH, el_sub, Finset.mul_sum, Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hc := (Finset.mem_powersetCard.mp hf).2
  have hm := minor_mono (th Q k) (eps Q k) f
  have e : ((mono (th Q k) (eps Q k)).submatrix (Subtype.val : f → La Q) (Subtype.val : f → La Q)).det =
      if f = f.map (th Q k).toEmbedding then (-1 : ℝ) ^ (f.card + oH k f) * ∏ a ∈ f, eps Q k a else 0 := by
    unfold oH; convert hm
  rw [e]
  by_cases h : f = f.map (th Q k).toEmbedding
  · rw [ite_eq_left h, ite_eq_left h]
    push_cast
    have := prod_eps k h
    push_cast at this
    rw [this, hc]; ring
  · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero]

/-- the alternating number of the pairs `f ⊆ H` of faces fixed by `R^k`, `|f| = j` -/
noncomputable def TT (Q : F18.CoxFactor) (k j : ℕ) : ℤ :=
  ∑ f ∈ (Ga Q).filter (fun f => f.card = j ∧ f = f.map (th Q k).toEmbedding), ∑ H ∈ (Ga Q).filter (fun H => f ⊆ H ∧ H = H.map (th Q k).toEmbedding),
    (-1) ^ (Fintype.card Q.B + j + oH k H + oH k f)

theorem Ga_down {H f : Finset (La Q)} (hH : H ∈ Ga Q) (h : f ⊆ H) : f ∈ Ga Q := by
  rw [mem_Ga] at *
  exact (F16.CpfApi.gammaC_isComplex Q.cs Q.chi).2 _ hH _ (Finset.map_subset_map.mpr h)

/-- **the mean over the group**: `(1/|W|) ∑_w tr(Λ^j w) (-1)^n ∑_{F fixed by w R^k} (-1)^(orbits)` = `μ^j` times the sum over the pairs of faces -/
theorem group_TT (k j : ℕ) (g : Q.G → Equiv.Perm (LTJ.Vt Q)) (hg : ∀ w v, (g w v).1 = (F16.Rx Q.chi)^[k] (act Q.cs w v.1)) :
    ∑ w, ((el (sM w) j : ℝ) : ℂ) * ((-1) ^ Fintype.card Q.B * ∑ s ∈ fixedG (LTJ.Xc Q) (g w), (-1 : ℂ) ^ oc (g w) s) =
      Fintype.card Q.G * (mu Q k ^ j * TT Q k j) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (group_sum k j g hg)
  push_cast at h
  have h1 : ∑ w, ((el (sM w) j : ℝ) : ℂ) * ((-1) ^ Fintype.card Q.B * ∑ s ∈ fixedG (LTJ.Xc Q) (g w), (-1 : ℂ) ^ oc (g w) s) =
      (-1) ^ Fintype.card Q.B * ∑ w, ((el (sM w) j : ℝ) : ℂ) * ∑ s ∈ fixedG (LTJ.Xc Q) (g w), (-1 : ℂ) ^ oc (g w) s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  rw [h1, h, mul_left_comm]; congr 1
  have h2 : ∀ H, (-1 : ℂ) ^ oH k H * ((el (AH k H) j : ℝ) : ℂ) = mu Q k ^ j * ∑ f ∈ (H.powersetCard j).filter (fun f => f = f.map (th Q k).toEmbedding), (-1 : ℂ) ^ (j + oH k H + oH k f) := by
    intro H; rw [el_AH, mul_left_comm]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  rw [Finset.sum_congr rfl fun H _ => h2 H, ← Finset.mul_sum, mul_left_comm]; congr 1
  unfold TT; push_cast
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := (Ga Q).filter (fun f => f.card = j ∧ f = f.map (th Q k).toEmbedding)) (s' := fun f => (Ga Q).filter (fun H => f ⊆ H ∧ H = H.map (th Q k).toEmbedding))]
  · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun H _ => by ring
  · intro H f
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨⟨h1, h3, h2⟩, Ga_down h1 h3, h4, h5⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨⟨h1, h3⟩, ⟨h2, h5⟩, h6⟩

end VI96
end

section
/-! # The Hom_W side: `q`-Kirkman numbers at the root of 1 -/
namespace VI96
open Finset F16 F18 F48 Conj86 RT Matrix
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ8 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _
local notation "σr" => F16.CoxeterSystem.geometricRepresentation

section Rev
variable {V : Type} [Fintype V] [DecidableEq V]

theorem el_rev {M M' : Matrix V V ℝ} (h : M' * M = 1) {j : ℕ} (hj : j ≤ Fintype.card V) : el M' (Fintype.card V - j) * M.det = el M j := by
  set n := Fintype.card V with hn
  have key : pol M' * Polynomial.C M.det = ∑ i ∈ Finset.range (n + 1), Polynomial.C (el M i) * Polynomial.X ^ (n - i) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {0}ᶜ) (fun s hs => ?_) (Set.finite_singleton (0 : ℝ)).infinite_compl)
    have hs0 : s ≠ 0 := hs
    change Polynomial.eval s _ = Polynomial.eval s _
    rw [Polynomial.eval_mul, Polynomial.eval_C, pol_eval, ← Matrix.det_mul, Matrix.add_mul, Matrix.smul_mul, h, Matrix.one_mul, Polynomial.eval_finsetSum]
    have h1 : M + s • (1 : Matrix V V ℝ) = s • (1 + s⁻¹ • M) := by rw [smul_add, smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
    rw [h1, Matrix.det_smul, det_el, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hn, ← Nat.sub_add_cancel hi', pow_add, Nat.add_sub_cancel, inv_pow]
    field_simp
  have h2 := congrArg (fun p => Polynomial.coeff p (n - j)) key
  simp only [Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h2
  rw [← el_pol, Finset.sum_eq_single j] at h2
  · rw [h2, ite_eq_left rfl, mul_one]
  · intro i hi hij
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem el_map (M : Matrix V V ℝ) (j : ℕ) : el (M.map (algebraMap ℝ ℂ)) j = ((el M j : ℝ) : ℂ) := by
  rw [el_minors, el_minors, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact ((algebraMap ℝ ℂ).map_det (M.submatrix (Subtype.val : s → V) (Subtype.val : s → V))).symm
end Rev

variable (Q : F18.CoxFactor)

/-- the geometric representation in the coordinates `Fin n` -/
noncomputable def rF : Q.G →* Matrix (Fin (Fintype.card Q.B)) (Fin (Fintype.card Q.B)) ℝ where
  toFun w := (sM w).submatrix (Fintype.equivFin Q.B).symm (Fintype.equivFin Q.B).symm
  map_one' := by rw [map_one, Matrix.submatrix_one_equiv]
  map_mul' a b := by rw [map_mul, Matrix.submatrix_mul_equiv]

theorem el_rF (w : Q.G) (j : ℕ) : el (rF Q w) j = el (sM w) j := by
  refine el_congr (fun s => ?_) j
  rw [← Matrix.det_submatrix_equiv_self (Fintype.equivFin Q.B).symm (1 + s • sM w)]
  congr 1
  rw [Matrix.submatrix_add, Matrix.submatrix_smul]
  simp [rF]

theorem det_sq (w : Q.G) : (rF Q w).det * (rF Q w).det = 1 := by
  have h1 : (rF Q w).det ^ Nat.card Q.G = 1 := by rw [← Matrix.det_pow, ← map_pow, pow_card_eq_one', map_one, Matrix.det_one]
  have h2 : ((rF Q w).det * (rF Q w).det) ^ Nat.card Q.G = 1 := by rw [mul_pow, h1, one_mul]
  exact (pow_eq_one_iff_of_nonneg (mul_self_nonneg _) Nat.card_pos.ne').mp h2

/-- the eigenspace in coordinates -/
theorem eig_rF (w : Q.G) (q : ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ((rF Q w).map (algebraMap ℝ ℂ)) - q • (1 : Module.End ℂ _))) = RT.eigD Q.cs w q := by
  let b : Module.Basis (Fin (Fintype.card Q.B)) ℝ (Q.B →₀ ℝ) := Finsupp.basisSingleOne.reindex (Fintype.equivFin Q.B)
  let bc := Algebra.TensorProduct.basis ℂ b
  set T := LinearMap.baseChange ℂ (σr Q.cs w) with hT
  have hM : LinearMap.toMatrix bc bc T = (rF Q w).map (algebraMap ℝ ℂ) := by
    refine (LinearMap.toMatrix_baseChange ℂ (σr Q.cs w) b b).trans ?_
    congr 1
    ext i j
    simp [b, rF, sM, LinearMap.toMatrix_apply]
  have hE : ∀ x, bc.equivFun (T x) = Matrix.toLin' ((rF Q w).map (algebraMap ℝ ℂ)) (bc.equivFun x) := by
    intro x
    rw [← hM, Matrix.toLin'_apply]
    exact (LinearMap.toMatrix_mulVec_repr bc bc T x).symm
  have hk : (Module.End.eigenspace T q).map (bc.equivFun : _ →ₗ[ℂ] _) = LinearMap.ker (Matrix.toLin' ((rF Q w).map (algebraMap ℝ ℂ)) - q • (1 : Module.End ℂ _)) := by
    ext y
    obtain ⟨x, rfl⟩ := bc.equivFun.surjective y
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ← hE, ← map_smul, ← map_sub]
    constructor
    · rintro ⟨x', hx', h⟩
      have : x' = x := bc.equivFun.injective h
      subst this
      rw [Module.End.mem_eigenspace_iff.mp hx', sub_self, map_zero]
    · intro h
      have := (LinearEquiv.map_eq_zero_iff _).mp h
      exact ⟨x, Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp this), rfl⟩
  rw [← hk]
  exact LinearEquiv.finrank_map_eq bc.equivFun _

/-! ### The two representations -/

/-- `Λ^j V_ℂ` -/
noncomputable def extR (j : ℕ) : Representation ℂ Q.G (⋀[ℂ]^j (Fin (Fintype.card Q.B) → ℂ)) where
  toFun w := exteriorPower.map j (Matrix.toLin' ((rF Q w).map (algebraMap ℝ ℂ)))
  map_one' := by
    rw [map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one, exteriorPower.map_id]; rfl
  map_mul' a b := by
    rw [map_mul, Matrix.map_mul, Matrix.toLin'_mul, exteriorPower.map_comp]; rfl

theorem extR_char (j : ℕ) (w : Q.G) : (extR Q j).character w = ((el (sM w) j : ℝ) : ℂ) := by
  rw [← el_rF, ← el_map, ← trace_ext]; rfl

section Poly
variable {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ)
open MvPolynomial FCKOSZ

theorem pact_one : pact ρ 1 = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [pact_X, inv_one, map_one, comb, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.one_apply, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pact_mul (a b : G) : pact ρ (a * b) = (pact ρ a).comp (pact ρ b) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, pact_X, pact_X, _root_.mul_inv_rev, map_mul]
  unfold comb
  rw [map_sum]
  simp_rw [map_mul, pact_X, MvPolynomial.algHom_C]
  unfold comb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, Matrix.mul_apply, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, map_mul, map_mul]
  simp only [MvPolynomial.algebraMap_eq]; ring

variable (I : Ideal (MvPolynomial (Fin n) ℂ)) (h : ∀ g, I ≤ I.comap (pact ρ g))

/-- the part of degree `d` of `ℂ[V]/I`, as a representation -/
noncomputable def pieR (d : ℕ) : Representation ℂ G (piece I d) where
  toFun g := (act (pact ρ g) I (h g)).toLinearMap.restrict (act_piece (pact_graded ρ g) I (h g) d)
  map_one' := by
    ext ⟨x, hx⟩
    obtain ⟨f, _, rfl⟩ := mem_piece.1 hx
    change Ideal.Quotient.mk I (pact ρ 1 f) = Ideal.Quotient.mk I f
    rw [pact_one]; rfl
  map_mul' a b := by
    ext ⟨x, hx⟩
    obtain ⟨f, _, rfl⟩ := mem_piece.1 hx
    change Ideal.Quotient.mk I (pact ρ (a * b) f) = Ideal.Quotient.mk I (pact ρ a (pact ρ b f))
    rw [pact_mul]; rfl

theorem pieR_char (d : ℕ) (g : G) : (pieR ρ I h d).character g = gtr (pact_graded ρ g) I (h g) d := rfl
end Poly

end VI96
end

section
/-! # The formula with the pairs of fixed faces -/
namespace VI96
open Finset F16 F18 F48 Conj86 RT Matrix
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ9 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _
open FCKOSZ

/-- the ideal `(Θ)` -/
noncomputable abbrev Id {n : ℕ} (θ : Fin n → MvPolynomial (Fin n) ℂ) : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range θ)

/-- `f_i(q) = ∑_d dim Hom_W(Λ^(n-i) V, (ℂ[V]/(Θ))_d) q^d` -/
noncomputable def kirk (Q : F18.CoxFactor) (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ)
    (h : ∀ g, Id θ ≤ (Id θ).comap (pact (rF Q) g)) (i : ℕ) (q : ℂ) : ℂ :=
  ∑ᶠ d : ℕ, (Module.finrank ℂ (Representation.IntertwiningMap (extR Q (Fintype.card Q.B - i)) (pieR (rF Q) (Id θ) h d)) : ℂ) * q ^ d

/-- a system of parameters of degree `h + 1` whose span is a copy of the coordinates -/
structure Par1 (Q : F18.CoxFactor) (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ) : Prop where
  hom : ∀ i, (θ i).IsHomogeneous (Q.chi.order + 1)
  reg : IsReg θ
  dual : IsDual (rF Q) θ

theorem mu_pow (Q : F18.CoxFactor) (k : ℕ) : mu Q k ^ (Q.chi.order + 1 + 1) = 1 := by
  rw [mu, ← Complex.exp_nat_mul]
  have h5 : ((Q.chi.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : Q.chi.order + 2 ≠ 0)
  have : ((Q.chi.order + 1 + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * k / (Q.chi.order + 2)) = k * (2 * Real.pi * Complex.I) := by
    push_cast; rw [show (Q.chi.order : ℂ) + 1 + 1 = Q.chi.order + 2 by ring]; field_simp
  rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

theorem mu_ne (Q : F18.CoxFactor) (k : ℕ) : mu Q k ≠ 0 := Complex.exp_ne_zero _

/-- **the formula**: `T_i(k) = μ^(n-i) f_i(μ)` -/
theorem TT_kirk (Q : F18.CoxFactor) (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ) (hθ : Par1 Q θ) :
    ∃ h : ∀ g, Id θ ≤ (Id θ).comap (pact (rF Q) g), ∀ k i, i ≤ Fintype.card Q.B →
      (TT Q k i : ℂ) = mu Q k ^ (Fintype.card Q.B - i) * kirk Q θ h i (mu Q k) := by
  obtain ⟨hvan, h, hK⟩ := koszulP Q.G (Fintype.card Q.B) (rF Q) (Q.chi.order + 1) (by omega) θ hθ.hom hθ.reg hθ.dual
  refine ⟨h, fun k i hi => ?_⟩
  set q := mu Q k with hq
  have hq0 : q ≠ 0 := mu_ne Q k
  have hW : (Nat.card Q.G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  -- the dimension by characters
  have h1 : ∀ d, (Module.finrank ℂ (Representation.IntertwiningMap (extR Q ((Fintype.card Q.B) - i)) (pieR (rF Q) (Id θ) h d)) : ℂ) =
      (Nat.card Q.G : ℂ)⁻¹ * ∑ w : Q.G, gtr (pact_graded (rF Q) w) (Id θ) (h w) d * ((el (sM w⁻¹) ((Fintype.card Q.B) - i) : ℝ) : ℂ) := by
    intro d
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [pieR_char, extR_char]
  have h2 : kirk Q θ h i q = ∑ d ∈ Finset.range ((Fintype.card Q.B) * (Q.chi.order + 1 - 1) + 1),
      (Module.finrank ℂ (Representation.IntertwiningMap (extR Q ((Fintype.card Q.B) - i)) (pieR (rF Q) (Id θ) h d)) : ℂ) * q ^ d := by
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    by_contra hd'
    rw [Finset.mem_coe, Finset.mem_range] at hd'
    have h3 := hvan d (by omega)
    apply hd
    have : Subsingleton (piece (Id θ) d) := by rw [h3]; infer_instance
    have h4 : Subsingleton (Representation.IntertwiningMap (extR Q ((Fintype.card Q.B) - i)) (pieR (rF Q) (Id θ) h d)) :=
      ⟨fun a b => Representation.IntertwiningMap.ext (LinearMap.ext fun x => Subsingleton.elim _ _)⟩
    change (Module.finrank ℂ (Representation.IntertwiningMap (extR Q ((Fintype.card Q.B) - i)) (pieR (rF Q) (Id θ) h d)) : ℂ) * q ^ d = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]
  -- the traces on the homology
  choose g hg using fun w => (RT.conj86 Q (C86.nc Q.irr Q.chi) k w).1
  have h3 : ∀ w, q ^ (Fintype.card Q.B) * ((rF Q w).det : ℂ) * ∑ d ∈ Finset.range ((Fintype.card Q.B) * (Q.chi.order + 1 - 1) + 1), gtr (pact_graded (rF Q) w) (Id θ) (h w) d * q ^ d =
      (-1) ^ (Fintype.card Q.B) * ∑ s ∈ fixedG (LTJ.Xc Q) (g w), (-1 : ℂ) ^ oc (g w) s := by
    intro w
    have e : Matrix.toLin' ((rF Q w).map (algebraMap ℝ ℂ) - q • 1) = Matrix.toLin' ((rF Q w).map (algebraMap ℝ ℂ)) - q • (1 : Module.End ℂ _) := by
      rw [map_sub, map_smul, Matrix.toLin'_one]; rfl
    rw [hK w q (mu_pow Q k), e, eig_rF]
    obtain ⟨⟨φ, hφ⟩, hall⟩ := (RT.conj86 Q (C86.nc Q.irr Q.chi) k w).2 (g w) (hg w)
    have h4 := hall φ hφ
    have haut := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q w)
    rw [RT.trace_fixed Q (g w) (fun s hs => (map_iff haut (hg w) s).mpr hs) φ hφ] at h4
    have h5 := congrArg (fun x : ℚ => (x : ℂ)) h4
    push_cast at h5
    rw [h5]
    congr 2
    push_cast; ring
  have h6 := group_TT k i g hg
  have h7 : ∀ w, ((el (sM w) i : ℝ) : ℂ) * ((-1) ^ (Fintype.card Q.B) * ∑ s ∈ fixedG (LTJ.Xc Q) (g w), (-1 : ℂ) ^ oc (g w) s) =
      q ^ (Fintype.card Q.B) * ∑ d ∈ Finset.range ((Fintype.card Q.B) * (Q.chi.order + 1 - 1) + 1), gtr (pact_graded (rF Q) w) (Id θ) (h w) d * ((el (sM w⁻¹) ((Fintype.card Q.B) - i) : ℝ) : ℂ) * q ^ d := by
    intro w
    rw [← h3 w]
    have h8 : rF Q w⁻¹ * rF Q w = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h9 := el_rev h8 (j := i) (by rw [Fintype.card_fin]; exact hi)
    rw [Fintype.card_fin, el_rF, el_rF] at h9
    have h10 : ((el (sM w) i : ℝ) : ℂ) * ((rF Q w).det : ℂ) = ((el (sM w⁻¹) ((Fintype.card Q.B) - i) : ℝ) : ℂ) := by
      rw [← h9]; push_cast
      have := congrArg (fun x : ℝ => (x : ℂ)) (det_sq Q w)
      push_cast at this
      rw [mul_assoc, this, mul_one]
    rw [← h10, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [Finset.sum_congr rfl fun w _ => h7 w, ← Finset.mul_sum, Finset.sum_comm] at h6
  have h11 : q ^ (Fintype.card Q.B) * kirk Q θ h i q = q ^ i * TT Q k i := by
    have h12 : (Nat.card Q.G : ℂ) * kirk Q θ h i q = ∑ d ∈ Finset.range ((Fintype.card Q.B) * (Q.chi.order + 1 - 1) + 1), ∑ w : Q.G,
        gtr (pact_graded (rF Q) w) (Id θ) (h w) d * ((el (sM w⁻¹) ((Fintype.card Q.B) - i) : ℝ) : ℂ) * q ^ d := by
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [h1, ← Finset.sum_mul, ← mul_assoc, mul_inv_cancel_left₀ hW]
    have h14 : Fintype.card Q.G = Nat.card Q.G := Fintype.card_eq_nat_card
    rw [← h12, h14] at h6
    apply mul_left_cancel₀ hW
    rw [← h6]; ring
  have h13 : q ^ (Fintype.card Q.B) = q ^ i * q ^ ((Fintype.card Q.B) - i) := by rw [← pow_add]; congr 1; omega
  rw [h13, mul_assoc] at h11
  exact (mul_left_cancel₀ (pow_ne_zero _ hq0) h11).symm

end VI96
end

section
/-! # A retract of a complex without homology in degree `k` has no homology in degree `k` -/
namespace VI96
open Finset

section Retract
variable {V V' : Type} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V']

theorem bd_apply (X : Finset (Finset V)) (k : ℕ) (b : LCTRO.Fc V X (k + 1) → ℚ) (τ : LCTRO.Fc V X k) :
    LCTRO.bd V X k b τ = ∑ σ : LCTRO.Fc V X (k + 1), LCTRO.bcoef σ.1 τ.1 * b σ := rfl

theorem sub_iff (X : Finset (Finset V)) (k : ℕ) : Subsingleton (LCTRO.H V X k) ↔ ∀ z ∈ LCTRO.Z V X k, z ∈ LCTRO.B V X k := by
  unfold LCTRO.H
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.1 z.2⟩

/-- the coefficient does not change under a map that keeps the order on `s` -/
theorem bcoef_image (f : V → V') (s τ : Finset V) (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b) (hτ : τ ⊆ s) :
    LCTRO.bcoef (s.image f) (τ.image f) = LCTRO.bcoef s τ := by
  classical
  have hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := by
    intro a ha b hb h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd h (hf a ha b hb h1).ne
    · exact h1
    · exact absurd h.symm (hf b hb a ha h1).ne
  have hlt : ∀ a ∈ s, ∀ b ∈ s, f a < f b ↔ a < b := by
    intro a ha b hb
    refine ⟨fun h => ?_, hf a ha b hb⟩
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (hf b hb a ha h1)) (lt_irrefl _)
  have hc1 : (s.image f).card = s.card := Finset.card_image_of_injOn fun a ha b hb h => hinj a ha b hb h
  have hc2 : (τ.image f).card = τ.card := Finset.card_image_of_injOn fun a ha b hb h => hinj a (hτ ha) b (hτ hb) h
  unfold LCTRO.bcoef
  rw [hc1, hc2]
  by_cases h : τ.card + 1 = s.card
  · rw [ite_eq_left ⟨Finset.image_subset_image hτ, h⟩, ite_eq_left ⟨hτ, h⟩]
    have hd : s.image f \ τ.image f = (s \ τ).image f := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, h2⟩; exact ⟨a, ⟨ha, fun h3 => h2 ⟨a, h3, rfl⟩⟩, rfl⟩
      · rintro ⟨a, ⟨ha, h2⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, h3⟩ => h2 (hinj b (hτ hb) a ha h3 ▸ hb)⟩
    rw [hd, Finset.sum_image fun a ha b hb h => hinj a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 h]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (Finset.mem_sdiff.mp hx).1
    congr 1
    rw [Finset.filter_image, Finset.card_image_of_injOn fun a ha b hb h => hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h]
    congr 1
    exact Finset.filter_congr fun a ha => hlt a ha x hx'
  · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right (fun h' => h h'.2)]

theorem bcoef_zero {s τ : Finset V} (h : ¬ τ ⊆ s) : LCTRO.bcoef s τ = 0 := by
  unfold LCTRO.bcoef; exact ite_eq_right fun h' => h h'.1

theorem bcoef_zero' {s τ : Finset V} (h : ¬ τ.card + 1 = s.card) : LCTRO.bcoef s τ = 0 := by
  unfold LCTRO.bcoef; exact ite_eq_right fun h' => h h'.2

variable (X : Finset (Finset V)) (Y : Finset (Finset V')) (i : V' → V) (r : V → V')

/-- the chain on `X` -/
noncomputable def up (k : ℕ) (z : LCTRO.Fc V' Y k → ℚ) : LCTRO.Fc V X k → ℚ := fun s => ∑ t, if s.1 = t.1.image i then z t else 0

/-- the chain on `Y` -/
noncomputable def down (k : ℕ) (b : LCTRO.Fc V X k → ℚ) : LCTRO.Fc V' Y k → ℚ := fun t => ∑ s, if s.1.image r = t.1 then b s else 0

variable {X Y i r}

theorem up_apply (k : ℕ) (z : LCTRO.Fc V' Y k → ℚ) (s : LCTRO.Fc V X k) : up X Y i k z s = ∑ t, if s.1 = t.1.image i then z t else 0 := rfl

theorem retract (hXc : LCTRO.IsCx X) (hri : ∀ a, r (i a) = a) (hi : StrictMono i) (hiX : ∀ t ∈ Y, t.image i ∈ X) (hrY : ∀ s ∈ X, s.image r ∈ Y)
    (hr : ∀ s ∈ X, ∀ a ∈ s, ∀ b ∈ s, a < b → r a < r b) (k : ℕ) (h : Subsingleton (LCTRO.H V X k)) : Subsingleton (LCTRO.H V' Y k) := by
  classical
  have hrinj : ∀ s ∈ X, ∀ a ∈ s, ∀ b ∈ s, r a = r b → a = b := by
    intro s hs a ha b hb h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd h (hr s hs a ha b hb h1).ne
    · exact h1
    · exact absurd h.symm (hr s hs b hb a ha h1).ne
  have hrcard : ∀ s ∈ X, ∀ τ ⊆ s, (τ.image r).card = τ.card := fun s hs τ hτ =>
    Finset.card_image_of_injOn fun a ha b hb h => hrinj s hs a (hτ ha) b (hτ hb) h
  have hricomp : ∀ t : Finset V', (t.image i).image r = t := fun t => by
    rw [Finset.image_image]; ext a; simp [hri]
  have hcardi : ∀ t : Finset V', (t.image i).card = t.card := fun t => Finset.card_image_of_injective _ hi.injective
  rw [sub_iff] at h ⊢
  intro z hz
  -- the image chain is a cycle
  have hup : up X Y i k z ∈ LCTRO.Z V X k := by
    cases k with
    | zero => exact Submodule.mem_top
    | succ k =>
      change LCTRO.bd V X k (up X Y i (k + 1) z) = 0
      have hz' : LCTRO.bd V' Y k z = 0 := hz
      funext τ
      rw [bd_apply]
      have e1 : ∀ s : LCTRO.Fc V X (k + 1), LCTRO.bcoef s.1 τ.1 * up X Y i (k + 1) z s = ∑ t : LCTRO.Fc V' Y (k + 1), if s.1 = t.1.image i then LCTRO.bcoef (t.1.image i) τ.1 * z t else 0 := by
        intro s; rw [up, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : s.1 = t.1.image i
        · rw [ite_eq_left h1, ite_eq_left h1, h1]
        · rw [ite_eq_right h1, ite_eq_right h1, mul_zero]
      rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_comm]
      have e2 : ∀ t : LCTRO.Fc V' Y (k + 1), (∑ s : LCTRO.Fc V X (k + 1), if s.1 = t.1.image i then LCTRO.bcoef (t.1.image i) τ.1 * z t else 0) = LCTRO.bcoef (t.1.image i) τ.1 * z t := by
        intro t
        refine (Finset.sum_eq_single (⟨t.1.image i, hiX _ t.2.1, by rw [hcardi]; exact t.2.2⟩ : LCTRO.Fc V X (k + 1)) ?_ ?_).trans ?_
        rotate_left 2
        · exact ite_eq_left rfl
        · intro s _ hs; exact ite_eq_right fun h1 => hs (Subtype.ext h1)
        · intro h1; exact absurd (@Finset.mem_univ _ (LCTRO.instFintypeFc _ _ _) _) h1
      rw [Finset.sum_congr rfl fun t _ => e2 t]
      by_cases h2 : ∃ t : Finset V', τ.1 ⊆ t.image i
      · obtain ⟨t0, ht0⟩ := h2
        have h3 : τ.1 = (τ.1.image r).image i := by
          ext a; simp only [Finset.mem_image]
          constructor
          · intro ha; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (ht0 ha); exact ⟨b, ⟨i b, ha, hri b⟩, rfl⟩
          · rintro ⟨b, ⟨a', ha', rfl⟩, rfl⟩
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (ht0 ha'); rw [hri]; exact ha'
        have h4 : ∑ t : LCTRO.Fc V' Y (k + 1), LCTRO.bcoef t.1 (τ.1.image r) * z t = 0 :=
          congrFun hz' ⟨τ.1.image r, hrY _ τ.2.1, by rw [hrcard _ τ.2.1 _ (Finset.Subset.refl _)]; exact τ.2.2⟩
        refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h4
        congr 1
        by_cases h5 : τ.1.image r ⊆ t.1
        · conv_lhs => rw [h3]
          exact bcoef_image i _ _ (fun a _ b _ hab => hi hab) h5
        · rw [bcoef_zero h5, bcoef_zero]
          intro h6; apply h5
          have := Finset.image_subset_image (f := r) h6
          rwa [hricomp] at this
      · refine Finset.sum_eq_zero fun t _ => ?_
        rw [bcoef_zero fun h3 => h2 ⟨t.1, h3⟩, zero_mul]
  obtain ⟨b, hb⟩ := h _ hup
  refine ⟨down X Y r (k + 1) b, ?_⟩
  funext τ'
  rw [bd_apply]
  -- down commutes with the boundary
  have e1 : ∀ t : LCTRO.Fc V' Y (k + 1), LCTRO.bcoef t.1 τ'.1 * down X Y r (k + 1) b t = ∑ s : LCTRO.Fc V X (k + 1), if s.1.image r = t.1 then LCTRO.bcoef (s.1.image r) τ'.1 * b s else 0 := by
    intro t; rw [down, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : s.1.image r = t.1
    · rw [ite_eq_left h1, ite_eq_left h1, h1]
    · rw [ite_eq_right h1, ite_eq_right h1, mul_zero]
  rw [Finset.sum_congr rfl fun t _ => e1 t, Finset.sum_comm]
  have e2 : ∀ s : LCTRO.Fc V X (k + 1), (∑ t : LCTRO.Fc V' Y (k + 1), if s.1.image r = t.1 then LCTRO.bcoef (s.1.image r) τ'.1 * b s else 0) = LCTRO.bcoef (s.1.image r) τ'.1 * b s := by
    intro s
    refine (Finset.sum_eq_single (⟨s.1.image r, hrY _ s.2.1, by rw [hrcard _ s.2.1 _ (Finset.Subset.refl _)]; exact s.2.2⟩ : LCTRO.Fc V' Y (k + 1)) ?_ ?_).trans ?_
    rotate_left 2
    · exact ite_eq_left rfl
    · intro t _ ht; exact ite_eq_right fun h1 => ht (Subtype.ext h1.symm)
    · intro h1; exact absurd (@Finset.mem_univ _ (LCTRO.instFintypeFc _ _ _) _) h1
  rw [Finset.sum_congr rfl fun s _ => e2 s]
  have e3 : ∀ s : LCTRO.Fc V X (k + 1), LCTRO.bcoef (s.1.image r) τ'.1 = ∑ τ : LCTRO.Fc V X k, if τ.1.image r = τ'.1 then LCTRO.bcoef s.1 τ.1 else 0 := by
    intro s
    by_cases h1 : τ'.1 ⊆ s.1.image r
    · set τ0 := s.1.filter fun a => r a ∈ τ'.1 with hτ0
      have h2 : τ0 ⊆ s.1 := Finset.filter_subset _ _
      have h3 : τ0.image r = τ'.1 := by
        ext a; rw [Finset.mem_image]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact (Finset.mem_filter.mp hc).2
        · intro ha; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (h1 ha); exact ⟨c, Finset.mem_filter.mpr ⟨hc, ha⟩, rfl⟩
      symm
      refine (Finset.sum_eq_single (⟨τ0, hXc _ s.2.1 _ h2, by rw [← hrcard _ s.2.1 _ h2, h3]; exact τ'.2.2⟩ : LCTRO.Fc V X k) ?_ ?_).trans ?_
      rotate_left 2
      · refine (ite_eq_left h3).trans ?_
        have h6 := bcoef_image r s.1 τ0 (hr _ s.2.1) h2
        rw [h3] at h6; exact h6.symm
      · intro τ _ hτ
        by_cases h4 : τ.1.image r = τ'.1
        · rw [ite_eq_left h4]
          refine bcoef_zero fun h5 => hτ (Subtype.ext ?_)
          refine Finset.eq_of_subset_of_card_le (fun a ha => Finset.mem_filter.mpr ⟨h5 ha, h4 ▸ Finset.mem_image_of_mem r ha⟩) ?_
          rw [← hrcard _ s.2.1 _ h2, h3]; exact (τ'.2.2.trans τ.2.2.symm).le
        · exact ite_eq_right h4
      · intro h1; exact absurd (@Finset.mem_univ _ (LCTRO.instFintypeFc _ _ _) _) h1
    · rw [bcoef_zero h1]
      symm
      refine Finset.sum_eq_zero fun τ _ => ?_
      by_cases h4 : τ.1.image r = τ'.1
      · rw [ite_eq_left h4]
        exact bcoef_zero fun h5 => h1 (h4 ▸ Finset.image_subset_image h5)
      · exact ite_eq_right h4
  simp_rw [e3, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e4 : ∀ τ : LCTRO.Fc V X k, (∑ s : LCTRO.Fc V X (k + 1), (if τ.1.image r = τ'.1 then LCTRO.bcoef s.1 τ.1 else 0) * b s) = if τ.1.image r = τ'.1 then up X Y i k z τ else 0 := by
    intro τ
    by_cases h4 : τ.1.image r = τ'.1
    · simp only [ite_eq_left h4]
      rw [← hb, bd_apply]
    · simp only [ite_eq_right h4, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun τ _ => e4 τ]
  -- down after up is the identity
  refine (Finset.sum_eq_single (⟨τ'.1.image i, hiX _ τ'.2.1, by rw [hcardi]; exact τ'.2.2⟩ : LCTRO.Fc V X k) ?_ ?_).trans ?_
  rotate_left 2
  · refine (ite_eq_left (hricomp _)).trans ((up_apply _ _ _).trans ?_)
    refine (Finset.sum_eq_single τ' ?_ ?_).trans (ite_eq_left rfl)
    · intro t _ ht; exact ite_eq_right fun h1 => ht (Subtype.ext (Finset.image_injective hi.injective h1.symm))
    · intro h1; exact absurd (@Finset.mem_univ _ (LCTRO.instFintypeFc _ _ _) _) h1
  · intro τ _ hτ
    by_cases h4 : τ.1.image r = τ'.1
    · refine (ite_eq_left h4).trans ((up_apply _ _ _).trans ?_)
      refine Finset.sum_eq_zero fun t _ => ite_eq_right fun h5 => hτ (Subtype.ext ?_)
      change τ.1 = τ'.1.image i
      rw [h5, hricomp] at h4; rw [h5, h4]
    · exact ite_eq_right h4
  · intro h1; exact absurd (@Finset.mem_univ _ (LCTRO.instFintypeFc _ _ _) _) h1

end Retract
end VI96
end

section
/-! # The links of the faces of the cluster complex: homology only in the top degree; the trace on it -/
namespace VI96
open Finset F1 F16 F18 F48 Conj86 RT

section Gen
variable {V V' : Type} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V']

theorem h_empty (X : Finset (Finset V)) (k : ℕ) (h : ∀ s ∈ X, s.card ≠ k) : Subsingleton (LCTRO.H V X k) := by
  rw [sub_iff]
  intro z _
  have : IsEmpty (LCTRO.Fc V X k) := ⟨fun s => h s.1 s.2.1 s.2.2⟩
  have hz : z = 0 := funext fun s => isEmptyElim s
  rw [hz]; exact Submodule.zero_mem _

theorem link_vanish {X : Finset (Finset V)} (hX : SHL.Shellable X) (n : ℕ) (hd : dim X + 1 = n) {s0 : Finset V} (h0 : s0 ∈ X) {Y : Finset (Finset V')}
    {i : V' → V} {r : V → V'} (hri : ∀ a, r (i a) = a) (hi : StrictMono i) (hiY : ∀ t ∈ Y, t.image i ∈ link X s0) (hrY : ∀ s ∈ link X s0, s.image r ∈ Y)
    (hr : ∀ s ∈ X, ∀ a ∈ s, ∀ b ∈ s, a < b → r a < r b) (k : ℕ) (hk : k + s0.card < n) : Subsingleton (LCTRO.H V' Y k) := by
  have hcm : IsCM X := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hX
  have hcx : LCTRO.IsCx (link X s0) := by
    intro σ hσ τ hτ
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hcm.1.2 _ h1 _ hτ, Finset.disjoint_of_subset_left hτ h2, hcm.1.2 _ h3 _ (Finset.union_subset_union_left hτ)⟩
  refine retract (X := link X s0) hcx hri hi hiY hrY (fun s hs => hr s (Finset.mem_filter.mp hs).1) k ?_
  apply HXG1DAux.hq_of_hz
  refine hcm.2 s0 h0 _ ?_
  obtain ⟨N, Fc, _, h1, h2, _⟩ := hX
  obtain ⟨j, hj, h3⟩ := (h1 s0).mp h0
  have h4 : Fc j ∈ X := (h1 _).mpr ⟨j, hj, Finset.Subset.refl _⟩
  have h5 : Fc j \ s0 ∈ link X s0 := Finset.mem_filter.mpr ⟨hcm.1.2 _ h4 _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h3]; exact h4⟩
  have h6 : (Fc j \ s0).card ≤ (link X s0).sup Finset.card := Finset.le_sup (f := Finset.card) h5
  have h7 := Finset.card_sdiff_add_card_eq_card h3
  have h8 := h2 j hj
  unfold dim
  omega

/-- the same statement without the decidability instances -/
theorem link_vanish' {X : Finset (Finset V)} (hX : SHL.Shellable X) (n : ℕ) (hd : dim X + 1 = n) {s0 : Finset V} (h0 : s0 ∈ X) {Y : Finset (Finset V')}
    {i : V' → V} {r : V → V'} (hri : ∀ a, r (i a) = a) (hi : StrictMono i)
    (hiY : ∀ t ∈ Y, ∃ t' ∈ X, (∀ v, v ∈ t' ↔ ∃ a ∈ t, i a = v) ∧ Disjoint t' s0 ∧ ∃ t2 ∈ X, ∀ v, v ∈ t2 ↔ v ∈ t' ∨ v ∈ s0)
    (hrY : ∀ s, Disjoint s s0 → ∀ t2 ∈ X, (∀ v, v ∈ t2 ↔ v ∈ s ∨ v ∈ s0) → ∃ s' ∈ Y, ∀ a, a ∈ s' ↔ ∃ v ∈ s, r v = a)
    (hr : ∀ s ∈ X, ∀ a ∈ s, ∀ b ∈ s, a < b → r a < r b) (k : ℕ) (hk : k + s0.card < n) : Subsingleton (LCTRO.H V' Y k) := by
  refine link_vanish hX n hd h0 hri hi (fun t ht => ?_) (fun s hs => ?_) hr k hk
  · obtain ⟨t', h1, h2, h3, t2, h4, h5⟩ := hiY t ht
    have e1 : t.image i = t' := by ext v; rw [Finset.mem_image, h2]
    have e2 : t' ∪ s0 = t2 := by ext v; rw [Finset.mem_union, h5]
    exact Finset.mem_filter.mpr ⟨e1 ▸ h1, e1 ▸ h3, by rw [e1, e2]; exact h4⟩
  · obtain ⟨_, h2, h3⟩ := Finset.mem_filter.mp hs
    obtain ⟨s', h4, h5⟩ := hrY s h2 _ h3 fun v => Finset.mem_union
    have e1 : s.image r = s' := by ext v; rw [Finset.mem_image, h5]
    exact e1 ▸ h4
end Gen

open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder

variable {Q : F18.CoxFactor}

/-- the link of `f` in the cluster complex -/
noncomputable def lkG (f : Finset (La Q)) : Finset (Finset (La Q)) := univ.filter fun s => Disjoint s f ∧ s ∪ f ∈ Ga Q

theorem mem_lkG {f s : Finset (La Q)} : s ∈ lkG f ↔ Disjoint s f ∧ s ∪ f ∈ Ga Q := by simp [lkG]

theorem Ga_card {H : Finset (La Q)} (hH : H ∈ Ga Q) : H.card ≤ Fintype.card Q.B := by
  obtain ⟨_, _, _, h⟩ := face_data (mem_Ga.mp hH)
  have := h.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_finsupp_self, rt, Finset.card_map] at this

theorem rv_inj {H : Finset (La Q)} {u : Q.G} {v v' : LTJ.Vt Q} (hv : v ∈ Ph (rt H) u) (hv' : v' ∈ Ph (rt H) u) (e : rv v = rv v') : v = v' := by
  refine vt_ext (congrArg Subtype.val e) ?_
  rw [(mem_Ph'.mp hv).2, (mem_Ph'.mp hv').2, e]

theorem Xc_data {s : Finset (LTJ.Vt Q)} (hs : s ∈ LTJ.Xc Q) : ∃ H ∈ Ga Q, ∃ u, s = Ph (rt H) u := by
  obtain ⟨f, hf, u, rfl⟩ := mem_Xc.mp hs
  have hfa := (RT.gamma_iff.mp hf).1
  have e : rt (f.subtype (· ∈ aPos Q.cs) : Finset (La Q)) = f := by
    unfold rt; rw [Finset.subtype_map]; exact Finset.filter_eq_self.mpr fun a ha => hfa ha
  exact ⟨_, mem_Ga.mpr (by rw [e]; exact hf), u, by rw [e]⟩

theorem image_rv (H : Finset (La Q)) (u : Q.G) : (Ph (rt H) u).image rv = H := by
  ext a; rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (mem_Ph'.mp hv).1
  · intro ha; obtain ⟨v, h1, h2⟩ := exists_vt a u; exact ⟨v, mem_Ph'.mpr ⟨h1 ▸ ha, h1 ▸ h2⟩, h1⟩

/-- the vertex `(a, x_a)` -/
noncomputable def iv (a : La Q) : LTJ.Vt Q := vt a.1 a.2 1

theorem rv_iv (a : La Q) : rv (iv a) = a := rfl

theorem image_iv (H : Finset (La Q)) : H.image iv = Ph (rt H) 1 := by
  ext v; rw [Finset.mem_image, mem_Ph']
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨rv v, h1, vt_ext rfl h2.symm⟩

/-- an order of the vertices of `CPF(W)` that compares the roots first -/
theorem lexO [LinearOrder (La Q)] : ∃ L : LinearOrder (LTJ.Vt Q), ∀ a b : LTJ.Vt Q, @LT.lt _ L.toLT a b → rv a < rv b ∨ (rv a = rv b ∧ a ≠ b) := by
  let e := Fintype.equivFin (LTJ.Vt Q)
  refine ⟨LinearOrder.lift' (fun v => toLex (rv v, e v)) fun a b h => e.injective (congrArg Prod.snd (toLex.injective h)), fun a b hab => ?_⟩
  have h : toLex (rv a, e a) < toLex (rv b, e b) := hab
  rw [Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, fun h3 => absurd h2 (by rw [h3]; exact lt_irrefl _)⟩

set_option maxHeartbeats 1000000 in
/-- **the links of the cluster complex have homology only in the top degree** (rational, reduced; `H k` = degree `k - 1`) -/
theorem lk_vanish [LinearOrder (La Q)] {f : Finset (La Q)} (hf : f ∈ Ga Q) (k : ℕ) (hk : k ≠ Fintype.card Q.B - f.card) : Subsingleton (LCTRO.H (La Q) (lkG f) k) := by
  have hfn := Ga_card hf
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · obtain ⟨L, hlt⟩ := lexO (Q := Q)
    have hsh : @SHL.Shellable _ L (LTJ.Xc Q) := by
      have h := HXG1DAux.xc_shellable Q
      unfold SHL.Shellable SHL.IsShelling at *
      convert h
    refine @link_vanish' _ _ _ L _ _ (LTJ.Xc Q) hsh (Fintype.card Q.B) (HXG1DAux.xc_dim Q) (Ph (rt f) 1) (mem_Xc.mpr ⟨_, mem_Ga.mp hf, 1, rfl⟩) (lkG f) iv rv
      rv_iv ?_ ?_ ?_ ?_ k ?_
    · intro a b hab
      rcases @lt_trichotomy _ L (iv a) (iv b) with h1 | h1 | h1
      · exact h1
      · have h2 : a = b := by rw [← rv_iv a, h1, rv_iv]
        exact absurd hab (by rw [h2]; exact lt_irrefl _)
      · rcases hlt _ _ h1 with h2 | ⟨h2, _⟩
        · exact absurd (hab.trans h2) (lt_irrefl _)
        · exact absurd hab (by rw [show b = a from h2]; exact lt_irrefl _)
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_lkG.mp ht
      have h3 : Ph (rt t) 1 ∪ Ph (rt f) 1 = Ph (rt (t ∪ f)) 1 := by
        ext v; rw [Finset.mem_union, mem_Ph', mem_Ph', mem_Ph', Finset.mem_union]; tauto
      have h4 : t.image iv = Ph (rt t) 1 := image_iv t
      have h5 : Disjoint (Ph (rt t) 1) (Ph (rt f) (1 : Q.G)) := Finset.disjoint_left.mpr fun v hv hv' =>
        Finset.disjoint_left.mp h1 (mem_Ph'.mp hv).1 (mem_Ph'.mp hv').1
      have h6 : Ph (rt t) 1 ∈ LTJ.Xc Q := mem_Xc.mpr ⟨_, mem_Ga.mp (Ga_down h2 Finset.subset_union_left), 1, rfl⟩
      have h7 : Ph (rt t) 1 ∪ Ph (rt f) 1 ∈ LTJ.Xc Q := by rw [h3]; exact mem_Xc.mpr ⟨_, mem_Ga.mp h2, 1, rfl⟩
      refine ⟨_, h6, fun v => ?_, h5, _, h7, fun v => Finset.mem_union⟩
      rw [← h4, Finset.mem_image]
    · intro s h2 t2 h3 h3e
      obtain ⟨H, hH, u, h4⟩ := Xc_data h3
      have h5 : s.image rv ∪ f = H := by
        have e : t2 = s ∪ Ph (rt f) 1 := by ext v; rw [Finset.mem_union, h3e]
        rw [← image_rv H u, ← h4, e, Finset.image_union, image_rv]
      refine ⟨s.image rv, ?_, fun a => Finset.mem_image⟩
      rw [mem_lkG, h5]
      refine ⟨Finset.disjoint_left.mpr fun a ha haf => ?_, hH⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      have h7 : iv (rv v) ∈ Ph (rt f) (1 : Q.G) := mem_Ph'.mpr ⟨haf, rfl⟩
      have h8 : v = iv (rv v) := rv_inj (H := H) (u := u) (by rw [← h4, h3e]; exact Or.inl hv) (by rw [← h4, h3e]; exact Or.inr h7) rfl
      exact Finset.disjoint_left.mp h2 hv (h8 ▸ h7)
    · intro s hs a ha b hb hab
      obtain ⟨H, _, u, rfl⟩ := Xc_data hs
      rcases hlt _ _ hab with h1 | ⟨h1, h2⟩
      · exact h1
      · exact absurd (rv_inj ha hb h1) h2
    · have h1 : (Ph (rt f) (1 : Q.G)).card = f.card := by
        rw [← image_iv]; exact Finset.card_image_of_injective _ fun a b h => by rw [← rv_iv a, h, rv_iv]
      rw [h1]; omega
  · refine h_empty _ _ fun s hs hc => ?_
    obtain ⟨h1, h2⟩ := mem_lkG.mp hs
    have h3 := Ga_card h2
    rw [Finset.card_union_of_disjoint h1] at h3
    omega

/-- `φ` is the family of the maps that the permutation `p` of the vertices induces on the reduced rational homology of `X` -/
def Ind {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (p : Equiv.Perm V) (φ : (k : ℕ) → (LCTRO.H V X k →ₗ[ℚ] LCTRO.H V X k)) : Prop :=
  ∀ (k : ℕ) (z z' : LCTRO.Z V X k), (z' : LCTRO.Fc V X k → ℚ) = LCTRO.gC X p k z → φ k (LCTRO.hcls V X k z) = LCTRO.hcls V X k z'

theorem oc_union (k : ℕ) {s f : Finset (La Q)} (h : Disjoint s f) (hs : s = s.map (th Q k).toEmbedding) : oH k (s ∪ f) = oH k s + oH k f := by
  unfold oH
  rw [Finset.image_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro O h1 h2
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨b, hb, h3⟩ := Finset.mem_image.mp h2
  obtain ⟨n, _, hn⟩ := ((orb_iff _ _ _).mp h3.symm).exists_pow_eq'
  have h4 : ∀ m : ℕ, ((th Q k) ^ m) a ∈ s := by
    intro m
    induction m with
    | zero => exact ha
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact st_mem hs ih
  exact Finset.disjoint_left.mp h (hn ▸ h4 n) hb

theorem lkG_cx (f : Finset (La Q)) : LCTRO.IsCx (lkG f) := by
  intro σ hσ τ hτ
  rw [mem_lkG] at *
  exact ⟨Finset.disjoint_of_subset_left hτ hσ.1, Ga_down hσ.2 (Finset.union_subset_union_left hτ)⟩

/-- `R^k` keeps the faces -/
theorem th_Ga (k : ℕ) {H : Finset (La Q)} (hH : H ∈ Ga Q) : H.map (th Q k).toEmbedding ∈ Ga Q := by
  have haut := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q 1)
  obtain ⟨g, hg⟩ := perm_of haut
  have hg' : ∀ v, (g v).1 = (F16.Rx Q.chi)^[k] (act Q.cs 1 v.1) := hg
  have h1 : (Ph (rt H) 1).map g.toEmbedding ∈ LTJ.Xc Q := (map_iff haut hg _).mpr (mem_Xc.mpr ⟨_, mem_Ga.mp hH, 1, rfl⟩)
  obtain ⟨H', hH', u, h2⟩ := Xc_data h1
  have h3 : H.map (th Q k).toEmbedding = H' := by
    rw [← image_rv H' u, ← h2]
    conv_lhs => rw [← image_rv H 1]
    ext a; simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨g v, ⟨v, hv, rfl⟩, g_rv hg' v⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨rv v, ⟨v, hv, rfl⟩, (g_rv hg' v).symm⟩
  rw [h3]; exact hH'

theorem lkG_map (k : ℕ) {f : Finset (La Q)} (hf : f = f.map (th Q k).toEmbedding) : ∀ s ∈ lkG f, s.map (th Q k).toEmbedding ∈ lkG f := by
  intro s hs
  rw [mem_lkG] at *
  constructor
  · conv => arg 2; rw [hf]
    exact (Finset.disjoint_map _).mpr hs.1
  · have := th_Ga k hs.2
    rw [Finset.map_union, ← hf] at this; exact this

/-- **the trace on the top homology of the link of a fixed face** -/
theorem lk_trace [LinearOrder (La Q)] (k : ℕ) {f : Finset (La Q)} (hfG : f ∈ Ga Q) (hf : f = f.map (th Q k).toEmbedding)
    (φ : (m : ℕ) → (LCTRO.H (La Q) (lkG f) m →ₗ[ℚ] LCTRO.H (La Q) (lkG f) m)) (hφ : Ind (lkG f) (th Q k) φ) :
    LinearMap.trace ℚ _ (φ (Fintype.card Q.B - f.card)) = ∑ H ∈ (Ga Q).filter (fun H => f ⊆ H ∧ H = H.map (th Q k).toEmbedding),
      (-1 : ℚ) ^ (Fintype.card Q.B + f.card + oH k H + oH k f) := by
  have hT := (LCTRO.unitProof_TRO (La Q) (lkG f) (th Q k) (lkG_cx f) (lkG_map k hf)).2 φ hφ
  have hfn := Ga_card hfG
  rw [Finset.sum_eq_single (Fintype.card Q.B - f.card)] at hT
  · rw [rchi_fixed (lkG f) (th Q k) (lkG_cx f)] at hT
    have h1 : LinearMap.trace ℚ _ (φ (Fintype.card Q.B - f.card)) = (-1) ^ (Fintype.card Q.B - f.card) * ∑ s ∈ fixedG (lkG f) (th Q k), (-1 : ℚ) ^ oc (th Q k) s := by
      have h2 : ((-1 : ℚ) ^ (Fintype.card Q.B - f.card)) * (-1) ^ (Fintype.card Q.B - f.card) = 1 := by rw [← mul_pow]; simp
      rw [pow_succ] at hT
      linear_combination (-(-1 : ℚ) ^ (Fintype.card Q.B - f.card)) * hT - (LinearMap.trace ℚ _ (φ (Fintype.card Q.B - f.card))) * h2
    rw [h1, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ => s ∪ f) (fun s hs => ?_) (fun a ha b hb h => ?_) (fun H hH => ?_) (fun s hs => ?_)
    · obtain ⟨h3, h4⟩ := mem_fixedG.mp hs
      rw [Finset.mem_filter]
      exact ⟨(mem_lkG.mp h3).2, Finset.subset_union_right, by rw [Finset.map_union, ← h4, ← hf]⟩
    · have h3 := (mem_lkG.mp (mem_fixedG.mp ha).1).1
      have h4 := (mem_lkG.mp (mem_fixedG.mp hb).1).1
      rw [← Finset.union_sdiff_cancel_right h3, h, Finset.union_sdiff_cancel_right h4]
    · obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.mp hH
      refine ⟨H \ f, mem_fixedG.mpr ⟨mem_lkG.mpr ⟨Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h4]; exact h3⟩, ?_⟩, Finset.sdiff_union_of_subset h4⟩
      refine mem_st _ fun a ha => ?_
      obtain ⟨h6, h7⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨st_mem h5 h6, fun h8 => h7 ?_⟩
      rw [hf, Finset.mem_map] at h8
      obtain ⟨b, hb, h9⟩ := h8
      exact (th Q k).injective h9 ▸ hb
    · obtain ⟨h3, h4⟩ := mem_fixedG.mp hs
      rw [oc_union k (mem_lkG.mp h3).1 h4]
      have h5 : oc (th Q k) s = oH k s := by unfold oc oH; congr; exact Subsingleton.elim _ _
      rw [h5]
      have h6 : Fintype.card Q.B + f.card + (oH k s + oH k f) + oH k f = (Fintype.card Q.B - f.card) + oH k s + 2 * (f.card + oH k f) := by omega
      rw [h6, pow_add _ _ (2 * _), pow_mul]; simp [pow_add]
  · intro m _ hm
    have := lk_vanish hfG m hm
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  · intro hn
    have : Subsingleton (LCTRO.H (La Q) (lkG f) (Fintype.card Q.B - f.card)) := h_empty _ _ fun s _ hc => by
      have := Finset.card_le_univ s
      rw [Finset.mem_range] at hn; omega
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]

end VI96
end

section
/-! # The trace of `R^k` on `U_i`, the sum of the top homology groups of the links of the faces with `i` vertices -/
namespace VI96
open Finset

section Push
variable {V : Type} [Fintype V] [LinearOrder V]
open private HXTROAux.osign_delete from Library.Steps.Ltj

theorem osign_bcoef (p : Equiv.Perm V) (s τ : Finset V) :
    LCTRO.osign p s * LCTRO.bcoef (s.map p.toEmbedding) (τ.map p.toEmbedding) = LCTRO.osign p τ * LCTRO.bcoef s τ := by
  by_cases h : τ ⊆ s ∧ τ.card + 1 = s.card
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨x, hx⟩ : ∃ x, s \ τ = {x} := Finset.card_eq_one.mp (by have := Finset.card_sdiff_add_card_eq_card h1; omega)
    have hxs : x ∈ s := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
    have hτ : τ = s.erase x := by rw [← Finset.sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self h1]
    have h3 : s.map p.toEmbedding \ τ.map p.toEmbedding = {p x} := by rw [← Finset.map_sdiff, hx, Finset.map_singleton]; rfl
    unfold LCTRO.bcoef
    rw [ite_eq_left ⟨Finset.map_subset_map.mpr h1, by rw [Finset.card_map, Finset.card_map]; exact h2⟩, ite_eq_left ⟨h1, h2⟩, h3, hx, Finset.sum_singleton, Finset.sum_singleton]
    have := HXTROAux.osign_delete p s hxs
    rw [← hτ] at this
    rw [mul_comm (LCTRO.osign p τ)]
    exact this
  · unfold LCTRO.bcoef
    rw [ite_eq_right h, ite_eq_right (by rw [Finset.map_subset_map, Finset.card_map, Finset.card_map]; exact h), mul_zero, mul_zero]

variable (p : Equiv.Perm V) (X X' : Finset (Finset V))

/-- the map of the chains that the permutation `p` of the vertices gives, from the complex `X` to the complex `X' = p X` -/
noncomputable def pu (k : ℕ) : (LCTRO.Fc V X k → ℚ) →ₗ[ℚ] (LCTRO.Fc V X' k → ℚ) :=
  (Matrix.of fun (τ : LCTRO.Fc V X' k) (σ : LCTRO.Fc V X k) => if τ.1 = σ.1.map p.toEmbedding then LCTRO.osign p σ.1 else 0).mulVecLin

theorem pu_apply (k : ℕ) (z : LCTRO.Fc V X k → ℚ) (τ : LCTRO.Fc V X' k) :
    pu p X X' k z τ = ∑ σ : LCTRO.Fc V X k, (if τ.1 = σ.1.map p.toEmbedding then LCTRO.osign p σ.1 else 0) * z σ := rfl

variable {X X'}

theorem pu_bd (h : ∀ s, s ∈ X ↔ s.map p.toEmbedding ∈ X') (k : ℕ) (z : LCTRO.Fc V X (k + 1) → ℚ) :
    LCTRO.bd V X' k (pu p X X' (k + 1) z) = pu p X X' k (LCTRO.bd V X k z) := by
  funext τ'
  obtain ⟨τ, hτ⟩ : ∃ τ : Finset V, τ'.1 = τ.map p.toEmbedding := ⟨τ'.1.map p.symm.toEmbedding, by rw [Finset.map_map]; ext a; simp⟩
  have hτX : τ ∈ X := (h τ).mpr (hτ ▸ τ'.2.1)
  have hτc : τ.card = k := by rw [← Finset.card_map p.toEmbedding, ← hτ]; exact τ'.2.2
  have hR : pu p X X' k (LCTRO.bd V X k z) τ' = LCTRO.osign p τ * ∑ σ : LCTRO.Fc V X (k + 1), LCTRO.bcoef σ.1 τ * z σ := by
    rw [pu_apply]
    refine (Finset.sum_eq_single (⟨τ, hτX, hτc⟩ : LCTRO.Fc V X k) ?_ ?_).trans ?_
    · intro σ _ hσ
      rw [ite_eq_right, zero_mul]
      intro h1; exact hσ (Subtype.ext (Finset.map_injective _ (h1.symm.trans hτ)))
    · intro h1; exact absurd (@Finset.mem_univ _ (LCTRO.instFintypeFc _ _ _) _) h1
    · rw [ite_eq_left hτ]; rfl
  rw [hR, bd_apply]
  have e1 : ∀ s' : LCTRO.Fc V X' (k + 1), LCTRO.bcoef s'.1 τ'.1 * pu p X X' (k + 1) z s' =
      ∑ σ : LCTRO.Fc V X (k + 1), if s'.1 = σ.1.map p.toEmbedding then LCTRO.bcoef (σ.1.map p.toEmbedding) τ'.1 * (LCTRO.osign p σ.1 * z σ) else 0 := by
    intro s'
    rw [pu_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h1 : s'.1 = σ.1.map p.toEmbedding
    · rw [ite_eq_left h1, ite_eq_left h1, h1]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine (Finset.sum_eq_single (⟨σ.1.map p.toEmbedding, (h _).mp σ.2.1, by rw [Finset.card_map]; exact σ.2.2⟩ : LCTRO.Fc V X' (k + 1)) ?_ ?_).trans ?_
  · intro s _ hs; exact ite_eq_right fun h1 => hs (Subtype.ext h1)
  · intro h1; exact absurd (@Finset.mem_univ _ (LCTRO.instFintypeFc _ _ _) _) h1
  · refine (ite_eq_left rfl).trans ?_
    rw [hτ]
    have := osign_bcoef p σ.1 τ
    linear_combination z σ * this

theorem pu_Z (h : ∀ s, s ∈ X ↔ s.map p.toEmbedding ∈ X') (k : ℕ) (z : LCTRO.Fc V X k → ℚ) (hz : z ∈ LCTRO.Z V X k) : pu p X X' k z ∈ LCTRO.Z V X' k := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ k =>
    have h1 : LCTRO.bd V X k z = 0 := hz
    change LCTRO.bd V X' k (pu p X X' (k + 1) z) = 0
    rw [pu_bd p h, h1, map_zero]

/-- the map on the homology that the permutation `p` gives, from the complex `X` to the complex `X' = p X` -/
noncomputable def puH (h : ∀ s, s ∈ X ↔ s.map p.toEmbedding ∈ X') (k : ℕ) : LCTRO.H V X k →ₗ[ℚ] LCTRO.H V X' k :=
  Submodule.mapQ _ _ ((pu p X X' k).restrict (p := LCTRO.Z V X k) (q := LCTRO.Z V X' k) (pu_Z p h k)) (by
    rintro ⟨z, hz⟩ ⟨b, hb⟩
    exact ⟨pu p X X' (k + 1) b, by rw [pu_bd p h, hb]; rfl⟩)

theorem puH_cls (h : ∀ s, s ∈ X ↔ s.map p.toEmbedding ∈ X') (k : ℕ) (z : LCTRO.Z V X k) :
    puH p h k (LCTRO.hcls V X k z) = LCTRO.hcls V X' k ⟨pu p X X' k z, pu_Z p h k z z.2⟩ := rfl

instance (k : ℕ) : FiniteDimensional ℚ (LCTRO.H V X k) := by unfold LCTRO.H; infer_instance
end Push

open F16 F18 F48 Conj86 RT
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite
attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder

variable (Q : F18.CoxFactor)

/-- the faces with `i` vertices -/
abbrev Fa (i : ℕ) : Type := {f : Finset (La Q) // f ∈ Ga Q ∧ f.card = i}

/-- `U_i` = the sum of the top homology groups of the links of the faces of the cluster complex with `i` vertices -/
abbrev UU [LinearOrder (La Q)] (i : ℕ) : Type := (f : Fa Q i) → LCTRO.H (La Q) (lkG f.1) (Fintype.card Q.B - i)

variable {Q}

/-- `R^k` on the faces -/
noncomputable def thF (k i : ℕ) (f : Fa Q i) : Fa Q i := ⟨f.1.map (th Q k).toEmbedding, th_Ga k f.2.1, by rw [Finset.card_map]; exact f.2.2⟩

theorem th_Ga_iff (k : ℕ) (H : Finset (La Q)) : H ∈ Ga Q ↔ H.map (th Q k).toEmbedding ∈ Ga Q := by
  refine ⟨th_Ga k, fun h => ?_⟩
  -- the map on the finite set of the faces is injective, so it is onto
  have h1 : (Ga Q).image (fun H => H.map (th Q k).toEmbedding) = Ga Q := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_image_of_injective _ (Finset.map_injective _)])
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact th_Ga k hy
  rw [← h1] at h
  obtain ⟨y, hy, h2⟩ := Finset.mem_image.mp h
  exact Finset.map_injective _ h2 ▸ hy

theorem lkG_iff (k i : ℕ) (f : Fa Q i) (s : Finset (La Q)) : s ∈ lkG f.1 ↔ s.map (th Q k).toEmbedding ∈ lkG (thF k i f).1 := by
  rw [mem_lkG, mem_lkG, th_Ga_iff k (s ∪ f.1), Finset.map_union]
  exact and_congr_left fun _ => (Finset.disjoint_map _).symm

/-- `R^k` on `U_i`: the class of a cycle in the link of `f` goes to the class of its image in the link of `R^k f` -/
noncomputable def RU [LinearOrder (La Q)] (k i : ℕ) : UU Q i →ₗ[ℚ] UU Q i :=
  ∑ f : Fa Q i, LinearMap.single ℚ (fun f : Fa Q i => LCTRO.H (La Q) (lkG f.1) (Fintype.card Q.B - i)) (thF k i f) ∘ₗ
    puH (th Q k) (lkG_iff k i f) (Fintype.card Q.B - i) ∘ₗ LinearMap.proj f

theorem block_trace [LinearOrder (La Q)] (k i : ℕ) (f : Fa Q i) (hf : f.1 = f.1.map (th Q k).toEmbedding) (hh : ∀ s, s ∈ lkG f.1 ↔ s.map (th Q k).toEmbedding ∈ lkG f.1) :
    ∀ g : Fa Q i, g = f → ∀ h : (∀ s, s ∈ lkG f.1 ↔ s.map (th Q k).toEmbedding ∈ lkG g.1),
    LinearMap.trace ℚ _ (LinearMap.proj (R := ℚ) (φ := fun f : Fa Q i => LCTRO.H (La Q) (lkG f.1) (Fintype.card Q.B - i)) f ∘ₗ
      LinearMap.single ℚ (fun f : Fa Q i => LCTRO.H (La Q) (lkG f.1) (Fintype.card Q.B - i)) g ∘ₗ puH (th Q k) h (Fintype.card Q.B - i)) =
        LinearMap.trace ℚ _ (puH (th Q k) hh (Fintype.card Q.B - i)) := by
  rintro _ rfl h
  congr 1
  ext x
  simp

/-- **the trace of `R^k` on `U_i`** -/
theorem trace_RU [LinearOrder (La Q)] (k i : ℕ) : LinearMap.trace ℚ (UU Q i) (RU k i) = TT Q k i := by
  rw [RU, map_sum]
  have h1 : ∀ f : Fa Q i, LinearMap.trace ℚ (UU Q i) (LinearMap.single ℚ (fun f : Fa Q i => LCTRO.H (La Q) (lkG f.1) (Fintype.card Q.B - i)) (thF k i f) ∘ₗ
    puH (th Q k) (lkG_iff k i f) (Fintype.card Q.B - i) ∘ₗ LinearMap.proj f) = if f.1 = f.1.map (th Q k).toEmbedding then
      ∑ H ∈ (Ga Q).filter (fun H => f.1 ⊆ H ∧ H = H.map (th Q k).toEmbedding), (-1 : ℚ) ^ (Fintype.card Q.B + i + oH k H + oH k f.1) else 0 := by
    intro f
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    split_ifs with hf
    · have hg : thF k i f = f := Subtype.ext hf.symm
      have hh : ∀ s, s ∈ lkG f.1 ↔ s.map (th Q k).toEmbedding ∈ lkG f.1 := by
        intro s; have := lkG_iff k i f s; rwa [hg] at this
      rw [block_trace k i f hf hh _ hg]
      have h2 := lk_trace k f.2.1 hf (fun m => puH (th Q k) hh m) (fun m z z' hz => by
        dsimp only
        rw [puH_cls]; congr 1; exact Subtype.ext hz.symm)
      have hc := f.2.2
      have e : Fintype.card Q.B - f.1.card = Fintype.card Q.B - i := by rw [hc]
      rw [e] at h2
      simp only [hc] at h2
      exact h2
    · have : (LinearMap.proj (R := ℚ) (φ := fun f : Fa Q i => LCTRO.H (La Q) (lkG f.1) (Fintype.card Q.B - i)) f ∘ₗ
        LinearMap.single ℚ (fun f : Fa Q i => LCTRO.H (La Q) (lkG f.1) (Fintype.card Q.B - i)) (thF k i f) ∘ₗ puH (th Q k) (lkG_iff k i f) (Fintype.card Q.B - i)) = 0 := by
        ext x
        have hne : f ≠ thF k i f := fun h => hf (congrArg Subtype.val h)
        simp [Pi.single_eq_of_ne hne]
      rw [this, map_zero]
  rw [Finset.sum_congr rfl fun f _ => h1 f]
  unfold TT
  push_cast
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f _ => f.1) (fun f hf => ?_) (fun a _ b _ h => Subtype.ext h) (fun f hf => ?_) (fun f _ => rfl)
  · rw [Finset.mem_filter] at *; exact ⟨f.2.1, f.2.2, hf.2⟩
  · obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.mp hf
    exact ⟨⟨f, h2, h3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩, rfl⟩

theorem unit_VI96TR (Q : F18.CoxFactor) [LinearOrder (La Q)] (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ) (hθ : Par1 Q θ) :
    ∃ h : ∀ g, Id θ ≤ (Id θ).comap (FCKOSZ.pact (rF Q) g), ∀ k i, i ≤ Fintype.card Q.B →
      ((LinearMap.trace ℚ (UU Q i) (RU k i) : ℚ) : ℂ) = mu Q k ^ (Fintype.card Q.B - i) * kirk Q θ h i (mu Q k) := by
  obtain ⟨h, hh⟩ := TT_kirk Q θ hθ
  refine ⟨h, fun k i hi => ?_⟩
  rw [trace_RU, ← hh k i hi]; push_cast; rfl

end VI96
end

section
namespace VI96
open Finset F16 F18 F48 Conj86 RT
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite
attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder
noncomputable local instance instFQA (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

/-- **the form on `X = CPF(W)`** (the display of the remark in the paper): the mean over `W` of `tr(Λ^i w) tr(w R^k | H)`, `H` the top reduced homology of `X`,
is `μ^i tr(R^k | U_i)` and `μ^n f_i(μ)`. -/
theorem unit_VI96MEAN (Q : F18.CoxFactor) [LinearOrder (La Q)] (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ) (hθ : Par1 Q θ) :
    ∃ h : ∀ g, Id θ ≤ (Id θ).comap (FCKOSZ.pact (rF Q) g), ∀ k i, i ≤ Fintype.card Q.B →
      ∀ (g : Q.G → Equiv.Perm (LTJ.Vt Q)), (∀ w v, (g w v).1 = (F16.Rx Q.chi)^[k] (act Q.cs w v.1)) →
      ∀ φ : (w : Q.G) → (m : ℕ) → (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) m →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) m), (∀ w, LTJ.Induced Q (g w) (φ w)) →
        (Nat.card Q.G : ℂ)⁻¹ * ∑ w : Q.G, (extR Q i).character w * ((LinearMap.trace ℚ _ (φ w (Fintype.card Q.B)) : ℚ) : ℂ) =
            mu Q k ^ i * ((LinearMap.trace ℚ (UU Q i) (RU k i) : ℚ) : ℂ) ∧
        (Nat.card Q.G : ℂ)⁻¹ * ∑ w : Q.G, (extR Q i).character w * ((LinearMap.trace ℚ _ (φ w (Fintype.card Q.B)) : ℚ) : ℂ) =
            mu Q k ^ (Fintype.card Q.B) * kirk Q θ h i (mu Q k) := by
  obtain ⟨h, hh⟩ := unit_VI96TR Q θ hθ
  refine ⟨h, fun k i hi g hg φ hφ => ?_⟩
  have hW : (Nat.card Q.G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 : (Nat.card Q.G : ℂ)⁻¹ * ∑ w : Q.G, (extR Q i).character w * ((LinearMap.trace ℚ _ (φ w (Fintype.card Q.B)) : ℚ) : ℂ) =
      mu Q k ^ i * ((LinearMap.trace ℚ (UU Q i) (RU k i) : ℚ) : ℂ) := by
    have h2 := group_TT k i g hg
    have h3 : ∀ w, (extR Q i).character w * ((LinearMap.trace ℚ _ (φ w (Fintype.card Q.B)) : ℚ) : ℂ) =
        ((el (sM w) i : ℝ) : ℂ) * ((-1) ^ Fintype.card Q.B * ∑ s ∈ fixedG (LTJ.Xc Q) (g w), (-1 : ℂ) ^ oc (g w) s) := by
      intro w
      have haut := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q w)
      rw [extR_char, RT.trace_fixed Q (g w) (fun s hs => (map_iff haut (hg w) s).mpr hs) (φ w) (hφ w)]
      push_cast; rfl
    have h14 : Fintype.card Q.G = Nat.card Q.G := Fintype.card_eq_nat_card
    rw [Finset.sum_congr rfl fun w _ => h3 w, h2, h14, ← mul_assoc, inv_mul_cancel₀ hW, one_mul, trace_RU]
    push_cast; rfl
  refine ⟨h1, ?_⟩
  rw [h1, hh k i hi, ← mul_assoc, ← pow_add]
  congr 2; omega

theorem plant_VI96TR (Q : F18.CoxFactor) [LinearOrder (La Q)] (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ) (hθ : Par1 Q θ) :
    ∃ h : ∀ g, Id θ ≤ (Id θ).comap (FCKOSZ.pact (rF Q) g), ∀ k i, i ≤ Fintype.card Q.B →
      (((LinearMap.trace ℚ (UU Q i) (RU k i) : ℚ) : ℂ) = kirk Q θ h i (mu Q k) ↔ LinearMap.trace ℚ (UU Q i) (RU k i) = 0 ∨ mu Q k ^ (Fintype.card Q.B - i) = 1) := by
  obtain ⟨h, hh⟩ := unit_VI96TR Q θ hθ
  refine ⟨h, fun k i hi => ?_⟩
  have h1 := hh k i hi
  have h0 : mu Q k ^ (Fintype.card Q.B - i) ≠ 0 := pow_ne_zero _ (mu_ne Q k)
  constructor
  · intro h2
    rw [← h2] at h1
    by_cases h3 : LinearMap.trace ℚ (UU Q i) (RU k i) = 0
    · exact Or.inl h3
    · right
      have h4 : ((LinearMap.trace ℚ (UU Q i) (RU k i) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h3
      exact mul_right_cancel₀ h4 (by rw [one_mul]; exact h1.symm)
  · rintro (h2 | h2)
    · rw [h2, Rat.cast_zero] at h1 ⊢
      exact ((mul_eq_zero.mp h1.symm).resolve_left h0).symm
    · rw [h1, h2, one_mul]

end VI96
end
