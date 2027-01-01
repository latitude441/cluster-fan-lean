/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanind

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANEQV
open F1
attribute [local instance high] Finset.decidableDforallFinset

/-- The sign of a map `f` of ordered vertices on a finite set `s`: one factor `-1` for each pair `x < y` of `s` with `f y < f x`. -/
def isg {V V' : Type} [LinearOrder V] [LinearOrder V'] (f : V → V') (s : Finset V) : ℤ := ∏ x ∈ s, ∏ y ∈ s, if x < y ∧ f y < f x then -1 else 1

/-- The chain map of a map `f` of the vertices in dimension `n`: `[s] ↦ isg f s · [f s]`. -/
def push {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℤ) (f : V → V) : Chains K n →ₗ[ℤ] Chains K n :=
  Matrix.mulVecLin fun t s => if (s : Finset V).image f = (t : Finset V) then isg f (s : Finset V) else 0

end FANEQV

namespace FANEQV

open F1 F16 F74 F18 ROTCM FANIND

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- The determinant of the restriction of the linear map `f` to a subspace `P` that `f` keeps. -/
noncomputable def dt {X : Type*} [AddCommGroup X] [Module ℝ X] (P : Submodule ℝ X) (f : X →ₗ[ℝ] X) (h : ∀ y ∈ P, f y ∈ P) : ℝ := LinearMap.det (f.restrict h)

/-- Theorem 6.3, second sentence of part (3). `Y` is the space of the fixed points of `D ⊂ W`, `w Y ⊂ Y`, `d = dim (Y ∩ ker(w² - 1))`; `Ψ` is the complete fan of part (1) and
`A_1`, `A_2` are its two classes of rays; the subcomplex induced on `A_ν` is the copy of `K_ν` under the map `atomEmb` of the atoms, and this map commutes with `W`. For each `i` there is ONE
isomorphism `e` from `H~^(d-2-i)` of the second subcomplex onto `H~_i` of the first subcomplex such that for every `u` in `W` with `u w = w u` and `u Y ⊂ Y`:
`u` keeps `Y ∩ ker(w² - 1)`; its determinant there is an integer `δ = 1` or `-1`; `u` acts on cycles by `z ↦ u_* z` and on cocycles by `φ ↦ φ ∘ (u⁻¹)_*`; and if
`e [φ] = [z]` then `e [(u⁻¹)^* φ] = δ • [u_* z]`. `push K n f` is the chain map of the vertex map `f`: `[s] ↦ ± [f s]`, with the sign of `f` on the ordered set `s`. -/
def UNIT_FANEQV : Prop :=
  ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k → ∀ (D : Set Q.G) (w : Q.G),
    (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs w y ∈ fixSet Q.cs D) →
    ∀ Ψ : Finset (Finset (AtomOf (XiVtx Q.B))), Ψ = TR Q.cs Q.chi ω k D {(0, true, w)} → ∀ K₁ K₂ : Finset (Finset (AtomOf (XiVtx Q.B))),
    K₁ = induced Ψ (halfAtoms Ψ false) → K₂ = induced Ψ (halfAtoms Ψ true) →
    (K₁ = (KY Q.cs Q.chi D Refl.S w).image (Finset.map (F74.RowIso.atomEmb false)) ∧ K₂ = (KY Q.cs Q.chi D Refl.SR w).image (Finset.map (F74.RowIso.atomEmb true))) ∧
    (∀ (b : Bool) (u : Q.G) (O : AtomOf (CPFVtx Q.B)), L90SPH.xiAtomAct Q.cs u (F74.RowIso.atomEmb b O) = F74.RowIso.atomEmb b ⟨O.val.image (act Q.cs u)⟩) ∧
    ∀ i j : ℤ, j = (Module.finrank ℝ (sqFix Q.cs D w) : ℤ) - 2 - i →
      ∃ e : cohomology K₂ j ≃+ homology K₁ i, ∀ u : Q.G, u * w = w * u →
        (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
        ∃ hs : ∀ y ∈ sqFix Q.cs D w, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ sqFix Q.cs D w,
        ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ dt (sqFix Q.cs D w) (F16.CoxeterSystem.geometricRepresentation Q.cs u) hs = (δ : ℝ) ∧
          (∀ z, bd K₁ i (i - 1) z = 0 → bd K₁ i (i - 1) (push K₁ i (L90SPH.xiAtomAct Q.cs u) z) = 0) ∧
          (∀ φ, cobd K₂ j (j + 1) φ = 0 → cobd K₂ j (j + 1) (φ ∘ₗ push K₂ j (L90SPH.xiAtomAct Q.cs u⁻¹)) = 0) ∧
          ∀ (φ φ' : LinearMap.ker (cobd K₂ j (j + 1))) (z z' : LinearMap.ker (bd K₁ i (i - 1))),
            φ'.1 = φ.1 ∘ₗ push K₂ j (L90SPH.xiAtomAct Q.cs u⁻¹) → z'.1 = push K₁ i (L90SPH.xiAtomAct Q.cs u) z.1 →
              e (Submodule.Quotient.mk φ) = Submodule.Quotient.mk z → e (Submodule.Quotient.mk φ') = δ • Submodule.Quotient.mk z'

end FANEQV

/-! Part A: signs, and the action of a permutation on chains and on the double complex -/
namespace FANEQV
open F1
attribute [local instance high] Finset.decidableDforallFinset

section Sign
variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem isg_sq (f : V → V') (s : Finset V) : isg f s * isg f s = 1 := by
  unfold isg
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun y _ => by split_ifs <;> norm_num

/-- the sign of one pair -/
def rr (f : V → V') (x y : V) : ℤ := (if x < y ∧ f y < f x then -1 else 1) * (if y < x ∧ f x < f y then -1 else 1)

theorem isg_insert (f : V → V') {s : Finset V} {v : V} (hv : v ∉ s) : isg f (insert v s) = isg f s * ∏ y ∈ s, rr f v y := by
  unfold isg rr
  rw [Finset.prod_insert hv]
  simp_rw [Finset.prod_insert hv]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ite_eq_right (fun h => lt_irrefl _ h.1)]
  ring

theorem sign_prod (s : Finset V) (v : V) : sign s v = ∏ x ∈ s, if x < v then (-1 : ℤ) else 1 := by
  unfold sign
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem S1 (f : V → V') {t : Finset V} {v : V} (hv : v ∉ t) (hf : Set.InjOn f (insert v t : Finset V)) :
    sign ((insert v t).image f) (f v) * isg f (insert v t) = sign (insert v t) v * isg f t := by
  rw [sign_prod, sign_prod, Finset.prod_image (fun x hx y hy h => hf hx hy h), Finset.prod_insert hv, Finset.prod_insert hv, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), isg_insert f hv,
    one_mul, one_mul, mul_left_comm, ← Finset.prod_mul_distrib, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  have hne : x ≠ v := fun h => hv (h ▸ hx)
  have hne' : f x ≠ f v := fun h => hne (hf (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx)) (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) h)
  unfold rr
  rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_gt_of_ne hne' with h' | h' <;> simp [h, h', h.not_gt, h'.not_gt]

theorem theta_prod (σ ρ : Finset V) : theta σ ρ = ∏ x ∈ σ, ∏ y ∈ ρ, if y < x then (-1 : ℤ) else 1 := by
  rw [Chain.theta_eq_prod]
  exact Finset.prod_congr rfl fun x _ => sign_prod _ _

theorem isg_union (f : V → V') (ρ : Finset V) : ∀ σ : Finset V, Disjoint σ ρ → isg f (σ ∪ ρ) = isg f σ * isg f ρ * ∏ x ∈ σ, ∏ y ∈ ρ, rr f x y := by
  intro σ
  induction σ using Finset.induction_on with
  | empty => intro _; simp [isg]
  | insert v σ hv ih =>
    intro hd
    rw [Finset.disjoint_insert_left] at hd
    rw [Finset.insert_union, isg_insert f (by rw [Finset.mem_union]; tauto), ih hd.2, isg_insert f hv, Finset.prod_insert hv, Finset.prod_union hd.2]
    ring

theorem theta_isg (f : V → V') (σ ρ : Finset V) (hd : Disjoint σ ρ) (hf : Set.InjOn f (σ ∪ ρ : Finset V)) :
    theta (σ.image f) (ρ.image f) * isg f (σ ∪ ρ) = isg f σ * isg f ρ * theta σ ρ := by
  have hσ : Set.InjOn f σ := fun x hx y hy h => hf (Finset.mem_coe.2 (Finset.mem_union_left _ hx)) (Finset.mem_coe.2 (Finset.mem_union_left _ hy)) h
  have hρ : Set.InjOn f ρ := fun x hx y hy h => hf (Finset.mem_coe.2 (Finset.mem_union_right _ hx)) (Finset.mem_coe.2 (Finset.mem_union_right _ hy)) h
  rw [theta_prod, theta_prod, isg_union f ρ σ hd, Finset.prod_image hσ]
  simp_rw [Finset.prod_image hρ]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y hy => ?_
  have hne : x ≠ y := fun h => Finset.disjoint_left.1 hd hx (h ▸ hy)
  have hne' : f x ≠ f y := fun h => hne (hf (Finset.mem_coe.2 (Finset.mem_union_left _ hx)) (Finset.mem_coe.2 (Finset.mem_union_right _ hy)) h)
  unfold rr
  rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_gt_of_ne hne' with h' | h' <;> simp [h, h', h.not_gt, h'.not_gt]

end Sign

section Act
variable {V : Type} [LinearOrder V] [Fintype V] (g : Equiv.Perm V)

/-- the action on functions of finite sets -/
def A : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun c t := isg g (t.image g.symm) * c (t.image g.symm)
  map_add' a b := by ext t; simp [mul_add]
  map_smul' r a := by ext t; simp [mul_left_comm]

/-- the action on the double complex -/
def AA : (Finset V → Finset V → ℤ) →ₗ[ℤ] (Finset V → Finset V → ℤ) where
  toFun c σ ρ := isg g (ρ.image g.symm) * c (σ.image g.symm) (ρ.image g.symm)
  map_add' a b := by ext σ ρ; simp [mul_add]
  map_smul' r a := by ext σ ρ; simp [mul_left_comm]

omit [Fintype V] in
theorem bk (t : Finset V) : (t.image g).image g.symm = t := by rw [Finset.image_image]; simp
omit [Fintype V] in
theorem fw (t : Finset V) : ∃ t0 : Finset V, t = t0.image g := ⟨t.image g.symm, by rw [Finset.image_image]; simp⟩
omit [Fintype V] in
theorem A_im (c : Finset V → ℤ) (t : Finset V) : A g c (t.image g) = isg g t * c t := by change isg g _ * c _ = _; rw [bk]
omit [Fintype V] in
theorem AA_im (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) : AA g c (σ.image g) (ρ.image g) = isg g ρ * c σ ρ := by change isg g _ * c _ _ = _; rw [bk, bk]

omit [Fintype V] in
theorem S1' {t : Finset V} {v : V} (hv : v ∉ t) : sign ((insert v t).image g) (g v) * isg g (insert v t) = isg g t * sign (insert v t) v := by
  rw [S1 g hv (fun x _ y _ h => g.injective h), mul_comm]

theorem gbd_A (c : Finset V → ℤ) : gbd (A g c) = A g (gbd c) := by
  funext t
  obtain ⟨t, rfl⟩ := fw g t
  rw [A_im]
  change ∑ v ∈ _, _ = isg g t * ∑ v ∈ _, _
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' g g.symm (fun v hv => ?_) (fun v hv => ?_) (fun v _ => by simp) (fun v _ => by simp) fun v hv => ?_
  · rw [Finset.mem_compl] at hv ⊢; simpa using hv
  · rw [Finset.mem_compl] at hv ⊢; intro h; exact hv (Finset.mem_image.2 ⟨_, h, by simp⟩)
  · rw [← Finset.image_insert, A_im, ← mul_assoc, ← mul_assoc, S1' g (Finset.mem_compl.1 hv)]

theorem colPhi_A (c : Finset V → ℤ) : Cols.colPhi (A g c) = AA g (Cols.colPhi c) := by
  funext σ ρ
  obtain ⟨σ, rfl⟩ := fw g σ
  obtain ⟨ρ, rfl⟩ := fw g ρ
  rw [AA_im, Cols.colPhi_apply, Cols.colPhi_apply, A_im]
  by_cases h : σ = ∅ <;> simp [h]

omit [Fintype V] in
theorem idcU_AA {B : Finset V} (hB : B.image g = B) (c : Finset V → Finset V → ℤ) : idcU B (AA g c) = AA g (idcU B c) := by
  funext σ ρ
  obtain ⟨σ, rfl⟩ := fw g σ
  obtain ⟨ρ, rfl⟩ := fw g ρ
  rw [AA_im]
  change ∑ v ∈ _, _ = isg g ρ * ∑ v ∈ _, _
  rw [Finset.mul_sum]
  have hBm : ∀ v, g v ∈ B ↔ v ∈ B := fun v => by
    constructor
    · intro h; rw [← hB] at h; obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h; rwa [← g.injective e]
    · intro h; rw [← hB]; exact Finset.mem_image_of_mem _ h
  have hm : ∀ (s : Finset V) v, g v ∈ s.image g ↔ v ∈ s := fun s v => by simp
  symm
  refine Finset.sum_nbij' g g.symm (fun v hv => ?_) (fun v hv => ?_) (fun v _ => by simp) (fun v _ => by simp) fun v hv => ?_
  · rw [Finset.mem_sdiff, Finset.mem_inter] at hv ⊢; rw [hm, hBm, hm]; exact hv
  · obtain ⟨x, rfl⟩ := g.surjective v
    rw [Finset.mem_sdiff, Finset.mem_inter, hm, hBm, hm] at hv
    rw [Equiv.symm_apply_apply, Finset.mem_sdiff, Finset.mem_inter]; exact hv
  · have hv' : v ∉ ρ := (Finset.mem_sdiff.1 hv).2
    rw [← Finset.image_insert, ← Finset.image_erase g.injective, AA_im, ← mul_assoc, ← mul_assoc, S1' g hv']

theorem idcD_AA {B : Finset V} (hB : B.image g = B) (c : Finset V → Finset V → ℤ) : idcD B (AA g c) = AA g (idcD B c) := by
  rw [Chain.idcD_eq, Chain.idcD_eq, map_add, idcU_AA g hB]
  congr 1
  funext σ
  obtain ⟨σ, rfl⟩ := fw g σ
  have h : ∀ c : Finset V → Finset V → ℤ, AA g c (σ.image g) = A g (c σ) := fun c => by
    funext ρ; obtain ⟨ρ, rfl⟩ := fw g ρ; rw [AA_im, A_im]
  rw [h]
  change gbd (AA g c _) = A g (gbd (c σ))
  rw [h, gbd_A]

theorem phi_A {ζ : Finset V → ℤ} {δ : ℤ} (hζ : A g ζ = δ • ζ) (c : Finset V → ℤ) : Dual.phi ζ (δ • A g c) = AA g (Dual.phi ζ c) := by
  funext σ ρ
  obtain ⟨σ, rfl⟩ := fw g σ
  obtain ⟨ρ, rfl⟩ := fw g ρ
  rw [AA_im, Dual.phi_apply, Dual.phi_apply, Pi.smul_apply, A_im, smul_eq_mul]
  have he : Dual.eps (σ.image g) = Dual.eps σ := by unfold Dual.eps; rw [Finset.card_image_of_injective _ g.injective]
  rw [he]
  by_cases hd : Disjoint σ ρ
  · have hd' : Disjoint (σ.image g) (ρ.image g) := (Finset.disjoint_image g.injective).2 hd
    have h1 : isg g (σ ∪ ρ) * ζ (σ ∪ ρ) = δ * ζ ((σ ∪ ρ).image g) := by rw [← A_im, hζ]; rfl
    have h2 := theta_isg g σ ρ hd (fun x _ y _ h => g.injective h)
    unfold slant
    rw [ite_eq_left ⟨rfl, hd'⟩, ite_eq_left ⟨rfl, hd⟩, ← Finset.image_union]
    have h3 := isg_sq g σ
    have h4 := isg_sq g (σ ∪ ρ)
    calc δ * (isg g σ * c σ) * Dual.eps σ * (theta (σ.image g) (ρ.image g) * ζ ((σ ∪ ρ).image g))
        = isg g σ * c σ * Dual.eps σ * theta (σ.image g) (ρ.image g) * (δ * ζ ((σ ∪ ρ).image g)) := by ring
      _ = isg g σ * c σ * Dual.eps σ * (theta (σ.image g) (ρ.image g) * isg g (σ ∪ ρ)) * ζ (σ ∪ ρ) := by rw [← h1]; ring
      _ = (isg g σ * isg g σ) * (isg g ρ * (c σ * Dual.eps σ * (theta σ ρ * ζ (σ ∪ ρ)))) := by rw [h2]; ring
      _ = _ := by rw [h3, one_mul]
  · have hd' : ¬ Disjoint (σ.image g) (ρ.image g) := fun h => hd ((Finset.disjoint_image g.injective).1 h)
    unfold slant
    rw [ite_eq_right (fun h => hd' h.2), ite_eq_right (fun h => hd h.2)]; simp

end Act

section Half
variable {M M₁ : Type*} [AddCommGroup M] [AddCommGroup M₁] {D : M →ₗ[ℤ] M} {G : ℤ → Submodule ℤ M} {C F : Submodule ℤ M}
variable {D₁ : M₁ →ₗ[ℤ] M₁} {G₁ : ℤ → Submodule ℤ M₁} {E₁ : Submodule ℤ M₁} {Φ : M₁ →ₗ[ℤ] M} {k : ℤ}

/-- the data of a transport with a named map -/
structure Tr (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M) (F : Submodule ℤ M) (D₁ : M₁ →ₗ[ℤ] M₁) (G₁ : ℤ → Submodule ℤ M₁) (E₁ : Submodule ℤ M₁) (Φ : M₁ →ₗ[ℤ] M) (k : ℤ) : Prop where
  st : ∀ x ∈ E₁, D₁ x ∈ E₁
  cm : ∀ x ∈ E₁, Φ (D₁ x) = D (Φ x)
  mp : ∀ n : ℤ, (E₁ ⊓ G₁ n).map Φ = F ⊓ G (n + k)
  inj : ∀ x ∈ E₁, Φ x = 0 → x = 0

theorem half1 (hT : Tr D G F D₁ G₁ E₁ Φ k) (hDD : ∀ x, D (D x) = 0) (hG : ∀ n x, x ∈ G (n + 1) → D x ∈ G n) (hac : ∀ n, RelAcyclic D G F C n) (m : ℤ) {x : M} (hx : x ∈ C ⊓ G (m + k))
    (h0 : D x = 0) : ∃ z ∈ E₁ ⊓ G₁ m, D₁ z = 0 ∧ ∃ t ∈ C ⊓ G (m + k + 1), Φ z - x = D t := by
  obtain ⟨y, hy, h1⟩ := hac _ x hx (by rw [h0]; exact F.zero_mem)
  have h2 : x - D y ∈ F ⊓ G (m + k) := ⟨h1, Submodule.sub_mem _ hx.2 (hG _ _ hy.2)⟩
  rw [← hT.mp] at h2
  obtain ⟨z, hz, e⟩ := Submodule.mem_map.1 h2
  refine ⟨z, hz, hT.inj _ (hT.st z hz.1) ?_, -y, Submodule.neg_mem _ hy, ?_⟩
  · rw [hT.cm z hz.1, e, map_sub, h0, hDD, sub_zero]
  · rw [e, map_neg]; abel

theorem half2 (hT : Tr D G F D₁ G₁ E₁ Φ k) (hDD : ∀ x, D (D x) = 0) (hG : ∀ n x, x ∈ G (n + 1) → D x ∈ G n) (hac : ∀ n, RelAcyclic D G F C n) (m : ℤ) {z : M₁} (hz : z ∈ E₁ ⊓ G₁ m)
    {t : M} (ht : t ∈ C ⊓ G (m + k + 1)) (h : Φ z = D t) : ∃ z₁ ∈ E₁ ⊓ G₁ (m + 1), D₁ z₁ = z := by
  have h0 : Φ z ∈ F := by
    have : Φ z ∈ F ⊓ G (m + k) := by rw [← hT.mp]; exact Submodule.mem_map_of_mem hz
    exact this.1
  obtain ⟨s, hs, h1⟩ := hac _ t ht (by rw [← h]; exact h0)
  have h2 : t - D s ∈ F ⊓ G (m + 1 + k) := ⟨h1, by rw [show m + 1 + k = m + k + 1 by ring]; exact Submodule.sub_mem _ ht.2 (hG _ _ hs.2)⟩
  rw [← hT.mp] at h2
  obtain ⟨z₁, hz₁, e⟩ := Submodule.mem_map.1 h2
  refine ⟨z₁, hz₁, sub_eq_zero.1 (hT.inj _ (Submodule.sub_mem _ (hT.st _ hz₁.1) hz.1) ?_)⟩
  rw [map_sub, hT.cm _ hz₁.1, e, map_sub, hDD, h, sub_zero, sub_self]
end Half

/-- a relation between two modules that is total on both sides and compatible with two submodules gives an isomorphism of the quotients -/
theorem rel_equiv {P P' : Type*} [AddCommGroup P] [AddCommGroup P'] [iP : Module ℤ P] [iP' : Module ℤ P'] (Q : Submodule ℤ P) (Q' : Submodule ℤ P') (R : AddSubgroup (P × P'))
    (h1 : ∀ p, ∃ p', (p, p') ∈ R) (h2 : ∀ p', ∃ p, (p, p') ∈ R) (h3 : ∀ p p', (p, p') ∈ R → (p ∈ Q ↔ p' ∈ Q')) :
    ∃ e : (P ⧸ Q) ≃+ (P' ⧸ Q'), ∀ p p', (p, p') ∈ R → e (Submodule.Quotient.mk p) = Submodule.Quotient.mk p' := by
  obtain rfl : iP = AddCommGroup.toIntModule P := Subsingleton.elim _ _
  obtain rfl : iP' = AddCommGroup.toIntModule P' := Subsingleton.elim _ _
  let _ : Module ℤ (P ⧸ Q) := Submodule.Quotient.module Q
  let _ : Module ℤ (P' ⧸ Q') := Submodule.Quotient.module Q'
  choose f hf using h1
  have key : ∀ p p', (p, p') ∈ R → (Submodule.Quotient.mk (f p) : P' ⧸ Q') = Submodule.Quotient.mk p' := fun p p' h => by
    rw [Submodule.Quotient.eq]
    have := R.sub_mem (hf p) h
    rw [Prod.mk_sub_mk, sub_self] at this
    exact (h3 _ _ this).1 Q.zero_mem
  let F : P →ₗ[ℤ] P' ⧸ Q' :=
    { toFun := fun p => Submodule.Quotient.mk (f p)
      map_add' := fun a b => by rw [← Submodule.Quotient.mk_add]; exact key _ _ (R.add_mem (hf a) (hf b))
      map_smul' := fun r a => by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; exact key _ _ (by
          exact R.zsmul_mem (hf a) r) }
  have hk : LinearMap.ker F = Q := by
    ext p
    rw [LinearMap.mem_ker, h3 _ _ (hf p)]
    exact Submodule.Quotient.mk_eq_zero Q'
  have hs : Function.Surjective F := fun q => by
    obtain ⟨p', rfl⟩ := Submodule.Quotient.mk_surjective Q' q
    obtain ⟨p, hp⟩ := h2 p'
    exact ⟨p, key _ _ hp⟩
  let e0 : (P ⧸ Q) →ₗ[ℤ] P' ⧸ Q' := Q.liftQ F hk.ge
  refine ⟨(LinearEquiv.ofBijective e0 ⟨?_, ?_⟩).toAddEquiv, fun p p' h => key p p' h⟩
  · rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ hk.le
  · intro q; obtain ⟨p, rfl⟩ := hs q; exact ⟨Submodule.Quotient.mk p, rfl⟩

end FANEQV

/-! Part B: the relation of the two sides of Alexander duality in the double complex -/
namespace FANEQV
open F1
attribute [local instance high] Finset.decidableDforallFinset

section Abs
variable {V : Type} [LinearOrder V] [Fintype V]

theorem colTr (Δ : Finset (Finset V)) (A : Finset V) (hΔ : IsComplex Δ) :
    Tr (idcD Aᶜ) (gradeT V) (colSub Δ A) gbd (gradeC V) (supp (induced Δ A)) Cols.colPhi 1 := by
  open Cols in
  refine ⟨fun x hx => Chain.chainFacts.gbd_supp _ (isComplex_induced Δ A hΔ) x hx, ?_, ?_, ?_⟩
  · intro x hx
    ext σ ρ
    rw [idcD_apply, idcH_apply, idcU_apply, colPhi_apply]
    by_cases hσ : σ = ∅
    · subst hσ
      rw [ite_eq_left rfl]
      have e : colPhi x ∅ = x := by
        ext ρ
        rw [colPhi_apply, ite_eq_left rfl]
      rw [e]
      simp
    · rw [ite_eq_right hσ]
      have e : colPhi x σ = 0 := by
        ext ρ
        rw [colPhi_apply, ite_eq_right hσ]
        rfl
      rw [e, map_zero, Pi.zero_apply, zero_add]
      symm
      refine Finset.sum_eq_zero (fun v hv => ?_)
      rw [colPhi_apply]
      have hvB : v ∈ Aᶜ := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hv).1).2
      rw [(mem_supp_iff _ x).1 hx (insert v ρ) (insert_notMem_induced Δ A ρ v hvB)]
      simp
  · intro n
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [mem_colSub_iff]
        intro σ ρ h
        rw [colPhi_apply]
        split_ifs with hσ
        · exact (mem_supp_iff _ x).1 hx1 ρ (fun hρ => h ⟨hσ, hρ⟩)
        · rfl
      · rw [mem_gradeT_iff]
        intro σ ρ h
        rw [colPhi_apply]
        split_ifs
        · exact (mem_gradeC_iff _ x).1 hx2 ρ h
        · rfl
    · intro hy
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
      refine ⟨y ∅, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · rw [mem_supp_iff]
        intro s hs
        exact (mem_colSub_iff _ _ y).1 hy1 ∅ s (fun h => hs h.2)
      · rw [mem_gradeC_iff]
        intro s hs
        exact (mem_gradeT_iff _ y).1 hy2 ∅ s hs
      · ext σ ρ
        rw [colPhi_apply]
        split_ifs with hσ
        · rw [hσ]
        · exact ((mem_colSub_iff _ _ y).1 hy1 σ ρ (fun h => hσ h.1)).symm
  · intro x _ hx
    ext ρ
    have h := congrFun (congrFun hx ∅) ρ
    rw [colPhi_apply, ite_eq_left rfl] at h
    simpa using h

theorem rowTr {Δ : Finset (Finset V)} {d : ℤ} {ζ : Finset V → ℤ} (B : Finset V) (hΔ : IsHomologySphere Δ d) (hζ : IsOrient Δ d ζ) :
    Tr (idcD B) (gradeT V) (rowSub Δ B ζ) (gcobd (induced Δ B)) (gradeRev V) (supp (induced Δ B)) (Dual.phi ζ) d := by
  obtain ⟨hζ1, hζc, hζF⟩ := hζ
  exact ⟨fun x _ => Chain.chainFacts.gcobd_supp _ x, fun x hx => Dual.phi_comm Chain.chainFacts hΔ.1 B hζ1.1 hζc x hx,
    fun n => Dual.phi_map_grade Δ d ζ B hζ1.2 n, fun x hx h0 => Dual.phi_inj Sphere.sphereFacts B hΔ hζF x hx h0⟩

/-- the relation "homologous in the double complex" -/
def Rel (Δ : Finset (Finset V)) (ζ : Finset V → ℤ) (B : Finset V) (i : ℤ) (y z : Finset V → ℤ) : Prop :=
  ∃ t ∈ cellsT Δ B ⊓ gradeT V (i + 1 + 1), Cols.colPhi z - Dual.phi ζ y = idcD B t

variable {Δ : Finset (Finset V)} {d : ℤ} {ζ : Finset V → ℤ} (hΔ : IsHomologySphere Δ d) (hζ : IsOrient Δ d ζ) (A₀ : Finset V) (i : ℤ)

omit [LinearOrder V] [Fintype V] in
theorem grev [LinearOrder V] [Fintype V] : gradeRev V (i + 1 - d) = gradeC V (d - 1 - i) := by unfold gradeRev; congr 1; ring

include hΔ hζ in
theorem facts : colSub Δ A₀ ≤ cellsT Δ A₀ᶜ ∧ (∀ n, RelAcyclic (idcD A₀ᶜ) (gradeT V) (colSub Δ A₀) (cellsT Δ A₀ᶜ) n) ∧
    rowSub Δ A₀ᶜ ζ ≤ cellsT Δ A₀ᶜ ∧ ∀ n, RelAcyclic (idcD A₀ᶜ) (gradeT V) (rowSub Δ A₀ᶜ ζ) (cellsT Δ A₀ᶜ) n := by
  obtain ⟨-, h1, h2⟩ := Cols.colFacts Chain.chainFacts Δ A₀ hΔ.1
  obtain ⟨h3, h4⟩ := Rows.rowFacts Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts Δ d ζ A₀ᶜ hΔ hζ
  exact ⟨h1, h2, h3, h4⟩

include hΔ in
theorem col_in {n : ℤ} {z : Finset V → ℤ} (hz : z ∈ supp (induced Δ A₀) ⊓ gradeC V n) : Cols.colPhi z ∈ colSub Δ A₀ ⊓ gradeT V (n + 1) := by
  rw [← (colTr Δ A₀ hΔ.1).mp]; exact Submodule.mem_map_of_mem hz

include hΔ hζ in
theorem row_in {n : ℤ} {y : Finset V → ℤ} (hy : y ∈ supp (induced Δ A₀ᶜ) ⊓ gradeRev V n) : Dual.phi ζ y ∈ rowSub Δ A₀ᶜ ζ ⊓ gradeT V (n + d) := by
  rw [← (rowTr A₀ᶜ hΔ hζ).mp]; exact Submodule.mem_map_of_mem hy

include hΔ hζ in
theorem T1 {y : Finset V → ℤ} (hy : y ∈ supp (induced Δ A₀ᶜ) ⊓ gradeC V (d - 1 - i)) (h0 : gcobd (induced Δ A₀ᶜ) y = 0) :
    ∃ z ∈ supp (induced Δ A₀) ⊓ gradeC V i, gbd z = 0 ∧ Rel Δ ζ A₀ᶜ i y z := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hΔ hζ A₀
  rw [← grev] at hy
  have h := row_in hΔ hζ A₀ hy
  rw [show i + 1 - d + d = i + 1 by ring] at h
  exact half1 (colTr Δ A₀ hΔ.1) (Chain.chainFacts.idcD_idcD _) (Chain.chainFacts.idcD_grade _) f2 i ⟨f3 h.1, h.2⟩ (by rw [← (rowTr A₀ᶜ hΔ hζ).cm y hy.1, h0, map_zero])

include hΔ hζ in
theorem T2 {z : Finset V → ℤ} (hz : z ∈ supp (induced Δ A₀) ⊓ gradeC V i) (h0 : gbd z = 0) :
    ∃ y ∈ supp (induced Δ A₀ᶜ) ⊓ gradeC V (d - 1 - i), gcobd (induced Δ A₀ᶜ) y = 0 ∧ Rel Δ ζ A₀ᶜ i y z := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hΔ hζ A₀
  have h := col_in hΔ A₀ hz
  obtain ⟨y, hy, h1, t, ht, h2⟩ := half1 (rowTr A₀ᶜ hΔ hζ) (Chain.chainFacts.idcD_idcD _) (Chain.chainFacts.idcD_grade _) f4 (i + 1 - d) (x := Cols.colPhi z)
    ⟨f1 h.1, by rw [show i + 1 - d + d = i + 1 by ring]; exact h.2⟩ (by rw [← (colTr Δ A₀ hΔ.1).cm z hz.1, h0, map_zero])
  rw [grev] at hy
  rw [show i + 1 - d + d + 1 = i + 1 + 1 by ring] at ht
  exact ⟨y, hy, h1, -t, Submodule.neg_mem _ ht, by rw [map_neg, ← h2, neg_sub]⟩

include hΔ hζ in
theorem K1 {y z : Finset V → ℤ} (hz : z ∈ supp (induced Δ A₀) ⊓ gradeC V i) (h : Rel Δ ζ A₀ᶜ i y z)
    (hb : ∃ y₁ ∈ supp (induced Δ A₀ᶜ) ⊓ gradeC V (d - 1 - i - 1), gcobd (induced Δ A₀ᶜ) y₁ = y) : ∃ z₁ ∈ supp (induced Δ A₀) ⊓ gradeC V (i + 1), gbd z₁ = z := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hΔ hζ A₀
  obtain ⟨y₁, hy₁, rfl⟩ := hb
  obtain ⟨t, ht, e⟩ := h
  have hy₁' : y₁ ∈ supp (induced Δ A₀ᶜ) ⊓ gradeRev V (i + 1 + 1 - d) := by
    refine ⟨hy₁.1, ?_⟩; unfold gradeRev; rw [show -(i + 1 + 1 - d) = d - 1 - i - 1 by ring]; exact hy₁.2
  have h1 := row_in hΔ hζ A₀ hy₁'
  rw [show i + 1 + 1 - d + d = i + 1 + 1 by ring] at h1
  refine half2 (colTr Δ A₀ hΔ.1) (Chain.chainFacts.idcD_idcD _) (Chain.chainFacts.idcD_grade _) f2 i hz (t := t + Dual.phi ζ y₁) (Submodule.add_mem _ ht ⟨f3 h1.1, h1.2⟩) ?_
  rw [map_add, ← e, (rowTr A₀ᶜ hΔ hζ).cm y₁ hy₁.1]; abel

include hΔ hζ in
theorem K2 {y z : Finset V → ℤ} (hy : y ∈ supp (induced Δ A₀ᶜ) ⊓ gradeC V (d - 1 - i)) (h : Rel Δ ζ A₀ᶜ i y z)
    (hb : ∃ z₁ ∈ supp (induced Δ A₀) ⊓ gradeC V (i + 1), gbd z₁ = z) : ∃ y₁ ∈ supp (induced Δ A₀ᶜ) ⊓ gradeC V (d - 1 - i - 1), gcobd (induced Δ A₀ᶜ) y₁ = y := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hΔ hζ A₀
  obtain ⟨z₁, hz₁, rfl⟩ := hb
  obtain ⟨t, ht, e⟩ := h
  have h1 := col_in hΔ A₀ hz₁
  rw [← grev] at hy
  obtain ⟨y₁, hy₁, e₁⟩ := half2 (rowTr A₀ᶜ hΔ hζ) (Chain.chainFacts.idcD_idcD _) (Chain.chainFacts.idcD_grade _) f4 (i + 1 - d) hy (t := Cols.colPhi z₁ - t)
    (by rw [show i + 1 - d + d + 1 = i + 1 + 1 by ring]; exact Submodule.sub_mem _ ⟨f1 h1.1, h1.2⟩ ht)
    (by rw [map_sub, ← e, (colTr Δ A₀ hΔ.1).cm z₁ hz₁.1]; abel)
  refine ⟨y₁, ⟨hy₁.1, ?_⟩, e₁⟩
  have := hy₁.2
  unfold gradeRev at this
  rwa [show -(i + 1 - d + 1) = d - 1 - i - 1 by ring] at this

include hΔ hζ in
/-- a boundary is related to zero -/
theorem K0 {z : Finset V → ℤ} (hb : ∃ z₁ ∈ supp (induced Δ A₀) ⊓ gradeC V (i + 1), gbd z₁ = z) : Rel Δ ζ A₀ᶜ i 0 z := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hΔ hζ A₀
  obtain ⟨z₁, hz₁, rfl⟩ := hb
  have h1 := col_in hΔ A₀ hz₁
  exact ⟨Cols.colPhi z₁, ⟨f1 h1.1, h1.2⟩, by rw [map_zero, sub_zero, (colTr Δ A₀ hΔ.1).cm z₁ hz₁.1]⟩

omit hΔ hζ in
theorem Rel_add {B : Finset V} {y z y' z' : Finset V → ℤ} (h : Rel Δ ζ B i y z) (h' : Rel Δ ζ B i y' z') : Rel Δ ζ B i (y + y') (z + z') := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨t', ht', e'⟩ := h'
  exact ⟨t + t', Submodule.add_mem _ ht ht', by rw [map_add, map_add, map_add, ← e, ← e']; abel⟩

omit hΔ hζ in
theorem Rel_neg {B : Finset V} {y z : Finset V → ℤ} (h : Rel Δ ζ B i y z) : Rel Δ ζ B i (-y) (-z) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨-t, Submodule.neg_mem _ ht, by rw [map_neg, map_neg, map_neg, ← e]; abel⟩

theorem Rel_act {B : Finset V} (g : Equiv.Perm V) (hg : ∀ s, s ∈ Δ ↔ s.image g ∈ Δ) (hB : B.image g = B) {δ : ℤ} (hδ : A g ζ = δ • ζ) {y z : Finset V → ℤ}
    (h : Rel Δ ζ B i y z) : Rel Δ ζ B i (δ • A g y) (A g z) := by
  obtain ⟨t, ht, e⟩ := h
  refine ⟨AA g t, ⟨fun σ ρ h' => ?_, fun σ ρ h' => ?_⟩, by rw [colPhi_A, phi_A g hδ, ← map_sub, e, idcD_AA g hB]⟩
  · obtain ⟨σ, rfl⟩ := fw g σ
    obtain ⟨ρ, rfl⟩ := fw g ρ
    rw [AA_im, ht.1 σ ρ, mul_zero]
    rintro ⟨h1, h2, h3⟩
    exact h' ⟨by rw [← hB]; exact Finset.image_subset_image h1, (Finset.disjoint_image g.injective).2 h2, by rw [← Finset.image_union]; exact (hg _).1 h3⟩
  · obtain ⟨σ, rfl⟩ := fw g σ
    obtain ⟨ρ, rfl⟩ := fw g ρ
    rw [AA_im, ht.2 σ ρ (by rwa [Finset.card_image_of_injective _ g.injective] at h'), mul_zero]

end Abs

end FANEQV

/-! Part C: transfer to the vertices of a complex, and the abstract theorem -/
namespace FANEQV
open F1
attribute [local instance high] Finset.decidableDforallFinset

theorem sphere_res {V : Type} [LinearOrder V] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N) : IsHomologySphere (F11.Iso.res Ψ) N := by
  have h := hΨ
  rw [← F11.Iso.push_res Ψ (F11.Iso.subset_verts_of_isComplex Ψ hΨ.1)] at h
  exact (F10.Stellar.push_isHomologySphere_iff _ _ N).1 h

attribute [local instance 100000] LinearOrder.toDecidableEq

theorem mem_ind {V : Type} [LinearOrder V] {Δ : Finset (Finset V)} {A s : Finset V} : s ∈ induced Δ A ↔ s ∈ Δ ∧ s ⊆ A := by
  unfold induced; exact Finset.mem_filter

section Transfer
variable {V : Type} [LinearOrder V] (S : Finset V)

/-- the inclusion of the vertices in `S` -/
abbrev jj : {x // x ∈ S} ↪ V := Function.Embedding.subtype (· ∈ S)

/-- the complex on the subtype -/
def rs (K : Finset (Finset V)) : Finset (Finset {x // x ∈ S}) := K.image fun s => s.subtype (· ∈ S)

variable {S}

theorem sub_map {s : Finset V} (h : s ⊆ S) : (s.subtype (· ∈ S)).map (jj S) = s := by
  ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, h hx⟩, hx, rfl⟩

theorem map_sub' (s : Finset {x // x ∈ S}) : (s.map (jj S)).subtype (· ∈ S) = s := by
  ext x; simp

variable {K : Finset (Finset V)} (hK : ∀ s ∈ K, s ⊆ S)

include hK in
theorem mem_rs {s : Finset {x // x ∈ S}} : s ∈ rs S K ↔ s.map (jj S) ∈ K := by
  unfold rs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; rwa [sub_map (hK t ht)]
  · intro h; exact ⟨_, h, map_sub' s⟩

include hK in
theorem mem_fc {n : ℤ} {s : Finset {x // x ∈ S}} : s ∈ faces (rs S K) n ↔ s.map (jj S) ∈ faces K n := by
  unfold faces; rw [Finset.mem_filter, Finset.mem_filter, mem_rs hK, Finset.card_map]

/-- the bijection of the faces -/
def fe (n : ℤ) : faces (rs S K) n ≃ faces K n where
  toFun s := ⟨s.1.map (jj S), (mem_fc hK).1 s.2⟩
  invFun s := ⟨s.1.subtype (· ∈ S), (mem_fc hK).2 (by rw [sub_map (hK _ (Finset.mem_filter.1 s.2).1)]; exact s.2)⟩
  left_inv s := Subtype.ext (map_sub' s.1)
  right_inv s := Subtype.ext (sub_map (hK _ (Finset.mem_filter.1 s.2).1))

/-- the isomorphism of the chain groups -/
def TT (n : ℤ) : Chains K n ≃ₗ[ℤ] Chains (rs S K) n := LinearEquiv.funCongrLeft ℤ ℤ (fe hK n)

theorem TT_apply (n : ℤ) (z : Chains K n) (s : faces (rs S K) n) : TT hK n z s = z (fe hK n s) := rfl

theorem bd_TT (m n : ℤ) (z : Chains K m) : bd (rs S K) m n (TT hK m z) = TT hK n (bd K m n z) := by
  funext t
  rw [TT_apply, Bridge.bd_apply', Bridge.bd_apply']
  refine Fintype.sum_equiv (fe hK m) _ _ fun s => ?_
  rw [TT_apply]
  congr 1
  unfold bdMatrix
  change _ = ∑ v ∈ s.1.map (jj S), if (s.1.map (jj S)).erase v = t.1.map (jj S) then sign (s.1.map (jj S)) v else 0
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : sign (s.1.map (jj S)) (jj S v) = sign s.1 v := by
    unfold sign; congr 1; rw [Finset.filter_map, Finset.card_map]; rfl
  rw [← Finset.map_erase, h1]
  simp only [Finset.map_inj]

/-- chains as functions on the finite sets of the subtype -/
def XX (n : ℤ) : Chains K n →ₗ[ℤ] (Finset {x // x ∈ S} → ℤ) := Bridge.extZ (rs S K) n ∘ₗ (TT hK n).toLinearMap
/-- cochains as functions on the finite sets of the subtype -/
def YY (n : ℤ) (φ : Cochains K n) : Finset {x // x ∈ S} → ℤ := Bridge.dualExt (rs S K) n (φ ∘ₗ (TT hK n).symm.toLinearMap)

theorem YY_add (n : ℤ) (a b : Cochains K n) : YY hK n (a + b) = YY hK n a + YY hK n b := by
  unfold YY; rw [LinearMap.add_comp, map_add]
theorem YY_smul (n : ℤ) (r : ℤ) (a : Cochains K n) : YY hK n (r • a) = r • YY hK n a := by
  unfold YY; rw [LinearMap.smul_comp, map_smul]

theorem XX_mem (n : ℤ) (z : Chains K n) : XX hK n z ∈ supp (rs S K) ⊓ gradeC _ n := Bridge.extZ_mem _ _ _
theorem YY_mem (n : ℤ) (z : Cochains K n) : YY hK n z ∈ supp (rs S K) ⊓ gradeC _ n := Bridge.dualExt_mem _ _ _
theorem XX_inj {n : ℤ} {z z' : Chains K n} (h : XX hK n z = XX hK n z') : z = z' := (TT hK n).injective (Bridge.extZ_injective _ _ h)
theorem YY_inj {n : ℤ} {z z' : Cochains K n} (h : YY hK n z = YY hK n z') : z = z' := by
  have h1 := Bridge.dualExt_injective _ _ h
  refine LinearMap.ext fun x => ?_
  have h2 := congrArg (fun f => f (TT hK n x)) h1
  simpa using h2
theorem XX_surj {n : ℤ} {y : Finset {x // x ∈ S} → ℤ} (hy : y ∈ supp (rs S K) ⊓ gradeC _ n) : ∃ z, XX hK n z = y :=
  ⟨(TT hK n).symm fun t => y t.1, by
    change Bridge.extZ _ _ (TT hK n _) = y
    rw [LinearEquiv.apply_symm_apply]; exact Bridge.extZ_surj hy⟩
theorem YY_surj {n : ℤ} {y : Finset {x // x ∈ S} → ℤ} (hy : y ∈ supp (rs S K) ⊓ gradeC _ n) : ∃ z, YY hK n z = y :=
  ⟨Bridge.ofCoord (rs S K) n (fun t => y t.1) ∘ₗ (TT hK n).toLinearMap, by
    unfold YY
    rw [LinearMap.comp_assoc, show (TT hK n).toLinearMap ∘ₗ (TT hK n).symm.toLinearMap = LinearMap.id by ext x; simp, LinearMap.comp_id]
    exact Bridge.dualExt_surj hy⟩

theorem XX_bd (hc : IsComplex (rs S K)) (m n : ℤ) (h : m = n + 1) (z : Chains K m) : gbd (XX hK m z) = XX hK n (bd K m n z) := by
  change gbd (Bridge.extZ _ _ (TT hK m z)) = Bridge.extZ _ _ (TT hK n _)
  rw [← bd_TT, Bridge.extZ_bd _ hc m n h]

theorem YY_cobd (m n : ℤ) (h : m = n + 1) (φ : Cochains K n) : gcobd (rs S K) (YY hK n φ) = YY hK m (cobd K n m φ) := by
  unfold YY
  rw [← Bridge.dualExt_cobd _ m n h]
  congr 1
  ext x
  change φ ((TT hK n).symm (bd _ m n _)) = φ (bd K m n ((TT hK m).symm _))
  congr 1
  rw [LinearEquiv.symm_apply_eq, ← bd_TT, LinearEquiv.apply_symm_apply]

theorem isg_map (u : V → V) (g : Equiv.Perm {x // x ∈ S}) (hu : ∀ x : {x // x ∈ S}, u x = g x) (s : Finset {x // x ∈ S}) : isg u (s.map (jj S)) = isg g s := by
  unfold isg
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun y _ => ?_
  simp only [Function.Embedding.subtype_apply, hu, Subtype.coe_lt_coe]

theorem im_map (u : V → V) (g : Equiv.Perm {x // x ∈ S}) (hu : ∀ x : {x // x ∈ S}, u x = g x) (s : Finset {x // x ∈ S}) : (s.map (jj S)).image u = (s.image g).map (jj S) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨g a, ⟨a, ha, rfl⟩, (hu a).symm⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ⟨a, ha, rfl⟩, hu a⟩

theorem XX_push (u : V → V) (g : Equiv.Perm {x // x ∈ S}) (hu : ∀ x : {x // x ∈ S}, u x = g x) (hg : ∀ s, s ∈ rs S K ↔ s.image g ∈ rs S K) (n : ℤ) (z : Chains K n) :
    XX hK n (push K n u z) = A g (XX hK n z) := by
  funext t
  obtain ⟨s, rfl⟩ := fw g t
  rw [A_im]
  have hf : s ∈ faces (rs S K) n ↔ s.image g ∈ faces (rs S K) n := by
    unfold faces; rw [Finset.mem_filter, Finset.mem_filter, ← hg, Finset.card_image_of_injective _ g.injective]
  by_cases h : s ∈ faces (rs S K) n
  · change Bridge.extZ _ _ (TT hK n _) _ = _ * Bridge.extZ _ _ (TT hK n _) _
    rw [Bridge.extZ_of_mem _ h, Bridge.extZ_of_mem _ (hf.1 h), TT_apply, TT_apply]
    change ∑ r : faces K n, (if (r : Finset V).image u = (s.image g).map (jj S) then isg u (r : Finset V) else 0) * z r = _
    rw [Finset.sum_eq_single (fe hK n ⟨s, h⟩)]
    · change (if (s.map (jj S)).image u = _ then isg u (s.map (jj S)) else 0) * _ = _
      rw [im_map u g hu, ite_eq_left rfl, isg_map u g hu]
    · intro r _ hr
      rw [ite_eq_right, zero_mul]
      intro e
      apply hr
      obtain ⟨r, rfl⟩ := (fe hK n).surjective r
      change ((r : Finset {x // x ∈ S}).map (jj S)).image u = _ at e
      rw [im_map u g hu, Finset.map_inj] at e
      exact congrArg _ (Subtype.ext (Finset.image_injective g.injective e))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · change Bridge.extZ _ _ (TT hK n _) _ = _ * Bridge.extZ _ _ (TT hK n _) _
    rw [Bridge.extZ_of_notMem _ h, Bridge.extZ_of_notMem _ (fun h' => h (hf.2 h')), mul_zero]

omit [LinearOrder V] in
theorem isg_inv [LinearOrder V] (g : Equiv.Perm V) (s : Finset V) : isg g.symm (s.image g) = isg g s := by
  unfold isg
  rw [Finset.prod_image fun x _ y _ h => g.injective h]
  simp_rw [Finset.prod_image fun x _ y _ h => g.injective h, Equiv.symm_apply_apply]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => by simp only [and_comm]

theorem YY_push (u' : V → V) (g : Equiv.Perm {x // x ∈ S}) (hu : ∀ x : {x // x ∈ S}, u' x = g.symm x) (hg : ∀ s, s ∈ rs S K ↔ s.image g ∈ rs S K) (n : ℤ) (φ : Cochains K n) :
    YY hK n (φ ∘ₗ push K n u') = A g (YY hK n φ) := by
  have hg' : ∀ s, s ∈ rs S K ↔ s.image g.symm ∈ rs S K := fun s => by rw [hg (s.image g.symm), Finset.image_image]; simp
  funext t
  obtain ⟨s, rfl⟩ := fw g t
  rw [A_im]
  have hf : ∀ s, s ∈ faces (rs S K) n ↔ s.image g ∈ faces (rs S K) n := fun s => by
    unfold faces; rw [Finset.mem_filter, Finset.mem_filter, ← hg, Finset.card_image_of_injective _ g.injective]
  by_cases h : s ∈ faces (rs S K) n
  · unfold YY
    rw [Bridge.dualExt_apply, Bridge.dualExt_apply, Bridge.extZ_of_mem _ h, Bridge.extZ_of_mem _ ((hf s).1 h)]
    change φ (push K n u' ((TT hK n).symm fun j => if (⟨s.image g, (hf s).1 h⟩ : faces (rs S K) n) = j then 1 else 0)) =
      isg g s * φ ((TT hK n).symm fun j => if (⟨s, h⟩ : faces (rs S K) n) = j then 1 else 0)
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    apply XX_inj hK
    rw [XX_push hK u' g.symm hu hg', map_smul]
    funext r
    have e : ∀ f : Chains (rs S K) n, XX hK n ((TT hK n).symm f) = Bridge.extZ (rs S K) n f := fun f => by
      change Bridge.extZ _ _ (TT hK n _) = _; rw [LinearEquiv.apply_symm_apply]
    rw [e, e, Pi.smul_apply, smul_eq_mul]
    change isg g.symm (r.image g) * Bridge.extZ _ _ _ (r.image g) = _
    by_cases hr : r ∈ faces (rs S K) n
    · rw [Bridge.extZ_of_mem _ hr, Bridge.extZ_of_mem _ ((hf r).1 hr), isg_inv]
      by_cases hrs : s = r
      · subst hrs; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun h' => hrs (Finset.image_injective g.injective (congrArg Subtype.val h'))), ite_eq_right (fun h' => hrs (congrArg Subtype.val h')), mul_zero, mul_zero]
    · rw [Bridge.extZ_of_notMem _ hr, Bridge.extZ_of_notMem _ (fun h' => hr ((hf r).2 h')), mul_zero, mul_zero]
  · unfold YY
    rw [Bridge.dualExt_apply, Bridge.dualExt_apply, Bridge.extZ_of_notMem _ h, Bridge.extZ_of_notMem _ (fun h' => h ((hf s).2 h')), mul_zero]

end Transfer

/-- Alexander duality for two complementary classes of vertices, by one isomorphism that commutes up to the sign `δ` with every symmetry `u` that acts on the top cycles
by `δ` -/
theorem equivariant_duality {V : Type} [LinearOrder V] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N) (c₀ : Chains Ψ N) (hc₀ : bd Ψ N (N - 1) c₀ = 0)
    (hc₁ : ∀ F, c₀ F = 1 ∨ c₀ F = -1) (A₀ A₁ : Finset V)
    (hcov : F11.verts Ψ ⊆ A₀ ∪ A₁) (hdis : Disjoint A₀ A₁) (i : ℤ) :
    ∃ e : cohomology (induced Ψ A₁) (N - 1 - i) ≃+ homology (induced Ψ A₀) i, ∀ (u : Equiv.Perm V) (δ : ℤ), (∀ s, s ∈ Ψ ↔ s.image u ∈ Ψ) → (∀ x ∈ F11.verts Ψ, x ∈ A₀ ↔ u x ∈ A₀) →
      δ * δ = 1 → push Ψ N u c₀ = δ • c₀ →
      (∀ z, bd (induced Ψ A₀) i (i - 1) z = 0 → bd (induced Ψ A₀) i (i - 1) (push (induced Ψ A₀) i u z) = 0) ∧
      (∀ φ, cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1) φ = 0 → cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1) (φ ∘ₗ push (induced Ψ A₁) (N - 1 - i) u.symm) = 0) ∧
      ∀ (φ φ' : LinearMap.ker (cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1))) (z z' : LinearMap.ker (bd (induced Ψ A₀) i (i - 1))),
        φ'.1 = φ.1 ∘ₗ push (induced Ψ A₁) (N - 1 - i) u.symm → z'.1 = push (induced Ψ A₀) i u z.1 →
          e (Submodule.Quotient.mk φ) = Submodule.Quotient.mk z → e (Submodule.Quotient.mk φ') = δ • Submodule.Quotient.mk z' := by
  classical
  have hsub : ∀ s ∈ Ψ, s ⊆ F11.verts Ψ := F11.Iso.subset_verts_of_isComplex Ψ hΨ.1
  have hS : IsHomologySphere (rs (F11.verts Ψ) Ψ) N := by
    have e : rs (F11.verts Ψ) Ψ = F11.Iso.res Ψ := by
      ext s; rw [mem_rs hsub, F11.Iso.mem_res Ψ hsub]
    rw [e]; exact sphere_res Ψ N hΨ
  let ζ := XX hsub N c₀
  have hζ : IsOrient (rs (F11.verts Ψ) Ψ) N ζ := by
    refine ⟨XX_mem hsub N c₀, by rw [XX_bd hsub hS.1 N (N - 1) (by ring), hc₀, map_zero], fun F hF hFc => ?_⟩
    have hF' : F ∈ faces (rs (F11.verts Ψ) Ψ) N := Finset.mem_filter.2 ⟨hF, hFc⟩
    change Bridge.extZ _ _ (TT hsub N c₀) F = 1 ∨ Bridge.extZ _ _ (TT hsub N c₀) F = -1
    rw [Bridge.extZ_of_mem _ hF', TT_apply]; exact hc₁ _
  let B₀ : Finset {x // x ∈ F11.verts Ψ} := A₀.subtype (· ∈ F11.verts Ψ)
  have h0 : ∀ s ∈ induced Ψ A₀, s ⊆ F11.verts Ψ := fun s hs => hsub s (Finset.mem_filter.1 hs).1
  have h1 : ∀ s ∈ induced Ψ A₁, s ⊆ F11.verts Ψ := fun s hs => hsub s (Finset.mem_filter.1 hs).1
  have m0 : ∀ x : {x // x ∈ F11.verts Ψ}, x ∈ B₀ ↔ x.1 ∈ A₀ := fun x => Finset.mem_subtype
  have m1 : ∀ x : {x // x ∈ F11.verts Ψ}, x ∈ B₀ᶜ ↔ x.1 ∈ A₁ := fun x => by
    rw [Finset.mem_compl, m0]
    constructor
    · intro h; exact (Finset.mem_union.1 (hcov x.2)).resolve_left h
    · exact fun h h' => Finset.disjoint_left.1 hdis h' h
  have e0 : rs (F11.verts Ψ) (induced Ψ A₀) = induced (rs (F11.verts Ψ) Ψ) B₀ := by
    ext s
    rw [mem_rs h0, mem_ind, mem_ind, mem_rs hsub]
    refine and_congr_right fun _ => ⟨fun h x hx => (m0 x).2 (h (Finset.mem_map_of_mem _ hx)), fun h x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (m0 y).1 (h hy)
  have e1 : rs (F11.verts Ψ) (induced Ψ A₁) = induced (rs (F11.verts Ψ) Ψ) B₀ᶜ := by
    ext s
    rw [mem_rs h1, mem_ind, mem_ind, mem_rs hsub]
    refine and_congr_right fun _ => ⟨fun h x hx => (m1 x).2 (h (Finset.mem_map_of_mem _ hx)), fun h x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (m1 y).1 (h hy)
  have c0 : IsComplex (rs (F11.verts Ψ) (induced Ψ A₀)) := by rw [e0]; exact Sphere.isComplex_induced _ _ hS.1
  have x0 : ∀ (n : ℤ) z, XX h0 n z ∈ supp (induced (rs (F11.verts Ψ) Ψ) B₀) ⊓ gradeC _ n := fun n z => by rw [← e0]; exact XX_mem h0 n z
  have y0 : ∀ (n : ℤ) z, YY h1 n z ∈ supp (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ) ⊓ gradeC _ n := fun n z => by rw [← e1]; exact YY_mem h1 n z
  have cyc : ∀ z, bd (induced Ψ A₀) i (i - 1) z = 0 ↔ gbd (XX h0 i z) = 0 := fun z => by
    rw [XX_bd h0 c0 i (i - 1) (by ring)]
    exact ⟨fun h => by rw [h, map_zero], fun h => XX_inj h0 (by rw [h, map_zero])⟩
  have YY0 : ∀ n, YY h1 n 0 = 0 := fun n => by have := YY_smul h1 n 0 0; rwa [zero_smul, zero_smul] at this
  have coc : ∀ φ, cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1) φ = 0 ↔ gcobd (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ) (YY h1 (N - 1 - i) φ) = 0 := fun φ => by
    rw [← e1, YY_cobd h1 (N - 1 - i + 1) (N - 1 - i) rfl]
    exact ⟨fun h => by rw [h, YY0], fun h => YY_inj h1 (by rw [h, YY0])⟩
  have bcyc : ∀ z : LinearMap.ker (bd (induced Ψ A₀) i (i - 1)), z ∈ (LinearMap.range (bd (induced Ψ A₀) (i + 1) i)).comap (LinearMap.ker (bd (induced Ψ A₀) i (i - 1))).subtype ↔
      ∃ z₁ ∈ supp (induced (rs (F11.verts Ψ) Ψ) B₀) ⊓ gradeC _ (i + 1), gbd z₁ = XX h0 i z.1 := fun z => by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨XX h0 (i + 1) y, x0 _ _, by rw [XX_bd h0 c0 (i + 1) i rfl, hy]; rfl⟩
    · rintro ⟨z₁, hz₁, e⟩
      rw [← e0] at hz₁
      obtain ⟨y, rfl⟩ := XX_surj h0 hz₁
      exact ⟨y, XX_inj h0 (by rw [← XX_bd h0 c0 (i + 1) i rfl, e]; rfl)⟩
  have bcoc : ∀ φ : LinearMap.ker (cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1)),
      φ ∈ (LinearMap.range (cobd (induced Ψ A₁) (N - 1 - i - 1) (N - 1 - i))).comap (LinearMap.ker (cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1))).subtype ↔
      ∃ y₁ ∈ supp (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ) ⊓ gradeC _ (N - 1 - i - 1), gcobd (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ) y₁ = YY h1 (N - 1 - i) φ.1 := fun φ => by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨YY h1 (N - 1 - i - 1) y, y0 _ _, by rw [← e1, YY_cobd h1 (N - 1 - i) (N - 1 - i - 1) (by ring), hy]; rfl⟩
    · rintro ⟨z₁, hz₁, e⟩
      rw [← e1] at hz₁
      obtain ⟨y, rfl⟩ := YY_surj h1 hz₁
      exact ⟨y, YY_inj h1 (by rw [← YY_cobd h1 (N - 1 - i) (N - 1 - i - 1) (by ring), e1, e]; rfl)⟩
  let R : AddSubgroup (LinearMap.ker (cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1)) × LinearMap.ker (bd (induced Ψ A₀) i (i - 1))) :=
    { carrier := {q | Rel (rs (F11.verts Ψ) Ψ) ζ B₀ᶜ i (YY h1 _ q.1.1) (XX h0 _ q.2.1)}
      add_mem' := fun {a b} ha hb => by
        have := Rel_add i ha hb
        rw [← YY_add, ← map_add] at this; exact this
      zero_mem' := by
        change Rel _ _ _ _ (YY h1 _ 0) (XX h0 _ 0)
        rw [YY0, map_zero]; exact K0 hS hζ B₀ i ⟨0, Submodule.zero_mem _, map_zero _⟩
      neg_mem' := fun {a} ha => by
        have := Rel_neg i ha
        have e : YY h1 _ (-a.1.1) = -YY h1 (N - 1 - i) a.1.1 := by rw [← neg_one_smul ℤ, YY_smul, neg_one_smul]
        change Rel _ _ _ _ (YY h1 _ (-a.1.1)) (XX h0 _ (-a.2.1))
        rw [e, map_neg]; exact this }
  have mR : ∀ φ z, (φ, z) ∈ R ↔ Rel (rs (F11.verts Ψ) Ψ) ζ B₀ᶜ i (YY h1 _ φ.1) (XX h0 _ z.1) := fun _ _ => Iff.rfl
  obtain ⟨e, he⟩ := rel_equiv ((LinearMap.range (cobd (induced Ψ A₁) (N - 1 - i - 1) (N - 1 - i))).comap (LinearMap.ker (cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1))).subtype)
    ((LinearMap.range (bd (induced Ψ A₀) (i + 1) i)).comap (LinearMap.ker (bd (induced Ψ A₀) i (i - 1))).subtype) R
    (fun φ => by
      obtain ⟨z, hz, hz0, hr⟩ := T1 hS hζ B₀ i (y0 _ φ.1) ((coc _).1 (LinearMap.mem_ker.1 φ.2))
      rw [← e0] at hz
      obtain ⟨z, rfl⟩ := XX_surj h0 hz
      exact ⟨⟨z, LinearMap.mem_ker.2 ((cyc z).2 hz0)⟩, hr⟩)
    (fun z => by
      obtain ⟨y, hy, hy0, hr⟩ := T2 hS hζ B₀ i (x0 _ z.1) ((cyc _).1 (LinearMap.mem_ker.1 z.2))
      rw [← e1] at hy
      obtain ⟨y, rfl⟩ := YY_surj h1 hy
      exact ⟨⟨y, LinearMap.mem_ker.2 ((coc y).2 hy0)⟩, hr⟩)
    (fun φ z h => by
      rw [bcoc, bcyc]
      exact ⟨K1 hS hζ B₀ i (x0 _ _) h, K2 hS hζ B₀ i (y0 _ _) h⟩)
  refine ⟨e, fun u δ hu hA hδ htop => ?_⟩
  have hv : ∀ x, x ∈ F11.verts Ψ ↔ u x ∈ F11.verts Ψ := fun x => by
    rw [F11.Iso.mem_verts, F11.Iso.mem_verts, hu {x}, Finset.image_singleton]
  let g : Equiv.Perm {x // x ∈ F11.verts Ψ} :=
    { toFun := fun x => ⟨u x.1, (hv _).1 x.2⟩
      invFun := fun x => ⟨u.symm x.1, (hv _).2 (by rw [Equiv.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (u.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (u.apply_symm_apply _) }
  have hug : ∀ x : {x // x ∈ F11.verts Ψ}, u x = g x := fun _ => rfl
  have hug' : ∀ x : {x // x ∈ F11.verts Ψ}, u.symm x = g.symm x := fun _ => rfl
  have g0 : ∀ s, s ∈ rs (F11.verts Ψ) Ψ ↔ s.image g ∈ rs (F11.verts Ψ) Ψ := fun s => by rw [mem_rs hsub, mem_rs hsub, hu, im_map u g hug]
  have gB : ∀ x, x ∈ B₀ ↔ g x ∈ B₀ := fun x => by rw [m0, m0]; exact hA x.1 x.2
  have imB : B₀ᶜ.image g = B₀ᶜ := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [Finset.mem_compl, ← gB]; exact Finset.mem_compl.1 hy
    · intro hx; exact ⟨g.symm x, by rw [Finset.mem_compl, gB, Equiv.apply_symm_apply]; exact Finset.mem_compl.1 hx, by simp⟩
  have sB : ∀ (C : Finset {x // x ∈ F11.verts Ψ}), (∀ x, x ∈ C ↔ g x ∈ C) → ∀ s, s ∈ induced (rs (F11.verts Ψ) Ψ) C ↔ s.image g ∈ induced (rs (F11.verts Ψ) Ψ) C := fun C hC s => by
    rw [mem_ind, mem_ind, ← g0]
    refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => (hC x).2 (h (Finset.mem_image_of_mem _ hx))⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hC y).1 (h hy)
  have hg0 : ∀ s, s ∈ rs (F11.verts Ψ) (induced Ψ A₀) ↔ s.image g ∈ rs (F11.verts Ψ) (induced Ψ A₀) := by rw [e0]; exact sB B₀ gB
  have hg1 : ∀ s, s ∈ rs (F11.verts Ψ) (induced Ψ A₁) ↔ s.image g ∈ rs (F11.verts Ψ) (induced Ψ A₁) := by
    rw [e1]; exact sB _ fun x => by rw [Finset.mem_compl, Finset.mem_compl, gB]
  have hζδ : A g ζ = δ • ζ := by
    change A g (XX hsub N c₀) = δ • XX hsub N c₀
    rw [← XX_push hsub u g hug g0, htop, map_smul]
  have pz : ∀ z, XX h0 i (push _ i u z) = A g (XX h0 i z) := XX_push h0 u g hug hg0 i
  have pφ : ∀ φ, YY h1 (N - 1 - i) (φ ∘ₗ push _ _ u.symm) = A g (YY h1 (N - 1 - i) φ) := YY_push h1 u.symm g hug' hg1 _
  refine ⟨fun z hz => ?_, fun φ hφ => ?_, fun φ φ' z z' hφ hz hez => ?_⟩
  · rw [cyc] at hz ⊢; rw [pz, gbd_A, hz, map_zero]
  · obtain ⟨z, hr⟩ : ∃ z, (⟨φ, LinearMap.mem_ker.2 hφ⟩, z) ∈ R := by
      obtain ⟨z, hz, hz0, hr⟩ := T1 hS hζ B₀ i (y0 _ φ) ((coc _).1 hφ)
      rw [← e0] at hz
      obtain ⟨z, rfl⟩ := XX_surj h0 hz
      exact ⟨⟨z, LinearMap.mem_ker.2 ((cyc z).2 hz0)⟩, hr⟩
    have h2 := Rel_act i g g0 imB hζδ ((mR _ _).1 hr)
    rw [coc, pφ]
    -- the image is related to a cycle, and the row map is injective
    have hy1 : A g (YY h1 (N - 1 - i) φ) ∈ supp (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ) := by rw [← pφ]; exact (y0 _ _).1
    have tr := rowTr B₀ᶜ hS hζ
    have h3 : ∀ y ∈ supp (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ), gcobd (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ) (δ • y) = 0 → gcobd (induced (rs (F11.verts Ψ) Ψ) B₀ᶜ) y = 0 := fun y _ h => by
      have := congrArg (fun q => δ • q) h
      simpa only [map_smul, smul_smul, hδ, one_smul, smul_zero] using this
    refine h3 _ hy1 (tr.inj _ (tr.st _ (Submodule.smul_mem _ _ hy1)) ?_)
    rw [tr.cm _ (Submodule.smul_mem _ _ hy1), phi_A g hζδ, idcD_AA g imB, ← tr.cm _ (y0 _ φ).1, (coc φ).1 hφ, map_zero, map_zero]
  · -- the pair `(φ, z)` is related
    obtain ⟨z₁, hr⟩ : ∃ z₁, (φ, z₁) ∈ R := by
      obtain ⟨z, hz, hz0, hr⟩ := T1 hS hζ B₀ i (y0 _ φ.1) ((coc _).1 (LinearMap.mem_ker.1 φ.2))
      rw [← e0] at hz
      obtain ⟨z, rfl⟩ := XX_surj h0 hz
      exact ⟨⟨z, LinearMap.mem_ker.2 ((cyc z).2 hz0)⟩, hr⟩
    have h4 := (Submodule.Quotient.eq _).1 (hez.symm.trans (he _ _ hr))
    have h5 : ((0 : LinearMap.ker (cobd (induced Ψ A₁) (N - 1 - i) (N - 1 - i + 1))), z - z₁) ∈ R := by
      rw [mR]
      have := K0 hS hζ B₀ i ((bcyc _).1 h4)
      change Rel _ _ _ _ (YY h1 _ 0) _
      rw [YY0]; exact this
    have h6 : (φ, z) ∈ R := by have := R.add_mem hr h5; rwa [Prod.mk_add_mk, add_zero, add_sub_cancel] at this
    have h7 : (δ • φ', z') ∈ R := by
      rw [mR]
      change Rel _ _ _ _ (YY h1 _ (δ • φ'.1)) _
      rw [YY_smul, hφ, hz, pφ, pz]
      exact Rel_act i g g0 imB hζδ ((mR _ _).1 h6)
    have h8 := R.zsmul_mem h7 δ
    have h9 : δ • (δ • φ', z') = (φ', δ • z') := Prod.ext (by change δ • (δ • φ') = φ'; rw [smul_smul, hδ, one_smul]) rfl
    rw [h9] at h8
    exact he _ _ h8

/-- a homology sphere has a top cycle with all coefficients `1` or `-1` -/
theorem exists_orient {V : Type} [LinearOrder V] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N) : ∃ c : Chains Ψ N, bd Ψ N (N - 1) c = 0 ∧ ∀ F, c F = 1 ∨ c F = -1 := by
  have hsub : ∀ s ∈ Ψ, s ⊆ F11.verts Ψ := F11.Iso.subset_verts_of_isComplex Ψ hΨ.1
  have hS : IsHomologySphere (rs (F11.verts Ψ) Ψ) N := by
    have e : rs (F11.verts Ψ) Ψ = F11.Iso.res Ψ := by
      ext s; rw [mem_rs hsub, F11.Iso.mem_res Ψ hsub]
    rw [e]; exact sphere_res Ψ N hΨ
  obtain ⟨ζ, h1, h2, h3⟩ := Orient.orientExists Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts _ N hS
  obtain ⟨c, rfl⟩ := XX_surj hsub h1
  refine ⟨c, XX_inj hsub (by rw [← XX_bd hsub hS.1 N (N - 1) (by ring), h2, map_zero]), fun F => ?_⟩
  obtain ⟨F, rfl⟩ := (fe hsub N).surjective F
  have h := h3 F.1 (Finset.mem_filter.1 F.2).1 (Finset.mem_filter.1 F.2).2
  change Bridge.extZ _ _ (TT hsub N c) F.1 = 1 ∨ Bridge.extZ _ _ (TT hsub N c) F.1 = -1 at h
  rwa [Bridge.extZ_of_mem _ F.2, TT_apply] at h

end FANEQV

/-! Part D: orientation of a complete simplicial fan by determinants -/
namespace FANEQV
open F1
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance 100000] LinearOrder.toDecidableEq

section Det
variable {V : Type} [LinearOrder V] {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- the value of an alternating map on the vectors of a finite set in the order of the vertices -/
noncomputable def val {n : ℕ} (D : U [⋀^Fin n]→ₗ[ℝ] ℝ) (ρ : V → U) (s : Finset V) : ℝ := if h : s.card = n then D fun i => ρ (s.orderEmbOfFin h i) else 0

theorem val_insert {m : ℕ} (D : U [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (ρ : V → U) {G : Finset V} (hG : G.card = m) {a : V} (ha : a ∉ G) :
    val D ρ (insert a G) = (sign (insert a G) a : ℝ) * D (Matrix.vecCons (ρ a) fun i => ρ (G.orderEmbOfFin hG i)) := by
  have h : (insert a G).card = m + 1 := by rw [Finset.card_insert_of_notMem ha, hG]
  obtain ⟨p, hp⟩ : ∃ p, (insert a G).orderEmbOfFin h p = a := by
    have : a ∈ Set.range ((insert a G).orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    exact this
  have h1 : (fun i => (insert a G).orderEmbOfFin h (p.succAbove i)) = G.orderEmbOfFin hG := by
    refine Finset.orderEmbOfFin_unique hG (fun x => ?_) fun x y hxy => ((insert a G).orderEmbOfFin h).strictMono (Fin.strictMono_succAbove p hxy)
    refine (Finset.mem_insert.1 (Finset.orderEmbOfFin_mem (insert a G) h (p.succAbove x))).resolve_left fun h' => ?_
    exact Fin.succAbove_ne p x (((insert a G).orderEmbOfFin h).injective (h'.trans hp.symm))
  have h2 : (fun i => ρ ((insert a G).orderEmbOfFin h i)) = p.insertNth (ρ a) (fun i => ρ (G.orderEmbOfFin hG i)) := by
    symm
    rw [Fin.insertNth_eq_iff]
    refine ⟨by rw [hp], ?_⟩
    funext i
    rw [← h1]; rfl
  have h3 : sign (insert a G) a = (-1) ^ (p : ℕ) := by
    unfold sign
    congr 1
    have : (insert a G).filter (· < a) = (Finset.Iio p).map ((insert a G).orderEmbOfFin h).toEmbedding := by
      ext x
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨hx, hxa⟩
        have : x ∈ Set.range ((insert a G).orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hx
        obtain ⟨q, rfl⟩ := this
        refine ⟨q, Finset.mem_Iio.2 ?_, rfl⟩
        exact ((insert a G).orderEmbOfFin h).lt_iff_lt.1 (lt_of_lt_of_eq hxa hp.symm)
      · rintro ⟨q, hq, rfl⟩
        refine ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
        exact lt_of_lt_of_eq (((insert a G).orderEmbOfFin h).lt_iff_lt.2 (Finset.mem_Iio.1 hq)) hp
    rw [this, Finset.card_map, Fin.card_Iio]
  unfold val
  rw [dite_eq_left h, h2, AlternatingMap.map_insertNth, h3]
  push_cast
  rw [zsmul_eq_mul]; push_cast; rfl

theorem isg_perm {n : ℕ} (π : V → V) (s : Finset V) (h : s.card = n) (h' : (s.image π).card = n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, (s.image π).orderEmbOfFin h' (σ i) = π (s.orderEmbOfFin h i)) : isg π s = Equiv.Perm.sign σ := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hs : s = Finset.univ.map (s.orderEmbOfFin h).toEmbedding := (Finset.map_orderEmbOfFin_univ s h).symm
  unfold isg
  conv_lhs => rw [hs]
  rw [Finset.prod_map]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_map]
  have e : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  rw [e, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  change (if s.orderEmbOfFin h i < s.orderEmbOfFin h j ∧ π (s.orderEmbOfFin h j) < π (s.orderEmbOfFin h i) then (-1 : ℤ) else 1) = _
  rw [← hσ, ← hσ]
  simp only [OrderEmbedding.lt_iff_lt]
  by_cases h1 : i < j
  · have hne : σ i ≠ σ j := fun h => h1.ne (σ.injective h)
    rcases lt_or_gt_of_ne hne with h2 | h2 <;> simp [h1, h2, h2.not_gt]
  · simp [h1]

theorem val_image {n : ℕ} (D : U [⋀^Fin n]→ₗ[ℝ] ℝ) (ρ : V → U) (π : Equiv.Perm V) (s : Finset V) : val D ρ (s.image π) = (isg π s : ℝ) * val D (fun v => ρ (π v)) s := by
  have hc : (s.image π).card = s.card := Finset.card_image_of_injective _ π.injective
  unfold val
  by_cases h : s.card = n
  · have h' : (s.image π).card = n := hc.trans h
    rw [dite_eq_left h, dite_eq_left h']
    have hex : ∀ i, ∃ j, (s.image π).orderEmbOfFin h' j = π (s.orderEmbOfFin h i) := fun i => by
      have : π (s.orderEmbOfFin h i) ∈ Set.range ((s.image π).orderEmbOfFin h') := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
      exact this
    choose f hf using hex
    have hinj : Function.Injective f := fun i j hij => (s.orderEmbOfFin h).injective (π.injective (by rw [← hf, ← hf, hij]))
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    have hσ : ∀ i, (s.image π).orderEmbOfFin h' (σ i) = π (s.orderEmbOfFin h i) := hf
    have e : (fun i => ρ (π (s.orderEmbOfFin h i))) = (fun i => ρ ((s.image π).orderEmbOfFin h' i)) ∘ σ := by funext i; rw [Function.comp, hσ]
    rw [e, AlternatingMap.map_perm, isg_perm π s h h' σ hσ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> simp
  · rw [dite_eq_right h, dite_eq_right (fun h' => h (hc.symm.trans h')), mul_zero]

end Det

/-- a sum with at most one term of each sign and an even number of terms is zero -/
theorem sum_zero {X : Type*} [Fintype X] (t t' : X → ℤ) (S : X → Prop) (h1 : ∀ x, S x → t x = 1 ∨ t x = -1) (h1' : ∀ x, S x → t' x = 1 ∨ t' x = -1)
    (h0 : ∀ x, ¬ S x → t x = 0) (h0' : ∀ x, ¬ S x → t' x = 0) (hs : ∑ x, t' x = 0) (hi : ∀ x y, S x → S y → t x = t y → x = y) : ∑ x, t x = 0 := by
  classical
  have h2 : (2 : ℤ) ∣ ∑ x, t x - ∑ x, t' x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun x _ => ?_
    by_cases hx : S x
    · rcases h1 x hx with h | h <;> rcases h1' x hx with h' | h' <;> rw [h, h'] <;> norm_num
    · rw [h0 x hx, h0' x hx]; norm_num
  rw [hs, sub_zero] at h2
  have h3 : ∑ x, t x = ((Finset.univ.filter fun x => t x = 1).card : ℤ) - ((Finset.univ.filter fun x => t x = -1).card : ℤ) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : S x
    · rcases h1 x hx with h | h <;> rw [h] <;> norm_num
    · rw [h0 x hx]; norm_num
  have hS : ∀ x, t x ≠ 0 → S x := fun x h => by by_contra h'; exact h (h0 x h')
  have h4 : ∀ r : ℤ, r ≠ 0 → (Finset.univ.filter fun x => t x = r).card ≤ 1 := fun r hr => Finset.card_le_one.2 fun x hx y hy => by
    rw [Finset.mem_filter] at hx hy
    exact hi x y (hS x (by rw [hx.2]; exact hr)) (hS y (by rw [hy.2]; exact hr)) (hx.2.trans hy.2.symm)
  have h5 := h4 1 (by norm_num)
  have h6 := h4 (-1) (by norm_num)
  omega

section Fan
variable {V : Type} [LinearOrder V] {U : Type} [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U] {E : Submodule ℝ U} {ρ : V → U} {Φ : Finset (Finset V)}

omit [Module.Finite ℝ U] in
theorem span_facet [Module.Finite ℝ U] (hF : F74.IsCompleteFan E ρ Φ) {F : Finset V} (h : F ∈ Φ) (hc : F.card = Module.finrank ℝ E) : Submodule.span ℝ (ρ '' F) = E := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩; exact hF.2.1 F h a ha
  · have h1 := finrank_span_eq_card (hF.2.2.1 F h)
    rw [Fintype.card_coe, hc] at h1
    have e : Set.range (fun a : F => ρ a) = ρ '' F := by ext x; simp
    rw [e] at h1; exact h1

/-- two facets on the same side of a common wall are equal -/
theorem two_sides (hF : F74.IsCompleteFan E ρ Φ) {G : Finset V} {a b : V} (ha : a ∉ G) (hb : b ∉ G) (hA : insert a G ∈ Φ) (hB : insert b G ∈ Φ) (hc : G.card + 1 = Module.finrank ℝ E)
    (f : U →ₗ[ℝ] ℝ) (hf : ∀ g ∈ G, f (ρ g) = 0) (hs : 0 < f (ρ a) * f (ρ b)) : a = b := by
  by_contra hne
  have h1 : ρ b ∈ Submodule.span ℝ (ρ '' (insert a G : Finset V)) := by
    rw [span_facet hF hA (by rw [Finset.card_insert_of_notMem ha, hc])]
    exact hF.2.1 _ hB b (Finset.mem_insert_self _ _)
  obtain ⟨c, hc'⟩ : ∃ c : V → ℝ, ∑ v ∈ insert a G, c v • ρ v = ρ b := by
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 h1
    refine ⟨fun v => if h : v ∈ insert a G then c ⟨v, h⟩ else 0, ?_⟩
    rw [← Finset.sum_coe_sort, ← hc']
    exact Finset.sum_congr rfl fun v _ => by dsimp only; rw [dite_eq_left v.2]
  rw [Finset.sum_insert ha] at hc'
  have hfG : ∀ c : V → ℝ, f (∑ g ∈ G, c g • ρ g) = 0 := fun c => by
    rw [map_sum]; exact Finset.sum_eq_zero fun g hg => by rw [map_smul, hf g hg, smul_zero]
  have h2 : f (ρ b) = c a * f (ρ a) := by rw [← hc', map_add, hfG, add_zero, map_smul, smul_eq_mul]
  have h3 : 0 < c a := by
    rw [h2] at hs
    by_contra h
    nlinarith [mul_self_nonneg (f (ρ a))]
  let m : ℝ := ∑ g ∈ G, |c g|
  have hm : ∀ g ∈ G, 0 ≤ c g + m := fun g hg => by
    have : |c g| ≤ m := Finset.single_le_sum (f := fun g => |c g|) (fun _ _ => abs_nonneg _) hg
    linarith [neg_abs_le (c g)]
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let x := ρ b + ∑ g ∈ G, m • ρ g
  have x1 : x ∈ F74.coneOf ρ (insert b G) := by
    refine ⟨fun v => if v = b then 1 else m, fun v _ => by dsimp only; split_ifs <;> [norm_num; exact hm0], ?_⟩
    rw [Finset.sum_insert hb]
    dsimp only
    rw [ite_eq_left rfl, one_smul]
    change ρ b + _ = _
    congr 1
    exact Finset.sum_congr rfl fun g hg => by
      have h : g ≠ b := fun h => hb (h ▸ hg)
      rw [ite_eq_right h]
  have x2 : x ∈ F74.coneOf ρ (insert a G) := by
    refine ⟨fun v => if v = a then c a else c v + m, fun v hv => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact h3.le
      · exact hm v ((Finset.mem_insert.1 hv).resolve_left h)
    · rw [Finset.sum_insert ha]
      dsimp only
      rw [ite_eq_left rfl]
      change ρ b + _ = _
      rw [← hc', add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun g hg => by
        have h : g ≠ a := fun h => ha (h ▸ hg)
        rw [ite_eq_right h, add_smul]
  have x3 : x ∈ F74.coneOf ρ (insert a G ∩ insert b G) := by rw [← hF.2.2.2.1 _ hA _ hB]; exact ⟨x2, x1⟩
  have e : insert a G ∩ insert b G = G := by
    ext v
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h, h' | h'⟩
      · exact absurd h' hne
      all_goals first | exact h' | exact h
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  rw [e] at x3
  obtain ⟨l, -, hl⟩ := x3
  have h4 : f x = 0 := by rw [hl, hfG]
  have h5 : f x = f (ρ b) := by change f (ρ b + _) = _; rw [map_add, hfG fun _ => m, add_zero]
  rw [h5] at h4
  rw [h4, mul_zero] at hs
  exact lt_irrefl _ hs

/-- the sign of a real number as an integer -/
noncomputable def sg (x : ℝ) : ℤ := if 0 < x then 1 else -1

theorem sg_or (x : ℝ) : sg x = 1 ∨ sg x = -1 := by unfold sg; split_ifs <;> simp

theorem sg_mul {x : ℝ} (r : ℤ) (hr : r = 1 ∨ r = -1) (hx : x ≠ 0) : sg (r * x) = r * sg x := by
  unfold sg
  rcases hr with rfl | rfl
  · simp
  · rcases lt_or_gt_of_ne hx with h | h <;> simp [h, h.not_gt]

/-- there is a top cycle with coefficients `1` and `-1` that each symmetry of the fan multiplies by its determinant -/
theorem orient_det (hF : F74.IsCompleteFan E ρ Φ) : ∃ c₀ : Chains Φ ((Module.finrank ℝ E : ℤ) - 1), bd Φ _ ((Module.finrank ℝ E : ℤ) - 1 - 1) c₀ = 0 ∧ (∀ F, c₀ F = 1 ∨ c₀ F = -1) ∧
    ∀ (π : Equiv.Perm V) (g : E →ₗ[ℝ] E) (δ : ℤ), (∀ s, s ∈ Φ ↔ s.image π ∈ Φ) → (∀ v, ∀ h : ρ v ∈ E, ρ (π v) = g ⟨ρ v, h⟩) → (δ = 1 ∨ δ = -1) → LinearMap.det g = δ →
      push Φ _ π c₀ = δ • c₀ := by
  obtain ⟨P, hP⟩ := E.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype E)
  have hP' : ∀ x : E, P x = x := fun x => by have := LinearMap.congr_fun hP x; exact this
  have hsph := F74.fanSphere _ _ _ _ _ hF
  obtain ⟨z, hz0, hz1⟩ := exists_orient _ _ hsph
  obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℝ E := ⟨_, rfl⟩
  let b : Module.Basis (Fin n) ℝ E := Module.finBasisOfFinrankEq ℝ E hn.symm
  let D : U [⋀^Fin n]→ₗ[ℝ] ℝ := b.det.compLinearMap P
  have hD : ∀ v : Fin n → U, D v = b.det fun i => P (v i) := fun v => rfl
  have hfc : ∀ F : faces Φ ((Module.finrank ℝ E : ℤ) - 1), F.1 ∈ Φ ∧ F.1.card = n := fun F => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 F.2
    exact ⟨h1, by omega⟩
  have hne : ∀ F : faces Φ ((Module.finrank ℝ E : ℤ) - 1), val D ρ F.1 ≠ 0 := fun F => by
    obtain ⟨h1, h2⟩ := hfc F
    unfold val
    rw [dite_eq_left h2, hD]
    have h3 : LinearIndependent ℝ fun i => P (ρ (F.1.orderEmbOfFin h2 i)) := by
      refine LinearIndependent.of_comp E.subtype ?_
      have e : (E.subtype ∘ fun i => P (ρ (F.1.orderEmbOfFin h2 i))) = (fun a : F.1 => ρ a) ∘ fun i => ⟨F.1.orderEmbOfFin h2 i, Finset.orderEmbOfFin_mem _ _ _⟩ := by
        funext i
        have := hP' ⟨_, hF.2.1 _ h1 _ (Finset.orderEmbOfFin_mem F.1 h2 i)⟩
        exact congrArg Subtype.val this
      rw [e]
      exact (hF.2.2.1 _ h1).comp _ fun i j hij => (F.1.orderEmbOfFin h2).injective (congrArg Subtype.val hij)
    exact ((b.is_basis_iff_det).1 ⟨h3, h3.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])⟩).ne_zero
  refine ⟨fun F => sg (val D ρ F.1), ?_, fun F => sg_or _, fun π g δ hπ hg hδ hdet => ?_⟩
  · funext G
    rw [Bridge.bd_apply']
    obtain ⟨hG, hGc⟩ := Finset.mem_filter.1 G.2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨G.1.card, by omega⟩
    have hGm : G.1.card = m := by omega
    -- a facet over `G` is `insert a G`
    have key : ∀ F : faces Φ ((Module.finrank ℝ E : ℤ) - 1), G.1 ⊆ F.1 → ∃ a, a ∉ G.1 ∧ F.1 = insert a G.1 ∧ ∀ r : ℤ, bdMatrix Φ _ _ G F * r = sign F.1 a * r := fun F hFG => by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (F.1 \ G.1).card = 1 by rw [Finset.card_sdiff_of_subset hFG, (hfc F).2, hGm]; omega)
      have haG : a ∉ G.1 := (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).2
      have hFa : F.1 = insert a G.1 := by rw [← Finset.sdiff_union_of_subset hFG, ha]; rfl
      refine ⟨a, haG, hFa, fun r => ?_⟩
      congr 1
      unfold bdMatrix
      change (∑ v ∈ F.1, if F.1.erase v = G.1 then sign F.1 v else 0) = _
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left]; rw [hFa, Finset.erase_insert haG]
      · intro v hv hva
        rw [ite_eq_right]
        intro h
        have : a ∈ F.1.erase v := Finset.mem_erase.2 ⟨fun h => hva h.symm, by rw [hFa]; exact Finset.mem_insert_self _ _⟩
        rw [h] at this; exact haG this
      · intro h; exact absurd (by rw [hFa]; exact Finset.mem_insert_self _ _) h
    have key0 : ∀ F : faces Φ ((Module.finrank ℝ E : ℤ) - 1), ¬ G.1 ⊆ F.1 → ∀ r : ℤ, bdMatrix Φ _ _ G F * r = 0 := fun F hFG r => by
      have : bdMatrix Φ ((Module.finrank ℝ E : ℤ) - 1) ((Module.finrank ℝ E : ℤ) - 1 - 1) G F = 0 := by
        unfold bdMatrix
        exact Finset.sum_eq_zero fun v _ => by rw [ite_eq_right]; intro h; exact hFG (by rw [← h]; exact Finset.erase_subset _ _)
      rw [this, zero_mul]
    have sgor : ∀ (s : Finset V) (a : V), sign s a = 1 ∨ sign s a = -1 := fun s a => by unfold sign; exact neg_one_pow_eq_or ℤ _
    let f : U →ₗ[ℝ] ℝ :=
      { toFun := fun x => D (Matrix.vecCons x fun i => ρ (G.1.orderEmbOfFin hGm i))
        map_add' := fun x y => D.map_vecCons_add _ _ _
        map_smul' := fun r x => D.map_vecCons_smul _ _ _ }
    have hf : ∀ v ∈ G.1, f (ρ v) = 0 := fun v hv => by
      have : v ∈ Set.range (G.1.orderEmbOfFin hGm) := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hv
      obtain ⟨i, rfl⟩ := this
      exact D.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
    have side : ∀ F : faces Φ ((Module.finrank ℝ E : ℤ) - 1), ∀ a, a ∉ G.1 → F.1 = insert a G.1 → sign F.1 a * sg (val D ρ F.1) = sg (f (ρ a)) ∧ f (ρ a) ≠ 0 := fun F a ha hFa => by
      have h1 := val_insert D ρ hGm ha
      rw [← hFa] at h1
      have h2 : val D ρ F.1 = (sign F.1 a : ℝ) * f (ρ a) := h1
      have h3 : f (ρ a) ≠ 0 := fun h => hne F (by rw [h2, h, mul_zero])
      refine ⟨?_, h3⟩
      rw [h2, sg_mul _ (sgor _ _) h3, ← mul_assoc]
      rcases sgor F.1 a with h | h <;> rw [h] <;> ring
    refine sum_zero _ (fun F => bdMatrix Φ _ _ G F * z F) (fun F => G.1 ⊆ F.1) (fun F h => ?_) (fun F h => ?_) (fun F h => key0 F h _) (fun F h => key0 F h _) ?_ fun F F' h h' e => ?_
    · obtain ⟨a, ha, hFa, hk⟩ := key F h
      rw [hk, (side F a ha hFa).1]; exact sg_or _
    · obtain ⟨a, ha, hFa, hk⟩ := key F h
      rw [hk]
      rcases sgor F.1 a with h1 | h1 <;> rcases hz1 F with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · have := congrFun hz0 G
      rwa [Bridge.bd_apply'] at this
    · obtain ⟨a, ha, hFa, hk⟩ := key F h
      obtain ⟨a', ha', hFa', hk'⟩ := key F' h'
      obtain ⟨s1, s2⟩ := side F a ha hFa
      obtain ⟨s1', s2'⟩ := side F' a' ha' hFa'
      rw [hk, hk', s1, s1'] at e
      have hp : 0 < f (ρ a) * f (ρ a') := by
        unfold sg at e
        rcases lt_or_gt_of_ne s2 with h1 | h1 <;> rcases lt_or_gt_of_ne s2' with h2 | h2
        · exact mul_pos_of_neg_of_neg h1 h2
        · rw [ite_eq_right h1.not_gt, ite_eq_left h2] at e; norm_num at e
        · rw [ite_eq_left h1, ite_eq_right h2.not_gt] at e; norm_num at e
        · exact mul_pos h1 h2
      have := two_sides hF ha ha' (hFa ▸ (hfc F).1) (hFa' ▸ (hfc F').1) (by omega) f hf hp
      exact Subtype.ext (by rw [hFa, hFa', this])
  · funext F
    have hi : F.1.image π.symm ∈ faces Φ ((Module.finrank ℝ E : ℤ) - 1) := by
      refine Finset.mem_filter.2 ⟨?_, by rw [Finset.card_image_of_injective _ π.symm.injective]; exact (Finset.mem_filter.1 F.2).2⟩
      rw [hπ, Finset.image_image]; simpa using (hfc F).1
    have hF0 : (F.1.image π.symm).image π = F.1 := by rw [Finset.image_image]; simp
    change ∑ r : faces Φ _, (if (r : Finset V).image π = F.1 then isg π (r : Finset V) else 0) * sg (val D ρ r.1) = δ * sg (val D ρ F.1)
    rw [Finset.sum_eq_single ⟨_, hi⟩]
    · rw [ite_eq_left hF0]
      have h1 := val_image D ρ π (F.1.image π.symm)
      rw [hF0] at h1
      have h2 : val D (fun v => ρ (π v)) (F.1.image π.symm) = δ * val D ρ (F.1.image π.symm) := by
        obtain ⟨a1, a2⟩ := hfc ⟨_, hi⟩
        unfold val
        rw [dite_eq_left a2, dite_eq_left a2, hD, hD, ← hdet, ← b.det_comp]
        congr 1
        funext i
        have hE := hF.2.1 _ a1 _ (Finset.orderEmbOfFin_mem (F.1.image π.symm) a2 i)
        change P (ρ (π _)) = g (P (ρ _))
        rw [hg _ hE, hP']
        congr 1
        exact (hP' ⟨_, hE⟩).symm
      have h3 := hne ⟨_, hi⟩
      have h4 : isg π (F.1.image π.symm) = 1 ∨ isg π (F.1.image π.symm) = -1 := by
        have := isg_sq π (F.1.image π.symm)
        exact mul_self_eq_one_iff.1 this
      rw [h1, h2, sg_mul _ h4 (mul_ne_zero (by rcases hδ with rfl | rfl <;> norm_num) h3), sg_mul _ hδ h3]
      rcases hδ with h | h <;> rw [h] <;> ring
    · intro r _ hr
      rw [ite_eq_right, zero_mul]
      intro h
      exact hr (Subtype.ext (by
        change r.1 = F.1.image π.symm
        have e : (r.1.image π).image π.symm = r.1 := bk π r.1
        rw [← e]; exact congrArg _ h))
    · intro h; exact absurd (Finset.mem_univ _) h

end Fan

end FANEQV

/-! Part E: the doubled cluster fan -/

namespace FANEQV

open F1 F16 F74 F18 ROTCM FANIND

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Gen
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X] [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]

omit [Module.Finite ℝ X] in
theorem dt_pow (P : Submodule ℝ X) (f : X →ₗ[ℝ] X) (h : ∀ y ∈ P, f y ∈ P) (n : ℕ) (hn : ∀ x ∈ P, (f ^ n) x = x) : dt P f h ^ n = 1 := by
  have h1 : ∀ n : ℕ, ∀ x : P, (((f.restrict h) ^ n) x : X) = (f ^ n) x := fun n => by
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, Module.End.mul_apply, ih, pow_succ]; rfl
  have h2 : (f.restrict h) ^ n = 1 := LinearMap.ext fun x => Subtype.ext (by rw [h1, hn _ x.2]; rfl)
  unfold dt
  rw [← map_pow, h2, map_one]

theorem dt_conj (P : Submodule ℝ X) (P' : Submodule ℝ Y) (f : X →ₗ[ℝ] X) (g : Y →ₗ[ℝ] Y) (hf : ∀ y ∈ P, f y ∈ P) (hg : ∀ y ∈ P', g y ∈ P') (a : P →ₗ[ℝ] P')
    (ha : Function.Injective a) (hr : Module.finrank ℝ P = Module.finrank ℝ P') (hc : ∀ z : P, (a ⟨f z, hf z z.2⟩ : Y) = g (a z)) : dt P f hf = dt P' g hg := by
  let e := a.linearEquivOfInjective ha hr
  have he : ∀ z, e z = a z := fun z => LinearMap.linearEquivOfInjective_apply _ _ _
  unfold dt
  rw [← LinearMap.det_conj _ e]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change e (f.restrict hf (e.symm (e z))) = _
  rw [e.symm_apply_apply, he, he]
  exact Subtype.ext (hc z)
end Gen

section Main
variable (Q : CoxFactor)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation (CoxFactor.cs Q)

/-- the vertex maps of the two copies commute with `W` -/
theorem act_emb (b : Bool) (u : Q.G) (O : AtomOf (CPFVtx Q.B)) : L90SPH.xiAtomAct Q.cs u (F74.RowIso.atomEmb b O) = F74.RowIso.atomEmb b ⟨O.val.image (act Q.cs u)⟩ := by
  refine congrArg AtomOf.mk ?_
  change (O.val.image (XiVtx.mk b)).image (L90SPH.xiAct Q.cs u) = (O.val.image (act Q.cs u)).image (XiVtx.mk b)
  rw [Finset.image_image, Finset.image_image]; rfl

theorem mem_sq (D : Set Q.G) (w : Q.G) (x) : x ∈ sqFix Q.cs D w ↔ ρ w (ρ w x) = x ∧ x ∈ fixSet Q.cs D := by
  unfold sqFix; rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero]

theorem sq_keep (D : Set Q.G) {w u : Q.G} (hu : u * w = w * u) (hY : ∀ y ∈ fixSet Q.cs D, ρ u y ∈ fixSet Q.cs D) : ∀ y ∈ sqFix Q.cs D w, ρ u y ∈ sqFix Q.cs D w := fun y hy => by
  have hc : ∀ v, ρ w (ρ u v) = ρ u (ρ w v) := fun v => by rw [← ROTCM.rho_mul, ← ROTCM.rho_mul, hu]
  rw [mem_sq] at hy ⊢
  exact ⟨by rw [hc, hc, hy.1], hY y hy.2⟩

/-- the determinant of `u` on a subspace that it keeps is `1` or `-1` -/
theorem det_pm (P : Submodule ℝ (Q.B →₀ ℝ)) (u : Q.G) (h : ∀ y ∈ P, ρ u y ∈ P) : dt P (ρ u) h = 1 ∨ dt P (ρ u) h = -1 := by
  have h1 : ∀ n : ℕ, (ρ u) ^ n = ρ (u ^ n) := fun n => (map_pow _ _ _).symm
  have h3 : dt P (ρ u) h ^ orderOf u = 1 := dt_pow P (ρ u) h _ fun x _ => by rw [h1, pow_orderOf_eq_one, map_one]; rfl
  rcases pow_eq_one_iff_cases.1 h3 with h4 | h4 | h4
  · exact absurd h4 (orderOf_pos u).ne'
  · exact Or.inl h4
  · exact Or.inr h4.1

/-- the determinants on `U` and on `Y ∩ ker(w² - 1)` agree -/
theorem det_U (D : Set Q.G) {w u : Q.G} (hw : ∀ y ∈ fixSet Q.cs D, ρ w y ∈ fixSet Q.cs D) (hs : ∀ y ∈ sqFix Q.cs D w, ρ u y ∈ sqFix Q.cs D w)
    (hU : ∀ z ∈ fixU Q.chi D {(0, true, w)}, L90SPH.cAct Q.cs u z ∈ fixU Q.chi D {(0, true, w)}) :
    dt _ (L90SPH.cAct Q.cs u) hU = dt _ (ρ u) hs := by
  have hm : ∀ z : fixU Q.chi D {(0, true, w)}, z.1.1 + z.1.2 ∈ sqFix Q.cs D w := fun z => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (mem_conj Q D w z.1).1 z.2
    rw [mem_sq]
    exact ⟨by rw [map_add, a2, a4, map_add, a2, map_neg, a4, neg_neg], Submodule.add_mem _ a1 a3⟩
  let f : fixU Q.chi D {(0, true, w)} →ₗ[ℝ] sqFix Q.cs D w :=
    { toFun := fun z => ⟨z.1.1 + z.1.2, hm z⟩
      map_add' := fun a b => Subtype.ext (add_add_add_comm _ _ _ _)
      map_smul' := fun r a => Subtype.ext (smul_add _ _ _).symm }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (mem_conj Q D w z.1).1 z.2
    have h1 : z.1.1 + z.1.2 = 0 := congrArg Subtype.val hz
    have h2 : z.1.1 - z.1.2 = 0 := by have := congrArg (ρ w) h1; rwa [map_add, a2, a4, map_zero, ← sub_eq_add_neg] at this
    have h3 : z.1.2 = z.1.1 := (sub_eq_zero.1 h2).symm
    have h4 : z.1.1 = 0 := by rw [h3] at h1; exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left h1)
    exact Subtype.ext (Prod.ext h4 (h3.trans h4))
  exact dt_conj _ _ _ _ _ _ f hf (finrank_conj Q D w hw) fun z => (map_add (ρ u) z.1.1 z.1.2).symm

end Main

theorem unitProof_FANEQV : UNIT_FANEQV := by
  intro Q ω hω k hk D w hw Ψ hΨ K₁ K₂ hK₁ hK₂
  obtain ⟨⟨h1, hfr, h2, h3, h4⟩, -, h6⟩ := unitProof_FANIND.2 Q ω hω k hk D w hw
  rw [← hΨ] at h1 h2 h3 h4 h6
  refine ⟨⟨hK₁.trans (h4 false), hK₂.trans (h4 true)⟩, fun b u O => act_emb Q b u O, fun i j hj => ?_⟩
  have hS := F74.fanSphere _ _ _ _ _ h1
  obtain ⟨c₀, hc₀, hc₁, hc₂⟩ := orient_det h1
  have key := equivariant_duality Ψ _ hS c₀ hc₀ hc₁ (halfAtoms Ψ false) (halfAtoms Ψ true) h3.ge h2 i
  rw [show (Module.finrank ℝ (fixU Q.chi D {(0, true, w)}) : ℤ) - 1 - 1 - i = j by rw [hj, hfr]; ring, ← hK₁, ← hK₂] at key
  obtain ⟨e, he⟩ := key
  refine ⟨e, fun u hu hY => ?_⟩
  have hs := sq_keep Q D hu hY
  obtain ⟨a1, -, a3, a4, a5⟩ := h6 u hu hY
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ dt (sqFix Q.cs D w) (F16.CoxeterSystem.geometricRepresentation Q.cs u) hs = (δ : ℝ) := by
    rcases det_pm Q _ u hs with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  let π : Equiv.Perm (AtomOf (XiVtx Q.B)) := L90SPH.atomPerm Q.cs u
  have hπ : ∀ s, s ∈ Ψ ↔ s.image (L90SPH.xiAtomAct Q.cs u) ∈ Ψ := fun s => by
    constructor
    · intro h; rw [← a3]; exact Finset.mem_image_of_mem _ h
    · intro h
      rw [← a3] at h
      obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h
      rwa [← Finset.image_injective π.injective e]
  have hA : ∀ x, x ∈ halfAtoms Ψ false ↔ L90SPH.xiAtomAct Q.cs u x ∈ halfAtoms Ψ false := fun x => by
    constructor
    · intro h; rw [← a4 false]; exact Finset.mem_image_of_mem _ h
    · intro h
      rw [← a4 false] at h
      obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h
      rwa [← π.injective e]
  refine ⟨hs, δ, hδ, hδd, he π δ (fun s => ?_) (fun x _ => hA x) (by rcases hδ with h | h <;> rw [h] <;> norm_num) (hc₂ π ((L90SPH.cAct Q.cs u).restrict a1) δ (fun s => ?_) (fun A h => a5 A) hδ ((det_U Q D hw hs a1).trans hδd))⟩
  all_goals
    convert hπ s
    all_goals rfl

end FANEQV
