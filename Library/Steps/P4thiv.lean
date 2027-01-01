/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Steps.Oddsph
public import Library.Steps.Sphrq
public import Library.Steps.Latfu
public import Library.Steps.Cpfs
public import Library.Steps.Sphh
public import Library.Steps.Sphk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4THIV

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {V : Type} [LinearOrder V]

/-- The sign of a vertex map `φ` on a face `s`: `(-1)` to the number of pairs `a < b` of `s` with `φ b < φ a`. -/
def isgn (φ : V → V) (s : Finset V) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.2 < φ p.1)).card

/-- The matrix of the chain map of `φ` in dimension `k`: the entry at `(t, s)` is `isgn φ s` if `φ s = t`, else `0`. -/
def pushMatrix (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) : Matrix (faces Δ k) (faces Δ k) ℤ :=
  fun t s => if (s : Finset V).image φ = (t : Finset V) then isgn φ (s : Finset V) else 0

/-- The chain map `C~_k(Δ; ℤ) → C~_k(Δ; ℤ)` of the vertex map `φ`. -/
def pushC (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) : Chains Δ k →ₗ[ℤ] Chains Δ k :=
  (pushMatrix Δ k φ).mulVecLin

/-- Theorem IV: for `w * w = 1` the top cycles `H` of `CPF(W)` (its top reduced integral homology) with `g = F ∘ w` are
`N_F(w)` copies of the sign `ε = (-1)^(n - 1 - d)` plus `c` free `ℤ[g]`-summands, `N_F(w) + 2c = (h + 1)^n`. -/
def UNIT_P4THIV : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G), w * w = 1 →
    (∀ z ∈ LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
        pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z ∈
          LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1))) ∧
    ∃ N c : ℕ, (N : ℚ) = SG3N.NF Q F w ∧
      N + 2 * c = (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B ∧
      ∃ e : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ≃ₗ[ℤ]
          (Fin N → ℤ) × (Fin c → ℤ × ℤ),
        ∀ z : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
          ∀ hz : pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z.1 ∈
              LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
            e ⟨_, hz⟩ =
              ((fun i => (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then 1 else -1) * (e z).1 i),
               (fun j => ((e z).2 j).swap))

end P4THIV

namespace HXP4THIVAux

open Finset F1 F16 F18 P4THIV

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Relabel

variable {V : Type} [LinearOrder V]

private theorem isgn_congr {f g : V → V} {s : Finset V} (h : ∀ x ∈ s, f x = g x) :
    isgn f s = isgn g s := by
  unfold isgn
  congr 2
  apply Finset.filter_congr
  intro p hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
  rw [h _ h₁, h _ h₂]

private theorem pushC_congr {Δ : Finset (Finset V)} {f g : V → V}
    (h : ∀ s ∈ Δ, ∀ x ∈ s, f x = g x) (k : ℤ) : pushC Δ k f = pushC Δ k g := by
  have hm : pushMatrix Δ k f = pushMatrix Δ k g := by
    funext t s
    have hs := h s.1 (Finset.mem_filter.mp s.2).1
    unfold pushMatrix
    rw [Finset.image_congr hs, isgn_congr hs]
  rw [pushC, pushC, hm]

private theorem relabel_boundary (Δ Y : Finset (Finset V)) (p : Equiv.Perm V)
    (hY : F4.relabel p Δ = Y) (m n : ℤ) (z : Chains Δ m) :
    bd Y m n (fun t => ∑ s : faces Δ m,
        (if s.1.map p.toEmbedding = t.1 then isgn p s.1 else 0) * z s) =
      fun t => ∑ s : faces Δ n,
        (if s.1.map p.toEmbedding = t.1 then isgn p s.1 else 0) * bd Δ m n z s := by
  subst Y
  have row (k : ℤ) (u : Chains Δ k) :
      (fun t : faces (F4.relabel p Δ) k => ∑ s : faces Δ k,
        (if s.1.map p.toEmbedding = t.1 then isgn p s.1 else 0) * u s) =
          F4.RelChain.chainEquiv p Δ k u := by
    funext t
    obtain ⟨a, rfl⟩ := (F4.RelChain.faceEquiv p Δ k).surjective t
    rw [F4.RelChain.chainEquiv_apply_fe]
    simp [F4.RelChain.faceEquiv_coe, ite_mul, isgn, F4.RelChain.relSign]
  simpa only [row] using F4.RelChain.bd_chainEquiv p Δ m n z

private theorem perm_boundary (Δ : Finset (Finset V)) (p : Equiv.Perm V)
    (h : F4.relabel p Δ = Δ) (m n : ℤ) (z : Chains Δ m) :
    bd Δ m n (pushC Δ m p z) = pushC Δ n p (bd Δ m n z) := by
  have row (k : ℤ) (u : Chains Δ k) : pushC Δ k p u =
      fun t => ∑ s : faces Δ k, (if s.1.map p.toEmbedding = t.1 then isgn p s.1 else 0) * u s := by
    funext t
    simp [pushC, pushMatrix, Matrix.mulVec, dotProduct, Finset.map_eq_image]
  rw [row, row]
  exact relabel_boundary Δ Δ p h m n z

end Relabel

theorem boundary_pushC (Q : CoxFactor) (F : Refl) (w : Q.G) (m n : ℤ)
    (z : Chains (cpf Q.cs Q.chi) m) :
    bd (cpf Q.cs Q.chi) m n (pushC (cpf Q.cs Q.chi) m (Tmap Q.chi F w) z) =
      pushC (cpf Q.cs Q.chi) n (Tmap Q.chi F w) (bd (cpf Q.cs Q.chi) m n z) := by
  classical
  obtain ⟨g, hg⟩ := HXLTJAux.exists_g Q F w
  let p : Equiv.Perm (CPFVtx Q.B) := Equiv.Perm.ofSubtype g
  have hv (s) (hs : s ∈ cpf Q.cs Q.chi) : ∀ x ∈ s, Tmap Q.chi F w x = p x := by
    intro x hx
    have hm := HXLTJAux.face_sub_verts Q hs hx
    exact (hg ⟨x, hm⟩).symm.trans (Equiv.Perm.ofSubtype_apply_of_mem g hm).symm
  have hrel : F4.relabel p (cpf Q.cs Q.chi) = cpf Q.cs Q.chi := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.map_eq_image, Equiv.coe_toEmbedding, ← Finset.image_congr (hv s hs)]
      exact ((HXLTJAux.tmap_isSimpAut Q F w).2 s (HXLTJAux.face_sub_verts Q hs)).mp hs
    · simp [F4.relabel, Finset.card_image_of_injective _ (Finset.map_injective _)]
  rw [pushC_congr hv m, pushC_congr hv n]
  exact perm_boundary _ p hrel m n z

theorem tmap_sq (Q : CoxFactor) (F : Refl) {w : Q.G} (hw : w * w = 1)
    {x : CPFVtx Q.B} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi F w (Tmap Q.chi F w x) = x := by
  unfold Tmap
  rw [← F52.Shared.fx_act Q F w (F52.Shared.act_mem_verts Q w hx),
    F52.Shared.fx_fx Q F (F52.Shared.act_mem_verts Q w (F52.Shared.act_mem_verts Q w hx)),
    ← F52.Shared.act_mul, hw, F52.Shared.act_one]

private theorem isgn_image_involution {V : Type} [LinearOrder V] (f : V → V) (s : Finset V)
    (hf : ∀ x ∈ s, f (f x) = x) : isgn f s = isgn f (s.image f) := by
  unfold isgn
  congr 1
  refine Finset.card_bij (fun p _ => (f p.2, f p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hm, hl, hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hb,
      Finset.mem_image_of_mem _ ha⟩, hr, by simpa [hf _ ha, hf _ hb] using hl⟩
  · intro p hp q hq he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have he' := congrArg (fun z : V × V => (f z.2, f z.1)) he
    simpa [hf _ ha, hf _ hb, hf _ hc, hf _ hd] using he'
  · intro q hq
    obtain ⟨hm, hl, hr⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    obtain ⟨a, ha, ea⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp hb
    refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, ?_, ?_⟩, ?_⟩
    · simpa [← ea, ← eb, hf _ ha, hf _ hb] using hr
    · simpa [ea, eb] using hl
    · exact Prod.ext ea eb

private theorem signedFaceAction (Q : CoxFactor) (F : Refl) {w : Q.G} (hw : w * w = 1) (k : ℤ) :
    let X := cpf Q.cs Q.chi
    let f := Tmap Q.chi F w
    ∃ τ : faces X k → faces X k, Function.Involutive τ ∧ (∀ s, (τ s).1 = s.1.image f) ∧
      ∀ (u : Chains X k) s, pushC X k f u (τ s) = isgn f s.1 * u s := by
  classical
  let X := cpf Q.cs Q.chi
  let f := Tmap Q.chi F w
  have ha := HXLTJAux.tmap_isSimpAut Q F w
  have hs (s : faces X k) : s.1 ⊆ verts X :=
    HXLTJAux.face_sub_verts Q (Finset.mem_filter.mp s.2).1
  have hf (s : faces X k) (x) (hx : x ∈ s.1) : f (f x) = x := tmap_sq Q F hw (hs s hx)
  let τ (s : faces X k) : faces X k :=
    ⟨s.1.image f, Finset.mem_filter.mpr ⟨(ha.2 _ (hs s)).mp (Finset.mem_filter.mp s.2).1, by
      rw [Finset.card_image_iff.mpr (ha.1.injOn.mono (hs s))]
      exact (Finset.mem_filter.mp s.2).2⟩⟩
  have hτ : Function.Involutive τ := by
    intro s
    apply Subtype.ext
    change (s.1.image f).image f = s.1
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) (hf s)).trans Finset.image_id
  refine ⟨τ, hτ, fun _ => rfl, ?_⟩
  intro u s
  show pushC X k f u (τ s) = isgn f s.1 * u s
  change (∑ t : faces X k, (if t.1.image f = (τ s).1 then isgn f t.1 else 0) * u t) = _
  rw [Finset.sum_eq_single s]
  · simp [τ]
  · intro b _ hb
    have hn : b.1.image f ≠ (τ s).1 := fun e => hb (hτ.injective (Subtype.ext e))
    simp [hn]
  · simp

theorem pushC_sq (Q : CoxFactor) (F : Refl) {w : Q.G} (hw : w * w = 1)
    (k : ℤ) (z : Chains (cpf Q.cs Q.chi) k) :
    pushC (cpf Q.cs Q.chi) k (Tmap Q.chi F w) (pushC (cpf Q.cs Q.chi) k (Tmap Q.chi F w) z) = z := by
  let X := cpf Q.cs Q.chi
  let f := Tmap Q.chi F w
  obtain ⟨τ, hτ, him, row⟩ := signedFaceAction Q F hw k
  have hf (s : faces X k) (x) (hx : x ∈ s.1) : f (f x) = x :=
    tmap_sq Q F hw (HXLTJAux.face_sub_verts Q (Finset.mem_filter.mp s.2).1 hx)
  funext t
  change pushC X k f (pushC X k f z) t = z t
  conv_lhs => rw [← hτ t, row, row]
  rw [him, show isgn f (t.1.image f) = isgn f t.1 from (isgn_image_involution f t.1 (hf t)).symm,
    ← mul_assoc]
  unfold isgn
  rw [← mul_pow]
  norm_num

theorem sphereMultiplicity (Q : CoxFactor) (F : Refl) (w : Q.G) {m : ℕ}
    {facets : ℕ → Finset (AtomOf (CPFVtx Q.B))}
    (hs : SHL.IsShelling (Kfw Q.cs Q.chi F w) m facets) :
    (LCTRE.Nsph (fun k : Fin m => facets k) : ℚ) = SG3N.NF Q F w := by
  obtain ⟨hi, hc, hg, hsh⟩ := HXLTJAux.tre_hyps _ m facets hs
  have he := LCTRE.unitProof_TRE _ m (fun k : Fin m => facets k) _ _ hs.1 hi hc hg hsh
  have hd := HXSG3NAux.two_dim CC.unitProof_CC Q F w
  have hr : SG3N.rJ Q F w - 1 = dim (Kfw Q.cs Q.chi F w) := by
    unfold SG3N.rJ
    omega
  unfold SG3N.NF
  rw [hr, he, Int.cast_mul, Int.cast_natCast]
  change _ = LTJ.sg _ * (LTJ.sg _ * _)
  rw [← mul_assoc, HXLTJAux.sg_sq, one_mul]

theorem exists_multiplicity (Q : CoxFactor) (F : Refl) (w : Q.G) :
    ∃ N : ℕ, (N : ℚ) = SG3N.NF Q F w := by
  obtain ⟨m, facets, hs⟩ := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  exact ⟨_, sphereMultiplicity Q F w hs⟩

section IntegralLattices

variable {M P R : Type} [AddCommGroup M] [AddCommGroup P] [AddCommGroup R]

/-- Coordinates for a split epimorphism, with the inverse evaluated on the two summands. -/
private theorem split_coordinates (d : M →ₗ[ℤ] R) (s : R →ₗ[ℤ] M) (hs : d.comp s = LinearMap.id) :
    ∃ e : M ≃ₗ[ℤ] d.ker × R, ∀ z, e.symm z = z.1.val + s z.2 := by
  let e := (LinearMap.exact_subtype_ker_map d).splitSurjectiveEquiv d.ker.injective_subtype ⟨s, hs⟩
  exact ⟨e.val, fun _ => rfl⟩

/-- An odd entry of the off-diagonal block gives a split regular pair. -/
private theorem offDiagonal [Module.Free ℤ P] [Module.Finite ℤ P]
    [Module.Free ℤ R] [Module.Finite ℤ R] (A : R →ₗ[ℤ] P) :
    (∃ h : R →ₗ[ℤ] P, A = h + h) ∨
      ∃ x : P × R, ∃ l : P × R →ₗ[ℤ] ℤ, l x = 0 ∧ l (x.1 + A x.2, -x.2) = 1 := by
  classical
  let b := Module.finBasis ℤ P
  let c := Module.finBasis ℤ R
  by_cases he : ∀ j i, Even (b.equivFun (A (c j)) i)
  · let h := c.constr ℤ fun j => b.equivFun.symm fun i => b.equivFun (A (c j)) i / 2
    refine Or.inl ⟨h, c.ext fun j => ?_⟩
    apply b.equivFun.injective
    funext i
    simp only [LinearMap.add_apply, h, Module.Basis.constr_basis, map_add, Pi.add_apply,
      LinearEquiv.apply_symm_apply]
    obtain ⟨u, hu⟩ := he j i
    omega
  · push Not at he
    obtain ⟨j, i, hij⟩ := he
    let a := b.equivFun (A (c j)) i / 2
    have ha : b.coord i (A (c j)) = 2 * a + 1 := by
      change b.equivFun (A (c j)) i = 2 * (b.equivFun (A (c j)) i / 2) + 1
      rw [Int.even_iff] at hij
      omega
    have hi : b.coord i (b i) = 1 := by simp [Module.Basis.coord_apply]
    have hj : c.coord j (c j) = 1 := by simp [Module.Basis.coord_apply]
    let l := (b.coord i).coprod (a • c.coord j)
    refine Or.inr ⟨((-a) • b i, c j), l, ?_, ?_⟩
    · change b.coord i ((-a) • b i) + a * c.coord j (c j) = 0
      simp [hj]
    · change b.coord i ((-a) • b i + A (c j)) + a * c.coord j (-(c j)) = 1
      rw [map_add, map_smul, map_neg, hi, hj, ha]
      simp only [smul_eq_mul, mul_one]
      ring

private theorem involution_alternative [Module.Free ℤ M] [Module.Finite ℤ M]
    (g : M →ₗ[ℤ] M) (hg : Function.Involutive g) :
    (∃ a b : ℕ, ∃ e : M ≃ₗ[ℤ] (Fin a → ℤ) × (Fin b → ℤ),
      ∀ z, e (g z) = ((e z).1, -(e z).2)) ∨
      ∃ x : M, ∃ l : M →ₗ[ℤ] ℤ, l x = 0 ∧ l (g x) = 1 := by
  classical
  let d : M →ₗ[ℤ] M := g - LinearMap.id
  let π := d.rangeRestrict
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨E, hE⟩ := split_coordinates π s hs
  have hfixed (p : π.ker) : g p.val = p.val := by
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp p.2)
    exact sub_eq_zero.mp h
  let A : d.range →ₗ[ℤ] π.ker := ((g + LinearMap.id).comp s).codRestrict π.ker (by
    intro r
    apply Subtype.ext
    change g (g (s r) + s r) - (g (s r) + s r) = 0
    rw [map_add, hg]
    abel)
  have hact (p : π.ker × d.range) :
      g (E.symm p) = E.symm (p.1 + A p.2, -p.2) := by
    rw [hE, hE]
    change g (p.1.val + s p.2) = p.1.val + (g (s p.2) + s p.2) + s (-p.2)
    rw [map_add, hfixed, map_neg]
    abel
  rcases offDiagonal A with ⟨h, hh⟩ | ⟨x, l, hx, hx'⟩
  · let shear := ((LinearEquiv.prodComm ℤ π.ker d.range).trans
        ((LinearEquiv.refl ℤ d.range).skewProd (LinearEquiv.refl ℤ π.ker) h)).trans
          (LinearEquiv.prodComm ℤ d.range π.ker)
    let coords := (Module.finBasis ℤ π.ker).equivFun.prodCongr (Module.finBasis ℤ d.range).equivFun
    refine Or.inl ⟨_, _, (E.trans shear).trans coords, ?_⟩
    intro z
    obtain ⟨p, rfl⟩ := E.symm.surjective z
    rw [hact]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change (_, (Module.finBasis ℤ d.range).equivFun (-p.2)) = _
    congr 1
    · apply congrArg (Module.finBasis ℤ π.ker).equivFun
      change p.1 + A p.2 + h (-p.2) = p.1 + h p.2
      rw [hh, LinearMap.add_apply, map_neg]
      abel
    · exact map_neg _ _
  · exact Or.inr ⟨E.symm x, l.comp E.toLinearMap, by simpa using hx,
      by simpa [hact] using hx'⟩

private theorem split_regular (g : M →ₗ[ℤ] M) (hg : Function.Involutive g)
    (x : M) (l : M →ₗ[ℤ] ℤ) (h₀ : l x = 0) (h₁ : l (g x) = 1) :
    ∃ (D : Submodule ℤ M) (j : D →ₗ[ℤ] D), Function.Involutive j ∧
      ∃ E : M ≃ₗ[ℤ] D × (ℤ × ℤ), ∀ z, E (g z) = (j (E z).1, (E z).2.swap) := by
  let π := l.prod (l.comp g)
  have hπ (y : M) : π (g y) = (π y).swap := Prod.ext rfl (congrArg l (hg y))
  let s := (LinearMap.toSpanSingleton ℤ M (g x)).coprod (LinearMap.toSpanSingleton ℤ M x)
  have hs : π.comp s = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change (l (a • g x + b • x), l (g (a • g x + b • x))) = (a, b)
    simp [hg x, h₀, h₁]
  obtain ⟨E, hE⟩ := split_coordinates π s hs
  have hk : ∀ y ∈ π.ker, g y ∈ π.ker := by
    intro y hy
    rw [LinearMap.mem_ker, hπ, LinearMap.mem_ker.mp hy]
    rfl
  let j : π.ker →ₗ[ℤ] π.ker := g.restrict hk
  refine ⟨π.ker, j, fun z => Subtype.ext (hg z.1), E, ?_⟩
  intro y
  obtain ⟨⟨p, a, b⟩, rfl⟩ := E.symm.surjective y
  rw [LinearEquiv.apply_symm_apply]
  apply E.symm.injective
  rw [LinearEquiv.symm_apply_apply, hE, hE]
  change g (p.val + (a • g x + b • x)) = g p.val + (b • g x + a • x)
  simp only [map_add, map_smul, hg x]
  abel

private abbrev HasBlocks (g : M →ₗ[ℤ] M) : Prop :=
  ∃ a b c : ℕ, ∃ e : M ≃ₗ[ℤ] ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ),
    ∀ z, e (g z) = (((e z).1.1, -(e z).1.2), fun j => ((e z).2 j).swap)

private theorem classify_by_rank (n : ℕ) :
    ∀ (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      (g : L →ₗ[ℤ] L), Module.finrank ℤ L = n → Function.Involutive g → HasBlocks g := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ _ g hdim hg
    rcases involution_alternative g hg with ⟨a, b, e, h⟩ | ⟨x, l, h₀, h₁⟩
    · let E := e.trans (LinearEquiv.prodUnique (R := ℤ) (M₂ := Fin 0 → ℤ × ℤ)).symm
      refine ⟨a, b, 0, E, fun z => Prod.ext (h z) (Subsingleton.elim _ _)⟩
    · obtain ⟨D, j, hj, E, hE⟩ := split_regular g hg x l h₀ h₁
      have hr := E.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hr
      obtain ⟨a, b, c, e, h⟩ := ih (Module.finrank ℤ D) (by omega) D j rfl hj
      let joinPair := (LinearEquiv.prodComm ℤ (Fin c → ℤ × ℤ) (ℤ × ℤ)).trans
        (Fin.consLinearEquiv ℤ (fun _ : Fin (c + 1) => ℤ × ℤ))
      let full := (((E.trans (e.prodCongr (.refl ℤ (ℤ × ℤ)))).trans
        (LinearEquiv.prodAssoc ℤ _ _ _)).trans ((LinearEquiv.refl ℤ _).prodCongr joinPair))
      refine ⟨a, b, c + 1, full, ?_⟩
      intro z
      change ((e (E (g z)).1).1, Fin.cons (α := fun _ : Fin (c + 1) => ℤ × ℤ)
        (E (g z)).2 (e (E (g z)).1).2) = _
      rw [hE, h]
      apply Prod.ext
      · rfl
      · funext i
        refine Fin.cases ?_ (fun t => ?_) i <;> rfl

/-- The integral trivial, sign, and regular summands of a finite free involution lattice. -/
theorem integralInvolution [Module.Free ℤ M] [Module.Finite ℤ M] (g : M →ₗ[ℤ] M)
    (hg : Function.Involutive g) :
    ∃ a b c : ℕ, ∃ e : M ≃ₗ[ℤ] ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ),
      ∀ z, e (g z) = (((e z).1.1, -(e z).1.2), fun j => ((e z).2 j).swap) :=
  classify_by_rank _ M g rfl hg

end IntegralLattices

theorem cycleBlocks (Q : CoxFactor) (F : Refl) {w : Q.G} (hw : w * w = 1)
    (m n : ℤ) :
    let X := cpf Q.cs Q.chi
    let T := Tmap Q.chi F w
    ∃ a b c : ℕ, ∃ e : (bd X m n).ker ≃ₗ[ℤ] ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ),
      ∀ z : (bd X m n).ker, ∀ hz : pushC X m T z.val ∈ (bd X m n).ker,
        e ⟨_, hz⟩ = (((e z).1.1, -(e z).1.2), fun j => ((e z).2 j).swap) := by
  let X := cpf Q.cs Q.chi
  let T := Tmap Q.chi F w
  have hker : ∀ z ∈ (bd X m n).ker, pushC X m T z ∈ (bd X m n).ker := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    rw [boundary_pushC, LinearMap.mem_ker.mp hz, map_zero]
  let g : (bd X m n).ker →ₗ[ℤ] (bd X m n).ker := (pushC X m T).restrict hker
  obtain ⟨a, b, c, e, h⟩ := integralInvolution g (fun z => Subtype.ext (pushC_sq Q F hw m z.val))
  exact ⟨a, b, c, e, fun z _ => h z⟩

theorem blockRank {L : Type} [AddCommGroup L] {a b c : ℕ}
    (e : L ≃ₗ[ℤ] ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ)) :
    Module.finrank ℤ L = a + b + 2 * c := by
  simpa [Module.finrank_prod, Module.finrank_pi_fintype, mul_comm] using e.finrank_eq

theorem blockTrace {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (f : L →ₗ[ℤ] L) {a b c : ℕ}
    (e : L ≃ₗ[ℤ] ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ))
    (hf : ∀ z, e (f z) = (((e z).1.1, -(e z).1.2), fun i => ((e z).2 i).swap)) :
    LinearMap.trace ℤ L f = (a : ℤ) - b := by
  let S : (Fin c → ℤ × ℤ) →ₗ[ℤ] (Fin c → ℤ × ℤ) := LinearMap.pi (fun i =>
    (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap.comp (LinearMap.proj i))
  let u := LinearEquiv.piCongrRight (fun _ : Fin c =>
    (LinearEquiv.refl ℤ ℤ).prodCongr (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ))
  have hu : u.conj S = -S := by
    apply LinearMap.ext
    intro p
    funext i
    rfl
  have ht := LinearMap.trace_conj' S u
  rw [hu, map_neg] at ht
  have hs : LinearMap.trace ℤ _ S = 0 := by omega
  let p : (Fin a → ℤ) →ₗ[ℤ] (Fin a → ℤ) := LinearMap.id
  let m : (Fin b → ℤ) →ₗ[ℤ] (Fin b → ℤ) := -LinearMap.id
  have he : e.conj f = (p.prodMap m).prodMap S := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e (f (e.symm (e x))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hf x
  rw [← LinearMap.trace_conj' f e, he, LinearMap.trace_prodMap', LinearMap.trace_prodMap', hs]
  simp [p, m, LinearMap.trace_id, sub_eq_add_neg]

private theorem selectSign {L : Type} [AddCommGroup L] {a b c N : ℕ} (p : Prop) [Decidable p]
    (e : L ≃ₗ[ℤ] ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ))
    (ht : (a : ℤ) - b = (if p then 1 else -1) * N) (hs : a + b ≤ N) :
    a + b = N ∧ ∃ E : L ≃ₗ[ℤ] (Fin N → ℤ) × (Fin c → ℤ × ℤ), ∀ x y : L,
      e y = (((e x).1.1, -(e x).1.2), fun i => ((e x).2 i).swap) →
      E y = ((fun i => (if p then 1 else -1) * (E x).1 i), fun i => ((E x).2 i).swap) := by
  classical
  by_cases hp : p
  · simp only [hp, ↓reduceIte, one_mul] at ht ⊢
    have hb : b = 0 := by omega
    have ha : a = N := by omega
    subst b
    subst a
    let keep := LinearEquiv.prodUnique (R := ℤ) (M := Fin N → ℤ) (M₂ := Fin 0 → ℤ)
    refine ⟨by simp, e.trans (keep.prodCongr (.refl ℤ _)), ?_⟩
    intro x y h
    change ((e y).1.1, (e y).2) = _
    rw [h]
    rfl
  · simp only [hp, ↓reduceIte, neg_one_mul] at ht ⊢
    have ha : a = 0 := by omega
    have hb : b = N := by omega
    subst a
    subst b
    let keep := (LinearEquiv.prodComm ℤ (Fin 0 → ℤ) (Fin N → ℤ)).trans
      (LinearEquiv.prodUnique (R := ℤ) (M := Fin N → ℤ) (M₂ := Fin 0 → ℤ))
    refine ⟨by simp, e.trans (keep.prodCongr (.refl ℤ _)), ?_⟩
    intro x y h
    change ((e y).1.2, (e y).2) = _
    rw [h]
    rfl

private theorem normBound {L : Type} [AddCommGroup L] {a b c N : ℕ}
    (p : Prop) [Decidable p] (j : L →ₗ[ℤ] L)
    (e : L ≃ₗ[ℤ] ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ))
    (he : ∀ x, e (j x) = (((e x).1.1, -(e x).1.2), fun i => ((e x).2 i).swap))
    (ht : (a : ℤ) - b = (if p then 1 else -1) * N)
    (hn : ∀ x, j x = (-(if p then 1 else -1) : ℤ) • x →
      ∃ y, x = y - (if p then 1 else -1 : ℤ) • j y) : a + b ≤ N := by
  classical
  by_cases hp : p
  · simp only [hp, ↓reduceIte, one_mul, neg_one_zsmul, one_zsmul] at ht hn
    suffices b = 0 by omega
    by_contra hb
    let i : Fin b := ⟨0, Nat.pos_of_ne_zero hb⟩
    let x := e.symm ((0, fun _ => 1), 0)
    have hx : e x = ((0, fun _ => 1), 0) := e.apply_symm_apply _
    obtain ⟨y, hy⟩ := hn x (by apply e.injective; rw [he, map_neg, hx]; rfl)
    have h := congrArg (fun z : L => (e z).1.2 i) hy
    change (e x).1.2 i = (e (y - j y)).1.2 i at h
    rw [hx, map_sub, he] at h
    change (1 : ℤ) = (e y).1.2 i - (-(e y).1.2 i) at h
    omega
  · simp only [hp, ↓reduceIte, neg_one_mul, neg_neg, one_zsmul, neg_one_zsmul, sub_neg_eq_add] at ht hn
    suffices a = 0 by omega
    by_contra ha
    let i : Fin a := ⟨0, Nat.pos_of_ne_zero ha⟩
    let x := e.symm ((fun _ => 1, 0), 0)
    have hx : e x = ((fun _ => 1, 0), 0) := e.apply_symm_apply _
    obtain ⟨y, hy⟩ := hn x (by apply e.injective; rw [he, hx]; simp; rfl)
    have h := congrArg (fun z : L => (e z).1.1 i) hy
    change (e x).1.1 i = (e (y + j y)).1.1 i at h
    rw [hx, map_add, he] at h
    change (1 : ℤ) = (e y).1.1 i + (e y).1.1 i at h
    omega

theorem rationalTrace (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) (φ) (hφ : LTJ.Induced Q g φ) :
    LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
      (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then 1 else -1) *
        SG3N.NF Q F w := by
  have ht := ((SG2.unitProof_SG2 Q F w).2 g hg).2 φ hφ
  rw [ht.1, SG3N.NF_bridge]
  congr 1
  have hd := HXSG3NAux.two_dim CC.unitProof_CC Q F w
  have hr : (Fintype.card Q.B : ℤ) - SG2.rJ Q F w =
      (Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w) := by unfold SG2.rJ; omega
  rw [hr]
  split_ifs with he
  · rw [HXLTJAux.sg_congr (b := 0) (by simpa using Int.even_iff.mp he), HXLTJAux.sg_zero]
  · rw [HXLTJAux.sg_congr (b := 1) (by simpa using Int.not_even_iff.mp he)]
    norm_num [LTJ.sg]

section ChangeOfScalars

private theorem trace_from_lattice {L V : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [AddCommGroup V] [Module ℚ V] (i : L →ₗ[ℤ] V) (hi : Function.Injective i)
    (hd : ∀ y : V, ∃ (d : ℕ) (x : L), 0 < d ∧ (d : ℚ) • y = i x)
    (g : L →ₗ[ℤ] L) (q : V →ₗ[ℚ] V) (hq : ∀ x, q (i x) = i (g x)) :
    (LinearMap.trace ℤ L g : ℚ) = LinearMap.trace ℚ V q := by
  classical
  let S := nonZeroDivisors ℤ
  let _ : IsLocalizedModule S i :=
    { map_units := fun s => (isLocalizedModule_id S V ℚ).map_units s
      surj := by
        intro y
        obtain ⟨d, x, hpos, hx⟩ := hd y
        have hn : (d : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
        refine ⟨(x, ⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero hn⟩), ?_⟩
        simpa [Submonoid.smul_def, Nat.cast_smul_eq_nsmul] using hx
      exists_of_eq := fun h => ⟨1, congrArg _ (hi h)⟩ }
  let b := Module.finBasis ℤ L
  rw [LinearMap.trace_eq_matrix_trace ℤ b, LinearMap.trace_eq_matrix_trace ℚ (b.ofIsLocalizedModule ℚ S i)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, hq, Module.Basis.ofIsLocalizedModule_repr_apply]

private noncomputable def faceIndex (Q : CoxFactor) (k : ℕ) (n : ℤ) (hk : n + 1 = k) :
    LCTRO.Fc (LTJ.Vt Q) (LTJ.Xc Q) k ≃ faces (cpf Q.cs Q.chi) n :=
  Equiv.ofBijective (fun s => ⟨s.1.map (Function.Embedding.subtype _), Finset.mem_filter.mpr
      ⟨HXLTJAux.mem_xc.mp s.2.1, by rw [Finset.card_map, s.2.2, hk]⟩⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (Finset.map_inj.mp (congrArg Subtype.val h))
    · intro t
      obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.2
      let s := t.1.subtype (· ∈ verts (cpf Q.cs Q.chi))
      have hs : s.map (Function.Embedding.subtype _) = t.1 :=
        Finset.subtype_map_of_mem (HXLTJAux.face_sub_verts Q ht)
      have hcard := congrArg Finset.card hs
      rw [Finset.card_map] at hcard
      exact ⟨⟨s, HXLTJAux.mem_xc.mpr (hs ▸ ht), by omega⟩, Subtype.ext hs⟩)

private theorem cast_boundary_row (Q : CoxFactor) (k : ℕ) (z : Chains (cpf Q.cs Q.chi) (k : ℤ))
    (t : LCTRO.Fc (LTJ.Vt Q) (LTJ.Xc Q) k) :
    LCTRO.bd _ (LTJ.Xc Q) k (fun s => (z (faceIndex Q (k+1) k (by omega) s) : ℚ)) t =
      (bd (cpf Q.cs Q.chi) k (k-1) z (faceIndex Q k (k-1) (by omega) t) : ℤ) := by
  let e := faceIndex Q (k+1) k (by omega)
  simp only [LCTRO.bd, bd, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply]
  rw [← e.sum_comp]
  push_cast
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [← HXG1DAux.entry_eq s.1 t.1 (by rw [s.2.2, t.2.2])]
  exact congrArg (Int.cast : ℤ → ℚ)
    (F10.Stellar.bdSum_map (OrderEmbedding.subtype (· ∈ verts (cpf Q.cs Q.chi))) s.1 t.1).symm

private theorem faceSign_cast (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) (s : Finset (LTJ.Vt Q)) :
    LCTRO.osign g s = (isgn (Tmap Q.chi F w) (s.map (Function.Embedding.subtype _)) : ℚ) := by
  unfold LCTRO.osign isgn
  push_cast
  congr 1
  simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map,
    Function.Embedding.subtype_apply, ← hg, Subtype.coe_lt_coe]

private theorem cast_action_row (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) (k : ℕ) (n : ℤ) (hk : n + 1 = k)
    (z : Chains (cpf Q.cs Q.chi) n) (t : LCTRO.Fc (LTJ.Vt Q) (LTJ.Xc Q) k) :
    LCTRO.gC (LTJ.Xc Q) g k (fun s => (z (faceIndex Q k n hk s) : ℚ)) t =
      (pushC (cpf Q.cs Q.chi) n (Tmap Q.chi F w) z (faceIndex Q k n hk t) : ℤ) := by
  let e := faceIndex Q k n hk
  simp only [LCTRO.gC, pushC, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply]
  rw [← e.sum_comp]
  push_cast
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  change _ = ((if (s.1.map (Function.Embedding.subtype _)).image (Tmap Q.chi F w) =
      t.1.map (Function.Embedding.subtype _) then
    isgn (Tmap Q.chi F w) (s.1.map (Function.Embedding.subtype _)) else 0 : ℤ) : ℚ)
  simp only [← HXLTJAux.map_g_eq Q F w g hg s.1, Finset.map_inj]
  by_cases h : t.1 = s.1.map g.toEmbedding
  · simp only [h, ↓reduceIte]
    exact faceSign_cast Q F w g hg s.1
  · simp [h, Ne.symm h]

private theorem cycle_lattice (Q : CoxFactor) (k : ℕ) :
    let X := cpf Q.cs Q.chi
    let H := (bd X (k : ℤ) (k-1)).ker
    let Z := LCTRO.Z (LTJ.Vt Q) (LTJ.Xc Q) (k+1)
    ∃ i : H →ₗ[ℤ] Z, Function.Injective i ∧
      (∀ y : Z, ∃ (d : ℕ) (x : H), 0 < d ∧ (d : ℚ) • y = i x) ∧
      ∀ x σ, (i x).val σ = (x.val (faceIndex Q (k+1) k (by omega) σ) : ℚ) := by
  let X := cpf Q.cs Q.chi
  let K := LTJ.Xc Q
  let H := (bd X (k : ℤ) (k-1)).ker
  let Z := LCTRO.Z (LTJ.Vt Q) K (k+1)
  let e := faceIndex Q (k+1) k (by omega)
  let t := faceIndex Q k (k-1) (by omega)
  let i : H →ₗ[ℤ] Z :=
    { toFun := fun x => ⟨fun σ => (x.val (e σ) : ℚ), by
        change LCTRO.bd _ K k _ = 0
        funext τ
        rw [cast_boundary_row, LinearMap.mem_ker.mp x.2]
        simp⟩
      map_add' := fun x y => by
        apply Subtype.ext
        funext σ
        exact Int.cast_add _ _
      map_smul' := fun a x => by
        apply Subtype.ext
        funext σ
        change ((a * x.val (e σ) : ℤ) : ℚ) = a • (x.val (e σ) : ℚ)
        simp }
  refine ⟨i, ?_, ?_, fun _ _ => rfl⟩
  · intro x y h
    apply Subtype.ext
    funext s
    obtain ⟨σ, rfl⟩ := e.surjective s
    exact Int.cast_injective (α := ℚ) (congrArg (fun u : Z => u.val σ) h)
  · intro y
    obtain ⟨d, v, hd, hv⟩ := HXG1DAux.clear_den y.val
    let z : Chains X (k : ℤ) := fun s => v (e.symm s)
    have hrow : (fun σ => (z (e σ) : ℚ)) = (d : ℚ) • y.val := by
      funext σ
      simpa [z, Pi.smul_apply, smul_eq_mul] using hv σ
    have hcycle : z ∈ H := by
      apply LinearMap.mem_ker.mpr
      funext τ
      obtain ⟨s, rfl⟩ := t.surjective τ
      apply Int.cast_injective (α := ℚ)
      have h := cast_boundary_row Q k z s
      have hy : LCTRO.bd _ K k y.val = 0 := LinearMap.mem_ker.mp y.2
      rw [hrow, map_smul, hy, smul_zero] at h
      exact h.symm.trans (by simp)
    exact ⟨d, ⟨z, hcycle⟩, hd, Subtype.ext hrow.symm⟩

private theorem rationalTop (Q : CoxFactor) (k : ℕ) (hk : Fintype.card Q.B = k+1) :
    ∃ E : LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (k+1) ≃ₗ[ℚ] LCTRO.Z (LTJ.Vt Q) (LTJ.Xc Q) (k+1),
      ∀ z, E.symm z = LCTRO.hcls (LTJ.Vt Q) (LTJ.Xc Q) (k+1) z := by
  let V := LTJ.Vt Q
  let K := LTJ.Xc Q
  let Z := LCTRO.Z V K (k+1)
  let Hq := LCTRO.H V K (k+1)
  have hB : LCTRO.B V K (k+1) = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    apply LinearMap.ext
    intro u
    have hu : u = 0 := by
      funext σ
      have hd := HXG1DAux.xc_dim Q
      have hle := Finset.le_sup (f := Finset.card) σ.2.1
      have hc := σ.2.2
      change σ.1.card ≤ (LTJ.Xc Q).sup Finset.card at hle
      unfold dim at hd
      omega
    rw [hu, map_zero, LinearMap.zero_apply]
  have hb : Submodule.comap Z.subtype (LCTRO.B V K (k+1)) = ⊥ := by
    rw [hB, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨Submodule.quotEquivOfEqBot _ hb, fun _ => Submodule.quotEquivOfEqBot_symm_apply _ _ _⟩

private theorem cycle_trace (Q : CoxFactor) (F : Refl) (w : Q.G) (k : ℕ)
    (hk : Fintype.card Q.B = k + 1)
    (j : (bd (cpf Q.cs Q.chi) (k : ℤ) (k-1)).ker →ₗ[ℤ] (bd (cpf Q.cs Q.chi) (k : ℤ) (k-1)).ker)
    (hj : ∀ z, (j z).val = pushC (cpf Q.cs Q.chi) k (Tmap Q.chi F w) z.val) :
    (LinearMap.trace ℤ _ j : ℚ) =
      (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then 1 else -1) *
        SG3N.NF Q F w := by
  classical
  let Hq := LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (k+1)
  obtain ⟨g, hg⟩ := HXLTJAux.exists_g Q F w
  obtain ⟨φ, hφ⟩ := ((SG2.unitProof_SG2 Q F w).2 g hg).1
  have ht := rationalTrace Q F w g hg φ hφ
  rw [hk] at ht
  obtain ⟨E, hmk⟩ := rationalTop Q k hk
  obtain ⟨i, hi, hd, he⟩ := cycle_lattice Q k
  let Iq := (E.symm.toLinearMap.restrictScalars ℤ).comp i
  have hiq : Function.Injective Iq := E.symm.injective.comp hi
  have hdq (y : Hq) : ∃ (d : ℕ) (x : (bd (cpf Q.cs Q.chi) (k : ℤ) (k-1)).ker),
      0 < d ∧ (d : ℚ) • y = Iq x := by
    obtain ⟨d, x, hd', hx⟩ := hd (E y)
    exact ⟨d, x, hd', by simpa [Iq] using congrArg E.symm hx⟩
  have hq (x) : φ (k+1) (Iq x) = Iq (j x) := by
    change φ (k+1) (E.symm (i x)) = E.symm (i (j x))
    rw [hmk, hmk]
    apply hφ
    funext t
    have hfun : (i x).val = fun σ => (x.val (faceIndex Q (k+1) k (by omega) σ) : ℚ) := funext (he x)
    rw [he, hfun, hj]
    exact (cast_action_row Q F w g hg (k+1) k (by omega) x.val t).symm
  rw [trace_from_lattice Iq hiq hdq j (φ (k+1)) hq, hk]
  exact ht

end ChangeOfScalars

section Euler

private theorem faceOrbitCard (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) :
    letI := Fintype.ofFinite Q.G
    ((Finset.univ : Finset Q.G).image fun u => s.image (act Q.cs u)).card = (stabF Q.cs s).index := by
  classical
  let _ := Fintype.ofFinite Q.G
  let _ : MulAction Q.G (Finset (CPFVtx Q.B)) := {
    smul u t := t.image (act Q.cs u)
    one_smul t := by
      change t.image (act Q.cs 1) = t
      rw [show act Q.cs (1 : Q.G) = id by funext v; exact F18.OptApi.act_one_apply Q.cs v]
      exact Finset.image_id
    mul_smul u v t := by
      change t.image (act Q.cs (u * v)) = (t.image (act Q.cs v)).image (act Q.cs u)
      rw [Finset.image_image]
      apply Finset.image_congr
      intro a _
      change CPFVtx.mk a.root (F16.CoxeterSystem.geometricRepresentation Q.cs (u * v) a.pt) = _
      rw [map_mul]
      rfl }
  let O := (Finset.univ : Finset Q.G).image fun u => s.image (act Q.cs u)
  have hO : (↑O : Set _) = MulAction.orbit Q.G s := by
    ext t
    simp only [O, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, MulAction.mem_orbit_iff]
    rfl
  calc
    O.card = Nat.card (O : Set (Finset (CPFVtx Q.B))) := by simp
    _ = Nat.card (MulAction.orbit Q.G s) := by rw [hO]
    _ = Nat.card (Q.G ⧸ MulAction.stabilizer Q.G s) := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Q.G s)
    _ = _ := rfl

theorem eulerByStabilizers (Q : CoxFactor) :
    LCTRE.rchi (cpf Q.cs Q.chi) = ∑ f ∈ gammaC Q.chi, -((-1 : ℤ) ^ f.card) *
      (stabF Q.cs (HXSHTAAux.sheetFace Q (xv Q.chi) 1 f)).index := by
  classical
  let _ := Fintype.ofFinite Q.G
  let sheet := HXSHTAAux.sheetFace Q (xv Q.chi)
  let lifts (f : Finset (Q.B →₀ ℝ)) := Finset.univ.image (fun u : Q.G => sheet u f)
  have hcard (f) : (lifts f).card = (stabF Q.cs (sheet 1 f)).index := by
    rw [← faceOrbitCard]
    congr 1
    apply Finset.image_congr
    intro u _
    simp only [sheet, HXSHTAAux.sheetFace, Finset.image_image]
    apply Finset.image_congr
    intro a _
    change CPFVtx.mk a (F16.CoxeterSystem.geometricRepresentation Q.cs u _) = CPFVtx.mk a
      (F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.CoxeterSystem.geometricRepresentation Q.cs 1 _))
    rw [map_one, Module.End.one_apply]
  have hdis : Set.PairwiseDisjoint (↑(gammaC Q.chi)) lifts := by
    intro f _ g _ hfg
    apply Finset.disjoint_left.mpr
    intro s hf hg
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hg
    exact hfg (Finset.Subset.antisymm
      ((HXSHTAAux.sheet_sub Q).mp hv.symm.subset).1 ((HXSHTAAux.sheet_sub Q).mp hv.subset).1)
  have hX : cpf Q.cs Q.chi = (gammaC Q.chi).biUnion lifts := by
    ext s
    unfold cpf
    constructor
    · rintro h
      obtain ⟨⟨f, u⟩, hf, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_biUnion.mpr ⟨f, (Finset.mem_product.mp hf).1, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
    · intro h
      obtain ⟨f, hf, hs⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨(f, u), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, rfl⟩
  unfold LCTRE.rchi
  rw [hX, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro f _
  rw [← hcard]
  calc
    _ = ∑ _s ∈ lifts f, -((-1 : ℤ) ^ f.card) := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
      rw [HXSHTAAux.sheet_card]
    _ = _ := by simp [mul_comm]

private theorem identity_chain {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) :
    LCTRO.gC X (1 : Equiv.Perm V) k = LinearMap.id := by
  classical
  have hs (s : Finset V) : LCTRO.osign (1 : Equiv.Perm V) s = 1 := by
    unfold LCTRO.osign
    calc
      _ = (-1 : ℚ) ^ (0 : ℕ) := by
        apply congrArg (fun n : ℕ => (-1 : ℚ) ^ n)
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro p _ hp
        exact (not_lt_of_gt hp.1) hp.2
      _ = 1 := pow_zero _
  apply LinearMap.ext
  intro z
  funext t
  have hv (i : LCTRO.Fc V X k) : t.val = i.val ↔ t = i := ⟨Subtype.ext, congrArg Subtype.val⟩
  simp [LCTRO.gC, Matrix.mulVec, dotProduct, hs, ite_mul, Finset.map_eq_image, hv]

private theorem identity_orbit_euler {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V))
    (hX : LCTRO.IsCx X) : LCTRO.rchiK X (1 : Equiv.Perm V) = (LCTRE.rchi X : ℚ) := by
  classical
  let lift := fun s : Finset V => s.image (fun v => ({v} : Finset V))
  have hU (s : Finset V) : LCTRO.U (lift s) = s := by ext x; simp [LCTRO.U, lift]
  have hinj : Function.Injective lift := fun a b h => by simpa only [hU] using congrArg LCTRO.U h
  have hsingle (v : V) : LCTRO.orbit (1 : Equiv.Perm V) v = {v} := by
    ext x
    simp [LCTRO.orbit, Equiv.Perm.sameCycle_one, eq_comm]
  have hK : LCTRO.K X 1 = X.image lift := by
    ext A
    constructor
    · intro h
      obtain ⟨ha, hface⟩ := HXLTJAux.mem_KT.mp h
      have hsing (O : Finset V) (hO : O ∈ A) : ∃ v, O = {v} := by
        obtain ⟨⟨v, hv⟩, _⟩ := HXLTJAux.mem_atomsT.mp (ha hO)
        exact ⟨v, hv.symm.trans (hsingle v)⟩
      refine Finset.mem_image.mpr ⟨_, hface, ?_⟩
      ext O
      constructor
      · rintro hO
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hO
        simp only [LCTRO.U, Finset.mem_biUnion, id_eq] at hv
        obtain ⟨A', ha', hv'⟩ := hv
        obtain ⟨x, rfl⟩ := hsing A' ha'
        simpa [Finset.mem_singleton.mp hv'] using ha'
      · intro hO
        obtain ⟨v, rfl⟩ := hsing O hO
        apply Finset.mem_image.mpr
        refine ⟨v, ?_, rfl⟩
        simp only [LCTRO.U, Finset.mem_biUnion, id_eq]
        exact ⟨{v}, hO, by simp⟩
    · intro hA
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
      apply HXLTJAux.mem_KT.mpr
      refine ⟨?_, (hU s).symm ▸ hs⟩
      intro O hO
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hO
      exact HXLTJAux.mem_atomsT.mpr ⟨⟨v, hsingle v⟩, hX s hs {v} (Finset.singleton_subset_iff.mpr hv)⟩
  unfold LCTRO.rchiK LCTRE.rchi
  rw [hK, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  push_cast
  apply Finset.sum_congr rfl
  intro s _
  simp [lift, Finset.card_image_of_injective _ Finset.singleton_injective]

theorem eulerRank (Q : CoxFactor) :
    LCTRE.rchi (cpf Q.cs Q.chi) = (-1 : ℤ) ^ (Fintype.card Q.B + 1) *
      (Module.finrank ℤ (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi)-1)).ker : ℤ) := by
  classical
  let V := LTJ.Vt Q
  let K := LTJ.Xc Q
  let φ (k : ℕ) : LCTRO.H V K k →ₗ[ℚ] LCTRO.H V K k := LinearMap.id
  have hφ : LTJ.Induced Q (1 : Equiv.Perm V) φ := by
    intro k z z' he
    rw [identity_chain, LinearMap.id_apply] at he
    obtain rfl : z' = z := Subtype.ext he
    rfl
  have hT := LCTRO.unitProof_TRO V K (1 : Equiv.Perm V) (HXLTJAux.xc_isCx Q)
    (fun σ hσ => by simpa [Finset.map_eq_image] using hσ)
  have total := hT.2 φ hφ
  rw [Finset.sum_eq_single (Fintype.card Q.B)] at total
  · rw [identity_orbit_euler K (HXLTJAux.xc_isCx Q)] at total
    have hX : LCTRE.rchi K = LCTRE.rchi (cpf Q.cs Q.chi) := by
      rw [← HXG1DAux.xc_image]
      unfold LCTRE.rchi
      rw [Finset.sum_image (fun _ _ _ _ h => Finset.map_inj.mp h)]
      simp [K]
    rw [hX] at total
    let _ : Nonempty Q.B := Q.irr.1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := Q.B)).ne'
    have hdim : dim (cpf Q.cs Q.chi) = (k : ℤ) := by
      have hd := (CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi).2
      omega
    obtain ⟨i, hi, hd, _⟩ := cycle_lattice Q k
    obtain ⟨E, _⟩ := rationalTop Q k hk
    have h := trace_from_lattice i hi hd LinearMap.id LinearMap.id (fun _ => rfl)
    simp only [LinearMap.trace_id, Int.cast_natCast] at h
    let _ : Module.Finite ℚ (LCTRO.H V K (k+1)) := by unfold LCTRO.H; infer_instance
    change _ * LinearMap.trace ℚ _ LinearMap.id = _ at total
    rw [hk, LinearMap.trace_id, E.finrank_eq, ← h] at total
    rw [hk, hdim]
    exact_mod_cast total.symm
  · intro j _ hj
    let _ := G1D.unitProof_G1D Q j hj
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  · intro hj
    have hlt : Fintype.card V < Fintype.card Q.B := by
      simp only [Finset.mem_range] at hj
      omega
    let _ := HXLTJAux.H_sub_of_gt Q _ hlt
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]

end Euler

section FixedFacets

open private HXTROAux.pieces_in_K HXTROAux.union_in_fixed HXTROAux.fixed_weight from Library.Steps.Ltj

private theorem fixedTopOrbitCount (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (s : LCTRO.Fc (LTJ.Vt Q) (LTJ.Xc Q) (Fintype.card Q.B)) (hs : s.val = s.val.map g.toEmbedding) :
    ((s.val.image (LCTRO.orbit g)).card : ℤ) = dim (Kfw Q.cs Q.chi F w) + 1 := by
  classical
  let A := s.val.image (LCTRO.orbit g)
  have hp₀ := HXTROAux.pieces_in_K g (HXLTJAux.xc_isCx Q) s.property.1 hs
  have im (de : DecidableEq (Finset (LTJ.Vt Q))) : @Finset.image _ _ de (LCTRO.orbit g) s.val = A := by
    ext x
    simp only [A, Finset.mem_image]
  have hp : LCTRO.U A = s.val ∧ A ∈ LCTRO.K (LTJ.Xc Q) g := by simpa only [im] using hp₀
  have hK := HXLTJAux.kfw_eq_map Q F w g hg
  have hA : A.map (HXLTJAux.psi0 Q) ∈ Kfw Q.cs Q.chi F w := by
    rw [hK]
    exact Finset.mem_map.mpr ⟨A, hp.2, rfl⟩
  obtain ⟨m, facets, shell⟩ := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  obtain ⟨i, hi, hiA⟩ := (shell.2.1 _).mp hA
  have hFi := (shell.2.1 (facets i)).mpr ⟨i, hi, Finset.Subset.rfl⟩
  rw [hK] at hFi
  obtain ⟨B, hB, hFi⟩ := Finset.mem_map.mp hFi
  change B.map (HXLTJAux.psi0 Q) = facets i at hFi
  rw [← hFi] at hiA
  have hAB : A ⊆ B := Finset.map_subset_map.mp hiA
  have hU := HXTROAux.union_in_fixed g hB
  have hsub : s.val ⊆ LCTRO.U B := by
    rw [← hp.1]
    intro x hx
    simp only [LCTRO.U, Finset.mem_biUnion, id_eq] at hx ⊢
    obtain ⟨O, hO, hx⟩ := hx
    exact ⟨O, hAB hO, hx⟩
  have hdim := (CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi).2
  have heq : s.val = LCTRO.U B := by
    apply Finset.eq_of_subset_of_card_le hsub
    have ht := Finset.le_sup (f := Finset.card) (HXLTJAux.mem_xc.mp hU.1)
    rw [Finset.card_map] at ht
    rw [s.property.2]
    unfold dim at hdim
    omega
  have hBA : B = A := by
    have h := hU.2.2
    rw [← heq, im] at h
    exact h.symm
  have hc := shell.2.2.1 i hi
  rw [← hFi, Finset.card_map, hBA] at hc
  simpa only [im] using hc

private theorem parityOfWeight {a b : ℕ} {d : ℤ} {z : ℚ} (hb : (b : ℤ) = d + 1)
    (hz : (-1 : ℚ) ^ (a + 1) * z = -((-1 : ℚ) ^ b)) :
    z = if Even ((a : ℤ) - 1 - d) then 1 else -1 := by
  simp only [neg_one_pow_eq_ite] at hz
  split_ifs at hz ⊢ <;> simp only [one_mul, neg_one_mul, neg_neg] at hz <;>
    first | linarith | (simp only [Nat.even_iff, Int.even_iff] at *; omega)

theorem fixedFacetSign (Q : CoxFactor) (F : Refl) (w : Q.G)
    (t : faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)))
    (ht : t.val.image (Tmap Q.chi F w) = t.val) :
    isgn (Tmap Q.chi F w) t.val =
      if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then 1 else -1 := by
  classical
  obtain ⟨g, hg⟩ := HXLTJAux.exists_g Q F w
  have hdim := (CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi).2
  obtain ⟨s, rfl⟩ := (faceIndex Q _ _ hdim).surjective t
  change (s.val.map (Function.Embedding.subtype _)).image _ = s.val.map (Function.Embedding.subtype _) at ht
  have hs : s.val = s.val.map g.toEmbedding := (Finset.map_inj.mp ((HXLTJAux.map_g_eq Q F w g hg s.val).trans ht)).symm
  have hcount := fixedTopOrbitCount Q F w g hg s hs
  have hsign := HXTROAux.fixed_weight g s.val hs
  rw [faceSign_cast Q F w g hg] at hsign
  change isgn _ (s.val.map (Function.Embedding.subtype _)) = _
  let A := s.val.image (LCTRO.orbit g)
  have hA : (A.card : ℤ) = dim (Kfw Q.cs Q.chi F w) + 1 := hcount
  have hc (de : DecidableEq (Finset (LTJ.Vt Q))) :
      ((@Finset.image _ _ de (LCTRO.orbit g) s.val).card : ℤ) = dim (Kfw Q.cs Q.chi F w) + 1 := by
    have him : @Finset.image _ _ de (LCTRO.orbit g) s.val = A := by
      ext O
      simp only [A, Finset.mem_image]
    rw [him]
    exact hA
  have h := parityOfWeight (hc _) hsign
  have h' := h.trans (congrArg (fun k : ℕ => if Even ((k : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℚ) else -1) s.property.2)
  split_ifs at h' ⊢ <;> exact_mod_cast h'

end FixedFacets

private theorem normOnPairs {I : Type} [Fintype I] (τ : I → I) (hτ : Function.Involutive τ)
    (u : I → ℤ) (j : (I → ℤ) →ₗ[ℤ] (I → ℤ)) (hj : ∀ z i, j z (τ i) = u i * z i)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hfixed : ∀ i, τ i = i → u i = s)
    (x : I → ℤ) (hx : j x = (-s) • x) : ∃ y, x = y - s • j y := by
  classical
  let key := Fintype.equivFin I
  let y (i : I) := if key i < key (τ i) then x i else 0
  have row (v : I → ℤ) (i) : j v i = u (τ i) * v (τ i) := by simpa only [hτ i] using hj v (τ i)
  refine ⟨y, funext fun i => ?_⟩
  have he : j x i = -s * x i := congrFun hx i
  change x i = y i - s * j y i
  by_cases hlt : key i < key (τ i)
  · rw [row]
    simp [y, hlt, hτ i, not_lt_of_gt hlt]
  · by_cases hfix : τ i = i
    · have h := hj x i
      rw [hfix, hfixed i hfix, he] at h
      have hz : x i = 0 := by rcases hs with rfl | rfl <;> omega
      rw [row, hfix, hz]
      simp [y, hfix]
    · have hrev := lt_of_le_of_ne (le_of_not_gt hlt) (key.injective.ne hfix)
      have hxy : j y i = j x i := by rw [row, row]; simp [y, hτ i, hrev]
      rw [hxy, he]
      simp only [y, hlt, ↓reduceIte]
      rcases hs with rfl | rfl <;> ring

theorem topChainNorm (Q : CoxFactor) (F : Refl) {w : Q.G} (hw : w * w = 1) :
    let X := cpf Q.cs Q.chi
    let s : ℤ := if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then 1 else -1
    let j := pushC X (dim X) (Tmap Q.chi F w)
    ∀ x, j x = (-s) • x → ∃ y, x = y - s • j y := by
  intro X s j
  obtain ⟨τ, hτ, him, row⟩ := signedFaceAction Q F hw (dim X)
  apply normOnPairs τ hτ _ j row s (by dsimp [s]; split <;> simp)
  intro t ht
  apply fixedFacetSign
  rw [← him, ht]

private theorem cycleNormOfFilling {C D : Type} [AddCommGroup C] [AddCommGroup D]
    (d : C →ₗ[ℤ] D) (g : C →ₗ[ℤ] C) (g' : D →ₗ[ℤ] D) (hd : ∀ y, d (g y) = g' (d y))
    (j : d.ker →ₗ[ℤ] d.ker) (hj : ∀ x, (j x).val = g x.val) (s : ℤ)
    (hC : ∀ x, g x = (-s) • x → ∃ y, x = y - s • g y)
    (hfill : ∀ y, d y = s • g' (d y) → ∃ v, d v = d y ∧ v = s • g v)
    (x : d.ker) (hx : j x = (-s) • x) : ∃ y, x = y - s • j y := by
  have heig : g x.val = (-s) • x.val := (hj x).symm.trans (congrArg Subtype.val hx)
  obtain ⟨y, hy⟩ := hC x.val heig
  have hb := congrArg d hy
  rw [x.property, map_sub, map_smul, hd] at hb
  obtain ⟨v, hv, hjv⟩ := hfill y (sub_eq_zero.mp hb.symm)
  let t : d.ker := ⟨y - v, by show d (y-v) = 0; rw [map_sub, hv, sub_self]⟩
  refine ⟨t, Subtype.ext ?_⟩
  change x.val = (y-v) - s • (j t).val
  rw [hy, hj]
  change _ = (y-v) - s • g (y-v)
  rw [map_sub, smul_sub, ← hjv]
  abel

theorem cycleBlockDifference (Q : CoxFactor) (F : Refl) (w : Q.G) {a b c : ℕ}
    (e : (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi)-1)).ker ≃ₗ[ℤ]
      ((Fin a → ℤ) × (Fin b → ℤ)) × (Fin c → ℤ × ℤ))
    (he : ∀ z, ∀ hz : pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z.val ∈
        (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi)-1)).ker,
      e ⟨_, hz⟩ = (((e z).1.1, -(e z).1.2), fun i => ((e z).2 i).swap)) :
    (a : ℚ) - b = (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then 1 else -1) *
      SG3N.NF Q F w := by
  let _ : Nonempty Q.B := Q.irr.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := Q.B)).ne'
  have hdim : dim (cpf Q.cs Q.chi) = (k : ℤ) := by
    have hd := (CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi).2
    omega
  revert e
  rw [hdim]
  intro e he
  let X := cpf Q.cs Q.chi
  let H := (bd X (k : ℤ) (k-1)).ker
  let j : H →ₗ[ℤ] H := (pushC X k (Tmap Q.chi F w)).restrict (by
    intro z hz
    apply LinearMap.mem_ker.mpr
    rw [boundary_pushC, LinearMap.mem_ker.mp hz, map_zero])
  have ht := blockTrace j e (fun z => he z (j z).2)
  calc
    (a : ℚ) - b = (LinearMap.trace ℤ H j : ℚ) := by exact_mod_cast ht.symm
    _ = _ := cycle_trace Q F w k hk j (fun _ => rfl)

end HXP4THIVAux

namespace P4THIVOpen

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the top cycles of `CPF(W)` (its top reduced integral homology) have rank `(h + 1)^n`. -/
def OPEN_RANK : Prop :=
  ∀ (Q : CoxFactor),
    Module.finrank ℤ (LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1))) =
      (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B

/-- for `w * w = 1` and `ε = (-1)^(n - 1 - d)`, every top chain `y` whose boundary satisfies
`∂y = ε g ∂y` has a top chain `v` with `∂v = ∂y` and `v = ε g v`. -/
def OPEN_FILL : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G), w * w = 1 →
    ∀ y : Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)),
      bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1) y =
        (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) •
          P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi) - 1) (Tmap Q.chi F w)
            (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1) y) →
      ∃ v : Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)),
        bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1) v =
          bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1) y ∧
        v = (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) •
          P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) v

end P4THIVOpen

/-- The reduction: Theorem IV follows from the two open statements. -/
theorem P4THIV.unit_of_open (hR : P4THIVOpen.OPEN_RANK) (hF : P4THIVOpen.OPEN_FILL) :
    P4THIV.UNIT_P4THIV := by
  intro Q F w hw
  let _ := Q.instFintype
  let _ := Q.instDecEq
  let _ := Q.instGroup
  let _ := Q.instFinite
  let _ := F16.CPFVtx.linearOrder (B := Q.B)
  let X := F16.cpf Q.cs Q.chi
  let H := (F1.bd X (F1.dim X) (F1.dim X - 1)).ker
  constructor
  · intro z hz
    apply LinearMap.mem_ker.mpr
    rw [HXP4THIVAux.boundary_pushC, LinearMap.mem_ker.mp hz, map_zero]
  · obtain ⟨N, hN⟩ := HXP4THIVAux.exists_multiplicity Q F w
    obtain ⟨a, b, c, e, he⟩ := HXP4THIVAux.cycleBlocks Q F hw (F1.dim X) (F1.dim X - 1)
    have htrace := HXP4THIVAux.cycleBlockDifference Q F w e he
    rw [← hN] at htrace
    let p := Even ((Fintype.card Q.B : ℤ) - 1 - F1.dim (F16.Kfw Q.cs Q.chi F w))
    have hdiff : (a : ℤ) - b = (if p then 1 else -1) * (N : ℤ) := by
      change (a : ℚ) - b = (if p then 1 else -1) * (N : ℚ) at htrace
      split_ifs at htrace ⊢ <;> exact_mod_cast htrace
    let j : H →ₗ[ℤ] H := (P4THIV.pushC X (F1.dim X) (F16.Tmap Q.chi F w)).restrict (by
      intro z hz
      apply LinearMap.mem_ker.mpr
      rw [HXP4THIVAux.boundary_pushC, LinearMap.mem_ker.mp hz, map_zero])
    let R := (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B
    let s : ℤ := if p then 1 else -1
    let d := F1.bd X (F1.dim X) (F1.dim X - 1)
    let g := P4THIV.pushC X (F1.dim X) (F16.Tmap Q.chi F w)
    let g' := P4THIV.pushC X (F1.dim X - 1) (F16.Tmap Q.chi F w)
    have hr : Module.finrank ℤ H = R := hR Q
    have h2 : ∀ y : F1.Chains X (F1.dim X), d y = s • g' (d y) →
        ∃ v, d v = d y ∧ v = s • g v := hF Q F w hw
    have hn := HXP4THIVAux.cycleNormOfFilling d g g' (HXP4THIVAux.boundary_pushC Q F w _ _)
      j (fun _ => rfl) s (HXP4THIVAux.topChainNorm Q F hw) h2
    have hb := HXP4THIVAux.normBound p j e (fun z => he z (j z).2) hdiff hn
    obtain ⟨hc, E, hE⟩ := HXP4THIVAux.selectSign p e hdiff hb
    refine ⟨N, c, hN, ?_, E, fun z hz => hE z _ (he z hz)⟩
    change N + 2 * c = R
    rw [← hr, HXP4THIVAux.blockRank e, hc]

section RankForms

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace P4THIVOpen

theorem openRank_iff_stab : P4THIVOpen.OPEN_RANK ↔
    ∀ Q : F18.CoxFactor,
      (∑ f ∈ F16.gammaC Q.chi, -((-1 : ℤ) ^ f.card) *
        (F18.stabF Q.cs (HXSHTAAux.sheetFace Q (F16.xv Q.chi) 1 f)).index) =
        (-1 : ℤ) ^ (Fintype.card Q.B + 1) *
          (((orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B : ℕ) : ℤ) := by
  constructor
  · intro hR Q
    rw [← HXP4THIVAux.eulerByStabilizers Q, HXP4THIVAux.eulerRank Q, hR Q]
  · intro hS Q
    have eq := (HXP4THIVAux.eulerRank Q).symm.trans ((HXP4THIVAux.eulerByStabilizers Q).trans (hS Q))
    exact_mod_cast (mul_left_cancel₀ (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) eq)

/-- The one try on the rank: -/
theorem openRank_of_DJCHAR (hDJ : ODDSPH.DJCHAR) : OPEN_RANK := by
  intro Q
  classical
  let _ : Nonempty Q.B := Q.irr.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := Q.B)).ne'
  have hdim : dim (cpf Q.cs Q.chi) = (k : ℤ) := by
    have hd := (CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi).2
    omega
  rw [hdim]
  let Hq := LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (k+1)
  obtain ⟨E, _⟩ := HXP4THIVAux.rationalTop Q k hk
  obtain ⟨i, hi, hd, _⟩ := HXP4THIVAux.cycle_lattice Q k
  let Iq := (E.symm.toLinearMap.restrictScalars ℤ).comp i
  have hiq : Function.Injective Iq := E.symm.injective.comp hi
  have hdq (y : Hq) : ∃ (d : ℕ) (x : (bd (cpf Q.cs Q.chi) (k : ℤ) (k-1)).ker),
      0 < d ∧ (d : ℚ) • y = Iq x := by
    obtain ⟨d, x, hd', hx⟩ := hd (E y)
    exact ⟨d, x, hd', by simpa [Iq] using congrArg E.symm hx⟩
  have htr := HXP4THIVAux.trace_from_lattice Iq hiq hdq LinearMap.id (LinearMap.id : Hq →ₗ[ℚ] Hq)
    (fun _ => rfl)
  rw [LinearMap.trace_id] at htr
  have hg : ∀ v : LTJ.Vt Q, ((Equiv.refl (LTJ.Vt Q) v : LTJ.Vt Q) : CPFVtx Q.B) = F16.act Q.cs 1 v := by
    intro v
    unfold F16.act
    rw [map_one]
    rfl
  have hind : LTJ.Induced Q (Equiv.refl _) (fun _ => LinearMap.id) := by
    intro m z z' hz
    rw [HXSPHRQAux.gC_refl_apply] at hz
    simp only [LinearMap.id_apply]
    congr 1
    exact Subtype.ext hz.symm
  have hdj := hDJ Q 1 (Equiv.refl _) hg (fun _ => LinearMap.id) hind
  have key : ∀ m, m = k + 1 →
      LinearMap.trace ℚ (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) m) LinearMap.id =
        LinearMap.trace ℚ Hq LinearMap.id := by
    rintro m rfl
    rfl
  have hfix : RHOP.fixP Q 1 = (Fintype.card Q.B : ℤ) := by
    unfold RHOP.fixP HXRF.grp
    have h1 : (1 : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) - (LinearMap.id : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) =
        (0 : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) := by
      first
        | exact LinearMap.ext fun x => by simp
        | exact sub_self (1 : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
        | exact LinearMap.ext fun x => by rw [LinearMap.sub_apply, LinearMap.id_apply]; exact sub_self x
    rw [map_one, h1, LinearMap.ker_zero, finrank_top, Module.finrank_finsupp_self]
  rw [key _ hk, ← htr, hfix, map_one, map_one, one_mul, zpow_natCast] at hdj
  have hord : Q.chi.order = orderOf (Q.chi.prod true * Q.chi.prod false) := rfl
  rw [hord] at hdj
  exact_mod_cast hdj

end P4THIVOpen

end RankForms

/-- The reduction of Theorem IV to the cited character formula and the open filling statement. -/
theorem P4THIV.unit_of_DJCHAR_fill (hDJ : ODDSPH.DJCHAR) (hF : P4THIVOpen.OPEN_FILL) :
    P4THIV.UNIT_P4THIV :=
  P4THIV.unit_of_open (P4THIVOpen.openRank_of_DJCHAR hDJ) hF

namespace P4THIVLat

open Finset F1 F16 F18 P4THIV

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Inv

variable (Q : CoxFactor) (F : Refl) (w : Q.G)

noncomputable def gT : Equiv.Perm (CPFVtx Q.B) :=
  Equiv.Perm.ofSubtype (Classical.choose (HXLTJAux.exists_g Q F w))

theorem gT_mem {x : CPFVtx Q.B} (hx : x ∈ verts (cpf Q.cs Q.chi)) : gT Q F w x = Tmap Q.chi F w x := by
  unfold gT
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
  exact Classical.choose_spec (HXLTJAux.exists_g Q F w) ⟨x, hx⟩

theorem gT_not_mem {x : CPFVtx Q.B} (hx : x ∉ verts (cpf Q.cs Q.chi)) : gT Q F w x = x := by
  unfold gT
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

theorem T_mem {x : CPFVtx Q.B} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi F w x ∈ verts (cpf Q.cs Q.chi) :=
  Finset.mem_coe.mp ((HXLTJAux.tmap_isSimpAut Q F w).1.mapsTo (Finset.mem_coe.mpr hx))

theorem gT_invol (hw : w * w = 1) : Function.Involutive (gT Q F w) := by
  intro x
  by_cases hx : x ∈ verts (cpf Q.cs Q.chi)
  · rw [gT_mem Q F w hx, gT_mem Q F w (T_mem Q F w hx), HXP4THIVAux.tmap_sq Q F hw hx]
  · rw [gT_not_mem Q F w hx, gT_not_mem Q F w hx]

theorem gT_image {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.map (gT Q F w).toEmbedding = s.image (Tmap Q.chi F w) := by
  rw [Finset.map_eq_image]
  apply Finset.image_congr
  intro x hx
  exact gT_mem Q F w (HXLTJAux.face_sub_verts Q hs (Finset.mem_coe.mp hx))

theorem gT_pres (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) :
    s.map (gT Q F w).toEmbedding ∈ cpf Q.cs Q.chi := by
  rw [gT_image Q F w hs]
  exact ((HXLTJAux.tmap_isSimpAut Q F w).2 s (HXLTJAux.face_sub_verts Q hs)).mp hs

/-- `T = F ∘ w` (`w * w = 1`) as a simplicial involution of `CPF(W)` in the sense of the lattice theorem. -/
noncomputable def invol (hw : w * w = 1) : LLLATL.SimplicialInvolution (cpf Q.cs Q.chi) :=
  ⟨gT Q F w, gT_invol Q F w hw, gT_pres Q F w⟩

end Inv

end P4THIVLat

namespace P4THIVLat

open Finset F1 F16 F18 P4THIV

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Bridge 1: -/
theorem cpfHomologyTop (Q : CoxFactor) :
    ∀ i : ℤ, i ≠ dim (cpf Q.cs Q.chi) → Subsingleton (homology (cpf Q.cs Q.chi) i) :=
  (HXSPHHAux.homology_of_isCM _ (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ (HXCPFSAux.whole Q).1)).1

/-- The dimension of `CPF(W)` is `n - 1`. -/
theorem cpfDim (Q : CoxFactor) : dim (cpf Q.cs Q.chi) = (Fintype.card Q.B : ℤ) - 1 := by
  have := (HXCPFSAux.whole Q).2
  omega

end P4THIVLat

namespace P4THIVLat

open Finset F1 F16 F18 P4THIV

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Bridge 3: `H~_i(K(F, w); ℤ) = 0` for `i ≠ d = dim K(F, w)` and `H~_d(K(F, w); `N(shelling) = N_F(w)` by the reduction's `sphereMultiplicity`). -/
theorem kfwHomology (Q : CoxFactor) (F : Refl) (w : Q.G) :
    (∀ i : ℤ, i ≠ dim (Kfw Q.cs Q.chi F w) → Subsingleton (homology (Kfw Q.cs Q.chi F w) i)) ∧
    ∃ N : ℕ, (N : ℚ) = SG3N.NF Q F w ∧
      Nonempty (homology (Kfw Q.cs Q.chi F w) (dim (Kfw Q.cs Q.chi F w)) ≃ₗ[ℤ] (Fin N → ℤ)) := by
  obtain ⟨h0, hfree, hfin⟩ := SPHH.unitProof_SPHH Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  have hk := SPHK.unitProof_SPHK Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  obtain ⟨m, Fc, hs⟩ := hk.1
  haveI := hfree
  haveI := hfin
  refine ⟨h0, Module.finrank ℤ (homology (Kfw Q.cs Q.chi F w) (dim (Kfw Q.cs Q.chi F w))), ?_, ?_⟩
  · rw [hk.2 m Fc hs]
    exact HXP4THIVAux.sphereMultiplicity Q F w hs
  · exact ⟨(Module.finBasisOfFinrankEq ℤ _ rfl).equivFun⟩

end P4THIVLat

namespace P4THIVLat

open Finset F1 F16 F18 P4THIV

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The lattice theorem's orientation sign is the reduction's `isgn` of the same permutation. -/
theorem orientation_eq_isgn {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (g : LLLATL.SimplicialInvolution X) (s : Finset V) :
    LLLATL.orientation g s = isgn g.perm s := by
  have h1 : LLLATL.orientation g s =
      ∏ p ∈ s ×ˢ s, (if p.1 < p.2 ∧ g.perm p.2 < g.perm p.1 then (-1 : ℤ) else 1) :=
    (Finset.prod_product' (s := s) (t := s)
      (f := fun x y => if x < y ∧ g.perm y < g.perm x then (-1 : ℤ) else 1)).symm
  rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- Bridge 4: the lattice theorem's chain action of the involution `T` is the reduction's `pushC` of `T`. -/
theorem chainAction_eq_pushC (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w * w = 1) (k : ℤ)
    (c : Chains (cpf Q.cs Q.chi) k) :
    LLLATL.chainAction (invol Q F w hw) k c = pushC (cpf Q.cs Q.chi) k (Tmap Q.chi F w) c := by
  obtain ⟨τ, hτ, him, row⟩ := HXP4THIVAux.signedFaceAction Q F hw k
  funext t
  have ht : t.1 ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp t.2).1
  let s := LLLATL.facePerm (invol Q F w hw) k t
  have hs1 : s.1 = t.1.image (Tmap Q.chi F w) := gT_image Q F w ht
  have hst : τ s = t := by
    apply Subtype.ext
    rw [him, hs1, Finset.image_image]
    exact (Finset.image_congr (g := id) (fun x hx =>
      HXP4THIVAux.tmap_sq Q F hw (HXLTJAux.face_sub_verts Q ht hx))).trans Finset.image_id
  change LLLATL.orientation (invol Q F w hw) t.1 * c s = pushC (cpf Q.cs Q.chi) k (Tmap Q.chi F w) c t
  rw [show pushC (cpf Q.cs Q.chi) k (Tmap Q.chi F w) c t = pushC (cpf Q.cs Q.chi) k (Tmap Q.chi F w) c (τ s) by
    rw [hst], row]
  congr 1
  rw [hs1, ← HXP4THIVAux.isgn_image_involution _ _ (fun x hx =>
      HXP4THIVAux.tmap_sq Q F hw (HXLTJAux.face_sub_verts Q ht hx)), orientation_eq_isgn]
  exact HXP4THIVAux.isgn_congr (fun x hx => gT_mem Q F w (HXLTJAux.face_sub_verts Q ht hx))

end P4THIVLat

namespace P4THIVLat

open Finset F1 F16 F18 P4THIV

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Fixed

variable (Q : CoxFactor) (F : Refl) (w : Q.G)

theorem mem_Kfw {A : Finset (AtomOf (CPFVtx Q.B))} :
    A ∈ Kfw Q.cs Q.chi F w ↔
      A ⊆ (atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w)).map (AtomOf.emb _) ∧ A.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
  unfold Kfw orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem val_mem_atoms {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ Kfw Q.cs Q.chi F w) {a : AtomOf (CPFVtx Q.B)}
    (ha : a ∈ A) : a.val ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w) := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (((mem_Kfw Q F w).mp hA).1 ha)
  exact hb

/-- The orbit `{v, T v}` of a vertex of a `T`-stable face is an atom. -/
theorem orbit_mem_atoms (hw : w * w = 1) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi)
    (hT : s.image (Tmap Q.chi F w) = s) {v : CPFVtx Q.B} (hv : v ∈ s) :
    ({v, Tmap Q.chi F w v} : Finset (CPFVtx Q.B)) ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w) := by
  have hTv : Tmap Q.chi F w v ∈ s := by
    rw [← hT]
    exact Finset.mem_image_of_mem _ hv
  have hvv : Tmap Q.chi F w (Tmap Q.chi F w v) = v :=
    HXP4THIVAux.tmap_sq Q F hw (HXLTJAux.face_sub_verts Q hs hv)
  have hsub : ({v, Tmap Q.chi F w v} : Finset (CPFVtx Q.B)) ⊆ s := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hTv
  have hinv : ({v, Tmap Q.chi F w v} : Finset (CPFVtx Q.B)).image (Tmap Q.chi F w) =
      {v, Tmap Q.chi F w v} := by
    rw [Finset.image_insert, Finset.image_singleton, hvv, Finset.pair_comm]
  unfold atoms
  rw [Finset.mem_filter]
  refine ⟨(F16.cpf_isComplex Q.cs Q.chi).2 s hs _ hsub, Finset.insert_nonempty _ _, hinv, ?_⟩
  intro t _ hts htne htinv
  refine Finset.Subset.antisymm hts ?_
  obtain ⟨u, hu⟩ := htne
  have hTu : Tmap Q.chi F w u ∈ t := by
    rw [← htinv]
    exact Finset.mem_image_of_mem _ hu
  have hu' := hts hu
  rw [Finset.mem_insert, Finset.mem_singleton] at hu'
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hu' with hu' | hu' <;> rcases hx with hx | hx <;> subst hx
  · rw [← hu']; exact hu
  · rw [← hu']; exact hTu
  · rw [hu', hvv] at hTu; exact hTu
  · rw [← hu']; exact hu

/-- An atom is the orbit `{v, T v}` of each of its vertices. -/
theorem atom_eq_orbit (hw : w * w = 1) {a : Finset (CPFVtx Q.B)}
    (ha : a ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w)) {v : CPFVtx Q.B} (hv : v ∈ a) :
    a = {v, Tmap Q.chi F w v} := by
  have ha' := ha
  unfold atoms at ha'
  obtain ⟨haX, -, haT, hmin⟩ := Finset.mem_filter.mp ha'
  have ho := orbit_mem_atoms Q F w hw haX haT hv
  unfold atoms at ho
  obtain ⟨hoX, hone, hoT, -⟩ := Finset.mem_filter.mp ho
  have hTv : Tmap Q.chi F w v ∈ a := by
    rw [← haT]
    exact Finset.mem_image_of_mem _ hv
  have hsub : ({v, Tmap Q.chi F w v} : Finset (CPFVtx Q.B)) ⊆ a := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hTv
  exact (hmin _ hoX hsub hone hoT).symm

theorem atom_stable {a : Finset (CPFVtx Q.B)} (ha : a ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w)) :
    a.image (Tmap Q.chi F w) = a := by
  unfold atoms at ha
  exact (Finset.mem_filter.mp ha).2.2.1

theorem atom_nonempty {a : Finset (CPFVtx Q.B)} (ha : a ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w)) :
    a.Nonempty := by
  unfold atoms at ha
  exact (Finset.mem_filter.mp ha).2.1

/-- Two atoms with a common vertex are equal. -/
theorem atom_unique (hw : w * w = 1) {a b : Finset (CPFVtx Q.B)}
    (ha : a ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w)) (hb : b ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w))
    {v : CPFVtx Q.B} (hva : v ∈ a) (hvb : v ∈ b) : a = b :=
  (atom_eq_orbit Q F w hw ha hva).trans (atom_eq_orbit Q F w hw hb hvb).symm

/-- The atoms below a set of vertices, as vertices of `K(F, w)`. -/
noncomputable def below (s : Finset (CPFVtx Q.B)) : Finset (AtomOf (CPFVtx Q.B)) :=
  ((atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w)).filter (fun a => a ⊆ s)).map (AtomOf.emb _)

theorem mem_below {s : Finset (CPFVtx Q.B)} {a : AtomOf (CPFVtx Q.B)} :
    a ∈ below Q F w s ↔ a.val ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w) ∧ a.val ⊆ s := by
  unfold below
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mp hb
  · rintro ⟨h1, h2⟩
    exact Finset.mem_map.mpr ⟨a.val, Finset.mem_filter.mpr ⟨h1, h2⟩, rfl⟩

/-- A `T`-stable face is the union of the atoms below it. -/
theorem union_below (hw : w * w = 1) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi)
    (hT : s.image (Tmap Q.chi F w) = s) : (below Q F w s).biUnion AtomOf.val = s := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hxa⟩
    exact ((mem_below Q F w).mp ha).2 hxa
  · intro hx
    refine ⟨AtomOf.emb _ {x, Tmap Q.chi F w x}, (mem_below Q F w).mpr ⟨orbit_mem_atoms Q F w hw hs hT hx, ?_⟩,
      Finset.mem_insert_self _ _⟩
    intro y hy
    change y ∈ ({x, Tmap Q.chi F w x} : Finset (CPFVtx Q.B)) at hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hx
    · rw [← hT]
      exact Finset.mem_image_of_mem _ hx

/-- A face of `K(F, w)` is the set of atoms below its union. -/
theorem below_union (hw : w * w = 1) {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ Kfw Q.cs Q.chi F w) :
    below Q F w (A.biUnion AtomOf.val) = A := by
  ext a
  rw [mem_below]
  constructor
  · rintro ⟨ha, hsub⟩
    obtain ⟨v, hv⟩ := atom_nonempty Q F w ha
    obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp (hsub hv)
    have he : a.val = b.val := atom_unique Q F w hw ha (val_mem_atoms Q F w hA hb) hv hvb
    have : a = b := by
      cases a
      cases b
      simp only at he
      rw [he]
    rw [this]
    exact hb
  · intro ha
    exact ⟨val_mem_atoms Q F w hA ha, Finset.subset_biUnion_of_mem AtomOf.val ha⟩

theorem below_mono {s t : Finset (CPFVtx Q.B)} (h : s ⊆ t) : below Q F w s ⊆ below Q F w t := by
  intro a ha
  obtain ⟨h1, h2⟩ := (mem_below Q F w).mp ha
  exact (mem_below Q F w).mpr ⟨h1, h2.trans h⟩

theorem union_stable {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ Kfw Q.cs Q.chi F w) :
    (A.biUnion AtomOf.val).image (Tmap Q.chi F w) = A.biUnion AtomOf.val := by
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl (fun a ha => atom_stable Q F w (val_mem_atoms Q F w hA ha))

theorem kfw_isComplex : IsComplex (Kfw Q.cs Q.chi F w) := by
  refine ⟨(mem_Kfw Q F w).mpr ⟨Finset.empty_subset _, ?_⟩, ?_⟩
  · rw [Finset.biUnion_empty]
    exact (F16.cpf_isComplex Q.cs Q.chi).1
  · intro A hA B hBA
    obtain ⟨h1, h2⟩ := (mem_Kfw Q F w).mp hA
    exact (mem_Kfw Q F w).mpr ⟨hBA.trans h1, (F16.cpf_isComplex Q.cs Q.chi).2 _ h2 _
      (Finset.biUnion_subset_biUnion_of_subset_left _ hBA)⟩

/-- The face poset of `K(F, w)` is the poset of nonempty `T`-stable faces of `CPF(W)` (bridge 2). -/
noncomputable def fixedIso (hw : w * w = 1) :
    LLLATL.FacePoset (Kfw Q.cs Q.chi F w) ≃o LLLATL.StableFacePoset (invol Q F w hw) where
  toFun A := ⟨A.1.biUnion AtomOf.val, ((mem_Kfw Q F w).mp A.2.1).2, by
      obtain ⟨a, ha⟩ := A.2.2
      obtain ⟨v, hv⟩ := atom_nonempty Q F w (val_mem_atoms Q F w A.2.1 ha)
      exact ⟨v, Finset.mem_biUnion.mpr ⟨a, ha, hv⟩⟩, by
      change (A.1.biUnion AtomOf.val).map (gT Q F w).toEmbedding = _
      rw [gT_image Q F w ((mem_Kfw Q F w).mp A.2.1).2]
      exact union_stable Q F w A.2.1⟩
  invFun s := ⟨below Q F w s.1, by
      have hT : s.1.image (Tmap Q.chi F w) = s.1 := by
        rw [← gT_image Q F w s.2.1]
        exact s.2.2.2
      refine (mem_Kfw Q F w).mpr ⟨?_, ?_⟩
      · exact Finset.map_subset_map.mpr (Finset.filter_subset _ _)
      · rw [union_below Q F w hw s.2.1 hT]
        exact s.2.1, by
      have hT : s.1.image (Tmap Q.chi F w) = s.1 := by
        rw [← gT_image Q F w s.2.1]
        exact s.2.2.2
      obtain ⟨v, hv⟩ := s.2.2.1
      refine ⟨AtomOf.emb _ {v, Tmap Q.chi F w v}, (mem_below Q F w).mpr ⟨orbit_mem_atoms Q F w hw s.2.1 hT hv, ?_⟩⟩
      intro y hy
      change y ∈ ({v, Tmap Q.chi F w v} : Finset (CPFVtx Q.B)) at hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hv
      · rw [← hT]
        exact Finset.mem_image_of_mem _ hv⟩
  left_inv A := Subtype.ext (below_union Q F w hw A.2.1)
  right_inv s := by
    have hT : s.1.image (Tmap Q.chi F w) = s.1 := by
      rw [← gT_image Q F w s.2.1]
      exact s.2.2.2
    exact Subtype.ext (union_below Q F w hw s.2.1 hT)
  map_rel_iff' := by
    intro A B
    change A.1.biUnion AtomOf.val ⊆ B.1.biUnion AtomOf.val ↔ A.1 ⊆ B.1
    constructor
    · intro h
      rw [← below_union Q F w hw A.2.1, ← below_union Q F w hw B.2.1]
      exact below_mono Q F w h
    · intro h
      exact Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Bridge 2: `K(F, w)` presents the fixed complex of the involution `T` of `CPF(W)`. -/
theorem presents (hw : w * w = 1) :
    LLLATL.PresentsFixedComplex (invol Q F w hw) (Kfw Q.cs Q.chi F w) :=
  ⟨kfw_isComplex Q F w, ⟨fixedIso Q F w hw⟩⟩

/-- `dim K(F, w) ≤ dim CPF(W)`: distinct atoms are disjoint and nonempty. -/
theorem kfw_dim_le (hw : w * w = 1) : dim (Kfw Q.cs Q.chi F w) ≤ dim (cpf Q.cs Q.chi) := by
  have h : (Kfw Q.cs Q.chi F w).sup Finset.card ≤ (cpf Q.cs Q.chi).sup Finset.card := by
    apply Finset.sup_le
    intro A hA
    have hU := ((mem_Kfw Q F w).mp hA).2
    have hdisj : (A : Set (AtomOf (CPFVtx Q.B))).PairwiseDisjoint AtomOf.val := by
      intro a ha b hb hab
      change Disjoint a.val b.val
      rw [Finset.disjoint_left]
      intro v hva hvb
      apply hab
      have he := atom_unique Q F w hw (val_mem_atoms Q F w hA ha) (val_mem_atoms Q F w hA hb) hva hvb
      cases a
      cases b
      simp only at he
      rw [he]
    calc A.card ≤ (A.biUnion AtomOf.val).card :=
          Finset.card_le_card_biUnion hdisj (fun a ha => atom_nonempty Q F w (val_mem_atoms Q F w hA ha))
      _ ≤ (cpf Q.cs Q.chi).sup Finset.card := Finset.le_sup (f := Finset.card) hU
  unfold dim
  omega

theorem dim_ge (X : Finset (Finset (AtomOf (CPFVtx Q.B)))) : -1 ≤ dim X := by
  unfold dim
  omega

end Fixed

end P4THIVLat

namespace P4THIVLat

open Finset F1 F16 F18 P4THIV

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Coordinates: `ℤ^N × (ℤ^c × ℤ^c) ≅ ℤ^N × (ℤ × ℤ)^c`. -/
def tailEquiv (N c : ℕ) :
    ((Fin N → ℤ) × ((Fin c → ℤ) × (Fin c → ℤ))) ≃ₗ[ℤ] ((Fin N → ℤ) × (Fin c → ℤ × ℤ)) where
  toFun p := (p.1, fun j => (p.2.1 j, p.2.2 j))
  invFun q := (q.1, (fun j => (q.2 j).1, fun j => (q.2 j).2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem tailEquiv_apply (N c : ℕ) (p : (Fin N → ℤ) × ((Fin c → ℤ) × (Fin c → ℤ))) :
    tailEquiv N c p = (p.1, fun j => (p.2.1 j, p.2.2 j)) := rfl

/-- The last coordinate step: the sign times the first block, the swap on each pair. -/
theorem final_coords (N c : ℕ) (s : ℤ) (y : (Fin N → ℤ) × ((Fin c → ℤ) × (Fin c → ℤ))) :
    tailEquiv N c ((fun i => s * y.1 i), (y.2.2, y.2.1)) =
      ((fun i => s * (tailEquiv N c y).1 i), fun j => ((tailEquiv N c y).2 j).swap) := by
  obtain ⟨a, u, v⟩ := y
  rfl

theorem act_coords (Q : CoxFactor) (F : Refl) (w : Q.G) (N c : ℕ)
    (y : (Fin N → ℤ) × ((Fin c → ℤ) × (Fin c → ℤ))) :
    (LLLATL.productAction (LLLATL.signedCopies
        (decide (Even (dim (cpf Q.cs Q.chi) - dim (Kfw Q.cs Q.chi F w)))) N) (LLLATL.regularCopies c)).act y =
      (fun i => (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) * y.1 i,
        (y.2.2, y.2.1)) := by
  have hd : Even (dim (cpf Q.cs Q.chi) - dim (Kfw Q.cs Q.chi F w)) ↔
      Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) := by
    rw [cpfDim Q]
  obtain ⟨a, u, v⟩ := y
  by_cases hp : Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w))
  · refine Prod.ext ?_ ?_
    · funext i
      simp [LLLATL.productAction, LLLATL.signedCopies, hd, hp]
    · simp [LLLATL.productAction, LLLATL.regularCopies]
  · refine Prod.ext ?_ ?_
    · funext i
      simp [LLLATL.productAction, LLLATL.signedCopies, hd, hp]
    · simp [LLLATL.productAction, LLLATL.regularCopies]

theorem unit_of_DJCHAR (hDJ : ODDSPH.DJCHAR) : P4THIV.UNIT_P4THIV := by
  intro Q F w hw
  constructor
  · intro z hz
    apply LinearMap.mem_ker.mpr
    rw [HXP4THIVAux.boundary_pushC, LinearMap.mem_ker.mp hz, map_zero]
  · obtain ⟨hK, N, hN, hE⟩ := kfwHomology Q F w
    have hL0 : LLLATL.STMT_LATL.{0, 0} := LULATFU.unitProof_LATFU
    obtain ⟨e1, he1⟩ := hL0 (cpf Q.cs Q.chi) (invol Q F w hw) (Kfw Q.cs Q.chi F w) (dim (cpf Q.cs Q.chi))
      (dim (Kfw Q.cs Q.chi F w)) N (F16.cpf_isComplex Q.cs Q.chi) rfl (presents Q F w hw)
      (dim_ge Q _) (kfw_dim_le Q F w hw) (cpfHomologyTop Q) hK hE
    have hr := P4THIVOpen.openRank_of_DJCHAR hDJ Q
    have h1 := e1.finrank_eq
    have h2 := (HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    refine ⟨N, (Module.finrank ℤ (homology (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) - N) / 2, hN, ?_,
      (HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).symm.trans (e1.trans (tailEquiv _ _)), ?_⟩
    · omega
    · intro z hz
      have key : (HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).symm ⟨_, hz⟩ =
          (LLLATL.homologyAction (invol Q F w hw) (dim (cpf Q.cs Q.chi))).act
            ((HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).symm z) := by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1
        apply Subtype.ext
        exact (chainAction_eq_pushC Q F w hw _ z.1).symm
      have he1' : ∀ x, e1 ((LLLATL.homologyAction (invol Q F w hw) (dim (cpf Q.cs Q.chi))).act x) =
          ((fun i => (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) *
            (e1 x).1 i), ((e1 x).2.2, (e1 x).2.1)) :=
        fun x => (he1 x).trans (act_coords Q F w N _ (e1 x))
      generalize (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) = s at he1' ⊢
      simp only [LinearEquiv.trans_apply]
      refine (congrArg (fun x => tailEquiv _ _ (e1 x)) key).trans ?_
      refine (congrArg (tailEquiv _ _) (he1' _)).trans ?_
      exact final_coords _ _ _ _

end P4THIVLat
