/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Linktwo
public import Library.Steps.Fussfan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LINKC

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1 Classical

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The order of the vertices of the two copies: first the first copy, then the second copy, each in the order of the vertices of `CPF^(m)(W)`. -/
@[instance_reducible]
noncomputable def copOrd (B : Type) : LinearOrder (Cop Bool (FussVtx B)) :=
  LinearOrder.lift' (fun v : Cop Bool (FussVtx B) => toLex (v.cp, v.vx)) (fun a b h => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have h' := Prod.mk.inj (toLex.injective h)
    simp only at h'
    rw [h'.1, h'.2])

attribute [local instance] copOrd

section Fuss

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The turn by `z_L²`, `L = mh + 2`, on the vertices: the inverse of the map `fuR` of the library. -/
noncomputable def RL (χ : Bicolouring cs) (m : ℕ) : FussVtx B → FussVtx B := (fuR χ m)^[m * χ.order + 1]

/-- the rays `r_1(v)` (`cp = false`) and `r_2(v)` (`cp = true`) -/
noncomputable def rr (χ : Bicolouring cs) (m : ℕ) (a : Cop Bool (FussVtx B)) : (B →₀ ℝ) × (B →₀ ℝ) := ray χ m a.cp a.vx

/-- The reflection duality map `Φ^(m)` of the fan `Φ` for the orientation given by the basis `β` of `V ⊗ ℂ`. -/
noncomputable def PhiM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B))))
    (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))) : (Finset (FussVtx B) → ℤ) → Finset (FussVtx B) → ℤ :=
  PhiX (Fintype.card B) β Cop.mk (rr χ m) (cpfL cs χ m) Φ

/-- `B(φ, ψ) = <φ, Φ^(m) ψ>` -/
noncomputable def formM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B))))
    (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (φ ψ : Finset (FussVtx B) → ℤ) : ℤ :=
  ∑ s ∈ topX (cpfL cs χ m) (Fintype.card B), φ s * PhiM cs χ m Φ β ψ s

def FussDuality (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B))))
    (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))) : Prop :=
  LINKG.TwoClass (Fintype.card B) (rr χ m) Φ (AX Cop.mk (cpfL cs χ m) false) (AX Cop.mk (cpfL cs χ m) true) ∧
  ((∀ φ, CycX (cpfL cs χ m) (Fintype.card B) (PhiM cs χ m Φ β φ)) ∧
    (∀ c, CycX (cpfL cs χ m) (Fintype.card B) c → ∃ φ, ∀ s ∈ topX (cpfL cs χ m) (Fintype.card B), c s = PhiM cs χ m Φ β φ s) ∧
    ∀ φ, (∀ s ∈ topX (cpfL cs χ m) (Fintype.card B), PhiM cs χ m Φ β φ s = 0) ↔ CobX (cpfL cs χ m) (Fintype.card B) φ) ∧
  (∀ (u : W) φ, ∀ s ∈ topX (cpfL cs χ m) (Fintype.card B),
    pushX (cpfL cs χ m) (Fintype.card B) (fuAct cs u) (PhiM cs χ m Φ β φ) s = PhiM cs χ m Φ β (pushX (cpfL cs χ m) (Fintype.card B) (fuAct cs u) φ) s) ∧
  (∀ (u : W) φ, ∀ s ∈ topX (cpfL cs χ m) (Fintype.card B),
    pushX (cpfL cs χ m) (Fintype.card B) (fun v => fuAct cs u (S12 χ m false v)) (PhiM cs χ m Φ β φ) s =
      (-1) ^ Fintype.card B * PhiM cs χ m Φ β (pushX (cpfL cs χ m) (Fintype.card B) (fun v => fuAct cs u (S12 χ m true v)) φ) s) ∧
  (∀ φ ψ, formM cs χ m Φ β φ ψ = (-1) ^ Fintype.card B * formM cs χ m Φ β (pushX (cpfL cs χ m) (Fintype.card B) (RL χ m) ψ) φ) ∧
  ∀ u : W, ∃ T1 T2 : ZX (cpfL cs χ m) (Fintype.card B) →ₗ[ℤ] ZX (cpfL cs χ m) (Fintype.card B),
    (∀ z s, (T1 z).1 s = pushX (cpfL cs χ m) (Fintype.card B) (fun v => fuAct cs u (S12 χ m false v)) (ex z.1) s.1) ∧
    (∀ z s, (T2 z).1 s = pushX (cpfL cs χ m) (Fintype.card B) (fun v => fuAct cs u (S12 χ m true v)) (ex z.1) s.1) ∧
    LinearMap.trace ℤ (ZX (cpfL cs χ m) (Fintype.card B)) T1 = (-1) ^ Fintype.card B * LinearMap.trace ℤ (ZX (cpfL cs χ m) (Fintype.card B)) T2

end Fuss

def UNIT_LINKC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (2 ≤ m → ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) ∧
      (∀ v ∈ verts (cpfL cs χ m), ray χ m true v = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false v) ∧
        ray χ m false (RL χ m v) = rotL B (2 * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (ray χ m false v) ∧
        ∀ b, ray χ m b (S12 χ m b v) = cj (ray χ m b v)) ∧
      ∀ Φ, IsFussFan cs χ m Φ → ConjInv χ m Φ → (∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) → ∀ β, FussDuality cs χ m Φ β

section Proof

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem det_rot_pos (θ : ℝ) : 0 < LinearMap.det (rotL B θ) := by
  have h1 : rotL B θ = rotL B (θ / 2) * rotL B (θ / 2) := LinearMap.ext fun z => by
    rw [Module.End.mul_apply, ← rotL_add, add_halves]
  have h2 : rotL B (θ / 2) * rotL B (-(θ / 2)) = 1 := LinearMap.ext fun z => by
    rw [Module.End.mul_apply, ← rotL_add, add_neg_cancel, rotL_apply]; simp
  have h3 : LinearMap.det (rotL B (θ / 2)) ≠ 0 := fun h => by
    have h4 := congrArg LinearMap.det h2
    rw [map_mul, h, zero_mul, map_one] at h4
    exact zero_ne_one h4
  rw [h1, map_mul]
  exact mul_self_pos.2 h3

/-- complex conjugation as a linear map -/
noncomputable def cjL (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem det_cjL : LinearMap.det (cjL B) = (-1) ^ Fintype.card B := by
  unfold cjL
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)), LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_finsupp_self]

theorem det_wL_pos (u : W) : 0 < LinearMap.det (wL cs u) := by
  unfold wL
  rw [LinearMap.det_prodMap]
  have h2 : F16.CoxeterSystem.geometricRepresentation cs u * F16.CoxeterSystem.geometricRepresentation cs u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  refine mul_self_pos.2 fun h => ?_
  have h4 := congrArg LinearMap.det h2
  rw [map_mul, h, zero_mul, map_one] at h4
  exact zero_ne_one h4

theorem inj_of_det {U : Type} [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U] [Module.Free ℝ U] {g : U →ₗ[ℝ] U} (h : LinearMap.det g ≠ 0) : Function.Injective g :=
  ((LinearMap.isUnit_iff_isUnit_det g).2 (isUnit_iff_ne_zero.2 h) |> (Module.End.isUnit_iff g).1).1

theorem cop_mono (b : Bool) : StrictMono (Cop.mk b : FussVtx B → Cop Bool (FussVtx B)) := by
  intro v w h
  change toLex (b, v) < toLex (b, w)
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem twoCopies (hM : IsIrreducible M) (hm : 1 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hF : IsFussFan cs χ m Φ) :
    TwoCopies (Fintype.card B) Cop.mk (rr χ m) (cpfL cs χ m) Φ := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, -, -⟩ := hF
  refine ⟨⟨h1, h2, h3, fun c hc c' hc' => (h4 c hc c' hc').trans (congrArg (F75.coneOf (rr χ m)) (by ext v; simp only [Finset.mem_inter])), h5⟩,
    fun b s => ?_, fun s hs => ?_, cop_mono, fun v w h => ?_, fun a => ⟨a.cp, a.vx, rfl⟩⟩
  · rw [← h6 b s]
    constructor <;> intro h' <;> convert h'
  · have h7 := ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.2.1 s hs false).fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_coe, Module.finrank_prod, Module.finrank_finsupp_self] at h7
    omega
  · exact absurd (congrArg Cop.cp h) (by simp)

theorem mem_vx {X : Finset (Finset (FussVtx B))} (hX : F1.IsComplex X) {v : FussVtx B} (hv : v ∈ X.biUnion id) : v ∈ verts X := by
  refine Finset.mem_filter.2 ⟨hv, ?_⟩
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 hv
  exact hX.2 s hs _ (Finset.singleton_subset_iff.2 h)

/-- the vertex maps of the library are simplicial for the order of this file -/
theorem img_lft {Φ : Finset (Finset (Cop Bool (FussVtx B)))} {γ γ' : Cop Bool (FussVtx B) → Cop Bool (FussVtx B)}
    {inst : DecidableEq (Cop Bool (FussVtx B))} (h : ∀ c ∈ Φ, @Finset.image _ _ inst γ c ∈ Φ) (he : ∀ a, γ' a = γ a) :
    ∀ c ∈ Φ, @Finset.image _ _ (fun a b => @LinearOrder.toDecidableEq _ (copOrd B) a b) γ' c ∈ Φ := by
  intro c hc
  have h1 := h c hc
  convert h1 using 1
  ext a
  simp only [Finset.mem_image, he]

theorem rays (hM : IsIrreducible M) (hm : 1 ≤ m) {v : FussVtx B} (hv : v ∈ verts (cpfL cs χ m)) :
    ray χ m true v = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false v) ∧
      ray χ m false (RL χ m v) = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m true v) ∧
      (∀ b, ray χ m b (S12 χ m b v) = cj (ray χ m b v)) ∧ (∀ b, S12 χ m b v ∈ verts (cpfL cs χ m)) := by
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have hit : ∀ (j : ℕ) {w : FussVtx B}, w ∈ verts (cpfL cs χ m) → (fuR χ m)^[j] w ∈ verts (cpfL cs χ m) := by
    intro j
    induction j with
    | zero => intro w hw; exact hw
    | succ j ih => intro w hw; rw [Function.iterate_succ_apply']; exact (U.1 _ (ih hw)).2.1
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := U.1 v hv
  refine ⟨h4.symm, ?_, fun b => ?_, fun b => ?_⟩
  · have h8 := (U.1 _ (hit (m * χ.order + 1) hv)).2.2.2.2.1
    rw [← Function.iterate_succ_apply' (fuR χ m), (U.2.2.2.1 v hv).1] at h8
    exact h8.symm
  · cases b
    · exact h6.symm
    · exact h7.symm
  · cases b
    · exact hit _ h3
    · exact hit _ h3

theorem ray_inj (hM : IsIrreducible M) (hm : 1 ≤ m) (hX : F1.IsComplex (cpfL cs χ m)) :
    Set.InjOn (rr χ m) (AX Cop.mk (cpfL cs χ m) false ∪ AX Cop.mk (cpfL cs χ m) true : Finset (Cop Bool (FussVtx B))) := by
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have hmem : ∀ a ∈ AX Cop.mk (cpfL cs χ m) false ∪ AX Cop.mk (cpfL cs χ m) true, a.vx ∈ verts (cpfL cs χ m) := fun a ha => by
    rcases Finset.mem_union.1 ha with h | h <;> (obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact mem_vx hX hv)
  rintro ⟨b, v⟩ ha ⟨b', v'⟩ ha' h
  obtain ⟨h1, h2⟩ := (U.2.1 v (hmem _ ha) b).2 v' (hmem _ ha') b' 1 one_pos (by rw [one_smul]; exact h)
  rw [h1, h2]

theorem duality (hM : IsIrreducible M) (hn : 1 ≤ Fintype.card B) (hm : 1 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hF : IsFussFan cs χ m Φ) (hC : ConjInv χ m Φ)
    (hZ : ∀ c ∈ Φ, c.image (zt χ m) ∈ Φ)
    (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))) : FussDuality cs χ m Φ β := by
  have H := twoCopies hM hm hF
  have hX := isComplex H
  have hρ := ray_inj hM hm hX
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have hfin : Module.Finite ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := inferInstance
  have hs2 : ((-1 : ℤ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  have hu : ∀ (u : W), ∀ c ∈ Φ, c.image (lft fun _ => fuAct cs u) ∈ Φ := fun u => img_lft (hF.2.2.1 u) fun _ => rfl
  have hc : ∀ c ∈ Φ, c.image (lft (S12 χ m)) ∈ Φ := img_lft hC fun _ => rfl
  have sgn : ∀ u : W, (SignType.sign (LinearMap.det (wL cs u ∘ₗ cjL B)) : ℤ) = (-1) ^ Fintype.card B := fun u => by
    rw [LinearMap.det_comp, det_cjL, sign_mul, sign_pos (det_wL_pos u), one_mul]
    rcases neg_one_pow_eq_or ℝ (Fintype.card B) with h | h
    · rw [h, sign_one]
      rcases Nat.even_or_odd (Fintype.card B) with h' | h'
      · rw [h'.neg_one_pow]; rfl
      · rw [h'.neg_one_pow] at h; norm_num at h
    · rw [h]
      rcases Nat.even_or_odd (Fintype.card B) with h' | h'
      · rw [h'.neg_one_pow] at h; norm_num at h
      · rw [h'.neg_one_pow]; simp [Left.sign_neg]
  have ginj : ∀ u : W, Function.Injective (wL cs u ∘ₗ cjL B) := fun u => inj_of_det (by
    rw [LinearMap.det_comp, det_cjL]; exact mul_ne_zero (det_wL_pos u).ne' (pow_ne_zero _ (by norm_num)))
  have hrS : ∀ (u : W) (b : Bool), ∀ v ∈ (cpfL cs χ m).biUnion id, rr χ m (Cop.mk b (fuAct cs u (S12 χ m b v))) = (wL cs u ∘ₗ cjL B) (rr χ m (Cop.mk b v)) := fun u b v hv => by
    obtain ⟨-, -, h2, h3⟩ := rays hM hm (mem_vx hX hv)
    refine (((U.1 _ (h3 b)).1 u).2 b).trans ?_
    rw [h2 b]; rfl
  have hcS : ∀ u : W, ∀ c ∈ Φ, c.image (lft fun b v => fuAct cs u (S12 χ m b v)) ∈ Φ := fun u c hc' => by
    have h2 := hu u _ (hc c hc')
    rw [Finset.image_image] at h2
    exact h2
  refine ⟨twoClass (β := β) H, iso hn H, fun u φ s hs => ?_, fun u φ s hs => ?_, fun φ ψ => ?_, fun u => ?_⟩
  · have h1 := equi (β := β) H hρ (wL cs u) (inj_of_det (det_wL_pos u).ne') (lft fun _ => fuAct cs u) (fun _ => fuAct cs u) (fun _ _ => rfl)
      (fun b v hv => ((U.1 v (mem_vx hX hv)).1 u).2 b) (hu u) φ hs
    rw [sign_pos (det_wL_pos u)] at h1
    exact (h1.trans (by rw [SignType.coe_one, one_mul]; rfl)).symm
  · have h1 := equi (β := β) H hρ (wL cs u ∘ₗ cjL B) (ginj u) (lft fun b v => fuAct cs u (S12 χ m b v)) (fun b v => fuAct cs u (S12 χ m b v)) (fun _ _ => rfl) (hrS u) (hcS u) φ hs
    rw [sgn u] at h1
    unfold PhiM
    rw [h1, ← mul_assoc, hs2, one_mul]
  · exact rot_law (β := β) H hρ (rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (det_rot_pos _) (inj_of_det (det_rot_pos _).ne') (zt χ m) (RL χ m) (fun _ => rfl) (fun _ => rfl)
      (fun v hv => (rays hM hm (mem_vx hX hv)).1) (fun v hv => (rays hM hm (mem_vx hX hv)).2.1) hZ φ ψ
  · exact trace_law hn H hρ (wL cs u ∘ₗ cjL B) (ginj u) (lft fun b v => fuAct cs u (S12 χ m b v)) (fun b v => fuAct cs u (S12 χ m b v)) (fun _ _ => rfl) (hrS u) (hcS u) _ (sgn u) hs2 β

end Proof

theorem unitProof_LINKC : UNIT_LINKC := by
  intro B W _ _ M _ _ cs hM hn χ m hm
  refine ⟨fun h2 => ?_, fun v hv => ?_, fun Φ hF hC hZ β => duality hM (by omega) hm hF hC hZ β⟩
  · obtain ⟨Φ, h1, h3, h4, -⟩ := FUSSFAN.unitProof_FUSSFAN.1 B W M cs hM χ m h2
    exact ⟨Φ, h1, h3, img_lft h4 fun _ => rfl⟩
  · obtain ⟨h1, h2, h3, -⟩ := rays hM hm hv
    exact ⟨h1, by rw [h2, h1, ← rotL_add, two_mul], h3⟩

end LINKC
