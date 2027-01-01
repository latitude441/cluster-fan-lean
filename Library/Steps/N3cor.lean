/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.N3mixed
public import Library.Steps.N3last
public import Library.Steps.Flat96
public import Library.Steps.P7chis
public import Library.Steps.Vi97
public import Library.Steps.Fussfan
public import Library.Steps.G1d
public import Library.Steps.Fusslift

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false
set_option autoImplicit false

namespace N3Cor
open F1 F16 FUSS P1OF R3EVEN FUSSRAY N3LAST
open scoped TensorProduct
attribute [local instance] FUSS.FussVtx.linearOrder
section Stm
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The vertices of the full complex `Σ = CPF^(m)(W)`. -/
abbrev Vx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Type := {v : FussVtx B // v ∈ verts (cpfL cs χ m)}

open Classical in
/-- The faces of `Σ_A`: the sets of vertices that are faces of `Σ` with all points in `A`; the empty face is one of them. -/
noncomputable def Face (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (A : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (Vx cs χ m)) :=
  Finset.univ.filter fun F => F.map (Function.Embedding.subtype _) ∈ cpfmOn cs χ m A

/-- The rotation `R` as a permutation of the vertices. -/
def IsRot (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ} (R : Equiv.Perm (Vx cs χ m)) : Prop := ∀ v, (R v).1 = fuR χ m v.1

/-- The action of `W` on the vertices. -/
def IsAct (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ} (T : W →* Equiv.Perm (Vx cs χ m)) : Prop := ∀ w v, (T w v).1 = fuAct cs w v.1

/-- `exp(2πi j/D)` with `D = m h + 2`. -/
noncomputable def mu {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * j / ((m : ℂ) * χ.order + 2))

/-- `dim_ℂ ker(w|_(A_ℂ) - μ)` for a subspace `A` that `w` keeps; `A_ℂ = ℂ ⊗ A`. -/
noncomputable def eigDim (cs : CoxeterSystem M W) (A : Submodule ℝ (B →₀ ℝ)) (w : W)
    (hw : ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs w y ∈ A) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (((F16.CoxeterSystem.geometricRepresentation cs w).restrict hw).baseChange ℂ - μ • LinearMap.id))

/-- **Proposition 23.3** for one system, one `m`, the rotation `R` and the action `T`. -/
def Mixed (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Equiv.Perm (Vx cs χ m)) (T : W →* Equiv.Perm (Vx cs χ m)) : Prop :=
  ∀ (A : Submodule ℝ (B →₀ ℝ)), CXA96.IsFlat cs A → ∀ (w : W) (hw : ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs w y ∈ A) (k : ℤ),
    ∑ F ∈ RT.fixedG (Face cs χ m A) (T w * R ^ k), (-1 : ℤ) ^ RT.oc (T w * R ^ k) F =
      (1 - ((m : ℤ) * χ.order + 2)) ^ eigDim cs A w hw (mu χ m k)

/-- **Corollary 23.2** for one system, one `m`, the rotation `R` and the action `T`. -/
def ModuleIso (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Equiv.Perm (Vx cs χ m)) (T : W →* Equiv.Perm (Vx cs χ m)) : Prop :=
  ∀ (n : ℕ) (φ : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (ρ : W →* Matrix (Fin n) (Fin n) ℝ), Orth ρ →
    (∀ w v, φ (F16.CoxeterSystem.geometricRepresentation cs w v) = (ρ w).mulVec (φ v)) →
  ∀ f : Po n, InvPoly ρ f → f.IsHomogeneous (m * χ.order + 1 + 1) → OnlyZero (grad f) →
  ∀ (H : Subgroup W) (d : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (hE : IsFrame (fixSp ρ H) E), 1 ≤ d →
    (∀ g ∈ Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set W), ∀ (k : ℤ) (F : Finset (Vx cs χ m)),
      F ∈ Face cs χ m ((fixSp ρ H).comap φ.toLinearMap) ↔ F.map (T g * R ^ k).toEmbedding ∈ Face cs χ m ((fixSp ρ H).comap φ.toLinearMap)) ∧
    ∃ S : Representation ℂ (ResGrp ρ (fixSp ρ H) × rootsOfUnity (m * χ.order + 1 + 1) ℂ)
        (ℂ ⊗[ℚ] LCTRO.H (Vx cs χ m) (Face cs χ m ((fixSp ρ H).comap φ.toLinearMap)) d),
      (∀ (g : Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set W)) (k : ℤ) (ζ : rootsOfUnity (m * χ.order + 1 + 1) ℂ), ((ζ : ℂˣ) : ℂ) = mu χ m k →
        ∀ hs, S (QuotientGroup.mk g, ζ) = (VI96.puH (T g * R ^ k) hs d).baseChange ℂ) ∧
      ∃ (h : Orth (flatRep hE)) (hF : InvPoly (flatRep hE) (lsub (cm E) f)) (hh : (lsub (cm E) f).IsHomogeneous (m * χ.order + 1 + 1))
        (e : (ℂ ⊗[ℚ] LCTRO.H (Vx cs χ m) (Face cs χ m ((fixSp ρ H).comap φ.toLinearMap)) d) ≃ₗ[ℂ] (Po d ⧸ jac (lsub (cm E) f))),
        ∀ a x, e (S a x) = JRep h hF hh a (e x)
/-- The complex, `W` and `R` are those of the cited paper (cosets). -/
def RotDef (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (R : Equiv.Perm (Vx cs χ m)) (T : W →* Equiv.Perm (Vx cs χ m)) : Prop :=
  ∃ Φ : Vx cs χ m → ((B →₀ ℝ) × ℕ) × Set W, Function.Injective Φ ∧ Set.range Φ = FUSSLIFT.verts (P1MKB.swapC χ) m ∧
    (∀ v, (Φ v).1 = (v.1.root, v.1.colour)) ∧ (∀ w v, Φ (T w v) = FUSSLIFT.act w (Φ v)) ∧ (∀ v, Φ (R v) = FUSSLIFT.Rhat (P1MKB.swapC χ) m (Φ v)) ∧
    ∀ F : Finset (Vx cs χ m), F ∈ Face cs χ m ⊤ ↔ ∃ f ∈ gammaM (P1MKB.swapC χ) m, ∃ w : W, Φ '' (F : Set (Vx cs χ m)) = FUSSLIFT.vface (P1MKB.swapC χ) f w

end Stm

def UNIT_N3COR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∃ (R : Equiv.Perm (Vx cs χ m)) (T : W →* Equiv.Perm (Vx cs χ m)), IsRot cs χ R ∧ IsAct cs χ T ∧
        R ^ (m * χ.order + 2) = 1 ∧ (∀ w, Commute (T w) R) ∧ RotDef cs χ m R T ∧ Mixed cs χ m R T ∧ ModuleIso cs χ m R T
end N3Cor

/-! Part A: a group of vertex maps on the homology of a finite complex. -/
namespace N3Cor
open scoped TensorProduct
section Gen
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}

theorem H_sub_of_gt' (k : ℕ) (hk : Fintype.card V < k) : Subsingleton (LCTRO.H V X k) := by
  haveI hE : IsEmpty (LCTRO.Fc V X k) := by
    unfold LCTRO.Fc
    exact ⟨fun s => by
      have h1 := Finset.card_le_univ s.1
      have h2 := s.2.2
      omega⟩
  haveI hP : Subsingleton (LCTRO.Fc V X k → ℚ) := ⟨fun a b => funext fun x => isEmptyElim x⟩
  haveI hZ : Subsingleton (LCTRO.Z V X k) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  unfold LCTRO.H
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  exact Subsingleton.elim _ _

/-- The trace on the top homology of a shellable complex. -/
theorem trace_top (hcx : LCTRO.IsCx X) (hS : SHL.Shellable X) {d : ℕ} (hd : F1.dim X + 1 = (d : ℤ)) (g : Equiv.Perm V)
    (hg : ∀ s, s ∈ X ↔ s.map g.toEmbedding ∈ X) :
    LinearMap.trace ℚ _ (VI96.puH g hg d) = (-1 : ℚ) ^ d * ∑ s ∈ RT.fixedG X g, (-1 : ℚ) ^ RT.oc g s := by
  have hvan : ∀ k, k ≠ d → Subsingleton (LCTRO.H V X k) := by
    intro k hk
    apply HXG1DAux.hq_of_hz
    have hcm : F1.IsCM X := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hS
    apply HXG1DAux.homology_ne_dim _ hcm
    intro he; apply hk; omega
  have hT := (LCTRO.unitProof_TRO V X g hcx (fun s hs => (hg s).1 hs)).2 (fun k => VI96.puH g hg k) (by
    intro m z z' hz
    rw [VI96.puH_cls]
    exact congrArg _ (Subtype.ext hz.symm))
  rw [Finset.sum_eq_single d] at hT
  · have h1 := RT.rchi_fixed X g hcx
    rw [h1, pow_succ] at hT
    have hp : ((-1 : ℚ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
    have halg : ∀ P t R : ℚ, P * P = 1 → P * -1 * t = -R → t = P * R := by
      intro P t R h h'
      calc t = (P * P) * t := by rw [h, one_mul]
        _ = -(P * (P * -1 * t)) := by ring
        _ = _ := by rw [h']; ring
    exact halg _ _ _ hp hT
  · intro k _ hk
    have := hvan k hk
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  · intro hn
    have hlt : Fintype.card V < d := by
      simp only [Finset.mem_range] at hn; omega
    have := H_sub_of_gt' (X := X) _ hlt
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]

theorem puH_congr {g g' : Equiv.Perm V} (e : g = g') (h h') (k : ℕ) : VI96.puH (X := X) (X' := X) g h k = VI96.puH g' h' k := by subst e; rfl

/-- A group of vertex maps that keep `X`, on `ℂ ⊗ H k(X; ℚ)`. -/
noncomputable def topRep {G : Type} [Group G] (Θ : G →* Equiv.Perm V) (hΘ : ∀ g, ∀ s, s ∈ X ↔ s.map (Θ g).toEmbedding ∈ X) (k : ℕ) :
    Representation ℂ G (ℂ ⊗[ℚ] LCTRO.H V X k) where
  toFun g := (VI96.puH (Θ g) (hΘ g) k).baseChange ℂ
  map_one' := by
    have h1 : ∀ s, s ∈ X ↔ s.map (1 : Equiv.Perm V).toEmbedding ∈ X := by rw [← map_one Θ]; exact hΘ 1
    rw [puH_congr (map_one Θ) (hΘ 1) h1, VI97.puH_one, LinearMap.baseChange_id]; rfl
  map_mul' g u := by
    have h1 : ∀ s, s ∈ X ↔ s.map (Θ g * Θ u).toEmbedding ∈ X := by rw [← map_mul Θ]; exact hΘ (g * u)
    rw [puH_congr (map_mul Θ g u) (hΘ (g * u)) h1, VI97.puH_mul _ _ (hΘ g) (hΘ u), LinearMap.baseChange_comp]; rfl
end Gen
end N3Cor
/-! Part B: the complex over a flat on the vertex type. -/
namespace N3Cor
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed
attribute [local instance] FUSS.FussVtx.linearOrder
section Cx
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable [DecidableEq B] (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (A : Submodule ℝ (B →₀ ℝ))

theorem act_R (w : W) (v : FussVtx B) : fuR χ m (fuAct cs w v) = fuAct cs w (fuR χ m v) := by
  unfold fuR fuAct
  dsimp only
  split_ifs <;> simp

include hI hm in
theorem Face_image : (Face cs χ m A).image (Finset.map (Function.Embedding.subtype _)) = cpfmOn cs χ m A := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  ext f
  simp only [Finset.mem_image, Face, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hs
  · intro hf
    have hv : ∀ v ∈ f, v ∈ verts (cpfL cs χ m) := fun v hv => FUSSRAY.face_vert Q (χ := χ) rfl hm (Finset.mem_filter.1 hf).1 hv
    refine ⟨f.subtype (fun v => v ∈ verts (cpfL cs χ m)), ?_, ?_⟩
    · rw [Finset.subtype_map_of_mem hv]; exact hf
    · exact Finset.subtype_map_of_mem hv

theorem on_eq (hI : IsIrreducible M) (hm : 1 ≤ m) : cpfmOn cs χ m A =
    (CXA96.Delta cs (P1MKB.swapC χ) m A).image fun s => s.image FUSSFAN.mir := by
  classical
  unfold cpfmOn CXA96.Delta
  rw [FUSSFAN.cpfL_eq cs hI χ hm]
  ext t
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    refine ⟨s, ⟨hs, fun v hv => ?_⟩, rfl⟩
    have := h _ (Finset.mem_image_of_mem _ hv)
    exact (Submodule.neg_mem_iff A).1 this
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact (Submodule.neg_mem_iff A).2 (h u hu)

include hI hm in
theorem Face_shell (hA : CXA96.IsFlat cs A) : SHL.Shellable (Face cs χ m A) ∧ dim (Face cs χ m A) + 1 = (Module.finrank ℝ A : ℤ) := by
  classical
  obtain ⟨h1, h2⟩ := CXA96.shelling_on_flats B W M cs hI (P1MKB.swapC χ) m hm A hA
  let e : FussVtx B ↪ FussVtx B := ⟨FUSSFAN.mir, FUSSFAN.mir_inj⟩
  have h3 : cpfmOn cs χ m A = (CXA96.Delta cs (P1MKB.swapC χ) m A).image (Finset.map e) := by
    rw [on_eq cs χ A hI hm]
    exact Finset.image_congr fun s _ => by rw [Finset.map_eq_image]; rfl
  have h4 := Face_image cs hI χ hm A
  have sup_map : ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X ↪ Y) (K : Finset (Finset X)), (K.image (Finset.map f)).sup Finset.card = K.sup Finset.card := by
    intro X Y _ _ f K
    rw [Finset.sup_image]; congr 1; funext s; simp
  constructor
  · rw [← HXSHCMAux.shellable_map_iff (Function.Embedding.subtype _), h4, h3]
    exact (HXSHCMAux.shellable_map_iff e _).2 h1
  · rw [← h2]
    unfold dim
    have a := sup_map (Function.Embedding.subtype fun v => v ∈ verts (cpfL cs χ m)) (Face cs χ m A)
    have b := sup_map e (CXA96.Delta cs (P1MKB.swapC χ) m A)
    rw [← b, ← h3, ← h4, a]

omit [DecidableEq B] in
theorem mem_Face {F : Finset (Vx cs χ m)} : F ∈ Face cs χ m A ↔ F.map (Function.Embedding.subtype _) ∈ cpfmOn cs χ m A := by
  classical
  simp [Face]

include hI hm in
theorem Face_cx : LCTRO.IsCx (Face cs χ m A) := by
  intro s hs t ht
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  rw [mem_Face] at hs ⊢
  classical
  unfold cpfmOn at hs ⊢
  have h := (Finset.mem_filter.1 hs)
  have hc : IsComplex (cpfL cs χ m) := FUSSRAY.cpf_cx Q (χ := χ) rfl hm
  exact Finset.mem_filter.2 ⟨hc.2 _ h.1 _ (Finset.map_subset_map.2 ht), fun v hv => h.2 v (Finset.map_subset_map.2 ht hv)⟩

/-! The rotation and the group as permutations of the vertices. -/
include hI hm in
theorem exists_perms : ∃ (R : Equiv.Perm (Vx cs χ m)) (T : W →* Equiv.Perm (Vx cs χ m)), (∀ v, (R v).1 = fuR χ m v.1) ∧ (∀ w v, (T w v).1 = fuAct cs w v.1) ∧
    R ^ (m * χ.order + 2) = 1 ∧ ∀ w, Commute (T w) R := by
  classical
  obtain ⟨h1, -, -, h4, -, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hI χ m hm
  have hit : ∀ (n : ℕ) (v : Vx cs χ m), (fun v : Vx cs χ m => (⟨fuR χ m v.1, (h1 v.1 v.2).2.1⟩ : Vx cs χ m))^[n] v = ⟨(fuR χ m)^[n] v.1, by
      induction n with
      | zero => exact v.2
      | succ n ih => rw [Function.iterate_succ_apply']; exact (h1 _ ih).2.1⟩ := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; exact Subtype.ext (Function.iterate_succ_apply' (fuR χ m) n v.1).symm
  let r : Vx cs χ m → Vx cs χ m := fun v => ⟨fuR χ m v.1, (h1 v.1 v.2).2.1⟩
  have hr : ∀ v, r^[m * χ.order + 2] v = v := fun v => by rw [hit]; exact Subtype.ext (h4 v.1 v.2).1
  let R : Equiv.Perm (Vx cs χ m) := ⟨r, r^[m * χ.order + 1], fun v => (Function.iterate_succ_apply r _ v).symm.trans (hr v),
    fun v => (Function.iterate_succ_apply' r _ v).symm.trans (hr v)⟩
  let T : W →* Equiv.Perm (Vx cs χ m) := MonoidHom.toHomPerm
    { toFun := fun w v => ⟨fuAct cs w v.1, ((h1 v.1 v.2).1 w).1⟩
      map_one' := funext fun v => Subtype.ext (by
        change fuAct cs 1 v.1 = v.1
        unfold fuAct; rw [F16.Glue.geometricRepresentation_one_apply])
      map_mul' := fun a b => funext fun v => Subtype.ext (by
        change fuAct cs (a * b) v.1 = fuAct cs a (fuAct cs b v.1)
        unfold fuAct; dsimp only; rw [F16.Glue.geometricRepresentation_mul_apply]) }
  refine ⟨R, T, fun v => rfl, fun w v => rfl, ?_, fun w => ?_⟩
  · ext1 v
    rw [Equiv.Perm.coe_pow]; exact hr v
  · refine Equiv.ext fun v => Subtype.ext ?_
    exact (act_R cs χ w v.1).symm
end Cx
end N3Cor

/-! Part C: the count and the eigenspaces. -/
namespace N3Cor
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed
attribute [local instance] FUSS.FussVtx.linearOrder

theorem iter_nat {X : Type} [Finite X] {g : Equiv.Perm X} {a b : X} (h : g.SameCycle a b) : ∃ n : ℕ, (g : X → X)^[n] a = b := by
  obtain ⟨n, -, h⟩ := h.exists_pow_eq'
  exact ⟨n, by rw [← Equiv.Perm.coe_pow]; exact h⟩

section Cnt
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M)
  (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (A : Submodule ℝ (B →₀ ℝ))

omit [Fintype B] [DecidableEq B] [Finite W] in
open Classical in
theorem oc_orb {X : Type} [Fintype X] (g : Equiv.Perm X) {s : Finset X} (h : s.image g = s) : orbN g s = RT.oc g s := by
  unfold RT.oc
  rw [orbN_inv h (LCTRO.orbit g) (fun v _ => ?_) (fun v _ v' _ he => ?_)]
  · congr!
  · rw [RT.orbit_eq]; exact (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl g v))
  · exact iter_nat ((RT.orbit_eq g v v').1 he)

include hI hm in

theorem count_perm (E : Set W) (hAE : A = flatOf cs E) (w : W) (k : ℕ) (g : Equiv.Perm (Vx cs χ m)) (hg : ∀ v, (g v).1 = rotT χ m (k, w) v.1)
    (hw : ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs w y ∈ A) :
    ∑ s ∈ RT.fixedG (Face cs χ m A) g, (-1 : ℤ) ^ RT.oc g s = (-((m : ℤ) * (χ.order : ℤ) + 1)) ^ (Module.finrank ℝ (eigS χ m A {(k, w)}) / 2) := by
  classical
  have h := unitProof_N3MIXED B W M cs hI χ m hm E w k (by rw [← hAE]; exact hw)
  rw [← hAE] at h
  unfold Count at h
  rw [← h]
  have hinj : Function.Injective (Finset.map (Function.Embedding.subtype fun v => v ∈ verts (cpfL cs χ m))) := Finset.map_injective _
  have him : ∀ s : Finset (Vx cs χ m), (s.map (Function.Embedding.subtype _)).image (rotT χ m (k, w)) = (s.image g).map (Function.Embedding.subtype _) := by
    intro s
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hg v).symm
  refine Finset.sum_bij (fun s _ => s.map (Function.Embedding.subtype _)) ?_ (fun a _ b _ h => hinj h) ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := RT.mem_fixedG.1 hs
    refine Finset.mem_filter.2 ⟨(mem_Face cs χ A).1 h1, ?_⟩
    rw [him]; congr 1; rw [Finset.map_eq_image] at h2; exact h2.symm
  · intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    rw [← Face_image cs hI χ hm A] at h1
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
    refine ⟨s, RT.mem_fixedG.2 ⟨hs, ?_⟩, rfl⟩
    rw [him] at h2
    rw [Finset.map_eq_image]; exact (hinj h2).symm
  · intro s hs
    obtain ⟨-, h2⟩ := RT.mem_fixedG.1 hs
    have h3 : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) g s = s := by rw [Finset.map_eq_image] at h2; convert h2.symm
    rw [← oc_orb g h3]
    have h4 := orbN_img (T := rotT χ m (k, w)) (φ := Subtype.val) h3 (Subtype.val_injective.injOn) fun v _ => (hg v).symm
    rw [← h4]
    congr 2
    rw [Finset.map_eq_image]; ext x; simp
end Cnt

section Eig
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)

theorem eig_matrix {d : ℕ} (A : Submodule ℝ (B →₀ ℝ)) (β : (Fin d → ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hβ : Function.Injective β) (hr : ∀ y, y ∈ A ↔ ∃ u, β u = y)
    (w : W) (N : Matrix (Fin d) (Fin d) ℝ) (hN : ∀ u, F16.CoxeterSystem.geometricRepresentation cs w (β u) = β (N.mulVec u)) (k : ℕ) :
    Module.finrank ℝ (eigS χ m A {(k, w)}) = 2 * N3LAST.kdim N (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))) := by
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) with hθ
  have hμ : Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1; rw [hθ]; push_cast; ring
  rw [hμ]
  unfold N3LAST.kdim
  set K := LinearMap.ker (Matrix.toLin' (N3LAST.cm N - Complex.exp ((θ : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ))) with hK
  let re : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.compLeft Complex.reLm (Fin d)
  let im : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.compLeft Complex.imLm (Fin d)
  let Ψ : (Fin d → ℂ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) := LinearMap.prod (β ∘ₗ re) (β ∘ₗ im)
  have hΨ : Function.Injective Ψ := by
    intro a b h
    have h1 := hβ (Prod.ext_iff.1 h).1
    have h2 := hβ (Prod.ext_iff.1 h).2
    funext i
    exact Complex.ext (congrFun h1 i) (congrFun h2 i)
  have hker : ∀ z : Fin d → ℂ, z ∈ K ↔ N.mulVec (re z) = Real.cos θ • re z - Real.sin θ • im z ∧ N.mulVec (im z) = Real.sin θ • re z + Real.cos θ • im z := by
    intro z
    have hre : ∀ i, ((N3LAST.cm N).mulVec z i).re = N.mulVec (re z) i := fun i => by
      simp [Matrix.mulVec, dotProduct, re, Complex.re_sum]
    have him : ∀ i, ((N3LAST.cm N).mulVec z i).im = N.mulVec (im z) i := fun i => by
      simp [Matrix.mulVec, dotProduct, im, Complex.im_sum]
    rw [hK, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    constructor
    · intro h
      constructor
      · funext i
        rw [← hre, h]
        simp [re, im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      · funext i
        rw [← him, h]
        simp [re, im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
    · rintro ⟨h1, h2⟩
      funext i
      refine Complex.ext ?_ ?_
      · rw [hre, h1]; simp [re, im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      · rw [him, h2]; simp [re, im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  have hmap : (K.restrictScalars ℝ).map Ψ = eigS χ m A {(k, w)} := by
    ext p
    unfold eigS
    rw [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_map]
    have hE : ∀ q : (B →₀ ℝ) × (B →₀ ℝ), (q ∈ ⨅ p ∈ ({(k, w)} : Set (ℕ × W)), LinearMap.ker (wL cs p.2 - rotL B (2 * Real.pi * (p.1 : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)))) ↔
        wL cs w q = rotL B θ q := by
      intro q; simp [Submodule.mem_iInf, sub_eq_zero, hθ]
    rw [hE]
    have hc : ∀ z, wL cs w (Ψ z) = rotL B θ (Ψ z) ↔ z ∈ K := by
      intro z
      rw [hker]
      unfold wL
      rw [LinearMap.prodMap_apply, rotL_apply, Prod.mk.injEq]
      change F16.CoxeterSystem.geometricRepresentation cs w (β (re z)) = Real.cos θ • β (re z) - Real.sin θ • β (im z) ∧
        F16.CoxeterSystem.geometricRepresentation cs w (β (im z)) = Real.sin θ • β (re z) + Real.cos θ • β (im z) ↔ _
      have e1 : Real.cos θ • β (re z) - Real.sin θ • β (im z) = β (Real.cos θ • re z - Real.sin θ • im z) := by rw [map_sub β, map_smul β, map_smul β]
      have e2 : Real.sin θ • β (re z) + Real.cos θ • β (im z) = β (Real.sin θ • re z + Real.cos θ • im z) := by rw [map_add β, map_smul β, map_smul β]
      rw [hN, hN, e1, e2, hβ.eq_iff, hβ.eq_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨(hr _).2 ⟨_, rfl⟩, (hr _).2 ⟨_, rfl⟩⟩, (hc z).2 hz⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨a, ha⟩ := (hr _).1 h1
      obtain ⟨b, hb⟩ := (hr _).1 h2
      have hz : Ψ (fun i => (⟨a i, b i⟩ : ℂ)) = p := Prod.ext ha hb
      exact ⟨_, (hc _).1 (by rw [hz]; exact h3), hz⟩
  rw [← hmap, ← (Submodule.equivMapOfInjective Ψ hΨ (K.restrictScalars ℝ)).finrank_eq, ← Complex.finrank_real_complex]
  exact (Module.finrank_mul_finrank ℝ ℂ K).symm
end Eig
end N3Cor
/-! Part D: the maps keep the faces over a flat; the flats. -/
namespace N3Cor
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed
open scoped TensorProduct
attribute [local instance] FUSS.FussVtx.linearOrder
section Keep
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M)
  (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hI hm in
theorem fa_keep {φ : FussVtx B → FussVtx B} (hφ : ∀ A, FUSSFAN.Fa cs χ m A → FUSSFAN.Fa cs χ m (A.image φ)) {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) :
    f.image φ ∈ cpfL cs χ m := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  obtain ⟨f', h1, h2, h3⟩ := FUSSFAN.pure' Q (χ := χ) rfl hm f hf
  exact (FUSSRAY.cpf_cx Q (χ := χ) rfl hm).2 _ (hφ f' ⟨h1, h3⟩).1 _ (Finset.image_subset_image h2)

include hI hm in
theorem R_keep {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) : f.image (fuR χ m) ∈ cpfL cs χ m := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hI χ hm
  exact fa_keep cs hI χ hm (fun A hA => FUSSFAN.Fa_R cs χ hI hV hm hA) hf

include hI hm in
theorem W_keep (w : W) {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) : f.image (fuAct cs w) ∈ cpfL cs χ m := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hI χ hm
  exact fa_keep cs hI χ hm (fun A hA => FUSSFAN.Fa_W cs χ hV hm hA w) hf

theorem pt_R (v : FussVtx B) : (fuR χ m v).pt = v.pt ∨ (fuR χ m v).pt = -v.pt := by
  unfold fuR; split_ifs <;> simp

/-- a permutation of the vertices that sends faces over `A` to faces over `A` -/
def Kp (A : Submodule ℝ (B →₀ ℝ)) (g : Equiv.Perm (Vx cs χ m)) : Prop := ∀ s, s ∈ Face cs χ m A → s.map g.toEmbedding ∈ Face cs χ m A

theorem Kp.one (A : Submodule ℝ (B →₀ ℝ)) : Kp cs χ (m := m) A 1 := fun s hs => by
  have : s.map (1 : Equiv.Perm (Vx cs χ m)).toEmbedding = s := by ext x; rw [Finset.mem_map_equiv]; rfl
  rwa [this]

theorem Kp.mul {A : Submodule ℝ (B →₀ ℝ)} {g h : Equiv.Perm (Vx cs χ m)} (hg : Kp cs χ A g) (hh : Kp cs χ A h) : Kp cs χ A (g * h) := fun s hs => by
  have : s.map (g * h).toEmbedding = (s.map h.toEmbedding).map g.toEmbedding := by rw [Finset.map_map]; rfl
  rw [this]; exact hg _ (hh _ hs)

theorem Kp.pow {A : Submodule ℝ (B →₀ ℝ)} {g : Equiv.Perm (Vx cs χ m)} (hg : Kp cs χ A g) (n : ℕ) : Kp cs χ A (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Kp.one cs χ A
  | succ n ih => rw [pow_succ]; exact Kp.mul cs χ ih hg

theorem Kp.iff {A : Submodule ℝ (B →₀ ℝ)} {g : Equiv.Perm (Vx cs χ m)} (hg : Kp cs χ A g) (s : Finset (Vx cs χ m)) :
    s ∈ Face cs χ m A ↔ s.map g.toEmbedding ∈ Face cs χ m A := by
  refine ⟨hg s, fun h => ?_⟩
  have h1 := Kp.pow cs χ hg (orderOf g - 1) _ h
  have h2 : (s.map g.toEmbedding).map (g ^ (orderOf g - 1)).toEmbedding = s := by
    have h3 : g ^ (orderOf g - 1) * g = 1 := by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    rw [Finset.map_map]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      have : (g ^ (orderOf g - 1) * g) y = y := by rw [h3]; rfl
      change (g ^ (orderOf g - 1) * g) y ∈ s
      rwa [this]
    · intro hx
      refine Finset.mem_map.2 ⟨x, hx, ?_⟩
      change (g ^ (orderOf g - 1) * g) x = x
      rw [h3]; rfl
  rwa [h2] at h1

theorem Kp.of_map {A : Submodule ℝ (B →₀ ℝ)} {g : Equiv.Perm (Vx cs χ m)} (φ : FussVtx B → FussVtx B) (hg : ∀ v, (g v).1 = φ v.1)
    (h1 : ∀ f ∈ cpfL cs χ m, f.image φ ∈ cpfL cs χ m) (h2 : ∀ v : FussVtx B, v.pt ∈ A → (φ v).pt ∈ A) : Kp cs χ A g := by
  classical
  intro s hs
  rw [mem_Face] at hs ⊢
  unfold cpfmOn at hs ⊢
  have e : (s.map g.toEmbedding).map (Function.Embedding.subtype _) = (s.map (Function.Embedding.subtype _)).image φ := by
    rw [Finset.map_map]
    ext x
    simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, (hg v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, hg v⟩
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hs
  rw [e]
  refine Finset.mem_filter.2 ⟨by convert h1 _ h3, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  exact h2 u (h4 u hu)

variable {R : Equiv.Perm (Vx cs χ m)} {T : W →* Equiv.Perm (Vx cs χ m)} (hR : IsRot cs χ R) (hT : IsAct cs χ T)

include hI hm hR in
theorem Kp_R (A : Submodule ℝ (B →₀ ℝ)) : Kp cs χ A R :=
  Kp.of_map cs χ _ hR (fun f hf => by convert R_keep cs hI χ hm hf) fun v hv => by
    rcases pt_R cs χ (m := m) v with h | h <;> rw [h]
    · exact hv
    · exact A.neg_mem hv

include hI hm hT in
theorem Kp_T {A : Submodule ℝ (B →₀ ℝ)} {w : W} (hw : ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs w y ∈ A) : Kp cs χ A (T w) :=
  Kp.of_map cs χ _ (hT w) (fun f hf => by convert W_keep cs hI χ hm w hf) fun v hv => hw _ hv

include hI hm hR in
theorem R_pow : R ^ (m * χ.order + 2) = 1 := by
  obtain ⟨R', -, h1, -, h2, -⟩ := exists_perms cs hI χ hm
  have : R = R' := Equiv.ext fun v => Subtype.ext ((hR v).trans (h1 v).symm)
  rw [this]; exact h2

include hR hT in
theorem TR_comm (w : W) : Commute (T w) R := by
  refine Equiv.ext fun v => Subtype.ext ?_
  change (T w (R v)).1 = (R (T w v)).1
  rw [hT, hR, hR, hT, act_R]

include hR in
theorem R_it (k : ℕ) (v : Vx cs χ m) : ((R ^ k) v).1 = (fuR χ m)^[k] v.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hR, ih, Function.iterate_succ_apply']

include hR hT in
theorem TR_val (w : W) (k : ℕ) (v : Vx cs χ m) : ((T w * R ^ k) v).1 = rotT χ m (k, w) v.1 := by
  rw [((TR_comm cs χ hR hT w).pow_right k).eq, Equiv.Perm.mul_apply, R_it cs χ hR, hT]; rfl

include χ hI in
theorem flat_of_set (E : Set W) : CXA96.IsFlat cs (flatOf cs E) := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hI
  obtain ⟨v, P, h⟩ := HXFLAT.set_flat Q (Set.toFinite E).toFinset
  refine ⟨P.image fun i => v * cs.simple i * v⁻¹, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨v, i, rfl⟩
  · ext z
    have h1 : z ∈ flatOf cs E ↔ ∀ t ∈ (Set.toFinite E).toFinset, F16.CoxeterSystem.geometricRepresentation cs t z = z := by
      unfold flatOf
      simp [Submodule.mem_iInf, sub_eq_zero]
    rw [h1]
    refine (h z).trans ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun i _ => ?_
    have h2 := F16.Glue.geometricRepresentation_simple_apply cs i (F16.CoxeterSystem.geometricRepresentation cs v⁻¹ z)
    have h3 : F16.CoxeterSystem.geometricRepresentation cs (v * cs.simple i * v⁻¹) z = z ↔
        F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (F16.CoxeterSystem.geometricRepresentation cs v⁻¹ z) = F16.CoxeterSystem.geometricRepresentation cs v⁻¹ z := by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
      constructor
      · intro h; have := congrArg (F16.CoxeterSystem.geometricRepresentation cs v⁻¹) h
        rwa [F16.Glue.geometricRepresentation_inv_apply_apply] at this
      · intro h; rw [h, F16.Glue.geometricRepresentation_apply_inv_apply]
    rw [h3, h2]
    change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs v⁻¹ z) = 0 ↔ _
    constructor
    · intro h; rw [h]; simp
    · intro h
      have h4 := sub_eq_self.1 h
      rcases smul_eq_zero.1 h4 with h5 | h5
      · linarith
      · exact absurd h5 (by intro e; have := DFunLike.congr_fun e i; simp [simpleRoot] at this)

theorem set_of_flat {A : Submodule ℝ (B →₀ ℝ)} (hA : CXA96.IsFlat cs A) : ∃ E : Set W, A = flatOf cs E := by
  obtain ⟨P, -, rfl⟩ := hA
  exact ⟨P, by unfold flatOf; rfl⟩
end Keep
end N3Cor

namespace N3Cor
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed
open scoped TensorProduct
attribute [local instance] FUSS.FussVtx.linearOrder
section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M)
  (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {R : Equiv.Perm (Vx cs χ m)} {T : W →* Equiv.Perm (Vx cs χ m)} (hR : IsRot cs χ R) (hT : IsAct cs χ T)

omit [DecidableEq B] in
theorem mu_ne : ((m : ℂ) * χ.order + 2) ≠ 0 := by
  have : ((m * χ.order + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at this; exact this

omit [DecidableEq B] in
theorem mu_add (i j : ℤ) : mu χ m (i + j) = mu χ m i * mu χ m j := by
  unfold mu; rw [← Complex.exp_add]; congr 1; push_cast; ring

omit [DecidableEq B] in
theorem mu_D (i : ℤ) : mu χ m (((m * χ.order + 2 : ℕ) : ℤ) * i) = 1 := by
  unfold mu; rw [Complex.exp_eq_one_iff]
  refine ⟨i, ?_⟩
  have := mu_ne cs χ (m := m)
  push_cast; field_simp

include hI hm hR in
/-- each integer exponent is one of the exponents `0, ..., D - 1` -/
theorem red (j : ℤ) : ∃ k : ℕ, R ^ j = R ^ k ∧ mu χ m j = mu χ m (k : ℤ) := by
  set D : ℤ := ((m * χ.order + 2 : ℕ) : ℤ) with hD
  have h0 : D ≠ 0 := by rw [hD]; exact_mod_cast (show m * χ.order + 2 ≠ 0 by omega)
  have h1 := Int.emod_nonneg j h0
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h1
  have h2 : j = (k : ℤ) + D * (j / D) := by rw [← hk]; exact (Int.emod_add_mul_ediv j D).symm
  refine ⟨k, ?_, ?_⟩
  · conv_lhs => rw [h2]
    have e : R ^ D = 1 := by rw [hD, zpow_natCast]; exact R_pow cs hI χ hm hR
    rw [zpow_add, zpow_mul, e, one_zpow, mul_one, zpow_natCast]
  · conv_lhs => rw [h2]
    rw [mu_add, hD, mu_D, mul_one]

include hI hm hR hT in
/-- the count, with the matrix of `w` in real coordinates of `A` -/
theorem count_mat {A : Submodule ℝ (B →₀ ℝ)} (hA : CXA96.IsFlat cs A) (w : W) (hw : ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs w y ∈ A) (j : ℤ)
    {d : ℕ} (β : (Fin d → ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hβ : Function.Injective β) (hr : ∀ y, y ∈ A ↔ ∃ u, β u = y)
    (N : Matrix (Fin d) (Fin d) ℝ) (hN : ∀ u, F16.CoxeterSystem.geometricRepresentation cs w (β u) = β (N.mulVec u)) :
    ∑ F ∈ RT.fixedG (Face cs χ m A) (T w * R ^ j), (-1 : ℤ) ^ RT.oc (T w * R ^ j) F = (1 - ((m : ℤ) * χ.order + 2)) ^ N3LAST.kdim N (mu χ m j) := by
  obtain ⟨k, h1, h2⟩ := red cs hI χ hm hR j
  obtain ⟨E, hE⟩ := set_of_flat cs hA
  rw [h1, h2, count_perm cs hI χ hm A E hE w k (T w * R ^ k) (TR_val cs χ hR hT w k) hw, eig_matrix χ m A β hβ hr w N hN k, Nat.mul_div_cancel_left _ (by norm_num)]
  congr 1
theorem eigDim_eq {A : Submodule ℝ (B →₀ ℝ)} {d : ℕ} (b : Module.Basis (Fin d) ℝ A) (w : W) (hw : ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs w y ∈ A) (μ : ℂ) :
    N3LAST.kdim (LinearMap.toMatrix b b ((F16.CoxeterSystem.geometricRepresentation cs w).restrict hw)) μ = eigDim cs A w hw μ := by
  unfold N3LAST.kdim eigDim
  set f := (F16.CoxeterSystem.geometricRepresentation cs w).restrict hw
  let bC := Algebra.TensorProduct.basis ℂ b
  have h1 : N3LAST.cm (LinearMap.toMatrix b b f) = LinearMap.toMatrix bC bC (f.baseChange ℂ) := (LinearMap.toMatrix_baseChange ℂ f b b).symm
  have h2 : Matrix.toLin' (N3LAST.cm (LinearMap.toMatrix b b f) - μ • (1 : Matrix _ _ ℂ)) = bC.equivFun.conj (f.baseChange ℂ - μ • LinearMap.id) := by
    rw [h1]
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.conj_apply_apply, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, LinearEquiv.apply_symm_apply]
    congr 1
    have := LinearMap.toMatrix_mulVec_repr bC bC (f.baseChange ℂ) (bC.equivFun.symm x)
    have e : ⇑(bC.repr (bC.equivFun.symm x)) = x := bC.equivFun.apply_symm_apply x
    rw [e] at this
    rw [this]; rfl
  rw [h2]
  have h3 : LinearMap.ker (bC.equivFun.conj (f.baseChange ℂ - μ • LinearMap.id)) = (LinearMap.ker (f.baseChange ℂ - μ • LinearMap.id)).map bC.equivFun.toLinearMap := by
    ext x
    rw [LinearMap.mem_ker, LinearEquiv.conj_apply_apply, LinearEquiv.map_eq_zero_iff, Submodule.mem_map]
    constructor
    · intro h; exact ⟨_, h, bC.equivFun.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; exact hy
  rw [h3]
  exact LinearEquiv.finrank_map_eq bC.equivFun _

include hI hm hR hT in
theorem mixed : Mixed cs χ m R T := by
  intro A hA w hw k
  obtain ⟨d, b⟩ : ∃ d, Nonempty (Module.Basis (Fin d) ℝ A) := by
    haveI : Module.Free ℝ A := Module.Free.of_divisionRing ℝ A
    exact ⟨_, ⟨Module.finBasis ℝ A⟩⟩
  obtain ⟨b⟩ := b
  set f := (F16.CoxeterSystem.geometricRepresentation cs w).restrict hw
  let β : (Fin d → ℝ) →ₗ[ℝ] (B →₀ ℝ) := A.subtype ∘ₗ b.equivFun.symm.toLinearMap
  rw [← eigDim_eq cs b w hw]
  refine count_mat cs hI χ hm hR hT hA w hw k β (A.injective_subtype.comp b.equivFun.symm.injective) (fun y => ?_) _ (fun u => ?_)
  · constructor
    · intro hy; exact ⟨b.equivFun ⟨y, hy⟩, by change ((b.equivFun.symm (b.equivFun ⟨y, hy⟩) : A) : B →₀ ℝ) = y; rw [LinearEquiv.symm_apply_apply]⟩
    · rintro ⟨u, rfl⟩; exact (b.equivFun.symm u).2
  · change ((f (b.equivFun.symm u) : A) : B →₀ ℝ) = ((b.equivFun.symm (Matrix.mulVec (LinearMap.toMatrix b b f) u) : A) : B →₀ ℝ)
    congr 1
    rw [LinearEquiv.eq_symm_apply]
    have := LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm u)
    have e : ⇑(b.repr (b.equivFun.symm u)) = u := b.equivFun.apply_symm_apply u
    rw [e] at this
    rw [this]; rfl
end Main
end N3Cor
namespace N3Cor
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed
open scoped TensorProduct
attribute [local instance] FUSS.FussVtx.linearOrder

/-- the trace after the extension of scalars -/
theorem trace_bc {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)} (hcx : LCTRO.IsCx X) (hS : SHL.Shellable X) {d : ℕ}
    (hd : F1.dim X + 1 = (d : ℤ)) (g : Equiv.Perm V) (hg : ∀ s, s ∈ X ↔ s.map g.toEmbedding ∈ X) (z : ℤ)
    (hz : ∑ s ∈ RT.fixedG X g, (-1 : ℤ) ^ RT.oc g s = z) :
    LinearMap.trace ℂ _ ((VI96.puH g hg d).baseChange ℂ) = (-1) ^ d * (z : ℂ) := by
  rw [LinearMap.trace_baseChange, trace_top hcx hS hd g hg, ← hz]
  push_cast
  simp

section Iso
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M)
  (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {R : Equiv.Perm (Vx cs χ m)} {T : W →* Equiv.Perm (Vx cs χ m)} (hR : IsRot cs χ R) (hT : IsAct cs χ T)

/-- `exp(2πi/D)` as a root of unity -/
theorem exists_zeta : ∃ ζ : rootsOfUnity (m * χ.order + 1 + 1) ℂ, ∀ j : ℤ, (((ζ ^ j : rootsOfUnity (m * χ.order + 1 + 1) ℂ) : ℂˣ) : ℂ) = mu χ m j := by
  have h0 : mu χ m 0 = 1 := by unfold mu; simp
  let u : ℂˣ := ⟨mu χ m 1, mu χ m (-1), by rw [← mu_add]; exact h0, by rw [← mu_add]; exact h0⟩
  have hu : ∀ j : ℤ, ((u ^ j : ℂˣ) : ℂ) = mu χ m j := by
    intro j
    rw [Units.val_zpow_eq_zpow_val]
    change mu χ m 1 ^ j = _
    unfold mu
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; ring
  refine ⟨⟨u, ?_⟩, fun j => ?_⟩
  · rw [mem_rootsOfUnity]
    ext
    have := hu ((m * χ.order + 1 + 1 : ℕ) : ℤ)
    rw [zpow_natCast] at this
    rw [this]
    have h := mu_D cs χ (m := m) 1
    rw [mul_one] at h
    exact h
  · refine Eq.trans ?_ (hu j)
    exact congrArg Units.val (Subgroup.coe_zpow _ _ j)

include hI hm hR hT in
theorem moduleIso : ModuleIso cs χ m R T := by
  classical
  intro n φ ρ hO hφ f hf hh h0 H d E hE hd
  set A := (N3LAST.fixSp ρ H).comap φ.toLinearMap with hAdef
  have hAE : A = flatOf cs (H : Set W) := by
    ext v
    rw [hAdef, Submodule.mem_comap]
    unfold flatOf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    refine forall₂_congr fun g _ => ?_
    change (ρ g).mulVec (φ v) = φ v ↔ _
    rw [← hφ]
    exact φ.injective.eq_iff
  have hA : CXA96.IsFlat cs A := by rw [hAE]; exact flat_of_set cs hI χ _
  let β : (Fin d → ℝ) →ₗ[ℝ] (B →₀ ℝ) := φ.symm.toLinearMap ∘ₗ Matrix.toLin' E
  have hβ : Function.Injective β := by
    refine φ.symm.injective.comp fun a b h => ?_
    have h1 : E.mulVec a = E.mulVec b := h
    have h2 := congrArg E.transpose.mulVec h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE.1, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  have hr : ∀ y, y ∈ A ↔ ∃ u, β u = y := by
    intro y
    rw [hAdef, Submodule.mem_comap]
    refine (hE.2 _).trans (exists_congr fun u => ?_)
    change E.mulVec u = φ y ↔ φ.symm (E.mulVec u) = y
    rw [LinearEquiv.symm_apply_eq]
  have hrank : Module.finrank ℝ A = d := by
    have h1 : LinearMap.range β = A := by ext y; rw [hr]; rfl
    rw [← h1, LinearMap.finrank_range_of_inj hβ]; simp
  obtain ⟨hS, hdim⟩ := Face_shell cs hI χ hm A hA
  rw [hrank] at hdim
  have hcx := Face_cx cs hI χ hm A
  have hN : ∀ (g : Subgroup.normalizer (N3LAST.ptStab ρ (N3LAST.fixSp ρ H) : Set W)) (u : Fin d → ℝ),
      F16.CoxeterSystem.geometricRepresentation cs g (β u) = β ((N3LAST.flatRep hE (QuotientGroup.mk g)).mulVec u) := by
    intro g u
    change F16.CoxeterSystem.geometricRepresentation cs (g : W) (φ.symm (E.mulVec u)) = φ.symm (E.mulVec _)
    rw [LinearEquiv.eq_symm_apply, hφ, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, N3LAST.flatRep_frame]
  have hw : ∀ (g : Subgroup.normalizer (N3LAST.ptStab ρ (N3LAST.fixSp ρ H) : Set W)), ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs (g : W) y ∈ A := by
    intro g y hy
    obtain ⟨u, rfl⟩ := (hr y).1 hy
    rw [hN]; exact (hr _).2 ⟨_, rfl⟩
  have hK : ∀ (g : Subgroup.normalizer (N3LAST.ptStab ρ (N3LAST.fixSp ρ H) : Set W)) (k : ℤ), Kp cs χ A (T g * R ^ k) := by
    intro g k
    obtain ⟨j, h1, -⟩ := red cs hI χ hm hR k
    rw [h1]
    exact Kp.mul cs χ (Kp_T cs hI χ hm hT (hw g)) (Kp.pow cs χ (Kp_R cs hI χ hm hR A) j)
  refine ⟨fun g hg k F => Kp.iff cs χ (hK ⟨g, hg⟩ k) F, ?_⟩
  obtain ⟨ζ, hζ⟩ := exists_zeta cs χ (m := m)
  -- the group: the normalizer and the cyclic group of the pair (rotation, root of unity)
  let C : Subgroup (Equiv.Perm (Vx cs χ m) × rootsOfUnity (m * χ.order + 1 + 1) ℂ) := Subgroup.zpowers (R, ζ)
  let N := Subgroup.normalizer (N3LAST.ptStab ρ (N3LAST.fixSp ρ H) : Set W)
  let p1 : C →* Equiv.Perm (Vx cs χ m) := (MonoidHom.fst _ _).comp C.subtype
  let p2 : C →* rootsOfUnity (m * χ.order + 1 + 1) ℂ := (MonoidHom.snd _ _).comp C.subtype
  have hC : ∀ c : C, ∃ k : ℤ, p1 c = R ^ k ∧ p2 c = ζ ^ k := by
    rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hc
    exact ⟨k, by change c.1 = _; rw [← hk]; rfl, by change c.2 = _; rw [← hk]; rfl⟩
  let Θ : N × C →* Equiv.Perm (Vx cs χ m) := MonoidHom.noncommCoprod (T.comp N.subtype) p1 (fun g c => by
    obtain ⟨k, hk, -⟩ := hC c
    rw [hk]; exact (TR_comm cs χ hR hT g).zpow_right k)
  have hΘ : ∀ a : N × C, ∃ k : ℤ, Θ a = T a.1 * R ^ k ∧ p2 a.2 = ζ ^ k := fun a => by
    obtain ⟨k, h1, h2⟩ := hC a.2
    exact ⟨k, by change T a.1 * p1 a.2 = _; rw [h1], h2⟩
  have hk : ∀ a : N × C, ∀ s, s ∈ Face cs χ m A ↔ s.map (Θ a).toEmbedding ∈ Face cs χ m A := fun a => by
    obtain ⟨k, h1, -⟩ := hΘ a
    rw [h1]; exact Kp.iff cs χ (hK a.1 k)
  let S1 := topRep Θ hk d
  have o1 := N3LAST.flatRep_orth hO hE
  have o2 := N3LAST.flat_inv hf hE
  have o3 := N3LAST.lsub_homog (N3LAST.cm E) hh
  have o4 := N3LAST.onlyZero_restr hO hf h0 hE
  have ht : 1 ≤ m * χ.order + 1 := by omega
  let q : N × C →* N3LAST.ResGrp ρ (N3LAST.fixSp ρ H) × rootsOfUnity (m * χ.order + 1 + 1) ℂ :=
    MonoidHom.prodMap (QuotientGroup.mk' _) p2
  let S2 : Representation ℂ (N × C) _ := (N3LAST.JRep o1 o2 o3).comp q
  have hch := N3LAST.character (ρ := N3LAST.flatRep hE) ht o4
  have hfin : FiniteDimensional ℂ (N3LAST.Po d ⧸ N3LAST.jac (N3LAST.lsub (N3LAST.cm E) f)) := (hch o1 o2 o3).1
  have htr : ∀ a, LinearMap.trace ℂ _ (S1 a) = LinearMap.trace ℂ _ (S2 a) := by
    intro a
    obtain ⟨k, h1, h2⟩ := hΘ a
    have h3 := count_mat cs hI χ hm hR hT hA (a.1 : W) (hw a.1) k β hβ hr _ (hN a.1)
    rw [← h1] at h3
    have h4 := (hch o1 o2 o3).2 (QuotientGroup.mk a.1) (p2 a.2)
    change LinearMap.trace ℂ _ ((VI96.puH (Θ a) (hk a) d).baseChange ℂ) = LinearMap.trace ℂ _ (N3LAST.JRep o1 o2 o3 (QuotientGroup.mk a.1, p2 a.2))
    rw [h4, trace_bc hcx hS hdim (Θ a) (hk a) _ h3, h2, hζ]
    push_cast; ring
  obtain ⟨e, he⟩ := P7V.unitProof_P7CHIS (N × C) _ _ S1 S2 htr
  let S : Representation ℂ (N3LAST.ResGrp ρ (N3LAST.fixSp ρ H) × rootsOfUnity (m * χ.order + 1 + 1) ℂ) (ℂ ⊗[ℚ] LCTRO.H (Vx cs χ m) (Face cs χ m A) d) :=
    { toFun := fun a => e.symm.conj (N3LAST.JRep o1 o2 o3 a)
      map_one' := by rw [map_one]; exact LinearMap.ext fun x => e.symm_apply_apply x
      map_mul' := fun a b => by
        rw [map_mul]; refine LinearMap.ext fun x => ?_
        change e.symm _ = e.symm (N3LAST.JRep o1 o2 o3 a (e (e.symm _)))
        rw [LinearEquiv.apply_symm_apply]; rfl }
  refine ⟨S, fun g k ζ' hζ' hs => ?_, o1, o2, o3, e, fun a x => e.apply_symm_apply _⟩
  have h1 : ζ' = ζ ^ k := by
    apply Subtype.ext; apply Units.ext
    rw [hζ']; exact (hζ k).symm
  let c : C := ⟨(R, ζ) ^ k, Subgroup.zpow_mem_zpowers _ k⟩
  have h2 : Θ (g, c) = T g * R ^ k := rfl
  have h3 : p2 c = ζ ^ k := rfl
  refine LinearMap.ext fun x => ?_
  change e.symm (N3LAST.JRep o1 o2 o3 (QuotientGroup.mk g, ζ') (e x)) = _
  rw [LinearEquiv.symm_apply_eq, h1]
  have h4 := he (g, c) x
  change e ((VI96.puH (Θ (g, c)) (hk (g, c)) d).baseChange ℂ x) = N3LAST.JRep o1 o2 o3 (QuotientGroup.mk g, p2 c) (e x) at h4
  rw [h3] at h4
  rw [← h4]
  congr 3
end Iso

end N3Cor

namespace N3Cor
open F1 F16 FUSS P1OF R3EVEN
attribute [local instance] FUSS.FussVtx.linearOrder

section RD
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M)
  (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {R : Equiv.Perm (Vx cs χ m)} {T : W →* Equiv.Perm (Vx cs χ m)} (hR : IsRot cs χ R) (hT : IsAct cs χ T)

local notation "σr" => F16.CoxeterSystem.geometricRepresentation cs

/-- a point vertex as a label with a set of group elements -/
def lift (v : FussVtx B) : ((B →₀ ℝ) × ℕ) × Set W := ((v.root, v.colour), {u | σr u (xv (P1MKB.swapC χ) v.root) = -v.pt})

/-- the point vertex of a label and a group element -/
noncomputable def bas (a : (B →₀ ℝ) × ℕ) (w : W) : FussVtx B := ⟨a.1, a.2, -σr w (xv (P1MKB.swapC χ) a.1)⟩

include hI in
theorem lift_bas {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (w : W) : lift cs χ (bas cs χ a w) = (a, PRINTBR.coset w (FUSSLIFT.par (P1MKB.swapC χ) a)) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  unfold lift bas
  refine Prod.ext rfl (Set.ext fun u => ?_)
  rw [Set.mem_setOf_eq, neg_neg]
  exact (HXLIFT.coset_mem Q (a := a) (HXLIFT.lab_root Q m ha) w u).symm

include hI hm in
theorem mem_faces (t : Finset (FussVtx B)) : t ∈ cpfL cs χ m ↔ ∃ f ∈ gammaM (P1MKB.swapC χ) m, ∃ w : W, (t : Set (FussVtx B)) = (fun a => bas cs χ a w) '' (f : Set _) := by
  classical
  rw [FUSSFAN.cpfL_eq cs hI χ hm]
  unfold cpfM
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨s, ⟨f, w, hf, rfl⟩, rfl⟩
    refine ⟨f, hf, w, ?_⟩
    rw [Finset.coe_image, Finset.coe_image, Set.image_image]; rfl
  · rintro ⟨f, hf, w, ht⟩
    refine ⟨_, ⟨f, w, hf, rfl⟩, ?_⟩
    apply Finset.coe_injective
    rw [ht, Finset.coe_image, Finset.coe_image, Set.image_image]; rfl

theorem gam_lab {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaM (P1MKB.swapC χ) m) {a} (ha : a ∈ f) : a ∈ labelsM cs m := by
  exact ((HXFUSS.mem_gammaM _ _ _).1 hf).1 ha

include hI hm in
theorem mem_vx (v : FussVtx B) : v ∈ verts (cpfL cs χ m) ↔ ∃ a ∈ labelsM cs m, ∃ w : W, v = bas cs χ a w := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  constructor
  · intro hv
    have h1 : ∃ t ∈ cpfL cs χ m, v ∈ t := by
      unfold verts at hv
      rw [Finset.mem_filter, Finset.mem_biUnion] at hv
      exact hv.1
    obtain ⟨t, ht, hvt⟩ := h1
    obtain ⟨f, hf, w, he⟩ := (mem_faces cs hI χ hm t).1 ht
    have h2 : v ∈ (t : Set (FussVtx B)) := hvt
    rw [he] at h2
    obtain ⟨a, ha, rfl⟩ := h2
    exact ⟨a, gam_lab cs χ hf ha, w, rfl⟩
  · rintro ⟨a, ha, w, rfl⟩
    refine FUSSRAY.face_vert Q (χ := χ) rfl hm (t := {bas cs χ a w}) ((mem_faces cs hI χ hm _).2 ⟨{a}, ?_, w, by simp⟩) (Finset.mem_singleton_self _)
    refine (HXFUSS.mem_gammaM _ _ _).2 ⟨Finset.singleton_subset_iff.2 ha, fun x hx y hy hne => ?_⟩
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne

include hI in
theorem lift_act {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (u w : W) : lift cs χ (fuAct cs w (bas cs χ a u)) = FUSSLIFT.act w (lift cs χ (bas cs χ a u)) := by
  have e : fuAct cs w (bas cs χ a u) = bas cs χ a (w * u) := by
    unfold fuAct bas
    rw [F16.Glue.geometricRepresentation_mul_apply, map_neg]
  rw [e, lift_bas cs hI χ ha, lift_bas cs hI χ ha]
  unfold FUSSLIFT.act
  refine Prod.ext rfl (Set.ext fun x => ?_)
  change (∃ y ∈ _, x = w * u * y) ↔ ∃ y ∈ {z | ∃ y ∈ _, z = u * y}, x = w * y
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨u * y, ⟨y, hy, rfl⟩, mul_assoc _ _ _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (mul_assoc _ _ _).symm⟩

theorem root_simple_ne (i : B) : (simpleRoot i : B →₀ ℝ) ≠ 0 := by
  intro e; have := DFunLike.congr_fun e i; simp [simpleRoot] at this

include hI hm in
/-- one step of the rotation on labels, factors and points -/
theorem step {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (u : W) :
    let χ' := P1MKB.swapC χ
    ((fuR χ m (bas cs χ a u)).root, (fuR χ m (bas cs χ a u)).colour) = rotM χ' m a ∧
    σr (u * FUSSLIFT.kap χ' m a) (xv χ' (rotM χ' m a).1) = -(fuR χ m (bas cs χ a u)).pt := by
  classical
  intro χ'
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ' hI
  have hcol : ∀ i, χ'.colour i = !χ.colour i := fun i => rfl
  have hp1 : χ'.prod true = χ.prod false := P1MKB.swapC_prod χ true
  have hp2 : χ'.prod false = χ.prod true := P1MKB.swapC_prod χ false
  have hrt := HXLIFT.lab_root Q m ha
  have ho : ∀ v : B →₀ ℝ, σr 1 v = v := fun v => F16.Glue.geometricRepresentation_one_apply cs v
  by_cases h1 : a.1 ∈ positiveRoots cs ∧ a.2 < m
  · have e1 : fuR χ m (bas cs χ a u) = ⟨a.1, a.2 + 1, (bas cs χ a u).pt⟩ := by
      unfold fuR; exact ite_eq_left h1
    have e2 : rotM χ' m a = (a.1, a.2 + 1) := by unfold rotM; exact ite_eq_left h1
    have e3 : FUSSLIFT.kap χ' m a = 1 := by unfold FUSSLIFT.kap; exact ite_eq_right fun h => h.1 h1
    rw [e1, e2, e3, mul_one]
    exact ⟨rfl, (neg_neg _).symm⟩
  · by_cases h2 : (∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) ∨ (∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i)
    · have e1 : fuR χ m (bas cs χ a u) = ⟨-a.1, 1, -(bas cs χ a u).pt⟩ := by
        unfold fuR; exact (ite_eq_right h1).trans (ite_eq_left h2)
      have h2' : (∃ i, χ'.colour i = false ∧ a.1 = simpleRoot i) ∨ ∃ i, χ'.colour i = true ∧ a.1 = -simpleRoot i := by
        rcases h2 with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
        · exact Or.inl ⟨i, by rw [hcol, hi]; rfl, h⟩
        · exact Or.inr ⟨i, by rw [hcol, hi]; rfl, h⟩
      have e2 : rotM χ' m a = (-a.1, 1) := by
        unfold rotM Rphi
        rw [ite_eq_right h1]
        by_cases h3 : ∃ i, χ'.colour i = false ∧ a.1 = simpleRoot i
        · rw [ite_eq_left h3]
        · rw [ite_eq_right h3, ite_eq_left (h2'.resolve_left h3)]
      have e3 : FUSSLIFT.kap χ' m a = 1 := by unfold FUSSLIFT.kap; exact ite_eq_right fun h => h2'.elim h.2.1 h.2.2
      rw [e1, e2, e3, mul_one]
      refine ⟨rfl, ?_⟩
      have := HXLIFT.x_neg Q a.1
      change σr u (xv χ' (-a.1)) = - - -σr u (xv χ' a.1)
      rw [show xv χ' (-a.1) = -xv χ' a.1 from this, map_neg, neg_neg]
    · have e1 : fuR χ m (bas cs χ a u) = ⟨σr (χ.prod false * χ.prod true) a.1, 1, (bas cs χ a u).pt⟩ := by
        unfold fuR; exact (ite_eq_right h1).trans (ite_eq_right h2)
      have h3 : ¬ ∃ i, χ'.colour i = false ∧ a.1 = simpleRoot i := by
        rintro ⟨i, hi, h⟩; exact h2 (Or.inl ⟨i, by rw [hcol] at hi; simpa using hi, h⟩)
      have h4 : ¬ ∃ i, χ'.colour i = true ∧ a.1 = -simpleRoot i := by
        rintro ⟨i, hi, h⟩; exact h2 (Or.inr ⟨i, by rw [hcol] at hi; simpa using hi, h⟩)
      have hc : PRINTBR.coxC χ' = χ.prod false * χ.prod true := by unfold PRINTBR.coxC; rw [hp1, hp2]
      have e2 : rotM χ' m a = (σr (χ.prod false * χ.prod true) a.1, 1) := by
        rw [← hc]
        have h5 := HXLIFT.c_gam Q a.1
        have h6 := HXFUSS.rphi_gam Q a.1 h3 h4
        unfold rotM
        rw [ite_eq_right h1]
        exact Prod.ext (h6.trans h5.symm) rfl
      have e3 : FUSSLIFT.kap χ' m a = rootRefl cs a.1 := by unfold FUSSLIFT.kap; exact ite_eq_left ⟨h1, h3, h4⟩
      rw [e1, e2, e3]
      refine ⟨rfl, ?_⟩
      have h7 := HXLIFT.x_c Q a.1
      have h8 := HXLIFT.refl_x Q hrt
      have h9 := HXLIFT.refl_sq Q hrt
      change σr (u * rootRefl cs a.1) (xv χ' (σr (χ.prod false * χ.prod true) a.1)) = - -σr u (xv χ' a.1)
      rw [neg_neg, ← hc, show xv χ' (σr (PRINTBR.coxC χ') a.1) = σr (rootRefl cs a.1) (xv χ' a.1) from h7.trans h8.symm,
        ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, show rootRefl cs a.1 * rootRefl cs a.1 = 1 from h9, mul_one]
include hI hm in
theorem lift_rot {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (u : W) :
    lift cs χ (fuR χ m (bas cs χ a u)) = FUSSLIFT.Rhat (P1MKB.swapC χ) m (lift cs χ (bas cs χ a u)) := by
  obtain ⟨h1, h2⟩ := step cs hI χ hm ha u
  set v := fuR χ m (bas cs χ a u) with hv
  have h3 : (rotM (P1MKB.swapC χ) m a).1 = v.root := congrArg Prod.fst h1.symm
  rw [h3] at h2
  unfold lift FUSSLIFT.Rhat
  refine Prod.ext h1 (Set.ext fun x => ?_)
  change σr x (xv (P1MKB.swapC χ) v.root) = -v.pt ↔ ∃ y, σr y (xv (P1MKB.swapC χ) a.1) = - -σr u (xv (P1MKB.swapC χ) a.1) ∧ x = y * FUSSLIFT.kap (P1MKB.swapC χ) m a
  set κ := FUSSLIFT.kap (P1MKB.swapC χ) m a with hκ
  have h4 : σr κ (xv (P1MKB.swapC χ) v.root) = σr u⁻¹ (-v.pt) := by
    rw [← h2, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
  have h5 : κ * κ = 1 := by
    let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
    rw [hκ]; unfold FUSSLIFT.kap
    split_ifs
    · exact HXLIFT.refl_sq Q (HXLIFT.lab_root Q m ha)
    · exact mul_one 1
  have h6 : σr κ (σr u⁻¹ (-v.pt)) = xv (P1MKB.swapC χ) v.root := by
    rw [← h4, ← F16.Glue.geometricRepresentation_mul_apply, h5, F16.Glue.geometricRepresentation_one_apply]
  -- the vector of the new label is `±` the vector of the old one, moved by the factor
  have h7 : σr κ (xv (P1MKB.swapC χ) v.root) = xv (P1MKB.swapC χ) a.1 ∧ v.pt = -σr u (xv (P1MKB.swapC χ) a.1) ∨
      σr κ (xv (P1MKB.swapC χ) v.root) = -xv (P1MKB.swapC χ) a.1 ∧ v.pt = - -σr u (xv (P1MKB.swapC χ) a.1) := by
    rcases pt_R cs χ (m := m) (bas cs χ a u) with h | h
    · left
      have h8 : v.pt = -σr u (xv (P1MKB.swapC χ) a.1) := h
      exact ⟨by rw [h4, h8, neg_neg, F16.Glue.geometricRepresentation_inv_apply_apply], h8⟩
    · right
      have h8 : v.pt = - -σr u (xv (P1MKB.swapC χ) a.1) := h
      exact ⟨by rw [h4, h8, neg_neg, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply], h8⟩
  constructor
  · intro hx
    refine ⟨x * κ, ?_, by rw [mul_assoc, h5, mul_one]⟩
    rw [neg_neg, F16.Glue.geometricRepresentation_mul_apply]
    rcases h7 with ⟨h8, h9⟩ | ⟨h8, h9⟩
    · rw [← h8, ← F16.Glue.geometricRepresentation_mul_apply _ κ κ, h5, F16.Glue.geometricRepresentation_one_apply, hx, h9, neg_neg, h8]
    · have h10 : xv (P1MKB.swapC χ) a.1 = -σr κ (xv (P1MKB.swapC χ) v.root) := by rw [h8, neg_neg]
      have h11 : σr u (xv (P1MKB.swapC χ) a.1) = v.pt := by rw [h9, neg_neg]
      rw [h11, h10, map_neg, ← F16.Glue.geometricRepresentation_mul_apply _ κ κ, h5, F16.Glue.geometricRepresentation_one_apply, map_neg, hx, neg_neg]
  · rintro ⟨y, hy, rfl⟩
    rw [neg_neg] at hy
    rw [F16.Glue.geometricRepresentation_mul_apply]
    rcases h7 with ⟨h8, h9⟩ | ⟨h8, h9⟩
    · rw [h8, hy, h9, neg_neg]
    · rw [h8, map_neg, hy, h9, neg_neg]

include hI hm in
theorem lift_inj : Set.InjOn (lift cs χ) {v | v ∈ verts (cpfL cs χ m)} := by
  intro v hv v' hv' h
  obtain ⟨a, ha, w, rfl⟩ := (mem_vx cs hI χ hm v).1 hv
  obtain ⟨a', ha', w', rfl⟩ := (mem_vx cs hI χ hm v').1 hv'
  rw [lift_bas cs hI χ ha, lift_bas cs hI χ ha'] at h
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  have h3 := (HXLIFT.coset_eq Q (a := a) (HXLIFT.lab_root Q m ha) w w').1 h2
  unfold bas
  exact congrArg (fun z => FussVtx.mk a.1 a.2 (-z)) h3

include hI hm hR hT in
theorem rotDef : RotDef cs χ m R T := by
  classical
  have hb : ∀ v : Vx cs χ m, ∃ a ∈ labelsM cs m, ∃ w : W, v.1 = bas cs χ a w := fun v => (mem_vx cs hI χ hm v.1).1 v.2
  have himg : ∀ (F : Finset (Vx cs χ m)) (f : Finset ((B →₀ ℝ) × ℕ)) (w : W), f ∈ gammaM (P1MKB.swapC χ) m →
      ((fun v : Vx cs χ m => lift cs χ v.1) '' (F : Set (Vx cs χ m)) = FUSSLIFT.vface (P1MKB.swapC χ) f w ↔
        ((F.map (Function.Embedding.subtype _) : Finset (FussVtx B)) : Set (FussVtx B)) = (fun a => bas cs χ a w) '' (f : Set _)) := by
    intro F f w hf
    have e1 : (fun v : Vx cs χ m => lift cs χ v.1) '' (F : Set (Vx cs χ m)) = lift cs χ '' ((F.map (Function.Embedding.subtype _) : Finset (FussVtx B)) : Set (FussVtx B)) := by
      rw [Finset.coe_map, Set.image_image]; rfl
    have e2 : FUSSLIFT.vface (P1MKB.swapC χ) f w = lift cs χ '' ((fun a => bas cs χ a w) '' (f : Set _)) := by
      rw [Set.image_image]
      exact Set.image_congr fun a ha => (lift_bas cs hI χ (gam_lab cs χ hf ha) w).symm
    rw [e1, e2]
    refine (lift_inj cs hI χ hm).image_eq_image_iff ?_ ?_
    · intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
      exact v.2
    · rintro _ ⟨a, ha, rfl⟩
      exact (mem_vx cs hI χ hm _).2 ⟨a, gam_lab cs χ hf ha, w, rfl⟩
  refine ⟨fun v => lift cs χ v.1, ?_, ?_, fun v => rfl, fun w v => ?_, fun v => ?_, fun F => ?_⟩
  · intro v v' h; exact Subtype.ext (lift_inj cs hI χ hm v.2 v'.2 h)
  · ext x
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨a, ha, w, e⟩ := hb v
      exact ⟨a, ha, w, by dsimp only; rw [e]; exact lift_bas cs hI χ ha w⟩
    · rintro ⟨a, ha, w, rfl⟩
      exact ⟨⟨bas cs χ a w, (mem_vx cs hI χ hm _).2 ⟨a, ha, w, rfl⟩⟩, lift_bas cs hI χ ha w⟩
  · obtain ⟨a, ha, u, e⟩ := hb v
    dsimp only
    rw [hT, e]; exact lift_act cs hI χ ha u w
  · obtain ⟨a, ha, u, e⟩ := hb v
    dsimp only
    rw [hR, e]; exact lift_rot cs hI χ hm ha u
  · rw [mem_Face]
    have h1 : FUSSRAY.cpfmOn cs χ m ⊤ = cpfL cs χ m := by unfold FUSSRAY.cpfmOn; simp
    rw [h1, mem_faces cs hI χ hm]
    refine exists_congr fun f => ?_
    constructor
    · rintro ⟨hf, w, h⟩; exact ⟨hf, w, (himg F f w hf).2 h⟩
    · rintro ⟨hf, w, h⟩; exact ⟨hf, w, (himg F f w hf).1 h⟩
end RD
end N3Cor

namespace N3Cor
theorem unitProof_N3COR : UNIT_N3COR := by
  intro B W _ _ M _ _ cs hI χ m hm
  obtain ⟨R, T, h1, h2, h3, h4⟩ := exists_perms cs hI χ hm
  exact ⟨R, T, h1, h2, h3, h4, rotDef cs hI χ hm h1 h2, mixed cs hI χ hm h1 h2, moduleIso cs hI χ hm h1 h2⟩
end N3Cor
