/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4thiv
public import Library.Steps.Cap43z

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4RKZ

/-- The rank of the top integral cycles of `CPF(W)` is `(h + 1)^n`, with no hypothesis. -/
def UNIT_P4RKZ : Prop := P4THIVOpen.OPEN_RANK

end P4RKZ

namespace HXP4RKZAux

open F1 F16 F18 FUSS P1OF

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] F16.CPFVtx.linearOrder

private noncomputable def paperVertex (B : Type) : CPFVtx B ↪ FussVtx B where
  toFun v := ⟨v.root, 1, -v.pt⟩
  inj' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simp only [FussVtx.mk.injEq, neg_inj, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem paperClusterFaces (Q : CoxFactor) :
    gammaP (P1T51B.swapC Q.chi) 1 = (gammaC Q.chi).image (fun f => f.image fun a => (a, 1)) := by
  classical
  have hswap : P1F1.swapC (P1T51B.swapC Q.chi) = Q.chi := by
    generalize Q.chi = χ
    cases χ
    simp [P1F1.swapC, P1T51B.swapC]
  rw [P1F1.gammaP_eq_gammaM_swap, hswap]
  exact HXFUSS.gamma_one Q.chi

private theorem swapWeight (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    TWU.lamV (P1T51B.swapC Q.chi) a = -TWU.lamV Q.chi a := by
  unfold TWU.lamV Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : Q.chi.colour i <;> simp [TWU.epsCol, P1T51B.swapC, hi]

open Classical in
theorem paperParkingFaces (Q : CoxFactor) :
    cpfL Q.cs (P1T51B.swapC Q.chi) 1 = (cpf Q.cs Q.chi).image (Finset.map (paperVertex Q.B)) := by
  classical
  let σ := F16.CoxeterSystem.geometricRepresentation Q.cs
  have liftFace (f : Finset (Q.B →₀ ℝ)) (u : Q.G) :
      pf (P1T51B.swapC Q.chi) (f.image fun a => (a, 1)) u =
        (f.image fun a => (⟨a, σ (u * Q.chi.prod false) (xv Q.chi a)⟩ : CPFVtx Q.B)).map (paperVertex Q.B) := by
    rw [← Finset.coe_inj]
    simp only [pf, Finset.coe_map, Finset.coe_image, Set.image_image]
    apply Set.image_congr
    intro a _
    change (⟨a, 1, σ u (TWU.lamV (P1T51B.swapC Q.chi) a)⟩ : FussVtx Q.B) =
      ⟨a, 1, -σ (u * Q.chi.prod false) (xv Q.chi a)⟩
    rw [swapWeight Q a, LD1Aux.lam_eq_cw_xv Q.cs Q.chi a]
    simp only [σ, map_neg, map_mul, Module.End.mul_apply]
  ext s
  unfold cpfL cpf
  rw [paperClusterFaces Q]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨_, u, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, ⟨f, u * Q.chi.prod false, hf, rfl⟩, (liftFace f u).symm⟩
  · rintro ⟨_, ⟨f, u, hf, rfl⟩, rfl⟩
    refine ⟨_, u * (Q.chi.prod false)⁻¹, ⟨f, hf, rfl⟩, ?_⟩
    simpa [mul_assoc] using liftFace f (u * (Q.chi.prod false)⁻¹)

private theorem paperParkingFacesOrdered (Q : CoxFactor) [LinearOrder (FussVtx Q.B)] :
    cpfL Q.cs (P1T51B.swapC Q.chi) 1 = (cpf Q.cs Q.chi).image (Finset.map (paperVertex Q.B)) := by
  rw [paperParkingFaces Q]
  apply Finset.ext
  intro s
  simp only [Finset.mem_image]

private theorem spheres_map {V W : Type} (e : V ↪ W) {N : ℕ} (F : Fin N → Finset V) :
    LCTRE.Nsph (fun i => (F i).map e) = LCTRE.Nsph F := by
  classical
  have hnew (i : Fin N) (s : Finset V) :
      s.map e ∈ LCTRE.New (fun j => (F j).map e) i ↔ s ∈ LCTRE.New F i := by
    simp only [LCTRE.New, Set.mem_ofPred_eq, Finset.map_subset_map]
  unfold LCTRE.Nsph
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨(hnew i _).mp h.1, ?_⟩
    intro s hs
    exact Finset.map_subset_map.mp (h.2 ((hnew i s).mpr hs))
  · intro h
    refine ⟨(hnew i _).mpr h.1, ?_⟩
    intro s hs
    have hs' : s ⊆ (F i).map e := hs.1
    obtain ⟨t, _, rfl⟩ := Finset.subset_map_iff.mp hs'
    exact Finset.map_subset_map.mpr (h.2 ((hnew i t).mp hs))

set_option maxHeartbeats 1500000 in
private theorem paperIntegralRank (Q : CoxFactor) [LinearOrder (FussVtx Q.B)] :
    let X := cpf Q.cs Q.chi
    let Y := cpfL Q.cs (P1T51B.swapC Q.chi) 1
    Module.finrank ℤ (bd X (dim X) (dim X - 1)).ker =
      Module.finrank ℤ (bd Y (dim Y) (dim Y - 1)).ker := by
  classical
  dsimp only
  let X := cpf Q.cs Q.chi
  let Y := cpfL Q.cs (P1T51B.swapC Q.chi) 1
  change Module.finrank ℤ (bd X (dim X) (dim X - 1)).ker =
    Module.finrank ℤ (bd Y (dim Y) (dim Y - 1)).ker
  obtain ⟨N, F, hF⟩ := (HXCPFSAux.whole Q).1
  have hG : SHL.IsShelling Y N (fun i => (F i).map (paperVertex Q.B)) := by
    unfold Y
    rw [paperParkingFacesOrdered Q]
    exact (HXSHCMAux.shelling_map_iff (paperVertex Q.B) X N F).mpr hF
  rw [← (HXSPHHAux.topEquiv X).finrank_eq, ← (HXSPHHAux.topEquiv Y).finrank_eq,
    HXSPHKAux.rank_of_shelling X N F hF, HXSPHKAux.rank_of_shelling Y N _ hG]
  exact (spheres_map (paperVertex Q.B) (fun k : Fin N => F k)).symm

private theorem rationalKernelRank {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℤ) :
    Module.finrank ℚ (A.map (Int.cast : ℤ → ℚ)).mulVecLin.ker =
      Module.finrank ℤ A.mulVecLin.ker := by
  classical
  let A' := A.map (Int.cast : ℤ → ℚ)
  let Z := A.mulVecLin.ker
  let V := A'.mulVecLin.ker
  let castVec (x : κ → ℤ) : κ → ℚ := fun j => x j
  have cast_mulVec (x : κ → ℤ) :
      A'.mulVecLin (castVec x) = fun j => (A.mulVecLin x j : ℚ) := by
    funext j
    simp only [A', castVec, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.map_apply]
    push_cast
    rfl
  let inclusion : Z →ₗ[ℤ] V :=
    { toFun := fun x => ⟨castVec x.val, LinearMap.mem_ker.mpr (by
        rw [cast_mulVec, LinearMap.mem_ker.mp x.property]
        funext j
        simp)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext j
        exact Int.cast_add (x.val j) (y.val j)
      map_smul' := by
        intro n x
        apply Subtype.ext
        funext j
        change ((n * x.val j : ℤ) : ℚ) = n • (x.val j : ℚ)
        simp [zsmul_eq_mul] }
  have hinj : Function.Injective inclusion := by
    intro x y h
    apply Subtype.ext
    funext j
    exact Int.cast_injective (α := ℚ) (congrArg (fun z : V => z.val j) h)
  let S := nonZeroDivisors ℤ
  let _ : IsLocalizedModule S inclusion :=
    { map_units := fun s => (isLocalizedModule_id S V ℚ).map_units s
      surj := by
        intro y
        obtain ⟨d, x, hd, hx⟩ := HXG1DAux.clear_den y.val
        have hx' : castVec x = (d : ℚ) • y.val := funext hx
        have hz : x ∈ Z := by
          apply LinearMap.mem_ker.mpr
          funext j
          apply Int.cast_injective (α := ℚ)
          have hj := congrFun (cast_mulVec x) j
          rw [hx', map_smul, LinearMap.mem_ker.mp y.property, smul_zero] at hj
          simpa using hj.symm
        have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
        refine ⟨(⟨x, hz⟩, ⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero hd'⟩), ?_⟩
        apply Subtype.ext
        change (d : ℤ) • y.val = castVec x
        simpa [Nat.cast_smul_eq_nsmul] using hx'.symm
      exists_of_eq := fun h => ⟨1, congrArg _ (hinj h)⟩ }
  exact (IsFractionRing.finrank_right_eq ℤ ℚ V).trans (IsLocalizedModule.finrank_eq S inclusion le_rfl)

private theorem paperFace_iff (Q : CoxFactor) (s : Finset (FussVtx Q.B)) :
    s ∈ cpfL Q.cs (P1T51B.swapC Q.chi) 1 ↔
      ∃ f ∈ gammaP (P1T51B.swapC Q.chi) 1, ∃ u, s = pf (P1T51B.swapC Q.chi) f u := by
  classical
  let _ := Fintype.ofFinite Q.G
  unfold cpfL
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  exact ⟨fun ⟨f, u, hf, he⟩ => ⟨f, hf, u, he.symm⟩, fun ⟨f, hf, u, he⟩ => ⟨f, u, hf, he.symm⟩⟩

@[instance_reducible]
private noncomputable def orderByLabels {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) :
    LinearOrder (FussVtx B) :=
  letI := FUSS.FussVtx.linearOrder B
  LinearOrder.lift' (fun v : FussVtx B => toLex (ρ (P1HOM.labV v), v))
    (fun _ _ h => congrArg (fun a => (ofLex a).2) h)

private theorem paperSign (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (P1T51B.swapC Q.chi) 1 ρ) {s : Finset (FussVtx Q.B)}
    (hs : s ∈ cpfL Q.cs (P1T51B.swapC Q.chi) 1) {v : FussVtx Q.B} (hv : v ∈ s) :
    P1HOM.sgnV ρ s v = (@F1.sign (FussVtx Q.B) (orderByLabels ρ) s v : ℚ) := by
  classical
  let _ := FUSS.FussVtx.linearOrder Q.B
  obtain ⟨f, hf, u, rfl⟩ := (paperFace_iff Q s).mp hs
  have hf' : f ⊆ labelsM Q.cs 1 := by
    unfold gammaP at hf
    exact Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hf).1
  have hinj : Set.InjOn (ρ ∘ P1HOM.labV) (pf (P1T51B.swapC Q.chi) f u : Set _) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain rfl : a = b := hρ.1 (hf' ha) (hf' hb) hxy
    rfl
  simp only [P1HOM.sgnV, F1.sign, Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine congrArg (fun t : Finset (FussVtx Q.B) => (-1 : ℚ) ^ t.card) ?_
  ext x
  simp only [Finset.mem_filter]
  refine and_congr_right fun hx => ?_
  change _ ↔ toLex (ρ (P1HOM.labV x), x) < toLex (ρ (P1HOM.labV v), v)
  rw [Prod.Lex.toLex_lt_toLex]
  refine ⟨Or.inl, ?_⟩
  rintro (hlt | ⟨he, hlt⟩)
  · exact hlt
  · exact False.elim (ne_of_lt hlt (hinj hx hv he))

private theorem orderAtOne (Q : CoxFactor) (χ : Bicolouring Q.cs) :
    ∃ ρ, IsLabOrd Q.cs χ 1 ρ := by
  classical
  let L := labelsM Q.cs 1
  let n := Fintype.card ↥L
  let tag := Fintype.equivFin ↥L
  let ρ (a : (Q.B →₀ ℝ) × ℕ) := if ha : a ∈ L then (tag ⟨a, ha⟩).val + n * pos χ 1 a else 0
  have value (a) (ha : a ∈ L) : ρ a = (tag ⟨a, ha⟩).val + n * pos χ 1 a := dite_eq_left ha
  have residue (a) (ha : a ∈ L) : ρ a % n = (tag ⟨a, ha⟩).val := by
    rw [value a ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (tag ⟨a, ha⟩).isLt]
  refine ⟨ρ, ?_, ?_⟩
  · intro a ha b hb h
    have he := (residue a ha).symm.trans ((congrArg (fun k : ℕ => k % n) h).trans (residue b hb))
    exact congrArg Subtype.val (tag.injective (Fin.ext he))
  · intro a ha b hb h
    have ha' : a ∈ L := ha
    have hb' : b ∈ L := hb
    calc
      ρ a = (tag ⟨a, ha'⟩).val + n * pos χ 1 a := value a ha'
      _ < n + n * pos χ 1 a := Nat.add_lt_add_right (tag ⟨a, ha'⟩).isLt _
      _ = n * (pos χ 1 a + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ n * pos χ 1 b := Nat.mul_le_mul_left n h
      _ ≤ ρ b := by rw [value b hb']; omega

set_option maxHeartbeats 2000000 in
theorem paperTopRank (Q : CoxFactor) :
    let X := cpf Q.cs Q.chi
    Module.finrank ℤ (bd X (dim X) (dim X - 1)).ker =
      (P2L2.hC (P1T51B.swapC Q.chi) + 1) ^ Fintype.card Q.B := by
  classical
  let χ := P1T51B.swapC Q.chi
  obtain ⟨ρ, hρ⟩ := orderAtOne Q χ
  obtain ⟨ρ', hρ'⟩ := orderAtOne Q (P1T51B.swapC χ)
  let _ := orderByLabels ρ
  let X := cpf Q.cs Q.chi
  let Y := cpfL Q.cs χ 1
  let Face := Finset (FussVtx Q.B)
  let top := faces Y (dim Y)
  let prev := faces Y (dim Y - 1)
  let A := bdMatrix Y (dim Y) (dim Y - 1)
  let A' := A.map (Int.cast : ℤ → ℚ)
  let R := A'.mulVecLin.ker
  have hdim : dim Y = (Fintype.card Q.B : ℤ) - 1 := by
    unfold Y χ
    rw [paperParkingFacesOrdered Q, HXSHCMAux.dim_map, P4THIVLat.cpfDim]
  have hcomplex : IsComplex Y := P1FCP.cpfL_isComplex Q.cs χ 1
  have htop (s : Face) : s ∈ top ↔ ∃ C z, IsCl χ 1 C ∧ s = pf χ C z := by
    simp only [top, faces, Finset.mem_filter, hdim, sub_add_cancel]
    change (s ∈ Y ∧ (s.card : ℤ) = (Fintype.card Q.B : ℤ)) ↔ _
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨f, hf, u, rfl⟩ := (paperFace_iff Q s).mp hs
      rw [P1FCP.pf_card] at hc
      exact ⟨f, u, ⟨hf, Int.ofNat_inj.mp hc⟩, rfl⟩
    · rintro ⟨C, z, ⟨hC, hcard⟩, rfl⟩
      exact ⟨(paperFace_iff Q _).mpr ⟨C, hC, z, rfl⟩, by rw [P1FCP.pf_card, hcard]⟩
  have boundary_sum (z : Face → ℚ) (hz : ∀ s ∉ top, z s = 0) (t : Face) :
      P1HOM.bdCh Q.cs χ 1 ρ z t =
        ∑ s : ↥top, ∑ v ∈ s.val, if s.val.erase v = t then (F1.sign s.val v : ℚ) * z s.val else 0 := by
    let term (s : Face) := ∑ v ∈ s, if s.erase v = t then P1HOM.sgnV ρ s v * z s else 0
    calc
      _ = ∑ s ∈ Y, term s := by
        unfold P1HOM.bdCh
        apply Finset.sum_congr rfl
        intro s _
        unfold term
        apply Finset.sum_congr rfl
        intro v _
        have he : @Finset.erase _ (Classical.decEq _) s v = s.erase v := by
          ext x
          simp only [Finset.mem_erase]
        by_cases hv : s.erase v = t
        · simp only [ite_eq_left hv, ite_eq_left (he.trans hv)]
        · simp only [ite_eq_right hv, ite_eq_right (fun h => hv (he.symm.trans h))]
      _ = ∑ s ∈ top, term s := by
        symm
        have hsub : top ⊆ Y := Finset.filter_subset _ _
        apply Finset.sum_subset (f := term) hsub
        intro s _ hs
        simp [term, hz s hs]
      _ = ∑ s : ↥top, term s.val := Finset.sum_subtype top (fun _ => Iff.rfl) term
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        unfold term
        apply Finset.sum_congr rfl
        intro v hv
        rw [paperSign Q ρ hρ (Finset.mem_filter.mp s.property).1 hv]
  have boundary_row (z : Face → ℚ) (hz : ∀ s ∉ top, z s = 0) (t : ↥prev) :
      A'.mulVecLin (fun s : ↥top => z s.val) t = P1HOM.bdCh Q.cs χ 1 ρ z t.val := by
    rw [boundary_sum z hz]
    simp only [A', A, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, bdMatrix]
    apply Finset.sum_congr rfl
    intro s _
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  have boundary_zero_off (z : Face → ℚ) (hz : ∀ s ∉ top, z s = 0) {t : Face} (ht : t ∉ prev) :
      P1HOM.bdCh Q.cs χ 1 ρ z t = 0 := by
    rw [boundary_sum z hz]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro v hv
    apply ite_eq_right
    rintro rfl
    apply ht
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp s.property
    refine Finset.mem_filter.mpr ⟨hcomplex.2 _ hs _ (Finset.erase_subset _ _), ?_⟩
    change (s.val.card : ℤ) = dim Y + 1 at hc
    rw [Finset.card_erase_of_mem hv]
    have hpos : 0 < s.val.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have cycles_iff (z : Face → ℚ) : P1HOM.IsTopCyc Q.cs χ 1 ρ (IsCl χ 1) z ↔
      (∀ s ∉ top, z s = 0) ∧ (fun s : ↥top => z s.val) ∈ R := by
    constructor
    · rintro ⟨hSupp, hbd⟩
      have hz : ∀ s ∉ top, z s = 0 := fun s hs => not_not.mp (fun h => hs ((htop s).mpr (hSupp s h)))
      refine ⟨hz, LinearMap.mem_ker.mpr ?_⟩
      funext t
      rw [boundary_row z hz, hbd]
      rfl
    · rintro ⟨hz, hbd⟩
      refine ⟨fun s h => (htop s).mp (by by_contra hs; exact h (hz s hs)), ?_⟩
      funext t
      by_cases ht : t ∈ prev
      · rw [← boundary_row z hz ⟨t, ht⟩]
        exact congrFun (LinearMap.mem_ker.mp hbd) ⟨t, ht⟩
      · exact boundary_zero_off z hz ht
  let extend : R →ₗ[ℚ] (Face → ℚ) :=
    { toFun := fun x s => if hs : s ∈ top then x.val ⟨s, hs⟩ else 0
      map_add' := by intro x y; funext s; by_cases hs : s ∈ top <;> simp [hs]
      map_smul' := by intro c x; funext s; by_cases hs : s ∈ top <;> simp [hs] }
  have eval_top (x : R) (s : ↥top) : extend x s.val = x.val s := by
    simp [extend, s.property]
  have extend_inj : Function.Injective extend := by
    intro x y he
    apply Subtype.ext
    funext s
    simpa only [eval_top] using congrFun he s.val
  let b := Module.finBasis ℚ ↥R
  let β := extend ∘ b
  have hβ (i : Fin (Module.finrank ℚ ↥R)) : P1HOM.IsTopCyc Q.cs χ 1 ρ (IsCl χ 1) (β i) := by
    apply (cycles_iff _).mpr
    refine ⟨fun s hs => by simp [β, extend, hs], ?_⟩
    have h : (fun s : ↥top => extend (b i) s.val) = (b i).val := funext (eval_top _)
    change (fun s : ↥top => extend (b i) s.val) ∈ R
    rw [h]
    exact (b i).property
  have hspan (z) (hz : P1HOM.IsTopCyc Q.cs χ 1 ρ (IsCl χ 1) z) :
      z ∈ Submodule.span ℚ (Set.range β) := by
    obtain ⟨hz₀, hz₁⟩ := (cycles_iff z).mp hz
    let x : R := ⟨fun s => z s.val, hz₁⟩
    have he : z = extend x := by
      funext s
      by_cases hs : s ∈ top
      · simp [extend, x, hs]
      · simpa [extend, hs] using hz₀ s hs
    rw [he, ← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htr := (CAP43Z.unitProof_CAP43Z Q.B Q.G Q.M Q.cs Q.irr χ 1 (by decide) ρ hρ ρ' hρ').1
  have hr := (htr _ β hβ (b.linearIndependent.map' extend (LinearMap.ker_eq_bot.mpr extend_inj)) hspan).1
  have hcount : Module.finrank ℚ ↥R = (P2L2.hC χ + 1) ^ Fintype.card Q.B := by
    exact_mod_cast (show (Module.finrank ℚ ↥R : ℤ) = ((P2L2.hC χ : ℤ) + 1) ^ Fintype.card Q.B from by simpa using hr)
  exact (paperIntegralRank Q).trans ((rationalKernelRank A).symm.trans hcount)

private theorem coxeterNumber_swap (Q : CoxFactor) :
    P2L2.hC (P1T51B.swapC Q.chi) = orderOf (Q.chi.prod true * Q.chi.prod false) := by
  change orderOf ((P1T51B.swapC Q.chi).prod true * (P1T51B.swapC Q.chi).prod false) = _
  rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod]
  apply SemiconjBy.orderOf_eq (Q.chi.prod true)
  exact mul_assoc _ _ _ |>.symm

end HXP4RKZAux

theorem P4RKZ.unitProof_P4RKZ : P4RKZ.UNIT_P4RKZ := by
  change P4THIVOpen.OPEN_RANK
  intro Q
  simpa only [HXP4RKZAux.coxeterNumber_swap Q] using HXP4RKZAux.paperTopRank Q
