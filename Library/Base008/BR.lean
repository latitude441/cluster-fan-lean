/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base008.Defs
public import Library.Base001.Chain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F8.BR

open F1 CategoryTheory

universe u

variable {V : Type u} [LinearOrder V]

/-- every entry of `bdMatrix K m n` is `0` unless `m = n + 1`. -/
theorem bdMatrix_eq_zero_of_ne (K : Finset (Finset V)) (m n : ℤ) (h : m ≠ n + 1)
    (t : faces K n) (s : faces K m) : bdMatrix K m n t s = 0 := by
  refine Finset.sum_eq_zero fun v hv => ?_
  split_ifs with he
  · exfalso
    apply h
    have hs := s.2
    have ht := t.2
    simp only [faces, Finset.mem_filter] at hs ht
    have hc := Finset.card_erase_of_mem hv
    rw [he] at hc
    have h1 : 0 < (s : Finset V).card := Finset.card_pos.2 ⟨v, hv⟩
    omega
  · rfl

/-- `bd K m n = 0` unless `m = n + 1`. -/
theorem bd_eq_zero_of_ne (K : Finset (Finset V)) (m n : ℤ) (h : m ≠ n + 1) (c : Chains K m) :
    bd K m n c = 0 := by
  funext t
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_eq_zero fun s _ => by rw [bdMatrix_eq_zero_of_ne K m n h t s, zero_mul]

/-- the boundary coefficient of the pair `(u, r)` of finite sets, as in `bdMatrix`. -/
def bm (r u : Finset V) : ℤ :=
  ∑ w ∈ u, if u.erase w = r then sign u w else 0

/-- the inner sum of `bdMatrix * bdMatrix` vanishes on a down-closed family. -/
theorem inner_zero (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (k : ℤ)
    (r : faces K k) (s : faces K (k + 1 + 1)) :
    ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s = 0 := by
  let g : Finset V → ℤ := fun u => bm (r : Finset V) u * bm u (s : Finset V)
  have h1 : ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s =
      ∑ u ∈ faces K (k + 1), g u :=
    Finset.sum_coe_sort (faces K (k + 1)) g
  rw [h1]
  have hsK := s.2
  simp only [faces, Finset.mem_filter] at hsK
  -- every `s.erase v` with `v ∈ s` is a `(k+1)`-face of `K`
  have hmem : ∀ v ∈ (s : Finset V), (s : Finset V).erase v ∈ faces K (k + 1) := by
    intro v hv
    simp only [faces, Finset.mem_filter]
    refine ⟨hK _ hsK.1 _ (Finset.erase_subset v _), ?_⟩
    have hc := Finset.card_erase_of_mem hv
    have h1 : 0 < (s : Finset V).card := Finset.card_pos.2 ⟨v, hv⟩
    rw [hc]
    omega
  have h2 : ∑ u ∈ faces K (k + 1), g u =
      ∑ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v := by
    have e1 : ∀ u ∈ faces K (k + 1), g u =
        ∑ v ∈ (s : Finset V), if (s : Finset V).erase v = u then
          bm (r : Finset V) u * sign (s : Finset V) v else 0 := by
      intro u _
      simp only [g, bm, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (hmem v hv)]
  rw [h2]
  let f : V → V → ℤ := fun v w => sign (s : Finset V) v *
    (if ((s : Finset V).erase v).erase w = (r : Finset V) then sign ((s : Finset V).erase v) w else 0)
  have h3 : ∀ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v =
      ∑ w ∈ (s : Finset V).erase v, f v w := by
    intro v _
    simp only [bm, f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [Finset.sum_congr rfl h3]
  refine F1.Chain.sum_erase_antisymm (s : Finset V) f ?_
  intro v hv w hw hvw
  simp only [f]
  rw [Finset.erase_right_comm (a := v) (b := w)]
  by_cases hP : ((s : Finset V).erase w).erase v = (r : Finset V)
  · rw [ite_eq_left hP, ite_eq_left hP]
    exact F1.Chain.sign_erase_swap (s : Finset V) v w hv hw hvw
  · rw [ite_eq_right hP, ite_eq_right hP]
    ring

/-- Type u`). -/
theorem bdBd (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (m n k : ℤ)
    (c : Chains K m) : bd K n k (bd K m n c) = 0 := by
  by_cases hmn : m = n + 1
  swap
  · rw [bd_eq_zero_of_ne K m n hmn c, map_zero]
  by_cases hnk : n = k + 1
  swap
  · exact bd_eq_zero_of_ne K n k hnk _
  subst hmn
  subst hnk
  have hM : bdMatrix K (k + 1) k * bdMatrix K (k + 1 + 1) (k + 1) = 0 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact inner_zero K hK k r s
  show Matrix.mulVec (bdMatrix K (k + 1) k) (Matrix.mulVec (bdMatrix K (k + 1 + 1) (k + 1)) c) = 0
  rw [Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec]

/-! ## 2. The homology of `toChainComplex` in concrete terms -/

/-- two composites of morphisms of `ℤ`-modules that agree agree on elements. -/
theorem comp_hom_apply_eq {X Y Y' Z : ModuleCat.{u} ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} (hfg : f ≫ g = f' ≫ g') (x : X) : g.hom (f.hom x) = g'.hom (f'.hom x) := by
  have := congrArg (fun φ : X ⟶ Z => φ.hom x) hfg
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this

section Concrete

variable (Δ : Finset (Finset V)) (h : BdSq Δ)

/-- Auxiliary statement. -/
theorem d_eq (i j : ℤ) (hij : j + 1 = i) :
    (toChainComplex Δ h).d i j = ModuleCat.ofHom (bd Δ i j) := by
  show (if j + 1 = i then ModuleCat.ofHom (bd Δ i j) else 0) = _
  rw [ite_eq_left hij]

/-- the differential on elements. -/
theorem d_apply (i j : ℤ) (hij : j + 1 = i) (c : Chains Δ i) :
    ((toChainComplex Δ h).d i j).hom c = bd Δ i j c := by
  rw [d_eq Δ h i j hij]
  rfl

/-- the differential on elements of `X i` (stated for the element type of `X i`, so that
it rewrites terms produced by Mathlib's API). -/
theorem d_apply' (i j : ℤ) (hij : j + 1 = i) (c : (toChainComplex Δ h).X i) :
    ((toChainComplex Δ h).d i j).hom c = bd Δ i j c := by
  rw [d_eq Δ h i j hij]
  rfl

variable (n : ℤ)

/-- Auxiliary statement. -/
noncomputable def kmap :
    ModuleCat.of ℤ (LinearMap.ker (bd Δ n (n - 1))) ⟶ (toChainComplex Δ h).X n :=
  ModuleCat.ofHom (LinearMap.ker (bd Δ n (n - 1))).subtype

theorem kmap_d : kmap Δ h n ≫ (toChainComplex Δ h).d n (n - 1) = 0 := by
  rw [d_eq Δ h n (n - 1) (Int.sub_add_cancel n 1)]
  ext z
  exact LinearMap.mem_ker.1 z.2

/-- Auxiliary statement. -/
noncomputable def toCyc :
    ModuleCat.of ℤ (LinearMap.ker (bd Δ n (n - 1))) ⟶ (toChainComplex Δ h).cycles n :=
  (toChainComplex Δ h).liftCycles (kmap Δ h n) (n - 1) (ChainComplex.next ℤ n) (kmap_d Δ h n)

theorem iCycles_toCyc (z : LinearMap.ker (bd Δ n (n - 1))) :
    ((toChainComplex Δ h).iCycles n).hom ((toCyc Δ h n).hom z) = (z : Chains Δ n) := by
  have := comp_hom_apply_eq (g' := 𝟙 _) (f' := kmap Δ h n)
    (((toChainComplex Δ h).liftCycles_i (kmap Δ h n) (n - 1) (ChainComplex.next ℤ n)
      (kmap_d Δ h n)).trans (Category.comp_id _).symm) z
  exact this

theorem iCycles_injective : Function.Injective ((toChainComplex Δ h).iCycles n).hom :=
  (ModuleCat.mono_iff_injective ((toChainComplex Δ h).iCycles n)).1 inferInstance

theorem homologyπ_surjective : Function.Surjective ((toChainComplex Δ h).homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective ((toChainComplex Δ h).homologyπ n)).1 inferInstance

theorem bd_iCycles (x : (toChainComplex Δ h).cycles n) :
    bd Δ n (n - 1) (((toChainComplex Δ h).iCycles n).hom x) = 0 := by
  have := comp_hom_apply_eq (g' := 0) (f' := 𝟙 _)
    (((toChainComplex Δ h).iCycles_d n (n - 1)).trans (Limits.comp_zero).symm) x
  rw [d_apply' Δ h n (n - 1) (Int.sub_add_cancel n 1)] at this
  exact this

theorem toCyc_surjective : Function.Surjective (toCyc Δ h n).hom := by
  intro x
  refine ⟨⟨((toChainComplex Δ h).iCycles n).hom x, LinearMap.mem_ker.2 (bd_iCycles Δ h n x)⟩,
    iCycles_injective Δ h n ?_⟩
  rw [iCycles_toCyc]

/-- the concrete cycles-to-homology map. -/
noncomputable def psi : LinearMap.ker (bd Δ n (n - 1)) →ₗ[ℤ] (toChainComplex Δ h).homology n :=
  ((toChainComplex Δ h).homologyπ n).hom ∘ₗ (toCyc Δ h n).hom

theorem psi_surjective : Function.Surjective (psi Δ h n) :=
  (homologyπ_surjective Δ h n).comp (toCyc_surjective Δ h n)

/-- a cycle whose class in Mathlib's homology vanishes is a `toCycles`. -/
theorem mem_range_toCycles (x : (toChainComplex Δ h).cycles n)
    (hx : ((toChainComplex Δ h).homologyπ n).hom x = 0) :
    x ∈ LinearMap.range ((toChainComplex Δ h).toCycles (n + 1) n).hom := by
  let p := LinearMap.range ((toChainComplex Δ h).toCycles (n + 1) n).hom
  let _ : Module ℤ (((toChainComplex Δ h).cycles n) ⧸ p) := Submodule.Quotient.module p
  let q : (toChainComplex Δ h).cycles n ⟶ ModuleCat.of ℤ (((toChainComplex Δ h).cycles n) ⧸ p) :=
    ModuleCat.ofHom p.mkQ
  have hq : (toChainComplex Δ h).toCycles (n + 1) n ≫ q = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    exact (Submodule.Quotient.mk_eq_zero p).2 (LinearMap.mem_range_self _ y)
  obtain ⟨l, hl⟩ := Limits.CokernelCofork.IsColimit.desc'
    ((toChainComplex Δ h).homologyIsCokernel (n + 1) n (ChainComplex.prev ℤ n)) q hq
  have h1 : l.hom (((toChainComplex Δ h).homologyπ n).hom x) = q.hom x := by
    have := comp_hom_apply_eq (g' := 𝟙 _) (f' := q) (hl.trans (Category.comp_id _).symm) x
    exact this
  rw [hx, map_zero] at h1
  have h2 : (Submodule.Quotient.mk x : _ ⧸ p) = 0 := h1.symm
  exact (Submodule.Quotient.mk_eq_zero p).1 h2

theorem ker_psi : LinearMap.ker (psi Δ h n) =
    (LinearMap.range (bd Δ (n + 1) n)).comap (LinearMap.ker (bd Δ n (n - 1))).subtype := by
  have hti : ∀ y : Chains Δ (n + 1),
      ((toChainComplex Δ h).iCycles n).hom (((toChainComplex Δ h).toCycles (n + 1) n).hom y) =
        bd Δ (n + 1) n y := by
    intro y
    rw [← d_apply Δ h (n + 1) n rfl]
    exact comp_hom_apply_eq (g' := 𝟙 _) (f' := (toChainComplex Δ h).d (n + 1) n)
      (((toChainComplex Δ h).toCycles_i (n + 1) n).trans (Category.comp_id _).symm) y
  ext z
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := mem_range_toCycles Δ h n ((toCyc Δ h n).hom z) hz
    refine ⟨y, ?_⟩
    rw [← hti y, hy, iCycles_toCyc]
  · rintro ⟨y, hy⟩
    have h1 : (toCyc Δ h n).hom z = ((toChainComplex Δ h).toCycles (n + 1) n).hom y := by
      apply iCycles_injective Δ h n
      rw [iCycles_toCyc, hti y, hy]
    change ((toChainComplex Δ h).homologyπ n).hom ((toCyc Δ h n).hom z) = 0
    rw [h1]
    have := comp_hom_apply_eq (g' := 0) (f' := 𝟙 _)
      (((toChainComplex Δ h).toCycles_comp_homologyπ (n + 1) n).trans (Limits.comp_zero).symm) y
    exact this

/-- Auxiliary statement. -/
noncomputable def bridgeIso : homology Δ n ≃ₗ[ℤ] (toChainComplex Δ h).homology n :=
  (Submodule.quotEquivOfEq _ _ (ker_psi Δ h n).symm).trans
    ((psi Δ h n).quotKerEquivOfSurjective (psi_surjective Δ h n))

theorem bridgeIso_mk (z : LinearMap.ker (bd Δ n (n - 1))) :
    bridgeIso Δ h n (Submodule.Quotient.mk z) = psi Δ h n z := by
  simp only [bridgeIso, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- clause (i) for `bridgeIso`. -/
theorem bridgeIso_spec (z : LinearMap.ker (bd Δ n (n - 1))) (x : (toChainComplex Δ h).cycles n)
    (hx : ((toChainComplex Δ h).iCycles n).hom x = (z : Chains Δ n)) :
    bridgeIso Δ h n (Submodule.Quotient.mk z) = ((toChainComplex Δ h).homologyπ n).hom x := by
  rw [bridgeIso_mk]
  have h1 : (toCyc Δ h n).hom z = x := by
    apply iCycles_injective Δ h n
    rw [iCycles_toCyc, hx]
  change ((toChainComplex Δ h).homologyπ n).hom ((toCyc Δ h n).hom z) = _
  rw [h1]

end Concrete

/-- `inclHom` on classes (the `dif_pos` branch). -/
theorem inclHom_mk (A B : Finset (Finset V)) (hA : IsComplex A) (hAB : A ⊆ B) (n : ℤ)
    (z : LinearMap.ker (bd A n (n - 1))) :
    ∃ hz : extZero A B n (z : Chains A n) ∈ LinearMap.ker (bd B n (n - 1)),
      inclHom A B n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hz⟩ := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, bd_extZero hA.2 hAB, LinearMap.mem_ker.1 z.2, map_zero]
  · unfold inclHom
    rw [dite_eq_left ⟨hA, hAB⟩, Submodule.mapQ_apply]
    rfl

theorem bdSq_of_isComplex' (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) : BdSq Δ := by
  intro k
  exact LinearMap.ext fun c => bdBd Δ hΔ.2 (k + 1 + 1) (k + 1) k c

theorem homology_bridge' :
    ∃ e : ∀ (Δ : Finset (Finset V)) (h : BdSq Δ) (n : ℤ),
        homology Δ n ≃ₗ[ℤ] (toChainComplex Δ h).homology n,
      (∀ (Δ : Finset (Finset V)) (h : BdSq Δ) (n : ℤ) (z : LinearMap.ker (bd Δ n (n - 1)))
          (x : (toChainComplex Δ h).cycles n),
          ((toChainComplex Δ h).iCycles n).hom x = (z : Chains Δ n) →
            e Δ h n (Submodule.Quotient.mk z) = ((toChainComplex Δ h).homologyπ n).hom x) ∧
      ∀ (A B : Finset (Finset V)) (hA : IsComplex A) (hAB : A ⊆ B) (hdA : BdSq A) (hdB : BdSq B)
        (n : ℤ),
        (e B hdB n).toLinearMap ∘ₗ inclHom A B n =
          (HomologicalComplex.homologyMap (inclChainMap A B hA hAB hdA hdB) n).hom ∘ₗ
            (e A hdA n).toLinearMap := by
  refine ⟨fun Δ h n => bridgeIso Δ h n, fun Δ h n z x hx => bridgeIso_spec Δ h n z x hx, ?_⟩
  intro A B hA hAB hdA hdB n
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro z
  obtain ⟨hz, hinc⟩ := inclHom_mk A B hA hAB n z
  have hxA : ((toChainComplex A hdA).iCycles n).hom ((toCyc A hdA n).hom z) = (z : Chains A n) :=
    iCycles_toCyc A hdA n z
  have hxB : ((toChainComplex B hdB).iCycles n).hom
      ((HomologicalComplex.cyclesMap (inclChainMap A B hA hAB hdA hdB) n).hom
        ((toCyc A hdA n).hom z)) = extZero A B n (z : Chains A n) := by
    have h1 := comp_hom_apply_eq
      (HomologicalComplex.cyclesMap_i (inclChainMap A B hA hAB hdA hdB) n) ((toCyc A hdA n).hom z)
    rw [h1, hxA]
    rfl
  have hnat := comp_hom_apply_eq
    (HomologicalComplex.homologyπ_naturality (inclChainMap A B hA hAB hdA hdB) n)
    ((toCyc A hdA n).hom z)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe]
  rw [hinc, bridgeIso_spec B hdB n ⟨_, hz⟩ _ hxB, bridgeIso_spec A hdA n z _ hxA]
  exact hnat.symm

end F8.BR
