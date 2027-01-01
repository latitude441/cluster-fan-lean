/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Main
public import Library.Base013.Main
public import Library.Base016.Main
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT32

open F1 F2 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Defs

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `V_K = span {α_k : k ∈ K}`. -/
@[reducible] noncomputable def VK (K : Finset B) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (simpleRoot '' (K : Set B))

/-- `U = span {ω_t : t ∉ K}`. -/
@[reducible] noncomputable def Uω (ω : B → B →₀ ℝ) (K : Finset B) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (Set.range fun t : {i // i ∈ Kᶜ} => ω t.1)

/-- `h' = σ(g) ∘ d`. -/
@[reducible] noncomputable def hPrime (cs : CoxeterSystem M W) (g : W) (d : Equiv.Perm B) :
    (B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ :=
  (CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d)

lemma vk_eq_supported (K : Finset B) : VK K = Finsupp.supported ℝ ℝ (K : Set B) := by
  unfold VK
  have hs : (simpleRoot : B → B →₀ ℝ) = fun i => Finsupp.single i 1 := by
    funext i
    rfl
  rw [hs]
  exact (Finsupp.supported_eq_span_single ℝ (K : Set B)).symm

lemma mem_vk_iff (K : Finset B) {v : B →₀ ℝ} : v ∈ VK K ↔ ∀ i, i ∉ K → v i = 0 := by
  rw [vk_eq_supported]
  constructor
  · intro hv i hi
    exact ((Finsupp.mem_supported' ℝ v).mp hv) i (by simpa [Finset.mem_coe] using hi)
  · intro hv
    exact (Finsupp.mem_supported' ℝ v).mpr
      (fun i hi => hv i (by simpa [Finset.mem_coe] using hi))

lemma simple_preserves_vk (cs : CoxeterSystem M W) {K : Finset B} {i : B} (hi : i ∈ K)
    {v : B →₀ ℝ} (hv : v ∈ VK K) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v ∈ VK K := by
  rw [Glue.geometricRepresentation_simple_apply]
  rw [mem_vk_iff] at hv ⊢
  intro j hj
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, simpleRoot,
    Finsupp.single_eq_of_ne' hne, mul_zero, sub_zero]
  exact hv j hj

lemma word_preserves_vk (cs : CoxeterSystem M W) (K : Finset B) (l : List B)
    (hl : ∀ i ∈ l, i ∈ (K : Set B)) :
    ∀ v : B →₀ ℝ, v ∈ VK K →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v ∈ VK K := by
  induction l with
  | nil =>
    intro v hv
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
    exact hv
  | cons j l ih =>
    intro v hv
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply]
    have hj : j ∈ K := by
      simpa [Finset.mem_coe] using hl j List.mem_cons_self
    exact simple_preserves_vk cs hj
      (ih (fun i hi => hl i (List.mem_cons_of_mem j hi)) v hv)

lemma parabolic_preserves_vk (cs : CoxeterSystem M W) {K : Finset B} {w : W}
    (hw : w ∈ F2.parabolic cs (K : Set B)) {v : B →₀ ℝ} (hv : v ∈ VK K) :
    CoxeterSystem.geometricRepresentation cs w v ∈ VK K := by
  have hw' : w ∈ F16.parabolic cs (K : Set B) := by
    simpa [F2.parabolic, F16.parabolic] using hw
  obtain ⟨l, hl, rfl⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hw'
  exact word_preserves_vk cs K l hl v hv

lemma d_maps_K (K : Finset B) (d : Equiv.Perm B) (hdK : ∀ i, i ∉ K → d i = i) {i : B}
    (hi : i ∈ K) : d i ∈ K := by
  by_contra h
  have heq : d (d i) = d i := hdK (d i) h
  exact h ((Equiv.injective d heq).symm ▸ hi)

lemma d_preserves_vk (K : Finset B) (d : Equiv.Perm B) (hdK : ∀ i, i ∉ K → d i = i)
    {v : B →₀ ℝ} (hv : v ∈ VK K) : Finsupp.mapDomain d v ∈ VK K := by
  rw [mem_vk_iff] at hv ⊢
  intro j hj
  rw [Finsupp.mapDomain_equiv_apply]
  have hsym : d.symm j ∉ K := by
    intro hmem
    have : d (d.symm j) ∈ K := d_maps_K K d hdK hmem
    rw [Equiv.apply_symm_apply] at this
    exact hj this
  exact hv _ hsym

lemma hPrime_preserves_vk (cs : CoxeterSystem M W) {K : Finset B} {g : W}
    (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B) (hdK : ∀ i, i ∉ K → d i = i)
    {v : B →₀ ℝ} (hv : v ∈ VK K) : hPrime cs g d v ∈ VK K := by
  dsimp [hPrime]
  exact parabolic_preserves_vk cs hg (d_preserves_vk K d hdK hv)

lemma simpleRoot_on_K_linearIndependent (K : Finset B) :
    LinearIndependent ℝ (fun i : K => simpleRoot i.1) := by
  have h := (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).linearIndependent.comp
    (fun i : K => (i : B)) Subtype.coe_injective
  have heq : (fun i : K => simpleRoot i.1) =
      (fun i : B => Finsupp.single i (1 : ℝ)) ∘ fun i : K => (i : B) := by
    ext i
    simp [simpleRoot]
  rw [heq]
  exact h

lemma finrank_vk (K : Finset B) : Module.finrank ℝ (VK K) = K.card := by
  have hrange : simpleRoot '' (K : Set B) = Set.range (fun i : K => simpleRoot i.1) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [Finset.mem_coe] using hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, by simpa [Finset.mem_coe] using i.2, rfl⟩
  rw [show VK K = Submodule.span ℝ (Set.range fun i : K => simpleRoot i.1) by
    simp only [VK, hrange]]
  rw [finrank_span_eq_card (simpleRoot_on_K_linearIndependent K)]
  exact Fintype.card_coe K

lemma omegaCompl_linearIndependent (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) : LinearIndependent ℝ (fun t : {i // i ∈ Kᶜ} => ω t.1) := by
  rw [linearIndependent_iff']
  intro s g hg t ht
  have happly := congrArg (CoxeterMatrix.geometricForm M (simpleRoot t.1)) hg
  rw [map_zero, map_sum] at happly
  have hterm : ∀ a ∈ s, CoxeterMatrix.geometricForm M (simpleRoot t.1) (g a • ω a.1) =
      if t.1 = a.1 then g a else 0 := by
    intro a _
    rw [map_smul, hω a.1 t.1, smul_eq_mul]
    split_ifs <;> simp
  have hrewrite : ∑ a ∈ s, CoxeterMatrix.geometricForm M (simpleRoot t.1) (g a • ω a.1) =
      ∑ a ∈ s, (if t.1 = a.1 then g a else 0) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    exact hterm a ha
  have happly' : ∑ a ∈ s, (if t.1 = a.1 then g a else 0) = 0 := by
    rw [← hrewrite]
    exact happly
  have hsum : ∑ a ∈ s, (if t.1 = a.1 then g a else 0) = g t := by
    rw [Finset.sum_eq_single_of_mem t ht (fun b _ hbt => by
      have hne : t.1 ≠ b.1 := fun h => hbt (Subtype.ext h).symm
      rw [ite_eq_right hne])]
    simp
  rw [hsum] at happly'
  exact happly'

lemma finrank_omegaCompl (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (K : Finset B) :
    Module.finrank ℝ (Uω ω K) = Kᶜ.card := by
  rw [finrank_span_eq_card (omegaCompl_linearIndependent ω hω K)]
  exact Fintype.card_coe Kᶜ

lemma form_simple_on_omegaSpan (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (K : Finset B)
    {k : B} (hk : k ∈ K) {u : B →₀ ℝ} (hu : u ∈ Uω ω K) :
    CoxeterMatrix.geometricForm M (simpleRoot k) u = 0 := by
  refine Submodule.span_induction
    (p := fun y _ => CoxeterMatrix.geometricForm M (simpleRoot k) y = 0) ?_ ?_ ?_ ?_ hu
  · intro y hy
    obtain ⟨t, rfl⟩ := hy
    have ht : t.1 ∉ K := Finset.mem_compl.mp t.2
    have hne : k ≠ t.1 := fun h => ht (h ▸ hk)
    rw [hω t.1 k, ite_eq_right hne]
  · rw [map_zero]
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro c y _ hy
    rw [map_smul, hy, smul_zero]

lemma form_self_zero_of_vk_orth (K : Finset B) {x : B →₀ ℝ} (hx : x ∈ VK K)
    (horth : ∀ k, k ∈ (K : Set B) → CoxeterMatrix.geometricForm M (simpleRoot k) x = 0) :
    CoxeterMatrix.geometricForm M x x = 0 := by
  refine Submodule.span_induction
    (p := fun y _ => CoxeterMatrix.geometricForm M y x = 0) ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := hy
    exact horth k hk
  · rw [LinearMap.map_zero, LinearMap.zero_apply]
  · intro y z _ _ hy hz
    rw [LinearMap.map_add, LinearMap.add_apply, hy, hz, add_zero]
  · intro c y _ hy
    rw [LinearMap.map_smul, LinearMap.smul_apply, hy, smul_zero]

lemma disjoint_omega_vk (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) : Disjoint (Uω ω K) (VK K) := by
  rw [Submodule.disjoint_def]
  intro x hxU hxV
  have horth : ∀ k, k ∈ (K : Set B) → CoxeterMatrix.geometricForm M (simpleRoot k) x = 0 :=
    fun k hk => form_simple_on_omegaSpan ω hω K (Finset.mem_coe.mp hk) hxU
  have hB : CoxeterMatrix.geometricForm M x x = 0 := form_self_zero_of_vk_orth K hxV horth
  by_contra hx0
  exact lt_irrefl (0 : ℝ) (hB.symm ▸ Glue.geometricForm_pos cs x hx0)

lemma card_split (K : Finset B) : K.card + Kᶜ.card = Fintype.card B := by
  rw [← Finset.card_union_of_disjoint (disjoint_compl_right (a := K))]
  rw [Finset.union_compl]
  exact Finset.card_univ

lemma finrank_ambient : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B :=
  Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ))

lemma hPrime_fixes_omega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (K : Finset B) (g : W)
    (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hdK : ∀ i, i ∉ K → d i = i) (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    {t : B} (ht : t ∉ K) : hPrime cs g d (ω t) = ω t := by
  dsimp [hPrime]
  rw [hmap, hdK t ht]
  have hKK : ((K : Set B)ᶜ)ᶜ = (K : Set B) := by
    ext i
    simp only [Set.mem_compl_iff, not_not]
  have hg9 : g ∈ F9.parabolic cs ((K : Set B)ᶜ)ᶜ := by
    simpa [F2.parabolic, F9.parabolic, hKK] using hg
  have htT : t ∈ (K : Set B)ᶜ := by
    simpa [Set.mem_compl_iff, Finset.mem_coe] using ht
  exact ((F9.Glue.fixer_fundamentalWeights cs hω ((K : Set B)ᶜ) g).mpr hg9) t htT

lemma omegaSpan_le_ker (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hdK : ∀ i, i ∉ K → d i = i) (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t)) :
    Uω ω K ≤ LinearMap.ker (hPrime cs g d - LinearMap.id) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  refine Submodule.span_induction (p := fun y _ => hPrime cs g d y = y)
    ?mem ?zero ?add ?smul hx
  · rintro _ ⟨t, rfl⟩
    exact hPrime_fixes_omega cs ω hω K g hg d hdK hmap (Finset.mem_compl.mp t.2)
  · simp
  · intro y z _ _ hy hz
    rw [map_add, hy, hz]
  · intro a y _ hy
    rw [map_smul, hy]

/-- inside `V_K = span {α_k : k ∈ K}` the fixed space of `h' = σ(g) ∘ d` is one-dimensional. -/
theorem ridge_finrank_fix_inf (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hdK : ∀ i, i ∉ K → d i = i) (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hfix : Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) =
      Kᶜ.card + 1) :
    Module.finrank ℝ ↥(LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id) ⊓
      Submodule.span ℝ (simpleRoot '' (K : Set B))) = 1 := by
  have : FiniteDimensional ℝ (B →₀ ℝ) :=
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).finiteDimensional_of_finite
  let U := Uω ω K
  let Fix := LinearMap.ker (hPrime cs g d - LinearMap.id)
  have hUdim : Module.finrank ℝ U = Kᶜ.card := finrank_omegaCompl ω hω K
  have hVKdim : Module.finrank ℝ (VK K) = K.card := finrank_vk K
  have hdisj : Disjoint U (VK K) := disjoint_omega_vk cs ω hω K
  have htop : U ⊔ VK K = ⊤ := by
    have hdim : Module.finrank ℝ (B →₀ ℝ) ≤ Module.finrank ℝ U + Module.finrank ℝ (VK K) := by
      apply le_of_eq
      rw [finrank_ambient, hUdim, hVKdim, add_comm, card_split K]
    exact Submodule.eq_top_of_disjoint U (VK K) hdim hdisj
  have hUle : U ≤ Fix := omegaSpan_le_ker cs ω hω K g hg d hdK hmap
  let W := Fix ⊓ VK K
  have hsup : U ⊔ W = Fix := by
    apply le_antisymm
    · exact sup_le hUle inf_le_left
    · intro x hx
      have hxTop : x ∈ U ⊔ VK K := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hxTop
      have huFix : hPrime cs g d u = u := by
        have huk : u ∈ Fix := hUle hu
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at huk
        exact huk
      have hxEq : hPrime cs g d x = x := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
        exact hx
      have hvEq : hPrime cs g d v = v := by
        have hsum : hPrime cs g d (u + v) = u + v := by
          rw [huv]
          exact hxEq
        rw [map_add, huFix] at hsum
        exact add_left_cancel hsum
      have hvFix : v ∈ Fix := by
        dsimp [Fix]
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        exact hvEq
      have hvW : v ∈ W := by
        dsimp [W]
        rw [Submodule.mem_inf]
        exact ⟨hvFix, hv⟩
      exact Submodule.mem_sup.mpr ⟨u, hu, v, hvW, huv⟩
  have hdisjW : Disjoint U W := hdisj.mono_right inf_le_right
  have hdisjW' : ∀ x, x ∈ U → x ∈ W → x = 0 := by
    rw [Submodule.disjoint_def] at hdisjW
    exact hdisjW
  have hinf : U ⊓ W = ⊥ := by
    apply le_antisymm
    · intro y hy
      rw [Submodule.mem_inf] at hy
      rw [Submodule.mem_bot]
      exact hdisjW' y hy.1 hy.2
    · exact bot_le
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hsup, hinf, finrank_bot ℝ (B →₀ ℝ), add_zero] at hadd
  have hfix' : Module.finrank ℝ Fix = Kᶜ.card + 1 := by
    simpa [Fix, hPrime] using hfix
  have hUW : Module.finrank ℝ U + Module.finrank ℝ W = Kᶜ.card + 1 := by
    rw [← hadd, hfix']
  have hUW' : Module.finrank ℝ U + Module.finrank ℝ W = Module.finrank ℝ U + 1 := by
    rw [hUW, hUdim]
  have hline : Module.finrank ℝ W = 1 := Nat.add_left_cancel hUW'
  simpa [W, Fix, hPrime, VK] using hline

lemma form_mapDomain (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) :
    ((CoxeterMatrix.geometricForm M).comp (Finsupp.lmapDomain ℝ ℝ d)
        (Finsupp.lmapDomain ℝ ℝ d)) = CoxeterMatrix.geometricForm M := by
  refine LinearMap.BilinForm.ext_basis
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)) ?_
  intro i j
  rw [LinearMap.BilinForm.comp_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.coe_basisSingleOne, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  change CoxeterMatrix.geometricForm M (simpleRoot (d i)) (simpleRoot (d j)) =
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)
  rw [Glue.geometricForm_simpleRoot_simpleRoot, Glue.geometricForm_simpleRoot_simpleRoot, hd]

lemma decomp_top (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) : Uω ω K ⊔ VK K = ⊤ := by
  have : FiniteDimensional ℝ (B →₀ ℝ) :=
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).finiteDimensional_of_finite
  have hdim : Module.finrank ℝ (B →₀ ℝ) ≤
      Module.finrank ℝ (Uω ω K) + Module.finrank ℝ (VK K) := by
    apply le_of_eq
    rw [finrank_ambient, finrank_omegaCompl ω hω K, finrank_vk K, add_comm, card_split K]
  exact Submodule.eq_top_of_disjoint (Uω ω K) (VK K) hdim (disjoint_omega_vk cs ω hω K)

lemma exists_decomp (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) (x : B →₀ ℝ) :
    ∃ u, u ∈ Uω ω K ∧ ∃ v, v ∈ VK K ∧ u + v = x := by
  have hx : x ∈ Uω ω K ⊔ VK K := by
    rw [decomp_top cs ω hω K]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨u, hu, v, hv, rfl⟩

lemma exists_dual (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) {t : B} (ht : t ∈ K) :
    ∃ q, q ∈ VK K ∧
      (∀ k, k ∈ K → CoxeterMatrix.geometricForm M (simpleRoot k) q =
        if k = t then 1 else 0) ∧
      ω t - q ∈ Uω ω K := by
  obtain ⟨u, hu, q, hq, hsum⟩ := exists_decomp cs ω hω K (ω t)
  refine ⟨q, hq, ?_, ?_⟩
  · intro k hk
    have hsplit : CoxeterMatrix.geometricForm M (simpleRoot k) (u + q) =
        CoxeterMatrix.geometricForm M (simpleRoot k) u +
          CoxeterMatrix.geometricForm M (simpleRoot k) q := by
      rw [map_add]
    rw [hsum, form_simple_on_omegaSpan ω hω K hk hu, zero_add] at hsplit
    rw [← hsplit, hω t k]
  · rw [← hsum, add_sub_cancel_right]
    exact hu

lemma parabolic_fixes_omega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (K : Finset B) {y : W}
    (hy : y ∈ F2.parabolic cs (K : Set B)) {t : B} (ht : t ∉ K) :
    CoxeterSystem.geometricRepresentation cs y (ω t) = ω t := by
  have hKK : ((K : Set B)ᶜ)ᶜ = (K : Set B) := by
    ext i
    simp only [Set.mem_compl_iff, not_not]
  have hy9 : y ∈ F9.parabolic cs ((K : Set B)ᶜ)ᶜ := by
    simpa [F2.parabolic, F9.parabolic, hKK] using hy
  have htT : t ∈ (K : Set B)ᶜ := by
    simpa [Set.mem_compl_iff, Finset.mem_coe] using ht
  exact ((F9.Glue.fixer_fundamentalWeights cs hω ((K : Set B)ᶜ) y).mpr hy9) t htT

lemma parabolic_fixes_U (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (K : Finset B) {y : W}
    (hy : y ∈ F2.parabolic cs (K : Set B)) {u : B →₀ ℝ} (hu : u ∈ Uω ω K) :
    CoxeterSystem.geometricRepresentation cs y u = u := by
  revert hu
  refine Submodule.span_induction (p := fun z _ =>
      CoxeterSystem.geometricRepresentation cs y z = z) ?mem ?zero ?add ?smul
  · rintro _ ⟨t, rfl⟩
    exact parabolic_fixes_omega cs ω hω K hy (Finset.mem_compl.mp t.2)
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro c z _ hz
    rw [map_smul, hz]

/-- A fixed vector splits as `u + v` with `u` in `U`, so its `V_K` part is fixed too. -/
lemma fixed_vk_part (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hdK : ∀ i, i ∉ K → d i = i) (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    {x u v : B →₀ ℝ} (hx : hPrime cs g d x = x) (hu : u ∈ Uω ω K) (hv : v ∈ VK K)
    (hsum : u + v = x) : hPrime cs g d v = v := by
  have hu' : hPrime cs g d u = u := by
    have hmem : u ∈ LinearMap.ker (hPrime cs g d - LinearMap.id) :=
      omegaSpan_le_ker cs ω hω K g hg d hdK hmap hu
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hmem
  have hsum' : hPrime cs g d (u + v) = u + v := by
    rw [hsum]
    exact hx
  rw [LinearMap.map_add, hu'] at hsum'
  exact add_left_cancel hsum'

/-- The dual of a node of `K` is not zero: it pairs with that simple root as `1`. -/
lemma dual_ne_zero (K : Finset B) {t : B} (ht : t ∈ K) {q : B →₀ ℝ}
    (hpair : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) q = if k = t then 1 else 0) : q ≠ 0 := by
  intro hq
  have h1 := hpair t ht
  rw [hq, ite_eq_left rfl] at h1
  have h0 : CoxeterMatrix.geometricForm M (simpleRoot t) 0 = 0 :=
    LinearMap.map_zero (CoxeterMatrix.geometricForm M (simpleRoot t))
  rw [h0] at h1
  exact one_ne_zero h1.symm

/-- `σ(y) q_tb = μ q_ta` with `μ < 0`. A positive scalar would make the two rays the same. -/
lemma exists_neg_scalar (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hdK : ∀ i, i ∉ K → d i = i) (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hfix : Module.finrank ℝ (LinearMap.ker (hPrime cs g d - LinearMap.id)) = Kᶜ.card + 1)
    (ta tb : B) (hta : ta ∈ K) (htb : tb ∈ K) (y : W) (hy : y ∈ F2.parabolic cs (K : Set B))
    (ha : hPrime cs g d (ω ta) = ω ta)
    (hb : hPrime cs g d (CoxeterSystem.geometricRepresentation cs y (ω tb)) =
      CoxeterSystem.geometricRepresentation cs y (ω tb))
    (hab : CoxeterSystem.geometricRepresentation cs y (ω tb) ≠ ω ta) :
    ∃ qa qb : B →₀ ℝ, ∃ μ : ℝ, qa ∈ VK K ∧ qb ∈ VK K ∧
      (∀ k, k ∈ K → CoxeterMatrix.geometricForm M (simpleRoot k) qa =
        if k = ta then 1 else 0) ∧
      (∀ k, k ∈ K → CoxeterMatrix.geometricForm M (simpleRoot k) qb =
        if k = tb then 1 else 0) ∧
      μ • qa = CoxeterSystem.geometricRepresentation cs y qb ∧ μ < 0 := by
  obtain ⟨qa, hqa, hpaira, hua⟩ := exists_dual cs ω hω K hta
  obtain ⟨qb, hqb, hpairb, hub⟩ := exists_dual cs ω hω K htb
  have hqa_fix : hPrime cs g d qa = qa :=
    fixed_vk_part cs ω hω K g hg d hdK hmap ha hua hqa (sub_add_cancel (ω ta) qa)
  have hsumy : (ω tb - qb) + CoxeterSystem.geometricRepresentation cs y qb =
      CoxeterSystem.geometricRepresentation cs y (ω tb) := by
    calc
      (ω tb - qb) + CoxeterSystem.geometricRepresentation cs y qb
          = CoxeterSystem.geometricRepresentation cs y (ω tb - qb) +
              CoxeterSystem.geometricRepresentation cs y qb := by
            rw [parabolic_fixes_U cs ω hω K hy hub]
      _ = CoxeterSystem.geometricRepresentation cs y ((ω tb - qb) + qb) := by
            rw [← LinearMap.map_add]
      _ = CoxeterSystem.geometricRepresentation cs y (ω tb) := by
            rw [sub_add_cancel]
  have hyb : hPrime cs g d (CoxeterSystem.geometricRepresentation cs y qb) =
      CoxeterSystem.geometricRepresentation cs y qb :=
    fixed_vk_part cs ω hω K g hg d hdK hmap hb hub
      (parabolic_preserves_vk cs hy hqb) hsumy
  let FixK : Submodule ℝ (B →₀ ℝ) :=
    LinearMap.ker (hPrime cs g d - LinearMap.id) ⊓ VK K
  have hfix' : Module.finrank ℝ (LinearMap.ker
      ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) -
        LinearMap.id)) = Kᶜ.card + 1 := by
    simpa [hPrime] using hfix
  have hrank : Module.finrank ℝ FixK = 1 := by
    simpa [FixK, hPrime, VK] using
      ridge_finrank_fix_inf cs ω hω K g hg d hdK hmap hfix'
  have hqa_mem : qa ∈ FixK := by
    refine Submodule.mem_inf.mpr ⟨?_, hqa⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hqa_fix
  have hyb_mem : CoxeterSystem.geometricRepresentation cs y qb ∈ FixK := by
    refine Submodule.mem_inf.mpr ⟨?_, parabolic_preserves_vk cs hy hqb⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hyb
  have hqa0 : qa ≠ 0 := dual_ne_zero K hta hpaira
  have hspan : Submodule.span ℝ {qa} = FixK := by
    have hle : Submodule.span ℝ {qa} ≤ FixK := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hqa_mem
    have hfin : Module.finrank ℝ (Submodule.span ℝ {qa}) = Module.finrank ℝ FixK := by
      rw [finrank_span_singleton hqa0, hrank]
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  have hline : CoxeterSystem.geometricRepresentation cs y qb ∈ Submodule.span ℝ {qa} := by
    rw [hspan]
    exact hyb_mem
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hline
  have hμ0 : μ ≠ 0 := by
    intro hzero
    have h0 : CoxeterSystem.geometricRepresentation cs y qb = 0 := by
      rw [← hμ, hzero, zero_smul]
    have hqb0 : qb = 0 :=
      Glue.geometricRepresentation_apply_injective cs y (by rw [h0, map_zero])
    exact dual_ne_zero K htb hpairb hqb0
  have hμneg : μ < 0 := by
    by_contra hnot
    have hμge : 0 ≤ μ := le_of_not_gt hnot
    have hdomz : ∀ j ∈ (K : Set B),
        0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) qb := by
      intro j hj
      rw [hpairb j (Finset.mem_coe.mp hj)]
      by_cases hjt : j = tb
      · rw [ite_eq_left hjt]
        exact zero_le_one
      · rw [ite_eq_right hjt]
    have hdomimg : ∀ j ∈ (K : Set B),
        0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j)
          (CoxeterSystem.geometricRepresentation cs y qb) := by
      intro j hj
      rw [← hμ]
      have hsm : CoxeterMatrix.geometricForm M (simpleRoot j) (μ • qa) =
          μ * CoxeterMatrix.geometricForm M (simpleRoot j) qa := by
        rw [map_smul, smul_eq_mul]
      rw [hsm, hpaira j (Finset.mem_coe.mp hj)]
      by_cases hja : j = ta
      · rw [ite_eq_left hja, mul_one]
        exact hμge
      · rw [ite_eq_right hja, mul_zero]
    have hy13 : y ∈ F13.parabolic cs (K : Set B) := by
      simpa [F2.parabolic, F13.parabolic] using hy
    have heq : CoxeterSystem.geometricRepresentation cs y qb = qb :=
      F13.Dom.eq_of_dom cs (K : Set B) qb hdomz (cs.length y) y rfl hy13 hdomimg
    have hqb_eq : qb = μ • qa := by
      rw [← heq, hμ]
    have hpair_tb : CoxeterMatrix.geometricForm M (simpleRoot tb) qb = 1 := by
      simpa using hpairb tb htb
    have hpair_mu : CoxeterMatrix.geometricForm M (simpleRoot tb) (μ • qa) =
        μ * (if tb = ta then 1 else 0) := by
      rw [map_smul, smul_eq_mul, hpaira tb htb]
    rw [hqb_eq, hpair_mu] at hpair_tb
    have htbta : tb = ta := by
      by_contra hne
      rw [ite_eq_right hne, mul_zero] at hpair_tb
      exact one_ne_zero hpair_tb.symm
    have hμ1 : μ = 1 := by
      rw [htbta, ite_eq_left rfl, mul_one] at hpair_tb
      exact hpair_tb
    have hsame : CoxeterSystem.geometricRepresentation cs y (ω tb) = ω ta := by
      calc
        CoxeterSystem.geometricRepresentation cs y (ω tb)
            = CoxeterSystem.geometricRepresentation cs y ((ω tb - qb) + qb) := by
              rw [sub_add_cancel]
        _ = CoxeterSystem.geometricRepresentation cs y (ω tb - qb) +
              CoxeterSystem.geometricRepresentation cs y qb := by
              rw [LinearMap.map_add]
        _ = (ω tb - qb) + CoxeterSystem.geometricRepresentation cs y qb := by
              rw [parabolic_fixes_U cs ω hω K hy hub]
        _ = (ω tb - qb) + qb := by
              rw [heq]
        _ = ω tb := by
              rw [sub_add_cancel]
        _ = ω ta := by
              rw [htbta]
    exact hab hsame
  exact ⟨qa, qb, μ, hqa, hqb, hpaira, hpairb, hμ, hμneg⟩

/-- The connected component of `a` in the Coxeter graph induced on `K`. `M` is explicit: it is used
only in the value, so Lean cannot infer it. -/
noncomputable def componentIn (M : CoxeterMatrix B) (K : Finset B) (a : B) (ha : a ∈ K) :
    Finset B := by
  classical
  exact (Finset.univ.filter (fun j : {i // i ∈ (K : Set B)} =>
      ((F16.coxeterGraph M).induce (K : Set B)).Reachable ⟨a, Finset.mem_coe.mpr ha⟩ j)).map
    ⟨Subtype.val, Subtype.val_injective⟩

lemma mem_componentIn (M : CoxeterMatrix B) {K : Finset B} {a : B} (ha : a ∈ K) {j : B} :
    j ∈ componentIn M K a ha ↔ ∃ hj : j ∈ K,
      ((F16.coxeterGraph M).induce (K : Set B)).Reachable
        ⟨a, Finset.mem_coe.mpr ha⟩ ⟨j, Finset.mem_coe.mpr hj⟩ := by
  classical
  unfold componentIn
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    exact ⟨Finset.mem_coe.mp x.2, hx.2⟩
  · rintro ⟨hj, hreach⟩
    refine ⟨⟨j, Finset.mem_coe.mpr hj⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hreach⟩

lemma componentIn_subset (M : CoxeterMatrix B) {K : Finset B} {a : B} (ha : a ∈ K) :
    componentIn M K a ha ⊆ K := by
  intro j hj
  exact ((mem_componentIn M ha).1 hj).1

lemma mem_componentIn_self (M : CoxeterMatrix B) {K : Finset B} {a : B} (ha : a ∈ K) :
    a ∈ componentIn M K a ha := by
  rw [mem_componentIn M ha]
  exact ⟨ha, SimpleGraph.Reachable.refl _⟩

lemma componentIn_connected (M : CoxeterMatrix B) {K : Finset B} {a : B} (ha : a ∈ K) :
    ((F16.coxeterGraph M).induce (componentIn M K a ha : Set B)).Connected := by
  classical
  let Gk := (F16.coxeterGraph M).induce (K : Set B)
  let aK : {i // i ∈ (K : Set B)} := ⟨a, Finset.mem_coe.mpr ha⟩
  let c : Gk.ConnectedComponent := Gk.connectedComponentMk aK
  have hsupp : (Gk.induce c.supp).Connected :=
    (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp c).1
  let e : ((F16.coxeterGraph M).induce (componentIn M K a ha : Set B)) ≃g Gk.induce c.supp :=
    { toFun := fun u =>
        let jK : {i // i ∈ (K : Set B)} :=
          ⟨u.1, Finset.mem_coe.mpr ((componentIn_subset M ha) (Finset.mem_coe.mp u.2))⟩
        ⟨jK, by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          obtain ⟨_, hreach⟩ := (mem_componentIn M ha).1 (Finset.mem_coe.mp u.2)
          exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm⟩
      invFun := fun x =>
        ⟨x.1.1, by
          rw [Finset.mem_coe, mem_componentIn M ha]
          refine ⟨Finset.mem_coe.mp x.1.2, ?_⟩
          have hx : Gk.connectedComponentMk x.1 = c :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff c x.1).1 x.2
          exact ((SimpleGraph.ConnectedComponent.eq).1 hx).symm⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := by
        intro u v
        simp only [SimpleGraph.induce_adj, Gk]
        rfl }
  exact (SimpleGraph.Iso.connected_iff e).mpr hsupp

lemma coxeterGraph_adj_iff (i j : B) :
    (F16.coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  simpa [F13.Glue.coxeterGraph_eq_F9, Glue.coxeterGraph_eq_F9] using
    F13.Glue.coxeterGraph_adj_iff M i j

lemma form_simple_off_edge {i j : B} (hM : M i j = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, hM]
  have hcast : Real.pi / ↑(2 : ℕ) = Real.pi / 2 := by
    congr 1
  rw [hcast, Real.cos_pi_div_two, neg_zero]

lemma not_adj_off_component (M : CoxeterMatrix B) {K : Finset B} {a i j : B} (ha : a ∈ K)
    (hi : i ∈ componentIn M K a ha) (hj : j ∈ K) (hjC : j ∉ componentIn M K a ha) :
    ¬ (F16.coxeterGraph M).Adj i j := by
  intro hadj
  have hiK : i ∈ K := componentIn_subset M ha hi
  have hreach_i := ((mem_componentIn M ha).1 hi).2
  have hadjG : ((F16.coxeterGraph M).induce (K : Set B)).Adj
      ⟨i, Finset.mem_coe.mpr hiK⟩ ⟨j, Finset.mem_coe.mpr hj⟩ := by
    simpa [SimpleGraph.induce_adj] using hadj
  exact hjC ((mem_componentIn M ha).2 ⟨hj, hreach_i.trans hadjG.reachable⟩)

lemma form_simple_on_vk {i : B} (S : Finset B)
    (hoff : ∀ j ∈ S, CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0)
    {v : B →₀ ℝ} (hv : v ∈ VK S) :
    CoxeterMatrix.geometricForm M (simpleRoot i) v = 0 := by
  refine Submodule.span_induction
      (p := fun y _ => CoxeterMatrix.geometricForm M (simpleRoot i) y = 0)
      ?mem ?zero ?add ?smul hv
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := hy
    exact hoff j (Finset.mem_coe.mp hj)
  · rw [map_zero]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

/-- The dual of `t` is supported on the component of `t`: other components are orthogonal. -/
lemma dual_mem_component (cs : CoxeterSystem M W) (K : Finset B) {t : B} (ht : t ∈ K)
    {q : B →₀ ℝ} (hq : q ∈ VK K)
    (hpair : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) q = if k = t then 1 else 0) :
    q ∈ VK (componentIn M K t ht) := by
  let C := componentIn M K t ht
  have hCsub : C ⊆ K := componentIn_subset M ht
  have htC : t ∈ C := mem_componentIn_self M ht
  let qC := q.filter (fun i => i ∈ C)
  let qR := q.filter (fun i => i ∉ C)
  have hsum : qC + qR = q := Finsupp.filter_add_filter_not q (fun i => i ∈ C)
  have hcross {i j : B} (hi : i ∈ C) (hj : j ∈ K) (hjC : j ∉ C) :
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
    have hne : i ≠ j := fun h => hjC (h ▸ hi)
    have hnadj : ¬ (F16.coxeterGraph M).Adj i j := not_adj_off_component M ht hi hj hjC
    have hM : M i j = 2 := by
      by_contra h
      exact hnadj ((coxeterGraph_adj_iff i j).2 ⟨hne, h⟩)
    exact form_simple_off_edge hM
  have hqC_mem : qC ∈ VK C := by
    rw [mem_vk_iff]
    intro i hi
    rw [Finsupp.filter_apply, ite_eq_right hi]
  have hqR_mem : qR ∈ VK (K \ C) := by
    rw [mem_vk_iff]
    intro i hi
    have hi' : i ∉ K ∨ i ∈ C := by
      rw [Finset.mem_sdiff, not_and_or, not_not] at hi
      exact hi
    rw [Finsupp.filter_apply]
    cases hi' with
    | inl hiK =>
      rw [(mem_vk_iff K).1 hq i hiK]
      simp
    | inr hiC =>
      rw [ite_eq_right (by simpa using hiC)]
  have hqR_K : qR ∈ VK K := by
    rw [mem_vk_iff]
    intro i hi
    rw [Finsupp.filter_apply, (mem_vk_iff K).1 hq i hi]
    simp
  have horth : ∀ k, k ∈ (K : Set B) →
      CoxeterMatrix.geometricForm M (simpleRoot k) qR = 0 := by
    intro k hk
    have hkK : k ∈ K := Finset.mem_coe.mp hk
    by_cases hkC : k ∈ C
    · exact form_simple_on_vk (K \ C)
        (fun j hj => by
          have hj' := Finset.mem_sdiff.mp hj
          exact hcross hkC hj'.1 hj'.2)
        hqR_mem
    · have hpair0 : CoxeterMatrix.geometricForm M (simpleRoot k) q = 0 := by
        have hkt : k ≠ t := by
          intro hkt
          apply hkC
          simpa [hkt] using htC
        rw [hpair k hkK, ite_eq_right hkt]
      have hqC0 : CoxeterMatrix.geometricForm M (simpleRoot k) qC = 0 :=
        form_simple_on_vk C (fun j hj => by
          rw [Glue.geometricForm_comm]
          exact hcross hj hkK hkC) hqC_mem
      have hsplit : CoxeterMatrix.geometricForm M (simpleRoot k) q =
          CoxeterMatrix.geometricForm M (simpleRoot k) qC +
            CoxeterMatrix.geometricForm M (simpleRoot k) qR := by
        rw [← hsum, map_add]
      rw [hpair0, hqC0, zero_add] at hsplit
      exact hsplit.symm
  have hB : CoxeterMatrix.geometricForm M qR qR = 0 :=
    form_self_zero_of_vk_orth K hqR_K horth
  have hqR0 : qR = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hB.symm ▸ Glue.geometricForm_pos cs qR hne)
  have hqC : q = qC := by
    rw [← hsum, hqR0, add_zero]
  rw [hqC]
  exact hqC_mem

lemma form_off_component (M : CoxeterMatrix B) {K : Finset B} {a i j : B} (ha : a ∈ K)
    (hi : i ∈ componentIn M K a ha) (hj : j ∈ K) (hjC : j ∉ componentIn M K a ha) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  have hne : i ≠ j := fun h => hjC (h ▸ hi)
  have hnadj : ¬ (F16.coxeterGraph M).Adj i j := not_adj_off_component M ha hi hj hjC
  have hM : M i j = 2 := by
    by_contra h
    exact hnadj ((coxeterGraph_adj_iff i j).2 ⟨hne, h⟩)
  exact form_simple_off_edge hM

lemma componentIn_eq_of_mem (M : CoxeterMatrix B) {K : Finset B} {a b : B} (ha : a ∈ K)
    (hb : b ∈ K) (h : b ∈ componentIn M K a ha) :
    componentIn M K a ha = componentIn M K b hb := by
  ext j
  rw [mem_componentIn M ha, mem_componentIn M hb]
  constructor
  · rintro ⟨hj, hreach⟩
    exact ⟨hj, (((mem_componentIn M ha).1 h).2).symm.trans hreach⟩
  · rintro ⟨hj, hreach⟩
    exact ⟨hj, (((mem_componentIn M ha).1 h).2).trans hreach⟩

lemma componentIn_disjoint (M : CoxeterMatrix B) {K : Finset B} {a b : B} (ha : a ∈ K)
    (hb : b ∈ K) (h : b ∉ componentIn M K a ha) :
    Disjoint (componentIn M K a ha) (componentIn M K b hb) := by
  rw [Finset.disjoint_left]
  intro j hj hjb
  apply h
  have hja := ((mem_componentIn M ha).1 hj).2
  have hjb' := ((mem_componentIn M hb).1 hjb).2
  exact (mem_componentIn M ha).2 ⟨hb, hja.trans hjb'.symm⟩

lemma vk_disjoint_of_disjoint {C D : Finset B} (h : Disjoint C D) : Disjoint (VK C) (VK D) := by
  rw [Submodule.disjoint_def]
  intro x hxC hxD
  rw [mem_vk_iff] at hxC hxD
  ext i
  by_cases hi : i ∈ C
  · exact hxD i (Finset.disjoint_left.mp h hi)
  · exact hxC i hi

lemma simple_preserves_component (cs : CoxeterSystem M W) (K C : Finset B) (hC : C ⊆ K)
    (hoff : ∀ i ∈ K, i ∉ C → ∀ j ∈ C,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0)
    {i : B} (hi : i ∈ K) {v : B →₀ ℝ} (hv : v ∈ VK C) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v ∈ VK C := by
  by_cases hic : i ∈ C
  · exact simple_preserves_vk cs hic hv
  · rw [Glue.geometricRepresentation_simple_apply,
      form_simple_on_vk C (fun j hj => hoff i hi hic j hj) hv,
      mul_zero, zero_smul, sub_zero]
    exact hv

lemma word_preserves_component (cs : CoxeterSystem M W) (K C : Finset B) (hC : C ⊆ K)
    (hoff : ∀ i ∈ K, i ∉ C → ∀ j ∈ C,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0)
    (l : List B) (hl : ∀ i ∈ l, i ∈ (K : Set B)) :
    ∀ v : B →₀ ℝ, v ∈ VK C →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v ∈ VK C := by
  induction l with
  | nil =>
    intro v hv
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
    exact hv
  | cons j l ih =>
    intro v hv
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply]
    have hj : j ∈ K := by
      simpa [Finset.mem_coe] using hl j List.mem_cons_self
    exact simple_preserves_component cs K C hC hoff hj
      (ih (fun i hi => hl i (List.mem_cons_of_mem j hi)) v hv)

lemma parabolic_preserves_component (cs : CoxeterSystem M W) (K C : Finset B) (hC : C ⊆ K)
    (hoff : ∀ i ∈ K, i ∉ C → ∀ j ∈ C,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0)
    {w : W} (hw : w ∈ F2.parabolic cs (K : Set B)) {v : B →₀ ℝ} (hv : v ∈ VK C) :
    CoxeterSystem.geometricRepresentation cs w v ∈ VK C := by
  have hw' : w ∈ F16.parabolic cs (K : Set B) := by
    simpa [F2.parabolic, F16.parabolic] using hw
  obtain ⟨l, hl, rfl⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hw'
  exact word_preserves_component cs K C hC hoff l hl v hv

/-- `tb` lies in the component of `ta`: `σ(y) q_tb = μ q_ta` meets both component spaces. -/
lemma tb_mem_component (cs : CoxeterSystem M W) (K : Finset B) (ta tb : B) (hta : ta ∈ K)
    (htb : tb ∈ K) (y : W) (hy : y ∈ F2.parabolic cs (K : Set B))
    (qa qb : B →₀ ℝ) (hqa : qa ∈ VK K) (hqb : qb ∈ VK K)
    (hpaira : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) qa = if k = ta then 1 else 0)
    (hpairb : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) qb = if k = tb then 1 else 0)
    (μ : ℝ) (hμ : μ • qa = CoxeterSystem.geometricRepresentation cs y qb) :
    tb ∈ componentIn M K ta hta := by
  let Ca := componentIn M K ta hta
  let Cb := componentIn M K tb htb
  have hCa : Ca ⊆ K := componentIn_subset M hta
  have hCb : Cb ⊆ K := componentIn_subset M htb
  have hqaC : qa ∈ VK Ca := dual_mem_component cs K hta hqa hpaira
  have hqbC : qb ∈ VK Cb := dual_mem_component cs K htb hqb hpairb
  have hoffa : ∀ i ∈ K, i ∉ Ca → ∀ j ∈ Ca,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
    intro i hi hiC j hj
    rw [Glue.geometricForm_comm]
    exact form_off_component M hta hj hi hiC
  have hoffb : ∀ i ∈ K, i ∉ Cb → ∀ j ∈ Cb,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
    intro i hi hiC j hj
    rw [Glue.geometricForm_comm]
    exact form_off_component M htb hj hi hiC
  have hyb : CoxeterSystem.geometricRepresentation cs y qb ∈ VK Cb :=
    parabolic_preserves_component cs K Cb hCb hoffb hy hqbC
  have hya : CoxeterSystem.geometricRepresentation cs y qb ∈ VK Ca := by
    rw [← hμ]
    exact Submodule.smul_mem _ μ hqaC
  have hne : CoxeterSystem.geometricRepresentation cs y qb ≠ 0 := by
    intro h0
    have hqb0 : qb = 0 :=
      Glue.geometricRepresentation_apply_injective cs y (by rw [h0, map_zero])
    exact dual_ne_zero K htb hpairb hqb0
  by_contra hnot
  have hdisj : Disjoint (VK Ca) (VK Cb) :=
    vk_disjoint_of_disjoint (componentIn_disjoint M hta htb hnot)
  exact hne ((Submodule.disjoint_def.mp hdisj) _ hya hyb)

lemma vk_mono {C K : Finset B} (h : C ⊆ K) : VK C ≤ VK K := by
  refine Submodule.span_mono ?_
  intro v hv
  obtain ⟨i, hi, rfl⟩ := hv
  exact ⟨i, h (Finset.mem_coe.mp hi), rfl⟩

lemma mapDomain_mem_image_vk (d : Equiv.Perm B) (C : Finset B) {v : B →₀ ℝ} (hv : v ∈ VK C) :
    Finsupp.mapDomain d v ∈ VK (Finset.image d C) := by
  rw [mem_vk_iff] at hv ⊢
  intro j hj
  rw [Finsupp.mapDomain_equiv_apply]
  have hsym : d.symm j ∉ C := by
    intro hmem
    exact hj (Finset.mem_image.mpr ⟨d.symm j, hmem, Equiv.apply_symm_apply d j⟩)
  exact hv _ hsym

lemma d_symm_fixes_compl (K : Finset B) (d : Equiv.Perm B) (hdK : ∀ i, i ∉ K → d i = i)
    {i : B} (hi : i ∉ K) : d.symm i = i := by
  calc
    d.symm i = d.symm (d i) := congrArg d.symm (hdK i hi).symm
    _ = i := Equiv.symm_apply_apply d i

lemma coxeterGraph_adj_d (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) (i j : B) :
    (F16.coxeterGraph M).Adj (d i) (d j) ↔ (F16.coxeterGraph M).Adj i j := by
  rw [coxeterGraph_adj_iff, coxeterGraph_adj_iff]
  constructor
  · rintro ⟨hne, hM⟩
    refine ⟨fun h => hne (congrArg d h), ?_⟩
    intro h2
    exact hM ((hd i j).symm ▸ h2)
  · rintro ⟨hne, hM⟩
    refine ⟨fun h => hne (d.injective h), ?_⟩
    intro h2
    exact hM (hd i j ▸ h2)

/-- `d` is an automorphism of the Coxeter graph induced on `K`. -/
def induce_perm (M : CoxeterMatrix B) (K : Finset B) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (hdK : ∀ i, i ∉ K → d i = i) :
    ((F16.coxeterGraph M).induce (K : Set B)) ≃g
      ((F16.coxeterGraph M).induce (K : Set B)) where
  toFun x := ⟨d x.1, Finset.mem_coe.mpr (d_maps_K K d hdK (Finset.mem_coe.mp x.2))⟩
  invFun x := ⟨d.symm x.1, Finset.mem_coe.mpr
    (d_maps_K K d.symm (fun i hi => d_symm_fixes_compl K d hdK hi) (Finset.mem_coe.mp x.2))⟩
  left_inv x := Subtype.ext (Equiv.symm_apply_apply d x.1)
  right_inv x := Subtype.ext (Equiv.apply_symm_apply d x.1)
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.induce_adj]
    exact coxeterGraph_adj_d d hd u.1 v.1

lemma mem_componentIn_map (M : CoxeterMatrix B) (K : Finset B) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (hdK : ∀ i, i ∉ K → d i = i)
    {a j : B} (ha : a ∈ K) (hj : j ∈ componentIn M K a ha) :
    d j ∈ componentIn M K (d a) (d_maps_K K d hdK ha) := by
  obtain ⟨hjK, hreach⟩ := (mem_componentIn M ha).1 hj
  rw [mem_componentIn]
  refine ⟨d_maps_K K d hdK hjK, ?_⟩
  let e := induce_perm M K d hd hdK
  exact (SimpleGraph.Iso.reachable_iff (φ := e)
    (u := ⟨a, Finset.mem_coe.mpr ha⟩) (v := ⟨j, Finset.mem_coe.mpr hjK⟩)).2 hreach

lemma d_symm_preserves (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) :
    ∀ i j, M (d.symm i) (d.symm j) = M i j := by
  intro i j
  simpa [Equiv.apply_symm_apply] using (hd (d.symm i) (d.symm j)).symm

lemma image_componentIn (M : CoxeterMatrix B) (K : Finset B) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (hdK : ∀ i, i ∉ K → d i = i) {a : B} (ha : a ∈ K) :
    Finset.image d (componentIn M K a ha) =
      componentIn M K (d a) (d_maps_K K d hdK ha) := by
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact mem_componentIn_map M K d hd hdK ha hi
  · intro hj
    have hmem := mem_componentIn_map M K d.symm (d_symm_preserves d hd)
      (fun i hi => d_symm_fixes_compl K d hdK hi) (d_maps_K K d hdK ha) hj
    have hmem' : d.symm j ∈ componentIn M K a ha := by
      obtain ⟨hjK, hreach⟩ := (mem_componentIn _ _).1 hmem
      rw [mem_componentIn]
      refine ⟨hjK, ?_⟩
      simpa [Equiv.symm_apply_apply] using hreach
    exact Finset.mem_image.mpr ⟨d.symm j, hmem', Equiv.apply_symm_apply d j⟩

lemma w0_mem_component_parabolic (cs : CoxeterSystem M W) (C : Finset B) :
    F16.longest cs (C : Set B) ∈ F2.parabolic cs (C : Set B) := by
  have hfin : Finite (F13.parabolic cs (C : Set B)) :=
    F13.Glue.finite_parabolic cs (C : Set B)
  simpa [F2.parabolic, F13.parabolic, F13.Glue.longest_eq_F9, Glue.longest_eq_F9] using
    (F13.Glue.longest_spec cs (C : Set B) hfin).1

lemma w0_mem_parabolic_of_subset (cs : CoxeterSystem M W) {C K : Finset B} (h : C ⊆ K) :
    F16.longest cs (C : Set B) ∈ F2.parabolic cs (K : Set B) := by
  have hw : F16.longest cs (C : Set B) ∈ F13.parabolic cs (C : Set B) := by
    simpa [F2.parabolic, F13.parabolic] using w0_mem_component_parabolic cs C
  have hsub : (C : Set B) ⊆ (K : Set B) := fun i hi => h (Finset.mem_coe.mp hi)
  have hwK : F16.longest cs (C : Set B) ∈ F13.parabolic cs (K : Set B) :=
    F13.Glue.parabolic_mono cs hsub hw
  simpa [F2.parabolic, F13.parabolic] using hwK

lemma w0_mul_self (cs : CoxeterSystem M W) (C : Finset B) :
    F16.longest cs (C : Set B) * F16.longest cs (C : Set B) = 1 := by
  have hfin : Finite (F13.parabolic cs (C : Set B)) :=
    F13.Glue.finite_parabolic cs (C : Set B)
  simpa [F13.Glue.longest_eq_F9, Glue.longest_eq_F9] using
    F13.Glue.longest_mul_self cs (C : Set B) hfin

lemma longest_neg_simpleRoot (cs : CoxeterSystem M W) (C : Finset B) {i : B} (hi : i ∈ C) :
    CoxeterSystem.geometricRepresentation cs (F16.longest cs (C : Set B)) (simpleRoot i) =
      -simpleRoot (F16.opp cs (C : Set B) i) := by
  have hfin : Finite (F13.parabolic cs (C : Set B)) :=
    F13.Glue.finite_parabolic cs (C : Set B)
  exact (F13.longest_simpleRoot_parabolic cs (C : Set B) hfin
    (by simpa [Finset.mem_coe] using hi)).2

lemma opp_mem (cs : CoxeterSystem M W) (C : Finset B) {i : B} (hi : i ∈ C) :
    F16.opp cs (C : Set B) i ∈ C := by
  have hfin : Finite (F13.parabolic cs (C : Set B)) :=
    F13.Glue.finite_parabolic cs (C : Set B)
  simpa [Finset.mem_coe, F13.Glue.opp_eq_F9, Glue.opp_eq_F9] using
    (F13.longest_simpleRoot_parabolic cs (C : Set B) hfin
      (by simpa [Finset.mem_coe] using hi)).1

lemma opp_apply_apply (cs : CoxeterSystem M W) (C : Finset B) {i : B} (hi : i ∈ C) :
    F16.opp cs (C : Set B) (F16.opp cs (C : Set B) i) = i := by
  have hfin : Finite (F13.parabolic cs (C : Set B)) :=
    F13.Glue.finite_parabolic cs (C : Set B)
  simpa [F13.Glue.opp_eq_F9, Glue.opp_eq_F9] using
    (F13.Glue.opp_spec cs (C : Set B) hfin).2.1 i (by simpa [Finset.mem_coe] using hi)

/-- Two duals of the same node agree: their difference is orthogonal to every simple root of `K`. -/
lemma dual_unique (cs : CoxeterSystem M W) (K : Finset B) {t : B} (ht : t ∈ K)
    {q q' : B →₀ ℝ} (hq : q ∈ VK K) (hq' : q' ∈ VK K)
    (hpair : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) q = if k = t then 1 else 0)
    (hpair' : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) q' = if k = t then 1 else 0) : q = q' := by
  have hz : q - q' ∈ VK K := Submodule.sub_mem _ hq hq'
  have horth : ∀ k, k ∈ (K : Set B) →
      CoxeterMatrix.geometricForm M (simpleRoot k) (q - q') = 0 := by
    intro k hk
    rw [map_sub, hpair k (Finset.mem_coe.mp hk), hpair' k (Finset.mem_coe.mp hk), sub_self]
  have hB := form_self_zero_of_vk_orth K hz horth
  have hz0 : q - q' = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hB.symm ▸ Glue.geometricForm_pos cs (q - q') hne)
  exact sub_eq_zero.mp hz0

/-- The dual of a fixed fundamental weight is fixed. -/
lemma dual_is_fixed (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hdK : ∀ i, i ∉ K → d i = i) (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    {t : B} (ht : t ∈ K) (ha : hPrime cs g d (ω t) = ω t) {q : B →₀ ℝ} (hq : q ∈ VK K)
    (hpair : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) q = if k = t then 1 else 0) :
    hPrime cs g d q = q := by
  obtain ⟨q0, hq0, hpair0, hu0⟩ := exists_dual cs ω hω K ht
  have hfix0 := fixed_vk_part cs ω hω K g hg d hdK hmap ha hu0 hq0 (sub_add_cancel (ω t) q0)
  have hqeq : q0 = q := dual_unique cs K ht hq0 hq hpair0 hpair
  simpa [hqeq] using hfix0

/-- `σ(w₀(C))` sends the dual of `ι t` to the negative of the dual of `t`. -/
lemma longest_neg_dual (cs : CoxeterSystem M W) (K : Finset B) {a t : B} (ha : a ∈ K)
    (ht : t ∈ componentIn M K a ha) {q qι : B →₀ ℝ} (hq : q ∈ VK K)
    (hpair : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) q = if k = t then 1 else 0)
    (hqι : qι ∈ VK K)
    (hpairι : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) qι =
        if k = F16.opp cs ((componentIn M K a ha) : Set B) t then 1 else 0) :
    CoxeterSystem.geometricRepresentation cs (F16.longest cs ((componentIn M K a ha) : Set B)) qι =
      -q := by
  let C := componentIn M K a ha
  have hC : C ⊆ K := componentIn_subset M ha
  have htK : t ∈ K := hC ht
  have hfin : Finite (F13.parabolic cs (C : Set B)) := F13.Glue.finite_parabolic cs (C : Set B)
  let w0 := F16.longest cs (C : Set B)
  let ι := fun i : B => F16.opp cs (C : Set B) i
  have hιt : ι t ∈ C := opp_mem cs C ht
  have hιtK : ι t ∈ K := hC hιt
  have hqC : q ∈ VK C := by
    unfold C
    rw [componentIn_eq_of_mem M ha htK ht]
    exact dual_mem_component cs K htK hq hpair
  have hqιC : qι ∈ VK C := by
    unfold C
    rw [componentIn_eq_of_mem M ha hιtK hιt]
    exact dual_mem_component cs K hιtK hqι hpairι
  have hw0 : w0 ∈ F2.parabolic cs (K : Set B) := w0_mem_parabolic_of_subset cs hC
  have hoff : ∀ i ∈ K, i ∉ C → ∀ j ∈ C,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
    intro i hi hiC j hj
    rw [Glue.geometricForm_comm]
    exact form_off_component M ha hj hi hiC
  have hσq : CoxeterSystem.geometricRepresentation cs w0 qι ∈ VK C :=
    parabolic_preserves_component cs K C hC hoff hw0 hqιC
  let z := CoxeterSystem.geometricRepresentation cs w0 qι + q
  have hzK : z ∈ VK K :=
    Submodule.add_mem _ ((vk_mono hC) hσq) hq
  have horth : ∀ k, k ∈ (K : Set B) →
      CoxeterMatrix.geometricForm M (simpleRoot k) z = 0 := by
    intro k hk
    have hkK : k ∈ K := Finset.mem_coe.mp hk
    by_cases hkC : k ∈ C
    · have hback : CoxeterSystem.geometricRepresentation cs w0
          (CoxeterSystem.geometricRepresentation cs w0 (simpleRoot k)) = simpleRoot k := by
        rw [← Glue.geometricRepresentation_mul_apply, w0_mul_self cs C,
          Glue.geometricRepresentation_one_apply]
      have hmove : CoxeterMatrix.geometricForm M (simpleRoot k)
            (CoxeterSystem.geometricRepresentation cs w0 qι) =
          CoxeterMatrix.geometricForm M
            (CoxeterSystem.geometricRepresentation cs w0 (simpleRoot k)) qι := by
        calc
          CoxeterMatrix.geometricForm M (simpleRoot k)
                (CoxeterSystem.geometricRepresentation cs w0 qι)
              = CoxeterMatrix.geometricForm M
                  (CoxeterSystem.geometricRepresentation cs w0
                    (CoxeterSystem.geometricRepresentation cs w0 (simpleRoot k)))
                  (CoxeterSystem.geometricRepresentation cs w0 qι) := by rw [hback]
          _ = CoxeterMatrix.geometricForm M
                (CoxeterSystem.geometricRepresentation cs w0 (simpleRoot k)) qι :=
              Glue.geometricForm_geometricRepresentation cs w0 _ _
      have hsign : CoxeterMatrix.geometricForm M (-simpleRoot (ι k)) qι =
          -CoxeterMatrix.geometricForm M (simpleRoot (ι k)) qι := by
        simpa using congrFun (LinearMap.map_neg (CoxeterMatrix.geometricForm M)
          (simpleRoot (ι k))) qι
      have hiff : ι k = ι t ↔ k = t := by
        constructor
        · intro h
          calc
            k = ι (ι k) := (opp_apply_apply cs C hkC).symm
            _ = ι (ι t) := by rw [h]
            _ = t := opp_apply_apply cs C ht
        · exact congrArg ι
      have hleft : CoxeterMatrix.geometricForm M (simpleRoot k)
          (CoxeterSystem.geometricRepresentation cs w0 qι) =
          -(if k = t then 1 else 0) := by
        rw [hmove, longest_neg_simpleRoot cs C hkC, hsign,
          hpairι (ι k) (hC (opp_mem cs C hkC))]
        by_cases hkt : k = t
        · rw [ite_eq_left (congrArg ι hkt), ite_eq_left hkt]
        · have hιne : ι k ≠ ι t := fun h => hkt (hiff.mp h)
          rw [ite_eq_right hιne, ite_eq_right hkt]
      have hright : CoxeterMatrix.geometricForm M (simpleRoot k) q =
          if k = t then 1 else 0 := hpair k hkK
      rw [map_add, hleft, hright, neg_add_cancel]
    · have h1 : CoxeterMatrix.geometricForm M (simpleRoot k)
          (CoxeterSystem.geometricRepresentation cs w0 qι) = 0 :=
        form_simple_on_vk C (fun j hj => by
          rw [Glue.geometricForm_comm]
          exact form_off_component M ha hj hkK hkC) hσq
      have h2 : CoxeterMatrix.geometricForm M (simpleRoot k) q = 0 :=
        form_simple_on_vk C (fun j hj => by
          rw [Glue.geometricForm_comm]
          exact form_off_component M ha hj hkK hkC) hqC
      rw [map_add, h1, h2, add_zero]
  have hB := form_self_zero_of_vk_orth K hzK horth
  have hz0 : z = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hB.symm ▸ Glue.geometricForm_pos cs z hne)
  exact eq_neg_of_add_eq_zero_left hz0

/-- A fixed dual in `C` forces `d` to preserve `C`. -/
lemma image_eq_component (cs : CoxeterSystem M W) (K : Finset B) (g : W)
    (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (hdK : ∀ i, i ∉ K → d i = i)
    {ta : B} (hta : ta ∈ K) {qa : B →₀ ℝ} (hqa : qa ∈ VK K) (hqa0 : qa ≠ 0)
    (hfixq : hPrime cs g d qa = qa)
    (hpair : ∀ k, k ∈ K →
      CoxeterMatrix.geometricForm M (simpleRoot k) qa = if k = ta then 1 else 0) :
    Finset.image d (componentIn M K ta hta) = componentIn M K ta hta := by
  let C := componentIn M K ta hta
  have hqaC : qa ∈ VK C := dual_mem_component cs K hta hqa hpair
  have hda : d ta ∈ K := d_maps_K K d hdK hta
  have himg := image_componentIn M K d hd hdK hta
  have hσ : CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d qa) ∈
      VK (componentIn M K (d ta) hda) := by
    have hmapv : Finsupp.mapDomain d qa ∈ VK (componentIn M K (d ta) hda) := by
      rw [← himg]
      exact mapDomain_mem_image_vk d C hqaC
    have hCb : componentIn M K (d ta) hda ⊆ K := componentIn_subset M hda
    have hoff : ∀ i ∈ K, i ∉ componentIn M K (d ta) hda →
        ∀ j ∈ componentIn M K (d ta) hda,
        CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
      intro i hi hiC j hj
      rw [Glue.geometricForm_comm]
      exact form_off_component M hda hj hi hiC
    exact parabolic_preserves_component cs K _ hCb hoff hg hmapv
  have hprim : CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d qa) = qa := by
    simpa [hPrime] using hfixq
  have hqa2 : qa ∈ VK (componentIn M K (d ta) hda) := by
    rw [← hprim]
    exact hσ
  have hdaC : d ta ∈ C := by
    by_contra hnot
    have hdisj := vk_disjoint_of_disjoint (componentIn_disjoint M hta hda hnot)
    exact hqa0 ((Submodule.disjoint_def.mp hdisj) qa hqaC hqa2)
  rw [himg]
  exact (componentIn_eq_of_mem M hta hda hdaC).symm

/-- `|C|` is odd: `h'` is an isometry of `(V_C, B)` with a one-dimensional fixed space and no
eigenvalue `-1`. -/
lemma odd_card_of_component (cs : CoxeterSystem M W) (K C : Finset B) (hC : C ⊆ K) (g : W)
    (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (himg : Finset.image d C = C)
    (hoff : ∀ i ∈ K, i ∉ C → ∀ j ∈ C,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0)
    (qa : B →₀ ℝ) (hqaC : qa ∈ VK C) (hqa0 : qa ≠ 0) (hqaFix : hPrime cs g d qa = qa)
    (hspan : Submodule.span ℝ {qa} =
      LinearMap.ker (hPrime cs g d - LinearMap.id) ⊓ VK K)
    (hneg : ∀ x : B →₀ ℝ, hPrime cs g d x = -x → x = 0) : Odd C.card := by
  have hpres : ∀ v : B →₀ ℝ, v ∈ VK C → hPrime cs g d v ∈ VK C := by
    intro v hv
    have hv' : Finsupp.mapDomain d v ∈ VK C := by
      simpa [himg] using mapDomain_mem_image_vk d C hv
    dsimp [hPrime]
    exact parabolic_preserves_component cs K C hC hoff hg hv'
  let fC : VK C →ₗ[ℝ] VK C := (hPrime cs g d).restrict fun x hx => hpres x hx
  let Syn : Type := ↥(VK C)
  letI _iG : AddCommGroup Syn := inferInstance
  letI _iMod : Module ℝ Syn := inferInstance
  let core : InnerProductSpace.Core ℝ Syn :=
    { inner := fun x y => CoxeterMatrix.geometricForm M x.1 y.1
      conj_inner_symm := fun x y => by
        show (starRingEnd ℝ) (CoxeterMatrix.geometricForm M y.1 x.1) =
          CoxeterMatrix.geometricForm M x.1 y.1
        rw [conj_trivial]
        exact Glue.geometricForm_comm y.1 x.1
      re_inner_nonneg := fun x => by
        show 0 ≤ RCLike.re (CoxeterMatrix.geometricForm M x.1 x.1)
        rw [RCLike.re_to_real]
        by_cases hx0 : (x : B →₀ ℝ) = 0
        · rw [hx0]
          simp
        · exact le_of_lt (Glue.geometricForm_pos cs (x : B →₀ ℝ) hx0)
      add_left := fun x y z => by
        show CoxeterMatrix.geometricForm M (x + y).1 z.1 =
          CoxeterMatrix.geometricForm M x.1 z.1 + CoxeterMatrix.geometricForm M y.1 z.1
        rw [show ((x + y).1 = x.1 + y.1) by rfl]
        exact LinearMap.map_add₂ (CoxeterMatrix.geometricForm M) x.1 y.1 z.1
      smul_left := fun x y r => by
        show CoxeterMatrix.geometricForm M (r • x.1) y.1 =
          (starRingEnd ℝ) r * CoxeterMatrix.geometricForm M x.1 y.1
        rw [conj_trivial]
        exact LinearMap.map_smul₂ (CoxeterMatrix.geometricForm M) r x.1 y.1
      definite := fun x hx => by
        by_contra hne
        have hx0 : (x : B →₀ ℝ) ≠ 0 := fun h => hne (Subtype.ext h)
        exact (Glue.geometricForm_pos cs (x : B →₀ ℝ) hx0).ne' hx }
  letI _iN : NormedAddCommGroup Syn :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ Syn _ _ _ core
  letI _iI : InnerProductSpace ℝ Syn := InnerProductSpace.ofCore core.toCore
  haveI _iF : FiniteDimensional ℝ Syn := inferInstance
  let g0 : Syn →ₗ[ℝ] Syn := fC
  have hgform : ∀ u v : Syn,
      CoxeterMatrix.geometricForm M (g0 u).1 (g0 v).1 =
        CoxeterMatrix.geometricForm M u.1 v.1 := by
    intro u v
    have hu : (g0 u).1 = hPrime cs g d u.1 := by
      unfold g0
      exact LinearMap.coe_restrict_apply (fun x hx => hpres x hx) u
    have hv : (g0 v).1 = hPrime cs g d v.1 := by
      unfold g0
      exact LinearMap.coe_restrict_apply (fun x hx => hpres x hx) v
    rw [hu, hv, hPrime, LinearMap.comp_apply, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      Glue.geometricForm_geometricRepresentation]
    have happ :=
      DFunLike.congr_fun (DFunLike.congr_fun (form_mapDomain d hd) u.1) v.1
    rw [LinearMap.BilinForm.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply] at happ
    exact happ
  let g' : Syn →ₗᵢ[ℝ] Syn :=
    LinearMap.isometryOfInner g0 (fun u v => hgform u v)
  let qE : Syn := ⟨qa, hqaC⟩
  have hqE0 : qE ≠ 0 := fun h => hqa0 (congrArg Subtype.val h)
  have hker : LinearMap.ker (g0 - LinearMap.id) = Submodule.span ℝ {qE} := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
      have hxval : hPrime cs g d x.1 = x.1 := by
        have hcoe : (g0 x).1 = x.1 := congrArg Subtype.val hx
        unfold g0 at hcoe
        rw [LinearMap.coe_restrict_apply] at hcoe
        exact hcoe
      have hxFix : x.1 ∈ LinearMap.ker (hPrime cs g d - LinearMap.id) ⊓ VK K := by
        refine Submodule.mem_inf.mpr ⟨?_, vk_mono hC x.2⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        exact hxval
      rw [← hspan] at hxFix
      obtain ⟨μ, hμx⟩ := Submodule.mem_span_singleton.mp hxFix
      refine Submodule.mem_span_singleton.mpr ⟨μ, Subtype.ext ?_⟩
      rw [Submodule.coe_smul]
      simpa [qE] using hμx
    · intro hx
      obtain ⟨μ, hμx⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      have hfixE : g0 qE = qE := by
        apply Subtype.ext
        unfold g0
        rw [LinearMap.coe_restrict_apply]
        exact hqaFix
      rw [← hμx, map_smul, hfixE]
  have hfin1 : Module.finrank ℝ (LinearMap.ker (g'.toLinearMap - LinearMap.id)) = 1 := by
    rw [LinearMap.isometryOfInner_toLinearMap, hker, finrank_span_singleton hqE0]
  have hnegE : LinearMap.ker (g'.toLinearMap + LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.isometryOfInner_toLinearMap] at hx
    have hxneg : g0 x = -x := eq_neg_of_add_eq_zero_left hx
    have hxval : hPrime cs g d x.1 = -x.1 := by
      have hcoe : (g0 x).1 = (-x).1 := congrArg Subtype.val hxneg
      unfold g0 at hcoe
      rw [LinearMap.coe_restrict_apply, Submodule.coe_neg] at hcoe
      exact hcoe
    exact Subtype.ext (hneg x.1 hxval)
  have hodd : Odd (Module.finrank ℝ Syn) :=
    F9.Glue.odd_finrank_of_fix_one g' hfin1 hnegE
  have hcard : Module.finrank ℝ Syn = C.card := finrank_vk C
  simpa [hcard] using hodd

/-- their types lie in a connected `C ⊆ K` with `|C|` odd, and
`ι_C tb = ta`. -/
theorem ridge_opp (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B)) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (hdK : ∀ i, i ∉ K → d i = i)
    (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hneg : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d x) = -x → x = 0)
    (hfix : Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) =
      Kᶜ.card + 1)
    (ta tb : B) (hta : ta ∈ K) (htb : tb ∈ K) (y : W) (hy : y ∈ F2.parabolic cs (K : Set B))
    (ha : CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d (ω ta)) = ω ta)
    (hb : CoxeterSystem.geometricRepresentation cs g
        (Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs y (ω tb))) =
      CoxeterSystem.geometricRepresentation cs y (ω tb))
    (hab : CoxeterSystem.geometricRepresentation cs y (ω tb) ≠ ω ta) :
    ∃ C : Finset B, C ⊆ K ∧ ta ∈ C ∧ tb ∈ C ∧ ((F16.coxeterGraph M).induce (C : Set B)).Connected ∧
      Odd C.card ∧ F16.opp cs (C : Set B) tb = ta := by
  have hfix' : Module.finrank ℝ (LinearMap.ker (hPrime cs g d - LinearMap.id)) = Kᶜ.card + 1 := by
    simpa [hPrime] using hfix
  have ha' : hPrime cs g d (ω ta) = ω ta := by simpa [hPrime] using ha
  have hb' : hPrime cs g d (CoxeterSystem.geometricRepresentation cs y (ω tb)) =
      CoxeterSystem.geometricRepresentation cs y (ω tb) := by simpa [hPrime] using hb
  obtain ⟨qa, qb, μ, hqa, hqb, hpaira, hpairb, hμ, hμneg⟩ :=
    exists_neg_scalar cs ω hω K g hg d hdK hmap hfix' ta tb hta htb y hy ha' hb' hab
  have htbC : tb ∈ componentIn M K ta hta :=
    tb_mem_component cs K ta tb hta htb y hy qa qb hqa hqb hpaira hpairb μ hμ
  let C := componentIn M K ta hta
  have hC : C ⊆ K := componentIn_subset M hta
  have hqaFix : hPrime cs g d qa = qa := dual_is_fixed cs ω hω K g hg d hdK hmap hta ha' hqa hpaira
  have hqa0 : qa ≠ 0 := dual_ne_zero K hta hpaira
  let ι := fun i : B => F16.opp cs (C : Set B) i
  have hιtb : ι tb ∈ C := opp_mem cs C htbC
  have hιK : ι tb ∈ K := hC hιtb
  obtain ⟨qι, hqι, hpairι, _⟩ := exists_dual cs ω hω K hιK
  have hnegq : CoxeterSystem.geometricRepresentation cs (F16.longest cs (C : Set B)) qι = -qb :=
    longest_neg_dual cs K hta htbC hqb hpairb hqι hpairι
  let w0 := F16.longest cs (C : Set B)
  have hw0 : w0 ∈ F2.parabolic cs (K : Set B) := w0_mem_parabolic_of_subset cs hC
  have hyw : y * w0 ∈ F2.parabolic cs (K : Set B) := Subgroup.mul_mem _ hy hw0
  have hyw13 : y * w0 ∈ F13.parabolic cs (K : Set B) := by
    simpa [F2.parabolic, F13.parabolic] using hyw
  have hact : CoxeterSystem.geometricRepresentation cs (y * w0) qι = (-μ) • qa := by
    calc
      CoxeterSystem.geometricRepresentation cs (y * w0) qι
          = CoxeterSystem.geometricRepresentation cs y
              (CoxeterSystem.geometricRepresentation cs w0 qι) :=
            Glue.geometricRepresentation_mul_apply cs y w0 qι
      _ = CoxeterSystem.geometricRepresentation cs y (-qb) := by rw [hnegq]
      _ = -CoxeterSystem.geometricRepresentation cs y qb := by rw [map_neg]
      _ = -(μ • qa) := by rw [← hμ]
      _ = (-μ) • qa := by rw [neg_smul]
  have hdomz : ∀ j ∈ (K : Set B),
      0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) qι := by
    intro j hj
    rw [hpairι j (Finset.mem_coe.mp hj)]
    by_cases hjt : j = ι tb
    · rw [ite_eq_left hjt]
      exact zero_le_one
    · rw [ite_eq_right hjt]
  have hpos : 0 < -μ := neg_pos.mpr hμneg
  have hdomimg : ∀ j ∈ (K : Set B),
      0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs (y * w0) qι) := by
    intro j hj
    rw [hact, map_smul, smul_eq_mul, hpaira j (Finset.mem_coe.mp hj)]
    by_cases hja : j = ta
    · rw [ite_eq_left hja, mul_one]
      exact le_of_lt hpos
    · rw [ite_eq_right hja, mul_zero]
  have heqdom : CoxeterSystem.geometricRepresentation cs (y * w0) qι = qι :=
    F13.Dom.eq_of_dom cs (K : Set B) qι hdomz (cs.length (y * w0)) (y * w0) rfl hyw13 hdomimg
  have hvec : (-μ) • qa = qι := by rw [← hact, heqdom]
  have hpair1 : CoxeterMatrix.geometricForm M (simpleRoot (ι tb)) qι = 1 := by
    simpa using hpairι (ι tb) hιK
  have hpairL : CoxeterMatrix.geometricForm M (simpleRoot (ι tb)) ((-μ) • qa) =
      (-μ) * (if ι tb = ta then 1 else 0) := by
    rw [map_smul, smul_eq_mul, hpaira (ι tb) hιK]
  rw [hvec, hpair1] at hpairL
  have hopp : ι tb = ta := by
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at hpairL
    exact one_ne_zero hpairL
  have himg : Finset.image d C = C :=
    image_eq_component cs K g hg d hd hdK hta hqa hqa0 hqaFix hpaira
  have hoff : ∀ i ∈ K, i ∉ C → ∀ j ∈ C,
      CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
    intro i hi hiC j hj
    rw [Glue.geometricForm_comm]
    exact form_off_component M hta hj hi hiC
  let FixK : Submodule ℝ (B →₀ ℝ) :=
    LinearMap.ker (hPrime cs g d - LinearMap.id) ⊓ VK K
  have hrank : Module.finrank ℝ FixK = 1 := by
    simpa [FixK, hPrime, VK] using
      ridge_finrank_fix_inf cs ω hω K g hg d hdK hmap hfix'
  have hqaMem : qa ∈ FixK := by
    refine Submodule.mem_inf.mpr ⟨?_, hqa⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hqaFix
  have hspan : Submodule.span ℝ {qa} = FixK := by
    have hle : Submodule.span ℝ {qa} ≤ FixK := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hqaMem
    have hfin : Module.finrank ℝ (Submodule.span ℝ {qa}) = Module.finrank ℝ FixK := by
      rw [finrank_span_singleton hqa0, hrank]
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  have hneg' : ∀ x : B →₀ ℝ, hPrime cs g d x = -x → x = 0 := by
    intro x hx
    exact hneg x (by simpa [hPrime] using hx)
  have hodd : Odd C.card :=
    odd_card_of_component cs K C hC g hg d hd himg hoff qa
      (dual_mem_component cs K hta hqa hpaira) hqa0 hqaFix (by simpa [FixK] using hspan) hneg'
  exact ⟨C, hC, mem_componentIn_self M hta, htbC, componentIn_connected M hta, hodd, hopp⟩

/-- the two fixed rays have the same colour, for every bicolouring. -/
theorem ridge_colour_eq (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B))
    (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) (hdK : ∀ i, i ∉ K → d i = i)
    (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hneg : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d x) = -x → x = 0)
    (hfix : Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) =
      Kᶜ.card + 1)
    (ta tb : B) (hta : ta ∈ K) (htb : tb ∈ K) (y : W) (hy : y ∈ F2.parabolic cs (K : Set B))
    (ha : CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d (ω ta)) = ω ta)
    (hb : CoxeterSystem.geometricRepresentation cs g
        (Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs y (ω tb))) =
      CoxeterSystem.geometricRepresentation cs y (ω tb))
    (hab : CoxeterSystem.geometricRepresentation cs y (ω tb) ≠ ω ta) :
    χ.colour ta = χ.colour tb := by
  by_contra hne
  obtain ⟨C, _, _, htb, hconn, hodd, hopp⟩ :=
    ridge_opp cs ω hω K g hg d hd hdK hmap hneg hfix ta tb hta htb y hy ha hb hab
  let χ13 : F13.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hswap : F13.IsColourSwap χ13 C := by
    refine ⟨tb, htb, ?_⟩
    have hopp13 : F13.opp cs (C : Set B) tb = ta := by
      simpa [F13.Glue.opp_eq_F9, Glue.opp_eq_F9] using hopp
    simpa [hopp13] using hne
  have hconn13 : F13.IsConnectedOn M C := by
    simpa [F13.IsConnectedOn, F13.Glue.coxeterGraph_eq_F9, Glue.coxeterGraph_eq_F9] using hconn
  obtain ⟨r, f, hf⟩ := F13.oddHU cs χ13 C hconn13 hswap
  have hcard : C.card = 2 * r := by
    have hinj : Function.Injective f := hf.2.1
    have hrange : Set.range f = (C : Set B) := hf.2.2.1
    have hcoe : Fintype.card C = Fintype.card (C : Set B) :=
      Fintype.card_congr
        (Equiv.subtypeEquivRight fun a => (Finset.mem_coe (s := C) (a := a)).symm)
    have hrange_card : Fintype.card (C : Set B) = Fintype.card (Set.range f) :=
      Fintype.card_congr
        (Equiv.subtypeEquivRight fun a => (Set.ext_iff.mp hrange a).symm)
    have hfin : Fintype.card (Set.range f) = Fintype.card (Fin (2 * r)) :=
      (Fintype.card_congr (Equiv.ofInjective f hinj)).symm
    rw [← Fintype.card_coe, hcoe, hrange_card, hfin, Fintype.card_fin]
  exact (Nat.not_even_iff_odd.mpr hodd) (by rw [hcard]; exact even_two_mul r)

end Core

end HXT32
