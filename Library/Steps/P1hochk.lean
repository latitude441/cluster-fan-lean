/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The declarations on the Koszul signs, the multidegree indicators and the Koszul complex on subsets (the namespace `HochPort`) from the PaperLib library:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The PaperLib contributors.
Source: github.com/google-deepmind/formal-papers, file PaperLib/RingTheory/StanleyReisner/KoszulBetti.lean, commit 91adefe6461210c45db016e24d90cbff62062886.
Changed: the namespace, and only the declarations that are used are kept.
-/
module

public import Mathlib
public import Library.Steps.P1c63r
public import Library.Steps.P1c63rf
public import Library.Steps.Latfu

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1HOCHK

def UNIT_P1HOCHK : Prop := P1C63R.HOCHK

end P1HOCHK

namespace HochPort
open scoped BigOperators
section SignsAndIndicators
universe u
/-- Alternating Koszul sign `(-1)^|{x ∈ s | x < v}|` in `k` associated to `s : Finset V` and
`v : V` under a linear order on `V`. -/
def koszulFinsetSign (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) : k :=
  (-1 : k) ^ (s.filter (· < v)).card
/-- Definitional formula for `MvPolynomial.koszulFinsetSign`. -/
theorem koszulFinsetSign_def (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) :
    koszulFinsetSign k s v = (-1 : k) ^ (s.filter (· < v)).card := rfl
/-- Inserting `v` into `s` does not alter `{x ∈ s | x < v}`, hence preserves `koszulFinsetSign`. -/
@[simp, grind =]
theorem koszulFinsetSign_insert_self (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) :
    koszulFinsetSign k (insert v s) v = koszulFinsetSign k s v := by
  rw [koszulFinsetSign_def, koszulFinsetSign_def]; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hxv⟩ ↦ ⟨h.resolve_left hxv.ne, hxv⟩, fun ⟨h, hxv⟩ ↦ ⟨Or.inr h, hxv⟩⟩
/-- Erasing `v` from `s` does not alter `{x ∈ s | x < v}`, hence preserves `koszulFinsetSign`. -/
@[simp, grind =]
theorem koszulFinsetSign_erase_self (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) : koszulFinsetSign k (s.erase v) v = koszulFinsetSign k s v := by
  rw [koszulFinsetSign_def, koszulFinsetSign_def]; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hxv⟩ ↦ ⟨hx, hxv⟩, fun ⟨hx, hxv⟩ ↦ ⟨⟨hxv.ne, hx⟩, hxv⟩⟩
/-- Every `koszulFinsetSign` squares to `1`. -/
@[simp, grind =]
theorem koszulFinsetSign_mul_self (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) : koszulFinsetSign k s v * koszulFinsetSign k s v = 1 := by
  rw [koszulFinsetSign_def, ← pow_add, ← two_mul, pow_mul]; simp
private theorem koszulFinsetSign_insert_of_lt (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    {s : Finset V} {u v : V} (hu : u ∉ s) (huv : u < v) :
    koszulFinsetSign k (insert u s) v = -koszulFinsetSign k s v := by
  have hflt : (insert u s).filter (· < v) = insert u (s.filter (· < v)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxv⟩ ↦ hx.elim Or.inl fun hxs ↦ Or.inr ⟨hxs, hxv⟩,
      fun hx ↦ hx.elim (fun hxu ↦ ⟨Or.inl hxu, hxu ▸ huv⟩) fun ⟨hxs, hxv⟩ ↦ ⟨Or.inr hxs, hxv⟩⟩
  have hunot : u ∉ s.filter (· < v) := fun h ↦ hu (Finset.mem_filter.mp h).1
  rw [koszulFinsetSign_def, koszulFinsetSign_def, hflt, Finset.card_insert_of_notMem hunot,
    pow_succ, mul_neg_one]
private theorem koszulFinsetSign_insert_of_gt (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) {u v : V} (hvu : v < u) :
    koszulFinsetSign k (insert u s) v = koszulFinsetSign k s v := by
  have hflt : (insert u s).filter (· < v) = s.filter (· < v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxv⟩ ↦ ⟨hx.resolve_left fun hxu ↦ (hvu.trans (hxu ▸ hxv)).false, hxv⟩,
      fun ⟨hxs, hxv⟩ ↦ ⟨Or.inr hxs, hxv⟩⟩
  rw [koszulFinsetSign_def, koszulFinsetSign_def, hflt]
private theorem koszulFinsetSign_swap_neg (k : Type u) [CommRing k] {V : Type*} [LinearOrder V]
    {s : Finset V} {u v : V} (hu : u ∉ s) (huv : u < v) :
    koszulFinsetSign k s u * koszulFinsetSign k (insert u s) v =
      -(koszulFinsetSign k s v * koszulFinsetSign k (insert v s) u) := by
  rw [koszulFinsetSign_insert_of_lt k hu huv, koszulFinsetSign_insert_of_gt k s huv, mul_neg,
    mul_comm]
private theorem koszulFinsetSign_homotopy_cancel (k : Type u) [CommRing k] {V : Type*}
    [LinearOrder V] {s₀ : Finset V} {v₀ v : V} (hv₀ : v₀ ∉ s₀) (hv : v ∉ s₀) (hne : v ≠ v₀) :
    koszulFinsetSign k (insert v₀ s₀) v * koszulFinsetSign k (insert v s₀) v₀ +
      koszulFinsetSign k s₀ v₀ * koszulFinsetSign k s₀ v = 0 := by
  rcases lt_trichotomy v₀ v with hlt | rfl | hgt
  · rw [koszulFinsetSign_insert_of_lt k hv₀ hlt, koszulFinsetSign_insert_of_gt k s₀ hlt,
      neg_mul, mul_comm (koszulFinsetSign k s₀ v), neg_add_cancel]
  · exact absurd rfl hne
  · rw [koszulFinsetSign_insert_of_gt k s₀ hgt, koszulFinsetSign_insert_of_lt k hv hgt,
      mul_neg, mul_comm (koszulFinsetSign k s₀ v), neg_add_cancel]
/-- Squarefree multidegree indicator `∑ u ∈ s, Finsupp.single u 1 : V →₀ ℕ` of `s : Finset V`. -/
noncomputable def koszulMultidegreeIndicator {V : Type*} (s : Finset V) : V →₀ ℕ :=
  ∑ u ∈ s, Finsupp.single u 1
/-- Definitional formula for `MvPolynomial.koszulMultidegreeIndicator`. -/
theorem koszulMultidegreeIndicator_def {V : Type*} (s : Finset V) :
    koszulMultidegreeIndicator s = ∑ u ∈ s, Finsupp.single u 1 := rfl
/-- Evaluating `koszulMultidegreeIndicator s` at `v` gives `1` if `v ∈ s` and `0` otherwise. -/
@[simp, grind =]
theorem koszulMultidegreeIndicator_apply {V : Type*} [DecidableEq V] (s : Finset V) (v : V) :
    koszulMultidegreeIndicator s v = if v ∈ s then 1 else 0 := by
  rw [koszulMultidegreeIndicator_def, Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply, eq_comm (b := v)]
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv, Finset.sum_eq_single v (fun b _ hbv ↦ ite_eq_right hbv.symm)
      (fun h ↦ absurd hv h), ite_eq_left rfl]
  · rw [ite_eq_right hv]
    exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hbv : v = b ↦ hv (hbv.symm ▸ hb)
/-- The total `Finsupp.degree` of `koszulMultidegreeIndicator s` equals `s.card`. -/
@[simp, grind =]
theorem degree_koszulMultidegreeIndicator {V : Type*} (s : Finset V) :
    (koszulMultidegreeIndicator s).degree = s.card := by
  classical rw [koszulMultidegreeIndicator_def, map_sum]; simp
/-- The support of `koszulMultidegreeIndicator s` equals `s`. -/
@[simp, grind =]
theorem support_koszulMultidegreeIndicator {V : Type*} (s : Finset V) :
    (koszulMultidegreeIndicator s).support = s := by
  classical ext v; rw [Finsupp.mem_support_iff, koszulMultidegreeIndicator_apply]
  split_ifs with hv <;> simp [hv]
/-- Inserting `v ∉ s` adds `Finsupp.single v 1` to `koszulMultidegreeIndicator s`. -/
theorem koszulMultidegreeIndicator_insert {V : Type*} [DecidableEq V] {s : Finset V} {v : V}
    (hv : v ∉ s) : koszulMultidegreeIndicator (insert v s) =
      Finsupp.single v 1 + koszulMultidegreeIndicator s := by
  rw [koszulMultidegreeIndicator_def, Finset.sum_insert hv, ← koszulMultidegreeIndicator_def]
/-- `koszulMultidegreeIndicator s ≤ α` holds iff `s ⊆ α.support`. -/
theorem koszulMultidegreeIndicator_le_iff {V : Type*} {s : Finset V} {α : V →₀ ℕ} :
    koszulMultidegreeIndicator s ≤ α ↔ s ⊆ α.support := by
  classical
  rw [Finsupp.le_def]; refine ⟨fun h v hv ↦ Finsupp.mem_support_iff.mpr ?_, fun h v ↦ ?_⟩
  · have hv1 := h v; rw [koszulMultidegreeIndicator_apply, ite_eq_left hv] at hv1; omega
  · rw [koszulMultidegreeIndicator_apply]; split_ifs with hv
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h hv))
    · exact Nat.zero_le _
end SignsAndIndicators
section HomologicalHelpers
universe u
/-- Canonical equivalence `(LinearMap.ker (0 : A →ₗ[k] B) ⧸ S.comap subtype) ≃ₗ[k] A ⧸ S`. -/
noncomputable def kerZeroQuotientEquiv {k : Type u} [CommRing k] {A B : Type u}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (S : Submodule k A) :
    (LinearMap.ker (0 : A →ₗ[k] B) ⧸ S.comap (LinearMap.ker (0 : A →ₗ[k] B)).subtype) ≃ₗ[k]
      (A ⧸ S) :=
  Submodule.Quotient.equiv _ S
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, LinearMap.mem_ker.mpr rfl⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } <| by
    ext a; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨y, hy, hya⟩ ↦ hya ▸ hy, fun ha ↦ ⟨⟨a, LinearMap.mem_ker.mpr rfl⟩, ha, rfl⟩⟩
/-- Canonical `k`-linear homology equivalence induced by compatible equivalences `eU` and `eX`
between `(U₁ → X₁ → Y₁)` and `(U₂ → X₂ → Y₂)` preserving kernels. -/
noncomputable def homologyEquivOfChainEquiv {k : Type u} [CommRing k] {U₁ X₁ Y₁ U₂ X₂ Y₂ : Type u}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup X₁] [Module k X₁] [AddCommGroup Y₁] [Module k Y₁]
    [AddCommGroup U₂] [Module k U₂] [AddCommGroup X₂] [Module k X₂] [AddCommGroup Y₂] [Module k Y₂]
    (f₁ : U₁ →ₗ[k] X₁) (g₁ : X₁ →ₗ[k] Y₁) (f₂ : U₂ →ₗ[k] X₂) (g₂ : X₂ →ₗ[k] Y₂)
    (eU : U₁ ≃ₗ[k] U₂) (eX : X₁ ≃ₗ[k] X₂) (hf : f₂.comp eU.toLinearMap = eX.toLinearMap.comp f₁)
    (hker : ∀ x : X₁, g₂ (eX x) = 0 ↔ g₁ x = 0) :
    (LinearMap.ker g₁ ⧸ (LinearMap.range f₁).comap (LinearMap.ker g₁).subtype) ≃ₗ[k]
      (LinearMap.ker g₂ ⧸ (LinearMap.range f₂).comap (LinearMap.ker g₂).subtype) := by
  let eK : LinearMap.ker g₁ ≃ₗ[k] LinearMap.ker g₂ :=
    { toFun := fun x ↦ ⟨eX x.1, LinearMap.mem_ker.mpr ((hker x.1).mpr (LinearMap.mem_ker.mp x.2))⟩
      invFun := fun y ↦ ⟨eX.symm y.1, LinearMap.mem_ker.mpr <|
        (hker (eX.symm y.1)).mp ((congrArg g₂ (eX.apply_symm_apply y.1)).trans
          (LinearMap.mem_ker.mp y.2))⟩
      left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eX.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eX _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX _ _) }
  exact Submodule.Quotient.equiv _ _ eK <| by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
      eK, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun ⟨⟨x, _⟩, ⟨u₁, hx⟩, hxy⟩ ↦ ⟨eU u₁, ?_⟩, fun ⟨u₂, hu₂⟩ ↦ ?_⟩
    · have h := LinearMap.congr_fun hf u₁
      have hxy' : eX x = y := Subtype.mk.inj hxy
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      rw [h, show f₁ u₁ = x from hx, hxy']
    · refine ⟨⟨eX.symm y, LinearMap.mem_ker.mpr <| (hker (eX.symm y)).mp
          ((congrArg g₂ (eX.apply_symm_apply y)).trans (LinearMap.mem_ker.mp hy))⟩,
        ⟨eU.symm u₂, eX.injective <| by
          have h := LinearMap.congr_fun hf (eU.symm u₂)
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
          rw [← h, eU.apply_symm_apply, eX.apply_symm_apply, hu₂]⟩,
        Subtype.ext (eX.apply_symm_apply y)⟩
/-- Direct `k`-linear homology isomorphism between a 3-term sequence `(U₁ → X₁ → Y₁)` and a
product of 3-term sequences `∀ r, (U₂ r → X₂ r → Y₂ r)`. -/
noncomputable def homologyEquivPi {k : Type u} [CommRing k] {I : Type u}
    {U₁ X₁ Y₁ : Type u} {U₂ X₂ Y₂ : I → Type u}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup X₁] [Module k X₁] [AddCommGroup Y₁] [Module k Y₁]
    [∀ r, AddCommGroup (U₂ r)] [∀ r, Module k (U₂ r)]
    [∀ r, AddCommGroup (X₂ r)] [∀ r, Module k (X₂ r)]
    [∀ r, AddCommGroup (Y₂ r)] [∀ r, Module k (Y₂ r)]
    (f₁ : U₁ →ₗ[k] X₁) (g₁ : X₁ →ₗ[k] Y₁)
    (f₂ : ∀ r, U₂ r →ₗ[k] X₂ r) (g₂ : ∀ r, X₂ r →ₗ[k] Y₂ r)
    (eU : U₁ ≃ₗ[k] ∀ r, U₂ r) (eX : X₁ ≃ₗ[k] ∀ r, X₂ r)
    (hf : ∀ u r, f₂ r (eU u r) = eX (f₁ u) r)
    (hker : ∀ x, (∀ r, g₂ r (eX x r) = 0) ↔ g₁ x = 0) :
    (LinearMap.ker g₁ ⧸ (LinearMap.range f₁).comap (LinearMap.ker g₁).subtype) ≃ₗ[k]
      ∀ r, LinearMap.ker (g₂ r) ⧸
        (LinearMap.range (f₂ r)).comap (LinearMap.ker (g₂ r)).subtype := by
  let projKer (r : I) : LinearMap.ker g₁ →ₗ[k] LinearMap.ker (g₂ r) :=
    { toFun := fun x ↦ ⟨eX x.1 r,
        LinearMap.mem_ker.mpr ((hker x.1).mpr (LinearMap.mem_ker.mp x.2) r)⟩
      map_add' := fun a b ↦ Subtype.ext (congrFun (map_add eX a.1 b.1) r)
      map_smul' := fun c a ↦ Subtype.ext (congrFun (map_smul eX c a.1) r) }
  let π : LinearMap.ker g₁ →ₗ[k]
      ∀ r, (LinearMap.ker (g₂ r) ⧸ (LinearMap.range (f₂ r)).comap (LinearMap.ker (g₂ r)).subtype) :=
    LinearMap.pi fun r ↦ ((LinearMap.range (f₂ r)).comap (LinearMap.ker (g₂ r)).subtype).mkQ.comp
      (projKer r)
  have hsurj : Function.Surjective π := fun q ↦ by
    choose z hz using fun r ↦ Submodule.Quotient.mk_surjective _ (q r)
    refine ⟨⟨eX.symm (fun r ↦ (z r).1), LinearMap.mem_ker.mpr <| (hker _).mp fun r ↦ by
      rw [eX.apply_symm_apply]; exact LinearMap.mem_ker.mp (z r).2⟩, funext fun r ↦ ?_⟩
    dsimp only [π, projKer, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hz r]; congr 1; exact Subtype.ext (congrFun (eX.apply_symm_apply _) r)
  have hkerπ : LinearMap.ker π = (LinearMap.range f₁).comap (LinearMap.ker g₁).subtype := by
    ext ⟨x, hx⟩
    simp only [π, projKer, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, LinearMap.comp_apply,
      Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ r ↦ ⟨eU u r, by rw [hf u r, hu]⟩⟩
    choose w hw using h
    refine ⟨eU.symm w, eX.injective (funext fun r ↦ ?_)⟩
    rw [← hf (eU.symm w) r, eU.apply_symm_apply, hw r]
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.refl k _)
    (by rw [hkerπ, LinearEquiv.refl_toLinearMap, Submodule.map_id])).trans
    (π.quotKerEquivOfSurjective hsurj)
private theorem sum_offDiag_cancel {k : Type*} [AddCommGroup k] {α : Type*} [LinearOrder α]
    (S : Finset α) (F : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → k)
    (hc : ∀ u (hu : u ∈ S) v (hv : v ∈ S) (huv : u < v),
      F u hu v hv huv.ne + F v hv u hu huv.ne' = 0) :
    ∑ u ∈ S.attach, ∑ v ∈ (S.erase u.1).attach,
      F u.1 u.2 v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2).symm = 0 := by
  let G (u v : α) : k :=
    if hu : u ∈ S then if hv : v ∈ S then if hne : u ≠ v then F u hu v hv hne else 0 else 0 else 0
  have hG : (∑ u ∈ S.attach, ∑ v ∈ (S.erase u.1).attach,
      F u.1 u.2 v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2).symm) =
      ∑ p ∈ S ×ˢ S, G p.1 p.2 := by
    rw [Finset.sum_product]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.sum_attach S fun u ↦ ∑ v ∈ S, G u v)
    rw [← Finset.add_sum_erase S _ u.2, show G u.1 u.1 = 0 by simp [G], zero_add,
      ← Finset.sum_attach (S.erase u.1) (G u.1)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp [G, u.2, Finset.mem_of_mem_erase v.2, (Finset.ne_of_mem_erase v.2).symm]
  let P₁ := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  let P₂ := (S ×ˢ S).filter fun p ↦ p.2 < p.1
  let P₀ := (S ×ˢ S).filter fun p ↦ p.1 = p.2
  have hunion : S ×ˢ S = (P₁ ∪ P₂) ∪ P₀ := by
    ext ⟨u, v⟩; simp only [P₁, P₂, P₀, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm ↦ (lt_trichotomy u v).elim (fun h ↦ Or.inl (Or.inl ⟨hm, h⟩))
        (fun h ↦ h.elim (fun he ↦ Or.inr ⟨hm, he⟩) fun hg ↦ Or.inl (Or.inr ⟨hm, hg⟩)),
      fun h ↦ h.elim (fun h12 ↦ h12.elim And.left And.left) And.left⟩
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2).false
  have hd0 : Disjoint (P₁ ∪ P₂) P₀ := Finset.disjoint_left.mpr fun p h12 h0 ↦
    (Finset.mem_union.mp h12).elim
      (fun h1 ↦ ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h1).2).false)
      (fun h2 ↦ ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h2).2).false)
  rw [hG, hunion, Finset.sum_union hd0,
    Finset.sum_eq_zero (s := P₀) (fun p hp ↦ by simp [G, (Finset.mem_filter.mp hp).2]),
    add_zero, Finset.sum_union hd12]
  have hswap : ∑ p ∈ P₂, G p.1 p.2 = ∑ p ∈ P₁, G p.2 p.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).symm,
          (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).symm,
          (Finset.mem_filter.mp hq).2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp; obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
  dsimp only [G]
  rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left hlt.ne, dite_eq_left hv, dite_eq_left hu,
    dite_eq_left hlt.ne']
  exact hc p.1 hu p.2 hv hlt
end HomologicalHelpers
section SubsetKoszulComplex
universe u
variable {V : Type u} [LinearOrder V]
/-- Index type `{t : Set.powersetCard V i // t.val ⊆ W ∧ Q t.val}` for the degree-`i` term of a
finite-subset Koszul complex supported in `W : Finset V` with subset predicate `Q`. -/
abbrev KoszulSubsetIdx (W : Finset V) (Q : Finset V → Prop) (i : ℕ) : Type u :=
  {t : Set.powersetCard V i // t.val ⊆ W ∧ Q t.val}
/-- Inserts `v ∈ W \ t` into `t : KoszulSubsetIdx W Q i` when `Q` is upward closed on `W`. -/
def koszulSubsetInsert {W : Finset V} {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {i : ℕ} (t : KoszulSubsetIdx W Q i) {v : V} (hvW : v ∈ W) (hvt : v ∉ t.1.val) :
    KoszulSubsetIdx W Q (i + 1) :=
  ⟨⟨insert v t.1.val, by
      rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hvt, t.1.prop]⟩,
    Finset.insert_subset hvW t.2.1,
    hQ (Finset.subset_insert _ _) (Finset.insert_subset hvW t.2.1) t.2.2⟩
/-- Erases `v₀ ∈ s` from `s : KoszulSubsetIdx W Q (i + 1)` when `v₀` reflects `Q`. -/
def koszulSubsetErase {W : Finset V} {Q : Finset V → Prop} {v₀ : V}
    (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    {i : ℕ} (s : KoszulSubsetIdx W Q (i + 1)) (hv₀ : v₀ ∈ s.1.val) :
    KoszulSubsetIdx W Q i :=
  ⟨⟨s.1.val.erase v₀, by
      rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hv₀, s.1.prop, Nat.add_sub_cancel]⟩,
    (Finset.erase_subset v₀ s.1.val).trans s.2.1,
    hv₀Q ((Finset.erase_subset v₀ s.1.val).trans s.2.1) (Finset.insert_erase hv₀ ▸ s.2.2)⟩
/-- Degree-`i` chain `k`-module `KoszulSubsetIdx W Q i → k` of a finite-subset Koszul complex. -/
abbrev KoszulSubsetChain (k : Type u) (W : Finset V) (Q : Finset V → Prop) (i : ℕ) : Type u :=
  KoszulSubsetIdx W Q i → k
/-- Outgoing index type for `KoszulSubsetChain`: `PEmpty` at `0` and `KoszulSubsetIdx W Q i` at
`i + 1`. -/
def KoszulSubsetPrevIdx (W : Finset V) (Q : Finset V → Prop) : ℕ → Type u
  | 0 => PEmpty.{u + 1} | i + 1 => KoszulSubsetIdx W Q i
/-- Target module family for outgoing subset Koszul boundaries. -/
abbrev KoszulSubsetPrevChain (k : Type u) (W : Finset V) (Q : Finset V → Prop) (i : ℕ) : Type u :=
  KoszulSubsetPrevIdx W Q i → k
/-- Alternating deletion/insertion differential on `KoszulSubsetChain k W Q` when `Q` is upward
closed on subsets of `W`. -/
def koszulSubsetBoundary (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ) :
    KoszulSubsetChain k W Q (i + 1) →ₗ[k] KoszulSubsetChain k W Q i where
  toFun g t := ∑ v ∈ (W.filter (· ∉ t.1.val)).attach, koszulFinsetSign k t.1.val v.1 *
    g (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1 (Finset.mem_filter.mp v.2).2)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pointwise evaluation formula for `MvPolynomial.koszulSubsetBoundary`. -/
@[simp, grind =]
theorem koszulSubsetBoundary_apply (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ)
    (g : KoszulSubsetChain k W Q (i + 1)) (t : KoszulSubsetIdx W Q i) :
    koszulSubsetBoundary k W hQ i g t = ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
      koszulFinsetSign k t.1.val v.1 *
        g (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1 (Finset.mem_filter.mp v.2).2) := rfl
/-- Successive differentials of `KoszulSubsetChain` compose to zero. -/
@[simp, grind =]
theorem koszulSubsetBoundary_comp_eq_zero (k : Type u) [CommRing k] (W : Finset V)
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ) :
    (koszulSubsetBoundary k W hQ i).comp (koszulSubsetBoundary k W hQ (i + 1)) = 0 := by
  refine LinearMap.ext fun g ↦ funext fun t ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, koszulSubsetBoundary_apply]
  let S := W.filter (· ∉ t.1.val)
  have hinner : ∀ u : {u // u ∈ S},
      (W.filter (· ∉ (koszulSubsetInsert hQ t (Finset.mem_filter.mp u.2).1
        (Finset.mem_filter.mp u.2).2).1.val)) = S.erase u.1 := fun u ↦ by
    ext v; simp only [koszulSubsetInsert, S, Finset.mem_filter, Finset.mem_insert, not_or,
      Finset.mem_erase]; tauto
  let F (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (hne : u ≠ v) : k :=
    (koszulFinsetSign k t.1.val u * koszulFinsetSign k (insert u t.1.val) v) *
      g (koszulSubsetInsert hQ
        (koszulSubsetInsert hQ t (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
        (Finset.mem_filter.mp hv).1
        (fun hm : v ∈ insert u t.1.val ↦
          (Finset.mem_insert.mp hm).elim hne.symm (Finset.mem_filter.mp hv).2))
  trans ∑ u ∈ S.attach, ∑ v ∈ (S.erase u.1).attach,
      F u.1 u.2 v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2).symm
  · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_bij (fun v _ ↦ ⟨v.1, hinner u ▸ v.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun w _ ↦ ⟨⟨w.1, (hinner u).symm ▸ w.2⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ by dsimp only [koszulSubsetInsert, F]; rw [mul_assoc])
  · refine sum_offDiag_cancel S F fun u hu v hv huv ↦ ?_; dsimp only [F]
    have hins : koszulSubsetInsert hQ
        (koszulSubsetInsert hQ t (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
        (Finset.mem_filter.mp hv).1
        (fun hm : v ∈ insert u t.1.val ↦
          (Finset.mem_insert.mp hm).elim huv.ne' (Finset.mem_filter.mp hv).2) =
      koszulSubsetInsert hQ
        (koszulSubsetInsert hQ t (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
        (Finset.mem_filter.mp hu).1
        (fun hm : u ∈ insert v t.1.val ↦
          (Finset.mem_insert.mp hm).elim huv.ne (Finset.mem_filter.mp hu).2) :=
      Subtype.ext (Subtype.ext (Finset.insert_comm v u t.1.val))
    rw [hins, koszulFinsetSign_swap_neg k (Finset.mem_filter.mp hu).2 huv, neg_mul, neg_add_cancel]
/-- Outgoing boundary of `KoszulSubsetChain k W Q`: `0` in degree `0` and
`koszulSubsetBoundary k W hQ i` in degree `i + 1`. -/
def koszulSubsetOutBoundary (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) :
    (i : ℕ) → KoszulSubsetChain k W Q i →ₗ[k] KoszulSubsetPrevChain k W Q i
  | 0 => 0 | i + 1 => koszulSubsetBoundary k W hQ i
/-- Homology `k`-modules of the finite-subset Koszul complex `(KoszulSubsetChain k W Q, ∂)`. -/
abbrev KoszulSubsetHomology (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ) : Type u :=
  LinearMap.ker (koszulSubsetOutBoundary k W hQ i) ⧸
    (LinearMap.range (koszulSubsetBoundary k W hQ i)).comap
      (LinearMap.ker (koszulSubsetOutBoundary k W hQ i)).subtype
private def koszulSubsetHomotopy (k : Type u) [CommRing k] {W : Finset V} {Q : Finset V → Prop}
    {v₀ : V} (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s) (i : ℕ) :
    KoszulSubsetChain k W Q i →ₗ[k] KoszulSubsetChain k W Q (i + 1) where
  toFun f s := if hv₀ : v₀ ∈ s.1.val then
    koszulFinsetSign k (s.1.val.erase v₀) v₀ * f (koszulSubsetErase hv₀Q s hv₀) else 0
  map_add' _ _ := funext fun _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
private theorem koszulSubsetHomotopy_apply_of_mem (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} {v₀ : V} (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    {i : ℕ} (f : KoszulSubsetChain k W Q i) (s : KoszulSubsetIdx W Q (i + 1)) (hv₀ : v₀ ∈ s.1.val) :
    koszulSubsetHomotopy k hv₀Q i f s =
      koszulFinsetSign k (s.1.val.erase v₀) v₀ * f (koszulSubsetErase hv₀Q s hv₀) := by
  simp only [koszulSubsetHomotopy, LinearMap.coe_mk, AddHom.coe_mk, hv₀, ↓reduceDIte]
private theorem koszulSubsetHomotopy_apply_of_notMem (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} {v₀ : V} (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    {i : ℕ} (f : KoszulSubsetChain k W Q i) (s : KoszulSubsetIdx W Q (i + 1)) (hv₀ : v₀ ∉ s.1.val) :
    koszulSubsetHomotopy k hv₀Q i f s = 0 := by
  simp only [koszulSubsetHomotopy, LinearMap.coe_mk, AddHom.coe_mk, hv₀, ↓reduceDIte]
private theorem koszulSubsetBoundary_zero_homotopy (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {v₀ : V} (hv₀W : v₀ ∈ W) (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    (f : KoszulSubsetChain k W Q 0) :
    koszulSubsetBoundary k W hQ 0 (koszulSubsetHomotopy k hv₀Q 0 f) = f := by
  funext t
  have ht0 : t.1.val = ∅ := Finset.card_eq_zero.mp t.1.prop
  have hv₀mem : v₀ ∈ W.filter (· ∉ t.1.val) := by simp [ht0, hv₀W]
  rw [koszulSubsetBoundary_apply, Finset.sum_eq_single ⟨v₀, hv₀mem⟩]
  · have hv₀ins : v₀ ∈ (koszulSubsetInsert hQ t hv₀W (Finset.mem_filter.mp hv₀mem).2).1.val :=
      Finset.mem_insert_self v₀ t.1.val
    rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q f _ hv₀ins]
    have her : (insert v₀ t.1.val).erase v₀ = t.1.val :=
      Finset.erase_insert (Finset.mem_filter.mp hv₀mem).2
    have hidx : koszulSubsetErase hv₀Q
        (koszulSubsetInsert hQ t hv₀W (Finset.mem_filter.mp hv₀mem).2) hv₀ins = t :=
      Subtype.ext (Subtype.ext her)
    change koszulFinsetSign k t.1.val v₀ *
      (koszulFinsetSign k ((insert v₀ t.1.val).erase v₀) v₀ * f _) = f t
    rw [hidx, her, ← mul_assoc, koszulFinsetSign_mul_self, one_mul]
  · intro v _ hne
    have hvnot : v₀ ∉ (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
        (Finset.mem_filter.mp v.2).2).1.val := fun hm : v₀ ∈ insert v.1 t.1.val ↦
      (Finset.mem_insert.mp hm).elim (fun h ↦ hne (Subtype.ext h.symm))
        (fun h ↦ Finset.notMem_empty v₀ (ht0 ▸ h))
    rw [koszulSubsetHomotopy_apply_of_notMem k hv₀Q f _ hvnot, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_attach _ _) h
private theorem koszulSubsetBoundary_succ_homotopy (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {v₀ : V} (hv₀W : v₀ ∈ W) (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    (q : ℕ) (f : KoszulSubsetChain k W Q (q + 1)) :
    koszulSubsetBoundary k W hQ (q + 1) (koszulSubsetHomotopy k hv₀Q (q + 1) f) +
      koszulSubsetHomotopy k hv₀Q q (koszulSubsetBoundary k W hQ q f) = f := by
  classical
  funext t
  rw [Pi.add_apply, koszulSubsetBoundary_apply]
  by_cases hv₀t : v₀ ∈ t.1.val
  · rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q _ t hv₀t, koszulSubsetBoundary_apply]
    let t₀ := koszulSubsetErase hv₀Q t hv₀t
    have hv₀not_s₀ : v₀ ∉ t₀.1.val := Finset.notMem_erase v₀ t.1.val
    have ht_eq : insert v₀ t₀.1.val = t.1.val := Finset.insert_erase hv₀t
    have hterm1 : (∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
          koszulFinsetSign k t.1.val v.1 *
            koszulSubsetHomotopy k hv₀Q (q + 1) f
              (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
                (Finset.mem_filter.mp v.2).2)) =
        ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
          (koszulFinsetSign k (insert v₀ t₀.1.val) v.1 *
              koszulFinsetSign k (insert v.1 t₀.1.val) v₀) *
            f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
              (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv_ne : v.1 ≠ v₀ := fun h ↦ (Finset.mem_filter.mp v.2).2 (h ▸ hv₀t)
      have hv₀ins : v₀ ∈ (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
          (Finset.mem_filter.mp v.2).2).1.val := Finset.mem_insert_of_mem hv₀t
      rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q f _ hv₀ins]
      have her_eq : (insert v.1 t.1.val).erase v₀ = insert v.1 t₀.1.val :=
        Finset.erase_insert_of_ne hv_ne
      have hidx : koszulSubsetErase hv₀Q (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
          (Finset.mem_filter.mp v.2).2) hv₀ins =
          koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
            (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h)) :=
        Subtype.ext (Subtype.ext her_eq)
      change koszulFinsetSign k t.1.val v.1 *
        (koszulFinsetSign k ((insert v.1 t.1.val).erase v₀) v₀ * f _) = _
      rw [hidx, her_eq, ht_eq, mul_assoc]
    have hv₀S₀ : v₀ ∈ W.filter (· ∉ t₀.1.val) := Finset.mem_filter.mpr ⟨hv₀W, hv₀not_s₀⟩
    have hterm2 : koszulFinsetSign k (t.1.val.erase v₀) v₀ *
          ∑ v ∈ (W.filter (· ∉ t₀.1.val)).attach, koszulFinsetSign k t₀.1.val v.1 *
            f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
              (Finset.mem_filter.mp v.2).2) =
        f t + ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
          (koszulFinsetSign k t₀.1.val v₀ * koszulFinsetSign k t₀.1.val v.1) *
            f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
              (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))) := by
      change koszulFinsetSign k t₀.1.val v₀ * _ = _
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨v₀, hv₀S₀⟩)]
      congr 1
      · have hidx0 : koszulSubsetInsert hQ t₀ hv₀W hv₀not_s₀ = t :=
          Subtype.ext (Subtype.ext ht_eq)
        rw [← mul_assoc, hidx0, koszulFinsetSign_mul_self, one_mul]
      · refine Finset.sum_bij
          (fun v hv ↦ ⟨v.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp v.2).1, fun hvt ↦
            (Finset.mem_filter.mp v.2).2 <| Finset.mem_erase.mpr
              ⟨fun hv0 ↦ (Finset.ne_of_mem_erase hv) (Subtype.ext hv0), hvt⟩⟩⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun w _ ↦ ⟨⟨w.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp w.2).1, fun hm ↦
              (Finset.mem_filter.mp w.2).2 (Finset.mem_of_mem_erase hm)⟩⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp w.2).2
              (Subtype.mk.inj h ▸ hv₀t), Finset.mem_attach _ _⟩, rfl⟩)
          fun _ _ ↦ (mul_assoc _ _ _).symm
    rw [hterm1, hterm2, ← add_assoc, add_comm _ (f t), add_assoc, ← Finset.sum_add_distrib]
    suffices h0 : ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
        ((koszulFinsetSign k (insert v₀ t₀.1.val) v.1 *
            koszulFinsetSign k (insert v.1 t₀.1.val) v₀) *
          f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
            (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))) +
          (koszulFinsetSign k t₀.1.val v₀ * koszulFinsetSign k t₀.1.val v.1) *
          f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
            (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h)))) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [← add_mul, koszulFinsetSign_homotopy_cancel k hv₀not_s₀
      (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))
      (fun h ↦ (Finset.mem_filter.mp v.2).2 (h ▸ hv₀t)), zero_mul]
  · rw [koszulSubsetHomotopy_apply_of_notMem k hv₀Q _ t hv₀t, add_zero]
    have hv₀mem : v₀ ∈ W.filter (· ∉ t.1.val) := Finset.mem_filter.mpr ⟨hv₀W, hv₀t⟩
    rw [Finset.sum_eq_single ⟨v₀, hv₀mem⟩]
    · have hv₀ins : v₀ ∈ (koszulSubsetInsert hQ t hv₀W hv₀t).1.val :=
        Finset.mem_insert_self v₀ t.1.val
      rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q f _ hv₀ins]
      have her : (insert v₀ t.1.val).erase v₀ = t.1.val := Finset.erase_insert hv₀t
      have hidx : koszulSubsetErase hv₀Q (koszulSubsetInsert hQ t hv₀W hv₀t) hv₀ins = t :=
        Subtype.ext (Subtype.ext her)
      change koszulFinsetSign k t.1.val v₀ *
        (koszulFinsetSign k ((insert v₀ t.1.val).erase v₀) v₀ * f _) = f t
      rw [hidx, her, ← mul_assoc, koszulFinsetSign_mul_self, one_mul]
    · intro v _ hne
      have hv₀not : v₀ ∉ (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
          (Finset.mem_filter.mp v.2).2).1.val := fun hm : v₀ ∈ insert v.1 t.1.val ↦
        (Finset.mem_insert.mp hm).elim (fun h ↦ hne (Subtype.ext h.symm)) hv₀t
      rw [koszulSubsetHomotopy_apply_of_notMem k hv₀Q f _ hv₀not, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_attach _ _) h
/-- **Contracting-homotopy acyclicity of a finite-subset Koszul complex**: if `v₀ ∈ W` reflects
`Q` under insertion (`Q (insert v₀ s) → Q s`), then every homology module
`KoszulSubsetHomology k W hQ i` is a `Subsingleton`. -/
theorem subsingleton_koszulSubsetHomology_of_mem (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {v₀ : V} (hv₀W : v₀ ∈ W) (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s) (i : ℕ) :
    Subsingleton (KoszulSubsetHomology k W hQ i) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨⟨fa, hfa⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨fb, hfb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  cases i with
  | zero =>
      exact ⟨koszulSubsetHomotopy k hv₀Q 0 (fa - fb),
        koszulSubsetBoundary_zero_homotopy k hQ hv₀W hv₀Q (fa - fb)⟩
  | succ q =>
      refine ⟨koszulSubsetHomotopy k hv₀Q (q + 1) (fa - fb), ?_⟩
      have hhom := koszulSubsetBoundary_succ_homotopy k hQ hv₀W hv₀Q q (fa - fb)
      have hfa' : koszulSubsetBoundary k W hQ q fa = 0 := LinearMap.mem_ker.mp hfa
      have hfb' : koszulSubsetBoundary k W hQ q fb = 0 := LinearMap.mem_ker.mp hfb
      have hker : koszulSubsetBoundary k W hQ q (fa - fb) = 0 := by
        rw [map_sub, hfa', hfb', sub_self]
      rwa [hker, map_zero, add_zero] at hhom
end SubsetKoszulComplex
end HochPort

namespace HochPort

open F1 P1KOSZ P1C75F
open scoped BigOperators

section SR

variable {V : Type} [LinearOrder V]

/-- The subset predicate of multidegree `β`: `supp (β - 1_t)` is a face. -/
def srQ (Δ : Finset (Finset V)) (β : V →₀ ℕ) (t : Finset V) : Prop :=
  (β - koszulMultidegreeIndicator t).support ∈ Δ

theorem srQ_up {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (β : V →₀ ℕ) :
    ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ β.support → srQ Δ β s₁ → srQ Δ β s₂ := by
  intro s₁ s₂ h12 _ h
  refine hΔ.2 _ h _ ?_
  intro v hv
  have key : β v - (if v ∈ s₂ then 1 else 0) ≤ β v - (if v ∈ s₁ then 1 else 0) := by
    by_cases a : v ∈ s₁
    · simp [a, h12 a]
    · by_cases b : v ∈ s₂ <;> simp [a, b]
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, koszulMultidegreeIndicator_apply] at hv ⊢
  omega

/-- A non-squarefree multidegree contributes nothing (the port's contracting homotopy). -/
theorem finrank_nonsqfree (K : Type) [Field K] {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (β : V →₀ ℕ) {v₀ : V} (h2 : 2 ≤ β v₀) (i : ℕ) :
    Module.finrank K (KoszulSubsetHomology K β.support (srQ_up hΔ β) i) = 0 := by
  have hv₀W : v₀ ∈ β.support := Finsupp.mem_support_iff.mpr (by omega)
  have hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ β.support → srQ Δ β (insert v₀ s) → srQ Δ β s := by
    intro s _ h
    by_cases hs : v₀ ∈ s
    · rwa [Finset.insert_eq_of_mem hs] at h
    · have hsupp : (β - koszulMultidegreeIndicator (insert v₀ s)).support =
          (β - koszulMultidegreeIndicator s).support := by
        ext v
        simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, koszulMultidegreeIndicator_apply,
          Finset.mem_insert]
        by_cases hv : v = v₀
        · subst hv; simp only [true_or, if_true, hs, if_false]; omega
        · simp [hv]
      unfold srQ at h ⊢
      rwa [hsupp] at h
  haveI := subsingleton_koszulSubsetHomology_of_mem K (srQ_up hΔ β) hv₀W hv₀Q i
  exact Module.finrank_zero_of_subsingleton

theorem sum_ind [Fintype V] (Y : Finset V) :
    ∑ v, koszulMultidegreeIndicator Y v = Y.card := by
  rw [Finset.sum_congr rfl (fun v _ => koszulMultidegreeIndicator_apply Y v), Finset.sum_ite_mem,
    Finset.univ_inter]
  simp

theorem sqfree_eq (β : V →₀ ℕ) (h : ∀ v, β v ≤ 1) : koszulMultidegreeIndicator β.support = β := by
  ext v
  rw [koszulMultidegreeIndicator_apply]
  by_cases hv : β v = 0
  · rw [if_neg (by simpa [Finsupp.mem_support_iff] using hv), hv]
  · rw [if_pos (Finsupp.mem_support_iff.mpr hv)]
    have := h v
    omega

section Dec

open MvPolynomial P5P81K

variable (K : Type) [Field K]

theorem cls_surj (Δ : Finset (Finset V)) : Function.Surjective (cls K Δ) :=
  Ideal.Quotient.mkₐ_surjective K _

/-- The coefficient of the monomial `x^a` on the face ring (zero unless `supp a` is a face). -/
noncomputable def coeffF {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (a : V →₀ ℕ) : FaceRing K Δ →ₗ[K] K :=
  if ha : a.support ∈ Δ then
    (Submodule.liftQ (LinearMap.ker (cls K Δ).toLinearMap) (MvPolynomial.lcoeff K a) (by
      intro p hp
      rw [LinearMap.mem_ker] at hp ⊢
      have h0 : Ideal.Quotient.mk (faceIdeal K Δ) p = 0 := by
        rw [← Ideal.Quotient.mkₐ_eq_mk K]; exact hp
      have hmem : p ∈ faceIdeal K Δ := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [mem_faceIdeal_iff Δ hΔ.2 p] at hmem
      by_contra hne
      exact hmem a (MvPolynomial.mem_support_iff.mpr (by simpa using hne)) ha)) ∘ₗ
    ((cls K Δ).toLinearMap.quotKerEquivOfSurjective (cls_surj K Δ)).symm.toLinearMap
  else 0

variable {K}

theorem coeffF_cls {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {a : V →₀ ℕ} (ha : a.support ∈ Δ)
    (p : MvPolynomial V K) : coeffF K hΔ a (cls K Δ p) = p.coeff a := by
  rw [coeffF, dif_pos ha, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have : ((cls K Δ).toLinearMap.quotKerEquivOfSurjective (cls_surj K Δ)).symm (cls K Δ p) =
      Submodule.Quotient.mk p := by
    rw [LinearEquiv.symm_apply_eq]
    first
      | exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ (cls_surj K Δ) p).symm
      | exact (LinearMap.quotKerEquivOfSurjective_apply_mk (cls_surj K Δ) p).symm
      | (erw [LinearMap.quotKerEquivOfSurjective_apply_mk]; rfl)
  rw [this, Submodule.liftQ_apply, MvPolynomial.lcoeff_apply]

theorem coeffF_X_mul {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {c : V →₀ ℕ} (hc : c.support ∈ Δ)
    (v : V) (y : FaceRing K Δ) :
    coeffF K hΔ c (cls K Δ (MvPolynomial.X v) * y) =
      if v ∈ c.support then coeffF K hΔ (c - Finsupp.single v 1) y else 0 := by
  obtain ⟨p, rfl⟩ := cls_surj K Δ y
  rw [← map_mul, coeffF_cls hΔ hc, MvPolynomial.coeff_X_mul']
  split_ifs with hv
  · rw [coeffF_cls hΔ (hΔ.2 _ hc _ Finsupp.support_tsub)]
  · rfl

theorem coeffF_piece {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {d : ℕ} {y : FaceRing K Δ}
    (hy : y ∈ piece K Δ d) {c : V →₀ ℕ} (hd : c.degree ≠ d) : coeffF K hΔ c y = 0 := by
  by_cases hc : c.support ∈ Δ
  · obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
    rw [AlgHom.toLinearMap_apply, coeffF_cls hΔ hc]
    exact ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).coeff_eq_zero hd
  · simp [coeffF, dif_neg hc]

theorem eq_zero_of_coeffF {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {d : ℕ} {y : FaceRing K Δ}
    (hy : y ∈ piece K Δ d) (h : ∀ c : V →₀ ℕ, c.support ∈ Δ → c.degree = d → coeffF K hΔ c y = 0) :
    y = 0 := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
  rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [mem_faceIdeal_iff Δ hΔ.2 p]
  intro a ha hsupp
  have hne := MvPolynomial.mem_support_iff.mp ha
  by_cases hd : a.degree = d
  · exact hne (by rw [← coeffF_cls hΔ hsupp]; exact h a hsupp hd)
  · exact hne (((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).coeff_eq_zero hd)

theorem deg_sub {β : V →₀ ℕ} {t : Finset V} (ht : t ⊆ β.support) :
    (β - koszulMultidegreeIndicator t).degree + t.card = β.degree := by
  have hle : koszulMultidegreeIndicator t ≤ β := koszulMultidegreeIndicator_le_iff.mpr ht
  rw [← degree_koszulMultidegreeIndicator t, ← map_add, tsub_add_cancel_of_le hle]

variable [Fintype V]

theorem deg_of_mem {j : ℕ} {β : V →₀ ℕ} (hβ : β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j) :
    β.degree = j := by
  rw [Finsupp.degree_eq_sum]; exact (Finset.mem_finsuppAntidiag.mp hβ).1

/-- The multidegree coordinates of a degree-`j` Koszul chain. -/
noncomputable def eX {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (i j : ℕ) :
    ↥(gradedChain K Δ i j) →ₗ[K]
      (∀ β : {β : V →₀ ℕ // β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j},
        KoszulSubsetChain K β.1.support (srQ Δ β.1) i) where
  toFun x β t := coeffF K hΔ (β.1 - koszulMultidegreeIndicator t.1.val)
    (x.1 ⟨t.1.val, Set.powersetCard.mem_iff.mp t.1.prop⟩)
  map_add' x y := by funext β t; simp
  map_smul' c x := by funext β t; simp

theorem graded_eq {Δ : Finset (Finset V)} {i j : ℕ} (hij : i ≤ j) :
    gradedChain K Δ i j = Submodule.pi Set.univ (fun _ => piece K Δ (j - i)) := by
  unfold gradedChain; rw [if_pos hij]

theorem graded_bot {Δ : Finset (Finset V)} {i j : ℕ} (hij : ¬ i ≤ j) : gradedChain K Δ i j = ⊥ := by
  unfold gradedChain; rw [if_neg hij]

theorem mem_piece_of_graded {Δ : Finset (Finset V)} {i j : ℕ} (hij : i ≤ j)
    (x : ↥(gradedChain K Δ i j)) (T : {T : Finset V // T.card = i}) : x.1 T ∈ piece K Δ (j - i) := by
  have h : x.1 ∈ Submodule.pi Set.univ (fun _ => piece K Δ (j - i)) := by
    rw [← graded_eq hij]; exact x.2
  exact (Submodule.mem_pi.mp h) T (Set.mem_univ _)

theorem eX_injective {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (i j : ℕ) :
    Function.Injective (eX (K := K) hΔ i j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  funext T
  show x.1 T = 0
  by_cases hij : i ≤ j
  · refine eq_zero_of_coeffF hΔ (mem_piece_of_graded hij x T) fun c hc hcd => ?_
    set β := c + koszulMultidegreeIndicator T.1 with hβd
    have hsub : β - koszulMultidegreeIndicator T.1 = c := add_tsub_cancel_right c _
    have hTs : T.1 ⊆ β.support := koszulMultidegreeIndicator_le_iff.mp le_add_self
    have hβ : β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j := by
      refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
      rw [← Finsupp.degree_eq_sum, hβd, map_add, degree_koszulMultidegreeIndicator, hcd, T.2]
      omega
    have hQ : srQ Δ β T.1 := by unfold srQ; rw [hsub]; exact hc
    have h := congr_fun (congr_fun hx ⟨β, hβ⟩) ⟨⟨T.1, Set.powersetCard.mem_iff.mpr T.2⟩, hTs, hQ⟩
    change coeffF K hΔ (β - koszulMultidegreeIndicator T.1) (x.1 ⟨T.1, _⟩) = 0 at h
    rwa [hsub] at h
  · have h : x.1 ∈ (⊥ : Submodule K (KChain K Δ i)) := by
      rw [← graded_bot hij]; exact x.2
    have h0 : x.1 = 0 := (Submodule.mem_bot K).mp h
    rw [h0]
    rfl

theorem eX_surjective {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (i j : ℕ) :
    Function.Surjective (eX (K := K) hΔ i j) := by
  classical
  intro c
  let x : KChain K Δ i := fun T => ∑ β : {β : V →₀ ℕ // β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j},
    (if h : T.1 ⊆ β.1.support ∧ srQ Δ β.1 T.1 then
      c β ⟨⟨T.1, Set.powersetCard.mem_iff.mpr T.2⟩, h⟩ else 0) •
      cls K Δ (MvPolynomial.monomial (β.1 - koszulMultidegreeIndicator T.1) 1)
  have hx : x ∈ gradedChain K Δ i j := by
    unfold gradedChain
    split_ifs with hij
    · refine Submodule.mem_pi.mpr fun T _ => Submodule.sum_mem _ fun β _ => ?_
      split_ifs with h
      · refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
        refine (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_monomial _ ?_)
        have h1 := deg_sub h.1
        have h2 := deg_of_mem β.2
        have h3 := T.2
        omega
      · rw [zero_smul]; exact Submodule.zero_mem _
    · rw [Submodule.mem_bot]
      funext T
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [dif_neg, zero_smul]
      intro h
      have h1 := deg_sub h.1
      have h2 := deg_of_mem β.2
      have h3 := T.2
      omega
  refine ⟨⟨x, hx⟩, ?_⟩
  funext β t
  change coeffF K hΔ (β.1 - koszulMultidegreeIndicator t.1.val) (x ⟨t.1.val, _⟩) = c β t
  simp only [x, map_sum, map_smul, coeffF_cls hΔ t.2.2, MvPolynomial.coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single β]
  · rw [dif_pos ⟨t.2.1, t.2.2⟩, if_pos rfl, mul_one]
  · intro β' _ hne
    by_cases h : t.1.val ⊆ β'.1.support ∧ srQ Δ β'.1 t.1.val
    · rw [dif_pos h, if_neg, mul_zero]
      intro heq
      apply hne
      apply Subtype.ext
      exact (tsub_left_inj (koszulMultidegreeIndicator_le_iff.mpr h.1)
        (koszulMultidegreeIndicator_le_iff.mpr t.2.1)).mp heq
    · rw [dif_neg h, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

noncomputable def eXe {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (i j : ℕ) :
    ↥(gradedChain K Δ i j) ≃ₗ[K]
      (∀ β : {β : V →₀ ℕ // β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j},
        KoszulSubsetChain K β.1.support (srQ Δ β.1) i) :=
  LinearEquiv.ofBijective (eX hΔ i j) ⟨eX_injective hΔ i j, eX_surjective hΔ i j⟩

/-- The Koszul differential restricted to the degree-`j` chains. -/
noncomputable def fRes (Δ : Finset (Finset V)) (i j : ℕ) :
    ↥(gradedChain K Δ (i + 1) j) →ₗ[K] ↥(gradedChain K Δ i j) where
  toFun u := ⟨Dk K Δ i u.1, (P1KOSZ.unitProof_P1KOSZO K V Δ).2.1 i j u.1 u.2⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' c a := Subtype.ext (map_smul _ _ _)

theorem neg_pow_mul_eq_smul {Δ : Finset (Finset V)} (n : ℕ) (z : FaceRing K Δ) :
    (-1 : FaceRing K Δ) ^ n * z = ((-1 : K) ^ n) • z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (-1 : FaceRing K Δ) n, pow_succ' (-1 : K) n, neg_one_mul ((-1 : K) ^ n), neg_smul, ← ih]
    rw [mul_assoc]
    first
      | ring
      | exact neg_one_mul _
      | simp
      | (rw [neg_eq_neg_one_mul])
      | exact (neg_eq_neg_one_mul _).symm

theorem compat {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (i j : ℕ) (u : ↥(gradedChain K Δ (i + 1) j))
    (β : {β : V →₀ ℕ // β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j}) :
    koszulSubsetBoundary K β.1.support (srQ_up hΔ β.1) i (eX hΔ (i + 1) j u β) =
      eX hΔ i j (fRes Δ i j u) β := by
  funext t
  rw [koszulSubsetBoundary_apply]
  let G : V → K := fun v => if h : v ∈ β.1.support ∧ v ∉ t.1.val then
    koszulFinsetSign K t.1.val v * eX hΔ (i + 1) j u β (koszulSubsetInsert (srQ_up hΔ β.1) t h.1 h.2) else 0
  have hL : (∑ v ∈ (β.1.support.filter (· ∉ t.1.val)).attach, koszulFinsetSign K t.1.val v.1 *
      eX hΔ (i + 1) j u β (koszulSubsetInsert (srQ_up hΔ β.1) t (Finset.mem_filter.mp v.2).1
        (Finset.mem_filter.mp v.2).2)) = ∑ v, G v := by
    rw [← Finset.sum_subset (Finset.subset_univ (β.1.support.filter (· ∉ t.1.val)))]
    · rw [← Finset.sum_attach (β.1.support.filter (· ∉ t.1.val)) G]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [G, dif_pos (Finset.mem_filter.mp v.2)]
    · intro v _ hv
      simp only [G]
      rw [dif_neg]
      intro h
      exact hv (Finset.mem_filter.mpr h)
  rw [hL]
  change _ = coeffF K hΔ (β.1 - koszulMultidegreeIndicator t.1.val) (Dk K Δ i u.1 ⟨t.1.val, _⟩)
  simp only [Dk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hvt : v ∈ t.1.val
  · simp only [G, dif_neg (fun h : v ∈ β.1.support ∧ v ∉ t.1.val => h.2 hvt)]
    rw [dif_neg (fun h => h hvt), map_zero]
  · rw [dif_pos hvt, mul_assoc, neg_pow_mul_eq_smul, map_smul, coeffF_X_mul hΔ t.2.2, smul_eq_mul]
    have hsupp : v ∈ (β.1 - koszulMultidegreeIndicator t.1.val).support ↔ v ∈ β.1.support := by
      simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, koszulMultidegreeIndicator_apply, hvt,
        if_false, tsub_zero]
    have hsub : β.1 - koszulMultidegreeIndicator t.1.val - Finsupp.single v 1 =
        β.1 - koszulMultidegreeIndicator (insert v t.1.val) := by
      rw [koszulMultidegreeIndicator_insert hvt, tsub_tsub, add_comm]
    by_cases hvb : v ∈ β.1.support
    · simp only [G, dif_pos (And.intro hvb hvt)]
      rw [if_pos (hsupp.mpr hvb), hsub, koszulFinsetSign_def]
      rfl
    · simp only [G, dif_neg (fun h : v ∈ β.1.support ∧ v ∉ t.1.val => hvb h.1)]
      rw [if_neg (fun h => hvb (hsupp.mp h)), mul_zero]

theorem quot_transfer {M U Y : Type} [AddCommGroup M] [Module K M] [AddCommGroup U] [Module K U]
    [AddCommGroup Y] [Module K Y] (G C Bd : Submodule K M) (g : ↥G →ₗ[K] Y) (f : U →ₗ[K] ↥G)
    (hC : ∀ x : M, x ∈ C ↔ ∃ h : x ∈ G, g ⟨x, h⟩ = 0)
    (hB : ∀ x : M, x ∈ Bd ↔ ∃ u, ((f u : ↥G) : M) = x) :
    Module.finrank K (↥C ⧸ Bd.comap C.subtype) =
      Module.finrank K (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) := by
  let e : ↥C ≃ₗ[K] ↥(LinearMap.ker g) :=
    { toFun := fun x => ⟨⟨x.1, ((hC x.1).mp x.2).1⟩, ((hC x.1).mp x.2).2⟩
      invFun := fun y => ⟨y.1.1, (hC _).mpr ⟨y.1.2, y.2⟩⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  refine (Submodule.Quotient.equiv _ _ e ?_).finrank_eq
  ext y
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, hB]
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u, Subtype.ext hu⟩
  · rintro ⟨u, hu⟩; exact ⟨u, congrArg Subtype.val hu⟩

theorem kBetti_decomp' {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (i j : ℕ) :
    kBetti K Δ i j = ∑ β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j,
      Module.finrank K (KoszulSubsetHomology K β.support (srQ_up hΔ β) i) := by
  rw [← Finset.sum_coe_sort (Finset.finsuppAntidiag (Finset.univ : Finset V) j)]
  cases i with
  | zero =>
    have hA := quot_transfer (gradedChain K Δ 0 j) (kCyc K Δ 0 j) (kBnd K Δ 0 j)
      (0 : ↥(gradedChain K Δ 0 j) →ₗ[K] KChain K Δ 0) (fRes Δ 0 j)
      (fun x => ⟨fun h => ⟨h, rfl⟩, fun ⟨h, _⟩ => h⟩)
      (fun x => by
        simp only [kBnd, Submodule.mem_map]
        exact ⟨fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩, fun ⟨u, h⟩ => ⟨u.1, u.2, h⟩⟩)
    have hE := homologyEquivPi (fRes Δ 0 j) (0 : ↥(gradedChain K Δ 0 j) →ₗ[K] KChain K Δ 0)
      (fun β => koszulSubsetBoundary K β.1.support (srQ_up hΔ β.1) 0)
      (fun β => koszulSubsetOutBoundary K β.1.support (srQ_up hΔ β.1) 0)
      (eXe hΔ 1 j) (eXe hΔ 0 j) (fun u β => compat hΔ 0 j u β)
      (fun x => ⟨fun _ => rfl, fun _ _ => rfl⟩)
    unfold kBetti
    rw [hA, hE.finrank_eq, Module.finrank_pi_fintype]
  | succ i' =>
    have hA := quot_transfer (gradedChain K Δ (i' + 1) j) (kCyc K Δ (i' + 1) j) (kBnd K Δ (i' + 1) j)
      ((Dk K Δ i').comp (gradedChain K Δ (i' + 1) j).subtype) (fRes Δ (i' + 1) j)
      (fun x => by
        simp only [kCyc, Submodule.mem_inf, LinearMap.mem_ker]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩)
      (fun x => by
        simp only [kBnd, Submodule.mem_map]
        exact ⟨fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩, fun ⟨u, h⟩ => ⟨u.1, u.2, h⟩⟩)
    have hE := homologyEquivPi (fRes Δ (i' + 1) j) ((Dk K Δ i').comp (gradedChain K Δ (i' + 1) j).subtype)
      (fun β => koszulSubsetBoundary K β.1.support (srQ_up hΔ β.1) (i' + 1))
      (fun β => koszulSubsetOutBoundary K β.1.support (srQ_up hΔ β.1) (i' + 1))
      (eXe hΔ (i' + 2) j) (eXe hΔ (i' + 1) j) (fun u β => compat hΔ (i' + 1) j u β)
      (fun x => by
        change (∀ β, koszulSubsetBoundary K β.1.support (srQ_up hΔ β.1) i' (eX hΔ (i' + 1) j x β) = 0) ↔
          Dk K Δ i' x.1 = 0
        simp only [compat hΔ i' j x]
        constructor
        · intro h
          have h0 : eX hΔ i' j (fRes Δ i' j x) = 0 := funext h
          have h1 : fRes Δ i' j x = 0 := (eX_injective hΔ i' j) (h0.trans (map_zero _).symm)
          exact congrArg Subtype.val h1
        · intro h β
          have h1 : fRes Δ i' j x = 0 := Subtype.ext h
          rw [h1, map_zero]
          rfl)
    unfold kBetti
    rw [hA, hE.finrank_eq, Module.finrank_pi_fintype]

end Dec

/-- total degree `j` splits into the multidegrees `β` with `|β| = j`. -/
theorem kBetti_decomp (K : Type) [Field K] [Fintype V] [DecidableEq V] (Δ : Finset (Finset V))
    (hΔ : IsComplex Δ) (i j : ℕ) :
    kBetti K Δ i j = ∑ β ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) j,
      Module.finrank K (KoszulSubsetHomology K β.support (srQ_up hΔ β) i) := by
  obtain rfl : ‹DecidableEq V› = (LinearOrder.toDecidableEq : DecidableEq V) := Subsingleton.elim _ _
  exact kBetti_decomp' hΔ i j

theorem finrank_homology_add {K U X Z : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup X]
    [Module K X] [AddCommGroup Z] [Module K Z] [FiniteDimensional K X]
    (f : U →ₗ[K] X) (g : X →ₗ[K] Z) (hfg : ∀ u, g (f u) = 0) :
    Module.finrank K (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) +
      Module.finrank K (LinearMap.range g) + Module.finrank K (LinearMap.range f) =
        Module.finrank K X := by
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨u, rfl⟩
    exact hfg u
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range f).comap (LinearMap.ker g).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker g
  omega

theorem bdK_comp (K : Type) [Field K] {D : Finset (Finset V)} (hD : IsComplex D) (q : ℤ)
    (x : ChainsK K D (q + 1)) : bdK K D q (q - 1) (bdK K D (q + 1) q x) = 0 := by
  have hint : bdMatrix D q (q - 1) * bdMatrix D (q + 1) q = 0 := by
    ext a b
    have h := congr_fun (HXLATFUAux.Lattice.bd_squared hD (rfl : q + 1 = q + 1) (Pi.single b 1)) a
    rw [Matrix.mul_apply]
    simpa [F1.bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using h
  change Matrix.mulVec ((bdMatrix D q (q - 1)).map (Int.cast : ℤ → K))
    (Matrix.mulVec ((bdMatrix D (q + 1) q).map (Int.cast : ℤ → K)) x) = 0
  have hmap : (bdMatrix D q (q - 1) * bdMatrix D (q + 1) q).map (Int.cast : ℤ → K) =
      (bdMatrix D q (q - 1)).map (Int.cast : ℤ → K) * (bdMatrix D (q + 1) q).map (Int.cast : ℤ → K) :=
    Matrix.map_mul (f := Int.castRingHom K)
  rw [Matrix.mulVec_mulVec, ← hmap, hint]
  simp

/-- One `Fintype` structure on the Koszul indices, used everywhere below. -/
noncomputable instance instFintypeIdx [Fintype V] (W : Finset V) (Q : Finset V → Prop) (i : ℕ) :
    Fintype (KoszulSubsetIdx W Q i) := Fintype.ofFinite _

theorem sum_sdiff_ite {M : Type} [AddCommMonoid M] (W t : Finset V) (f : V → M) :
    ∑ v ∈ W \ t, f v = ∑ v ∈ W, if v ∉ t then f v else 0 := by
  rw [← Finset.sum_filter, Finset.sdiff_eq_filter]

open Classical in
/-- The matrix of the subset Koszul differential. -/
noncomputable def kMat (K : Type) [Field K] (W : Finset V) (Q : Finset V → Prop) (i : ℕ) :
    Matrix (KoszulSubsetIdx W Q i) (KoszulSubsetIdx W Q (i + 1)) K :=
  fun t s => ∑ v ∈ W, if s.1.val = insert v t.1.val ∧ v ∉ t.1.val then koszulFinsetSign K t.1.val v else 0

/-- The sign twist. -/
noncomputable def eps (K : Type) [Field K] (W t : Finset V) : K :=
  (-1 : K) ^ (∑ u ∈ t, (W.filter (· < u)).card)

theorem neg_one_pow_mul_self (K : Type) [Field K] (n : ℕ) : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
  rw [← mul_pow]; simp

theorem eps_ne_zero (K : Type) [Field K] (W t : Finset V) : eps K W t ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem sign_rel (K : Type) [Field K] {W t : Finset V} {v : V} (htW : t ⊆ W) (hvt : v ∉ t) :
    koszulFinsetSign K t v = eps K W t * ((F1.sign (W \ t) v : ℤ) : K) * eps K W (insert v t) := by
  have hc : (W.filter (· < v)).card = (t.filter (· < v)).card + ((W \ t).filter (· < v)).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter Finset.disjoint_sdiff), ← Finset.filter_union,
      Finset.union_sdiff_of_subset htW]
  unfold eps
  rw [Finset.sum_insert hvt, pow_add, koszulFinsetSign_def, F1.sign, hc]
  push_cast
  set a := (t.filter (· < v)).card
  set b := ((W \ t).filter (· < v)).card
  set E := ∑ u ∈ t, (W.filter (· < u)).card
  calc (-1 : K) ^ a = ((-1) ^ E * (-1) ^ E) * ((-1) ^ b * (-1) ^ b) * (-1) ^ a := by
        rw [neg_one_pow_mul_self, neg_one_pow_mul_self]; ring
    _ = _ := by ring

open Classical in
theorem kBoundary_eq (K : Type) [Field K] [Fintype V] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ) :
    koszulSubsetBoundary K W hQ i = (kMat K W Q i).mulVecLin := by
  refine LinearMap.ext fun g => funext fun t => ?_
  rw [koszulSubsetBoundary_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  simp only [kMat, Finset.sum_mul]
  rw [Finset.sum_comm]
  let F : V → K := fun v => if h : v ∈ W ∧ v ∉ t.1.val then
    koszulFinsetSign K t.1.val v * g (koszulSubsetInsert hQ t h.1 h.2) else 0
  have hR : ∀ v ∈ W, (∑ s : KoszulSubsetIdx W Q (i + 1),
      (if s.1.val = insert v t.1.val ∧ v ∉ t.1.val then koszulFinsetSign K t.1.val v else 0) * g s) =
      F v := by
    intro v hvW
    by_cases h : v ∈ W ∧ v ∉ t.1.val
    · simp only [F, dif_pos h]
      rw [Finset.sum_eq_single (koszulSubsetInsert hQ t h.1 h.2)]
      · rw [if_pos ⟨rfl, h.2⟩]
      · intro s _ hs
        rw [if_neg (fun hc => hs (Subtype.ext (Subtype.ext hc.1))), zero_mul]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · simp only [F, dif_neg h]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg (fun hc => h ⟨hvW, hc.2⟩), zero_mul]
  rw [Finset.sum_congr rfl hR, ← Finset.sum_filter_of_ne (p := fun v => v ∉ t.1.val)]
  · rw [← Finset.sum_attach (W.filter (· ∉ t.1.val)) F]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h : v.1 ∈ W ∧ v.1 ∉ t.1.val := Finset.mem_filter.mp v.2
    simp only [F, dif_pos h]
  · intro v _ hv
    by_contra hn
    exact hv (dif_neg (fun h => h.2 hn))

/-- Faces of `Δ|_W` against Koszul indices: `t ↦ W \ t`. -/
noncomputable def eqv (Δ : Finset (Finset V)) (W : Finset V) [DecidablePred fun s : Finset V => s ⊆ W]
    {Q : Finset V → Prop} (hQW : ∀ t ⊆ W, Q t ↔ W \ t ∈ Δ) (i : ℕ) (q : ℤ)
    (hq : q = (W.card : ℤ) - i - 1) :
    KoszulSubsetIdx W Q i ≃ faces (Δ.filter fun s => s ⊆ W) q where
  toFun t := ⟨W \ t.1.val, by
    have hti : t.1.val.card = i := Set.powersetCard.mem_iff.mp t.1.prop
    have hle := Finset.card_le_card t.2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hQW _ t.2.1).mp t.2.2, Finset.sdiff_subset⟩, ?_⟩
    rw [Finset.card_sdiff_of_subset t.2.1]
    push_cast [hle]
    omega⟩
  invFun σ := by
    have h1 := Finset.mem_filter.mp σ.2
    have h2 := Finset.mem_filter.mp h1.1
    have hle := Finset.card_le_card h2.2
    exact ⟨⟨W \ σ.1, Set.powersetCard.mem_iff.mpr (by
        rw [Finset.card_sdiff_of_subset h2.2]
        have := h1.2
        omega)⟩, Finset.sdiff_subset,
      (hQW _ Finset.sdiff_subset).mpr (by rw [Finset.sdiff_sdiff_eq_self h2.2]; exact h2.1)⟩
  left_inv t := Subtype.ext (Subtype.ext (Finset.sdiff_sdiff_eq_self t.2.1))
  right_inv σ := Subtype.ext (Finset.sdiff_sdiff_eq_self
    (Finset.mem_filter.mp (Finset.mem_filter.mp σ.2).1).2)

open Classical in
theorem rank_bd (K : Type) [Field K] [Fintype V] (Δ : Finset (Finset V)) (W : Finset V)
    [DecidablePred fun s : Finset V => s ⊆ W] {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    (hQW : ∀ t ⊆ W, Q t ↔ W \ t ∈ Δ) (i : ℕ) (q : ℤ) (hq : q = (W.card : ℤ) - i - 1) :
    Module.finrank K (LinearMap.range (koszulSubsetBoundary K W hQ i)) =
      Module.finrank K (LinearMap.range (bdK K (Δ.filter fun s => s ⊆ W) q (q - 1))) := by
  let e := eqv Δ W hQW i q hq
  let e' := eqv Δ W hQW (i + 1) (q - 1) (by rw [hq]; push_cast; ring)
  let B : Matrix (faces (Δ.filter fun s => s ⊆ W) q) (faces (Δ.filter fun s => s ⊆ W) (q - 1)) K :=
    Matrix.transpose ((bdMatrix (Δ.filter fun s => s ⊆ W) q (q - 1)).map (Int.cast : ℤ → K))
  have hM : kMat K W Q i = Matrix.diagonal (fun t : KoszulSubsetIdx W Q i => eps K W t.1.val) *
      B.submatrix e e' * Matrix.diagonal (fun s : KoszulSubsetIdx W Q (i + 1) => eps K W s.1.val) := by
    ext t s
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
    simp only [B, Matrix.transpose_apply, Matrix.map_apply, bdMatrix, kMat]
    change _ = eps K W t.1.val * ((∑ v ∈ W \ t.1.val,
      if (W \ t.1.val).erase v = W \ s.1.val then F1.sign (W \ t.1.val) v else 0 : ℤ) : K) *
        eps K W s.1.val
    push_cast
    rw [sum_sdiff_ite, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hvW => ?_
    by_cases hvt : v ∈ t.1.val
    · simp [hvt]
    · by_cases hs : s.1.val = insert v t.1.val
      · rw [if_pos ⟨hs, hvt⟩, if_pos hvt, if_pos (by rw [hs, Finset.sdiff_insert]), hs]
        exact sign_rel K t.2.1 hvt
      · rw [if_neg (fun h => hs h.1), if_pos hvt, if_neg, mul_zero, zero_mul]
        intro h
        apply hs
        have hins : insert v t.1.val ⊆ W := Finset.insert_subset hvW t.2.1
        rw [← Finset.sdiff_insert] at h
        rw [← Finset.sdiff_sdiff_eq_self s.2.1, ← h, Finset.sdiff_sdiff_eq_self hins]
  rw [kBoundary_eq K W hQ i]
  have e1 : ∀ {m n : Type} {_ : Fintype n} (A : Matrix m n K),
      Module.finrank K (LinearMap.range A.mulVecLin) = A.rank := fun _ => rfl
  rw [e1, bdK, e1]
  have hu : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : ι → Finset V),
      IsUnit (Matrix.diagonal (fun x => eps K W (f x))).det := by
    intro ι _ _ f
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => eps_ne_zero K W (f x)
  rw [hM, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hu _ _), Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hu _ _),
    Matrix.rank_submatrix, Matrix.rank_transpose]

theorem sq_core (K : Type) [Field K] [Fintype V] (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (W : Finset V) [DecidablePred fun s : Finset V => s ⊆ W] {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    (hQW : ∀ t ⊆ W, Q t ↔ W \ t ∈ Δ) (i : ℕ) :
    Module.finrank K (KoszulSubsetHomology K W hQ i) =
      Module.finrank K (homologyK K (Δ.filter fun s => s ⊆ W) ((W.card : ℤ) - i - 1)) := by
  classical
  have hD : IsComplex (Δ.filter fun s => s ⊆ W) :=
    ⟨Finset.mem_filter.mpr ⟨hΔ.1, Finset.empty_subset _⟩, fun s hs t ht =>
      Finset.mem_filter.mpr ⟨hΔ.2 s (Finset.mem_filter.mp hs).1 t ht,
        ht.trans (Finset.mem_filter.mp hs).2⟩⟩
  set q : ℤ := (W.card : ℤ) - i - 1 with hq
  have hK := finrank_homology_add (koszulSubsetBoundary K W hQ i) (koszulSubsetOutBoundary K W hQ i)
    (by
      intro u
      cases i with
      | zero => rfl
      | succ i' => exact LinearMap.congr_fun (koszulSubsetBoundary_comp_eq_zero K W hQ i') u)
  have hS := finrank_homology_add (bdK K (Δ.filter fun s => s ⊆ W) (q + 1) q)
    (bdK K (Δ.filter fun s => s ⊆ W) q (q - 1)) (bdK_comp K hD q)
  have hX : Module.finrank K (KoszulSubsetChain K W Q i) =
      Module.finrank K (ChainsK K (Δ.filter fun s => s ⊆ W) q) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr (eqv Δ W hQW i q hq)
  have hr1 := rank_bd K Δ W hQ hQW i q hq
  have hr2 : Module.finrank K (LinearMap.range (koszulSubsetOutBoundary K W hQ i)) =
      Module.finrank K (LinearMap.range (bdK K (Δ.filter fun s => s ⊆ W) (q + 1) q)) := by
    cases i with
    | zero =>
      have hempty : IsEmpty (faces (Δ.filter fun s => s ⊆ W) (q + 1)) := ⟨fun σ => by
        have h1 := Finset.mem_filter.mp σ.2
        have h2 := Finset.card_le_card (Finset.mem_filter.mp h1.1).2
        have h3 := h1.2
        simp only [hq] at h3
        push_cast at h3
        omega⟩
      have hle := LinearMap.finrank_range_le (bdK K (Δ.filter fun s => s ⊆ W) (q + 1) q)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero] at hle
      change Module.finrank K (LinearMap.range (0 : KoszulSubsetChain K W Q 0 →ₗ[K] _)) = _
      rw [LinearMap.range_zero, finrank_bot]
      omega
    | succ i' =>
      change Module.finrank K (LinearMap.range (koszulSubsetBoundary K W hQ i')) = _
      rw [rank_bd K Δ W hQ hQW i' (q + 1) (by rw [hq]; push_cast; ring), add_sub_cancel_right]
  change Module.finrank K (LinearMap.ker (koszulSubsetOutBoundary K W hQ i) ⧸ _) =
    Module.finrank K (LinearMap.ker (bdK K (Δ.filter fun s => s ⊆ W) q (q - 1)) ⧸ _)
  omega

/-- the block of `1_Y` is the cochain complex of `Δ|_Y`. -/
theorem finrank_sqfree (K : Type) [Field K] [Fintype V] (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (Y : Finset V) [DecidablePred fun s : Finset V => s ⊆ Y] (i : ℕ) :
    Module.finrank K (KoszulSubsetHomology K (koszulMultidegreeIndicator Y).support
        (srQ_up hΔ (koszulMultidegreeIndicator Y)) i) =
      Module.finrank K (homologyK K (Δ.filter fun s => s ⊆ Y) ((Y.card : ℤ) - i - 1)) := by
  have hW : (koszulMultidegreeIndicator Y).support = Y := support_koszulMultidegreeIndicator Y
  have hQW : ∀ t ⊆ (koszulMultidegreeIndicator Y).support,
      srQ Δ (koszulMultidegreeIndicator Y) t ↔ (koszulMultidegreeIndicator Y).support \ t ∈ Δ := by
    intro t _
    unfold srQ
    rw [hW]
    have : (koszulMultidegreeIndicator Y - koszulMultidegreeIndicator t).support = Y \ t := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, koszulMultidegreeIndicator_apply,
        Finset.mem_sdiff]
      by_cases a : v ∈ Y <;> by_cases b : v ∈ t <;> simp [a, b]
    rw [this]
  have key : ∀ (W : Finset V) (hWY : W = Y)
      (hQ' : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W →
        srQ Δ (koszulMultidegreeIndicator Y) s₁ → srQ Δ (koszulMultidegreeIndicator Y) s₂)
      (hQW' : ∀ t ⊆ W, srQ Δ (koszulMultidegreeIndicator Y) t ↔ W \ t ∈ Δ),
      Module.finrank K (KoszulSubsetHomology K W hQ' i) =
        Module.finrank K (homologyK K (Δ.filter fun s => s ⊆ Y) ((Y.card : ℤ) - i - 1)) := by
    intro W hWY hQ' hQW'
    subst hWY
    exact sq_core K Δ hΔ W hQ' hQW' i
  exact key _ hW (srQ_up hΔ _) hQW

end SR

open Classical in
theorem hochk_core (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V]
    (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (i j : ℕ) :
    kBetti K Δ i j =
      ∑ Y ∈ (Finset.univ : Finset (Finset V)).filter (fun Y => Y.card = j),
        Module.finrank K (P1C75F.homologyK K (Δ.filter fun s => s ⊆ Y) ((j : ℤ) - i - 1)) := by
  rw [kBetti_decomp K Δ hΔ i j,
    ← Finset.sum_filter_add_sum_filter_not _ (fun β : V →₀ ℕ => ∀ v, β v ≤ 1)]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun β : V →₀ ℕ => ¬ ∀ v, β v ≤ 1) _), add_zero]
  · symm
    refine Finset.sum_nbij' (fun Y => koszulMultidegreeIndicator Y) (fun β => β.support)
      ?_ ?_ ?_ ?_ ?_
    · intro Y hY
      have hc := (Finset.mem_filter.mp hY).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩
      · rw [sum_ind, hc]
      · intro v
        rw [koszulMultidegreeIndicator_apply]
        split_ifs <;> omega
    · intro β hβ
      obtain ⟨hA, hsq⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hs := (Finset.mem_finsuppAntidiag.mp hA).1
      rw [← sqfree_eq β hsq, sum_ind] at hs
      exact hs
    · intro Y _
      exact support_koszulMultidegreeIndicator Y
    · intro β hβ
      exact sqfree_eq β (Finset.mem_filter.mp hβ).2
    · intro Y hY
      have hc := (Finset.mem_filter.mp hY).2
      rw [finrank_sqfree K Δ hΔ Y i, hc]
  · intro β hβ
    have hn := (Finset.mem_filter.mp hβ).2
    push Not at hn
    obtain ⟨v, hv⟩ := hn
    exact finrank_nonsqfree K hΔ β (v₀ := v) (by omega) i

end HochPort

theorem P1HOCHK.hochk : P1C63R.HOCHK := by
  intro K _ V _ _ _ Δ hΔ i j
  exact HochPort.hochk_core K V Δ hΔ i j

namespace P1HOCHK
open F1 F16 FUSS P1OF P1KOSZ
attribute [local instance] FUSS.FussVtx.linearOrder
open Classical in

theorem c63r : ∀ (K : Type) [Field K] (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W]
    [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      P1C63R.LASTMOD K (P1T51B.cpfPos cs χ m) (Fintype.card B) ∧
      (IsIrreducible M → P1C63R.LASTMOD K (cpfL cs χ m) (Fintype.card B)) :=
  P1C63R.unitProof_P1C63R hochk
end P1HOCHK

namespace P1HOCHK
open F1 F16 FUSS P1OF P1KOSZ
attribute [local instance] FUSS.FussVtx.linearOrder
open Classical in

theorem c63rf : ∀ (K : Type) [Field K] (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W]
    [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      P1C63R.LASTMOD K (cpfL cs χ m) (Fintype.card B) :=
  P1C63RF.unitProof_P1C63RF hochk

theorem unitProof_P1HOCHK : UNIT_P1HOCHK := hochk
end P1HOCHK
