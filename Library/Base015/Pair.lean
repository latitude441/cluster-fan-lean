/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Basic
public import Library.Base015.Glue
public import Library.Base015.Cite
public import Library.Base015.Func
public import Library.Base001.Sphere
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Pair

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section PairExtra

variable {V : Type} [LinearOrder V]

/-- `OntoAt K A i` holds if `H~_i(A; ℤ) = 0` (a map onto a zero group); any `K`, `A`. -/
theorem ontoAt_of_subsingleton (K A : Finset (Finset V)) (i : ℤ) (h : Subsingleton (homology A i)) :
    OntoAt K A i := by
  intro y
  exact ⟨0, Subsingleton.elim _ _⟩

end PairExtra

section PAIR

variable {V : Type} [LinearOrder V]

theorem pair_induced (K : Finset (Finset V)) (V0 : Finset V) (hK : IsComplex K) :
    IsComplex (induced K V0) ∧ induced K V0 ⊆ K := by
  exact ⟨F1.Sphere.isComplex_induced K V0 hK, Finset.filter_subset _ _⟩

theorem pair_induced_mono (K : Finset (Finset V)) (V0 VA : Finset V) (h : VA ⊆ V0) :
    induced K VA ⊆ induced K V0 ∧ induced (induced K V0) VA = induced K VA := by
  refine ⟨fun s hs => ?_, ?_⟩
  · simp only [induced, Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.trans h⟩
  · ext s
    simp only [induced, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hs, _⟩, hsa⟩
      exact ⟨hs, hsa⟩
    · rintro ⟨hs, hsa⟩
      exact ⟨⟨hs, hsa.trans h⟩, hsa⟩

/-- `coker δ_{i+1} ≅ im b_i`. -/
theorem pair_coker (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) :
    Nonempty ((homology A i ⧸ LinearMap.range (connHom K A (i + 1) i)) ≃ₗ[ℤ]
      ↥(LinearMap.range (inclHom A K i))) := by
  exact ⟨(Submodule.quotEquivOfEq _ _ (Cite.exact_at_base A K hA hK hAK i)).trans
    (inclHom A K i).quotKerEquivRange⟩

/-- `ker δ_i ≅ H~_i(K) / im b_i` (with the cokernel half: the short
exact sequence `0 → coker δ_{i+1} → H~_i(K) → ker δ_i → 0`). -/
theorem pair_ker (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) :
    Nonempty (↥(LinearMap.ker (connHom K A i (i - 1))) ≃ₗ[ℤ]
      (homology K i ⧸ LinearMap.range (inclHom A K i))) := by
  exact ⟨(LinearEquiv.ofEq _ _ (Cite.exact_at_rel A K hA hK hAK i).symm).trans
    ((relProjHom K A i).quotKerEquivRange.symm.trans
      (Submodule.quotEquivOfEq _ _ (Cite.exact_at_total A K hA hK hAK i).symm))⟩

theorem ontoAt_iff_inclHom_eq_zero (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (i : ℤ) : OntoAt K A i ↔ inclHom A K i = 0 := by
  unfold OntoAt
  rw [← LinearMap.range_eq_top, Cite.exact_at_base A K hA hK hAK i, LinearMap.ker_eq_top]

theorem injAt_iff_surjective_inclHom (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (i : ℤ) : InjAt K A i ↔ Function.Surjective (inclHom A K i) := by
  unfold InjAt
  rw [← LinearMap.ker_eq_bot, ← Cite.exact_at_rel A K hA hK hAK i, LinearMap.range_eq_bot,
    ← LinearMap.ker_eq_top, ← Cite.exact_at_total A K hA hK hAK i, LinearMap.range_eq_top]

/-- If `H_(i+1)(K, A; ℤ) = 0`, then `OntoAt K A i` holds if and only if `H~_i(A; ℤ) = 0`. (Any `K`, `A`.) -/
theorem ontoAt_iff_of_relHomology (K A : Finset (Finset V)) (i : ℤ)
    (h : Subsingleton (relHomology K A (i + 1))) : OntoAt K A i ↔ Subsingleton (homology A i) := by
  constructor
  · intro hs
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    rw [Subsingleton.elim a b]
  · intro hA
    exact ontoAt_of_subsingleton K A i hA

/-- (Any `K`, `A`.) -/
theorem injAt_of_relHomology (K A : Finset (Finset V)) (i : ℤ)
    (h : Subsingleton (relHomology K A i)) : InjAt K A i := by
  intro a b _
  exact Subsingleton.elim a b

end PAIR

section LES

variable {V : Type} [LinearOrder V]

/-- the shifted degree also sits inside instance terms, so it is never rewritten. -/
theorem exact_base' (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (m k : ℤ) (h : m = k + 1) :
    LinearMap.range (connHom K A m k) = LinearMap.ker (inclHom A K k) := by
  subst h
  exact Cite.exact_at_base A K hA hK hAK k

/-- `H~_i(K; -/
theorem les_pair (K : Finset (Finset V)) (V0 : Finset V) (hK : IsComplex K) (i : ℤ) :
    Subsingleton (homology K i) ↔ OntoAt K (induced K V0) i ∧ InjAt K (induced K V0) i := by
  have h := pair_induced K V0 hK
  exact Cite.vanish_iff_conn (induced K V0) K h.1 hK h.2 i

/--
`H_n(K, A; ℤ) = 0` iff `b_n` is onto and `b_{n-1}` is injective. -/
theorem relHomology_subsingleton_iff (A K : Finset (Finset V)) (hA : IsComplex A)
    (hK : IsComplex K) (hAK : A ⊆ K) (n : ℤ) :
    Subsingleton (relHomology K A n) ↔
      Function.Surjective (inclHom A K n) ∧ Function.Injective (inclHom A K (n - 1)) := by
  have hb := exact_base' A K hA hK hAK n (n - 1) (by ring)
  have ht := Cite.exact_at_total A K hA hK hAK n
  have hr := Cite.exact_at_rel A K hA hK hAK n
  constructor
  · intro h
    have hj : relProjHom K A n = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
    have hd : connHom K A n (n - 1) = 0 := LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.range_eq_top, ht, LinearMap.ker_eq_top]
      exact hj
    · rw [← LinearMap.ker_eq_bot, ← hb, LinearMap.range_eq_bot]
      exact hd
  · rintro ⟨hs, hi⟩
    have hj : relProjHom K A n = 0 := by
      rw [← LinearMap.ker_eq_top, ← ht, LinearMap.range_eq_top]
      exact hs
    have hinj : Function.Injective (connHom K A n (n - 1)) := by
      rw [← LinearMap.ker_eq_bot, ← hr, LinearMap.range_eq_bot]
      exact hj
    have hd : connHom K A n (n - 1) = 0 := by
      rw [← LinearMap.range_eq_bot, hb, LinearMap.ker_eq_bot]
      exact hi
    refine ⟨fun x y => hinj ?_⟩
    rw [hd, LinearMap.zero_apply, LinearMap.zero_apply]

end LES

section LV15

variable {V : Type} [LinearOrder V]

theorem lv_iff_pair (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K) :
    LowerVanishing K ↔ ∀ i : ℤ, i < dim K → OntoAt K A i ∧ InjAt K A i := by
  unfold LowerVanishing
  exact forall_congr' fun i => imp_congr_right fun _ => Cite.vanish_iff_conn A K hA hK hAK i

theorem lv_iff_pair_of_record (K : Finset (Finset V)) (V0 : Finset V) (hK : IsComplex K) :
    LowerVanishing K ↔
      ∀ i : ℤ, i < dim K → OntoAt K (induced K V0) i ∧ InjAt K (induced K V0) i := by
  have h := pair_induced K V0 hK
  exact lv_iff_pair (induced K V0) K h.1 hK h.2

end LV15

end F15.Pair
