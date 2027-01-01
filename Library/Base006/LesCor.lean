/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base006.Defs
public import Library.Base005.Cor

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F6.LesCor

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

theorem vanish_iff_conn' (hE1 : ExactBaseProp V) (hE2 : ExactTotalProp V) (hE3 : ExactRelProp V)
    (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    Subsingleton (homology B n) ↔
      (Function.Surjective (connHom B A (n + 1) n) ∧ Function.Injective (connHom B A n (n - 1))) := by
  exact F5.Cor.subsingleton_iff_of_exact (connHom B A (n + 1) n) (inclHom A B n) (relProjHom B A n)
    (connHom B A n (n - 1)) (hE1 A B hA hB hAB n) (hE2 A B hA hB hAB n).symm (hE3 A B hA hB hAB n)

theorem incl_bijective_of_rel' (hE1 : ExactBaseProp V) (hE2 : ExactTotalProp V)
    (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ)
    (h0 : Subsingleton (relHomology B A n)) (h1 : Subsingleton (relHomology B A (n + 1))) :
    Function.Bijective (inclHom A B n) := by
  refine ⟨(injective_iff_map_eq_zero (inclHom A B n)).2 fun x hx => ?_, fun h => ?_⟩
  · have hm : x ∈ LinearMap.ker (inclHom A B n) := LinearMap.mem_ker.mpr hx
    rw [← hE1 A B hA hB hAB n] at hm
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hm
    rw [@Subsingleton.elim _ h1 y 0, map_zero]
  · have hm : h ∈ LinearMap.ker (relProjHom B A n) :=
      LinearMap.mem_ker.mpr (@Subsingleton.elim _ h0 _ _)
    rw [← hE2 A B hA hB hAB n] at hm
    exact LinearMap.mem_range.mp hm

end F6.LesCor
