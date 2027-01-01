/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Basic
public import Library.Base015.Glue
public import Library.Base015.Cite

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Func

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section Func

variable {V : Type} [LinearOrder V]

/-- extension by zero composes along `A ⊆ B` (any `C`): `ε_{B,C} ∘ ε_{A,B} = ε_{A,C}`. -/
theorem extZero_comp (A B C : Finset (Finset V)) (hAB : A ⊆ B) (n : ℤ) :
    (extZero B C n).comp (extZero A B n) = extZero A C n := by
  have hf : faces A n ⊆ faces B n := fun s hs => by
    simp only [faces, Finset.mem_filter] at hs ⊢
    exact ⟨hAB hs.1, hs.2⟩
  refine LinearMap.ext fun c => funext fun t => ?_
  simp only [LinearMap.comp_apply, extZero, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hA : (t : Finset V) ∈ faces A n
  · rw [dite_eq_left (hf hA), dite_eq_left hA]
  · by_cases hB : (t : Finset V) ∈ faces B n
    · rw [dite_eq_left hB, dite_eq_right hA]
    · rw [dite_eq_right hB, dite_eq_right hA]

/-- extension by zero from a set of faces to itself is the identity. -/
theorem extZero_self (A : Finset (Finset V)) (n : ℤ) : extZero A A n = LinearMap.id := by
  refine LinearMap.ext fun c => funext fun t => ?_
  simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  rw [dite_eq_left t.2]

/-- For complexes `A ⊆ B` and any `C ⊇ B`:
`(B → C)_* ∘ (A → B)_* = (A → C)_*` on `H~_n(-; ℤ)`. -/
theorem inclHom_comp (A B C : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (hBC : B ⊆ C) (n : ℤ) : (inclHom B C n).comp (inclHom A B n) = inclHom A C n := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun z => ?_
  have hz1 : extZero A B n z ∈ LinearMap.ker (bd B n (n - 1)) := by
    rw [LinearMap.mem_ker, bd_extZero hA.2 hAB, LinearMap.mem_ker.1 z.2, map_zero]
  have hz2 : extZero B C n (extZero A B n z) ∈ LinearMap.ker (bd C n (n - 1)) := by
    rw [LinearMap.mem_ker, bd_extZero hB.2 hBC, LinearMap.mem_ker.1 hz1, map_zero]
  have hz3 : extZero A C n z ∈ LinearMap.ker (bd C n (n - 1)) := by
    rw [LinearMap.mem_ker, bd_extZero hA.2 (hAB.trans hBC), LinearMap.mem_ker.1 z.2, map_zero]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Cite.inclHom_mk A B hA hAB n z hz1, Cite.inclHom_mk B C hB hBC n ⟨_, hz1⟩ hz2,
    Cite.inclHom_mk A C hA (hAB.trans hBC) n z hz3]
  congr 1
  apply Subtype.ext
  show extZero B C n (extZero A B n z) = extZero A C n z
  rw [← LinearMap.comp_apply, extZero_comp A B C hAB n]

end Func

end F15.Func
