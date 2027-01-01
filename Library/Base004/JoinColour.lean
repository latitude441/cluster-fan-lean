/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Defs
public import Library.Base001.Main
public import Library.Base002.CsContract
public import Library.Base002.JoinLinks
public import Library.Base002.JoinChain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4.JoinColour

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- the library's `induced_join`. -/
theorem induced_join' (K : Finset (Finset V)) (L : Finset (Finset V')) (W : Finset V)
    (W' : Finset V') :
    induced (join K L) (joinFace W W') = join (induced K W) (induced L W') := by
  ext u
  rw [join_eq_F2, join_eq_F2, joinFace_eq_F2, F1.Glue.mem_induced_iff, F2.JoinLinks.mem_join_iff,
    F2.JoinLinks.mem_join_iff, F1.Glue.mem_induced_iff, F1.Glue.mem_induced_iff,
    F2.JoinLinks.subset_iff_parts, F2.JoinLinks.joinL_joinFace, F2.JoinLinks.joinR_joinFace]
  tauto

/-- the library's `compl_joinFace`. -/
theorem compl_joinFace' [Fintype V] [Fintype V'] (W : Finset V) (W' : Finset V') :
    (joinFace W W')ᶜ = joinFace Wᶜ W'ᶜ := by
  exact F2.JoinChain.compl_joinFace W W'

/-- (suggested; the complementary colour class of a coloured join is the join of the
complementary colour classes. -/
theorem induced_join_compl [Fintype V] [Fintype V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (W : Finset V) (W' : Finset V') :
    induced (join K L) (joinFace W W')ᶜ = join (induced K Wᶜ) (induced L W'ᶜ) := by
  rw [compl_joinFace' W W']
  exact induced_join' K L Wᶜ W'ᶜ

/-- the library's `dim_join`. -/
theorem dim_join' (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : IsComplex K)
    (hL : IsComplex L) : dim (join K L) = dim K + dim L + 1 := by
  exact F2.JoinLinks.dim_join K L hK.1 hL.1

/-- the library's `join_dim_colour`. -/
theorem join_dim_colour' [Fintype V] [Fintype V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (hK : IsComplex K) (hL : IsComplex L) (W : Finset V) (W' : Finset V') :
    dim (induced (join K L) (joinFace W W')) + dim (induced (join K L) (joinFace W W')ᶜ) =
      (dim (induced K W) + dim (induced K Wᶜ)) + (dim (induced L W') + dim (induced L W'ᶜ)) + 2 := by
  rw [induced_join', induced_join_compl,
    dim_join' _ _ (F1.Sphere.isComplex_induced K W hK) (F1.Sphere.isComplex_induced L W' hL),
    dim_join' _ _ (F1.Sphere.isComplex_induced K Wᶜ hK) (F1.Sphere.isComplex_induced L W'ᶜ hL)]
  ring

theorem join_completion' [Fintype V] [Fintype V'] (hfac : CompletionFacetsProp (V ⊕ₗ V'))
    (hdcm : CompletionDoublyCMProp (V ⊕ₗ V')) (K : Finset (Finset V)) (L : Finset (Finset V'))
    (p q : ℤ) (W : Finset V) (W' : Finset V') (hK : IsHomologySphere K p)
    (hL : IsHomologySphere L q) (hW : dim (induced K W) + dim (induced K Wᶜ) ≤ p - 1)
    (hW' : dim (induced L W') + dim (induced L W'ᶜ) ≤ q - 1) :
    IsHomologySphere (join K L) (p + q + 1) ∧
      dim (induced (join K L) (joinFace W W')) + dim (induced (join K L) (joinFace W W')ᶜ) =
        (p + q + 1) - 1 ∧
      IsDoublyCM (induced (join K L) (joinFace W W')) ∧
      IsDoublyCM (induced (join K L) (joinFace W W')ᶜ) := by
  have hS : IsHomologySphere (join K L) (p + q + 1) :=
    F2.JoinLinks.join_isHomologySphere'
      (F2.JoinChain.joinVanishProp_of F2.CsContract.contractProp F2.CsContract.contractProp)
      F2.JoinChain.joinTopProp K L p q hK hL
  have hle : dim (induced (join K L) (joinFace W W')) + dim (induced (join K L) (joinFace W W')ᶜ) ≤
      (p + q + 1) - 1 := by
    rw [join_dim_colour' K L hK.1 hL.1 W W']
    linarith
  exact ⟨hS, (hfac (join K L) (p + q + 1) (joinFace W W') hS hle).2.2.1,
    hdcm (join K L) (p + q + 1) (joinFace W W') hS hle⟩

end F4.JoinColour
