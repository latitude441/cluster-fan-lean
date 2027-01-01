/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Struct
public import Library.Base012.Link
public import Library.Base012.Kun
public import Library.Base012.Dim
public import Library.Base012.Var
public import Library.Base012.Top
public import Library.Base012.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section STRUCT

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB]

theorem blockComplex_eq_noEdge (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) : blockComplex A B MA MB = noEdgeComplex A B (MA ×ˢ MB) := by
  exact Struct.blockComplex_eq_noEdge A B MA MB

theorem blockComplex_isComplex (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) : IsComplex (blockComplex A B MA MB) := by
  exact Struct.blockComplex_isComplex A B MA MB hA hB

theorem blockComplex_eq_union [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) :
    blockComplex A B MA MB = join (induced A MAᶜ) B ∪ join A (induced B MBᶜ) := by
  exact Struct.blockComplex_eq_union A B MA MB

theorem join_inter_join [Fintype VA] [Fintype VB] (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) :
    join (induced A MAᶜ) B ∩ join A (induced B MBᶜ) = join (induced A MAᶜ) (induced B MBᶜ) := by
  exact Struct.join_inter_join A B MA MB

theorem blockComplex_bad_independent (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB) :
    IsIndependent (blockComplex A B MA MB) (joinFace MA MB) := by
  exact Struct.blockComplex_bad_independent A B MA MB hIA hIB

theorem induced_blockComplex_good [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) :
    induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ = join (induced A MAᶜ) (induced B MBᶜ) := by
  exact Struct.induced_blockComplex_good A B MA MB

theorem card_inter_bad [Fintype VA] [Fintype VB] (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hIA : IsIndependent A MA) (hIB : IsIndependent B MB) :
    ∀ s ∈ blockComplex A B MA MB, s ∉ join (induced A MAᶜ) (induced B MBᶜ) →
      (s ∩ joinFace MA MB).card = 1 := by
  exact Struct.card_inter_bad A B MA MB hA hB hIA hIB

theorem induced_blockComplex_left [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) (hB : IsComplex B) :
    induced (blockComplex A B MA MB) (joinFace (Finset.univ : Finset VA) (∅ : Finset VB)) =
      join A ({∅} : Finset (Finset VB)) := by
  exact Struct.induced_blockComplex_left A B MA MB hB

theorem induced_blockComplex_right [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) :
    induced (blockComplex A B MA MB) (joinFace (∅ : Finset VA) (Finset.univ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) B := by
  exact Struct.induced_blockComplex_right A B MA MB hA

theorem simpIso_induced_blockComplex [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A)
    (hB : IsComplex B) :
    SimpIso (induced (blockComplex A B MA MB) (joinFace (Finset.univ : Finset VA) (∅ : Finset VB))) A ∧
      SimpIso (induced (blockComplex A B MA MB) (joinFace (∅ : Finset VA) (Finset.univ : Finset VB)))
        B := by
  exact Struct.simpIso_induced_blockComplex A B MA MB hA hB

end STRUCT

section LINK

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

/--
`lk_X(y) = lk_A(y) * BD` (an equality of Finsets on `VA ⊕ₗ VB`). -/
theorem link_blockComplex_badA (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (y : VA) (hy : y ∈ MA) :
    link (blockComplex A B MA MB) (joinFace {y} (∅ : Finset VB)) =
      join (link A {y}) (induced B MBᶜ) := by
  exact Link.link_blockComplex_badA A B MA MB hA hB y hy

/--
`lk_A(y) ⊆ AD`. -/
theorem link_badA_subset (A : Finset (Finset VA)) (MA : Finset VA) (hA : IsComplex A)
    (hIA : IsIndependent A MA) (y : VA) (hy : y ∈ MA) : link A {y} ⊆ induced A MAᶜ := by
  exact Link.link_badA_subset A MA hA hIA y hy

/--
`lk_X(z) = AD * lk_B(z)`. -/
theorem link_blockComplex_badB (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (z : VB) (hz : z ∈ MB) :
    link (blockComplex A B MA MB) (joinFace (∅ : Finset VA) {z}) =
      join (induced A MAᶜ) (link B {z}) := by
  exact Link.link_blockComplex_badB A B MA MB hA hB z hz

/--
`lk_B(z) ⊆ BD`. -/
theorem link_badB_subset (B : Finset (Finset VB)) (MB : Finset VB) (hB : IsComplex B)
    (hIB : IsIndependent B MB) (z : VB) (hz : z ∈ MB) : link B {z} ⊆ induced B MBᶜ := by
  exact Link.link_badB_subset B MB hB hIB z hz

/-- `lk_X(b) = AD * {∅}`. -/
theorem link_blockComplex_facetB_meets (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (b : Finset VB)
    (hb : b ∈ facets B) (hbM : (b ∩ MB).Nonempty) :
    link (blockComplex A B MA MB) (joinFace (∅ : Finset VA) b) =
      join (induced A MAᶜ) ({∅} : Finset (Finset VB)) := by
  exact Link.link_blockComplex_facetB_meets A B MA MB hA hB b hb hbM

/-- `lk_X(b) = A * {∅}`. -/
theorem link_blockComplex_facetB_good (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (b : Finset VB)
    (hb : b ∈ facets B) (hbM : b ⊆ MBᶜ) :
    link (blockComplex A B MA MB) (joinFace (∅ : Finset VA) b) =
      join A ({∅} : Finset (Finset VB)) := by
  exact Link.link_blockComplex_facetB_good A B MA MB hA hB b hb hbM

theorem link_blockComplex_facetA_meets (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (a : Finset VA)
    (ha : a ∈ facets A) (haM : (a ∩ MA).Nonempty) :
    link (blockComplex A B MA MB) (joinFace a (∅ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) (induced B MBᶜ) := by
  exact Link.link_blockComplex_facetA_meets A B MA MB hA hB a ha haM

theorem link_blockComplex_facetA_good (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (a : Finset VA)
    (ha : a ∈ facets A) (haM : a ⊆ MAᶜ) :
    link (blockComplex A B MA MB) (joinFace a (∅ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) B := by
  exact Link.link_blockComplex_facetA_good A B MA MB hA hB a ha haM

end LINK

section JF

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem isCM_of_isCM_join (P : Finset (Finset V)) (Q : Finset (Finset V')) (h : IsCM (join P Q)) :
    IsCM P ∧ IsCM Q := by
  exact Struct.isCM_of_isCM_join P Q h

end JF

section KUN

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

/-- H~_{p+q+1}(K * L; ℤ) ≃ H~_p(K; ℤ) ⊗_ℤ H~_q(L; ℤ)` that is natural for inclusions: for all
subcomplexes `K' ⊆ K`, `L' ⊆ L` of the same dimensions `p`, `q` there is such an isomorphism `e'` for
`(K', L')` with `e ∘ (K' * L' ⊆ K * L)_* = ((K' ⊆ K)_* ⊗ (L' ⊆ L)_*) ∘ e'`. -/
theorem join_top_homology (K : Finset (Finset V)) (L : Finset (Finset V')) (p q : ℤ)
    (hK : IsComplex K) (hL : IsComplex L) (hp : dim K = p) (hq : dim L = q) :
    ∃ e : homology (join K L) (p + q + 1) ≃ₗ[ℤ] TensorProduct ℤ (homology K p) (homology L q),
      ∀ (K' : Finset (Finset V)) (L' : Finset (Finset V')), IsComplex K' → IsComplex L' →
        K' ⊆ K → L' ⊆ L → dim K' = p → dim L' = q →
        ∃ e' : homology (join K' L') (p + q + 1) ≃ₗ[ℤ]
            TensorProduct ℤ (homology K' p) (homology L' q),
          ∀ x : homology (join K' L') (p + q + 1),
            e (inclHom (join K' L') (join K L) (p + q + 1) x) =
              TensorProduct.map (inclHom K' K p) (inclHom L' L q) (e' x) := by
  exact Kun.join_top_homology K L p q hK hL hp hq

end KUN

section BLV

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

/-- complexes `A`, `B`, nonempty sets `MA`, `MB` of vertices,
(I), (L). Then `lk_A(y)` (`y ∈ MA`), `BD`, `lk_B(z)` (`z ∈ MB`) and `AD` are CM over `ℤ`; `A` is CM if
some facet of `B` lies in `MBᶜ`; `B` is CM if some facet of `A` lies in `MAᶜ`. -/
theorem blockLV_a (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    (∀ y ∈ MA, IsCM (link A {y})) ∧ IsCM (induced B MBᶜ) ∧
      (∀ z ∈ MB, IsCM (link B {z})) ∧ IsCM (induced A MAᶜ) ∧
      ((∃ b ∈ facets B, b ⊆ MBᶜ) → IsCM A) ∧ ((∃ a ∈ facets A, a ⊆ MAᶜ) → IsCM B) := by
  exact Dim.blockLV_a A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL

/-- `p' + q' + 1 ≤ dim X ≤ p' + q' + 2`. -/
theorem blockLV_b (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1 ≤ dim (blockComplex A B MA MB) ∧
      dim (blockComplex A B MA MB) ≤ dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2 := by
  exact Dim.blockLV_b A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL

/-- `LV(X) → X pure`. -/
theorem blockLV_c_pure_of_lowerVanishing (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    LowerVanishing (blockComplex A B MA MB) → IsPure (blockComplex A B MA MB) := by
  exact Dim.blockLV_c_pure_of_lowerVanishing A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL

/--
`dim lk_A(y) = d - q' - 2` for every `y ∈ MA` and `dim lk_B(z) = d - p' - 2` for every `z ∈ MB`. -/
theorem blockLV_c_dimEq (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB)) :
    (∀ y ∈ MA, dim (link A {y}) = dim (blockComplex A B MA MB) - dim (induced B MBᶜ) - 2) ∧
      ∀ z ∈ MB, dim (link B {z}) = dim (blockComplex A B MA MB) - dim (induced A MAᶜ) - 2 := by
  exact Dim.blockLV_c_dimEq A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure

/-- if `X` is
connected, `X` is pure. -/
theorem blockLV_c_pure_of_connected (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    IsConnected (blockComplex A B MA MB) → IsPure (blockComplex A B MA MB) := by
  exact Dim.blockLV_c_pure_of_connected A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL

/-- if `AD` and `BD` both have a vertex, `X` is connected. -/
theorem blockLV_c_connected_both (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : HasVertex (induced A MAᶜ))
    (hBD : HasVertex (induced B MBᶜ)) : IsConnected (blockComplex A B MA MB) := by
  exact Dim.blockLV_c_connected_both A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hAD hBD

/-- if
`AD` has a vertex and `BD` has none, `X` is connected iff no `y ∈ MA` is an isolated vertex of `A`. -/
theorem blockLV_c_connected_iff_left (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : HasVertex (induced A MAᶜ))
    (hBD : ¬ HasVertex (induced B MBᶜ)) :
    IsConnected (blockComplex A B MA MB) ↔ ∀ y ∈ MA, ¬ IsIsolated A y := by
  exact Dim.blockLV_c_connected_iff_left A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hAD hBD

/-- if `BD` has a vertex and `AD` has none, `X` is connected iff no `z ∈ MB` is an isolated
vertex of `B`. -/
theorem blockLV_c_connected_iff_right (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : ¬ HasVertex (induced A MAᶜ))
    (hBD : HasVertex (induced B MBᶜ)) :
    IsConnected (blockComplex A B MA MB) ↔ ∀ z ∈ MB, ¬ IsIsolated B z := by
  exact Dim.blockLV_c_connected_iff_right A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hAD hBD

/-- if
neither `AD` nor `BD` has a vertex, `X` is the discrete set `M` (`{∅}` and the singletons of
`joinFace MA MB`) and `dim X = 0`. -/
theorem blockLV_c_discrete (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hAD : ¬ HasVertex (induced A MAᶜ))
    (hBD : ¬ HasVertex (induced B MBᶜ)) :
    blockComplex A B MA MB =
        insert ∅ ((joinFace MA MB).image (fun v => ({v} : Finset (VA ⊕ₗ VB)))) ∧
      dim (blockComplex A B MA MB) = 0 := by
  exact Dim.blockLV_c_discrete A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hAD hBD

/-- if `X` is pure and
`dim X = p' + q' + 1`, then `X` has lower vanishing. -/
theorem blockLV_d_low (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) :
    LowerVanishing (blockComplex A B MA MB) := by
  exact Top.blockLV_d_low A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd

/-- if `X` is pure and
`d = dim X = p' + q' + 2`, then `H~_k(X; ℤ) = 0` for every `k < d - 1` and
`H~_{d-1}(X; ℤ) ≅ H~_{p'}(A; ℤ) ⊗_ℤ H~_{q'}(B; ℤ)`. -/
theorem blockLV_d_high (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2) :
    (∀ k : ℤ, k < dim (blockComplex A B MA MB) - 1 →
        Subsingleton (homology (blockComplex A B MA MB) k)) ∧
      Nonempty (homology (blockComplex A B MA MB) (dim (blockComplex A B MA MB) - 1) ≃ₗ[ℤ]
        TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ)))) := by
  exact Top.blockLV_d_high A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd

theorem blockLV_e_not_covered (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hcov : ¬ Covered A B MA MB) : LowerVanishing (blockComplex A B MA MB) := by
  exact Top.blockLV_e_not_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hcov

/-- In the covered case the block complex has lower vanishing if and only if
`H~_{p'}(A; ℤ) ⊗_ℤ H~_{q'}(B; ℤ) = 0`, for the dimensions `p'` and `q'` of the parts of `A` and `B` outside `MA` and `MB`. -/
theorem blockLV_e_covered (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hcov : Covered A B MA MB) :
    LowerVanishing (blockComplex A B MA MB) ↔
      Subsingleton
        (TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ)))) := by
  exact Top.blockLV_e_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hcov

/-- The block complex has lower vanishing if and only if the condition `Conn0` holds and, in the covered case,
`H~_{p'}(A; ℤ) ⊗_ℤ H~_{q'}(B; ℤ) = 0`, for the dimensions `p'` and `q'` of the parts of `A` and `B` outside `MA` and `MB`. -/
theorem blockLV_sharp (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    LowerVanishing (blockComplex A B MA MB) ↔
      Conn0 A B MA MB ∧
        (Covered A B MA MB →
          Subsingleton
            (TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ))))) := by
  exact Top.blockLV_sharp A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL

/-- no (CB).** Let `X` be a complex on `VA ⊕ₗ VB` whose
subcomplexes induced on the `inl` and `inr` vertices are `A * {∅}` and `{∅} * B`; `MA` a set of
elements of `VA` with no edge of `A` between two of them; (TE-J) in the form
`Y := X[all vertices but inl''MA] = AD * B`; (L); `X` connected; `AD` and `B` CM over `ℤ`. If
`dim X = dim AD + dim B + 1`, then `X` has lower vanishing. -/
theorem starLV_variant (X : Finset (Finset (VA ⊕ₗ VB))) (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (hX : IsComplex X)
    (hXA : induced X (joinFace (Finset.univ : Finset VA) (∅ : Finset VB)) =
      join A ({∅} : Finset (Finset VB)))
    (hXB : induced X (joinFace (∅ : Finset VA) (Finset.univ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) B)
    (hIA : IsIndependent A MA)
    (hY : induced X (joinFace MA (∅ : Finset VB))ᶜ = join (induced A MAᶜ) B)
    (hL : LinksCM X) (hconn : IsConnected X) (hAD : IsCM (induced A MAᶜ)) (hBcm : IsCM B)
    (hd : dim X = dim (induced A MAᶜ) + dim B + 1) : LowerVanishing X := by
  exact Var.starLV_variant X A B MA hX hXA hXB hIA hY hL hconn hAD hBcm hd

end BLV

end F12
