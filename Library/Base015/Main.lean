/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Func
public import Library.Base015.Pair
public import Library.Base015.Same
public import Library.Base015.Filt
public import Library.Base015.Deg0
public import Library.Base015.Red
public import Library.Base015.Chain
public import Library.Base015.Rel
public import Library.Base015.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15

open F1

attribute [local instance high] Finset.decidableDforallFinset

section PAIR

variable {V : Type} [LinearOrder V]

theorem pair_induced (K : Finset (Finset V)) (V0 : Finset V) (hK : IsComplex K) :
    IsComplex (induced K V0) ∧ induced K V0 ⊆ K := by
  exact Pair.pair_induced K V0 hK

theorem pair_induced_mono (K : Finset (Finset V)) (V0 VA : Finset V) (h : VA ⊆ V0) :
    induced K VA ⊆ induced K V0 ∧ induced (induced K V0) VA = induced K VA := by
  exact Pair.pair_induced_mono K V0 VA h

/-- `coker δ_{i+1} ≅ im b_i`. -/
theorem pair_coker (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) :
    Nonempty ((homology A i ⧸ LinearMap.range (connHom K A (i + 1) i)) ≃ₗ[ℤ]
      ↥(LinearMap.range (inclHom A K i))) := by
  exact Pair.pair_coker A K hA hK hAK i

/-- `ker δ_i ≅ H~_i(K) / im b_i` (with the cokernel half: the short
exact sequence `0 → coker δ_{i+1} → H~_i(K) → ker δ_i → 0`). -/
theorem pair_ker (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) :
    Nonempty (↥(LinearMap.ker (connHom K A i (i - 1))) ≃ₗ[ℤ]
      (homology K i ⧸ LinearMap.range (inclHom A K i))) := by
  exact Pair.pair_ker A K hA hK hAK i

theorem ontoAt_iff_inclHom_eq_zero (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (i : ℤ) : OntoAt K A i ↔ inclHom A K i = 0 := by
  exact Pair.ontoAt_iff_inclHom_eq_zero A K hA hK hAK i

theorem injAt_iff_surjective_inclHom (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (i : ℤ) : InjAt K A i ↔ Function.Surjective (inclHom A K i) := by
  exact Pair.injAt_iff_surjective_inclHom A K hA hK hAK i

/-- If `H_(i+1)(K, A; ℤ) = 0`, then `OntoAt K A i` holds if and only if `H~_i(A; ℤ) = 0`. (Any `K`, `A`.) -/
theorem ontoAt_iff_of_relHomology (K A : Finset (Finset V)) (i : ℤ)
    (h : Subsingleton (relHomology K A (i + 1))) : OntoAt K A i ↔ Subsingleton (homology A i) := by
  exact Pair.ontoAt_iff_of_relHomology K A i h

/-- (Any `K`, `A`.) -/
theorem injAt_of_relHomology (K A : Finset (Finset V)) (i : ℤ)
    (h : Subsingleton (relHomology K A i)) : InjAt K A i := by
  exact Pair.injAt_of_relHomology K A i h

end PAIR

section LES

variable {V : Type} [LinearOrder V]

/-- `H~_i(K; -/
theorem les_pair (K : Finset (Finset V)) (V0 : Finset V) (hK : IsComplex K) (i : ℤ) :
    Subsingleton (homology K i) ↔ OntoAt K (induced K V0) i ∧ InjAt K (induced K V0) i := by
  exact Pair.les_pair K V0 hK i

/--
`H_n(K, A; ℤ) = 0` iff `b_n` is onto and `b_{n-1}` is injective. -/
theorem relHomology_subsingleton_iff (A K : Finset (Finset V)) (hA : IsComplex A)
    (hK : IsComplex K) (hAK : A ⊆ K) (n : ℤ) :
    Subsingleton (relHomology K A n) ↔
      Function.Surjective (inclHom A K n) ∧ Function.Injective (inclHom A K (n - 1)) := by
  exact Pair.relHomology_subsingleton_iff A K hA hK hAK n

end LES

section LV15

variable {V : Type} [LinearOrder V]

theorem lv_iff_pair (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K) :
    LowerVanishing K ↔ ∀ i : ℤ, i < dim K → OntoAt K A i ∧ InjAt K A i := by
  exact Pair.lv_iff_pair A K hA hK hAK

theorem lv_iff_pair_of_record (K : Finset (Finset V)) (V0 : Finset V) (hK : IsComplex K) :
    LowerVanishing K ↔
      ∀ i : ℤ, i < dim K → OntoAt K (induced K V0) i ∧ InjAt K (induced K V0) i := by
  exact Pair.lv_iff_pair_of_record K V0 hK

end LV15

section SAME

variable {V : Type} [LinearOrder V]

theorem ontoAt_of_ontoAt_mid (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : OntoAt K L i → OntoAt K KA i := by
  exact Same.ontoAt_of_ontoAt_mid KA L K hKA hL hK h1 h2 i

theorem injAt_mid_of_injAt (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : InjAt K KA i → InjAt K L i := by
  exact Same.injAt_mid_of_injAt KA L K hKA hL hK h1 h2 i

theorem ontoAt_mid_iff (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    OntoAt K L i ↔ OntoAt K KA i ∧ BRp KA L K i := by
  exact Same.ontoAt_mid_iff KA L K hKA hL hK h1 h2 i

theorem injAt_iff_mid (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    InjAt K KA i ↔ InjAt K L i ∧ BRp KA L K i := by
  exact Same.injAt_iff_mid KA L K hKA hL hK h1 h2 i

/-- `BR-B_i ⇒ BR'_i`. -/
theorem brp_of_brb (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : BRB KA L i → BRp KA L K i := by
  exact Same.brp_of_brb KA L K hKA hL hK h1 h2 i

theorem brb_of_brv (KA L : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L) (h1 : KA ⊆ L)
    (i : ℤ) : BRV KA L i → BRB KA L i := by
  exact Same.brb_of_brv KA L hKA hL h1 i

theorem brp_of_subsingleton (KA L K : Finset (Finset V)) (i : ℤ) :
    Subsingleton (homology K i) → BRp KA L K i := by
  exact Same.brp_of_subsingleton KA L K i

theorem lv_iff_combination (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    Subsingleton (homology K i) ↔ OntoAt K KA i ∧ BRp KA L K i ∧ InjAt K L i := by
  exact Same.lv_iff_combination KA L K hKA hL hK h1 h2 i

theorem lv_of_combination (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    OntoAt K KA i → BRB KA L i → InjAt K L i → Subsingleton (homology K i) := by
  exact Same.lv_of_combination KA L K hKA hL hK h1 h2 i

end SAME

/-- An example of dimension 1: `H~_0(sameK; ℤ) ≠ 0` and `sameK` has
no lower vanishing. -/
theorem sameK_witness :
    IsComplex sameK ∧ dim sameK = 1 ∧
      OntoAt sameK (induced sameK {0}) 0 ∧ InjAt sameK (induced sameK {0, 2}) 0 ∧
      ¬ InjAt sameK (induced sameK {0}) 0 ∧ ¬ OntoAt sameK (induced sameK {0, 2}) 0 ∧
      ¬ Subsingleton (homology sameK 0) ∧ ¬ LowerVanishing sameK := by
  exact Red.sameK_witness

section FILT

variable {V : Type} [LinearOrder V]

/--
`p ≤ q ≤ N ⇒ F_p H~_i(K) ≤ F_q H~_i(K)`. -/
theorem filtF_mono (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) (p q : ℕ) (hpq : p ≤ q) (hqN : q ≤ N) :
    filtF K Kf i p ≤ filtF K Kf i q := by
  exact Filt.filtF_mono K Kf N hKf hmono htop i p q hpq hqN

/-- `F_N H~_i(K) = H~_i(K)`. -/
theorem filtF_top (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) : filtF K Kf i N = ⊤ := by
  exact Filt.filtF_top K Kf N hKf hmono htop i

/--
`H~_i(K; ℤ) = 0` iff `F_0 = 0` and `F_p = F_{p-1}` for `1 ≤ p ≤ N` (every `E^∞` term of total degree `i`
vanishes, read as `E^∞_{p,i-p} = F_p / F_{p-1}`). -/
theorem filt_vanish_iff (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) :
    Subsingleton (homology K i) ↔
      filtF K Kf i 0 = ⊥ ∧ ∀ p : ℕ, 1 ≤ p → p ≤ N → filtF K Kf i p = filtF K Kf i (p - 1) := by
  exact Filt.filt_vanish_iff K Kf N hKf hmono htop i

/-- `δ_{i+1}` onto `⟺ E^∞_{0,i} = 0`.** In the setting of (a): -/
theorem filt_ontoAt_iff (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) : OntoAt K (Kf 0) i ↔ filtF K Kf i 0 = ⊥ := by
  exact Filt.filt_ontoAt_iff K Kf N hKf hmono htop i

/-- `δ_i` injective `⟺ E^∞_{p,i-p} = 0` for every
`p > 0`.** In the setting of (a): -/
theorem filt_injAt_iff (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) :
    InjAt K (Kf 0) i ↔ ∀ p : ℕ, p ≤ N → filtF K Kf i p = filtF K Kf i 0 := by
  exact Filt.filt_injAt_iff K Kf N hKf hmono htop i

/-- if `H_i(K_p, K_{p-1}; ℤ) = 0`, then
`F_p H~_i(K) = F_{p-1} H~_i(K)`. -/
theorem filtF_eq_of_rel (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) (p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (h : Subsingleton (relHomology (Kf p) (Kf (p - 1)) i)) :
    filtF K Kf i p = filtF K Kf i (p - 1) := by
  exact Filt.filtF_eq_of_rel K Kf N hKf hmono htop i p hp1 hpN h

/-- if `H_n(K_p, K_{p-1}; ℤ) = 0` for every `1 ≤ p ≤ N` and every `n < c`, then
`H_n(K, K_0; ℤ) = 0` for every `n < c`. -/
theorem relchain (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (c : ℤ)
    (h : ∀ p : ℕ, 1 ≤ p → p ≤ N → ∀ n : ℤ, n < c → Subsingleton (relHomology (Kf p) (Kf (p - 1)) n)) :
    ∀ n : ℤ, n < c → Subsingleton (relHomology K (Kf 0) n) := by
  exact Filt.relchain K Kf N hKf hmono htop c h

/-- `H~_i(K; ℤ) = 0` iff `F_0 = 0` and
`F_p = F_{p-1}` for `1 ≤ p ≤ |C|`. -/
theorem filt_vanish_iff_stage [Fintype V] (K : Finset (Finset V)) (C : Finset V) (hK : IsComplex K)
    (i : ℤ) :
    Subsingleton (homology K i) ↔
      filtF K (stage K C) i 0 = ⊥ ∧
        ∀ p : ℕ, 1 ≤ p → p ≤ C.card → filtF K (stage K C) i p = filtF K (stage K C) i (p - 1) := by
  exact Filt.filt_vanish_iff_stage K C hK i

theorem filt_ontoAt_iff_stage [Fintype V] (K : Finset (Finset V)) (C : Finset V) (hK : IsComplex K)
    (i : ℤ) : OntoAt K (induced K Cᶜ) i ↔ filtF K (stage K C) i 0 = ⊥ := by
  exact Filt.filt_ontoAt_iff_stage K C hK i

theorem filt_injAt_iff_stage [Fintype V] (K : Finset (Finset V)) (C : Finset V) (hK : IsComplex K)
    (i : ℤ) :
    InjAt K (induced K Cᶜ) i ↔ ∀ p : ℕ, p ≤ C.card → filtF K (stage K C) i p = filtF K (stage K C) i 0 := by
  exact Filt.filt_injAt_iff_stage K C hK i

end FILT

section DEG0

variable {V : Type} [LinearOrder V]

/-- `b_0 = 0` iff any two vertices of `A` are joined by a path of edges of `K`. -/
theorem deg0_inclHom_eq_zero_iff [Fintype V] (A K : Finset (Finset V)) (hA : IsComplex A)
    (hK : IsComplex K) (hAK : A ⊆ K) :
    inclHom A K 0 = 0 ↔
      ∀ u v : V, {u} ∈ A → {v} ∈ A → Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ K) u v := by
  exact Deg0.deg0_inclHom_eq_zero_iff A K hA hK hAK

/-- `H~_0(K; -/
theorem deg0_homology_subsingleton_iff [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) :
    Subsingleton (homology K 0) ↔ SkeletonConnected K := by
  exact Deg0.deg0_homology_subsingleton_iff K hK

theorem deg0_injAt_iff [Fintype V] (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (hv : ∃ u : V, {u} ∈ A) :
    InjAt K A 0 ↔
      ∀ v : V, {v} ∈ K →
        ∃ u : V, {u} ∈ A ∧ Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ K) v u := by
  exact Deg0.deg0_injAt_iff A K hA hK hAK hv

/-- `A = {∅}`, `δ_0` the augmentation.** For complexes
`A ⊆ K` such that `A` has no vertex: -/
theorem deg0_injAt_iff_of_noVertex [Fintype V] (A K : Finset (Finset V)) (hA : IsComplex A)
    (hK : IsComplex K) (hAK : A ⊆ K) (hv : ∀ u : V, {u} ∉ A) :
    InjAt K A 0 ↔ SkeletonConnected K := by
  exact Deg0.deg0_injAt_iff_of_noVertex A K hA hK hAK hv

/-- the source `H_{-1}(K, A)` of `δ_{-1}` is `0`).** For complexes `A ⊆ K`: -/
theorem deg0_injAt_neg_one (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) : InjAt K A (-1) := by
  exact Deg0.deg0_injAt_neg_one A K hA hK hAK

theorem deg0_ontoAt_neg_one (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (hv : ∃ v : V, {v} ∈ K) : OntoAt K A (-1) := by
  exact Deg0.deg0_ontoAt_neg_one A K hA hK hAK hv

end DEG0

section INJRED

variable {V : Type} [LinearOrder V] [Fintype V]

/-- every vertex link of `X` is CM over
ℤ. "At least one cap" is NOT assumed. If `H~_0(X; -/
theorem injRed_a (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X)
    (hRI : ∀ v : V, {v} ∈ X → IsCM (link X {v})) (h0 : Subsingleton (homology X 0)) :
    (∀ c ∈ C, {c} ∈ X → dim (link X {c}) = dim X - 1) ∧
      ∀ i : ℤ, i < dim X → InjAt X (induced X Cᶜ) i := by
  exact Red.injRed_a X C hX hC hd hRI h0

/-- `X`, `C`, `hC`, `1 ≤ dim X` as in (a): `H~_0(X; ℤ) = 0` if and only if `IsoD0 X C` holds and
`OntoAt X (induced X Cᶜ) 0` holds. -/
theorem injRed_b (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X) :
    Subsingleton (homology X 0) ↔ IsoD0 X C ∧ OntoAt X (induced X Cᶜ) 0 := by
  exact Red.injRed_b X C hX hC hd

/-- `X`, `C`, `hC`, `1 ≤ dim X` as in (a); -/
theorem injRed_c (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X)
    (hRI : ∀ v : V, {v} ∈ X → IsCM (link X {v})) :
    (IsoD0 X C → OntoAt X (induced X Cᶜ) 0 → ∀ i : ℤ, i < dim X → InjAt X (induced X Cᶜ) i) ∧
      (LowerVanishing X ↔ IsoD0 X C ∧ ∀ i : ℤ, i < dim X → OntoAt X (induced X Cᶜ) i) := by
  exact Red.injRed_c X C hX hC hd hRI

/-- "At d = 1:
no `hRI`. `X`, `C`, `hC`, `1 ≤ dim X` as in (a): -/
theorem injRed_d (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X) :
    (IsoD0 X C ↔ InjAt X (induced X Cᶜ) 0) ∧
      (dim X = 1 → (IsoD0 X C ↔ ∀ i : ℤ, i < dim X → InjAt X (induced X Cᶜ) i)) := by
  exact Red.injRed_d X C hX hC hd

/-- `X` a complex, `N` any vertex set (the non-A atoms), `d`
ANY integer (the library has `d = dim X`; its proof works for every `d`). The hypothesis is "`H~_t(L_ρ; ℤ) = 0` for every `t < d - |ρ|` and every nonempty face `ρ ⊆ N`", with
`L_ρ = {s : Then `H_i(X, X[V \ N]). -/
theorem injRel (X : Finset (Finset V)) (N : Finset V) (d : ℤ) (hX : IsComplex X)
    (hL : ∀ ρ ∈ X, ρ ⊆ N → ρ ≠ ∅ → ∀ t : ℤ, t < d - (ρ.card : ℤ) →
      Subsingleton (homology (capLink X N ρ) t)) :
    ∀ i : ℤ, i < d →
      Subsingleton (relHomology X (induced X Nᶜ) i) ∧ Function.Surjective (inclHom (induced X Nᶜ) X i) := by
  exact Rel.injRel X N d hX hL

end INJRED

section BRB

variable {V : Type} [LinearOrder V]

/-- The hypothesis is "`H~_t(L_β; -/
theorem brbRel (K : Finset (Finset V)) (V0 VA : Finset V) (d : ℤ) (hK : IsComplex K) (hVA : VA ⊆ V0)
    (hL : ∀ β ∈ K, β ⊆ V0 \ VA → β ≠ ∅ → ∀ t : ℤ, t < d - (β.card : ℤ) →
      Subsingleton (homology (bLink K VA β) t)) :
    ∀ i : ℤ, i < d → BRV (induced K VA) (induced K V0) i ∧ BRB (induced K VA) (induced K V0) i := by
  exact Rel.brbRel K V0 VA d hK hVA hL

theorem brbUse (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L) (hK : IsComplex K)
    (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : OntoAt K KA i → BRB KA L i → OntoAt K L i := by
  exact Same.brbUse KA L K hKA hL hK h1 h2 i

end BRB

section CHAIN

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

/-- `K_A ⊆ X` complexes,
`Y` any finite set of faces on another vertex type (the library's `Ã = S̃[U_A ∪ {b_τ}]`). `hY`
renders `H~_i(Ã; ℤ) = 0` (step (C): `ChainFactor` and `H~_0(Y) = 0` hold, `H_1(X, K_A) = 0`, `H~_0(K_A) = ℤ`). -/
theorem ontoChain_a (X KA : Finset (Finset V)) (Y : Finset (Finset V')) (hX : IsComplex X)
    (hKA : IsComplex KA) (hKAX : KA ⊆ X) (i : ℤ) (ψ : Chains KA i →ₗ[ℤ] Chains Y i)
    (φ₁ : Chains Y (i + 1) →ₗ[ℤ] Chains X (i + 1)) (φ₀ : Chains Y i →ₗ[ℤ] Chains X i)
    (hF : ChainFactor X KA Y i ψ φ₁ φ₀) (hY : Subsingleton (homology Y i)) : OntoAt X KA i := by
  exact Chain.ontoChain_a X KA Y hX hKA hKAX i ψ φ₁ φ₀ hF hY

/--
`K_A ⊆ X` complexes, one `Y`, families `ψ`, `φ₁`, `φ₀` indexed by the
degree, `b0 : `hF` renders steps (C), (D) in
degrees `0 ≤ i < min b0 (dim X)`; -/
theorem ontoChain_b (X KA : Finset (Finset V)) (Y : Finset (Finset V')) (hX : IsComplex X)
    (hKA : IsComplex KA) (hKAX : KA ⊆ X) (b0 : ℤ) (ψ : ∀ i : ℤ, Chains KA i →ₗ[ℤ] Chains Y i)
    (φ₁ : ∀ i : ℤ, Chains Y (i + 1) →ₗ[ℤ] Chains X (i + 1)) (φ₀ : ∀ i : ℤ, Chains Y i →ₗ[ℤ] Chains X i)
    (hF : ∀ i : ℤ, 0 ≤ i → i < min b0 (dim X) →
      ChainFactor X KA Y i (ψ i) (φ₁ i) (φ₀ i) ∧ Subsingleton (homology Y i))
    (hhigh : ∀ i : ℤ, b0 ≤ i → i < dim X → Subsingleton (homology KA i)) :
    ∀ i : ℤ, i < dim X → OntoAt X KA i := by
  exact Chain.ontoChain_b X KA Y hX hKA hKAX b0 ψ φ₁ φ₀ hF hhigh

end CHAIN

end F15
