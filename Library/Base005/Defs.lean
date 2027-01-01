/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base005.Basic
public import Library.Base002.Basic
public import Library.Base001.Defs
public import Library.Base001.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F5

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Bridge

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F2 (s : Finset V) (t : Finset V') : joinFace s t = F2.joinFace s t := rfl

theorem join_eq_F2 (K : Finset (Finset V)) (L : Finset (Finset V')) : join K L = F2.join K L := rfl

end Bridge

def JoinLVProp : Prop :=
  ∀ {V V' : Type} [LinearOrder V] [LinearOrder V'] [Fintype V] [Fintype V'] (K : Finset (Finset V))
    (L : Finset (Finset V')), IsComplex K → IsComplex L → LowerVanishing K → LowerVanishing L →
    LowerVanishing (join K L)

/-! ## 3. Global chains for the cap attachment -/

section Chains

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The global `n`-cycles of `K`: chains supported on `K`, of dimension `n`, with `gbd = 0`. -/
def cyc (K : Finset (Finset V)) (n : ℤ) : Submodule ℤ (Finset V → ℤ) :=
  supp K ⊓ gradeC V n ⊓ LinearMap.ker gbd

/-- The global `n`-boundaries of `K`: the boundaries of the `(n + 1)`-chains supported on `K`. -/
def bdy (K : Finset (Finset V)) (n : ℤ) : Submodule ℤ (Finset V → ℤ) :=
  Submodule.map gbd (supp K ⊓ gradeC V (n + 1))

/-- The sign-twisted cone with apex `c`: `(capCone c x) u = sign u c * x (u.erase c)` if `c ∈ u`, else `0`
(on a chain `x` avoiding `c`: `[t] ↦ ε(c, t) [t ∪ {c}]` with `ε(c, t) = sign (insert c t) c`). -/
def capCone (c : V) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun x u := if c ∈ u then sign u c * x (u.erase c) else 0
  map_add' a b := by
    funext u
    by_cases h : c ∈ u <;> simp [h, mul_add]
  map_smul' r a := by
    funext u
    by_cases h : c ∈ u <;> simp [h, mul_left_comm]

/-- The cap coordinate of `c`: `(capRestr c w) t = sign (insert c t) c * w (insert c t)` if `c ∉ t`, else `0`.
`capRestr c (capCone c x) = x` on chains avoiding `c`; the connecting map is `[z] ↦ ([capRestr c z])_c`. -/
def capRestr (c : V) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun w t := if c ∈ t then 0 else sign (insert c t) c * w (insert c t)
  map_add' a b := by
    funext t
    by_cases h : c ∈ t <;> simp [h, mul_add]
  map_smul' r a := by
    funext t
    by_cases h : c ∈ t <;> simp [h, mul_left_comm]

/-- The `m`-chain of `K` with the coordinates of a global chain (restriction to the `m`-faces of `K`); -/
def res (K : Finset (Finset V)) (m : ℤ) : (Finset V → ℤ) →ₗ[ℤ] Chains K m :=
  LinearMap.funLeft ℤ ℤ (fun t : faces K m => (t : Finset V))

end Chains

/-! ## 4. Interface propositions -/

section InterfacesAt

variable {V : Type} [LinearOrder V] [Fintype V]

/-- the chains of `L c` avoid `c`; `capCone c` maps them into `Δ`; supports and `gbd`. -/
structure SplitAt (Δ : Finset (Finset V)) (C : Finset V) : Prop where
  avoid : ∀ c ∈ C, ∀ x ∈ supp (link Δ {c}), ∀ t : Finset V, c ∈ t → x t = 0
  cone_supp : ∀ c ∈ C, ∀ x ∈ supp (link Δ {c}), capCone c x ∈ supp Δ
  restr_supp : ∀ c ∈ C, ∀ w ∈ supp Δ, capRestr c w ∈ supp (link Δ {c})
  restr_cone_ne : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ x ∈ supp (link Δ {c'}), capRestr c (capCone c' x) = 0
  restr_base : ∀ c ∈ C, ∀ w ∈ supp (induced Δ Cᶜ), capRestr c w = 0
  decomp : ∀ w ∈ supp Δ, w - ∑ c ∈ C, capCone c (capRestr c w) ∈ supp (induced Δ Cᶜ)
  link_le_base : ∀ c ∈ C, supp (link Δ {c}) ≤ supp (induced Δ Cᶜ)
  base_le : supp (induced Δ Cᶜ) ≤ supp Δ
  gbd_link : ∀ c ∈ C, ∀ x ∈ supp (link Δ {c}), gbd x ∈ supp (link Δ {c})
  gbd_base : ∀ x ∈ supp (induced Δ Cᶜ), gbd x ∈ supp (induced Δ Cᶜ)
  gbd_top : ∀ x ∈ supp Δ, gbd x ∈ supp Δ

/-- the chain-level facts behind
`[z] ↦ ([capRestr c z])_c : H~_n(Δ) → Π_c H~_{n-1}(L c)` and its two exactness clauses. -/
structure ConnAt (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ) : Prop where
  restr_base_cyc : ∀ x ∈ cyc (induced Δ Cᶜ) n, ∀ c : C, capRestr (c : V) x = 0
  restr_cyc : ∀ z ∈ cyc Δ n, ∀ c : C, capRestr (c : V) z ∈ cyc (link Δ {(c : V)}) (n - 1)
  restr_bdy : ∀ z ∈ cyc Δ n, z ∈ bdy Δ n → ∀ c : C, capRestr (c : V) z ∈ bdy (link Δ {(c : V)}) (n - 1)
  ker_sub : ∀ z ∈ cyc Δ n, (∀ c : C, capRestr (c : V) z ∈ bdy (link Δ {(c : V)}) (n - 1)) →
    ∃ x ∈ cyc (induced Δ Cᶜ) n, z - x ∈ bdy Δ n
  sum_restr : ∀ z ∈ cyc Δ n, ∑ c : C, capRestr (c : V) z ∈ bdy (induced Δ Cᶜ) (n - 1)
  lift : ∀ y : C → (Finset V → ℤ), (∀ c : C, y c ∈ cyc (link Δ {(c : V)}) (n - 1)) →
    ∑ c : C, y c ∈ bdy (induced Δ Cᶜ) (n - 1) →
    ∃ z ∈ cyc Δ n, ∀ c : C, capRestr (c : V) z - y c ∈ bdy (link Δ {(c : V)}) (n - 1)

structure HomDictAt (K : Finset (Finset V)) (m : ℤ) : Prop where
  ext_cyc : ∀ x : LinearMap.ker (bd K m (m - 1)), F1.Bridge.extZ K m x ∈ cyc K m
  res_ker : ∀ z ∈ cyc K m, res K m z ∈ LinearMap.ker (bd K m (m - 1))
  ext_res : ∀ z ∈ supp K ⊓ gradeC V m, F1.Bridge.extZ K m (res K m z) = z
  res_ext : ∀ x : Chains K m, res K m (F1.Bridge.extZ K m x) = x
  mk_eq_zero : ∀ x : LinearMap.ker (bd K m (m - 1)),
    (Submodule.Quotient.mk x : homology K m) = 0 ↔ F1.Bridge.extZ K m x ∈ bdy K m

end InterfacesAt

section Interfaces

variable (V : Type) [LinearOrder V] [Fintype V]

/-- the cone and cap-coordinate identities on global chains (one vertex `c`, no complex). -/
structure ConeFacts : Prop where
  cone_bd : ∀ (c : V) (x : Finset V → ℤ), (∀ t : Finset V, c ∈ t → x t = 0) →
    gbd (capCone c x) = x - capCone c (gbd x)
  restr_gbd : ∀ (c : V) (w : Finset V → ℤ), capRestr c (gbd w) = -gbd (capRestr c w)
  cone_grade : ∀ (c : V) (n : ℤ) (x : Finset V → ℤ), x ∈ gradeC V n → capCone c x ∈ gradeC V (n + 1)
  restr_grade : ∀ (c : V) (n : ℤ) (w : Finset V → ℤ), w ∈ gradeC V (n + 1) → capRestr c w ∈ gradeC V n
  restr_cone : ∀ (c : V) (x : Finset V → ℤ), (∀ t : Finset V, c ∈ t → x t = 0) →
    capRestr c (capCone c x) = x

/-- the library's `cap_subcomplexes`. -/
def CapSubProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (C : Finset V), IsComplex Δ →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) →
    IsComplex (induced Δ Cᶜ) ∧ induced Δ Cᶜ ⊆ Δ ∧
      ∀ c ∈ C, link Δ {c} ⊆ induced Δ Cᶜ ∧ (({c} : Finset V) ∈ Δ → IsComplex (link Δ {c})) ∧
        (({c} : Finset V) ∉ Δ → link Δ {c} = ∅)

/-- `SplitAt Δ C` for every complex and every set of pairwise non-adjacent caps. -/
def SplitFacts : Prop :=
  ∀ (Δ : Finset (Finset V)) (C : Finset V), IsComplex Δ →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) → SplitAt Δ C

def ExactBaseChain : Prop :=
  ∀ (Δ : Finset (Finset V)) (C : Finset V), IsComplex Δ →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) → ∀ (n : ℤ),
    ∀ x ∈ cyc (induced Δ Cᶜ) n, (x ∈ bdy Δ n ↔
      ∃ y : C → (Finset V → ℤ), (∀ c : C, y c ∈ cyc (link Δ {(c : V)}) n) ∧
        x - ∑ c : C, y c ∈ bdy (induced Δ Cᶜ) n)

/-- `ConnAt Δ C n` for every complex, non-adjacent caps and degree. -/
def ConnChain : Prop :=
  ∀ (Δ : Finset (Finset V)) (C : Finset V), IsComplex Δ →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) → ∀ n : ℤ, ConnAt Δ C n

/-- the dictionary `homology ↔ global chains` for every down-closed `K` (complexes and the void
`Finset`) and every degree. -/
def HomDict : Prop :=
  ∀ (K : Finset (Finset V)), (∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) → ∀ m : ℤ, HomDictAt K m

/-- `inclHom` on the class of a cycle, for a complex `A ⊆ B`: the class of the same global chain. -/
def InclDict : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → A ⊆ B → ∀ (m : ℤ) (x : LinearMap.ker (bd A m (m - 1))),
    ∃ x' : LinearMap.ker (bd B m (m - 1)), F1.Bridge.extZ B m x' = F1.Bridge.extZ A m x ∧
      inclHom A B m (Submodule.Quotient.mk x) = Submodule.Quotient.mk x'

/-- the library's `cap_exact_base`. -/
def CapExactBaseProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (C : Finset V), IsComplex Δ →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) → ∀ n : ℤ,
    LinearMap.range (capSum Δ C n) = LinearMap.ker (inclHom (induced Δ Cᶜ) Δ n)

/-- the library's `cap_connecting`. -/
def CapConnectingProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (C : Finset V), IsComplex Δ →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) → ∀ n : ℤ,
    ∃ δ : homology Δ n →ₗ[ℤ] ((c : C) → homology (link Δ {(c : V)}) (n - 1)),
      LinearMap.ker δ = LinearMap.range (inclHom (induced Δ Cᶜ) Δ n) ∧
        LinearMap.range δ = LinearMap.ker (capSum Δ C (n - 1))

end Interfaces

end F5
