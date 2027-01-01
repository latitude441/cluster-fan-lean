/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base005.CC
public import Library.Base005.Cone
public import Library.Base005.Split
public import Library.Base005.ExactChain
public import Library.Base005.Incl
public import Library.Base005.HomBase
public import Library.Base005.HomConn
public import Library.Base005.Cor
public import Library.Base001.Main
public import Library.Base002.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F5

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section JLV

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

/-- If `H~_i(K; ℤ) = 0` for
`i < a` and `H~_j(L; ℤ) = 0` for `j < b`, then `H~_n(K * L; ℤ) = 0` for `n < a + b + 1`. -/
theorem join_vanish [Fintype V] [Fintype V'] :
    ∀ (K : Finset (Finset V)) (L : Finset (Finset V')) (a b : ℤ), IsComplex K → IsComplex L →
    (∀ i : ℤ, i < a → Subsingleton (homology K i)) → (∀ j : ℤ, j < b → Subsingleton (homology L j)) →
    ∀ n : ℤ, n < a + b + 1 → Subsingleton (homology (join K L) n) := by
  exact F2.JoinChain.joinVanishProp_of F2.CsContract.contractProp F2.CsContract.contractProp

theorem join_lowerVanishing [Fintype V] [Fintype V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) (hK : IsComplex K) (hL : IsComplex L) (hKv : LowerVanishing K)
    (hLv : LowerVanishing L) : LowerVanishing (join K L) := by
  intro i hi
  have hd : dim (join K L) = dim K + dim L + 1 := F2.JoinLinks.dim_join K L hK.1 hL.1
  rw [hd] at hi
  exact join_vanish K L (dim K) (dim L) hK hL hKv hLv i hi

theorem dim_join (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : ∅ ∈ K) (hL : ∅ ∈ L) :
    dim (join K L) = dim K + dim L + 1 := by
  exact F2.JoinLinks.dim_join K L hK hL

end JLV

section CC

theorem joinClosure_complex_lowerVanishing
    (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (hP : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)),
      P V Δ → IsComplex Δ ∧ LowerVanishing Δ) :
    ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)),
      JoinClosure P V Δ → IsComplex Δ ∧ LowerVanishing Δ := by
  exact CC.closure' @join_lowerVanishing P hP

/-- Then every
member of `P` is Cohen–Macaulay over `ℤ`. -/
theorem isCM_of_linkClosed
    (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (hP : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)),
      P V Δ → IsComplex Δ ∧ LowerVanishing Δ)
    (hlink : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      ∀ s ∈ Δ, s.Nonempty → ∃ (W : Type) (_ : LinearOrder W) (_ : Fintype W)
        (Γ : Finset (Finset W)), JoinClosure P W Γ ∧ HomIso (link Δ s) Γ) :
    ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsCM Δ := by
  exact CC.criterion' @join_lowerVanishing P hP hlink

theorem lowerVanishing_of_isCM {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (h : IsCM Δ) :
    IsComplex Δ ∧ LowerVanishing Δ := by
  exact CC.converse' Δ h

end CC

section ATT

variable {V : Type} [LinearOrder V] [Fintype V]

/-- So every map `inclHom` below is induced by an inclusion of complexes. -/
theorem cap_subcomplexes (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) :
    IsComplex (induced Δ Cᶜ) ∧ induced Δ Cᶜ ⊆ Δ ∧
      ∀ c ∈ C, link Δ {c} ⊆ induced Δ Cᶜ ∧ (({c} : Finset V) ∈ Δ → IsComplex (link Δ {c})) ∧
        (({c} : Finset V) ∉ Δ → link Δ {c} = ∅) := by
  exact Split.capSubProp Δ C hΔ hC

theorem cap_exact_base (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ) :
    LinearMap.range (capSum Δ C n) = LinearMap.ker (inclHom (induced Δ Cᶜ) Δ n) := by
  exact HomBase.capExactBaseProp_of Split.capSubProp Incl.homDict Incl.inclDict
    (ExactChain.exactBaseChain_of Cone.coneFacts Split.splitFacts) Δ C hΔ hC n

theorem cap_connecting (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ) :
    ∃ δ : homology Δ n →ₗ[ℤ] ((c : C) → homology (link Δ {(c : V)}) (n - 1)),
      LinearMap.ker δ = LinearMap.range (inclHom (induced Δ Cᶜ) Δ n) ∧
        LinearMap.range δ = LinearMap.ker (capSum Δ C (n - 1)) := by
  exact HomConn.capConnectingProp_of Split.capSubProp Incl.homDict Incl.inclDict
    (ExactChain.connChain_of Cone.coneFacts Split.splitFacts) Δ C hΔ hC n

theorem cap_iso_of_vanish (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ)
    (hL : ∀ c ∈ C, Subsingleton (homology (link Δ {c}) n) ∧
      Subsingleton (homology (link Δ {c}) (n - 1))) :
    Function.Bijective (inclHom (induced Δ Cᶜ) Δ n) := by
  exact Cor.cap_iso_of_vanish' cap_exact_base cap_connecting Δ C hΔ hC n hL

/--
`H~_n(Δ; ℤ) = 0` if and only if `σ_n` is surjective and `σ_{n-1}` is injective (as `ℤ`-linear maps). -/
theorem cap_vanish_iff (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ) :
    Subsingleton (homology Δ n) ↔
      (Function.Surjective (capSum Δ C n) ∧ Function.Injective (capSum Δ C (n - 1))) := by
  exact Cor.cap_vanish_iff' cap_exact_base cap_connecting Δ C hΔ hC n

/-- `H~_n(Δ; ℤ) = 0` if and only if `σ_n` is surjective over `ℤ`. -/
theorem cap_top_criterion (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ)
    (hL : ∀ c ∈ C, Subsingleton (homology (link Δ {c}) (n - 1))) :
    Subsingleton (homology Δ n) ↔ Function.Surjective (capSum Δ C n) := by
  exact Cor.cap_top_criterion' cap_exact_base cap_connecting Δ C hΔ hC n hL

end ATT

end F5
