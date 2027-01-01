/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152
public import Library.Steps.Sg3n
public import Library.Steps.Sg4br

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG4A

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Corollary 15.4, first sentence.** For `W = S_n` (`n ≥ 2`), `F ∈ {S, SR}` and `σ ∈ S_n`: the vertex permutation `g = F ∘ σ`
and its induced maps exist, and for every such `g`, `φ`: `(Λ Σ)(F, σ) = (-1)^(ℓ_e(σ) + (n - ℓ_o(σ))/2) N_F(σ)`. -/
def S1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (Q : CoxFactor) (ψ : Q.G ≃* Equiv.Perm (Fin n)), SG4BR.IsSymModel Q n ψ →
    ∀ (F : Refl) (σ : Equiv.Perm (Fin n)),
      (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F (ψ.symm σ) v) ∧
      ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F (ψ.symm σ) v) →
        (∃ φ, LTJ.Induced Q g φ) ∧
        ∀ φ, LTJ.Induced Q g φ →
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
            LTJ.sg ((SG4BR.le σ : ℤ) + (((n - SG4BR.lo σ) / 2 : ℕ) : ℤ)) * SG3N.NF Q F (ψ.symm σ)

def UNIT_SG4A : Prop := SG3N.UNIT_SG3N → SG4BR.BR → S1

end SG4A

namespace HXSG4AAux

/-- The two sign exponents differ by twice the number of even cycles. -/
theorem sign_of_cycle_counts {n oddCycles evenCycles nonreal : ℕ}
    (hcount : (nonreal : ℤ) = (n : ℤ) - oddCycles - 2 * evenCycles) :
    LTJ.sg ((nonreal / 2 : ℕ) : ℤ) =
      LTJ.sg ((evenCycles : ℤ) + (((n - oddCycles) / 2 : ℕ) : ℤ)) := by
  have hhalf : (n - oddCycles) / 2 = nonreal / 2 + evenCycles := by omega
  apply HXLTJAux.sg_congr
  rw [hhalf]
  omega

end HXSG4AAux

theorem SG4A.unitProof_SG4A : SG4A.UNIT_SG4A := by
  intro hsg hbr n hn Q ψ hψ F σ
  let _ : Group Q.G := Q.instGroup
  obtain ⟨hcount, hbranch⟩ := hbr n hn Q ψ hψ
  obtain ⟨hgExists, hmaps⟩ := hsg.1 Q F (ψ.symm σ)
  refine ⟨hgExists, ?_⟩
  intro g hg
  obtain ⟨hφExists, htrace⟩ := hmaps g hg
  refine ⟨hφExists, ?_⟩
  intro φ hφ
  rw [← HXSG4AAux.sign_of_cycle_counts (hcount σ)]
  exact (htrace φ hφ).2.2 hbranch
