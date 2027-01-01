/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4t71w
public import Library.Steps.C153

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace C62PIVg

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The colour of the class `J'`. -/
def jcol : F16.Refl → Bool
  | Refl.S => true
  | Refl.SR => false

/-- `Sigma(F) = (-1)^(#J')`: `J'` is the black class (colour `true`) for `F = S`, the white class for `F = SR`. -/
def sgnF (Q : CoxFactor) (F : F16.Refl) : ℤ :=
  (-1) ^ (Finset.univ.filter (fun j => Q.chi.colour j = jcol F)).card

theorem paperIV_5_2_sign :
    ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G), w * w = 1 →
      (∀ z ∈ LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
          P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z ∈
            LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1))) ∧
      ∃ N c : ℕ, (N : ℚ) = SG3N.NF Q F w ∧
        N + 2 * c = (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B ∧
        (∃ e : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ≃ₗ[ℤ]
            (Fin N → ℤ) × (Fin c → ℤ × ℤ),
          ∀ z : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
            ∀ hz : P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z.1 ∈
                LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
              e ⟨_, hz⟩ = ((fun i => sgnF Q F * (e z).1 i), (fun j => ((e z).2 j).swap))) ∧
        (∃ e : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ≃ₗ[ℤ]
            (Fin N → ℤ) × (Fin c → ℤ × ℤ),
          ∀ z : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
            ∀ hz : P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z.1 ∈
                LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
              e (sgnF Q F • ⟨_, hz⟩) = ((e z).1, (fun j => ((e z).2 j).swap))) := by
  intro Q F w hw
  have h71 : P4THIV.UNIT_P4THIV := P4T71W.unitProof_P4T71W
  obtain ⟨hstab, N, c, hN, hcard, e, he⟩ := h71 Q F w hw
  have hC := (COR153.unitProof_C153.2.2 Q w hw)
  have hsign : (if Even ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)) then (1 : ℤ) else -1) = sgnF Q F := by
    have key : (Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w) =
        ((Finset.univ.filter (fun j => Q.chi.colour j = jcol F)).card : ℤ) := by
      have hsum : (Finset.univ.filter (fun j => Q.chi.colour j = true)).card +
          (Finset.univ.filter (fun j => Q.chi.colour j = false)).card = Fintype.card Q.B := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => Q.chi.colour j = true)
        simpa using this
      cases F
      · have h : dim (Kfw Q.cs Q.chi Refl.S w) + 1 =
            ((Finset.univ.filter (fun j => Q.chi.colour j = false)).card : ℤ) := by
          convert hC.2.2.1
        have g : (Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi Refl.S w) =
            ((Finset.univ.filter (fun j => Q.chi.colour j = true)).card : ℤ) := by
          omega
        simp only [jcol]
        convert g using 3
        exact Finset.filter_congr (fun _ _ => Iff.rfl)
      · have h : dim (Kfw Q.cs Q.chi Refl.SR w) + 1 =
            ((Finset.univ.filter (fun j => Q.chi.colour j = true)).card : ℤ) := by
          convert hC.2.2.2
        have g : (Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi Refl.SR w) =
            ((Finset.univ.filter (fun j => Q.chi.colour j = false)).card : ℤ) := by
          omega
        simp only [jcol]
        convert g using 3
        exact Finset.filter_congr (fun _ _ => Iff.rfl)
    have hpar : ∀ k : ℕ, (if Even (k : ℤ) then (1 : ℤ) else -1) = (-1) ^ k := by
      intro k
      rw [neg_one_pow_eq_ite]
      simp only [Int.even_natCast]
    rw [key]
    exact hpar _
  rw [hsign] at he
  refine ⟨hstab, N, c, hN, hcard, ⟨e, he⟩, ?_⟩
  rcases neg_one_pow_eq_or ℤ (Finset.univ.filter (fun j => Q.chi.colour j = jcol F)).card with h1 | h1
  · have hs : sgnF Q F = 1 := h1
    refine ⟨e, fun z hz => ?_⟩
    rw [hs, one_smul, he z hz, hs]
    simp
  · have hs : sgnF Q F = -1 := h1
    let f : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) := (LinearEquiv.refl ℤ ℤ).prodCongr (LinearEquiv.neg ℤ)
    let T : ((Fin N → ℤ) × (Fin c → ℤ × ℤ)) ≃ₗ[ℤ] ((Fin N → ℤ) × (Fin c → ℤ × ℤ)) :=
      (LinearEquiv.refl ℤ _).prodCongr (LinearEquiv.piCongrRight (fun _ => f))
    refine ⟨e.trans T, fun z hz => ?_⟩
    simp only [LinearEquiv.trans_apply, map_smul]
    rw [he z hz, hs]
    refine Prod.ext ?_ (funext fun j => ?_)
    · funext i
      simp [T]
    · simp [T, f, LinearEquiv.piCongrRight]

end C62PIVg
