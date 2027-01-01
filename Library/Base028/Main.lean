/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.Glue
public import Library.Base028.Swap
public import Library.Base028.DegR
public import Library.Base028.DegC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

section CORE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system
(no finiteness) and every `c : B → Bool` (no independence needed: renaming is bookkeeping), the renamed colouring
`fun i => !c i` has the product `t_e` and the map `τ_e` of `c` at `!e` (on all of `V`), and the opposite sign
form `⟨⟨u, v⟩⟩`. -/
theorem swap_col_tau [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) :
    (∀ e : Bool, tElt cs (fun i => !c i) e = tElt cs c (!e)) ∧
      (∀ (e : Bool) (a : B →₀ ℝ), tau cs (fun i => !c i) e a = tau cs c (!e) a) ∧
      ∀ u v : B →₀ ℝ, epsForm (fun i => !c i) u v = -epsForm c u v := by
  exact Swap.swap_col_tau cs c

/-- the zero set does not depend on which class is "+""; -/
theorem swap_col [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ a ∈ aprRoots cs, ∀ b ∈ aprRoots cs, fzD cs (fun i => !c i) a b = fzD cs c a b := by
  exact Swap.swap_col cs c hc

/-- `l = 1`, and it vanishes iff `B(c*, Fc*) ≥ 0`. -/
theorem deg_r [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    fzD cs c (b2cStar p) (b2Fc cs c p) =
        max (-2 * CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p)) 0 ∧
      (fzD cs c (b2cStar p) (b2Fc cs c p) = 0 ↔
        0 ≤ CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p)) := by

  have hFc : b2Fc cs (fun i => !c i) p = b2Fc cs c p := by
    simp only [b2Fc, (swap_col_tau cs c).1, Bool.not_not]
  have hD : fzD cs (fun i => !c i) (b2cStar p) (b2Fc cs c p) = fzD cs c (b2cStar p) (b2Fc cs c p) :=
    swap_col cs c hc _ (Glue.mem_aprRoots_of_mem_positiveRoots cs (Glue.cStar_mem_positiveRoots cs p hp)) _
      (Glue.mem_aprRoots_of_mem_positiveRoots cs (Glue.Fc_mem_positiveRoots cs p hp c hc))
  cases h0 : c (p 0) with
  | true => exact DegR.deg_r_plus cs q p hp c hc h0
  | false =>
    have h := DegR.deg_r_plus cs q p hp (fun i => !c i) (fun i j hij h => hc i j hij (Bool.not_inj h))
      (by simp [h0])
    rw [hFc, hD] at h
    exact h

end CORE

section CORE2

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B(c*, Fc*) = (1 - S)/2` with `S = b2S M p`; and `S ≤ 1` iff `N' = b2N M p` is empty or a single node `k` whose edges to the path have label `3`. -/
theorem deg_c [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) = (1 - b2S M p) / 2 ∧
      (fzD cs c (b2cStar p) (b2Fc cs c p) = 0 ↔ b2S M p ≤ 1) ∧
      (b2S M p ≤ 1 ↔
        (b2N M p = ∅ ∨ ∃ k, b2N M p = {k} ∧
          ∀ s : Fin (2 * q + 2), Odd (s : ℕ) → (coxeterGraph M).Adj (p s) k → M (p s) k = 3)) := by

  have ha := Glue.form_cStar_Fc cs q p hp c hc
  refine ⟨ha, ?_, DegC.b2S_le_one_iff cs q p hp c hc⟩
  rw [(deg_r cs q p hp c hc).2, ha]
  constructor <;> intro h <;> linarith

end CORE2

end F28
