/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base062.Main
public import Library.Base049.Main
public import Library.Base018.Main
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT5

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `e(w) = dim Fix(w²)`. -/
noncomputable def eFix (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1))

/-- `ρ(w) = codim Fix(w²)`. -/
noncomputable def rho [Fintype B] (cs : CoxeterSystem M W) (w : W) : ℤ :=
  (Fintype.card B : ℤ) - (eFix cs w : ℤ)

/-- `n_Y`: the number of nodes of colour `Y` (`true` = black). -/
def nCol [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Y : Bool) : ℕ :=
  (Finset.univ.filter (fun i => χ.colour i = Y)).card

def GD2At [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : Prop :=
  ∀ s ∈ Kfw cs χ Refl.S w,
    rho cs w ≤ 2 * ((nCol χ false : ℤ) - (s.card : ℤ)) + 2

def CompAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : Prop :=
  (∃ s ∈ Kfw cs χ Refl.S w, rho cs w = 2 * ((nCol χ false : ℤ) - (s.card : ℤ)) + 2) →
    ∀ s' ∈ Kfw cs (F62.swapChi χ) Refl.S w,
      rho cs w + 2 ≤ 2 * ((nCol (F62.swapChi χ) false : ℤ) - (s'.card : ℤ))

end Defs

section Core

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem dim_arith (r a b : ℤ) (hr : Even r) (h1 : r ≤ 2 * a + 2) (h2 : r ≤ 2 * b + 2)
    (h3 : r = 2 * a + 2 → r + 2 ≤ 2 * b) (h4 : r = 2 * b + 2 → r + 2 ≤ 2 * a) : r ≤ a + b := by
  obtain ⟨k, hk⟩ := hr
  by_cases hA : r = 2 * a + 2
  · have hb := h3 hA
    omega
  · by_cases hB : r = 2 * b + 2
    · have ha := h4 hB
      omega
    · have hAle : r ≤ 2 * a + 1 := by omega
      have hBle : r ≤ 2 * b + 1 := by omega
      have hAa : r ≤ 2 * a := by omega
      have hBb : r ≤ 2 * b := by omega
      omega

theorem parity_round (x m : ℤ) (hx : Even x) (h : x ≤ 2 * m + 1) : x ≤ 2 * m := by
  obtain ⟨k, hk⟩ := hx
  omega

/-- the two colour classes partition the nodes. -/
theorem nCol_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    nCol χ false + nCol χ true = Fintype.card B := by
  unfold nCol
  have hiff : ∀ i ∈ (Finset.univ : Finset B), χ.colour i = true ↔ ¬ χ.colour i = false := by
    intro i _
    cases χ.colour i <;> decide
  rw [Finset.filter_congr hiff, Fintype.card]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => χ.colour i = false)

theorem nCol_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Y : Bool) :
    nCol (F62.swapChi χ) Y = nCol χ (!Y) := by
  unfold nCol
  apply congrArg Finset.card
  refine Finset.filter_congr ?_
  intro i _
  simp only [F62.swapChi]
  cases χ.colour i <;> cases Y <;> decide

/-- `dim K(F, w) + 1` is the largest face size, and it is attained. -/
theorem face_card_dim [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (w : W) :
    (∀ s ∈ Kfw cs χ F w, (s.card : ℤ) ≤ dim (Kfw cs χ F w) + 1) ∧
      ∃ s ∈ Kfw cs χ F w, (s.card : ℤ) = dim (Kfw cs χ F w) + 1 := by
  have hempty : ∅ ∈ Kfw cs χ F w := by
    unfold Kfw orbitC
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    rw [Finset.biUnion_empty]
    exact (cpf_isComplex cs χ).1
  have hne : (Kfw cs χ F w).Nonempty := ⟨∅, hempty⟩
  constructor
  · intro s hs
    have hle : s.card ≤ (Kfw cs χ F w).sup Finset.card := Finset.le_sup hs
    rw [dim]
    omega
  · obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup (Kfw cs χ F w) hne Finset.card
    refine ⟨s, hs, ?_⟩
    rw [dim, hseq]
    omega

theorem swap_simpIso [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (w : W) :
    SimpIso (Kfw cs χ Refl.SR w) (Kfw cs (F62.swapChi χ) Refl.S w) := by
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
  have hne : Refl.SR ≠ Refl.S := by
    intro h
    cases h
  have hδ : F18.IsColDiag Q 1 := by
    constructor
    · intro i i'
      rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    · intro i
      rw [Equiv.Perm.one_apply]
  obtain ⟨-, hiso⟩ := F62.cswap_piece Q Refl.SR Refl.S hne w 1 hδ
  have hleft : F18.piece Q (some Refl.SR) w 1 = Kfw cs χ Refl.SR w :=
    F18.RkPiece.piece_some_one Q Refl.SR w
  have hright : F18.piece (F62.qSwap Q) (some Refl.S) w 1 = Kfw cs (F62.swapChi χ) Refl.S w :=
    F18.RkPiece.piece_some_one (F62.qSwap Q) Refl.S w
  rw [← hleft, ← hright]
  exact hiso

/-- Exchanging colours twice returns the original colouring. -/
lemma swapChi_involutive {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    F62.swapChi (F62.swapChi χ) = χ := by
  cases χ with
  | mk col hcomm =>
    let f := fun i : B => !(!col i)
    have hf : f = col := funext fun i => Bool.not_not _
    let p : ∀ i j, f i = f j → Commute (cs.simple i) (cs.simple j) :=
      fun i j hij => hcomm i j (Bool.not_inj (Bool.not_inj hij))
    have hform : F62.swapChi (F62.swapChi (Bicolouring.mk col hcomm)) = Bicolouring.mk f p := rfl
    have htransport (g : B → Bool) (q : ∀ i j, g i = g j → Commute (cs.simple i) (cs.simple j))
        (hg : g = col) : Bicolouring.mk g q = Bicolouring.mk col (hg ▸ q) := by
      cases hg
      rfl
    rw [hform, htransport f p hf]

theorem dim_upper_of_bounds [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (w : W) (hE : Even (rho cs w))
    (h1 : GD2At cs χ w) (h2 : GD2At cs (F62.swapChi χ) w)
    (h3 : CompAt cs χ w) (h4 : CompAt cs (F62.swapChi χ) w)
    (hsw : dim (Kfw cs χ Refl.SR w) = dim (Kfw cs (F62.swapChi χ) Refl.S w)) :
    (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤ (eFix cs w : ℤ) := by
  obtain ⟨s, hs, hsc⟩ := (face_card_dim cs χ Refl.S w).2
  obtain ⟨s', hs', hsc'⟩ := (face_card_dim cs (F62.swapChi χ) Refl.S w).2
  set r : ℤ := rho cs w
  set a : ℤ := (nCol χ false : ℤ) - (s.card : ℤ)
  set b : ℤ := (nCol (F62.swapChi χ) false : ℤ) - (s'.card : ℤ)
  have h1' : r ≤ 2 * a + 2 := by simpa [r, a] using h1 s hs
  have h2' : r ≤ 2 * b + 2 := by simpa [r, b] using h2 s' hs'
  have hswap2 : F62.swapChi (F62.swapChi χ) = χ := swapChi_involutive χ
  have h3' : r = 2 * a + 2 → r + 2 ≤ 2 * b := by
    intro hr
    have hprem : ∃ t ∈ Kfw cs χ Refl.S w,
        rho cs w = 2 * ((nCol χ false : ℤ) - (t.card : ℤ)) + 2 :=
      ⟨s, hs, by simpa [r, a] using hr⟩
    have happ := h3 hprem s' hs'
    simpa [r, b] using happ
  have h4' : r = 2 * b + 2 → r + 2 ≤ 2 * a := by
    intro hr
    have hprem : ∃ t ∈ Kfw cs (F62.swapChi χ) Refl.S w,
        rho cs w = 2 * ((nCol (F62.swapChi χ) false : ℤ) - (t.card : ℤ)) + 2 :=
      ⟨s', hs', by simpa [r, b] using hr⟩
    have hs2 : s ∈ Kfw cs (F62.swapChi (F62.swapChi χ)) Refl.S w := by
      rw [hswap2]
      exact hs
    have happ := h4 hprem s hs2
    rw [hswap2] at happ
    simpa [r, a] using happ
  have hrab : r ≤ a + b := dim_arith r a b hE h1' h2' h3' h4'
  have hn : (nCol χ false : ℤ) + (nCol (F62.swapChi χ) false : ℤ) = (Fintype.card B : ℤ) := by
    rw [nCol_swap χ false]
    exact_mod_cast nCol_add χ
  have hab : a + b = (Fintype.card B : ℤ) - (s.card : ℤ) - (s'.card : ℤ) := by
    simp only [a, b]
    omega
  have hre : r = (Fintype.card B : ℤ) - (eFix cs w : ℤ) := by simp [r, rho]
  have hcards : (s.card : ℤ) + (s'.card : ℤ) ≤ (eFix cs w : ℤ) := by omega
  have hsdim : (s.card : ℤ) = dim (Kfw cs χ Refl.S w) + 1 := hsc
  have hs'dim : (s'.card : ℤ) = dim (Kfw cs χ Refl.SR w) + 1 := by rw [hsc', hsw]
  omega

open Classical in
/-- negative simple roots with zero coefficients on a Gamma face extend it. -/
theorem neg_simple_ext [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (J0 : Finset B)
    (hz : ∀ a ∈ f, ∀ j ∈ J0, a j = 0) :
    f ∪ J0.image (fun j => -simpleRoot j) ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff] at hf ⊢
  obtain ⟨hfpos, hfcomp⟩ := hf
  have hsym := (F49.compat_c1 cs χ).1
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hfpos hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact F49.CoconnApi.negSimple_mem cs j
  · intro a ha b hb hab
    have hcomp0 : ∀ j ∈ J0, ∀ c : B →₀ ℝ, c j = 0 → Compat χ (-simpleRoot j) c := by
      intro j _ c hc
      refine ⟨0, j, ?_, ?_⟩
      · rw [Function.iterate_zero_apply]
      · rw [Function.iterate_zero_apply]
        exact hc
    rcases Finset.mem_union.mp ha with haF | haJ
    · rcases Finset.mem_union.mp hb with hbF | hbJ
      · exact hfcomp a haF b hbF hab
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hbJ
        have hposj : -simpleRoot j ∈ aPos cs := F49.CoconnApi.negSimple_mem cs j
        exact (hsym _ hposj _ (hfpos haF)).mp (hcomp0 j hj a (hz a haF j hj))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haJ
      rcases Finset.mem_union.mp hb with hbF | hbJ
      · exact hcomp0 j hj b (hz b hbF j hj)
      · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hbJ
        have hne : j ≠ j' := by
          intro hjj
          exact hab (congrArg (fun t => -simpleRoot t) hjj)
        exact hcomp0 j hj (-simpleRoot j') (by
          have hzero : (simpleRoot j') j = 0 := by
            rw [simpleRoot]
            exact Finsupp.single_eq_of_ne hne
          rw [Finsupp.neg_apply, hzero, neg_zero])

end Core

section Witness

theorem wit_arith : ∃ r a b : ℤ, Even r ∧ r ≤ 2 * a + 2 ∧ r ≤ 2 * b + 2 ∧ r = 2 * a + 2 ∧
    r + 2 ≤ 2 * b := by
  refine ⟨4, 1, 3, ⟨2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega

end Witness

end HXT5
