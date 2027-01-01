/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue
public import Library.Base013.Centre
public import Library.Base013.Fold
public import Library.Base013.FoldPos
public import Library.Base013.Unfold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.OddHU

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem oddHU_of_eps [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0)
    (heps : ∀ i j : B, IsConj (cs.simple i) (cs.simple j) → OddJoined M i j) :
    ∃ (r : ℕ) (f : Fin (2 * r) → B), IsOddHUPath M (opp cs (K0 : Set B)) K0 r f := by
  have hK : Finite (parabolic cs (K0 : Set B)) := Glue.finite_parabolic cs _
  obtain ⟨hopp, hinv, hM⟩ := Glue.opp_spec cs (K0 : Set B) hK
  have hmaps : ∀ i ∈ K0, opp cs (K0 : Set B) i ∈ K0 := fun i hi => (hopp i hi).1
  -- (2) the colour swap is everywhere, without fixed node
  have hc : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → χ.colour i = χ.colour j → M i j = 2 :=
    fun _ _ _ _ hij h => Glue.coxeterMatrix_eq_two_of_colour_eq χ hij h
  obtain ⟨i0, hi0, hsw⟩ := hswap
  have hall := Centre.swap_all M K0 hconn χ.colour hc (opp cs (K0 : Set B)) hmaps hinv hM
    ⟨i0, hi0, hsw⟩
  -- (3) the flipped central edge and the halves
  have hacyc := Glue.coxeterGraph_isAcyclic cs
  obtain ⟨u, huK, T, hTK, huT, hadj, hpart, hedge, hconnT⟩ :=
    Centre.exists_flip M hacyc K0 hconn (opp cs (K0 : Set B)) hmaps hinv hM
      (fun i hi => (hall i hi).2)
  -- (4) the bridge label is odd and at least 3
  have hne : u ≠ opp cs (K0 : Set B) u := fun h => (hall u huK).2 h.symm
  have hodd : Odd (M u (opp cs (K0 : Set B) u)) :=
    Centre.odd_of_oddJoined M hacyc hne hadj
      (heps _ _ (Glue.isConj_simple_opp cs (K0 : Set B) hK (Finset.mem_coe.mpr huK)))
  have h3 : 3 ≤ M u (opp cs (K0 : Set B) u) := by
    have h1 : M u (opp cs (K0 : Set B) u) ≠ 1 := M.off_diagonal _ _ hne
    obtain ⟨k, hk⟩ := hodd
    omega
  -- (5) the fold, and the half is a path
  have hpos := FoldPos.fold_pos cs (opp cs (K0 : Set B)) u T huT
    (fun x hx => (hpart x (hTK hx)).mp hx)
    (fun x hx y hy => hM x (hTK hx) y (hTK hy))
    (fun x hx y hy hxy => by
      have hyK : y ∈ K0 := hTK hy
      obtain ⟨h1, h2⟩ :=
        hedge x hx (opp cs (K0 : Set B) y) (hmaps y hyK) ((hpart y hyK).mp hy) hxy
      refine ⟨h1, ?_⟩
      have h4 := congrArg (opp cs (K0 : Set B)) h2
      rwa [hinv y hyK, hinv u huK] at h4)
  obtain ⟨n, t, ht, ht0, htr, hm⟩ := Fold.half_path M u T _ huT hodd h3 hconnT hpos
  -- (6) unfold
  obtain ⟨f, hf⟩ := Unfold.isOddHUPath_of_half M (opp cs (K0 : Set B)) K0 T u n t hmaps hinv hM
    hTK hpart hedge ht ht0 htr hodd hm
  exact ⟨n + 1, f, hf⟩

end F13.OddHU
