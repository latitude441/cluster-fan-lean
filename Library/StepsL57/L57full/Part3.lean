/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL57.L57full.Part2
public import Library.Base011.Iso
public import Library.Base002.Main
public import Library.StepsL57.Identc1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open TwistedCore
namespace HXFACETKEYAux
namespace ASTAux

open AST

open Classical

section KeyList

/-- `flatMap` respects pointwise equality on the list. -/
theorem fm_congr {α β : Type*} : ∀ {l : List α} {g h : α → List β}, (∀ x ∈ l, g x = h x) → l.flatMap g = l.flatMap h
  | [], _, _, _ => rfl
  | a :: l, g, h, H => by
    rw [List.flatMap_cons, List.flatMap_cons, H a (by simp), fm_congr (fun x hx => H x (by simp [hx]))]

/-- `flatMap` is the flattening of `map`. -/
theorem fm_eq_flatten {α β : Type*} : ∀ (l : List α) (g : α → List β), l.flatMap g = (l.map g).flatten
  | [], _ => rfl
  | a :: l, g => by rw [List.flatMap_cons, List.map_cons, List.flatten_cons, fm_eq_flatten l g]

/-- Prefix-free item lists of the same length: equal flattenings (up to the tails) force equal items and equal tails. -/
theorem items_pf {α β : Type*} (ci : α → List ℕ) (ci' : β → List ℕ) (Pa : α → Prop) (Pb : β → Prop)
    (hpf : ∀ a b (s s' : List ℕ), Pa a → Pb b → ci a ++ s = ci' b ++ s' → ci a = ci' b ∧ s = s') :
    ∀ (l : List α) (l' : List β) (s s' : List ℕ), l.length = l'.length → (∀ a ∈ l, Pa a) → (∀ b ∈ l', Pb b) →
      l.flatMap ci ++ s = l'.flatMap ci' ++ s' → l.map ci = l'.map ci' ∧ s = s'
  | [], [], s, s', _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | a :: l, b :: l', s, s', hl, ha, hb, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := hpf a b _ _ (ha a (by simp)) (hb b (by simp)) h
    obtain ⟨h3, h4⟩ := items_pf ci ci' Pa Pb hpf l l' s s' (by simpa using hl) (fun x hx => ha x (by simp [hx]))
      (fun x hx => hb x (by simp [hx])) h2
    exact ⟨by rw [List.map_cons, List.map_cons, h1, h3], h4⟩

end KeyList

section KeyAST

variable {t m : ℕ}

theorem child_of_slotKids {F : Finset (AST.AV t m)} {I J : ℕ × ℕ} (h : some J ∈ AST.slotKids F I) :
    AST.IsParent F I J := by
  unfold AST.slotKids at h
  rw [List.mem_flatMap] at h
  obtain ⟨j, _, hj⟩ := h
  split_ifs at hj with hc
  · simp at hj
  · rw [List.mem_map] at hj
    obtain ⟨J', hJ', e⟩ := hj
    simp only [Option.some.injEq] at e
    subst e
    rw [Finset.mem_toList, Finset.mem_filter] at hJ'
    exact hJ'.2.1

theorem child_shorter {F : Finset (AST.AV t m)} (hF : AST.ProperIvs F) {I J : ℕ × ℕ} (h : AST.IsParent F I J) :
    J.2 - J.1 < I.2 - I.1 := by
  obtain ⟨_, hJ, ⟨hne, h1, h2⟩, _⟩ := h
  have hj := hF J hJ
  by_contra hc
  exact hne (Prod.ext (by omega) (by omega))

theorem ivs_card_le (F : Finset (AST.AV t m)) : (AST.ivs F).card ≤ (m + 2) * (m + 2) := by
  have hs : AST.ivs F ⊆ (Finset.range (m + 2)) ×ˢ (Finset.range (m + 2)) := by
    intro p hp
    unfold AST.ivs at hp
    rw [Finset.mem_image] at hp
    obtain ⟨v, _, rfl⟩ := hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨v.1.isLt, v.2.1.isLt⟩
  calc (AST.ivs F).card ≤ ((Finset.range (m + 2)) ×ˢ (Finset.range (m + 2))).card := Finset.card_le_card hs
    _ = (m + 2) * (m + 2) := by rw [Finset.card_product, Finset.card_range]

theorem prefSize_le (F : Finset (AST.AV t m)) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ) (I : ℕ × ℕ) :
    AST.prefSize F pf I ≤ (m + 2) * (m + 2) :=
  (Finset.card_filter_le _ _).trans (ivs_card_le F)

/-- The unfolded code at positive fuel, with the slot items written by `slotItem`. -/
theorem codeAux_succ (F : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (f : ℕ) (I : ℕ × ℕ) :
    AST.codeAux F rk pf (f + 1) I = 1 :: (rk (AST.resid F I) ++ ((m + 2) * (m + 2) - AST.prefSize F pf I) ::
      (AST.slotKids F I).length :: (AST.slotKids F I).flatMap (AST.slotItem (AST.codeAux F rk pf f))) := by
  rw [AST.codeAux]
  congr 1

theorem code_fuel (F : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (hF : AST.ProperIvs F) : ∀ (f f' : ℕ) (I : ℕ × ℕ), I.2 - I.1 < f → I.2 - I.1 < f' →
      AST.codeAux F rk pf f I = AST.codeAux F rk pf f' I := by
  intro f
  induction f with
  | zero => intro f' I h; omega
  | succ g ih =>
    intro f' I h h'
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    rw [codeAux_succ, codeAux_succ]
    congr 4
    apply fm_congr
    intro o ho
    rcases o with _ | J
    · rfl
    · have hc := child_shorter hF (child_of_slotKids ho)
      exact ih g' J (by omega) (by omega)

/-- A code with positive fuel starts with `1`. -/
theorem code_head (F : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (f : ℕ) (I : ℕ × ℕ) (hf : 0 < f) : ∃ r, AST.codeAux F rk pf f I = 1 :: r := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact ⟨_, codeAux_succ F rk pf g I⟩

theorem code_pf (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (k : ℕ) (hk : ∀ U, (rk U).length = k) (hF : AST.ProperIvs F) (hF' : AST.ProperIvs F') :
    ∀ (f f' : ℕ) (I I' : ℕ × ℕ) (s s' : List ℕ), I.2 - I.1 < f → I'.2 - I'.1 < f' →
      AST.codeAux F rk pf f I ++ s = AST.codeAux F' rk pf f' I' ++ s' →
      AST.codeAux F rk pf f I = AST.codeAux F' rk pf f' I' ∧ s = s' := by
  intro f
  induction f with
  | zero => intro f' I I' s s' h; omega
  | succ g ih =>
    intro f' I I' s s' h h' he
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    rw [codeAux_succ, codeAux_succ] at he ⊢
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at he
    obtain ⟨hr, he2⟩ := List.append_inj he (by rw [hk, hk])
    simp only [List.cons_append, List.cons.injEq] at he2
    obtain ⟨ha, hn, he3⟩ := he2
    have hitems := items_pf (AST.slotItem (AST.codeAux F rk pf g)) (AST.slotItem (AST.codeAux F' rk pf g'))
      (fun o => ∀ J, o = some J → J.2 - J.1 < g) (fun o => ∀ J, o = some J → J.2 - J.1 < g')
      (by
        intro a b u u' ha' hb' hab
        rcases a with _ | J <;> rcases b with _ | J'
        · exact ⟨rfl, by simpa [AST.slotItem] using hab⟩
        · exfalso
          obtain ⟨r, hr⟩ := code_head F' rk pf g' J' (by have := hb' J' rfl; omega)
          simp [AST.slotItem, hr] at hab
        · exfalso
          obtain ⟨r, hr⟩ := code_head F rk pf g J (by have := ha' J rfl; omega)
          simp [AST.slotItem, hr] at hab
        · exact ih g' J J' u u' (ha' J rfl) (hb' J' rfl) hab)
      (AST.slotKids F I) (AST.slotKids F' I') s s' hn
      (by
        intro o ho J e
        subst e
        have := child_shorter hF (child_of_slotKids ho)
        omega)
      (by
        intro o ho J e
        subst e
        have := child_shorter hF' (child_of_slotKids ho)
        omega)
      he3
    refine ⟨?_, hitems.2⟩
    rw [hr, ha, hn, fm_eq_flatten, fm_eq_flatten, hitems.1]

theorem code_decode (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (k : ℕ) (hk : ∀ U, (rk U).length = k) (hF : AST.ProperIvs F) (hF' : AST.ProperIvs F') (f f' : ℕ) (I I' : ℕ × ℕ)
    (h : I.2 - I.1 < f + 1) (h' : I'.2 - I'.1 < f' + 1)
    (he : AST.codeAux F rk pf (f + 1) I = AST.codeAux F' rk pf (f' + 1) I') :
    rk (AST.resid F I) = rk (AST.resid F' I') ∧ AST.prefSize F pf I = AST.prefSize F' pf I' ∧
      (AST.slotKids F I).map (AST.slotItem (AST.codeAux F rk pf f)) =
        (AST.slotKids F' I').map (AST.slotItem (AST.codeAux F' rk pf f')) := by
  rw [codeAux_succ, codeAux_succ] at he
  simp only [List.cons.injEq, true_and] at he
  obtain ⟨hr, he2⟩ := List.append_inj he (by rw [hk, hk])
  simp only [List.cons.injEq] at he2
  obtain ⟨ha, hn, he3⟩ := he2
  have hb := prefSize_le F pf I
  have hb' := prefSize_le F' pf I'
  refine ⟨hr, by omega, ?_⟩
  have hitems := items_pf (AST.slotItem (AST.codeAux F rk pf f)) (AST.slotItem (AST.codeAux F' rk pf f'))
    (fun o => ∀ J, o = some J → J.2 - J.1 < f) (fun o => ∀ J, o = some J → J.2 - J.1 < f')
    (by
      intro a b u u' ha' hb'' hab
      rcases a with _ | J <;> rcases b with _ | J'
      · exact ⟨rfl, by simpa [AST.slotItem] using hab⟩
      · exfalso
        obtain ⟨r, hr⟩ := code_head F' rk pf f' J' (by have := hb'' J' rfl; omega)
        simp [AST.slotItem, hr] at hab
      · exfalso
        obtain ⟨r, hr⟩ := code_head F rk pf f J (by have := ha' J rfl; omega)
        simp [AST.slotItem, hr] at hab
      · exact code_pf F F' rk pf k hk hF hF' f f' J J' u u' (ha' J rfl) (hb'' J' rfl) hab)
    (AST.slotKids F I) (AST.slotKids F' I') [] [] hn
    (by
      intro o ho J e
      subst e
      have := child_shorter hF (child_of_slotKids ho)
      omega)
    (by
      intro o ho J e
      subst e
      have := child_shorter hF' (child_of_slotKids ho)
      omega)
    (by rw [List.append_nil, List.append_nil]; exact he3)
  exact hitems.1

end KeyAST
end ASTAux

open AST Classical

section Slots
variable {t m : ℕ}

/-- The vertex intervals of `F` are proper intervals, pairwise nested or disjoint. -/
def LamFam (F : Finset (AV t m)) : Prop :=
  (∀ K ∈ ivs F, K.1 < K.2) ∧ (∀ K ∈ ivs F, ∀ K' ∈ ivs F, K ≠ K' → Lam K.1 K.2 K'.1 K'.2)

theorem parent_disjoint {F : Finset (AV t m)} {I J1 J2 : ℕ × ℕ} (hF : LamFam F) (h1 : IsParent F I J1)
    (h2 : IsParent F I J2) (hne : J1 ≠ J2) : J1.2 < J2.1 ∨ J2.2 < J1.1 := by
  unfold IsParent at h1 h2
  obtain ⟨_, hJ1, hin1, hmax1⟩ := h1
  obtain ⟨_, hJ2, hin2, hmax2⟩ := h2
  have hl := hF.2 J1 hJ1 J2 hJ2 hne
  unfold Lam Perp AST.Sub at hl
  rcases hl with hp | hs | hs
  · exact hp
  · exact absurd hin1 (hmax2 J1 hJ1 (by unfold Inside; exact ⟨fun h => hne h.symm, hs.1, hs.2⟩))
  · exact absurd hin2 (hmax1 J2 hJ2 (by unfold Inside; exact ⟨hne, hs.1, hs.2⟩))

/-- Children of a node in left-to-right order have increasing slots (the cell right after the left child is an own cell). -/
theorem slot_lt_of_parent {F : Finset (AV t m)} {I J1 J2 : ℕ × ℕ} (hF : LamFam F) (h1 : IsParent F I J1)
    (h2 : IsParent F I J2) (hlt : J1.2 < J2.1) : slotOf F I J1 < slotOf F I J2 := by
  have h1' := h1
  have h2' := h2
  unfold IsParent at h1' h2'
  obtain ⟨_, hJ1, hin1, hmax1⟩ := h1'
  obtain ⟨_, hJ2, hin2, _⟩ := h2'
  have hin1' := hin1
  unfold Inside at hin1' hin2
  have hJ1lt := hF.1 J1 hJ1
  have hJ2lt := hF.1 J2 hJ2
  have hc : J1.2 ∈ ownCells F I := by
    unfold ownCells
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro K hK hKI hcov
    obtain ⟨hc1, hc2⟩ := hcov
    by_cases hKJ : K = J1
    · rw [hKJ] at hc2
      omega
    · have hl := hF.2 K hK J1 hJ1 hKJ
      unfold Lam Perp AST.Sub at hl
      rcases hl with hp | hs | hs
      · omega
      · exact hmax1 K hK (by unfold Inside; exact ⟨fun h => hKJ h.symm, hs.1, hs.2⟩) hKI
      · omega
  unfold slotOf
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨J1.2, Finset.mem_filter.2 ⟨hc, hlt⟩, fun h => ?_⟩
    have := (Finset.mem_filter.1 h).2
    omega
  · intro c hc'
    rw [Finset.mem_filter] at hc' ⊢
    exact ⟨hc'.1, by omega⟩

/-- A slot holds at most one child. -/
theorem parent_eq_of_slot {F : Finset (AV t m)} {I J1 J2 : ℕ × ℕ} (hF : LamFam F) (h1 : IsParent F I J1)
    (h2 : IsParent F I J2) (hs : slotOf F I J1 = slotOf F I J2) : J1 = J2 := by
  by_contra hne
  rcases parent_disjoint hF h1 h2 hne with h | h
  · exact absurd hs (ne_of_lt (slot_lt_of_parent hF h1 h2 h))
  · exact absurd hs.symm (ne_of_lt (slot_lt_of_parent hF h2 h1 h))

end Slots

theorem inside_trans' {J K I : ℕ × ℕ} (h1 : AST.Inside J K) (h2 : AST.Inside K I) : AST.Inside J I := by
  obtain ⟨n1, a1, b1⟩ := h1
  obtain ⟨n2, a2, b2⟩ := h2
  refine ⟨fun e => ?_, a2.trans a1, b1.trans b2⟩
  subst e
  exact n2 (Prod.ext (by omega) (by omega))

theorem exists_child_above {t m : ℕ} {F : Finset (AST.AV t m)} (hF : AST.ProperIvs F) {A P : ℕ × ℕ} (hA : A ∈ AST.nodes F)
    (hP : P ∈ AST.ivs F) (hPA : AST.Inside P A) :
    ∃ J, AST.IsParent F A J ∧ (J = P ∨ AST.Inside P J) := by
  let S := (AST.ivs F).filter (fun K => (K = P ∨ AST.Inside P K) ∧ AST.Inside K A)
  have hS : S.Nonempty := ⟨P, by rw [Finset.mem_filter]; exact ⟨hP, Or.inl rfl, hPA⟩⟩
  obtain ⟨J, hJS, hmax⟩ := Finset.exists_max_image S (fun K => K.2 - K.1) hS
  rw [Finset.mem_filter] at hJS
  obtain ⟨hJ, hJP, hJA⟩ := hJS
  refine ⟨J, ⟨hA, hJ, hJA, fun K hK hJK hKA => ?_⟩, hJP⟩
  have hKS : K ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨hK, Or.inr ?_, hKA⟩
    rcases hJP with rfl | hPJ
    · exact hJK
    · exact inside_trans' hPJ hJK
  have h1 := hmax K hKS
  have hj := hF J hJ
  obtain ⟨hne, a1, b1⟩ := hJK
  exact hne (Prod.ext (by omega) (by omega))

theorem cyc_tri {t : ℕ} (L : Fin t → ℕ) {C D : Fin t} (h : C ≠ D) : CycLt L C D ∨ CycLt L D C := by
  unfold CycLt
  have : C.val ≠ D.val := fun h' => h (Fin.ext h')
  rw [Fin.lt_iff_val_lt_val, Fin.lt_iff_val_lt_val]
  omega

theorem filt_lt {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {C D : Fin t} (hCE : C ∈ setE L pos)
    (h : CycLt L C D) :
    ((setE L pos).filter (fun X => CycLt L X C)).card < ((setE L pos).filter (fun X => CycLt L X D)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨C, Finset.mem_filter.2 ⟨hCE, h⟩, ?_⟩
    rw [Finset.mem_filter]
    intro hc
    have h2 := hc.2
    unfold CycLt at h2
    rw [Fin.lt_iff_val_lt_val] at h2
    omega
  · intro X hX
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨hX.1, ?_⟩
    have h2 := hX.2
    unfold CycLt at h h2 ⊢
    rw [Fin.lt_iff_val_lt_val] at h h2 ⊢
    omega

theorem evPos_inj {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {C D : Fin t} (hC : C ∈ setE L pos)
    (hD : D ∈ setE L pos) (h : evPos L pos none C = evPos L pos none D) : C = D := by
  by_contra hne
  have e1 : ¬ ((none : Option (Fin t)) = some C) := fun h' => Option.some_ne_none _ h'.symm
  have e2 : ¬ ((none : Option (Fin t)) = some D) := fun h' => Option.some_ne_none _ h'.symm
  unfold evPos at h
  rw [if_neg e1, if_neg e2] at h
  rcases cyc_tri L hne with h1 | h1
  · have := filt_lt (pos := pos) hC h1; omega
  · have := filt_lt (pos := pos) hD h1; omega

section Labels
variable {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem neutral_label {U : Finset (Fin t)} (hu : U ∈ labels L pos cL cR)
    (hn : rankOf L pos cL cR BL BR BX BY none U = none) : U = guard L pos cL cR := by
  classical
  have h : U ∉ ordUnits L pos cL cR := by
    unfold rankOf at hn
    split at hn
    · contradiction
    next he =>
      split at hn
      · contradiction
      next hl =>
        split at hn
        · contradiction
        next hr =>
          simpa [ordUnits, Finset.mem_union, Finset.mem_image, eq_comm, and_comm, and_left_comm, and_assoc] using
            (show (¬ (∃ j, unitOf cL j = U) ∧ ¬ (∃ j, unitOf cR j = U)) ∧
              ¬ (∃ C, C ∈ setE L pos ∧ U = {C}) from ⟨⟨hl, hr⟩, he⟩)
  unfold labels at hu
  split at hu
  · exact (h hu).elim
  · exact (Finset.mem_insert.mp hu).resolve_right h

theorem rank_spec {U : Finset (Fin t)} {a : ℕ × ℕ}
    (h : rankOf L pos cL cR BL BR BX BY none U = some a) :
    (∃ C ∈ setE L pos, U = {C} ∧ (a.1 = 0 ∨ a.1 = 2) ∧ a.2 = evPos L pos none C) ∨
    (∃ j, U = unitOf cL j ∧ (a.1 = 1 ∨ a.1 = 3) ∧ a.2 = ((setP L pos).card + 1)/2 - j.val) ∨
    (∃ j, U = unitOf cR j ∧ (a.1 = 1 ∨ a.1 = 3) ∧
      a.2 = ((setP L pos).card + 1)/2 + ((setM L pos).card + 1)/2 + 1 - j.val) := by
  unfold rankOf at h
  split at h
  next e =>
    cases Option.some.inj h
    exact Or.inl ⟨e.choose, e.choose_spec.1, e.choose_spec.2, by dsimp; split <;> simp, rfl⟩
  next =>
    split at h
    next e =>
      cases Option.some.inj h
      exact Or.inr (Or.inl ⟨e.choose, e.choose_spec.symm, by dsimp; split <;> simp, rfl⟩)
    next =>
      split at h
      next e =>
        cases Option.some.inj h
        exact Or.inr (Or.inr ⟨e.choose, e.choose_spec.symm, by dsimp; split <;> simp, rfl⟩)
      next => contradiction

theorem some_rank_inj {U V : Finset (Fin t)} {a : ℕ × ℕ}
    (hu : rankOf L pos cL cR BL BR BX BY none U = some a)
    (hv : rankOf L pos cL cR BL BR BX BY none V = some a) : U = V := by
  rcases rank_spec hu with ⟨C,hC,rfl,hc,hp⟩ | ⟨i,rfl,hc,hp⟩ | ⟨i,rfl,hc,hp⟩ <;>
    rcases rank_spec hv with ⟨D,hD,rfl,hd,hq⟩ | ⟨j,rfl,hd,hq⟩ | ⟨j,rfl,hd,hq⟩
  · rw [evPos_inj hC hD (hp.symm.trans hq)]
  · omega
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  · have := j.isLt; omega
  · omega
  · have := i.isLt; omega
  · exact congrArg _ (Fin.ext (by have := i.isLt; have := j.isLt; omega))

theorem LABELTOK {U V : Finset (Fin t)} (hu : U ∈ labels L pos cL cR)
    (hv : V ∈ labels L pos cL cR)
    (h : rkTok2 (rankOf L pos cL cR BL BR BX BY none) U =
      rkTok2 (rankOf L pos cL cR BL BR BX BY none) V) : U = V := by
  cases hU : rankOf L pos cL cR BL BR BX BY none U with
  | none =>
    cases hV : rankOf L pos cL cR BL BR BX BY none V with
    | none => exact (neutral_label hu hU).trans (neutral_label hv hV).symm
    | some b => simp [rkTok2, hU, hV] at h
  | some a =>
    cases hV : rankOf L pos cL cR BL BR BX BY none V with
    | none => simp [rkTok2, hU, hV] at h
    | some b =>
      have hab : a = b := by
        simp only [rkTok2, hU, hV, List.cons.injEq, true_and, and_true] at h
        exact Prod.ext h.1 h.2
      exact some_rank_inj (hab ▸ hU) hV

end Labels

section SlotsAndCells

variable {t m : ℕ} {F : Finset (AV t m)} {I J K : ℕ × ℕ}

noncomputable def entry (F : Finset (AV t m)) (I : ℕ × ℕ) (j : ℕ) :
    Option (ℕ × ℕ) :=
  if h : ∃ J, IsParent F I J ∧ slotOf F I J = j then some h.choose else none

theorem entry_spec (hF : LamFam F) {j : ℕ} :
    entry F I j = some J ↔ IsParent F I J ∧ slotOf F I J = j := by
  unfold entry
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hJ
      exact parent_eq_of_slot hF h.choose_spec.1 hJ.1 (h.choose_spec.2.trans hJ.2.symm)
  next h => simpa using fun (hp : IsParent F I J) => fun he => h ⟨J, hp, he⟩

theorem SLOTSEP (hF : LamFam F) (I : ℕ × ℕ) :
    slotKids F I = (List.range (width F I + 1)).map (entry F I) := by
  unfold slotKids
  conv_rhs => rw [List.map_eq_flatMap]
  apply ASTAux.fm_congr
  intro j _
  by_cases h : ∃ J, IsParent F I J ∧ slotOf F I J = j
  · have hn : ¬ (∀ J, IsParent F I J → slotOf F I J ≠ j) :=
      fun a => a h.choose h.choose_spec.1 h.choose_spec.2
    have hs : ((ivs F).filter (fun J => IsParent F I J ∧ slotOf F I J = j)) = {h.choose} := by
      ext K
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hK, e⟩
        exact parent_eq_of_slot hF hK h.choose_spec.1 (e.trans h.choose_spec.2.symm)
      · rintro rfl
        exact ⟨h.choose_spec.1.2.1, h.choose_spec⟩
    rw [if_neg hn, hs]
    simp only [entry, dif_pos h, Finset.toList_singleton, List.map_cons, List.map_nil]
  · have hz : ∀ J, IsParent F I J → slotOf F I J ≠ j := fun J hp he => h ⟨J, hp, he⟩
    rw [if_pos hz]
    simp only [entry, dif_neg h]

def cellsOf : Option (ℕ × ℕ) → Finset ℕ
  | none => ∅
  | some J => Finset.Ico J.1 J.2

abbrev span (I : ℕ × ℕ) := I.2 - I.1

theorem slot_bound (F : Finset (AV t m)) (I J : ℕ × ℕ) : slotOf F I J ≤ width F I :=
  Finset.card_filter_le _ _

/-- Count the cells to the left of a cut between slots. -/
theorem count_cut (hF : LamFam F) (hI : I ∈ nodes F) (x k : ℕ)
    (hax : I.1 ≤ x) (hxb : x ≤ I.2)
    (hcut : ∀ J, IsParent F I J →
      (slotOf F I J < k → J.2 ≤ x) ∧ (k ≤ slotOf F I J → x ≤ J.1)) :
    x - I.1 = ((ownCells F I).filter (· < x)).card +
      ∑ j ∈ Finset.range k, (cellsOf (entry F I j)).card := by
  classical
  let A := (ownCells F I).filter (· < x)
  let B := (Finset.range k).biUnion (fun j => cellsOf (entry F I j))
  have memB {c : ℕ} : c ∈ B ↔ ∃ J, IsParent F I J ∧ slotOf F I J < k ∧ J.1 ≤ c ∧ c < J.2 := by
    constructor
    · intro hc
      obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp hc
      cases e : entry F I j with
      | none => simp [e, cellsOf] at he
      | some J =>
        obtain ⟨hp, hs⟩ := (entry_spec hF).mp e
        exact ⟨J, hp, hs ▸ Finset.mem_range.mp hj, by simpa [e, cellsOf] using he⟩
    · rintro ⟨J, hp, hj, hc⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨_, Finset.mem_range.mpr hj, by simpa [(entry_spec hF).mpr ⟨hp,rfl⟩, cellsOf] using hc⟩
  have cover : Finset.Ico I.1 x = A ∪ B := by
    ext c
    rw [Finset.mem_Ico, Finset.mem_union, memB]
    constructor
    · rintro ⟨hac,hcx⟩
      by_cases ho : c ∈ ownCells F I
      · exact Or.inl (Finset.mem_filter.mpr ⟨ho,hcx⟩)
      · simp only [ownCells, Finset.mem_filter, Finset.mem_Ico] at ho
        push_neg at ho
        obtain ⟨D, hD, hDI, hd1, hd2⟩ := ho ⟨hac, lt_of_lt_of_le hcx hxb⟩
        obtain ⟨J, hp, hJD⟩ := exists_child_above hF.1 hI hD hDI
        have hcov : J.1 ≤ c ∧ c < J.2 := by
          rcases hJD with rfl | h
          · exact ⟨hd1,hd2⟩
          · exact ⟨h.2.1.trans hd1, hd2.trans_le h.2.2⟩
        exact Or.inr ⟨J, hp, lt_of_not_ge (fun hn => (not_le_of_gt hcx) ((hcut J hp).2 hn |>.trans hcov.1)), hcov⟩
    · rintro (ha | ⟨J,hp,hk,hc1,hc2⟩)
      · obtain ⟨ho, hlt⟩ := Finset.mem_filter.mp ha
        exact ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp ho).1).1, hlt⟩
      · exact ⟨hp.2.2.1.2.1.trans hc1, hc2.trans_le ((hcut J hp).1 hk)⟩
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c ha hb
    obtain ⟨J,hp,_,hc⟩ := memB.mp hb
    have ho : c ∈ ownCells F I := (Finset.mem_filter.mp ha).1
    exact (Finset.mem_filter.mp ho).2 J hp.2.1 hp.2.2.1 hc
  have sep : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint (fun j => cellsOf (entry F I j)) := by
    intro i _ j _ hij
    change Disjoint (cellsOf (entry F I i)) (cellsOf (entry F I j))
    cases ei : entry F I i with
    | none => simp [cellsOf]
    | some P =>
      cases ej : entry F I j with
      | none => simp [cellsOf]
      | some Q =>
        obtain ⟨hP, hp⟩ := (entry_spec hF).mp ei
        obtain ⟨hQ, hq⟩ := (entry_spec hF).mp ej
        have hd := parent_disjoint hF hP hQ (fun e => hij (hp.symm.trans ((congrArg _ e).trans hq)))
        apply Finset.disjoint_left.mpr
        intro c h1 h2
        obtain ⟨a,b⟩ := Finset.mem_Ico.mp h1
        obtain ⟨d,e⟩ := Finset.mem_Ico.mp h2
        omega
  have h := congrArg Finset.card cover
  rwa [Nat.card_Ico, Finset.card_union_of_disjoint disj, Finset.card_biUnion sep] at h

theorem total_span (hF : LamFam F) (hI : I ∈ nodes F) (hi : I.1 ≤ I.2) :
    span I = width F I + ∑ j ∈ Finset.range (width F I + 1), (cellsOf (entry F I j)).card := by
  have h := count_cut hF hI I.2 (width F I + 1) hi le_rfl (by
    intro J hp
    exact ⟨fun _ => hp.2.2.1.2.2, fun h => by have := slot_bound F I J; omega⟩)
  have he : (ownCells F I).filter (· < I.2) = ownCells F I := by
    apply Finset.filter_true_of_mem
    intro c hc
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2
  simpa [he, width] using h

theorem child_start (hF : LamFam F) (hp : IsParent F I J) :
    J.1 - I.1 = slotOf F I J + ∑ j ∈ Finset.range (slotOf F I J), (cellsOf (entry F I j)).card := by
  have hj := hF.1 J hp.2.1
  have hji := hp.2.2.1
  apply count_cut hF hp.1 J.1 (slotOf F I J) hji.2.1 (hj.le.trans hji.2.2)
  intro K hk
  by_cases e : K = J
  · subst K
    exact ⟨fun h => (Nat.lt_irrefl _ h).elim, fun _ => le_rfl⟩
  rcases parent_disjoint hF hk hp e with h | h
  · have hs := slot_lt_of_parent hF hk hp h
    exact ⟨fun _ => h.le, fun hn => (Nat.not_lt_of_ge hn hs).elim⟩
  · have hs := slot_lt_of_parent hF hp hk h
    exact ⟨fun hn => (Nat.lt_asymm hn hs).elim, fun _ => hj.le.trans h.le⟩

end SlotsAndCells

section Reconstruction

variable {t m : ℕ} {F G : Finset (AV t m)} {I P J : ℕ × ℕ}
  {rk : Finset (Fin t) → List ℕ} {k : ℕ} {pf : Finset (AV t m) → ℕ × ℕ → ℕ}

noncomputable abbrev nodeCode (F : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ)
    (pf : Finset (AV t m) → ℕ × ℕ → ℕ) (I : ℕ × ℕ) :=
  codeAux F rk pf (span I + 1) I

def MatchSlot (F G : Finset (AV t m)) (rk : Finset (Fin t) → List ℕ)
    (pf : Finset (AV t m) → ℕ × ℕ → ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Prop
  | none, none => True
  | some J, some K => nodeCode F rk pf J = nodeCode G rk pf K
  | _, _ => False

theorem match_slots (hF : LamFam F) (hG : LamFam G) (hr : ∀ U, (rk U).length = k)
    (e : nodeCode F rk pf I = nodeCode G rk pf P) :
    rk (resid F I) = rk (resid G P) ∧ width F I = width G P ∧
    ∀ j, j < width F I + 1 → MatchSlot F G rk pf (entry F I j) (entry G P j) := by
  obtain ⟨ht, _, hm⟩ := ASTAux.code_decode F G rk pf k hr hF.1 hG.1
    (span I) (span P) I P (Nat.lt_succ_self _) (Nat.lt_succ_self _) e
  rw [SLOTSEP hF, SLOTSEP hG] at hm
  have hw := congrArg List.length hm
  simp only [List.length_map, List.length_range, Nat.add_left_inj] at hw
  refine ⟨ht, hw, ?_⟩
  intro j hj
  have h1 : j < ((List.range (width F I + 1)).map (entry F I) |>.map
      (slotItem (codeAux F rk pf (span I)))).length := by simpa only [List.length_map, List.length_range] using hj
  have h2 := List.getElem_of_eq hm h1
  simp only [List.getElem_map, List.getElem_range] at h2
  cases e1 : entry F I j with
  | none =>
    cases e2 : entry G P j with
    | none => trivial
    | some K =>
      have hs := ASTAux.child_shorter hG.1 ((entry_spec hG).mp e2).1
      obtain ⟨_, hh⟩ := ASTAux.code_head G rk pf (span P) K (lt_of_le_of_lt (Nat.zero_le _) hs)
      simp [e1, e2, slotItem, hh] at h2
  | some J =>
    have hs := ASTAux.child_shorter hF.1 ((entry_spec hF).mp e1).1
    cases e2 : entry G P j with
    | none =>
      obtain ⟨_, hh⟩ := ASTAux.code_head F rk pf (span I) J (lt_of_le_of_lt (Nat.zero_le _) hs)
      simp [e1, e2, slotItem, hh] at h2
    | some K =>
      have hs' := ASTAux.child_shorter hG.1 ((entry_spec hG).mp e2).1
      have he : codeAux F rk pf (span I) J = codeAux G rk pf (span P) K := by
        simpa only [e1, e2, slotItem] using h2
      exact (ASTAux.code_fuel F rk pf hF.1 _ _ J (Nat.lt_succ_self _) hs).trans
        (he.trans (ASTAux.code_fuel G rk pf hG.1 _ _ K hs' (Nat.lt_succ_self _)))

theorem match_card (hF : LamFam F) (hG : LamFam G) {j : ℕ}
    (hm : MatchSlot F G rk pf (entry F I j) (entry G P j))
    (rec : ∀ J K, IsParent F I J → IsParent G P K → nodeCode F rk pf J = nodeCode G rk pf K →
      span J = span K) :
    (cellsOf (entry F I j)).card = (cellsOf (entry G P j)).card := by
  cases e1 : entry F I j <;> cases e2 : entry G P j
  · rfl
  · exfalso; simpa only [e1,e2,MatchSlot] using hm
  · exfalso; simpa only [e1,e2,MatchSlot] using hm
  · simp only [e1,e2,MatchSlot] at hm
    simpa only [cellsOf, Nat.card_Ico] using rec _ _ ((entry_spec hF).mp e1).1 ((entry_spec hG).mp e2).1 hm

theorem span_eq (hF : LamFam F) (hG : LamFam G) (hr : ∀ U, (rk U).length = k)
    (hI : I ∈ nodes F) (hP : P ∈ nodes G) (hi : I.1 ≤ I.2) (hp : P.1 ≤ P.2)
    (e : nodeCode F rk pf I = nodeCode G rk pf P) : span I = span P := by
  induction d : span I using Nat.strong_induction_on generalizing I P with
  | h d ih =>
    obtain ⟨_,hw,hm⟩ := match_slots hF hG hr e
    rw [← d, total_span hF hI hi, total_span hG hP hp, ← hw]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    apply match_card hF hG (hm j (Finset.mem_range.mp hj))
    intro J K hJ hK ec
    exact ih (span J) (d ▸ ASTAux.child_shorter hF.1 hJ)
      (Finset.mem_insert_of_mem hJ.2.1) (Finset.mem_insert_of_mem hK.2.1)
      (hF.1 _ hJ.2.1).le (hG.1 _ hK.2.1).le ec rfl

theorem match_child (hF : LamFam F) (hG : LamFam G) (hr : ∀ U, (rk U).length = k)
    (e : nodeCode F rk pf I = nodeCode G rk pf I) (hJ : IsParent F I J) :
    IsParent G I J ∧ nodeCode F rk pf J = nodeCode G rk pf J := by
  obtain ⟨_, _, hm⟩ := match_slots hF hG hr e
  let j := slotOf F I J
  have hj : j < width F I + 1 := Nat.lt_succ_of_le (slot_bound F I J)
  have hs := hm j hj
  rw [(entry_spec hF).mpr ⟨hJ,rfl⟩] at hs
  cases hK : entry G I j with
  | none => rw [hK] at hs; exact False.elim hs
  | some K =>
    rw [hK] at hs
    obtain ⟨hp, he⟩ := (entry_spec hG).mp hK
    have samespan {A B : ℕ × ℕ} (a : IsParent F I A) (b : IsParent G I B)
        (ec : nodeCode F rk pf A = nodeCode G rk pf B) : span A = span B :=
      span_eq hF hG hr (Finset.mem_insert_of_mem a.2.1) (Finset.mem_insert_of_mem b.2.1)
        (hF.1 _ a.2.1).le (hG.1 _ b.2.1).le ec
    have sl := samespan hJ hp hs
    have sums : ∑ i ∈ Finset.range j, (cellsOf (entry F I i)).card =
        ∑ i ∈ Finset.range j, (cellsOf (entry G I i)).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact match_card hF hG (hm i ((Finset.mem_range.mp hi).trans hj))
        (fun _ _ a b ec => samespan a b ec)
    have s1 := child_start hF hJ
    have s2 := child_start hG hp
    change J.1 - I.1 = j + _ at s1
    rw [he, ← sums] at s2
    have b1 := hp.2.2.1.2.1
    have b2 := hJ.2.2.1.2.1
    have b3 := hF.1 J hJ.2.1
    have b4 := hG.1 K hp.2.1
    have off : J.1 - I.1 = K.1 - I.1 := s1.trans s2.symm
    have starts : J.1 = K.1 := by omega
    have eql : J = K := Prod.ext starts (by dsimp only [span] at sl; omega)
    subst K
    exact ⟨hp, hs⟩

theorem descend (hF : LamFam F) (hG : LamFam G) (hr : ∀ U, (rk U).length = k)
    (hI : I ∈ nodes F) (e : nodeCode F rk pf I = nodeCode G rk pf I)
    (hJ : J ∈ ivs F) (hin : Inside J I) :
    J ∈ ivs G ∧ nodeCode F rk pf J = nodeCode G rk pf J := by
  induction d : span I using Nat.strong_induction_on generalizing I with
  | h d ih =>
    obtain ⟨K,hp,rfl | hc⟩ := exists_child_above hF.1 hI hJ hin
    · obtain ⟨hg,ec⟩ := match_child hF hG hr e hp
      exact ⟨hg.2.1,ec⟩
    · obtain ⟨_,ec⟩ := match_child hF hG hr e hp
      exact ih (span K) (d ▸ ASTAux.child_shorter hF.1 hp) (Finset.mem_insert_of_mem hp.2.1) ec hc rfl

theorem IVREBUILD (hF : LamFam F) (hG : LamFam G) (hr : ∀ U, (rk U).length = k)
    (hf : ∀ J ∈ ivs F, Inside J (0,m+1)) (hg : ∀ J ∈ ivs G, Inside J (0,m+1))
    (e : keyL57 F rk pf = keyL57 G rk pf) :
    ivs F = ivs G ∧ ∀ I ∈ nodes F, rk (resid F I) = rk (resid G I) := by
  have er : nodeCode F rk pf (0,m+1) = nodeCode G rk pf (0,m+1) := by
    simpa only [nodeCode, span, Nat.sub_zero, keyL57, Nat.add_assoc] using e
  have subFG := fun J hJ => descend hF hG hr (Finset.mem_insert_self ..) er hJ (hf J hJ)
  have subGF := fun J hJ => descend hG hF hr (Finset.mem_insert_self ..) er.symm hJ (hg J hJ)
  refine ⟨Finset.Subset.antisymm (fun J hj => (subFG J hj).1) (fun J hj => (subGF J hj).1), ?_⟩
  intro I hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact (match_slots hF hG hr er).1
  · exact (match_slots hF hG hr (subFG I hi).2).1

end Reconstruction

theorem facetkey : GLUA.KEYINJ := by
  classical
  intro n t L pos cL cR gX gY BL BR BX BY F G ho _ hF hG e
  let rk := rkTok2 (rankOf L pos cL cR BL BR BX BY none)
  have hr (U) : (rk U).length = 3 := by
    dsimp only [rk, rkTok2]
    cases rankOf L pos cL cR BL BR BX BY none U <;> rfl
  have pc := LQ99.pcpure
  have treeF := ATBAux.FACET_TREE pc ho hF.1
  have treeG := ATBAux.FACET_TREE pc ho hG.1
  have root {I : ℕ × ℕ} (h : IsInterval (n/2) I.1 I.2) : Inside I (0,n/2+1) :=
    ⟨fun p => h.2.2 ⟨congrArg Prod.fst p, congrArg Prod.snd p⟩, Nat.zero_le _, h.2.1⟩
  obtain ⟨hi, ht⟩ := IVREBUILD (F := F) (G := G) (pf := pref)
    ⟨fun _ h => (treeF.1 _ h).1, treeF.2.1⟩ ⟨fun _ h => (treeG.1 _ h).1, treeG.2.1⟩
    hr (fun _ h => root (treeF.1 _ h)) (fun _ h => root (treeG.1 _ h)) e
  apply ATBAux.INJ hF.1.1 hG.1.1 hi
  intro I hI
  exact LABELTOK (treeF.2.2.1.1 hI) (treeG.2.2.1.1 (hi ▸ hI)) (ht I hI)

end HXFACETKEYAux

theorem unitProof_FACETKEY : UNIT_FACETKEY := by
  exact HXFACETKEYAux.facetkey

-- is byte-equal to the lines above) =====

namespace LQ92Aux

open AST
open Classical

variable {t : ℕ}

theorem mem_dom {f : Fin t → Option Bool} {C : Fin t} : C ∈ AST.dom f ↔ f C ≠ none := by
  simp [AST.dom]

/-- Membership in a filter whose decidability instance is taken from the goal. -/
theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {S : Finset α} {a : α} (h1 : a ∈ S) (h2 : p a) :
    a ∈ @Finset.filter α p inst S := Finset.mem_filter.2 ⟨h1, h2⟩

/-- The partial function with domain `Z` and values `σ`. -/
noncomputable def memOf (Z : Finset (Fin t)) (σ : Fin t → Bool) : Fin t → Option Bool :=
  fun x => if x ∈ Z then some (σ x) else none

theorem dom_memOf (Z : Finset (Fin t)) (σ : Fin t → Bool) : AST.dom (memOf Z σ) = Z := by
  ext x
  rw [mem_dom]
  unfold memOf
  split_ifs with h <;> simp [h]

theorem memOf_pos {Z : Finset (Fin t)} {σ : Fin t → Bool} {x : Fin t} (h : x ∈ Z) : memOf Z σ x = some (σ x) := by
  simp only [memOf]; rw [if_pos h]

theorem memOf_neg {Z : Finset (Fin t)} {σ : Fin t → Bool} {x : Fin t} (h : x ∉ Z) : memOf Z σ x = none := by
  simp only [memOf]; rw [if_neg h]

theorem dom_restr (S : Finset (Fin t)) (f : Fin t → Option Bool) : AST.dom (AST.restr S f) = S ∩ AST.dom f := by
  ext C
  rw [mem_dom, Finset.mem_inter, mem_dom]
  unfold AST.restr
  split_ifs with h <;> simp [h]

theorem agree_restr (S : Finset (Fin t)) {f g : Fin t → Option Bool} (h : AST.Agree f g) :
    AST.Agree (AST.restr S f) (AST.restr S g) := by
  intro C h1 h2
  simp only [AST.restr] at h1 h2 ⊢
  split_ifs with hC
  · rw [if_pos hC] at h1 h2; exact h C h1 h2
  · rfl

theorem eq_of_comp_card {A B : Finset (Fin t)} (h : A ⊆ B ∨ B ⊆ A) (hc : A.card = B.card) : A = B := by
  rcases h with h | h
  · exact Finset.eq_of_subset_of_card_le h (by omega)
  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm

theorem thr_comp (S : Finset (Fin t)) (e : Fin t → ℕ) (a b : ℕ) :
    S.filter (fun x => e x < a) ⊆ S.filter (fun x => e x ≤ b) ∨
    S.filter (fun x => e x ≤ b) ⊆ S.filter (fun x => e x < a) := by
  rcases le_or_gt a b with h | h
  · left; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  · right; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

theorem thr_comp2 (S : Finset (Fin t)) (e : Fin t → ℕ) (a b : ℕ) :
    S.filter (fun x => e x ≤ a) ⊆ S.filter (fun x => e x ≤ b) ∨
    S.filter (fun x => e x ≤ b) ⊆ S.filter (fun x => e x ≤ a) := by
  rcases le_total a b with h | h
  · left; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  · right; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

/-- Every size `k + 1 ≤ |S|` is the size of a threshold set of an injective key. -/
theorem exists_thr (S : Finset (Fin t)) (e : Fin t → ℕ) (he : Function.Injective e) (k : ℕ) (hk : k < S.card) :
    ∃ b, (S.filter (fun x => e x ≤ b)).card = k + 1 := by
  have hT : (S.image e).card = S.card := Finset.card_image_of_injective S he
  let g := (S.image e).orderEmbOfFin hT
  refine ⟨g ⟨k, hk⟩, ?_⟩
  have h1 : (S.filter (fun x => e x ≤ g ⟨k, hk⟩)).image e = (S.image e).filter (fun y => y ≤ g ⟨k, hk⟩) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨hx, hle⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hle⟩
    · rintro ⟨⟨x, hx, rfl⟩, hle⟩; exact ⟨x, ⟨hx, hle⟩, rfl⟩
  have h2 : (S.image e).filter (fun y => y ≤ g ⟨k, hk⟩) = (Finset.Iic (⟨k, hk⟩ : Fin S.card)).map g.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iic]
    constructor
    · rintro ⟨hy, hle⟩
      have hr : y ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨i, rfl⟩ := hr
      exact ⟨i, (g.le_iff_le).1 hle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem (S.image e) hT i, (g.le_iff_le).2 hi⟩
  have h3 := Finset.card_image_of_injective (S.filter (fun x => e x ≤ g ⟨k, hk⟩)) he
  rw [← h3, h1, h2, Finset.card_map]
  simp

/-- The sign value read off a family of agreeing partial functions (`+` where none is defined). -/
noncomputable def sig (Dset : Finset (Fin t → Option Bool)) (x : Fin t) : Bool :=
  if h : ∃ f ∈ Dset, f x ≠ none then ((Classical.choose h) x).getD true else true

theorem sig_spec (Dset : Finset (Fin t → Option Bool)) (hag : ∀ f ∈ Dset, ∀ g ∈ Dset, AST.Agree f g)
    (f : Fin t → Option Bool) (hf : f ∈ Dset) (x : Fin t) (hx : f x ≠ none) : f x = some (sig Dset x) := by
  have h : ∃ f ∈ Dset, f x ≠ none := ⟨f, hf, hx⟩
  unfold sig
  rw [dif_pos h]
  obtain ⟨hg, hgx⟩ := Classical.choose_spec h
  rw [hag f hf _ hg x hx hgx]
  cases hc : (Classical.choose h) x with
  | none => exact absurd hc hgx
  | some b => rfl

/-- The domains of a family. -/
noncomputable def DDom (Dset : Finset (Fin t → Option Bool)) : Finset (Finset (Fin t)) := Dset.image AST.dom

/-- The number of domains missing `x`. -/
noncomputable def Nk (DD : Finset (Finset (Fin t))) (x : Fin t) : ℕ := (DD.filter (fun D => x ∉ D)).card

/-- The number of domains strictly inside `D`. -/
noncomputable def cD (DD : Finset (Finset (Fin t))) (D : Finset (Fin t)) : ℕ := (DD.filter (fun D' => D' ⊂ D)).card

/-- An injective key: first the depth `Nk`, then the index. -/
noncomputable def ekey (DD : Finset (Finset (Fin t))) (x : Fin t) : ℕ := x.val + t * Nk DD x

theorem ekey_mod (DD : Finset (Finset (Fin t))) (x : Fin t) : ekey DD x % t = x.val := by
  unfold ekey; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

theorem ekey_inj (DD : Finset (Finset (Fin t))) : Function.Injective (ekey DD) := by
  intro x y h
  apply Fin.ext
  rw [← ekey_mod DD x, ← ekey_mod DD y, h]

theorem mem_iff_Nk (DD : Finset (Finset (Fin t))) (hnest : ∀ D ∈ DD, ∀ D' ∈ DD, D ⊆ D' ∨ D' ⊆ D)
    (D : Finset (Fin t)) (hD : D ∈ DD) (x : Fin t) : x ∈ D ↔ Nk DD x ≤ cD DD D := by
  constructor
  · intro hx
    apply Finset.card_le_card
    intro D' hD'
    simp only [Finset.mem_filter] at hD' ⊢
    refine ⟨hD'.1, ?_⟩
    rcases hnest D hD D' hD'.1 with h | h
    · exact absurd (h hx) hD'.2
    · rw [Finset.ssubset_iff_subset_ne]
      exact ⟨h, fun heq => hD'.2 (by rw [heq]; exact hx)⟩
  · intro hle
    by_contra hx
    have hsub : insert D (DD.filter (fun D' => D' ⊂ D)) ⊆ DD.filter (fun D' => x ∉ D') := by
      intro D' hD'
      rw [Finset.mem_insert] at hD'
      rcases hD' with rfl | hD'
      · exact Finset.mem_filter.2 ⟨hD, hx⟩
      · have h12 := Finset.mem_filter.1 hD'
        exact Finset.mem_filter.2 ⟨h12.1, fun hx' => hx ((Finset.ssubset_iff_subset_ne.1 h12.2).1 hx')⟩
    have hnot : D ∉ DD.filter (fun D' => D' ⊂ D) := by
      intro h
      exact (Finset.ssubset_iff_subset_ne.1 (Finset.mem_filter.1 h).2).2 rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    unfold Nk cD at hle
    omega

theorem mem_iff_ekey (DD : Finset (Finset (Fin t))) (hnest : ∀ D ∈ DD, ∀ D' ∈ DD, D ⊆ D' ∨ D' ⊆ D)
    (D : Finset (Fin t)) (hD : D ∈ DD) (x : Fin t) : x ∈ D ↔ ekey DD x < t * (cD DD D + 1) := by
  rw [mem_iff_Nk DD hnest D hD x]
  unfold ekey
  have hx := x.isLt
  rw [Nat.mul_add, Nat.mul_one]
  constructor
  · intro h
    have h2 := Nat.mul_le_mul_left t h
    generalize t * Nk DD x = A at *
    generalize t * cD DD D = B at *
    omega
  · intro h
    by_contra h'
    have h3 : cD DD D + 1 ≤ Nk DD x := by omega
    have h2 := Nat.mul_le_mul_left t h3
    rw [Nat.mul_add, Nat.mul_one] at h2
    generalize t * Nk DD x = A at *
    generalize t * cD DD D = B at *
    omega

theorem exists_chain (S : Finset (Fin t)) (Dset : Finset (Fin t → Option Bool))
    (hdom : ∀ f ∈ Dset, AST.dom f ⊆ S) (hodd : ∀ f ∈ Dset, (AST.dom f).card % 2 = 1)
    (hag : ∀ f ∈ Dset, ∀ g ∈ Dset, AST.Agree f g)
    (hnest : ∀ f ∈ Dset, ∀ g ∈ Dset, AST.dom f ⊆ AST.dom g ∨ AST.dom g ⊆ AST.dom f) :
    ∃ c : AST.MaxChainOn S, ∀ f ∈ Dset, f ∈ Set.range c.mem := by
  have hnestD : ∀ D ∈ DDom Dset, ∀ D' ∈ DDom Dset, D ⊆ D' ∨ D' ⊆ D := by
    intro D hD D' hD'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hD'
    exact hnest f hf g hg
  have he := ekey_inj (DDom Dset)
  have hb : ∀ j : Fin ((S.card + 1) / 2), ∃ b, (S.filter (fun x => ekey (DDom Dset) x ≤ b)).card = 2 * j.val + 1 :=
    fun j => exists_thr S (ekey (DDom Dset)) he (2 * j.val) (by have := j.isLt; omega)
  choose bj hbj using hb
  refine ⟨⟨fun j => memOf (S.filter (fun x => ekey (DDom Dset) x ≤ bj j)) (sig Dset), ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [dom_memOf]
    exact Finset.filter_subset _ _
  · intro j
    rw [dom_memOf]
    exact hbj j
  · intro i j hij C hC
    have hZ : S.filter (fun x => ekey (DDom Dset) x ≤ bj i) ⊆ S.filter (fun x => ekey (DDom Dset) x ≤ bj j) := by
      rcases thr_comp2 S (ekey (DDom Dset)) (bj i) (bj j) with h | h
      · exact h
      · have hc : (S.filter (fun x => ekey (DDom Dset) x ≤ bj i)).card ≤
            (S.filter (fun x => ekey (DDom Dset) x ≤ bj j)).card := by
          rw [hbj i, hbj j]
          have : i.val ≤ j.val := hij
          omega
        rw [Finset.eq_of_subset_of_card_le h hc]
    have hCi : C ∈ S.filter (fun x => ekey (DDom Dset) x ≤ bj i) := by
      by_contra hn
      exact hC (memOf_neg hn)
    show memOf _ (sig Dset) C = memOf _ (sig Dset) C
    rw [memOf_pos hCi, memOf_pos (hZ hCi)]
  · intro f hf
    have hfD : AST.dom f ∈ DDom Dset := Finset.mem_image_of_mem _ hf
    have hcardS : (AST.dom f).card ≤ S.card := Finset.card_le_card (hdom f hf)
    have hodd' := hodd f hf
    obtain ⟨j, hj⟩ : ∃ j : Fin ((S.card + 1) / 2), j.val = (AST.dom f).card / 2 := ⟨⟨_, by omega⟩, rfl⟩
    refine ⟨j, ?_⟩
    have hD : AST.dom f = S.filter (fun x => ekey (DDom Dset) x < t * (cD (DDom Dset) (AST.dom f) + 1)) := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro hx; exact ⟨hdom f hf hx, (mem_iff_ekey (DDom Dset) hnestD _ hfD x).1 hx⟩
      · intro hx; exact (mem_iff_ekey (DDom Dset) hnestD _ hfD x).2 hx.2
    have hZ : AST.dom f = S.filter (fun x => ekey (DDom Dset) x ≤ bj j) := by
      apply eq_of_comp_card
      · rw [hD]; exact thr_comp S _ _ _
      · rw [hbj j, hj]
        omega
    show memOf _ (sig Dset) = f
    funext x
    by_cases hx : x ∈ AST.dom f
    · rw [memOf_pos (by rw [← hZ]; exact hx)]
      exact (sig_spec Dset hag f hf x (mem_dom.1 hx)).symm
    · rw [memOf_neg (by rw [← hZ]; exact hx)]
      have : ¬ (f x ≠ none) := fun h => hx (mem_dom.2 h)
      push_neg at this
      exact this.symm

/-- Parity of a weight: the number of odd-length cycles. -/
theorem wt_mod2 (L : Fin t → ℕ) (A : Finset (Fin t)) :
    (∑ C ∈ A, L C) % 2 = (A.filter (fun C => L C % 2 = 1)).card % 2 := by
  rw [Finset.sum_nat_mod]
  have h : ∑ C ∈ A, L C % 2 = ∑ C ∈ A, (if L C % 2 = 1 then 1 else 0) :=
    Finset.sum_congr rfl (fun C _ => by split_ifs <;> omega)
  rw [h, Finset.sum_boole]
  simp

/-- PCi (cover): every face of `Alloc` lies in a full piece. -/
theorem pci : AST.PCCover := by
  intro n t L pos _hA s hs
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hs).2
  have agX : ∀ v ∈ s, ∀ u ∈ s, AST.Agree (AST.fX v) (AST.fX u) := by
    intro v hv u hu
    by_cases h : v = u
    · subst h; intro C _ _; rfl
    · exact (hcomp v hv u hu h).2.2.2.2.2.1
  have agY : ∀ v ∈ s, ∀ u ∈ s, AST.Agree (AST.fY v) (AST.fY u) := by
    intro v hv u hu
    by_cases h : v = u
    · subst h; intro C _ _; rfl
    · exact (hcomp v hv u hu h).2.2.2.2.2.2
  have nest : ∀ v ∈ s, ∀ u ∈ s, (AST.lo v = 0 ∧ AST.lo u = 0) ∨ (AST.hi v = n / 2 + 1 ∧ AST.hi u = n / 2 + 1) →
      AST.prim v ⊆ AST.prim u ∨ AST.prim u ⊆ AST.prim v := by
    intro v hv u hu hends
    by_cases h : v = u
    · subst h; left; exact Finset.Subset.refl _
    · have hc := hcomp v hv u hu h
      have hIv := (hval v hv).1
      have hIu := (hval u hu).1
      unfold AST.IsInterval at hIv hIu
      rcases hc.2.1 with hp | hp | hp
      · unfold AST.Perp at hp; omega
      · right; exact hc.2.2.2.2.1 hp
      · left; exact hc.2.2.2.1 hp
  -- the left family
  have oddL : ∀ v ∈ s, AST.lo v = 0 → (AST.setP L pos ∩ AST.prim v).card % 2 = 1 := by
    intro v hv h0
    obtain ⟨hI, hw, hl, -, -, -, -⟩ := hval v hv
    have hk := (hl h0).1
    have hfilt : (AST.prim v).filter (fun C => L C % 2 = 1) = AST.setP L pos ∩ AST.prim v := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_inter, AST.setP, Finset.mem_univ, true_and, AST.IsP]
      constructor
      · rintro ⟨hC, hodd⟩
        have h' := hk hC
        simp only [Finset.mem_union, AST.setP, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP,
          AST.IsE] at h'
        rcases h' with h' | h'
        · exact ⟨h', hC⟩
        · exact absurd h'.2 (by omega)
      · rintro ⟨h', hC⟩; exact ⟨hC, h'.2⟩
    have hpar := wt_mod2 L (AST.prim v)
    rw [hfilt] at hpar
    unfold AST.wt at hw
    rw [hw] at hpar
    have hcap : AST.cap (n / 2) (AST.lo v) (AST.hi v) = 2 * (AST.hi v - AST.lo v) - 1 := by
      unfold AST.cap; split_ifs with h <;> omega
    rw [hcap] at hpar
    unfold AST.IsInterval at hI
    omega
  have oddR : ∀ v ∈ s, AST.hi v = n / 2 + 1 → (AST.setM L pos ∩ AST.prim v).card % 2 = 1 := by
    intro v hv h0
    obtain ⟨hI, hw, -, hr, -, -, -⟩ := hval v hv
    have hk := (hr h0).1
    have hfilt : (AST.prim v).filter (fun C => L C % 2 = 1) = AST.setM L pos ∩ AST.prim v := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_inter, AST.setM, Finset.mem_univ, true_and, AST.IsM]
      constructor
      · rintro ⟨hC, hodd⟩
        have h' := hk hC
        simp only [Finset.mem_union, AST.setM, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM,
          AST.IsE] at h'
        rcases h' with h' | h'
        · exact ⟨h', hC⟩
        · exact absurd h'.2 (by omega)
      · rintro ⟨h', hC⟩; exact ⟨hC, h'.2⟩
    have hpar := wt_mod2 L (AST.prim v)
    rw [hfilt] at hpar
    unfold AST.wt at hw
    rw [hw] at hpar
    unfold AST.IsInterval at hI
    have hcap : AST.cap (n / 2) (AST.lo v) (AST.hi v) = 2 * (AST.hi v - AST.lo v) - 1 := by
      unfold AST.cap; split_ifs with h <;> omega
    rw [hcap] at hpar
    omega
  obtain ⟨cL, hcL⟩ := exists_chain (AST.setP L pos)
    ((s.filter (fun v => AST.lo v = 0)).image (fun v => AST.restr (AST.setP L pos) (AST.fX v)))
    (by
      intro f hf
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hf
      rw [dom_restr]; exact Finset.inter_subset_left)
    (by
      intro f hf
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hv, h0⟩ := Finset.mem_filter.1 hv
      rw [dom_restr, ((hval v hv).2.2.1 h0).2.1]
      exact oddL v hv h0)
    (by
      intro f hf g hg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
      exact agree_restr _ (agX v (Finset.mem_filter.1 hv).1 u (Finset.mem_filter.1 hu).1))
    (by
      intro f hf g hg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨hv, h0⟩ := Finset.mem_filter.1 hv
      obtain ⟨hu, h1⟩ := Finset.mem_filter.1 hu
      rw [dom_restr, dom_restr, ((hval v hv).2.2.1 h0).2.1, ((hval u hu).2.2.1 h1).2.1]
      rcases nest v hv u hu (Or.inl ⟨h0, h1⟩) with h | h
      · left; intro x hx; rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, h hx.2⟩
      · right; intro x hx; rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)
  obtain ⟨cR, hcR⟩ := exists_chain (AST.setM L pos)
    ((s.filter (fun v => AST.hi v = n / 2 + 1)).image (fun v => AST.restr (AST.setM L pos) (AST.fY v)))
    (by
      intro f hf
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hf
      rw [dom_restr]; exact Finset.inter_subset_left)
    (by
      intro f hf
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hv, h0⟩ := Finset.mem_filter.1 hv
      rw [dom_restr, ((hval v hv).2.2.2.1 h0).2.2]
      exact oddR v hv h0)
    (by
      intro f hf g hg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
      exact agree_restr _ (agY v (Finset.mem_filter.1 hv).1 u (Finset.mem_filter.1 hu).1))
    (by
      intro f hf g hg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨hv, h0⟩ := Finset.mem_filter.1 hv
      obtain ⟨hu, h1⟩ := Finset.mem_filter.1 hu
      rw [dom_restr, dom_restr, ((hval v hv).2.2.2.1 h0).2.2, ((hval u hu).2.2.2.1 h1).2.2]
      rcases nest v hv u hu (Or.inr ⟨h0, h1⟩) with h | h
      · left; intro x hx; rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, h hx.2⟩
      · right; intro x hx; rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)
  have hagX : ∀ f ∈ s.image AST.fX, ∀ g ∈ s.image AST.fX, AST.Agree f g := by
    intro f hf g hg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
    exact agX v hv u hu
  have hagY : ∀ f ∈ s.image AST.fY, ∀ g ∈ s.image AST.fY, AST.Agree f g := by
    intro f hf g hg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
    exact agY v hv u hu
  refine ⟨cL, cR, sig (s.image AST.fX), sig (s.image AST.fY), ?_⟩
  unfold AST.piece
  refine mem_filter' hs ?_
  intro v hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    exact hcL _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, h0⟩, rfl⟩)
  · intro h1
    exact hcR _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, h1⟩, rfl⟩)
  · intro C _ hC
    exact sig_spec _ hagX (AST.fX v) (Finset.mem_image_of_mem _ hv) C hC
  · intro C _ hC
    exact sig_spec _ hagY (AST.fY v) (Finset.mem_image_of_mem _ hv) C hC

end LQ92Aux

namespace LQ92Aux

open AST
open Classical

section Bound

variable {t m : ℕ}

theorem cap_le (a b : ℕ) : AST.cap m a b ≤ 2 * (b - a) := by
  unfold AST.cap; split_ifs <;> omega

theorem cap_ge (a b : ℕ) : 2 * (b - a) - 1 ≤ AST.cap m a b := by
  unfold AST.cap; split_ifs <;> omega

/-- The members of `K` strictly inside `v`. -/
noncomputable def insideSet (K : Finset (AV t m)) (v : AV t m) : Finset (AV t m) :=
  K.filter (fun u => u ≠ v ∧ AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u))

/-- The members of `K` inside no other member of `K`. -/
noncomputable def maxOf (K : Finset (AV t m)) : Finset (AV t m) :=
  K.filter (fun u => ∀ w ∈ K, w ≠ u → ¬ AST.Sub (AST.lo w) (AST.hi w) (AST.lo u) (AST.hi u))

/-- The residual of `v` in `K`: its primary set minus the primary sets of the members strictly inside it. -/
noncomputable def residV (K : Finset (AV t m)) (v : AV t m) : Finset (Fin t) :=
  AST.prim v \ (insideSet K v).biUnion AST.prim

theorem resid_sub (K : Finset (AV t m)) (v : AV t m) : residV K v ⊆ AST.prim v := Finset.sdiff_subset

/-- Cells: strictly separated proper sub-intervals of `[a, b]` leave a cell uncovered. -/
theorem sum_len_le (K : Finset (AV t m)) (a b : ℕ)
    (hsub : ∀ u ∈ K, a ≤ AST.lo u ∧ AST.hi u ≤ b) (hlt : ∀ u ∈ K, AST.lo u < AST.hi u)
    (hne : ∀ u ∈ K, (AST.lo u, AST.hi u) ≠ (a, b))
    (hperp : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → AST.Perp (AST.lo u) (AST.hi u) (AST.lo u') (AST.hi u'))
    (hK : K.Nonempty) : ∑ u ∈ K, (AST.hi u - AST.lo u) + 1 ≤ b - a := by
  have hdisj : (K : Set (AV t m)).PairwiseDisjoint (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    intro u hu u' hu' huu'
    have hp := hperp u (Finset.mem_coe.1 hu) u' (Finset.mem_coe.1 hu') huu'
    unfold AST.Perp at hp
    show Disjoint (Finset.Ico (AST.lo u) (AST.hi u)) (Finset.Ico (AST.lo u') (AST.hi u'))
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_Ico] at hx hx'
    omega
  have hcard : (K.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u))).card = ∑ u ∈ K, (AST.hi u - AST.lo u) := by
    rw [Finset.card_biUnion hdisj]
    simp
  obtain ⟨u0, hu0⟩ := hK
  obtain ⟨c, hc, hcn⟩ : ∃ c, c ∈ Finset.Ico a b ∧ c ∉ K.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    have h0 := hsub u0 hu0
    have h1 := hlt u0 hu0
    have h2 := hne u0 hu0
    by_cases hb : AST.hi u0 < b
    · refine ⟨AST.hi u0, by rw [Finset.mem_Ico]; omega, ?_⟩
      rw [Finset.mem_biUnion]
      rintro ⟨u, hu, hx⟩
      rw [Finset.mem_Ico] at hx
      by_cases huu : u0 = u
      · subst huu; omega
      · have hp := hperp u0 hu0 u hu huu; unfold AST.Perp at hp; omega
    · have hb' : AST.hi u0 = b := by omega
      have ha : a < AST.lo u0 := by
        by_contra hh
        have e : (AST.lo u0, AST.hi u0) = (a, b) := by rw [show AST.lo u0 = a by omega, hb']
        exact h2 e
      refine ⟨AST.lo u0 - 1, by rw [Finset.mem_Ico]; omega, ?_⟩
      rw [Finset.mem_biUnion]
      rintro ⟨u, hu, hx⟩
      rw [Finset.mem_Ico] at hx
      by_cases huu : u0 = u
      · subst huu; omega
      · have hp := hperp u0 hu0 u hu huu
        have h3 := hsub u hu
        have h4 := hlt u hu
        unfold AST.Perp at hp
        omega
  have hsubset : K.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u)) ⊆ (Finset.Ico a b).erase c := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨fun h => hcn (h ▸ hx), ?_⟩
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.1 hx
    have := hsub u hu
    rw [Finset.mem_Ico] at hxu ⊢
    omega
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hc, Nat.card_Ico, hcard] at hle
  have hcb := Finset.mem_Ico.1 hc
  omega

theorem exists_maxOf (s K : Finset (AV t m)) (hK : K ⊆ s) (hlt : ∀ u ∈ s, AST.lo u < AST.hi u)
    (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u) (u : AV t m) (hu : u ∈ K) :
    ∃ w ∈ maxOf K, AST.Sub (AST.lo w) (AST.hi w) (AST.lo u) (AST.hi u) := by
  have hne : (K.filter (fun w => AST.Sub (AST.lo w) (AST.hi w) (AST.lo u) (AST.hi u))).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨hu, by unfold AST.Sub; omega⟩⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image _ (fun w => AST.hi w - AST.lo w) hne
  obtain ⟨hwK, hwu⟩ := Finset.mem_filter.1 hw
  refine ⟨w, Finset.mem_filter.2 ⟨hwK, ?_⟩, hwu⟩
  intro w' hw' hne' hsub
  have hw'u : AST.Sub (AST.lo w') (AST.hi w') (AST.lo u) (AST.hi u) := by
    unfold AST.Sub at hsub hwu ⊢; omega
  have h1 := hmax w' (Finset.mem_filter.2 ⟨hw', hw'u⟩)
  have h2 := (hcomp w' (hK hw') w (hK hwK) hne').1
  have h3 := hlt w (hK hwK)
  unfold AST.Sub at hsub
  have e1 : AST.lo w' = AST.lo w := by omega
  have e2 : AST.hi w' = AST.hi w := by omega
  exact h2 (by rw [e1, e2])

theorem maxOf_perp (s K : Finset (AV t m)) (hK : K ⊆ s) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (u w : AV t m) (hu : u ∈ maxOf K) (hw : w ∈ maxOf K) (hne : u ≠ w) :
    AST.Perp (AST.lo u) (AST.hi u) (AST.lo w) (AST.hi w) := by
  obtain ⟨huK, hum⟩ := Finset.mem_filter.1 hu
  obtain ⟨hwK, hwm⟩ := Finset.mem_filter.1 hw
  rcases (hcomp u (hK huK) w (hK hwK) hne).2.1 with h | h | h
  · exact h
  · exact absurd h (hwm u huK hne)
  · exact absurd h (hum w hwK (Ne.symm hne))

theorem maxOf_disj (s K : Finset (AV t m)) (hK : K ⊆ s) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u) :
    ((maxOf K : Finset (AV t m)) : Set (AV t m)).PairwiseDisjoint AST.prim := by
  intro u hu w hw hne
  have hu' := Finset.mem_coe.1 hu
  have hw' := Finset.mem_coe.1 hw
  have hp := maxOf_perp s K hK hcomp u w hu' hw' hne
  exact (hcomp u (hK (Finset.mem_filter.1 hu').1) w (hK (Finset.mem_filter.1 hw').1) hne).2.2.1 hp

theorem resid_disj (s : Finset (AV t m)) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (v u : AV t m) (hv : v ∈ s) (hu : u ∈ s) (hne : v ≠ u) : Disjoint (residV s v) (residV s u) := by
  rcases (hcomp v hv u hu hne).2.1 with h | h | h
  · exact Finset.disjoint_of_subset_left (resid_sub _ _)
      (Finset.disjoint_of_subset_right (resid_sub _ _) ((hcomp v hv u hu hne).2.2.1 h))
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have hu' : u ∈ insideSet s v := Finset.mem_filter.2 ⟨hu, Ne.symm hne, h⟩
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2 ⟨u, hu', resid_sub _ _ hx'⟩)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have hv' : v ∈ insideSet s u := Finset.mem_filter.2 ⟨hv, hne, h⟩
    exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_biUnion.2 ⟨v, hv', resid_sub _ _ hx⟩)

theorem resid_nonempty {n : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (s : Finset (AV t (n / 2)))
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (v : AV t (n / 2)) (hv : v ∈ s) : (residV s v).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hR
  have hsubI : insideSet s v ⊆ s := Finset.filter_subset _ _
  have hlt : ∀ u ∈ s, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  have hcov : AST.prim v ⊆ (maxOf (insideSet s v)).biUnion AST.prim := by
    intro x hx
    by_contra hx'
    have hxr : x ∈ residV s v := by
      unfold residV
      rw [Finset.mem_sdiff]
      refine ⟨hx, ?_⟩
      intro hxin
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.1 hxin
      obtain ⟨w, hw, hwu⟩ := exists_maxOf s (insideSet s v) hsubI hlt hcomp u hu
      apply hx'
      refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
      have hwK := (Finset.mem_filter.1 hw).1
      by_cases hwu' : w = u
      · subst hwu'; exact hxu
      · exact (hcomp u (hsubI hu) w (hsubI hwK) (Ne.symm hwu')).2.2.2.1 hwu hxu
    rw [hR] at hxr
    simp at hxr
  have hw1 : AST.wt L (AST.prim v) ≤ ∑ u ∈ maxOf (insideSet s v), AST.wt L (AST.prim u) := by
    unfold AST.wt
    rw [← Finset.sum_biUnion (maxOf_disj s (insideSet s v) hsubI hcomp)]
    exact Finset.sum_le_sum_of_subset hcov
  have hw2 : ∑ u ∈ maxOf (insideSet s v), AST.wt L (AST.prim u) ≤
      ∑ u ∈ maxOf (insideSet s v), 2 * (AST.hi u - AST.lo u) := by
    apply Finset.sum_le_sum
    intro u hu
    have hu2 := hsubI (Finset.mem_filter.1 hu).1
    rw [(hval u hu2).2.1]
    exact cap_le _ _
  have hwv : 2 * (AST.hi v - AST.lo v) - 1 ≤ AST.wt L (AST.prim v) := by
    rw [(hval v hv).2.1]; exact cap_ge _ _
  have hltv := hlt v hv
  rcases (maxOf (insideSet s v)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty] at hw1
    omega
  · have hsl := sum_len_le (maxOf (insideSet s v)) (AST.lo v) (AST.hi v)
      (fun u hu => (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2.2)
      (fun u hu => hlt u (hsubI (Finset.mem_filter.1 hu).1))
      (fun u hu => (hcomp u (hsubI (Finset.mem_filter.1 hu).1) v hv (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2.1).1)
      (fun u hu w hw hne' => maxOf_perp s (insideSet s v) hsubI hcomp u w hu hw hne') hne
    rw [← Finset.mul_sum] at hw2
    omega

theorem oddP' {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v)
    (h0 : AST.lo v = 0) : (AST.setP L pos ∩ AST.prim v).card % 2 = 1 := by
  obtain ⟨hI, hw, hl, -, -, -, -⟩ := hv
  have hk := (hl h0).1
  have hfilt : (AST.prim v).filter (fun C => L C % 2 = 1) = AST.setP L pos ∩ AST.prim v := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_inter, AST.setP, Finset.mem_univ, true_and, AST.IsP]
    constructor
    · rintro ⟨hC, hodd⟩
      have h' := hk hC
      simp only [Finset.mem_union, AST.setP, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP,
        AST.IsE] at h'
      rcases h' with h' | h'
      · exact ⟨h', hC⟩
      · exact absurd h'.2 (by omega)
    · rintro ⟨h', hC⟩; exact ⟨hC, h'.2⟩
  have hpar := wt_mod2 L (AST.prim v)
  rw [hfilt] at hpar
  unfold AST.wt at hw
  rw [hw] at hpar
  have hcap : AST.cap (n / 2) (AST.lo v) (AST.hi v) = 2 * (AST.hi v - AST.lo v) - 1 := by
    unfold AST.cap; split_ifs with h <;> omega
  rw [hcap] at hpar
  unfold AST.IsInterval at hI
  omega

theorem oddM' {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v)
    (h0 : AST.hi v = n / 2 + 1) : (AST.setM L pos ∩ AST.prim v).card % 2 = 1 := by
  obtain ⟨hI, hw, -, hr, -, -, -⟩ := hv
  have hk := (hr h0).1
  have hfilt : (AST.prim v).filter (fun C => L C % 2 = 1) = AST.setM L pos ∩ AST.prim v := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_inter, AST.setM, Finset.mem_univ, true_and, AST.IsM]
    constructor
    · rintro ⟨hC, hodd⟩
      have h' := hk hC
      simp only [Finset.mem_union, AST.setM, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM,
        AST.IsE] at h'
      rcases h' with h' | h'
      · exact ⟨h', hC⟩
      · exact absurd h'.2 (by omega)
    · rintro ⟨h', hC⟩; exact ⟨hC, h'.2⟩
  have hpar := wt_mod2 L (AST.prim v)
  rw [hfilt] at hpar
  unfold AST.wt at hw
  rw [hw] at hpar
  unfold AST.IsInterval at hI
  have hcap : AST.cap (n / 2) (AST.lo v) (AST.hi v) = 2 * (AST.hi v - AST.lo v) - 1 := by
    unfold AST.cap; split_ifs with h <;> omega
  rw [hcap] at hpar
  omega

/-- The label of a vertex: an even cycle of its residual, else the size class of its odd part. -/
noncomputable def lab (L : Fin t → ℕ) (pos : Fin t → Bool) (s : Finset (AV t m)) (v : AV t m) : Fin t ⊕ ℕ ⊕ ℕ :=
  if h : ∃ C ∈ residV s v, C ∈ AST.setE L pos then Sum.inl (Classical.choose h)
  else if AST.lo v = 0 then Sum.inr (Sum.inl ((AST.setP L pos ∩ AST.prim v).card / 2))
  else Sum.inr (Sum.inr ((AST.setM L pos ∩ AST.prim v).card / 2))

theorem lab_inl {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t m)} {v : AV t m} {C : Fin t}
    (h : lab L pos s v = Sum.inl C) : C ∈ residV s v ∧ C ∈ AST.setE L pos := by
  unfold lab at h
  by_cases h1 : ∃ C ∈ residV s v, C ∈ AST.setE L pos
  · rw [dif_pos h1] at h
    obtain ⟨hm, hE⟩ := Classical.choose_spec h1
    cases h
    exact ⟨hm, hE⟩
  · rw [dif_neg h1] at h
    by_cases h2 : AST.lo v = 0
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h; cases h

theorem lab_inrl {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t m)} {v : AV t m} {i : ℕ}
    (h : lab L pos s v = Sum.inr (Sum.inl i)) :
    (¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) ∧ AST.lo v = 0 ∧ i = (AST.setP L pos ∩ AST.prim v).card / 2 := by
  unfold lab at h
  by_cases h1 : ∃ C ∈ residV s v, C ∈ AST.setE L pos
  · rw [dif_pos h1] at h; cases h
  · rw [dif_neg h1] at h
    by_cases h2 : AST.lo v = 0
    · rw [if_pos h2] at h; cases h; exact ⟨h1, h2, rfl⟩
    · rw [if_neg h2] at h; cases h

theorem lab_inrr {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t m)} {v : AV t m} {i : ℕ}
    (h : lab L pos s v = Sum.inr (Sum.inr i)) :
    (¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) ∧ AST.lo v ≠ 0 ∧ i = (AST.setM L pos ∩ AST.prim v).card / 2 := by
  unfold lab at h
  by_cases h1 : ∃ C ∈ residV s v, C ∈ AST.setE L pos
  · rw [dif_pos h1] at h; cases h
  · rw [dif_neg h1] at h
    by_cases h2 : AST.lo v = 0
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h; cases h; exact ⟨h1, h2, rfl⟩

theorem right_of_noE {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t (n / 2))}
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    {v : AV t (n / 2)} (hv : v ∈ s) (hE : ¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) (h0 : AST.lo v ≠ 0) :
    AST.hi v = n / 2 + 1 := by
  by_contra hh
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  have hblock : AST.IsBlock (n / 2) (AST.lo v) (AST.hi v) := by unfold AST.IsBlock; omega
  have hsubE := ((hval v hv).2.2.2.2.1 hblock).1
  obtain ⟨x, hx⟩ := resid_nonempty L pos s hval hcomp v hv
  exact hE ⟨x, hx, hsubE (resid_sub _ _ hx)⟩

theorem side_inj {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t (n / 2))}
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (X : Finset (Fin t)) {v u : AV t (n / 2)} (hv : v ∈ s) (hu : u ∈ s) (hne : v ≠ u)
    (hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨ AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v))
    (hxv : ∃ x ∈ residV s v, x ∈ X) (hxu : ∃ x ∈ residV s u, x ∈ X)
    (hcard : (X ∩ AST.prim v).card = (X ∩ AST.prim u).card) : False := by
  have hc := hcomp v hv u hu hne
  rcases hnest with h | h
  · have hsub : X ∩ AST.prim u ⊆ X ∩ AST.prim v := fun x hx => by
      rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, hc.2.2.2.2.1 h hx.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨x, hx, hxX⟩ := hxv
    have hm : x ∈ X ∩ AST.prim v := Finset.mem_inter.2 ⟨hxX, resid_sub _ _ hx⟩
    rw [← heq] at hm
    have hu' : u ∈ insideSet s v := Finset.mem_filter.2 ⟨hu, Ne.symm hne, h⟩
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2 ⟨u, hu', (Finset.mem_inter.1 hm).2⟩)
  · have hsub : X ∩ AST.prim v ⊆ X ∩ AST.prim u := fun x hx => by
      rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, hc.2.2.2.1 h hx.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨x, hx, hxX⟩ := hxu
    have hm : x ∈ X ∩ AST.prim u := Finset.mem_inter.2 ⟨hxX, resid_sub _ _ hx⟩
    rw [← heq] at hm
    have hv' : v ∈ insideSet s u := Finset.mem_filter.2 ⟨hv, hne, h⟩
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2 ⟨v, hv', (Finset.mem_inter.1 hm).2⟩)

theorem resid_odd {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t (n / 2))}
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    {v : AV t (n / 2)} (hv : v ∈ s) (hE : ¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) :
    (AST.lo v = 0 → ∃ x ∈ residV s v, x ∈ AST.setP L pos) ∧
    (AST.hi v = n / 2 + 1 → ∃ x ∈ residV s v, x ∈ AST.setM L pos) := by
  obtain ⟨x, hx⟩ := resid_nonempty L pos s hval hcomp v hv
  refine ⟨fun h0 => ⟨x, hx, ?_⟩, fun h0 => ⟨x, hx, ?_⟩⟩
  · rcases Finset.mem_union.1 (((hval v hv).2.2.1 h0).1 (resid_sub _ _ hx)) with h | h
    · exact h
    · exact absurd ⟨x, hx, h⟩ hE
  · rcases Finset.mem_union.1 (((hval v hv).2.2.2.1 h0).1 (resid_sub _ _ hx)) with h | h
    · exact h
    · exact absurd ⟨x, hx, h⟩ hE

/-- every face of `Alloc` has at most `R(T)` vertices. -/
theorem bound : AST.Bound23 := by
  intro n t L pos hA r hr
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hr).2
  have hlt : ∀ u ∈ r, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  let Λ : Finset (Fin t ⊕ ℕ ⊕ ℕ) := (AST.setE L pos).disjSum
    ((Finset.range (((AST.setP L pos).card + 1) / 2)).disjSum (Finset.range (((AST.setM L pos).card + 1) / 2)))
  have hΛ : Λ.card = (AST.setE L pos).card + (((AST.setP L pos).card + 1) / 2 + ((AST.setM L pos).card + 1) / 2) := by
    simp only [Λ, Finset.card_disjSum, Finset.card_range]
  have hmaps : ∀ v ∈ r, lab L pos r v ∈ Λ := by
    intro v hv
    cases hl : lab L pos r v with
    | inl C => exact Finset.inl_mem_disjSum.2 (lab_inl hl).2
    | inr y =>
      refine Finset.inr_mem_disjSum.2 ?_
      cases y with
      | inl i =>
        refine Finset.inl_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨-, h0, hi⟩ := lab_inrl hl
        have o := oddP' (hval v hv) h0
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setP L pos ∩ AST.prim v ⊆ AST.setP L pos)
        omega
      | inr i =>
        refine Finset.inr_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨hE, h0, hi⟩ := lab_inrr hl
        have o := oddM' (hval v hv) (right_of_noE hval hcomp hv hE h0)
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setM L pos ∩ AST.prim v ⊆ AST.setM L pos)
        omega
  have hinj : Set.InjOn (lab L pos r) (r : Set (AV t (n / 2))) := by
    intro v hv u hu h
    have hv' : v ∈ r := Finset.mem_coe.1 hv
    have hu' : u ∈ r := Finset.mem_coe.1 hu
    by_contra hne
    cases hl : lab L pos r v with
    | inl C =>
      rw [hl] at h
      exact Finset.disjoint_left.1 (resid_disj r hcomp v u hv' hu' hne) (lab_inl hl).1 (lab_inl h.symm).1
    | inr y =>
      rw [hl] at h
      cases y with
      | inl i =>
        obtain ⟨hEv, h0v, hiv⟩ := lab_inrl hl
        obtain ⟨hEu, h0u, hiu⟩ := lab_inrl h.symm
        have ov := oddP' (hval v hv') h0v
        have ou := oddP' (hval u hu') h0u
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact side_inj hval hcomp (AST.setP L pos) hv' hu' hne hnest ((resid_odd hval hcomp hv' hEv).1 h0v)
          ((resid_odd hval hcomp hu' hEu).1 h0u) (by omega)
      | inr i =>
        obtain ⟨hEv, h0v, hiv⟩ := lab_inrr hl
        obtain ⟨hEu, h0u, hiu⟩ := lab_inrr h.symm
        have hRv := right_of_noE hval hcomp hv' hEv h0v
        have hRu := right_of_noE hval hcomp hu' hEu h0u
        have ov := oddM' (hval v hv') hRv
        have ou := oddM' (hval u hu') hRu
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact side_inj hval hcomp (AST.setM L pos) hv' hu' hne hnest ((resid_odd hval hcomp hv' hEv).2 hRv)
          ((resid_odd hval hcomp hu' hEu).2 hRu) (by omega)
  have himg : r.image (lab L pos r) ⊆ Λ := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact hmaps v hv
  have hcimg : (r.image (lab L pos r)).card = r.card := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card himg
  rw [hcimg, hΛ] at hle
  unfold AST.facetCard AST.gam
  split_ifs with hN
  swap
  · omega
  -- the case `N = ∅`: one label is unused
  by_contra hcon
  have himgeq : r.image (lab L pos r) = Λ := Finset.eq_of_subset_of_card_le himg (by rw [hcimg, hΛ]; omega)
  obtain ⟨hVT, hk1, hq1⟩ := hA
  obtain ⟨hLpos, hn4, hneven, hwtn, hparity⟩ := hVT
  have hNc : (AST.setN L pos).card = 0 := by rw [hN]; rfl
  have hqodd : (AST.setM L pos).card % 2 = 1 := by omega
  have hpq : ((AST.setP L pos).card + (AST.setM L pos).card) % 2 = 0 := by
    have h1 := wt_mod2 L Finset.univ
    have h2 : (Finset.univ.filter (fun C => L C % 2 = 1)) = AST.setP L pos ∪ AST.setM L pos := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, AST.setP, AST.setM, AST.IsP, AST.IsM]
      cases hpc : pos C <;> simp
    have h3 : Disjoint (AST.setP L pos) (AST.setM L pos) := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      simp only [AST.setP, AST.setM, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsM] at h1 h2
      rw [h1.1] at h2
      exact absurd h2.1 (by decide)
    rw [h2, Finset.card_union_of_disjoint h3] at h1
    unfold AST.wt at hwtn
    rw [hwtn] at h1
    omega
  have hpodd : (AST.setP L pos).card % 2 = 1 := by omega
  -- a left vertex holding all of P, a right vertex holding all of M
  obtain ⟨vL, hvL, hlvL⟩ : ∃ v ∈ r, lab L pos r v = Sum.inr (Sum.inl (((AST.setP L pos).card + 1) / 2 - 1)) := by
    have hm : (Sum.inr (Sum.inl (((AST.setP L pos).card + 1) / 2 - 1)) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Λ := by
      refine Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 (Finset.mem_range.2 ?_))
      omega
    rw [← himgeq] at hm
    exact Finset.mem_image.1 hm
  obtain ⟨vR, hvR, hlvR⟩ : ∃ v ∈ r, lab L pos r v = Sum.inr (Sum.inr (((AST.setM L pos).card + 1) / 2 - 1)) := by
    have hm : (Sum.inr (Sum.inr (((AST.setM L pos).card + 1) / 2 - 1)) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Λ := by
      refine Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 ?_))
      omega
    rw [← himgeq] at hm
    exact Finset.mem_image.1 hm
  obtain ⟨-, h0L, hiL⟩ := lab_inrl hlvL
  obtain ⟨hER, h0R, hiR⟩ := lab_inrr hlvR
  have hRR := right_of_noE hval hcomp hvR hER h0R
  have hPL : AST.setP L pos ⊆ AST.prim vL := by
    have o := oddP' (hval vL hvL) h0L
    have hc := Finset.card_le_card (Finset.inter_subset_left : AST.setP L pos ∩ AST.prim vL ⊆ AST.setP L pos)
    have heq : AST.setP L pos ∩ AST.prim vL = AST.setP L pos :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_inter.1 hx).2
  have hMR : AST.setM L pos ⊆ AST.prim vR := by
    have o := oddM' (hval vR hvR) hRR
    have hc := Finset.card_le_card (Finset.inter_subset_left : AST.setM L pos ∩ AST.prim vR ⊆ AST.setM L pos)
    have heq : AST.setM L pos ∩ AST.prim vR = AST.setM L pos :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_inter.1 hx).2
  have hall : ∀ C : Fin t, ∃ v ∈ r, C ∈ AST.prim v := by
    intro C
    by_cases hCe : L C % 2 = 0
    · cases hpc : pos C
      · exfalso
        have hCN : C ∈ AST.setN L pos := by simp [AST.setN, AST.IsN, hpc, hCe]
        rw [hN] at hCN
        simp at hCN
      · have hCE : C ∈ AST.setE L pos := by simp [AST.setE, AST.IsE, hpc, hCe]
        have hm : (Sum.inl C : Fin t ⊕ ℕ ⊕ ℕ) ∈ Λ := Finset.inl_mem_disjSum.2 hCE
        rw [← himgeq] at hm
        obtain ⟨v, hv, hlv⟩ := Finset.mem_image.1 hm
        exact ⟨v, hv, resid_sub _ _ (lab_inl hlv).1⟩
    · have hCo : L C % 2 = 1 := by omega
      cases hpc : pos C
      · exact ⟨vR, hvR, hMR (by simp [AST.setM, AST.IsM, hpc, hCo])⟩
      · exact ⟨vL, hvL, hPL (by simp [AST.setP, AST.IsP, hpc, hCo])⟩
  -- the maximal vertices
  have hsubr : r ⊆ r := Finset.Subset.refl r
  obtain ⟨wL, hwL, hwLs⟩ := exists_maxOf r r hsubr hlt hcomp vL hvL
  obtain ⟨wR, hwR, hwRs⟩ := exists_maxOf r r hsubr hlt hcomp vR hvR
  have hwLr := (Finset.mem_filter.1 hwL).1
  have hwRr := (Finset.mem_filter.1 hwR).1
  have hloL : AST.lo wL = 0 := by unfold AST.Sub at hwLs; omega
  have hhiR : AST.hi wR = n / 2 + 1 := by
    have := (hval wR hwRr).1
    unfold AST.Sub at hwRs
    unfold AST.IsInterval at this
    omega
  have hLR : wL ≠ wR := by
    intro h
    rw [← h] at hhiR
    have := (hval wL hwLr).1
    unfold AST.IsInterval at this
    omega
  have hcov : (Finset.univ : Finset (Fin t)) ⊆ (maxOf r).biUnion AST.prim := by
    intro C _
    obtain ⟨v, hv, hCv⟩ := hall C
    obtain ⟨w, hw, hwv⟩ := exists_maxOf r r hsubr hlt hcomp v hv
    refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
    by_cases hwv' : w = v
    · subst hwv'; exact hCv
    · exact (hcomp v hv w (Finset.mem_filter.1 hw).1 (Ne.symm hwv')).2.2.2.1 hwv hCv
  have hW : AST.wt L Finset.univ ≤ ∑ u ∈ maxOf r, AST.wt L (AST.prim u) := by
    unfold AST.wt
    rw [← Finset.sum_biUnion (maxOf_disj r r hsubr hcomp)]
    exact Finset.sum_le_sum_of_subset hcov
  rw [hwtn] at hW
  have hwtL : AST.wt L (AST.prim wL) + 1 ≤ 2 * (AST.hi wL - AST.lo wL) := by
    rw [(hval wL hwLr).2.1]
    have := hlt wL hwLr
    unfold AST.cap; split_ifs with h <;> omega
  have hwtR : AST.wt L (AST.prim wR) + 1 ≤ 2 * (AST.hi wR - AST.lo wR) := by
    rw [(hval wR hwRr).2.1]
    have := hlt wR hwRr
    unfold AST.cap; split_ifs with h <;> omega
  have hwR' : wR ∈ (maxOf r).erase wL := Finset.mem_erase.2 ⟨Ne.symm hLR, hwR⟩
  have hsplitW := Finset.add_sum_erase (maxOf r) (fun u => AST.wt L (AST.prim u)) hwL
  have hsplitW2 := Finset.add_sum_erase ((maxOf r).erase wL) (fun u => AST.wt L (AST.prim u)) hwR'
  have hsplitL := Finset.add_sum_erase (maxOf r) (fun u => AST.hi u - AST.lo u) hwL
  have hsplitL2 := Finset.add_sum_erase ((maxOf r).erase wL) (fun u => AST.hi u - AST.lo u) hwR'
  have hrest : ∑ u ∈ ((maxOf r).erase wL).erase wR, AST.wt L (AST.prim u) ≤
      ∑ u ∈ ((maxOf r).erase wL).erase wR, 2 * (AST.hi u - AST.lo u) := by
    apply Finset.sum_le_sum
    intro u hu
    have hu' : u ∈ r := (Finset.mem_filter.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1
    rw [(hval u hu').2.1]
    exact cap_le _ _
  rw [← Finset.mul_sum] at hrest
  have hsl := sum_len_le (maxOf r) 0 (n / 2 + 1)
    (fun u hu => by
      have := (hval u (Finset.mem_filter.1 hu).1).1
      unfold AST.IsInterval at this
      omega)
    (fun u hu => hlt u (Finset.mem_filter.1 hu).1)
    (fun u hu h => by
      have := (hval u (Finset.mem_filter.1 hu).1).1
      unfold AST.IsInterval at this
      rw [Prod.mk.injEq] at h
      omega)
    (fun u hu w hw hne' => maxOf_perp r r hsubr hcomp u w hu hw hne') ⟨wL, hwL⟩
  omega

end Bound

end LQ92Aux

namespace LQ92Red

open AST

theorem of_mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {S : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst S) : a ∈ S := (Finset.mem_filter.1 h).1

/-- PieceCover is its two halves. -/
theorem pcred : AST.PCRED := fun h1 h2 n t L pos hA => ⟨h1 n t L pos hA, h2 n t L pos hA⟩

/-- (2.2) from cover and piece purity; (2.3) is the bound. -/
theorem purred : AST.PURRED := by
  intro hPC hB n t L pos hA
  refine ⟨?_, hB n t L pos hA⟩
  intro s hs
  obtain ⟨cL, cR, gX, gY, hp⟩ := (hPC n t L pos hA).1 s hs
  obtain ⟨r, hr, hsr, hcard⟩ := (hPC n t L pos hA).2 cL cR gX gY s hp
  exact ⟨r, of_mem_filter' hr, hsr, hcard⟩

theorem pcpc : AST.PCPC := fun h => pcred LQ92Aux.pci h

theorem purpc : AST.PURPC := fun h => purred (pcpc h) LQ92Aux.bound

end LQ92Red

namespace ASTAux

open AST
open Classical

section Key
variable {t m : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
  (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))

/-- The two rank tokens of a label (class, position); `(-2, 0)` for the unranked label `z`. -/
noncomputable def rankToks (U : Finset (Fin t)) : List ℤ :=
  match rankOf L pos cL cR BL BR BX BY star U with
  | some r => [(r.1 : ℤ), (r.2 : ℤ)]
  | none => [-2, 0]

/-- The number of nodes of the subtree at the vertex interval `J` of `F` (`J` and the vertex intervals strictly inside it). -/
noncomputable def subSize (F : Finset (AV t m)) (J : ℕ × ℕ) : ℕ := ((ivs F).filter (fun K => K = J ∨ Inside K J)).card

/-- The child of the node `I` of `F` in slot `j`, if any. -/
noncomputable def childAt (F : Finset (AV t m)) (I : ℕ × ℕ) (j : ℕ) : Option (ℕ × ℕ) :=
  if h : ∃ J, IsParent F I J ∧ slotOf F I J = j then some h.choose else none

/-- The size of the preferred subtree of `I` (0 if the preferred slot is empty). -/
noncomputable def prefSizeC (F : Finset (AV t m)) (I : ℕ × ℕ) : ℕ :=
  match childAt F I (pref F I) with
  | some J => subSize F J
  | none => 0

/-- The token of an empty slot (below every code). -/
def emptyTok : ℤ := -5

/-- The head of the code of a node: rank tokens of its label, then minus the size of its preferred subtree. -/
noncomputable def hdr (F : Finset (AV t m)) (I : ℕ × ℕ) : List ℤ :=
  rankToks L pos cL cR BL BR BX BY star (resid F I) ++ [-(prefSizeC F I : ℤ)]

/-- The code of the node `I` of `F` with depth fuel `k` (4.4, in preorder tokens). -/
noncomputable def codeAuxC (F : Finset (AV t m)) : ℕ → ℕ × ℕ → List ℤ
  | 0, _ => []
  | k + 1, I => hdr L pos cL cR BL BR BX BY star F I ++
      ((List.range (width F I + 1)).map (fun j => match childAt F I j with
        | some J => codeAuxC F k J
        | none => [emptyTok])).flatten

noncomputable def slotCode (F : Finset (AV t m)) (k : ℕ) (I : ℕ × ℕ) (j : ℕ) : List ℤ :=
  match childAt F I j with
  | some J => codeAuxC L pos cL cR BL BR BX BY star F k J
  | none => [emptyTok]

theorem codeAux_succ (F : Finset (AV t m)) (k : ℕ) (I : ℕ × ℕ) :
    codeAuxC L pos cL cR BL BR BX BY star F (k + 1) I = hdr L pos cL cR BL BR BX BY star F I ++
      ((List.range (width F I + 1)).map (slotCode L pos cL cR BL BR BX BY star F k I)).flatten := by
  rfl

/-- The KEY of a face (4.4): the code of the root. -/
noncomputable def key (F : Finset (AV t m)) : List ℤ := codeAuxC L pos cL cR BL BR BX BY star F (m + 3) (0, m + 1)

/-- `KeyLt F' F` says `F'` is earlier than `F`. -/
def KeyLt (F' F : Finset (AV t m)) : Prop :=
  List.Lex (· < ·) (key L pos cL cR BL BR BX BY star F') (key L pos cL cR BL BR BX BY star F)

end Key

theorem lex_trans : ∀ {a b c : List ℤ}, List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c := by
  intro a b c h1 h2
  induction h1 generalizing c with
  | nil => cases h2 <;> exact List.Lex.nil
  | cons h ih =>
    cases h2 with
    | cons h' => exact List.Lex.cons (ih h')
    | rel h' => exact List.Lex.rel h'
  | rel h =>
    cases h2 with
    | cons h' => exact List.Lex.rel h
    | rel h' => exact List.Lex.rel (lt_trans h h')

theorem lex_irrefl : ∀ a : List ℤ, ¬ List.Lex (· < ·) a a := by
  intro a
  induction a with
  | nil => intro h; cases h
  | cons x l ih =>
    intro h
    cases h with
    | cons h' => exact ih h'
    | rel h' => exact lt_irrefl x h'

section KeyWF
variable {t m : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
  (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))

theorem keyLt_trans {F1 F2 F3 : Finset (AV t m)} (h1 : KeyLt L pos cL cR BL BR BX BY star F1 F2)
    (h2 : KeyLt L pos cL cR BL BR BX BY star F2 F3) : KeyLt L pos cL cR BL BR BX BY star F1 F3 :=
  lex_trans h1 h2

theorem keyLt_irrefl (F : Finset (AV t m)) : ¬ KeyLt L pos cL cR BL BR BX BY star F F :=
  lex_irrefl _

theorem keyLt_wf : WellFounded (KeyLt (t := t) (m := m) L pos cL cR BL BR BX BY star) := by
  haveI : IsTrans (Finset (AV t m)) (KeyLt L pos cL cR BL BR BX BY star) :=
    ⟨fun _ _ _ h1 h2 => keyLt_trans L pos cL cR BL BR BX BY star h1 h2⟩
  haveI : Std.Irrefl (KeyLt (t := t) (m := m) L pos cL cR BL BR BX BY star) :=
    ⟨fun F h => keyLt_irrefl L pos cL cR BL BR BX BY star F h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem exists_keyLeast (P : Finset (AV t m) → Prop) (hP : ∃ F, P F) :
    ∃ M, P M ∧ ∀ M', P M' → ¬ KeyLt L pos cL cR BL BR BX BY star M' M := by
  obtain ⟨M, hM, hmin⟩ := (keyLt_wf L pos cL cR BL BR BX BY star).has_min {F | P F} hP
  exact ⟨M, hM, fun M' hM' => hmin M' hM'⟩

end KeyWF

/-- `c'` and `c` agree up to a position where `c'` has the smaller token. -/
def DiffLt (c' c : List ℤ) : Prop := ∃ pre b a s' s, c' = pre ++ b :: s' ∧ c = pre ++ a :: s ∧ b < a

theorem DiffLt.lex {c' c : List ℤ} (h : DiffLt c' c) : List.Lex (· < ·) c' c := by
  obtain ⟨pre, b, a, s', s, rfl, rfl, hba⟩ := h
  induction pre with
  | nil => exact List.Lex.rel hba
  | cons x p ih => exact List.Lex.cons ih

theorem DiffLt.append_right {c' c : List ℤ} (h : DiffLt c' c) (x y : List ℤ) : DiffLt (c' ++ x) (c ++ y) := by
  obtain ⟨pre, b, a, s', s, rfl, rfl, hba⟩ := h
  exact ⟨pre, b, a, s' ++ x, s ++ y, by simp, by simp, hba⟩

theorem DiffLt.append_left {c' c : List ℤ} (h : DiffLt c' c) (p : List ℤ) : DiffLt (p ++ c') (p ++ c) := by
  obtain ⟨pre, b, a, s', s, rfl, rfl, hba⟩ := h
  exact ⟨p ++ pre, b, a, s', s, by simp, by simp, hba⟩

/-- A decrease in one slot code (all earlier slot codes equal) is a decrease of the flattened slot list. -/
theorem flatten_dec {c' c : List ℤ} (h : DiffLt c' c) (pre post post' : List (List ℤ)) :
    DiffLt (pre ++ c' :: post').flatten (pre ++ c :: post).flatten := by
  simp only [List.flatten_append, List.flatten_cons]
  exact (h.append_right _ _).append_left _

section Dec
variable {t m : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
  (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))

/-- the new label `U'` ranks below the old label `U`, so the rank tokens decrease. -/
theorem lift_rank_dec {U U' : Finset (Fin t)} {a b : ℕ × ℕ} (ha : rankOf L pos cL cR BL BR BX BY star U = some a)
    (hb : rankOf L pos cL cR BL BR BX BY star U' = some b) (hlt : RankLt b a) :
    DiffLt (rankToks L pos cL cR BL BR BX BY star U') (rankToks L pos cL cR BL BR BX BY star U) := by
  unfold rankToks
  rw [ha, hb]
  rcases hlt with h | ⟨h1, h2⟩
  · exact ⟨[], (b.1 : ℤ), (a.1 : ℤ), [(b.2 : ℤ)], [(a.2 : ℤ)], rfl, rfl, by exact_mod_cast h⟩
  · refine ⟨[(a.1 : ℤ)], (b.2 : ℤ), (a.2 : ℤ), [], [], ?_, rfl, by exact_mod_cast h2⟩
    simp [h1]

/-- the head of the node at `u`'s position decreases (whatever the preferred-subtree sizes). -/
theorem lift_hdr_dec {F F' : Finset (AV t m)} {I I' : ℕ × ℕ} {a b : ℕ × ℕ}
    (ha : rankOf L pos cL cR BL BR BX BY star (resid F I) = some a)
    (hb : rankOf L pos cL cR BL BR BX BY star (resid F' I') = some b) (hlt : RankLt b a) :
    DiffLt (hdr L pos cL cR BL BR BX BY star F' I') (hdr L pos cL cR BL BR BX BY star F I) := by
  unfold hdr
  exact (lift_rank_dec L pos cL cR BL BR BX BY star ha hb hlt).append_right _ _

/-- the label is kept and the preferred subtree strictly grows, so the head decreases. -/
theorem pull_hdr_dec {F F' : Finset (AV t m)} {I I' : ℕ × ℕ} (hlab : resid F' I' = resid F I)
    (hsz : prefSizeC F I < prefSizeC F' I') :
    DiffLt (hdr L pos cL cR BL BR BX BY star F' I') (hdr L pos cL cR BL BR BX BY star F I) := by
  unfold hdr
  rw [hlab]
  refine ⟨rankToks L pos cL cR BL BR BX BY star (resid F I), -(prefSizeC F' I' : ℤ), -(prefSizeC F I : ℤ), [], [], rfl, rfl, ?_⟩
  have : (prefSizeC F I : ℤ) < (prefSizeC F' I' : ℤ) := by exact_mod_cast hsz
  omega

/-- A node whose head is lower has a lower code, whatever its children. -/
theorem node_dec_hdr {F F' : Finset (AV t m)} {I I' : ℕ × ℕ} (k : ℕ)
    (h : DiffLt (hdr L pos cL cR BL BR BX BY star F' I') (hdr L pos cL cR BL BR BX BY star F I)) :
    DiffLt (codeAuxC L pos cL cR BL BR BX BY star F' (k + 1) I') (codeAuxC L pos cL cR BL BR BX BY star F (k + 1) I) := by
  rw [codeAux_succ, codeAux_succ]
  exact h.append_right _ _

/-- An ancestor (5.4): same head, same slot codes before slot `j`, a lower code in slot `j`: a lower code. -/
theorem node_dec {F F' : Finset (AV t m)} {I I' : ℕ × ℕ} (k : ℕ)
    (hh : hdr L pos cL cR BL BR BX BY star F' I' = hdr L pos cL cR BL BR BX BY star F I)
    (pre post post' : List (List ℤ)) {c' c : List ℤ}
    (hF : (List.range (width F I + 1)).map (slotCode L pos cL cR BL BR BX BY star F k I) = pre ++ c :: post)
    (hF' : (List.range (width F' I' + 1)).map (slotCode L pos cL cR BL BR BX BY star F' k I') = pre ++ c' :: post')
    (h : DiffLt c' c) :
    DiffLt (codeAuxC L pos cL cR BL BR BX BY star F' (k + 1) I') (codeAuxC L pos cL cR BL BR BX BY star F (k + 1) I) := by
  rw [codeAux_succ, codeAux_succ, hh, hF, hF']
  exact (flatten_dec h pre post post').append_left _

/-- A lower root code is an earlier key. -/
theorem keyLt_of_diffLt {F F' : Finset (AV t m)}
    (h : DiffLt (key L pos cL cR BL BR BX BY star F') (key L pos cL cR BL BR BX BY star F)) :
    KeyLt L pos cL cR BL BR BX BY star F' F :=
  h.lex

end Dec

section Slots
variable {t m : ℕ}

/-- The vertex intervals of `F` are proper intervals, pairwise nested or disjoint. -/
def LamFam (F : Finset (AV t m)) : Prop :=
  (∀ K ∈ ivs F, K.1 < K.2) ∧ (∀ K ∈ ivs F, ∀ K' ∈ ivs F, K ≠ K' → Lam K.1 K.2 K'.1 K'.2)

theorem parent_disjoint {F : Finset (AV t m)} {I J1 J2 : ℕ × ℕ} (hF : LamFam F) (h1 : IsParent F I J1)
    (h2 : IsParent F I J2) (hne : J1 ≠ J2) : J1.2 < J2.1 ∨ J2.2 < J1.1 := by
  unfold IsParent at h1 h2
  obtain ⟨_, hJ1, hin1, hmax1⟩ := h1
  obtain ⟨_, hJ2, hin2, hmax2⟩ := h2
  have hl := hF.2 J1 hJ1 J2 hJ2 hne
  unfold Lam Perp AST.Sub at hl
  rcases hl with hp | hs | hs
  · exact hp
  · exact absurd hin1 (hmax2 J1 hJ1 (by unfold Inside; exact ⟨fun h => hne h.symm, hs.1, hs.2⟩))
  · exact absurd hin2 (hmax1 J2 hJ2 (by unfold Inside; exact ⟨hne, hs.1, hs.2⟩))

/-- Children of a node in left-to-right order have increasing slots (the cell right after the left child is an own cell). -/
theorem slot_lt_of_parent {F : Finset (AV t m)} {I J1 J2 : ℕ × ℕ} (hF : LamFam F) (h1 : IsParent F I J1)
    (h2 : IsParent F I J2) (hlt : J1.2 < J2.1) : slotOf F I J1 < slotOf F I J2 := by
  have h1' := h1
  have h2' := h2
  unfold IsParent at h1' h2'
  obtain ⟨_, hJ1, hin1, hmax1⟩ := h1'
  obtain ⟨_, hJ2, hin2, _⟩ := h2'
  have hin1' := hin1
  unfold Inside at hin1' hin2
  have hJ1lt := hF.1 J1 hJ1
  have hJ2lt := hF.1 J2 hJ2
  have hc : J1.2 ∈ ownCells F I := by
    unfold ownCells
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro K hK hKI hcov
    obtain ⟨hc1, hc2⟩ := hcov
    by_cases hKJ : K = J1
    · rw [hKJ] at hc2
      omega
    · have hl := hF.2 K hK J1 hJ1 hKJ
      unfold Lam Perp AST.Sub at hl
      rcases hl with hp | hs | hs
      · omega
      · exact hmax1 K hK (by unfold Inside; exact ⟨fun h => hKJ h.symm, hs.1, hs.2⟩) hKI
      · omega
  unfold slotOf
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨J1.2, Finset.mem_filter.2 ⟨hc, hlt⟩, fun h => ?_⟩
    have := (Finset.mem_filter.1 h).2
    omega
  · intro c hc'
    rw [Finset.mem_filter] at hc' ⊢
    exact ⟨hc'.1, by omega⟩

/-- A slot holds at most one child. -/
theorem parent_eq_of_slot {F : Finset (AV t m)} {I J1 J2 : ℕ × ℕ} (hF : LamFam F) (h1 : IsParent F I J1)
    (h2 : IsParent F I J2) (hs : slotOf F I J1 = slotOf F I J2) : J1 = J2 := by
  by_contra hne
  rcases parent_disjoint hF h1 h2 hne with h | h
  · exact absurd hs (ne_of_lt (slot_lt_of_parent hF h1 h2 h))
  · exact absurd hs.symm (ne_of_lt (slot_lt_of_parent hF h2 h1 h))

end Slots

section Normal
variable {t m : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
  (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))

/-- (P) of 5.5: in a completion normal at `Q`, an even group-tree child sits in its parent's preferred slot. -/
theorem normal_even_pref {Q F : Finset (AV t m)} (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {v : AV t m}
    (hv : v ∈ F) (hvQ : v ∉ Q) {I : ℕ × ℕ} (hP : IsParent F I (lo v, hi v))
    (he : ∃ C, C ∈ setE L pos ∧ resid F (lo v, hi v) = {C}) : slotOf F I (lo v, hi v) = pref F I := by
  by_contra hne
  exact (hN v hv hvQ I hP).2 ⟨he, hne⟩

/-- (H) of 5.5: no group-tree child ranks below its parent. -/
theorem normal_no_lift {Q F : Finset (AV t m)} (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {v : AV t m}
    (hv : v ∈ F) (hvQ : v ∉ Q) {I : ℕ × ℕ} (hP : IsParent F I (lo v, hi v)) {a b : ℕ × ℕ}
    (ha : rankOf L pos cL cR BL BR BX BY star (resid F I) = some a)
    (hb : rankOf L pos cL cR BL BR BX BY star (resid F (lo v, hi v)) = some b) : ¬ RankLt b a := by
  intro hlt
  exact (hN v hv hvQ I hP).1 ⟨a, b, ha, hb, hlt⟩

/-- At most one even group-tree child per node (6.1; 6.3 (i)). -/
theorem normal_even_child_unique {Q F : Finset (AV t m)} (hF : LamFam F)
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {v w : AV t m} (hv : v ∈ F) (hw : w ∈ F) (hvQ : v ∉ Q)
    (hwQ : w ∉ Q) {I : ℕ × ℕ} (hPv : IsParent F I (lo v, hi v)) (hPw : IsParent F I (lo w, hi w))
    (hev : ∃ C, C ∈ setE L pos ∧ resid F (lo v, hi v) = {C}) (hew : ∃ C, C ∈ setE L pos ∧ resid F (lo w, hi w) = {C}) :
    (lo v, hi v) = (lo w, hi w) :=
  parent_eq_of_slot hF hPv hPw (by
    rw [normal_even_pref L pos cL cR BL BR BX BY star hN hv hvQ hPv hev,
      normal_even_pref L pos cL cR BL BR BX BY star hN hw hwQ hPw hew])

end Normal

section Tree
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}

theorem lamFam_of_wtree {F : Finset (AV t (n / 2))} {lab : ℕ × ℕ → Finset (Fin t)}
    (hT : IsWTree n L pos cL cR (ivs F) lab) : LamFam F := by
  unfold IsWTree at hT
  exact ⟨fun K hK => (hT.1 K hK).1, hT.2.1⟩

theorem block_resid_even {F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ}
    (hI : I ∈ ivs F) (hb : IsBlock (n / 2) I.1 I.2) : ∃ C, C ∈ setE L pos ∧ resid F I = {C} := by
  unfold IsWTree at hT
  obtain ⟨_, _, hbij, _, hL1, _, hR1, _, _, _, _, _, hguard⟩ := hT
  unfold IsBlock at hb
  have hIm : I ∈ insert (0, n / 2 + 1) (ivs F) := Finset.mem_insert_of_mem hI
  have hlab : resid F I ∈ labels L pos cL cR := hbij.mapsTo (Finset.mem_coe.2 hIm)
  have hord : resid F I ∈ ordUnits L pos cL cR := by
    unfold labels at hlab
    split_ifs at hlab with hN
    · exact hlab
    · rcases Finset.mem_insert.1 hlab with hg | ho
      · exfalso
        have hr : resid F (0, n / 2 + 1) = guard L pos cL cR := hguard hN
        have hroot : (0, n / 2 + 1) ∈ insert (0, n / 2 + 1) (ivs F) := Finset.mem_insert_self _ _
        have := hbij.injOn (Finset.mem_coe.2 hIm) (Finset.mem_coe.2 hroot) (hg.trans hr.symm)
        rw [this] at hb
        simp at hb
      · exact ho
  unfold ordUnits at hord
  rcases Finset.mem_union.1 hord with h12 | h3
  · rcases Finset.mem_union.1 h12 with h1 | h2
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h1
      have := hL1 j I hIm hj.symm
      omega
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h2
      have := hR1 j I hIm hj.symm
      omega
  · obtain ⟨C, hC, hCe⟩ := Finset.mem_image.1 h3
    exact ⟨C, hC, hCe.symm⟩

end Tree

section BlockGroup
variable {n t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
  (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))

/-- in a completion normal at `Q`, a block node has at most one group-tree child. -/
theorem block_group_child_unique {Q F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F))
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {I : ℕ × ℕ} (hb : IsBlock (n / 2) I.1 I.2) {v w : AV t (n / 2)}
    (hv : v ∈ F) (hw : w ∈ F) (hvQ : v ∉ Q) (hwQ : w ∉ Q) (hPv : IsParent F I (lo v, hi v))
    (hPw : IsParent F I (lo w, hi w)) : (lo v, hi v) = (lo w, hi w) := by
  have hblk : ∀ {J : ℕ × ℕ}, IsParent F I J → IsBlock (n / 2) J.1 J.2 := by
    intro J hJ
    unfold IsParent Inside at hJ
    unfold IsBlock at hb ⊢
    omega
  have hmem : ∀ {J : ℕ × ℕ}, IsParent F I J → J ∈ ivs F := fun hJ => hJ.2.1
  exact normal_even_child_unique L pos cL cR BL BR BX BY star (lamFam_of_wtree hT) hN hv hw hvQ hwQ hPv hPw
    (block_resid_even hT (hmem hPv) (hblk hPv)) (block_resid_even hT (hmem hPw) (hblk hPw))

end BlockGroup

/-- The tree of a facet (ClaimC1 (i)). -/
theorem facet_wtree (hC1 : ClaimC1) {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} (hA : OpenA n L pos) {F : Finset (AV t (n / 2))}
    (hF : IsPieceFacet n L pos cL cR gX gY F) : IsWTree n L pos cL cR (ivs F) (resid F) :=
  (hC1 n t L pos cL cR gX gY hA).1 F hF

/-- a completion is fixed by its tree, the intervals and the residuals (ClaimC1 (ii)). -/
theorem u3_eq (hC1 : ClaimC1) {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} (hA : OpenA n L pos) {F F' : Finset (AV t (n / 2))}
    (hF : IsPieceFacet n L pos cL cR gX gY F) (hF' : IsPieceFacet n L pos cL cR gX gY F') (hiv : ivs F = ivs F')
    (hres : ∀ I ∈ insert (0, n / 2 + 1) (ivs F), resid F I = resid F' I) : F = F' :=
  (hC1 n t L pos cL cR gX gY hA).2.1 F F' hF hF' hiv hres

section Kinds
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}

theorem resid_kind {F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ}
    (hI : I ∈ ivs F) : (∃ C, C ∈ setE L pos ∧ resid F I = {C}) ∨ I.1 = 0 ∨ I.2 = n / 2 + 1 := by
  have hT' := hT
  unfold IsWTree at hT'
  obtain ⟨hiv, _, hbij, _, hL1, _, hR1, _, _, _, _, _, hguard⟩ := hT'
  have hIm : I ∈ insert (0, n / 2 + 1) (ivs F) := Finset.mem_insert_of_mem hI
  have hlab : resid F I ∈ labels L pos cL cR := hbij.mapsTo (Finset.mem_coe.2 hIm)
  have hII := hiv I hI
  unfold IsInterval at hII
  have hord : resid F I ∈ ordUnits L pos cL cR := by
    unfold labels at hlab
    split_ifs at hlab with hN
    · exact hlab
    · rcases Finset.mem_insert.1 hlab with hg | ho
      · exfalso
        have hr : resid F (0, n / 2 + 1) = guard L pos cL cR := hguard hN
        have hroot : (0, n / 2 + 1) ∈ insert (0, n / 2 + 1) (ivs F) := Finset.mem_insert_self _ _
        have := hbij.injOn (Finset.mem_coe.2 hIm) (Finset.mem_coe.2 hroot) (hg.trans hr.symm)
        rw [this] at hII
        simp at hII
      · exact ho
  unfold ordUnits at hord
  rcases Finset.mem_union.1 hord with h12 | h3
  · rcases Finset.mem_union.1 h12 with h1 | h2
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h1
      exact Or.inr (Or.inl (hL1 j I hIm hj.symm))
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h2
      exact Or.inr (Or.inr (hR1 j I hIm hj.symm))
  · obtain ⟨C, hC, hCe⟩ := Finset.mem_image.1 h3
    exact Or.inl ⟨C, hC, hCe.symm⟩

end Kinds

section Chain
variable {n t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
  (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))

/-- A left-spine child `J` (`J.1 = 0`) of a node `I`: `I` owns no first cell, its child is in slot 0, and `pref I = 0`. -/
theorem left_child_slot_pref {F : Finset (AV t (n / 2))} {I J : ℕ × ℕ} (hF : LamFam F) (hP : IsParent F I J)
    (hJ0 : J.1 = 0) (hI2 : I.2 ≠ n / 2 + 1) : slotOf F I J = 0 ∧ pref F I = 0 := by
  have hP' := hP
  unfold IsParent at hP'
  obtain ⟨_, hJ, hin, _⟩ := hP'
  have hJlt := hF.1 J hJ
  constructor
  · unfold slotOf
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _
    omega
  · have h0 : (0 : ℕ) ∉ ownCells F I := by
      intro h
      unfold ownCells at h
      rw [Finset.mem_filter] at h
      exact h.2 J hJ hin ⟨by omega, by omega⟩
    have hmem : (0 : ℕ) ∈ {j | j ≤ width F I ∧ ¬ Forbidden F I j} := by
      refine ⟨Nat.zero_le _, ?_⟩
      unfold Forbidden
      rintro (⟨_, h⟩ | ⟨hw, h⟩)
      · exact h0 h
      · have : ownCells F I = ∅ := by
          unfold width at hw
          exact Finset.card_eq_zero.1 hw.symm
        rw [this] at h
        simp at h
    unfold pref
    rw [if_neg (fun h => hI2 h.1)]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

/-- A right-spine child `J` (`J.2 = m + 1`) of a node `I` with `I.1 ≠ 0`: the child is in the last slot, which is `pref I`. -/
theorem right_child_slot_pref {F : Finset (AV t (n / 2))} {I J : ℕ × ℕ} (hF : LamFam F) (hP : IsParent F I J)
    (hJ2 : J.2 = n / 2 + 1) (hI1 : I.1 ≠ 0) (hIle : I.2 ≤ n / 2 + 1) :
    slotOf F I J = width F I ∧ pref F I = width F I := by
  have hP' := hP
  unfold IsParent at hP'
  obtain ⟨_, hJ, hin, _⟩ := hP'
  have hin' := hin
  unfold Inside at hin'
  have hJlt := hF.1 J hJ
  have hI2 : I.2 = n / 2 + 1 := by omega
  have hown : ∀ c ∈ ownCells F I, c < J.1 := by
    intro c hc
    unfold ownCells at hc
    rw [Finset.mem_filter, Finset.mem_Ico] at hc
    by_contra hge
    exact hc.2 J hJ hin ⟨by omega, by omega⟩
  constructor
  · unfold slotOf width
    congr 1
    exact Finset.filter_true_of_mem hown
  · have hm : n / 2 ∉ ownCells F I := by
      intro h
      unfold ownCells at h
      rw [Finset.mem_filter] at h
      exact h.2 J hJ hin ⟨by omega, by omega⟩
    have hmem : width F I ∈ {j | j ≤ width F I ∧ ¬ Forbidden F I j} := by
      refine ⟨le_refl _, ?_⟩
      unfold Forbidden
      rintro (⟨hw, h⟩ | ⟨_, h⟩)
      · have : ownCells F I = ∅ := by
          unfold width at hw
          exact Finset.card_eq_zero.1 hw
        rw [this] at h
        simp at h
      · exact hm h
    have hbdd : BddAbove {j | j ≤ width F I ∧ ¬ Forbidden F I j} := ⟨width F I, fun j hj => hj.1⟩
    unfold pref
    rw [if_pos ⟨hI2, hI1⟩]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ (fun j hj => hj.1)) (le_csSup hbdd hmem)

/-- in a completion normal at `Q`, every group-tree child of a vertex node sits in its parent's
preferred slot. -/
theorem nonroot_child_pref {Q F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F))
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {I : ℕ × ℕ} (hI : I ∈ ivs F) {v : AV t (n / 2)} (hv : v ∈ F)
    (hvQ : v ∉ Q) (hP : IsParent F I (lo v, hi v)) : slotOf F I (lo v, hi v) = pref F I := by
  have hF := lamFam_of_wtree hT
  have hT' := hT
  unfold IsWTree at hT'
  have hII := hT'.1 I hI
  unfold IsInterval at hII
  have hin := hP.2.2.1
  unfold Inside at hin
  rcases resid_kind hT hP.2.1 with he | h0 | h2
  · exact normal_even_pref L pos cL cR BL BR BX BY star hN hv hvQ hP he
  · have hI1 : I.1 = 0 := by simp only at h0 hin; omega
    have hI2 : I.2 ≠ n / 2 + 1 := fun h => hII.2.2 ⟨hI1, h⟩
    obtain ⟨h1, h2⟩ := left_child_slot_pref hF hP h0 hI2
    rw [h1, h2]
  · have hI2 : I.2 = n / 2 + 1 := by simp only at h2 hin; omega
    have hI1 : I.1 ≠ 0 := fun h => hII.2.2 ⟨h, hI2⟩
    obtain ⟨h1, h2'⟩ := right_child_slot_pref hF hP h2 hI1 hII.2.1
    rw [h1, h2']

/-- a non-root node of a completion normal at `Q` has at most one group-tree child (the group tree at a retained
vertex is a chain; with `normal_no_lift` the ranks along it do not decrease). -/
theorem nonroot_group_child_unique {Q F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F))
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {I : ℕ × ℕ} (hI : I ∈ ivs F) {v w : AV t (n / 2)} (hv : v ∈ F)
    (hw : w ∈ F) (hvQ : v ∉ Q) (hwQ : w ∉ Q) (hPv : IsParent F I (lo v, hi v)) (hPw : IsParent F I (lo w, hi w)) :
    (lo v, hi v) = (lo w, hi w) :=
  parent_eq_of_slot (lamFam_of_wtree hT) hPv hPw (by
    rw [nonroot_child_pref L pos cL cR BL BR BX BY star hT hN hI hv hvQ hPv,
      nonroot_child_pref L pos cL cR BL BR BX BY star hT hN hI hw hwQ hPw])

end Chain

section HB
variable {n t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
  (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Cstar : Fin t)
  (Aiv : ℕ × ℕ) (O : Finset (ℕ × ℕ × Finset (Fin t)))

def InsideMove (Q : Finset (AV t (n / 2))) : Prop :=
  ∀ M, InH n L pos cL cR gX gY Cstar Aiv O M → Q ⊆ M → ∀ v ∈ M, v ∉ Q → ∀ I, IsParent M I (lo v, hi v) →
    Inside (lo v, hi v) Aiv →
    (LiftApplies L pos cL cR BL BR BX BY (some Cstar) M I (lo v, hi v) ∨ PullApplies L pos M I (lo v, hi v)) →
    ∃ M', InH n L pos cL cR gX gY Cstar Aiv O M' ∧ Q ⊆ M' ∧ KeyLt L pos cL cR BL BR BX BY (some Cstar) M' M

def Exterior (Q : Finset (AV t (n / 2))) : Prop :=
  ∀ M, InH n L pos cL cR gX gY Cstar Aiv O M → Q ⊆ M → ∀ v ∈ M, v ∉ Q → ∀ I, IsParent M I (lo v, hi v) →
    ¬ Inside (lo v, hi v) Aiv →
    ¬ LiftApplies L pos cL cR BL BR BX BY (some Cstar) M I (lo v, hi v) ∧ ¬ PullApplies L pos M I (lo v, hi v)

/-- the key-least member of `H` containing `Q` is normal at `Q` (stated as: a member that is not normal has an earlier one). -/
theorem moveStep_of (Q : Finset (AV t (n / 2))) (hin : InsideMove L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q)
    (hex : Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q) (M : Finset (AV t (n / 2)))
    (hM : InH n L pos cL cR gX gY Cstar Aiv O M) (hQM : Q ⊆ M)
    (hnot : ¬ NormalAt L pos cL cR BL BR BX BY (some Cstar) Q M) :
    ∃ M', InH n L pos cL cR gX gY Cstar Aiv O M' ∧ Q ⊆ M' ∧ KeyLt L pos cL cR BL BR BX BY (some Cstar) M' M := by
  unfold NormalAt at hnot
  simp only [not_forall] at hnot
  obtain ⟨v, hv, hvQ, I, hP, hnn⟩ := hnot
  have hAB : LiftApplies L pos cL cR BL BR BX BY (some Cstar) M I (lo v, hi v) ∨ PullApplies L pos M I (lo v, hi v) := by
    by_contra hc
    exact hnn ⟨fun a => hc (Or.inl a), fun b => hc (Or.inr b)⟩
  by_cases hIn : Inside (lo v, hi v) Aiv
  · exact hin M hM hQM v hv hvQ I hP hIn hAB
  · exact absurd (hex M hM hQM v hv hvQ I hP hIn) hnn

/-- (H-b) from (U), `InsideMove` and `Exterior`. -/
theorem hb_of_moves (Q F F' : Finset (AV t (n / 2)))
    (hU : ∀ G G' : Finset (AV t (n / 2)), IsPieceFacet n L pos cL cR gX gY G → IsPieceFacet n L pos cL cR gX gY G' →
      Q ⊆ G → Q ⊆ G' → NormalAt L pos cL cR BL BR BX BY (some Cstar) Q G →
      NormalAt L pos cL cR BL BR BX BY (some Cstar) Q G' → G = G')
    (hin : InsideMove L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q)
    (hex : Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q)
    (hF : InH n L pos cL cR gX gY Cstar Aiv O F) (hQF : Q ⊆ F)
    (hF' : IsPieceFacet n L pos cL cR gX gY F') (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F') :
    InH n L pos cL cR gX gY Cstar Aiv O F' := by
  obtain ⟨M, ⟨hM, hQM⟩, hmin⟩ := exists_keyLeast L pos cL cR BL BR BX BY (some Cstar)
    (fun M => InH n L pos cL cR gX gY Cstar Aiv O M ∧ Q ⊆ M) ⟨F, hF, hQF⟩
  have hNM : NormalAt L pos cL cR BL BR BX BY (some Cstar) Q M := by
    by_contra hnot
    obtain ⟨M', hM', hQM', hlt⟩ := moveStep_of L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q hin hex M hM hQM hnot
    exact hmin M' ⟨hM', hQM'⟩ hlt
  have hMF' := hU M F' hM.1 hF' hQM hQF' hNM hN'
  rw [← hMF']
  exact hM

end HB

/-- two completions of a new face, both normal at it for the global rank, are equal. -/
def UGlobal : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Cstar : Fin t) (Aiv : ℕ × ℕ)
    (O : Finset (ℕ × ℕ × Finset (Fin t))),
    OpenA n L pos → IsMarks L pos BL BR BX BY → Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O →
    (∀ Q F F' : Finset (AV t (n / 2)), IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' →
      Q ⊆ F → Q ⊆ F' → IsNew n L pos cL cR BL BR BX BY Q →
      NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F → NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F' → F = F')

/-- The move inputs of (H-b) in every setting, for every new face of a member of `H`. -/
def MovesAll : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Cstar : Fin t) (Aiv : ℕ × ℕ)
    (O : Finset (ℕ × ℕ × Finset (Fin t))),
    OpenA n L pos → IsMarks L pos BL BR BX BY → Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O →
    ∀ Q F : Finset (AV t (n / 2)), InH n L pos cL cR gX gY Cstar Aiv O F → Q ⊆ F → IsNew n L pos cL cR BL BR BX BY Q →
      InsideMove L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q ∧ Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q

theorem c14r5a_of (hU : UGlobal) (hM : MovesAll) : C14R5A := by
  intro n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS
  refine ⟨hU n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS, ?_⟩
  intro Q F F' hF hQF hnew hF' hQF' hN'
  obtain ⟨hin, hex⟩ := hM n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q F hF hQF hnew
  exact hb_of_moves L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q F F'
    (fun G G' hG hG' hQG hQG' hNG hNG' =>
      hU n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q G G' hG hG' hQG hQG' hnew hNG hNG')
    hin hex hF hQF hF' hQF' hN'

section ExtBasic
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem mem_dom_iff {f : Fin t → Option Bool} {C : Fin t} : C ∈ dom f ↔ f C ≠ none := by
  unfold dom; simp

theorem facet_face {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : IsPieceFacet n L pos cL cR gX gY F) : IsAllocFace n L pos F := by
  have h1 := hF.1
  simp only [piece, Finset.mem_filter] at h1
  have h2 := h1.1
  simp only [alloc, Finset.mem_filter] at h2
  exact h2.2

theorem facet_cond {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : IsPieceFacet n L pos cL cR gX gY F) {v : AV t (n / 2)} (hv : v ∈ F) :
    IsLeft (lo v) → restr (setP L pos) (fX v) ∈ Set.range cL.mem := by
  have h1 := hF.1
  simp only [piece, Finset.mem_filter] at h1
  exact (h1.2 v hv).1

theorem eq_of_iv {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {v u : AV t (n / 2)} (hv : v ∈ F)
    (hu : u ∈ F) (h : (lo v, hi v) = (lo u, hi u)) : v = u := by
  by_contra hne
  exact (hF.2 v hv u hu hne).1 h

theorem fY_mem_prim {v : AV t (n / 2)} (hv : ValidVertex n L pos v) {C : Fin t} (h : fY v C ≠ none) :
    C ∈ prim v := by
  obtain ⟨hI, _, hl, hr, hb, _, _⟩ := hv
  have hC : C ∈ dom (fY v) := mem_dom_iff.2 h
  unfold IsInterval at hI
  by_cases h0 : lo v = 0
  · rw [(hl h0).2.2] at hC; simp at hC
  · by_cases h1 : hi v = n / 2 + 1
    · rw [(hr h1).2.2] at hC; exact hC
    · rw [(hb ⟨by omega, by omega⟩).2.2] at hC; exact hC

theorem fX_mem_prim {v : AV t (n / 2)} (hv : ValidVertex n L pos v) {C : Fin t} (h : fX v C ≠ none) :
    C ∈ prim v := by
  obtain ⟨hI, _, hl, hr, hb, _, _⟩ := hv
  have hC : C ∈ dom (fX v) := mem_dom_iff.2 h
  unfold IsInterval at hI
  by_cases h0 : lo v = 0
  · rw [(hl h0).2.1] at hC; exact hC
  · by_cases h1 : hi v = n / 2 + 1
    · rw [(hr h1).2.1] at hC; simp at hC
    · rw [(hb ⟨by omega, by omega⟩).2.1] at hC; exact hC

theorem prim_nonempty {v : AV t (n / 2)} (hv : ValidVertex n L pos v) : (prim v).Nonempty := by
  obtain ⟨hI, hw, _⟩ := hv
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rw [h] at hw
  unfold wt at hw
  unfold cap at hw
  unfold IsInterval at hI
  simp at hw
  split_ifs at hw <;> omega

theorem prim_sub_of_sub {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {u v : AV t (n / 2)} (hu : u ∈ F)
    (hv : v ∈ F) (hne : u ≠ v) (hs : AST.Sub (lo v) (hi v) (lo u) (hi u)) : prim u ⊆ prim v :=
  (hF.2 u hu v hv hne).2.2.2.1 hs

theorem perp_disj {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {u v : AV t (n / 2)} (hu : u ∈ F)
    (hv : v ∈ F) (hne : u ≠ v) (hp : Perp (lo u) (hi u) (lo v) (hi v)) : Disjoint (prim u) (prim v) :=
  (hF.2 u hu v hv hne).2.2.1 hp

theorem lam_of {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {u v : AV t (n / 2)} (hu : u ∈ F)
    (hv : v ∈ F) (hne : u ≠ v) : Lam (lo u) (hi u) (lo v) (hi v) :=
  (hF.2 u hu v hv hne).2.1

theorem resid_sub_prim {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {u : AV t (n / 2)} (hu : u ∈ F)
    (hr : (lo u, hi u) ≠ (0, n / 2 + 1)) : resid F (lo u, hi u) ⊆ prim u := by
  intro x hx
  unfold resid at hx
  rw [if_neg hr] at hx
  have hx1 := (Finset.mem_sdiff.1 hx).1
  obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 hx1
  have hw' := Finset.mem_filter.1 hw
  have := eq_of_iv hF hw'.1 hu hw'.2
  rw [this] at hxw
  exact hxw

theorem resid_not_inside {F : Finset (AV t (n / 2))} {I : ℕ × ℕ} {w : AV t (n / 2)} (hw : w ∈ F)
    (hin : Inside (lo w, hi w) I) {x : Fin t} (hx : x ∈ resid F I) : x ∉ prim w := by
  intro hxw
  unfold resid at hx
  have hx2 := (Finset.mem_sdiff.1 hx).2
  exact hx2 (Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨hw, hin⟩, hxw⟩)

theorem not_P_and_E {C : Fin t} (h1 : C ∈ setP L pos) (h2 : C ∈ setE L pos) : False := by
  unfold setP setE IsP IsE at *
  simp at h1 h2
  omega

theorem not_M_and_E {C : Fin t} (h1 : C ∈ setM L pos) (h2 : C ∈ setE L pos) : False := by
  unfold setM setE IsM IsE at *
  simp at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by simp)

theorem not_P_and_M {C : Fin t} (h1 : C ∈ setP L pos) (h2 : C ∈ setM L pos) : False := by
  unfold setP setM IsP IsM at *
  simp at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by simp)

end ExtBasic

section Units
variable {t : ℕ} {S : Finset (Fin t)}

theorem dom_mono (c : MaxChainOn S) {i j : Fin ((S.card + 1) / 2)} (h : i ≤ j) : dom (c.mem i) ⊆ dom (c.mem j) := by
  intro x hx
  rw [mem_dom_iff] at hx ⊢
  rw [c.mono i j h x hx]
  exact hx

theorem unitOf_sub_dom (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) : unitOf c j ⊆ dom (c.mem j) := by
  unfold unitOf
  split_ifs
  · exact le_refl _
  · exact Finset.sdiff_subset

theorem unitOf_sub (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) : unitOf c j ⊆ S :=
  (unitOf_sub_dom c j).trans (c.dom_sub j)

theorem unitOf_nonempty (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) : (unitOf c j).Nonempty := by
  unfold unitOf
  split_ifs with h
  · rw [← Finset.card_pos, c.card_dom]; omega
  · rw [← Finset.card_pos]
    have hsub : dom (c.mem ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) ⊆ dom (c.mem j) :=
      dom_mono c (by rw [Fin.le_def]; simp)
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, c.card_dom, c.card_dom]
    simp
    omega

theorem unitOf_disj (c : MaxChainOn S) {i j : Fin ((S.card + 1) / 2)} (hij : i < j) :
    Disjoint (unitOf c j) (dom (c.mem i)) := by
  unfold unitOf
  have hj : j.val ≠ 0 := by rw [Fin.lt_def] at hij; omega
  rw [if_neg hj]
  have hsub : dom (c.mem i) ⊆ dom (c.mem ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) :=
    dom_mono c (by rw [Fin.le_def]; simp; rw [Fin.lt_def] at hij; omega)
  exact Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint

theorem unitOf_inj (c : MaxChainOn S) : Function.Injective (unitOf c) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hd := unitOf_disj c hlt
    rw [← h] at hd
    have hs := unitOf_sub_dom c i
    obtain ⟨x, hx⟩ := unitOf_nonempty c i
    exact Finset.disjoint_left.1 hd hx (hs hx)
  · have hd := unitOf_disj c hlt
    rw [h] at hd
    have hs := unitOf_sub_dom c j
    obtain ⟨x, hx⟩ := unitOf_nonempty c j
    exact Finset.disjoint_left.1 hd hx (hs hx)

end Units

section Ranks
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}

theorem not_N_P {C : Fin t} (h1 : C ∈ setN L pos) (h2 : C ∈ setP L pos) : False := by
  unfold setN setP IsN IsP at *
  simp at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by simp)

theorem not_N_E {C : Fin t} (h1 : C ∈ setN L pos) (h2 : C ∈ setE L pos) : False := by
  unfold setN setE IsN IsE at *
  simp at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by simp)

theorem not_N_M {C : Fin t} (h1 : C ∈ setN L pos) (h2 : C ∈ setM L pos) : False := by
  unfold setN setM IsN IsM at *
  simp at h1 h2
  omega

theorem N_mem_guard {C : Fin t} (h : C ∈ setN L pos) : C ∈ AST.guard L pos cL cR := by
  unfold AST.guard
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hb
  obtain ⟨U, hU, hCU⟩ := Finset.mem_biUnion.1 hb
  simp only [id] at hCU
  unfold ordUnits at hU
  rcases Finset.mem_union.1 hU with h12 | h3
  · rcases Finset.mem_union.1 h12 with h1 | h2
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h1
      rw [← hk] at hCU
      exact not_N_P h (unitOf_sub cL k hCU)
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h2
      rw [← hk] at hCU
      exact not_N_M h (unitOf_sub cR k hCU)
  · obtain ⟨D, hD, hk⟩ := Finset.mem_image.1 h3
    rw [← hk] at hCU
    rw [Finset.mem_singleton] at hCU
    rw [hCU] at h
    exact not_N_E h hD

theorem label_of_sub_P {U : Finset (Fin t)} (hU : U ∈ labels L pos cL cR) (hP : U ⊆ setP L pos) :
    ∃ k, U = unitOf cL k := by
  have hord : U ∈ ordUnits L pos cL cR := by
    unfold labels at hU
    split_ifs at hU with hN
    · exact hU
    · rcases Finset.mem_insert.1 hU with hg | ho
      · exfalso
        obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hN
        have hCg := N_mem_guard (cL := cL) (cR := cR) hC
        rw [← hg] at hCg
        exact not_N_P hC (hP hCg)
      · exact ho
  unfold ordUnits at hord
  rcases Finset.mem_union.1 hord with h12 | h3
  · rcases Finset.mem_union.1 h12 with h1 | h2
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h1
      exact ⟨k, hk.symm⟩
    · exfalso
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h2
      obtain ⟨x, hx⟩ := unitOf_nonempty cR k
      have hxM := unitOf_sub cR k hx
      rw [hk] at hx
      exact not_P_and_M (hP hx) hxM
  · exfalso
    obtain ⟨D, hD, hk⟩ := Finset.mem_image.1 h3
    have hx : D ∈ U := by rw [← hk]; simp
    exact not_P_and_E (hP hx) hD

theorem label_of_sub_M {U : Finset (Fin t)} (hU : U ∈ labels L pos cL cR) (hM : U ⊆ setM L pos) :
    ∃ k, U = unitOf cR k := by
  have hord : U ∈ ordUnits L pos cL cR := by
    unfold labels at hU
    split_ifs at hU with hN
    · exact hU
    · rcases Finset.mem_insert.1 hU with hg | ho
      · exfalso
        obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hN
        have hCg := N_mem_guard (cL := cL) (cR := cR) hC
        rw [← hg] at hCg
        exact not_N_M hC (hM hCg)
      · exact ho
  unfold ordUnits at hord
  rcases Finset.mem_union.1 hord with h12 | h3
  · rcases Finset.mem_union.1 h12 with h1 | h2
    · exfalso
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h1
      obtain ⟨x, hx⟩ := unitOf_nonempty cL k
      have hxP := unitOf_sub cL k hx
      rw [hk] at hx
      exact not_P_and_M hxP (hM hx)
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h2
      exact ⟨k, hk.symm⟩
  · exfalso
    obtain ⟨D, hD, hk⟩ := Finset.mem_image.1 h3
    have hx : D ∈ U := by rw [← hk]; simp
    exact not_M_and_E (hM hx) hD

theorem unitL_not_even (j : Fin (((setP L pos).card + 1) / 2)) : ¬ ∃ C, C ∈ setE L pos ∧ unitOf cL j = {C} := by
  rintro ⟨C, hC, h⟩
  have : C ∈ unitOf cL j := by rw [h]; simp
  exact not_P_and_E (unitOf_sub cL j this) hC

theorem unitR_not_even (j : Fin (((setM L pos).card + 1) / 2)) : ¬ ∃ C, C ∈ setE L pos ∧ unitOf cR j = {C} := by
  rintro ⟨C, hC, h⟩
  have : C ∈ unitOf cR j := by rw [h]; simp
  exact not_M_and_E (unitOf_sub cR j this) hC

theorem unitR_not_left (j : Fin (((setM L pos).card + 1) / 2)) : ¬ ∃ k, unitOf cL k = unitOf cR j := by
  rintro ⟨k, h⟩
  obtain ⟨x, hx⟩ := unitOf_nonempty cR j
  have h1 := unitOf_sub cR j hx
  rw [← h] at hx
  exact not_P_and_M (unitOf_sub cL k hx) h1

theorem rank_unitL (j : Fin (((setP L pos).card + 1) / 2)) :
    rankOf L pos cL cR BL BR BX BY star (unitOf cL j) =
      some (if ∀ i, j.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3,
        ((setP L pos).card + 1) / 2 - j.val) := by
  unfold rankOf
  rw [dif_neg (unitL_not_even j)]
  have hex : ∃ k, unitOf cL k = unitOf cL j := ⟨j, rfl⟩
  rw [dif_pos hex]
  have hc : hex.choose = j := unitOf_inj cL hex.choose_spec
  rw [hc]

theorem rank_unitR (j : Fin (((setM L pos).card + 1) / 2)) :
    rankOf L pos cL cR BL BR BX BY star (unitOf cR j) =
      some (if ∀ i, j.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3,
        ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) := by
  unfold rankOf
  rw [dif_neg (unitR_not_even j), dif_neg (unitR_not_left j)]
  have hex : ∃ k, unitOf cR k = unitOf cR j := ⟨j, rfl⟩
  rw [dif_pos hex]
  have hc : hex.choose = j := unitOf_inj cR hex.choose_spec
  rw [hc]

theorem rank_cases {U : Finset (Fin t)} {a : ℕ × ℕ} (h : rankOf L pos cL cR BL BR BX BY star U = some a) :
    a.1 ≤ 2 ∨ (∃ k, U = unitOf cL k) ∨
    (∃ k : Fin (((setM L pos).card + 1) / 2), U = unitOf cR k ∧
      a.2 = ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - k.val) := by
  unfold rankOf at h
  by_cases h1 : ∃ C, C ∈ setE L pos ∧ U = {C}
  · rw [dif_pos h1] at h
    left
    simp only [Option.some.injEq] at h
    rw [← h]
    split_ifs <;> simp
  · rw [dif_neg h1] at h
    by_cases h2 : ∃ j, unitOf cL j = U
    · right; left
      exact ⟨h2.choose, h2.choose_spec.symm⟩
    · rw [dif_neg h2] at h
      by_cases h3 : ∃ j, unitOf cR j = U
      · rw [dif_pos h3] at h
        right; right
        refine ⟨h3.choose, h3.choose_spec.symm, ?_⟩
        simp only [Option.some.injEq] at h
        rw [← h]
      · rw [dif_neg h3] at h
        exact absurd h (by simp)

theorem rank_le3 {U : Finset (Fin t)} {a : ℕ × ℕ} (h : rankOf L pos cL cR BL BR BX BY star U = some a) : a.1 ≤ 3 := by
  unfold rankOf at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> rw [← h] <;> simp

theorem inside_antisymm {I J : ℕ × ℕ} (h1 : Inside I J) (h2 : Inside J I) : False := by
  unfold Inside at h1 h2
  exact h1.1 (Prod.ext (by omega) (by omega))

theorem inside_trans {I J K : ℕ × ℕ} (h1 : Inside I J) (h2 : Inside J K) : Inside I K := by
  unfold Inside at *
  refine ⟨?_, by omega, by omega⟩
  intro h
  rw [h] at h1
  exact inside_antisymm h1 h2

theorem idx_lt_L {F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I J : ℕ × ℕ}
    (hI : I ∈ insert (0, n / 2 + 1) (ivs F)) (hJ : J ∈ insert (0, n / 2 + 1) (ivs F)) (hin : Inside I J)
    {i j : Fin (((setP L pos).card + 1) / 2)} (hi : resid F I = unitOf cL i) (hj : resid F J = unitOf cL j) : i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · subst h
    have := hT.2.2.1.injOn (Finset.mem_coe.2 hI) (Finset.mem_coe.2 hJ) (hi.trans hj.symm)
    exact absurd this hin.1
  · exact absurd (hT.2.2.2.2.2.1 j i h J hJ I hI hj hi) (fun h' => inside_antisymm hin h')

theorem idx_lt_R {F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I J : ℕ × ℕ}
    (hI : I ∈ insert (0, n / 2 + 1) (ivs F)) (hJ : J ∈ insert (0, n / 2 + 1) (ivs F)) (hin : Inside I J)
    {i j : Fin (((setM L pos).card + 1) / 2)} (hi : resid F I = unitOf cR i) (hj : resid F J = unitOf cR j) : i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · subst h
    have := hT.2.2.1.injOn (Finset.mem_coe.2 hI) (Finset.mem_coe.2 hJ) (hi.trans hj.symm)
    exact absurd this hin.1
  · exact absurd (hT.2.2.2.2.2.2.2.1 j i h J hJ I hI hj hi) (fun h' => inside_antisymm hin h')

theorem noLift_LL {i j : Fin (((setP L pos).card + 1) / 2)} (hij : i < j) :
    ¬ RankLt (if ∀ k, i.val ≤ k → k < ((setP L pos).card + 1) / 2 → k ∈ BL then 1 else 3,
        ((setP L pos).card + 1) / 2 - i.val)
      (if ∀ k, j.val ≤ k → k < ((setP L pos).card + 1) / 2 → k ∈ BL then 1 else 3,
        ((setP L pos).card + 1) / 2 - j.val) := by
  have hlt : i.val < j.val := hij
  have hj := j.isLt
  unfold RankLt
  by_cases h1 : ∀ k, i.val ≤ k → k < ((setP L pos).card + 1) / 2 → k ∈ BL
  · have h2 : ∀ k, j.val ≤ k → k < ((setP L pos).card + 1) / 2 → k ∈ BL := fun k hk hk' => h1 k (by omega) hk'
    rw [if_pos h1, if_pos h2]; simp; omega
  · rw [if_neg h1]
    split_ifs <;> simp <;> omega

theorem noLift_RR {i j : Fin (((setM L pos).card + 1) / 2)} (hij : i < j) :
    ¬ RankLt (if ∀ k, i.val ≤ k → k < ((setM L pos).card + 1) / 2 → k ∈ BR then 1 else 3,
        ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - i.val)
      (if ∀ k, j.val ≤ k → k < ((setM L pos).card + 1) / 2 → k ∈ BR then 1 else 3,
        ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) := by
  have hlt : i.val < j.val := hij
  have hj := j.isLt
  unfold RankLt
  by_cases h1 : ∀ k, i.val ≤ k → k < ((setM L pos).card + 1) / 2 → k ∈ BR
  · have h2 : ∀ k, j.val ≤ k → k < ((setM L pos).card + 1) / 2 → k ∈ BR := fun k hk hk' => h1 k (by omega) hk'
    rw [if_pos h1, if_pos h2]; simp; omega
  · rw [if_neg h1]
    split_ifs <;> simp <;> omega

end Ranks

section ExtFace
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}

theorem iv_valid {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) {u : AV t (n / 2)} (hu : u ∈ M) :
    IsInterval (n / 2) (lo u) (hi u) := (hF.1 u hu).1

theorem iv_inside_root {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) {u : AV t (n / 2)} (hu : u ∈ M) :
    Inside (lo u, hi u) (0, n / 2 + 1) := by
  have h := iv_valid hF hu
  unfold IsInterval at h
  unfold Inside
  refine ⟨?_, Nat.zero_le _, h.2.1⟩
  intro he
  have h1 : lo u = 0 := congrArg Prod.fst he
  have h2 : hi u = n / 2 + 1 := congrArg Prod.snd he
  exact h.2.2 ⟨h1, h2⟩

theorem node_mem {M : Finset (AV t (n / 2))} {u : AV t (n / 2)} (hu : u ∈ M) :
    (lo u, hi u) ∈ insert (0, n / 2 + 1) (ivs M) :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun v => (lo v, hi v)) hu)

theorem root_mem {M : Finset (AV t (n / 2))} : ((0 : ℕ), n / 2 + 1) ∈ insert (0, n / 2 + 1) (ivs M) :=
  Finset.mem_insert_self _ _

theorem parent_cases {M : Finset (AV t (n / 2))} {I J : ℕ × ℕ} (hP : IsParent M I J) :
    I = (0, n / 2 + 1) ∨ ∃ u ∈ M, (lo u, hi u) = I := by
  have h := hP.1
  unfold nodes at h
  rcases Finset.mem_insert.1 h with h | h
  · left; exact h
  · right
    unfold ivs at h
    obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
    exact ⟨u, hu, e⟩

theorem inside_of_meet {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) {u w : AV t (n / 2)} (hu : u ∈ M)
    (hw : w ∈ M) {x y : Fin t} (hxu : x ∈ prim u) (hxw : x ∈ prim w) (hyu : y ∈ prim u) (hyw : y ∉ prim w) :
    Inside (lo w, hi w) (lo u, hi u) := by
  have hne : u ≠ w := by rintro rfl; exact hyw hyu
  rcases lam_of hF hu hw hne with hp | hs | hs
  · exact absurd (perp_disj hF hu hw hne hp) (Finset.not_disjoint_iff.2 ⟨x, hxu, hxw⟩)
  · exact ⟨fun h => hne (eq_of_iv hF hu hw h.symm), hs.1, hs.2⟩
  · exact absurd (prim_sub_of_sub hF hu hw hne hs hyu) hyw

theorem resid_label {M : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs M) (resid M)) {I : ℕ × ℕ}
    (hI : I ∈ insert (0, n / 2 + 1) (ivs M)) : resid M I ∈ labels L pos cL cR :=
  Finset.mem_coe.1 (hT.2.2.1.mapsTo (Finset.mem_coe.2 hI))

/-- A vertex on the left chain of `O` (its primary set is `dom f_i` plus cycles of `A`): its residual lies in `dom f_i`. -/
theorem resid_left_img {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) {a v : AV t (n / 2)} (ha : a ∈ M)
    (haE : prim a ⊆ setE L pos) (hv : v ∈ M) {i : Fin (((setP L pos).card + 1) / 2)}
    (hd : dom (cL.mem i) ⊆ prim v) (hr : prim v \ dom (cL.mem i) ⊆ prim a) :
    resid M (lo v, hi v) ⊆ dom (cL.mem i) := by
  intro x hx
  have hxv := resid_sub_prim hF hv (iv_inside_root hF hv).1 hx
  by_contra hxd
  have hxa : x ∈ prim a := hr (Finset.mem_sdiff.2 ⟨hxv, hxd⟩)
  obtain ⟨y, hy⟩ : (dom (cL.mem i)).Nonempty := by rw [← Finset.card_pos, cL.card_dom]; omega
  have hyP := cL.dom_sub i hy
  have hya : y ∉ prim a := fun h => not_P_and_E hyP (haE h)
  have hin := inside_of_meet hF hv ha hxv hxa (hd hy) hya
  exact resid_not_inside ha hin hx hxa

theorem resid_right_img {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) {a v : AV t (n / 2)} (ha : a ∈ M)
    (haE : prim a ⊆ setE L pos) (hv : v ∈ M) {i : Fin (((setM L pos).card + 1) / 2)}
    (hd : dom (cR.mem i) ⊆ prim v) (hr : prim v \ dom (cR.mem i) ⊆ prim a) :
    resid M (lo v, hi v) ⊆ dom (cR.mem i) := by
  intro x hx
  have hxv := resid_sub_prim hF hv (iv_inside_root hF hv).1 hx
  by_contra hxd
  have hxa : x ∈ prim a := hr (Finset.mem_sdiff.2 ⟨hxv, hxd⟩)
  obtain ⟨y, hy⟩ : (dom (cR.mem i)).Nonempty := by rw [← Finset.card_pos, cR.card_dom]; omega
  have hyM := cR.dom_sub i hy
  have hya : y ∉ prim a := fun h => not_M_and_E hyM (haE h)
  have hin := inside_of_meet hF hv ha hxv hxa (hd hy) hya
  exact resid_not_inside ha hin hx hxa

theorem left_unit_of_img {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M)
    (hT : IsWTree n L pos cL cR (ivs M) (resid M)) {a v : AV t (n / 2)} (ha : a ∈ M)
    (haE : prim a ⊆ setE L pos) (hv : v ∈ M) {i : Fin (((setP L pos).card + 1) / 2)}
    (hd : dom (cL.mem i) ⊆ prim v) (hr : prim v \ dom (cL.mem i) ⊆ prim a) :
    ∃ k, resid M (lo v, hi v) = unitOf cL k ∧ k ≤ i := by
  have hres := resid_left_img hF ha haE hv hd hr
  obtain ⟨k, hk⟩ := label_of_sub_P (resid_label hT (node_mem hv)) (hres.trans (cL.dom_sub i))
  refine ⟨k, hk, ?_⟩
  by_contra h
  push Not at h
  have hdis := unitOf_disj cL h
  obtain ⟨x, hx⟩ := unitOf_nonempty cL k
  have hx2 : x ∈ dom (cL.mem i) := hres (hk ▸ hx)
  exact Finset.disjoint_left.1 hdis hx hx2

theorem right_unit_of_img {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M)
    (hT : IsWTree n L pos cL cR (ivs M) (resid M)) {a v : AV t (n / 2)} (ha : a ∈ M)
    (haE : prim a ⊆ setE L pos) (hv : v ∈ M) {i : Fin (((setM L pos).card + 1) / 2)}
    (hd : dom (cR.mem i) ⊆ prim v) (hr : prim v \ dom (cR.mem i) ⊆ prim a) :
    ∃ k, resid M (lo v, hi v) = unitOf cR k ∧ k ≤ i := by
  have hres := resid_right_img hF ha haE hv hd hr
  obtain ⟨k, hk⟩ := label_of_sub_M (resid_label hT (node_mem hv)) (hres.trans (cR.dom_sub i))
  refine ⟨k, hk, ?_⟩
  by_contra h
  push Not at h
  have hdis := unitOf_disj cR h
  obtain ⟨x, hx⟩ := unitOf_nonempty cR k
  have hx2 : x ∈ dom (cR.mem i) := hres (hk ▸ hx)
  exact Finset.disjoint_left.1 hdis hx hx2

theorem unitL_mem_labels (k : Fin (((setP L pos).card + 1) / 2)) : unitOf cL k ∈ labels L pos cL cR := by
  have h : unitOf cL k ∈ ordUnits L pos cL cR := by
    unfold ordUnits
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  unfold labels
  split_ifs
  · exact h
  · exact Finset.mem_insert_of_mem h

theorem unitR_mem_labels (k : Fin (((setM L pos).card + 1) / 2)) : unitOf cR k ∈ labels L pos cL cR := by
  have h : unitOf cR k ∈ ordUnits L pos cL cR := by
    unfold ordUnits
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  unfold labels
  split_ifs
  · exact h
  · exact Finset.mem_insert_of_mem h

theorem top_idx_L {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M)
    (hT : IsWTree n L pos cL cR (ivs M) (resid M)) {v : AV t (n / 2)} (hv : v ∈ M)
    (hP : IsParent M (0, n / 2 + 1) (lo v, hi v)) {k : Fin (((setP L pos).card + 1) / 2)}
    (hk : resid M (lo v, hi v) = unitOf cL k) (hR : ¬ ∃ k', resid M (0, n / 2 + 1) = unitOf cL k') :
    k.val + 1 = ((setP L pos).card + 1) / 2 := by
  by_contra hne
  have hkl := k.isLt
  let k2 : Fin (((setP L pos).card + 1) / 2) := ⟨((setP L pos).card + 1) / 2 - 1, by omega⟩
  have hlt : k < k2 := by rw [Fin.lt_def]; simp [k2]; omega
  obtain ⟨J, hJ, hJr⟩ := hT.2.2.1.surjOn (Finset.mem_coe.2 (unitL_mem_labels (cR := cR) k2))
  have hJ' : J ∈ insert (0, n / 2 + 1) (ivs M) := Finset.mem_coe.1 hJ
  have hJroot : J ≠ (0, n / 2 + 1) := by
    rintro rfl
    exact hR ⟨k2, hJr⟩
  have hin : Inside (lo v, hi v) J := hT.2.2.2.2.2.1 k k2 hlt _ (node_mem hv) J hJ' hk hJr
  have hJiv : J ∈ ivs M := by
    rcases Finset.mem_insert.1 hJ' with h | h
    · exact absurd h hJroot
    · exact h
  obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hJiv
  have hJin : Inside J (0, n / 2 + 1) := by rw [← hue]; exact iv_inside_root hF hu
  exact hP.2.2.2 J hJiv hin hJin

theorem top_idx_R {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M)
    (hT : IsWTree n L pos cL cR (ivs M) (resid M)) {v : AV t (n / 2)} (hv : v ∈ M)
    (hP : IsParent M (0, n / 2 + 1) (lo v, hi v)) {k : Fin (((setM L pos).card + 1) / 2)}
    (hk : resid M (lo v, hi v) = unitOf cR k) (hR : ¬ ∃ k', resid M (0, n / 2 + 1) = unitOf cR k') :
    k.val + 1 = ((setM L pos).card + 1) / 2 := by
  by_contra hne
  have hkl := k.isLt
  let k2 : Fin (((setM L pos).card + 1) / 2) := ⟨((setM L pos).card + 1) / 2 - 1, by omega⟩
  have hlt : k < k2 := by rw [Fin.lt_def]; simp [k2]; omega
  obtain ⟨J, hJ, hJr⟩ := hT.2.2.1.surjOn (Finset.mem_coe.2 (unitR_mem_labels (cL := cL) k2))
  have hJ' : J ∈ insert (0, n / 2 + 1) (ivs M) := Finset.mem_coe.1 hJ
  have hJroot : J ≠ (0, n / 2 + 1) := by
    rintro rfl
    exact hR ⟨k2, hJr⟩
  have hin : Inside (lo v, hi v) J := hT.2.2.2.2.2.2.2.1 k k2 hlt _ (node_mem hv) J hJ' hk hJr
  have hJiv : J ∈ ivs M := by
    rcases Finset.mem_insert.1 hJ' with h | h
    · exact absurd h hJroot
    · exact h
  obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hJiv
  have hJin : Inside J (0, n / 2 + 1) := by rw [← hue]; exact iv_inside_root hF hu
  exact hP.2.2.2 J hJiv hin hJin

theorem dom_restr_sub {S : Finset (Fin t)} {f : Fin t → Option Bool} {x : Fin t} (h : restr S f x ≠ none) :
    x ∈ S ∧ f x ≠ none := by
  unfold restr at h
  by_cases hx : x ∈ S
  · rw [if_pos hx] at h; exact ⟨hx, h⟩
  · rw [if_neg hx] at h; exact absurd rfl h

end ExtFace

section ExtGen
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem img_parts {M : Finset (AV t (n / 2))} {v : AV t (n / 2)} {s : ℕ × ℕ × Finset (Fin t)}
    (h : (lo v, hi v, prim v) = s) : lo v = s.1 ∧ hi v = s.2.1 ∧ prim v = s.2.2 := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- The recorder of the top left mark: if `f_l` is marked, the vertex of `λ_l` on the left chain of `O` lies in `Q`. -/
theorem recorder_L {M Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) (hQM : Q ⊆ M)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) {Aiv : ℕ × ℕ} {a : AV t (n / 2)} (ha : a ∈ M)
    (haE : prim a ⊆ setE L pos) (haiv : (lo a, hi a) = Aiv) {l' r' : ℕ}
    (gL : Fin (((setP L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (gR : Fin (((setM L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (hgL : ∀ i, (gL i).1 = 0 ∧ dom (cL.mem i) ⊆ (gL i).2.2 ∧ (gL i).2.2 \ dom (cL.mem i) ⊆ prim a)
    (hgR : ∀ i, (gR i).2.1 = n / 2 + 1 ∧ dom (cR.mem i) ⊆ (gR i).2.2 ∧ (gR i).2.2 \ dom (cR.mem i) ⊆ prim a)
    (hcl : ∀ u ∈ M, ¬ Inside (lo u, hi u) Aiv → (lo u, hi u) = Aiv ∨
      (∃ i : Fin (((setP L pos).card + 1) / 2), i.val < l' ∧ (lo u, hi u, prim u) = gL i) ∨
      (∃ i : Fin (((setM L pos).card + 1) / 2), i.val < r' ∧ (lo u, hi u, prim u) = gR i))
    {v : AV t (n / 2)} (hv : v ∈ M) {i : Fin (((setP L pos).card + 1) / 2)} (hvi : (lo v, hi v, prim v) = gL i)
    {k : Fin (((setP L pos).card + 1) / 2)} (hk : resid M (lo v, hi v) = unitOf cL k)
    (hk1 : k.val + 1 = ((setP L pos).card + 1) / 2) (hB : ((setP L pos).card + 1) / 2 - 1 ∈ BL) : v ∈ Q := by
  obtain ⟨hj, q, hq, hql, hqr⟩ := hnew.1 _ hB
  have hqM := hQM hq
  have hsub : ∀ x ∈ dom (cL.mem ⟨((setP L pos).card + 1) / 2 - 1, hj⟩), x ∈ prim q ∧ x ∈ setP L pos := by
    intro x hx
    rw [mem_dom_iff, ← hqr] at hx
    obtain ⟨hxP, hxf⟩ := dom_restr_sub hx
    exact ⟨fX_mem_prim (hF.1 q hqM) hxf, hxP⟩
  obtain ⟨y, hy⟩ : (dom (cL.mem ⟨((setP L pos).card + 1) / 2 - 1, hj⟩)).Nonempty := by
    rw [← Finset.card_pos, cL.card_dom]; omega
  have hyq := hsub y hy
  have hnotin : ¬ Inside (lo q, hi q) Aiv := by
    intro hin
    rw [← haiv] at hin
    have hqa : q ≠ a := fun h => hin.1 (by rw [h])
    have hpa := prim_sub_of_sub hF hqM ha hqa ⟨hin.2.1, hin.2.2⟩
    exact not_P_and_E hyq.2 (haE (hpa hyq.1))
  rcases hcl q hqM hnotin with hA | ⟨i', _, hqi'⟩ | ⟨i', _, hqi'⟩
  · have hqa := eq_of_iv hF hqM ha (hA.trans haiv.symm)
    rw [hqa] at hyq
    exact absurd (haE hyq.1) (fun h => not_P_and_E hyq.2 h)
  · obtain ⟨_, _, hpq⟩ := img_parts (M := M) hqi'
    obtain ⟨_, hd', hr'⟩ := hgL i'
    have hle : ((setP L pos).card + 1) / 2 - 1 ≤ i'.val := by
      have hs : dom (cL.mem ⟨((setP L pos).card + 1) / 2 - 1, hj⟩) ⊆ dom (cL.mem i') := by
        intro x hx
        obtain ⟨hxq, hxP⟩ := hsub x hx
        by_contra hxd
        rw [hpq] at hxq
        exact not_P_and_E hxP (haE (hr' (Finset.mem_sdiff.2 ⟨hxq, hxd⟩)))
      have := Finset.card_le_card hs
      rw [cL.card_dom, cL.card_dom] at this
      simp at this
      omega
    obtain ⟨_, hdv, hrv⟩ := hgL i
    obtain ⟨_, _, hpv⟩ := img_parts (M := M) hvi
    have hres := resid_left_img hF ha haE hv (hpv ▸ hdv) (hpv ▸ hrv)
    have hik : k.val ≤ i.val := by
      by_contra hlt
      push Not at hlt
      have hdis := unitOf_disj cL (show i < k from hlt)
      obtain ⟨x, hx⟩ := unitOf_nonempty cL k
      have hx2 : x ∈ dom (cL.mem i) := hres (hk ▸ hx)
      exact Finset.disjoint_left.1 hdis hx hx2
    have hii : i = i' := by
      apply Fin.ext
      have := i.isLt
      have := i'.isLt
      omega
    rw [← hii] at hqi'
    have hiv : (lo v, hi v) = (lo q, hi q) := by
      have h3 := hvi.trans hqi'.symm
      rw [Prod.mk.injEq] at h3
      rw [h3.1, (Prod.mk.inj h3.2).1]
    rw [eq_of_iv hF hv hqM hiv]
    exact hq
  · obtain ⟨_, hhq, _⟩ := img_parts (M := M) hqi'
    rw [(hgR i').1] at hhq
    have hl : lo q = 0 := hql
    exact ((iv_inside_root hF hqM).1 (by rw [hl, hhq])).elim

theorem recorder_R {M Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) (hQM : Q ⊆ M)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) {Aiv : ℕ × ℕ} {a : AV t (n / 2)} (ha : a ∈ M)
    (haE : prim a ⊆ setE L pos) (haiv : (lo a, hi a) = Aiv) {l' r' : ℕ}
    (gL : Fin (((setP L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (gR : Fin (((setM L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (hgL : ∀ i, (gL i).1 = 0 ∧ dom (cL.mem i) ⊆ (gL i).2.2 ∧ (gL i).2.2 \ dom (cL.mem i) ⊆ prim a)
    (hgR : ∀ i, (gR i).2.1 = n / 2 + 1 ∧ dom (cR.mem i) ⊆ (gR i).2.2 ∧ (gR i).2.2 \ dom (cR.mem i) ⊆ prim a)
    (hcl : ∀ u ∈ M, ¬ Inside (lo u, hi u) Aiv → (lo u, hi u) = Aiv ∨
      (∃ i : Fin (((setP L pos).card + 1) / 2), i.val < l' ∧ (lo u, hi u, prim u) = gL i) ∨
      (∃ i : Fin (((setM L pos).card + 1) / 2), i.val < r' ∧ (lo u, hi u, prim u) = gR i))
    {v : AV t (n / 2)} (hv : v ∈ M) {i : Fin (((setM L pos).card + 1) / 2)} (hvi : (lo v, hi v, prim v) = gR i)
    {k : Fin (((setM L pos).card + 1) / 2)} (hk : resid M (lo v, hi v) = unitOf cR k)
    (hk1 : k.val + 1 = ((setM L pos).card + 1) / 2) (hB : ((setM L pos).card + 1) / 2 - 1 ∈ BR) : v ∈ Q := by
  obtain ⟨hj, q, hq, hqr', hqr⟩ := hnew.2.1 _ hB
  have hqM := hQM hq
  have hsub : ∀ x ∈ dom (cR.mem ⟨((setM L pos).card + 1) / 2 - 1, hj⟩), x ∈ prim q ∧ x ∈ setM L pos := by
    intro x hx
    rw [mem_dom_iff, ← hqr] at hx
    obtain ⟨hxP, hxf⟩ := dom_restr_sub hx
    exact ⟨fY_mem_prim (hF.1 q hqM) hxf, hxP⟩
  obtain ⟨y, hy⟩ : (dom (cR.mem ⟨((setM L pos).card + 1) / 2 - 1, hj⟩)).Nonempty := by
    rw [← Finset.card_pos, cR.card_dom]; omega
  have hyq := hsub y hy
  have hnotin : ¬ Inside (lo q, hi q) Aiv := by
    intro hin
    rw [← haiv] at hin
    have hqa : q ≠ a := fun h => hin.1 (by rw [h])
    have hpa := prim_sub_of_sub hF hqM ha hqa ⟨hin.2.1, hin.2.2⟩
    exact not_M_and_E hyq.2 (haE (hpa hyq.1))
  rcases hcl q hqM hnotin with hA | ⟨i', _, hqi'⟩ | ⟨i', _, hqi'⟩
  · have hqa := eq_of_iv hF hqM ha (hA.trans haiv.symm)
    rw [hqa] at hyq
    exact absurd (haE hyq.1) (fun h => not_M_and_E hyq.2 h)
  · obtain ⟨hlq, _, _⟩ := img_parts (M := M) hqi'
    rw [(hgL i').1] at hlq
    have hh : hi q = n / 2 + 1 := hqr'
    exact ((iv_inside_root hF hqM).1 (by rw [hlq, hh])).elim
  · obtain ⟨_, _, hpq⟩ := img_parts (M := M) hqi'
    obtain ⟨_, hd', hr'⟩ := hgR i'
    have hle : ((setM L pos).card + 1) / 2 - 1 ≤ i'.val := by
      have hs : dom (cR.mem ⟨((setM L pos).card + 1) / 2 - 1, hj⟩) ⊆ dom (cR.mem i') := by
        intro x hx
        obtain ⟨hxq, hxP⟩ := hsub x hx
        by_contra hxd
        rw [hpq] at hxq
        exact not_M_and_E hxP (haE (hr' (Finset.mem_sdiff.2 ⟨hxq, hxd⟩)))
      have := Finset.card_le_card hs
      rw [cR.card_dom, cR.card_dom] at this
      simp at this
      omega
    obtain ⟨_, hdv, hrv⟩ := hgR i
    obtain ⟨_, _, hpv⟩ := img_parts (M := M) hvi
    have hres := resid_right_img hF ha haE hv (hpv ▸ hdv) (hpv ▸ hrv)
    have hik : k.val ≤ i.val := by
      by_contra hlt
      push Not at hlt
      have hdis := unitOf_disj cR (show i < k from hlt)
      obtain ⟨x, hx⟩ := unitOf_nonempty cR k
      have hx2 : x ∈ dom (cR.mem i) := hres (hk ▸ hx)
      exact Finset.disjoint_left.1 hdis hx hx2
    have hii : i = i' := by
      apply Fin.ext
      have := i.isLt
      have := i'.isLt
      omega
    rw [← hii] at hqi'
    have hiv : (lo v, hi v) = (lo q, hi q) := by
      have h3 := hvi.trans hqi'.symm
      rw [Prod.mk.injEq] at h3
      rw [h3.1, (Prod.mk.inj h3.2).1]
    rw [eq_of_iv hF hv hqM hiv]
    exact hq

/-- Root pigeonhole: -/
theorem pigeon_R {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M)
    (hT : IsWTree n L pos cL cR (ivs M) (resid M)) {a : AV t (n / 2)} (ha : a ∈ M) (haE : prim a ⊆ setE L pos)
    (gR : Fin (((setM L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (hgR : ∀ i, (gR i).2.1 = n / 2 + 1 ∧ dom (cR.mem i) ⊆ (gR i).2.2 ∧ (gR i).2.2 \ dom (cR.mem i) ⊆ prim a)
    (hexR : ∀ i : Fin (((setM L pos).card + 1) / 2), ∃ u ∈ M, (lo u, hi u, prim u) = gR i)
    {k'' : Fin (((setM L pos).card + 1) / 2)} (hk'' : resid M (0, n / 2 + 1) = unitOf cR k'') : False := by
  have hk : ∀ i : Fin (((setM L pos).card + 1) / 2), ∃ k : Fin (((setM L pos).card + 1) / 2),
      ∃ u ∈ M, (lo u, hi u, prim u) = gR i ∧ resid M (lo u, hi u) = unitOf cR k := by
    intro i
    obtain ⟨u, hu, hui⟩ := hexR i
    obtain ⟨_, _, hpu⟩ := img_parts (M := M) hui
    obtain ⟨_, hd, hr⟩ := hgR i
    obtain ⟨k, hk, -⟩ := right_unit_of_img hF hT ha haE hu (hpu ▸ hd) (hpu ▸ hr)
    exact ⟨k, u, hu, hui, hk⟩
  have key : ∀ i, (gR i).2.2 ∩ setM L pos = dom (cR.mem i) := by
    intro i
    ext x
    constructor
    · intro hx
      obtain ⟨hxs, hxM⟩ := Finset.mem_inter.1 hx
      by_contra hxd
      exact not_M_and_E hxM (haE ((hgR i).2.2 (Finset.mem_sdiff.2 ⟨hxs, hxd⟩)))
    · intro hx
      exact Finset.mem_inter.2 ⟨(hgR i).2.1 hx, cR.dom_sub i hx⟩
  let f : Fin (((setM L pos).card + 1) / 2) → Fin (((setM L pos).card + 1) / 2) := fun i => (hk i).choose
  have hf : Function.Injective f := by
    intro i j hij
    change (hk i).choose = (hk j).choose at hij
    obtain ⟨u, hu, hui, hku⟩ := (hk i).choose_spec
    obtain ⟨w, hw, hwj, hkw⟩ := (hk j).choose_spec
    have hrr : resid M (lo u, hi u) = resid M (lo w, hi w) := by rw [hku, hkw, hij]
    have hiv := hT.2.2.1.injOn (Finset.mem_coe.2 (node_mem hu)) (Finset.mem_coe.2 (node_mem hw)) hrr
    have huw := eq_of_iv hF hu hw hiv
    rw [huw] at hui
    have hgij : gR i = gR j := hui.symm.trans hwj
    have hdd : dom (cR.mem i) = dom (cR.mem j) := by rw [← key i, ← key j, hgij]
    apply Fin.ext
    have h1 := cR.card_dom i
    have h2 := cR.card_dom j
    rw [hdd] at h1
    omega
  obtain ⟨i, hfi⟩ := (Finite.injective_iff_surjective.1 hf) k''
  change (hk i).choose = k'' at hfi
  obtain ⟨u, hu, _, hku⟩ := (hk i).choose_spec
  have hrr : resid M (0, n / 2 + 1) = resid M (lo u, hi u) := by rw [hk'', hku, hfi]
  have := hT.2.2.1.injOn (Finset.mem_coe.2 root_mem) (Finset.mem_coe.2 (node_mem hu)) hrr
  exact (iv_inside_root hF hu).1 this.symm

end ExtGen

section ExtMain
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

/-- `O` is `A` (vertex `a`, in `Q`), the left chain vertices `gL i`
(`i < l'`) and the right chain vertices `gR i` (`i < r'`); -/
theorem ext_generic {star : Option (Fin t)} {M Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M)
    (hT : IsWTree n L pos cL cR (ivs M) (resid M)) (hQM : Q ⊆ M)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) {Aiv : ℕ × ℕ} {a : AV t (n / 2)} (ha : a ∈ M) (haQ : a ∈ Q)
    (haE : prim a ⊆ setE L pos) (haiv : (lo a, hi a) = Aiv) {l' r' : ℕ}
    (gL : Fin (((setP L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (gR : Fin (((setM L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (hgL : ∀ i, (gL i).1 = 0 ∧ dom (cL.mem i) ⊆ (gL i).2.2 ∧ (gL i).2.2 \ dom (cL.mem i) ⊆ prim a)
    (hgR : ∀ i, (gR i).2.1 = n / 2 + 1 ∧ dom (cR.mem i) ⊆ (gR i).2.2 ∧ (gR i).2.2 \ dom (cR.mem i) ⊆ prim a)
    (hexR : ∀ i : Fin (((setM L pos).card + 1) / 2), i.val < r' → ∃ u ∈ M, (lo u, hi u, prim u) = gR i)
    (hcl : ∀ u ∈ M, ¬ Inside (lo u, hi u) Aiv → (lo u, hi u) = Aiv ∨
      (∃ i : Fin (((setP L pos).card + 1) / 2), i.val < l' ∧ (lo u, hi u, prim u) = gL i) ∨
      (∃ i : Fin (((setM L pos).card + 1) / 2), i.val < r' ∧ (lo u, hi u, prim u) = gR i))
    (hrc : 0 < ((setP L pos).card + 1) / 2 →
      r' = ((setM L pos).card + 1) / 2 ∨ ((setP L pos).card + 1) / 2 - 1 ∈ BL)
    {v : AV t (n / 2)} (hv : v ∈ M) (hvQ : v ∉ Q) {I : ℕ × ℕ} (hP : IsParent M I (lo v, hi v))
    (hout : ¬ Inside (lo v, hi v) Aiv) :
    ¬ LiftApplies L pos cL cR BL BR BX BY star M I (lo v, hi v) ∧ ¬ PullApplies L pos M I (lo v, hi v) := by
  have hvA : (lo v, hi v) ≠ Aiv := by
    intro h
    apply hvQ
    rw [eq_of_iv hF hv ha (h.trans haiv.symm)]
    exact haQ
  rcases hcl v hv hout with hA | ⟨i, _, hvi⟩ | ⟨i, _, hvi⟩
  · exact absurd hA hvA
  · -- v on the left chain of O
    obtain ⟨hlv, _, hpv⟩ := img_parts (M := M) hvi
    obtain ⟨hgl0, hdv, hrv⟩ := hgL i
    have hd : dom (cL.mem i) ⊆ prim v := hpv ▸ hdv
    have hr : prim v \ dom (cL.mem i) ⊆ prim a := hpv ▸ hrv
    have hres := resid_left_img hF ha haE hv hd hr
    obtain ⟨k, hk, _⟩ := left_unit_of_img hF hT ha haE hv hd hr
    refine ⟨?_, ?_⟩
    · rintro ⟨a1, b1, ha1, hb1, hlt⟩
      rw [hk, rank_unitL] at hb1
      simp only [Option.some.injEq] at hb1
      subst hb1
      rcases parent_cases hP with hI | ⟨u, hu, hue⟩
      · subst hI
        by_cases hRL : ∃ k', resid M (0, n / 2 + 1) = unitOf cL k'
        · obtain ⟨k', hk'⟩ := hRL
          have hkk := idx_lt_L hT (node_mem hv) root_mem hP.2.2.1 hk hk'
          rw [hk', rank_unitL] at ha1
          simp only [Option.some.injEq] at ha1
          subst ha1
          exact noLift_LL hkk hlt
        · have htop := top_idx_L hF hT hv hP hk hRL
          by_cases hB : ((setP L pos).card + 1) / 2 - 1 ∈ BL
          · exact hvQ (recorder_L hF hQM hnew ha haE haiv gL gR hgL hgR hcl hv hvi hk htop hB)
          · have hcls : ¬ (∀ i', k.val ≤ i' → i' < ((setP L pos).card + 1) / 2 → i' ∈ BL) :=
              fun h => hB (h _ (by omega) (by omega))
            rw [if_neg hcls] at hlt
            have h3 := rank_le3 ha1
            rcases rank_cases ha1 with h2 | hL' | ⟨k'', hk'', _⟩
            · unfold RankLt at hlt; simp at hlt; omega
            · exact hRL (by obtain ⟨k', e⟩ := hL'; exact ⟨k', e⟩)
            · rcases hrc (by have := k.isLt; omega) with hr' | hB'
              · exact pigeon_R hF hT ha haE gR hgR (fun i => hexR i (by rw [hr']; exact i.isLt)) hk''
              · exact hB hB'
      · subst hue
        have hin : Inside (lo v, hi v) (lo u, hi u) := hP.2.2.1
        have hout_u : ¬ Inside (lo u, hi u) Aiv := fun h => hout (inside_trans hin h)
        rcases hcl u hu hout_u with hAu | ⟨i', _, hui⟩ | ⟨i', _, hui⟩
        · rw [hAu] at hin; exact hout hin
        · obtain ⟨_, _, hpu⟩ := img_parts (M := M) hui
          obtain ⟨_, hdu, hru⟩ := hgL i'
          obtain ⟨k', hk', _⟩ := left_unit_of_img hF hT ha haE hu (hpu ▸ hdu) (hpu ▸ hru)
          have hkk := idx_lt_L hT (node_mem hv) (node_mem hu) hin hk hk'
          rw [hk', rank_unitL] at ha1
          simp only [Option.some.injEq] at ha1
          subst ha1
          exact noLift_LL hkk hlt
        · obtain ⟨_, hhu, _⟩ := img_parts (M := M) hui
          rw [(hgR i').1] at hhu
          rw [hgl0] at hlv
          have h1 : lo u = 0 := by have := hin.2.1; simp at this; omega
          exact (iv_inside_root hF hu).1 (by rw [h1, hhu])
    · rintro ⟨⟨C, hC, hCr⟩, _⟩
      have hCm : C ∈ resid M (lo v, hi v) := by rw [hCr]; simp
      exact not_P_and_E (cL.dom_sub i (hres hCm)) hC
  · -- v on the right chain of O
    obtain ⟨_, hhv, hpv⟩ := img_parts (M := M) hvi
    obtain ⟨hgr0, hdv, hrv⟩ := hgR i
    have hd : dom (cR.mem i) ⊆ prim v := hpv ▸ hdv
    have hr : prim v \ dom (cR.mem i) ⊆ prim a := hpv ▸ hrv
    have hres := resid_right_img hF ha haE hv hd hr
    obtain ⟨k, hk, _⟩ := right_unit_of_img hF hT ha haE hv hd hr
    refine ⟨?_, ?_⟩
    · rintro ⟨a1, b1, ha1, hb1, hlt⟩
      rw [hk, rank_unitR] at hb1
      simp only [Option.some.injEq] at hb1
      subst hb1
      rcases parent_cases hP with hI | ⟨u, hu, hue⟩
      · subst hI
        by_cases hRR : ∃ k', resid M (0, n / 2 + 1) = unitOf cR k'
        · obtain ⟨k', hk'⟩ := hRR
          have hkk := idx_lt_R hT (node_mem hv) root_mem hP.2.2.1 hk hk'
          rw [hk', rank_unitR] at ha1
          simp only [Option.some.injEq] at ha1
          subst ha1
          exact noLift_RR hkk hlt
        · have htop := top_idx_R hF hT hv hP hk hRR
          by_cases hB : ((setM L pos).card + 1) / 2 - 1 ∈ BR
          · exact hvQ (recorder_R hF hQM hnew ha haE haiv gL gR hgL hgR hcl hv hvi hk htop hB)
          · have hcls : ¬ (∀ i', k.val ≤ i' → i' < ((setM L pos).card + 1) / 2 → i' ∈ BR) :=
              fun h => hB (h _ (by omega) (by omega))
            rw [if_neg hcls] at hlt
            have h3 := rank_le3 ha1
            rcases rank_cases ha1 with h2 | ⟨k', hk'⟩ | ⟨k'', hk'', _⟩
            · unfold RankLt at hlt; simp at hlt; omega
            · rw [hk', rank_unitL] at ha1
              simp only [Option.some.injEq] at ha1
              subst ha1
              unfold RankLt at hlt
              simp at hlt
              omega
            · exact hRR ⟨k'', hk''⟩
      · subst hue
        have hin : Inside (lo v, hi v) (lo u, hi u) := hP.2.2.1
        have hout_u : ¬ Inside (lo u, hi u) Aiv := fun h => hout (inside_trans hin h)
        rcases hcl u hu hout_u with hAu | ⟨i', _, hui⟩ | ⟨i', _, hui⟩
        · rw [hAu] at hin; exact hout hin
        · obtain ⟨hlu, _, _⟩ := img_parts (M := M) hui
          rw [(hgL i').1] at hlu
          rw [hgr0] at hhv
          have hv' := iv_valid hF hu
          unfold IsInterval at hv'
          have h1 : hi u = n / 2 + 1 := by have := hin.2.2; simp at this; omega
          exact (iv_inside_root hF hu).1 (by rw [hlu, h1])
        · obtain ⟨_, _, hpu⟩ := img_parts (M := M) hui
          obtain ⟨_, hdu, hru⟩ := hgR i'
          obtain ⟨k', hk', _⟩ := right_unit_of_img hF hT ha haE hu (hpu ▸ hdu) (hpu ▸ hru)
          have hkk := idx_lt_R hT (node_mem hv) (node_mem hu) hin hk hk'
          rw [hk', rank_unitR] at ha1
          simp only [Option.some.injEq] at ha1
          subst ha1
          exact noLift_RR hkk hlt
    · rintro ⟨⟨C, hC, hCr⟩, _⟩
      have hCm : C ∈ resid M (lo v, hi v) := by rw [hCr]; simp
      exact not_M_and_E (cR.dom_sub i (hres hCm)) hC

end ExtMain

section ExtSetting
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem rc_sub {l' r' : ℕ} {E' : Finset (Fin t)} (h : RootChoice L pos BL BR BX BY l' r' E') : E' ⊆ setE L pos := by
  by_cases hN : setN L pos = ∅
  · rcases h.2 hN with ⟨u, _, _, _, hE⟩ | ⟨_, _, _, _, _, hE⟩ | ⟨_, _, _, _, _, _, hE⟩
    · subst hE; exact Finset.sdiff_subset
    · subst hE; exact Finset.Subset.refl _
    · subst hE; exact Finset.Subset.refl _
  · have := (h.1 hN).2.2
    subst this
    exact Finset.Subset.refl _

theorem rc_r {l' r' : ℕ} {E' : Finset (Fin t)} (h : RootChoice L pos BL BR BX BY l' r' E') :
    0 < ((setP L pos).card + 1) / 2 → r' = ((setM L pos).card + 1) / 2 ∨ ((setP L pos).card + 1) / 2 - 1 ∈ BL := by
  intro hl
  by_cases hN : setN L pos = ∅
  · rcases h.2 hN with ⟨_, _, _, hr, _⟩ | ⟨_, _, _, _, hr, _⟩ | ⟨_, h0, _, _, _, _, _⟩
    · left; exact hr
    · left; exact hr
    · right
      rcases h0 with h0 | h0
      · omega
      · exact h0
  · left; exact (h.1 hN).2.1

/-- in every member of `H`, every vertex that is not
strictly inside `A` is a vertex of `O`. -/
def OutsideInO (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (gX gY : Fin t → Bool) (Cstar : Fin t) (Aiv : ℕ × ℕ)
    (O : Finset (ℕ × ℕ × Finset (Fin t))) : Prop :=
  ∀ M, InH n L pos cL cR gX gY Cstar Aiv O M → ∀ v ∈ M, ¬ Inside (lo v, hi v) Aiv → (lo v, hi v, prim v) ∈ O

theorem exterior_left (hC1 : ClaimC1) (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} {l' r' : ℕ} {E' : Finset (Fin t)}
    (hRC : RootChoice L pos BL BR BX BY l' r' E') (hCs : IsLeastCyc L BY Cstar) (hAiv : Aiv = (1, 1 + wt L E' / 2))
    (hO : O = insert (1, 1 + wt L E' / 2, E')
        (((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image
            (fun i => ((LIv n L (dom (cL.mem i) ∪ E')).1, (LIv n L (dom (cL.mem i) ∪ E')).2, dom (cL.mem i) ∪ E'))) ∪
         ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image
            (fun i => ((RIv n L (dom (cR.mem i))).1, (RIv n L (dom (cR.mem i))).2, dom (cR.mem i))))))
    (hS2 : OutsideInO n L pos cL cR gX gY Cstar Aiv O) (Q : Finset (AV t (n / 2)))
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) : ASTAux.Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q := by
  intro M hM hQM v hv hvQ I hP hout
  have hF := facet_face hM.1
  have hT := facet_wtree hC1 hA hM.1
  obtain ⟨a, ha, has⟩ := hM.2.1 (1, 1 + wt L E' / 2, E') (by rw [hO]; exact Finset.mem_insert_self _ _)
  simp only [Prod.mk.injEq] at has
  have haiv : (lo a, hi a) = Aiv := by rw [hAiv, has.1, has.2.1]
  have haE : prim a ⊆ setE L pos := by rw [has.2.2]; exact rc_sub hRC
  let gL : Fin (((setP L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t) :=
    fun i => ((LIv n L (dom (cL.mem i) ∪ E')).1, (LIv n L (dom (cL.mem i) ∪ E')).2, dom (cL.mem i) ∪ E')
  let gR : Fin (((setM L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t) :=
    fun i => ((RIv n L (dom (cR.mem i))).1, (RIv n L (dom (cR.mem i))).2, dom (cR.mem i))
  have hgL : ∀ i, (gL i).1 = 0 ∧ dom (cL.mem i) ⊆ (gL i).2.2 ∧ (gL i).2.2 \ dom (cL.mem i) ⊆ prim a := by
    intro i
    refine ⟨rfl, Finset.subset_union_left, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    rw [has.2.2]
    rcases hx.1 with h | h
    · exact absurd h hx.2
    · exact h
  have hgR : ∀ i, (gR i).2.1 = n / 2 + 1 ∧ dom (cR.mem i) ⊆ (gR i).2.2 ∧ (gR i).2.2 \ dom (cR.mem i) ⊆ prim a := by
    intro i
    refine ⟨rfl, Finset.Subset.refl _, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact absurd hx.1 hx.2
  have hexR : ∀ i : Fin (((setM L pos).card + 1) / 2), i.val < r' → ∃ u ∈ M, (lo u, hi u, prim u) = gR i := by
    intro i hi'
    exact hM.2.1 (gR i) (by
      rw [hO]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩))))
  have hcl : ∀ u ∈ M, ¬ Inside (lo u, hi u) Aiv → (lo u, hi u) = Aiv ∨
      (∃ i : Fin (((setP L pos).card + 1) / 2), i.val < l' ∧ (lo u, hi u, prim u) = gL i) ∨
      (∃ i : Fin (((setM L pos).card + 1) / 2), i.val < r' ∧ (lo u, hi u, prim u) = gR i) := by
    intro u hu hnu
    have h := hS2 M hM u hu hnu
    rw [hO] at h
    rcases Finset.mem_insert.1 h with h | h
    · left
      simp only [Prod.mk.injEq] at h
      rw [hAiv, h.1, h.2.1]
    · right
      rcases Finset.mem_union.1 h with h | h
      · left
        obtain ⟨i, hi', he⟩ := Finset.mem_image.1 h
        exact ⟨i, (Finset.mem_filter.1 hi').2, he.symm⟩
      · right
        obtain ⟨i, hi', he⟩ := Finset.mem_image.1 h
        exact ⟨i, (Finset.mem_filter.1 hi').2, he.symm⟩
  have haQ : a ∈ Q := by
    obtain ⟨q, hq, hqY⟩ := hnew.2.2.2 Cstar hCs.1
    have hqM := hQM hq
    have hVq := hF.1 q hqM
    have hCq := fY_mem_prim hVq hqY
    have hnot : ¬ Inside (lo q, hi q) Aiv := fun hin =>
      resid_not_inside hqM hin (by rw [hM.2.2]; exact Finset.mem_singleton_self _) hCq
    rcases hcl q hqM hnot with hqa | ⟨i, _, hqi⟩ | ⟨i, _, hqi⟩
    · rw [← eq_of_iv hF hqM ha (hqa.trans haiv.symm)]; exact hq
    · obtain ⟨hlq, _, _⟩ := img_parts (M := M) hqi
      have hl0 : lo q = 0 := by rw [hlq]; rfl
      have hdY := (hVq.2.2.1 hl0).2.2
      have := mem_dom_iff.2 hqY
      rw [hdY] at this
      simp at this
    · obtain ⟨_, _, hpq⟩ := img_parts (M := M) hqi
      rw [hpq] at hCq
      exact (not_M_and_E (cR.dom_sub i hCq) (hB.2.2.2 hCs.1)).elim
  exact ext_generic hF hT hQM hnew ha haQ haE haiv gL gR hgL hgR hexR hcl (rc_r hRC) hv hvQ hP hout

theorem exterior_right (hC1 : ClaimC1) (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} {l' r' : ℕ} {E' : Finset (Fin t)}
    (hRC : RootChoice L pos BL BR BX BY l' r' E') (hCs : IsLeastCyc L BX Cstar)
    (hAiv : Aiv = (n / 2 - wt L E' / 2, n / 2))
    (hO : O = insert (n / 2 - wt L E' / 2, n / 2, E')
        (((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image
            (fun i => ((LIv n L (dom (cL.mem i))).1, (LIv n L (dom (cL.mem i))).2, dom (cL.mem i)))) ∪
         ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image
            (fun i => ((RIv n L (dom (cR.mem i) ∪ E')).1, (RIv n L (dom (cR.mem i) ∪ E')).2, dom (cR.mem i) ∪ E')))))
    (hS2 : OutsideInO n L pos cL cR gX gY Cstar Aiv O) (Q : Finset (AV t (n / 2)))
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) : ASTAux.Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q := by
  intro M hM hQM v hv hvQ I hP hout
  have hF := facet_face hM.1
  have hT := facet_wtree hC1 hA hM.1
  obtain ⟨a, ha, has⟩ := hM.2.1 (n / 2 - wt L E' / 2, n / 2, E') (by rw [hO]; exact Finset.mem_insert_self _ _)
  simp only [Prod.mk.injEq] at has
  have haiv : (lo a, hi a) = Aiv := by rw [hAiv, has.1, has.2.1]
  have haE : prim a ⊆ setE L pos := by rw [has.2.2]; exact rc_sub hRC
  let gL : Fin (((setP L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t) :=
    fun i => ((LIv n L (dom (cL.mem i))).1, (LIv n L (dom (cL.mem i))).2, dom (cL.mem i))
  let gR : Fin (((setM L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t) :=
    fun i => ((RIv n L (dom (cR.mem i) ∪ E')).1, (RIv n L (dom (cR.mem i) ∪ E')).2, dom (cR.mem i) ∪ E')
  have hgL : ∀ i, (gL i).1 = 0 ∧ dom (cL.mem i) ⊆ (gL i).2.2 ∧ (gL i).2.2 \ dom (cL.mem i) ⊆ prim a := by
    intro i
    refine ⟨rfl, Finset.Subset.refl _, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact absurd hx.1 hx.2
  have hgR : ∀ i, (gR i).2.1 = n / 2 + 1 ∧ dom (cR.mem i) ⊆ (gR i).2.2 ∧ (gR i).2.2 \ dom (cR.mem i) ⊆ prim a := by
    intro i
    refine ⟨rfl, Finset.subset_union_left, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    rw [has.2.2]
    rcases hx.1 with h | h
    · exact absurd h hx.2
    · exact h
  have hexR : ∀ i : Fin (((setM L pos).card + 1) / 2), i.val < r' → ∃ u ∈ M, (lo u, hi u, prim u) = gR i := by
    intro i hi'
    exact hM.2.1 (gR i) (by
      rw [hO]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩))))
  have hcl : ∀ u ∈ M, ¬ Inside (lo u, hi u) Aiv → (lo u, hi u) = Aiv ∨
      (∃ i : Fin (((setP L pos).card + 1) / 2), i.val < l' ∧ (lo u, hi u, prim u) = gL i) ∨
      (∃ i : Fin (((setM L pos).card + 1) / 2), i.val < r' ∧ (lo u, hi u, prim u) = gR i) := by
    intro u hu hnu
    have h := hS2 M hM u hu hnu
    rw [hO] at h
    rcases Finset.mem_insert.1 h with h | h
    · left
      simp only [Prod.mk.injEq] at h
      rw [hAiv, h.1, h.2.1]
    · right
      rcases Finset.mem_union.1 h with h | h
      · left
        obtain ⟨i, hi', he⟩ := Finset.mem_image.1 h
        exact ⟨i, (Finset.mem_filter.1 hi').2, he.symm⟩
      · right
        obtain ⟨i, hi', he⟩ := Finset.mem_image.1 h
        exact ⟨i, (Finset.mem_filter.1 hi').2, he.symm⟩
  have haQ : a ∈ Q := by
    obtain ⟨q, hq, hqX⟩ := hnew.2.2.1 Cstar hCs.1
    have hqM := hQM hq
    have hVq := hF.1 q hqM
    have hCq := fX_mem_prim hVq hqX
    have hnot : ¬ Inside (lo q, hi q) Aiv := fun hin =>
      resid_not_inside hqM hin (by rw [hM.2.2]; exact Finset.mem_singleton_self _) hCq
    rcases hcl q hqM hnot with hqa | ⟨i, _, hqi⟩ | ⟨i, _, hqi⟩
    · rw [← eq_of_iv hF hqM ha (hqa.trans haiv.symm)]; exact hq
    · obtain ⟨_, _, hpq⟩ := img_parts (M := M) hqi
      rw [hpq] at hCq
      exact (not_P_and_E (cL.dom_sub i hCq) (hB.2.2.1 hCs.1)).elim
    · obtain ⟨_, hhq, _⟩ := img_parts (M := M) hqi
      have hh : hi q = n / 2 + 1 := by rw [hhq]; rfl
      have hdX := (hVq.2.2.2.1 hh).2.1
      have := mem_dom_iff.2 hqX
      rw [hdX] at this
      simp at this
  exact ext_generic hF hT hQM hnew ha haQ haE haiv gL gR hgL hgR hexR hcl (rc_r hRC) hv hvQ hP hout

/-- `O = {A}` and `A ∈ Q`, so every group edge has its child strictly inside `A`. -/
theorem exterior_III {Cstar : Fin t} {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))}
    (hCs : IsLeastCyc L BY Cstar) {sA : ℕ × ℕ × Finset (Fin t)} (hAiv : Aiv = (sA.1, sA.2.1)) (hO : O = {sA})
    (hS2 : OutsideInO n L pos cL cR gX gY Cstar Aiv O) (Q : Finset (AV t (n / 2)))
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) : ASTAux.Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q := by
  intro M hM hQM v hv hvQ I hP hout
  exfalso
  have hF := facet_face hM.1
  have hiv : ∀ u ∈ M, ¬ Inside (lo u, hi u) Aiv → (lo u, hi u) = Aiv := by
    intro u hu hnu
    have h := hS2 M hM u hu hnu
    rw [hO, Finset.mem_singleton] at h
    rw [hAiv, ← h]
  obtain ⟨q, hq, hqY⟩ := hnew.2.2.2 Cstar hCs.1
  have hqM := hQM hq
  have hCq := fY_mem_prim (hF.1 q hqM) hqY
  have hnot : ¬ Inside (lo q, hi q) Aiv := fun hin =>
    resid_not_inside hqM hin (by rw [hM.2.2]; exact Finset.mem_singleton_self _) hCq
  have hqv := eq_of_iv hF hqM hv ((hiv q hqM hnot).trans (hiv v hv hout).symm)
  rw [hqv] at hq
  exact hvQ hq

end ExtSetting

theorem exterior_of {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} (hC1 : ClaimC1) (hA : OpenA n L pos)
    (hB : IsMarks L pos BL BR BX BY) (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O)
    (hS2 : OutsideInO n L pos cL cR gX gY Cstar Aiv O) (Q : Finset (AV t (n / 2)))
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) : ASTAux.Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q := by
  rcases hS with ⟨l', r', E', hRC, ⟨_, _, hCs, hAiv, hO⟩ | ⟨_, _, _, hCs, hAiv, hO⟩⟩ |
      ⟨_, _, _, _, hCs, jr, _, hAiv, hO⟩
  · exact exterior_left hC1 hA hB hRC hCs hAiv hO hS2 Q hnew
  · exact exterior_right hC1 hA hB hRC hCs hAiv hO hS2 Q hnew
  · exact exterior_III hCs (by rw [hAiv]) hO hS2 Q hnew

section C2
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- the vertices of `F` not in `Q` contained in `q` and in no vertex
of `Q` that does not contain `q` (their least retained ancestor is `q`). -/
noncomputable def groupAt {m : ℕ} (Q F : Finset (AV t m)) (q : AV t m) : Finset (AV t m) :=
  F.filter (fun v => v ∉ Q ∧ AST.Sub (lo q) (hi q) (lo v) (hi v) ∧
    ∀ q' ∈ Q, AST.Sub (lo q') (hi q') (lo v) (hi v) → AST.Sub (lo q') (hi q') (lo q) (hi q))

theorem mem_group_or_root {F Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F)
    {v : AV t (n / 2)} (hv : v ∈ F) (hvQ : v ∉ Q) : v ∈ rootGroup Q F ∨ ∃ q ∈ Q, v ∈ groupAt Q F q := by
  by_cases hr : ∀ q ∈ Q, ¬ AST.Sub (lo q) (hi q) (lo v) (hi v)
  · left
    unfold rootGroup
    exact Finset.mem_filter.2 ⟨hv, hvQ, hr⟩
  · right
    push Not at hr
    obtain ⟨q0, hq0, hs0⟩ := hr
    have hne : (Q.filter (fun q => AST.Sub (lo q) (hi q) (lo v) (hi v))).Nonempty :=
      ⟨q0, Finset.mem_filter.2 ⟨hq0, hs0⟩⟩
    obtain ⟨q, hqf, hmin⟩ := Finset.exists_min_image _ (fun q => hi q - lo q) hne
    obtain ⟨hq, hsq⟩ := Finset.mem_filter.1 hqf
    refine ⟨q, hq, Finset.mem_filter.2 ⟨hv, hvQ, hsq, ?_⟩⟩
    intro q' hq' hs'
    have hvv := iv_valid hF hv
    unfold IsInterval at hvv
    unfold AST.Sub at hsq hs' ⊢
    by_cases hqq : q' = q
    · rw [hqq]; exact ⟨le_refl _, le_refl _⟩
    · have hl := lam_of hF (hQF hq') (hQF hq) hqq
      unfold Lam Perp AST.Sub at hl
      rcases hl with hp | hs | hs
      · omega
      · exact hs
      · have hm := hmin q' (Finset.mem_filter.2 ⟨hq', hs'⟩)
        have hne' : (lo q', hi q') ≠ (lo q, hi q) := fun h => hqq (eq_of_iv hF (hQF hq') (hQF hq) h)
        by_contra hc
        apply hne'
        have : lo q' = lo q ∧ hi q' = hi q := by omega
        rw [this.1, this.2]

/-- two completions of `Q` with the same root group and the same group at every vertex of `Q` are
equal. -/
theorem c2_vertex {F F' Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) (hF' : IsAllocFace n L pos F')
    (hQF : Q ⊆ F) (hQF' : Q ⊆ F') (hroot : rootGroup Q F = rootGroup Q F')
    (hgrp : ∀ q ∈ Q, groupAt Q F q = groupAt Q F' q) : F = F' := by
  have key : ∀ {G G' : Finset (AV t (n / 2))}, IsAllocFace n L pos G → Q ⊆ G → Q ⊆ G' →
      rootGroup Q G = rootGroup Q G' → (∀ q ∈ Q, groupAt Q G q = groupAt Q G' q) → G ⊆ G' := by
    intro G G' hG hQG hQG' hr hg v hv
    by_cases hvQ : v ∈ Q
    · exact hQG' hvQ
    · rcases mem_group_or_root hG hQG hv hvQ with h | ⟨q, hq, h⟩
      · rw [hr] at h
        unfold rootGroup at h
        exact (Finset.mem_filter.1 h).1
      · rw [hg q hq] at h
        unfold groupAt at h
        exact (Finset.mem_filter.1 h).1
  exact Finset.Subset.antisymm (key hF hQF hQF' hroot hgrp)
    (key hF' hQF' hQF hroot.symm (fun q hq => (hgrp q hq).symm))

end C2

section S2
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}

theorem count_core {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M)
    (hT : IsWTree n L pos cL cR (ivs M) (resid M)) {Cstar : Fin t} {Aiv : ℕ × ℕ} {a : AV t (n / 2)} (ha : a ∈ M)
    (haiv : (lo a, hi a) = Aiv) (hra : resid M Aiv = {Cstar}) {O : Finset (ℕ × ℕ × Finset (Fin t))}
    (hOin : ∀ s ∈ O, ∃ w ∈ M, (lo w, hi w, prim w) = s)
    (hnoin : ∀ w ∈ M, (lo w, hi w, prim w) ∈ O → ¬ Inside (lo w, hi w) Aiv)
    {LA : Finset (Finset (Fin t))} (hLAl : LA ⊆ labels L pos cL cR)
    (hLA : ∀ U ∈ LA, U ⊆ prim a ∧ U ≠ {Cstar} ∧ U.Nonempty)
    (hnum : (labels L pos cL cR).card ≤ O.card + LA.card + 1)
    {v : AV t (n / 2)} (hv : v ∈ M) (hout : ¬ Inside (lo v, hi v) Aiv) (hvO : (lo v, hi v, prim v) ∉ O) : False := by
  have himg : (insert (0, n / 2 + 1) (ivs M)).image (resid M) = labels L pos cL cR := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact hT.2.2.1.image_eq
  have hcardN : ((insert (0, n / 2 + 1) (ivs M)).image (resid M)).card = (insert (0, n / 2 + 1) (ivs M)).card :=
    Finset.card_image_of_injOn hT.2.2.1.injOn
  have hroot : ((0 : ℕ), n / 2 + 1) ∉ ivs M := by
    intro h
    obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 h
    exact (iv_inside_root hF hu).1 hue
  have hivs : (ivs M).card = M.card := by
    unfold ivs
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact eq_of_iv hF hx hy hxy
  rw [himg, Finset.card_insert_of_notMem hroot, hivs] at hcardN
  -- the vertices of O and the vertices strictly inside A
  let VO := M.filter (fun w => (lo w, hi w, prim w) ∈ O)
  let VD := M.filter (fun w => Inside (lo w, hi w) Aiv)
  have hO_le : O.card ≤ VO.card := by
    have hsub : O ⊆ VO.image (fun w => (lo w, hi w, prim w)) := by
      intro s hs
      obtain ⟨w, hw, hws⟩ := hOin s hs
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hws ▸ hs⟩, hws⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hLA_le : LA.card ≤ VD.card := by
    have hsub : LA ⊆ VD.image (fun w => resid M (lo w, hi w)) := by
      intro U hU
      obtain ⟨hUa, hUs, x, hx⟩ := hLA U hU
      obtain ⟨J, hJ, hJU⟩ := hT.2.2.1.surjOn (Finset.mem_coe.2 (hLAl hU))
      have hJ' := Finset.mem_coe.1 hJ
      rcases Finset.mem_insert.1 hJ' with hJr | hJi
      · exfalso
        rw [hJr] at hJU
        rw [← hJU] at hx
        exact resid_not_inside ha (iv_inside_root hF ha) hx (hUa (hJU ▸ hx))
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hJi
        rw [← hwe] at hJU
        have hxw : x ∈ resid M (lo w, hi w) := hJU ▸ hx
        have hxpw := resid_sub_prim hF hw (iv_inside_root hF hw).1 hxw
        have hxa := hUa hx
        by_cases hwa : w = a
        · exfalso
          rw [hwa, haiv, hra] at hJU
          exact hUs hJU.symm
        · rcases lam_of hF hw ha hwa with hp | hs | hs
          · exact absurd (perp_disj hF hw ha hwa hp) (Finset.not_disjoint_iff.2 ⟨x, hxpw, hxa⟩)
          · exfalso
            have hin : Inside (lo a, hi a) (lo w, hi w) :=
              ⟨fun h => hwa (eq_of_iv hF hw ha h.symm), hs.1, hs.2⟩
            exact resid_not_inside ha hin hxw hxa
          · have hin : Inside (lo w, hi w) Aiv := by
              rw [← haiv]
              exact ⟨fun h => hwa (eq_of_iv hF hw ha h), hs.1, hs.2⟩
            exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hin⟩, hJU⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hdisj : Disjoint VO VD := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨hwM, hwO⟩ := Finset.mem_filter.1 hw1
    exact hnoin w hwM hwO (Finset.mem_filter.1 hw2).2
  have hvn : v ∉ VO ∪ VD := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hvO (Finset.mem_filter.1 h).2
    · exact hout (Finset.mem_filter.1 h).2
  have hsubM : insert v (VO ∪ VD) ⊆ M := by
    intro w hw
    rcases Finset.mem_insert.1 hw with h | h
    · rw [h]; exact hv
    · rcases Finset.mem_union.1 h with h | h
      · exact (Finset.mem_filter.1 h).1
      · exact (Finset.mem_filter.1 h).1
  have hc := Finset.card_le_card hsubM
  rw [Finset.card_insert_of_notMem hvn, Finset.card_union_eq_card_add_card.2 hdisj] at hc
  omega

theorem labels_card_le : (labels L pos cL cR).card ≤
    ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + (setE L pos).card +
      (if setN L pos = ∅ then 0 else 1) := by
  have hord : (ordUnits L pos cL cR).card ≤
      ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + (setE L pos).card := by
    unfold ordUnits
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) Finset.card_image_le
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  unfold labels
  split_ifs with hN
  · simp; exact hord
  · simp
    exact (Finset.card_insert_le _ _).trans (by omega)

end S2

section S2b
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem card_O_II {l' r' : ℕ} (hl : l' ≤ ((setP L pos).card + 1) / 2) (hr : r' ≤ ((setM L pos).card + 1) / 2)
    (sA : ℕ × ℕ × Finset (Fin t)) (hsA : sA.2.2 ⊆ setE L pos)
    (gL : Fin (((setP L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (gR : Fin (((setM L pos).card + 1) / 2) → ℕ × ℕ × Finset (Fin t))
    (hgL : ∀ i, dom (cL.mem i) ⊆ (gL i).2.2 ∧ (gL i).2.2 ⊆ dom (cL.mem i) ∪ setE L pos)
    (hgR : ∀ i, dom (cR.mem i) ⊆ (gR i).2.2 ∧ (gR i).2.2 ⊆ dom (cR.mem i) ∪ setE L pos) :
    (insert sA (((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image gL) ∪
      ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image gR))).card = l' + r' + 1 := by
  have keyL : ∀ i, (gL i).2.2 ∩ setP L pos = dom (cL.mem i) := by
    intro i; ext x; constructor
    · intro hx
      obtain ⟨hxs, hxP⟩ := Finset.mem_inter.1 hx
      rcases Finset.mem_union.1 ((hgL i).2 hxs) with h | h
      · exact h
      · exact absurd h (fun h' => not_P_and_E hxP h')
    · intro hx; exact Finset.mem_inter.2 ⟨(hgL i).1 hx, cL.dom_sub i hx⟩
  have keyR : ∀ i, (gR i).2.2 ∩ setM L pos = dom (cR.mem i) := by
    intro i; ext x; constructor
    · intro hx
      obtain ⟨hxs, hxM⟩ := Finset.mem_inter.1 hx
      rcases Finset.mem_union.1 ((hgR i).2 hxs) with h | h
      · exact h
      · exact absurd h (fun h' => not_M_and_E hxM h')
    · intro hx; exact Finset.mem_inter.2 ⟨(hgR i).1 hx, cR.dom_sub i hx⟩
  have hcL : ((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image gL).card = l' := by
    rw [Finset.card_image_of_injOn, Fin.card_filter_val_lt]
    · omega
    · intro i _ j _ h
      have hd : dom (cL.mem i) = dom (cL.mem j) := by rw [← keyL i, ← keyL j, h]
      apply Fin.ext
      have h1 := cL.card_dom i
      have h2 := cL.card_dom j
      rw [hd] at h1
      omega
  have hcR : ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image gR).card = r' := by
    rw [Finset.card_image_of_injOn, Fin.card_filter_val_lt]
    · omega
    · intro i _ j _ h
      have hd : dom (cR.mem i) = dom (cR.mem j) := by rw [← keyR i, ← keyR j, h]
      apply Fin.ext
      have h1 := cR.card_dom i
      have h2 := cR.card_dom j
      rw [hd] at h1
      omega
  have hdisj : Disjoint ((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image gL)
      ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image gR) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h2
    obtain ⟨y, hy⟩ : (dom (cR.mem j)).Nonempty := by rw [← Finset.card_pos, cR.card_dom]; omega
    have hy1 : y ∈ (gL i).2.2 := by rw [hi, ← hj]; exact (hgR j).1 hy
    rcases Finset.mem_union.1 ((hgL i).2 hy1) with h | h
    · exact not_P_and_M (cL.dom_sub i h) (cR.dom_sub j hy)
    · exact not_M_and_E (cR.dom_sub j hy) h
  have hnot : sA ∉ ((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image gL) ∪
      ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image gR) := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
      obtain ⟨y, hy⟩ : (dom (cL.mem i)).Nonempty := by rw [← Finset.card_pos, cL.card_dom]; omega
      have := (hgL i).1 hy
      rw [hi] at this
      exact not_P_and_E (cL.dom_sub i hy) (hsA this)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
      obtain ⟨y, hy⟩ : (dom (cR.mem i)).Nonempty := by rw [← Finset.card_pos, cR.card_dom]; omega
      have := (hgR i).1 hy
      rw [hi] at this
      exact not_M_and_E (cR.dom_sub i hy) (hsA this)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_eq_card_add_card.2 hdisj, hcL, hcR]

theorem rc_num {l' r' : ℕ} {E' : Finset (Fin t)} (h : RootChoice L pos BL BR BX BY l' r' E') :
    l' ≤ ((setP L pos).card + 1) / 2 ∧ r' ≤ ((setM L pos).card + 1) / 2 ∧
    ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + (setE L pos).card +
      (if setN L pos = ∅ then 0 else 1) ≤ l' + r' + E'.card + 1 := by
  by_cases hN : setN L pos = ∅
  · rw [if_pos hN]
    rcases h.2 hN with ⟨u, hu, hl, hr, hE⟩ | ⟨_, h1, _, hl, hr, hE⟩ | ⟨_, _, h1, _, hl, hr, hE⟩
    · have huE : u ∈ setE L pos := (Finset.mem_filter.1 hu.1).1
      rw [hE, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem huE]
      have := Finset.card_pos.2 ⟨u, huE⟩
      omega
    · rw [hE]; omega
    · rw [hE]; omega
  · rw [if_neg hN]
    obtain ⟨hl, hr, hE⟩ := h.1 hN
    rw [hE]; omega

theorem notInside_of {M : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos M) {Aiv : ℕ × ℕ} {a w : AV t (n / 2)}
    (ha : a ∈ M) (haiv : (lo a, hi a) = Aiv) (haE : prim a ⊆ setE L pos) (hw : w ∈ M) {x : Fin t} (hx : x ∈ prim w)
    (hxE : x ∉ setE L pos) : ¬ Inside (lo w, hi w) Aiv := by
  intro hin
  rw [← haiv] at hin
  have hwa : w ≠ a := fun h => hin.1 (by rw [h])
  exact hxE (haE (prim_sub_of_sub hF hw ha hwa ⟨hin.2.1, hin.2.2⟩ hx))

theorem evens_LA {E' : Finset (Fin t)} (hE' : E' ⊆ setE L pos) {Cstar : Fin t} {a : AV t (n / 2)}
    (hpa : E' ⊆ prim a) :
    (E'.erase Cstar).image (fun C => ({C} : Finset (Fin t))) ⊆ labels L pos cL cR ∧
    ∀ U ∈ (E'.erase Cstar).image (fun C => ({C} : Finset (Fin t))), U ⊆ prim a ∧ U ≠ {Cstar} ∧ U.Nonempty := by
  constructor
  · intro U hU
    obtain ⟨C, hC, hCU⟩ := Finset.mem_image.1 hU
    have hCE := hE' (Finset.mem_of_mem_erase hC)
    have h : U ∈ ordUnits L pos cL cR := by
      unfold ordUnits
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨C, hCE, hCU⟩)
    unfold labels
    split_ifs
    · exact h
    · exact Finset.mem_insert_of_mem h
  · intro U hU
    obtain ⟨C, hC, hCU⟩ := Finset.mem_image.1 hU
    rw [← hCU]
    refine ⟨?_, ?_, Finset.singleton_nonempty _⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hpa (Finset.mem_of_mem_erase hC)
    · intro h
      exact Finset.ne_of_mem_erase hC (Finset.singleton_injective h)

end S2b

section S2c
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem s2_left (hC1 : ClaimC1) (hA : OpenA n L pos) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} {l' r' : ℕ} {E' : Finset (Fin t)}
    (hRC : RootChoice L pos BL BR BX BY l' r' E') (hAiv : Aiv = (1, 1 + wt L E' / 2))
    (hO : O = insert (1, 1 + wt L E' / 2, E')
        (((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image
            (fun i => ((LIv n L (dom (cL.mem i) ∪ E')).1, (LIv n L (dom (cL.mem i) ∪ E')).2, dom (cL.mem i) ∪ E'))) ∪
         ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image
            (fun i => ((RIv n L (dom (cR.mem i))).1, (RIv n L (dom (cR.mem i))).2, dom (cR.mem i)))))) :
    OutsideInO n L pos cL cR gX gY Cstar Aiv O := by
  intro M hM v hv hout
  by_contra hvO
  have hF := facet_face hM.1
  have hT := facet_wtree hC1 hA hM.1
  obtain ⟨a, ha, has⟩ := hM.2.1 (1, 1 + wt L E' / 2, E') (by rw [hO]; exact Finset.mem_insert_self _ _)
  simp only [Prod.mk.injEq] at has
  have haiv : (lo a, hi a) = Aiv := by rw [hAiv, has.1, has.2.1]
  have hE' := rc_sub hRC
  have haE : prim a ⊆ setE L pos := by rw [has.2.2]; exact hE'
  have hCE' : Cstar ∈ E' := by
    have h1 : Cstar ∈ resid M (lo a, hi a) := by rw [haiv, hM.2.2]; exact Finset.mem_singleton_self _
    have h2 := resid_sub_prim hF ha (iv_inside_root hF ha).1 h1
    rwa [has.2.2] at h2
  have hnoin : ∀ w ∈ M, (lo w, hi w, prim w) ∈ O → ¬ Inside (lo w, hi w) Aiv := by
    intro w hw hwO
    rw [hO] at hwO
    rcases Finset.mem_insert.1 hwO with h | h
    · intro hin
      simp only [Prod.mk.injEq] at h
      apply hin.1
      rw [hAiv, h.1, h.2.1]
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, _, hi'⟩ := Finset.mem_image.1 h
        obtain ⟨y, hy⟩ : (dom (cL.mem i)).Nonempty := by rw [← Finset.card_pos, cL.card_dom]; omega
        have hyw : y ∈ prim w := by
          have := congrArg (fun s => s.2.2) hi'
          simp only at this
          rw [← this]
          exact Finset.mem_union_left _ hy
        exact notInside_of hF ha haiv haE hw hyw (fun h => not_P_and_E (cL.dom_sub i hy) h)
      · obtain ⟨i, _, hi'⟩ := Finset.mem_image.1 h
        obtain ⟨y, hy⟩ : (dom (cR.mem i)).Nonempty := by rw [← Finset.card_pos, cR.card_dom]; omega
        have hyw : y ∈ prim w := by
          have := congrArg (fun s => s.2.2) hi'
          simp only at this
          rw [← this]
          exact hy
        exact notInside_of hF ha haiv haE hw hyw (fun h => not_M_and_E (cR.dom_sub i hy) h)
  obtain ⟨hl, hr, hnum⟩ := rc_num hRC
  have hcO : O.card = l' + r' + 1 := by
    rw [hO]
    apply card_O_II hl hr _ hE'
    · intro i
      exact ⟨Finset.subset_union_left, Finset.union_subset_union (Finset.Subset.refl _) hE'⟩
    · intro i
      exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
  obtain ⟨hLAl, hLA⟩ := evens_LA (cL := cL) (cR := cR) hE' (Cstar := Cstar) (a := a) (by rw [has.2.2])
  have hcLA : ((E'.erase Cstar).image (fun C => ({C} : Finset (Fin t)))).card = E'.card - 1 := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_erase_of_mem hCE']
  have hE1 := Finset.card_pos.2 ⟨Cstar, hCE'⟩
  have hlab := labels_card_le (L := L) (pos := pos) (cL := cL) (cR := cR)
  exact count_core hF hT ha haiv hM.2.2 hM.2.1 hnoin hLAl hLA (by omega) hv hout hvO

theorem s2_right (hC1 : ClaimC1) (hA : OpenA n L pos) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} {l' r' : ℕ} {E' : Finset (Fin t)}
    (hRC : RootChoice L pos BL BR BX BY l' r' E') (hAiv : Aiv = (n / 2 - wt L E' / 2, n / 2))
    (hO : O = insert (n / 2 - wt L E' / 2, n / 2, E')
        (((Finset.univ.filter (fun i : Fin (((setP L pos).card + 1) / 2) => i.val < l')).image
            (fun i => ((LIv n L (dom (cL.mem i))).1, (LIv n L (dom (cL.mem i))).2, dom (cL.mem i)))) ∪
         ((Finset.univ.filter (fun i : Fin (((setM L pos).card + 1) / 2) => i.val < r')).image
            (fun i => ((RIv n L (dom (cR.mem i) ∪ E')).1, (RIv n L (dom (cR.mem i) ∪ E')).2, dom (cR.mem i) ∪ E'))))) :
    OutsideInO n L pos cL cR gX gY Cstar Aiv O := by
  intro M hM v hv hout
  by_contra hvO
  have hF := facet_face hM.1
  have hT := facet_wtree hC1 hA hM.1
  obtain ⟨a, ha, has⟩ := hM.2.1 (n / 2 - wt L E' / 2, n / 2, E') (by rw [hO]; exact Finset.mem_insert_self _ _)
  simp only [Prod.mk.injEq] at has
  have haiv : (lo a, hi a) = Aiv := by rw [hAiv, has.1, has.2.1]
  have hE' := rc_sub hRC
  have haE : prim a ⊆ setE L pos := by rw [has.2.2]; exact hE'
  have hCE' : Cstar ∈ E' := by
    have h1 : Cstar ∈ resid M (lo a, hi a) := by rw [haiv, hM.2.2]; exact Finset.mem_singleton_self _
    have h2 := resid_sub_prim hF ha (iv_inside_root hF ha).1 h1
    rwa [has.2.2] at h2
  have hnoin : ∀ w ∈ M, (lo w, hi w, prim w) ∈ O → ¬ Inside (lo w, hi w) Aiv := by
    intro w hw hwO
    rw [hO] at hwO
    rcases Finset.mem_insert.1 hwO with h | h
    · intro hin
      simp only [Prod.mk.injEq] at h
      apply hin.1
      rw [hAiv, h.1, h.2.1]
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, _, hi'⟩ := Finset.mem_image.1 h
        obtain ⟨y, hy⟩ : (dom (cL.mem i)).Nonempty := by rw [← Finset.card_pos, cL.card_dom]; omega
        have hyw : y ∈ prim w := by
          have := congrArg (fun s => s.2.2) hi'
          simp only at this
          rw [← this]
          exact hy
        exact notInside_of hF ha haiv haE hw hyw (fun h => not_P_and_E (cL.dom_sub i hy) h)
      · obtain ⟨i, _, hi'⟩ := Finset.mem_image.1 h
        obtain ⟨y, hy⟩ : (dom (cR.mem i)).Nonempty := by rw [← Finset.card_pos, cR.card_dom]; omega
        have hyw : y ∈ prim w := by
          have := congrArg (fun s => s.2.2) hi'
          simp only at this
          rw [← this]
          exact Finset.mem_union_left _ hy
        exact notInside_of hF ha haiv haE hw hyw (fun h => not_M_and_E (cR.dom_sub i hy) h)
  obtain ⟨hl, hr, hnum⟩ := rc_num hRC
  have hcO : O.card = l' + r' + 1 := by
    rw [hO]
    apply card_O_II hl hr _ hE'
    · intro i
      exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
    · intro i
      exact ⟨Finset.subset_union_left, Finset.union_subset_union (Finset.Subset.refl _) hE'⟩
  obtain ⟨hLAl, hLA⟩ := evens_LA (cL := cL) (cR := cR) hE' (Cstar := Cstar) (a := a) (by rw [has.2.2])
  have hcLA : ((E'.erase Cstar).image (fun C => ({C} : Finset (Fin t)))).card = E'.card - 1 := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_erase_of_mem hCE']
  have hE1 := Finset.card_pos.2 ⟨Cstar, hCE'⟩
  have hlab := labels_card_le (L := L) (pos := pos) (cL := cL) (cR := cR)
  exact count_core hF hT ha haiv hM.2.2 hM.2.1 hnoin hLAl hLA (by omega) hv hout hvO

end S2c

section S2d
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem s2_III (hC1 : ClaimC1) (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} (hN : setN L pos ≠ ∅) (hP0 : setP L pos = ∅)
    (hCs : IsLeastCyc L BY Cstar) (jr : Fin (((setM L pos).card + 1) / 2))
    (hjr : jr.val + 1 = ((setM L pos).card + 1) / 2)
    (hAiv : Aiv = RIv n L (dom (cR.mem jr) ∪ setE L pos))
    (hO : O = {((RIv n L (dom (cR.mem jr) ∪ setE L pos)).1, (RIv n L (dom (cR.mem jr) ∪ setE L pos)).2,
        dom (cR.mem jr) ∪ setE L pos)}) :
    OutsideInO n L pos cL cR gX gY Cstar Aiv O := by
  intro M hM v hv hout
  by_contra hvO
  have hF := facet_face hM.1
  have hT := facet_wtree hC1 hA hM.1
  obtain ⟨a, ha, has⟩ := hM.2.1 _ (by rw [hO]; exact Finset.mem_singleton_self _)
  simp only [Prod.mk.injEq] at has
  have haiv : (lo a, hi a) = Aiv := by rw [hAiv, has.1, has.2.1]
  have hCE : Cstar ∈ setE L pos := hB.2.2.2 hCs.1
  have hnoin : ∀ w ∈ M, (lo w, hi w, prim w) ∈ O → ¬ Inside (lo w, hi w) Aiv := by
    intro w _ hwO hin
    rw [hO, Finset.mem_singleton] at hwO
    simp only [Prod.mk.injEq] at hwO
    apply hin.1
    rw [hAiv, hwO.1, hwO.2.1]
  let LA : Finset (Finset (Fin t)) :=
    (Finset.univ.image (unitOf cR)) ∪ ((setE L pos).erase Cstar).image (fun C => ({C} : Finset (Fin t)))
  obtain ⟨hLAl2, hLA2⟩ := evens_LA (cL := cL) (cR := cR) (Finset.Subset.refl (setE L pos)) (Cstar := Cstar) (a := a)
    (by rw [has.2.2]; exact Finset.subset_union_right)
  have hLAl : LA ⊆ labels L pos cL cR := by
    intro U hU
    rcases Finset.mem_union.1 hU with h | h
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h
      rw [← hk]; exact unitR_mem_labels k
    · exact hLAl2 h
  have hLA : ∀ U ∈ LA, U ⊆ prim a ∧ U ≠ {Cstar} ∧ U.Nonempty := by
    intro U hU
    rcases Finset.mem_union.1 hU with h | h
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h
      rw [← hk]
      refine ⟨?_, fun h' => unitR_not_even k ⟨Cstar, hCE, h'⟩, unitOf_nonempty cR k⟩
      rw [has.2.2]
      have hkj : k ≤ jr := by rw [Fin.le_def]; have := k.isLt; omega
      exact ((unitOf_sub_dom cR k).trans (dom_mono cR hkj)).trans Finset.subset_union_left
    · exact hLA2 U h
  have hdisj : Disjoint (Finset.univ.image (unitOf cR))
      (((setE L pos).erase Cstar).image (fun C => ({C} : Finset (Fin t)))) := by
    rw [Finset.disjoint_left]
    intro U h1 h2
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h1
    obtain ⟨C, hC, hCU⟩ := Finset.mem_image.1 h2
    exact unitR_not_even k ⟨C, Finset.mem_of_mem_erase hC, hk.trans hCU.symm⟩
  have hcLA : LA.card = ((setM L pos).card + 1) / 2 + ((setE L pos).card - 1) := by
    show ((Finset.univ.image (unitOf cR)) ∪
      ((setE L pos).erase Cstar).image (fun C => ({C} : Finset (Fin t)))).card = _
    rw [Finset.card_union_eq_card_add_card.2 hdisj, Finset.card_image_of_injective _ (unitOf_inj cR),
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_erase_of_mem hCE]
    simp
  have hcO : O.card = 1 := by rw [hO]; exact Finset.card_singleton _
  have hE1 := Finset.card_pos.2 ⟨Cstar, hCE⟩
  have hlab := labels_card_le (L := L) (pos := pos) (cL := cL) (cR := cR)
  rw [if_neg hN, hP0] at hlab
  simp at hlab
  exact count_core hF hT ha haiv hM.2.2 hM.2.1 hnoin hLAl hLA (by omega) hv hout hvO

theorem outsideInO_of (hC1 : ClaimC1) (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O) :
    OutsideInO n L pos cL cR gX gY Cstar Aiv O := by
  rcases hS with ⟨l', r', E', hRC, ⟨_, _, _, hAiv, hO⟩ | ⟨_, _, _, _, hAiv, hO⟩⟩ |
      ⟨hN, hP0, _, _, hCs, jr, hjr, hAiv, hO⟩
  · exact s2_left hC1 hA hRC hAiv hO
  · exact s2_right hC1 hA hRC hAiv hO
  · exact s2_III hC1 hA hB hN hP0 hCs jr hjr hAiv hO

/-- The exterior input of (H-b) in every setting, for every new face: -/
theorem exterior_all (hC1 : ClaimC1) (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O)
    (Q : Finset (AV t (n / 2))) (hnew : IsNew n L pos cL cR BL BR BX BY Q) :
    ASTAux.Exterior L pos cL cR gX gY BL BR BX BY Cstar Aiv O Q :=
  exterior_of hC1 hA hB hS (outsideInO_of hC1 hA hB hS) Q hnew

end S2d

/-- two completions of a new face, both normal at it for the global rank, have the same root group. -/
def RootU : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Cstar : Fin t) (Aiv : ℕ × ℕ)
    (O : Finset (ℕ × ℕ × Finset (Fin t))),
    OpenA n L pos → IsMarks L pos BL BR BX BY → Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O →
    (∀ Q F F' : Finset (AV t (n / 2)), IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' →
      Q ⊆ F → Q ⊆ F' → IsNew n L pos cL cR BL BR BX BY Q →
      NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F → NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F' →
      rootGroup Q F = rootGroup Q F')

/-- The non-root groups: two completions of a new face, both normal at it for the global rank, have the same group at every
vertex of the face. -/
def NonRootU : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Cstar : Fin t) (Aiv : ℕ × ℕ)
    (O : Finset (ℕ × ℕ × Finset (Fin t))),
    OpenA n L pos → IsMarks L pos BL BR BX BY → Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O →
    (∀ Q F F' : Finset (AV t (n / 2)), IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' →
      Q ⊆ F → Q ⊆ F' → IsNew n L pos cL cR BL BR BX BY Q →
      NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F → NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F' →
      ∀ q ∈ Q, groupAt Q F q = groupAt Q F' q)

theorem uglobal_of (hR : RootU) (hNR : NonRootU) : UGlobal := by
  intro n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q F F' hF hF' hQF hQF' hnew hN hN'
  exact c2_vertex (facet_face hF) (facet_face hF') hQF hQF'
    (hR n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q F F' hF hF' hQF hQF' hnew hN hN')
    (hNR n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q F F' hF hF' hQF hQF' hnew hN hN')

section CstarTop
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem rank_Cstar {Cstar : Fin t} (hE : Cstar ∈ setE L pos) (hm : Cstar ∈ BX ∨ Cstar ∈ BY) :
    rankOf L pos cL cR BL BR BX BY (some Cstar) {Cstar} = some (0, 0) := by
  unfold rankOf
  have h : ∃ C, C ∈ setE L pos ∧ ({Cstar} : Finset (Fin t)) = {C} := ⟨Cstar, hE, rfl⟩
  rw [dif_pos h]
  have hc : h.choose = Cstar := (Finset.singleton_injective h.choose_spec.2).symm
  rw [hc, if_pos hm]
  unfold evPos
  simp

theorem cstar_marked {Cstar : Fin t} {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))}
    (hB : IsMarks L pos BL BR BX BY) (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O) :
    Cstar ∈ setE L pos ∧ (Cstar ∈ BX ∨ Cstar ∈ BY) := by
  rcases hS with ⟨_, _, _, _, ⟨_, _, hCs, _, _⟩ | ⟨_, _, _, hCs, _, _⟩⟩ | ⟨_, _, _, _, hCs, _⟩
  · exact ⟨hB.2.2.2 hCs.1, Or.inr hCs.1⟩
  · exact ⟨hB.2.2.1 hCs.1, Or.inl hCs.1⟩
  · exact ⟨hB.2.2.2 hCs.1, Or.inr hCs.1⟩

theorem noLift_at_A {Cstar : Fin t} {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))}
    (hB : IsMarks L pos BL BR BX BY) (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O)
    {M : Finset (AV t (n / 2))} (hM : InH n L pos cL cR gX gY Cstar Aiv O M) (J : ℕ × ℕ) :
    ¬ LiftApplies L pos cL cR BL BR BX BY (some Cstar) M Aiv J := by
  obtain ⟨hE, hm⟩ := cstar_marked hB hS
  rintro ⟨a1, b1, ha1, _, hlt⟩
  rw [hM.2.2, rank_Cstar hE hm] at ha1
  simp only [Option.some.injEq] at ha1
  subst ha1
  unfold RankLt at hlt
  simp at hlt

end CstarTop

namespace Q19

open AST
open Classical

/-! ## Basic facts about faces (bridge layer, part 0) -/

theorem facet_face {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {F : Finset (AV t (n / 2))}
    (h : IsPieceFacet n L pos cL cR gX gY F) : IsAllocFace n L pos F := by
  have h1 := h.1
  simp only [piece, alloc, Finset.mem_filter] at h1
  exact h1.1.2

theorem iv_inj {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) {v u : AV t (n / 2)} (hv : v ∈ F) (hu : u ∈ F)
    (h : (lo v, hi v) = (lo u, hi u)) : v = u := by
  by_contra hne
  exact (hF.2 v hv u hu hne).1 h

theorem kinds (m a b : ℕ) (h : IsInterval m a b) :
    IsLeft a ∨ (¬ IsLeft a ∧ IsRight m b) ∨ IsBlock m a b := by
  unfold IsInterval at h
  unfold IsLeft IsRight IsBlock
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = m + 1
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem domX_sub {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)}
    (hv : ValidVertex n L pos v) : dom (fX v) ⊆ prim v := by
  obtain ⟨hI, -, hL, hR, hB, -, -⟩ := hv
  intro x hx
  rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
  · rw [(hL h).2.1] at hx; exact hx
  · rw [(hR h).2.1] at hx; exact absurd hx (Finset.notMem_empty x)
  · rw [(hB h).2.1] at hx; exact hx

theorem domY_sub {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)}
    (hv : ValidVertex n L pos v) : dom (fY v) ⊆ prim v := by
  obtain ⟨hI, -, hL, hR, hB, -, -⟩ := hv
  intro x hx
  rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
  · rw [(hL h).2.2] at hx; exact absurd hx (Finset.notMem_empty x)
  · rw [(hR h).2.2] at hx; exact hx
  · rw [(hB h).2.2] at hx; exact hx

theorem mem_dom {t : ℕ} {f : Fin t → Option Bool} {C : Fin t} (h : f C ≠ none) : C ∈ dom f := by
  unfold dom
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h⟩

theorem mem_resid {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (hI : I ≠ (0, m + 1)) {C : Fin t}
    (h : C ∈ resid F I) :
    (∃ w ∈ F, (lo w, hi w) = I ∧ C ∈ prim w) ∧ ∀ u ∈ F, Inside (lo u, hi u) I → C ∉ prim u := by
  unfold resid at h
  rw [if_neg hI, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_biUnion] at h
  obtain ⟨⟨w, hw, hC⟩, h2⟩ := h
  rw [Finset.mem_filter] at hw
  exact ⟨⟨w, hw.1, hw.2, hC⟩, fun u hu hin hCu => h2 ⟨u, Finset.mem_filter.2 ⟨hu, hin⟩, hCu⟩⟩

theorem vertex_ne_root {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)}
    (hv : ValidVertex n L pos v) : (lo v, hi v) ≠ (0, n / 2 + 1) := by
  have hI := hv.1
  unfold IsInterval at hI
  intro h
  simp only [Prod.mk.injEq] at h
  omega

theorem own_first_of {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (h1 : I.1 = 0) (h2 : 0 < I.2)
    (h3 : ∀ J ∈ ivs F, Inside J I → J.1 ≠ 0) : 0 ∈ ownCells F I := by
  unfold ownCells
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨by omega, h2⟩, ?_⟩
  intro J hJ hin hc
  exact h3 J hJ hin (by omega)

theorem own_last_of {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (h1 : I.2 = m + 1) (h2 : I.1 ≤ m)
    (h3 : ∀ J ∈ ivs F, Inside J I → J.2 ≠ m + 1) : m ∈ ownCells F I := by
  unfold ownCells
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨h2, by omega⟩, ?_⟩
  intro J hJ hin hc
  have hle : J.2 ≤ I.2 := hin.2.2
  exact h3 J hJ hin (by omega)

/-- Laminarity of the node family of a face. -/
def NodesLam {t m : ℕ} (F : Finset (AV t m)) : Prop :=
  (∀ J ∈ ivs F, IsInterval m J.1 J.2) ∧ (∀ I ∈ ivs F, ∀ J ∈ ivs F, I ≠ J → Lam I.1 I.2 J.1 J.2)

theorem nodesLam_of_face {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) : NodesLam F := by
  refine ⟨?_, ?_⟩
  · intro J hJ
    unfold ivs at hJ
    rw [Finset.mem_image] at hJ
    obtain ⟨v, hv, rfl⟩ := hJ
    exact (hF.1 v hv).1
  · intro I hI J hJ hne
    unfold ivs at hI hJ
    rw [Finset.mem_image] at hI hJ
    obtain ⟨v, hv, rfl⟩ := hI
    obtain ⟨u, hu, rfl⟩ := hJ
    have hvu : v ≠ u := by rintro rfl; exact hne rfl
    exact (hF.2 v hv u hu hvu).2.1

theorem mem_nodes {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (h : I ∈ nodes F) :
    I = (0, m + 1) ∨ I ∈ ivs F := by
  unfold nodes at h
  rw [Finset.mem_insert] at h
  exact h

theorem node_bounds {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I : ℕ × ℕ} (h : I ∈ nodes F) :
    I.1 < I.2 ∧ I.2 ≤ m + 1 := by
  rcases mem_nodes h with rfl | h
  · simp
  · have := hL.1 I h
    unfold IsInterval at this
    omega

/-- two nodes that both own cell `c` are equal. -/
theorem owner_unique {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I I' : ℕ × ℕ} (hI : I ∈ nodes F)
    (hI' : I' ∈ nodes F) {c : ℕ} (h : c ∈ ownCells F I) (h' : c ∈ ownCells F I') : I = I' := by
  unfold ownCells at h h'
  rw [Finset.mem_filter, Finset.mem_Ico] at h h'
  obtain ⟨⟨ha, hb⟩, hown⟩ := h
  obtain ⟨⟨ha', hb'⟩, hown'⟩ := h'
  by_contra hne
  have hb1 := node_bounds hL hI
  have hb2 := node_bounds hL hI'
  rcases mem_nodes hI with rfl | hIv <;> rcases mem_nodes hI' with rfl | hI'v
  · exact hne rfl
  · exact hown I' hI'v ⟨fun h => hne h.symm, by simp, by simpa using hb2.2⟩ ⟨ha', hb'⟩
  · exact hown' I hIv ⟨hne, by simp, by simpa using hb1.2⟩ ⟨ha, hb⟩
  · have hlam := hL.2 I hIv I' hI'v hne
    unfold Lam Perp AST.Sub at hlam
    rcases hlam with hp | hs | hs
    · omega
    · exact hown I' hI'v ⟨fun h => hne h.symm, hs.1, hs.2⟩ ⟨ha', hb'⟩
    · exact hown' I hIv ⟨hne, hs.1, hs.2⟩ ⟨ha, hb⟩

/-- From the tree of a facet (ClaimC1 (i)): the node labelled `λ_1` owns the first cell. -/
theorem lam1_owns_first {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F)
    (h1 : IsFirstUnit cL (resid F I)) : 0 ∈ ownCells F I := by
  obtain ⟨hiv, -, -, -, hT4, -, -, -, hT5, -, -, -, -⟩ := hT
  have hIn : I ∈ insert (0, n / 2 + 1) (ivs F) := hI
  obtain ⟨j, hj0, hj⟩ := h1
  have hI1 : I.1 = 0 := hT4 j I hIn hj.symm
  have hI2 : 0 < I.2 := by
    rcases mem_nodes hI with rfl | h
    · simp
    · have := hiv I h; unfold IsInterval at this; omega
  exact own_first_of hI1 hI2 (hT5 I hIn ⟨j, hj0, hj⟩)

theorem root_owns_first {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hP : (setP L pos).card = 0) :
    0 ∈ ownCells F (0, n / 2 + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hT5', -, -, -⟩ := hT
  exact own_first_of rfl (by simp) (fun J hJ _ => hT5' hP J hJ)

/-- From the tree of a facet: the node labelled `ρ_1` owns the last cell. -/
theorem rho1_owns_last {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F)
    (h1 : IsFirstUnit cR (resid F I)) : n / 2 ∈ ownCells F I := by
  obtain ⟨hiv, -, -, -, -, -, hT4r, -, -, -, hT5r, -, -⟩ := hT
  have hIn : I ∈ insert (0, n / 2 + 1) (ivs F) := hI
  obtain ⟨j, hj0, hj⟩ := h1
  have hI2 : I.2 = n / 2 + 1 := hT4r j I hIn hj.symm
  have hI1 : I.1 ≤ n / 2 := by
    rcases mem_nodes hI with rfl | h
    · simp
    · have := hiv I h; unfold IsInterval at this; omega
  exact own_last_of hI2 hI1 (hT5r I hIn ⟨j, hj0, hj⟩)

theorem root_owns_last {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hM : (setM L pos).card = 0) :
    n / 2 ∈ ownCells F (0, n / 2 + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hT5r', -⟩ := hT
  exact own_last_of rfl (by simp) (fun J hJ _ => hT5r' hM J hJ)

theorem rg_mem {t m : ℕ} {Q F : Finset (AV t m)} {v : AV t m} (hv : v ∈ rootGroup Q F) :
    v ∈ F ∧ v ∉ Q ∧ ∀ q ∈ Q, ¬ Sub (lo q) (hi q) (lo v) (hi v) := by
  unfold rootGroup at hv
  rw [Finset.mem_filter] at hv
  exact hv

/-- A cycle of the residual of a root-group vertex lies in no primary set of a vertex of `Q`. -/
theorem resid_rg_notin_Q {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) {C : Fin t}
    (hC : C ∈ resid F (lo v, hi v)) : ∀ q ∈ Q, C ∉ prim q := by
  obtain ⟨hvF, hvQ, hsub⟩ := rg_mem hv
  obtain ⟨⟨w, hwF, hwI, hCw⟩, hin⟩ := mem_resid (vertex_ne_root (hF.1 v hvF)) hC
  have hwv : w = v := iv_inj hF hwF hvF hwI
  subst hwv
  intro q hq hCq
  have hqF := hQF hq
  by_cases hqw : q = w
  · exact hvQ (hqw ▸ hq)
  obtain ⟨hneI, hlam, hperp, -, -, -, -⟩ := hF.2 w hvF q hqF (Ne.symm hqw)
  rcases hlam with hp | hs | hs
  · exact Finset.disjoint_left.1 (hperp hp) hCw hCq
  · exact hin q hqF ⟨fun h => hneI h.symm, hs.1, hs.2⟩ hCq
  · exact hsub q hq hs

theorem even_unmarked {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hnew : IsNew n L pos cL cR BL BR BX BY Q)
    {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) {C : Fin t} (hC : C ∈ resid F (lo v, hi v)) :
    C ∉ BX ∧ C ∉ BY := by
  have key := resid_rg_notin_Q hF hQF hv hC
  constructor
  · intro hB
    obtain ⟨q, hq, hf⟩ := hnew.2.2.1 C hB
    exact key q hq (domX_sub (hF.1 q (hQF hq)) (mem_dom hf))
  · intro hB
    obtain ⟨q, hq, hf⟩ := hnew.2.2.2 C hB
    exact key q hq (domY_sub (hF.1 q (hQF hq)) (mem_dom hf))

theorem rank_even_unmarked {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {C : Fin t} (hCE : C ∈ setE L pos) (hX : C ∉ BX) (hY : C ∉ BY) :
    rankOf L pos cL cR BL BR BX BY star {C} = some (2, evPos L pos star C) := by
  unfold rankOf
  have h : ∃ D, D ∈ setE L pos ∧ ({C} : Finset (Fin t)) = {D} := ⟨C, hCE, rfl⟩
  rw [dif_pos h]
  have hc : h.choose = C := (Finset.singleton_inj.1 h.choose_spec.2).symm
  rw [hc]
  simp [hX, hY]

theorem rg_even_rank {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hnew : IsNew n L pos cL cR BL BR BX BY Q)
    {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) {C : Fin t} (hCE : C ∈ setE L pos)
    (hC : resid F (lo v, hi v) = {C}) :
    rankOf L pos cL cR BL BR BX BY star (resid F (lo v, hi v)) = some (2, evPos L pos star C) := by
  have hm := even_unmarked hF hQF hnew hv (C := C) (by rw [hC]; exact Finset.mem_singleton_self C)
  rw [hC]
  exact rank_even_unmarked hCE hm.1 hm.2

/-! ## The normality conditions (H) and (P) at a group edge. -/

theorem normal_edge {t m : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F : Finset (AV t m)} (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {v : AV t m} (hvF : v ∈ F)
    (hvQ : v ∉ Q) {I : ℕ × ℕ} (hP : IsParent F I (lo v, hi v)) :
    (∀ a b, rankOf L pos cL cR BL BR BX BY star (resid F I) = some a →
      rankOf L pos cL cR BL BR BX BY star (resid F (lo v, hi v)) = some b → ¬ RankLt b a) ∧
    ((∃ C, C ∈ setE L pos ∧ resid F (lo v, hi v) = {C}) → slotOf F I (lo v, hi v) = pref F I) := by
  obtain ⟨hL, hPu⟩ := hN v hvF hvQ I hP
  refine ⟨fun a b ha hb hlt => hL ⟨a, b, ha, hb, hlt⟩, fun hC => ?_⟩
  by_contra hne
  exact hPu ⟨hC, hne⟩

/-! ## Slots (bridge layer, part 2): distinct children of a node occupy distinct slots, in reading order. -/

/-- The right end `J.2` of a child `J` of `I` is an own cell of `I` when some sibling lies to its right. -/
theorem child_end_own {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ}
    (hJ : IsParent F I J) (hb : J.2 < I.2) : J.2 ∈ ownCells F I := by
  obtain ⟨-, hJv, hJin, hmax⟩ := hJ
  have hJb := hL.1 J hJv
  unfold IsInterval at hJb
  unfold ownCells
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨by have := hJin.2.1; omega, hb⟩, ?_⟩
  intro K hK hKin hc
  by_cases hKJ : K = J
  · subst hKJ; omega
  have hlam := hL.2 J hJv K hK (Ne.symm hKJ)
  unfold Lam Perp AST.Sub at hlam
  rcases hlam with hp | hs | hs
  · omega
  · omega
  · exact hmax K hK ⟨Ne.symm hKJ, hs.1, hs.2⟩ hKin

theorem slot_lt_of_left {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J J' : ℕ × ℕ}
    (hJ : IsParent F I J) (hJ' : IsParent F I J') (hlt : J.2 < J'.1) : slotOf F I J < slotOf F I J' := by
  have hJ'b := hL.1 J' hJ'.2.1
  unfold IsInterval at hJ'b
  have hJb := hL.1 J hJ.2.1
  unfold IsInterval at hJb
  have hJ'in := hJ'.2.2.1
  have hown : J.2 ∈ ownCells F I := child_end_own hL hJ (by have := hJ'in.2.2; omega)
  unfold slotOf
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨J.2, Finset.mem_filter.2 ⟨hown, hlt⟩, ?_⟩
    rw [Finset.mem_filter]
    omega
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, by omega⟩

/-- Two distinct children of a node are disjoint (`Perp`). -/
theorem children_perp {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J J' : ℕ × ℕ}
    (hJ : IsParent F I J) (hJ' : IsParent F I J') (hne : J ≠ J') : J.2 < J'.1 ∨ J'.2 < J.1 := by
  have hlam := hL.2 J hJ.2.1 J' hJ'.2.1 hne
  rcases hlam with hp | hs | hs
  · exact hp
  · exact absurd hJ.2.2.1 (hJ'.2.2.2 J hJ.2.1 ⟨Ne.symm hne, hs.1, hs.2⟩)
  · exact absurd hJ'.2.2.1 (hJ.2.2.2 J' hJ'.2.1 ⟨hne, hs.1, hs.2⟩)

/-- A slot holds one child: two children of a node in the same slot are equal. -/
theorem slot_inj {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J J' : ℕ × ℕ}
    (hJ : IsParent F I J) (hJ' : IsParent F I J') (h : slotOf F I J = slotOf F I J') : J = J' := by
  by_contra hne
  rcases children_perp hL hJ hJ' hne with h1 | h1
  · have := slot_lt_of_left hL hJ hJ' h1; omega
  · have := slot_lt_of_left hL hJ' hJ h1; omega

/-- a child in slot `0` of a node that contains but does not own the first cell contains it. -/
theorem slot0_contains_first {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ}
    (hJ : IsParent F I J) (hI1 : I.1 = 0) (hno : 0 ∉ ownCells F I) (hs : slotOf F I J = 0) : J.1 = 0 := by
  have hIb := node_bounds hL hJ.1
  have hJb := hL.1 J hJ.2.1
  unfold IsInterval at hJb
  -- some vertex interval strictly inside `I` covers cell `0`
  have hex : ((ivs F).filter (fun K => Inside K I ∧ K.1 = 0)).Nonempty := by
    unfold ownCells at hno
    rw [Finset.mem_filter, Finset.mem_Ico] at hno
    push_neg at hno
    obtain ⟨K, hK, hKin, hK1, hK2⟩ := hno ⟨by omega, by omega⟩
    exact ⟨K, Finset.mem_filter.2 ⟨hK, hKin, by omega⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image _ (fun K : ℕ × ℕ => K.2) hex
  rw [Finset.mem_filter] at hKmem
  obtain ⟨hK, hKin, hK1⟩ := hKmem
  have hKb := hL.1 K hK
  unfold IsInterval at hKb
  by_contra hJ1
  by_cases hKJ : K = J
  · subst hKJ; exact hJ1 hK1
  have hlam := hL.2 K hK J hJ.2.1 hKJ
  unfold Lam Perp AST.Sub at hlam
  rcases hlam with hp | hs | hs
  · rcases hp with hp | hp
    · -- `K` lies left of `J`: the cell `K.2` is an own cell of `I` left of `J`
      have hown : K.2 ∈ ownCells F I := by
        unfold ownCells
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by have := hJ.2.2.1.2.2; omega⟩, ?_⟩
        intro K' hK' hK'in hc
        by_cases hKK : K' = K
        · subst hKK; omega
        have hl2 := hL.2 K hK K' hK' (Ne.symm hKK)
        unfold Lam Perp AST.Sub at hl2
        rcases hl2 with hp2 | hs2 | hs2
        · omega
        · omega
        · have := hKmax K' (Finset.mem_filter.2 ⟨hK', hK'in, by omega⟩)
          omega
      unfold slotOf at hs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hs
      exact hs hown hp
    · omega
  · exact hJ.2.2.2 K hK ⟨Ne.symm hKJ, hs.1, hs.2⟩ hKin
  · omega

/-! ## Parents and children in the tree of a face (bridge layer, part 3). -/

theorem root_mem_nodes {t m : ℕ} (F : Finset (AV t m)) : (0, m + 1) ∈ nodes F := by
  unfold nodes
  exact Finset.mem_insert_self _ _

theorem inside_root {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {J : ℕ × ℕ} (hJ : J ∈ ivs F) :
    Inside J (0, m + 1) := by
  have h := hL.1 J hJ
  unfold IsInterval at h
  refine ⟨?_, Nat.zero_le _, h.2.1⟩
  intro he
  rw [he] at h
  exact h.2.2 ⟨rfl, rfl⟩

theorem exists_child {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ} (hI : I ∈ nodes F)
    (hJ : J ∈ ivs F) (hin : Inside J I) : ∃ K, IsParent F I K ∧ K.1 ≤ J.1 ∧ J.2 ≤ K.2 := by
  have hne : ((ivs F).filter (fun K => Inside K I ∧ K.1 ≤ J.1 ∧ J.2 ≤ K.2)).Nonempty :=
    ⟨J, Finset.mem_filter.2 ⟨hJ, hin, le_refl _, le_refl _⟩⟩
  obtain ⟨K, hKS, hmax⟩ := Finset.exists_max_image _ (fun K : ℕ × ℕ => K.2 - K.1) hne
  rw [Finset.mem_filter] at hKS
  obtain ⟨hK, hKI, hK1, hK2⟩ := hKS
  refine ⟨K, ⟨hI, hK, hKI, ?_⟩, hK1, hK2⟩
  intro K' hK' hKK' hK'I
  obtain ⟨hne', h1, h2⟩ := hKK'
  have hm : K'.2 - K'.1 ≤ K.2 - K.1 := hmax K' (Finset.mem_filter.2 ⟨hK', hK'I, by omega, by omega⟩)
  have hKb := hL.1 K hK
  have hK'b := hL.1 K' hK'
  unfold IsInterval at hKb hK'b
  exact hne' (Prod.ext (by omega) (by omega))

theorem parent_exists {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {J : ℕ × ℕ} (hJ : J ∈ ivs F) :
    ∃ I, IsParent F I J := by
  have hne : ((nodes F).filter (fun I => Inside J I)).Nonempty :=
    ⟨(0, m + 1), Finset.mem_filter.2 ⟨root_mem_nodes F, inside_root hL hJ⟩⟩
  obtain ⟨I, hIS, hmin⟩ := Finset.exists_min_image _ (fun I : ℕ × ℕ => I.2 - I.1) hne
  rw [Finset.mem_filter] at hIS
  obtain ⟨hI, hJI⟩ := hIS
  refine ⟨I, hI, hJ, hJI, ?_⟩
  intro K hK hJK hKI
  have hKn : K ∈ nodes F := by unfold nodes; exact Finset.mem_insert_of_mem hK
  have hm : I.2 - I.1 ≤ K.2 - K.1 := hmin K (Finset.mem_filter.2 ⟨hKn, hJK⟩)
  have hKb := hL.1 K hK
  unfold IsInterval at hKb
  obtain ⟨hne', h1, h2⟩ := hKI
  exact hne' (Prod.ext (by omega) (by omega))

theorem parent_unique {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I I' J : ℕ × ℕ}
    (hP : IsParent F I J) (hP' : IsParent F I' J) : I = I' := by
  obtain ⟨hI, hJ, hJI, hmax⟩ := hP
  obtain ⟨hI', -, hJI', hmax'⟩ := hP'
  have hJb := hL.1 J hJ
  unfold IsInterval at hJb
  by_contra hne
  rcases mem_nodes hI with rfl | hIv <;> rcases mem_nodes hI' with rfl | hI'v
  · exact hne rfl
  · exact hmax I' hI'v hJI' (inside_root hL hI'v)
  · exact hmax' I hIv hJI (inside_root hL hIv)
  · have hlam := hL.2 I hIv I' hI'v hne
    have a1 := hJI.2.1
    have a2 := hJI.2.2
    have b1 := hJI'.2.1
    have b2 := hJI'.2.2
    unfold Lam Perp AST.Sub at hlam
    rcases hlam with hp | hs | hs
    · omega
    · exact hmax I' hI'v hJI' ⟨fun h => hne h.symm, hs.1, hs.2⟩
    · exact hmax' I hIv hJI ⟨hne, hs.1, hs.2⟩

/-- The parent of a root-group vertex is the root or a root-group vertex. -/
theorem rg_parent {t m : ℕ} {Q F : Finset (AV t m)} {v : AV t m} (hv : v ∈ rootGroup Q F)
    {I : ℕ × ℕ} (hP : IsParent F I (lo v, hi v)) :
    I = (0, m + 1) ∨ ∃ u ∈ rootGroup Q F, (lo u, hi u) = I := by
  obtain ⟨hvF, hvQ, hsub⟩ := rg_mem hv
  rcases mem_nodes hP.1 with h | h
  · exact Or.inl h
  right
  unfold ivs at h
  rw [Finset.mem_image] at h
  obtain ⟨u, huF, rfl⟩ := h
  obtain ⟨-, -, hin, -⟩ := hP
  obtain ⟨-, h1, h2⟩ := hin
  refine ⟨u, ?_, rfl⟩
  unfold rootGroup
  rw [Finset.mem_filter]
  refine ⟨huF, ?_, ?_⟩
  · intro huQ
    exact hsub u huQ ⟨h1, h2⟩
  · intro q hq hs
    unfold AST.Sub at hs
    obtain ⟨s1, s2⟩ := hs
    simp only at h1 h2
    exact hsub q hq ⟨by omega, by omega⟩

/-! ## The convention bridge: in the tree of a face, `kids` of the leaf convention equals `width + 1` of the cell
convention (a node with `s` own cells has `s + 1` children). -/

theorem kids_core {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I : ℕ × ℕ} (hI : I ∈ nodes F)
    (ch : Finset (ℕ × ℕ)) (UL : Finset ℕ)
    (hch : ∀ J, J ∈ ch ↔ J ∈ ivs F ∧ Inside J I ∧ ∀ K ∈ ivs F, Inside J K → ¬ Inside K I)
    (hUL : ∀ x, x ∈ UL ↔ x ∈ Finset.Icc I.1 I.2 ∧ ∀ J ∈ ivs F, Inside J I → ¬ (J.1 ≤ x ∧ x ≤ J.2)) :
    ch.card + UL.card = width F I + 1 := by
  obtain ⟨hIb1, hIb2⟩ := node_bounds hL hI
  have hchP : ∀ J, J ∈ ch ↔ IsParent F I J := by
    intro J
    rw [hch J]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨hI, a, b, c⟩
    · rintro ⟨-, a, b, c⟩; exact ⟨a, b, c⟩
  have hW : ∀ c, c ∈ ownCells F I ↔ (I.1 ≤ c ∧ c < I.2) ∧ ∀ J ∈ ivs F, Inside J I → ¬ (J.1 ≤ c ∧ c < J.2) := by
    intro c
    unfold ownCells
    rw [Finset.mem_filter, Finset.mem_Ico]
  -- children with the same right end are equal
  have hch_inj : ∀ J ∈ ch, ∀ J' ∈ ch, J.2 = J'.2 → J = J' := by
    intro J hJ J' hJ' he
    rw [hchP] at hJ hJ'
    by_contra hne
    have hJb := hL.1 J hJ.2.1
    have hJ'b := hL.1 J' hJ'.2.1
    unfold IsInterval at hJb hJ'b
    rcases children_perp hL hJ hJ' hne with h | h <;> omega
  set A := UL.filter (fun x => x < I.2) with hA
  set B := (ch.filter (fun J => J.2 < I.2)).image Prod.snd with hB
  have hWAB : ownCells F I = A ∪ B := by
    ext c
    rw [hW, Finset.mem_union, hA, hB, Finset.mem_filter, Finset.mem_image, hUL, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hown⟩
      by_cases hcov : ∃ J ∈ ivs F, Inside J I ∧ J.1 ≤ c ∧ c ≤ J.2
      · right
        obtain ⟨J, hJ, hJI, hJ1, hJ2⟩ := hcov
        obtain ⟨K, hK, hK1, hK2⟩ := exists_child hL hI hJ hJI
        have hc : c = K.2 := by
          by_contra hne
          exact hown K hK.2.1 hK.2.2.1 ⟨by omega, by omega⟩
        refine ⟨K, Finset.mem_filter.2 ⟨(hchP K).2 hK, by omega⟩, hc.symm⟩
      · left
        push_neg at hcov
        refine ⟨⟨⟨h1, by omega⟩, ?_⟩, h2⟩
        intro J hJ hJI hc
        exact absurd hc.2 (not_le.2 (hcov J hJ hJI hc.1))
    · rintro (⟨⟨⟨h1, h2⟩, hun⟩, h3⟩ | ⟨K, hK, rfl⟩)
      · refine ⟨⟨h1, h3⟩, ?_⟩
        intro J hJ hJI hc
        exact hun J hJ hJI ⟨hc.1, le_of_lt hc.2⟩
      · rw [Finset.mem_filter] at hK
        have hKP := (hchP K).1 hK.1
        have hown := child_end_own hL hKP hK.2
        rw [hW] at hown
        exact hown
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c hcA hcB
    rw [hA, Finset.mem_filter, hUL] at hcA
    rw [hB, Finset.mem_image] at hcB
    obtain ⟨K, hK, rfl⟩ := hcB
    rw [Finset.mem_filter] at hK
    have hKP := (hchP K).1 hK.1
    have hKb := hL.1 K hKP.2.1
    unfold IsInterval at hKb
    exact hcA.1.2 K hKP.2.1 hKP.2.2.1 ⟨by omega, le_refl _⟩
  have hcardB : B.card = (ch.filter (fun J => J.2 < I.2)).card := by
    rw [hB]
    apply Finset.card_image_of_injOn
    intro J hJ J' hJ' he
    exact hch_inj J (Finset.mem_of_mem_filter J hJ) J' (Finset.mem_of_mem_filter J' hJ') he
  have hwidth : width F I = A.card + (ch.filter (fun J => J.2 < I.2)).card := by
    unfold width
    rw [hWAB, Finset.card_union_of_disjoint hdisj, hcardB]
  have hsplitU : A.card + (UL.filter (fun x => ¬ x < I.2)).card = UL.card := by
    rw [hA]; exact Finset.card_filter_add_card_filter_not _
  have hsplitC : (ch.filter (fun J : ℕ × ℕ => J.2 < I.2)).card + (ch.filter (fun J : ℕ × ℕ => ¬ J.2 < I.2)).card
      = ch.card := Finset.card_filter_add_card_filter_not _
  have hone : (UL.filter (fun x => ¬ x < I.2)).card + (ch.filter (fun J : ℕ × ℕ => ¬ J.2 < I.2)).card = 1 := by
    by_cases hcov : ∃ J ∈ ivs F, Inside J I ∧ J.1 ≤ I.2 ∧ I.2 ≤ J.2
    · obtain ⟨J, hJ, hJI, hJ1, hJ2⟩ := hcov
      obtain ⟨K, hK, hK1, hK2⟩ := exists_child hL hI hJ hJI
      have hKe : K.2 = I.2 := by have := hK.2.2.1.2.2; omega
      have h0 : UL.filter (fun x => ¬ x < I.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hxl
        rw [hUL, Finset.mem_Icc] at hx
        have hxe : x = I.2 := by omega
        exact hx.2 K hK.2.1 hK.2.2.1 ⟨by have := hL.1 K hK.2.1; unfold IsInterval at this; omega, by omega⟩
      have h1 : ch.filter (fun J : ℕ × ℕ => ¬ J.2 < I.2) = {K} := by
        ext J
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hJc, hJl⟩
          have hJP := (hchP J).1 hJc
          have hJe : J.2 = I.2 := by have := hJP.2.2.1.2.2; omega
          exact hch_inj J hJc K ((hchP K).2 hK) (by omega)
        · intro hJK
          rw [hJK]
          exact ⟨(hchP K).2 hK, by omega⟩
      rw [h0, h1, Finset.card_empty, Finset.card_singleton]
    · push_neg at hcov
      have h0 : UL.filter (fun x => ¬ x < I.2) = {I.2} := by
        ext x
        rw [Finset.mem_filter, Finset.mem_singleton, hUL, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨-, h2⟩, -⟩, h3⟩; omega
        · rintro rfl
          refine ⟨⟨⟨by omega, le_refl _⟩, ?_⟩, lt_irrefl _⟩
          intro J hJ hJI hc
          exact absurd hc.2 (not_le.2 (hcov J hJ hJI hc.1))
      have h1 : ch.filter (fun J : ℕ × ℕ => ¬ J.2 < I.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro J hJc hJl
        have hJP := (hchP J).1 hJc
        have hJb := hL.1 J hJP.2.1
        unfold IsInterval at hJb
        have := hcov J hJP.2.1 hJP.2.2.1 (by have := hJP.2.2.1.2.2; omega)
        have := hJP.2.2.1.2.2
        omega
      rw [h0, h1, Finset.card_empty, Finset.card_singleton]
  omega

theorem kids_eq_width {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I : ℕ × ℕ} (hI : I ∈ nodes F) :
    kids (ivs F) I = width F I + 1 := by
  unfold kids
  apply kids_core hL hI
  · intro J
    simp only [Finset.mem_filter]
  · intro x
    simp only [Finset.mem_filter]

/-- The bridge with ClaimC1 (i): in the tree of a facet a node labelled `U` has `a(U)` own cells. -/
theorem width_eq_adj {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F) :
    width F I = adj n L pos cL cR (resid F I) := by
  have h := hT.2.2.2.1 I hI
  rw [kids_eq_width hL hI] at h
  omega

theorem dom_mono {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) {i j : Fin ((S.card + 1) / 2)} (h : i ≤ j) :
    dom (c.mem i) ⊆ dom (c.mem j) := by
  intro C hC
  have hC' : c.mem i C ≠ none := by
    unfold dom at hC; rw [Finset.mem_filter] at hC; exact hC.2
  apply mem_dom
  rw [c.mono i j h C hC']
  exact hC'

theorem unitOf_sub_dom {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) :
    unitOf c j ⊆ dom (c.mem j) := by
  unfold unitOf
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.sdiff_subset

theorem unitOf_sub_S {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) :
    unitOf c j ⊆ S :=
  (unitOf_sub_dom c j).trans (c.dom_sub j)

theorem unitOf_succ {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) (h0 : j.val ≠ 0) :
    unitOf c j = dom (c.mem j) \ dom (c.mem ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) := by
  unfold unitOf
  rw [if_neg h0]

theorem unitOf_nonempty {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) :
    (unitOf c j).Nonempty := by
  by_cases h0 : j.val = 0
  · have : unitOf c j = dom (c.mem j) := by unfold unitOf; rw [if_pos h0]
    rw [this, ← Finset.card_pos, c.card_dom j]
    omega
  · rw [unitOf_succ c j h0, Finset.nonempty_iff_ne_empty]
    intro he
    rw [Finset.sdiff_eq_empty_iff_subset] at he
    have h1 := Finset.card_le_card he
    rw [c.card_dom, c.card_dom] at h1
    have h2 : (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ : Fin ((S.card + 1) / 2)).val = j.val - 1 := rfl
    rw [h2] at h1
    omega

theorem unitOf_disj_aux {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) {i j : Fin ((S.card + 1) / 2)} (hlt : i < j)
    (h : unitOf c i = unitOf c j) : False := by
  have h0 : j.val ≠ 0 := by have : i.val < j.val := hlt; omega
  obtain ⟨C, hC⟩ := unitOf_nonempty c i
  have hCj : C ∈ unitOf c j := h ▸ hC
  rw [unitOf_succ c j h0, Finset.mem_sdiff] at hCj
  have hle : i ≤ (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ : Fin ((S.card + 1) / 2)) := by
    show i.val ≤ j.val - 1
    have : i.val < j.val := hlt
    omega
  exact hCj.2 (dom_mono c hle (unitOf_sub_dom c i hC))

theorem unitOf_inj {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) {i j : Fin ((S.card + 1) / 2)}
    (h : unitOf c i = unitOf c j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact unitOf_disj_aux c hlt h
  · exact unitOf_disj_aux c hlt h.symm

theorem P_E_disj {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {C : Fin t} (hP : C ∈ setP L pos)
    (hE : C ∈ setE L pos) : False := by
  unfold setP setE IsP IsE at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hE
  omega

theorem M_E_disj {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {C : Fin t} (hM : C ∈ setM L pos)
    (hE : C ∈ setE L pos) : False := by
  unfold setM setE IsM IsE at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM hE
  rw [hM.1] at hE
  exact Bool.false_ne_true hE.1

theorem P_M_disj {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {C : Fin t} (hP : C ∈ setP L pos)
    (hM : C ∈ setM L pos) : False := by
  unfold setP setM IsP IsM at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hM
  rw [hP.1] at hM
  exact Bool.false_ne_true hM.1.symm

theorem rank_left {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    (j : Fin (((setP L pos).card + 1) / 2))
    (hk : ¬ ∀ i, j.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL) :
    rankOf L pos cL cR BL BR BX BY star (unitOf cL j) = some (3, ((setP L pos).card + 1) / 2 - j.val) := by
  unfold rankOf
  have h1 : ¬ ∃ C, C ∈ setE L pos ∧ unitOf cL j = {C} := by
    rintro ⟨C, hCE, hC⟩
    have : C ∈ unitOf cL j := by rw [hC]; exact Finset.mem_singleton_self C
    exact P_E_disj (unitOf_sub_S cL j this) hCE
  rw [dif_neg h1]
  have h2 : ∃ j', unitOf cL j' = unitOf cL j := ⟨j, rfl⟩
  rw [dif_pos h2]
  have hc : h2.choose = j := unitOf_inj cL h2.choose_spec
  rw [hc, if_neg hk]

theorem rank_right {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    (j : Fin (((setM L pos).card + 1) / 2))
    (hk : ¬ ∀ i, j.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR) :
    rankOf L pos cL cR BL BR BX BY star (unitOf cR j) =
      some (3, ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) := by
  unfold rankOf
  have h1 : ¬ ∃ C, C ∈ setE L pos ∧ unitOf cR j = {C} := by
    rintro ⟨C, hCE, hC⟩
    have : C ∈ unitOf cR j := by rw [hC]; exact Finset.mem_singleton_self C
    exact M_E_disj (unitOf_sub_S cR j this) hCE
  rw [dif_neg h1]
  have h1' : ¬ ∃ j', unitOf cL j' = unitOf cR j := by
    rintro ⟨j', hj'⟩
    obtain ⟨C, hC⟩ := unitOf_nonempty cR j
    have hC' : C ∈ unitOf cL j' := by rw [hj']; exact hC
    exact P_M_disj (unitOf_sub_S cL j' hC') (unitOf_sub_S cR j hC)
  rw [dif_neg h1']
  have h2 : ∃ j', unitOf cR j' = unitOf cR j := ⟨j, rfl⟩
  rw [dif_pos h2]
  have hc : h2.choose = j := unitOf_inj cR h2.choose_spec
  rw [hc, if_neg hk]

/-- the root and the intervals of the root-group vertices. -/
def GNode {t m : ℕ} (Q F : Finset (AV t m)) (I : ℕ × ℕ) : Prop :=
  I = (0, m + 1) ∨ ∃ u ∈ rootGroup Q F, (lo u, hi u) = I

theorem mem_ivs {t m : ℕ} {F : Finset (AV t m)} {u : AV t m} (hu : u ∈ F) : (lo u, hi u) ∈ ivs F := by
  unfold ivs
  exact Finset.mem_image_of_mem _ hu

/-- The label of a group node is disjoint from the primary sets of the vertices of `Q`. -/
theorem gnode_disj {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {I : ℕ × ℕ} (hI : GNode Q F I) :
    ∀ C ∈ resid F I, ∀ q ∈ Q, C ∉ prim q := by
  intro C hC
  rcases hI with rfl | ⟨u, hu, rfl⟩
  · unfold resid at hC
    rw [if_pos rfl, Finset.mem_sdiff, Finset.mem_biUnion] at hC
    intro q hq hCq
    exact hC.2 ⟨q, Finset.mem_filter.2 ⟨hQF hq, inside_root (nodesLam_of_face hF) (mem_ivs (hQF hq))⟩, hCq⟩
  · exact resid_rg_notin_Q hF hQF hu hC

theorem gnode_left_unmarked {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I : ℕ × ℕ}
    (hI : GNode Q F I) {j : Fin (((setP L pos).card + 1) / 2)} (hj : resid F I = unitOf cL j) :
    ¬ ∀ i, j.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL := by
  intro hall
  have hjl := j.isLt
  have hBL := hall (((setP L pos).card + 1) / 2 - 1) (by omega) (by omega)
  obtain ⟨hk, q, hq, -, hfq⟩ := hnew.1 _ hBL
  obtain ⟨C, hC⟩ := unitOf_nonempty cL j
  have hle : j ≤ (⟨((setP L pos).card + 1) / 2 - 1, hk⟩ : Fin (((setP L pos).card + 1) / 2)) := by
    show j.val ≤ ((setP L pos).card + 1) / 2 - 1
    omega
  have hCd := dom_mono cL hle (unitOf_sub_dom cL j hC)
  have hCm : cL.mem ⟨((setP L pos).card + 1) / 2 - 1, hk⟩ C ≠ none := by
    unfold dom at hCd; rw [Finset.mem_filter] at hCd; exact hCd.2
  rw [← hfq] at hCm
  unfold restr at hCm
  split_ifs at hCm with hCP
  · exact gnode_disj hF hQF hI C (by rw [hj]; exact hC) q hq (domX_sub (hF.1 q (hQF hq)) (mem_dom hCm))
  · exact hCm rfl

theorem gnode_right_unmarked {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I : ℕ × ℕ}
    (hI : GNode Q F I) {j : Fin (((setM L pos).card + 1) / 2)} (hj : resid F I = unitOf cR j) :
    ¬ ∀ i, j.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR := by
  intro hall
  have hjl := j.isLt
  have hBR := hall (((setM L pos).card + 1) / 2 - 1) (by omega) (by omega)
  obtain ⟨hk, q, hq, -, hfq⟩ := hnew.2.1 _ hBR
  obtain ⟨C, hC⟩ := unitOf_nonempty cR j
  have hle : j ≤ (⟨((setM L pos).card + 1) / 2 - 1, hk⟩ : Fin (((setM L pos).card + 1) / 2)) := by
    show j.val ≤ ((setM L pos).card + 1) / 2 - 1
    omega
  have hCd := dom_mono cR hle (unitOf_sub_dom cR j hC)
  have hCm : cR.mem ⟨((setM L pos).card + 1) / 2 - 1, hk⟩ C ≠ none := by
    unfold dom at hCd; rw [Finset.mem_filter] at hCd; exact hCd.2
  rw [← hfq] at hCm
  unfold restr at hCm
  split_ifs at hCm with hCM
  · exact gnode_disj hF hQF hI C (by rw [hj]; exact hC) q hq (domY_sub (hF.1 q (hQF hq)) (mem_dom hCm))
  · exact hCm rfl

theorem gnode_even_rank {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I : ℕ × ℕ}
    (hI : GNode Q F I) {C : Fin t} (hCE : C ∈ setE L pos) (hC : resid F I = {C}) :
    rankOf L pos cL cR BL BR BX BY star (resid F I) = some (2, evPos L pos star C) := by
  have hd := gnode_disj hF hQF hI C (by rw [hC]; exact Finset.mem_singleton_self C)
  have hX : C ∉ BX := by
    intro hB
    obtain ⟨q, hq, hf⟩ := hnew.2.2.1 C hB
    exact hd q hq (domX_sub (hF.1 q (hQF hq)) (mem_dom hf))
  have hY : C ∉ BY := by
    intro hB
    obtain ⟨q, hq, hf⟩ := hnew.2.2.2 C hB
    exact hd q hq (domY_sub (hF.1 q (hQF hq)) (mem_dom hf))
  rw [hC]
  exact rank_even_unmarked hCE hX hY

/-- class 3. -/
theorem gnode_left_rank {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I : ℕ × ℕ}
    (hI : GNode Q F I) {j : Fin (((setP L pos).card + 1) / 2)} (hj : resid F I = unitOf cL j) :
    rankOf L pos cL cR BL BR BX BY star (resid F I) = some (3, ((setP L pos).card + 1) / 2 - j.val) := by
  rw [hj]
  exact rank_left j (gnode_left_unmarked hF hQF hnew hI hj)

/-- class 3. -/
theorem gnode_right_rank {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I : ℕ × ℕ}
    (hI : GNode Q F I) {j : Fin (((setM L pos).card + 1) / 2)} (hj : resid F I = unitOf cR j) :
    rankOf L pos cL cR BL BR BX BY star (resid F I) =
      some (3, ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) := by
  rw [hj]
  exact rank_right j (gnode_right_unmarked hF hQF hnew hI hj)

theorem node_label_cases {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F)
    (hroot : I ≠ (0, n / 2 + 1) ∨ setN L pos = ∅) :
    (∃ j, resid F I = unitOf cL j) ∨ (∃ j, resid F I = unitOf cR j) ∨
      (∃ C, C ∈ setE L pos ∧ resid F I = {C}) := by
  obtain ⟨-, -, hbij, -, -, -, -, -, -, -, -, -, hT6⟩ := hT
  have hlab : resid F I ∈ labels L pos cL cR := hbij.mapsTo hI
  have hord : resid F I ∈ ordUnits L pos cL cR := by
    unfold labels at hlab
    split_ifs at hlab with hN
    · exact hlab
    · rw [Finset.mem_insert] at hlab
      rcases hlab with hg | ho
      · exfalso
        have hroot' : (0, n / 2 + 1) ∈ (↑(insert (0, n / 2 + 1) (ivs F)) : Set (ℕ × ℕ)) := by
          simp
        have heq : I = (0, n / 2 + 1) := hbij.injOn hI hroot' (by rw [hg, hT6 hN])
        rcases hroot with h | h
        · exact h heq
        · exact hN h
      · exact ho
  unfold ordUnits at hord
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image] at hord
  rcases hord with (⟨j, -, hj⟩ | ⟨j, -, hj⟩) | ⟨C, hC, hj⟩
  · exact Or.inl ⟨j, hj.symm⟩
  · exact Or.inr (Or.inl ⟨j, hj.symm⟩)
  · exact Or.inr (Or.inr ⟨C, hC, hj.symm⟩)

/-! ## Ancestry inside the tree of a face, and rank monotonicity down the group tree. -/

/-- The parent of a vertex interval `J` lying strictly inside a node `X` is `X` itself or lies strictly inside `X`. -/
theorem parent_sub {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {p J X : ℕ × ℕ} (hP : IsParent F p J)
    (hX : X ∈ nodes F) (hJX : Inside J X) : p = X ∨ Inside p X := by
  obtain ⟨hp, hJ, hJp, hmax⟩ := hP
  have hJb := hL.1 J hJ
  unfold IsInterval at hJb
  by_cases hpX : p = X
  · exact Or.inl hpX
  right
  rcases mem_nodes hX with rfl | hXv
  · rcases mem_nodes hp with rfl | hpv
    · exact absurd rfl hpX
    · exact inside_root hL hpv
  · rcases mem_nodes hp with rfl | hpv
    · exact (hmax X hXv hJX (inside_root hL hXv)).elim
    · have hlam := hL.2 p hpv X hXv hpX
      have a1 := hJp.2.1
      have a2 := hJp.2.2
      have b1 := hJX.2.1
      have b2 := hJX.2.2
      unfold Lam Perp AST.Sub at hlam
      rcases hlam with hp' | hs | hs
      · omega
      · exact (hmax X hXv hJX ⟨fun h => hpX h.symm, hs.1, hs.2⟩).elim
      · exact ⟨hpX, hs.1, hs.2⟩

/-- A node strictly inside a node is a vertex interval (not the root). -/
theorem inside_node_ivs {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {X Y : ℕ × ℕ} (hX : X ∈ nodes F)
    (hXY : Inside X Y) (hY : Y ∈ nodes F) : X ∈ ivs F := by
  rcases mem_nodes hX with rfl | h
  · have hb := node_bounds hL hY
    obtain ⟨hne, h1, h2⟩ := hXY
    have h1' : Y.1 ≤ 0 := h1
    have h2' : m + 1 ≤ Y.2 := h2
    exact absurd (Prod.ext (show (0:ℕ) = Y.1 by omega) (show m + 1 = Y.2 by omega)) hne
  · exact h

theorem rank_trans {a b c : ℕ × ℕ} (h1 : ¬ RankLt c a) (h2 : ¬ RankLt b c) : ¬ RankLt b a := by
  unfold RankLt at *
  omega

theorem inside_len {J I : ℕ × ℕ} (h : Inside J I) (hJ : J.1 < J.2) : J.2 - J.1 < I.2 - I.1 := by
  obtain ⟨hne, h1, h2⟩ := h
  by_contra hc
  exact hne (Prod.ext (by omega) (by omega))

theorem gnode_rank_some {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I : ℕ × ℕ} (hI : GNode Q F I)
    (hroot : I ≠ (0, n / 2 + 1) ∨ setN L pos = ∅) :
    ∃ r, rankOf L pos cL cR BL BR BX BY star (resid F I) = some r ∧ (r.1 = 2 ∨ r.1 = 3) := by
  have hIn : I ∈ nodes F := by
    rcases hI with rfl | ⟨u, hu, rfl⟩
    · exact root_mem_nodes F
    · unfold nodes; exact Finset.mem_insert_of_mem (mem_ivs (rg_mem hu).1)
  rcases node_label_cases hT hIn hroot with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC, hj⟩
  · exact ⟨_, gnode_left_rank hF hQF hnew hI hj, Or.inr rfl⟩
  · exact ⟨_, gnode_right_rank hF hQF hnew hI hj, Or.inr rfl⟩
  · exact ⟨_, gnode_even_rank hF hQF hnew hI hC hj, Or.inl rfl⟩

/-- ranks do not decrease down the group tree.  If `u` is a group node with a ranked label and the root-group vertex
`v` lies strictly inside `u`, then the rank of `v` is not below the rank of `u` (normality (H) along the group path). -/
theorem mono_aux {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {U : ℕ × ℕ} (hU : U ∈ nodes F) {a : ℕ × ℕ} (ha : rankOf L pos cL cR BL BR BX BY star (resid F U) = some a) :
    ∀ k, ∀ v ∈ rootGroup Q F, (n / 2 + 1) - (hi v - lo v) = k → Inside (lo v, hi v) U →
      ∀ b, rankOf L pos cL cR BL BR BX BY star (resid F (lo v, hi v)) = some b → ¬ RankLt b a := by
  have hL := nodesLam_of_face hF
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv hk hvU b hb
    obtain ⟨hvF, hvQ, -⟩ := rg_mem hv
    obtain ⟨p, hp⟩ := parent_exists hL (mem_ivs hvF)
    rcases parent_sub hL hp hU hvU with rfl | hpU
    · exact (normal_edge hN hvF hvQ hp).1 a b ha hb
    · rcases rg_parent hv hp with rfl | ⟨w, hw, hwp⟩
      · -- the root lies strictly inside a node: impossible
        have hb := node_bounds hL hU
        obtain ⟨hne, h1, h2⟩ := hpU
        have h1' : U.1 ≤ 0 := h1
        have h2' : n / 2 + 1 ≤ U.2 := h2
        exact absurd (Prod.ext (show (0:ℕ) = U.1 by omega) (show n / 2 + 1 = U.2 by omega)) hne
      · subst hwp
        have hwG : GNode Q F (lo w, hi w) := Or.inr ⟨w, hw, rfl⟩
        have hwne : (lo w, hi w) ≠ (0, n / 2 + 1) := vertex_ne_root (hF.1 w (rg_mem hw).1)
        obtain ⟨c, hc, -⟩ := gnode_rank_some hF hT hQF hnew hwG (Or.inl hwne)
        have hvb := (hF.1 v hvF).1
        unfold IsInterval at hvb
        have hlen : hi v - lo v < hi w - lo w := inside_len hp.2.2.1 hvb.1
        have hwb := (hF.1 w (rg_mem hw).1).1
        unfold IsInterval at hwb
        have h1 : ¬ RankLt c a :=
          ih ((n / 2 + 1) - (hi w - lo w)) (by omega) w hw rfl hpU c hc
        have h2 : ¬ RankLt b c := (normal_edge hN hvF hvQ hp).1 c b hc hb
        exact rank_trans h1 h2

theorem mono {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {U : ℕ × ℕ} (hU : U ∈ nodes F) {a : ℕ × ℕ} (ha : rankOf L pos cL cR BL BR BX BY star (resid F U) = some a)
    {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) (hvU : Inside (lo v, hi v) U) {b : ℕ × ℕ}
    (hb : rankOf L pos cL cR BL BR BX BY star (resid F (lo v, hi v)) = some b) : ¬ RankLt b a :=
  mono_aux hF hT hQF hnew hN hU ha _ v hv rfl hvU b hb

theorem S2_root_least {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hne : setN L pos = ∅) :
    ∃ a, rankOf L pos cL cR BL BR BX BY star (resid F (0, n / 2 + 1)) = some a ∧
      ∀ v ∈ rootGroup Q F, ∀ b, rankOf L pos cL cR BL BR BX BY star (resid F (lo v, hi v)) = some b →
        ¬ RankLt b a := by
  obtain ⟨a, ha, -⟩ := gnode_rank_some hF hT hQF hnew (Or.inl rfl) (Or.inr hne)
  refine ⟨a, ha, fun v hv b hb => ?_⟩
  exact mono hF hT hQF hnew hN (root_mem_nodes F) ha hv
    (inside_root (nodesLam_of_face hF) (mem_ivs (rg_mem hv).1)) hb

theorem S2_no_even_below_unit {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {U : ℕ × ℕ} (hU : GNode Q F U)
    (hUu : (∃ j, resid F U = unitOf cL j) ∨ (∃ j, resid F U = unitOf cR j))
    {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) (hvU : Inside (lo v, hi v) U)
    {C : Fin t} (hCE : C ∈ setE L pos) (hC : resid F (lo v, hi v) = {C}) : False := by
  have hUn : U ∈ nodes F := by
    rcases hU with rfl | ⟨u, hu, rfl⟩
    · exact root_mem_nodes F
    · unfold nodes; exact Finset.mem_insert_of_mem (mem_ivs (rg_mem hu).1)
  have hb := gnode_even_rank (star := star) hF hQF hnew (Or.inr ⟨v, hv, rfl⟩) hCE hC
  rcases hUu with ⟨j, hj⟩ | ⟨j, hj⟩
  · have ha := gnode_left_rank (star := star) hF hQF hnew hU hj
    have := mono hF hT hQF hnew hN hUn ha hv hvU hb
    exact this (Or.inl (show (2:ℕ) < 3 by norm_num))
  · have ha := gnode_right_rank (star := star) hF hQF hnew hU hj
    have := mono hF hT hQF hnew hN hUn ha hv hvU hb
    exact this (Or.inl (show (2:ℕ) < 3 by norm_num))

/-- a slot holds one child. -/
theorem S3_one_even_child {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F)
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {I : ℕ × ℕ} {v v' : AV t (n / 2)}
    (hvF : v ∈ F) (hvQ : v ∉ Q) (hv'F : v' ∈ F) (hv'Q : v' ∉ Q)
    (hP : IsParent F I (lo v, hi v)) (hP' : IsParent F I (lo v', hi v'))
    (he : ∃ C, C ∈ setE L pos ∧ resid F (lo v, hi v) = {C})
    (he' : ∃ C, C ∈ setE L pos ∧ resid F (lo v', hi v') = {C}) : v = v' := by
  have hs := (normal_edge hN hvF hvQ hP).2 he
  have hs' := (normal_edge hN hv'F hv'Q hP').2 he'
  exact iv_inj hF hvF hv'F (slot_inj (nodesLam_of_face hF) hP hP' (by rw [hs, hs']))

/-- the parent of an even root-group vertex is the root or an even root-group vertex. -/
theorem S3_even_parent {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) {C : Fin t} (hCE : C ∈ setE L pos)
    (hC : resid F (lo v, hi v) = {C}) {I : ℕ × ℕ} (hP : IsParent F I (lo v, hi v)) :
    I = (0, n / 2 + 1) ∨ ∃ w ∈ rootGroup Q F, (lo w, hi w) = I ∧
      ∃ D, D ∈ setE L pos ∧ resid F (lo w, hi w) = {D} := by
  rcases rg_parent hv hP with h | ⟨w, hw, hwI⟩
  · exact Or.inl h
  right
  refine ⟨w, hw, hwI, ?_⟩
  have hwG : GNode Q F (lo w, hi w) := Or.inr ⟨w, hw, rfl⟩
  have hwn : (lo w, hi w) ∈ nodes F := by unfold nodes; exact Finset.mem_insert_of_mem (mem_ivs (rg_mem hw).1)
  rcases node_label_cases hT hwn (Or.inl (vertex_ne_root (hF.1 w (rg_mem hw).1))) with hj | hj | hj
  · exact (S2_no_even_below_unit hF hT hQF hnew hN hwG (Or.inl hj) hv (by rw [hwI]; exact hP.2.2.1) hCE hC).elim
  · exact (S2_no_even_below_unit hF hT hQF hnew hN hwG (Or.inr hj) hv (by rw [hwI]; exact hP.2.2.1) hCE hC).elim
  · exact hj

def ENode {n t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (Q F : Finset (AV t (n / 2))) (I : ℕ × ℕ) : Prop :=
  I = (0, n / 2 + 1) ∨ ∃ w ∈ rootGroup Q F, (lo w, hi w) = I ∧ ∃ D, D ∈ setE L pos ∧ resid F I = {D}

/-- the chain `R = y_0, y_1, ..., y_t`. -/
theorem S3_chain_aux {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F) :
    ∀ k, ∀ I I' : ℕ × ℕ, ENode L pos Q F I → ENode L pos Q F I' →
      ((n / 2 + 1) - (I.2 - I.1)) + ((n / 2 + 1) - (I'.2 - I'.1)) = k →
      AST.Sub I.1 I.2 I'.1 I'.2 ∨ AST.Sub I'.1 I'.2 I.1 I.2 := by
  have hL := nodesLam_of_face hF
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I I' hI hI' hk
    rcases hI with rfl | ⟨w, hw, rfl, D, hD, hwD⟩
    · left; rcases hI' with rfl | ⟨w', hw', rfl, -⟩
      · exact ⟨le_refl _, le_refl _⟩
      · have := inside_root hL (mem_ivs (rg_mem hw').1); exact ⟨this.2.1, this.2.2⟩
    rcases hI' with rfl | ⟨w', hw', rfl, D', hD', hwD'⟩
    · right; have := inside_root hL (mem_ivs (rg_mem hw).1); exact ⟨this.2.1, this.2.2⟩
    by_cases hww : w = w'
    · subst hww; exact Or.inl ⟨le_refl _, le_refl _⟩
    obtain ⟨hwF, hwQ, -⟩ := rg_mem hw
    obtain ⟨hw'F, hw'Q, -⟩ := rg_mem hw'
    obtain ⟨p, hp⟩ := parent_exists hL (mem_ivs hwF)
    obtain ⟨p', hp'⟩ := parent_exists hL (mem_ivs hw'F)
    have hpE : ENode L pos Q F p := by
      rcases S3_even_parent hF hT hQF hnew hN hw hD hwD hp with h | ⟨u, hu, hup, E, hE, huE⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, hup, E, hE, by rw [← hup]; exact huE⟩
    have hp'E : ENode L pos Q F p' := by
      rcases S3_even_parent hF hT hQF hnew hN hw' hD' hwD' hp' with h | ⟨u, hu, hup, E, hE, huE⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, hup, E, hE, by rw [← hup]; exact huE⟩
    have hwb := (hF.1 w hwF).1
    have hw'b := (hF.1 w' hw'F).1
    unfold IsInterval at hwb hw'b
    have hpb := node_bounds hL hp.1
    have hp'b := node_bounds hL hp'.1
    have hlp : hi w - lo w < p.2 - p.1 := by
      have := inside_len hp.2.2.1 (by simpa using hwb.1); simpa using this
    have hlp' : hi w' - lo w' < p'.2 - p'.1 := by
      have := inside_len hp'.2.2.1 (by simpa using hw'b.1); simpa using this
    by_cases hpp : p = p'
    · subst hpp
      exact absurd (S3_one_even_child hF hN hwF hwQ hw'F hw'Q hp hp' ⟨D, hD, hwD⟩ ⟨D', hD', hwD'⟩) hww
    -- comparability of (p, w') and of (w, p') by induction
    have ih1 := ih _ (by simp only at hk ⊢; omega) p (lo w', hi w') hpE (Or.inr ⟨w', hw', rfl, D', hD', hwD'⟩) rfl
    have ih2 := ih _ (by simp only at hk ⊢; omega) (lo w, hi w) p' (Or.inr ⟨w, hw, rfl, D, hD, hwD⟩) hp'E rfl
    have hwin := hp.2.2.1
    have hw'in := hp'.2.2.1
    obtain ⟨-, x1, x2⟩ := hwin
    obtain ⟨-, y1, y2⟩ := hw'in
    unfold AST.Sub at ih1 ih2 ⊢
    simp only at ih1 ih2 x1 x2 y1 y2 ⊢
    rcases ih1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · -- w' inside p (or equal)
      by_cases hpw' : p = (lo w', hi w')
      · right; rw [hpw'] at x1 x2; simp only at x1 x2; exact ⟨x1, x2⟩
      · -- p' is `p` or strictly inside `p`
        rcases parent_sub hL hp' hp.1 ⟨fun h => hpw' h.symm, a1, a2⟩ with h | h
        · exact absurd h.symm hpp
        · rcases ih2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · -- p' ⊆ w: then w' ⊆ p' ⊆ w
            left; exact ⟨by omega, by omega⟩
          · -- w ⊆ p' strictly inside p: contradicts p the parent of w, unless w = p'
            by_cases hwp' : (lo w, hi w) = p'
            · left; rw [← hwp'] at y1 y2; simp only at y1 y2; exact ⟨y1, y2⟩
            · exact absurd h (hp.2.2.2 p' (inside_node_ivs hL hp'.1 h hp.1) ⟨hwp', b1, b2⟩)
    · -- p ⊆ w'
      right; exact ⟨by omega, by omega⟩

theorem S3_chain {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {I I' : ℕ × ℕ} (hI : ENode L pos Q F I) (hI' : ENode L pos Q F I') :
    AST.Sub I.1 I.2 I'.1 I'.2 ∨ AST.Sub I'.1 I'.2 I.1 I.2 :=
  S3_chain_aux hF hT hQF hnew hN _ I I' hI hI' rfl

theorem label_node_exists {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {U : Finset (Fin t)} (hU : U ∈ labels L pos cL cR) :
    ∃ I ∈ nodes F, resid F I = U := by
  obtain ⟨I, hI, h⟩ := hT.2.2.1.surjOn hU
  exact ⟨I, hI, h⟩

theorem node_inj {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I I' : ℕ × ℕ} (hI : I ∈ nodes F) (hI' : I' ∈ nodes F)
    (h : resid F I = resid F I') : I = I' :=
  hT.2.2.1.injOn hI hI' h

theorem ord_mem_labels {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {U : Finset (Fin t)} (h : U ∈ ordUnits L pos cL cR) : U ∈ labels L pos cL cR := by
  unfold labels
  split_ifs
  · exact h
  · exact Finset.mem_insert_of_mem h

theorem left_mem_labels {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} (i : Fin (((setP L pos).card + 1) / 2)) : unitOf cL i ∈ labels L pos cL cR := by
  apply ord_mem_labels
  unfold ordUnits
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem right_mem_labels {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} (i : Fin (((setM L pos).card + 1) / 2)) : unitOf cR i ∈ labels L pos cL cR := by
  apply ord_mem_labels
  unfold ordUnits
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem owner_first_lam1 {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F) (hown : 0 ∈ ownCells F I)
    (i0 : Fin (((setP L pos).card + 1) / 2)) (hi0 : i0.val = 0) : resid F I = unitOf cL i0 := by
  obtain ⟨J, hJ, hJl⟩ := label_node_exists hT (left_mem_labels (cL := cL) (cR := cR) i0)
  have hJo := lam1_owns_first hT hJ ⟨i0, hi0, hJl.symm⟩
  rw [owner_unique hL hI hJ hown hJo, hJl]

theorem owner_first_root {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hP : (setP L pos).card = 0) {I : ℕ × ℕ} (hI : I ∈ nodes F)
    (hown : 0 ∈ ownCells F I) : I = (0, n / 2 + 1) :=
  owner_unique hL hI (root_mem_nodes F) hown (root_owns_first hT hP)

theorem owner_last_rho1 {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F) (hown : n / 2 ∈ ownCells F I)
    (i0 : Fin (((setM L pos).card + 1) / 2)) (hi0 : i0.val = 0) : resid F I = unitOf cR i0 := by
  obtain ⟨J, hJ, hJl⟩ := label_node_exists hT (right_mem_labels (cL := cL) (cR := cR) i0)
  have hJo := rho1_owns_last hT hJ ⟨i0, hi0, hJl.symm⟩
  rw [owner_unique hL hI hJ hown hJo, hJl]

theorem owner_last_root {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hM : (setM L pos).card = 0) {I : ℕ × ℕ} (hI : I ∈ nodes F)
    (hown : n / 2 ∈ ownCells F I) : I = (0, n / 2 + 1) :=
  owner_unique hL hI (root_mem_nodes F) hown (root_owns_last hT hM)

theorem even_owns_no_end {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F) (hIr : I ≠ (0, n / 2 + 1))
    {C : Fin t} (hCE : C ∈ setE L pos) (hC : resid F I = {C}) :
    0 ∉ ownCells F I ∧ n / 2 ∉ ownCells F I := by
  constructor
  · intro hown
    by_cases hP : (setP L pos).card = 0
    · exact hIr (owner_first_root hL hT hP hI hown)
    · have hl : 0 < ((setP L pos).card + 1) / 2 := by omega
      have h := owner_first_lam1 hL hT hI hown ⟨0, hl⟩ rfl
      have : C ∈ unitOf cL ⟨0, hl⟩ := by rw [← h, hC]; exact Finset.mem_singleton_self C
      exact P_E_disj (unitOf_sub_S cL _ this) hCE
  · intro hown
    by_cases hM : (setM L pos).card = 0
    · exact hIr (owner_last_root hL hT hM hI hown)
    · have hr : 0 < ((setM L pos).card + 1) / 2 := by omega
      have h := owner_last_rho1 hL hT hI hown ⟨0, hr⟩ rfl
      have : C ∈ unitOf cR ⟨0, hr⟩ := by rw [← h, hC]; exact Finset.mem_singleton_self C
      exact M_E_disj (unitOf_sub_S cR _ this) hCE

/-- a child containing the first cell sits in slot `0` of a parent that contains but does not
own the first cell. -/
theorem first_child_slot {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ} (hJ : IsParent F I J) (hJ1 : J.1 = 0) :
    slotOf F I J = 0 ∧ I.1 = 0 ∧ 0 ∉ ownCells F I := by
  have hJI := hJ.2.2.1
  refine ⟨?_, by have := hJI.2.1; omega, ?_⟩
  · unfold slotOf
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    omega
  · intro hown
    have hJb := hL.1 J hJ.2.1
    unfold IsInterval at hJb
    unfold ownCells at hown
    rw [Finset.mem_filter] at hown
    exact hown.2 J hJ.2.1 hJI ⟨by omega, by omega⟩

/-- a child whose right end is the right end of its parent sits in the last slot. -/
theorem last_child_slot {t m : ℕ} {F : Finset (AV t m)} {I J : ℕ × ℕ} (hJ : IsParent F I J) (h2 : J.2 = I.2) :
    slotOf F I J = width F I := by
  unfold slotOf width
  congr 1
  ext c
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hc
  have hc' := hc
  unfold ownCells at hc'
  rw [Finset.mem_filter, Finset.mem_Ico] at hc'
  by_contra hlt
  exact hc'.2 J hJ.2.1 hJ.2.2.1 ⟨by omega, by omega⟩

/-- a child in the last slot of a parent that contains but does not own the last cell contains
the last cell. -/
theorem lastslot_contains_last {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ}
    (hJ : IsParent F I J) (hI2 : I.2 = m + 1) (hno : m ∉ ownCells F I) (hs : slotOf F I J = width F I) :
    J.2 = m + 1 := by
  have hIb := node_bounds hL hJ.1
  have hJb := hL.1 J hJ.2.1
  unfold IsInterval at hJb
  by_contra hJ2
  -- the own cell `J.2` of `I` lies at or right of `J.1`, so the slot of `J` is below the width
  have hJ2' : J.2 < I.2 := by have := hJ.2.2.1.2.2; omega
  have hown := child_end_own hL hJ hJ2'
  unfold slotOf width at hs
  have hsub : (ownCells F I).filter (fun c => c < J.1) ⊂ ownCells F I := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨J.2, hown, ?_⟩
    rw [Finset.mem_filter]
    omega
  have := Finset.card_lt_card hsub
  omega

/-- the preferred slot of a node that is not a right vertex and does not own the first cell is slot `0`. -/
theorem pref_zero {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (hnr : ¬ (I.2 = m + 1 ∧ I.1 ≠ 0))
    (hno : 0 ∉ ownCells F I) : pref F I = 0 := by
  unfold pref
  rw [if_neg hnr]
  apply Nat.sInf_eq_zero.2
  left
  refine ⟨Nat.zero_le _, ?_⟩
  rintro (⟨-, h⟩ | ⟨h0, hm⟩)
  · exact hno h
  · unfold width at h0
    exact (Finset.card_ne_zero_of_mem hm) h0.symm

/-- the preferred slot of a right vertex that does not own the last cell is its last slot. -/
theorem pref_right_last {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (hr : I.2 = m + 1 ∧ I.1 ≠ 0)
    (hno : m ∉ ownCells F I) (hno0 : 0 ∉ ownCells F I ∨ 1 ≤ width F I) : pref F I = width F I := by
  unfold pref
  rw [if_pos hr]
  apply le_antisymm
  · apply csSup_le
    · refine ⟨width F I, le_refl _, ?_⟩
      rintro (⟨h0, h⟩ | ⟨-, hm⟩)
      · rcases hno0 with h' | h'
        · exact h' h
        · omega
      · exact hno hm
    · rintro j ⟨hj, -⟩; exact hj
  · apply le_csSup
    · exact ⟨width F I, fun j hj => hj.1⟩
    · refine ⟨le_refl _, ?_⟩
      rintro (⟨h0, h⟩ | ⟨-, hm⟩)
      · rcases hno0 with h' | h'
        · exact h' h
        · omega
      · exact hno hm

theorem gnode_rg {n t : ℕ} {Q F : Finset (AV t (n / 2))} {I : ℕ × ℕ}
    (hI : GNode Q F I) (hIr : I ≠ (0, n / 2 + 1)) : ∃ v ∈ rootGroup Q F, (lo v, hi v) = I := by
  rcases hI with h | h
  · exact absurd h hIr
  · exact h

theorem gnode_nodes {t m : ℕ} {Q F : Finset (AV t m)} {I : ℕ × ℕ} (hI : GNode Q F I) : I ∈ nodes F := by
  rcases hI with rfl | ⟨u, hu, rfl⟩
  · exact root_mem_nodes F
  · unfold nodes; exact Finset.mem_insert_of_mem (mem_ivs (rg_mem hu).1)

/-- A node containing a group node is a group node. -/
theorem gnode_up {t m : ℕ} {Q F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ} (hJ : GNode Q F J) (hI : I ∈ nodes F)
    (hJI : AST.Sub I.1 I.2 J.1 J.2) : GNode Q F I := by
  rcases mem_nodes hI with h | h
  · exact Or.inl h
  right
  unfold ivs at h
  rw [Finset.mem_image] at h
  obtain ⟨w, hwF, rfl⟩ := h
  rcases hJ with rfl | ⟨u, hu, rfl⟩
  · -- `w` would contain the root interval
    exfalso
    have hv := hL.1 _ (mem_ivs hwF)
    unfold IsInterval at hv
    unfold AST.Sub at hJI
    simp only at hJI hv
    omega
  · obtain ⟨huF, huQ, hsub⟩ := rg_mem hu
    unfold AST.Sub at hJI
    simp only at hJI
    refine ⟨w, ?_, rfl⟩
    unfold rootGroup
    rw [Finset.mem_filter]
    refine ⟨hwF, fun hwQ => hsub w hwQ ⟨hJI.1, hJI.2⟩, fun q hq hs => ?_⟩
    unfold AST.Sub at hs
    exact hsub q hq ⟨by omega, by omega⟩

theorem ivs_ne_root {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {X : ℕ × ℕ} (h : X ∈ ivs F) :
    X ≠ (0, m + 1) := by
  intro hX
  have := hL.1 X h
  rw [hX] at this
  unfold IsInterval at this
  exact this.2.2 ⟨rfl, rfl⟩

/-- if `λ_i` labels a group node then so does every `λ_(i')`, `i' ≥ i` (in particular `λ_l`). -/
theorem S5_upper {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {Q F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {i i' : Fin (((setP L pos).card + 1) / 2)} (hii : i ≤ i')
    {I : ℕ × ℕ} (hI : GNode Q F I) (hIl : resid F I = unitOf cL i) :
    ∃ J, GNode Q F J ∧ resid F J = unitOf cL i' := by
  obtain ⟨J, hJ, hJl⟩ := label_node_exists hT (left_mem_labels (cL := cL) (cR := cR) i')
  refine ⟨J, ?_, hJl⟩
  rcases eq_or_lt_of_le hii with h | h
  · subst h
    have : J = I := node_inj hT hJ (gnode_nodes hI) (by rw [hJl, hIl])
    rw [this]; exact hI
  · have hin := hT.2.2.2.2.2.1 i i' h I (gnode_nodes hI) J hJ hIl hJl
    exact gnode_up hL hI hJ ⟨hin.2.1, hin.2.2⟩

/-- if `ρ_i` labels a group node then so does every `ρ_(i')`, `i' ≥ i` (in particular `ρ_r`). -/
theorem S6_upper {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {Q F : Finset (AV t (n / 2))} (hL : NodesLam F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {i i' : Fin (((setM L pos).card + 1) / 2)} (hii : i ≤ i')
    {I : ℕ × ℕ} (hI : GNode Q F I) (hIl : resid F I = unitOf cR i) :
    ∃ J, GNode Q F J ∧ resid F J = unitOf cR i' := by
  obtain ⟨J, hJ, hJl⟩ := label_node_exists hT (right_mem_labels (cL := cL) (cR := cR) i')
  refine ⟨J, ?_, hJl⟩
  rcases eq_or_lt_of_le hii with h | h
  · subst h
    have : J = I := node_inj hT hJ (gnode_nodes hI) (by rw [hJl, hIl])
    rw [this]; exact hI
  · have hin := hT.2.2.2.2.2.2.2.1 i i' h I (gnode_nodes hI) J hJ hIl hJl
    exact gnode_up hL hI hJ ⟨hin.2.1, hin.2.2⟩

theorem S5_consec {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {i i' : Fin (((setP L pos).card + 1) / 2)} (hii : i'.val = i.val + 1)
    {I I' : ℕ × ℕ} (hI : GNode Q F I) (hI' : GNode Q F I')
    (hIl : resid F I = unitOf cL i) (hI'l : resid F I' = unitOf cL i') :
    IsParent F I' I ∧ slotOf F I' I = 0 := by
  have hL := nodesLam_of_face hF
  have hIn := gnode_nodes hI
  have hI'n := gnode_nodes hI'
  have hlt : i < i' := by show i.val < i'.val; omega
  have hin : Inside I I' := hT.2.2.2.2.2.1 i i' hlt I hIn I' hI'n hIl hI'l
  have hI1 : I.1 = 0 := hT.2.2.2.2.1 i I hIn hIl
  have hIv : I ∈ ivs F := inside_node_ivs hL hIn hin hI'n
  obtain ⟨v, hv, rfl⟩ := gnode_rg hI (ivs_ne_root hL hIv)
  obtain ⟨hvF, hvQ, -⟩ := rg_mem hv
  obtain ⟨p, hp⟩ := parent_exists hL (mem_ivs hvF)
  rcases parent_sub hL hp hI'n hin with rfl | hpI'
  · exact ⟨hp, (first_child_slot hL hp hI1).1⟩
  exfalso
  have hpn := hp.1
  have hpv : p ∈ ivs F := inside_node_ivs hL hpn hpI' hI'n
  have hpr := ivs_ne_root hL hpv
  rcases rg_parent hv hp with h | ⟨w, hw, rfl⟩
  · exact hpr h
  have hwG : GNode Q F (lo w, hi w) := Or.inr ⟨w, hw, rfl⟩
  have ha := gnode_left_rank (star := star) hF hQF hnew hI' hI'l
  have hb := gnode_left_rank (star := star) hF hQF hnew hI hIl
  have hil := i.isLt
  have hi'l := i'.isLt
  rcases node_label_cases hT hpn (Or.inl hpr) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC, hj⟩
  · have hc := gnode_left_rank (star := star) hF hQF hnew hwG hj
    have h1 := mono hF hT hQF hnew hN hI'n ha hw hpI' hc
    have h2 := (normal_edge hN hvF hvQ hp).1 _ _ hc hb
    have hjl := j.isLt
    have e1 : ¬ (((setP L pos).card + 1) / 2 - j.val < ((setP L pos).card + 1) / 2 - i'.val) := fun h => h1 (Or.inr ⟨rfl, h⟩)
    have e2 : ¬ (((setP L pos).card + 1) / 2 - i.val < ((setP L pos).card + 1) / 2 - j.val) := fun h => h2 (Or.inr ⟨rfl, h⟩)
    have hji : j.val = i.val ∨ j.val = i'.val := by omega
    rcases hji with h | h
    · have := node_inj hT hpn hIn (by rw [hj, hIl, Fin.ext h])
      exact hp.2.2.1.1 this.symm
    · have := node_inj hT hpn hI'n (by rw [hj, hI'l, Fin.ext h])
      exact hpI'.1 this
  · have hc := gnode_right_rank (star := star) hF hQF hnew hwG hj
    have h2 := (normal_edge hN hvF hvQ hp).1 _ _ hc hb
    have hjl := j.isLt
    have e2 : ¬ (((setP L pos).card + 1) / 2 - i.val < ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) := fun h => h2 (Or.inr ⟨rfl, h⟩)
    omega
  · have hc := gnode_even_rank (star := star) hF hQF hnew hwG hC hj
    have h1 := mono hF hT hQF hnew hN hI'n ha hw hpI' hc
    exact h1 (Or.inl (show (2:ℕ) < 3 by norm_num))

theorem S6_consec {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {i i' : Fin (((setM L pos).card + 1) / 2)} (hii : i'.val = i.val + 1)
    {I I' : ℕ × ℕ} (hI : GNode Q F I) (hI' : GNode Q F I')
    (hIl : resid F I = unitOf cR i) (hI'l : resid F I' = unitOf cR i') :
    IsParent F I' I ∧ slotOf F I' I = width F I' := by
  have hL := nodesLam_of_face hF
  have hIn := gnode_nodes hI
  have hI'n := gnode_nodes hI'
  have hlt : i < i' := by show i.val < i'.val; omega
  have hin : Inside I I' := hT.2.2.2.2.2.2.2.1 i i' hlt I hIn I' hI'n hIl hI'l
  have hI2 : I.2 = n / 2 + 1 := hT.2.2.2.2.2.2.1 i I hIn hIl
  have hI'2 : I'.2 = n / 2 + 1 := hT.2.2.2.2.2.2.1 i' I' hI'n hI'l
  have hIv : I ∈ ivs F := inside_node_ivs hL hIn hin hI'n
  obtain ⟨v, hv, rfl⟩ := gnode_rg hI (ivs_ne_root hL hIv)
  obtain ⟨hvF, hvQ, -⟩ := rg_mem hv
  obtain ⟨p, hp⟩ := parent_exists hL (mem_ivs hvF)
  rcases parent_sub hL hp hI'n hin with rfl | hpI'
  · exact ⟨hp, last_child_slot hp (by rw [hI2, hI'2])⟩
  exfalso
  have hpn := hp.1
  have hpv : p ∈ ivs F := inside_node_ivs hL hpn hpI' hI'n
  have hpr := ivs_ne_root hL hpv
  rcases rg_parent hv hp with h | ⟨w, hw, rfl⟩
  · exact hpr h
  have hwG : GNode Q F (lo w, hi w) := Or.inr ⟨w, hw, rfl⟩
  have ha := gnode_right_rank (star := star) hF hQF hnew hI' hI'l
  have hb := gnode_right_rank (star := star) hF hQF hnew hI hIl
  have hil := i.isLt
  have hi'l := i'.isLt
  rcases node_label_cases hT hpn (Or.inl hpr) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC, hj⟩
  · have hc := gnode_left_rank (star := star) hF hQF hnew hwG hj
    have h1 := mono hF hT hQF hnew hN hI'n ha hw hpI' hc
    have hjl := j.isLt
    have e1 : ¬ (((setP L pos).card + 1) / 2 - j.val < ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - i'.val) := fun h => h1 (Or.inr ⟨rfl, h⟩)
    omega
  · have hc := gnode_right_rank (star := star) hF hQF hnew hwG hj
    have h1 := mono hF hT hQF hnew hN hI'n ha hw hpI' hc
    have h2 := (normal_edge hN hvF hvQ hp).1 _ _ hc hb
    have hjl := j.isLt
    have e1 : ¬ (((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val < ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - i'.val) := fun h => h1 (Or.inr ⟨rfl, h⟩)
    have e2 : ¬ (((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - i.val < ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) := fun h => h2 (Or.inr ⟨rfl, h⟩)
    have hji : j.val = i.val ∨ j.val = i'.val := by omega
    rcases hji with h | h
    · have := node_inj hT hpn hIn (by rw [hj, hIl, Fin.ext h])
      exact hp.2.2.1.1 this.symm
    · have := node_inj hT hpn hI'n (by rw [hj, hI'l, Fin.ext h])
      exact hpI'.1 this
  · have hc := gnode_even_rank (star := star) hF hQF hnew hwG hC hj
    have h1 := mono hF hT hQF hnew hN hI'n ha hw hpI' hc
    exact h1 (Or.inl (show (2:ℕ) < 3 by norm_num))

theorem child_first_iff {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ} (hJ : IsParent F I J) :
    J.1 = 0 ↔ (I.1 = 0 ∧ slotOf F I J = 0 ∧ 0 ∉ ownCells F I) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := first_child_slot hL hJ h
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact slot0_contains_first hL hJ h1 h3 h2

theorem child_last_iff {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {I J : ℕ × ℕ} (hJ : IsParent F I J) :
    J.2 = m + 1 ↔ (I.2 = m + 1 ∧ slotOf F I J = width F I ∧ m ∉ ownCells F I) := by
  have hIb := node_bounds hL hJ.1
  have hJb := hL.1 J hJ.2.1
  unfold IsInterval at hJb
  have hJI := hJ.2.2.1
  constructor
  · intro h
    have hI2 : I.2 = m + 1 := by have := hJI.2.2; omega
    refine ⟨hI2, last_child_slot hJ (by omega), ?_⟩
    intro hown
    unfold ownCells at hown
    rw [Finset.mem_filter] at hown
    exact hown.2 J hJ.2.1 hJI ⟨by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact lastslot_contains_last hL hJ h1 h3 h2

/-- If an E-node `p` has no even group child, no E-node lies strictly inside `p`. -/
theorem no_E_below_aux {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {p : ℕ × ℕ} (hp : p ∈ nodes F)
    (hno : ∀ y ∈ rootGroup Q F, IsParent F p (lo y, hi y) → ¬ ∃ C, C ∈ setE L pos ∧ resid F (lo y, hi y) = {C}) :
    ∀ k, ∀ w ∈ rootGroup Q F, (n / 2 + 1) - (hi w - lo w) = k →
      (∃ C, C ∈ setE L pos ∧ resid F (lo w, hi w) = {C}) → ¬ Inside (lo w, hi w) p := by
  have hL := nodesLam_of_face hF
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw hk hwe hwp
    obtain ⟨hwF, hwQ, -⟩ := rg_mem hw
    obtain ⟨q, hq⟩ := parent_exists hL (mem_ivs hwF)
    rcases parent_sub hL hq hp hwp with rfl | hqp
    · exact hno w hw hq hwe
    obtain ⟨C, hCE, hC⟩ := hwe
    rcases S3_even_parent (star := star) hF hT hQF hnew hN hw hCE hC hq with h | ⟨u, hu, huq, D, hD, huD⟩
    · -- the root strictly inside a node: impossible
      exact ivs_ne_root hL (inside_node_ivs hL hq.1 hqp hp) h
    · subst huq
      have hwb := (hF.1 w hwF).1
      unfold IsInterval at hwb
      have hub := (hF.1 u (rg_mem hu).1).1
      unfold IsInterval at hub
      have hlen : hi w - lo w < hi u - lo u := inside_len hq.2.2.1 hwb.1
      exact ih _ (by omega) u hu rfl ⟨D, hD, huD⟩ hqp

/-- if the node `Λ` of `λ_l` is not the root, its parent is an E-node with no even group child,
and `Λ` sits in slot `0` of it. -/
theorem S5_attach {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {il : Fin (((setP L pos).card + 1) / 2)} (hil : il.val + 1 = ((setP L pos).card + 1) / 2)
    {Λ : ℕ × ℕ} (hΛ : GNode Q F Λ) (hΛl : resid F Λ = unitOf cL il) (hΛr : Λ ≠ (0, n / 2 + 1))
    {p : ℕ × ℕ} (hp : IsParent F p Λ) :
    ENode L pos Q F p ∧ slotOf F p Λ = 0 ∧
      ∀ y ∈ rootGroup Q F, IsParent F p (lo y, hi y) → ¬ ∃ C, C ∈ setE L pos ∧ resid F (lo y, hi y) = {C} := by
  have hL := nodesLam_of_face hF
  have hΛn := gnode_nodes hΛ
  have hΛ1 : Λ.1 = 0 := hT.2.2.2.2.1 il Λ hΛn hΛl
  obtain ⟨v, hv, rfl⟩ := gnode_rg hΛ hΛr
  obtain ⟨hvF, hvQ, -⟩ := rg_mem hv
  obtain ⟨hs0, hp1, hpown⟩ := first_child_slot hL hp hΛ1
  have hb := gnode_left_rank (star := star) hF hQF hnew hΛ hΛl
  have hpE : ENode L pos Q F p := by
    rcases rg_parent hv hp with h | ⟨w, hw, rfl⟩
    · exact Or.inl h
    have hwG : GNode Q F (lo w, hi w) := Or.inr ⟨w, hw, rfl⟩
    have hpr := vertex_ne_root (hF.1 w (rg_mem hw).1)
    have hlt := il.isLt
    rcases node_label_cases hT hp.1 (Or.inl hpr) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC, hj⟩
    · exfalso
      have hc := gnode_left_rank (star := star) hF hQF hnew hwG hj
      have h2 := (normal_edge hN hvF hvQ hp).1 _ _ hc hb
      have hjl := j.isLt
      have e2 : ¬ (((setP L pos).card + 1) / 2 - il.val < ((setP L pos).card + 1) / 2 - j.val) :=
        fun h => h2 (Or.inr ⟨rfl, h⟩)
      have hji : j = il := Fin.ext (by omega)
      have := node_inj hT hp.1 hΛn (by rw [hj, hΛl, hji])
      exact hp.2.2.1.1 this.symm
    · exfalso
      have hc := gnode_right_rank (star := star) hF hQF hnew hwG hj
      have h2 := (normal_edge hN hvF hvQ hp).1 _ _ hc hb
      have hjl := j.isLt
      have e2 : ¬ (((setP L pos).card + 1) / 2 - il.val <
          ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) :=
        fun h => h2 (Or.inr ⟨rfl, h⟩)
      omega
    · exact Or.inr ⟨w, hw, rfl, C, hC, hj⟩
  refine ⟨hpE, hs0, ?_⟩
  rintro y hy hyp ⟨C, hCE, hC⟩
  obtain ⟨hyF, hyQ, -⟩ := rg_mem hy
  have hpref : pref F p = 0 := pref_zero (by rintro ⟨-, h⟩; exact h hp1) hpown
  have hsy := (normal_edge hN hyF hyQ hyp).2 ⟨C, hCE, hC⟩
  have hyv : (lo y, hi y) = (lo v, hi v) := slot_inj hL hyp hp (by rw [hsy, hpref, hs0])
  have : C ∈ unitOf cL il := by rw [← hΛl, ← hyv, hC]; exact Finset.mem_singleton_self C
  exact P_E_disj (unitOf_sub_S cL il this) hCE

/-- if the node `P` of `ρ_r` is not the root, its parent is an E-node holding the last cell (right
end `m + 1`), none of whose even group children holds the last cell, and `P` sits in its last slot. -/
theorem S6_attach {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {ir : Fin (((setM L pos).card + 1) / 2)} (hir : ir.val + 1 = ((setM L pos).card + 1) / 2)
    {P : ℕ × ℕ} (hP : GNode Q F P) (hPl : resid F P = unitOf cR ir) (hPr : P ≠ (0, n / 2 + 1))
    {p : ℕ × ℕ} (hp : IsParent F p P) :
    ENode L pos Q F p ∧ p.2 = n / 2 + 1 ∧ slotOf F p P = width F p ∧
      ∀ y ∈ rootGroup Q F, IsParent F p (lo y, hi y) → hi y = n / 2 + 1 →
        ¬ ∃ C, C ∈ setE L pos ∧ resid F (lo y, hi y) = {C} := by
  have hL := nodesLam_of_face hF
  have hPn := gnode_nodes hP
  have hP2 : P.2 = n / 2 + 1 := hT.2.2.2.2.2.2.1 ir P hPn hPl
  obtain ⟨v, hv, rfl⟩ := gnode_rg hP hPr
  obtain ⟨hvF, hvQ, -⟩ := rg_mem hv
  obtain ⟨hp2, hslot, hpown⟩ := (child_last_iff hL hp).1 hP2
  have hb := gnode_right_rank (star := star) hF hQF hnew hP hPl
  have hpE : ENode L pos Q F p := by
    rcases rg_parent hv hp with h | ⟨w, hw, rfl⟩
    · exact Or.inl h
    have hwG : GNode Q F (lo w, hi w) := Or.inr ⟨w, hw, rfl⟩
    have hpr := vertex_ne_root (hF.1 w (rg_mem hw).1)
    have hlt := ir.isLt
    rcases node_label_cases hT hp.1 (Or.inl hpr) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC, hj⟩
    · exfalso

      have h1 : (lo w, hi w).1 = 0 := hT.2.2.2.2.1 j _ hp.1 hj
      exact hpr (Prod.ext h1 hp2)
    · exfalso
      have hc := gnode_right_rank (star := star) hF hQF hnew hwG hj
      have h2 := (normal_edge hN hvF hvQ hp).1 _ _ hc hb
      have hjl := j.isLt
      have e2 : ¬ (((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - ir.val <
          ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) :=
        fun h => h2 (Or.inr ⟨rfl, h⟩)
      have hji : j = ir := Fin.ext (by omega)
      have := node_inj hT hp.1 hPn (by rw [hj, hPl, hji])
      exact hp.2.2.1.1 this.symm
    · exact Or.inr ⟨w, hw, rfl, C, hC, hj⟩
  refine ⟨hpE, hp2, hslot, ?_⟩
  rintro y hy hyp hy2 ⟨C, hCE, hC⟩
  have hsy := last_child_slot hyp (by rw [hp2]; exact hy2)
  have hyv : (lo y, hi y) = (lo v, hi v) := slot_inj hL hyp hp (by rw [hsy, hslot])
  have : C ∈ unitOf cR ir := by rw [← hPl, ← hyv, hC]; exact Finset.mem_singleton_self C
  exact M_E_disj (unitOf_sub_S cR ir this) hCE

/-! ## SA.3 (piece signs): in a full piece a vertex is fixed by its interval and its primary set. -/

theorem none_of_not_dom {t : ℕ} {f : Fin t → Option Bool} {C : Fin t} (h : C ∉ dom f) : f C = none := by
  by_contra h'
  exact h (mem_dom h')

theorem ne_none_of_dom {t : ℕ} {f : Fin t → Option Bool} {C : Fin t} (h : C ∈ dom f) : f C ≠ none := by
  unfold dom at h
  rw [Finset.mem_filter] at h
  exact h.2

theorem piece_vertex_props {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {s : Finset (AV t (n / 2))}
    (hs : s ∈ piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ s) :
    ValidVertex n L pos v ∧
    (IsLeft (lo v) → restr (setP L pos) (fX v) ∈ Set.range cL.mem) ∧
    (IsRight (n / 2) (hi v) → restr (setM L pos) (fY v) ∈ Set.range cR.mem) ∧
    (∀ C ∈ setE L pos, fX v C ≠ none → fX v C = some (gX C)) ∧
    (∀ C ∈ setE L pos, fY v C ≠ none → fY v C = some (gY C)) := by
  have h1 := hs
  simp only [piece, Finset.mem_filter] at h1
  obtain ⟨h1a, h1b⟩ := h1
  have h2 := h1a
  simp only [alloc, Finset.mem_filter] at h2
  exact ⟨h2.2.1 v hv, h1b v hv⟩

/-- Two partial sign functions whose restrictions to `S` are members of the same maximal chain and which have the same domain
agree on `S` (the chain member is fixed by its domain size). -/
theorem chain_val_eq {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) {f g : Fin t → Option Bool}
    (hf : restr S f ∈ Set.range c.mem) (hg : restr S g ∈ Set.range c.mem)
    (hdom : ∀ C, f C ≠ none ↔ g C ≠ none) {C : Fin t} (hC : C ∈ S) : f C = g C := by
  obtain ⟨j, hj⟩ := hf
  obtain ⟨j', hj'⟩ := hg
  have hd : dom (restr S f) = dom (restr S g) := by
    ext D
    unfold dom restr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs
    · exact hdom D
    · exact Iff.rfl
  have hjj : j = j' := by
    apply Fin.ext
    have h1 := c.card_dom j
    have h2 := c.card_dom j'
    rw [hj, hd] at h1
    rw [hj'] at h2
    omega
  have e1 : restr S f C = f C := by unfold restr; rw [if_pos hC]
  have e2 : restr S g C = g C := by unfold restr; rw [if_pos hC]
  rw [← e1, ← e2, ← hj, ← hj', hjj]

theorem SA3_vertex_eq {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {s s' : Finset (AV t (n / 2))}
    (hs : s ∈ piece n L pos cL cR gX gY) (hs' : s' ∈ piece n L pos cL cR gX gY) {v v' : AV t (n / 2)}
    (hv : v ∈ s) (hv' : v' ∈ s') (hlo : lo v = lo v') (hhi : hi v = hi v') (hpr : prim v = prim v') : v = v' := by
  obtain ⟨hV, hpL, hpR, hgX, hgY⟩ := piece_vertex_props hs hv
  obtain ⟨hV', hpL', hpR', hgX', hgY'⟩ := piece_vertex_props hs' hv'
  obtain ⟨hI, -, hKL, hKR, hKB, -, -⟩ := id hV
  obtain ⟨-, -, hKL', hKR', hKB', -, -⟩ := id hV'
  have hdX : ∀ C, fX v C ≠ none ↔ fX v' C ≠ none := by
    intro C
    rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
    · have h' : IsLeft (lo v') := by rw [← hlo]; exact h
      constructor
      · intro hc; apply ne_none_of_dom; rw [(hKL' h').2.1, ← hpr, ← (hKL h).2.1]; exact mem_dom hc
      · intro hc; apply ne_none_of_dom; rw [(hKL h).2.1, hpr, ← (hKL' h').2.1]; exact mem_dom hc
    · have h' : IsRight (n / 2) (hi v') := by rw [← hhi]; exact h
      constructor
      · intro hc; have := mem_dom hc; rw [(hKR h).2.1] at this; exact absurd this (Finset.notMem_empty _)
      · intro hc; have := mem_dom hc; rw [(hKR' h').2.1] at this; exact absurd this (Finset.notMem_empty _)
    · have h' : IsBlock (n / 2) (lo v') (hi v') := by rw [← hlo, ← hhi]; exact h
      constructor
      · intro hc; apply ne_none_of_dom; rw [(hKB' h').2.1, ← hpr, ← (hKB h).2.1]; exact mem_dom hc
      · intro hc; apply ne_none_of_dom; rw [(hKB h).2.1, hpr, ← (hKB' h').2.1]; exact mem_dom hc
  have hdY : ∀ C, fY v C ≠ none ↔ fY v' C ≠ none := by
    intro C
    rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
    · have h' : IsLeft (lo v') := by rw [← hlo]; exact h
      constructor
      · intro hc; have := mem_dom hc; rw [(hKL h).2.2] at this; exact absurd this (Finset.notMem_empty _)
      · intro hc; have := mem_dom hc; rw [(hKL' h').2.2] at this; exact absurd this (Finset.notMem_empty _)
    · have h' : IsRight (n / 2) (hi v') := by rw [← hhi]; exact h
      constructor
      · intro hc; apply ne_none_of_dom; rw [(hKR' h').2.2, ← hpr, ← (hKR h).2.2]; exact mem_dom hc
      · intro hc; apply ne_none_of_dom; rw [(hKR h).2.2, hpr, ← (hKR' h').2.2]; exact mem_dom hc
    · have h' : IsBlock (n / 2) (lo v') (hi v') := by rw [← hlo, ← hhi]; exact h
      constructor
      · intro hc; apply ne_none_of_dom; rw [(hKB' h').2.2, ← hpr, ← (hKB h).2.2]; exact mem_dom hc
      · intro hc; apply ne_none_of_dom; rw [(hKB h).2.2, hpr, ← (hKB' h').2.2]; exact mem_dom hc
  -- prim lies in `P ∪ E`, `M ∪ E` or `E` by kind; on `E` the values are `gX`, `gY`; on `P` (`M`) the chain fixes them
  have hX : fX v = fX v' := by
    funext C
    by_cases hc : fX v C = none
    · have hc' : fX v' C = none := by
        by_contra h
        exact (hdX C).2 h hc
      rw [hc, hc']
    · have hc' : fX v' C ≠ none := (hdX C).1 hc
      have hCp : C ∈ prim v := domX_sub hV (mem_dom hc)
      by_cases hCE : C ∈ setE L pos
      · rw [hgX C hCE hc, hgX' C hCE hc']
      · rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
        · have h' : IsLeft (lo v') := by rw [← hlo]; exact h
          have hCP : C ∈ setP L pos := by
            have := (hKL h).1 hCp
            rw [Finset.mem_union] at this
            exact this.resolve_right hCE
          exact chain_val_eq cL (hpL h) (hpL' h') hdX hCP
        · exfalso; have := mem_dom hc; rw [(hKR h).2.1] at this; exact Finset.notMem_empty _ this
        · exact absurd ((hKB h).1 hCp) hCE
  have hY : fY v = fY v' := by
    funext C
    by_cases hc : fY v C = none
    · have hc' : fY v' C = none := by
        by_contra h
        exact (hdY C).2 h hc
      rw [hc, hc']
    · have hc' : fY v' C ≠ none := (hdY C).1 hc
      have hCp : C ∈ prim v := domY_sub hV (mem_dom hc)
      by_cases hCE : C ∈ setE L pos
      · rw [hgY C hCE hc, hgY' C hCE hc']
      · rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
        · exfalso; have := mem_dom hc; rw [(hKL h).2.2] at this; exact Finset.notMem_empty _ this
        · have h' : IsRight (n / 2) (hi v') := by rw [← hhi]; exact h
          have hCM : C ∈ setM L pos := by
            have := (hKR h).1 hCp
            rw [Finset.mem_union] at this
            exact this.resolve_right hCE
          exact chain_val_eq cR (hpR h) (hpR' h') hdY hCM
        · exact absurd ((hKB h).1 hCp) hCE
  exact Prod.ext (Fin.ext hlo) (Prod.ext (Fin.ext hhi) (Prod.ext hpr (Prod.ext hX hY)))

/-- a maximal vertex of `Q`. -/
def IsFixed {t m : ℕ} (Q : Finset (AV t m)) (q : AV t m) : Prop :=
  q ∈ Q ∧ ∀ q' ∈ Q, q' ≠ q → ¬ AST.Sub (lo q') (hi q') (lo q) (hi q)

/-- a cell in no vertex of `Q` (equivalently in no fixed child). -/
def ResCell {t m : ℕ} (Q : Finset (AV t m)) (c : ℕ) : Prop := ∀ q ∈ Q, ¬ (lo q ≤ c ∧ c < hi q)

/-- the parent of a fixed child is a group node. -/
theorem S71_fixed_parent {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {q : AV t (n / 2)} (hq : IsFixed Q q) {p : ℕ × ℕ}
    (hp : IsParent F p (lo q, hi q)) : GNode Q F p := by
  have hL := nodesLam_of_face hF
  rcases mem_nodes hp.1 with h | h
  · exact Or.inl h
  right
  unfold ivs at h
  rw [Finset.mem_image] at h
  obtain ⟨w, hwF, rfl⟩ := h
  have hin := hp.2.2.1
  have hqF := hQF hq.1
  have hqb := (hF.1 q hqF).1
  unfold IsInterval at hqb
  have hwq : w ≠ q := by rintro rfl; exact hin.1 rfl
  refine ⟨w, ?_, rfl⟩
  unfold rootGroup
  rw [Finset.mem_filter]
  refine ⟨hwF, fun hwQ => hq.2 w hwQ hwq ⟨hin.2.1, hin.2.2⟩, fun q' hq' hs => ?_⟩
  unfold AST.Sub at hs
  have h1 := hin.2.1
  have h2 := hin.2.2
  simp only at h1 h2
  by_cases hq'q : q' = q
  · rw [hq'q] at hs
    -- `q ⊇ w ⊋ q`: impossible
    have hlen : hi q - lo q < hi w - lo w := inside_len hin hqb.1
    omega
  · exact hq.2 q' hq' hq'q ⟨by omega, by omega⟩

/-- every child of a group node is a group node or a fixed child. -/
theorem S71_child {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {u J : ℕ × ℕ} (hu : GNode Q F u) (hP : IsParent F u J) :
    (∃ v ∈ rootGroup Q F, (lo v, hi v) = J) ∨ (∃ q, IsFixed Q q ∧ (lo q, hi q) = J) := by
  have hL := nodesLam_of_face hF
  have hJ := hP.2.1
  unfold ivs at hJ
  rw [Finset.mem_image] at hJ
  obtain ⟨x, hxF, rfl⟩ := hJ
  have hxb := (hF.1 x hxF).1
  unfold IsInterval at hxb
  -- no vertex of `Q` other than `x` contains `x`
  have H : ∀ q'' ∈ Q, q'' ≠ x → ¬ AST.Sub (lo q'') (hi q'') (lo x) (hi x) := by
    intro q'' hq'' hne hs
    have hq''F := hQF hq''
    have hin : Inside (lo x, hi x) (lo q'', hi q'') :=
      ⟨fun h => hne (iv_inj hF hq''F hxF h.symm), hs.1, hs.2⟩
    rcases hu with rfl | ⟨w, hw, rfl⟩
    · exact hP.2.2.2 _ (mem_ivs hq''F) hin (inside_root hL (mem_ivs hq''F))
    · obtain ⟨hwF, hwQ, hsub⟩ := rg_mem hw
      have hwq : w ≠ q'' := by rintro rfl; exact hwQ hq''
      have hlam := (hF.2 w hwF q'' hq''F hwq).2.1
      have a1 := hP.2.2.1.2.1
      have a2 := hP.2.2.1.2.2
      simp only at a1 a2
      unfold AST.Sub at hs
      unfold Lam Perp AST.Sub at hlam
      rcases hlam with hp' | hs' | hs'
      · omega
      · exact hP.2.2.2 _ (mem_ivs hq''F) hin
          ⟨fun h => hwq (iv_inj hF hq''F hwF h).symm, hs'.1, hs'.2⟩
      · exact hsub q'' hq'' hs'
  by_cases hx : x ∈ rootGroup Q F
  · exact Or.inl ⟨x, hx, rfl⟩
  right
  refine ⟨x, ⟨?_, H⟩, rfl⟩
  unfold rootGroup at hx
  rw [Finset.mem_filter] at hx
  push_neg at hx
  by_contra hxQ
  obtain ⟨q, hq, hs⟩ := hx hxF hxQ
  have hqx : q ≠ x := by rintro rfl; exact hxQ hq
  exact H q hq hqx hs

/-- The residual of a node of a vertex lies in the primary set of that vertex. -/
theorem resid_sub_prim {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) {x : AV t (n / 2)} (hx : x ∈ F) : resid F (lo x, hi x) ⊆ prim x := by
  intro C hC
  obtain ⟨⟨w, hwF, hwI, hCw⟩, -⟩ := mem_resid (vertex_ne_root (hF.1 x hx)) hC
  rw [iv_inj hF hwF hx hwI] at hCw
  exact hCw

/-- SA.0 (b), node form: a node with a non-empty label is a group node iff its label meets no primary set of `Q`. -/
theorem SA0_gnode_iff {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {I : ℕ × ℕ} (hI : I ∈ nodes F) (hne : (resid F I).Nonempty) :
    GNode Q F I ↔ ∀ C ∈ resid F I, ∀ q ∈ Q, C ∉ prim q := by
  constructor
  · exact gnode_disj hF hQF
  intro hd
  rcases mem_nodes hI with h | h
  · exact Or.inl h
  unfold ivs at h
  rw [Finset.mem_image] at h
  obtain ⟨x, hxF, rfl⟩ := h
  by_contra hG
  have hx : x ∉ rootGroup Q F := fun hx => hG (Or.inr ⟨x, hx, rfl⟩)
  unfold rootGroup at hx
  rw [Finset.mem_filter] at hx
  push_neg at hx
  obtain ⟨C, hC⟩ := hne
  have hCx := resid_sub_prim hF hxF hC
  by_cases hxQ : x ∈ Q
  · exact hd C hC x hxQ hCx
  obtain ⟨q, hq, hs⟩ := hx hxF hxQ
  have hqx : q ≠ x := by rintro rfl; exact hxQ hq
  have hsub := (hF.2 x hxF q (hQF hq) (Ne.symm hqx)).2.2.2.1 hs
  exact hd C hC q hq (hsub hCx)

theorem own_gnode_res {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {w : ℕ × ℕ} (hw : GNode Q F w) {c : ℕ}
    (hc : c ∈ ownCells F w) : ResCell Q c := by
  have hL := nodesLam_of_face hF
  unfold ownCells at hc
  rw [Finset.mem_filter, Finset.mem_Ico] at hc
  obtain ⟨⟨h1, h2⟩, hown⟩ := hc
  intro q hq hcq
  have hqF := hQF hq
  rcases hw with rfl | ⟨u, hu, rfl⟩
  · exact hown _ (mem_ivs hqF) (inside_root hL (mem_ivs hqF)) hcq
  · obtain ⟨huF, huQ, hsub⟩ := rg_mem hu
    have huq : u ≠ q := by rintro rfl; exact huQ hq
    have hlam := (hF.2 u huF q hqF huq).2.1
    simp only at h1 h2
    unfold Lam Perp AST.Sub at hlam
    rcases hlam with hp | hs | hs
    · omega
    · exact hown _ (mem_ivs hqF) ⟨fun h => huq (iv_inj hF hqF huF h).symm, hs.1, hs.2⟩ hcq
    · exact hsub q hq hs

theorem res_owner {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) {u : ℕ × ℕ} (hu : GNode Q F u) {c : ℕ} (hc1 : u.1 ≤ c) (hc2 : c < u.2)
    (hres : ResCell Q c) : ∃ w, GNode Q F w ∧ AST.Sub u.1 u.2 w.1 w.2 ∧ c ∈ ownCells F w := by
  have hL := nodesLam_of_face hF
  have hne : ((nodes F).filter (fun N => AST.Sub u.1 u.2 N.1 N.2 ∧ N.1 ≤ c ∧ c < N.2)).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨gnode_nodes hu, ⟨le_refl _, le_refl _⟩, hc1, hc2⟩⟩
  obtain ⟨N, hNS, hmin⟩ := Finset.exists_min_image _ (fun N : ℕ × ℕ => N.2 - N.1) hne
  rw [Finset.mem_filter] at hNS
  obtain ⟨hN, hNu, hN1, hN2⟩ := hNS
  have hown : c ∈ ownCells F N := by
    unfold ownCells
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hN1, hN2⟩, ?_⟩
    intro K hK hKN hcK
    have hKn : K ∈ nodes F := by unfold nodes; exact Finset.mem_insert_of_mem hK
    have hm : N.2 - N.1 ≤ K.2 - K.1 :=
      hmin K (Finset.mem_filter.2 ⟨hKn, ⟨by have := hKN.2.1; unfold AST.Sub at hNu; omega,
        by have := hKN.2.2; unfold AST.Sub at hNu; omega⟩, hcK.1, hcK.2⟩)
    have hKb := hL.1 K hK
    unfold IsInterval at hKb
    have := inside_len hKN hKb.1
    omega
  refine ⟨N, ?_, hNu, hown⟩
  rcases mem_nodes hN with h | h
  · exact Or.inl h
  unfold ivs at h
  rw [Finset.mem_image] at h
  obtain ⟨x, hxF, rfl⟩ := h
  right
  refine ⟨x, ?_, rfl⟩
  unfold rootGroup
  rw [Finset.mem_filter]
  refine ⟨hxF, fun hxQ => hres x hxQ ⟨hN1, hN2⟩, fun q hq hs => ?_⟩
  unfold AST.Sub at hs
  exact hres q hq ⟨by simp only at hN1; omega, by simp only at hN2; omega⟩

/-- The cell just left of a non-root group node is residual. -/
theorem gnode_left_res {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) (h1 : 1 ≤ lo v) :
    ResCell Q (lo v - 1) := by
  obtain ⟨hvF, hvQ, hsub⟩ := rg_mem hv
  have hvb := (hF.1 v hvF).1
  unfold IsInterval at hvb
  intro q hq hcq
  have hqF := hQF hq
  have hvq : v ≠ q := by rintro rfl; exact hvQ hq
  have hlam := (hF.2 v hvF q hqF hvq).2.1
  unfold Lam Perp AST.Sub at hlam
  rcases hlam with hp | hs | hs
  · omega
  · omega
  · exact hsub q hq hs

/-- The cell just right of a non-root group node (when there is one) is residual. -/
theorem gnode_right_res {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) :
    ResCell Q (hi v) ∨ hi v = n / 2 + 1 := by
  obtain ⟨hvF, hvQ, hsub⟩ := rg_mem hv
  have hvb := (hF.1 v hvF).1
  unfold IsInterval at hvb
  by_cases he : hi v = n / 2 + 1
  · exact Or.inr he
  left
  intro q hq hcq
  have hqF := hQF hq
  have hvq : v ≠ q := by rintro rfl; exact hvQ hq
  have hlam := (hF.2 v hvF q hqF hvq).2.1
  unfold Lam Perp AST.Sub at hlam
  rcases hlam with hp | hs | hs
  · omega
  · omega
  · exact hsub q hq hs

/-- The number of residual cells left of `b`. -/
noncomputable def resCount {t m : ℕ} (Q : Finset (AV t m)) (b : ℕ) : ℕ :=
  ((Finset.range b).filter (fun c => ResCell Q c)).card

/-- A left end preceded by a residual cell is fixed by its residual count. -/
theorem left_end_det {t m : ℕ} {Q : Finset (AV t m)} {b b' : ℕ} (hb : b = 0 ∨ ResCell Q (b - 1))
    (hb' : b' = 0 ∨ ResCell Q (b' - 1)) (h : resCount Q b = resCount Q b') : b = b' := by
  have key : ∀ x y : ℕ, (y = 0 ∨ ResCell Q (y - 1)) → x < y → resCount Q x < resCount Q y := by
    intro x y hy hxy
    rcases hy with hy | hy
    · omega
    unfold resCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨y - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hy⟩, ?_⟩
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc ⊢
      exact ⟨by omega, hc.2⟩
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · have := key b b' hb' hlt; omega
  · exact heq
  · have := key b' b hb hgt; omega

/-- A right end followed by a residual cell (or the last leaf) is fixed by its residual count. -/
theorem right_end_det {t m : ℕ} {Q : Finset (AV t m)} {b b' : ℕ} (hb : ResCell Q b ∨ b = m + 1)
    (hb' : ResCell Q b' ∨ b' = m + 1) (hle : b ≤ m + 1) (hle' : b' ≤ m + 1)
    (h : resCount Q b = resCount Q b') : b = b' := by
  have key : ∀ x y : ℕ, (ResCell Q x ∨ x = m + 1) → y ≤ m + 1 → x < y → resCount Q x < resCount Q y := by
    intro x y hx hy hxy
    rcases hx with hx | hx
    · unfold resCount
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_range.2 hxy, hx⟩, ?_⟩
        rw [Finset.mem_filter, Finset.mem_range]
        omega
      · intro c hc
        rw [Finset.mem_filter, Finset.mem_range] at hc ⊢
        exact ⟨by omega, hc.2⟩
    · omega
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · have := key b b' hb hle' hlt; omega
  · exact heq
  · have := key b' b hb' hle hgt; omega

/-- The number of residual cells `c` with `a ≤ c < b`. -/
noncomputable def cnt {t m : ℕ} (Q : Finset (AV t m)) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun c => ResCell Q c)).card

theorem resCount_add {t m : ℕ} (Q : Finset (AV t m)) {a b : ℕ} (h : a ≤ b) :
    resCount Q b = resCount Q a + cnt Q a b := by
  unfold resCount cnt
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) h,
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 a b)

/-- DEC: for a group node `P` and a bound `b` in `P` that cuts no child of `P`, the residual cells of `P` below `b` are the
own cells of `P` below `b` and the residual cells of the group children of `P` left of `b`. -/
theorem dec {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {P : ℕ × ℕ} (hP : GNode Q F P) {b : ℕ} (hb1 : P.1 ≤ b)
    (hb2 : b ≤ P.2) (hns : ∀ K, IsParent F P K → K.2 ≤ b ∨ b ≤ K.1) :
    cnt Q P.1 b = ((ownCells F P).filter (fun c => c < b)).card +
      ∑ K ∈ (ivs F).filter (fun K => IsParent F P K ∧ GNode Q F K ∧ K.2 ≤ b), cnt Q K.1 K.2 := by
  have hL := nodesLam_of_face hF
  have hPn := gnode_nodes hP
  set CH := (ivs F).filter (fun K => IsParent F P K ∧ GNode Q F K ∧ K.2 ≤ b) with hCH
  have hsplit : (Finset.Ico P.1 b).filter (fun c => ResCell Q c) =
      ((ownCells F P).filter (fun c => c < b)) ∪ CH.biUnion (fun K => (Finset.Ico K.1 K.2).filter (fun c => ResCell Q c)) := by
    ext c
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hres⟩
      by_cases hown : c ∈ ownCells F P
      · exact Or.inl ⟨hown, h2⟩
      right
      have hown' := hown
      unfold ownCells at hown'
      rw [Finset.mem_filter, Finset.mem_Ico] at hown'
      push_neg at hown'
      obtain ⟨K', hK', hK'P, hc1, hc2⟩ := hown' ⟨h1, by omega⟩
      obtain ⟨K, hK, hK1, hK2⟩ := exists_child hL hPn hK' hK'P
      rcases S71_child hF hQF hP hK with ⟨v, hv, hvK⟩ | ⟨q, hq, hqK⟩
      · have hKG : GNode Q F K := Or.inr ⟨v, hv, hvK⟩
        have hKb : K.2 ≤ b := by
          rcases hns K hK with h | h
          · exact h
          · omega
        refine ⟨K, Finset.mem_filter.2 ⟨hK.2.1, hK, hKG, hKb⟩, ?_⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hres⟩
      · exfalso
        apply hres q hq.1
        rw [← hqK] at hK1 hK2
        simp only at hK1 hK2
        exact ⟨by omega, by omega⟩
    · rintro (⟨hown, hcb⟩ | ⟨K, hK, hcK⟩)
      · have hres := own_gnode_res hF hQF hP hown
        unfold ownCells at hown
        rw [Finset.mem_filter, Finset.mem_Ico] at hown
        exact ⟨⟨hown.1.1, hcb⟩, hres⟩
      · rw [hCH, Finset.mem_filter] at hK
        rw [Finset.mem_filter, Finset.mem_Ico] at hcK
        have hKP := hK.2.1.2.2.1
        exact ⟨⟨by have := hKP.2.1; omega, by have := hK.2.2.2; omega⟩, hcK.2⟩
  have hdisj : Disjoint ((ownCells F P).filter (fun c => c < b))
      (CH.biUnion (fun K => (Finset.Ico K.1 K.2).filter (fun c => ResCell Q c))) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_biUnion] at hc'
    obtain ⟨K, hK, hcK⟩ := hc'
    rw [hCH, Finset.mem_filter] at hK
    rw [Finset.mem_filter, Finset.mem_Ico] at hcK
    have hown := hc.1
    unfold ownCells at hown
    rw [Finset.mem_filter] at hown
    exact hown.2 K hK.1 hK.2.1.2.2.1 hcK.1
  have hpd : (CH : Set (ℕ × ℕ)).PairwiseDisjoint (fun K => (Finset.Ico K.1 K.2).filter (fun c => ResCell Q c)) := by
    intro K hK K' hK' hne
    show Disjoint ((Finset.Ico K.1 K.2).filter (fun c => ResCell Q c)) ((Finset.Ico K'.1 K'.2).filter (fun c => ResCell Q c))
    rw [Finset.mem_coe, hCH, Finset.mem_filter] at hK hK'
    apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [Finset.mem_Ico] at h1 h2
    rcases children_perp hL hK.2.1 hK'.2.1 hne with h | h <;> omega
  unfold cnt
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpd]

/-! ## SA.4: two completions of `Q` with the same abstract root-group tree (root label; for each group label, the label of
its parent and its slot) have the same root group.  No rank, no marks, no normality. -/

/-- The abstract root-group trees of `F` and `F'` agree (one direction; use it both ways). -/
def SameTree {t m : ℕ} (Q F F' : Finset (AV t m)) : Prop :=
  resid F (0, m + 1) = resid F' (0, m + 1) ∧
  (∀ I, GNode Q F I → ∃ I', GNode Q F' I' ∧ resid F' I' = resid F I) ∧
  (∀ I J I' J', GNode Q F J → GNode Q F' J' → IsParent F I J → IsParent F' I' J' → resid F J = resid F' J' →
    resid F I = resid F' I' ∧ slotOf F I J = slotOf F' I' J')

theorem gnode_ivs {t m : ℕ} {Q F : Finset (AV t m)} {W : ℕ × ℕ} (hW : GNode Q F W) (hWr : W ≠ (0, m + 1)) :
    W ∈ ivs F := by
  rcases mem_nodes (gnode_nodes hW) with h | h
  · exact absurd h hWr
  · exact h

theorem transport {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {Q F F' : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hS : SameTree Q F F') {W : ℕ × ℕ} (hW : GNode Q F W)
    (hWr : W ≠ (0, n / 2 + 1)) :
    ∃ W', GNode Q F' W' ∧ resid F' W' = resid F W ∧ W' ≠ (0, n / 2 + 1) := by
  obtain ⟨W', hW', hl⟩ := hS.2.1 W hW
  refine ⟨W', hW', hl, ?_⟩
  rintro rfl
  exact hWr (node_inj hT (gnode_nodes hW) (root_mem_nodes F) (by rw [← hl, hS.1]))

theorem gnode_parent {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) {W : ℕ × ℕ} (hW : GNode Q F W) (hWr : W ≠ (0, n / 2 + 1)) :
    ∃ P, IsParent F P W ∧ GNode Q F P := by
  have hL := nodesLam_of_face hF
  obtain ⟨P, hP⟩ := parent_exists hL (gnode_ivs hW hWr)
  obtain ⟨v, hv, rfl⟩ := gnode_rg hW hWr
  exact ⟨P, hP, (rg_parent hv hP).elim Or.inl (fun h => Or.inr h)⟩

/-- CEQ: group nodes with the same label hold the same number of residual cells. -/
theorem ceq {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hS : SameTree Q F F') (hS' : SameTree Q F' F) :
    ∀ k, ∀ K, GNode Q F K → K ≠ (0, n / 2 + 1) → K.2 - K.1 = k →
      ∀ K', GNode Q F' K' → resid F' K' = resid F K → cnt Q K.1 K.2 = cnt Q K'.1 K'.2 := by
  have hL := nodesLam_of_face hF
  have hL' := nodesLam_of_face hF'
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro K hK hKr hk K' hK' hl
    have hK'r : K' ≠ (0, n / 2 + 1) := by
      rintro rfl
      exact hKr (node_inj hT (gnode_nodes hK) (root_mem_nodes F) (by rw [← hl, hS.1]))
    have hKb := node_bounds hL (gnode_nodes hK)
    have hK'b := node_bounds hL' (gnode_nodes hK')
    have hd := dec hF hQF hK (le_of_lt hKb.1) le_rfl (fun W hW => Or.inl hW.2.2.1.2.2)
    have hd' := dec hF' hQF' hK' (le_of_lt hK'b.1) le_rfl (fun W hW => Or.inl hW.2.2.1.2.2)
    have hw : ((ownCells F K).filter (fun c => c < K.2)).card = adj n L pos cL cR (resid F K) := by
      rw [← width_eq_adj hL hT (gnode_nodes hK)]
      unfold width
      congr 1
      apply Finset.filter_true_of_mem
      intro c hc
      unfold ownCells at hc
      rw [Finset.mem_filter, Finset.mem_Ico] at hc
      exact hc.1.2
    have hw' : ((ownCells F' K').filter (fun c => c < K'.2)).card = adj n L pos cL cR (resid F' K') := by
      rw [← width_eq_adj hL' hT' (gnode_nodes hK')]
      unfold width
      congr 1
      apply Finset.filter_true_of_mem
      intro c hc
      unfold ownCells at hc
      rw [Finset.mem_filter, Finset.mem_Ico] at hc
      exact hc.1.2
    rw [hd, hd', hw, hw', hl]
    congr 1
    have ex : ∀ W ∈ (ivs F).filter (fun W => IsParent F K W ∧ GNode Q F W ∧ W.2 ≤ K.2),
        ∃ W', GNode Q F' W' ∧ resid F' W' = resid F W ∧ W' ≠ (0, n / 2 + 1) := by
      intro W hW
      rw [Finset.mem_filter] at hW
      exact transport hT hS hW.2.2.1 (ivs_ne_root hL hW.1)
    apply Finset.sum_bij (fun W hW => Classical.choose (ex W hW))
    · intro W hW
      obtain ⟨hW'G, hW'l, hW'r⟩ := Classical.choose_spec (ex W hW)
      rw [Finset.mem_filter] at hW ⊢
      obtain ⟨P', hP', -⟩ := gnode_parent hF' hW'G hW'r
      have h3 := hS.2.2 K W P' _ hW.2.2.1 hW'G hW.2.1 hP' hW'l.symm
      have hPK : P' = K' := node_inj hT' hP'.1 (gnode_nodes hK') (by rw [← h3.1, hl])
      rw [hPK] at hP'
      exact ⟨gnode_ivs hW'G hW'r, hP', hW'G, hP'.2.2.1.2.2⟩
    · intro W1 hW1 W2 hW2 he
      have s1 := (Classical.choose_spec (ex W1 hW1)).2.1
      have s2 := (Classical.choose_spec (ex W2 hW2)).2.1
      rw [Finset.mem_filter] at hW1 hW2
      exact node_inj hT (gnode_nodes hW1.2.2.1) (gnode_nodes hW2.2.2.1) (by rw [← s1, ← s2, he])
    · intro W' hW'
      rw [Finset.mem_filter] at hW'
      obtain ⟨W, hW, hWl⟩ := hS'.2.1 W' hW'.2.2.1
      have hWr : W ≠ (0, n / 2 + 1) := by
        rintro rfl
        exact ivs_ne_root hL' hW'.1
          (node_inj hT' (gnode_nodes hW'.2.2.1) (root_mem_nodes F') (by rw [← hWl, hS'.1]))
      obtain ⟨P, hP, -⟩ := gnode_parent hF hW hWr
      have h3 := hS'.2.2 K' W' P W hW'.2.2.1 hW hW'.2.1 hP hWl.symm
      have hPK : P = K := node_inj hT hP.1 (gnode_nodes hK) (by rw [← h3.1, hl])
      rw [hPK] at hP
      have hWmem : W ∈ (ivs F).filter (fun W => IsParent F K W ∧ GNode Q F W ∧ W.2 ≤ K.2) :=
        Finset.mem_filter.2 ⟨gnode_ivs hW hWr, hP, hW, hP.2.2.1.2.2⟩
      refine ⟨W, hWmem, ?_⟩
      obtain ⟨hcG, hcl, -⟩ := Classical.choose_spec (ex W hWmem)
      exact node_inj hT' (gnode_nodes hcG) (gnode_nodes hW'.2.2.1) (by rw [hcl, hWl])
    · intro W hW
      obtain ⟨hcG, hcl, -⟩ := Classical.choose_spec (ex W hW)
      rw [Finset.mem_filter] at hW
      have hWb := hL.1 W hW.1
      unfold IsInterval at hWb
      have hlen : W.2 - W.1 < K.2 - K.1 := inside_len hW.2.1.2.2.1 hWb.1
      exact ih _ (by omega) W hW.2.2.1 (ivs_ne_root hL hW.1) rfl _ hcG hcl

theorem left_iff_slot {t m : ℕ} {F : Finset (AV t m)} (hL : NodesLam F) {P K J : ℕ × ℕ}
    (hK : IsParent F P K) (hJ : IsParent F P J) : K.2 ≤ J.1 ↔ slotOf F P K < slotOf F P J := by
  have hKb := hL.1 K hK.2.1
  have hJb := hL.1 J hJ.2.1
  unfold IsInterval at hKb hJb
  constructor
  · intro h
    have hne : K ≠ J := by rintro rfl; omega
    rcases children_perp hL hK hJ hne with h1 | h1
    · exact slot_lt_of_left hL hK hJ h1
    · omega
  · intro h
    have hne : K ≠ J := by rintro rfl; omega
    rcases children_perp hL hK hJ hne with h1 | h1
    · omega
    · have := slot_lt_of_left hL hJ hK h1; omega

/-- The strict ancestors of a node. -/
noncomputable def anc {t m : ℕ} (F : Finset (AV t m)) (J : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (nodes F).filter (fun N => Inside J N)

theorem anc_lt {t m : ℕ} {F : Finset (AV t m)} {P J : ℕ × ℕ} (hP : IsParent F P J) :
    (anc F P).card < (anc F J).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨P, ?_, ?_⟩
    · unfold anc; rw [Finset.mem_filter]; exact ⟨hP.1, hP.2.2.1⟩
    · unfold anc; rw [Finset.mem_filter]; intro h; exact h.2.1 rfl
  · intro N hN
    unfold anc at hN ⊢
    rw [Finset.mem_filter] at hN ⊢
    obtain ⟨hne1, h11, h12⟩ := hP.2.2.1
    obtain ⟨hne2, h21, h22⟩ := hN.2
    refine ⟨hN.1, ?_, by omega, by omega⟩
    intro hJN
    apply hne1
    rw [hJN] at h11 h12 ⊢
    exact Prod.ext (by omega) (by omega)

/-- a group node of `F` and a group node of `F'` with the same label are the same interval. -/
theorem main_eq {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hS : SameTree Q F F') (hS' : SameTree Q F' F) :
    ∀ k, ∀ J, GNode Q F J → J ≠ (0, n / 2 + 1) → (anc F J).card = k →
      ∀ J', GNode Q F' J' → resid F' J' = resid F J → J = J' := by
  have hL := nodesLam_of_face hF
  have hL' := nodesLam_of_face hF'
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro J hJ hJr hk J' hJ' hl
    have hJ'r : J' ≠ (0, n / 2 + 1) := by
      rintro rfl
      exact hJr (node_inj hT (gnode_nodes hJ) (root_mem_nodes F) (by rw [← hl, hS.1]))
    obtain ⟨P, hP, hPG⟩ := gnode_parent hF hJ hJr
    obtain ⟨P', hP', hP'G⟩ := gnode_parent hF' hJ' hJ'r
    have h3 := hS.2.2 P J P' J' hJ hJ' hP hP' hl.symm
    have hPP : P = P' := by
      by_cases hPr : P = (0, n / 2 + 1)
      · have : P' = (0, n / 2 + 1) :=
          node_inj hT' hP'.1 (root_mem_nodes F') (by rw [← h3.1, hPr, hS.1])
        rw [hPr, this]
      · exact ih _ (by rw [← hk]; exact anc_lt hP) P hPG hPr rfl P' hP'G h3.1.symm
    subst hPP
    have hJb := hL.1 J (gnode_ivs hJ hJr)
    have hJ'b := hL'.1 J' (gnode_ivs hJ' hJ'r)
    unfold IsInterval at hJb hJ'b
    have hns : ∀ K, IsParent F P K → K.2 ≤ J.1 ∨ J.1 ≤ K.1 := by
      intro K hK
      by_cases hKJ : K = J
      · right; rw [hKJ]
      · rcases children_perp hL hK hP hKJ with h1 | h1
        · left; omega
        · right; omega
    have hns' : ∀ K, IsParent F' P K → K.2 ≤ J'.1 ∨ J'.1 ≤ K.1 := by
      intro K hK
      by_cases hKJ : K = J'
      · right; rw [hKJ]
      · rcases children_perp hL' hK hP' hKJ with h1 | h1
        · left; omega
        · right; omega
    have hd := dec hF hQF hPG hP.2.2.1.2.1 (by have := hP.2.2.1.2.2; omega) hns
    have hd' := dec hF' hQF' hP'G hP'.2.2.1.2.1 (by have := hP'.2.2.1.2.2; omega) hns'
    have hsum : ∑ K ∈ (ivs F).filter (fun K => IsParent F P K ∧ GNode Q F K ∧ K.2 ≤ J.1), cnt Q K.1 K.2 =
        ∑ K ∈ (ivs F').filter (fun K => IsParent F' P K ∧ GNode Q F' K ∧ K.2 ≤ J'.1), cnt Q K.1 K.2 := by
      have ex : ∀ W ∈ (ivs F).filter (fun K => IsParent F P K ∧ GNode Q F K ∧ K.2 ≤ J.1),
          ∃ W', GNode Q F' W' ∧ resid F' W' = resid F W ∧ W' ≠ (0, n / 2 + 1) := by
        intro W hW
        rw [Finset.mem_filter] at hW
        exact transport hT hS hW.2.2.1 (ivs_ne_root hL hW.1)
      apply Finset.sum_bij (fun W hW => Classical.choose (ex W hW))
      · intro W hW
        obtain ⟨hW'G, hW'l, hW'r⟩ := Classical.choose_spec (ex W hW)
        rw [Finset.mem_filter] at hW ⊢
        obtain ⟨P2, hP2, -⟩ := gnode_parent hF' hW'G hW'r
        have h4 := hS.2.2 P W P2 _ hW.2.2.1 hW'G hW.2.1 hP2 hW'l.symm
        have hP2P : P2 = P := node_inj hT' hP2.1 hP'.1 (by rw [← h4.1, h3.1])
        rw [hP2P] at hP2 h4
        refine ⟨gnode_ivs hW'G hW'r, hP2, hW'G, ?_⟩
        rw [left_iff_slot hL' hP2 hP', ← h4.2, ← h3.2]
        exact (left_iff_slot hL hW.2.1 hP).1 hW.2.2.2
      · intro W1 hW1 W2 hW2 he
        have s1 := (Classical.choose_spec (ex W1 hW1)).2.1
        have s2 := (Classical.choose_spec (ex W2 hW2)).2.1
        rw [Finset.mem_filter] at hW1 hW2
        exact node_inj hT (gnode_nodes hW1.2.2.1) (gnode_nodes hW2.2.2.1) (by rw [← s1, ← s2, he])
      · intro W' hW'
        rw [Finset.mem_filter] at hW'
        obtain ⟨W, hW, hWl⟩ := hS'.2.1 W' hW'.2.2.1
        have hWr : W ≠ (0, n / 2 + 1) := by
          rintro rfl
          exact ivs_ne_root hL' hW'.1
            (node_inj hT' (gnode_nodes hW'.2.2.1) (root_mem_nodes F') (by rw [← hWl, hS'.1]))
        obtain ⟨P2, hP2, -⟩ := gnode_parent hF hW hWr
        have h4 := hS'.2.2 P W' P2 W hW'.2.2.1 hW hW'.2.1 hP2 hWl.symm
        have hP2P : P2 = P := node_inj hT hP2.1 hP.1 (by rw [← h4.1, h3.1])
        rw [hP2P] at hP2 h4
        have hWmem : W ∈ (ivs F).filter (fun K => IsParent F P K ∧ GNode Q F K ∧ K.2 ≤ J.1) := by
          refine Finset.mem_filter.2 ⟨gnode_ivs hW hWr, hP2, hW, ?_⟩
          rw [left_iff_slot hL hP2 hP, ← h4.2, h3.2]
          exact (left_iff_slot hL' hW'.2.1 hP').1 hW'.2.2.2
        refine ⟨W, hWmem, ?_⟩
        obtain ⟨hcG, hcl, -⟩ := Classical.choose_spec (ex W hWmem)
        exact node_inj hT' (gnode_nodes hcG) (gnode_nodes hW'.2.2.1) (by rw [hcl, hWl])
      · intro W hW
        obtain ⟨hcG, hcl, -⟩ := Classical.choose_spec (ex W hW)
        rw [Finset.mem_filter] at hW
        exact ceq hF hT hQF hF' hT' hQF' hS hS' _ W hW.2.2.1 (ivs_ne_root hL hW.1) rfl _ hcG hcl
    have hsl := h3.2
    unfold slotOf at hsl
    have hc1 : cnt Q P.1 J.1 = cnt Q P.1 J'.1 := by
      rw [hd, hd', hsum, hsl]
    have hr1 : resCount Q J.1 = resCount Q J'.1 := by
      rw [resCount_add Q hP.2.2.1.2.1, resCount_add Q hP'.2.2.1.2.1, hc1]
    obtain ⟨v, hv, hvJ⟩ := gnode_rg hJ hJr
    obtain ⟨v', hv', hvJ'⟩ := gnode_rg hJ' hJ'r
    have hlo : lo v = J.1 := congrArg Prod.fst hvJ
    have hhi : hi v = J.2 := congrArg Prod.snd hvJ
    have hlo' : lo v' = J'.1 := congrArg Prod.fst hvJ'
    have hhi' : hi v' = J'.2 := congrArg Prod.snd hvJ'
    have hb : J.1 = 0 ∨ ResCell Q (J.1 - 1) := by
      by_cases h0 : J.1 = 0
      · exact Or.inl h0
      · right; have := gnode_left_res hF hQF hv (by omega); rwa [hlo] at this
    have hb' : J'.1 = 0 ∨ ResCell Q (J'.1 - 1) := by
      by_cases h0 : J'.1 = 0
      · exact Or.inl h0
      · right; have := gnode_left_res hF' hQF' hv' (by omega); rwa [hlo'] at this
    have h1eq : J.1 = J'.1 := left_end_det hb hb' hr1
    have hc2 : cnt Q J.1 J.2 = cnt Q J'.1 J'.2 :=
      ceq hF hT hQF hF' hT' hQF' hS hS' _ J hJ hJr rfl J' hJ' hl
    have hr2 : resCount Q J.2 = resCount Q J'.2 := by
      rw [resCount_add Q (le_of_lt hJb.1), resCount_add Q (le_of_lt hJ'b.1), hr1, hc2]
    have he : ResCell Q J.2 ∨ J.2 = n / 2 + 1 := by
      have := gnode_right_res hF hQF hv; rwa [hhi] at this
    have he' : ResCell Q J'.2 ∨ J'.2 = n / 2 + 1 := by
      have := gnode_right_res hF' hQF' hv'; rwa [hhi'] at this
    have h2eq : J.2 = J'.2 := right_end_det he he' hJb.2.1 hJ'b.2.1 hr2
    exact Prod.ext h1eq h2eq

theorem prim_sub {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) {u w : AV t (n / 2)} (hu : u ∈ F) (hw : w ∈ F)
    (h : AST.Sub (lo u) (hi u) (lo w) (hi w)) : prim w ⊆ prim u := by
  by_cases hne : w = u
  · rw [hne]
  · exact (hF.2 w hw u hu hne).2.2.2.1 h

theorem mem_resid_of {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (hI : I ≠ (0, m + 1)) {C : Fin t}
    {w : AV t m} (hw : w ∈ F) (hwI : (lo w, hi w) = I) (hC : C ∈ prim w)
    (hn : ∀ u ∈ F, Inside (lo u, hi u) I → C ∉ prim u) : C ∈ resid F I := by
  unfold resid
  rw [if_neg hI, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_biUnion]
  refine ⟨⟨w, ?_, hC⟩, ?_⟩
  · simp only [Finset.mem_filter]; exact ⟨hw, hwI⟩
  · rintro ⟨u, hu, hCu⟩
    simp only [Finset.mem_filter] at hu
    exact hn u hu.1 hu.2 hCu

theorem not_sub_root {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)}
    (hv : ValidVertex n L pos v) : ¬ AST.Sub (lo v) (hi v) 0 (n / 2 + 1) := by
  have hI := hv.1
  unfold IsInterval at hI
  unfold AST.Sub
  omega

/-- The primary set of a root-group vertex: the labels of the group nodes inside it and the primary sets of the vertices of
`Q` inside it. -/
theorem prim_formula {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {v : AV t (n / 2)} (hv : v ∈ rootGroup Q F) (C : Fin t) :
    C ∈ prim v ↔ (∃ K, GNode Q F K ∧ AST.Sub (lo v) (hi v) K.1 K.2 ∧ C ∈ resid F K) ∨
      (∃ q ∈ Q, AST.Sub (lo v) (hi v) (lo q) (hi q) ∧ C ∈ prim q) := by
  obtain ⟨hvF, hvQ, hvsub⟩ := rg_mem hv
  constructor
  · intro hC
    have hne : (F.filter (fun w => AST.Sub (lo v) (hi v) (lo w) (hi w) ∧ C ∈ prim w)).Nonempty :=
      ⟨v, Finset.mem_filter.2 ⟨hvF, ⟨le_rfl, le_rfl⟩, hC⟩⟩
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ (fun w => hi w - lo w) hne
    rw [Finset.mem_filter] at hw
    obtain ⟨hwF, hwv, hCw⟩ := hw
    have hwb := (hF.1 w hwF).1
    unfold IsInterval at hwb
    by_cases hwQ : w ∈ Q
    · exact Or.inr ⟨w, hwQ, hwv, hCw⟩
    by_cases hin : ∃ q ∈ Q, AST.Sub (lo q) (hi q) (lo w) (hi w)
    · obtain ⟨q, hq, hqw⟩ := hin
      right
      refine ⟨q, hq, ?_, prim_sub hF (hQF hq) hwF hqw hCw⟩
      have hqv : v ≠ q := by rintro rfl; exact hvQ hq
      have hlam := (hF.2 v hvF q (hQF hq) hqv).2.1
      have hvs := hvsub q hq
      unfold Lam Perp AST.Sub at hlam
      unfold AST.Sub at hqw hwv hvs ⊢
      rcases hlam with hp | hs | hs
      · omega
      · exact hs
      · exact absurd hs hvs
    · push_neg at hin
      left
      have hwrg : w ∈ rootGroup Q F := by
        unfold rootGroup; rw [Finset.mem_filter]; exact ⟨hwF, hwQ, hin⟩
      refine ⟨(lo w, hi w), Or.inr ⟨w, hwrg, rfl⟩, hwv, ?_⟩
      apply mem_resid_of (vertex_ne_root (hF.1 w hwF)) hwF rfl hCw
      intro u hu hui hCu
      obtain ⟨hne', h1, h2⟩ := hui
      simp only at h1 h2
      have hub := (hF.1 u hu).1
      unfold IsInterval at hub
      have humem : u ∈ F.filter (fun w => AST.Sub (lo v) (hi v) (lo w) (hi w) ∧ C ∈ prim w) := by
        rw [Finset.mem_filter]
        refine ⟨hu, ?_, hCu⟩
        unfold AST.Sub at hwv ⊢
        omega
      have hm := hmin u humem
      apply hne'
      exact Prod.ext (show lo u = lo w by omega) (show hi u = hi w by omega)
  · rintro (⟨K, hK, hKv, hCK⟩ | ⟨q, hq, hqv, hCq⟩)
    · rcases hK with hKr | ⟨u, hu, rfl⟩
      · exfalso
        rw [hKr] at hKv
        exact not_sub_root (hF.1 v hvF) hKv
      · obtain ⟨huF, -, -⟩ := rg_mem hu
        exact prim_sub hF hvF huF hKv (resid_sub_prim hF huF hCK)
    · exact prim_sub hF hvF (hQF hq) hqv hCq

/-- SA.4: two completions of `Q` in one piece with the same abstract root-group tree have the same root group. -/
theorem sa4_sub {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {Q F F' : Finset (AV t (n / 2))}
    (hFp : F ∈ piece n L pos cL cR gX gY) (hF'p : F' ∈ piece n L pos cL cR gX gY)
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hS : SameTree Q F F') (hS' : SameTree Q F' F) : rootGroup Q F ⊆ rootGroup Q F' := by
  intro v hv
  obtain ⟨hvF, -, -⟩ := rg_mem hv
  have hvG : GNode Q F (lo v, hi v) := Or.inr ⟨v, hv, rfl⟩
  have hvr := vertex_ne_root (hF.1 v hvF)
  obtain ⟨J', hJ'G, hJ'l, hJ'r⟩ := transport hT hS hvG hvr
  have hJJ := main_eq hF hT hQF hF' hT' hQF' hS hS' _ _ hvG hvr rfl J' hJ'G hJ'l
  obtain ⟨v', hv', hv'J⟩ := gnode_rg hJ'G hJ'r
  obtain ⟨hv'F, -, -⟩ := rg_mem hv'
  have hiv : (lo v, hi v) = (lo v', hi v') := by rw [hJJ, hv'J]
  have hlo : lo v = lo v' := congrArg Prod.fst hiv
  have hhi : hi v = hi v' := congrArg Prod.snd hiv
  have hpr : prim v = prim v' := by
    ext C
    rw [prim_formula hF hQF hv, prim_formula hF' hQF' hv', ← hlo, ← hhi]
    constructor
    · rintro (⟨K, hK, hKv, hCK⟩ | h)
      · left
        have hKr : K ≠ (0, n / 2 + 1) := by
          rintro rfl
          exact not_sub_root (hF.1 v hvF) hKv
        obtain ⟨K', hK'G, hK'l, -⟩ := transport hT hS hK hKr
        have hKK := main_eq hF hT hQF hF' hT' hQF' hS hS' _ K hK hKr rfl K' hK'G hK'l
        rw [← hKK] at hK'G hK'l
        exact ⟨K, hK'G, hKv, by rw [hK'l]; exact hCK⟩
      · exact Or.inr h
    · rintro (⟨K', hK', hKv, hCK⟩ | h)
      · left
        have hKr : K' ≠ (0, n / 2 + 1) := by
          rintro rfl
          exact not_sub_root (hF.1 v hvF) hKv
        obtain ⟨K, hKG, hKl, -⟩ := transport hT' hS' hK' hKr
        have hKr2 : K ≠ (0, n / 2 + 1) := by
          rintro rfl
          exact hKr (node_inj hT' (gnode_nodes hK') (root_mem_nodes F') (by rw [← hKl, hS'.1]))
        have hKK := main_eq hF hT hQF hF' hT' hQF' hS hS' _ K hKG hKr2 rfl K' hK' hKl.symm
        rw [hKK] at hKG hKl
        exact ⟨K', hKG, hKv, by rw [hKl]; exact hCK⟩
      · exact Or.inr h
  have hvv : v = v' := SA3_vertex_eq hFp hF'p hvF hv'F hlo hhi hpr
  rw [hvv]
  exact hv'

def OUT6 : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F F' : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' → Q ⊆ F → Q ⊆ F' →
    IsNew n L pos cL cR BL BR BX BY Q →
    NormalAt L pos cL cR BL BR BX BY none Q F → NormalAt L pos cL cR BL BR BX BY none Q F' →
    IsWTree n L pos cL cR (ivs F) (resid F) → IsWTree n L pos cL cR (ivs F') (resid F') →
    SameTree Q F F'

theorem c4uniq_of_out6 (h6 : OUT6) : C4UNIQ := by
  intro hC1 n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF'
  have hT := (hC1 n t L pos cL cR gX gY hOA).1 F hFf
  have hT' := (hC1 n t L pos cL cR gX gY hOA).1 F' hF'f
  have hS := h6 n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF' hT hT'
  have hS' := h6 n t L pos cL cR gX gY BL BR BX BY Q F' F hOA hB hF'f hFf hQF' hQF hN hNF' hNF hT' hT
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  exact Finset.Subset.antisymm (sa4_sub hFf.1 hF'f.1 hF hT hQF hF' hT' hQF' hS hS')
    (sa4_sub hF'f.1 hFf.1 hF' hT' hQF' hF hT hQF hS' hS)

theorem resid_nonempty {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {F : Finset (AV t (n / 2))}
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {I : ℕ × ℕ} (hI : I ∈ nodes F) (hIr : I ≠ (0, n / 2 + 1)) :
    (resid F I).Nonempty := by
  have hl : resid F I ∈ labels L pos cL cR := hT.2.2.1.mapsTo (Finset.mem_coe.2 hI)
  have hord : resid F I ∈ ordUnits L pos cL cR := by
    unfold labels at hl
    split_ifs at hl with hN
    · exact hl
    · rw [Finset.mem_insert] at hl
      rcases hl with hg | hg
      · exfalso
        apply hIr
        exact node_inj hT hI (root_mem_nodes F) (by rw [hg, hT.2.2.2.2.2.2.2.2.2.2.2.2 hN])
      · exact hg
  unfold ordUnits at hord
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image] at hord
  rcases hord with (⟨j, -, hj⟩ | ⟨j, -, hj⟩) | ⟨C, -, hC⟩
  · rw [← hj]; exact unitOf_nonempty cL j
  · rw [← hj]; exact unitOf_nonempty cR j
  · rw [← hC]; exact Finset.singleton_nonempty C

theorem label_transport {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) {I : ℕ × ℕ} (hI : GNode Q F I) :
    ∃ I', GNode Q F' I' ∧ resid F' I' = resid F I := by
  by_cases hIr : I = (0, n / 2 + 1)
  · exact ⟨(0, n / 2 + 1), Or.inl rfl, by rw [hIr, hroot]⟩
  have hl : resid F I ∈ labels L pos cL cR := hT.2.2.1.mapsTo (Finset.mem_coe.2 (gnode_nodes hI))
  obtain ⟨I', hI', hl'⟩ := label_node_exists hT' hl
  refine ⟨I', ?_, hl'⟩
  by_cases hI'r : I' = (0, n / 2 + 1)
  · exact Or.inl hI'r
  rw [SA0_gnode_iff hF' hQF' hI' (resid_nonempty hT' hI' hI'r), hl']
  exact gnode_disj hF hQF hI

/-- the root label when `ne = 0`, and for group nodes with the same
label their parents have the same label and they sit in the same slot. -/
def OUT6core : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F F' : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' → Q ⊆ F → Q ⊆ F' →
    IsNew n L pos cL cR BL BR BX BY Q →
    NormalAt L pos cL cR BL BR BX BY none Q F → NormalAt L pos cL cR BL BR BX BY none Q F' →
    IsWTree n L pos cL cR (ivs F) (resid F) → IsWTree n L pos cL cR (ivs F') (resid F') →
    (setN L pos = ∅ → resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) ∧
    (∀ I J I' J', GNode Q F J → GNode Q F' J' → IsParent F I J → IsParent F' I' J' → resid F J = resid F' J' →
      resid F I = resid F' I' ∧ slotOf F I J = slotOf F' I' J')

theorem out6_of_core (h : OUT6core) : OUT6 := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF' hT hT'
  obtain ⟨h1, h3⟩ := h n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF' hT hT'
  have hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1) := by
    by_cases hNe : setN L pos = ∅
    · exact h1 hNe
    · rw [hT.2.2.2.2.2.2.2.2.2.2.2.2 hNe, hT'.2.2.2.2.2.2.2.2.2.2.2.2 hNe]
  exact ⟨hroot, fun I hI => label_transport (facet_face hFf) hT hQF (facet_face hF'f) hT' hQF' hroot hI, h3⟩

theorem cyc_tri {t : ℕ} (L : Fin t → ℕ) {C D : Fin t} (h : C ≠ D) : CycLt L C D ∨ CycLt L D C := by
  unfold CycLt
  have : C.val ≠ D.val := fun h' => h (Fin.ext h')
  rw [Fin.lt_iff_val_lt_val, Fin.lt_iff_val_lt_val]
  omega

theorem filt_lt {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {C D : Fin t} (hCE : C ∈ setE L pos)
    (h : CycLt L C D) :
    ((setE L pos).filter (fun X => CycLt L X C)).card < ((setE L pos).filter (fun X => CycLt L X D)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨C, Finset.mem_filter.2 ⟨hCE, h⟩, ?_⟩
    rw [Finset.mem_filter]
    intro hc
    have h2 := hc.2
    unfold CycLt at h2
    rw [Fin.lt_iff_val_lt_val] at h2
    omega
  · intro X hX
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨hX.1, ?_⟩
    have h2 := hX.2
    unfold CycLt at h h2 ⊢
    rw [Fin.lt_iff_val_lt_val] at h h2 ⊢
    omega

theorem evPos_inj {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {C D : Fin t} (hC : C ∈ setE L pos)
    (hD : D ∈ setE L pos) (h : evPos L pos none C = evPos L pos none D) : C = D := by
  by_contra hne
  have e1 : ¬ ((none : Option (Fin t)) = some C) := fun h' => Option.some_ne_none _ h'.symm
  have e2 : ¬ ((none : Option (Fin t)) = some D) := fun h' => Option.some_ne_none _ h'.symm
  unfold evPos at h
  rw [if_neg e1, if_neg e2] at h
  rcases cyc_tri L hne with h1 | h1
  · have := filt_lt (pos := pos) hC h1; omega
  · have := filt_lt (pos := pos) hD h1; omega

theorem gnode_rank_inj {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I I' : ℕ × ℕ} (hI : GNode Q F I) (hI' : GNode Q F' I')
    (hr : I ≠ (0, n / 2 + 1) ∨ setN L pos = ∅) (hr' : I' ≠ (0, n / 2 + 1) ∨ setN L pos = ∅)
    (heq : rankOf L pos cL cR BL BR BX BY none (resid F I) = rankOf L pos cL cR BL BR BX BY none (resid F' I')) :
    resid F I = resid F' I' := by
  rcases node_label_cases hT (gnode_nodes hI) hr with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hCE, hC⟩ <;>
  rcases node_label_cases hT' (gnode_nodes hI') hr' with ⟨j', hj'⟩ | ⟨j', hj'⟩ | ⟨C', hCE', hC'⟩
  · rw [gnode_left_rank hF hQF hnew hI hj, gnode_left_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    rw [hj, hj', show j = j' from Fin.ext (by omega)]
  · rw [gnode_left_rank hF hQF hnew hI hj, gnode_right_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    omega
  · rw [gnode_left_rank hF hQF hnew hI hj, gnode_even_rank hF' hQF' hnew hI' hCE' hC'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_right_rank hF hQF hnew hI hj, gnode_left_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    omega
  · rw [gnode_right_rank hF hQF hnew hI hj, gnode_right_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    rw [hj, hj', show j = j' from Fin.ext (by omega)]
  · rw [gnode_right_rank hF hQF hnew hI hj, gnode_even_rank hF' hQF' hnew hI' hCE' hC'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_even_rank hF hQF hnew hI hCE hC, gnode_left_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_even_rank hF hQF hnew hI hCE hC, gnode_right_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_even_rank hF hQF hnew hI hCE hC, gnode_even_rank hF' hQF' hnew hI' hCE' hC'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    rw [hC, hC', evPos_inj hCE hCE' h.2]

/-- the root label of `F'` does not rank below the root label of `F`. -/
theorem root_rank_le {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY none Q F)
    (hne : setN L pos = ∅) {a a' : ℕ × ℕ}
    (ha : rankOf L pos cL cR BL BR BX BY none (resid F (0, n / 2 + 1)) = some a)
    (ha' : rankOf L pos cL cR BL BR BX BY none (resid F' (0, n / 2 + 1)) = some a') :
    resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1) ∨ ¬ RankLt a' a := by
  have hl : resid F' (0, n / 2 + 1) ∈ labels L pos cL cR :=
    hT'.2.2.1.mapsTo (Finset.mem_coe.2 (root_mem_nodes F'))
  obtain ⟨I, hI, hIl⟩ := label_node_exists hT hl
  by_cases hIr : I = (0, n / 2 + 1)
  · left; rw [← hIl, hIr]
  right
  have hIG : GNode Q F I := by
    rw [SA0_gnode_iff hF hQF hI (resid_nonempty hT hI hIr), hIl]
    exact gnode_disj hF' hQF' (Or.inl rfl)
  obtain ⟨v, hv, hvI⟩ := gnode_rg hIG hIr
  obtain ⟨a0, ha0, hmin⟩ := S2_root_least (star := none) hF hT hQF hnew hN hne
  rw [ha] at ha0
  cases ha0
  apply hmin v hv a'
  rw [hvI, hIl, ha']

theorem root_eq_ne0 {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY none Q F)
    (hN' : NormalAt L pos cL cR BL BR BX BY none Q F') (hne : setN L pos = ∅) :
    resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1) := by
  obtain ⟨a, ha, -⟩ := gnode_rank_some (star := none) hF hT hQF hnew (Or.inl rfl) (Or.inr hne)
  obtain ⟨a', ha', -⟩ := gnode_rank_some (star := none) hF' hT' hQF' hnew (Or.inl rfl) (Or.inr hne)
  rcases root_rank_le hF hT hQF hF' hT' hQF' hnew hN hne ha ha' with h | h1
  · exact h
  rcases root_rank_le hF' hT' hQF' hF hT hQF hnew hN' hne ha' ha with h | h2
  · exact h.symm
  have hrr : a = a' := by
    unfold RankLt at h1 h2
    exact Prod.ext (by omega) (by omega)
  apply gnode_rank_inj hF hT hQF hF' hT' hQF' hnew (Or.inl rfl) (Or.inl rfl) (Or.inr hne) (Or.inr hne)
  rw [ha, ha', hrr]

/-- in two completions of a new face, both normal at
`Q` (`star = none`), group nodes with the same label have parents with the same label and sit in the same slot. -/
def OUT6slot : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F F' : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' → Q ⊆ F → Q ⊆ F' →
    IsNew n L pos cL cR BL BR BX BY Q →
    NormalAt L pos cL cR BL BR BX BY none Q F → NormalAt L pos cL cR BL BR BX BY none Q F' →
    IsWTree n L pos cL cR (ivs F) (resid F) → IsWTree n L pos cL cR (ivs F') (resid F') →
    ∀ I J I' J', GNode Q F J → GNode Q F' J' → IsParent F I J → IsParent F' I' J' → resid F J = resid F' J' →
      resid F I = resid F' I' ∧ slotOf F I J = slotOf F' I' J'

theorem core_of_slot (h : OUT6slot) : OUT6core := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF' hT hT'
  exact ⟨fun hne => root_eq_ne0 (facet_face hFf) hT hQF (facet_face hF'f) hT' hQF' hN hNF hNF' hne,
    h n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF' hT hT'⟩

theorem unitL_mem_labels {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} (i : Fin (((setP L pos).card + 1) / 2)) : unitOf cL i ∈ labels L pos cL cR := by
  have h : unitOf cL i ∈ ordUnits L pos cL cR := by
    unfold ordUnits
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  unfold labels
  split_ifs
  · exact h
  · exact Finset.mem_insert_of_mem h

theorem unitR_mem_labels {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} (i : Fin (((setM L pos).card + 1) / 2)) : unitOf cR i ∈ labels L pos cL cR := by
  have h : unitOf cR i ∈ ordUnits L pos cL cR := by
    unfold ordUnits
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  unfold labels
  split_ifs
  · exact h
  · exact Finset.mem_insert_of_mem h

theorem lam_inner {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY none Q F)
    {i : Fin (((setP L pos).card + 1) / 2)} (hi : i.val + 1 < ((setP L pos).card + 1) / 2)
    {I J : ℕ × ℕ} (hJ : GNode Q F J) (hJl : resid F J = unitOf cL i) (hP : IsParent F I J) :
    resid F I = unitOf cL ⟨i.val + 1, hi⟩ ∧ slotOf F I J = 0 := by
  have hL := nodesLam_of_face hF
  obtain ⟨I1, hI1n, hI1l⟩ := label_node_exists hT (unitL_mem_labels (cR := cR) (⟨i.val + 1, hi⟩ : Fin _))
  have hlt : i < (⟨i.val + 1, hi⟩ : Fin _) := by show i.val < i.val + 1; omega
  have hin : Inside J I1 := hT.2.2.2.2.2.1 i _ hlt J (gnode_nodes hJ) I1 hI1n hJl hI1l
  have hI1G : GNode Q F I1 := gnode_up hL hJ hI1n ⟨hin.2.1, hin.2.2⟩
  obtain ⟨hpar, hslot⟩ := S5_consec hF hT hQF hnew hN (i := i) (i' := ⟨i.val + 1, hi⟩) rfl hJ hI1G hJl hI1l
  have hII : I = I1 := parent_unique hL hP hpar
  rw [hII]
  exact ⟨hI1l, hslot⟩

theorem rho_inner {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY none Q F)
    {i : Fin (((setM L pos).card + 1) / 2)} (hi : i.val + 1 < ((setM L pos).card + 1) / 2)
    {I J : ℕ × ℕ} (hJ : GNode Q F J) (hJl : resid F J = unitOf cR i) (hP : IsParent F I J) :
    resid F I = unitOf cR ⟨i.val + 1, hi⟩ ∧ slotOf F I J = adj n L pos cL cR (resid F I) := by
  have hL := nodesLam_of_face hF
  obtain ⟨I1, hI1n, hI1l⟩ := label_node_exists hT (unitR_mem_labels (cL := cL) (⟨i.val + 1, hi⟩ : Fin _))
  have hlt : i < (⟨i.val + 1, hi⟩ : Fin _) := by show i.val < i.val + 1; omega
  have hin : Inside J I1 := hT.2.2.2.2.2.2.2.1 i _ hlt J (gnode_nodes hJ) I1 hI1n hJl hI1l
  have hI1G : GNode Q F I1 := gnode_up hL hJ hI1n ⟨hin.2.1, hin.2.2⟩
  obtain ⟨hpar, hslot⟩ := S6_consec hF hT hQF hnew hN (i := i) (i' := ⟨i.val + 1, hi⟩) rfl hJ hI1G hJl hI1l
  have hII : I = I1 := parent_unique hL hP hpar
  rw [hII]
  exact ⟨hI1l, by rw [hslot, width_eq_adj hL hT hI1n]⟩

def LamInner {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (U : Finset (Fin t)) : Prop :=
  ∃ i : Fin ((S.card + 1) / 2), i.val + 1 < (S.card + 1) / 2 ∧ U = unitOf c i

def OUT6rest : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F F' : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsPieceFacet n L pos cL cR gX gY F → IsPieceFacet n L pos cL cR gX gY F' → Q ⊆ F → Q ⊆ F' →
    IsNew n L pos cL cR BL BR BX BY Q →
    NormalAt L pos cL cR BL BR BX BY none Q F → NormalAt L pos cL cR BL BR BX BY none Q F' →
    IsWTree n L pos cL cR (ivs F) (resid F) → IsWTree n L pos cL cR (ivs F') (resid F') →
    ∀ I J I' J', GNode Q F J → GNode Q F' J' → IsParent F I J → IsParent F' I' J' → resid F J = resid F' J' →
      ¬ LamInner cL (resid F J) → ¬ LamInner cR (resid F J) →
      resid F I = resid F' I' ∧ slotOf F I J = slotOf F' I' J'

theorem slot_of_rest (h : OUT6rest) : OUT6slot := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF' hT hT' I J I' J' hJ hJ' hP hP' hl
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  by_cases hli : LamInner cL (resid F J)
  · obtain ⟨i, hi, hU⟩ := hli
    have h1 := lam_inner hF hT hQF hN hNF hi hJ hU hP
    have h2 := lam_inner hF' hT' hQF' hN hNF' hi hJ' (by rw [← hl, hU]) hP'
    exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩
  by_cases hri : LamInner cR (resid F J)
  · obtain ⟨i, hi, hU⟩ := hri
    have h1 := rho_inner hF hT hQF hN hNF hi hJ hU hP
    have h2 := rho_inner hF' hT' hQF' hN hNF' hi hJ' (by rw [← hl, hU]) hP'
    have e : resid F I = resid F' I' := by rw [h1.1, h2.1]
    exact ⟨e, by rw [h1.2, h2.2, e]⟩
  exact h n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hN hNF hNF' hT hT' I J I' J' hJ hJ' hP hP' hl
    hli hri

/-- The cycle position is injective on the positive evens for every choice of `star`. -/
theorem evPos_inj_s {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {star : Option (Fin t)} {C D : Fin t}
    (hC : C ∈ setE L pos) (hD : D ∈ setE L pos) (h : evPos L pos star C = evPos L pos star D) : C = D := by
  by_contra hne
  unfold evPos at h
  by_cases e1 : star = some C <;> by_cases e2 : star = some D
  · rw [e1] at e2; exact hne (Option.some.inj e2)
  · rw [if_pos e1, if_neg e2] at h; omega
  · rw [if_neg e1, if_pos e2] at h; omega
  · rw [if_neg e1, if_neg e2] at h
    rcases cyc_tri L hne with h1 | h1
    · have := filt_lt (pos := pos) hC h1; omega
    · have := filt_lt (pos := pos) hD h1; omega

section Rest
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
  {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
  {Q F F' : Finset (AV t (n / 2))}

theorem enode_of {K : ℕ × ℕ} (hK : GNode Q F K) (hKr : K ≠ (0, n / 2 + 1)) {D : Fin t}
    (hD : D ∈ setE L pos) (hKl : resid F K = {D}) : ENode L pos Q F K := by
  obtain ⟨w, hw, hwK⟩ := gnode_rg hK hKr
  exact Or.inr ⟨w, hw, hwK, D, hD, hKl⟩

/-- an even group node strictly inside another has the larger cycle position. -/
theorem ev_lt_inside (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {K K2 : ℕ × ℕ} (hK : GNode Q F K) {D : Fin t} (hD : D ∈ setE L pos) (hKl : resid F K = {D})
    (hK2 : GNode Q F K2) (hK2r : K2 ≠ (0, n / 2 + 1)) {D2 : Fin t} (hD2 : D2 ∈ setE L pos)
    (hK2l : resid F K2 = {D2}) (hin : Inside K2 K) :
    evPos L pos star D < evPos L pos star D2 := by
  have hne : D ≠ D2 := by
    rintro rfl
    exact hin.1 (node_inj hT (gnode_nodes hK2) (gnode_nodes hK) (by rw [hKl, hK2l]))
  have hne' : evPos L pos star D ≠ evPos L pos star D2 := fun h' => hne (evPos_inj_s hD hD2 h')
  obtain ⟨v, hv, rfl⟩ := gnode_rg hK2 hK2r
  have ha := gnode_even_rank (star := star) (cL := cL) (cR := cR) hF hQF hnew hK hD hKl
  have hb := gnode_even_rank (star := star) (cL := cL) (cR := cR) hF hQF hnew hK2 hD2 hK2l
  have h := mono hF hT hQF hnew hN (gnode_nodes hK) ha hv hin hb
  have h2 : ¬ (evPos L pos star D2 < evPos L pos star D) := fun hl => h (Or.inr ⟨rfl, hl⟩)
  omega

theorem root_iff (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hT' : IsWTree n L pos cL cR (ivs F') (resid F'))
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) {I I' : ℕ × ℕ} (hI : I ∈ nodes F)
    (hI' : I' ∈ nodes F') (hl : resid F I = resid F' I') : I = (0, n / 2 + 1) ↔ I' = (0, n / 2 + 1) := by
  constructor
  · rintro rfl
    exact node_inj hT' hI' (root_mem_nodes F') (by rw [← hl, hroot])
  · rintro rfl
    exact node_inj hT hI (root_mem_nodes F) (by rw [hl, hroot])

theorem own0_imp (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hT' : IsWTree n L pos cL cR (ivs F') (resid F'))
    (hL : NodesLam F) {I I' : ℕ × ℕ} (hI : I ∈ nodes F) (hI' : I' ∈ nodes F') (hl : resid F I = resid F' I')
    (hr : I = (0, n / 2 + 1) → I' = (0, n / 2 + 1)) (h : 0 ∈ ownCells F I) : 0 ∈ ownCells F' I' := by
  by_cases hP : (setP L pos).card = 0
  · rw [hr (owner_first_root hL hT hP hI h)]
    exact root_owns_first hT' hP
  · have hlt : 0 < ((setP L pos).card + 1) / 2 := by omega
    have e := owner_first_lam1 hL hT hI h ⟨0, hlt⟩ rfl
    exact lam1_owns_first hT' hI' ⟨⟨0, hlt⟩, rfl, by rw [← hl, e]⟩

theorem ownm_imp (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hT' : IsWTree n L pos cL cR (ivs F') (resid F'))
    (hL : NodesLam F) {I I' : ℕ × ℕ} (hI : I ∈ nodes F) (hI' : I' ∈ nodes F') (hl : resid F I = resid F' I')
    (hr : I = (0, n / 2 + 1) → I' = (0, n / 2 + 1)) (h : n / 2 ∈ ownCells F I) : n / 2 ∈ ownCells F' I' := by
  by_cases hM : (setM L pos).card = 0
  · rw [hr (owner_last_root hL hT hM hI h)]
    exact root_owns_last hT' hM
  · have hlt : 0 < ((setM L pos).card + 1) / 2 := by omega
    have e := owner_last_rho1 hL hT hI h ⟨0, hlt⟩ rfl
    exact rho1_owns_last hT' hI' ⟨⟨0, hlt⟩, rfl, by rw [← hl, e]⟩

/-- nodes with the same label and the same kind have the same preferred slot. -/
theorem pref_eq (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hT' : IsWTree n L pos cL cR (ivs F') (resid F'))
    (hL : NodesLam F) (hL' : NodesLam F') {I I' : ℕ × ℕ} (hI : I ∈ nodes F) (hI' : I' ∈ nodes F')
    (hl : resid F I = resid F' I') (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1))
    (hk1 : I.1 = 0 ↔ I'.1 = 0) (hk2 : I.2 = n / 2 + 1 ↔ I'.2 = n / 2 + 1) : pref F I = pref F' I' := by
  have hri := root_iff hT hT' hroot hI hI' hl
  have h0 : 0 ∈ ownCells F I ↔ 0 ∈ ownCells F' I' :=
    ⟨own0_imp hT hT' hL hI hI' hl hri.1, own0_imp hT' hT hL' hI' hI hl.symm hri.2⟩
  have hm : n / 2 ∈ ownCells F I ↔ n / 2 ∈ ownCells F' I' :=
    ⟨ownm_imp hT hT' hL hI hI' hl hri.1, ownm_imp hT' hT hL' hI' hI hl.symm hri.2⟩
  have hw : width F I = width F' I' := by rw [width_eq_adj hL hT hI, width_eq_adj hL' hT' hI', hl]
  have hset : {j | j ≤ width F I ∧ ¬ Forbidden F I j} = {j | j ≤ width F' I' ∧ ¬ Forbidden F' I' j} := by
    ext j
    simp only [Set.mem_setOf_eq, Forbidden, hw, h0, hm]
  have hc : (I.2 = n / 2 + 1 ∧ I.1 ≠ 0) ↔ (I'.2 = n / 2 + 1 ∧ I'.1 ≠ 0) :=
    ⟨fun ⟨a, b⟩ => ⟨hk2.1 a, fun c => b (hk1.2 c)⟩, fun ⟨a, b⟩ => ⟨hk2.2 a, fun c => b (hk1.1 c)⟩⟩
  unfold pref
  rw [hset]
  by_cases h : I.2 = n / 2 + 1 ∧ I.1 ≠ 0
  · rw [if_pos h, if_pos (hc.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]

/-- `p` carries the largest even of the family `A` (the root when `A` is empty). -/
def MaxC (L : Fin t → ℕ) (pos : Fin t → Bool) (star : Option (Fin t)) (F : Finset (AV t (n / 2))) (p : ℕ × ℕ) (A : Fin t → Prop) : Prop :=
  (p = (0, n / 2 + 1) ∧ ∀ D, ¬ A D) ∨
  (p ≠ (0, n / 2 + 1) ∧ ∃ Dp, A Dp ∧ resid F p = {Dp} ∧ ∀ D, A D → evPos L pos star D ≤ evPos L pos star Dp)

theorem maxc_of (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {p : ℕ × ℕ} (hp : ENode L pos Q F p) {A : Fin t → Prop}
    (hA : ∀ D, A D → D ∈ setE L pos ∧ ∃ K, GNode Q F K ∧ K ≠ (0, n / 2 + 1) ∧ resid F K = {D} ∧
      AST.Sub K.1 K.2 p.1 p.2)
    (hpA : p ≠ (0, n / 2 + 1) → ∀ D, resid F p = {D} → A D) :
    MaxC L pos star F p A := by
  have hL := nodesLam_of_face hF
  rcases hp with hpr | ⟨w, hw, hwp, Dp, hDp, hpl⟩
  · left
    refine ⟨hpr, fun D hD => ?_⟩
    obtain ⟨-, K, hK, hKr, -, hsub⟩ := hA D hD
    have hb := node_bounds hL (gnode_nodes hK)
    subst hpr
    obtain ⟨h1, h2⟩ := hsub
    have h1' : K.1 ≤ 0 := h1
    have h2' : n / 2 + 1 ≤ K.2 := h2
    exact hKr (Prod.ext (show K.1 = 0 by omega) (show K.2 = n / 2 + 1 by omega))
  · have hpr : p ≠ (0, n / 2 + 1) := by rw [← hwp]; exact vertex_ne_root (hF.1 w (rg_mem hw).1)
    have hpG : GNode Q F p := Or.inr ⟨w, hw, hwp⟩
    right
    refine ⟨hpr, Dp, hpA hpr Dp hpl, hpl, fun D hD => ?_⟩
    obtain ⟨hDE, K, hK, hKr, hKl, hsub⟩ := hA D hD
    obtain ⟨hs1, hs2⟩ := hsub
    by_cases hKp : K = p
    · subst hKp
      have e : D = Dp := Finset.singleton_injective (hKl.symm.trans hpl)
      rw [e]
    · have hin : Inside p K := ⟨fun h => hKp h.symm, hs1, hs2⟩
      exact le_of_lt (ev_lt_inside hF hT hQF hnew hN hK hDE hKl hpG hpr hDp hpl hin)

theorem maxc_eq {p p' : ℕ × ℕ} {A A' : Fin t → Prop} (hm : MaxC L pos star F p A) (hm' : MaxC L pos star F' p' A')
    (hAA : ∀ D, A D ↔ A' D) (hAE : ∀ D, A D → D ∈ setE L pos)
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) :
    resid F p = resid F' p' ∧ (p = (0, n / 2 + 1) ↔ p' = (0, n / 2 + 1)) := by
  rcases hm with ⟨hp, hA⟩ | ⟨hp, Dp, hDp, hpl, hmax⟩ <;>
  rcases hm' with ⟨hp', hA'⟩ | ⟨hp', Dp', hDp', hpl', hmax'⟩
  · subst hp; subst hp'; exact ⟨hroot, Iff.rfl⟩
  · exact absurd ((hAA Dp').2 hDp') (hA Dp')
  · exact absurd ((hAA Dp).1 hDp) (hA' Dp)
  · have h1 := hmax' Dp ((hAA Dp).1 hDp)
    have h2 := hmax Dp' ((hAA Dp').2 hDp')
    have e : Dp = Dp' := evPos_inj_s (star := star) (hAE Dp hDp) (hAE Dp' ((hAA Dp').2 hDp')) (by omega)
    subst e
    exact ⟨by rw [hpl, hpl'], ⟨fun h => absurd h hp, fun h => absurd h hp'⟩⟩

/-- The evens that label non-root group nodes. -/
def SE (L : Fin t → ℕ) (pos : Fin t → Bool) (Q F : Finset (AV t (n / 2))) (D : Fin t) : Prop :=
  D ∈ setE L pos ∧ ∃ K, GNode Q F K ∧ K ≠ (0, n / 2 + 1) ∧ resid F K = {D}

/-- The evens that label non-root group nodes holding the last cell. -/
def SR (L : Fin t → ℕ) (pos : Fin t → Bool) (Q F : Finset (AV t (n / 2))) (D : Fin t) : Prop :=
  D ∈ setE L pos ∧ ∃ K, GNode Q F K ∧ K ≠ (0, n / 2 + 1) ∧ resid F K = {D} ∧ K.2 = n / 2 + 1

theorem node_transport (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) {K : ℕ × ℕ} (hK : GNode Q F K)
    (hKr : K ≠ (0, n / 2 + 1)) :
    ∃ K', GNode Q F' K' ∧ K' ≠ (0, n / 2 + 1) ∧ resid F' K' = resid F K := by
  obtain ⟨K', hK', hl⟩ := label_transport hF hT hQF hF' hT' hQF' hroot hK
  refine ⟨K', hK', fun h => hKr ?_, hl⟩
  subst h
  exact node_inj hT (gnode_nodes hK) (root_mem_nodes F) (by rw [← hl, hroot])

theorem se_transport (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) {D : Fin t} (h : SE L pos Q F D) :
    SE L pos Q F' D := by
  obtain ⟨hD, K, hK, hKr, hKl⟩ := h
  obtain ⟨K', hK', hK'r, hl⟩ := node_transport hF hT hQF hF' hT' hQF' hroot hK hKr
  exact ⟨hD, K', hK', hK'r, by rw [hl, hKl]⟩

/-- the parent of an even group node is an E-node carrying the largest lower even of the root group. -/
theorem pe_char (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {K I : ℕ × ℕ} (hK : GNode Q F K) (hKr : K ≠ (0, n / 2 + 1)) {D : Fin t} (hD : D ∈ setE L pos)
    (hKl : resid F K = {D}) (hP : IsParent F I K) :
    ENode L pos Q F I ∧
      MaxC L pos star F I (fun D2 => SE L pos Q F D2 ∧ evPos L pos star D2 < evPos L pos star D) := by
  have hL := nodesLam_of_face hF
  have hIE : ENode L pos Q F I := by
    obtain ⟨v, hv, hvK⟩ := gnode_rg hK hKr
    subst hvK
    rcases S3_even_parent hF hT hQF hnew hN hv hD hKl hP with h | ⟨w, hw, hwI, D2, hD2, hl2⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, hwI, D2, hD2, by rw [← hwI]; exact hl2⟩
  refine ⟨hIE, maxc_of hF hT hQF hnew hN hIE ?_ ?_⟩
  · rintro D2 ⟨⟨hD2, K2, hK2, hK2r, hK2l⟩, hlt⟩
    refine ⟨hD2, K2, hK2, hK2r, hK2l, ?_⟩
    have hne : K2 ≠ K := by
      rintro rfl
      have e : D2 = D := Finset.singleton_injective (hK2l.symm.trans hKl)
      rw [e] at hlt
      exact lt_irrefl _ hlt
    rcases S3_chain hF hT hQF hnew hN (enode_of hK2 hK2r hD2 hK2l) (enode_of hK hKr hD hKl) with h | h
    · obtain ⟨h1, h2⟩ := h
      have hin : Inside K K2 := ⟨fun e => hne e.symm, h1, h2⟩
      rcases parent_sub hL hP (gnode_nodes hK2) hin with e | hI
      · rw [e]; exact ⟨le_refl _, le_refl _⟩
      · obtain ⟨-, i1, i2⟩ := hI
        exact ⟨i1, i2⟩
    · exfalso
      obtain ⟨h1, h2⟩ := h
      have hin : Inside K2 K := ⟨hne, h1, h2⟩
      have := ev_lt_inside hF hT hQF hnew hN hK hD hKl hK2 hK2r hD2 hK2l hin
      omega
  · intro hIr D2 hl2
    rcases hIE with h | ⟨w, hw, hwI, D3, hD3, hl3⟩
    · exact absurd h hIr
    have e : D2 = D3 := Finset.singleton_injective (hl2.symm.trans hl3)
    subst e
    have hIG : GNode Q F I := Or.inr ⟨w, hw, hwI⟩
    exact ⟨⟨hD3, I, hIG, hIr, hl2⟩, ev_lt_inside hF hT hQF hnew hN hIG hD3 hl2 hK hKr hD hKl hP.2.2.1⟩

/-- the parents of the nodes of one even have the same label. -/
theorem pe (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1))
    {K K' I I' : ℕ × ℕ} (hK : GNode Q F K) (hKr : K ≠ (0, n / 2 + 1)) (hK' : GNode Q F' K')
    (hK'r : K' ≠ (0, n / 2 + 1)) {D : Fin t} (hD : D ∈ setE L pos) (hKl : resid F K = {D})
    (hK'l : resid F' K' = {D}) (hP : IsParent F I K) (hP' : IsParent F' I' K') :
    resid F I = resid F' I' ∧ (I = (0, n / 2 + 1) ↔ I' = (0, n / 2 + 1)) := by
  have h1 := (pe_char hF hT hQF hnew hN hK hKr hD hKl hP).2
  have h2 := (pe_char hF' hT' hQF' hnew hN' hK' hK'r hD hK'l hP').2
  refine maxc_eq h1 h2 (fun D2 => ⟨fun ⟨a, b⟩ => ⟨se_transport hF hT hQF hF' hT' hQF' hroot a, b⟩,
    fun ⟨a, b⟩ => ⟨se_transport hF' hT' hQF' hF hT hQF hroot.symm a, b⟩⟩) (fun D2 h => h.1.1) hroot

/-- Kind agreement for the nodes of one even in two completions. -/
def KTP (L : Fin t → ℕ) (pos : Fin t → Bool) (Q F F' : Finset (AV t (n / 2))) (D : Fin t) : Prop :=
  ∀ K K', GNode Q F K → K ≠ (0, n / 2 + 1) → resid F K = {D} → GNode Q F' K' → K' ≠ (0, n / 2 + 1) →
    resid F' K' = {D} → (K.1 = 0 ↔ K'.1 = 0) ∧ (K.2 = n / 2 + 1 ↔ K'.2 = n / 2 + 1)

/-- given kind agreement for the lower evens, the parents of the nodes of an even agree
in label and kind, and the nodes sit in the same slot (the preferred slot). -/
theorem even_step (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) {D : Fin t} (hD : D ∈ setE L pos)
    (ih : ∀ D2, evPos L pos star D2 < evPos L pos star D → D2 ∈ setE L pos → KTP L pos Q F F' D2)
    {K K' I I' : ℕ × ℕ} (hK : GNode Q F K) (hKr : K ≠ (0, n / 2 + 1)) (hKl : resid F K = {D})
    (hK' : GNode Q F' K') (hK'r : K' ≠ (0, n / 2 + 1)) (hK'l : resid F' K' = {D})
    (hP : IsParent F I K) (hP' : IsParent F' I' K') :
    resid F I = resid F' I' ∧ slotOf F I K = slotOf F' I' K' ∧ (I.1 = 0 ↔ I'.1 = 0) ∧
      (I.2 = n / 2 + 1 ↔ I'.2 = n / 2 + 1) := by
  have hL := nodesLam_of_face hF
  have hL' := nodesLam_of_face hF'
  obtain ⟨hl, hri⟩ := pe hF hT hQF hnew hN hF' hT' hQF' hN' hroot hK hKr hK' hK'r hD hKl hK'l hP hP'
  have hkI : (I.1 = 0 ↔ I'.1 = 0) ∧ (I.2 = n / 2 + 1 ↔ I'.2 = n / 2 + 1) := by
    by_cases hIr : I = (0, n / 2 + 1)
    · rw [hIr, hri.1 hIr]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have hI'r : I' ≠ (0, n / 2 + 1) := fun h => hIr (hri.2 h)
      obtain ⟨hIE, -⟩ := pe_char hF hT hQF hnew hN hK hKr hD hKl hP
      rcases hIE with h | ⟨w, hw, hwI, D2, hD2, hl2⟩
      · exact absurd h hIr
      have hIG : GNode Q F I := Or.inr ⟨w, hw, hwI⟩
      have hI'G : GNode Q F' I' := by
        obtain ⟨-, h1, h2⟩ := hP'.2.2.1
        exact gnode_up hL' hK' hP'.1 ⟨h1, h2⟩
      have hlt := ev_lt_inside hF hT hQF hnew hN hIG hD2 hl2 hK hKr hD hKl hP.2.2.1
      exact ih D2 hlt hD2 I I' hIG hIr hl2 hI'G hI'r (by rw [← hl, hl2])
  have hs : slotOf F I K = pref F I := by
    obtain ⟨v, hv, hvK⟩ := gnode_rg hK hKr
    obtain ⟨hvF, hvQ, -⟩ := rg_mem hv
    subst hvK
    exact (normal_edge hN hvF hvQ hP).2 ⟨D, hD, hKl⟩
  have hs' : slotOf F' I' K' = pref F' I' := by
    obtain ⟨v, hv, hvK⟩ := gnode_rg hK' hK'r
    obtain ⟨hvF, hvQ, -⟩ := rg_mem hv
    subst hvK
    exact (normal_edge hN' hvF hvQ hP').2 ⟨D, hD, hK'l⟩
  exact ⟨hl, by rw [hs, hs', pref_eq hT hT' hL hL' hP.1 hP'.1 hl hroot hkI.1 hkI.2], hkI.1, hkI.2⟩

/-- the nodes of one even in two normal completions have the same kind. -/
theorem kt_all (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) :
    ∀ D, D ∈ setE L pos → KTP L pos Q F F' D := by
  have hL := nodesLam_of_face hF
  have hL' := nodesLam_of_face hF'
  have key : ∀ k, ∀ D, evPos L pos star D = k → D ∈ setE L pos → KTP L pos Q F F' D := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro D hk hD K K' hK hKr hKl hK' hK'r hK'l
      obtain ⟨I, hP⟩ := parent_exists hL (gnode_ivs hK hKr)
      obtain ⟨I', hP'⟩ := parent_exists hL' (gnode_ivs hK' hK'r)
      obtain ⟨hl, hs, hk1, hk2⟩ := even_step hF hT hQF hnew hN hF' hT' hQF' hN' hroot hD
        (fun D2 hlt hD2 => ih _ (by omega) D2 rfl hD2) hK hKr hKl hK' hK'r hK'l hP hP'
      have hw : width F I = width F' I' := by
        rw [width_eq_adj hL hT hP.1, width_eq_adj hL' hT' hP'.1, hl]
      have hri := root_iff hT hT' hroot hP.1 hP'.1 hl
      have h0 : 0 ∈ ownCells F I ↔ 0 ∈ ownCells F' I' :=
        ⟨own0_imp hT hT' hL hP.1 hP'.1 hl hri.1, own0_imp hT' hT hL' hP'.1 hP.1 hl.symm hri.2⟩
      have hm : n / 2 ∈ ownCells F I ↔ n / 2 ∈ ownCells F' I' :=
        ⟨ownm_imp hT hT' hL hP.1 hP'.1 hl hri.1, ownm_imp hT' hT hL' hP'.1 hP.1 hl.symm hri.2⟩
      rw [child_first_iff hL hP, child_first_iff hL' hP', child_last_iff hL hP, child_last_iff hL' hP', hs, hw,
        hk1, hk2, h0, hm]
      exact ⟨Iff.rfl, Iff.rfl⟩
  intro D hD
  exact key _ D rfl hD

theorem sr_transport (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) {D : Fin t} (h : SR L pos Q F D) :
    SR L pos Q F' D := by
  obtain ⟨hD, K, hK, hKr, hKl, hK2⟩ := h
  obtain ⟨K', hK', hK'r, hl⟩ := node_transport hF hT hQF hF' hT' hQF' hroot hK hKr
  have hK'l : resid F' K' = {D} := by rw [hl, hKl]
  have hk := kt_all hF hT hQF hnew hN hF' hT' hQF' hN' hroot D hD K K' hK hKr hKl hK' hK'r hK'l
  exact ⟨hD, K', hK', hK'r, hK'l, hk.2.1 hK2⟩

/-- `λ_l` sits in slot `0` of the bottom E-node. -/
theorem lam_char (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {il : Fin (((setP L pos).card + 1) / 2)} (hil : il.val + 1 = ((setP L pos).card + 1) / 2)
    {Λ p : ℕ × ℕ} (hΛ : GNode Q F Λ) (hΛl : resid F Λ = unitOf cL il) (hΛr : Λ ≠ (0, n / 2 + 1))
    (hp : IsParent F p Λ) :
    slotOf F p Λ = 0 ∧ MaxC L pos star F p (SE L pos Q F) := by
  obtain ⟨hpE, hs, hno⟩ := S5_attach hF hT hQF hnew hN hil hΛ hΛl hΛr hp
  refine ⟨hs, maxc_of hF hT hQF hnew hN hpE ?_ ?_⟩
  · rintro D ⟨hD, K, hK, hKr, hKl⟩
    refine ⟨hD, K, hK, hKr, hKl, ?_⟩
    rcases S3_chain hF hT hQF hnew hN hpE (enode_of hK hKr hD hKl) with h | h
    · by_cases hKp : K = p
      · rw [hKp]; exact ⟨le_refl _, le_refl _⟩
      · exfalso
        obtain ⟨h1, h2⟩ := h
        obtain ⟨w, hw, hwK⟩ := gnode_rg hK hKr
        subst hwK
        exact no_E_below_aux hF hT hQF hnew hN hp.1 hno _ w hw rfl ⟨D, hD, hKl⟩ ⟨hKp, h1, h2⟩
    · exact h
  · intro hpr D hpl
    rcases hpE with h | ⟨w, hw, hwp, D3, hD3, hl3⟩
    · exact absurd h hpr
    have e : D = D3 := Finset.singleton_injective (hpl.symm.trans hl3)
    subst e
    exact ⟨hD3, p, Or.inr ⟨w, hw, hwp⟩, hpr, hpl⟩

/-- `ρ_r` sits in the last slot of the bottom E-node holding the last cell. -/
theorem rho_char (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {ir : Fin (((setM L pos).card + 1) / 2)} (hir : ir.val + 1 = ((setM L pos).card + 1) / 2)
    {P p : ℕ × ℕ} (hP : GNode Q F P) (hPl : resid F P = unitOf cR ir) (hPr : P ≠ (0, n / 2 + 1))
    (hp : IsParent F p P) :
    slotOf F p P = width F p ∧ MaxC L pos star F p (SR L pos Q F) := by
  have hL := nodesLam_of_face hF
  obtain ⟨hpE, hp2, hs, hno⟩ := S6_attach hF hT hQF hnew hN hir hP hPl hPr hp
  refine ⟨hs, maxc_of hF hT hQF hnew hN hpE ?_ ?_⟩
  · rintro D ⟨hD, K, hK, hKr, hKl, hK2⟩
    refine ⟨hD, K, hK, hKr, hKl, ?_⟩
    rcases S3_chain hF hT hQF hnew hN hpE (enode_of hK hKr hD hKl) with h | h
    · by_cases hKp : K = p
      · rw [hKp]; exact ⟨le_refl _, le_refl _⟩
      · exfalso
        obtain ⟨h1, h2⟩ := h
        have hin : Inside K p := ⟨hKp, h1, h2⟩
        obtain ⟨c, hc, hc1, hc2⟩ := exists_child hL hp.1 (gnode_ivs hK hKr) hin
        have hcG : GNode Q F c := gnode_up hL hK (Finset.mem_insert_of_mem hc.2.1) ⟨hc1, hc2⟩
        have hcr : c ≠ (0, n / 2 + 1) := ivs_ne_root hL hc.2.1
        have hcb := node_bounds hL (gnode_nodes hcG)
        obtain ⟨y, hy, hyc⟩ := gnode_rg hcG hcr
        have hcy : c.2 = hi y := by rw [← hyc]
        have hceven : ∃ C, C ∈ setE L pos ∧ resid F c = {C} := by
          by_cases hcK : c = K
          · exact ⟨D, hD, by rw [hcK, hKl]⟩
          · have hin2 : Inside K c := ⟨fun e => hcK e.symm, hc1, hc2⟩
            obtain ⟨v, hv, hvK⟩ := gnode_rg hK hKr
            subst hvK
            rcases node_label_cases hT (gnode_nodes hcG) (Or.inl hcr) with hu | hu | he
            · exact (S2_no_even_below_unit hF hT hQF hnew hN hcG (Or.inl hu) hv hin2 hD hKl).elim
            · exact (S2_no_even_below_unit hF hT hQF hnew hN hcG (Or.inr hu) hv hin2 hD hKl).elim
            · exact he
        obtain ⟨C, hC, hcl⟩ := hceven
        subst hyc
        exact hno y hy hc (by omega) ⟨C, hC, hcl⟩
    · exact h
  · intro hpr D hpl
    rcases hpE with h | ⟨w, hw, hwp, D3, hD3, hl3⟩
    · exact absurd h hpr
    have e : D = D3 := Finset.singleton_injective (hpl.symm.trans hl3)
    subst e
    exact ⟨hD3, p, Or.inr ⟨w, hw, hwp⟩, hpr, hpl, hp2⟩

end Rest

/-- the parent label and slot of an even, `λ_l` or `ρ_r` group
node agree in two normal completions. -/
theorem rest_s {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1))
    {I J I' J' : ℕ × ℕ} (hJ : GNode Q F J) (hJ' : GNode Q F' J') (hP : IsParent F I J) (hP' : IsParent F' I' J')
    (hl : resid F J = resid F' J') (hli : ¬ LamInner cL (resid F J)) (hri : ¬ LamInner cR (resid F J)) :
    resid F I = resid F' I' ∧ slotOf F I J = slotOf F' I' J' := by
  have hL := nodesLam_of_face hF
  have hL' := nodesLam_of_face hF'
  have hJr : J ≠ (0, n / 2 + 1) := ivs_ne_root hL hP.2.1
  have hJ'r : J' ≠ (0, n / 2 + 1) := ivs_ne_root hL' hP'.2.1
  rcases node_label_cases hT (gnode_nodes hJ) (Or.inl hJr) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC, hCl⟩
  · have hjl : j.val + 1 = ((setP L pos).card + 1) / 2 := by
      have := j.isLt
      by_contra hne
      exact hli ⟨j, by omega, hj⟩
    obtain ⟨hs, hm⟩ := lam_char hF hT hQF hnew hN hjl hJ hj hJr hP
    obtain ⟨hs', hm'⟩ := lam_char hF' hT' hQF' hnew hN' hjl hJ' (by rw [← hl, hj]) hJ'r hP'
    refine ⟨(maxc_eq hm hm' (fun D => ⟨se_transport hF hT hQF hF' hT' hQF' hroot,
      se_transport hF' hT' hQF' hF hT hQF hroot.symm⟩) (fun D h => h.1) hroot).1, by rw [hs, hs']⟩
  · have hjr : j.val + 1 = ((setM L pos).card + 1) / 2 := by
      have := j.isLt
      by_contra hne
      exact hri ⟨j, by omega, hj⟩
    obtain ⟨hs, hm⟩ := rho_char hF hT hQF hnew hN hjr hJ hj hJr hP
    obtain ⟨hs', hm'⟩ := rho_char hF' hT' hQF' hnew hN' hjr hJ' (by rw [← hl, hj]) hJ'r hP'
    have hlab := (maxc_eq hm hm' (fun D => ⟨sr_transport hF hT hQF hnew hN hF' hT' hQF' hN' hroot,
      sr_transport hF' hT' hQF' hnew hN' hF hT hQF hN hroot.symm⟩) (fun D h => h.1) hroot).1
    refine ⟨hlab, ?_⟩
    rw [hs, hs', width_eq_adj hL hT hP.1, width_eq_adj hL' hT' hP'.1, hlab]
  · have hCl' : resid F' J' = {C} := by rw [← hl, hCl]
    obtain ⟨hlab, hs, -, -⟩ := even_step hF hT hQF hnew hN hF' hT' hQF' hN' hroot hC
      (fun D2 _ hD2 => kt_all hF hT hQF hnew hN hF' hT' hQF' hN' hroot D2 hD2) hJ hJr hCl hJ' hJ'r hCl' hP hP'
    exact ⟨hlab, hs⟩

theorem out6rest_proof : OUT6rest := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F F' hOA hB hFf hF'f hQF hQF' hnew hN hN' hT hT' I J I' J' hJ hJ' hP hP'
    hl hli hri
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  have hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1) := by
    by_cases hNe : setN L pos = ∅
    · exact root_eq_ne0 hF hT hQF hF' hT' hQF' hnew hN hN' hNe
    · rw [hT.2.2.2.2.2.2.2.2.2.2.2.2 hNe, hT'.2.2.2.2.2.2.2.2.2.2.2.2 hNe]
  exact rest_s hF hT hQF hnew hN hF' hT' hQF' hN' hroot hJ hJ' hP hP' hl hli hri

theorem gnode_rank_inj_s {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) {I I' : ℕ × ℕ} (hI : GNode Q F I) (hI' : GNode Q F' I')
    (hr : I ≠ (0, n / 2 + 1) ∨ setN L pos = ∅) (hr' : I' ≠ (0, n / 2 + 1) ∨ setN L pos = ∅)
    (heq : rankOf L pos cL cR BL BR BX BY star (resid F I) = rankOf L pos cL cR BL BR BX BY star (resid F' I')) :
    resid F I = resid F' I' := by
  rcases node_label_cases hT (gnode_nodes hI) hr with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hCE, hC⟩ <;>
  rcases node_label_cases hT' (gnode_nodes hI') hr' with ⟨j', hj'⟩ | ⟨j', hj'⟩ | ⟨C', hCE', hC'⟩
  · rw [gnode_left_rank hF hQF hnew hI hj, gnode_left_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    rw [hj, hj', show j = j' from Fin.ext (by omega)]
  · rw [gnode_left_rank hF hQF hnew hI hj, gnode_right_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    omega
  · rw [gnode_left_rank hF hQF hnew hI hj, gnode_even_rank hF' hQF' hnew hI' hCE' hC'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_right_rank hF hQF hnew hI hj, gnode_left_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    omega
  · rw [gnode_right_rank hF hQF hnew hI hj, gnode_right_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    have := j.isLt; have := j'.isLt
    rw [hj, hj', show j = j' from Fin.ext (by omega)]
  · rw [gnode_right_rank hF hQF hnew hI hj, gnode_even_rank hF' hQF' hnew hI' hCE' hC'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_even_rank hF hQF hnew hI hCE hC, gnode_left_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_even_rank hF hQF hnew hI hCE hC, gnode_right_rank hF' hQF' hnew hI' hj'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    omega
  · rw [gnode_even_rank hF hQF hnew hI hCE hC, gnode_even_rank hF' hQF' hnew hI' hCE' hC'] at heq
    have h := Prod.mk.inj (Option.some.inj heq)
    rw [hC, hC', evPos_inj_s hCE hCE' h.2]

theorem root_rank_le_s {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hne : setN L pos = ∅) {a a' : ℕ × ℕ}
    (ha : rankOf L pos cL cR BL BR BX BY star (resid F (0, n / 2 + 1)) = some a)
    (ha' : rankOf L pos cL cR BL BR BX BY star (resid F' (0, n / 2 + 1)) = some a') :
    resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1) ∨ ¬ RankLt a' a := by
  have hl : resid F' (0, n / 2 + 1) ∈ labels L pos cL cR :=
    hT'.2.2.1.mapsTo (Finset.mem_coe.2 (root_mem_nodes F'))
  obtain ⟨I, hI, hIl⟩ := label_node_exists hT hl
  by_cases hIr : I = (0, n / 2 + 1)
  · left; rw [← hIl, hIr]
  right
  have hIG : GNode Q F I := by
    rw [SA0_gnode_iff hF hQF hI (resid_nonempty hT hI hIr), hIl]
    exact gnode_disj hF' hQF' (Or.inl rfl)
  obtain ⟨v, hv, hvI⟩ := gnode_rg hIG hIr
  obtain ⟨a0, ha0, hmin⟩ := S2_root_least (star := star) hF hT hQF hnew hN hne
  rw [ha] at ha0
  cases ha0
  apply hmin v hv a'
  rw [hvI, hIl, ha']

theorem root_eq_ne0_s {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F') (hne : setN L pos = ∅) :
    resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1) := by
  obtain ⟨a, ha, -⟩ := gnode_rank_some (star := star) hF hT hQF hnew (Or.inl rfl) (Or.inr hne)
  obtain ⟨a', ha', -⟩ := gnode_rank_some (star := star) hF' hT' hQF' hnew (Or.inl rfl) (Or.inr hne)
  rcases root_rank_le_s hF hT hQF hF' hT' hQF' hnew hN hne ha ha' with h | h1
  · exact h
  rcases root_rank_le_s hF' hT' hQF' hF hT hQF hnew hN' hne ha' ha with h | h2
  · exact h.symm
  have hrr : a = a' := by
    unfold RankLt at h1 h2
    exact Prod.ext (by omega) (by omega)
  apply gnode_rank_inj_s hF hT hQF hF' hT' hQF' hnew (Or.inl rfl) (Or.inl rfl) (Or.inr hne) (Or.inr hne)
  rw [ha, ha', hrr]

theorem lam_inner_s {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {i : Fin (((setP L pos).card + 1) / 2)} (hi : i.val + 1 < ((setP L pos).card + 1) / 2)
    {I J : ℕ × ℕ} (hJ : GNode Q F J) (hJl : resid F J = unitOf cL i) (hP : IsParent F I J) :
    resid F I = unitOf cL ⟨i.val + 1, hi⟩ ∧ slotOf F I J = 0 := by
  have hL := nodesLam_of_face hF
  obtain ⟨I1, hI1n, hI1l⟩ := label_node_exists hT (unitL_mem_labels (cR := cR) (⟨i.val + 1, hi⟩ : Fin _))
  have hlt : i < (⟨i.val + 1, hi⟩ : Fin _) := by show i.val < i.val + 1; omega
  have hin : Inside J I1 := hT.2.2.2.2.2.1 i _ hlt J (gnode_nodes hJ) I1 hI1n hJl hI1l
  have hI1G : GNode Q F I1 := gnode_up hL hJ hI1n ⟨hin.2.1, hin.2.2⟩
  obtain ⟨hpar, hslot⟩ := S5_consec hF hT hQF hnew hN (i := i) (i' := ⟨i.val + 1, hi⟩) rfl hJ hI1G hJl hI1l
  have hII : I = I1 := parent_unique hL hP hpar
  rw [hII]
  exact ⟨hI1l, hslot⟩

theorem rho_inner_s {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)} {Q F : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    {i : Fin (((setM L pos).card + 1) / 2)} (hi : i.val + 1 < ((setM L pos).card + 1) / 2)
    {I J : ℕ × ℕ} (hJ : GNode Q F J) (hJl : resid F J = unitOf cR i) (hP : IsParent F I J) :
    resid F I = unitOf cR ⟨i.val + 1, hi⟩ ∧ slotOf F I J = adj n L pos cL cR (resid F I) := by
  have hL := nodesLam_of_face hF
  obtain ⟨I1, hI1n, hI1l⟩ := label_node_exists hT (unitR_mem_labels (cL := cL) (⟨i.val + 1, hi⟩ : Fin _))
  have hlt : i < (⟨i.val + 1, hi⟩ : Fin _) := by show i.val < i.val + 1; omega
  have hin : Inside J I1 := hT.2.2.2.2.2.2.2.1 i _ hlt J (gnode_nodes hJ) I1 hI1n hJl hI1l
  have hI1G : GNode Q F I1 := gnode_up hL hJ hI1n ⟨hin.2.1, hin.2.2⟩
  obtain ⟨hpar, hslot⟩ := S6_consec hF hT hQF hnew hN (i := i) (i' := ⟨i.val + 1, hi⟩) rfl hJ hI1G hJl hI1l
  have hII : I = I1 := parent_unique hL hP hpar
  rw [hII]
  exact ⟨hI1l, by rw [hslot, width_eq_adj hL hT hI1n]⟩

theorem sametree_s {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
    {Q F F' : Finset (AV t (n / 2))}
    (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F')
    (hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1)) : SameTree Q F F' := by
  refine ⟨hroot, fun I hI => label_transport hF hT hQF hF' hT' hQF' hroot hI, ?_⟩
  intro I J I' J' hJ hJ' hP hP' hl
  by_cases hli : LamInner cL (resid F J)
  · obtain ⟨i, hi, hU⟩ := hli
    have h1 := lam_inner_s hF hT hQF hnew hN hi hJ hU hP
    have h2 := lam_inner_s hF' hT' hQF' hnew hN' hi hJ' (by rw [← hl, hU]) hP'
    exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩
  by_cases hri : LamInner cR (resid F J)
  · obtain ⟨i, hi, hU⟩ := hri
    have h1 := rho_inner_s hF hT hQF hnew hN hi hJ hU hP
    have h2 := rho_inner_s hF' hT' hQF' hnew hN' hi hJ' (by rw [← hl, hU]) hP'
    have e : resid F I = resid F' I' := by rw [h1.1, h2.1]
    exact ⟨e, by rw [h1.2, h2.2, e]⟩
  exact rest_s hF hT hQF hnew hN hF' hT' hQF' hN' hroot hJ hJ' hP hP' hl hli hri

/-- star`): under ClaimC1, two completions of a new
face, both normal at it for the same rank parameter `star`, have the same root group. -/
theorem root_unique_star (hC1 : ClaimC1) {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}
    (star : Option (Fin t)) {Q F F' : Finset (AV t (n / 2))}
    (hOA : OpenA n L pos) (hFf : IsPieceFacet n L pos cL cR gX gY F) (hF'f : IsPieceFacet n L pos cL cR gX gY F')
    (hQF : Q ⊆ F) (hQF' : Q ⊆ F') (hnew : IsNew n L pos cL cR BL BR BX BY Q)
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F) (hN' : NormalAt L pos cL cR BL BR BX BY star Q F') :
    rootGroup Q F = rootGroup Q F' := by
  have hT := (hC1 n t L pos cL cR gX gY hOA).1 F hFf
  have hT' := (hC1 n t L pos cL cR gX gY hOA).1 F' hF'f
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  have hroot : resid F (0, n / 2 + 1) = resid F' (0, n / 2 + 1) := by
    by_cases hNe : setN L pos = ∅
    · exact root_eq_ne0_s hF hT hQF hF' hT' hQF' hnew hN hN' hNe
    · rw [hT.2.2.2.2.2.2.2.2.2.2.2.2 hNe, hT'.2.2.2.2.2.2.2.2.2.2.2.2 hNe]
  have hS := sametree_s hF hT hQF hnew hN hF' hT' hQF' hN' hroot
  have hS' := sametree_s hF' hT' hQF' hnew hN' hF hT hQF hN hroot.symm
  exact Finset.Subset.antisymm (sa4_sub hFf.1 hF'f.1 hF hT hQF hF' hT' hQF' hS hS')
    (sa4_sub hF'f.1 hFf.1 hF' hT' hQF' hF hT hQF hS' hS)

theorem c4uniq_free : C4UNIQ := by
  intro hC1 n t L pos cL cR gX gY BL BR BX BY Q F F' hOA _hB hFf hF'f hQF hQF' hnew hN hN'
  exact root_unique_star hC1 none hOA hFf hF'f hQF hQF' hnew hN hN'

end Q19

namespace Q19

theorem rootU_of (hC1 : ClaimC1) : ASTAux.RootU := by
  intro n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q F F' hF hF' hQF hQF' hnew hN hN'
  exact root_unique_star hC1 (some Cstar) hA hF hF' hQF hQF' hnew hN hN'

/-- The rank of a label as a pair (`(0, 0)` for an unranked set; only used on ranked labels). -/
noncomputable def rkv {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t))
    (U : Finset (Fin t)) : ℕ × ℕ :=
  (rankOf L pos cL cR BL BR BX BY star U).getD (0, 0)

/-- The group nodes at `q`: `q` itself and the vertices of its group. -/
def GQ {t m : ℕ} (Q F : Finset (AV t m)) (q : AV t m) (I : ℕ × ℕ) : Prop :=
  I = (lo q, hi q) ∨ ∃ v ∈ groupAt Q F q, (lo v, hi v) = I

/-- A `q`-residual cell: a cell in no vertex of `Q` strictly inside `q`. -/
def ResQ {t m : ℕ} (Q : Finset (AV t m)) (q : AV t m) (c : ℕ) : Prop :=
  ∀ q' ∈ Q, Inside (lo q', hi q') (lo q, hi q) → ¬ (lo q' ≤ c ∧ c < hi q')

/-- The number of `q`-residual cells `c` with `a ≤ c < b`. -/
noncomputable def cntq {t m : ℕ} (Q : Finset (AV t m)) (q : AV t m) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun c => ResQ Q q c)).card

theorem nr_ivs_nodes {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ} (h : I ∈ ivs F) : I ∈ nodes F := by
  unfold nodes
  exact Finset.mem_insert_of_mem h

theorem nr_ivs_cases {t m : ℕ} {F : Finset (AV t m)} {K : ℕ × ℕ} (h : K ∈ ivs F) : ∃ w ∈ F, (lo w, hi w) = K := by
  unfold ivs at h
  rw [Finset.mem_image] at h
  exact h

theorem ga_mem {t m : ℕ} {Q F : Finset (AV t m)} {q v : AV t m} :
    v ∈ groupAt Q F q ↔ v ∈ F ∧ v ∉ Q ∧ AST.Sub (lo q) (hi q) (lo v) (hi v) ∧
      ∀ q' ∈ Q, AST.Sub (lo q') (hi q') (lo v) (hi v) → AST.Sub (lo q') (hi q') (lo q) (hi q) := by
  unfold groupAt
  rw [Finset.mem_filter]

theorem nr_root_resid {t m : ℕ} {F : Finset (AV t m)} {C : Fin t} (h : C ∈ resid F (0, m + 1)) {u : AV t m}
    (hu : u ∈ F) (hin : Inside (lo u, hi u) (0, m + 1)) : C ∉ prim u := by
  unfold resid at h
  rw [if_pos rfl, Finset.mem_sdiff, Finset.mem_biUnion] at h
  exact fun hc => h.2 ⟨u, Finset.mem_filter.2 ⟨hu, hin⟩, hc⟩

theorem rank_lt_of_not {a b : ℕ × ℕ} (h : ¬ RankLt b a) (hne : a ≠ b) : RankLt a b := by
  have : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra hc
    push_neg at hc
    exact hne (Prod.ext hc.1 hc.2)
  unfold RankLt at *
  omega

theorem rank_lt_trans' {a b c : ℕ × ℕ} (h1 : RankLt a b) (h2 : RankLt b c) : RankLt a c := by
  unfold RankLt at *
  omega

theorem rank_lt_asymm {a b : ℕ × ℕ} (h1 : RankLt a b) (h2 : RankLt b a) : False := by
  unfold RankLt at *
  omega

section NR
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
  {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)} {star : Option (Fin t)}
  {gX gY : Fin t → Bool}

theorem nr_rank_form {F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hL : NodesLam F)
    {I : ℕ × ℕ} (hI : I ∈ ivs F) :
    (∃ j : Fin (((setP L pos).card + 1) / 2), ∃ k, rankOf L pos cL cR BL BR BX BY star (resid F I) =
        some (k, ((setP L pos).card + 1) / 2 - j.val) ∧ (k = 1 ∨ k = 3) ∧ resid F I = unitOf cL j) ∨
    (∃ j : Fin (((setM L pos).card + 1) / 2), ∃ k, rankOf L pos cL cR BL BR BX BY star (resid F I) =
        some (k, ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j.val) ∧ (k = 1 ∨ k = 3) ∧
        resid F I = unitOf cR j) ∨
    (∃ C, C ∈ setE L pos ∧ ∃ k, rankOf L pos cL cR BL BR BX BY star (resid F I) = some (k, evPos L pos star C) ∧
        (k = 0 ∨ k = 2) ∧ resid F I = {C}) := by
  rcases node_label_cases hT (nr_ivs_nodes hI) (Or.inl (ivs_ne_root hL hI)) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC, hj⟩
  · refine Or.inl ⟨j, if ∀ i, j.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3, ?_, ?_, hj⟩
    · rw [hj]
      exact rank_unitL j
    · split_ifs <;> simp
  · refine Or.inr (Or.inl ⟨j, if ∀ i, j.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3, ?_, ?_, hj⟩)
    · rw [hj]
      exact rank_unitR j
    · split_ifs <;> simp
  · refine Or.inr (Or.inr ⟨C, hC, if C ∈ BX ∨ C ∈ BY then 0 else 2, ?_, ?_, hj⟩)
    · rw [hj]
      unfold rankOf
      have h : ∃ D, D ∈ setE L pos ∧ ({C} : Finset (Fin t)) = {D} := ⟨C, hC, rfl⟩
      rw [dif_pos h]
      have hc : h.choose = C := (Finset.singleton_inj.1 h.choose_spec.2).symm
      rw [hc]
    · split_ifs <;> simp

theorem nr_rank_some {F : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hL : NodesLam F)
    {I : ℕ × ℕ} (hI : I ∈ ivs F) :
    rankOf L pos cL cR BL BR BX BY star (resid F I) = some (rkv L pos cL cR BL BR BX BY star (resid F I)) := by
  have hex : ∃ a, rankOf L pos cL cR BL BR BX BY star (resid F I) = some a := by
    rcases nr_rank_form (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := star) hT hL hI with
      ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨a, ha⟩ := hex
  simp only [rkv, ha, Option.getD_some]

theorem nr_rank_inj {F F' : Finset (AV t (n / 2))} (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hL : NodesLam F)
    (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hL' : NodesLam F') {I I' : ℕ × ℕ} (hI : I ∈ ivs F)
    (hI' : I' ∈ ivs F')
    (heq : rkv L pos cL cR BL BR BX BY star (resid F I) = rkv L pos cL cR BL BR BX BY star (resid F' I')) :
    resid F I = resid F' I' := by
  have heq' : rankOf L pos cL cR BL BR BX BY star (resid F I) = rankOf L pos cL cR BL BR BX BY star (resid F' I') := by
    rw [nr_rank_some hT hL hI, nr_rank_some hT' hL' hI', heq]
  rcases nr_rank_form (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := star) hT hL hI with
    ⟨j, k, hr, hk, hU⟩ | ⟨j, k, hr, hk, hU⟩ | ⟨C, hC, k, hr, hk, hU⟩ <;>
  rcases nr_rank_form (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := star) hT' hL' hI' with
    ⟨j', k', hr', hk', hU'⟩ | ⟨j', k', hr', hk', hU'⟩ | ⟨C', hC', k', hr', hk', hU'⟩ <;>
  rw [hr, hr'] at heq' <;>
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj heq')
  · have := j.isLt; have := j'.isLt
    rw [hU, hU', show j = j' from Fin.ext (by omega)]
  · exfalso; have := j.isLt; have := j'.isLt; omega
  · exfalso; omega
  · exfalso; have := j.isLt; have := j'.isLt; omega
  · have := j.isLt; have := j'.isLt
    rw [hU, hU', show j = j' from Fin.ext (by omega)]
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [hU, hU', evPos_inj_s hC hC' h2]

variable {Q F F' : Finset (AV t (n / 2))} {q : AV t (n / 2)}

theorem gq_ivs (hQF : Q ⊆ F) (hq : q ∈ Q) {I : ℕ × ℕ} (hI : GQ Q F q I) : I ∈ ivs F := by
  rcases hI with rfl | ⟨v, hv, rfl⟩
  · exact mem_ivs (hQF hq)
  · exact mem_ivs (ga_mem.1 hv).1

theorem gq_sub {I : ℕ × ℕ} (hI : GQ Q F q I) : lo q ≤ I.1 ∧ I.2 ≤ hi q := by
  rcases hI with rfl | ⟨v, hv, rfl⟩
  · exact ⟨le_refl _, le_refl _⟩
  · exact (ga_mem.1 hv).2.2.1

theorem gq_top {I : ℕ × ℕ} (hI : GQ Q F q I) {q' : AV t (n / 2)} (hq' : q' ∈ Q) (hs : lo q' ≤ I.1 ∧ I.2 ≤ hi q') :
    lo q' ≤ lo q ∧ hi q ≤ hi q' := by
  rcases hI with rfl | ⟨v, hv, rfl⟩
  · exact hs
  · exact (ga_mem.1 hv).2.2.2 q' hq' hs

theorem gq_vertex {I : ℕ × ℕ} (hI : GQ Q F q I) (hIq : I ≠ (lo q, hi q)) :
    ∃ v ∈ groupAt Q F q, (lo v, hi v) = I := by
  rcases hI with h | h
  · exact absurd h hIq
  · exact h

theorem inside_q {X P : ℕ × ℕ} (h : Inside X P) (hP : lo q ≤ P.1 ∧ P.2 ≤ hi q) : Inside X (lo q, hi q) := by
  obtain ⟨hne, h1, h2⟩ := h
  refine ⟨?_, show lo q ≤ X.1 by omega, show X.2 ≤ hi q by omega⟩
  intro hX
  apply hne
  have e1 : X.1 = lo q := congrArg Prod.fst hX
  have e2 : X.2 = hi q := congrArg Prod.snd hX
  exact Prod.ext (by omega) (by omega)

theorem gq_up (hF : IsAllocFace n L pos F) {J K : ℕ × ℕ} (hJ : GQ Q F q J) (hK : K ∈ ivs F)
    (hJK : K.1 ≤ J.1 ∧ J.2 ≤ K.2) (hKq : lo q ≤ K.1 ∧ K.2 ≤ hi q) : GQ Q F q K := by
  by_cases hKq' : K = (lo q, hi q)
  · exact Or.inl hKq'
  right
  obtain ⟨w, hwF, rfl⟩ := nr_ivs_cases hK
  have a1 : lo w ≤ J.1 := hJK.1
  have a2 : J.2 ≤ hi w := hJK.2
  have b1 : lo q ≤ lo w := hKq.1
  have b2 : hi w ≤ hi q := hKq.2
  refine ⟨w, ga_mem.2 ⟨hwF, ?_, ⟨b1, b2⟩, ?_⟩, rfl⟩
  · intro hwQ
    have ht := gq_top hJ hwQ ⟨a1, a2⟩
    exact hKq' (Prod.ext (show lo w = lo q by omega) (show hi w = hi q by omega))
  · intro q' hq' hs
    have s1 : lo q' ≤ lo w := hs.1
    have s2 : hi w ≤ hi q' := hs.2
    exact gq_top hJ hq' ⟨by omega, by omega⟩

theorem gq_parent (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hq : q ∈ Q) {J : ℕ × ℕ} (hJ : GQ Q F q J)
    (hJq : J ≠ (lo q, hi q)) : ∃ P, IsParent F P J ∧ GQ Q F q P := by
  have hL := nodesLam_of_face hF
  obtain ⟨P, hP⟩ := parent_exists hL (gq_ivs hQF hq hJ)
  refine ⟨P, hP, ?_⟩
  have hJs := gq_sub hJ
  have hin : Inside J (lo q, hi q) := ⟨hJq, hJs.1, hJs.2⟩
  have hqn : (lo q, hi q) ∈ nodes F := nr_ivs_nodes (mem_ivs (hQF hq))
  rcases parent_sub hL hP hqn hin with h | h
  · exact Or.inl h
  · have hPiv : P ∈ ivs F := inside_node_ivs hL hP.1 h hqn
    exact gq_up hF hJ hPiv ⟨hP.2.2.1.2.1, hP.2.2.1.2.2⟩ ⟨h.2.1, h.2.2⟩

/-- A child of a group node that is not in `Q` is a group vertex. -/
theorem gq_child (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) {P : ℕ × ℕ} (hP : GQ Q F q P) {w : AV t (n / 2)}
    (hwF : w ∈ F) (hwQ : w ∉ Q) (hK : IsParent F P (lo w, hi w)) :
    GQ Q F q (lo w, hi w) ∧ (lo w, hi w) ≠ (lo q, hi q) := by
  have hL := nodesLam_of_face hF
  have hin := hK.2.2.1
  have hPs := gq_sub hP
  have a1 : P.1 ≤ lo w := hin.2.1
  have a2 : hi w ≤ P.2 := hin.2.2
  have hne : (lo w, hi w) ≠ (lo q, hi q) := by
    intro h
    have e1 : lo w = lo q := congrArg Prod.fst h
    have e2 : hi w = hi q := congrArg Prod.snd h
    exact hin.1 (Prod.ext (show lo w = P.1 by omega) (show hi w = P.2 by omega))
  refine ⟨Or.inr ⟨w, ga_mem.2 ⟨hwF, hwQ, ⟨show lo q ≤ lo w by omega, show hi w ≤ hi q by omega⟩, ?_⟩, rfl⟩, hne⟩
  intro q' hq' hs
  have hwq' : (lo w, hi w) ≠ (lo q', hi q') := fun h => hwQ (by rw [iv_inj hF hwF (hQF hq') h]; exact hq')
  rcases parent_sub hL hK (nr_ivs_nodes (mem_ivs (hQF hq'))) ⟨hwq', hs.1, hs.2⟩ with h | h
  · exact gq_top hP hq' (by rw [h]; exact ⟨le_refl _, le_refl _⟩)
  · exact gq_top hP hq' ⟨h.2.1, h.2.2⟩

/-- two group children of a group node are equal. -/
theorem gq_child_unique (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hq : q ∈ Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {P J1 J2 : ℕ × ℕ} (hP : GQ Q F q P)
    (h1 : IsParent F P J1) (h2 : IsParent F P J2) (hG1 : GQ Q F q J1) (hG2 : GQ Q F q J2)
    (hq1 : J1 ≠ (lo q, hi q)) (hq2 : J2 ≠ (lo q, hi q)) : J1 = J2 := by
  obtain ⟨v1, hv1, rfl⟩ := gq_vertex hG1 hq1
  obtain ⟨v2, hv2, rfl⟩ := gq_vertex hG2 hq2
  exact nonroot_group_child_unique L pos cL cR BL BR BX BY star hT hN (gq_ivs hQF hq hP) (ga_mem.1 hv1).1
    (ga_mem.1 hv2).1 (ga_mem.1 hv1).2.1 (ga_mem.1 hv2).2.1 h1 h2

/-- The group nodes at `q` form a chain. -/
theorem gq_lin (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hq : q ∈ Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F) :
    ∀ k, ∀ I J, GQ Q F q I → GQ Q F q J → 2 * (hi q - lo q) - (I.2 - I.1) - (J.2 - J.1) = k →
      I = J ∨ Inside I J ∨ Inside J I := by
  have hL := nodesLam_of_face hF
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I J hI hJ hk
    by_cases hIJ : I = J
    · exact Or.inl hIJ
    by_cases hIq : I = (lo q, hi q)
    · right; right
      rw [hIq]
      exact ⟨fun h => hIJ (hIq.trans h.symm), (gq_sub hJ).1, (gq_sub hJ).2⟩
    by_cases hJq : J = (lo q, hi q)
    · right; left
      rw [hJq]
      exact ⟨fun h => hIJ (h.trans hJq.symm), (gq_sub hI).1, (gq_sub hI).2⟩
    obtain ⟨P, hP, hPG⟩ := gq_parent hF hQF hq hI hIq
    have hIb := hL.1 I (gq_ivs hQF hq hI)
    unfold IsInterval at hIb
    have hlen := inside_len hP.2.2.1 hIb.1
    have hPs := gq_sub hPG
    have hJs := gq_sub hJ
    have hIs := gq_sub hI
    rcases ih _ (by omega) P J hPG hJ rfl with h | h | h
    · right; left
      rw [← h]
      exact hP.2.2.1
    · right; left
      exact inside_trans hP.2.2.1 h
    · have hlam : Lam I.1 I.2 J.1 J.2 := hL.2 I (gq_ivs hQF hq hI) J (gq_ivs hQF hq hJ) hIJ
      unfold Lam Perp AST.Sub at hlam
      rcases hlam with hp | hs | hs
      · exfalso
        obtain ⟨K, hK, hK1, hK2⟩ := exists_child hL hP.1 (gq_ivs hQF hq hJ) h
        have hKin := hK.2.2.1
        have c1 : P.1 ≤ K.1 := hKin.2.1
        have c2 : K.2 ≤ P.2 := hKin.2.2
        have hKG := gq_up hF hJ hK.2.1 ⟨hK1, hK2⟩ ⟨by omega, by omega⟩
        have hKq : K ≠ (lo q, hi q) := by
          intro hKq
          have e1 : K.1 = lo q := congrArg Prod.fst hKq
          have e2 : K.2 = hi q := congrArg Prod.snd hKq
          exact hKin.1 (Prod.ext (by omega) (by omega))
        have hIK := gq_child_unique hF hT hQF hq hN hPG hP hK hI hKG hIq hKq
        have hJb := hL.1 J (gq_ivs hQF hq hJ)
        unfold IsInterval at hJb
        rw [← hIK] at hK1 hK2
        omega
      · right; right
        exact ⟨fun h' => hIJ h'.symm, hs.1, hs.2⟩
      · right; left
        exact ⟨hIJ, hs.1, hs.2⟩

/-- a group node strictly inside another has the larger rank. -/
theorem gq_mono (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hq : q ∈ Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F) :
    ∀ k, ∀ I J, GQ Q F q I → GQ Q F q J → Inside J I → (I.2 - I.1) - (J.2 - J.1) = k →
      RankLt (rkv L pos cL cR BL BR BX BY star (resid F I)) (rkv L pos cL cR BL BR BX BY star (resid F J)) := by
  have hL := nodesLam_of_face hF
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I J hI hJ hJI hk
    have hIs := gq_sub hI
    have hJq : J ≠ (lo q, hi q) := by
      intro h
      have e1 : J.1 = lo q := congrArg Prod.fst h
      have e2 : J.2 = hi q := congrArg Prod.snd h
      have f1 : I.1 ≤ J.1 := hJI.2.1
      have f2 : J.2 ≤ I.2 := hJI.2.2
      exact hJI.1 (Prod.ext (by omega) (by omega))
    obtain ⟨P, hP, hPG⟩ := gq_parent hF hQF hq hJ hJq
    obtain ⟨v, hv, rfl⟩ := gq_vertex hJ hJq
    have hPiv := gq_ivs hQF hq hPG
    have hJiv := gq_ivs hQF hq hJ
    have hedge := (normal_edge hN (ga_mem.1 hv).1 (ga_mem.1 hv).2.1 hP).1 _ _ (nr_rank_some hT hL hPiv)
      (nr_rank_some hT hL hJiv)
    have hne : rkv L pos cL cR BL BR BX BY star (resid F P) ≠ rkv L pos cL cR BL BR BX BY star (resid F (lo v, hi v)) := by
      intro h
      have hl := nr_rank_inj hT hL hT hL hPiv hJiv h
      exact hP.2.2.1.1 (node_inj hT (nr_ivs_nodes hJiv) (nr_ivs_nodes hPiv) hl.symm)
    have hPJ := rank_lt_of_not hedge hne
    rcases parent_sub hL hP (nr_ivs_nodes (gq_ivs hQF hq hI)) hJI with h | h
    · rw [← h]
      exact hPJ
    · have hJb := hL.1 _ hJiv
      unfold IsInterval at hJb
      have hlen := inside_len hP.2.2.1 hJb.1
      have hPs := gq_sub hPG
      have hP1 : I.1 ≤ P.1 := h.2.1
      have hP2 : P.2 ≤ I.2 := h.2.2
      exact rank_lt_trans' (ih _ (by omega) I P hI hPG h rfl) hPJ

/-- The label of a node lies in the primary set of a vertex iff the vertex contains the node. -/
theorem nr_lp (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {x w : AV t (n / 2)}
    (hx : x ∈ F) (hw : w ∈ F) : resid F (lo x, hi x) ⊆ prim w ↔ AST.Sub (lo w) (hi w) (lo x) (hi x) := by
  constructor
  · intro hs
    have hL := nodesLam_of_face hF
    obtain ⟨C, hC⟩ := resid_nonempty hT (nr_ivs_nodes (mem_ivs hx)) (vertex_ne_root (hF.1 x hx))
    have hCw := hs hC
    have hCx := resid_sub_prim hF hx hC
    by_cases hxw : x = w
    · rw [hxw]
      exact ⟨le_refl _, le_refl _⟩
    have hc := hF.2 x hx w hw hxw
    rcases hc.2.1 with hp | hs1 | hs2
    · exact absurd hCw (Finset.disjoint_left.1 (hc.2.2.1 hp) hCx)
    · exfalso
      have hne : (lo w, hi w) ≠ (lo x, hi x) := fun h => hxw (iv_inj hF hw hx h).symm
      exact (mem_resid (vertex_ne_root (hF.1 x hx)) hC).2 w hw ⟨hne, hs1.1, hs1.2⟩ hCw
    · exact hs2
  · intro hs
    exact (resid_sub_prim hF hx).trans (prim_sub hF hw hx hs)

/-- Transport: a group node of `F` at `q` has a group node of `F'` at `q` with the same label. -/
theorem gq_transport (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hq : q ∈ Q) {I : ℕ × ℕ} (hI : GQ Q F q I) : ∃ I', GQ Q F' q I' ∧ resid F' I' = resid F I := by
  have hL' := nodesLam_of_face hF'
  have hIv := gq_ivs hQF hq hI
  obtain ⟨x, hx, rfl⟩ := nr_ivs_cases hIv
  have hUl : resid F (lo x, hi x) ∈ labels L pos cL cR := hT.2.2.1.mapsTo (Finset.mem_coe.2 (nr_ivs_nodes hIv))
  obtain ⟨I', hI'n, hI'l⟩ := label_node_exists hT' hUl
  have hUq : resid F (lo x, hi x) ⊆ prim q := (nr_lp hF hT hx (hQF hq)).2 (gq_sub hI)
  have hI'r : I' ≠ (0, n / 2 + 1) := by
    intro h
    rw [h] at hI'l
    obtain ⟨C, hC⟩ := resid_nonempty hT (nr_ivs_nodes hIv) (vertex_ne_root (hF.1 x hx))
    have hCq := hUq hC
    rw [← hI'l] at hC
    exact nr_root_resid hC (hQF' hq) (inside_root hL' (mem_ivs (hQF' hq))) hCq
  have hI'iv : I' ∈ ivs F' := by
    rcases mem_nodes hI'n with h | h
    · exact absurd h hI'r
    · exact h
  obtain ⟨x', hx', rfl⟩ := nr_ivs_cases hI'iv
  refine ⟨_, ?_, hI'l⟩
  have hsub' : AST.Sub (lo q) (hi q) (lo x') (hi x') := (nr_lp hF' hT' hx' (hQF' hq)).1 (by rw [hI'l]; exact hUq)
  by_cases hxq : (lo x', hi x') = (lo q, hi q)
  · exact Or.inl hxq
  right
  refine ⟨x', ga_mem.2 ⟨hx', ?_, hsub', ?_⟩, rfl⟩
  · intro hx'Q
    have hUx' : resid F (lo x, hi x) ⊆ prim x' := by rw [← hI'l]; exact resid_sub_prim hF' hx'
    have hs := (nr_lp hF hT hx (hQF hx'Q)).1 hUx'
    have ht := gq_top hI hx'Q hs
    have s1 : lo q ≤ lo x' := hsub'.1
    have s2 : hi x' ≤ hi q := hsub'.2
    have t1 : lo x' ≤ lo q := ht.1
    have t2 : hi q ≤ hi x' := ht.2
    exact hxq (Prod.ext (show lo x' = lo q by omega) (show hi x' = hi q by omega))
  · intro q' hq' hs'
    have hUq' : resid F (lo x, hi x) ⊆ prim q' := by rw [← hI'l]; exact (nr_lp hF' hT' hx' (hQF' hq')).2 hs'
    exact gq_top hI hq' ((nr_lp hF hT hx (hQF hq')).1 hUq')

/-- The head label: `q` carries the least group label, so it has the same label in two normal completions. -/
theorem gq_head (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F') (hq : q ∈ Q) :
    resid F (lo q, hi q) = resid F' (lo q, hi q) := by
  have hqG : GQ Q F q (lo q, hi q) := Or.inl rfl
  have hqG' : GQ Q F' q (lo q, hi q) := Or.inl rfl
  obtain ⟨I', hI', hl'⟩ := gq_transport hF hT hQF hF' hT' hQF' hq hqG
  by_cases h : I' = (lo q, hi q)
  · rw [h] at hl'
    exact hl'.symm
  obtain ⟨I'', hI'', hl''⟩ := gq_transport hF' hT' hQF' hF hT hQF hq hqG'
  by_cases h2 : I'' = (lo q, hi q)
  · rw [h2] at hl''
    exact hl''
  exfalso
  have m1 := gq_mono hF' hT' hQF' hq hN' _ _ _ hqG' hI' ⟨h, (gq_sub hI').1, (gq_sub hI').2⟩ rfl
  have m2 := gq_mono hF hT hQF hq hN _ _ _ hqG hI'' ⟨h2, (gq_sub hI'').1, (gq_sub hI'').2⟩ rfl
  rw [hl'] at m1
  rw [hl''] at m2
  exact rank_lt_asymm m1 m2

/-- One side of the parent-label step. -/
theorem gq_parent_side (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F') (hq : q ∈ Q) {J J' P P' : ℕ × ℕ}
    (hJ : GQ Q F q J) (hJ' : GQ Q F' q J') (hP : IsParent F P J) (hP' : IsParent F' P' J')
    (hPG : GQ Q F q P) (hP'G : GQ Q F' q P') (hl : resid F J = resid F' J') :
    resid F P = resid F' P' ∨
      RankLt (rkv L pos cL cR BL BR BX BY star (resid F' P')) (rkv L pos cL cR BL BR BX BY star (resid F P)) := by
  have hL := nodesLam_of_face hF
  have hL' := nodesLam_of_face hF'
  obtain ⟨X, hX, hXl⟩ := gq_transport hF' hT' hQF' hF hT hQF hq hP'G
  have m' := gq_mono hF' hT' hQF' hq hN' _ _ _ hP'G hJ' hP'.2.2.1 rfl
  rcases gq_lin hF hT hQF hq hN _ X J hX hJ rfl with h | h | h
  · exfalso
    rw [h] at hXl
    have := node_inj hT' (nr_ivs_nodes (gq_ivs hQF' hq hJ')) (nr_ivs_nodes (gq_ivs hQF' hq hP'G)) (by rw [← hl, hXl])
    exact hP'.2.2.1.1 this
  · exfalso
    have m := gq_mono hF hT hQF hq hN _ _ _ hJ hX h rfl
    rw [hXl, hl] at m
    exact rank_lt_asymm m m'
  · rcases parent_sub hL hP (nr_ivs_nodes (gq_ivs hQF hq hX)) h with e | e
    · left
      rw [e, hXl]
    · right
      have m := gq_mono hF hT hQF hq hN _ _ _ hX hPG e rfl
      rw [hXl] at m
      exact m

theorem gq_parent_label (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F') (hq : q ∈ Q) {J J' P P' : ℕ × ℕ}
    (hJ : GQ Q F q J) (hJ' : GQ Q F' q J') (hP : IsParent F P J) (hP' : IsParent F' P' J')
    (hPG : GQ Q F q P) (hP'G : GQ Q F' q P') (hl : resid F J = resid F' J') : resid F P = resid F' P' := by
  rcases gq_parent_side hF hT hQF hN hF' hT' hQF' hN' hq hJ hJ' hP hP' hPG hP'G hl with h | h
  · exact h
  rcases gq_parent_side hF' hT' hQF' hN' hF hT hQF hN hq hJ' hJ hP' hP hP'G hPG hl.symm with h' | h'
  · exact h'.symm
  exact absurd (rank_lt_asymm h h') id

/-- Preferred slots of a vertex node with the same label in two trees agree. -/
theorem nr_pref_eq (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hT' : IsWTree n L pos cL cR (ivs F') (resid F'))
    (hL : NodesLam F) (hL' : NodesLam F') {P : ℕ × ℕ} (hP : P ∈ ivs F) (hP' : P ∈ ivs F')
    (hl : resid F P = resid F' P) : pref F P = pref F' P := by
  have h0 : 0 ∈ ownCells F P ↔ 0 ∈ ownCells F' P :=
    ⟨own0_imp hT hT' hL (nr_ivs_nodes hP) (nr_ivs_nodes hP') hl id,
      own0_imp hT' hT hL' (nr_ivs_nodes hP') (nr_ivs_nodes hP) hl.symm id⟩
  have hm : n / 2 ∈ ownCells F P ↔ n / 2 ∈ ownCells F' P :=
    ⟨ownm_imp hT hT' hL (nr_ivs_nodes hP) (nr_ivs_nodes hP') hl id,
      ownm_imp hT' hT hL' (nr_ivs_nodes hP') (nr_ivs_nodes hP) hl.symm id⟩
  have hw : width F P = width F' P := by
    rw [width_eq_adj hL hT (nr_ivs_nodes hP), width_eq_adj hL' hT' (nr_ivs_nodes hP'), hl]
  have hset : {j | j ≤ width F P ∧ ¬ Forbidden F P j} = {j | j ≤ width F' P ∧ ¬ Forbidden F' P j} := by
    ext j
    simp only [Set.mem_setOf_eq, Forbidden, hw, h0, hm]
  unfold pref
  rw [hset]

/-- An own cell of a group node is `q`-residual. -/
theorem own_resq (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hq : q ∈ Q) {P : ℕ × ℕ} (hP : GQ Q F q P) {c : ℕ}
    (hc : c ∈ ownCells F P) : ResQ Q q c := by
  intro q' hq' hin hcq'
  have hL := nodesLam_of_face hF
  unfold ownCells at hc
  rw [Finset.mem_filter, Finset.mem_Ico] at hc
  have hq'F := hQF hq'
  have c1 : lo q' ≤ c := hcq'.1
  have c2 : c < hi q' := hcq'.2
  have i1 : lo q ≤ lo q' := hin.2.1
  have i2 : hi q' ≤ hi q := hin.2.2
  by_cases hPq' : (lo q', hi q') = P
  · rcases hP with hP | ⟨v, hv, hvP⟩
    · exact hin.1 (hPq'.trans hP)
    · exact (ga_mem.1 hv).2.1 (by rw [iv_inj hF (ga_mem.1 hv).1 hq'F (hvP.trans hPq'.symm)]; exact hq')
  have hlam : Lam (lo q') (hi q') P.1 P.2 := hL.2 _ (mem_ivs hq'F) P (gq_ivs hQF hq hP) hPq'
  unfold Lam Perp AST.Sub at hlam
  rcases hlam with hp | hs | hs
  · omega
  · have ht := gq_top hP hq' hs
    have t1 : lo q' ≤ lo q := ht.1
    have t2 : hi q ≤ hi q' := ht.2
    exact hin.1 (Prod.ext (show lo q' = lo q by omega) (show hi q' = hi q by omega))
  · exact hc.2 _ (mem_ivs hq'F) ⟨hPq', hs.1, hs.2⟩ ⟨c1, c2⟩

/-- A `q`-residual cell of a group node outside its group child is an own cell. -/
theorem resq_own (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hq : q ∈ Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {P J : ℕ × ℕ} (hP : GQ Q F q P)
    (hJP : IsParent F P J) (hJ : GQ Q F q J) (hJq : J ≠ (lo q, hi q)) {c : ℕ} (hc1 : P.1 ≤ c) (hc2 : c < P.2)
    (hcJ : ¬ (J.1 ≤ c ∧ c < J.2)) (hr : ResQ Q q c) : c ∈ ownCells F P := by
  have hL := nodesLam_of_face hF
  unfold ownCells
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hc1, hc2⟩, ?_⟩
  intro K hK hKP hcK
  obtain ⟨K0, hK0, hK01, hK02⟩ := exists_child hL (nr_ivs_nodes (gq_ivs hQF hq hP)) hK hKP
  have hK0in := hK0.2.2.1
  obtain ⟨w, hwF, hwK⟩ := nr_ivs_cases hK0.2.1
  have hPs := gq_sub hP
  have p1 : P.1 ≤ K0.1 := hK0in.2.1
  have p2 : K0.2 ≤ P.2 := hK0in.2.2
  have k1 : K.1 ≤ c := hcK.1
  have k2 : c < K.2 := hcK.2
  by_cases hwQ : w ∈ Q
  · rw [← hwK] at hK0in
    have hin := inside_q hK0in hPs
    have w1 : lo w = K0.1 := congrArg Prod.fst hwK
    have w2 : hi w = K0.2 := congrArg Prod.snd hwK
    exact hr w hwQ hin ⟨by omega, by omega⟩
  · rw [← hwK] at hK0
    have hG := gq_child hF hQF hP hwF hwQ hK0
    have hEq := gq_child_unique hF hT hQF hq hN hP hK0 hJP hG.1 hJ hG.2 hJq
    have w1 : lo w = K0.1 := congrArg Prod.fst hwK
    have w2 : hi w = K0.2 := congrArg Prod.snd hwK
    have j1 : lo w = J.1 := congrArg Prod.fst hEq
    have j2 : hi w = J.2 := congrArg Prod.snd hEq
    exact hcJ ⟨by omega, by omega⟩

theorem cnt_left (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hq : q ∈ Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {P J : ℕ × ℕ} (hP : GQ Q F q P)
    (hJP : IsParent F P J) (hJ : GQ Q F q J) (hJq : J ≠ (lo q, hi q)) : cntq Q q P.1 J.1 = slotOf F P J := by
  have j1 : P.1 ≤ J.1 := hJP.2.2.1.2.1
  have j2 : J.2 ≤ P.2 := hJP.2.2.1.2.2
  have hL := nodesLam_of_face hF
  have hJb := hL.1 J hJP.2.1
  unfold IsInterval at hJb
  unfold cntq slotOf
  congr 1
  ext c
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hr⟩
    exact ⟨resq_own hF hT hQF hq hN hP hJP hJ hJq h1 (by omega) (fun h => by omega) hr, h2⟩
  · rintro ⟨ho, h2⟩
    have ho' := ho
    unfold ownCells at ho'
    rw [Finset.mem_filter, Finset.mem_Ico] at ho'
    exact ⟨⟨ho'.1.1, h2⟩, own_resq hF hQF hq hP ho⟩

theorem cnt_right (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hq : q ∈ Q) (hN : NormalAt L pos cL cR BL BR BX BY star Q F) {P J : ℕ × ℕ} (hP : GQ Q F q P)
    (hJP : IsParent F P J) (hJ : GQ Q F q J) (hJq : J ≠ (lo q, hi q)) :
    cntq Q q J.2 P.2 + slotOf F P J = width F P := by
  have j1 : P.1 ≤ J.1 := hJP.2.2.1.2.1
  have j2 : J.2 ≤ P.2 := hJP.2.2.1.2.2
  have hL := nodesLam_of_face hF
  have hJb := hL.1 J hJP.2.1
  unfold IsInterval at hJb
  have hR : (Finset.Ico J.2 P.2).filter (fun c => ResQ Q q c) = (ownCells F P).filter (fun c => J.2 ≤ c) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩
      exact ⟨resq_own hF hT hQF hq hN hP hJP hJ hJq (by omega) h2 (fun h => by omega) hr, h1⟩
    · rintro ⟨ho, h1⟩
      have ho' := ho
      unfold ownCells at ho'
      rw [Finset.mem_filter, Finset.mem_Ico] at ho'
      exact ⟨⟨h1, ho'.1.2⟩, own_resq hF hQF hq hP ho⟩
  have hsplit : ownCells F P = (ownCells F P).filter (fun c => J.2 ≤ c) ∪ (ownCells F P).filter (fun c => c < J.1) := by
    ext c
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro hc
      have hc' := hc
      unfold ownCells at hc'
      rw [Finset.mem_filter] at hc'
      have hnot := hc'.2 J hJP.2.1 hJP.2.2.1
      by_cases hlt : c < J.1
      · exact Or.inr ⟨hc, hlt⟩
      · left
        refine ⟨hc, ?_⟩
        by_contra hge
        exact hnot ⟨by omega, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hdisj : Disjoint ((ownCells F P).filter (fun c => J.2 ≤ c)) ((ownCells F P).filter (fun c => c < J.1)) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [Finset.mem_filter] at h1 h2
    omega
  unfold cntq slotOf width
  rw [hR]
  conv_rhs => rw [hsplit]
  rw [Finset.card_union_of_disjoint hdisj]

theorem end_left (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hq : q ∈ Q) {P J : ℕ × ℕ} (hP : GQ Q F q P)
    (hJP : IsParent F P J) : J.1 = P.1 ∨ ResQ Q q (J.1 - 1) := by
  have hL := nodesLam_of_face hF
  have j1 : P.1 ≤ J.1 := hJP.2.2.1.2.1
  have j2 : J.2 ≤ P.2 := hJP.2.2.1.2.2
  have hJb := hL.1 J hJP.2.1
  unfold IsInterval at hJb
  by_cases h : J.1 = P.1
  · exact Or.inl h
  right
  apply own_resq hF hQF hq hP
  unfold ownCells
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro K hK hKP hcK
  obtain ⟨K0, hK0, hK01, hK02⟩ := exists_child hL (nr_ivs_nodes (gq_ivs hQF hq hP)) hK hKP
  have k1 : K.1 ≤ J.1 - 1 := hcK.1
  have k2 : J.1 - 1 < K.2 := hcK.2
  have hne : K0 ≠ J := by
    rintro rfl
    omega
  rcases children_perp hL hK0 hJP hne with h1 | h1 <;> omega

theorem end_right (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hq : q ∈ Q) {P J : ℕ × ℕ} (hP : GQ Q F q P)
    (hJP : IsParent F P J) : J.2 = P.2 ∨ ResQ Q q J.2 := by
  have hL := nodesLam_of_face hF
  have j1 : P.1 ≤ J.1 := hJP.2.2.1.2.1
  have j2 : J.2 ≤ P.2 := hJP.2.2.1.2.2
  have hJb := hL.1 J hJP.2.1
  unfold IsInterval at hJb
  by_cases h : J.2 = P.2
  · exact Or.inl h
  right
  apply own_resq hF hQF hq hP
  unfold ownCells
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro K hK hKP hcK
  obtain ⟨K0, hK0, hK01, hK02⟩ := exists_child hL (nr_ivs_nodes (gq_ivs hQF hq hP)) hK hKP
  have k1 : K.1 ≤ J.2 := hcK.1
  have k2 : J.2 < K.2 := hcK.2
  have hne : K0 ≠ J := by
    rintro rfl
    omega
  rcases children_perp hL hK0 hJP hne with h1 | h1 <;> omega

theorem left_det {a x y : ℕ} (hx : a ≤ x) (hy : a ≤ y) (hx' : x = a ∨ ResQ Q q (x - 1))
    (hy' : y = a ∨ ResQ Q q (y - 1)) (h : cntq Q q a x = cntq Q q a y) : x = y := by
  have key : ∀ u w : ℕ, a ≤ u → u < w → (w = a ∨ ResQ Q q (w - 1)) → cntq Q q a u < cntq Q q a w := by
    intro u w hu huw hw
    rcases hw with hw | hw
    · omega
    unfold cntq
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨w - 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hw⟩, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_Ico] at hc ⊢
      exact ⟨⟨hc.1.1, by omega⟩, hc.2⟩
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := key x y hx hlt hy'; omega
  · exact heq
  · have := key y x hy hgt hx'; omega

theorem right_det {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) (hx' : x = b ∨ ResQ Q q x)
    (hy' : y = b ∨ ResQ Q q y) (h : cntq Q q x b = cntq Q q y b) : x = y := by
  have key : ∀ u w : ℕ, u < w → w ≤ b → (u = b ∨ ResQ Q q u) → cntq Q q w b < cntq Q q u b := by
    intro u w huw hw hu
    rcases hu with hu | hu
    · omega
    unfold cntq
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_refl _, by omega⟩, hu⟩, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_Ico] at hc ⊢
      exact ⟨⟨by omega, hc.1.2⟩, hc.2⟩
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := key x y hlt hy hx'; omega
  · exact heq
  · have := key y x hgt hx hy'; omega

/-- group nodes at `q` of two normal completions with the same label are the same interval. -/
theorem gq_main (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF' : IsAllocFace n L pos F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F')) (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY star Q F') (hq : q ∈ Q) :
    ∀ k, ∀ J J', GQ Q F q J → GQ Q F' q J' → (hi q - lo q) - (J.2 - J.1) = k → resid F J = resid F' J' → J = J' := by
  have hL := nodesLam_of_face hF
  have hL' := nodesLam_of_face hF'
  have hhead := gq_head hF hT hQF hN hF' hT' hQF' hN' hq
  have hqn : (lo q, hi q) ∈ nodes F := nr_ivs_nodes (mem_ivs (hQF hq))
  have hqn' : (lo q, hi q) ∈ nodes F' := nr_ivs_nodes (mem_ivs (hQF' hq))
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro J J' hJ hJ' hk hl
    by_cases hJq : J = (lo q, hi q)
    · rw [hJq] at hl ⊢
      exact node_inj hT' hqn' (nr_ivs_nodes (gq_ivs hQF' hq hJ')) (by rw [← hhead, hl])
    by_cases hJ'q : J' = (lo q, hi q)
    · exfalso
      rw [hJ'q] at hl
      exact hJq (node_inj hT (nr_ivs_nodes (gq_ivs hQF hq hJ)) hqn (by rw [hl, hhead]))
    obtain ⟨P, hP, hPG⟩ := gq_parent hF hQF hq hJ hJq
    obtain ⟨P', hP', hP'G⟩ := gq_parent hF' hQF' hq hJ' hJ'q
    have hPl := gq_parent_label hF hT hQF hN hF' hT' hQF' hN' hq hJ hJ' hP hP' hPG hP'G hl
    have hJb := hL.1 J (gq_ivs hQF hq hJ)
    unfold IsInterval at hJb
    have hlen := inside_len hP.2.2.1 hJb.1
    have hPs := gq_sub hPG
    have hPP : P = P' := ih _ (by omega) P P' hPG hP'G rfl hPl
    subst hPP
    obtain ⟨v, hv, hvJ⟩ := gq_vertex hJ hJq
    obtain ⟨v', hv', hv'J⟩ := gq_vertex hJ' hJ'q
    have hs : slotOf F P J = pref F P := by
      rw [← hvJ]
      exact nonroot_child_pref L pos cL cR BL BR BX BY star hT hN (gq_ivs hQF hq hPG) (ga_mem.1 hv).1 (ga_mem.1 hv).2.1
        (by rw [hvJ]; exact hP)
    have hs' : slotOf F' P J' = pref F' P := by
      rw [← hv'J]
      exact nonroot_child_pref L pos cL cR BL BR BX BY star hT' hN' (gq_ivs hQF' hq hP'G) (ga_mem.1 hv').1
        (ga_mem.1 hv').2.1 (by rw [hv'J]; exact hP')
    have hpref := nr_pref_eq hT hT' hL hL' (gq_ivs hQF hq hPG) (gq_ivs hQF' hq hP'G) hPl
    have hw : width F P = width F' P := by
      rw [width_eq_adj hL hT (nr_ivs_nodes (gq_ivs hQF hq hPG)),
        width_eq_adj hL' hT' (nr_ivs_nodes (gq_ivs hQF' hq hP'G)), hPl]
    have cl := cnt_left hF hT hQF hq hN hPG hP hJ hJq
    have cl' := cnt_left hF' hT' hQF' hq hN' hP'G hP' hJ' hJ'q
    have cr := cnt_right hF hT hQF hq hN hPG hP hJ hJq
    have cr' := cnt_right hF' hT' hQF' hq hN' hP'G hP' hJ' hJ'q
    have a1 : P.1 ≤ J.1 := hP.2.2.1.2.1
    have a2 : J.2 ≤ P.2 := hP.2.2.1.2.2
    have b1 : P.1 ≤ J'.1 := hP'.2.2.1.2.1
    have b2 : J'.2 ≤ P.2 := hP'.2.2.1.2.2
    have e1 : J.1 = J'.1 := left_det a1 b1 (end_left hF hQF hq hPG hP) (end_left hF' hQF' hq hP'G hP')
      (by rw [cl, cl', hs, hs', hpref])
    have e2 : J.2 = J'.2 := right_det a2 b2 (end_right hF hQF hq hPG hP) (end_right hF' hQF' hq hP'G hP')
      (by omega)
    exact Prod.ext e1 e2

/-- The primary set of a group vertex: the labels of the group nodes inside it and the primary sets of the vertices of `Q`
inside it. -/
theorem gq_prim (hF : IsAllocFace n L pos F) (hQF : Q ⊆ F) (hq : q ∈ Q) {v : AV t (n / 2)} (hv : v ∈ groupAt Q F q) (C : Fin t) :
    C ∈ prim v ↔ (∃ K, GQ Q F q K ∧ lo v ≤ K.1 ∧ K.2 ≤ hi v ∧ C ∈ resid F K) ∨
      (∃ q'' ∈ Q, lo v ≤ lo q'' ∧ hi q'' ≤ hi v ∧ C ∈ prim q'') := by
  obtain ⟨hvF, hvQ, hvq, hvtop⟩ := ga_mem.1 hv
  constructor
  · intro hC
    have hne : (F.filter (fun w => AST.Sub (lo v) (hi v) (lo w) (hi w) ∧ C ∈ prim w)).Nonempty :=
      ⟨v, Finset.mem_filter.2 ⟨hvF, ⟨le_rfl, le_rfl⟩, hC⟩⟩
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ (fun w => hi w - lo w) hne
    rw [Finset.mem_filter] at hw
    obtain ⟨hwF, hwv, hCw⟩ := hw
    have hwb := (hF.1 w hwF).1
    unfold IsInterval at hwb
    have hwv1 : lo v ≤ lo w := hwv.1
    have hwv2 : hi w ≤ hi v := hwv.2
    by_cases hb : ∃ q'' ∈ Q, AST.Sub (lo q'') (hi q'') (lo w) (hi w) ∧ AST.Sub (lo v) (hi v) (lo q'') (hi q'')
    · obtain ⟨q'', hq'', hs1, hs2⟩ := hb
      exact Or.inr ⟨q'', hq'', hs2.1, hs2.2, prim_sub hF (hQF hq'') hwF hs1 hCw⟩
    push_neg at hb
    left
    have hwQ : w ∉ Q := fun hwQ => hb w hwQ ⟨le_rfl, le_rfl⟩ hwv
    have hvq1 : lo q ≤ lo v := hvq.1
    have hvq2 : hi v ≤ hi q := hvq.2
    have hwG : w ∈ groupAt Q F q := by
      refine ga_mem.2 ⟨hwF, hwQ, ⟨by omega, by omega⟩, ?_⟩
      intro q' hq' hs
      have hs1 : lo q' ≤ lo w := hs.1
      have hs2 : hi w ≤ hi q' := hs.2
      have hq'v : v ≠ q' := fun h => hvQ (h ▸ hq')
      have hlam := (hF.2 v hvF q' (hQF hq') hq'v).2.1
      unfold Lam Perp AST.Sub at hlam
      rcases hlam with hp | hs' | hs'
      · omega
      · exact absurd ⟨hs'.1, hs'.2⟩ (hb q' hq' hs)
      · exact hvtop q' hq' hs'
    refine ⟨(lo w, hi w), Or.inr ⟨w, hwG, rfl⟩, hwv1, hwv2, ?_⟩
    apply mem_resid_of (vertex_ne_root (hF.1 w hwF)) hwF rfl hCw
    intro u hu hui hCu
    obtain ⟨hne', h1, h2⟩ := hui
    have u1 : lo w ≤ lo u := h1
    have u2 : hi u ≤ hi w := h2
    have hub := (hF.1 u hu).1
    unfold IsInterval at hub
    have humem : u ∈ F.filter (fun w => AST.Sub (lo v) (hi v) (lo w) (hi w) ∧ C ∈ prim w) := by
      rw [Finset.mem_filter]
      exact ⟨hu, ⟨by omega, by omega⟩, hCu⟩
    have hm := hmin u humem
    apply hne'
    exact Prod.ext (show lo u = lo w by omega) (show hi u = hi w by omega)
  · rintro (⟨K, hK, hK1, hK2, hCK⟩ | ⟨q'', hq'', h1, h2, hCq⟩)
    · obtain ⟨u, huF, rfl⟩ := nr_ivs_cases (gq_ivs hQF hq hK)
      exact prim_sub hF hvF huF ⟨hK1, hK2⟩ (resid_sub_prim hF huF hCK)
    · exact prim_sub hF hvF (hQF hq'') ⟨h1, h2⟩ hCq

theorem gq_group_sub (hFf : IsPieceFacet n L pos cL cR gX gY F) (hT : IsWTree n L pos cL cR (ivs F) (resid F))
    (hQF : Q ⊆ F) (hN : NormalAt L pos cL cR BL BR BX BY star Q F)
    (hF'f : IsPieceFacet n L pos cL cR gX gY F') (hT' : IsWTree n L pos cL cR (ivs F') (resid F'))
    (hQF' : Q ⊆ F') (hN' : NormalAt L pos cL cR BL BR BX BY star Q F') (hq : q ∈ Q) :
    groupAt Q F q ⊆ groupAt Q F' q := by
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  have hmain := gq_main hF hT hQF hN hF' hT' hQF' hN' hq
  have hmain' := gq_main hF' hT' hQF' hN' hF hT hQF hN hq
  intro v hv
  have hvG : GQ Q F q (lo v, hi v) := Or.inr ⟨v, hv, rfl⟩
  obtain ⟨J', hJ', hl⟩ := gq_transport hF hT hQF hF' hT' hQF' hq hvG
  have hJJ := hmain _ _ J' hvG hJ' rfl hl.symm
  have hvq : (lo v, hi v) ≠ (lo q, hi q) := fun h =>
    (ga_mem.1 hv).2.1 (by rw [iv_inj hF (ga_mem.1 hv).1 (hQF hq) h]; exact hq)
  rcases hJ' with h | ⟨v', hv', hv'J⟩
  · exact absurd (hJJ.trans h) hvq
  have hiv : (lo v, hi v) = (lo v', hi v') := hJJ.trans hv'J.symm
  have e1 : lo v = lo v' := congrArg Prod.fst hiv
  have e2 : hi v = hi v' := congrArg Prod.snd hiv
  have hpr : prim v = prim v' := by
    ext C
    rw [gq_prim hF hQF hq hv, gq_prim hF' hQF' hq hv', ← e1, ← e2]
    constructor
    · rintro (⟨K, hK, hK1, hK2, hCK⟩ | h)
      · obtain ⟨K', hK', hl'⟩ := gq_transport hF hT hQF hF' hT' hQF' hq hK
        have hKK := hmain _ K K' hK hK' rfl hl'.symm
        rw [← hKK] at hK' hl'
        exact Or.inl ⟨K, hK', hK1, hK2, by rw [hl']; exact hCK⟩
      · exact Or.inr h
    · rintro (⟨K', hK', hK1, hK2, hCK⟩ | h)
      · obtain ⟨K, hK, hl'⟩ := gq_transport hF' hT' hQF' hF hT hQF hq hK'
        have hKK := hmain' _ K' K hK' hK rfl hl'.symm
        rw [← hKK] at hK hl'
        exact Or.inl ⟨K', hK, hK1, hK2, by rw [hl']; exact hCK⟩
      · exact Or.inr h
  have hvv : v = v' := SA3_vertex_eq hFf.1 hF'f.1 (ga_mem.1 hv).1 (ga_mem.1 hv').1 e1 e2 hpr
  rw [hvv]
  exact hv'

/-- in a completion normal at `Q` (global rank) with `A ∈ Q`, if `C_*` lies in the
primary set of `A` and in no vertex of `Q` strictly inside `A`, then `A` carries `{C_*}`: `{C_*}` is a group label at `A` of rank
`(0, 0)`, and the head of the chain carries the least group rank. -/
theorem head_cstar (hF : IsAllocFace n L pos F) (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    {Cstar : Fin t} (hN : NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F) {a : AV t (n / 2)} (ha : a ∈ Q)
    (hCE : Cstar ∈ setE L pos) (hm : Cstar ∈ BX ∨ Cstar ∈ BY) (hCa : Cstar ∈ prim a)
    (hfix : ∀ q' ∈ Q, Inside (lo q', hi q') (lo a, hi a) → Cstar ∉ prim q') :
    resid F (lo a, hi a) = {Cstar} := by
  have hL := nodesLam_of_face hF
  have haF := hQF ha
  have hlab : ({Cstar} : Finset (Fin t)) ∈ labels L pos cL cR := by
    apply ord_mem_labels
    unfold ordUnits
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hCE)
  obtain ⟨X, hXn, hXl⟩ := label_node_exists hT hlab
  have hXr : X ≠ (0, n / 2 + 1) := by
    intro h
    rw [h] at hXl
    have hC : Cstar ∈ resid F (0, n / 2 + 1) := by rw [hXl]; exact Finset.mem_singleton_self _
    exact nr_root_resid hC haF (inside_root hL (mem_ivs haF)) hCa
  have hXiv : X ∈ ivs F := by
    rcases mem_nodes hXn with h | h
    · exact absurd h hXr
    · exact h
  obtain ⟨x, hxF, rfl⟩ := nr_ivs_cases hXiv
  have hCx : Cstar ∈ prim x := resid_sub_prim hF hxF (by rw [hXl]; exact Finset.mem_singleton_self _)
  have hxa : AST.Sub (lo a) (hi a) (lo x) (hi x) := (nr_lp hF hT hxF haF).1 (by rw [hXl]; exact Finset.singleton_subset_iff.2 hCa)
  by_cases hxeq : (lo x, hi x) = (lo a, hi a)
  · rw [← hxeq, hXl]
  exfalso
  have xa1 : lo a ≤ lo x := hxa.1
  have xa2 : hi x ≤ hi a := hxa.2
  have hxQ : x ∉ Q := by
    intro hxQ
    exact hfix x hxQ ⟨hxeq, xa1, xa2⟩ hCx
  have hxG : x ∈ groupAt Q F a := by
    refine ga_mem.2 ⟨hxF, hxQ, hxa, ?_⟩
    intro q' hq' hs
    have s1 : lo q' ≤ lo x := hs.1
    have s2 : hi x ≤ hi q' := hs.2
    have hxb := (hF.1 x hxF).1
    unfold IsInterval at hxb
    by_cases hqa : q' = a
    · rw [hqa]; exact ⟨le_refl _, le_refl _⟩
    have hlam := (hF.2 q' (hQF hq') a haF hqa)
    rcases hlam.2.1 with hp | hs' | hs'
    · unfold Perp at hp; omega
    · -- `a ⊆ q'`
      exact hs'
    · -- `q' ⊆ a`, strictly: then `C_* ∈ prim x ⊆ prim q'`
      exfalso
      have hne : (lo q', hi q') ≠ (lo a, hi a) := hlam.1
      exact hfix q' hq' ⟨hne, hs'.1, hs'.2⟩ (prim_sub hF (hQF hq') hxF hs hCx)
  have hmono := gq_mono hF hT hQF ha hN _ (lo a, hi a) (lo x, hi x) (Or.inl rfl) (Or.inr ⟨x, hxG, rfl⟩)
    ⟨hxeq, xa1, xa2⟩ rfl
  have h00 : rkv L pos cL cR BL BR BX BY (some Cstar) (resid F (lo x, hi x)) = (0, 0) := by
    rw [hXl]
    simp only [rkv, rank_Cstar hCE hm, Option.getD_some]
  rw [h00] at hmono
  unfold RankLt at hmono
  omega

end NR

/-- NonRootU (the non-root groups of (U) for the global rank), from ClaimC1. -/
theorem nonRootU_of (hC1 : ClaimC1) : ASTAux.NonRootU := by
  intro n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q F F' hFf hF'f hQF hQF' hnew hN hN' q hq
  have hT := (hC1 n t L pos cL cR gX gY hA).1 F hFf
  have hT' := (hC1 n t L pos cL cR gX gY hA).1 F' hF'f
  exact Finset.Subset.antisymm (gq_group_sub hFf hT hQF hN hF'f hT' hQF' hN' hq)
    (gq_group_sub hF'f hT' hQF' hN' hFf hT hQF hN hq)

end Q19

end ASTAux
